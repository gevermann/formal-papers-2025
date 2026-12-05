module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14134.Monoids
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Cslib.Computability.Languages.Language
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Language Classes, Density, and Measurability for arXiv:2506.14134

This module provides the language-class, density, and `C`-measurability definitions and core API
for Sin'ya and Yuyama, *Measure-Theoretic Aspects of Star-Free and Group Languages*
(`arXiv:2506.14134`, Section 2).
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology

/-! ### 3. Language classes, Boolean closure, and local varieties -/

/-- Inductive predicate for the Boolean closure `B(C)` of a family of languages `C`. -/
inductive MemBoolClosure {α : Type} (C : Set (Language α)) : Language α → Prop
  | mem {L : Language α} : L ∈ C → MemBoolClosure C L
  | zero : MemBoolClosure C 0
  | compl {L : Language α} : MemBoolClosure C L → MemBoolClosure C Lᶜ
  | add {L₁ L₂ : Language α} :
      MemBoolClosure C L₁ → MemBoolClosure C L₂ → MemBoolClosure C (L₁ + L₂)

/-- The Boolean closure `B(C)` of a family of languages `C`. -/
def boolClosure {α : Type} (C : Set (Language α)) : Set (Language α) :=
  {L : Language α | MemBoolClosure C L}

/-- A family of languages is closed under Boolean operations. -/
def IsBoolClosed {α : Type} (C : Set (Language α)) : Prop :=
  (0 : Language α) ∈ C ∧ (∀ L ∈ C, Lᶜ ∈ C) ∧ (∀ L₁ ∈ C, ∀ L₂ ∈ C, L₁ + L₂ ∈ C)

/-- A family of regular languages closed under Boolean operations and left/right quotients
(a *local variety*, Section 2.2). -/
def IsLocalVariety {α : Type} (C : Set (Language α)) : Prop :=
  (∀ L ∈ C, L.IsRegular) ∧ IsBoolClosed C ∧
    (∀ L ∈ C, ∀ u : List α, L.leftQuotient u ∈ C ∧ rightQuotient L u ∈ C)

/-- `⊤` belongs to any Boolean-closed family. -/
theorem IsBoolClosed.top_mem {α : Type} {C : Set (Language α)} (hC : IsBoolClosed C) :
    (⊤ : Language α) ∈ C := by
  have h : (0 : Language α)ᶜ = ⊤ := by
    ext w
    exact ⟨fun _ ↦ mem_top_lang w, fun _ ↦ Language.notMem_zero w⟩
  rw [← h]
  exact hC.2.1 0 hC.1

/-- Boolean-closed families are closed under binary intersection. -/
theorem IsBoolClosed.inf_mem {α : Type} {C : Set (Language α)} (hC : IsBoolClosed C)
    {L₁ L₂ : Language α} (h₁ : L₁ ∈ C) (h₂ : L₂ ∈ C) : L₁ ⊓ L₂ ∈ C := by
  have h : L₁ ⊓ L₂ = (L₁ᶜ + L₂ᶜ)ᶜ := by
    ext w
    simp only [mem_inf_lang, mem_compl_lang, Language.mem_add, not_or, not_not]
  rw [h]
  exact hC.2.1 _ (hC.2.2 _ (hC.2.1 _ h₁) _ (hC.2.1 _ h₂))

/-- Boolean-closed families are closed under set difference. -/
theorem IsBoolClosed.sub_mem {α : Type} {C : Set (Language α)} (hC : IsBoolClosed C)
    {L₁ L₂ : Language α} (h₁ : L₁ ∈ C) (h₂ : L₂ ∈ C) : L₁ - L₂ ∈ C := by
  have h : L₁ - L₂ = L₁ ⊓ L₂ᶜ := by
    ext w
    simp only [Language.mem_sub, mem_inf_lang, mem_compl_lang]
  rw [h]
  exact hC.inf_mem h₁ (hC.2.1 _ h₂)

/-- Boolean-closed families are closed under finite unions indexed by a `Finset`. -/
theorem IsBoolClosed.biSup_mem {α : Type} {ι : Type*} {C : Set (Language α)}
    (hC : IsBoolClosed C) (s : Finset ι) {f : ι → Language α}
    (hf : ∀ i ∈ s, f i ∈ C) : (⨆ i ∈ s, f i) ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⨆ i ∈ (∅ : Finset ι), f i) = (0 : Language α) := by
      ext w
      simp only [Language.mem_iSup, Finset.notMem_empty, IsEmpty.exists_iff, exists_false,
        Language.notMem_zero]
    rw [h0]
    exact hC.1
  | @insert a t hat ih =>
    have hstep : (⨆ i ∈ insert a t, f i) = f a + (⨆ i ∈ t, f i) := by
      ext w
      simp only [Language.mem_iSup, Finset.mem_insert, Language.mem_add]
      constructor
      · rintro ⟨i, rfl | hit, hwi⟩
        · exact Or.inl hwi
        · exact Or.inr ⟨i, hit, hwi⟩
      · rintro (hwa | ⟨i, hit, hwi⟩)
        · exact ⟨a, Or.inl rfl, hwa⟩
        · exact ⟨i, Or.inr hit, hwi⟩
    rw [hstep]
    exact hC.2.2 _ (hf a (Finset.mem_insert_self a t)) _
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Boolean-closed families are closed under finite intersections indexed by a `Finset`. -/
theorem IsBoolClosed.biInf_mem {α : Type} {ι : Type*} {C : Set (Language α)}
    (hC : IsBoolClosed C) (s : Finset ι) {f : ι → Language α}
    (hf : ∀ i ∈ s, f i ∈ C) : (⨅ i ∈ s, f i) ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), f i) = (⊤ : Language α) := by
      ext w
      simp only [mem_iInf_lang, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, mem_top_lang]
    rw [htop]
    exact hC.top_mem
  | @insert a t hat ih =>
    have hstep : (⨅ i ∈ insert a t, f i) = f a ⊓ (⨅ i ∈ t, f i) := by
      ext w
      simp only [mem_iInf_lang, Finset.mem_insert, mem_inf_lang]
      constructor
      · intro hw
        exact ⟨hw a (Or.inl rfl), fun i hi ↦ hw i (Or.inr hi)⟩
      · rintro ⟨hwa, hwt⟩ i (rfl | hi)
        · exact hwa
        · exact hwt i hi
    rw [hstep]
    exact hC.inf_mem (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- `boolClosure C` is Boolean-closed. -/
theorem boolClosure_isBoolClosed {α : Type} (C : Set (Language α)) :
    IsBoolClosed (boolClosure C) :=
  ⟨MemBoolClosure.zero, fun _ h ↦ MemBoolClosure.compl h,
    fun _ h₁ _ h₂ ↦ MemBoolClosure.add h₁ h₂⟩

/-- `C ⊆ boolClosure C`. -/
theorem subset_boolClosure {α : Type} (C : Set (Language α)) : C ⊆ boolClosure C :=
  fun _ h ↦ MemBoolClosure.mem h

/-- `boolClosure C` is the least Boolean-closed family containing `C`. -/
theorem boolClosure_subset {α : Type} {C D : Set (Language α)} (hsub : C ⊆ D)
    (hD : IsBoolClosed D) : boolClosure C ⊆ D := by
  intro L hL
  induction hL with
  | mem h => exact hsub h
  | zero => exact hD.1
  | compl _ ih => exact hD.2.1 _ ih
  | add _ _ ih₁ ih₂ => exact hD.2.2 _ ih₁ _ ih₂

/-- Monotonicity of `boolClosure`. -/
theorem boolClosure_mono {α : Type} {C D : Set (Language α)} (h : C ⊆ D) :
    boolClosure C ⊆ boolClosure D :=
  boolClosure_subset (h.trans (subset_boolClosure D)) (boolClosure_isBoolClosed D)

/-- Every element of `boolClosure (C₁ ∪ C₂)` (for Boolean-closed `C₁, C₂`) is a finite union of
intersections `Lᵢ ⊓ Kᵢ` with `Lᵢ ∈ C₁` and `Kᵢ ∈ C₂`. -/
theorem mem_boolClosure_union_dnf {α : Type} {C₁ C₂ : Set (Language α)}
    (h₁ : IsBoolClosed C₁) (h₂ : IsBoolClosed C₂) {X : Language α}
    (hX : X ∈ boolClosure (C₁ ∪ C₂)) :
    ∃ (n : ℕ) (L K : Fin n → Language α),
      (∀ i, L i ∈ C₁) ∧ (∀ i, K i ∈ C₂) ∧ X = ⨆ i : Fin n, (L i ⊓ K i) := by
  let D : Set (Language α) :=
    {X | ∃ (n : ℕ) (L K : Fin n → Language α),
      (∀ i, L i ∈ C₁) ∧ (∀ i, K i ∈ C₂) ∧ X = ⨆ i : Fin n, (L i ⊓ K i)}
  have hD_add : ∀ {X₁ X₂}, X₁ ∈ D → X₂ ∈ D → X₁ + X₂ ∈ D := by
    rintro X₁ X₂ ⟨n₁, L₁, K₁, hL₁, hK₁, rfl⟩ ⟨n₂, L₂, K₂, hL₂, hK₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append L₁ L₂, Fin.append K₁ K₂, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simpa only [Fin.append_left] using hL₁ a
      · simpa only [Fin.append_right] using hL₂ b
    · intro i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simpa only [Fin.append_left] using hK₁ a
      · simpa only [Fin.append_right] using hK₂ b
    · ext w
      simp only [Language.mem_add, Language.mem_iSup, mem_inf_lang]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact ⟨Fin.castAdd n₂ i, by simpa only [Fin.append_left] using hi⟩
        · exact ⟨Fin.natAdd n₁ j, by simpa only [Fin.append_right] using hj⟩
      · rintro ⟨i, hi⟩
        refine Fin.addCases (fun a ha ↦ Or.inl ⟨a, by simpa only [Fin.append_left] using ha⟩)
          (fun b hb ↦ Or.inr ⟨b, by simpa only [Fin.append_right] using hb⟩) i hi
  have hD_inf : ∀ {X₁ X₂}, X₁ ∈ D → X₂ ∈ D → X₁ ⊓ X₂ ∈ D := by
    rintro X₁ X₂ ⟨n₁, L₁, K₁, hL₁, hK₁, rfl⟩ ⟨n₂, L₂, K₂, hL₂, hK₂, rfl⟩
    let e : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
    refine ⟨n₁ * n₂, fun idx ↦ L₁ (e.symm idx).1 ⊓ L₂ (e.symm idx).2,
      fun idx ↦ K₁ (e.symm idx).1 ⊓ K₂ (e.symm idx).2,
      fun idx ↦ h₁.inf_mem (hL₁ _) (hL₂ _), fun idx ↦ h₂.inf_mem (hK₁ _) (hK₂ _), ?_⟩
    ext w
    simp only [mem_inf_lang, Language.mem_iSup]
    constructor
    · rintro ⟨⟨i, hiL, hiK⟩, ⟨j, hjL, hjK⟩⟩
      exact ⟨e (i, j), by simp [hiL, hjL], by simp [hiK, hjK]⟩
    · rintro ⟨idx, ⟨h1L, h2L⟩, ⟨h1K, h2K⟩⟩
      exact ⟨⟨(e.symm idx).1, h1L, h1K⟩, ⟨(e.symm idx).2, h2L, h2K⟩⟩
  have hD_bool : IsBoolClosed D := by
    refine ⟨⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩, ?_,
      fun _ ha _ hb ↦ hD_add ha hb⟩
    · ext w
      simp only [Language.notMem_zero, Language.mem_iSup, IsEmpty.exists_iff]
    · intro X hX'
      rcases hX' with ⟨n, L, K, hL, hK, rfl⟩
      induction n with
      | zero =>
        refine ⟨1, fun _ ↦ ⊤, fun _ ↦ ⊤, fun _ ↦ h₁.top_mem, fun _ ↦ h₂.top_mem, ?_⟩
        ext w
        simp only [mem_compl_lang, Language.mem_iSup, IsEmpty.exists_iff, not_false_eq_true,
          mem_inf_lang, mem_top_lang, and_self, exists_const]
      | succ n ih =>
        have hsplit : (⨆ i : Fin (n + 1), L i ⊓ K i)ᶜ =
            (L 0 ⊓ K 0)ᶜ ⊓ (⨆ i : Fin n, L i.succ ⊓ K i.succ)ᶜ := by
          ext w
          simp only [mem_compl_lang, Language.mem_iSup, mem_inf_lang, not_exists]
          exact Fin.forall_fin_succ
        rw [hsplit]
        have hhead : (L 0 ⊓ K 0)ᶜ ∈ D := by
          have hdem : (L 0 ⊓ K 0)ᶜ = ((L 0)ᶜ ⊓ ⊤) + (⊤ ⊓ (K 0)ᶜ) := by
            ext w
            simp only [mem_compl_lang, mem_inf_lang, Language.mem_add, mem_top_lang, and_true,
              true_and]
            tauto
          rw [hdem]
          refine hD_add
            ⟨1, fun _ ↦ (L 0)ᶜ, fun _ ↦ ⊤, fun _ ↦ h₁.2.1 _ (hL 0), fun _ ↦ h₂.top_mem, ?_⟩
            ⟨1, fun _ ↦ ⊤, fun _ ↦ (K 0)ᶜ, fun _ ↦ h₁.top_mem, fun _ ↦ h₂.2.1 _ (hK 0), ?_⟩
          · ext w; simp only [Language.mem_iSup, exists_const]
          · ext w; simp only [Language.mem_iSup, exists_const]
        exact hD_inf hhead (ih (fun i ↦ L i.succ) (fun i ↦ K i.succ)
          (fun i ↦ hL i.succ) (fun i ↦ hK i.succ))
  have hsub : C₁ ∪ C₂ ⊆ D := by
    rintro X (hX₁ | hX₂)
    · refine ⟨1, fun _ ↦ X, fun _ ↦ ⊤, fun _ ↦ hX₁, fun _ ↦ h₂.top_mem, ?_⟩
      ext w
      simp only [Language.mem_iSup, mem_inf_lang, mem_top_lang, and_true, exists_const]
    · refine ⟨1, fun _ ↦ ⊤, fun _ ↦ X, fun _ ↦ h₁.top_mem, fun _ ↦ hX₂, ?_⟩
      ext w
      simp only [Language.mem_iSup, mem_inf_lang, mem_top_lang, true_and, exists_const]
  exact boolClosure_subset hsub hD_bool hX

/-- The class `SF_A` of star-free languages (recognized by finite `H`-trivial monoids,
Section 2). -/
def starFree (α : Type) : Set (Language α) :=
  {L : Language α | ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsHTrivial M ∧ Recognizes M L}

/-- The class `GD_A` of generalised definite languages, generated as the Boolean closure of
`{wA*, A*w | w ∈ A*}` (Section 2). -/
def generalisedDefinite (α : Type) : Set (Language α) :=
  boolClosure {L : Language α | ∃ w : List α, L = ({w} : Language α) * ⊤ ∨ L = ⊤ * {w}}

/-- The class `G_A` of group languages (recognized by finite groups, Section 2). -/
def groupLang (α : Type) : Set (Language α) :=
  {L : Language α | ∃ (G : Type) (_ : Group G) (_ : Finite G), Recognizes G L}

/-- The class `Gcom_A` of commutative group languages (Section 2). -/
def commGroupLang (α : Type) : Set (Language α) :=
  {L : Language α | ∃ (G : Type) (_ : CommGroup G) (_ : Finite G), Recognizes G L}

/-- The derived length of a solvable group `G`, defined as the least `n` such that
`Subgroup.derivedSeries G n = ⊥` (takes value `0` when `G` is not solvable). -/
noncomputable def derivedLength (G : Type*) [Group G] : ℕ := by
  classical
  exact if h : Group.IsSolvable G then Nat.find h.solvable else 0

/-- For a solvable group `G`, the `derivedLength G`-th term of the derived series is `⊥`. -/
theorem derivedSeries_derivedLength (G : Type*) [Group G] [hG : Group.IsSolvable G] :
    Subgroup.derivedSeries G (derivedLength G) = ⊥ := by
  classical
  have hlen : derivedLength G = Nat.find hG.solvable := by
    simp only [derivedLength]
    exact dite_eq_left hG
  rw [hlen]
  exact Nat.find_spec hG.solvable

/-- For a solvable group `G`, `Subgroup.derivedSeries G n = ⊥ ↔ derivedLength G ≤ n`. -/
theorem derivedSeries_eq_bot_iff_derivedLength_le {G : Type*} [Group G] [hG : Group.IsSolvable G]
    {n : ℕ} : Subgroup.derivedSeries G n = ⊥ ↔ derivedLength G ≤ n := by
  classical
  have hlen : derivedLength G = Nat.find hG.solvable := by
    simp only [derivedLength]
    exact dite_eq_left hG
  rw [hlen]
  constructor
  · intro hn
    exact Nat.find_le hn
  · intro h
    rw [eq_bot_iff, ← Nat.find_spec hG.solvable]
    exact Subgroup.derivedSeries_antitone G h

/-- Exact characterization of `derivedLength G = n` for a solvable group `G`. -/
theorem derivedLength_eq_iff {G : Type*} [Group G] [hG : Group.IsSolvable G] {n : ℕ} :
    derivedLength G = n ↔
      Subgroup.derivedSeries G n = ⊥ ∧ ∀ k < n, Subgroup.derivedSeries G k ≠ ⊥ := by
  classical
  have hlen : derivedLength G = Nat.find hG.solvable := by
    simp only [derivedLength]
    exact dite_eq_left hG
  rw [hlen]
  exact Nat.find_eq_iff hG.solvable

/-- The class `Gnil_A^{≤ n}` of languages recognized by finite nilpotent groups of class `≤ n`
(Section 2.3). -/
def gnilLe (α : Type) (n : ℕ) : Set (Language α) :=
  {L : Language α | ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
    Group.nilpotencyClass G ≤ n ∧ Recognizes G L}

/-- The class `Gsol_A^{≤ n}` of languages recognized by finite solvable groups of derived length
`≤ n` (Section 2.3). -/
def gsolLe (α : Type) (n : ℕ) : Set (Language α) :=
  {L : Language α | ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
    derivedLength G ≤ n ∧ Recognizes G L}

/-- A language is in `SF_A` iff its syntactic monoid is finite and `H`-trivial. -/
theorem mem_starFree_iff_syntacticMonoid {α : Type} {L : Language α} :
    L ∈ starFree α ↔ Finite L.SyntacticMonoid ∧ IsHTrivial L.SyntacticMonoid := by
  constructor
  · rintro ⟨M, _, _, htriv, hrec⟩
    have hreg := isRegular_of_recognizes hrec
    have hfin : Finite L.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
    have hdiv := recognizes_iff_syntacticMonoid_divides.mp hrec
    exact ⟨hfin, isHTrivial_of_divides hdiv htriv⟩
  · rintro ⟨hfin, htriv⟩
    exact ⟨L.SyntacticMonoid, Con.monoid _, hfin, htriv,
      recognizes_iff.mpr ⟨L.homSyntacticMonoid, (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L,
        syntacticMonoid_recognizes L⟩⟩

/-- A language is in `G_A` iff its syntactic monoid is finite and every element has an inverse. -/
theorem mem_groupLang_iff_syntacticMonoid {α : Type} {L : Language α} :
    L ∈ groupLang α ↔
      Finite L.SyntacticMonoid ∧ ∀ x : L.SyntacticMonoid, ∃ y, x * y = 1 ∧ y * x = 1 := by
  constructor
  · rintro ⟨G, _, _, hrec⟩
    have hfin : Finite L.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid L).mp (isRegular_of_recognizes hrec)
    exact ⟨hfin, exists_inv_of_divides_group (recognizes_iff_syntacticMonoid_divides.mp hrec)⟩
  · rintro ⟨hfin, hinv⟩
    let _ : Group L.SyntacticMonoid := groupOfExistsInv hinv
    exact ⟨L.SyntacticMonoid, inferInstance, hfin,
      recognizes_iff.mpr ⟨L.homSyntacticMonoid, (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L,
        syntacticMonoid_recognizes L⟩⟩

/-- Every star-free language is regular. -/
theorem isRegular_of_mem_starFree {α : Type} {L : Language α} (h : L ∈ starFree α) :
    L.IsRegular := by
  rcases h with ⟨M, _, _, _, hrec⟩
  exact isRegular_of_recognizes hrec

/-- Every group language is regular. -/
theorem isRegular_of_mem_groupLang {α : Type} {L : Language α} (h : L ∈ groupLang α) :
    L.IsRegular := by
  rcases h with ⟨G, _, _, hrec⟩
  exact isRegular_of_recognizes hrec

/-- Membership in `{u} * ⊤`. -/
theorem mem_prefixLang {α : Type} {u w : List α} :
    w ∈ ({u} : Language α) * ⊤ ↔ u <+: w := by
  rw [Language.mem_mul, List.IsPrefix]
  constructor
  · rintro ⟨a, ha, b, _, rfl⟩
    rw [Language.mem_singleton] at ha
    exact ⟨b, by rw [ha]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨u, (Language.mem_singleton u u).mpr rfl, b, mem_top_lang b, rfl⟩

/-- Membership in `⊤ * {v}`. -/
theorem mem_suffixLang {α : Type} {v w : List α} :
    w ∈ (⊤ : Language α) * {v} ↔ v <:+ w := by
  rw [Language.mem_mul, List.IsSuffix]
  constructor
  · rintro ⟨a, _, b, hb, rfl⟩
    rw [Language.mem_singleton] at hb
    exact ⟨a, by rw [hb]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, mem_top_lang a, v, (Language.mem_singleton v v).mpr rfl, rfl⟩

/-- Membership in `{u} * ⊤ * {v}`. -/
theorem mem_prefixSuffixLang {α : Type} {u v w : List α} :
    w ∈ ({u} : Language α) * ⊤ * {v} ↔ ∃ y : List α, u ++ y ++ v = w := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨x, hx, b, hb, rfl⟩
    rw [Language.mem_singleton] at hb
    rw [mem_prefixLang] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by rw [hb]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨u ++ y, mem_prefixLang.mpr ⟨y, rfl⟩, v, (Language.mem_singleton v v).mpr rfl, rfl⟩

/-- Membership in `⊤ * {w} * ⊤`. -/
theorem mem_factorLang {α : Type} {w x : List α} :
    x ∈ (⊤ : Language α) * {w} * ⊤ ↔ ∃ p s : List α, p ++ w ++ s = x := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a, ha, s, _, rfl⟩
    rw [mem_suffixLang] at ha
    obtain ⟨p, rfl⟩ := ha
    exact ⟨p, s, rfl⟩
  · rintro ⟨p, s, rfl⟩
    exact ⟨p ++ w, mem_suffixLang.mpr ⟨p, rfl⟩, s, mem_top_lang s, rfl⟩

/-- A language `L` has `N`-normal form if it is a union of words of length `< 2N` and
`u A* v` for pairs `(u, v)` of words of length `N`. -/
def HasGDNormalForm {α : Type} (L : Language α) (N : ℕ) : Prop :=
  ∃ (E : Language α) (F : Set (List α × List α)),
    (∀ w ∈ E, w.length < 2 * N) ∧
    (∀ p ∈ F, p.1.length = N ∧ p.2.length = N) ∧
    L = E + ⨆ p ∈ F, ({p.1} : Language α) * ⊤ * {p.2}

private theorem hasGDNormalForm_lift {α : Type} {L : Language α} {N M : ℕ} (hNM : N ≤ M)
    (h : HasGDNormalForm L N) : HasGDNormalForm L M := by
  rcases h with ⟨E, F, hE, hF, rfl⟩
  let E' : Language α :=
    {w | w.length < 2 * M ∧ w ∈ E + ⨆ p ∈ F, ({p.1} : Language α) * ⊤ * {p.2}}
  let F' : Set (List α × List α) :=
    {q | q.1.length = M ∧ q.2.length = M ∧
      ∃ p ∈ F, p.1 <+: q.1 ∧ p.2 <:+ q.2}
  refine ⟨E', F', fun _ hw ↦ hw.1, fun _ hq ↦ ⟨hq.1, hq.2.1⟩, ?_⟩
  ext w
  simp only [Language.mem_add, Language.mem_biSup, mem_prefixSuffixLang]
  change (w ∈ E ∨ ∃ p ∈ F, ∃ y, p.1 ++ y ++ p.2 = w) ↔
    (w ∈ E' ∨ ∃ q ∈ F', ∃ y, q.1 ++ y ++ q.2 = w)
  constructor
  · intro hw
    by_cases hlen : w.length < 2 * M
    · refine Or.inl ⟨hlen, ?_⟩
      simpa only [Language.mem_add, Language.mem_biSup, mem_prefixSuffixLang] using hw
    · push Not at hlen
      rcases hw with hwE | ⟨p, hpF, y, rfl⟩
      · exfalso
        have := hE w hwE
        omega
      · right
        have hlenM : M ≤ (p.1 ++ y ++ p.2).length := by omega
        let q1 := (p.1 ++ y ++ p.2).take M
        let q2 := (p.1 ++ y ++ p.2).drop ((p.1 ++ y ++ p.2).length - M)
        let mid := ((p.1 ++ y ++ p.2).drop M).take ((p.1 ++ y ++ p.2).length - 2 * M)
        have hq1_len : q1.length = M := by
          simp only [q1, List.length_take]
          exact Nat.min_eq_left hlenM
        have hq2_len : q2.length = M := by
          simp only [q2, List.length_drop]
          omega
        have hp1_pref : p.1 <+: q1 := by
          have hp1_len : p.1.length ≤ M := by rw [(hF p hpF).1]; exact hNM
          have htake : (p.1 ++ y ++ p.2).take p.1.length = p.1 := by
            rw [List.append_assoc, List.take_left]
          have htake_q1 : q1.take p.1.length = p.1 := by
            simp only [q1, List.take_take, Nat.min_eq_left hp1_len, htake]
          refine ⟨q1.drop p.1.length, ?_⟩
          have := List.take_append_drop p.1.length q1
          rwa [htake_q1] at this
        have hp2_suff : p.2 <:+ q2 := by
          have hp2_len : p.2.length ≤ M := by rw [(hF p hpF).2]; exact hNM
          have hdrop : (p.1 ++ y ++ p.2).drop ((p.1 ++ y ++ p.2).length - p.2.length) = p.2 := by
            have hsub : (p.1 ++ y ++ p.2).length - p.2.length = (p.1 ++ y).length := by
              simp only [List.length_append]
              omega
            rw [hsub, List.drop_left]
          have hdrop_q2 : q2.drop (M - p.2.length) = p.2 := by
            simp only [q2, List.drop_drop]
            have hadd : (p.1 ++ y ++ p.2).length - M + (M - p.2.length) =
                (p.1 ++ y ++ p.2).length - p.2.length := by omega
            rw [hadd, hdrop]
          refine ⟨q2.take (M - p.2.length), ?_⟩
          have := List.take_append_drop (M - p.2.length) q2
          rwa [hdrop_q2] at this
        refine ⟨(q1, q2), ⟨hq1_len, hq2_len, p, hpF, hp1_pref, hp2_suff⟩, mid, ?_⟩
        have h1 : q1 ++ (p.1 ++ y ++ p.2).drop M = p.1 ++ y ++ p.2 := List.take_append_drop M _
        have h2 : mid ++ q2 = (p.1 ++ y ++ p.2).drop M := by
          have hsub : M + ((p.1 ++ y ++ p.2).length - 2 * M) = (p.1 ++ y ++ p.2).length - M := by
            omega
          simp only [mid, q2]
          rw [← hsub, ← List.drop_drop, List.take_append_drop]
        rw [List.append_assoc, h2, h1]
  · rintro (⟨_, hw⟩ | ⟨q, ⟨_, _, p, hpF, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩, y, rfl⟩)
    · simpa only [Language.mem_add, Language.mem_biSup, mem_prefixSuffixLang] using hw
    · right
      refine ⟨p, hpF, r1 ++ y ++ r2, ?_⟩
      rw [← hr1, ← hr2]
      simp [List.append_assoc]

/-- Every generalised definite language over a finite alphabet has an `N`-normal form, and
in particular has the representation `E ∪ ⋃_{(u,v) ∈ F} u A* v` for finite `E, F`
(Section 2, line 299). -/
theorem mem_generalisedDefinite_iff_normalForm {α : Type} [Finite α] {L : Language α} :
    L ∈ generalisedDefinite α ↔ ∃ N : ℕ, HasGDNormalForm L N := by
  let D : Set (Language α) := {L | ∃ N : ℕ, HasGDNormalForm L N}
  constructor
  · intro hL
    have hD_bool : IsBoolClosed D := by
      refine ⟨⟨0, 0, ∅, fun w hw ↦ (Language.notMem_zero w hw).elim, by simp, ?_⟩, ?_, ?_⟩
      · ext w
        simp only [Language.mem_add, Language.mem_iSup, Set.mem_empty_iff_false, IsEmpty.exists_iff,
          exists_false, or_false]
      · rintro X ⟨N, E, F, hE, hF, rfl⟩
        let E' : Language α := {w | w.length < 2 * N ∧ w ∉ E}
        let F' : Set (List α × List α) :=
          {p | p.1.length = N ∧ p.2.length = N ∧ p ∉ F}
        refine ⟨N, E', F', fun _ hw ↦ hw.1, fun _ hp ↦ ⟨hp.1, hp.2.1⟩, ?_⟩
        ext w
        simp only [mem_compl_lang, Language.mem_add, Language.mem_biSup, mem_prefixSuffixLang]
        change ¬(w ∈ E ∨ ∃ p ∈ F, ∃ y, p.1 ++ y ++ p.2 = w) ↔
          (w ∈ E' ∨ ∃ p ∈ F', ∃ y, p.1 ++ y ++ p.2 = w)
        by_cases hlen : w.length < 2 * N
        · constructor
          · intro hnot
            exact Or.inl ⟨hlen, fun hwE ↦ hnot (Or.inl hwE)⟩
          · rintro (⟨_, hnotE⟩ | ⟨p, hp', y, rfl⟩)
            · rintro (hwE | ⟨p, hpF, y, rfl⟩)
              · exact hnotE hwE
              · have h1 := (hF p hpF).1
                have h2 := (hF p hpF).2
                simp at hlen
                omega
            · have h1 := hp'.1
              have h2 := hp'.2.1
              simp at hlen
              omega
        · push Not at hlen
          have hlenN : N ≤ w.length := by omega
          let u := w.take N
          let v := w.drop (w.length - N)
          let mid := (w.drop N).take (w.length - 2 * N)
          have hu_len : u.length = N := by simp [u, hlenN]
          have hv_len : v.length = N := by simp [v]; omega
          have hw_eq : u ++ mid ++ v = w := by
            have hsub : N + (w.length - 2 * N) = w.length - N := by omega
            have h2 : mid ++ v = w.drop N := by
              simp only [mid, v]
              rw [← hsub, ← List.drop_drop, List.take_append_drop]
            rw [List.append_assoc, h2, List.take_append_drop]
          have huniq : ∀ p : List α × List α, p.1.length = N → p.2.length = N →
              (∃ y, p.1 ++ y ++ p.2 = w) → p = (u, v) := by
            rintro ⟨p1, p2⟩ hp1 hp2 ⟨y, hy⟩
            have h1 : p1 = u := by
              simp only [u, ← hy, List.append_assoc, ← hp1, List.take_left]
            have h2 : p2 = v := by
              have hsub : (p1 ++ y ++ p2).length - N = (p1 ++ y).length := by
                simp [hp2]; omega
              simp only [v, ← hy, hsub, List.drop_left]
            exact Prod.ext h1 h2
          constructor
          · intro hnot
            right
            refine ⟨(u, v), ⟨hu_len, hv_len, ?_⟩, mid, hw_eq⟩
            intro huvF
            exact hnot (Or.inr ⟨(u, v), huvF, mid, hw_eq⟩)
          · rintro (⟨hlt, _⟩ | ⟨p, ⟨hp1, hp2, hpnotF⟩, y, hy⟩)
            · omega
            · rintro (hwE | ⟨q, hqF, y', hy'⟩)
              · have := hE w hwE; omega
              · have hp_eq := huniq p hp1 hp2 ⟨y, hy⟩
                have hq_eq := huniq q (hF q hqF).1 (hF q hqF).2 ⟨y', hy'⟩
                exact hpnotF (hp_eq ▸ hq_eq ▸ hqF)
      · rintro X₁ ⟨N₁, h₁⟩ X₂ ⟨N₂, h₂⟩
        set N := max N₁ N₂
        obtain ⟨E₁, F₁, hE₁, hF₁, rfl⟩ := hasGDNormalForm_lift (le_max_left N₁ N₂) h₁
        obtain ⟨E₂, F₂, hE₂, hF₂, rfl⟩ := hasGDNormalForm_lift (le_max_right N₁ N₂) h₂
        refine ⟨N, E₁ + E₂, F₁ ∪ F₂,
          fun w hw ↦ (Language.mem_add E₁ E₂ w).mp hw |>.elim (hE₁ w) (hE₂ w),
          fun p hp ↦ hp.elim (hF₁ p) (hF₂ p), ?_⟩
        ext w
        simp only [Language.mem_add, Language.mem_iSup, Set.mem_union]
        constructor
        · rintro ((h | ⟨p, hp, h⟩) | (h | ⟨p, hp, h⟩))
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨p, Or.inl hp, h⟩
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨p, Or.inr hp, h⟩
        · rintro ((h | h) | ⟨p, hp | hp, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr ⟨p, hp, h⟩)
          · exact Or.inr (Or.inr ⟨p, hp, h⟩)
    have hgen : {L : Language α | ∃ w : List α, L = ({w} : Language α) * ⊤ ∨ L = ⊤ * {w}} ⊆ D := by
      rintro X ⟨w, rfl | rfl⟩
      · let E₀ : Language α := {x | x.length < 2 * w.length ∧ w <+: x}
        refine ⟨w.length, E₀, {p : List α × List α | p.1 = w ∧ p.2.length = w.length},
          fun _ hx ↦ hx.1, fun _ hp ↦ ⟨hp.1 ▸ rfl, hp.2⟩, ?_⟩
        ext x
        simp only [mem_prefixLang, Language.mem_add, Language.mem_iSup, mem_prefixSuffixLang]
        change w <+: x ↔ (x.length < 2 * w.length ∧ w <+: x) ∨
          ∃ p : List α × List α, ∃ (_ : p.1 = w ∧ p.2.length = w.length), ∃ y, p.1 ++ y ++ p.2 = x
        constructor
        · intro hpref
          by_cases hlen : x.length < 2 * w.length
          · exact Or.inl ⟨hlen, hpref⟩
          · push Not at hlen
            right
            obtain ⟨r, rfl⟩ := hpref
            have hr_len : w.length ≤ r.length := by simp at hlen; omega
            let mid := r.take (r.length - w.length)
            let v := r.drop (r.length - w.length)
            refine ⟨(w, v), ⟨rfl, by simp [v]; omega⟩, mid, ?_⟩
            rw [List.append_assoc, List.take_append_drop]
        · rintro (⟨_, hpref⟩ | ⟨p, ⟨hp1, _⟩, y, rfl⟩)
          · exact hpref
          · rw [hp1]
            exact ⟨y ++ p.2, by rw [List.append_assoc]⟩
      · let E₀ : Language α := {x | x.length < 2 * w.length ∧ w <:+ x}
        refine ⟨w.length, E₀, {p : List α × List α | p.1.length = w.length ∧ p.2 = w},
          fun _ hx ↦ hx.1, fun _ hp ↦ ⟨hp.1, hp.2 ▸ rfl⟩, ?_⟩
        ext x
        simp only [mem_suffixLang, Language.mem_add, Language.mem_iSup, mem_prefixSuffixLang]
        change w <:+ x ↔ (x.length < 2 * w.length ∧ w <:+ x) ∨
          ∃ p : List α × List α, ∃ (_ : p.1.length = w.length ∧ p.2 = w), ∃ y, p.1 ++ y ++ p.2 = x
        constructor
        · intro hsuff
          by_cases hlen : x.length < 2 * w.length
          · exact Or.inl ⟨hlen, hsuff⟩
          · push Not at hlen
            right
            obtain ⟨r, rfl⟩ := hsuff
            have hr_len : w.length ≤ r.length := by simp at hlen; omega
            let u := r.take w.length
            let mid := r.drop w.length
            refine ⟨(u, w), ⟨by simp [u, hr_len], rfl⟩, mid, ?_⟩
            rw [List.take_append_drop]
        · rintro (⟨_, hsuff⟩ | ⟨p, ⟨_, hp2⟩, y, rfl⟩)
          · exact hsuff
          · rw [hp2]
            exact ⟨p.1 ++ y, rfl⟩
    exact boolClosure_subset hgen hD_bool hL
  · rintro ⟨N, E, F, hE, hF, rfl⟩
    have hGD := boolClosure_isBoolClosed
      {L : Language α | ∃ w : List α, L = ({w} : Language α) * ⊤ ∨ L = ⊤ * {w}}
    have hpref_mem : ∀ w : List α, ({w} : Language α) * ⊤ ∈ generalisedDefinite α :=
      fun w ↦ subset_boolClosure _ ⟨w, Or.inl rfl⟩
    have hsuff_mem : ∀ w : List α, (⊤ : Language α) * {w} ∈ generalisedDefinite α :=
      fun w ↦ subset_boolClosure _ ⟨w, Or.inr rfl⟩
    let _ : Fintype α := Fintype.ofFinite α
    have hsing_mem : ∀ w : List α, ({w} : Language α) ∈ generalisedDefinite α := by
      intro w
      have h : ({w} : Language α) =
          ({w} : Language α) * ⊤ -
            ⨆ a ∈ (Finset.univ : Finset α), ({w ++ [a]} : Language α) * ⊤ := by
        ext x
        simp only [Language.mem_singleton, Language.mem_sub, mem_prefixLang, Language.mem_iSup,
          Finset.mem_univ, exists_const]
        constructor
        · rintro rfl
          refine ⟨List.prefix_rfl, ?_⟩
          rintro ⟨a, r, hr⟩
          have hlen := congrArg List.length hr
          simp at hlen
        · rintro ⟨⟨r, rfl⟩, hno⟩
          cases r with
          | nil => simp
          | cons a t =>
            exfalso
            exact hno ⟨a, t, by simp⟩
      rw [h]
      exact hGD.sub_mem (hpref_mem w) (hGD.biSup_mem Finset.univ fun a _ ↦ hpref_mem (w ++ [a]))
    have hfin_mem : ∀ S : Language α, (S : Set (List α)).Finite → S ∈ generalisedDefinite α := by
      intro S hS
      have h : S = ⨆ w ∈ hS.toFinset, ({w} : Language α) := by
        ext x
        simp only [Language.mem_iSup, Language.mem_singleton]
        exact ⟨fun hx ↦ ⟨x, hS.mem_toFinset.mpr hx, rfl⟩,
          fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hS.mem_toFinset.mp hy⟩
      rw [h]
      exact hGD.biSup_mem hS.toFinset fun w _ ↦ hsing_mem w
    have hfin_lt : ∀ k : ℕ, {w : List α | w.length < k}.Finite := by
      intro k
      have hsub : {w : List α | w.length < k} ⊆
          ⋃ j ∈ (Finset.range k : Set ℕ), Set.range (List.ofFn (α := α) (n := j)) := by
        intro w hw
        refine Set.mem_iUnion₂.mpr ⟨w.length, Finset.mem_range.mpr hw, ?_⟩
        exact ⟨fun i ↦ w[i.1], List.ofFn_getElem⟩
      exact (Set.Finite.biUnion (Finset.finite_toSet _) fun j _ ↦ Set.finite_range _).subset hsub
    have hfin_eq : ∀ k : ℕ, {w : List α | w.length = k}.Finite :=
      fun k ↦ (hfin_lt (k + 1)).subset fun _ hw ↦ by simp only [Set.mem_ofPred_eq] at hw ⊢; omega
    have hE_fin : (E : Set (List α)).Finite := (hfin_lt (2 * N)).subset fun w hw ↦ hE w hw
    have hF_fin : F.Finite :=
      ((hfin_eq N).prod (hfin_eq N)).subset fun p hp ↦ ⟨(hF p hp).1, (hF p hp).2⟩
    have huv_mem : ∀ u v : List α, ({u} : Language α) * ⊤ * {v} ∈ generalisedDefinite α := by
      intro u v
      let S : Language α := {w | w.length < u.length + v.length ∧ u <+: w ∧ v <:+ w}
      have hS_fin : (S : Set (List α)).Finite :=
        (hfin_lt (u.length + v.length)).subset fun _ hw ↦ hw.1
      have h : ({u} : Language α) * ⊤ * {v} =
          ((({u} : Language α) * ⊤) ⊓ ((⊤ : Language α) * {v})) - S := by
        ext x
        simp only [mem_prefixSuffixLang, Language.mem_sub, mem_inf_lang, mem_prefixLang,
          mem_suffixLang]
        change (∃ y, u ++ y ++ v = x) ↔ (u <+: x ∧ v <:+ x) ∧ ¬(x.length < u.length + v.length ∧
          u <+: x ∧ v <:+ x)
        constructor
        · rintro ⟨y, rfl⟩
          refine ⟨⟨⟨y ++ v, by rw [List.append_assoc]⟩, ⟨u ++ y, rfl⟩⟩, ?_⟩
          rintro ⟨hlt, _⟩
          simp at hlt
        · rintro ⟨⟨⟨r, hr⟩, ⟨l, hl⟩⟩, hnot⟩
          have hlen : u.length + v.length ≤ x.length := by
            by_contra hlt
            push Not at hlt
            exact hnot ⟨hlt, ⟨r, hr⟩, ⟨l, hl⟩⟩
          refine ⟨(x.drop u.length).take (x.length - u.length - v.length), ?_⟩
          have hu : x.take u.length = u := by rw [← hr, List.take_left]
          have hv : x.drop (x.length - v.length) = v := by
            have hsub : x.length - v.length = l.length := by rw [← hl]; simp
            rw [hsub, ← hl, List.drop_left]
          have hsub : u.length + (x.length - u.length - v.length) = x.length - v.length := by omega
          have hdrop_eq : (x.drop u.length).drop (x.length - u.length - v.length) = v := by
            rw [List.drop_drop, hsub, hv]
          have hmid : (x.drop u.length).take (x.length - u.length - v.length) ++ v =
              x.drop u.length := by
            have := List.take_append_drop (x.length - u.length - v.length) (x.drop u.length)
            rwa [hdrop_eq] at this
          rw [List.append_assoc, hmid]
          have := List.take_append_drop u.length x
          rwa [hu] at this
      rw [h]
      exact hGD.sub_mem (hGD.inf_mem (hpref_mem u) (hsuff_mem v)) (hfin_mem S hS_fin)
    have hU : E + (⨆ p ∈ F, ({p.1} : Language α) * ⊤ * {p.2}) =
        E + ⨆ p ∈ hF_fin.toFinset, ({p.1} : Language α) * ⊤ * {p.2} := by
      ext w
      simp only [Language.mem_add, Language.mem_iSup, Set.Finite.mem_toFinset]
    rw [hU]
    exact hGD.2.2 _ (hfin_mem E hE_fin) _ (hGD.biSup_mem hF_fin.toFinset fun p _ ↦ huv_mem p.1 p.2)

/-! ### 4. Density and `C`-measurability -/

/-- The fraction `|L ∩ A^k| / |A^k|` of words of length `k` belonging to `L`. -/
noncomputable def lengthFreq {α : Type} [Fintype α] (L : Language α) (k : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L).card : ℝ) /
    ((Fintype.card α : ℝ) ^ k)

/-- The `n`-th Cesàro average `(1/n) ∑_{k=0}^{n-1} |L ∩ A^k| / |A^k|`. -/
noncomputable def densityAvg {α : Type} [Fintype α] (L : Language α) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq L k

/-- A language `L` has density `r ∈ ℝ` if the Cesàro averages converge to `r`. -/
def HasDensity {α : Type} [Fintype α] (L : Language α) (r : ℝ) : Prop :=
  Tendsto (densityAvg L) atTop (𝓝 r)

/-- The partial density function `δ_A : Language α → WithBot ℝ`, equal to `↑r` if `HasDensity L r`
and `⊥` otherwise (Section 2.1). -/
noncomputable def density {α : Type} [Fintype α] (L : Language α) : WithBot ℝ := by
  classical
  exact if h : ∃ r : ℝ, HasDensity L r then ((Classical.choose h : ℝ) : WithBot ℝ) else ⊥

/-- A language is null if its density is `0`. -/
def IsNull {α : Type} [Fintype α] (L : Language α) : Prop :=
  HasDensity L 0

/-- A language is co-null if its density is `1`. -/
def IsCoNull {α : Type} [Fintype α] (L : Language α) : Prop :=
  HasDensity L 1

/-- Uniqueness of the density limit. -/
theorem HasDensity.unique {α : Type} [Fintype α] {L : Language α} {r₁ r₂ : ℝ}
    (h₁ : HasDensity L r₁) (h₂ : HasDensity L r₂) : r₁ = r₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `density L = ↑r` if and only if `HasDensity L r`. -/
theorem density_eq_coe_iff {α : Type} [Fintype α] {L : Language α} {r : ℝ} :
    density L = (r : WithBot ℝ) ↔ HasDensity L r := by
  classical
  simp only [density]
  split_ifs with h
  · rw [WithBot.coe_eq_coe]
    constructor
    · rintro rfl; exact Classical.choose_spec h
    · intro hr; exact (Classical.choose_spec h).unique hr
  · exact iff_of_false WithBot.bot_ne_coe (fun hr ↦ h ⟨r, hr⟩)

/-- `density L ≠ ⊥` if and only if `∃ r, HasDensity L r`. -/
theorem density_ne_bot_iff {α : Type} [Fintype α] {L : Language α} :
    density L ≠ ⊥ ↔ ∃ r : ℝ, HasDensity L r := by
  classical
  simp only [density]
  split_ifs with h
  · exact iff_of_true WithBot.coe_ne_bot h
  · exact iff_of_false (fun hc ↦ hc rfl) h

/-- `lengthFreq L k` lies in `[0, 1]`. -/
theorem lengthFreq_nonneg {α : Type} [Fintype α] (L : Language α) (k : ℕ) :
    0 ≤ lengthFreq L k := by
  classical
  unfold lengthFreq
  positivity

/-- `lengthFreq L k ≤ 1` for nonempty finite alphabets. -/
theorem lengthFreq_le_one {α : Type} [Fintype α] [Nonempty α] (L : Language α) (k : ℕ) :
    lengthFreq L k ≤ 1 := by
  classical
  unfold lengthFreq
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := by positivity
  rw [div_le_one hpos]
  have hcard : (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L).card ≤
      Fintype.card (Fin k → α) := Finset.card_filter_le _ _
  have hpow : (Fintype.card (Fin k → α) : ℝ) = (Fintype.card α : ℝ) ^ k := by
    simp
  rw [← hpow]
  exact Nat.cast_le.mpr hcard

/-- Monotonicity of `lengthFreq`. -/
theorem lengthFreq_mono {α : Type} [Fintype α] {K L : Language α} (hKL : K ≤ L) (k : ℕ) :
    lengthFreq K k ≤ lengthFreq L k := by
  classical
  unfold lengthFreq
  gcongr with w
  exact fun hw ↦ hKL hw

/-- Monotonicity of `densityAvg`. -/
theorem densityAvg_mono {α : Type} [Fintype α] {K L : Language α} (hKL : K ≤ L) (n : ℕ) :
    densityAvg K n ≤ densityAvg L n := by
  unfold densityAvg
  gcongr with k _
  exact lengthFreq_mono hKL k

/-- `densityAvg L n` is nonnegative. -/
theorem densityAvg_nonneg {α : Type} [Fintype α] (L : Language α) (n : ℕ) :
    0 ≤ densityAvg L n := by
  unfold densityAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun k _ ↦ lengthFreq_nonneg L k)

/-- `densityAvg L n ≤ 1` for nonempty finite alphabets. -/
theorem densityAvg_le_one {α : Type} [Fintype α] [Nonempty α] (L : Language α) (n : ℕ) :
    densityAvg L n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [densityAvg]
  · unfold densityAvg
    have hsum : ∑ k ∈ Finset.range n, lengthFreq L k ≤ (n : ℝ) := by
      calc
        ∑ k ∈ Finset.range n, lengthFreq L k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ lengthFreq_le_one L k
        _ = (n : ℝ) := by simp
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq L k ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Monotonicity of `HasDensity`. -/
theorem HasDensity.mono {α : Type} [Fintype α] {K L : Language α} {r s : ℝ}
    (hKL : K ≤ L) (hK : HasDensity K r) (hL : HasDensity L s) : r ≤ s :=
  le_of_tendsto_of_tendsto hK hL (Eventually.of_forall (densityAvg_mono hKL))

/-- Density limits lie in `[0, 1]`. -/
theorem HasDensity.nonneg {α : Type} [Fintype α] {L : Language α} {r : ℝ}
    (h : HasDensity L r) : 0 ≤ r :=
  ge_of_tendsto h (Eventually.of_forall (densityAvg_nonneg L))

/-- Density limits are at most `1`. -/
theorem HasDensity.le_one {α : Type} [Fintype α] [Nonempty α] {L : Language α} {r : ℝ}
    (h : HasDensity L r) : r ≤ 1 :=
  le_of_tendsto h (Eventually.of_forall (densityAvg_le_one L))

/-- The `C`-inner density `μ̲_C(L)` taking values in `EReal` (`⊥` if no inner approximant with
density exists, avoiding `ℝ` `sSup ∅ = 0` junk values; Section 2.1). -/
noncomputable def innerDensity {α : Type} [Fintype α]
    (C : Set (Language α)) (L : Language α) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | ∃ K ∈ C, K ≤ L ∧ HasDensity K r})

/-- The `C`-outer density `μ̄_C(L)` taking values in `EReal` (`⊤` if no outer approximant with
density exists, avoiding `ℝ` `sInf ∅ = 0` junk values; Section 2.1). -/
noncomputable def outerDensity {α : Type} [Fintype α]
    (C : Set (Language α)) (L : Language α) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | ∃ K ∈ C, L ≤ K ∧ HasDensity K r})

/-- A language `L` is `C`-measurable if its `C`-inner and `C`-outer densities agree
(Section 2.1). -/
def IsCMeasurable {α : Type} [Fintype α] (C : Set (Language α)) (L : Language α) : Prop :=
  innerDensity C L = outerDensity C L

/-- `Ext(C)`: the class of all `C`-measurable languages (Section 2.2). -/
def ext {α : Type} [Fintype α] (C : Set (Language α)) : Set (Language α) :=
  {L : Language α | IsCMeasurable C L}

/-- `RExt(C)`: the class of all `C`-measurable regular languages (Section 2.2). -/
def rext {α : Type} [Fintype α] (C : Set (Language α)) : Set (Language α) :=
  ext C ∩ {L : Language α | L.IsRegular}

/-- A sequence `(L_n)` in `C` converges to `L` from inner (Section 2.1). -/
def ConvergesFromInner {α : Type} [Fintype α] (C : Set (Language α)) (L : Language α)
    (seq : ℕ → Language α) : Prop :=
  ∃ r : ℝ, HasDensity L r ∧ ∃ f : ℕ → ℝ,
    (∀ n, seq n ∈ C ∧ seq n ≤ L ∧ HasDensity (seq n) (f n)) ∧ Tendsto f atTop (𝓝 r)

/-- A sequence `(L_n)` in `C` converges to `L` from outer (Section 2.1). -/
def ConvergesFromOuter {α : Type} [Fintype α] (C : Set (Language α)) (L : Language α)
    (seq : ℕ → Language α) : Prop :=
  ∃ r : ℝ, HasDensity L r ∧ ∃ f : ℕ → ℝ,
    (∀ n, seq n ∈ C ∧ L ≤ seq n ∧ HasDensity (seq n) (f n)) ∧ Tendsto f atTop (𝓝 r)

/-- Always `innerDensity C L ≤ outerDensity C L`. -/
theorem innerDensity_le_outerDensity {α : Type} [Fintype α]
    (C : Set (Language α)) (L : Language α) :
    innerDensity C L ≤ outerDensity C L := by
  apply sSup_le
  rintro _ ⟨r₁, ⟨K₁, _, hK₁L, hr₁⟩, rfl⟩
  apply le_sInf
  rintro _ ⟨r₂, ⟨K₂, _, hLK₂, hr₂⟩, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hr₁.mono (hK₁L.trans hLK₂) hr₂)

/-- `ε`-`δ` characterization of `C`-measurability: `L` is `C`-measurable iff for every `ε > 0`
there exist `K, M ∈ C` with `K ≤ L ≤ M` and `δ(M) - δ(K) < ε`. -/
theorem isCMeasurable_iff_forall_eps {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} {L : Language α} :
    IsCMeasurable C L ↔
      ∀ ε : ℝ, 0 < ε → ∃ K ∈ C, ∃ M ∈ C, K ≤ L ∧ L ≤ M ∧
        ∃ rK rM : ℝ, HasDensity K rK ∧ HasDensity M rM ∧ rM - rK < ε := by
  let S₁ : Set EReal := (fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | ∃ K ∈ C, K ≤ L ∧ HasDensity K r}
  let S₂ : Set EReal := (fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | ∃ M ∈ C, L ≤ M ∧ HasDensity M r}
  have hS₁_le : ∀ x ∈ S₁, x ≤ (1 : EReal) := by
    rintro _ ⟨r, ⟨K, _, _, hr⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hr.le_one
  have hS₂_ge : ∀ x ∈ S₂, (0 : EReal) ≤ x := by
    rintro _ ⟨r, ⟨M, _, _, hr⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hr.nonneg
  constructor
  · intro hmeas ε hε
    have hS₁_ne : S₁.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hbot : innerDensity C L = ⊥ := by simp [innerDensity, S₁, h]
      have hge0 : (0 : EReal) ≤ outerDensity C L := le_sInf hS₂_ge
      rw [← hmeas, hbot] at hge0
      exact not_lt.mpr hge0 (EReal.bot_lt_coe 0)
    have hS₂_ne : S₂.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have htop : outerDensity C L = ⊤ := by simp [outerDensity, S₂, h]
      have hle1 : innerDensity C L ≤ (1 : EReal) := sSup_le hS₁_le
      rw [hmeas, htop] at hle1
      exact not_lt.mpr hle1 (EReal.coe_lt_top 1)
    have h0le : (0 : EReal) ≤ innerDensity C L := by
      obtain ⟨_, ⟨r, ⟨K, hKC, hKL, hr⟩, rfl⟩⟩ := hS₁_ne
      exact le_trans (EReal.coe_le_coe_iff.mpr hr.nonneg)
        (le_sSup ⟨r, ⟨K, hKC, hKL, hr⟩, rfl⟩)
    have hle1 : innerDensity C L ≤ (1 : EReal) := sSup_le hS₁_le
    have hne_bot : innerDensity C L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0le)
    have hne_top : innerDensity C L ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle1 (EReal.coe_lt_top 1))
    set r : ℝ := (innerDensity C L).toReal
    have hr_eq : (r : EReal) = innerDensity C L := EReal.coe_toReal hne_top hne_bot
    have hlt_sup : ((r - ε / 2 : ℝ) : EReal) < sSup S₁ := by
      change ((r - ε / 2 : ℝ) : EReal) < innerDensity C L
      rw [← hr_eq, EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨_, ⟨rK, ⟨K, hKC, hKL, hrK⟩, rfl⟩, hKgt⟩ := lt_sSup_iff.mp hlt_sup
    have hinf_lt : sInf S₂ < ((r + ε / 2 : ℝ) : EReal) := by
      change outerDensity C L < ((r + ε / 2 : ℝ) : EReal)
      rw [← hmeas, ← hr_eq, EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨_, ⟨rM, ⟨M, hMC, hLM, hrM⟩, rfl⟩, hMlt⟩ := sInf_lt_iff.mp hinf_lt
    rw [EReal.coe_lt_coe_iff] at hKgt hMlt
    exact ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, by linarith⟩
  · intro h
    apply le_antisymm (innerDensity_le_outerDensity C L)
    by_contra hlt
    push Not at hlt
    obtain ⟨K₀, hK₀C, M₀, hM₀C, hK₀L, hLM₀, rK₀, rM₀, hrK₀, hrM₀, _⟩ := h 1 zero_lt_one
    have h1_ge : (0 : EReal) ≤ innerDensity C L :=
      le_trans (EReal.coe_le_coe_iff.mpr hrK₀.nonneg)
        (le_sSup ⟨rK₀, ⟨K₀, hK₀C, hK₀L, hrK₀⟩, rfl⟩)
    have h1_le : innerDensity C L ≤ (1 : EReal) := sSup_le hS₁_le
    have h2_ge : (0 : EReal) ≤ outerDensity C L := le_sInf hS₂_ge
    have h2_le : outerDensity C L ≤ (1 : EReal) :=
      le_trans (sInf_le ⟨rM₀, ⟨M₀, hM₀C, hLM₀, hrM₀⟩, rfl⟩)
        (EReal.coe_le_coe_iff.mpr hrM₀.le_one)
    have h1_eq : ((innerDensity C L).toReal : EReal) = innerDensity C L :=
      EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt h1_le (EReal.coe_lt_top 1)))
        (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h1_ge))
    have h2_eq : ((outerDensity C L).toReal : EReal) = outerDensity C L :=
      EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt h2_le (EReal.coe_lt_top 1)))
        (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h2_ge))
    have hreal_lt : (innerDensity C L).toReal < (outerDensity C L).toReal := by
      rw [← EReal.coe_lt_coe_iff, h1_eq, h2_eq]
      exact hlt
    set ε := (outerDensity C L).toReal - (innerDensity C L).toReal
    have hε : 0 < ε := sub_pos.mpr hreal_lt
    obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ := h ε hε
    have hrK_le : rK ≤ (innerDensity C L).toReal := by
      rw [← EReal.coe_le_coe_iff, h1_eq]
      exact le_sSup ⟨rK, ⟨K, hKC, hKL, hrK⟩, rfl⟩
    have hrM_ge : (outerDensity C L).toReal ≤ rM := by
      rw [← EReal.coe_le_coe_iff, h2_eq]
      exact sInf_le ⟨rM, ⟨M, hMC, hLM, hrM⟩, rfl⟩
    linarith

/-- Every `C`-measurable language has a density, equal to its common inner/outer density. -/
theorem hasDensity_of_isCMeasurable {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} {L : Language α} (h : IsCMeasurable C L) :
    HasDensity L (innerDensity C L).toReal := by
  have hiff := isCMeasurable_iff_forall_eps.mp h
  rw [HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ := hiff (ε / 3) (by linarith)
  have h1_le : innerDensity C L ≤ (1 : EReal) :=
    sSup_le fun _ ⟨_, ⟨_, _, _, hr⟩, hrfl⟩ ↦ hrfl ▸ EReal.coe_le_coe_iff.mpr hr.le_one
  have h1_ge : (0 : EReal) ≤ innerDensity C L :=
    le_trans (EReal.coe_le_coe_iff.mpr hrK.nonneg)
      (le_sSup ⟨rK, ⟨K, hKC, hKL, hrK⟩, rfl⟩)
  have h1_eq : ((innerDensity C L).toReal : EReal) = innerDensity C L :=
    EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt h1_le (EReal.coe_lt_top 1)))
      (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h1_ge))
  have hrK_le : rK ≤ (innerDensity C L).toReal := by
    rw [← EReal.coe_le_coe_iff, h1_eq]
    exact le_sSup ⟨rK, ⟨K, hKC, hKL, hrK⟩, rfl⟩
  have hrM_ge : (innerDensity C L).toReal ≤ rM := by
    rw [← EReal.coe_le_coe_iff, h1_eq, h]
    exact sInf_le ⟨rM, ⟨M, hMC, hLM, hrM⟩, rfl⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hrK) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrM) (ε / 3) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hK_dist := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hM_dist := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq] at hK_dist hM_dist ⊢
  have hle1 := densityAvg_mono hKL n
  have hle2 := densityAvg_mono hLM n
  rw [abs_lt] at hK_dist hM_dist ⊢
  constructor <;> linarith

/-- Equivalence between `C`-measurability and existence of inner and outer convergent sequences
in `C` (Section 2.1, Definition). -/
theorem isCMeasurable_iff_exists_inner_outer {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} {L : Language α} :
    IsCMeasurable C L ↔
      (∃ seqI, ConvergesFromInner C L seqI) ∧ (∃ seqO, ConvergesFromOuter C L seqO) := by
  constructor
  · intro hmeas
    have hL := hasDensity_of_isCMeasurable hmeas
    set r := (innerDensity C L).toReal
    have hchoose : ∀ n : ℕ, ∃ K ∈ C, ∃ M ∈ C, K ≤ L ∧ L ≤ M ∧
        ∃ rK rM : ℝ, HasDensity K rK ∧ HasDensity M rM ∧ rM - rK < 1 / ((n : ℝ) + 1) :=
      fun n ↦ isCMeasurable_iff_forall_eps.mp hmeas (1 / ((n : ℝ) + 1)) (by positivity)
    let seqI : ℕ → Language α := fun n ↦ Classical.choose (hchoose n)
    let seqO : ℕ → Language α := fun n ↦ Classical.choose (Classical.choose_spec (hchoose n)).2
    have hspec : ∀ n : ℕ, seqI n ∈ C ∧ seqO n ∈ C ∧ seqI n ≤ L ∧ L ≤ seqO n ∧
        ∃ rK rM : ℝ, HasDensity (seqI n) rK ∧ HasDensity (seqO n) rM ∧
          rM - rK < 1 / ((n : ℝ) + 1) := by
      intro n
      have h1 := Classical.choose_spec (hchoose n)
      have h2 := Classical.choose_spec h1.2
      exact ⟨h1.1, h2.1, h2.2⟩
    let fI : ℕ → ℝ := fun n ↦ Classical.choose (hspec n).2.2.2.2
    let fO : ℕ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hspec n).2.2.2.2)
    have hf : ∀ n : ℕ, HasDensity (seqI n) (fI n) ∧ HasDensity (seqO n) (fO n) ∧
        fO n - fI n < 1 / ((n : ℝ) + 1) := by
      intro n
      exact Classical.choose_spec (Classical.choose_spec (hspec n).2.2.2.2)
    have hI_le : ∀ n, fI n ≤ r := fun n ↦ (hf n).1.mono (hspec n).2.2.1 hL
    have hr_le : ∀ n, r ≤ fO n := fun n ↦ hL.mono (hspec n).2.2.2.1 (hf n).2.1
    have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htendI : Tendsto fI atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1))
        (h := fun _ ↦ r) ?_ tendsto_const_nhds (fun n ↦ by linarith [hr_le n, (hf n).2.2]) hI_le
      simpa using tendsto_const_nhds.sub htend0
    have htendO : Tendsto fO atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ r)
        (h := fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) tendsto_const_nhds ?_ hr_le
        (fun n ↦ by linarith [hI_le n, (hf n).2.2])
      simpa using tendsto_const_nhds.add htend0
    exact ⟨⟨seqI, r, hL, fI, fun n ↦ ⟨(hspec n).1, (hspec n).2.2.1, (hf n).1⟩, htendI⟩,
      ⟨seqO, r, hL, fO, fun n ↦ ⟨(hspec n).2.1, (hspec n).2.2.2.1, (hf n).2.1⟩, htendO⟩⟩
  · rintro ⟨⟨seqI, r₁, hL₁, fI, hfI, htendI⟩, ⟨seqO, r₂, hL₂, fO, hfO, htendO⟩⟩
    have hr : r₁ = r₂ := hL₁.unique hL₂
    subst hr
    rw [isCMeasurable_iff_forall_eps]
    intro ε hε
    have hdiff : Tendsto (fun n ↦ fO n - fI n) atTop (𝓝 0) := by
      simpa using htendO.sub htendI
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hdiff ε hε)
    have hlt : fO n - fI n < ε := by
      have hdist := hn n le_rfl
      rw [Real.dist_eq, sub_zero] at hdist
      exact (abs_lt.mp hdist).2
    exact ⟨seqI n, (hfI n).1, seqO n, (hfO n).1, (hfI n).2.1, (hfO n).2.1,
      fI n, fO n, (hfI n).2.2, (hfO n).2.2, hlt⟩

/-- Characterization of `HasDensity`. -/
theorem hasDensity_iff {α : Type} [Fintype α] {L : Language α} {r : ℝ} :
    HasDensity L r ↔ Tendsto (densityAvg L) atTop (𝓝 r) :=
  Iff.rfl

/-- Explicit formula for `lengthFreq L k`. -/
theorem lengthFreq_eq {α : Type} [Fintype α] (L : Language α) (k : ℕ) [DecidablePred (· ∈ L)] :
    lengthFreq L k =
      ((Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L).card : ℝ) /
        ((Fintype.card α : ℝ) ^ k) := by
  classical
  unfold lengthFreq
  congr 1
  congr 1
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Explicit formula for `densityAvg L n`. -/
theorem densityAvg_eq {α : Type} [Fintype α] (L : Language α) (n : ℕ) :
    densityAvg L n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq L k := by
  rfl

/-- Functional formula for `densityAvg L`. -/
theorem densityAvg_fun_eq {α : Type} [Fintype α] (L : Language α) :
    densityAvg L = fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq L k := by
  rfl

/-- Characterization of `IsNull`. -/
theorem isNull_iff {α : Type} [Fintype α] {L : Language α} :
    IsNull L ↔ HasDensity L 0 :=
  Iff.rfl

/-- Characterization of `IsCoNull`. -/
theorem isCoNull_iff {α : Type} [Fintype α] {L : Language α} :
    IsCoNull L ↔ HasDensity L 1 :=
  Iff.rfl

/-- Membership in `ext C`. -/
theorem mem_ext_iff {α : Type} [Fintype α] {C : Set (Language α)} {L : Language α} :
    L ∈ ext C ↔ IsCMeasurable C L :=
  Iff.rfl

/-- Membership in `rext C`. -/
theorem mem_rext_iff {α : Type} [Fintype α] {C : Set (Language α)} {L : Language α} :
    L ∈ rext C ↔ IsCMeasurable C L ∧ L.IsRegular :=
  Iff.rfl

/-- Characterization of `IsBoolClosed`. -/
theorem isBoolClosed_iff {α : Type} {C : Set (Language α)} :
    IsBoolClosed C ↔
      (0 : Language α) ∈ C ∧ (∀ L ∈ C, Lᶜ ∈ C) ∧ (∀ L₁ ∈ C, ∀ L₂ ∈ C, L₁ + L₂ ∈ C) :=
  Iff.rfl

/-- Characterization of `IsLocalVariety`. -/
theorem isLocalVariety_iff {α : Type} {C : Set (Language α)} :
    IsLocalVariety C ↔
      (∀ L ∈ C, L.IsRegular) ∧ IsBoolClosed C ∧
        (∀ L ∈ C, ∀ u : List α, L.leftQuotient u ∈ C ∧ rightQuotient L u ∈ C) :=
  Iff.rfl

/-- Characterization of `ConvergesFromInner`. -/
theorem convergesFromInner_iff {α : Type} [Fintype α] {C : Set (Language α)} {L : Language α}
    {seq : ℕ → Language α} :
    ConvergesFromInner C L seq ↔
      ∃ r : ℝ, HasDensity L r ∧ ∃ f : ℕ → ℝ,
        (∀ n, seq n ∈ C ∧ seq n ≤ L ∧ HasDensity (seq n) (f n)) ∧ Tendsto f atTop (𝓝 r) :=
  Iff.rfl

/-- Characterization of `ConvergesFromOuter`. -/
theorem convergesFromOuter_iff {α : Type} [Fintype α] {C : Set (Language α)} {L : Language α}
    {seq : ℕ → Language α} :
    ConvergesFromOuter C L seq ↔
      ∃ r : ℝ, HasDensity L r ∧ ∃ f : ℕ → ℝ,
        (∀ n, seq n ∈ C ∧ L ≤ seq n ∧ HasDensity (seq n) (f n)) ∧ Tendsto f atTop (𝓝 r) :=
  Iff.rfl

/-- Membership in `generalisedDefinite`. -/
theorem mem_generalisedDefinite_iff_boolClosure {α : Type} {L : Language α} :
    L ∈ generalisedDefinite α ↔
      L ∈ boolClosure {K : Language α | ∃ w : List α, K = ({w} : Language α) * ⊤ ∨ K = ⊤ * {w}} :=
  Iff.rfl

/-- Membership in `groupLang`. -/
theorem mem_groupLang_iff {α : Type} {L : Language α} :
    L ∈ groupLang α ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G), Recognizes G L :=
  Iff.rfl

/-- Membership in `commGroupLang`. -/
theorem mem_commGroupLang_iff {α : Type} {L : Language α} :
    L ∈ commGroupLang α ↔ ∃ (G : Type) (_ : CommGroup G) (_ : Finite G), Recognizes G L :=
  Iff.rfl

/-- Membership in `gnilLe`. -/
theorem mem_gnilLe_iff {α : Type} {n : ℕ} {L : Language α} :
    L ∈ gnilLe α n ↔
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
        Group.nilpotencyClass G ≤ n ∧ Recognizes G L :=
  Iff.rfl

/-- Membership in `gsolLe`. -/
theorem mem_gsolLe_iff {α : Type} {n : ℕ} {L : Language α} :
    L ∈ gsolLe α n ↔
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
        derivedLength G ≤ n ∧ Recognizes G L :=
  Iff.rfl

/-- Membership in `HasGDNormalForm`. -/
theorem hasGDNormalForm_iff {α : Type} {L : Language α} {N : ℕ} :
    HasGDNormalForm L N ↔
      ∃ (E : Language α) (F : Set (List α × List α)),
        (∀ w ∈ E, w.length < 2 * N) ∧
        (∀ p ∈ F, p.1.length = N ∧ p.2.length = N) ∧
        L = E + ⨆ p ∈ F, ({p.1} : Language α) * ⊤ * {p.2} :=
  Iff.rfl

end Papers.arxiv_2506_14134
