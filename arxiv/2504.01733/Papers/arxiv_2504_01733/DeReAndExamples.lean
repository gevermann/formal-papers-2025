module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.Syntax
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Epistemic De Re / De Dicto, Generalized Skill Variants, and Benchmark Models

This module formalizes:
* Section 2.6, Proposition `prop:de-re-de-dicto` (`main.tex:731`): expressibility of de dicto,
  implicit de re, and explicit de re knowledge (including a counterexample showing that the
  auxiliary agent `c` in part (3) must satisfy `c ≠ a` in addition to not occurring in `φ`).
* Section 2.5 (`main.tex:655-704`): fuzzy skill sets and lattice-valued weighted Kripke models.
* Section 2.4 (`main.tex:523-653`): the 5-world model of Figure 1 and its separation of de dicto,
  implicit de re, and explicit de re knowledge.
-/

public section

namespace Papers.arxiv_2504_01733

universe u v

/-! ### Section 2.6: Epistemic de re and de dicto (Proposition `prop:de-re-de-dicto`) -/

/-- De dicto knowledge: agent `a` knows, with her current skills, that there exists a skill set `S`
such that with `S` added, `φ` holds (`main.tex:717`). -/
@[expose] def DeDictoKnowledge {W : Type u} (M : WeightedModel W) (w : W) (a : ℕ)
    (φ : Formula) : Prop :=
  ∀ u : W, M.C a ⊆ M.E w u → ∃ S : Set ℕ, Models (M.withUpdUnion a S) u φ

/-- Implicit de re knowledge: there exists a skill set `S` such that agent `a`, upon adding `S` to
her skill set, knows that `φ` holds (`main.tex:721`). -/
@[expose] def ImplicitDeReKnowledge {W : Type u} (M : WeightedModel W) (w : W) (a : ℕ)
    (φ : Formula) : Prop :=
  ∃ S : Set ℕ, ∀ u : W, updUnion M.C a S a ⊆ M.E w u → Models (M.withUpdUnion a S) u φ

/-- Explicit de re knowledge: there exists a skill set `S` such that agent `a` knows, with her
current skills, that with `S` added, `φ` holds (`main.tex:725`). -/
@[expose] def ExplicitDeReKnowledge {W : Type u} (M : WeightedModel W) (w : W) (a : ℕ)
    (φ : Formula) : Prop :=
  ∃ S : Set ℕ, ∀ u : W, M.C a ⊆ M.E w u → Models (M.withUpdUnion a S) u φ

/-- **Proposition `prop:de-re-de-dicto` (1)** (`main.tex:733`):
de dicto knowledge is expressed by `K_a ♢⁺_a φ`. -/
theorem prop_deDicto {W : Type u} (M : WeightedModel W) (w : W) (a : ℕ) (φ : Formula) :
    Models M w (.know a (Formula.diaPlus a φ)) ↔ DeDictoKnowledge M w a φ := by
  simp only [Models_know, models_diaPlus, DeDictoKnowledge]

/-- **Proposition `prop:de-re-de-dicto` (2)** (`main.tex:734`):
implicit de re knowledge is expressed by `♢⁺_a K_a φ`. -/
theorem prop_implicitDeRe {W : Type u} (M : WeightedModel W) (w : W) (a : ℕ) (φ : Formula) :
    Models M w (Formula.diaPlus a (.know a φ)) ↔ ImplicitDeReKnowledge M w a φ := by
  simp only [models_diaPlus, Models_know, ImplicitDeReKnowledge, WeightedModel.withUpdUnion_def,
    WeightedModel.withCap_E, WeightedModel.withCap_C]

/-- **Proposition `prop:de-re-de-dicto` (3)** (`main.tex:735`):
explicit de re knowledge is expressed by `(≡_a)_c ♢⁺_c K_a (≡_c)_a φ`, for an agent `c ≠ a`
not occurring in `φ`. -/
theorem prop_explicitDeRe {W : Type u} (M : WeightedModel W) (w : W) (a c : ℕ) (φ : Formula)
    (hca : c ≠ a) (hc : φ.occursAgent c = false) :
    Models M w (.learn a c (Formula.diaPlus c (.know a (.learn c a φ)))) ↔
      ExplicitDeReKnowledge M w a φ := by
  simp only [Models_learn, Models_know, models_diaPlus, ExplicitDeReKnowledge,
    WeightedModel.withUpdLearn_def, WeightedModel.withUpdUnion_def, WeightedModel.withCap_E,
    WeightedModel.withCap_C, WeightedModel.withCap_withCap]
  refine exists_congr fun S => ?_
  have hac : updUnion (updLearn M.C c a) c S a = M.C a := by
    simp [updUnion_def, updLearn_def, hca.symm]
  rw [hac]
  refine forall₂_congr fun u _ => ?_
  apply models_withCap_congr
  intro x hx
  have hxc : x ≠ c := by
    intro h
    subst h
    simp [hc] at hx
  by_cases hxa : x = a
  · subst hxa
    simp [updLearn_def, updUnion_def]
  · simp [updLearn_def, updUnion_def, hxa, hxc]

/-- Counterexample showing that `c ≠ a` is necessary in Proposition `prop:de-re-de-dicto`(3) when
`a` does not occur in `φ`: for `φ = p₀` and `c = a = 0`, the formula `(≡_a)_a ♢⁺_a K_a (≡_a)_a p₀`
holds at `w₀` in a 2-world model whereas explicit de re knowledge fails. -/
theorem prop_explicitDeRe_counterexample_eq :
    ∃ (M : WeightedModel Bool) (w : Bool),
      (Formula.atom 0).occursAgent 0 = false ∧
      Models M w (.learn 0 0 (Formula.diaPlus 0 (.know 0 (.learn 0 0 (.atom 0))))) ∧
      ¬ ExplicitDeReKnowledge M w 0 (.atom 0) := by
  let M : WeightedModel Bool :=
    { nonempty := ⟨true⟩
      E := fun w u => if w = u then {0} else ∅
      C := fun _ => ∅
      val := fun w => if w then {0} else ∅
      positivity := fun w u h => by
        exfalso
        have h1 : (1 : ℕ) ∈ (Set.univ : Set ℕ) := trivial
        rw [← h] at h1
        split_ifs at h1 <;> simp at h1
      symmetry := fun w u => by
        by_cases h : w = u
        · subst h; rfl
        · simp [h, Ne.symm h] }
  refine ⟨M, true, rfl, ?_, ?_⟩
  · simp only [Models_learn, Models_know, Models_atom, models_diaPlus,
      WeightedModel.withUpdLearn_def, WeightedModel.withUpdUnion_def,
      WeightedModel.withCap_E, WeightedModel.withCap_C, WeightedModel.withCap_val,
      WeightedModel.withCap_withCap]
    refine ⟨{0}, fun u hu => ?_⟩
    cases u with
    | true => simp [M]
    | false =>
      have h0 : (0 : ℕ) ∈ updUnion (updLearn M.C 0 0) 0 {0} 0 := by simp [updUnion_def]
      have := hu h0
      simp [M] at this
  · intro ⟨S, hS⟩
    have hfalse := hS false (by simp [M])
    simp [Models_atom, WeightedModel.withUpdUnion_def, M] at hfalse

/-! ### Section 2.5: Fuzzy skill sets and lattice-valued weighted Kripke models -/

/-- A fuzzy skill set `X = (Sk, μ_X)` with membership function `μ_X : Sk → [0, 1]`
(`main.tex:662`). -/
@[ext]
structure FuzzySkillSet where
  /-- Membership degree function `μ : ℕ → [0, 1]`. -/
  mem : ℕ → Set.Icc (0 : ℝ) 1

namespace FuzzySkillSet

/-- Fuzzy subset ordering `S ⊆ T ↔ ∀ s, μ_S(s) ≤ μ_T(s)` (`main.tex:665`). -/
@[expose] def le (S T : FuzzySkillSet) : Prop :=
  ∀ s : ℕ, (S.mem s : ℝ) ≤ (T.mem s : ℝ)

/-- Fuzzy union `(S ∪ T)(s) = max(μ_S(s), μ_T(s))` (`main.tex:666`). -/
@[expose] def union (S T : FuzzySkillSet) : FuzzySkillSet where
  mem s := ⟨max (S.mem s).1 (T.mem s).1,
    le_max_of_le_left (S.mem s).2.1, max_le (S.mem s).2.2 (T.mem s).2.2⟩

/-- Fuzzy intersection `(S ∩ T)(s) = min(μ_S(s), μ_T(s))` (`main.tex:667`). -/
@[expose] def inter (S T : FuzzySkillSet) : FuzzySkillSet where
  mem s := ⟨min (S.mem s).1 (T.mem s).1,
    le_min (S.mem s).2.1 (T.mem s).2.1, min_le_of_left_le (S.mem s).2.2⟩

/-- Fuzzy complement `S̄(s) = 1 - μ_S(s)` (`main.tex:671`). -/
@[expose] def compl (S : FuzzySkillSet) : FuzzySkillSet where
  mem s := ⟨1 - (S.mem s).1, by linarith [(S.mem s).2.2], by linarith [(S.mem s).2.1]⟩

/-- Fuzzy difference `S \ T = S ∩ T̄` (`main.tex:668`). -/
@[expose] def sdiff (S T : FuzzySkillSet) : FuzzySkillSet :=
  inter S (compl T)

/-- Standard lattice structure on fuzzy skill sets (`main.tex:703`). -/
instance : Lattice FuzzySkillSet where
  le := FuzzySkillSet.le
  le_refl S s := le_rfl
  le_trans S T U hST hTU s := (hST s).trans (hTU s)
  le_antisymm S T hST hTS := by
    ext s
    exact le_antisymm (hST s) (hTS s)
  sup := FuzzySkillSet.union
  le_sup_left S T s := le_max_left _ _
  le_sup_right S T s := le_max_right _ _
  sup_le S T U hSU hTU s := max_le (hSU s) (hTU s)
  inf := FuzzySkillSet.inter
  inf_le_left S T s := min_le_left _ _
  inf_le_right S T s := min_le_right _ _
  le_inf S T U hST hSU s := le_min (hST s) (hSU s)

end FuzzySkillSet

/-- Lattice-valued weighted Kripke model `M = (W, E, C, β)` over a lattice `(L, ≤)`
(`main.tex:675-703`). -/
structure LatticeModel (W : Type u) (L : Type v) [Lattice L] where
  nonempty : Nonempty W
  /-- Edge weight `E : W × W → L`. -/
  E : W → W → L
  /-- Capability assignment `C : Ag → L`. -/
  C : ℕ → L
  /-- Valuation `β : W → ℘(Pr)`. -/
  val : W → Set ℕ
  /-- Symmetry: `E(w, u) = E(u, w)`. -/
  symmetry : ∀ w u, E w u = E u w

namespace LatticeModel

variable {W : Type u} {L : Type v} [Lattice L]

/-- Join of capabilities across a nonempty group `G`: `⨆_{a ∈ G} C(a)`. -/
@[expose] def groupSup (M : LatticeModel W L) (G : AgentGroup) : L :=
  G.2.foldl (fun acc a => acc ⊔ M.C a) (M.C G.1)

/-- Meet of capabilities across a nonempty group `G`: `⨅_{a ∈ G} C(a)`. -/
@[expose] def groupInf (M : LatticeModel W L) (G : AgentGroup) : L :=
  G.2.foldl (fun acc a => acc ⊓ M.C a) (M.C G.1)

theorem groupSup_le_iff (M : LatticeModel W L) (G : AgentGroup) (x : L) :
    M.groupSup G ≤ x ↔ ∀ a ∈ G.toList, M.C a ≤ x := by
  have hfold : ∀ (l : List ℕ) (acc : L),
      l.foldl (fun y a => y ⊔ M.C a) acc ≤ x ↔ acc ≤ x ∧ ∀ a ∈ l, M.C a ≤ x := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, ih, sup_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
  simpa [groupSup, AgentGroup.toList_def] using hfold G.2 (M.C G.1)

theorem le_groupInf_iff (M : LatticeModel W L) (G : AgentGroup) (x : L) :
    x ≤ M.groupInf G ↔ ∀ a ∈ G.toList, x ≤ M.C a := by
  have hfold : ∀ (l : List ℕ) (acc : L),
      x ≤ l.foldl (fun y a => y ⊓ M.C a) acc ↔ x ≤ acc ∧ ∀ a ∈ l, x ≤ M.C a := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, ih, le_inf_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
  simpa [groupInf, AgentGroup.toList_def] using hfold G.2 (M.C G.1)

/-- Replace the capability function of a lattice model. -/
@[expose] def withCap (M : LatticeModel W L) (C' : ℕ → L) : LatticeModel W L where
  nonempty := M.nonempty
  E := M.E
  C := C'
  val := M.val
  symmetry := M.symmetry

/-- One-step `G`-accessibility in a lattice model. -/
@[expose] def gStep (M : LatticeModel W L) (G : AgentGroup) (w u : W) : Prop :=
  ∃ a ∈ G.toList, M.C a ≤ M.E w u

/-- `G`-path reachability in a lattice model. -/
@[expose] def GPath (M : LatticeModel W L) (G : AgentGroup) (w u : W) : Prop :=
  Relation.TransGen (M.gStep G) w u

end LatticeModel

/-- Semantics of formulas in a lattice model `(W, E, C, β)` over `(L, ≤)` (`main.tex:683-702`),
with a skill-list embedding `embed : List ℕ → L` for syntactic update modalities. -/
@[expose] def LatticeModels {W : Type u} {L : Type v} [Lattice L] (embed : List ℕ → L)
    (M : LatticeModel W L) (w : W) : Formula → Prop
  | .atom p => p ∈ M.val w
  | .neg ψ => ¬ LatticeModels embed M w ψ
  | .imp ψ χ => LatticeModels embed M w ψ → LatticeModels embed M w χ
  | .know a ψ => ∀ u : W, M.C a ≤ M.E w u → LatticeModels embed M u ψ
  | .common G ψ => ∀ u : W, M.GPath G w u → LatticeModels embed M u ψ
  | .distrib G ψ => ∀ u : W, M.groupSup G ≤ M.E w u → LatticeModels embed M u ψ
  | .every G ψ => ∀ a ∈ G.toList, ∀ u : W, M.C a ≤ M.E w u → LatticeModels embed M u ψ
  | .field G ψ => ∀ u : W, M.groupInf G ≤ M.E w u → LatticeModels embed M u ψ
  | .upskill S a ψ =>
    LatticeModels embed (M.withCap fun x => if x = a then M.C a ⊔ embed S else M.C x) w ψ
  | .downskill S a ψ =>
    LatticeModels embed (M.withCap fun x => if x = a then M.C a ⊓ embed S else M.C x) w ψ
  | .reskill S a ψ =>
    LatticeModels embed (M.withCap fun x => if x = a then embed S else M.C x) w ψ
  | .learn b a ψ =>
    LatticeModels embed (M.withCap fun x => if x = a then M.C b else M.C x) w ψ
  | .boxPlus a ψ =>
    ∀ S : L, LatticeModels embed (M.withCap fun x => if x = a then M.C a ⊔ S else M.C x) w ψ
  | .boxMinus a ψ =>
    ∀ S : L, LatticeModels embed (M.withCap fun x => if x = a then M.C a ⊓ S else M.C x) w ψ
  | .boxReskill a ψ =>
    ∀ S : L, LatticeModels embed (M.withCap fun x => if x = a then S else M.C x) w ψ
  | .univ ψ => ∀ u : W, LatticeModels embed M u ψ

/-- View a classical `WeightedModel W` as a `LatticeModel W (Set ℕ)` (`main.tex:703`). -/
@[expose] def WeightedModel.toLatticeModel {W : Type u} (M : WeightedModel W) :
    LatticeModel W (Set ℕ) where
  nonempty := M.nonempty
  E := M.E
  C := M.C
  val := M.val
  symmetry := M.symmetry

/-- Feature mask for all operators except downskilling (`-`, `⊟`). -/
@[expose] def LangMask.LNoDown : LangMask :=
  { hasC := true, hasD := true, hasE := true, hasF := true,
    hasUp := true, hasDown := false, hasReskill := true, hasLearn := true,
    hasBoxPlus := true, hasBoxMinus := false, hasBoxReskill := true, hasU := true }

/-- Classical weighted models are a special case of lattice models (`L = Set ℕ`) for all formulas
without downskilling (`-`, `⊟`), matching `main.tex:703`. -/
theorem latticeModels_toLatticeModel_iff {W : Type u} (M : WeightedModel W) (w : W) (φ : Formula)
    (hdown : φ.inLang LangMask.LNoDown = true) :
    LatticeModels (fun S => ({s | s ∈ S} : Set ℕ)) M.toLatticeModel w φ ↔ Models M w φ := by
  induction φ generalizing M w with
  | atom _ => rfl
  | neg ψ ih => exact not_congr (ih M w hdown)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hdown
    exact imp_congr (ih₁ M w hdown.1) (ih₂ M w hdown.2)
  | know a ψ ih =>
    simp only [LatticeModels, Models_know, WeightedModel.toLatticeModel]
    exact forall₂_congr fun u _ => ih M u hdown
  | common G ψ ih =>
    simp only [Formula.inLang_common, LangMask.LNoDown, Bool.true_and] at hdown
    simp only [LatticeModels, Models_common]
    exact forall₂_congr fun u _ => ih M u hdown
  | distrib G ψ ih =>
    simp only [Formula.inLang_distrib, LangMask.LNoDown, Bool.true_and] at hdown
    simp only [LatticeModels, Models_distrib]
    have hsup : M.toLatticeModel.groupSup G = M.groupUnionCap G := by
      ext s
      have hfold : ∀ (l : List ℕ) (acc : Set ℕ),
          s ∈ l.foldl (fun y a => y ∪ M.C a) acc ↔ s ∈ acc ∨ ∃ a ∈ l, s ∈ M.C a := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons a l ih' =>
          intro acc
          simp only [List.foldl_cons, ih', Set.mem_union, List.mem_cons, exists_eq_or_imp, or_assoc]
      simpa [LatticeModel.groupSup, WeightedModel.toLatticeModel, WeightedModel.groupUnionCap_def,
        AgentGroup.toList_def] using hfold G.2 (M.C G.1)
    rw [hsup]
    exact forall₂_congr fun u _ => ih M u hdown
  | every G ψ ih =>
    simp only [Formula.inLang_every, LangMask.LNoDown, Bool.true_and] at hdown
    simp only [LatticeModels, Models_every, WeightedModel.toLatticeModel]
    exact forall₂_congr fun a _ => forall₂_congr fun u _ => ih M u hdown
  | field G ψ ih =>
    simp only [Formula.inLang_field, LangMask.LNoDown, Bool.true_and] at hdown
    simp only [LatticeModels, Models_field]
    have hinf : M.toLatticeModel.groupInf G = M.groupInterCap G := by
      ext s
      have hfold : ∀ (l : List ℕ) (acc : Set ℕ),
          s ∈ l.foldl (fun y a => y ∩ M.C a) acc ↔ s ∈ acc ∧ ∀ a ∈ l, s ∈ M.C a := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons a l ih' =>
          intro acc
          simp only [List.foldl_cons, ih', Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp,
            and_assoc]
      simpa [LatticeModel.groupInf, WeightedModel.toLatticeModel, WeightedModel.groupInterCap_def,
        AgentGroup.toList_def] using hfold G.2 (M.C G.1)
    rw [hinf]
    exact forall₂_congr fun u _ => ih M u hdown
  | upskill S a ψ ih =>
    simp only [Formula.inLang_upskill, LangMask.LNoDown, Bool.true_and] at hdown
    exact ih (M.withUpdUnion a {s | s ∈ S}) w hdown
  | downskill _ _ _ => simp [LangMask.LNoDown] at hdown
  | reskill S a ψ ih =>
    simp only [Formula.inLang_reskill, LangMask.LNoDown, Bool.true_and] at hdown
    exact ih (M.withUpdAssign a {s | s ∈ S}) w hdown
  | learn b a ψ ih =>
    simp only [Formula.inLang_learn, LangMask.LNoDown, Bool.true_and] at hdown
    exact ih (M.withUpdLearn a b) w hdown
  | boxPlus a ψ ih =>
    simp only [Formula.inLang_boxPlus, LangMask.LNoDown, Bool.true_and] at hdown
    exact forall_congr' fun S => ih (M.withUpdUnion a S) w hdown
  | boxMinus _ _ => simp [LangMask.LNoDown] at hdown
  | boxReskill a ψ ih =>
    simp only [Formula.inLang_boxReskill, LangMask.LNoDown, Bool.true_and] at hdown
    exact forall_congr' fun S => ih (M.withUpdAssign a S) w hdown
  | univ ψ ih =>
    simp only [Formula.inLang_univ, LangMask.LNoDown, Bool.true_and] at hdown
    exact forall_congr' fun u => ih M u hdown

/-! ### Section 2.4: Concrete 5-world model and de re / de dicto separations -/

/-- Edge function for the 5-world model of Section 2.4 (`main.tex:528-537`), with worlds
`0..4` standing for `w₁..w₅` and skills `1..4` standing for `s₁..s₄`. -/
@[expose] def fig1Edge : Fin 5 → Fin 5 → Set ℕ
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
    {1, 2, 3, 4}
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨2, _⟩ => {1, 4}
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨1, _⟩ => {1, 2, 3}
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => ∅
  | ⟨0, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => {1}
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => {2, 3}
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => {4}
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨3, _⟩ => {2, 3, 4}

/-- The 5-world weighted Kripke model `M` of Section 2.4 / Figure 1 (`main.tex:524-553`), with
agents `0 = a`, `1 = b`, `2 = c`, skills `1..4 = s₁..s₄`, and atoms `1..4 = p₁..p₄`. -/
@[expose] def fig1Model : WeightedModel (Fin 5) where
  nonempty := ⟨0⟩
  E := fig1Edge
  C := fun
    | 0 => {1, 2, 3}
    | 1 => {2, 3, 4}
    | 2 => {4}
    | _ => ∅
  val := fun
    | ⟨0, _⟩ => {1, 2}
    | ⟨1, _⟩ => {1, 3}
    | ⟨2, _⟩ => {1, 2, 4}
    | ⟨3, _⟩ => {3, 4}
    | ⟨4, _⟩ => {1, 3, 4}
  positivity := fun w u h => by
    exfalso
    have h0 : (0 : ℕ) ∈ (Set.univ : Set ℕ) := trivial
    rw [← h] at h0
    fin_cases w <;> fin_cases u <;> simp [fig1Edge] at h0
  symmetry := fun w u => by
    fin_cases w <;> fin_cases u <;> rfl

/-- Section 2.4 item (12) (`main.tex:638`): `M, w₅ ⊧̸ K_a ♢⁺_a p₄`. -/
theorem fig1_not_deDicto_p4 : ¬ DeDictoKnowledge fig1Model ⟨4, by omega⟩ 0 (.atom 4) := by
  intro h
  have h14 : fig1Model.C 0 ⊆ fig1Model.E ⟨4, by omega⟩ ⟨1, by omega⟩ := by
    simp [fig1Model, fig1Edge]
  rcases h ⟨1, by omega⟩ h14 with ⟨S, hS⟩
  simp [Models_atom, WeightedModel.withUpdUnion_def, fig1Model] at hS

/-- Section 2.4 item (13) (`main.tex:640`): `M, w₅ ⊨ ♢⁺_a K_a p₄`. -/
theorem fig1_implicitDeRe_p4 : ImplicitDeReKnowledge fig1Model ⟨4, by omega⟩ 0 (.atom 4) := by
  refine ⟨{4}, fun u hu => ?_⟩
  have h4 : (4 : ℕ) ∈ fig1Model.E ⟨4, by omega⟩ u := hu (by simp [updUnion_def])
  have h1 : (1 : ℕ) ∈ fig1Model.E ⟨4, by omega⟩ u := hu (by simp [updUnion_def, fig1Model])
  fin_cases u <;> simp [fig1Model, fig1Edge] at h4 h1 ⊢
  · simp [Models_atom, WeightedModel.withUpdUnion_def]
  · simp [Models_atom, WeightedModel.withUpdUnion_def]

/-- Section 2.4 item (14) (`main.tex:642`): explicit de re knowledge of `p₄` fails at `w₅`. -/
theorem fig1_not_explicitDeRe_p4 : ¬ ExplicitDeReKnowledge fig1Model ⟨4, by omega⟩ 0 (.atom 4) := by
  intro ⟨S, hS⟩
  have h14 : fig1Model.C 0 ⊆ fig1Model.E ⟨4, by omega⟩ ⟨1, by omega⟩ := by
    simp [fig1Model, fig1Edge]
  have hfalse := hS ⟨1, by omega⟩ h14
  simp [Models_atom, WeightedModel.withUpdUnion_def, fig1Model] at hfalse

/-- Separating formula `ψ = (p₄ ∧ ¬K_a p₄) ∨ (¬p₄ ∧ K_a ¬p₄)` from Section 2.4 items (15)–(17)
(`main.tex:644-648`). -/
@[expose] def sepFormula : Formula :=
  Formula.or
    (Formula.and (.atom 4) (.neg (.know 0 (.atom 4))))
    (Formula.and (.neg (.atom 4)) (.know 0 (.neg (.atom 4))))

/-- Section 2.4 item (15) (`main.tex:644`): de dicto knowledge of `sepFormula` holds at `w₅`. -/
theorem fig1_deDicto_sep : DeDictoKnowledge fig1Model ⟨4, by omega⟩ 0 sepFormula := by
  intro u hu
  have h1 : (1 : ℕ) ∈ fig1Model.E ⟨4, by omega⟩ u := hu (by simp [fig1Model])
  have h2 : (2 : ℕ) ∈ fig1Model.E ⟨4, by omega⟩ u := hu (by simp [fig1Model])
  fin_cases u
  · simp [fig1Model, fig1Edge] at h2
  · refine ⟨{4}, ?_⟩
    rw [sepFormula, models_or]
    right
    rw [models_and]
    refine ⟨by simp [Models_neg, Models_atom, WeightedModel.withUpdUnion_def, fig1Model], ?_⟩
    intro v hv
    have hv4 : (4 : ℕ) ∈ fig1Model.E ⟨1, by omega⟩ v :=
      hv (by simp [WeightedModel.withUpdUnion_def, updUnion_def])
    have hv2 : (2 : ℕ) ∈ fig1Model.E ⟨1, by omega⟩ v :=
      hv (by simp [WeightedModel.withUpdUnion_def, updUnion_def, fig1Model])
    fin_cases v <;> simp [fig1Model, fig1Edge] at hv4 hv2
    simp [Models_neg, Models_atom, WeightedModel.withUpdUnion_def, fig1Model]
  · simp [fig1Model, fig1Edge] at h2
  · simp [fig1Model, fig1Edge] at h1
  · refine ⟨∅, ?_⟩
    rw [sepFormula, models_or]
    left
    rw [models_and]
    refine ⟨by simp [Models_atom, WeightedModel.withUpdUnion_def, fig1Model], ?_⟩
    intro hK
    have h14 : updUnion fig1Model.C 0 ∅ 0 ⊆ fig1Model.E ⟨4, by omega⟩ ⟨1, by omega⟩ := by
      simp [updUnion_def, fig1Model, fig1Edge]
    have hfalse := hK ⟨1, by omega⟩ h14
    simp [Models_atom, WeightedModel.withUpdUnion_def, fig1Model] at hfalse

/-- Section 2.4 item (17) (`main.tex:648`): explicit de re knowledge of `sepFormula` fails at `w₅`,
separating de dicto from explicit de re knowledge. -/
theorem fig1_not_explicitDeRe_sep :
    ¬ ExplicitDeReKnowledge fig1Model ⟨4, by omega⟩ 0 sepFormula := by
  intro ⟨S, hS⟩
  have hw2 : Models (fig1Model.withUpdUnion 0 S) ⟨1, by omega⟩ sepFormula :=
    hS ⟨1, by omega⟩ (by simp [fig1Model, fig1Edge])
  have hw5 : Models (fig1Model.withUpdUnion 0 S) ⟨4, by omega⟩ sepFormula :=
    hS ⟨4, by omega⟩ (by simp [fig1Model, fig1Edge])
  rw [sepFormula, models_or, models_and, models_and] at hw2 hw5
  have hp4_w2 : ¬ Models (fig1Model.withUpdUnion 0 S) ⟨1, by omega⟩ (.atom 4) := by
    simp [Models_atom, WeightedModel.withUpdUnion_def, fig1Model]
  have hp4_w5 : Models (fig1Model.withUpdUnion 0 S) ⟨4, by omega⟩ (.atom 4) := by
    simp [Models_atom, WeightedModel.withUpdUnion_def, fig1Model]
  have hK2 : Models (fig1Model.withUpdUnion 0 S) ⟨1, by omega⟩ (.know 0 (.neg (.atom 4))) :=
    (hw2.resolve_left fun h => hp4_w2 h.1).2
  have hnotK5 : ¬ Models (fig1Model.withUpdUnion 0 S) ⟨4, by omega⟩ (.know 0 (.atom 4)) :=
    (hw5.resolve_right fun h => h.1 hp4_w5).2
  have hnotSub : ¬ updUnion fig1Model.C 0 S 0 ⊆ fig1Model.E ⟨1, by omega⟩ ⟨4, by omega⟩ := by
    intro hsub
    exact hK2 ⟨4, by omega⟩ hsub hp4_w5
  apply hnotK5
  intro v hv
  have h1 : (1 : ℕ) ∈ fig1Model.E ⟨4, by omega⟩ v :=
    hv (by simp [WeightedModel.withUpdUnion_def, updUnion_def, fig1Model])
  have h2 : (2 : ℕ) ∈ fig1Model.E ⟨4, by omega⟩ v :=
    hv (by simp [WeightedModel.withUpdUnion_def, updUnion_def, fig1Model])
  fin_cases v
  · simp [fig1Model, fig1Edge] at h2
  · exfalso
    apply hnotSub
    simpa [WeightedModel.withUpdUnion_def, fig1Model, fig1Edge] using hv
  · simp [fig1Model, fig1Edge] at h2
  · simp [fig1Model, fig1Edge] at h1
  · exact hp4_w5

end Papers.arxiv_2504_01733
