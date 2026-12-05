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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Basic

/-!
# Syntax and Semantics of Epistemic Logic with Skills

This module formalizes Section 2.1 (Syntax) and Section 2.2 (Semantics) of Liang and Wáng,
*Epistemic Skills: Reasoning about Knowledge and Oblivion* (`arXiv:2504.01733`), together with
the universal modality `U` introduced in Section 4.2.

Following Convention 1, the sets of atomic propositions `Pr`, agents `Ag`, and epistemic skills
`Sk` are taken to be countably infinite (`ℕ`), and finite nonempty groups of agents `Gr` are
represented by `AgentGroup := ℕ × List ℕ` (a head agent paired with a finite list of additional
agents).
-/

public section

namespace Papers.arxiv_2504_01733

universe u

/-! ### Finite nonempty groups of agents -/

/-- A finite nonempty group of agents, represented by its first member and remaining members. -/
abbrev AgentGroup := ℕ × List ℕ

namespace AgentGroup

/-- The nonempty list of agents belonging to `G`. -/
@[expose] def toList (G : AgentGroup) : List ℕ := G.1 :: G.2

/-- A singleton group `{a}`. -/
@[expose] def singleton (a : ℕ) : AgentGroup := (a, [])

/-- Union of two finite nonempty groups. -/
@[expose] def union (G H : AgentGroup) : AgentGroup := (G.1, G.2 ++ H.toList)

/-- Insert an agent `c` into a finite nonempty group `G`. -/
@[expose] def insert (c : ℕ) (G : AgentGroup) : AgentGroup := (c, G.toList)

/-- Map a function over the agents of a group. -/
@[expose] def map (f : ℕ → ℕ) (G : AgentGroup) : AgentGroup := (f G.1, G.2.map f)

/-- Number of agent symbols listed in `G`. -/
@[expose] def length (G : AgentGroup) : ℕ := G.2.length + 1

theorem toList_ne_nil (G : AgentGroup) : G.toList ≠ [] := List.cons_ne_nil _ _

@[simp]
theorem mem_toList_singleton {a b : ℕ} : b ∈ (singleton a).toList ↔ b = a := by
  simp [singleton, toList]

@[simp]
theorem mem_toList_union {a : ℕ} {G H : AgentGroup} :
    a ∈ (union G H).toList ↔ a ∈ G.toList ∨ a ∈ H.toList := by
  simp [union, toList, or_assoc]

@[simp]
theorem mem_toList_insert {a c : ℕ} {G : AgentGroup} :
    a ∈ (insert c G).toList ↔ a = c ∨ a ∈ G.toList := by
  simp [insert, toList]

@[simp]
theorem mem_toList_map {f : ℕ → ℕ} {G : AgentGroup} {b : ℕ} :
    b ∈ (G.map f).toList ↔ ∃ a ∈ G.toList, f a = b := by
  simp [map, toList, eq_comm]

end AgentGroup

/-! ### Formulas and sublanguages (Section 2.1 & Section 4.2) -/

/-- Formulas of the full language `L_{CDEF+-=≡\boxplus\boxminus\Box U}`.
Atomic propositions, agents, and epistemic skills are indexed by `ℕ`. -/
inductive Formula where
  | atom (p : ℕ)
  | neg (φ : Formula)
  | imp (φ ψ : Formula)
  | know (a : ℕ) (φ : Formula)
  | common (G : AgentGroup) (φ : Formula)
  | distrib (G : AgentGroup) (φ : Formula)
  | every (G : AgentGroup) (φ : Formula)
  | field (G : AgentGroup) (φ : Formula)
  | upskill (S : List ℕ) (a : ℕ) (φ : Formula)
  | downskill (S : List ℕ) (a : ℕ) (φ : Formula)
  | reskill (S : List ℕ) (a : ℕ) (φ : Formula)
  | learn (b a : ℕ) (φ : Formula)
  | boxPlus (a : ℕ) (φ : Formula)
  | boxMinus (a : ℕ) (φ : Formula)
  | boxReskill (a : ℕ) (φ : Formula)
  | univ (φ : Formula)
  deriving DecidableEq, Repr, Inhabited

namespace Formula

/-- Canonical falsity `⊥ := ¬(p₀ → p₀)`. -/
@[expose] def bot : Formula := .neg (.imp (.atom 0) (.atom 0))

/-- Canonical truth `⊤ := ¬⊥`. -/
@[expose] def top : Formula := .neg bot

/-- Classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
@[expose] def and (φ ψ : Formula) : Formula := .neg (.imp φ (.neg ψ))

/-- Classical disjunction `φ ∨ ψ := ¬φ → ψ`. -/
@[expose] def or (φ ψ : Formula) : Formula := .imp (.neg φ) ψ

/-- Classical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : Formula) : Formula := and (.imp φ ψ) (.imp ψ φ)

/-- Dual individual knowledge modality `K̂_a φ := ¬K_a ¬φ`. -/
@[expose] def hatK (a : ℕ) (φ : Formula) : Formula := .neg (.know a (.neg φ))

/-- Dual upskilling quantifier `♢⁺_a φ := ¬⊞_a ¬φ`. -/
@[expose] def diaPlus (a : ℕ) (φ : Formula) : Formula := .neg (.boxPlus a (.neg φ))

/-- Dual downskilling quantifier `♢⁻_a φ := ¬⊟_a ¬φ`. -/
@[expose] def diaMinus (a : ℕ) (φ : Formula) : Formula := .neg (.boxMinus a (.neg φ))

/-- Dual reskilling quantifier `◇_a φ := ¬□_a ¬φ`. -/
@[expose] def diaReskill (a : ℕ) (φ : Formula) : Formula := .neg (.boxReskill a (.neg φ))

/-- Finite conjunction over a list of formulas. -/
@[expose] def bigAnd : List Formula → Formula
  | [] => top
  | [φ] => φ
  | φ :: fs => and φ (bigAnd fs)

/-- Finite disjunction over a list of formulas. -/
@[expose] def bigOr : List Formula → Formula
  | [] => bot
  | [φ] => φ
  | φ :: fs => or φ (bigOr fs)

/-- Iterated mutual knowledge `E_G^n φ` (with `n ≥ 1` corresponding to `iterE G n φ`). -/
@[expose] def iterE (G : AgentGroup) : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => .every G (iterE G n φ)

/-- Iterated individual knowledge `K_a^n φ` (`K_a^0 φ := φ`, `K_a^{n+1} φ := K_a K_a^n φ`). -/
@[expose] def iterK (a : ℕ) : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => .know a (iterK a n φ)

/-- Formula length `|φ|` as defined in Convention `sec:inputsize` (`main.tex:782-791, 1656`). -/
@[expose] def len : Formula → ℕ
  | .atom _ => 1
  | .neg ψ => ψ.len + 1
  | .imp ψ χ => ψ.len + χ.len + 3
  | .know _ ψ => ψ.len + 2
  | .common G ψ => ψ.len + 2 * G.length + 2
  | .distrib G ψ => ψ.len + 2 * G.length + 2
  | .every G ψ => ψ.len + 2 * G.length + 2
  | .field G ψ => ψ.len + 2 * G.length + 2
  | .upskill S _ ψ => 2 * S.length + ψ.len + 5
  | .downskill S _ ψ => 2 * S.length + ψ.len + 5
  | .reskill S _ ψ => 2 * S.length + ψ.len + 5
  | .learn _ _ ψ => ψ.len + 5
  | .boxPlus _ ψ => ψ.len + 2
  | .boxMinus _ ψ => ψ.len + 2
  | .boxReskill _ ψ => ψ.len + 2
  | .univ ψ => ψ.len + 1

/-- Modal nesting depth of a formula. -/
@[expose] def modalDepth : Formula → ℕ
  | .atom _ => 0
  | .neg ψ => ψ.modalDepth
  | .imp ψ χ => max ψ.modalDepth χ.modalDepth
  | .know _ ψ => ψ.modalDepth + 1
  | .common _ ψ => ψ.modalDepth + 1
  | .distrib _ ψ => ψ.modalDepth + 1
  | .every _ ψ => ψ.modalDepth + 1
  | .field _ ψ => ψ.modalDepth + 1
  | .upskill _ _ ψ => ψ.modalDepth + 1
  | .downskill _ _ ψ => ψ.modalDepth + 1
  | .reskill _ _ ψ => ψ.modalDepth + 1
  | .learn _ _ ψ => ψ.modalDepth + 1
  | .boxPlus _ ψ => ψ.modalDepth + 1
  | .boxMinus _ ψ => ψ.modalDepth + 1
  | .boxReskill _ ψ => ψ.modalDepth + 1
  | .univ ψ => ψ.modalDepth + 1

theorem modalDepth_lt_len (φ : Formula) : φ.modalDepth < φ.len := by
  induction φ with
  | atom _ => simp [modalDepth, len]
  | neg ψ ih => simp only [modalDepth, len]; omega
  | imp ψ χ ih₁ ih₂ => simp only [modalDepth, len]; omega
  | _ => simp only [modalDepth, len]; omega

/-- Whether agent `c` occurs syntactically in `φ`. -/
@[expose] def occursAgent (c : ℕ) : Formula → Bool
  | .atom _ => false
  | .neg ψ => ψ.occursAgent c
  | .imp ψ χ => ψ.occursAgent c || χ.occursAgent c
  | .know a ψ => decide (a = c) || ψ.occursAgent c
  | .common G ψ => decide (c ∈ G.toList) || ψ.occursAgent c
  | .distrib G ψ => decide (c ∈ G.toList) || ψ.occursAgent c
  | .every G ψ => decide (c ∈ G.toList) || ψ.occursAgent c
  | .field G ψ => decide (c ∈ G.toList) || ψ.occursAgent c
  | .upskill _ a ψ => decide (a = c) || ψ.occursAgent c
  | .downskill _ a ψ => decide (a = c) || ψ.occursAgent c
  | .reskill _ a ψ => decide (a = c) || ψ.occursAgent c
  | .learn b a ψ => decide (b = c) || decide (a = c) || ψ.occursAgent c
  | .boxPlus a ψ => decide (a = c) || ψ.occursAgent c
  | .boxMinus a ψ => decide (a = c) || ψ.occursAgent c
  | .boxReskill a ψ => decide (a = c) || ψ.occursAgent c
  | .univ ψ => ψ.occursAgent c

/-- List of all agents appearing in `φ`. -/
@[expose] def agents : Formula → List ℕ
  | .atom _ => []
  | .neg ψ => ψ.agents
  | .imp ψ χ => ψ.agents ++ χ.agents
  | .know a ψ => a :: ψ.agents
  | .common G ψ => G.toList ++ ψ.agents
  | .distrib G ψ => G.toList ++ ψ.agents
  | .every G ψ => G.toList ++ ψ.agents
  | .field G ψ => G.toList ++ ψ.agents
  | .upskill _ a ψ => a :: ψ.agents
  | .downskill _ a ψ => a :: ψ.agents
  | .reskill _ a ψ => a :: ψ.agents
  | .learn b a ψ => b :: a :: ψ.agents
  | .boxPlus a ψ => a :: ψ.agents
  | .boxMinus a ψ => a :: ψ.agents
  | .boxReskill a ψ => a :: ψ.agents
  | .univ ψ => ψ.agents

theorem mem_agents_iff_occursAgent {c : ℕ} {φ : Formula} :
    c ∈ φ.agents ↔ φ.occursAgent c = true := by
  induction φ with
  | atom _ => simp [agents, occursAgent]
  | neg ψ ih => simpa [agents, occursAgent] using ih
  | imp ψ χ ih₁ ih₂ => simp [agents, occursAgent, ih₁, ih₂]
  | know a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | common G ψ ih => simp [agents, occursAgent, ih]
  | distrib G ψ ih => simp [agents, occursAgent, ih]
  | every G ψ ih => simp [agents, occursAgent, ih]
  | field G ψ ih => simp [agents, occursAgent, ih]
  | upskill _ a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | downskill _ a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | reskill _ a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | learn b a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | boxPlus a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | boxMinus a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | boxReskill a ψ ih =>
    simp only [agents, occursAgent, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, ih]
    tauto
  | univ ψ ih => simpa [agents, occursAgent] using ih

/-- List of all skills explicitly appearing in update modalities of `φ`. -/
@[expose] def skills : Formula → List ℕ
  | .atom _ => []
  | .neg ψ => ψ.skills
  | .imp ψ χ => ψ.skills ++ χ.skills
  | .know _ ψ => ψ.skills
  | .common _ ψ => ψ.skills
  | .distrib _ ψ => ψ.skills
  | .every _ ψ => ψ.skills
  | .field _ ψ => ψ.skills
  | .upskill S _ ψ => S ++ ψ.skills
  | .downskill S _ ψ => S ++ ψ.skills
  | .reskill S _ ψ => S ++ ψ.skills
  | .learn _ _ ψ => ψ.skills
  | .boxPlus _ ψ => ψ.skills
  | .boxMinus _ ψ => ψ.skills
  | .boxReskill _ ψ => ψ.skills
  | .univ ψ => ψ.skills

/-- List of all atomic propositions appearing in `φ`. -/
@[expose] def atoms : Formula → List ℕ
  | .atom p => [p]
  | .neg ψ => ψ.atoms
  | .imp ψ χ => ψ.atoms ++ χ.atoms
  | .know _ ψ => ψ.atoms
  | .common _ ψ => ψ.atoms
  | .distrib _ ψ => ψ.atoms
  | .every _ ψ => ψ.atoms
  | .field _ ψ => ψ.atoms
  | .upskill _ _ ψ => ψ.atoms
  | .downskill _ _ ψ => ψ.atoms
  | .reskill _ _ ψ => ψ.atoms
  | .learn _ _ ψ => ψ.atoms
  | .boxPlus _ ψ => ψ.atoms
  | .boxMinus _ ψ => ψ.atoms
  | .boxReskill _ ψ => ψ.atoms
  | .univ ψ => ψ.atoms

/-- List of all groups explicitly appearing in group-knowledge modalities of `φ`. -/
@[expose] def explicitGroups : Formula → List AgentGroup
  | .atom _ => []
  | .neg ψ => ψ.explicitGroups
  | .imp ψ χ => ψ.explicitGroups ++ χ.explicitGroups
  | .know _ ψ => ψ.explicitGroups
  | .common G ψ => G :: ψ.explicitGroups
  | .distrib G ψ => G :: ψ.explicitGroups
  | .every G ψ => G :: ψ.explicitGroups
  | .field G ψ => G :: ψ.explicitGroups
  | .upskill _ _ ψ => ψ.explicitGroups
  | .downskill _ _ ψ => ψ.explicitGroups
  | .reskill _ _ ψ => ψ.explicitGroups
  | .learn _ _ ψ => ψ.explicitGroups
  | .boxPlus _ ψ => ψ.explicitGroups
  | .boxMinus _ ψ => ψ.explicitGroups
  | .boxReskill _ ψ => ψ.explicitGroups
  | .univ ψ => ψ.explicitGroups

/-- Groups `G_φ` of Convention `conv:agents`: explicit groups in `φ` together with singletons
`{a}` for each agent `a` appearing in `φ`. -/
@[expose] def groups (φ : Formula) : List AgentGroup :=
  φ.explicitGroups ++ φ.agents.map AgentGroup.singleton

/-- Groups appearing in `E_G` or `C_G` modalities in `φ` (set `A_φ` of Definition `def:trans-e`). -/
@[expose] def ecGroups : Formula → List AgentGroup
  | .atom _ => []
  | .neg ψ => ψ.ecGroups
  | .imp ψ χ => ψ.ecGroups ++ χ.ecGroups
  | .know _ ψ => ψ.ecGroups
  | .common G ψ => G :: ψ.ecGroups
  | .distrib _ ψ => ψ.ecGroups
  | .every G ψ => G :: ψ.ecGroups
  | .field _ ψ => ψ.ecGroups
  | .upskill _ _ ψ => ψ.ecGroups
  | .downskill _ _ ψ => ψ.ecGroups
  | .reskill _ _ ψ => ψ.ecGroups
  | .learn _ _ ψ => ψ.ecGroups
  | .boxPlus _ ψ => ψ.ecGroups
  | .boxMinus _ ψ => ψ.ecGroups
  | .boxReskill _ ψ => ψ.ecGroups
  | .univ ψ => ψ.ecGroups

/-- All subformulas of `φ`. -/
@[expose] def subformulas : Formula → List Formula
  | .atom p => [.atom p]
  | .neg ψ => .neg ψ :: ψ.subformulas
  | .imp ψ χ => .imp ψ χ :: (ψ.subformulas ++ χ.subformulas)
  | .know a ψ => .know a ψ :: ψ.subformulas
  | .common G ψ => .common G ψ :: ψ.subformulas
  | .distrib G ψ => .distrib G ψ :: ψ.subformulas
  | .every G ψ => .every G ψ :: ψ.subformulas
  | .field G ψ => .field G ψ :: ψ.subformulas
  | .upskill S a ψ => .upskill S a ψ :: ψ.subformulas
  | .downskill S a ψ => .downskill S a ψ :: ψ.subformulas
  | .reskill S a ψ => .reskill S a ψ :: ψ.subformulas
  | .learn b a ψ => .learn b a ψ :: ψ.subformulas
  | .boxPlus a ψ => .boxPlus a ψ :: ψ.subformulas
  | .boxMinus a ψ => .boxMinus a ψ :: ψ.subformulas
  | .boxReskill a ψ => .boxReskill a ψ :: ψ.subformulas
  | .univ ψ => .univ ψ :: ψ.subformulas

theorem self_mem_subformulas (φ : Formula) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Closure `cl(φ) = {ψ, ¬ψ | ψ subformula of φ} ∪ {⊤, ⊥}` (Definition `def:closure`). -/
@[expose] def closure (φ : Formula) : List Formula :=
  top :: bot :: φ.subformulas.flatMap fun ψ => [ψ, .neg ψ]

theorem self_mem_closure (φ : Formula) : φ ∈ φ.closure := by
  simp only [closure, List.mem_cons, List.mem_flatMap]
  right; right
  exact ⟨φ, self_mem_subformulas φ, by simp⟩

end Formula

/-! ### Sublanguage feature masks (the 2048 logics of Section 2.1 and `U`-extensions) -/

/-- Feature mask specifying which optional modalities belong to a sublanguage extending `L`. -/
@[ext]
structure LangMask where
  /-- Include common knowledge operator `C_G`. -/
  hasC : Bool := false
  /-- Include distributed knowledge operator `D_G`. -/
  hasD : Bool := false
  /-- Include general (everybody) knowledge operator `E_G`. -/
  hasE : Bool := false
  /-- Include field knowledge operator `F_G`. -/
  hasF : Bool := false
  /-- Include upskilling operator `[a⁺ S]`. -/
  hasUp : Bool := false
  /-- Include downskilling operator `[a⁻ S]`. -/
  hasDown : Bool := false
  /-- Include reskilling operator `[a = S]`. -/
  hasReskill : Bool := false
  /-- Include learning operator `[a ← b]`. -/
  hasLearn : Bool := false
  /-- Include upskilling quantifier `[a⁺]`. -/
  hasBoxPlus : Bool := false
  /-- Include downskilling quantifier `[a⁻]`. -/
  hasBoxMinus : Bool := false
  /-- Include reskilling quantifier `[a*]`. -/
  hasBoxReskill : Bool := false
  /-- Include global (universal) modality `U`. -/
  hasU : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace LangMask

/-- Componentwise inclusion `m₁ ≤ m₂` of language feature masks. -/
@[expose] def subset (m₁ m₂ : LangMask) : Prop :=
  (m₁.hasC = true → m₂.hasC = true) ∧
  (m₁.hasD = true → m₂.hasD = true) ∧
  (m₁.hasE = true → m₂.hasE = true) ∧
  (m₁.hasF = true → m₂.hasF = true) ∧
  (m₁.hasUp = true → m₂.hasUp = true) ∧
  (m₁.hasDown = true → m₂.hasDown = true) ∧
  (m₁.hasReskill = true → m₂.hasReskill = true) ∧
  (m₁.hasLearn = true → m₂.hasLearn = true) ∧
  (m₁.hasBoxPlus = true → m₂.hasBoxPlus = true) ∧
  (m₁.hasBoxMinus = true → m₂.hasBoxMinus = true) ∧
  (m₁.hasBoxReskill = true → m₂.hasBoxReskill = true) ∧
  (m₁.hasU = true → m₂.hasU = true)

/-- Base multi-agent epistemic language `L`. -/
@[expose] def L : LangMask := {}

/-- Language `L_C`. -/
@[expose] def LC : LangMask := { hasC := true }

/-- Language `L_D`. -/
@[expose] def LD : LangMask := { hasD := true }

/-- Language `L_{DEF}`. -/
@[expose] def LDEF : LangMask := { hasD := true, hasE := true, hasF := true }

/-- Language `L_{CDEF}`. -/
@[expose] def LCDEF : LangMask := { hasC := true, hasD := true, hasE := true, hasF := true }

/-- Language `L_{CDEF+-=≡}` (all group knowledge and update modalities, no quantifiers). -/
@[expose] def LCDEFUpdates : LangMask :=
  { hasC := true, hasD := true, hasE := true, hasF := true,
    hasUp := true, hasDown := true, hasReskill := true, hasLearn := true }

/-- Full Section 2 language `L_{CDEF+-=≡\boxplus\boxminus\Box}` (without `U`). -/
@[expose] def LFull : LangMask :=
  { hasC := true, hasD := true, hasE := true, hasF := true,
    hasUp := true, hasDown := true, hasReskill := true, hasLearn := true,
    hasBoxPlus := true, hasBoxMinus := true, hasBoxReskill := true }

/-- Language `L_{\boxplus}`. -/
@[expose] def LBoxPlus : LangMask := { hasBoxPlus := true }

/-- Language `L_{\boxminus}`. -/
@[expose] def LBoxMinus : LangMask := { hasBoxMinus := true }

/-- Language `L_{\Box}`. -/
@[expose] def LBoxReskill : LangMask := { hasBoxReskill := true }

/-- Language `L_U`. -/
@[expose] def LU : LangMask := { hasU := true }

/-- Language `L_{CU}`. -/
@[expose] def LCU : LangMask := { hasC := true, hasU := true }

/-- Language `L_{CDEFU}`. -/
@[expose] def LCDEFU : LangMask :=
  { hasC := true, hasD := true, hasE := true, hasF := true, hasU := true }

/-- Whether a mask includes at least one quantifier modality (`⊞`, `⊟`, or `□`). -/
@[expose] def hasQuantifier (m : LangMask) : Prop :=
  m.hasBoxPlus = true ∨ m.hasBoxMinus = true ∨ m.hasBoxReskill = true

end LangMask

/-- Decidable membership of a formula in the sublanguage specified by `m`. -/
@[expose] def Formula.inLang (m : LangMask) : Formula → Bool
  | .atom _ => true
  | .neg ψ => ψ.inLang m
  | .imp ψ χ => ψ.inLang m && χ.inLang m
  | .know _ ψ => ψ.inLang m
  | .common _ ψ => m.hasC && ψ.inLang m
  | .distrib _ ψ => m.hasD && ψ.inLang m
  | .every _ ψ => m.hasE && ψ.inLang m
  | .field _ ψ => m.hasF && ψ.inLang m
  | .upskill _ _ ψ => m.hasUp && ψ.inLang m
  | .downskill _ _ ψ => m.hasDown && ψ.inLang m
  | .reskill _ _ ψ => m.hasReskill && ψ.inLang m
  | .learn _ _ ψ => m.hasLearn && ψ.inLang m
  | .boxPlus _ ψ => m.hasBoxPlus && ψ.inLang m
  | .boxMinus _ ψ => m.hasBoxMinus && ψ.inLang m
  | .boxReskill _ ψ => m.hasBoxReskill && ψ.inLang m
  | .univ ψ => m.hasU && ψ.inLang m

theorem Formula.inLang_mono {m₁ m₂ : LangMask} (h : m₁.subset m₂) {φ : Formula}
    (hφ : φ.inLang m₁ = true) : φ.inLang m₂ = true := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih => exact ih hφ
  | imp ψ χ ih₁ ih₂ =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | know _ ψ ih => exact ih hφ
  | common _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.1 hφ.1, ih hφ.2⟩
  | distrib _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.1 hφ.1, ih hφ.2⟩
  | every _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.1 hφ.1, ih hφ.2⟩
  | field _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.1 hφ.1, ih hφ.2⟩
  | upskill _ _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | downskill _ _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | reskill _ _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | learn _ _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | boxPlus _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | boxMinus _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | boxReskill _ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.2.2.2.2.2.1 hφ.1, ih hφ.2⟩
  | univ ψ ih =>
    simp only [inLang, Bool.and_eq_true] at hφ ⊢
    exact ⟨h.2.2.2.2.2.2.2.2.2.2.2 hφ.1, ih hφ.2⟩

theorem Formula.inLang_bot (m : LangMask) : Formula.bot.inLang m = true := rfl
theorem Formula.inLang_top (m : LangMask) : Formula.top.inLang m = true := rfl

theorem Formula.inLang_and {m : LangMask} {φ ψ : Formula}
    (h₁ : φ.inLang m = true) (h₂ : ψ.inLang m = true) : (φ.and ψ).inLang m = true := by
  simp [and, inLang, h₁, h₂]

theorem Formula.inLang_or {m : LangMask} {φ ψ : Formula}
    (h₁ : φ.inLang m = true) (h₂ : ψ.inLang m = true) : (φ.or ψ).inLang m = true := by
  simp [or, inLang, h₁, h₂]

theorem Formula.inLang_iff {m : LangMask} {φ ψ : Formula}
    (h₁ : φ.inLang m = true) (h₂ : ψ.inLang m = true) : (φ.iff ψ).inLang m = true := by
  simp [iff, and, inLang, h₁, h₂]

theorem Formula.inLang_bigAnd {m : LangMask} {fs : List Formula}
    (h : ∀ φ ∈ fs, φ.inLang m = true) : (Formula.bigAnd fs).inLang m = true := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    cases fs with
    | nil => exact h φ (by simp)
    | cons ψ rest =>
      exact inLang_and (h φ (by simp)) (ih fun χ hχ => h χ (by simp [hχ]))

theorem Formula.inLang_bigOr {m : LangMask} {fs : List Formula}
    (h : ∀ φ ∈ fs, φ.inLang m = true) : (Formula.bigOr fs).inLang m = true := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    cases fs with
    | nil => exact h φ (by simp)
    | cons ψ rest =>
      exact inLang_or (h φ (by simp)) (ih fun χ hχ => h χ (by simp [hχ]))

theorem Formula.inLang_iterK {m : LangMask} {a n : ℕ} {φ : Formula}
    (h : φ.inLang m = true) : (Formula.iterK a n φ).inLang m = true := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

/-! ### Weighted Kripke models and capability updates (Section 2.2) -/

/-- Weighted Kripke model `M = (W, E, C, β)` (Definition `def:models`, `main.tex:332-347`). -/
structure WeightedModel (W : Type u) where
  nonempty : Nonempty W
  /-- Edge function `E : W × W → ℘(Sk)`. -/
  E : W → W → Set ℕ
  /-- Capability function `C : Ag → ℘(Sk)`. -/
  C : ℕ → Set ℕ
  /-- Valuation `β : W → ℘(Pr)`. -/
  val : W → Set ℕ
  /-- Positivity: `E(w, u) = Sk → w = u`. -/
  positivity : ∀ w u, E w u = Set.univ → w = u
  /-- Symmetry: `E(w, u) = E(u, w)`. -/
  symmetry : ∀ w u, E w u = E u w

/-- Capability update `C^{a ∪ S}` (upskilling). -/
@[expose] def updUnion (C : ℕ → Set ℕ) (a : ℕ) (S : Set ℕ) : ℕ → Set ℕ :=
  fun x => if x = a then C a ∪ S else C x

/-- Capability update `C^{a \ S}` (downskilling). -/
@[expose] def updDiff (C : ℕ → Set ℕ) (a : ℕ) (S : Set ℕ) : ℕ → Set ℕ :=
  fun x => if x = a then C a \ S else C x

/-- Capability update `C^{a = S}` (reskilling). -/
@[expose] def updAssign (C : ℕ → Set ℕ) (a : ℕ) (S : Set ℕ) : ℕ → Set ℕ :=
  fun x => if x = a then S else C x

/-- Capability update `C^{a ≡ b}` (learning). -/
@[expose] def updLearn (C : ℕ → Set ℕ) (a b : ℕ) : ℕ → Set ℕ :=
  fun x => if x = a then C b else C x

namespace WeightedModel

variable {W : Type u}

/-- Replace the capability function of `M` by `C'`. -/
@[expose] def withCap (M : WeightedModel W) (C' : ℕ → Set ℕ) : WeightedModel W where
  nonempty := M.nonempty
  E := M.E
  C := C'
  val := M.val
  positivity := M.positivity
  symmetry := M.symmetry

/-- Model `M^{a ∪ S}` after upskilling agent `a` with `S`. -/
@[expose] def withUpdUnion (M : WeightedModel W) (a : ℕ) (S : Set ℕ) : WeightedModel W :=
  M.withCap (updUnion M.C a S)

/-- Model `M^{a \ S}` after downskilling agent `a` by `S`. -/
@[expose] def withUpdDiff (M : WeightedModel W) (a : ℕ) (S : Set ℕ) : WeightedModel W :=
  M.withCap (updDiff M.C a S)

/-- Model `M^{a = S}` after reskilling agent `a` to `S`. -/
@[expose] def withUpdAssign (M : WeightedModel W) (a : ℕ) (S : Set ℕ) : WeightedModel W :=
  M.withCap (updAssign M.C a S)

/-- Model `M^{a ≡ b}` after agent `a` learns agent `b`'s skills. -/
@[expose] def withUpdLearn (M : WeightedModel W) (a b : ℕ) : WeightedModel W :=
  M.withCap (updLearn M.C a b)

/-- One-step `G`-accessibility: some agent `a ∈ G` cannot distinguish `w` from `u`. -/
@[expose] def gStep (M : WeightedModel W) (G : AgentGroup) (w u : W) : Prop :=
  ∃ a ∈ G.toList, M.C a ⊆ M.E w u

/-- Existence of a `G`-path `w ⇝_G u` of length `≥ 1` in `M` (`main.tex:413`). -/
@[expose] def GPath (M : WeightedModel W) (G : AgentGroup) (w u : W) : Prop :=
  Relation.TransGen (M.gStep G) w u

/-- Pooled skill set `⋃_{a ∈ G} C(a)` for distributed knowledge. -/
@[expose] def groupUnionCap (M : WeightedModel W) (G : AgentGroup) : Set ℕ :=
  {s | ∃ a ∈ G.toList, s ∈ M.C a}

/-- Shared skill set `⋂_{a ∈ G} C(a)` for field knowledge. -/
@[expose] def groupInterCap (M : WeightedModel W) (G : AgentGroup) : Set ℕ :=
  {s | ∀ a ∈ G.toList, s ∈ M.C a}

theorem groupUnionCap_subset_iff (M : WeightedModel W) (G : AgentGroup) (T : Set ℕ) :
    M.groupUnionCap G ⊆ T ↔ ∀ a ∈ G.toList, M.C a ⊆ T := by
  constructor
  · intro h a ha s hs
    exact h ⟨a, ha, hs⟩
  · intro h s ⟨a, ha, hs⟩
    exact h a ha hs

end WeightedModel

/-! ### Satisfaction semantics (Definition `def:semantics`, `main.tex:370-409`) -/

/-- Satisfaction relation `M, w ⊨ φ` for `L_{CDEF+-=≡\boxplus\boxminus\Box U}`. -/
@[expose] def Models {W : Type u} (M : WeightedModel W) (w : W) : Formula → Prop
  | .atom p => p ∈ M.val w
  | .neg ψ => ¬ Models M w ψ
  | .imp ψ χ => Models M w ψ → Models M w χ
  | .know a ψ => ∀ u : W, M.C a ⊆ M.E w u → Models M u ψ
  | .common G ψ => ∀ u : W, M.GPath G w u → Models M u ψ
  | .distrib G ψ => ∀ u : W, M.groupUnionCap G ⊆ M.E w u → Models M u ψ
  | .every G ψ => ∀ a ∈ G.toList, ∀ u : W, M.C a ⊆ M.E w u → Models M u ψ
  | .field G ψ => ∀ u : W, M.groupInterCap G ⊆ M.E w u → Models M u ψ
  | .upskill S a ψ => Models (M.withUpdUnion a {s | s ∈ S}) w ψ
  | .downskill S a ψ => Models (M.withUpdDiff a {s | s ∈ S}) w ψ
  | .reskill S a ψ => Models (M.withUpdAssign a {s | s ∈ S}) w ψ
  | .learn b a ψ => Models (M.withUpdLearn a b) w ψ
  | .boxPlus a ψ => ∀ S : Set ℕ, Models (M.withUpdUnion a S) w ψ
  | .boxMinus a ψ => ∀ S : Set ℕ, Models (M.withUpdDiff a S) w ψ
  | .boxReskill a ψ => ∀ S : Set ℕ, Models (M.withUpdAssign a S) w ψ
  | .univ ψ => ∀ u : W, Models M u ψ

/-- Validity of a formula across all weighted Kripke models (`Type`). -/
@[expose] def Valid (φ : Formula) : Prop :=
  ∀ (W : Type) (M : WeightedModel W) (w : W), Models M w φ

/-- Satisfiability of a formula in some weighted Kripke model (`Type`). -/
@[expose] def Satisfiable (φ : Formula) : Prop :=
  ∃ (W : Type) (M : WeightedModel W) (w : W), Models M w φ

/-- The satisfiability decision problem for the logic with feature mask `m`. -/
@[expose] def SatProblem (m : LangMask) : Set Formula :=
  {φ | φ.inLang m = true ∧ Satisfiable φ}

/-! ### Basic semantic equivalences -/

section SemanticsLemmas

variable {W : Type u} {M : WeightedModel W} {w : W}

@[simp]
theorem models_bot : ¬ Models M w .bot := by
  simp [Formula.bot, Models]

@[simp]
theorem models_top : Models M w .top := by
  simp [Formula.top, Formula.bot, Models]

theorem models_and {φ ψ : Formula} :
    Models M w (φ.and ψ) ↔ Models M w φ ∧ Models M w ψ := by
  simp only [Formula.and, Models]
  tauto

theorem models_or {φ ψ : Formula} :
    Models M w (φ.or ψ) ↔ Models M w φ ∨ Models M w ψ := by
  simp only [Formula.or, Models]
  tauto

theorem models_iff {φ ψ : Formula} :
    Models M w (φ.iff ψ) ↔ (Models M w φ ↔ Models M w ψ) := by
  simp only [Formula.iff, models_and, Models]
  tauto

theorem models_hatK {a : ℕ} {φ : Formula} :
    Models M w (Formula.hatK a φ) ↔ ∃ u : W, M.C a ⊆ M.E w u ∧ Models M u φ := by
  simp [Formula.hatK, Models]

theorem models_diaPlus {a : ℕ} {φ : Formula} :
    Models M w (Formula.diaPlus a φ) ↔ ∃ S : Set ℕ, Models (M.withUpdUnion a S) w φ := by
  simp [Formula.diaPlus, Models]

theorem models_diaMinus {a : ℕ} {φ : Formula} :
    Models M w (Formula.diaMinus a φ) ↔ ∃ S : Set ℕ, Models (M.withUpdDiff a S) w φ := by
  simp [Formula.diaMinus, Models]

theorem models_diaReskill {a : ℕ} {φ : Formula} :
    Models M w (Formula.diaReskill a φ) ↔ ∃ S : Set ℕ, Models (M.withUpdAssign a S) w φ := by
  simp [Formula.diaReskill, Models]

theorem models_bigAnd {fs : List Formula} :
    Models M w (Formula.bigAnd fs) ↔ ∀ φ ∈ fs, Models M w φ := by
  induction fs with
  | nil => simp [Formula.bigAnd]
  | cons φ fs ih =>
    cases fs with
    | nil => simp [Formula.bigAnd]
    | cons ψ rest =>
      simp only [Formula.bigAnd, models_and, ih, List.mem_cons, forall_eq_or_imp]

theorem models_bigOr {fs : List Formula} :
    Models M w (Formula.bigOr fs) ↔ ∃ φ ∈ fs, Models M w φ := by
  induction fs with
  | nil => simp [Formula.bigOr]
  | cons φ fs ih =>
    cases fs with
    | nil => simp [Formula.bigOr]
    | cons ψ rest =>
      simp only [Formula.bigOr, models_or, ih, List.mem_cons, exists_eq_or_imp]

theorem models_mutual_iff_forall_know {G : AgentGroup} {φ : Formula} :
    Models M w (.every G φ) ↔ ∀ a ∈ G.toList, Models M w (.know a φ) :=
  Iff.rfl

/-- Exact `n`-step `G`-reachability in `M`. -/
@[expose] def GPathN (M : WeightedModel W) (G : AgentGroup) : ℕ → W → W → Prop
  | 0, w, u => w = u
  | n + 1, w, u => ∃ v : W, M.gStep G w v ∧ GPathN M G n v u

/-- Exact `n`-step `a`-reachability in `M`. -/
@[expose] def KPathN (M : WeightedModel W) (a : ℕ) : ℕ → W → W → Prop
  | 0, w, u => w = u
  | n + 1, w, u => ∃ v : W, M.C a ⊆ M.E w v ∧ KPathN M a n v u

theorem gPath_iff_exists_gPathN {G : AgentGroup} {w u : W} :
    M.GPath G w u ↔ ∃ n : ℕ, GPathN M G (n + 1) w u := by
  constructor
  · intro h
    induction h with
    | single hstep => exact ⟨0, _, hstep, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      clear ‹M.GPath G w _›
      induction n generalizing w with
      | zero =>
        rcases hn with ⟨v, hv, rfl⟩
        exact ⟨v, hv, _, hstep, rfl⟩
      | succ n ih' =>
        rcases hn with ⟨v, hv, hrest⟩
        exact ⟨v, hv, ih' hrest⟩
  · rintro ⟨n, hn⟩
    induction n generalizing w with
    | zero =>
      rcases hn with ⟨v, hv, rfl⟩
      exact Relation.TransGen.single hv
    | succ n ih =>
      rcases hn with ⟨v, hv, hrest⟩
      exact Relation.TransGen.head hv (ih hrest)

/-- Iterated mutual knowledge `E_G^n φ` corresponds to `n`-step `G`-paths. -/
theorem models_iterE_iff {G : AgentGroup} {n : ℕ} {φ : Formula} :
    ∀ {w : W}, Models M w (Formula.iterE G n φ) ↔
      ∀ u : W, GPathN M G n w u → Models M u φ := by
  induction n with
  | zero =>
    intro w
    simp [Formula.iterE, GPathN]
  | succ n ih =>
    intro w
    simp only [Formula.iterE, Models, ih, GPathN, WeightedModel.gStep]
    constructor
    · intro h u ⟨v, ⟨a, ha, hsub⟩, hpath⟩
      exact h a ha v hsub u hpath
    · intro h a ha v hsub u hpath
      exact h u ⟨v, ⟨a, ha, hsub⟩, hpath⟩

/-- Equivalence between `C_G φ` (via `G`-paths) and `∀ n ≥ 1, E_G^n φ` (`main.tex:385, 414`). -/
theorem models_common_iff_forall_iterE {G : AgentGroup} {φ : Formula} :
    Models M w (.common G φ) ↔ ∀ n : ℕ, Models M w (Formula.iterE G (n + 1) φ) := by
  simp only [Models, gPath_iff_exists_gPathN, models_iterE_iff]
  exact ⟨fun h n u hu => h u ⟨n, hu⟩, fun h u ⟨n, hu⟩ => h n u hu⟩

/-- Iterated individual knowledge `K_a^n φ` corresponds to `n`-step `a`-paths. -/
theorem models_iterK_iff {a : ℕ} {n : ℕ} {φ : Formula} :
    ∀ {w : W}, Models M w (Formula.iterK a n φ) ↔
      ∀ u : W, KPathN M a n w u → Models M u φ := by
  induction n with
  | zero =>
    intro w
    simp [Formula.iterK, KPathN]
  | succ n ih =>
    intro w
    simp only [Formula.iterK, Models, ih, KPathN]
    constructor
    · intro h u ⟨v, hsub, hpath⟩
      exact h v hsub u hpath
    · intro h v hsub u hpath
      exact h u ⟨v, hsub, hpath⟩

/-- Agreement of satisfaction when two capability functions agree on all agents occurring in `φ`. -/
theorem models_withCap_congr {C₁ C₂ : ℕ → Set ℕ} {φ : Formula} :
    (∀ a, φ.occursAgent a = true → C₁ a = C₂ a) →
      ∀ w : W, Models (M.withCap C₁) w φ ↔ Models (M.withCap C₂) w φ := by
  induction φ generalizing C₁ C₂ with
  | atom p => intro _ w; rfl
  | neg ψ ih =>
    intro h w
    exact not_congr (ih h w)
  | imp ψ χ ih₁ ih₂ =>
    intro h w
    have h₁ : ∀ a, ψ.occursAgent a = true → C₁ a = C₂ a := fun a ha =>
      h a (by simp [Formula.occursAgent, ha])
    have h₂ : ∀ a, χ.occursAgent a = true → C₁ a = C₂ a := fun a ha =>
      h a (by simp [Formula.occursAgent, ha])
    exact imp_congr (ih₁ h₁ w) (ih₂ h₂ w)
  | know a ψ ih =>
    intro h w
    have ha : C₁ a = C₂ a := h a (by simp [Formula.occursAgent])
    have hψ : ∀ x, ψ.occursAgent x = true → C₁ x = C₂ x := fun x hx =>
      h x (by simp [Formula.occursAgent, hx])
    simp only [Models, WeightedModel.withCap, ha]
    exact forall₂_congr fun u _ => ih hψ u
  | common G ψ ih =>
    intro h w
    have hG : ∀ a ∈ G.toList, C₁ a = C₂ a := fun a ha =>
      h a (by simp [Formula.occursAgent, ha])
    have hstep : ∀ x y, (M.withCap C₁).gStep G x y ↔ (M.withCap C₂).gStep G x y := by
      intro x y
      simp only [WeightedModel.gStep, WeightedModel.withCap]
      exact exists_congr fun a => and_congr_right fun ha => by rw [hG a ha]
    have hpath : ∀ x y, (M.withCap C₁).GPath G x y ↔ (M.withCap C₂).GPath G x y := by
      intro x y
      constructor <;> intro hp
      · exact Relation.TransGen.mono (fun u v huv => (hstep u v).mp huv) x y hp
      · exact Relation.TransGen.mono (fun u v huv => (hstep u v).mpr huv) x y hp
    have hψ : ∀ x, ψ.occursAgent x = true → C₁ x = C₂ x := fun x hx =>
      h x (by simp [Formula.occursAgent, hx])
    simp only [Models]
    exact forall_congr' fun u => imp_congr (hpath w u) (ih hψ u)
  | distrib G ψ ih =>
    intro h w
    have hG : ∀ a ∈ G.toList, C₁ a = C₂ a := fun a ha =>
      h a (by simp [Formula.occursAgent, ha])
    have hcap : (M.withCap C₁).groupUnionCap G = (M.withCap C₂).groupUnionCap G := by
      ext s
      simp only [WeightedModel.groupUnionCap, WeightedModel.withCap, Set.mem_ofPred_eq]
      exact exists_congr fun a => and_congr_right fun ha => by rw [hG a ha]
    have hψ : ∀ x, ψ.occursAgent x = true → C₁ x = C₂ x := fun x hx =>
      h x (by simp [Formula.occursAgent, hx])
    simp only [Models, hcap]
    exact forall₂_congr fun u _ => ih hψ u
  | every G ψ ih =>
    intro h w
    have hG : ∀ a ∈ G.toList, C₁ a = C₂ a := fun a ha =>
      h a (by simp [Formula.occursAgent, ha])
    have hψ : ∀ x, ψ.occursAgent x = true → C₁ x = C₂ x := fun x hx =>
      h x (by simp [Formula.occursAgent, hx])
    simp only [Models, WeightedModel.withCap]
    exact forall₂_congr fun a ha => by
      rw [hG a ha]
      exact forall₂_congr fun u _ => ih hψ u
  | field G ψ ih =>
    intro h w
    have hG : ∀ a ∈ G.toList, C₁ a = C₂ a := fun a ha =>
      h a (by simp [Formula.occursAgent, ha])
    have hcap : (M.withCap C₁).groupInterCap G = (M.withCap C₂).groupInterCap G := by
      ext s
      simp only [WeightedModel.groupInterCap, WeightedModel.withCap, Set.mem_ofPred_eq]
      exact forall₂_congr fun a ha => by rw [hG a ha]
    have hψ : ∀ x, ψ.occursAgent x = true → C₁ x = C₂ x := fun x hx =>
      h x (by simp [Formula.occursAgent, hx])
    simp only [Models, hcap]
    exact forall₂_congr fun u _ => ih hψ u
  | upskill S a ψ ih =>
    intro h w
    have hupd : ∀ x, ψ.occursAgent x = true →
        updUnion C₁ a {s | s ∈ S} x = updUnion C₂ a {s | s ∈ S} x := by
      intro x hx
      unfold updUnion
      split_ifs with hxa
      · rw [h a (by simp [Formula.occursAgent])]
      · exact h x (by simp [Formula.occursAgent, hx])
    exact ih hupd w
  | downskill S a ψ ih =>
    intro h w
    have hupd : ∀ x, ψ.occursAgent x = true →
        updDiff C₁ a {s | s ∈ S} x = updDiff C₂ a {s | s ∈ S} x := by
      intro x hx
      unfold updDiff
      split_ifs with hxa
      · rw [h a (by simp [Formula.occursAgent])]
      · exact h x (by simp [Formula.occursAgent, hx])
    exact ih hupd w
  | reskill S a ψ ih =>
    intro h w
    have hupd : ∀ x, ψ.occursAgent x = true →
        updAssign C₁ a {s | s ∈ S} x = updAssign C₂ a {s | s ∈ S} x := by
      intro x hx
      unfold updAssign
      split_ifs with hxa
      · rfl
      · exact h x (by simp [Formula.occursAgent, hx])
    exact ih hupd w
  | learn b a ψ ih =>
    intro h w
    have hupd : ∀ x, ψ.occursAgent x = true →
        updLearn C₁ a b x = updLearn C₂ a b x := by
      intro x hx
      unfold updLearn
      split_ifs with hxa
      · exact h b (by simp [Formula.occursAgent])
      · exact h x (by simp [Formula.occursAgent, hx])
    exact ih hupd w
  | boxPlus a ψ ih =>
    intro h w
    refine forall_congr' fun S => ih (fun x hx => ?_) w
    simp only [updUnion, WeightedModel.withCap]
    split_ifs with hxa
    · rw [h a (by simp [Formula.occursAgent])]
    · exact h x (by simp [Formula.occursAgent, hx])
  | boxMinus a ψ ih =>
    intro h w
    refine forall_congr' fun S => ih (fun x hx => ?_) w
    simp only [updDiff, WeightedModel.withCap]
    split_ifs with hxa
    · rw [h a (by simp [Formula.occursAgent])]
    · exact h x (by simp [Formula.occursAgent, hx])
  | boxReskill a ψ ih =>
    intro h w
    refine forall_congr' fun S => ih (fun x hx => ?_) w
    simp only [updAssign, WeightedModel.withCap]
    split_ifs with hxa
    · rfl
    · exact h x (by simp [Formula.occursAgent, hx])
  | univ ψ ih =>
    intro h w
    exact forall_congr' fun u => ih h u

theorem models_withCap_self (M : WeightedModel W) (w : W) (φ : Formula) :
    Models (M.withCap M.C) w φ ↔ Models M w φ := Iff.rfl

/-- Update modalities are self-dual (`main.tex:319`). -/
theorem models_upskill_neg {S : List ℕ} {a : ℕ} {φ : Formula} :
    Models M w (.upskill S a (.neg φ)) ↔ Models M w (.neg (.upskill S a φ)) := Iff.rfl

theorem models_downskill_neg {S : List ℕ} {a : ℕ} {φ : Formula} :
    Models M w (.downskill S a (.neg φ)) ↔ Models M w (.neg (.downskill S a φ)) := Iff.rfl

theorem models_reskill_neg {S : List ℕ} {a : ℕ} {φ : Formula} :
    Models M w (.reskill S a (.neg φ)) ↔ Models M w (.neg (.reskill S a φ)) := Iff.rfl

theorem models_learn_neg {b a : ℕ} {φ : Formula} :
    Models M w (.learn b a (.neg φ)) ↔ Models M w (.neg (.learn b a φ)) := Iff.rfl

/-- Empty upskilling and empty downskilling are no-ops (`main.tex:416`). -/
theorem models_upskill_nil {a : ℕ} {φ : Formula} :
    Models M w (.upskill [] a φ) ↔ Models M w φ := by
  change Models (M.withCap (updUnion M.C a {s | s ∈ ([] : List ℕ)})) w φ ↔
    Models (M.withCap M.C) w φ
  apply models_withCap_congr
  intro x _
  unfold updUnion
  split_ifs with hxa
  · subst hxa; simp
  · rfl

theorem models_downskill_nil {a : ℕ} {φ : Formula} :
    Models M w (.downskill [] a φ) ↔ Models M w φ := by
  change Models (M.withCap (updDiff M.C a {s | s ∈ ([] : List ℕ)})) w φ ↔
    Models (M.withCap M.C) w φ
  apply models_withCap_congr
  intro x _
  unfold updDiff
  split_ifs with hxa
  · subst hxa; simp
  · rfl

end SemanticsLemmas

/-! ### Public equation and projection API -/

section SyntaxAPI

theorem AgentGroup.toList_def (G : AgentGroup) : G.toList = G.1 :: G.2 := rfl

namespace Formula

theorem bot_def : bot = .neg (.imp (.atom 0) (.atom 0)) := rfl
theorem top_def : top = .neg bot := rfl
theorem and_def (φ ψ : Formula) : φ.and ψ = .neg (.imp φ (.neg ψ)) := rfl
theorem or_def (φ ψ : Formula) : φ.or ψ = .imp (.neg φ) ψ := rfl
theorem iff_def (φ ψ : Formula) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
theorem hatK_def (a : ℕ) (φ : Formula) : hatK a φ = .neg (.know a (.neg φ)) := rfl
theorem diaPlus_def (a : ℕ) (φ : Formula) : diaPlus a φ = .neg (.boxPlus a (.neg φ)) := rfl
theorem diaMinus_def (a : ℕ) (φ : Formula) : diaMinus a φ = .neg (.boxMinus a (.neg φ)) := rfl
theorem diaReskill_def (a : ℕ) (φ : Formula) :
    diaReskill a φ = .neg (.boxReskill a (.neg φ)) := rfl
theorem closure_def (φ : Formula) :
    φ.closure = top :: bot :: φ.subformulas.flatMap fun ψ => [ψ, .neg ψ] := rfl

@[simp] theorem bigAnd_nil : bigAnd [] = top := rfl
@[simp] theorem bigAnd_singleton (φ : Formula) : bigAnd [φ] = φ := rfl
@[simp] theorem bigAnd_cons_cons (φ ψ : Formula) (fs : List Formula) :
    bigAnd (φ :: ψ :: fs) = φ.and (bigAnd (ψ :: fs)) := rfl

@[simp] theorem bigOr_nil : bigOr [] = bot := rfl
@[simp] theorem bigOr_singleton (φ : Formula) : bigOr [φ] = φ := rfl
@[simp] theorem bigOr_cons_cons (φ ψ : Formula) (fs : List Formula) :
    bigOr (φ :: ψ :: fs) = φ.or (bigOr (ψ :: fs)) := rfl

@[simp] theorem iterK_zero (a : ℕ) (φ : Formula) : iterK a 0 φ = φ := rfl
@[simp] theorem iterK_succ (a n : ℕ) (φ : Formula) :
    iterK a (n + 1) φ = .know a (iterK a n φ) := rfl

@[simp] theorem modalDepth_atom (p : ℕ) : (atom p).modalDepth = 0 := rfl
@[simp] theorem modalDepth_neg (ψ : Formula) : (neg ψ).modalDepth = ψ.modalDepth := rfl
@[simp] theorem modalDepth_imp (ψ χ : Formula) :
    (imp ψ χ).modalDepth = max ψ.modalDepth χ.modalDepth := rfl
@[simp] theorem modalDepth_know (a : ℕ) (ψ : Formula) :
    (know a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_common (G : AgentGroup) (ψ : Formula) :
    (common G ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_distrib (G : AgentGroup) (ψ : Formula) :
    (distrib G ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_every (G : AgentGroup) (ψ : Formula) :
    (every G ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_field (G : AgentGroup) (ψ : Formula) :
    (field G ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (upskill S a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (downskill S a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (reskill S a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_learn (b a : ℕ) (ψ : Formula) :
    (learn b a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_boxPlus (a : ℕ) (ψ : Formula) :
    (boxPlus a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_boxMinus (a : ℕ) (ψ : Formula) :
    (boxMinus a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_boxReskill (a : ℕ) (ψ : Formula) :
    (boxReskill a ψ).modalDepth = ψ.modalDepth + 1 := rfl
@[simp] theorem modalDepth_univ (ψ : Formula) : (univ ψ).modalDepth = ψ.modalDepth + 1 := rfl

@[simp] theorem explicitGroups_atom (p : ℕ) : (atom p).explicitGroups = [] := rfl
@[simp] theorem explicitGroups_neg (ψ : Formula) : (neg ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_imp (ψ χ : Formula) :
    (imp ψ χ).explicitGroups = ψ.explicitGroups ++ χ.explicitGroups := rfl
@[simp] theorem explicitGroups_know (a : ℕ) (ψ : Formula) :
    (know a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_common (G : AgentGroup) (ψ : Formula) :
    (common G ψ).explicitGroups = G :: ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_distrib (G : AgentGroup) (ψ : Formula) :
    (distrib G ψ).explicitGroups = G :: ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_every (G : AgentGroup) (ψ : Formula) :
    (every G ψ).explicitGroups = G :: ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_field (G : AgentGroup) (ψ : Formula) :
    (field G ψ).explicitGroups = G :: ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (upskill S a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (downskill S a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (reskill S a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_learn (b a : ℕ) (ψ : Formula) :
    (learn b a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_boxPlus (a : ℕ) (ψ : Formula) :
    (boxPlus a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_boxMinus (a : ℕ) (ψ : Formula) :
    (boxMinus a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_boxReskill (a : ℕ) (ψ : Formula) :
    (boxReskill a ψ).explicitGroups = ψ.explicitGroups := rfl
@[simp] theorem explicitGroups_univ (ψ : Formula) :
    (univ ψ).explicitGroups = ψ.explicitGroups := rfl

@[simp] theorem subformulas_atom (p : ℕ) : (atom p).subformulas = [atom p] := rfl
@[simp] theorem subformulas_neg (ψ : Formula) :
    (neg ψ).subformulas = neg ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_imp (ψ χ : Formula) :
    (imp ψ χ).subformulas = imp ψ χ :: (ψ.subformulas ++ χ.subformulas) := rfl
@[simp] theorem subformulas_know (a : ℕ) (ψ : Formula) :
    (know a ψ).subformulas = know a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_common (G : AgentGroup) (ψ : Formula) :
    (common G ψ).subformulas = common G ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_distrib (G : AgentGroup) (ψ : Formula) :
    (distrib G ψ).subformulas = distrib G ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_every (G : AgentGroup) (ψ : Formula) :
    (every G ψ).subformulas = every G ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_field (G : AgentGroup) (ψ : Formula) :
    (field G ψ).subformulas = field G ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (upskill S a ψ).subformulas = upskill S a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (downskill S a ψ).subformulas = downskill S a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (reskill S a ψ).subformulas = reskill S a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_learn (b a : ℕ) (ψ : Formula) :
    (learn b a ψ).subformulas = learn b a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_boxPlus (a : ℕ) (ψ : Formula) :
    (boxPlus a ψ).subformulas = boxPlus a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_boxMinus (a : ℕ) (ψ : Formula) :
    (boxMinus a ψ).subformulas = boxMinus a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_boxReskill (a : ℕ) (ψ : Formula) :
    (boxReskill a ψ).subformulas = boxReskill a ψ :: ψ.subformulas := rfl
@[simp] theorem subformulas_univ (ψ : Formula) :
    (univ ψ).subformulas = univ ψ :: ψ.subformulas := rfl

@[simp] theorem inLang_atom (m : LangMask) (p : ℕ) : (atom p).inLang m = true := rfl
@[simp] theorem inLang_neg (m : LangMask) (ψ : Formula) : (neg ψ).inLang m = ψ.inLang m := rfl
@[simp] theorem inLang_imp (m : LangMask) (ψ χ : Formula) :
    (imp ψ χ).inLang m = (ψ.inLang m && χ.inLang m) := rfl
@[simp] theorem inLang_know (m : LangMask) (a : ℕ) (ψ : Formula) :
    (know a ψ).inLang m = ψ.inLang m := rfl
@[simp] theorem inLang_common (m : LangMask) (G : AgentGroup) (ψ : Formula) :
    (common G ψ).inLang m = (m.hasC && ψ.inLang m) := rfl
@[simp] theorem inLang_distrib (m : LangMask) (G : AgentGroup) (ψ : Formula) :
    (distrib G ψ).inLang m = (m.hasD && ψ.inLang m) := rfl
@[simp] theorem inLang_every (m : LangMask) (G : AgentGroup) (ψ : Formula) :
    (every G ψ).inLang m = (m.hasE && ψ.inLang m) := rfl
@[simp] theorem inLang_field (m : LangMask) (G : AgentGroup) (ψ : Formula) :
    (field G ψ).inLang m = (m.hasF && ψ.inLang m) := rfl
@[simp] theorem inLang_upskill (m : LangMask) (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (upskill S a ψ).inLang m = (m.hasUp && ψ.inLang m) := rfl
@[simp] theorem inLang_downskill (m : LangMask) (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (downskill S a ψ).inLang m = (m.hasDown && ψ.inLang m) := rfl
@[simp] theorem inLang_reskill (m : LangMask) (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (reskill S a ψ).inLang m = (m.hasReskill && ψ.inLang m) := rfl
@[simp] theorem inLang_learn (m : LangMask) (b a : ℕ) (ψ : Formula) :
    (learn b a ψ).inLang m = (m.hasLearn && ψ.inLang m) := rfl
@[simp] theorem inLang_boxPlus (m : LangMask) (a : ℕ) (ψ : Formula) :
    (boxPlus a ψ).inLang m = (m.hasBoxPlus && ψ.inLang m) := rfl
@[simp] theorem inLang_boxMinus (m : LangMask) (a : ℕ) (ψ : Formula) :
    (boxMinus a ψ).inLang m = (m.hasBoxMinus && ψ.inLang m) := rfl
@[simp] theorem inLang_boxReskill (m : LangMask) (a : ℕ) (ψ : Formula) :
    (boxReskill a ψ).inLang m = (m.hasBoxReskill && ψ.inLang m) := rfl
@[simp] theorem inLang_univ (m : LangMask) (ψ : Formula) :
    (univ ψ).inLang m = (m.hasU && ψ.inLang m) := rfl

end Formula

namespace LangMask

theorem subset_def (m₁ m₂ : LangMask) :
    m₁.subset m₂ ↔
      (m₁.hasC = true → m₂.hasC = true) ∧ (m₁.hasD = true → m₂.hasD = true) ∧
      (m₁.hasE = true → m₂.hasE = true) ∧ (m₁.hasF = true → m₂.hasF = true) ∧
      (m₁.hasUp = true → m₂.hasUp = true) ∧ (m₁.hasDown = true → m₂.hasDown = true) ∧
      (m₁.hasReskill = true → m₂.hasReskill = true) ∧ (m₁.hasLearn = true → m₂.hasLearn = true) ∧
      (m₁.hasBoxPlus = true → m₂.hasBoxPlus = true) ∧
      (m₁.hasBoxMinus = true → m₂.hasBoxMinus = true) ∧
      (m₁.hasBoxReskill = true → m₂.hasBoxReskill = true) ∧
      (m₁.hasU = true → m₂.hasU = true) := Iff.rfl

theorem L_def : L = {} := rfl
theorem LC_def : LC = { hasC := true } := rfl
theorem LD_def : LD = { hasD := true } := rfl
theorem LDEF_def : LDEF = { hasD := true, hasE := true, hasF := true } := rfl
theorem LCDEF_def : LCDEF = { hasC := true, hasD := true, hasE := true, hasF := true } := rfl
theorem LCDEFUpdates_def : LCDEFUpdates =
    { hasC := true, hasD := true, hasE := true, hasF := true,
      hasUp := true, hasDown := true, hasReskill := true, hasLearn := true } := rfl
theorem LBoxPlus_def : LBoxPlus = { hasBoxPlus := true } := rfl
theorem LBoxMinus_def : LBoxMinus = { hasBoxMinus := true } := rfl
theorem LBoxReskill_def : LBoxReskill = { hasBoxReskill := true } := rfl
theorem LU_def : LU = { hasU := true } := rfl
theorem LCU_def : LCU = { hasC := true, hasU := true } := rfl
theorem LCDEFU_def : LCDEFU =
    { hasC := true, hasD := true, hasE := true, hasF := true, hasU := true } := rfl

end LangMask

theorem updUnion_def (C : ℕ → Set ℕ) (a : ℕ) (S : Set ℕ) (x : ℕ) :
    updUnion C a S x = if x = a then C a ∪ S else C x := rfl
theorem updDiff_def (C : ℕ → Set ℕ) (a : ℕ) (S : Set ℕ) (x : ℕ) :
    updDiff C a S x = if x = a then C a \ S else C x := rfl
theorem updAssign_def (C : ℕ → Set ℕ) (a : ℕ) (S : Set ℕ) (x : ℕ) :
    updAssign C a S x = if x = a then S else C x := rfl
theorem updLearn_def (C : ℕ → Set ℕ) (a b x : ℕ) :
    updLearn C a b x = if x = a then C b else C x := rfl

namespace WeightedModel

variable {W : Type u}

@[simp] theorem withCap_E (M : WeightedModel W) (C' : ℕ → Set ℕ) : (M.withCap C').E = M.E := rfl
@[simp] theorem withCap_C (M : WeightedModel W) (C' : ℕ → Set ℕ) : (M.withCap C').C = C' := rfl
@[simp] theorem withCap_val (M : WeightedModel W) (C' : ℕ → Set ℕ) :
    (M.withCap C').val = M.val := rfl
@[simp] theorem withCap_withCap (M : WeightedModel W) (C₁ C₂ : ℕ → Set ℕ) :
    (M.withCap C₁).withCap C₂ = M.withCap C₂ := rfl
theorem withUpdUnion_def (M : WeightedModel W) (a : ℕ) (S : Set ℕ) :
    M.withUpdUnion a S = M.withCap (updUnion M.C a S) := rfl
theorem withUpdDiff_def (M : WeightedModel W) (a : ℕ) (S : Set ℕ) :
    M.withUpdDiff a S = M.withCap (updDiff M.C a S) := rfl
theorem withUpdAssign_def (M : WeightedModel W) (a : ℕ) (S : Set ℕ) :
    M.withUpdAssign a S = M.withCap (updAssign M.C a S) := rfl
theorem withUpdLearn_def (M : WeightedModel W) (a b : ℕ) :
    M.withUpdLearn a b = M.withCap (updLearn M.C a b) := rfl
theorem gStep_def (M : WeightedModel W) (G : AgentGroup) (w u : W) :
    M.gStep G w u ↔ ∃ a ∈ G.toList, M.C a ⊆ M.E w u := Iff.rfl
theorem groupUnionCap_def (M : WeightedModel W) (G : AgentGroup) :
    M.groupUnionCap G = {s | ∃ a ∈ G.toList, s ∈ M.C a} := rfl
theorem groupInterCap_def (M : WeightedModel W) (G : AgentGroup) :
    M.groupInterCap G = {s | ∀ a ∈ G.toList, s ∈ M.C a} := rfl

end WeightedModel

section ModelsAPI

variable {W : Type u} {M : WeightedModel W} {w : W}

theorem Models_atom (p : ℕ) : Models M w (.atom p) ↔ p ∈ M.val w := Iff.rfl
theorem Models_neg (ψ : Formula) : Models M w (.neg ψ) ↔ ¬ Models M w ψ := Iff.rfl
theorem Models_imp (ψ χ : Formula) :
    Models M w (.imp ψ χ) ↔ (Models M w ψ → Models M w χ) := Iff.rfl
theorem Models_know (a : ℕ) (ψ : Formula) :
    Models M w (.know a ψ) ↔ ∀ u : W, M.C a ⊆ M.E w u → Models M u ψ := Iff.rfl
theorem Models_common (G : AgentGroup) (ψ : Formula) :
    Models M w (.common G ψ) ↔ ∀ u : W, M.GPath G w u → Models M u ψ := Iff.rfl
theorem Models_distrib (G : AgentGroup) (ψ : Formula) :
    Models M w (.distrib G ψ) ↔ ∀ u : W, M.groupUnionCap G ⊆ M.E w u → Models M u ψ := Iff.rfl
theorem Models_every (G : AgentGroup) (ψ : Formula) :
    Models M w (.every G ψ) ↔ ∀ a ∈ G.toList, ∀ u : W, M.C a ⊆ M.E w u → Models M u ψ := Iff.rfl
theorem Models_field (G : AgentGroup) (ψ : Formula) :
    Models M w (.field G ψ) ↔ ∀ u : W, M.groupInterCap G ⊆ M.E w u → Models M u ψ := Iff.rfl
theorem Models_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    Models M w (.upskill S a ψ) ↔ Models (M.withUpdUnion a {s | s ∈ S}) w ψ := Iff.rfl
theorem Models_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    Models M w (.downskill S a ψ) ↔ Models (M.withUpdDiff a {s | s ∈ S}) w ψ := Iff.rfl
theorem Models_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    Models M w (.reskill S a ψ) ↔ Models (M.withUpdAssign a {s | s ∈ S}) w ψ := Iff.rfl
theorem Models_learn (b a : ℕ) (ψ : Formula) :
    Models M w (.learn b a ψ) ↔ Models (M.withUpdLearn a b) w ψ := Iff.rfl
theorem Models_boxPlus (a : ℕ) (ψ : Formula) :
    Models M w (.boxPlus a ψ) ↔ ∀ S : Set ℕ, Models (M.withUpdUnion a S) w ψ := Iff.rfl
theorem Models_boxMinus (a : ℕ) (ψ : Formula) :
    Models M w (.boxMinus a ψ) ↔ ∀ S : Set ℕ, Models (M.withUpdDiff a S) w ψ := Iff.rfl
theorem Models_boxReskill (a : ℕ) (ψ : Formula) :
    Models M w (.boxReskill a ψ) ↔ ∀ S : Set ℕ, Models (M.withUpdAssign a S) w ψ := Iff.rfl
theorem Models_univ (ψ : Formula) : Models M w (.univ ψ) ↔ ∀ u : W, Models M u ψ := Iff.rfl

theorem GPathN_zero (G : AgentGroup) (w u : W) : GPathN M G 0 w u ↔ w = u := Iff.rfl
theorem GPathN_succ (G : AgentGroup) (n : ℕ) (w u : W) :
    GPathN M G (n + 1) w u ↔ ∃ v : W, M.gStep G w v ∧ GPathN M G n v u := Iff.rfl

end ModelsAPI

end SyntaxAPI

end Papers.arxiv_2504_01733
