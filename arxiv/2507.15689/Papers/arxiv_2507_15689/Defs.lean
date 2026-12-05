module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Description Logics ALC, ALCH, and ALCQ

This module formalizes the syntax, semantics, bisimulations, interpolants, uniform interpolants,
polyadic separators, and DAG concept representations from Section 2 (Preliminaries) and Sections
3--4 of Jung, Kołodziejski, and Wolter, *Computation of Interpolants for Description Logic Concepts
in Hard Cases* (`arXiv:2507.15689`).

## Main definitions

* `Papers.arxiv_2507_15689.Concept`: syntax of ALCQ concepts, with abbreviations `bot`,
  `existsRole`, `forallRole`, `or`, `imp`, `atMost`, `bigAnd`, `bigOr`.
* `Papers.arxiv_2507_15689.Concept.IsALC`, `Concept.roleDepth`, `Concept.astSize`,
  `Concept.wordSize`, `Concept.InSignature`: syntactic predicates and measures.
* `Papers.arxiv_2507_15689.ALCHOntology`, `ALCQOntology`: finite sets of concept/role inclusions.
* `Papers.arxiv_2507_15689.Interpretation`, `Concept.eval`, `EntailsALCH`, `EntailsALCQ`:
  model-theoretic semantics using `ENat.card` for qualified number restrictions.
* `Papers.arxiv_2507_15689.IsBisimulation`, `Bisimilar`, `JointlyBisimConsistentALCH`,
  `JointlyBisimConsistentALCQ`: signature-restricted bisimulations and joint consistency.
* `Papers.arxiv_2507_15689.IsALCInterpolantALCH`, `IsALCInterpolantALCQ`,
  `IsUniformInterpolantALCH`, `IsUniformInterpolantALCQ`, `IsALCSeparatorALCH`,
  `IsALCSeparatorALCQ`: interpolants and polyadic separators.
* `Papers.arxiv_2507_15689.tower`: the iterated exponential function `Tower`.
-/

public section

namespace Papers.arxiv_2507_15689

universe u v uC uR

/-! ### Iterated Exponential Function -/

/-- Iterated exponential function `Tower(0) = 1`, `Tower(n + 1) = 2 ^ Tower(n)`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ tower n

@[simp]
theorem tower_zero : tower 0 = 1 := by
  rw [tower]

@[simp]
theorem tower_succ (n : ℕ) : tower (n + 1) = 2 ^ tower n := by
  rw [tower]

theorem tower_pos (n : ℕ) : 0 < tower n := by
  cases n with
  | zero => rw [tower_zero]; exact Nat.one_pos
  | succ k => rw [tower_succ]; exact Nat.two_pow_pos _

theorem tower_mono {m n : ℕ} (h : m ≤ n) : tower m ≤ tower n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [tower_succ]; exact ih.trans Nat.lt_two_pow_self.le

/-! ### Concept Syntax and Measures -/

/-- Syntax of ALCQ concepts over concept names `NC` and role names `NR`. -/
inductive Concept (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  | top : Concept NC NR
  | atom (A : NC) : Concept NC NR
  | neg (C : Concept NC NR) : Concept NC NR
  | and (C D : Concept NC NR) : Concept NC NR
  | atLeast (n : ℕ) (r : NR) (C : Concept NC NR) : Concept NC NR
  deriving DecidableEq

namespace Concept

variable {NC : Type uC} {NR : Type uR}

/-- Standard abbreviation `⊥ := ¬⊤`. -/
def bot : Concept NC NR := .neg .top

/-- Unfolding of `Concept.bot`. -/
theorem bot_eq : (bot : Concept NC NR) = .neg .top := by rfl

/-- Standard abbreviation `∃r.C := (≥ 1 r.C)`. -/
def existsRole (r : NR) (C : Concept NC NR) : Concept NC NR := .atLeast 1 r C

theorem atLeast_one_eq_existsRole (r : NR) (C : Concept NC NR) :
    Concept.atLeast 1 r C = existsRole r C := by
  simp [existsRole]

/-- Standard abbreviation `∀r.C := ¬∃r.¬C`. -/
def forallRole (r : NR) (C : Concept NC NR) : Concept NC NR := .neg (existsRole r (.neg C))

/-- Unfolding of `Concept.forallRole`. -/
theorem forallRole_eq (r : NR) (C : Concept NC NR) :
    forallRole r C = .neg (existsRole r (.neg C)) := by rfl

/-- Standard abbreviation `C ⊔ D := ¬(¬C ⊓ ¬D)`. -/
def or (C D : Concept NC NR) : Concept NC NR := .neg (.and (.neg C) (.neg D))

/-- Unfolding of `Concept.or`. -/
theorem or_eq (C D : Concept NC NR) :
    or C D = .neg (.and (.neg C) (.neg D)) := by rfl

/-- Standard abbreviation `C → D := ¬C ⊔ D`. -/
def imp (C D : Concept NC NR) : Concept NC NR := or (.neg C) D

/-- Standard abbreviation `(≤ n r.C) := ¬(≥ (n + 1) r.C)`. -/
def atMost (n : ℕ) (r : NR) (C : Concept NC NR) : Concept NC NR := .neg (.atLeast (n + 1) r C)

/-- Finite conjunction over a list of concepts (empty conjunction is `⊤`). -/
def bigAnd : List (Concept NC NR) → Concept NC NR
  | [] => .top
  | [C] => C
  | C :: cs => .and C (bigAnd cs)

/-- Finite disjunction over a list of concepts (empty disjunction is `⊥`). -/
def bigOr : List (Concept NC NR) → Concept NC NR
  | [] => bot
  | [C] => C
  | C :: cs => or C (bigOr cs)

/-- An ALC concept is an ALCQ concept in which every `(≥ n r.C)` subconcept has `n = 1`. -/
def IsALC : Concept NC NR → Prop
  | .top => True
  | .atom _ => True
  | .neg C => C.IsALC
  | .and C D => C.IsALC ∧ D.IsALC
  | .atLeast n _ C => n = 1 ∧ C.IsALC

/-- Decidable Boolean check for `IsALC`. -/
def isALCBool : Concept NC NR → Bool
  | .top => true
  | .atom _ => true
  | .neg C => C.isALCBool
  | .and C D => C.isALCBool && D.isALCBool
  | .atLeast n _ C => decide (n = 1) && C.isALCBool

theorem isALCBool_eq_true_iff (C : Concept NC NR) : C.isALCBool = true ↔ C.IsALC := by
  induction C with
  | top | atom _ => simp [isALCBool, IsALC]
  | neg C ih => simpa [isALCBool, IsALC] using ih
  | and C D ihC ihD => simp [isALCBool, IsALC, ihC, ihD]
  | atLeast n r C ih => simp [isALCBool, IsALC, ih]

instance instDecidablePredIsALC : DecidablePred (IsALC (NC := NC) (NR := NR)) :=
  fun C => decidable_of_iff (C.isALCBool = true) (isALCBool_eq_true_iff C)

@[simp] theorem isALC_top : (Concept.top : Concept NC NR).IsALC := by simp [IsALC]
@[simp] theorem isALC_atom (A : NC) : (Concept.atom A : Concept NC NR).IsALC := by simp [IsALC]
@[simp] theorem isALC_neg {C : Concept NC NR} : C.neg.IsALC ↔ C.IsALC := by simp [IsALC]
@[simp] theorem isALC_bot : (Concept.bot : Concept NC NR).IsALC := by simp [bot, IsALC]

theorem isALC_and_iff {C D : Concept NC NR} : (Concept.and C D).IsALC ↔ C.IsALC ∧ D.IsALC := by
  simp [IsALC]

theorem isALC_atLeast_iff {n : ℕ} {r : NR} {C : Concept NC NR} :
    (Concept.atLeast n r C).IsALC ↔ n = 1 ∧ C.IsALC := by
  simp [IsALC]

@[simp]
theorem isALC_existsRole {r : NR} {C : Concept NC NR} :
    (existsRole r C).IsALC ↔ C.IsALC := by
  simp [existsRole, IsALC]

@[simp]
theorem isALC_forallRole {r : NR} {C : Concept NC NR} :
    (forallRole r C).IsALC ↔ C.IsALC := by
  simp [forallRole, existsRole, IsALC]

theorem isALC_or_iff {C D : Concept NC NR} : (or C D).IsALC ↔ C.IsALC ∧ D.IsALC := by
  simp [or, IsALC]

theorem isALC_imp_iff {C D : Concept NC NR} : (imp C D).IsALC ↔ C.IsALC ∧ D.IsALC := by
  simp [imp, or, IsALC]

theorem isALC_bigAnd {cs : List (Concept NC NR)} (h : ∀ C ∈ cs, C.IsALC) :
    (bigAnd cs).IsALC := by
  induction cs with
  | nil => simp [bigAnd]
  | cons C cs ih =>
    cases cs with
    | nil => exact h C (by simp)
    | cons C' cs' =>
      exact isALC_and_iff.mpr ⟨h C (by simp), ih fun D hD => h D (by simp [hD])⟩

theorem isALC_bigOr {cs : List (Concept NC NR)} (h : ∀ C ∈ cs, C.IsALC) :
    (bigOr cs).IsALC := by
  induction cs with
  | nil => simp [bigOr]
  | cons C cs ih =>
    cases cs with
    | nil => exact h C (by simp)
    | cons C' cs' =>
      exact isALC_or_iff.mpr ⟨h C (by simp), ih fun D hD => h D (by simp [hD])⟩

/-- Role depth of a concept: maximal nesting depth of `(≥ n r.C)` constructors. -/
def roleDepth : Concept NC NR → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg C => C.roleDepth
  | .and C D => max C.roleDepth D.roleDepth
  | .atLeast _ _ C => C.roleDepth + 1

@[simp] theorem roleDepth_top : (Concept.top : Concept NC NR).roleDepth = 0 := by
  simp [roleDepth]
@[simp] theorem roleDepth_atom (A : NC) : (Concept.atom A : Concept NC NR).roleDepth = 0 := by
  simp [roleDepth]
@[simp] theorem roleDepth_neg (C : Concept NC NR) : C.neg.roleDepth = C.roleDepth := by
  simp [roleDepth]
@[simp] theorem roleDepth_and (C D : Concept NC NR) :
    (Concept.and C D).roleDepth = max C.roleDepth D.roleDepth := by
  simp [roleDepth]
@[simp] theorem roleDepth_atLeast (n : ℕ) (r : NR) (C : Concept NC NR) :
    (Concept.atLeast n r C).roleDepth = C.roleDepth + 1 := by
  simp [roleDepth]
@[simp] theorem roleDepth_bot : (Concept.bot : Concept NC NR).roleDepth = 0 := by
  simp [bot]
@[simp] theorem roleDepth_existsRole (r : NR) (C : Concept NC NR) :
    (existsRole r C).roleDepth = C.roleDepth + 1 := by
  simp [existsRole]
@[simp] theorem roleDepth_forallRole (r : NR) (C : Concept NC NR) :
    (forallRole r C).roleDepth = C.roleDepth + 1 := by
  simp [forallRole]
@[simp] theorem roleDepth_or (C D : Concept NC NR) :
    (or C D).roleDepth = max C.roleDepth D.roleDepth := by
  simp [or]
@[simp] theorem roleDepth_imp (C D : Concept NC NR) :
    (imp C D).roleDepth = max C.roleDepth D.roleDepth := by
  simp [imp]

theorem roleDepth_bigAnd_le {cs : List (Concept NC NR)} {k : ℕ}
    (h : ∀ C ∈ cs, C.roleDepth ≤ k) : (bigAnd cs).roleDepth ≤ k := by
  induction cs with
  | nil => simp [bigAnd]
  | cons C cs ih =>
    cases cs with
    | nil => exact h C (by simp)
    | cons C' cs' =>
      simpa [bigAnd] using max_le (h C (by simp)) (ih fun D hD => h D (by simp [hD]))

theorem roleDepth_bigOr_le {cs : List (Concept NC NR)} {k : ℕ}
    (h : ∀ C ∈ cs, C.roleDepth ≤ k) : (bigOr cs).roleDepth ≤ k := by
  induction cs with
  | nil => simp [bigOr]
  | cons C cs ih =>
    cases cs with
    | nil => exact h C (by simp)
    | cons C' cs' =>
      simpa [bigOr] using max_le (h C (by simp)) (ih fun D hD => h D (by simp [hD]))

/-- Syntax-tree node count of a concept (`≥ 1`). -/
def astSize : Concept NC NR → ℕ
  | .top => 1
  | .atom _ => 1
  | .neg C => C.astSize + 1
  | .and C D => C.astSize + D.astSize + 1
  | .atLeast _ _ C => C.astSize + 1

@[simp] theorem astSize_top : (Concept.top : Concept NC NR).astSize = 1 := by
  simp [astSize]
@[simp] theorem astSize_atom (A : NC) : (Concept.atom A : Concept NC NR).astSize = 1 := by
  simp [astSize]
@[simp] theorem astSize_neg (C : Concept NC NR) : C.neg.astSize = C.astSize + 1 := by
  simp [astSize]
@[simp] theorem astSize_and (C D : Concept NC NR) :
    (Concept.and C D).astSize = C.astSize + D.astSize + 1 := by
  simp [astSize]
@[simp] theorem astSize_atLeast (n : ℕ) (r : NR) (C : Concept NC NR) :
    (Concept.atLeast n r C).astSize = C.astSize + 1 := by
  simp [astSize]

theorem astSize_pos (C : Concept NC NR) : 0 < C.astSize := by
  cases C <;> simp

/-- Binary representation length of a natural number (`≥ 1`). -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- `bitLen 1 = 1`. -/
theorem bitLen_one : bitLen 1 = 1 := by
  unfold bitLen; decide

/-- If `n < 2 ^ k`, then `bitLen n ≤ k + 1`. -/
theorem bitLen_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) : bitLen n ≤ k + 1 := by
  unfold bitLen
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have hlt : Nat.log 2 n < k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega

theorem bitLen_pos (n : ℕ) : 0 < bitLen n := by
  unfold bitLen; exact Nat.succ_pos _

theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  unfold bitLen
  exact Nat.lt_pow_succ_log_self (by decide) n

/-- Word size of a concept over `ℕ` names, encoding numbers and names in binary. -/
def wordSize : Concept ℕ ℕ → ℕ
  | .top => 1
  | .atom A => bitLen A + 1
  | .neg C => C.wordSize + 1
  | .and C D => C.wordSize + D.wordSize + 1
  | .atLeast n r C => bitLen n + bitLen r + C.wordSize + 1

@[simp] theorem wordSize_top : (Concept.top : Concept ℕ ℕ).wordSize = 1 := by
  simp [wordSize]
@[simp] theorem wordSize_atom (A : ℕ) :
    (Concept.atom A : Concept ℕ ℕ).wordSize = bitLen A + 1 := by
  simp [wordSize]
@[simp] theorem wordSize_neg (C : Concept ℕ ℕ) : C.neg.wordSize = C.wordSize + 1 := by
  simp [wordSize]
@[simp] theorem wordSize_and (C D : Concept ℕ ℕ) :
    (Concept.and C D).wordSize = C.wordSize + D.wordSize + 1 := by
  simp [wordSize]
@[simp] theorem wordSize_atLeast (n r : ℕ) (C : Concept ℕ ℕ) :
    (Concept.atLeast n r C).wordSize = bitLen n + bitLen r + C.wordSize + 1 := by
  simp [wordSize]

theorem astSize_le_wordSize (C : Concept ℕ ℕ) : C.astSize ≤ C.wordSize := by
  induction C with
  | top => simp
  | atom A => simp
  | neg C ih => simp; omega
  | and C D ihC ihD => simp; omega
  | atLeast n r C ih => simp; omega

theorem wordSize_pos (C : Concept ℕ ℕ) : 0 < C.wordSize :=
  (astSize_pos C).trans_le (astSize_le_wordSize C)

/-- Raw subconcepts of a concept (not closed under single negation). -/
def rawSubconcepts [DecidableEq NC] [DecidableEq NR] : Concept NC NR → Finset (Concept NC NR)
  | .top => {.top}
  | .atom A => {.atom A}
  | .neg C => insert (.neg C) C.rawSubconcepts
  | .and C D => insert (.and C D) (C.rawSubconcepts ∪ D.rawSubconcepts)
  | .atLeast n r C => insert (.atLeast n r C) C.rawSubconcepts

@[simp] theorem rawSubconcepts_top [DecidableEq NC] [DecidableEq NR] :
    (Concept.top : Concept NC NR).rawSubconcepts = {.top} := by
  simp [rawSubconcepts]

@[simp] theorem rawSubconcepts_atom [DecidableEq NC] [DecidableEq NR] (A : NC) :
    (Concept.atom A : Concept NC NR).rawSubconcepts = {.atom A} := by
  simp [rawSubconcepts]

@[simp] theorem rawSubconcepts_neg [DecidableEq NC] [DecidableEq NR] (C : Concept NC NR) :
    C.neg.rawSubconcepts = insert C.neg C.rawSubconcepts := by
  simp [rawSubconcepts]

@[simp] theorem rawSubconcepts_and [DecidableEq NC] [DecidableEq NR] (C D : Concept NC NR) :
    (Concept.and C D).rawSubconcepts = insert (.and C D) (C.rawSubconcepts ∪ D.rawSubconcepts) := by
  simp [rawSubconcepts]

@[simp] theorem rawSubconcepts_atLeast [DecidableEq NC] [DecidableEq NR]
    (n : ℕ) (r : NR) (C : Concept NC NR) :
    (Concept.atLeast n r C).rawSubconcepts = insert (.atLeast n r C) C.rawSubconcepts := by
  simp [rawSubconcepts]

theorem self_mem_rawSubconcepts [DecidableEq NC] [DecidableEq NR] (C : Concept NC NR) :
    C ∈ C.rawSubconcepts := by
  cases C <;> simp [rawSubconcepts]

theorem mem_rawSubconcepts_neg [DecidableEq NC] [DecidableEq NR] (C : Concept NC NR) :
    C ∈ C.neg.rawSubconcepts := by
  simp [rawSubconcepts, self_mem_rawSubconcepts]

theorem mem_rawSubconcepts_and_left [DecidableEq NC] [DecidableEq NR] (C D : Concept NC NR) :
    C ∈ (Concept.and C D).rawSubconcepts := by
  simp [rawSubconcepts, self_mem_rawSubconcepts]

theorem mem_rawSubconcepts_and_right [DecidableEq NC] [DecidableEq NR] (C D : Concept NC NR) :
    D ∈ (Concept.and C D).rawSubconcepts := by
  simp [rawSubconcepts, self_mem_rawSubconcepts]

theorem mem_rawSubconcepts_atLeast [DecidableEq NC] [DecidableEq NR]
    (n : ℕ) (r : NR) (C : Concept NC NR) :
    C ∈ (Concept.atLeast n r C).rawSubconcepts := by
  simp [rawSubconcepts, self_mem_rawSubconcepts]

theorem mem_rawSubconcepts_existsRole [DecidableEq NC] [DecidableEq NR]
    (r : NR) (C : Concept NC NR) :
    C ∈ (Concept.existsRole r C).rawSubconcepts := by
  rw [← atLeast_one_eq_existsRole]
  exact mem_rawSubconcepts_atLeast 1 r C

theorem isALC_of_mem_rawSubconcepts [DecidableEq NC] [DecidableEq NR] {C E : Concept NC NR}
    (hC : C.IsALC) (hE : E ∈ C.rawSubconcepts) : E.IsALC := by
  induction C with
  | top | atom _ =>
    simp only [rawSubconcepts, Finset.mem_singleton] at hE
    subst hE; exact hC
  | neg C ih =>
    simp only [rawSubconcepts, Finset.mem_insert] at hE
    rcases hE with rfl | hE
    · exact hC
    · exact ih (isALC_neg.mp hC) hE
  | and C D ihC ihD =>
    simp only [rawSubconcepts, Finset.mem_insert, Finset.mem_union] at hE
    have hCD := isALC_and_iff.mp hC
    rcases hE with rfl | hE | hE
    · exact hC
    · exact ihC hCD.1 hE
    · exact ihD hCD.2 hE
  | atLeast n r C ih =>
    simp only [rawSubconcepts, Finset.mem_insert] at hE
    have hAt := isALC_atLeast_iff.mp hC
    rcases hE with rfl | hE
    · exact hC
    · exact ih hAt.2 hE

theorem card_rawSubconcepts_le_astSize [DecidableEq NC] [DecidableEq NR] (C : Concept NC NR) :
    C.rawSubconcepts.card ≤ C.astSize := by
  induction C with
  | top | atom _ => simp [rawSubconcepts]
  | neg C ih =>
    simpa [rawSubconcepts] using (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
  | and C D ihC ihD =>
    calc (insert (Concept.and C D) (C.rawSubconcepts ∪ D.rawSubconcepts)).card
        ≤ (C.rawSubconcepts ∪ D.rawSubconcepts).card + 1 := Finset.card_insert_le _ _
      _ ≤ C.rawSubconcepts.card + D.rawSubconcepts.card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ C.astSize + D.astSize + 1 := by omega
  | atLeast n r C ih =>
    simpa [rawSubconcepts] using (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

theorem rawSubconcepts_sub [DecidableEq NC] [DecidableEq NR] {C D : Concept NC NR}
    (h : C ∈ D.rawSubconcepts) : C.rawSubconcepts ⊆ D.rawSubconcepts := by
  induction D with
  | top | atom _ =>
    simp only [rawSubconcepts, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | neg E ih =>
    simp only [rawSubconcepts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and E F ihE ihF =>
    simp only [rawSubconcepts, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ihE h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihF h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | atLeast n r E ih =>
    simp only [rawSubconcepts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)

/-- Single negation `dotNeg`: strips an outer negation if present, otherwise prepends one. -/
def dotNeg : Concept NC NR → Concept NC NR
  | .neg C => C
  | C => .neg C

@[simp] theorem dotNeg_neg (C : Concept NC NR) : dotNeg (.neg C) = C := by
  simp [dotNeg]

@[simp] theorem dotNeg_top : dotNeg (Concept.top : Concept NC NR) = .neg .top := by
  simp [dotNeg]

@[simp] theorem dotNeg_atom (A : NC) :
    dotNeg (Concept.atom A : Concept NC NR) = .neg (.atom A) := by
  simp [dotNeg]

@[simp] theorem dotNeg_and (C D : Concept NC NR) :
    dotNeg (Concept.and C D) = .neg (.and C D) := by
  simp [dotNeg]

@[simp] theorem dotNeg_atLeast (n : ℕ) (r : NR) (C : Concept NC NR) :
    dotNeg (Concept.atLeast n r C) = .neg (.atLeast n r C) := by
  simp [dotNeg]

@[simp] theorem dotNeg_existsRole (r : NR) (C : Concept NC NR) :
    dotNeg (Concept.existsRole r C) = .neg (.existsRole r C) := by
  rw [← atLeast_one_eq_existsRole]; simp

@[simp] theorem isALC_dotNeg {C : Concept NC NR} : (dotNeg C).IsALC ↔ C.IsALC := by
  cases C <;> simp [dotNeg]

theorem dotNeg_dotNeg_of_not_neg {C : Concept NC NR} (h : ∀ D, C ≠ .neg D) :
    dotNeg (dotNeg C) = C := by
  cases C with
  | neg D => exact False.elim (h D rfl)
  | top | atom _ | and _ _ | atLeast _ _ _ => simp [dotNeg]

/-- Single-negation closure of a finite set of concepts. -/
def negClosure [DecidableEq NC] [DecidableEq NR] (S : Finset (Concept NC NR)) :
    Finset (Concept NC NR) :=
  S ∪ S.image dotNeg

theorem mem_negClosure_iff [DecidableEq NC] [DecidableEq NR] {S : Finset (Concept NC NR)}
    {C : Concept NC NR} :
    C ∈ negClosure S ↔ C ∈ S ∨ ∃ D ∈ S, dotNeg D = C := by
  simp [negClosure]

theorem mem_of_mem_negClosure_not_neg [DecidableEq NC] [DecidableEq NR]
    {S : Finset (Concept NC NR)} (hclosed : ∀ D, Concept.neg D ∈ S → D ∈ S)
    {C : Concept NC NR} (hnot : ∀ D, C ≠ .neg D) (h : C ∈ negClosure S) : C ∈ S := by
  rcases mem_negClosure_iff.mp h with hC | ⟨D, hD, hEq⟩
  · exact hC
  · cases D with
    | neg E =>
      simp only [dotNeg_neg] at hEq
      subst hEq
      exact hclosed E hD
    | top | atom _ | and _ _ | atLeast _ _ _ =>
      simp only [dotNeg_top, dotNeg_atom, dotNeg_and, dotNeg_atLeast] at hEq
      exact False.elim (hnot _ hEq.symm)

theorem subset_negClosure [DecidableEq NC] [DecidableEq NR] (S : Finset (Concept NC NR)) :
    S ⊆ negClosure S := Finset.subset_union_left

theorem dotNeg_mem_negClosure_of_closed [DecidableEq NC] [DecidableEq NR]
    {S : Finset (Concept NC NR)} (hclosed : ∀ D, Concept.neg D ∈ S → D ∈ S)
    {C : Concept NC NR} (h : C ∈ negClosure S) : dotNeg C ∈ negClosure S := by
  simp only [negClosure, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with hC | ⟨D, hD, rfl⟩
  · exact Or.inr ⟨C, hC, rfl⟩
  · cases D with
    | neg E =>
      have hE : E ∈ S := hclosed E hD
      exact Or.inr ⟨E, hE, rfl⟩
    | top | atom _ | and _ _ | atLeast _ _ _ =>
      simpa [dotNeg] using Or.inl hD

theorem card_negClosure_le [DecidableEq NC] [DecidableEq NR] (S : Finset (Concept NC NR)) :
    (negClosure S).card ≤ 2 * S.card := by
  calc (negClosure S).card
      ≤ S.card + (S.image dotNeg).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by omega

end Concept

/-! ### Signatures, Inclusions, and Ontologies -/

/-- A signature consists of a set of concept names and a set of role names. -/
@[ext]
structure Signature (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  /-- Allowed concept names. -/
  concepts : Set NC
  /-- Allowed role names. -/
  roles : Set NR

/-- Whether a concept uses only concept and role names from `sig`. -/
def Concept.InSignature {NC : Type uC} {NR : Type uR} (sig : Signature NC NR) :
    Concept NC NR → Prop
  | .top => True
  | .atom A => A ∈ sig.concepts
  | .neg C => C.InSignature sig
  | .and C D => C.InSignature sig ∧ D.InSignature sig
  | .atLeast _ r C => r ∈ sig.roles ∧ C.InSignature sig

namespace Concept

variable {NC : Type uC} {NR : Type uR} {sig : Signature NC NR}

@[simp] theorem inSignature_top : (Concept.top : Concept NC NR).InSignature sig := by
  simp [InSignature]
@[simp] theorem inSignature_atom (A : NC) :
    (Concept.atom A : Concept NC NR).InSignature sig ↔ A ∈ sig.concepts := by
  simp [InSignature]
@[simp] theorem inSignature_neg {C : Concept NC NR} :
    C.neg.InSignature sig ↔ C.InSignature sig := by
  simp [InSignature]
@[simp] theorem inSignature_bot : (Concept.bot : Concept NC NR).InSignature sig := by
  simp [bot]

theorem inSignature_and_iff {C D : Concept NC NR} :
    (Concept.and C D).InSignature sig ↔ C.InSignature sig ∧ D.InSignature sig := by
  simp [InSignature]

theorem inSignature_atLeast_iff {n : ℕ} {r : NR} {C : Concept NC NR} :
    (Concept.atLeast n r C).InSignature sig ↔ r ∈ sig.roles ∧ C.InSignature sig := by
  simp [InSignature]

theorem inSignature_existsRole_iff {r : NR} {C : Concept NC NR} :
    (existsRole r C).InSignature sig ↔ r ∈ sig.roles ∧ C.InSignature sig := by
  simp [existsRole, InSignature]

theorem inSignature_forallRole_iff {r : NR} {C : Concept NC NR} :
    (forallRole r C).InSignature sig ↔ r ∈ sig.roles ∧ C.InSignature sig := by
  simp [forallRole, existsRole, InSignature]

theorem inSignature_or_iff {C D : Concept NC NR} :
    (or C D).InSignature sig ↔ C.InSignature sig ∧ D.InSignature sig := by
  simp [or, InSignature]

theorem inSignature_imp_iff {C D : Concept NC NR} :
    (imp C D).InSignature sig ↔ C.InSignature sig ∧ D.InSignature sig := by
  simp [imp, or, InSignature]

theorem inSignature_bigAnd {cs : List (Concept NC NR)} (h : ∀ C ∈ cs, C.InSignature sig) :
    (bigAnd cs).InSignature sig := by
  induction cs with
  | nil => simp [bigAnd]
  | cons C cs ih =>
    cases cs with
    | nil => exact h C (by simp)
    | cons C' cs' =>
      exact inSignature_and_iff.mpr ⟨h C (by simp), ih fun D hD => h D (by simp [hD])⟩

theorem inSignature_bigOr {cs : List (Concept NC NR)} (h : ∀ C ∈ cs, C.InSignature sig) :
    (bigOr cs).InSignature sig := by
  induction cs with
  | nil => simp [bigOr]
  | cons C cs ih =>
    cases cs with
    | nil => exact h C (by simp)
    | cons C' cs' =>
      exact inSignature_or_iff.mpr ⟨h C (by simp), ih fun D hD => h D (by simp [hD])⟩

theorem inSignature_mono {sig₁ sig₂ : Signature NC NR}
    (hC : sig₁.concepts ⊆ sig₂.concepts) (hR : sig₁.roles ⊆ sig₂.roles)
    {C : Concept NC NR} (h : C.InSignature sig₁) : C.InSignature sig₂ := by
  induction C with
  | top => simp
  | atom A => exact hC (by simpa [InSignature] using h)
  | neg C ih => exact ih (by simpa [InSignature] using h)
  | and C D ihC ihD =>
    rw [inSignature_and_iff] at h ⊢
    exact ⟨ihC h.1, ihD h.2⟩
  | atLeast n r C ih =>
    rw [inSignature_atLeast_iff] at h ⊢
    exact ⟨hR h.1, ih h.2⟩

/-- Combined predicate: an `ALC(sig)` concept is an ALC concept using only symbols in `sig`. -/
structure IsALCSig (sig : Signature NC NR) (C : Concept NC NR) : Prop where
  /-- The concept is an ALC concept. -/
  isALC : C.IsALC
  /-- All symbols in the concept belong to `sig`. -/
  inSignature : C.InSignature sig

theorem isALCSig_iff {C : Concept NC NR} :
    C.IsALCSig sig ↔ C.IsALC ∧ C.InSignature sig :=
  ⟨fun h => ⟨h.isALC, h.inSignature⟩, fun h => ⟨h.1, h.2⟩⟩

end Concept

/-- A concept inclusion `C ⊑ D`. -/
@[ext]
structure ConceptInclusion (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  /-- Left-hand concept `C`. -/
  lhs : Concept NC NR
  /-- Right-hand concept `D`. -/
  rhs : Concept NC NR
  deriving DecidableEq

/-- A role inclusion `r ⊑ s`. -/
@[ext]
structure RoleInclusion (NR : Type uR) : Type uR where
  /-- Subrole `r`. -/
  lhs : NR
  /-- Superrole `s`. -/
  rhs : NR
  deriving DecidableEq

/-- An ALCH ontology: a finite set of ALC concept inclusions and role inclusions. -/
@[ext]
structure ALCHOntology (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  /-- Finite set of concept inclusions. -/
  cis : Finset (ConceptInclusion NC NR)
  /-- Finite set of role inclusions. -/
  ris : Finset (RoleInclusion NR)
  /-- Every concept inclusion uses ALC concepts. -/
  cis_isALC : ∀ ci ∈ cis, ci.lhs.IsALC ∧ ci.rhs.IsALC

/-- An ALCQ ontology: a finite set of ALCQ concept inclusions. -/
@[ext]
structure ALCQOntology (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  /-- Finite set of concept inclusions. -/
  cis : Finset (ConceptInclusion NC NR)

/-- Word size of an ALCH ontology over `ℕ` names. -/
def ALCHOntology.wordSize (O : ALCHOntology ℕ ℕ) : ℕ :=
  O.cis.sum (fun ci => ci.lhs.wordSize + ci.rhs.wordSize + 1) +
    O.ris.sum (fun ri => Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1)

theorem ALCHOntology.wordSize_eq (O : ALCHOntology ℕ ℕ) :
    O.wordSize = O.cis.sum (fun ci => ci.lhs.wordSize + ci.rhs.wordSize + 1) +
      O.ris.sum (fun ri => Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1) := by
  simp [ALCHOntology.wordSize]

/-- Word size of an ALCQ ontology over `ℕ` names. -/
def ALCQOntology.wordSize (O : ALCQOntology ℕ ℕ) : ℕ :=
  O.cis.sum (fun ci => ci.lhs.wordSize + ci.rhs.wordSize + 1)

theorem ALCQOntology.wordSize_eq (O : ALCQOntology ℕ ℕ) :
    O.wordSize = O.cis.sum (fun ci => ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
  simp [ALCQOntology.wordSize]

/-- Empty ALCH ontology. -/
def ALCHOntology.empty {NC : Type uC} {NR : Type uR} : ALCHOntology NC NR where
  cis := ∅
  ris := ∅
  cis_isALC := by simp

@[simp] theorem ALCHOntology.cis_empty {NC : Type uC} {NR : Type uR} :
    (ALCHOntology.empty : ALCHOntology NC NR).cis = ∅ := by
  simp [ALCHOntology.empty]

@[simp] theorem ALCHOntology.ris_empty {NC : Type uC} {NR : Type uR} :
    (ALCHOntology.empty : ALCHOntology NC NR).ris = ∅ := by
  simp [ALCHOntology.empty]

/-- Empty ALCQ ontology. -/
def ALCQOntology.empty {NC : Type uC} {NR : Type uR} : ALCQOntology NC NR where
  cis := ∅

@[simp] theorem ALCQOntology.cis_empty {NC : Type uC} {NR : Type uR} :
    (ALCQOntology.empty : ALCQOntology NC NR).cis = ∅ := by
  simp [ALCQOntology.empty]

/-! ### Interpretations and Semantics -/

/-- A description logic interpretation `I = (Δ^I, ·^I)` with non-empty domain `Δ^I`. -/
structure Interpretation (NC : Type uC) (NR : Type uR) : Type (max (u + 1) uC uR) where
  /-- Non-empty domain `Δ^I`. -/
  Domain : Type u
  /-- Non-emptiness witness for `Δ^I`. -/
  nonempty : Nonempty Domain
  /-- Interpretation of concept names `A^I ⊆ Δ^I`. -/
  interpC : NC → Set Domain
  /-- Interpretation of role names `r^I ⊆ Δ^I × Δ^I`. -/
  interpR : NR → Domain → Domain → Prop

namespace Concept

variable {NC : Type uC} {NR : Type uR}

/-- Extension `C^I ⊆ Δ^I` of an ALCQ concept `C` in an interpretation `I`. -/
def eval (I : Interpretation.{u} NC NR) : Concept NC NR → Set I.Domain
  | .top => Set.univ
  | .atom A => I.interpC A
  | .neg C => (C.eval I)ᶜ
  | .and C D => C.eval I ∩ D.eval I
  | .atLeast n r C =>
    {d | (n : ℕ∞) ≤ ENat.card {e : I.Domain // I.interpR r d e ∧ e ∈ C.eval I}}

@[simp] theorem eval_top (I : Interpretation.{u} NC NR) :
    (Concept.top : Concept NC NR).eval I = Set.univ := by
  simp [eval]

@[simp] theorem eval_atom (I : Interpretation.{u} NC NR) (A : NC) :
    (Concept.atom A : Concept NC NR).eval I = I.interpC A := by
  simp [eval]

@[simp] theorem eval_neg (I : Interpretation.{u} NC NR) (C : Concept NC NR) :
    C.neg.eval I = (C.eval I)ᶜ := by
  simp [eval]

@[simp] theorem eval_and (I : Interpretation.{u} NC NR) (C D : Concept NC NR) :
    (Concept.and C D).eval I = C.eval I ∩ D.eval I := by
  simp [eval]

@[simp] theorem mem_eval_atLeast {I : Interpretation.{u} NC NR} {n : ℕ} {r : NR}
    {C : Concept NC NR} {d : I.Domain} :
    d ∈ (Concept.atLeast n r C).eval I ↔
      (n : ℕ∞) ≤ ENat.card {e : I.Domain // I.interpR r d e ∧ e ∈ C.eval I} := by
  simp [eval]

@[simp] theorem eval_bot (I : Interpretation.{u} NC NR) :
    (Concept.bot : Concept NC NR).eval I = ∅ := by
  simp [bot]

@[simp] theorem eval_or (I : Interpretation.{u} NC NR) (C D : Concept NC NR) :
    (or C D).eval I = C.eval I ∪ D.eval I := by
  ext d; simp [or]

@[simp] theorem mem_eval_imp {I : Interpretation.{u} NC NR} {C D : Concept NC NR} {d : I.Domain} :
    d ∈ (imp C D).eval I ↔ (d ∈ C.eval I → d ∈ D.eval I) := by
  simp [imp]; tauto

theorem mem_eval_existsRole {I : Interpretation.{u} NC NR} {r : NR} {C : Concept NC NR}
    {d : I.Domain} :
    d ∈ (existsRole r C).eval I ↔ ∃ e, I.interpR r d e ∧ e ∈ C.eval I := by
  simp only [existsRole, mem_eval_atLeast, Nat.cast_one]
  rw [Order.one_le_iff_pos, ENat.card_pos_iff_nonempty]
  exact ⟨fun ⟨⟨e, he⟩⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨⟨e, he⟩⟩⟩

theorem mem_eval_forallRole {I : Interpretation.{u} NC NR} {r : NR} {C : Concept NC NR}
    {d : I.Domain} :
    d ∈ (forallRole r C).eval I ↔ ∀ e, I.interpR r d e → e ∈ C.eval I := by
  simp only [forallRole, eval_neg, Set.mem_compl_iff, mem_eval_existsRole]
  push Not
  rfl

theorem mem_eval_atMost {I : Interpretation.{u} NC NR} {n : ℕ} {r : NR} {C : Concept NC NR}
    {d : I.Domain} :
    d ∈ (atMost n r C).eval I ↔
      ENat.card {e : I.Domain // I.interpR r d e ∧ e ∈ C.eval I} ≤ n := by
  simp only [atMost, eval_neg, Set.mem_compl_iff, mem_eval_atLeast, not_le]
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (by simp)]

theorem mem_eval_dotNeg {I : Interpretation.{u} NC NR} {C : Concept NC NR} {d : I.Domain} :
    d ∈ (dotNeg C).eval I ↔ d ∉ C.eval I := by
  cases C <;> simp [dotNeg]; tauto

theorem mem_eval_bigAnd {I : Interpretation.{u} NC NR} {cs : List (Concept NC NR)} {d : I.Domain} :
    d ∈ (bigAnd cs).eval I ↔ ∀ C ∈ cs, d ∈ C.eval I := by
  induction cs with
  | nil => simp [bigAnd]
  | cons C cs ih =>
    cases cs with
    | nil => simp [bigAnd]
    | cons C' cs' =>
      simp only [bigAnd, eval_and, Set.mem_inter_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem mem_eval_bigOr {I : Interpretation.{u} NC NR} {cs : List (Concept NC NR)} {d : I.Domain} :
    d ∈ (bigOr cs).eval I ↔ ∃ C ∈ cs, d ∈ C.eval I := by
  induction cs with
  | nil => simp [bigOr]
  | cons C cs ih =>
    cases cs with
    | nil => simp [bigOr]
    | cons C' cs' =>
      simp only [bigOr, eval_or, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

end Concept

namespace Interpretation

variable {NC : Type uC} {NR : Type uR}

/-- An interpretation `I` satisfies a concept inclusion `C ⊑ D` if `C^I ⊆ D^I`. -/
def SatisfiesCI (I : Interpretation.{u} NC NR) (ci : ConceptInclusion NC NR) : Prop :=
  ci.lhs.eval I ⊆ ci.rhs.eval I

theorem satisfiesCI_iff {I : Interpretation.{u} NC NR} {ci : ConceptInclusion NC NR} :
    I.SatisfiesCI ci ↔ ∀ d, d ∈ ci.lhs.eval I → d ∈ ci.rhs.eval I := by
  simp [SatisfiesCI, Set.subset_def]

/-- An interpretation `I` satisfies a role inclusion `r ⊑ s` if `r^I ⊆ s^I`. -/
def SatisfiesRI (I : Interpretation.{u} NC NR) (ri : RoleInclusion NR) : Prop :=
  ∀ d e, I.interpR ri.lhs d e → I.interpR ri.rhs d e

theorem satisfiesRI_iff {I : Interpretation.{u} NC NR} {ri : RoleInclusion NR} :
    I.SatisfiesRI ri ↔ ∀ d e, I.interpR ri.lhs d e → I.interpR ri.rhs d e := by
  simp [SatisfiesRI]

/-- `I` is a model of an ALCH ontology `O`. -/
structure ModelsALCH (I : Interpretation.{u} NC NR) (O : ALCHOntology NC NR) : Prop where
  /-- Every concept inclusion in `O` is satisfied by `I`. -/
  cis : ∀ ci ∈ O.cis, I.SatisfiesCI ci
  /-- Every role inclusion in `O` is satisfied by `I`. -/
  ris : ∀ ri ∈ O.ris, I.SatisfiesRI ri

/-- `I` is a model of an ALCQ ontology `O`. -/
structure ModelsALCQ (I : Interpretation.{u} NC NR) (O : ALCQOntology NC NR) : Prop where
  /-- Every concept inclusion in `O` is satisfied by `I`. -/
  cis : ∀ ci ∈ O.cis, I.SatisfiesCI ci

/-- Lift an interpretation to a higher universe `max u v`. -/
@[expose] def ulift (I : Interpretation.{u} NC NR) : Interpretation.{max u v} NC NR where
  Domain := ULift.{v} I.Domain
  nonempty := ⟨ULift.up I.nonempty.some⟩
  interpC A := {x : ULift.{v} I.Domain | x.down ∈ I.interpC A}
  interpR r x y := I.interpR r x.down y.down

/-- Lift a domain element into `ulift I`. -/
@[expose] def uliftPt (I : Interpretation.{u} NC NR) (d : I.Domain) : (ulift.{u, v} I).Domain :=
  ULift.up d

/-- Project a domain element out of `ulift I`. -/
@[expose] def uliftDown (I : Interpretation.{u} NC NR) (x : (ulift.{u, v} I).Domain) : I.Domain :=
  x.down

theorem uliftDown_uliftPt (I : Interpretation.{u} NC NR) (d : I.Domain) :
    uliftDown.{u, v} I (uliftPt.{u, v} I d) = d :=
  rfl

theorem mem_ulift_interpC (I : Interpretation.{u} NC NR) (A : NC)
    (x : (ulift.{u, v} I).Domain) :
    x ∈ (ulift.{u, v} I).interpC A ↔ uliftDown.{u, v} I x ∈ I.interpC A :=
  Iff.rfl

theorem ulift_interpR (I : Interpretation.{u} NC NR) (r : NR)
    (x y : (ulift.{u, v} I).Domain) :
    (ulift.{u, v} I).interpR r x y ↔
      I.interpR r (uliftDown.{u, v} I x) (uliftDown.{u, v} I y) :=
  Iff.rfl

theorem mem_eval_ulift (I : Interpretation.{u} NC NR) (C : Concept NC NR)
    (x : (ulift.{u, v} I).Domain) :
    x ∈ C.eval (ulift.{u, v} I) ↔ uliftDown.{u, v} I x ∈ C.eval I := by
  induction C generalizing x with
  | top => simp
  | atom A => simp only [Concept.eval_atom, ulift, uliftDown]; exact Iff.rfl
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    simp only [Concept.mem_eval_atLeast]
    have hcard :
        ENat.card {y : (ulift.{u, v} I).Domain //
            (ulift.{u, v} I).interpR r x y ∧ y ∈ C.eval (ulift.{u, v} I)} =
          ENat.card {e : I.Domain // I.interpR r (uliftDown.{u, v} I x) e ∧ e ∈ C.eval I} := by
      refine ENat.card_congr ?_
      refine ⟨fun ⟨y, hy⟩ => ⟨uliftDown.{u, v} I y, hy.1, (ih y).mp hy.2⟩,
        fun ⟨e, he⟩ => ⟨uliftPt.{u, v} I e, he.1, (ih (uliftPt.{u, v} I e)).mpr he.2⟩,
        fun ⟨y, _⟩ => by ext; rfl, fun ⟨e, _⟩ => by ext; rfl⟩
    rw [hcard]

theorem mem_eval_uliftPt (I : Interpretation.{u} NC NR) (C : Concept NC NR) (d : I.Domain) :
    uliftPt.{u, v} I d ∈ C.eval (ulift.{u, v} I) ↔ d ∈ C.eval I :=
  mem_eval_ulift.{u, v} I C (uliftPt.{u, v} I d)

theorem modelsALCH_ulift {I : Interpretation.{u} NC NR} {O : ALCHOntology NC NR}
    (h : I.ModelsALCH O) : (ulift.{u, v} I).ModelsALCH O := by
  refine ⟨fun ci hci x hx => ?_, fun ri hri x y hxy => h.ris ri hri x.down y.down hxy⟩
  exact (mem_eval_ulift I ci.rhs x).mpr (h.cis ci hci ((mem_eval_ulift I ci.lhs x).mp hx))

theorem modelsALCQ_ulift {I : Interpretation.{u} NC NR} {O : ALCQOntology NC NR}
    (h : I.ModelsALCQ O) : (ulift.{u, v} I).ModelsALCQ O := by
  refine ⟨fun ci hci x hx => ?_⟩
  exact (mem_eval_ulift I ci.rhs x).mpr (h.cis ci hci ((mem_eval_ulift I ci.lhs x).mp hx))

/-- Disjoint union of two interpretations. -/
@[expose] def disjUnion (I J : Interpretation.{u} NC NR) : Interpretation.{u} NC NR where
  Domain := I.Domain ⊕ J.Domain
  nonempty := ⟨Sum.inl I.nonempty.some⟩
  interpC A :=
    {x : I.Domain ⊕ J.Domain |
      match x with
      | .inl d => d ∈ I.interpC A
      | .inr e => e ∈ J.interpC A}
  interpR r x y :=
    match x, y with
    | .inl d, .inl d' => I.interpR r d d'
    | .inr e, .inr e' => J.interpR r e e'
    | _, _ => False

/-- Left injection into the disjoint union `I.disjUnion J`. -/
@[expose] def disjUnionInl (I J : Interpretation.{u} NC NR) (d : I.Domain) :
    (I.disjUnion J).Domain :=
  Sum.inl d

/-- Right injection into the disjoint union `I.disjUnion J`. -/
@[expose] def disjUnionInr (I J : Interpretation.{u} NC NR) (e : J.Domain) :
    (I.disjUnion J).Domain :=
  Sum.inr e

theorem mem_eval_disjUnion_inl (I J : Interpretation.{u} NC NR) (C : Concept NC NR)
    (d : I.Domain) :
    disjUnionInl I J d ∈ C.eval (I.disjUnion J) ↔ d ∈ C.eval I := by
  induction C generalizing d with
  | top => simp
  | atom A => simp only [Concept.eval_atom, disjUnion, disjUnionInl]; exact Iff.rfl
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    simp only [Concept.mem_eval_atLeast]
    have hcard :
        ENat.card {y : (I.disjUnion J).Domain //
            (I.disjUnion J).interpR r (disjUnionInl I J d) y ∧ y ∈ C.eval (I.disjUnion J)} =
          ENat.card {e : I.Domain // I.interpR r d e ∧ e ∈ C.eval I} := by
      refine ENat.card_congr ?_
      refine
        { toFun := fun ⟨y, hy⟩ =>
            match y, hy with
            | .inl e, ⟨hr, hC⟩ => ⟨e, hr, (ih e).mp hC⟩
            | .inr _, ⟨hr, _⟩ => False.elim hr
          invFun := fun ⟨e, he⟩ => ⟨disjUnionInl I J e, he.1, (ih e).mpr he.2⟩
          left_inv := fun ⟨y, hy⟩ => by
            cases y with
            | inl e => rfl
            | inr _ => exact False.elim hy.1
          right_inv := fun ⟨e, _⟩ => rfl }
    rw [hcard]

theorem mem_eval_disjUnion_inr (I J : Interpretation.{u} NC NR) (C : Concept NC NR)
    (e : J.Domain) :
    disjUnionInr I J e ∈ C.eval (I.disjUnion J) ↔ e ∈ C.eval J := by
  induction C generalizing e with
  | top => simp
  | atom A => simp only [Concept.eval_atom, disjUnion, disjUnionInr]; exact Iff.rfl
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    simp only [Concept.mem_eval_atLeast]
    have hcard :
        ENat.card {y : (I.disjUnion J).Domain //
            (I.disjUnion J).interpR r (disjUnionInr I J e) y ∧ y ∈ C.eval (I.disjUnion J)} =
          ENat.card {e' : J.Domain // J.interpR r e e' ∧ e' ∈ C.eval J} := by
      refine ENat.card_congr ?_
      refine
        { toFun := fun ⟨y, hy⟩ =>
            match y, hy with
            | .inr e', ⟨hr, hC⟩ => ⟨e', hr, (ih e').mp hC⟩
            | .inl _, ⟨hr, _⟩ => False.elim hr
          invFun := fun ⟨e', he'⟩ => ⟨disjUnionInr I J e', he'.1, (ih e').mpr he'.2⟩
          left_inv := fun ⟨y, hy⟩ => by
            cases y with
            | inr e' => rfl
            | inl _ => exact False.elim hy.1
          right_inv := fun ⟨e', _⟩ => rfl }
    rw [hcard]

theorem modelsALCH_disjUnion {I J : Interpretation.{u} NC NR} {O : ALCHOntology NC NR}
    (hI : I.ModelsALCH O) (hJ : J.ModelsALCH O) : (I.disjUnion J).ModelsALCH O := by
  refine ⟨fun ci hci x hx => ?_, fun ri hri x y hxy => ?_⟩
  · cases x with
    | inl d =>
      exact (mem_eval_disjUnion_inl I J ci.rhs d).mpr
        (hI.cis ci hci ((mem_eval_disjUnion_inl I J ci.lhs d).mp hx))
    | inr e =>
      exact (mem_eval_disjUnion_inr I J ci.rhs e).mpr
        (hJ.cis ci hci ((mem_eval_disjUnion_inr I J ci.lhs e).mp hx))
  · cases x <;> cases y
    · exact hI.ris ri hri _ _ hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact hJ.ris ri hri _ _ hxy

theorem modelsALCQ_disjUnion {I J : Interpretation.{u} NC NR} {O : ALCQOntology NC NR}
    (hI : I.ModelsALCQ O) (hJ : J.ModelsALCQ O) : (I.disjUnion J).ModelsALCQ O := by
  refine ⟨fun ci hci x hx => ?_⟩
  cases x with
  | inl d =>
    exact (mem_eval_disjUnion_inl I J ci.rhs d).mpr
      (hI.cis ci hci ((mem_eval_disjUnion_inl I J ci.lhs d).mp hx))
  | inr e =>
    exact (mem_eval_disjUnion_inr I J ci.rhs e).mpr
      (hJ.cis ci hci ((mem_eval_disjUnion_inr I J ci.lhs e).mp hx))

/-- Indexed disjoint union of a non-empty finite family of interpretations. -/
@[expose] def iDisjUnion {k : ℕ} (hk : 0 < k) (f : Fin k → Interpretation.{u} NC NR) :
    Interpretation.{u} NC NR where
  Domain := Sigma fun i : Fin k => (f i).Domain
  nonempty := ⟨⟨⟨0, hk⟩, (f ⟨0, hk⟩).nonempty.some⟩⟩
  interpC A := {x : Sigma fun i : Fin k => (f i).Domain | x.2 ∈ (f x.1).interpC A}
  interpR r x y := ∃ h : x.1 = y.1, (f x.1).interpR r x.2 (h ▸ y.2)

/-- Injection of an element of `f i` into `iDisjUnion hk f`. -/
@[expose] def iDisjUnionMk {k : ℕ} (hk : 0 < k) (f : Fin k → Interpretation.{u} NC NR)
    (i : Fin k) (d : (f i).Domain) : (iDisjUnion hk f).Domain :=
  Sigma.mk i d

theorem mem_eval_iDisjUnion {k : ℕ} (hk : 0 < k) (f : Fin k → Interpretation.{u} NC NR)
    (C : Concept NC NR) (i : Fin k) (d : (f i).Domain) :
    iDisjUnionMk hk f i d ∈ C.eval (iDisjUnion hk f) ↔ d ∈ C.eval (f i) := by
  induction C generalizing d with
  | top => simp
  | atom A => simp only [Concept.eval_atom, iDisjUnion, iDisjUnionMk]; exact Iff.rfl
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    simp only [Concept.mem_eval_atLeast]
    let emb : {e : (f i).Domain // (f i).interpR r d e ∧ e ∈ C.eval (f i)} →
        {y : (iDisjUnion hk f).Domain //
          (iDisjUnion hk f).interpR r (iDisjUnionMk hk f i d) y ∧ y ∈ C.eval (iDisjUnion hk f)} :=
      fun ⟨e, hr, hC⟩ => ⟨iDisjUnionMk hk f i e, ⟨rfl, hr⟩, (ih e).mpr hC⟩
    have hbij : Function.Bijective emb := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h => ?_, fun ⟨⟨j, e⟩, ⟨hEq, hr⟩, hC⟩ => ?_⟩
      · have hsig : (Sigma.mk i e₁ : Sigma fun idx : Fin k => (f idx).Domain) = Sigma.mk i e₂ :=
          congrArg Subtype.val h
        have heq : e₁ = e₂ := eq_of_heq (Sigma.mk.inj hsig).2
        exact Subtype.ext heq
      · change i = j at hEq
        subst hEq
        exact ⟨⟨e, hr, (ih e).mp hC⟩, rfl⟩
    rw [(ENat.card_congr (Equiv.ofBijective emb hbij)).symm]

theorem modelsALCQ_iDisjUnion {k : ℕ} (hk : 0 < k) {f : Fin k → Interpretation.{u} NC NR}
    {O : ALCQOntology NC NR} (hf : ∀ i, (f i).ModelsALCQ O) :
    (iDisjUnion hk f).ModelsALCQ O := by
  refine ⟨fun ci hci ⟨i, d⟩ hx => ?_⟩
  exact (mem_eval_iDisjUnion hk f ci.rhs i d).mpr
    ((hf i).cis ci hci ((mem_eval_iDisjUnion hk f ci.lhs i d).mp hx))

end Interpretation

/-! ### Entailment and Satisfiability -/

/-- Concept subsumption `O ⊨ C ⊑ D` under an ALCH ontology `O`. -/
def EntailsALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (C D : Concept NC NR) : Prop :=
  ∀ I : Interpretation.{u} NC NR, I.ModelsALCH O → C.eval I ⊆ D.eval I

theorem entailsALCH_iff {NC : Type uC} {NR : Type uR} {O : ALCHOntology NC NR}
    {C D : Concept NC NR} :
    EntailsALCH.{u} O C D ↔
      ∀ (I : Interpretation.{u} NC NR), I.ModelsALCH O → ∀ d, d ∈ C.eval I → d ∈ D.eval I := by
  simp [EntailsALCH, Set.subset_def]

/-- Role subsumption `O ⊨ r ⊑ s` under an ALCH ontology `O`. -/
def EntailsRI {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR) (r s : NR) : Prop :=
  ∀ I : Interpretation.{u} NC NR, I.ModelsALCH O → ∀ d e, I.interpR r d e → I.interpR s d e

theorem entailsRI_iff {NC : Type uC} {NR : Type uR} {O : ALCHOntology NC NR} {r s : NR} :
    EntailsRI.{u} O r s ↔
      ∀ (I : Interpretation.{u} NC NR), I.ModelsALCH O →
        ∀ d e, I.interpR r d e → I.interpR s d e := by
  simp [EntailsRI]

/-- Concept subsumption `O ⊨ C ⊑ D` under an ALCQ ontology `O`. -/
def EntailsALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (C D : Concept NC NR) : Prop :=
  ∀ I : Interpretation.{u} NC NR, I.ModelsALCQ O → C.eval I ⊆ D.eval I

theorem entailsALCQ_iff {NC : Type uC} {NR : Type uR} {O : ALCQOntology NC NR}
    {C D : Concept NC NR} :
    EntailsALCQ.{u} O C D ↔
      ∀ (I : Interpretation.{u} NC NR), I.ModelsALCQ O → ∀ d, d ∈ C.eval I → d ∈ D.eval I := by
  simp [EntailsALCQ, Set.subset_def]

/-- Concept satisfiability under an ALCH ontology `O`. -/
def SatisfiableALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (C : Concept NC NR) : Prop :=
  ∃ (I : Interpretation.{u} NC NR), I.ModelsALCH O ∧ (C.eval I).Nonempty

theorem satisfiableALCH_iff {NC : Type uC} {NR : Type uR} {O : ALCHOntology NC NR}
    {C : Concept NC NR} :
    SatisfiableALCH.{u} O C ↔
      ∃ (I : Interpretation.{u} NC NR), I.ModelsALCH O ∧ ∃ d, d ∈ C.eval I := by
  simp [SatisfiableALCH, Set.Nonempty]

/-- Concept satisfiability under an ALCQ ontology `O`. -/
def SatisfiableALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (C : Concept NC NR) : Prop :=
  ∃ (I : Interpretation.{u} NC NR), I.ModelsALCQ O ∧ (C.eval I).Nonempty

theorem satisfiableALCQ_iff {NC : Type uC} {NR : Type uR} {O : ALCQOntology NC NR}
    {C : Concept NC NR} :
    SatisfiableALCQ.{u} O C ↔
      ∃ (I : Interpretation.{u} NC NR), I.ModelsALCQ O ∧ ∃ d, d ∈ C.eval I := by
  simp [SatisfiableALCQ, Set.Nonempty]

theorem entailsALCH_trans {NC : Type uC} {NR : Type uR} {O : ALCHOntology NC NR}
    {C D E : Concept NC NR}
    (h1 : EntailsALCH.{u} O C D) (h2 : EntailsALCH.{u} O D E) :
    EntailsALCH.{u} O C E :=
  fun I hI => (h1 I hI).trans (h2 I hI)

theorem entailsALCQ_trans {NC : Type uC} {NR : Type uR} {O : ALCQOntology NC NR}
    {C D E : Concept NC NR}
    (h1 : EntailsALCQ.{u} O C D) (h2 : EntailsALCQ.{u} O D E) :
    EntailsALCQ.{u} O C E :=
  fun I hI => (h1 I hI).trans (h2 I hI)

/-! ### Signature Bisimulations and Joint Consistency -/

/-- A `sig`-bisimulation `Z ⊆ Δ^I × Δ^J` between interpretations `I` and `J`. -/
structure IsBisimulation {NC : Type uC} {NR : Type uR} (sig : Signature NC NR)
    (I J : Interpretation.{u} NC NR) (Z : I.Domain → J.Domain → Prop) : Prop where
  /-- Atom condition: related points agree on all concept names in `sig`. -/
  atom : ∀ {d e}, Z d e → ∀ A ∈ sig.concepts, d ∈ I.interpC A ↔ e ∈ J.interpC A
  /-- Back (forward along `I`): every `r`-successor in `I` is matched in `J`. -/
  forth : ∀ {d e}, Z d e → ∀ r ∈ sig.roles, ∀ d', I.interpR r d d' →
    ∃ e', J.interpR r e e' ∧ Z d' e'
  /-- Forth (backward from `J`): every `r`-successor in `J` is matched in `I`. -/
  back : ∀ {d e}, Z d e → ∀ r ∈ sig.roles, ∀ e', J.interpR r e e' →
    ∃ d', I.interpR r d d' ∧ Z d' e'

/-- Pointed interpretations `I, d` and `J, e` are `sig`-bisimilar (`I, d ~_{ALC, sig} J, e`). -/
def Bisimilar {NC : Type uC} {NR : Type uR} (sig : Signature NC NR)
    (I : Interpretation.{u} NC NR) (d : I.Domain)
    (J : Interpretation.{u} NC NR) (e : J.Domain) : Prop :=
  ∃ Z : I.Domain → J.Domain → Prop, IsBisimulation sig I J Z ∧ Z d e

theorem bisimilar_iff {NC : Type uC} {NR : Type uR} {sig : Signature NC NR}
    {I J : Interpretation.{u} NC NR} {d : I.Domain} {e : J.Domain} :
    Bisimilar sig I d J e ↔ ∃ Z : I.Domain → J.Domain → Prop, IsBisimulation sig I J Z ∧ Z d e := by
  simp [Bisimilar]

namespace Bisimilar

variable {NC : Type uC} {NR : Type uR} {sig : Signature NC NR}

theorem refl (I : Interpretation.{u} NC NR) (d : I.Domain) : Bisimilar sig I d I d :=
  ⟨Eq, ⟨fun h _ _ => h ▸ Iff.rfl, fun h _ _ d' hd' => ⟨d', h ▸ hd', rfl⟩,
    fun h _ _ e' he' => ⟨e', h ▸ he', rfl⟩⟩, rfl⟩

theorem symm {I J : Interpretation.{u} NC NR} {d : I.Domain} {e : J.Domain}
    (h : Bisimilar sig I d J e) : Bisimilar sig J e I d := by
  rcases h with ⟨Z, hZ, hde⟩
  exact ⟨fun x y => Z y x, ⟨fun hxy A hA => (hZ.atom hxy A hA).symm,
    fun hxy r hr e' he' => hZ.back hxy r hr e' he',
    fun hxy r hr d' hd' => hZ.forth hxy r hr d' hd'⟩, hde⟩

theorem trans {I J K : Interpretation.{u} NC NR} {d : I.Domain} {e : J.Domain} {f : K.Domain}
    (h1 : Bisimilar sig I d J e) (h2 : Bisimilar sig J e K f) : Bisimilar sig I d K f := by
  rcases h1 with ⟨Z1, hZ1, hde⟩
  rcases h2 with ⟨Z2, hZ2, hef⟩
  refine ⟨fun x z => ∃ y, Z1 x y ∧ Z2 y z, ⟨?_, ?_, ?_⟩, ⟨e, hde, hef⟩⟩
  · rintro x z ⟨y, hxy, hyz⟩ A hA
    exact (hZ1.atom hxy A hA).trans (hZ2.atom hyz A hA)
  · rintro x z ⟨y, hxy, hyz⟩ r hr x' hx'
    obtain ⟨y', hy', hxy'⟩ := hZ1.forth hxy r hr x' hx'
    obtain ⟨z', hz', hyz'⟩ := hZ2.forth hyz r hr y' hy'
    exact ⟨z', hz', y', hxy', hyz'⟩
  · rintro x z ⟨y, hxy, hyz⟩ r hr z' hz'
    obtain ⟨y', hy', hyz'⟩ := hZ2.back hyz r hr z' hz'
    obtain ⟨x', hx', hxy'⟩ := hZ1.back hxy r hr y' hy'
    exact ⟨x', hx', y', hxy', hyz'⟩

/-- Bisimulation invariance: `sig`-bisimilar points satisfy the same `ALC(sig)` concepts. -/
theorem eval_iff {I J : Interpretation.{u} NC NR} {d : I.Domain} {e : J.Domain}
    (h : Bisimilar sig I d J e) {C : Concept NC NR} (hALC : C.IsALC) (hSig : C.InSignature sig) :
    d ∈ C.eval I ↔ e ∈ C.eval J := by
  induction C generalizing d e with
  | top => simp
  | atom A =>
    rcases h with ⟨Z, hZ, hde⟩
    exact hZ.atom hde A (by simpa using hSig)
  | neg C ih =>
    simp [ih h (by simpa using hALC) (by simpa using hSig)]
  | and C D ihC ihD =>
    rw [Concept.isALC_and_iff] at hALC
    rw [Concept.inSignature_and_iff] at hSig
    simp [ihC h hALC.1 hSig.1, ihD h hALC.2 hSig.2]
  | atLeast n r C ih =>
    rw [Concept.isALC_atLeast_iff] at hALC
    rw [Concept.inSignature_atLeast_iff] at hSig
    obtain ⟨rfl, hCALC⟩ := hALC
    obtain ⟨hr, hCSig⟩ := hSig
    change d ∈ (Concept.existsRole r C).eval I ↔ e ∈ (Concept.existsRole r C).eval J
    rw [Concept.mem_eval_existsRole, Concept.mem_eval_existsRole]
    rcases h with ⟨Z, hZ, hde⟩
    constructor
    · rintro ⟨d', hd', hC⟩
      obtain ⟨e', he', hZ'⟩ := hZ.forth hde r hr d' hd'
      exact ⟨e', he', (ih ⟨Z, hZ, hZ'⟩ hCALC hCSig).mp hC⟩
    · rintro ⟨e', he', hC⟩
      obtain ⟨d', hd', hZ'⟩ := hZ.back hde r hr e' he'
      exact ⟨d', hd', (ih ⟨Z, hZ, hZ'⟩ hCALC hCSig).mpr hC⟩

theorem disjUnion_transfer {I J : Interpretation.{u} NC NR} {d : I.Domain} {e : J.Domain}
    (h : Bisimilar sig I d J e) :
    Bisimilar sig (I.disjUnion J) (Interpretation.disjUnionInl I J d)
      (I.disjUnion J) (Interpretation.disjUnionInr I J e) := by
  rcases h with ⟨Z, hZ, hde⟩
  let Z' : (I.disjUnion J).Domain → (I.disjUnion J).Domain → Prop :=
    fun x y => match x, y with
      | .inl d', .inr e' => Z d' e'
      | _, _ => False
  refine ⟨Z', ⟨?_, ?_, ?_⟩, hde⟩
  · intro x y hxy A hA
    cases x <;> cases y <;> try exact False.elim hxy
    simp only [Interpretation.disjUnion]
    exact hZ.atom hxy A hA
  · intro x y hxy r hr x' hx'
    cases x <;> cases y <;> try exact False.elim hxy
    cases x' with
    | inl d' =>
      obtain ⟨e', he', hZ'⟩ := hZ.forth hxy r hr d' hx'
      exact ⟨Interpretation.disjUnionInr I J e', he', hZ'⟩
    | inr _ => exact False.elim hx'
  · intro x y hxy r hr y' hy'
    cases x <;> cases y <;> try exact False.elim hxy
    cases y' with
    | inr e' =>
      obtain ⟨d', hd', hZ'⟩ := hZ.back hxy r hr e' hy'
      exact ⟨Interpretation.disjUnionInl I J d', hd', hZ'⟩
    | inl _ => exact False.elim hy'

end Bisimilar

/-- Two concepts `C₁, C₂` are jointly `~_{ALC, sig}`-consistent under an ALCH ontology `O`. -/
def JointlyBisimConsistentALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (C₁ C₂ : Concept NC NR) (sig : Signature NC NR) : Prop :=
  ∃ (I₁ I₂ : Interpretation.{u} NC NR) (d₁ : I₁.Domain) (d₂ : I₂.Domain),
    I₁.ModelsALCH O ∧ I₂.ModelsALCH O ∧
      d₁ ∈ C₁.eval I₁ ∧ d₂ ∈ C₂.eval I₂ ∧ Bisimilar sig I₁ d₁ I₂ d₂

theorem jointlyBisimConsistentALCH_iff {NC : Type uC} {NR : Type uR}
    {O : ALCHOntology NC NR} {C₁ C₂ : Concept NC NR} {sig : Signature NC NR} :
    JointlyBisimConsistentALCH.{u} O C₁ C₂ sig ↔
      ∃ (I₁ I₂ : Interpretation.{u} NC NR) (d₁ : I₁.Domain) (d₂ : I₂.Domain),
        I₁.ModelsALCH O ∧ I₂.ModelsALCH O ∧
          d₁ ∈ C₁.eval I₁ ∧ d₂ ∈ C₂.eval I₂ ∧ Bisimilar sig I₁ d₁ I₂ d₂ := by
  simp [JointlyBisimConsistentALCH]

/-- Two concepts `C₁, C₂` are jointly `~_{ALC, sig}`-consistent under an ALCQ ontology `O`. -/
def JointlyBisimConsistentALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (C₁ C₂ : Concept NC NR) (sig : Signature NC NR) : Prop :=
  ∃ (I₁ I₂ : Interpretation.{u} NC NR) (d₁ : I₁.Domain) (d₂ : I₂.Domain),
    I₁.ModelsALCQ O ∧ I₂.ModelsALCQ O ∧
      d₁ ∈ C₁.eval I₁ ∧ d₂ ∈ C₂.eval I₂ ∧ Bisimilar sig I₁ d₁ I₂ d₂

theorem jointlyBisimConsistentALCQ_iff {NC : Type uC} {NR : Type uR}
    {O : ALCQOntology NC NR} {C₁ C₂ : Concept NC NR} {sig : Signature NC NR} :
    JointlyBisimConsistentALCQ.{u} O C₁ C₂ sig ↔
      ∃ (I₁ I₂ : Interpretation.{u} NC NR) (d₁ : I₁.Domain) (d₂ : I₂.Domain),
        I₁.ModelsALCQ O ∧ I₂.ModelsALCQ O ∧
          d₁ ∈ C₁.eval I₁ ∧ d₂ ∈ C₂.eval I₂ ∧ Bisimilar sig I₁ d₁ I₂ d₂ := by
  simp [JointlyBisimConsistentALCQ]

/-- Single-model characterization via disjoint unions for ALCH. -/
theorem jointlyBisimConsistentALCH_iff_single {NC : Type uC} {NR : Type uR}
    {O : ALCHOntology NC NR} {C₁ C₂ : Concept NC NR} {sig : Signature NC NR} :
    JointlyBisimConsistentALCH.{u} O C₁ C₂ sig ↔
      ∃ (I : Interpretation.{u} NC NR) (d₁ d₂ : I.Domain),
        I.ModelsALCH O ∧ d₁ ∈ C₁.eval I ∧ d₂ ∈ C₂.eval I ∧ Bisimilar sig I d₁ I d₂ := by
  constructor
  · rintro ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC₁, hC₂, hB⟩
    refine ⟨I₁.disjUnion I₂, Interpretation.disjUnionInl I₁ I₂ d₁,
      Interpretation.disjUnionInr I₁ I₂ d₂,
      Interpretation.modelsALCH_disjUnion hI₁ hI₂,
      (Interpretation.mem_eval_disjUnion_inl I₁ I₂ C₁ d₁).mpr hC₁,
      (Interpretation.mem_eval_disjUnion_inr I₁ I₂ C₂ d₂).mpr hC₂,
      hB.disjUnion_transfer⟩
  · rintro ⟨I, d₁, d₂, hI, hC₁, hC₂, hB⟩
    exact ⟨I, I, d₁, d₂, hI, hI, hC₁, hC₂, hB⟩

/-- Single-model characterization via disjoint unions for ALCQ. -/
theorem jointlyBisimConsistentALCQ_iff_single {NC : Type uC} {NR : Type uR}
    {O : ALCQOntology NC NR} {C₁ C₂ : Concept NC NR} {sig : Signature NC NR} :
    JointlyBisimConsistentALCQ.{u} O C₁ C₂ sig ↔
      ∃ (I : Interpretation.{u} NC NR) (d₁ d₂ : I.Domain),
        I.ModelsALCQ O ∧ d₁ ∈ C₁.eval I ∧ d₂ ∈ C₂.eval I ∧ Bisimilar sig I d₁ I d₂ := by
  constructor
  · rintro ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC₁, hC₂, hB⟩
    refine ⟨I₁.disjUnion I₂, Interpretation.disjUnionInl I₁ I₂ d₁,
      Interpretation.disjUnionInr I₁ I₂ d₂,
      Interpretation.modelsALCQ_disjUnion hI₁ hI₂,
      (Interpretation.mem_eval_disjUnion_inl I₁ I₂ C₁ d₁).mpr hC₁,
      (Interpretation.mem_eval_disjUnion_inr I₁ I₂ C₂ d₂).mpr hC₂,
      hB.disjUnion_transfer⟩
  · rintro ⟨I, d₁, d₂, hI, hC₁, hC₂, hB⟩
    exact ⟨I, I, d₁, d₂, hI, hI, hC₁, hC₂, hB⟩

/-! ### Interpolants, Uniform Interpolants, and Polyadic Separators -/

/-- `E` is an `ALC(sig)` interpolant for `O ⊨ C ⊑ D` under an ALCH ontology `O`. -/
structure IsALCInterpolantALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (C D : Concept NC NR) (sig : Signature NC NR) (E : Concept NC NR) : Prop where
  /-- `E` is an `ALC(sig)` concept. -/
  isALCSig : E.IsALCSig sig
  /-- `O ⊨ C ⊑ E`. -/
  entails_left : EntailsALCH.{u} O C E
  /-- `O ⊨ E ⊑ D`. -/
  entails_right : EntailsALCH.{u} O E D

/-- `E` is an `ALC(sig)` interpolant for `O ⊨ C ⊑ D` under an ALCQ ontology `O`. -/
structure IsALCInterpolantALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (C D : Concept NC NR) (sig : Signature NC NR) (E : Concept NC NR) : Prop where
  /-- `E` is an `ALC(sig)` concept. -/
  isALCSig : E.IsALCSig sig
  /-- `O ⊨ C ⊑ E`. -/
  entails_left : EntailsALCQ.{u} O C E
  /-- `O ⊨ E ⊑ D`. -/
  entails_right : EntailsALCQ.{u} O E D

/-- Forward soundness direction of Lemma 1 (`lem:criterion`) for ALCH. -/
theorem not_jointlyBisimConsistentALCH_of_interpolant {NC : Type uC} {NR : Type uR}
    {O : ALCHOntology NC NR} {C D E : Concept NC NR} {sig : Signature NC NR}
    (hE : IsALCInterpolantALCH.{u} O C D sig E) :
    ¬ JointlyBisimConsistentALCH.{u} O C (.neg D) sig := by
  rintro ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC, hnD, hB⟩
  have hE₁ : d₁ ∈ E.eval I₁ := hE.entails_left I₁ hI₁ hC
  have hE₂ : d₂ ∈ E.eval I₂ := (hB.eval_iff hE.isALCSig.isALC hE.isALCSig.inSignature).mp hE₁
  exact hnD (hE.entails_right I₂ hI₂ hE₂)

/-- Forward soundness direction of Lemma 1 (`lem:criterion`) for ALCQ. -/
theorem not_jointlyBisimConsistentALCQ_of_interpolant {NC : Type uC} {NR : Type uR}
    {O : ALCQOntology NC NR} {C D E : Concept NC NR} {sig : Signature NC NR}
    (hE : IsALCInterpolantALCQ.{u} O C D sig E) :
    ¬ JointlyBisimConsistentALCQ.{u} O C (.neg D) sig := by
  rintro ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC, hnD, hB⟩
  have hE₁ : d₁ ∈ E.eval I₁ := hE.entails_left I₁ hI₁ hC
  have hE₂ : d₂ ∈ E.eval I₂ := (hB.eval_iff hE.isALCSig.isALC hE.isALCSig.inSignature).mp hE₁
  exact hnD (hE.entails_right I₂ hI₂ hE₂)

/-- `U` is a `(sig, n)`-uniform ALC interpolant of `C₀` under an ALCH ontology `O`. -/
structure IsUniformInterpolantALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (C₀ : Concept NC NR) (sig : Signature NC NR) (n : ℕ) (U : Concept NC NR) : Prop where
  /-- `U` is an `ALC(sig)` concept. -/
  isALCSig : U.IsALCSig sig
  /-- `O ⊨ C₀ ⊑ U`. -/
  entails_left : EntailsALCH.{u} O C₀ U
  /-- `U` is the strongest `ALC(sig)` consequence of `C₀` up to role depth `n`. -/
  strongest : ∀ E : Concept NC NR, E.IsALCSig sig → E.roleDepth ≤ n →
    EntailsALCH.{u} O C₀ E → EntailsALCH.{u} O U E

/-- `U` is a `(sig, n)`-uniform ALC interpolant of `C₀` under an ALCQ ontology `O`. -/
structure IsUniformInterpolantALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (C₀ : Concept NC NR) (sig : Signature NC NR) (n : ℕ) (U : Concept NC NR) : Prop where
  /-- `U` is an `ALC(sig)` concept. -/
  isALCSig : U.IsALCSig sig
  /-- `O ⊨ C₀ ⊑ U`. -/
  entails_left : EntailsALCQ.{u} O C₀ U
  /-- `U` is the strongest `ALC(sig)` consequence of `C₀` up to role depth `n`. -/
  strongest : ∀ E : Concept NC NR, E.IsALCSig sig → E.roleDepth ≤ n →
    EntailsALCQ.{u} O C₀ E → EntailsALCQ.{u} O U E

/-- A polyadic `ALC(sig)` separator for a finite set `S` of concepts under an ALCH ontology `O`. -/
structure IsALCSeparatorALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (sig : Signature NC NR) (S : Finset (Concept NC NR))
    (sep : Concept NC NR → Concept NC NR) : Prop where
  /-- Every separator concept belongs to `ALC(sig)`. -/
  isALCSig : ∀ C ∈ S, (sep C).IsALCSig sig
  /-- `O ⊨ C ⊑ sep(C)` for every `C ∈ S`. -/
  entails : ∀ C ∈ S, EntailsALCH.{u} O C (sep C)
  /-- `O ⊨ ⊓_{C ∈ S} sep(C) ⊑ ⊥`. -/
  inconsistent : ∀ (I : Interpretation.{u} NC NR), I.ModelsALCH O →
    ∀ d : I.Domain, ¬ ∀ C ∈ S, d ∈ (sep C).eval I

/-- A finite set `S` of concepts is `ALC(sig)`-separable under an ALCH ontology `O`. -/
def IsALCSeparableALCH {NC : Type uC} {NR : Type uR} (O : ALCHOntology NC NR)
    (sig : Signature NC NR) (S : Finset (Concept NC NR)) : Prop :=
  ∃ sep, IsALCSeparatorALCH.{u} O sig S sep

theorem isALCSeparableALCH_iff {NC : Type uC} {NR : Type uR} {O : ALCHOntology NC NR}
    {sig : Signature NC NR} {S : Finset (Concept NC NR)} :
    IsALCSeparableALCH.{u} O sig S ↔ ∃ sep, IsALCSeparatorALCH.{u} O sig S sep := by
  simp [IsALCSeparableALCH]

/-- A polyadic `ALC(sig)` separator for a finite set `S` of concepts under an ALCQ ontology `O`. -/
structure IsALCSeparatorALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (sig : Signature NC NR) (S : Finset (Concept NC NR))
    (sep : Concept NC NR → Concept NC NR) : Prop where
  /-- Every separator concept belongs to `ALC(sig)`. -/
  isALCSig : ∀ C ∈ S, (sep C).IsALCSig sig
  /-- `O ⊨ C ⊑ sep(C)` for every `C ∈ S`. -/
  entails : ∀ C ∈ S, EntailsALCQ.{u} O C (sep C)
  /-- `O ⊨ ⊓_{C ∈ S} sep(C) ⊑ ⊥`. -/
  inconsistent : ∀ (I : Interpretation.{u} NC NR), I.ModelsALCQ O →
    ∀ d : I.Domain, ¬ ∀ C ∈ S, d ∈ (sep C).eval I

/-- A finite set `S` of concepts is `ALC(sig)`-separable under an ALCQ ontology `O`. -/
def IsALCSeparableALCQ {NC : Type uC} {NR : Type uR} (O : ALCQOntology NC NR)
    (sig : Signature NC NR) (S : Finset (Concept NC NR)) : Prop :=
  ∃ sep, IsALCSeparatorALCQ.{u} O sig S sep

theorem isALCSeparableALCQ_iff {NC : Type uC} {NR : Type uR} {O : ALCQOntology NC NR}
    {sig : Signature NC NR} {S : Finset (Concept NC NR)} :
    IsALCSeparableALCQ.{u} O sig S ↔ ∃ sep, IsALCSeparatorALCQ.{u} O sig S sep := by
  simp [IsALCSeparableALCQ]

/-- A binary separator for `{C, ¬D}` yields an `ALC(sig)` interpolant for `O ⊨ C ⊑ D` (ALCH). -/
theorem isALCInterpolantALCH_of_separator {NC : Type uC} {NR : Type uR}
    [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C D : Concept NC NR} {sig : Signature NC NR} {sep : Concept NC NR → Concept NC NR}
    (hsep : IsALCSeparatorALCH.{u} O sig {C, .neg D} sep) :
    IsALCInterpolantALCH.{u} O C D sig (sep C) := by
  refine ⟨hsep.isALCSig C (by simp), hsep.entails C (by simp), fun I hI d hd => ?_⟩
  by_contra hnD
  have hneg : d ∈ (sep (.neg D)).eval I := hsep.entails (.neg D) (by simp) I hI hnD
  refine hsep.inconsistent I hI d fun E hE => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl
  · exact hd
  · exact hneg

/-- A binary separator for `{C, ¬D}` yields an `ALC(sig)` interpolant for `O ⊨ C ⊑ D` (ALCQ). -/
theorem isALCInterpolantALCQ_of_separator {NC : Type uC} {NR : Type uR}
    [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C D : Concept NC NR} {sig : Signature NC NR} {sep : Concept NC NR → Concept NC NR}
    (hsep : IsALCSeparatorALCQ.{u} O sig {C, .neg D} sep) :
    IsALCInterpolantALCQ.{u} O C D sig (sep C) := by
  refine ⟨hsep.isALCSig C (by simp), hsep.entails C (by simp), fun I hI d hd => ?_⟩
  by_contra hnD
  have hneg : d ∈ (sep (.neg D)).eval I := hsep.entails (.neg D) (by simp) I hI hnD
  refine hsep.inconsistent I hI d fun E hE => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl
  · exact hd
  · exact hneg

end Papers.arxiv_2507_15689
