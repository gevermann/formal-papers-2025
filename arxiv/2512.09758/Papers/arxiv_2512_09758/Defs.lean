module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis, "Towards
   Language Model Guided TLA+ Proof Automation", arXiv:2512.09758,
   https://arxiv.org/abs/2512.09758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.Operators
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic

/-! # Hierarchical Proof Structure for TLA+ Proof Obligations

Core definitions formalizing Section 2 (`sec:prelim_problem_statement`, `main.tex:429-479`) of
Yuhao Zhou and Stavros Tripakis, *Towards Language Model Guided TLA+ Proof Automation*
(`arXiv:2512.09758`).

Built directly on upstream `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.NaturalDeduction.Ctx`,
and `Cslib.Logic.finiteAnd`.

## Main definitions

- `AssumeProveClaim`: an `ASSUME F PROVE G` claim interpreted as `F → G` (`main.tex:440`).
- `ProofObligation`: a pair `(context, goal)` of a `Ctx Atom` and goal proposition
  (`main.tex:438`).
- `ProofDirective`: auto-proof directives `OBVIOUS` and `BY ... DEF ...` (`main.tex:444, 617`).
- `ProofTree`: recursive hierarchical proof tree with unproved nodes, auto proofs, and
  sub-claim decompositions (`main.tex:442-470`).
- `IsProved` and `IsCompleteProof`: recursive characterization of proved claims and complete
  proofs (`main.tex:456-472`), paired with computable decision procedures `checkProved` and
  `checkCompleteProof`.
- `evalProp`, `ModelsCtx`, `ValidInCtx`: Boolean valuation semantics for `Proposition Atom`.
-/

public section

namespace Papers.arxiv_2512_09758

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u v

/-- An `ASSUME F PROVE G` construct in TLA+, interpreted as the logical implication `F → G`
(Section 2, `main.tex:440`). -/
@[ext]
structure AssumeProveClaim (Atom : Type u) where
  /-- The assumed antecedent formula `F`. -/
  premise : Proposition Atom
  /-- The consequent goal formula `G`. -/
  conclusion : Proposition Atom
deriving DecidableEq

/-- The propositional implication `F → G` denoted by `ASSUME F PROVE G` (`main.tex:440`). -/
@[expose]
def AssumeProveClaim.toProposition {Atom : Type u} (c : AssumeProveClaim Atom) :
    Proposition Atom :=
  c.premise → c.conclusion

/-- Constructor equation for `AssumeProveClaim.toProposition`. -/
@[simp]
theorem AssumeProveClaim.toProposition_mk {Atom : Type u} (F G : Proposition Atom) :
    (AssumeProveClaim.mk F G).toProposition = (F → G) := rfl

/-- A proof obligation `(C, G)` pairing a context of assumptions/definitions with a goal claim
(Section 2, `main.tex:438`). -/
@[ext]
structure ProofObligation (Atom : Type u) where
  /-- The context `C` of assumptions and definitions available to the prover. -/
  context : Ctx Atom
  /-- The goal claim `G` to be proved. -/
  goal : Proposition Atom
deriving DecidableEq

/-- Symbolic auto-proof directives supported by TLAPS without introducing sub-claims
(Section 2, `main.tex:444`, and Section 3.4, `main.tex:617`). -/
inductive ProofDirective (Atom : Type u) (DefId : Type v) : Type (max u v) where
  /-- The `OBVIOUS` directive asking backend provers to discharge the claim directly. -/
  | obvious
  /-- The `BY l_1, ... DEF d_1, ...` directive naming facts and definitions to unfold. -/
  | byDef (facts : List (Proposition Atom)) (defs : List DefId)
deriving DecidableEq

/-- A hierarchical TLA+ proof tree whose nodes carry claims with either no attached proof, an
auto proof, or a proof by sub-claims (Section 2, `main.tex:442-470`). -/
inductive ProofTree (Atom : Type u) (DefId : Type v) : Type (max u v) where
  /-- A claim with no attached proof (`main.tex:450`). -/
  | unproved (claim : Proposition Atom)
  /-- A claim proved directly by an auto-proof directive (`main.tex:444`). -/
  | auto (claim : Proposition Atom) (directive : ProofDirective Atom DefId)
  /-- A claim justified by a list of sub-claim proof trees (`main.tex:447-448`). -/
  | bySubclaims (claim : Proposition Atom) (children : List (ProofTree Atom DefId))

/-- Output record of Algorithm 1 (`DirectLLM-ProveObligation`), carrying the verification flag,
the final candidate proof tree, and the number of LLM queries issued (`main.tex:500-513`). -/
@[ext]
structure DirectLLMOutcome (Atom : Type u) (DefId : Type v) where
  /-- Whether the final generated proof passed TLAPS verification. -/
  proved : Bool
  /-- The last candidate proof tree produced by the LLM. -/
  proof : ProofTree Atom DefId
  /-- Total number of calls made to `LLMGenProof`. -/
  queries : ℕ

/-- Result of the decomposition search loop (`main.tex:563-566`): an optional verified list of
sub-claims together with the number of LLM decomposition queries issued. -/
@[ext]
structure DecompAttemptOutcome (Atom : Type u) where
  /-- Verified sub-claims if a valid decomposition was found within the retry budget. -/
  subclaims : Option (List (Proposition Atom))
  /-- Total number of calls made to `DecomposeIntoSubclaims`. -/
  queries : ℕ

/-- Output record of Algorithm 2 (`ProveObligation`), carrying an optional complete proof tree and
total LLM decomposition queries spent across all recursive calls (`main.tex:554-578`). -/
@[ext]
structure LMGPAOutcome (Atom : Type u) (DefId : Type v) where
  /-- Constructed hierarchical proof tree on success, or `none` on failure. -/
  proof : Option (ProofTree Atom DefId)
  /-- Cumulative LLM queries issued during recursive decomposition. -/
  queries : ℕ

section ProofTreeOps

variable {Atom : Type u} {DefId : Type v}

/-- The root claim asserted by a proof tree (`main.tex:467-468`). -/
@[expose]
def ProofTree.rootClaim : ProofTree Atom DefId → Proposition Atom
  | .unproved claim => claim
  | .auto claim _ => claim
  | .bySubclaims claim _ => claim

@[simp]
theorem ProofTree.rootClaim_unproved (c : Proposition Atom) :
    (ProofTree.unproved (DefId := DefId) c).rootClaim = c := rfl

@[simp]
theorem ProofTree.rootClaim_auto (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    (ProofTree.auto c d).rootClaim = c := rfl

@[simp]
theorem ProofTree.rootClaim_bySubclaims (c : Proposition Atom)
    (children : List (ProofTree Atom DefId)) :
    (ProofTree.bySubclaims c children).rootClaim = c := rfl

/-- The immediate sub-claims supporting the root node of a proof tree (`main.tex:469`). -/
@[expose]
def ProofTree.subclaims : ProofTree Atom DefId → List (Proposition Atom)
  | .unproved _ => []
  | .auto _ _ => []
  | .bySubclaims _ children => children.map ProofTree.rootClaim

@[simp]
theorem ProofTree.subclaims_unproved (c : Proposition Atom) :
    (ProofTree.unproved (DefId := DefId) c).subclaims = [] := rfl

@[simp]
theorem ProofTree.subclaims_auto (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    (ProofTree.auto c d).subclaims = [] := rfl

@[simp]
theorem ProofTree.subclaims_bySubclaims (c : Proposition Atom)
    (children : List (ProofTree Atom DefId)) :
    (ProofTree.bySubclaims c children).subclaims = children.map ProofTree.rootClaim := rfl

/-- Helper bound: every element of a list of natural numbers is bounded by its sum. -/
private theorem le_list_sum_of_mem : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ih := le_list_sum_of_mem hmem
      omega

/-- Total number of claim nodes in a proof tree. -/
def ProofTree.nodeCount : ProofTree Atom DefId → ℕ
  | .unproved _ => 1
  | .auto _ _ => 1
  | .bySubclaims _ children => 1 + (children.map ProofTree.nodeCount).sum

@[simp]
theorem ProofTree.nodeCount_unproved (c : Proposition Atom) :
    (ProofTree.unproved (DefId := DefId) c).nodeCount = 1 := by
  simp [ProofTree.nodeCount]

@[simp]
theorem ProofTree.nodeCount_auto (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    (ProofTree.auto c d).nodeCount = 1 := by
  simp [ProofTree.nodeCount]

@[simp]
theorem ProofTree.nodeCount_bySubclaims (c : Proposition Atom)
    (children : List (ProofTree Atom DefId)) :
    (ProofTree.bySubclaims c children).nodeCount =
      1 + (children.map ProofTree.nodeCount).sum := by
  simp [ProofTree.nodeCount]

/-- Every proof tree has at least one node (its root). -/
theorem ProofTree.nodeCount_pos (t : ProofTree Atom DefId) : 0 < t.nodeCount := by
  cases t with
  | unproved _ =>
    rw [ProofTree.nodeCount_unproved]
    omega
  | auto _ _ =>
    rw [ProofTree.nodeCount_auto]
    omega
  | bySubclaims _ _ =>
    rw [ProofTree.nodeCount_bySubclaims]
    omega

/-- Height (decomposition depth) of a proof tree: leaves have depth `0`, and a `bySubclaims`
node has depth `1 + max_{c ∈ children} c.depth` (or `1` if `children` is empty). -/
def ProofTree.depth : ProofTree Atom DefId → ℕ
  | .unproved _ => 0
  | .auto _ _ => 0
  | .bySubclaims _ children =>
      1 + children.foldr (fun child acc ↦ max child.depth acc) 0

@[simp]
theorem ProofTree.depth_unproved (c : Proposition Atom) :
    (ProofTree.unproved (DefId := DefId) c).depth = 0 := by
  simp [ProofTree.depth]

@[simp]
theorem ProofTree.depth_auto (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    (ProofTree.auto c d).depth = 0 := by
  simp [ProofTree.depth]

@[simp]
theorem ProofTree.depth_bySubclaims (c : Proposition Atom)
    (children : List (ProofTree Atom DefId)) :
    (ProofTree.bySubclaims c children).depth =
      1 + children.foldr (fun child acc ↦ max child.depth acc) 0 := by
  simp [ProofTree.depth]

/-- Helper bound: folding `max` over a list upper-bounds every element. -/
private theorem le_foldr_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (a : α), a ∈ l → f a ≤ l.foldr (fun x acc ↦ max (f x) acc) 0
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max f xs a hmem) (le_max_right _ _)

/-- Helper bound: if every element of a list is bounded by `k`, so is the `max`-fold. -/
private theorem foldr_max_le {α : Type*} (f : α → ℕ) (k : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ k) → l.foldr (fun x acc ↦ max (f x) acc) 0 ≤ k
  | [], _ => Nat.zero_le k
  | x :: xs, h => by
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self)
      (foldr_max_le f k xs (fun a ha ↦ h a (List.mem_cons_of_mem x ha)))

/-- Every child proof tree has strictly smaller depth than its parent `bySubclaims` node. -/
theorem ProofTree.depth_lt_bySubclaims {c : Proposition Atom}
    {children : List (ProofTree Atom DefId)} {child : ProofTree Atom DefId}
    (hmem : child ∈ children) :
    child.depth < (ProofTree.bySubclaims c children).depth := by
  rw [ProofTree.depth_bySubclaims]
  have hle := le_foldr_max ProofTree.depth children child hmem
  omega

/-- If every child proof tree has depth at most `d`, the parent `bySubclaims` node has depth at
most `d + 1`. -/
theorem ProofTree.depth_bySubclaims_le {c : Proposition Atom}
    {children : List (ProofTree Atom DefId)} {d : ℕ}
    (h : ∀ child ∈ children, child.depth ≤ d) :
    (ProofTree.bySubclaims c children).depth ≤ d + 1 := by
  rw [ProofTree.depth_bySubclaims]
  have hle := foldr_max_le ProofTree.depth d children h
  omega

/-- Decides whether any node in a proof tree lacks an attached proof. -/
def ProofTree.hasUnproved : ProofTree Atom DefId → Bool
  | .unproved _ => true
  | .auto _ _ => false
  | .bySubclaims _ children => children.any ProofTree.hasUnproved

@[simp]
theorem ProofTree.hasUnproved_unproved (c : Proposition Atom) :
    (ProofTree.unproved (DefId := DefId) c).hasUnproved = true := by
  simp [ProofTree.hasUnproved]

@[simp]
theorem ProofTree.hasUnproved_auto (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    (ProofTree.auto c d).hasUnproved = false := by
  simp [ProofTree.hasUnproved]

@[simp]
theorem ProofTree.hasUnproved_bySubclaims (c : Proposition Atom)
    (children : List (ProofTree Atom DefId)) :
    (ProofTree.bySubclaims c children).hasUnproved =
      children.any ProofTree.hasUnproved := by
  simp [ProofTree.hasUnproved]

/-- Recursive definition of a *proved* proof tree under context `Γ` with backend checkers
`verifyAuto` and `verifyDecomp` (Section 2, `main.tex:456-464`). -/
inductive IsProved
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) : ProofTree Atom DefId → Prop where
  /-- Base case: the claim has an attached auto proof accepted by the backend prover. -/
  | auto {claim : Proposition Atom} {d : ProofDirective Atom DefId}
      (hAuto : verifyAuto Γ claim d = true) :
      IsProved verifyAuto verifyDecomp Γ (.auto claim d)
  /-- Recursive case: all sub-claim proof trees are proved and the backend prover confirms that
  the sub-claims collectively establish the parent claim. -/
  | bySubclaims {claim : Proposition Atom} {children : List (ProofTree Atom DefId)}
      (hChildren : ∀ child ∈ children, IsProved verifyAuto verifyDecomp Γ child)
      (hDecomp : verifyDecomp Γ claim (children.map ProofTree.rootClaim) = true) :
      IsProved verifyAuto verifyDecomp Γ (.bySubclaims claim children)

/-- An unproved leaf node is never proved (`main.tex:463`). -/
@[simp]
theorem not_isProved_unproved
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (c : Proposition Atom) :
    ¬ IsProved verifyAuto verifyDecomp Γ (.unproved c) := by
  intro h
  cases h

/-- Characterization of `IsProved` on an `auto` leaf. -/
@[simp]
theorem isProved_auto_iff
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    IsProved verifyAuto verifyDecomp Γ (.auto c d) ↔ verifyAuto Γ c d = true := by
  constructor
  · intro h
    cases h with
    | auto hAuto => exact hAuto
  · exact IsProved.auto

/-- Characterization of `IsProved` on a `bySubclaims` node. -/
theorem isProved_bySubclaims_iff
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (c : Proposition Atom) (children : List (ProofTree Atom DefId)) :
    IsProved verifyAuto verifyDecomp Γ (.bySubclaims c children) ↔
      (∀ child ∈ children, IsProved verifyAuto verifyDecomp Γ child) ∧
        verifyDecomp Γ c (children.map ProofTree.rootClaim) = true := by
  constructor
  · intro h
    cases h with
    | bySubclaims hChildren hDecomp => exact ⟨hChildren, hDecomp⟩
  · intro ⟨hChildren, hDecomp⟩
    exact IsProved.bySubclaims hChildren hDecomp

/-- Computable decision procedure checking whether a proof tree is recursively proved
(Section 2, `main.tex:456-464`). -/
def checkProved
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) : ProofTree Atom DefId → Bool
  | .unproved _ => false
  | .auto claim d => verifyAuto Γ claim d
  | .bySubclaims claim children =>
      verifyDecomp Γ claim (children.map ProofTree.rootClaim) &&
        children.all (checkProved verifyAuto verifyDecomp Γ)

@[simp]
theorem checkProved_unproved
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (c : Proposition Atom) :
    checkProved verifyAuto verifyDecomp Γ (.unproved c) = false := by
  simp [checkProved]

@[simp]
theorem checkProved_auto
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (c : Proposition Atom) (d : ProofDirective Atom DefId) :
    checkProved verifyAuto verifyDecomp Γ (.auto c d) = verifyAuto Γ c d := by
  simp [checkProved]

@[simp]
theorem checkProved_bySubclaims
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (c : Proposition Atom) (children : List (ProofTree Atom DefId)) :
    checkProved verifyAuto verifyDecomp Γ (.bySubclaims c children) =
      (verifyDecomp Γ c (children.map ProofTree.rootClaim) &&
        children.all (checkProved verifyAuto verifyDecomp Γ)) := by
  simp [checkProved]

/-- `checkProved` agrees exactly with the inductive predicate `IsProved`. -/
theorem checkProved_eq_true_iff
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (t : ProofTree Atom DefId) :
    checkProved verifyAuto verifyDecomp Γ t = true ↔
      IsProved verifyAuto verifyDecomp Γ t := by
  match t with
  | .unproved c =>
    simp
  | .auto c d =>
    simp
  | .bySubclaims c children =>
    rw [checkProved_bySubclaims, Bool.and_eq_true, List.all_eq_true, isProved_bySubclaims_iff,
      and_comm]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h child hmem
      exact (checkProved_eq_true_iff verifyAuto verifyDecomp Γ child).mp (h child hmem)
    · intro h child hmem
      exact (checkProved_eq_true_iff verifyAuto verifyDecomp Γ child).mpr (h child hmem)
termination_by t.nodeCount
decreasing_by
  all_goals
    have hle : child.nodeCount ≤ (children.map ProofTree.nodeCount).sum :=
      le_list_sum_of_mem (List.mem_map_of_mem hmem)
    rw [ProofTree.nodeCount_bySubclaims]
    omega

/-- Every proved proof tree contains no unproved nodes. -/
theorem IsProved.hasUnproved_eq_false
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {Γ : Ctx Atom} {t : ProofTree Atom DefId}
    (h : IsProved verifyAuto verifyDecomp Γ t) : t.hasUnproved = false := by
  induction h with
  | auto _ => exact ProofTree.hasUnproved_auto _ _
  | bySubclaims _ _ ih =>
    rw [ProofTree.hasUnproved_bySubclaims, Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨child, hmem, htrue⟩
    rw [ih child hmem] at htrue
    exact Bool.false_ne_true htrue

/-- Monotonicity of `IsProved` with respect to stronger backend provers. -/
theorem IsProved.mono
    {verifyAuto₁ verifyAuto₂ : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp₁ verifyDecomp₂ :
      Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {Γ : Ctx Atom} {t : ProofTree Atom DefId}
    (hAuto : ∀ c d, verifyAuto₁ Γ c d = true → verifyAuto₂ Γ c d = true)
    (hDecomp : ∀ c sub, verifyDecomp₁ Γ c sub = true → verifyDecomp₂ Γ c sub = true)
    (ht : IsProved verifyAuto₁ verifyDecomp₁ Γ t) :
    IsProved verifyAuto₂ verifyDecomp₂ Γ t := by
  induction ht with
  | auto h => exact .auto (hAuto _ _ h)
  | bySubclaims _ hD ih => exact .bySubclaims ih (hDecomp _ _ hD)

/-- A proof tree is a *complete proof* of an obligation `(Γ, goal)` precisely when its root claim
equals `goal` and the tree is recursively proved (Section 2, `main.tex:472`). -/
def IsCompleteProof
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (obl : ProofObligation Atom) (t : ProofTree Atom DefId) : Prop :=
  t.rootClaim = obl.goal ∧ IsProved verifyAuto verifyDecomp obl.context t

/-- Characterization of `IsCompleteProof`. -/
theorem isCompleteProof_iff
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (obl : ProofObligation Atom) (t : ProofTree Atom DefId) :
    IsCompleteProof verifyAuto verifyDecomp obl t ↔
      t.rootClaim = obl.goal ∧ IsProved verifyAuto verifyDecomp obl.context t := Iff.rfl

/-- Constructor for `IsCompleteProof`. -/
theorem IsCompleteProof.mk
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {obl : ProofObligation Atom} {t : ProofTree Atom DefId}
    (hRoot : t.rootClaim = obl.goal)
    (hProved : IsProved verifyAuto verifyDecomp obl.context t) :
    IsCompleteProof verifyAuto verifyDecomp obl t :=
  ⟨hRoot, hProved⟩

/-- A complete proof's root claim matches the obligation goal. -/
theorem IsCompleteProof.rootClaim_eq
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {obl : ProofObligation Atom} {t : ProofTree Atom DefId}
    (h : IsCompleteProof verifyAuto verifyDecomp obl t) : t.rootClaim = obl.goal :=
  h.1

/-- A complete proof is recursively proved under the obligation context. -/
theorem IsCompleteProof.isProved
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {obl : ProofObligation Atom} {t : ProofTree Atom DefId}
    (h : IsCompleteProof verifyAuto verifyDecomp obl t) :
    IsProved verifyAuto verifyDecomp obl.context t :=
  h.2

/-- Computable checker for `IsCompleteProof`. -/
def checkCompleteProof [DecidableEq Atom]
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (obl : ProofObligation Atom) (t : ProofTree Atom DefId) : Bool :=
  decide (t.rootClaim = obl.goal) && checkProved verifyAuto verifyDecomp obl.context t

/-- `checkCompleteProof` agrees with `IsCompleteProof`. -/
theorem checkCompleteProof_eq_true_iff [DecidableEq Atom]
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (obl : ProofObligation Atom) (t : ProofTree Atom DefId) :
    checkCompleteProof verifyAuto verifyDecomp obl t = true ↔
      IsCompleteProof verifyAuto verifyDecomp obl t := by
  rw [checkCompleteProof, Bool.and_eq_true, decide_eq_true_eq,
    checkProved_eq_true_iff, isCompleteProof_iff]

end ProofTreeOps

section Semantics

variable {Atom : Type u}

/-- Standard classical Boolean valuation of a `Cslib.Logic.PL.Proposition`. -/
@[expose]
def evalProp (v : Atom → Bool) : Proposition Atom → Bool
  | .atom x => v x
  | .falsum => false
  | .and a b => evalProp v a && evalProp v b
  | .or a b => evalProp v a || evalProp v b
  | .imp a b => !evalProp v a || evalProp v b

@[simp]
theorem evalProp_atom (v : Atom → Bool) (x : Atom) : evalProp v (.atom x) = v x := rfl

@[simp]
theorem evalProp_falsum (v : Atom → Bool) : evalProp v (⊥ : Proposition Atom) = false := rfl

@[simp]
theorem evalProp_verum (v : Atom → Bool) : evalProp v (⊤ : Proposition Atom) = true := rfl

@[simp]
theorem evalProp_and (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (a ∧ b) = (evalProp v a && evalProp v b) := rfl

@[simp]
theorem evalProp_or (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (a ∨ b) = (evalProp v a || evalProp v b) := rfl

@[simp]
theorem evalProp_imp (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (a → b) = (!evalProp v a || evalProp v b) := rfl

@[simp]
theorem evalProp_neg (v : Atom → Bool) (a : Proposition Atom) :
    evalProp v (¬a) = !evalProp v a := by
  change (!evalProp v a || false) = !evalProp v a
  simp

/-- Boolean evaluation of a finite conjunction `⋀subClaims`. -/
theorem evalProp_finiteAnd_eq_true_iff (v : Atom → Bool) (subClaims : List (Proposition Atom)) :
    evalProp v (⋀subClaims) = true ↔ ∀ c ∈ subClaims, evalProp v c = true := by
  induction subClaims with
  | nil =>
    rw [finiteAnd_nil, evalProp_verum]
    simp
  | cons a as ih =>
    rw [finiteAnd_cons, evalProp_and, Bool.and_eq_true, ih]
    simp

/-- Valuation `v` satisfies every proposition in context `Γ`. -/
def ModelsCtx (v : Atom → Bool) (Γ : Ctx Atom) : Prop :=
  ∀ A ∈ Γ, evalProp v A = true

/-- Characterization of `ModelsCtx`. -/
theorem modelsCtx_iff (v : Atom → Bool) (Γ : Ctx Atom) :
    ModelsCtx v Γ ↔ ∀ A ∈ Γ, evalProp v A = true := Iff.rfl

/-- Extending a satisfied context by a true proposition preserves `ModelsCtx`. -/
theorem ModelsCtx.insert [DecidableEq Atom] {v : Atom → Bool} {Γ : Ctx Atom}
    {A : Proposition Atom} (hv : ModelsCtx v Γ) (hA : evalProp v A = true) :
    ModelsCtx v (insert A Γ) := by
  intro X hX
  rcases Finset.mem_insert.mp hX with rfl | hmem
  · exact hA
  · exact hv X hmem

/-- Semantic entailment in classical propositional logic: every Boolean valuation satisfying `Γ`
also satisfies `φ`. -/
def ValidInCtx (Γ : Ctx Atom) (φ : Proposition Atom) : Prop :=
  ∀ v : Atom → Bool, ModelsCtx v Γ → evalProp v φ = true

/-- Characterization of `ValidInCtx`. -/
theorem validInCtx_iff (Γ : Ctx Atom) (φ : Proposition Atom) :
    ValidInCtx Γ φ ↔ ∀ v : Atom → Bool, ModelsCtx v Γ → evalProp v φ = true := Iff.rfl

/-- Boolean semantic monotonicity in context. -/
theorem validInCtx_weaken {Γ Δ : Ctx Atom} {φ : Proposition Atom}
    (h : ValidInCtx Γ φ) (hSub : Γ ⊆ Δ) : ValidInCtx Δ φ :=
  fun v hv ↦ h v (fun A hA ↦ hv A (hSub hA))

end Semantics

end Papers.arxiv_2512_09758

end
