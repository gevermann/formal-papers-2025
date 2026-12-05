module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.Subst

/-!
# Abstract Infinitary and Cyclic Proof Framework

This module defines a generic cyclic-proof system interface (`CyclicSystem`) capturing both
`CLKID^ω` / `LKID^ω` and `CSL^ω`, together with infinitary pre-proofs and proofs (`InfPreProof`,
`InfProof`), cyclic pre-proofs and proofs (`CyclicPreProof`, `CyclicProof`), the global trace
condition, the substitution-application property (`SatisfiesSubstApp`), and deterministic
resolution of `(Subst)` and bud-companion chains (`SubstBudChain`) from Kenji Saotome and Koji
Nakazawa, *Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`).

## Main definitions

* `CyclicSystem`: abstract interface for sequent-based infinitary and cyclic proof systems with
  term substitution and antecedent inductive-predicate traces.
* `CyclicSystem.SatisfiesSubstApp`: the atomic substitution-application property (Section 3.2).
* `InfPreProof`, `InfProof`: infinitary derivation trees and proofs satisfying the global trace
  condition.
* `CyclicPreProof`, `CyclicProof`: finite derivation trees with bud-companion relations and proofs
  satisfying the global trace condition.
* `CyclicProof.SubstBudChain`: finite deterministic chain of consecutive `(Subst)` and
  bud-companion steps ending at a non-bud, non-`(Subst)` node.

## Main results

* `InfProof.exists_non_subst_above`: in any infinitary proof, no node has an infinite chain of
  consecutive `(Subst)` applications above it.
* `CyclicProof.exists_substBudChain`: in any cyclic proof, consecutive `(Subst)` and
  bud-companion steps terminate at a unique non-bud, non-`(Subst)` node.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w u₁ u₂ u₃ u₄

/-- Abstract interface for a sequent-based infinitary/cyclic proof system with substitutions and
inductive-predicate trace tracking. Instantiated by `CLKID^ω`, `CLKID^ω_-`, `CLKID^ω_- + freshL`,
and `CSL^ω` / `CSL^ω_-`. -/
structure CyclicSystem (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] where
  /-- Type of sequents. -/
  Seq : Type u₁
  /-- Type of inference rule instances (including any rule parameters). -/
  Rule : Type u₂
  /-- Type of rule names / tags (for tracking cut-freeness and rule preservation). -/
  RuleKind : Type u₃
  /-- Type of inductive-predicate atoms in antecedents tracked by traces. -/
  IndAtom : Type u₄
  /-- Rule name of a rule instance. -/
  ruleKind : Rule → RuleKind
  /-- Substitution extractor: `some θ` iff the rule is `(Subst)` with substitution `θ`. -/
  asSubst : Rule → Option (Subst L Var)
  /-- Constructor for a `(Subst)` rule instance. -/
  mkSubst : Subst L Var → Rule
  /-- `asSubst` recovers the substitution from `mkSubst`. -/
  asSubst_mkSubst : ∀ θ, asSubst (mkSubst θ) = some θ
  /-- Free variables occurring in a sequent. -/
  fv : Seq → Finset Var
  /-- Substitution action on sequents. -/
  substSeq : Seq → Subst L Var → Seq
  /-- Identity substitution acts trivially on sequents. -/
  substSeq_id : ∀ e, substSeq e Subst.id = e
  /-- Sequential composition law `(e[θ₁])[θ₂] = e[θ₁θ₂]`. -/
  substSeq_comp : ∀ e θ₁ θ₂, substSeq (substSeq e θ₁) θ₂ = substSeq e (θ₁.comp θ₂)
  /-- Substitution depends only on free variables of the sequent. -/
  substSeq_congr : ∀ e θ₁ θ₂, (∀ x ∈ fv e, θ₁ x = θ₂ x) → substSeq e θ₁ = substSeq e θ₂
  /-- Antecedent inductive-predicate atoms of a sequent. -/
  antAtoms : Seq → Set IndAtom
  /-- Substitution action on inductive-predicate atoms. -/
  substAtom : IndAtom → Subst L Var → IndAtom
  /-- Identity substitution acts trivially on atoms. -/
  substAtom_id : ∀ a, substAtom a Subst.id = a
  /-- Sequential composition law on atoms. -/
  substAtom_comp : ∀ a θ₁ θ₂, substAtom (substAtom a θ₁) θ₂ = substAtom a (θ₁.comp θ₂)
  /-- Substitution on atoms in `antAtoms e` depends only on `fv e`. -/
  substAtom_congr : ∀ {e a} θ₁ θ₂, a ∈ antAtoms e → (∀ x ∈ fv e, θ₁ x = θ₂ x) →
    substAtom a θ₁ = substAtom a θ₂
  /-- Substitution preserves membership in antecedent inductive atoms. -/
  substAtom_mem : ∀ {e a} θ, a ∈ antAtoms e → substAtom a θ ∈ antAtoms (substSeq e θ)
  /-- Validity of a rule instance with conclusion and indexed premises. -/
  ValidRule : Rule → Seq → ∀ {n : ℕ}, (Fin n → Seq) → Prop
  /-- Validity characterization for `(Subst)` rules. -/
  validRule_subst_iff : ∀ {r : Rule} {θ : Subst L Var}, asSubst r = some θ →
    ∀ {e : Seq} {n : ℕ} {prems : Fin n → Seq},
      ValidRule r e prems ↔ ∃ h : n = 1, e = substSeq (prems ⟨0, by omega⟩) θ
  /-- Single-step trace relation `(a, b, prog)` from conclusion to premise `i` of a rule instance;
  `prog = true` indicates a progressing point (case (i): unfolding `a`). -/
  TraceStep : Rule → Seq → ∀ {n : ℕ}, (Fin n → Seq) → Fin n → IndAtom → IndAtom → Bool → Prop
  /-- Trace steps stay within antecedent inductive atoms. -/
  traceStep_mem : ∀ {r e n prems i a b prog},
    TraceStep r e (n := n) prems i a b prog → a ∈ antAtoms e ∧ b ∈ antAtoms (prems i)
  /-- Trace step characterization for `(Subst)` rules: non-progressing, `a = substAtom b θ`. -/
  traceStep_subst_iff : ∀ {r : Rule} {θ : Subst L Var}, asSubst r = some θ →
    ∀ {e : Seq} {n : ℕ} {prems : Fin n → Seq} {i : Fin n} {a b : IndAtom} {prog : Bool},
      ValidRule r e prems →
      (TraceStep r e prems i a b prog ↔
        prog = false ∧ b ∈ antAtoms (prems i) ∧ a = substAtom b θ)

namespace CyclicSystem

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]

/-- Substitution-application property (Definition in Section 3.2, `main.tex:623-637`). -/
def SatisfiesSubstApp (S : CyclicSystem L Var) : Prop :=
  ∀ (r : S.Rule) (concl : S.Seq) (n : ℕ) (prems : Fin n → S.Seq),
    S.asSubst r = none →
    S.ValidRule r concl prems →
    ∀ (θ : Subst L Var), θ.IsAtomic →
      ∃ (r' : S.Rule) (θs : Fin n → Subst L Var),
        S.ruleKind r' = S.ruleKind r ∧
        S.asSubst r' = none ∧
        S.ValidRule r' (S.substSeq concl θ) (fun i => S.substSeq (prems i) (θs i)) ∧
        (∀ i, PSClosure {θ} (S.fv (prems i) ∪ S.fv concl) (θs i)) ∧
        (∀ i, S.fv (S.substSeq (prems i) (θs i)) ⊆
          S.fv (S.substSeq concl θ) ∪ S.fv (prems i) ∪ S.fv concl) ∧
        (∀ i a b prog,
          S.TraceStep r concl prems i a b prog →
          S.TraceStep r' (S.substSeq concl θ)
            (fun j => S.substSeq (prems j) (θs j)) i
            (S.substAtom a θ) (S.substAtom b (θs i)) prog)

theorem satisfiesSubstApp_iff (S : CyclicSystem L Var) :
    S.SatisfiesSubstApp ↔
      ∀ (r : S.Rule) (concl : S.Seq) (n : ℕ) (prems : Fin n → S.Seq),
        S.asSubst r = none →
        S.ValidRule r concl prems →
        ∀ (θ : Subst L Var), θ.IsAtomic →
          ∃ (r' : S.Rule) (θs : Fin n → Subst L Var),
            S.ruleKind r' = S.ruleKind r ∧
            S.asSubst r' = none ∧
            S.ValidRule r' (S.substSeq concl θ) (fun i => S.substSeq (prems i) (θs i)) ∧
            (∀ i, PSClosure {θ} (S.fv (prems i) ∪ S.fv concl) (θs i)) ∧
            (∀ i, S.fv (S.substSeq (prems i) (θs i)) ⊆
              S.fv (S.substSeq concl θ) ∪ S.fv (prems i) ∪ S.fv concl) ∧
            (∀ i a b prog,
              S.TraceStep r concl prems i a b prog →
              S.TraceStep r' (S.substSeq concl θ)
                (fun j => S.substSeq (prems j) (θs j)) i
                (S.substAtom a θ) (S.substAtom b (θs i)) prog) := by
  rfl

theorem substSeq_eq_self_of_id_on (S : CyclicSystem L Var) {e : S.Seq} {θ : Subst L Var}
    (h : ∀ x ∈ S.fv e, θ x = .var x) : S.substSeq e θ = e := by
  rw [S.substSeq_congr e θ Subst.id (fun x hx => by simpa using h x hx), S.substSeq_id]

theorem substAtom_eq_self_of_id_on (S : CyclicSystem L Var) {e : S.Seq} {a : S.IndAtom}
    {θ : Subst L Var} (ha : a ∈ S.antAtoms e) (h : ∀ x ∈ S.fv e, θ x = .var x) :
    S.substAtom a θ = a := by
  rw [S.substAtom_congr θ Subst.id ha (fun x hx => by simpa using h x hx), S.substAtom_id]

end CyclicSystem

/-! ### Infinitary Pre-Proofs and Proofs (`LKID^ω` style) -/

/-- A (possibly infinite) derivation tree indexed by finite child-index paths `p : List ℕ` from the
root `[]`. All leaves are 0-premise rule instances (axioms). -/
structure InfPreProof {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (S : CyclicSystem L Var) where
  /-- Valid tree addresses in the derivation tree. -/
  valid : List ℕ → Prop
  /-- The root address `[]` is always valid. -/
  valid_root : valid []
  /-- Tree addresses are closed under parents. -/
  valid_parent : ∀ p i, valid (p ++ [i]) → valid p
  /-- Sequent labeling each valid address. -/
  seq : ∀ p, valid p → S.Seq
  /-- Inference rule applied at each valid address. -/
  rule : ∀ p, valid p → S.Rule
  /-- Number of premises at each valid address. -/
  arity : ∀ p, valid p → ℕ
  /-- Children of a valid node `p` are precisely `p ++ [i]` for `i < arity p`. -/
  valid_child : ∀ p (hp : valid p) i, valid (p ++ [i]) ↔ i < arity p hp
  /-- Every valid node is a valid instance of its rule. -/
  rule_valid : ∀ p (hp : valid p),
    S.ValidRule (rule p hp) (seq p hp)
      (fun i : Fin (arity p hp) => seq (p ++ [i.val]) ((valid_child p hp i.val).2 i.isLt))

namespace InfPreProof

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- The conclusion sequent at the root of an infinitary pre-proof. -/
def conclusion (P : InfPreProof S) : S.Seq :=
  P.seq [] P.valid_root

theorem conclusion_eq (P : InfPreProof S) : P.conclusion = P.seq [] P.valid_root := by
  rfl

/-- The indexed family of premise sequents of a valid node `p`. -/
def prems (P : InfPreProof S) (p : List ℕ) (hp : P.valid p) : Fin (P.arity p hp) → S.Seq :=
  fun i => P.seq (p ++ [i.val]) ((P.valid_child p hp i.val).2 i.isLt)

@[simp]
theorem prems_apply (P : InfPreProof S) (p : List ℕ) (hp : P.valid p) (i : Fin (P.arity p hp)) :
    P.prems p hp i = P.seq (p ++ [i.val]) ((P.valid_child p hp i.val).2 i.isLt) := by
  rfl

/-- Prefix closure of valid addresses. -/
theorem valid_of_append (P : InfPreProof S) {p q : List ℕ} (h : P.valid (p ++ q)) : P.valid p := by
  induction q using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton q i ih =>
    rw [← List.append_assoc] at h
    exact ih (P.valid_parent (p ++ q) i h)

theorem valid_take (P : InfPreProof S) {p : List ℕ} (hp : P.valid p) (k : ℕ) :
    P.valid (p.take k) := by
  have h : p.take k ++ p.drop k = p := List.take_append_drop k p
  exact P.valid_of_append (h ▸ hp)

/-- The set of free variables appearing in an infinitary pre-proof `FV(Pr)`. -/
def fvSet (P : InfPreProof S) : Set Var :=
  {x | ∃ (p : List ℕ) (hp : P.valid p), x ∈ S.fv (P.seq p hp)}

theorem mem_fvSet_iff (P : InfPreProof S) (x : Var) :
    x ∈ P.fvSet ↔ ∃ (p : List ℕ) (hp : P.valid p), x ∈ S.fv (P.seq p hp) := by
  rfl

/-- The set of substitutions appearing in `(Subst)` rules of `P`, denoted `Θ(Pr)`. -/
def prsubst (P : InfPreProof S) : Set (Subst L Var) :=
  {θ | ∃ (p : List ℕ) (hp : P.valid p), S.asSubst (P.rule p hp) = some θ}

theorem mem_prsubst_iff (P : InfPreProof S) (θ : Subst L Var) :
    θ ∈ P.prsubst ↔ ∃ (p : List ℕ) (hp : P.valid p), S.asSubst (P.rule p hp) = some θ := by
  rfl

/-- Predicate stating that `P` contains no `(Subst)` rule at depth strictly less than `d`. -/
def NoSubstBelow (P : InfPreProof S) (d : ℕ) : Prop :=
  ∀ p (hp : P.valid p), p.length < d → S.asSubst (P.rule p hp) = none

theorem noSubstBelow_iff (P : InfPreProof S) (d : ℕ) :
    P.NoSubstBelow d ↔ ∀ p (hp : P.valid p), p.length < d → S.asSubst (P.rule p hp) = none := by
  rfl

/-- Predicate stating that node `p` is the premise of a `(Subst)` rule in `P`. -/
def IsSubstPremise (P : InfPreProof S) (p : List ℕ) : Prop :=
  ∃ (q : List ℕ) (hq : P.valid q) (i : ℕ), p = q ++ [i] ∧ (S.asSubst (P.rule q hq)).isSome

theorem isSubstPremise_iff (P : InfPreProof S) (p : List ℕ) :
    P.IsSubstPremise p ↔
      ∃ (q : List ℕ) (hq : P.valid q) (i : ℕ), p = q ++ [i] ∧ (S.asSubst (P.rule q hq)).isSome := by
  rfl

/-- An infinite path in an infinitary pre-proof `P` (Definition of Paths, `main.tex:407-411`). -/
structure InfPath (P : InfPreProof S) where
  /-- Address at step `k`. -/
  node : ℕ → List ℕ
  /-- Every node on the path is valid. -/
  valid : ∀ k, P.valid (node k)
  /-- Child index chosen at step `k`. -/
  dir : ℕ → ℕ
  /-- Each child index is within the node's arity. -/
  dir_lt : ∀ k, dir k < P.arity (node k) (valid k)
  /-- Path transition equation `node (k + 1) = node k ++ [dir k]`. -/
  step : ∀ k, node (k + 1) = node k ++ [dir k]

/-- An infinitely progressing trace following a tail of an infinite path `π` starting at index `j`
(Definition of Traces, `main.tex:413-419`). -/
def HasInfProgressingTrace (P : InfPreProof S) (π : InfPath P) : Prop :=
  ∃ (j : ℕ) (C : ℕ → S.IndAtom) (prog : ℕ → Bool),
    (∀ k, S.TraceStep (P.rule (π.node (j + k)) (π.valid (j + k)))
      (P.seq (π.node (j + k)) (π.valid (j + k)))
      (P.prems (π.node (j + k)) (π.valid (j + k)))
      ⟨π.dir (j + k), π.dir_lt (j + k)⟩ (C k) (C (k + 1)) (prog k)) ∧
    ∀ N, ∃ k ≥ N, prog k = true

theorem hasInfProgressingTrace_iff (P : InfPreProof S) (π : InfPath P) :
    P.HasInfProgressingTrace π ↔
      ∃ (j : ℕ) (C : ℕ → S.IndAtom) (prog : ℕ → Bool),
        (∀ k, S.TraceStep (P.rule (π.node (j + k)) (π.valid (j + k)))
          (P.seq (π.node (j + k)) (π.valid (j + k)))
          (P.prems (π.node (j + k)) (π.valid (j + k)))
          ⟨π.dir (j + k), π.dir_lt (j + k)⟩ (C k) (C (k + 1)) (prog k)) ∧
        ∀ N, ∃ k ≥ N, prog k = true := by
  rfl

/-- The global trace condition for an infinitary pre-proof (Definition, `main.tex:422-425`). -/
def GlobalTraceCondition (P : InfPreProof S) : Prop :=
  ∀ π : InfPath P, P.HasInfProgressingTrace π

theorem globalTraceCondition_iff (P : InfPreProof S) :
    P.GlobalTraceCondition ↔ ∀ π : InfPath P, P.HasInfProgressingTrace π := by
  rfl

/-- Shifting an infinite path forward by `m` steps. -/
def InfPath.drop (P : InfPreProof S) (π : InfPath P) (m : ℕ) : InfPath P where
  node k := π.node (m + k)
  valid k := π.valid (m + k)
  dir k := π.dir (m + k)
  dir_lt k := π.dir_lt (m + k)
  step k := by
    have h := π.step (m + k)
    simpa [Nat.add_assoc] using h

@[simp]
theorem InfPath.drop_node (P : InfPreProof S) (π : InfPath P) (m k : ℕ) :
    (π.drop P m).node k = π.node (m + k) := by
  rfl

@[simp]
theorem InfPath.drop_dir (P : InfPreProof S) (π : InfPath P) (m k : ℕ) :
    (π.drop P m).dir k = π.dir (m + k) := by
  rfl

theorem hasInfProgressingTrace_of_drop (P : InfPreProof S) (π : InfPath P) (m : ℕ)
    (h : P.HasInfProgressingTrace (π.drop P m)) : P.HasInfProgressingTrace π := by
  rcases h with ⟨j, C, prog, hstep, hinf⟩
  refine ⟨m + j, C, prog, ?_, hinf⟩
  intro k
  have hk := hstep k
  have htr : ∀ a b, a = b →
      S.TraceStep (P.rule (π.node a) (π.valid a)) (P.seq (π.node a) (π.valid a))
        (P.prems (π.node a) (π.valid a)) ⟨π.dir a, π.dir_lt a⟩ (C k) (C (k + 1)) (prog k) →
      S.TraceStep (P.rule (π.node b) (π.valid b)) (P.seq (π.node b) (π.valid b))
        (P.prems (π.node b) (π.valid b)) ⟨π.dir b, π.dir_lt b⟩ (C k) (C (k + 1)) (prog k) := by
    rintro _ _ rfl h; exact h
  exact htr (m + (j + k)) (m + j + k) (Nat.add_assoc m j k).symm hk

end InfPreProof

/-- An infinitary proof (`LKID^ω` proof): an infinitary pre-proof satisfying the global trace
condition. -/
structure InfProof {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (S : CyclicSystem L Var) where
  /-- Underlying infinitary pre-proof. -/
  pre : InfPreProof S
  /-- Global trace condition. -/
  gtc : pre.GlobalTraceCondition

namespace InfProof

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- If `P` is an infinitary proof, no valid node `p` can have an infinite chain of consecutive
`(Subst)` rules above it (otherwise that infinite chain would have zero progressing points,
contradicting GTC). -/
theorem exists_non_subst_above (P : InfProof S) (p : List ℕ) (hp : P.pre.valid p) :
    ∃ k : ℕ, ∃ htop : P.pre.valid (p ++ List.replicate k 0),
      (∀ j < k, ∃ hj : P.pre.valid (p ++ List.replicate j 0),
        (S.asSubst (P.pre.rule (p ++ List.replicate j 0) hj)).isSome) ∧
      S.asSubst (P.pre.rule (p ++ List.replicate k 0) htop) = none := by
  by_contra hno
  have hall : ∀ k, ∃ hk : P.pre.valid (p ++ List.replicate k 0),
      (S.asSubst (P.pre.rule (p ++ List.replicate k 0) hk)).isSome := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨by simpa using hp, ?_⟩
        cases hrule : S.asSubst (P.pre.rule p hp) with
        | some θ => simp [hrule]
        | none =>
          exfalso
          exact hno ⟨0, by simpa using hp, fun j hj => absurd hj (Nat.not_lt_zero j),
            by simpa using hrule⟩
      | succ k =>
        rcases ih k (Nat.lt_succ_self k) with ⟨hk, hsub⟩
        rcases Option.isSome_iff_exists.mp hsub with ⟨θ, hθ⟩
        have hval := P.pre.rule_valid (p ++ List.replicate k 0) hk
        rcases (S.validRule_subst_iff hθ).mp hval with ⟨har, _⟩
        have hchild : P.pre.valid (p ++ List.replicate (k + 1) 0) := by
          have hrep : p ++ List.replicate (k + 1) 0 = (p ++ List.replicate k 0) ++ [0] := by
            rw [List.replicate_succ', List.append_assoc]
          rw [hrep, P.pre.valid_child _ hk 0]
          omega
        refine ⟨hchild, ?_⟩
        cases hrule : S.asSubst (P.pre.rule (p ++ List.replicate (k + 1) 0) hchild) with
        | some θ' => rfl
        | none =>
          exfalso
          exact hno ⟨k + 1, hchild, fun j hj => ih j hj, hrule⟩
  let π : InfPreProof.InfPath P.pre :=
    { node := fun k => p ++ List.replicate k 0
      valid := fun k => (hall k).1
      dir := fun _ => 0
      dir_lt := fun k => by
        rcases Option.isSome_iff_exists.mp (hall k).2 with ⟨θ, hθ⟩
        rcases (S.validRule_subst_iff hθ).mp (P.pre.rule_valid _ (hall k).1) with ⟨har, _⟩
        omega
      step := fun k => by rw [List.replicate_succ', List.append_assoc] }
  rcases P.gtc π with ⟨j, C, prog, hstep, hinf⟩
  rcases hinf 0 with ⟨k, _, hprog⟩
  have hk_step := hstep k
  rcases Option.isSome_iff_exists.mp (hall (j + k)).2 with ⟨θ, hθ⟩
  have hval := P.pre.rule_valid (π.node (j + k)) (π.valid (j + k))
  have hfalse : prog k = false :=
    ((S.traceStep_subst_iff hθ hval).mp hk_step).1
  rw [hprog] at hfalse
  cases hfalse

end InfProof

/-! ### Cyclic Pre-Proofs and Proofs (`CLKID^ω` / `CSL^ω` style) -/

/-- A cyclic pre-proof `(D, R)` (Definition of Pre-proofs of `CLKID^ω`, `main.tex:452-455`):
a finite derivation tree `D` (`nodes : Finset (List ℕ)`) together with a bud-companion relation
`R` mapping each bud leaf to an internal node labeled by a syntactically identical sequent. -/
structure CyclicPreProof {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (S : CyclicSystem L Var) where
  /-- Finite set of tree addresses in `D`. -/
  nodes : Finset (List ℕ)
  /-- Root address `[]` belongs to `D`. -/
  root_mem : [] ∈ nodes
  /-- Tree addresses are closed under parents. -/
  parent_mem : ∀ p i, p ++ [i] ∈ nodes → p ∈ nodes
  /-- Sequent labeling each node. -/
  seq : List ℕ → S.Seq
  /-- Bud-companion map: `some c` if `p` is a bud with companion `c`, `none` otherwise. -/
  companion : List ℕ → Option (List ℕ)
  /-- Inference rule applied at each non-bud node. -/
  rule : List ℕ → S.Rule
  /-- Number of premises at each non-bud node. -/
  arity : List ℕ → ℕ
  /-- Non-bud nodes have children `0 .. arity p - 1`; buds have no tree children. -/
  child_mem : ∀ p ∈ nodes, ∀ i, (p ++ [i] ∈ nodes) ↔ (companion p = none ∧ i < arity p)
  /-- Every bud's companion is an internal node (`companion c = none ∧ 0 < arity c`) with the
  exact same sequent. -/
  companion_spec : ∀ p ∈ nodes, ∀ c, companion p = some c →
    c ∈ nodes ∧ companion c = none ∧ 0 < arity c ∧ seq p = seq c
  /-- Every non-bud node is a valid instance of its inference rule. -/
  rule_valid : ∀ p ∈ nodes, companion p = none →
    S.ValidRule (rule p) (seq p) (fun i : Fin (arity p) => seq (p ++ [i.val]))

namespace CyclicPreProof

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- The conclusion sequent at the root of a cyclic pre-proof. -/
def conclusion (P : CyclicPreProof S) : S.Seq :=
  P.seq []

theorem conclusion_eq (P : CyclicPreProof S) : P.conclusion = P.seq [] := by
  rfl

/-- Indexed family of premise sequents at a node `p`. -/
def prems (P : CyclicPreProof S) (p : List ℕ) : Fin (P.arity p) → S.Seq :=
  fun i => P.seq (p ++ [i.val])

@[simp]
theorem prems_apply (P : CyclicPreProof S) (p : List ℕ) (i : Fin (P.arity p)) :
    P.prems p i = P.seq (p ++ [i.val]) := by
  rfl

theorem mem_of_append (P : CyclicPreProof S) {l₁ l₂ : List ℕ} (hmem : l₁ ++ l₂ ∈ P.nodes) :
    l₁ ∈ P.nodes := by
  induction l₂ using List.reverseRecOn with
  | nil => simpa using hmem
  | append_singleton l₂ i ih =>
    rw [← List.append_assoc] at hmem
    exact ih (P.parent_mem (l₁ ++ l₂) i hmem)

/-- The root of a cyclic pre-proof can never be a bud. -/
theorem companion_root_eq_none (P : CyclicPreProof S) : P.companion [] = none := by
  cases h : P.companion [] with
  | none => rfl
  | some c =>
    rcases P.companion_spec [] P.root_mem c h with ⟨hc_mem, hc_none, _, _⟩
    have hall : ∀ q ∈ P.nodes, q = [] := by
      intro q hq
      cases q with
      | nil => rfl
      | cons a rest =>
        have h1 : [] ++ [a] ∈ P.nodes :=
          P.mem_of_append (l₁ := [a]) (l₂ := rest) (by simpa using hq)
        have hbad := ((P.child_mem [] P.root_mem a).mp h1).1
        rw [h] at hbad
        cases hbad
    have hc_nil : c = [] := hall c hc_mem
    subst hc_nil
    rw [h] at hc_none
    cases hc_none

/-- Resolve a node by replacing any bud with its companion, leaving non-buds unchanged. -/
def resolveBud (P : CyclicPreProof S) (p : List ℕ) : List ℕ :=
  match P.companion p with
  | some c => c
  | none => p

theorem resolveBud_of_some (P : CyclicPreProof S) {p c : List ℕ} (h : P.companion p = some c) :
    P.resolveBud p = c := by
  simp [resolveBud, h]

theorem resolveBud_of_none (P : CyclicPreProof S) {p : List ℕ} (h : P.companion p = none) :
    P.resolveBud p = p := by
  simp [resolveBud, h]

theorem resolveBud_mem (P : CyclicPreProof S) {p : List ℕ} (hp : p ∈ P.nodes) :
    P.resolveBud p ∈ P.nodes := by
  unfold resolveBud
  cases h : P.companion p with
  | none => exact hp
  | some c => exact (P.companion_spec p hp c h).1

theorem companion_resolveBud (P : CyclicPreProof S) {p : List ℕ} (hp : p ∈ P.nodes) :
    P.companion (P.resolveBud p) = none := by
  unfold resolveBud
  cases h : P.companion p with
  | none => exact h
  | some c => exact (P.companion_spec p hp c h).2.1

theorem seq_resolveBud (P : CyclicPreProof S) {p : List ℕ} (hp : p ∈ P.nodes) :
    P.seq (P.resolveBud p) = P.seq p := by
  unfold resolveBud
  cases h : P.companion p with
  | none => rfl
  | some c => exact (P.companion_spec p hp c h).2.2.2.symm

theorem resolveBud_root (P : CyclicPreProof S) : P.resolveBud [] = [] := by
  simp [resolveBud, P.companion_root_eq_none]

/-- Finite set of free variables `FV(Pr)` of a cyclic pre-proof. -/
def fv (P : CyclicPreProof S) : Finset Var :=
  P.nodes.biUnion fun p => S.fv (P.seq p)

theorem mem_fv_iff (P : CyclicPreProof S) (x : Var) :
    x ∈ P.fv ↔ ∃ p ∈ P.nodes, x ∈ S.fv (P.seq p) := by
  simp [fv]

/-- The set of substitutions `Θ(Pr)` used in `(Subst)` rules of a cyclic pre-proof. -/
def prsubst (P : CyclicPreProof S) : Set (Subst L Var) :=
  {θ | ∃ p ∈ P.nodes, P.companion p = none ∧ S.asSubst (P.rule p) = some θ}

theorem mem_prsubst_iff (P : CyclicPreProof S) (θ : Subst L Var) :
    θ ∈ P.prsubst ↔ ∃ p ∈ P.nodes, P.companion p = none ∧ S.asSubst (P.rule p) = some θ := by
  rfl

theorem prsubst_finite (P : CyclicPreProof S) : P.prsubst.Finite := by
  have himg : ((fun p => S.asSubst (P.rule p)) '' (P.nodes : Set (List ℕ))).Finite :=
    P.nodes.finite_toSet.image _
  refine (himg.preimage (f := Option.some) (fun _ _ _ _ h => Option.some.inj h)).subset ?_
  intro θ hθ
  rcases hθ with ⟨p, hp, _, hrule⟩
  exact ⟨p, hp, hrule⟩

/-- Predicate stating that `P` uses no `(Subst)` rules. -/
def IsSubstFree (P : CyclicPreProof S) : Prop :=
  ∀ p ∈ P.nodes, P.companion p = none → S.asSubst (P.rule p) = none

theorem isSubstFree_iff (P : CyclicPreProof S) :
    P.IsSubstFree ↔ ∀ p ∈ P.nodes, P.companion p = none → S.asSubst (P.rule p) = none := by
  rfl

/-- Predicate stating that every substitution in `Θ(P)` is atomic. -/
def AllSubstAtomic (P : CyclicPreProof S) : Prop :=
  ∀ θ ∈ P.prsubst, θ.IsAtomic

theorem allSubstAtomic_iff (P : CyclicPreProof S) :
    P.AllSubstAtomic ↔ ∀ θ ∈ P.prsubst, θ.IsAtomic := by
  rfl

/-- The set of rule kinds used at non-bud nodes of `P`. -/
def usedRules (P : CyclicPreProof S) : Set S.RuleKind :=
  {k | ∃ p ∈ P.nodes, P.companion p = none ∧ S.ruleKind (P.rule p) = k}

theorem mem_usedRules_iff (P : CyclicPreProof S) (k : S.RuleKind) :
    k ∈ P.usedRules ↔ ∃ p ∈ P.nodes, P.companion p = none ∧ S.ruleKind (P.rule p) = k := by
  rfl

/-- Directed graph edge in a cyclic pre-proof `(D, R)`. -/
def CyclicStep (P : CyclicPreProof S) (u v : List ℕ) : Prop :=
  P.companion u = some v ∨
    (P.companion u = none ∧ ∃ i : Fin (P.arity u), v = u ++ [i.val])

theorem cyclicStep_iff (P : CyclicPreProof S) (u v : List ℕ) :
    P.CyclicStep u v ↔
      P.companion u = some v ∨
        (P.companion u = none ∧ ∃ i : Fin (P.arity u), v = u ++ [i.val]) := by
  rfl

/-- Single-step trace relation along an edge `u → v` of a cyclic pre-proof. -/
def CyclicStepTrace (P : CyclicPreProof S) (u v : List ℕ)
    (a b : S.IndAtom) (prog : Bool) : Prop :=
  (P.companion u = some v ∧ prog = false ∧ a ∈ S.antAtoms (P.seq u) ∧ b = a) ∨
  (P.companion u = none ∧
    ∃ i : Fin (P.arity u), v = u ++ [i.val] ∧
      S.TraceStep (P.rule u) (P.seq u) (P.prems u) i a b prog)

theorem cyclicStepTrace_iff (P : CyclicPreProof S) (u v : List ℕ)
    (a b : S.IndAtom) (prog : Bool) :
    P.CyclicStepTrace u v a b prog ↔
      (P.companion u = some v ∧ prog = false ∧ a ∈ S.antAtoms (P.seq u) ∧ b = a) ∨
      (P.companion u = none ∧
        ∃ i : Fin (P.arity u), v = u ++ [i.val] ∧
          S.TraceStep (P.rule u) (P.seq u) (P.prems u) i a b prog) := by
  rfl

/-- An infinite path in a cyclic pre-proof `P`. -/
structure CyclicPath (P : CyclicPreProof S) where
  /-- Node at step `k`. -/
  node : ℕ → List ℕ
  /-- Every node lies in `P.nodes`. -/
  mem : ∀ k, node k ∈ P.nodes
  /-- Consecutive nodes are linked by a tree or bud-companion edge. -/
  step : ∀ k, P.CyclicStep (node k) (node (k + 1))

/-- Existence of an infinitely progressing trace following a tail of `π`. -/
def HasInfProgressingTrace (P : CyclicPreProof S) (π : CyclicPath P) : Prop :=
  ∃ (j : ℕ) (C : ℕ → S.IndAtom) (prog : ℕ → Bool),
    (∀ k, P.CyclicStepTrace (π.node (j + k)) (π.node (j + k + 1)) (C k) (C (k + 1)) (prog k)) ∧
    ∀ N, ∃ k ≥ N, prog k = true

theorem hasInfProgressingTrace_iff (P : CyclicPreProof S) (π : CyclicPath P) :
    P.HasInfProgressingTrace π ↔
      ∃ (j : ℕ) (C : ℕ → S.IndAtom) (prog : ℕ → Bool),
        (∀ k, P.CyclicStepTrace (π.node (j + k)) (π.node (j + k + 1))
          (C k) (C (k + 1)) (prog k)) ∧
        ∀ N, ∃ k ≥ N, prog k = true := by
  rfl

/-- The global trace condition for a cyclic pre-proof. -/
def GlobalTraceCondition (P : CyclicPreProof S) : Prop :=
  ∀ π : CyclicPath P, P.HasInfProgressingTrace π

theorem globalTraceCondition_iff (P : CyclicPreProof S) :
    P.GlobalTraceCondition ↔ ∀ π : CyclicPath P, P.HasInfProgressingTrace π := by
  rfl

end CyclicPreProof

/-- A cyclic proof (`CLKID^ω` / `CSL^ω` proof): a cyclic pre-proof satisfying the global trace
condition. -/
structure CyclicProof {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (S : CyclicSystem L Var) where
  /-- Underlying cyclic pre-proof. -/
  pre : CyclicPreProof S
  /-- Global trace condition. -/
  gtc : pre.GlobalTraceCondition

/-! ### Deterministic Resolution of Consecutive `(Subst)` and Bud-Companion Steps -/

namespace CyclicProof

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Single deterministic step along a `(Subst)` or bud-companion chain in `P`. -/
def nextSubstBud (P : CyclicPreProof S) (u : List ℕ) : Option (List ℕ) :=
  match P.companion u with
  | some c => some c
  | none =>
    match S.asSubst (P.rule u) with
    | some _ => some (u ++ [0])
    | none => none

theorem nextSubstBud_of_bud (P : CyclicPreProof S) {u c : List ℕ}
    (h : P.companion u = some c) : nextSubstBud P u = some c := by
  simp [nextSubstBud, h]

theorem nextSubstBud_of_subst (P : CyclicPreProof S) {u : List ℕ} {θ : Subst L Var}
    (hc : P.companion u = none) (hs : S.asSubst (P.rule u) = some θ) :
    nextSubstBud P u = some (u ++ [0]) := by
  simp [nextSubstBud, hc, hs]

theorem nextSubstBud_of_none (P : CyclicPreProof S) {u : List ℕ}
    (hc : P.companion u = none) (hs : S.asSubst (P.rule u) = none) :
    nextSubstBud P u = none := by
  simp [nextSubstBud, hc, hs]

theorem nextSubstBud_spec (P : CyclicPreProof S) {u v : List ℕ} (hu : u ∈ P.nodes)
    (h : nextSubstBud P u = some v) :
    v ∈ P.nodes ∧ P.CyclicStep u v ∧
      (P.companion u = some v ∨
        ∃ θ, P.companion u = none ∧ S.asSubst (P.rule u) = some θ ∧
          v = u ++ [0] ∧ P.arity u = 1) := by
  unfold nextSubstBud at h
  cases hc : P.companion u with
  | some c =>
    rw [hc] at h
    injection h with hcv
    subst hcv
    exact ⟨(P.companion_spec u hu c hc).1, Or.inl hc, Or.inl rfl⟩
  | none =>
    rw [hc] at h
    cases hs : S.asSubst (P.rule u) with
    | none => rw [hs] at h; cases h
    | some θ =>
      rw [hs] at h
      injection h with hv
      subst hv
      rcases (S.validRule_subst_iff hs).mp (P.rule_valid u hu hc) with ⟨har, _⟩
      have hmem : u ++ [0] ∈ P.nodes := (P.child_mem u hu 0).2 ⟨hc, by omega⟩
      refine ⟨hmem, Or.inr ⟨hc, ⟨0, by omega⟩, rfl⟩, Or.inr ⟨θ, rfl, rfl, rfl, har⟩⟩

/-- Every step of `nextSubstBud` is non-progressing and transforms atoms by either identity
(bud-companion) or `substAtom _ θ` (`Subst θ`). -/
theorem nextSubstBud_trace (P : CyclicPreProof S) {u v : List ℕ} (hu : u ∈ P.nodes)
    (h : nextSubstBud P u = some v) {a b : S.IndAtom} {prog : Bool}
    (ht : P.CyclicStepTrace u v a b prog) :
    prog = false ∧
      (P.companion u = some v ∧ a = b ∨
        ∃ θ, P.companion u = none ∧ S.asSubst (P.rule u) = some θ ∧ a = S.substAtom b θ) := by
  rcases nextSubstBud_spec P hu h with ⟨_, _, hcase⟩
  rcases hcase with hbud | ⟨θ, hnone, hsub, hv, _⟩
  · rcases ht with ⟨_, hprog, _, hba⟩ | ⟨hnone, _⟩
    · exact ⟨hprog, Or.inl ⟨hbud, hba.symm⟩⟩
    · rw [hbud] at hnone; cases hnone
  · rcases ht with ⟨hbud, _⟩ | ⟨_, i, hvi, hts⟩
    · rw [hnone] at hbud; cases hbud
    · have hval := P.rule_valid u hu hnone
      rcases (S.traceStep_subst_iff hsub hval).mp hts with ⟨hprog, _, ha⟩
      exact ⟨hprog, Or.inr ⟨θ, hnone, hsub, ha⟩⟩

/-- Finite deterministic chain of consecutive `(Subst)` and bud-companion steps starting at `u`
and ending at a non-bud, non-`(Subst)` node. -/
structure SubstBudChain (P : CyclicPreProof S) (u : List ℕ) where
  /-- Length of the chain. -/
  len : ℕ
  /-- Nodes along the chain `0 .. len`. -/
  nodes : Fin (len + 1) → List ℕ
  /-- Starts at `u`. -/
  start_eq : nodes 0 = u
  /-- Every node lies in `P.nodes`. -/
  mem : ∀ k, nodes k ∈ P.nodes
  /-- Consecutive nodes follow `nextSubstBud`. -/
  step : ∀ k : Fin len, nextSubstBud P (nodes k.castSucc) = some (nodes k.succ)
  /-- Endpoint is a non-bud, non-`(Subst)` node. -/
  end_none : nextSubstBud P (nodes (Fin.last len)) = none

/-- Composite substitution from step `k` to `ch.len` along a `SubstBudChain`. -/
def SubstBudChain.substFrom {P : CyclicPreProof S} {u : List ℕ}
    (ch : SubstBudChain P u) (k : ℕ) (_hk : k ≤ ch.len) : Subst L Var :=
  if hlt : k < ch.len then
    let u_k := ch.nodes ⟨k, by omega⟩
    let θ_step := match P.companion u_k with
      | some _ => Subst.id
      | none => (S.asSubst (P.rule u_k)).getD Subst.id
    (ch.substFrom (k + 1) (by omega)).comp θ_step
  else
    Subst.id
termination_by ch.len - k

theorem SubstBudChain.substFrom_end {P : CyclicPreProof S} {u : List ℕ}
    (ch : SubstBudChain P u) : ch.substFrom ch.len (le_refl _) = Subst.id := by
  unfold SubstBudChain.substFrom
  simp

theorem SubstBudChain.substFrom_step {P : CyclicPreProof S} {u : List ℕ}
    (ch : SubstBudChain P u) {k : ℕ} (hlt : k < ch.len) :
    ch.substFrom k (le_of_lt hlt) =
      (ch.substFrom (k + 1) hlt).comp
        (match P.companion (ch.nodes ⟨k, by omega⟩) with
         | some _ => Subst.id
         | none => (S.asSubst (P.rule (ch.nodes ⟨k, by omega⟩))).getD Subst.id) := by
  conv_lhs => unfold SubstBudChain.substFrom
  simp only [hlt, ↓reduceDIte]
  rfl

theorem SubstBudChain.seq_eq_substFrom {P : CyclicPreProof S} {u : List ℕ}
    (ch : SubstBudChain P u) (k : ℕ) (hk : k ≤ ch.len) :
    P.seq (ch.nodes ⟨k, by omega⟩) =
      S.substSeq (P.seq (ch.nodes (Fin.last ch.len))) (ch.substFrom k hk) := by
  have h : ∀ d, ∀ k, (hk : k ≤ ch.len) → ch.len - k = d →
      P.seq (ch.nodes ⟨k, by omega⟩) =
        S.substSeq (P.seq (ch.nodes (Fin.last ch.len))) (ch.substFrom k hk) := by
    intro d
    induction d with
    | zero =>
      intro k hk hdiff
      have hkeq : k = ch.len := by omega
      subst hkeq
      rw [ch.substFrom_end, S.substSeq_id]
      rfl
    | succ d ih =>
      intro k hk hdiff
      have hlt : k < ch.len := by omega
      rw [ch.substFrom_step hlt, ← S.substSeq_comp]
      have hih := ih (k + 1) hlt (by omega)
      have hstep := ch.step ⟨k, hlt⟩
      rcases nextSubstBud_spec P (ch.mem ⟨k, by omega⟩) hstep with ⟨_, _, hcase⟩
      rcases hcase with hbud | ⟨θ, hnone, hsub, hv, _⟩
      · simp only [Fin.succ_mk] at hbud
        simp only [hbud, S.substSeq_id]
        rw [← hih]
        exact (P.companion_spec _ (ch.mem ⟨k, by omega⟩) _ hbud).2.2.2
      · simp only [Fin.succ_mk] at hnone hsub hv
        simp only [hnone, hsub, Option.getD_some]
        rw [← hih]
        have hval := P.rule_valid _ (ch.mem ⟨k, by omega⟩) hnone
        rcases (S.validRule_subst_iff hsub).mp hval with ⟨_, hseq⟩
        simpa [hv] using hseq
  exact h (ch.len - k) k hk rfl

/-- Along any `SubstBudChain`, any cyclic trace stays non-progressing and transforms its starting
atom by `substFrom`. -/
theorem SubstBudChain.trace_eq_substFrom {P : CyclicPreProof S} {u : List ℕ}
    (ch : SubstBudChain P u) (C : Fin (ch.len + 1) → S.IndAtom)
    (prog : Fin ch.len → Bool)
    (hstep : ∀ k : Fin ch.len,
      P.CyclicStepTrace (ch.nodes k.castSucc) (ch.nodes k.succ)
        (C k.castSucc) (C k.succ) (prog k)) :
    (∀ k : Fin ch.len, prog k = false) ∧
    (∀ k (hk : k ≤ ch.len),
      C ⟨k, by omega⟩ = S.substAtom (C (Fin.last ch.len)) (ch.substFrom k hk)) := by
  constructor
  · intro k
    exact (nextSubstBud_trace P (ch.mem k.castSucc) (ch.step k) (hstep k)).1
  · intro k hk
    have h : ∀ d, ∀ k, (hk : k ≤ ch.len) → ch.len - k = d →
        C ⟨k, by omega⟩ = S.substAtom (C (Fin.last ch.len)) (ch.substFrom k hk) := by
      intro d
      induction d with
      | zero =>
        intro k hk hdiff
        have hkeq : k = ch.len := by omega
        subst hkeq
        rw [ch.substFrom_end, S.substAtom_id]
        rfl
      | succ d ih =>
        intro k hk hdiff
        have hlt : k < ch.len := by omega
        rw [ch.substFrom_step hlt, ← S.substAtom_comp]
        have hih := ih (k + 1) hlt (by omega)
        have htr := nextSubstBud_trace P (ch.mem ⟨k, by omega⟩) (ch.step ⟨k, hlt⟩)
          (hstep ⟨k, hlt⟩)
        rcases htr.2 with ⟨hbud, hab⟩ | ⟨θ, hnone, hsub, hab⟩
        · simp only [Fin.castSucc_mk, Fin.succ_mk] at hbud hab
          simp only [hbud, S.substAtom_id]
          rw [← hih]; exact hab
        · simp only [Fin.castSucc_mk, Fin.succ_mk] at hnone hsub hab
          simp only [hnone, hsub, Option.getD_some]
          rw [← hih]; exact hab
    exact h (ch.len - k) k hk rfl

/-- Endpoint properties of a `SubstBudChain`. -/
theorem SubstBudChain.end_spec {P : CyclicPreProof S} {u : List ℕ}
    (ch : SubstBudChain P u) :
    let v := ch.nodes (Fin.last ch.len)
    v ∈ P.nodes ∧ P.companion v = none ∧ S.asSubst (P.rule v) = none := by
  refine ⟨ch.mem (Fin.last ch.len), ?_, ?_⟩
  · have h := ch.end_none
    unfold nextSubstBud at h
    cases hc : P.companion (ch.nodes (Fin.last ch.len)) with
    | none => rfl
    | some c => rw [hc] at h; cases h
  · have h := ch.end_none
    unfold nextSubstBud at h
    cases hc : P.companion (ch.nodes (Fin.last ch.len)) with
    | some c => rw [hc] at h; cases h
    | none =>
      rw [hc] at h
      cases hs : S.asSubst (P.rule (ch.nodes (Fin.last ch.len))) with
      | none => rfl
      | some θ => rw [hs] at h; cases h

/-- Iterating `nextSubstBud` `n` times starting from `u` as an `Option (List ℕ)`. -/
private def iterNextSubstBud (P : CyclicPreProof S) (u : List ℕ) : ℕ → Option (List ℕ)
  | 0 => some u
  | n + 1 => (iterNextSubstBud P u n).bind (nextSubstBud P)

/-- Every cyclic proof admits a `SubstBudChain` from every node `u ∈ P.pre.nodes`. -/
theorem exists_substBudChain (P : CyclicProof S) (u : List ℕ) (hu : u ∈ P.pre.nodes) :
    Nonempty (SubstBudChain P.pre u) := by
  by_cases hnone : ∃ n, iterNextSubstBud P.pre u n = none
  · -- Pick the least `n` with `iterNextSubstBud P.pre u n = none`; then `n = len + 1`.
    classical
    let n := Nat.find hnone
    have hn_none : iterNextSubstBud P.pre u n = none := Nat.find_spec hnone
    have hn_pos : 0 < n := by
      cases hn : n with
      | zero => rw [hn] at hn_none; simp [iterNextSubstBud] at hn_none
      | succ _ => exact Nat.succ_pos _
    let len := n - 1
    have hlen_succ : len + 1 = n := by omega
    have hsome : ∀ k : Fin (len + 1), (iterNextSubstBud P.pre u k.val).isSome := by
      intro k
      have hlt : k.val < n := by omega
      have hne : iterNextSubstBud P.pre u k.val ≠ none := Nat.find_min hnone hlt
      exact Option.isSome_iff_ne_none.mpr hne
    let nd : Fin (len + 1) → List ℕ := fun k => Option.get _ (hsome k)
    have hnd_eq : ∀ k : Fin (len + 1), iterNextSubstBud P.pre u k.val = some (nd k) :=
      fun k => (Option.some_get (hsome k)).symm
    have hnd0 : nd 0 = u := by
      apply Option.some.inj
      rw [← hnd_eq 0]; rfl
    have hnd_step : ∀ k : Fin len, nextSubstBud P.pre (nd k.castSucc) = some (nd k.succ) := by
      intro k
      have h1 := hnd_eq k.succ
      simp only [Fin.val_succ, iterNextSubstBud] at h1
      have h2 : iterNextSubstBud P.pre u k.val = some (nd k.castSucc) := hnd_eq k.castSucc
      rw [h2, Option.bind_some] at h1
      exact h1
    have hnd_mem : ∀ k : Fin (len + 1), nd k ∈ P.pre.nodes := by
      intro ⟨k, hk⟩
      induction k with
      | zero => simpa [hnd0] using hu
      | succ k ih =>
        have hst := hnd_step ⟨k, by omega⟩
        exact (nextSubstBud_spec P.pre (ih (by omega)) hst).1
    have hnd_end : nextSubstBud P.pre (nd (Fin.last len)) = none := by
      have h1 : iterNextSubstBud P.pre u (len + 1) = none := by rwa [hlen_succ]
      simp only [iterNextSubstBud] at h1
      have h2 : iterNextSubstBud P.pre u len = some (nd (Fin.last len)) := hnd_eq (Fin.last len)
      rw [h2, Option.bind_some] at h1
      exact h1
    exact ⟨{
      len := len
      nodes := nd
      start_eq := hnd0
      mem := hnd_mem
      step := hnd_step
      end_none := hnd_end
    }⟩
  · -- Otherwise `iterNextSubstBud P.pre u n` is always `some`, forming an infinite pure
    -- `(Subst)`/bud-companion path contradicting GTC.
    push Not at hnone
    have hsome : ∀ n, (iterNextSubstBud P.pre u n).isSome :=
      fun n => Option.isSome_iff_ne_none.mpr (hnone n)
    let nd : ℕ → List ℕ := fun n => Option.get _ (hsome n)
    have hnd_eq : ∀ n, iterNextSubstBud P.pre u n = some (nd n) :=
      fun n => (Option.some_get (hsome n)).symm
    have hnd0 : nd 0 = u := by
      apply Option.some.inj
      rw [← hnd_eq 0]; rfl
    have hnd_step : ∀ n, nextSubstBud P.pre (nd n) = some (nd (n + 1)) := by
      intro n
      have h1 := hnd_eq (n + 1)
      simp only [iterNextSubstBud] at h1
      rw [hnd_eq n, Option.bind_some] at h1
      exact h1
    have hnd_mem : ∀ n, nd n ∈ P.pre.nodes := by
      intro n
      induction n with
      | zero => simpa [hnd0] using hu
      | succ n ih => exact (nextSubstBud_spec P.pre ih (hnd_step n)).1
    let π : CyclicPreProof.CyclicPath P.pre :=
      { node := nd
        mem := hnd_mem
        step := fun n => (nextSubstBud_spec P.pre (hnd_mem n) (hnd_step n)).2.1 }
    rcases P.gtc π with ⟨j, C, prog, hstep, hinf⟩
    rcases hinf 0 with ⟨k, _, hprog⟩
    have hfalse : prog k = false :=
      (nextSubstBud_trace P.pre (hnd_mem (j + k)) (hnd_step (j + k)) (hstep k)).1
    rw [hprog] at hfalse
    cases hfalse

/-- Canonical chosen `SubstBudChain` starting at `u ∈ P.pre.nodes`. -/
noncomputable def getSubstBudChain (P : CyclicProof S) (u : List ℕ) (hu : u ∈ P.pre.nodes) :
    SubstBudChain P.pre u :=
  Classical.choice (exists_substBudChain P u hu)

/-- Uniqueness of `SubstBudChain`: any two chains starting from the same node have the same length
and nodes. -/
theorem SubstBudChain.unique {P : CyclicPreProof S} {u : List ℕ}
    (ch₁ ch₂ : SubstBudChain P u) :
    ch₁.len = ch₂.len ∧ ∀ (k : ℕ) (h₁ : k ≤ ch₁.len) (h₂ : k ≤ ch₂.len),
      ch₁.nodes ⟨k, by omega⟩ = ch₂.nodes ⟨k, by omega⟩ := by
  have hprefix : ∀ k (h₁ : k ≤ ch₁.len) (h₂ : k ≤ ch₂.len),
      ch₁.nodes ⟨k, by omega⟩ = ch₂.nodes ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ _; exact ch₁.start_eq.trans ch₂.start_eq.symm
    | succ k ih =>
      intro h₁ h₂
      have hprev := ih (by omega) (by omega)
      have hs₁ := ch₁.step ⟨k, h₁⟩
      have hs₂ := ch₂.step ⟨k, h₂⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hs₁ hs₂
      rw [hprev] at hs₁
      exact Option.some.inj (hs₁.symm.trans hs₂)
  have hlen : ch₁.len = ch₂.len := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq := hprefix ch₁.len (le_refl _) (le_of_lt hlt)
      have h1 := ch₁.end_none
      have h2 := ch₂.step ⟨ch₁.len, hlt⟩
      simp only [Fin.last] at h1
      rw [heq] at h1
      simp only [Fin.castSucc_mk] at h2
      rw [h1] at h2
      cases h2
    · have heq := hprefix ch₂.len (le_of_lt hgt) (le_refl _)
      have h1 := ch₁.step ⟨ch₂.len, hgt⟩
      have h2 := ch₂.end_none
      simp only [Fin.last] at h2
      rw [← heq] at h2
      simp only [Fin.castSucc_mk] at h1
      rw [h2] at h1
      cases h1
  exact ⟨hlen, hprefix⟩

theorem SubstBudChain.substFrom_eq_of_eq {P : CyclicPreProof S} {u : List ℕ}
    (ch₁ ch₂ : SubstBudChain P u) :
    ch₁.substFrom 0 (Nat.zero_le _) = ch₂.substFrom 0 (Nat.zero_le _) := by
  rcases SubstBudChain.unique ch₁ ch₂ with ⟨hlen, hnodes⟩
  have h : ∀ d k (h₁ : k ≤ ch₁.len) (h₂ : k ≤ ch₂.len), ch₁.len - k = d →
      ch₁.substFrom k h₁ = ch₂.substFrom k h₂ := by
    intro d
    induction d with
    | zero =>
      intro k h₁ h₂ hdiff
      have hk₁ : k = ch₁.len := by omega
      have hk₂ : k = ch₂.len := by omega
      subst hk₁
      rw [ch₁.substFrom_end]
      have : ch₂.substFrom ch₁.len h₂ = ch₂.substFrom ch₂.len (le_refl _) := by
        congr 1
      rw [this, ch₂.substFrom_end]
    | succ d ih =>
      intro k h₁ h₂ hdiff
      have hlt₁ : k < ch₁.len := by omega
      have hlt₂ : k < ch₂.len := by omega
      rw [ch₁.substFrom_step hlt₁, ch₂.substFrom_step hlt₂]
      rw [ih (k + 1) hlt₁ hlt₂ (by omega), hnodes k h₁ h₂]
  exact h ch₁.len 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.sub_zero _)

end CyclicProof

end Papers.arxiv_2510_14749
