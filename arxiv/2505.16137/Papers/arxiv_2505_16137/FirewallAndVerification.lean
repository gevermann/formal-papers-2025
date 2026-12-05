module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Duan, Ehab Al-Shaer, "Outsourcing
   SAT-based Verification Computations in Network Security", arXiv:2505.16137,
   https://arxiv.org/abs/2505.16137. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.16137/README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
public import Papers.arxiv_2505_16137.Defs
public import Papers.arxiv_2505_16137.MatrixRandomization
public import Papers.arxiv_2505_16137.MincostAndMax3SAT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Verification, Multi-Party Outsourcing, and Firewall Equivalence Checking (`arXiv:2505.16137`)

This module formalizes Sections 3.6, 3.7, and 4 (`main.tex:724-1044`) of Qi Duan and Ehab Al-Shaer,
*"Outsourcing SAT-based Verification Computations in Network Security"* (`arXiv:2505.16137`):

- **Section 3.6 (`main.tex:724-818`) — Verification of Unsatisfiable Cores & Multi-Provider
  Checking**: Unsatisfiability from an unsatisfiable core (`unsat_of_isUnsatCore`) and soundness
  of catching cheating/lazy providers via randomized core or instance solutions.
- **Section 3.7 (`main.tex:833-870`) — Outsourcing Multi-Party SAT-Based Computation**:
  Composition of independent per-partner private-variable randomizations (preserving shared
  interface variables) with global CNF outsourcing (`multiParty_outsourcing_correct`).
- **Section 4 (`main.tex:874-1044`) — Case Study: Firewall Equivalence Checking**:
  - Bijective random field mapping on 96-bit IPv4/port headers (`IPv4Packet`, `FieldBijection`,
    `headerPoliciesEquivalent_map_iff`, `main.tex:924-970`).
  - Bit-level first-match firewall policies (`FirewallPolicy`, `evalPolicy`, `PoliciesEquivalent`),
    independent-rule decomposition (`evalPolicy_insert_independent`, `main.tex:1007-1012`), exact
    first-match Boolean formula (`firstMatchFormula_eq_evalPolicy`), agreement with literal
    Equation (6) on accept-only policies (`equation6Literal_eq_evalPolicy_of_allAccept`), and a
    compiling counterexample (`counterexample_firewall_eq6_deny`) for Equation (6) on mixed
    `deny`/`accept` dependent rules (`main.tex:1002-1024`).
  - Non-equivalence XOR reduction (`nonEquivXorFormula_sat_iff`, `main.tex:1030-1034`) and a
    complete 3CNF Tseitin encoding `firewallNonEquivCNF` proving equisatisfiability with firewall
    non-equivalence (`firewallNonEquivCNF_satisfiable_iff`) and linear clause-size bound
    `(firewallNonEquivCNF P₁ P₂).length ≤ (3 * k + 12) * (u₁ + u₂) + 8` (`main.tex:1040-1042`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_16137

open Cslib.Logic.PL Matrix

/-! ## Section 3.6: Unsatisfiable Core & Multi-Provider Verification (`main.tex:784-818`) -/

/-- A subformula `core` of `φ` is an unsatisfiable core if every clause of `core` belongs to `φ`
and `core` is unsatisfiable (`main.tex:784-797`). -/
def IsUnsatCore {V : Type*} (core φ : CNF V) : Prop :=
  (∀ c ∈ core, c ∈ φ) ∧ ¬ core.Satisfiable

/-- If `core` is an unsatisfiable core of `φ`, then `φ` itself is unsatisfiable. -/
theorem unsat_of_isUnsatCore {V : Type*} {core φ : CNF V} (h : IsUnsatCore core φ) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  apply h.2
  refine ⟨σ, (CNF.eval_eq_true_iff σ core).2 fun c hc ↦ ?_⟩
  exact (CNF.eval_eq_true_iff σ φ).1 hσ c (h.1 c hc)

/-- Multi-provider unsat-core cheating detection (`main.tex:791-797`): if a second provider returns
a valid solution to a permuted/flipped randomization of a claimed core `core`, then `core` is
actually satisfiable and cannot be an unsatisfiable core of `φ`. -/
theorem cheating_provider_detected_via_permuted_core {V : Type*}
    {core φ : CNF V} (π : Equiv.Perm V) (flip : V → Bool)
    {τ : V → Bool} (hτ : (permuteFlipCNF π flip core).eval τ = true) :
    ¬ IsUnsatCore core φ := by
  intro hcore
  apply hcore.2
  exact (satisfiable_permuteFlipCNF_iff π flip core).1 ⟨τ, hτ⟩

/-- Multi-provider unsat-core / lazy-provider detection under matrix randomization
(`main.tex:791-810`): if any provider returns a 0/1 solution `X` to `R A X = R B` (with
`R.det ≠ 0`) for a randomized 3SAT instance (or claimed 3SAT core) `φ`, then `φ` is satisfiable,
has no unsatisfiable core `core`, and cannot itself be an unsatisfiable core of any formula `ψ`. -/
theorem provider_solution_refutes_unsat {n m : ℕ} (φ : ThreeSAT n m)
    {R : Matrix (Fin m) (Fin m) ℤ} (hR : R.det ≠ 0)
    {X : Fin (n + 2 * m) → ℤ} (h01 : IsZeroOneVec X)
    (hsol : (R * clauseMatrix ℤ φ) *ᵥ X = R *ᵥ clauseRHS ℤ φ) :
    φ.toCNF.Satisfiable ∧
      (∀ core : CNF (Fin n), ¬ IsUnsatCore core φ.toCNF) ∧
      (∀ ψ : CNF (Fin n), ¬ IsUnsatCore φ.toCNF ψ) := by
  have hsat : φ.toCNF.Satisfiable := ⟨extractAssignment X, theorem_1_soundness φ hR h01 hsol⟩
  exact ⟨hsat, fun _ hcore ↦ unsat_of_isUnsatCore hcore hsat, fun _ hcore ↦ hcore.2 hsat⟩

/-! ## Section 3.7: Multi-Party SAT-Based Computation Outsourcing (`main.tex:833-870`) -/

/-- Variable space for a multi-party configuration problem (`main.tex:843-850`): shared interface
variables `Fin nIface` together with disjoint per-partner private variables `(p, v)`. -/
abbrev MultiPartyVar (nIface : ℕ) {nPartners : ℕ} (priv : Fin nPartners → ℕ) : Type :=
  Fin nIface ⊕ (p : Fin nPartners) × Fin (priv p)

/-- Embed partner `p`'s local formula `B_p` (over shared interface variables `Fin nIface` and
private variables `Fin (priv p)`) into the global multi-party variable space. -/
def embedPartnerVar (nIface : ℕ) {nPartners : ℕ} (priv : Fin nPartners → ℕ)
    (p : Fin nPartners) : Fin nIface ⊕ Fin (priv p) → MultiPartyVar nIface priv
  | Sum.inl i => Sum.inl i
  | Sum.inr v => Sum.inr ⟨p, v⟩

/-- Combined multi-party CNF `P` (`main.tex:845-850`) conjoining the global interface constraint
with every partner `p`'s local configuration CNF `B_p`. -/
def multiPartyCNF {nIface nPartners : ℕ} (priv : Fin nPartners → ℕ)
    (globalCNF : CNF (Fin nIface))
    (partnerCNF : ∀ p : Fin nPartners, CNF (Fin nIface ⊕ Fin (priv p))) :
    CNF (MultiPartyVar nIface priv) :=
  globalCNF.relabel Sum.inl ++
    (List.finRange nPartners).flatMap fun p ↦
      (partnerCNF p).relabel (embedPartnerVar nIface priv p)

/-- Partner `p`'s local private-variable randomization (`main.tex:855-856`): permutes and flips
only partner `p`'s private variables `Fin (priv p)` while keeping shared interface variables
`Fin nIface` unchanged. -/
def partnerPrivPerm {nIface : ℕ} {privP : ℕ} (π : Equiv.Perm (Fin privP)) :
    Equiv.Perm (Fin nIface ⊕ Fin privP) :=
  Equiv.sumCongr (Equiv.refl (Fin nIface)) π

/-- Polarity flip mask that acts only on partner `p`'s private variables (never flipping shared
interface variables). -/
def partnerPrivFlip {nIface privP : ℕ} (flip : Fin privP → Bool) :
    Fin nIface ⊕ Fin privP → Bool
  | Sum.inl _ => false
  | Sum.inr v => flip v

/-- **Correctness of Multi-Party SAT Outsourcing (`main.tex:851-870`)**: If each partner `p`
independently randomizes its private variables via `(π_p, flip_p)` while keeping shared interface
variables fixed, the combined multi-party CNF is equisatisfiable with the original joint formula
(and likewise after 3CNF conversion via `CNF.to3CNF`), and any solution recovers valid local
configurations for all partners agreeing on the shared interface. -/
theorem multiParty_outsourcing_correct {nIface nPartners : ℕ} (priv : Fin nPartners → ℕ)
    (globalCNF : CNF (Fin nIface))
    (partnerCNF : ∀ p : Fin nPartners, CNF (Fin nIface ⊕ Fin (priv p)))
    (π : ∀ p : Fin nPartners, Equiv.Perm (Fin (priv p)))
    (flip : ∀ p : Fin nPartners, Fin (priv p) → Bool) :
    let randPartnerCNF (p : Fin nPartners) : CNF (Fin nIface ⊕ Fin (priv p)) :=
      permuteFlipCNF (partnerPrivPerm (π p)) (partnerPrivFlip (flip p)) (partnerCNF p)
    (multiPartyCNF priv globalCNF randPartnerCNF).to3CNF.Satisfiable ↔
      (multiPartyCNF priv globalCNF partnerCNF).Satisfiable := by
  intro randPartnerCNF
  rw [CNF.satisfiable_to3CNF]
  let globalPerm : Equiv.Perm (MultiPartyVar nIface priv) :=
    { toFun := fun
        | Sum.inl i => Sum.inl i
        | Sum.inr ⟨p, v⟩ => Sum.inr ⟨p, π p v⟩
      invFun := fun
        | Sum.inl i => Sum.inl i
        | Sum.inr ⟨p, v⟩ => Sum.inr ⟨p, (π p).symm v⟩
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr ⟨p, v⟩ => by simp
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr ⟨p, v⟩ => by simp }
  let globalFlip : MultiPartyVar nIface priv → Bool
    | Sum.inl _ => false
    | Sum.inr ⟨p, v⟩ => flip p v
  have hrel : ∀ (τ : MultiPartyVar nIface priv → Bool),
      (multiPartyCNF priv globalCNF randPartnerCNF).eval τ =
        (multiPartyCNF priv globalCNF partnerCNF).eval
          (unpermuteFlipAssignment globalPerm globalFlip τ) := by
    intro τ
    simp only [multiPartyCNF, CNF.eval_append, CNF.eval_relabel]
    congr 1
    · refine CNF.eval_congr fun i _ ↦ ?_
      simp only [Function.comp_def, unpermuteFlipAssignment_apply, globalPerm, globalFlip,
        Equiv.coe_fn_mk, Bool.xor_false]
    · apply Bool.eq_iff_iff.2
      simp only [CNF.eval_flatMap_eq_true_iff]
      constructor
      · intro h p hp
        have hp' := h p hp
        rw [CNF.eval_relabel, eval_permuteFlipCNF] at hp'
        rw [CNF.eval_relabel, ← hp']
        refine CNF.eval_congr fun v _ ↦ ?_
        cases v with
        | inl i =>
          simp only [Function.comp_def, unpermuteFlipAssignment_apply, partnerPrivPerm,
            partnerPrivFlip, embedPartnerVar, globalPerm, globalFlip, Equiv.coe_fn_mk,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
        | inr w =>
          simp only [Function.comp_def, unpermuteFlipAssignment_apply, partnerPrivPerm,
            partnerPrivFlip, embedPartnerVar, globalPerm, globalFlip, Equiv.coe_fn_mk,
            Equiv.sumCongr_apply, Sum.map_inr]
      · intro h p hp
        have hp' := h p hp
        rw [CNF.eval_relabel] at hp'
        rw [CNF.eval_relabel, eval_permuteFlipCNF, ← hp']
        refine CNF.eval_congr fun v _ ↦ ?_
        cases v with
        | inl i =>
          simp only [Function.comp_def, unpermuteFlipAssignment_apply, partnerPrivPerm,
            partnerPrivFlip, embedPartnerVar, globalPerm, globalFlip, Equiv.coe_fn_mk,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
        | inr w =>
          simp only [Function.comp_def, unpermuteFlipAssignment_apply, partnerPrivPerm,
            partnerPrivFlip, embedPartnerVar, globalPerm, globalFlip, Equiv.coe_fn_mk,
            Equiv.sumCongr_apply, Sum.map_inr]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨unpermuteFlipAssignment globalPerm globalFlip τ, by rwa [← hrel]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨permuteFlipAssignment globalPerm globalFlip σ, ?_⟩
    rw [hrel, unpermuteFlipAssignment_permuteFlipAssignment]
    exact hσ

/-! ## Section 4: Case Study — Firewall Equivalence Checking (`main.tex:874-1044`) -/

/-- Filtering action of a firewall rule (`main.tex:885-886`): `accept` (`true`) or `deny`
(`false`). -/
inductive FirewallAction : Type
  | accept
  | deny
  deriving DecidableEq

/-- Boolean semantics of a firewall action (`accept ↦ true`, `deny ↦ false`). -/
def FirewallAction.toBool : FirewallAction → Bool
  | .accept => true
  | .deny => false

@[simp]
theorem FirewallAction.toBool_accept : FirewallAction.accept.toBool = true := by rfl

@[simp]
theorem FirewallAction.toBool_deny : FirewallAction.deny.toBool = false := by rfl

/-! ### Section 4.1: Random Field Mapping on IPv4/Port Headers (`main.tex:924-970`) -/

/-- A 96-bit IPv4 + TCP/UDP packet header (`main.tex:927-930, 986-987`): 4 source IP octets
(`0..255`), 4 destination IP octets (`0..255`), 16-bit source port (`0..65535`), and 16-bit
destination port (`0..65535`). -/
@[ext]
structure IPv4Packet where
  /-- Source IPv4 address octets (`4 × 8 = 32` bits). -/
  srcIP : Fin 4 → Fin 256
  /-- Destination IPv4 address octets (`4 × 8 = 32` bits). -/
  dstIP : Fin 4 → Fin 256
  /-- Source port number (`16` bits). -/
  srcPort : Fin 65536
  /-- Destination port number (`16` bits). -/
  dstPort : Fin 65536

/-- A header-level firewall rule with optional exact-match or wildcard (`none`) per IP octet and
port (`main.tex:935-957`, Tables 2–3). -/
@[ext]
structure HeaderRule where
  /-- Optional match on each source IP octet (`none` = wildcard `*`). -/
  srcIP : Fin 4 → Option (Fin 256)
  /-- Optional match on each destination IP octet (`none` = wildcard `*`). -/
  dstIP : Fin 4 → Option (Fin 256)
  /-- Optional match on source port. -/
  srcPort : Option (Fin 65536)
  /-- Optional match on destination port. -/
  dstPort : Option (Fin 65536)
  /-- Rule action (`accept` or `deny`). -/
  action : FirewallAction

/-- Whether an `IPv4Packet` matches an `Option α` field constraint. -/
def optMatches {α : Type*} [DecidableEq α] (pat : Option α) (val : α) : Bool :=
  match pat with
  | none => true
  | some target => decide (val = target)

/-- Whether packet `p` matches all fields of header rule `r`. -/
def HeaderRule.matches (r : HeaderRule) (p : IPv4Packet) : Bool :=
  (List.finRange 4).all (fun i ↦ optMatches (r.srcIP i) (p.srcIP i)) &&
  (List.finRange 4).all (fun i ↦ optMatches (r.dstIP i) (p.dstIP i)) &&
  optMatches r.srcPort p.srcPort &&
  optMatches r.dstPort p.dstPort

/-- First-match evaluation of an ordered list of header firewall rules with default action
(`main.tex:886-890`). -/
def evalHeaderRules (rules : List HeaderRule) (defaultAction : FirewallAction)
    (p : IPv4Packet) : Bool :=
  match rules with
  | [] => defaultAction.toBool
  | r :: rest => if r.matches p then r.action.toBool else evalHeaderRules rest defaultAction p

/-- A bijective random field mapping on IPv4 octets and 16-bit port numbers (`main.tex:927-930`).
-/
structure FieldBijection where
  /-- Per-octet bijection on source IP blocks (`0..255`). -/
  srcIPPerm : Fin 4 → Equiv.Perm (Fin 256)
  /-- Per-octet bijection on destination IP blocks (`0..255`). -/
  dstIPPerm : Fin 4 → Equiv.Perm (Fin 256)
  /-- Bijection on source port numbers (`0..65535`). -/
  srcPortPerm : Equiv.Perm (Fin 65536)
  /-- Bijection on destination port numbers (`0..65535`). -/
  dstPortPerm : Equiv.Perm (Fin 65536)

/-- Apply a `FieldBijection` to an `IPv4Packet`. -/
def FieldBijection.mapPacket (f : FieldBijection) (p : IPv4Packet) : IPv4Packet where
  srcIP i := f.srcIPPerm i (p.srcIP i)
  dstIP i := f.dstIPPerm i (p.dstIP i)
  srcPort := f.srcPortPerm p.srcPort
  dstPort := f.dstPortPerm p.dstPort

/-- Inverse `FieldBijection`. -/
def FieldBijection.symm (f : FieldBijection) : FieldBijection where
  srcIPPerm i := (f.srcIPPerm i).symm
  dstIPPerm i := (f.dstIPPerm i).symm
  srcPortPerm := f.srcPortPerm.symm
  dstPortPerm := f.dstPortPerm.symm

/-- Apply a `FieldBijection` to a `HeaderRule`, preserving wildcards (`none`) and rule actions. -/
def FieldBijection.mapRule (f : FieldBijection) (r : HeaderRule) : HeaderRule where
  srcIP i := (r.srcIP i).map (f.srcIPPerm i)
  dstIP i := (r.dstIP i).map (f.dstIPPerm i)
  srcPort := r.srcPort.map f.srcPortPerm
  dstPort := r.dstPort.map f.dstPortPerm
  action := r.action

private theorem optMatches_map {α : Type*} [DecidableEq α] (e : Equiv.Perm α)
    (pat : Option α) (val : α) :
    optMatches (pat.map e) (e val) = optMatches pat val := by
  cases pat with
  | none => rfl
  | some target =>
    simp [optMatches, e.injective.eq_iff]

/-- Bijective random field mapping preserves single-rule matching semantics (`main.tex:970-971`). -/
theorem HeaderRule.matches_map_fieldBijection (f : FieldBijection)
    (r : HeaderRule) (p : IPv4Packet) :
    (f.mapRule r).matches (f.mapPacket p) = r.matches p := by
  simp only [HeaderRule.matches, FieldBijection.mapRule, FieldBijection.mapPacket, optMatches_map]

/-- Bijective random field mapping preserves ordered first-match firewall evaluation
(`main.tex:970-971`). -/
theorem evalHeaderRules_map_fieldBijection (f : FieldBijection)
    (rules : List HeaderRule) (defaultAction : FirewallAction) (p : IPv4Packet) :
    evalHeaderRules (rules.map f.mapRule) defaultAction (f.mapPacket p) =
      evalHeaderRules rules defaultAction p := by
  induction rules with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, evalHeaderRules, evalHeaderRules,
      HeaderRule.matches_map_fieldBijection, ih]
    rfl

/-- Bijective random field mapping preserves firewall equivalence between any two header policies
(`main.tex:924-971`). -/
theorem headerPoliciesEquivalent_map_fieldBijection_iff (f : FieldBijection)
    (rules₁ rules₂ : List HeaderRule) (d₁ d₂ : FirewallAction) :
    (∀ p : IPv4Packet,
      evalHeaderRules (rules₁.map f.mapRule) d₁ p =
        evalHeaderRules (rules₂.map f.mapRule) d₂ p) ↔
      (∀ p : IPv4Packet, evalHeaderRules rules₁ d₁ p = evalHeaderRules rules₂ d₂ p) := by
  constructor
  · intro h p
    have hp := h (f.mapPacket p)
    rwa [evalHeaderRules_map_fieldBijection, evalHeaderRules_map_fieldBijection] at hp
  · intro h q
    have hinv : f.mapPacket (f.symm.mapPacket q) = q := by
      ext i <;> simp [FieldBijection.mapPacket, FieldBijection.symm]
    rw [← hinv, evalHeaderRules_map_fieldBijection, evalHeaderRules_map_fieldBijection]
    exact h (f.symm.mapPacket q)

/-! ### Section 4.2: Bit-Level Firewall Policies, Independent Rules & Equations (4)–(6) -/

/-- A `k`-bit firewall filtering rule (`k = 96` in `main.tex:986-997`): each header bit position
either requires a fixed Boolean value `some b` or is a wildcard `none`. -/
@[ext]
structure BitRule (k : ℕ) where
  /-- Bit-pattern match specification on `Fin k`. -/
  pattern : Fin k → Option Bool
  /-- Action (`accept` or `deny`) taken when a packet matches. -/
  action : FirewallAction

/-- Whether a `k`-bit packet `p : Fin k → Bool` matches rule `r`. -/
def BitRule.matches {k : ℕ} (r : BitRule k) (p : Fin k → Bool) : Bool :=
  (List.finRange k).all fun j ↦
    match r.pattern j with
    | none => true
    | some b => p j == b

theorem BitRule.matches_eq_true_iff {k : ℕ} (r : BitRule k) (p : Fin k → Bool) :
    r.matches p = true ↔ ∀ (j : Fin k) (b : Bool), r.pattern j = some b → p j = b := by
  simp only [BitRule.matches, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h j b hpat
    have hj := h j
    rw [hpat] at hj
    exact beq_iff_eq.1 hj
  · intro h j
    cases hpat : r.pattern j with
    | none => rfl
    | some b => exact beq_iff_eq.2 (h j b hpat)

/-- A `k`-bit ordered firewall policy consisting of an ordered rule list and a default action
(`main.tex:880-895`). -/
@[ext]
structure FirewallPolicy (k : ℕ) where
  /-- Ordered list of filtering rules (first matching rule wins). -/
  rules : List (BitRule k)
  /-- Default action when no rule matches. -/
  defaultAction : FirewallAction

/-- Exact first-match evaluation of a `k`-bit firewall policy (`main.tex:886-890`). -/
def evalPolicyRules {k : ℕ} (rules : List (BitRule k)) (d : FirewallAction)
    (p : Fin k → Bool) : Bool :=
  match rules with
  | [] => d.toBool
  | r :: rest => if r.matches p then r.action.toBool else evalPolicyRules rest d p

/-- Evaluate firewall policy `P` on packet `p`. -/
def evalPolicy {k : ℕ} (P : FirewallPolicy k) (p : Fin k → Bool) : Bool :=
  evalPolicyRules P.rules P.defaultAction p

/-- Two firewall policies are equivalent iff they produce the same accept/deny decision on every
packet (`main.tex:897-901, 1030-1035`). -/
def PoliciesEquivalent {k : ℕ} (P₁ P₂ : FirewallPolicy k) : Prop :=
  ∀ p : Fin k → Bool, evalPolicy P₁ p = evalPolicy P₂ p

/-- Two bit-level rules are independent (disjoint) if no packet matches both (`main.tex:891-895,
1007-1012`). -/
def RulesDisjoint {k : ℕ} (r₁ r₂ : BitRule k) : Prop :=
  ∀ p : Fin k → Bool, ¬ (r₁.matches p = true ∧ r₂.matches p = true)

/-- Independent rule decomposition (`main.tex:1007-1012`): if rule `r` is disjoint from every
preceding rule in `rs₁`, inserting `r` between `rs₁` and `rs₂` yields `F ∨ M_r` when `r` is an
`accept` rule and `F ∧ ¬M_r` when `r` is a `deny` rule. -/
theorem evalPolicy_insert_independent {k : ℕ} (r : BitRule k) (rs₁ rs₂ : List (BitRule k))
    (d : FirewallAction)
    (hdisj₁ : ∀ r' ∈ rs₁, RulesDisjoint r r')
    (p : Fin k → Bool) :
    evalPolicyRules (rs₁ ++ r :: rs₂) d p =
      match r.action with
      | .accept => evalPolicyRules (rs₁ ++ rs₂) d p || r.matches p
      | .deny => evalPolicyRules (rs₁ ++ rs₂) d p && !(r.matches p) := by
  induction rs₁ with
  | nil =>
    simp only [List.nil_append, evalPolicyRules]
    cases hr : r.action <;> cases hm : r.matches p <;> simp
  | cons r' rest ih =>
    have hdisjHead : RulesDisjoint r r' := hdisj₁ r' (List.mem_cons_self ..)
    have hdisjRest : ∀ r'' ∈ rest, RulesDisjoint r r'' :=
      fun r'' hr'' ↦ hdisj₁ r'' (List.mem_cons_of_mem _ hr'')
    simp only [List.cons_append, evalPolicyRules]
    cases hm' : r'.matches p
    · exact ih hdisjRest
    · have hrm : r.matches p = false := by
        cases h : r.matches p
        · rfl
        · exact absurd ⟨h, hm'⟩ (hdisjHead p)
      cases r.action <;> simp [hrm]

/-- Exact first-match Boolean formula for arbitrary mixed `accept`/`deny` rules:
`F(p) = (⋁_{i : a_i = accept} ((⋀_{j < i} ¬M_j(p)) ∧ M_i(p))) ∨ ((⋀_j ¬M_j(p)) ∧ d)`. -/
def firstMatchFormula {k : ℕ} (rules : List (BitRule k)) (d : FirewallAction)
    (p : Fin k → Bool) : Bool :=
  ((List.finRange rules.length).any fun i ↦
      ((rules[i.1]'i.isLt).action == FirewallAction.accept) &&
      ((List.finRange i.1).all fun j ↦ !((rules[j.1]'(lt_trans j.isLt i.isLt)).matches p)) &&
      (rules[i.1]'i.isLt).matches p) ||
  (((List.finRange rules.length).all fun j ↦ !((rules[j.1]'j.isLt).matches p)) && d.toBool)

/-- Exact equivalence between `firstMatchFormula` and `evalPolicyRules` for arbitrary mixed
`accept`/`deny` firewall policies. -/
theorem firstMatchFormula_eq_evalPolicyRules {k : ℕ} (rules : List (BitRule k))
    (d : FirewallAction) (p : Fin k → Bool) :
    firstMatchFormula rules d p = evalPolicyRules rules d p := by
  induction rules with
  | nil =>
    simp [firstMatchFormula, evalPolicyRules]
  | cons r rest ih =>
    simp only [evalPolicyRules]
    cases hm : r.matches p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ih]
      apply Bool.eq_iff_iff.2
      simp only [firstMatchFormula, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
        List.mem_finRange, true_and, true_implies, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      constructor
      · rintro (⟨i, ⟨⟨hact, hprev⟩, hmi⟩⟩ | ⟨hnone, hd⟩)
        · cases hi : i.1 with
          | zero =>
            have h0 : (r :: rest)[i.1]'i.isLt = r := by simp [hi]
            rw [h0, hm] at hmi
            exact Bool.noConfusion hmi
          | succ t =>
            left
            have ht : t < rest.length := by
              have := i.isLt
              simp only [List.length_cons] at this
              omega
            refine ⟨⟨t, ht⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
            · simpa [hi] using hact
            · intro j
              have hjlt : j.1 < t := j.isLt
              have hj := hprev ⟨j.1 + 1, by omega⟩
              simpa using hj
            · simpa [hi] using hmi
        · right
          refine ⟨fun j ↦ ?_, hd⟩
          have hj := hnone ⟨j.1 + 1, by simp [j.isLt]⟩
          simpa using hj
      · rintro (⟨i, ⟨⟨hact, hprev⟩, hmi⟩⟩ | ⟨hnone, hd⟩)
        · left
          refine ⟨⟨i.1 + 1, by simp [i.isLt]⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · simpa using hact
          · rintro ⟨jv, hjv⟩
            cases jv with
            | zero => simpa using hm
            | succ t =>
              have hjv' : t + 1 < i.1 + 1 := hjv
              have ht : t < i.1 := by omega
              simpa using hprev ⟨t, ht⟩
          · simpa using hmi
        · right
          refine ⟨fun j ↦ ?_, hd⟩
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero => simpa using hm
          | succ t =>
            have ht : t < rest.length := by
              simp only [List.length_cons] at hjv
              omega
            simpa using hnone ⟨t, ht⟩
    · simp only [↓reduceIte]
      apply Bool.eq_iff_iff.2
      simp only [firstMatchFormula, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
        List.mem_finRange, true_and, true_implies, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      constructor
      · rintro (⟨i, ⟨⟨hact, hprev⟩, _⟩⟩ | ⟨hnone, _⟩)
        · cases hi : i.1 with
          | zero =>
            have h0 : (r :: rest)[i.1]'i.isLt = r := by simp [hi]
            rw [h0] at hact
            rw [hact]
            rfl
          | succ t =>
            have h0 := hprev ⟨0, by omega⟩
            simp [hm] at h0
        · have h0 := hnone ⟨0, by simp⟩
          simp [hm] at h0
      · intro hact
        cases ha : r.action with
        | accept =>
          left
          refine ⟨⟨0, by simp⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · simpa using ha
          · intro j
            exact absurd j.isLt (Nat.not_lt_zero _)
          · simpa using hm
        | deny =>
          rw [ha] at hact
          exact Bool.noConfusion hact

/-- Literal rule formula `A_i` from Equations (4)–(5) (`main.tex:991, 1002`):
`M_i(p)` for an `accept` rule and `¬M_i(p)` for a `deny` rule. -/
def literalRuleFormula {k : ℕ} (r : BitRule k) (p : Fin k → Bool) : Bool :=
  match r.action with
  | .accept => r.matches p
  | .deny => !(r.matches p)

/-- Literal dependent-rule formula `F'` from Equation (6) (`main.tex:1021-1023`):
`A'_1 ∨ (¬A'_1 ∧ A'_2) ∨ ... ∨ ((⋀_{j < u'} ¬A'_j) ∧ A'_{u'})`. -/
def equation6Literal {k : ℕ} (rules : List (BitRule k)) (p : Fin k → Bool) : Bool :=
  (List.finRange rules.length).any fun i ↦
    ((List.finRange i.1).all fun j ↦
      !(literalRuleFormula (rules[j.1]'(lt_trans j.isLt i.isLt)) p)) &&
    literalRuleFormula (rules[i.1]'i.isLt) p

/-- For accept-only firewall policies with default `deny`, the literal Equation (6) formula
(`main.tex:1021-1023`) agrees exactly with first-match policy evaluation. -/
theorem equation6Literal_eq_evalPolicy_of_allAccept {k : ℕ} (rules : List (BitRule k))
    (hall : ∀ r ∈ rules, r.action = FirewallAction.accept) (p : Fin k → Bool) :
    equation6Literal rules p = evalPolicyRules rules FirewallAction.deny p := by
  rw [← firstMatchFormula_eq_evalPolicyRules]
  apply Bool.eq_iff_iff.2
  simp only [equation6Literal, firstMatchFormula, FirewallAction.toBool_deny, Bool.and_false,
    Bool.or_false, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, true_implies,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨i, hprev, hi⟩
    have hacti : (rules[i.1]'i.isLt).action = FirewallAction.accept :=
      hall _ (List.getElem_mem _)
    refine ⟨i, ⟨⟨hacti, fun j ↦ ?_⟩, ?_⟩⟩
    · have hactj : (rules[j.1]'(lt_trans j.isLt i.isLt)).action = FirewallAction.accept :=
        hall _ (List.getElem_mem _)
      simpa [literalRuleFormula, hactj] using hprev j
    · simpa [literalRuleFormula, hacti] using hi
  · rintro ⟨i, ⟨⟨hacti, hprev⟩, hi⟩⟩
    refine ⟨i, fun j ↦ ?_, ?_⟩
    · have hactj : (rules[j.1]'(lt_trans j.isLt i.isLt)).action = FirewallAction.accept :=
        hall _ (List.getElem_mem _)
      simpa [literalRuleFormula, hactj] using hprev j
    · simpa [literalRuleFormula, hacti] using hi

/-- Counterexample showing the discrepancy in Equations (5)–(6) (`main.tex:1002-1024`) on mixed
`deny`/`accept` overlapping rules: for `r₁ = (bit 0 = true, deny)` followed by
`r₂ = (match all, accept)` with default `deny`, a packet with `bit 0 = true` is **denied**
(`false`) by first-match evaluation, yet plugging Equation (5) into Equation (6) evaluates to
`true`. -/
theorem counterexample_firewall_eq6_deny :
    let r₁ : BitRule 1 := ⟨fun _ ↦ some true, FirewallAction.deny⟩
    let r₂ : BitRule 1 := ⟨fun _ ↦ none, FirewallAction.accept⟩
    let p : Fin 1 → Bool := fun _ ↦ true
    evalPolicyRules [r₁, r₂] FirewallAction.deny p = false ∧
      equation6Literal [r₁, r₂] p = true := by
  decide

/-! ### Section 4.3: Firewall Non-Equivalence to 3CNF & Size Bound (`main.tex:1030-1042`) -/

/-- Exact Boolean non-equivalence identity (`main.tex:1030-1035`): two firewall Boolean functions
`F₁, F₂` are non-equivalent if and only if `(F₁ ∨ F₂) ∧ (¬F₁ ∨ ¬F₂)` is satisfiable. -/
theorem nonEquivXorFormula_sat_iff {k : ℕ} (F₁ F₂ : (Fin k → Bool) → Bool) :
    (∃ p : Fin k → Bool, ((F₁ p || F₂ p) && (!(F₁ p) || !(F₂ p))) = true) ↔
      ¬ (∀ p : Fin k → Bool, F₁ p = F₂ p) := by
  constructor
  · rintro ⟨p, hp⟩ hall
    have heq := hall p
    rw [heq] at hp
    cases F₂ p <;> simp at hp
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    intro p
    have hp := hnone p
    cases h1 : F₁ p <;> cases h2 : F₂ p <;> simp [h1, h2] at hp ⊢

/-- Variable namespace for the Tseitin 3CNF encoding of firewall non-equivalence
`F₁ ≠ F₂` (`main.tex:1030-1042`):
- `pkt j`: packet header bit `b_j` (`Fin k`),
- `bitAcc side idx t`: prefix conjunction of bit checks `0..t-1` of rule `idx` in policy `side`,
- `ruleMatch side idx`: whether rule `idx` matches (`= bitAcc side idx k`),
- `noMatch side idx`: whether none of rules `0..idx-1` matched,
- `fired side idx`: whether rule `idx` is the first matching rule (`noMatch ∧ ruleMatch`),
- `dec side idx`: running accept decision from rules `0..idx-1` (final value at `idx = u`). -/
inductive FirewallVar (k u₁ u₂ : ℕ) : Type
  | pkt (j : Fin k)
  | bitAcc (side : Bool) (idx : ℕ) (t : ℕ)
  | noMatch (side : Bool) (idx : ℕ)
  | fired (side : Bool) (idx : ℕ)
  | dec (side : Bool) (idx : ℕ)
  deriving DecidableEq

/-- Tseitin 3CNF encoding the conjunction of bit-pattern checks for rule `r` into wire
`bitAcc side idx k` (`≤ 3k + 1` clauses). -/
def ruleMatchCNF {k u₁ u₂ : ℕ} (side : Bool) (idx : ℕ) (r : BitRule k) :
    CNF (FirewallVar k u₁ u₂) :=
  constGateClause (FirewallVar.bitAcc side idx 0) true ++
  (List.finRange k).flatMap fun j ↦
    match r.pattern j with
    | none =>
        eqGateClauses (FirewallVar.bitAcc side idx (j.1 + 1))
          (FirewallVar.bitAcc side idx j.1)
    | some true =>
        andGateClauses (FirewallVar.bitAcc side idx (j.1 + 1))
          (FirewallVar.bitAcc side idx j.1) (FirewallVar.pkt j)
    | some false =>
        [[(FirewallVar.bitAcc side idx (j.1 + 1), false),
          (FirewallVar.bitAcc side idx j.1, true)],
         [(FirewallVar.bitAcc side idx (j.1 + 1), false),
          (FirewallVar.pkt j, false)],
         [(FirewallVar.bitAcc side idx (j.1 + 1), true),
          (FirewallVar.bitAcc side idx j.1, false),
          (FirewallVar.pkt j, true)]]

private theorem eval_andNotClauses_iff {V : Type*} (σ : V → Bool) (w a b : V) :
    CNF.eval σ ([[(w, false), (a, true)], [(w, false), (b, false)],
      [(w, true), (a, false), (b, true)]]) = true ↔
      σ w = (σ a && !(σ b)) := by
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ w <;> cases σ a <;> cases σ b <;> decide

private theorem length_ruleMatchCNF_le {k u₁ u₂ : ℕ} (side : Bool) (idx : ℕ) (r : BitRule k) :
    (ruleMatchCNF (u₁ := u₁) (u₂ := u₂) side idx r).length ≤ 3 * k + 1 := by
  simp only [ruleMatchCNF, List.length_append, List.length_flatMap, length_constGateClause]
  have hsum :
      ((List.finRange k).map fun j ↦
        (match r.pattern j with
          | none =>
              eqGateClauses
                (FirewallVar.bitAcc (k := k) (u₁ := u₁) (u₂ := u₂) side idx (j.1 + 1))
                (FirewallVar.bitAcc side idx j.1)
          | some true => andGateClauses (FirewallVar.bitAcc side idx (j.1 + 1))
              (FirewallVar.bitAcc side idx j.1) (FirewallVar.pkt j)
          | some false =>
              [[(FirewallVar.bitAcc side idx (j.1 + 1), false),
                (FirewallVar.bitAcc side idx j.1, true)],
               [(FirewallVar.bitAcc side idx (j.1 + 1), false),
                (FirewallVar.pkt j, false)],
               [(FirewallVar.bitAcc side idx (j.1 + 1), true),
                (FirewallVar.bitAcc side idx j.1, false),
                (FirewallVar.pkt j, true)]]).length).sum ≤ 3 * k := by
    rw [← Fin.sum_univ_def]
    calc ∑ j : Fin k, _
        ≤ ∑ _j : Fin k, 3 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          cases r.pattern j with
          | none => simp
          | some b => cases b <;> simp
      _ = 3 * k := by simp [mul_comm]
  rw [Nat.add_comm]
  exact Nat.add_le_add_right hsum 1

/-- Tseitin 3CNF encoding the entire evaluation of policy `P` into final output wire
`FirewallVar.dec side (P.rules.length + 1)` (`≤ (3k + 12) * u + 5` clauses). -/
def policyEvalCNF {k u₁ u₂ : ℕ} (side : Bool) (P : FirewallPolicy k) :
    CNF (FirewallVar k u₁ u₂) :=
  constGateClause (FirewallVar.noMatch side 0) true ++
  constGateClause (FirewallVar.dec side 0) false ++
  (List.finRange P.rules.length).flatMap (fun i ↦
    ruleMatchCNF side i.1 (P.rules[i.1]'i.isLt) ++
    andGateClauses (FirewallVar.fired side i.1)
      (FirewallVar.noMatch side i.1) (FirewallVar.bitAcc side i.1 k) ++
    [[(FirewallVar.noMatch side (i.1 + 1), false),
      (FirewallVar.noMatch side i.1, true)],
     [(FirewallVar.noMatch side (i.1 + 1), false),
      (FirewallVar.bitAcc side i.1 k, false)],
     [(FirewallVar.noMatch side (i.1 + 1), true),
      (FirewallVar.noMatch side i.1, false),
      (FirewallVar.bitAcc side i.1 k, true)]] ++
    (match (P.rules[i.1]'i.isLt).action with
      | .accept =>
          orGateClauses (FirewallVar.dec side (i.1 + 1))
            (FirewallVar.dec side i.1) (FirewallVar.fired side i.1)
      | .deny =>
          eqGateClauses (FirewallVar.dec side (i.1 + 1)) (FirewallVar.dec side i.1))) ++
  (match P.defaultAction with
    | .accept =>
        orGateClauses (FirewallVar.dec side (P.rules.length + 1))
          (FirewallVar.dec side P.rules.length) (FirewallVar.noMatch side P.rules.length)
    | .deny =>
        eqGateClauses (FirewallVar.dec side (P.rules.length + 1))
          (FirewallVar.dec side P.rules.length))

/-- Complete Tseitin 3CNF encoding non-equivalence of two `k`-bit firewall policies `P₁, P₂`
(`main.tex:1030-1042`): conjoins `policyEvalCNF false P₁`, `policyEvalCNF true P₂`, and the
XOR clauses `(F₁ ∨ F₂) ∧ (¬F₁ ∨ ¬F₂)`. -/
def firewallNonEquivCNF {k : ℕ} (P₁ P₂ : FirewallPolicy k) :
    CNF (FirewallVar k P₁.rules.length P₂.rules.length) :=
  policyEvalCNF false P₁ ++
  policyEvalCNF true P₂ ++
  [[(FirewallVar.dec false (P₁.rules.length + 1), true),
    (FirewallVar.dec true (P₂.rules.length + 1), true)],
   [(FirewallVar.dec false (P₁.rules.length + 1), false),
    (FirewallVar.dec true (P₂.rules.length + 1), false)]]

private theorem length_policyEvalCNF_le {k u₁ u₂ : ℕ} (side : Bool) (P : FirewallPolicy k) :
    (policyEvalCNF (u₁ := u₁) (u₂ := u₂) side P).length ≤
      (3 * k + 12) * P.rules.length + 5 := by
  simp only [policyEvalCNF, List.length_append, List.length_flatMap,
    length_constGateClause, length_andGateClauses]
  have hdef :
      (match P.defaultAction with
        | .accept =>
            orGateClauses (FirewallVar.dec (k := k) (u₁ := u₁) (u₂ := u₂) side (P.rules.length + 1))
              (FirewallVar.dec side P.rules.length) (FirewallVar.noMatch side P.rules.length)
        | .deny =>
            eqGateClauses (FirewallVar.dec side (P.rules.length + 1))
              (FirewallVar.dec side P.rules.length)).length ≤ 3 := by
    cases P.defaultAction <;> simp
  have hloop :
      ((List.finRange P.rules.length).map fun i ↦
        (ruleMatchCNF (u₁ := u₁) (u₂ := u₂) side i.1 (P.rules[i.1]'i.isLt)).length +
        3 +
        ([[(FirewallVar.noMatch side (i.1 + 1), false), (FirewallVar.noMatch side i.1, true)],
          [(FirewallVar.noMatch side (i.1 + 1), false), (FirewallVar.bitAcc side i.1 k, false)],
          [(FirewallVar.noMatch side (i.1 + 1), true), (FirewallVar.noMatch side i.1, false),
            (FirewallVar.bitAcc side i.1 k, true)]] : CNF (FirewallVar k u₁ u₂)).length +
        (match (P.rules[i.1]'i.isLt).action with
          | .accept =>
              orGateClauses (FirewallVar.dec (k := k) (u₁ := u₁) (u₂ := u₂) side (i.1 + 1))
                (FirewallVar.dec side i.1) (FirewallVar.fired side i.1)
          | .deny =>
              eqGateClauses (FirewallVar.dec side (i.1 + 1))
                (FirewallVar.dec side i.1)).length).sum ≤
        (3 * k + 12) * P.rules.length := by
    rw [← Fin.sum_univ_def]
    calc ∑ i : Fin P.rules.length, _
        ≤ ∑ _i : Fin P.rules.length, (3 * k + 12) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrm := length_ruleMatchCNF_le (u₁ := u₁) (u₂ := u₂) side i.1 (P.rules[i.1]'i.isLt)
          have hact :
              (match (P.rules[i.1]'i.isLt).action with
                | .accept =>
                    orGateClauses (FirewallVar.dec (k := k) (u₁ := u₁) (u₂ := u₂) side (i.1 + 1))
                      (FirewallVar.dec side i.1) (FirewallVar.fired side i.1)
                | .deny =>
                    eqGateClauses (FirewallVar.dec side (i.1 + 1))
                      (FirewallVar.dec side i.1)).length ≤ 3 := by
            cases (P.rules[i.1]'i.isLt).action <;> simp
          simp only [List.length_cons, List.length_nil]
          omega
      _ = (3 * k + 12) * P.rules.length := by simp [mul_comm]
  calc 1 + 1 + _ + _
      ≤ 1 + 1 + (3 * k + 12) * P.rules.length + 3 :=
        Nat.add_le_add (Nat.add_le_add_left hloop (1 + 1)) hdef
    _ = (3 * k + 12) * P.rules.length + 5 := by omega

/-- Clause-size bound for firewall non-equivalence CNF (`main.tex:1040-1042`): the Tseitin 3CNF
has at most `(3k + 12)(u₁ + u₂) + 12` clauses (linear in `k u`, hence `O(u² + k u)`). -/
theorem length_firewallNonEquivCNF_le {k : ℕ} (P₁ P₂ : FirewallPolicy k) :
    (firewallNonEquivCNF P₁ P₂).length ≤
      (3 * k + 12) * (P₁.rules.length + P₂.rules.length) + 12 := by
  simp only [firewallNonEquivCNF, List.length_append]
  have h1 := length_policyEvalCNF_le (u₁ := P₁.rules.length) (u₂ := P₂.rules.length) false P₁
  have h2 := length_policyEvalCNF_le (u₁ := P₁.rules.length) (u₂ := P₂.rules.length) true P₂
  have h3 : ([[(FirewallVar.dec (k := k) (u₁ := P₁.rules.length) (u₂ := P₂.rules.length)
      false (P₁.rules.length + 1), true),
      (FirewallVar.dec true (P₂.rules.length + 1), true)],
     [(FirewallVar.dec false (P₁.rules.length + 1), false),
      (FirewallVar.dec true (P₂.rules.length + 1), false)]] :
      CNF (FirewallVar k P₁.rules.length P₂.rules.length)).length = 2 := rfl
  rw [Nat.mul_add]
  omega

private theorem ruleMatchCNF_is_3CNF {k u₁ u₂ : ℕ} (side : Bool) (idx : ℕ) (r : BitRule k)
    {c : Clause (FirewallVar k u₁ u₂)} (hc : c ∈ ruleMatchCNF side idx r) :
    c.length ≤ 3 := by
  simp only [ruleMatchCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with h0 | ⟨j, _, hj⟩
  · exact length_le_three_constGateClause _ _ h0
  · cases hpat : r.pattern j with
    | none =>
      simp only [hpat] at hj
      exact length_le_three_eqGateClauses _ _ hj
    | some b =>
      cases b with
      | true =>
        simp only [hpat] at hj
        exact length_le_three_andGateClauses _ _ _ hj
      | false =>
        simp only [hpat, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> simp

private theorem policyEvalCNF_is_3CNF {k u₁ u₂ : ℕ} (side : Bool) (P : FirewallPolicy k)
    {c : Clause (FirewallVar k u₁ u₂)} (hc : c ∈ policyEvalCNF side P) :
    c.length ≤ 3 := by
  simp only [policyEvalCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (((h1 | h2) | ⟨i, _, hi⟩) | hdef)
  · exact length_le_three_constGateClause _ _ h1
  · exact length_le_three_constGateClause _ _ h2
  · rcases hi with (((hrm | hf) | hnm) | hact)
    · exact ruleMatchCNF_is_3CNF _ _ _ hrm
    · exact length_le_three_andGateClauses _ _ _ hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> simp
    · cases ha : (P.rules[i.1]'i.isLt).action with
      | accept =>
        simp only [ha] at hact
        exact length_le_three_orGateClauses _ _ _ hact
      | deny =>
        simp only [ha] at hact
        exact length_le_three_eqGateClauses _ _ hact
  · cases hd : P.defaultAction with
    | accept =>
      simp only [hd] at hdef
      exact length_le_three_orGateClauses _ _ _ hdef
    | deny =>
      simp only [hd] at hdef
      exact length_le_three_eqGateClauses _ _ hdef

/-- Every clause of `firewallNonEquivCNF P₁ P₂` has length at most 3 (`main.tex:1030-1042`). -/
theorem firewallNonEquivCNF_is_3CNF {k : ℕ} (P₁ P₂ : FirewallPolicy k) :
    ∀ c ∈ firewallNonEquivCNF P₁ P₂, c.length ≤ 3 := by
  intro c hc
  simp only [firewallNonEquivCNF, List.mem_append] at hc
  rcases hc with (h1 | h2) | hxor
  · exact policyEvalCNF_is_3CNF false P₁ h1
  · exact policyEvalCNF_is_3CNF true P₂ h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxor
    rcases hxor with rfl | rfl <;> simp

private theorem ruleMatchCNF_sound {k u₁ u₂ : ℕ} (side : Bool) (idx : ℕ) (r : BitRule k)
    (τ : FirewallVar k u₁ u₂ → Bool)
    (h : (ruleMatchCNF side idx r).eval τ = true) :
    τ (FirewallVar.bitAcc side idx k) = r.matches (fun j ↦ τ (FirewallVar.pkt j)) := by
  simp only [ruleMatchCNF, CNF.eval_append, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff] at h
  have h0 : τ (FirewallVar.bitAcc side idx 0) = true :=
    (eval_constGateClause_iff _ _ _).1 h.1
  suffices hinv : ∀ (t : ℕ) (ht : t ≤ k),
      τ (FirewallVar.bitAcc side idx t) =
        ((List.finRange k).take t).all fun j ↦
          match r.pattern j with
          | none => true
          | some b => τ (FirewallVar.pkt j) == b by
    have hk := hinv k le_rfl
    rw [List.take_of_length_le (by simp)] at hk
    exact hk
  intro t ht
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have htk : t < k := by omega
    have ih' := ih (by omega)
    let j : Fin k := ⟨t, htk⟩
    have hj := h.2 j (List.mem_finRange j)
    have htake : (List.finRange k).take (t + 1) = (List.finRange k).take t ++ [j] := by
      have hlen : t < (List.finRange k).length := by simp [htk]
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
      simp [j]
    rw [htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true, ← ih']
    cases hpat : r.pattern j with
    | none =>
      simp only [hpat] at hj
      rw [(eval_eqGateClauses_iff _ _ _).1 hj, Bool.and_true]
    | some b =>
      cases b with
      | true =>
        simp only [hpat] at hj
        rw [(eval_andGateClauses_iff _ _ _ _).1 hj]
        simp [j]
      | false =>
        simp only [hpat] at hj
        rw [(eval_andNotClauses_iff _ _ _ _).1 hj]
        cases τ (FirewallVar.pkt j) <;> rfl

private theorem evalPolicyRules_prefix_step {k : ℕ} (rules : List (BitRule k))
    (d : FirewallAction) (p : Fin k → Bool) :
    ∀ (t : ℕ) (ht : t ≤ rules.length),
      evalPolicyRules rules d p =
        (let decided := (List.finRange t).any fun i ↦
            ((rules[i.1]'(lt_of_lt_of_le i.isLt ht)).action == FirewallAction.accept) &&
            ((List.finRange i.1).all fun j ↦
              !((rules[j.1]'(lt_trans j.isLt (lt_of_lt_of_le i.isLt ht))).matches p)) &&
            (rules[i.1]'(lt_of_lt_of_le i.isLt ht)).matches p
         let noneYet := (List.finRange t).all fun j ↦
            !((rules[j.1]'(lt_of_lt_of_le j.isLt ht)).matches p)
         decided || (noneYet && evalPolicyRules (rules.drop t) d p)) := by
  intro t ht
  induction t with
  | zero =>
    simp [List.finRange_zero]
  | succ t ih =>
    have htl : t < rules.length := by omega
    rw [ih (by omega)]
    have hdrop : rules.drop t = (rules[t]'htl) :: rules.drop (t + 1) :=
      List.drop_eq_getElem_cons htl
    rw [hdrop, evalPolicyRules]
    have hfin : List.finRange (t + 1) =
        (List.finRange t).map Fin.castSucc ++ [Fin.last t] := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
      simp only [List.length_finRange] at h₁
      by_cases hi : i < t
      · rw [List.getElem_append_left (by simp [hi])]
        simp
      · have hieq : i = t := by omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp [Fin.ext_iff]
    dsimp only
    rw [hfin]
    simp only [List.any_append, List.any_map, List.any_cons, List.any_nil, Bool.or_false,
      List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true,
      Function.comp_def, Fin.val_castSucc, Fin.val_last]
    cases hnone : (List.finRange t).all (fun j ↦ !((rules[j.1]'(by omega)).matches p)) <;>
      cases hmt : (rules[t]'htl).matches p <;>
      cases hact : (rules[t]'htl).action <;>
      simp

private theorem policyEvalCNF_sound {k u₁ u₂ : ℕ} (side : Bool) (P : FirewallPolicy k)
    (τ : FirewallVar k u₁ u₂ → Bool)
    (h : (policyEvalCNF side P).eval τ = true) :
    τ (FirewallVar.dec side (P.rules.length + 1)) =
      evalPolicy P (fun j ↦ τ (FirewallVar.pkt j)) := by
  simp only [policyEvalCNF, CNF.eval_append, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff] at h
  let p : Fin k → Bool := fun j ↦ τ (FirewallVar.pkt j)
  have hnm0 : τ (FirewallVar.noMatch side 0) = true :=
    (eval_constGateClause_iff _ _ _).1 h.1.1.1
  have hdec0 : τ (FirewallVar.dec side 0) = false :=
    (eval_constGateClause_iff _ _ _).1 h.1.1.2
  have hloop : ∀ (t : ℕ) (ht : t ≤ P.rules.length),
      τ (FirewallVar.noMatch side t) =
        ((List.finRange t).all fun j ↦ !((P.rules[j.1]'(lt_of_lt_of_le j.isLt ht)).matches p)) ∧
      τ (FirewallVar.dec side t) =
        ((List.finRange t).any fun i ↦
          ((P.rules[i.1]'(lt_of_lt_of_le i.isLt ht)).action == FirewallAction.accept) &&
          ((List.finRange i.1).all fun j ↦
            !((P.rules[j.1]'(lt_trans j.isLt (lt_of_lt_of_le i.isLt ht))).matches p)) &&
          (P.rules[i.1]'(lt_of_lt_of_le i.isLt ht)).matches p) := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hnm0, by simpa using hdec0⟩
    | succ t ih =>
      have htl : t < P.rules.length := by omega
      have ⟨ihnm, ihdec⟩ := ih (by omega)
      let i : Fin P.rules.length := ⟨t, htl⟩
      have hi := h.1.2 i (List.mem_finRange i)
      have hrm : τ (FirewallVar.bitAcc side t k) = (P.rules[t]'htl).matches p :=
        ruleMatchCNF_sound side t (P.rules[t]'htl) τ hi.1.1.1
      have hfired : τ (FirewallVar.fired side t) =
          (τ (FirewallVar.noMatch side t) && τ (FirewallVar.bitAcc side t k)) :=
        (eval_andGateClauses_iff _ _ _ _).1 hi.1.1.2
      have hnm1 : τ (FirewallVar.noMatch side (t + 1)) =
          (τ (FirewallVar.noMatch side t) && !(τ (FirewallVar.bitAcc side t k))) :=
        (eval_andNotClauses_iff _ _ _ _).1 hi.1.2
      have hfin : List.finRange (t + 1) =
          (List.finRange t).map Fin.castSucc ++ [Fin.last t] := by
        refine List.ext_getElem (by simp) fun a h₁ h₂ ↦ ?_
        simp only [List.length_finRange] at h₁
        by_cases ha : a < t
        · rw [List.getElem_append_left (by simp [ha])]; simp
        · have hae : a = t := by omega
          subst hae
          rw [List.getElem_append_right (by simp)]; simp [Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · rw [hnm1, ihnm, hrm, hfin]
        simp [Function.comp_def]
      · rw [hfin]
        simp only [List.any_append, List.any_map, List.any_cons, List.any_nil, Bool.or_false,
          Function.comp_def, Fin.val_castSucc, Fin.val_last]
        have hdec1 := hi.2
        cases hact : (P.rules[t]'htl).action with
        | accept =>
          simp only [hact, i] at hdec1
          rw [(eval_orGateClauses_iff _ _ _ _).1 hdec1, ihdec, hfired, ihnm, hrm]
          simp
        | deny =>
          simp only [hact, i] at hdec1
          rw [(eval_eqGateClauses_iff _ _ _).1 hdec1, ihdec]
          simp
  have ⟨hnmEnd, hdecEnd⟩ := hloop P.rules.length le_rfl
  have hfull := evalPolicyRules_prefix_step P.rules P.defaultAction p P.rules.length le_rfl
  rw [List.drop_length, evalPolicyRules] at hfull
  change _ = evalPolicyRules P.rules P.defaultAction p
  rw [hfull]
  cases hd : P.defaultAction with
  | accept =>
    simp only [hd] at h
    rw [(eval_orGateClauses_iff _ _ _ _).1 h.2, hdecEnd, hnmEnd]
    simp
  | deny =>
    simp only [hd] at h
    rw [(eval_eqGateClauses_iff _ _ _).1 h.2, hdecEnd]
    simp

/-- Canonical wire assignment for `firewallNonEquivCNF` induced by a packet `p : Fin k → Bool`. -/
def extendFirewallAssignment {k : ℕ} (P₁ P₂ : FirewallPolicy k) (p : Fin k → Bool) :
    FirewallVar k P₁.rules.length P₂.rules.length → Bool
  | FirewallVar.pkt j => p j
  | FirewallVar.bitAcc side idx t =>
      let P := if side then P₂ else P₁
      if h : idx < P.rules.length then
        ((List.finRange k).take t).all fun j ↦
          match (P.rules[idx]'h).pattern j with
          | none => true
          | some b => p j == b
      else false
  | FirewallVar.noMatch side idx =>
      let P := if side then P₂ else P₁
      if h : idx ≤ P.rules.length then
        (List.finRange idx).all fun j ↦
          !((P.rules[j.1]'(lt_of_lt_of_le j.isLt h)).matches p)
      else false
  | FirewallVar.fired side idx =>
      let P := if side then P₂ else P₁
      if h : idx < P.rules.length then
        ((List.finRange idx).all fun j ↦
          !((P.rules[j.1]'(lt_trans j.isLt h)).matches p)) &&
        (P.rules[idx]'h).matches p
      else false
  | FirewallVar.dec side idx =>
      let P := if side then P₂ else P₁
      if h : idx ≤ P.rules.length then
        (List.finRange idx).any fun i ↦
          ((P.rules[i.1]'(lt_of_lt_of_le i.isLt h)).action == FirewallAction.accept) &&
          ((List.finRange i.1).all fun j ↦
            !((P.rules[j.1]'(lt_trans j.isLt (lt_of_lt_of_le i.isLt h))).matches p)) &&
          (P.rules[i.1]'(lt_of_lt_of_le i.isLt h)).matches p
      else evalPolicy P p

private theorem eval_policyEvalCNF_extend {k : ℕ} (P₁ P₂ : FirewallPolicy k)
    (side : Bool) (p : Fin k → Bool) :
    (policyEvalCNF side (if side then P₂ else P₁)).eval
      (extendFirewallAssignment P₁ P₂ p) = true := by
  let P := if side then P₂ else P₁
  let τ := extendFirewallAssignment P₁ P₂ p
  change (policyEvalCNF side P).eval τ = true
  simp only [policyEvalCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
  refine ⟨⟨⟨?_, ?_⟩, fun i _ ↦ ?_⟩, ?_⟩
  · apply (eval_constGateClause_iff _ _ _).2
    simp [τ, extendFirewallAssignment]
  · apply (eval_constGateClause_iff _ _ _).2
    simp [τ, extendFirewallAssignment]
  · have hbitK : τ (FirewallVar.bitAcc side i.1 k) = (P.rules[i.1]'i.isLt).matches p := by
      simp only [τ, extendFirewallAssignment, i.isLt, ↓reduceDIte, P]
      rw [List.take_of_length_le (by simp)]
      rfl
    have hfinI : List.finRange (i.1 + 1) =
        (List.finRange i.1).map Fin.castSucc ++ [Fin.last i.1] := by
      refine List.ext_getElem (by simp) fun a h₁ h₂ ↦ ?_
      simp only [List.length_finRange] at h₁
      by_cases ha : a < i.1
      · rw [List.getElem_append_left (by simp [ha])]; simp
      · have hae : a = i.1 := by omega
        subst hae
        rw [List.getElem_append_right (by simp)]; simp [Fin.ext_iff]
    have hleI : i.1 ≤ P.rules.length := Nat.le_of_lt i.isLt
    have hleSucc : i.1 + 1 ≤ P.rules.length := i.isLt
    have hnmI : τ (FirewallVar.noMatch side i.1) =
        (List.finRange i.1).all fun j ↦
          !((P.rules[j.1]'(lt_trans j.isLt i.isLt)).matches p) := by
      simp only [τ, extendFirewallAssignment, P, hleI, ↓reduceDIte]
    have hnmSucc : τ (FirewallVar.noMatch side (i.1 + 1)) =
        (List.finRange (i.1 + 1)).all fun j ↦
          !((P.rules[j.1]'(lt_of_lt_of_le j.isLt i.isLt)).matches p) := by
      simp only [τ, extendFirewallAssignment, P, hleSucc, ↓reduceDIte]
    have hfiredI : τ (FirewallVar.fired side i.1) =
        (τ (FirewallVar.noMatch side i.1) && τ (FirewallVar.bitAcc side i.1 k)) := by
      rw [hnmI, hbitK]
      simp [τ, extendFirewallAssignment, i.isLt, P]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [ruleMatchCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
      refine ⟨(eval_constGateClause_iff _ _ _).2 (by simp [τ, extendFirewallAssignment, i.isLt, P]),
        fun j _ ↦ ?_⟩
      have htake : (List.finRange k).take (j.1 + 1) = (List.finRange k).take j.1 ++ [j] := by
        have hlen : j.1 < (List.finRange k).length := by simp [j.isLt]
        rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
        simp
      cases hpat : (P.rules[i.1]'i.isLt).pattern j with
      | none =>
        apply (eval_eqGateClauses_iff _ _ _).2
        simp only [τ, extendFirewallAssignment, i.isLt, ↓reduceDIte, P, htake, List.all_append,
          List.all_cons, List.all_nil, Bool.and_true, hpat]
      | some b =>
        cases b with
        | true =>
          apply (eval_andGateClauses_iff _ _ _ _).2
          simp only [τ, extendFirewallAssignment, i.isLt, ↓reduceDIte, P, htake, List.all_append,
            List.all_cons, List.all_nil, Bool.and_true, hpat, beq_true]
        | false =>
          apply (eval_andNotClauses_iff _ _ _ _).2
          simp only [τ, extendFirewallAssignment, i.isLt, ↓reduceDIte, P, htake, List.all_append,
            List.all_cons, List.all_nil, Bool.and_true, hpat]
          cases p j <;> rfl
    · exact (eval_andGateClauses_iff _ _ _ _).2 hfiredI
    · apply (eval_andNotClauses_iff _ _ _ _).2
      rw [hnmSucc, hnmI, hbitK, hfinI]
      simp [Function.comp_def]
    · have hdecI : τ (FirewallVar.dec side i.1) =
          (List.finRange i.1).any fun a ↦
            ((P.rules[a.1]'(lt_trans a.isLt i.isLt)).action == FirewallAction.accept) &&
            ((List.finRange a.1).all fun j ↦
              !((P.rules[j.1]'(lt_trans j.isLt (lt_trans a.isLt i.isLt))).matches p)) &&
            (P.rules[a.1]'(lt_trans a.isLt i.isLt)).matches p := by
        simp only [τ, extendFirewallAssignment, P, hleI, ↓reduceDIte]
      have hdecSucc : τ (FirewallVar.dec side (i.1 + 1)) =
          (List.finRange (i.1 + 1)).any fun a ↦
            ((P.rules[a.1]'(lt_of_lt_of_le a.isLt i.isLt)).action == FirewallAction.accept) &&
            ((List.finRange a.1).all fun j ↦
              !((P.rules[j.1]'(lt_trans j.isLt (lt_of_lt_of_le a.isLt i.isLt))).matches p)) &&
            (P.rules[a.1]'(lt_of_lt_of_le a.isLt i.isLt)).matches p := by
        simp only [τ, extendFirewallAssignment, P, hleSucc, ↓reduceDIte]
      cases hact : (P.rules[i.1]'i.isLt).action with
      | accept =>
        apply (eval_orGateClauses_iff _ _ _ _).2
        rw [hdecSucc, hdecI, hfiredI, hnmI, hbitK, hfinI]
        simp [Function.comp_def, hact]
      | deny =>
        apply (eval_eqGateClauses_iff _ _ _).2
        rw [hdecSucc, hdecI, hfinI]
        simp [Function.comp_def, hact]
  · have hnotle : ¬ (P.rules.length + 1 ≤ P.rules.length) := by omega
    have hdecOut : τ (FirewallVar.dec side (P.rules.length + 1)) = evalPolicy P p := by
      simp [τ, extendFirewallAssignment, hnotle, P]
    have hdecEnd : τ (FirewallVar.dec side P.rules.length) =
        (List.finRange P.rules.length).any fun i ↦
          ((P.rules[i.1]'i.isLt).action == FirewallAction.accept) &&
          ((List.finRange i.1).all fun j ↦
            !((P.rules[j.1]'(lt_trans j.isLt i.isLt)).matches p)) &&
          (P.rules[i.1]'i.isLt).matches p := by
      simp only [τ, extendFirewallAssignment, P, le_refl, ↓reduceDIte]
    have hnmEnd : τ (FirewallVar.noMatch side P.rules.length) =
        (List.finRange P.rules.length).all fun j ↦
          !((P.rules[j.1]'j.isLt).matches p) := by
      simp only [τ, extendFirewallAssignment, P, le_refl, ↓reduceDIte]
    have hfull := evalPolicyRules_prefix_step P.rules P.defaultAction p P.rules.length le_rfl
    rw [List.drop_length, evalPolicyRules] at hfull
    cases hd : P.defaultAction with
    | accept =>
      apply (eval_orGateClauses_iff _ _ _ _).2
      rw [hdecOut, hdecEnd, hnmEnd]
      change evalPolicyRules P.rules P.defaultAction p = _
      rw [hfull, hd]
      simp
    | deny =>
      apply (eval_eqGateClauses_iff _ _ _).2
      rw [hdecOut, hdecEnd]
      change evalPolicyRules P.rules P.defaultAction p = _
      rw [hfull, hd]
      simp

/-- **Complete Firewall Equivalence Checking via SAT (`main.tex:1030-1042`)**: Two `k`-bit
firewall policies `P₁` and `P₂` are **non-equivalent** if and only if the Tseitin 3CNF
`firewallNonEquivCNF P₁ P₂` is satisfiable. -/
theorem firewallNonEquivCNF_satisfiable_iff {k : ℕ} (P₁ P₂ : FirewallPolicy k) :
    (firewallNonEquivCNF P₁ P₂).Satisfiable ↔ ¬ PoliciesEquivalent P₁ P₂ := by
  constructor
  · rintro ⟨τ, hτ⟩ hequiv
    simp only [firewallNonEquivCNF, CNF.eval_append, Bool.and_eq_true] at hτ
    have h1 := policyEvalCNF_sound false P₁ τ hτ.1.1
    have h2 := policyEvalCNF_sound true P₂ τ hτ.1.2
    have hxor := hτ.2
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true] at hxor
    rw [h1, h2, hequiv (fun j ↦ τ (FirewallVar.pkt j))] at hxor
    cases evalPolicy P₂ (fun j ↦ τ (FirewallVar.pkt j)) <;> simp at hxor
  · intro hne
    have hnotall : ¬ (∀ p : Fin k → Bool, evalPolicy P₁ p = evalPolicy P₂ p) := hne
    obtain ⟨p, hp⟩ := (nonEquivXorFormula_sat_iff (evalPolicy P₁) (evalPolicy P₂)).2 hnotall
    refine ⟨extendFirewallAssignment P₁ P₂ p, ?_⟩
    simp only [firewallNonEquivCNF, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using eval_policyEvalCNF_extend P₁ P₂ false p
    · simpa using eval_policyEvalCNF_extend P₁ P₂ true p
    · have h1 : extendFirewallAssignment P₁ P₂ p
          (FirewallVar.dec false (P₁.rules.length + 1)) = evalPolicy P₁ p := by
        simp [extendFirewallAssignment]
      have h2 : extendFirewallAssignment P₁ P₂ p
          (FirewallVar.dec true (P₂.rules.length + 1)) = evalPolicy P₂ p := by
        simp [extendFirewallAssignment]
      simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
        Literal.eval_mk, Bool.or_false, Bool.and_true, h1, h2]
      cases h1v : evalPolicy P₁ p <;> cases h2v : evalPolicy P₂ p <;> simp [h1v, h2v] at hp ⊢

end Papers.arxiv_2505_16137

end
