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

public import Papers.arxiv_2510_14749.TreeUnfolding

/-!
# Infinitary Substitution Chains and Base Case of Lemma 5

This module defines `InfSubstChain` (maximal chains of consecutive `(Subst)` applications in an
infinitary proof), the inductive invariant `LiftedState` for Lemma 5 (`lemm: promega to prd`,
`main.tex:698-782`) of Kenji Saotome and Koji Nakazawa, *Admissibility of Substitution Rule in
Cyclic-Proof Systems* (`arXiv:2510.14749`), and constructs the base case `liftedStateZero` at
depth `0` from `unfoldProof`.

## Main definitions

* `InfSubstChain`: maximal finite chain of consecutive `(Subst)` applications above a node.
* `LiftedState`: bundled inductive invariant at depth `d`.
* `liftedStateZero`: base case `d = 0` constructed from `unfoldProof`.

## Main results

* `InfSubstChain.unique`, `InfSubstChain.seq_eq_chainSubst`, `InfSubstChain.chainSubst_psClosure`.
* `traceStep_cast`: transport lemma for `CyclicSystem.TraceStep` across equal arities/sequents.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w

section TraceCast

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Transport a `TraceStep` across equal arities, rules, conclusions, premises, indices, and
atoms. -/
theorem traceStep_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {r₁ r₂ : S.Rule} (hr : r₁ = r₂)
    {e₁ e₂ : S.Seq} (he : e₁ = e₂)
    {p₁ : Fin n₁ → S.Seq} {p₂ : Fin n₂ → S.Seq} (hp : ∀ i, p₁ i = p₂ (Fin.cast hn i))
    {i₁ : Fin n₁} {i₂ : Fin n₂} (hi : i₁.val = i₂.val)
    {a₁ a₂ b₁ b₂ : S.IndAtom} {prog : Bool} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hts : S.TraceStep r₂ e₂ p₂ i₂ a₂ b₂ prog) :
    S.TraceStep r₁ e₁ p₁ i₁ a₁ b₁ prog := by
  subst hn hr he ha hb
  have hp' : p₁ = p₂ := funext hp
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hp' hi'
  exact hts

end TraceCast

section InfSubstChain

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- A maximal finite chain of `len` consecutive `(Subst)` rules starting at `p` in `P` and
ending at a non-`(Subst)` node `p ++ List.replicate len 0`. -/
structure InfSubstChain (P : InfPreProof S) (p : List ℕ) (hp : P.valid p) where
  /-- Number of consecutive `(Subst)` rules above `p`. -/
  len : ℕ
  /-- Every node along the chain is valid. -/
  valid_at : ∀ j ≤ len, P.valid (p ++ List.replicate j 0)
  /-- Nodes strictly before `len` are `(Subst)` rules. -/
  is_subst : ∀ j (hj : j < len),
    (S.asSubst (P.rule (p ++ List.replicate j 0) (valid_at j (le_of_lt hj)))).isSome
  /-- The top node is not a `(Subst)` rule. -/
  end_non_subst :
    S.asSubst (P.rule (p ++ List.replicate len 0) (valid_at len (le_refl _))) = none

namespace InfSubstChain

/-- Composite substitution from step `k` up to `ch.len` along an `InfSubstChain`. -/
def substFrom {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) (k : ℕ) (_hk : k ≤ ch.len) : Subst L Var :=
  if hlt : k < ch.len then
    let θ_k := (S.asSubst (P.rule (p ++ List.replicate k 0)
      (ch.valid_at k (le_of_lt hlt)))).getD Subst.id
    (ch.substFrom (k + 1) hlt).comp θ_k
  else
    Subst.id
termination_by ch.len - k

theorem substFrom_end {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) : ch.substFrom ch.len (le_refl _) = Subst.id := by
  unfold substFrom
  simp

theorem substFrom_step {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) {k : ℕ} (hlt : k < ch.len) :
    ch.substFrom k (le_of_lt hlt) =
      (ch.substFrom (k + 1) hlt).comp
        ((S.asSubst (P.rule (p ++ List.replicate k 0)
          (ch.valid_at k (le_of_lt hlt)))).getD Subst.id) := by
  conv_lhs => unfold substFrom
  simp only [hlt, ↓reduceDIte]

/-- Total composite substitution of the chain from the top non-`(Subst)` node down to `p`. -/
def chainSubst {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) : Subst L Var :=
  ch.substFrom 0 (Nat.zero_le _)

theorem chainSubst_eq_substFrom {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) : ch.chainSubst = ch.substFrom 0 (Nat.zero_le _) := by
  rfl

theorem chainSubst_eq_id_of_len_zero {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) (h0 : ch.len = 0) : ch.chainSubst = Subst.id := by
  unfold chainSubst substFrom
  simp [h0]

theorem seq_eq_substFrom {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) (k : ℕ) (hk : k ≤ ch.len) :
    P.seq (p ++ List.replicate k 0) (ch.valid_at k hk) =
      S.substSeq (P.seq (p ++ List.replicate ch.len 0) (ch.valid_at ch.len (le_refl _)))
        (ch.substFrom k hk) := by
  have h : ∀ d k (hk : k ≤ ch.len), ch.len - k = d →
      P.seq (p ++ List.replicate k 0) (ch.valid_at k hk) =
        S.substSeq (P.seq (p ++ List.replicate ch.len 0) (ch.valid_at ch.len (le_refl _)))
          (ch.substFrom k hk) := by
    intro d
    induction d with
    | zero =>
      intro k hk hdiff
      have hkeq : k = ch.len := by omega
      subst hkeq
      rw [ch.substFrom_end, S.substSeq_id]
    | succ d ih =>
      intro k hk hdiff
      have hlt : k < ch.len := by omega
      rw [ch.substFrom_step hlt, ← S.substSeq_comp]
      have hih := ih (k + 1) hlt (by omega)
      rcases Option.isSome_iff_exists.mp (ch.is_subst k hlt) with ⟨θ, hθ⟩
      simp only [hθ, Option.getD_some]
      rw [← hih]
      have hval := P.rule_valid (p ++ List.replicate k 0) (ch.valid_at k (le_of_lt hlt))
      rcases (S.validRule_subst_iff hθ).mp hval with ⟨_, hseq⟩
      have hrep : (p ++ List.replicate k 0) ++ [0] = p ++ List.replicate (k + 1) 0 := by
        rw [List.append_assoc, ← List.replicate_succ']
      simpa [hrep] using hseq
  exact h (ch.len - k) k hk rfl

theorem seq_eq_chainSubst {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) :
    P.seq p hp =
      S.substSeq (P.seq (p ++ List.replicate ch.len 0) (ch.valid_at ch.len (le_refl _)))
        ch.chainSubst := by
  have h := ch.seq_eq_substFrom 0 (Nat.zero_le _)
  simpa [chainSubst] using h

theorem substFrom_psClosure {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) {Θ : Set (Subst L Var)} {X : Finset Var}
    (hsub : ∀ q hq θ, S.asSubst (P.rule q hq) = some θ → PSClosure Θ X θ)
    {k : ℕ} (hlt : k < ch.len) :
    PSClosure Θ X (ch.substFrom k (le_of_lt hlt)) := by
  have h : ∀ d k (hlt : k < ch.len), ch.len - k = d →
      PSClosure Θ X (ch.substFrom k (le_of_lt hlt)) := by
    intro d
    induction d with
    | zero => intro k hlt hdiff; omega
    | succ d ih =>
      intro k hlt hdiff
      rw [ch.substFrom_step hlt]
      rcases Option.isSome_iff_exists.mp (ch.is_subst k hlt) with ⟨θ, hθ⟩
      simp only [hθ, Option.getD_some]
      have hθp : PSClosure Θ X θ := hsub _ _ θ hθ
      by_cases hlast : k + 1 = ch.len
      · have heq : ch.substFrom (k + 1) hlt = Subst.id := by
          have : ch.substFrom (k + 1) hlt = ch.substFrom ch.len (le_refl _) := by
            congr 1
          rw [this, ch.substFrom_end]
        rw [heq, Subst.id_comp]
        exact hθp
      · exact .comp (ih (k + 1) (by omega) (by omega)) hθp
  exact h (ch.len - k) k hlt rfl

theorem chainSubst_psClosure {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) {Θ : Set (Subst L Var)} {X : Finset Var}
    (hsub : ∀ q hq θ, S.asSubst (P.rule q hq) = some θ → PSClosure Θ X θ)
    (hpos : 0 < ch.len) : PSClosure Θ X ch.chainSubst :=
  ch.substFrom_psClosure hsub hpos

theorem unique {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch₁ ch₂ : InfSubstChain P p hp) :
    ch₁.len = ch₂.len ∧ ch₁.chainSubst = ch₂.chainSubst := by
  have hlen : ch₁.len = ch₂.len := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := ch₁.end_non_subst
      have h2 := ch₂.is_subst ch₁.len hlt
      rw [h1] at h2; simp at h2
    · have h1 := ch₁.is_subst ch₂.len hgt
      have h2 := ch₂.end_non_subst
      rw [h2] at h1; simp at h1
  refine ⟨hlen, ?_⟩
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
      have : ch₂.substFrom ch₁.len h₂ = ch₂.substFrom ch₂.len (le_refl _) := by congr 1
      rw [this, ch₂.substFrom_end]
    | succ d ih =>
      intro k h₁ h₂ hdiff
      have hlt₁ : k < ch₁.len := by omega
      have hlt₂ : k < ch₂.len := by omega
      rw [ch₁.substFrom_step hlt₁, ch₂.substFrom_step hlt₂, ih (k + 1) hlt₁ hlt₂ (by omega)]
  exact h ch₁.len 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.sub_zero _)

/-- Shift an `InfSubstChain` forward by 1 step when `len > 0`. -/
def tail {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) (hpos : 0 < ch.len) :
    InfSubstChain P (p ++ [0]) (by have := ch.valid_at 1 hpos; simpa using this) where
  len := ch.len - 1
  valid_at j hj := by
    have hrep : (p ++ [0]) ++ List.replicate j 0 = p ++ List.replicate (j + 1) 0 := by
      rw [List.append_assoc]; rfl
    rw [hrep]
    exact ch.valid_at (j + 1) (by omega)
  is_subst j hj := by
    have hrep : (p ++ [0]) ++ List.replicate j 0 = p ++ List.replicate (j + 1) 0 := by
      rw [List.append_assoc]; rfl
    have h := ch.is_subst (j + 1) (by omega)
    simpa [hrep] using h
  end_non_subst := by
    have hrep : (p ++ [0]) ++ List.replicate (ch.len - 1) 0 = p ++ List.replicate ch.len 0 := by
      rw [List.append_assoc]
      have : [0] ++ List.replicate (ch.len - 1) 0 = List.replicate (ch.len - 1 + 1) 0 := rfl
      rw [this, Nat.sub_add_cancel hpos]
    have h := ch.end_non_subst
    simpa [hrep] using h

@[simp]
theorem tail_len {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) (hpos : 0 < ch.len) : (ch.tail hpos).len = ch.len - 1 := by
  rfl

theorem chainSubst_eq_tail_comp {P : InfPreProof S} {p : List ℕ} {hp : P.valid p}
    (ch : InfSubstChain P p hp) (hpos : 0 < ch.len) {θ : Subst L Var}
    (hθ : S.asSubst (P.rule p hp) = some θ) :
    ch.chainSubst = (ch.tail hpos).chainSubst.comp θ := by
  have h0 : ch.chainSubst = (ch.substFrom 1 hpos).comp θ := by
    unfold chainSubst
    rw [ch.substFrom_step hpos]
    have hrule : S.asSubst (P.rule (p ++ List.replicate 0 0) (ch.valid_at 0 (Nat.zero_le _))) =
        some θ := by simpa using hθ
    simp only [hrule, Option.getD_some]
  rw [h0]
  congr 1
  have h : ∀ d k (hk : k ≤ ch.len - 1), (ch.len - 1) - k = d →
      ch.substFrom (k + 1) (by omega) = (ch.tail hpos).substFrom k hk := by
    intro d
    induction d with
    | zero =>
      intro k hk hdiff
      have hk' : k = ch.len - 1 := by omega
      subst hk'
      have h1 : ch.substFrom (ch.len - 1 + 1) (by omega) = ch.substFrom ch.len (le_refl _) := by
        congr 1; omega
      rw [h1, ch.substFrom_end]
      change Subst.id = (ch.tail hpos).substFrom (ch.tail hpos).len (le_refl _)
      rw [(ch.tail hpos).substFrom_end]
    | succ d ih =>
      intro k hk hdiff
      have hlt_t : k < (ch.tail hpos).len := by dsimp [tail]; omega
      have hlt_c : k + 1 < ch.len := by omega
      rw [ch.substFrom_step hlt_c, (ch.tail hpos).substFrom_step hlt_t]
      rw [ih (k + 1) (by omega) (by omega)]
      congr 1
      have hrep : (p ++ [0]) ++ List.replicate k 0 = p ++ List.replicate (k + 1) 0 := by
        rw [List.append_assoc]; rfl
      simp only [hrep]
  exact h (ch.len - 1) 0 (Nat.zero_le _) (Nat.sub_zero _)

end InfSubstChain

/-- Extract the canonical `InfSubstChain` at any valid node of an `InfProof`. -/
noncomputable def InfProof.getInfSubstChain (P : InfProof S) (p : List ℕ) (hp : P.pre.valid p) :
    InfSubstChain P.pre p hp :=
  let hex := P.exists_non_subst_above p hp
  let k := Classical.choose hex
  have hk := Classical.choose_spec hex
  have hvalid : ∀ j ≤ k, P.pre.valid (p ++ List.replicate j 0) := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (hk.2.1 j hlt).1
    · exact hk.1
  { len := k
    valid_at := hvalid
    is_subst := fun j hj => (hk.2.1 j hj).2
    end_non_subst := hk.2.2 }

end InfSubstChain

/-! ### Bundled Inductive Invariant (`LiftedState`) and Base Case `d = 0` -/

section LiftedStateBase

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Bundled state constructed at depth `d` in the proof of Lemma 5 (`lemm: promega to prd`). -/
structure LiftedState (P : CyclicProof S) (d : ℕ) where
  /-- Infinitary proof `Pr_d^ω`. -/
  inf : InfProof S
  /-- Same conclusion sequent as `P`. -/
  concl_eq : inf.pre.conclusion = P.pre.conclusion
  /-- No `(Subst)` rules at depth `< d`. -/
  no_subst : inf.pre.NoSubstBelow d
  /-- Free variables are contained in `FV(P)`. -/
  fv_sub : ∀ p hp, S.fv (inf.pre.seq p hp) ⊆ P.pre.fv
  /-- Every `(Subst)` rule uses a substitution in `PSClosure Θ(P) FV(P)`. -/
  subst_sub : ∀ p hp θ, S.asSubst (inf.pre.rule p hp) = some θ →
    PSClosure P.pre.prsubst P.pre.fv θ
  /-- Correspondence map `f_d^ω : Ent(Pr_d^ω) → Ent(P) ∪ {ε}` (`none` represents `ε`). -/
  f : ∀ p, inf.pre.valid p → Option (List ℕ)
  /-- Tracked substitution `σ_d` such that `seq p = (P.seq u)[σ_d p]`. -/
  σ : ∀ p, inf.pre.valid p → Subst L Var
  /-- Root maps to the root of `P`. -/
  f_root : f [] inf.pre.valid_root = some []
  /-- `f_d^ω(e) = ε` iff `e` is a premise of `(Subst)`. -/
  f_none_iff : ∀ p hp, f p hp = none ↔ inf.pre.IsSubstPremise p
  /-- Every non-`ε` value of `f_d^ω` is a non-bud node in `P.nodes`. -/
  f_mem : ∀ p hp u, f p hp = some u → u ∈ P.pre.nodes ∧ P.pre.companion u = none
  /-- Tracked substitution lies in `PSClosure Θ(P) FV(P)` (or is `Subst.id` when `Θ(P) = ∅`). -/
  σ_mem : ∀ p hp u, f p hp = some u →
    (σ p hp = Subst.id ∧ P.pre.prsubst = ∅) ∨ PSClosure P.pre.prsubst P.pre.fv (σ p hp)
  /-- Sequent equality `e = f_d^ω(e)[σ_d(e)]`. -/
  seq_eq : ∀ p hp u, f p hp = some u → inf.pre.seq p hp = S.substSeq (P.pre.seq u) (σ p hp)
  /-- Bullet 4 of Lemma 5: rule-kind, arity, premise `f`-values, and trace preservation. -/
  rule_corr : ∀ p hp u (hf : f p hp = some u),
    let chI := inf.getInfSubstChain p hp
    let top := p ++ List.replicate chI.len 0
    let htop := chI.valid_at chI.len (le_refl _)
    let chP := P.getSubstBudChain u (f_mem p hp u hf).1
    let v := chP.nodes (Fin.last chP.len)
    S.ruleKind (inf.pre.rule top htop) = S.ruleKind (P.pre.rule v) ∧
    ∃ har : inf.pre.arity top htop = P.pre.arity v,
      (∀ j : Fin (inf.pre.arity top htop),
        f (top ++ [j.val]) ((inf.pre.valid_child top htop j.val).2 j.isLt) =
          some (P.pre.resolveBud (v ++ [j.val]))) ∧
      (∀ j : Fin (inf.pre.arity top htop), ∀ a_u a_v b_j prog,
        a_u ∈ S.antAtoms (P.pre.seq u) →
        a_u = S.substAtom a_v (chP.substFrom 0 (Nat.zero_le _)) →
        S.TraceStep (P.pre.rule v) (P.pre.seq v) (P.pre.prems v)
          (Fin.cast har j) a_v b_j prog →
        ∃ a_top,
          S.substAtom a_top chI.chainSubst = S.substAtom a_u (σ p hp) ∧
          S.TraceStep (inf.pre.rule top htop) (inf.pre.seq top htop) (inf.pre.prems top htop) j
            a_top (S.substAtom b_j (σ (top ++ [j.val])
              ((inf.pre.valid_child top htop j.val).2 j.isLt))) prog)

/-- Helper matching `InfSubstChain` in `unfoldProof P` with `SubstBudChain` in `P`. -/
private theorem substBudChain_cast_len {pre : CyclicPreProof S} {u v : List ℕ} (h : u = v)
    (ch : CyclicProof.SubstBudChain pre u) : (h ▸ ch).len = ch.len := by subst h; rfl

private theorem substBudChain_cast_nodes {pre : CyclicPreProof S} {u v : List ℕ} (h : u = v)
    (ch : CyclicProof.SubstBudChain pre u) (k : ℕ) (hk : k ≤ ch.len) :
    (h ▸ ch).nodes ⟨k, by rw [substBudChain_cast_len h ch]; omega⟩ = ch.nodes ⟨k, by omega⟩ := by
  subst h; rfl

private theorem substBudChain_cast_substFrom {pre : CyclicPreProof S} {u v : List ℕ} (h : u = v)
    (ch : CyclicProof.SubstBudChain pre u) :
    (h ▸ ch).substFrom 0 (Nat.zero_le _) = ch.substFrom 0 (Nat.zero_le _) := by
  subst h; rfl

private theorem unfold_substChain_corr (P : CyclicProof S) (p : List ℕ)
    (hp : (unfoldProof P).pre.valid p) :
    let chI := (unfoldProof P).getInfSubstChain p hp
    let top := p ++ List.replicate chI.len 0
    let htop := chI.valid_at chI.len (le_refl _)
    let u := unfoldMap P.pre p hp
    let chP := P.getSubstBudChain u (unfoldMap_spec P.pre p hp).2.1
    unfoldMap P.pre top htop = chP.nodes (Fin.last chP.len) ∧
    chI.chainSubst = chP.substFrom 0 (Nat.zero_le _) := by
  intro chI top htop u chP
  suffices h : ∀ n (p : List ℕ) (hp : (unfoldProof P).pre.valid p),
      let u := unfoldMap P.pre p hp
      let chP := P.getSubstBudChain u (unfoldMap_spec P.pre p hp).2.1
      chP.len = n →
      let chI := (unfoldProof P).getInfSubstChain p hp
      unfoldMap P.pre (p ++ List.replicate chI.len 0) (chI.valid_at chI.len (le_refl _)) =
        chP.nodes (Fin.last chP.len) ∧
      chI.chainSubst = chP.substFrom 0 (Nat.zero_le _) from
    h chP.len p hp rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp u chP hlen chI
    have hu_spec := unfoldMap_spec P.pre p hp
    cases hsub : S.asSubst (P.pre.rule u) with
    | none =>
      have hP0 : chP.len = 0 := by
        let ch0 : CyclicProof.SubstBudChain P.pre u :=
          { len := 0
            nodes := fun _ => u
            start_eq := rfl
            mem := fun _ => hu_spec.2.1
            step := fun i => Fin.elim0 i
            end_none := CyclicProof.nextSubstBud_of_none P.pre hu_spec.2.2 hsub }
        exact (CyclicProof.SubstBudChain.unique chP ch0).1
      have hI0 : chI.len = 0 := by
        let ch0 : InfSubstChain (unfoldProof P).pre p hp :=
          { len := 0
            valid_at := fun j hj => by
              have : j = 0 := Nat.eq_zero_of_le_zero hj
              subst this; simpa using hp
            is_subst := fun j hj => absurd hj (Nat.not_lt_zero j)
            end_non_subst := by simpa [unfoldPreProof_rule] using hsub }
        exact (InfSubstChain.unique chI ch0).1
      have hendP : chP.nodes (Fin.last chP.len) = u := by
        have : Fin.last chP.len = (0 : Fin (chP.len + 1)) := Fin.ext (by simp [hP0])
        rw [this, chP.start_eq]
      constructor
      · simp only [hI0, List.replicate_zero, List.append_nil, hendP]; rfl
      · rw [chI.chainSubst_eq_id_of_len_zero hI0]
        have : chP.substFrom 0 (Nat.zero_le _) = chP.substFrom chP.len (le_refl _) := by
          congr 1; omega
        rw [this, chP.substFrom_end]
    | some θ =>
      have hrule_p : S.asSubst ((unfoldProof P).pre.rule p hp) = some θ := hsub
      have hIpos : 0 < chI.len := by
        by_contra h0
        have hI0 : chI.len = 0 := by omega
        have hns := chI.end_non_subst
        simp only [hI0, List.replicate_zero, List.append_nil] at hns
        rw [hrule_p] at hns; cases hns
      have hPpos : 0 < chP.len := by
        by_contra h0
        have hP0 : chP.len = 0 := by omega
        have hend := chP.end_none
        have hlast0 : chP.nodes (Fin.last chP.len) = u := by
          have : Fin.last chP.len = (0 : Fin (chP.len + 1)) := Fin.ext (by simp [hP0])
          rw [this, chP.start_eq]
        rw [hlast0, CyclicProof.nextSubstBud_of_subst P.pre hu_spec.2.2 hsub] at hend
        cases hend
      have hval := P.pre.rule_valid u hu_spec.2.1 hu_spec.2.2
      rcases (S.validRule_subst_iff hsub).mp hval with ⟨har, _⟩
      have hp0 : (unfoldProof P).pre.valid (p ++ [0]) :=
        ((unfoldProof P).pre.valid_child p hp 0).2 (by change 0 < P.pre.arity u; omega)
      have hu' : unfoldMap P.pre (p ++ [0]) hp0 = P.pre.resolveBud (u ++ [0]) :=
        unfoldMapVal_child P.pre p hp 0 (by change 0 < P.pre.arity u; omega) hp0
      have hstep0 : chP.nodes ⟨1, Nat.succ_lt_succ hPpos⟩ = u ++ [0] := by
        have hs0 := chP.step ⟨0, hPpos⟩
        have h0eq : chP.nodes (⟨0, hPpos⟩ : Fin chP.len).castSucc = u := chP.start_eq
        rw [h0eq, CyclicProof.nextSubstBud_of_subst P.pre hu_spec.2.2 hsub] at hs0
        exact (Option.some.inj hs0).symm
      cases hcomp : P.pre.companion (u ++ [0]) with
      | none =>
        have hu'_eq : unfoldMap P.pre (p ++ [0]) hp0 = u ++ [0] := by
          rw [hu', P.pre.resolveBud_of_none hcomp]
        let chP_tail : CyclicProof.SubstBudChain P.pre (u ++ [0]) :=
          { len := chP.len - 1
            nodes := fun k => chP.nodes ⟨k.val + 1, by omega⟩
            start_eq := hstep0
            mem := fun k => chP.mem ⟨k.val + 1, by omega⟩
            step := fun k => by
              have hs := chP.step ⟨k.val + 1, by omega⟩
              simpa [Fin.castSucc_mk, Fin.succ_mk] using hs
            end_none := by
              have he := chP.end_none
              have : (⟨(chP.len - 1) + 1, by omega⟩ : Fin (chP.len + 1)) = Fin.last chP.len :=
                Fin.ext (by dsimp; omega)
              simpa [Fin.last, this] using he }
        let chP' := P.getSubstBudChain (unfoldMap P.pre (p ++ [0]) hp0)
          (unfoldMap_spec P.pre (p ++ [0]) hp0).2.1
        have hchP'_eq : chP'.len = chP.len - 1 := by
          have h1 := (CyclicProof.SubstBudChain.unique (hu'_eq ▸ chP') chP_tail).1
          have h2 : (hu'_eq ▸ chP').len = chP'.len := substBudChain_cast_len hu'_eq chP'
          exact h2.symm.trans h1
        have hih := ih (chP'.len) (by omega) (p ++ [0]) hp0 rfl
        let chI' := (unfoldProof P).getInfSubstChain (p ++ [0]) hp0
        have htail_uniq := InfSubstChain.unique (chI.tail hIpos) chI'
        have htop_eq : p ++ List.replicate chI.len 0 = (p ++ [0]) ++ List.replicate chI'.len 0 := by
          rw [List.append_assoc]
          have : [0] ++ List.replicate chI'.len 0 = List.replicate (chI'.len + 1) 0 := rfl
          rw [this, ← htail_uniq.1]
          dsimp [InfSubstChain.tail]; rw [Nat.sub_add_cancel hIpos]
        constructor
        · have hmap_eq : unfoldMap P.pre (p ++ List.replicate chI.len 0)
              (chI.valid_at chI.len (le_refl _)) =
              unfoldMap P.pre ((p ++ [0]) ++ List.replicate chI'.len 0)
                (chI'.valid_at chI'.len (le_refl _)) := by simp only [htop_eq]
          rw [hmap_eq, hih.1]
          have huniq := CyclicProof.SubstBudChain.unique (hu'_eq ▸ chP') chP_tail
          have hlen_cast : (hu'_eq ▸ chP').len = chP'.len := substBudChain_cast_len hu'_eq chP'
          have hnode := huniq.2 chP'.len (by rw [hlen_cast]) (by dsimp [chP_tail]; omega)
          have hlast_eq : chP_tail.nodes ⟨chP'.len, by dsimp [chP_tail]; omega⟩ =
              chP.nodes (Fin.last chP.len) := by
            dsimp [chP_tail]; congr 1; apply Fin.ext; dsimp; omega
          have hcast := substBudChain_cast_nodes hu'_eq chP' chP'.len (le_refl _)
          exact hcast.symm.trans (hnode.trans hlast_eq)
        · rw [chI.chainSubst_eq_tail_comp hIpos hrule_p, htail_uniq.2, hih.2]
          rw [chP.substFrom_step hPpos]
          have h0eq : chP.nodes ⟨0, by omega⟩ = u := chP.start_eq
          rw [h0eq, hu_spec.2.2, hsub]
          simp only [Option.getD_some]
          congr 1
          have hsub_eq := CyclicProof.SubstBudChain.substFrom_eq_of_eq (hu'_eq ▸ chP') chP_tail
          have hcast := substBudChain_cast_substFrom hu'_eq chP'
          rw [← hcast, hsub_eq]
          have hgo : ∀ d k (hk : k ≤ chP_tail.len), chP_tail.len - k = d →
              chP_tail.substFrom k hk =
                chP.substFrom (k + 1) (by dsimp [chP_tail] at hk; omega) := by
            intro d
            induction d with
            | zero =>
              intro k hk hdiff
              have hk' : k = chP_tail.len := by omega
              subst hk'
              rw [chP_tail.substFrom_end]
              have h1 : chP.substFrom (chP_tail.len + 1) (by dsimp [chP_tail]; omega) =
                  chP.substFrom chP.len (le_refl _) := by congr 1; dsimp [chP_tail]; omega
              rw [h1, chP.substFrom_end]
            | succ d ihd =>
              intro k hk hdiff
              have hlt1 : k < chP_tail.len := by omega
              have hlt2 : k + 1 < chP.len := by dsimp [chP_tail] at hlt1; omega
              rw [chP_tail.substFrom_step hlt1, chP.substFrom_step hlt2]
              rw [ihd (k + 1) hlt1 (by omega)]
          exact hgo chP_tail.len 0 (Nat.zero_le _) (Nat.sub_zero _)
      | some c =>
        have hu'_eq : unfoldMap P.pre (p ++ [0]) hp0 = c := by
          rw [hu', P.pre.resolveBud_of_some hcomp]
        have hPge2 : 2 ≤ chP.len := by
          by_contra hlt2
          have hP1 : chP.len = 1 := by omega
          have hend := chP.end_none
          have hlast1 : chP.nodes (Fin.last chP.len) = u ++ [0] := by
            have : Fin.last chP.len = ⟨1, by omega⟩ := Fin.ext (by simp [hP1])
            rw [this, hstep0]
          rw [hlast1, CyclicProof.nextSubstBud_of_bud P.pre hcomp] at hend
          cases hend
        have hstep1 : chP.nodes ⟨2, by omega⟩ = c := by
          have hs1 := chP.step ⟨1, by omega⟩
          have h1eq : chP.nodes (⟨1, by omega⟩ : Fin chP.len).castSucc = u ++ [0] := hstep0
          rw [h1eq, CyclicProof.nextSubstBud_of_bud P.pre hcomp] at hs1
          exact (Option.some.inj hs1).symm
        let chP_tail : CyclicProof.SubstBudChain P.pre c :=
          { len := chP.len - 2
            nodes := fun k => chP.nodes ⟨k.val + 2, by omega⟩
            start_eq := hstep1
            mem := fun k => chP.mem ⟨k.val + 2, by omega⟩
            step := fun k => by
              have hs := chP.step ⟨k.val + 2, by omega⟩
              simpa [Fin.castSucc_mk, Fin.succ_mk] using hs
            end_none := by
              have he := chP.end_none
              have : (⟨(chP.len - 2) + 2, by omega⟩ : Fin (chP.len + 1)) = Fin.last chP.len :=
                Fin.ext (by dsimp; omega)
              simpa [Fin.last, this] using he }
        let chP' := P.getSubstBudChain (unfoldMap P.pre (p ++ [0]) hp0)
          (unfoldMap_spec P.pre (p ++ [0]) hp0).2.1
        have hchP'_eq : chP'.len = chP.len - 2 := by
          have h1 := (CyclicProof.SubstBudChain.unique (hu'_eq ▸ chP') chP_tail).1
          have h2 : (hu'_eq ▸ chP').len = chP'.len := substBudChain_cast_len hu'_eq chP'
          exact h2.symm.trans h1
        have hih := ih (chP'.len) (by omega) (p ++ [0]) hp0 rfl
        let chI' := (unfoldProof P).getInfSubstChain (p ++ [0]) hp0
        have htail_uniq := InfSubstChain.unique (chI.tail hIpos) chI'
        have htop_eq : p ++ List.replicate chI.len 0 = (p ++ [0]) ++ List.replicate chI'.len 0 := by
          rw [List.append_assoc]
          have : [0] ++ List.replicate chI'.len 0 = List.replicate (chI'.len + 1) 0 := rfl
          rw [this, ← htail_uniq.1]
          dsimp [InfSubstChain.tail]; rw [Nat.sub_add_cancel hIpos]
        constructor
        · have hmap_eq : unfoldMap P.pre (p ++ List.replicate chI.len 0)
              (chI.valid_at chI.len (le_refl _)) =
              unfoldMap P.pre ((p ++ [0]) ++ List.replicate chI'.len 0)
                (chI'.valid_at chI'.len (le_refl _)) := by simp only [htop_eq]
          rw [hmap_eq, hih.1]
          have huniq := CyclicProof.SubstBudChain.unique (hu'_eq ▸ chP') chP_tail
          have hlen_cast : (hu'_eq ▸ chP').len = chP'.len := substBudChain_cast_len hu'_eq chP'
          have hnode := huniq.2 chP'.len (by rw [hlen_cast]) (by dsimp [chP_tail]; omega)
          have hlast_eq : chP_tail.nodes ⟨chP'.len, by dsimp [chP_tail]; omega⟩ =
              chP.nodes (Fin.last chP.len) := by
            dsimp [chP_tail]; congr 1; apply Fin.ext; dsimp; omega
          have hcast := substBudChain_cast_nodes hu'_eq chP' chP'.len (le_refl _)
          exact hcast.symm.trans (hnode.trans hlast_eq)
        · rw [chI.chainSubst_eq_tail_comp hIpos hrule_p, htail_uniq.2, hih.2]
          rw [chP.substFrom_step hPpos, chP.substFrom_step (k := 1) (by omega)]
          have h0eq : chP.nodes ⟨0, by omega⟩ = u := chP.start_eq
          rw [h0eq, hu_spec.2.2, hsub, hstep0, hcomp]
          simp only [Option.getD_some, Subst.comp_id]
          congr 1
          have hsub_eq := CyclicProof.SubstBudChain.substFrom_eq_of_eq (hu'_eq ▸ chP') chP_tail
          have hcast := substBudChain_cast_substFrom hu'_eq chP'
          rw [← hcast, hsub_eq]
          have hgo : ∀ d k (hk : k ≤ chP_tail.len), chP_tail.len - k = d →
              chP_tail.substFrom k hk =
                chP.substFrom (k + 2) (by dsimp [chP_tail] at hk; omega) := by
            intro d
            induction d with
            | zero =>
              intro k hk hdiff
              have hk' : k = chP_tail.len := by omega
              subst hk'
              rw [chP_tail.substFrom_end]
              have h1 : chP.substFrom (chP_tail.len + 2) (by dsimp [chP_tail]; omega) =
                  chP.substFrom chP.len (le_refl _) := by congr 1; dsimp [chP_tail]; omega
              rw [h1, chP.substFrom_end]
            | succ d ihd =>
              intro k hk hdiff
              have hlt1 : k < chP_tail.len := by omega
              have hlt2 : k + 2 < chP.len := by dsimp [chP_tail] at hlt1; omega
              rw [chP_tail.substFrom_step hlt1, chP.substFrom_step hlt2]
              rw [ihd (k + 1) hlt1 (by omega)]
          exact hgo chP_tail.len 0 (Nat.zero_le _) (Nat.sub_zero _)

/-- Substitution used at depth `0`: a `PSClosure` element fixing `FV(P)` when `Θ(P)` is nonempty,
and `Subst.id` when `Θ(P) = ∅`. -/
private noncomputable def zeroSubst (P : CyclicProof S) : Subst L Var := by
  classical
  exact if h : P.pre.prsubst.Nonempty then
    Classical.choose (exists_psClosure_id_on (X := P.pre.fv) h)
  else
    Subst.id

private theorem zeroSubst_id_on (P : CyclicProof S) :
    ∀ x ∈ P.pre.fv, zeroSubst P x = .var x := by
  intro x hx
  classical
  unfold zeroSubst
  split_ifs with h
  · exact (Classical.choose_spec (exists_psClosure_id_on (X := P.pre.fv) h)).2 x hx
  · exact Subst.id_apply x

private theorem zeroSubst_mem (P : CyclicProof S) :
    (zeroSubst P = Subst.id ∧ P.pre.prsubst = ∅) ∨
      PSClosure P.pre.prsubst P.pre.fv (zeroSubst P) := by
  classical
  unfold zeroSubst
  split_ifs with h
  · exact Or.inr (Classical.choose_spec (exists_psClosure_id_on (X := P.pre.fv) h)).1
  · exact Or.inl ⟨rfl, Set.not_nonempty_iff_eq_empty.mp h⟩

private theorem unfoldMap_root_eq (P : CyclicProof S) :
    unfoldMap P.pre [] (unfoldProof P).pre.valid_root = [] := by
  have hrt : (unfoldNode P.pre []).isSome := (unfoldProof P).pre.valid_root
  exact Option.some.inj ((unfoldMapVal_eq P.pre [] hrt).symm.trans (unfoldNode_nil P.pre))

/-- Base case `d = 0` of Lemma 5: construct `LiftedState P 0` from `unfoldProof P`. -/
noncomputable def liftedStateZero (P : CyclicProof S) : LiftedState P 0 where
  inf := unfoldProof P
  concl_eq := by
    rw [InfPreProof.conclusion_eq, CyclicPreProof.conclusion_eq]
    change P.pre.seq (unfoldMap P.pre [] (unfoldProof P).pre.valid_root) = P.pre.seq []
    rw [unfoldMap_root_eq]
  no_subst := (InfPreProof.noSubstBelow_iff _ _).mpr fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)
  fv_sub p hp x hx := by
    rw [CyclicPreProof.mem_fv_iff]
    exact ⟨unfoldMap P.pre p hp, (unfoldMap_spec P.pre p hp).2.1, hx⟩
  subst_sub p hp θ hsub := by
    apply PSClosure.base
    rw [CyclicPreProof.mem_prsubst_iff]
    have hsp := unfoldMap_spec P.pre p hp
    exact ⟨unfoldMap P.pre p hp, hsp.2.1, hsp.2.2, hsub⟩
  f p hp := by
    classical
    exact if (unfoldProof P).pre.IsSubstPremise p then none else some (unfoldMap P.pre p hp)
  σ _ _ := zeroSubst P
  f_root := by
    classical
    have hnot : ¬ (unfoldProof P).pre.IsSubstPremise [] := by
      rw [InfPreProof.isSubstPremise_iff]
      rintro ⟨q, _, i, hnil, _⟩
      exact List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil i []) hnil.symm
    change (if (unfoldProof P).pre.IsSubstPremise [] then none
      else some (unfoldMap P.pre [] (unfoldProof P).pre.valid_root)) = some []
    simp only [hnot, ↓reduceIte, unfoldMap_root_eq]
  f_none_iff p hp := by
    classical
    by_cases h : (unfoldProof P).pre.IsSubstPremise p
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, iff_false]
      intro h'; cases h'
  f_mem p hp u hf := by
    classical
    change (if (unfoldProof P).pre.IsSubstPremise p then none else some (unfoldMap P.pre p hp)) =
      some u at hf
    by_cases h : (unfoldProof P).pre.IsSubstPremise p
    · simp only [h, ↓reduceIte] at hf; cases hf
    · simp only [h, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact (unfoldMap_spec P.pre p hp).2
  σ_mem _ _ _ _ := zeroSubst_mem P
  seq_eq p hp u hf := by
    classical
    change (if (unfoldProof P).pre.IsSubstPremise p then none else some (unfoldMap P.pre p hp)) =
      some u at hf
    by_cases h : (unfoldProof P).pre.IsSubstPremise p
    · simp only [h, ↓reduceIte] at hf; cases hf
    · simp only [h, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      have hfv : S.fv (P.pre.seq (unfoldMap P.pre p hp)) ⊆ P.pre.fv := fun x hx =>
        (CyclicPreProof.mem_fv_iff _ _).mpr ⟨_, (unfoldMap_spec P.pre p hp).2.1, hx⟩
      exact (S.substSeq_eq_self_of_id_on (fun x hx => zeroSubst_id_on P x (hfv hx))).symm
  rule_corr p hp u hf := by
    classical
    change (if (unfoldProof P).pre.IsSubstPremise p then none else some (unfoldMap P.pre p hp)) =
      some u at hf
    have hnot : ¬ (unfoldProof P).pre.IsSubstPremise p := by
      intro h; simp only [h, ↓reduceIte] at hf; cases hf
    simp only [hnot, ↓reduceIte, Option.some.injEq] at hf
    have hu_eq : u = unfoldMap P.pre p hp := hf.symm
    subst hu_eq
    dsimp only
    have hcorr := unfold_substChain_corr P p hp
    dsimp only at hcorr
    set chI := (unfoldProof P).getInfSubstChain p hp
    set top := p ++ List.replicate chI.len 0
    set htop := chI.valid_at chI.len (le_refl _)
    set chP := P.getSubstBudChain (unfoldMap P.pre p hp) (unfoldMap_spec P.pre p hp).2.1
    set v := chP.nodes (Fin.last chP.len)
    have hv_eq : unfoldMap P.pre top htop = v := hcorr.1
    have hch_eq : chI.chainSubst = chP.substFrom 0 (Nat.zero_le _) := hcorr.2
    have har_eq : (unfoldProof P).pre.arity top htop = P.pre.arity v := by
      change P.pre.arity (unfoldMap P.pre top htop) = P.pre.arity v
      rw [hv_eq]
    refine ⟨?_, har_eq, ?_, ?_⟩
    · change S.ruleKind (P.pre.rule (unfoldMap P.pre top htop)) = S.ruleKind (P.pre.rule v)
      rw [hv_eq]
    · intro j
      have hnot_ch : ¬ (unfoldProof P).pre.IsSubstPremise (top ++ [j.val]) := by
        rw [InfPreProof.isSubstPremise_iff]
        rintro ⟨q, hq, i, heq, hsome⟩
        have hqt : q = top := List.append_inj_left' heq.symm rfl
        subst hqt
        rw [chI.end_non_subst] at hsome; simp at hsome
      change (if (unfoldProof P).pre.IsSubstPremise (top ++ [j.val]) then none
        else some (unfoldMap P.pre (top ++ [j.val]) _)) = _
      simp only [hnot_ch, ↓reduceIte, Option.some.injEq]
      have htop' : (unfoldPreProof P.pre).valid top := htop
      have hj' : j.val < P.pre.arity (unfoldMap P.pre top htop') := j.isLt
      have hch := unfoldMapVal_child P.pre top htop' j.val hj'
        (((unfoldProof P).pre.valid_child top htop j.val).2 j.isLt)
      have hv_eq' : unfoldMapVal P.pre top htop' = v := hv_eq
      exact hch.trans (by rw [hv_eq'])
    · intro j a_u a_v b_j prog hau hau_eq hts
      refine ⟨a_v, ?_, ?_⟩
      · have hfv_u : S.fv (P.pre.seq (unfoldMap P.pre p hp)) ⊆ P.pre.fv := fun x hx =>
          (CyclicPreProof.mem_fv_iff _ _).mpr ⟨_, (unfoldMap_spec P.pre p hp).2.1, hx⟩
        rw [S.substAtom_eq_self_of_id_on hau (fun x hx => zeroSubst_id_on P x (hfv_u hx)), hch_eq]
        exact hau_eq.symm
      · have hb_mem : b_j ∈ S.antAtoms (P.pre.seq (v ++ [j.val])) := by
          have h := (S.traceStep_mem hts).2
          rwa [CyclicPreProof.prems_apply] at h
        have hv_mem : v ∈ P.pre.nodes := chP.mem (Fin.last chP.len)
        have hv_none : P.pre.companion v = none := chP.end_spec.2.1
        have hj_lt_v : j.val < P.pre.arity v := har_eq ▸ j.isLt
        have hvj_mem : v ++ [j.val] ∈ P.pre.nodes :=
          (P.pre.child_mem v hv_mem j.val).2 ⟨hv_none, hj_lt_v⟩
        have hfv_vj : S.fv (P.pre.seq (v ++ [j.val])) ⊆ P.pre.fv := fun x hx =>
          (CyclicPreProof.mem_fv_iff _ _).mpr ⟨_, hvj_mem, hx⟩
        have hb_id : S.substAtom b_j (zeroSubst P) = b_j :=
          S.substAtom_eq_self_of_id_on hb_mem (fun x hx => zeroSubst_id_on P x (hfv_vj hx))
        refine traceStep_cast har_eq ?_ ?_ ?_ rfl rfl hb_id hts
        · change P.pre.rule (unfoldMap P.pre top htop) = P.pre.rule v; rw [hv_eq]
        · change P.pre.seq (unfoldMap P.pre top htop) = P.pre.seq v; rw [hv_eq]
        · intro i
          have htop' : (unfoldPreProof P.pre).valid top := htop
          have hp_top := unfoldPreProof_prems P.pre top htop'
          have h1 : (unfoldProof P).pre.prems top htop i =
              P.pre.prems (unfoldMap P.pre top htop') i := congrFun hp_top i
          have h2 := CyclicPreProof.prems_apply P.pre (unfoldMap P.pre top htop') i
          have h3 := CyclicPreProof.prems_apply P.pre v (Fin.cast har_eq i)
          rw [h1, h2, h3]
          congr 1
          exact congrArg (· ++ [i.val]) hv_eq

end LiftedStateBase

end Papers.arxiv_2510_14749
