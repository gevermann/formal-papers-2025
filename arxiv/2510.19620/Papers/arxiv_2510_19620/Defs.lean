module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ApprovalVoting
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Definitions and Encodings for Minimal Achievable Quotas in Multiwinner Voting

This module recalls the textbook approval-based multiwinner voting definitions from
`PaperLib.Optimization.GameTheory.ApprovalVoting` into `namespace Papers.arxiv_2510_19620`
and defines the concrete binary/unary encodings used for the polynomial-time, NP-completeness,
and coNP-completeness theorems of Becker and Frank (`arXiv:2510.19620`, Sections 3–6).

## Main definitions

- `Papers.arxiv_2510_19620.ApprovalElection`: approval-based multiwinner election instance.
- `Papers.arxiv_2510_19620.ProportionalityAxiom`: the three axioms `jr`, `ejr`, `ejrPlus`.
- `Papers.arxiv_2510_19620.EncodedElection`,
  `Papers.arxiv_2510_19620.encEncodedElection`: concrete matrix-encoded approval election
  instances for complexity-theoretic analysis.
- `Papers.arxiv_2510_19620.EncodedElectionCommittee`,
  `Papers.arxiv_2510_19620.encEncodedElectionCommittee`: encoded `(I, W)` pairs.
- `Papers.arxiv_2510_19620.AlphaJRProblem`,
  `Papers.arxiv_2510_19620.AlphaEJRProblem`,
  `Papers.arxiv_2510_19620.AlphaEJRPlusProblem`,
  `Papers.arxiv_2510_19620.AlphaJRVerify`,
  `Papers.arxiv_2510_19620.AlphaEJRVerify`,
  `Papers.arxiv_2510_19620.AlphaEJRPlusVerify`: decision problems studied in Section 5.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM Cslib.Complexity

/-- Approval-based multiwinner election instance (Section 3, `arxiv_v2.tex:271-277`). -/
public abbrev ApprovalElection := PaperLib.ApprovalVoting.ApprovalElection

/-- The three proportionality axioms `Φ ∈ {JR, EJR, EJR+}` studied in Section 4. -/
inductive ProportionalityAxiom where
  /-- Justified representation (`α`-JR). -/
  | jr
  /-- Extended justified representation (`α`-EJR). -/
  | ejr
  /-- Extended justified representation plus (`α`-EJR+). -/
  | ejrPlus
  deriving DecidableEq, Repr

/-- Committee satisfaction of `α-Φ` for `Φ ∈ {JR, EJR, EJR+}`. -/
def satisfiesAxiom {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) (Φ : ProportionalityAxiom) (α : ℝ) (W : Finset C) : Prop :=
  match Φ with
  | .jr => E.SatisfiesAlphaJR α W
  | .ejr => E.SatisfiesAlphaEJR α W
  | .ejrPlus => E.SatisfiesAlphaEJRPlus α W

/-- Committee quota value `α_Φ^W(I)`. -/
noncomputable def alphaValue {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) (Φ : ProportionalityAxiom) (W : Finset C) : ℝ :=
  match Φ with
  | .jr => E.alphaValueJR W
  | .ejr => E.alphaValueEJR W
  | .ejrPlus => E.alphaValueEJRPlus W

/-- Optimal instance quota value `α_Φ^*(I)`. -/
noncomputable def optAlpha {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) (Φ : ProportionalityAxiom) : ℝ :=
  match Φ with
  | .jr => E.optAlphaJR
  | .ejr => E.optAlphaEJR
  | .ejrPlus => E.optAlphaEJRPlus

/-- Concrete approval-election instance for Turing-machine complexity classes: `numCandidates`
is the number of candidates `m`, `ballots` is the list of `n` voter approval bit-vectors of
length `m`, and `k` is the committee size. -/
@[ext]
structure EncodedElection where
  /-- Number of candidates `m`. -/
  numCandidates : ℕ
  /-- Approval bit-vectors for the `n` voters; entry `c` of ballot `v` records `c ∈ A_v`. -/
  ballots : List (List Bool)
  /-- Target committee size `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `EncodedElection`: unary candidate count `m`, framed list of ballot bit-strings
(encoding size `Θ(nm)`), and binary committee size `k`. -/
enc_structure encEncodedElection : EncodedElection where
  numCandidates : encUnary,
  ballots : (encList encBits),
  k : encNat

/-- Well-formedness of an `EncodedElection`: positive electorate size, `0 < k ≤ m`, and every
ballot has length `m`. -/
def EncodedElection.WellFormed (x : EncodedElection) : Prop :=
  0 < x.ballots.length ∧ 0 < x.k ∧ x.k ≤ x.numCandidates ∧
    ∀ b ∈ x.ballots, b.length = x.numCandidates

/-- Computable well-formedness check for `EncodedElection`. -/
def EncodedElection.wellFormedBool (x : EncodedElection) : Bool :=
  decide (0 < x.ballots.length) && decide (0 < x.k) && decide (x.k ≤ x.numCandidates) &&
    x.ballots.all (fun b ↦ decide (b.length = x.numCandidates))

theorem EncodedElection.wellFormed_iff (x : EncodedElection) :
    x.WellFormed ↔ 0 < x.ballots.length ∧ 0 < x.k ∧ x.k ≤ x.numCandidates ∧
      ∀ b ∈ x.ballots, b.length = x.numCandidates := by
  rfl

theorem EncodedElection.WellFormed.ballots_pos {x : EncodedElection} (hx : x.WellFormed) :
    0 < x.ballots.length := hx.1

theorem EncodedElection.WellFormed.k_pos {x : EncodedElection} (hx : x.WellFormed) :
    0 < x.k := hx.2.1

theorem EncodedElection.WellFormed.k_le {x : EncodedElection} (hx : x.WellFormed) :
    x.k ≤ x.numCandidates := hx.2.2.1

theorem EncodedElection.WellFormed.ballot_length {x : EncodedElection} (hx : x.WellFormed)
    {b : List Bool} (hb : b ∈ x.ballots) : b.length = x.numCandidates := hx.2.2.2 b hb

theorem EncodedElection.wellFormedBool_eq (x : EncodedElection) :
    x.wellFormedBool =
      (decide (0 < x.ballots.length) && decide (0 < x.k) && decide (x.k ≤ x.numCandidates) &&
        x.ballots.all (fun b ↦ decide (b.length = x.numCandidates))) := by
  rfl

theorem EncodedElection.wellFormedBool_eq_true_iff (x : EncodedElection) :
    x.wellFormedBool = true ↔ x.WellFormed := by
  simp [wellFormedBool, WellFormed, Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- Interpret a well-formed `EncodedElection` as a canonical `ApprovalElection` on
`Fin x.ballots.length` and `Fin x.numCandidates`. -/
def EncodedElection.toElection (x : EncodedElection) (hx : x.WellFormed) :
    ApprovalElection (Fin x.ballots.length) (Fin x.numCandidates) where
  approvals v := Finset.univ.filter (fun c ↦ (x.ballots.getD v.val []).getD c.val false = true)
  size := x.k
  voters_nonempty := ⟨⟨0, hx.1⟩⟩
  size_pos := hx.2.1
  size_le := by simpa using hx.2.2.1

theorem EncodedElection.toElection_size (x : EncodedElection) (hx : x.WellFormed) :
    (x.toElection hx).size = x.k := by
  rfl

theorem EncodedElection.mem_toElection_approvals_iff (x : EncodedElection) (hx : x.WellFormed)
    (v : Fin x.ballots.length) (c : Fin x.numCandidates) :
    c ∈ (x.toElection hx).approvals v ↔ (x.ballots.getD v.val []).getD c.val false = true := by
  simp [toElection]

/-- Concrete `(I, W)` pair for committee-verification complexity problems: an `EncodedElection`
together with a candidate bit-mask `committee` of length `m` having `k` set bits. -/
@[ext]
structure EncodedElectionCommittee where
  /-- The underlying approval election instance `I`. -/
  election : EncodedElection
  /-- Bit-mask of length `m` specifying the committee `W ⊆ C`. -/
  committee : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `EncodedElectionCommittee`: framed `encEncodedElection` followed by bit-mask
`encBits`. -/
enc_structure encEncodedElectionCommittee : EncodedElectionCommittee where
  election : encEncodedElection,
  committee : encBits

/-- Well-formedness of an `(I, W)` pair: `I` is well-formed and `W` is a bit-mask of length `m`
with exactly `k` set bits. -/
def EncodedElectionCommittee.WellFormed (x : EncodedElectionCommittee) : Prop :=
  x.election.WellFormed ∧ x.committee.length = x.election.numCandidates ∧
    x.committee.count true = x.election.k

theorem EncodedElectionCommittee.wellFormed_iff (x : EncodedElectionCommittee) :
    x.WellFormed ↔ x.election.WellFormed ∧ x.committee.length = x.election.numCandidates ∧
      x.committee.count true = x.election.k := by
  rfl

theorem EncodedElectionCommittee.WellFormed.election_wf {x : EncodedElectionCommittee}
    (hx : x.WellFormed) : x.election.WellFormed := hx.1

theorem EncodedElectionCommittee.WellFormed.committee_length {x : EncodedElectionCommittee}
    (hx : x.WellFormed) : x.committee.length = x.election.numCandidates := hx.2.1

theorem EncodedElectionCommittee.WellFormed.committee_count {x : EncodedElectionCommittee}
    (hx : x.WellFormed) : x.committee.count true = x.election.k := hx.2.2

/-- Computable well-formedness check for `EncodedElectionCommittee`. -/
def EncodedElectionCommittee.wellFormedBool (x : EncodedElectionCommittee) : Bool :=
  x.election.wellFormedBool && decide (x.committee.length = x.election.numCandidates) &&
    decide (x.committee.count true = x.election.k)

theorem EncodedElectionCommittee.wellFormedBool_eq (x : EncodedElectionCommittee) :
    x.wellFormedBool =
      (x.election.wellFormedBool && decide (x.committee.length = x.election.numCandidates) &&
        decide (x.committee.count true = x.election.k)) := by
  rfl

theorem EncodedElectionCommittee.wellFormedBool_eq_true_iff (x : EncodedElectionCommittee) :
    x.wellFormedBool = true ↔ x.WellFormed := by
  simp [wellFormedBool, WellFormed, EncodedElection.wellFormedBool_eq_true_iff,
    Bool.and_eq_true, and_assoc]

/-- Interpret `x.committee` as a `Finset (Fin x.election.numCandidates)`. -/
def EncodedElectionCommittee.toCommittee (x : EncodedElectionCommittee) :
    Finset (Fin x.election.numCandidates) :=
  Finset.univ.filter (fun c ↦ x.committee.getD c.val false = true)

theorem EncodedElectionCommittee.mem_toCommittee_iff (x : EncodedElectionCommittee)
    (c : Fin x.election.numCandidates) :
    c ∈ x.toCommittee ↔ x.committee.getD c.val false = true := by
  simp [toCommittee]

theorem EncodedElectionCommittee.card_toCommittee (x : EncodedElectionCommittee)
    (hx : x.WellFormed) : x.toCommittee.card = x.election.k := by
  have hlen : x.committee.length = x.election.numCandidates := hx.2.1
  have hcnt : x.committee.count true = x.election.k := hx.2.2
  have hcard : x.toCommittee.card = x.committee.count true := by
    unfold toCommittee
    have h1 : ∀ (l : List Bool) (n : ℕ), l.length = n →
        (Finset.univ.filter (fun c : Fin n ↦ l.getD c.val false = true)).card =
          l.count true := by
      intro l
      induction l with
      | nil =>
        rintro _ rfl
        simp
      | cons b bs ih =>
        rintro _ rfl
        rw [List.count_cons, Finset.card_filter]
        change (∑ i : Fin (bs.length + 1), if (b :: bs).getD i.val false = true then 1 else 0) = _
        rw [Fin.sum_univ_succ, ← Finset.card_filter]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ,
          ih bs.length rfl]
        cases b <;> simp [Nat.add_comm]
    exact h1 x.committee x.election.numCandidates hlen
  omega

/-- Decision problem: given an approval election `I`, does there exist a committee `W` of size `k`
satisfying `α`-JR? -/
def AlphaJRProblem (α : ℚ) : Set EncodedElection :=
  {x | ∃ hx : x.WellFormed, ∃ W : Finset (Fin x.numCandidates),
    W.card = x.k ∧ (x.toElection hx).SatisfiesAlphaJR (α : ℝ) W}

/-- Decision problem: given an approval election `I`, does there exist a committee `W` of size `k`
satisfying `α`-EJR? -/
def AlphaEJRProblem (α : ℚ) : Set EncodedElection :=
  {x | ∃ hx : x.WellFormed, ∃ W : Finset (Fin x.numCandidates),
    W.card = x.k ∧ (x.toElection hx).SatisfiesAlphaEJR (α : ℝ) W}

/-- Decision problem: given an approval election `I`, does there exist a committee `W` of size `k`
satisfying `α`-EJR+? -/
def AlphaEJRPlusProblem (α : ℚ) : Set EncodedElection :=
  {x | ∃ hx : x.WellFormed, ∃ W : Finset (Fin x.numCandidates),
    W.card = x.k ∧ (x.toElection hx).SatisfiesAlphaEJRPlus (α : ℝ) W}

/-- Decision problem: given `(I, W)`, does `W` satisfy `α`-JR? -/
def AlphaJRVerify (α : ℚ) : Set EncodedElectionCommittee :=
  {x | ∃ hx : x.WellFormed, (x.election.toElection hx.1).SatisfiesAlphaJR (α : ℝ) x.toCommittee}

/-- Decision problem: given `(I, W)`, does `W` satisfy `α`-EJR? -/
def AlphaEJRVerify (α : ℚ) : Set EncodedElectionCommittee :=
  {x | ∃ hx : x.WellFormed, (x.election.toElection hx.1).SatisfiesAlphaEJR (α : ℝ) x.toCommittee}

/-- Decision problem: given `(I, W)`, does `W` satisfy `α`-EJR+? -/
def AlphaEJRPlusVerify (α : ℚ) : Set EncodedElectionCommittee :=
  {x | ∃ hx : x.WellFormed,
    (x.election.toElection hx.1).SatisfiesAlphaEJRPlus (α : ℝ) x.toCommittee}

theorem mem_alphaJRProblem_iff (α : ℚ) (x : EncodedElection) :
    x ∈ AlphaJRProblem α ↔ ∃ hx : x.WellFormed, ∃ W : Finset (Fin x.numCandidates),
      W.card = x.k ∧ (x.toElection hx).SatisfiesAlphaJR (α : ℝ) W := by
  rfl

theorem mem_alphaEJRProblem_iff (α : ℚ) (x : EncodedElection) :
    x ∈ AlphaEJRProblem α ↔ ∃ hx : x.WellFormed, ∃ W : Finset (Fin x.numCandidates),
      W.card = x.k ∧ (x.toElection hx).SatisfiesAlphaEJR (α : ℝ) W := by
  rfl

theorem mem_alphaEJRPlusProblem_iff (α : ℚ) (x : EncodedElection) :
    x ∈ AlphaEJRPlusProblem α ↔ ∃ hx : x.WellFormed, ∃ W : Finset (Fin x.numCandidates),
      W.card = x.k ∧ (x.toElection hx).SatisfiesAlphaEJRPlus (α : ℝ) W := by
  rfl

theorem mem_alphaJRVerify_iff (α : ℚ) (x : EncodedElectionCommittee) :
    x ∈ AlphaJRVerify α ↔
      ∃ hx : x.WellFormed,
        (x.election.toElection hx.election_wf).SatisfiesAlphaJR (α : ℝ) x.toCommittee := by
  rfl

theorem mem_alphaEJRVerify_iff (α : ℚ) (x : EncodedElectionCommittee) :
    x ∈ AlphaEJRVerify α ↔
      ∃ hx : x.WellFormed,
        (x.election.toElection hx.election_wf).SatisfiesAlphaEJR (α : ℝ) x.toCommittee := by
  rfl

theorem mem_alphaEJRPlusVerify_iff (α : ℚ) (x : EncodedElectionCommittee) :
    x ∈ AlphaEJRPlusVerify α ↔
      ∃ hx : x.WellFormed,
        (x.election.toElection hx.election_wf).SatisfiesAlphaEJRPlus (α : ℝ) x.toCommittee := by
  rfl

end Papers.arxiv_2510_19620
