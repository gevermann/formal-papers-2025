module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Computability.Interactive.Sequential
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Papers.arxiv_2505_00554.DGMAlgebra
public import Papers.arxiv_2505_00554.Defs

import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Crypto.Protocols.FRI.Folding
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_00554.MlexToUnex

/-!
# Section 4.2: Protocol 3 (`proto:dgm`) and Proposition 2 (`prop:dgm`)

Formalization of Protocol 3 and Proposition 2 of Malcom Mohamed, *Protocols for Univariate
Sumcheck* (`arXiv:2505.00554`, `main.tex:647-783`):

- Protocol 3 (`proto:dgm`, `main.tex:647-670`) as an iterated `Cslib.Interactive.Reduction`
  (`dgmReduction`, `dgmVerifier`, plus single-round `dgmRound`) whose verifier
  (`dgmVerifierDecide`) accesses all prover polynomial oracles strictly via black-box
  `polyVecOracle` evaluation queries (`dgmVerifierDecide_queryBounded`,
  `dgmRoundQueryDecide_queryBounded`).
- Proposition 2 (`prop:dgm`, `main.tex:675-766`):
  - Perfect completeness (`dgmRound_complete`, `prop_dgm_complete` from `dgmRel` to `dgmOutputRel`
    at `k = m`, plus `dgmEarlyStop_complete` for any `k ≤ m` rounds, `main.tex:779-782`).
  - Round-by-round soundness (`dgmRound_rbrSound`, `dgmVerifier_rbrSound`) and end-to-end
    soundness (`prop_dgm_sound`, `prop_dgm_sound_of_degBound_ge`) giving error
    `m * ((2 * D + 1) / (|F| - 1) + d / |F|)` when `2 ^ m - 1 ≤ D` (`O(d * m * D / |F|)`).
  - Communication and query complexity bounds (`prop_dgm_metrics`, `dgmVerifierDecide_queryBounded`,
    `main.tex:698-702`).
  - Compiling witness (`dgm_degree_check_root_count_witness`) on `ZMod 7` illustrating that the
    degree check `c(x) = x^(N - 1) * h(x⁻¹)` can vanish on `2 * D = 4 > D = 2` nonzero points.
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial Cslib Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp
open Cslib.Crypto.Protocols.FRI
open scoped BigOperators ENNReal

/-! ### Claims, relations, messages, and black-box query verifier (`main.tex:647-670`) -/

/-- Claim at round `i` of Protocol 3 (`proto:dgm`, `main.tex:648, 667`): the `i` challenges
`(r₀, ..., r_{i-1})` collected so far and the current degree-`≤ D` target polynomial `h^{(i)}`. -/
@[ext]
public structure DGMClaim (F : Type) [Semiring F] (D i : ℕ) where
  /-- Verifier folding challenges from rounds `0, ..., i - 1`. -/
  challenges : Fin i → F
  /-- Current claimed remainder polynomial `h^{(i)}` (degree `≤ D`). -/
  h : BoundedPoly F D

/-- Prover message in one round of Protocol 3 (`main.tex:650-656`):
- `oracles (j, 0) = h'_j`, `oracles (j, 1) = h_j`, `oracles (j, 2) = c_j` (`3 * (d + 1)`
  degree-`≤ D` polynomial oracles),
- `quots j` = the `(j / 2) % N` field coefficients of `q_j`. -/
@[ext]
public structure DGMRoundMsg (F : Type) [Semiring F] (d D N : ℕ) where
  /-- The `3 * (d + 1)` oracle polynomials: `0 ↦ h'_j`, `1 ↦ h_j`, `2 ↦ c_j`. -/
  oracles : Fin (d + 1) × Fin 3 → BoundedPoly F D
  /-- Plain field coefficients of `q_j` (`(j / 2) % N` elements for each `j ∈ [0, d]`). -/
  quots : (j : Fin (d + 1)) → Fin ((j.val / 2) % N) → F

/-- Specification of one round of Protocol 3 (`proto:dgm`, `main.tex:647-670`): prover sends
`3 * (d + 1)` degree-`≤ D` polynomial oracles `(h'_j, h_j, c_j)` accessed strictly via
black-box `polyVecOracle` evaluation queries, followed by the plain quotient coefficients `quots`
sent in the clear (`main.tex:655`), and the verifier samples uniform nonzero `x : Fˣ` and uniform
`r : F`. -/
abbrev dgmRoundSpec (F : Type) [Field F] (d D N : ℕ) : Spec :=
  [ .prover (Fin (d + 1) × Fin 3 → BoundedPoly F D) (polyVecOracle F D (Fin (d + 1) × Fin 3)),
    .prover ((j : Fin (d + 1)) → Fin ((j.val / 2) % N) → F) (OracleInterface.full _),
    .verifier Fˣ,
    .verifier F ]

/-- Iterated `k`-round specification of Protocol 3 (`proto:dgm`, `main.tex:647-670`). -/
abbrev dgmSpec (F : Type) [Field F] (d D m k : ℕ) : Spec :=
  iterSpec (fun i => dgmRoundSpec F d D (2 ^ (m - (i + 1)))) k

/-- Single-round claim-level specification of Protocol 3 (`proto:dgm`, `main.tex:647-670`)
materializing the intermediate claim `DGMClaim F D (i + 1)`. -/
abbrev dgmRoundClaimSpec (F : Type) [Field F] (d D N : ℕ) : Spec :=
  [.prover (DGMRoundMsg F d D N) (OracleInterface.full _), .verifier Fˣ, .verifier F]

/-- Output statement of `k` rounds of Protocol 3 (`main.tex:686-692`): the `k` collected verifier
challenges `(r₀, ..., r_{k-1})` and the final scalar `s = h^{(k)}(0)`. -/
@[ext]
public structure DGMOutput (F : Type) (k : ℕ) where
  /-- Verifier folding challenges `(r₀, ..., r_{k-1})`. -/
  challenges : Fin k → F
  /-- Final scalar value `s = h^{(k)}(0)`. -/
  s : F

section DGMClaims

variable {F : Type} [Field F]

/-- The relation at stage `i ≤ m` of Protocol 3 (`main.tex:648, 668`):
`g(f_1^{(i)}, ..., f_q^{(i)}) %ₘ (X^(2^(m - i)) - 1) = claim.h`. -/
def dgmRel {q D : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (m i : ℕ) : DGMClaim F D i → Unit → Prop :=
  fun claim _ =>
    composePoly g (fun k => iterFoldPoly (f k) claim.challenges) %ₘ
        (Polynomial.X ^ (2 ^ (m - i)) - 1) =
      claim.h.poly

/-- Output relation `R'` of Proposition 2 (`prop:dgm`, `main.tex:686-692`):
`s = g(mlin[f₁](r₁, ..., rₘ), ..., mlin[f_q](r₁, ..., rₘ))`. -/
def dgmOutputRel {q : ℕ} (m : ℕ) (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F) :
    DGMOutput F m → Unit → Prop :=
  fun out _ =>
    out.s = MvPolynomial.eval
      (fun k => MvPolynomial.eval out.challenges (mlin m (f k))) g

/-- At stage `i = 0`, `dgmRel` is literally the input domain-identity relation `R` of Proposition 2
(`main.tex:678-682`): `g(f₁, ..., f_q) %ₘ (X^(2^m) - 1) = h`. -/
theorem dgmRel_zero_iff {q D : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (m : ℕ) (claim : DGMClaim F D 0) :
    dgmRel g f m 0 claim () ↔
      composePoly g f %ₘ (Polynomial.X ^ (2 ^ m) - 1) = claim.h.poly := by
  have hfold : (fun k => iterFoldPoly (f k) claim.challenges) = f :=
    funext fun k => iterFoldPoly_zero (f k) claim.challenges
  simp [dgmRel, hfold]

/-- At stage `i = m`, for input polynomials `f_k` of degree `< 2 ^ m`, `dgmRel` is equivalent to
the output relation `R'` of Proposition 2 (`main.tex:686-692`): `claim.h` is the constant
polynomial `C s` with `g(mlin[f₁](r), ..., mlin[f_q](r)) = s`. -/
theorem dgmRel_last_iff {q D : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (m : ℕ) (hf : ∀ k, (f k).degree < (2 ^ m : ℕ)) (claim : DGMClaim F D m) :
    dgmRel g f m m claim () ↔
      claim.h.poly =
        Polynomial.C (MvPolynomial.eval
          (fun k => MvPolynomial.eval claim.challenges (mlin m (f k))) g) := by
  have hfold : (fun k => iterFoldPoly (f k) claim.challenges) =
      fun k => Polynomial.C (MvPolynomial.eval claim.challenges (mlin m (f k))) :=
    funext fun k => iterFoldPoly_eq_C_eval_mlin claim.challenges (hf k)
  rw [dgmRel, Nat.sub_self, pow_zero, pow_one, hfold, composePoly_C, ← Polynomial.C_1,
    Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_C, eq_comm]

/-- Linear combination `h' = ∑ j : Fin (d + 1), C (r ^ j) * h'_j` as a `BoundedPoly F D`
(`main.tex:664`). -/
noncomputable def dgmFoldH {d D N : ℕ} (msg : DGMRoundMsg F d D N) (r : F) : BoundedPoly F D where
  poly := ∑ j : Fin (d + 1), Polynomial.C (r ^ j.val) * (msg.oracles (j, 0)).poly
  natDegree_le := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (msg.oracles (j, 0)).natDegree_le

/-- Verifier's `2 * d + 3` algebraic checks at nonzero point `x : Fˣ` (`main.tex:658-662`). -/
abbrev dgmStepCheck (d D N : ℕ) (hVal : F) (msg : DGMRoundMsg F d D N) (x : Fˣ) : Prop :=
  (∀ j : Fin (d + 1),
    (msg.oracles (j, 2)).poly.eval (x : F) =
      (x : F) ^ (N - 1) * (msg.oracles (j, 1)).poly.eval (x : F)⁻¹) ∧
  (hVal = ∑ j : Fin (d + 1),
    if j.val % 2 = 0 then (msg.oracles (j, 1)).poly.eval ((x : F) ^ 2)
    else (x : F) * (msg.oracles (j, 1)).poly.eval ((x : F) ^ 2)) ∧
  (∀ j : Fin (d + 1),
    (x : F) ^ ((j.val / 2) % N) * (msg.oracles (j, 0)).poly.eval (x : F) =
      (msg.oracles (j, 1)).poly.eval (x : F) +
        (quotPolyOfCoeffs ((j.val / 2) % N) (msg.quots j)).eval (x : F) *
          ((x : F) ^ N - 1))

/-- Honest prover message for round `i` of Protocol 3 (`main.tex:650-656`). -/
noncomputable def dgmHonestMsg {q : ℕ} (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) (d D m i : ℕ) (hD : 2 ^ (m - (i + 1)) - 1 ≤ D)
    (challenges : Fin i → F) : DGMRoundMsg F d D (2 ^ (m - (i + 1))) :=
  let N := 2 ^ (m - (i + 1))
  have hN : 0 < N := by positivity
  have hmonN : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
  let fi (k : Fin q) := iterFoldPoly (f k) challenges
  let gj (j : ℕ) :=
    MvPolynomial.aeval
      (fun kb : Fin q × Bool => if kb.2 then oddPart (fi kb.1) else evenPart (fi kb.1))
      (lineExpansionCoeff g j)
  let h'_j (j : ℕ) := gj j %ₘ (Polynomial.X ^ N - 1)
  let h_j (j : ℕ) := (Polynomial.X ^ (j / 2) * gj j) %ₘ (Polynomial.X ^ N - 1)
  have hdeg_mod : ∀ p : Polynomial F, (p %ₘ (Polynomial.X ^ N - 1)).natDegree ≤ D := by
    intro p
    have hd : (p %ₘ (Polynomial.X ^ N - 1)).degree < (N : WithBot ℕ) :=
      (Polynomial.degree_modByMonic_lt p hmonN).trans_eq (by
        rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
    by_cases h0 : p %ₘ (Polynomial.X ^ N - 1) = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hd
      have hlt : (p %ₘ (Polynomial.X ^ N - 1)).natDegree < N := by exact_mod_cast hd
      omega
  { oracles := fun jt =>
      match jt.2 with
      | ⟨0, _⟩ => ⟨h'_j jt.1.val, hdeg_mod _⟩
      | ⟨1, _⟩ => ⟨h_j jt.1.val, hdeg_mod _⟩
      | ⟨2, _⟩ => ⟨reversePoly N (h_j jt.1.val), (natDegree_reversePoly_le N _).trans hD⟩
    quots := fun j => shiftQuotCoeffs ((j.val / 2) % N) (h_j j.val) }

end DGMClaims

section DGMQueryVerifier

variable {F : Type} [Field F] [DecidableEq F]

/-- Explicit black-box oracle-query verifier for Step 2 of Protocol 3 (`main.tex:657-662`),
accessing the `3 * (d + 1)` polynomial oracles STRICTLY via `polyVecOracle` evaluation queries
(`5 * (d + 1)` prover-oracle queries per round). -/
noncomputable def dgmRoundQueryDecide (d D N : ℕ) (hVal : F)
    (quots : (j : Fin (d + 1)) → Fin ((j.val / 2) % N) → F) (x : Fˣ) :
    OracleComp
      (OracleSpec.empty ⊕ₒ
        msgSpec [.prover (Fin (d + 1) × Fin 3 → BoundedPoly F D)
          (polyVecOracle F D (Fin (d + 1) × Fin 3))])
      Bool := do
  let c_x ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 2), (x : F))), id⟩)
  let h_inv ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 1), (x : F)⁻¹)), id⟩)
  let h_sq ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 1), (x : F) ^ 2)), id⟩)
  let h_x ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 1), (x : F))), id⟩)
  let hp_x ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 0), (x : F))), id⟩)
  return decide (
    (∀ j : Fin (d + 1), c_x j = (x : F) ^ (N - 1) * h_inv j) ∧
    (hVal = ∑ j : Fin (d + 1), if j.val % 2 = 0 then h_sq j else (x : F) * h_sq j) ∧
    (∀ j : Fin (d + 1),
      (x : F) ^ ((j.val / 2) % N) * hp_x j =
        h_x j + (quotPolyOfCoeffs ((j.val / 2) % N) (quots j)).eval (x : F) * ((x : F) ^ N - 1)))

/-- **Black-box query bound for one round of Protocol 3** (`main.tex:701`): Step 2 makes at most
`5 * (d + 1)` prover-oracle evaluation queries (plus at most `d + 1` queries to evaluate `h(x)`
via the previous round's `h'_j` oracles, `≤ 6 * (d + 1) = O(d)` queries per round). -/
theorem dgmRoundQueryDecide_queryBounded (d D N : ℕ) (hVal : F)
    (quots : (j : Fin (d + 1)) → Fin ((j.val / 2) % N) → F) (x : Fˣ) :
    IsQueryBounded (dgmRoundQueryDecide d D N hVal quots x) (5 * (d + 1)) := by
  rw [dgmRoundQueryDecide,
    show 5 * (d + 1) = (d + 1) + ((d + 1) + ((d + 1) + ((d + 1) + ((d + 1) + 0)))) by omega]
  exact (isQueryBounded_queryFin (d + 1) _).bind fun _ =>
    (isQueryBounded_queryFin (d + 1) _).bind fun _ => (isQueryBounded_queryFin (d + 1) _).bind
    fun _ => (isQueryBounded_queryFin (d + 1) _).bind fun _ =>
    (isQueryBounded_queryFin (d + 1) _).bind fun _ => .pure _ 0

/-- The black-box query verifier `dgmRoundQueryDecide` computes the exact predicate
`dgmStepCheck`. -/
theorem dgmRoundQueryDecide_eq_decide (d D N : ℕ) (hVal : F)
    (msg : DGMRoundMsg F d D N) (x : Fˣ) :
    OracleComp.interpret (m := Id)
      (OracleComp.sumHandler (fun e => e.elim)
        (Transcript.answer
          [.prover (Fin (d + 1) × Fin 3 → BoundedPoly F D)
            (polyVecOracle F D (Fin (d + 1) × Fin 3))]
          (msg.oracles, ())))
      (dgmRoundQueryDecide d D N hVal msg.quots x) =
      decide (dgmStepCheck d D N hVal msg x) := by
  simp only [dgmRoundQueryDecide, OracleComp.interpret_bind, OracleComp.interpret_pure,
    interpret_queryFin]; rfl

/-- Single-round Step 2 check inside `dgmRoundSpec`: reads the plain field coefficients `quots`
and runs `5 * (d + 1)` black-box `polyVecOracle` evaluation queries. -/
noncomputable def dgmRoundQueryStep (d D N : ℕ) (hVal : F) (x : Fˣ) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (dgmRoundSpec F d D N)) Bool := do
  let quots ← OracleComp.query
    (spec := OracleSpec.empty ⊕ₒ msgSpec (dgmRoundSpec F d D N)) (.inr (.inr (.inl ())))
  let c_x ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 2), (x : F))), id⟩)
  let h_inv ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 1), (x : F)⁻¹)), id⟩)
  let h_sq ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 1), (x : F) ^ 2)), id⟩)
  let h_x ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 1), (x : F))), id⟩)
  let hp_x ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 0), (x : F))), id⟩)
  return decide (
    (∀ j : Fin (d + 1), c_x j = (x : F) ^ (N - 1) * h_inv j) ∧
    (hVal = ∑ j : Fin (d + 1), if j.val % 2 = 0 then h_sq j else (x : F) * h_sq j) ∧
    (∀ j : Fin (d + 1),
      (x : F) ^ ((j.val / 2) % N) * hp_x j =
        h_x j + (quotPolyOfCoeffs ((j.val / 2) % N) (quots j)).eval (x : F) * ((x : F) ^ N - 1)))

private theorem dgmRoundQueryStep_queryBounded (d D N : ℕ) (hVal : F) (x : Fˣ) :
    IsQueryBounded (dgmRoundQueryStep d D N hVal x) (5 * (d + 1) + 1) := by
  rw [dgmRoundQueryStep, show 5 * (d + 1) + 1 =
      1 + ((d + 1) + ((d + 1) + ((d + 1) + ((d + 1) + ((d + 1) + 0))))) by omega]
  exact (IsCostBounded.query _).bind fun _ => (isQueryBounded_queryFin (d + 1) _).bind fun _ =>
    (isQueryBounded_queryFin (d + 1) _).bind fun _ => (isQueryBounded_queryFin (d + 1) _).bind
    fun _ => (isQueryBounded_queryFin (d + 1) _).bind fun _ =>
    (isQueryBounded_queryFin (d + 1) _).bind fun _ => .pure _ 0

private theorem isCostBounded_substitute {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {cost : ι → ℕ} {cost' : ι' → ℕ} {α : Type}
    {handler : (q : ι) → OracleComp spec' (spec q)}
    (hhandler : ∀ q, IsCostBounded cost' (handler q) (cost q)) :
    ∀ {program : OracleComp spec α} {n : ℕ},
      IsCostBounded cost program n → IsCostBounded cost' (OracleComp.substitute handler program) n
  | _, _, .pure a n => .pure a n
  | _, _, .liftBind q cont n hcont => by
    rw [Nat.add_comm]
    exact (hhandler q).bind fun a => isCostBounded_substitute hhandler (hcont a)

private theorem isQueryBounded_liftMsgLeft : ∀ (s₁ s₂ : Spec) (q : MsgQuery s₁),
    IsQueryBounded (liftMsgLeft s₁ s₂ q) 1
  | [], _, q => q.elim
  | .prover _ _ :: _, _, .inl q => IsCostBounded.query (Sum.inl q)
  | .prover _ _ :: s₁, s₂, .inr q => by
    simpa [liftMsgLeft] using
      (IsCostBounded.interpret (cost := fun _ => 1) (cost' := fun _ => 1)
        (fun q' => IsCostBounded.query (Sum.inr q')) (isQueryBounded_liftMsgLeft s₁ s₂ q))
  | .verifier _ :: s₁, s₂, q => by
    simpa [liftMsgLeft] using
      (IsCostBounded.interpret (cost := fun _ => 1) (cost' := fun _ => 1)
        (fun q' => IsCostBounded.query q') (isQueryBounded_liftMsgLeft s₁ s₂ q))

private theorem isQueryBounded_liftMsgRight : ∀ (s₁ s₂ : Spec) (q : MsgQuery s₂),
    IsQueryBounded (liftMsgRight s₁ s₂ q) 1
  | [], _, q => IsCostBounded.query q
  | .prover _ _ :: s₁, s₂, q => by
    simpa [liftMsgRight] using
      (IsCostBounded.interpret (cost := fun _ => 1) (cost' := fun _ => 1)
        (fun q' => IsCostBounded.query (Sum.inr q')) (isQueryBounded_liftMsgRight s₁ s₂ q))
  | .verifier _ :: s₁, s₂, q => by
    simpa [liftMsgRight] using
      (IsCostBounded.interpret (cost := fun _ => 1) (cost' := fun _ => 1)
        (fun q' => IsCostBounded.query q') (isQueryBounded_liftMsgRight s₁ s₂ q))

private theorem isQueryBounded_liftDecisionLeft {α : Type} (s₁ s₂ : Spec)
    {p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec s₁) α} {n : ℕ}
    (hp : IsQueryBounded p n) :
    IsQueryBounded (liftDecisionLeft s₁ s₂ p) n := by
  refine IsCostBounded.interpret (fun q => ?_) hp
  rcases q with q | q
  · exact IsCostBounded.query (Sum.inl q)
  · exact isCostBounded_substitute (fun q' => IsCostBounded.query (Sum.inr q'))
      (isQueryBounded_liftMsgLeft s₁ s₂ q)

private theorem isQueryBounded_liftDecisionRight {α : Type} (s₁ s₂ : Spec)
    {p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec s₂) α} {n : ℕ}
    (hp : IsQueryBounded p n) :
    IsQueryBounded (liftDecisionRight s₁ s₂ p) n := by
  refine IsCostBounded.interpret (fun q => ?_) hp
  rcases q with q | q
  · exact IsCostBounded.query (Sum.inl q)
  · exact isCostBounded_substitute (fun q' => IsCostBounded.query (Sum.inr q'))
      (isQueryBounded_liftMsgRight s₁ s₂ q)

/-- Evaluate the virtual folded polynomial `h^{(k)}` at `z : F` (`main.tex:672`) using `0`
queries if `k = 0`, or `d + 1` black-box `polyVecOracle` queries to round `k - 1`'s `h'_j`
oracles if `k > 0`. -/
noncomputable def dgmQueryEvalH (d D m : ℕ) :
    (k : ℕ) → BoundedPoly F D → Challenges (dgmSpec F d D m k) → F →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (dgmSpec F d D m k)) F
  | 0, h₀, _, z => pure (h₀.poly.eval z)
  | k + 1, _, cs, z =>
    let s₁ := dgmSpec F d D m k
    let s₂ := dgmRoundSpec F d D (2 ^ (m - (k + 1)))
    let cs' := PerChallenge.split s₁ s₂ cs
    let r : F := cs'.2.2.1
    liftDecisionRight s₁ s₂ do
      let hp_z ← queryFin (d + 1) (fun j => ⟨.inr (.inl ((j, 0), z)), id⟩)
      return ∑ j : Fin (d + 1), r ^ j.val * hp_z j

omit [DecidableEq F] in
private theorem dgmQueryEvalH_queryBounded (d D m : ℕ) :
    ∀ (k : ℕ) (h₀ : BoundedPoly F D) (cs : Challenges (dgmSpec F d D m k)) (z : F),
      IsQueryBounded (dgmQueryEvalH d D m k h₀ cs z) (if k = 0 then 0 else d + 1)
  | 0, _, _, _ => IsCostBounded.pure _ 0
  | k + 1, _, cs, z => by
    dsimp only [dgmQueryEvalH]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine isQueryBounded_liftDecisionRight _ _
      (IsCostBounded.mono (n := (d + 1) + 0) ?_ (by omega))
    exact (isQueryBounded_queryFin (d + 1) _).bind fun _ => .pure _ 0

/-- Black-box multi-round Step 2 verification for `k` rounds of Protocol 3 (`main.tex:657-662`),
querying `h^{(i)}(x_i)` and checking `dgmRoundQueryStep` strictly via `polyVecOracle`. -/
noncomputable def dgmQueryChecks (d D m : ℕ) :
    (k : ℕ) → BoundedPoly F D → Challenges (dgmSpec F d D m k) →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (dgmSpec F d D m k)) (Option (Fin k → F))
  | 0, _, _ => pure (some Fin.elim0)
  | k + 1, h₀, cs =>
    let s₁ := dgmSpec F d D m k
    let s₂ := dgmRoundSpec F d D (2 ^ (m - (k + 1)))
    let cs' := PerChallenge.split s₁ s₂ cs
    do
      match ← liftDecisionLeft s₁ s₂ (dgmQueryChecks d D m k h₀ cs'.1) with
      | none => return none
      | some rs =>
        let x : Fˣ := cs'.2.1
        let r : F := cs'.2.2.1
        let hVal ← liftDecisionLeft s₁ s₂ (dgmQueryEvalH d D m k h₀ cs'.1 (x : F))
        let ok ← liftDecisionRight s₁ s₂ (dgmRoundQueryStep d D (2 ^ (m - (k + 1))) hVal x)
        return if ok then some (Fin.snoc rs r) else none

private theorem dgmQueryChecks_queryBounded (d D m : ℕ) :
    ∀ (k : ℕ) (h₀ : BoundedPoly F D) (cs : Challenges (dgmSpec F d D m k)),
      IsQueryBounded (dgmQueryChecks d D m k h₀ cs)
        (k * (5 * (d + 1) + 1) + (k - 1) * (d + 1))
  | 0, _, _ => IsCostBounded.pure _ _
  | k + 1, h₀, cs => by
    dsimp only [dgmQueryChecks]
    have hih := dgmQueryChecks_queryBounded d D m k h₀
      (PerChallenge.split (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) cs).1
    have hbudget :
        (k + 1) * (5 * (d + 1) + 1) + ((k + 1) - 1) * (d + 1) =
          (k * (5 * (d + 1) + 1) + (k - 1) * (d + 1)) +
            ((if k = 0 then 0 else d + 1) + ((5 * (d + 1) + 1) + 0)) := by
      cases k <;> [simp; (simp; ring)]
    rw [hbudget]
    refine (isQueryBounded_liftDecisionLeft _ _ hih).bind fun
      | none => .pure _ _
      | some _ => (isQueryBounded_liftDecisionLeft _ _
          (dgmQueryEvalH_queryBounded d D m k h₀ _ _)).bind fun hVal =>
        (isQueryBounded_liftDecisionRight _ _
          (dgmRoundQueryStep_queryBounded d D (2 ^ (m - (k + 1))) hVal _)).bind fun _ => .pure _ 0

/-- Full black-box decision computation of Protocol 3's verifier (`main.tex:647-670`) over
`dgmSpec F d D m k`: checks all `k` rounds via `polyVecOracle` and evaluates `s = h^{(k)}(0)`
via `d + 1` black-box queries. -/
noncomputable def dgmVerifierDecide (d D m k : ℕ) (claim₀ : DGMClaim F D 0)
    (cs : Challenges (dgmSpec F d D m k)) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (dgmSpec F d D m k)) (Option (DGMOutput F k)) := do
  match ← dgmQueryChecks d D m k claim₀.h cs with
  | none => return none
  | some rs =>
    let s ← dgmQueryEvalH d D m k claim₀.h cs 0
    return some ⟨rs, s⟩

/-- **Black-box query bound for `k` rounds of Protocol 3 (`main.tex:701`)**: the full verifier
decision `dgmVerifierDecide` makes at most `6 * (d + 1) * k + k` queries (`O(d * m)` across `m`
rounds: `≤ 6 * (d + 1)` polynomial-oracle evaluation queries plus `1` quotient-coefficient read per
round). -/
theorem dgmVerifierDecide_queryBounded (d D m k : ℕ) (claim₀ : DGMClaim F D 0)
    (cs : Challenges (dgmSpec F d D m k)) :
    IsQueryBounded (dgmVerifierDecide d D m k claim₀ cs) (6 * (d + 1) * k + k) := by
  rw [dgmVerifierDecide]
  have hbudget :
      6 * (d + 1) * k + k =
        (k * (5 * (d + 1) + 1) + (k - 1) * (d + 1)) + ((if k = 0 then 0 else d + 1) + 0) := by
    cases k <;> [simp; (simp; ring)]
  rw [hbudget]
  refine (dgmQueryChecks_queryBounded d D m k claim₀.h cs).bind fun
    | none => .pure _ _
    | some _ => (dgmQueryEvalH_queryBounded d D m k claim₀.h cs 0).bind fun _ => .pure _ 0

end DGMQueryVerifier

/-! ### Protocol 3 (`proto:dgm`) and Proposition 2 (`prop:dgm`) -/

section DGMProtocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Challenge samplers for `k` rounds of Protocol 3: uniform `(x_i : Fˣ, r_i : F)` per round. -/
noncomputable def dgmSamplers (d D m : ℕ) :
    (k : ℕ) → PerChallenge ProbComp (dgmSpec F d D m k)
  | 0 => ()
  | k + 1 =>
    PerChallenge.append (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1))))
      (dgmSamplers d D m k) (ProbComp.uniform Fˣ, ProbComp.uniform F, ())

/-- **Protocol 3 Verifier (`proto:dgm`, `main.tex:647-670`)** accessing all prover polynomial
oracles strictly via black-box `polyVecOracle` queries. -/
noncomputable def dgmVerifier (d D m k : ℕ) :
    Verifier OracleSpec.empty (dgmSpec F d D m k) (DGMClaim F D 0) (DGMOutput F k) where
  samplers := dgmSamplers d D m k
  decide := dgmVerifierDecide d D m k

/-- Honest single-round prover strategy for Protocol 3 (`main.tex:650-656`). -/
noncomputable def dgmRoundStrategy {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) (i : ℕ) (claim : DGMClaim F D i) :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (dgmRoundSpec F d D (2 ^ (m - (i + 1)))) (DGMClaim F D (i + 1) × Unit)) :=
  have hDi : 2 ^ (m - (i + 1)) - 1 ≤ D := by
    have hle : m - (i + 1) ≤ m - 1 := by omega
    have hpow : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hle
    omega
  let msg := dgmHonestMsg g f d D m i hDi claim.challenges
  pure (show ProbOracleComp OracleSpec.empty
      ((Fin (d + 1) × Fin 3 → BoundedPoly F D) ×
        ProbOracleComp OracleSpec.empty
          (((j : Fin (d + 1)) → Fin ((j.val / 2) % (2 ^ (m - (i + 1)))) → F) ×
            (Fˣ → ProbOracleComp OracleSpec.empty
              (F → ProbOracleComp OracleSpec.empty (DGMClaim F D (i + 1) × Unit))))) from
    pure (msg.oracles, pure (msg.quots, fun _ => pure fun r =>
      pure (⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩, ()))))

/-- Honest `k`-round prover strategy producing intermediate `DGMClaim F D k`. -/
noncomputable def dgmProverAux {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (k : ℕ) → DGMClaim F D 0 →
      ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) (dgmSpec F d D m k)
          (DGMClaim F D k × Unit))
  | 0, claim₀ => pure (claim₀, ())
  | k + 1, claim₀ => do
    let st ← dgmProverAux g f d D m hD k claim₀
    ProverStrategy.append (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1))))
      st fun xw => dgmRoundStrategy g f d D m hD k xw.1

/-- **Protocol 3 — Single Reduction Round (`proto:dgm`, `main.tex:647-670`)** as a
`Cslib.Interactive.Reduction` from stage `i` to stage `i + 1`. -/
noncomputable def dgmRound {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) (i : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty
      (dgmRoundClaimSpec F d D (2 ^ (m - (i + 1))))
      (DGMClaim F D i) Unit (DGMClaim F D (i + 1)) Unit where
  prover claim _ :=
    have hDi : 2 ^ (m - (i + 1)) - 1 ≤ D := by
      have hpow : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    let msg := dgmHonestMsg g f d D m i hDi claim.challenges
    pure (show ProbOracleComp OracleSpec.empty
        (DGMRoundMsg F d D (2 ^ (m - (i + 1))) ×
          (Fˣ → ProbOracleComp OracleSpec.empty
            (F → ProbOracleComp OracleSpec.empty (DGMClaim F D (i + 1) × Unit)))) from
      pure (msg, fun _ => pure fun r =>
        pure (⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩, ())))
  verifier :=
    { samplers := (ProbComp.uniform Fˣ, ProbComp.uniform F, ())
      decide := fun claim c => do
        let msg ← OracleComp.query
          (spec := OracleSpec.empty ⊕ₒ msgSpec (dgmRoundClaimSpec F d D (2 ^ (m - (i + 1)))))
          (.inr (.inl ()))
        let x : Fˣ := c.1
        return if dgmStepCheck d D (2 ^ (m - (i + 1))) (claim.h.poly.eval (x : F)) msg x then
          some ⟨Fin.snoc claim.challenges c.2.1, dgmFoldH msg c.2.1⟩
        else none }

/-- **Protocol 3 (`proto:dgm`, `main.tex:647-670`)**: `k` rounds (full protocol at `k = m`)
as a `Cslib.Interactive.Reduction` with black-box `polyVecOracle` polynomial access. -/
noncomputable def dgmReduction {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) (k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (dgmSpec F d D m k)
      (DGMClaim F D 0) Unit (DGMOutput F k) Unit where
  prover claim₀ _ := do
    let st ← dgmProverAux g f d D m hD k claim₀
    ProverStrategy.bindLeaf (dgmSpec F d D m k) st fun _ xw =>
      pure (⟨xw.1.challenges, xw.1.h.poly.eval 0⟩, ())
  verifier := dgmVerifier d D m k

/-- Degree bound `max (2 * D + 1) (max (D + N - 1) (2 * N - 2))` for the `2 * d + 3` check
polynomials in round `i` of Protocol 3 (where `N = 2 ^ (m - (i + 1))`). -/
@[expose] def dgmCheckDegBound (D m i : ℕ) : ℕ :=
  let N := 2 ^ (m - (i + 1))
  max (2 * D + 1) (max (D + N - 1) (2 * N - 2))

/-- Polynomial identities corresponding to the `2 * d + 3` checks of Step 2 of Protocol 3. -/
private def dgmAllIdentities {d D N : ℕ} (h : BoundedPoly F D)
    (msg : DGMRoundMsg F d D N) : Prop :=
  (∀ j : Fin (d + 1), degCheckPoly D N (msg.oracles (j, 1)).poly (msg.oracles (j, 2)).poly = 0) ∧
  (h.poly = ∑ j : Fin (d + 1),
    if j.val % 2 = 0 then (msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)
    else Polynomial.X * (msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)) ∧
  (∀ j : Fin (d + 1),
    Polynomial.X ^ ((j.val / 2) % N) * (msg.oracles (j, 0)).poly =
      (msg.oracles (j, 1)).poly +
        quotPolyOfCoeffs ((j.val / 2) % N) (msg.quots j) * (Polynomial.X ^ N - 1))

/-- If any identity in `dgmAllIdentities` fails, then `dgmStepCheck` passes on uniform `x : Fˣ`
with probability at most `dgmCheckDegBound D m i / (|F| - 1)`. -/
private theorem toOuterMeasure_dgmStepCheck_le {d D m i : ℕ}
    (h : BoundedPoly F D) (msg : DGMRoundMsg F d D (2 ^ (m - (i + 1))))
    (hfail : ¬ dgmAllIdentities h msg) :
    (Cslib.Probability.PMF.uniformOfFintype Fˣ).toOuterMeasure
      { x : Fˣ | dgmStepCheck d D (2 ^ (m - (i + 1))) (h.poly.eval (x : F)) msg x } ≤
      ((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) := by
  let N := 2 ^ (m - (i + 1))
  have hN : 0 < N := by positivity
  have hB : dgmCheckDegBound D m i = max (2 * D + 1) (max (D + N - 1) (2 * N - 2)) := rfl
  by_cases h1 : ∀ j : Fin (d + 1),
      degCheckPoly D N (msg.oracles (j, 1)).poly (msg.oracles (j, 2)).poly = 0
  · by_cases h2 : h.poly = ∑ j : Fin (d + 1),
        if j.val % 2 = 0 then (msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)
        else Polynomial.X * (msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)
    · have h3 : ∃ j : Fin (d + 1),
          Polynomial.X ^ ((j.val / 2) % N) * (msg.oracles (j, 0)).poly -
            ((msg.oracles (j, 1)).poly +
              quotPolyOfCoeffs ((j.val / 2) % N) (msg.quots j) * (Polynomial.X ^ N - 1)) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hfail ⟨h1, h2, fun j => sub_eq_zero.mp (hall j)⟩
      obtain ⟨j, hj⟩ := h3
      refine toOuterMeasure_uniform_units_le_of_eval_zero hj ?_ fun x hx => ?_
      · rw [hB]
        have hmod : (j.val / 2) % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hN)
        have hX := Polynomial.natDegree_X_pow_le (R := F) ((j.val / 2) % N)
        have hXN : (Polynomial.X ^ N - 1 : Polynomial F).natDegree ≤ N :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le N) (by simp))
        have hor0 := (msg.oracles (j, 0)).natDegree_le
        have hor1 := (msg.oracles (j, 1)).natDegree_le
        have hL : (Polynomial.X ^ ((j.val / 2) % N) * (msg.oracles (j, 0)).poly).natDegree ≤
            D + N - 1 := Polynomial.natDegree_mul_le.trans (by omega)
        have hR : ((msg.oracles (j, 1)).poly +
            quotPolyOfCoeffs ((j.val / 2) % N) (msg.quots j) * (Polynomial.X ^ N - 1)).natDegree ≤
            max (2 * D + 1) (max (D + N - 1) (2 * N - 2)) := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
          by_cases ha0 : (j.val / 2) % N = 0
          · simp [quotPolyOfCoeffs_eq_zero ha0]
          · have hq := natDegree_quotPolyOfCoeffs_le ((j.val / 2) % N) (msg.quots j)
            exact (Polynomial.natDegree_mul_le.trans (by omega)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (hL.trans ((le_max_left _ _).trans (le_max_right _ _))) hR)
      · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        exact sub_eq_zero.mpr (hx.2.2 j)
    · refine toOuterMeasure_uniform_units_le_of_eval_zero (sub_ne_zero.mpr h2) ?_ fun x hx => ?_
      · rw [hB]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((h.natDegree_le.trans (by omega : D ≤ 2 * D + 1)).trans (le_max_left _ _))
          ((Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_).trans (le_max_left _ _)))
        have hcomp : ((msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)).natDegree ≤ 2 * D :=
          Polynomial.natDegree_comp_le.trans (by
            have hX2 := Polynomial.natDegree_X_pow_le (R := F) 2
            have hor := (msg.oracles (j, 1)).natDegree_le; nlinarith)
        split_ifs
        · omega
        · have hX := Polynomial.natDegree_X_le (R := F)
          exact Polynomial.natDegree_mul_le.trans (by omega)
      · simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum]
        exact sub_eq_zero.mpr (hx.2.1.trans (Finset.sum_congr rfl fun j _ => by
          split_ifs <;> simp [Polynomial.eval_comp]))
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    refine toOuterMeasure_uniform_units_le_of_eval_zero hj ?_ fun x hx => ?_
    · rw [hB]
      exact (natDegree_degCheckPoly_le hN (msg.oracles (j, 2)).natDegree_le).trans
        (max_le (by omega) ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (degCheckPoly_eval_eq_zero_iff (msg.oracles (j, 1)).natDegree_le x.ne_zero).mpr (hx.1 j)

private theorem dgm_challenges_split : ∀ (s₁ s₂ : Spec) (τ : Transcript (s₁ ++ s₂)),
    PerChallenge.split s₁ s₂ (Transcript.challenges (s₁ ++ s₂) τ) =
      (Transcript.challenges s₁ (Transcript.split s₁ s₂ τ).1,
        Transcript.challenges s₂ (Transcript.split s₁ s₂ τ).2)
  | [], _, _ => rfl
  | .prover _ _ :: s₁, s₂, τ => dgm_challenges_split s₁ s₂ τ.2
  | .verifier _ :: s₁, s₂, τ => by
    change ((τ.1, (PerChallenge.split s₁ s₂ (Transcript.challenges (s₁ ++ s₂) τ.2)).1),
      (PerChallenge.split s₁ s₂ (Transcript.challenges (s₁ ++ s₂) τ.2)).2) = _
    rw [dgm_challenges_split s₁ s₂ τ.2]; rfl

private theorem dgm_interpret_liftMsgLeft : ∀ (s₁ s₂ : Spec) (τ : Transcript (s₁ ++ s₂))
    (q : MsgQuery s₁),
    OracleComp.interpret (m := Id) (Transcript.answer (s₁ ++ s₂) τ) (liftMsgLeft s₁ s₂ q) =
      Transcript.answer s₁ (Transcript.split s₁ s₂ τ).1 q
  | [], _, _, q => q.elim
  | .prover _ _ :: _, _, _, .inl _ => rfl
  | .prover _ _ :: s₁, s₂, τ, .inr q | .verifier _ :: s₁, s₂, τ, q =>
    (OracleComp.interpret_interpret _ _ _).trans (dgm_interpret_liftMsgLeft s₁ s₂ τ.2 q)

private theorem dgm_interpret_liftMsgRight : ∀ (s₁ s₂ : Spec) (τ : Transcript (s₁ ++ s₂))
    (q : MsgQuery s₂),
    OracleComp.interpret (m := Id) (Transcript.answer (s₁ ++ s₂) τ) (liftMsgRight s₁ s₂ q) =
      Transcript.answer s₂ (Transcript.split s₁ s₂ τ).2 q
  | [], _, _, _ => rfl
  | .prover _ _ :: s₁, s₂, τ, q | .verifier _ :: s₁, s₂, τ, q =>
    (OracleComp.interpret_interpret _ _ _).trans (dgm_interpret_liftMsgRight s₁ s₂ τ.2 q)

private abbrev dgmAnswerAll (s : Spec) (τ : Transcript s) :
    (q : Empty ⊕ MsgQuery s) → (OracleSpec.empty ⊕ₒ msgSpec s) q :=
  OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim) (Transcript.answer s τ)

private theorem dgm_interpret_liftDecisionLeft {α : Type} {s₁ s₂ : Spec}
    (τ : Transcript (s₁ ++ s₂)) (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec s₁) α) :
    OracleComp.interpret (m := Id) (dgmAnswerAll (s₁ ++ s₂) τ) (liftDecisionLeft s₁ s₂ p) =
      OracleComp.interpret (m := Id) (dgmAnswerAll s₁ (Transcript.split s₁ s₂ τ).1) p :=
  (OracleComp.interpret_interpret (m := Id) _ _ _).trans <| congrArg (OracleComp.interpret · p) <|
    funext fun
      | .inl e => e.elim
      | .inr q => (OracleComp.interpret_sumHandler_liftRight _ _ _).trans
          (dgm_interpret_liftMsgLeft s₁ s₂ τ q)

private theorem dgm_interpret_liftDecisionRight {α : Type} {s₁ s₂ : Spec}
    (τ : Transcript (s₁ ++ s₂)) (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec s₂) α) :
    OracleComp.interpret (m := Id) (dgmAnswerAll (s₁ ++ s₂) τ) (liftDecisionRight s₁ s₂ p) =
      OracleComp.interpret (m := Id) (dgmAnswerAll s₂ (Transcript.split s₁ s₂ τ).2) p :=
  (OracleComp.interpret_interpret (m := Id) _ _ _).trans <| congrArg (OracleComp.interpret · p) <|
    funext fun
      | .inl e => e.elim
      | .inr q => (OracleComp.interpret_sumHandler_liftRight _ _ _).trans
          (dgm_interpret_liftMsgRight s₁ s₂ τ q)

private def dgmTranscriptChallenges {d D m : ℕ} :
    (k : ℕ) → Transcript (dgmSpec F d D m k) → Fin k → F
  | 0, _ => Fin.elim0
  | k + 1, τ =>
    let p := Transcript.split (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ
    Fin.snoc (dgmTranscriptChallenges k p.1) p.2.2.2.2.1

private noncomputable def dgmTranscriptH {d D m : ℕ} :
    (k : ℕ) → BoundedPoly F D → Transcript (dgmSpec F d D m k) → BoundedPoly F D
  | 0, h₀, _ => h₀
  | k + 1, _, τ =>
    let p := Transcript.split (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ
    dgmFoldH ⟨p.2.1, p.2.2.1⟩ p.2.2.2.2.1

private noncomputable def dgmTranscriptClaim {d D m : ℕ} (k : ℕ)
    (claim₀ : DGMClaim F D 0) (τ : Transcript (dgmSpec F d D m k)) : DGMClaim F D k :=
  ⟨dgmTranscriptChallenges k τ, dgmTranscriptH k claim₀.h τ⟩

private noncomputable def dgmTranscriptValid {d D m : ℕ} :
    (k : ℕ) → BoundedPoly F D → Transcript (dgmSpec F d D m k) → Bool
  | 0, _, _ => true
  | k + 1, h₀, τ =>
    let p := Transcript.split (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ
    dgmTranscriptValid k h₀ p.1 &&
      decide (dgmStepCheck d D (2 ^ (m - (k + 1)))
        ((dgmTranscriptH k h₀ p.1).poly.eval (p.2.2.2.1 : F))
        ⟨p.2.1, p.2.2.1⟩ p.2.2.2.1)

omit [Fintype F] [DecidableEq F] in
private theorem dgmQueryEvalH_interpret_eq (d D m : ℕ) :
    ∀ (k : ℕ) (h₀ : BoundedPoly F D) (τ : Transcript (dgmSpec F d D m k)) (z : F),
      OracleComp.interpret (m := Id) (dgmAnswerAll (dgmSpec F d D m k) τ)
          (dgmQueryEvalH d D m k h₀ (Transcript.challenges (dgmSpec F d D m k) τ) z) =
        (dgmTranscriptH k h₀ τ).poly.eval z
  | 0, _, _, _ => rfl
  | k + 1, _, τ, z => by
    revert τ; dsimp only [dgmQueryEvalH, dgmTranscriptH, dgmSpec, iterSpec]; intro τ
    erw [dgm_interpret_liftDecisionRight]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, interpret_queryFin]
    have hr : (PerChallenge.split (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1))))
        (Transcript.challenges (iterSpec (fun i => dgmRoundSpec F d D (2 ^ (m - (i + 1)))) k ++
          dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ)).2.2.1 =
        (Transcript.split (dgmSpec F d D m k)
          (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ).2.2.2.2.1 := by
      rw [dgm_challenges_split]; rfl
    rw [hr]
    simp [dgmFoldH, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]; rfl

omit [Fintype F] in
private theorem dgmRoundQueryStep_interpret_eq (d D N : ℕ) (hVal : F)
    (τ₂ : Transcript (dgmRoundSpec F d D N)) :
    OracleComp.interpret (m := Id) (dgmAnswerAll (dgmRoundSpec F d D N) τ₂)
        (dgmRoundQueryStep d D N hVal τ₂.2.2.1) =
      decide (dgmStepCheck d D N hVal ⟨τ₂.1, τ₂.2.1⟩ τ₂.2.2.1) := by
  simp only [dgmRoundQueryStep, OracleComp.interpret_bind, OracleComp.interpret_pure,
    OracleComp.interpret_query, interpret_queryFin]; rfl

omit [Fintype F] in
private theorem dgmQueryChecks_interpret_eq (d D m : ℕ) :
    ∀ (k : ℕ) (h₀ : BoundedPoly F D) (τ : Transcript (dgmSpec F d D m k)),
      OracleComp.interpret (m := Id) (dgmAnswerAll (dgmSpec F d D m k) τ)
          (dgmQueryChecks d D m k h₀ (Transcript.challenges (dgmSpec F d D m k) τ)) =
        if dgmTranscriptValid k h₀ τ then some (dgmTranscriptChallenges k τ) else none
  | 0, _, _ => by simp [dgmQueryChecks, dgmTranscriptValid, dgmTranscriptChallenges]; rfl
  | k + 1, h₀, τ => by
    revert τ; dsimp only [dgmQueryChecks, dgmTranscriptValid, dgmTranscriptChallenges,
      dgmSpec, iterSpec]; intro τ
    erw [OracleComp.interpret_bind, dgm_interpret_liftDecisionLeft]
    let s₁ := dgmSpec F d D m k
    let s₂ := dgmRoundSpec F d D (2 ^ (m - (k + 1)))
    have hsplit :
        (PerChallenge.split s₁ s₂ (Transcript.challenges (s₁ ++ s₂) τ)).1 =
          Transcript.challenges s₁ (Transcript.split s₁ s₂ τ).1 ∧
        (PerChallenge.split s₁ s₂ (Transcript.challenges (s₁ ++ s₂) τ)).2.1 =
          (Transcript.split s₁ s₂ τ).2.2.2.1 ∧
        (PerChallenge.split s₁ s₂ (Transcript.challenges (s₁ ++ s₂) τ)).2.2.1 =
          (Transcript.split s₁ s₂ τ).2.2.2.2.1 := by
      rw [dgm_challenges_split]; exact ⟨rfl, rfl, rfl⟩
    rw [hsplit.1, dgmQueryChecks_interpret_eq d D m k h₀ _]
    dsimp only [s₁, s₂]
    rcases Bool.dichotomy (dgmTranscriptValid k h₀
        (Transcript.split (dgmSpec F d D m k)
          (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ).1) with hv | hv
    · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hv, Bool.true_and, ↓reduceIte]
      dsimp only [Bind.bind]
      erw [OracleComp.interpret_bind, dgm_interpret_liftDecisionLeft,
        hsplit.2.1, dgmQueryEvalH_interpret_eq]
      dsimp only [Bind.bind]
      erw [OracleComp.interpret_bind, dgm_interpret_liftDecisionRight]
      rw [dgmRoundQueryStep_interpret_eq]
      dsimp only [Bind.bind]
      erw [OracleComp.interpret_pure, hsplit.2.2]
      rfl

private theorem dgmVerifier_outputOn_eq (d D m k : ℕ) (claim₀ : DGMClaim F D 0)
    (τ : Transcript (dgmSpec F d D m k)) :
    (dgmVerifier d D m k).outputOn claim₀ τ =
      if dgmTranscriptValid k claim₀.h τ then
        some ⟨dgmTranscriptChallenges k τ, (dgmTranscriptH k claim₀.h τ).poly.eval 0⟩
      else none := by
  change OracleComp.interpret (m := Id) (dgmAnswerAll (dgmSpec F d D m k) τ)
      (dgmVerifierDecide d D m k claim₀ (Transcript.challenges (dgmSpec F d D m k) τ)) = _
  rw [dgmVerifierDecide, OracleComp.interpret_bind, dgmQueryChecks_interpret_eq]
  cases hv : dgmTranscriptValid k claim₀.h τ
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]
    change OracleComp.interpret (m := Id) (dgmAnswerAll (dgmSpec F d D m k) τ)
        (do let s ← dgmQueryEvalH d D m k claim₀.h _ 0; return some _) = _
    rw [OracleComp.interpret_bind, dgmQueryEvalH_interpret_eq]; rfl

omit [Fintype F] [DecidableEq F] in
private theorem dgmHonestRound_ok {w : F} {q d D m i : ℕ} (hi : i < m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hDi : 2 ^ (m - (i + 1)) - 1 ≤ D)
    {claim : DGMClaim F D i} (hrel : dgmRel g f m i claim ()) (x : Fˣ) (r : F) :
    let msg := dgmHonestMsg g f d D m i hDi claim.challenges
    dgmStepCheck d D (2 ^ (m - (i + 1))) (claim.h.poly.eval (x : F)) msg x ∧
      dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ () := by
  let N := 2 ^ (m - (i + 1))
  let msg := dgmHonestMsg g f d D m i hDi claim.challenges
  have hN : 0 < N := by positivity
  have hmonN : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
  have hω : IsPrimitiveRoot (w ^ (2 ^ i)) (2 ^ (m - (i + 1) + 1)) := by
    rw [show m - (i + 1) + 1 = m - i by omega]
    exact isPrimitiveRoot_pow_two_pow hw (by omega)
  have hdeg_mod : ∀ p : Polynomial F, (p %ₘ (Polynomial.X ^ N - 1)).degree < N := fun p =>
    (Polynomial.degree_modByMonic_lt _ hmonN).trans_eq
      (by rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
  refine ⟨⟨fun j => eval_reversePoly hN (hdeg_mod _) x.ne_zero, ?_, fun j => ?_⟩, ?_⟩
  · have hid := dgm_degree_corrected_identity hω hg (fun k => iterFoldPoly (f k) claim.challenges)
    rw [show m - (i + 1) + 1 = m - i by omega] at hid
    have hev := congrArg (Polynomial.eval (x : F)) (hrel.symm.trans hid)
    rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [dgmHonestMsg, Polynomial.eval_comp]
  · have hmod_eq : (Polynomial.X ^ ((j.val / 2) % N) * (msg.oracles (j, 0)).poly) %ₘ
        (Polynomial.X ^ N - 1) = (msg.oracles (j, 1)).poly := by
      have hωN : IsPrimitiveRoot ((w ^ (2 ^ i)) ^ 2) N := by
        have h := isPrimitiveRoot_pow_two_pow hw (show i + 1 ≤ m by omega)
        rwa [pow_succ, pow_mul] at h
      dsimp only [msg, dgmHonestMsg]
      rw [modByMonic_X_pow_sub_one_eq_iff hN hωN]
      intro t
      have hpow1 : (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hωN.pow_eq_one, one_pow]
      have hexp : (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ ((j.val / 2) % N) =
          (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ (j.val / 2) := by
        conv_rhs =>
          rw [← Nat.div_add_mod (j.val / 2) N, pow_add, pow_mul, hpow1, one_pow, one_mul]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_X, eval_modByMonic_X_pow_sub_one hpow1, hexp]
    have hdeg_hp : (msg.oracles (j, 0)).poly.degree < N := by
      dsimp only [msg, dgmHonestMsg]; exact hdeg_mod _
    have hq_id := dgm_shift_quotient_identity (Nat.mod_lt (j.val / 2) hN) hdeg_hp
    dsimp only at hq_id
    rw [hmod_eq] at hq_id
    simpa [msg, dgmHonestMsg] using congrArg (Polynomial.eval (x : F)) hq_id
  · rw [dgmRel]
    have hωN : IsPrimitiveRoot (w ^ (2 ^ (i + 1))) N := isPrimitiveRoot_pow_two_pow hw (by omega)
    have hsnoc : (fun k => iterFoldPoly (f k) (Fin.snoc claim.challenges r)) =
        fun k => foldPoly 2 (iterFoldPoly (f k) claim.challenges) r :=
      funext fun k => iterFoldPoly_snoc (f k) claim.challenges r
    rw [hsnoc, composePoly_foldPoly hg]
    have hdeg_rhs : (dgmFoldH msg r).poly.degree <
        (Polynomial.X ^ N - 1 : Polynomial F).degree := by
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F), dgmFoldH]
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ =>
          (Polynomial.degree_mul_le _ _).trans_lt ?_)
      have hd : (msg.oracles (j, 0)).poly.degree < (N : WithBot ℕ) := by
        dsimp only [msg, dgmHonestMsg]; exact hdeg_mod _
      exact (add_le_add (Polynomial.degree_C_le (a := r ^ j.val)) le_rfl).trans_lt (by simpa)
    rw [← (Polynomial.modByMonic_eq_self_iff hmonN).mpr hdeg_rhs,
      modByMonic_X_pow_sub_one_eq_iff hN hωN]
    intro t
    have hpow1 : ((w ^ (2 ^ (i + 1))) ^ t.val) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hωN.pow_eq_one, one_pow]
    rw [Polynomial.eval_finsetSum, dgmFoldH, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, msg, dgmHonestMsg]
    exact congrArg _ (eval_modByMonic_X_pow_sub_one hpow1 _).symm

private theorem dgmProverAux_support {w : F} {q d D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    ∀ k ≤ m, ∀ (claim₀ : DGMClaim F D 0), dgmRel g f m 0 claim₀ () →
      ∀ res ∈ (plainLaw (dgmProverAux g f d D m hD k claim₀ >>=
        runStrategy (dgmSpec F d D m k) (dgmSamplers d D m k))).support,
        dgmTranscriptValid k claim₀.h res.1 ∧
          dgmTranscriptChallenges k res.1 = res.2.1.challenges ∧
          dgmTranscriptH k claim₀.h res.1 = res.2.1.h ∧
          dgmRel g f m k res.2.1 ()
  | 0, _, claim₀, hrel₀, res, hres => by
    revert res; dsimp only [dgmSpec, iterSpec]; intro res hres
    change res ∈ (PMF.pure ((), (claim₀, ()))).support at hres
    rw [PMF.support_pure, Set.mem_singleton_iff] at hres; subst hres
    exact ⟨rfl, funext fun j => Fin.elim0 j, rfl, hrel₀⟩
  | k + 1, hk, claim₀, hrel₀, res, hres => by
    let s₁ := dgmSpec F d D m k
    let s₂ := dgmRoundSpec F d D (2 ^ (m - (k + 1)))
    revert res; dsimp only [dgmSpec, iterSpec]; intro res hres
    change res ∈ (plainLaw ((do
        let st ← dgmProverAux g f d D m hD k claim₀
        ProverStrategy.append s₁ s₂ st (fun xw => dgmRoundStrategy g f d D m hD k xw.1)) >>=
      runStrategy (s₁ ++ s₂) (PerChallenge.append s₁ s₂ (dgmSamplers d D m k)
        (ProbComp.uniform Fˣ, ProbComp.uniform F, ())))).support at hres
    rw [bind_assoc, plainLaw_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨st, hst, hres''⟩ := hres
    rw [plainLaw_run_append, PMF.mem_support_bind_iff] at hres''
    obtain ⟨⟨τ₁, xw⟩, h1, hres'''⟩ := hres''
    rw [PMF.mem_support_map_iff] at hres'''
    obtain ⟨⟨τ₂, out⟩, h2, rfl⟩ := hres'''
    obtain ⟨hv1, hc1, hh1, hrel1⟩ := dgmProverAux_support hw hg f hD k (by omega) claim₀ hrel₀
      (τ₁, xw) (by rw [plainLaw_bind, PMF.mem_support_bind_iff]; exact ⟨st, hst, h1⟩)
    simp only [s₂, dgmRoundSpec, dgmRoundStrategy, runStrategy, bind_assoc, pure_bind,
      plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h2
    obtain ⟨x, _, r, _, h2eq⟩ := h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2eq
    have hDi : 2 ^ (m - (k + 1)) - 1 ≤ D := by
      have hpow : 2 ^ (m - (k + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hok := dgmHonestRound_ok (by omega : k < m) hw hg f hDi hrel1 x r
    dsimp only at hok
    have hv_step : dgmTranscriptValid (k + 1) claim₀.h (Transcript.append s₁ s₂ τ₁
        ((dgmHonestMsg g f d D m k hDi xw.1.challenges).oracles,
          (dgmHonestMsg g f d D m k hDi xw.1.challenges).quots, x, r, ())) = true := by
      dsimp only [dgmTranscriptValid]; rw [Spec.Transcript.split_append]
      exact Bool.and_eq_true_iff.mpr ⟨hv1, decide_eq_true (by simpa [hh1] using hok.1)⟩
    refine ⟨hv_step, ?_, ?_, hok.2⟩
    · dsimp only [dgmTranscriptChallenges]; rw [Spec.Transcript.split_append]; simp [hc1]
    · dsimp only [dgmTranscriptH]; rw [Spec.Transcript.split_append]

/-- **Single-round completeness of Protocol 3 (`proto:dgm`, `main.tex:708-714`)**. -/
theorem dgmRound_complete {w : F} {q d D m i : ℕ} (hi : i < m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmRound g f d D m hD i).Complete World.plain
      (dgmRel g f m i) (dgmRel g f m (i + 1)) 0 := by
  intro claim _ hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [dgmRound, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
    PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun x =>
    Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun hnot => by
        have hDi : 2 ^ (m - (i + 1)) - 1 ≤ D := by
          have hpow : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hok := dgmHonestRound_ok hi hw hg f hDi hrel x r
        exact hnot (And.intro (by
          change (if dgmStepCheck d D (2 ^ (m - (i + 1))) (claim.h.poly.eval (x : F))
            (dgmHonestMsg g f d D m i hDi claim.challenges) x then
              some (⟨Fin.snoc claim.challenges r,
                dgmFoldH (dgmHonestMsg g f d D m i hDi claim.challenges) r⟩ :
                DGMClaim F D (i + 1)) else none) = _
          split_ifs with hchk
          · rfl
          · exact absurd hok.1 hchk) hok.2)

/-- Output relation for early-stopped `k ≤ m` rounds of Protocol 3 (`main.tex:779-782`):
there exists `h : BoundedPoly F D` satisfying `dgmRel g f m k` at challenges `out.challenges`
whose evaluation at `0` equals `out.s`. -/
def dgmEarlyOutputRel {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (D m k : ℕ) : DGMOutput F k → Unit → Prop :=
  fun out _ => ∃ h : BoundedPoly F D, dgmRel g f m k ⟨out.challenges, h⟩ () ∧ out.s = h.poly.eval 0

/-- **Early-stopped completeness of Protocol 3 (`main.tex:779-782`)**: for any `k ≤ m`, `k` rounds
of `dgmReduction` have perfect completeness (error `0`) from `dgmRel g f m 0` to
`dgmEarlyOutputRel g f D m k`. -/
theorem dgmEarlyStop_complete {w : F} {q d D m k : ℕ} (hk : k ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmReduction g f d D m hD k).Complete World.plain
      (dgmRel g f m 0) (dgmEarlyOutputRel g f D m k) 0 := by
  classical
  intro claim₀ _ hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply]
  refine le_of_eq (tsum_eq_zero_iff.mpr fun e => ?_)
  rw [Set.indicator_apply]
  split_ifs with he
  · by_contra hp0
    have hesupp : e ∈ (plainLaw ((dgmReduction g f d D m hD k).prover claim₀ () >>=
        runStrategy (dgmSpec F d D m k) (dgmSamplers d D m k))).support := by
      rwa [PMF.mem_support_iff]
    dsimp only [dgmReduction] at hesupp
    rw [bind_assoc, plainLaw_bind, PMF.mem_support_bind_iff] at hesupp
    obtain ⟨st, hst, he2⟩ := hesupp
    rw [plainLaw_bindLeaf_pure_run, PMF.mem_support_map_iff] at he2
    obtain ⟨⟨τ, xw⟩, h1, rfl⟩ := he2
    obtain ⟨hv, hc, hh, hrelk⟩ := dgmProverAux_support hw hg f hD k hk claim₀ hrel (τ, xw)
      (by rw [plainLaw_bind, PMF.mem_support_bind_iff]; exact ⟨st, hst, h1⟩)
    apply he; refine ⟨?_, ⟨xw.1.h, by simpa using hrelk, rfl⟩⟩
    change (dgmVerifier d D m k).outputOn claim₀ τ = some _
    rw [dgmVerifier_outputOn_eq]; simp only [hv, ↓reduceIte, hc, hh]
  · rfl

/-- **Proposition 2 — Perfect Completeness** (`prop:dgm`, `main.tex:694, 708-714`): for input
polynomials `f_k` of degree `< 2 ^ m`, `m` rounds of Protocol 3 have perfect completeness
(error `0`) from `dgmRel g f m 0` to `dgmOutputRel m g f`. -/
theorem prop_dgm_complete {w : F} {q d D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hf : ∀ k, (f k).degree < (2 ^ m : ℕ))
    (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmReduction g f d D m hD m).Complete World.plain
      (dgmRel g f m 0) (dgmOutputRel m g f) 0 := by
  intro claim₀ _ hrel
  refine (MeasureTheory.measure_mono fun e he => ?_).trans
    (dgmEarlyStop_complete le_rfl hw hg f hD claim₀ () hrel)
  intro ⟨hout, h, hrelh, hs⟩
  apply he
  refine ⟨hout, ?_⟩
  have hC := (dgmRel_last_iff g f m hf ⟨e.result.1.challenges, h⟩).mp hrelh
  rw [dgmOutputRel, hs, hC, Polynomial.eval_C]

/-- Per-round error tuple for `k` rounds of Protocol 3 (`dgmSpec F d D m k`). -/
noncomputable def dgmErrors (d D m : ℕ) (k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (dgmSpec F d D m k) :=
  PerChallenge.iterate (fun i =>
    (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ),
      ((d : ℝ≥0∞) / Fintype.card F, ()))) k

omit [DecidableEq F] in
private theorem dgmErrors_sum (d D m k : ℕ) :
    PerChallenge.sum (dgmSpec F d D m k) (dgmErrors (F := F) d D m k) =
      ∑ i ∈ Finset.range k,
        (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
          (d : ℝ≥0∞) / Fintype.card F) := by
  rw [dgmErrors, PerChallenge.sum_iterate]
  exact Finset.sum_congr rfl fun i _ => by simp [PerChallenge.sum]

private def dgmRoundState {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m i : ℕ) (claim : DGMClaim F D i) :
    Prefix (dgmRoundSpec F d D (2 ^ (m - (i + 1)))) → Prop
  | none => dgmRel g f m i claim ()
  | some (_, none) => dgmRel g f m i claim ()
  | some (_, some (_, none)) => dgmRel g f m i claim ()
  | some (oracles, some (quots, some (x, none))) =>
    let N := 2 ^ (m - (i + 1))
    let msg : DGMRoundMsg F d D N := ⟨oracles, quots⟩
    dgmRel g f m i claim () ∨
      (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧ ¬ dgmAllIdentities claim.h msg)
  | some (oracles, some (quots, some (x, some (r, _)))) =>
    let N := 2 ^ (m - (i + 1))
    let msg : DGMRoundMsg F d D N := ⟨oracles, quots⟩
    dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
      (¬ dgmAllIdentities claim.h msg ∨
        dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ ())

private def dgmRoundWins {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m i : ℕ) (claim : DGMClaim F D i)
    (τ : Transcript (dgmRoundSpec F d D (2 ^ (m - (i + 1))))) : Prop :=
  let N := 2 ^ (m - (i + 1))
  let msg : DGMRoundMsg F d D N := ⟨τ.1, τ.2.1⟩
  dgmStepCheck d D N (claim.h.poly.eval (τ.2.2.1 : F)) msg τ.2.2.1 ∧
    (¬ dgmAllIdentities claim.h msg ∨
      dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges τ.2.2.2.1, dgmFoldH msg τ.2.2.2.1⟩ ())

private theorem dgmRound_rbrFrom {w : F} {q d D m i : ℕ} (hi : i < m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (claim : DGMClaim F D i) :
    RbrFrom (dgmRoundSpec F d D (2 ^ (m - (i + 1))))
      (ProbComp.uniform Fˣ, ProbComp.uniform F, ())
      ((((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ),
        ((d : ℝ≥0∞) / Fintype.card F, ())))
      (dgmRoundState g f d D m i claim)
      (dgmRoundWins g f d D m i claim) := by
  let N := 2 ^ (m - (i + 1))
  have hN : 0 < N := by positivity
  have hω : IsPrimitiveRoot (w ^ (2 ^ i)) (2 ^ (m - (i + 1) + 1)) := by
    rw [show m - (i + 1) + 1 = m - i by omega]
    exact isPrimitiveRoot_pow_two_pow hw (by omega)
  have hωN : IsPrimitiveRoot (w ^ (2 ^ (i + 1))) N := isPrimitiveRoot_pow_two_pow hw (by omega)
  refine ⟨fun hS _ => hS, fun oracles => ⟨fun hS _ => hS, fun quots => ⟨?_, fun x => ⟨?_, ?_⟩⟩⟩⟩
  · intro hS
    dsimp only [dgmRoundState] at hS
    let msg : DGMRoundMsg F d D N := ⟨oracles, quots⟩
    change (ProbComp.eval (ProbComp.uniform Fˣ)).toOuterMeasure
      { x : Fˣ | dgmRel g f m i claim () ∨
          (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
            ¬ dgmAllIdentities claim.h msg) } ≤ _
    rw [ProbComp.eval_uniform]
    by_cases hall : dgmAllIdentities claim.h msg
    · have hemp : { x : Fˣ | dgmRel g f m i claim () ∨
          (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
            ¬ dgmAllIdentities claim.h msg) } = ∅ := by ext x; simp [hS, hall]
      rw [hemp]; simp
    · refine (MeasureTheory.measure_mono fun x hx => ?_).trans
        (toOuterMeasure_dgmStepCheck_le claim.h msg hall)
      exact (hx.resolve_left hS).1
  · intro hS
    let msg : DGMRoundMsg F d D N := ⟨oracles, quots⟩
    change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
      { r : F | dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
          (¬ dgmAllIdentities claim.h msg ∨
            dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ ()) } ≤ _
    rw [ProbComp.eval_uniform]
    by_cases hchk : dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x
    · have hnotrel : ¬ dgmRel g f m i claim () := fun h => hS (Or.inl h)
      have hall : dgmAllIdentities claim.h msg := by
        by_contra hfail
        exact hS (Or.inr ⟨hchk, hfail⟩)
      obtain ⟨h1, h2, h3⟩ := hall
      have hdeg_hj : ∀ j : Fin (d + 1), (msg.oracles (j, 1)).poly.degree < N :=
        fun j => degree_lt_of_degCheckPoly_eq_zero hN (msg.oracles (j, 1)).natDegree_le (h1 j)
      have h2N : 2 * N = 2 ^ (m - i) := by rw [show m - i = m - (i + 1) + 1 by omega, pow_succ']
      have hmon2N : (Polynomial.X ^ (2 ^ (m - i)) - 1 : Polynomial F).Monic :=
        monic_X_pow_sub_one (by positivity)
      let ps : Fin 2 → Polynomial F := fun r =>
        ∑ j : Fin (d + 1), if j.val % 2 = r.val then (msg.oracles (j, 1)).poly else 0
      have hsplit_h : claim.h.poly =
          (ps 0).comp (Polynomial.X ^ 2) + Polynomial.X * (ps 1).comp (Polynomial.X ^ 2) := by
        rw [h2]; simp only [ps, Polynomial.sum_comp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.mod_two_eq_zero_or_one j.val with hm2 | hm2 <;> simp [hm2]
      have huniq := evenPart_oddPart_unique hsplit_h.symm
      have hdeg_h : claim.h.poly.degree < (2 ^ (m - i) : ℕ) := by
        have hrec : reconstructPoly 2 ps = claim.h.poly := by
          rw [hsplit_h]; simp [reconstructPoly, Fin.sum_univ_two]
        rw [← h2N, ← hrec]
        refine degree_reconstructPoly_lt (by omega : 0 < 2) fun r =>
          (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_)
        split_ifs <;> [exact hdeg_hj j; (rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe N)]
      let fi (k : Fin q) := iterFoldPoly (f k) claim.challenges
      let gj (j : ℕ) := MvPolynomial.aeval
        (fun kb : Fin q × Bool => if kb.2 then oddPart (fi kb.1) else evenPart (fi kb.1))
        (lineExpansionCoeff g j)
      have hne_pt : ∃ t₀ : Fin N, ∃ j₀ : Fin (d + 1),
          (msg.oracles (j₀, 0)).poly.eval ((w ^ (2 ^ (i + 1))) ^ t₀.val) ≠
            (gj j₀.val).eval ((w ^ (2 ^ (i + 1))) ^ t₀.val) := by
        by_contra hall_eq; push Not at hall_eq; apply hnotrel
        have hmod_self : claim.h.poly %ₘ (Polynomial.X ^ (2 ^ (m - i)) - 1) = claim.h.poly :=
          (Polynomial.modByMonic_eq_self_iff hmon2N).mpr <| by
            rwa [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by positivity) (1 : F)]
        rw [dgmRel, ← hmod_self, modByMonic_X_pow_sub_one_eq_iff (by positivity)
          (isPrimitiveRoot_pow_two_pow hw (by omega))]
        have hiff := (eval_eq_on_roots_iff_even_odd hω (composePoly g fi) claim.h.poly).mpr ?_
        · intro a; exact hiff ⟨a.val, lt_of_lt_of_eq a.isLt (congrArg (2 ^ ·) (by omega))⟩
        · have hevod := evenPart_oddPart_composePoly hg fi
          have hnode : ∀ t : Fin N, ((w ^ (2 ^ i)) ^ 2) ^ t.val = (w ^ (2 ^ (i + 1))) ^ t.val :=
            fun t => by rw [← pow_mul, ← pow_mul, pow_succ]; ring_nf
          have hrel_hj : ∀ (j : Fin (d + 1)) (t : Fin N),
              (msg.oracles (j, 1)).poly.eval (((w ^ (2 ^ i)) ^ 2) ^ t.val) =
                (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ (j.val / 2) *
                  (msg.oracles (j, 0)).poly.eval (((w ^ (2 ^ i)) ^ 2) ^ t.val) := by
            intro j t
            have hpow1 : (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ N = 1 := by
              rw [hnode, ← pow_mul, mul_comm, pow_mul, hωN.pow_eq_one, one_pow]
            have hexp : (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ ((j.val / 2) % N) =
                (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ (j.val / 2) := by
              conv_rhs => rw [← Nat.div_add_mod (j.val / 2) N, pow_add, pow_mul, hpow1,
                one_pow, one_mul]
            have hev := congrArg (Polynomial.eval (((w ^ (2 ^ i)) ^ 2) ^ t.val)) (h3 j)
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one] at hev
            change (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ ((j.val / 2) % N) * _ = _ + _ *
              ((((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ N - 1) at hev
            rw [hpow1, sub_self, mul_zero, add_zero, hexp] at hev; exact hev.symm
          constructor <;> intro t
          · rw [hevod.1, ← huniq.1, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
              ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.val_zero]
            split_ifs <;> [ (rw [hrel_hj j t, hnode, hall_eq t j]; simp [gj]); simp ]
          · rw [hevod.2, ← huniq.2, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
              ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.val_one]
            split_ifs <;> [ (rw [hrel_hj j t, hnode, hall_eq t j]; simp [gj]); simp ]
      obtain ⟨t₀, j₀, hne_j₀⟩ := hne_pt
      let pt : F := (w ^ (2 ^ (i + 1))) ^ t₀.val
      let polyOf : (Fin (d + 1) → F) → Polynomial F := fun c =>
        ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
      have hcoeff : ∀ c, (polyOf c).coeff j₀.val = c j₀ := fun c => by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hne
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, (Fin.val_ne_of_ne hne).symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hdegOf : ∀ c, (polyOf c).natDegree ≤ d := fun c =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp j.isLt))
      have hAB_ne : polyOf (fun j => (msg.oracles (j, 0)).poly.eval pt) ≠
          polyOf (fun j => (gj j.val).eval pt) := fun heq => hne_j₀ <| by
        have hc := congrArg (fun p : Polynomial F => p.coeff j₀.val) heq
        rwa [hcoeff, hcoeff] at hc
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
        hAB_ne (hdegOf _) (hdegOf _) fun r hr => ?_
      have hrel' := hr.2.resolve_left (not_not.mpr ⟨h1, h2, h3⟩)
      rw [dgmRel] at hrel'
      have hpow1 : pt ^ N = 1 := by
        rw [show pt = (w ^ (2 ^ (i + 1))) ^ t₀.val from rfl, ← pow_mul, mul_comm, pow_mul,
          hωN.pow_eq_one, one_pow]
      have hev := congrArg (Polynomial.eval pt) hrel'
      rw [eval_modByMonic_X_pow_sub_one hpow1,
        show (fun k => iterFoldPoly (f k) (Fin.snoc claim.challenges r)) =
          fun k => foldPoly 2 (fi k) r from funext fun k => iterFoldPoly_snoc _ _ _,
        composePoly_foldPoly hg, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at hev
      have hevalOf : ∀ c, (polyOf c).eval r = ∑ j : Fin (d + 1), r ^ j.val * c j := fun c => by
        simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hfold_eval : (∑ j : Fin (d + 1), r ^ j.val * (msg.oracles (j, 0)).poly.eval pt) =
          (dgmFoldH msg r).poly.eval pt := by
        simp only [dgmFoldH, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hevalOf, hevalOf, hfold_eval, ← hev]
      exact Finset.sum_congr rfl fun j _ => by simp [gj]
    · simp [hchk]
  · exact fun r hS hwin => hS hwin

private def dgmStageState {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) : (k : ℕ) → DGMClaim F D 0 → Prefix (dgmSpec F d D m k) → Prop
  | 0, claim₀, _ => dgmRel g f m 0 claim₀ ()
  | k + 1, claim₀, p =>
    compState (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1))))
      (dgmStageState g f d D m k claim₀)
      (fun τ₁ p₂ => dgmTranscriptValid k claim₀.h τ₁ ∧
        dgmRoundState g f d D m k (dgmTranscriptClaim k claim₀ τ₁) p₂) p

private def dgmStageWins {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) : (k : ℕ) → DGMClaim F D 0 → Transcript (dgmSpec F d D m k) → Prop
  | 0, claim₀, _ => dgmRel g f m 0 claim₀ ()
  | k + 1, claim₀, τ =>
    let p := Transcript.split (dgmSpec F d D m k) (dgmRoundSpec F d D (2 ^ (m - (k + 1)))) τ
    dgmTranscriptValid k claim₀.h p.1 ∧
      dgmRoundWins g f d D m k (dgmTranscriptClaim k claim₀ p.1) p.2

private theorem dgmRbrFrom_mono : ∀ {s : Spec} {smp : PerChallenge ProbComp s}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {S : Prefix s → Prop}
    {wins wins' : Transcript s → Prop},
    (∀ τ, wins' τ → wins τ) → RbrFrom s smp ε S wins → RbrFrom s smp ε S wins'
  | [], _, _, _, _, _, hmono, h => fun hS hw => h hS (hmono () hw)
  | .prover _ _ :: _, _, _, _, _, _, hmono, h =>
    ⟨h.1, fun m => dgmRbrFrom_mono (fun τ hw => hmono (m, τ) hw) (h.2 m)⟩
  | .verifier _ :: _, _, _, _, _, _, hmono, h =>
    ⟨h.1, fun c => dgmRbrFrom_mono (fun τ hw => hmono (c, τ) hw) (h.2 c)⟩

private theorem dgmStage_rbr {w : F} {q d D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) :
    ∀ k ≤ m, ∀ (claim₀ : DGMClaim F D 0),
      RbrFrom (dgmSpec F d D m k) (dgmSamplers d D m k) (dgmErrors (F := F) d D m k)
        (dgmStageState g f d D m k claim₀) (dgmStageWins g f d D m k claim₀) ∧
      (¬ dgmRel g f m 0 claim₀ () →
        ¬ dgmStageState g f d D m k claim₀ (Prefix.empty (dgmSpec F d D m k)))
  | 0, _, claim₀ => ⟨fun hS hw => hS hw, fun h => h⟩
  | k + 1, hk, claim₀ => by
    obtain ⟨ihRbr, ihEmpty⟩ := dgmStage_rbr hw hg f k (by omega) claim₀
    let s₁ := dgmSpec F d D m k
    let s₂ := dgmRoundSpec F d D (2 ^ (m - (k + 1)))
    let next : Transcript s₁ → Prefix s₂ → Prop := fun τ₁ p₂ =>
      dgmTranscriptValid k claim₀.h τ₁ ∧
        dgmRoundState g f d D m k (dgmTranscriptClaim k claim₀ τ₁) p₂
    have hjunc : ∀ τ₁, ¬ dgmStageWins g f d D m k claim₀ τ₁ → ¬ next τ₁ (Prefix.empty s₂) := by
      intro τ₁ hnw ⟨hv, hrel⟩; dsimp only [next, s₂, Prefix.empty, dgmRoundState] at hrel
      apply hnw
      cases k with
      | zero => rwa [show dgmTranscriptClaim 0 claim₀ τ₁ = claim₀ from
          DGMClaim.ext (funext fun i => Fin.elim0 i) rfl] at hrel
      | succ k' =>
        obtain ⟨hv1, hv2⟩ := Bool.and_eq_true_iff.mp hv
        exact ⟨hv1, of_decide_eq_true hv2, Or.inr hrel⟩
    refine ⟨RbrFrom.congr (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (rbrFrom_append s₁ s₂ (dgmSamplers d D m k) (ProbComp.uniform Fˣ, ProbComp.uniform F, ())
        (dgmErrors d D m k)
        ((((dgmCheckDegBound D m k : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ),
          ((d : ℝ≥0∞) / Fintype.card F, ())))
        (dgmStageState g f d D m k claim₀) (dgmStageWins g f d D m k claim₀)
        next (fun τ₁ τ₂ => dgmTranscriptValid k claim₀.h τ₁ ∧
          dgmRoundWins g f d D m k (dgmTranscriptClaim k claim₀ τ₁) τ₂)
        ihRbr hjunc fun τ₁ => by
          by_cases hv : dgmTranscriptValid k claim₀.h τ₁ = true
          · exact RbrFrom.congr (fun _ => by simp [next, hv]) (fun _ => by simp [hv])
              (dgmRound_rbrFrom (by omega : k < m) hw hg f (dgmTranscriptClaim k claim₀ τ₁))
          · exact RbrFrom.congr (fun _ => by simp [next, hv]) (fun _ => by simp [hv])
              (rbrFrom_false s₂ (ProbComp.uniform Fˣ, ProbComp.uniform F, ()) _)),
      fun hnot => not_compState_empty ihRbr hjunc (ihEmpty hnot)⟩

/-- **Single-round round-by-round soundness of Protocol 3 (`proto:dgm`, `main.tex:715-744`)**:
on a false input claim, Step 2 accepts with probability at most
`dgmCheckDegBound D m i / (|F| - 1)` over `x : Fˣ`, and Step 3 produces a true next claim with
probability at most `d / |F|` over `r : F`. -/
theorem dgmRound_rbrSound {w : F} {q d D m i : ℕ} (hi : i < m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmRound g f d D m hD i).verifier.RbrSound
      (language (dgmRel g f m i)) (language (dgmRel g f m (i + 1)))
      (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ),
        ((d : ℝ≥0∞) / Fintype.card F, ())) := by
  let N := 2 ^ (m - (i + 1))
  refine ⟨fun claim p => match p with
    | none => dgmRel g f m i claim ()
    | some (_, none) => dgmRel g f m i claim ()
    | some (msg, some (x, none)) =>
      dgmRel g f m i claim () ∨
        (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧ ¬ dgmAllIdentities claim.h msg)
    | some (msg, some (x, some (r, _))) =>
      dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
        dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ (),
    fun claim hx h => hx ⟨(), h⟩, fun claim => ⟨fun hS _ => hS, fun msg => ?_⟩⟩
  have h12 := ((dgmRound_rbrFrom hi hw hg f claim).2 msg.oracles).2 msg.quots
  refine ⟨h12.1, fun x => ⟨fun hS => ?_, fun r hS ⟨claim', ⟨_, hrel'⟩, hout⟩ => ?_⟩⟩
  · refine (MeasureTheory.measure_mono fun r hr => ?_).trans ((h12.2 x).1 hS)
    exact ⟨hr.1, Or.inr hr.2⟩
  · change (if dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x then
      some ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ else none) = some claim' at hout
    split_ifs at hout with hchk
    obtain rfl := Option.some.inj hout
    exact hS ⟨hchk, hrel'⟩

/-- **Round-by-round soundness of Protocol 3 (`proto:dgm`, `main.tex:715-744`)** for the full
black-box `dgmVerifier`: for `1 ≤ m` and input polynomials `f_k` of degree `< 2 ^ m`, each round
`i < m` has verification error `dgmCheckDegBound D m i / (|F| - 1)` over `x_i : Fˣ` and folding
error `d / |F|` over `r_i : F`. -/
theorem dgmVerifier_rbrSound {w : F} {q d D m : ℕ} (hm : 1 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hf : ∀ k, (f k).degree < (2 ^ m : ℕ)) :
    (dgmVerifier d D m m).RbrSound
      (language (dgmRel g f m 0)) (language (dgmOutputRel m g f))
      (dgmErrors (F := F) d D m m) := by
  rcases m with _ | m'; · omega
  refine ⟨dgmStageState g f d D (m' + 1) (m' + 1), ?_, fun claim₀ => ?_⟩
  · intro claim₀ hnot; exact (dgmStage_rbr hw hg f (m' + 1) le_rfl claim₀).2 fun h => hnot ⟨(), h⟩
  · refine dgmRbrFrom_mono (fun τ hwin => ?_) (dgmStage_rbr hw hg f (m' + 1) le_rfl claim₀).1
    rcases hwin with ⟨out, hout_lang, hout⟩
    rw [dgmVerifier_outputOn_eq] at hout
    by_cases hv : dgmTranscriptValid (m' + 1) claim₀.h τ = true
    · simp only [hv, ↓reduceIte] at hout
      obtain rfl := Option.some.inj hout
      dsimp only [dgmStageWins, dgmRoundWins]
      obtain ⟨hv1, hv2⟩ := Bool.and_eq_true_iff.mp hv
      refine ⟨hv1, of_decide_eq_true hv2, ?_⟩
      by_cases hall : dgmAllIdentities
          (dgmTranscriptH m' claim₀.h (Transcript.split _ _ τ).1)
          ⟨(Transcript.split _ _ τ).2.1, (Transcript.split _ _ τ).2.2.1⟩
      · right
        let p := Transcript.split (dgmSpec F d D (m' + 1) m')
          (dgmRoundSpec F d D (2 ^ ((m' + 1) - (m' + 1)))) τ
        let msg : DGMRoundMsg F d D (2 ^ ((m' + 1) - (m' + 1))) := ⟨p.2.1, p.2.2.1⟩
        have hN1 : (2 ^ ((m' + 1) - (m' + 1)) : ℕ) = 1 := by simp
        have h_eq : ∀ j : Fin (d + 1), (msg.oracles (j, 0)).poly = (msg.oracles (j, 1)).poly :=
          fun j => by
            have h3 := hall.2.2 j
            have hmod0 : (j.val / 2) % 2 ^ ((m' + 1) - (m' + 1)) = 0 := by rw [hN1, Nat.mod_one]
            rw [quotPolyOfCoeffs_eq_zero hmod0, zero_mul, add_zero] at h3
            rwa [hmod0, pow_zero, one_mul] at h3
        have hdeg_fold : (dgmTranscriptH (m' + 1) claim₀.h τ).poly.degree < (1 : ℕ) := by
          change (dgmFoldH msg p.2.2.2.2.1).poly.degree < (1 : ℕ)
          rw [dgmFoldH]
          refine (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe 1)).mpr fun j _ =>
              (Polynomial.degree_mul_le _ _).trans_lt ?_)
          have hdj : (msg.oracles (j, 0)).poly.degree < (1 : WithBot ℕ) := by
            rw [h_eq j]
            simpa [hN1] using degree_lt_of_degCheckPoly_eq_zero (by positivity)
              (msg.oracles (j, 1)).natDegree_le (hall.1 j)
          exact (add_le_add (Polynomial.degree_C_le (a := p.2.2.2.2.1 ^ j.val)) le_rfl).trans_lt
            (by simpa)
        have hnat0 : (dgmTranscriptH (m' + 1) claim₀.h τ).poly.natDegree ≤ 0 := by
          by_cases hp0 : (dgmTranscriptH (m' + 1) claim₀.h τ).poly = 0
          · simp [hp0]
          · rw [Polynomial.degree_eq_natDegree hp0] at hdeg_fold
            exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg_fold)
        obtain ⟨_, hrel_out⟩ := hout_lang; rw [dgmOutputRel] at hrel_out
        refine (dgmRel_last_iff g f (m' + 1) hf (dgmTranscriptClaim (m' + 1) claim₀ τ)).mpr ?_
        have hC' := Polynomial.eq_C_of_natDegree_le_zero hnat0
        have hC_eval : ((dgmTranscriptH (m' + 1) claim₀.h τ).poly).coeff 0 =
            (dgmTranscriptH (m' + 1) claim₀.h τ).poly.eval 0 := by
          conv_rhs => rw [hC', Polynomial.eval_C]
        change (dgmTranscriptH (m' + 1) claim₀.h τ).poly = _; dsimp only [dgmTranscriptClaim]
        rw [hC', hC_eval, ← hrel_out]
      · exact Or.inl hall
    · simp only [hv] at hout; cases hout

/-- **Proposition 2 — Soundness** (`prop:dgm`, `main.tex:695, 715-744`): for `1 ≤ m` and input
polynomials `f_k` of degree `< 2 ^ m`, `m` rounds of Protocol 3 are sound from `R`
(`dgmRel g f m 0`) to `R'` (`dgmOutputRel m g f`) with total error
`∑ i < m, (dgmCheckDegBound D m i / (|F| - 1) + d / |F|)`. -/
theorem prop_dgm_sound {w : F} {q d D m : ℕ} (hm : 1 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hf : ∀ k, (f k).degree < (2 ^ m : ℕ))
    (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmReduction g f d D m hD m).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (dgmRel g f m 0)) (language (dgmOutputRel m g f))
      (∑ i ∈ Finset.range m,
        (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
          (d : ℝ≥0∞) / Fintype.card F)) := by
  have hsound := (dgmVerifier_rbrSound (d := d) (D := D) hm hw hg f hf).sound
  simpa only [dgmReduction, dgmErrors_sum] using hsound

/-- **Proposition 2 — Simplified `O(m (D + d) / |F|) ⊆ O(d m D / |F|)` Soundness Corollary**
(`prop:dgm`, `main.tex:695`): whenever `1 ≤ m`, `∀ k, deg(f_k) < 2 ^ m`, and `2 ^ m - 1 ≤ D`,
`m` rounds of Protocol 3 reduce `R` to `R'` (`dgmOutputRel`) with soundness error at most
`m * ((2 * D + 1) / (|F| - 1) + d / |F|)`. -/
theorem prop_dgm_sound_of_degBound_ge {w : F} {q d D m : ℕ} (hm : 1 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hf : ∀ k, (f k).degree < (2 ^ m : ℕ))
    (hD : 2 ^ m - 1 ≤ D) :
    (dgmReduction g f d D m (by
      have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
      omega) m).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (dgmRel g f m 0)) (language (dgmOutputRel m g f))
      (m * (((2 * D + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
        (d : ℝ≥0∞) / Fintype.card F)) := by
  intro x hx α P
  refine (prop_dgm_sound hm hw hg f hf
    (le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)) 1) hD)
    x hx α P).trans <| (Finset.sum_le_sum fun i hi => ?_).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hilt : i < m := Finset.mem_range.mp hi
  have hN : 2 * 2 ^ (m - (i + 1)) ≤ 2 ^ m := by
    calc 2 * 2 ^ (m - (i + 1)) = 2 ^ (m - (i + 1) + 1) := (pow_succ' 2 _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  gcongr
  exact_mod_cast (by rw [dgmCheckDegBound]; exact max_le le_rfl (max_le (by omega) (by omega)))

/-- **Proposition 2 — Communication & Query Complexity Metrics** (`main.tex:698-702`):
across `m` rounds, Protocol 3 sends `3 * (d + 1) * m` polynomial oracles (`O(d m)`), at most
`m * (d * (d + 1))` field elements (`O(d² m)`), and at most `6 * (d + 1) * m` verifier oracle
queries (`O(d m)`, proved in `dgmVerifierDecide_queryBounded`). -/
theorem prop_dgm_metrics (d m : ℕ) :
    Fintype.card (Fin (d + 1) × Fin 3) * m = 3 * (d + 1) * m ∧
    (∑ i ∈ Finset.range m, ∑ j : Fin (d + 1), (j.val / 2) % 2 ^ (m - (i + 1))) ≤
      m * ((d + 1) * d) := by
  refine ⟨by simp [mul_comm], ?_⟩
  calc ∑ i ∈ Finset.range m, ∑ j : Fin (d + 1), (j.val / 2) % 2 ^ (m - (i + 1))
      ≤ ∑ _i ∈ Finset.range m, ∑ _j : Fin (d + 1), d :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ =>
          ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans (Nat.lt_succ_iff.mp j.isLt)
    _ = m * ((d + 1) * d) := by simp [Finset.sum_const, smul_eq_mul]

end DGMProtocol

/-! ### Formalization Note witness: degree-check root count on `ZMod 7` (`main.tex:723`) -/

section DGMWitness

/-- Concrete witness (`main.tex:723`): over `ZMod 7` (`|F| = 7`, `m = 1`, `N = 1`, `D = 2`),
there exist polynomials `h, c` of degree `≤ D = 2` with `h.degree = 2 ≥ N = 1` (violating the
degree bound) whose degree-check equation `c(x) = x^(N - 1) * h(x⁻¹)` nevertheless holds at
`2 * D = 4 > D = 2` distinct nonzero points `x ∈ {1, 2, 3, 4} ⊂ (ZMod 7)ˣ` (acceptance
probability `4 / 6 = 2 * D / (|F| - 1) > D / (|F| - 1)`). -/
theorem dgm_degree_check_root_count_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (h c : BoundedPoly F 2),
      Fintype.card F = 7 ∧
      ¬ (h.poly.degree < (1 : ℕ)) ∧
      4 ≤ (Finset.univ.filter fun x : Fˣ =>
        c.poly.eval (x : F) = (x : F) ^ (1 - 1) * h.poly.eval (x : F)⁻¹).card := by
  have hne : (1 : ZMod 7) ≠ 0 ∧ (2 : ZMod 7) ≠ 0 ∧ (3 : ZMod 7) ≠ 0 ∧
      (4 : ZMod 7) ≠ 0 := by decide
  have hu_ne : ∀ i j : Fin 4, i ≠ j →
      (![1, 2, 3, 4] : Fin 4 → ZMod 7) i ≠ ![1, 2, 3, 4] j := by decide
  have hchk : (1 : ZMod 7) ^ 2 + 4 * 1 = 4 * 1 ^ 2 + 1 ∧
      (2 : ZMod 7) ^ 2 + 4 * 2 = 4 * 4 ^ 2 + 4 ∧ (3 : ZMod 7) ^ 2 + 4 * 3 = 4 * 5 ^ 2 + 5 ∧
      (4 : ZMod 7) ^ 2 + 4 * 4 = 4 * 2 ^ 2 + 2 := by decide
  have hcard : Fintype.card (ZMod 7) = 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hinv : (1 : ZMod 7)⁻¹ = 1 ∧ (2 : ZMod 7)⁻¹ = 4 ∧
      (3 : ZMod 7)⁻¹ = 5 ∧ (4 : ZMod 7)⁻¹ = 2 :=
    ⟨inv_one, inv_eq_of_mul_eq_one_right (show (2 : ZMod 7) * 4 = 1 by decide +revert),
      inv_eq_of_mul_eq_one_right (show (3 : ZMod 7) * 5 = 1 by decide +revert),
      inv_eq_of_mul_eq_one_right (show (4 : ZMod 7) * 2 = 1 by decide +revert)⟩
  let hp : Polynomial (ZMod 7) := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.X
  let cp : Polynomial (ZMod 7) := Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X
  have hdeg_hp : hp.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)) (by simp))
  have hdeg_cp : cp.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_X_pow_le 2) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  refine ⟨ZMod 7, inferInstance, inferInstance, inferInstance, ⟨hp, hdeg_hp⟩, ⟨cp, hdeg_cp⟩,
    hcard, ?_, ?_⟩
  · intro hlt
    have hc2 : hp.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      (hlt.trans_le (WithBot.coe_le_coe.mpr (by omega)))
    exact hne.2.2.2 (by simpa [hp, Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc2)
  · let u : Fin 4 → (ZMod 7)ˣ :=
      ![Units.mk0 1 hne.1, Units.mk0 2 hne.2.1, Units.mk0 3 hne.2.2.1, Units.mk0 4 hne.2.2.2]
    have hu_inj : Function.Injective u := fun i j hij => by_contra fun hij_ne =>
      hu_ne i j hij_ne
        (by have h := congrArg Units.val hij; fin_cases i <;> fin_cases j <;> exact h)
    calc 4 = (Finset.univ.image u).card := by
          rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
      _ ≤ _ := Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cp, hp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        fin_cases i
        · simpa [u, hinv] using hchk.1
        · simpa [u, hinv] using hchk.2.1
        · simpa [u, hinv] using hchk.2.2.1
        · simpa [u, hinv] using hchk.2.2.2

end DGMWitness

end Papers.arxiv_2505_00554
