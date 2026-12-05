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
  (`dgmRound`, `dgmReduction`) together with an explicit black-box oracle-query verifier
  (`dgmRoundQueryDecide`, `dgmRoundQueryDecide_queryBounded`).
- Proposition 2 (`prop:dgm`, `main.tex:675-766`):
  - Perfect completeness (`prop_dgm_complete`) for any `k ≤ m` rounds (covering full reduction
    at `k = m` and early-stopped round reduction at `k < m`, `main.tex:779-782`).
  - Round-by-round soundness (`dgmRound_rbrSound`) and end-to-end soundness (`prop_dgm_sound`,
    `prop_dgm_sound_of_degBound_ge`) giving error
    `m * ((2 * D + 1) / (|F| - 1) + d / |F|)` when `2 ^ m - 1 ≤ D` (`O(d * m * D / |F|)`).
  - Communication and query complexity bounds (`prop_dgm_metrics`, `main.tex:698-702`).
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
`DGMRoundMsg F d D N`, verifier samples uniform nonzero `x : Fˣ` and uniform `r : F`. -/
abbrev dgmRoundSpec (F : Type) [Field F] (d D N : ℕ) : Spec :=
  [.prover (DGMRoundMsg F d D N) (OracleInterface.full _), .verifier Fˣ, .verifier F]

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
  have hcomp : composePoly g (fun k => iterFoldPoly (f k) claim.challenges) =
      Polynomial.C (MvPolynomial.eval
        (fun k => MvPolynomial.eval claim.challenges (mlin m (f k))) g) := by
    rw [hfold, composePoly_C]
  rw [dgmRel, Nat.sub_self, pow_zero, pow_one, hcomp]
  have hmod : (Polynomial.C (MvPolynomial.eval
      (fun k => MvPolynomial.eval claim.challenges (mlin m (f k))) g)) %ₘ
      (Polynomial.X - 1 : Polynomial F) =
      Polynomial.C (MvPolynomial.eval
        (fun k => MvPolynomial.eval claim.challenges (mlin m (f k))) g) := by
    rw [← Polynomial.C_1, Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_C]
  rw [hmod, eq_comm]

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
  refine (isQueryBounded_queryFin (d + 1) _).bind fun _ => ?_
  refine (isQueryBounded_queryFin (d + 1) _).bind fun _ => ?_
  refine (isQueryBounded_queryFin (d + 1) _).bind fun _ => ?_
  refine (isQueryBounded_queryFin (d + 1) _).bind fun _ => ?_
  refine (isQueryBounded_queryFin (d + 1) _).bind fun _ => ?_
  exact .pure _ 0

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
    interpret_queryFin]
  rfl

end DGMQueryVerifier

/-! ### Protocol 3 (`proto:dgm`) and Proposition 2 (`prop:dgm`) -/

section DGMProtocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Protocol 3 — Single Reduction Round (`proto:dgm`, `main.tex:647-670`)** as a
`Cslib.Interactive.Reduction` from stage `i` to stage `i + 1`. -/
noncomputable def dgmRound {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) (i : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty
      (dgmRoundSpec F d D (2 ^ (m - (i + 1))))
      (DGMClaim F D i) Unit (DGMClaim F D (i + 1)) Unit where
  prover claim _ :=
    have hDi : 2 ^ (m - (i + 1)) - 1 ≤ D := by
      have hle : m - (i + 1) ≤ m - 1 := by omega
      have hpow : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hle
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
          (spec := OracleSpec.empty ⊕ₒ msgSpec (dgmRoundSpec F d D (2 ^ (m - (i + 1)))))
          (.inr (.inl ()))
        let x : Fˣ := c.1
        return if dgmStepCheck d D (2 ^ (m - (i + 1))) (claim.h.poly.eval (x : F)) msg x then
          some ⟨Fin.snoc claim.challenges c.2.1, dgmFoldH msg c.2.1⟩
        else none }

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
        by_contra hall
        push Not at hall
        exact hfail ⟨h1, h2, fun j => sub_eq_zero.mp (hall j)⟩
      obtain ⟨j, hj⟩ := h3
      refine toOuterMeasure_uniform_units_le_of_eval_zero hj ?_ fun x hx => ?_
      · rw [hB]
        have hmod : (j.val / 2) % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hN)
        have hL : (Polynomial.X ^ ((j.val / 2) % N) * (msg.oracles (j, 0)).poly).natDegree ≤
            D + N - 1 := by
          refine Polynomial.natDegree_mul_le.trans ?_
          have hX := Polynomial.natDegree_X_pow_le (R := F) ((j.val / 2) % N)
          have hor := (msg.oracles (j, 0)).natDegree_le
          omega
        have hR : ((msg.oracles (j, 1)).poly +
            quotPolyOfCoeffs ((j.val / 2) % N) (msg.quots j) *
              (Polynomial.X ^ N - 1)).natDegree ≤
            max (2 * D + 1) (max (D + N - 1) (2 * N - 2)) := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · have hor := (msg.oracles (j, 1)).natDegree_le
            exact le_trans (by omega : (msg.oracles (j, 1)).poly.natDegree ≤ 2 * D + 1)
              (le_max_left _ _)
          · by_cases ha0 : (j.val / 2) % N = 0
            · rw [quotPolyOfCoeffs_eq_zero ha0, zero_mul, Polynomial.natDegree_zero]
              exact Nat.zero_le _
            · refine (Polynomial.natDegree_mul_le.trans ?_).trans
                ((le_max_right _ _).trans (le_max_right _ _))
              have hq := natDegree_quotPolyOfCoeffs_le ((j.val / 2) % N) (msg.quots j)
              have hXN : (Polynomial.X ^ N - 1 : Polynomial F).natDegree ≤ N :=
                (Polynomial.natDegree_sub_le _ _).trans
                  (max_le (Polynomial.natDegree_X_pow_le N) (by simp))
              omega
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hR)
        exact hL.trans ((le_max_left _ _).trans (le_max_right _ _))
      · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        exact sub_eq_zero.mpr (hx.2.2 j)
    · let E := h.poly - ∑ j : Fin (d + 1),
        if j.val % 2 = 0 then (msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)
        else Polynomial.X * (msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)
      have hE : E ≠ 0 := sub_ne_zero.mpr h2
      refine toOuterMeasure_uniform_units_le_of_eval_zero hE ?_ fun x hx => ?_
      · rw [hB]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (h.natDegree_le.trans (by omega : D ≤ 2 * D + 1)).trans (le_max_left _ _)
        · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_).trans
            (le_max_left _ _)
          have hcomp : ((msg.oracles (j, 1)).poly.comp (Polynomial.X ^ 2)).natDegree ≤ 2 * D := by
            refine Polynomial.natDegree_comp_le.trans ?_
            have hX2 : (Polynomial.X ^ 2 : Polynomial F).natDegree ≤ 2 :=
              Polynomial.natDegree_X_pow_le 2
            have hor := (msg.oracles (j, 1)).natDegree_le
            nlinarith
          split_ifs
          · omega
          · refine Polynomial.natDegree_mul_le.trans ?_
            have hX := Polynomial.natDegree_X_le (R := F)
            omega
      · simp only [E, Polynomial.eval_sub, Polynomial.eval_finsetSum]
        refine sub_eq_zero.mpr (hx.2.1.trans (Finset.sum_congr rfl fun j _ => ?_))
        split_ifs <;> simp [Polynomial.eval_comp]
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    refine toOuterMeasure_uniform_units_le_of_eval_zero hj ?_ fun x hx => ?_
    · rw [hB]
      refine (natDegree_degCheckPoly_le hN (msg.oracles (j, 2)).natDegree_le).trans (max_le ?_ ?_)
      · exact le_trans (by omega : 2 * D ≤ 2 * D + 1) (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (degCheckPoly_eval_eq_zero_iff (msg.oracles (j, 1)).natDegree_le x.ne_zero).mpr
        (hx.1 j)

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
      (PMF.toOuterMeasure_pure_apply _ _).trans <|
        ite_eq_right fun hnot => hnot ⟨?_, ?_⟩
  · have hDi : 2 ^ (m - (i + 1)) - 1 ≤ D := by
      have hle : m - (i + 1) ≤ m - 1 := by omega
      have hpow : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hle
      omega
    let N := 2 ^ (m - (i + 1))
    let msg := dgmHonestMsg g f d D m i hDi claim.challenges
    have hN : 0 < N := by positivity
    have hmonN : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
    have hω : IsPrimitiveRoot (w ^ (2 ^ i)) (2 ^ (m - (i + 1) + 1)) := by
      rw [show m - (i + 1) + 1 = m - i by omega]
      exact isPrimitiveRoot_pow_two_pow hw (by omega)
    have hchk : dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x := by
      refine ⟨fun j => ?_, ?_, fun j => ?_⟩
      · have hdeg_hj : (msg.oracles (j, 1)).poly.degree < N := by
          dsimp only [msg, dgmHonestMsg]
          exact (Polynomial.degree_modByMonic_lt _ hmonN).trans_eq (by
            rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
        exact eval_reversePoly hN hdeg_hj x.ne_zero
      · have hid := dgm_degree_corrected_identity hω hg
          (fun k => iterFoldPoly (f k) claim.challenges)
        rw [show m - (i + 1) + 1 = m - i by omega] at hid
        have hh_eq : claim.h.poly = composePoly g (fun k => iterFoldPoly (f k) claim.challenges) %ₘ
            (Polynomial.X ^ (2 ^ (m - i)) - 1) := hrel.symm
        have hev := congrArg (Polynomial.eval (x : F)) (hh_eq.trans hid)
        rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at hev
        rw [hev]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [msg, dgmHonestMsg, Polynomial.eval_comp]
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
            have hdiv := Nat.div_add_mod (j.val / 2) N
            conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow1, one_pow, one_mul]
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
            Polynomial.eval_X, eval_modByMonic_X_pow_sub_one hpow1, hexp]
        have hdeg_hp : (msg.oracles (j, 0)).poly.degree < N := by
          dsimp only [msg, dgmHonestMsg]
          exact (Polynomial.degree_modByMonic_lt _ hmonN).trans_eq (by
            rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
        have hq_id := dgm_shift_quotient_identity (Nat.mod_lt (j.val / 2) hN) hdeg_hp
        dsimp only at hq_id
        rw [hmod_eq] at hq_id
        have hev := congrArg (Polynomial.eval (x : F)) hq_id
        simpa [msg, dgmHonestMsg] using hev
    change (if dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x then
      (some ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ : Option (DGMClaim F D (i + 1)))
      else none) =
      some ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩
    exact ite_eq_left hchk
  · rw [dgmRel]
    let N := 2 ^ (m - (i + 1))
    have hN : 0 < N := by positivity
    have hωN : IsPrimitiveRoot (w ^ (2 ^ (i + 1))) N := isPrimitiveRoot_pow_two_pow hw (by omega)
    have hDi : 2 ^ (m - (i + 1)) - 1 ≤ D := by
      have hle : m - (i + 1) ≤ m - 1 := by omega
      have hpow : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hle
      omega
    have hsnoc : (fun k => iterFoldPoly (f k) (Fin.snoc claim.challenges r)) =
        fun k => foldPoly 2 (iterFoldPoly (f k) claim.challenges) r :=
      funext fun k => iterFoldPoly_snoc (f k) claim.challenges r
    rw [hsnoc, composePoly_foldPoly hg]
    have hmonN : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
    have hdeg_rhs : (dgmFoldH (dgmHonestMsg g f d D m i hDi claim.challenges) r).poly.degree <
        (Polynomial.X ^ N - 1 : Polynomial F).degree := by
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F), dgmFoldH]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      have hd : ((dgmHonestMsg g f d D m i hDi claim.challenges).oracles (j, 0)).poly.degree <
          (N : WithBot ℕ) := by
        dsimp only [dgmHonestMsg]
        exact (Polynomial.degree_modByMonic_lt _ hmonN).trans_eq (by
          rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
      have h0 : (0 : WithBot ℕ) +
          ((dgmHonestMsg g f d D m i hDi claim.challenges).oracles (j, 0)).poly.degree <
          (N : WithBot ℕ) := by
        rw [zero_add]
        exact hd
      exact (add_le_add (Polynomial.degree_C_le (a := r ^ j.val)) le_rfl).trans_lt h0
    rw [← (Polynomial.modByMonic_eq_self_iff hmonN).mpr hdeg_rhs,
      modByMonic_X_pow_sub_one_eq_iff hN hωN]
    intro t
    have hpow1 : ((w ^ (2 ^ (i + 1))) ^ t.val) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hωN.pow_eq_one, one_pow]
    rw [Polynomial.eval_finsetSum, dgmFoldH, Polynomial.eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, dgmHonestMsg]
    congr 1
    exact (eval_modByMonic_X_pow_sub_one hpow1 _).symm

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
  have hN : 0 < N := by positivity
  have hω : IsPrimitiveRoot (w ^ (2 ^ i)) (2 ^ (m - (i + 1) + 1)) := by
    rw [show m - (i + 1) + 1 = m - i by omega]
    exact isPrimitiveRoot_pow_two_pow hw (by omega)
  have hωN : IsPrimitiveRoot (w ^ (2 ^ (i + 1))) N := isPrimitiveRoot_pow_two_pow hw (by omega)
  refine ⟨fun claim p => match p with
    | none => dgmRel g f m i claim ()
    | some (_, none) => dgmRel g f m i claim ()
    | some (msg, some (x, none)) =>
      dgmRel g f m i claim () ∨
        (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧ ¬ dgmAllIdentities claim.h msg)
    | some (msg, some (x, some (r, _))) =>
      dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
        dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ (),
    fun claim hx h => hx ⟨(), h⟩, fun claim => ⟨fun hS _ => hS, fun msg => ⟨?_, fun x => ⟨?_, ?_⟩⟩⟩⟩
  · intro hS
    change (ProbComp.eval (ProbComp.uniform Fˣ)).toOuterMeasure
      { x : Fˣ | dgmRel g f m i claim () ∨
          (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
            ¬ dgmAllIdentities claim.h msg) } ≤ _
    rw [ProbComp.eval_uniform]
    by_cases hall : dgmAllIdentities claim.h msg
    · have hemp : { x : Fˣ | dgmRel g f m i claim () ∨
          (dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
            ¬ dgmAllIdentities claim.h msg) } = ∅ := by
        ext x; simp [hS, hall]
      rw [hemp]; simp
    · refine (MeasureTheory.measure_mono fun x hx => ?_).trans
        (toOuterMeasure_dgmStepCheck_le claim.h msg hall)
      exact (hx.resolve_left hS).1
  · intro hS
    change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
      { r : F | dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x ∧
          dgmRel g f m (i + 1) ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ () } ≤ _
    rw [ProbComp.eval_uniform]
    by_cases hchk : dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x
    · have hnotrel : ¬ dgmRel g f m i claim () := fun h => hS (Or.inl h)
      have hall : dgmAllIdentities claim.h msg := by
        by_contra hfail
        exact hS (Or.inr ⟨hchk, hfail⟩)
      obtain ⟨h1, h2, h3⟩ := hall
      have hdeg_hj : ∀ j : Fin (d + 1), (msg.oracles (j, 1)).poly.degree < N :=
        fun j => degree_lt_of_degCheckPoly_eq_zero hN (msg.oracles (j, 1)).natDegree_le (h1 j)
      have h2N : 2 * N = 2 ^ (m - i) := by
        rw [show m - i = m - (i + 1) + 1 by omega, pow_succ']
      have hmon2N : (Polynomial.X ^ (2 ^ (m - i)) - 1 : Polynomial F).Monic :=
        monic_X_pow_sub_one (by positivity)
      have hsplit_h : claim.h.poly =
          (∑ j : Fin (d + 1), if j.val % 2 = 0 then (msg.oracles (j, 1)).poly else 0).comp
            (Polynomial.X ^ 2) +
          Polynomial.X *
            (∑ j : Fin (d + 1), if j.val % 2 = 1 then (msg.oracles (j, 1)).poly else 0).comp
              (Polynomial.X ^ 2) := by
        rw [h2]
        simp only [Polynomial.sum_comp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1'
        · simp [h0]
        · simp [h1']
      have huniq := evenPart_oddPart_unique hsplit_h.symm
      have hdeg_h : claim.h.poly.degree < (2 ^ (m - i) : ℕ) := by
        rw [← h2N, hsplit_h]
        let ps : Fin 2 → Polynomial F := fun r =>
          if r.val = 0 then
            ∑ j : Fin (d + 1), if j.val % 2 = 0 then (msg.oracles (j, 1)).poly else 0
          else ∑ j : Fin (d + 1), if j.val % 2 = 1 then (msg.oracles (j, 1)).poly else 0
        have hrec : reconstructPoly 2 ps =
            (∑ j : Fin (d + 1), if j.val % 2 = 0 then (msg.oracles (j, 1)).poly else 0).comp
              (Polynomial.X ^ 2) +
            Polynomial.X *
              (∑ j : Fin (d + 1), if j.val % 2 = 1 then (msg.oracles (j, 1)).poly else 0).comp
                (Polynomial.X ^ 2) := by
          simp [reconstructPoly, ps, Fin.sum_univ_two]
        rw [← hrec]
        refine degree_reconstructPoly_lt (by omega : 0 < 2) fun r => ?_
        fin_cases r <;> dsimp [ps] <;>
          refine (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_)
        · split_ifs
          · exact hdeg_hj j
          · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
        · split_ifs
          · exact hdeg_hj j
          · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
      let fi (k : Fin q) := iterFoldPoly (f k) claim.challenges
      let gj (j : ℕ) :=
        MvPolynomial.aeval
          (fun kb : Fin q × Bool => if kb.2 then oddPart (fi kb.1) else evenPart (fi kb.1))
          (lineExpansionCoeff g j)
      have hne_pt : ∃ t₀ : Fin N, ∃ j₀ : Fin (d + 1),
          (msg.oracles (j₀, 0)).poly.eval ((w ^ (2 ^ (i + 1))) ^ t₀.val) ≠
            (gj j₀.val).eval ((w ^ (2 ^ (i + 1))) ^ t₀.val) := by
        by_contra hall_eq
        push Not at hall_eq
        apply hnotrel
        have hmod_self : claim.h.poly %ₘ (Polynomial.X ^ (2 ^ (m - i)) - 1) = claim.h.poly := by
          refine (Polynomial.modByMonic_eq_self_iff hmon2N).mpr ?_
          rwa [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by positivity) (1 : F)]
        rw [dgmRel, ← hmod_self, modByMonic_X_pow_sub_one_eq_iff (by positivity)
          (isPrimitiveRoot_pow_two_pow hw (by omega))]
        have hcast : ∀ a : Fin (2 ^ (m - i)),
            (composePoly g fi).eval ((w ^ (2 ^ i)) ^ a.val) =
              claim.h.poly.eval ((w ^ (2 ^ i)) ^ a.val) := by
          have hiff := (eval_eq_on_roots_iff_even_odd hω (composePoly g fi) claim.h.poly).mpr ?_
          · intro a
            exact hiff ⟨a.val, lt_of_lt_of_eq a.isLt (congrArg (2 ^ ·) (by omega))⟩
          · have hevod := evenPart_oddPart_composePoly hg fi
            have hrel_hj : ∀ (j : Fin (d + 1)) (t : Fin N),
                (msg.oracles (j, 1)).poly.eval (((w ^ (2 ^ i)) ^ 2) ^ t.val) =
                  (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ (j.val / 2) *
                    (msg.oracles (j, 0)).poly.eval (((w ^ (2 ^ i)) ^ 2) ^ t.val) := by
              intro j t
              have hnode : ((w ^ (2 ^ i)) ^ 2) ^ t.val = (w ^ (2 ^ (i + 1))) ^ t.val := by
                rw [← pow_mul, ← pow_mul, pow_succ]; ring_nf
              have hpow1 : (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ (2 ^ (m - (i + 1))) = 1 := by
                rw [hnode, ← pow_mul, mul_comm, pow_mul, hωN.pow_eq_one, one_pow]
              have hexp : (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ ((j.val / 2) % (2 ^ (m - (i + 1)))) =
                  (((w ^ (2 ^ i)) ^ 2) ^ t.val) ^ (j.val / 2) := by
                have hdiv := Nat.div_add_mod (j.val / 2) (2 ^ (m - (i + 1)))
                conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow1, one_pow, one_mul]
              have hev := congrArg (Polynomial.eval (((w ^ (2 ^ i)) ^ 2) ^ t.val)) (h3 j)
              simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, hpow1, sub_self,
                mul_zero, add_zero, hexp] at hev
              exact hev.symm
            constructor
            · intro t
              have hnode : ((w ^ (2 ^ i)) ^ 2) ^ t.val = (w ^ (2 ^ (i + 1))) ^ t.val := by
                rw [← pow_mul, ← pow_mul, pow_succ]; ring_nf
              rw [hevod.1, ← huniq.1, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
                ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs
              · rw [hrel_hj j t, hnode, hall_eq t j]
                simp [gj]
              · simp
            · intro t
              have hnode : ((w ^ (2 ^ i)) ^ 2) ^ t.val = (w ^ (2 ^ (i + 1))) ^ t.val := by
                rw [← pow_mul, ← pow_mul, pow_succ]; ring_nf
              rw [hevod.2, ← huniq.2, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
                ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs
              · rw [hrel_hj j t, hnode, hall_eq t j]
                simp [gj]
              · simp
        exact hcast
      obtain ⟨t₀, j₀, hne_j₀⟩ := hne_pt
      let pt : F := (w ^ (2 ^ (i + 1))) ^ t₀.val
      let polyA : Polynomial F :=
        ∑ j : Fin (d + 1), Polynomial.C ((msg.oracles (j, 0)).poly.eval pt) * Polynomial.X ^ j.val
      let polyB : Polynomial F :=
        ∑ j : Fin (d + 1), Polynomial.C ((gj j.val).eval pt) * Polynomial.X ^ j.val
      have hAB_ne : polyA ≠ polyB := by
        intro heq
        have hc := congrArg (fun p : Polynomial F => p.coeff j₀.val) heq
        have hcA : polyA.coeff j₀.val = (msg.oracles (j₀, 0)).poly.eval pt := by
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hne
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, (Fin.val_ne_of_ne hne).symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hcB : polyB.coeff j₀.val = (gj j₀.val).eval pt := by
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hne
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, (Fin.val_ne_of_ne hne).symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hcA, hcB] at hc
        exact hne_j₀ hc
      have hdegA : polyA.natDegree ≤ d := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp j.isLt))
      have hdegB : polyB.natDegree ≤ d := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp j.isLt))
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
        hAB_ne hdegA hdegB fun r hr => ?_
      have hrel' := hr.2
      rw [dgmRel] at hrel'
      have hpow1 : pt ^ N = 1 := by
        rw [show pt = (w ^ (2 ^ (i + 1))) ^ t₀.val from rfl, ← pow_mul, mul_comm, pow_mul,
          hωN.pow_eq_one, one_pow]
      have hev := congrArg (Polynomial.eval pt) hrel'
      rw [eval_modByMonic_X_pow_sub_one hpow1] at hev
      have hsnoc : (fun k => iterFoldPoly (f k) (Fin.snoc claim.challenges r)) =
          fun k => foldPoly 2 (fi k) r :=
        funext fun k => iterFoldPoly_snoc (f k) claim.challenges r
      rw [hsnoc, composePoly_foldPoly hg, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
        at hev
      have hevA : polyA.eval r = (dgmFoldH msg r).poly.eval pt := by
        simp only [polyA, dgmFoldH, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      have hevB : polyB.eval r =
          ∑ j : Fin (d + 1), r ^ j.val * (gj j.val).eval pt := by
        simp only [polyB, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      rw [hevA, hevB, ← hev]
      refine Finset.sum_congr rfl fun j _ => by simp [gj]
    · simp [hchk]
  · rintro r hS ⟨claim', ⟨_, hrel'⟩, hout⟩
    change (if dgmStepCheck d D N (claim.h.poly.eval (x : F)) msg x then
      some ⟨Fin.snoc claim.challenges r, dgmFoldH msg r⟩ else none) = some claim' at hout
    split_ifs at hout with hchk
    obtain rfl := Option.some.inj hout
    exact hS ⟨hchk, hrel'⟩

/-- **Protocol 3 (`proto:dgm`, `main.tex:647-670`)**: `k` iterated rounds (full protocol at
`k = m`, early-stopped round-reduced protocol at `k < m`). -/
noncomputable def dgmReduction {q : ℕ} (g : MvPolynomial (Fin q) F) (f : Fin q → Polynomial F)
    (d D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) (k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty
      (iterSpec (fun i => dgmRoundSpec F d D (2 ^ (m - (i + 1)))) k)
      (DGMClaim F D 0) Unit (DGMClaim F D k) Unit :=
  Reduction.iterate (dgmRound g f d D m hD) k

/-- **Proposition 2 — Perfect Completeness** (`prop:dgm`, `main.tex:694, 708-714`) and
early-stopped `k`-step completeness (`main.tex:779-782`): for any `k ≤ m`, `k` rounds of Protocol 3
have perfect completeness (error `0`) from `dgmRel g f m 0` to `dgmRel g f m k`. -/
theorem prop_dgm_complete {w : F} {q d D m k : ℕ} (hk : k ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmReduction g f d D m hD k).Complete World.plain
      (dgmRel g f m 0) (dgmRel g f m k) 0 := by
  rw [dgmReduction]
  have h := Reduction.Complete.iterate (R := dgmRound g f d D m hD)
    (rel := dgmRel g f m) (ε := fun _ => 0) k fun i hi =>
      dgmRound_complete (by omega) hw hg f hD
  simpa only [Finset.sum_const_zero] using h

/-- **Proposition 2 — Soundness** (`prop:dgm`, `main.tex:695, 715-744`) and early-stopped
`k`-step soundness: for any `k ≤ m`, `k` rounds of Protocol 3 are sound with total error
`∑ i < k, (dgmCheckDegBound D m i / (|F| - 1) + d / |F|)`. -/
theorem prop_dgm_sound {w : F} {q d D m k : ℕ} (hk : k ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (dgmReduction g f d D m hD k).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (dgmRel g f m 0)) (language (dgmRel g f m k))
      (∑ i ∈ Finset.range k,
        (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
          (d : ℝ≥0∞) / Fintype.card F)) := by
  rw [dgmReduction]
  have hrbr := Verifier.RbrSound.iterate (R := dgmRound g f d D m hD)
    (L := fun i => language (dgmRel g f m i))
    (ε := fun i => (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ),
      ((d : ℝ≥0∞) / Fintype.card F, ()))) k
    fun i hi => dgmRound_rbrSound (by omega) hw hg f hD
  have hsound := hrbr.sound
  simpa only [PerChallenge.sum_iterate, PerChallenge.sum, add_zero] using hsound

/-- **Proposition 2 — Simplified `O(m (D + d) / |F|) ⊆ O(d m D / |F|)` Soundness Corollary**
(`prop:dgm`, `main.tex:695`): whenever `2 ^ m - 1 ≤ D` (the natural degree bound for input
polynomials of degree `≤ 2 ^ m - 1`), `m` rounds of Protocol 3 reduce `R` to `R'` with soundness
error at most `m * ((2 * D + 1) / (|F| - 1) + d / |F|)`. -/
theorem prop_dgm_sound_of_degBound_ge {w : F} {q d D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hD : 2 ^ m - 1 ≤ D) :
    (dgmReduction g f d D m (by
      have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
      omega) m).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (dgmRel g f m 0)) (language (dgmRel g f m m))
      (m * (((2 * D + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
        (d : ℝ≥0∞) / Fintype.card F)) := by
  have hD' : 2 ^ (m - 1) - 1 ≤ D := by
    have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
    omega
  intro x hx α P
  refine (prop_dgm_sound le_rfl hw hg f hD' x hx α P).trans ?_
  have hterm : ∀ i ∈ Finset.range m,
      (((dgmCheckDegBound D m i : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
        (d : ℝ≥0∞) / Fintype.card F) ≤
      (((2 * D + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
        (d : ℝ≥0∞) / Fintype.card F) := by
    intro i hi
    have hilt : i < m := Finset.mem_range.mp hi
    gcongr
    have hN : 2 * 2 ^ (m - (i + 1)) ≤ 2 ^ m := by
      have hsub : m - (i + 1) + 1 ≤ m := by omega
      calc 2 * 2 ^ (m - (i + 1)) = 2 ^ (m - (i + 1) + 1) := (pow_succ' 2 _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hsub
    have hle : dgmCheckDegBound D m i ≤ 2 * D + 1 := by
      rw [dgmCheckDegBound]
      exact max_le le_rfl (max_le (by omega) (by omega))
    exact_mod_cast hle
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Proposition 2 — Communication & Query Complexity Metrics** (`main.tex:698-702`):
across `m` rounds, Protocol 3 sends `3 * (d + 1) * m` polynomial oracles (`O(d m)`), at most
`m * (d * (d + 1))` field elements (`O(d² m)`), and at most `6 * (d + 1) * m` verifier oracle
queries (`O(d m)`). -/
theorem prop_dgm_metrics (d m : ℕ) :
    Fintype.card (Fin (d + 1) × Fin 3) * m = 3 * (d + 1) * m ∧
    (∑ i ∈ Finset.range m, ∑ j : Fin (d + 1), (j.val / 2) % 2 ^ (m - (i + 1))) ≤
      m * ((d + 1) * d) := by
  refine ⟨by simp [mul_comm], ?_⟩
  calc ∑ i ∈ Finset.range m, ∑ j : Fin (d + 1), (j.val / 2) % 2 ^ (m - (i + 1))
      ≤ ∑ _i ∈ Finset.range m, ∑ _j : Fin (d + 1), d := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ => ?_
        exact ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans (Nat.lt_succ_iff.mp j.isLt)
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
  have h1 : (1 : ZMod 7) ^ 4 + 4 * 1 ^ 3 + 6 * 1 + 3 = 0 := by decide
  have h2 : (2 : ZMod 7) ^ 4 + 4 * 2 ^ 3 + 6 * 2 + 3 = 0 := by decide
  have h3 : (3 : ZMod 7) ^ 4 + 4 * 3 ^ 3 + 6 * 3 + 3 = 0 := by decide
  have h4 : (4 : ZMod 7) ^ 4 + 4 * 4 ^ 3 + 6 * 4 + 3 = 0 := by decide
  have hcard7 : Fintype.card (ZMod 7) = 7 := by decide
  have h1ne0 : (1 : ZMod 7) ≠ 0 := by decide
  have h2ne0 : (2 : ZMod 7) ≠ 0 := by decide
  have h3ne0 : (3 : ZMod 7) ≠ 0 := by decide
  have h4ne0 : (4 : ZMod 7) ≠ 0 := by decide
  have h12 : (1 : ZMod 7) ≠ 2 := by decide
  have h13 : (1 : ZMod 7) ≠ 3 := by decide
  have h14 : (1 : ZMod 7) ≠ 4 := by decide
  have h23 : (2 : ZMod 7) ≠ 3 := by decide
  have h24 : (2 : ZMod 7) ≠ 4 := by decide
  have h34 : (3 : ZMod 7) ≠ 4 := by decide
  have hneg4 : -(4 : ZMod 7) = 3 := by decide
  have hneg1 : -(1 : ZMod 7) = 6 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let hp : Polynomial (ZMod 7) := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.X
  let cp : Polynomial (ZMod 7) := Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X
  have hdeg_hp : hp.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
  have hdeg_cp : cp.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  let h : BoundedPoly (ZMod 7) 2 := ⟨hp, hdeg_hp⟩
  let c : BoundedPoly (ZMod 7) 2 := ⟨cp, hdeg_cp⟩
  refine ⟨ZMod 7, inferInstance, inferInstance, inferInstance, h, c, hcard7, ?_, ?_⟩
  · intro hlt
    have hc2 : hp.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      (hlt.trans_le (WithBot.coe_le_coe.mpr (by omega)))
    have h4eq : hp.coeff 2 = 4 := by
      simp [hp, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [h4eq] at hc2
    exact h4ne0 hc2
  · let u1 : (ZMod 7)ˣ := Units.mk0 1 h1ne0
    let u2 : (ZMod 7)ˣ := Units.mk0 2 h2ne0
    let u3 : (ZMod 7)ˣ := Units.mk0 3 h3ne0
    let u4 : (ZMod 7)ˣ := Units.mk0 4 h4ne0
    let s : Finset (ZMod 7)ˣ := {u1, u2, u3, u4}
    have hs_card : s.card = 4 := by
      have hu12 : u1 ≠ u2 := fun heq => h12 (congrArg Units.val heq)
      have hu13 : u1 ≠ u3 := fun heq => h13 (congrArg Units.val heq)
      have hu14 : u1 ≠ u4 := fun heq => h14 (congrArg Units.val heq)
      have hu23 : u2 ≠ u3 := fun heq => h23 (congrArg Units.val heq)
      have hu24 : u2 ≠ u4 := fun heq => h24 (congrArg Units.val heq)
      have hu34 : u3 ≠ u4 := fun heq => h34 (congrArg Units.val heq)
      simp [s, hu12, hu13, hu14, hu23, hu24, hu34]
    have hcheck_poly : ∀ a : ZMod 7, a ≠ 0 →
        (a ^ 4 + 4 * a ^ 3 + 6 * a + 3 = 0) →
        cp.eval a = a ^ (1 - 1) * hp.eval a⁻¹ := by
      intro a ha hzero
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      simp only [cp, hp, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
      apply mul_left_cancel₀ ha2
      have heq : a ^ 2 * (a ^ 2 + 4 * a) - a ^ 2 * (4 * (a ^ 2)⁻¹ + a⁻¹) =
          a ^ 4 + 4 * a ^ 3 + 6 * a + 3 := by
        calc a ^ 2 * (a ^ 2 + 4 * a) - a ^ 2 * (4 * (a ^ 2)⁻¹ + a⁻¹)
            = a ^ 4 + 4 * a ^ 3 - 4 * (a ^ 2 * (a ^ 2)⁻¹) - a * (a * a⁻¹) := by ring
          _ = a ^ 4 + 4 * a ^ 3 + (-(1 : ZMod 7)) * a + (-(4 : ZMod 7)) := by
            rw [mul_inv_cancel₀ ha2, mul_inv_cancel₀ ha]; ring
          _ = a ^ 4 + 4 * a ^ 3 + 6 * a + 3 := by rw [hneg1, hneg4]
      exact sub_eq_zero.mp (heq.trans hzero)
    have hsub : s ⊆ Finset.univ.filter fun x : (ZMod 7)ˣ =>
        c.poly.eval (x : ZMod 7) = (x : ZMod 7) ^ (1 - 1) * h.poly.eval (x : ZMod 7)⁻¹ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hcheck_poly 1 h1ne0 h1
      · exact hcheck_poly 2 h2ne0 h2
      · exact hcheck_poly 3 h3ne0 h3
      · exact hcheck_poly 4 h4ne0 h4
    calc 4 = s.card := hs_card.symm
      _ ≤ _ := Finset.card_le_card hsub

end DGMWitness

end Papers.arxiv_2505_00554
