module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.SSConstruction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Semi-Static CCA Reductions and Algebraic Identities for `DBE_SS` (Section 5.1)

This module supplies the explicit black-box reductions, oracle-detection helpers, and algebraic
identities underlying Theorem 5.1 (`thm:dbe-sscca-sec`) of Kwangsu Lee, *Adaptive Chosen-Ciphertext
Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`):

- Memoryless oracle identical-until-bad helpers (`runDetect`, `eval_run_congr`,
  `eval_runDetect_map_fst`, `eval_runDetect_none_eq`, `runDetect_some_isBad`,
  `eval_runDetect_some_and_le`, `apply_true_le_of_none_eq_two_phase`, `phase1_c1_hit_le`).
- Explicit `(L + 1)`-BDHE simulator `bdheSim` (`B₁`, lines 999–1073) together with algebraic
  identities `bdheSimPP_eq_mkSSPP`, `bdheSimUPK_eq_mkSSKey`, `bdheSim_challenge_c2_eq` (lines
  1094–1100), and `bdheSim_decaps_gt_eq` (lines 1076–1092).
- Explicit CRHF collision finder `crhfFinder` (`B₂`, lines 1103–1133).
- Explicit KDF distinguisher `kdfDistinguisher` bridging `H₂(R)` to a uniform session key.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section SSReductions

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
  [Fintype G₁] [Fintype G₂] [Fintype GT]
  (bg : BilinearGroup p G₁ G₂ GT) (L : ℕ)
  {HK₁ HK₂ K AU σ₀ σ₁ : Type}

/-- Tag-distinct Phase-2 admissibility for `DBE_SS`: `(q.header.c1, q.aux) ≠ (chStar.c1, auStar)`.
-/
@[expose] def ssAllowNeTag [DecidableEq G₂] [DecidableEq AU] (chStar : SSCH G₁ G₂) (auStar : AU)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) : Bool :=
  decide ((q.header.c1, q.aux) ≠ (chStar.c1, auStar))

/-! ### Generic Identical-Until-Bad Detection for Memoryless Oracles -/

/-- Stateful wrapper for a memoryless oracle `O` that records the first query satisfying `isBad`. -/
@[expose] def runDetectHandler {Q : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (isBad : Q → Bool) (q : Q) :
    StateT (Option Q) ProbComp (spec q) := fun st ↦ do
  let r ← O q
  let st' := match st with
    | some q0 => some q0
    | none => if isBad q then some q else none
  return (r, st')

/-- Run an oracle program `prog` against a memoryless oracle `O`, recording the first query `q` for
which `isBad q = true`. -/
@[expose] def runDetect {Q α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (isBad : Q → Bool)
    (prog : ProbOracleComp spec α) : ProbComp (α × Option Q) :=
  (prog.runState (runDetectHandler O isBad)).run none

private theorem runDetect_step_inl {Q α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (isBad : Q → Bool) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp spec α) (s : Option Q) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
      (runDetectHandler O isBad)).run s =
    ProbComp.unifFin n >>= fun x ↦
      (ProbOracleComp.runState (cont x) (runDetectHandler O isBad)).run s := by
  rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
  have hq : ProbOracleComp.runState
      (OracleComp.query (Sum.inl n) : ProbOracleComp spec _)
      (runDetectHandler O isBad) = StateT.lift (ProbComp.unifFin n) := by
    rw [ProbOracleComp.runState, OracleComp.interpret_query]
  rw [hq]
  simp [StateT.run_bind]

private theorem runDetect_step_inr {Q α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (isBad : Q → Bool) (q : Q)
    (cont : spec q → ProbOracleComp spec α) (s : Option Q) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)
      (runDetectHandler O isBad)).run s =
    O q >>= fun r ↦
      (ProbOracleComp.runState (cont r) (runDetectHandler O isBad)).run
        (match s with | some q0 => some q0 | none => if isBad q then some q else none) := by
  rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
  have hq : ProbOracleComp.runState
      (OracleComp.query (Sum.inr q) : ProbOracleComp spec _)
      (runDetectHandler O isBad) = runDetectHandler O isBad q := by
    rw [ProbOracleComp.runState, OracleComp.interpret_query]
  rw [hq, StateT.run_bind]
  simp only [runDetectHandler, StateT.run, bind_assoc, pure_bind]

/-- Running an oracle program against two distributionally equal memoryless oracles yields the
exact same output distribution. -/
theorem eval_run_congr {Q α : Type} {spec : OracleSpec Q}
    {O₁ O₂ : (q : Q) → ProbComp (spec q)}
    (h : ∀ q, ProbComp.eval (O₁ q) = ProbComp.eval (O₂ q))
    (prog : ProbOracleComp spec α) :
    ProbComp.eval (prog.run O₁) = ProbComp.eval (prog.run O₂) := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with n | q
    · have hstep (O : (q : Q) → ProbComp (spec q)) :
          ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O =
            ProbComp.unifFin n >>= fun x ↦ ProbOracleComp.run (cont x) O := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.run_bind]
        have hq : ProbOracleComp.run (OracleComp.query (Sum.inl n) : ProbOracleComp spec _) O =
            ProbComp.unifFin n := by rw [ProbOracleComp.run, OracleComp.interpret_query]
        rw [hq]
      rw [hstep O₁, hstep O₂, ProbComp.eval_bind, ProbComp.eval_bind]
      congr 1; funext x; exact ih x
    · have hstep (O : (q : Q) → ProbComp (spec q)) :
          ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) O =
            O q >>= fun r ↦ ProbOracleComp.run (cont r) O := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.run_bind]
        have hq : ProbOracleComp.run (OracleComp.query (Sum.inr q) : ProbOracleComp spec _) O =
            O q := by rw [ProbOracleComp.run, OracleComp.interpret_query]
        rw [hq]
      rw [hstep O₁, hstep O₂, ProbComp.eval_bind, ProbComp.eval_bind, h q]
      congr 1; funext r; exact ih r

/-- Dropping the recorded bad query from `runDetect` recovers `prog.run O`. -/
theorem eval_runDetect_map_fst {Q α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (isBad : Q → Bool)
    (prog : ProbOracleComp spec α) :
    (ProbComp.eval (runDetect O isBad prog)).map Prod.fst = ProbComp.eval (prog.run O) := by
  suffices hgen : ∀ (s : Option Q),
      (ProbComp.eval ((ProbOracleComp.runState prog (runDetectHandler O isBad)).run s)).map
        Prod.fst = ProbComp.eval (prog.run O) from hgen none
  induction prog using OracleComp.induction with
  | pure a => intro s; simp [ProbOracleComp.runState, ProbOracleComp.run]
  | query_bind q cont ih =>
    intro s
    rcases q with n | q
    · have hR : ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O =
          ProbComp.unifFin n >>= fun x ↦ ProbOracleComp.run (cont x) O := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.run_bind]
        have hq : ProbOracleComp.run (OracleComp.query (Sum.inl n) : ProbOracleComp spec _) O =
            ProbComp.unifFin n := by rw [ProbOracleComp.run, OracleComp.interpret_query]
        rw [hq]
      rw [runDetect_step_inl, hR]
      simp only [ProbComp.eval_bind, PMF.map_bind]
      congr 1; funext x; exact ih x s
    · have hR : ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) O =
          O q >>= fun r ↦ ProbOracleComp.run (cont r) O := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.run_bind]
        have hq : ProbOracleComp.run (OracleComp.query (Sum.inr q) : ProbOracleComp spec _) O =
            O q := by rw [ProbOracleComp.run, OracleComp.interpret_query]
        rw [hq]
      rw [runDetect_step_inr, hR]
      simp only [ProbComp.eval_bind, PMF.map_bind]
      congr 1; funext r; exact ih r _

/-- If `O₁` and `O₂` agree on every non-bad query, `runDetect O₁` and `runDetect O₂` assign the
exact same probability to every outcome `(a, none)` (no bad query triggered). -/
theorem eval_runDetect_none_eq {Q α : Type} {spec : OracleSpec Q}
    {O₁ O₂ : (q : Q) → ProbComp (spec q)} {isBad : Q → Bool}
    (hagree : ∀ q, isBad q = false → ProbComp.eval (O₁ q) = ProbComp.eval (O₂ q))
    (prog : ProbOracleComp spec α) (a : α) :
    ProbComp.eval (runDetect O₁ isBad prog) (a, none) =
      ProbComp.eval (runDetect O₂ isBad prog) (a, none) := by
  have habsorb : ∀ (O : (q : Q) → ProbComp (spec q)) (p' : ProbOracleComp spec α) (q0 : Q),
      (ProbComp.eval ((ProbOracleComp.runState p' (runDetectHandler O isBad)).run (some q0)))
        (a, none) = 0 := by
    intro O p'
    induction p' using OracleComp.induction with
    | pure b => intro q0; simp [ProbOracleComp.runState]
    | query_bind q cont ih =>
      intro q0
      rcases q with n | q
      · rw [runDetect_step_inl, ProbComp.eval_bind, PMF.bind_apply]
        simp [ih _ q0]
      · rw [runDetect_step_inr, ProbComp.eval_bind, PMF.bind_apply]
        simp [ih _ q0]
  suffices hgen : ∀ (s : Option Q),
      (ProbComp.eval ((ProbOracleComp.runState prog (runDetectHandler O₁ isBad)).run s)) (a, none) =
      (ProbComp.eval ((ProbOracleComp.runState prog (runDetectHandler O₂ isBad)).run s)) (a, none)
    from hgen none
  induction prog using OracleComp.induction with
  | pure b => intro s; rfl
  | query_bind q cont ih =>
    intro s
    cases s with
    | some q0 => rw [habsorb O₁ _ q0, habsorb O₂ _ q0]
    | none =>
      rcases q with n | q
      · rw [runDetect_step_inl, runDetect_step_inl, ProbComp.eval_bind, ProbComp.eval_bind,
          PMF.bind_apply, PMF.bind_apply]
        exact tsum_congr fun x ↦ by rw [ih x none]
      · rw [runDetect_step_inr, runDetect_step_inr, ProbComp.eval_bind, ProbComp.eval_bind]
        cases hb : isBad q
        · simp only [Bool.false_eq_true, ↓reduceIte, hagree q hb, PMF.bind_apply]
          exact tsum_congr fun r ↦ by rw [ih r none]
        · simp only [↓reduceIte, PMF.bind_apply, habsorb O₁ _ q, habsorb O₂ _ q, mul_zero]

/-- Every recorded query `q` returned by `runDetect` satisfies `isBad q = true`. -/
theorem runDetect_some_isBad {Q α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (isBad : Q → Bool)
    (prog : ProbOracleComp spec α) :
    ∀ x ∈ (ProbComp.eval (runDetect O isBad prog)).support,
      ∀ q, x.2 = some q → isBad q = true := by
  suffices hgen : ∀ (s : Option Q), (∀ q0, s = some q0 → isBad q0 = true) →
      ∀ x ∈ (ProbComp.eval
        ((ProbOracleComp.runState prog (runDetectHandler O isBad)).run s)).support,
      ∀ q, x.2 = some q → isBad q = true from hgen none (fun _ h ↦ nomatch h)
  induction prog using OracleComp.induction with
  | pure a =>
    intro s hs x hx q hq
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hx
    rcases hx with rfl
    exact hs q hq
  | query_bind q cont ih =>
    intro s hs x hx q' hq'
    rcases q with n | q
    · rw [runDetect_step_inl, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, -, hy⟩ := hx
      exact ih y s hs x hy q' hq'
    · rw [runDetect_step_inr, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
      obtain ⟨r, -, hr⟩ := hx
      refine ih r _ (fun q0 hq0 ↦ ?_) x hr q' hq'
      cases s with
      | some s0 => exact hs q0 hq0
      | none =>
        cases hb : isBad q
        · simp [hb] at hq0
        · simp only [hb, ↓reduceIte, Option.some.injEq] at hq0
          exact hq0 ▸ hb

/-- If the first `P`-query recorded by `runDetect O P prog` satisfies `R q = true`, then `runDetect
O R prog` also detects a query on that trace. -/
theorem eval_runDetect_some_and_le {Q α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → ProbComp (spec q)) (P R : Q → Bool)
    (prog : ProbOracleComp spec α) :
    ((ProbComp.eval (runDetect O P prog)).map fun x ↦ x.2.elim false R) true ≤
      ((ProbComp.eval (runDetect O R prog)).map fun x ↦ x.2.isSome) true := by
  suffices hgen : ∀ (s t : Option Q),
      (s.elim false R = true → t.isSome = true) →
      ((ProbComp.eval ((ProbOracleComp.runState prog (runDetectHandler O P)).run s)).map fun x ↦
          x.2.elim false R) true ≤
        ((ProbComp.eval ((ProbOracleComp.runState prog (runDetectHandler O R)).run t)).map fun x ↦
          x.2.isSome) true from hgen none none (by simp)
  induction prog using OracleComp.induction with
  | pure a =>
    intro s t hst
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_apply]
    cases hs : s.elim false R
    · simp
    · simp [hst hs]
  | query_bind q cont ih =>
    intro s t hst
    rcases q with n | q
    · rw [runDetect_step_inl, runDetect_step_inl]
      simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
      exact tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left (ih x s t hst) zero_le
    · rw [runDetect_step_inr, runDetect_step_inr]
      simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
      refine tsum_le_tsum fun r ↦ mul_le_mul_of_nonneg_left (ih r _ _ ?_) zero_le
      intro hsr
      cases s with
      | some q0 =>
        have ht : t.isSome = true := hst hsr
        cases t with
        | none => simp at ht
        | some t0 => simp
      | none =>
        cases hp : P q
        · simp [hp] at hsr
        · simp only [hp, ↓reduceIte, Option.elim_some] at hsr
          cases t with
          | some t0 => simp
          | none => simp [hsr]

/-- Two-phase identical-until-bad bound: if `μ₁, μ₂ : PMF (α × Option Q)` agree on every
`(a, none)` and `g₁ a true ≤ g₂ a true + b₂ a true`, then `(μ₁ >>= g₁)` exceeds `(μ₂ >>= g₂)` by
at most the combined Phase-1 (`isSome`) and Phase-2 (`none` followed by `b₂`) bad-event probability.
-/
theorem apply_true_le_of_none_eq_two_phase {α Q : Type} (μ₁ μ₂ : PMF (α × Option Q))
    (hnone : ∀ a, μ₁ (a, none) = μ₂ (a, none)) (g₁ g₂ b₂ : α → PMF Bool)
    (hstep : ∀ a, g₁ a true ≤ g₂ a true + b₂ a true) :
    (μ₁.bind fun x ↦ g₁ x.1) true ≤
      (μ₂.bind fun x ↦ g₂ x.1) true +
        (μ₁.bind fun x ↦ x.2.elim (b₂ x.1) fun _ ↦ PMF.pure true) true := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun ⟨a, o⟩ ↦ ?_
  cases o with
  | none =>
    simp only [Option.elim_none]
    rw [hnone a, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hstep a) zero_le
  | some q =>
    simp only [Option.elim_some, PMF.pure_apply, ↓reduceIte, mul_one]
    exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans le_add_self

/-- Single-phase identical-until-bad bound. -/
theorem apply_true_le_of_none_eq {α Q : Type} (μ₁ μ₂ : PMF (α × Option Q))
    (hnone : ∀ a, μ₁ (a, none) = μ₂ (a, none)) (f : α → PMF Bool) :
    (μ₁.bind fun x ↦ f x.1) true ≤
      (μ₂.bind fun x ↦ f x.1) true + (μ₁.map fun x ↦ x.2.isSome) true := by
  have h := apply_true_le_of_none_eq_two_phase μ₁ μ₂ hnone f f (fun _ ↦ PMF.pure false)
    (fun a ↦ by simp)
  refine h.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [PMF.bind_apply, PMF.map_apply]
  exact tsum_congr fun ⟨a, o⟩ ↦ by cases o <;> simp

/-- When `μ₁, μ₂ : PMF (α × Option Q)` agree on every `(a, none)`, they have the same `isSome`
probability. -/
theorem isSome_eq_of_none_eq {α Q : Type} (μ₁ μ₂ : PMF (α × Option Q))
    (hnone : ∀ a, μ₁ (a, none) = μ₂ (a, none)) :
    (μ₁.map fun x ↦ x.2.isSome) true = (μ₂.map fun x ↦ x.2.isSome) true := by
  have hfalse (μ : PMF (α × Option Q)) :
      (μ.map fun x ↦ x.2.isSome) false = ∑' a : α, μ (a, none) := by
    rw [PMF.map_apply, tsum_prod']
    refine tsum_congr fun a ↦ ?_
    rw [tsum_eq_single none]
    · simp
    · intro o ho; cases o with | none => exact absurd rfl ho | some _ => simp
  have hf : (μ₁.map fun x ↦ x.2.isSome) false = (μ₂.map fun x ↦ x.2.isSome) false := by
    rw [hfalse μ₁, hfalse μ₂]; exact tsum_congr hnone
  have h1 := Probability.PMF.apply_true_add_apply_false (μ₁.map fun x ↦ x.2.isSome)
  have h2 := Probability.PMF.apply_true_add_apply_false (μ₂.map fun x ↦ x.2.isSome)
  rw [hf] at h1
  exact (ENNReal.add_left_inj (PMF.apply_ne_top _ _)).mp (h1.trans h2.symm)

/-- When `μ₁, μ₂` agree on every `(a, none)`, the combined two-phase bad-event probability is
identical under `μ₁` and `μ₂`. -/
theorem two_phase_bad_eq_of_none_eq {α Q : Type} (μ₁ μ₂ : PMF (α × Option Q))
    (hnone : ∀ a, μ₁ (a, none) = μ₂ (a, none)) (b₂ : α → PMF Bool) :
    (μ₁.bind fun x ↦ x.2.elim (b₂ x.1) fun _ ↦ PMF.pure true) true =
      (μ₂.bind fun x ↦ x.2.elim (b₂ x.1) fun _ ↦ PMF.pure true) true := by
  have hdecomp (μ : PMF (α × Option Q)) :
      (μ.bind fun x ↦ x.2.elim (b₂ x.1) fun _ ↦ PMF.pure true) true =
        (μ.map fun x ↦ x.2.isSome) true + ∑' a : α, μ (a, none) * b₂ a true := by
    have hmap : (μ.map fun x ↦ x.2.isSome) true =
        ∑' x : α × Option Q, x.2.elim 0 fun _ ↦ μ x := by
      rw [PMF.map_apply]
      exact tsum_congr fun ⟨a, o⟩ ↦ by cases o <;> simp
    have hnone_sum : (∑' a : α, μ (a, none) * b₂ a true) =
        ∑' x : α × Option Q, x.2.elim (μ x * b₂ x.1 true) fun _ ↦ 0 := by
      rw [tsum_prod']
      refine tsum_congr fun a ↦ ?_
      rw [tsum_eq_single none]
      · rfl
      · intro o ho; cases o with | none => exact absurd rfl ho | some _ => rfl
    rw [PMF.bind_apply, hmap, hnone_sum, ← tsum_add]
    exact tsum_congr fun ⟨a, o⟩ ↦ by cases o <;> simp
  rw [hdecomp μ₁, hdecomp μ₂, isSome_eq_of_none_eq μ₁ μ₂ hnone]
  congr 1; exact tsum_congr fun a ↦ by rw [hnone a]

/-- Phase-1 uniform-tag collision bound: if `prog` makes at most `q₁` queries to a `t`-independent
oracle `O`, the probability over uniform `t : ZMod p` that any queried `SSDecQuery` has
`q.header.c1 = t • bg.g₂` is at most `(q₁ : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹`. -/
theorem phase1_c1_hit_le [DecidableEq G₂] {α : Type}
    (O : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → ProbComp (Option K))
    {prog : ProbOracleComp (SSDecSpec L (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU) α}
    {q₁ : ℕ} (hq₁ : prog.IsQueryBounded q₁) :
    ((PMF.uniformOfFintype (ZMod p)).bind fun t ↦
      (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂)) prog)).map
        fun x ↦ x.2.isSome) true ≤ (q₁ : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  induction hq₁ with
  | pure a n =>
    simp [runDetect, ProbOracleComp.runState, OracleComp.interpret, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_map]
  | liftBind q cont n _ ih =>
    rcases q with m | q
    · have hstep (t : ZMod p) :
          (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
            (OracleComp.query (Sum.inl m) >>= cont))).map
              (fun x ↦ x.2.isSome) =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun y ↦
            (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
              (cont y))).map (fun x ↦ x.2.isSome) := by
        simp only [runDetect]
        rw [← PFunctor.FreeM.bind_eq_bind, runDetect_step_inl]
        simp [ProbComp.eval_bind, PMF.map_bind]
      simp_rw [hstep]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_apply_le_on_support _ fun y _ ↦ by simpa using ih y
    · have hstep (t : ZMod p) :
          ((ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
            (OracleComp.query (Sum.inr q) >>= cont))).map
              (fun x ↦ x.2.isSome)) true ≤
          (if q.header.c1 = t • bg.g₂ then (1 : ℝ≥0∞) else 0) +
            ((ProbComp.eval (O q)).bind fun r ↦
              (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                (cont r))).map (fun x ↦ x.2.isSome)) true := by
        by_cases hhit : q.header.c1 = t • bg.g₂
        · simp only [hhit, ↓reduceIte]
          exact (PMF.coe_le_one _ _).trans le_self_add
        · simp only [hhit, ↓reduceIte, zero_add]
          have heq :
              (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                (OracleComp.query (Sum.inr q) >>= cont))).map
                  (fun x ↦ x.2.isSome) =
              (ProbComp.eval (O q)).bind fun r ↦
                (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                  (cont r))).map (fun x ↦ x.2.isSome) := by
            simp only [runDetect]
            rw [← PFunctor.FreeM.bind_eq_bind, runDetect_step_inr]
            simp [hhit, ProbComp.eval_bind, PMF.map_bind]
          rw [heq]
      have hhit1 :
          ((PMF.uniformOfFintype (ZMod p)).bind fun t ↦
            PMF.pure (decide (q.header.c1 = t • bg.g₂))) true ≤ (p : ℝ≥0∞)⁻¹ := by
        have h := PMF.uniformOfFintype_bind_pure_apply_true_le (α := ZMod p)
          (E := fun t ↦ decide (q.header.c1 = t • bg.g₂)) fun t₁ h₁ t₂ h₂ ↦
            bg.smul_g₂_injective ((of_decide_eq_true h₁).symm.trans (of_decide_eq_true h₂))
        simpa only [ZMod.card] using h
      have hhit1' :
          (∑' t : ZMod p, (PMF.uniformOfFintype (ZMod p)) t *
            if q.header.c1 = t • bg.g₂ then (1 : ℝ≥0∞) else 0) ≤ (p : ℝ≥0∞)⁻¹ := by
        refine le_trans (le_of_eq ?_) hhit1
        rw [PMF.bind_apply]
        exact tsum_congr fun t ↦ by by_cases h : q.header.c1 = t • bg.g₂ <;> simp [h]
      have hcont :
          ((PMF.uniformOfFintype (ZMod p)).bind fun t ↦
            (ProbComp.eval (O q)).bind fun r ↦
              (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                (cont r))).map (fun x ↦ x.2.isSome)) true ≤ (n : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
        rw [PMF.bind_comm]
        exact Probability.PMF.bind_apply_le_on_support _ fun r _ ↦ ih r
      rw [PMF.bind_apply]
      calc ∑' t : ZMod p, (PMF.uniformOfFintype (ZMod p)) t *
              ((ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                (OracleComp.query (Sum.inr q) >>= cont))).map
                  (fun x ↦ x.2.isSome)) true
          ≤ ∑' t : ZMod p, (PMF.uniformOfFintype (ZMod p)) t *
              ((if q.header.c1 = t • bg.g₂ then (1 : ℝ≥0∞) else 0) +
                ((ProbComp.eval (O q)).bind fun r ↦
                  (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                    (cont r))).map (fun x ↦ x.2.isSome)) true) :=
            tsum_le_tsum fun t ↦ mul_le_mul_of_nonneg_left (hstep t) zero_le
        _ = (∑' t : ZMod p, (PMF.uniformOfFintype (ZMod p)) t *
              if q.header.c1 = t • bg.g₂ then (1 : ℝ≥0∞) else 0) +
            ((PMF.uniformOfFintype (ZMod p)).bind fun t ↦
              (ProbComp.eval (O q)).bind fun r ↦
                (ProbComp.eval (runDetect O (fun q ↦ decide (q.header.c1 = t • bg.g₂))
                  (cont r))).map (fun x ↦ x.2.isSome)) true := by
            simp only [mul_add, tsum_add, PMF.bind_apply]
        _ ≤ (p : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := add_le_add hhit1' hcont
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-! ### Helper: `sampleSSKeys` for `DBE_SS` as a Single Uniform Vector `γ : Fin L → ZMod p` -/

/-- Build the `keys` map on `sTilde` from a full exponent vector `γ : Fin L → ZMod p`. -/
@[expose] def mkSSKeyMap (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (γ : Fin L → ZMod p) : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂) :=
  fun j ↦ if j ∈ sTilde then some (mkSSKey bg L pp j (γ j)) else none

/-- Evaluating `mkSSKeyMap` on a committed user `j ∈ sTilde`. -/
@[simp] theorem mkSSKeyMap_of_mem (pp : SSPP L G₁ G₂ GT HK₁ HK₂) {sTilde : Finset (Fin L)}
    (γ : Fin L → ZMod p) {j : Fin L} (hj : j ∈ sTilde) :
    mkSSKeyMap bg L pp sTilde γ j = some (mkSSKey bg L pp j (γ j)) := by
  simp [mkSSKeyMap, hj]

/-- Evaluating `mkSSKeyMap` outside `sTilde`. -/
@[simp] theorem mkSSKeyMap_of_not_mem (pp : SSPP L G₁ G₂ GT HK₁ HK₂) {sTilde : Finset (Fin L)}
    (γ : Fin L → ZMod p) {j : Fin L} (hj : j ∉ sTilde) :
    mkSSKeyMap bg L pp sTilde γ j = none := by
  simp [mkSSKeyMap, hj]

/-- Pointwise evaluation of `mkSSKeyMap`. -/
theorem mkSSKeyMap_apply (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (γ : Fin L → ZMod p) (j : Fin L) :
    mkSSKeyMap bg L pp sTilde γ j =
      if j ∈ sTilde then some (mkSSKey bg L pp j (γ j)) else none :=
  rfl

private theorem eval_sampleFin_map_uniform {α : Type} :
    ∀ (n : ℕ) (f : (j : Fin n) → ZMod p → α),
      ProbComp.eval (sampleFin n fun j ↦ (f j) <$> ($ᵗ ZMod p)) =
        (PMF.uniformOfFintype (Fin n → ZMod p)).map (fun γ j ↦ f j (γ j))
  | 0, f => by
    ext g
    have huniq : g = fun j : Fin 0 ↦ f j (Fin.elim0 j) := funext fun j ↦ j.elim0
    subst huniq
    have h0 : (PMF.uniformOfFintype (Fin 0 → ZMod p)) = PMF.pure Fin.elim0 := by
      ext h
      have hh : h = Fin.elim0 := funext fun j ↦ j.elim0
      subst hh
      simp [PMF.uniformOfFintype_apply]
    rw [h0, PMF.pure_map, eval_sampleFin_zero]
    congr 2; funext j; exact j.elim0
  | n + 1, f => by
    rw [eval_sampleFin_succ]
    simp only [ProbComp.eval_map, ProbComp.eval_uniform,
      eval_sampleFin_map_uniform n (fun j ↦ f j.succ), PMF.bind_map]
    let e : (ZMod p × (Fin n → ZMod p)) ≃ (Fin (n + 1) → ZMod p) := {
      toFun := fun x ↦ Fin.cons x.1 x.2
      invFun := fun g ↦ (g 0, fun j ↦ g j.succ)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun g ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    }
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp, ← PMF.uniformOfFintype_prod]
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    congr 1; funext head
    congr 1; funext tail
    congr 1
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k; rfl

private theorem eval_sampleFin_congr {α : Type} :
    ∀ (n : ℕ) (f g : Fin n → ProbComp α),
      (∀ j, ProbComp.eval (f j) = ProbComp.eval (g j)) →
      ProbComp.eval (sampleFin n f) = ProbComp.eval (sampleFin n g)
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
    rw [eval_sampleFin_succ, eval_sampleFin_succ, hfg 0,
      eval_sampleFin_congr n (fun j ↦ f j.succ) (fun j ↦ g j.succ) (fun j ↦ hfg j.succ)]

/-- `sampleSSKeys` for `dbeSSScheme` has the exact same distribution as sampling `γ ← $ᵗ (Fin L →
ZMod p)` and applying `mkSSKeyMap`. -/
theorem eval_sampleSSKeys_dbeSS [DecidableEq GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ)
    (sTilde : Finset (Fin L)) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) :
    ProbComp.eval (sampleSSKeys (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) sTilde pp) =
      (PMF.uniformOfFintype (Fin L → ZMod p)).map (mkSSKeyMap bg L pp sTilde) := by
  have hcongr := eval_sampleFin_congr L
    (fun j ↦ if j ∈ sTilde then some <$> (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb).genKey j pp
      else pure none)
    (fun j ↦ (fun γ ↦ if j ∈ sTilde then some (mkSSKey bg L pp j γ) else none) <$> ($ᵗ ZMod p))
    (fun j ↦ by
      by_cases hj : j ∈ sTilde
      · simp only [hj, ↓reduceIte, dbeSSScheme_genKey, ProbComp.eval_map, eval_dbeSSGenKey,
          PMF.map_comp, ProbComp.eval_uniform]
        rfl
      · simp only [hj, ↓reduceIte, ProbComp.eval_pure, ProbComp.eval_map, ProbComp.eval_uniform]
        exact (PMF.map_const _ _).symm)
  exact hcongr.trans (eval_sampleFin_map_uniform L _)

/-! ### Exact-Validity and Tag-Filtered Decryption Oracles for `DBE_SS` -/

/-- Exact-validity SS-CCA decryption oracle (checking `SSValidKey` directly; equal to `ssDecOracle`
whenever `1 ≤ ℓb` and `2^ℓb ≤ p`). -/
@[expose] noncomputable def ssDecOracleExact [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) : ProbComp (Option K) := by
  classical
  exact if allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk) then
    match keys q.idx with
    | some (sk, _) =>
      let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
      dbeSSDecaps bg L H₁ H₂ q.users q.header q.idx sk
        (mergeSSKeys sTilde q.users pks q.extKeys) pp q.aux
    | none => pure none
  else pure none

/-- On an admissible query, `ssDecOracleExact` invokes `dbeSSDecaps`. -/
theorem ssDecOracleExact_of_adm [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU)
    (hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk)) :
    ssDecOracleExact bg L H₁ H₂ pp sTilde keys allow q =
      match keys q.idx with
      | some (sk, _) =>
        let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
        dbeSSDecaps bg L H₁ H₂ q.users q.header q.idx sk
          (mergeSSKeys sTilde q.users pks q.extKeys) pp q.aux
      | none => pure none := by
  classical
  dsimp only [ssDecOracleExact]
  exact ite_eq_left hadm

/-- On an inadmissible query, `ssDecOracleExact` returns `pure none`. -/
theorem ssDecOracleExact_of_not_adm [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU)
    (hnadm : ¬(allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk))) :
    ssDecOracleExact bg L H₁ H₂ pp sTilde keys allow q = pure none := by
  classical
  dsimp only [ssDecOracleExact]
  exact ite_eq_right hnadm

/-- Bad-event predicate of Section 5.1 (`B₂`, lines 1118–1120): admissible decryption query with
valid external keys, valid ciphertext pairing equation, and `H₁(Ĉ₁, AU) = ω*`. -/
@[expose] noncomputable def ssIsBadQuery (H₁ : HK₁ → G₂ × AU → ZMod p)
    (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ωStar : ZMod p)
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) : Bool := by
  classical
  exact decide (allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
    (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk) ∧
    bg.e q.header.c2 bg.g₂ =
      bg.e (ssCipherBase L pp q.users (mergeSSKeys sTilde q.users pks q.extKeys)
        (H₁ pp.hk₁ (q.header.c1, q.aux))) q.header.c1 ∧
    H₁ pp.hk₁ (q.header.c1, q.aux) = ωStar)

/-- Characterization of `ssIsBadQuery = true`. -/
theorem ssIsBadQuery_eq_true_iff (H₁ : HK₁ → G₂ × AU → ZMod p)
    (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ωStar : ZMod p)
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) :
    ssIsBadQuery bg L H₁ pp sTilde pks ωStar allow q = true ↔
      allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk) ∧
      bg.e q.header.c2 bg.g₂ =
        bg.e (ssCipherBase L pp q.users (mergeSSKeys sTilde q.users pks q.extKeys)
          (H₁ pp.hk₁ (q.header.c1, q.aux))) q.header.c1 ∧
      H₁ pp.hk₁ (q.header.c1, q.aux) = ωStar := by
  classical
  simp only [ssIsBadQuery, decide_eq_true_eq]

/-- Characterization of `ssIsBadQuery = false`. -/
theorem ssIsBadQuery_eq_false_iff (H₁ : HK₁ → G₂ × AU → ZMod p)
    (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ωStar : ZMod p)
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) :
    ssIsBadQuery bg L H₁ pp sTilde pks ωStar allow q = false ↔
      ¬(allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk) ∧
      bg.e q.header.c2 bg.g₂ =
        bg.e (ssCipherBase L pp q.users (mergeSSKeys sTilde q.users pks q.extKeys)
          (H₁ pp.hk₁ (q.header.c1, q.aux))) q.header.c1 ∧
      H₁ pp.hk₁ (q.header.c1, q.aux) = ωStar) := by
  classical
  simp only [ssIsBadQuery, decide_eq_false_iff_not]

/-- Tag-filtered decryption oracle for Game 2: agrees with `ssDecOracleExact` except returning
`none` whenever a valid query has `ω = ω*`. -/
@[expose] noncomputable def ssDecOracleNoTag [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂)) (ωStar : ZMod p)
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) : ProbComp (Option K) := by
  classical
  exact if allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk) then
    let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
    let fullPks := mergeSSKeys sTilde q.users pks q.extKeys
    let ω := H₁ pp.hk₁ (q.header.c1, q.aux)
    let base := ssCipherBase L pp q.users fullPks ω
    if bg.e q.header.c2 bg.g₂ ≠ bg.e base q.header.c1 then
      pure none
    else if ω = ωStar then
      pure none
    else
      match keys q.idx with
      | some (sk, _) =>
        dbeSSDecaps bg L H₁ H₂ q.users q.header q.idx sk fullPks pp q.aux
      | none => pure none
  else pure none

/-- On an admissible query, `ssDecOracleNoTag` checks pairing validity and tag distinctness. -/
theorem ssDecOracleNoTag_of_adm [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂)) (ωStar : ZMod p)
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU)
    (hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk)) :
    ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar allow q =
      let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
      let fullPks := mergeSSKeys sTilde q.users pks q.extKeys
      let ω := H₁ pp.hk₁ (q.header.c1, q.aux)
      let base := ssCipherBase L pp q.users fullPks ω
      if bg.e q.header.c2 bg.g₂ ≠ bg.e base q.header.c1 then
        pure none
      else if ω = ωStar then
        pure none
      else
        match keys q.idx with
        | some (sk, _) =>
          dbeSSDecaps bg L H₁ H₂ q.users q.header q.idx sk fullPks pp q.aux
        | none => pure none := by
  classical
  dsimp only [ssDecOracleNoTag]
  exact ite_eq_left hadm

/-- On an inadmissible query, `ssDecOracleNoTag` returns `pure none`. -/
theorem ssDecOracleNoTag_of_not_adm [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂)) (ωStar : ZMod p)
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU)
    (hnadm : ¬(allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk))) :
    ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar allow q = pure none := by
  classical
  dsimp only [ssDecOracleNoTag]
  exact ite_eq_right hnadm

/-- `ssDecOracle` for `dbeSSScheme` equals `ssDecOracleExact` whenever `1 ≤ ℓb` and `2^ℓb ≤ p`. -/
theorem ssDecOracle_dbeSS_eq_exact [DecidableEq GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) :
    ssDecOracle (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) sTilde pp keys allow q =
      ssDecOracleExact bg L H₁ H₂ pp sTilde keys allow q := by
  have hequiv :
      (allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
        (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧
          (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb).IsAlwaysValid j upk pp)) ↔
      (allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
        (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧
          SSValidKey bg L pp j upk)) := by
    simp only [dbeSS_isAlwaysValid_iff bg L hℓ hle]
  by_cases hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk)
  · rw [ssDecOracle_of_adm _ _ _ _ _ _ (hequiv.mpr hadm),
      ssDecOracleExact_of_adm bg L H₁ H₂ pp sTilde keys allow q hadm]
    cases keys q.idx <;> rfl
  · rw [ssDecOracle_of_not_adm _ _ _ _ _ _ (fun h ↦ hadm (hequiv.mp h)),
      ssDecOracleExact_of_not_adm bg L H₁ H₂ pp sTilde keys allow q hadm]

/-! ### Explicit `(L + 1)`-BDHE Simulator `B₁` (Section 5.1, Lines 999–1073) -/

/-- Simulated public parameters constructed by `B₁` from an `(L + 1)`-BDHE tuple `inst` and
random scalar `β'` (implicitly setting `β = -ω* · a^(L+1) + β'`). -/
@[expose] def bdheSimPP (inst : BDHEInstance (L + 1) G₁ G₂ GT)
    (β' ωStar : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) : SSPP L G₁ G₂ GT HK₁ HK₂ where
  aPow := inst.g1Pow
  aHatPow := inst.g2Pow
  bElem := (-ωStar) • inst.g1Pow (ssAIdx L (L + 1) (by omega) (by omega) (by omega)) + β' • bg.g₁
  bPow k :=
    (-ωStar) • inst.g1Pow (ssAIdx L (L + 3 + k.val) (by omega) (by omega) (by omega)) +
      β' • inst.g1Pow (ssAIdx L (k.val + 2) (by omega) (by omega) (by omega))
  omega := bg.e (inst.g1Pow (ssAIdx L (L + 1) (by omega) (by omega) (by omega)))
    (inst.g2Pow ⟨0, by omega⟩)
  hk₁ := hk₁
  hk₂ := hk₂

/-- Simulated user public key `UPK_j` constructed by `B₁` for `j ∈ S̃` from `γ'_j`
(implicitly setting `γ_j = γ'_j - a^(j+1)`). -/
@[expose] def bdheSimUPK (inst : BDHEInstance (L + 1) G₁ G₂ GT) (j : Fin L) (γ' : ZMod p) :
    SSUPK L G₁ G₂ where
  v := -inst.g1Pow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) + γ' • bg.g₁
  vHat := -inst.g2Pow ⟨j.val, by omega⟩ + γ' • bg.g₂
  vk k :=
    if h : k = ssMissingIdx j then none
    else
      some (-inst.g1Pow (ssAIdx L (k.val + j.val + 2) (by omega) (by omega) (by
          intro heq; apply h; exact Fin.ext (by simp; omega))) +
        γ' • inst.g1Pow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega)))

/-- Simulated decryption target-group element computed by `B₁` (lines 1046–1054) when `ω ≠ ω*`,
implicitly using `r = a / (ω - ω*) + r'`. -/
@[expose] def bdheSimDecapsGT (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (β' ωStar : ZMod p)
    (γ' : Fin L → ZMod p) (S : Finset (Fin L)) (ch : SSCH G₁ G₂) (i : Fin L)
    (fullPks : Fin L → Option (SSUPK L G₁ G₂)) (ω r' : ZMod p) : GT :=
  let base := ssCipherBase L pp S fullPks ω
  let inv := (ω - ωStar)⁻¹
  let d1 : G₁ :=
    (γ' i) • pp.aPow (ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega)) +
      inv • (β' • pp.aPow (ssAIdx L 1 (by omega) (by omega) (by omega)) +
        ∑ j ∈ S, (pp.aPow (ssAIdx L (j.val + 2) (by omega) (by omega) (by omega)) +
          match fullPks j with
          | some pkj => (pkj.vk ⟨0, by omega⟩).getD 0
          | none => 0)) +
      r' • base
  let d2Hat : G₂ :=
    pp.aHatPow (ssMissingIdx i) + inv • pp.aHatPow ⟨0, by omega⟩ + r' • bg.g₂
  let d3 : G₁ :=
    ω • pp.aPow (ssAIdx L (2 * L + 2 - i.val) (by omega) (by omega) (by omega)) +
      pp.bPow ⟨L - 1 - i.val, by omega⟩
  let d4 : G₁ :=
    ∑ j ∈ (S.erase i).attach,
      (pp.aPow (ssAIdx L (L + 2 - i.val + j.1.val) (by omega) (by omega) (by
          intro h; exact (Finset.mem_erase.mp j.2).1 (Fin.ext (by omega)))) +
        match fullPks j.1 with
        | some pkj => (pkj.vk (ssMissingIdx i)).getD 0
        | none => 0)
  bg.e ch.c2 d2Hat - bg.e (d1 + d3 + d4) ch.c1

/-- Decryption oracle simulated by `B₁` (lines 1034–1054): aborts (`none`) whenever `ω = ω*`. -/
@[expose] noncomputable def bdheSimDecOracle [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (β' ωStar : ZMod p) (γ' : Fin L → ZMod p)
    (simPks : Fin L → Option (SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU) : ProbComp (Option K) := by
  classical
  exact if allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk) then
    let fullPks := mergeSSKeys sTilde q.users simPks q.extKeys
    let ω := H₁ pp.hk₁ (q.header.c1, q.aux)
    let base := ssCipherBase L pp q.users fullPks ω
    if bg.e q.header.c2 bg.g₂ ≠ bg.e base q.header.c1 then
      pure none
    else if ω = ωStar then
      pure none
    else do
      let r' ← $ᵗ ZMod p
      return some (H₂ pp.hk₂
        (bdheSimDecapsGT bg L pp β' ωStar γ' q.users q.header q.idx fullPks ω r'))
  else
    pure none

/-- On an admissible query, `bdheSimDecOracle` checks pairing validity, rejects `ω = ω*`, and
otherwise simulates decapsulation with fresh blinding scalar `r'`. -/
theorem bdheSimDecOracle_of_adm [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (β' ωStar : ZMod p) (γ' : Fin L → ZMod p)
    (simPks : Fin L → Option (SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU)
    (hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk)) :
    bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' simPks allow q =
      let fullPks := mergeSSKeys sTilde q.users simPks q.extKeys
      let ω := H₁ pp.hk₁ (q.header.c1, q.aux)
      let base := ssCipherBase L pp q.users fullPks ω
      if bg.e q.header.c2 bg.g₂ ≠ bg.e base q.header.c1 then
        pure none
      else if ω = ωStar then
        pure none
      else do
        let r' ← $ᵗ ZMod p
        return some (H₂ pp.hk₂
          (bdheSimDecapsGT bg L pp β' ωStar γ' q.users q.header q.idx fullPks ω r')) := by
  classical
  dsimp only [bdheSimDecOracle]
  exact ite_eq_left hadm

/-- On an inadmissible query, `bdheSimDecOracle` returns `pure none`. -/
theorem bdheSimDecOracle_of_not_adm [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
    (β' ωStar : ZMod p) (γ' : Fin L → ZMod p)
    (simPks : Fin L → Option (SSUPK L G₁ G₂))
    (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU)
    (hnadm : ¬(allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
      (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk))) :
    bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' simPks allow q = pure none := by
  classical
  dsimp only [bdheSimDecOracle]
  exact ite_eq_right hnadm

/-- Explicit `(L + 1)`-BDHE distinguisher `B₁` (Section 5.1, lines 999–1073). -/
@[expose] noncomputable def bdheSim [DecidableEq GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (inst : BDHEInstance (L + 1) G₁ G₂ GT) : ProbComp Bool :=
  have : Nonempty GT := ⟨bg.gt⟩
  do
    let (sTilde, auStar, st₀) ← A.init
    let hk₁ ← genHK₁
    let hk₂ ← genHK₂
    let β' ← $ᵗ ZMod p
    let c1Star := inst.g2b
    let ωStar := H₁ hk₁ (c1Star, auStar)
    let pp := bdheSimPP bg L inst β' ωStar hk₁ hk₂
    let γ' ← $ᵗ (Fin L → ZMod p)
    let simPks : Fin L → Option (SSUPK L G₁ G₂) :=
      fun j ↦ if j ∈ sTilde then some (bdheSimUPK bg L inst j (γ' j)) else none
    let (sStar, st₁) ← (A.phase1 st₀ pp simPks).run
      (bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' simPks (fun _ ↦ true))
    let μ ← $ᵗ Bool
    if sStar ⊆ sTilde then
      let c2Star : G₁ := (β' + ∑ j ∈ sStar, γ' j) • inst.g1b
      let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
      let ck0 := H₂ hk₂ inst.challenge
      let rGT ← $ᵗ GT
      let ck1 := H₂ hk₂ rGT
      let ckChal := if μ then ck1 else ck0
      let guess ← (A.phase2 st₁ (chStar, ckChal)).run
        (bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' simPks (allowPhase2 chStar auStar))
      return guess == μ
    else
      return false == μ

/-- Evaluation law for `bdheSim`. -/
theorem eval_bdheSim [DecidableEq GT] (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (inst : BDHEInstance (L + 1) G₁ G₂ GT) :
    have : Nonempty GT := ⟨bg.gt⟩
    ProbComp.eval (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A inst) =
      (ProbComp.eval A.init).bind fun ⟨sTilde, auStar, st₀⟩ ↦
        (ProbComp.eval genHK₁).bind fun hk₁ ↦
          (ProbComp.eval genHK₂).bind fun hk₂ ↦
            (PMF.uniformOfFintype (ZMod p)).bind fun β' ↦
              let c1Star := inst.g2b
              let ωStar := H₁ hk₁ (c1Star, auStar)
              let pp := bdheSimPP bg L inst β' ωStar hk₁ hk₂
              (PMF.uniformOfFintype (Fin L → ZMod p)).bind fun γ' ↦
                let simPks : Fin L → Option (SSUPK L G₁ G₂) :=
                  fun j ↦ if j ∈ sTilde then some (bdheSimUPK bg L inst j (γ' j)) else none
                (ProbComp.eval ((A.phase1 st₀ pp simPks).run
                  (bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' simPks
                    (fun _ ↦ true)))).bind fun ⟨sStar, st₁⟩ ↦
                    (PMF.uniformOfFintype Bool).bind fun μ ↦
                      if sStar ⊆ sTilde then
                        let c2Star : G₁ := (β' + ∑ j ∈ sStar, γ' j) • inst.g1b
                        let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
                        (PMF.uniformOfFintype GT).bind fun rGT ↦
                          let ckChal := if μ then H₂ hk₂ rGT else H₂ hk₂ inst.challenge
                          (ProbComp.eval ((A.phase2 st₁ (chStar, ckChal)).run
                            (bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' simPks
                              (allowPhase2 chStar auStar)))).bind fun guess ↦
                              PMF.pure (guess == μ)
                      else
                        PMF.pure (false == μ) := by
  have : Nonempty GT := ⟨bg.gt⟩
  simp only [bdheSim, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun hk₁ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun hk₂ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun β' ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun γ' ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨sStar, st₁⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
  by_cases hs : sStar ⊆ sTilde
  · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure]

/-! ### Algebraic Identities for `B₁` (Lines 1012–1031 and 1075–1100) -/

/-- `bdheSimPP` matches `mkSSPP` with `α = a` and `β = -ω* · a^(L+1) + β'`. -/
theorem bdheSimPP_eq_mkSSPP (a b : ZMod p) (z : GT) (β' ωStar : ZMod p)
    (hk₁ : HK₁) (hk₂ : HK₂) :
    bdheSimPP bg L (mkBDHEInstance bg (L + 1) a b z) β' ωStar hk₁ hk₂ =
      mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂ := by
  ext k
  · simp [bdheSimPP]
  · simp [bdheSimPP]
  · simp [bdheSimPP, smul_smul, add_smul]
  · simp only [bdheSimPP, mkBDHEInstance_g1Pow, ssAIdx_val, mkSSPP_bPow, smul_smul, ← add_smul]
    congr 1
    have hpow : a ^ (L + 3 + k.val) = a ^ (L + 1) * a ^ (k.val + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  · simp only [bdheSimPP, mkBDHEInstance_g1Pow, mkBDHEInstance_g2Pow, ssAIdx_val, mkSSPP_omega]
    rw [bg.pairing_smul, pow_one, ← pow_succ]; rfl
  · rfl
  · rfl

/-- `bdheSimUPK` matches `(mkSSKey bg L pp j (γ' - a^(j+1))).2`. -/
theorem bdheSimUPK_eq_mkSSKey (a b : ZMod p) (z : GT) (β' ωStar : ZMod p)
    (hk₁ : HK₁) (hk₂ : HK₂) (j : Fin L) (γ' : ZMod p) :
    bdheSimUPK bg L (mkBDHEInstance bg (L + 1) a b z) j γ' =
      (mkSSKey bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) j
        (γ' - a ^ (j.val + 1))).2 := by
  ext k
  · simp only [bdheSimUPK, mkBDHEInstance_g1Pow, ssAIdx_val, mkSSKey_snd_v]
    rw [sub_smul, neg_add_eq_sub]
  · simp only [bdheSimUPK, mkBDHEInstance_g2Pow, mkSSKey_snd_vHat]
    rw [sub_smul, neg_add_eq_sub]
  · dsimp only [bdheSimUPK]
    by_cases hk : k = ssMissingIdx j
    · subst hk; simp
    · simp only [hk, ↓reduceDIte, mkSSKey_snd_vk_of_ne _ _ _ _ _ hk, mkBDHEInstance_g1Pow,
        mkSSPP_aPow, ssAIdx_val, smul_smul, sub_mul, ← pow_add, sub_smul, neg_add_eq_sub]
      have hexp : j.val + 1 + (k.val + 1) = k.val + j.val + 2 := by omega
      rw [hexp]

/-- Algebraic verification of `C₂*` (lines 1094–1100):
`(β' + ∑_{j ∈ S*} γ'_j) • (b • g₁) = b • ssCipherBase L pp S* (restrictKeys S* pks) ω*`. -/
theorem bdheSim_challenge_c2_eq (a b : ZMod p) (β' ωStar : ZMod p)
    (hk₁ : HK₁) (hk₂ : HK₂) (sTilde sStar : Finset (Fin L)) (hs : sStar ⊆ sTilde)
    (γ' : Fin L → ZMod p) :
    let pp := mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂
    let pks : Fin L → Option (SSUPK L G₁ G₂) :=
      fun j ↦ if j ∈ sTilde then
        some (mkSSKey bg L pp j (γ' j - a ^ (j.val + 1))).2 else none
    (β' + ∑ j ∈ sStar, γ' j) • (b • bg.g₁) =
      b • ssCipherBase L pp sStar (restrictKeys sStar pks) ωStar := by
  intro pp pks
  have hsum :
      (∑ j ∈ sStar,
        (pp.aPow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) +
          match restrictKeys sStar pks j with
          | some pkj => pkj.v
          | none => 0)) = (∑ j ∈ sStar, γ' j) • bg.g₁ := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjT : j ∈ sTilde := hs hj
    simp only [restrictKeys_of_mem _ hj, pks, hjT, ↓reduceIte, pp, mkSSKey_snd_v, mkSSPP_aPow,
      ssAIdx_val, ← add_smul, add_sub_cancel]
  rw [ssCipherBase_eq]
  have hsum' :
      (∑ j ∈ sStar,
        (pp.aPow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) +
          match restrictKeys sStar pks j with
          | some pkj => pkj.v
          | none => 0)) = (∑ j ∈ sStar, γ' j) • bg.g₁ := hsum
  calc (β' + ∑ j ∈ sStar, γ' j) • b • bg.g₁
      = b • (ωStar • pp.aPow (ssAIdx L (L + 1) (by omega) (by omega) (by omega)) + pp.bElem +
          (∑ j ∈ sStar, γ' j) • bg.g₁) := by
        simp only [pp, mkSSPP_aPow, mkSSPP_bElem, ssAIdx_val, smul_smul, ← add_smul]
        congr 1; ring
    _ = b • (ωStar • pp.aPow (ssAIdx L (L + 1) (by omega) (by omega) (by omega)) + pp.bElem +
          ∑ j ∈ sStar,
            (pp.aPow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) +
              match restrictKeys sStar pks j with
              | some pkj => pkj.v
              | none => 0)) := by
        rw [hsum']

/-- Algebraic verification of simulated decryption components `(D₁, D̂₂)` (lines 1075–1092):
when `ω ≠ ω*`, `bdheSimDecapsGT` coincides identically with `ssDecapsGT` evaluated at
`r = a / (ω - ω*) + r'`. -/
theorem bdheSim_decaps_gt_eq (a : ZMod p) (β' ωStar : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂)
    (S : Finset (Fin L)) (i : Fin L)
    (γ' : Fin L → ZMod p) (fullPks : Fin L → Option (SSUPK L G₁ G₂))
    (hvalid : ∀ j ∈ S, ∃ pkj, fullPks j = some pkj ∧
      SSValidKey bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) j pkj)
    (ch : SSCH G₁ G₂) (ω r' : ZMod p) (hω : ω ≠ ωStar) :
    let pp := mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂
    let usk : SSUSK G₁ := (mkSSKey bg L pp i (γ' i - a ^ (i.val + 1))).1
    bdheSimDecapsGT bg L pp β' ωStar γ' S ch i fullPks ω r' =
      ssDecapsGT bg L pp S ch i usk fullPks ω (a * (ω - ωStar)⁻¹ + r') := by
  intro pp usk
  set inv := (ω - ωStar)⁻¹
  have hne : ω - ωStar ≠ 0 := sub_ne_zero.mpr hω
  have hmul : (ω - ωStar) * inv = 1 := mul_inv_cancel₀ hne
  have hd2 :
      pp.aHatPow (ssMissingIdx i) + inv • pp.aHatPow ⟨0, by omega⟩ + r' • bg.g₂ =
        pp.aHatPow (ssMissingIdx i) + (a * inv + r') • bg.g₂ := by
    simp only [pp, mkSSPP_aHatPow, zero_add, pow_one, smul_smul, add_smul, add_assoc]
    congr 2; rw [mul_comm]
  have hbase_a :
      a • ssCipherBase L pp S fullPks ω =
        ((ω - ωStar) * a ^ (L + 2)) • bg.g₁ +
          β' • pp.aPow (ssAIdx L 1 (by omega) (by omega) (by omega)) +
          ∑ j ∈ S, (pp.aPow (ssAIdx L (j.val + 2) (by omega) (by omega) (by omega)) +
            match fullPks j with
            | some pkj => (pkj.vk ⟨0, by omega⟩).getD 0
            | none => 0) := by
    have hsum_a :
        a • (∑ j ∈ S,
          (pp.aPow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) +
            match fullPks j with
            | some pkj => pkj.v
            | none => 0)) =
        ∑ j ∈ S, (pp.aPow (ssAIdx L (j.val + 2) (by omega) (by omega) (by omega)) +
          match fullPks j with
          | some pkj => (pkj.vk ⟨0, by omega⟩).getD 0
          | none => 0) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨pkj, hpkj, -, γj, hvj, -, hvkj⟩ := hvalid j hj
      have h0ne : (⟨0, by omega⟩ : Fin (L + 1)) ≠ ssMissingIdx j := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      rw [hpkj]
      dsimp only
      rw [hvj, hvkj ⟨0, by omega⟩ h0ne, Option.getD_some]
      simp only [pp, mkSSPP_aPow, ssAIdx_val, smul_add, smul_smul, zero_add, pow_one]
      congr 1
      · congr 1; rw [pow_succ, pow_succ]; ring
      · congr 1; ring
    rw [ssCipherBase_eq, smul_add, smul_add]
    refine congrArg₂ (· + ·) ?_ hsum_a
    simp only [pp, mkSSPP_aPow, mkSSPP_bElem, ssAIdx_val, smul_smul, pow_one, ← add_smul]
    congr 1
    rw [pow_succ']
    ring
  have hd1 :
      (γ' i) • pp.aPow (ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega)) +
        inv • (β' • pp.aPow (ssAIdx L 1 (by omega) (by omega) (by omega)) +
          ∑ j ∈ S, (pp.aPow (ssAIdx L (j.val + 2) (by omega) (by omega) (by omega)) +
            match fullPks j with
            | some pkj => (pkj.vk ⟨0, by omega⟩).getD 0
            | none => 0)) +
        r' • ssCipherBase L pp S fullPks ω =
      usk.kElem + (a * inv + r') • ssCipherBase L pp S fullPks ω := by
    rw [add_smul, mul_comm a inv, mul_smul, hbase_a]
    have hki : usk.kElem =
        (γ' i) • pp.aPow (ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega)) -
          (a ^ (L + 2)) • bg.g₁ := by
      simp only [usk, mkSSKey_fst_kElem, pp, mkSSPP_aPow, ssAIdx_val, smul_smul, sub_mul, sub_smul]
      congr 2
      rw [← pow_add]; congr 1; omega
    have hcancel : inv • (((ω - ωStar) * a ^ (L + 2)) • bg.g₁) = (a ^ (L + 2)) • bg.g₁ := by
      rw [smul_smul, ← mul_assoc, mul_comm inv, hmul, one_mul]
    rw [hki, smul_add, smul_add, smul_add, hcancel]
    abel
  rw [bdheSimDecapsGT, ssDecapsGT_eq]
  rw [hd1, hd2]
  rfl

/-! ### Explicit CRHF Collision Finder `B₂` (Section 5.1, Lines 1102–1133) -/

/-- Explicit CRHF collision finder `B₂` (Section 5.1, lines 1102–1133): runs the real SS-CCA game
using the given hash key `hk₁`, checking ciphertext validity before checking `ω = ω*`, and
outputs `((c1Star, auStar), (q.header.c1, q.aux))` on the first valid query colliding with `ω*`. -/
@[expose] noncomputable def crhfFinder [DecidableEq GT] (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (hk₁ : HK₁) : ProbComp ((G₂ × AU) × (G₂ × AU)) :=
  have : Nonempty GT := ⟨bg.gt⟩
  do
    let (sTilde, auStar, st₀) ← A.init
    let α ← $ᵗ ZMod p
    let β ← $ᵗ ZMod p
    let hk₂ ← genHK₂
    let pp := mkSSPP bg L α β hk₁ hk₂
    let γ ← $ᵗ (Fin L → ZMod p)
    let keys := mkSSKeyMap bg L pp sTilde γ
    let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
    let t ← $ᵗ ZMod p
    let c1Star := t • bg.g₂
    let ωStar := H₁ hk₁ (c1Star, auStar)
    let ((sStar, st₁), bad1) ← runDetect
      (ssDecOracleExact bg L H₁ H₂ pp sTilde keys (fun _ ↦ true))
      (ssIsBadQuery bg L H₁ pp sTilde pks ωStar (fun _ ↦ true))
      (A.phase1 st₀ pp pks)
    match bad1 with
    | some q => return ((c1Star, auStar), (q.header.c1, q.aux))
    | none =>
      if sStar ⊆ sTilde then
        let c2Star := t • ssCipherBase L pp sStar (restrictKeys sStar pks) ωStar
        let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
        let ck0 := H₂ hk₂ (t • pp.omega)
        let rGT ← $ᵗ GT
        let ck1 := H₂ hk₂ rGT
        let μ ← $ᵗ Bool
        let ckChal := if μ then ck1 else ck0
        let (_, bad2) ← runDetect
          (ssDecOracleExact bg L H₁ H₂ pp sTilde keys (allowPhase2 chStar auStar))
          (ssIsBadQuery bg L H₁ pp sTilde pks ωStar (allowPhase2 chStar auStar))
          (A.phase2 st₁ (chStar, ckChal))
        match bad2 with
        | some q => return ((c1Star, auStar), (q.header.c1, q.aux))
        | none => return ((c1Star, auStar), (c1Star, auStar))
      else
        return ((c1Star, auStar), (c1Star, auStar))

/-- Evaluation law for `crhfFinder`. -/
theorem eval_crhfFinder [DecidableEq GT] (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (hk₁ : HK₁) :
    have : Nonempty GT := ⟨bg.gt⟩
    ProbComp.eval (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A hk₁) =
      (ProbComp.eval A.init).bind fun ⟨sTilde, auStar, st₀⟩ ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun β ↦
            (ProbComp.eval genHK₂).bind fun hk₂ ↦
              let pp := mkSSPP bg L α β hk₁ hk₂
              (PMF.uniformOfFintype (Fin L → ZMod p)).bind fun γ ↦
                let keys := mkSSKeyMap bg L pp sTilde γ
                let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
                (PMF.uniformOfFintype (ZMod p)).bind fun t ↦
                  let c1Star := t • bg.g₂
                  let ωStar := H₁ hk₁ (c1Star, auStar)
                  (ProbComp.eval (runDetect
                    (ssDecOracleExact bg L H₁ H₂ pp sTilde keys (fun _ ↦ true))
                    (ssIsBadQuery bg L H₁ pp sTilde pks ωStar (fun _ ↦ true))
                    (A.phase1 st₀ pp pks))).bind fun ⟨⟨sStar, st₁⟩, bad1⟩ ↦
                      match bad1 with
                      | some q => PMF.pure ((c1Star, auStar), (q.header.c1, q.aux))
                      | none =>
                        if sStar ⊆ sTilde then
                          let c2Star := t • ssCipherBase L pp sStar (restrictKeys sStar pks) ωStar
                          let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
                          let ck0 := H₂ hk₂ (t • pp.omega)
                          (PMF.uniformOfFintype GT).bind fun rGT ↦
                            (PMF.uniformOfFintype Bool).bind fun μ ↦
                              let ckChal := if μ then H₂ hk₂ rGT else ck0
                              (ProbComp.eval (runDetect
                                (ssDecOracleExact bg L H₁ H₂ pp sTilde keys
                                  (allowPhase2 chStar auStar))
                                (ssIsBadQuery bg L H₁ pp sTilde pks ωStar
                                  (allowPhase2 chStar auStar))
                                (A.phase2 st₁ (chStar, ckChal)))).bind fun ⟨_, bad2⟩ ↦
                                  match bad2 with
                                  | some q => PMF.pure ((c1Star, auStar), (q.header.c1, q.aux))
                                  | none => PMF.pure ((c1Star, auStar), (c1Star, auStar))
                        else
                          PMF.pure ((c1Star, auStar), (c1Star, auStar)) := by
  have : Nonempty GT := ⟨bg.gt⟩
  simp only [crhfFinder, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun α ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun β ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun hk₂ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun γ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun t ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, st₁⟩, bad1⟩ ↦ ?_)
  cases bad1 with
  | some q => simp only [ProbComp.eval_pure]
  | none =>
    by_cases hs : sStar ⊆ sTilde
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun rGT ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun ⟨_, bad2⟩ ↦ ?_)
      cases bad2 <;> simp only [ProbComp.eval_pure]
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure]

/-! ### Explicit KDF Distinguisher `B_kdf` -/

/-- Explicit KDF distinguisher bridging `CK₁* = H₂(R)` (used by `B₁`) to `CK₁* ← $ᵗ K` (used in
Definition 3.2). -/
@[expose] noncomputable def kdfDistinguisher [DecidableEq GT] (genHK₁ : ProbComp HK₁)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (hk₂ : HK₂) (ckStar : K) : ProbComp Bool := do
  let (sTilde, auStar, st₀) ← A.init
  let α ← $ᵗ ZMod p
  let β ← $ᵗ ZMod p
  let hk₁ ← genHK₁
  let pp := mkSSPP bg L α β hk₁ hk₂
  let dbe := dbeSSScheme bg L genHK₁ (pure hk₂) H₁ H₂ ℓb
  let keys ← sampleSSKeys dbe sTilde pp
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let (sStar, st₁) ← (A.phase1 st₀ pp pks).run (ssDecOracle dbe sTilde pp keys (fun _ ↦ true))
  if sStar ⊆ sTilde then
    let (chStar, _) ← dbeSSEncaps bg L H₁ H₂ sStar (restrictKeys sStar pks) pp auStar
    (A.phase2 st₁ (chStar, ckStar)).run
      (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar))
  else
    return false

/-- Evaluation law for `kdfDistinguisher`. -/
theorem eval_kdfDistinguisher [DecidableEq GT] (genHK₁ : ProbComp HK₁)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (hk₂ : HK₂) (ckStar : K) :
    ProbComp.eval (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A hk₂ ckStar) =
      (ProbComp.eval A.init).bind fun ⟨sTilde, auStar, st₀⟩ ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun β ↦
            (ProbComp.eval genHK₁).bind fun hk₁ ↦
              let pp := mkSSPP bg L α β hk₁ hk₂
              let dbe := dbeSSScheme bg L genHK₁ (pure hk₂) H₁ H₂ ℓb
              (ProbComp.eval (sampleSSKeys dbe sTilde pp)).bind fun keys ↦
                let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
                (ProbComp.eval ((A.phase1 st₀ pp pks).run
                  (ssDecOracle dbe sTilde pp keys (fun _ ↦ true)))).bind fun ⟨sStar, st₁⟩ ↦
                    if sStar ⊆ sTilde then
                      (ProbComp.eval (dbeSSEncaps bg L H₁ H₂ sStar
                        (restrictKeys sStar pks) pp auStar)).bind fun ⟨chStar, _⟩ ↦
                          ProbComp.eval ((A.phase2 st₁ (chStar, ckStar)).run
                            (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar)))
                    else
                      PMF.pure false := by
  simp only [kdfDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun α ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun β ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun hk₁ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun keys ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨sStar, st₁⟩ ↦ ?_)
  by_cases hs : sStar ⊆ sTilde
  · simp only [hs, ↓reduceIte, ProbComp.eval_bind]
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure]

end SSReductions

end Papers.arxiv_2506_10338
