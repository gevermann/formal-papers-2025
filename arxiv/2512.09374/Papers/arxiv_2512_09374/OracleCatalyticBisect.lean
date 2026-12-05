module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDefs
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Papers.arxiv_2512_09374.OracleCatalyticZPPBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Oracle Bisection and Census Helpers for Remark 2

This helper module provides the polynomial-time adaptive binary-search oracle program
(`r2BisectProgram`, `isOraclePPTOn_r2BisectProgram`, `iterate_r2BisectStep_spec`) and census
comparison lemmas (`list_bool_eq_of_imp_and_count_eq`, `exists_poly_qGen_bound`) used to simulate
`CL^{NP}_{k-round}` inside `ZPP^{NP[O(k · log n)]}` (`OracleCatalyticZPPNP.lean`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

section BisectHelpers

theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private theorem poly_eval_le_const_pow (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ d := by
  refine ⟨∑ i ∈ p.support, p.coeff i, p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc ∑ i ∈ p.support, p.coeff i * n ^ i
      ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
        have hdeg : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) hdeg)
    _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := by rw [Finset.sum_mul]

private theorem nat_size_le_of_lt_two_pow {m e : ℕ} (h : m < 2 ^ e) : m.size ≤ e := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Nat.size_le]; exact h

theorem nat_size_poly_le (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, (p.eval n).size ≤ c * (Nat.log 2 n + 1) := by
  obtain ⟨C, d, hCd⟩ := poly_eval_le_const_pow p
  refine ⟨C.size + d + 1, fun n => ?_⟩
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hC : C < 2 ^ C.size := Nat.lt_size_self C
  have hlt : p.eval n < 2 ^ (C.size + d * (Nat.log 2 n + 1)) := by
    calc p.eval n ≤ C * (n + 1) ^ d := hCd n
      _ ≤ C * (2 ^ (Nat.log 2 n + 1)) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn1 d)
      _ < 2 ^ C.size * (2 ^ (Nat.log 2 n + 1)) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC (pow_pos (pow_pos (by omega) _) d)
      _ = 2 ^ (C.size + d * (Nat.log 2 n + 1)) := by rw [← pow_mul, ← pow_add, mul_comm d]
  have hsize := nat_size_le_of_lt_two_pow hlt
  have hle : C.size + d * (Nat.log 2 n + 1) ≤ (C.size + d + 1) * (Nat.log 2 n + 1) := by
    have : C.size ≤ C.size * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right C.size (Nat.succ_pos _)
    nlinarith
  exact hsize.trans hle

theorem list_bool_count_le_of_imp {a b : List Bool}
    (hlen : a.length = b.length)
    (himp : ∀ i (hi : i < a.length), a[i]'hi = true → b[i]'(hlen ▸ hi) = true) :
    a.count true ≤ b.count true := by
  induction a generalizing b with
  | nil => simp
  | cons ha ta ih =>
    cases b with
    | nil => simp at hlen
    | cons hb tb =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ht := ih hlen fun i hi h => himp (i + 1) (Nat.succ_lt_succ hi) h
      cases ha with
      | false =>
        simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
        cases hb <;> simp <;> omega
      | true =>
        have hbt : hb = true := himp 0 (Nat.zero_lt_succ _) rfl
        subst hbt; simp; omega

/-- Equal-length Boolean lists with pointwise implication `a[i] = true → b[i] = true` and equal
`true`-counts are identical (the census uniqueness lemma). -/
theorem list_bool_eq_of_imp_and_count_eq {a b : List Bool}
    (hlen : a.length = b.length)
    (himp : ∀ i (hi : i < a.length), a[i]'hi = true → b[i]'(hlen ▸ hi) = true)
    (hcnt : a.count true = b.count true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons ha ta ih =>
    cases b with
    | nil => simp at hlen
    | cons hb tb =>
      have hlen' : ta.length = tb.length := by simpa using hlen
      have hsub : ∀ i (hi : i < ta.length), ta[i]'hi = true → tb[i]'(hlen' ▸ hi) = true :=
        fun i hi hti => himp (i + 1) (Nat.succ_lt_succ hi) hti
      have hle := list_bool_count_le_of_imp hlen' hsub
      cases ha with
      | true =>
        have hbt : hb = true := himp 0 (Nat.zero_lt_succ _) rfl
        subst hbt
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.add_right_cancel_iff] at hcnt
        rw [ih hlen' hsub hcnt]
      | false =>
        cases hb with
        | false =>
          simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          rw [ih hlen' hsub hcnt]
        | true =>
          simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, beq_self_eq_true,
            ↓reduceIte, add_zero] at hcnt
          omega

/-- Uniform polynomial bound on the number and lengths of queries emitted by `R.qGen` when
`|u| ≤ uBound` and `|τ| = catLen`. -/
theorem exists_poly_qGen_bound (R : NonAdaptiveStrongRound)
    (cu₁ cu₂ cc₁ cc₂ : ℕ) (pc : Polynomial ℕ) :
    ∃ pQ : Polynomial ℕ, ∀ (x u τ : List Bool),
      u.length ≤ cu₁ * Nat.log2 x.length + cu₂ →
      τ.length = cc₁ * pc.eval x.length + cc₂ →
      let qs := R.qGen ((x, u), τ)
      qs.length ≤ pQ.eval x.length ∧ ∀ q ∈ qs, q.length ≤ pQ.eval x.length := by
  obtain ⟨c, d, hlen⟩ := R.qGen_poly.polyBounded_length.exists_le
  let pIn : Polynomial ℕ :=
    Polynomial.C (4 + 2 * cu₁) * Polynomial.X + Polynomial.C cc₁ * pc +
      Polynomial.C (2 * cu₂ + cc₂ + 6)
  refine ⟨Polynomial.C c * (pIn + Polynomial.C 1) ^ d, fun x u τ hu hτ => ?_⟩
  have hlog : Nat.log2 x.length ≤ x.length := by
    by_cases hn : x.length = 0
    · rw [hn]; simp
    · rw [Nat.log2_eq_log_two]; exact (Nat.log_lt_self 2 (by omega)).le
  have hin :
      (encPair (encPair encBits encBits) encBits ((x, u), τ)).length ≤ pIn.eval x.length := by
    simp only [length_encPair, encBits_apply, pIn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hmul : (4 + 2 * cu₁) * x.length = 4 * x.length + 2 * (cu₁ * x.length) := by ring
    have := Nat.mul_le_mul_left cu₁ hlog
    omega
  have henc_le : (encList encBits (R.qGen ((x, u), τ))).length ≤
      (Polynomial.C c * (pIn + Polynomial.C 1) ^ d).eval x.length := by
    have h1 := hlen ((x, u), τ)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C]
    exact h1.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  refine ⟨(SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) _).trans henc_le,
    fun q hq => (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
      _ q hq).trans henc_le⟩

/-! ### Self-contained adaptive oracle bisection over binary thresholds -/

/-- Closed natural-number search interval `[lo, hi]` for binary search. -/
structure R2BisectInterval where
  /-- Lower endpoint of the search interval. -/
  lo : ℕ
  /-- Upper endpoint of the search interval. -/
  hi : ℕ
  deriving DecidableEq, Repr

private def encR2BisectInterval : R2BisectInterval ↪ List Bool :=
  ⟨fun iv => encPair encNat encNat (iv.lo, iv.hi), fun a b h => by
    have h' := Prod.ext_iff.mp ((encPair encNat encNat).injective h)
    cases a; cases b; simp_all⟩

private theorem encR2BisectInterval_lo_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → R2BisectInterval} (hf : ComputableInPolyTime f encIn encR2BisectInterval) :
    ComputableInPolyTime (fun a => (f a).lo) encIn encNat := by
  have h1 : ComputableInPolyTime (fun a => ((f a).lo, (f a).hi)) encIn (encPair encNat encNat) :=
    hf.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encNat encNat).comp h1

private theorem encR2BisectInterval_hi_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → R2BisectInterval} (hf : ComputableInPolyTime f encIn encR2BisectInterval) :
    ComputableInPolyTime (fun a => (f a).hi) encIn encNat := by
  have h1 : ComputableInPolyTime (fun a => ((f a).lo, (f a).hi)) encIn (encPair encNat encNat) :=
    hf.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encNat encNat).comp h1

private theorem encR2BisectInterval_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => R2BisectInterval.mk (f a) (g a)) encIn encR2BisectInterval :=
  (hf.prod hg).of_enc_eq fun _ => rfl

/-- Single midpoint halving step of binary search on `R2BisectInterval`. -/
@[expose] def r2BisectStep (test : ℕ → Bool) (iv : R2BisectInterval) : R2BisectInterval :=
  if iv.lo < iv.hi then
    let mid := (iv.lo + iv.hi) / 2
    if test mid then ⟨mid + 1, iv.hi⟩ else ⟨iv.lo, mid⟩
  else iv

/-- One non-adaptive catalytic oracle step implementing `r2BisectStep`. -/
@[expose] def r2BisectStepProgram {α : Type} (req : α → ℕ → List Bool) (a : α)
    (iv : R2BisectInterval) : WordQueryComp Unit R2BisectInterval :=
  if iv.lo < iv.hi then
    let mid := (iv.lo + iv.hi) / 2
    (fun b => if b then ⟨mid + 1, iv.hi⟩ else ⟨iv.lo, mid⟩) <$> queryBit (req a mid)
  else pure iv

/-- Iterated binary-search catalytic oracle program of depth `d`. -/
@[expose] def r2BisectProgram {α : Type} (req : α → ℕ → List Bool) (lo hi : α → ℕ) (a : α) :
    WordQueryComp Unit ℕ :=
  R2BisectInterval.lo <$>
    OracleComp.iterate ((hi a - lo a).size) (r2BisectStepProgram req a) ⟨lo a, hi a⟩

private theorem interpret_id_iterate_r2 {ι State : Type} {spec : OracleSpec.{0, 0} ι}
    (handler : (q : ι) → spec q) (n : ℕ) (step : State → OracleComp spec State) (x : State) :
    OracleComp.interpret (m := Id) handler (OracleComp.iterate n step x) =
      (fun st => OracleComp.interpret (m := Id) handler (step st))^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind, Function.iterate_succ_apply]
    exact ih _

theorem interpret_r2BisectProgram {α : Type} (A : Set (List Bool))
    (req : α → ℕ → List Bool) (lo hi : α → ℕ) (a : α) :
    OracleComp.interpret (m := Id) (languageOracle A) (r2BisectProgram req lo hi a) =
      ((r2BisectStep (fun m =>
        @decide (req a m ∈ A) (Classical.propDecidable _)))^[(hi a - lo a).size]
        ⟨lo a, hi a⟩).lo := by
  classical
  rw [r2BisectProgram, OracleComp.interpret_map, interpret_id_iterate_r2]
  have hstep : (fun iv => OracleComp.interpret (m := Id) (languageOracle A)
      (r2BisectStepProgram req a iv)) = r2BisectStep (fun m => decide (req a m ∈ A)) := by
    funext iv; unfold r2BisectStepProgram r2BisectStep
    split_ifs
    · rw [OracleComp.interpret_map, interpret_queryBit]
      rfl
    · rfl
  exact congrArg (fun f => (f^[(hi a - lo a).size] ⟨lo a, hi a⟩).lo) hstep

theorem length_queriesWith_r2BisectProgram_le {α : Type}
    (answer : Unit × List Bool → List Bool) (req : α → ℕ → List Bool) (lo hi : α → ℕ) (a : α) :
    (OracleComp.queriesWith answer (r2BisectProgram req lo hi a)).length ≤ (hi a - lo a).size := by
  rw [r2BisectProgram, OracleComp.queriesWith_map]
  have hstep : ∀ iv, (OracleComp.queriesWith answer (r2BisectStepProgram req a iv)).length ≤ 1 := by
    intro iv; unfold r2BisectStepProgram; split_ifs <;> simp
  have hit : ∀ (n : ℕ) (iv : R2BisectInterval),
      (OracleComp.queriesWith answer (OracleComp.iterate n (r2BisectStepProgram req a) iv)).length ≤
        n := by
    intro n
    induction n with
    | zero => intro iv; simp [OracleComp.iterate]
    | succ n ih =>
      intro iv
      rw [OracleComp.iterate_succ_bind, OracleComp.queriesWith_bind, List.length_append]
      have h1 := hstep iv
      have h2 := ih (OracleComp.interpret (m := Id) answer (r2BisectStepProgram req a iv))
      omega
  exact hit _ _

theorem iterate_r2BisectStep_spec {lo hi : ℕ} (hle : lo ≤ hi) (test : ℕ → Bool)
    (hmono : ∀ t₁ t₂, lo ≤ t₁ → t₁ ≤ t₂ → t₂ < hi → test t₂ = true → test t₁ = true) :
    let res := (r2BisectStep test)^[(hi - lo).size] ⟨lo, hi⟩
    lo ≤ res.lo ∧ res.lo ≤ hi ∧
      (∀ t, lo ≤ t → t < res.lo → test t = true) ∧
      (∀ t, res.lo ≤ t → t < hi → test t = false) := by
  have hinv : ∀ d : ℕ,
      let iv := (r2BisectStep test)^[d] ⟨lo, hi⟩
      lo ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ hi ∧ iv.hi - iv.lo ≤ (hi - lo) / 2 ^ d ∧
      (∀ t, lo ≤ t → t < iv.lo → test t = true) ∧
      (∀ t, iv.hi ≤ t → t < hi → test t = false) := by
    intro d
    induction d with
    | zero =>
      simp only [Function.iterate_zero_apply]
      refine ⟨le_rfl, hle, le_rfl, by simp, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩
    | succ d ih =>
      set iv := (r2BisectStep test)^[d] ⟨lo, hi⟩
      obtain ⟨hlo, hlh, hhi, hspan, ht, hf⟩ := ih
      have hst : (r2BisectStep test)^[d + 1] ⟨lo, hi⟩ = r2BisectStep test iv :=
        Function.iterate_succ_apply' _ _ _
      rw [hst]
      dsimp only [r2BisectStep]
      by_cases hlt : iv.lo < iv.hi
      · simp only [hlt, ↓reduceIte]
        by_cases htest : test ((iv.lo + iv.hi) / 2) = true
        · simp only [htest, ↓reduceIte]
          refine ⟨by omega, by omega, hhi, ?_, fun t ht1 ht2 => ?_, hf⟩
          · have hdiv : iv.hi - ((iv.lo + iv.hi) / 2 + 1) ≤ (iv.hi - iv.lo) / 2 := by omega
            calc iv.hi - ((iv.lo + iv.hi) / 2 + 1) ≤ (iv.hi - iv.lo) / 2 := hdiv
              _ ≤ ((hi - lo) / 2 ^ d) / 2 := Nat.div_le_div_right hspan
              _ = (hi - lo) / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
          · exact hmono t ((iv.lo + iv.hi) / 2) ht1 (by omega) (by omega) htest
        · simp only [Bool.eq_false_iff.mpr htest, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hlo, by omega, by omega, ?_, ht, fun t ht1 ht2 => ?_⟩
          · have hdiv : (iv.lo + iv.hi) / 2 - iv.lo ≤ (iv.hi - iv.lo) / 2 := by omega
            calc (iv.lo + iv.hi) / 2 - iv.lo ≤ (iv.hi - iv.lo) / 2 := hdiv
              _ ≤ ((hi - lo) / 2 ^ d) / 2 := Nat.div_le_div_right hspan
              _ = (hi - lo) / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
          · by_contra hnt
            have htrue : test t = true := Bool.eq_true_of_not_eq_false hnt
            exact htest (hmono ((iv.lo + iv.hi) / 2) t (by omega) ht1 ht2 htrue)
      · simp only [hlt, ↓reduceIte]
        exact ⟨hlo, hlh, hhi, by rw [show iv.hi - iv.lo = 0 by omega]; exact Nat.zero_le _, ht, hf⟩
  have hdone := hinv (hi - lo).size
  have hlt_pow : hi - lo < 2 ^ (hi - lo).size := Nat.lt_size_self (hi - lo)
  have hzero : (hi - lo) / 2 ^ (hi - lo).size = 0 := Nat.div_eq_of_lt hlt_pow
  obtain ⟨hlo, hlh, hhi, hspan, ht, hf⟩ := hdone
  have heq : ((r2BisectStep test)^[(hi - lo).size] ⟨lo, hi⟩).hi =
      ((r2BisectStep test)^[(hi - lo).size] ⟨lo, hi⟩).lo := by omega
  exact ⟨hlo, by omega, ht, fun t h1 h2 => hf t (by omega) h2⟩

open ComputableInPolyTime in
theorem isOraclePPTOn_r2BisectProgram {α : Type} {encA : α ↪ List Bool}
    {req : α → ℕ → List Bool} {lo hi : α → ℕ}
    (hreq : ComputableInPolyTime (fun q : α × ℕ => req q.1 q.2) (encPair encA encNat) encBits)
    (hlo : ComputableInPolyTime lo encA encNat)
    (hhi : ComputableInPolyTime hi encA encNat) :
    IsOraclePPTOn encA encNat
      (fun a => OracleComp.interpret ProbOracleComp.query (r2BisectProgram req lo hi a)) := by
  have hstep : IsOraclePPTOn (encPair encA encR2BisectInterval) encR2BisectInterval
      (fun pair => OracleComp.interpret ProbOracleComp.query
        (r2BisectStepProgram req pair.1 pair.2)) := by
    have hmid : ComputableInPolyTime (fun p : α × R2BisectInterval => (p.2.lo + p.2.hi) / 2)
        (encPair encA encR2BisectInterval) encNat :=
      (binary_shiftRight' (binary_add' (encR2BisectInterval_lo_polyTime (snd _ _))
        (encR2BisectInterval_hi_polyTime (snd _ _))) (const 1)).of_enc_eq fun _ => by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hword : ComputableInPolyTime
        (fun p : α × R2BisectInterval => req p.1 ((p.2.lo + p.2.hi) / 2))
        (encPair encA encR2BisectInterval) encBits :=
      hreq.comp ((fst _ _).prod hmid)
    have hcond : ComputableInPolyTime (fun p : α × R2BisectInterval => decide (p.2.lo < p.2.hi))
        (encPair encA encR2BisectInterval) encBool :=
      binary_lt' (encR2BisectInterval_lo_polyTime (snd _ _))
        (encR2BisectInterval_hi_polyTime (snd _ _))
    have hmid' := hmid.comp (fst (encPair encA encR2BisectInterval) encBool)
    have hbranch : ComputableInPolyTime
        (fun p : (α × R2BisectInterval) × Bool =>
          let mid := (p.1.2.lo + p.1.2.hi) / 2
          if p.2 then R2BisectInterval.mk (mid + 1) p.1.2.hi else ⟨p.1.2.lo, mid⟩)
        (encPair (encPair encA encR2BisectInterval) encBool) encR2BisectInterval :=
      (ite' (snd _ _)
        (encR2BisectInterval_mk_polyTime (binary_add' hmid' (const 1))
          (encR2BisectInterval_hi_polyTime ((snd _ _).comp (fst _ _))))
        (encR2BisectInterval_mk_polyTime
          (encR2BisectInterval_lo_polyTime ((snd _ _).comp (fst _ _))) hmid')).of_enc_eq fun p => by
        cases p.2 <;> rfl
    have hyes := (isOraclePPTOn_queryBit hword).map_with
      (f := fun (p : α × R2BisectInterval) (b : Bool) =>
        let mid := (p.2.lo + p.2.hi) / 2
        if b then R2BisectInterval.mk (mid + 1) p.2.hi else R2BisectInterval.mk p.2.lo mid)
      hbranch
    refine (IsOraclePPTOn.ite (condition := fun p : α × R2BisectInterval => p.2.lo < p.2.hi)
      hcond hyes (snd encA encR2BisectInterval).isOraclePPTOn).congr fun p State oracle s => ?_
    congr 1; unfold r2BisectStepProgram
    split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure]
  obtain ⟨cL, dL, hlenL⟩ := hlo.polyBounded_length.exists_le
  obtain ⟨cH, dH, hlenH⟩ := hhi.polyBounded_length.exists_le
  have hsize : PolyBounded (fun a => (encA a).length)
      (fun a => 4 * (cL * ((encA a).length + 1) ^ dL + cH * ((encA a).length + 1) ^ dH) + 4) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encA)
    (stateEncoding := encR2BisectInterval)
    (count := fun a => (hi a - lo a).size)
    (initial := fun a => R2BisectInterval.mk (lo a) (hi a))
    (step := fun a iv => OracleComp.interpret ProbOracleComp.query (r2BisectStepProgram req a iv))
    (binary_size.comp (binary_sub' hhi hlo)) (encR2BisectInterval_mk_polyTime hlo hhi) hstep
    (fun a _ iv => iv.lo ≤ max (lo a) (hi a) ∧ iv.hi ≤ max (lo a) (hi a))
    (fun a => ⟨le_max_left _ _, le_max_right _ _⟩)
    (fun a _ iv _ ⟨h1, h2⟩ next hnext => by
      unfold r2BisectStepProgram at hnext; split_ifs at hnext with hlt
      · rw [OracleComp.interpret_map] at hnext
        obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨by omega, by omega⟩
      · simp only [OracleComp.interpret_pure] at hnext
        exact (by simpa [OracleComp.support] using hnext : next = iv) ▸ ⟨h1, h2⟩)
    hsize
    (fun a _ iv _ ⟨h1, h2⟩ => by
      have hcap : (encNat (max (lo a) (hi a))).length ≤
          cL * ((encA a).length + 1) ^ dL + cH * ((encA a).length + 1) ^ dH := by
        rcases max_choice (lo a) (hi a) with heq | heq <;> rw [heq]
        · exact (hlenL a).trans (Nat.le_add_right _ _)
        · exact (hlenH a).trans (Nat.le_add_left _ _)
      have h1' := (length_encNat_mono h1).trans hcap
      have h2' := (length_encNat_mono h2).trans hcap
      change (encPair encNat encNat (iv.lo, iv.hi)).length ≤ _
      simp only [length_encPair]; omega)
  simpa only [r2BisectProgram, OracleComp.interpret_map, OracleComp.interpret_iterate] using
    hit.1.map (encR2BisectInterval_lo_polyTime ComputableInPolyTime.id')

end BisectHelpers

end Papers.arxiv_2512_09374
