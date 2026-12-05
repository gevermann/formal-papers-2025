module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2501_09091.RepairedAnalysis
public import Papers.arxiv_2501_09091.Runtime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full QPTAS Algorithm, Theorem 1, and Non-Vacuity Witness (`arXiv:2501.09091`)

This module wraps Section 2's fixed-horizon algorithm `solveFixedT` into the full QPTAS
`qptasSchedule` (**Theorem 1**, `main.tex:916-918`) by sweeping candidate makespans
`T ∈ {1, ..., n}`, padding each `T` to `nextPowTwo T` via `PadJob` / `padPrec`, invoking
`solveFixedT` at precision `12 * q` (`ε' = ε / 12`), restricting back to `J`, and selecting the
minimum-makespan feasible schedule.

## Main definitions

* `padPrecLex`: lifted precedence relation on `Lex (J ⊕ Fin d)` mirroring `padPrec prec d`.
* `qptasCandidate`: candidate schedule for a fixed makespan guess `T`.
* `pickMinMakespan`: minimum-makespan selector over a list of feasible schedules.
* `qptasSchedule`: full QPTAS algorithm sweeping `T = 1, ..., n`.
* `qptasWork`: total operation count across all `n` guesses.
* `witnessPrec`: concrete non-trivial 6-job transitive DAG for joint-hypothesis non-vacuity.

## Main results

* `theorem_qptas`: **Theorem 1 (`main.tex:916-918`)** — unconditional `(1 + 1 / q)`-approximation
  and explicit quasipolynomial runtime bound for all `n ≥ 4`.
* `theorem_qptas_asymp`: asymptotic runtime bound `n ^ ((Nat.log 2 n) ^ (36 * m * q + 11))` once
  `12 * m * q ≤ Nat.log 2 n`, matching Lemma 1's `n ^ ((log₂ n) ^ O(m / ε))` scaling.
* `qptas_nonvacuous_witness`: joint-hypothesis non-vacuity witness on `Fin 6` with `m = 3` and
  `q = 2`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Full QPTAS Algorithm and Theorem 1 (`main.tex:916-918`) -/

section Theorem1

/-- Lifted precedence relation on `Lex (J ⊕ Fin d)` mirroring `padPrec prec d`. -/
@[expose] def padPrecLex {J : Type*} (prec : J → J → Prop) (d : ℕ) :
    Lex (J ⊕ Fin d) → Lex (J ⊕ Fin d) → Prop :=
  fun x y => padPrec prec d (ofLex x) (ofLex y)

instance instDecidableRelPadPrecLex {J : Type*} (prec : J → J → Prop) [DecidableRel prec]
    (d : ℕ) : DecidableRel (padPrecLex prec d) :=
  fun x y => inferInstanceAs (Decidable (padPrec prec d (ofLex x) (ofLex y)))

private theorem isStrictOrder_padPrecLex {J : Type*} {prec : J → J → Prop}
    (hord : IsStrictOrder J prec) (d : ℕ) :
    IsStrictOrder (Lex (J ⊕ Fin d)) (padPrecLex prec d) :=
  let h := isStrictOrder_padPrec hord d
  { irrefl := fun x => h.irrefl (ofLex x)
    trans := fun _ _ _ h1 h2 => h.trans _ _ _ h1 h2 }

/-- Candidate schedule for a guessed makespan `T`: pads the instance by `nextPowTwo T - T` dummy
jobs, runs `solveFixedT` at precision `12 * q` on `[0, nextPowTwo T)`, and restricts back to `J`. -/
def qptasCandidate {J : Type*} [Fintype J] [LinearOrder J]
    (m q : ℕ) (prec : J → J → Prop) [DecidableRel prec] (T : ℕ) : J → ℕ :=
  let d := nextPowTwo T - T
  let sPad := solveFixedT m (12 * q) (padPrecLex prec d) (nextPowTwo T)
  fun j => sPad (toLex (Sum.inl j))

/-- Pick the minimum-makespan schedule from a list of candidate schedules on `J`. -/
def pickMinMakespan {J : Type*} [Fintype J] (init : J → ℕ) : List (J → ℕ) → J → ℕ
  | [] => init
  | s :: rest =>
    let best := pickMinMakespan init rest
    if makespan unitProc s < makespan unitProc best then s else best

private theorem pickMinMakespan_spec {J : Type*} [Fintype J] {P : (J → ℕ) → Prop}
    {init : J → ℕ} {cands : List (J → ℕ)}
    (hinit : P init) (hcands : ∀ s ∈ cands, P s) :
    P (pickMinMakespan init cands) ∧
    makespan unitProc (pickMinMakespan init cands) ≤ makespan unitProc init ∧
    ∀ s ∈ cands, makespan unitProc (pickMinMakespan init cands) ≤ makespan unitProc s := by
  induction cands with
  | nil => exact ⟨hinit, le_rfl, by simp⟩
  | cons s rest ih =>
    obtain ⟨hP, hI, hR⟩ := ih (fun x hx => hcands x (List.mem_cons_of_mem s hx))
    simp only [pickMinMakespan]
    split_ifs with hlt
    · refine ⟨hcands s List.mem_cons_self, hlt.le.trans hI, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_rfl
      · exact hlt.le.trans (hR x hxr)
    · refine ⟨hP, hI, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · exact hR x hxr

/-- **Full QPTAS Algorithm (`main.tex:272-400,916-918`)**: guesses `T ∈ {1, ..., n}`, pads each
to `nextPowTwo T`, runs `solveFixedT` at precision `12 * q`, restricts to `J`, and returns the
minimum-makespan feasible schedule. -/
def qptasSchedule {J : Type*} [Fintype J] [LinearOrder J]
    (m q : ℕ) (prec : J → J → Prop) [DecidableRel prec] : J → ℕ :=
  let n := Fintype.card J
  let cands := (List.range n).map fun i => qptasCandidate m q prec (i + 1)
  pickMinMakespan (qptasCandidate m q prec (max 1 n)) cands

/-- Total operation count of `qptasSchedule` across all `n` guesses `T ∈ {1, ..., n}` (each padded
instance has `≤ 2 * n` jobs and horizon `≤ 2 * n`). -/
@[expose] def qptasWork (m q n : ℕ) : ℕ :=
  (n + 1) * solveFixedTWork m (12 * q) (2 * n) (2 * n)

private theorem qptasWork_le_exp_step {m q n : ℕ} (hm : 0 < m) (hq : 0 < q) (hn4 : 4 ≤ n) :
    let M' := 12 * m * q
    let L := Nat.log 2 n
    qptasWork m q n ≤ n ^ (66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2)) := by
  intro M' L
  have h2n_ge4 : 4 ≤ 2 * n := by omega
  have hrt := solveFixedTWork_le_pow (m := m) (q := 12 * q) (n := 2 * n) (T := 2 * n)
    hm (by omega) h2n_ge4 (by omega)
  have hlog_eq : Nat.log 2 (2 * n) = L + 1 := by
    rw [mul_comm 2 n, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
  have hL2 : 2 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 2 ≤ n)
  have hk_le : paramK m (12 * q) (2 * n) ≤ (2 * M' * L) ^ (M' + 1) := by
    rw [paramK_eq_of_ge_two (by omega), hlog_eq]
    have h1 : m * (12 * q) * (L + 1) ≤ 2 * M' * L := by
      have : m * (12 * q) = M' := by dsimp only [M']; ring
      rw [this]
      nlinarith
    have heq : m * (12 * q) + 1 = M' + 1 := by dsimp only [M']; ring
    rw [heq]
    exact Nat.pow_le_pow_left h1 _
  have hD_le : maxDepth m (12 * q) (2 * n) ≤ 2 * L := by
    have h1 : (L + 1) / (m * (12 * q)) ≤ L := by
      have hpos : 2 ≤ m * (12 * q) := by nlinarith
      exact (Nat.div_le_div_left hpos (by omega)).trans (by omega)
    have h2 := maxDepth_le_of_div_le (m := m) (q := 12 * q) (n := 2 * n) (hlog_eq ▸ h1)
    omega
  have h2n_le : 2 * n ≤ n ^ 2 := by nlinarith
  have hnp1_le : n + 1 ≤ n ^ 2 := by nlinarith
  have hwork_pow : qptasWork m q n ≤ n ^ (2 + 32 * paramK m (12 * q) (2 * n) *
      maxDepth m (12 * q) (2 * n)) := by
    unfold qptasWork
    calc (n + 1) * solveFixedTWork m (12 * q) (2 * n) (2 * n)
        ≤ n ^ 2 * (2 * n) ^ (16 * paramK m (12 * q) (2 * n) * maxDepth m (12 * q) (2 * n)) :=
          Nat.mul_le_mul hnp1_le hrt
      _ ≤ n ^ 2 * (n ^ 2) ^ (16 * paramK m (12 * q) (2 * n) * maxDepth m (12 * q) (2 * n)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2n_le _)
      _ = n ^ (2 + 32 * paramK m (12 * q) (2 * n) * maxDepth m (12 * q) (2 * n)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hM'_ge : 1 ≤ M' := by dsimp only [M']; nlinarith
  have hpos_term : 1 ≤ (2 * M' * L) ^ (M' + 1) * L :=
    Nat.mul_pos (Nat.pow_pos (by nlinarith)) (by omega)
  have hexp : 2 + 32 * paramK m (12 * q) (2 * n) * maxDepth m (12 * q) (2 * n) ≤
      66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2) := by
    calc 2 + 32 * paramK m (12 * q) (2 * n) * maxDepth m (12 * q) (2 * n)
        ≤ 2 + 32 * (2 * M' * L) ^ (M' + 1) * (2 * L) := by gcongr
      _ = 2 + 64 * ((2 * M' * L) ^ (M' + 1) * L) := by ring
      _ ≤ 66 * ((2 * M' * L) ^ (M' + 1) * L) := by omega
      _ = 66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2) := by rw [mul_pow, pow_succ]; ring
  exact hwork_pow.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- **Theorem 1 (`main.tex:916-918`)**: For any `m ≥ 1`, `q = 1 / ε ≥ 1`, and any nonempty finite
strict partial order `(J, prec)`, `qptasSchedule m q prec` outputs a feasible schedule with
makespan at most `(1 + 1 / q) * optMakespan m prec`, and for all `n ≥ 4` its total work
`qptasWork m q n` is bounded by `n ^ ((Nat.log 2 n) ^ ((12 * m * q)^2 + 3 * (12 * m * q) + 12))`.
See `theorem_qptas_asymp` for the linear-in-`m/ε` exponent once `12 * m * q ≤ Nat.log 2 n`. -/
theorem theorem_qptas {J : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
    {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    {prec : J → J → Prop} [DecidableRel prec] (hord : IsStrictOrder J prec) :
    IsFeasible m prec unitProc (qptasSchedule m q prec) ∧
    (makespan unitProc (qptasSchedule m q prec) : ℝ) ≤
      (1 + (1 : ℝ) / (q : ℝ)) * (optMakespan m prec : ℝ) ∧
    (4 ≤ Fintype.card J →
      qptasWork m q (Fintype.card J) ≤
        (Fintype.card J) ^
          ((Nat.log 2 (Fintype.card J)) ^ ((12 * m * q) ^ 2 + 3 * (12 * m * q) + 12))) := by
  have hcand_feas : ∀ T, IsFeasible m prec unitProc (qptasCandidate m q prec T) := by
    intro T
    set d := nextPowTwo T - T
    have hfs := (isFeasible_solveFixedT (q := 12 * q) hm
      (isStrictOrder_padPrecLex hord d) (nextPowTwo T)).1
    have hfs' : IsFeasible m (padPrec prec d) unitProc
        (fun x => solveFixedT m (12 * q) (padPrecLex prec d) (nextPowTwo T) (toLex x)) :=
      ⟨fun u v huv => hfs.1 (toLex u) (toLex v) huv,
       fun t => by
         have hcard := hfs.2 t
         have hbij : (running unitProc (fun x =>
             solveFixedT m (12 * q) (padPrecLex prec d) (nextPowTwo T) (toLex x)) t).card ≤
             (running unitProc
               (solveFixedT m (12 * q) (padPrecLex prec d) (nextPowTwo T)) t).card := by
           refine Finset.card_le_card_of_injOn toLex ?_ ?_
           · intro x hx
             simp only [Finset.mem_coe, mem_running_unit] at hx ⊢
             exact hx
           · intro x _ y _ hxy
             exact toLex.injective hxy
         exact hbij.trans hcard⟩
    exact (restrict_padSchedule hfs').1
  obtain ⟨hfeas, _, hmin⟩ := pickMinMakespan_spec (P := IsFeasible m prec unitProc)
    (init := qptasCandidate m q prec (max 1 (Fintype.card J)))
    (cands := (List.range (Fintype.card J)).map fun i => qptasCandidate m q prec (i + 1))
    (hcand_feas _) (fun s hs => by
      simp only [List.mem_map] at hs
      obtain ⟨i, _, rfl⟩ := hs
      exact hcand_feas _)
  refine ⟨hfeas, ?_, ?_⟩
  · -- Approximation ratio `(1 + 1 / q) * optMakespan m prec` via `T = optMakespan m prec`.
    set T := optMakespan m prec
    have hTpos : 0 < T := optMakespan_pos hm hord
    have hTn : T ≤ Fintype.card J := optMakespan_le_card hm hord
    have hT_mem : qptasCandidate m q prec T ∈
        (List.range (Fintype.card J)).map fun i => qptasCandidate m q prec (i + 1) := by
      rw [List.mem_map]
      exact ⟨T - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    have hmk_le_T : makespan unitProc (qptasSchedule m q prec) ≤
        makespan unitProc (qptasCandidate m q prec T) := hmin _ hT_mem
    set d := nextPowTwo T - T
    have hT_le_T' : T ≤ nextPowTwo T := le_nextPowTwo T
    have hT'_eq : nextPowTwo T = 2 ^ Nat.clog 2 T := rfl
    have hopt_lex : optMakespan m (padPrecLex prec d) ≤ 2 ^ Nat.clog 2 T := by
      obtain ⟨s, hs, hmk⟩ := exists_optMakespan hm hord
      obtain ⟨hs', hmk'⟩ := extend_padSchedule (d := d) hm hs
      let sL : Lex (J ⊕ Fin d) → ℕ := fun x =>
        (fun y : PadJob J d => match y with
          | .inl j => s j
          | .inr a => makespan unitProc s + a.val) (ofLex x)
      have hsL : IsFeasible m (padPrecLex prec d) unitProc sL :=
        ⟨fun u v huv => hs'.1 (ofLex u) (ofLex v) huv,
         fun τ => by
           have hbij : (running unitProc sL τ).card ≤
               (running unitProc (fun y : PadJob J d => match y with
                 | .inl j => s j
                 | .inr a => makespan unitProc s + a.val) τ).card := by
             refine Finset.card_le_card_of_injOn ofLex ?_ ?_
             · intro x hx; simp only [Finset.mem_coe, mem_running_unit] at hx ⊢; exact hx
             · intro x _ y _ hxy; exact ofLex.injective hxy
           exact hbij.trans (hs'.2 τ)⟩
      have hmkL : makespan unitProc sL ≤ 2 ^ Nat.clog 2 T := by
        rw [makespan_le_iff]
        intro x
        have h1 := le_makespan unitProc (fun y : PadJob J d => match y with
          | .inl j => s j
          | .inr a => makespan unitProc s + a.val) (ofLex x)
        have h2 : makespan unitProc s + d = 2 ^ Nat.clog 2 T := by
          rw [hmk]; dsimp only [d]; rw [hT'_eq] at hT_le_T' ⊢; omega
        change sL x + unitProc x ≤ 2 ^ Nat.clog 2 T
        exact (h1.trans hmk').trans_eq h2
      exact (optMakespan_le hsL).trans hmkL
    have hcard_lex : 2 ^ Nat.clog 2 T ≤ Fintype.card (Lex (J ⊕ Fin d)) := by
      have hcard_eq : Fintype.card (Lex (J ⊕ Fin d)) = Fintype.card J + d := by
        rw [Fintype.card_lex, Fintype.card_sum, Fintype.card_fin]
      rw [hcard_eq]
      dsimp only [d]; rw [hT'_eq] at hT_le_T' ⊢
      omega
    obtain ⟨hpad_feas, hpad_mk⟩ := lemma_makespan (J := Lex (J ⊕ Fin d))
      (m := m) (q := 12 * q) (t := Nat.clog 2 T) hm (by omega)
      (isStrictOrder_padPrecLex hord d) hopt_lex hcard_lex
    let sPad := solveFixedT m (12 * q) (padPrecLex prec d) (nextPowTwo T)
    let sPadSum : PadJob J d → ℕ := fun x => sPad (toLex x)
    have hsPadSum_feas : IsFeasible m (padPrec prec d) unitProc sPadSum :=
      ⟨fun u v huv => hpad_feas.1 (toLex u) (toLex v) huv,
       fun τ => by
         have hbij : (running unitProc sPadSum τ).card ≤ (running unitProc sPad τ).card := by
           refine Finset.card_le_card_of_injOn toLex ?_ ?_
           · intro x hx; simp only [Finset.mem_coe, mem_running_unit] at hx ⊢; exact hx
           · intro x _ y _ hxy; exact toLex.injective hxy
         exact hbij.trans (hpad_feas.2 τ)⟩
    have hsPadSum_mk : makespan unitProc sPadSum ≤ makespan unitProc sPad := by
      rw [makespan_le_iff]
      intro x
      exact le_makespan unitProc sPad (toLex x)
    have hδ : (0 : ℝ) ≤ 6 * ((1 : ℝ) / ((12 * q : ℕ) : ℝ)) := by positivity
    have hsPadSum_approx : (makespan unitProc sPadSum : ℝ) ≤
        (1 + 6 * ((1 : ℝ) / ((12 * q : ℕ) : ℝ))) * (nextPowTwo T : ℝ) :=
      (Nat.cast_le.mpr hsPadSum_mk).trans (by simpa only [← hT'_eq] using hpad_mk)
    have hrestrict := (makespan_restrict_pad_le hδ hTpos hsPadSum_feas hsPadSum_approx).2
    have h2δ : 2 * (6 * ((1 : ℝ) / ((12 * q : ℕ) : ℝ))) = (1 : ℝ) / (q : ℝ) := by
      have hqR : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast
      field_simp
      ring
    rw [h2δ] at hrestrict
    exact (Nat.cast_le.mpr hmk_le_T).trans hrestrict
  · -- Runtime bound for `n ≥ 4`.
    intro hn4
    set n := Fintype.card J
    set M' := 12 * m * q
    set L := Nat.log 2 n
    have hL2 : 2 ≤ L :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 2 ≤ n)
    have hstep := qptasWork_le_exp_step hm hq hn4
    have h2M'_pow : 2 * M' ≤ L ^ (M' + 1) := by
      calc 2 * M' ≤ 2 * 2 ^ M' := Nat.mul_le_mul_left 2 (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (M' + 1) := by rw [pow_succ']
        _ ≤ L ^ (M' + 1) := Nat.pow_le_pow_left hL2 _
    have h66 : 66 ≤ L ^ 7 := by
      calc 66 ≤ 2 ^ 7 := by norm_num
        _ ≤ L ^ 7 := Nat.pow_le_pow_left hL2 7
    have hexp : 66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2) ≤ L ^ (M' ^ 2 + 3 * M' + 12) := by
      calc 66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2)
          ≤ L ^ 7 * (L ^ (M' + 1)) ^ (M' + 1) * L ^ (M' + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h66 (Nat.pow_le_pow_left h2M'_pow _))
        _ = L ^ (7 + (M' + 1) * (M' + 1) + (M' + 2)) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ ≤ L ^ (M' ^ 2 + 3 * M' + 12) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact hstep.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- **Asymptotic Runtime Form of Theorem 1 (`main.tex:406-416,916-918`)**: Once
`12 * m * q ≤ Nat.log 2 n` (for `n ≥ 4`), the total work of `qptasSchedule` satisfies
`qptasWork m q n ≤ n ^ ((Nat.log 2 n) ^ (36 * m * q + 11))`, matching Lemma 1's
`n ^ ((log₂ n) ^ O(m / ε))` scaling with linear dependence on `m / ε` in the exponent. -/
theorem theorem_qptas_asymp {m q n : ℕ} (hm : 0 < m) (hq : 0 < q) (hn4 : 4 ≤ n)
    (hL : 12 * m * q ≤ Nat.log 2 n) :
    qptasWork m q n ≤ n ^ ((Nat.log 2 n) ^ (36 * m * q + 11)) := by
  set M' := 12 * m * q
  set L := Nat.log 2 n
  have hL2 : 2 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 2 ≤ n)
  have hstep := qptasWork_le_exp_step hm hq hn4
  have h2M'_le : 2 * M' ≤ L ^ 2 := by
    calc 2 * M' ≤ 2 * L := Nat.mul_le_mul_left 2 hL
      _ ≤ L * L := Nat.mul_le_mul_right L hL2
      _ = L ^ 2 := by ring
  have h66 : 66 ≤ L ^ 7 := by
    calc 66 ≤ 2 ^ 7 := by norm_num
      _ ≤ L ^ 7 := Nat.pow_le_pow_left hL2 7
  have hexp : 66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2) ≤ L ^ (36 * m * q + 11) := by
    calc 66 * (2 * M') ^ (M' + 1) * L ^ (M' + 2)
        ≤ L ^ 7 * (L ^ 2) ^ (M' + 1) * L ^ (M' + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h66 (Nat.pow_le_pow_left h2M'_le _))
      _ = L ^ (7 + 2 * (M' + 1) + (M' + 2)) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ = L ^ (36 * m * q + 11) := by congr 1; dsimp only [M']; ring
  exact hstep.trans (Nat.pow_le_pow_right (by omega) hexp)

end Theorem1

/-! ### Non-degenerate joint-hypothesis non-vacuity witness -/

section NonVacuity

/-- Concrete non-trivial transitive DAG on `Fin 6` (neither a chain nor an antichain):
`0 ≺ 1 ≺ 2`, `0 ≺ 3 ≺ 4 ≺ 5`, `1 ≺ 4`, `1 ≺ 5`, `0 ≺ 2`, `0 ≺ 4`, `0 ≺ 5`, `3 ≺ 5`. -/
@[expose] def witnessPrec (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 4 ∨ v = 5)) ∨
  (u = 3 ∧ (v = 4 ∨ v = 5)) ∨
  (u = 4 ∧ v = 5)

instance instDecidableRelWitnessPrec : DecidableRel witnessPrec := fun u v => by
  unfold witnessPrec; infer_instance

private theorem witnessPrec_strictOrder : IsStrictOrder (Fin 6) witnessPrec :=
  { irrefl := by decide
    trans := by decide }

/-- Non-degenerate joint-hypothesis witness for `lemma_makespan` and `theorem_qptas`:
on the non-trivial 6-job DAG `witnessPrec` with `m = 3` machines and `q = 2` (`ε = 1 / 2`),
`optMakespan = 4 = 2^2` (neither a chain nor an antichain), and both `lemma_makespan` and
`theorem_qptas` apply unconditionally. -/
theorem qptas_nonvacuous_witness :
    IsStrictOrder (Fin 6) witnessPrec ∧
    optMakespan 3 witnessPrec = 4 ∧
    (∃ u v : Fin 6, witnessPrec u v) ∧
    (∃ u v : Fin 6, u ≠ v ∧ ¬ witnessPrec u v ∧ ¬ witnessPrec v u) ∧
    IsFeasible 3 witnessPrec unitProc (qptasSchedule 3 2 witnessPrec) ∧
    (makespan unitProc (qptasSchedule 3 2 witnessPrec) : ℝ) ≤
      (1 + (1 : ℝ) / (2 : ℝ)) * (optMakespan 3 witnessPrec : ℝ) := by
  have hord := witnessPrec_strictOrder
  let s4 : Fin 6 → ℕ := ![0, 1, 2, 1, 2, 3]
  have hs4_feas : IsFeasible 3 witnessPrec unitProc s4 := by
    refine ⟨by decide, fun t => ?_⟩
    by_cases ht : t < 4
    · interval_cases t <;> (rw [running_unit_eq_filter]; decide)
    · have hemp : running unitProc s4 t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [mem_running_unit] at hj
        fin_cases j <;> simp [s4] at hj <;> omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 3
  have hs4_mk : makespan unitProc s4 ≤ 4 := by
    rw [makespan_unit_le_iff]
    intro j
    fin_cases j <;> simp [s4]
  have hopt_le4 : optMakespan 3 witnessPrec ≤ 4 := (optMakespan_le hs4_feas).trans hs4_mk
  have hopt_ge4 : 4 ≤ optMakespan 3 witnessPrec := by
    obtain ⟨s, hs, hmk⟩ := exists_optMakespan (m := 3) (by omega) hord
    have hprec := (isFeasible_unit_iff.mp hs).1
    have h01 := hprec 0 1 (by decide)
    have h14 := hprec 1 4 (by decide)
    have h45 := hprec 4 5 (by decide)
    have h5 := le_makespan_unit s 5
    omega
  have hopt_eq : optMakespan 3 witnessPrec = 4 := le_antisymm hopt_le4 hopt_ge4
  obtain ⟨hf, happrox, _⟩ := theorem_qptas (J := Fin 6) (m := 3) (q := 2) (by omega) (by omega) hord
  refine ⟨hord, hopt_eq, ⟨0, 1, by decide⟩, ⟨1, 3, by decide, by decide, by decide⟩, hf, ?_⟩
  simpa using happrox

end NonVacuity

end Papers.arxiv_2501_09091
