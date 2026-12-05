module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.QBFReduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Section 3: Diamond-Chain Winning Characterization, Theorem 2, Example 1 & Expanded QBF Games

This module proves the general play-vs-quantifier-game equivalence for subdivided diamond-chain
arenas (`diamondChainArena_win_iff`) and applies it to:
* the paper's direct Fijalkow–Horn game `qbfGame` (**Theorem 2**, `main.tex:283–285`),
* **Example 1** (`main.tex:287–351`), and
* the exact-width, pairwise-disjoint expanded game `qbfExpandedGame` used for `PSPACE`-hardness
  of `GenReachSizeThree`, `MaxGenReachSizeTwo`, and `MaxGenReachPromiseSizeThree`, as well as
  `NP`-hardness of `EveMaxGenReachSizeTwo` and `coNP`-hardness of `AdamMaxGenReachSizeTwo`.

## Main definitions

* `Papers.arxiv_2509_14091.QBFBitEval`: quantifier-prefix evaluation over choice bitstrings.
* `Papers.arxiv_2509_14091.dcTrace`: deterministic play trace in `diamondChainArena`.
* `Papers.arxiv_2509_14091.qbfGame`: direct Fijalkow–Horn QBF-to-`GenReach` game.
* `Papers.arxiv_2509_14091.example1Quantifiers`, `Papers.arxiv_2509_14091.example1Matrix`,
  `Papers.arxiv_2509_14091.example1Game`: Example 1 (`main.tex:287–351`).
* `Papers.arxiv_2509_14091.qbfSlotVert`, `Papers.arxiv_2509_14091.qbfExpandedGame`: exact-width
  `w`, pairwise-disjoint target QBF game on a pathwidth-`≤ 2` DAG.

## Main results

* `Papers.arxiv_2509_14091.diamondChainArena_win_iff`: Eve wins `W` on `diamondChainArena` iff
  `QBFBitEval` holds for `fun bs => W (dcTrace ... bs)`.
* `Papers.arxiv_2509_14091.evWinsGenReach_qbfGame_iff`: **Theorem 2** (`main.tex:283–285`).
* `Papers.arxiv_2509_14091.example1Game_not_evWins`: verified Example 1 (`main.tex:287–351`).
* `Papers.arxiv_2509_14091.qbfExpandedGame_allTargetsCard`: every target set has exact size `w`.
* `Papers.arxiv_2509_14091.evWinsMaxGenReach_qbfExpandedGame_iff`: exact `MaxGenReach` threshold
  characterization on `qbfExpandedGame`.
* `Papers.arxiv_2509_14091.evWinsGenReach_qbfExpandedGame_iff`: exact `GenReach` characterization
  on `qbfExpandedGame`.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Logic.PL

/-! ### Winning Characterization of Diamond-Chain Arenas -/

/-- The unique vertex path traced through `diamondChainArena` when choices are `bs : List Bool`
(with `bs.length = qs.length`). -/
@[expose]
def dcTrace (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ) (bs : List Bool)
    (step : ℕ) : Fin (qs.length * (2 * L + 1) + 1 + D) :=
  if h : step < qs.length * (L + 1) then
    let i := step / (L + 1)
    let r := step % (L + 1)
    have hi : i < qs.length := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))
    have hstep : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ hi
    have hmul : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
    have hr : r < L + 1 := Nat.mod_lt _ (by omega)
    if r = 0 then ⟨i * (2 * L + 1), by omega⟩
    else if bs.getD i false then ⟨i * (2 * L + 1) + r, by omega⟩
    else ⟨i * (2 * L + 1) + L + r, by omega⟩
  else ⟨qs.length * (2 * L + 1), by omega⟩

private theorem dcTrace_step_eq (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    (bs : List Bool) (step : ℕ) :
    (diamondChainArena qs L hL D numTargets targets).adj
      (dcTrace qs L hL D bs step) (dcTrace qs L hL D bs (step + 1)) = true := by
  change diamondChainAdj qs.length L
    (dcTrace qs L hL D bs step).val (dcTrace qs L hL D bs (step + 1)).val = true
  by_cases h : step < qs.length * (L + 1)
  · set i := step / (L + 1) with hi_def
    set r := step % (L + 1) with hr_def
    have hi : i < qs.length := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))
    have hdm : i * (L + 1) + r = step := by rw [Nat.mul_comm]; exact Nat.div_add_mod step (L + 1)
    have hr : r < L + 1 := Nat.mod_lt _ (by omega)
    have hstep_le : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ hi
    have hmul : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
    have hst : 0 < 2 * L + 1 := by omega
    by_cases hr0 : r = 0
    · have h1 : step + 1 < qs.length * (L + 1) := by
        have : (i + 1) * (L + 1) ≤ qs.length * (L + 1) := Nat.mul_le_mul_right _ hi
        have : (i + 1) * (L + 1) = i * (L + 1) + (L + 1) := by ring
        omega
      have hdiv1 : (step + 1) / (L + 1) = i := by
        rw [show step + 1 = 1 + (L + 1) * i by linarith, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (step + 1) % (L + 1) = 1 := by
        rw [show step + 1 = 1 + (L + 1) * i by linarith, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      dsimp only [dcTrace]
      simp only [h, h1, ↓reduceDIte, ← hi_def, ← hr_def, hr0, ↓reduceIte, hdiv1, hmod1,
        show (1 : ℕ) ≠ 0 by omega]
      have hlt_x : i * (2 * L + 1) < qs.length * (2 * L + 1) := by omega
      have hmod_x : (i * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left i (2 * L + 1)
      cases hb : bs.getD i false <;>
        simp [diamondChainAdj_choice hlt_x hmod_x, Nat.mul_div_cancel i hst]
      omega
    · by_cases hrL : r < L
      · have h1 : step + 1 < qs.length * (L + 1) := by
          have : (i + 1) * (L + 1) ≤ qs.length * (L + 1) := Nat.mul_le_mul_right _ hi
          have : (i + 1) * (L + 1) = i * (L + 1) + (L + 1) := by ring
          omega
        have hdiv1 : (step + 1) / (L + 1) = i := by
          rw [show step + 1 = (r + 1) + (L + 1) * i by linarith,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod1 : (step + 1) % (L + 1) = r + 1 := by
          rw [show step + 1 = (r + 1) + (L + 1) * i by linarith, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        dsimp only [dcTrace]
        simp only [h, h1, ↓reduceDIte, ← hi_def, ← hr_def, hr0, ↓reduceIte, hdiv1, hmod1,
          show r + 1 ≠ 0 by omega]
        cases hb : bs.getD i false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmod_x : (i * (2 * L + 1) + L + r) % (2 * L + 1) = L + r := by
            rw [show i * (2 * L + 1) + L + r = (L + r) + (2 * L + 1) * i by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [diamondChainAdj_false_step
            (show i * (2 * L + 1) + L + r < qs.length * (2 * L + 1) by omega)
            (by rw [hmod_x]; omega) (by rw [hmod_x]; omega) (by rw [hmod_x]; omega)
            (by rw [hmod_x]; omega)]
          simp only [decide_eq_true_eq]
          omega
        · simp only [↓reduceIte]
          have hmod_x : (i * (2 * L + 1) + r) % (2 * L + 1) = r := by
            rw [show i * (2 * L + 1) + r = r + (2 * L + 1) * i by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [diamondChainAdj_true_step
            (show i * (2 * L + 1) + r < qs.length * (2 * L + 1) by omega)
            (by rw [hmod_x]; exact hr0) (by rw [hmod_x]; exact hrL)]
          simp only [decide_eq_true_eq]
          omega
      · have hreq : r = L := by omega
        have hnext_val : (dcTrace qs L hL D bs (step + 1)).val = (i + 1) * (2 * L + 1) := by
          have hstep1 : step + 1 = (i + 1) * (L + 1) := by nlinarith
          by_cases h1 : step + 1 < qs.length * (L + 1)
          · have hdiv1 : (step + 1) / (L + 1) = i + 1 := by
              rw [hstep1, Nat.mul_div_cancel _ (by omega)]
            have hmod1 : (step + 1) % (L + 1) = 0 := by rw [hstep1, Nat.mul_mod_left]
            simp [dcTrace, h1, hdiv1, hmod1]
          · have hik : i + 1 = qs.length := by
              have : (i + 1) * (L + 1) ≤ qs.length * (L + 1) := Nat.mul_le_mul_right _ hi
              nlinarith
            simp [dcTrace, h1, hik]
        rw [hnext_val]
        dsimp only [dcTrace]
        simp only [h, ↓reduceDIte, ← hi_def, ← hr_def, hreq, show L ≠ 0 by omega, ↓reduceIte]
        cases hb : bs.getD i false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdiv_x : (i * (2 * L + 1) + L + L) / (2 * L + 1) = i := by
            rw [show i * (2 * L + 1) + L + L = (2 * L) + (2 * L + 1) * i by ring,
              Nat.add_mul_div_left _ _ hst, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmod_x : (i * (2 * L + 1) + L + L) % (2 * L + 1) = 2 * L := by
            rw [show i * (2 * L + 1) + L + L = (2 * L) + (2 * L + 1) * i by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [diamondChainAdj_false_end
            (show i * (2 * L + 1) + L + L < qs.length * (2 * L + 1) by omega)
            (by rw [hmod_x]; omega) (by rw [hmod_x]; omega) (by rw [hmod_x]; omega)
            (by rw [hmod_x]; omega), hdiv_x]
          simp
        · simp only [↓reduceIte]
          have hdiv_x : (i * (2 * L + 1) + L) / (2 * L + 1) = i := by
            rw [show i * (2 * L + 1) + L = L + (2 * L + 1) * i by ring,
              Nat.add_mul_div_left _ _ hst, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmod_x : (i * (2 * L + 1) + L) % (2 * L + 1) = L := by
            rw [show i * (2 * L + 1) + L = L + (2 * L + 1) * i by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [diamondChainAdj_true_end
            (show i * (2 * L + 1) + L < qs.length * (2 * L + 1) by omega)
            (by rw [hmod_x]; omega) hmod_x, hdiv_x]
          simp
  · have h1 : ¬ step + 1 < qs.length * (L + 1) := by omega
    simp [dcTrace, h, h1, diamondChainAdj_of_ge (lt_irrefl (qs.length * (2 * L + 1)))]

/-- Quantifier-prefix game evaluation directly on the choice bitstring `bs`. -/
@[expose]
def QBFBitEval : List Bool → List Bool → (List Bool → Prop) → Prop
  | [], acc, P => P acc
  | true :: rest, acc, P => ∃ b : Bool, QBFBitEval rest (acc ++ [b]) P
  | false :: rest, acc, P => ∀ b : Bool, QBFBitEval rest (acc ++ [b]) P

private theorem qbfBitEval_iff_qbfGameEval_aux (qs : List (Bool × ℕ)) (prefVars : List ℕ)
    (pref : List Bool) (hlen : pref.length = prefVars.length) (σ : ℕ → Bool)
    (P : (ℕ → Bool) → Prop) :
    QBFBitEval (qs.map Prod.fst) pref
        (fun bs => P (QBF.updates σ (prefVars ++ qs.map Prod.snd) bs)) ↔
      QBFGameEval qs (QBF.updates σ prefVars pref) P := by
  have hupd_append : ∀ (vs : List ℕ) (ps : List Bool) (τ : ℕ → Bool) (v : ℕ) (b : Bool),
      ps.length = vs.length →
      QBF.updates τ (vs ++ [v]) (ps ++ [b]) = Function.update (QBF.updates τ vs ps) v b := by
    intro vs
    induction vs with
    | nil =>
      intro ps τ v b h
      obtain rfl := List.length_eq_zero_iff.mp h
      rfl
    | cons a vs ihv =>
      intro ps τ v b h
      cases ps with
      | nil => simp at h
      | cons c cs =>
        simp only [List.cons_append, QBF.updates]
        exact ihv cs (Function.update τ a c) v b (by simpa using h)
  induction qs generalizing prefVars pref with
  | nil => simp [QBFBitEval, qbfGameEval_nil]
  | cons q qs ih =>
    rcases q with ⟨_ | _, v⟩
    · simp only [List.map_cons, QBFBitEval, qbfGameEval_cons_false]
      refine forall_congr' fun b => ?_
      have hih := ih (prefVars ++ [v]) (pref ++ [b]) (by simp [hlen])
      rw [List.append_assoc, List.singleton_append] at hih
      rw [← hupd_append prefVars pref σ v b hlen]
      exact hih
    · simp only [List.map_cons, QBFBitEval, qbfGameEval_cons_true]
      refine exists_congr fun b => ?_
      have hih := ih (prefVars ++ [v]) (pref ++ [b]) (by simp [hlen])
      rw [List.append_assoc, List.singleton_append] at hih
      rw [← hupd_append prefVars pref σ v b hlen]
      exact hih

private theorem qbfBitEval_iff_qbfGameEval (qs : List (Bool × ℕ)) (σ : ℕ → Bool)
    (P : (ℕ → Bool) → Prop) :
    QBFBitEval (qs.map Prod.fst) [] (fun bs => P (QBF.updates σ (qs.map Prod.snd) bs)) ↔
      QBFGameEval qs σ P := by
  simpa [QBF.updates] using qbfBitEval_iff_qbfGameEval_aux qs [] [] rfl σ P

/-- Prefix of `dcTrace` up to step `i * (L + 1)` depends only on the first `i` bits of `bs`. -/
private theorem dcTrace_eq_of_take_eq (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    {bs₁ bs₂ : List Bool} {i step : ℕ} (hstep : step ≤ i * (L + 1))
    (hagree : ∀ j < i, bs₁.getD j false = bs₂.getD j false) :
    dcTrace qs L hL D bs₁ step = dcTrace qs L hL D bs₂ step := by
  dsimp only [dcTrace]
  by_cases h : step < qs.length * (L + 1)
  · simp only [h, ↓reduceDIte]
    by_cases hr0 : step % (L + 1) = 0
    · simp only [hr0, ↓reduceIte]
    · simp only [hr0, ↓reduceIte]
      have hdiv : step / (L + 1) < i := by
        rcases lt_or_eq_of_le hstep with hlt | rfl
        · exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm _ _))
        · exact absurd (Nat.mul_mod_left i (L + 1)) hr0
      rw [hagree _ hdiv]
  · simp only [h, ↓reduceDIte]

/-- Unique successor of any non-choice vertex `u` in `diamondChainArena`. -/
private theorem dc_unique_succ (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    {u v₁ v₂ : Fin (qs.length * (2 * L + 1) + 1 + D)}
    (hnotChoice : ¬ (u.val < qs.length * (2 * L + 1) ∧ u.val % (2 * L + 1) = 0))
    (h1 : (diamondChainArena qs L hL D numTargets targets).adj u v₁ = true)
    (h2 : (diamondChainArena qs L hL D numTargets targets).adj u v₂ = true) :
    v₁ = v₂ :=
  Fin.ext (diamondChainAdj_unique_of_nonChoice hnotChoice h1 h2)

/-- At a choice vertex `u` with `u.val = i * (2 * L + 1)`, the two outgoing edges go to
`i * (2 * L + 1) + 1` (`true`) and `i * (2 * L + 1) + 1 + L` (`false`). -/
private theorem dc_choice_succ_iff (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    {i : ℕ} (hi : i < qs.length)
    {u v : Fin (qs.length * (2 * L + 1) + 1 + D)} (hu : u.val = i * (2 * L + 1)) :
    (diamondChainArena qs L hL D numTargets targets).adj u v = true ↔
      v.val = i * (2 * L + 1) + 1 ∨ v.val = i * (2 * L + 1) + 1 + L := by
  have hlt : i * (2 * L + 1) < qs.length * (2 * L + 1) :=
    Nat.mul_lt_mul_of_pos_right hi (by omega)
  have hdiv : (i * (2 * L + 1)) / (2 * L + 1) = i := Nat.mul_div_cancel i (by omega)
  have hmod : (i * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left i (2 * L + 1)
  change diamondChainAdj qs.length L u.val v.val = true ↔ _
  rw [hu, diamondChainAdj_choice hlt hmod, hdiv]
  simp

private theorem dcTrace_at_choice (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (bs : List Bool) {i : ℕ} (hi : i ≤ qs.length) :
    (dcTrace qs L hL D bs (i * (L + 1))).val = i * (2 * L + 1) := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have h : i * (L + 1) < qs.length * (L + 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have hdiv : (i * (L + 1)) / (L + 1) = i := Nat.mul_div_cancel i (by omega)
    have hmod : (i * (L + 1)) % (L + 1) = 0 := Nat.mul_mod_left i (L + 1)
    simp only [dcTrace, h, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
  · simp [dcTrace]

private theorem dcTrace_at_branch (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (bs : List Bool) {i : ℕ} (hi : i < qs.length) :
    (dcTrace qs L hL D bs (i * (L + 1) + 1)).val =
      if bs.getD i false then i * (2 * L + 1) + 1 else i * (2 * L + 1) + 1 + L := by
  have h : i * (L + 1) + 1 < qs.length * (L + 1) := by
    have : (i + 1) * (L + 1) ≤ qs.length * (L + 1) := Nat.mul_le_mul_right _ hi
    nlinarith
  have hdiv : (i * (L + 1) + 1) / (L + 1) = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (i * (L + 1) + 1) % (L + 1) = 1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [dcTrace, h, ↓reduceDIte, hdiv, hmod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  cases bs.getD i false <;> simp; omega

/-- Any winning predicate `W` on plays in `diamondChainArena` is won by Eve iff the choice-bit
game `QBFBitEval (qs.map Prod.fst) [] (fun bs => W (dcTrace qs L hL D bs))` holds. -/
theorem diamondChainArena_win_iff (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    (W : (ℕ → Fin (qs.length * (2 * L + 1) + 1 + D)) → Prop) :
    (∃ σ : (diamondChainArena qs L hL D numTargets targets).EveStrategy,
      ∀ τ : (diamondChainArena qs L hL D numTargets targets).AdamStrategy,
        W ((diamondChainArena qs L hL D numTargets targets).play σ τ
          (diamondChainArena qs L hL D numTargets targets).start)) ↔
      QBFBitEval (qs.map Prod.fst) [] (fun bs => W (dcTrace qs L hL D bs)) := by
  classical
  let G := diamondChainArena qs L hL D numTargets targets
  let tr (bs : List Bool) (s : ℕ) : Fin G.numVerts :=
    ⟨(dcTrace qs L hL D bs s).val, (dcTrace qs L hL D bs s).isLt⟩
  let histOf (bs : List Bool) (i : ℕ) : List (Fin G.numVerts) :=
    (List.range (i * (L + 1))).map (tr bs)
  let choiceVert (i : ℕ) (hi : i < qs.length) : Fin G.numVerts :=
    ⟨i * (2 * L + 1), by
      have : i * (2 * L + 1) < qs.length * (2 * L + 1) :=
        Nat.mul_lt_mul_of_pos_right hi (by omega)
      change i * (2 * L + 1) < qs.length * (2 * L + 1) + 1 + D
      omega⟩
  let branchVert (i : ℕ) (hi : i < qs.length) (b : Bool) : Fin G.numVerts :=
    ⟨if b then i * (2 * L + 1) + 1 else i * (2 * L + 1) + 1 + L, by
      have hle : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ hi
      have hmul : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
      change (if b then i * (2 * L + 1) + 1 else i * (2 * L + 1) + 1 + L) <
        qs.length * (2 * L + 1) + 1 + D
      split_ifs <;> omega⟩
  have hbranch_adj : ∀ (i : ℕ) (hi : i < qs.length) (b : Bool),
      G.adj (choiceVert i hi) (branchVert i hi b) = true := fun i hi b => by
    refine (dc_choice_succ_iff qs L hL D numTargets targets hi
      (u := choiceVert i hi) (v := branchVert i hi b) rfl).mpr ?_
    cases b <;> simp [branchVert]
  have hisEve_choice : ∀ (i : ℕ) (hi : i < qs.length),
      G.isEve (choiceVert i hi) = (qs[i]'hi).1 := fun i hi => by
    have hlt : i * (2 * L + 1) < qs.length * (2 * L + 1) :=
      Nat.mul_lt_mul_of_pos_right hi (by omega)
    have hdiv : (i * (2 * L + 1)) / (2 * L + 1) = i := Nat.mul_div_cancel i (by omega)
    have hmod : (i * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left i (2 * L + 1)
    change (if h : (choiceVert i hi).val < qs.length * (2 * L + 1) ∧
        (choiceVert i hi).val % (2 * L + 1) = 0 then
        (qs.getD ((choiceVert i hi).val / (2 * L + 1)) (true, 0)).1 else true) = (qs[i]'hi).1
    simp only [choiceVert, hlt, hmod, and_self, ↓reduceDIte, hdiv,
      List.getD_eq_getElem _ _ hi]
  -- Any play matches `dcTrace qs L hL D bs` if choices at `c(i)` match `bs.getD i false`
  have hplay_eq_trace : ∀ (σ : G.EveStrategy) (τ : G.AdamStrategy) (bs : List Bool) (m : ℕ)
      (hm : m ≤ qs.length),
      (∀ i (hi : i < m),
        let u := choiceVert i (hi.trans_le hm)
        let h := histOf bs i
        (if G.isEve u then σ.move h u else τ.move h u) =
          branchVert i (hi.trans_le hm) (bs.getD i false)) →
      ∀ step ≤ m * (L + 1), G.play σ τ G.start step = dcTrace qs L hL D bs step := by
    intro σ τ bs m hm hchoices step
    induction step using Nat.strong_induction_on with
    | ind step ih =>
      intro hstep
      cases step with
      | zero =>
        apply Fin.ext
        change G.start.val = (dcTrace qs L hL D bs 0).val
        have h0 := dcTrace_at_choice qs L hL D bs (Nat.zero_le qs.length)
        simpa [G, diamondChainArena_start] using h0.symm
      | succ s =>
        have ihs := ih s (Nat.lt_succ_self s) (by omega)
        have hs_lt : s < qs.length * (L + 1) := by
          have : m * (L + 1) ≤ qs.length * (L + 1) := Nat.mul_le_mul_right _ hm
          omega
        set i := s / (L + 1) with hi_def
        set r := s % (L + 1) with hr_def
        have hi_m : i < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hi : i < qs.length := hi_m.trans_le hm
        have hdm : i * (L + 1) + r = s := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod s (L + 1)
        by_cases hr0 : r = 0
        · have hs_eq : s = i * (L + 1) := by omega
          have hpref_fst : (G.playPrefix σ τ G.start s).1 = histOf bs i := by
            have hlen_h : (histOf bs i).length = i * (L + 1) := by
              change ((List.range (i * (L + 1))).map (dcTrace qs L hL D bs)).length = i * (L + 1)
              rw [List.length_map, List.length_range]
            refine List.ext_getElem
              ((G.playPrefix_fst_length σ τ G.start s).trans (hs_eq.trans hlen_h.symm))
              fun j hj hj' => ?_
            rw [G.playPrefix_fst_length] at hj
            have hpg := G.playPrefix_fst_getElem σ τ G.start s j hj
            have hj_lt : j < i * (L + 1) := by omega
            have hget : (histOf bs i)[j]'hj' = dcTrace qs L hL D bs j := by
              change ((List.range (i * (L + 1))).map (dcTrace qs L hL D bs))[j]'(by
                rw [List.length_map, List.length_range]; exact hj_lt) = dcTrace qs L hL D bs j
              rw [List.getElem_map, List.getElem_range]
            exact hpg.trans ((ih j (by omega) (by omega)).trans hget.symm)
          have hcur : G.play σ τ G.start s = choiceVert i hi := by
            rw [ihs, hs_eq]
            exact Fin.ext (dcTrace_at_choice qs L hL D bs hi.le)
          have hnext : G.play σ τ G.start (s + 1) =
              if G.isEve (choiceVert i hi) then σ.move (histOf bs i) (choiceVert i hi)
              else τ.move (histOf bs i) (choiceVert i hi) := by
            rw [GenReachGame.play_succ, hpref_fst, hcur]
          rw [hnext, hchoices i hi_m]
          apply Fin.ext
          rw [hs_eq, dcTrace_at_branch qs L hL D bs hi]
        · -- Non-choice vertex: unique outgoing edge!
          have hnotChoice : ¬ ((G.play σ τ G.start s).val < qs.length * (2 * L + 1) ∧
              (G.play σ τ G.start s).val % (2 * L + 1) = 0) := by
            rw [ihs]
            rintro ⟨_, hmod⟩
            have hr_lt : r < L + 1 := Nat.mod_lt _ (by omega)
            dsimp only [dcTrace] at hmod
            simp only [hs_lt, ↓reduceDIte, ← hi_def, ← hr_def, hr0, ↓reduceIte] at hmod
            cases hb : bs.getD i false <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmod
            · have h1 : (i * (2 * L + 1) + L + r) % (2 * L + 1) = L + r := by
                rw [show i * (2 * L + 1) + L + r = (L + r) + (2 * L + 1) * i by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
            · have h1 : (i * (2 * L + 1) + r) % (2 * L + 1) = r := by
                rw [show i * (2 * L + 1) + r = r + (2 * L + 1) * i by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
          have hadj1 := G.play_adj σ τ G.start s
          have hadj2 := dcTrace_step_eq qs L hL D numTargets targets bs s
          rw [← ihs] at hadj2
          exact dc_unique_succ qs L hL D numTargets targets hnotChoice hadj1 hadj2
  -- Also after step `qs.length * (L + 1)`, every play stays at the sink `qs.length * (2 * L + 1)`
  have hplay_full : ∀ (σ : G.EveStrategy) (τ : G.AdamStrategy) (bs : List Bool),
      (∀ i (hi : i < qs.length),
        let u := choiceVert i hi
        let h := histOf bs i
        (if G.isEve u then σ.move h u else τ.move h u) = branchVert i hi (bs.getD i false)) →
      G.play σ τ G.start = dcTrace qs L hL D bs := by
    intro σ τ bs hchoices
    funext step
    by_cases hle : step ≤ qs.length * (L + 1)
    · exact hplay_eq_trace σ τ bs qs.length le_rfl hchoices step hle
    · induction step with
      | zero => omega
      | succ s ih =>
        by_cases hs : s ≤ qs.length * (L + 1)
        · have hseq : s = qs.length * (L + 1) := by omega
          have hcur := hplay_eq_trace σ τ bs qs.length le_rfl hchoices s hs
          have hnotC : ¬ ((G.play σ τ G.start s).val < qs.length * (2 * L + 1) ∧
              (G.play σ τ G.start s).val % (2 * L + 1) = 0) := by
            rw [hcur, hseq, dcTrace_at_choice qs L hL D bs le_rfl]; omega
          have h1 := G.play_adj σ τ G.start s
          have h2 := dcTrace_step_eq qs L hL D numTargets targets bs s
          rw [← hcur] at h2
          exact dc_unique_succ qs L hL D numTargets targets hnotC h1 h2
        · have ihs := ih hs
          have hnotC : ¬ ((G.play σ τ G.start s).val < qs.length * (2 * L + 1) ∧
              (G.play σ τ G.start s).val % (2 * L + 1) = 0) := by
            rw [ihs]; simp [dcTrace, show ¬ s < qs.length * (L + 1) by omega]
          have h1 := G.play_adj σ τ G.start s
          have h2 := dcTrace_step_eq qs L hL D numTargets targets bs s
          rw [← ihs] at h2
          exact dc_unique_succ qs L hL D numTargets targets hnotC h1 h2
  -- Positional Adam strategy following `bs`
  let adamOf (bs : List Bool) : G.AdamStrategy :=
    { move := fun _ u =>
        if h : u.val < qs.length * (2 * L + 1) ∧ u.val % (2 * L + 1) = 0 then
          let i := u.val / (2 * L + 1)
          have hi : i < qs.length :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h.1 (Nat.mul_comm _ _))
          branchVert i hi (bs.getD i false)
        else (G.deadlockFree u).choose
      valid := fun _ u _ => by
        dsimp only
        split_ifs with h
        · set i := u.val / (2 * L + 1)
          have hi : i < qs.length :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h.1 (Nat.mul_comm _ _))
          have hu_eq : u = choiceVert i hi := by
            apply Fin.ext
            have hdm := Nat.div_add_mod u.val (2 * L + 1)
            rw [h.2, add_zero, Nat.mul_comm] at hdm
            exact hdm.symm
          have h' := hbranch_adj i hi (bs.getD i false)
          rwa [← hu_eq] at h'
        · exact (G.deadlockFree u).choose_spec }
  constructor
  · rintro ⟨σ, hσ⟩
    have haux : ∀ (e i : ℕ) (pref : List Bool), qs.length - i = e → ∀ hi : i ≤ qs.length,
        pref.length = i →
        (∀ j (hj : j < i),
          G.isEve (choiceVert j (hj.trans_le hi)) = true →
          σ.move (histOf pref j) (choiceVert j (hj.trans_le hi)) =
            branchVert j (hj.trans_le hi) (pref.getD j false)) →
        QBFBitEval ((qs.drop i).map Prod.fst) pref (fun bs => W (dcTrace qs L hL D bs)) := by
      intro e
      induction e with
      | zero =>
        intro i pref he hi hlen hreach
        have hik : i = qs.length := by omega
        subst hik
        simp only [List.drop_length, List.map_nil, QBFBitEval]
        have hfull : G.play σ (adamOf pref) G.start = dcTrace qs L hL D pref := by
          refine hplay_full σ (adamOf pref) pref fun j hj => ?_
          by_cases hev : G.isEve (choiceVert j hj) = true
          · simp only [hev, ↓reduceIte]
            exact hreach j hj hev
          · have hevf : G.isEve (choiceVert j hj) = false := Bool.eq_false_iff.mpr hev
            simp only [hevf, Bool.false_eq_true, ↓reduceIte]
            have hlt : j * (2 * L + 1) < qs.length * (2 * L + 1) :=
              Nat.mul_lt_mul_of_pos_right hj (by omega)
            have hdiv : (j * (2 * L + 1)) / (2 * L + 1) = j := Nat.mul_div_cancel j (by omega)
            have hmod : (j * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left j (2 * L + 1)
            dsimp only [adamOf, choiceVert]
            simp only [hlt, hmod, and_self, ↓reduceDIte, hdiv]
        rw [← hfull]
        exact hσ (adamOf pref)
      | succ e ih =>
        intro i pref he hi hlen hreach
        have hi_lt : i < qs.length := by omega
        rw [List.drop_eq_getElem_cons hi_lt, List.map_cons]
        have hhist_ext : ∀ (b : Bool) (j : ℕ), j ≤ i →
            histOf (pref ++ [b]) j = histOf pref j := fun b j hj => by
          apply List.map_congr_left
          intro s hs
          rw [List.mem_range] at hs
          refine dcTrace_eq_of_take_eq qs L hL D (i := j) (by omega) fun t ht => ?_
          rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getD_eq_getElem _ _ (by omega),
            List.getElem_append_left (by omega)]
        cases hq : (qs[i]'hi_lt).1
        · simp only [QBFBitEval]
          intro b
          refine ih (i + 1) (pref ++ [b]) (by omega) (by omega) (by simp [hlen]) ?_
          intro j hj hev
          have hj_lt : j < i := by
            by_contra hge
            have hjeq : j = i := by omega
            subst hjeq
            have h1 := (hisEve_choice j hi_lt).symm.trans hev
            rw [hq] at h1
            exact Bool.noConfusion h1
          rw [hhist_ext b j hj_lt.le,
            List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left (by omega),
            ← List.getD_eq_getElem _ _ (by omega)]
          exact hreach j hj_lt hev
        · simp only [QBFBitEval]
          have hev_i : G.isEve (choiceVert i hi_lt) = true := by
            rw [hisEve_choice i hi_lt, hq]
          have hvalid := (dc_choice_succ_iff qs L hL D numTargets targets hi_lt
            (u := choiceVert i hi_lt) (v := σ.move (histOf pref i) (choiceVert i hi_lt)) rfl).mp
            (σ.valid (histOf pref i) (choiceVert i hi_lt) hev_i)
          let b := decide ((σ.move (histOf pref i) (choiceVert i hi_lt)).val = i * (2 * L + 1) + 1)
          refine ⟨b, ih (i + 1) (pref ++ [b]) (by omega) (by omega) (by simp [hlen]) ?_⟩
          intro j hj hev
          by_cases hji : j < i
          · rw [hhist_ext b j hji.le,
              List.getD_eq_getElem _ _ (by simp; omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)]
            exact hreach j hji hev
          · have hjeq : j = i := by omega
            subst hjeq
            have hget_b : (pref ++ [b]).getD j false = b := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
              simp [hlen]
            rw [hhist_ext b j le_rfl, hget_b]
            apply Fin.ext
            dsimp only [b, branchVert]
            rcases hvalid with h1 | h2
            · simp [h1]
            · simp [h2]
    simpa using haux qs.length 0 [] (by omega) (Nat.zero_le _) rfl
      (fun j hj => absurd hj (Nat.not_lt_zero _))
  · intro hWin
    -- Extract prior choices `pref` from history `hist` of length `i * (L + 1)`
    let extractBits (hist : List (Fin G.numVerts)) (i : ℕ) : List Bool :=
      (List.range i).map fun j =>
        decide ((hist.getD (j * (L + 1) + 1) G.start).val = j * (2 * L + 1) + 1)
    have hextract_histOf : ∀ (bs : List Bool) (i : ℕ), i ≤ bs.length → i ≤ qs.length →
        extractBits (histOf bs i) i = bs.take i := by
      intro bs i hib hiq
      apply List.ext_getElem (by simp [extractBits, hib])
      intro j hj _
      simp only [extractBits, List.length_map, List.length_range] at hj
      simp only [extractBits, List.getElem_map, List.getElem_range, List.getElem_take]
      have hidx : j * (L + 1) + 1 < i * (L + 1) := by
        have : (j + 1) * (L + 1) ≤ i * (L + 1) := Nat.mul_le_mul_right _ hj
        nlinarith
      have hget : (histOf bs i).getD (j * (L + 1) + 1) G.start =
          tr bs (j * (L + 1) + 1) := by
        have hlen_h : j * (L + 1) + 1 < (histOf bs i).length := by
          dsimp only [histOf]
          rw [List.length_map, List.length_range]
          exact hidx
        rw [List.getD_eq_getElem (histOf bs i) G.start hlen_h]
        dsimp only [histOf]
        rw [List.getElem_map, List.getElem_range]
      rw [hget]
      change decide ((dcTrace qs L hL D bs (j * (L + 1) + 1)).val = j * (2 * L + 1) + 1) =
        bs[j]'(by omega)
      rw [dcTrace_at_branch qs L hL D bs (lt_of_lt_of_le hj hiq),
        List.getD_eq_getElem _ _ (by omega)]
      cases bs[j]'(by omega) <;> simp; omega
    -- Build winning Eve strategy choosing `Classical.choose` at each Eve choice vertex
    let σ : G.EveStrategy :=
      { move := fun hist u =>
          if h : u.val < qs.length * (2 * L + 1) ∧ u.val % (2 * L + 1) = 0 then
            let i := u.val / (2 * L + 1)
            have hi : i < qs.length :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h.1 (Nat.mul_comm _ _))
            if hq : (qs[i]'hi).1 = true then
              let pref := extractBits hist i
              if hsat : QBFBitEval ((qs.drop i).map Prod.fst) pref
                  (fun bs => W (dcTrace qs L hL D bs)) then
                have hex : ∃ b : Bool, QBFBitEval ((qs.drop (i + 1)).map Prod.fst) (pref ++ [b])
                    (fun bs => W (dcTrace qs L hL D bs)) := by
                  rw [List.drop_eq_getElem_cons hi, List.map_cons, hq] at hsat
                  exact hsat
                branchVert i hi hex.choose
              else branchVert i hi false
            else (G.deadlockFree u).choose
          else (G.deadlockFree u).choose
        valid := fun hist u _ => by
          dsimp only
          split_ifs with h hq hsat
          · set i := u.val / (2 * L + 1)
            have hi : i < qs.length :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h.1 (Nat.mul_comm _ _))
            have hu_eq : u = choiceVert i hi := by
              apply Fin.ext
              have hdm := Nat.div_add_mod u.val (2 * L + 1)
              rw [h.2, add_zero, Nat.mul_comm] at hdm
              exact hdm.symm
            exact (congrArg (fun x => G.adj x _) hu_eq).trans (hbranch_adj i hi _)
          · set i := u.val / (2 * L + 1)
            have hi : i < qs.length :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h.1 (Nat.mul_comm _ _))
            have hu_eq : u = choiceVert i hi := by
              apply Fin.ext
              have hdm := Nat.div_add_mod u.val (2 * L + 1)
              rw [h.2, add_zero, Nat.mul_comm] at hdm
              exact hdm.symm
            exact (congrArg (fun x => G.adj x _) hu_eq).trans (hbranch_adj i hi false)
          · exact (G.deadlockFree u).choose_spec
          · exact (G.deadlockFree u).choose_spec
      }
    refine ⟨σ, fun τ => ?_⟩
    -- Inductively build the realized bitstring `bs` of length `i` keeping `QBFBitEval` true
    have hstep : ∀ i (hiq : i ≤ qs.length),
        ∃ pref : List Bool, pref.length = i ∧
          QBFBitEval ((qs.drop i).map Prod.fst) pref (fun bs => W (dcTrace qs L hL D bs)) ∧
          (∀ j (hj : j < i),
            (if G.isEve (choiceVert j (hj.trans_le hiq)) then
               σ.move (histOf pref j) (choiceVert j (hj.trans_le hiq))
             else τ.move (histOf pref j) (choiceVert j (hj.trans_le hiq))) =
              branchVert j (hj.trans_le hiq) (pref.getD j false)) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨[], rfl, by simpa using hWin, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ i ih =>
        intro hi1
        have hi : i < qs.length := by omega
        obtain ⟨pref, hlen, hsat, hch⟩ := ih (by omega)
        have hhist_ext : ∀ (b : Bool) (j : ℕ), j ≤ i →
            histOf (pref ++ [b]) j = histOf pref j := fun b j hj => by
          apply List.map_congr_left
          intro s hs
          rw [List.mem_range] at hs
          refine dcTrace_eq_of_take_eq qs L hL D (i := j) (by omega) fun t ht => ?_
          rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getD_eq_getElem _ _ (by omega),
            List.getElem_append_left (by omega)]
        have hlt_i : i * (2 * L + 1) < qs.length * (2 * L + 1) :=
          Nat.mul_lt_mul_of_pos_right hi (by omega)
        have hdiv_i : (i * (2 * L + 1)) / (2 * L + 1) = i := Nat.mul_div_cancel i (by omega)
        have hmod_i : (i * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left i (2 * L + 1)
        cases hq : (qs[i]'hi).1
        · -- Adam's choice vertex
          have hev_i : G.isEve (choiceVert i hi) = false := by rw [hisEve_choice i hi, hq]
          have hval := (dc_choice_succ_iff qs L hL D numTargets targets hi
            (u := choiceVert i hi) (v := τ.move (histOf pref i) (choiceVert i hi)) rfl).mp
            (τ.valid (histOf pref i) (choiceVert i hi) hev_i)
          let b := decide ((τ.move (histOf pref i) (choiceVert i hi)).val = i * (2 * L + 1) + 1)
          have hsat' : QBFBitEval ((qs.drop (i + 1)).map Prod.fst) (pref ++ [b])
              (fun bs => W (dcTrace qs L hL D bs)) := by
            rw [List.drop_eq_getElem_cons hi, List.map_cons, hq] at hsat
            exact hsat b
          refine ⟨pref ++ [b], by simp [hlen], hsat', fun j hj => ?_⟩
          by_cases hji : j < i
          · rw [hhist_ext b j hji.le,
              List.getD_eq_getElem _ _ (by simp; omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)]
            exact hch j hji
          · have hjeq : j = i := by omega
            subst hjeq
            have hget_b : (pref ++ [b]).getD j false = b := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
              simp [hlen]
            rw [hhist_ext b j le_rfl, hget_b]
            simp only [hev_i, Bool.false_eq_true, ↓reduceIte]
            apply Fin.ext
            dsimp only [b, branchVert]
            rcases hval with h1 | h2
            · simp [h1]
            · simp [h2]
        · -- Eve's choice vertex
          have hev_i : G.isEve (choiceVert i hi) = true := by rw [hisEve_choice i hi, hq]
          have hextract : extractBits (histOf pref i) i = pref := by
            rw [hextract_histOf pref i hlen.ge hi.le, List.take_of_length_le hlen.le]
          have hex : ∃ b : Bool, QBFBitEval ((qs.drop (i + 1)).map Prod.fst) (pref ++ [b])
              (fun bs => W (dcTrace qs L hL D bs)) := by
            rw [List.drop_eq_getElem_cons hi, List.map_cons, hq] at hsat
            exact hsat
          let b := hex.choose
          have hb_spec : QBFBitEval ((qs.drop (i + 1)).map Prod.fst) (pref ++ [b])
              (fun bs => W (dcTrace qs L hL D bs)) := hex.choose_spec
          have hmove_eq : σ.move (histOf pref i) (choiceVert i hi) = branchVert i hi b := by
            dsimp only [σ, choiceVert]
            simp only [hlt_i, hmod_i, and_self, ↓reduceDIte, hdiv_i, hq, hextract, hsat]
            rfl
          refine ⟨pref ++ [b], by simp [hlen], hb_spec, fun j hj => ?_⟩
          by_cases hji : j < i
          · rw [hhist_ext b j hji.le,
              List.getD_eq_getElem _ _ (by simp; omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)]
            exact hch j hji
          · have hjeq : j = i := by omega
            subst hjeq
            have hget_b : (pref ++ [b]).getD j false = b := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
              simp [hlen]
            rw [hhist_ext b j le_rfl, hget_b]
            simp only [hev_i, ↓reduceIte, hmove_eq]
    obtain ⟨bs, -, hsat, hch⟩ := hstep qs.length le_rfl
    simp only [List.drop_length, List.map_nil, QBFBitEval] at hsat
    rw [hplay_full σ τ bs hch]
    exact hsat

/-! ### Direct QBF Game (Theorem 2 & Example 1, `main.tex:271–351`) -/

/-- Direct Fijalkow–Horn QBF-to-`GenReach` game `G_φ` (`main.tex:273–281`).
Vertices are `{3*i, 3*i+1 (x_i), 3*i+2 (¬x_i) | i < k} ∪ {3*k (⊥)}` (`L = 1, D = 0`).
Each clause `c = ψ[j]` induces the target set `F_j` of its literals bound by `lastVarIdx`. -/
@[expose]
def qbfGame (qs : List (Bool × ℕ)) (ψ : CNF ℕ) : GenReachGame :=
  diamondChainArena qs 1 (by omega) 0 ψ.length fun j v =>
    if hv : v.val < qs.length * 3 then
      let i := v.val / 3
      let r := v.val % 3
      if r = 1 then
        (ψ[j.val]'j.isLt).any fun l => decide (lastVarIdx qs l.1 = i && l.2 = true)
      else if r = 2 then
        (ψ[j.val]'j.isLt).any fun l => decide (lastVarIdx qs l.1 = i && l.2 = false)
      else false
    else false

/-- `qbfGame qs ψ` is a DAG with sink self-loops (`main.tex:267`). -/
theorem qbfGame_isDAGWithSinkLoops (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfGame qs ψ).IsDAGWithSinkLoops :=
  diamondChainArena_isDAGWithSinkLoops qs 1 (by omega) 0 ψ.length _

/-- `qbfGame qs ψ` has pathwidth at most `2` (`main.tex:267`). -/
theorem qbfGame_pathwidth_le_two (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfGame qs ψ).simpleGraph.pathwidth ≤ 2 :=
  diamondChainArena_pathwidth_le_two qs 1 (by omega) 0 ψ.length _

/-- **Theorem 2 (`main.tex:283–285`, Fijalkow–Horn)**: for any closed prenex CNF formula `(qs, ψ)`,
Eve wins `qbfGame qs ψ` iff the QBF evaluates to `true`. -/
theorem evWinsGenReach_qbfGame_iff (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ qs.map Prod.snd) :
    (qbfGame qs ψ).EvWinsGenReach ↔
      QBFGameEval qs (fun _ => false) (fun σ => CNF.eval σ ψ = true) := by
  refine (diamondChainArena_win_iff qs 1 (by omega) 0 ψ.length _
    (fun π => ∀ F ∈ (qbfGame qs ψ).targetFamily, (qbfGame qs ψ).Visits π F)).trans ?_
  rw [← qbfBitEval_iff_qbfGameEval]
  -- Prove the two `QBFBitEval` predicates agree on every `bs` of length `qs.length`
  have hcongr : ∀ (l : List Bool) (acc : List Bool) (P Q : List Bool → Prop),
      (∀ bs, bs.length = acc.length + l.length → (P bs ↔ Q bs)) →
      (QBFBitEval l acc P ↔ QBFBitEval l acc Q) := by
    intro l
    induction l with
    | nil => intro acc P Q h; exact h acc (by simp)
    | cons a l ih =>
      intro acc P Q h
      cases a
      · exact forall_congr' fun b => ih (acc ++ [b]) P Q fun bs hbs =>
          h bs (by simp at hbs ⊢; omega)
      · exact exists_congr fun b => ih (acc ++ [b]) P Q fun bs hbs =>
          h bs (by simp at hbs ⊢; omega)
  refine hcongr _ [] _ _ fun bs hbs => ?_
  simp only [List.length_nil, zero_add, List.length_map] at hbs
  let G := qbfGame qs ψ
  -- Show `∀ F ∈ G.targetFamily, G.Visits (dcTrace ...) F ↔ CNF.eval σ ψ = true`
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hvis c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨step, hstep⟩ := hvis (G.targetSet ⟨j, hj⟩) (G.mem_targetFamily.mpr ⟨⟨j, hj⟩, rfl⟩)
    replace hstep := (G.mem_targetSet).mp hstep
    change (if hv : (dcTrace qs 1 (by omega) 0 bs step).val < qs.length * 3 then
      if (dcTrace qs 1 (by omega) 0 bs step).val % 3 = 1 then
        (ψ[j]'hj).any fun l =>
          decide (lastVarIdx qs l.1 = (dcTrace qs 1 (by omega) 0 bs step).val / 3 && l.2 = true)
      else if (dcTrace qs 1 (by omega) 0 bs step).val % 3 = 2 then
        (ψ[j]'hj).any fun l =>
          decide (lastVarIdx qs l.1 = (dcTrace qs 1 (by omega) 0 bs step).val / 3 && l.2 = false)
      else false else false) = true at hstep
    split_ifs at hstep with hv hr1 hr2
    · -- `dcTrace step` is `i * 3 + 1` (`r = 1`)
      simp only [List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hstep
      obtain ⟨l, hl, hli, hl2⟩ := hstep
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hl, ?_⟩
      have hmem_v := hclosed _ (List.getElem_mem hj) l hl
      rw [updates_eq_getElem_lastVarIdx qs _ bs hbs hmem_v, hl2]
      have hst_lt : step < qs.length * 2 := by
        by_contra hge
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = qs.length * 3 := by
          simp [dcTrace, hge]
        omega
      have hstep_mod : step % 2 = 1 := by
        by_contra h0
        have hm0 : step % 2 = 0 := by omega
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = (step / 2) * 3 := by
          simp [dcTrace, hst_lt, hm0]
        rw [hval, Nat.mul_mod_left] at hr1
        omega
      have hbit : bs.getD (step / 2) false = true := by
        by_contra hfalse
        have hf : bs.getD (step / 2) false = false := Bool.eq_false_iff.mpr hfalse
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = (step / 2) * 3 + 2 := by
          dsimp only [dcTrace]
          simp only [hst_lt, ↓reduceDIte, hstep_mod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
            hf, Bool.false_eq_true]
        have : ((step / 2) * 3 + 2) % 3 = 2 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
        omega
      have hi_eq : (dcTrace qs 1 (by omega) 0 bs step).val / 3 = step / 2 := by
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = (step / 2) * 3 + 1 := by
          dsimp only [dcTrace]
          simp only [hst_lt, ↓reduceDIte, hstep_mod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hbit]
        rw [hval, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega)]
        simp
      have hi_lt : step / 2 < qs.length := Nat.div_lt_of_lt_mul (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at hbit
      have hidx : lastVarIdx qs l.1 = step / 2 := hli.trans hi_eq
      have hget : bs[lastVarIdx qs l.1]'(by omega) = bs[step / 2]'(by omega) := by
        congr 1
      exact hget.trans hbit
    · -- `dcTrace step` is `i * 3 + 2` (`r = 2`)
      simp only [List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hstep
      obtain ⟨l, hl, hli, hl2⟩ := hstep
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hl, ?_⟩
      have hmem_v := hclosed _ (List.getElem_mem hj) l hl
      rw [updates_eq_getElem_lastVarIdx qs _ bs hbs hmem_v, hl2]
      have hst_lt : step < qs.length * 2 := by
        by_contra hge
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = qs.length * 3 := by
          simp [dcTrace, hge]
        omega
      have hstep_mod : step % 2 = 1 := by
        by_contra h0
        have hm0 : step % 2 = 0 := by omega
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = (step / 2) * 3 := by
          simp [dcTrace, hst_lt, hm0]
        rw [hval, Nat.mul_mod_left] at hr2
        omega
      have hbit : bs.getD (step / 2) false = false := by
        by_contra htrue
        have ht : bs.getD (step / 2) false = true := Bool.eq_true_of_not_eq_false htrue
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = (step / 2) * 3 + 1 := by
          dsimp only [dcTrace]
          simp only [hst_lt, ↓reduceDIte, hstep_mod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ht]
        have : ((step / 2) * 3 + 1) % 3 = 1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
        omega
      have hi_eq : (dcTrace qs 1 (by omega) 0 bs step).val / 3 = step / 2 := by
        have hval : (dcTrace qs 1 (by omega) 0 bs step).val = (step / 2) * 3 + 2 := by
          dsimp only [dcTrace]
          simp only [hst_lt, ↓reduceDIte, hstep_mod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
            hbit, Bool.false_eq_true]
        rw [hval, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega)]
        simp
      have hi_lt : step / 2 < qs.length := Nat.div_lt_of_lt_mul (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at hbit
      have hidx : lastVarIdx qs l.1 = step / 2 := hli.trans hi_eq
      have hget : bs[lastVarIdx qs l.1]'(by omega) = bs[step / 2]'(by omega) := by
        congr 1
      exact hget.trans hbit
  · intro hsat F hF
    obtain ⟨j, rfl⟩ := G.mem_targetFamily.mp hF
    obtain ⟨l, hl, hleval⟩ := (Clause.eval_eq_true_iff _ _).mp (hsat _ (List.getElem_mem j.isLt))
    have hmem_v := hclosed _ (List.getElem_mem j.isLt) l hl
    obtain ⟨hi_lt, -, -⟩ := lastVarIdx_lt_of_mem hmem_v
    set i := lastVarIdx qs l.1
    rw [updates_eq_getElem_lastVarIdx qs _ bs hbs hmem_v] at hleval
    refine ⟨i * 2 + 1, (G.mem_targetSet).mpr ?_⟩
    have hval := dcTrace_at_branch qs 1 (by omega) 0 bs hi_lt
    rw [List.getD_eq_getElem _ _ (by omega), hleval] at hval
    have hlt3 : i * 3 + 1 < qs.length * 3 ∧ i * 3 + 2 < qs.length * 3 := by omega
    change (if hv : (dcTrace qs 1 (by omega) 0 bs (i * 2 + 1)).val < qs.length * 3 then
      if (dcTrace qs 1 (by omega) 0 bs (i * 2 + 1)).val % 3 = 1 then
        (ψ[j.val]'j.isLt).any fun l =>
          decide (lastVarIdx qs l.1 = (dcTrace qs 1 (by omega) 0 bs (i * 2 + 1)).val / 3 &&
            l.2 = true)
      else if (dcTrace qs 1 (by omega) 0 bs (i * 2 + 1)).val % 3 = 2 then
        (ψ[j.val]'j.isLt).any fun l =>
          decide (lastVarIdx qs l.1 = (dcTrace qs 1 (by omega) 0 bs (i * 2 + 1)).val / 3 &&
            l.2 = false)
      else false else false) = true
    cases hl2 : l.2
    · simp only [hl2, Bool.false_eq_true, ↓reduceIte] at hval
      have hdiv : (i * 3 + 2) / 3 = i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega)]; simp
      have hmod : (i * 3 + 2) % 3 = 2 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      simp only [hval, hlt3.2, ↓reduceDIte, hdiv, hmod, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
        List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨l, hl, rfl, hl2⟩
    · simp only [hl2, ↓reduceIte] at hval
      have hdiv : (i * 3 + 1) / 3 = i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega)]; simp
      have hmod : (i * 3 + 1) % 3 = 1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      simp only [hval, hlt3.1, ↓reduceDIte, hdiv, hmod, ↓reduceIte,
        List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨l, hl, rfl, hl2⟩

/-! ### Example 1 (`main.tex:287–351`) -/

/-- Quantifier prefix `∀ x. ∃ y. ∀ z. ∃ u` of Example 1 (`main.tex:290`). -/
@[expose]
def example1Quantifiers : List (Bool × ℕ) :=
  [(false, 0), (true, 1), (false, 2), (true, 3)]

/-- Clauses `(¬x ∨ ¬y ∨ u) ∧ (x ∨ ¬z) ∧ (¬z ∨ y)` of Example 1 (`main.tex:290`). -/
@[expose]
def example1Matrix : CNF ℕ :=
  [[(0, false), (1, false), (3, true)], [(0, true), (2, false)], [(2, false), (1, true)]]

/-- The reduced game `G_{φ₁}` of Example 1 (`main.tex:292–349`). -/
@[expose]
def example1Game : GenReachGame :=
  qbfGame example1Quantifiers example1Matrix

/-- Example 1 (`main.tex:287–351`): `φ₁` is false (`x = false, z = true` falsifies `x ∨ ¬z`), so
Adam wins `G_{φ₁}` (`¬ example1Game.EvWinsGenReach`). -/
theorem example1Game_not_evWins : ¬ example1Game.EvWinsGenReach := by
  rw [example1Game, evWinsGenReach_qbfGame_iff]
  · simp only [example1Quantifiers, example1Matrix, qbfGameEval_cons_false, qbfGameEval_cons_true,
      qbfGameEval_nil]
    intro h
    obtain ⟨y, hy⟩ := h false
    obtain ⟨u, hu⟩ := hy true
    simp [CNF.eval, Clause.eval, Literal.eval, Function.update] at hu
  · intro c hc l hl
    simp only [example1Matrix, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;>
      simp [example1Quantifiers]

/-! ### Exact-Width Pairwise-Disjoint Expanded QBF Game -/

/-- Target vertex assigned to slot `(j, pos)` (`j < ψ.length`, `pos < w`) of `qbfExpandedGame`.
If `pos < (ψ[j]).length` and literal `l = (ψ[j])[pos]` is bound at `i = lastVarIdx qs l.1 < k`,
it selects the unique slot `j * w + pos` along branch `(i, l.2)`. Otherwise it selects the
isolated unreachable dummy sink `k * (2 * L + 1) + 1 + (j * w + pos)`. -/
@[expose]
def qbfSlotVert (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ) (j pos : ℕ) : ℕ :=
  let L := max 1 (ψ.length * w)
  let stride := 2 * L + 1
  let slot := j * w + pos
  let c := ψ.getD j []
  if hpos : pos < c.length then
    let l := c[pos]'hpos
    let i := lastVarIdx qs l.1
    if i < qs.length then
      if l.2 then i * stride + 1 + slot else i * stride + 1 + L + slot
    else qs.length * stride + 1 + slot
  else qs.length * stride + 1 + slot

theorem qbfSlotVert_of_lt_of_bound {w : ℕ} {qs : List (Bool × ℕ)} {ψ : CNF ℕ} {j pos : ℕ}
    (hp : pos < (ψ.getD j []).length)
    (hi : lastVarIdx qs ((ψ.getD j [])[pos]'hp).1 < qs.length) :
    qbfSlotVert w qs ψ j pos =
      let L := max 1 (ψ.length * w)
      let i := lastVarIdx qs ((ψ.getD j [])[pos]'hp).1
      if ((ψ.getD j [])[pos]'hp).2 then i * (2 * L + 1) + 1 + (j * w + pos)
      else i * (2 * L + 1) + 1 + L + (j * w + pos) := by
  simp only [qbfSlotVert, hp, ↓reduceDIte, hi, ↓reduceIte]

theorem qbfSlotVert_of_lt_of_unbound {w : ℕ} {qs : List (Bool × ℕ)} {ψ : CNF ℕ} {j pos : ℕ}
    (hp : pos < (ψ.getD j []).length)
    (hi : ¬ lastVarIdx qs ((ψ.getD j [])[pos]'hp).1 < qs.length) :
    qbfSlotVert w qs ψ j pos =
      qs.length * (2 * max 1 (ψ.length * w) + 1) + 1 + (j * w + pos) := by
  simp only [qbfSlotVert, hp, ↓reduceDIte, hi, ↓reduceIte]

theorem qbfSlotVert_of_ge {w : ℕ} {qs : List (Bool × ℕ)} {ψ : CNF ℕ} {j pos : ℕ}
    (hp : ¬ pos < (ψ.getD j []).length) :
    qbfSlotVert w qs ψ j pos =
      qs.length * (2 * max 1 (ψ.length * w) + 1) + 1 + (j * w + pos) := by
  simp only [qbfSlotVert, hp, ↓reduceDIte]

/-- Exact-width `w`, pairwise-disjoint QBF game on a pathwidth-`≤ 2` DAG.
For any `w ≥ 1`, every target set `F_j` (`j < ψ.length`) has exact cardinality `w` and is
disjoint from every other `F_{j'}`. -/
@[expose]
def qbfExpandedGame (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ) : GenReachGame :=
  diamondChainArena qs (max 1 (ψ.length * w)) (by omega) (ψ.length * w) ψ.length fun j v =>
    (List.range w).any fun pos => decide (v.val = qbfSlotVert w qs ψ j.val pos)

theorem qbfExpandedGame_numVerts (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfExpandedGame w qs ψ).numVerts =
      qs.length * (2 * max 1 (ψ.length * w) + 1) + 1 + ψ.length * w := rfl

theorem qbfExpandedGame_isEve (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (u : Fin (qbfExpandedGame w qs ψ).numVerts) :
    (qbfExpandedGame w qs ψ).isEve u =
      let s := 2 * max 1 (ψ.length * w) + 1
      if u.val < qs.length * s ∧ u.val % s = 0 then (qs.getD (u.val / s) (true, 0)).1
      else true := rfl

theorem qbfExpandedGame_targets (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (j : Fin (qbfExpandedGame w qs ψ).numTargets) (v : Fin (qbfExpandedGame w qs ψ).numVerts) :
    (qbfExpandedGame w qs ψ).targets j v =
      (List.range w).any fun pos => decide (v.val = qbfSlotVert w qs ψ j.val pos) := rfl

/-- `qbfExpandedGame w qs ψ` is a DAG with sink self-loops. -/
theorem qbfExpandedGame_isDAGWithSinkLoops (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfExpandedGame w qs ψ).IsDAGWithSinkLoops :=
  diamondChainArena_isDAGWithSinkLoops qs (max 1 (ψ.length * w)) (by omega) (ψ.length * w)
    ψ.length _

/-- `qbfExpandedGame w qs ψ` has pathwidth at most `2`. -/
theorem qbfExpandedGame_pathwidth_le_two (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfExpandedGame w qs ψ).simpleGraph.pathwidth ≤ 2 :=
  diamondChainArena_pathwidth_le_two qs (max 1 (ψ.length * w)) (by omega) (ψ.length * w)
    ψ.length _

private theorem qbfSlotVert_lt (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    {j pos : ℕ} (hj : j < ψ.length) (hpos : pos < w) :
    qbfSlotVert w qs ψ j pos < (qbfExpandedGame w qs ψ).numVerts := by
  have hslot : j * w + pos < ψ.length * w := by
    calc j * w + pos < j * w + w := Nat.add_lt_add_left hpos _
      _ = (j + 1) * w := by ring
      _ ≤ ψ.length * w := Nat.mul_le_mul_right _ hj
  have hslotL : j * w + pos < max 1 (ψ.length * w) := lt_of_lt_of_le hslot (le_max_right _ _)
  change qbfSlotVert w qs ψ j pos <
    qs.length * (2 * max 1 (ψ.length * w) + 1) + 1 + ψ.length * w
  unfold qbfSlotVert
  dsimp only
  split_ifs with h1 h2 h3
  · have : (lastVarIdx qs ((ψ.getD j [])[pos]'h1).1 + 1) * (2 * max 1 (ψ.length * w) + 1) ≤
        qs.length * (2 * max 1 (ψ.length * w) + 1) :=
      Nat.mul_le_mul_right _ h2
    have : (lastVarIdx qs ((ψ.getD j [])[pos]'h1).1 + 1) * (2 * max 1 (ψ.length * w) + 1) =
        lastVarIdx qs ((ψ.getD j [])[pos]'h1).1 * (2 * max 1 (ψ.length * w) + 1) +
          (2 * max 1 (ψ.length * w) + 1) := by ring
    omega
  · have : (lastVarIdx qs ((ψ.getD j [])[pos]'h1).1 + 1) * (2 * max 1 (ψ.length * w) + 1) ≤
        qs.length * (2 * max 1 (ψ.length * w) + 1) :=
      Nat.mul_le_mul_right _ h2
    have : (lastVarIdx qs ((ψ.getD j [])[pos]'h1).1 + 1) * (2 * max 1 (ψ.length * w) + 1) =
        lastVarIdx qs ((ψ.getD j [])[pos]'h1).1 * (2 * max 1 (ψ.length * w) + 1) +
          (2 * max 1 (ψ.length * w) + 1) := by ring
    omega
  · omega
  · omega

/-- Slot vertices are injective across all `(j, pos)` with `j < ψ.length` and `pos < w`. -/
private theorem qbfSlotVert_inj (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    {j₁ pos₁ j₂ pos₂ : ℕ} (hj₁ : j₁ < ψ.length) (hp₁ : pos₁ < w)
    (hj₂ : j₂ < ψ.length) (hp₂ : pos₂ < w)
    (heq : qbfSlotVert w qs ψ j₁ pos₁ = qbfSlotVert w qs ψ j₂ pos₂) :
    j₁ = j₂ ∧ pos₁ = pos₂ := by
  set L := max 1 (ψ.length * w)
  have hL : 0 < L := by omega
  have hslot1 : j₁ * w + pos₁ < L := by
    have : j₁ * w + pos₁ < ψ.length * w := by
      calc j₁ * w + pos₁ < j₁ * w + w := Nat.add_lt_add_left hp₁ _
        _ = (j₁ + 1) * w := by ring
        _ ≤ ψ.length * w := Nat.mul_le_mul_right _ hj₁
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hslot2 : j₂ * w + pos₂ < L := by
    have : j₂ * w + pos₂ < ψ.length * w := by
      calc j₂ * w + pos₂ < j₂ * w + w := Nat.add_lt_add_left hp₂ _
        _ = (j₂ + 1) * w := by ring
        _ ≤ ψ.length * w := Nat.mul_le_mul_right _ hj₂
    exact lt_of_lt_of_le this (le_max_right _ _)
  -- In every case, `(qbfSlotVert w qs ψ j pos) % (2 * L + 1)` determines `j * w + pos` uniquely!
  have hmod_slot : ∀ j pos, j < ψ.length → pos < w →
      let x := qbfSlotVert w qs ψ j pos
      let s := j * w + pos
      (x < qs.length * (2 * L + 1) ∧
        (x % (2 * L + 1) = 1 + s ∨ x % (2 * L + 1) = 1 + L + s)) ∨
      (qs.length * (2 * L + 1) < x ∧ x - (qs.length * (2 * L + 1) + 1) = s) := by
    intro j pos hj hp
    have hs : j * w + pos < L := by
      have : j * w + pos < ψ.length * w := by
        calc j * w + pos < j * w + w := Nat.add_lt_add_left hp _
          _ = (j + 1) * w := by ring
          _ ≤ ψ.length * w := Nat.mul_le_mul_right _ hj
      exact lt_of_lt_of_le this (le_max_right _ _)
    unfold qbfSlotVert
    dsimp only
    change (let c := ψ.getD j [];
      let x := if hpos : pos < c.length then
          if lastVarIdx qs (c[pos]'hpos).1 < qs.length then
            if (c[pos]'hpos).2 then lastVarIdx qs (c[pos]'hpos).1 * (2 * L + 1) + 1 + (j * w + pos)
            else lastVarIdx qs (c[pos]'hpos).1 * (2 * L + 1) + 1 + L + (j * w + pos)
          else qs.length * (2 * L + 1) + 1 + (j * w + pos)
        else qs.length * (2 * L + 1) + 1 + (j * w + pos);
      (x < qs.length * (2 * L + 1) ∧
        (x % (2 * L + 1) = 1 + (j * w + pos) ∨ x % (2 * L + 1) = 1 + L + (j * w + pos))) ∨
      (qs.length * (2 * L + 1) < x ∧ x - (qs.length * (2 * L + 1) + 1) = j * w + pos))
    dsimp only
    split_ifs with h1 h2 h3
    · left
      set i := lastVarIdx qs ((ψ.getD j [])[pos]'h1).1
      have hmul : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ h2
      have hmul' : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
      refine ⟨by omega, Or.inl ?_⟩
      rw [show i * (2 * L + 1) + 1 + (j * w + pos) =
          (1 + (j * w + pos)) + (2 * L + 1) * i by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · left
      set i := lastVarIdx qs ((ψ.getD j [])[pos]'h1).1
      have hmul : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ h2
      have hmul' : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
      refine ⟨by omega, Or.inr ?_⟩
      rw [show i * (2 * L + 1) + 1 + L + (j * w + pos) =
          (1 + L + (j * w + pos)) + (2 * L + 1) * i by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · right; exact ⟨by omega, by omega⟩
    · right; exact ⟨by omega, by omega⟩
  have h1 := hmod_slot j₁ pos₁ hj₁ hp₁
  have h2 := hmod_slot j₂ pos₂ hj₂ hp₂
  have hslot_eq : j₁ * w + pos₁ = j₂ * w + pos₂ := by
    rw [heq] at h1
    rcases h1 with ⟨hlt1, hm1⟩ | ⟨hgt1, hs1⟩ <;> rcases h2 with ⟨hlt2, hm2⟩ | ⟨hgt2, hs2⟩
    · rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2 <;> omega
    · omega
    · omega
    · omega
  have hw : 0 < w := by omega
  have hj_eq : j₁ = j₂ := by
    have d1 : (j₁ * w + pos₁) / w = j₁ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hp₁,
        Nat.zero_add]
    have d2 : (j₂ * w + pos₂) / w = j₂ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hp₂,
        Nat.zero_add]
    rw [← d1, ← d2, hslot_eq]
  exact ⟨hj_eq, by subst hj_eq; omega⟩

/-- Every target set of `qbfExpandedGame w qs ψ` has exact cardinality `w`. -/
theorem qbfExpandedGame_allTargetsCard (w : ℕ) (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfExpandedGame w qs ψ).AllTargetsCard w := by
  intro F hF
  obtain ⟨j, rfl⟩ := (qbfExpandedGame w qs ψ).mem_targetFamily.mp hF
  let f : Fin w → Fin (qbfExpandedGame w qs ψ).numVerts :=
    fun pos => ⟨qbfSlotVert w qs ψ j.val pos.val, qbfSlotVert_lt w qs ψ j.isLt pos.isLt⟩
  have hfinj : Function.Injective f := fun p₁ p₂ h => by
    have := congrArg Fin.val h
    exact Fin.ext (qbfSlotVert_inj w qs ψ j.isLt p₁.isLt j.isLt p₂.isLt this).2
  have heq : (qbfExpandedGame w qs ψ).targetSet j = Finset.univ.image f := by
    ext v
    rw [GenReachGame.mem_targetSet, Finset.mem_image]
    change ((List.range w).any fun pos => decide (v.val = qbfSlotVert w qs ψ j.val pos)) = true ↔
      ∃ pos ∈ Finset.univ, f pos = v
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Finset.mem_univ, true_and,
      Fin.ext_iff]
    constructor
    · rintro ⟨pos, hpos, hv⟩; exact ⟨⟨pos, hpos⟩, hv.symm⟩
    · rintro ⟨pos, hv⟩; exact ⟨pos.val, pos.isLt, hv.symm⟩
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

/-- For `w ≥ 1`, distinct clause indices yield distinct target sets in `qbfExpandedGame w qs ψ`,
so `targetFamily.card = ψ.length`. -/
theorem qbfExpandedGame_targetSet_injective {w : ℕ} (hw : 0 < w)
    (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    Function.Injective (qbfExpandedGame w qs ψ).targetSet := by
  intro j₁ j₂ h
  let v : Fin (qbfExpandedGame w qs ψ).numVerts :=
    ⟨qbfSlotVert w qs ψ j₁.val 0, qbfSlotVert_lt w qs ψ j₁.isLt hw⟩
  have hv1 : v ∈ (qbfExpandedGame w qs ψ).targetSet j₁ := by
    rw [GenReachGame.mem_targetSet, qbfExpandedGame_targets]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨0, hw, rfl⟩
  rw [h, GenReachGame.mem_targetSet, qbfExpandedGame_targets] at hv1
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hv1
  obtain ⟨pos, hpos, hv2⟩ := hv1
  exact Fin.ext (qbfSlotVert_inj w qs ψ j₁.isLt hw j₂.isLt hpos hv2).1

/-- For `w ≥ 1`, `qbfExpandedGame w qs ψ` has exactly `ψ.length` distinct target sets. -/
theorem qbfExpandedGame_targetFamily_card {w : ℕ} (hw : 0 < w)
    (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfExpandedGame w qs ψ).targetFamily.card = ψ.length := by
  rw [GenReachGame.targetFamily_eq_image,
    Finset.card_image_of_injective _ (qbfExpandedGame_targetSet_injective hw qs ψ),
    Finset.card_fin]
  rfl

/-- Exact threshold characterization of `qbfExpandedGame w qs ψ`:
for `w ≥ 1`, when every clause of `ψ` has length `≤ w` and all variables of `ψ` occur in `qs`,
Eve wins `MaxGenReach (qbfExpandedGame w qs ψ) K` iff `QBFGameEval qs` holds for satisfying at
least `K` clauses of `ψ` (counted with multiplicity). -/
theorem evWinsMaxGenReach_qbfExpandedGame_iff {w : ℕ} (hw : 0 < w)
    (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (hlen : ∀ c ∈ ψ, c.length ≤ w)
    (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ qs.map Prod.snd) (K : ℕ) :
    (qbfExpandedGame w qs ψ).EvWinsMaxGenReach K ↔
      QBFGameEval qs (fun _ => false) (fun σ => K ≤ ψ.countP (Clause.eval σ)) := by
  classical
  set L := max 1 (ψ.length * w)
  refine (diamondChainArena_win_iff qs L (by omega) (ψ.length * w) ψ.length _
    (fun π => K ≤ ((qbfExpandedGame w qs ψ).visitedTargets π).card)).trans ?_
  rw [← qbfBitEval_iff_qbfGameEval]
  have hcongr : ∀ (l : List Bool) (acc : List Bool) (P Q : List Bool → Prop),
      (∀ bs, bs.length = acc.length + l.length → (P bs ↔ Q bs)) →
      (QBFBitEval l acc P ↔ QBFBitEval l acc Q) := by
    intro l
    induction l with
    | nil => intro acc P Q h; exact h acc (by simp)
    | cons a l ih =>
      intro acc P Q h
      cases a
      · exact forall_congr' fun b => ih (acc ++ [b]) P Q fun bs hbs =>
          h bs (by simp at hbs ⊢; omega)
      · exact exists_congr fun b => ih (acc ++ [b]) P Q fun bs hbs =>
          h bs (by simp at hbs ⊢; omega)
  refine hcongr _ [] _ _ fun bs hbs => ?_
  simp only [List.length_nil, zero_add, List.length_map] at hbs
  let G := qbfExpandedGame w qs ψ
  set π := dcTrace qs L (by omega) (ψ.length * w) bs
  set σ := QBF.updates (fun _ => false) (qs.map Prod.snd) bs
  -- Show `(G.visitedTargets π).card = ψ.countP (Clause.eval σ)`
  have hvisit_iff : ∀ j : Fin ψ.length,
      G.Visits π (G.targetSet j) ↔ Clause.eval σ (ψ[j.val]'j.isLt) = true := by
    intro j
    have hc_len : (ψ[j.val]'j.isLt).length ≤ w := hlen _ (List.getElem_mem j.isLt)
    constructor
    · rintro ⟨step, hstep⟩
      replace hstep := (G.mem_targetSet).mp hstep
      change ((List.range w).any fun pos => decide ((π step).val = qbfSlotVert w qs ψ j.val pos)) =
        true at hstep
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hstep
      obtain ⟨pos, hpos, hval⟩ := hstep
      have hslot_lt : j.val * w + pos < L := by
        have : j.val * w + pos < ψ.length * w := by
          calc j.val * w + pos < j.val * w + w := Nat.add_lt_add_left hpos _
            _ = (j.val + 1) * w := by ring
            _ ≤ ψ.length * w := Nat.mul_le_mul_right _ j.isLt
        exact lt_of_lt_of_le this (le_max_right _ _)
      have hpi_le : (π step).val ≤ qs.length * (2 * L + 1) := by
        dsimp only [π, dcTrace]
        by_cases hs : step < qs.length * (L + 1)
        · simp only [hs, ↓reduceDIte]
          have hi : step / (L + 1) < qs.length :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hs (Nat.mul_comm _ _))
          have hr : step % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
          have h1 : (step / (L + 1) + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) :=
            Nat.mul_le_mul_right _ hi
          have h2 : (step / (L + 1) + 1) * (2 * L + 1) =
              step / (L + 1) * (2 * L + 1) + (2 * L + 1) := by ring
          by_cases hr0 : step % (L + 1) = 0
          · simp only [hr0, ↓reduceIte]; omega
          · simp only [hr0, ↓reduceIte]
            cases bs.getD (step / (L + 1)) false <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              omega
        · simp only [hs, ↓reduceDIte]; exact le_rfl
      -- Therefore `qbfSlotVert` cannot be a dummy sink (`> qs.length * (2 * L + 1)`)
      have hgetj : ψ.getD j.val [] = ψ[j.val]'j.isLt := List.getD_eq_getElem _ _ j.isLt
      unfold qbfSlotVert at hval
      dsimp only at hval
      have hL_eq : max 1 (ψ.length * w) = L := rfl
      simp only [hgetj, hL_eq] at hval
      split_ifs at hval with hpos_c hi_lt hl2
      · set l := (ψ[j.val]'j.isLt)[pos]'hpos_c
        set i := lastVarIdx qs l.1
        rw [Clause.eval_eq_true_iff]
        refine ⟨l, List.getElem_mem hpos_c, ?_⟩
        have hmem_v := hclosed _ (List.getElem_mem j.isLt) l (List.getElem_mem hpos_c)
        dsimp only [σ]
        rw [updates_eq_getElem_lastVarIdx qs _ bs hbs hmem_v, hl2]
        have hbi : bs.getD i false = true := by
          have hs_lt : step < qs.length * (L + 1) := by
            by_contra hge
            have hp : (π step).val = qs.length * (2 * L + 1) := by simp [π, dcTrace, hge]
            have : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ hi_lt
            have : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
            omega
          have hrem_r : (i * (2 * L + 1) + 1 + (j.val * w + pos)) % (2 * L + 1) =
              1 + (j.val * w + pos) := by
            rw [show i * (2 * L + 1) + 1 + (j.val * w + pos) =
              (1 + (j.val * w + pos)) + (2 * L + 1) * i by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hdiv_r : (i * (2 * L + 1) + 1 + (j.val * w + pos)) / (2 * L + 1) = i := by
            rw [show i * (2 * L + 1) + 1 + (j.val * w + pos) =
              (1 + (j.val * w + pos)) + (2 * L + 1) * i by ring,
              Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hr_ne0 : step % (L + 1) ≠ 0 := by
            intro h0
            have hp : (π step).val = step / (L + 1) * (2 * L + 1) := by simp [π, dcTrace, hs_lt, h0]
            have hm := congrArg (· % (2 * L + 1)) (hp.symm.trans hval)
            rw [Nat.mul_mod_left, hrem_r] at hm; omega
          have hr_lt : step % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
          dsimp only [π, dcTrace] at hval
          simp only [hs_lt, ↓reduceDIte, hr_ne0, ↓reduceIte] at hval
          cases hb : bs.getD (step / (L + 1)) false <;>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hval
          · have hm := congrArg (· % (2 * L + 1)) hval
            rw [show step / (L + 1) * (2 * L + 1) + L + step % (L + 1) =
              (L + step % (L + 1)) + (2 * L + 1) * (step / (L + 1)) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), hrem_r] at hm
            omega
          · have hd := congrArg (· / (2 * L + 1)) hval
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add, hdiv_r] at hd
            exact hd ▸ hb
        rw [List.getD_eq_getElem _ _ (by omega)] at hbi
        simp [i, hbi]
      · set l := (ψ[j.val]'j.isLt)[pos]'hpos_c
        set i := lastVarIdx qs l.1
        rw [Clause.eval_eq_true_iff]
        refine ⟨l, List.getElem_mem hpos_c, ?_⟩
        have hmem_v := hclosed _ (List.getElem_mem j.isLt) l (List.getElem_mem hpos_c)
        have hl2f : l.2 = false := Bool.eq_false_iff.mpr hl2
        dsimp only [σ]
        rw [updates_eq_getElem_lastVarIdx qs _ bs hbs hmem_v, hl2f]
        have hbi : bs.getD i false = false := by
          have hs_lt : step < qs.length * (L + 1) := by
            by_contra hge
            have hp : (π step).val = qs.length * (2 * L + 1) := by simp [π, dcTrace, hge]
            have : (i + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) := Nat.mul_le_mul_right _ hi_lt
            have : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
            omega
          have hrem_r : (i * (2 * L + 1) + 1 + L + (j.val * w + pos)) % (2 * L + 1) =
              1 + L + (j.val * w + pos) := by
            rw [show i * (2 * L + 1) + 1 + L + (j.val * w + pos) =
              (1 + L + (j.val * w + pos)) + (2 * L + 1) * i by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hdiv_r : (i * (2 * L + 1) + 1 + L + (j.val * w + pos)) / (2 * L + 1) = i := by
            rw [show i * (2 * L + 1) + 1 + L + (j.val * w + pos) =
              (1 + L + (j.val * w + pos)) + (2 * L + 1) * i by ring,
              Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hr_ne0 : step % (L + 1) ≠ 0 := by
            intro h0
            have hp : (π step).val = step / (L + 1) * (2 * L + 1) := by simp [π, dcTrace, hs_lt, h0]
            have hm := congrArg (· % (2 * L + 1)) (hp.symm.trans hval)
            rw [Nat.mul_mod_left, hrem_r] at hm; omega
          have hr_lt : step % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
          dsimp only [π, dcTrace] at hval
          simp only [hs_lt, ↓reduceDIte, hr_ne0, ↓reduceIte] at hval
          cases hb : bs.getD (step / (L + 1)) false <;>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hval
          · have hd := congrArg (· / (2 * L + 1)) hval
            rw [show step / (L + 1) * (2 * L + 1) + L + step % (L + 1) =
              (L + step % (L + 1)) + (2 * L + 1) * (step / (L + 1)) by ring,
              Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add, hdiv_r] at hd
            exact hd ▸ hb
          · have hm := congrArg (· % (2 * L + 1)) hval
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega), hrem_r] at hm
            omega
        rw [List.getD_eq_getElem _ _ (by omega)] at hbi
        simp [i, hbi]
      · omega
      · omega
    · intro hsat
      obtain ⟨l, hl, hleval⟩ := (Clause.eval_eq_true_iff _ _).mp hsat
      obtain ⟨pos, hpos_c, rfl⟩ := List.getElem_of_mem hl
      have hpos : pos < w := lt_of_lt_of_le hpos_c hc_len
      have hmem_v := hclosed _ (List.getElem_mem j.isLt) _ (List.getElem_mem hpos_c)
      obtain ⟨hi_lt, -, -⟩ := lastVarIdx_lt_of_mem hmem_v
      set l := (ψ[j.val]'j.isLt)[pos]'hpos_c
      set i := lastVarIdx qs l.1
      dsimp only [σ] at hleval
      rw [updates_eq_getElem_lastVarIdx qs _ bs hbs hmem_v] at hleval
      set slot := j.val * w + pos
      have hslot_lt : slot < L := by
        have : slot < ψ.length * w := by
          calc slot < j.val * w + w := Nat.add_lt_add_left hpos _
            _ = (j.val + 1) * w := by ring
            _ ≤ ψ.length * w := Nat.mul_le_mul_right _ j.isLt
        exact lt_of_lt_of_le this (le_max_right _ _)
      refine ⟨i * (L + 1) + (slot + 1), (G.mem_targetSet).mpr ?_⟩
      change ((List.range w).any fun pos =>
        decide ((π (i * (L + 1) + (slot + 1))).val = qbfSlotVert w qs ψ j.val pos)) = true
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨pos, hpos, ?_⟩
      have hstep_lt : i * (L + 1) + (slot + 1) < qs.length * (L + 1) := by
        have : (i + 1) * (L + 1) ≤ qs.length * (L + 1) := Nat.mul_le_mul_right _ hi_lt
        have : (i + 1) * (L + 1) = i * (L + 1) + (L + 1) := by ring
        omega
      have hdiv : (i * (L + 1) + (slot + 1)) / (L + 1) = i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (i * (L + 1) + (slot + 1)) % (L + 1) = slot + 1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hgetj : ψ.getD j.val [] = ψ[j.val]'j.isLt := List.getD_eq_getElem _ _ j.isLt
      have hbi : bs.getD i false = l.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hleval
      dsimp only [π, dcTrace]
      simp only [hstep_lt, ↓reduceDIte, hdiv, hmod, show slot + 1 ≠ 0 by omega, ↓reduceIte, hbi]
      unfold qbfSlotVert
      have hi_lt' : lastVarIdx qs ((ψ[j.val]'j.isLt)[pos]'hpos_c).1 < qs.length := hi_lt
      simp only [hgetj, hpos_c, ↓reduceDIte, hi_lt', ↓reduceIte]
      have hL_eq : max 1 (ψ.length * w) = L := rfl
      have hi_eq : lastVarIdx qs ((ψ[j.val]'j.isLt)[pos]'hpos_c).1 = i := rfl
      cases hl2 : l.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hL_eq, hi_eq] <;>
        (dsimp only [slot]; omega)
  -- Convert `card (G.visitedTargets π)` to `ψ.countP (Clause.eval σ)`
  have hcard_eq : (G.visitedTargets π).card = ψ.countP (Clause.eval σ) := by
    let S : Finset (Fin G.numTargets) :=
      Finset.univ.filter fun j : Fin G.numTargets => Clause.eval σ (ψ[j.val]'j.isLt) = true
    have himg : G.visitedTargets π = S.image G.targetSet := by
      ext F
      constructor
      · intro hF
        obtain ⟨hFm, hvis⟩ := (G.mem_visitedTargets).mp hF
        obtain ⟨j, rfl⟩ := (G.mem_targetFamily).mp hFm
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvisit_iff j).mp hvis⟩, rfl⟩
      · intro hF
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hF
        exact (G.mem_visitedTargets).mpr
          ⟨(G.mem_targetFamily).mpr ⟨j, rfl⟩, (hvisit_iff j).mpr (Finset.mem_filter.mp hj).2⟩
    rw [himg, Finset.card_image_of_injective _ (qbfExpandedGame_targetSet_injective hw qs ψ)]
    -- `Finset.card (univ.filter fun j : Fin ψ.length => p ψ[j]) = ψ.countP p`
    have hcount : ∀ (l : List (Clause ℕ)) (p : Clause ℕ → Bool),
        (Finset.univ.filter fun j : Fin l.length => p (l[j.val]'j.isLt) = true).card =
          l.countP p := by
      intro l p
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.countP_cons, Finset.card_filter]
        change (∑ j : Fin (l.length + 1),
          if p ((a :: l)[j.val]'j.isLt) = true then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          ← Finset.card_filter, ih]
        exact Nat.add_comm _ _
    exact hcount ψ (Clause.eval σ)
  rw [hcard_eq]

/-- Corollary for `GenReach` on `qbfExpandedGame w qs ψ` (`w ≥ 1`). -/
theorem evWinsGenReach_qbfExpandedGame_iff {w : ℕ} (hw : 0 < w)
    (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (hlen : ∀ c ∈ ψ, c.length ≤ w)
    (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ qs.map Prod.snd) :
    (qbfExpandedGame w qs ψ).EvWinsGenReach ↔
      QBFGameEval qs (fun _ => false) (fun σ => CNF.eval σ ψ = true) := by
  set G := qbfExpandedGame w qs ψ
  have h1 : G.EvWinsGenReach ↔ G.EvWinsMaxGenReach G.targetFamily.card := by
    refine exists_congr fun σ => forall_congr' fun τ => ?_
    constructor
    · intro h
      have heq : G.visitedTargets (G.play σ τ G.start) = G.targetFamily := by
        ext F
        simp only [GenReachGame.mem_visitedTargets, and_iff_left_iff_imp]
        exact h F
      rw [heq]
    · intro h F hF
      have hsub : G.visitedTargets (G.play σ τ G.start) ⊆ G.targetFamily :=
        fun _ hx => (G.mem_visitedTargets.mp hx).1
      have heq := Finset.eq_of_subset_of_card_le hsub h
      exact (G.mem_visitedTargets.mp (heq ▸ hF)).2
  rw [h1, qbfExpandedGame_targetFamily_card hw,
    evWinsMaxGenReach_qbfExpandedGame_iff hw qs ψ hlen hclosed]
  refine qbfGameEval_congr fun σ => ?_
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    exact List.countP_eq_length.mp (le_antisymm List.countP_le_length h)
  · intro h
    exact (List.countP_eq_length.mpr h).ge

end Papers.arxiv_2509_14091
