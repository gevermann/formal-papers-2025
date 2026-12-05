module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Wolnik, Anna Nenca, Pedro Paulo
   Balbi, Bernard De Baets, "Cellular automata can really solve the parity problem",
   arXiv:2501.08684, https://arxiv.org/abs/2501.08684. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08684.Defs
import Mathlib.Tactic.FinCases

/-!
# Switch Dynamics of the Corrected BFO Rule

Formalization of the switch-tracking analysis for the corrected radius-4 BFO cellular automaton,
proving that every switch in `bfoRule x` originates injectively from a switch in `x`, hence the
switch count `switchCount ((bfoRule)^[t] x)` is monotonically non-increasing along odd-length cyclic
orbits, together with strict-decrease conditions for the seven active-transition pairs.

## Main declarations

* `Papers.arxiv_2501_08684.hasPat`, `Papers.arxiv_2501_08684.originOffset`,
  `Papers.arxiv_2501_08684.switchOrigin`: local pattern predicate and explicit switch-origin
  tracking map from `bfoRule x` back to `x`.
* `Papers.arxiv_2501_08684.hasSwitch_switchOrigin_of_hasSwitch`,
  `Papers.arxiv_2501_08684.injOn_switchOrigin`: soundness and injectivity of `switchOrigin` on
  switches of `bfoRule x`.
* `Papers.arxiv_2501_08684.switchCount_bfoRule_le`,
  `Papers.arxiv_2501_08684.switchCount_bfoRule_iterate_antitone`: monotonicity of `switchCount`
  under `bfoRule` and its iterates on odd-length cyclic grids.
* `Papers.arxiv_2501_08684.lem_t1t2`, `Papers.arxiv_2501_08684.lem_t3t4`,
  `Papers.arxiv_2501_08684.lem_t5t6`, `Papers.arxiv_2501_08684.lem_t7t8`,
  `Papers.arxiv_2501_08684.lem_t9t10`, `Papers.arxiv_2501_08684.lem_t9t11`,
  `Papers.arxiv_2501_08684.lem_t9t12`: local switch dynamics and strict reduction criteria for the
  seven AT pairs.
* `Papers.arxiv_2501_08684.bfo_switch_dynamics`: main switch monotonicity and strict-reduction
  proposition for odd-length cyclic configurations.

## Source correspondence

Corresponds to Section 3 of
`cellular_automata_can_really_solve_the_parity_problem_ver2.tex` (`arXiv:2501.08684`):
- `\label{lem:t1t2}`: `lem_t1t2`
- `\label{lem:t3t4}`: `lem_t3t4`
- `\label{lem:t5t6}`: `lem_t5t6`
- `\label{lem:t7t8}`: `lem_t7t8`
- `\label{lem:t9t10}`: `lem_t9t10`
- `\label{lem:t9t11}`: `lem_t9t11`
- `\label{lem:t9t12}`: `lem_t9t12`
- `\label{thm:c}`: `bfo_switch_dynamics`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08684

/-! ### Pattern matching and switch-origin tracking map -/

section SwitchOriginMap

/-- Check whether the Boolean pattern `l` matches `x` starting at cell `p` (`x (p + j) = b` for
each indexed entry `(j, b)` of `l`). -/
def hasPat {n : ℕ} (x : Config n) (p : ZMod n) (l : List Bool) : Bool :=
  (l.zipIdx).all fun bj ↦ x (p + (bj.2 : ℕ)) == bj.1

/-- Definitional expansion of `hasPat`. -/
theorem hasPat_def {n : ℕ} (x : Config n) (p : ZMod n) (l : List Bool) :
    hasPat x p l = (l.zipIdx).all fun bj ↦ x (p + (bj.2 : ℕ)) == bj.1 := rfl

/-- Relative offset in `ZMod n` mapping a switch of `bfoRule x` at `i` back to its origin switch
in `x`. -/
def originOffset {n : ℕ} (x : Config n) (i : ZMod n) : ZMod n :=
  if hasPat x i [true, true, true, false, true] then 2
  else if hasPat x (i - 3) [false, true, true, false, true, false, false] ||
      hasPat x (i - 6) [true, true, true, false, true, true, false, true, false, false] then -3
  else if hasPat x (i - 4) [true, true, true, false, false] ||
      hasPat x (i - 4) [false, false, true, false, false] ||
      hasPat x (i - 4) [false, true, true, false, true, false, false] ||
      hasPat x (i - 4) [false, false, true, false, true, false, false] ||
      hasPat x (i - 5) [true, true, true, false, true, false, true, false, false] ||
      hasPat x (i - 6) [true, true, true, false, true, false, true, false, false] ||
      hasPat x (i - 7) [true, true, true, false, true, true, false, true, false, false] ||
      hasPat x (i - 5) [true, true, true, false, true, true, true] then -2
  else if hasPat x (i - 4) [true, true, true, false, true, true, true] ||
      hasPat x (i - 2) [false, false, true, false, true, false] then -1
  else 0

/-- Definitional expansion of `originOffset`. -/
theorem originOffset_def {n : ℕ} (x : Config n) (i : ZMod n) :
    originOffset x i =
      if hasPat x i [true, true, true, false, true] then 2
      else if hasPat x (i - 3) [false, true, true, false, true, false, false] ||
          hasPat x (i - 6) [true, true, true, false, true, true, false, true, false, false] then -3
      else if hasPat x (i - 4) [true, true, true, false, false] ||
          hasPat x (i - 4) [false, false, true, false, false] ||
          hasPat x (i - 4) [false, true, true, false, true, false, false] ||
          hasPat x (i - 4) [false, false, true, false, true, false, false] ||
          hasPat x (i - 5) [true, true, true, false, true, false, true, false, false] ||
          hasPat x (i - 6) [true, true, true, false, true, false, true, false, false] ||
          hasPat x (i - 7) [true, true, true, false, true, true, false, true, false, false] ||
          hasPat x (i - 5) [true, true, true, false, true, true, true] then -2
      else if hasPat x (i - 4) [true, true, true, false, true, true, true] ||
          hasPat x (i - 2) [false, false, true, false, true, false] then -1
      else 0 := rfl

/-- Switch-origin tracking map sending position `i` in `bfoRule x` to its origin position in `x`.
-/
def switchOrigin {n : ℕ} (x : Config n) (i : ZMod n) : ZMod n :=
  i + originOffset x i

/-- Definitional expansion of `switchOrigin`. -/
theorem switchOrigin_def {n : ℕ} (x : Config n) :
    switchOrigin x = fun i ↦ i + originOffset x i := rfl

/-- Pointwise evaluation of `switchOrigin`. -/
@[simp, grind =]
theorem switchOrigin_apply {n : ℕ} (x : Config n) (i : ZMod n) :
    switchOrigin x i = i + originOffset x i := rfl

end SwitchOriginMap

/-! ### Bi-infinite local switch tracking on `ℤ → Bool` -/

section LocalTwoSided

/-- Two-sided BFO cellular automaton on `ℤ → Bool`. -/
private def bfoZ (f : ℤ → Bool) : ℤ → Bool :=
  Dynamics.twoSidedCA 4 bfoLocalRule f

private theorem bfoZ_apply (f : ℤ → Bool) (i : ℤ) :
    bfoZ f i = bfoLocalRule (Dynamics.twoSidedWindow 4 f i) := by
  rw [bfoZ, Dynamics.twoSidedCA_apply]

private theorem bfoZ_eq_xor (f : ℤ → Bool) (i : ℤ) :
    bfoZ f i = xor (f i) (bfoFlip (Dynamics.twoSidedWindow 4 f i)) := by
  rw [bfoZ_apply, bfoLocalRule_def, Dynamics.twoSidedWindow_apply]
  have h4 : i - (4 : ℕ) + ((4 : Fin (2 * 4 + 1)).1 : ℤ) = i := by
    change i - 4 + 4 = i; omega
  rw [h4]

private theorem bfoZ_ne_iff (f : ℤ → Bool) (i : ℤ) :
    bfoZ f i ≠ f i ↔ bfoFlip (Dynamics.twoSidedWindow 4 f i) = true := by
  rw [bfoZ_eq_xor]
  cases f i <;> cases bfoFlip (Dynamics.twoSidedWindow 4 f i) <;> decide

private theorem bfoZ_eq_iff (f : ℤ → Bool) (i : ℤ) :
    bfoZ f i = f i ↔ bfoFlip (Dynamics.twoSidedWindow 4 f i) = false := by
  have h := bfoZ_ne_iff f i
  cases hfl : bfoFlip (Dynamics.twoSidedWindow 4 f i) <;> simp_all

private theorem tsw (f : ℤ → Bool) (i : ℤ) (k : Fin 9) (d : ℤ)
    (hd : (k.1 : ℤ) - 4 = d) :
    Dynamics.twoSidedWindow 4 f i k = f (i + d) := by
  rw [Dynamics.twoSidedWindow_apply]
  exact congrArg f (by omega)

@[simp]
private theorem at1_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at1 (Dynamics.twoSidedWindow 4 f i) =
      ((f (i - 3) && f (i - 2) && f (i - 1)) && (!f i && !f (i + 1))) := by
  rw [at1_def, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl,
    tsw f i 4 0 rfl, tsw f i 5 1 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at2_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at2 (Dynamics.twoSidedWindow 4 f i) =
      ((f (i - 4) && f (i - 3) && f (i - 2)) && (!f (i - 1) && !f i)) := by
  rw [at2_def, tsw f i 0 (-4) rfl, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl,
    tsw f i 3 (-1) rfl, tsw f i 4 0 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at3_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at3 (Dynamics.twoSidedWindow 4 f i) =
      ((!f (i - 3) && !f (i - 2) && f (i - 1)) && (!f i && !f (i + 1))) := by
  rw [at3_def, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl,
    tsw f i 4 0 rfl, tsw f i 5 1 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at4_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at4 (Dynamics.twoSidedWindow 4 f i) =
      ((!f (i - 4) && !f (i - 3) && f (i - 2)) && (!f (i - 1) && !f i)) := by
  rw [at4_def, tsw f i 0 (-4) rfl, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl,
    tsw f i 3 (-1) rfl, tsw f i 4 0 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at5_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at5 (Dynamics.twoSidedWindow 4 f i) = (!f (i - 1) && f i && f (i + 1) && !f (i + 2)) := by
  rw [at5_def, tsw f i 3 (-1) rfl, tsw f i 4 0 rfl, tsw f i 5 1 rfl, tsw f i 6 2 rfl]
  simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at6_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at6 (Dynamics.twoSidedWindow 4 f i) = (!f (i - 2) && f (i - 1) && f i && !f (i + 1)) := by
  rw [at6_def, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl, tsw f i 4 0 rfl, tsw f i 5 1 rfl]
  simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at7_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at7 (Dynamics.twoSidedWindow 4 f i) =
      ((!f (i - 3) && !f (i - 2) && f (i - 1)) && (!f i && f (i + 1) && !f (i + 2))) := by
  rw [at7_def, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl,
    tsw f i 4 0 rfl, tsw f i 5 1 rfl, tsw f i 6 2 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at8_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at8 (Dynamics.twoSidedWindow 4 f i) =
      ((!f (i - 2) && !f (i - 1) && f i) && (!f (i + 1) && f (i + 2) && !f (i + 3))) := by
  rw [at8_def, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl, tsw f i 4 0 rfl,
    tsw f i 5 1 rfl, tsw f i 6 2 rfl, tsw f i 7 3 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at9_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at9 (Dynamics.twoSidedWindow 4 f i) =
      ((f (i - 1) && f i && f (i + 1)) && (!f (i + 2) && f (i + 3))) := by
  rw [at9_def, tsw f i 3 (-1) rfl, tsw f i 4 0 rfl, tsw f i 5 1 rfl,
    tsw f i 6 2 rfl, tsw f i 7 3 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at10_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at10 (Dynamics.twoSidedWindow 4 f i) =
      ((f (i - 4) && f (i - 3) && f (i - 2)) && (!f (i - 1) && f i && !f (i + 1))) := by
  rw [at10_def, tsw f i 0 (-4) rfl, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl,
    tsw f i 3 (-1) rfl, tsw f i 4 0 rfl, tsw f i 5 1 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at11_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at11 (Dynamics.twoSidedWindow 4 f i) =
      ((f (i - 4) && f (i - 3) && f (i - 2)) && (!f (i - 1) && f i && f (i + 1) && f (i + 2))) :=
  by
  rw [at11_def, tsw f i 0 (-4) rfl, tsw f i 1 (-3) rfl, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl,
    tsw f i 4 0 rfl, tsw f i 5 1 rfl, tsw f i 6 2 rfl]; simp only [add_zero, sub_eq_add_neg]
@[simp]
private theorem at12_twoSidedWindow (f : ℤ → Bool) (i : ℤ) :
    at12 (Dynamics.twoSidedWindow 4 f i) =
      ((f (i - 2) && f (i - 1) && f i) && (!f (i + 1) && f (i + 2) && f (i + 3) && !f (i + 4))) :=
  by
  rw [at12_def, tsw f i 2 (-2) rfl, tsw f i 3 (-1) rfl, tsw f i 4 0 rfl, tsw f i 5 1 rfl,
    tsw f i 6 2 rfl, tsw f i 7 3 rfl, tsw f i 8 4 rfl]; simp only [add_zero, sub_eq_add_neg]

private theorem bfoZ_eq_not_of_flip {f : ℤ → Bool} {i : ℤ}
    (hf : bfoFlip (Dynamics.twoSidedWindow 4 f i) = true) : bfoZ f i = !f i := by
  rw [bfoZ_eq_xor, hf]
  cases f i <;> rfl

private theorem bfoZ_eq_self_of_not_flip {f : ℤ → Bool} {i : ℤ}
    (hf : bfoFlip (Dynamics.twoSidedWindow 4 f i) = false) : bfoZ f i = f i := by
  rw [bfoZ_eq_xor, hf]
  cases f i <;> rfl

/-- Two-sided box predicate on `ℤ → Bool`. -/
private def isBoxZ (f : ℤ → Bool) (i : ℤ) : Prop :=
  f (i - 1) = true ∧ f i = false ∧ f (i + 1) = true ∧ f (i + 2) = false ∧ f (i + 3) = false

private def inBoxZ (f : ℤ → Bool) (j : ℤ) : Prop :=
  isBoxZ f j ∨ isBoxZ f (j - 1)

private def hasBSwitchZ (f : ℤ → Bool) (i : ℤ) : Prop :=
  isBoxZ f (i + 1)

private def hasRSwitchZ (f : ℤ → Bool) (i : ℤ) : Prop :=
  f i ≠ f (i + 1) ∧ ¬ inBoxZ f i ∧ ¬ inBoxZ f (i + 1)

private def hasSwitchZ (f : ℤ → Bool) (i : ℤ) : Prop :=
  hasBSwitchZ f i ∨ hasRSwitchZ f i

private theorem hasSwitchZ_ne_succ {f : ℤ → Bool} {i : ℤ} (h : hasSwitchZ f i) :
    f i ≠ f (i + 1) := by
  rcases h with hb | hr
  · have hb' := hb
    rw [hasBSwitchZ, isBoxZ, add_sub_cancel_right] at hb'
    simp [hb'.1, hb'.2.1]
  · exact hr.1

private theorem hasSwitchZ_of_ne_of_not_inBox {f : ℤ → Bool} {i : ℤ}
    (hne : f i ≠ f (i + 1)) (hm1 : ¬ isBoxZ f (i - 1)) (h0 : ¬ isBoxZ f i) :
    hasSwitchZ f i := by
  by_cases h1 : isBoxZ f (i + 1)
  · exact Or.inl h1
  · refine Or.inr ⟨hne, not_or.mpr ⟨h0, hm1⟩, not_or.mpr ⟨h1, ?_⟩⟩
    simpa [add_sub_cancel_right] using h0

private theorem not_hasSwitchZ_of_isBoxZ {f : ℤ → Bool} {i : ℤ} (h : isBoxZ f i) :
    ¬ hasSwitchZ f i := by
  rintro (hb | hr)
  · rw [hasBSwitchZ, isBoxZ] at hb
    rw [isBoxZ] at h
    exact absurd h.2.2.1 (by simp [hb.2.1])
  · exact hr.2.1 (Or.inl h)

private theorem not_hasSwitchZ_of_isBoxZ_sub_one {f : ℤ → Bool} {i : ℤ}
    (h : isBoxZ f (i - 1)) : ¬ hasSwitchZ f i := by
  rintro (hb | hr)
  · rw [hasBSwitchZ, isBoxZ] at hb
    rw [isBoxZ] at h
    have h2 : i + 1 + 1 = i - 1 + 3 := by omega
    rw [h2] at hb
    simp [h.2.2.2.2] at hb
  · exact hr.2.1 (Or.inr h)

/-- Pattern matcher on `ℤ → Bool`. -/
private def hasPatZ (f : ℤ → Bool) (p : ℤ) (l : List Bool) : Bool :=
  (l.zipIdx).all fun bj ↦ f (p + (bj.2 : ℕ)) == bj.1

@[simp]
private theorem hasPatZ_nil (f : ℤ → Bool) (p : ℤ) : hasPatZ f p [] = true := rfl

private theorem hasPatZ_zipIdx_aux (f : ℤ → Bool) (p : ℤ) (k : ℕ) (l : List Bool) :
    (l.zipIdx k).all (fun bj ↦ f (p + (bj.2 : ℕ)) == bj.1) =
      (l.zipIdx).all (fun bj ↦ f (p + (k : ℕ) + (bj.2 : ℕ)) == bj.1) := by
  induction l generalizing p k with
  | nil => simp
  | cons b bs ih =>
    simp only [List.zipIdx_cons, List.all_cons, Nat.cast_zero, add_zero]
    rw [ih p (k + 1), ih (p + (k : ℕ)) 1]
    have hall : (bs.zipIdx.all fun bj ↦ f (p + ((k + 1 : ℕ) : ℤ) + (bj.2 : ℕ)) == bj.1) =
        (bs.zipIdx.all fun bj ↦ f (p + (k : ℕ) + ((1 : ℕ) : ℤ) + (bj.2 : ℕ)) == bj.1) := by
      congr 1
      funext bj
      congr 2
      omega
    rw [hall]

@[simp]
private theorem hasPatZ_cons (f : ℤ → Bool) (p : ℤ) (b : Bool) (bs : List Bool) :
    hasPatZ f p (b :: bs) = ((f p == b) && hasPatZ f (p + 1) bs) := by
  simp only [hasPatZ, List.zipIdx_cons, List.all_cons, Nat.cast_zero, add_zero]
  rw [hasPatZ_zipIdx_aux f p 1 bs, Nat.cast_one]

private def pat2Z (f : ℤ → Bool) (i : ℤ) : Bool :=
  hasPatZ f i [true, true, true, false, true]

private def patM3Z (f : ℤ → Bool) (i : ℤ) : Bool :=
  hasPatZ f (i - 3) [false, true, true, false, true, false, false] ||
    hasPatZ f (i - 6) [true, true, true, false, true, true, false, true, false, false]

private def patM2Z (f : ℤ → Bool) (i : ℤ) : Bool :=
  hasPatZ f (i - 4) [true, true, true, false, false] ||
    hasPatZ f (i - 4) [false, false, true, false, false] ||
    hasPatZ f (i - 4) [false, true, true, false, true, false, false] ||
    hasPatZ f (i - 4) [false, false, true, false, true, false, false] ||
    hasPatZ f (i - 5) [true, true, true, false, true, false, true, false, false] ||
    hasPatZ f (i - 6) [true, true, true, false, true, false, true, false, false] ||
    hasPatZ f (i - 7) [true, true, true, false, true, true, false, true, false, false] ||
    hasPatZ f (i - 5) [true, true, true, false, true, true, true]

private def patM1Z (f : ℤ → Bool) (i : ℤ) : Bool :=
  hasPatZ f (i - 4) [true, true, true, false, true, true, true] ||
    hasPatZ f (i - 2) [false, false, true, false, true, false]

private def originZ (f : ℤ → Bool) (i : ℤ) : ℤ :=
  if pat2Z f i then 2
  else if patM3Z f i then -3
  else if patM2Z f i then -2
  else if patM1Z f i then -1
  else 0

/-- Lift `x : Config n` shifted by `p : ZMod n` to `ℤ → Bool`. -/
private def shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) : Bool :=
  x (p + (t : ZMod n))

private theorem cyclicWindow_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    cyclicWindow 4 x (p + (t : ZMod n)) = Dynamics.twoSidedWindow 4 (shiftZ x p) t := by
  funext k; simp only [cyclicWindow_apply, Dynamics.twoSidedWindow_apply, shiftZ]
  congr 1; push_cast; ring

private theorem bfoRule_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    bfoRule x (p + (t : ZMod n)) = bfoZ (shiftZ x p) t := by
  rw [bfoRule_apply, bfoZ_apply, cyclicWindow_shiftZ]

private theorem isBox_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    IsBox x (p + (t : ZMod n)) ↔ isBoxZ (shiftZ x p) t := by
  rw [isBox_def, isBoxZ]
  simp only [shiftZ, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat,
    add_sub_assoc, add_assoc]

private theorem isBox_bfoRule_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    IsBox (bfoRule x) (p + (t : ZMod n)) ↔ isBoxZ (bfoZ (shiftZ x p)) t := by
  rw [isBox_def, isBoxZ]
  simp only [← bfoRule_shiftZ, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat,
    add_sub_assoc, add_assoc]

private theorem inBox_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    InBox x (p + (t : ZMod n)) ↔ inBoxZ (shiftZ x p) t := by
  rw [inBox_def, inBoxZ, isBox_shiftZ,
    show p + (t : ZMod n) - 1 = p + ((t - 1 : ℤ) : ZMod n) by push_cast; ring, isBox_shiftZ]

private theorem inBox_bfoRule_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    InBox (bfoRule x) (p + (t : ZMod n)) ↔ inBoxZ (bfoZ (shiftZ x p)) t := by
  rw [inBox_def, inBoxZ, isBox_bfoRule_shiftZ,
    show p + (t : ZMod n) - 1 = p + ((t - 1 : ℤ) : ZMod n) by push_cast; ring,
    isBox_bfoRule_shiftZ]

private theorem hasSwitch_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    HasSwitch x (p + (t : ZMod n)) ↔ hasSwitchZ (shiftZ x p) t := by
  rw [hasSwitch_def, hasBSwitch_def, hasRSwitch_def, hasSwitchZ, hasBSwitchZ, hasRSwitchZ,
    show p + (t : ZMod n) + 1 = p + ((t + 1 : ℤ) : ZMod n) by push_cast; ring,
    isBox_shiftZ, inBox_shiftZ, inBox_shiftZ]; simp only [shiftZ]

private theorem hasSwitch_bfoRule_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    HasSwitch (bfoRule x) (p + (t : ZMod n)) ↔ hasSwitchZ (bfoZ (shiftZ x p)) t := by
  rw [hasSwitch_def, hasBSwitch_def, hasRSwitch_def, hasSwitchZ, hasBSwitchZ, hasRSwitchZ,
    show p + (t : ZMod n) + 1 = p + ((t + 1 : ℤ) : ZMod n) by push_cast; ring,
    isBox_bfoRule_shiftZ, inBox_bfoRule_shiftZ, inBox_bfoRule_shiftZ]; simp only [bfoRule_shiftZ]

private theorem hasPat_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) (l : List Bool) :
    hasPat x (p + (t : ZMod n)) l = hasPatZ (shiftZ x p) t l := by
  rw [hasPat_def, hasPatZ]; congr 1; funext ⟨b, j⟩
  simp only [shiftZ, Int.cast_add, Int.cast_natCast, add_assoc]

private theorem hasPat_sub_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t k : ℤ) (l : List Bool) :
    hasPat x (p + (t : ZMod n) - (k : ZMod n)) l = hasPatZ (shiftZ x p) (t - k) l := by
  rw [show p + (t : ZMod n) - (k : ZMod n) = p + ((t - k : ℤ) : ZMod n) by push_cast; ring,
    hasPat_shiftZ]

private theorem originOffset_shiftZ {n : ℕ} (x : Config n) (p : ZMod n) (t : ℤ) :
    originOffset x (p + (t : ZMod n)) = (originZ (shiftZ x p) t : ZMod n) := by
  have hs := fun (k : ℤ) (l : List Bool) ↦ hasPat_sub_shiftZ x p t k l
  have h2 := hs 2; have h3 := hs 3; have h4 := hs 4
  have h5 := hs 5; have h6 := hs 6; have h7 := hs 7
  norm_num at h2 h3 h4 h5 h6 h7
  rw [originOffset_def, originZ, pat2Z, patM3Z, patM2Z, patM1Z, hasPat_shiftZ]
  simp only [h2, h3, h4, h5, h6, h7]; split_ifs <;> norm_num

private theorem bfoFlip_eq_false_of_zero {f : ℤ → Bool} {i : ℤ} (hf : f i = false)
    (h1 : at1 (Dynamics.twoSidedWindow 4 f i) = false)
    (h2 : at2 (Dynamics.twoSidedWindow 4 f i) = false)
    (h3 : at3 (Dynamics.twoSidedWindow 4 f i) = false)
    (h4 : at4 (Dynamics.twoSidedWindow 4 f i) = false)
    (h7 : at7 (Dynamics.twoSidedWindow 4 f i) = false) : bfoZ f i = false := by
  have hfl : bfoFlip (Dynamics.twoSidedWindow 4 f i) = false := by
    rw [bfoFlip_def]; simp [h1, h2, h3, h4, h7, hf]
  rw [bfoZ_eq_self_of_not_flip hfl, hf]

private theorem bfoFlip_eq_false_of_one {f : ℤ → Bool} {i : ℤ} (hf : f i = true)
    (h5 : at5 (Dynamics.twoSidedWindow 4 f i) = false)
    (h6 : at6 (Dynamics.twoSidedWindow 4 f i) = false)
    (h8 : at8 (Dynamics.twoSidedWindow 4 f i) = false)
    (h9 : at9 (Dynamics.twoSidedWindow 4 f i) = false)
    (h10 : at10 (Dynamics.twoSidedWindow 4 f i) = false)
    (h11 : at11 (Dynamics.twoSidedWindow 4 f i) = false)
    (h12 : at12 (Dynamics.twoSidedWindow 4 f i) = false) : bfoZ f i = true := by
  have hfl : bfoFlip (Dynamics.twoSidedWindow 4 f i) = false := by
    rw [bfoFlip_def]; simp [h5, h6, h8, h9, h10, h11, h12, hf]
  rw [bfoZ_eq_self_of_not_flip hfl, hf]

private theorem bfoFlip_eq_true_elim {f : ℤ → Bool} {i : ℤ}
    (hf : bfoFlip (Dynamics.twoSidedWindow 4 f i) = true) :
    at1 (Dynamics.twoSidedWindow 4 f i) = true ∨ at2 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at3 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at4 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at5 (Dynamics.twoSidedWindow 4 f i) = true ∨ at6 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at7 (Dynamics.twoSidedWindow 4 f i) = true ∨ at8 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at9 (Dynamics.twoSidedWindow 4 f i) = true ∨ at10 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at11 (Dynamics.twoSidedWindow 4 f i) = true ∨
      at12 (Dynamics.twoSidedWindow 4 f i) = true := by
  rw [bfoFlip_def] at hf; simpa [Bool.or_eq_true, or_assoc] using hf

private theorem isBoxZ_m1 {f : ℤ → Bool} {i j : ℤ} (h : isBoxZ f i) (hj : j = i - 1) :
    f j = true := by subst hj; exact h.1
private theorem isBoxZ_0 {f : ℤ → Bool} {i j : ℤ} (h : isBoxZ f i) (hj : j = i) :
    f j = false := by subst hj; exact h.2.1
private theorem isBoxZ_1 {f : ℤ → Bool} {i j : ℤ} (h : isBoxZ f i) (hj : j = i + 1) :
    f j = true := by subst hj; exact h.2.2.1
private theorem isBoxZ_2 {f : ℤ → Bool} {i j : ℤ} (h : isBoxZ f i) (hj : j = i + 2) :
    f j = false := by subst hj; exact h.2.2.2.1
private theorem isBoxZ_3 {f : ℤ → Bool} {i j : ℤ} (h : isBoxZ f i) (hj : j = i + 3) :
    f j = false := by subst hj; exact h.2.2.2.2

private theorem pat2Z_at (f : ℤ → Bool) (k : ℤ) :
    pat2Z f k = true ↔
      f k = true ∧ f (k + 1) = true ∧ f (k + 2) = true ∧
        f (k + 3) = false ∧ f (k + 4) = true := by
  rw [pat2Z]; simp only [hasPatZ_cons, hasPatZ_nil, Bool.and_eq_true, beq_iff_eq, and_true]
  ring_nf

private theorem patM3Z_at (f : ℤ → Bool) (k : ℤ) :
    patM3Z f k = true ↔
      (f (k - 3) = false ∧ f (k - 2) = true ∧ f (k - 1) = true ∧ f k = false ∧
        f (k + 1) = true ∧ f (k + 2) = false ∧ f (k + 3) = false) ∨
      (f (k - 6) = true ∧ f (k - 5) = true ∧ f (k - 4) = true ∧ f (k - 3) = false ∧
        f (k - 2) = true ∧ f (k - 1) = true ∧ f k = false ∧ f (k + 1) = true ∧
        f (k + 2) = false ∧ f (k + 3) = false) := by
  rw [patM3Z, Bool.or_eq_true]
  simp only [hasPatZ_cons, hasPatZ_nil, Bool.and_eq_true, beq_iff_eq, and_true, add_assoc]
  ring_nf

private theorem patM2Z_at (f : ℤ → Bool) (k : ℤ) :
    patM2Z f k = true ↔
      (f (k - 4) = true ∧ f (k - 3) = true ∧ f (k - 2) = true ∧
        f (k - 1) = false ∧ f k = false) ∨
      (f (k - 4) = false ∧ f (k - 3) = false ∧ f (k - 2) = true ∧
        f (k - 1) = false ∧ f k = false) ∨
      (f (k - 4) = false ∧ f (k - 3) = true ∧ f (k - 2) = true ∧
        f (k - 1) = false ∧ f k = true ∧ f (k + 1) = false ∧ f (k + 2) = false) ∨
      (f (k - 4) = false ∧ f (k - 3) = false ∧ f (k - 2) = true ∧
        f (k - 1) = false ∧ f k = true ∧ f (k + 1) = false ∧ f (k + 2) = false) ∨
      (f (k - 5) = true ∧ f (k - 4) = true ∧ f (k - 3) = true ∧
        f (k - 2) = false ∧ f (k - 1) = true ∧ f k = false ∧ f (k + 1) = true ∧
        f (k + 2) = false ∧ f (k + 3) = false) ∨
      (f (k - 6) = true ∧ f (k - 5) = true ∧ f (k - 4) = true ∧
        f (k - 3) = false ∧ f (k - 2) = true ∧ f (k - 1) = false ∧ f k = true ∧
        f (k + 1) = false ∧ f (k + 2) = false) ∨
      (f (k - 7) = true ∧ f (k - 6) = true ∧ f (k - 5) = true ∧
        f (k - 4) = false ∧ f (k - 3) = true ∧ f (k - 2) = true ∧
        f (k - 1) = false ∧ f k = true ∧ f (k + 1) = false ∧ f (k + 2) = false) ∨
      (f (k - 5) = true ∧ f (k - 4) = true ∧ f (k - 3) = true ∧
        f (k - 2) = false ∧ f (k - 1) = true ∧ f k = true ∧ f (k + 1) = true) := by
  rw [patM2Z]
  simp only [Bool.or_eq_true, hasPatZ_cons, hasPatZ_nil, Bool.and_eq_true, beq_iff_eq,
    and_true, add_assoc, or_assoc]
  ring_nf

private theorem patM1Z_at (f : ℤ → Bool) (k : ℤ) :
    patM1Z f k = true ↔
      (f (k - 4) = true ∧ f (k - 3) = true ∧ f (k - 2) = true ∧
        f (k - 1) = false ∧ f k = true ∧ f (k + 1) = true ∧ f (k + 2) = true) ∨
      (f (k - 2) = false ∧ f (k - 1) = false ∧ f k = true ∧
        f (k + 1) = false ∧ f (k + 2) = true ∧ f (k + 3) = false) := by
  rw [patM1Z, Bool.or_eq_true]
  simp only [hasPatZ_cons, hasPatZ_nil, Bool.and_eq_true, beq_iff_eq, and_true, add_assoc]
  ring_nf

private theorem hasSwitchZ_two_of_pat2Z {f : ℤ → Bool} {i : ℤ} (h : pat2Z f i = true) :
    hasSwitchZ f (i + 2) := by
  rw [pat2Z_at] at h; rcases h with ⟨_, h1, h2, h3, _⟩
  refine hasSwitchZ_of_ne_of_not_inBox (by rw [show i + 2 + 1 = i + 3 by omega]; simp [h2, h3])
    ?_ ?_
  · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := i + 1) hb (by omega)).symm.trans h1)
  · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := i + 2) hb (by omega)).symm.trans h2)

private theorem hasSwitchZ_neg_three_of_patM3Z {f : ℤ → Bool} {i : ℤ}
    (h : patM3Z f i = true) : hasSwitchZ f (i - 3) := by
  rw [patM3Z_at] at h
  have ⟨hm3, hm2, hm1⟩ : f (i - 3) = false ∧ f (i - 2) = true ∧ f (i - 1) = true := by
    rcases h with ⟨hm3, hm2, hm1, _⟩ | ⟨_, _, _, hm3, hm2, hm1, _⟩ <;> exact ⟨hm3, hm2, hm1⟩
  refine hasSwitchZ_of_ne_of_not_inBox (by rw [show i - 3 + 1 = i - 2 by omega]; simp [hm3, hm2])
    ?_ ?_
  · intro hb; exact Bool.false_ne_true ((isBoxZ_2 (j := i - 2) hb (by omega)).symm.trans hm2)
  · intro hb; exact Bool.false_ne_true ((isBoxZ_2 (j := i - 1) hb (by omega)).symm.trans hm1)

private theorem hasSwitchZ_neg_two_of_ne_10 {f : ℤ → Bool} {i : ℤ}
    (hm2 : f (i - 2) = true) (hm1 : f (i - 1) = false)
    (hm3_eq : ¬ isBoxZ f (i - 3)) : hasSwitchZ f (i - 2) := by
  refine hasSwitchZ_of_ne_of_not_inBox (by rw [show i - 2 + 1 = i - 1 by omega]; simp [hm2, hm1])
    ?_ ?_
  · intro hb; rw [show i - 2 - 1 = i - 3 by omega] at hb; exact hm3_eq hb
  · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := i - 2) hb (by omega)).symm.trans hm2)

private theorem hasSwitchZ_neg_two_of_010_and_1 {f : ℤ → Bool} {i : ℤ}
    (hm3 : f (i - 3) = true) (hm2 : f (i - 2) = false) (hm1 : f (i - 1) = true)
    (h1 : f (i + 1) = true) : hasSwitchZ f (i - 2) := by
  refine hasSwitchZ_of_ne_of_not_inBox (by rw [show i - 2 + 1 = i - 1 by omega]; simp [hm2, hm1])
    ?_ ?_
  · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := i - 3) hb (by omega)).symm.trans hm3)
  · intro hb; exact Bool.false_ne_true ((isBoxZ_3 (j := i + 1) hb (by omega)).symm.trans h1)

private theorem hasSwitchZ_neg_two_box {f : ℤ → Bool} {i : ℤ}
    (hm2 : f (i - 2) = true) (hm1 : f (i - 1) = false) (h0 : f i = true)
    (h1 : f (i + 1) = false) (h2 : f (i + 2) = false) : hasSwitchZ f (i - 2) :=
  Or.inl ⟨by rw [show i - 2 + 1 - 1 = i - 2 by omega]; exact hm2,
    by rw [show i - 2 + 1 = i - 1 by omega]; exact hm1,
    by rw [show i - 2 + 1 + 1 = i by omega]; exact h0,
    by rw [show i - 2 + 1 + 2 = i + 1 by omega]; exact h1,
    by rw [show i - 2 + 1 + 3 = i + 2 by omega]; exact h2⟩

private theorem hasSwitchZ_neg_two_of_patM2Z {f : ℤ → Bool} {i : ℤ}
    (h : patM2Z f i = true) : hasSwitchZ f (i - 2) := by
  rw [patM2Z_at] at h; rcases h with h | h | h | h | h | h | h | h
  · rcases h with ⟨_, hm3, hm2, hm1, _⟩; exact hasSwitchZ_neg_two_of_ne_10 hm2 hm1 fun hb ↦
      Bool.false_ne_true ((isBoxZ_0 (j := i - 3) hb (by omega)).symm.trans hm3)
  · rcases h with ⟨hm4, _, hm2, hm1, _⟩; exact hasSwitchZ_neg_two_of_ne_10 hm2 hm1 fun hb ↦
      Bool.false_ne_true (hm4.symm.trans (isBoxZ_m1 (j := i - 4) hb (by omega)))
  · rcases h with ⟨_, _, hm2, hm1, h0, h1, h2⟩; exact hasSwitchZ_neg_two_box hm2 hm1 h0 h1 h2
  · rcases h with ⟨_, _, hm2, hm1, h0, h1, h2⟩; exact hasSwitchZ_neg_two_box hm2 hm1 h0 h1 h2
  · rcases h with ⟨_, _, hm3, hm2, hm1, _, h1, _, _⟩
    exact hasSwitchZ_neg_two_of_010_and_1 hm3 hm2 hm1 h1
  · rcases h with ⟨_, _, _, _, hm2, hm1, h0, h1, h2⟩
    exact hasSwitchZ_neg_two_box hm2 hm1 h0 h1 h2
  · rcases h with ⟨_, _, _, _, _, hm2, hm1, h0, h1, h2⟩
    exact hasSwitchZ_neg_two_box hm2 hm1 h0 h1 h2
  · rcases h with ⟨_, _, hm3, hm2, hm1, _, h1⟩
    exact hasSwitchZ_neg_two_of_010_and_1 hm3 hm2 hm1 h1

private theorem hasSwitchZ_neg_one_of_patM1Z {f : ℤ → Bool} {i : ℤ}
    (h : patM1Z f i = true) : hasSwitchZ f (i - 1) := by
  rw [patM1Z_at] at h; rcases h with h | h
  · rcases h with ⟨_, _, hm2, hm1, h0, h1, _⟩
    refine hasSwitchZ_of_ne_of_not_inBox (by rw [show i - 1 + 1 = i by omega]; simp [hm1, h0]) ?_ ?_
    · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := i - 2) hb (by omega)).symm.trans hm2)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_2 (j := i + 1) hb (by omega)).symm.trans h1)
  · rcases h with ⟨_, hm1, h0, _, h2, _⟩
    refine hasSwitchZ_of_ne_of_not_inBox (by rw [show i - 1 + 1 = i by omega]; simp [hm1, h0]) ?_ ?_
    · intro hb; exact Bool.false_ne_true ((isBoxZ_2 (j := i) hb (by omega)).symm.trans h0)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_3 (j := i + 2) hb (by omega)).symm.trans h2)

private theorem bfoZ_at1 {f : ℤ → Bool} {i : ℤ} (h : at1 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at2 {f : ℤ → Bool} {i : ℤ} (h : at2 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at3 {f : ℤ → Bool} {i : ℤ} (h : at3 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at4 {f : ℤ → Bool} {i : ℤ} (h : at4 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at5 {f : ℤ → Bool} {i : ℤ} (h : at5 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at6 {f : ℤ → Bool} {i : ℤ} (h : at6 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at7 {f : ℤ → Bool} {i : ℤ} (h : at7 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at8 {f : ℤ → Bool} {i : ℤ} (h : at8 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at9 {f : ℤ → Bool} {i : ℤ} (h : at9 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at10 {f : ℤ → Bool} {i : ℤ}
    (h : at10 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at11 {f : ℤ → Bool} {i : ℤ}
    (h : at11 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]
private theorem bfoZ_at12 {f : ℤ → Bool} {i : ℤ}
    (h : at12 (Dynamics.twoSidedWindow 4 f i) = true) :
    bfoZ f i = !f i := by apply bfoZ_eq_not_of_flip; rw [bfoFlip_def]; simp [h]

private theorem bfoZ_zero_eq_self {f : ℤ → Bool}
    (hm2 : patM2Z f 0 = false) (hm1 : patM1Z f 0 = false)
    (hs : hasSwitchZ (bfoZ f) 0) : bfoZ f 0 = f 0 := by
  by_contra hne
  have hfl := (bfoZ_ne_iff f 0).mp hne
  have h0_val := bfoZ_eq_not_of_flip hfl
  have hsw_ne := hasSwitchZ_ne_succ hs
  rcases bfoFlip_eq_true_elim hfl with h | h | h | h | h | h | h | h | h | h | h | h
  · simp only [at1_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, h0v, h1v⟩
    have hb1 := bfoZ_at2 (f := f) (i := 1) (by simp [hm3, hm2v, hm1v, h0v, h1v])
    simp [h0_val, hb1, h0v, h1v] at hsw_ne
  · simp only [at2_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub] at h
    rcases h with ⟨⟨⟨hm4, hm3⟩, hm2v⟩, hm1v, h0v⟩
    exact absurd (show patM2Z f 0 = true by
      rw [patM2Z_at]; norm_num; exact Or.inl ⟨hm4, hm3, hm2v, hm1v, h0v⟩) (by simp [hm2])
  · simp only [at3_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, h0v, h1v⟩
    have hb1 := bfoZ_at4 (f := f) (i := 1) (by simp [hm3, hm2v, hm1v, h0v, h1v])
    simp [h0_val, hb1, h0v, h1v] at hsw_ne
  · simp only [at4_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub] at h
    rcases h with ⟨⟨⟨hm4, hm3⟩, hm2v⟩, hm1v, h0v⟩
    exact absurd (show patM2Z f 0 = true by
      rw [patM2Z_at]; norm_num; exact Or.inr (Or.inl ⟨hm4, hm3, hm2v, hm1v, h0v⟩)) (by simp [hm2])
  · simp only [at5_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm1v, h0v⟩, h1v⟩, h2v⟩
    have hb1 := bfoZ_at6 (f := f) (i := 1) (by simp [hm1v, h0v, h1v, h2v])
    simp [h0_val, hb1, h0v, h1v] at hsw_ne
  · simp only [at6_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm2v, hm1v⟩, h0v⟩, h1v⟩
    have hb1 : bfoZ f 1 = false := by
      refine bfoFlip_eq_false_of_zero h1v ?_ ?_ ?_ ?_ ?_ <;> simp [hm2v, hm1v, h0v, h1v]
    simp [h0_val, hb1, h0v] at hsw_ne
  · simp only [at7_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, ⟨h0v, h1v⟩, h2v⟩
    have hb1 : bfoZ f 1 = true := by
      refine bfoFlip_eq_false_of_one h1v ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [hm3, hm2v, hm1v, h0v, h1v, h2v]
    simp [h0_val, hb1, h0v] at hsw_ne
  · simp only [at8_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm2v, hm1v⟩, h0v⟩, ⟨h1v, h2v⟩, h3v⟩
    exact absurd (show patM1Z f 0 = true by
      rw [patM1Z_at]; norm_num; exact Or.inr ⟨hm2v, hm1v, h0v, h1v, h2v, h3v⟩) (by simp [hm1])
  · simp only [at9_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm1v, h0v⟩, h1v⟩, h2v, h3v⟩
    by_cases hat12 : at12 (Dynamics.twoSidedWindow 4 f 1) = true
    · have hb1 := bfoZ_at12 hat12; simp [h0_val, hb1, h0v, h1v] at hsw_ne
    · have hat12f := Bool.eq_false_iff.mpr hat12
      have hat11m1 : at11 (Dynamics.twoSidedWindow 4 f (-1)) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ by
          simp only [at11_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
          rcases ht with ⟨⟨⟨hm5, hm4⟩, hm3⟩, ⟨⟨hm2v, hm1v'⟩, h0v'⟩, h1v'⟩
          exact absurd (show patM2Z f 0 = true by
            rw [patM2Z_at]; norm_num
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hm5, hm4, hm3, hm2v, hm1v', h0v', h1v'⟩))))))) (by simp [hm2])
      have hbm1 : bfoZ f (-1) = true := by
        refine bfoFlip_eq_false_of_one hm1v ?_ ?_ ?_ ?_ ?_ hat11m1 ?_ <;>
          simp [hm1v, h0v, h1v, h2v, h3v]
      have hb1 : bfoZ f 1 = true := by
        refine bfoFlip_eq_false_of_one h1v ?_ ?_ ?_ ?_ ?_ ?_ hat12f <;>
          simp [hm1v, h0v, h1v, h2v, h3v]
      have hb2 : bfoZ f 2 = false := by
        refine bfoFlip_eq_false_of_zero h2v ?_ ?_ ?_ ?_ ?_ <;> simp [hm1v, h0v, h1v, h2v, h3v]
      have hb3 : bfoZ f 3 = false := by
        by_cases h4v : f 4 = false
        · have h3f := bfoZ_at10 (f := f) (i := 3) (by simp [hm1v, h0v, h1v, h2v, h3v, h4v])
          simp [h3f, h3v]
        · have h4t := Bool.eq_true_of_not_eq_false h4v
          have h5t : f 5 = true := by
            by_contra h5f
            exact hat12 (by simp [hm1v, h0v, h1v, h2v, h3v, h4t, Bool.eq_false_iff.mpr h5f])
          have h3f := bfoZ_at11 (f := f) (i := 3) (by simp [hm1v, h0v, h1v, h2v, h3v, h4t, h5t])
          simp [h3f, h3v]
      exact not_hasSwitchZ_of_isBoxZ ⟨hbm1, by simp [h0_val, h0v], hb1, hb2, hb3⟩ hs
  · simp only [at10_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm4, hm3⟩, hm2v⟩, ⟨hm1v, h0v⟩, h1v⟩
    have hb1 : bfoZ f 1 = false := by
      refine bfoFlip_eq_false_of_zero h1v ?_ ?_ ?_ ?_ ?_ <;> simp [hm3, hm2v, hm1v, h0v, h1v]
    simp [h0_val, hb1, h0v] at hsw_ne
  · simp only [at11_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm4, hm3⟩, hm2v⟩, ⟨⟨hm1v, h0v⟩, h1v⟩, h2v⟩
    exact absurd (show patM1Z f 0 = true by
      rw [patM1Z_at]; norm_num; exact Or.inl ⟨hm4, hm3, hm2v, hm1v, h0v, h1v, h2v⟩) (by simp [hm1])
  · simp only [at12_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true', zero_sub, zero_add] at h
    rcases h with ⟨⟨⟨hm2v, hm1v⟩, h0v⟩, ⟨⟨h1v, h2v⟩, h3v⟩, h4v⟩
    have hb1 : bfoZ f 1 = false := by
      refine bfoFlip_eq_false_of_zero h1v ?_ ?_ ?_ ?_ ?_ <;> simp [hm2v, hm1v, h0v, h1v, h2v]
    simp [h0_val, hb1, h0v] at hsw_ne

private theorem bfoZ_one_eq_self {f : ℤ → Bool}
    (h2 : pat2Z f 0 = false) (hm1 : patM1Z f 0 = false)
    (hs : hasSwitchZ (bfoZ f) 0) (hb0 : bfoZ f 0 = f 0) : bfoZ f 1 = f 1 := by
  by_contra hne
  have hfl := (bfoZ_ne_iff f 1).mp hne
  have h1_val := bfoZ_eq_not_of_flip hfl
  have hsw_ne := hasSwitchZ_ne_succ hs
  rcases bfoFlip_eq_true_elim hfl with h | h | h | h | h | h | h | h | h | h | h | h
  · simp only [at1_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm2v, hm1v⟩, h0v⟩, h1v, _⟩; norm_num at hm2v hm1v h0v
    simp [hb0, h1_val, h0v, h1v] at hsw_ne
  · simp only [at2_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, h0v, h1v⟩; norm_num at hm3 hm2v hm1v h0v
    have hc := bfoZ_at1 (f := f) (i := 0) (by simp [hm3, hm2v, hm1v, h0v, h1v])
    rw [hb0, h0v] at hc; contradiction
  · simp only [at3_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm2v, hm1v⟩, h0v⟩, h1v, _⟩; norm_num at hm2v hm1v h0v
    simp [hb0, h1_val, h0v, h1v] at hsw_ne
  · simp only [at4_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, h0v, h1v⟩; norm_num at hm3 hm2v hm1v h0v
    have hc := bfoZ_at3 (f := f) (i := 0) (by simp [hm3, hm2v, hm1v, h0v, h1v])
    rw [hb0, h0v] at hc; contradiction
  · simp only [at5_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨h0v, h1v⟩, _⟩, _⟩; norm_num at h0v; simp [hb0, h1_val, h0v, h1v] at hsw_ne
  · simp only [at6_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm1v, h0v⟩, h1v⟩, h2v⟩; norm_num at hm1v h0v h2v
    have hc := bfoZ_at5 (f := f) (i := 0) (by simp [hm1v, h0v, h1v, h2v])
    rw [hb0, h0v] at hc; contradiction
  · simp only [at7_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm2v, hm1v⟩, h0v⟩, ⟨h1v, h2v⟩, h3v⟩; norm_num at hm2v hm1v h0v h2v h3v
    exact absurd (show patM1Z f 0 = true by
      rw [patM1Z_at]; norm_num; exact Or.inr ⟨hm2v, hm1v, h0v, h1v, h2v, h3v⟩) (by simp [hm1])
  · simp only [at8_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm1v, h0v⟩, h1v⟩, _⟩; norm_num at hm1v h0v
    simp [hb0, h1_val, h0v, h1v] at hsw_ne
  · simp only [at9_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨h0v, h1v⟩, h2v⟩, h3v, h4v⟩; norm_num at h0v h2v h3v h4v
    exact absurd ((pat2Z_at f 0).mpr ⟨h0v, h1v, h2v, h3v, h4v⟩) (by simp [h2])
  · simp only [at10_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, ⟨h0v, h1v⟩, _⟩; norm_num at hm3 hm2v hm1v h0v
    simp [hb0, h1_val, h0v, h1v] at hsw_ne
  · simp only [at11_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm3, hm2v⟩, hm1v⟩, ⟨⟨h0v, h1v⟩, _⟩, _⟩; norm_num at hm3 hm2v hm1v h0v
    simp [hb0, h1_val, h0v, h1v] at hsw_ne
  · simp only [at12_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hm1v, h0v⟩, h1v⟩, ⟨⟨h2v, h3v⟩, _⟩, _⟩; norm_num at hm1v h0v h2v h3v
    have hc := bfoZ_at9 (f := f) (i := 0) (by simp [hm1v, h0v, h1v, h2v, h3v])
    rw [hb0, h0v] at hc; contradiction

private theorem hasSwitchZ_zero_of_originZero {f : ℤ → Bool}
    (h2 : pat2Z f 0 = false) (hm3 : patM3Z f 0 = false) (hm2 : patM2Z f 0 = false)
    (hm1 : patM1Z f 0 = false) (hs : hasSwitchZ (bfoZ f) 0) : hasSwitchZ f 0 := by
  have hb0 := bfoZ_zero_eq_self hm2 hm1 hs
  have hb1 := bfoZ_one_eq_self h2 hm1 hs hb0
  have hne : f 0 ≠ f 1 := by
    have hsne := hasSwitchZ_ne_succ hs; norm_num [hb0, hb1] at hsne; exact hsne
  have hnot_m1 : ¬ isBoxZ f (-1) := by
    rintro ⟨hm2v, hm1v, h0v, h1v, h2v⟩; norm_num at hm2v hm1v h0v h1v h2v
    have hat6m2 : at6 (Dynamics.twoSidedWindow 4 f (-2)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at6_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm4, hm3v⟩, hm2'⟩, hm1'⟩
        exact absurd (show patM2Z f 0 = true by
          rw [patM2Z_at]; norm_num
          exact Or.inr (Or.inr (Or.inl ⟨hm4, hm3v, hm2', hm1', h0v, h1v, h2v⟩))) (by simp [hm2])
    have hat8m2 : at8 (Dynamics.twoSidedWindow 4 f (-2)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at8_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm4, hm3v⟩, hm2'⟩, ⟨hm1', h0'⟩, h1'⟩
        exact absurd (show patM2Z f 0 = true by
          rw [patM2Z_at]; norm_num
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm4, hm3v, hm2', hm1', h0', h1', h2v⟩))))
          (by simp [hm2])
    have hat10m2 : at10 (Dynamics.twoSidedWindow 4 f (-2)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at10_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm6, hm5⟩, hm4⟩, ⟨hm3v, hm2'⟩, hm1'⟩
        exact absurd (show patM2Z f 0 = true by
          rw [patM2Z_at]; norm_num
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hm6, hm5, hm4, hm3v, hm2', hm1', h0v, h1v, h2v⟩)))))) (by simp [hm2])
    have hbm2 : bfoZ f (-2) = true := by
      refine bfoFlip_eq_false_of_one hm2v ?_ hat6m2 hat8m2 ?_ hat10m2 ?_ ?_ <;>
        simp [hm2v, hm1v, h0v, h1v, h2v]
    have hat7m1 : at7 (Dynamics.twoSidedWindow 4 f (-1)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at7_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm4, hm3v⟩, hm2'⟩, ⟨hm1', h0'⟩, h1'⟩
        exact absurd (show patM2Z f 0 = true by
          rw [patM2Z_at]; norm_num
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm4, hm3v, hm2', hm1', h0', h1', h2v⟩))))
          (by simp [hm2])
    have hbm1 : bfoZ f (-1) = false := by
      refine bfoFlip_eq_false_of_zero hm1v ?_ ?_ ?_ ?_ hat7m1 <;> simp [hm2v, hm1v, h0v]
    have hb2 : bfoZ f 2 = false := by
      refine bfoFlip_eq_false_of_zero h2v ?_ ?_ ?_ ?_ ?_ <;> simp [hm2v, hm1v, h0v, h1v, h2v]
    exact not_hasSwitchZ_of_isBoxZ_sub_one
      ⟨hbm2, hbm1, by simpa [hb0] using h0v, by simpa [hb1] using h1v, by simpa using hb2⟩ hs
  have hnot_0 : ¬ isBoxZ f 0 := by
    rintro ⟨hm1v, h0v, h1v, h2v, h3v⟩; norm_num at hm1v h0v h1v h2v h3v
    have hat6m1 : at6 (Dynamics.twoSidedWindow 4 f (-1)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at6_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm3v, hm2v⟩, hm1'⟩, h0'⟩
        exact absurd (show patM3Z f 0 = true by
          rw [patM3Z_at]; norm_num; exact Or.inl ⟨hm3v, hm2v, hm1', h0', h1v, h2v, h3v⟩)
          (by simp [hm3])
    have hat8m1 : at8 (Dynamics.twoSidedWindow 4 f (-1)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at8_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm3v, hm2v⟩, hm1'⟩, ⟨h0', h1'⟩, h2'⟩
        have hc := bfoZ_at7 (f := f) (i := 0) (by simp [hm3v, hm2v, hm1', h0', h1', h2'])
        rw [hb0, h0v] at hc; contradiction
    have hat10m1 : at10 (Dynamics.twoSidedWindow 4 f (-1)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at10_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨hm5, hm4⟩, hm3v⟩, ⟨hm2v, hm1'⟩, h0'⟩
        exact absurd (show patM2Z f 0 = true by
          rw [patM2Z_at]; norm_num
          exact Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hm5, hm4, hm3v, hm2v, hm1', h0', h1v, h2v, h3v⟩))))) (by simp [hm2])
    have hat9m1 : at9 (Dynamics.twoSidedWindow 4 f (-1)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [at9_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
        rcases ht with ⟨⟨⟨_, _⟩, h0'⟩, _, _⟩; exact absurd h0' (by simp [h0v])
    have hbm1 : bfoZ f (-1) = true := by
      refine bfoFlip_eq_false_of_one hm1v ?_ hat6m1 hat8m1 hat9m1 hat10m1 ?_ ?_ <;>
        simp [hm1v, h0v, h1v, h2v, h3v]
    have hb2 : bfoZ f 2 = false := by
      refine bfoFlip_eq_false_of_zero h2v ?_ ?_ ?_ ?_ ?_ <;> simp [hm1v, h0v, h1v, h2v, h3v]
    have hb3 : bfoZ f 3 = false := by
      refine bfoFlip_eq_false_of_zero h3v ?_ ?_ ?_ ?_ ?_ <;> simp [hm1v, h0v, h1v, h2v, h3v]
    exact not_hasSwitchZ_of_isBoxZ
      ⟨hbm1, by simpa [hb0] using h0v, by simpa [hb1] using h1v, hb2, hb3⟩ hs
  exact hasSwitchZ_of_ne_of_not_inBox hne hnot_m1 hnot_0

private theorem hasSwitchZ_originZ {f : ℤ → Bool} (hs : hasSwitchZ (bfoZ f) 0) :
    hasSwitchZ f (originZ f 0) := by
  rw [originZ]
  split_ifs with h2 hm3 hm2 hm1
  · exact hasSwitchZ_two_of_pat2Z h2
  · exact hasSwitchZ_neg_three_of_patM3Z hm3
  · exact hasSwitchZ_neg_two_of_patM2Z hm2
  · exact hasSwitchZ_neg_one_of_patM1Z hm1
  · exact hasSwitchZ_zero_of_originZero (Bool.eq_false_iff.mpr h2)
      (Bool.eq_false_iff.mpr hm3) (Bool.eq_false_iff.mpr hm2) (Bool.eq_false_iff.mpr hm1) hs

private def transZ (f : ℤ → Bool) (k : ℤ) (t : ℤ) : Bool := f (k + t)

private theorem bfoZ_transZ (f : ℤ → Bool) (k t : ℤ) :
    bfoZ (transZ f k) t = bfoZ f (k + t) := by
  simp only [bfoZ_apply]; congr 1; funext j
  simp only [Dynamics.twoSidedWindow_apply, transZ]; congr 1; omega

private theorem isBoxZ_transZ (f : ℤ → Bool) (k t : ℤ) :
    isBoxZ (transZ f k) t ↔ isBoxZ f (k + t) := by
  simp only [isBoxZ, transZ]
  have ha : k + (t - 1) = k + t - 1 := by omega
  have hb : k + (t + 1) = k + t + 1 := by omega
  have hc : k + (t + 2) = k + t + 2 := by omega
  have hd : k + (t + 3) = k + t + 3 := by omega
  rw [ha, hb, hc, hd]

private theorem hasSwitchZ_transZ (f : ℤ → Bool) (k t : ℤ) :
    hasSwitchZ (transZ f k) t ↔ hasSwitchZ f (k + t) := by
  simp only [hasSwitchZ, hasBSwitchZ, hasRSwitchZ, inBoxZ]
  have h1 : k + (t + 1) = k + t + 1 := by omega
  have h2 : k + (t - 1) = k + t - 1 := by omega
  have h3 : k + (t + 1 - 1) = k + t := by omega
  simp only [isBoxZ_transZ, transZ, h1, h2, h3]
  have h4 : k + t + 1 - 1 = k + t := by omega
  rw [h4]

private theorem hasSwitchZ_bfoZ_transZ (f : ℤ → Bool) (k : ℤ) :
    hasSwitchZ (bfoZ (transZ f k)) 0 ↔ hasSwitchZ (bfoZ f) k := by
  have hb : bfoZ (transZ f k) = transZ (bfoZ f) k := funext (bfoZ_transZ f k)
  rw [hb, hasSwitchZ_transZ, add_zero]

private theorem hasPatZ_transZ (f : ℤ → Bool) (k t : ℤ) (l : List Bool) :
    hasPatZ (transZ f k) t l = hasPatZ f (k + t) l := by
  rw [hasPatZ, hasPatZ]; congr 1; funext ⟨b, j⟩; simp only [transZ, add_assoc]

private theorem originZ_transZ (f : ℤ → Bool) (k : ℤ) :
    originZ (transZ f k) 0 = originZ f k := by
  simp only [originZ, pat2Z, patM3Z, patM2Z, patM1Z, hasPatZ_transZ]
  have h2 : k + (0 - 2) = k - 2 := by omega
  have h3 : k + (0 - 3) = k - 3 := by omega
  have h4 : k + (0 - 4) = k - 4 := by omega
  have h5 : k + (0 - 5) = k - 5 := by omega
  have h6 : k + (0 - 6) = k - 6 := by omega
  have h7 : k + (0 - 7) = k - 7 := by omega
  rw [h2, h3, h4, h5, h6, h7, add_zero]
  simp only [Bool.or_eq_true]

private theorem pat_transZ_eq (f : ℤ → Bool) (k : ℤ) :
    pat2Z (transZ f k) 0 = pat2Z f k ∧ patM3Z (transZ f k) 0 = patM3Z f k ∧
      patM2Z (transZ f k) 0 = patM2Z f k ∧ patM1Z (transZ f k) 0 = patM1Z f k := by
  simp only [pat2Z, patM3Z, patM2Z, patM1Z, hasPatZ_transZ]
  have h2 : k + (0 - 2) = k - 2 := by omega
  have h3 : k + (0 - 3) = k - 3 := by omega
  have h4 : k + (0 - 4) = k - 4 := by omega
  have h5 : k + (0 - 5) = k - 5 := by omega
  have h6 : k + (0 - 6) = k - 6 := by omega
  have h7 : k + (0 - 7) = k - 7 := by omega
  rw [h2, h3, h4, h5, h6, h7, add_zero]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem pair_neg2_neg3 {f : ℤ → Bool}
    (h1 : patM2Z f 0 = true) (h2 : patM3Z f 1 = true) : False := by
  rw [patM3Z_at] at h2; norm_num at h2
  have ⟨hm1, h0, h1v⟩ : f (-1) = true ∧ f 0 = true ∧ f 1 = false := by
    rcases h2 with ⟨_, hm1, h0, h1v, _, _, _⟩ | ⟨_, _, _, _, hm1, h0, h1v, _, _, _⟩ <;>
      exact ⟨hm1, h0, h1v⟩
  rw [patM2Z_at] at h1; norm_num at h1
  rcases h1 with ⟨_, _, _, hm1', h0'⟩ | ⟨_, _, _, hm1', h0'⟩ |
      ⟨_, _, _, hm1', h0', _⟩ | ⟨_, _, _, hm1', h0', _⟩ |
      ⟨_, _, _, _, hm1', h0', _⟩ | ⟨_, _, _, _, _, hm1', h0', _⟩ |
      ⟨_, _, _, _, _, _, hm1', h0', _⟩ | ⟨_, _, _, _, _, _, h1'⟩ <;> simp_all

private theorem pair_neg1_neg3 {f : ℤ → Bool}
    (h1 : patM1Z f 0 = true) (h2 : patM3Z f 2 = true) : False := by
  rw [patM3Z_at] at h2; norm_num at h2
  have ⟨h1v, h2v⟩ : f 1 = true ∧ f 2 = false := by
    rcases h2 with ⟨_, _, h1v, h2v, _, _, _⟩ | ⟨_, _, _, _, _, h1v, h2v, _, _, _⟩ <;>
      exact ⟨h1v, h2v⟩
  rw [patM1Z_at] at h1; norm_num at h1
  rcases h1 with h | h <;> simp_all

private theorem pair_neg1_neg2 {f : ℤ → Bool}
    (h20 : pat2Z f 0 = false) (h10 : patM1Z f 0 = true)
    (h21 : pat2Z f 1 = false) (hm21 : patM2Z f 1 = true)
    (hs2 : hasSwitchZ (bfoZ f) 1) : False := by
  rw [patM1Z_at] at h10; norm_num at h10; rw [patM2Z_at] at hm21; norm_num at hm21
  rcases h10 with h | h
  · rcases h with ⟨_, _, _, hm1, h0, h1, h2⟩
    have hat9_1 : at9 (Dynamics.twoSidedWindow 4 f 1) = false := Bool.eq_false_iff.mpr fun ht ↦ by
      simp only [at9_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
      rcases ht with ⟨_, h3v, h4v⟩; exact absurd ((pat2Z_at f 0).mpr ⟨h0, h1, h2, h3v, h4v⟩)
        (by simp [h20])
    have hb1 : bfoZ f 1 = true := by
      refine bfoFlip_eq_false_of_one h1 ?_ ?_ ?_ hat9_1 ?_ ?_ ?_ <;> simp [hm1, h0, h1, h2]
    have hat9_2 : at9 (Dynamics.twoSidedWindow 4 f 2) = false := Bool.eq_false_iff.mpr fun ht ↦ by
      simp only [at9_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
      rcases ht with ⟨⟨_, h3v⟩, h4v, h5v⟩; exact absurd ((pat2Z_at f 1).mpr
        ⟨h1, h2, h3v, h4v, h5v⟩) (by simp [h21])
    have hat12_2 : at12 (Dynamics.twoSidedWindow 4 f 2) = false := Bool.eq_false_iff.mpr fun ht ↦ by
      simp only [at12_twoSidedWindow, Bool.and_eq_true, Bool.not_eq_true'] at ht; norm_num at ht
      rcases ht with ⟨_, ⟨⟨h3v, h4v⟩, _⟩, _⟩; exact absurd ((pat2Z_at f 0).mpr
        ⟨h0, h1, h2, h3v, h4v⟩) (by simp [h20])
    have hb2 : bfoZ f 2 = true := by
      refine bfoFlip_eq_false_of_one h2 ?_ ?_ ?_ hat9_2 ?_ ?_ hat12_2 <;> simp [h0, h1, h2]
    have hsne := hasSwitchZ_ne_succ hs2; norm_num [hb1, hb2] at hsne
  · rcases h with ⟨hm2, hm1, h0, h1, h2, h3⟩
    rcases hm21 with h | h | h | h | h | h | h | h <;> simp_all

private theorem pair_zero_neg3 {f : ℤ → Bool}
    (h20 : pat2Z f 0 = false) (hm20 : patM2Z f 0 = false) (hm10 : patM1Z f 0 = false)
    (hm33 : patM3Z f 3 = true) (hs1 : hasSwitchZ (bfoZ f) 0) : False := by
  have hb0 := bfoZ_zero_eq_self hm20 hm10 hs1
  have hb1 := bfoZ_one_eq_self h20 hm10 hs1 hb0
  rw [patM3Z_at] at hm33; norm_num at hm33
  have ⟨h0v, h1v, h2v, h3v⟩ : f 0 = false ∧ f 1 = true ∧ f 2 = true ∧ f 3 = false := by
    rcases hm33 with ⟨h0v, h1v, h2v, h3v, _, _, _⟩ |
      ⟨_, _, _, h0v, h1v, h2v, h3v, _, _, _⟩ <;> exact ⟨h0v, h1v, h2v, h3v⟩
  have hc := bfoZ_at5 (f := f) (i := 1) (by simp [h0v, h1v, h2v, h3v])
  rw [hb1, h1v] at hc; contradiction

private theorem pair_zero_neg2 {f : ℤ → Bool}
    (h20 : pat2Z f 0 = false) (hm20 : patM2Z f 0 = false) (hm10 : patM1Z f 0 = false)
    (hm22 : patM2Z f 2 = true) (hs1 : hasSwitchZ (bfoZ f) 0) : False := by
  have hb0 := bfoZ_zero_eq_self hm20 hm10 hs1
  have hb1 := bfoZ_one_eq_self h20 hm10 hs1 hb0
  rw [patM2Z_at] at hm22; norm_num at hm22
  rcases hm22 with h | h | h | h | h | h | h | h
  · rcases h with ⟨hm2v, hm1v, h0v, h1v, h2v⟩
    have hc := bfoZ_at1 (f := f) (i := 1) (by simp [hm2v, hm1v, h0v, h1v, h2v])
    rw [hb1, h1v] at hc; contradiction
  · rcases h with ⟨hm2v, hm1v, h0v, h1v, h2v⟩
    have hc := bfoZ_at3 (f := f) (i := 1) (by simp [hm2v, hm1v, h0v, h1v, h2v])
    rw [hb1, h1v] at hc; contradiction
  · rcases h with ⟨hm2v, hm1v, h0v, h1v, _, _, _⟩
    have hc := bfoZ_at6 (f := f) (i := 0) (by simp [hm2v, hm1v, h0v, h1v])
    rw [hb0, h0v] at hc; contradiction
  · rcases h with ⟨hm2v, hm1v, h0v, h1v, h2v, h3v, _⟩
    exact absurd (show patM1Z f 0 = true by
      rw [patM1Z_at]; norm_num; exact Or.inr ⟨hm2v, hm1v, h0v, h1v, h2v, h3v⟩) (by simp [hm10])
  · rcases h with ⟨hm3v, hm2v, hm1v, h0v, h1v, h2v, _, _, _⟩
    have hc := bfoZ_at10 (f := f) (i := 1) (by simp [hm3v, hm2v, hm1v, h0v, h1v, h2v])
    rw [hb1, h1v] at hc; contradiction
  · rcases h with ⟨hm4v, hm3v, hm2v, hm1v, h0v, h1v, _, _, _⟩
    have hc := bfoZ_at10 (f := f) (i := 0) (by simp [hm4v, hm3v, hm2v, hm1v, h0v, h1v])
    rw [hb0, h0v] at hc; contradiction
  · rcases h with ⟨_, _, _, hm2v, hm1v, h0v, h1v, _, _, _⟩
    have hc := bfoZ_at6 (f := f) (i := 0) (by simp [hm2v, hm1v, h0v, h1v])
    rw [hb0, h0v] at hc; contradiction
  · rcases h with ⟨hm3v, hm2v, hm1v, h0v, h1v, h2v, h3v⟩
    have hc := bfoZ_at11 (f := f) (i := 1) (by simp [hm3v, hm2v, hm1v, h0v, h1v, h2v, h3v])
    rw [hb1, h1v] at hc; contradiction

private theorem pair_zero_neg1 {f : ℤ → Bool}
    (h20 : pat2Z f 0 = false) (hm20 : patM2Z f 0 = false) (hm10 : patM1Z f 0 = false)
    (hm11 : patM1Z f 1 = true) (hs1 : hasSwitchZ (bfoZ f) 0) : False := by
  have hb0 := bfoZ_zero_eq_self hm20 hm10 hs1
  have hb1 := bfoZ_one_eq_self h20 hm10 hs1 hb0
  rw [patM1Z_at] at hm11; norm_num at hm11
  rcases hm11 with h | h
  · rcases h with ⟨hm3v, hm2v, hm1v, h0v, h1v, h2v, h3v⟩
    have hc := bfoZ_at11 (f := f) (i := 1) (by simp [hm3v, hm2v, hm1v, h0v, h1v, h2v, h3v])
    rw [hb1, h1v] at hc; contradiction
  · rcases h with ⟨hm1v, h0v, h1v, h2v, h3v, h4v⟩
    have hc := bfoZ_at8 (f := f) (i := 1) (by simp [hm1v, h0v, h1v, h2v, h3v, h4v])
    rw [hb1, h1v] at hc; contradiction

private theorem pair_two_neg3 {f : ℤ → Bool} (h20 : pat2Z f 0 = true) (hm35 : patM3Z f 5 = true) :
    False := by
  rw [pat2Z_at] at h20; rw [patM3Z_at] at hm35; norm_num at h20 hm35
  rcases h20 with ⟨_, _, h2v, _, _⟩
  rcases hm35 with ⟨h2f, _⟩ | ⟨_, _, _, h2f, _⟩ <;> simp [h2v] at h2f

private theorem pair_two_neg2 {f : ℤ → Bool} (h20 : pat2Z f 0 = true) (hm24 : patM2Z f 4 = true) :
    False := by
  rw [pat2Z_at] at h20; rw [patM2Z_at] at hm24; norm_num at h20 hm24
  rcases h20 with ⟨h0, h1, h2, h3, h4⟩
  rcases hm24 with h | h | h | h | h | h | h | h <;> simp_all

private theorem pair_two_neg1 {f : ℤ → Bool} (h20 : pat2Z f 0 = true) (hm13 : patM1Z f 3 = true) :
    False := by
  rw [pat2Z_at] at h20; rw [patM1Z_at] at hm13; norm_num at h20 hm13
  rcases h20 with ⟨_, h1, h2, _, _⟩; rcases hm13 with h | h <;> simp_all

private theorem pair_two_zero {f : ℤ → Bool}
    (h20 : pat2Z f 0 = true) (h22 : pat2Z f 2 = false)
    (hm22 : patM2Z f 2 = false) (hm12 : patM1Z f 2 = false)
    (hs1 : hasSwitchZ (bfoZ f) 0) (hs2 : hasSwitchZ (bfoZ f) 2) : False := by
  have h2' : patM2Z (transZ f 2) 0 = false := by rw [(pat_transZ_eq f 2).2.2.1]; exact hm22
  have h1' : patM1Z (transZ f 2) 0 = false := by rw [(pat_transZ_eq f 2).2.2.2]; exact hm12
  have h20' : pat2Z (transZ f 2) 0 = false := by rw [(pat_transZ_eq f 2).1]; exact h22
  have hs' : hasSwitchZ (bfoZ (transZ f 2)) 0 := (hasSwitchZ_bfoZ_transZ f 2).mpr hs2
  have hb2 : bfoZ f 2 = f 2 := by simpa [bfoZ_transZ, transZ] using bfoZ_zero_eq_self h2' h1' hs'
  have hb3 : bfoZ f 3 = f 3 := by
    simpa [bfoZ_transZ, transZ] using
      bfoZ_one_eq_self h20' h1' hs' (bfoZ_zero_eq_self h2' h1' hs')
  rw [pat2Z_at] at h20; norm_num at h20; rcases h20 with ⟨h0v, h1v, h2v, h3v, h4v⟩
  have hb1 := bfoZ_at9 (f := f) (i := 1) (by simp [h0v, h1v, h2v, h3v, h4v]); rw [h1v] at hb1
  have hb0 : bfoZ f 0 = true := by
    have hsne1 := hasSwitchZ_ne_succ hs1; norm_num [hb1] at hsne1; exact hsne1
  have hb4 : bfoZ f 4 = false := by
    by_cases h5v : f 5 = false
    · have h4f := bfoZ_at10 (f := f) (i := 4) (by simp [h0v, h1v, h2v, h3v, h4v, h5v])
      simp [h4f, h4v]
    · have h5t := Bool.eq_true_of_not_eq_false h5v
      have h6t : f 6 = true := by
        by_contra h6f
        have h2f := bfoZ_at12 (f := f) (i := 2)
          (by simp [h0v, h1v, h2v, h3v, h4v, h5t, Bool.eq_false_iff.mpr h6f])
        rw [hb2, h2v] at h2f; contradiction
      have h4f := bfoZ_at11 (f := f) (i := 4) (by simp [h0v, h1v, h2v, h3v, h4v, h5t, h6t])
      simp [h4f, h4v]
  have hbox1 : isBoxZ (bfoZ f) 1 :=
    ⟨by simpa using hb0, hb1, by simpa [hb2] using h2v,
      by simpa [hb3] using h3v, by simpa using hb4⟩
  exact not_hasSwitchZ_of_isBoxZ_sub_one (by simpa using hbox1) hs2

private theorem originZ_eq_cases {f : ℤ → Bool} {i d : ℤ} (h : originZ f i = d) :
    (d = 2 ∧ pat2Z f i = true) ∨
    (d = -3 ∧ pat2Z f i = false ∧ patM3Z f i = true) ∨
    (d = -2 ∧ pat2Z f i = false ∧ patM3Z f i = false ∧ patM2Z f i = true) ∨
    (d = -1 ∧ pat2Z f i = false ∧ patM3Z f i = false ∧ patM2Z f i = false ∧
      patM1Z f i = true) ∨
    (d = 0 ∧ pat2Z f i = false ∧ patM3Z f i = false ∧ patM2Z f i = false ∧
      patM1Z f i = false) := by
  rw [originZ] at h; split_ifs at h with h2 hm3 hm2 hm1
  · exact Or.inl ⟨h.symm, h2⟩
  · exact Or.inr (Or.inl ⟨h.symm, Bool.eq_false_iff.mpr h2, hm3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.symm, Bool.eq_false_iff.mpr h2,
      Bool.eq_false_iff.mpr hm3, hm2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.symm, Bool.eq_false_iff.mpr h2,
      Bool.eq_false_iff.mpr hm3, Bool.eq_false_iff.mpr hm2, hm1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.symm, Bool.eq_false_iff.mpr h2,
      Bool.eq_false_iff.mpr hm3, Bool.eq_false_iff.mpr hm2, Bool.eq_false_iff.mpr hm1⟩)))

private theorem not_originZ_pair {f : ℤ → Bool} {d₁ d₂ : ℤ} (hpos : 1 ≤ d₁ - d₂)
    (ho₁ : originZ f 0 = d₁) (ho₂ : originZ f (d₁ - d₂) = d₂)
    (hs₁ : hasSwitchZ (bfoZ f) 0) (hs₂ : hasSwitchZ (bfoZ f) (d₁ - d₂)) : False := by
  rcases originZ_eq_cases ho₁ with
      ⟨rfl, h1⟩ | ⟨rfl, _, h1⟩ | ⟨rfl, _, _, h1⟩ | ⟨rfl, h20, _, _, h1⟩ |
      ⟨rfl, h20, _, hm20, hm10⟩ <;>
    rcases originZ_eq_cases ho₂ with
      ⟨rfl, h2⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, h2k, _, h2⟩ | ⟨rfl, _, _, _, h2⟩ |
      ⟨rfl, h2k, _, hm2k, hm1k⟩
  all_goals try omega
  · exact pair_two_neg3 h1 (by simpa using h2)
  · exact pair_two_neg2 h1 (by simpa using h2)
  · exact pair_two_neg1 h1 (by simpa using h2)
  · exact pair_two_zero h1 (by simpa using h2k) (by simpa using hm2k) (by simpa using hm1k)
      hs₁ (by simpa using hs₂)
  · exact pair_neg2_neg3 h1 (by simpa using h2)
  · exact pair_neg1_neg3 h1 (by simpa using h2)
  · exact pair_neg1_neg2 h20 h1 (by simpa using h2k) (by simpa using h2) (by simpa using hs₂)
  · exact pair_zero_neg3 h20 hm20 hm10 (by simpa using h2) hs₁
  · exact pair_zero_neg2 h20 hm20 hm10 (by simpa using h2) hs₁
  · exact pair_zero_neg1 h20 hm20 hm10 (by simpa using h2) hs₁

private theorem not_hit_Z_aux {n : ℕ} (x : Config n) (p : ZMod n) (d : ℤ)
    (hk2 : pat2Z (shiftZ x p) (d - 2) = true → ¬ hasSwitchZ (bfoZ (shiftZ x p)) (d - 2))
    (hkm3 : pat2Z (shiftZ x p) (d + 3) = false → patM3Z (shiftZ x p) (d + 3) = true →
      ¬ hasSwitchZ (bfoZ (shiftZ x p)) (d + 3))
    (hkm2 : pat2Z (shiftZ x p) (d + 2) = false → patM3Z (shiftZ x p) (d + 2) = false →
      patM2Z (shiftZ x p) (d + 2) = true → ¬ hasSwitchZ (bfoZ (shiftZ x p)) (d + 2))
    (hkm1 : pat2Z (shiftZ x p) (d + 1) = false → patM3Z (shiftZ x p) (d + 1) = false →
      patM2Z (shiftZ x p) (d + 1) = false → patM1Z (shiftZ x p) (d + 1) = true →
      ¬ hasSwitchZ (bfoZ (shiftZ x p)) (d + 1))
    (hk0 : bfoZ (shiftZ x p) d = shiftZ x p d →
      bfoZ (shiftZ x p) (d + 1) = shiftZ x p (d + 1) →
      ¬ hasSwitchZ (bfoZ (shiftZ x p)) d)
    (i : ZMod n) (hi : HasSwitch (bfoRule x) i)
    (heq : switchOrigin x i = p + (d : ZMod n)) : False := by
  obtain ⟨k, hkeq⟩ : ∃ k : ℤ, originZ (shiftZ x i) 0 = k := ⟨_, rfl⟩
  have hid : switchOrigin x i = i + (k : ZMod n) := by
    rw [switchOrigin_apply, ← add_zero i]
    simpa [← hkeq] using congrArg (i + ·) (originOffset_shiftZ x i 0)
  have hik : i = p + ((d - k : ℤ) : ZMod n) := by
    calc i = i + (k : ZMod n) - (k : ZMod n) := by ring
      _ = p + (d : ZMod n) - (k : ZMod n) := by rw [← hid, heq]
      _ = p + ((d - k : ℤ) : ZMod n) := by push_cast; ring
  have hsh : shiftZ x i = transZ (shiftZ x p) (d - k) := by
    funext t; simp only [shiftZ, transZ, hik, Int.cast_add, add_assoc]
  have ho : originZ (shiftZ x p) (d - k) = k := by
    rw [← originZ_transZ (shiftZ x p) (d - k), ← hsh, hkeq]
  have hsw : hasSwitchZ (bfoZ (shiftZ x p)) (d - k) := by
    have hzi := (hasSwitch_bfoRule_shiftZ x i 0).mp (by simpa using hi)
    rwa [hsh, hasSwitchZ_bfoZ_transZ] at hzi
  rcases originZ_eq_cases ho with
      ⟨rfl, h2⟩ | ⟨rfl, h2, hm3⟩ | ⟨rfl, h2, hm3, hm2⟩ |
      ⟨rfl, h2, hm3, hm2, hm1⟩ | ⟨rfl, h2, _, hm2, hm1⟩
  · exact hk2 h2 hsw
  · exact hkm3 (by simpa using h2) (by simpa using hm3) (by simpa using hsw)
  · exact hkm2 (by simpa using h2) (by simpa using hm3) (by simpa using hm2) (by simpa using hsw)
  · exact hkm1 (by simpa using h2) (by simpa using hm3) (by simpa using hm2)
      (by simpa using hm1) (by simpa using hsw)
  · simp only [sub_zero] at h2 hm2 hm1 hsw
    have h2' : pat2Z (transZ (shiftZ x p) d) 0 = false := by
      rw [(pat_transZ_eq (shiftZ x p) d).1]; exact h2
    have hm2' : patM2Z (transZ (shiftZ x p) d) 0 = false := by
      rw [(pat_transZ_eq (shiftZ x p) d).2.2.1]; exact hm2
    have hm1' : patM1Z (transZ (shiftZ x p) d) 0 = false := by
      rw [(pat_transZ_eq (shiftZ x p) d).2.2.2]; exact hm1
    have hs' := (hasSwitchZ_bfoZ_transZ (shiftZ x p) d).mpr hsw
    have hb0 : bfoZ (shiftZ x p) d = shiftZ x p d := by
      simpa [bfoZ_transZ, transZ] using bfoZ_zero_eq_self hm2' hm1' hs'
    have hb1 : bfoZ (shiftZ x p) (d + 1) = shiftZ x p (d + 1) := by
      simpa [bfoZ_transZ, transZ] using
        bfoZ_one_eq_self h2' hm1' hs' (bfoZ_zero_eq_self hm2' hm1' hs')
    exact hk0 hb0 hb1 hsw

end LocalTwoSided

/-- Every switch of `bfoRule x` is mapped by `switchOrigin x` to an existing switch of `x`. -/
theorem hasSwitch_switchOrigin_of_hasSwitch {n : ℕ} (x : Config n) (i : ZMod n)
    (h : HasSwitch (bfoRule x) i) : HasSwitch x (switchOrigin x i) := by
  have hi : i = i + ((0 : ℤ) : ZMod n) := by simp
  rw [hi, hasSwitch_bfoRule_shiftZ] at h
  have hsw := hasSwitchZ_originZ h
  rw [switchOrigin_apply]; nth_rw 2 [hi]; rw [originOffset_shiftZ]
  rw [← add_zero i, hi, ← hasSwitch_shiftZ] at hsw; simpa using hsw

/-- `switchOrigin x` is injective on the set of switches of `bfoRule x`. -/
theorem injOn_switchOrigin {n : ℕ} (x : Config n) :
    Set.InjOn (switchOrigin x) {i : ZMod n | HasSwitch (bfoRule x) i} := by
  intro i₁ hi₁ i₂ hi₂ heq
  change HasSwitch (bfoRule x) i₁ at hi₁; change HasSwitch (bfoRule x) i₂ at hi₂
  let d₁ : ℤ := originZ (shiftZ x i₁) 0; let d₂ : ℤ := originZ (shiftZ x i₂) 0
  have hid₁ : switchOrigin x i₁ = i₁ + (d₁ : ZMod n) := by
    rw [switchOrigin_apply, ← add_zero i₁]
    simpa [d₁] using congrArg (i₁ + ·) (originOffset_shiftZ x i₁ 0)
  have hid₂ : switchOrigin x i₂ = i₂ + (d₂ : ZMod n) := by
    rw [switchOrigin_apply, ← add_zero i₂]
    simpa [d₂] using congrArg (i₂ + ·) (originOffset_shiftZ x i₂ 0)
  by_cases hdeq : d₁ = d₂
  · rw [hid₁, hid₂, hdeq] at heq; exact add_right_cancel heq
  · have haux : ∀ (a b : ZMod n) (da db : ℤ),
        da = originZ (shiftZ x a) 0 → db = originZ (shiftZ x b) 0 →
        1 ≤ da - db → a + (da : ZMod n) = b + (db : ZMod n) →
        HasSwitch (bfoRule x) a → HasSwitch (bfoRule x) b → False := by
      intro a b da db hda hdb hpos hab ha hb
      have hba : b = a + ((da - db : ℤ) : ZMod n) := by
        calc b = b + (db : ZMod n) - (db : ZMod n) := by ring
          _ = a + (da : ZMod n) - (db : ZMod n) := by rw [hab]
          _ = a + ((da - db : ℤ) : ZMod n) := by push_cast; ring
      have hsh : shiftZ x b = transZ (shiftZ x a) (da - db) := by
        funext t; simp only [shiftZ, transZ, hba, Int.cast_add, add_assoc]
      have ho₁ : originZ (shiftZ x a) 0 = da := hda.symm
      have ho₂ : originZ (shiftZ x a) (da - db) = db := by
        rw [← originZ_transZ (shiftZ x a) (da - db), ← hsh, ← hdb]
      have hs₁ := (hasSwitch_bfoRule_shiftZ x a 0).mp (by simpa using ha)
      have hs₂ : hasSwitchZ (bfoZ (shiftZ x a)) (da - db) := by
        have hzb := (hasSwitch_bfoRule_shiftZ x b 0).mp (by simpa using hb)
        rw [hsh, hasSwitchZ_bfoZ_transZ] at hzb; exact hzb
      exact not_originZ_pair hpos ho₁ ho₂ hs₁ hs₂
    rcases lt_or_gt_of_ne hdeq with hlt | hgt
    · exact False.elim (haux i₂ i₁ d₂ d₁ rfl rfl (by omega)
        (hid₂.symm.trans (heq.symm.trans hid₁)) hi₂ hi₁)
    · exact False.elim (haux i₁ i₂ d₁ d₂ rfl rfl (by omega)
        (hid₁.symm.trans (heq.trans hid₂)) hi₁ hi₂)

/-- Every switch of `bfoRule x` is traced back injectively to a switch of `x`, so
`switchCount (bfoRule x) ≤ switchCount x`. -/
theorem switchCount_bfoRule_le {n : ℕ} [NeZero n] (x : Config n) :
    switchCount (bfoRule x) ≤ switchCount x := by
  classical
  simp only [switchCount_def]
  refine Finset.card_le_card_of_injOn (switchOrigin x) ?_ ?_
  · intro i hi; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact hasSwitch_switchOrigin_of_hasSwitch x i hi
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi₁ hi₂
    exact injOn_switchOrigin x hi₁ hi₂ heq

/-- The switch count `switchCount ((bfoRule)^[t] x)` is monotonically non-increasing in `t`. -/
theorem switchCount_bfoRule_iterate_antitone {n : ℕ} [NeZero n] (x : Config n) :
    Antitone (fun t ↦ switchCount ((bfoRule)^[t] x)) := by
  intro a b hab; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab; dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    exact (switchCount_bfoRule_le ((bfoRule)^[a + k] x)).trans (ih (by omega))

private theorem switchCount_lt_of_missed {n : ℕ} [NeZero n] (x : Config n) (s : ZMod n)
    (hs : HasSwitch x s)
    (hmiss : ∀ i : ZMod n, HasSwitch (bfoRule x) i → switchOrigin x i ≠ s) :
    switchCount (bfoRule x) < switchCount x := by
  classical
  simp only [switchCount_def]
  refine lt_of_le_of_lt (Finset.card_le_card_of_injOn (switchOrigin x) ?_ ?_)
    (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    exact ⟨hmiss i hi, hasSwitch_switchOrigin_of_hasSwitch x i hi⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi₁ hi₂
    exact injOn_switchOrigin x hi₁ hi₂ heq

private theorem lem_t12_t34_aux {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n)
    (h13 : (x p = true ∧ x (p + 1) = true) ∨ (x p = false ∧ x (p + 1) = false))
    (h2 : x (p + 2) = true) (h3 : x (p + 3) = false) (h4 : x (p + 4) = false)
    (hy5 : bfoRule x (p + 5) = true) : switchCount (bfoRule x) < switchCount x := by
  have hf01 : (shiftZ x p 0 = true ∧ shiftZ x p 1 = true) ∨
      (shiftZ x p 0 = false ∧ shiftZ x p 1 = false) := by simpa [shiftZ] using h13
  have hf2 : shiftZ x p 2 = true := by simpa [shiftZ] using h2
  have hf3 : shiftZ x p 3 = false := by simpa [shiftZ] using h3
  have hf4 : shiftZ x p 4 = false := by simpa [shiftZ] using h4
  have hyf5 : bfoZ (shiftZ x p) 5 = true := by
    rw [show p + 5 = p + ((5 : ℤ) : ZMod n) by push_cast; ring, bfoRule_shiftZ] at hy5; exact hy5
  have hf5 : shiftZ x p 5 = true := by
    by_contra h5n; have h5f := Bool.eq_false_iff.mpr h5n
    have hb5 : bfoZ (shiftZ x p) 5 = false := by
      refine bfoFlip_eq_false_of_zero h5f ?_ ?_ ?_ ?_ ?_ <;>
        rcases hf01 with ⟨_, hf1⟩ | ⟨_, hf1⟩ <;> simp [hf1, hf2, hf3, hf4, h5f]
    rw [hyf5] at hb5; cases hb5
  have hsw4 : HasSwitch x (p + 4) := by
    refine (show p + 4 = p + ((4 : ℤ) : ZMod n) by push_cast; ring) ▸
      (hasSwitch_shiftZ x p 4).mpr (hasSwitchZ_of_ne_of_not_inBox (by simp [hf4, hf5]) ?_ ?_)
    · intro hb; exact Bool.false_ne_true ((hf4.symm.trans (isBoxZ_1 (j := 4) hb (by norm_num))))
    · intro hb; exact Bool.false_ne_true ((hf3.symm.trans (isBoxZ_m1 (j := 3) hb (by norm_num))))
  refine switchCount_lt_of_missed x (p + 4) hsw4 fun i hi heq ↦ ?_
  refine not_hit_Z_aux x p 4 ?_ ?_ ?_ ?_ ?_ i hi (by simpa using heq)
  · intro hp _; rw [pat2Z_at] at hp; norm_num at hp; simp [hf3] at hp
  · intro _ hm3 _; rw [patM3Z_at] at hm3; norm_num at hm3
    rcases hm3 with ⟨_, hf5', hf6', hf7', _⟩ | ⟨_, _, _, _, hf5', hf6', hf7', _⟩ <;>
      · have hc := bfoZ_at5 (f := shiftZ x p) (i := 5) (by simp [hf4, hf5', hf6', hf7'])
        rw [hyf5, hf5'] at hc; cases hc
  · intro _ _ hm2 _; rw [patM2Z_at] at hm2; norm_num at hm2
    rcases hf01 with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩ <;>
      rcases hm2 with h | h | h | h | h | h | h | h <;> simp_all
  · intro _ _ _ hm1 _; rw [patM1Z_at] at hm1; norm_num at hm1
    rcases hm1 with h | ⟨hf3', hf4', hf5', hf6', hf7', hf8'⟩
    · simp_all
    · have hc := bfoZ_at8 (f := shiftZ x p) (i := 5)
        (by simp [hf3', hf4', hf5', hf6', hf7', hf8'])
      rw [hyf5, hf5'] at hc; cases hc
  · intro hb4 _ _
    rcases hf01 with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩
    · have hc := bfoZ_at2 (f := shiftZ x p) (i := 4) (by simp [hf0, hf1, hf2, hf3, hf4])
      rw [hb4, hf4] at hc; cases hc
    · have hc := bfoZ_at4 (f := shiftZ x p) (i := 4) (by simp [hf0, hf1, hf2, hf3, hf4])
      rw [hb4, hf4] at hc; cases hc

/-- Local switch dynamics of `T₁,₂`: no new switches are produced, and if two blocks of `1`s
merge (`bfoRule x (p + 5) = true`), the switch count strictly decreases. -/
theorem lem_t1t2 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      ((HasD12 x p ∧ bfoRule x (p + 5) = true) → switchCount (bfoRule x) < switchCount x) :=
  ⟨switchCount_bfoRule_le x, fun ⟨⟨h0, h1, h2, h3, h4⟩, hy5⟩ ↦
    lem_t12_t34_aux x p (Or.inl ⟨h0, h1⟩) h2 h3 h4 hy5⟩

/-- Local switch dynamics of `T₃,₄`: no new switches are produced, and if two blocks of `1`s
merge (`bfoRule x (p + 5) = true`), the switch count strictly decreases. -/
theorem lem_t3t4 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      ((HasD34 x p ∧ bfoRule x (p + 5) = true) → switchCount (bfoRule x) < switchCount x) :=
  ⟨switchCount_bfoRule_le x, fun ⟨⟨h0, h1, h2, h3, h4⟩, hy5⟩ ↦
    lem_t12_t34_aux x p (Or.inr ⟨h0, h1⟩) h2 h3 h4 hy5⟩

/-- Local switch dynamics of `T₅,₆`: no new switches are produced, and acting on `D₅,₆ʳ`
strictly reduces the switch count. -/
theorem lem_t5t6 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      (HasD56r x p → switchCount (bfoRule x) < switchCount x) := by
  refine ⟨switchCount_bfoRule_le x, fun ⟨⟨h0, h1, h2, h3⟩, hnr⟩ ↦ ?_⟩
  have hf0 : shiftZ x p 0 = false := by simpa [shiftZ] using h0
  have hf1 : shiftZ x p 1 = true := by simpa [shiftZ] using h1
  have hf2 : shiftZ x p 2 = true := by simpa [shiftZ] using h2
  have hf3 : shiftZ x p 3 = false := by simpa [shiftZ] using h3
  have hfnr : ¬ (shiftZ x p 4 = true ∧ shiftZ x p 5 = false ∧ shiftZ x p 6 = false) := by
    simpa [shiftZ] using hnr
  have hsw2 : HasSwitch x (p + 2) := by
    refine (show p + 2 = p + ((2 : ℤ) : ZMod n) by push_cast; ring) ▸
      (hasSwitch_shiftZ x p 2).mpr (hasSwitchZ_of_ne_of_not_inBox (by simp [hf2, hf3]) ?_ ?_)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := 1) hb (by norm_num)).symm.trans hf1)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := 2) hb (by norm_num)).symm.trans hf2)
  refine switchCount_lt_of_missed x (p + 2) hsw2 fun i hi heq ↦ ?_
  refine not_hit_Z_aux x p 2 ?_ ?_ ?_ ?_ ?_ i hi (by simpa using heq)
  · intro hp _; rw [pat2Z_at] at hp; norm_num at hp; rcases hp with ⟨hp0, _⟩
    rw [hf0] at hp0; cases hp0
  · intro _ hm3 _; rw [patM3Z_at] at hm3; norm_num at hm3; rcases hm3 with h | h <;> simp_all
  · intro _ _ hm2 _; rw [patM2Z_at] at hm2; norm_num at hm2
    rcases hm2 with h | h | h | h | h | h | h | h <;> simp_all
  · intro _ _ _ hm1 _; rw [patM1Z_at] at hm1; norm_num at hm1; rcases hm1 with h | h <;> simp_all
  · intro hb2 _ _
    have hc := bfoZ_at6 (f := shiftZ x p) (i := 2) (by simp [hf0, hf1, hf2, hf3])
    rw [hb2, hf2] at hc; cases hc

/-- Local switch dynamics of `T₇,₈`: no new switches are produced; acting on `D₇,₈ʳ` reduces
the switch count immediately, and acting on `D₇,₈ᵇ` produces `D₅,₆ʳ` at the next step. -/
theorem lem_t7t8 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      (HasD78r x p → switchCount (bfoRule x) < switchCount x) ∧
      (HasD78b x p → HasD56r (bfoRule x) (p + 2) ∧
        switchCount ((bfoRule)^[2] x) < switchCount (bfoRule x)) := by
  refine ⟨switchCount_bfoRule_le x, fun ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩ ↦ ?_,
    fun ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩ ↦ ?_⟩
  · have ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ :
        shiftZ x p 0 = false ∧ shiftZ x p 1 = false ∧ shiftZ x p 2 = true ∧
          shiftZ x p 3 = false ∧ shiftZ x p 4 = true ∧ shiftZ x p 5 = false ∧
          shiftZ x p 6 = true := by simp [shiftZ, h0, h1, h2, h3, h4, h5, h6]
    have hsw2 : HasSwitch x (p + 2) := by
      refine (show p + 2 = p + ((2 : ℤ) : ZMod n) by push_cast; ring) ▸
        (hasSwitch_shiftZ x p 2).mpr (hasSwitchZ_of_ne_of_not_inBox (by simp [hf2, hf3]) ?_ ?_)
      · intro hb; exact Bool.false_ne_true (hf0.symm.trans (isBoxZ_m1 (j := 0) hb (by norm_num)))
      · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := 2) hb (by norm_num)).symm.trans hf2)
    refine switchCount_lt_of_missed x (p + 2) hsw2 fun i hi heq ↦ ?_
    refine not_hit_Z_aux x p 2 ?_ ?_ ?_ ?_ ?_ i hi (by simpa using heq)
    · intro hp _; rw [pat2Z_at] at hp; norm_num at hp; rcases hp with ⟨hp0, _⟩
      rw [hf0] at hp0; cases hp0
    · intro _ hm3 _; rw [patM3Z_at] at hm3; norm_num at hm3; rcases hm3 with h | h <;> simp_all
    · intro _ _ hm2 _; rw [patM2Z_at] at hm2; norm_num at hm2
      rcases hm2 with h | h | h | h | h | h | h | h <;> simp_all
    · intro _ _ _ hm1 _; rw [patM1Z_at] at hm1; norm_num at hm1; rcases hm1 with h | h <;> simp_all
    · intro hb2 _ _
      have hc := bfoZ_at8 (f := shiftZ x p) (i := 2) (by simp [hf0, hf1, hf2, hf3, hf4, hf5])
      rw [hb2, hf2] at hc; cases hc
  · have ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ :
        shiftZ x p 0 = false ∧ shiftZ x p 1 = false ∧ shiftZ x p 2 = true ∧
          shiftZ x p 3 = false ∧ shiftZ x p 4 = true ∧ shiftZ x p 5 = false ∧
          shiftZ x p 6 = false := by simp [shiftZ, h0, h1, h2, h3, h4, h5, h6]
    have hy2 : bfoRule x (p + 2) = false := by
      have hc := bfoZ_at8 (f := shiftZ x p) (i := 2) (by simp [hf0, hf1, hf2, hf3, hf4, hf5])
      rw [show p + 2 = p + ((2 : ℤ) : ZMod n) by push_cast; ring, bfoRule_shiftZ]
      simpa [hf2] using hc
    have hy3 : bfoRule x (p + 3) = true := by
      have hc := bfoZ_at7 (f := shiftZ x p) (i := 3) (by simp [hf0, hf1, hf2, hf3, hf4, hf5])
      rw [show p + 3 = p + ((3 : ℤ) : ZMod n) by push_cast; ring, bfoRule_shiftZ]
      simpa [hf3] using hc
    have hy4 : bfoRule x (p + 4) = true := by
      rw [show p + 4 = p + ((4 : ℤ) : ZMod n) by push_cast; ring, bfoRule_shiftZ]
      refine bfoFlip_eq_false_of_one hf4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [hf0, hf2, hf3, hf4, hf5, hf6]
    have hy5 : bfoRule x (p + 5) = false := by
      rw [show p + 5 = p + ((5 : ℤ) : ZMod n) by push_cast; ring, bfoRule_shiftZ]
      refine bfoFlip_eq_false_of_zero hf5 ?_ ?_ ?_ ?_ ?_ <;> simp [hf1, hf2, hf3, hf4, hf5, hf6]
    have hy6 : bfoRule x (p + 6) = false := by
      rw [show p + 6 = p + ((6 : ℤ) : ZMod n) by push_cast; ring, bfoRule_shiftZ]
      refine bfoFlip_eq_false_of_zero hf6 ?_ ?_ ?_ ?_ ?_ <;> simp [hf2, hf3, hf4, hf5, hf6]
    have hd56 : HasD56r (bfoRule x) (p + 2) :=
      ⟨⟨hy2, by rw [show p + 2 + 1 = p + 3 by ring]; exact hy3,
        by rw [show p + 2 + 2 = p + 4 by ring]; exact hy4,
        by rw [show p + 2 + 3 = p + 5 by ring]; exact hy5⟩,
        fun ⟨h6', _, _⟩ ↦ by rw [show p + 2 + 4 = p + 6 by ring, hy6] at h6'; cases h6'⟩
    exact ⟨hd56, by
      simpa [Function.iterate_succ_apply'] using (lem_t5t6 (bfoRule x) (p + 2)).2 hd56⟩

/-- Local switch dynamics of `T₉,₁₀`: no new switches are produced, and acting on `D₉,₁₀ʳ`
strictly reduces the switch count. -/
theorem lem_t9t10 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      (HasD910r x p → switchCount (bfoRule x) < switchCount x) := by
  refine ⟨switchCount_bfoRule_le x, fun ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6, hnr⟩ ↦ ?_⟩
  have ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ :
      shiftZ x p 0 = true ∧ shiftZ x p 1 = true ∧ shiftZ x p 2 = true ∧
        shiftZ x p 3 = false ∧ shiftZ x p 4 = true ∧ shiftZ x p 5 = false ∧
        shiftZ x p 6 = true := by simp [shiftZ, h0, h1, h2, h3, h4, h5, h6]
  have hfnr : ¬ (shiftZ x p 7 = false ∧ shiftZ x p 8 = false) := by simpa [shiftZ] using hnr
  have hsw3 : HasSwitch x (p + 3) := by
    refine (show p + 3 = p + ((3 : ℤ) : ZMod n) by push_cast; ring) ▸
      (hasSwitch_shiftZ x p 3).mpr (hasSwitchZ_of_ne_of_not_inBox (by simp [hf3, hf4]) ?_ ?_)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := 2) hb (by norm_num)).symm.trans hf2)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_3 (j := 6) hb (by norm_num)).symm.trans hf6)
  refine switchCount_lt_of_missed x (p + 3) hsw3 fun i hi heq ↦ ?_
  refine not_hit_Z_aux x p 3 ?_ ?_ ?_ ?_ ?_ i hi (by simpa using heq)
  · intro hp _; rw [pat2Z_at] at hp; norm_num at hp; simp [hf4] at hp
  · intro _ hm3 _; rw [patM3Z_at] at hm3; norm_num at hm3; rcases hm3 with h | h <;> simp_all
  · intro _ _ hm2 _; rw [patM2Z_at] at hm2; norm_num at hm2
    rcases hm2 with h | h | h | h | h | h | h | h <;> simp_all
  · intro _ _ _ hm1 _; rw [patM1Z_at] at hm1; norm_num at hm1; rcases hm1 with h | h <;> simp_all
  · intro _ hb4 _; norm_num at hb4
    have hc := bfoZ_at10 (f := shiftZ x p) (i := 4) (by simp [hf0, hf1, hf2, hf3, hf4, hf5])
    rw [hb4, hf4] at hc; cases hc

/-- Local switch dynamics of `T₉,₁₁`: acting on `D₉,₁₁` never produces new switches. -/
theorem lem_t9t11 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    HasD911 x p → switchCount (bfoRule x) ≤ switchCount x :=
  fun _ ↦ switchCount_bfoRule_le x

/-- Local switch dynamics of `T₉,₁₂`: no new switches are produced, and acting on `D₉,₁₂ʳ`
strictly reduces the switch count. -/
theorem lem_t9t12 {n : ℕ} [NeZero n] (x : Config n) (p : ZMod n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      (HasD912r x p → switchCount (bfoRule x) < switchCount x) := by
  refine ⟨switchCount_bfoRule_le x, fun ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, hnr⟩ ↦ ?_⟩
  have ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ :
      shiftZ x p 0 = true ∧ shiftZ x p 1 = true ∧ shiftZ x p 2 = true ∧
        shiftZ x p 3 = false ∧ shiftZ x p 4 = true ∧ shiftZ x p 5 = true ∧
        shiftZ x p 6 = false := by simp [shiftZ, h0, h1, h2, h3, h4, h5, h6]
  have hfnr : ¬ (shiftZ x p 7 = true ∧ shiftZ x p 8 = false ∧ shiftZ x p 9 = false) := by
    simpa [shiftZ] using hnr
  have hsw3 : HasSwitch x (p + 3) := by
    refine (show p + 3 = p + ((3 : ℤ) : ZMod n) by push_cast; ring) ▸
      (hasSwitch_shiftZ x p 3).mpr (hasSwitchZ_of_ne_of_not_inBox (by simp [hf3, hf4]) ?_ ?_)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_0 (j := 2) hb (by norm_num)).symm.trans hf2)
    · intro hb; exact Bool.false_ne_true ((isBoxZ_2 (j := 5) hb (by norm_num)).symm.trans hf5)
  refine switchCount_lt_of_missed x (p + 3) hsw3 fun i hi heq ↦ ?_
  refine not_hit_Z_aux x p 3 ?_ ?_ ?_ ?_ ?_ i hi (by simpa using heq)
  · intro hp _; rw [pat2Z_at] at hp; norm_num at hp; simp [hf4] at hp
  · intro _ hm3 _; rw [patM3Z_at] at hm3; norm_num at hm3; rcases hm3 with h | h <;> simp_all
  · intro _ _ hm2 _; rw [patM2Z_at] at hm2; norm_num at hm2
    rcases hm2 with h | h | h | h | h | h | h | h <;> simp_all
  · intro _ _ _ hm1 _; rw [patM1Z_at] at hm1; norm_num at hm1; rcases hm1 with h | h <;> simp_all
  · intro _ hb4 _; norm_num at hb4
    have hc := bfoZ_at5 (f := shiftZ x p) (i := 4) (by simp [hf3, hf4, hf5, hf6])
    rw [hb4, hf4] at hc; cases hc

/-- Full switch-dynamics theorem: the switch count never increases under `bfoRule`, and strictly
decreases whenever `D₅,₆ʳ`, `D₇,₈ʳ`, `D₉,₁₀ʳ`, `D₉,₁₂ʳ`, or a block-merging `T₁,₂`/`T₃,₄` occurs. -/
theorem bfo_switch_dynamics {n : ℕ} [NeZero n] (x : Config n) :
    switchCount (bfoRule x) ≤ switchCount x ∧
      ((∃ p, HasD56r x p) ∨ (∃ p, HasD78r x p) ∨ (∃ p, HasD910r x p) ∨
        (∃ p, HasD912r x p) ∨ (∃ p, HasD12 x p ∧ bfoRule x (p + 5) = true) ∨
        (∃ p, HasD34 x p ∧ bfoRule x (p + 5) = true) →
        switchCount (bfoRule x) < switchCount x) := by
  refine ⟨switchCount_bfoRule_le x, ?_⟩
  rintro (⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩)
  · exact (lem_t5t6 x p).2 h
  · exact (lem_t7t8 x p).2.1 h
  · exact (lem_t9t10 x p).2 h
  · exact (lem_t9t12 x p).2 h
  · exact (lem_t1t2 x p).2 h
  · exact (lem_t3t4 x p).2 h

end Papers.arxiv_2501_08684
