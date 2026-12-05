module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah D. Tillman, "How Prime Factors Form
   Fractals", arXiv:2502.15743 (v1), https://arxiv.org/abs/2502.15743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15743.FractalSequences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The $2$-adic Valuation Sequence and the Lévy Dragon

This module formalizes Sections 4 and 5 ("The 2-adic valuation sequence and the Lévy Dragon"
and "Other primes and fractals", lines 438–723 of `primefactors.tex`, including `spike.png` and
`levy_iteration5.png`) of Micah D. Tillman's paper *How Prime Factors Form Fractals*
(`arXiv:2502.15743v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `turtleWalkAngle`, `turtleWalkRightAngle`, `turtleWalkAngle_pi_div_two`,
  `turtleWalkRightAngle_eq_mod_four`: planar unit-step turtle walks turning counterclockwise by
  angle `a i * θ` (respectively `a i * (π / 2)`), together with modulo-`4` invariance for
  90-degree turns.
- `turtleStateRightAngle_padicVal_two_eight_block`,
  `turtleWalkRightAngle_padicVal_two_eight_mul`, `turtleWalk_padicVal_two_block_dist_le`:
  the 8-step spike / "T" reduction showing that blocks of `⟨0, 1, 0, 2, 0, 1, 0⟩` in `v_2⟨⟩`
  displace by `4` times the entry heading, rotate the heading according to `v_2(8(k + 1))`, and
  stay within distance `4` of each block's entry vertex.
- `levyStep`, `levyIter`, `levyTurnSeq`, `levyMidpoint`, `levySubdivide`, `levyCurve`: the
  increment-and-insert-3 turn algorithm for the Lévy Dragon and the right-isosceles geometric
  bisection construction, together with proof that the interior counterclockwise 90-degree turn
  counts of `levyCurve (j + 1)` equal `levyIter j`.
- `levyIter_getElem_two_pow_mul_odd`, `levyTurnSeq_eq_three_add_padicVal`,
  `levyTurnSeq_eq_padicVal_eight_mul`, `turtleWalk_padicVal_two_eight_mul_eq_levy`,
  `levyCurve_getElem_eq_scaled_turtleWalk`: **Theorem 15** identifying `l⟨⟩_i` with
  `v_2(8i) = 3 + v_2(i)` and concluding that both the 8-step skeleton of the `v_2⟨⟩` walk and the
  rescaled geometric `levyCurve` vertices coincide with the Lévy Dragon walk
  `turtleWalkRightAngle levyTurnSeq`.

## Source correspondence

- `arXiv:2502.15743v1`, Sections 4 and 5 (`primefactors.tex`, lines 438–723):
  - Number-line turtle interpretation (`primefactors.tex:448–513`, `641–723`) $\mapsto$
    `turtleWalkAngle`, `turtleWalkRightAngle`, `turtleWalkAngle_pi_div_two`,
    `turtleWalkRightAngle_eq_mod_four`
  - Spike / "T" subsequence reduction (`primefactors.tex:522–549`, `639`, `spike.png`) $\mapsto$
    `padicValSeq_two_eight_block`, `turtleStateRightAngle_padicVal_two_eight_block`,
    `turtleWalkRightAngle_padicVal_two_eight_mul`, `turtleWalk_padicVal_two_block_dist_le`
  - Lévy Dragon bisection & turn algorithm (`primefactors.tex:550–610`, `levy_iteration5.png`)
    $\mapsto$ `levyStep`, `levyIter`, `levyTurnSeq`, `levyMidpoint`, `levySubdivide`,
    `levyCurve`, `levyCurve_length`, `levyCurve_orientedTurnCounts_eq_levyIter`,
    `levyCurve_interior_edge_ratio`
  - Theorem 15 (`primefactors.tex:613–639`) $\mapsto$ `levyIter_getElem_two_pow_mul_odd`,
    `levyTurnSeq_eq_three_add_padicVal`, `levyTurnSeq_eq_padicVal_eight_mul`,
    `turtleWalk_padicVal_two_eight_mul_eq_levy`, `levyCurve_getElem_eq_scaled_turtleWalk`
-/

public section

namespace Papers.arxiv_2502_15743

/-! ### Planar turtle geometry -/

/-- Position-and-heading state `(z, d) : ℂ × ℂ` after `k` steps of a planar unit-step turtle
walk turning counterclockwise by `(a ⟨m + 1, _⟩ : ℝ) * θ` at step `m`. -/
@[expose] noncomputable def turtleStateAngle (θ : ℝ) (a : ℕ+ → ℕ) : ℕ → ℂ × ℂ
  | 0 => (0, 1)
  | k + 1 =>
    let st := turtleStateAngle θ a k
    (st.1 + st.2, st.2 * Complex.exp (Complex.I * ((a ⟨k + 1, Nat.succ_pos k⟩ : ℝ) * θ)))

/-- Vertex sequence `Fin (N + 1) → ℂ` of a planar unit-step turtle walk starting at `0 : ℂ` with
initial heading `1 : ℂ` and turning counterclockwise by `(a ⟨k + 1, _⟩ : ℝ) * θ` after step
`k`. -/
@[expose] noncomputable def turtleWalkAngle (θ : ℝ) (a : ℕ+ → ℕ) (N : ℕ) : Fin (N + 1) → ℂ :=
  fun k ↦ (turtleStateAngle θ a k.1).1

/-- Unapplied unfolding lemma for `turtleWalkAngle`. -/
theorem turtleWalkAngle_def (θ : ℝ) (a : ℕ+ → ℕ) (N : ℕ) :
    turtleWalkAngle θ a N = fun k ↦ (turtleStateAngle θ a k.1).1 := rfl

/-- Evaluation of `turtleWalkAngle θ a N` at `k : Fin (N + 1)`. -/
@[simp]
theorem turtleWalkAngle_apply (θ : ℝ) (a : ℕ+ → ℕ) (N : ℕ) (k : Fin (N + 1)) :
    turtleWalkAngle θ a N k = (turtleStateAngle θ a k.1).1 := rfl

/-- The turtle walk `turtleWalkAngle` starts at `0 : ℂ`. -/
theorem turtleWalkAngle_zero (θ : ℝ) (a : ℕ+ → ℕ) (N : ℕ) :
    turtleWalkAngle θ a N ⟨0, Nat.succ_pos N⟩ = 0 := rfl

/-- Position-and-heading state `(z, d) : ℂ × ℂ` after `k` steps of a planar unit-step turtle
walk making `a ⟨m + 1, _⟩` counterclockwise 90-degree turns after step `m`. -/
@[expose] def turtleStateRightAngle (a : ℕ+ → ℕ) : ℕ → ℂ × ℂ
  | 0 => (0, 1)
  | k + 1 =>
    let st := turtleStateRightAngle a k
    (st.1 + st.2, st.2 * Complex.I ^ (a ⟨k + 1, Nat.succ_pos k⟩))

/-- Vertex sequence `Fin (N + 1) → ℂ` of a planar unit-step turtle walk starting at `0 : ℂ` with
initial heading `1 : ℂ` and making `a ⟨k + 1, _⟩` counterclockwise 90-degree turns after step
`k`. -/
@[expose] def turtleWalkRightAngle (a : ℕ+ → ℕ) (N : ℕ) : Fin (N + 1) → ℂ :=
  fun k ↦ (turtleStateRightAngle a k.1).1

/-- Unapplied unfolding lemma for `turtleWalkRightAngle`. -/
theorem turtleWalkRightAngle_def (a : ℕ+ → ℕ) (N : ℕ) :
    turtleWalkRightAngle a N = fun k ↦ (turtleStateRightAngle a k.1).1 := rfl

/-- Evaluation of `turtleWalkRightAngle a N` at `k : Fin (N + 1)`. -/
@[simp]
theorem turtleWalkRightAngle_apply (a : ℕ+ → ℕ) (N : ℕ) (k : Fin (N + 1)) :
    turtleWalkRightAngle a N k = (turtleStateRightAngle a k.1).1 := rfl

/-- The right-angle turtle walk starts at `0 : ℂ`. -/
theorem turtleWalkRightAngle_zero (a : ℕ+ → ℕ) (N : ℕ) :
    turtleWalkRightAngle a N ⟨0, Nat.succ_pos N⟩ = 0 := rfl

private theorem exp_I_mul_nat_mul_pi_div_two (m : ℕ) :
    Complex.exp (Complex.I * ((m : ℝ) * ((Real.pi / 2 : ℝ) : ℂ))) = Complex.I ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Complex.I * (((m + 1 : ℕ) : ℝ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I * ((m : ℝ) * ((Real.pi / 2 : ℝ) : ℂ)) + (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ih, Complex.exp_pi_div_two_mul_I, pow_succ]

private theorem turtleStateAngle_pi_div_two (a : ℕ+ → ℕ) (k : ℕ) :
    turtleStateAngle (Real.pi / 2) a k = turtleStateRightAngle a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [turtleStateAngle, turtleStateRightAngle, ih, exp_I_mul_nat_mul_pi_div_two]

/-- Turning by `(a i : ℝ) * (π / 2)` radians coincides with multiplying the heading by
`I ^ (a i)`. -/
theorem turtleWalkAngle_pi_div_two (a : ℕ+ → ℕ) (N : ℕ) :
    turtleWalkAngle (Real.pi / 2) a N = turtleWalkRightAngle a N := by
  funext k; simp [turtleWalkAngle_apply, turtleWalkRightAngle_apply, turtleStateAngle_pi_div_two]

private theorem complex_I_pow_mod_four (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private theorem turtleStateRightAngle_eq_mod_four (a : ℕ+ → ℕ) (k : ℕ) :
    turtleStateRightAngle a k = turtleStateRightAngle (fun i ↦ a i % 4) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [turtleStateRightAngle, turtleStateRightAngle, ih, complex_I_pow_mod_four]

/-- Reducing turn counts modulo `4` leaves `turtleWalkRightAngle` invariant
(`primefactors.tex:490`). -/
theorem turtleWalkRightAngle_eq_mod_four (a : ℕ+ → ℕ) (N : ℕ) :
    turtleWalkRightAngle a N = turtleWalkRightAngle (fun i ↦ a i % 4) N := by
  funext k; simp [turtleWalkRightAngle_apply, turtleStateRightAngle_eq_mod_four]

/-! ### Spike / "T" reduction for `padicValSeq 2` -/

private theorem padicValNat_two_of_odd {m : ℕ} (hm : m % 2 = 1) : padicValNat 2 m = 0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd (by omega)

private theorem padicValNat_two_two_mul {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 (2 * m) = padicValNat 2 m + 1 := by
  have h21 : multiplicity 2 (2 : ℕ) = 1 := multiplicity_base_pow (by decide : 1 < 2) 1
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (by decide) hm, h21, add_comm]

/-- On the 7 indices `8 * k + 1 .. 8 * k + 7`, `padicValSeq 2` takes the values
`0, 1, 0, 2, 0, 1, 0` (`primefactors.tex:523–542`). -/
theorem padicValSeq_two_eight_block (k : ℕ) :
    padicValSeq 2 ⟨8 * k + 1, Nat.succ_pos _⟩ = 0 ∧
    padicValSeq 2 ⟨8 * k + 2, Nat.succ_pos _⟩ = 1 ∧
    padicValSeq 2 ⟨8 * k + 3, Nat.succ_pos _⟩ = 0 ∧
    padicValSeq 2 ⟨8 * k + 4, Nat.succ_pos _⟩ = 2 ∧
    padicValSeq 2 ⟨8 * k + 5, Nat.succ_pos _⟩ = 0 ∧
    padicValSeq 2 ⟨8 * k + 6, Nat.succ_pos _⟩ = 1 ∧
    padicValSeq 2 ⟨8 * k + 7, Nat.succ_pos _⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [padicValSeq_apply 2 ⟨8 * k + 1, Nat.succ_pos _⟩]; dsimp
    exact padicValNat_two_of_odd (by omega)
  · rw [padicValSeq_apply 2 ⟨8 * k + 2, Nat.succ_pos _⟩]; dsimp
    have h2 : 8 * k + 2 = 2 * (4 * k + 1) := by omega
    rw [h2, padicValNat_two_two_mul (by omega), padicValNat_two_of_odd (by omega)]
  · rw [padicValSeq_apply 2 ⟨8 * k + 3, Nat.succ_pos _⟩]; dsimp
    exact padicValNat_two_of_odd (by omega)
  · rw [padicValSeq_apply 2 ⟨8 * k + 4, Nat.succ_pos _⟩]; dsimp
    have h4 : 8 * k + 4 = 2 * (2 * (2 * k + 1)) := by omega
    rw [h4, padicValNat_two_two_mul (by omega), padicValNat_two_two_mul (by omega),
      padicValNat_two_of_odd (by omega)]
  · rw [padicValSeq_apply 2 ⟨8 * k + 5, Nat.succ_pos _⟩]; dsimp
    exact padicValNat_two_of_odd (by omega)
  · rw [padicValSeq_apply 2 ⟨8 * k + 6, Nat.succ_pos _⟩]; dsimp
    have h6 : 8 * k + 6 = 2 * (4 * k + 3) := by omega
    rw [h6, padicValNat_two_two_mul (by omega), padicValNat_two_of_odd (by omega)]
  · rw [padicValSeq_apply 2 ⟨8 * k + 7, Nat.succ_pos _⟩]; dsimp
    exact padicValNat_two_of_odd (by omega)

private theorem padicVal_two_eight_block_states (k : ℕ) :
    let st := turtleStateRightAngle (padicValSeq 2) (8 * k)
    turtleStateRightAngle (padicValSeq 2) (8 * k + 1) = (st.1 + st.2, st.2) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * k + 2) =
      (st.1 + 2 * st.2, st.2 * Complex.I) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * k + 3) =
      (st.1 + (2 + Complex.I) * st.2, st.2 * Complex.I) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * k + 4) =
      (st.1 + (2 + 2 * Complex.I) * st.2, -(st.2 * Complex.I)) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * k + 5) =
      (st.1 + (2 + Complex.I) * st.2, -(st.2 * Complex.I)) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * k + 6) = (st.1 + 2 * st.2, st.2) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * k + 7) = (st.1 + 3 * st.2, st.2) ∧
    turtleStateRightAngle (padicValSeq 2) (8 * (k + 1)) =
      (st.1 + 4 * st.2, st.2 * Complex.I ^
        (padicValSeq 2 ⟨8 * (k + 1), Nat.mul_pos (by decide) (Nat.succ_pos k)⟩)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := padicValSeq_two_eight_block k
  dsimp only
  set st := turtleStateRightAngle (padicValSeq 2) (8 * k)
  have s1 : turtleStateRightAngle (padicValSeq 2) (8 * k + 1) = (st.1 + st.2, st.2) := by
    rw [turtleStateRightAngle, h1, pow_zero, mul_one]
  have s2 : turtleStateRightAngle (padicValSeq 2) (8 * k + 2) =
      (st.1 + 2 * st.2, st.2 * Complex.I) := by
    have h : 8 * k + 2 = (8 * k + 1) + 1 := by omega
    rw [h, turtleStateRightAngle, s1, h2, pow_one]; congr 1; ring
  have s3 : turtleStateRightAngle (padicValSeq 2) (8 * k + 3) =
      (st.1 + (2 + Complex.I) * st.2, st.2 * Complex.I) := by
    have h : 8 * k + 3 = (8 * k + 2) + 1 := by omega
    rw [h, turtleStateRightAngle, s2, h3, pow_zero, mul_one]; congr 1; ring
  have s4 : turtleStateRightAngle (padicValSeq 2) (8 * k + 4) =
      (st.1 + (2 + 2 * Complex.I) * st.2, -(st.2 * Complex.I)) := by
    have h : 8 * k + 4 = (8 * k + 3) + 1 := by omega
    rw [h, turtleStateRightAngle, s3, h4, Complex.I_sq]; congr 1 <;> ring
  have s5 : turtleStateRightAngle (padicValSeq 2) (8 * k + 5) =
      (st.1 + (2 + Complex.I) * st.2, -(st.2 * Complex.I)) := by
    have h : 8 * k + 5 = (8 * k + 4) + 1 := by omega
    rw [h, turtleStateRightAngle, s4, h5, pow_zero, mul_one]; congr 1; ring
  have s6 : turtleStateRightAngle (padicValSeq 2) (8 * k + 6) =
      (st.1 + 2 * st.2, st.2) := by
    have h : 8 * k + 6 = (8 * k + 5) + 1 := by omega
    rw [h, turtleStateRightAngle, s5, h6, pow_one]; congr 1
    · ring
    · rw [neg_mul, mul_assoc, Complex.I_mul_I]; ring
  have s7 : turtleStateRightAngle (padicValSeq 2) (8 * k + 7) =
      (st.1 + 3 * st.2, st.2) := by
    have h : 8 * k + 7 = (8 * k + 6) + 1 := by omega
    rw [h, turtleStateRightAngle, s6, h7, pow_zero, mul_one]; congr 1; ring
  have s8 : turtleStateRightAngle (padicValSeq 2) (8 * (k + 1)) =
      (st.1 + 4 * st.2, st.2 * Complex.I ^
        (padicValSeq 2 ⟨8 * (k + 1), Nat.mul_pos (by decide) (Nat.succ_pos k)⟩)) := by
    have h : 8 * (k + 1) = (8 * k + 7) + 1 := by omega
    have hidx8 : (⟨8 * k + 7 + 1, Nat.succ_pos _⟩ : ℕ+) =
        ⟨8 * (k + 1), Nat.mul_pos (by decide) (Nat.succ_pos k)⟩ := PNat.eq (by dsimp; omega)
    (conv_lhs => rw [h, turtleStateRightAngle, s7, hidx8]); congr 1; ring
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩

/-- Traversing an 8-step block of `padicValSeq 2` from index `8 * k` to `8 * (k + 1)` displaces
the position by `4 * d` (where `d` is the heading at `8 * k`) and updates the heading by
`I ^ (padicValSeq 2 ⟨8 * (k + 1), _⟩)` (`spike.png`, `primefactors.tex:544–549`). -/
theorem turtleStateRightAngle_padicVal_two_eight_block (k : ℕ) :
    let st := turtleStateRightAngle (padicValSeq 2) (8 * k)
    turtleStateRightAngle (padicValSeq 2) (8 * (k + 1)) =
      (st.1 + 4 * st.2, st.2 * Complex.I ^
        (padicValSeq 2 ⟨8 * (k + 1), Nat.mul_pos (by decide) (Nat.succ_pos k)⟩)) :=
  (padicVal_two_eight_block_states k).2.2.2.2.2.2.2

private theorem turtleStateRightAngle_padicVal_two_eight_mul (k : ℕ) :
    turtleStateRightAngle (padicValSeq 2) (8 * k) =
      (4 * (turtleStateRightAngle (fun i ↦ padicValSeq 2
        ⟨8 * (i : ℕ), Nat.mul_pos (by decide) i.pos⟩) k).1,
        (turtleStateRightAngle (fun i ↦ padicValSeq 2
          ⟨8 * (i : ℕ), Nat.mul_pos (by decide) i.pos⟩) k).2) := by
  induction k with
  | zero => simp [turtleStateRightAngle]
  | succ k ih =>
    rw [turtleStateRightAngle_padicVal_two_eight_block k, ih]
    simp only [turtleStateRightAngle]; congr 1; ring

/-- Every `8 * k`-th vertex of the right-angle turtle walk for `padicValSeq 2` equals `4` times
the `k`-th vertex of the right-angle turtle walk for the decimated subsequence
`i ↦ padicValSeq 2 ⟨8 * i, _⟩`. -/
theorem turtleWalkRightAngle_padicVal_two_eight_mul (N k : ℕ) (hk : k ≤ N) :
    turtleWalkRightAngle (padicValSeq 2) (8 * N)
        ⟨8 * k, Nat.lt_succ_of_le (Nat.mul_le_mul_left 8 hk)⟩ =
      4 * turtleWalkRightAngle
        (fun i ↦ padicValSeq 2 ⟨8 * (i : ℕ), Nat.mul_pos (by decide) i.pos⟩)
        N ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp only [turtleWalkRightAngle_apply]
  exact congrArg Prod.fst (turtleStateRightAngle_padicVal_two_eight_mul k)

/-! ### Lévy Dragon turn algorithm and geometric bisection -/

/-- One iteration of the Lévy Dragon turn algorithm (`primefactors.tex:590–596`): increment each
existing entry by `1` and insert `3` before, between, and after all elements. -/
@[expose] def levyStep : List ℕ → List ℕ
  | [] => [3]
  | x :: xs => 3 :: (x + 1) :: levyStep xs

/-- `j`-th iteration of the Lévy Dragon turn sequence (`levyIter 0 = [3]`). -/
@[expose] def levyIter : ℕ → List ℕ
  | 0 => [3]
  | j + 1 => levyStep (levyIter j)

/-- Length of `levyStep xs`. -/
@[simp]
theorem levyStep_length (xs : List ℕ) : (levyStep xs).length = 2 * xs.length + 1 := by
  induction xs with | nil => rfl | cons x xs ih => simp [levyStep, ih]; omega

/-- Length of `levyIter j`. -/
@[simp]
theorem levyIter_length (j : ℕ) : (levyIter j).length = 2 ^ (j + 1) - 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [levyIter, levyStep_length, ih]
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow; rw [pow_succ']; omega

/-- At every even `0`-based index `2 * m` (odd `1`-based index `2 * m + 1`), `levyStep xs` equals
`3`. -/
theorem levyStep_getElem_two_mul (xs : List ℕ) (m : ℕ) (hm : 2 * m < (levyStep xs).length) :
    (levyStep xs)[2 * m] = 3 := by
  induction xs generalizing m with
  | nil => simp only [levyStep, List.length_singleton] at hm
           have hm0 : m = 0 := by omega
           subst hm0; rfl
  | cons x xs ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hm' : 2 * m < (levyStep xs).length := by
        simp only [levyStep, List.length_cons] at hm; omega
      simpa [levyStep, Nat.mul_add] using ih m hm'

/-- At every odd `0`-based index `2 * m + 1` (even `1`-based index `2 * (m + 1)`), `levyStep xs`
equals `xs[m] + 1`. -/
theorem levyStep_getElem_two_mul_add_one (xs : List ℕ) (m : ℕ) (hm : m < xs.length) :
    (levyStep xs)[2 * m + 1]'(by simp; omega) = xs[m] + 1 := by
  induction xs generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hm' : m < xs.length := by simp at hm; omega
      simpa [levyStep, Nat.mul_add] using ih m hm'

private theorem levyStep_isPrefix {xs ys : List ℕ} (h : xs <+: ys) :
    levyStep xs <+: levyStep ys := by
  rcases h with ⟨zs, rfl⟩
  induction xs with
  | nil =>
    cases zs with
    | nil => exact ⟨[], rfl⟩
    | cons z zs => exact ⟨(z + 1) :: levyStep zs, rfl⟩
  | cons x xs ih => rcases ih with ⟨ws, hws⟩; exact ⟨ws, by simp [levyStep, hws]⟩

/-- Every `levyIter j` is a prefix of `levyIter n` whenever `j ≤ n`. -/
theorem levyIter_isPrefix {j n : ℕ} (hjn : j ≤ n) : levyIter j <+: levyIter n := by
  induction n with
  | zero => have hj0 : j = 0 := by omega
            subst hj0; exact List.prefix_rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · refine (ih h).trans ?_
      clear ih h hjn
      induction n with | zero => exact ⟨[4, 3], rfl⟩ | succ n ihn => exact levyStep_isPrefix ihn
    · have hjn' : j = n + 1 := by omega
      subst hjn'; exact List.prefix_rfl

/-- Prefix stability of `levyIter`: entries in `levyIter j` do not change in later iterations
`n ≥ j`. -/
theorem levyIter_getElem_eq_of_le {j n m : ℕ} (hjn : j ≤ n) (hm : m < (levyIter j).length) :
    (levyIter n)[m]'(lt_of_lt_of_le hm (levyIter_isPrefix hjn).length_le) = (levyIter j)[m] :=
  ((levyIter_isPrefix hjn).getElem hm).symm

private theorem nat_le_two_pow_sub_one (n : ℕ) : n ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega

/-- The infinite 1-indexed Lévy Dragon turn sequence $l\langle\rangle_i$
(`primefactors.tex:618`). -/
@[expose] def levyTurnSeq (i : ℕ+) : ℕ :=
  (levyIter ((i : ℕ) - 1))[(i : ℕ) - 1]'(by
    rw [levyIter_length]
    have hi : 1 ≤ (i : ℕ) := i.pos
    have hsub : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    rw [hsub]; have hbound := nat_le_two_pow_sub_one (i : ℕ); omega)

/-- Any entry `1 ≤ i ≤ 2 ^ (j + 1) - 1` of `levyIter n` (`j ≤ n`) equals
`levyTurnSeq ⟨i, hi⟩`. -/
theorem levyIter_getElem_eq_levyTurnSeq {j n i : ℕ} (hjn : j ≤ n) (hi : 1 ≤ i)
    (hi_bound : i ≤ 2 ^ (j + 1) - 1) :
    (levyIter n)[i - 1]'(by
      rw [levyIter_length]
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.add_le_add_right hjn 1)
      omega) = levyTurnSeq ⟨i, hi⟩ := by
  have hm_j : i - 1 < (levyIter j).length := by rw [levyIter_length]; omega
  have hi_le : i - 1 < (levyIter (i - 1)).length := by
    rw [levyIter_length]; have hsub : i - 1 + 1 = i := by omega
    rw [hsub]; have := nat_le_two_pow_sub_one i; omega
  rw [levyIter_getElem_eq_of_le hjn hm_j]
  change (levyIter j)[i - 1]'hm_j = (levyIter (i - 1))[i - 1]'hi_le
  by_cases hij : j ≤ i - 1
  · exact (levyIter_isPrefix hij).getElem hm_j
  · exact levyIter_getElem_eq_of_le (j := i - 1) (n := j) (by omega) hi_le

/-- Apex vertex erected on the oriented segment `P → Q` forming an isosceles right triangle
(`primefactors.tex:551–575`, `levy_iteration5.png`). -/
@[expose] noncomputable def levyMidpoint (P Q : ℂ) : ℂ :=
  (P + Q) / 2 + Complex.I * (Q - P) / 2

/-- One geometric subdivision step on a polygonal vertex list in `ℂ`, inserting `levyMidpoint P Q`
between every consecutive pair `P, Q`. -/
@[expose] noncomputable def levySubdivide : List ℂ → List ℂ
  | [] => []
  | [P] => [P]
  | P :: Q :: rest => P :: levyMidpoint P Q :: levySubdivide (Q :: rest)

/-- Vertex list in `ℂ` of the `n`-th geometric iteration of the Lévy Dragon from `[0, 1]`. -/
@[expose] noncomputable def levyCurve : ℕ → List ℂ
  | 0 => [0, 1]
  | n + 1 => levySubdivide (levyCurve n)

/-- Length of `levySubdivide pts`. -/
@[simp]
theorem levySubdivide_length (pts : List ℂ) :
    (levySubdivide pts).length = 2 * pts.length - 1 := by
  induction pts with
  | nil => rfl
  | cons P rest ih =>
    cases rest with
    | nil => rfl
    | cons Q rest =>
      simp only [levySubdivide, List.length_cons] at ih ⊢; omega

/-- Length of `levyCurve n`: `(levyCurve n).length = 2 ^ n + 1`. -/
@[simp]
theorem levyCurve_length (n : ℕ) : (levyCurve n).length = 2 ^ n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [levyCurve, levySubdivide_length, ih, pow_succ']; omega

/-- Consecutive edge displacement vectors of a polygonal vertex list in `ℂ`. -/
@[expose] def edgeVectors : List ℂ → List ℂ
  | [] => []
  | [_] => []
  | P :: Q :: rest => (Q - P) :: edgeVectors (Q :: rest)

/-- One subdivision step on oriented edge-angle pairs `(e, ang)`. -/
@[expose] noncomputable def subdivideOrientedEdges : List (ℂ × ℤ) → List (ℂ × ℤ)
  | [] => []
  | (e, ang) :: es =>
    (((1 + Complex.I) / 2) * e, ang + 1) ::
      (((1 - Complex.I) / 2) * e, ang - 1) :: subdivideOrientedEdges es

/-- Oriented edges `(e, ang)` of `levyCurve n`, tracking each edge's counterclockwise angle `ang`
in multiples of `π / 4`. -/
@[expose] noncomputable def levyOrientedEdges : ℕ → List (ℂ × ℤ)
  | 0 => [(1, 0)]
  | n + 1 => subdivideOrientedEdges (levyOrientedEdges n)

/-- Interior counterclockwise 90-degree turn counts between consecutive tracked edges. -/
@[expose] def orientedTurnCounts : List (ℂ × ℤ) → List ℕ
  | [] => []
  | [_] => []
  | (_, ang₁) :: (e₂, ang₂) :: rest =>
    Int.toNat ((8 + ang₂ - ang₁) / 2) :: orientedTurnCounts ((e₂, ang₂) :: rest)

private def ValidOrientedChain : List (ℂ × ℤ) → Prop
  | [] => True
  | [(e, _)] => e ≠ 0
  | (e₁, ang₁) :: (e₂, ang₂) :: rest =>
    e₁ ≠ 0 ∧ (∃ t : ℕ, ang₂ - ang₁ = 2 * (t : ℤ) - 8) ∧
      e₂ / e₁ = Complex.I ^ Int.toNat ((8 + ang₂ - ang₁) / 2) ∧
      ValidOrientedChain ((e₂, ang₂) :: rest)

private theorem levyMidpoint_sub_left (P Q : ℂ) :
    levyMidpoint P Q - P = ((1 + Complex.I) / 2) * (Q - P) := by simp only [levyMidpoint]; ring

private theorem right_sub_levyMidpoint (P Q : ℂ) :
    Q - levyMidpoint P Q = ((1 - Complex.I) / 2) * (Q - P) := by simp only [levyMidpoint]; ring

private theorem levySubdivide_cons_head (P : ℂ) (rest : List ℂ) :
    ∃ tail, levySubdivide (P :: rest) = P :: tail := by
  cases rest with | nil => exact ⟨[], rfl⟩ | cons Q rest => exact ⟨_, rfl⟩

private theorem edgeVectors_levySubdivide (pts : List ℂ) :
    edgeVectors (levySubdivide pts) =
      (edgeVectors pts).flatMap
        (fun e ↦ [((1 + Complex.I) / 2) * e, ((1 - Complex.I) / 2) * e]) := by
  induction pts with
  | nil => rfl
  | cons P rest ih =>
    cases rest with
    | nil => rfl
    | cons Q rest =>
      obtain ⟨tail, htail⟩ := levySubdivide_cons_head Q rest
      simp only [levySubdivide, htail, edgeVectors, List.flatMap_cons, List.cons_append,
        List.nil_append, levyMidpoint_sub_left, right_sub_levyMidpoint] at ih ⊢; rw [ih]

private theorem levyOrientedEdges_fst (n : ℕ) :
    (levyOrientedEdges n).map Prod.fst = edgeVectors (levyCurve n) := by
  induction n with
  | zero => simp [levyOrientedEdges, levyCurve, edgeVectors]
  | succ n ih =>
    simp only [levyOrientedEdges, levyCurve, edgeVectors_levySubdivide, ← ih]
    generalize levyOrientedEdges n = es
    induction es with
    | nil => rfl
    | cons p es ihes => rcases p with ⟨e, ang⟩; simp [subdivideOrientedEdges, ihes]

private theorem validOrientedChain_subdivide {es : List (ℂ × ℤ)} (h : ValidOrientedChain es) :
    ValidOrientedChain (subdivideOrientedEdges es) := by
  have h1p : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (by linear_combination 2 * h0 : (1 + Complex.I : ℂ) = 0)
    simp at him
  have h1m : ((1 - Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (by linear_combination 2 * h0 : (1 - Complex.I : ℂ) = 0)
    simp at him
  have hratio3 : ((1 - Complex.I) / 2 : ℂ) / ((1 + Complex.I) / 2) = Complex.I ^ 3 := by
    have hmul : ((1 - Complex.I) / 2 : ℂ) = ((1 + Complex.I) / 2) * Complex.I ^ 3 := by
      apply Complex.ext <;> simp; ring
    rw [hmul, mul_div_cancel_left₀ _ h1p]
  have hratio_step : ((1 + Complex.I) / 2 : ℂ) / ((1 - Complex.I) / 2) = Complex.I := by
    have hmul : ((1 + Complex.I) / 2 : ℂ) = ((1 - Complex.I) / 2) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hmul, mul_div_cancel_left₀ _ h1m]
  induction es with
  | nil => trivial
  | cons p es ih =>
    rcases p with ⟨e₁, ang₁⟩
    cases es with
    | nil =>
      simp only [ValidOrientedChain] at h; simp only [subdivideOrientedEdges, ValidOrientedChain]
      refine ⟨mul_ne_zero h1p h, ⟨3, by omega⟩, ?_, mul_ne_zero h1m h⟩
      have hidx : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) = 3 := by omega
      rw [hidx, mul_div_mul_right _ _ h, hratio3]
    | cons q rest =>
      rcases q with ⟨e₂, ang₂⟩; rcases h with ⟨he₁, ⟨t, hang⟩, hrat, hrest⟩
      have hsub_rest := ih hrest
      simp only [subdivideOrientedEdges, ValidOrientedChain] at hsub_rest ⊢
      refine ⟨mul_ne_zero h1p he₁, ⟨3, by omega⟩, ?_,
        mul_ne_zero h1m he₁, ⟨t + 1, by omega⟩, ?_, hsub_rest⟩
      · have hidx : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) = 3 := by omega
        rw [hidx, mul_div_mul_right _ _ he₁, hratio3]
      · have hidx1 : Int.toNat ((8 + ang₂ - ang₁) / 2) = t := by omega
        have hidx2 : Int.toNat ((8 + (ang₂ + 1) - (ang₁ - 1)) / 2) = t + 1 := by omega
        rw [hidx1] at hrat; rw [hidx2, pow_succ', ← hrat, mul_div_mul_comm, hratio_step]

private theorem levyOrientedEdges_ne_nil (n : ℕ) : levyOrientedEdges n ≠ [] := by
  induction n with
  | zero => simp [levyOrientedEdges]
  | succ n ih =>
    cases h : levyOrientedEdges n with
    | nil => exact absurd h ih | cons p es => simp [levyOrientedEdges, h, subdivideOrientedEdges]

private theorem levyOrientedEdges_valid (n : ℕ) : ValidOrientedChain (levyOrientedEdges n) := by
  induction n with
  | zero => simp [levyOrientedEdges, ValidOrientedChain]
  | succ n ih => exact validOrientedChain_subdivide ih

private theorem orientedTurnCounts_subdivide {es : List (ℂ × ℤ)} (hne : es ≠ [])
    (h : ValidOrientedChain es) :
    orientedTurnCounts (subdivideOrientedEdges es) = levyStep (orientedTurnCounts es) := by
  induction es with
  | nil => exact absurd rfl hne
  | cons p es ih =>
    rcases p with ⟨e₁, ang₁⟩
    cases es with
    | nil =>
      have hidx : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) = 3 := by omega
      simp [subdivideOrientedEdges, orientedTurnCounts, levyStep, hidx]
    | cons q rest =>
      rcases q with ⟨e₂, ang₂⟩; rcases h with ⟨_, ⟨t, hang⟩, _, hrest⟩
      have hidx1 : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) = 3 := by omega
      have hidx2 : Int.toNat ((8 + (ang₂ + 1) - (ang₁ - 1)) / 2) = t + 1 := by omega
      have hidx0 : Int.toNat ((8 + ang₂ - ang₁) / 2) = t := by omega
      simp only [subdivideOrientedEdges, orientedTurnCounts, levyStep, hidx1, hidx2, hidx0]
      rw [← ih (List.cons_ne_nil _ _) hrest]; rfl

/-- The interior counterclockwise 90-degree turn counts of the `(j + 1)`-th geometric Lévy curve
equal `levyIter j` (`primefactors.tex:574–596`). -/
theorem levyCurve_orientedTurnCounts_eq_levyIter (j : ℕ) :
    orientedTurnCounts (levyOrientedEdges (j + 1)) = levyIter j := by
  induction j with
  | zero => simp [levyOrientedEdges, subdivideOrientedEdges, orientedTurnCounts, levyIter]
  | succ j ih =>
    rw [levyOrientedEdges, orientedTurnCounts_subdivide (levyOrientedEdges_ne_nil (j + 1))
      (levyOrientedEdges_valid (j + 1)), ih, levyIter]

private theorem orientedTurnCounts_length (es : List (ℂ × ℤ)) :
    (orientedTurnCounts es).length = es.length - 1 := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    cases es with
    | nil => rfl
    | cons q rest => simp [orientedTurnCounts] at ih ⊢; omega

private theorem edgeVectors_length (pts : List ℂ) :
    (edgeVectors pts).length = pts.length - 1 := by
  induction pts with
  | nil => rfl
  | cons P rest ih =>
    cases rest with
    | nil => rfl
    | cons Q rest => simp [edgeVectors] at ih ⊢; omega

private theorem validOrientedChain_getElem {es : List (ℂ × ℤ)} (h : ValidOrientedChain es)
    (k : ℕ) (hk : k + 1 < es.length) :
    es[k].1 ≠ 0 ∧ es[k + 1].1 ≠ 0 ∧
      es[k + 1].1 / es[k].1 =
        Complex.I ^ ((orientedTurnCounts es)[k]'(by rw [orientedTurnCounts_length]; omega)) := by
  induction es generalizing k with
  | nil => simp at hk
  | cons p es ih =>
    rcases p with ⟨e₁, ang₁⟩
    cases es with
    | nil => simp at hk
    | cons q rest =>
      rcases q with ⟨e₂, ang₂⟩; rcases h with ⟨he₁, _, hrat, hrest⟩
      cases k with
      | zero =>
        have he₂ : e₂ ≠ 0 := by
          cases rest with | nil => exact hrest | cons r rest' => exact hrest.1
        exact ⟨he₁, he₂, hrat⟩
      | succ k =>
        have hk' : k + 1 < ((e₂, ang₂) :: rest).length := by
          simp only [List.length_cons] at hk ⊢; omega
        exact ih hrest k hk'

private theorem edgeVectors_getElem (pts : List ℂ) (k : ℕ) (hk : k + 1 < pts.length) :
    (edgeVectors pts)[k]'(by rw [edgeVectors_length]; omega) = pts[k + 1] - pts[k] := by
  induction pts generalizing k with
  | nil => simp at hk
  | cons P rest ih =>
    cases rest with
    | nil => simp at hk
    | cons Q rest =>
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : k + 1 < (Q :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
        exact ih k hk'

/-- At every interior vertex `k + 1` of `levyCurve (j + 1)`, the incoming edge vector `V - P` is
nonzero and the outgoing edge vector `Q - V` equals `Complex.I ^ (levyIter j)[k] * (V - P)`. -/
theorem levyCurve_interior_edge_ratio (j k : ℕ) (hk : k < (levyIter j).length) :
    let pts := levyCurve (j + 1)
    have hk2 : k + 2 < pts.length := by
      dsimp only [pts]
      have hor := orientedTurnCounts_length (levyOrientedEdges (j + 1))
      rw [levyCurve_orientedTurnCounts_eq_levyIter] at hor
      have hf := congrArg List.length (levyOrientedEdges_fst (j + 1))
      rw [List.length_map, edgeVectors_length] at hf; omega
    pts[k + 1] - pts[k] ≠ 0 ∧
      pts[k + 2] - pts[k + 1] = Complex.I ^ ((levyIter j)[k]) * (pts[k + 1] - pts[k]) := by
  intro pts hk2
  have hk1 : k + 1 < (levyOrientedEdges (j + 1)).length := by
    have hor := orientedTurnCounts_length (levyOrientedEdges (j + 1))
    rw [levyCurve_orientedTurnCounts_eq_levyIter] at hor; omega
  obtain ⟨he1, _, hrat⟩ := validOrientedChain_getElem (levyOrientedEdges_valid (j + 1)) k hk1
  have hf : (levyOrientedEdges (j + 1)).map Prod.fst = edgeVectors pts :=
    levyOrientedEdges_fst (j + 1)
  have hlen_e : (edgeVectors pts).length = (levyOrientedEdges (j + 1)).length := by
    rw [← hf, List.length_map]
  have he_k : (levyOrientedEdges (j + 1))[k].1 = pts[k + 1] - pts[k] := by
    have h1 := congrArg (fun l : List ℂ ↦ l[k]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk1),
      List.getElem?_eq_getElem (by omega : k < (edgeVectors pts).length),
      Option.map_some, Option.some.injEq] at h1
    rw [h1, edgeVectors_getElem pts k (by omega)]
  have he_k1 : (levyOrientedEdges (j + 1))[k + 1].1 = pts[k + 2] - pts[k + 1] := by
    have h1 := congrArg (fun l : List ℂ ↦ l[k + 1]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem (by omega : k + 1 < (edgeVectors pts).length),
      Option.map_some, Option.some.injEq] at h1
    rw [h1, edgeVectors_getElem pts (k + 1) hk2]
  have hturn : (orientedTurnCounts (levyOrientedEdges (j + 1)))[k]'(by
      rw [levyCurve_orientedTurnCounts_eq_levyIter]; exact hk) = (levyIter j)[k] := by
    simp [levyCurve_orientedTurnCounts_eq_levyIter]
  rw [he_k] at he1 hrat; rw [he_k1, hturn] at hrat
  exact ⟨he1, (div_eq_iff he1).mp hrat⟩

/-! ### Theorem 15: Identification of `levyTurnSeq` with `padicValSeq 2 (8 * i)` -/

/-- At 1-based index `i = 2 ^ j * o` (`Odd o`, `1 ≤ i ≤ 2 ^ (n + 1) - 1`), `(levyIter n)[i - 1]`
equals `3 + j` (`primefactors.tex:620–635`). -/
theorem levyIter_getElem_two_pow_mul_odd (j o n : ℕ) (ho : Odd o)
    (hbound : 2 ^ j * o ≤ 2 ^ (n + 1) - 1) :
    (levyIter n)[2 ^ j * o - 1]'(by
      rw [levyIter_length]
      have := Nat.mul_pos (Nat.one_le_two_pow (n := j)) ho.pos; omega) = 3 + j := by
  induction j generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := ho
    simp only [pow_zero, one_mul, add_zero]
    cases n with
    | zero => simp only [zero_add, pow_one] at hbound; have hm0 : m = 0 := by omega
              subst hm0; rfl
    | succ n =>
      have hm : 2 * m < (levyStep (levyIter n)).length := by
        rw [levyStep_length, levyIter_length]; have := Nat.one_le_two_pow (n := n + 1); omega
      simpa [levyIter] using levyStep_getElem_two_mul (levyIter n) m hm
  | succ j ih =>
    have ho_pos : 1 ≤ o := ho.pos
    have hprod_pos : 1 ≤ 2 ^ j * o := Nat.mul_pos Nat.one_le_two_pow ho_pos
    have h1 : 2 ^ (j + 1) * o = 2 * (2 ^ j * o) := by rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp only [zero_add, pow_one] at hbound; omega
    | succ n =>
      have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
      have hbound' : 2 ^ j * o ≤ 2 ^ (n + 1) - 1 := by omega
      let m : ℕ := 2 ^ j * o - 1
      have hm_lt : m < (levyIter n).length := by rw [levyIter_length]; omega
      have hidx : 2 ^ (j + 1) * o - 1 = 2 * m + 1 := by dsimp [m]; omega
      simp only [levyIter, hidx]
      rw [levyStep_getElem_two_mul_add_one (levyIter n) m hm_lt, ih n hbound']; ring

/-- Every `i`-th term of the Lévy Dragon turn sequence equals `3 + v_2(i)`
(`primefactors.tex:632–636`). -/
theorem levyTurnSeq_eq_three_add_padicVal (i : ℕ+) :
    levyTurnSeq i = 3 + padicValSeq 2 i := by
  obtain ⟨j, o, ho, hi_eq⟩ := Nat.exists_eq_two_pow_mul_odd i.ne_zero
  have hval : padicValSeq 2 i = j := by
    rw [padicValSeq_apply, Nat.padicValNat_def, hi_eq,
      Nat.multiplicity_mul (Nat.ne_of_gt (Nat.pow_pos (by decide))) ho.pos.ne',
      multiplicity_base_pow (by decide) j,
      multiplicity_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp ho; omega), add_zero]
  have hbound : 2 ^ j * o ≤ 2 ^ (((i : ℕ) - 1) + 1) - 1 := by
    have hi : 1 ≤ (i : ℕ) := i.pos
    have hsub : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    rw [hsub, ← hi_eq]; exact nat_le_two_pow_sub_one (i : ℕ)
  rw [levyTurnSeq, hval]
  simpa [hi_eq] using levyIter_getElem_two_pow_mul_odd j o ((i : ℕ) - 1) ho hbound

/-- **Theorem 15** (`primefactors.tex:613–637`): The `i`-th term of the Lévy Dragon turn sequence
equals the `8i`-th term of the 2-adic valuation sequence `padicValSeq 2`. -/
theorem levyTurnSeq_eq_padicVal_eight_mul (i : ℕ+) :
    levyTurnSeq i = padicValSeq 2 ⟨8 * (i : ℕ), Nat.mul_pos (by decide) i.pos⟩ := by
  have h8 : 8 * (i : ℕ) = 2 ^ 3 * (i : ℕ) := by ring
  rw [levyTurnSeq_eq_three_add_padicVal, padicValSeq_apply,
    padicValSeq_apply 2 ⟨8 * (i : ℕ), Nat.mul_pos (by decide) i.pos⟩]
  dsimp
  rw [Nat.padicValNat_def, Nat.padicValNat_def, h8,
    Nat.multiplicity_mul (by decide) i.ne_zero, multiplicity_base_pow (by decide) 3]

/-- Corollary (`primefactors.tex:544–549`, `639`): Every `8 * k`-th vertex of the right-angle
turtle walk for `padicValSeq 2` equals `4` times the `k`-th vertex of the right-angle turtle walk
for the Lévy Dragon turn sequence `levyTurnSeq`. -/
theorem turtleWalk_padicVal_two_eight_mul_eq_levy (N k : ℕ) (hk : k ≤ N) :
    turtleWalkRightAngle (padicValSeq 2) (8 * N)
        ⟨8 * k, Nat.lt_succ_of_le (Nat.mul_le_mul_left 8 hk)⟩ =
      4 * turtleWalkRightAngle levyTurnSeq N ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [turtleWalkRightAngle_padicVal_two_eight_mul N k hk]
  congr 2; funext i; exact (levyTurnSeq_eq_padicVal_eight_mul i).symm

private theorem levyCurve_head_two (n : ℕ) :
    ∃ q rest, levyCurve n = 0 :: q :: rest ∧ q = ((1 + Complex.I) / 2) ^ n := by
  induction n with
  | zero => exact ⟨1, [], rfl, (pow_zero _).symm⟩
  | succ n ih =>
    rcases ih with ⟨q, rest, hcurve, rfl⟩
    refine ⟨levyMidpoint 0 (((1 + Complex.I) / 2) ^ n),
      levySubdivide (((1 + Complex.I) / 2) ^ n :: rest), ?_, ?_⟩
    · simp only [levyCurve, hcurve, levySubdivide]
    · simp only [levyMidpoint, zero_add, sub_zero]
      rw [pow_succ']; ring

/-- Every vertex of the geometric bisection curve `levyCurve (j + 1)` equals
`((1 + Complex.I) / 2) ^ (j + 1)` times the corresponding vertex of `turtleWalkRightAngle` for
the turn sequence `levyTurnSeq` (`primefactors.tex:551–639`). -/
theorem levyCurve_getElem_eq_scaled_turtleWalk (j k : ℕ)
    (hk : k < (levyCurve (j + 1)).length) :
    (levyCurve (j + 1))[k]'hk =
      ((1 + Complex.I) / 2) ^ (j + 1) *
        turtleWalkRightAngle levyTurnSeq (2 ^ (j + 1))
          ⟨k, lt_of_lt_of_eq hk (levyCurve_length (j + 1))⟩ := by
  let pts := levyCurve (j + 1)
  let c : ℂ := ((1 + Complex.I) / 2) ^ (j + 1)
  have hmain : ∀ m : ℕ,
      (∀ hm : m < pts.length,
        pts[m]'hm = c * (turtleStateRightAngle levyTurnSeq m).1) ∧
      (∀ hm1 : m + 1 < pts.length,
        pts[m + 1]'hm1 - pts[m]'(Nat.lt_of_succ_lt hm1) =
          c * (turtleStateRightAngle levyTurnSeq m).2) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨q, rest, hcurve, hq⟩ := levyCurve_head_two (j + 1)
      refine ⟨fun hm ↦ ?_, fun hm1 ↦ ?_⟩
      · simp only [pts, hcurve, List.getElem_cons_zero, turtleStateRightAngle, mul_zero]
      · simp only [pts, hcurve, List.getElem_cons_succ, List.getElem_cons_zero, hq,
          sub_zero, turtleStateRightAngle, mul_one, c]
    | succ m ih =>
      obtain ⟨ih_pos, ih_edge⟩ := ih
      refine ⟨fun hm ↦ ?_, fun hm1 ↦ ?_⟩
      · have hprev_edge := ih_edge hm
        have hprev_pos := ih_pos (Nat.lt_of_succ_lt hm)
        calc pts[m + 1]'hm
            = pts[m]'(Nat.lt_of_succ_lt hm) +
                (pts[m + 1]'hm - pts[m]'(Nat.lt_of_succ_lt hm)) := by ring
          _ = c * (turtleStateRightAngle levyTurnSeq m).1 +
                c * (turtleStateRightAngle levyTurnSeq m).2 := by rw [hprev_edge, hprev_pos]
          _ = c * (turtleStateRightAngle levyTurnSeq (m + 1)).1 := by
              simp only [turtleStateRightAngle]; ring
      · have hlen : pts.length = 2 ^ (j + 1) + 1 := levyCurve_length (j + 1)
        have hm_iter : m < (levyIter j).length := by rw [levyIter_length]; omega
        have hratio := (levyCurve_interior_edge_ratio j m hm_iter).2
        have hm_bound : m + 1 ≤ 2 ^ (j + 1) - 1 := by rw [levyIter_length] at hm_iter; omega
        have hturn : (levyIter j)[m]'hm_iter = levyTurnSeq ⟨m + 1, Nat.succ_pos m⟩ := by
          simpa using
            levyIter_getElem_eq_levyTurnSeq (le_rfl : j ≤ j) (Nat.succ_pos m) hm_bound
        have hprev_edge := ih_edge (Nat.lt_of_succ_lt hm1)
        calc pts[m + 2]'hm1 - pts[m + 1]'(Nat.lt_of_succ_lt hm1)
            = Complex.I ^ (levyIter j)[m]'hm_iter *
                (pts[m + 1]'(Nat.lt_of_succ_lt hm1) -
                  pts[m]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hm1))) := hratio
          _ = Complex.I ^ levyTurnSeq ⟨m + 1, Nat.succ_pos m⟩ *
                (c * (turtleStateRightAngle levyTurnSeq m).2) := by
              rw [hturn, hprev_edge]
          _ = c * (turtleStateRightAngle levyTurnSeq (m + 1)).2 := by
              simp only [turtleStateRightAngle]; ring
  simpa [turtleWalkRightAngle_apply, pts, c] using (hmain k).1 hk

private theorem turtleStateRightAngle_snd_norm (a : ℕ+ → ℕ) (m : ℕ) :
    ‖(turtleStateRightAngle a m).2‖ = 1 := by
  induction m with
  | zero => simp [turtleStateRightAngle]
  | succ m ih => simp [turtleStateRightAngle, ih]

/-- Within each 8-step spike block of `padicValSeq 2`, every intermediate vertex lies within
distance `4` of the block's entry vertex (`spike.png`, `primefactors.tex:639`), so the spike
deviations stay bounded across iterations. -/
theorem turtleWalk_padicVal_two_block_dist_le (k r : ℕ) (hr : r ≤ 8) :
    ‖turtleWalkRightAngle (padicValSeq 2) (8 * (k + 1))
        ⟨8 * k + r, Nat.lt_succ_of_le (by omega)⟩ -
      turtleWalkRightAngle (padicValSeq 2) (8 * (k + 1))
        ⟨8 * k, Nat.lt_succ_of_le (by omega)⟩‖ ≤ 4 := by
  simp only [turtleWalkRightAngle_apply]
  have hd : ‖(turtleStateRightAngle (padicValSeq 2) (8 * k)).2‖ = 1 :=
    turtleStateRightAngle_snd_norm (padicValSeq 2) (8 * k)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := padicVal_two_eight_block_states k
  have h8 : 8 * k + 8 = 8 * (k + 1) := by omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
      r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [s1]; simp [hd]
  · rw [s2]; simp [add_sub_cancel_left, hd]; norm_num
  · rw [s3, add_sub_cancel_left, norm_mul, hd, mul_one]
    calc ‖(2 + Complex.I : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = 3 := by simp [Complex.norm_I]; norm_num
      _ ≤ 4 := by norm_num
  · rw [s4, add_sub_cancel_left, norm_mul, hd, mul_one]
    calc ‖(2 + 2 * Complex.I : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖2 * Complex.I‖ := norm_add_le _ _
      _ = 4 := by simp [Complex.norm_I]; norm_num
  · rw [s5, add_sub_cancel_left, norm_mul, hd, mul_one]
    calc ‖(2 + Complex.I : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = 3 := by simp [Complex.norm_I]; norm_num
      _ ≤ 4 := by norm_num
  · rw [s6]; simp [add_sub_cancel_left, hd]; norm_num
  · rw [s7]; simp [add_sub_cancel_left, hd]; norm_num
  · rw [h8, s8]; simp [add_sub_cancel_left, hd]

end Papers.arxiv_2502_15743
