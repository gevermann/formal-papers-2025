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

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cyclic Binary Cellular Automata, the Corrected BFO Rule, Boxes, and Switches

Foundational definitions and basic APIs for cyclic binary cellular automata on `ZMod n`, the
parity problem, the corrected radius-4 BFO local rule via its twelve active transitions
`T₁, …, T₁₂`, the seven AT-pair domain patterns and their regular/box refinements, and the
box/switch decomposition of non-homogeneous configurations.

## Main declarations

* `Papers.arxiv_2501_08684.Config`: binary cyclic configurations `ZMod n → Bool`.
* `Papers.arxiv_2501_08684.constConfig`, `Papers.arxiv_2501_08684.IsHomogeneous`:
  homogeneous configurations and predicates.
* `Papers.arxiv_2501_08684.parity`, `Papers.arxiv_2501_08684.parityBool`: parity in `ZMod 2`
  and `Bool`.
* `Papers.arxiv_2501_08684.cyclicWindow`, `Papers.arxiv_2501_08684.cyclicCA`,
  `Papers.arxiv_2501_08684.toTwoSided`, `Papers.arxiv_2501_08684.toTwoSided_cyclicCA`:
  radius-`r` cyclic cellular automata and their identification with `Dynamics.twoSidedCA` on
  periodic bi-infinite sequences.
* `Papers.arxiv_2501_08684.SolvesParityProblem`: formal definition of solving the parity problem
  over all odd-length cyclic grids.
* `Papers.arxiv_2501_08684.at1` .. `Papers.arxiv_2501_08684.at12`,
  `Papers.arxiv_2501_08684.bfoFlip`, `Papers.arxiv_2501_08684.bfoLocalRule`,
  `Papers.arxiv_2501_08684.bfoRule`: the corrected BFO local rule and global cyclic rule.
* `Papers.arxiv_2501_08684.HasD12` .. `Papers.arxiv_2501_08684.HasD912b`: domain predicates
  for the seven AT pairs and their refinements.
* `Papers.arxiv_2501_08684.IsBox`, `Papers.arxiv_2501_08684.InBox`,
  `Papers.arxiv_2501_08684.HasBSwitch`, `Papers.arxiv_2501_08684.HasRSwitch`,
  `Papers.arxiv_2501_08684.HasSwitch`, `Papers.arxiv_2501_08684.switchCount`,
  `Papers.arxiv_2501_08684.isHomogeneous_iff_switchCount_eq_zero`: box/switch framework and
  homogeneity characterization.
* Concrete space-time trajectory verifications matching the paper's examples.

## Source correspondence

Corresponds to Section 2 of `cellular_automata_can_really_solve_the_parity_problem_ver2.tex`
(`arXiv:2501.08684`):
- Cyclic grids, configurations, homogeneous configurations, parity, cyclic global rule, and
  `SolvesParityProblem` (unlabelled Definition 1).
- Table `\label{tab}`, Table `\label{SevenATpairs}`, Table `\label{tab-2}`: active transitions
  `at1`..`at12`, `bfoLocalRule`, `bfoRule`, and domain predicates.
- Definitions of box and switches, Proposition `\label{prop:hom=0}`
  (`isHomogeneous_iff_switchCount_eq_zero`).
- Figures `\label{fig:ts-diagram}` and `\label{fig:example}` concrete orbit verifications.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08684

/-! ### Configurations, parity, and cyclic cellular automata -/

section CyclicCA

/-- A binary configuration on the `n`-cell cyclic grid `ZMod n`. -/
abbrev Config (n : ℕ) : Type := ZMod n → Bool

/-- The constant (homogeneous) configuration with state `b` at every cell. -/
def constConfig (n : ℕ) (b : Bool) : Config n := fun _ ↦ b

/-- Definitional expansion of `constConfig`. -/
theorem constConfig_def (n : ℕ) (b : Bool) :
    constConfig n b = fun _ ↦ b := rfl

/-- Pointwise evaluation of `constConfig`. -/
@[simp, grind =]
theorem constConfig_apply (n : ℕ) (b : Bool) (i : ZMod n) :
    constConfig n b i = b := rfl

/-- A configuration is homogeneous if it is everywhere `false` (`0`) or everywhere `true` (`1`). -/
def IsHomogeneous {n : ℕ} (x : Config n) : Prop :=
  x = constConfig n false ∨ x = constConfig n true

/-- Definitional characterization of `IsHomogeneous`. -/
theorem isHomogeneous_def {n : ℕ} (x : Config n) :
    IsHomogeneous x ↔ x = constConfig n false ∨ x = constConfig n true := Iff.rfl

/-- Characterization of `IsHomogeneous` via constant pairwise values. -/
theorem isHomogeneous_iff_forall_eq {n : ℕ} (x : Config n) :
    IsHomogeneous x ↔ ∀ i j : ZMod n, x i = x j := by
  constructor
  · rintro (rfl | rfl) i j <;> rfl
  · intro h
    cases h0 : x 0 with
    | false =>
      left
      funext i
      rw [constConfig_apply, h i 0, h0]
    | true =>
      right
      funext i
      rw [constConfig_apply, h i 0, h0]

/-- Characterization of `IsHomogeneous` via adjacent cell equality on `ZMod n`. -/
theorem isHomogeneous_iff_forall_succ_eq {n : ℕ} [NeZero n] (x : Config n) :
    IsHomogeneous x ↔ ∀ i : ZMod n, x i = x (i + 1) := by
  constructor
  · intro hx i
    exact (isHomogeneous_iff_forall_eq x).mp hx i (i + 1)
  · intro h
    rw [isHomogeneous_iff_forall_eq]
    have hnat : ∀ (k : ℕ) (i : ZMod n), x i = x (i + (k : ZMod n)) := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [Nat.cast_succ, ← add_assoc, ih i, h (i + (k : ZMod n))]
    intro i j
    have h0i : x 0 = x i := by simpa using hnat i.val 0
    have h0j : x 0 = x j := by simpa using hnat j.val 0
    exact h0i.symm.trans h0j

/-- For any non-homogeneous configuration on `ZMod n`, there is an index where `0` is followed
by `1`. -/
theorem exists_false_true_of_not_isHomogeneous {n : ℕ} [NeZero n] {x : Config n}
    (hx : ¬ IsHomogeneous x) : ∃ i : ZMod n, x i = false ∧ x (i + 1) = true := by
  classical
  by_contra hnone
  push Not at hnone
  have hstep : ∀ i : ZMod n, x i = false → x (i + 1) = false := by
    intro i hi
    have := hnone i hi
    cases h1 : x (i + 1) <;> simp_all
  have hall : ∀ (k : ℕ) (i : ZMod n), x i = false → x (i + (k : ZMod n)) = false := by
    intro k
    induction k with
    | zero => intro i hi; simpa using hi
    | succ k ih =>
      intro i hi
      rw [Nat.cast_succ, ← add_assoc]
      exact hstep _ (ih i hi)
  have hne_false : ∃ i : ZMod n, x i = false := by
    by_contra hno
    push Not at hno
    apply hx
    right
    funext i
    cases hi : x i
    · exact absurd hi (hno i)
    · rfl
  rcases hne_false with ⟨i₀, hi₀⟩
  apply hx
  left
  funext j
  have hdiff : x (i₀ + ((j - i₀).val : ZMod n)) = false := hall (j - i₀).val i₀ hi₀
  simpa using hdiff

/-- The parity of a binary configuration in `ZMod 2`. -/
def parity {n : ℕ} [NeZero n] (x : Config n) : ZMod 2 :=
  ∑ i : ZMod n, if x i then (1 : ZMod 2) else 0

/-- Definitional expansion of `parity`. -/
theorem parity_def {n : ℕ} [NeZero n] (x : Config n) :
    parity x = ∑ i : ZMod n, if x i then (1 : ZMod 2) else 0 := rfl

/-- Boolean parity of a configuration (`true` iff the number of `1`s is odd). -/
def parityBool {n : ℕ} [NeZero n] (x : Config n) : Bool :=
  decide (parity x = 1)

/-- Definitional expansion of `parityBool`. -/
theorem parityBool_def {n : ℕ} [NeZero n] (x : Config n) :
    parityBool x = decide (parity x = 1) := rfl

/-- Parity of a constant configuration on an odd-length grid equals the constant value. -/
@[simp]
theorem parity_constConfig_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (b : Bool) :
    parity (constConfig n b) = if b then (1 : ZMod 2) else 0 := by
  cases b
  · simp [parity_def]
  · simp only [parity_def, constConfig_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
    rcases hn with ⟨k, rfl⟩
    rw [Nat.cast_add, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
    rfl

/-- Boolean parity of a constant configuration on an odd-length grid equals the constant bit. -/
@[simp]
theorem parityBool_constConfig_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (b : Bool) :
    parityBool (constConfig n b) = b := by
  rw [parityBool_def, parity_constConfig_of_odd hn b]
  cases b <;> decide

/-- Centered radius-`r` cyclic neighborhood window of `x` at cell `i : ZMod n`. -/
def cyclicWindow (r : ℕ) {n : ℕ} (x : Config n) (i : ZMod n) (k : Fin (2 * r + 1)) : Bool :=
  x (i + (k.1 : ℤ) - (r : ℤ))

/-- Definitional expansion of `cyclicWindow`. -/
theorem cyclicWindow_def (r : ℕ) {n : ℕ} (x : Config n) (i : ZMod n) :
    cyclicWindow r x i = fun k : Fin (2 * r + 1) ↦ x (i + (k.1 : ℤ) - (r : ℤ)) := rfl

/-- Coordinate evaluation of `cyclicWindow`. -/
@[simp, grind =]
theorem cyclicWindow_apply (r : ℕ) {n : ℕ} (x : Config n) (i : ZMod n) (k : Fin (2 * r + 1)) :
    cyclicWindow r x i k = x (i + (k.1 : ℤ) - (r : ℤ)) := rfl

/-- Evaluating `cyclicWindow` of radius `4` at the center index `4` gives `x i`. -/
theorem cyclicWindow_four_center {n : ℕ} (x : Config n) (i : ZMod n) :
    cyclicWindow 4 x i 4 = x i := by
  simp [cyclicWindow_apply]

/-- Global cellular automaton map on `Config n` induced by a radius-`r` local rule `f`. -/
def cyclicCA (r : ℕ) (f : (Fin (2 * r + 1) → Bool) → Bool) {n : ℕ} (x : Config n) : Config n :=
  fun i ↦ f (cyclicWindow r x i)

/-- Definitional expansion of `cyclicCA`. -/
theorem cyclicCA_def (r : ℕ) (f : (Fin (2 * r + 1) → Bool) → Bool) {n : ℕ} (x : Config n) :
    cyclicCA r f x = fun i ↦ f (cyclicWindow r x i) := rfl

/-- Pointwise evaluation of `cyclicCA`. -/
@[simp, grind =]
theorem cyclicCA_apply (r : ℕ) (f : (Fin (2 * r + 1) → Bool) → Bool) {n : ℕ} (x : Config n)
    (i : ZMod n) :
    cyclicCA r f x i = f (cyclicWindow r x i) := rfl

/-- Periodic lift of a cyclic configuration `ZMod n → Bool` to a bi-infinite sequence `ℤ → Bool`.
-/
def toTwoSided {n : ℕ} (x : Config n) (k : ℤ) : Bool := x (k : ZMod n)

/-- Definitional expansion of `toTwoSided`. -/
theorem toTwoSided_def {n : ℕ} (x : Config n) :
    toTwoSided x = fun k : ℤ ↦ x (k : ZMod n) := rfl

/-- Pointwise evaluation of `toTwoSided`. -/
@[simp, grind =]
theorem toTwoSided_apply {n : ℕ} (x : Config n) (k : ℤ) :
    toTwoSided x k = x (k : ZMod n) := rfl

/-- Lifting `cyclicCA` to `ℤ → Bool` coincides with `Dynamics.twoSidedCA`. -/
theorem toTwoSided_cyclicCA (r : ℕ) (f : (Fin (2 * r + 1) → Bool) → Bool) {n : ℕ}
    (x : Config n) :
    toTwoSided (cyclicCA r f x) = Dynamics.twoSidedCA r f (toTwoSided x) := by
  funext j
  simp only [toTwoSided_apply, cyclicCA_apply, Dynamics.twoSidedCA_apply]
  congr 1
  funext k
  simp only [cyclicWindow_apply, Dynamics.twoSidedWindow_apply, toTwoSided_apply]
  congr 1
  push_cast
  ring

/-- A radius-`r` local rule `f` solves the parity problem if every odd-length cyclic configuration
converges in finite time to the homogeneous configuration of its parity (`0` or `1`). -/
def SolvesParityProblem (r : ℕ) (f : (Fin (2 * r + 1) → Bool) → Bool) : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ x : Config n,
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (cyclicCA r f)^[t] x = constConfig n (parityBool x)

/-- Definitional characterization of `SolvesParityProblem`. -/
theorem solvesParityProblem_def (r : ℕ) (f : (Fin (2 * r + 1) → Bool) → Bool) :
    SolvesParityProblem r f ↔
      ∀ (n : ℕ) [NeZero n], Odd n → ∀ x : Config n,
        ∃ t₀ : ℕ, ∀ t ≥ t₀, (cyclicCA r f)^[t] x = constConfig n (parityBool x) := Iff.rfl

end CyclicCA

/-! ### Active transitions and the corrected BFO rule -/

section BFORule

/-- Active transition `T₁`: `[• 1 1 1 0 0 • • •]`. -/
def at1 (w : Fin 9 → Bool) : Bool :=
  (w 1 && w 2 && w 3) && (!w 4 && !w 5)

/-- Active transition `T₂`: `[1 1 1 0 0 • • • •]`. -/
def at2 (w : Fin 9 → Bool) : Bool :=
  (w 0 && w 1 && w 2) && (!w 3 && !w 4)

/-- Active transition `T₃`: `[• 0 0 1 0 0 • • •]`. -/
def at3 (w : Fin 9 → Bool) : Bool :=
  (!w 1 && !w 2 && w 3) && (!w 4 && !w 5)

/-- Active transition `T₄`: `[0 0 1 0 0 • • • •]`. -/
def at4 (w : Fin 9 → Bool) : Bool :=
  (!w 0 && !w 1 && w 2) && (!w 3 && !w 4)

/-- Active transition `T₅`: `[• • • 0 1 1 0 • •]`. -/
def at5 (w : Fin 9 → Bool) : Bool :=
  !w 3 && w 4 && w 5 && !w 6

/-- Active transition `T₆`: `[• • 0 1 1 0 • • •]`. -/
def at6 (w : Fin 9 → Bool) : Bool :=
  !w 2 && w 3 && w 4 && !w 5

/-- Corrected active transition `T₇`: `[• 0 0 1 0 1 0 • •]`. -/
def at7 (w : Fin 9 → Bool) : Bool :=
  (!w 1 && !w 2 && w 3) && (!w 4 && w 5 && !w 6)

/-- Corrected active transition `T₈`: `[• • 0 0 1 0 1 0 •]`. -/
def at8 (w : Fin 9 → Bool) : Bool :=
  (!w 2 && !w 3 && w 4) && (!w 5 && w 6 && !w 7)

/-- Active transition `T₉`: `[• • • 1 1 1 0 1 •]`. -/
def at9 (w : Fin 9 → Bool) : Bool :=
  (w 3 && w 4 && w 5) && (!w 6 && w 7)

/-- Active transition `T₁₀`: `[1 1 1 0 1 0 • • •]`. -/
def at10 (w : Fin 9 → Bool) : Bool :=
  (w 0 && w 1 && w 2) && (!w 3 && w 4 && !w 5)

/-- Active transition `T₁₁`: `[1 1 1 0 1 1 1 • •]`. -/
def at11 (w : Fin 9 → Bool) : Bool :=
  (w 0 && w 1 && w 2) && (!w 3 && w 4 && w 5 && w 6)

/-- Active transition `T₁₂`: `[• • 1 1 1 0 1 1 0]`. -/
def at12 (w : Fin 9 → Bool) : Bool :=
  (w 2 && w 3 && w 4) && (!w 5 && w 6 && w 7 && !w 8)

/-- Definitional expansion of `at1`. -/
theorem at1_def (w : Fin 9 → Bool) :
    at1 w = ((w 1 && w 2 && w 3) && (!w 4 && !w 5)) := rfl

/-- Definitional expansion of `at2`. -/
theorem at2_def (w : Fin 9 → Bool) :
    at2 w = ((w 0 && w 1 && w 2) && (!w 3 && !w 4)) := rfl

/-- Definitional expansion of `at3`. -/
theorem at3_def (w : Fin 9 → Bool) :
    at3 w = ((!w 1 && !w 2 && w 3) && (!w 4 && !w 5)) := rfl

/-- Definitional expansion of `at4`. -/
theorem at4_def (w : Fin 9 → Bool) :
    at4 w = ((!w 0 && !w 1 && w 2) && (!w 3 && !w 4)) := rfl

/-- Definitional expansion of `at5`. -/
theorem at5_def (w : Fin 9 → Bool) :
    at5 w = (!w 3 && w 4 && w 5 && !w 6) := rfl

/-- Definitional expansion of `at6`. -/
theorem at6_def (w : Fin 9 → Bool) :
    at6 w = (!w 2 && w 3 && w 4 && !w 5) := rfl

/-- Definitional expansion of `at7`. -/
theorem at7_def (w : Fin 9 → Bool) :
    at7 w = ((!w 1 && !w 2 && w 3) && (!w 4 && w 5 && !w 6)) := rfl

/-- Definitional expansion of `at8`. -/
theorem at8_def (w : Fin 9 → Bool) :
    at8 w = ((!w 2 && !w 3 && w 4) && (!w 5 && w 6 && !w 7)) := rfl

/-- Definitional expansion of `at9`. -/
theorem at9_def (w : Fin 9 → Bool) :
    at9 w = ((w 3 && w 4 && w 5) && (!w 6 && w 7)) := rfl

/-- Definitional expansion of `at10`. -/
theorem at10_def (w : Fin 9 → Bool) :
    at10 w = ((w 0 && w 1 && w 2) && (!w 3 && w 4 && !w 5)) := rfl

/-- Definitional expansion of `at11`. -/
theorem at11_def (w : Fin 9 → Bool) :
    at11 w = ((w 0 && w 1 && w 2) && (!w 3 && w 4 && w 5 && w 6)) := rfl

/-- Definitional expansion of `at12`. -/
theorem at12_def (w : Fin 9 → Bool) :
    at12 w = ((w 2 && w 3 && w 4) && (!w 5 && w 6 && w 7 && !w 8)) := rfl

/-- Whether any of the twelve active transitions `T₁, …, T₁₂` fires on a 9-cell window. -/
def bfoFlip (w : Fin 9 → Bool) : Bool :=
  at1 w || at2 w || at3 w || at4 w || at5 w || at6 w ||
  at7 w || at8 w || at9 w || at10 w || at11 w || at12 w

/-- Definitional expansion of `bfoFlip`. -/
theorem bfoFlip_def (w : Fin 9 → Bool) :
    bfoFlip w = (at1 w || at2 w || at3 w || at4 w || at5 w || at6 w ||
      at7 w || at8 w || at9 w || at10 w || at11 w || at12 w) := rfl

/-- The corrected radius-4 BFO local rule `f : (Fin 9 → Bool) → Bool`. -/
def bfoLocalRule (w : Fin 9 → Bool) : Bool :=
  xor (w 4) (bfoFlip w)

/-- Definitional expansion of `bfoLocalRule`. -/
theorem bfoLocalRule_def (w : Fin 9 → Bool) :
    bfoLocalRule w = xor (w 4) (bfoFlip w) := rfl

/-- The global corrected BFO rule `F` on `n`-cell cyclic configurations. -/
def bfoRule {n : ℕ} (x : Config n) : Config n :=
  cyclicCA 4 bfoLocalRule x

/-- Definitional expansion of `bfoRule`. -/
theorem bfoRule_def {n : ℕ} (x : Config n) :
    bfoRule x = cyclicCA 4 bfoLocalRule x := rfl

/-- Pointwise evaluation of `bfoRule`. -/
@[simp, grind =]
theorem bfoRule_apply {n : ℕ} (x : Config n) (i : ZMod n) :
    bfoRule x i = bfoLocalRule (cyclicWindow 4 x i) := rfl

/-- A 9-cell window is a fixed point under `bfoLocalRule` iff `bfoFlip` is `false`. -/
@[simp]
theorem bfoLocalRule_eq_center_iff (w : Fin 9 → Bool) :
    bfoLocalRule w = w 4 ↔ bfoFlip w = false := by
  rw [bfoLocalRule_def]
  cases w 4 <;> cases bfoFlip w <;> decide

/-- `bfoRule x i ≠ x i` iff `bfoFlip` holds on the centered window at `i`. -/
theorem bfoRule_ne_iff {n : ℕ} (x : Config n) (i : ZMod n) :
    bfoRule x i ≠ x i ↔ bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoRule_apply, bfoLocalRule_def]
  have hc : cyclicWindow 4 x i 4 = x i := cyclicWindow_four_center x i
  rw [hc]
  cases x i <;> cases bfoFlip (cyclicWindow 4 x i) <;> decide

/-- `bfoRule x i = x i` iff `bfoFlip` is `false` on the centered window at `i`. -/
theorem bfoRule_eq_iff {n : ℕ} (x : Config n) (i : ZMod n) :
    bfoRule x i = x i ↔ bfoFlip (cyclicWindow 4 x i) = false := by
  have h := bfoRule_ne_iff x i
  cases hfl : bfoFlip (cyclicWindow 4 x i) <;> simp_all

/-- Pointwise XOR representation of `bfoRule`. -/
theorem bfoRule_eq_xor {n : ℕ} (x : Config n) (i : ZMod n) :
    bfoRule x i = xor (x i) (bfoFlip (cyclicWindow 4 x i)) := by
  rw [bfoRule_apply, bfoLocalRule_def, cyclicWindow_four_center]

/-- Evaluation of `at1` on a cyclic window. -/
@[simp]
theorem at1_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at1 (cyclicWindow 4 x i) =
      ((x (i - 3) && x (i - 2) && x (i - 1)) && (!x i && !x (i + 1))) := by
  simp only [at1_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at2` on a cyclic window. -/
@[simp]
theorem at2_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at2 (cyclicWindow 4 x i) =
      ((x (i - 4) && x (i - 3) && x (i - 2)) && (!x (i - 1) && !x i)) := by
  simp only [at2_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at3` on a cyclic window. -/
@[simp]
theorem at3_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at3 (cyclicWindow 4 x i) =
      ((!x (i - 3) && !x (i - 2) && x (i - 1)) && (!x i && !x (i + 1))) := by
  simp only [at3_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at4` on a cyclic window. -/
@[simp]
theorem at4_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at4 (cyclicWindow 4 x i) =
      ((!x (i - 4) && !x (i - 3) && x (i - 2)) && (!x (i - 1) && !x i)) := by
  simp only [at4_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at5` on a cyclic window. -/
@[simp]
theorem at5_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at5 (cyclicWindow 4 x i) = (!x (i - 1) && x i && x (i + 1) && !x (i + 2)) := by
  simp only [at5_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at6` on a cyclic window. -/
@[simp]
theorem at6_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at6 (cyclicWindow 4 x i) = (!x (i - 2) && x (i - 1) && x i && !x (i + 1)) := by
  simp only [at6_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at7` on a cyclic window. -/
@[simp]
theorem at7_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at7 (cyclicWindow 4 x i) =
      ((!x (i - 3) && !x (i - 2) && x (i - 1)) && (!x i && x (i + 1) && !x (i + 2))) := by
  simp only [at7_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at8` on a cyclic window. -/
@[simp]
theorem at8_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at8 (cyclicWindow 4 x i) =
      ((!x (i - 2) && !x (i - 1) && x i) && (!x (i + 1) && x (i + 2) && !x (i + 3))) := by
  simp only [at8_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at9` on a cyclic window. -/
@[simp]
theorem at9_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at9 (cyclicWindow 4 x i) =
      ((x (i - 1) && x i && x (i + 1)) && (!x (i + 2) && x (i + 3))) := by
  simp only [at9_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at10` on a cyclic window. -/
@[simp]
theorem at10_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at10 (cyclicWindow 4 x i) =
      ((x (i - 4) && x (i - 3) && x (i - 2)) && (!x (i - 1) && x i && !x (i + 1))) := by
  simp only [at10_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at11` on a cyclic window. -/
@[simp]
theorem at11_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at11 (cyclicWindow 4 x i) =
      ((x (i - 4) && x (i - 3) && x (i - 2)) && (!x (i - 1) && x i && x (i + 1) && x (i + 2))) := by
  simp only [at11_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

/-- Evaluation of `at12` on a cyclic window. -/
@[simp]
theorem at12_cyclicWindow {n : ℕ} (x : Config n) (i : ZMod n) :
    at12 (cyclicWindow 4 x i) =
      ((x (i - 2) && x (i - 1) && x i) && (!x (i + 1) && x (i + 2) && x (i + 3) && !x (i + 4))) :=
  by
  simp only [at12_def, cyclicWindow_apply]
  congr 1 <;> [congr 1; congr 1] <;> simp [sub_eq_add_neg]; all_goals ring_nf

end BFORule

/-! ### AT-pair domains and variants -/

section Domains

/-- Domain `D₁,₂ = |11100|` starting at position `p`. -/
def HasD12 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = false ∧ x (p + 4) = false

/-- Domain `D₃,₄ = |00100|` starting at position `p`. -/
def HasD34 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = false ∧ x (p + 1) = false ∧ x (p + 2) = true ∧ x (p + 3) = false ∧ x (p + 4) = false

/-- Domain `D₅,₆ = |0110|` starting at position `p`. -/
def HasD56 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = false ∧ x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = false

/-- Regular variant `D₅,₆ʳ = |0110|` with `x_{p+4} x_{p+5} x_{p+6} ≠ 100`. -/
def HasD56r {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD56 x p ∧ ¬ (x (p + 4) = true ∧ x (p + 5) = false ∧ x (p + 6) = false)

/-- Box variant `D₅,₆ᵇ = |0110100|` starting at position `p`. -/
def HasD56b {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD56 x p ∧ x (p + 4) = true ∧ x (p + 5) = false ∧ x (p + 6) = false

/-- Domain `D₇,₈ = |001010|` starting at position `p`. -/
def HasD78 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = false ∧ x (p + 1) = false ∧ x (p + 2) = true ∧
    x (p + 3) = false ∧ x (p + 4) = true ∧ x (p + 5) = false

/-- Regular variant `D₇,₈ʳ = |0010101|` starting at position `p`. -/
def HasD78r {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD78 x p ∧ x (p + 6) = true

/-- Box variant `D₇,₈ᵇ = |0010100|` starting at position `p`. -/
def HasD78b {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD78 x p ∧ x (p + 6) = false

/-- Domain `D₉,₁₀ = |111010|` starting at position `p`. -/
def HasD910 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧
    x (p + 3) = false ∧ x (p + 4) = true ∧ x (p + 5) = false

/-- Regular variant `D₉,₁₀ʳ = |1110101|` with `x_{p+7} x_{p+8} ≠ 00`. -/
def HasD910r {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD910 x p ∧ x (p + 6) = true ∧ ¬ (x (p + 7) = false ∧ x (p + 8) = false)

/-- Box variant `D₉,₁₀ᵇ = |1110100|` starting at position `p`. -/
def HasD910b {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD910 x p ∧ x (p + 6) = false

/-- Mixed variant `D₉,₁₀ʳᵇ = |111010100|` starting at position `p`. -/
def HasD910rb {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD910 x p ∧ x (p + 6) = true ∧ x (p + 7) = false ∧ x (p + 8) = false

/-- Domain `D₉,₁₁ = |1110111|` starting at position `p`. -/
def HasD911 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = false ∧
    x (p + 4) = true ∧ x (p + 5) = true ∧ x (p + 6) = true

/-- Domain `D₉,₁₂ = |1110110|` starting at position `p`. -/
def HasD912 {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = false ∧
    x (p + 4) = true ∧ x (p + 5) = true ∧ x (p + 6) = false

/-- Regular variant `D₉,₁₂ʳ = |1110110|` with `x_{p+7} x_{p+8} x_{p+9} ≠ 100`. -/
def HasD912r {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD912 x p ∧ ¬ (x (p + 7) = true ∧ x (p + 8) = false ∧ x (p + 9) = false)

/-- Box variant `D₉,₁₂ᵇ = |1110110100|` starting at position `p`. -/
def HasD912b {n : ℕ} (x : Config n) (p : ZMod n) : Prop :=
  HasD912 x p ∧ x (p + 7) = true ∧ x (p + 8) = false ∧ x (p + 9) = false

/-- Definitional expansion of `HasD12`. -/
theorem hasD12_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD12 x p ↔ x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧
      x (p + 3) = false ∧ x (p + 4) = false := Iff.rfl

/-- Definitional expansion of `HasD34`. -/
theorem hasD34_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD34 x p ↔ x p = false ∧ x (p + 1) = false ∧ x (p + 2) = true ∧
      x (p + 3) = false ∧ x (p + 4) = false := Iff.rfl

/-- Definitional expansion of `HasD56`. -/
theorem hasD56_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD56 x p ↔ x p = false ∧ x (p + 1) = true ∧ x (p + 2) = true ∧
      x (p + 3) = false := Iff.rfl

/-- Definitional expansion of `HasD56r`. -/
theorem hasD56r_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD56r x p ↔ HasD56 x p ∧
      ¬ (x (p + 4) = true ∧ x (p + 5) = false ∧ x (p + 6) = false) := Iff.rfl

/-- Definitional expansion of `HasD56b`. -/
theorem hasD56b_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD56b x p ↔ HasD56 x p ∧
      x (p + 4) = true ∧ x (p + 5) = false ∧ x (p + 6) = false := Iff.rfl

/-- Definitional expansion of `HasD78`. -/
theorem hasD78_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD78 x p ↔ x p = false ∧ x (p + 1) = false ∧ x (p + 2) = true ∧
      x (p + 3) = false ∧ x (p + 4) = true ∧ x (p + 5) = false := Iff.rfl

/-- Definitional expansion of `HasD78r`. -/
theorem hasD78r_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD78r x p ↔ HasD78 x p ∧ x (p + 6) = true := Iff.rfl

/-- Definitional expansion of `HasD78b`. -/
theorem hasD78b_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD78b x p ↔ HasD78 x p ∧ x (p + 6) = false := Iff.rfl

/-- Definitional expansion of `HasD910`. -/
theorem hasD910_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD910 x p ↔ x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧
      x (p + 3) = false ∧ x (p + 4) = true ∧ x (p + 5) = false := Iff.rfl

/-- Definitional expansion of `HasD910r`. -/
theorem hasD910r_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD910r x p ↔ HasD910 x p ∧ x (p + 6) = true ∧
      ¬ (x (p + 7) = false ∧ x (p + 8) = false) := Iff.rfl

/-- Definitional expansion of `HasD910b`. -/
theorem hasD910b_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD910b x p ↔ HasD910 x p ∧ x (p + 6) = false := Iff.rfl

/-- Definitional expansion of `HasD910rb`. -/
theorem hasD910rb_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD910rb x p ↔ HasD910 x p ∧ x (p + 6) = true ∧
      x (p + 7) = false ∧ x (p + 8) = false := Iff.rfl

/-- Definitional expansion of `HasD911`. -/
theorem hasD911_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD911 x p ↔ x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = false ∧
      x (p + 4) = true ∧ x (p + 5) = true ∧ x (p + 6) = true := Iff.rfl

/-- Definitional expansion of `HasD912`. -/
theorem hasD912_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD912 x p ↔ x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = false ∧
      x (p + 4) = true ∧ x (p + 5) = true ∧ x (p + 6) = false := Iff.rfl

/-- Definitional expansion of `HasD912r`. -/
theorem hasD912r_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD912r x p ↔ HasD912 x p ∧
      ¬ (x (p + 7) = true ∧ x (p + 8) = false ∧ x (p + 9) = false) := Iff.rfl

/-- Definitional expansion of `HasD912b`. -/
theorem hasD912b_def {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD912b x p ↔ HasD912 x p ∧
      x (p + 7) = true ∧ x (p + 8) = false ∧ x (p + 9) = false := Iff.rfl

/-- Partition of `D₅,₆` into `D₅,₆ʳ` and `D₅,₆ᵇ`. -/
theorem hasD56_iff_hasD56r_or_hasD56b {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD56 x p ↔ HasD56r x p ∨ HasD56b x p := by
  rw [hasD56r_def, hasD56b_def]
  tauto

/-- Partition of `D₇,₈` into `D₇,₈ʳ` and `D₇,₈ᵇ`. -/
theorem hasD78_iff_hasD78r_or_hasD78b {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD78 x p ↔ HasD78r x p ∨ HasD78b x p := by
  rw [hasD78r_def, hasD78b_def]
  cases x (p + 6) <;> simp

/-- Partition of `D₉,₁₀` into `D₉,₁₀ʳ`, `D₉,₁₀ᵇ`, and `D₉,₁₀ʳᵇ`. -/
theorem hasD910_iff_variants {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD910 x p ↔ HasD910r x p ∨ HasD910b x p ∨ HasD910rb x p := by
  rw [hasD910r_def, hasD910b_def, hasD910rb_def]
  cases x (p + 6) <;> tauto

/-- Partition of `D₉,₁₂` into `D₉,₁₂ʳ` and `D₉,₁₂ᵇ`. -/
theorem hasD912_iff_hasD912r_or_hasD912b {n : ℕ} (x : Config n) (p : ZMod n) :
    HasD912 x p ↔ HasD912r x p ∨ HasD912b x p := by
  rw [hasD912r_def, hasD912b_def]
  tauto

end Domains

/-! ### Boxes and switches -/

section BoxesAndSwitches

/-- `x_i x_{i+1}` is a box if `x_{i-1} x_i x_{i+1} x_{i+2} x_{i+3} = 10100`. -/
def IsBox {n : ℕ} (x : Config n) (i : ZMod n) : Prop :=
  x (i - 1) = true ∧ x i = false ∧ x (i + 1) = true ∧ x (i + 2) = false ∧ x (i + 3) = false

/-- Definitional expansion of `IsBox`. -/
theorem isBox_def {n : ℕ} (x : Config n) (i : ZMod n) :
    IsBox x i ↔ x (i - 1) = true ∧ x i = false ∧ x (i + 1) = true ∧
      x (i + 2) = false ∧ x (i + 3) = false := Iff.rfl

instance {n : ℕ} (x : Config n) (i : ZMod n) : Decidable (IsBox x i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Cell `j` belongs to a box in `x` if `x_j x_{j+1}` or `x_{j-1} x_j` is a box. -/
def InBox {n : ℕ} (x : Config n) (j : ZMod n) : Prop :=
  IsBox x j ∨ IsBox x (j - 1)

/-- Definitional expansion of `InBox`. -/
theorem inBox_def {n : ℕ} (x : Config n) (j : ZMod n) :
    InBox x j ↔ IsBox x j ∨ IsBox x (j - 1) := Iff.rfl

instance {n : ℕ} (x : Config n) (j : ZMod n) : Decidable (InBox x j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- `x` has a b-switch (block switch) at position `i` if `x_{i+1} x_{i+2}` is a box. -/
def HasBSwitch {n : ℕ} (x : Config n) (i : ZMod n) : Prop :=
  IsBox x (i + 1)

/-- Definitional expansion of `HasBSwitch`. -/
theorem hasBSwitch_def {n : ℕ} (x : Config n) (i : ZMod n) :
    HasBSwitch x i ↔ IsBox x (i + 1) := Iff.rfl

instance {n : ℕ} (x : Config n) (i : ZMod n) : Decidable (HasBSwitch x i) :=
  inferInstanceAs (Decidable (IsBox x (i + 1)))

/-- `x` has an r-switch (regular switch) at position `i` if `x_i ≠ x_{i+1}` and neither `x_i` nor
`x_{i+1}` belongs to any box. -/
def HasRSwitch {n : ℕ} (x : Config n) (i : ZMod n) : Prop :=
  x i ≠ x (i + 1) ∧ ¬ InBox x i ∧ ¬ InBox x (i + 1)

/-- Definitional expansion of `HasRSwitch`. -/
theorem hasRSwitch_def {n : ℕ} (x : Config n) (i : ZMod n) :
    HasRSwitch x i ↔ x i ≠ x (i + 1) ∧ ¬ InBox x i ∧ ¬ InBox x (i + 1) := Iff.rfl

instance {n : ℕ} (x : Config n) (i : ZMod n) : Decidable (HasRSwitch x i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `x` has a switch at position `i` if it has a b-switch or an r-switch at `i`. -/
def HasSwitch {n : ℕ} (x : Config n) (i : ZMod n) : Prop :=
  HasBSwitch x i ∨ HasRSwitch x i

/-- Definitional expansion of `HasSwitch`. -/
theorem hasSwitch_def {n : ℕ} (x : Config n) (i : ZMod n) :
    HasSwitch x i ↔ HasBSwitch x i ∨ HasRSwitch x i := Iff.rfl

instance {n : ℕ} (x : Config n) (i : ZMod n) : Decidable (HasSwitch x i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- `HasBSwitch` and `HasRSwitch` cannot hold at the same position. -/
theorem not_hasRSwitch_of_hasBSwitch {n : ℕ} {x : Config n} {i : ZMod n}
    (hb : HasBSwitch x i) : ¬ HasRSwitch x i := by
  intro hr
  exact hr.2.2 (Or.inl hb)

/-- The total number of switches `s(x)` in a cyclic configuration `x`. -/
def switchCount {n : ℕ} [NeZero n] (x : Config n) : ℕ :=
  (Finset.univ.filter fun i : ZMod n ↦ HasSwitch x i).card

/-- Definitional expansion of `switchCount`. -/
theorem switchCount_def {n : ℕ} [NeZero n] (x : Config n) :
    switchCount x = (Finset.univ.filter fun i : ZMod n ↦ HasSwitch x i).card := rfl

/-- If `x_i = 0` and `x_{i+1} = 1`, then `x` has a switch at `i - 1` (if `01` is a box) or at
`i` (if `01` is not a box). -/
theorem hasSwitch_of_false_true {n : ℕ} {x : Config n} {i : ZMod n}
    (h0 : x i = false) (h1 : x (i + 1) = true) :
    HasSwitch x (i - 1) ∨ HasSwitch x i := by
  by_cases hbox : IsBox x i
  · left
    left
    rw [hasBSwitch_def, sub_add_cancel]
    exact hbox
  · right
    right
    refine ⟨by simp [h0, h1], ?_, ?_⟩
    · rintro (hb | hb)
      · exact hbox hb
      · rw [isBox_def, sub_add_cancel] at hb
        exact absurd hb.2.2.1 (by simp [h0])
    · rintro (hb | hb)
      · rw [isBox_def] at hb
        exact absurd hb.2.1 (by simp [h1])
      · rw [isBox_def, add_sub_cancel_right] at hb
        exact hbox hb

/-- A configuration is homogeneous if and only if its switch count `s(x)` equals `0`. -/
theorem isHomogeneous_iff_switchCount_eq_zero {n : ℕ} [NeZero n] (x : Config n) :
    IsHomogeneous x ↔ switchCount x = 0 := by
  constructor
  · intro hx
    rw [switchCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hsw
    have heq := (isHomogeneous_iff_forall_eq x).mp hx
    rcases hsw with hb | hr
    · rw [hasBSwitch_def, isBox_def] at hb
      exact absurd (heq (i + 1) (i + 1 + 1)) (by simp [hb.2.1, hb.2.2.1])
    · exact hr.1 (heq i (i + 1))
  · intro hs
    by_contra hnot
    rcases exists_false_true_of_not_isHomogeneous hnot with ⟨i, h0, h1⟩
    have hpos : 0 < switchCount x := by
      rw [switchCount_def, Finset.card_pos]
      rcases hasSwitch_of_false_true h0 h1 with hsw | hsw
      · exact ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw⟩⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw⟩⟩
    omega

/-- `switchCount x = 0` for `x` homogeneous. -/
@[simp]
theorem switchCount_constConfig {n : ℕ} [NeZero n] (b : Bool) :
    switchCount (constConfig n b) = 0 :=
  (isHomogeneous_iff_switchCount_eq_zero _).mp (by
    cases b <;> [left; right] <;> rfl)

end BoxesAndSwitches

/-! ### Concrete space-time benchmarks from Figures 1 and 2 -/

section Benchmarks

/-- Construct a cyclic `n`-cell configuration from a list of Booleans (defaulting to `false`). -/
def ofBitList (n : ℕ) (l : List Bool) : Config n :=
  fun i ↦ l.getD i.val false

/-- Definitional expansion of `ofBitList`. -/
theorem ofBitList_def (n : ℕ) (l : List Bool) :
    ofBitList n l = fun i ↦ l.getD i.val false := rfl

/-- Figure 1 benchmark: the 13-cell configuration `0001110101001` reaches `0…0` in 13 steps
under the corrected BFO rule. -/
theorem fig1_converges_in_13 :
    let x₀ := ofBitList 13 [false, false, false, true, true, true, false, true, false, true,
      false, false, true]
    (bfoRule)^[13] x₀ = constConfig 13 false := by
  intro x₀
  have h1 : bfoRule x₀ = ofBitList 13 [true, true, false, true, false, true, false, false, false,
      true, false, false, true] := by decide
  have h2 : bfoRule (bfoRule x₀) = ofBitList 13 [false, true, false, false, false, true, false,
      false, false, true, true, true, true] := by rw [h1]; decide
  have h3 : (bfoRule)^[3] x₀ = ofBitList 13 [false, false, false, false, false, true, true, true,
      false, true, true, false, true] := by
    rw [Function.iterate_succ_apply' (n := 2), Function.iterate_succ_apply' (n := 1),
      Function.iterate_one, h2]
    decide
  have h4 : (bfoRule)^[4] x₀ = ofBitList 13 [false, false, false, false, false, true, false, false,
      false, false, false, false, true] := by
    rw [Function.iterate_succ_apply', h3]; decide
  have h5 : (bfoRule)^[5] x₀ = ofBitList 13 [true, true, false, false, false, true, true, true,
      false, false, false, false, true] := by
    rw [Function.iterate_succ_apply', h4]; decide
  have h6 : (bfoRule)^[6] x₀ = ofBitList 13 [true, true, true, true, false, true, true, true,
      true, true, false, false, true] := by
    rw [Function.iterate_succ_apply', h5]; decide
  have h7 : (bfoRule)^[7] x₀ = ofBitList 13 [true, true, false, true, false, false, true, true,
      true, true, true, true, true] := by
    rw [Function.iterate_succ_apply', h6]; decide
  have h8 : (bfoRule)^[8] x₀ = ofBitList 13 [false, true, false, false, false, false, true, true,
      true, true, true, true, true] := by
    rw [Function.iterate_succ_apply', h7]; decide
  have h9 : (bfoRule)^[9] x₀ = ofBitList 13 [false, false, false, false, false, false, true, true,
      true, true, true, false, true] := by
    rw [Function.iterate_succ_apply', h8]; decide
  have h10 : (bfoRule)^[10] x₀ = ofBitList 13 [false, false, false, false, false, false, true, true,
      true, false, true, false, false] := by
    rw [Function.iterate_succ_apply', h9]; decide
  have h11 : (bfoRule)^[11] x₀ = ofBitList 13 [false, false, false, false, false, false, true,
      false, true, false, false, false, false] := by
    rw [Function.iterate_succ_apply', h10]; decide
  have h12 : (bfoRule)^[12] x₀ = ofBitList 13 [false, false, false, false, false, false, false,
      true, true, false, false, false, false] := by
    rw [Function.iterate_succ_apply', h11]; decide
  rw [Function.iterate_succ_apply', h12]
  decide

/-- Figure 2 benchmark: the 19-cell configuration `0000010111001011111` has `s(x) = 8` and
`s(F x) = 6`. -/
theorem fig2_switch_counts :
    let x := ofBitList 19 [false, false, false, false, false, true, false, true, true, true,
      false, false, true, false, true, true, true, true, true]
    switchCount x = 8 ∧ switchCount (bfoRule x) = 6 := by
  refine ⟨by decide, ?_⟩
  have h1 : bfoRule (ofBitList 19 [false, false, false, false, false, true, false, true, true, true,
      false, false, true, false, true, true, true, true, true]) =
      ofBitList 19 [true, true, false, false, false, true, false, true, true, true, true, true,
        true, false, true, true, true, true, true] := by decide
  rw [h1]
  decide

end Benchmarks

end Papers.arxiv_2501_08684
