module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Cornerless, peakless,
   valleyless Motzkin paths (regular and skew) and applications to bargraphs", arXiv:2501.13645,
   https://arxiv.org/abs/2501.13645v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.ExcursionArea
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Cornerless, Peakless, and Valleyless Motzkin Paths, Bargraphs, and Regular Generating Series

Core definitions and 3-layer automaton generating series for Sections 1 and 2 of
*Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bar graphs*
by Helmut Prodinger (`arXiv:2501.13645v1`).

## Main declarations

* `Papers.arxiv_2501_13645.countUD`, `Papers.arxiv_2501_13645.countDU`: numbers of contiguous
  peak (`UD`) and valley (`DU`) subwords in a canonical `Combinatorics.MotzkinPath`.
* `Papers.arxiv_2501_13645.IsPeakless`, `Papers.arxiv_2501_13645.IsValleyless`,
  `Papers.arxiv_2501_13645.IsCornerless`: peakless, valleyless, and cornerless predicates on
  `Combinatorics.MotzkinPath`.
* `Papers.arxiv_2501_13645.IsElevatedMotzkin`, `Papers.arxiv_2501_13645.Bargraph`: elevated
  Motzkin excursions and bargraphs in `ℕ × ℕ` with semi-perimeter and planar coordinates.
* `Papers.arxiv_2501_13645.MotzkinLayer`, `Papers.arxiv_2501_13645.motzkinEndLayer_snoc`,
  `Papers.arxiv_2501_13645.countUD_snoc`, `Papers.arxiv_2501_13645.countDU_snoc`,
  `Papers.arxiv_2501_13645.regLayerWeight`, `Papers.arxiv_2501_13645.regFSeries`,
  `Papers.arxiv_2501_13645.regGSeries`, `Papers.arxiv_2501_13645.regHSeries`,
  `Papers.arxiv_2501_13645.regFGen`, `Papers.arxiv_2501_13645.regGGen`,
  `Papers.arxiv_2501_13645.regHGen`: 3-layer automaton right-append lemmas, recursions, and
  generating functions for regular Motzkin paths counting `UD` and `DU`.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics PowerSeries

/-! ## Section 1: Peaks, Valleys, Cornerless Motzkin Paths, Elevated Paths, and Bargraphs -/

/-- Indicator of a contiguous peak pair `UD` (`(.up, .down)`). -/
def isUDPair (s₁ s₂ : MotzkinStep) : Bool :=
  s₁ == .up && s₂ == .down

theorem isUDPair_def (s₁ s₂ : MotzkinStep) :
    isUDPair s₁ s₂ = (s₁ == .up && s₂ == .down) := by rfl

@[simp]
theorem isUDPair_iff (s₁ s₂ : MotzkinStep) :
    isUDPair s₁ s₂ = true ↔ s₁ = .up ∧ s₂ = .down := by
  simp [isUDPair]

/-- Indicator of a contiguous valley pair `DU` (`(.down, .up)`). -/
def isDUPair (s₁ s₂ : MotzkinStep) : Bool :=
  s₁ == .down && s₂ == .up

theorem isDUPair_def (s₁ s₂ : MotzkinStep) :
    isDUPair s₁ s₂ = (s₁ == .down && s₂ == .up) := by rfl

@[simp]
theorem isDUPair_iff (s₁ s₂ : MotzkinStep) :
    isDUPair s₁ s₂ = true ↔ s₁ = .down ∧ s₂ = .up := by
  simp [isDUPair]

@[simp]
theorem isUDPair_reverse (s₁ s₂ : MotzkinStep) :
    isUDPair s₁.reverse s₂.reverse = isDUPair s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

@[simp]
theorem isDUPair_reverse (s₁ s₂ : MotzkinStep) :
    isDUPair s₁.reverse s₂.reverse = isUDPair s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Number of contiguous `UD` (peak) subwords in a Motzkin path `ω : MotzkinPath p j l`. -/
def countUD : ∀ {p j l : ℕ}, MotzkinPath p j l → ℕ
  | 0, _, _, .nil _ => 0
  | 1, _, _, .cons _ _ (.nil _) => 0
  | _ + 2, _, _, .cons s₁ _ (.cons s₂ hs₂ tail) =>
      (if isUDPair s₁ s₂ then 1 else 0) + countUD (.cons s₂ hs₂ tail)

@[simp]
theorem countUD_nil (j : ℕ) : countUD (MotzkinPath.nil j) = 0 := by rfl

@[simp]
theorem countUD_singleton {j l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some l) :
    countUD (MotzkinPath.cons s hs (.nil l)) = 0 := by rfl

@[simp]
theorem countUD_cons_cons {p j k m l : ℕ} (s₁ s₂ : MotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : MotzkinPath p m l) :
    countUD (MotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      (if isUDPair s₁ s₂ then 1 else 0) + countUD (.cons s₂ hs₂ tail) := by rfl

/-- Number of contiguous `DU` (valley) subwords in a Motzkin path `ω : MotzkinPath p j l`. -/
def countDU : ∀ {p j l : ℕ}, MotzkinPath p j l → ℕ
  | 0, _, _, .nil _ => 0
  | 1, _, _, .cons _ _ (.nil _) => 0
  | _ + 2, _, _, .cons s₁ _ (.cons s₂ hs₂ tail) =>
      (if isDUPair s₁ s₂ then 1 else 0) + countDU (.cons s₂ hs₂ tail)

@[simp]
theorem countDU_nil (j : ℕ) : countDU (MotzkinPath.nil j) = 0 := by rfl

@[simp]
theorem countDU_singleton {j l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some l) :
    countDU (MotzkinPath.cons s hs (.nil l)) = 0 := by rfl

@[simp]
theorem countDU_cons_cons {p j k m l : ℕ} (s₁ s₂ : MotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : MotzkinPath p m l) :
    countDU (MotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      (if isDUPair s₁ s₂ then 1 else 0) + countDU (.cons s₂ hs₂ tail) := by rfl

/-- A Motzkin path (or prefix) is peakless if it contains no contiguous `UD` subword
(`main.tex:92, 394`). -/
def IsPeakless {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  countUD ω = 0

theorem isPeakless_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsPeakless ω = (countUD ω = 0) := by rfl

@[simp]
theorem isPeakless_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsPeakless ω ↔ countUD ω = 0 := by rfl

instance instDecidableIsPeakless {p j l : ℕ} (ω : MotzkinPath p j l) :
    Decidable (IsPeakless ω) :=
  inferInstanceAs (Decidable (countUD ω = 0))

/-- A Motzkin path (or prefix) is valleyless if it contains no contiguous `DU` subword
(`main.tex:92, 396`; note `main.tex:395` has a minor prose slip repeating `UD`, corrected
immediately in `main.tex:92` and `main.tex:396`). -/
def IsValleyless {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  countDU ω = 0

theorem isValleyless_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsValleyless ω = (countDU ω = 0) := by rfl

@[simp]
theorem isValleyless_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsValleyless ω ↔ countDU ω = 0 := by rfl

instance instDecidableIsValleyless {p j l : ℕ} (ω : MotzkinPath p j l) :
    Decidable (IsValleyless ω) :=
  inferInstanceAs (Decidable (countDU ω = 0))

/-- A Motzkin path (or prefix) is cornerless if it is both peakless and valleyless, i.e.,
both contiguous subwords `UD` and `DU` are forbidden (`main.tex:92, 396`). -/
def IsCornerless {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  IsPeakless ω ∧ IsValleyless ω

theorem isCornerless_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsCornerless ω = (IsPeakless ω ∧ IsValleyless ω) := by rfl

@[simp]
theorem isCornerless_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsCornerless ω ↔ countUD ω = 0 ∧ countDU ω = 0 := by rfl

instance instDecidableIsCornerless {p j l : ℕ} (ω : MotzkinPath p j l) :
    Decidable (IsCornerless ω) :=
  inferInstanceAs (Decidable (countUD ω = 0 ∧ countDU ω = 0))

/-- An elevated Motzkin path of length `n + 2` starts with `U`, ends with `D`, and stays at
height `≥ 1` at all intermediate vertices (`main.tex:233-289, 579-586`). -/
def IsElevatedMotzkin {n : ℕ} (ω : MotzkinPath (n + 2) 0 0) : Prop :=
  ∀ t : Fin (n + 1), 1 ≤ ω.height t.castSucc.succ

theorem isElevatedMotzkin_def {n : ℕ} (ω : MotzkinPath (n + 2) 0 0) :
    IsElevatedMotzkin ω = (∀ t : Fin (n + 1), 1 ≤ ω.height t.castSucc.succ) := by rfl

@[simp]
theorem isElevatedMotzkin_iff {n : ℕ} (ω : MotzkinPath (n + 2) 0 0) :
    IsElevatedMotzkin ω ↔ ∀ t : Fin (n + 1), 1 ≤ ω.height t.castSucc.succ := by rfl

instance instDecidableIsElevatedMotzkin {n : ℕ} (ω : MotzkinPath (n + 2) 0 0) :
    Decidable (IsElevatedMotzkin ω) :=
  inferInstanceAs (Decidable (∀ t : Fin (n + 1), 1 ≤ ω.height t.castSucc.succ))

/-- A bargraph of interior length `n` (total step count `n + 2`) is an elevated cornerless
lattice path in `ℕ × ℕ` with steps `U = (0, 1)`, `H = (1, 0)`, `D = (0, -1)` starting at `(0, 0)`
with `U`, visiting the `x`-axis `y = 0` only at the start and end, and forbidding contiguous `UD`
and `DU` subwords (`main.tex:575-586`). -/
@[ext]
structure Bargraph (n : ℕ) where
  /-- Underlying lattice path of `n + 2` steps returning to `y = 0`. -/
  path : MotzkinPath (n + 2) 0 0
  /-- The `x`-axis `y = 0` is visited only at the start and end (`1 ≤ y` in between). -/
  elevated : IsElevatedMotzkin path
  /-- Contiguous `UD` and `DU` subwords are forbidden. -/
  cornerless : IsCornerless path
  deriving DecidableEq

instance instFintypeBargraph (n : ℕ) : Fintype (Bargraph n) :=
  Fintype.ofEquiv
    {ω : MotzkinPath (n + 2) 0 0 // IsElevatedMotzkin ω ∧ IsCornerless ω}
    { toFun := fun ω ↦ ⟨ω.1, ω.2.1, ω.2.2⟩
      invFun := fun B ↦ ⟨B.path, B.elevated, B.cornerless⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Number of `U`-steps in a Motzkin path. -/
def countUp {p j l : ℕ} (ω : MotzkinPath p j l) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ ω.step i = .up).card

theorem countUp_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    countUp ω = (Finset.univ.filter fun i : Fin p ↦ ω.step i = .up).card := by rfl

/-- Number of `H`-steps (horizontal steps) in a Motzkin path. -/
def countHoriz {p j l : ℕ} (ω : MotzkinPath p j l) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ ω.step i = .level).card

theorem countHoriz_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    countHoriz ω = (Finset.univ.filter fun i : Fin p ↦ ω.step i = .level).card := by rfl

/-- Number of `D`-steps in a Motzkin path. -/
def countDown {p j l : ℕ} (ω : MotzkinPath p j l) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ ω.step i = .down).card

theorem countDown_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    countDown ω = (Finset.univ.filter fun i : Fin p ↦ ω.step i = .down).card := by rfl

/-- Semi-perimeter of a bargraph: number of `U`-steps plus number of `H`-steps
(`main.tex:581`). -/
def Bargraph.semiperimeter {n : ℕ} (B : Bargraph n) : ℕ :=
  countUp B.path + countHoriz B.path

theorem Bargraph.semiperimeter_def {n : ℕ} (B : Bargraph n) :
    B.semiperimeter = countUp B.path + countHoriz B.path := by rfl

@[simp]
theorem Bargraph.semiperimeter_mk {n : ℕ} (ω : MotzkinPath (n + 2) 0 0)
    (he : IsElevatedMotzkin ω) (hc : IsCornerless ω) :
    (Bargraph.mk ω he hc).semiperimeter = countUp ω + countHoriz ω := by rfl

/-- Planar coordinates `(x_t, y_t) ∈ ℕ × ℕ` of a bargraph after `t` steps under the step
translation `U ↦ (0, 1)`, `H ↦ (1, 0)`, `D ↦ (0, -1)` (`main.tex:575-586`). -/
def Bargraph.coord {n : ℕ} (B : Bargraph n) (t : Fin (n + 3)) : ℕ × ℕ :=
  ((Finset.univ.filter fun i : Fin (n + 2) ↦ i.1 < t.1 ∧ B.path.step i = .level).card,
   B.path.height t)

@[simp]
theorem Bargraph.coord_fst {n : ℕ} (B : Bargraph n) (t : Fin (n + 3)) :
    (B.coord t).1 =
      (Finset.univ.filter fun i : Fin (n + 2) ↦ i.1 < t.1 ∧ B.path.step i = .level).card := by
  rfl

@[simp]
theorem Bargraph.coord_snd {n : ℕ} (B : Bargraph n) (t : Fin (n + 3)) :
    (B.coord t).2 = B.path.height t := by rfl

/-! ## Section 2: Three-Layer Automaton and Generating Series for Regular Motzkin Paths -/

/-- The three state layers of the automaton in Figure 8 (`\label{purpelsigma}`,
`main.tex:791-864`): `layerF` (reached by `U`), `layerG` (start state or reached by `H`),
and `layerH` (reached by `D`). -/
inductive MotzkinLayer : Type
  | layerF : MotzkinLayer
  | layerG : MotzkinLayer
  | layerH : MotzkinLayer
  deriving DecidableEq, Repr

instance instFintypeMotzkinLayer : Fintype MotzkinLayer where
  elems := {.layerF, .layerG, .layerH}
  complete := by rintro (_ | _ | _) <;> simp

/-- Classify the state layer of a Motzkin path `ω : MotzkinPath p j l` according to its last step
(with the empty path `nil` in `layerG`). -/
def motzkinEndLayer : ∀ {p j l : ℕ}, MotzkinPath p j l → MotzkinLayer
  | 0, _, _, .nil _ => .layerG
  | 1, _, _, .cons .up _ (.nil _) => .layerF
  | 1, _, _, .cons .level _ (.nil _) => .layerG
  | 1, _, _, .cons .down _ (.nil _) => .layerH
  | _ + 2, _, _, .cons _ _ (.cons s₂ hs₂ tail) =>
      motzkinEndLayer (.cons s₂ hs₂ tail)

@[simp]
theorem motzkinEndLayer_nil (j : ℕ) : motzkinEndLayer (MotzkinPath.nil j) = .layerG := by rfl

@[simp]
theorem motzkinEndLayer_singleton_up {j l : ℕ} (hs : MotzkinStep.up.nextHeight? j = some l) :
    motzkinEndLayer (MotzkinPath.cons .up hs (.nil l)) = .layerF := by rfl

@[simp]
theorem motzkinEndLayer_singleton_level {j l : ℕ} (hs : MotzkinStep.level.nextHeight? j = some l) :
    motzkinEndLayer (MotzkinPath.cons .level hs (.nil l)) = .layerG := by rfl

@[simp]
theorem motzkinEndLayer_singleton_down {j l : ℕ} (hs : MotzkinStep.down.nextHeight? j = some l) :
    motzkinEndLayer (MotzkinPath.cons .down hs (.nil l)) = .layerH := by rfl

@[simp]
theorem motzkinEndLayer_cons_cons {p j k m l : ℕ} (s₁ s₂ : MotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : MotzkinPath p m l) :
    motzkinEndLayer (MotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      motzkinEndLayer (.cons s₂ hs₂ tail) := by rfl

/-- Appending a step `s` on the right sets the automaton end layer according to `s`. -/
theorem motzkinEndLayer_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    motzkinEndLayer (ω.snoc s hs) =
      match s with
      | .up => .layerF
      | .level => .layerG
      | .down => .layerH := by
  induction ω with
  | nil j =>
      rw [MotzkinPath.snoc_nil]
      cases s <;> simp
  | cons s₀ hs₀ tail ih =>
      cases tail with
      | nil m =>
          rw [MotzkinPath.snoc_cons, MotzkinPath.snoc_nil, motzkinEndLayer_cons_cons]
          cases s <;> simp
      | cons s₁ hs₁ tail' =>
          rw [MotzkinPath.snoc_cons, MotzkinPath.snoc_cons, motzkinEndLayer_cons_cons]
          simpa [MotzkinPath.snoc_cons] using ih hs

@[simp]
theorem motzkinEndLayer_snoc_up {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.up.nextHeight? k = some l) :
    motzkinEndLayer (ω.snoc .up hs) = .layerF :=
  motzkinEndLayer_snoc ω .up hs

@[simp]
theorem motzkinEndLayer_snoc_level {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.level.nextHeight? k = some l) :
    motzkinEndLayer (ω.snoc .level hs) = .layerG :=
  motzkinEndLayer_snoc ω .level hs

@[simp]
theorem motzkinEndLayer_snoc_down {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.down.nextHeight? k = some l) :
    motzkinEndLayer (ω.snoc .down hs) = .layerH :=
  motzkinEndLayer_snoc ω .down hs

/-- Appending a step `s` on the right increments the `UD` peak count by `1` precisely when the
path ends in `layerF` (last step `U`) and `s = .down`. -/
theorem countUD_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    countUD (ω.snoc s hs) =
      countUD ω + (if motzkinEndLayer ω = .layerF ∧ s = .down then 1 else 0) := by
  induction ω with
  | nil j =>
      rw [MotzkinPath.snoc_nil, countUD_singleton, countUD_nil, motzkinEndLayer_nil]
      simp
  | cons s₀ hs₀ tail ih =>
      cases tail with
      | nil m =>
          rw [MotzkinPath.snoc_cons, MotzkinPath.snoc_nil, countUD_cons_cons, countUD_singleton,
            countUD_singleton]
          cases s₀ <;> cases s <;> simp [isUDPair_def]
      | cons s₁ hs₁ tail' =>
          rw [MotzkinPath.snoc_cons, MotzkinPath.snoc_cons, countUD_cons_cons, countUD_cons_cons,
            motzkinEndLayer_cons_cons]
          have hih :
              countUD (MotzkinPath.cons s₁ hs₁ (tail'.snoc s hs)) =
                countUD (MotzkinPath.cons s₁ hs₁ tail') +
                  (if motzkinEndLayer (MotzkinPath.cons s₁ hs₁ tail') = .layerF ∧ s = .down
                    then 1 else 0) := by
            simpa [MotzkinPath.snoc_cons] using ih hs
          rw [hih, Nat.add_assoc]

/-- Appending a step `s` on the right increments the `DU` valley count by `1` precisely when the
path ends in `layerH` (last step `D`) and `s = .up`. -/
theorem countDU_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    countDU (ω.snoc s hs) =
      countDU ω + (if motzkinEndLayer ω = .layerH ∧ s = .up then 1 else 0) := by
  induction ω with
  | nil j =>
      rw [MotzkinPath.snoc_nil, countDU_singleton, countDU_nil, motzkinEndLayer_nil]
      simp
  | cons s₀ hs₀ tail ih =>
      cases tail with
      | nil m =>
          rw [MotzkinPath.snoc_cons, MotzkinPath.snoc_nil, countDU_cons_cons, countDU_singleton,
            countDU_singleton]
          cases s₀ <;> cases s <;> simp [isDUPair_def]
      | cons s₁ hs₁ tail' =>
          rw [MotzkinPath.snoc_cons, MotzkinPath.snoc_cons, countDU_cons_cons, countDU_cons_cons,
            motzkinEndLayer_cons_cons]
          have hih :
              countDU (MotzkinPath.cons s₁ hs₁ (tail'.snoc s hs)) =
                countDU (MotzkinPath.cons s₁ hs₁ tail') +
                  (if motzkinEndLayer (MotzkinPath.cons s₁ hs₁ tail') = .layerH ∧ s = .up
                    then 1 else 0) := by
            simpa [MotzkinPath.snoc_cons] using ih hs
          rw [hih, Nat.add_assoc]

/-- Step-by-step coefficient recursion for the 3-layer automaton (`main.tex:860-864`):
`regLayerWeight σ τ n layer i` is the coefficient of `z^n` in `f_i`, `g_i`, `h_i`. -/
def regLayerWeight {R : Type*} [Semiring R] (σ τ : R) :
    ℕ → MotzkinLayer → ℕ → R
  | 0, .layerF, _ => 0
  | 0, .layerG, 0 => 1
  | 0, .layerG, _ + 1 => 0
  | 0, .layerH, _ => 0
  | _ + 1, .layerF, 0 => 0
  | n + 1, .layerF, i + 1 =>
      regLayerWeight σ τ n .layerF i +
      regLayerWeight σ τ n .layerG i +
      σ * regLayerWeight σ τ n .layerH i
  | n + 1, .layerG, i =>
      regLayerWeight σ τ n .layerF i +
      regLayerWeight σ τ n .layerG i +
      regLayerWeight σ τ n .layerH i
  | n + 1, .layerH, i =>
      τ * regLayerWeight σ τ n .layerF (i + 1) +
      regLayerWeight σ τ n .layerG (i + 1) +
      regLayerWeight σ τ n .layerH (i + 1)

@[simp]
theorem regLayerWeight_zero_layerF {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    regLayerWeight σ τ 0 .layerF i = 0 := by rfl

@[simp]
theorem regLayerWeight_zero_layerG_zero {R : Type*} [Semiring R] (σ τ : R) :
    regLayerWeight σ τ 0 .layerG 0 = 1 := by rfl

@[simp]
theorem regLayerWeight_zero_layerG_succ {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    regLayerWeight σ τ 0 .layerG (i + 1) = 0 := by rfl

@[simp]
theorem regLayerWeight_zero_layerH {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    regLayerWeight σ τ 0 .layerH i = 0 := by rfl

@[simp]
theorem regLayerWeight_succ_layerF_zero {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    regLayerWeight σ τ (n + 1) .layerF 0 = 0 := by rfl

@[simp]
theorem regLayerWeight_succ_layerF_succ {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    regLayerWeight σ τ (n + 1) .layerF (i + 1) =
      regLayerWeight σ τ n .layerF i +
      regLayerWeight σ τ n .layerG i +
      σ * regLayerWeight σ τ n .layerH i := by rfl

@[simp]
theorem regLayerWeight_succ_layerG {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    regLayerWeight σ τ (n + 1) .layerG i =
      regLayerWeight σ τ n .layerF i +
      regLayerWeight σ τ n .layerG i +
      regLayerWeight σ τ n .layerH i := by rfl

@[simp]
theorem regLayerWeight_succ_layerH {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    regLayerWeight σ τ (n + 1) .layerH i =
      τ * regLayerWeight σ τ n .layerF (i + 1) +
      regLayerWeight σ τ n .layerG (i + 1) +
      regLayerWeight σ τ n .layerH (i + 1) := by rfl

/-- Total weight at length `n` and height `i` across all three layers (`f_i + g_i + h_i`). -/
def regTotalWeight {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) : R :=
  regLayerWeight σ τ n .layerF i +
  regLayerWeight σ τ n .layerG i +
  regLayerWeight σ τ n .layerH i

theorem regTotalWeight_def {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    regTotalWeight σ τ n i =
      regLayerWeight σ τ n .layerF i +
      regLayerWeight σ τ n .layerG i +
      regLayerWeight σ τ n .layerH i := by rfl

/-- Generating series `f_j(z) ∈ R⟦X⟧` for layer `F` at level `j` (`main.tex:858-861`). -/
def regFSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ regLayerWeight σ τ n .layerF j

theorem regFSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    regFSeries σ τ j = PowerSeries.mk fun n ↦ regLayerWeight σ τ n .layerF j := by rfl

@[simp]
theorem coeff_regFSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (regFSeries σ τ j) = regLayerWeight σ τ n .layerF j := by
  simp [regFSeries_def]

/-- Generating series `g_j(z) ∈ R⟦X⟧` for layer `G` at level `j` (`main.tex:858-862`). -/
def regGSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ regLayerWeight σ τ n .layerG j

theorem regGSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    regGSeries σ τ j = PowerSeries.mk fun n ↦ regLayerWeight σ τ n .layerG j := by rfl

@[simp]
theorem coeff_regGSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (regGSeries σ τ j) = regLayerWeight σ τ n .layerG j := by
  simp [regGSeries_def]

/-- Generating series `h_j(z) ∈ R⟦X⟧` for layer `H` at level `j` (`main.tex:858-863`). -/
def regHSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ regLayerWeight σ τ n .layerH j

theorem regHSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    regHSeries σ τ j = PowerSeries.mk fun n ↦ regLayerWeight σ τ n .layerH j := by rfl

@[simp]
theorem coeff_regHSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (regHSeries σ τ j) = regLayerWeight σ τ n .layerH j := by
  simp [regHSeries_def]

/-- Total excursion generating series `f_0(z) + g_0(z) + h_0(z) = g_0(z) + h_0(z) ∈ R⟦X⟧`. -/
def regExcursionSeries {R : Type*} [Semiring R] (σ τ : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ regTotalWeight σ τ n 0

theorem regExcursionSeries_def {R : Type*} [Semiring R] (σ τ : R) :
    regExcursionSeries σ τ = PowerSeries.mk fun n ↦ regTotalWeight σ τ n 0 := by rfl

@[simp]
theorem coeff_regExcursionSeries {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    coeff n (regExcursionSeries σ τ) = regTotalWeight σ τ n 0 := by
  simp [regExcursionSeries_def]

/-- Bivariate generating series `F(u) = ∑_{j ≥ 0} u^j f_j(z) ∈ (R⟦X⟧)⟦X⟧`
(where inner `X` is `z` and outer `X` is `u`; `main.tex:867`). -/
def regFGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (regFSeries σ τ)

theorem regFGen_def {R : Type*} [Semiring R] (σ τ : R) :
    regFGen σ τ = PowerSeries.mk (regFSeries σ τ) := by rfl

@[simp]
theorem coeff_regFGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (regFGen σ τ) = regFSeries σ τ j := by
  simp [regFGen_def]

/-- Bivariate generating series `G(u) = ∑_{j ≥ 0} u^j g_j(z) ∈ (R⟦X⟧)⟦X⟧` (`main.tex:867`). -/
def regGGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (regGSeries σ τ)

theorem regGGen_def {R : Type*} [Semiring R] (σ τ : R) :
    regGGen σ τ = PowerSeries.mk (regGSeries σ τ) := by rfl

@[simp]
theorem coeff_regGGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (regGGen σ τ) = regGSeries σ τ j := by
  simp [regGGen_def]

/-- Bivariate generating series `H(u) = ∑_{j ≥ 0} u^j h_j(z) ∈ (R⟦X⟧)⟦X⟧` (`main.tex:867`). -/
def regHGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (regHSeries σ τ)

theorem regHGen_def {R : Type*} [Semiring R] (σ τ : R) :
    regHGen σ τ = PowerSeries.mk (regHSeries σ τ) := by rfl

@[simp]
theorem coeff_regHGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (regHGen σ τ) = regHSeries σ τ j := by
  simp [regHGen_def]

/-- Linear coefficient `B(z) = 1 - z + (1 - τ σ) z^2 + (τ σ - σ + 1 - τ) z^3 ∈ R⟦X⟧` of the
regular Motzkin kernel equation (`main.tex:885-889`). -/
noncomputable def regKernelB {R : Type*} [CommRing R] (σ τ : R) : R⟦X⟧ :=
  1 - X + C (1 - τ * σ) * X ^ 2 + C (τ * σ - σ + 1 - τ) * X ^ 3

theorem regKernelB_def {R : Type*} [CommRing R] (σ τ : R) :
    regKernelB σ τ = 1 - X + C (1 - τ * σ) * X ^ 2 + C (τ * σ - σ + 1 - τ) * X ^ 3 := by rfl

/-- Squared discriminant `W^2 ∈ R⟦X⟧` for regular Motzkin paths (`main.tex:878-880`). -/
noncomputable def regDiscriminantSq {R : Type*} [CommRing R] (σ τ : R) : R⟦X⟧ :=
  (1 - 3 * X + C (1 - τ * σ) * X ^ 2 + C (τ * σ - σ + 1 - τ) * X ^ 3) *
  (1 + X + C (1 - τ * σ) * X ^ 2 + C (τ * σ - σ + 1 - τ) * X ^ 3)

theorem regDiscriminantSq_def {R : Type*} [CommRing R] (σ τ : R) :
    regDiscriminantSq σ τ =
      (1 - 3 * X + C (1 - τ * σ) * X ^ 2 + C (τ * σ - σ + 1 - τ) * X ^ 3) *
      (1 + X + C (1 - τ * σ) * X ^ 2 + C (τ * σ - σ + 1 - τ) * X ^ 3) := by rfl

/-- Square-root series `W = √(W^2) ∈ R⟦X⟧` for regular Motzkin paths (`main.tex:878-880`). -/
noncomputable def regW {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  posSqrt (regDiscriminantSq σ τ)

theorem regW_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regW σ τ = posSqrt (regDiscriminantSq σ τ) := by rfl

/-- The bad kernel root `r_2 = (B - W) / (2 z) ∈ R⟦X⟧` (`main.tex:887-889`). -/
noncomputable def regR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  C (⅟(2 : R)) * shift (regKernelB σ τ - regW σ τ)

theorem regR2_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regR2 σ τ = C (⅟(2 : R)) * shift (regKernelB σ τ - regW σ τ) := by rfl

/-- Rescaled root `z r_1 = (B + W) / 2 ∈ R⟦X⟧` (`main.tex:885-886`). -/
noncomputable def regZR1 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  C (⅟(2 : R)) * (regKernelB σ τ + regW σ τ)

theorem regZR1_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regZR1 σ τ = C (⅟(2 : R)) * (regKernelB σ τ + regW σ τ) := by rfl

/-- Common denominator `z (u - r_1) (u - r_2) = z u^2 - B(z) u + z ∈ (R⟦X⟧)⟦X⟧`
(`main.tex:883-889`). -/
noncomputable def regKernelDenom {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  C (X : R⟦X⟧) * X ^ 2 - C (regKernelB σ τ) * X + C (X : R⟦X⟧)

theorem regKernelDenom_def {R : Type*} [CommRing R] (σ τ : R) :
    regKernelDenom σ τ = C (X : R⟦X⟧) * X ^ 2 - C (regKernelB σ τ) * X + C (X : R⟦X⟧) := by rfl

end Papers.arxiv_2501_13645
