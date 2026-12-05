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

public import Papers.arxiv_2501_13645.Defs

/-!
# Skew Motzkin Paths and Four-Layer Automaton Generating Series

Core definitions and 4-layer automaton generating series for Section 3 of
*Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bar graphs*
by Helmut Prodinger (`arXiv:2501.13645v1`).

## Main declarations

* `Papers.arxiv_2501_13645.SkewMotzkinStep`, `Papers.arxiv_2501_13645.SkewMotzkinPath`,
  `Papers.arxiv_2501_13645.IsSkewAdmissible`: skew Motzkin steps (`U, H, D, L`), paths never
  going below the `x`-axis, and admissibility (forbidding contiguous `UL` and `LU`).
* `Papers.arxiv_2501_13645.skewCountUD`, `Papers.arxiv_2501_13645.skewCountDU`,
  `Papers.arxiv_2501_13645.IsSkewPeakless`, `Papers.arxiv_2501_13645.IsSkewValleyless`,
  `Papers.arxiv_2501_13645.IsSkewCornerless`: peak and valley statistics and forbidden-pattern
  predicates on skew Motzkin paths.
* `Papers.arxiv_2501_13645.SkewLayer`, `Papers.arxiv_2501_13645.skewLayerWeight`,
  `Papers.arxiv_2501_13645.skewFSeries`, `Papers.arxiv_2501_13645.skewGSeries`,
  `Papers.arxiv_2501_13645.skewHSeries`, `Papers.arxiv_2501_13645.skewKSeries`,
  `Papers.arxiv_2501_13645.skewFGen`, `Papers.arxiv_2501_13645.skewGGen`,
  `Papers.arxiv_2501_13645.skewHGen`, `Papers.arxiv_2501_13645.skewKGen`: 4-layer automaton
  recursions and generating series for skew Motzkin paths.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics PowerSeries

/-! ## Section 3: Skew Motzkin Paths and Four-Layer Automaton Generating Series -/

/-- Steps of a skew Motzkin path (`main.tex:296-302, 1082-1086`):
`U = (1, 1)`, `H = (1, 0)`, `D = (1, -1)`, and `L = (-1, -1)`. -/
inductive SkewMotzkinStep : Type
  | up : SkewMotzkinStep
  | level : SkewMotzkinStep
  | down : SkewMotzkinStep
  | left : SkewMotzkinStep
  deriving DecidableEq, Repr

instance instFintypeSkewMotzkinStep : Fintype SkewMotzkinStep where
  elems := {.up, .level, .down, .left}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- Next height of a skew Motzkin step from height `y : ℕ`, returning `none` if the step
would go below the `x`-axis (`y = 0` with `down` or `left`). -/
def SkewMotzkinStep.nextHeight? (y : ℕ) : SkewMotzkinStep → Option ℕ
  | .up => some (y + 1)
  | .level => some y
  | .down => match y with | 0 => none | y' + 1 => some y'
  | .left => match y with | 0 => none | y' + 1 => some y'

@[simp]
theorem SkewMotzkinStep.nextHeight?_up (y : ℕ) :
    SkewMotzkinStep.nextHeight? y .up = some (y + 1) := by rfl

@[simp]
theorem SkewMotzkinStep.nextHeight?_level (y : ℕ) :
    SkewMotzkinStep.nextHeight? y .level = some y := by rfl

@[simp]
theorem SkewMotzkinStep.nextHeight?_down_zero :
    SkewMotzkinStep.nextHeight? 0 .down = none := by rfl

@[simp]
theorem SkewMotzkinStep.nextHeight?_down_succ (y : ℕ) :
    SkewMotzkinStep.nextHeight? (y + 1) .down = some y := by rfl

@[simp]
theorem SkewMotzkinStep.nextHeight?_left_zero :
    SkewMotzkinStep.nextHeight? 0 .left = none := by rfl

@[simp]
theorem SkewMotzkinStep.nextHeight?_left_succ (y : ℕ) :
    SkewMotzkinStep.nextHeight? (y + 1) .left = some y := by rfl

/-- Lattice path of `p` skew Motzkin steps starting at height `j` and ending at height `l`,
never going below the `x`-axis. -/
inductive SkewMotzkinPath : ℕ → ℕ → ℕ → Type
  | nil (j : ℕ) : SkewMotzkinPath 0 j j
  | cons {p j k l : ℕ} (s : SkewMotzkinStep) (hs : s.nextHeight? j = some k)
      (tail : SkewMotzkinPath p k l) : SkewMotzkinPath (p + 1) j l
  deriving DecidableEq

/-- Indicator of a forbidden overlap pair `UL` or `LU` in a skew Motzkin path
(`main.tex:296-300, 1083`). -/
def isForbiddenSkewPair (s₁ s₂ : SkewMotzkinStep) : Bool :=
  (s₁ == .up && s₂ == .left) || (s₁ == .left && s₂ == .up)

theorem isForbiddenSkewPair_def (s₁ s₂ : SkewMotzkinStep) :
    isForbiddenSkewPair s₁ s₂ =
      ((s₁ == .up && s₂ == .left) || (s₁ == .left && s₂ == .up)) := by rfl

@[simp]
theorem isForbiddenSkewPair_iff (s₁ s₂ : SkewMotzkinStep) :
    isForbiddenSkewPair s₁ s₂ = true ↔
      (s₁ = .up ∧ s₂ = .left) ∨ (s₁ = .left ∧ s₂ = .up) := by
  simp [isForbiddenSkewPair]

/-- Boolean check that neither `UL` nor `LU` occurs as a contiguous subword in a skew Motzkin
path (`main.tex:296-300, 1083`). -/
def skewAdmissibleBool : ∀ {p j l : ℕ}, SkewMotzkinPath p j l → Bool
  | 0, _, _, .nil _ => true
  | 1, _, _, .cons _ _ (.nil _) => true
  | _ + 2, _, _, .cons s₁ _ (.cons s₂ hs₂ tail) =>
      !isForbiddenSkewPair s₁ s₂ && skewAdmissibleBool (.cons s₂ hs₂ tail)

@[simp]
theorem skewAdmissibleBool_nil (j : ℕ) :
    skewAdmissibleBool (SkewMotzkinPath.nil j) = true := by rfl

@[simp]
theorem skewAdmissibleBool_singleton {j l : ℕ} (s : SkewMotzkinStep)
    (hs : s.nextHeight? j = some l) :
    skewAdmissibleBool (SkewMotzkinPath.cons s hs (.nil l)) = true := by rfl

@[simp]
theorem skewAdmissibleBool_cons_cons {p j k m l : ℕ} (s₁ s₂ : SkewMotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : SkewMotzkinPath p m l) :
    skewAdmissibleBool (SkewMotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      (!isForbiddenSkewPair s₁ s₂ && skewAdmissibleBool (.cons s₂ hs₂ tail)) := by rfl

/-- A skew Motzkin path is admissible if neither `UL` nor `LU` occurs as a contiguous subword
(`main.tex:296-300, 1083`). -/
def IsSkewAdmissible {p j l : ℕ} (ω : SkewMotzkinPath p j l) : Prop :=
  skewAdmissibleBool ω = true

theorem isSkewAdmissible_def {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewAdmissible ω = (skewAdmissibleBool ω = true) := by rfl

@[simp]
theorem isSkewAdmissible_iff {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewAdmissible ω ↔ skewAdmissibleBool ω = true := by rfl

instance instDecidableIsSkewAdmissible {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    Decidable (IsSkewAdmissible ω) :=
  inferInstanceAs (Decidable (skewAdmissibleBool ω = true))

/-- Number of contiguous `UD` subwords in a skew Motzkin path. -/
def skewCountUD : ∀ {p j l : ℕ}, SkewMotzkinPath p j l → ℕ
  | 0, _, _, .nil _ => 0
  | 1, _, _, .cons _ _ (.nil _) => 0
  | _ + 2, _, _, .cons s₁ _ (.cons s₂ hs₂ tail) =>
      (if s₁ == .up && s₂ == .down then 1 else 0) + skewCountUD (.cons s₂ hs₂ tail)

@[simp]
theorem skewCountUD_nil (j : ℕ) : skewCountUD (SkewMotzkinPath.nil j) = 0 := by rfl

@[simp]
theorem skewCountUD_singleton {j l : ℕ} (s : SkewMotzkinStep)
    (hs : s.nextHeight? j = some l) :
    skewCountUD (SkewMotzkinPath.cons s hs (.nil l)) = 0 := by rfl

@[simp]
theorem skewCountUD_cons_cons {p j k m l : ℕ} (s₁ s₂ : SkewMotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : SkewMotzkinPath p m l) :
    skewCountUD (SkewMotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      (if s₁ == .up && s₂ == .down then 1 else 0) + skewCountUD (.cons s₂ hs₂ tail) := by rfl

/-- Number of contiguous `DU` subwords in a skew Motzkin path. -/
def skewCountDU : ∀ {p j l : ℕ}, SkewMotzkinPath p j l → ℕ
  | 0, _, _, .nil _ => 0
  | 1, _, _, .cons _ _ (.nil _) => 0
  | _ + 2, _, _, .cons s₁ _ (.cons s₂ hs₂ tail) =>
      (if s₁ == .down && s₂ == .up then 1 else 0) + skewCountDU (.cons s₂ hs₂ tail)

@[simp]
theorem skewCountDU_nil (j : ℕ) : skewCountDU (SkewMotzkinPath.nil j) = 0 := by rfl

@[simp]
theorem skewCountDU_singleton {j l : ℕ} (s : SkewMotzkinStep)
    (hs : s.nextHeight? j = some l) :
    skewCountDU (SkewMotzkinPath.cons s hs (.nil l)) = 0 := by rfl

@[simp]
theorem skewCountDU_cons_cons {p j k m l : ℕ} (s₁ s₂ : SkewMotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : SkewMotzkinPath p m l) :
    skewCountDU (SkewMotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      (if s₁ == .down && s₂ == .up then 1 else 0) + skewCountDU (.cons s₂ hs₂ tail) := by rfl

/-- A skew Motzkin path is peakless if it is admissible and contains no contiguous `UD`. -/
def IsSkewPeakless {p j l : ℕ} (ω : SkewMotzkinPath p j l) : Prop :=
  IsSkewAdmissible ω ∧ skewCountUD ω = 0

theorem isSkewPeakless_def {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewPeakless ω = (IsSkewAdmissible ω ∧ skewCountUD ω = 0) := by rfl

@[simp]
theorem isSkewPeakless_iff {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewPeakless ω ↔ IsSkewAdmissible ω ∧ skewCountUD ω = 0 := by rfl

/-- A skew Motzkin path is valleyless if it is admissible and contains no contiguous `DU`. -/
def IsSkewValleyless {p j l : ℕ} (ω : SkewMotzkinPath p j l) : Prop :=
  IsSkewAdmissible ω ∧ skewCountDU ω = 0

theorem isSkewValleyless_def {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewValleyless ω = (IsSkewAdmissible ω ∧ skewCountDU ω = 0) := by rfl

@[simp]
theorem isSkewValleyless_iff {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewValleyless ω ↔ IsSkewAdmissible ω ∧ skewCountDU ω = 0 := by rfl

/-- A skew Motzkin path is cornerless if it is admissible and contains neither `UD` nor `DU`. -/
def IsSkewCornerless {p j l : ℕ} (ω : SkewMotzkinPath p j l) : Prop :=
  IsSkewAdmissible ω ∧ skewCountUD ω = 0 ∧ skewCountDU ω = 0

theorem isSkewCornerless_def {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewCornerless ω = (IsSkewAdmissible ω ∧ skewCountUD ω = 0 ∧ skewCountDU ω = 0) := by rfl

@[simp]
theorem isSkewCornerless_iff {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    IsSkewCornerless ω ↔ IsSkewAdmissible ω ∧ skewCountUD ω = 0 ∧ skewCountDU ω = 0 := by rfl

/-- The four state layers of the skew Motzkin automaton in Figure 9 (`\label{purpelUDDU2}`,
`main.tex:1085-1187`): `layerF` (`U`), `layerG` (start or `H`), `layerH` (`D`), `layerK` (`L`). -/
inductive SkewLayer : Type
  | layerF : SkewLayer
  | layerG : SkewLayer
  | layerH : SkewLayer
  | layerK : SkewLayer
  deriving DecidableEq, Repr

instance instFintypeSkewLayer : Fintype SkewLayer where
  elems := {.layerF, .layerG, .layerH, .layerK}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- Classify the state layer of a skew Motzkin path according to its last step
(with the empty path `nil` in `layerG`). -/
def skewEndLayer : ∀ {p j l : ℕ}, SkewMotzkinPath p j l → SkewLayer
  | 0, _, _, .nil _ => .layerG
  | 1, _, _, .cons .up _ (.nil _) => .layerF
  | 1, _, _, .cons .level _ (.nil _) => .layerG
  | 1, _, _, .cons .down _ (.nil _) => .layerH
  | 1, _, _, .cons .left _ (.nil _) => .layerK
  | _ + 2, _, _, .cons _ _ (.cons s₂ hs₂ tail) =>
      skewEndLayer (.cons s₂ hs₂ tail)

@[simp]
theorem skewEndLayer_nil (j : ℕ) : skewEndLayer (SkewMotzkinPath.nil j) = .layerG := by rfl

@[simp]
theorem skewEndLayer_singleton_up {j l : ℕ} (hs : SkewMotzkinStep.up.nextHeight? j = some l) :
    skewEndLayer (SkewMotzkinPath.cons .up hs (.nil l)) = .layerF := by rfl

@[simp]
theorem skewEndLayer_singleton_level {j l : ℕ}
    (hs : SkewMotzkinStep.level.nextHeight? j = some l) :
    skewEndLayer (SkewMotzkinPath.cons .level hs (.nil l)) = .layerG := by rfl

@[simp]
theorem skewEndLayer_singleton_down {j l : ℕ} (hs : SkewMotzkinStep.down.nextHeight? j = some l) :
    skewEndLayer (SkewMotzkinPath.cons .down hs (.nil l)) = .layerH := by rfl

@[simp]
theorem skewEndLayer_singleton_left {j l : ℕ} (hs : SkewMotzkinStep.left.nextHeight? j = some l) :
    skewEndLayer (SkewMotzkinPath.cons .left hs (.nil l)) = .layerK := by rfl

@[simp]
theorem skewEndLayer_cons_cons {p j k m l : ℕ} (s₁ s₂ : SkewMotzkinStep)
    (hs₁ : s₁.nextHeight? j = some k) (hs₂ : s₂.nextHeight? k = some m)
    (tail : SkewMotzkinPath p m l) :
    skewEndLayer (SkewMotzkinPath.cons s₁ hs₁ (.cons s₂ hs₂ tail)) =
      skewEndLayer (.cons s₂ hs₂ tail) := by rfl

/-- Step-by-step coefficient recursion for the 4-layer skew Motzkin automaton
(`main.tex:1182-1187`): `skewLayerWeight σ τ n layer i` is the coefficient of `z^n` in
`f_i`, `g_i`, `h_i`, `k_i`. -/
def skewLayerWeight {R : Type*} [Semiring R] (σ τ : R) :
    ℕ → SkewLayer → ℕ → R
  | 0, .layerF, _ => 0
  | 0, .layerG, 0 => 1
  | 0, .layerG, _ + 1 => 0
  | 0, .layerH, _ => 0
  | 0, .layerK, _ => 0
  | _ + 1, .layerF, 0 => 0
  | n + 1, .layerF, i + 1 =>
      skewLayerWeight σ τ n .layerF i +
      skewLayerWeight σ τ n .layerG i +
      σ * skewLayerWeight σ τ n .layerH i
  | n + 1, .layerG, i =>
      skewLayerWeight σ τ n .layerF i +
      skewLayerWeight σ τ n .layerG i +
      skewLayerWeight σ τ n .layerH i +
      skewLayerWeight σ τ n .layerK i
  | n + 1, .layerH, i =>
      τ * skewLayerWeight σ τ n .layerF (i + 1) +
      skewLayerWeight σ τ n .layerG (i + 1) +
      skewLayerWeight σ τ n .layerH (i + 1) +
      skewLayerWeight σ τ n .layerK (i + 1)
  | n + 1, .layerK, i =>
      skewLayerWeight σ τ n .layerG (i + 1) +
      skewLayerWeight σ τ n .layerH (i + 1) +
      skewLayerWeight σ τ n .layerK (i + 1)

@[simp]
theorem skewLayerWeight_zero_layerF {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewLayerWeight σ τ 0 .layerF i = 0 := by rfl

@[simp]
theorem skewLayerWeight_zero_layerG_zero {R : Type*} [Semiring R] (σ τ : R) :
    skewLayerWeight σ τ 0 .layerG 0 = 1 := by rfl

@[simp]
theorem skewLayerWeight_zero_layerG_succ {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewLayerWeight σ τ 0 .layerG (i + 1) = 0 := by rfl

@[simp]
theorem skewLayerWeight_zero_layerH {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewLayerWeight σ τ 0 .layerH i = 0 := by rfl

@[simp]
theorem skewLayerWeight_zero_layerK {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewLayerWeight σ τ 0 .layerK i = 0 := by rfl

@[simp]
theorem skewLayerWeight_succ_layerF_zero {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    skewLayerWeight σ τ (n + 1) .layerF 0 = 0 := by rfl

@[simp]
theorem skewLayerWeight_succ_layerF_succ {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    skewLayerWeight σ τ (n + 1) .layerF (i + 1) =
      skewLayerWeight σ τ n .layerF i +
      skewLayerWeight σ τ n .layerG i +
      σ * skewLayerWeight σ τ n .layerH i := by rfl

@[simp]
theorem skewLayerWeight_succ_layerG {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    skewLayerWeight σ τ (n + 1) .layerG i =
      skewLayerWeight σ τ n .layerF i +
      skewLayerWeight σ τ n .layerG i +
      skewLayerWeight σ τ n .layerH i +
      skewLayerWeight σ τ n .layerK i := by rfl

@[simp]
theorem skewLayerWeight_succ_layerH {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    skewLayerWeight σ τ (n + 1) .layerH i =
      τ * skewLayerWeight σ τ n .layerF (i + 1) +
      skewLayerWeight σ τ n .layerG (i + 1) +
      skewLayerWeight σ τ n .layerH (i + 1) +
      skewLayerWeight σ τ n .layerK (i + 1) := by rfl

@[simp]
theorem skewLayerWeight_succ_layerK {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    skewLayerWeight σ τ (n + 1) .layerK i =
      skewLayerWeight σ τ n .layerG (i + 1) +
      skewLayerWeight σ τ n .layerH (i + 1) +
      skewLayerWeight σ τ n .layerK (i + 1) := by rfl

/-- Total weight at length `n` and height `i` across all four skew layers
(`f_i + g_i + h_i + k_i`). -/
def skewTotalWeight {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) : R :=
  skewLayerWeight σ τ n .layerF i +
  skewLayerWeight σ τ n .layerG i +
  skewLayerWeight σ τ n .layerH i +
  skewLayerWeight σ τ n .layerK i

theorem skewTotalWeight_def {R : Type*} [Semiring R] (σ τ : R) (n i : ℕ) :
    skewTotalWeight σ τ n i =
      skewLayerWeight σ τ n .layerF i +
      skewLayerWeight σ τ n .layerG i +
      skewLayerWeight σ τ n .layerH i +
      skewLayerWeight σ τ n .layerK i := by rfl

/-- Generating series `f_j(z) ∈ R⟦X⟧` for skew layer `F` at level `j` (`main.tex:1183`). -/
def skewFSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerF j

theorem skewFSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    skewFSeries σ τ j = PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerF j := by rfl

@[simp]
theorem coeff_skewFSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (skewFSeries σ τ j) = skewLayerWeight σ τ n .layerF j := by
  simp [skewFSeries_def]

/-- Generating series `g_j(z) ∈ R⟦X⟧` for skew layer `G` at level `j` (`main.tex:1184`). -/
def skewGSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerG j

theorem skewGSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    skewGSeries σ τ j = PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerG j := by rfl

@[simp]
theorem coeff_skewGSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (skewGSeries σ τ j) = skewLayerWeight σ τ n .layerG j := by
  simp [skewGSeries_def]

/-- Generating series `h_j(z) ∈ R⟦X⟧` for skew layer `H` at level `j` (`main.tex:1185`). -/
def skewHSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerH j

theorem skewHSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    skewHSeries σ τ j = PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerH j := by rfl

@[simp]
theorem coeff_skewHSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (skewHSeries σ τ j) = skewLayerWeight σ τ n .layerH j := by
  simp [skewHSeries_def]

/-- Generating series `k_j(z) ∈ R⟦X⟧` for skew layer `K` at level `j` (`main.tex:1186`). -/
def skewKSeries {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerK j

theorem skewKSeries_def {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    skewKSeries σ τ j = PowerSeries.mk fun n ↦ skewLayerWeight σ τ n .layerK j := by rfl

@[simp]
theorem coeff_skewKSeries {R : Type*} [Semiring R] (σ τ : R) (j n : ℕ) :
    coeff n (skewKSeries σ τ j) = skewLayerWeight σ τ n .layerK j := by
  simp [skewKSeries_def]

/-- Total skew excursion generating series `f_0(z) + g_0(z) + h_0(z) + k_0(z) ∈ R⟦X⟧`
(`main.tex:1278`). -/
def skewExcursionSeries {R : Type*} [Semiring R] (σ τ : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ skewTotalWeight σ τ n 0

theorem skewExcursionSeries_def {R : Type*} [Semiring R] (σ τ : R) :
    skewExcursionSeries σ τ = PowerSeries.mk fun n ↦ skewTotalWeight σ τ n 0 := by rfl

@[simp]
theorem coeff_skewExcursionSeries {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    coeff n (skewExcursionSeries σ τ) = skewTotalWeight σ τ n 0 := by
  simp [skewExcursionSeries_def]

/-- Bivariate generating series `F(u) = ∑_{j ≥ 0} u^j f_j(z) ∈ (R⟦X⟧)⟦X⟧` for skew Motzkin
paths (`main.tex:1190`). -/
def skewFGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewFSeries σ τ)

theorem skewFGen_def {R : Type*} [Semiring R] (σ τ : R) :
    skewFGen σ τ = PowerSeries.mk (skewFSeries σ τ) := by rfl

@[simp]
theorem coeff_skewFGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (skewFGen σ τ) = skewFSeries σ τ j := by
  simp [skewFGen_def]

/-- Bivariate generating series `G(u) = ∑_{j ≥ 0} u^j g_j(z) ∈ (R⟦X⟧)⟦X⟧` for skew Motzkin
paths (`main.tex:1191`). -/
def skewGGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewGSeries σ τ)

theorem skewGGen_def {R : Type*} [Semiring R] (σ τ : R) :
    skewGGen σ τ = PowerSeries.mk (skewGSeries σ τ) := by rfl

@[simp]
theorem coeff_skewGGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (skewGGen σ τ) = skewGSeries σ τ j := by
  simp [skewGGen_def]

/-- Bivariate generating series `H(u) = ∑_{j ≥ 0} u^j h_j(z) ∈ (R⟦X⟧)⟦X⟧` for skew Motzkin
paths (`main.tex:1192`). -/
def skewHGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewHSeries σ τ)

theorem skewHGen_def {R : Type*} [Semiring R] (σ τ : R) :
    skewHGen σ τ = PowerSeries.mk (skewHSeries σ τ) := by rfl

@[simp]
theorem coeff_skewHGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (skewHGen σ τ) = skewHSeries σ τ j := by
  simp [skewHGen_def]

/-- Bivariate generating series `K(u) = ∑_{j ≥ 0} u^j k_j(z) ∈ (R⟦X⟧)⟦X⟧` for skew Motzkin
paths (`main.tex:1193`). -/
def skewKGen {R : Type*} [Semiring R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewKSeries σ τ)

theorem skewKGen_def {R : Type*} [Semiring R] (σ τ : R) :
    skewKGen σ τ = PowerSeries.mk (skewKSeries σ τ) := by rfl

@[simp]
theorem coeff_skewKGen {R : Type*} [Semiring R] (σ τ : R) (j : ℕ) :
    coeff j (skewKGen σ τ) = skewKSeries σ τ j := by
  simp [skewKGen_def]

/-- Linear coefficient `B_skew(z) ∈ R⟦X⟧` of the skew Motzkin kernel equation
(`main.tex:1234-1238`). -/
noncomputable def skewKernelB {R : Type*} [CommRing R] (σ τ : R) : R⟦X⟧ :=
  1 - X + C (2 - σ * τ) * X ^ 2 + C (2 - σ - τ + σ * τ) * X ^ 3

theorem skewKernelB_def {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelB σ τ = 1 - X + C (2 - σ * τ) * X ^ 2 + C (2 - σ - τ + σ * τ) * X ^ 3 := by rfl

/-- Squared discriminant `W^2 ∈ R⟦X⟧` for skew Motzkin paths (`main.tex:1224-1231`). -/
noncomputable def skewDiscriminantSq {R : Type*} [CommRing R] (σ τ : R) : R⟦X⟧ :=
  1 - 2 * X + C (-3 - 2 * σ * τ) * X ^ 2 + C (4 * σ * τ - 2 * τ - 2 * σ) * X ^ 3 +
  C (-2 * σ * τ + 2 * τ + σ ^ 2 * τ ^ 2 + 2 * σ) * X ^ 4 +
  C (-4 * τ - 4 * σ + 8 + 2 * τ ^ 2 * σ + 2 * σ ^ 2 * τ - 2 * σ ^ 2 * τ ^ 2) * X ^ 5 +
  C (τ ^ 2 - 4 * τ + σ ^ 2 - 4 * σ + 4 + 6 * τ * σ -
     2 * τ ^ 2 * σ - 2 * σ ^ 2 * τ + σ ^ 2 * τ ^ 2) * X ^ 6

theorem skewDiscriminantSq_def {R : Type*} [CommRing R] (σ τ : R) :
    skewDiscriminantSq σ τ =
      1 - 2 * X + C (-3 - 2 * σ * τ) * X ^ 2 + C (4 * σ * τ - 2 * τ - 2 * σ) * X ^ 3 +
      C (-2 * σ * τ + 2 * τ + σ ^ 2 * τ ^ 2 + 2 * σ) * X ^ 4 +
      C (-4 * τ - 4 * σ + 8 + 2 * τ ^ 2 * σ + 2 * σ ^ 2 * τ - 2 * σ ^ 2 * τ ^ 2) * X ^ 5 +
      C (τ ^ 2 - 4 * τ + σ ^ 2 - 4 * σ + 4 + 6 * τ * σ -
         2 * τ ^ 2 * σ - 2 * σ ^ 2 * τ + σ ^ 2 * τ ^ 2) * X ^ 6 := by rfl

/-- Square-root series `W = √(W^2) ∈ R⟦X⟧` for skew Motzkin paths (`main.tex:1224-1231`). -/
noncomputable def skewW {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  posSqrt (skewDiscriminantSq σ τ)

theorem skewW_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewW σ τ = posSqrt (skewDiscriminantSq σ τ) := by rfl

/-- The bad kernel root `r_2 = (B_skew - W) / (2 z) ∈ R⟦X⟧` for skew Motzkin paths
(`main.tex:1236-1238`). -/
noncomputable def skewR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  C (⅟(2 : R)) * shift (skewKernelB σ τ - skewW σ τ)

theorem skewR2_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewR2 σ τ = C (⅟(2 : R)) * shift (skewKernelB σ τ - skewW σ τ) := by rfl

/-- Rescaled root `z r_1 = (B_skew + W) / 2 ∈ R⟦X⟧` for skew Motzkin paths
(`main.tex:1234-1235`). -/
noncomputable def skewZR1 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  C (⅟(2 : R)) * (skewKernelB σ τ + skewW σ τ)

theorem skewZR1_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewZR1 σ τ = C (⅟(2 : R)) * (skewKernelB σ τ + skewW σ τ) := by rfl

/-- Common denominator `z (u - r_1) (u - r_2) = z u^2 - B_skew(z) u + (2 z - σ τ z^3) ∈ (R⟦X⟧)⟦X⟧`
for skew Motzkin paths (`main.tex:1200-1203, 1222-1239`). -/
noncomputable def skewKernelDenom {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  C (X : R⟦X⟧) * X ^ 2 - C (skewKernelB σ τ) * X +
  C ((2 : R⟦X⟧) * X - C (σ * τ) * X ^ 3)

theorem skewKernelDenom_def {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelDenom σ τ =
      C (X : R⟦X⟧) * X ^ 2 - C (skewKernelB σ τ) * X +
      C ((2 : R⟦X⟧) * X - C (σ * τ) * X ^ 3) := by rfl

end Papers.arxiv_2501_13645
