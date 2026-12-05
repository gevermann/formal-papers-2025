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

public import Papers.arxiv_2501_13645.SkewDefs

/-!
# Skew Motzkin Four-Layer Automaton and Linear Functional System

Formalization of the combinatorial 4-layer automaton equivalence, univariate series recursions,
bivariate functional equations, and Cramer elimination into explicit numerators for Section 3 of
*Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bar graphs*
by Helmut Prodinger (`arXiv:2501.13645v1`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2501_13645.SkewMotzkinPath.snoc`,
  `Papers.arxiv_2501_13645.SkewMotzkinPath.equivSuccLeft`,
  `Papers.arxiv_2501_13645.SkewMotzkinPath.equivSuccRight`,
  `Papers.arxiv_2501_13645.instFintypeSkewMotzkinPath`: right-append, step decompositions, and
  finiteness for skew Motzkin paths.
* `Papers.arxiv_2501_13645.skewLayerWeight_eq_sum`,
  `Papers.arxiv_2501_13645.skewTotalWeight_eq_sum`,
  `Papers.arxiv_2501_13645.skewTotalWeight_one_one`,
  `Papers.arxiv_2501_13645.skewTotalWeight_one_zero`,
  `Papers.arxiv_2501_13645.skewTotalWeight_zero_one`,
  `Papers.arxiv_2501_13645.skewTotalWeight_zero_zero`: equivalence between the 4-layer automaton
  weights and weighted sums over admissible skew Motzkin paths.
* `Papers.arxiv_2501_13645.skewFSeries_zero`, `Papers.arxiv_2501_13645.skewFSeries_succ`,
  `Papers.arxiv_2501_13645.skewGSeries_eq`, `Papers.arxiv_2501_13645.skewHSeries_eq`,
  `Papers.arxiv_2501_13645.skewKSeries_eq`: univariate generating-series recursions.
* `Papers.arxiv_2501_13645.skewFGen_eq`, `Papers.arxiv_2501_13645.skewGGen_eq`,
  `Papers.arxiv_2501_13645.X_mul_skewHGen_eq`,
  `Papers.arxiv_2501_13645.X_mul_skewKGen_eq`: bivariate functional equations.
* `Papers.arxiv_2501_13645.skewNumF`, `Papers.arxiv_2501_13645.skewNumG`,
  `Papers.arxiv_2501_13645.skewNumH`, `Papers.arxiv_2501_13645.skewNumK`,
  `Papers.arxiv_2501_13645.skewKernelDenom_mul_skewFGen`,
  `Papers.arxiv_2501_13645.skewKernelDenom_mul_skewGGen`,
  `Papers.arxiv_2501_13645.skewKernelDenom_mul_skewHGen`,
  `Papers.arxiv_2501_13645.skewKernelDenom_mul_skewKGen`: explicit Cramer numerators and linear
  system elimination.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics PowerSeries

/-! ## Right-Append, Step Decompositions, and Fintype API for `SkewMotzkinPath` -/

instance instDecidableIsSkewPeakless {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    Decidable (IsSkewPeakless ω) :=
  decidable_of_iff (IsSkewAdmissible ω ∧ skewCountUD ω = 0) (isSkewPeakless_iff ω).symm

instance instDecidableIsSkewValleyless {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    Decidable (IsSkewValleyless ω) :=
  decidable_of_iff (IsSkewAdmissible ω ∧ skewCountDU ω = 0) (isSkewValleyless_iff ω).symm

instance instDecidableIsSkewCornerless {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    Decidable (IsSkewCornerless ω) :=
  decidable_of_iff (IsSkewAdmissible ω ∧ skewCountUD ω = 0 ∧ skewCountDU ω = 0)
    (isSkewCornerless_iff ω).symm

/-- Append a single skew Motzkin step to the right end of a skew Motzkin path. -/
def SkewMotzkinPath.snoc {p j k l : ℕ} :
    SkewMotzkinPath p j k → (s : SkewMotzkinStep) → s.nextHeight? k = some l →
      SkewMotzkinPath (p + 1) j l
  | .nil _, s, hs => .cons s hs (.nil _)
  | .cons s₀ hs₀ tail, s, hs => .cons s₀ hs₀ (tail.snoc s hs)

@[simp]
theorem SkewMotzkinPath.snoc_nil {j l : ℕ} (s : SkewMotzkinStep)
    (hs : s.nextHeight? j = some l) :
    (SkewMotzkinPath.nil j).snoc s hs = .cons s hs (.nil l) := by rfl

@[simp]
theorem SkewMotzkinPath.snoc_cons {p j k m l : ℕ} (s₀ : SkewMotzkinStep)
    (hs₀ : s₀.nextHeight? j = some k) (tail : SkewMotzkinPath p k m)
    (s : SkewMotzkinStep) (hs : s.nextHeight? m = some l) :
    (SkewMotzkinPath.cons s₀ hs₀ tail).snoc s hs = .cons s₀ hs₀ (tail.snoc s hs) := by rfl

/-- Decomposition of length-`p + 1` skew Motzkin paths by their first step
(`up`, `level`, `down`, `left`). -/
def SkewMotzkinPath.equivSuccLeft (p j l : ℕ) :
    SkewMotzkinPath (p + 1) j l ≃
      SkewMotzkinPath p (j + 1) l ⊕ SkewMotzkinPath p j l ⊕
      (match j with | 0 => Empty | j' + 1 => SkewMotzkinPath p j' l) ⊕
      (match j with | 0 => Empty | j' + 1 => SkewMotzkinPath p j' l) where
  toFun
    | .cons .up hs tail => Sum.inl (Option.some.inj (by simpa using hs) ▸ tail)
    | .cons .level hs tail => Sum.inr (Sum.inl (Option.some.inj (by simpa using hs) ▸ tail))
    | .cons .down hs tail =>
      match j, hs, tail with
      | 0, hs, _ => False.elim (by simp at hs)
      | _ + 1, hs, tail =>
        Sum.inr (Sum.inr (Sum.inl (Option.some.inj (by simpa using hs) ▸ tail)))
    | .cons .left hs tail =>
      match j, hs, tail with
      | 0, hs, _ => False.elim (by simp at hs)
      | _ + 1, hs, tail =>
        Sum.inr (Sum.inr (Sum.inr (Option.some.inj (by simpa using hs) ▸ tail)))
  invFun
    | Sum.inl tail => .cons .up (SkewMotzkinStep.nextHeight?_up j) tail
    | Sum.inr (Sum.inl tail) => .cons .level (SkewMotzkinStep.nextHeight?_level j) tail
    | Sum.inr (Sum.inr (Sum.inl y)) =>
      match j, y with
      | 0, y => y.elim
      | j' + 1, y => .cons .down (SkewMotzkinStep.nextHeight?_down_succ j') y
    | Sum.inr (Sum.inr (Sum.inr y)) =>
      match j, y with
      | 0, y => y.elim
      | j' + 1, y => .cons .left (SkewMotzkinStep.nextHeight?_left_succ j') y
  left_inv ω := by
    cases ω with
    | @cons _ _ k _ s hs tail =>
      cases s with
      | up => obtain rfl : j + 1 = k := Option.some.inj (by simpa using hs); rfl
      | level => obtain rfl : j = k := Option.some.inj (by simpa using hs); rfl
      | down =>
        cases j with
        | zero => simp at hs
        | succ j' => obtain rfl : j' = k := Option.some.inj (by simpa using hs); rfl
      | left =>
        cases j with
        | zero => simp at hs
        | succ j' => obtain rfl : j' = k := Option.some.inj (by simpa using hs); rfl
  right_inv x := by
    rcases x with t | t | y | y
    · rfl
    · rfl
    · cases j with | zero => exact y.elim | succ _ => rfl
    · cases j with | zero => exact y.elim | succ _ => rfl

@[simp]
theorem SkewMotzkinPath.equivSuccLeft_symm_inl {p j l : ℕ}
    (ω : SkewMotzkinPath p (j + 1) l) :
    (SkewMotzkinPath.equivSuccLeft p j l).symm (Sum.inl ω) =
      .cons .up (SkewMotzkinStep.nextHeight?_up j) ω := by rfl

@[simp]
theorem SkewMotzkinPath.equivSuccLeft_symm_inr_inl {p j l : ℕ}
    (ω : SkewMotzkinPath p j l) :
    (SkewMotzkinPath.equivSuccLeft p j l).symm (Sum.inr (Sum.inl ω)) =
      .cons .level (SkewMotzkinStep.nextHeight?_level j) ω := by rfl

@[simp]
theorem SkewMotzkinPath.equivSuccLeft_symm_inr_inr_inl {p j l : ℕ}
    (ω : SkewMotzkinPath p j l) :
    (SkewMotzkinPath.equivSuccLeft p (j + 1) l).symm (Sum.inr (Sum.inr (Sum.inl ω))) =
      .cons .down (SkewMotzkinStep.nextHeight?_down_succ j) ω := by rfl

@[simp]
theorem SkewMotzkinPath.equivSuccLeft_symm_inr_inr_inr {p j l : ℕ}
    (ω : SkewMotzkinPath p j l) :
    (SkewMotzkinPath.equivSuccLeft p (j + 1) l).symm (Sum.inr (Sum.inr (Sum.inr ω))) =
      .cons .left (SkewMotzkinStep.nextHeight?_left_succ j) ω := by rfl

private def mapSplitSkewRight {p j k l : ℕ} (s : SkewMotzkinStep)
    (hs : s.nextHeight? j = some k) :
    ((match l with | 0 => Empty | l' + 1 => SkewMotzkinPath p k l') ⊕
      SkewMotzkinPath p k l ⊕ SkewMotzkinPath p k (l + 1) ⊕ SkewMotzkinPath p k (l + 1)) →
    ((match l with | 0 => Empty | l' + 1 => SkewMotzkinPath (p + 1) j l') ⊕
      SkewMotzkinPath (p + 1) j l ⊕ SkewMotzkinPath (p + 1) j (l + 1) ⊕
      SkewMotzkinPath (p + 1) j (l + 1))
  | Sum.inl y => Sum.inl (match l, y with | 0, y => y.elim | _ + 1, y => .cons s hs y)
  | Sum.inr (Sum.inl y) => Sum.inr (Sum.inl (.cons s hs y))
  | Sum.inr (Sum.inr (Sum.inl y)) => Sum.inr (Sum.inr (Sum.inl (.cons s hs y)))
  | Sum.inr (Sum.inr (Sum.inr y)) => Sum.inr (Sum.inr (Sum.inr (.cons s hs y)))

private def splitSkewRight : ∀ {p j l : ℕ}, SkewMotzkinPath (p + 1) j l →
    (match l with | 0 => Empty | l' + 1 => SkewMotzkinPath p j l') ⊕
    SkewMotzkinPath p j l ⊕ SkewMotzkinPath p j (l + 1) ⊕ SkewMotzkinPath p j (l + 1)
  | 0, j, l, .cons s hs (.nil _) =>
    match s, hs with
    | .up, hs =>
      match l, hs with
      | 0, hs => False.elim (by simp at hs)
      | l' + 1, hs => Sum.inl (Nat.succ.inj (Option.some.inj (by simpa using hs)) ▸ .nil j)
    | .level, hs =>
      Sum.inr (Sum.inl (Option.some.inj (by simpa using hs) ▸ .nil j))
    | .down, hs =>
      match j, hs with
      | 0, hs => False.elim (by simp at hs)
      | j' + 1, hs =>
        Sum.inr (Sum.inr (Sum.inl ((Option.some.inj (by simpa using hs) : j' = l) ▸
          .nil (j' + 1))))
    | .left, hs =>
      match j, hs with
      | 0, hs => False.elim (by simp at hs)
      | j' + 1, hs =>
        Sum.inr (Sum.inr (Sum.inr ((Option.some.inj (by simpa using hs) : j' = l) ▸
          .nil (j' + 1))))
  | _ + 1, _, _, .cons s hs tail => mapSplitSkewRight s hs (splitSkewRight tail)

private def joinSkewRight {p j l : ℕ} :
    ((match l with | 0 => Empty | l' + 1 => SkewMotzkinPath p j l') ⊕
      SkewMotzkinPath p j l ⊕ SkewMotzkinPath p j (l + 1) ⊕ SkewMotzkinPath p j (l + 1)) →
    SkewMotzkinPath (p + 1) j l
  | Sum.inl y => match l, y with
    | 0, y => y.elim
    | l' + 1, y => y.snoc .up (SkewMotzkinStep.nextHeight?_up l')
  | Sum.inr (Sum.inl y) => y.snoc .level (SkewMotzkinStep.nextHeight?_level l)
  | Sum.inr (Sum.inr (Sum.inl y)) => y.snoc .down (SkewMotzkinStep.nextHeight?_down_succ l)
  | Sum.inr (Sum.inr (Sum.inr y)) => y.snoc .left (SkewMotzkinStep.nextHeight?_left_succ l)

private theorem splitSkewRight_cons_succ {p j k l : ℕ} (s : SkewMotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : SkewMotzkinPath (p + 1) k l) :
    splitSkewRight (.cons s hs tail) = mapSplitSkewRight s hs (splitSkewRight tail) := by rfl

private theorem joinSkewRight_splitSkewRight :
    ∀ {p j l : ℕ} (ω : SkewMotzkinPath (p + 1) j l),
      joinSkewRight (splitSkewRight ω) = ω
  | 0, j, l, .cons s hs (.nil _) => by
    cases s with
    | up =>
      cases l with
      | zero => simp at hs
      | succ l' => obtain rfl : j = l' := Nat.succ.inj (Option.some.inj (by simpa using hs)); rfl
    | level => obtain rfl : j = l := Option.some.inj (by simpa using hs); rfl
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = l := Option.some.inj (by simpa using hs); rfl
    | left =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = l := Option.some.inj (by simpa using hs); rfl
  | _ + 1, _, l, .cons s hs tail => by
    have ih := joinSkewRight_splitSkewRight tail
    rw [splitSkewRight_cons_succ]
    cases h : splitSkewRight tail with
    | inl y =>
      rw [h] at ih
      cases l with
      | zero => exact y.elim
      | succ l' =>
        simp only [mapSplitSkewRight, joinSkewRight, SkewMotzkinPath.snoc_cons]
        exact congrArg (SkewMotzkinPath.cons s hs) ih
    | inr x =>
      rcases x with y | y | y <;>
        (rw [h] at ih; simp only [mapSplitSkewRight, joinSkewRight, SkewMotzkinPath.snoc_cons];
          exact congrArg (SkewMotzkinPath.cons s hs) ih)

private theorem splitSkewRight_snoc_up {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    splitSkewRight (ω.snoc .up (SkewMotzkinStep.nextHeight?_up l)) = Sum.inl ω := by
  induction p generalizing j with
  | zero => cases ω; rfl
  | succ p ih =>
    cases ω with
    | cons s hs tail => rw [SkewMotzkinPath.snoc_cons, splitSkewRight_cons_succ, ih tail]; rfl

private theorem splitSkewRight_snoc_level {p j l : ℕ} (ω : SkewMotzkinPath p j l) :
    splitSkewRight (ω.snoc .level (SkewMotzkinStep.nextHeight?_level l)) = Sum.inr (Sum.inl ω) := by
  induction p generalizing j with
  | zero => cases ω; rfl
  | succ p ih =>
    cases ω with
    | cons s hs tail => rw [SkewMotzkinPath.snoc_cons, splitSkewRight_cons_succ, ih tail]; rfl

private theorem splitSkewRight_snoc_down {p j l : ℕ} (ω : SkewMotzkinPath p j (l + 1)) :
    splitSkewRight (ω.snoc .down (SkewMotzkinStep.nextHeight?_down_succ l)) =
      Sum.inr (Sum.inr (Sum.inl ω)) := by
  induction p generalizing j with
  | zero => cases ω; rfl
  | succ p ih =>
    cases ω with
    | cons s hs tail => rw [SkewMotzkinPath.snoc_cons, splitSkewRight_cons_succ, ih tail]; rfl

private theorem splitSkewRight_snoc_left {p j l : ℕ} (ω : SkewMotzkinPath p j (l + 1)) :
    splitSkewRight (ω.snoc .left (SkewMotzkinStep.nextHeight?_left_succ l)) =
      Sum.inr (Sum.inr (Sum.inr ω)) := by
  induction p generalizing j with
  | zero => cases ω; rfl
  | succ p ih =>
    cases ω with
    | cons s hs tail => rw [SkewMotzkinPath.snoc_cons, splitSkewRight_cons_succ, ih tail]; rfl

/-- Decomposition of length-`p + 1` skew Motzkin paths by their last step
(`up`, `level`, `down`, `left`). -/
def SkewMotzkinPath.equivSuccRight (p j l : ℕ) :
    SkewMotzkinPath (p + 1) j l ≃
      (match l with | 0 => Empty | l' + 1 => SkewMotzkinPath p j l') ⊕
      SkewMotzkinPath p j l ⊕ SkewMotzkinPath p j (l + 1) ⊕ SkewMotzkinPath p j (l + 1) where
  toFun := splitSkewRight
  invFun := joinSkewRight
  left_inv := joinSkewRight_splitSkewRight
  right_inv x := by
    rcases x with y | y | y | y
    · cases l with
      | zero => exact y.elim
      | succ l' => exact splitSkewRight_snoc_up y
    · exact splitSkewRight_snoc_level y
    · exact splitSkewRight_snoc_down y
    · exact splitSkewRight_snoc_left y

@[simp]
theorem SkewMotzkinPath.equivSuccRight_symm_inl {p j l' : ℕ}
    (ω : SkewMotzkinPath p j l') :
    (SkewMotzkinPath.equivSuccRight p j (l' + 1)).symm (Sum.inl ω) =
      ω.snoc .up (SkewMotzkinStep.nextHeight?_up l') := by rfl

@[simp]
theorem SkewMotzkinPath.equivSuccRight_symm_inr_inl {p j l : ℕ}
    (ω : SkewMotzkinPath p j l) :
    (SkewMotzkinPath.equivSuccRight p j l).symm (Sum.inr (Sum.inl ω)) =
      ω.snoc .level (SkewMotzkinStep.nextHeight?_level l) := by rfl

@[simp]
theorem SkewMotzkinPath.equivSuccRight_symm_inr_inr_inl {p j l : ℕ}
    (ω : SkewMotzkinPath p j (l + 1)) :
    (SkewMotzkinPath.equivSuccRight p j l).symm (Sum.inr (Sum.inr (Sum.inl ω))) =
      ω.snoc .down (SkewMotzkinStep.nextHeight?_down_succ l) := by rfl

@[simp]
theorem SkewMotzkinPath.equivSuccRight_symm_inr_inr_inr {p j l : ℕ}
    (ω : SkewMotzkinPath p j (l + 1)) :
    (SkewMotzkinPath.equivSuccRight p j l).symm (Sum.inr (Sum.inr (Sum.inr ω))) =
      ω.snoc .left (SkewMotzkinStep.nextHeight?_left_succ l) := by rfl

instance instFintypeSkewMotzkinPath : ∀ {p j l : ℕ}, Fintype (SkewMotzkinPath p j l)
  | 0, j, l =>
    if h : j = l then ⟨{h ▸ .nil j}, fun ω ↦ by cases ω; simp⟩
    else ⟨∅, fun ω ↦ by cases ω; exact False.elim (h rfl)⟩
  | p + 1, j, l =>
    let _ : Fintype (SkewMotzkinPath p (j + 1) l) := instFintypeSkewMotzkinPath
    let _ : Fintype (SkewMotzkinPath p j l) := instFintypeSkewMotzkinPath
    let _ : Fintype (match j with | 0 => Empty | j' + 1 => SkewMotzkinPath p j' l) := by
      cases j
      · exact inferInstanceAs (Fintype Empty)
      · exact instFintypeSkewMotzkinPath
    Fintype.ofEquiv _ (SkewMotzkinPath.equivSuccLeft p j l).symm

/-- Appending a step on the right determines the ending state layer directly from that step. -/
@[simp]
theorem skewEndLayer_snoc {p j k l : ℕ} (ω : SkewMotzkinPath p j k)
    (s : SkewMotzkinStep) (hs : s.nextHeight? k = some l) :
    skewEndLayer (ω.snoc s hs) =
      match s with
      | .up => .layerF
      | .level => .layerG
      | .down => .layerH
      | .left => .layerK := by
  induction ω with
  | nil j => cases s <;> simp
  | cons s₀ hs₀ tail ih =>
    cases tail with
    | nil _ =>
      simp only [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_nil, skewEndLayer_cons_cons]
      cases s <;> simp
    | cons s₁ hs₁ tail' =>
      rw [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_cons, skewEndLayer_cons_cons,
        ← SkewMotzkinPath.snoc_cons]
      exact ih hs

/-- Admissibility of a right-appended skew Motzkin path forbids `UL` (`layerF` followed by
`left`) and `LU` (`layerK` followed by `up`). -/
theorem isSkewAdmissible_snoc {p j k l : ℕ} (ω : SkewMotzkinPath p j k)
    (s : SkewMotzkinStep) (hs : s.nextHeight? k = some l) :
    IsSkewAdmissible (ω.snoc s hs) ↔
      IsSkewAdmissible ω ∧
      ¬(skewEndLayer ω = .layerF ∧ s = .left) ∧
      ¬(skewEndLayer ω = .layerK ∧ s = .up) := by
  induction ω with
  | nil j => simp
  | cons s₀ hs₀ tail ih =>
    cases tail with
    | nil _ =>
      simp only [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_nil, isSkewAdmissible_iff,
        skewAdmissibleBool_cons_cons, skewAdmissibleBool_singleton, Bool.and_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isForbiddenSkewPair_iff, true_and]
      cases s₀ <;> cases s <;> simp
    | cons s₁ hs₁ tail' =>
      have hih := ih hs
      rw [SkewMotzkinPath.snoc_cons] at hih ⊢
      simp only [SkewMotzkinPath.snoc_cons, isSkewAdmissible_iff, skewAdmissibleBool_cons_cons,
        Bool.and_eq_true, skewEndLayer_cons_cons] at hih ⊢
      tauto

/-- Right-appending a step increases the `UD` peak count by `1` precisely on a `D` step from
`layerF`. -/
theorem skewCountUD_snoc {p j k l : ℕ} (ω : SkewMotzkinPath p j k)
    (s : SkewMotzkinStep) (hs : s.nextHeight? k = some l) :
    skewCountUD (ω.snoc s hs) =
      skewCountUD ω + (if skewEndLayer ω = .layerF ∧ s = .down then 1 else 0) := by
  induction ω with
  | nil j => simp
  | cons s₀ hs₀ tail ih =>
    cases tail with
    | nil _ =>
      simp only [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_nil, skewCountUD_cons_cons,
        skewCountUD_singleton, add_zero, zero_add]
      cases s₀ <;> cases s <;> simp
    | cons s₁ hs₁ tail' =>
      rw [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_cons, skewCountUD_cons_cons,
        ← SkewMotzkinPath.snoc_cons, ih hs, skewCountUD_cons_cons, skewEndLayer_cons_cons,
        add_assoc]

/-- Right-appending a step increases the `DU` valley count by `1` precisely on a `U` step from
`layerH`. -/
theorem skewCountDU_snoc {p j k l : ℕ} (ω : SkewMotzkinPath p j k)
    (s : SkewMotzkinStep) (hs : s.nextHeight? k = some l) :
    skewCountDU (ω.snoc s hs) =
      skewCountDU ω + (if skewEndLayer ω = .layerH ∧ s = .up then 1 else 0) := by
  induction ω with
  | nil j => simp
  | cons s₀ hs₀ tail ih =>
    cases tail with
    | nil _ =>
      simp only [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_nil, skewCountDU_cons_cons,
        skewCountDU_singleton, add_zero, zero_add]
      cases s₀ <;> cases s <;> simp
    | cons s₁ hs₁ tail' =>
      rw [SkewMotzkinPath.snoc_cons, SkewMotzkinPath.snoc_cons, skewCountDU_cons_cons,
        ← SkewMotzkinPath.snoc_cons, ih hs, skewCountDU_cons_cons, skewEndLayer_cons_cons,
        add_assoc]

/-! ## Combinatorial Four-Layer Automaton Equivalence -/

private theorem sum_succ_right_skew {R : Type*} [AddCommMonoid R] {n : ℕ} (i : ℕ)
    (f : ∀ {j}, SkewMotzkinPath (n + 1) 0 j → R) :
    ∑ ω : SkewMotzkinPath (n + 1) 0 i, f ω =
      (match i with
        | 0 => 0
        | i' + 1 => ∑ ω : SkewMotzkinPath n 0 i',
            f (ω.snoc .up (SkewMotzkinStep.nextHeight?_up i'))) +
      (∑ ω : SkewMotzkinPath n 0 i, f (ω.snoc .level (SkewMotzkinStep.nextHeight?_level i))) +
      (∑ ω : SkewMotzkinPath n 0 (i + 1),
        f (ω.snoc .down (SkewMotzkinStep.nextHeight?_down_succ i))) +
      (∑ ω : SkewMotzkinPath n 0 (i + 1),
        f (ω.snoc .left (SkewMotzkinStep.nextHeight?_left_succ i))) := by
  cases i with
  | zero =>
    rw [← Fintype.sum_equiv (SkewMotzkinPath.equivSuccRight n 0 0).symm
      (fun x ↦ f ((SkewMotzkinPath.equivSuccRight n 0 0).symm x)) f (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, add_assoc]
    rfl
  | succ i' =>
    rw [← Fintype.sum_equiv (SkewMotzkinPath.equivSuccRight n 0 (i' + 1)).symm
      (fun x ↦ f ((SkewMotzkinPath.equivSuccRight n 0 (i' + 1)).symm x)) f (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, add_assoc]
    rfl

private theorem sum_by_skewEndLayer {R : Type*} [AddCommMonoid R] {n k : ℕ}
    (f : SkewMotzkinPath n 0 k → R) :
    ∑ ω : SkewMotzkinPath n 0 k, f ω =
      (∑ ω : SkewMotzkinPath n 0 k, if skewEndLayer ω = .layerF then f ω else 0) +
      (∑ ω : SkewMotzkinPath n 0 k, if skewEndLayer ω = .layerG then f ω else 0) +
      (∑ ω : SkewMotzkinPath n 0 k, if skewEndLayer ω = .layerH then f ω else 0) +
      (∑ ω : SkewMotzkinPath n 0 k, if skewEndLayer ω = .layerK then f ω else 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  cases skewEndLayer ω <;> simp

private theorem sum_filter_skewEndLayer_eq {R : Type*} [AddCommMonoid R] {n k : ℕ}
    (layer : SkewLayer) (f : SkewMotzkinPath n 0 k → R) :
    (∑ ω ∈ Finset.univ.filter
        (fun ω : SkewMotzkinPath n 0 k ↦ IsSkewAdmissible ω ∧ skewEndLayer ω = layer),
        f ω) =
      ∑ ω : SkewMotzkinPath n 0 k,
        if skewEndLayer ω = layer then (if IsSkewAdmissible ω then f ω else 0) else 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hL : skewEndLayer ω = layer <;> simp [hL]

private theorem sum_snoc_step_layer {R : Type*} [CommSemiring R] {n k l : ℕ}
    (σ τ c : R) (s : SkewMotzkinStep) (hs : s.nextHeight? k = some l) (layer : SkewLayer)
    (hstep : ∀ ω : SkewMotzkinPath n 0 k, skewEndLayer ω = layer →
      (if IsSkewAdmissible (ω.snoc s hs) then
        σ ^ skewCountDU (ω.snoc s hs) * τ ^ skewCountUD (ω.snoc s hs) else 0) =
      c * (if IsSkewAdmissible ω then σ ^ skewCountDU ω * τ ^ skewCountUD ω else 0)) :
    (∑ ω : SkewMotzkinPath n 0 k,
      if skewEndLayer ω = layer then
        (if IsSkewAdmissible (ω.snoc s hs) then
          σ ^ skewCountDU (ω.snoc s hs) * τ ^ skewCountUD (ω.snoc s hs) else 0)
      else 0) =
    c * ∑ ω ∈ Finset.univ.filter
      (fun ω : SkewMotzkinPath n 0 k ↦ IsSkewAdmissible ω ∧ skewEndLayer ω = layer),
      σ ^ skewCountDU ω * τ ^ skewCountUD ω := by
  rw [sum_filter_skewEndLayer_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hL : skewEndLayer ω = layer
  · simp only [hL, ↓reduceIte]
    exact hstep ω hL
  · simp only [hL, ↓reduceIte, mul_zero]

private theorem sum_snoc_neutral {R : Type*} [CommSemiring R] {n k l : ℕ}
    (σ τ : R) (s : SkewMotzkinStep) (hs : s.nextHeight? k = some l) (layer : SkewLayer)
    (h1 : ¬(layer = .layerF ∧ s = .left)) (h2 : ¬(layer = .layerK ∧ s = .up))
    (h3 : ¬(layer = .layerF ∧ s = .down)) (h4 : ¬(layer = .layerH ∧ s = .up)) :
    (∑ ω : SkewMotzkinPath n 0 k,
      if skewEndLayer ω = layer then
        (if IsSkewAdmissible (ω.snoc s hs) then
          σ ^ skewCountDU (ω.snoc s hs) * τ ^ skewCountUD (ω.snoc s hs) else 0)
      else 0) =
    ∑ ω ∈ Finset.univ.filter
      (fun ω : SkewMotzkinPath n 0 k ↦ IsSkewAdmissible ω ∧ skewEndLayer ω = layer),
      σ ^ skewCountDU ω * τ ^ skewCountUD ω := by
  simpa only [one_mul] using sum_snoc_step_layer σ τ 1 s hs layer fun ω hL ↦ by
    simp only [isSkewAdmissible_snoc, skewCountDU_snoc, skewCountUD_snoc, hL, h1, h2, h3, h4,
      not_false_eq_true, and_true, ↓reduceIte, add_zero, one_mul]

private theorem sum_up_branch_eq_zero {R : Type*} [CommSemiring R] (σ τ : R)
    (n i : ℕ) (layer : SkewLayer) (hl : layer ≠ .layerF) :
    (match i with
      | 0 => (0 : R)
      | i' + 1 => ∑ ω : SkewMotzkinPath n 0 i',
          if IsSkewAdmissible (ω.snoc .up (SkewMotzkinStep.nextHeight?_up i')) ∧
            skewEndLayer (ω.snoc .up (SkewMotzkinStep.nextHeight?_up i')) = layer then
            σ ^ skewCountDU (ω.snoc .up (SkewMotzkinStep.nextHeight?_up i')) *
            τ ^ skewCountUD (ω.snoc .up (SkewMotzkinStep.nextHeight?_up i'))
          else 0) = 0 := by
  cases i with
  | zero => rfl
  | succ i' =>
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    simp [hl.symm]

/-- Equivalence between the 4-layer automaton weights `skewLayerWeight` and weighted sums over
admissible skew Motzkin paths ending in the given layer. -/
theorem skewLayerWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ : R)
    (n i : ℕ) (layer : SkewLayer) :
    skewLayerWeight σ τ n layer i =
      ∑ ω ∈ Finset.univ.filter
        (fun ω : SkewMotzkinPath n 0 i ↦ IsSkewAdmissible ω ∧ skewEndLayer ω = layer),
        σ ^ skewCountDU ω * τ ^ skewCountUD ω := by
  induction n generalizing i layer with
  | zero =>
    cases i with
    | zero =>
      have huniv : (Finset.univ : Finset (SkewMotzkinPath 0 0 0)) = {.nil 0} := by
        ext ω; cases ω; simp
      rw [Finset.sum_filter, huniv, Finset.sum_singleton]
      cases layer <;> simp
    | succ i' =>
      have hempty : (Finset.univ : Finset (SkewMotzkinPath 0 0 (i' + 1))) = ∅ := by
        ext ω; cases ω
      rw [Finset.sum_filter, hempty, Finset.sum_empty]
      cases layer <;> simp
  | succ n ih =>
    rw [Finset.sum_filter,
      sum_succ_right_skew i (fun {_} ω ↦
        if IsSkewAdmissible ω ∧ skewEndLayer ω = layer then
          σ ^ skewCountDU ω * τ ^ skewCountUD ω else 0)]
    cases layer with
    | layerF =>
      cases i with
      | zero => simp
      | succ i' =>
        simp only [skewEndLayer_snoc, reduceCtorEq, and_false, ↓reduceIte, Finset.sum_const_zero,
          add_zero, and_true, skewLayerWeight_succ_layerF_succ]
        rw [sum_by_skewEndLayer,
          sum_snoc_neutral σ τ .up _ .layerF (by decide) (by decide) (by decide) (by decide),
          sum_snoc_neutral σ τ .up _ .layerG (by decide) (by decide) (by decide) (by decide),
          sum_snoc_step_layer σ τ σ .up _ .layerH (fun ω hL ↦ by
            simp only [isSkewAdmissible_snoc, skewCountDU_snoc, skewCountUD_snoc, hL,
              reduceCtorEq, and_false, not_false_eq_true, and_true, ↓reduceIte,
              add_zero, pow_succ', mul_assoc, mul_ite, mul_zero]),
          sum_snoc_step_layer σ τ 0 .up _ .layerK (fun ω hL ↦ by
            simp only [isSkewAdmissible_snoc, hL, and_self, not_true_eq_false, and_false,
              ↓reduceIte, zero_mul])]
        simp [ih]
    | layerG =>
      rw [sum_up_branch_eq_zero σ τ n i .layerG (by decide)]
      simp only [zero_add, skewEndLayer_snoc, reduceCtorEq, and_false, ↓reduceIte,
        Finset.sum_const_zero, add_zero, and_true, skewLayerWeight_succ_layerG]
      rw [sum_by_skewEndLayer,
        sum_snoc_neutral σ τ .level _ .layerF (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .level _ .layerG (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .level _ .layerH (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .level _ .layerK (by decide) (by decide) (by decide) (by decide)]
      simp [ih]
    | layerH =>
      rw [sum_up_branch_eq_zero σ τ n i .layerH (by decide)]
      simp only [zero_add, skewEndLayer_snoc, reduceCtorEq, and_false, ↓reduceIte,
        Finset.sum_const_zero, add_zero, and_true, skewLayerWeight_succ_layerH]
      rw [sum_by_skewEndLayer,
        sum_snoc_step_layer σ τ τ .down _ .layerF (fun ω hL ↦ by
          simp only [isSkewAdmissible_snoc, skewCountDU_snoc, skewCountUD_snoc, hL,
            reduceCtorEq, and_false, not_false_eq_true, and_true, ↓reduceIte,
            add_zero, pow_succ', mul_left_comm, mul_ite, mul_zero]),
        sum_snoc_neutral σ τ .down _ .layerG (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .down _ .layerH (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .down _ .layerK (by decide) (by decide) (by decide) (by decide)]
      simp [ih]
    | layerK =>
      rw [sum_up_branch_eq_zero σ τ n i .layerK (by decide)]
      simp only [zero_add, skewEndLayer_snoc, reduceCtorEq, and_false, ↓reduceIte,
        Finset.sum_const_zero, and_true, skewLayerWeight_succ_layerK]
      rw [sum_by_skewEndLayer,
        sum_snoc_step_layer σ τ 0 .left _ .layerF (fun ω hL ↦ by
          simp only [isSkewAdmissible_snoc, hL, and_self, not_true_eq_false, and_false,
            false_and, ↓reduceIte, zero_mul]),
        sum_snoc_neutral σ τ .left _ .layerG (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .left _ .layerH (by decide) (by decide) (by decide) (by decide),
        sum_snoc_neutral σ τ .left _ .layerK (by decide) (by decide) (by decide) (by decide)]
      simp [ih]

/-- Total 4-layer weight equals the weighted sum over all admissible skew Motzkin paths. -/
theorem skewTotalWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ : R) (n i : ℕ) :
    skewTotalWeight σ τ n i =
      ∑ ω ∈ Finset.univ.filter (fun ω : SkewMotzkinPath n 0 i ↦ IsSkewAdmissible ω),
        σ ^ skewCountDU ω * τ ^ skewCountUD ω := by
  rw [skewTotalWeight_def, skewLayerWeight_eq_sum, skewLayerWeight_eq_sum,
    skewLayerWeight_eq_sum, skewLayerWeight_eq_sum]
  simp only [sum_filter_skewEndLayer_eq]
  rw [← sum_by_skewEndLayer, Finset.sum_filter]

/-- At `σ = 1, τ = 1`, `skewTotalWeight` counts all admissible skew Motzkin paths. -/
theorem skewTotalWeight_one_one (n i : ℕ) :
    skewTotalWeight (1 : ℕ) 1 n i =
      Fintype.card {ω : SkewMotzkinPath n 0 i // IsSkewAdmissible ω} := by
  rw [skewTotalWeight_eq_sum, Fintype.card_subtype]
  simp

/-- At `σ = 1, τ = 0`, `skewTotalWeight` counts peakless skew Motzkin paths. -/
theorem skewTotalWeight_one_zero (n i : ℕ) :
    skewTotalWeight (1 : ℕ) 0 n i =
      Fintype.card {ω : SkewMotzkinPath n 0 i // IsSkewPeakless ω} := by
  rw [skewTotalWeight_eq_sum, Fintype.card_subtype, Finset.sum_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hU : skewCountUD ω = 0 <;> simp [hU, zero_pow]

/-- At `σ = 0, τ = 1`, `skewTotalWeight` counts valleyless skew Motzkin paths. -/
theorem skewTotalWeight_zero_one (n i : ℕ) :
    skewTotalWeight (0 : ℕ) 1 n i =
      Fintype.card {ω : SkewMotzkinPath n 0 i // IsSkewValleyless ω} := by
  rw [skewTotalWeight_eq_sum, Fintype.card_subtype, Finset.sum_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hD : skewCountDU ω = 0 <;> simp [hD, zero_pow]

/-- At `σ = 0, τ = 0`, `skewTotalWeight` counts cornerless skew Motzkin paths. -/
theorem skewTotalWeight_zero_zero (n i : ℕ) :
    skewTotalWeight (0 : ℕ) 0 n i =
      Fintype.card {ω : SkewMotzkinPath n 0 i // IsSkewCornerless ω} := by
  rw [skewTotalWeight_eq_sum, Fintype.card_subtype, Finset.sum_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hU : skewCountUD ω = 0 <;> by_cases hD : skewCountDU ω = 0 <;>
    simp [hU, hD, zero_pow]

/-- No skew Motzkin path of length `n` can reach height `i > n` from height `0`. -/
theorem skewLayerWeight_eq_zero_of_lt {R : Type*} [Semiring R] (σ τ : R)
    {n i : ℕ} (layer : SkewLayer) (h : n < i) :
    skewLayerWeight σ τ n layer i = 0 := by
  induction n generalizing i layer with
  | zero =>
    cases i with
    | zero => omega
    | succ i' => cases layer <;> simp
  | succ n ih =>
    cases layer with
    | layerF =>
      cases i with
      | zero => omega
      | succ i' =>
        have h' : n < i' := by omega
        simp [ih .layerF h', ih .layerG h', ih .layerH h']
    | layerG =>
      have h' : n < i := by omega
      simp [ih .layerF h', ih .layerG h', ih .layerH h', ih .layerK h']
    | layerH =>
      have h' : n < i + 1 := by omega
      simp [ih .layerF h', ih .layerG h', ih .layerH h', ih .layerK h']
    | layerK =>
      have h' : n < i + 1 := by omega
      simp [ih .layerG h', ih .layerH h', ih .layerK h']

/-! ## Univariate Series Recursions -/

private theorem skewLayerWeight_layerF_zero {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    skewLayerWeight σ τ n .layerF 0 = 0 := by
  cases n <;> simp

/-- Base boundary condition `f_0(z) = 0` for the skew layer `F` series. -/
@[simp]
theorem skewFSeries_zero {R : Type*} [Semiring R] (σ τ : R) :
    skewFSeries σ τ 0 = 0 := by
  ext n
  simp [skewLayerWeight_layerF_zero]

/-- Recursion `f_{i+1} = z f_i + z g_i + σ z h_i` for skew layer `F`. -/
theorem skewFSeries_succ {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewFSeries σ τ (i + 1) =
      X * skewFSeries σ τ i + X * skewGSeries σ τ i + C σ * X * skewHSeries σ τ i := by
  ext n
  cases n with
  | zero => simp [mul_assoc]
  | succ n => simp [mul_assoc, PowerSeries.coeff_succ_X_mul]

/-- Recursion `g_i = [i = 0] + z f_i + z g_i + z h_i + z k_i` for skew layer `G`. -/
theorem skewGSeries_eq {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewGSeries σ τ i =
      (if i = 0 then 1 else 0) +
      X * skewFSeries σ τ i + X * skewGSeries σ τ i +
      X * skewHSeries σ τ i + X * skewKSeries σ τ i := by
  ext n
  cases n with
  | zero => cases i <;> simp
  | succ n =>
    cases i <;> simp [PowerSeries.coeff_succ_X_mul, skewLayerWeight_layerF_zero]

/-- Recursion `h_i = τ z f_{i+1} + z g_{i+1} + z h_{i+1} + z k_{i+1}` for skew layer `H`. -/
theorem skewHSeries_eq {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewHSeries σ τ i =
      C τ * X * skewFSeries σ τ (i + 1) + X * skewGSeries σ τ (i + 1) +
      X * skewHSeries σ τ (i + 1) + X * skewKSeries σ τ (i + 1) := by
  ext n
  cases n with
  | zero => simp [mul_assoc]
  | succ n => simp [mul_assoc, PowerSeries.coeff_succ_X_mul]

/-- Recursion `k_i = z g_{i+1} + z h_{i+1} + z k_{i+1}` for skew layer `K`. -/
theorem skewKSeries_eq {R : Type*} [Semiring R] (σ τ : R) (i : ℕ) :
    skewKSeries σ τ i =
      X * skewGSeries σ τ (i + 1) + X * skewHSeries σ τ (i + 1) +
      X * skewKSeries σ τ (i + 1) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul]

/-! ## Bivariate Functional Equations -/

/-- Bivariate functional equation `F(u) = z u F(u) + z u G(u) + σ z u H(u)`. -/
theorem skewFGen_eq {R : Type*} [Semiring R] (σ τ : R) :
    skewFGen σ τ =
      C (X : R⟦X⟧) * X * skewFGen σ τ +
      C (X : R⟦X⟧) * X * skewGGen σ τ +
      C (C σ * X) * X * skewHGen σ τ := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero => simp [mul_assoc]
  | succ j =>
    simp only [map_add, coeff_skewFGen, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_skewGGen, coeff_skewHGen]
    rw [skewFSeries_succ, mul_assoc]

/-- Bivariate functional equation `G(u) = 1 + z F(u) + z G(u) + z H(u) + z K(u)`. -/
theorem skewGGen_eq {R : Type*} [Semiring R] (σ τ : R) :
    skewGGen σ τ =
      1 + C (X : R⟦X⟧) * skewFGen σ τ + C (X : R⟦X⟧) * skewGGen σ τ +
      C (X : R⟦X⟧) * skewHGen σ τ + C (X : R⟦X⟧) * skewKGen σ τ := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero =>
    simp only [map_add, coeff_skewGGen, coeff_one, ↓reduceIte, PowerSeries.coeff_C_mul,
      coeff_skewFGen, coeff_skewHGen, coeff_skewKGen]
    conv_lhs => rw [skewGSeries_eq]
    simp
  | succ j =>
    simp only [map_add, coeff_skewGGen, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, zero_add, PowerSeries.coeff_C_mul, coeff_skewFGen, coeff_skewHGen,
      coeff_skewKGen]
    conv_lhs => rw [skewGSeries_eq]
    simp

/-- Bivariate functional equation
`u H(u) = τ z F(u) + z (G(u) - G(0)) + z (H(u) - H(0)) + z (K(u) - K(0))`. -/
theorem X_mul_skewHGen_eq {R : Type*} [Ring R] (σ τ : R) :
    X * skewHGen σ τ =
      C (C τ * X) * skewFGen σ τ +
      C (X : R⟦X⟧) * (skewGGen σ τ - C (skewGSeries σ τ 0)) +
      C (X : R⟦X⟧) * (skewHGen σ τ - C (skewHSeries σ τ 0)) +
      C (X : R⟦X⟧) * (skewKGen σ τ - C (skewKSeries σ τ 0)) := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero =>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_zero_X_mul, coeff_skewFGen,
      coeff_skewGGen, coeff_skewHGen, coeff_skewKGen, coeff_zero_C, skewFSeries_zero, mul_zero,
      sub_self, add_zero]
  | succ j =>
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_skewHGen, coeff_skewFGen, coeff_skewGGen, coeff_skewKGen, coeff_succ_C, sub_zero]
    rw [skewHSeries_eq]

/-- Bivariate functional equation
`u K(u) = z (G(u) - G(0)) + z (H(u) - H(0)) + z (K(u) - K(0))`. -/
theorem X_mul_skewKGen_eq {R : Type*} [Ring R] (σ τ : R) :
    X * skewKGen σ τ =
      C (X : R⟦X⟧) * (skewGGen σ τ - C (skewGSeries σ τ 0)) +
      C (X : R⟦X⟧) * (skewHGen σ τ - C (skewHSeries σ τ 0)) +
      C (X : R⟦X⟧) * (skewKGen σ τ - C (skewKSeries σ τ 0)) := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero =>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_zero_X_mul,
      coeff_skewGGen, coeff_skewHGen, coeff_skewKGen, coeff_zero_C, sub_self, mul_zero, add_zero]
  | succ j =>
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_skewKGen, coeff_skewGGen, coeff_skewHGen, coeff_succ_C, sub_zero]
    rw [skewKSeries_eq]

/-! ## Explicit Cramer Numerators and Linear System Elimination -/

/-- Explicit Cramer numerator `ℱ(u, z)` for `F(u)` in the skew Motzkin linear system. -/
noncomputable def skewNumF {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X; let s : (R⟦X⟧)⟦X⟧ := C (C σ);
  let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
  let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
  -z * u * (-2 * z ^ 2 * k0 + z ^ 2 * s * k0 + z ^ 2 * s * g0 + z ^ 2 * s * h0 -
    k0 * z * s - g0 * z * s - h0 * z * s - 2 * z ^ 2 * g0 - 2 * z ^ 2 * h0 +
    z * s - 2 * z + u)

theorem skewNumF_def {R : Type*} [CommRing R] (σ τ : R) :
    skewNumF σ τ =
      (let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X; let s : (R⟦X⟧)⟦X⟧ := C (C σ);
      let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
      let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
      -z * u * (-2 * z ^ 2 * k0 + z ^ 2 * s * k0 + z ^ 2 * s * g0 + z ^ 2 * s * h0 -
        k0 * z * s - g0 * z * s - h0 * z * s - 2 * z ^ 2 * g0 - 2 * z ^ 2 * h0 +
        z * s - 2 * z + u)) := by rfl

/-- Explicit Cramer numerator `𝒢(u, z)` for `G(u)` in the skew Motzkin linear system. -/
noncomputable def skewNumG {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X;
  let s : (R⟦X⟧)⟦X⟧ := C (C σ); let t : (R⟦X⟧)⟦X⟧ := C (C τ);
  let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
  let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
  -z ^ 3 * s * t - z ^ 4 * s * t * g0 - z ^ 4 * s * t * h0 - z ^ 4 * s * t * k0 +
  u * z ^ 2 * s * t + z * u ^ 2 - 2 * z ^ 2 * u +
  k0 * z ^ 3 * u * s + g0 * z ^ 3 * u * s + h0 * z ^ 3 * u * s -
  2 * z ^ 3 * u * k0 - 2 * z ^ 3 * u * g0 - 2 * z ^ 3 * u * h0 +
  2 * z ^ 2 * g0 + 2 * z ^ 2 * h0 + 2 * z ^ 2 * k0 + 2 * z - u

theorem skewNumG_def {R : Type*} [CommRing R] (σ τ : R) :
    skewNumG σ τ =
      (let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X;
      let s : (R⟦X⟧)⟦X⟧ := C (C σ); let t : (R⟦X⟧)⟦X⟧ := C (C τ);
      let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
      let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
      -z ^ 3 * s * t - z ^ 4 * s * t * g0 - z ^ 4 * s * t * h0 - z ^ 4 * s * t * k0 +
      u * z ^ 2 * s * t + z * u ^ 2 - 2 * z ^ 2 * u +
      k0 * z ^ 3 * u * s + g0 * z ^ 3 * u * s + h0 * z ^ 3 * u * s -
      2 * z ^ 3 * u * k0 - 2 * z ^ 3 * u * g0 - 2 * z ^ 3 * u * h0 +
      2 * z ^ 2 * g0 + 2 * z ^ 2 * h0 + 2 * z ^ 2 * k0 + 2 * z - u) := by rfl

/-- Explicit Cramer numerator `ℋ(u, z)` for `H(u)` in the skew Motzkin linear system. -/
noncomputable def skewNumH {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X; let t : (R⟦X⟧)⟦X⟧ := C (C τ);
  let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
  let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
  (t * z ^ 2 + z ^ 3 * t * g0 + z ^ 3 * t * h0 + z ^ 3 * t * k0 - t * z * u +
    h0 + g0 - z * k0 + z * u - z * g0 - z * h0 -
    u * z * g0 - u * z * h0 - u * z * k0 - 1 + k0) * z

theorem skewNumH_def {R : Type*} [CommRing R] (σ τ : R) :
    skewNumH σ τ =
      (let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X; let t : (R⟦X⟧)⟦X⟧ := C (C τ);
      let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
      let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
      (t * z ^ 2 + z ^ 3 * t * g0 + z ^ 3 * t * h0 + z ^ 3 * t * k0 - t * z * u +
        h0 + g0 - z * k0 + z * u - z * g0 - z * h0 -
        u * z * g0 - u * z * h0 - u * z * k0 - 1 + k0) * z) := by rfl

/-- Explicit Cramer numerator `𝒦(u, z)` for `K(u)` in the skew Motzkin linear system. -/
noncomputable def skewNumK {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X;
  let s : (R⟦X⟧)⟦X⟧ := C (C σ); let t : (R⟦X⟧)⟦X⟧ := C (C τ);
  let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
  let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
  z * (z ^ 2 * s * t - z ^ 2 * s * t * h0 - z ^ 2 * s * t * k0 + z ^ 3 * s * t * g0 -
    z ^ 2 * s * t * g0 + h0 + z ^ 3 * s * t * h0 + z ^ 3 * s * t * k0 +
    g0 - z * k0 + z * u - z * g0 - z * h0 -
    u * z * g0 - u * z * h0 - t * z ^ 2 - z ^ 3 * t * g0 - z ^ 3 * t * h0 -
    u * z * k0 - 1 + k0 - z ^ 3 * t * k0)

theorem skewNumK_def {R : Type*} [CommRing R] (σ τ : R) :
    skewNumK σ τ =
      (let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X;
      let s : (R⟦X⟧)⟦X⟧ := C (C σ); let t : (R⟦X⟧)⟦X⟧ := C (C τ);
      let g0 : (R⟦X⟧)⟦X⟧ := C (skewGSeries σ τ 0); let h0 : (R⟦X⟧)⟦X⟧ := C (skewHSeries σ τ 0);
      let k0 : (R⟦X⟧)⟦X⟧ := C (skewKSeries σ τ 0);
      z * (z ^ 2 * s * t - z ^ 2 * s * t * h0 - z ^ 2 * s * t * k0 + z ^ 3 * s * t * g0 -
        z ^ 2 * s * t * g0 + h0 + z ^ 3 * s * t * h0 + z ^ 3 * s * t * k0 +
        g0 - z * k0 + z * u - z * g0 - z * h0 -
        u * z * g0 - u * z * h0 - t * z ^ 2 - z ^ 3 * t * g0 - z ^ 3 * t * h0 -
        u * z * k0 - 1 + k0 - z ^ 3 * t * k0)) := by rfl

private theorem cancel_X_left {A : Type*} [Semiring A] {f g : A⟦X⟧}
    (h : X * f = X * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hn

private theorem skewKernelDenom_expanded {R : Type*} [CommRing R] (σ τ : R) :
    let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧); let u : (R⟦X⟧)⟦X⟧ := X;
    let s : (R⟦X⟧)⟦X⟧ := C (C σ); let t : (R⟦X⟧)⟦X⟧ := C (C τ);
    skewKernelDenom σ τ =
      z * u ^ 2 -
        (1 - z + (2 - s * t) * z ^ 2 + (2 - s - t + s * t) * z ^ 3) * u +
      (2 * z - s * t * z ^ 3) := by
  simp only [skewKernelDenom_def, skewKernelB_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, map_one]

private theorem skew_elim_all {A : Type*} [CommRing A]
    (z u s t g0 h0 k0 F G H K : A)
    (hF : F = z * u * F + z * u * G + s * z * u * H)
    (hG : G = 1 + z * F + z * G + z * H + z * K)
    (hH : u * H = t * z * F + z * (G - g0) + z * (H - h0) + z * (K - k0))
    (hK : u * K = z * (G - g0) + z * (H - h0) + z * (K - k0)) :
    let d := z * u ^ 2 - (1 - z + (2 - s * t) * z ^ 2 + (2 - s - t + s * t) * z ^ 3) * u +
      (2 * z - s * t * z ^ 3)
    d * F = -z * u * (-2 * z ^ 2 * k0 + z ^ 2 * s * k0 + z ^ 2 * s * g0 + z ^ 2 * s * h0 -
      k0 * z * s - g0 * z * s - h0 * z * s - 2 * z ^ 2 * g0 - 2 * z ^ 2 * h0 +
      z * s - 2 * z + u) ∧
    d * G = -z ^ 3 * s * t - z ^ 4 * s * t * g0 - z ^ 4 * s * t * h0 - z ^ 4 * s * t * k0 +
      u * z ^ 2 * s * t + z * u ^ 2 - 2 * z ^ 2 * u +
      k0 * z ^ 3 * u * s + g0 * z ^ 3 * u * s + h0 * z ^ 3 * u * s -
      2 * z ^ 3 * u * k0 - 2 * z ^ 3 * u * g0 - 2 * z ^ 3 * u * h0 +
      2 * z ^ 2 * g0 + 2 * z ^ 2 * h0 + 2 * z ^ 2 * k0 + 2 * z - u ∧
    u * (d * H) = u * ((t * z ^ 2 + z ^ 3 * t * g0 + z ^ 3 * t * h0 + z ^ 3 * t * k0 - t * z * u +
      h0 + g0 - z * k0 + z * u - z * g0 - z * h0 -
      u * z * g0 - u * z * h0 - u * z * k0 - 1 + k0) * z) ∧
    u * (d * K) = u * (z * (z ^ 2 * s * t - z ^ 2 * s * t * h0 - z ^ 2 * s * t * k0 +
      z ^ 3 * s * t * g0 - z ^ 2 * s * t * g0 + h0 + z ^ 3 * s * t * h0 + z ^ 3 * s * t * k0 +
      g0 - z * k0 + z * u - z * g0 - z * h0 - u * z * g0 - u * z * h0 - t * z ^ 2 -
      z ^ 3 * t * g0 - z ^ 3 * t * h0 - u * z * k0 - 1 + k0 - z ^ 3 * t * k0)) := by
  let r1 := F - (z * u * F + z * u * G + s * z * u * H)
  let r2 := G - (1 + z * F + z * G + z * H + z * K)
  let r3 := u * H - (t * z * F + z * (G - g0) + z * (H - h0) + z * (K - k0))
  let r4 := u * K - (z * (G - g0) + z * (H - h0) + z * (K - k0))
  have hzero : ∀ c1 c2 c3 c4 : A, c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4 = 0 := fun c1 c2 c3 c4 ↦ by
    rw [show r1 = 0 from sub_eq_zero.mpr hF, show r2 = 0 from sub_eq_zero.mpr hG,
      show r3 = 0 from sub_eq_zero.mpr hH, show r4 = 0 from sub_eq_zero.mpr hK]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hzero (-u + 2 * z + z * u) (-z * u ^ 2 + 2 * z ^ 2 * u - z ^ 2 * u * s)
      (-z * u * s + z ^ 2 * s - z ^ 2 * u + z ^ 2 * u * s) (-z ^ 2 * s - z ^ 2 * u)
    exact sub_eq_zero.mp (by rw [← h]; dsimp only [r1, r2, r3, r4]; ring)
  · have h := hzero (-z * u + 2 * z ^ 2 - z ^ 2 * t)
      (-u + 2 * z + z * u ^ 2 - 2 * z ^ 2 * u + z ^ 2 * u * s * t - z ^ 3 * s * t)
      (-z + z ^ 2 * u - z ^ 2 * u * s + z ^ 3 * s) (-z + z ^ 2 * u - z ^ 3 * s + z ^ 3 * s * t)
    exact sub_eq_zero.mp (by rw [← h]; dsimp only [r1, r2, r3, r4]; ring)
  · have h := hzero (-z * u * t + z ^ 2 * t - z ^ 2 * u + z ^ 2 * u * t)
      (-z * u + z ^ 2 * u ^ 2 - z ^ 2 * u ^ 2 * t + z ^ 3 * u * t)
      (-u + z + z * u + z * u ^ 2 - z ^ 2 * u - z ^ 3 * u)
      (-z + z ^ 2 * u + z ^ 3 * u - z ^ 3 * u * t)
    exact sub_eq_zero.mp (by rw [← h]; dsimp only [r1, r2, r3, r4]; ring)
  · have h := hzero (-z ^ 2 * t - z ^ 2 * u)
      (-z * u + z ^ 2 * u ^ 2 - z ^ 3 * u * t + z ^ 3 * u * s * t)
      (-z + z ^ 2 * u + z ^ 3 * u - z ^ 3 * u * s)
      (-u + z + z * u + z * u ^ 2 - z ^ 2 * u + z ^ 2 * u * s * t - z ^ 3 * u +
        z ^ 3 * u * t + z ^ 3 * u * s - z ^ 3 * u * s * t)
    exact sub_eq_zero.mp (by rw [← h]; dsimp only [r1, r2, r3, r4]; ring)

private theorem skew_elim_inst {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelDenom σ τ * skewFGen σ τ = skewNumF σ τ ∧
    skewKernelDenom σ τ * skewGGen σ τ = skewNumG σ τ ∧
    X * (skewKernelDenom σ τ * skewHGen σ τ) = X * skewNumH σ τ ∧
    X * (skewKernelDenom σ τ * skewKGen σ τ) = X * skewNumK σ τ := by
  rw [skewKernelDenom_expanded, skewNumF_def, skewNumG_def, skewNumH_def, skewNumK_def]
  have hF := skewFGen_eq σ τ
  have hH := X_mul_skewHGen_eq σ τ
  simp only [map_mul] at hF hH
  exact skew_elim_all (C (X : R⟦X⟧)) X (C (C σ)) (C (C τ))
    (C (skewGSeries σ τ 0)) (C (skewHSeries σ τ 0)) (C (skewKSeries σ τ 0))
    (skewFGen σ τ) (skewGGen σ τ) (skewHGen σ τ) (skewKGen σ τ)
    hF (skewGGen_eq σ τ) hH (X_mul_skewKGen_eq σ τ)

/-- Linear system elimination for `F(u)`: `z (u - r_1) (u - r_2) F(u) = ℱ(u, z)`. -/
theorem skewKernelDenom_mul_skewFGen {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelDenom σ τ * skewFGen σ τ = skewNumF σ τ :=
  (skew_elim_inst σ τ).1

/-- Linear system elimination for `G(u)`: `z (u - r_1) (u - r_2) G(u) = 𝒢(u, z)`. -/
theorem skewKernelDenom_mul_skewGGen {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelDenom σ τ * skewGGen σ τ = skewNumG σ τ :=
  (skew_elim_inst σ τ).2.1

/-- Linear system elimination for `H(u)`: `z (u - r_1) (u - r_2) H(u) = ℋ(u, z)`. -/
theorem skewKernelDenom_mul_skewHGen {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelDenom σ τ * skewHGen σ τ = skewNumH σ τ :=
  cancel_X_left (skew_elim_inst σ τ).2.2.1

/-- Linear system elimination for `K(u)`: `z (u - r_1) (u - r_2) K(u) = 𝒦(u, z)`. -/
theorem skewKernelDenom_mul_skewKGen {R : Type*} [CommRing R] (σ τ : R) :
    skewKernelDenom σ τ * skewKGen σ τ = skewNumK σ τ :=
  cancel_X_left (skew_elim_inst σ τ).2.2.2

end Papers.arxiv_2501_13645
