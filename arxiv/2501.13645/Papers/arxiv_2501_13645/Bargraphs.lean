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
# Elevated Motzkin Paths, Bargraphs, and the Deutsch–Elizalde Bijection

Path lifting and lowering, the elevation bijection for Motzkin excursions, peak and valley
behavior under right-extension, reversal, and elevation, the Deutsch–Elizalde bijection between
cornerless Motzkin paths and bargraphs, the non-intersecting planar coordinate embedding of
bargraphs, step-count balance and semi-perimeter identities, and small examples for
*Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bar graphs*
by Helmut Prodinger (`arXiv:2501.13645v1`).

## Main declarations

* `Papers.arxiv_2501_13645.liftHeight`, `Papers.arxiv_2501_13645.lowerHeight`,
  `Papers.arxiv_2501_13645.elevateMotzkin`, `Papers.arxiv_2501_13645.elevatedMotzkinEquiv`:
  vertical shifting and the elevation bijection between Motzkin excursions and elevated paths.
* `Papers.arxiv_2501_13645.countUD_reverse`, `Papers.arxiv_2501_13645.countDU_reverse`,
  `Papers.arxiv_2501_13645.isCornerless_elevateMotzkin_iff`: peak and valley counts under
  path reversal and elevation.
* `Papers.arxiv_2501_13645.isEmpty_bargraph_zero`,
  `Papers.arxiv_2501_13645.cornerlessEquivBargraph`,
  `Papers.arxiv_2501_13645.Bargraph.coord_injective`,
  `Papers.arxiv_2501_13645.cornerlessEquivBargraph_semiperimeter`: the Deutsch–Elizalde
  bijection, non-intersecting coordinate embedding, and semi-perimeter formula for bargraphs.
* `Papers.arxiv_2501_13645.card_cornerless_four`, `Papers.arxiv_2501_13645.card_bargraph_four`:
  exact enumeration of length-4 cornerless Motzkin paths and corresponding bargraphs.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics

/-! ## Step and Height Helpers for `snoc` -/

private theorem nextHeight?_succ {j k : ℕ} {s : MotzkinStep}
    (hs : s.nextHeight? j = some k) : s.nextHeight? (j + 1) = some (k + 1) := by
  cases s <;> cases j <;> simp at hs ⊢ <;> omega

private theorem nextHeight?_pred {j k : ℕ} {s : MotzkinStep}
    (hs : s.nextHeight? (j + 1) = some (k + 1)) : s.nextHeight? j = some k := by
  cases s with
  | up => simp at hs ⊢; omega
  | level => simp at hs ⊢; omega
  | down =>
    have h : j = k + 1 := Option.some.inj hs
    rw [h]; rfl

private theorem step_snoc_castSucc {p j k l : ℕ} (ω : MotzkinPath p j k)
    (s : MotzkinStep) (hs : s.nextHeight? k = some l) (i : Fin p) :
    (ω.snoc s hs).step i.castSucc = ω.step i := by
  induction ω with
  | nil _ => exact i.elim0
  | cons _ _ _ ih => exact Fin.cases rfl (fun i' ↦ ih hs i') i

private theorem step_snoc_last {p j k l : ℕ} (ω : MotzkinPath p j k)
    (s : MotzkinStep) (hs : s.nextHeight? k = some l) :
    (ω.snoc s hs).step (Fin.last p) = s := by
  induction ω with
  | nil _ => rfl
  | cons _ _ _ ih => exact ih hs

private theorem height_snoc_castSucc {p j k l : ℕ} (ω : MotzkinPath p j k)
    (s : MotzkinStep) (hs : s.nextHeight? k = some l) (t : Fin (p + 1)) :
    (ω.snoc s hs).height t.castSucc = ω.height t := by
  induction ω with
  | nil _ => fin_cases t; rfl
  | cons _ _ _ ih => exact Fin.cases rfl (fun t' ↦ ih hs t') t

/-! ## Lifting, Lowering, and the Elevation Bijection -/

/-- Vertically shift a Motzkin path upward by one unit while preserving all steps. -/
def liftHeight : ∀ {p j l : ℕ}, MotzkinPath p j l → MotzkinPath p (j + 1) (l + 1)
  | _, _, _, .nil j => .nil (j + 1)
  | _, _, _, .cons s hs tail => .cons s (nextHeight?_succ hs) (liftHeight tail)

@[simp]
theorem liftHeight_nil (j : ℕ) :
    liftHeight (MotzkinPath.nil j) = MotzkinPath.nil (j + 1) := by rfl

private theorem liftHeight_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    liftHeight (MotzkinPath.cons s hs tail) =
      MotzkinPath.cons s (nextHeight?_succ hs) (liftHeight tail) := by rfl

@[simp]
theorem step_liftHeight {p j l : ℕ} (ω : MotzkinPath p j l) (i : Fin p) :
    (liftHeight ω).step i = ω.step i := by
  induction ω with
  | nil _ => exact i.elim0
  | cons _ _ _ ih => exact Fin.cases rfl (fun i' ↦ ih i') i

@[simp]
theorem height_liftHeight {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin (p + 1)) :
    (liftHeight ω).height t = ω.height t + 1 := by
  induction ω with
  | nil _ => rfl
  | cons _ _ _ ih => exact Fin.cases rfl (fun t' ↦ ih t') t

/-- Vertically shift a strictly positive Motzkin path downward by one unit while preserving
all steps. -/
def lowerHeight : ∀ {p j l : ℕ} (ω : MotzkinPath p (j + 1) (l + 1)),
    (∀ t : Fin (p + 1), 1 ≤ ω.height t) → MotzkinPath p j l
  | 0, _, _, .nil _, _ => .nil _
  | _ + 1, _, _, .cons (k := k) s hs tail, h =>
    match k, hs, tail, h with
    | 0, _, tail, h =>
      False.elim (by have h1 : 1 ≤ tail.height 0 := h (0 : Fin _).succ; simp at h1)
    | _ + 1, hs, tail, h =>
      .cons s (nextHeight?_pred hs) (lowerHeight tail fun t ↦ h t.succ)

@[simp]
theorem step_lowerHeight {p j l : ℕ} (ω : MotzkinPath p (j + 1) (l + 1))
    (h : ∀ t : Fin (p + 1), 1 ≤ ω.height t) (i : Fin p) :
    (lowerHeight ω h).step i = ω.step i := by
  induction p generalizing j with
  | zero => exact i.elim0
  | succ p ih =>
    cases ω with
    | @cons _ _ k _ s hs tail =>
      cases k with
      | zero =>
        have h1 : 1 ≤ tail.height 0 := h (0 : Fin _).succ
        simp at h1
      | succ k' => exact Fin.cases rfl (fun i' ↦ ih tail (fun t ↦ h t.succ) i') i

@[simp]
theorem lowerHeight_liftHeight {p j l : ℕ} (ω : MotzkinPath p j l)
    (h : ∀ t : Fin (p + 1), 1 ≤ (liftHeight ω).height t) :
    lowerHeight (liftHeight ω) h = ω :=
  MotzkinPath.step_injective <| funext fun i ↦ by rw [step_lowerHeight, step_liftHeight]

@[simp]
theorem liftHeight_lowerHeight {p j l : ℕ} (ω : MotzkinPath p (j + 1) (l + 1))
    (h : ∀ t : Fin (p + 1), 1 ≤ ω.height t) :
    liftHeight (lowerHeight ω h) = ω :=
  MotzkinPath.step_injective <| funext fun i ↦ by rw [step_liftHeight, step_lowerHeight]

/-- Elevate a Motzkin excursion `ω` of length `n` by lifting it by one unit, prepending an
up-step, and appending a down-step. -/
def elevateMotzkin {n : ℕ} (ω : MotzkinPath n 0 0) : MotzkinPath (n + 2) 0 0 :=
  MotzkinPath.cons .up (MotzkinStep.nextHeight?_up 0)
    ((liftHeight ω).snoc .down (MotzkinStep.nextHeight?_down_succ 0))

theorem elevateMotzkin_def {n : ℕ} (ω : MotzkinPath n 0 0) :
    elevateMotzkin ω =
      MotzkinPath.cons .up (MotzkinStep.nextHeight?_up 0)
        ((liftHeight ω).snoc .down (MotzkinStep.nextHeight?_down_succ 0)) := by rfl

@[simp]
theorem step_elevateMotzkin_zero {n : ℕ} (ω : MotzkinPath n 0 0) :
    (elevateMotzkin ω).step 0 = .up := by rfl

@[simp]
theorem step_elevateMotzkin_last {n : ℕ} (ω : MotzkinPath n 0 0) :
    (elevateMotzkin ω).step (Fin.last (n + 1)) = .down :=
  step_snoc_last (liftHeight ω) .down (MotzkinStep.nextHeight?_down_succ 0)

@[simp]
theorem step_elevateMotzkin_inner {n : ℕ} (ω : MotzkinPath n 0 0) (i : Fin n) :
    (elevateMotzkin ω).step i.castSucc.succ = ω.step i := by
  rw [elevateMotzkin_def, MotzkinPath.step_cons_succ, step_snoc_castSucc, step_liftHeight]

theorem isElevatedMotzkin_elevateMotzkin {n : ℕ} (ω : MotzkinPath n 0 0) :
    IsElevatedMotzkin (elevateMotzkin ω) := by
  rw [isElevatedMotzkin_iff]
  intro t
  rw [elevateMotzkin_def, MotzkinPath.height_cons_succ, height_snoc_castSucc, height_liftHeight]
  omega

private def dropFirstUp {n : ℕ} (ω : MotzkinPath (n + 2) 0 0) (hω : IsElevatedMotzkin ω) :
    {tail : MotzkinPath (n + 1) 1 0 // ω = .cons .up (MotzkinStep.nextHeight?_up 0) tail} :=
  match he : MotzkinPath.equivSuccLeft (n + 1) 0 0 ω with
  | Sum.inl t =>
    ⟨t, by
      have := (MotzkinPath.equivSuccLeft (n + 1) 0 0).symm_apply_apply ω
      rw [he, MotzkinPath.equivSuccLeft_symm_inl] at this
      exact this.symm⟩
  | Sum.inr (Sum.inl t) =>
    False.elim (by
      have hEq : ω = .cons .level (MotzkinStep.nextHeight?_level 0) t := by
        have := (MotzkinPath.equivSuccLeft (n + 1) 0 0).symm_apply_apply ω
        rw [he, MotzkinPath.equivSuccLeft_symm_inr_inl] at this
        exact this.symm
      have h1 : 1 ≤ ω.height (0 : Fin (n + 1)).castSucc.succ := (isElevatedMotzkin_iff _).mp hω 0
      rw [hEq, MotzkinPath.height_cons_succ, Fin.castSucc_zero, MotzkinPath.height_zero] at h1
      omega)
  | Sum.inr (Sum.inr y) => y.elim

private def dropLastDown {n : ℕ} (tail : MotzkinPath (n + 1) 1 0)
    (ht : ∀ t : Fin (n + 1), 1 ≤ tail.height t.castSucc) :
    {mid : MotzkinPath n 1 1 // tail = mid.snoc .down (MotzkinStep.nextHeight?_down_succ 0)} :=
  match he : MotzkinPath.equivSuccRight n 1 0 tail with
  | Sum.inl y => y.elim
  | Sum.inr (Sum.inl t) =>
    False.elim (by
      have hEq : tail = t.snoc .level (MotzkinStep.nextHeight?_level 0) := by
        have := (MotzkinPath.equivSuccRight n 1 0).symm_apply_apply tail
        rw [he, MotzkinPath.equivSuccRight_symm_inr_inl] at this
        exact this.symm
      have h1 : 1 ≤ tail.height (Fin.last n).castSucc := ht (Fin.last n)
      rw [hEq, height_snoc_castSucc, MotzkinPath.height_last] at h1
      omega)
  | Sum.inr (Sum.inr t) =>
    ⟨t, by
      have := (MotzkinPath.equivSuccRight n 1 0).symm_apply_apply tail
      rw [he, MotzkinPath.equivSuccRight_symm_inr_inr] at this
      exact this.symm⟩

private def unElevateMotzkin {n : ℕ} (ω : MotzkinPath (n + 2) 0 0)
    (hω : IsElevatedMotzkin ω) : {μ : MotzkinPath n 0 0 // elevateMotzkin μ = ω} :=
  let tail := dropFirstUp ω hω
  have htail : ∀ t : Fin (n + 1), 1 ≤ tail.1.height t.castSucc := fun t ↦ by
    have h1 := (isElevatedMotzkin_iff _).mp hω t
    rwa [tail.2, MotzkinPath.height_cons_succ] at h1
  let mid := dropLastDown tail.1 htail
  have hmid : ∀ u : Fin (n + 1), 1 ≤ mid.1.height u := fun u ↦ by
    have h1 := htail u
    rwa [mid.2, height_snoc_castSucc] at h1
  ⟨lowerHeight mid.1 hmid, by
    rw [elevateMotzkin_def, liftHeight_lowerHeight, ← mid.2, ← tail.2]⟩

private theorem unElevateMotzkin_elevateMotzkin {n : ℕ} (ω : MotzkinPath n 0 0) :
    (unElevateMotzkin (elevateMotzkin ω) (isElevatedMotzkin_elevateMotzkin ω)).1 = ω := by
  have hEq := (unElevateMotzkin (elevateMotzkin ω) (isElevatedMotzkin_elevateMotzkin ω)).2
  apply MotzkinPath.step_injective
  funext i
  have hi := congrArg (fun p : MotzkinPath (n + 2) 0 0 ↦ p.step i.castSucc.succ) hEq
  simpa using hi

/-- Elevation bijection between Motzkin excursions of length `n` and elevated Motzkin paths of
length `n + 2`. -/
def elevatedMotzkinEquiv (n : ℕ) :
    MotzkinPath n 0 0 ≃ {ω : MotzkinPath (n + 2) 0 0 // IsElevatedMotzkin ω} where
  toFun ω := ⟨elevateMotzkin ω, isElevatedMotzkin_elevateMotzkin ω⟩
  invFun ω := (unElevateMotzkin ω.1 ω.2).1
  left_inv := unElevateMotzkin_elevateMotzkin
  right_inv ω := Subtype.ext (unElevateMotzkin ω.1 ω.2).2

@[simp]
theorem elevatedMotzkinEquiv_apply {n : ℕ} (ω : MotzkinPath n 0 0) :
    (elevatedMotzkinEquiv n ω).1 = elevateMotzkin ω := by rfl

/-! ## Peak and Valley Counts under `snoc`, Reversal, and Elevation -/

@[simp]
theorem countUD_liftHeight {p j l : ℕ} (ω : MotzkinPath p j l) :
    countUD (liftHeight ω) = countUD ω := by
  induction ω with
  | nil _ => simp
  | cons s₁ hs₁ tail ih =>
    cases tail with
    | nil _ => simp [liftHeight_cons]
    | cons s₂ hs₂ tail' =>
      rw [liftHeight_cons, liftHeight_cons, countUD_cons_cons, countUD_cons_cons,
        ← liftHeight_cons s₂ hs₂ tail', ih]

@[simp]
theorem countDU_liftHeight {p j l : ℕ} (ω : MotzkinPath p j l) :
    countDU (liftHeight ω) = countDU ω := by
  induction ω with
  | nil _ => simp
  | cons s₁ hs₁ tail ih =>
    cases tail with
    | nil _ => simp [liftHeight_cons]
    | cons s₂ hs₂ tail' =>
      rw [liftHeight_cons, liftHeight_cons, countDU_cons_cons, countDU_cons_cons,
        ← liftHeight_cons s₂ hs₂ tail', ih]

@[simp]
theorem motzkinEndLayer_liftHeight {p j l : ℕ} (ω : MotzkinPath p j l) :
    motzkinEndLayer (liftHeight ω) = motzkinEndLayer ω := by
  induction ω with
  | nil _ => simp
  | cons s₁ hs₁ tail ih =>
    cases tail with
    | nil _ => rw [liftHeight_cons, liftHeight_nil]; cases s₁ <;> simp
    | cons s₂ hs₂ tail' =>
      rw [liftHeight_cons, liftHeight_cons, motzkinEndLayer_cons_cons,
        motzkinEndLayer_cons_cons, ← liftHeight_cons s₂ hs₂ tail', ih]

/-- Path reversal preserves the number of `UD` peaks. -/
@[simp]
theorem countUD_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    countUD ω.reverse = countUD ω := by
  induction ω with
  | nil _ => rfl
  | cons s₁ _ tail ih =>
    cases tail with
    | nil _ =>
      rw [MotzkinPath.reverse_cons, MotzkinPath.reverse_nil, MotzkinPath.snoc_nil,
        countUD_singleton, countUD_singleton]
    | cons s₂ _ _ =>
      rw [MotzkinPath.reverse_cons, countUD_snoc, ih, countUD_cons_cons, add_comm]
      congr 1
      rw [MotzkinPath.reverse_cons, motzkinEndLayer_snoc]
      cases s₁ <;> cases s₂ <;> simp [isUDPair_def]

/-- Path reversal preserves the number of `DU` valleys. -/
@[simp]
theorem countDU_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    countDU ω.reverse = countDU ω := by
  induction ω with
  | nil _ => rfl
  | cons s₁ _ tail ih =>
    cases tail with
    | nil _ =>
      rw [MotzkinPath.reverse_cons, MotzkinPath.reverse_nil, MotzkinPath.snoc_nil,
        countDU_singleton, countDU_singleton]
    | cons s₂ _ _ =>
      rw [MotzkinPath.reverse_cons, countDU_snoc, ih, countDU_cons_cons, add_comm]
      congr 1
      rw [MotzkinPath.reverse_cons, motzkinEndLayer_snoc]
      cases s₁ <;> cases s₂ <;> simp [isDUPair_def]

private theorem motzkinEndLayer_ne_layerF_of_end_zero {p j l : ℕ} (ω : MotzkinPath p j l)
    (hl : l = 0) : motzkinEndLayer ω ≠ .layerF := by
  induction ω with
  | nil _ => simp
  | cons s₁ hs₁ tail ih =>
    cases tail with
    | nil _ => subst hl; cases s₁ <;> simp at hs₁ ⊢
    | cons _ _ _ => rw [motzkinEndLayer_cons_cons]; exact ih hl

/-- Elevating a nonempty Motzkin excursion preserves its `UD` peak count. -/
@[simp]
theorem countUD_elevateMotzkin {n : ℕ} (ω : MotzkinPath (n + 1) 0 0) :
    countUD (elevateMotzkin ω) = countUD ω := by
  cases ω with
  | cons s₀ hs₀ tail =>
    rw [elevateMotzkin_def, liftHeight_cons, MotzkinPath.snoc_cons, countUD_cons_cons]
    have hnot : isUDPair .up s₀ = false := by cases s₀ <;> simp [isUDPair_def] at hs₀ ⊢
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [← MotzkinPath.snoc_cons, ← liftHeight_cons s₀ hs₀ tail,
      countUD_snoc, countUD_liftHeight, motzkinEndLayer_liftHeight]
    have hne : motzkinEndLayer (MotzkinPath.cons s₀ hs₀ tail) ≠ .layerF :=
      motzkinEndLayer_ne_layerF_of_end_zero _ rfl
    simp [hne]

/-- Elevating any Motzkin excursion preserves its `DU` valley count. -/
@[simp]
theorem countDU_elevateMotzkin {n : ℕ} (ω : MotzkinPath n 0 0) :
    countDU (elevateMotzkin ω) = countDU ω := by
  cases ω with
  | nil _ =>
    rw [elevateMotzkin_def, liftHeight_nil, MotzkinPath.snoc_nil, countDU_cons_cons,
      countDU_singleton, countDU_nil]
    simp [isDUPair_def]
  | cons s₀ hs₀ tail =>
    rw [elevateMotzkin_def, liftHeight_cons, MotzkinPath.snoc_cons, countDU_cons_cons]
    have hnot : isDUPair .up s₀ = false := by simp [isDUPair_def]
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [← MotzkinPath.snoc_cons, ← liftHeight_cons s₀ hs₀ tail, countDU_snoc, countDU_liftHeight]
    simp

/-- A nonempty Motzkin excursion is cornerless if and only if its elevation is cornerless. -/
theorem isCornerless_elevateMotzkin_iff {n : ℕ} (ω : MotzkinPath (n + 1) 0 0) :
    IsCornerless (elevateMotzkin ω) ↔ IsCornerless ω := by
  rw [isCornerless_iff, isCornerless_iff, countUD_elevateMotzkin, countDU_elevateMotzkin]

/-- There is no bargraph of interior length `0`, because the unique elevated path `UD` of
length `2` contains a peak. -/
theorem isEmpty_bargraph_zero : IsEmpty (Bargraph 0) := by
  refine ⟨fun B ↦ ?_⟩
  have hEq : B.path = elevateMotzkin (MotzkinPath.nil 0) := by
    have h1 := (unElevateMotzkin B.path B.elevated).2
    have hnil : (unElevateMotzkin B.path B.elevated).1 = MotzkinPath.nil 0 := by
      cases (unElevateMotzkin B.path B.elevated).1; rfl
    rw [hnil] at h1
    exact h1.symm
  have hUD : countUD B.path = 0 := (isCornerless_iff _).mp B.cornerless |>.1
  rw [hEq, elevateMotzkin_def, liftHeight_nil, MotzkinPath.snoc_nil, countUD_cons_cons,
    countUD_singleton] at hUD
  simp [isUDPair_def] at hUD

/-! ## Deutsch–Elizalde Bijection and Bargraph Coordinate Geometry -/

/-- The Deutsch–Elizalde bijection between cornerless Motzkin excursions of length `n + 1`
and bargraphs of interior length `n + 1`. -/
def cornerlessEquivBargraph (n : ℕ) :
    {ω : MotzkinPath (n + 1) 0 0 // IsCornerless ω} ≃ Bargraph (n + 1) where
  toFun x :=
    ⟨elevateMotzkin x.1, isElevatedMotzkin_elevateMotzkin x.1,
      (isCornerless_elevateMotzkin_iff x.1).mpr x.2⟩
  invFun B :=
    ⟨(elevatedMotzkinEquiv (n + 1)).symm ⟨B.path, B.elevated⟩, by
      have hEq : elevateMotzkin ((elevatedMotzkinEquiv (n + 1)).symm ⟨B.path, B.elevated⟩) =
          B.path :=
        congrArg Subtype.val ((elevatedMotzkinEquiv (n + 1)).apply_symm_apply ⟨B.path, B.elevated⟩)
      rw [← isCornerless_elevateMotzkin_iff, hEq]
      exact B.cornerless⟩
  left_inv x := Subtype.ext ((elevatedMotzkinEquiv (n + 1)).symm_apply_apply x.1)
  right_inv B := Bargraph.ext <| congrArg Subtype.val
    ((elevatedMotzkinEquiv (n + 1)).apply_symm_apply ⟨B.path, B.elevated⟩)

@[simp]
theorem cornerlessEquivBargraph_apply_path (n : ℕ)
    (x : {ω : MotzkinPath (n + 1) 0 0 // IsCornerless ω}) :
    (cornerlessEquivBargraph n x).path = elevateMotzkin x.1 := by rfl

/-- Every bargraph begins with an up-step. -/
@[simp]
theorem Bargraph.step_zero {n : ℕ} (B : Bargraph n) : B.path.step 0 = .up := by
  rw [← (unElevateMotzkin B.path B.elevated).2, step_elevateMotzkin_zero]

/-- Every bargraph ends with a down-step. -/
@[simp]
theorem Bargraph.step_last {n : ℕ} (B : Bargraph n) :
    B.path.step (Fin.last (n + 1)) = .down := by
  rw [← (unElevateMotzkin B.path B.elevated).2, step_elevateMotzkin_last]

/-- Every bargraph starts at the origin `(0, 0)`. -/
@[simp]
theorem Bargraph.coord_zero {n : ℕ} (B : Bargraph n) : B.coord 0 = (0, 0) :=
  Prod.ext (by simp) (by simp)

/-- Every bargraph terminates on the `x`-axis at `(countHoriz B.path, 0)`. -/
@[simp]
theorem Bargraph.coord_last {n : ℕ} (B : Bargraph n) :
    B.coord (Fin.last (n + 2)) = (countHoriz B.path, 0) := by
  refine Prod.ext ?_ (by simp)
  rw [Bargraph.coord_fst, countHoriz_def]
  dsimp only
  apply congrArg Finset.card
  ext i; simp

/-- Every intermediate vertex of a bargraph lies strictly above the `x`-axis. -/
theorem Bargraph.coord_snd_pos {n : ℕ} (B : Bargraph n) (t : Fin (n + 1)) :
    0 < (B.coord t.castSucc.succ).2 := by
  have h1 : 1 ≤ B.path.height t.castSucc.succ := (isElevatedMotzkin_iff _).mp B.elevated t
  rw [Bargraph.coord_snd]
  omega

private theorem no_UD_of_countUD_eq_zero {p j l : ℕ} {ω : MotzkinPath (p + 1) j l}
    (h : countUD ω = 0) (i : Fin p) :
    ¬ (ω.step i.castSucc = .up ∧ ω.step i.succ = .down) := by
  induction p generalizing j with
  | zero => exact i.elim0
  | succ p ih =>
    cases ω with
    | cons s₁ hs₁ tail =>
      cases tail with
      | cons s₂ hs₂ tail' =>
        rw [countUD_cons_cons] at h
        refine Fin.cases ?_ (fun k ↦ ih (by omega) k) i
        rintro ⟨h1, h2⟩
        simp only [Fin.castSucc_zero, MotzkinPath.step_cons_zero,
          MotzkinPath.step_cons_succ] at h1 h2
        have hhead : (if isUDPair s₁ s₂ then 1 else 0) = 0 := by omega
        rw [h1, h2] at hhead
        simp [isUDPair_def] at hhead

private theorem no_DU_of_countDU_eq_zero {p j l : ℕ} {ω : MotzkinPath (p + 1) j l}
    (h : countDU ω = 0) (i : Fin p) :
    ¬ (ω.step i.castSucc = .down ∧ ω.step i.succ = .up) := by
  induction p generalizing j with
  | zero => exact i.elim0
  | succ p ih =>
    cases ω with
    | cons s₁ hs₁ tail =>
      cases tail with
      | cons s₂ hs₂ tail' =>
        rw [countDU_cons_cons] at h
        refine Fin.cases ?_ (fun k ↦ ih (by omega) k) i
        rintro ⟨h1, h2⟩
        simp only [Fin.castSucc_zero, MotzkinPath.step_cons_zero,
          MotzkinPath.step_cons_succ] at h1 h2
        have hhead : (if isDUPair s₁ s₂ then 1 else 0) = 0 := by omega
        rw [h1, h2] at hhead
        simp [isDUPair_def] at hhead

private theorem coord_ne_of_lt {n : ℕ} (B : Bargraph n) {i j : Fin (n + 3)} (hij : i < j) :
    B.coord i ≠ B.coord j := by
  intro heq
  have h1 : (B.coord i).1 = (B.coord j).1 := congrArg Prod.fst heq
  have h2 : B.path.height i = B.path.height j := by
    simpa only [Bargraph.coord_snd] using congrArg Prod.snd heq
  rw [Bargraph.coord_fst, Bargraph.coord_fst] at h1
  have hsub :
      (Finset.univ.filter fun k : Fin (n + 2) ↦ k.1 < i.1 ∧ B.path.step k = .level) ⊆
      (Finset.univ.filter fun k : Fin (n + 2) ↦ k.1 < j.1 ∧ B.path.step k = .level) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans hk.1 hij, hk.2⟩
  have hfeq := Finset.eq_of_subset_of_card_le hsub (le_of_eq h1.symm)
  have hno_level : ∀ k : Fin (n + 2), i.1 ≤ k.1 → k.1 < j.1 → B.path.step k ≠ .level := by
    intro k hki hkj hlev
    have hmem : k ∈ Finset.univ.filter fun m : Fin (n + 2) ↦
        m.1 < j.1 ∧ B.path.step m = .level := by simp [hkj, hlev]
    rw [← hfeq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  obtain ⟨hUD, hDU⟩ := (isCornerless_iff _).mp B.cornerless
  have hi_lt : i.1 < n + 2 := by omega
  let s₀ : MotzkinStep := B.path.step ⟨i.1, hi_lt⟩
  have hconst : ∀ d (hd : i.1 + d < j.1), B.path.step ⟨i.1 + d, by omega⟩ = s₀ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hprev : B.path.step ⟨i.1 + d, by omega⟩ = s₀ := ih (by omega)
      have hne_lev : B.path.step ⟨i.1 + d + 1, by omega⟩ ≠ .level :=
        hno_level ⟨i.1 + d + 1, by omega⟩ (by dsimp; omega) hd
      let m : Fin (n + 1) := ⟨i.1 + d, by omega⟩
      cases hs₀ : s₀ with
      | level => exact False.elim (hno_level ⟨i.1, hi_lt⟩ le_rfl hij hs₀)
      | up =>
        cases hnext : B.path.step ⟨i.1 + d + 1, by omega⟩ with
        | up => rfl
        | level => exact False.elim (hne_lev hnext)
        | down =>
          exact False.elim <| no_UD_of_countUD_eq_zero hUD m
            ⟨by simpa [m, hs₀] using hprev, by simpa [m] using hnext⟩
      | down =>
        cases hnext : B.path.step ⟨i.1 + d + 1, by omega⟩ with
        | down => rfl
        | level => exact False.elim (hne_lev hnext)
        | up =>
          exact False.elim <| no_DU_of_countDU_eq_zero hDU m
            ⟨by simpa [m, hs₀] using hprev, by simpa [m] using hnext⟩
  have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 3)) = j := by ext; dsimp; omega
  have hij_val : i.1 < j.1 := hij
  cases hs₀ : s₀ with
  | level => exact hno_level ⟨i.1, hi_lt⟩ le_rfl hij hs₀
  | up =>
    have hup : ∀ d (hd : i.1 + d ≤ j.1),
        B.path.height ⟨i.1 + d, by omega⟩ = B.path.height i + d := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hstep := B.path.nextHeight?_height_castSucc ⟨i.1 + d, by omega⟩
        rw [hconst d (by omega), hs₀, MotzkinStep.nextHeight?_up] at hstep
        have heq_h := Option.some.inj hstep
        have hih := ih (by omega)
        have hidx : (⟨i.1 + d + 1, by omega⟩ : Fin (n + 3)) = ⟨i.1 + (d + 1), by omega⟩ := by
          ext; dsimp; omega
        change B.path.height ⟨i.1 + d, by omega⟩ + 1 =
          B.path.height ⟨i.1 + d + 1, by omega⟩ at heq_h
        rw [hidx] at heq_h
        omega
    have hfinal := hup (j.1 - i.1) (by omega)
    rw [hj_eq, ← h2] at hfinal
    omega
  | down =>
    have hdown : ∀ d (hd : i.1 + d ≤ j.1),
        B.path.height ⟨i.1 + d, by omega⟩ + d = B.path.height i := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hstep := B.path.nextHeight?_height_castSucc ⟨i.1 + d, by omega⟩
        rw [hconst d (by omega), hs₀, MotzkinStep.nextHeight?_down] at hstep
        split_ifs at hstep with hz
        have heq_h := Option.some.inj hstep
        have hih := ih (by omega)
        have hidx : (⟨i.1 + d + 1, by omega⟩ : Fin (n + 3)) = ⟨i.1 + (d + 1), by omega⟩ := by
          ext; dsimp; omega
        change B.path.height ⟨i.1 + d, by omega⟩ - 1 =
          B.path.height ⟨i.1 + d + 1, by omega⟩ at heq_h
        change ¬ B.path.height ⟨i.1 + d, by omega⟩ = 0 at hz
        rw [hidx] at heq_h
        omega
    have hfinal := hdown (j.1 - i.1) (by omega)
    rw [hj_eq, ← h2] at hfinal
    omega

/-- Non-intersecting property of bargraphs: the planar coordinate map `t ↦ (x_t, y_t)` is
injective. -/
theorem Bargraph.coord_injective {n : ℕ} (B : Bargraph n) : Function.Injective B.coord := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (coord_ne_of_lt B hij h)
  · rfl
  · exact False.elim (coord_ne_of_lt B hji h.symm)

/-! ## Step-Count Balance and Semi-Perimeter Identities -/

private theorem countUp_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    countUp (MotzkinPath.cons s hs tail) = (if s = .up then 1 else 0) + countUp tail := by
  rw [countUp_def, countUp_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [MotzkinPath.step_cons_zero, MotzkinPath.step_cons_succ]; rfl

private theorem countHoriz_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    countHoriz (MotzkinPath.cons s hs tail) = (if s = .level then 1 else 0) + countHoriz tail := by
  rw [countHoriz_def, countHoriz_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [MotzkinPath.step_cons_zero, MotzkinPath.step_cons_succ]; rfl

private theorem countDown_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    countDown (MotzkinPath.cons s hs tail) = (if s = .down then 1 else 0) + countDown tail := by
  rw [countDown_def, countDown_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [MotzkinPath.step_cons_zero, MotzkinPath.step_cons_succ]; rfl

private theorem height_balance {p j l : ℕ} (ω : MotzkinPath p j l) :
    j + countUp ω = l + countDown ω := by
  induction ω with
  | nil j => rw [countUp_def, countDown_def]; simp
  | @cons p j k l s hs tail ih =>
    rw [countUp_cons, countDown_cons]
    cases s with
    | up => obtain rfl : j + 1 = k := Option.some.inj hs; simp at *; omega
    | level => obtain rfl : j = k := Option.some.inj hs; simp at *; omega
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = k := Option.some.inj hs; simp at *; omega

/-- Every Motzkin excursion has equally many up-steps and down-steps. -/
theorem countUp_eq_countDown {n : ℕ} (ω : MotzkinPath n 0 0) :
    countUp ω = countDown ω := by
  have h := height_balance ω; omega

/-- The numbers of up-, horizontal-, and down-steps partition the total length of a Motzkin
path. -/
theorem countUp_add_countHoriz_add_countDown {p j l : ℕ} (ω : MotzkinPath p j l) :
    countUp ω + countHoriz ω + countDown ω = p := by
  induction ω with
  | nil _ => rw [countUp_def, countHoriz_def, countDown_def]; simp
  | cons s _ _ ih =>
    rw [countUp_cons, countHoriz_cons, countDown_cons]
    cases s <;> simp <;> omega

/-- Semi-perimeter of a bargraph in terms of the step counts of its underlying cornerless
Motzkin excursion. -/
theorem cornerlessEquivBargraph_semiperimeter (n : ℕ)
    (ω : MotzkinPath (n + 1) 0 0) (hω : IsCornerless ω) :
    (cornerlessEquivBargraph n ⟨ω, hω⟩).semiperimeter =
      countUp ω + 1 + countHoriz ω := by
  rw [Bargraph.semiperimeter_def, cornerlessEquivBargraph_apply_path]
  dsimp only
  have hup : countUp (elevateMotzkin ω) = countUp ω + 1 := by
    rw [countUp_def, countUp_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc]
    simp [step_elevateMotzkin_zero, step_elevateMotzkin_inner,
      show (Fin.last (n + 1)).succ = Fin.last (n + 2) from by ext; simp]
    omega
  have hhoriz : countHoriz (elevateMotzkin ω) = countHoriz ω := by
    rw [countHoriz_def, countHoriz_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc]
    simp [step_elevateMotzkin_zero, step_elevateMotzkin_inner,
      show (Fin.last (n + 1)).succ = Fin.last (n + 2) from by ext; simp]
  omega

/-! ## Small Examples of Length 4 -/

private def cornerlessFourPath : Fin 4 → MotzkinPath 4 0 0
  | 0 => .cons .level (MotzkinStep.nextHeight?_level 0)
      (.cons .level (MotzkinStep.nextHeight?_level 0)
        (.cons .level (MotzkinStep.nextHeight?_level 0)
          (.cons .level (MotzkinStep.nextHeight?_level 0) (.nil 0))))
  | 1 => .cons .up (MotzkinStep.nextHeight?_up 0)
      (.cons .level (MotzkinStep.nextHeight?_level 1)
        (.cons .down (MotzkinStep.nextHeight?_down_succ 0)
          (.cons .level (MotzkinStep.nextHeight?_level 0) (.nil 0))))
  | 2 => .cons .level (MotzkinStep.nextHeight?_level 0)
      (.cons .up (MotzkinStep.nextHeight?_up 0)
        (.cons .level (MotzkinStep.nextHeight?_level 1)
          (.cons .down (MotzkinStep.nextHeight?_down_succ 0) (.nil 0))))
  | 3 => .cons .up (MotzkinStep.nextHeight?_up 0)
      (.cons .level (MotzkinStep.nextHeight?_level 1)
        (.cons .level (MotzkinStep.nextHeight?_level 1)
          (.cons .down (MotzkinStep.nextHeight?_down_succ 0) (.nil 0))))

private theorem cornerlessFourPath_isCornerless (i : Fin 4) :
    IsCornerless (cornerlessFourPath i) := by
  fin_cases i <;>
    simp [cornerlessFourPath, isCornerless_iff, isUDPair_def, isDUPair_def]

private theorem cornerlessFourPath_injective : Function.Injective cornerlessFourPath := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    have h0 := congrArg (fun ω ↦ ω.step 0) h
    have h1 := congrArg (fun ω ↦ ω.step (0 : Fin 3).succ) h
    have h2 := congrArg (fun ω ↦ ω.step (0 : Fin 2).succ.succ) h
    simp only [cornerlessFourPath, MotzkinPath.step_cons_zero,
      MotzkinPath.step_cons_succ] at h0 h1 h2
    contradiction)

open MotzkinStep in
private theorem cornerlessFourPath_surjective (ω : MotzkinPath 4 0 0) (hω : IsCornerless ω) :
    ∃ i : Fin 4, cornerlessFourPath i = ω := by
  rcases ω with _ | ⟨s₁, hs₁, _ | ⟨s₂, hs₂, _ | ⟨s₃, hs₃, _ | ⟨s₄, hs₄, ⟨⟩⟩⟩⟩⟩
  have hUD := ((isCornerless_iff _).mp hω).1
  rw [countUD_cons_cons, countUD_cons_cons, countUD_cons_cons, countUD_singleton] at hUD
  cases s₁ <;>
    simp only [nextHeight?_up, nextHeight?_level, nextHeight?_down_zero, Nat.reduceAdd] at hs₁ <;>
    cases hs₁ <;> cases s₂ <;>
    simp only [nextHeight?_up, nextHeight?_level, nextHeight?_down_zero, nextHeight?_down_succ,
      Nat.reduceAdd] at hs₂ <;> cases hs₂ <;> cases s₃ <;>
    simp only [nextHeight?_up, nextHeight?_level, nextHeight?_down_zero, nextHeight?_down_succ,
      Nat.reduceAdd] at hs₃ <;> cases hs₃ <;> cases s₄ <;>
    simp only [nextHeight?_up, nextHeight?_level, nextHeight?_down_zero, nextHeight?_down_succ,
      Nat.reduceAdd] at hs₄ <;> cases hs₄
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact False.elim (by simp [isUDPair_def] at hUD)

/-- There are exactly `4` cornerless Motzkin excursions of length `4`:
`HHHH`, `UHDH`, `HUHD`, and `UHHD`. -/
theorem card_cornerless_four :
    Fintype.card {ω : MotzkinPath 4 0 0 // IsCornerless ω} = 4 := by
  let f : Fin 4 → {ω : MotzkinPath 4 0 0 // IsCornerless ω} :=
    fun i ↦ ⟨cornerlessFourPath i, cornerlessFourPath_isCornerless i⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ cornerlessFourPath_injective (congrArg Subtype.val h),
     fun ⟨ω, hω⟩ ↦ by obtain ⟨i, rfl⟩ := cornerlessFourPath_surjective ω hω; exact ⟨i, rfl⟩⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- There are exactly `4` bargraphs of interior length `4`. -/
theorem card_bargraph_four : Fintype.card (Bargraph 4) = 4 := by
  rw [← Fintype.card_congr (cornerlessEquivBargraph 3), card_cornerless_four]

end Papers.arxiv_2501_13645
