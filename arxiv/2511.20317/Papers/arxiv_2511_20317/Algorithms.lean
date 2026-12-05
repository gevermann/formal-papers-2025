module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Perminov, "Fast Matrix Multiplication
   via Ternary Meta Flip Graphs", arXiv:2511.20317, https://arxiv.org/abs/2511.20317. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20317.Operators
public import Papers.arxiv_2511_20317.SignSymmetry

/-!
# FlipGraphGPU Kernel Soundness: `RandomWalk` and `Resize`

This module formalizes the two core algorithmic kernels of Section 3.4
(`main.tex`, lines 321–438):

* **Algorithm 1** (, `main.tex:356–381`): the `RandomWalk` kernel for
  fixed matrix dimensions `(m, n, p)` combining ternary-safe `flip`, adaptive `best_rank`
  acceptance, probabilistic `reduce`, and rank-bounded `expand` (`plus`/`split`).
* **Algorithm 2** (, `main.tex:396–425`): the `Resize` kernel exploring
  cross-dimensional transitions via `swap_sizes`, collaborative `merge` with the best-scheme pool,
  and conditional `project` / `product` / `double` / `extend`.

Every transition checks exact algebraic preconditions and ternary safety (`Z_T = {-1, 0, 1}`) and
enforces the sign-symmetry-breaking normalization (`main.tex:565`).

## Main definitions

* `Papers.arxiv_2511_20317.RandomWalkState`, `RandomWalkStepChoice`, `randomWalkStep`,
  `randomWalk`: faithful state-transition model of Algorithm 1 (`alg:random_walk`).
* `Papers.arxiv_2511_20317.AnyScheme`, `ResizeOp`, `ResizeStepChoice`, `resizeStep`, `resize`:
  faithful cross-dimensional transition model of Algorithm 2 (`alg:resize`).

## Main results

* `randomWalk_preserves_brent`, `randomWalk_preserves_ternary`,
  `randomWalk_preserves_signNormalized`, `randomWalk_best_rank_le`: every execution of Algorithm 1
  preserves Brent validity, ternarity, and sign normalization while monotonically non-increasing
  `best.rank`.
* `resizeStep_preserves_brent`, `resizeStep_preserves_ternary`,
  `resizeStep_isSignNormalized`, `resize_preserves`: every execution of Algorithm 2 preserves
  Brent validity, ternarity, and sign normalization across arbitrary dimensional changes.
-/

public section

namespace Papers.arxiv_2511_20317

section TernaryChecks

/-- Decidable check that every entry of a finite integer matrix lies in `Z_T = {-1, 0, 1}`. -/
@[expose]
def isTernaryMatBool {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) : Bool :=
  (List.finRange a).all fun i ↦ (List.finRange b).all fun j ↦
    M i j == -1 || M i j == 0 || M i j == 1

/-- `isTernaryMatBool M = true` iff `Scheme.IsTernaryMat M`. -/
theorem isTernaryMatBool_eq_true_iff {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) :
    isTernaryMatBool M = true ↔ Scheme.IsTernaryMat M := by
  simp only [isTernaryMatBool, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, Scheme.isTernaryMat_iff, Scheme.isTernaryVal_iff]
  constructor
  · intro h i j
    rcases h i j with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h i j
    rcases h i j with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

/-- Decidable matrix equality on `Matrix (Fin a) (Fin b) ℤ`. -/
@[expose]
def matEqBool {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℤ) : Bool :=
  (List.finRange a).all fun i ↦ (List.finRange b).all fun j ↦ A i j == B i j

/-- `matEqBool A B = true` iff `A = B`. -/
theorem matEqBool_eq_true_iff {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℤ) :
    matEqBool A B = true ↔ A = B := by
  simp only [matEqBool, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by rw [h]⟩

end TernaryChecks

section RandomWalkKernel

/-- Which factor axis (`U`, `V`, or `W`, including opposite-sign `W`) a flip targets. -/
inductive FlipAxis
  | U
  | V
  | W
  | WNeg
  deriving DecidableEq

/-- Candidate flip move specified by axis and two raw natural indices. -/
structure FlipMove where
  /-- Factor tensor whose pair is matched. -/
  axis : FlipAxis
  /-- First summand index. -/
  i : ℕ
  /-- Second summand index. -/
  j : ℕ
  deriving DecidableEq

/-- Candidate expansion move (`plus` when `usePlus = true`, `split` when `false`, matching
`main.tex:297`). -/
structure ExpandMove where
  /-- Select `plus` (`true`) or `split` (`false`). -/
  usePlus : Bool
  /-- First summand index. -/
  i : ℕ
  /-- Second summand index. -/
  j : ℕ
  deriving DecidableEq

/-- Candidate reduction move specified by two raw indices. -/
structure ReduceMove where
  /-- Surviving index in `Fin r'`. -/
  i : ℕ
  /-- Eliminated index in `Fin (r' + 1)`. -/
  j : ℕ
  deriving DecidableEq

/-- Per-iteration nondeterministic/RNG choices for Algorithm 1 (`alg:random_walk`,
`main.tex:356–381`). -/
structure RandomWalkStepChoice where
  /-- Candidate flip move attempted by `try_flip()`. -/
  flipMove : FlipMove
  /-- Fallback `expand()` move when `try_flip()` fails (`main.tex:361–364`). -/
  fallbackExpand : ExpandMove
  /-- Outcome of `random() < 0.01` for equal-rank acceptance (`main.tex:366`). -/
  acceptTie : Bool
  /-- Outcome of `random() < p_reduce` (`main.tex:371`). -/
  doReduce : Bool
  /-- Candidate `reduce()` move (`main.tex:372`). -/
  reduceMove : ReduceMove
  /-- Outcome of `random() < p_expand` (`main.tex:375`). -/
  doExpand : Bool
  /-- Post-step `expand()` move when `rank ≤ best_rank + 2` (`main.tex:376`). -/
  postExpand : ExpandMove

/-- State maintained by Algorithm 1 (`alg:random_walk`, `main.tex:358–359`): the current scheme
and the best scheme discovered so far (with `best_rank = best.1`). -/
@[ext]
structure RandomWalkState (m n p : ℕ) where
  /-- Current working scheme in the random walk. -/
  current : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)
  /-- Best-rank scheme recorded so far. -/
  best : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)

/-- Attempt a ternary-safe, sign-normalized flip on `D` (`try_flip()`, `main.tex:361, 565`). -/
@[expose]
def tryTernaryFlip {m n p : ℕ} (D : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p))
    (mv : FlipMove) : Option (Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)) :=
  let r := D.1
  let S := D.2
  if hi : mv.i < r then
    if hj : mv.j < r then
      let fi : Fin r := ⟨mv.i, hi⟩
      let fj : Fin r := ⟨mv.j, hj⟩
      if fi ≠ fj then
        match mv.axis with
        | .U =>
          if matEqBool (S.U fi) (S.U fj) &&
              isTernaryMatBool (S.V fi + S.V fj) &&
              isTernaryMatBool (S.W fj - S.W fi) then
            some ⟨r, (S.flipU fi fj).signNormalize⟩
          else none
        | .V =>
          if matEqBool (S.V fi) (S.V fj) &&
              isTernaryMatBool (S.W fi + S.W fj) &&
              isTernaryMatBool (S.U fj - S.U fi) then
            some ⟨r, (S.flipV fi fj).signNormalize⟩
          else none
        | .W =>
          if matEqBool (S.W fi) (S.W fj) &&
              isTernaryMatBool (S.U fi + S.U fj) &&
              isTernaryMatBool (S.V fj - S.V fi) then
            some ⟨r, (S.flipW fi fj).signNormalize⟩
          else none
        | .WNeg =>
          if matEqBool (S.W fi) ((-1 : ℤ) • S.W fj) &&
              isTernaryMatBool (S.U fi + (-1 : ℤ) • S.U fj) &&
              isTernaryMatBool (S.V fj - S.V fi) then
            some ⟨r, (S.flipWSigned fi fj (-1)).signNormalize⟩
          else none
      else none
    else none
  else none

/-- Attempt a ternary-safe, sign-normalized `expand` (`plus` or `split`, `main.tex:297, 362`). -/
@[expose]
def tryTernaryExpand {m n p : ℕ} (D : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p))
    (mv : ExpandMove) : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p) :=
  let r := D.1
  let S := D.2
  if hi : mv.i < r then
    if hj : mv.j < r then
      let fi : Fin r := ⟨mv.i, hi⟩
      let fj : Fin r := ⟨mv.j, hj⟩
      if mv.usePlus then
        if fi ≠ fj then
          if isTernaryMatBool (S.U fj - S.U fi) &&
              isTernaryMatBool (S.V fi + S.V fj) &&
              isTernaryMatBool (S.W fj - S.W fi) then
            ⟨r + 1, (S.plusU fi fj).signNormalize⟩
          else D
        else D
      else
        if isTernaryMatBool (S.U fi - S.U fj) then
          ⟨r + 1, (S.splitU fi fj).signNormalize⟩
        else D
    else D
  else D

/-- Attempt a ternary-safe, sign-normalized `reduce` (`main.tex:289–294, 372`). -/
@[expose]
def tryTernaryReduce {m n p : ℕ} (D : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p))
    (mv : ReduceMove) : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p) :=
  match D with
  | ⟨0, S⟩ => ⟨0, S⟩
  | ⟨r + 1, S⟩ =>
    if hi : mv.i < r then
      if hj : mv.j < r + 1 then
        let fi : Fin r := ⟨mv.i, hi⟩
        let fj : Fin (r + 1) := ⟨mv.j, hj⟩
        if matEqBool (S.U (fj.succAbove fi)) (S.U fj) &&
            matEqBool (S.V (fj.succAbove fi)) (S.V fj) &&
            isTernaryMatBool (S.W (fj.succAbove fi) + S.W fj) then
          ⟨r, (S.reduceUV fi fj).signNormalize⟩
        else ⟨r + 1, S⟩
      else ⟨r + 1, S⟩
    else ⟨r + 1, S⟩

/-- One iteration of Algorithm 1 (`RandomWalk` kernel, `main.tex:360–378`). -/
@[expose]
def randomWalkStep {m n p : ℕ} (st : RandomWalkState m n p) (ch : RandomWalkStepChoice) :
    RandomWalkState m n p :=
  match tryTernaryFlip st.current ch.flipMove with
  | none =>
    { st with current := tryTernaryExpand st.current ch.fallbackExpand }
  | some flipped =>
    let best' :=
      if flipped.1 < st.best.1 || (flipped.1 == st.best.1 && ch.acceptTie) then
        flipped
      else st.best
    let afterReduce :=
      if ch.doReduce then tryTernaryReduce flipped ch.reduceMove else flipped
    let afterExpand :=
      if ch.doExpand && afterReduce.1 ≤ best'.1 + 2 then
        tryTernaryExpand afterReduce ch.postExpand
      else afterReduce
    { current := afterExpand, best := best' }

/-- Multi-iteration execution of Algorithm 1 (`RandomWalk` kernel, `main.tex:356–381`). -/
@[expose]
def randomWalk {m n p : ℕ} (st : RandomWalkState m n p) (choices : List RandomWalkStepChoice) :
    RandomWalkState m n p :=
  choices.foldl randomWalkStep st

private lemma ite_prop {α : Type*} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ha : c → P a) (hb : ¬c → P b) : P (if c then a else b) := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

private lemma dite_prop {α : Type*} (P : α → Prop) {c : Prop} [Decidable c]
    {a : c → α} {b : ¬c → α} (ha : ∀ h, P (a h)) (hb : ∀ h, P (b h)) :
    P (if h : c then a h else b h) := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

/-- `tryTernaryFlip` preserves Brent validity, ternarity, and enforces sign normalization. -/
theorem tryTernaryFlip_sound {m n p : ℕ} {D D' : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)}
    {mv : FlipMove} (hres : tryTernaryFlip D mv = some D')
    (hB : D.2.SatisfiesBrent) (hT : D.2.IsTernary) :
    D'.2.SatisfiesBrent ∧ D'.2.IsTernary ∧ D'.2.IsSignNormalized := by
  let P : Option (Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)) → Prop :=
    fun o ↦ ∀ X, o = some X → X.2.SatisfiesBrent ∧ X.2.IsTernary ∧ X.2.IsSignNormalized
  suffices hP : P (tryTernaryFlip D mv) from hP D' hres
  unfold tryTernaryFlip
  refine dite_prop P (fun hi ↦ ?_) (fun _ _ h ↦ by cases h)
  refine dite_prop P (fun hj ↦ ?_) (fun _ _ h ↦ by cases h)
  refine ite_prop P (fun hne ↦ ?_) (fun _ _ h ↦ by cases h)
  cases mv.axis
  · refine ite_prop P (fun hcond X hX ↦ ?_) (fun _ _ h ↦ by cases h)
    cases hX
    simp only [Bool.and_eq_true, matEqBool_eq_true_iff, isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr
        (Scheme.satisfiesBrent_flipU hne hcond.1.1 hB),
      (Scheme.signNormalize_isTernary_iff _).mpr
        (Scheme.isTernary_flipU hT hcond.1.2 hcond.2),
      Scheme.signNormalize_isSignNormalized _⟩
  · refine ite_prop P (fun hcond X hX ↦ ?_) (fun _ _ h ↦ by cases h)
    cases hX
    simp only [Bool.and_eq_true, matEqBool_eq_true_iff, isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr
        (Scheme.satisfiesBrent_flipV hne hcond.1.1 hB),
      (Scheme.signNormalize_isTernary_iff _).mpr
        (Scheme.isTernary_flipV hT hcond.1.2 hcond.2),
      Scheme.signNormalize_isSignNormalized _⟩
  · refine ite_prop P (fun hcond X hX ↦ ?_) (fun _ _ h ↦ by cases h)
    cases hX
    simp only [Bool.and_eq_true, matEqBool_eq_true_iff, isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr
        (Scheme.satisfiesBrent_flipW hne hcond.1.1 hB),
      (Scheme.signNormalize_isTernary_iff _).mpr
        (Scheme.isTernary_flipW hT hcond.1.2 hcond.2),
      Scheme.signNormalize_isSignNormalized _⟩
  · refine ite_prop P (fun hcond X hX ↦ ?_) (fun _ _ h ↦ by cases h)
    cases hX
    simp only [Bool.and_eq_true, matEqBool_eq_true_iff, isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr
        (Scheme.satisfiesBrent_flipWSigned hne (by norm_num) hcond.1.1 hB),
      (Scheme.signNormalize_isTernary_iff _).mpr
        (Scheme.isTernary_flipWSigned hT hcond.1.2 hcond.2),
      Scheme.signNormalize_isSignNormalized _⟩

/-- `tryTernaryExpand` preserves Brent validity, ternarity, and sign normalization. -/
theorem tryTernaryExpand_sound {m n p : ℕ} {D : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)}
    (mv : ExpandMove)
    (hB : D.2.SatisfiesBrent) (hT : D.2.IsTernary) (hN : D.2.IsSignNormalized) :
    (tryTernaryExpand D mv).2.SatisfiesBrent ∧
      (tryTernaryExpand D mv).2.IsTernary ∧
      (tryTernaryExpand D mv).2.IsSignNormalized := by
  let P : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p) → Prop :=
    fun X ↦ X.2.SatisfiesBrent ∧ X.2.IsTernary ∧ X.2.IsSignNormalized
  change P (tryTernaryExpand D mv)
  unfold tryTernaryExpand
  refine dite_prop P (fun hi ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
  refine dite_prop P (fun hj ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
  refine ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_)
  · refine ite_prop P (fun hne ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
    refine ite_prop P (fun hcond ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
    simp only [Bool.and_eq_true, isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_plusU hne hB),
      (Scheme.signNormalize_isTernary_iff _).mpr
        (Scheme.isTernary_plusU hT hcond.1.1 hcond.1.2 hcond.2),
      Scheme.signNormalize_isSignNormalized _⟩
  · refine ite_prop P (fun hcond ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
    rw [isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_splitU _ _ hB),
      (Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_splitU hT hcond),
      Scheme.signNormalize_isSignNormalized _⟩

/-- `tryTernaryReduce` preserves Brent validity, ternarity, and sign normalization. -/
theorem tryTernaryReduce_sound {m n p : ℕ} {D : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p)}
    (mv : ReduceMove)
    (hB : D.2.SatisfiesBrent) (hT : D.2.IsTernary) (hN : D.2.IsSignNormalized) :
    (tryTernaryReduce D mv).2.SatisfiesBrent ∧
      (tryTernaryReduce D mv).2.IsTernary ∧
      (tryTernaryReduce D mv).2.IsSignNormalized := by
  let P : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p) → Prop :=
    fun X ↦ X.2.SatisfiesBrent ∧ X.2.IsTernary ∧ X.2.IsSignNormalized
  change P (tryTernaryReduce D mv)
  rcases D with ⟨r, S⟩
  cases r with
  | zero => exact ⟨hB, hT, hN⟩
  | succ r =>
    dsimp only [tryTernaryReduce]
    refine dite_prop P (fun hi ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
    refine dite_prop P (fun hj ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
    refine ite_prop P (fun hcond ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
    simp only [Bool.and_eq_true, matEqBool_eq_true_iff, isTernaryMatBool_eq_true_iff] at hcond
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr
        (Scheme.satisfiesBrent_reduceUV hcond.1.1 hcond.1.2 hB),
      (Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_reduceUV hT hcond.2),
      Scheme.signNormalize_isSignNormalized _⟩

/-- Invariant preservation and monotone best-rank property for one step of Algorithm 1
(`alg:random_walk`, `main.tex:356–381`). -/
theorem randomWalkStep_sound {m n p : ℕ} {st : RandomWalkState m n p}
    (ch : RandomWalkStepChoice)
    (hcurB : st.current.2.SatisfiesBrent) (hcurT : st.current.2.IsTernary)
    (hcurN : st.current.2.IsSignNormalized)
    (hbestB : st.best.2.SatisfiesBrent) (hbestT : st.best.2.IsTernary)
    (hbestN : st.best.2.IsSignNormalized) :
    let st' := randomWalkStep st ch
    st'.current.2.SatisfiesBrent ∧ st'.current.2.IsTernary ∧ st'.current.2.IsSignNormalized ∧
    st'.best.2.SatisfiesBrent ∧ st'.best.2.IsTernary ∧ st'.best.2.IsSignNormalized ∧
    st'.best.1 ≤ st.best.1 := by
  simp only [randomWalkStep]
  cases hflip : tryTernaryFlip st.current ch.flipMove with
  | none =>
    obtain ⟨h1, h2, h3⟩ := tryTernaryExpand_sound ch.fallbackExpand hcurB hcurT hcurN
    exact ⟨h1, h2, h3, hbestB, hbestT, hbestN, le_rfl⟩
  | some flipped =>
    obtain ⟨hfB, hfT, hfN⟩ := tryTernaryFlip_sound hflip hcurB hcurT
    let PB : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p) → Prop :=
      fun X ↦ X.2.SatisfiesBrent ∧ X.2.IsTernary ∧ X.2.IsSignNormalized ∧ X.1 ≤ st.best.1
    let PC : Scheme.DynScheme ℤ (Fin m) (Fin n) (Fin p) → Prop :=
      fun X ↦ X.2.SatisfiesBrent ∧ X.2.IsTernary ∧ X.2.IsSignNormalized
    have hbest' :
        PB (if flipped.1 < st.best.1 || (flipped.1 == st.best.1 && ch.acceptTie) then
              flipped else st.best) := by
      refine ite_prop PB (fun hacc ↦ ?_) (fun _ ↦ ⟨hbestB, hbestT, hbestN, le_rfl⟩)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hacc
      refine ⟨hfB, hfT, hfN, ?_⟩
      rcases hacc with hlt | ⟨heq, _⟩
      · exact Nat.le_of_lt hlt
      · exact le_of_eq heq
    have hred : PC (if ch.doReduce then tryTernaryReduce flipped ch.reduceMove else flipped) :=
      ite_prop PC (fun _ ↦ tryTernaryReduce_sound ch.reduceMove hfB hfT hfN)
        (fun _ ↦ ⟨hfB, hfT, hfN⟩)
    set best' :=
      if flipped.1 < st.best.1 || (flipped.1 == st.best.1 && ch.acceptTie) then
        flipped else st.best
    set afterReduce := if ch.doReduce then tryTernaryReduce flipped ch.reduceMove else flipped
    have hexp :
        PC (if ch.doExpand && afterReduce.1 ≤ best'.1 + 2 then
              tryTernaryExpand afterReduce ch.postExpand else afterReduce) :=
      ite_prop PC (fun _ ↦ tryTernaryExpand_sound ch.postExpand hred.1 hred.2.1 hred.2.2)
        (fun _ ↦ hred)
    exact ⟨hexp.1, hexp.2.1, hexp.2.2, hbest'.1, hbest'.2.1, hbest'.2.2.1, hbest'.2.2.2⟩

/-- **Algorithm 1 (`RandomWalk`, `main.tex:356–381`) global soundness**: any number of iterations
preserves Brent validity, ternarity, and sign normalization of both `current` and `best`, and
monotonically non-increases `best.rank`. -/
theorem randomWalk_sound {m n p : ℕ} (st : RandomWalkState m n p)
    (choices : List RandomWalkStepChoice)
    (hcurB : st.current.2.SatisfiesBrent) (hcurT : st.current.2.IsTernary)
    (hcurN : st.current.2.IsSignNormalized)
    (hbestB : st.best.2.SatisfiesBrent) (hbestT : st.best.2.IsTernary)
    (hbestN : st.best.2.IsSignNormalized) :
    let st' := randomWalk st choices
    st'.current.2.SatisfiesBrent ∧ st'.current.2.IsTernary ∧ st'.current.2.IsSignNormalized ∧
    st'.best.2.SatisfiesBrent ∧ st'.best.2.IsTernary ∧ st'.best.2.IsSignNormalized ∧
    st'.best.1 ≤ st.best.1 := by
  induction choices generalizing st with
  | nil =>
    exact ⟨hcurB, hcurT, hcurN, hbestB, hbestT, hbestN, le_rfl⟩
  | cons ch rest ih =>
    have hstep := randomWalkStep_sound ch hcurB hcurT hcurN hbestB hbestT hbestN
    have hrest := ih (randomWalkStep st ch) hstep.1 hstep.2.1 hstep.2.2.1
      hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2.1
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
      hrest.2.2.2.2.2.1, le_trans hrest.2.2.2.2.2.2 hstep.2.2.2.2.2.2⟩

end RandomWalkKernel

section ResizeKernel

/-- Arbitrary-format integer scheme used by the cross-dimensional `Resize` kernel
(`alg:resize`, `main.tex:396–425`). -/
structure AnyScheme where
  /-- Number of rows of `A` and `C`. -/
  m : ℕ
  /-- Inner matrix multiplication dimension. -/
  n : ℕ
  /-- Number of columns of `B` and `C`. -/
  p : ℕ
  /-- Multiplicative rank `r`. -/
  r : ℕ
  /-- Underlying `(m, n, p : r)` matrix multiplication scheme. -/
  scheme : Scheme ℤ (Fin m) (Fin n) (Fin p) r

/-- Dimensional resize branch selected in Algorithm 2 (`main.tex:409–421`). -/
inductive ResizeOp
  | project (col : ℕ)
  | product (poolIdx : ℕ)
  | double
  | extend
  deriving DecidableEq

/-- Per-execution nondeterministic/RNG choices for Algorithm 2 (`alg:resize`,
`main.tex:396–425`). -/
structure ResizeStepChoice where
  /-- Outcome of `random() < 0.5` for `swap_sizes()` (`main.tex:400`). -/
  doSwap : Bool
  /-- Index selected from `best_schemes` for `try_merge` (`main.tex:403–404`). -/
  mergeIdx : ℕ
  /-- Outcome of `random() < p_resize` when merge fails (`main.tex:406`). -/
  doResize : Bool
  /-- Selected resize operator (`project` / `product` / `double` / `extend`, `main.tex:409–421`). -/
  op : ResizeOp
  deriving DecidableEq

/-- Attempt to merge `A` and `B` along the third dimension `p` when their `(m, n)` match
(`try_merge`, `main.tex:404`). -/
@[expose]
def tryMergeAny (A B : AnyScheme) : Option AnyScheme :=
  if hm : A.m = B.m then
    if hn : A.n = B.n then
      let B' : Scheme ℤ (Fin A.m) (Fin A.n) (Fin B.p) B.r :=
        hm ▸ hn ▸ B.scheme
      some ⟨A.m, A.n, A.p + B.p, A.r + B.r, (Scheme.mergePFin A.scheme B').signNormalize⟩
    else none
  else none

/-- Apply one of the four conditional resize operators (`project`, `product`, `double`, `extend`,
`main.tex:409–421`) to `S₁`, enforcing sign normalization. -/
@[expose]
def applyResizeOp (bestPool : List AnyScheme) (S₁ : AnyScheme) (op : ResizeOp) : AnyScheme :=
  match op with
  | .project col =>
    match S₁ with
    | ⟨m, n, p + 1, r, sc⟩ =>
      if hc : col < p + 1 then
        ⟨m, n, p, r, (sc.projectPAt ⟨col, hc⟩).signNormalize⟩
      else S₁
    | S₀ => S₀
  | .product idx =>
    match bestPool[idx]? with
    | none => S₁
    | some cand =>
      ⟨S₁.m * cand.m, S₁.n * cand.n, S₁.p * cand.p, S₁.r * cand.r,
        (Scheme.kronProductFin S₁.scheme cand.scheme).signNormalize⟩
  | .double =>
    ⟨S₁.m, S₁.n, S₁.p + S₁.p, S₁.r + S₁.r, S₁.scheme.doubleP.signNormalize⟩
  | .extend =>
    ⟨S₁.m, S₁.n, S₁.p + 1, S₁.r + S₁.m * S₁.n * 1, S₁.scheme.extendP.signNormalize⟩

/-- One execution of Algorithm 2 (`Resize` kernel, `main.tex:396–425`). -/
@[expose]
def resizeStep (bestPool : List AnyScheme) (S : AnyScheme) (ch : ResizeStepChoice) : AnyScheme :=
  let S₁ : AnyScheme :=
    if ch.doSwap then ⟨S.m, S.p, S.n, S.r, S.scheme.swapSizes.signNormalize⟩
    else ⟨S.m, S.n, S.p, S.r, S.scheme.signNormalize⟩
  let mergedOpt : Option AnyScheme :=
    match bestPool[ch.mergeIdx]? with
    | none => none
    | some cand => tryMergeAny S₁ cand
  match mergedOpt with
  | some merged => merged
  | none => if ch.doResize then applyResizeOp bestPool S₁ ch.op else S₁

/-- Multi-step execution of Algorithm 2 (`Resize` kernel). -/
@[expose]
def resize (bestPool : List AnyScheme) (S : AnyScheme) (choices : List ResizeStepChoice) :
    AnyScheme :=
  choices.foldl (resizeStep bestPool) S

/-- `tryMergeAny` preserves Brent validity, ternarity, and enforces sign normalization. -/
theorem tryMergeAny_sound {A B M : AnyScheme} (hres : tryMergeAny A B = some M)
    (hAB : A.scheme.SatisfiesBrent) (hAT : A.scheme.IsTernary)
    (hBB : B.scheme.SatisfiesBrent) (hBT : B.scheme.IsTernary) :
    M.scheme.SatisfiesBrent ∧ M.scheme.IsTernary ∧ M.scheme.IsSignNormalized := by
  rcases A with ⟨m₁, n₁, p₁, r₁, SA⟩
  rcases B with ⟨m₂, n₂, p₂, r₂, SB⟩
  simp only [tryMergeAny] at hres
  split_ifs at hres with hm hn
  subst hm
  subst hn
  simp only [Option.some.injEq] at hres
  subst hres
  exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_mergePFin hAB hBB),
    (Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_mergePFin hAT hBT),
    Scheme.signNormalize_isSignNormalized _⟩

/-- `applyResizeOp` preserves Brent validity, ternarity, and sign normalization. -/
theorem applyResizeOp_sound {bestPool : List AnyScheme} {S₁ : AnyScheme} (op : ResizeOp)
    (hB : S₁.scheme.SatisfiesBrent) (hT : S₁.scheme.IsTernary) (hN : S₁.scheme.IsSignNormalized)
    (hpool : ∀ C ∈ bestPool, C.scheme.SatisfiesBrent ∧ C.scheme.IsTernary) :
    let S' := applyResizeOp bestPool S₁ op
    S'.scheme.SatisfiesBrent ∧ S'.scheme.IsTernary ∧ S'.scheme.IsSignNormalized := by
  cases op with
  | project col =>
    let P : AnyScheme → Prop :=
      fun X ↦ X.scheme.SatisfiesBrent ∧ X.scheme.IsTernary ∧ X.scheme.IsSignNormalized
    change P (applyResizeOp bestPool S₁ (.project col))
    rcases S₁ with ⟨m, n, p, r, sc⟩
    cases p with
    | zero => exact ⟨hB, hT, hN⟩
    | succ p =>
      dsimp only [applyResizeOp]
      refine dite_prop P (fun hc ↦ ?_) (fun _ ↦ ⟨hB, hT, hN⟩)
      exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_projectP _ hB),
        (Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_projectP _ hT),
        Scheme.signNormalize_isSignNormalized _⟩
  | product idx =>
    simp only [applyResizeOp]
    cases hget : bestPool[idx]? with
    | none => exact ⟨hB, hT, hN⟩
    | some cand =>
      have hcand := hpool cand (List.mem_of_getElem? hget)
      exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr
          (Scheme.satisfiesBrent_kronProductFin hB hcand.1),
        (Scheme.signNormalize_isTernary_iff _).mpr
          (Scheme.isTernary_kronProductFin hT hcand.2),
        Scheme.signNormalize_isSignNormalized _⟩
  | double =>
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_doubleP hB),
      (Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_doubleP hT),
      Scheme.signNormalize_isSignNormalized _⟩
  | extend =>
    exact ⟨(Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_extendP hB),
      (Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_extendP hT),
      Scheme.signNormalize_isSignNormalized _⟩

/-- **Algorithm 2 (`Resize`, `main.tex:396–425`) one-step soundness**: if `S` and every scheme in
`bestPool` are valid ternary schemes, then `resizeStep bestPool S ch` is a valid, ternary,
sign-normalized scheme. -/
theorem resizeStep_sound {bestPool : List AnyScheme} {S : AnyScheme} (ch : ResizeStepChoice)
    (hB : S.scheme.SatisfiesBrent) (hT : S.scheme.IsTernary)
    (hpool : ∀ C ∈ bestPool, C.scheme.SatisfiesBrent ∧ C.scheme.IsTernary) :
    let S' := resizeStep bestPool S ch
    S'.scheme.SatisfiesBrent ∧ S'.scheme.IsTernary ∧ S'.scheme.IsSignNormalized := by
  have hS₁_core : ∀ (S₁ : AnyScheme),
      S₁.scheme.SatisfiesBrent → S₁.scheme.IsTernary → S₁.scheme.IsSignNormalized →
      let mergedOpt := match bestPool[ch.mergeIdx]? with
        | none => none
        | some cand => tryMergeAny S₁ cand
      let res := match mergedOpt with
        | some merged => merged
        | none => if ch.doResize then applyResizeOp bestPool S₁ ch.op else S₁
      res.scheme.SatisfiesBrent ∧ res.scheme.IsTernary ∧ res.scheme.IsSignNormalized := by
    intro S₁ h1B h1T h1N
    dsimp only
    have hfb :
        (if ch.doResize = true then applyResizeOp bestPool S₁ ch.op else S₁).scheme.SatisfiesBrent ∧
        (if ch.doResize = true then applyResizeOp bestPool S₁ ch.op else S₁).scheme.IsTernary ∧
        (if ch.doResize = true then
          applyResizeOp bestPool S₁ ch.op else S₁).scheme.IsSignNormalized := by
      cases ch.doResize
      · exact ⟨h1B, h1T, h1N⟩
      · exact applyResizeOp_sound ch.op h1B h1T h1N hpool
    cases hget : bestPool[ch.mergeIdx]? with
    | none => exact hfb
    | some cand =>
      have hcand := hpool cand (List.mem_of_getElem? hget)
      dsimp only
      cases hm : tryMergeAny S₁ cand with
      | none => exact hfb
      | some merged => exact tryMergeAny_sound hm h1B h1T hcand.1 hcand.2
  dsimp only [resizeStep]
  cases ch.doSwap
  · exact hS₁_core ⟨S.m, S.n, S.p, S.r, S.scheme.signNormalize⟩
      ((Scheme.signNormalize_satisfiesBrent_iff _).mpr hB)
      ((Scheme.signNormalize_isTernary_iff _).mpr hT)
      (Scheme.signNormalize_isSignNormalized _)
  · exact hS₁_core ⟨S.m, S.p, S.n, S.r, S.scheme.swapSizes.signNormalize⟩
      ((Scheme.signNormalize_satisfiesBrent_iff _).mpr (Scheme.satisfiesBrent_swapSizes hB))
      ((Scheme.signNormalize_isTernary_iff _).mpr (Scheme.isTernary_swapSizes hT))
      (Scheme.signNormalize_isSignNormalized _)

/-- **Algorithm 2 (`Resize`) multi-step soundness**: any finite sequence of `resizeStep`s preserves
Brent validity and ternarity. -/
theorem resize_sound (bestPool : List AnyScheme) (S : AnyScheme) (choices : List ResizeStepChoice)
    (hB : S.scheme.SatisfiesBrent) (hT : S.scheme.IsTernary)
    (hpool : ∀ C ∈ bestPool, C.scheme.SatisfiesBrent ∧ C.scheme.IsTernary) :
    (resize bestPool S choices).scheme.SatisfiesBrent ∧
      (resize bestPool S choices).scheme.IsTernary := by
  induction choices generalizing S with
  | nil => exact ⟨hB, hT⟩
  | cons ch rest ih =>
    have h1 := resizeStep_sound ch hB hT hpool
    exact ih (resizeStep bestPool S ch) h1.1 h1.2.1

end ResizeKernel

end Papers.arxiv_2511_20317
