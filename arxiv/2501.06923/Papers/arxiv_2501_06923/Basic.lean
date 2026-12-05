module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alankrita Bhatt, Or Ordentlich, Oron Sabag,
   "Optimal Online Bookmaking for Binary Games", arXiv:2501.06923v1,
   https://arxiv.org/abs/2501.06923v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# Online Bookmaking Game Foundations, Binary Scalar Reduction, and Universal Compression Link

Section 1 of Alankrita Bhatt, Or Ordentlich, and Oron Sabag, *Optimal Online Bookmaking for Binary
Games* (`arXiv:2501.06923`, `Bookmaking_TIT.tex` lines 84–338): the $T$-round $m$-outcome online
bookmaking game on `Convexity.StdSimplex ℝ (Fin m)` in $\mathbb{R}_{\ge 0}^\infty$, its binary
($m = 2$) scalar reduction to `[0, 1]`, empirical averages, universal compression redundancy, and
Krichevsky–Trofimov odds.

## Main declarations

- **Prefix & binary helpers**: `takeSeq`, `seqPrefix`, `boolToFin`, `finToBool`, `boolFinEquiv`,
  `boolToSimplex` (`Papers.«arxiv_2501_06923»`).
- **Online bookmaking game**: `HouseStrategy`, `GamblerStrategy`, `playHistory`, `playSeq`,
  `bookmakingLossVec`, `accumLoss`, `gameLoss`, `strategyLoss`, `optHouseLoss`,
  `oneRound_infNorm_ge_one`, `oneRound_infNorm_eq_one_iff`, `remark_gambler_strategy_eq_sequence`.
- **Binary ($m = 2$) reduction**: `BinaryStrategy`, `binaryHouseEquiv`, `binaryAccumZero`,
  `binaryAccumOne`, `binaryGameLoss`, `binaryStrategyLoss`, `binaryOptHouseLoss`,
  `gameLoss_binary_eq`, `strategyLoss_binary_eq`, `optHouseLoss_two_eq_binaryOptHouseLoss`.
- **Applications**: `empAvg`, `gameLoss_const_empAvg`, `empHist`, `shannonEntropy`,
  `compression_redundancy_le_of_strategyLoss`, `ktProb`, `ktProb_worst_case_eq`.

## Source correspondence

In `Bookmaking_TIT.tex` (Section 1, lines 84–338):
- Lines 104–107: `bookmakingLossVec`, `oneRound_infNorm_ge_one`, `oneRound_infNorm_eq_one_iff`.
- `\label{subsec:mathform}` (lines 145–184): `HouseStrategy`, `GamblerStrategy`, `playHistory`,
  `playSeq`, `accumLoss`, `gameLoss`, `strategyLoss`, `optHouseLoss`.
- Lines 187–191: `BinaryStrategy`, `binaryHouseEquiv`, `binaryAccumZero`, `binaryAccumOne`,
  `binaryGameLoss`, `binaryStrategyLoss`, `binaryOptHouseLoss`, `gameLoss_binary_eq`,
  `strategyLoss_binary_eq`, `optHouseLoss_two_eq_binaryOptHouseLoss`.
- Remark 1 (lines 199–201): `remark_gambler_strategy_eq_sequence`.
- Lines 227–231, 250–277 (`\label{eq:LTcompressionBound}`): `empAvg`, `gameLoss_const_empAvg`,
  `empHist`, `shannonEntropy`, `compression_redundancy_le_of_strategyLoss`, `ktProb`,
  `ktProb_worst_case_eq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.«arxiv_2501_06923»

section PrefixAndBinary

/-- Restriction of a length-`T` sequence `q` to its first `k` coordinates (`k ≤ T`). -/
def takeSeq {α : Type*} {T k : ℕ} (hk : k ≤ T) (q : Fin T → α) : Fin k → α :=
  fun i ↦ q (Fin.castLE hk i)

lemma takeSeq_def {α : Type*} {T k : ℕ} (hk : k ≤ T) (q : Fin T → α) :
    takeSeq hk q = fun i ↦ q (Fin.castLE hk i) := rfl
@[simp, grind =] lemma takeSeq_apply {α : Type*} {T k : ℕ} (hk : k ≤ T) (q : Fin T → α)
    (i : Fin k) : takeSeq hk q i = q (Fin.castLE hk i) := rfl
@[simp] lemma takeSeq_self {α : Type*} {T : ℕ} (q : Fin T → α) :
    takeSeq le_rfl q = q := by ext i; simp
@[simp] lemma takeSeq_takeSeq {α : Type*} {T k l : ℕ} (hlk : l ≤ k) (hkT : k ≤ T)
    (q : Fin T → α) : takeSeq hlk (takeSeq hkT q) = takeSeq (hlk.trans hkT) q := by ext i; simp

/-- Prefix `(q 0, ..., q (t - 1))` of a length-`T` sequence `q` strictly before round `t`. -/
def seqPrefix {α : Type*} {T : ℕ} (q : Fin T → α) (t : Fin T) : Fin t.1 → α :=
  takeSeq t.2.le q

lemma seqPrefix_def {α : Type*} {T : ℕ} (q : Fin T → α) (t : Fin T) :
    seqPrefix q t = takeSeq t.2.le q := rfl
@[simp, grind =] lemma seqPrefix_apply {α : Type*} {T : ℕ} (q : Fin T → α) (t : Fin T)
    (i : Fin t.1) : seqPrefix q t i = q ⟨i.1, i.2.trans t.2⟩ := rfl
@[simp] lemma takeSeq_seqPrefix {α : Type*} {T k : ℕ} (hk : k ≤ T) (q : Fin T → α) (t : Fin k) :
    seqPrefix (takeSeq hk q) t = seqPrefix q (Fin.castLE hk t) := by ext i; simp
@[simp] lemma seqPrefix_comp {α β : Type*} {T : ℕ} (f : α → β) (q : Fin T → α) (t : Fin T) :
    seqPrefix (fun s ↦ f (q s)) t = fun i ↦ f (seqPrefix q t i) := rfl

/-- Canonical encoding of `Bool` into `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin (b : Bool) : Fin 2 := if b then 1 else 0

lemma boolToFin_def (b : Bool) : boolToFin b = if b then 1 else 0 := rfl
@[simp, grind =] lemma boolToFin_false : boolToFin false = 0 := rfl
@[simp, grind =] lemma boolToFin_true : boolToFin true = 1 := rfl

/-- Canonical decoding of `Fin 2` into `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def finToBool (i : Fin 2) : Bool := decide (i = 1)

lemma finToBool_def (i : Fin 2) : finToBool i = decide (i = 1) := rfl
@[simp, grind =] lemma finToBool_zero : finToBool 0 = false := rfl
@[simp, grind =] lemma finToBool_one : finToBool 1 = true := rfl
@[simp] lemma finToBool_boolToFin (b : Bool) : finToBool (boolToFin b) = b := by cases b <;> rfl
@[simp] lemma boolToFin_finToBool (i : Fin 2) : boolToFin (finToBool i) = i := by
  fin_cases i <;> rfl

/-- Equivalence between `Bool` and `Fin 2` via `boolToFin` and `finToBool`. -/
def boolFinEquiv : Bool ≃ Fin 2 where
  toFun := boolToFin; invFun := finToBool
  left_inv := finToBool_boolToFin; right_inv := boolToFin_finToBool

@[simp] lemma boolFinEquiv_apply (b : Bool) : boolFinEquiv b = boolToFin b := rfl
@[simp] lemma boolFinEquiv_symm_apply (i : Fin 2) : boolFinEquiv.symm i = finToBool i := rfl

/-- Vertex embedding of `Bool` into `Convexity.StdSimplex ℝ (Fin 2)`. -/
def boolToSimplex (b : Bool) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.single (boolToFin b)

lemma boolToSimplex_def (b : Bool) :
    boolToSimplex b = Convexity.StdSimplex.single (boolToFin b) := rfl
@[simp, grind =] lemma boolToSimplex_false :
    boolToSimplex false = Convexity.StdSimplex.single 0 := rfl
@[simp, grind =] lemma boolToSimplex_true :
    boolToSimplex true = Convexity.StdSimplex.single 1 := rfl
@[simp] lemma boolToSimplex_weights_zero (b : Bool) :
    (boolToSimplex b).weights 0 = if b then 0 else 1 := by cases b <;> simp
@[simp] lemma boolToSimplex_weights_one (b : Bool) :
    (boolToSimplex b).weights 1 = if b then 1 else 0 := by cases b <;> simp
@[simp] lemma equivIcc_boolToSimplex (b : Bool) :
    Convexity.StdSimplex.equivIcc (boolToSimplex b) = if b then 1 else 0 := by cases b <;> simp
lemma boolToSimplex_injective : Function.Injective boolToSimplex := fun _ _ h ↦
  boolFinEquiv.injective (Convexity.StdSimplex.single_injective h)

end PrefixAndBinary

section OnlineGame

/-- A causal $T$-round house strategy for the $m$-outcome online bookmaking game: at round `t`,
the house chooses a simplex distribution based on the gambler's past `t` bets. -/
abbrev HouseStrategy (m T : ℕ) : Type :=
  (t : Fin T) → (Fin t.1 → Convexity.StdSimplex ℝ (Fin m)) → Convexity.StdSimplex ℝ (Fin m)

/-- A causal $T$-round gambler strategy for the $m$-outcome online bookmaking game: at round `t`,
the gambler chooses a simplex bet based on the house's `t + 1` distributions up to round `t`. -/
abbrev GamblerStrategy (m T : ℕ) : Type :=
  (t : Fin T) → (Fin (t.1 + 1) → Convexity.StdSimplex ℝ (Fin m)) → Convexity.StdSimplex ℝ (Fin m)

/-- Recursive transcript of the gambler's first `k ≤ T` bets produced by `φ` against `ψ`. -/
def playHistory {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T) :
    ∀ k : ℕ, k ≤ T → (Fin k → Convexity.StdSimplex ℝ (Fin m))
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let qPrev := playHistory φ ψ k (Nat.le_of_succ_le hk)
    let rPrefix : Fin (k + 1) → Convexity.StdSimplex ℝ (Fin m) := fun j ↦
      φ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (takeSeq (Nat.le_of_lt_succ j.2) qPrev)
    Fin.snoc qPrev (ψ ⟨k, hk⟩ rPrefix)

@[simp] lemma playHistory_zero {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T)
    (h0 : 0 ≤ T) : playHistory φ ψ 0 h0 = Fin.elim0 := rfl

lemma playHistory_succ {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T)
    (k : ℕ) (hk : k + 1 ≤ T) : playHistory φ ψ (k + 1) hk =
      Fin.snoc (playHistory φ ψ k (Nat.le_of_succ_le hk)) (ψ ⟨k, hk⟩ fun j ↦
        φ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          (takeSeq (Nat.le_of_lt_succ j.2) (playHistory φ ψ k (Nat.le_of_succ_le hk)))) := rfl

/-- Full $T$-round sequence of gambler bets generated by `φ` and `ψ`. -/
def playSeq {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T) :
    Fin T → Convexity.StdSimplex ℝ (Fin m) := playHistory φ ψ T le_rfl

lemma playSeq_def {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T) :
    playSeq φ ψ = playHistory φ ψ T le_rfl := rfl

lemma takeSeq_playHistory {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T) :
    ∀ {k l : ℕ} (hlk : l ≤ k) (hk : k ≤ T),
      takeSeq hlk (playHistory φ ψ k hk) = playHistory φ ψ l (hlk.trans hk)
  | 0, 0, _, _ => by funext i; exact Fin.elim0 i
  | k + 1, l, hlk, hk => by
    rcases Nat.eq_or_lt_of_le hlk with rfl | hlt
    · simp
    · have hl : l ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep : takeSeq (Nat.le_succ k) (playHistory φ ψ (k + 1) hk) =
          playHistory φ ψ k (Nat.le_of_succ_le hk) := by
        funext i; rw [takeSeq_apply, playHistory_succ]; exact Fin.snoc_castSucc _ _ i
      rw [← takeSeq_takeSeq hl (Nat.le_succ k), hstep, takeSeq_playHistory]

@[simp] lemma seqPrefix_playSeq {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T)
    (t : Fin T) : seqPrefix (playSeq φ ψ) t = playHistory φ ψ t.1 t.2.le :=
  takeSeq_playHistory φ ψ t.2.le le_rfl

lemma playSeq_apply {m T : ℕ} (φ : HouseStrategy m T) (ψ : GamblerStrategy m T) (t : Fin T) :
    playSeq φ ψ t =
      ψ t (fun j ↦ φ (Fin.castLE t.2 j) (seqPrefix (playSeq φ ψ) (Fin.castLE t.2 j))) := by
  have hlast := congrFun (takeSeq_playHistory φ ψ t.2 le_rfl) (Fin.last t.1)
  rw [takeSeq_apply, show Fin.castLE t.2 (Fin.last t.1) = t from Fin.ext rfl,
    playHistory_succ, Fin.snoc_last] at hlast
  rw [playSeq_def, hlast]; congr 1; funext j
  rw [show takeSeq (Nat.le_of_lt_succ j.2) (playHistory φ ψ t.1 t.2.le) =
    seqPrefix (playSeq φ ψ) (Fin.castLE t.2 j) from by
    rw [seqPrefix_def, takeSeq_playHistory φ ψ _ t.2.le]
    exact (takeSeq_playHistory φ ψ _ le_rfl).symm]; rfl

private lemma playHistory_const_gambler {m T : ℕ} (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    ∀ k (hk : k ≤ T), playHistory φ (fun t _ ↦ q t) k hk = takeSeq hk q
  | 0, _ => by funext i; exact Fin.elim0 i
  | k + 1, hk => by
    funext i; rw [playHistory_succ]
    refine Fin.lastCases (by rw [Fin.snoc_last, takeSeq_apply]; exact congrArg q (Fin.ext rfl))
      (fun j ↦ ?_) i
    rw [Fin.snoc_castSucc, takeSeq_apply, playHistory_const_gambler φ q k (Nat.le_of_succ_le hk),
      takeSeq_apply]; rfl

lemma playSeq_const_gambler {m T : ℕ} (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) : playSeq φ (fun t _ ↦ q t) = q := by
  rw [playSeq_def, playHistory_const_gambler, takeSeq_self]

/-- Single-round bookmaking loss coordinate $f_i(r, q) = q(i) / r(i)$ valued in
$\mathbb{R}_{\ge 0}^\infty$ so that $0/0 = 0$ and $(>0)/0 = \top$. -/
def bookmakingLossVec {m : ℕ} (r q : Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) : ℝ≥0∞ :=
  ENNReal.ofReal (q.weights i) / ENNReal.ofReal (r.weights i)

lemma bookmakingLossVec_def {m : ℕ} (r q : Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    bookmakingLossVec r q i = ENNReal.ofReal (q.weights i) / ENNReal.ofReal (r.weights i) := rfl
lemma bookmakingLossVec_of_pos {m : ℕ} {r q : Convexity.StdSimplex ℝ (Fin m)} {i : Fin m}
    (hr : 0 < r.weights i) :
    bookmakingLossVec r q i = ENNReal.ofReal (q.weights i / r.weights i) := by
  rw [bookmakingLossVec_def, ENNReal.ofReal_div_of_pos hr]
lemma bookmakingLossVec_of_eq_zero_left {m : ℕ} (r : Convexity.StdSimplex ℝ (Fin m))
    {q : Convexity.StdSimplex ℝ (Fin m)} {i : Fin m} (hq : q.weights i = 0) :
    bookmakingLossVec r q i = 0 := by simp [bookmakingLossVec_def, hq]
lemma bookmakingLossVec_of_eq_zero_right_of_pos {m : ℕ}
    {r q : Convexity.StdSimplex ℝ (Fin m)} {i : Fin m} (hr : r.weights i = 0)
    (hq : 0 < q.weights i) : bookmakingLossVec r q i = ⊤ := by
  rw [bookmakingLossVec_def, hr, ENNReal.ofReal_zero,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr hq).ne']

section LossDefinitions

variable {m T : ℕ}
  (loss : Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) → Fin m → ℝ≥0∞)

/-- Accumulated loss of house strategy `φ` against gambler sequence `q` on outcome `i`. -/
def accumLoss (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    ℝ≥0∞ := ∑ t : Fin T, loss (φ t (seqPrefix q t)) (q t) i

lemma accumLoss_def (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m))
    (i : Fin m) : accumLoss loss φ q i = ∑ t : Fin T, loss (φ t (seqPrefix q t)) (q t) i := rfl

/-- Worst-outcome game loss $\|\varphi_T(\phi, q)\|_\infty$ of house strategy `φ` against `q`. -/
def gameLoss (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) : ℝ≥0∞ :=
  ⨆ i : Fin m, accumLoss loss φ q i

lemma gameLoss_def (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    gameLoss loss φ q = ⨆ i : Fin m, accumLoss loss φ q i := rfl
lemma accumLoss_le_gameLoss (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    accumLoss loss φ q i ≤ gameLoss loss φ q := le_iSup (fun j ↦ accumLoss loss φ q j) i

/-- Worst-case loss $L_T(\phi)$ of house strategy `φ` over all gambler bet sequences. -/
def strategyLoss (φ : HouseStrategy m T) : ℝ≥0∞ :=
  ⨆ q : Fin T → Convexity.StdSimplex ℝ (Fin m), gameLoss loss φ q

lemma strategyLoss_def (φ : HouseStrategy m T) :
    strategyLoss loss φ = ⨆ q : Fin T → Convexity.StdSimplex ℝ (Fin m), gameLoss loss φ q := rfl
lemma gameLoss_le_strategyLoss (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    gameLoss loss φ q ≤ strategyLoss loss φ := le_iSup (fun q' ↦ gameLoss loss φ q') q

end LossDefinitions

/-- Minimax optimal house loss $L_T^*$ over all causal $T$-round house strategies. -/
def optHouseLoss (m T : ℕ)
    (loss : Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) → Fin m → ℝ≥0∞) :
    ℝ≥0∞ := ⨅ φ : HouseStrategy m T, strategyLoss loss φ

lemma optHouseLoss_def (m T : ℕ)
    (loss : Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) → Fin m → ℝ≥0∞) :
    optHouseLoss m T loss = ⨅ φ : HouseStrategy m T, strategyLoss loss φ := rfl
lemma optHouseLoss_le_strategyLoss {m T : ℕ}
    (loss : Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) → Fin m → ℝ≥0∞)
    (φ : HouseStrategy m T) : optHouseLoss m T loss ≤ strategyLoss loss φ :=
  iInf_le (fun φ' ↦ strategyLoss loss φ') φ

private lemma sum_ofReal_weights {m : ℕ} (p : Convexity.StdSimplex ℝ (Fin m)) :
    ∑ i : Fin m, ENNReal.ofReal (p.weights i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
    ENNReal.ofReal_one]

private lemma ofReal_le_mul_of_bookmakingLossVec_le {m : ℕ}
    {r q : Convexity.StdSimplex ℝ (Fin m)} {i : Fin m} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hle : bookmakingLossVec r q i ≤ c) :
    ENNReal.ofReal (q.weights i) ≤ c * ENNReal.ofReal (r.weights i) := by
  rcases (r.weights_nonneg i).eq_or_lt with hr0 | hrpos
  · have hq0 : q.weights i = 0 := by
      by_contra hqne
      rw [bookmakingLossVec_of_eq_zero_right_of_pos hr0.symm
        ((q.weights_nonneg i).lt_of_ne' hqne)] at hle; exact hc (top_unique hle)
    simp [hq0, ← hr0]
  · exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hrpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hle

/-- In a single round, $\|f(r, q)\|_\infty = \sup_i q(i)/r(i) \ge 1$ for all $r, q \in \Delta_m$. -/
theorem oneRound_infNorm_ge_one {m : ℕ} (r q : Convexity.StdSimplex ℝ (Fin m)) :
    1 ≤ ⨆ i : Fin m, bookmakingLossVec r q i := by
  set M := ⨆ i : Fin m, bookmakingLossVec r q i
  rcases eq_or_ne M ⊤ with htop | hne
  · simp [htop]
  · calc (1 : ℝ≥0∞) = ∑ i : Fin m, ENNReal.ofReal (q.weights i) := (sum_ofReal_weights q).symm
      _ ≤ ∑ i : Fin m, M * ENNReal.ofReal (r.weights i) := Finset.sum_le_sum fun i _ ↦
            ofReal_le_mul_of_bookmakingLossVec_le hne (le_iSup (fun j ↦ bookmakingLossVec r q j) i)
      _ = M * ∑ i : Fin m, ENNReal.ofReal (r.weights i) := by rw [← Finset.mul_sum]
      _ = M := by rw [sum_ofReal_weights r, mul_one]

/-- Equality $\|f(r, q)\|_\infty = 1$ holds if and only if $r = q$. -/
theorem oneRound_infNorm_eq_one_iff {m : ℕ} (r q : Convexity.StdSimplex ℝ (Fin m)) :
    (⨆ i : Fin m, bookmakingLossVec r q i) = 1 ↔ r = q := by
  constructor
  · intro h
    have hle : ∀ i : Fin m, q.weights i ≤ r.weights i := fun i ↦ by
      have hof := ofReal_le_mul_of_bookmakingLossVec_le (c := 1) ENNReal.one_ne_top
        (h ▸ le_iSup (fun j ↦ bookmakingLossVec r q j) i)
      rw [one_mul] at hof; exact (ENNReal.ofReal_le_ofReal_iff (r.weights_nonneg i)).mp hof
    have hdiff0 : ∑ i : Fin m, (r.weights i - q.weights i) = 0 := by
      rw [Finset.sum_sub_distrib, r.total_of_fintype, q.total_of_fintype, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)).mp hdiff0
    ext i; exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))
  · rintro rfl
    refine le_antisymm (iSup_le fun i ↦ ?_) (oneRound_infNorm_ge_one r r)
    rcases (r.weights_nonneg i).eq_or_lt with hr0 | hrpos
    · simp [bookmakingLossVec_def, ← hr0]
    · rw [bookmakingLossVec_of_pos hrpos, div_self hrpos.ne', ENNReal.ofReal_one]

/-- **Equivalence between gambler strategies and worst-case sequences**: maximizing game loss over
causal gambler strategies `ψ : GamblerStrategy m T` equals maximizing over open-loop sequences
`q : Fin T → Convexity.StdSimplex ℝ (Fin m)`. -/
theorem remark_gambler_strategy_eq_sequence {m T : ℕ}
    (loss : Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) → Fin m → ℝ≥0∞)
    (φ : HouseStrategy m T) :
    (⨆ ψ : GamblerStrategy m T, gameLoss loss φ (playSeq φ ψ)) = strategyLoss loss φ := by
  refine le_antisymm (iSup_le fun ψ ↦ gameLoss_le_strategyLoss loss φ (playSeq φ ψ))
    (iSup_le fun q ↦ ?_)
  rw [← playSeq_const_gambler φ q]
  exact le_iSup (fun ψ ↦ gameLoss loss φ (playSeq φ ψ)) (fun t _ ↦ q t)

end OnlineGame

section BinaryReduction

/-- A causal $T$-round binary house strategy represented as scalar odds $r_t \in [0, 1]$. -/
abbrev BinaryStrategy (T : ℕ) : Type :=
  (t : Fin T) → (Fin t.1 → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1

/-- Canonical equivalence between `HouseStrategy 2 T` and scalar `BinaryStrategy T` via
`Convexity.StdSimplex.equivIcc`. -/
def binaryHouseEquiv (T : ℕ) : HouseStrategy 2 T ≃ BinaryStrategy T where
  toFun φ t q :=
    Convexity.StdSimplex.equivIcc (φ t (fun i ↦ Convexity.StdSimplex.equivIcc.symm (q i)))
  invFun r t q :=
    Convexity.StdSimplex.equivIcc.symm (r t (fun i ↦ Convexity.StdSimplex.equivIcc (q i)))
  left_inv φ := by ext t q i; simp
  right_inv r := by ext t q; simp

@[simp] lemma binaryHouseEquiv_apply {T : ℕ} (φ : HouseStrategy 2 T) (t : Fin T)
    (q : Fin t.1 → Set.Icc (0 : ℝ) 1) : binaryHouseEquiv T φ t q =
      Convexity.StdSimplex.equivIcc (φ t (fun i ↦ Convexity.StdSimplex.equivIcc.symm (q i))) := rfl
@[simp] lemma binaryHouseEquiv_symm_apply {T : ℕ} (r : BinaryStrategy T) (t : Fin T)
    (q : Fin t.1 → Convexity.StdSimplex ℝ (Fin 2)) : (binaryHouseEquiv T).symm r t q =
      Convexity.StdSimplex.equivIcc.symm (r t (fun i ↦ Convexity.StdSimplex.equivIcc (q i))) := rfl

/-- Scalar accumulated loss for outcome $0$: $\sum_{t=0}^{T-1} (1 - q_t) / (1 - r_t(q^{<t}))$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def binaryAccumZero {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ∑ t : Fin T, ENNReal.ofReal (1 - (q t : ℝ)) / ENNReal.ofReal (1 - (r t (seqPrefix q t) : ℝ))
lemma binaryAccumZero_def {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    binaryAccumZero r q = ∑ t : Fin T,
      ENNReal.ofReal (1 - (q t : ℝ)) / ENNReal.ofReal (1 - (r t (seqPrefix q t) : ℝ)) := rfl

/-- Scalar accumulated loss for outcome $1$: $\sum_{t=0}^{T-1} q_t / r_t(q^{<t})$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def binaryAccumOne {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ∑ t : Fin T, ENNReal.ofReal (q t : ℝ) / ENNReal.ofReal (r t (seqPrefix q t) : ℝ)
lemma binaryAccumOne_def {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    binaryAccumOne r q =
      ∑ t : Fin T, ENNReal.ofReal (q t : ℝ) / ENNReal.ofReal (r t (seqPrefix q t) : ℝ) := rfl

/-- Binary scalar game loss $\max(\text{binaryAccumZero}\ r\ q,\ \text{binaryAccumOne}\ r\ q)$. -/
def binaryGameLoss {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  max (binaryAccumZero r q) (binaryAccumOne r q)
lemma binaryGameLoss_def {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    binaryGameLoss r q = max (binaryAccumZero r q) (binaryAccumOne r q) := rfl

/-- Worst-case loss of a binary scalar house strategy `r : BinaryStrategy T`. -/
def binaryStrategyLoss {T : ℕ} (r : BinaryStrategy T) : ℝ≥0∞ :=
  ⨆ q : Fin T → Set.Icc (0 : ℝ) 1, binaryGameLoss r q
lemma binaryStrategyLoss_def {T : ℕ} (r : BinaryStrategy T) :
    binaryStrategyLoss r = ⨆ q : Fin T → Set.Icc (0 : ℝ) 1, binaryGameLoss r q := rfl

/-- Binary scalar minimax optimal house loss. -/
def binaryOptHouseLoss (T : ℕ) : ℝ≥0∞ := ⨅ r : BinaryStrategy T, binaryStrategyLoss r
lemma binaryOptHouseLoss_def (T : ℕ) :
    binaryOptHouseLoss T = ⨅ r : BinaryStrategy T, binaryStrategyLoss r := rfl

private lemma stdSimplex_fin_two_weights_zero (s : Convexity.StdSimplex ℝ (Fin 2)) :
    s.weights 0 = 1 - (Convexity.StdSimplex.equivIcc s : ℝ) := by
  linarith [s.total_fin_two, show (Convexity.StdSimplex.equivIcc s : ℝ) = s.weights 1 from rfl]

private lemma binaryHouseEquiv_round_eq {T : ℕ} (φ : HouseStrategy 2 T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) (t : Fin T) :
    (binaryHouseEquiv T φ t (seqPrefix (fun s ↦ Convexity.StdSimplex.equivIcc (q s)) t) : ℝ) =
      (φ t (seqPrefix q t)).weights 1 := by
  have hpref : (fun i ↦ Convexity.StdSimplex.equivIcc.symm
      (seqPrefix (fun s ↦ Convexity.StdSimplex.equivIcc (q s)) t i)) = seqPrefix q t := by
    funext i; simp
  change (Convexity.StdSimplex.equivIcc (φ t _) : ℝ) = _; rw [hpref]; rfl

private lemma accumLoss_zero_binary_eq {T : ℕ} (φ : HouseStrategy 2 T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) : accumLoss bookmakingLossVec φ q 0 =
      binaryAccumZero (binaryHouseEquiv T φ) (fun t ↦ Convexity.StdSimplex.equivIcc (q t)) :=
  Finset.sum_congr rfl fun t _ ↦ by
    rw [bookmakingLossVec_def, stdSimplex_fin_two_weights_zero, stdSimplex_fin_two_weights_zero,
      binaryHouseEquiv_round_eq]; rfl

private lemma accumLoss_one_binary_eq {T : ℕ} (φ : HouseStrategy 2 T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) : accumLoss bookmakingLossVec φ q 1 =
      binaryAccumOne (binaryHouseEquiv T φ) (fun t ↦ Convexity.StdSimplex.equivIcc (q t)) :=
  Finset.sum_congr rfl fun t _ ↦ by rw [bookmakingLossVec_def, binaryHouseEquiv_round_eq]; rfl

/-- Exact identification of `gameLoss bookmakingLossVec φ q` with `binaryGameLoss` under
`binaryHouseEquiv` and `Convexity.StdSimplex.equivIcc`. -/
theorem gameLoss_binary_eq {T : ℕ} (φ : HouseStrategy 2 T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) :
    gameLoss bookmakingLossVec φ q =
      binaryGameLoss (binaryHouseEquiv T φ) (fun t ↦ Convexity.StdSimplex.equivIcc (q t)) := by
  rw [gameLoss_def, binaryGameLoss_def, ← accumLoss_zero_binary_eq, ← accumLoss_one_binary_eq]
  refine le_antisymm (iSup_le fun i ↦ ?_) (max_le
    (le_iSup (fun i ↦ accumLoss bookmakingLossVec φ q i) 0)
    (le_iSup (fun i ↦ accumLoss bookmakingLossVec φ q i) 1))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Exact identification of `strategyLoss bookmakingLossVec φ` with `binaryStrategyLoss`. -/
theorem strategyLoss_binary_eq {T : ℕ} (φ : HouseStrategy 2 T) :
    strategyLoss bookmakingLossVec φ = binaryStrategyLoss (binaryHouseEquiv T φ) := by
  rw [strategyLoss_def, binaryStrategyLoss_def,
    ← (Equiv.piCongrRight fun _ ↦ Convexity.StdSimplex.equivIcc).iSup_comp]
  exact iSup_congr fun q ↦ gameLoss_binary_eq φ q

/-- Exact identification of `optHouseLoss 2 T bookmakingLossVec` with `binaryOptHouseLoss T`. -/
theorem optHouseLoss_two_eq_binaryOptHouseLoss (T : ℕ) :
    optHouseLoss 2 T bookmakingLossVec = binaryOptHouseLoss T := by
  rw [optHouseLoss_def, binaryOptHouseLoss_def, ← (binaryHouseEquiv T).iInf_comp]
  exact iInf_congr fun φ ↦ strategyLoss_binary_eq φ

lemma binaryAccumZero_eq_ofReal {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1)
    (hr : ∀ t : Fin T, (r t (seqPrefix q t) : ℝ) < 1) : binaryAccumZero r q =
      ENNReal.ofReal (∑ t : Fin T, (1 - (q t : ℝ)) / (1 - (r t (seqPrefix q t) : ℝ))) := by
  rw [binaryAccumZero_def, ENNReal.ofReal_sum_of_nonneg
    (fun t _ ↦ div_nonneg (sub_nonneg.mpr (q t).2.2) (sub_pos.mpr (hr t)).le)]
  exact Finset.sum_congr rfl fun t _ ↦ (ENNReal.ofReal_div_of_pos (sub_pos.mpr (hr t))).symm

lemma binaryAccumOne_eq_ofReal {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1)
    (hr : ∀ t : Fin T, 0 < (r t (seqPrefix q t) : ℝ)) : binaryAccumOne r q =
      ENNReal.ofReal (∑ t : Fin T, (q t : ℝ) / (r t (seqPrefix q t) : ℝ)) := by
  rw [binaryAccumOne_def, ENNReal.ofReal_sum_of_nonneg
    (fun t _ ↦ div_nonneg (q t).2.1 (hr t).le)]
  exact Finset.sum_congr rfl fun t _ ↦ (ENNReal.ofReal_div_of_pos (hr t)).symm

lemma binaryGameLoss_eq_ofReal {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1)
    (hr : ∀ t : Fin T, (r t (seqPrefix q t) : ℝ) ∈ Set.Ioo (0 : ℝ) 1) : binaryGameLoss r q =
      ENNReal.ofReal (max (∑ t : Fin T, (1 - (q t : ℝ)) / (1 - (r t (seqPrefix q t) : ℝ)))
        (∑ t : Fin T, (q t : ℝ) / (r t (seqPrefix q t) : ℝ))) := by
  rw [binaryGameLoss_def, binaryAccumZero_eq_ofReal r q (fun t ↦ (hr t).2),
    binaryAccumOne_eq_ofReal r q (fun t ↦ (hr t).1), ENNReal.ofReal_max]

lemma toReal_binaryGameLoss_eq {T : ℕ} (r : BinaryStrategy T) (q : Fin T → Set.Icc (0 : ℝ) 1)
    (hr : ∀ t : Fin T, (r t (seqPrefix q t) : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (binaryGameLoss r q).toReal = max
      (∑ t : Fin T, (1 - (q t : ℝ)) / (1 - (r t (seqPrefix q t) : ℝ)))
      (∑ t : Fin T, (q t : ℝ) / (r t (seqPrefix q t) : ℝ)) := by
  rw [binaryGameLoss_eq_ofReal r q hr, ENNReal.toReal_ofReal]
  exact le_max_of_le_right <| Finset.sum_nonneg fun t _ ↦ div_nonneg (q t).2.1 (hr t).1.le

end BinaryReduction

section SectionOneApplications

/-- Empirical average $\hat{q} = \frac{1}{T} \sum_{t=0}^{T-1} q_t \in \Delta_m$ of a $T$-round
gambler bet sequence (`0 < T`). -/
def empAvg {m T : ℕ} (hT : 0 < T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    Convexity.StdSimplex ℝ (Fin m) where
  weights := (T : ℝ)⁻¹ • ∑ t : Fin T, (q t).weights
  nonneg i := by
    simp only [Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t _ ↦ (q t).weights_nonneg i)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [Convexity.StdSimplex.total_of_fintype, (Nat.cast_ne_zero.mpr hT.ne')]

lemma empAvg_def {m T : ℕ} (hT : 0 < T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    (empAvg hT q).weights = (T : ℝ)⁻¹ • ∑ t : Fin T, (q t).weights := rfl
@[simp, grind =] lemma empAvg_weights_apply {m T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    (empAvg hT q).weights i = (T : ℝ)⁻¹ * ∑ t : Fin T, (q t).weights i := by
  simp [empAvg_def, smul_eq_mul]
lemma empAvg_weights_eq_zero_iff {m T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    (empAvg hT q).weights i = 0 ↔ ∀ t : Fin T, (q t).weights i = 0 := by
  rw [empAvg_weights_apply, mul_eq_zero, inv_eq_zero, or_iff_right (Nat.cast_pos.mpr hT).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ (q t).weights_nonneg i)]; simp
lemma empAvg_weights_pos_iff {m T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    0 < (empAvg hT q).weights i ↔ ∃ t : Fin T, 0 < (q t).weights i := by
  rw [← not_iff_not, not_lt, not_exists]; simp_rw [not_lt]
  have h1 : (empAvg hT q).weights i ≤ 0 ↔ (empAvg hT q).weights i = 0 :=
    ⟨fun h ↦ le_antisymm h ((empAvg hT q).weights_nonneg i), le_of_eq⟩
  have h2 : (∀ t : Fin T, (q t).weights i ≤ 0) ↔ ∀ t : Fin T, (q t).weights i = 0 :=
    forall_congr' fun t ↦ ⟨fun h ↦ le_antisymm h ((q t).weights_nonneg i), le_of_eq⟩
  rw [h1, h2, empAvg_weights_eq_zero_iff]

/-- Coordinate accumulated loss of the fixed empirical-average strategy vanishes on coordinates with
zero total gambler bet. -/
theorem accumLoss_const_empAvg_of_eq_zero {m T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m)
    (hi : (empAvg hT q).weights i = 0) :
    accumLoss bookmakingLossVec (fun _ _ ↦ empAvg hT q) q i = 0 :=
  Finset.sum_eq_zero fun t _ ↦
    bookmakingLossVec_of_eq_zero_left _ ((empAvg_weights_eq_zero_iff hT q i).mp hi t)

/-- Coordinate accumulated loss of the fixed empirical-average strategy equals `ENNReal.ofReal T` on
every positively weighted coordinate. -/
theorem accumLoss_const_empAvg_of_pos {m T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m)
    (hi : 0 < (empAvg hT q).weights i) :
    accumLoss bookmakingLossVec (fun _ _ ↦ empAvg hT q) q i = ENNReal.ofReal T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_pos : 0 < ∑ t : Fin T, (q t).weights i :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hTpos)).mp (empAvg_weights_apply hT q i ▸ hi)
  rw [accumLoss_def]; simp_rw [bookmakingLossVec_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ (q t).weights_nonneg i),
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hi, empAvg_weights_apply]
  congr 1; field_simp

/-- The non-causal constant strategy $r_t = \hat{q}$ attains game loss `ENNReal.ofReal T`. -/
theorem gameLoss_const_empAvg {m T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    gameLoss bookmakingLossVec (fun _ _ ↦ empAvg hT q) q = ENNReal.ofReal T := by
  rw [gameLoss_def]; apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    rcases ((empAvg hT q).weights_nonneg i).eq_or_lt with hi0 | hipos
    · rw [accumLoss_const_empAvg_of_eq_zero hT q i hi0.symm]; exact bot_le
    · rw [accumLoss_const_empAvg_of_pos hT q i hipos]
  · obtain ⟨i0, hi0⟩ := (q ⟨0, hT⟩).support_weights_nonempty
    have hq0 : 0 < (q ⟨0, hT⟩).weights i0 :=
      ((q ⟨0, hT⟩).weights_nonneg i0).lt_of_ne' (Finsupp.mem_support_iff.mp hi0)
    rw [← accumLoss_const_empAvg_of_pos hT q i0
      ((empAvg_weights_pos_iff hT q i0).mpr ⟨⟨0, hT⟩, hq0⟩)]
    exact le_iSup (fun i ↦ accumLoss bookmakingLossVec (fun _ _ ↦ empAvg hT q) q i) i0

/-- Empirical distribution (normalized histogram) $\hat{q}_{x^T} \in \Delta_m$ of a symbol
sequence $x : \mathrm{Fin}\,T \to \mathrm{Fin}\,m$ (`0 < T`). -/
def empHist {m T : ℕ} (hT : 0 < T) (x : Fin T → Fin m) : Convexity.StdSimplex ℝ (Fin m) :=
  empAvg hT (fun t ↦ Convexity.StdSimplex.single (x t))

lemma empHist_def {m T : ℕ} (hT : 0 < T) (x : Fin T → Fin m) :
    empHist hT x = empAvg hT (fun t ↦ Convexity.StdSimplex.single (x t)) := rfl
lemma empHist_weights_apply {m T : ℕ} (hT : 0 < T) (x : Fin T → Fin m) (i : Fin m) :
    (empHist hT x).weights i = (T : ℝ)⁻¹ * ∑ t : Fin T, if x t = i then (1 : ℝ) else 0 := by
  rw [empHist_def, empAvg_weights_apply]; congr 2; ext t; simp [Finsupp.single_apply]
lemma empHist_weights_pos_self {m T : ℕ} (hT : 0 < T) (x : Fin T → Fin m) (t : Fin T) :
    0 < (empHist hT x).weights (x t) := (empAvg_weights_pos_iff hT _ _).mpr ⟨t, by simp⟩

/-- Base-2 Shannon entropy $H(p) = -\sum_{i=0}^{m-1} p(i)\log_2 p(i)$ (in bits) of a simplex point
$p \in \Delta_m$. -/
def shannonEntropy {m : ℕ} (p : Convexity.StdSimplex ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, -(p.weights i * Real.logb 2 (p.weights i))

lemma shannonEntropy_def {m : ℕ} (p : Convexity.StdSimplex ℝ (Fin m)) :
    shannonEntropy p = ∑ i : Fin m, -(p.weights i * Real.logb 2 (p.weights i)) := rfl
lemma shannonEntropy_nonneg {m : ℕ} (p : Convexity.StdSimplex ℝ (Fin m)) :
    0 ≤ shannonEntropy p :=
  Finset.sum_nonneg fun i _ ↦ neg_nonneg.mpr <| mul_nonpos_of_nonneg_of_nonpos
    (p.weights_nonneg i) (Real.logb_nonpos (by norm_num) (p.weights_nonneg i)
      (p.weights_apply_le_one i))
@[simp] lemma shannonEntropy_single {m : ℕ} (i : Fin m) :
    shannonEntropy (Convexity.StdSimplex.single (R := ℝ) i) = 0 := by
  rw [shannonEntropy_def]
  exact Finset.sum_eq_zero fun j _ ↦ by by_cases hj : i = j <;> simp [hj]

private lemma mul_shannonEntropy_empHist_eq {m T : ℕ} (hT : 0 < T) (x : Fin T → Fin m) :
    (T : ℝ) * shannonEntropy (empHist hT x) =
      ∑ t : Fin T, -Real.logb 2 ((empHist hT x).weights (x t)) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [shannonEntropy_def, Finset.mul_sum]
  have hterm : ∀ i : Fin m,
      (T : ℝ) * -((empHist hT x).weights i * Real.logb 2 ((empHist hT x).weights i)) =
        ∑ t : Fin T, if x t = i then -Real.logb 2 ((empHist hT x).weights i) else 0 := by
    intro i; nth_rw 1 [empHist_weights_apply]
    rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hTne, one_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
  simp_rw [hterm]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by simp

private lemma jensen_logb_two_uniform {T : ℕ} (hT : 0 < T) {z : Fin T → ℝ} (hz : ∀ t, 0 < z t) :
    ∑ t : Fin T, (T : ℝ)⁻¹ * Real.logb 2 (z t) ≤ Real.logb 2 (∑ t : Fin T, (T : ℝ)⁻¹ * z t) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ ↦ (T : ℝ)⁻¹) (p := z) (fun _ _ ↦ inv_nonneg.mpr hTpos.le)
    (by simp [hTpos.ne']) (fun t _ ↦ hz t)
  have hmul_div : ∀ t : Fin T, (T : ℝ)⁻¹ * Real.logb 2 (z t) =
      ((T : ℝ)⁻¹ * Real.log (z t)) * (Real.log 2)⁻¹ := fun _ ↦ by simp only [Real.logb]; ring
  simp_rw [hmul_div, ← Finset.sum_mul]; rw [Real.logb, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by simpa [smul_eq_mul] using hj)
    (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

/-- **Universal compression redundancy bound**: any house strategy `φ` with finite nonzero loss
induces a sequential probability assignment along decisive sequences `x` whose log-loss
redundancy relative to the empirical entropy $T H(\hat{q}_{x^T})$ is at most
$T \log_2(L_T(\phi) / T)$. -/
theorem compression_redundancy_le_of_strategyLoss {m T : ℕ} (hT : 0 < T)
    (φ : HouseStrategy m T) (hne0 : strategyLoss bookmakingLossVec φ ≠ 0)
    (hnetop : strategyLoss bookmakingLossVec φ ≠ ⊤) (x : Fin T → Fin m)
    (hrpos : ∀ t : Fin T,
      0 < (φ t (seqPrefix (fun s ↦ Convexity.StdSimplex.single (x s)) t)).weights (x t)) :
    ∑ t : Fin T, Real.logb 2
        (1 / (φ t (seqPrefix (fun s ↦ Convexity.StdSimplex.single (x s)) t)).weights (x t)) -
      (T : ℝ) * shannonEntropy (empHist hT x) ≤
        (T : ℝ) * Real.logb 2 ((strategyLoss bookmakingLossVec φ).toReal / T) := by
  let q : Fin T → Convexity.StdSimplex ℝ (Fin m) := fun s ↦ Convexity.StdSimplex.single (x s)
  let r : Fin T → Convexity.StdSimplex ℝ (Fin m) := fun t ↦ φ t (seqPrefix q t)
  let p := empHist hT x
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hp_pos : ∀ t : Fin T, 0 < p.weights (x t) := empHist_weights_pos_self hT x
  have hz_pos : ∀ t : Fin T, 0 < p.weights (x t) / (r t).weights (x t) := fun t ↦
    div_pos (hp_pos t) (hrpos t)
  have hlhs_eq : ∑ t : Fin T, Real.logb 2 (1 / (r t).weights (x t)) - (T : ℝ) * shannonEntropy p =
      ∑ t : Fin T, Real.logb 2 (p.weights (x t) / (r t).weights (x t)) := by
    rw [mul_shannonEntropy_empHist_eq hT x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [one_div, Real.logb_inv, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
        ← Real.logb_div (hp_pos t).ne' (hrpos t).ne']
  have hsum_z_eq : ∑ t : Fin T, p.weights (x t) / (r t).weights (x t) =
      ∑ i : Fin m, p.weights i * (accumLoss bookmakingLossVec φ q i).toReal := by
    have hterm : ∀ t : Fin T, p.weights (x t) / (r t).weights (x t) =
        ∑ i : Fin m, p.weights i * ((q t).weights i / (r t).weights i) := fun t ↦ by
      rw [Finset.sum_eq_single (x t) (fun i _ hne ↦ by simp [q, hne]) (by simp)]
      simp [q, div_eq_mul_inv]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ (q t).weights i / (r t).weights i := fun t _ ↦
      div_nonneg ((q t).weights_nonneg i) ((r t).weights_nonneg i)
    have hacc : accumLoss bookmakingLossVec φ q i =
        ENNReal.ofReal (∑ t : Fin T, (q t).weights i / (r t).weights i) := by
      rw [accumLoss_def, ENNReal.ofReal_sum_of_nonneg hnn]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hxi : x t = i
      · subst hxi; exact bookmakingLossVec_of_pos (hrpos t)
      · have hq0 : (q t).weights i = 0 := by simp [q, hxi]
        rw [bookmakingLossVec_of_eq_zero_left _ hq0, hq0, zero_div, ENNReal.ofReal_zero]
    rw [hacc, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
  have hsum_z_le : ∑ t : Fin T, p.weights (x t) / (r t).weights (x t) ≤
      (strategyLoss bookmakingLossVec φ).toReal := by
    rw [hsum_z_eq]
    calc ∑ i : Fin m, p.weights i * (accumLoss bookmakingLossVec φ q i).toReal
        ≤ ∑ i : Fin m, p.weights i * (strategyLoss bookmakingLossVec φ).toReal :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hnetop
            ((accumLoss_le_gameLoss bookmakingLossVec φ q i).trans
              (gameLoss_le_strategyLoss bookmakingLossVec φ q))) (p.weights_nonneg i)
      _ = (strategyLoss bookmakingLossVec φ).toReal := by
          rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
  have havg_pos : 0 < ∑ t : Fin T, (T : ℝ)⁻¹ * (p.weights (x t) / (r t).weights (x t)) := by
    rw [← Finset.mul_sum]
    exact mul_pos (inv_pos.mpr hTpos) (Finset.sum_pos (fun t _ ↦ hz_pos t) ⟨⟨0, hT⟩, by simp⟩)
  have hlog_le := (Real.logb_le_logb (b := 2) (by norm_num) havg_pos
    (div_pos (ENNReal.toReal_pos hne0 hnetop) hTpos)).mpr (by
      rw [← Finset.mul_sum, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hsum_z_le hTpos.le)
  rw [hlhs_eq]
  have hmul := mul_le_mul_of_nonneg_left
    ((jensen_logb_two_uniform hT hz_pos).trans hlog_le) hTpos.le
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul] at hmul; exact hmul

private lemma ktProb_sum_bounds {n : ℕ} (q : Fin n → Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ j : Fin n, (q j : ℝ) ∧ ∑ j : Fin n, (q j : ℝ) ≤ n :=
  ⟨Finset.sum_nonneg fun j _ ↦ (q j).2.1,
    (Finset.sum_le_sum fun j _ ↦ (q j).2.2).trans_eq (by simp)⟩

/-- Krichevsky–Trofimov sequential probability assignment on binary sequences:
$r_t(q^{<t}) = \frac{1/2 + \sum_{j < t} q_j}{t + 1} \in (0, 1)$. -/
def ktProb (T : ℕ) : BinaryStrategy T :=
  fun t q ↦ ⟨((1 : ℝ) / 2 + ∑ j : Fin t.1, (q j : ℝ)) / (t.1 + 1 : ℝ), by
    have hden : (0 : ℝ) < (t.1 : ℝ) + 1 := by positivity
    have hb := ktProb_sum_bounds q
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩⟩

lemma ktProb_def (T : ℕ) (t : Fin T) (q : Fin t.1 → Set.Icc (0 : ℝ) 1) :
    (ktProb T t q : ℝ) = ((1 : ℝ) / 2 + ∑ j : Fin t.1, (q j : ℝ)) / (t.1 + 1 : ℝ) := rfl
lemma ktProb_mem_Ioo {T : ℕ} (t : Fin T) (q : Fin t.1 → Set.Icc (0 : ℝ) 1) :
    (ktProb T t q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (t.1 : ℝ) + 1 := by positivity
  have hb := ktProb_sum_bounds q
  rw [ktProb_def]; exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Worst-case separation for the Krichevsky–Trofimov assignment: on $0^{T-1}1$ (`0 < T`), both
`binaryAccumOne` and `binaryGameLoss` equal `ENNReal.ofReal (2 * T)`. -/
theorem ktProb_worst_case_eq {T : ℕ} (hT : 0 < T) :
    let q : Fin T → Set.Icc (0 : ℝ) 1 := fun t ↦ if t.1 + 1 = T then 1 else 0
    binaryAccumOne (ktProb T) q = ENNReal.ofReal (2 * T) ∧
      binaryGameLoss (ktProb T) q = ENNReal.ofReal (2 * T) := by
  intro q
  have hseq0 : ∀ (t : Fin T) (j : Fin t.1), seqPrefix q t j = 0 := fun t j ↦ by
    have hlt : j.1 + 1 < T := lt_of_le_of_lt j.2 t.2; simp [q, seqPrefix_apply, hlt.ne]
  have hkt : ∀ t : Fin T, (ktProb T t (seqPrefix q t) : ℝ) = ((1 : ℝ) / 2) / (t.1 + 1 : ℝ) :=
    fun t ↦ by rw [ktProb_def, Finset.sum_eq_zero (fun j _ ↦ congrArg Subtype.val (hseq0 t j)),
      add_zero]
  have hlast_idx : (⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ : Fin T).1 + 1 = T := Nat.sub_add_cancel hT
  have haccum1 : binaryAccumOne (ktProb T) q = ENNReal.ofReal (2 * T) := by
    rw [binaryAccumOne_eq_ofReal (ktProb T) q (fun t ↦ (ktProb_mem_Ioo t (seqPrefix q t)).1)]
    congr 1; rw [Finset.sum_eq_single ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩]
    · have hq1 : (q ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ : ℝ) = 1 := by simp [q, hlast_idx]
      have hkt1 : (ktProb T ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
          (seqPrefix q ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) : ℝ) = ((1 : ℝ) / 2) / T := by
        rw [hkt, show ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) from by exact_mod_cast hlast_idx]
      rw [hq1, hkt1]; simp; ring
    · intro t _ hne; have hne_val : t.1 + 1 ≠ T := fun heq ↦ hne (Fin.ext (by omega))
      simp [q, hne_val]
    · simp
  have haccum0_le : binaryAccumZero (ktProb T) q ≤ ENNReal.ofReal (2 * T) := by
    rw [binaryAccumZero_eq_ofReal (ktProb T) q (fun t ↦ (ktProb_mem_Ioo t (seqPrefix q t)).2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm_le : ∀ t : Fin T, (1 - (q t : ℝ)) / (1 - (ktProb T t (seqPrefix q t) : ℝ)) ≤ 2 :=
      fun t ↦ by
        rw [hkt]
        have hden_ge : (1 : ℝ) / 2 ≤ 1 - ((1 : ℝ) / 2) / (t.1 + 1 : ℝ) := by
          linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) t.1] : (1 : ℝ) ≤ (t.1 : ℝ) + 1)]
        exact (div_le_div₀ zero_le_one (by linarith [(q t).2.1]) (by norm_num) hden_ge).trans_eq
          (by norm_num)
    exact (Finset.sum_le_sum fun t _ ↦ hterm_le t).trans_eq (by simp [mul_comm])
  exact ⟨haccum1, by rw [binaryGameLoss_def, haccum1, max_eq_right haccum0_le]⟩
end SectionOneApplications
end Papers.«arxiv_2501_06923»
