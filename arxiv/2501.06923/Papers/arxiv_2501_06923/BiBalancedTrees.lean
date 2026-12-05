module
/- Source paper attribution (adapted work):
   Adapted from Alankrita Bhatt, Or Ordentlich, Oron Sabag (https://arxiv.org/abs/2501.06923v1);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2501_06923/README.md. -/
public import Papers.arxiv_2501_06923.DecisiveReduction
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
/-!
# Bi-Balanced Trees, Last-Bet Reduction, and Equalizing Strategies
Section 3.2 (`\label{claim:winning_horse}`–`\label{th:bi-balanced}`, together with the deferred
proof of Claim 2 at lines 700–721) of Alankrita Bhatt, Or Ordentlich, and Oron Sabag, *Optimal
Online Bookmaking for Binary Games* (`arXiv:2501.06923`, `Bookmaking_TIT.tex`).
## Main declarations
- **Last-bet reduction**: `lastBetLoss`, `sup_binarySkeletonGameLoss_eq_sup_lastBetLoss`,
  `binaryOptHouseLoss_eq_lastBetLoss`, `flipStrategy`, `lastBetLoss_flipStrategy`.
- **Example (`T = 2`)**: `exampleTwoStrategy`, `lastBetLoss_exampleTwoStrategy`,
  `isEqualizing_exampleTwoStrategy`, `exampleTwoStrategy_unique_equalizing`,
  `binaryOptHouseLoss_two`.
- **Equalizing optimality**: `IsEqualizing`, `isEqualizing_mem_Ioo`,
  `exists_strictly_better_of_not_isEqualizing`, `exists_binarySkeletonStrategyLoss_eq_opt`,
  `isEqualizing_of_binarySkeletonStrategyLoss_eq_opt`, `exists_optimal_isEqualizing`,
  `optHouseLoss_eq_iInf_isEqualizing`.
- **Bi-balanced trees & characterizing map**: `IsBiBalanced`, `isBiBalanced_mem_Ioo`,
  `isBiBalanced_flipStrategy_iff`, `balTransform`, `balTransform_eq_add`, `balTransform_gt`,
  `balTransform_invol`, `balTransform_fixed_iff`, `leftSubtree`, `rightSubtree`, `joinTrees`,
  `joinTrees_leftSubtree_rightSubtree`, `isBiBalanced_leftSubtree`, `isBiBalanced_rightSubtree`,
  `exists_isBiBalanced_iff`, `exists_isBiBalanced_iff_symm`, `existsUnique_isBiBalanced`.
## Source correspondence

In `Bookmaking_TIT.tex`:
- Claim 1 (`\label{claim:winning_horse}`, `\label{eq:optloss_claim1}`, L420–437): `lastBetLoss`,
  `sup_binarySkeletonGameLoss_eq_sup_lastBetLoss`, `binaryOptHouseLoss_eq_lastBetLoss`.
- Example 1 (`\label{eq:example}`, L464–478): `exampleTwoStrategy`,
  `lastBetLoss_exampleTwoStrategy`, `isEqualizing_exampleTwoStrategy`,
  `exampleTwoStrategy_unique_equalizing`, `binaryOptHouseLoss_two`.
- Claim 2 (`\label{claim:equalizing}`, L483–485, L700–721): `IsEqualizing`,
  `exists_strictly_better_of_not_isEqualizing`, `exists_binarySkeletonStrategyLoss_eq_opt`,
  `isEqualizing_of_binarySkeletonStrategyLoss_eq_opt`, `exists_optimal_isEqualizing`,
  `optHouseLoss_eq_iInf_isEqualizing`.
- Definitions 1–2 (`\label{eq:def_indvalfunction}`, `\label{def:bi-balan}`, L497–514) & $f_d$
  (`\label{eq:fd}`, L521–525): `IsBiBalanced`, `isBiBalanced_mem_Ioo`, `balTransform`,
  `balTransform_eq_add`, `balTransform_gt`, `balTransform_invol`, `balTransform_fixed_iff`.
- Claim 3 (`\label{claim:subtrees}`, L559–572): `leftSubtree`, `rightSubtree`, `joinTrees`,
  `isBiBalanced_leftSubtree`, `isBiBalanced_rightSubtree`.
- Theorem 3 (`\label{th:bi-balanced}`, L540–542, L574–648): `exists_isBiBalanced_iff`,
  `exists_isBiBalanced_iff_symm`, `existsUnique_isBiBalanced`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace Papers.«arxiv_2501_06923»
section LastBetReduction
private def extendConst {T k : ℕ} (p : Fin k → Bool) (b : Bool) : Fin T → Bool :=
  fun s ↦ if h : s.1 < k then p ⟨s.1, h⟩ else b
private lemma takeSeq_extendConst {T k : ℕ} (hk : k ≤ T) (p : Fin k → Bool) (b : Bool) :
    takeSeq hk (extendConst p b) = p := by ext s; simp [takeSeq_apply, extendConst, s.2]
private lemma seqPrefix_extendConst {T : ℕ} (t : Fin T) (p : Fin t.1 → Bool) (b : Bool) :
    seqPrefix (extendConst p b) t = p := by ext s; simp [seqPrefix_apply, extendConst, s.2]
private lemma extendConst_of_ge {T k : ℕ} (p : Fin k → Bool) (b : Bool)
    {s : Fin T} (hs : k ≤ s.1) : extendConst p b s = b := by
  simp [extendConst, Nat.not_lt.mpr hs]
private lemma seqPrefix_update_last {T : ℕ} (hT : 0 < T) (x : Fin T → Bool) (b : Bool) (t : Fin T) :
    seqPrefix (Function.update x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ b) t = seqPrefix x t := by
  ext s; have hne : (⟨s.1, s.2.trans t.2⟩ : Fin T) ≠ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ :=
    fun h ↦ by have hv : s.1 = T - 1 := congrArg Fin.val h; omega
  simp [seqPrefix_apply, Function.update_of_ne hne]
private def boolFlipPiEquiv (T : ℕ) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun x t := !(x t); invFun x t := !(x t)
  left_inv _ := funext fun _ ↦ Bool.not_not _; right_inv _ := funext fun _ ↦ Bool.not_not _
/-- Loss of a decisive binary skeleton strategy `r` along `x : Fin T → Bool` when the winning
outcome matches the gambler's final bet `x (T - 1)`. -/
def lastBetLoss {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    ℝ≥0∞ :=
  if x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ then binarySkeletonAccumOne r x
  else binarySkeletonAccumZero r x
lemma lastBetLoss_def {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    lastBetLoss hT r x = if x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ then binarySkeletonAccumOne r x
      else binarySkeletonAccumZero r x := rfl
@[simp, grind =] lemma lastBetLoss_of_false {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T)
    {x : Fin T → Bool} (hx : x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = false) :
    lastBetLoss hT r x = binarySkeletonAccumZero r x := by simp [lastBetLoss_def, hx]
@[simp, grind =] lemma lastBetLoss_of_true {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T)
    {x : Fin T → Bool} (hx : x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = true) :
    lastBetLoss hT r x = binarySkeletonAccumOne r x := by simp [lastBetLoss_def, hx]
lemma lastBetLoss_le_binarySkeletonGameLoss {T : ℕ} (hT : 0 < T)
    (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    lastBetLoss hT r x ≤ binarySkeletonGameLoss r x := by
  rw [lastBetLoss_def, binarySkeletonGameLoss_def]
  cases x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- For `0 < T`, maximizing `binarySkeletonGameLoss` over all decisive sequences equals
maximizing `lastBetLoss` over all decisive sequences. -/
theorem sup_binarySkeletonGameLoss_eq_sup_lastBetLoss {T : ℕ} (hT : 0 < T)
    (r : BinarySkeletonStrategy T) :
    binarySkeletonStrategyLoss r = ⨆ x : Fin T → Bool, lastBetLoss hT r x := by
  refine le_antisymm ?_ ?_
  · rw [binarySkeletonStrategyLoss_def]; refine iSup_le fun x ↦ ?_
    let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    let x0 := Function.update x lastIdx false; let x1 := Function.update x lastIdx true
    have h0 : binarySkeletonAccumZero r x ≤ lastBetLoss hT r x0 := by
      rw [lastBetLoss_of_false hT r (Function.update_self lastIdx false x),
        binarySkeletonAccumZero_def, binarySkeletonAccumZero_def]
      refine Finset.sum_le_sum fun t _ ↦ ?_; rw [seqPrefix_update_last hT x false t]
      by_cases ht : t = lastIdx
      · subst ht; simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
        gcongr; cases x lastIdx <;> simp
      · simp [Function.update_of_ne ht]
    have h1 : binarySkeletonAccumOne r x ≤ lastBetLoss hT r x1 := by
      rw [lastBetLoss_of_true hT r (Function.update_self lastIdx true x),
        binarySkeletonAccumOne_def, binarySkeletonAccumOne_def]
      refine Finset.sum_le_sum fun t _ ↦ ?_; rw [seqPrefix_update_last hT x true t]
      by_cases ht : t = lastIdx
      · subst ht; simp only [Function.update_self, ↓reduceIte]; gcongr; cases x lastIdx <;> simp
      · simp [Function.update_of_ne ht]
    rw [binarySkeletonGameLoss_def]
    exact max_le (h0.trans (le_iSup _ x0)) (h1.trans (le_iSup _ x1))
  · rw [binarySkeletonStrategyLoss_def]; exact iSup_le fun x ↦
      (lastBetLoss_le_binarySkeletonGameLoss hT r x).trans (le_iSup _ x)

/-- Reduction of `binaryOptHouseLoss T` (`0 < T`) to the minimax of `lastBetLoss`. -/
theorem binaryOptHouseLoss_eq_lastBetLoss {T : ℕ} (hT : 0 < T) :
    binaryOptHouseLoss T =
      ⨅ r : BinarySkeletonStrategy T, ⨆ x : Fin T → Bool, lastBetLoss hT r x := by
  rw [binaryOptHouseLoss_eq_skeleton]
  exact iInf_congr fun r ↦ sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hT r

/-- Team-exchange involution `r ↦ 1 - r ∘ (!)` on binary skeleton strategies. -/
def flipStrategy {T : ℕ} (r : BinarySkeletonStrategy T) : BinarySkeletonStrategy T :=
  fun t x ↦ ⟨1 - (r t (fun s ↦ !(x s)) : ℝ), sub_nonneg.mpr (r t _).2.2, sub_le_self _ (r t _).2.1⟩
lemma flipStrategy_def {T : ℕ} (r : BinarySkeletonStrategy T) :
    flipStrategy r = fun t x ↦ ⟨1 - (r t (fun s ↦ !(x s)) : ℝ),
      sub_nonneg.mpr (r t _).2.2, sub_le_self _ (r t _).2.1⟩ := rfl
@[simp, grind =] lemma flipStrategy_apply {T : ℕ} (r : BinarySkeletonStrategy T) (t : Fin T)
    (x : Fin t.1 → Bool) : (flipStrategy r t x : ℝ) = 1 - (r t (fun s ↦ !(x s)) : ℝ) := rfl
@[simp] lemma flipStrategy_flipStrategy {T : ℕ} (r : BinarySkeletonStrategy T) :
    flipStrategy (flipStrategy r) = r := by
  ext t x; simp only [flipStrategy_apply, Bool.not_not, sub_sub_cancel]
lemma binarySkeletonAccumZero_flipStrategy {T : ℕ} (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) :
    binarySkeletonAccumZero (flipStrategy r) x = binarySkeletonAccumOne r (fun t ↦ !(x t)) := by
  rw [binarySkeletonAccumZero_def, binarySkeletonAccumOne_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [flipStrategy_apply, sub_sub_cancel]
  rw [show (fun s ↦ !(seqPrefix x t s)) = seqPrefix (fun k ↦ !(x k)) t from
    funext fun s ↦ by simp [seqPrefix_apply]]
  cases x t <;> simp
lemma binarySkeletonAccumOne_flipStrategy {T : ℕ} (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) :
    binarySkeletonAccumOne (flipStrategy r) x = binarySkeletonAccumZero r (fun t ↦ !(x t)) := by
  have h := binarySkeletonAccumZero_flipStrategy (flipStrategy r) (fun t ↦ !(x t))
  rw [flipStrategy_flipStrategy] at h; simpa only [Bool.not_not] using h.symm

/-- Team exchange on `flipStrategy r` coincides with flipping all input bits in `lastBetLoss`. -/
theorem lastBetLoss_flipStrategy {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) :
    lastBetLoss hT (flipStrategy r) x = lastBetLoss hT r (fun t ↦ !(x t)) := by
  rw [lastBetLoss_def, lastBetLoss_def, binarySkeletonAccumZero_flipStrategy,
    binarySkeletonAccumOne_flipStrategy]
  cases x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ <;> simp
lemma binarySkeletonStrategyLoss_flipStrategy {T : ℕ} (r : BinarySkeletonStrategy T) :
    binarySkeletonStrategyLoss (flipStrategy r) = binarySkeletonStrategyLoss r := by
  rw [binarySkeletonStrategyLoss_def, binarySkeletonStrategyLoss_def,
    ← (boolFlipPiEquiv T).iSup_comp]
  refine iSup_congr fun x ↦ ?_; rw [binarySkeletonGameLoss_def, binarySkeletonGameLoss_def]
  dsimp only [boolFlipPiEquiv, Equiv.coe_fn_mk]
  rw [binarySkeletonAccumZero_flipStrategy, binarySkeletonAccumOne_flipStrategy,
    show (fun t ↦ !(!(x t))) = x from funext fun _ ↦ Bool.not_not _]
  exact max_comm _ _

/-- A binary skeleton strategy `r` is *equalizing* if `lastBetLoss hT r x` is independent of
`x : Fin T → Bool`. -/
def IsEqualizing {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T) : Prop :=
  ∀ x y : Fin T → Bool, lastBetLoss hT r x = lastBetLoss hT r y
lemma isEqualizing_def {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T) :
    IsEqualizing hT r ↔ ∀ x y : Fin T → Bool, lastBetLoss hT r x = lastBetLoss hT r y := Iff.rfl
private def realAccumZero {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, if x t then 0 else 1 / (1 - (r t (seqPrefix x t) : ℝ))
private def realAccumOne {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, if x t then 1 / (r t (seqPrefix x t) : ℝ) else 0
private lemma realAccumZero_nonneg {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool)
    (hr : ∀ t : Fin T, x t = false → (r t (seqPrefix x t) : ℝ) < 1) : 0 ≤ realAccumZero r x :=
  Finset.sum_nonneg fun t _ ↦ by
    cases hx : x t <;> [exact div_nonneg zero_le_one (sub_pos.mpr (hr t hx)).le; simp]
private lemma realAccumOne_nonneg {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool)
    (hr : ∀ t : Fin T, x t = true → 0 < (r t (seqPrefix x t) : ℝ)) : 0 ≤ realAccumOne r x :=
  Finset.sum_nonneg fun t _ ↦ by
    cases hx : x t <;> [simp; exact div_nonneg zero_le_one (hr t hx).le]

private lemma binarySkeletonAccumZero_eq_ofReal {T : ℕ} (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) (hr : ∀ t : Fin T, x t = false → (r t (seqPrefix x t) : ℝ) < 1) :
    binarySkeletonAccumZero r x = ENNReal.ofReal (realAccumZero r x) := by
  rw [binarySkeletonAccumZero_def, realAccumZero, ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by
    cases hx : x t <;> [exact div_nonneg zero_le_one (sub_pos.mpr (hr t hx)).le; simp]]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  cases hx : x t <;> [simp only [Bool.false_eq_true, ↓reduceIte, one_div]; simp]
  exact (ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hr t hx))).symm
private lemma binarySkeletonAccumOne_eq_ofReal {T : ℕ} (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) (hr : ∀ t : Fin T, x t = true → 0 < (r t (seqPrefix x t) : ℝ)) :
    binarySkeletonAccumOne r x = ENNReal.ofReal (realAccumOne r x) := by
  rw [binarySkeletonAccumOne_def, realAccumOne, ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by
    cases hx : x t <;> [simp; exact div_nonneg zero_le_one (hr t hx).le]]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  cases hx : x t <;> [simp; simp only [↓reduceIte, one_div]]
  exact (ENNReal.ofReal_inv_of_pos (hr t hx)).symm
private def finitePathPrefix {T : ℕ} (r : BinarySkeletonStrategy T) :
    ∀ k : ℕ, k ≤ T → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk => Fin.snoc (finitePathPrefix r k (Nat.le_of_succ_le hk))
      (decide ((r ⟨k, hk⟩ (finitePathPrefix r k (Nat.le_of_succ_le hk)) : ℝ) = 1))
private lemma takeSeq_finitePathPrefix {T : ℕ} (r : BinarySkeletonStrategy T) :
    ∀ {k l : ℕ} (hlk : l ≤ k) (hk : k ≤ T),
      takeSeq hlk (finitePathPrefix r k hk) = finitePathPrefix r l (hlk.trans hk)
  | 0, 0, _, _ => by funext i; exact Fin.elim0 i
  | k + 1, l, hlk, hk => by
    rcases Nat.eq_or_lt_of_le hlk with rfl | hlt
    · simp
    · have hl : l ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep : takeSeq (Nat.le_succ k) (finitePathPrefix r (k + 1) hk) =
          finitePathPrefix r k (Nat.le_of_succ_le hk) := by
        funext i; rw [takeSeq_apply, finitePathPrefix]; exact Fin.snoc_castSucc _ _ i
      rw [← takeSeq_takeSeq hl (Nat.le_succ k), hstep, takeSeq_finitePathPrefix]
private lemma exists_lastBetLoss_lt_top {T : ℕ} (hT : 0 < T) (r : BinarySkeletonStrategy T) :
    ∃ x : Fin T → Bool, lastBetLoss hT r x < ⊤ := by
  let x : Fin T → Bool := finitePathPrefix r T le_rfl
  have hx_eq : ∀ t : Fin T, x t = decide ((r t (seqPrefix x t) : ℝ) = 1) := fun t ↦ by
    have hlast := congrFun (takeSeq_finitePathPrefix r t.2 le_rfl) (Fin.last t.1)
    rw [takeSeq_apply, show Fin.castLE t.2 (Fin.last t.1) = t from Fin.ext rfl,
      finitePathPrefix, Fin.snoc_last] at hlast
    rw [show x t = finitePathPrefix r T le_rfl t from rfl, hlast, seqPrefix_def,
      show takeSeq t.2.le x = finitePathPrefix r t.1 t.2.le from
        takeSeq_finitePathPrefix r t.2.le le_rfl]
  refine ⟨x, ?_⟩
  have hz := (binarySkeletonAccumZero_eq_ofReal r x (fun t ht ↦
    lt_of_le_of_ne (r t _).2.2 (by simpa [hx_eq t] using ht))).symm ▸ ENNReal.ofReal_lt_top
  have ho := (binarySkeletonAccumOne_eq_ofReal r x (fun t ht ↦ by
    have heq : (r t (seqPrefix x t) : ℝ) = 1 := by simpa [hx_eq t] using ht
    linarith)).symm ▸ ENNReal.ofReal_lt_top
  rw [lastBetLoss_def]; cases x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ <;> simp [hz, ho]
private lemma mem_Ioo_of_lastBetLoss_lt_top {T : ℕ} (hT : 0 < T)
    {r : BinarySkeletonStrategy T} (hr : ∀ x : Fin T → Bool, lastBetLoss hT r x < ⊤) :
    ∀ (t : Fin T) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro t p; have hge : t.1 ≤ (⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ : Fin T).1 :=
    Nat.le_pred_of_lt t.2
  refine ⟨?_, ?_⟩
  · have hfin := hr (extendConst p true)
    rw [lastBetLoss_of_true hT r (extendConst_of_ge p true hge),
      binarySkeletonAccumOne_def] at hfin
    have hterm_eq : (if extendConst p true t then (1 : ℝ≥0∞) else 0) /
        ENNReal.ofReal (r t (seqPrefix (extendConst p true) t) : ℝ) =
        1 / ENNReal.ofReal (r t p : ℝ) := by
      rw [extendConst_of_ge p true le_rfl, seqPrefix_extendConst]; rfl
    have hterm := lt_of_le_of_lt (hterm_eq ▸ Finset.single_le_sum (f := fun s : Fin T ↦
      (if extendConst p true s then (1 : ℝ≥0∞) else 0) /
        ENNReal.ofReal (r s (seqPrefix (extendConst p true) s) : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ t)) hfin
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (r t p).2.1, ENNReal.ofReal_zero,
      ENNReal.div_zero one_ne_zero] at hterm; exact lt_irrefl ⊤ hterm
  · have hfin := hr (extendConst p false)
    rw [lastBetLoss_of_false hT r (extendConst_of_ge p false hge),
      binarySkeletonAccumZero_def] at hfin
    have hterm_eq : (if extendConst p false t then (0 : ℝ≥0∞) else 1) /
        ENNReal.ofReal (1 - (r t (seqPrefix (extendConst p false) t) : ℝ)) =
        1 / ENNReal.ofReal (1 - (r t p : ℝ)) := by
      rw [extendConst_of_ge p false le_rfl, seqPrefix_extendConst]; rfl
    have hterm := lt_of_le_of_lt (hterm_eq ▸ Finset.single_le_sum (f := fun s : Fin T ↦
      (if extendConst p false s then (0 : ℝ≥0∞) else 1) /
        ENNReal.ofReal (1 - (r s (seqPrefix (extendConst p false) s) : ℝ)))
      (fun _ _ ↦ by positivity) (Finset.mem_univ t)) hfin
    by_contra hge1; rw [show 1 - (r t p : ℝ) = 0 by linarith [(r t p).2.2], ENNReal.ofReal_zero,
      ENNReal.div_zero one_ne_zero] at hterm; exact lt_irrefl ⊤ hterm

/-- Every equalizing binary skeleton strategy takes all values strictly inside `(0, 1)` and has
finite worst-case loss. -/
theorem isEqualizing_mem_Ioo {T : ℕ} (hT : 0 < T) {r : BinarySkeletonStrategy T}
    (hr : IsEqualizing hT r) :
    (∀ (t : Fin T) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      binarySkeletonStrategyLoss r < ⊤ := by
  obtain ⟨x0, hx0⟩ := exists_lastBetLoss_lt_top hT r
  have hlt : ∀ x : Fin T → Bool, lastBetLoss hT r x < ⊤ := fun x ↦ (hr x x0).symm ▸ hx0
  refine ⟨mem_Ioo_of_lastBetLoss_lt_top hT hlt, ?_⟩
  rw [sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hT r]
  obtain ⟨xm, _, hxm⟩ := Finset.exists_mem_eq_sup' (⟨x0, Finset.mem_univ x0⟩ :
    (Finset.univ : Finset (Fin T → Bool)).Nonempty) (fun x ↦ lastBetLoss hT r x)
  exact (le_antisymm (iSup_le fun x ↦ hxm ▸ Finset.le_sup' _ (Finset.mem_univ x))
    (le_iSup _ xm)) ▸ hlt xm
end LastBetReduction
section ExampleTwo

/-- Explicit equalizing and minimax-optimal binary skeleton strategy for `T = 2`:
`r_1 = 1/2`, `r_2(0) = 1 - 1/√2`, and `r_2(1) = 1/√2`. -/
def exampleTwoStrategy : BinarySkeletonStrategy 2 :=
  fun t x ↦ if ht : t.1 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩ else
    have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsq
    if x ⟨0, Nat.pos_of_ne_zero ht⟩ then ⟨1 / Real.sqrt 2, by positivity, hlt1.le⟩
    else ⟨1 - 1 / Real.sqrt 2, sub_nonneg.mpr hlt1.le, sub_le_self _ (by positivity)⟩
lemma exampleTwoStrategy_def : exampleTwoStrategy = fun t x ↦
    if ht : t.1 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩ else
      have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsq
      if x ⟨0, Nat.pos_of_ne_zero ht⟩ then ⟨1 / Real.sqrt 2, by positivity, hlt1.le⟩
      else ⟨1 - 1 / Real.sqrt 2, sub_nonneg.mpr hlt1.le, sub_le_self _ (by positivity)⟩ := rfl
@[simp, grind =] lemma exampleTwoStrategy_zero (x : Fin 0 → Bool) :
    (exampleTwoStrategy 0 x : ℝ) = 1 / 2 := by simp [exampleTwoStrategy_def]
@[simp, grind =] lemma exampleTwoStrategy_one_false (x : Fin 1 → Bool) (hx : x 0 = false) :
    (exampleTwoStrategy 1 x : ℝ) = 1 - 1 / Real.sqrt 2 := by simp [exampleTwoStrategy_def, hx]
@[simp, grind =] lemma exampleTwoStrategy_one_true (x : Fin 1 → Bool) (hx : x 0 = true) :
    (exampleTwoStrategy 1 x : ℝ) = 1 / Real.sqrt 2 := by simp [exampleTwoStrategy_def, hx]
private lemma exampleTwoStrategy_Ioo (t : Fin 2) (p : Fin t.1 → Bool) :
    (exampleTwoStrategy t p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsq
  rw [exampleTwoStrategy_def]; dsimp only; split_ifs
  · norm_num
  · exact ⟨by positivity, hlt1⟩
  · exact ⟨sub_pos.mpr hlt1, sub_lt_self _ (by positivity)⟩
private lemma strategy_zero_two_eq (r : BinarySkeletonStrategy 2) (t : Fin 2) (ht : t.1 = 0)
    (p : Fin t.1 → Bool) : r t p = r 0 Fin.elim0 := by
  rcases t with ⟨t, hlt⟩; subst ht; rw [Subsingleton.elim p Fin.elim0]; rfl
private lemma strategy_one_two_eq (r : BinarySkeletonStrategy 2) (t : Fin 2) (ht : t.1 = 1)
    (b : Bool) (p : Fin t.1 → Bool) (hp : p ⟨0, ht ▸ Nat.zero_lt_one⟩ = b) :
    r t p = r 1 (fun _ ↦ b) := by
  rcases t with ⟨t, hlt⟩; dsimp only at ht; revert p hp; subst ht; intro p hp
  rw [show p = fun _ ↦ b from funext fun i ↦ by fin_cases i; exact hp]; rfl

/-- On every length-2 binary sequence, `exampleTwoStrategy` incurs `lastBetLoss` equal to
`ENNReal.ofReal (2 + Real.sqrt 2)`. -/
theorem lastBetLoss_exampleTwoStrategy (x : Fin 2 → Bool) :
    lastBetLoss (by decide) exampleTwoStrategy x = ENNReal.ofReal (2 + Real.sqrt 2) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_sub : 1 / (1 - 1 / Real.sqrt 2) = 2 + Real.sqrt 2 := by
    have h1 : Real.sqrt 2 - 1 ≠ 0 := by nlinarith
    rw [show 1 - 1 / Real.sqrt 2 = (Real.sqrt 2 - 1) / Real.sqrt 2 by field_simp, one_div_div]
    field_simp; nlinarith [hsq2]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · rw [lastBetLoss_of_false (by decide) _ (by simpa using hx1), binarySkeletonAccumZero_eq_ofReal
      _ _ (fun t _ ↦ (exampleTwoStrategy_Ioo t _).2), realAccumZero, Fin.sum_univ_two,
      strategy_zero_two_eq exampleTwoStrategy 0 rfl,
      strategy_one_two_eq exampleTwoStrategy 1 rfl false _ hx0, exampleTwoStrategy_zero,
      exampleTwoStrategy_one_false _ rfl]
    congr 1; simp only [hx0, hx1, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
    field_simp; nlinarith [hsq2]
  · rw [lastBetLoss_of_true (by decide) _ (by simpa using hx1), binarySkeletonAccumOne_eq_ofReal
      _ _ (fun t _ ↦ (exampleTwoStrategy_Ioo t _).1), realAccumOne, Fin.sum_univ_two,
      strategy_one_two_eq exampleTwoStrategy 1 rfl false _ hx0, exampleTwoStrategy_one_false _ rfl]
    congr 1; simp only [hx0, hx1, Bool.false_eq_true, ↓reduceIte, zero_add]; exact hinv_sub
  · rw [lastBetLoss_of_false (by decide) _ (by simpa using hx1), binarySkeletonAccumZero_eq_ofReal
      _ _ (fun t _ ↦ (exampleTwoStrategy_Ioo t _).2), realAccumZero, Fin.sum_univ_two,
      strategy_one_two_eq exampleTwoStrategy 1 rfl true _ hx0, exampleTwoStrategy_one_true _ rfl]
    congr 1; simp only [hx0, hx1, ↓reduceIte, Bool.false_eq_true, zero_add]; exact hinv_sub
  · rw [lastBetLoss_of_true (by decide) _ (by simpa using hx1), binarySkeletonAccumOne_eq_ofReal
      _ _ (fun t _ ↦ (exampleTwoStrategy_Ioo t _).1), realAccumOne, Fin.sum_univ_two,
      strategy_zero_two_eq exampleTwoStrategy 0 rfl,
      strategy_one_two_eq exampleTwoStrategy 1 rfl true _ hx0, exampleTwoStrategy_zero,
      exampleTwoStrategy_one_true _ rfl]
    congr 1; simp only [hx0, hx1, ↓reduceIte]; field_simp

/-- `exampleTwoStrategy` equalizes `lastBetLoss` across all length-2 decisive sequences. -/
theorem isEqualizing_exampleTwoStrategy : IsEqualizing (by decide) exampleTwoStrategy :=
  fun x y ↦ by rw [lastBetLoss_exampleTwoStrategy x, lastBetLoss_exampleTwoStrategy y]
lemma binarySkeletonStrategyLoss_exampleTwoStrategy :
    binarySkeletonStrategyLoss exampleTwoStrategy = ENNReal.ofReal (2 + Real.sqrt 2) := by
  rw [sup_binarySkeletonGameLoss_eq_sup_lastBetLoss (by decide)]
  simp_rw [lastBetLoss_exampleTwoStrategy]; exact ciSup_const

/-- `exampleTwoStrategy` is the unique equalizing binary skeleton strategy for `T = 2`. -/
theorem exampleTwoStrategy_unique_equalizing (r : BinarySkeletonStrategy 2)
    (hr : IsEqualizing (by decide) r) : r = exampleTwoStrategy := by
  obtain ⟨hrIoo, _⟩ := isEqualizing_mem_Ioo (by decide) hr
  let a := (r ⟨0, by decide⟩ Fin.elim0 : ℝ); let b := (r ⟨1, by decide⟩ (fun _ ↦ false) : ℝ)
  let c := (r ⟨1, by decide⟩ (fun _ ↦ true) : ℝ)
  have ha := hrIoo ⟨0, by decide⟩ Fin.elim0; have hb := hrIoo ⟨1, by decide⟩ (fun _ ↦ false)
  have hc := hrIoo ⟨1, by decide⟩ (fun _ ↦ true)
  let x00 : Fin 2 → Bool := fun _ ↦ false; let x01 : Fin 2 → Bool := fun i ↦ decide (i ≠ 0)
  let x10 : Fin 2 → Bool := fun i ↦ decide (i = 0); let x11 : Fin 2 → Bool := fun _ ↦ true
  have h00 : lastBetLoss (by decide) r x00 = ENNReal.ofReal (1 / (1 - a) + 1 / (1 - b)) := by
    rw [lastBetLoss_of_false (by decide) _ rfl,
      binarySkeletonAccumZero_eq_ofReal _ _ (fun t _ ↦ (hrIoo t _).2), realAccumZero,
      Fin.sum_univ_two, strategy_zero_two_eq r 0 rfl, strategy_one_two_eq r 1 rfl false _ rfl]
    simp [x00, a, b]
  have h01 : lastBetLoss (by decide) r x01 = ENNReal.ofReal (1 / b) := by
    rw [lastBetLoss_of_true (by decide) _ rfl,
      binarySkeletonAccumOne_eq_ofReal _ _ (fun t _ ↦ (hrIoo t _).1), realAccumOne,
      Fin.sum_univ_two, strategy_one_two_eq r 1 rfl false _ (by decide)]; congr 1; simp [x01, b]
  have h10 : lastBetLoss (by decide) r x10 = ENNReal.ofReal (1 / (1 - c)) := by
    rw [lastBetLoss_of_false (by decide) _ rfl,
      binarySkeletonAccumZero_eq_ofReal _ _ (fun t _ ↦ (hrIoo t _).2), realAccumZero,
      Fin.sum_univ_two, strategy_one_two_eq r 1 rfl true _ (by decide)]; congr 1; simp [x10, c]
  have h11 : lastBetLoss (by decide) r x11 = ENNReal.ofReal (1 / a + 1 / c) := by
    rw [lastBetLoss_of_true (by decide) _ rfl,
      binarySkeletonAccumOne_eq_ofReal _ _ (fun t _ ↦ (hrIoo t _).1), realAccumOne,
      Fin.sum_univ_two, strategy_zero_two_eq r 0 rfl, strategy_one_two_eq r 1 rfl true _ rfl]
    simp [x11, a, c]
  have hbc : c = 1 - b := by
    have heq : 1 / b = 1 / (1 - c) := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg zero_le_one hb.1.le)
      (div_nonneg zero_le_one (sub_pos.mpr hc.2).le)).mp (h01 ▸ h10 ▸ hr x01 x10)
    have h1 : b = 1 - c := by simpa only [one_div, inv_inv] using congrArg Inv.inv heq
    linarith
  have ha_eq : a = 1 / 2 := by
    have heq : 1 / (1 - a) + 1 / (1 - b) = 1 / a + 1 / c := (ENNReal.ofReal_eq_ofReal_iff
      (add_nonneg (div_nonneg zero_le_one (sub_pos.mpr ha.2).le)
        (div_nonneg zero_le_one (sub_pos.mpr hb.2).le))
      (add_nonneg (div_nonneg zero_le_one ha.1.le) (div_nonneg zero_le_one hc.1.le))).mp
      (h00 ▸ h11 ▸ hr x00 x11)
    have hfrac : 1 / (1 - a) = 1 / a := by rw [show 1 - b = c by linarith] at heq; linarith
    have h1 : 1 - a = a := by simpa only [one_div, inv_inv] using congrArg Inv.inv hfrac
    linarith
  have hb_eq : b = 1 - 1 / Real.sqrt 2 := by
    have heq : 1 / (1 - a) + 1 / (1 - b) = 1 / b := (ENNReal.ofReal_eq_ofReal_iff
      (add_nonneg (div_nonneg zero_le_one (sub_pos.mpr ha.2).le)
        (div_nonneg zero_le_one (sub_pos.mpr hb.2).le))
      (div_nonneg zero_le_one hb.1.le)).mp (h00 ▸ h01 ▸ hr x00 x01)
    rw [ha_eq] at heq; have hb0 : b ≠ 0 := hb.1.ne'; have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
    have hsq_eq : (1 - b) ^ 2 = 1 / 2 := by field_simp at heq; nlinarith
    have hsq_inv : (1 - b) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [hsq_eq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hprod : ((1 - b) - 1 / Real.sqrt 2) * ((1 - b) + 1 / Real.sqrt 2) = 0 := by linarith
    have hpos : 0 < (1 - b) + 1 / Real.sqrt 2 := by
      have h1b : 0 < 1 - b := sub_pos.mpr hb.2; positivity
    rcases mul_eq_zero.mp hprod with hm | hp <;> linarith
  have hc_eq : c = 1 / Real.sqrt 2 := by linarith
  funext t; refine Fin.cases ?_ (fun j ↦ ?_) t
  · funext p; rw [strategy_zero_two_eq r 0 rfl p, strategy_zero_two_eq exampleTwoStrategy 0 rfl p]
    exact Subtype.ext (by rw [exampleTwoStrategy_zero]; exact ha_eq)
  · rw [Fin.eq_zero j]; funext p; let p1 : Fin 1 → Bool := p; change r 1 p = exampleTwoStrategy 1 p
    cases hp0 : p1 0
    · rw [strategy_one_two_eq r 1 rfl false p hp0,
        strategy_one_two_eq exampleTwoStrategy 1 rfl false p hp0]
      exact Subtype.ext (by rw [exampleTwoStrategy_one_false _ rfl]; exact hb_eq)
    · rw [strategy_one_two_eq r 1 rfl true p hp0,
        strategy_one_two_eq exampleTwoStrategy 1 rfl true p hp0]
      exact Subtype.ext (by rw [exampleTwoStrategy_one_true _ rfl]; exact hc_eq)

end ExampleTwo
section EqualizingOptimality
private def chainPref {T i : ℕ} (bPref : Fin i → Bool) (t : Fin T) :
    Fin t.1 → Bool := fun s ↦ if h : s.1 < i then bPref ⟨s.1, h⟩ else true
private lemma inv_sub_diff_le {a ε m : ℝ} (hm : 0 < m) (hma : m ≤ a) (hε : 0 < ε)
    (hεm : ε ≤ m / 2) : 1 / (a - ε) - 1 / a ≤ 2 * ε / m ^ 2 := by
  have ha0 : a ≠ 0 := by linarith
  have h1 : 0 < a - ε := by linarith
  rw [show 1 / (a - ε) - 1 / a = ε / ((a - ε) * a) by field_simp; ring]
  calc ε / ((a - ε) * a) ≤ ε / ((m / 2) * m) := by gcongr; linarith
    _ = 2 * ε / m ^ 2 := by field_simp
section PerturbStrat
variable {T i : ℕ} (r : BinarySkeletonStrategy T) (bPref : Fin i → Bool)
  (r0New : Set.Icc (0 : ℝ) 1) (rChain : (t : Fin T) → i < t.1 → Set.Icc (0 : ℝ) 1)
private def perturbStrat : BinarySkeletonStrategy T :=
  fun t p ↦
    let _ := @Classical.propDecidable
    if t.1 = i ∧ ∀ (s : Fin i) (hs : s.1 < t.1), p ⟨s.1, hs⟩ = bPref s then r0New
    else if hc : i < t.1 ∧ p = chainPref bPref t then rChain t hc.1 else r t p
private lemma perturbStrat_mem_Ioo
    (hrIoo : ∀ (t : Fin T) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo 0 1)
    (hr0 : (r0New : ℝ) ∈ Set.Ioo 0 1)
    (hchain : ∀ t h, (rChain t h : ℝ) ∈ Set.Ioo 0 1) (t : Fin T) (p : Fin t.1 → Bool) :
    (perturbStrat r bPref r0New rChain t p : ℝ) ∈ Set.Ioo 0 1 := by classical
  dsimp [perturbStrat]; split_ifs with h1 h2
  · exact hr0
  · exact hchain t h2.1
  · exact hrIoo t p
private lemma perturbStrat_root (hiT : i + 1 ≤ T) :
    perturbStrat r bPref r0New rChain ⟨i, hiT⟩ bPref = r0New := by classical
  dsimp [perturbStrat]; simp
private lemma perturbStrat_chain (t : Fin T) (h : i < t.1) :
    perturbStrat r bPref r0New rChain t (chainPref bPref t) = rChain t h := by classical
  dsimp [perturbStrat]; split_ifs
  · omega
  · rfl
  · rename_i _ h2; exact absurd ⟨h, rfl⟩ h2
private lemma perturbStrat_eq_of_not {t : Fin T} {p : Fin t.1 → Bool}
    (h1 : ¬ (t.1 = i ∧ ∀ (s : Fin i) (hs : s.1 < t.1), p ⟨s.1, hs⟩ = bPref s))
    (h2 : ¬ (i < t.1 ∧ p = chainPref bPref t)) :
    perturbStrat r bPref r0New rChain t p = r t p := by
  classical
  dsimp [perturbStrat]; split_ifs; rfl
private lemma perturbStrat_eq_of_ne_pref (hiT : i + 1 ≤ T) (x : Fin T → Bool)
    (hx : takeSeq (Nat.le_of_succ_le hiT) x ≠ bPref) (t : Fin T) :
    perturbStrat r bPref r0New rChain t (seqPrefix x t) = r t (seqPrefix x t) := by
  rcases lt_trichotomy t.1 i with hlt | heq | hgt
  · exact perturbStrat_eq_of_not r bPref r0New rChain (fun h ↦ by omega)
      (fun h ↦ (Nat.not_lt.mpr hlt.le) h.1)
  · refine perturbStrat_eq_of_not r bPref r0New rChain (fun ⟨_, hs⟩ ↦ hx (funext fun s ↦ ?_))
      (fun h ↦ by have := h.1; omega)
    exact (congrArg x (Fin.ext rfl)).trans (hs s (heq ▸ s.2))
  · refine perturbStrat_eq_of_not r bPref r0New rChain (fun ⟨h, _⟩ ↦ by omega)
      (fun ⟨_, hp⟩ ↦ hx (funext fun s ↦ ?_))
    have hev := congrFun hp ⟨s.1, s.2.trans hgt⟩
    simp only [seqPrefix_apply, chainPref, s.2, ↓reduceDIte] at hev
    exact (congrArg x (Fin.ext rfl)).trans hev
private lemma perturbStrat_eq_of_gt_false (hiT : i + 1 ≤ T) (x : Fin T → Bool)
    (hxt0 : x ⟨i, hiT⟩ = false) (t : Fin T) (hgt : i < t.1) :
    perturbStrat r bPref r0New rChain t (seqPrefix x t) = r t (seqPrefix x t) := by
  refine perturbStrat_eq_of_not r bPref r0New rChain (fun ⟨h, _⟩ ↦ by omega) (fun ⟨_, hp⟩ ↦ ?_)
  have hev := congrFun hp ⟨i, hgt⟩
  simp only [seqPrefix_apply, chainPref, lt_irrefl, ↓reduceDIte] at hev
  change x ⟨i, hiT⟩ = true at hev; rw [hxt0] at hev; exact Bool.noConfusion hev
end PerturbStrat
private lemma perturb_step_true_false_false {T i : ℕ} (hT : 0 < T) {M : ℝ≥0∞}
    {r : BinarySkeletonStrategy T}
    (hrIoo : ∀ (t : Fin T) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo 0 1)
    (hiT : i + 1 ≤ T) {bPref : Fin i → Bool} {r0New : Set.Icc (0 : ℝ) 1}
    {rChain : (t : Fin T) → i < t.1 → Set.Icc (0 : ℝ) 1}
    (hr'Ioo : ∀ (t : Fin T) (p : Fin t.1 → Bool),
      (perturbStrat r bPref r0New rChain t p : ℝ) ∈ Set.Ioo 0 1) (hMtop : M < ⊤)
    {gap3 : ℝ} (hinc_root : 1 / (1 - (r0New : ℝ)) - 1 / (1 - (r ⟨i, hiT⟩ bPref : ℝ)) ≤ gap3 / 2)
    {x : Fin T → Bool} (hgap_le : gap3 ≤ M.toReal - (lastBetLoss hT r x).toReal)
    (hltM : lastBetLoss hT r x < M) (hpref : seqPrefix x ⟨i, hiT⟩ = bPref)
    (hxt0 : x ⟨i, hiT⟩ = false) (hlast : x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = false) :
    lastBetLoss hT (perturbStrat r bPref r0New rChain) x < M := by
  let r' := perturbStrat r bPref r0New rChain
  have hzero : lastBetLoss hT r x = ENNReal.ofReal (realAccumZero r x) :=
    (lastBetLoss_of_false hT r hlast).trans
      (binarySkeletonAccumZero_eq_ofReal r x fun t _ ↦ (hrIoo t _).2)
  have hzero' : lastBetLoss hT r' x = ENNReal.ofReal (realAccumZero r' x) :=
    (lastBetLoss_of_false hT r' hlast).trans
      (binarySkeletonAccumZero_eq_ofReal r' x fun t _ ↦ (hr'Ioo t _).2)
  have hdiff : realAccumZero r' x - realAccumZero r x ≤ gap3 / 2 := by
    rw [realAccumZero, realAccumZero, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨i, hiT⟩]
    · simp only [hxt0, Bool.false_eq_true, ↓reduceIte, hpref]
      dsimp only [r']; rw [perturbStrat_root r bPref r0New rChain hiT]; exact hinc_root
    · intro t _ htne; dsimp only [r']
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with hlt | hgt
      · have hlt' : t.1 < i := hlt
        rw [perturbStrat_eq_of_not r bPref r0New rChain (fun h ↦ by omega)
          (fun h ↦ (Nat.not_lt.mpr hlt'.le) h.1), sub_self]
      · rw [perturbStrat_eq_of_gt_false r bPref r0New rChain hiT x hxt0 t hgt, sub_self]
    · simp
  have hlt_toReal := (ENNReal.toReal_lt_toReal (hzero ▸ ENNReal.ofReal_ne_top) hMtop.ne).mpr hltM
  have htoReal : (lastBetLoss hT r' x).toReal < M.toReal := by
    rw [hzero', ENNReal.toReal_ofReal (realAccumZero_nonneg r' x (fun t _ ↦ (hr'Ioo t _).2))]
    have h1 : (lastBetLoss hT r x).toReal = realAccumZero r x := by
      rw [hzero, ENNReal.toReal_ofReal (realAccumZero_nonneg r x (fun t _ ↦ (hrIoo t _).2))]
    linarith
  exact (ENNReal.toReal_lt_toReal (hzero' ▸ ENNReal.ofReal_ne_top) hMtop.ne).mp htoReal
private lemma perturb_step_true_true_false {T i : ℕ} (hT : 0 < T) {M : ℝ≥0∞}
    {r : BinarySkeletonStrategy T}
    (hrIoo : ∀ (t : Fin T) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo 0 1)
    (hiT : i + 1 ≤ T) {bPref : Fin i → Bool} {r0New : Set.Icc (0 : ℝ) 1}
    {rChain : (t : Fin T) → i < t.1 → Set.Icc (0 : ℝ) 1}
    (hr'Ioo : ∀ (t : Fin T) (p : Fin t.1 → Bool),
      (perturbStrat r bPref r0New rChain t p : ℝ) ∈ Set.Ioo 0 1)
    (hchain_lt : ∀ t (h : i < t.1), (rChain t h : ℝ) < (r t (chainPref bPref t) : ℝ))
    {x : Fin T → Bool} (hx : takeSeq (Nat.le_of_succ_le hiT) x = bPref)
    (heqM : lastBetLoss hT r x = M) (hxt0 : x ⟨i, hiT⟩ = true)
    (hlast : x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = false) :
    lastBetLoss hT (perturbStrat r bPref r0New rChain) x < M := by
  let r' := perturbStrat r bPref r0New rChain
  let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  have hne_t0 : (⟨i, hiT⟩ : Fin T) ≠ lastIdx := fun h ↦ by
    have h1 := congrArg x h; change x ⟨i, hiT⟩ = x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ at h1
    rw [hxt0, hlast] at h1; exact Bool.noConfusion h1
  let Sfalse := Finset.univ.filter fun t : Fin T ↦ i < t.1 ∧ x t = false
  have hSf_ne : Sfalse.Nonempty := ⟨lastIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (Nat.le_pred_of_lt hiT) (Fin.val_ne_of_ne hne_t0), hlast⟩⟩
  let tStar := Sfalse.min' hSf_ne
  have htStar_gt : i < tStar.1 := (Finset.mem_filter.mp (Finset.min'_mem Sfalse hSf_ne)).2.1
  have htStar_false : x tStar = false := (Finset.mem_filter.mp (Finset.min'_mem Sfalse hSf_ne)).2.2
  have hmin_true : ∀ (s : Fin T), i ≤ s.1 → s.1 < tStar.1 → x s = true := fun s his hs_lt ↦ by
    rcases his.eq_or_lt with heq | hgt
    · exact (Fin.ext heq.symm : s = ⟨i, hiT⟩) ▸ hxt0
    · by_contra hne; exact (not_lt.mpr (Finset.min'_le Sfalse s (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hgt, Bool.eq_false_iff.mpr hne⟩))) hs_lt
  have hpref_tStar : seqPrefix x tStar = chainPref bPref tStar := by
    ext s; by_cases hsi : s.1 < i
    · simp only [chainPref, hsi, ↓reduceDIte, seqPrefix_apply]
      simpa [takeSeq_apply] using congrFun hx ⟨s.1, hsi⟩
    · simp only [chainPref, hsi, ↓reduceDIte, seqPrefix_apply]
      exact hmin_true ⟨s.1, s.2.trans tStar.2⟩ (Nat.not_lt.mp hsi) s.2
  have hsum_lt : realAccumZero r' x < realAccumZero r x := by
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨tStar, Finset.mem_univ tStar, ?_⟩
    · rcases lt_trichotomy t.1 tStar.1 with hlt | heq | hgt
      · rcases lt_trichotomy t.1 i with hti | hti | hti
        · dsimp only [r']; rw [perturbStrat_eq_of_not r bPref r0New rChain (fun h ↦ by omega)
            (fun h ↦ (Nat.not_lt.mpr hti.le) h.1)]
        · rw [(Fin.ext hti : t = ⟨i, hiT⟩), hxt0]; simp
        · rw [hmin_true t hti.le hlt]; simp
      · rw [(Fin.ext heq : t = tStar), htStar_false, hpref_tStar]
        dsimp only [r']; rw [perturbStrat_chain r bPref r0New rChain tStar htStar_gt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (one_div_lt_one_div_of_lt (sub_pos.mpr (hrIoo tStar _).2)
          (sub_lt_sub_left (hchain_lt tStar htStar_gt) 1)).le
      · have hgt_i : i < t.1 := htStar_gt.trans hgt; dsimp only [r']
        rw [perturbStrat_eq_of_not r bPref r0New rChain (fun ⟨h, _⟩ ↦ by omega) (fun ⟨_, hp⟩ ↦ by
          have hev := congrFun hp ⟨tStar.1, hgt⟩
          simp only [seqPrefix_apply, chainPref, Nat.not_lt.mpr htStar_gt.le, ↓reduceDIte] at hev
          change x tStar = true at hev; rw [htStar_false] at hev; exact Bool.noConfusion hev)]
    · rw [htStar_false, hpref_tStar]
      dsimp only [r']; rw [perturbStrat_chain r bPref r0New rChain tStar htStar_gt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact one_div_lt_one_div_of_lt (sub_pos.mpr (hrIoo tStar _).2)
        (sub_lt_sub_left (hchain_lt tStar htStar_gt) 1)
  rw [← heqM, lastBetLoss_of_false hT r' hlast, lastBetLoss_of_false hT r hlast,
    binarySkeletonAccumZero_eq_ofReal r' x fun t _ ↦ (hr'Ioo t _).2,
    binarySkeletonAccumZero_eq_ofReal r x fun t _ ↦ (hrIoo t _).2]
  exact (ENNReal.ofReal_lt_ofReal_iff
    ((realAccumZero_nonneg r' x fun t _ ↦ (hr'Ioo t _).2).trans_lt hsum_lt)).mpr hsum_lt
private lemma perturb_step_true_true_true {T i : ℕ} (hT : 0 < T) {M : ℝ≥0∞}
    {r : BinarySkeletonStrategy T}
    (hrIoo : ∀ (t : Fin T) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo 0 1)
    (hiT : i + 1 ≤ T) {bPref : Fin i → Bool} {r0New : Set.Icc (0 : ℝ) 1}
    {rChain : (t : Fin T) → i < t.1 → Set.Icc (0 : ℝ) 1}
    (hr'Ioo : ∀ (t : Fin T) (p : Fin t.1 → Bool),
      (perturbStrat r bPref r0New rChain t p : ℝ) ∈ Set.Ioo 0 1)
    (hMtop : M < ⊤)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_eq : 1 / (r ⟨i, hiT⟩ bPref : ℝ) - 1 / (r0New : ℝ) = Δ)
    (hinc_chain : ∀ t (h : i < t.1),
      1 / (rChain t h : ℝ) - 1 / (r t (chainPref bPref t) : ℝ) ≤ Δ / (2 * (T : ℝ)))
    {x : Fin T → Bool} (heqM : lastBetLoss hT r x = M) (hpref : seqPrefix x ⟨i, hiT⟩ = bPref)
    (hxt0 : x ⟨i, hiT⟩ = true) (hlast : x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = true) :
    lastBetLoss hT (perturbStrat r bPref r0New rChain) x < M := by
  let r' := perturbStrat r bPref r0New rChain; let t0 : Fin T := ⟨i, hiT⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hterm_le : ∀ t : Fin T, t ≠ t0 →
      (if x t then 1 / (r' t (seqPrefix x t) : ℝ) else 0) -
        (if x t then 1 / (r t (seqPrefix x t) : ℝ) else 0) ≤ Δ / (2 * (T : ℝ)) := by
    intro t htne; by_cases hlt : t.1 < i
    · dsimp only [r']; rw [perturbStrat_eq_of_not r bPref r0New rChain (fun h ↦ by omega)
        (fun h ↦ (Nat.not_lt.mpr hlt.le) h.1), sub_self]; positivity
    · have hgt : i < t.1 := lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne htne).symm
      by_cases hchain : i < t.1 ∧ seqPrefix x t = chainPref bPref t
      · obtain ⟨hgt', hp⟩ := hchain; rw [hp]
        dsimp only [r']; rw [perturbStrat_chain r bPref r0New rChain t hgt']
        cases x t
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_self]; positivity
        · simp only [↓reduceIte]; exact hinc_chain t hgt'
      · dsimp only [r']
        rw [perturbStrat_eq_of_not r bPref r0New rChain (fun ⟨h, _⟩ ↦ by omega) hchain, sub_self]
        positivity
  have hdiff_le : realAccumOne r' x - realAccumOne r x ≤ -(Δ / 2) := by
    rw [realAccumOne, realAccumOne, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    have ht0_diff : (if x t0 then 1 / (r' t0 (seqPrefix x t0) : ℝ) else 0) -
        (if x t0 then 1 / (r t0 (seqPrefix x t0) : ℝ) else 0) = -Δ := by
      dsimp only [r', t0]; simp only [hxt0, ↓reduceIte, hpref, perturbStrat_root]; linarith
    have hrest_le : ∑ t ∈ Finset.univ.erase t0,
        ((if x t then 1 / (r' t (seqPrefix x t) : ℝ) else 0) -
          (if x t then 1 / (r t (seqPrefix x t) : ℝ) else 0)) ≤ Δ / 2 := by
      refine (Finset.sum_le_sum fun t ht ↦ hterm_le t (Finset.ne_of_mem_erase ht)).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcard : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      calc ((T - 1 : ℕ) : ℝ) * (Δ / (2 * (T : ℝ))) ≤ (T : ℝ) * (Δ / (2 * (T : ℝ))) := by gcongr
        _ = Δ / 2 := by field_simp
    linarith
  have hone : lastBetLoss hT r x = ENNReal.ofReal (realAccumOne r x) :=
    (lastBetLoss_of_true hT r hlast).trans
      (binarySkeletonAccumOne_eq_ofReal r x fun t _ ↦ (hrIoo t _).1)
  have hone' : lastBetLoss hT r' x = ENNReal.ofReal (realAccumOne r' x) :=
    (lastBetLoss_of_true hT r' hlast).trans
      (binarySkeletonAccumOne_eq_ofReal r' x fun t _ ↦ (hr'Ioo t _).1)
  have htoReal : (lastBetLoss hT r' x).toReal < M.toReal := by
    rw [hone', ENNReal.toReal_ofReal (realAccumOne_nonneg r' x (fun t _ ↦ (hr'Ioo t _).1)),
      ← heqM, hone, ENNReal.toReal_ofReal (realAccumOne_nonneg r x (fun t _ ↦ (hrIoo t _).1))]
    linarith
  exact (ENNReal.toReal_lt_toReal (hone' ▸ ENNReal.ofReal_ne_top) hMtop.ne).mp htoReal
private lemma perturb_step_true {T : ℕ} (hT : 0 < T) {M : ℝ≥0∞} (hMtop : M < ⊤)
    {r : BinarySkeletonStrategy T} (hle : ∀ x : Fin T → Bool, lastBetLoss hT r x ≤ M)
    {i : ℕ} (hiT : i + 1 ≤ T) (bPref : Fin i → Bool)
    (hall : ∀ x : Fin T → Bool, takeSeq hiT x = Fin.snoc bPref true → lastBetLoss hT r x = M)
    (hsib : ∀ x : Fin T → Bool, takeSeq hiT x = Fin.snoc bPref false → lastBetLoss hT r x < M) :
    ∃ r' : BinarySkeletonStrategy T,
      (∀ x : Fin T → Bool, takeSeq (Nat.le_of_succ_le hiT) x ≠ bPref →
        lastBetLoss hT r' x = lastBetLoss hT r x) ∧
      (∀ x : Fin T → Bool, takeSeq (Nat.le_of_succ_le hiT) x = bPref →
        lastBetLoss hT r' x < M) := by
  classical
  have hrlt : ∀ x : Fin T → Bool, lastBetLoss hT r x < ⊤ := fun x ↦ (hle x).trans_lt hMtop
  have hrIoo := mem_Ioo_of_lastBetLoss_lt_top hT hrlt
  let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  let t0 : Fin T := ⟨i, hiT⟩; let r0 : ℝ := (r t0 bPref : ℝ); have hr0 := hrIoo t0 bPref
  let S3 := Finset.univ.filter fun x : Fin T → Bool ↦
    takeSeq hiT x = Fin.snoc bPref false ∧ x lastIdx = false
  have hS3_ne : S3.Nonempty := by
    refine ⟨extendConst (Fin.snoc bPref false) false, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, takeSeq_extendConst hiT (Fin.snoc bPref false) false, ?_⟩⟩
    by_cases hlast : lastIdx.1 < i + 1
    · have hnot : ¬ lastIdx.1 < i := by dsimp [lastIdx] at hlast ⊢; omega
      simp [extendConst, hlast, Fin.snoc, hnot]
    · exact extendConst_of_ge (Fin.snoc bPref false) false (Nat.not_lt.mp hlast)
  let gap3 : ℝ := S3.inf' hS3_ne fun x ↦ M.toReal - (lastBetLoss hT r x).toReal
  have hgap3_pos : 0 < gap3 := (Finset.lt_inf'_iff hS3_ne).mpr fun x hx ↦ sub_pos.mpr
    ((ENNReal.toReal_lt_toReal (hrlt x).ne hMtop.ne).mpr (hsib x (Finset.mem_filter.mp hx).2.1))
  let δ : ℝ := min ((1 - r0) / 2) (gap3 * (1 - r0) ^ 2 / 4)
  have h1r0 : 0 < 1 - r0 := sub_pos.mpr hr0.2
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hr0_δ : r0 + δ ∈ Set.Ioo 0 1 := ⟨by linarith [hr0.1],
    by linarith [min_le_left ((1 - r0) / 2) (gap3 * (1 - r0) ^ 2 / 4)]⟩
  have hinc_root : 1 / (1 - (r0 + δ)) - 1 / (1 - r0) ≤ gap3 / 2 := by
    rw [show 1 - (r0 + δ) = (1 - r0) - δ by ring]
    refine (inv_sub_diff_le h1r0 le_rfl hδ_pos (min_le_left _ _)).trans ?_
    calc 2 * δ / (1 - r0) ^ 2 ≤ 2 * (gap3 * (1 - r0) ^ 2 / 4) / (1 - r0) ^ 2 := by
          gcongr; exact min_le_right _ _
      _ = gap3 / 2 := by field_simp; ring
  let Δ : ℝ := 1 / r0 - 1 / (r0 + δ)
  have hΔ_pos : 0 < Δ := sub_pos.mpr (one_div_lt_one_div_of_lt hr0.1 (by linarith))
  let fMin : Fin T → ℝ := fun u ↦ if i < u.1 then (r u (chainPref bPref u) : ℝ) else 1
  let mMin : ℝ := Finset.univ.inf' ⟨t0, Finset.mem_univ t0⟩ fMin
  have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff _).mpr fun u _ ↦ by
    dsimp [fMin]; split_ifs with h <;> [exact (hrIoo u (chainPref bPref u)).1; exact zero_lt_one]
  have hmMin_le : ∀ (u : Fin T), i < u.1 → mMin ≤ (r u (chainPref bPref u) : ℝ) :=
    fun u hu ↦ by simpa [mMin, fMin, hu] using Finset.inf'_le fMin (Finset.mem_univ u)
  let ε : ℝ := min (mMin / 2) (Δ * mMin ^ 2 / (4 * (T : ℝ)))
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hchain_Ioo : ∀ (t : Fin T), i < t.1 →
      (r t (chainPref bPref t) : ℝ) - ε ∈ Set.Ioo 0 1 := fun t h ↦
    ⟨by linarith [hmMin_le t h, min_le_left (mMin / 2) (Δ * mMin ^ 2 / (4 * (T : ℝ)))],
      by linarith [(hrIoo t (chainPref bPref t)).2]⟩
  have hinc_chain : ∀ (t : Fin T), i < t.1 → 1 / ((r t (chainPref bPref t) : ℝ) - ε) -
      1 / (r t (chainPref bPref t) : ℝ) ≤ Δ / (2 * (T : ℝ)) := fun t h ↦ by
    refine (inv_sub_diff_le hmMin_pos (hmMin_le t h) hε_pos (min_le_left _ _)).trans ?_
    calc 2 * ε / mMin ^ 2 ≤ 2 * (Δ * mMin ^ 2 / (4 * (T : ℝ))) / mMin ^ 2 := by
          gcongr; exact min_le_right _ _
      _ = Δ / (2 * (T : ℝ)) := by field_simp; ring
  let r0New : Set.Icc (0 : ℝ) 1 := ⟨r0 + δ, hr0_δ.1.le, hr0_δ.2.le⟩
  let rChain : (t : Fin T) → i < t.1 → Set.Icc (0 : ℝ) 1 := fun t h ↦
    ⟨(r t (chainPref bPref t) : ℝ) - ε, (hchain_Ioo t h).1.le, (hchain_Ioo t h).2.le⟩
  let r' := perturbStrat r bPref r0New rChain
  have hr'Ioo := perturbStrat_mem_Ioo r bPref r0New rChain hrIoo hr0_δ hchain_Ioo
  refine ⟨r', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [lastBetLoss_def, lastBetLoss_def, binarySkeletonAccumZero_def, binarySkeletonAccumZero_def,
      binarySkeletonAccumOne_def, binarySkeletonAccumOne_def]
    dsimp only [r']; simp_rw [perturbStrat_eq_of_ne_pref r bPref r0New rChain hiT x hx]
  · have hsnoc : takeSeq hiT x = Fin.snoc bPref (x t0) := by
      ext s; refine Fin.lastCases ?_ (fun j ↦ ?_) s
      · rw [takeSeq_apply, Fin.snoc_last]; exact congrArg x (Fin.ext rfl)
      · rw [takeSeq_apply, Fin.snoc_castSucc]
        exact (congrArg x (Fin.ext rfl)).trans (congrFun hx j)
    have hpref_t0 : seqPrefix x t0 = bPref := by
      ext s; exact (congrArg x (Fin.ext rfl)).trans (congrFun hx s)
    cases hxt0 : x t0
    · rw [hxt0] at hsnoc; cases hlast : x lastIdx
      · exact perturb_step_true_false_false hT hrIoo hiT hr'Ioo hMtop hinc_root
          (Finset.inf'_le (fun y ↦ M.toReal - (lastBetLoss hT r y).toReal)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnoc, hlast⟩))
          (hsib x hsnoc) hpref_t0 hxt0 hlast
      · have heq_loss : lastBetLoss hT r' x = lastBetLoss hT r x := by
          rw [lastBetLoss_of_true hT r' hlast, lastBetLoss_of_true hT r hlast,
            binarySkeletonAccumOne_def, binarySkeletonAccumOne_def]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rcases lt_trichotomy t.1 i with hlt | heq | hgt
          · dsimp only [r']; rw [perturbStrat_eq_of_not r bPref r0New rChain (fun h ↦ by omega)
              (fun h ↦ (Nat.not_lt.mpr hlt.le) h.1)]
          · rw [(Fin.ext heq : t = t0), hxt0]; simp only [Bool.false_eq_true, ↓reduceIte,
              ENNReal.zero_div]
          · dsimp only [r']; rw [perturbStrat_eq_of_gt_false r bPref r0New rChain hiT x hxt0 t hgt]
        exact heq_loss ▸ hsib x hsnoc
    · rw [hxt0] at hsnoc; cases hlast : x lastIdx
      · exact perturb_step_true_true_false hT hrIoo hiT hr'Ioo
          (fun t h ↦ by dsimp [rChain]; linarith) hx (hall x hsnoc) hxt0 hlast
      · exact perturb_step_true_true_true hT hrIoo hiT hr'Ioo hMtop hΔ_pos rfl hinc_chain
          (hall x hsnoc) hpref_t0 hxt0 hlast
private lemma takeSeq_comp_not_eq_snoc {T i : ℕ} (hiT : i + 1 ≤ T) (bPref : Fin i → Bool)
    (b : Bool) {x : Fin T → Bool} (hx : takeSeq hiT x = Fin.snoc (fun s ↦ !(bPref s)) b) :
    takeSeq hiT (fun t ↦ !(x t)) = Fin.snoc bPref (!b) := by
  ext s; refine Fin.lastCases ?_ (fun j ↦ ?_) s
  · have h := congrFun hx (Fin.last i); rw [takeSeq_apply, Fin.snoc_last] at h
    rw [takeSeq_apply, Fin.snoc_last]; simp [h]
  · have h := congrFun hx j.castSucc; rw [takeSeq_apply, Fin.snoc_castSucc] at h
    rw [takeSeq_apply, Fin.snoc_castSucc, h, Bool.not_not]
private lemma perturb_step {T : ℕ} (hT : 0 < T) {M : ℝ≥0∞} (hMtop : M < ⊤)
    {r : BinarySkeletonStrategy T} (hle : ∀ x : Fin T → Bool, lastBetLoss hT r x ≤ M)
    {i : ℕ} (hiT : i + 1 ≤ T) (bPref : Fin i → Bool) (bLast : Bool)
    (hall : ∀ x : Fin T → Bool, takeSeq hiT x = Fin.snoc bPref bLast → lastBetLoss hT r x = M)
    (hsib : ∀ x : Fin T → Bool, takeSeq hiT x = Fin.snoc bPref (!bLast) →
      lastBetLoss hT r x < M) :
    ∃ r' : BinarySkeletonStrategy T,
      (∀ x : Fin T → Bool, takeSeq (Nat.le_of_succ_le hiT) x ≠ bPref →
        lastBetLoss hT r' x = lastBetLoss hT r x) ∧
      (∀ x : Fin T → Bool, takeSeq (Nat.le_of_succ_le hiT) x = bPref →
        lastBetLoss hT r' x < M) := by
  cases bLast
  · obtain ⟨rF', hrF'_ne, hrF'_eq⟩ := perturb_step_true hT hMtop
      (fun x ↦ by rw [lastBetLoss_flipStrategy]; exact hle _) hiT (fun s ↦ !(bPref s))
      (fun x hx ↦ by
        rw [lastBetLoss_flipStrategy]; exact hall _ (takeSeq_comp_not_eq_snoc hiT bPref true hx))
      (fun x hx ↦ by
        rw [lastBetLoss_flipStrategy]; exact hsib _ (takeSeq_comp_not_eq_snoc hiT bPref false hx))
    refine ⟨flipStrategy rF', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [lastBetLoss_flipStrategy, hrF'_ne, lastBetLoss_flipStrategy]
      · simp
      · intro hbad; apply hx; ext s
        simpa [takeSeq_apply] using congrArg Bool.not (congrFun hbad s)
    · rw [lastBetLoss_flipStrategy]; refine hrF'_eq (fun t ↦ !(x t)) ?_
      ext s; exact congrArg Bool.not (congrFun hx s)
  · exact perturb_step_true hT hMtop hle hiT bPref hall hsib
private lemma exists_longest_minimal_allMax {T : ℕ} (hT : 0 < T) {M : ℝ≥0∞}
    {r : BinarySkeletonStrategy T}
    (hex_lt : ∃ x : Fin T → Bool, lastBetLoss hT r x < M)
    (hex_eq : ∃ x : Fin T → Bool, lastBetLoss hT r x = M) :
    ∃ (i : ℕ) (hiT : i + 1 ≤ T) (bPref : Fin i → Bool) (bLast : Bool),
      (∀ x : Fin T → Bool, takeSeq hiT x = Fin.snoc bPref bLast → lastBetLoss hT r x = M) ∧
      (∀ x : Fin T → Bool, takeSeq hiT x = Fin.snoc bPref (!bLast) → lastBetLoss hT r x ≠ M) := by
  classical
  let AllMax (k : ℕ) (hk : k ≤ T) (p : Fin k → Bool) : Prop :=
    ∀ x : Fin T → Bool, takeSeq hk x = p → lastBetLoss hT r x = M
  let IsMinNode (k : ℕ) (hk : k ≤ T) (p : Fin k → Bool) : Prop :=
    1 ≤ k ∧ AllMax k hk p ∧
      ¬ AllMax (k - 1) ((Nat.sub_le k 1).trans hk) (takeSeq (Nat.sub_le k 1) p)
  have hex_min_of_leaf : ∀ y : Fin T → Bool, lastBetLoss hT r y = M →
      ∃ m : Fin (T + 1), IsMinNode m.1 (Nat.lt_succ_iff.mp m.2)
        (takeSeq (Nat.lt_succ_iff.mp m.2) y) := fun y hy ↦ by
    let Ky := Finset.univ.filter fun m : Fin (T + 1) ↦
      AllMax m.1 (Nat.lt_succ_iff.mp m.2) (takeSeq (Nat.lt_succ_iff.mp m.2) y)
    have hTy : ⟨T, Nat.lt_succ_self T⟩ ∈ Ky := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun x hx ↦ by rw [takeSeq_self, takeSeq_self] at hx; rw [hx, hy]⟩
    let mMin := Ky.min' ⟨⟨T, Nat.lt_succ_self T⟩, hTy⟩
    have hmMin_all := (Finset.mem_filter.mp (Finset.min'_mem Ky ⟨⟨T, Nat.lt_succ_self T⟩, hTy⟩)).2
    have hmMin_pos : 1 ≤ mMin.1 := by
      by_contra h0; have hm0 : mMin.1 = 0 := by omega
      obtain ⟨x0, hx0⟩ := hex_lt
      exact hx0.ne (hmMin_all x0 (funext fun s ↦ False.elim (by have hs := s.2; omega)))
    have hmPrev_nmem : (⟨mMin.1 - 1, by omega⟩ : Fin (T + 1)) ∉ Ky := fun hmem ↦ by
      have hle := Finset.min'_le Ky ⟨mMin.1 - 1, by omega⟩ hmem; change mMin.1 ≤ mMin.1 - 1 at hle
      omega
    exact ⟨mMin, hmMin_pos, hmMin_all, by
      rw [takeSeq_takeSeq]
      exact fun h ↦ hmPrev_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  let S : Finset (Σ k : Fin (T + 1), (Fin k.1 → Bool)) :=
    Finset.univ.filter fun q ↦ IsMinNode q.1.1 (Nat.lt_succ_iff.mp q.1.2) q.2
  have hS_ne : S.Nonempty := by
    obtain ⟨xm, hxm⟩ := hex_eq; obtain ⟨m, hm⟩ := hex_min_of_leaf xm hxm
    exact ⟨⟨m, takeSeq (Nat.lt_succ_iff.mp m.2) xm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  obtain ⟨⟨⟨k, hk⟩, b⟩, hqMax_mem, hqMax⟩ := Finset.exists_max_image S (fun q ↦ q.1.1) hS_ne
  have hqMax_node := (Finset.mem_filter.mp hqMax_mem).2; dsimp only at hqMax
  rcases k with _ | i
  · dsimp only at hqMax_node; have h1 : 1 ≤ 0 := hqMax_node.1; omega
  · have hiT : i + 1 ≤ T := Nat.lt_succ_iff.mp hk
    let bPref : Fin i → Bool := Fin.init b; let bLast : Bool := b (Fin.last i)
    have hb_eq : Fin.snoc bPref bLast = b := Fin.snoc_init_self b
    have hnall_bPref : ¬ AllMax i (Nat.le_of_succ_le hiT) bPref := by
      simpa [show takeSeq (Nat.le_succ i) b = bPref from by ext s; rfl] using hqMax_node.2.2
    refine ⟨i, hiT, bPref, bLast, fun x hx ↦ hqMax_node.2.1 x (hb_eq ▸ hx), fun y hy hyM ↦ ?_⟩
    obtain ⟨m, hm⟩ := hex_min_of_leaf y hyM
    have hm_le : m.1 ≤ i + 1 := hqMax ⟨m, takeSeq (Nat.lt_succ_iff.mp m.2) y⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    rcases Nat.eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · have hall_sib : AllMax (i + 1) hiT (Fin.snoc bPref (!bLast)) := fun z hz ↦ by
        apply hm.2.1 z; ext s
        have hcon1 := congrFun hz (Fin.mk s.1 (Nat.lt_of_lt_of_eq s.2 hm_eq))
        have hcon2 := congrFun hy (Fin.mk s.1 (Nat.lt_of_lt_of_eq s.2 hm_eq))
        simp only [takeSeq_apply] at hcon1 hcon2
        exact (congrArg z (Fin.ext rfl)).symm.trans
          (hcon1.trans (hcon2.symm.trans (congrArg y (Fin.ext rfl))))
      apply hnall_bPref; intro z hz
      have hz_snoc : takeSeq hiT z = Fin.snoc bPref (z ⟨i, hiT⟩) := by
        ext s; refine Fin.lastCases ?_ (fun j ↦ ?_) s
        · rw [takeSeq_apply, Fin.snoc_last]; exact congrArg z (Fin.ext rfl)
        · rw [takeSeq_apply, Fin.snoc_castSucc]
          exact (congrArg z (Fin.ext rfl)).trans (congrFun hz j)
      by_cases hzi : z ⟨i, hiT⟩ = bLast
      · rw [hzi] at hz_snoc; exact hqMax_node.2.1 z (hb_eq ▸ hz_snoc)
      · have hne : z ⟨i, hiT⟩ = !bLast := by cases h1 : z ⟨i, hiT⟩ <;> cases h2 : bLast <;> simp_all
        rw [hne] at hz_snoc; exact hall_sib z hz_snoc
    · have hm_le_i : m.1 ≤ i := Nat.lt_succ_iff.mp hm_lt
      apply hnall_bPref; intro z hz; apply hm.2.1 z; ext s
      have hsi : s.1 < i := s.2.trans_le hm_le_i
      have hcon1 := congrFun hz ⟨s.1, hsi⟩
      have hcon2 := congrFun hy (Fin.castSucc ⟨s.1, hsi⟩)
      simp only [takeSeq_apply, Fin.snoc_castSucc] at hcon1 hcon2
      exact (congrArg z (Fin.ext rfl)).symm.trans
        (hcon1.trans (hcon2.symm.trans (congrArg y (Fin.ext rfl))))
private lemma exists_all_lt_of_exists_lt {T : ℕ} (hT : 0 < T) {M : ℝ≥0∞} (hMtop : M < ⊤) :
    ∀ (n : ℕ) (r : BinarySkeletonStrategy T),
      (∀ x : Fin T → Bool, lastBetLoss hT r x ≤ M) →
      (∃ x : Fin T → Bool, lastBetLoss hT r x < M) →
      (Finset.univ.filter fun x : Fin T → Bool ↦ lastBetLoss hT r x = M).card = n →
      ∃ r' : BinarySkeletonStrategy T, ∀ x : Fin T → Bool, lastBetLoss hT r' x < M := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hle hex_lt hcard
    by_cases hn : n = 0
    · subst hn; refine ⟨r, fun x ↦ lt_of_le_of_ne (hle x) fun hx ↦ ?_⟩
      have hemp := Finset.card_eq_zero.mp hcard
      have hmem : x ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ lastBetLoss hT r y = M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at hmem; exact Finset.notMem_empty x hmem
    · have hex_eq : ∃ x : Fin T → Bool, lastBetLoss hT r x = M := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.pos_of_ne_zero hn)
        exact ⟨x, (Finset.mem_filter.mp hx).2⟩
      obtain ⟨i, hiT, bPref, bLast, hall, hsib⟩ := exists_longest_minimal_allMax hT hex_lt hex_eq
      obtain ⟨r1, hr1_ne, hr1_eq⟩ := perturb_step hT hMtop hle hiT bPref bLast hall
        (fun x hx ↦ lt_of_le_of_ne (hle x) (hsib x hx))
      have hle1 : ∀ x : Fin T → Bool, lastBetLoss hT r1 x ≤ M := fun x ↦ by
        by_cases hx : takeSeq (Nat.le_of_succ_le hiT) x = bPref
        · exact (hr1_eq x hx).le
        · rw [hr1_ne x hx]; exact hle x
      have hex_lt1 : ∃ x : Fin T → Bool, lastBetLoss hT r1 x < M :=
        ⟨extendConst bPref false, hr1_eq _ (takeSeq_extendConst _ bPref false)⟩
      let S := Finset.univ.filter fun x : Fin T → Bool ↦ lastBetLoss hT r x = M
      let S1 := Finset.univ.filter fun x : Fin T → Bool ↦ lastBetLoss hT r1 x = M
      have hss : S1 ⊂ S := by
        refine (Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ?_
        · have hx1 := (Finset.mem_filter.mp hx).2
          have hx_ne : takeSeq (Nat.le_of_succ_le hiT) x ≠ bPref := fun heq ↦ (hr1_eq x heq).ne hx1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr1_ne x hx_ne) ▸ hx1⟩
        · let xW : Fin T → Bool := extendConst (Fin.snoc bPref bLast) false
          have hxW_snoc := takeSeq_extendConst hiT (Fin.snoc bPref bLast) false
          have hxW_pref : takeSeq (Nat.le_of_succ_le hiT) xW = bPref := by
            ext s; simpa [takeSeq_apply, Fin.snoc_castSucc] using congrFun hxW_snoc s.castSucc
          exact ⟨xW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall xW hxW_snoc⟩,
            fun hmem ↦ (hr1_eq xW hxW_pref).ne (Finset.mem_filter.mp hmem).2⟩
      exact ih S1.card (hcard ▸ Finset.card_lt_card hss) r1 hle1 hex_lt1 rfl
/-- Any binary skeleton strategy (`0 < T`) that is not equalizing can be strictly improved in
`binarySkeletonStrategyLoss`. -/
theorem exists_strictly_better_of_not_isEqualizing {T : ℕ} (hT : 0 < T)
    {r : BinarySkeletonStrategy T} (hr : ¬ IsEqualizing hT r) :
    ∃ r' : BinarySkeletonStrategy T,
      binarySkeletonStrategyLoss r' < binarySkeletonStrategyLoss r := by
  by_cases htop : binarySkeletonStrategyLoss r = ⊤
  · let rHalf : BinarySkeletonStrategy T := fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    have hle_const : ∀ x : Fin T → Bool,
        lastBetLoss hT rHalf x ≤ ENNReal.ofReal (2 * T) := fun x ↦ by
      have hz : binarySkeletonAccumZero rHalf x ≤ ENNReal.ofReal (2 * T) := by
        rw [binarySkeletonAccumZero_eq_ofReal rHalf x (fun _ _ ↦ by dsimp [rHalf]; norm_num)]
        exact ENNReal.ofReal_le_ofReal (by
          calc realAccumZero rHalf x ≤ ∑ _ : Fin T, (2 : ℝ) :=
                Finset.sum_le_sum fun t _ ↦ by cases x t <;> dsimp [rHalf] <;> norm_num
            _ = 2 * T := by simp [mul_comm])
      have ho : binarySkeletonAccumOne rHalf x ≤ ENNReal.ofReal (2 * T) := by
        rw [binarySkeletonAccumOne_eq_ofReal rHalf x (fun _ _ ↦ by dsimp [rHalf]; norm_num)]
        exact ENNReal.ofReal_le_ofReal (by
          calc realAccumOne rHalf x ≤ ∑ _ : Fin T, (2 : ℝ) :=
                Finset.sum_le_sum fun t _ ↦ by cases x t <;> dsimp [rHalf] <;> norm_num
            _ = 2 * T := by simp [mul_comm])
      rw [lastBetLoss_def]; cases x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ <;> [exact hz; exact ho]
    refine ⟨rHalf, ?_⟩; rw [htop, sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hT]
    exact (iSup_le hle_const).trans_lt ENNReal.ofReal_lt_top
  · set M := binarySkeletonStrategyLoss r; have hMtop : M < ⊤ := lt_top_iff_ne_top.mpr htop
    have hsup : M = ⨆ x : Fin T → Bool, lastBetLoss hT r x :=
      sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hT r
    have hle : ∀ x : Fin T → Bool, lastBetLoss hT r x ≤ M := fun x ↦ hsup ▸ le_iSup _ x
    have hex_lt : ∃ x : Fin T → Bool, lastBetLoss hT r x < M := by
      by_contra hnone; push Not at hnone; apply hr; intro x y
      exact (le_antisymm (hle x) (hnone x)).trans (le_antisymm (hle y) (hnone y)).symm
    obtain ⟨r', hr'⟩ := exists_all_lt_of_exists_lt hT hMtop _ r hle hex_lt rfl
    refine ⟨r', ?_⟩; rw [sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hT r']
    have hne : (Finset.univ : Finset (Fin T → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
    obtain ⟨xMax', _, hxMax'_sup⟩ := Finset.exists_mem_eq_sup' hne (fun x ↦ lastBetLoss hT r' x)
    exact (le_antisymm (iSup_le fun x ↦ hxMax'_sup ▸ Finset.le_sup' _ (Finset.mem_univ x))
      (le_iSup _ xMax')) ▸ hr' xMax'
private lemma continuous_binarySkeletonStrategyLoss (T : ℕ) :
    Continuous (binarySkeletonStrategyLoss (T := T)) := by
  have hzero : ∀ x : Fin T → Bool,
      Continuous (fun r : BinarySkeletonStrategy T ↦ binarySkeletonAccumZero r x) := fun x ↦ by
    simp_rw [binarySkeletonAccumZero_def]; refine continuous_finsetSum _ fun t _ ↦ ?_; cases x t
    · simp only [Bool.false_eq_true, ↓reduceIte, one_div]
      exact (ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
        ((continuous_apply (seqPrefix x t)).comp (continuous_apply t))))).inv
    · simp only [↓reduceIte, ENNReal.zero_div]; exact continuous_const
  have hone : ∀ x : Fin T → Bool,
      Continuous (fun r : BinarySkeletonStrategy T ↦ binarySkeletonAccumOne r x) := fun x ↦ by
    simp_rw [binarySkeletonAccumOne_def]; refine continuous_finsetSum _ fun t _ ↦ ?_; cases x t
    · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.zero_div]; exact continuous_const
    · simp only [↓reduceIte, one_div]
      exact (ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp
        ((continuous_apply (seqPrefix x t)).comp (continuous_apply t)))).inv
  let hne : (Finset.univ : Finset (Fin T → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  have heq_sup : (binarySkeletonStrategyLoss (T := T)) =
      Finset.univ.sup' hne (fun x r ↦ binarySkeletonGameLoss r x) := by
    ext r; rw [binarySkeletonStrategyLoss_def, Finset.sup'_apply]
    exact le_antisymm (iSup_le fun x ↦ Finset.le_sup' _ (Finset.mem_univ x))
      (Finset.sup'_le _ _ fun x _ ↦ le_iSup _ x)
  rw [heq_sup]; exact Finset.sup'_induction (p := Continuous) hne
    (fun x r ↦ binarySkeletonGameLoss r x) (fun _ h1 _ h2 ↦ h1.sup h2)
    fun x _ ↦ by simp_rw [binarySkeletonGameLoss_def]; exact (hzero x).max (hone x)
/-- Compactness of `BinarySkeletonStrategy T` yields a strategy attaining `binaryOptHouseLoss T`. -/
theorem exists_binarySkeletonStrategyLoss_eq_opt (T : ℕ) :
    ∃ r : BinarySkeletonStrategy T, binarySkeletonStrategyLoss r = binaryOptHouseLoss T := by
  obtain ⟨rOpt, _, hrOpt⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_binarySkeletonStrategyLoss T).continuousOn
  refine ⟨rOpt, le_antisymm ?_ ?_⟩
  · rw [binaryOptHouseLoss_eq_skeleton]; exact le_iInf fun r ↦ hrOpt (Set.mem_univ r)
  · rw [binaryOptHouseLoss_eq_skeleton]; exact iInf_le (fun r ↦ binarySkeletonStrategyLoss r) rOpt
/-- Every strategy attaining `binaryOptHouseLoss T` (`0 < T`) is equalizing. -/
theorem isEqualizing_of_binarySkeletonStrategyLoss_eq_opt {T : ℕ} (hT : 0 < T)
    {r : BinarySkeletonStrategy T} (hr : binarySkeletonStrategyLoss r = binaryOptHouseLoss T) :
    IsEqualizing hT r := by
  by_contra hne; obtain ⟨r', hr'⟩ := exists_strictly_better_of_not_isEqualizing hT hne
  have hle : binaryOptHouseLoss T ≤ binarySkeletonStrategyLoss r' := by
    rw [binaryOptHouseLoss_eq_skeleton]; exact iInf_le _ r'
  exact (lt_of_le_of_lt hle hr').ne hr.symm
/-- For `0 < T`, there exists an equalizing binary skeleton strategy attaining
`binaryOptHouseLoss T`. -/
theorem exists_optimal_isEqualizing {T : ℕ} (hT : 0 < T) :
    ∃ r : BinarySkeletonStrategy T,
      IsEqualizing hT r ∧ binarySkeletonStrategyLoss r = binaryOptHouseLoss T := by
  obtain ⟨r, hr⟩ := exists_binarySkeletonStrategyLoss_eq_opt T
  exact ⟨r, isEqualizing_of_binarySkeletonStrategyLoss_eq_opt hT hr, hr⟩
/-- For `0 < T`, `binaryOptHouseLoss T` equals the infimum of `binarySkeletonStrategyLoss` over
equalizing binary skeleton strategies. -/
theorem optHouseLoss_eq_iInf_isEqualizing {T : ℕ} (hT : 0 < T) :
    binaryOptHouseLoss T =
      ⨅ r : {r : BinarySkeletonStrategy T // IsEqualizing hT r},
        binarySkeletonStrategyLoss r.1 := by
  refine le_antisymm ?_ ?_
  · rw [binaryOptHouseLoss_eq_skeleton]; exact le_iInf fun r ↦ iInf_le _ r.1
  · obtain ⟨rOpt, hEq, hOpt⟩ := exists_optimal_isEqualizing hT
    exact (iInf_le (fun r : {r : BinarySkeletonStrategy T // IsEqualizing hT r} ↦
      binarySkeletonStrategyLoss r.1) ⟨rOpt, hEq⟩).trans_eq hOpt
/-- Exact optimal house loss for `T = 2`: `binaryOptHouseLoss 2 = ENNReal.ofReal (2 + √2)`. -/
theorem binaryOptHouseLoss_two :
    binaryOptHouseLoss 2 = ENNReal.ofReal (2 + Real.sqrt 2) := by
  obtain ⟨rOpt, hEq, hOpt⟩ := exists_optimal_isEqualizing (by decide : 0 < 2)
  rw [← hOpt, exampleTwoStrategy_unique_equalizing rOpt hEq]
  exact binarySkeletonStrategyLoss_exampleTwoStrategy

end EqualizingOptimality
section BiBalancedTrees
/-- A depth-`d` binary skeleton strategy `r` (`0 < d`) *bi-balances* `(V0, V1)` when
`binarySkeletonAccumZero r x = ENNReal.ofReal V0` on all paths ending with `false` and
`binarySkeletonAccumOne r x = ENNReal.ofReal V1` on all paths ending with `true`. -/
def IsBiBalanced {d : ℕ} (hd : 0 < d) (r : BinarySkeletonStrategy d) (V0 V1 : ℝ) : Prop :=
  (∀ x : Fin d → Bool, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = false →
    binarySkeletonAccumZero r x = ENNReal.ofReal V0) ∧
  (∀ x : Fin d → Bool, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = true →
    binarySkeletonAccumOne r x = ENNReal.ofReal V1)
lemma isBiBalanced_def {d : ℕ} (hd : 0 < d) (r : BinarySkeletonStrategy d) (V0 V1 : ℝ) :
    IsBiBalanced hd r V0 V1 ↔
      (∀ x : Fin d → Bool, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = false →
        binarySkeletonAccumZero r x = ENNReal.ofReal V0) ∧
      (∀ x : Fin d → Bool, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = true →
        binarySkeletonAccumOne r x = ENNReal.ofReal V1) := Iff.rfl
private lemma gt_of_ofReal_eq_sum_gt {d : ℕ} (hd : 0 < d) {s V : ℝ}
    (hs : (d : ℝ) < s) (hsnn : 0 ≤ s) (heq : ENNReal.ofReal s = ENNReal.ofReal V) :
    (d : ℝ) < V := by
  have hVpos : 0 < V := ENNReal.ofReal_pos.mp
    ((ENNReal.ofReal_pos.mpr (by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; linarith)).trans_le
      heq.le)
  exact ((ENNReal.ofReal_eq_ofReal_iff hsnn hVpos.le).mp heq) ▸ hs

/-- Every bi-balanced binary skeleton strategy has all entries in `(0, 1)` and both value
coordinates strictly exceeding the depth `d`. -/
theorem isBiBalanced_mem_Ioo {d : ℕ} (hd : 0 < d) {r : BinarySkeletonStrategy d} {V0 V1 : ℝ}
    (hr : IsBiBalanced hd r V0 V1) :
    (∀ (t : Fin d) (p : Fin t.1 → Bool), (r t p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (d : ℝ) < V0 ∧ (d : ℝ) < V1 := by
  have hlt : ∀ x : Fin d → Bool, lastBetLoss hd r x < ⊤ := fun x ↦ by
    rw [lastBetLoss_def]; cases hx : x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hr.1 x hx]; exact ENNReal.ofReal_lt_top
    · simp only [↓reduceIte]; rw [hr.2 x hx]; exact ENNReal.ofReal_lt_top
  have hrIoo := mem_Ioo_of_lastBetLoss_lt_top hd hlt
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨hrIoo, ?_, ?_⟩
  · let x0 : Fin d → Bool := fun _ ↦ false; have hacc0 := hr.1 x0 rfl
    rw [binarySkeletonAccumZero_eq_ofReal r x0 (fun t _ ↦ (hrIoo t _).2)] at hacc0
    have hsum_gt : (d : ℝ) < realAccumZero r x0 := by
      simpa [realAccumZero, x0, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hne (fun t _ ↦
          one_lt_one_div (sub_pos.mpr (hrIoo t _).2) (sub_lt_self _ (hrIoo t _).1))
    exact gt_of_ofReal_eq_sum_gt hd hsum_gt (realAccumZero_nonneg r x0 (fun t _ ↦ (hrIoo t _).2))
      hacc0
  · let x1 : Fin d → Bool := fun _ ↦ true; have hacc1 := hr.2 x1 rfl
    rw [binarySkeletonAccumOne_eq_ofReal r x1 (fun t _ ↦ (hrIoo t _).1)] at hacc1
    have hsum_gt : (d : ℝ) < realAccumOne r x1 := by
      simpa [realAccumOne, x1, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hne (fun t _ ↦ one_lt_one_div (hrIoo t _).1 (hrIoo t _).2)
    exact gt_of_ofReal_eq_sum_gt hd hsum_gt (realAccumOne_nonneg r x1 (fun t _ ↦ (hrIoo t _).1))
      hacc1

/-- Team exchange swaps the two value coordinates in `IsBiBalanced`. -/
theorem isBiBalanced_flipStrategy_iff {d : ℕ} (hd : 0 < d) (r : BinarySkeletonStrategy d)
    (V0 V1 : ℝ) : IsBiBalanced hd (flipStrategy r) V1 V0 ↔ IsBiBalanced hd r V0 V1 := by
  constructor
  · intro ⟨h0, h1⟩; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [show x = fun t ↦ !(!(x t)) from funext fun _ ↦ (Bool.not_not _).symm,
        ← binarySkeletonAccumOne_flipStrategy]; exact h1 (fun t ↦ !(x t)) (by simp [hx])
    · rw [show x = fun t ↦ !(!(x t)) from funext fun _ ↦ (Bool.not_not _).symm,
        ← binarySkeletonAccumZero_flipStrategy]; exact h0 (fun t ↦ !(x t)) (by simp [hx])
  · intro ⟨h0, h1⟩; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [binarySkeletonAccumZero_flipStrategy]; exact h1 _ (by simp [hx])
    · rw [binarySkeletonAccumOne_flipStrategy]; exact h0 _ (by simp [hx])

/-- The depth-`d` bi-balancing transformation $f_d(x) = d \frac{x - (d - 1)}{x - d}$. -/
def balTransform (d : ℕ) (x : ℝ) : ℝ := (d : ℝ) * (x - ((d : ℝ) - 1)) / (x - (d : ℝ))
lemma balTransform_def (d : ℕ) (x : ℝ) :
    balTransform d x = (d : ℝ) * (x - ((d : ℝ) - 1)) / (x - (d : ℝ)) := rfl
@[simp] lemma balTransform_zero (x : ℝ) : balTransform 0 x = 0 := by simp [balTransform_def]
lemma balTransform_one (x : ℝ) : balTransform 1 x = x / (x - 1) := by simp [balTransform_def]
lemma balTransform_sub_self (d : ℕ) {x : ℝ} (hx : x ≠ d) :
    balTransform d x - d = (d : ℝ) / (x - (d : ℝ)) := by
  rw [balTransform_def]; have hne : x - (d : ℝ) ≠ 0 := sub_ne_zero.mpr hx; field_simp; ring
/-- Additive shifted form $f_d(x) = d + \frac{d}{x - d}$ of `balTransform` for $x \neq d$. -/
lemma balTransform_eq_add (d : ℕ) {x : ℝ} (hx : x ≠ d) :
    balTransform d x = (d : ℝ) + (d : ℝ) / (x - (d : ℝ)) := by linarith [balTransform_sub_self d hx]

/-- For `0 < d` and `x > d`, `balTransform d x > d`. -/
theorem balTransform_gt {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : (d : ℝ) < x) :
    (d : ℝ) < balTransform d x := by
  rw [balTransform_eq_add d hx.ne']
  exact lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr hd) (sub_pos.mpr hx))

/-- For `0 < d` and `x ≠ d`, `balTransform d` is an involution:
`balTransform d (balTransform d x) = x`. -/
theorem balTransform_invol {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ≠ d) :
    balTransform d (balTransform d x) = x := by
  have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hy_sub := balTransform_sub_self d hx
  have hy_ne : balTransform d x ≠ d := fun heq ↦ by
    have h0 : (d : ℝ) / (x - (d : ℝ)) = 0 := by rw [← hy_sub, heq, sub_self]
    rcases div_eq_zero_iff.mp h0 with h | h <;> [exact hdne h; exact sub_ne_zero.mpr hx h]
  have h2 := balTransform_sub_self d hy_ne
  rw [hy_sub, div_div_eq_mul_div, mul_div_cancel_left₀ _ hdne] at h2; linarith

/-- For `0 < d` and `x > d`, `balTransform d x = x` if and only if `x = d + √d`. -/
theorem balTransform_fixed_iff {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : (d : ℝ) < x) :
    balTransform d x = x ↔ x = (d : ℝ) + Real.sqrt (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hsub : 0 < x - (d : ℝ) := sub_pos.mpr hx
  rw [← sub_eq_zero, show balTransform d x - x = (balTransform d x - d) - (x - d) by ring,
    balTransform_sub_self d hx.ne', sub_eq_zero, div_eq_iff hsub.ne', ← sq]
  exact ⟨fun hsq ↦ by linarith [(Real.sqrt_eq_iff_eq_sq hdpos.le hsub.le).mpr hsq],
    fun h ↦ by rw [show x - (d : ℝ) = Real.sqrt (d : ℝ) by linarith, Real.sq_sqrt hdpos.le]⟩
/-- Left subtree (`q_1 = false`) of a depth-`(d + 1)` binary skeleton strategy. -/
def leftSubtree {d : ℕ} (r : BinarySkeletonStrategy (d + 1)) : BinarySkeletonStrategy d :=
  fun (t : Fin d) x ↦ r t.succ (Fin.cons false x)
lemma leftSubtree_def {d : ℕ} (r : BinarySkeletonStrategy (d + 1)) :
    leftSubtree r = fun (t : Fin d) x ↦ r t.succ (Fin.cons false x) := rfl
@[simp, grind =] lemma leftSubtree_apply {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (t : Fin d) (x : Fin t.1 → Bool) : leftSubtree r t x = r t.succ (Fin.cons false x) := rfl
/-- Right subtree (`q_1 = true`) of a depth-`(d + 1)` binary skeleton strategy. -/
def rightSubtree {d : ℕ} (r : BinarySkeletonStrategy (d + 1)) : BinarySkeletonStrategy d :=
  fun (t : Fin d) x ↦ r t.succ (Fin.cons true x)
lemma rightSubtree_def {d : ℕ} (r : BinarySkeletonStrategy (d + 1)) :
    rightSubtree r = fun (t : Fin d) x ↦ r t.succ (Fin.cons true x) := rfl
@[simp, grind =] lemma rightSubtree_apply {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (t : Fin d) (x : Fin t.1 → Bool) : rightSubtree r t x = r t.succ (Fin.cons true x) := rfl
/-- Join a root odd `r0` with left and right depth-`d` subtrees `rL`, `rR` into a depth-`(d + 1)`
binary skeleton strategy. -/
def joinTrees {d : ℕ} (r0 : Set.Icc (0 : ℝ) 1) (rL rR : BinarySkeletonStrategy d) :
    BinarySkeletonStrategy (d + 1) :=
  fun t ↦ Fin.cases (motive := fun t : Fin (d + 1) ↦ (Fin t.1 → Bool) → Set.Icc (0 : ℝ) 1)
    (fun _ ↦ r0) (fun (j : Fin d) (x : Fin (j.1 + 1) → Bool) ↦
      if x 0 then rR j (Fin.tail x) else rL j (Fin.tail x)) t
lemma joinTrees_def {d : ℕ} (r0 : Set.Icc (0 : ℝ) 1) (rL rR : BinarySkeletonStrategy d) :
    joinTrees r0 rL rR = fun t ↦
      Fin.cases (motive := fun t : Fin (d + 1) ↦ (Fin t.1 → Bool) → Set.Icc (0 : ℝ) 1)
        (fun _ ↦ r0) (fun (j : Fin d) (x : Fin (j.1 + 1) → Bool) ↦
          if x 0 then rR j (Fin.tail x) else rL j (Fin.tail x)) t := rfl
@[simp, grind =] lemma joinTrees_zero {d : ℕ} (r0 : Set.Icc (0 : ℝ) 1)
    (rL rR : BinarySkeletonStrategy d) (x : Fin 0 → Bool) :
    joinTrees r0 rL rR 0 x = r0 := rfl
@[simp, grind =] lemma joinTrees_succ {d : ℕ} (r0 : Set.Icc (0 : ℝ) 1)
    (rL rR : BinarySkeletonStrategy d) (j : Fin d) (x : Fin (j.1 + 1) → Bool) :
    joinTrees r0 rL rR j.succ x = if x 0 then rR j (Fin.tail x) else rL j (Fin.tail x) := rfl
@[simp] lemma leftSubtree_joinTrees {d : ℕ} (r0 : Set.Icc (0 : ℝ) 1)
    (rL rR : BinarySkeletonStrategy d) : leftSubtree (joinTrees r0 rL rR) = rL := by ext t x; simp
@[simp] lemma rightSubtree_joinTrees {d : ℕ} (r0 : Set.Icc (0 : ℝ) 1)
    (rL rR : BinarySkeletonStrategy d) : rightSubtree (joinTrees r0 rL rR) = rR := by ext t x; simp
private lemma strategy_zero_succ_eq {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (p : Fin (0 : Fin (d + 1)).1 → Bool) : r 0 p = r ⟨0, Nat.succ_pos d⟩ Fin.elim0 := by
  have h : ∀ (t : Fin (d + 1)) (ht : t.1 = 0) (q : Fin t.1 → Bool),
      r t q = r ⟨0, Nat.succ_pos d⟩ Fin.elim0 := by
    intro ⟨t, hlt⟩ ht q; subst ht; rw [Subsingleton.elim q Fin.elim0]
  exact h 0 (Fin.val_zero _) p
/-- Joining a strategy's root odd with its left and right subtrees reconstructs the strategy. -/
theorem joinTrees_leftSubtree_rightSubtree {d : ℕ} (r : BinarySkeletonStrategy (d + 1)) :
    joinTrees (r ⟨0, Nat.succ_pos d⟩ Fin.elim0) (leftSubtree r) (rightSubtree r) = r := by
  funext t; refine Fin.cases ?_ ?_ t
  · funext x; rw [strategy_zero_succ_eq (joinTrees _ _ _) x, strategy_zero_succ_eq r x]; rfl
  · intro j; funext x; let x1 : Fin (j.1 + 1) → Bool := x
    change joinTrees (r ⟨0, Nat.succ_pos d⟩ Fin.elim0) (leftSubtree r) (rightSubtree r) j.succ x1 =
      r j.succ x1
    rw [joinTrees_succ]; cases hx0 : x1 0
    · simp only [Bool.false_eq_true, ↓reduceIte, leftSubtree_apply]; congr 1
      rw [← hx0, Fin.cons_self_tail]
    · simp only [↓reduceIte, rightSubtree_apply]; congr 1; rw [← hx0, Fin.cons_self_tail]
@[simp] lemma seqPrefix_cons_succ {α : Type*} {d : ℕ} (b : α) (x : Fin d → α) (t : Fin d) :
    seqPrefix (Fin.cons b x) t.succ = Fin.cons b (seqPrefix x t) := by
  ext s; refine Fin.cases rfl (fun i ↦ ?_) s
  rw [seqPrefix_apply, Fin.cons_succ, seqPrefix_apply]
  exact Fin.cons_succ (α := fun _ ↦ α) b x ⟨i.1, i.2.trans t.2⟩
lemma binarySkeletonAccumZero_cons_false {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (x : Fin d → Bool) :
    binarySkeletonAccumZero r (Fin.cons false x) =
      1 / ENNReal.ofReal (1 - (r ⟨0, Nat.succ_pos d⟩ Fin.elim0 : ℝ)) +
        binarySkeletonAccumZero (leftSubtree r) x := by
  rw [binarySkeletonAccumZero_def, binarySkeletonAccumZero_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ, seqPrefix_cons_succ,
    leftSubtree_apply, strategy_zero_succ_eq r _]
lemma binarySkeletonAccumZero_cons_true {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (x : Fin d → Bool) :
    binarySkeletonAccumZero r (Fin.cons true x) = binarySkeletonAccumZero (rightSubtree r) x := by
  rw [binarySkeletonAccumZero_def, binarySkeletonAccumZero_def, Fin.sum_univ_succ]
  simp [seqPrefix_cons_succ, rightSubtree_apply]
lemma binarySkeletonAccumOne_cons_false {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (x : Fin d → Bool) :
    binarySkeletonAccumOne r (Fin.cons false x) = binarySkeletonAccumOne (leftSubtree r) x := by
  rw [binarySkeletonAccumOne_def, binarySkeletonAccumOne_def, Fin.sum_univ_succ]
  simp [seqPrefix_cons_succ, leftSubtree_apply]
lemma binarySkeletonAccumOne_cons_true {d : ℕ} (r : BinarySkeletonStrategy (d + 1))
    (x : Fin d → Bool) :
    binarySkeletonAccumOne r (Fin.cons true x) =
      1 / ENNReal.ofReal (r ⟨0, Nat.succ_pos d⟩ Fin.elim0 : ℝ) +
        binarySkeletonAccumOne (rightSubtree r) x := by
  rw [binarySkeletonAccumOne_def, binarySkeletonAccumOne_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ, seqPrefix_cons_succ, rightSubtree_apply,
    strategy_zero_succ_eq r _]
private lemma ofReal_sub_of_add_eq {a : ℝ} {b : ℝ≥0∞} {V : ℝ} (ha : 0 < a)
    (hsum : ENNReal.ofReal a + b = ENNReal.ofReal V) : b = ENNReal.ofReal (V - a) := by
  rw [ENNReal.ofReal_sub _ ha.le, ← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- Left-subtree bi-balancing inheritance: if a depth-`(d + 1)` strategy `r` bi-balances
`(V0, V1)` (`0 < d`), then `leftSubtree r` bi-balances `(V0 - 1 / (1 - r_0), V1)`. -/
theorem isBiBalanced_leftSubtree {d : ℕ} (hd : 0 < d) {r : BinarySkeletonStrategy (d + 1)}
    {V0 V1 : ℝ} (hr : IsBiBalanced (Nat.succ_pos d) r V0 V1) :
    IsBiBalanced hd (leftSubtree r)
      (V0 - 1 / (1 - (r ⟨0, Nat.succ_pos d⟩ Fin.elim0 : ℝ))) V1 := by
  obtain ⟨hrIoo, _, _⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos d) hr
  have h1r0 : 0 < 1 - (r ⟨0, Nat.succ_pos d⟩ Fin.elim0 : ℝ) :=
    sub_pos.mpr (hrIoo ⟨0, Nat.succ_pos d⟩ Fin.elim0).2
  have hlast : (⟨d.succ - 1, Nat.sub_lt (Nat.succ_pos d) Nat.one_pos⟩ : Fin (d + 1)) =
      (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).succ := Fin.ext (by simp [Nat.sub_add_cancel hd])
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have heq := hr.1 (Fin.cons false x) (by rw [hlast, Fin.cons_succ]; exact hx)
    rw [binarySkeletonAccumZero_cons_false, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos h1r0] at heq
    exact ofReal_sub_of_add_eq (div_pos one_pos h1r0) heq
  · rw [← binarySkeletonAccumOne_cons_false]
    exact hr.2 (Fin.cons false x) (by rw [hlast, Fin.cons_succ]; exact hx)
/-- Right-subtree bi-balancing inheritance: if a depth-`(d + 1)` strategy `r` bi-balances
`(V0, V1)` (`0 < d`), then `rightSubtree r` bi-balances `(V0, V1 - 1 / r_0)`. -/
theorem isBiBalanced_rightSubtree {d : ℕ} (hd : 0 < d) {r : BinarySkeletonStrategy (d + 1)}
    {V0 V1 : ℝ} (hr : IsBiBalanced (Nat.succ_pos d) r V0 V1) :
    IsBiBalanced hd (rightSubtree r) V0
      (V1 - 1 / (r ⟨0, Nat.succ_pos d⟩ Fin.elim0 : ℝ)) := by
  obtain ⟨hrIoo, _, _⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos d) hr
  have hr0 := hrIoo ⟨0, Nat.succ_pos d⟩ Fin.elim0
  have hlast : (⟨d.succ - 1, Nat.sub_lt (Nat.succ_pos d) Nat.one_pos⟩ : Fin (d + 1)) =
      (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).succ := Fin.ext (by simp [Nat.sub_add_cancel hd])
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← binarySkeletonAccumZero_cons_true]
    exact hr.1 (Fin.cons true x) (by rw [hlast, Fin.cons_succ]; exact hx)
  · have heq := hr.2 (Fin.cons true x) (by rw [hlast, Fin.cons_succ]; exact hx)
    rw [binarySkeletonAccumOne_cons_true, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos hr0.1] at heq
    exact ofReal_sub_of_add_eq (div_pos one_pos hr0.1) heq

private lemma balTransform_step_solve {d : ℕ} (hd : 0 < d) {x y r0 : ℝ}
    (hx : (d : ℝ) < x) (hy : (d : ℝ) < y) (hr0 : r0 ∈ Set.Ioo (0 : ℝ) 1)
    (heqx : x = 1 / (1 - r0) + balTransform d y) (heqy : y = 1 / r0 + balTransform d x) :
    ((d + 1 : ℕ) : ℝ) < x ∧ ((d + 1 : ℕ) : ℝ) < y ∧ y = balTransform (d + 1) x := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let u : ℝ := x - d; let v : ℝ := y - d
  have hu : 0 < u := sub_pos.mpr hx; have hv : 0 < v := sub_pos.mpr hy
  have h1r0 : 0 < 1 - r0 := sub_pos.mpr hr0.2
  have hfx := balTransform_sub_self d hx.ne'; have hfy := balTransform_sub_self d hy.ne'
  have hx_diff : x - balTransform d y = (u * v - d) / v := by
    rw [show x - balTransform d y = u - d / v by linarith]; field_simp
  have hy_diff : y - balTransform d x = (u * v - d) / u := by
    rw [show y - balTransform d x = v - d / u by linarith]; field_simp
  have hinv_x : 1 / (x - balTransform d y) = 1 - r0 := by
    rw [show x - balTransform d y = 1 / (1 - r0) by linarith, one_div_one_div]
  have hinv_y : 1 / (y - balTransform d x) = r0 := by
    rw [show y - balTransform d x = 1 / r0 by linarith, one_div_one_div]
  have huv_sub_pos : 0 < u * v - d := by
    have hx_pos : 0 < x - balTransform d y := by linarith [one_div_pos.mpr h1r0]
    rw [hx_diff, div_pos_iff] at hx_pos
    rcases hx_pos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1; exact False.elim (by linarith)]
  have hsum_eq : u + v = u * v - d := by
    have hadd : 1 / (x - balTransform d y) + 1 / (y - balTransform d x) = 1 := by linarith
    rw [hx_diff, hy_diff, one_div_div, one_div_div, ← add_div,
      div_eq_one_iff_eq huv_sub_pos.ne'] at hadd; linarith
  have hprod : (u - 1) * (v - 1) = (d : ℝ) + 1 := by linarith
  have hu1 : 1 < u := by
    by_contra hle; have hu_le : u ≤ 1 := not_lt.mp hle
    have hv_lt : v < 1 := by
      by_contra hv_ge; have : (u - 1) * (v - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith); linarith
    nlinarith
  have hv1 : 1 < v := by nlinarith
  have hx1 : ((d + 1 : ℕ) : ℝ) < x := by push_cast; linarith
  have hbal := balTransform_eq_add (d + 1) hx1.ne'
  have hdiv : v - 1 = ((d : ℝ) + 1) / (u - 1) := by
    have hu1_ne : u - 1 ≠ 0 := (sub_pos.mpr hu1).ne'; field_simp; linarith
  push_cast at hbal; refine ⟨hx1, by push_cast; linarith, ?_⟩
  rw [hbal, show x - ((d : ℝ) + 1) = u - 1 by dsimp [u]; ring, ← hdiv]; dsimp [v]; ring
private lemma balTransform_step_construct {d : ℕ} {x : ℝ}
    (hx : ((d + 1 : ℕ) : ℝ) < x) :
    let y := balTransform (d + 1) x; let r0 := 1 / (x - balTransform d y)
    ((d + 1 : ℕ) : ℝ) < y ∧ (d : ℝ) < x ∧ (d : ℝ) < y ∧ r0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      y = 1 / (1 - r0) + balTransform d x ∧ x = 1 / r0 + balTransform d y := by
  intro y r0
  have hx1 : (d : ℝ) + 1 < x := by simpa [Nat.cast_add, Nat.cast_one] using hx
  have hy : ((d + 1 : ℕ) : ℝ) < y := balTransform_gt (Nat.succ_pos d) hx
  have hy1 : (d : ℝ) + 1 < y := by simpa [Nat.cast_add, Nat.cast_one] using hy
  have hxd : (d : ℝ) < x := by linarith
  have hyd : (d : ℝ) < y := by linarith
  let u : ℝ := x - d; let v : ℝ := y - d; have hu1 : 1 < u := by linarith
  have hvy_sub : v - 1 = ((d : ℝ) + 1) / (u - 1) := by
    have h := balTransform_sub_self (d + 1) hx.ne'
    change balTransform (d + 1) x - ↑(d + 1) = ↑(d + 1) / (x - ↑(d + 1)) at h
    push_cast at h; simpa [u, v, y, sub_sub] using h
  have hprod : (u - 1) * (v - 1) = (d : ℝ) + 1 := by
    rw [hvy_sub, mul_div_cancel₀ _ (sub_pos.mpr hu1).ne']
  have hfx := balTransform_sub_self d hxd.ne'; have hfy := balTransform_sub_self d hyd.ne'
  have hx_fy : x - balTransform d y = (u + v) / v := by
    rw [show x - balTransform d y = u - d / v by linarith]
    field_simp [show v ≠ 0 by linarith]; linarith
  have hy_fx : y - balTransform d x = (u + v) / u := by
    rw [show y - balTransform d x = v - d / u by linarith]
    field_simp [show u ≠ 0 by linarith]; linarith
  have huv_pos : 0 < u + v := by linarith
  have hr0_eq : r0 = v / (u + v) := by
    change 1 / (x - balTransform d y) = _; rw [hx_fy, one_div_div]
  have hr0_Ioo : r0 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hr0_eq]; exact ⟨div_pos (by linarith) huv_pos, (div_lt_one huv_pos).mpr (by linarith)⟩
  have h1r0_eq : 1 - r0 = u / (u + v) := by rw [hr0_eq]; field_simp; ring
  exact ⟨hy, hxd, hyd, hr0_Ioo,
    by rw [h1r0_eq, one_div_div, ← hy_fx]; ring, by rw [hr0_eq, one_div_div, ← hx_fy]; ring⟩
private lemma isBiBalanced_eq_balTransform : ∀ (k : ℕ) (r : BinarySkeletonStrategy (k + 1))
    (V0 V1 : ℝ), IsBiBalanced (Nat.succ_pos k) r V0 V1 →
      ((k + 1 : ℕ) : ℝ) < V1 ∧ V0 = balTransform (k + 1) V1 := by
  intro k; induction k with
  | zero =>
    intro r V0 V1 hr; obtain ⟨hrIoo, _, hV1⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos 0) hr
    have hr0 := hrIoo ⟨0, Nat.succ_pos 0⟩ Fin.elim0
    have h0 := hr.1 (fun _ ↦ false) rfl; have h1 := hr.2 (fun _ ↦ true) rfl
    rw [binarySkeletonAccumZero_eq_ofReal r _ (fun t _ ↦ (hrIoo t _).2), realAccumZero,
      Fin.sum_univ_one] at h0
    rw [binarySkeletonAccumOne_eq_ofReal r _ (fun t _ ↦ (hrIoo t _).1), realAccumOne,
      Fin.sum_univ_one] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, strategy_zero_succ_eq] at h0
    simp only [↓reduceIte, strategy_zero_succ_eq] at h1
    have hV0_eq : V0 = 1 / (1 - (r ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ)) := by
      have hp : 0 < 1 / (1 - (r ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ)) :=
        div_pos one_pos (sub_pos.mpr hr0.2)
      have hposV0 : 0 ≤ V0 := by
        have h1' : 1 ≤ ENNReal.ofReal V0 := by
          rw [← h0]; exact ENNReal.one_le_ofReal.mpr
            (one_le_one_div (sub_pos.mpr hr0.2) (sub_le_self _ hr0.1.le))
        by_contra hneg; rw [ENNReal.ofReal_of_nonpos (not_le.mp hneg).le] at h1'
        exact not_le_of_gt zero_lt_one h1'
      exact ((ENNReal.ofReal_eq_ofReal_iff hp.le hposV0).mp h0).symm
    have hV1_eq : V1 = 1 / (r ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ) :=
      ((ENNReal.ofReal_eq_ofReal_iff (div_nonneg zero_le_one hr0.1.le) (by linarith)).mp h1).symm
    refine ⟨by simpa using hV1, ?_⟩; rw [balTransform_one, hV0_eq, hV1_eq]
    have hne0 : (r ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ) ≠ 0 := hr0.1.ne'
    have hne1 : 1 - (r ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ) ≠ 0 := (sub_pos.mpr hr0.2).ne'
    field_simp
  | succ k ih =>
    intro r V0 V1 hr; obtain ⟨hrIoo, _, _⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos (k + 1)) hr
    have hr0 := hrIoo ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0
    obtain ⟨hV1_k, hL_eq⟩ := ih (leftSubtree r) _ _ (isBiBalanced_leftSubtree (Nat.succ_pos k) hr)
    have hrR := isBiBalanced_rightSubtree (Nat.succ_pos k) hr
    obtain ⟨hR_k, hV0_eq⟩ := ih (rightSubtree r) _ _ hrR
    obtain ⟨_, hV0_k, _⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos k) hrR
    have hinv : V1 - 1 / (r ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ) =
        balTransform (k + 1) V0 := by rw [hV0_eq, balTransform_invol (Nat.succ_pos k) hR_k.ne']
    have h1r0 : 1 - (r ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr hr0.2, sub_lt_self _ hr0.1⟩
    obtain ⟨hV1_succ, _, hV0_bal⟩ := balTransform_step_solve (Nat.succ_pos k) hV1_k hV0_k h1r0
      (by simpa [sub_sub_cancel] using show V1 = 1 / (r ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ) +
        balTransform (k + 1) V0 by linarith)
      (by simpa [sub_sub_cancel] using show V0 =
        1 / (1 - (r ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ)) + balTransform (k + 1) V1 by linarith)
    exact ⟨hV1_succ, hV0_bal⟩
private lemma isBiBalanced_joinTrees {d : ℕ} (hd : 0 < d) {r0 : Set.Icc (0 : ℝ) 1}
    (hr0 : (r0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {rL rR : BinarySkeletonStrategy d}
    {V0L V1L V0R V1R V0 V1 : ℝ} (hL : IsBiBalanced hd rL V0L V1L)
    (hR : IsBiBalanced hd rR V0R V1R) (h0L : V0 = 1 / (1 - (r0 : ℝ)) + V0L) (h0R : V0 = V0R)
    (h1L : V1 = V1L) (h1R : V1 = 1 / (r0 : ℝ) + V1R) :
    IsBiBalanced (Nat.succ_pos d) (joinTrees r0 rL rR) V0 V1 := by
  have h1r0 : 0 < 1 - (r0 : ℝ) := sub_pos.mpr hr0.2
  obtain ⟨_, hV0L_pos, _⟩ := isBiBalanced_mem_Ioo hd hL
  obtain ⟨_, _, hV1R_pos⟩ := isBiBalanced_mem_Ioo hd hR
  have hV0L_nn : 0 ≤ V0L := (Nat.cast_nonneg d : (0 : ℝ) ≤ d).trans hV0L_pos.le
  have hV1R_nn : 0 ≤ V1R := (Nat.cast_nonneg d : (0 : ℝ) ≤ d).trans hV1R_pos.le
  have hlast : (⟨d.succ - 1, Nat.sub_lt (Nat.succ_pos d) Nat.one_pos⟩ : Fin (d + 1)) =
      ⟨d, Nat.lt_succ_self d⟩ := Fin.ext rfl
  have hidx : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) =
      (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).succ := Fin.ext (by simp [Nat.sub_add_cancel hd])
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have htail : (Fin.tail y) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = false := by
      simpa [Fin.tail, hidx] using (hlast ▸ hy : y ⟨d, Nat.lt_succ_self d⟩ = false)
    rw [← Fin.cons_self_tail y]; cases hy0 : y 0
    · rw [binarySkeletonAccumZero_cons_false, show joinTrees r0 rL rR ⟨0, Nat.succ_pos d⟩
          Fin.elim0 = r0 from rfl, leftSubtree_joinTrees, hL.1 _ htail,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos h1r0,
        ← ENNReal.ofReal_add (div_nonneg zero_le_one h1r0.le) hV0L_nn, ← h0L]
    · rw [binarySkeletonAccumZero_cons_true, rightSubtree_joinTrees, hR.1 _ htail, ← h0R]
  · have htail : (Fin.tail y) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = true := by
      simpa [Fin.tail, hidx] using (hlast ▸ hy : y ⟨d, Nat.lt_succ_self d⟩ = true)
    rw [← Fin.cons_self_tail y]; cases hy0 : y 0
    · rw [binarySkeletonAccumOne_cons_false, leftSubtree_joinTrees, hL.2 _ htail, ← h1L]
    · rw [binarySkeletonAccumOne_cons_true, show joinTrees r0 rL rR ⟨0, Nat.succ_pos d⟩
          Fin.elim0 = r0 from rfl, rightSubtree_joinTrees, hR.2 _ htail,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hr0.1,
        ← ENNReal.ofReal_add (div_nonneg zero_le_one hr0.1.le) hV1R_nn, ← h1R]
private lemma existsUnique_isBiBalanced_succ : ∀ (k : ℕ) (x : ℝ), ((k + 1 : ℕ) : ℝ) < x →
    ∃! r : BinarySkeletonStrategy (k + 1),
      IsBiBalanced (Nat.succ_pos k) r (balTransform (k + 1) x) x := by
  intro k; induction k with
  | zero =>
    intro x hx; have hx1 : (1 : ℝ) < x := by simpa using hx
    have hlt1 : 1 / x < 1 := (div_lt_one (by linarith)).mpr hx1
    let r0 : Set.Icc (0 : ℝ) 1 := ⟨1 / x, by positivity, hlt1.le⟩
    let r : BinarySkeletonStrategy 1 := fun _ _ ↦ r0
    refine ⟨r, ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun r' hr' ↦ ?_⟩
    · rw [binarySkeletonAccumZero_eq_ofReal r y (fun _ _ ↦ by simpa [r, r0] using hlt1),
        realAccumZero, Fin.sum_univ_one]
      have hy0 : y 0 = false := hy; simp only [hy0, Bool.false_eq_true, ↓reduceIte, r, r0,
        show (0 + 1 : ℕ) = 1 from rfl, balTransform_one]; congr 1; field_simp
    · rw [binarySkeletonAccumOne_eq_ofReal r y (fun _ _ ↦ by dsimp [r, r0]; positivity),
        realAccumOne, Fin.sum_univ_one]
      have hy0 : y 0 = true := hy; simp only [hy0, ↓reduceIte, r, r0]; simp
    · obtain ⟨hr'Ioo, _, _⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos 0) hr'
      have h1 := hr'.2 (fun _ ↦ true) rfl
      rw [binarySkeletonAccumOne_eq_ofReal r' _ (fun t _ ↦ (hr'Ioo t _).1), realAccumOne,
        Fin.sum_univ_one] at h1
      have hr'0 := hr'Ioo ⟨0, Nat.succ_pos 0⟩ Fin.elim0
      have h1' : ENNReal.ofReal (1 / (r' ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ)) =
          ENNReal.ofReal x := by simpa [strategy_zero_succ_eq] using h1
      have heq : 1 / (r' ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ) = x :=
        (ENNReal.ofReal_eq_ofReal_iff (div_nonneg zero_le_one hr'0.1.le) (by linarith)).mp h1'
      have hr'0_eq : (r' ⟨0, Nat.succ_pos 0⟩ Fin.elim0 : ℝ) = 1 / x := by
        simpa using congrArg Inv.inv heq
      funext t; rw [Fin.eq_zero t]; funext p; exact Subtype.ext
        (by rw [strategy_zero_succ_eq r' p, strategy_zero_succ_eq r p]; exact hr'0_eq)
  | succ k ih =>
    intro x hx
    obtain ⟨hy, hxd, hyd, hr0_Ioo, heqy, heqx⟩ := balTransform_step_construct hx
    let y := balTransform (k + 2) x
    let r0 : Set.Icc (0 : ℝ) 1 := ⟨1 / (x - balTransform (k + 1) y), hr0_Ioo.1.le, hr0_Ioo.2.le⟩
    obtain ⟨rL, hrL, hrL_uniq⟩ := ih x (by exact_mod_cast hxd)
    have hz : ((k + 1 : ℕ) : ℝ) < balTransform (k + 1) y :=
      balTransform_gt (Nat.succ_pos k) (by exact_mod_cast hyd)
    obtain ⟨rR, hrR, hrR_uniq⟩ := ih (balTransform (k + 1) y) hz
    have hrR' : IsBiBalanced (Nat.succ_pos k) rR y (balTransform (k + 1) y) := by
      rwa [balTransform_invol (Nat.succ_pos k) (by exact_mod_cast hyd.ne')] at hrR
    refine ⟨joinTrees r0 rL rR,
      isBiBalanced_joinTrees (Nat.succ_pos k) hr0_Ioo hrL hrR' heqy rfl rfl heqx, fun r' hr' ↦ ?_⟩
    obtain ⟨hr'Ioo, _, _⟩ := isBiBalanced_mem_Ioo (Nat.succ_pos (k + 1)) hr'
    have hr'L := isBiBalanced_leftSubtree (Nat.succ_pos k) hr'
    have hr'R := isBiBalanced_rightSubtree (Nat.succ_pos k) hr'
    obtain ⟨_, hL_bal⟩ := isBiBalanced_eq_balTransform k (leftSubtree r') _ _ hr'L
    obtain ⟨_, hR_bal⟩ := isBiBalanced_eq_balTransform k (rightSubtree r') _ _ hr'R
    have hr'0_eq : (r' ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ) = (r0 : ℝ) := by
      have ha : 1 / (1 - (r' ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ)) =
          y - balTransform (k + 1) x := by linarith
      have hb : 1 / (1 - (r0 : ℝ)) = y - balTransform (k + 1) x := by dsimp [r0]; linarith
      linarith [show 1 - (r' ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ) = 1 - (r0 : ℝ) by
        simpa using (congrArg Inv.inv ha).trans (congrArg Inv.inv hb).symm]
    have hL_eq : leftSubtree r' = rL := hrL_uniq _ (by rwa [← hL_bal])
    have hR_eq : rightSubtree r' = rR := by
      apply hrR_uniq
      have hinv : x - 1 / (r' ⟨0, Nat.succ_pos (k + 1)⟩ Fin.elim0 : ℝ) =
          balTransform (k + 1) y := by rw [hr'0_eq]; dsimp [r0]; linarith
      rw [balTransform_invol (Nat.succ_pos k) (by exact_mod_cast hyd.ne')]; rwa [hinv] at hr'R
    rw [← joinTrees_leftSubtree_rightSubtree r', hL_eq, hR_eq]; congr 1; ext; exact hr'0_eq
/-- For `0 < d` and `x > d`, there exists a unique depth-`d` binary skeleton strategy that
bi-balances `(balTransform d x, x)`. -/
theorem existsUnique_isBiBalanced {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : (d : ℝ) < x) :
    ∃! r : BinarySkeletonStrategy d, IsBiBalanced hd r (balTransform d x) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact existsUnique_isBiBalanced_succ k x hx
/-- For `0 < d`, `(V0, V1)` is bi-balanced by some depth-`d` binary skeleton strategy if and
only if `V1 > d` and `V0 = balTransform d V1`. -/
theorem exists_isBiBalanced_iff {d : ℕ} (hd : 0 < d) (V0 V1 : ℝ) :
    (∃ r : BinarySkeletonStrategy d, IsBiBalanced hd r V0 V1) ↔
      (d : ℝ) < V1 ∧ V0 = balTransform d V1 := by
  constructor
  · rintro ⟨r, hr⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact isBiBalanced_eq_balTransform k r V0 V1 hr
  · rintro ⟨hV1, rfl⟩; obtain ⟨r, hr, _⟩ := existsUnique_isBiBalanced hd hV1; exact ⟨r, hr⟩
/-- Symmetric characterization of bi-balanced value pairs in terms of `V0`. -/
theorem exists_isBiBalanced_iff_symm {d : ℕ} (hd : 0 < d) (V0 V1 : ℝ) :
    (∃ r : BinarySkeletonStrategy d, IsBiBalanced hd r V0 V1) ↔
      (d : ℝ) < V0 ∧ V1 = balTransform d V0 := by
  rw [exists_isBiBalanced_iff hd]
  constructor
  · rintro ⟨hV1, rfl⟩; exact ⟨balTransform_gt hd hV1, (balTransform_invol hd hV1.ne').symm⟩
  · rintro ⟨hV0, rfl⟩; exact ⟨balTransform_gt hd hV0, (balTransform_invol hd hV0.ne').symm⟩
/-- A strategy that bi-balances `(x, x)` is equalizing with `binarySkeletonStrategyLoss` equal to
`ENNReal.ofReal x`. -/
theorem isEqualizing_of_isBiBalanced_self {d : ℕ} (hd : 0 < d) {r : BinarySkeletonStrategy d}
    {x : ℝ} (hr : IsBiBalanced hd r x x) :
    IsEqualizing hd r ∧ binarySkeletonStrategyLoss r = ENNReal.ofReal x := by
  have hloss : ∀ y : Fin d → Bool, lastBetLoss hd r y = ENNReal.ofReal x := fun y ↦ by
    rw [lastBetLoss_def]; cases hy : y ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hr.1 y hy
    · simp only [↓reduceIte]; exact hr.2 y hy
  refine ⟨fun y z ↦ by rw [hloss y, hloss z], ?_⟩
  rw [sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hd r]; simp_rw [hloss]; exact ciSup_const

end BiBalancedTrees
end Papers.«arxiv_2501_06923»
