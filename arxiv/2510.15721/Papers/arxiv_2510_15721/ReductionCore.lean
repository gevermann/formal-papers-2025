module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15721.MvPV
public import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Core Reduction Combinators: Repeated Sampling, Majority Voting, and Block Folding

This module builds the reusable quantum-circuit amplification and aggregation combinators on top
of `CtrlCircuit` used in Section 5 of Aggarwal and Kwan (`arXiv:2510.15721`):

* `repeatDrawCircuit`: runs a controlled circuit `G` independently `R` times and collects all `R`
  outputs into a tuple `Fin R → Out`.
* `majorityVoteCircuit`: amplifies any circuit with success probability `≥ 0.96` to `≥ 1 - η`
  using `T = max 1 (⌈20 * log(1 / η)⌉ + 1)` independent repetitions via
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
* `seqSumCircuit`: sequentially runs `N` circuits and sums their outputs, with a union-bound
  success guarantee `1 - N * η`.
-/

namespace Papers.arxiv_2510_15721

open scoped BigOperators
open Finset Matrix CtrlCircuit

/-! ### Part 1: Independent Repeated Sampling (`repeatDrawCircuit`) -/

section RepeatDraw

variable {m n : ℕ} {F Out W₁ : Type} [AddGroup F] [Fintype F] [DecidableEq F]
  [Fintype Out] [DecidableEq Out] [Fintype W₁]

/-- Append one element to a `Fin R → Out` tuple without dependent casts. -/
@[expose] public def snocVec {α : Type*} {R : ℕ} (v : Fin R → α) (a : α) : Fin (R + 1) → α :=
  fun i => if h : i.val < R then v ⟨i.val, h⟩ else a

/-- Operation list for `R` independent repetitions of a circuit with schedule `ops`. -/
@[expose] public def repeatDrawOps (ops : List MvMOracleOp) : ℕ → List MvMOracleOp
  | 0 => []
  | R + 1 => repeatDrawOps ops R ++ ops

public theorem repeatDrawOps_countP_isMatrix (ops : List MvMOracleOp) (R : ℕ) :
    (repeatDrawOps ops R).countP MvMOracleOp.isMatrix =
      R * ops.countP MvMOracleOp.isMatrix := by
  induction R with
  | zero => simp [repeatDrawOps]
  | succ R ih =>
    rw [repeatDrawOps, List.countP_append, ih]
    ring

/-- Workspace type for `R` independent repetitions of a circuit with workspace `W₁`. -/
@[expose] public def RepeatDrawWork (m n : ℕ) (F Out W₁ : Type) : ℕ → Type
  | 0 => Unit
  | R + 1 =>
    SeqWork m n F (Fin R → Out) (RepeatDrawWork m n F Out W₁ R) (Out × W₁)

public instance instFintypeRepeatDrawWork :
    ∀ R : ℕ, Fintype (RepeatDrawWork m n F Out W₁ R)
  | 0 => inferInstanceAs (Fintype Unit)
  | R + 1 =>
    let _ := instFintypeRepeatDrawWork R
    inferInstanceAs (Fintype
      (SeqWork m n F (Fin R → Out) (RepeatDrawWork m n F Out W₁ R) (Out × W₁)))

omit [AddGroup F] [Fintype F] [DecidableEq F] [Fintype Out] [DecidableEq Out] [Fintype W₁] in
public theorem nonempty_repeatDrawWork [Nonempty (Fin m)] [Nonempty (Fin n)]
    [Nonempty F] [Nonempty Out] [Nonempty W₁] :
    ∀ R : ℕ, Nonempty (RepeatDrawWork m n F Out W₁ R)
  | 0 => ⟨()⟩
  | R + 1 => by
    have : Nonempty (RepeatDrawWork m n F Out W₁ R) := nonempty_repeatDrawWork R
    unfold RepeatDrawWork
    exact inferInstance

/-- Run `G` independently `R` times and collect all `R` outputs into `Fin R → Out`. -/
public noncomputable def repeatDrawCircuit (hm : 0 < m) (hn : 0 < n) (o₀ : Out)
    (w₀ : W₁) {ops : List MvMOracleOp} (G : CtrlCircuit m n F Out W₁ ops) :
    (R : ℕ) → CtrlCircuit m n F (Fin R → Out) (RepeatDrawWork m n F Out W₁ R)
      (repeatDrawOps ops R)
  | 0 => CtrlCircuit.nop hm hn [] Fin.elim0
  | R + 1 =>
    let _ : DecidableEq (Out × W₁) := Classical.decEq _
    let b₂₀ : CtrlBasis m n F (Fin (R + 1) → Out) (Out × W₁) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => o₀, ⟨o₀, w₀⟩⟩
    CtrlCircuit.seq b₂₀
      (repeatDrawCircuit hm hn o₀ w₀ G R)
      (fun prev => G.mapOut (fun _ => o₀) (fun y => snocVec prev y))

public theorem repeatDrawCircuit_outputProb (hm : 0 < m) (hn : 0 < n) (o₀ : Out) (w₀ : W₁)
    {ops : List MvMOracleOp} (G : CtrlCircuit m n F Out W₁ ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    ∀ (R : ℕ) (cands : Fin R → Out),
      (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v cands =
        ∏ i : Fin R, G.outputProb M v (cands i)
  | 0, cands => by
    have hc : cands = Fin.elim0 := Subsingleton.elim _ _
    subst hc
    change (CtrlCircuit.nop (F := F) hm hn [] Fin.elim0).outputProb M v Fin.elim0 = _
    rw [CtrlCircuit.nop_outputProb]
    simp
  | R + 1, cands => by
    let _ : DecidableEq (Out × W₁) := Classical.decEq _
    let b₂₀ : CtrlBasis m n F (Fin (R + 1) → Out) (Out × W₁) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => o₀, ⟨o₀, w₀⟩⟩
    change (CtrlCircuit.seq b₂₀ (repeatDrawCircuit hm hn o₀ w₀ G R)
      (fun prev => G.mapOut (fun _ => o₀) (fun y => snocVec prev y))).outputProb M v cands = _
    rw [CtrlCircuit.seq_outputProb]
    let initC : Fin R → Out := fun i => cands i.castSucc
    let lastC : Out := cands (Fin.last R)
    have hiff : ∀ (prev : Fin R → Out) (y : Out),
        snocVec prev y = cands ↔ prev = initC ∧ y = lastC := by
      intro prev y
      constructor
      · intro h
        constructor
        · funext i
          have hi := congrFun h i.castSucc
          simp only [snocVec, Fin.val_castSucc, i.isLt, ↓reduceDIte] at hi
          exact hi
        · have hl := congrFun h (Fin.last R)
          simp only [snocVec, Fin.val_last, lt_irrefl, ↓reduceDIte] at hl
          exact hl
      · rintro ⟨rfl, rfl⟩
        funext i
        by_cases h : i.val < R
        · simp only [snocVec, h, ↓reduceDIte, initC]
          rfl
        · have hi : i = Fin.last R := Fin.ext (by dsimp; omega)
          subst hi
          simp only [snocVec, Fin.val_last, lt_irrefl, ↓reduceDIte, lastC]
    have hterm : ∀ prev : Fin R → Out,
        (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v prev *
          (G.mapOut (fun _ => o₀) (fun y => snocVec prev y)).outputProb M v cands =
        if prev = initC then
          (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v initC * G.outputProb M v lastC
        else 0 := by
      intro prev
      rw [CtrlCircuit.mapOut_outputProb]
      by_cases hp : prev = initC
      · subst hp
        simp only [↓reduceIte, hiff, true_and]
        rw [Finset.sum_ite_eq' univ lastC (fun y => G.outputProb M v y)]
        simp
      · simp only [hp, ↓reduceIte]
        have hzero : ∑ y : Out,
            (if snocVec prev y = cands then G.outputProb M v y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : snocVec prev y ≠ cands := fun h => hp ((hiff prev y).mp h).1
          simp [hne]
        rw [hzero, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' univ initC]
    simp only [mem_univ, ↓reduceIte, repeatDrawCircuit_outputProb hm hn o₀ w₀ G M v R initC,
      Fin.prod_univ_castSucc, initC, lastC]

public theorem repeatDrawCircuit_prob_exists (hm : 0 < m) (hn : 0 < n) (o₀ : Out) (w₀ : W₁)
    {ops : List MvMOracleOp} (G : CtrlCircuit m n F Out W₁ ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (R : ℕ) (target : Out) :
    (∑ cands : Fin R → Out,
      if (∃ i : Fin R, cands i = target) then
        (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v cands
      else 0) = 1 - (1 - G.outputProb M v target) ^ R := by
  let q : Out → ℝ := fun y => if y = target then 0 else G.outputProb M v y
  have hsum_q : ∑ y : Out, q y = 1 - G.outputProb M v target := by
    have htot := G.sum_outputProb M v
    have hsplit := Finset.add_sum_erase univ (fun y => G.outputProb M v y) (mem_univ target)
    have hqeq : ∑ y : Out, q y = ∑ y ∈ univ.erase target, G.outputProb M v y := by
      have hite : ∑ y : Out, q y = ∑ y : Out, (if y ≠ target then G.outputProb M v y else 0) := by
        refine Finset.sum_congr rfl fun y _ => by by_cases hy : y = target <;> simp [q, hy]
      rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp
    linarith
  have hmiss : (∑ cands : Fin R → Out,
      if (∀ i : Fin R, cands i ≠ target) then
        (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v cands
      else 0) = (1 - G.outputProb M v target) ^ R := by
    have hpoint : ∀ cands : Fin R → Out,
        (if (∀ i : Fin R, cands i ≠ target) then
          (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v cands
        else 0) = ∏ i : Fin R, q (cands i) := by
      intro cands
      rw [repeatDrawCircuit_outputProb]
      by_cases hall : ∀ i : Fin R, cands i ≠ target
      · have hite : (if (∀ i : Fin R, cands i ≠ target) then
            ∏ i : Fin R, G.outputProb M v (cands i) else 0) =
            ∏ i : Fin R, G.outputProb M v (cands i) := by
          simp [hall]
        rw [hite]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [q, hall i]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨i, hi⟩
        symm
        exact Finset.prod_eq_zero (mem_univ i) (by simp [q, hi])
    simp_rw [hpoint]
    rw [← Fintype.prod_sum (fun (_ : Fin R) y => q y)]
    simp [Finset.prod_const, hsum_q]
  have hpart : (∑ cands : Fin R → Out,
      if (∃ i : Fin R, cands i = target) then
        (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v cands
      else 0) +
      (∑ cands : Fin R → Out,
      if (∀ i : Fin R, cands i ≠ target) then
        (repeatDrawCircuit hm hn o₀ w₀ G R).outputProb M v cands
      else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← (repeatDrawCircuit hm hn o₀ w₀ G R).sum_outputProb M v]
    refine Finset.sum_congr rfl fun cands _ => ?_
    by_cases h : ∃ i : Fin R, cands i = target
    · have hnot : ¬ ∀ i : Fin R, cands i ≠ target := by
        rcases h with ⟨i, hi⟩; intro hall; exact hall i hi
      simp [h, hnot]
    · have hall : ∀ i : Fin R, cands i ≠ target := by
        intro i hi; exact h ⟨i, hi⟩
      simp [hall]
  linarith

end RepeatDraw

/-! ### Part 2: Majority Voting Amplification (`majorityVoteCircuit`) -/

section MajorityVote

variable {m n : ℕ} {F Out W₁ : Type} [AddGroup F] [Fintype F] [DecidableEq F]
  [Fintype Out] [DecidableEq Out] [Fintype W₁]

/-- Deterministic strict-majority extractor on a tuple `xs : Fin T → Out`: returns the unique
element occurring strictly more than `T / 2` times if one exists, and `o₀` otherwise. -/
public noncomputable def majorityElem (o₀ : Out) {T : ℕ} (xs : Fin T → Out) : Out :=
  if h : ∃ y : Out, T < 2 * (univ.filter fun i : Fin T => xs i = y).card then
    Classical.choose h
  else o₀

public theorem majorityElem_eq_of_gt (o₀ : Out) {T : ℕ} (xs : Fin T → Out) (y : Out)
    (hgt : T < 2 * (univ.filter fun i : Fin T => xs i = y).card) :
    majorityElem o₀ xs = y := by
  have hex : ∃ z : Out, T < 2 * (univ.filter fun i : Fin T => xs i = z).card := ⟨y, hgt⟩
  simp only [majorityElem, hex, ↓reduceDIte]
  set z := Classical.choose hex
  have hz : T < 2 * (univ.filter fun i : Fin T => xs i = z).card := Classical.choose_spec hex
  by_contra hne
  have hdisj : Disjoint (univ.filter fun i : Fin T => xs i = y)
      (univ.filter fun i : Fin T => xs i = z) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (h2.symm.trans h1)
  have hcard : (univ.filter fun i : Fin T => xs i = y).card +
      (univ.filter fun i : Fin T => xs i = z).card ≤ T := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc ((univ.filter fun i : Fin T => xs i = y) ∪
            (univ.filter fun i : Fin T => xs i = z)).card
        ≤ (univ : Finset (Fin T)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = T := by simp
  omega

/-- Majority-vote circuit: repeats `C` independently `T` times and outputs `majorityElem o₀`. -/
public noncomputable def majorityVoteCircuit (hm : 0 < m) (hn : 0 < n) (o₀ : Out) (w₀ : W₁)
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W₁ ops) (T : ℕ) :
    CtrlCircuit m n F Out ((Fin T → Out) × RepeatDrawWork m n F Out W₁ T)
      (repeatDrawOps ops T) :=
  (repeatDrawCircuit hm hn o₀ w₀ C T).mapOut o₀ (majorityElem o₀)

/-- If `C` outputs `y*` with probability at least `0.96 = 24 / 25`, then repeating `C`
`T = max 1 (⌈20 * log(1 / η)⌉ + 1)` times and taking the strict majority succeeds with probability
at least `1 - η`. -/
public theorem majorityVoteCircuit_success (hm : 0 < m) (hn : 0 < n) (o₀ : Out) (w₀ : W₁)
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W₁ ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (yStar : Out)
    (hC : (24 / 25 : ℝ) ≤ C.outputProb M v yStar) {η : ℝ} (hη : 0 < η) :
    let T : ℕ := max 1 (Nat.ceil (20 * Real.log (1 / η)) + 1)
    1 - η ≤ (majorityVoteCircuit hm hn o₀ w₀ C T).outputProb M v yStar := by
  intro T
  have hTpos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let μ : PMF Out := C.outputPMF M v
  let score : Fin T → Out → ℝ := fun _ y => if y = yStar then 1 else 0
  have hscore_range : ∀ (i : Fin T) (y : Out), 0 ≤ score i y ∧ score i y ≤ 1 := fun _ y => by
    simp only [score]; split_ifs <;> norm_num
  have hmean : (24 / 25 : ℝ) * (T : ℝ) ≤ ∑ i : Fin T, ∑ y : Out, (μ y).toReal * score i y := by
    have hinner : ∀ i : Fin T, ∑ y : Out, (μ y).toReal * score i y = C.outputProb M v yStar := by
      intro i
      have hterm : ∀ y : Out, (μ y).toReal * score i y =
          if y = yStar then C.outputProb M v y else 0 := by
        intro y
        simp only [score, μ, CtrlCircuit.outputPMF_toReal]
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin T => μ) score
    (fun i y _ => hscore_range i y) hmean (by norm_num : (0 : ℝ) ≤ 1 / 3)
  let E_bad : Set (Fin T → Out) :=
    {xs | ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))}
  have hpi_eq : ∀ xs : Fin T → Out,
      ((Cslib.Probability.PMF.pi (fun _ : Fin T => μ)) xs).toReal =
        (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs := by
    intro xs
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, repeatDrawCircuit_outputProb]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [μ, CtrlCircuit.outputProb_nonneg]
  have houter_eq :
      ((Cslib.Probability.PMF.pi (fun _ : Fin T => μ)).toOuterMeasure E_bad).toReal =
        ∑ xs : Fin T → Out,
          if ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ)) then
            (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
          else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun xs _ => by
        by_cases h : xs ∈ E_bad
        · simp only [Set.indicator_of_mem h]; exact PMF.apply_ne_top _ _
        · simp [Set.indicator_of_notMem h])]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases h : ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))
    · have hm' : xs ∈ E_bad := h
      simp only [Set.indicator_of_mem hm', hpi_eq, h, ↓reduceIte]
    · have hm' : xs ∉ E_bad := h
      simp only [Set.indicator_of_notMem hm', ENNReal.toReal_zero, h, ↓reduceIte]
  have hexp_le : Real.exp (-((1 / 3 : ℝ) ^ 2 * ((24 / 25 : ℝ) * (T : ℝ)) / 2)) ≤ η := by
    have hTge : 20 * Real.log (1 / η) ≤ (T : ℝ) := by
      have h1 : 20 * Real.log (1 / η) ≤ (Nat.ceil (20 * Real.log (1 / η)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (20 * Real.log (1 / η)) + 1 ≤ T := le_max_right _ _
      have h3 : (Nat.ceil (20 * Real.log (1 / η)) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (20 * Real.log (1 / η)) ≤ T)
      linarith
    have harg : -((1 / 3 : ℝ) ^ 2 * ((24 / 25 : ℝ) * (T : ℝ)) / 2) ≤ -Real.log (1 / η) := by
      have hcoef : (1 / 3 : ℝ) ^ 2 * (24 / 25 : ℝ) / 2 = 4 / 75 := by norm_num
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith
    calc Real.exp (-((1 / 3 : ℝ) ^ 2 * ((24 / 25 : ℝ) * (T : ℝ)) / 2))
        ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log (1 / η)))⁻¹ := Real.exp_neg _
      _ = (1 / η)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = η := by field_simp
  have hbad_le : (∑ xs : Fin T → Out,
      if ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ)) then
        (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
      else 0) ≤ η := by
    rw [← houter_eq]
    exact hch.trans hexp_le
  have hgood_maj : ∀ xs : Fin T → Out,
      ¬ (∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))) →
      majorityElem o₀ xs = yStar := by
    intro xs hnot
    push Not at hnot
    have hsum_card : ∑ i : Fin T, score i (xs i) =
        ((univ.filter fun i : Fin T => xs i = yStar).card : ℝ) := by
      simp only [score, Finset.sum_boole]
    rw [hsum_card] at hnot
    have hgtR : (T : ℝ) < 2 * ((univ.filter fun i : Fin T => xs i = yStar).card : ℝ) := by
      have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
      nlinarith
    have hgt : T < 2 * (univ.filter fun i : Fin T => xs i = yStar).card := by
      exact_mod_cast hgtR
    exact majorityElem_eq_of_gt o₀ xs yStar hgt
  rw [majorityVoteCircuit, CtrlCircuit.mapOut_outputProb]
  have htot := (repeatDrawCircuit hm hn o₀ w₀ C T).sum_outputProb M v
  have hcomp : 1 - (∑ xs : Fin T → Out,
      if ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ)) then
        (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
      else 0) =
      ∑ xs : Fin T → Out,
        if ¬ (∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))) then
          (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
        else 0 := by
    have hadd : (∑ xs : Fin T → Out,
        if ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ)) then
          (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
        else 0) +
        (∑ xs : Fin T → Out,
        if ¬ (∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))) then
          (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
        else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← htot]
      refine Finset.sum_congr rfl fun xs _ => by split_ifs <;> ring
    linarith
  calc 1 - η
      ≤ 1 - (∑ xs : Fin T → Out,
          if ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ)) then
            (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
          else 0) := by linarith
    _ = ∑ xs : Fin T → Out,
          if ¬ (∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))) then
            (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
          else 0 := hcomp
    _ ≤ ∑ xs : Fin T → Out,
          if majorityElem o₀ xs = yStar then
            (repeatDrawCircuit hm hn o₀ w₀ C T).outputProb M v xs
          else 0 := by
        refine Finset.sum_le_sum fun xs _ => ?_
        by_cases h1 : ∑ i : Fin T, score i (xs i) ≤ (1 - 1 / 3) * ((24 / 25 : ℝ) * (T : ℝ))
        · simp only [h1, not_true_eq_false, ↓reduceIte]
          split_ifs
          · exact CtrlCircuit.outputProb_nonneg _ M v xs
          · exact le_rfl
        · have hmaj : majorityElem o₀ xs = yStar := hgood_maj xs h1
          simp only [h1, not_false_eq_true, hmaj, ↓reduceIte, le_rfl]

end MajorityVote

/-! ### Part 3: Sequential Folding of Block Circuits (`seqSumCircuit`) -/

section SeqBlocks

variable {m n : ℕ} {F Out : Type} [AddGroup F] [Fintype F] [DecidableEq F]
  [AddCommMonoid Out] [Fintype Out] [DecidableEq Out]

/-- Operation schedule for sequentially running `N` circuits with common schedule `ops`. -/
@[expose] public def seqListOps (ops : List MvMOracleOp) : ℕ → List MvMOracleOp
  | 0 => []
  | N + 1 => seqListOps ops N ++ ops

public theorem seqListOps_countP_isMatrix (ops : List MvMOracleOp) (N : ℕ) :
    (seqListOps ops N).countP MvMOracleOp.isMatrix =
      N * ops.countP MvMOracleOp.isMatrix := by
  induction N with
  | zero => simp [seqListOps]
  | succ N ih =>
    rw [seqListOps, List.countP_append, ih]
    ring

/-- Workspace for `seqSumCircuit`: accumulates the sum of outputs of `N` circuits. -/
@[expose] public def SeqSumWork (m n : ℕ) (F Out W₁ : Type) : ℕ → Type
  | 0 => Unit
  | N + 1 =>
    SeqWork m n F Out (SeqSumWork m n F Out W₁ N) (Out × W₁)

public instance instFintypeSeqSumWork {W₁ : Type} [Fintype W₁] :
    ∀ N : ℕ, Fintype (SeqSumWork m n F Out W₁ N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 =>
    let _ := instFintypeSeqSumWork (W₁ := W₁) N
    inferInstanceAs (Fintype (SeqWork m n F Out (SeqSumWork m n F Out W₁ N) (Out × W₁)))

/-- Sequentially run `N` circuits `C 0, …, C (N - 1)` and output the sum of their outputs. -/
public noncomputable def seqSumCircuit {W₁ : Type} [Fintype W₁]
    (hm : 0 < m) (hn : 0 < n) (w₀ : W₁) {ops : List MvMOracleOp} :
    (N : ℕ) → (Fin N → CtrlCircuit m n F Out W₁ ops) →
      CtrlCircuit m n F Out (SeqSumWork m n F Out W₁ N) (seqListOps ops N)
  | 0, _ => CtrlCircuit.nop hm hn [] 0
  | N + 1, Cs =>
    let _ : DecidableEq (Out × W₁) := Classical.decEq _
    let b₂₀ : CtrlBasis m n F Out (Out × W₁) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, 0, ⟨0, w₀⟩⟩
    CtrlCircuit.seq b₂₀
      (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc))
      (fun acc => (Cs (Fin.last N)).mapOut 0 (fun y => acc + y))

/-- Union-bound lower bound on `seqSumCircuit`: if each `Cs i` outputs `target i` with probability
at least `1 - η`, then `seqSumCircuit` outputs `∑ i, target i` with probability at least
`1 - N * η`. -/
public theorem seqSumCircuit_success {W₁ : Type} [Fintype W₁]
    (hm : 0 < m) (hn : 0 < n) (w₀ : W₁) {ops : List MvMOracleOp}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) {η : ℝ} (hη : 0 ≤ η) :
    ∀ (N : ℕ) (Cs : Fin N → CtrlCircuit m n F Out W₁ ops) (target : Fin N → Out),
      (∀ i : Fin N, 1 - η ≤ (Cs i).outputProb M v (target i)) →
      1 - (N : ℝ) * η ≤ (seqSumCircuit hm hn w₀ N Cs).outputProb M v (∑ i : Fin N, target i)
  | 0, _, _, _ => by
    simp only [Nat.cast_zero, zero_mul, sub_zero, Finset.univ_eq_empty, Finset.sum_empty]
    change (1 : ℝ) ≤ (CtrlCircuit.nop (F := F) hm hn [] (0 : Out)).outputProb M v 0
    rw [CtrlCircuit.nop_outputProb]
    simp
  | N + 1, Cs, target, hCs => by
    let _ : DecidableEq (Out × W₁) := Classical.decEq _
    let b₂₀ : CtrlBasis m n F Out (Out × W₁) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, 0, ⟨0, w₀⟩⟩
    change 1 - ((N + 1 : ℕ) : ℝ) * η ≤
      (CtrlCircuit.seq b₂₀ (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc))
        (fun acc => (Cs (Fin.last N)).mapOut 0 (fun y => acc + y))).outputProb M v
        (∑ i : Fin (N + 1), target i)
    rw [CtrlCircuit.seq_outputProb, Fin.sum_univ_castSucc]
    set S : Out := ∑ i : Fin N, target i.castSucc
    set yLast : Out := target (Fin.last N)
    have hprev : 1 - (N : ℝ) * η ≤
        (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S :=
      seqSumCircuit_success hm hn w₀ M v hη N (fun i => Cs i.castSucc)
        (fun i => target i.castSucc) (fun i => hCs i.castSucc)
    have hlast : 1 - η ≤ (Cs (Fin.last N)).outputProb M v yLast := hCs (Fin.last N)
    have hterm_ge : (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S *
        (Cs (Fin.last N)).outputProb M v yLast ≤
        ∑ acc : Out,
          (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v acc *
            ((Cs (Fin.last N)).mapOut 0 (fun y => acc + y)).outputProb M v (S + yLast) := by
      have hsingle : (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S *
          ((Cs (Fin.last N)).mapOut 0 (fun y => S + y)).outputProb M v (S + yLast) ≤
          ∑ acc : Out,
            (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v acc *
              ((Cs (Fin.last N)).mapOut 0 (fun y => acc + y)).outputProb M v (S + yLast) :=
        Finset.single_le_sum
          (f := fun acc : Out =>
            (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v acc *
              ((Cs (Fin.last N)).mapOut 0 (fun y => acc + y)).outputProb M v (S + yLast))
          (fun acc _ => mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v acc)
            (CtrlCircuit.outputProb_nonneg _ M v _)) (mem_univ S)
      refine le_trans ?_ hsingle
      refine mul_le_mul_of_nonneg_left ?_ (CtrlCircuit.outputProb_nonneg _ M v S)
      rw [CtrlCircuit.mapOut_outputProb]
      have hy : (if S + yLast = S + yLast then (Cs (Fin.last N)).outputProb M v yLast else 0) ≤
          ∑ y : Out, if S + y = S + yLast then (Cs (Fin.last N)).outputProb M v y else 0 :=
        Finset.single_le_sum
          (f := fun y : Out =>
            if S + y = S + yLast then (Cs (Fin.last N)).outputProb M v y else 0)
          (fun y _ => by
            split_ifs
            · exact CtrlCircuit.outputProb_nonneg _ M v y
            · exact le_rfl) (mem_univ yLast)
      simpa using hy
    have hprod_ge : 1 - ((N + 1 : ℕ) : ℝ) * η ≤
        (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S *
          (Cs (Fin.last N)).outputProb M v yLast := by
      by_cases h1 : (1 : ℝ) - (N : ℝ) * η ≤ 0
      · have hnn : 0 ≤ (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S *
            (Cs (Fin.last N)).outputProb M v yLast :=
          mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v S)
            (CtrlCircuit.outputProb_nonneg _ M v _)
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        rw [hcast]; nlinarith
      · push Not at h1
        by_cases h2 : 1 - η ≤ 0
        · have hnn : 0 ≤ (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S *
              (Cs (Fin.last N)).outputProb M v yLast :=
            mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v S)
              (CtrlCircuit.outputProb_nonneg _ M v _)
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [hcast]; nlinarith
        · push Not at h2
          have hmul : (1 - (N : ℝ) * η) * (1 - η) ≤
              (seqSumCircuit hm hn w₀ N (fun i => Cs i.castSucc)).outputProb M v S *
                (Cs (Fin.last N)).outputProb M v yLast :=
            mul_le_mul hprev hlast h2.le (CtrlCircuit.outputProb_nonneg _ M v S)
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg η)]
    exact hprod_ge.trans hterm_ge

end SeqBlocks

end Papers.arxiv_2510_15721
