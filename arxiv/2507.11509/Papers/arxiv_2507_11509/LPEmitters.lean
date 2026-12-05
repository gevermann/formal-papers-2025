module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.LPSystems
public import Papers.arxiv_2507_11509.PureAFCEUpper
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LP Feasibility Bridge, Denominator Scaling, and Raw History-Tuple Matchers

Provides the reusable polynomial-time infrastructure shared by all five correlated-equilibrium LP
verifiers (`EFCE`, `EFCCE`, `NFCCE`, `AFCE`, `AFCCE`) in `CorrelatedUpperBound`:

1. `mem_LPFeasibility_iff_exists_real`: rational and real LP feasibility coincide for integer
   constraint systems (via `Matrix.not_exists_mulVec_le_iff` over `ℚ` and `ℝ`).
2. `mem_NP_of_polyTime_LP`: black-box `NP` membership for any language characterized by a
   polynomially bounded witness decoded by a `Decoder`, a polynomial-time guard, and a
   polynomial-time `List LinearInequality` emitter into `LPFeasibility`.
3. Global denominator clearing (`chanceLeafDenom`, `payoffDenom`, `cpDenom`, `scaledLeafPayoff`,
   `objDenom`, `scaledObjThresh`, `scaledPureObj`) so every LP row has exact integer coefficients
   computed purely with `intBin_sum` / `intBin_mul'`.
4. Fast polynomial-time `infoSetHistoryFast`, `infoSetLeFast`, and the five raw history-tuple
   matchers (`rawMatchesEFCE`, `rawMatchesEFCCE`, `rawMatchesNFCCE`, `rawMatchesAFCE`,
   `rawMatchesAFCCE`) with exact correspondence to `EFG.indHistoryTuple`.
5. Polynomial witness-size bound for lists of `RawProfile`s (`length_encList_pureProfileToRaw_le`).
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Matrix Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Real vs. Rational LP Feasibility -/

/-- A system of integer linear inequalities is feasible over `ℚ` (`LPFeasibility`) iff it is
feasible over `ℝ`. -/
theorem mem_LPFeasibility_iff_exists_real (C : List LinearInequality) :
    C ∈ LPFeasibility ↔
      ∃ x : ℕ → ℝ, ∀ c ∈ C,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => (x j : ℝ), fun c hc => ?_⟩
    have h := hx c hc
    have hcast :
        ((∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j : ℚ) : ℝ) ≤
          ((c.bound : ℚ) : ℝ) := by exact_mod_cast h
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hcast
  · rintro ⟨x, hx⟩
    let n : ℕ := (C.map fun c => c.coeffs.length).foldr max 0
    have hn : ∀ c ∈ C, c.coeffs.length ≤ n := by
      have hgen : ∀ (L : List LinearInequality) (c : LinearInequality),
          c ∈ L → c.coeffs.length ≤ (L.map fun d => d.coeffs.length).foldr max 0 := by
        intro L
        induction L with
        | nil => intro _ h; cases h
        | cons a tl ih =>
          intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · exact le_max_left _ _
          · exact (ih c htl).trans (le_max_right _ _)
      exact hgen C
    rw [LPFeasibility.mem_iff_exists_mulVec_le hn]
    by_contra hnoQ
    obtain ⟨y, hy0, hyA, hyb⟩ :=
      (Matrix.not_exists_mulVec_le_iff
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ))
        (fun i => (LPFeasibility.rhs C i : ℚ))).mp hnoQ
    have hreal : ∃ xR : Fin n → ℝ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR ≤
          fun i => (LPFeasibility.rhs C i : ℝ) := by
      refine ⟨fun j => x j.1, fun i => ?_⟩
      have h := hx _ (List.getElem_mem i.2)
      simp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply,
        LPFeasibility.rhs]
      rw [Fin.sum_univ_eq_sum_range (fun j => ((C[i.1].coeffs.getD j 0 : ℤ) : ℝ) * x j)]
      rw [← Finset.sum_subset (Finset.range_mono (hn _ (List.getElem_mem i.2))) fun j _ hj => by
        simp only [Finset.mem_range, not_lt] at hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj, Option.getD_none]
        simp]
      exact h
    have hcontra := (Matrix.exists_mulVec_le_iff
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ))
      (fun i => (LPFeasibility.rhs C i : ℝ))).mp hreal
      (fun i => (y i : ℝ))
      (fun i => by change (0 : ℝ) ≤ (y i : ℝ); exact_mod_cast (hy0 i : (0 : ℚ) ≤ y i))
      (by
        ext j
        have hj := congr_fun hyA j
        simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
        have hc : ((∑ i : Fin C.length, y i * (LPFeasibility.matrix C n i j : ℚ) : ℚ) : ℝ) =
            ((0 : ℚ) : ℝ) := congrArg (Rat.cast : ℚ → ℝ) hj
        simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using hc)
    have hlt : (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (LPFeasibility.rhs C i : ℝ)) < 0 := by
      simp only [dotProduct] at hyb ⊢
      have hc : ((∑ i : Fin C.length, y i * (LPFeasibility.rhs C i : ℚ) : ℚ) : ℝ) <
          ((0 : ℚ) : ℝ) := by exact_mod_cast hyb
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using hc
    linarith

/-! ### 2. Black-Box `NP` Membership via Support-Guessing LP Emitters -/

/-- An unsatisfiable 1-row integer LP (`0 ≤ -1`), used as the rejection fallback when a guard
fails. -/
private def infeasibleLP : List LinearInequality := [⟨[], -1⟩]

private theorem infeasibleLP_not_mem : infeasibleLP ∉ LPFeasibility := by
  rintro ⟨x, hx⟩
  have h := hx ⟨[], -1⟩ (by simp [infeasibleLP])
  norm_num at h

/-- **Black-box `NP` membership via polytime LP emission**: if `A` is characterized by the
existence of a decoded witness `w` satisfying a polynomial-time guard `guard` and yielding a
feasible integer LP `emit (a, w) ∈ LPFeasibility`, with polynomial witness encoding length, then
`A ∈ NP encA`. -/
theorem mem_NP_of_polyTime_LP {α ω : Type} {encA : α ↪ List Bool} {encW : ω ↪ List Bool}
    (D : Decoder encW) {A : Set α}
    {guard : α × ω → Bool} {emit : α × ω → List LinearInequality}
    (hguard : ComputableInPolyTime guard (encPair encA encW) encBool)
    (hemit : ComputableInPolyTime emit (encPair encA encW) LPFeasibility.encSystem)
    (pW : Polynomial ℕ)
    (hsound : ∀ a w, guard (a, w) = true → emit (a, w) ∈ LPFeasibility → a ∈ A)
    (hcomplete : ∀ a ∈ A, ∃ w, guard (a, w) = true ∧ emit (a, w) ∈ LPFeasibility ∧
      (encW w).length ≤ pW.eval (encA a).length) :
    A ∈ NP encA := by
  let Lpair : Set (α × ω) := {p | guard p = true ∧ emit p ∈ LPFeasibility}
  have hLpair_NP : Lpair ∈ NP (encPair encA encW) := by
    have hred : PolyTimeReducible (encPair encA encW) LPFeasibility.encSystem
        Lpair LPFeasibility := by
      refine ⟨fun p => if guard p then emit p else infeasibleLP, ?_, fun p => ?_⟩
      · exact ComputableInPolyTime.ite hguard hemit (const infeasibleLP)
      · cases hg : guard p with
        | true => simp [Lpair, hg]
        | false => simp [Lpair, hg, infeasibleLP_not_mem]
    exact hred.mem_NP LPFeasibility.mem_NP
  obtain ⟨q, V, hV_poly, hV_ver⟩ := Cslib.Complexity.mem_NP.mp hLpair_NP
  let check : α × (ω × List Bool) → Bool := fun z =>
    decide (z.2.2.length = q.eval (encPair encA encW (z.1, z.2.1)).length) &&
      V ((z.1, z.2.1), z.2.2)
  have hcheck_poly : ComputableInPolyTime check
      (encPair encA (encPair encW encBits)) encBool := by
    let encIn := encPair encA (encPair encW encBits)
    have ha : ComputableInPolyTime (fun z : α × (ω × List Bool) => z.1) encIn encA := fst _ _
    have hwu : ComputableInPolyTime (fun z : α × (ω × List Bool) => z.2) encIn
        (encPair encW encBits) := snd _ _
    have hw : ComputableInPolyTime (fun z : α × (ω × List Bool) => z.2.1) encIn encW :=
      (fst encW encBits).comp hwu
    have hu : ComputableInPolyTime (fun z : α × (ω × List Bool) => z.2.2) encIn encBits :=
      (snd encW encBits).comp hwu
    have haw : ComputableInPolyTime (fun z : α × (ω × List Bool) => (z.1, z.2.1))
        encIn (encPair encA encW) := ha.prod hw
    have huLen : ComputableInPolyTime (fun z : α × (ω × List Bool) => z.2.2.length)
        encIn encUnary := (length encBool).comp hu
    have hqLen : ComputableInPolyTime
        (fun z : α × (ω × List Bool) => q.eval (encPair encA encW (z.1, z.2.1)).length)
        encIn encUnary :=
      (unary_eval q).comp ((encoding_length (encPair encA encW)).comp haw)
    exact bool_and' (decide_eq' huLen hqLen) (hV_poly.comp (haw.prod hu))
  let pTotal : Polynomial ℕ :=
    2 * pW + 1 + q.comp (2 * Polynomial.X + 1 + pW)
  refine mem_NP_of_check (D.pair Decoder.bits) (p := pTotal) hcheck_poly ?_ ?_
  · intro a ⟨w, u⟩ hck
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hck
    have hmem : (a, w) ∈ Lpair := (hV_ver (a, w)).mpr ⟨u, hck.1, hck.2⟩
    exact hsound a w hmem.1 hmem.2
  · intro a ha
    obtain ⟨w, hgw, hlp, hwlen⟩ := hcomplete a ha
    have hmem : (a, w) ∈ Lpair := ⟨hgw, hlp⟩
    obtain ⟨u, hulen, hVu⟩ := (hV_ver (a, w)).mp hmem
    refine ⟨(w, u), ?_, ?_⟩
    · simp [check, hulen, hVu]
    · have hpair_aw : (encPair encA encW (a, w)).length ≤
          2 * (encA a).length + 1 + pW.eval (encA a).length := by
        rw [length_encPair]
        dsimp only
        omega
      have hq_le : q.eval (encPair encA encW (a, w)).length ≤
          q.eval (2 * (encA a).length + 1 + pW.eval (encA a).length) :=
        q.eval_mono hpair_aw
      rw [length_encPair]
      simp only [encBits, Function.Embedding.refl_apply, pTotal, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp,
        Polynomial.eval_X]
      omega

/-! ### 3. Global Denominator Clearing and Integer Scaling -/

/-- Exact integer scaling lemma: whenever `(q.den : ℤ) ∣ D`, the numerator of `(D : ℚ) * q` equals
`(D : ℚ) * q` as a rational (and real) number. -/
theorem rat_num_mul_eq {D : ℤ} {q : ℚ} (hdvd : (q.den : ℤ) ∣ D) :
    ((((D : ℚ) * q).num : ℤ) : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, rfl⟩ := hdvd
  have hq : (((q.den : ℤ) * k : ℤ) : ℚ) * q = ((q.num * k : ℤ) : ℚ) := by
    push_cast
    rw [mul_comm ((q.den : ℕ) : ℚ), mul_assoc, Rat.den_mul_eq_num, mul_comm]
  rw [hq, Rat.num_intCast]

theorem rat_num_mul_eq_real {D : ℤ} {q : ℚ} (hdvd : (q.den : ℤ) ∣ D) :
    ((((D : ℚ) * q).num : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (rat_num_mul_eq hdvd)
  simpa only [Rat.cast_intCast, Rat.cast_mul] using h

private theorem int_list_prod_pos {l : List ℤ} (h : ∀ z ∈ l, (0 : ℤ) < z) :
    (0 : ℤ) < l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons]
    exact mul_pos (h a (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- Product of all denominators of `G.chanceReachFast v` across `v < G.nodes.length`. -/
@[expose] def EFG.chanceLeafDenom (G : EFG) : ℤ :=
  ((List.range G.nodes.length).map fun v => ((G.chanceReachFast v).den : ℤ)).prod

/-- Product of all payoff denominators across all leaf nodes of `G`. -/
@[expose] def EFG.payoffDenom (G : EFG) : ℤ :=
  (G.nodes.flatMap fun ns =>
    match ns with
    | .leaf ps => ps.map fun q => (q.den : ℤ)
    | _ => []).prod

/-- Combined positive integer denominator clearing `G.chanceReachFast v * G.payoff v i`. -/
@[expose] def EFG.cpDenom (G : EFG) : ℤ :=
  G.chanceLeafDenom * G.payoffDenom

/-- Exact integer scaling of `G.chanceReachFast v * G.payoff v i` by `G.cpDenom`. -/
@[expose] def EFG.scaledLeafPayoff (G : EFG) (v i : ℕ) : ℤ :=
  ((G.chanceLeafDenom : ℚ) * G.chanceReachFast v).num *
    ((G.payoffDenom : ℚ) * G.payoff v i).num

/-- Product of all objective-weight denominators of `inst`. -/
@[expose] def EFGInstance.weightDenom (inst : EFGInstance) : ℤ :=
  (inst.objWeights.map fun q => (q.den : ℤ)).prod

/-- Combined positive integer denominator clearing the objective row of `inst`. -/
@[expose] def EFGInstance.objDenom (inst : EFGInstance) : ℤ :=
  inst.game.cpDenom * inst.weightDenom * (inst.threshold.den : ℤ)

/-- Integer-scaled threshold `objDenom * threshold`. -/
@[expose] def EFGInstance.scaledObjThresh (inst : EFGInstance) : ℤ :=
  ((inst.objDenom : ℚ) * inst.threshold).num

/-- Integer-scaled weight `weightDenom * threshold.den * objWeights[i]`. -/
@[expose] def EFGInstance.scaledObjWeight (inst : EFGInstance) (i : ℕ) : ℤ :=
  (((inst.weightDenom * (inst.threshold.den : ℤ) : ℤ) : ℚ) * inst.objWeights.getD i 0).num

/-- Integer-scaled pure objective value `objDenom * inst.pureObjValue raw`. -/
@[expose] def EFGInstance.scaledPureObj (inst : EFGInstance) (raw : RawProfile) : ℤ :=
  ((List.range inst.game.numPlayers).map fun i =>
    inst.scaledObjWeight i *
      ((List.range inst.game.nodes.length).map fun v =>
        if inst.game.isLeaf v && rawMatchesNode inst.game raw v then
          inst.game.scaledLeafPayoff v i
        else 0).sum).sum

theorem EFG.chanceLeafDenom_pos (G : EFG) : (0 : ℤ) < G.chanceLeafDenom := by
  unfold EFG.chanceLeafDenom
  apply int_list_prod_pos
  intro z hz
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
  exact_mod_cast (G.chanceReachFast v).den_pos

theorem EFG.payoffDenom_pos (G : EFG) : (0 : ℤ) < G.payoffDenom := by
  unfold EFG.payoffDenom
  apply int_list_prod_pos
  intro z hz
  obtain ⟨ns, _, hns⟩ := List.mem_flatMap.mp hz
  cases ns with
  | leaf ps =>
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hns
    exact_mod_cast q.den_pos
  | chance _ => cases hns
  | decision _ _ _ => cases hns

theorem EFG.cpDenom_pos (G : EFG) : (0 : ℤ) < G.cpDenom :=
  mul_pos G.chanceLeafDenom_pos G.payoffDenom_pos

theorem EFG.chanceReachFast_den_dvd (G : EFG) {v : ℕ} (hv : v < G.nodes.length) :
    ((G.chanceReachFast v).den : ℤ) ∣ G.chanceLeafDenom := by
  unfold EFG.chanceLeafDenom
  exact List.dvd_prod (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)

theorem EFG.payoff_den_dvd (G : EFG) (v i : ℕ) :
    ((G.payoff v i).den : ℤ) ∣ G.payoffDenom := by
  simp only [EFG.payoff_eq]
  cases hget : G.nodes[v]? with
  | none => simp
  | some ns =>
    have hns_mem : ns ∈ G.nodes := List.mem_of_getElem? hget
    cases ns with
    | chance _ => simp
    | decision _ _ _ => simp
    | leaf ps =>
      dsimp only
      by_cases hi : i < ps.length
      · have hq_mem : ps.getD i 0 ∈ ps := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        unfold EFG.payoffDenom
        exact List.dvd_prod (List.mem_flatMap.mpr ⟨.leaf ps, hns_mem,
          List.mem_map.mpr ⟨ps.getD i 0, hq_mem, rfl⟩⟩)
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
        simp

theorem EFG.scaledLeafPayoff_cast_real {G : EFG} (hG : G.Valid) {v : ℕ} (hv : v < G.nodes.length)
    (i : ℕ) :
    (G.scaledLeafPayoff v i : ℝ) =
      (G.cpDenom : ℝ) * ((G.chanceReach v : ℝ) * (G.payoff v i : ℝ)) := by
  unfold EFG.scaledLeafPayoff EFG.cpDenom
  rw [Int.cast_mul, Int.cast_mul]
  rw [rat_num_mul_eq_real (G.chanceReachFast_den_dvd hv),
    rat_num_mul_eq_real (G.payoff_den_dvd v i),
    G.chanceReachFast_eq_chanceReach hG.1 hv]
  ring

theorem EFGInstance.weightDenom_pos (inst : EFGInstance) : (0 : ℤ) < inst.weightDenom := by
  unfold EFGInstance.weightDenom
  apply int_list_prod_pos
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact_mod_cast q.den_pos

theorem EFGInstance.objDenom_pos (inst : EFGInstance) : (0 : ℤ) < inst.objDenom :=
  mul_pos (mul_pos inst.game.cpDenom_pos inst.weightDenom_pos)
    (by exact_mod_cast inst.threshold.den_pos)

theorem EFGInstance.scaledObjThresh_cast_real (inst : EFGInstance) :
    (inst.scaledObjThresh : ℝ) = (inst.objDenom : ℝ) * (inst.threshold : ℝ) := by
  unfold EFGInstance.scaledObjThresh
  exact rat_num_mul_eq_real ⟨inst.game.cpDenom * inst.weightDenom, by
    unfold EFGInstance.objDenom; ring⟩

theorem EFGInstance.scaledObjWeight_cast_real (inst : EFGInstance) (i : ℕ) :
    (inst.scaledObjWeight i : ℝ) =
      (inst.weightDenom : ℝ) * (inst.threshold.den : ℝ) * ((inst.objWeights.getD i 0 : ℚ) : ℝ) := by
  unfold EFGInstance.scaledObjWeight
  have hdvd : ((inst.objWeights.getD i 0).den : ℤ) ∣
      inst.weightDenom * (inst.threshold.den : ℤ) := by
    by_cases hi : i < inst.objWeights.length
    · have hmem : inst.objWeights.getD i 0 ∈ inst.objWeights := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact dvd_mul_of_dvd_left
        (List.dvd_prod (List.mem_map.mpr ⟨_, hmem, rfl⟩)) _
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
      simp
  rw [rat_num_mul_eq_real hdvd]
  push_cast
  rfl

private theorem int_list_sum_map_range_eq_sum_fin (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k.1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem real_list_sum_map_range_eq_sum_fin (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k.1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

theorem EFGInstance.scaledPureObj_cast_real {inst : EFGInstance} (hG : inst.game.Valid)
    {raw : RawProfile} (hraw : rawProfileValid inst.game raw = true) :
    (inst.scaledPureObj raw : ℝ) =
      (inst.objDenom : ℝ) * inst.pureObjValue (rawToPureProfile hG raw hraw) := by
  classical
  unfold EFGInstance.scaledPureObj; simp only [EFGInstance.pureObjValue_eq]
  rw [int_list_sum_map_range_eq_sum_fin]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map, real_list_sum_map_range_eq_sum_fin]
  simp only [Function.comp_apply]
  rw [inst.scaledObjWeight_cast_real i.1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [EFG.leaves_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : inst.game.isLeaf v.1 = true
  · simp only [hleaf, Bool.true_and]
    rw [inst.game.indNode_eq_ite]
    by_cases hm : rawMatchesNode inst.game raw v.1 = true
    · have hm' : inst.game.matchesNode (rawToPureProfile hG raw hraw) v.1 :=
        (rawMatchesNode_eq_true_iff hG hraw v.2).mp hm
      simp only [hm, ↓reduceIte, hm', mul_one]
      rw [inst.game.scaledLeafPayoff_cast_real hG v.2 i.1]
      unfold EFGInstance.objDenom
      push_cast
      ring
    · have hm' : ¬ inst.game.matchesNode (rawToPureProfile hG raw hraw) v.1 := by
        intro h; exact hm ((rawMatchesNode_eq_true_iff hG hraw v.2).mpr h)
      simp [hm, hm']
  · simp [hleaf]

/-! ### 4. Polynomial-Time Computability of Scaling Primitives -/

@[fun_prop]
theorem computableInPolyTime_chanceLeafDenom :
    ComputableInPolyTime EFG.chanceLeafDenom encEFG encIntBin := by
  have hlen : ComputableInPolyTime (fun G : EFG => G.nodes.length) encEFG encUnary :=
    (length encNodeSpec).comp (encEFG_nodes_polyTime id')
  have hstep : ComputableInPolyTime
      (fun p : EFG × ℕ => ((p.1.chanceReachFast p.2).den : ℤ))
      (encPair encEFG encUnary) encIntBin :=
    intBin_natCast.comp (rat_den.comp computableInPolyTime_chanceReachFast)
  exact intBin_prod.comp (mapWithInput (unary_range' hlen) hstep)

@[fun_prop]
theorem computableInPolyTime_payoffDenom :
    ComputableInPolyTime EFG.payoffDenom encEFG encIntBin := by
  have h0 : ComputableInPolyTime
      (fun p : Unit × List ℚ => p.2.map fun q => (q.den : ℤ))
      (encPair encUnit (encList encRat)) (encList encIntBin) :=
    (map (intBin_natCast.comp rat_den)).comp (snd encUnit _)
  have hns : ComputableInPolyTime
      (fun ns : NodeSpec =>
        match ns with
        | .leaf ps => ps.map fun q => (q.den : ℤ)
        | _ => [])
      encNodeSpec (encList encIntBin) := by
    have helim := (encNodeSpec_elim_polyTime h0 (const []) (const [])).comp
      ((const (encIn := encNodeSpec) ()).prod id')
    exact helim.of_enc_eq fun ns => by cases ns <;> rfl
  have hflat : ComputableInPolyTime
      (fun G : EFG => (G.nodes.map fun ns =>
        match ns with
        | .leaf ps => ps.map fun q => (q.den : ℤ)
        | _ => []).flatten.prod)
      encEFG encIntBin :=
    intBin_prod.comp ((flatten encIntBin).comp ((map hns).comp (encEFG_nodes_polyTime id')))
  exact hflat.of_enc_eq fun G => by rw [EFG.payoffDenom, List.flatMap_def]; rfl

@[fun_prop]
theorem computableInPolyTime_cpDenom :
    ComputableInPolyTime EFG.cpDenom encEFG encIntBin :=
  (intBin_mul' computableInPolyTime_chanceLeafDenom computableInPolyTime_payoffDenom).of_enc_eq
    fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_scaledLeafPayoff :
    ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.scaledLeafPayoff p.2.1 p.2.2)
      (encPair encEFG (encPair encUnary encUnary)) encIntBin := by
  let encIn := encPair encEFG (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1) encIn encEFG := fst _ _
  have hv : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.2.1) encIn encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hi : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.2.2) encIn encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hDc : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => (p.1.chanceLeafDenom : ℚ))
      encIn encRat :=
    (rat_intCast.comp (computableInPolyTime_chanceLeafDenom.comp hG)).of_enc_eq fun _ => rfl
  have hDp : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => (p.1.payoffDenom : ℚ))
      encIn encRat :=
    (rat_intCast.comp (computableInPolyTime_payoffDenom.comp hG)).of_enc_eq fun _ => rfl
  have hch : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.chanceReachFast p.2.1)
      encIn encRat :=
    (computableInPolyTime_chanceReachFast.comp (hG.prod hv)).of_enc_eq fun _ => rfl
  have hpay : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.payoff p.2.1 p.2.2)
      encIn encRat :=
    (computableInPolyTime_payoff.comp (hG.prod (hv.prod hi))).of_enc_eq fun _ => rfl
  have h1 : ComputableInPolyTime
      (fun p : EFG × (ℕ × ℕ) => ((p.1.chanceLeafDenom : ℚ) * p.1.chanceReachFast p.2.1).num)
      encIn encIntBin := (rat_num.comp (rat_mul' hDc hch)).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun p : EFG × (ℕ × ℕ) => ((p.1.payoffDenom : ℚ) * p.1.payoff p.2.1 p.2.2).num)
      encIn encIntBin := (rat_num.comp (rat_mul' hDp hpay)).of_enc_eq fun _ => rfl
  exact (intBin_mul' h1 h2).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_weightDenom :
    ComputableInPolyTime EFGInstance.weightDenom encEFGInstance encIntBin :=
  intBin_prod.comp ((map (intBin_natCast.comp rat_den)).comp
    (encEFGInstance_objWeights_polyTime id'))

@[fun_prop]
theorem computableInPolyTime_objDenom :
    ComputableInPolyTime EFGInstance.objDenom encEFGInstance encIntBin := by
  have hcp := computableInPolyTime_cpDenom.comp (encEFGInstance_game_polyTime id')
  have hw := computableInPolyTime_weightDenom
  have ht := intBin_natCast.comp (rat_den.comp (encEFGInstance_threshold_polyTime id'))
  exact (intBin_mul' (intBin_mul' hcp hw) ht).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_scaledObjThresh :
    ComputableInPolyTime EFGInstance.scaledObjThresh encEFGInstance encIntBin :=
  (rat_num.comp (rat_mul' (rat_intCast.comp computableInPolyTime_objDenom)
    (encEFGInstance_threshold_polyTime id'))).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_scaledObjWeight :
    ComputableInPolyTime (fun p : EFGInstance × ℕ => p.1.scaledObjWeight p.2)
      (encPair encEFGInstance encUnary) encIntBin := by
  let encIn := encPair encEFGInstance encUnary
  have hI : ComputableInPolyTime (fun p : EFGInstance × ℕ => p.1) encIn encEFGInstance := fst _ _
  have hi : ComputableInPolyTime (fun p : EFGInstance × ℕ => p.2) encIn encUnary := snd _ _
  have hw := computableInPolyTime_weightDenom.comp hI
  have ht := intBin_natCast.comp (rat_den.comp (encEFGInstance_threshold_polyTime hI))
  have hD := rat_intCast.comp (intBin_mul' hw ht)
  have hwi := listGetDWithInput (encEFGInstance_objWeights_polyTime hI) hi (0 : ℚ)
  exact (rat_num.comp (rat_mul' hD hwi)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_scaledPureObj :
    ComputableInPolyTime (fun p : EFGInstance × RawProfile => p.1.scaledPureObj p.2)
      (encPair encEFGInstance encRawProfile) encIntBin := by
  let encIR := encPair encEFGInstance encRawProfile
  have hI : ComputableInPolyTime (fun p : EFGInstance × RawProfile => p.1)
      encIR encEFGInstance := fst _ _
  have hraw : ComputableInPolyTime (fun p : EFGInstance × RawProfile => p.2)
      encIR encRawProfile := snd _ _
  have hG : ComputableInPolyTime (fun p : EFGInstance × RawProfile => p.1.game)
      encIR encEFG := encEFGInstance_game_polyTime hI
  have hnp : ComputableInPolyTime (fun p : EFGInstance × RawProfile => p.1.game.numPlayers)
      encIR encUnary := encEFG_numPlayers_polyTime hG
  have hstepP : ComputableInPolyTime
      (fun q : (EFGInstance × RawProfile) × ℕ =>
        q.1.1.scaledObjWeight q.2 *
          ((List.range q.1.1.game.nodes.length).map fun v =>
            if q.1.1.game.isLeaf v && rawMatchesNode q.1.1.game q.1.2 v then
              q.1.1.game.scaledLeafPayoff v q.2
            else 0).sum)
      (encPair encIR encUnary) encIntBin := by
    let encQ := encPair encIR encUnary
    have hq1 := fst encIR encUnary
    have hqi := snd encIR encUnary
    have hqI := hI.comp hq1
    have hqG := hG.comp hq1
    have hqraw := hraw.comp hq1
    have hnodesLen : ComputableInPolyTime
        (fun q : (EFGInstance × RawProfile) × ℕ => q.1.1.game.nodes.length) encQ encUnary :=
      (length encNodeSpec).comp (encEFG_nodes_polyTime hqG)
    have hstepV : ComputableInPolyTime
        (fun r : ((EFGInstance × RawProfile) × ℕ) × ℕ =>
          if (r.1.1.1.game.isLeaf r.2 && rawMatchesNode r.1.1.1.game r.1.1.2 r.2) = true then
            r.1.1.1.game.scaledLeafPayoff r.2 r.1.2
          else 0)
        (encPair encQ encUnary) encIntBin := by
      have hr1 := fst encQ encUnary
      have hrv := snd encQ encUnary
      have hrG := hqG.comp hr1
      have hrraw := hqraw.comp hr1
      have hri := hqi.comp hr1
      have hleaf := computableInPolyTime_isLeaf.comp (hrG.prod hrv)
      have hmatch := computableInPolyTime_rawMatchesNode.comp ((hrG.prod hrraw).prod hrv)
      have hval := computableInPolyTime_scaledLeafPayoff.comp (hrG.prod (hrv.prod hri))
      exact (ComputableInPolyTime.ite (bool_and' hleaf hmatch) hval (const (0 : ℤ))).of_enc_eq
        fun _ => rfl
    have hmapV := mapWithInput (f := fun (q : (EFGInstance × RawProfile) × ℕ) (v : ℕ) =>
        if q.1.1.game.isLeaf v && rawMatchesNode q.1.1.game q.1.2 v then
          q.1.1.game.scaledLeafPayoff v q.2
        else 0)
      (unary_range' hnodesLen) hstepV
    have hsumV := intBin_sum.comp hmapV
    have hw := computableInPolyTime_scaledObjWeight.comp (hqI.prod hqi)
    exact (intBin_mul' hw hsumV).of_enc_eq fun _ => rfl
  exact (intBin_sum.comp (mapWithInput (unary_range' hnp) hstepP)).of_enc_eq fun _ => rfl

/-! ### 5. Fast Information-Set History, Precedence, and Raw Deviation Matchers -/

/-- Fast polynomial-time version of `EFG.infoSetHistory` using `playerHistoryFast`. -/
@[expose] def EFG.infoSetHistoryFast (G : EFG) (i I : ℕ) : List (ℕ × ℕ) :=
  let ds := (List.range G.nodes.length).filter fun u => G.isDecisionOf u i I
  if ds.isEmpty then [] else G.playerHistoryFast i (ds.getD 0 0)

theorem EFG.infoSetHistoryFast_eq {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    (I : G.InfoSet i) :
    G.infoSetHistoryFast i.1 I.1 = G.infoSetHistory I := by
  unfold EFG.infoSetHistoryFast
  set ds := (List.range G.nodes.length).filter fun u => G.isDecisionOf u i.1 I.1
  obtain ⟨u₀, hu₀⟩ := G.exists_node_in_infoSet I
  have hmem₀ : u₀.1 ∈ ds := List.mem_filter.mpr ⟨List.mem_range.mpr u₀.2, hu₀⟩
  have hne : ds ≠ [] := fun h => by rw [h] at hmem₀; cases hmem₀
  have hemp : ds.isEmpty = false := by
    cases hds : ds with
    | nil => exact absurd hds hne
    | cons _ _ => rfl
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < ds.length := List.length_pos_of_ne_nil hne
  have hget : ds.getD 0 0 = ds[0] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  rw [hget]
  have h0mem : ds[0] ∈ ds := List.getElem_mem hpos
  obtain ⟨h0range, h0dec⟩ := List.mem_filter.mp h0mem
  have h0lt : ds[0] < G.nodes.length := List.mem_range.mp h0range
  rw [G.playerHistoryFast_eq_playerHistory hG.1 h0lt]
  exact (G.infoSetHistory_eq_of_isDecisionOf hG (v := ⟨ds[0], h0lt⟩) h0dec).symm

/-- Fast decidable version of `EFG.infoSetLe`. -/
@[expose] def EFG.infoSetLeFast (G : EFG) (i I J : ℕ) : Bool :=
  (List.range G.nodes.length).any fun u =>
    G.isDecisionOf u i I &&
    (List.range G.nodes.length).any fun v =>
      G.isDecisionOf v i J && G.isAncestorFast u v

theorem EFG.infoSetLeFast_eq_true_iff {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    (I J : G.InfoSet i) :
    G.infoSetLeFast i.1 I.1 J.1 = true ↔ G.infoSetLe i I J := by
  unfold EFG.infoSetLeFast; simp only [EFG.infoSetLe_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu, hdecU, v, hv, hdecV, hanc⟩
    rw [G.isAncestorFast_eq_isAncestor hG.1 hv] at hanc
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hdecU, hdecV, hanc⟩
  · rintro ⟨u, v, hdecU, hdecV, hanc⟩
    refine ⟨u.1, u.2, hdecU, v.1, v.2, hdecV, ?_⟩
    rwa [G.isAncestorFast_eq_isAncestor hG.1 v.2]

/-- Whether `raw` matches every `(J, b)` pair in player `p`'s history `h`. -/
@[expose] def rawMatchesHist (G : EFG) (raw : RawProfile) (p : ℕ) (h : List (ℕ × ℕ)) : Bool :=
  h.all fun pair => decide (rawAction G raw p pair.1 = pair.2)

/-- Whether `raw` matches the path to node `v` for every player `p ≠ i`. -/
@[expose] def rawMatchesOtherPlayers (G : EFG) (raw : RawProfile) (i v : ℕ) : Bool :=
  (List.range G.numPlayers).all fun p =>
    decide (p = i) || rawMatchesHist G raw p (G.playerHistoryFast p v)

/-- Fast raw matcher for `G.efceDevHistTuple I a v`. -/
@[expose] def rawMatchesEFCE (G : EFG) (raw : RawProfile) (i I a v : ℕ) : Bool :=
  rawMatchesOtherPlayers G raw i v &&
    rawMatchesHist G raw i (G.infoSetHistoryFast i I) &&
    decide (rawAction G raw i I = a)

/-- Fast raw matcher for `G.efcceDevHistTuple I v`. -/
@[expose] def rawMatchesEFCCE (G : EFG) (raw : RawProfile) (i I v : ℕ) : Bool :=
  rawMatchesOtherPlayers G raw i v &&
    rawMatchesHist G raw i (G.infoSetHistoryFast i I)

/-- Fast raw matcher for `G.nfcceDevHistTuple i v`. -/
@[expose] def rawMatchesNFCCE (G : EFG) (raw : RawProfile) (i v : ℕ) : Bool :=
  rawMatchesOtherPlayers G raw i v

/-- Fast raw matcher for `G.afceDevHistTuple I a v`. -/
@[expose] def rawMatchesAFCE (G : EFG) (raw : RawProfile) (i I a v : ℕ) : Bool :=
  rawMatchesOtherPlayers G raw i v &&
    (G.playerHistoryFast i v).all fun pair =>
      decide (rawAction G raw i pair.1 = if pair.1 = I then a else pair.2)

/-- Fast raw matcher for `G.afcceDevHistTuple I v`. -/
@[expose] def rawMatchesAFCCE (G : EFG) (raw : RawProfile) (i I v : ℕ) : Bool :=
  rawMatchesOtherPlayers G raw i v &&
    (G.playerHistoryFast i v).all fun pair =>
      decide (pair.1 = I) || decide (rawAction G raw i pair.1 = pair.2)

private theorem rawMatchesHist_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {p : Fin G.numPlayers} {h : List (ℕ × ℕ)}
    (hh : ∀ pair ∈ h, pair.1 ∈ G.infoSetsList p.1) :
    rawMatchesHist G raw p.1 h = true ↔
      G.matchesHistory (rawToPureProfile hG raw hraw p) h := by
  unfold rawMatchesHist; simp only [EFG.matchesHistory_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hm pair hp hI; exact hm pair hp
  · intro hm pair hp; exact hm pair hp (hh pair hp)

private theorem rawMatchesOtherPlayers_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} {v : ℕ}
    (hv : v < G.nodes.length) :
    rawMatchesOtherPlayers G raw i.1 v = true ↔
      ∀ j : Fin G.numPlayers, j ≠ i →
        G.matchesHistory (rawToPureProfile hG raw hraw j) (G.playerHistory j.1 v) := by
  unfold rawMatchesOtherPlayers
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hji
    have hj := (h j.1 j.2).resolve_left (fun heq => hji (Fin.ext heq))
    rw [G.playerHistoryFast_eq_playerHistory hG.1 hv] at hj
    exact (rawMatchesHist_eq_true_iff hG hraw fun _ hp =>
      G.mem_infoSetsList_of_mem_playerHistory hp).mp hj
  · intro h p hp
    by_cases hpi : p = i.1
    · exact Or.inl hpi
    · refine Or.inr ?_
      rw [G.playerHistoryFast_eq_playerHistory hG.1 hv]
      exact (rawMatchesHist_eq_true_iff hG hraw fun _ hpair =>
        G.mem_infoSetsList_of_mem_playerHistory hpair).mpr
        (h ⟨p, hp⟩ fun heq => hpi (congrArg Fin.val heq))

private theorem mem_infoSetsList_of_mem_infoSetHistory {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} (I : G.InfoSet i) {pair : ℕ × ℕ}
    (hp : pair ∈ G.infoSetHistory I) : pair.1 ∈ G.infoSetsList i.1 := by
  obtain ⟨u, hu⟩ := G.exists_node_in_infoSet I
  rw [G.infoSetHistory_eq_of_isDecisionOf hG hu] at hp
  exact G.mem_infoSetsList_of_mem_playerHistory hp

theorem rawMatchesEFCE_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    (a : G.Actions i I) {v : ℕ} (hv : v < G.nodes.length) :
    rawMatchesEFCE G raw i.1 I.1 a.1 v = true ↔
      G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.efceDevHistTuple I a v) := by
  unfold rawMatchesEFCE; simp only [EFG.matchesHistoryTuple_iff, EFG.efceDevHistTuple_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [rawMatchesOtherPlayers_eq_true_iff hG hraw hv, G.infoSetHistoryFast_eq hG I,
    rawMatchesHist_eq_true_iff hG hraw (fun _ hp => mem_infoSetsList_of_mem_infoSetHistory hG I hp)]
  constructor
  · rintro ⟨⟨hoth, hhist⟩, hact⟩ j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      intro pair hp hJ
      rcases List.mem_append.mp hp with hp | hp
      · exact hhist pair hp hJ
      · simp only [List.mem_singleton] at hp
        subst hp
        exact hact
    · simp only [hji, ↓reduceIte]
      exact hoth j hji
  · intro h
    refine ⟨⟨fun j hji => ?_, ?_⟩, ?_⟩
    · have hj := h j; simp only [hji, ↓reduceIte] at hj; exact hj
    · have hi := h i; simp only [↓reduceIte] at hi
      intro pair hp hJ
      exact hi pair (List.mem_append_left _ hp) hJ
    · have hi := h i; simp only [↓reduceIte] at hi
      exact hi (I.1, a.1) (List.mem_append_right _ (by simp)) I.2

theorem rawMatchesEFCCE_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    {v : ℕ} (hv : v < G.nodes.length) :
    rawMatchesEFCCE G raw i.1 I.1 v = true ↔
      G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.efcceDevHistTuple I v) := by
  unfold rawMatchesEFCCE; simp only [EFG.matchesHistoryTuple_iff, EFG.efcceDevHistTuple_eq]
  simp only [Bool.and_eq_true]
  rw [rawMatchesOtherPlayers_eq_true_iff hG hraw hv, G.infoSetHistoryFast_eq hG I,
    rawMatchesHist_eq_true_iff hG hraw (fun _ hp => mem_infoSetsList_of_mem_infoSetHistory hG I hp)]
  constructor
  · rintro ⟨hoth, hhist⟩ j
    by_cases hji : j = i
    · subst hji; simpa using hhist
    · simpa [hji] using hoth j hji
  · intro h
    refine ⟨fun j hji => ?_, ?_⟩
    · have hj := h j; simpa [hji] using hj
    · have hi := h i; simpa using hi

theorem rawMatchesNFCCE_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} {v : ℕ}
    (hv : v < G.nodes.length) :
    rawMatchesNFCCE G raw i.1 v = true ↔
      G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.nfcceDevHistTuple i v) := by
  unfold rawMatchesNFCCE; simp only [EFG.matchesHistoryTuple_iff, EFG.nfcceDevHistTuple_eq]
  rw [rawMatchesOtherPlayers_eq_true_iff hG hraw hv]
  constructor
  · intro hoth j
    by_cases hji : j = i
    · subst hji; simp [EFG.matchesHistory_iff]
    · simpa [hji] using hoth j hji
  · intro h j hji
    have hj := h j; simpa [hji] using hj

theorem rawMatchesAFCE_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    (a : G.Actions i I) {v : ℕ} (hv : v < G.nodes.length) :
    rawMatchesAFCE G raw i.1 I.1 a.1 v = true ↔
      G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.afceDevHistTuple I a v) := by
  unfold rawMatchesAFCE; simp only [EFG.matchesHistoryTuple_iff, EFG.afceDevHistTuple_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rw [rawMatchesOtherPlayers_eq_true_iff hG hraw hv, G.playerHistoryFast_eq_playerHistory hG.1 hv]
  constructor
  · rintro ⟨hoth, hself⟩ j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      intro pair hp hJ
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have h1 := hself q hq
      by_cases hqI : q.1 = I.1
      · simp only [hqI, ↓reduceIte, rawToPureProfile_val] at h1 ⊢
        exact h1
      · simp only [hqI, ↓reduceIte, rawToPureProfile_val] at h1 ⊢
        exact h1
    · simpa [hji] using hoth j hji
  · intro h
    refine ⟨fun j hji => by have hj := h j; simpa [hji] using hj, fun q hq => ?_⟩
    have hi := h i
    simp only [↓reduceIte] at hi
    have hqJ : q.1 ∈ G.infoSetsList i.1 := G.mem_infoSetsList_of_mem_playerHistory hq
    have hmem : (if q.1 = I.1 then (I.1, a.1) else q) ∈
        (G.playerHistory i.1 v).map (fun p => if p.1 = I.1 then (I.1, a.1) else p) :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    by_cases hqI : q.1 = I.1
    · have h1 := hi (I.1, a.1) (by simpa [hqI] using hmem) I.2
      simpa [hqI, rawToPureProfile_val] using h1
    · have h1 := hi q (by simpa [hqI] using hmem) hqJ
      simpa [hqI, rawToPureProfile_val] using h1

theorem rawMatchesAFCCE_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    {v : ℕ} (hv : v < G.nodes.length) :
    rawMatchesAFCCE G raw i.1 I.1 v = true ↔
      G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.afcceDevHistTuple I v) := by
  unfold rawMatchesAFCCE; simp only [EFG.matchesHistoryTuple_iff, EFG.afcceDevHistTuple_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [rawMatchesOtherPlayers_eq_true_iff hG hraw hv, G.playerHistoryFast_eq_playerHistory hG.1 hv]
  constructor
  · rintro ⟨hoth, hself⟩ j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      intro pair hp hJ
      obtain ⟨hpmem, hpne⟩ := List.mem_filter.mp hp
      exact (hself pair hpmem).resolve_left (of_decide_eq_true hpne)
    · simpa [hji] using hoth j hji
  · intro h
    refine ⟨fun j hji => by have hj := h j; simpa [hji] using hj, fun q hq => ?_⟩
    by_cases hqI : q.1 = I.1
    · exact Or.inl hqI
    · refine Or.inr ?_
      have hi := h i
      simp only [↓reduceIte] at hi
      exact hi q (List.mem_filter.mpr ⟨hq, decide_eq_true hqI⟩)
        (G.mem_infoSetsList_of_mem_playerHistory hq)

/-! ### 6. Polynomial-Time Computability of History, Precedence, and Raw Matchers -/

@[fun_prop]
theorem computableInPolyTime_infoSetHistoryFast :
    ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.infoSetHistoryFast p.2.1 p.2.2)
      (encPair encEFG (encPair encUnary encNat)) (encList (encPair encNat encUnary)) := by
  let encIn := encPair encEFG (encPair encUnary encNat)
  have hG : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1) encIn encEFG := fst _ _
  have hi : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.2.1) encIn encUnary :=
    (fst encUnary encNat).comp (snd _ _)
  have hI : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.2.2) encIn encNat :=
    (snd encUnary encNat).comp (snd _ _)
  have hlen : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.nodes.length) encIn encUnary :=
    (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hpred : ComputableInPolyTime
      (fun q : (EFG × (ℕ × ℕ)) × ℕ => q.1.1.isDecisionOf q.2 q.1.2.1 q.1.2.2)
      (encPair encIn encUnary) encBool :=
    computableInPolyTime_isDecisionOf.comp
      ((hG.comp (fst _ _)).prod ((snd _ _).prod
        ((unary_to_binary.comp (hi.comp (fst _ _))).prod (hI.comp (fst _ _)))))
  have hds : ComputableInPolyTime
      (fun p : EFG × (ℕ × ℕ) =>
        (List.range p.1.nodes.length).filter fun u => p.1.isDecisionOf u p.2.1 p.2.2)
      encIn (encList encUnary) :=
    filterWithInput (unary_range' hlen) hpred
  have hemp : ComputableInPolyTime
      (fun p : EFG × (ℕ × ℕ) =>
        ((List.range p.1.nodes.length).filter fun u => p.1.isDecisionOf u p.2.1 p.2.2).isEmpty)
      encIn encBool :=
    (decide_eq' ((length encUnary).comp hds) (const 0)).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      congr 1
      exact Bool.eq_iff_iff.mpr (by simp)
  have hu0 := listGetDWithInput hds (const 0) 0
  have hhist := computableInPolyTime_playerHistoryFast.comp
    (hG.prod ((unary_to_binary.comp hi).prod hu0))
  exact (ComputableInPolyTime.ite hemp (const []) hhist).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_infoSetLeFast :
    ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.1.infoSetLeFast p.2.1 p.2.2.1 p.2.2.2)
      (encPair encEFG (encPair encUnary (encPair encNat encNat))) encBool := by
  let encIn := encPair encEFG (encPair encUnary (encPair encNat encNat))
  have hG : ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.1) encIn encEFG := fst _ _
  have hi : ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.2.1) encIn encUnary :=
    (fst encUnary (encPair encNat encNat)).comp (snd _ _)
  have hI : ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.2.2.1) encIn encNat :=
    (fst encNat encNat).comp ((snd encUnary (encPair encNat encNat)).comp (snd _ _))
  have hJ : ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.2.2.2) encIn encNat :=
    (snd encNat encNat).comp ((snd encUnary (encPair encNat encNat)).comp (snd _ _))
  have hlen : ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.1.nodes.length)
      encIn encUnary := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstepU : ComputableInPolyTime
      (fun q : (EFG × (ℕ × (ℕ × ℕ))) × ℕ =>
        q.1.1.isDecisionOf q.2 q.1.2.1 q.1.2.2.1 &&
        (List.range q.1.1.nodes.length).any fun v =>
          q.1.1.isDecisionOf v q.1.2.1 q.1.2.2.2 && q.1.1.isAncestorFast q.2 v)
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hq1 := fst encIn encUnary
    have hqu := snd encIn encUnary
    have hdecU := computableInPolyTime_isDecisionOf.comp
      ((hG.comp hq1).prod (hqu.prod
        ((unary_to_binary.comp (hi.comp hq1)).prod (hI.comp hq1))))
    have hstepV : ComputableInPolyTime
        (fun r : ((EFG × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
          r.1.1.1.isDecisionOf r.2 r.1.1.2.1 r.1.1.2.2.2 && r.1.1.1.isAncestorFast r.1.2 r.2)
        (encPair encQ encUnary) encBool := by
      let encR := encPair encQ encUnary
      have hr1 := fst encQ encUnary
      have hrv := snd encQ encUnary
      have hrG := (hG.comp hq1).comp hr1
      have hdecV := computableInPolyTime_isDecisionOf.comp
        (hrG.prod (hrv.prod
          ((unary_to_binary.comp ((hi.comp hq1).comp hr1)).prod ((hJ.comp hq1).comp hr1))))
      have hanc := computableInPolyTime_isAncestorFast.comp
        (hrG.prod ((hqu.comp hr1).prod hrv))
      exact bool_and' hdecV hanc
    exact bool_and' hdecU (anyWithInput (unary_range' (hlen.comp hq1)) hstepV)
  exact anyWithInput (unary_range' hlen) hstepU

private theorem rawAction_pairStep_polyTime {α : Type} {encIn : α ↪ List Bool}
    {fGR : α → EFG × RawProfile} {fp : α → ℕ}
    (hGR : ComputableInPolyTime fGR encIn (encPair encEFG encRawProfile))
    (hp : ComputableInPolyTime fp encIn encUnary) :
    ComputableInPolyTime
      (fun q : α × (ℕ × ℕ) => rawAction (fGR q.1).1 (fGR q.1).2 (fp q.1) q.2.1)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
  computableInPolyTime_rawAction.comp
    ((hGR.comp (fst encIn (encPair encNat encUnary))).prod
      ((hp.comp (fst encIn (encPair encNat encUnary))).prod
        ((fst encNat encUnary).comp (snd encIn (encPair encNat encUnary)))))

@[fun_prop]
theorem computableInPolyTime_rawMatchesHist :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × (ℕ × List (ℕ × ℕ)) =>
        rawMatchesHist p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair encUnary (encList (encPair encNat encUnary)))) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encPH := encPair encUnary (encList (encPair encNat encUnary))
  let encIn := encPair encGR encPH
  have hGR := fst encGR encPH
  have hp := (fst encUnary (encList (encPair encNat encUnary))).comp (snd encGR encPH)
  have hh := (snd encUnary (encList (encPair encNat encUnary))).comp (snd encGR encPH)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) =>
        decide (rawAction q.1.1.1 q.1.1.2 q.1.2.1 q.2.1 = q.2.2))
      (encPair encIn (encPair encNat encUnary)) encBool :=
    decide_eq' (rawAction_pairStep_polyTime hGR hp)
      ((snd encNat encUnary).comp (snd encIn (encPair encNat encUnary)))
  exact allWithInput hh hstep

@[fun_prop]
theorem computableInPolyTime_rawMatchesOtherPlayers :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × (ℕ × ℕ) =>
        rawMatchesOtherPlayers p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG encRawProfile) (encPair encUnary encUnary)) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encIV := encPair encUnary encUnary
  let encIn := encPair encGR encIV
  have hGR := fst encGR encIV
  have hG := (fst encEFG encRawProfile).comp hGR
  have hi := (fst encUnary encUnary).comp (snd encGR encIV)
  have hv := (snd encUnary encUnary).comp (snd encGR encIV)
  have hnp := encEFG_numPlayers_polyTime hG
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × (ℕ × ℕ)) × ℕ =>
        decide (q.2 = q.1.2.1) ||
          rawMatchesHist q.1.1.1 q.1.1.2 q.2 (q.1.1.1.playerHistoryFast q.2 q.1.2.2))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hq1 := fst encIn encUnary
    have hqp := snd encIn encUnary
    have hhist := computableInPolyTime_playerHistoryFast.comp
      ((hG.comp hq1).prod ((unary_to_binary.comp hqp).prod (hv.comp hq1)))
    have hmh := computableInPolyTime_rawMatchesHist.comp
      ((hGR.comp hq1).prod (hqp.prod hhist))
    exact bool_or' (decide_eq' hqp (hi.comp hq1)) hmh
  exact allWithInput (unary_range' hnp) hstep

@[fun_prop]
theorem computableInPolyTime_rawMatchesEFCE :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        rawMatchesEFCE p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) (encPair encUnary encUnary))) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encP2 := encPair (encPair encUnary encNat) (encPair encUnary encUnary)
  let encIn := encPair encGR encP2
  have hGR := fst encGR encP2
  have hG := (fst encEFG encRawProfile).comp hGR
  have hp2 := snd encGR encP2
  have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) _).comp hp2)
  have hI := (snd encUnary encNat).comp ((fst (encPair encUnary encNat) _).comp hp2)
  have ha := (fst encUnary encUnary).comp ((snd (encPair encUnary encNat) _).comp hp2)
  have hv := (snd encUnary encUnary).comp ((snd (encPair encUnary encNat) _).comp hp2)
  have hoth := computableInPolyTime_rawMatchesOtherPlayers.comp (hGR.prod (hi.prod hv))
  have hhist := computableInPolyTime_infoSetHistoryFast.comp (hG.prod (hi.prod hI))
  have hmh := computableInPolyTime_rawMatchesHist.comp (hGR.prod (hi.prod hhist))
  have hact := decide_eq' (computableInPolyTime_rawAction.comp (hGR.prod (hi.prod hI))) ha
  exact bool_and' (bool_and' hoth hmh) hact

@[fun_prop]
theorem computableInPolyTime_rawMatchesEFCCE :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × ℕ) =>
        rawMatchesEFCCE p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) encUnary)) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encP2 := encPair (encPair encUnary encNat) encUnary
  let encIn := encPair encGR encP2
  have hGR := fst encGR encP2
  have hG := (fst encEFG encRawProfile).comp hGR
  have hp2 := snd encGR encP2
  have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hp2)
  have hI := (snd encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hp2)
  have hv := (snd (encPair encUnary encNat) encUnary).comp hp2
  have hoth := computableInPolyTime_rawMatchesOtherPlayers.comp (hGR.prod (hi.prod hv))
  have hhist := computableInPolyTime_infoSetHistoryFast.comp (hG.prod (hi.prod hI))
  have hmh := computableInPolyTime_rawMatchesHist.comp (hGR.prod (hi.prod hhist))
  exact bool_and' hoth hmh

@[fun_prop]
theorem computableInPolyTime_rawMatchesNFCCE :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × (ℕ × ℕ) =>
        rawMatchesNFCCE p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG encRawProfile) (encPair encUnary encUnary)) encBool :=
  computableInPolyTime_rawMatchesOtherPlayers

@[fun_prop]
theorem computableInPolyTime_rawMatchesAFCE :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        rawMatchesAFCE p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) (encPair encUnary encUnary))) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encP2 := encPair (encPair encUnary encNat) (encPair encUnary encUnary)
  let encIn := encPair encGR encP2
  have hGR := fst encGR encP2
  have hG := (fst encEFG encRawProfile).comp hGR
  have hp2 := snd encGR encP2
  have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) _).comp hp2)
  have hI := (snd encUnary encNat).comp ((fst (encPair encUnary encNat) _).comp hp2)
  have ha := (fst encUnary encUnary).comp ((snd (encPair encUnary encNat) _).comp hp2)
  have hv := (snd encUnary encUnary).comp ((snd (encPair encUnary encNat) _).comp hp2)
  have hoth := computableInPolyTime_rawMatchesOtherPlayers.comp (hGR.prod (hi.prod hv))
  have hhist := computableInPolyTime_playerHistoryFast.comp
    (hG.prod ((unary_to_binary.comp hi).prod hv))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        decide (rawAction q.1.1.1 q.1.1.2 q.1.2.1.1 q.2.1 =
          if q.2.1 = q.1.2.1.2 then q.1.2.2.1 else q.2.2))
      (encPair encIn (encPair encNat encUnary)) encBool := by
    have hq1 := fst encIn (encPair encNat encUnary)
    have hpair := snd encIn (encPair encNat encUnary)
    have hact := rawAction_pairStep_polyTime hGR hi
    have hrhs : ComputableInPolyTime
        (fun q : ((EFG × RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
          if q.2.1 = q.1.2.1.2 then q.1.2.2.1 else q.2.2)
        (encPair encIn (encPair encNat encUnary)) encUnary :=
      (ComputableInPolyTime.ite
        (decide_eq' ((fst encNat encUnary).comp hpair) (hI.comp hq1))
        (ha.comp hq1) ((snd encNat encUnary).comp hpair)).of_enc_eq fun _ => by simp
    exact (decide_eq' hact hrhs).of_enc_eq fun _ => rfl
  exact (bool_and' hoth (allWithInput hhist hstep)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_rawMatchesAFCCE :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × ℕ) =>
        rawMatchesAFCCE p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) encUnary)) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encP2 := encPair (encPair encUnary encNat) encUnary
  let encIn := encPair encGR encP2
  have hGR := fst encGR encP2
  have hG := (fst encEFG encRawProfile).comp hGR
  have hp2 := snd encGR encP2
  have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hp2)
  have hI := (snd encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hp2)
  have hv := (snd (encPair encUnary encNat) encUnary).comp hp2
  have hoth := computableInPolyTime_rawMatchesOtherPlayers.comp (hGR.prod (hi.prod hv))
  have hhist := computableInPolyTime_playerHistoryFast.comp
    (hG.prod ((unary_to_binary.comp hi).prod hv))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 = q.1.2.1.2) ||
          decide (rawAction q.1.1.1 q.1.1.2 q.1.2.1.1 q.2.1 = q.2.2))
      (encPair encIn (encPair encNat encUnary)) encBool := by
    have hq1 := fst encIn (encPair encNat encUnary)
    have hpair := snd encIn (encPair encNat encUnary)
    have hact := rawAction_pairStep_polyTime hGR hi
    exact (bool_or' (decide_eq' ((fst encNat encUnary).comp hpair) (hI.comp hq1))
      (decide_eq' hact ((snd encNat encUnary).comp hpair))).of_enc_eq fun _ => rfl
  exact (bool_and' hoth (allWithInput hhist hstep)).of_enc_eq fun _ => rfl

/-! ### 7. Polynomial Witness-Size Bound for Support Lists -/

/-- Encoding-length bound for a list of `pureProfileToRaw` profiles of length `≤ B`. -/
theorem length_encList_pureProfileToRaw_le {inst : EFGInstance} (hG : inst.game.Valid)
    (S : List inst.game.PureProfile) {B : ℕ} (hB : S.length ≤ B) :
    (encList encRawProfile (S.map (pureProfileToRaw inst.game))).length ≤
      B * (2 * ((encEFGInstance inst).length *
        (2 * ((encEFGInstance inst).length * (2 * (encEFGInstance inst).length + 1)) + 1)) +
        1) := by
  set M := (encEFGInstance inst).length
  have hGM : (encEFG inst.game).length ≤ M := by
    have h := encEFGInstance_game_length_le inst
    exact h
  have hbound : ∀ r ∈ S.map (pureProfileToRaw inst.game),
      (encRawProfile r).length ≤ M * (2 * (M * (2 * M + 1)) + 1) := by
    intro r hr
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hr
    have h1 := length_encRawProfile_pureProfileToRaw_le hG σ
    have h2 : (encEFG inst.game).length * (2 * (encEFG inst.game).length + 1) ≤
        M * (2 * M + 1) :=
      Nat.mul_le_mul hGM (by omega)
    have h3 : 2 * ((encEFG inst.game).length * (2 * (encEFG inst.game).length + 1)) + 1 ≤
        2 * (M * (2 * M + 1)) + 1 := by omega
    exact h1.trans (Nat.mul_le_mul hGM h3)
  have hlist := length_encList_le encRawProfile (S.map (pureProfileToRaw inst.game))
    (b := M * (2 * (M * (2 * M + 1)) + 1)) hbound
  simp only [List.length_map] at hlist
  exact hlist.trans (Nat.mul_le_mul_right _ hB)

/-- Characterization of `EFGInstance.objDenom`. -/
theorem EFGInstance.objDenom_eq (inst : EFGInstance) :
    inst.objDenom = inst.game.cpDenom * inst.weightDenom * (inst.threshold.den : ℤ) := rfl

end Papers.arxiv_2507_11509
