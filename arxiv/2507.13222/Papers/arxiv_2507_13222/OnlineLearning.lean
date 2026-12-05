module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.SOA
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.VCDimension
public import Papers.arxiv_2507_13222.LittlestoneConversion
public import Papers.arxiv_2507_13222.NPHardness
public import Papers.arxiv_2507_13222.SparseOnline

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Learning Tradeoffs (`extensions.tex:85-166`)

Formalizes the online-learning section of `extensions.tex` (`arXiv:2507.13222`):

* **Definition `def:littlestone`** (`def_littlestone_eq_optimalMistakeBound`): recalls the
  equivalence `optimalMistakeBound C = littlestoneDim C` from `CslibFrontier`.
* **Claim `claim:littlestone-dimension`** (`claim_littlestone_dimension` and
  `claim_littlestone_dimension_learner`): proves `optimalMistakeBound (C_{L,V} n) = 1` and
  `littlestoneDim (C_{L,V} n) = 1`, witnessed by an explicit 1-mistake `CompOnlineLearner` running
  in per-round `MultiTapeTM` time `O((t(n) + 1) * 2^{O(p(n))})`.
* **Claim `claim:many-mistakes-upper-bound`** and **Corollary `cor:many-mistakes-upper-bound`**:
  provides both (i) the paper's sorted binary-search online learner (`sortedSparseOnlineLearner`)
  making at most `k(n)` mistakes with at most `Nat.log 2 (k(n) + 1) + 1` key comparisons (`O(d log
  k)` bit comparisons, giving `O(n log p(n) + log^2 p(n))` on `C_{L,V}`), and (ii) a full
  `MultiTapeTM` `CompOnlineLearner` (`sparseOnlineLearner`) making at most `k(n)` mistakes in
  per-round time `O(n + (dim(n) + 1) * (k(n) + 1))`.
* **Theorem `thm:online`** (`thm_online` and `thm_online_collapse`): full three-part online
  computational-statistical tradeoff for `npHardClass p`, linking `lem_online_lower_bound` to
  `thm_NP_formal`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning
open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound
open _root_.Turing _root_.Turing.MultiTapeTM Finset

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Definition of Littlestone dimension (`def:littlestone`) -/

/-- **Definition `def:littlestone`** (`extensions.tex:91-95`, Littlestone 1988): the optimal
mistake bound of a Boolean concept class equals its combinatorial Littlestone dimension. -/
theorem def_littlestone_eq_optimalMistakeBound {α : Type*} (C : ConceptClass α Bool) :
    optimalMistakeBound C = littlestoneDim C :=
  optimalMistakeBound_eq_littlestoneDim C

/-! ### 2. Littlestone dimension 1 and 1-mistake learner (`claim:littlestone-dimension`) -/

private def onlineVcHypDec : Decoder (encOption (encPair encBits encBits)) :=
  .option (.pair .bits .bits)

private def onlineVcPredict (inp : (ℕ × List Bool) × List Bool) : Bool :=
  let n := inp.1.1
  match onlineVcHypDec.decode inp.1.2 with
  | none => false
  | some zcw =>
    if inp.2.take n == zcw.1 then
      zcw.2.getD (BitString.binaryValue (inp.2.drop n)) false
    else false

private def onlineVcUpdate (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (inp : ((ℕ × List Bool) × List Bool) × Bool) : List Bool :=
  let n := inp.1.1.1
  let st := inp.1.1.2
  let x := inp.1.2
  if inp.2 && !headIsTrue st then
    let z := x.take n
    match lexFirstWitness V ℓ z with
    | none => []
    | some w => encOption (encPair encBits encBits) (some (z, E.enc w))
  else st

/-- Explicit 1-mistake `CompOnlineLearner` for `certConceptClass E V ℓ` (`extensions.tex:128-130`):
predicts `false` until the first positive example `(z, i)`, then finds `w* = lexFirstWitness V ℓ z`
and stores `(z, E.enc w*)` forever. -/
def vcOnlineLearner (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) : CompOnlineLearner (certDim E ℓ) where
  initState := fun _ => []
  predict := onlineVcPredict
  update := onlineVcUpdate E V ℓ

private theorem onlineVcPredict_eq_certConcept (E : EfficientBinaryECC)
    (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) {n : ℕ} {z : Fin n → Bool} {w : List Bool}
    (hw : lexFirstWitness V ℓ (List.ofFn z) = some w) (x : Fin (certDim E ℓ n) → Bool) :
    onlineVcPredict ((n, encOption (encPair encBits encBits) (some (List.ofFn z, E.enc w))),
      List.ofFn x) = certConcept E V ℓ n z x := by
  simp only [onlineVcPredict, onlineVcHypDec.decode_enc, certConcept_of_some hw,
    prefixBits_eq_take, suffixIdx_eq_drop]
  rfl

private theorem onlineVcUpdate_fixed (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) (z cw x : List Bool) (y : Bool) :
    onlineVcUpdate E V ℓ
      (((n, encOption (encPair encBits encBits) (some (z, cw))), x), y) =
      encOption (encPair encBits encBits) (some (z, cw)) := by
  simp [onlineVcUpdate, encOption_some, headIsTrue_cons]

private theorem vcOnlineLearner_runState_inv (E : EfficientBinaryECC)
    (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) (n : ℕ)
    (hist : List (List Bool × Bool)) (hdim : ∀ e ∈ hist, e.1.length = certDim E ℓ n) :
    (vcOnlineLearner E V ℓ).runState n hist = [] ∨
      ∃ z w : List Bool, z.length = n ∧ w.length = ℓ n ∧
        (vcOnlineLearner E V ℓ).runState n hist =
          encOption (encPair encBits encBits) (some (z, E.enc w)) := by
  suffices ∀ (st : List Bool) (L : List (List Bool × Bool)),
      (st = [] ∨ ∃ z w : List Bool, z.length = n ∧ w.length = ℓ n ∧
        st = encOption (encPair encBits encBits) (some (z, E.enc w))) →
      (∀ e ∈ L, e.1.length = certDim E ℓ n) →
      L.foldl (fun s e => onlineVcUpdate E V ℓ (((n, s), e.1), e.2)) st = [] ∨
        ∃ z w : List Bool, z.length = n ∧ w.length = ℓ n ∧
          L.foldl (fun s e => onlineVcUpdate E V ℓ (((n, s), e.1), e.2)) st =
            encOption (encPair encBits encBits) (some (z, E.enc w)) from
    this [] hist (Or.inl rfl) hdim
  intro st L hst hL
  induction L generalizing st with
  | nil => exact hst
  | cons e rest ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ fun e' he' => hL e' (List.mem_cons_of_mem e he')
    rcases hst with rfl | ⟨z, w, hz, hw, rfl⟩
    · dsimp only [onlineVcUpdate]
      by_cases hb : e.2 = true
      · simp only [hb, headIsTrue_nil, Bool.not_false, Bool.and_self, ↓reduceIte]
        cases hw : lexFirstWitness V ℓ (e.1.take n) with
        | none => exact Or.inl rfl
        | some w =>
          have hzn : (e.1.take n).length = n := by
            rw [List.length_take, hL e List.mem_cons_self, certDim_eq_add]; omega
          have hwl : w.length = ℓ n := by
            have := (lexFirstWitness_eq_some_iff.mp hw).1; rwa [hzn] at this
          exact Or.inr ⟨e.1.take n, w, hzn, hwl, rfl⟩
      · simp [hb]
    · rw [onlineVcUpdate_fixed]
      exact Or.inr ⟨z, w, hz, hw, rfl⟩

private theorem vcOnlineLearner_learnsOnline (E : EfficientBinaryECC)
    (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) :
    (vcOnlineLearner E V ℓ).LearnsOnline (certConceptClass E V ℓ) (fun _ => 1) := by
  intro n
  refine mistakeBound_le_iff.mpr fun S hreal => ?_
  obtain ⟨f, ⟨z, rfl⟩, hfS⟩ := realizable_iff.mp hreal
  set A := (vcOnlineLearner E V ℓ).toOnlineLearner n
  have hstep : ∀ (h T : List ((Fin (certDim E ℓ n) → Bool) × Bool)),
      (∀ p ∈ h, certConcept E V ℓ n z p.1 = p.2) →
      (∀ p ∈ T, certConcept E V ℓ n z p.1 = p.2) →
      ((∃ w, lexFirstWitness V ℓ (List.ofFn z) = some w ∧
          (vcOnlineLearner E V ℓ).runState n (h.map fun e => (List.ofFn e.1, e.2)) =
            encOption (encPair encBits encBits) (some (List.ofFn z, E.enc w))) →
        mistakesFrom A h T = 0) ∧
      ((vcOnlineLearner E V ℓ).runState n (h.map fun e => (List.ofFn e.1, e.2)) = [] →
        mistakesFrom A h T ≤ 1) := by
    intro h T hh hT
    induction T generalizing h with
    | nil => simp [mistakesFrom_nil]
    | cons p rest ih =>
      rcases p with ⟨x, y⟩
      have hfx : certConcept E V ℓ n z x = y := hT (x, y) List.mem_cons_self
      have hh' : ∀ q ∈ h ++ [(x, y)], certConcept E V ℓ n z q.1 = q.2 := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hh q hq
        · simp only [List.mem_singleton] at hq; subst hq; exact hfx
      have hrest : ∀ q ∈ rest, certConcept E V ℓ n z q.1 = q.2 :=
        fun q hq => hT q (List.mem_cons_of_mem _ hq)
      have hih := ih (h ++ [(x, y)]) hh' hrest
      have hrun_app :
          (vcOnlineLearner E V ℓ).runState n ((h ++ [(x, y)]).map fun e => (List.ofFn e.1, e.2)) =
            onlineVcUpdate E V ℓ
              (((n, (vcOnlineLearner E V ℓ).runState n (h.map fun e => (List.ofFn e.1, e.2))),
                List.ofFn x), y) := by
        simp only [List.map_append, List.map_cons, List.map_nil, CompOnlineLearner.runState_append,
          List.foldl_cons, List.foldl_nil]
        rfl
      constructor
      · rintro ⟨w, hw, hst⟩
        rw [mistakesFrom_cons]
        have hpred : A h x = y := by
          simp only [A, CompOnlineLearner.toOnlineLearner_eq, hst]
          dsimp only [vcOnlineLearner]
          rw [onlineVcPredict_eq_certConcept E V ℓ hw x, hfx]
        simp only [hpred, ↓reduceIte, zero_add]
        refine hih.1 ⟨w, hw, ?_⟩
        rw [hrun_app, hst, onlineVcUpdate_fixed]
      · intro hst
        rw [mistakesFrom_cons]
        have hpred : A h x = false := by
          simp only [A, CompOnlineLearner.toOnlineLearner_eq, hst]
          dsimp only [vcOnlineLearner, onlineVcPredict]
          rw [← encOption_none, onlineVcHypDec.decode_enc]
        cases y with
        | false =>
          simp only [hpred, ↓reduceIte, zero_add]
          refine hih.2 ?_
          rw [hrun_app, hst]
          simp [onlineVcUpdate]
        | true =>
          simp only [hpred, Bool.false_eq_true, ↓reduceIte]
          have hw_some : ∃ w, lexFirstWitness V ℓ (List.ofFn z) = some w ∧
              (List.ofFn x).take n = List.ofFn z := by
            rw [certConcept_eq_match] at hfx
            cases hw : lexFirstWitness V ℓ (List.ofFn z) with
            | none => simp [hw] at hfx
            | some w =>
              simp only [hw] at hfx
              split_ifs at hfx with hp
              exact ⟨w, rfl, beq_iff_eq.mp hp⟩
          obtain ⟨w, hw, htake⟩ := hw_some
          have h0 : mistakesFrom A (h ++ [(x, true)]) rest = 0 := by
            refine hih.1 ⟨w, hw, ?_⟩
            rw [hrun_app, hst]
            simp [onlineVcUpdate, headIsTrue_nil, htake, hw]
          rw [h0]
  have hle : mistakes A S ≤ 1 := by
    rw [mistakes]
    exact (hstep [] S (by simp) hfS).2 rfl
  exact_mod_cast hle

/-- **Claim `claim:littlestone-dimension`** (`extensions.tex:121-130`): for every verifier `V`
having at least one accepting `n`-bit instance (`n ≥ 1`, `ℓ n ≥ 1`), both the optimal mistake bound
and the Littlestone dimension of `C_{L,V}` equal `1`. -/
theorem claim_littlestone_dimension (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (hℓ : 0 < ℓ n)
    (hnonempty : ∃ z : Fin n → Bool, (lexFirstWitness V ℓ (List.ofFn z)).isSome) :
    optimalMistakeBound (certConceptClass E V ℓ n) = 1 ∧
      littlestoneDim (certConceptClass E V ℓ n) = 1 := by
  have hvc := vcDim_certConceptClass E V ℓ hn hℓ hnonempty
  have hlo : (1 : ℕ∞) ≤ littlestoneDim (certConceptClass E V ℓ n) := by
    have := vcDim_le_littlestoneDim (certConceptClass E V ℓ n)
    rwa [hvc, Nat.cast_one] at this
  have hhi : optimalMistakeBound (certConceptClass E V ℓ n) ≤ 1 :=
    (optimalMistakeBound_le ((vcOnlineLearner E V ℓ).toOnlineLearner n)
      (certConceptClass E V ℓ n)).trans (vcOnlineLearner_learnsOnline E V ℓ n)
  rw [optimalMistakeBound_eq_littlestoneDim] at hhi
  have heq : littlestoneDim (certConceptClass E V ℓ n) = 1 := le_antisymm hhi hlo
  exact ⟨(optimalMistakeBound_eq_littlestoneDim _).trans heq, heq⟩

private theorem computableInPolyTime_onlineVcPredict :
    ComputableInPolyTime onlineVcPredict encEvalIn encBool := by
  let E := encEvalIn
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hh : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) E encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd _ _
  have hdec := onlineVcHypDec.computableInPolyTime.comp hh
  have hisSome : ComputableInPolyTime (fun p => (onlineVcHypDec.decode p.1.2).isSome) E encBool :=
    (ComputableInDegree.isSome (encPair encBits encBits)).computableInPolyTime.comp hdec
  have hzcw := (ComputableInDegree.optionGetD (encPair encBits encBits) ([], []))
    |>.computableInPolyTime.comp hdec
  have hz' := (ComputableInPolyTime.fst encBits encBits).comp hzcw
  have hcw' := (ComputableInPolyTime.snd encBits encBits).comp hzcw
  have hpref := ComputableInPolyTime.bitsTakeWithInput hx hn
  have hdrop := ComputableInPolyTime.bitsDropWithInput hx hn
  have hidx := ComputableInPolyTime.bitsBoundedBinaryValue.comp
    (((ComputableInPolyTime.encoding_length encBits).comp hcw').prod hdrop)
  have hget := ComputableInPolyTime.bitsGetDWithInput hcw' hidx false
  have hmatch := ComputableInPolyTime.beq hpref hz'
  refine (ComputableInPolyTime.ite hisSome
    (ComputableInPolyTime.ite hmatch hget (ComputableInPolyTime.const false))
    (ComputableInPolyTime.const false)).of_enc_eq fun p => ?_
  congr 1
  simp only [onlineVcPredict, Function.comp_apply]
  cases h : onlineVcHypDec.decode p.1.2 with
  | none => simp
  | some zcw =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, encBits_apply]
    split_ifs with hp
    · rw [BitString.boundedBinaryValue_eq]
      by_cases hlt : BitString.binaryValue (p.2.drop p.1.1) < zcw.2.length
      · rw [Nat.min_eq_right hlt.le]
      · have hmin : min zcw.2.length (BitString.binaryValue (p.2.drop p.1.1)) = zcw.2.length :=
          Nat.min_eq_left (by omega)
        rw [hmin, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    · rfl

/-- **Claim `claim:littlestone-dimension`, computational part** (`extensions.tex:105, 128-130`):
`vcOnlineLearner E V ℓ` online-learns `C_{L,V}` with at most `1` mistake in per-round `MultiTapeTM`
time `O((t(n) + 1) * 2^{O(p(n))})`. -/
theorem claim_littlestone_dimension_learner {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n) :
    ∃ (alg : CompOnlineLearner (certDim E ℓ)) (c : ℕ),
      alg.LearnsOnline (certConceptClass E V ℓ) (fun _ => 1) ∧
      alg.RunsInTimePerRound (fun n => (t n + 1) * 2 ^ (c * p n + c)) := by
  classical
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ_raw, hV_raw, hℓ_le, htime, -⟩ := hV
  have hℓ_inO : ComputableInO (fun a : List Bool => ℓ (encBits a).length) encBits encUnary Tℓ Tℓ :=
    computableInO_space_le_time hℓ_raw
  have hV_inO : ComputableInO V (encPair encBits encBits) encBool Tv Tv :=
    computableInO_space_le_time hV_raw
  obtain ⟨de, ee, henc_deg⟩ := E.enc_poly.exists_degree
  obtain ⟨dP, eP, hpred_deg⟩ := computableInPolyTime_onlineVcPredict.exists_degree
  let alg := vcOnlineLearner E V ℓ
  let EUpd := encPair encEvalIn encBool
  let T_ver : List Bool × ℕ → ℕ := fun q =>
    if q.2 = ℓ q.1.length then ct * t q.1.length + ct
    else Finset.univ.sup fun w : BitString q.2 => Tv (q.1, List.ofFn w)
  have hT_ver_le : ∀ q w, w.length = q.2 → Tv (q.1, w) ≤ T_ver q := fun q w hw => by
    dsimp only [T_ver]
    split_ifs with hq
    · have h1 := htime q.1 w (hw.trans hq)
      simp only [encBits_apply] at h1; omega
    · have hw' : w = List.ofFn (fun i : Fin q.2 => w[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hw]) fun i _ _ => by simp
      conv_lhs => rw [hw']
      exact Finset.le_sup (f := fun u : BitString q.2 => Tv (q.1, List.ofFn u))
        (Finset.mem_univ _)
  have hfindW := computableInO_findFirstWitness (C := List Bool) (encC := encBits) hV_inO
    (T := T_ver) (S := T_ver) hT_ver_le hT_ver_le
  let zOf (inp : ((ℕ × List Bool) × List Bool) × Bool) : List Bool := inp.1.2.take inp.1.1.1
  let T_upd (inp : ((ℕ × List Bool) × List Bool) × Bool) : ℕ :=
    (EUpd inp).length + Tℓ (zOf inp) +
      (2 ^ ℓ (zOf inp).length + 1) *
        ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 + T_ver (zOf inp, ℓ (zOf inp).length)) +
      (ℓ (zOf inp).length + 1) ^ de
  have hupd_inO : ComputableInO alg.update EUpd encBits T_upd T_upd := by
    have hev := ComputableInO.fst encEvalIn encBool
    have hy := ComputableInO.snd encEvalIn encBool
    have hns := (ComputableInO.fst (encPair encUnary encBits) encBits).comp_linear hev
    have hn := (ComputableInO.fst encUnary encBits).comp_linear hns
    have hst := (ComputableInO.snd encUnary encBits).comp_linear hns
    have hx := (ComputableInO.snd (encPair encUnary encBits) encBits).comp_linear hev
    have hht := computableInO_headIsTrue.comp_linear hst
    have hcond := (ComputableInDegree.of_finite (encIn := encPair encBool encBool)
      (encMid := encBool) (fun b : Bool × Bool => b.1 && !b.2)).inO_one.comp_linear (hy.prod hht)
    have hz := ComputableInDegree.bitsTake.inO_one.comp_linear (hx.prod hn)
    have hq := hℓ_inO.comp hz
    have hwOpt : ComputableInO (fun inp => lexFirstWitness V ℓ (zOf inp)) EUpd (encOption encBits)
        (fun inp => (EUpd inp).length + Tℓ (zOf inp) +
          (2 ^ ℓ (zOf inp).length + 1) *
            ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 +
              T_ver (zOf inp, ℓ (zOf inp).length)))
        (fun inp => (EUpd inp).length + Tℓ (zOf inp) +
          (2 ^ ℓ (zOf inp).length + 1) *
            ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 +
              T_ver (zOf inp, ℓ (zOf inp).length))) := by
      have hraw := computableInO_space_le_time (hfindW.comp (hz.prod hq))
      refine (hraw.mono 4 (fun inp => ?_) (fun inp => ?_)).of_enc_eq fun _ => rfl
      all_goals
        have hℓ_le : ℓ (zOf inp).length ≤ (2 ^ ℓ (zOf inp).length + 1) *
            ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 +
              T_ver (zOf inp, ℓ (zOf inp).length)) :=
          (by nlinarith only [] : ℓ (zOf inp).length ≤ (zOf inp).length +
            (ℓ (zOf inp).length + 2) ^ 2 + T_ver (zOf inp, ℓ (zOf inp).length)).trans
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        simp only [Function.comp_apply, encBits_apply, EUpd, zOf] at hℓ_le ⊢
        omega
    have hw_none := ComputableInO.optionIsNone hwOpt
    have hw_get := (ComputableInDegree.optionGetD encBits []).inO_one.comp_linear hwOpt
    have hcw := computableInO_space_le_time (henc_deg.inO.comp hw_get)
    have hsome := (ComputableInO.of_eq (f := encOption (encPair encBits encBits))
      (encIn := encOption (encPair encBits encBits)) (encMid := encBits) fun _ => rfl).comp_linear
      (ComputableInO.some'.comp_linear (hz.prod hcw))
    have hnil := ComputableInO.const (encIn := EUpd) (encMid := encBits) ([] : List Bool)
    have hbranch := computableInO_space_le_time (hw_none.ite hnil hsome)
    have hfull := computableInO_space_le_time (hcond.ite hbranch hst)
    refine (hfull.mono 8 (fun inp => ?_) (fun inp => ?_)).of_enc_eq fun inp => ?_
    · have hle_w : ((lexFirstWitness V ℓ (zOf inp)).getD []).length ≤ ℓ (zOf inp).length := by
        cases hw : lexFirstWitness V ℓ (zOf inp) with
        | none => simp
        | some w => exact (lexFirstWitness_eq_some_iff.mp hw).1.le
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hle_w 1) de
      simp only [Function.comp_apply, encBits_apply, T_upd, EUpd]
      split_ifs <;> omega
    · have hle_w : ((lexFirstWitness V ℓ (zOf inp)).getD []).length ≤ ℓ (zOf inp).length := by
        cases hw : lexFirstWitness V ℓ (zOf inp) with
        | none => simp
        | some w => exact (lexFirstWitness_eq_some_iff.mp hw).1.le
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hle_w 1) de
      simp only [Function.comp_apply, encBits_apply, T_upd, EUpd]
      split_ifs <;> omega
    · simp only [alg, vcOnlineLearner, onlineVcUpdate, Function.comp_apply, encBits_apply, zOf]
      split_ifs with h1 h2
      · cases hw : lexFirstWitness V ℓ (inp.1.2.take inp.1.1.1) with
        | none => rfl
        | some w => simp [hw] at h2
      · cases hw : lexFirstWitness V ℓ (inp.1.2.take inp.1.1.1) with
        | none => simp [hw] at h2
        | some w => simp only [Option.getD_some]
      · rfl
  let c : ℕ := cp + de + 3 * max dP eP + 6
  set M := 64 * ((E.rateConst + 1) * (cp + 1) * (ct + 1)) + 64
  set K := 64 * M ^ (de + max dP eP + 3) + 64
  have hM1 : 1 ≤ M := (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
  have hK1 : 1 ≤ K := (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
  have hK_ge_Mpow : ∀ r ≤ de + max dP eP + 3, 64 * M ^ r ≤ K := fun r hr =>
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right hM1 hr)).trans (Nat.le_add_right _ 64)
  have hM_ge_Ecp : 4 * ((E.rateConst + 1) * (cp + 1)) ≤ M := by
    have h1 : (E.rateConst + 1) * (cp + 1) ≤ (E.rateConst + 1) * (cp + 1) * (ct + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (Nat.mul_le_mul (by decide : 4 ≤ 64) h1).trans (Nat.le_add_right _ 64)
  have hM_ge_ct : ct + 1 ≤ M :=
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans (Nat.le_add_right _ 64)
  have hM_ge_cp : cp + 1 ≤ M := by
    have h1 : cp + 1 ≤ (E.rateConst + 1) * (cp + 1) * (ct + 1) := by
      calc cp + 1 ≤ (cp + 1) * ((E.rateConst + 1) * (ct + 1)) :=
            Nat.le_mul_of_pos_right _ (by positivity)
        _ = (E.rateConst + 1) * (cp + 1) * (ct + 1) := by ring
    exact (h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans (Nat.le_add_right _ 64)
  have hpoly_le_exp : ∀ (a k : ℕ), (a + 1) ^ k ≤ 2 ^ (k * a + k) := fun a k => by
    have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.le_of_lt (Nat.lt_two_pow_self.trans_le' (by omega))
    calc (a + 1) ^ k ≤ (2 ^ (a + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((a + 1) * k) := (pow_mul 2 (a + 1) k).symm
      _ = 2 ^ (k * a + k) := by ring_nf
  have hpow_mon : ∀ {a b : ℕ}, a ≤ c → b ≤ c → ∀ n, 2 ^ (a * p n + b) ≤ 2 ^ (c * p n + c) :=
    fun ha hb n => Nat.pow_le_pow_right (by decide) (by nlinarith only [ha, hb])
  have hdim_bd : ∀ n, certDim E ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := fun n => by
    have hsz : idxBits E ℓ n ≤ E.rateConst * ℓ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have hmul : E.rateConst * ℓ n ≤ E.rateConst * (cp * p n + cp) :=
      Nat.mul_le_mul_left _ (hℓ_le n)
    have hpn := hp_ge n
    rw [certDim_eq_add]; nlinarith only [hsz, hmul, hpn]
  refine ⟨alg, c, vcOnlineLearner_learnsOnline E V ℓ,
    K, _, _, _, _, _, _,
    ComputableInO.const (encIn := encUnary) (encMid := encBits) ([] : List Bool),
    hpred_deg.inO, hupd_inO, ?_, ?_⟩
  · intro n
    simp only [alg, vcOnlineLearner, encUnary_apply, List.length_replicate, List.length_nil]
    have h1 : n ≤ (t n + 1) * 2 ^ (c * p n + c) :=
      ((hp_ge n).trans (hpt n)).trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
    have h2 : n ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K :=
      ((Nat.le_mul_of_pos_left n hK1).trans (Nat.mul_le_mul_left K h1)).trans (Nat.le_add_right ..)
    exact ⟨h2, h2, Nat.zero_le _⟩
  · intro n hist hdim
    have hpn := hp_ge n; have hptn := hpt n; have hℓn := hℓ_le n
    have hst_len : (alg.runState n hist).length ≤ M * (p n + 1) := by
      rcases vcOnlineLearner_runState_inv E V ℓ n hist hdim with h0 | ⟨z, w, hz, hw, hst⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hst, encOption_some, List.length_cons, length_encPair, encBits_apply, encBits_apply,
          hz, E.enc_length, hw]
        have h1 : E.rateConst * ℓ n ≤ E.rateConst * (cp * p n + cp) :=
          Nat.mul_le_mul_left _ hℓn
        have h2 : 2 * n + 1 + E.rateConst * ℓ n + 1 ≤
            4 * ((E.rateConst + 1) * (cp + 1)) * (p n + 1) := by nlinarith only [hpn, h1]
        exact h2.trans (Nat.mul_le_mul_right _ hM_ge_Ecp)
    have hst_K : (alg.runState n hist).length ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K := by
      have hMK : M ≤ K := by
        have h1 := hK_ge_Mpow 1 (by omega); simp only [pow_one] at h1; linarith only [h1]
      have hp_le : p n + 1 ≤ (t n + 1) * 2 ^ (c * p n + c) :=
        (Nat.add_le_add_right hptn 1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      exact hst_len.trans ((Nat.mul_le_mul hMK hp_le).trans (Nat.le_add_right ..))
    have hEV_le : ∀ x : List Bool, x.length = certDim E ℓ n →
        (encEvalIn ((n, alg.runState n hist), x)).length + 1 ≤ 4 * M * (p n + 1) := by
      intro x hx
      rw [length_encEvalIn, hx]
      have hdimM : certDim E ℓ n ≤ M * (p n + 1) :=
        (hdim_bd n).trans (Nat.mul_le_mul_right _ (by linarith only [hM_ge_Ecp]))
      have h4n : 4 * n + 4 ≤ M * (p n + 1) := by
        have h4M : 4 ≤ M := (by decide : 4 ≤ 64).trans (Nat.le_add_left 64 _)
        calc 4 * n + 4 = 4 * (n + 1) := by ring
          _ ≤ M * (p n + 1) := Nat.mul_le_mul h4M (Nat.add_le_add_right hpn 1)
      have h4mul : 4 * M * (p n + 1) = 4 * (M * (p n + 1)) := by ring
      linarith only [hst_len, hdimM, h4n, h4mul]
    refine ⟨hst_K, fun x hx => ?_, fun x y hx => ?_⟩
    · have hpow_bd : ∀ deg ≤ max dP eP,
          ((encEvalIn ((n, alg.runState n hist), x)).length + 1) ^ deg ≤
            K * ((t n + 1) * 2 ^ (c * p n + c)) + K := fun deg hdeg => by
        have h4d : 4 ^ deg ≤ 2 ^ (2 * deg) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        have hMd : M ^ deg ≤ K := by
          have := hK_ge_Mpow deg (by omega); linarith only [this]
        have hexp : (p n + 1) ^ deg * 2 ^ (2 * deg) ≤ 2 ^ (c * p n + c) := by
          calc (p n + 1) ^ deg * 2 ^ (2 * deg)
              ≤ 2 ^ (deg * p n + deg) * 2 ^ (2 * deg) :=
                Nat.mul_le_mul_right _ (hpoly_le_exp (p n) deg)
            _ = 2 ^ (deg * p n + 3 * deg) := by rw [← pow_add]; congr 1; ring
            _ ≤ 2 ^ (c * p n + c) :=
                hpow_mon (by dsimp only [c]; omega) (by dsimp only [c]; omega) n
        calc ((encEvalIn ((n, alg.runState n hist), x)).length + 1) ^ deg
            ≤ (4 * M * (p n + 1)) ^ deg := Nat.pow_le_pow_left (hEV_le x hx) deg
          _ = M ^ deg * ((p n + 1) ^ deg * 4 ^ deg) := by rw [mul_pow, mul_pow]; ring
          _ ≤ K * ((p n + 1) ^ deg * 2 ^ (2 * deg)) :=
              Nat.mul_le_mul hMd (Nat.mul_le_mul_left _ h4d)
          _ ≤ K * 2 ^ (c * p n + c) := Nat.mul_le_mul_left K hexp
          _ ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) :=
              Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          _ ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K := Nat.le_add_right ..
      exact ⟨hpow_bd dP (le_max_left ..), hpow_bd dP (le_max_left ..)⟩
    · have hz_len : (x.take n).length = n := by
        rw [List.length_take, hx, certDim_eq_add]; omega
      have hEUpd_le : (EUpd (((n, alg.runState n hist), x), y)).length ≤ 8 * M * (p n + 1) := by
        change (encPair encEvalIn encBool (((n, alg.runState n hist), x), y)).length ≤ _
        rw [length_encPair]
        dsimp only
        rw [encBool_apply, List.length_singleton]
        have h1 := hEV_le x hx
        have h2 : 8 * M * (p n + 1) = 2 * (4 * M * (p n + 1)) := by ring
        linarith only [h1, h2]
      have hTℓz : Tℓ (x.take n) ≤ M * (t n + 1) := by
        have h0 := htime (x.take n) (List.replicate (ℓ n) false)
          (by simp [encBits_apply, hz_len])
        simp only [encBits_apply, hz_len] at h0
        have h1 : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by nlinarith only []
        exact (by linarith only [h0, h1] : Tℓ (x.take n) ≤ (ct + 1) * (t n + 1)).trans
          (Nat.mul_le_mul_right _ hM_ge_ct)
      have hTv : T_ver (x.take n, ℓ n) = ct * t n + ct := by simp [T_ver, hz_len]
      have h2ℓ : 2 ^ ℓ n + 1 ≤ 2 ^ (cp * p n + (cp + 1)) := by
        have h1 : 2 ^ ℓ n + 1 ≤ 2 ^ (ℓ n + 1) := by
          rw [pow_succ']; have := @Nat.one_le_two_pow (ℓ n); omega
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hℓsq : (ℓ n + 2) ^ 2 ≤ 4 * M ^ 2 * (p n + 1) ^ 2 := by
        have hb : ℓ n + 2 ≤ 2 * (cp + 1) * (p n + 1) := by nlinarith only [hℓn]
        calc (ℓ n + 2) ^ 2 ≤ (2 * (cp + 1) * (p n + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
          _ = 4 * (cp + 1) ^ 2 * (p n + 1) ^ 2 := by ring
          _ ≤ 4 * M ^ 2 * (p n + 1) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hM_ge_cp 2))
      have hinner : n + (ℓ n + 2) ^ 2 + (ct * t n + ct) ≤ 8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 :=
        by
        have h1 : n + (ct * t n + ct) ≤ 2 * M * (t n + 1) := by
          have hct1 : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by nlinarith only []
          have hct2 := Nat.mul_le_mul_right (t n + 1) hM_ge_ct
          have hnM : n ≤ M * (t n + 1) :=
            (hpn.trans (hptn.trans (Nat.le_succ _))).trans (Nat.le_mul_of_pos_left _ hM1)
          linarith only [hct1, hct2, hnM]
        have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM1
        have hp2 : 1 ≤ (p n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hA : 2 * M * (t n + 1) ≤ 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 :=
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM2)).trans (Nat.le_mul_of_pos_right _ hp2)
        have hB : 4 * M ^ 2 * (p n + 1) ^ 2 ≤ 4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hsum : 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 +
            4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 ≤ 8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 := by
          set X := M ^ 2 * (t n + 1) * (p n + 1) ^ 2
          have h2 : 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 = 2 * X := by dsimp only [X]; ring
          have h4 : 4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 = 4 * X := by dsimp only [X]; ring
          have h8 : 8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 = 8 * X := by dsimp only [X]; ring
          linarith only [h2, h4, h8]
        linarith only [h1, hℓsq, hA, hB, hsum]
      have hmid : (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + (ct * t n + ct)) ≤
          8 * M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) := by
        calc _ ≤ 2 ^ (cp * p n + (cp + 1)) * (8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2) :=
              Nat.mul_le_mul h2ℓ hinner
          _ ≤ 2 ^ (cp * p n + (cp + 1)) * (8 * M ^ 2 * (t n + 1) * 2 ^ (2 * p n + 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpoly_le_exp (p n) 2))
          _ = 8 * M ^ 2 * ((t n + 1) * 2 ^ ((cp + 2) * p n + (cp + 3))) := by
              rw [show (cp + 2) * p n + (cp + 3) = (cp * p n + (cp + 1)) + (2 * p n + 2) by ring,
                pow_add]; ring
          _ ≤ 8 * M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (hpow_mon (by dsimp only [c]; omega) (by dsimp only [c]; omega) n))
      have henc : (ℓ n + 1) ^ de ≤ M ^ de * ((t n + 1) * 2 ^ (c * p n + c)) := by
        have h1 : ℓ n + 1 ≤ M * (p n + 1) :=
          (by nlinarith only [hℓn] : ℓ n + 1 ≤ (cp + 1) * (p n + 1)).trans
            (Nat.mul_le_mul_right _ hM_ge_cp)
        calc (ℓ n + 1) ^ de ≤ (M * (p n + 1)) ^ de := Nat.pow_le_pow_left h1 de
          _ = M ^ de * (p n + 1) ^ de := mul_pow ..
          _ ≤ M ^ de * 2 ^ (de * p n + de) := Nat.mul_le_mul_left _ (hpoly_le_exp (p n) de)
          _ ≤ M ^ de * 2 ^ (c * p n + c) :=
              Nat.mul_le_mul_left _
                (hpow_mon (by dsimp only [c]; omega) (by dsimp only [c]; omega) n)
          _ ≤ M ^ de * ((t n + 1) * 2 ^ (c * p n + c)) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hM_le1 : M ≤ M ^ (de + 2) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ de + 2)
      have hM_le2 : M ^ 2 ≤ M ^ (de + 2) := Nat.pow_le_pow_right hM1 (by omega)
      have hM_led : M ^ de ≤ M ^ (de + 2) := Nat.pow_le_pow_right hM1 (by omega)
      have hp_exp : p n + 1 ≤ (t n + 1) * 2 ^ (c * p n + c) :=
        (Nat.add_le_add_right hptn 1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have hE_exp : (EUpd (((n, alg.runState n hist), x), y)).length ≤
          8 * M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) :=
        hEUpd_le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hM_le1) hp_exp)
      have hTℓ_exp : Tℓ (x.take n) ≤ M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) :=
        hTℓz.trans (Nat.mul_le_mul hM_le1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
      have hmid_exp : (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + (ct * t n + ct)) ≤
          8 * M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) :=
        hmid.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hM_le2))
      have henc_exp : (ℓ n + 1) ^ de ≤ M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) :=
        henc.trans (Nat.mul_le_mul_right _ hM_led)
      have hK_le : 64 * M ^ (de + 2) ≤ K := hK_ge_Mpow (de + 2) (by omega)
      have hTot : T_upd (((n, alg.runState n hist), x), y) ≤
          K * ((t n + 1) * 2 ^ (c * p n + c)) + K := by
        dsimp only [T_upd, zOf]; rw [hz_len, hTv]
        set Y := M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c))
        have h8eq : 8 * M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) = 8 * Y := by
          dsimp only [Y]; ring
        have h64eq : 64 * M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) = 64 * Y := by
          dsimp only [Y]; ring
        have h18 : (EUpd (((n, alg.runState n hist), x), y)).length + Tℓ (x.take n) +
            (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + (ct * t n + ct)) + (ℓ n + 1) ^ de ≤
            64 * M ^ (de + 2) * ((t n + 1) * 2 ^ (c * p n + c)) := by
          linarith only [hE_exp, hTℓ_exp, hmid_exp, henc_exp, h8eq, h64eq]
        exact h18.trans ((Nat.mul_le_mul_right _ hK_le).trans (Nat.le_add_right ..))
      exact ⟨hTot, hTot⟩

/-! ### 4. Main Theorem `thm:online` (`extensions.tex:101-110, 159-166`) -/

/-- Helper: polynomial-time binary arithmetic bound `((tB n + p n + 1) * (mB n + 1))`. -/
private theorem computableInO_onlineClock {p mB tB Tm Sm TB SB : ℕ → ℕ}
    (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hm_comp : ComputableInO mB encUnary encUnary Tm Sm)
    (ht_comp : ComputableInO tB encUnary encNat TB SB) :
    ∃ (c d : ℕ) (T S : ℕ → ℕ),
      ComputableInO (fun n => (tB n + p n + 1) * (mB n + 1)) encUnary encNat T S ∧
      ∀ n, T n ≤ c * (Tm n + TB n + p n +
        (Nat.log 2 ((tB n + p n + 1) * (mB n + 1) + 1) + 1) ^ d + 1) := by
  have hm' := computableInO_space_le_time hm_comp
  have ht' := computableInO_space_le_time ht_comp
  obtain ⟨c_m, -, hm_len_raw⟩ := computableInO_space_le_time hm_comp
  have hp_nat : ComputableInO p encUnary encNat (fun n => n + p n) (fun n => n + p n) :=
    ((hp.computableInO.comp (ComputableInO.of_eq (f := fun n : ℕ => List.replicate n true)
      (encIn := encUnary) (encMid := encBits) fun _ => rfl)).of_enc_eq fun n => by
        simp [Function.comp_apply]).mono 2
      (fun n => by simp [encUnary_apply]; omega) (fun n => by simp [encUnary_apply]; omega)
  have hm_nat := ComputableInO.unaryToNat.comp hm'
  obtain ⟨da, ea, hadd_deg⟩ := ComputableInPolyTime.binary_add.exists_degree
  obtain ⟨dm, em, hmul_deg⟩ := ComputableInPolyTime.binary_mul.exists_degree
  have h1 := hadd_deg.inO.comp (ht'.prod hp_nat)
  have h2 := ComputableInDegree.natSucc.inO_one.comp h1
  have h3 := ComputableInDegree.natSucc.inO_one.comp hm_nat
  have h4 := computableInO_space_le_time (hmul_deg.inO.comp (h2.prod h3))
  set d := max da dm + 2
  set C0 := (c_m + 1) * 8 ^ d
  refine ⟨16 * C0 + 32, d, _, _, h4, fun n => ?_⟩
  set U := (tB n + p n + 1) * (mB n + 1)
  set LU := Nat.log 2 (U + 1) + 1
  have hlog : ∀ a ≤ U, (encNat a).length ≤ LU := fun a ha => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact (Nat.lt_succ_of_le ha).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have hlt1 : tB n ≤ U := (Nat.le_add_right _ _).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hlt2 : p n ≤ U := (Nat.le_add_left _ _).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hlt3 : tB n + p n ≤ U :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hlt4 : tB n + p n + 1 ≤ U := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hlt5 : mB n + 1 ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hlt6 : mB n ≤ U := (Nat.le_succ _).trans hlt5
  have hpair1 : (encPair encNat encNat (tB n, p n)).length + 1 ≤ 4 * LU + 2 := by
    rw [length_encPair]; dsimp only; have h1 := hlog _ hlt1; have h2 := hlog _ hlt2; omega
  have hpair2 : (encPair encNat encNat (tB n + p n + 1, mB n + 1)).length + 1 ≤ 4 * LU + 2 := by
    rw [length_encPair]; dsimp only; have h1 := hlog _ hlt4; have h2 := hlog _ hlt5; omega
  have hpow1 : ((encPair encNat encNat (tB n, p n)).length + 1) ^ da ≤ 8 ^ d * LU ^ d := by
    calc _ ≤ (8 * LU) ^ da := Nat.pow_le_pow_left (by omega) da
      _ ≤ (8 * LU) ^ d := Nat.pow_le_pow_right (by positivity) (by dsimp only [d]; omega)
      _ = 8 ^ d * LU ^ d := mul_pow ..
  have hpow2 :
      ((encPair encNat encNat (tB n + p n + 1, mB n + 1)).length + 1) ^ dm ≤ 8 ^ d * LU ^ d := by
    calc _ ≤ (8 * LU) ^ dm := Nat.pow_le_pow_left (by omega) dm
      _ ≤ (8 * LU) ^ d := Nat.pow_le_pow_right (by positivity) (by dsimp only [d]; omega)
      _ = 8 ^ d * LU ^ d := mul_pow ..
  have hmB_le : mB n ≤ c_m * (Tm n + 1) := by
    have := hm_len_raw n; simpa [encUnary_apply] using this
  have hLU_pow : LU ≤ LU ^ d := Nat.le_self_pow (by dsimp only [d]; omega) LU
  have hLU1 : LU ≤ 8 ^ d * LU ^ d := hLU_pow.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hlen3 := (hlog _ hlt3).trans hLU1
  have hlen6 := (hlog _ hlt6).trans hLU1
  have hpn := hge n
  have hcoef1 : 1 ≤ C0 := Nat.succ_le_of_lt (by positivity)
  have hcoef_cm : c_m ≤ C0 :=
    (Nat.le_succ c_m).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hcoef8 : 8 ^ d ≤ C0 := Nat.le_mul_of_pos_left _ (Nat.succ_pos c_m)
  simp only [Function.comp_apply]
  have hA : c_m * (Tm n + 1) ≤ C0 * Tm n + C0 := by
    have := Nat.mul_le_mul_right (Tm n + 1) hcoef_cm; nlinarith only [this]
  have hmB_C0 : mB n ≤ C0 * Tm n + C0 := hmB_le.trans hA
  have hB : 8 ^ d * LU ^ d ≤ C0 * LU ^ d := Nat.mul_le_mul_right _ hcoef8
  have h1' := hpow1.trans hB
  have h2' := hpow2.trans hB
  have h3' := hlen3.trans hB
  have h6' := hlen6.trans hB
  have hC : TB n ≤ C0 * TB n := Nat.le_mul_of_pos_left _ hcoef1
  have hD : Tm n ≤ C0 * Tm n := Nat.le_mul_of_pos_left _ hcoef1
  have hE : p n ≤ C0 * p n := Nat.le_mul_of_pos_left _ hcoef1
  have hRHS : (16 * C0 + 32) * (Tm n + TB n + p n + LU ^ d + 1) =
      16 * (C0 * Tm n) + 16 * (C0 * TB n) + 16 * (C0 * p n) + 16 * (C0 * LU ^ d) + 16 * C0 +
        32 * Tm n + 32 * TB n + 32 * p n + 32 * LU ^ d + 32 := by ring
  change TB n + (n + p n) + (((encPair encNat encNat) (tB n, p n)).length + 1) ^ da +
      (encNat (tB n + p n)).length + (Tm n + mB n + (encNat (mB n)).length) +
      (((encPair encNat encNat) (tB n + p n + 1, mB n + 1)).length + 1) ^ dm ≤
    (16 * C0 + 32) * (Tm n + TB n + p n + LU ^ d + 1)
  rw [hRHS]
  omega

/-- **Theorem `thm:online`** (`extensions.tex:101-110, 159-166`):
For every time-constructible monotone growth function `p(n) ≥ n`, `C* = npHardClass p` satisfies:
1. `optimalMistakeBound (C* n) = littlestoneDim (C* n) = 1` for all `n ≥ 1`, `C*` is
   `NTIME(p log p, p)`-enumerable, and there is a 1-mistake `CompOnlineLearner` taking per-round
   time `O((p log p + 1) * 2^{O(p(n))})`.
2. Any `CompOnlineLearner` making at most `m(n) ≤ mB(n)` mistakes in per-round time
   `O(t_on(n))` (`t_on(n) ≤ tB(n)`) collapses `taggedUniversalNTIME p` into
   `RTIME(2^{O(mB(n))} * (Tm + TB + (T_on + 1) * log^2(T_on + 1) * poly(p(n))))` where
   `T_on(n) = (tB(n) + p(n) + 1) * (mB(n) + 1)` (strictly stronger than `t(n) m(n) log m(n)`).
3. `C*` is online-learnable with `O(p(n))` mistakes both (a) by `sortedSparseOnlineLearner` in
   `O(n log p(n) + log^2 p(n))` bit comparisons per round, and (b) by `sparseOnlineLearner` in
   per-round `MultiTapeTM` time `O(n + (certDim + 1) * (p(n) + 1))`. -/
theorem thm_online {p : ℕ → ℕ} (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hp_mono : Monotone p) :
    let E := justesenECC
    let C := npHardClass p
    let tU : ℕ → ℕ := fun n => (p n + 1) * (Nat.log 2 (p n + 1) + 1)
    -- (1) `Ldim = 1`, `NTIME(p log p, p)`-enumerability, and 1-mistake `2^{O(p)}`-time learner
    (∀ n, 1 ≤ n → optimalMistakeBound (C n) = 1 ∧ littlestoneDim (C n) = 1) ∧
    IsNTIMEEnumerable tU p C ∧
    (∃ (L : CompOnlineLearner (certDim E p)) (c : ℕ),
      L.LearnsOnline C (fun _ => 1) ∧
      L.RunsInTimePerRound (fun n => (tU n + 1) * 2 ^ (c * p n + c))) ∧
    -- (2) Online-to-`RTIME` collapse for `taggedUniversalNTIME p`
    (∀ {L : CompOnlineLearner (certDim E p)} {m t_on mB tB Tm Sm TB SB : ℕ → ℕ},
      L.LearnsOnline C m → L.RunsInTimePerRound t_on →
      (∀ n, m n ≤ mB n) → (∀ n, t_on n ≤ tB n) →
      ComputableInO mB encUnary encUnary Tm Sm →
      ComputableInO tB encUnary encNat TB SB →
      ∃ c d : ℕ, taggedUniversalNTIME p ∈ RTIME encBits fun n =>
        let T_on := (tB n + p n + 1) * (mB n + 1)
        2 ^ (c * mB n) *
          (Tm n + TB n + (p n + 1) ^ d * ((T_on + 1) * (Nat.log 2 (T_on + 1) + 1) ^ 2))) ∧
    -- (3a) `O(p(n))`-mistake sorted binary-search learner (`O(n log p(n) + log^2 p(n))` bit ops)
    (∃ c C_cmp : ℕ, ∀ n,
      mistakeBound (sortedSparseOnlineLearner (certDim E p n)) (C n) ≤
        ((c * p n + c : ℕ) : ℕ∞) ∧
      ∀ (h : List ((Fin (certDim E p n) → Bool) × Bool)) (x : Fin (certDim E p n) → Bool),
        OnlineLearning.MistakeBound.Realizable (C n) h →
        certDim E p n * sortedSparseQueryComparisons (certDim E p n) h x ≤
          C_cmp * (n * (Nat.log 2 (p n + 1) + 1) + (Nat.log 2 (p n + 1) + 1) ^ 2 + 1)) ∧
    -- (3b) `O(p(n))`-mistake `MultiTapeTM` online learner
    (∃ L : CompOnlineLearner (certDim E p),
      L.LearnsOnline C (fun n => E.rateConst * p n) ∧
      L.RunsInTimePerRound (fun n => n + (certDim E p n + 1) * (p n + 1))) := by
  intro E C tU
  have hV := taggedUniversalNTIME_mem_NTIMEWithCert hp hge
  have hMain := thm_NP_formal hp hge hp_mono
  have hptU : ∀ n, p n ≤ tU n := fun n =>
    (Nat.le_succ (p n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨?_, hMain.2.1, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine claim_littlestone_dimension E (taggedUniversalVerifier p) p n hn
      (lt_of_lt_of_le hn (hge n)) ⟨fun _ => false, ?_⟩
    simpa only [List.ofFn_const] using replicate_false_mem_taggedUniversalNTIME p hn
  · exact claim_littlestone_dimension_learner E hV hge hptU
  · intro L m t_on mB tB Tm Sm TB SB hOn hTime hm_le ht_le hm_comp ht_comp
    have hε0 : (0 : ℝ) < eccErrorConst E := eccErrorConst_pos E
    have hδ0 : (0 : ℝ) < 1 / 3 := by norm_num
    obtain ⟨alg, hsamp, hRuns, hPAC⟩ := lem_online_lower_bound L hOn hTime hε0 hδ0
    -- Constant `K0` such that `alg.samples n ≤ K0 * (mB n + 1)`
    set ε₀ := min (eccErrorConst E) 1
    have hε₀0 : 0 < ε₀ := lt_min hε0 zero_lt_one
    let K0 : ℕ := ⌈(32 / ε₀) * (Real.log 2 + Real.log (1 / 3 : ℝ)⁻¹)⌉₊ + 2
    have hm_bound : ∀ n, alg.samples n ≤ K0 * (mB n + 1) := fun n => by
      rw [hsamp n]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog3 : 0 ≤ Real.log (1 / 3 : ℝ)⁻¹ := Real.log_nonneg (by norm_num)
      have h1 : (32 / ε₀) * ((m n : ℝ) * Real.log 2 + Real.log (1 / 3 : ℝ)⁻¹) ≤
          ((mB n : ℝ) + 1) * ((32 / ε₀) * (Real.log 2 + Real.log (1 / 3 : ℝ)⁻¹)) := by
        have hmR : (m n : ℝ) ≤ (mB n : ℝ) := by exact_mod_cast hm_le n
        have hmB0 : (0 : ℝ) ≤ (mB n : ℝ) := Nat.cast_nonneg _
        have hpos : 0 ≤ 32 / ε₀ := by positivity
        rw [mul_left_comm ((mB n : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hmR, hmB0, hlog2, hlog3]) hpos
      have hceil := Nat.le_ceil ((32 / ε₀) * (Real.log 2 + Real.log (1 / 3 : ℝ)⁻¹))
      have h2 : (32 / ε₀) * ((m n : ℝ) * Real.log 2 + Real.log (1 / 3 : ℝ)⁻¹) ≤
          (((⌈(32 / ε₀) * (Real.log 2 + Real.log (1 / 3 : ℝ)⁻¹)⌉₊ + 1) * (mB n + 1) : ℕ) : ℝ) := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ (mB n : ℝ) + 1)
        nlinarith only [h1, hmul]
      have h3 := Nat.ceil_le.mpr h2
      dsimp only [K0]; nlinarith only [h3]
    -- Constant `K1` such that PAC runtime `≤ K1 * ((tB n + p n + 1) * (mB n + 1))`
    let K1 : ℕ := (E.rateConst + 3) * (K0 + 1)
    have hTB_bound : ∀ n,
        (t_on n + certDim E p n + n + 1) * (alg.samples n + 1) ≤
          K1 * ((tB n + p n + 1) * (mB n + 1)) := fun n => by
      have hdim_le : certDim E p n ≤ (E.rateConst + 1) * p n := by
        have hsz : idxBits E p n ≤ E.rateConst * p n := Nat.size_le.mpr Nat.lt_two_pow_self
        have hpn := hge n
        rw [certDim_eq_add]; nlinarith only [hsz, hpn]
      have h1 : t_on n + certDim E p n + n + 1 ≤ (E.rateConst + 3) * (tB n + p n + 1) := by
        have ht := ht_le n; have hpn := hge n; nlinarith only [ht, hdim_le, hpn]
      have h2 : alg.samples n + 1 ≤ (K0 + 1) * (mB n + 1) := by
        have := hm_bound n; nlinarith only [this]
      calc (t_on n + certDim E p n + n + 1) * (alg.samples n + 1)
          ≤ ((E.rateConst + 3) * (tB n + p n + 1)) * ((K0 + 1) * (mB n + 1)) :=
            Nat.mul_le_mul h1 h2
        _ = K1 * ((tB n + p n + 1) * (mB n + 1)) := by dsimp only [K1]; ring
    have hRuns_scaled : alg.RunsInTime (fun n => (tB n + p n + 1) * (mB n + 1)) :=
      hRuns.mono K1 fun n => by rw [← hsamp n]; exact (hTB_bound n).trans (Nat.le_add_right ..)
    -- Computability of `mOut n := K0 * (mB n + 1)` and `BOut n := (tB n + p n + 1) * (mB n + 1)`
    have hm_inO' := computableInO_space_le_time hm_comp
    have hm_succ := ComputableInO.unarySucc'.comp hm_inO'
    have hmOut_inO : ComputableInO (fun n => K0 * (mB n + 1)) encUnary encUnary
        (fun n => Tm n + mB n + 1) (fun n => Tm n + mB n + 1) := by
      have h1 := (computableInO_const_mul_unary K0).comp hm_succ
      exact h1.mono 4
        (fun n => by
          simp only [Function.comp_apply, encUnary_apply, List.length_replicate]; omega)
        (fun n => by
          simp only [Function.comp_apply, encUnary_apply, List.length_replicate]; omega)
    obtain ⟨c_clk, d_clk, T_clk, S_clk, hB_inO, hT_clk⟩ :=
      computableInO_onlineClock hp hge hm_comp ht_comp
    obtain ⟨d, hRT⟩ :=
      hMain.2.2.2.2.1 hm_bound hRuns_scaled (fun _ => le_rfl) hPAC hmOut_inO hB_inO
    obtain ⟨c_m_out, -, hm_out_len⟩ := hm_inO'
    have hmB_le_Tm : ∀ n, mB n ≤ c_m_out * (Tm n + 1) := fun n => by
      have := hm_out_len n; simpa [encUnary_apply] using this
    obtain ⟨Clog, hClog⟩ := exists_pow_log_le_mul d_clk
    set dFin := max d d_clk + 3
    set CIn := c_clk * (Clog + 4) + c_m_out + K0 + 20
    set CFin := 2 ^ (5 * K0) * CIn + 1
    refine ⟨5 * K0, dFin, RTIME_mono_of_le_mul_add (C := CFin) (fun n => ?_) hRT⟩
    set Ton := (tB n + p n + 1) * (mB n + 1)
    set Lton := Nat.log 2 (Ton + 1) + 1
    set B_rhs := (p n + 1) ^ dFin * ((Ton + 1) * Lton ^ 2)
    set RHS := Tm n + TB n + B_rhs
    have hpow_split : 2 ^ (5 * (K0 * (mB n + 1))) = 2 ^ (5 * K0) * 2 ^ (5 * K0 * mB n) := by
      rw [show 5 * (K0 * (mB n + 1)) = 5 * K0 + 5 * K0 * mB n by ring, pow_add]
    rw [hpow_split]
    have h1_B : 1 ≤ B_rhs := Nat.succ_le_of_lt (by dsimp only [B_rhs, Lton]; positivity)
    have hTon_L : Ton + 1 ≤ (Ton + 1) * Lton ^ 2 :=
      Nat.le_mul_of_pos_right _ (by dsimp only [Lton]; positivity)
    have hB_Ton : (Ton + 1) * Lton ^ 2 ≤ B_rhs :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hp_dFin : p n + 1 ≤ (p n + 1) ^ dFin :=
      Nat.le_self_pow (by dsimp only [dFin]; omega) _
    have hp2_dFin : (p n + 1) ^ 2 ≤ (p n + 1) ^ dFin :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [dFin]; omega)
    have hpd_dFin : (p n + 1) ^ d ≤ (p n + 1) ^ dFin :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [dFin]; omega)
    have hlog_pow : Lton ^ d_clk ≤ Clog * B_rhs := by
      have h1 : Lton ^ d_clk ≤ (Nat.log 2 (Ton + 1) + 2) ^ d_clk :=
        Nat.pow_le_pow_left (by dsimp only [Lton]; omega) d_clk
      exact (h1.trans (hClog Ton)).trans (Nat.mul_le_mul_left Clog (hTon_L.trans hB_Ton))
    have hTclk_bd : T_clk n ≤ c_clk * (Clog + 4) * RHS := by
      have h1 := hT_clk n
      have hp_B : p n + 1 ≤ B_rhs := hp_dFin.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have hTm_R : Tm n ≤ RHS := by dsimp only [RHS]; omega
      have hTB_R : TB n ≤ RHS := by dsimp only [RHS]; omega
      have hB_R : B_rhs ≤ RHS := Nat.le_add_left ..
      have hinner : Tm n + TB n + p n + Lton ^ d_clk + 1 ≤ (Clog + 4) * RHS := by
        have hCL : Clog * B_rhs ≤ Clog * RHS := Nat.mul_le_mul_left Clog hB_R
        have hEq : (Clog + 4) * RHS = Clog * RHS + 4 * RHS := by ring
        linarith only [hlog_pow, hp_B, hCL, hB_R, hTm_R, hTB_R, hEq]
      exact h1.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c_clk hinner)
    have hTm_bd : Tm n + mB n + 1 ≤ (c_m_out + 2) * RHS := by
      have hm1 := hmB_le_Tm n
      have hTm_R : Tm n ≤ RHS := by dsimp only [RHS]; omega
      have h1_R : 1 ≤ RHS := h1_B.trans (Nat.le_add_left ..)
      have hcm : c_m_out * (Tm n + 1) ≤ c_m_out * RHS :=
        Nat.mul_le_mul_left c_m_out (by dsimp only [RHS]; linarith only [h1_B])
      have hEq : (c_m_out + 2) * RHS = c_m_out * RHS + 2 * RHS := by ring
      linarith only [hm1, hcm, hTm_R, h1_R, hEq]
    have hMid_bd : (p n + 1) * ((K0 * (mB n + 1) + 1) * (p n + 1) + (Ton + 1) * Lton ^ 2) ≤
        (K0 + 2) * B_rhs := by
      have hmT : mB n + 1 ≤ Ton := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hK_Ton : K0 * (mB n + 1) + 1 ≤ (K0 + 1) * (Ton + 1) := by nlinarith only [hmT]
      have hA : (p n + 1) * ((K0 * (mB n + 1) + 1) * (p n + 1)) ≤ (K0 + 1) * B_rhs := by
        calc _ = (K0 * (mB n + 1) + 1) * (p n + 1) ^ 2 := by ring
          _ ≤ ((K0 + 1) * (Ton + 1)) * (p n + 1) ^ dFin := Nat.mul_le_mul hK_Ton hp2_dFin
          _ ≤ ((K0 + 1) * ((Ton + 1) * Lton ^ 2)) * (p n + 1) ^ dFin :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTon_L)
          _ = (K0 + 1) * B_rhs := by dsimp only [B_rhs]; ring
      have hB : (p n + 1) * ((Ton + 1) * Lton ^ 2) ≤ B_rhs :=
        Nat.mul_le_mul_right _ hp_dFin
      have hEq : (K0 + 2) * B_rhs = (K0 + 1) * B_rhs + B_rhs := by ring
      have hDist : (p n + 1) * ((K0 * (mB n + 1) + 1) * (p n + 1) + (Ton + 1) * Lton ^ 2) =
          (p n + 1) * ((K0 * (mB n + 1) + 1) * (p n + 1)) +
            (p n + 1) * ((Ton + 1) * Lton ^ 2) := by ring
      linarith only [hA, hB, hEq, hDist]
    have hpd_B : (p n + 1) ^ d ≤ B_rhs :=
      hpd_dFin.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have htU_B : tU n ≤ B_rhs := by
      have hlogp : Nat.log 2 (p n + 1) + 1 ≤ p n + 1 := by
        have := Nat.log_lt_self 2 (Nat.succ_ne_zero (p n)); rw [Nat.succ_eq_add_one] at this; omega
      have h1 : tU n ≤ (p n + 1) ^ 2 := by
        dsimp only [tU]; rw [sq]; exact Nat.mul_le_mul_left _ hlogp
      exact (h1.trans hp2_dFin).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hsum : (Tm n + mB n + 1) + T_clk n +
        (p n + 1) * ((K0 * (mB n + 1) + 1) * (p n + 1) + (Ton + 1) * Lton ^ 2) +
        (p n + 1) ^ d + tU n ≤ CIn * RHS := by
      have hMB : (K0 + 2) * B_rhs ≤ (K0 + 2) * RHS := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
      have hB_R : B_rhs ≤ RHS := Nat.le_add_left ..
      have hCIn : CIn * RHS =
          c_clk * (Clog + 4) * RHS + (c_m_out + 2) * RHS + (K0 + 2) * RHS + 16 * RHS := by
        dsimp only [CIn]; ring
      linarith only [hTm_bd, hTclk_bd, hMid_bd, hMB, hpd_B, htU_B, hB_R, hCIn]
    calc 2 ^ (5 * K0) * 2 ^ (5 * K0 * mB n) * _
        ≤ 2 ^ (5 * K0) * 2 ^ (5 * K0 * mB n) * (CIn * RHS) := Nat.mul_le_mul_left _ hsum
      _ = (2 ^ (5 * K0) * CIn) * (2 ^ (5 * K0 * mB n) * RHS) := by ring
      _ ≤ CFin * (2 ^ (5 * K0 * mB n) * RHS) + CFin :=
          (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right ..)
  · exact cor_many_mistakes_upper_bound E hV
  · have hp_un : ComputableInO p encUnary encUnary (fun n => p n + p n) (fun n => p n + p n) := by
      have hp_nat : ComputableInO p encUnary encNat (fun n => n + p n) (fun n => n + p n) :=
        ((hp.computableInO.comp (ComputableInO.of_eq (f := fun n : ℕ => List.replicate n true)
          (encIn := encUnary) (encMid := encBits) fun _ => rfl)).of_enc_eq fun n => by
            simp [Function.comp_apply]).mono 2
          (fun n => by simp [encUnary_apply]; omega) (fun n => by simp [encUnary_apply]; omega)
      have h1 := ComputableInO.natToUnary.comp hp_nat
      exact h1.mono 2 (fun n => by have := hge n; omega) (fun n => by have := hge n; omega)
    have hk_inO : ComputableInO (fun n => E.rateConst * p n) encUnary encUnary
        (fun n => p n) (fun n => p n) :=
      ((computableInO_const_mul_unary E.rateConst).comp hp_un).mono 4
        (fun _ => by omega) (fun _ => by omega)
    obtain ⟨hOn, hRuns⟩ := claim_many_mistakes_upper_bound_tm
      (isClassSparse_certConceptClass E (taggedUniversalVerifier p) p) hk_inO (ck := 2) fun n => by
        have h1 : p n ≤ E.rateConst * p n := Nat.le_mul_of_pos_left _ E.rateConst_pos
        have h2 : E.rateConst * p n ≤ (certDim E p n + 1) * (E.rateConst * p n + 1) :=
          (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        omega
    refine ⟨sparseOnlineLearner (certDim E p) (fun n => E.rateConst * p n), hOn, ?_⟩
    exact hRuns.mono (E.rateConst + 1) fun n => by nlinarith only []

/-- Companion `NTIME(p)`-hardness pullback of `thm_online` (`extensions.tex:106`): under `hp_pad`,
any computational online learner for `npHardClass p` collapses every `L ∈ NTIME encBits p` into
`RTIME`. -/
theorem thm_online_collapse {p : ℕ → ℕ} (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hp_mono : Monotone p) (hp_pad : ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (p n + 1) ≤ p (c * n + c))
    {L_on : CompOnlineLearner (certDim justesenECC p)} {m t_on mB tB Tm Sm TB SB : ℕ → ℕ}
    (hOn : L_on.LearnsOnline (npHardClass p) m) (hTime : L_on.RunsInTimePerRound t_on)
    (hm_le : ∀ n, m n ≤ mB n) (ht_le : ∀ n, t_on n ≤ tB n)
    (hm_comp : ComputableInO mB encUnary encUnary Tm Sm)
    (ht_comp : ComputableInO tB encUnary encNat TB SB) :
    ∀ L ∈ NTIME encBits p, ∃ c_red c d : ℕ, 1 ≤ c_red ∧
      L ∈ RTIME encBits fun n =>
        let N := c_red * n + c_red
        let T_on := (tB N + p N + 1) * (mB N + 1)
        2 ^ (c * mB N) *
          (Tm N + TB N + (p N + 1) ^ d * ((T_on + 1) * (Nat.log 2 (T_on + 1) + 1) ^ 2)) + n := by
  intro L hL
  obtain ⟨c_red, hc_red, hpull⟩ := mem_RTIME_of_taggedUniversalNTIME hge hp_mono hp_pad hL
  obtain ⟨c, d, hRT⟩ :=
    (thm_online hp hge hp_mono).2.2.2.1 hOn hTime hm_le ht_le hm_comp ht_comp
  have hL_rt := hpull hRT
  exact ⟨c_red, c, d, hc_red, hL_rt⟩

end Papers.arxiv_2507_13222
