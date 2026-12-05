module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.ModelCheckingUEG
public import CslibFrontier.Computability.Complexity.Classes.Space

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Polynomial-Time UEG Reduction to Quantified Model Checking (Section 3.2)

Proves polynomial-time computability of the UEG reduction `uegToMC` (`G ↦ (M_G, d, φ_G)`),
establishing Corollary `lem:red-gg2cua` (`main.tex:1260`) and Remark `rem:red` (`main.tex:1264`).
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section UEGPolyTime

private theorem computableInPolyTime_ueg_toTuple :
    ComputableInPolyTime (fun G : UEGInstance => (G.numVerts, G.edges, G.root)) encUEG
      (encPair encUnary (encPair (encList (encPair encNat encNat)) encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_ueg_numVerts :
    ComputableInPolyTime UEGInstance.numVerts encUEG encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp computableInPolyTime_ueg_toTuple

@[fun_prop]
private theorem computableInPolyTime_ueg_edges :
    ComputableInPolyTime UEGInstance.edges encUEG (encList (encPair encNat encNat)) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encUnary _)).comp
    computableInPolyTime_ueg_toTuple

@[fun_prop]
private theorem computableInPolyTime_ueg_root :
    ComputableInPolyTime UEGInstance.root encUEG encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encUnary _)).comp
    computableInPolyTime_ueg_toTuple

@[fun_prop]
private theorem computableInPolyTime_normEdge :
    ComputableInPolyTime UEGInstance.normEdge (encPair encNat encNat) (encPair encNat encNat) :=
  (show ComputableInPolyTime (fun e : ℕ × ℕ => if e.1 ≤ e.2 then (e.1, e.2) else (e.2, e.1))
    (encPair encNat encNat) (encPair encNat encNat) from by polytime).of_enc_eq fun _ => rfl

private theorem length_encList_mem_le_ueg {α : Type} (enc : α ↪ List Bool) {a : α} {l : List α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

@[fun_prop]
private theorem computableInPolyTime_dedupPairs :
    ComputableInPolyTime UEGInstance.dedupPairs
      (encList (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
  have hstep : ComputableInPolyTime
      (fun p : (Bool × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        if p.1.2.elem p.2 then p.1.2 else p.2 :: p.1.2)
      (encPair (encPair encBool (encList (encPair encNat encNat))) (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
    polytime
  have hfold : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => l.foldl (fun acc x => if acc.elem x then acc else x :: acc) [])
      (encList (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun _ => false) (list := id) (init := fun _ => [])
      (step := fun _ acc x => if acc.elem x then acc else x :: acc)
      (ComputableInPolyTime.const false) (by polytime) (by polytime) hstep
      (growth := fun l => 2 * (encList (encPair encNat encNat) l).length + 1)
      (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)) ?_
    intro l acc x hx
    dsimp only [id] at hx
    split_ifs
    · omega
    · have hle := length_encList_mem_le_ueg (encPair encNat encNat) hx
      simp only [encList_cons, List.length_append, length_frame]
      omega
  exact ((ComputableInPolyTime.listReverse (encPair encNat encNat)).comp hfold).of_enc_eq
    fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_validEdges :
    ComputableInPolyTime UEGInstance.validEdges encUEG (encList (encPair encNat encNat)) := by
  have hmap : ComputableInPolyTime (fun G : UEGInstance => G.edges.map UEGInstance.normEdge)
      encUEG (encList (encPair encNat encNat)) := by polytime
  have hltPair : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
      (encPair encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)
  have hnum1 : ComputableInPolyTime (fun p : UEGInstance × (ℕ × ℕ) => p.1.numVerts + 1)
      (encPair encUEG (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun p : UEGInstance × (ℕ × ℕ) => p.1.numVerts + 1)
      (encPair encUEG (encPair encNat encNat)) encUnary)
  have hlt1 : ComputableInPolyTime (fun p : UEGInstance × (ℕ × ℕ) => decide (p.2.1 < p.2.2))
      (encPair encUEG (encPair encNat encNat)) encBool :=
    hltPair.comp (ComputableInPolyTime.snd encUEG (encPair encNat encNat))
  have hp22 : ComputableInPolyTime (fun p : UEGInstance × (ℕ × ℕ) => p.2.2)
      (encPair encUEG (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encUEG (encPair encNat encNat))
  have hlt2 : ComputableInPolyTime
      (fun p : UEGInstance × (ℕ × ℕ) => decide (p.2.2 < p.1.numVerts + 1))
      (encPair encUEG (encPair encNat encNat)) encBool :=
    hltPair.comp (hp22.prod hnum1)
  have hand2 : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encPair encBool encBool) encBool := by polytime
  have hpred : ComputableInPolyTime
      (fun p : UEGInstance × (ℕ × ℕ) =>
        decide (p.2.1 < p.2.2) && decide (p.2.2 < p.1.numVerts + 1))
      (encPair encUEG (encPair encNat encNat)) encBool :=
    hand2.comp (hlt1.prod hlt2)
  exact (computableInPolyTime_dedupPairs.comp
    (ComputableInPolyTime.filterWithInput hmap hpred)).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_uegNumPairs :
    ComputableInPolyTime uegNumPairs encUnary encUnary := by
  have heq : ∀ n : ℕ, uegNumPairs n = if 1 ≤ (n + 1) / 2 then (n + 1) / 2 else 1 := by
    intro n; simp only [uegNumPairs_def, Nat.max_def]
  exact (show ComputableInPolyTime (fun n : ℕ => if 1 ≤ (n + 1) / 2 then (n + 1) / 2 else 1)
    encUnary encUnary from by polytime).of_enc_eq fun n => congrArg encUnary (heq n).symm

private theorem computableInPolyTime_edgeSkill_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => UEGInstance.edgeSkill p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encNat encNat)) encNat := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1 + 1)
      (encPair encUnary (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => p.1 + 1) (encPair encUnary (encPair encNat encNat)) encUnary)
  have hne : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => UEGInstance.normEdge p.2)
      (encPair encUnary (encPair encNat encNat)) (encPair encNat encNat) :=
    computableInPolyTime_normEdge.comp (ComputableInPolyTime.snd encUnary (encPair encNat encNat))
  have hf1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (UEGInstance.normEdge p.2).1)
      (encPair encUnary (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hne
  have hf2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (UEGInstance.normEdge p.2).2)
      (encPair encUnary (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hne
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp (h1.prod hf1)) hf2)
    (ComputableInPolyTime.const 1)).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_edgeSkill {γ : Type} {encIn : γ ↪ List Bool}
    {fN : γ → ℕ} {fU fV : γ → ℕ}
    (hN : ComputableInPolyTime fN encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encNat)
    (hV : ComputableInPolyTime fV encIn encNat) :
    ComputableInPolyTime (fun x => UEGInstance.edgeSkill (fN x) (fU x) (fV x)) encIn encNat :=
  computableInPolyTime_edgeSkill_pair.comp (hN.prod (hU.prod hV))

@[fun_prop]
private theorem computableInPolyTime_uegAllEdgeSkills :
    ComputableInPolyTime uegAllEdgeSkills encUEG (encList encNat) :=
  (show ComputableInPolyTime
    (fun G : UEGInstance => G.validEdges.map fun e => UEGInstance.edgeSkill G.numVerts e.1 e.2)
    encUEG (encList encNat) from by polytime).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_inducedModel (mode : UEGQuantMode) :
    ComputableInPolyTime (inducedModel mode) encUEG encFinModel := by
  cases mode with
  | boxPlus =>
    exact (show ComputableInPolyTime (fun G : UEGInstance =>
      FinModel.mk G.numVerts
        (G.validEdges.map fun e => (e.1, e.2, [UEGInstance.edgeSkill G.numVerts e.1 e.2]))
        [] ((List.range (G.numVerts + 1)).map fun x => (x, [x])))
      encUEG encFinModel from by polytime).of_enc_eq fun _ => rfl
  | boxReskill =>
    exact (show ComputableInPolyTime (fun G : UEGInstance =>
      FinModel.mk G.numVerts
        (G.validEdges.map fun e => (e.1, e.2, [UEGInstance.edgeSkill G.numVerts e.1 e.2]))
        [] ((List.range (G.numVerts + 1)).map fun x => (x, [x])))
      encUEG encFinModel from by polytime).of_enc_eq fun _ => rfl
  | boxMinus =>
    exact (show ComputableInPolyTime (fun G : UEGInstance =>
      FinModel.mk G.numVerts
        (G.validEdges.map fun e => (e.1, e.2, [UEGInstance.edgeSkill G.numVerts e.1 e.2]))
        ((List.range (2 * uegNumPairs G.validEdges.length)).map fun i => (i, uegAllEdgeSkills G))
        ((List.range (G.numVerts + 1)).map fun x => (x, [x])))
      encUEG encFinModel from by polytime).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_uegPsi_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ => uegPsi p.1 p.2)
      (encPair encUnary encUnary) encFormula := by
  simp only [uegPsi_def]
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)
  have hitem : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => Formula.know p.1.2 (.atom p.2))
      (encPair (encPair encUnary encUnary) encUnary) encFormula := by
    have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => p.1.2) (encPair (encPair encUnary encUnary) encUnary) encUnary)
    have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => p.2) (encPair (encPair encUnary encUnary) encUnary) encUnary)
    exact computableInPolyTime_formula_know ha (computableInPolyTime_formula_atom hx)
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (p.1 + 1)).map fun x => Formula.know p.2 (.atom x))
      (encPair encUnary encUnary) (encList encFormula) :=
    ComputableInPolyTime.mapWithInput (by polytime) hitem
  exact computableInPolyTime_formula_and
    (computableInPolyTime_formula_neg
      (computableInPolyTime_formula_know h1 (ComputableInPolyTime.const Formula.bot)))
    (computableInPolyTime_formula_bigOr hlist)

private theorem computableInPolyTime_uegPsi {γ : Type} {encIn : γ ↪ List Bool}
    {fN fT : γ → ℕ} (hN : ComputableInPolyTime fN encIn encUnary)
    (hT : ComputableInPolyTime fT encIn encUnary) :
    ComputableInPolyTime (fun x => uegPsi (fN x) (fT x)) encIn encFormula := by
  have h := computableInPolyTime_uegPsi_pair.comp (hN.prod hT)
  exact h

private theorem computableInPolyTime_uegChi_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ => uegChi p.1 p.2)
      (encPair encUnary encUnary) encFormula := by
  simp only [uegChi_def]
  have hinner : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        Formula.and (.atom p.1.2)
          (Formula.and (Formula.hatK p.1.1.2 (.atom p.2)) (.know p.1.1.1.2 (.atom p.2))))
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      encFormula := by
    have hx : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary)
    have hj : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary)
    have hi : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary)
    have hy : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary)
    polytime
  polytime

private theorem computableInPolyTime_uegChi {γ : Type} {encIn : γ ↪ List Bool}
    {fN fT : γ → ℕ} (hN : ComputableInPolyTime fN encIn encUnary)
    (hT : ComputableInPolyTime fT encIn encUnary) :
    ComputableInPolyTime (fun x => uegChi (fN x) (fT x)) encIn encFormula :=
  computableInPolyTime_uegChi_pair.comp (hN.prod hT)

@[fun_prop]
private theorem computableInPolyTime_quantBox (mode : UEGQuantMode) {γ : Type}
    {encIn : γ ↪ List Bool} {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => quantBox mode (a x) (φ x)) encIn encFormula := by
  cases mode <;> simp only [quantBox_boxPlus, quantBox_boxReskill, quantBox_boxMinus] <;> fun_prop

@[fun_prop]
private theorem computableInPolyTime_quantDia (mode : UEGQuantMode) {γ : Type}
    {encIn : γ ↪ List Bool} {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => quantDia mode (a x) (φ x)) encIn encFormula := by
  cases mode <;> simp only [quantDia_boxPlus, quantDia_boxReskill, quantDia_boxMinus] <;> fun_prop

/-- One round wrapper building `uegFormulaTail` bottom-up from the inside out. -/
private def uegWrapRound (mode : UEGQuantMode) (numVerts : ℕ) (acc : Formula) (r : ℕ) : Formula :=
  let t := 2 * r
  quantDia mode t
    (Formula.and (uegPsi numVerts t)
      (Formula.and (.neg (uegChi numVerts t))
        (.know t (quantBox mode (t + 1)
          (Formula.or (.neg (uegPsi numVerts (t + 1)))
            (Formula.or (uegChi numVerts (t + 1)) (Formula.hatK (t + 1) acc)))))))

private theorem uegFormulaTail_eq_foldl (mode : UEGQuantMode) (numVerts : ℕ) (m : ℕ) :
    uegFormulaTail mode numVerts 0 (m + 1) =
      ((List.range m).reverse).foldl (uegWrapRound mode numVerts)
        (uegFormulaTail mode numVerts (2 * m) 1) := by
  have hgen : ∀ (k t : ℕ),
      uegFormulaTail mode numVerts (2 * t) (k + 1) =
        (((List.range k).map (· + t)).reverse).foldl (uegWrapRound mode numVerts)
          (uegFormulaTail mode numVerts (2 * (t + k)) 1) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have hrange : ((List.range (k + 1)).map (· + t)).reverse =
          ((List.range k).map (· + (t + 1))).reverse ++ [t] := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, Nat.zero_add]
        congr 2
        exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega
      rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (t + 1)
      have hmul : 2 * (t + 1 + k) = 2 * (t + (k + 1)) := by omega
      rw [hmul] at hih
      rw [← hih]
      simp only [uegFormulaTail_succ_succ, uegWrapRound]
      have : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [this]
  simpa using hgen m 0

private theorem encFormula_quantBox_le (mode : UEGQuantMode) (a : ℕ) (φ : Formula) :
    (encFormula (quantBox mode a φ)).length ≤
      2 * (encFormulaToken (.boxPlus, a, [])).length + (encFormula φ).length + 120 := by
  have hkind : ∀ k : FormulaKind, (encFormulaKind k).length ≤ 15 := by
    intro k; cases k <;> simp [encFormulaKind_apply, FormulaKind.toNat_def]
  cases mode <;>
    simp only [quantBox_boxPlus, quantBox_boxReskill, quantBox_boxMinus, encFormula_apply,
      Formula.tokens_boxPlus, Formula.tokens_boxReskill, Formula.tokens_boxMinus, encList_cons,
      List.length_append,
      length_frame, length_encPair]
  all_goals
    have := hkind .boxPlus; have := hkind .boxReskill; have := hkind .boxMinus
    omega

private theorem encFormula_uegWrapRound_le (mode : UEGQuantMode) (numVerts r : ℕ) (acc : Formula) :
    (encFormula (uegWrapRound mode numVerts acc r)).length ≤
      (encFormula acc).length +
        (encFormula (uegPsi numVerts (2 * r))).length +
        (encFormula (uegChi numVerts (2 * r))).length +
        (encFormula (uegPsi numVerts (2 * r + 1))).length +
        (encFormula (uegChi numVerts (2 * r + 1))).length +
        20 * (encNat (2 * r + 1)).length + 20 * (encNat (2 * r)).length + 2500 := by
  have htoken_const : ∀ k : FormulaKind, (encFormulaToken (k, 0, [])).length ≤ 35 := by
    intro k; cases k <;> simp [encFormulaToken_def, encFormulaKind_apply, FormulaKind.toNat_def]
  have htoken_a : ∀ (k : FormulaKind) (a : ℕ),
      (encFormulaToken (k, a, [])).length ≤ 2 * (encNat a).length + 35 := by
    intro k a; cases k <;> simp [encFormulaToken_def, encFormulaKind_apply, FormulaKind.toNat_def]
  have hneg : ∀ φ : Formula, (encFormula (.neg φ)).length ≤ (encFormula φ).length + 71 := by
    intro φ
    simp only [encFormula_apply, Formula.tokens_neg, encList_cons, List.length_append,
      length_frame]
    have := htoken_const .neg; omega
  have himp : ∀ φ ψ : Formula,
      (encFormula (.imp φ ψ)).length ≤ (encFormula φ).length + (encFormula ψ).length + 71 := by
    intro φ ψ
    simp only [encFormula_apply, Formula.tokens_imp, encList_cons, encList_append,
      List.length_append, length_frame]
    have := htoken_const .imp; omega
  have hand : ∀ φ ψ : Formula,
      (encFormula (Formula.and φ ψ)).length ≤
        (encFormula φ).length + (encFormula ψ).length + 213 := by
    intro φ ψ
    simp only [Formula.and_def]
    have := hneg (.imp φ (.neg ψ)); have := himp φ (.neg ψ); have := hneg ψ; omega
  have hor : ∀ φ ψ : Formula,
      (encFormula (Formula.or φ ψ)).length ≤
        (encFormula φ).length + (encFormula ψ).length + 142 := by
    intro φ ψ
    simp only [Formula.or_def]
    have := himp (.neg φ) ψ; have := hneg φ; omega
  have hknow : ∀ (a : ℕ) (φ : Formula),
      (encFormula (.know a φ)).length ≤
        (encFormula φ).length + 4 * (encNat a).length + 71 := by
    intro a φ
    simp only [encFormula_apply, Formula.tokens_know, encList_cons, List.length_append,
      length_frame]
    have := htoken_a .know a; omega
  have hhatK : ∀ (a : ℕ) (φ : Formula),
      (encFormula (Formula.hatK a φ)).length ≤
        (encFormula φ).length + 4 * (encNat a).length + 213 := by
    intro a φ
    simp only [Formula.hatK_def]
    have := hneg (.know a (.neg φ)); have := hknow a (.neg φ); have := hneg φ; omega
  have hqb : ∀ (a : ℕ) (φ : Formula),
      (encFormula (quantBox mode a φ)).length ≤
        (encFormula φ).length + 4 * (encNat a).length + 200 := by
    intro a φ
    have h1 := encFormula_quantBox_le mode a φ
    have h2 := htoken_a .boxPlus a
    omega
  have hqd : ∀ (a : ℕ) (φ : Formula),
      (encFormula (quantDia mode a φ)).length ≤
        (encFormula φ).length + 4 * (encNat a).length + 342 := by
    intro a φ
    have heq : quantDia mode a φ = .neg (quantBox mode a (.neg φ)) := by cases mode <;> rfl
    rw [heq]
    have := hneg (quantBox mode a (.neg φ)); have := hqb a (.neg φ); have := hneg φ; omega
  unfold uegWrapRound
  dsimp only
  have h1 := hqd (2 * r) (Formula.and (uegPsi numVerts (2 * r))
    (Formula.and (.neg (uegChi numVerts (2 * r)))
      (.know (2 * r) (quantBox mode (2 * r + 1)
        (Formula.or (.neg (uegPsi numVerts (2 * r + 1)))
          (Formula.or (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc)))))))
  have h2 := hand (uegPsi numVerts (2 * r))
    (Formula.and (.neg (uegChi numVerts (2 * r)))
      (.know (2 * r) (quantBox mode (2 * r + 1)
        (Formula.or (.neg (uegPsi numVerts (2 * r + 1)))
          (Formula.or (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc))))))
  have h3 := hand (.neg (uegChi numVerts (2 * r)))
    (.know (2 * r) (quantBox mode (2 * r + 1)
      (Formula.or (.neg (uegPsi numVerts (2 * r + 1)))
        (Formula.or (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc)))))
  have h4 := hneg (uegChi numVerts (2 * r))
  have h5 := hknow (2 * r) (quantBox mode (2 * r + 1)
    (Formula.or (.neg (uegPsi numVerts (2 * r + 1)))
      (Formula.or (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc))))
  have h6 := hqb (2 * r + 1) (Formula.or (.neg (uegPsi numVerts (2 * r + 1)))
    (Formula.or (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc)))
  have h7 := hor (.neg (uegPsi numVerts (2 * r + 1)))
    (Formula.or (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc))
  have h8 := hneg (uegPsi numVerts (2 * r + 1))
  have h9 := hor (uegChi numVerts (2 * r + 1)) (Formula.hatK (2 * r + 1) acc)
  have h10 := hhatK (2 * r + 1) acc
  omega

@[fun_prop]
private theorem computableInPolyTime_inducedFormula (mode : UEGQuantMode) :
    ComputableInPolyTime (inducedFormula mode) encUEG encFormula := by
  let mFn : UEGInstance → ℕ := fun G => uegNumPairs G.validEdges.length - 1
  have hm_eq : ∀ G : UEGInstance, uegNumPairs G.validEdges.length = mFn G + 1 := by
    intro G; dsimp only [mFn]; simp only [uegNumPairs_def]; omega
  have heq : ∀ G : UEGInstance, inducedFormula mode G =
      ((List.range (mFn G)).reverse).foldl (uegWrapRound mode G.numVerts)
        (uegFormulaTail mode G.numVerts (2 * mFn G) 1) := by
    intro G
    simp only [inducedFormula_def]
    rw [hm_eq G, uegFormulaTail_eq_foldl]
  refine ComputableInPolyTime.of_enc_eq ?_ (fun G => congrArg _ (heq G))
  have hmU : ComputableInPolyTime mFn encUEG encUnary := by
    dsimp only [mFn]; polytime
  have h2mU : ComputableInPolyTime (fun G : UEGInstance => 2 * mFn G) encUEG encUnary :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary).comp hmU
  have h2m1U : ComputableInPolyTime (fun G : UEGInstance => 2 * mFn G + 1) encUEG encUnary :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary).comp h2mU
  have hbase : ComputableInPolyTime
      (fun G : UEGInstance => uegFormulaTail mode G.numVerts (2 * mFn G) 1)
      encUEG encFormula := by
    have h1 : ∀ G : UEGInstance, uegFormulaTail mode G.numVerts (2 * mFn G) 1 =
        quantDia mode (2 * mFn G)
          (Formula.and (uegPsi G.numVerts (2 * mFn G))
            (Formula.and (.neg (uegChi G.numVerts (2 * mFn G)))
              (.know (2 * mFn G) (quantBox mode (2 * mFn G + 1)
                (Formula.or (.neg (uegPsi G.numVerts (2 * mFn G + 1)))
                  (uegChi G.numVerts (2 * mFn G + 1))))))) := fun _ => rfl
    refine ComputableInPolyTime.of_enc_eq ?_ (fun G => congrArg _ (h1 G))
    have ht : ComputableInPolyTime (fun G : UEGInstance => 2 * mFn G) encUEG encNat :=
      ComputableInPolyTime.unary_to_binary.comp h2mU
    have ht1 : ComputableInPolyTime (fun G : UEGInstance => 2 * mFn G + 1) encUEG encNat :=
      ComputableInPolyTime.unary_to_binary.comp h2m1U
    have hpsi0 := computableInPolyTime_uegPsi computableInPolyTime_ueg_numVerts h2mU
    have hchi0 := computableInPolyTime_uegChi computableInPolyTime_ueg_numVerts h2mU
    have hpsi1 := computableInPolyTime_uegPsi computableInPolyTime_ueg_numVerts h2m1U
    have hchi1 := computableInPolyTime_uegChi computableInPolyTime_ueg_numVerts h2m1U
    exact computableInPolyTime_quantDia mode ht
      (computableInPolyTime_formula_and hpsi0
        (computableInPolyTime_formula_and (computableInPolyTime_formula_neg hchi0)
          (computableInPolyTime_formula_know ht
            (computableInPolyTime_quantBox mode ht1
              (computableInPolyTime_formula_or (computableInPolyTime_formula_neg hpsi1) hchi1)))))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × Formula) × ℕ => uegWrapRound mode p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encFormula) encUnary) encFormula := by
    unfold uegWrapRound
    let E := encPair (encPair encUnary encFormula) encUnary
    have hN : ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => p.1.1) E encUnary := by
      dsimp only [E]; polytime
    have hAcc : ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => p.1.2) E encFormula := by
      dsimp only [E]; polytime
    have h2rU : ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => 2 * p.2) E encUnary := by
      dsimp only [E]; polytime
    have h2r1U : ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => 2 * p.2 + 1) E encUnary := by
      dsimp only [E]; polytime
    have ht : ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => 2 * p.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp h2rU
    have ht1 : ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => 2 * p.2 + 1) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp h2r1U
    have hpsi0 := computableInPolyTime_uegPsi hN h2rU
    have hchi0 := computableInPolyTime_uegChi hN h2rU
    have hpsi1 := computableInPolyTime_uegPsi hN h2r1U
    have hchi1 := computableInPolyTime_uegChi hN h2r1U
    exact computableInPolyTime_quantDia mode ht
      (computableInPolyTime_formula_and hpsi0
        (computableInPolyTime_formula_and (computableInPolyTime_formula_neg hchi0)
          (computableInPolyTime_formula_know ht
            (computableInPolyTime_quantBox mode ht1
              (computableInPolyTime_formula_or (computableInPolyTime_formula_neg hpsi1)
                (computableInPolyTime_formula_or hchi1
                  (computableInPolyTime_formula_hatK ht1 hAcc)))))))
  -- Compute a polynomial growth bound valid for every `r ∈ (List.range (mFn G)).reverse`.
  let rowBound : UEGInstance → ℕ := fun G =>
    ((List.range (mFn G)).map fun r =>
      (encFormula (uegPsi G.numVerts (2 * r))).length +
      (encFormula (uegChi G.numVerts (2 * r))).length +
      (encFormula (uegPsi G.numVerts (2 * r + 1))).length +
      (encFormula (uegChi G.numVerts (2 * r + 1))).length +
      20 * (encNat (2 * r + 1)).length + 20 * (encNat (2 * r)).length + 2500).sum
  have hrow_poly : PolyBounded (fun G : UEGInstance => (encUEG G).length) rowBound := by
    -- Bound via `encList` of the mapped terms (each computable in polytime).
    let listFn : UEGInstance → List (Formula × Formula × Formula × Formula × ℕ × ℕ) := fun G =>
      (List.range (mFn G)).map fun r =>
        (uegPsi G.numVerts (2 * r), uegChi G.numVerts (2 * r),
         uegPsi G.numVerts (2 * r + 1), uegChi G.numVerts (2 * r + 1),
         2 * r + 1, 2 * r)
    have hlist : ComputableInPolyTime listFn encUEG
        (encList (encPair encFormula (encPair encFormula
          (encPair encFormula (encPair encFormula (encPair encNat encNat)))))) := by
      have hN : ComputableInPolyTime (fun p : UEGInstance × ℕ => p.1.numVerts)
          (encPair encUEG encUnary) encUnary :=
        computableInPolyTime_ueg_numVerts.comp (ComputableInPolyTime.fst encUEG encUnary)
      have h2rU : ComputableInPolyTime (fun p : UEGInstance × ℕ => 2 * p.2)
          (encPair encUEG encUnary) encUnary := by polytime
      have h2r1U : ComputableInPolyTime (fun p : UEGInstance × ℕ => 2 * p.2 + 1)
          (encPair encUEG encUnary) encUnary := by polytime
      have h1 : ComputableInPolyTime (fun p : UEGInstance × ℕ => 2 * p.2 + 1)
          (encPair encUEG encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp h2r1U
      have h2 : ComputableInPolyTime (fun p : UEGInstance × ℕ => 2 * p.2)
          (encPair encUEG encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp h2rU
      have hbody := (computableInPolyTime_uegPsi hN h2rU).prod
        ((computableInPolyTime_uegChi hN h2rU).prod
          ((computableInPolyTime_uegPsi hN h2r1U).prod
            ((computableInPolyTime_uegChi hN h2r1U).prod (h1.prod h2))))
      exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hmU) hbody
    have hm_poly : PolyBounded (fun G : UEGInstance => (encUEG G).length) mFn :=
      ComputableInPolyTime.polyBounded hmU
    refine PolyBounded.mono ((PolyBounded.const 2500).mul
      (hlist.polyBounded_length.add hm_poly)) ?_
    intro G
    dsimp only [rowBound, listFn]
    have hsum_le : ∀ l : List ℕ,
        (l.map fun r =>
          (encFormula (uegPsi G.numVerts (2 * r))).length +
          (encFormula (uegChi G.numVerts (2 * r))).length +
          (encFormula (uegPsi G.numVerts (2 * r + 1))).length +
          (encFormula (uegChi G.numVerts (2 * r + 1))).length +
          20 * (encNat (2 * r + 1)).length + 20 * (encNat (2 * r)).length + 2500).sum ≤
        2500 * ((encList (encPair encFormula (encPair encFormula
          (encPair encFormula (encPair encFormula (encPair encNat encNat)))))
          (l.map fun r =>
            (uegPsi G.numVerts (2 * r), uegChi G.numVerts (2 * r),
             uegPsi G.numVerts (2 * r + 1), uegChi G.numVerts (2 * r + 1),
             2 * r + 1, 2 * r))).length + l.length) := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame,
          length_encPair, List.length_cons] at ih ⊢
        omega
    simpa [List.length_range] using hsum_le (List.range (mFn G))
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := UEGInstance.numVerts) (list := fun G => (List.range (mFn G)).reverse)
    (init := fun G => uegFormulaTail mode G.numVerts (2 * mFn G) 1)
    (step := fun N acc r => uegWrapRound mode N acc r)
    (by polytime) (by dsimp only [mFn]; polytime) hbase hstep hrow_poly ?_
  intro G acc r hr
  have hr' : r ∈ List.range (mFn G) := by simpa using hr
  have hmem_le : (encFormula (uegPsi G.numVerts (2 * r))).length +
      (encFormula (uegChi G.numVerts (2 * r))).length +
      (encFormula (uegPsi G.numVerts (2 * r + 1))).length +
      (encFormula (uegChi G.numVerts (2 * r + 1))).length +
      20 * (encNat (2 * r + 1)).length + 20 * (encNat (2 * r)).length + 2500 ≤ rowBound G :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hr')
  have hstep_le := encFormula_uegWrapRound_le mode G.numVerts r acc
  omega

theorem computableInPolyTime_uegToMC (mode : UEGQuantMode) :
    ComputableInPolyTime (uegToMC mode) encUEG encMCInstance :=
  ((computableInPolyTime_inducedModel mode).prod
    (computableInPolyTime_ueg_root.prod (computableInPolyTime_inducedFormula mode))).of_enc_eq
    fun _ => rfl

end UEGPolyTime

/-! ### Corollary `lem:red-gg2cua` and Remark `rem:red` -/

/-- **Corollary `lem:red-gg2cua` (`main.tex:1260`)**: The undirected edge geography (UEG) problem
is polynomial-time reducible to the model checking problem for `L_{\boxplus}`. -/
theorem cor_red_ueg_to_boxPlus :
    PolyTimeReducible encUEG encMCInstance UEG (ModelChecking LangMask.LBoxPlus) :=
  ⟨uegToMC .boxPlus, computableInPolyTime_uegToMC .boxPlus,
    uegToMC_mem_iff .boxPlus (by simp [UEGQuantMode.mask_boxPlus, LangMask.subset_def])⟩

/-- **Remark `rem:red` (`main.tex:1264`)**: UEG is polynomial-time reducible to the model checking
problem for `L_{\Box}`, `L_{\boxminus}`, and any logic extending `L` with at least one quantifier
modality from `{⊞, ⊟, □}`. -/
theorem rem_red_ueg_to_quantifier {m : LangMask} (hm : m.hasQuantifier) :
    PolyTimeReducible encUEG encMCInstance UEG (ModelChecking m) := by
  rcases hm with hplus | hminus | hreskill
  · exact ⟨uegToMC .boxPlus, computableInPolyTime_uegToMC .boxPlus,
      uegToMC_mem_iff .boxPlus (by
        simp [UEGQuantMode.mask_boxPlus, LangMask.subset_def, LangMask.LBoxPlus_def, hplus])⟩
  · exact ⟨uegToMC .boxMinus, computableInPolyTime_uegToMC .boxMinus,
      uegToMC_mem_iff .boxMinus (by
        simp [UEGQuantMode.mask_boxMinus, LangMask.subset_def, LangMask.LBoxMinus_def, hminus])⟩
  · exact ⟨uegToMC .boxReskill, computableInPolyTime_uegToMC .boxReskill,
      uegToMC_mem_iff .boxReskill (by
        simp [UEGQuantMode.mask_boxReskill, LangMask.subset_def, LangMask.LBoxReskill_def,
          hreskill])⟩

end Papers.arxiv_2504_01733

