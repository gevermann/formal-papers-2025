module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hojer Key, "A SAT-centered XAI method for
   Deep Learning based Video Understanding", arXiv:2503.23870, https://arxiv.org/abs/2503.23870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23870.Defs
public import Papers.arxiv_2503_23870.Encodings
public import Papers.arxiv_2503_23870.WhyExplanation
public import Papers.arxiv_2503_23870.WhyNotExplanation

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Spatio-Temporal Video Action Model & Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain instantiations of the entire
SAT-centered formal XAI framework of Hojer Key, *A SAT-centered XAI method for Deep Learning
based Video Understanding* (`arXiv:2503.23870`, Sections 3.2.2, 3.3.1, and 4.1.1–4.1.4):

- A 2-frame × 2-feature spatio-temporal recurrent action recognition model (`jumping` vs
  `running`, `main.tex:232`, `main.tex:241`) over the full 5-part `ModelVar` partition
  (`B_W ∪ B_B ∪ B_A ∪ B_F ∪ B_O`), with explicit temporal hidden-state transition
  `h₀ = feat(0, 0)`, `h₁ = h₀ ∧ feat(1, 0)`, and irrelevant background features `(0, 1)`, `(1, 1)`.
- Unconditional joint non-vacuity (`videoModel_nonvacuity`): proves `IsFaithfulEncoding`, literal
  Algorithm 1 collapse to `∅`, repaired Algorithm 1 recovering the exact proper minimal abductive
  explanation `{(0, 0), (1, 0)}` (size 2 of 4), and Algorithm 2 returning a minimum-cardinality
  contrastive explanation of Hamming distance 1 flipping `jumping` to `running`.
- Concrete non-degenerate arithmetic and activation CNF witnesses: 3-bit shift-and-add
  multiplication (`5 * 6 = 30`) and 4-bit signed two's-complement ReLU (`ReLU(-3) = 0`,
  `ReLU(5) = 5`).

## Main definitions

- `Papers.arxiv_2503_23870.VideoAction`
- `Papers.arxiv_2503_23870.videoActionPredict`
- `Papers.arxiv_2503_23870.videoModelCNF`
- `Papers.arxiv_2503_23870.videoModelEncoding`

## Main results

- `Papers.arxiv_2503_23870.isFaithfulEncoding_videoModel`
- `Papers.arxiv_2503_23870.videoModel_whyExplanation_repaired`
- `Papers.arxiv_2503_23870.videoModel_whyNotExplanation`
- `Papers.arxiv_2503_23870.videoModel_nonvacuity`
- `Papers.arxiv_2503_23870.bitMulCNF_threeBit_witness`
- `Papers.arxiv_2503_23870.reluCNF_fourBit_witness`
-/

public section

namespace Papers.arxiv_2503_23870

open Cslib
open Cslib.Logic.PL

/-- Video action classes from Section 3.3.1 (`main.tex:232`, `main.tex:241`). -/
inductive VideoAction where
  /-- Action class `'jumping'`. -/
  | jumping
  /-- Action class `'running'`. -/
  | running
  deriving DecidableEq

/-- Variable space for the 2-frame × 2-feature spatio-temporal video action model, instantiating
all five variable classes `B_W ∪ B_B ∪ B_A ∪ B_F ∪ B_O` (`main.tex:317-321`). -/
abbrev VideoModelVar : Type :=
  ModelVar Unit Unit (Fin 2) (Fin 2 × Fin 2) Unit

/-- Two-clause CNF equivalence `a ↔ b`. -/
def iffCNF {V : Type*} (a b : V) : CNF V :=
  [[(a, false), (b, true)], [(a, true), (b, false)]]

/-- Evaluation characterization of `iffCNF`. -/
theorem eval_iffCNF_iff {V : Type*} (a b : V) (σ : V → Bool) :
    (iffCNF a b).eval σ = true ↔ σ a = σ b := by
  unfold iffCNF
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.and_true]
  cases σ a <;> cases σ b <;> decide

/-- Reference spatio-temporal action classifier on 2 frames × 2 spatial features: predicts
`jumping` iff frame 0 exhibits upward motion `(0, 0)` AND frame 1 exhibits airborne elevation
`(1, 0)`, independent of the two background features `(0, 1)` and `(1, 1)`. -/
def videoActionPredict (v : Fin 2 × Fin 2 → Bool) : VideoAction :=
  if v (0, 0) && v (1, 0) then .jumping else .running

/-- CNF encoding of the 2-frame recurrent video action classifier over `VideoModelVar`:
- discretized unit weight `weight () = true` and bias `bias () = false`,
- frame-0 hidden activation `activation 0 ↔ feature (0, 0)`,
- frame-1 recurrent transition `activation 1 ↔ (activation 0 ∧ feature (1, 0))`,
- class output bit `output () ↔ activation 1`. -/
def videoModelCNF : CNF VideoModelVar :=
  [litClause (.weight ()) true, litClause (.bias ()) false] ++
  iffCNF (.activation 0) (.feature (0, 0)) ++
  thresholdNeuronCNF (.activation 0) (.feature (1, 0)) (.activation 1) ++
  iffCNF (.output ()) (.activation 1)

/-- Canonical `LogicalEncoding` of the 2-frame spatio-temporal video action classifier. -/
def videoModelEncoding :
    LogicalEncoding VideoModelVar (Fin 2 × Fin 2) Unit VideoAction where
  modelCNF := videoModelCNF
  featVar := ModelVar.feature
  outVar := ModelVar.output
  outBits := [()]
  classBits a _ := match a with
    | .jumping => true
    | .running => false

/-- Exact evaluation characterization of `videoModelCNF`. -/
theorem eval_videoModelCNF_iff (σ : VideoModelVar → Bool) :
    videoModelCNF.eval σ = true ↔
      σ (.weight ()) = true ∧
      σ (.bias ()) = false ∧
      σ (.activation 0) = σ (.feature (0, 0)) ∧
      σ (.activation 1) = (σ (.activation 0) && σ (.feature (1, 0))) ∧
      σ (.output ()) = σ (.activation 1) := by
  unfold videoModelCNF
  simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, eval_litClause, eval_iffCNF_iff,
    eval_thresholdNeuronCNF_iff, thresholdNeuronEval_eq_and, Bool.and_eq_true, Bool.and_true,
    beq_iff_eq]
  tauto

/-- `videoModelEncoding` is faithful to `videoActionPredict`. -/
theorem isFaithfulEncoding_videoModel :
    IsFaithfulEncoding videoModelEncoding videoActionPredict where
  sound σ hσ := by
    obtain ⟨_, _, hh0, hh1, hout⟩ := (eval_videoModelCNF_iff σ).mp hσ
    rw [LogicalEncoding.eval_outputEqCNF_eq_true_iff]
    intro o _
    have hval : σ (.output ()) = (σ (.feature (0, 0)) && σ (.feature (1, 0))) := by
      rw [hout, hh1, hh0]
    cases h0 : σ (.feature (0, 0)) <;> cases h1 : σ (.feature (1, 0)) <;>
      simp [videoModelEncoding, videoActionPredict, hval, h0, h1]
  complete v := by
    refine ⟨fun x ↦ match x with
      | .weight () => true
      | .bias () => false
      | .activation ⟨0, _⟩ => v (0, 0)
      | .activation ⟨1, _⟩ => v (0, 0) && v (1, 0)
      | .feature f => v f
      | .output () => v (0, 0) && v (1, 0), ?_, fun _ ↦ rfl⟩
    rw [videoModelEncoding, eval_videoModelCNF_iff]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  classBits_inj c₁ c₂ h := by
    have h0 := h () (List.mem_singleton_self ())
    cases c₁ <;> cases c₂ <;> simp_all [videoModelEncoding]

/-- Canonical list of all 4 spatio-temporal features `(frame, spatial_feature)`. -/
def videoFeatureList : List (Fin 2 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- Equivalence indexing the 4 spatio-temporal video features by `Fin 4`. -/
def videoFeatureEquiv : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 1)
    | ⟨2, _⟩ => (1, 0)
    | ⟨3, _⟩ => (1, 1)
  invFun
    | (⟨0, _⟩, ⟨0, _⟩) => 0
    | (⟨0, _⟩, ⟨1, _⟩) => 1
    | (⟨1, _⟩, ⟨0, _⟩) => 2
    | (⟨1, _⟩, ⟨1, _⟩) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- The two motion/height features `{(0, 0), (1, 0)}` form the unique minimal abductive explanation
for `videoActionPredict` on the all-`true` input video (`jumping`). -/
theorem videoModel_unique_minimal_abductive :
    let v : Fin 2 × Fin 2 → Bool := fun _ ↦ true
    let Estar : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    IsMinimalAbductiveExplanation videoActionPredict v Estar ∧
      ∀ E : Finset (Fin 2 × Fin 2),
        IsSufficientExplanation videoActionPredict v E → Estar ⊆ E := by
  intro v Estar
  have hsub_all : ∀ E : Finset (Fin 2 × Fin 2),
      IsSufficientExplanation videoActionPredict v E → Estar ⊆ E := by
    intro E hE
    have hEsuff := (isSufficientExplanation_iff videoActionPredict v E).mp hE
    intro p hp
    simp only [Estar, Finset.mem_insert, Finset.mem_singleton] at hp
    by_contra hpnot
    let v' : Fin 2 × Fin 2 → Bool := fun q ↦ if q = p then false else true
    have hagree : ∀ q ∈ E, v' q = v q := by
      intro q hq
      have hne : q ≠ p := fun hEq ↦ hpnot (hEq ▸ hq)
      simp [v', v, hne]
    have hpred := hEsuff v' hagree
    rcases hp with rfl | rfl <;> simp [videoActionPredict, v', v] at hpred
  have hEstar_suff : IsSufficientExplanation videoActionPredict v Estar := by
    rw [isSufficientExplanation_iff]
    intro v' hv'
    have h00 : v' (0, 0) = true := hv' (0, 0) (by simp [Estar])
    have h10 : v' (1, 0) = true := hv' (1, 0) (by simp [Estar])
    simp [videoActionPredict, h00, h10, v]
  have hEstar_min : IsMinimalAbductiveExplanation videoActionPredict v Estar := by
    rw [isMinimalAbductiveExplanation_iff]
    refine ⟨hEstar_suff, fun E' hss hE' ↦ ?_⟩
    exact hss.2 (hsub_all E' hE')
  exact ⟨hEstar_min, hsub_all⟩

/-- On the 2-frame × 2-feature video model predicting `jumping`, repaired Algorithm 1 returns
exactly `{(0, 0), (1, 0)}` (size 2 of 4), while literal Algorithm 1 collapses to `∅`. -/
theorem videoModel_whyExplanation_repaired :
    let v : Fin 2 × Fin 2 → Bool := fun _ ↦ true
    let Estar : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    whyExplanationRepaired videoModelEncoding videoFeatureList v .jumping
        Finset.univ videoFeatureList = Estar ∧
      whyExplanationLiteral videoModelEncoding videoFeatureList v .jumping
        Finset.univ videoFeatureList = ∅ := by
  intro v Estar
  have hcov : ∀ p : Fin 2 × Fin 2, p ∈ videoFeatureList := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [videoFeatureList]
  have hminE := whyExplanationRepaired_minimal isFaithfulEncoding_videoModel hcov v hcov
  obtain ⟨hEstar_min, hsub_all⟩ := videoModel_unique_minimal_abductive
  have hrep_eq :
      whyExplanationRepaired videoModelEncoding videoFeatureList v .jumping
        Finset.univ videoFeatureList = Estar := by
    set E := whyExplanationRepaired videoModelEncoding videoFeatureList v .jumping
      Finset.univ videoFeatureList
    have hEsuff : IsSufficientExplanation videoActionPredict v E :=
      ((isMinimalAbductiveExplanation_iff _ _ _).mp
        (by simpa [videoActionPredict, v] using hminE)).1
    have hsub : Estar ⊆ E := hsub_all E hEsuff
    by_contra hne
    have hss : Estar ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩
    have hEmin := ((isMinimalAbductiveExplanation_iff _ _ _).mp
      (by simpa [videoActionPredict, v] using hminE)).2
    exact hEmin Estar hss ((isMinimalAbductiveExplanation_iff _ _ _).mp hEstar_min).1
  have hsat :
      (whyLiteralCNF videoModelEncoding videoFeatureList v .jumping Finset.univ).Satisfiable := by
    obtain ⟨σ, hm, hv, ho⟩ := isFaithfulEncoding_videoModel.exists_assignment_for_input v
    refine ⟨σ, (eval_whyLiteralCNF_eq_true_iff _ _ _ _ _ σ).mpr ⟨hm, ?_, ?_⟩⟩
    · rw [eval_fixFeatureSet_eq_true_iff fun p _ ↦ hcov p]
      intro p _
      exact hv p
    · simpa [videoActionPredict, v] using ho
  have hlit_empty :=
    whyExplanationLiteral_eq_empty (fun p _ ↦ hcov p) (fun p _ ↦ hcov p) hsat
  exact ⟨hrep_eq, hlit_empty⟩

/-- On the 2-frame × 2-feature video model predicting `jumping`, Algorithm 2 ("Why not `running`?")
returns a minimum-cardinality contrastive explanation `Δ` of Hamming distance 1 (`{(0, 0)}` or
`{(1, 0)}`), intersecting the minimal abductive explanation `{(0, 0), (1, 0)}`. -/
theorem videoModel_whyNotExplanation :
    let v : Fin 2 × Fin 2 → Bool := fun _ ↦ true
    ∃ Δ : Finset (Fin 2 × Fin 2),
      whyNotExplanation videoModelEncoding videoFeatureEquiv v .running = some Δ ∧
      IsMinCardContrastiveExplanation videoActionPredict v .running Δ ∧
      Δ.card = 1 ∧
      hammingDist (flipFeatures v Δ) v = 1 ∧
      (({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) ∩ Δ).Nonempty := by
  intro v
  have hcxp00 : IsContrastiveExplanation videoActionPredict v .running {(0, 0)} := by
    rw [isContrastiveExplanation_iff]
    simp [videoActionPredict]
  have hsome : (whyNotExplanation videoModelEncoding videoFeatureEquiv v .running).isSome := by
    rw [whyNotExplanation_isSome_iff isFaithfulEncoding_videoModel videoFeatureEquiv v .running]
    obtain ⟨σ, hm, _, ho⟩ :=
      isFaithfulEncoding_videoModel.exists_assignment_for_input (flipFeatures v {(0, 0)})
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    exact ⟨hm, by simpa [(isContrastiveExplanation_iff _ _ _ _).mp hcxp00] using ho⟩
  obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp hsome
  have hmin :=
    whyNotExplanation_minCard isFaithfulEncoding_videoModel videoFeatureEquiv v .running hΔ
  have hcard_le : Δ.card ≤ 1 := by
    have hle := ((isMinCardContrastiveExplanation_iff _ _ _ _).mp hmin).2 {(0, 0)} hcxp00
    simpa using hle
  have hcard_pos : 0 < Δ.card := by
    by_contra hzero
    have hemp : Δ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcxp := (isContrastiveExplanation_iff _ _ _ _).mp
      (((isMinCardContrastiveExplanation_iff _ _ _ _).mp hmin).1)
    rw [hemp, flipFeatures_empty] at hcxp
    simp [videoActionPredict, v] at hcxp
  have hcard_eq : Δ.card = 1 := by omega
  have hham : hammingDist (flipFeatures v Δ) v = 1 := by
    rw [hammingDist_flipFeatures, hcard_eq]
  have hinter : (({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) ∩ Δ).Nonempty := by
    have hEsuff := ((isMinimalAbductiveExplanation_iff _ _ _).mp
      videoModel_unique_minimal_abductive.1).1
    have hcxp := ((isMinCardContrastiveExplanation_iff _ _ _ _).mp hmin).1
    exact abductive_inter_contrastive_nonempty hEsuff hcxp (by simp [videoActionPredict])
  exact ⟨Δ, hΔ, hmin, hcard_eq, hham, hinter⟩

/-- **Unconditional joint non-vacuity witness** for the full framework on the non-degenerate
2-frame × 2-feature spatio-temporal video model (`T = 2`, 4 features, proper 2-feature minimal
abductive explanation, 1-flip contrastive explanation, and faithful `ModelVar` CNF encoding). -/
theorem videoModel_nonvacuity :
    let v : Fin 2 × Fin 2 → Bool := fun _ ↦ true
    let Estar : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    IsFaithfulEncoding videoModelEncoding videoActionPredict ∧
      Estar.card = 2 ∧
      Estar ⊂ Finset.univ ∧
      whyExplanationRepaired videoModelEncoding videoFeatureList v .jumping
        Finset.univ videoFeatureList = Estar ∧
      (∃ Δ : Finset (Fin 2 × Fin 2),
        whyNotExplanation videoModelEncoding videoFeatureEquiv v .running = some Δ ∧
        Δ.card = 1) := by
  intro v Estar
  obtain ⟨Δ, hΔ, _, hcard, _, _⟩ := videoModel_whyNotExplanation
  have hcard2 : Estar.card = 2 := by decide
  have hss : Estar ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
    have hmem : ((0, 1) : Fin 2 × Fin 2) ∈ Estar := hEq.symm ▸ Finset.mem_univ _
    simp [Estar] at hmem
  exact ⟨isFaithfulEncoding_videoModel, hcard2, hss, videoModel_whyExplanation_repaired.1,
    ⟨Δ, hΔ, hcard⟩⟩

/-! ### Concrete Non-Degenerate Arithmetic & ReLU CNF Witnesses (§4.1.2) -/

/-- Non-degenerate 3-bit multiplication witness (`5 * 6 = 30`) verifying both soundness and
completeness of `bitMulCNF 3`. -/
theorem bitMulCNF_threeBit_witness :
    ∃ σ : MulVar 3 → Bool,
      (bitMulCNF 3).eval σ = true ∧
      (BitString.equivFin 3 (σ ∘ MulVar.xVar) : ℕ) = 5 ∧
      (BitString.equivFin 3 (σ ∘ MulVar.wVar) : ℕ) = 6 ∧
      (BitString.equivFin 6 (σ ∘ MulVar.accVar (Fin.last 3)) : ℕ) = 30 := by
  let x : BitString 3 := fun i ↦ match i with | ⟨0, _⟩ => true | ⟨1, _⟩ => false | ⟨2, _⟩ => true
  let w : BitString 3 := fun i ↦ match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => true
  obtain ⟨σ, hsat, hx, hw⟩ := bitMulCNF_complete 3 x w
  have hxEq : σ ∘ MulVar.xVar = x := funext hx
  have hwEq : σ ∘ MulVar.wVar = w := funext hw
  have hxVal : (BitString.equivFin 3 (σ ∘ MulVar.xVar) : ℕ) = 5 := by
    rw [hxEq, BitString.val_equivFin_eq_sum]
    decide
  have hwVal : (BitString.equivFin 3 (σ ∘ MulVar.wVar) : ℕ) = 6 := by
    rw [hwEq, BitString.val_equivFin_eq_sum]
    decide
  have hprod := bitMulCNF_sound 3 hsat
  rw [hxVal, hwVal] at hprod
  exact ⟨σ, hsat, hxVal, hwVal, hprod⟩

/-- Non-degenerate 4-bit signed two's-complement ReLU witnesses verifying both the negative branch
(`ReLU(-3) = 0`) and positive branch (`ReLU(5) = 5`) of `reluCNF`. -/
theorem reluCNF_fourBit_witness :
    (∃ σ : ReluVar 4 → Bool,
      (reluCNF (by omega : 0 < 4) ReluVar.inVar ReluVar.outVar).eval σ = true ∧
      (BitString.equivBitVec (σ ∘ ReluVar.inVar)).toInt = -3 ∧
      (BitString.equivBitVec (σ ∘ ReluVar.outVar)).toInt = 0) ∧
    (∃ σ : ReluVar 4 → Bool,
      (reluCNF (by omega : 0 < 4) ReluVar.inVar ReluVar.outVar).eval σ = true ∧
      (BitString.equivBitVec (σ ∘ ReluVar.inVar)).toInt = 5 ∧
      (BitString.equivBitVec (σ ∘ ReluVar.outVar)).toInt = 5) := by
  let zNeg : BitString 4 := BitString.equivBitVec.symm (BitVec.ofInt 4 (-3))
  let zPos : BitString 4 := BitString.equivBitVec.symm (BitVec.ofInt 4 5)
  constructor
  · obtain ⟨σ, hsat, hin⟩ := reluCNF_complete (by omega : 0 < 4) zNeg
    have hinEq : σ ∘ ReluVar.inVar = zNeg := funext hin
    have htoInt : (BitString.equivBitVec (σ ∘ ReluVar.inVar)).toInt = -3 := by
      rw [hinEq, Equiv.apply_symm_apply]
      decide
    have hrelu := reluCNF_toInt_eq_max (by omega : 0 < 4) ReluVar.inVar ReluVar.outVar hsat
    rw [htoInt] at hrelu
    exact ⟨σ, hsat, htoInt, by simpa using hrelu⟩
  · obtain ⟨σ, hsat, hin⟩ := reluCNF_complete (by omega : 0 < 4) zPos
    have hinEq : σ ∘ ReluVar.inVar = zPos := funext hin
    have htoInt : (BitString.equivBitVec (σ ∘ ReluVar.inVar)).toInt = 5 := by
      rw [hinEq, Equiv.apply_symm_apply]
      decide
    have hrelu := reluCNF_toInt_eq_max (by omega : 0 < 4) ReluVar.inVar ReluVar.outVar hsat
    rw [htoInt] at hrelu
    exact ⟨σ, hsat, htoInt, by simpa using hrelu⟩

end Papers.arxiv_2503_23870
