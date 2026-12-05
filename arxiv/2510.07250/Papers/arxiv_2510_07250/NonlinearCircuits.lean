module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.KernelComplexity
public import Papers.arxiv_2510_07250.NonlinearProposal
public import Papers.arxiv_2510_07250.SubmatrixReduction

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Nonlinear-Mean, Quadratic-Link, and Submatrix Real-RAM Circuits (`arXiv:2510.07250`)

Constructive `RealCircuit` realizations of `nonlinearProposalKernel`, `nonlinearProposalDensity`,
the `O(N ^ 3)` Faà di Bruno / Bell-polynomial signed-kernel evaluator
(`nonlinearTruncKernelCircuit`, matching `assump:Teval`), `nonlinearReductionKernel`, the
zero-oracle quadratic reduction (`quadNonlinearReductionCircuit`), and the Section 3.3 submatrix
reduction (`submatrixReductionCircuit`).

## Main definitions

- `nonlinearProposalCircuit`, `nonlinearProposalDensityCircuit`.
- `emitHermite`, `emitOrdBell`, `nonlinearTruncKernelCircuit`, `nonlinearReductionCircuit`.
- `quadDerivsCircuit`, `quadNonlinearReductionCircuit`, `submatrixReductionCircuit`.

## Main results

- `toScalarKernel_nonlinearReductionCircuit`, `cost_nonlinearReductionCircuit_le`.
- `toScalarKernel_quadNonlinearReductionCircuit`, `cost_quadNonlinearReductionCircuit_le`.
- `toKernel_submatrixReductionCircuit`, `cost_submatrixReductionCircuit_le`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Nonlinear Gaussian proposal, Hermite, Bell polynomial, and signed-kernel circuits -/

private def unaryRemap (off : ℕ) (wArg : ℕ) (k : ℕ) : ℕ :=
  if k = 0 then wArg else off + (k - 1)

private lemma injective_unaryRemap {off wArg : ℕ} (hw : wArg < off) :
    Function.Injective (unaryRemap off wArg) := by
  intro a b hab
  dsimp only [unaryRemap] at hab
  split_ifs at hab <;> omega

private lemma runOps_unaryCircuit (cF : RealCircuit 1 0 0 [] 1) (off wArg : ℕ)
    (hw : wArg < off) (tape : ℕ → ℝ) (hzero : ∀ k, off ≤ k → tape k = 0) :
    let W := runOps off tape (cF.steps.map (RealOp.remap (unaryRemap off wArg)))
    let wZero := off + cF.steps.length
    let wRes := if cF.outputs 0 < cF.totalIn + cF.steps.length then
      unaryRemap off wArg (cF.outputs 0) else wZero
    runOps wZero W [RealOp.const 0] wRes = cF.evalDet1 (tape wArg) := by
  intro W wZero wRes
  have hinit : ∀ a : ℕ,
      tape (unaryRemap off wArg a) =
        RealCircuit.initTape (fun _ : Fin 1 ↦ tape wArg) (Fin.elim0 : Fin 0 → ℝ)
          (Fin.elim0 : Fin 0 → ℝ) (fun i ↦ Fin.elim0 i : HaarTape []) a := by
    intro a
    simp only [unaryRemap, RealCircuit.initTape_eq, haarWireCount_nil, add_zero]
    by_cases h0 : a = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte, show ¬ a < 1 by omega, ↓reduceDIte]
      exact hzero _ (by omega)
  have hW := runOps_map_remap (ops := cF.steps) (off₁ := 1) (off₂ := off)
    (injective_unaryRemap hw) (fun t _ ↦ by
      dsimp only [unaryRemap]; rw [ite_eq_right (by omega)]; omega) hinit
  rw [runOps_cons, runOps_nil]
  dsimp only [wRes]
  by_cases hlt : cF.outputs 0 < cF.totalIn + cF.steps.length
  · have hρlt : unaryRemap off wArg (cF.outputs 0) < wZero := by
      simp only [unaryRemap, wZero, RealCircuit.totalIn_eq, haarWireCount_nil, add_zero] at hlt ⊢
      split_ifs <;> omega
    simp only [hlt, ↓reduceIte, hρlt.ne]
    dsimp only [W]; rw [hW]; exact (cF.evalDet1_eq (tape wArg)).symm
  · simp only [hlt, ↓reduceIte, RealOp.eval_const]
    symm
    simp only [RealCircuit.evalDet1_eq, RealCircuit.evalDet_eq]
    have htot : cF.totalIn = 1 := by simp [RealCircuit.totalIn_eq, haarWireCount_nil]
    have hge : 1 + cF.steps.length ≤ cF.outputs 0 := by omega
    rw [htot, runOps_eq_zero_of_ge hge]
    simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
    simp [show ¬ cF.outputs 0 < 1 by omega]

/-- Gaussian proposal circuit for `nonlinearProposalKernel f τ` (`x ↦ 𝒩(f(x/τ), 4)`). -/
def nonlinearProposalCircuit (cF : RealCircuit 1 0 0 [] 1) (τ : ℝ) :
    RealCircuit 1 0 1 [] 1 :=
  let ρ := unaryRemap 4 3
  let wZero := 4 + cF.steps.length
  let wF := if cF.outputs 0 < cF.totalIn + cF.steps.length then ρ (cF.outputs 0) else wZero
  { steps := [RealOp.const τ, RealOp.div 0 2, RealOp.const 2, RealOp.mul 4 1] |> fun _ ↦
      [RealOp.const τ, RealOp.div 0 2] ++ cF.steps.map (RealOp.remap ρ) ++
      [RealOp.const 0, RealOp.const 2, RealOp.mul (wZero + 1) 1,
       RealOp.add wF (wZero + 2)]
    outputs := fun _ ↦ wZero + 3 }

theorem cost_nonlinearProposalCircuit (cF : RealCircuit 1 0 0 [] 1) (τ : ℝ) :
    (nonlinearProposalCircuit cF τ).cost = cF.cost + 7 := by
  simp only [RealCircuit.cost_eq, nonlinearProposalCircuit, List.length_append, List.length_map,
    List.length_cons, List.length_nil, haarCost_nil]
  omega

theorem toScalarKernel_nonlinearProposalCircuit (cF : RealCircuit 1 0 0 [] 1)
    {f : ℝ → ℝ} (hf : ∀ t, cF.evalDet1 t = f t) (τ : ℝ) :
    (nonlinearProposalCircuit cF τ).toScalarKernel = nonlinearProposalKernel f τ := by
  have hf_meas : Measurable f := by
    have heq : f = cF.evalDet1 := funext fun t ↦ (hf t).symm
    rw [heq]; exact cF.measurable_evalDet1
  ext1 x
  rw [RealCircuit.toScalarKernel_apply, nonlinearProposalKernel_apply_eq_gaussianReal hf_meas]
  have hmap : ProbabilityTheory.gaussianReal (f (x / τ)) 4 =
      (ProbabilityTheory.gaussianReal 0 1).map (fun g ↦ f (x / τ) + 2 * g) := by
    have h1 : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun g ↦ (2 : ℝ) * g) =
        ProbabilityTheory.gaussianReal 0 4 := by
      convert ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) (2 : ℝ) using 2
      · simp
      · ext; norm_num
    have h2 := ProbabilityTheory.gaussianReal_map_const_add (μ := (0 : ℝ)) (v := 4) (f (x / τ))
    rw [zero_add] at h2
    rw [← h2, ← h1, Measure.map_map (measurable_const_add _) (measurable_const_mul _)]
    rfl
  rw [hmap]
  have hmp : MeasurePreserving
      (fun rng : (Fin 0 → ℝ) × (Fin 1 → ℝ) × HaarTape [] ↦ rng.2.1 0)
      (RealCircuit.randMeasure 0 1 []) (ProbabilityTheory.gaussianReal 0 1) := by
    have mp1 : MeasurePreserving (fun f : Fin 1 → ℝ ↦ f 0)
        (Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
        (ProbabilityTheory.gaussianReal (0 : ℝ) 1) :=
      MeasureTheory.measurePreserving_eval _ 0
    have hfst : MeasurePreserving Prod.fst
        ((Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
          (haarTapeMeasure []))
        (Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1) :=
      MeasureTheory.measurePreserving_fst
    have hsnd : MeasurePreserving Prod.snd
        (RealCircuit.randMeasure 0 1 [])
        ((Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
          (haarTapeMeasure [])) :=
      MeasureTheory.measurePreserving_snd
    exact mp1.comp (hfst.comp hsnd)
  have hm_lin : Measurable fun g : ℝ ↦ f (x / τ) + 2 * g :=
    (measurable_const_add _).comp (measurable_const_mul _)
  rw [← hmp.map_eq, Measure.map_map hm_lin hmp.measurable]
  congr 1
  funext rng
  simp only [Function.comp_apply, RealCircuit.evalDet_eq, nonlinearProposalCircuit,
    RealCircuit.totalIn_eq, haarWireCount_nil, add_zero]
  set W₀ := RealCircuit.initTape (fun _ : Fin 1 ↦ x) rng.1 rng.2.1 rng.2.2
  have h12 : runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2] 3 = x / τ := by
    simp [runOps_cons, runOps_nil, W₀, RealCircuit.initTape_eq]
  have h12_1 : runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2] 1 = rng.2.1 0 := by
    simp [runOps_cons, runOps_nil, W₀, RealCircuit.initTape_eq]
  have hzero : ∀ k, 4 ≤ k → runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2] k = 0 := fun k hk ↦ by
    rw [runOps_eq_zero_of_ge (by simp; omega)]
    simp [W₀, RealCircuit.initTape_eq, show ¬ k < 1 by omega, show ¬ k < 2 by omega]
  rw [runOps_append, runOps_append, List.length_append, List.length_map]
  rw [show (1 + 1 : ℕ) = 2 from rfl,
    show 2 + (([RealOp.const τ, RealOp.div 0 2]).length + cF.steps.length) =
      4 + cF.steps.length by simp; omega,
    show 2 + ([RealOp.const τ, RealOp.div 0 2]).length = 4 by simp]
  set W₁ := runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2]
  set W₂ := runOps 4 W₁ (cF.steps.map (RealOp.remap (unaryRemap 4 3)))
  set wZero := 4 + cF.steps.length
  set wF := if cF.outputs 0 < 1 + cF.steps.length then
    unaryRemap 4 3 (cF.outputs 0) else wZero
  have htot : cF.totalIn = 1 := by simp [RealCircuit.totalIn_eq, haarWireCount_nil]
  have hF := runOps_unaryCircuit cF 4 3 (by omega) W₁ hzero
  have hF_eq : runOps wZero W₂ [RealOp.const 0] wF = f (x / τ) := by
    simpa only [W₂, wZero, wF, htot, h12, hf] using hF
  have hW₂_1 : W₂ 1 = rng.2.1 0 := by
    dsimp only [W₂]
    rw [runOps_lt (by omega), h12_1]
  have hF_lt : wF ≤ wZero := by
    simp only [wF, unaryRemap, wZero]
    split_ifs <;> omega
  let W3a : ℕ → ℝ := fun k ↦ if k = wZero then 0 else W₂ k
  let W3b : ℕ → ℝ := fun k ↦ if k = wZero + 1 then 2 else W3a k
  let W3c : ℕ → ℝ := fun k ↦ if k = wZero + 2 then W3b (wZero + 1) * W3b 1 else W3b k
  have hstep : runOps wZero W₂
      [RealOp.const 0, RealOp.const 2, RealOp.mul (wZero + 1) 1, RealOp.add wF (wZero + 2)]
      (wZero + 3) = W3c wF + W3c (wZero + 2) := by
    rw [runOps_cons]; change runOps (wZero + 1) W3a _ (wZero + 3) = _
    rw [runOps_cons]; change runOps (wZero + 2) W3b _ (wZero + 3) = _
    rw [runOps_cons]; change runOps (wZero + 3) W3c _ (wZero + 3) = _
    rw [runOps_cons, runOps_nil]
    simp only [RealOp.eval_add, ↓reduceIte]
  rw [hstep]
  have hW3b_1 : W3b 1 = rng.2.1 0 := by
    simp only [W3b, W3a, show (1 : ℕ) ≠ wZero + 1 by omega, show (1 : ℕ) ≠ wZero by omega,
      ↓reduceIte, hW₂_1]
  have hW3c_2 : W3c (wZero + 2) = 2 * rng.2.1 0 := by simp [W3c, W3b, hW3b_1]
  have hW3c_F : W3c wF = runOps wZero W₂ [RealOp.const 0] wF := by
    simp [W3c, W3b, W3a, show wF ≠ wZero + 2 by omega, show wF ≠ wZero + 1 by omega,
      runOps_cons, runOps_nil]
  rw [hW3c_F, hW3c_2, hF_eq]

/-- Proposal-density circuit computing `nonlinearProposalDensity f τ y x`. -/
def nonlinearProposalDensityCircuit (cF : RealCircuit 1 0 0 [] 1) (τ : ℝ) :
    RealCircuit 2 0 0 [] 1 :=
  let ρ := unaryRemap 4 3
  let wZero := 4 + cF.steps.length
  let wF := if cF.outputs 0 < cF.totalIn + cF.steps.length then ρ (cF.outputs 0) else wZero
  { steps := [RealOp.const τ, RealOp.div 0 2] ++ cF.steps.map (RealOp.remap ρ) ++
      [RealOp.const 0,
       RealOp.sub 1 wF,                                   -- wZero + 1 = y - f(x/τ)
       RealOp.mul (wZero + 1) (wZero + 1),                -- wZero + 2 = d^2
       RealOp.const 8,                                    -- wZero + 3 = 8
       RealOp.div (wZero + 2) (wZero + 3),                -- wZero + 4 = d^2 / 8
       RealOp.neg (wZero + 4),                            -- wZero + 5 = -(d^2 / 8)
       RealOp.exp (wZero + 5),                            -- wZero + 6 = exp(-(d^2 / 8))
       RealOp.const ((2 * Real.sqrt (2 * Real.pi))⁻¹),    -- wZero + 7 = (2√(2π))⁻¹
       RealOp.mul (wZero + 7) (wZero + 6)]                -- wZero + 8 = density
    outputs := fun _ ↦ wZero + 8 }

theorem cost_nonlinearProposalDensityCircuit (cF : RealCircuit 1 0 0 [] 1) (τ : ℝ) :
    (nonlinearProposalDensityCircuit cF τ).cost = cF.cost + 11 := by
  simp only [RealCircuit.cost_eq, nonlinearProposalDensityCircuit, List.length_append,
    List.length_map,
    List.length_cons, List.length_nil, haarCost_nil]
  omega

private lemma runOps_propDensityOps (wZero wF : ℕ) (W : ℕ → ℝ) (h1 : 1 < wZero) :
    runOps wZero W
      [ RealOp.const 0,
        RealOp.sub 1 wF,
        RealOp.mul (wZero + 1) (wZero + 1),
        RealOp.const 8,
        RealOp.div (wZero + 2) (wZero + 3),
        RealOp.neg (wZero + 4),
        RealOp.exp (wZero + 5),
        RealOp.const ((2 * Real.sqrt (2 * Real.pi))⁻¹),
        RealOp.mul (wZero + 7) (wZero + 6) ] (wZero + 8) =
      (2 * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((W 1 - (if wF = wZero then 0 else W wF)) ^ 2 / 8)) := by
  let W0 : ℕ → ℝ := fun k ↦ if k = wZero then 0 else W k
  let W1 : ℕ → ℝ := fun k ↦ if k = wZero + 1 then W0 1 - W0 wF else W0 k
  let W2 : ℕ → ℝ := fun k ↦ if k = wZero + 2 then W1 (wZero + 1) * W1 (wZero + 1) else W1 k
  let W3 : ℕ → ℝ := fun k ↦ if k = wZero + 3 then 8 else W2 k
  let W4 : ℕ → ℝ := fun k ↦ if k = wZero + 4 then W3 (wZero + 2) / W3 (wZero + 3) else W3 k
  let W5 : ℕ → ℝ := fun k ↦ if k = wZero + 5 then -(W4 (wZero + 4)) else W4 k
  let W6 : ℕ → ℝ := fun k ↦ if k = wZero + 6 then Real.exp (W5 (wZero + 5)) else W5 k
  let W7 : ℕ → ℝ := fun k ↦ if k = wZero + 7 then (2 * Real.sqrt (2 * Real.pi))⁻¹ else W6 k
  have hrun : runOps wZero W
      [ RealOp.const 0, RealOp.sub 1 wF, RealOp.mul (wZero + 1) (wZero + 1), RealOp.const 8,
        RealOp.div (wZero + 2) (wZero + 3), RealOp.neg (wZero + 4), RealOp.exp (wZero + 5),
        RealOp.const ((2 * Real.sqrt (2 * Real.pi))⁻¹), RealOp.mul (wZero + 7) (wZero + 6) ]
      (wZero + 8) = W7 (wZero + 7) * W7 (wZero + 6) := by
    rw [runOps_cons]; change runOps (wZero + 1) W0 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 2) W1 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 3) W2 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 4) W3 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 5) W4 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 6) W5 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 7) W6 _ (wZero + 8) = _
    rw [runOps_cons]; change runOps (wZero + 8) W7 _ (wZero + 8) = _
    rw [runOps_cons, runOps_nil]
    simp only [RealOp.eval_mul, ↓reduceIte]
  have h01 : W0 1 = W 1 := by simp [W0, show (1 : ℕ) ≠ wZero by omega]
  have h11 : W1 (wZero + 1) = W 1 - (if wF = wZero then 0 else W wF) := by
    simp [W1, h01, W0]
  have h22 : W2 (wZero + 2) = (W 1 - (if wF = wZero then 0 else W wF)) ^ 2 := by
    simp [W2, h11, sq]
  have h32 : W3 (wZero + 2) = (W 1 - (if wF = wZero then 0 else W wF)) ^ 2 := by
    simp [W3, h22]
  have h33 : W3 (wZero + 3) = 8 := by simp [W3]
  have h44 : W4 (wZero + 4) = (W 1 - (if wF = wZero then 0 else W wF)) ^ 2 / 8 := by
    simp [W4, h32, h33]
  have h55 : W5 (wZero + 5) = -((W 1 - (if wF = wZero then 0 else W wF)) ^ 2 / 8) := by
    simp [W5, h44]
  have h66 : W6 (wZero + 6) =
      Real.exp (-((W 1 - (if wF = wZero then 0 else W wF)) ^ 2 / 8)) := by
    simp [W6, h55]
  have h76 : W7 (wZero + 6) =
      Real.exp (-((W 1 - (if wF = wZero then 0 else W wF)) ^ 2 / 8)) := by
    simp [W7, h66]
  have h77 : W7 (wZero + 7) = (2 * Real.sqrt (2 * Real.pi))⁻¹ := by simp [W7]
  rw [hrun, h77, h76]

theorem evalDet2_nonlinearProposalDensityCircuit (cF : RealCircuit 1 0 0 [] 1)
    {f : ℝ → ℝ} (hf : ∀ t, cF.evalDet1 t = f t) (τ x y : ℝ) :
    (nonlinearProposalDensityCircuit cF τ).evalDet2 x y = nonlinearProposalDensity f τ y x := by
  rw [nonlinearProposalDensity_eq]
  simp only [RealCircuit.evalDet2_eq, RealCircuit.evalDet_eq, nonlinearProposalDensityCircuit,
    RealCircuit.totalIn_eq, haarWireCount_nil, add_zero]
  set W₀ := RealCircuit.initTape (fun i : Fin 2 ↦ if i.1 = 0 then x else y)
    (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (fun i ↦ Fin.elim0 i : HaarTape [])
  have h12 : runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2] 3 = x / τ := by
    simp [runOps_cons, runOps_nil, W₀, RealCircuit.initTape_eq]
  have h12_1 : runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2] 1 = y := by
    simp [runOps_cons, runOps_nil, W₀, RealCircuit.initTape_eq]
  have hzero : ∀ k, 4 ≤ k → runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2] k = 0 := fun k hk ↦ by
    rw [runOps_eq_zero_of_ge (by simp; omega)]
    simp [W₀, RealCircuit.initTape_eq, show ¬ k < 2 by omega]
  rw [runOps_append, runOps_append, List.length_append, List.length_map,
    show 2 + (([RealOp.const τ, RealOp.div 0 2]).length + cF.steps.length) =
      4 + cF.steps.length by simp; omega,
    show 2 + ([RealOp.const τ, RealOp.div 0 2]).length = 4 by simp]
  set W₁ := runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2]
  set W₂ := runOps 4 W₁ (cF.steps.map (RealOp.remap (unaryRemap 4 3)))
  set wZero := 4 + cF.steps.length
  set wF := if cF.outputs 0 < 1 + cF.steps.length then
    unaryRemap 4 3 (cF.outputs 0) else wZero
  have htot : cF.totalIn = 1 := by simp [RealCircuit.totalIn_eq, haarWireCount_nil]
  have hF_eq : runOps wZero W₂ [RealOp.const 0] wF = f (x / τ) := by
    simpa only [W₂, wZero, wF, htot, h12, hf] using runOps_unaryCircuit cF 4 3 (by omega) W₁ hzero
  have hW₂_1 : W₂ 1 = y := by dsimp only [W₂]; rw [runOps_lt (by omega), h12_1]
  rw [runOps_propDensityOps wZero wF W₂ (by omega), hW₂_1]
  have hwf_read : (if wF = wZero then 0 else W₂ wF) = runOps wZero W₂ [RealOp.const 0] wF := by
    simp [runOps_cons, runOps_nil]
  rw [hwf_read, hF_eq]

/-! ### Three-term Hermite recurrence and Bell polynomial DP circuits -/

private lemma derivative_hermite_eq (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_natCast_mul,
    Polynomial.coeff_hermite, Polynomial.coeff_hermite]
  by_cases he : Even (n + k)
  · have he2 : Even (n + 1 + (k + 1)) := by
      have : n + 1 + (k + 1) = n + k + 2 := by omega
      rw [this]; exact he.add even_two
    rw [ite_eq_left he, ite_eq_left he2]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
    have hch : (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq n k
    have hchZ : ((n + 1 : ℕ) : ℤ) * (Nat.choose n k : ℤ) =
        (Nat.choose (n + 1) (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hch
    push_cast at hchZ ⊢
    linear_combination -(((-1 : ℤ) ^ ((n - k) / 2) * ((n - k - 1)‼ : ℤ)) * hchZ)
  · have ho2 : ¬ Even (n + 1 + (k + 1)) := by
      intro h
      apply he
      have : n + 1 + (k + 1) = n + k + 2 := by omega
      rw [this, Nat.even_add] at h
      exact h.mpr even_two
    simp [he, ho2]

private lemma aeval_hermite_add_two (z : ℝ) (n : ℕ) :
    Polynomial.aeval z (Polynomial.hermite (n + 2)) =
      z * Polynomial.aeval z (Polynomial.hermite (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * Polynomial.aeval z (Polynomial.hermite n) := by
  rw [show n + 2 = (n + 1) + 1 by rfl, Polynomial.hermite_succ, derivative_hermite_eq]
  simp

/-- Emit gates evaluating `Polynomial.aeval z (Polynomial.hermite k)` for `0 ≤ k ≤ K`. -/
def emitHermite (off wZ : ℕ) : (K : ℕ) → List RealOp × (ℕ → ℕ)
  | 0 => ([RealOp.const 1], fun _ ↦ off)
  | 1 => ([RealOp.const 1], fun k ↦ if k = 0 then off else wZ)
  | K + 2 =>
    let prev := emitHermite off wZ (K + 1)
    let cur := off + prev.1.length
    (prev.1 ++ [RealOp.const ((K + 1 : ℕ) : ℝ),
                RealOp.mul wZ (prev.2 (K + 1)),
                RealOp.mul cur (prev.2 K),
                RealOp.sub (cur + 1) (cur + 2)],
     fun k ↦ if k = K + 2 then cur + 3 else prev.2 k)

theorem emitHermite_spec (off wZ : ℕ) (hwZ : wZ < off) (tape : ℕ → ℝ) :
    ∀ K : ℕ,
      (emitHermite off wZ K).1.length ≤ 4 * K + 1 ∧
      (∀ k ≤ K, (emitHermite off wZ K).2 k < off + (emitHermite off wZ K).1.length) ∧
      (∀ k ≤ K, runOps off tape (emitHermite off wZ K).1 ((emitHermite off wZ K).2 k) =
        Polynomial.aeval (tape wZ) (Polynomial.hermite k))
  | 0 => by
    refine ⟨by simp [emitHermite], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp [emitHermite]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [emitHermite]
  | 1 => by
    refine ⟨by simp [emitHermite], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only [emitHermite]
      split_ifs
      · simp
      · exact Nat.lt_succ_of_lt hwZ
    · dsimp only [emitHermite]
      by_cases hk0 : k = 0
      · subst hk0; simp []
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [ite_eq_right hk0, runOps_cons, runOps_nil, ite_eq_right hwZ.ne, Polynomial.hermite_one,
          Polynomial.aeval_X]
  | K + 2 => by
    obtain ⟨ihLen, ihLt, ihVal⟩ := emitHermite_spec off wZ hwZ tape (K + 1)
    let prev := emitHermite off wZ (K + 1)
    let cur := off + prev.1.length
    refine ⟨by simp only [emitHermite, List.length_append, List.length_cons,
      List.length_nil]; omega,
      fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only [emitHermite]
      split_ifs with hk2
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hk1 : k ≤ K + 1 := by omega
        have h := ihLt k hk1
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · dsimp only [emitHermite]
      rw [runOps_append]
      let W := runOps off tape prev.1
      have hW_lt : ∀ j < cur, runOps cur W [RealOp.const ((K + 1 : ℕ) : ℝ),
          RealOp.mul wZ (prev.2 (K + 1)), RealOp.mul cur (prev.2 K),
          RealOp.sub (cur + 1) (cur + 2)] j = W j := fun j hj ↦ runOps_lt hj
      split_ifs with hk2
      · subst hk2
        have h1 : prev.2 (K + 1) < cur := ihLt (K + 1) le_rfl
        have h0 : prev.2 K < cur := ihLt K (by omega)
        have hZ : W wZ = tape wZ := runOps_lt hwZ
        let W0 : ℕ → ℝ := fun j ↦ if j = cur then ((K + 1 : ℕ) : ℝ) else W j
        let W1 : ℕ → ℝ := fun j ↦ if j = cur + 1 then W0 wZ * W0 (prev.2 (K + 1)) else W0 j
        let W2 : ℕ → ℝ := fun j ↦ if j = cur + 2 then W1 cur * W1 (prev.2 K) else W1 j
        have hrun : runOps cur W [RealOp.const ((K + 1 : ℕ) : ℝ),
            RealOp.mul wZ (prev.2 (K + 1)), RealOp.mul cur (prev.2 K),
            RealOp.sub (cur + 1) (cur + 2)] (cur + 3) = W2 (cur + 1) - W2 (cur + 2) := by
          rw [runOps_cons]; change runOps (cur + 1) W0 _ (cur + 3) = _
          rw [runOps_cons]; change runOps (cur + 2) W1 _ (cur + 3) = _
          rw [runOps_cons]; change runOps (cur + 3) W2 _ (cur + 3) = _
          rw [runOps_cons, runOps_nil]; simp only [RealOp.eval_sub, ↓reduceIte]
        have hW0_Z : W0 wZ = tape wZ := by simp [W0, show wZ ≠ cur by omega, hZ]
        have hW0_1 : W0 (prev.2 (K + 1)) =
            Polynomial.aeval (tape wZ) (Polynomial.hermite (K + 1)) := by
          rw [show W0 (prev.2 (K + 1)) = W (prev.2 (K + 1)) by simp [W0, h1.ne]]
          exact ihVal (K + 1) le_rfl
        have hW2_1 : W2 (cur + 1) =
            tape wZ * Polynomial.aeval (tape wZ) (Polynomial.hermite (K + 1)) := by
          simp [W2, W1, hW0_Z, hW0_1]
        have hW1_c : W1 cur = ((K + 1 : ℕ) : ℝ) := by simp [W1, W0]
        have hW1_0 : W1 (prev.2 K) = Polynomial.aeval (tape wZ) (Polynomial.hermite K) := by
          rw [show W1 (prev.2 K) = W (prev.2 K) by
            simp [W1, W0, show prev.2 K ≠ cur + 1 by omega, h0.ne]]
          exact ihVal K (by omega)
        have hW2_2 : W2 (cur + 2) =
            ((K + 1 : ℕ) : ℝ) * Polynomial.aeval (tape wZ) (Polynomial.hermite K) := by
          simp [W2, hW1_c, hW1_0]
        change runOps cur W [RealOp.const ((K + 1 : ℕ) : ℝ),
            RealOp.mul wZ (prev.2 (K + 1)), RealOp.mul cur (prev.2 K),
            RealOp.sub (cur + 1) (cur + 2)] (cur + 3) = _
        rw [hrun, hW2_1, hW2_2, aeval_hermite_add_two]
      · have hk1 : k ≤ K + 1 := by omega
        change runOps cur W _ (prev.2 k) = _
        rw [hW_lt _ (ihLt k hk1)]
        exact ihVal k hk1

/-- Emit one cell `ordBellPoly (m + 1) (k + 1) b` given wires `wB` and previous column `wPrev`. -/
private def emitBellCell (off : ℕ) (wB wPrev : ℕ → ℕ) (m : ℕ) : List RealOp × ℕ :=
  let muls := List.ofFn fun r : Fin (m + 1) ↦ RealOp.mul (wB (r.1 + 1)) (wPrev (m - r.1))
  let ws := List.ofFn fun r : Fin (m + 1) ↦ off + r.1
  let s := emitSum (off + (m + 1)) ws
  (muls ++ s.1, s.2)

private lemma emitBellCell_spec (off : ℕ) (wB wPrev : ℕ → ℕ) (m k : ℕ) (tape : ℕ → ℝ)
    (b : ℕ → ℝ) (hB : ∀ j, 1 ≤ j → j ≤ m + 1 → wB j < off ∧ tape (wB j) = b j)
    (hPrev : ∀ r ≤ m, wPrev r < off ∧ tape (wPrev r) = ordBellPoly r k b) :
    (emitBellCell off wB wPrev m).1.length ≤ 2 * (m + 1) + 1 ∧
    (emitBellCell off wB wPrev m).2 < off + (emitBellCell off wB wPrev m).1.length ∧
    runOps off tape (emitBellCell off wB wPrev m).1 (emitBellCell off wB wPrev m).2 =
      ordBellPoly (m + 1) (k + 1) b := by
  let muls := List.ofFn fun r : Fin (m + 1) ↦ RealOp.mul (wB (r.1 + 1)) (wPrev (m - r.1))
  let ws := List.ofFn fun r : Fin (m + 1) ↦ off + r.1
  let W₁ := runOps off tape muls
  have hmuls : ∀ (t : ℕ) (ht : t ≤ m + 1),
      (∀ r : Fin (m + 1), r.1 < t →
        runOps off tape (muls.take t) (off + r.1) = b (r.1 + 1) * ordBellPoly (m - r.1) k b) ∧
      (∀ j < off, runOps off tape (muls.take t) j = tape j) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ hr ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ihR, ihLt⟩ := ih (by omega)
      have hlen : (muls.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp [muls]; omega)]
      have htake : muls.take (t + 1) = muls.take t ++ [muls[t]'(by simp [muls]; omega)] :=
        List.take_succ_eq_append_getElem (by simp [muls]; omega)
      have hstep : ∀ j, runOps off tape (muls.take (t + 1)) j =
          if j = off + t then (muls[t]'(by simp [muls]; omega)).eval (runOps off tape (muls.take t))
          else runOps off tape (muls.take t) j := fun j ↦ by
        rw [htake, runOps_append, hlen, runOps_cons, runOps_nil]
      refine ⟨fun r hr ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hstep]
        by_cases hrt : r.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [muls, List.getElem_ofFn, RealOp.eval_mul]
          rw [ihLt _ (hB (t + 1) (by omega) (by omega)).1,
            ihLt _ (hPrev (m - t) (by omega)).1,
            (hB (t + 1) (by omega) (by omega)).2, (hPrev (m - t) (by omega)).2, hrt]
        · rw [ite_eq_right (by omega)]; exact ihR r (by omega)
      · rw [hstep, ite_eq_right (by omega)]; exact ihLt j hj
  have hW₁_val : ∀ r : Fin (m + 1), W₁ (off + r.1) = b (r.1 + 1) * ordBellPoly (m - r.1) k b := by
    intro r
    have h := (hmuls (m + 1) le_rfl).1 r r.2
    rwa [List.take_of_length_le (by simp [muls])] at h
  have hws_lt : ∀ x ∈ ws, x < off + (m + 1) := by
    intro x hx
    simp only [ws, List.mem_ofFn] at hx
    rcases hx with ⟨r, rfl⟩
    omega
  have hS := emitSum_spec (off + (m + 1)) ws W₁ hws_lt
  refine ⟨?_, ?_, ?_⟩
  · simp only [emitBellCell, List.length_append, List.length_ofFn]
    have hS1 := hS.1
    have hlen_ws : ws.length = m + 1 := by simp [ws]
    dsimp only [ws] at hS1 hlen_ws
    omega
  · simp only [emitBellCell, List.length_append, List.length_ofFn]
    have hS2 := hS.2.1
    dsimp only [ws] at hS2
    omega
  · dsimp only [emitBellCell]
    rw [runOps_append, show muls.length = m + 1 by simp [muls], hS.2.2]
    rw [ordBellPoly_succ_succ]
    have hmap : ws.map W₁ = List.ofFn fun r : Fin (m + 1) ↦
        b (r.1 + 1) * ordBellPoly (m - r.1) k b := by
      simp only [ws, List.map_ofFn]
      congr 1; funext r; exact hW₁_val r
    rw [hmap, List.sum_ofFn]
    refine Finset.sum_bij (fun r : Fin (m + 1) ↦ fun _ ↦ r.1 + 1)
      (fun r _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ by
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hj2 := (Finset.mem_Icc.mp hj).2
        exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
      (fun r _ ↦ by congr 2; omega)

/-- Emit one column `ordBellPoly m (k + 1) b` for `0 ≤ m ≤ K`. -/
private def emitBellCol (off wZero : ℕ) (wB wPrev : ℕ → ℕ) : (R : ℕ) → List RealOp × (ℕ → ℕ)
  | 0 => ([], fun _ ↦ wZero)
  | R + 1 =>
    let prev := emitBellCol off wZero wB wPrev R
    let cur := off + prev.1.length
    let cell := emitBellCell cur wB wPrev R
    (prev.1 ++ cell.1, fun m ↦ if m = R + 1 then cell.2 else prev.2 m)

private lemma emitBellCol_spec (off wZero : ℕ) (hwZ : wZero < off) (wB wPrev : ℕ → ℕ)
    (K : ℕ) (tape : ℕ → ℝ) (b : ℕ → ℝ) (k : ℕ)
    (hZero : tape wZero = 0)
    (hB : ∀ j, 1 ≤ j → j ≤ K → wB j < off ∧ tape (wB j) = b j)
    (hPrev : ∀ r ≤ K, wPrev r < off ∧ tape (wPrev r) = ordBellPoly r k b) :
    ∀ R ≤ K,
      (emitBellCol off wZero wB wPrev R).1.length ≤ R * (2 * K + 1) ∧
      (∀ m ≤ R, (emitBellCol off wZero wB wPrev R).2 m <
        off + (emitBellCol off wZero wB wPrev R).1.length) ∧
      (∀ m ≤ R, runOps off tape (emitBellCol off wZero wB wPrev R).1
        ((emitBellCol off wZero wB wPrev R).2 m) = ordBellPoly m (k + 1) b)
  | 0, _ => by
    refine ⟨by simp [emitBellCol], fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · simp [emitBellCol, hwZ]
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [emitBellCol, hZero, ordBellPoly_zero_succ]
  | R + 1, hR => by
    obtain ⟨ihLen, ihLt, ihVal⟩ := emitBellCol_spec off wZero hwZ wB wPrev K tape b k hZero hB hPrev
      R (by omega)
    let prev := emitBellCol off wZero wB wPrev R
    let cur := off + prev.1.length
    let W₁ := runOps off tape prev.1
    have hcell := emitBellCell_spec cur wB wPrev R k W₁ b
      (fun j hj1 hj2 ↦ ⟨lt_of_lt_of_le (hB j hj1 (by omega)).1 (by omega),
        (runOps_lt (hB j hj1 (by omega)).1).trans (hB j hj1 (by omega)).2⟩)
      (fun r hr ↦ ⟨lt_of_lt_of_le (hPrev r (by omega)).1 (by omega),
        (runOps_lt (hPrev r (by omega)).1).trans (hPrev r (by omega)).2⟩)
    refine ⟨?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [emitBellCol, List.length_append]
      have h1 := hcell.1; dsimp only [cur, prev] at h1; nlinarith
    · dsimp only [emitBellCol]
      split_ifs with hmR
      · simp only [List.length_append]; have h2 := hcell.2.1; dsimp only [cur, prev] at h2; omega
      · simp only [List.length_append]; have := ihLt m (by omega); omega
    · dsimp only [emitBellCol]
      rw [runOps_append]
      split_ifs with hmR
      · subst hmR; exact hcell.2.2
      · rw [runOps_lt (ihLt m (by omega))]; exact ihVal m (by omega)

/-- Emit the entire `(K + 1) × (K + 1)` DP table of `ordBellPoly m k b` for `0 ≤ m, k ≤ K`. -/
def emitOrdBell (off : ℕ) (wB : ℕ → ℕ) (K : ℕ) : (C : ℕ) → List RealOp × (ℕ → ℕ → ℕ)
  | 0 => ([RealOp.const 1, RealOp.const 0], fun m _ ↦ if m = 0 then off else off + 1)
  | C + 1 =>
    let prev := emitOrdBell off wB K C
    let cur := off + prev.1.length
    let col := emitBellCol cur (off + 1) wB (fun m ↦ prev.2 m C) K
    (prev.1 ++ col.1, fun m k ↦ if k = C + 1 then col.2 m else prev.2 m k)

theorem emitOrdBell_spec (off : ℕ) (wB : ℕ → ℕ) (K : ℕ) (tape : ℕ → ℝ) (b : ℕ → ℝ)
    (hB : ∀ j, 1 ≤ j → j ≤ K → wB j < off ∧ tape (wB j) = b j) :
    ∀ C ≤ K,
      (emitOrdBell off wB K C).1.length ≤ 2 + C * K * (2 * K + 1) ∧
      (∀ m ≤ K, ∀ k ≤ C, (emitOrdBell off wB K C).2 m k <
        off + (emitOrdBell off wB K C).1.length) ∧
      (∀ m ≤ K, ∀ k ≤ C, runOps off tape (emitOrdBell off wB K C).1
        ((emitOrdBell off wB K C).2 m k) = ordBellPoly m k b)
  | 0, _ => by
    refine ⟨by simp [emitOrdBell], fun m _ k hk ↦ ?_, fun m _ k hk ↦ ?_⟩
    · dsimp only [emitOrdBell]; split_ifs <;> simp
    · have hk0 : k = 0 := by omega
      subst hk0
      dsimp only [emitOrdBell]
      by_cases hm : m = 0
      · subst hm; simp
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simp [ordBellPoly_succ_zero]
  | C + 1, hC => by
    obtain ⟨ihLen, ihLt, ihVal⟩ := emitOrdBell_spec off wB K tape b hB C (by omega)
    let prev := emitOrdBell off wB K C
    let cur := off + prev.1.length
    let W₁ := runOps off tape prev.1
    have hprev_len_ge2 : 2 ≤ prev.1.length := by
      cases C with
      | zero => simp [prev, emitOrdBell]
      | succ C' =>
        have : ∀ D, 2 ≤ (emitOrdBell off wB K D).1.length := fun D ↦ by
          induction D with
          | zero => simp [emitOrdBell]
          | succ D ih => simp only [emitOrdBell, List.length_append]; omega
        exact this (C' + 1)
    have hW₁_zero : W₁ (off + 1) = 0 := by
      have := ihVal 1 (by omega) 0 (by omega)
      -- Instead evaluate directly using `emitOrdBell` base:
      have h0 : ∀ D, runOps off tape (emitOrdBell off wB K D).1 (off + 1) = 0 := fun D ↦ by
        induction D with
        | zero => simp [emitOrdBell]
        | succ D ih =>
          rw [emitOrdBell, runOps_append, runOps_lt (by
            have : ∀ E, 2 ≤ (emitOrdBell off wB K E).1.length := fun E ↦ by
              induction E with
              | zero => simp [emitOrdBell]
              | succ E ihE => simp only [emitOrdBell, List.length_append]; omega
            have := this D; omega), ih]
      exact h0 C
    have hcol := emitBellCol_spec cur (off + 1) (by omega) wB (fun m ↦ prev.2 m C) K W₁ b C
      hW₁_zero
      (fun j hj1 hj2 ↦ ⟨lt_of_lt_of_le (hB j hj1 hj2).1 (by omega),
        (runOps_lt (hB j hj1 hj2).1).trans (hB j hj1 hj2).2⟩)
      (fun r hr ↦ ⟨ihLt r hr C le_rfl, ihVal r hr C le_rfl⟩) K le_rfl
    refine ⟨?_, fun m hm k hk ↦ ?_, fun m hm k hk ↦ ?_⟩
    · simp only [emitOrdBell, List.length_append]
      have h1 := hcol.1; nlinarith
    · dsimp only [emitOrdBell]
      split_ifs with hkC
      · simp only [List.length_append]
        have h2 := hcol.2.1 m hm; dsimp only [cur, prev] at h2; omega
      · simp only [List.length_append]; have := ihLt m hm k (by omega); omega
    · dsimp only [emitOrdBell]
      rw [runOps_append]
      split_ifs with hkC
      · subst hkC; exact hcol.2.2 m hm
      · rw [runOps_lt (ihLt m hm k (by omega))]; exact ihVal m hm k (by omega)

/-- Deterministic circuit evaluating `truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x`
given derivative-evaluation circuits `cFDerivs j` for `j = 0, ..., 2 * N`. -/
private def emitDerivs {K : ℕ} (cFDerivs : Fin (K + 1) → RealCircuit 1 0 0 [] 1) :
    (m : ℕ) → (m ≤ K + 1) → List RealOp × (ℕ → ℕ)
  | 0, _ => ([], fun _ ↦ 0)
  | m + 1, hm =>
    let prev := emitDerivs cFDerivs m (by omega)
    let cur := 4 + prev.1.length
    let cj := cFDerivs ⟨m, hm⟩
    let ρ := unaryRemap cur 3
    let wZero := cur + cj.steps.length
    let wRes := if cj.outputs 0 < cj.totalIn + cj.steps.length then ρ (cj.outputs 0) else wZero
    (prev.1 ++ cj.steps.map (RealOp.remap ρ) ++ [RealOp.const 0],
     fun j ↦ if j = m then wRes else prev.2 j)

private lemma emitDerivs_spec {K : ℕ} (cFDerivs : Fin (K + 1) → RealCircuit 1 0 0 [] 1)
    (tape : ℕ → ℝ) (hzero : ∀ k, 4 ≤ k → tape k = 0) :
    ∀ (m : ℕ) (hm : m ≤ K + 1),
      (emitDerivs cFDerivs m hm).1.length =
        ∑ r : Fin m, ((cFDerivs ⟨r.1, by omega⟩).steps.length + 1) ∧
      (∀ j, (hj : j < m) →
        (emitDerivs cFDerivs m hm).2 j < 4 + (emitDerivs cFDerivs m hm).1.length) ∧
      (∀ j, (hj : j < m) →
        runOps 4 tape (emitDerivs cFDerivs m hm).1 ((emitDerivs cFDerivs m hm).2 j) =
          (cFDerivs ⟨j, by omega⟩).evalDet1 (tape 3))
  | 0, _ => by
    refine ⟨by simp [emitDerivs], fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | m + 1, hm => by
    obtain ⟨ihLen, ihLt, ihVal⟩ := emitDerivs_spec cFDerivs tape hzero m (by omega)
    let prev := emitDerivs cFDerivs m (by omega)
    let cur := 4 + prev.1.length
    let cj := cFDerivs ⟨m, hm⟩
    let W₁ := runOps 4 tape prev.1
    have hW₁_3 : W₁ 3 = tape 3 := runOps_lt (by omega)
    have hW₁_zero : ∀ k, cur ≤ k → W₁ k = 0 := fun k hk ↦ by
      dsimp only [W₁]
      rw [runOps_eq_zero_of_ge (by omega)]; exact hzero k (by omega)
    have hcj := runOps_unaryCircuit cj cur 3 (by omega) W₁ hW₁_zero
    refine ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [emitDerivs, List.length_append, List.length_map, List.length_singleton, ihLen,
        Fin.sum_univ_castSucc]; dsimp; omega
    · dsimp only [emitDerivs]
      simp only [List.length_append, List.length_map, List.length_singleton]
      by_cases hjm : j = m
      · simp only [hjm, ↓reduceIte, unaryRemap, RealCircuit.totalIn_eq, haarWireCount_nil, add_zero]
        split_ifs <;> omega
      · simp only [hjm, ↓reduceIte]
        have := ihLt j (by omega); omega
    · dsimp only [emitDerivs]
      rw [runOps_append, runOps_append, List.length_append, List.length_map, ← Nat.add_assoc]
      by_cases hjm : j = m
      · subst hjm
        simp only [↓reduceIte]
        simpa only [cur, cj, W₁, prev, hW₁_3] using hcj
      · simp only [hjm, ↓reduceIte]
        have hlt := ihLt j (by omega)
        have hlt2 : prev.2 j < 4 + prev.1.length + cj.steps.length := by
          dsimp only [prev]; omega
        dsimp only [prev, cj] at hlt2
        rw [runOps_lt hlt2, runOps_lt hlt]
        exact ihVal j (by omega)

/-- Emit one signed-kernel summand `(-1)^r / (2r)‼ * D_{2r}` starting at `off`. -/
private def emitSignedTerm (wHerm : ℕ → ℕ) (wBell : ℕ → ℕ → ℕ) (wGauss : ℕ) (off r : ℕ) :
    List RealOp × ℕ :=
  let cPre : ℝ := (-1 : ℝ) ^ r / (((2 * r)‼ : ℕ) : ℝ) * ((2 * r)! : ℝ)
  let innerMuls := List.ofFn fun k : Fin (2 * r + 1) ↦
    RealOp.const ((-1 : ℝ) ^ k.1 / (k.1 ! : ℝ))
  let innerH := List.ofFn fun k : Fin (2 * r + 1) ↦
    RealOp.mul (off + k.1) (wHerm k.1)
  let innerHB := List.ofFn fun k : Fin (2 * r + 1) ↦
    RealOp.mul (off + (2 * r + 1) + k.1) (wBell (2 * r) k.1)
  let ws := List.ofFn fun k : Fin (2 * r + 1) ↦ off + 2 * (2 * r + 1) + k.1
  let sumOff := off + 3 * (2 * r + 1)
  let s := emitSum sumOff ws
  let post := sumOff + s.1.length
  (innerMuls ++ innerH ++ innerHB ++ s.1 ++
    [RealOp.const cPre, RealOp.mul post wGauss, RealOp.mul (post + 1) s.2],
   post + 2)

private lemma emitSignedTerm_spec (wHerm : ℕ → ℕ) (wBell : ℕ → ℕ → ℕ) (wGauss off r : ℕ)
    (tape : ℕ → ℝ) (z : ℝ) (b : ℕ → ℝ)
    (hG : wGauss < off)
    (hH : ∀ k ≤ 2 * r, wHerm k < off ∧ tape (wHerm k) = Polynomial.aeval z (Polynomial.hermite k))
    (hB : ∀ k ≤ 2 * r, wBell (2 * r) k < off ∧ tape (wBell (2 * r) k) = ordBellPoly (2 * r) k b) :
    (emitSignedTerm wHerm wBell wGauss off r).1.length ≤ 4 * (2 * r + 1) + 4 ∧
    (emitSignedTerm wHerm wBell wGauss off r).2 <
      off + (emitSignedTerm wHerm wBell wGauss off r).1.length ∧
    runOps off tape (emitSignedTerm wHerm wBell wGauss off r).1
      (emitSignedTerm wHerm wBell wGauss off r).2 =
      (-1 : ℝ) ^ r / (((2 * r)‼ : ℕ) : ℝ) *
        (((2 * r)! : ℝ) * tape wGauss * ∑ k ∈ Finset.range (2 * r + 1),
          ((-1 : ℝ) ^ k * Polynomial.aeval z (Polynomial.hermite k) / (k ! : ℝ)) *
            ordBellPoly (2 * r) k b) := by
  let M := 2 * r + 1
  let ops1 := List.ofFn fun k : Fin M ↦ RealOp.const ((-1 : ℝ) ^ k.1 / (k.1 ! : ℝ))
  let ops2 := List.ofFn fun k : Fin M ↦ RealOp.mul (off + k.1) (wHerm k.1)
  let ops3 := List.ofFn fun k : Fin M ↦ RealOp.mul (off + M + k.1) (wBell (2 * r) k.1)
  let ws := List.ofFn fun k : Fin M ↦ off + 2 * M + k.1
  let W₁ := runOps off tape ops1
  let W₂ := runOps (off + M) W₁ ops2
  let W₃ := runOps (off + 2 * M) W₂ ops3
  have h1 : ∀ (t : ℕ) (ht : t ≤ M),
      (∀ k : Fin M, k.1 < t → runOps off tape (ops1.take t) (off + k.1) =
        (-1 : ℝ) ^ k.1 / (k.1 ! : ℝ)) ∧
      (∀ j < off, runOps off tape (ops1.take t) j = tape j) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht; obtain ⟨ihK, ihLt⟩ := ih (by omega)
      have hlen : (ops1.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp only [ops1, List.length_ofFn]; omega)]
      rw [List.take_succ_eq_append_getElem (by simp only [ops1, List.length_ofFn]; omega)]
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [runOps_append, hlen, runOps_cons, runOps_nil]
        by_cases hkt : k.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [ops1, List.getElem_ofFn, RealOp.eval_const, hkt]
        · rw [ite_eq_right (by omega)]; exact ihK k (by omega)
      · rw [runOps_append, hlen, runOps_cons, runOps_nil, ite_eq_right (by omega)]; exact ihLt j hj
  have hW₁_val : ∀ k : Fin M, W₁ (off + k.1) = (-1 : ℝ) ^ k.1 / (k.1 ! : ℝ) := fun k ↦ by
    have h := (h1 M le_rfl).1 k k.2
    rwa [List.take_of_length_le (by simp only [ops1, List.length_ofFn, le_rfl])] at h
  have hW₁_lt : ∀ j < off, W₁ j = tape j := fun j hj ↦ by
    have h := (h1 M le_rfl).2 j hj
    rwa [List.take_of_length_le (by simp only [ops1, List.length_ofFn, le_rfl])] at h
  have h2 : ∀ (t : ℕ) (ht : t ≤ M),
      (∀ k : Fin M, k.1 < t → runOps (off + M) W₁ (ops2.take t) (off + M + k.1) =
        (-1 : ℝ) ^ k.1 / (k.1 ! : ℝ) * Polynomial.aeval z (Polynomial.hermite k.1)) ∧
      (∀ j < off + M, runOps (off + M) W₁ (ops2.take t) j = W₁ j) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht; obtain ⟨ihK, ihLt⟩ := ih (by omega)
      have hlen : (ops2.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp only [ops2, List.length_ofFn]; omega)]
      rw [List.take_succ_eq_append_getElem (by simp only [ops2, List.length_ofFn]; omega)]
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [runOps_append, hlen, runOps_cons, runOps_nil]
        by_cases hkt : k.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [ops2, List.getElem_ofFn, RealOp.eval_mul]
          have hht := hH t (by omega)
          rw [ihLt _ (by omega), ihLt _ (by omega), hW₁_val ⟨t, ht⟩, hW₁_lt _ hht.1, hht.2, hkt]
        · rw [ite_eq_right (by omega)]; exact ihK k (by omega)
      · rw [runOps_append, hlen, runOps_cons, runOps_nil, ite_eq_right (by omega)]; exact ihLt j hj
  have hW₂_val : ∀ k : Fin M, W₂ (off + M + k.1) =
      (-1 : ℝ) ^ k.1 / (k.1 ! : ℝ) * Polynomial.aeval z (Polynomial.hermite k.1) := fun k ↦ by
    have h := (h2 M le_rfl).1 k k.2
    rwa [List.take_of_length_le (by simp only [ops2, List.length_ofFn, le_rfl])] at h
  have hW₂_lt : ∀ j < off + M, W₂ j = W₁ j := fun j hj ↦ by
    have h := (h2 M le_rfl).2 j hj
    rwa [List.take_of_length_le (by simp only [ops2, List.length_ofFn, le_rfl])] at h
  have h3 : ∀ (t : ℕ) (ht : t ≤ M),
      (∀ k : Fin M, k.1 < t → runOps (off + 2 * M) W₂ (ops3.take t) (off + 2 * M + k.1) =
        ((-1 : ℝ) ^ k.1 * Polynomial.aeval z (Polynomial.hermite k.1) / (k.1 ! : ℝ)) *
          ordBellPoly (2 * r) k.1 b) ∧
      (∀ j < off + 2 * M, runOps (off + 2 * M) W₂ (ops3.take t) j = W₂ j) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht; obtain ⟨ihK, ihLt⟩ := ih (by omega)
      have hlen : (ops3.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp only [ops3, List.length_ofFn]; omega)]
      rw [List.take_succ_eq_append_getElem (by simp only [ops3, List.length_ofFn]; omega)]
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [runOps_append, hlen, runOps_cons, runOps_nil]
        by_cases hkt : k.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [ops3, List.getElem_ofFn, RealOp.eval_mul]
          have hbt := hB t (by omega)
          rw [ihLt _ (by omega), ihLt _ (by omega), hW₂_val ⟨t, ht⟩, hW₂_lt _ (by omega),
            hW₁_lt _ hbt.1, hbt.2, hkt]
          ring
        · rw [ite_eq_right (by omega)]; exact ihK k (by omega)
      · rw [runOps_append, hlen, runOps_cons, runOps_nil, ite_eq_right (by omega)]; exact ihLt j hj
  have hW₃_val : ∀ k : Fin M, W₃ (off + 2 * M + k.1) =
      ((-1 : ℝ) ^ k.1 * Polynomial.aeval z (Polynomial.hermite k.1) / (k.1 ! : ℝ)) *
        ordBellPoly (2 * r) k.1 b := fun k ↦ by
    have h := (h3 M le_rfl).1 k k.2
    rwa [List.take_of_length_le (by simp only [ops3, List.length_ofFn, le_rfl])] at h
  have hW₃_lt : ∀ j < off + 2 * M, W₃ j = W₂ j := fun j hj ↦ by
    have h := (h3 M le_rfl).2 j hj
    rwa [List.take_of_length_le (by simp only [ops3, List.length_ofFn, le_rfl])] at h
  have hS := emitSum_spec (off + 3 * M) ws W₃ (by
    intro x hx; simp only [ws, List.mem_ofFn] at hx; rcases hx with ⟨k, rfl⟩; omega)
  let s := emitSum (off + 3 * M) ws
  let post := off + 3 * M + s.1.length
  refine ⟨?_, ?_, ?_⟩
  · simp only [emitSignedTerm, List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil]
    have hs1 := hS.1
    have hws_len : ws.length = M := by simp only [ws, List.length_ofFn]
    dsimp only [ws, M] at hs1 hws_len ⊢
    omega
  · simp only [emitSignedTerm, List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil]
    have hs2 := hS.2.1
    dsimp only [ws, M] at hs2 ⊢
    omega
  · dsimp only [emitSignedTerm]
    rw [runOps_append, runOps_append, runOps_append, runOps_append]
    simp only [List.length_append, List.length_ofFn]
    rw [show off + (2 * r + 1 + (2 * r + 1) + (2 * r + 1) +
          (emitSum (off + 3 * (2 * r + 1)) (List.ofFn fun k : Fin (2 * r + 1) ↦
            off + 2 * (2 * r + 1) + k.1)).1.length) = post by dsimp [post, s, ws, M]; omega,
      show off + (2 * r + 1 + (2 * r + 1) + (2 * r + 1)) = off + 3 * (2 * r + 1) by omega,
      show off + (2 * r + 1 + (2 * r + 1)) = off + 2 * (2 * r + 1) by omega]
    let cPre : ℝ := (-1 : ℝ) ^ r / (((2 * r)‼ : ℕ) : ℝ) * ((2 * r)! : ℝ)
    let W4 := runOps (off + 3 * M) W₃ s.1
    let W4a : ℕ → ℝ := fun k ↦ if k = post then cPre else W4 k
    let W4b : ℕ → ℝ := fun k ↦ if k = post + 1 then W4a post * W4a wGauss else W4a k
    have hstep : runOps post W4
        [RealOp.const cPre, RealOp.mul post wGauss, RealOp.mul (post + 1) s.2] (post + 2) =
        W4b (post + 1) * W4b s.2 := by
      rw [runOps_cons]; change runOps (post + 1) W4a _ (post + 2) = _
      rw [runOps_cons]; change runOps (post + 2) W4b _ (post + 2) = _
      rw [runOps_cons, runOps_nil]; simp only [RealOp.eval_mul, ↓reduceIte]
    change runOps post W4
      [RealOp.const cPre, RealOp.mul post wGauss, RealOp.mul (post + 1) s.2] (post + 2) = _
    have hG_val : W4 wGauss = tape wGauss := by
      dsimp only [W4]
      rw [runOps_lt (by omega), hW₃_lt _ (by omega), hW₂_lt _ (by omega), hW₁_lt _ hG]
    have hs_lt : s.2 < post := hS.2.1
    have h4b_1 : W4b (post + 1) = cPre * tape wGauss := by
      simp [W4b, W4a, show wGauss ≠ post by omega, hG_val]
    have h4b_s : W4b s.2 = W4 s.2 := by
      simp [W4b, W4a, show s.2 ≠ post + 1 by omega, hs_lt.ne]
    rw [hstep, h4b_1, h4b_s, show W4 s.2 = (ws.map W₃).sum from hS.2.2]
    have hmap : ws.map W₃ = List.ofFn fun k : Fin M ↦
        ((-1 : ℝ) ^ k.1 * Polynomial.aeval z (Polynomial.hermite k.1) / (k.1 ! : ℝ)) *
          ordBellPoly (2 * r) k.1 b := by
      simp only [ws, List.map_ofFn]; congr 1; funext k; exact hW₃_val k
    rw [hmap, List.sum_ofFn,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ((-1 : ℝ) ^ k * Polynomial.aeval z (Polynomial.hermite k) / (k ! : ℝ)) *
          ordBellPoly (2 * r) k b) M]
    dsimp only [cPre, M]
    ring

/-- Emit signed-kernel summands for `r = 0 .. m - 1` starting at `off`. -/
private def emitSignedTerms (wHerm : ℕ → ℕ) (wBell : ℕ → ℕ → ℕ) (wGauss off : ℕ) :
    ℕ → List RealOp × List ℕ
  | 0 => ([], [])
  | m + 1 =>
    let prev := emitSignedTerms wHerm wBell wGauss off m
    let cur := off + prev.1.length
    let t := emitSignedTerm wHerm wBell wGauss cur m
    (prev.1 ++ t.1, prev.2 ++ [t.2])

private lemma emitSignedTerms_spec (wHerm : ℕ → ℕ) (wBell : ℕ → ℕ → ℕ) (wGauss off N : ℕ)
    (tape : ℕ → ℝ) (z : ℝ) (b : ℕ → ℝ)
    (hG : wGauss < off)
    (hH : ∀ k ≤ 2 * N, wHerm k < off ∧ tape (wHerm k) = Polynomial.aeval z (Polynomial.hermite k))
    (hB : ∀ r ≤ N, ∀ k ≤ 2 * r, wBell (2 * r) k < off ∧
      tape (wBell (2 * r) k) = ordBellPoly (2 * r) k b) :
    ∀ m ≤ N + 1,
      (emitSignedTerms wHerm wBell wGauss off m).1.length ≤ m * (4 * (2 * N + 1) + 4) ∧
      (emitSignedTerms wHerm wBell wGauss off m).2.length = m ∧
      (∀ x ∈ (emitSignedTerms wHerm wBell wGauss off m).2,
        x < off + (emitSignedTerms wHerm wBell wGauss off m).1.length) ∧
      ((emitSignedTerms wHerm wBell wGauss off m).2.map
          (runOps off tape (emitSignedTerms wHerm wBell wGauss off m).1)).sum =
        ∑ r ∈ Finset.range m,
          (-1 : ℝ) ^ r / (((2 * r)‼ : ℕ) : ℝ) *
            (((2 * r)! : ℝ) * tape wGauss * ∑ k ∈ Finset.range (2 * r + 1),
              ((-1 : ℝ) ^ k * Polynomial.aeval z (Polynomial.hermite k) / (k ! : ℝ)) *
                ordBellPoly (2 * r) k b)
  | 0, _ => by simp [emitSignedTerms]
  | m + 1, hm => by
    obtain ⟨ihLen, ihWLen, ihLt, ihSum⟩ :=
      emitSignedTerms_spec wHerm wBell wGauss off N tape z b hG hH hB m (by omega)
    let prev := emitSignedTerms wHerm wBell wGauss off m
    let cur := off + prev.1.length
    let W₁ := runOps off tape prev.1
    have ht := emitSignedTerm_spec wHerm wBell wGauss cur m W₁ z b
      (lt_of_lt_of_le hG (by omega))
      (fun k hk ↦ ⟨lt_of_lt_of_le (hH k (by omega)).1 (by omega),
        (runOps_lt (hH k (by omega)).1).trans (hH k (by omega)).2⟩)
      (fun k hk ↦ ⟨lt_of_lt_of_le (hB m (by omega) k hk).1 (by omega),
        (runOps_lt (hB m (by omega) k hk).1).trans (hB m (by omega) k hk).2⟩)
    refine ⟨?_, by simp [emitSignedTerms, ihWLen], fun x hx ↦ ?_, ?_⟩
    · simp only [emitSignedTerms, List.length_append]
      have ht1 := ht.1; dsimp only [cur, prev] at ht1; nlinarith
    · simp only [emitSignedTerms, List.mem_append, List.mem_singleton, List.length_append] at hx ⊢
      rcases hx with hx | rfl
      · have := ihLt x hx; omega
      · have h2 := ht.2.1; dsimp only [cur, prev] at h2; omega
    · simp only [emitSignedTerms, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      rw [Finset.sum_range_succ, runOps_append]
      have hmap : prev.2.map (runOps cur W₁ (emitSignedTerm wHerm wBell wGauss cur m).1) =
          prev.2.map W₁ := List.map_congr_left fun x hx ↦ runOps_lt (ihLt x hx)
      rw [hmap, ihSum, ht.2.2]
      have hG1 : W₁ wGauss = tape wGauss := runOps_lt hG
      rw [hG1]

private lemma emitSignedTerm_length_le (wHerm : ℕ → ℕ) (wBell : ℕ → ℕ → ℕ) (wGauss off r : ℕ) :
    (emitSignedTerm wHerm wBell wGauss off r).1.length ≤ 4 * (2 * r + 1) + 4 := by
  simp only [emitSignedTerm, List.length_append, List.length_ofFn, List.length_cons,
    List.length_nil]
  have hS := emitSum_length_le (off + 3 * (2 * r + 1))
    (List.ofFn fun k : Fin (2 * r + 1) ↦ off + 2 * (2 * r + 1) + k.1)
  simp only [List.length_ofFn] at hS
  omega

private lemma emitSignedTerms_length_le (wHerm : ℕ → ℕ) (wBell : ℕ → ℕ → ℕ) (wGauss off N : ℕ) :
    ∀ m ≤ N + 1,
      (emitSignedTerms wHerm wBell wGauss off m).1.length ≤ m * (4 * (2 * N + 1) + 4) ∧
      (emitSignedTerms wHerm wBell wGauss off m).2.length = m
  | 0, _ => by simp [emitSignedTerms]
  | m + 1, hm => by
    obtain ⟨ih1, ih2⟩ := emitSignedTerms_length_le wHerm wBell wGauss off N m (by omega)
    have ht := emitSignedTerm_length_le wHerm wBell wGauss
      (off + (emitSignedTerms wHerm wBell wGauss off m).1.length) m
    refine ⟨?_, by simp [emitSignedTerms, ih2]⟩
    simp only [emitSignedTerms, List.length_append]
    nlinarith

/-- Deterministic circuit evaluating `truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x`
given derivative-evaluation circuits `cFDerivs j` for `j = 0, ..., 2 * N`. -/
def nonlinearTruncKernelCircuit {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1) (τ : ℝ) :
    RealCircuit 2 0 0 [] 1 :=
  let K := 2 * N
  let initOps : List RealOp := [RealOp.const τ, RealOp.div 0 2]
  let derivs := emitDerivs cFDerivs (K + 1) le_rfl
  let offB := 4 + derivs.1.length
  let coeffOps : List RealOp :=
    (List.ofFn fun r : Fin K ↦
        RealOp.const (-(τ⁻¹ ^ (r.1 + 1) / ((r.1 + 1)! : ℝ)))) ++
    (List.ofFn fun r : Fin K ↦
        RealOp.mul (offB + r.1) (derivs.2 (r.1 + 1))) ++
    [ RealOp.sub 1 (derivs.2 0),
      RealOp.mul (offB + 2 * K) (offB + 2 * K),
      RealOp.const 2,
      RealOp.div (offB + 2 * K + 1) (offB + 2 * K + 2),
      RealOp.neg (offB + 2 * K + 3),
      RealOp.exp (offB + 2 * K + 4),
      RealOp.const ((Real.sqrt (2 * Real.pi))⁻¹),
      RealOp.mul (offB + 2 * K + 6) (offB + 2 * K + 5) ]
  let wH0 := offB + 2 * K
  let wGauss := offB + 2 * K + 7
  let wB : ℕ → ℕ := fun j ↦ offB + K + (j - 1)
  let offH := offB + 2 * K + 8
  let herm := emitHermite offH wH0 K
  let offBell := offH + herm.1.length
  let bell := emitOrdBell offBell wB K K
  let offTerms := offBell + bell.1.length
  let terms := emitSignedTerms herm.2 bell.2 wGauss offTerms (N + 1)
  let offSum := offTerms + terms.1.length
  let finalSum := emitSum offSum terms.2
  { steps := initOps ++ derivs.1 ++ coeffOps ++ herm.1 ++ bell.1 ++ terms.1 ++ finalSum.1
    outputs := fun _ ↦ finalSum.2 }

theorem cost_nonlinearTruncKernelCircuit_le {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1) (τ : ℝ) :
    (nonlinearTruncKernelCircuit cFDerivs τ).cost ≤
      (∑ j : Fin (2 * N + 1), (cFDerivs j).cost) + 32 * (N + 1) ^ 3 + 40 := by
  simp only [RealCircuit.cost_eq, nonlinearTruncKernelCircuit, haarCost_nil,
    List.length_append, List.length_ofFn, List.length_cons, List.length_nil, add_zero]
  let K := 2 * N
  have hD_eq := (emitDerivs_spec cFDerivs (fun _ ↦ 0) (fun _ _ ↦ rfl) (K + 1) le_rfl).1
  have hD : (emitDerivs cFDerivs (K + 1) le_rfl).1.length ≤
      (∑ j : Fin (K + 1), (cFDerivs j).cost) + (K + 1) := by
    rw [hD_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    gcongr with j _
    simp [RealCircuit.cost_eq]
  let offB := 4 + (emitDerivs cFDerivs (K + 1) le_rfl).1.length
  let offH := offB + 2 * K + 8
  let herm := emitHermite offH (offB + 2 * K) K
  let offBell := offH + herm.1.length
  let bell := emitOrdBell offBell (fun j ↦ offB + K + (j - 1)) K K
  let offTerms := offBell + bell.1.length
  have hH := (emitHermite_spec offH (offB + 2 * K) (by dsimp [offH]; omega) (fun _ ↦ 0) K).1
  have hB := (emitOrdBell_spec offBell (fun j ↦ offB + K + (j - 1)) K (fun _ ↦ 0) (fun _ ↦ 0)
    (fun j hj1 hj2 ↦ ⟨by dsimp [offBell, offH]; omega, rfl⟩) K le_rfl).1
  have hT := emitSignedTerms_length_le herm.2 bell.2 (offB + 2 * K + 7) offTerms N (N + 1) le_rfl
  have hS := emitSum_length_le
    (offTerms + (emitSignedTerms herm.2 bell.2 (offB + 2 * K + 7) offTerms (N + 1)).1.length)
    (emitSignedTerms herm.2 bell.2 (offB + 2 * K + 7) offTerms (N + 1)).2
  rw [hT.2] at hS
  have hT1 := hT.1
  have hD' : (emitDerivs cFDerivs (2 * N + 1) le_rfl).1.length ≤
      (∑ j : Fin (2 * N + 1), (cFDerivs j).steps.length) + (2 * N + 1) := by
    simpa [RealCircuit.cost_eq, haarCost_nil, K] using hD
  dsimp only [herm, bell, offTerms, offBell, offH, offB, K] at hH hB hT1 hS
  nlinarith [sq_nonneg N]

private lemma runOps_cOps3 (p wF0 : ℕ) (W : ℕ → ℝ) :
    let ops : List RealOp :=
      [ RealOp.sub 1 wF0, RealOp.mul p p, RealOp.const 2,
        RealOp.div (p + 1) (p + 2), RealOp.neg (p + 3),
        RealOp.exp (p + 4), RealOp.const ((Real.sqrt (2 * Real.pi))⁻¹),
        RealOp.mul (p + 6) (p + 5) ]
    runOps p W ops p = W 1 - W wF0 ∧
    runOps p W ops (p + 7) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((W 1 - W wF0) ^ 2 / 2)) := by
  intro ops
  let W0 : ℕ → ℝ := fun k ↦ if k = p then W 1 - W wF0 else W k
  let W1 : ℕ → ℝ := fun k ↦ if k = p + 1 then W0 p * W0 p else W0 k
  let W2 : ℕ → ℝ := fun k ↦ if k = p + 2 then 2 else W1 k
  let W3 : ℕ → ℝ := fun k ↦ if k = p + 3 then W2 (p + 1) / W2 (p + 2) else W2 k
  let W4 : ℕ → ℝ := fun k ↦ if k = p + 4 then -(W3 (p + 3)) else W3 k
  let W5 : ℕ → ℝ := fun k ↦ if k = p + 5 then Real.exp (W4 (p + 4)) else W4 k
  let W6 : ℕ → ℝ := fun k ↦ if k = p + 6 then (Real.sqrt (2 * Real.pi))⁻¹ else W5 k
  have hrun : ∀ k, runOps p W ops k = if k = p + 7 then W6 (p + 6) * W6 (p + 5) else W6 k := by
    intro k
    dsimp only [ops]
    rw [runOps_cons]; change runOps (p + 1) W0 _ k = _
    rw [runOps_cons]; change runOps (p + 2) W1 _ k = _
    rw [runOps_cons]; change runOps (p + 3) W2 _ k = _
    rw [runOps_cons]; change runOps (p + 4) W3 _ k = _
    rw [runOps_cons]; change runOps (p + 5) W4 _ k = _
    rw [runOps_cons]; change runOps (p + 6) W5 _ k = _
    rw [runOps_cons]; change runOps (p + 7) W6 _ k = _
    rw [runOps_cons, runOps_nil]; rfl
  have h0 : W0 p = W 1 - W wF0 := by simp [W0]
  have h11 : W1 (p + 1) = (W 1 - W wF0) ^ 2 := by simp [W1, h0, sq]
  have h21 : W2 (p + 1) = (W 1 - W wF0) ^ 2 := by simp [W2, h11]
  have h22 : W2 (p + 2) = 2 := by simp [W2]
  have h33 : W3 (p + 3) = (W 1 - W wF0) ^ 2 / 2 := by simp [W3, h21, h22]
  have h44 : W4 (p + 4) = -((W 1 - W wF0) ^ 2 / 2) := by simp [W4, h33]
  have h55 : W5 (p + 5) = Real.exp (-((W 1 - W wF0) ^ 2 / 2)) := by simp [W5, h44]
  have h65 : W6 (p + 5) = Real.exp (-((W 1 - W wF0) ^ 2 / 2)) := by simp [W6, h55]
  have h66 : W6 (p + 6) = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [W6]
  refine ⟨?_, ?_⟩
  · rw [hrun]
    simp [W6, W5, W4, W3, W2, W1, h0]
  · rw [hrun]; simp only [↓reduceIte, h66, h65]

theorem evalDet2_nonlinearTruncKernelCircuit {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hcF : ∀ j : Fin (2 * N + 1), ∀ t : ℝ, (cFDerivs j).evalDet1 t = iteratedDeriv j.1 f t)
    (τ x y : ℝ) :
    (nonlinearTruncKernelCircuit cFDerivs τ).evalDet2 x y =
      truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x := by
  let K := 2 * N
  let h : ℝ → ℝ := fun t ↦ y - f (t / τ)
  have hh : ContDiff ℝ ⊤ h :=
    contDiff_const.sub (hf.comp ((contDiff_id.div_const τ)))
  have hder_h : ∀ j : ℕ, 1 ≤ j →
      iteratedDeriv j h x = -(τ⁻¹ ^ j * iteratedDeriv j f (x / τ)) := fun j hj ↦ by
    have hfun : h = fun t ↦ y + (-1 : ℝ) * f (τ⁻¹ * t + 0) := by
      funext t; dsimp [h]; rw [div_eq_inv_mul, add_zero]; ring
    rw [hfun, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_affine hf j τ⁻¹ 0 x]
    rw [add_zero, ← div_eq_inv_mul]; ring
  -- Rewrite `truncSignedKernel` via `iteratedDeriv_gaussian_comp`.
  have htsk : truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x =
      ∑ r ∈ Finset.range (N + 1), (-1 : ℝ) ^ r / (((2 * r)‼ : ℕ) : ℝ) *
        (((2 * r)! : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h x ^ 2 / 2))) *
          ∑ k ∈ Finset.range (2 * r + 1),
            ((-1 : ℝ) ^ k * Polynomial.aeval (h x) (Polynomial.hermite k) / (k ! : ℝ)) *
              ordBellPoly (2 * r) k (fun j ↦ -(τ⁻¹ ^ j / (j ! : ℝ)) * iteratedDeriv j f (x / τ)))
                := by
    rw [truncSignedKernel_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hntd : (fun t ↦ nonlinearTargetDensity f τ y t) =
        fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h t ^ 2 / 2)) := by
      funext t
      change ProbabilityTheory.gaussianPDFReal (f (t / τ)) 1 y = _
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp [h, neg_div]
    rw [hntd, iteratedDeriv_gaussian_comp hh (2 * r) x, one_pow]
    have hcongr : ∀ k ∈ Finset.range (2 * r + 1),
        ordBellPoly (2 * r) k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) =
        ordBellPoly (2 * r) k (fun j ↦ -(τ⁻¹ ^ j / (j ! : ℝ)) * iteratedDeriv j f (x / τ)) := by
      intro k _
      refine ordBellPoly_congr fun j hj1 _ ↦ ?_
      rw [hder_h j hj1]; ring
    have hsum : ∑ k ∈ Finset.range (2 * r + 1),
          ((-1 : ℝ) ^ k * Polynomial.aeval (h x) (Polynomial.hermite k) / (k ! : ℝ)) *
            ordBellPoly (2 * r) k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) =
        ∑ k ∈ Finset.range (2 * r + 1),
          ((-1 : ℝ) ^ k * Polynomial.aeval (h x) (Polynomial.hermite k) / (k ! : ℝ)) *
            ordBellPoly (2 * r) k (fun j ↦ -(τ⁻¹ ^ j / (j ! : ℝ)) * iteratedDeriv j f (x / τ)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hcongr k hk]
    rw [hsum]; ring
  rw [htsk]
  -- Trace the 6 stages of `nonlinearTruncKernelCircuit`.
  simp only [RealCircuit.evalDet2_eq, RealCircuit.evalDet_eq, nonlinearTruncKernelCircuit,
    RealCircuit.totalIn_eq, haarWireCount_nil, add_zero]
  set W₀ := RealCircuit.initTape (fun i : Fin 2 ↦ if i.1 = 0 then x else y)
    (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (fun i ↦ Fin.elim0 i : HaarTape [])
  set W₁ := runOps 2 W₀ [RealOp.const τ, RealOp.div 0 2]
  have hW₁_1 : W₁ 1 = y := by simp [W₁, W₀, RealCircuit.initTape_eq, runOps_cons, runOps_nil]
  have hW₁_3 : W₁ 3 = x / τ := by
    simp [W₁, W₀, RealCircuit.initTape_eq, runOps_cons, runOps_nil]
  have hW₁_zero : ∀ k, 4 ≤ k → W₁ k = 0 := fun k hk ↦ by
    dsimp only [W₁]
    rw [runOps_eq_zero_of_ge (by simp; omega)]
    simp [W₀, RealCircuit.initTape_eq, show ¬ k < 2 by omega]
  let derivs := emitDerivs cFDerivs (K + 1) le_rfl
  let W₂ := runOps 4 W₁ derivs.1
  have hD := emitDerivs_spec cFDerivs W₁ hW₁_zero (K + 1) le_rfl
  have hW₂_1 : W₂ 1 = y := (runOps_lt (by omega)).trans hW₁_1
  let offB := 4 + derivs.1.length
  let cOps1 := List.ofFn fun r : Fin K ↦ RealOp.const (-(τ⁻¹ ^ (r.1 + 1) / ((r.1 + 1)! : ℝ)))
  let cOps2 := List.ofFn fun r : Fin K ↦ RealOp.mul (offB + r.1) (derivs.2 (r.1 + 1))
  let cOps3 : List RealOp :=
    [ RealOp.sub 1 (derivs.2 0), RealOp.mul (offB + 2 * K) (offB + 2 * K), RealOp.const 2,
      RealOp.div (offB + 2 * K + 1) (offB + 2 * K + 2), RealOp.neg (offB + 2 * K + 3),
      RealOp.exp (offB + 2 * K + 4), RealOp.const ((Real.sqrt (2 * Real.pi))⁻¹),
      RealOp.mul (offB + 2 * K + 6) (offB + 2 * K + 5) ]
  let W₃a := runOps offB W₂ cOps1
  let W₃b := runOps (offB + K) W₃a cOps2
  let W₃ := runOps (offB + 2 * K) W₃b cOps3
  have hc1 : ∀ (t : ℕ) (ht : t ≤ K),
      (∀ r : Fin K, r.1 < t → runOps offB W₂ (cOps1.take t) (offB + r.1) =
        -(τ⁻¹ ^ (r.1 + 1) / ((r.1 + 1)! : ℝ))) ∧
      (∀ j < offB, runOps offB W₂ (cOps1.take t) j = W₂ j) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ hr ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht; obtain ⟨ihR, ihLt⟩ := ih (by omega)
      have hlen : (cOps1.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp only [cOps1, List.length_ofFn]; omega)]
      rw [List.take_succ_eq_append_getElem (by simp only [cOps1, List.length_ofFn]; omega)]
      refine ⟨fun r hr ↦ ?_, fun j hj ↦ ?_⟩
      · rw [runOps_append, hlen, runOps_cons, runOps_nil]
        by_cases hrt : r.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [cOps1, List.getElem_ofFn, RealOp.eval_const, hrt]
        · rw [ite_eq_right (by omega)]; exact ihR r (by omega)
      · rw [runOps_append, hlen, runOps_cons, runOps_nil, ite_eq_right (by omega)]; exact ihLt j hj
  have hW₃a_val : ∀ r : Fin K, W₃a (offB + r.1) = -(τ⁻¹ ^ (r.1 + 1) / ((r.1 + 1)! : ℝ)) :=
    fun r ↦ by
      have h := (hc1 K le_rfl).1 r r.2
      rwa [List.take_of_length_le (by simp only [cOps1, List.length_ofFn, le_rfl])] at h
  have hW₃a_lt : ∀ j < offB, W₃a j = W₂ j := fun j hj ↦ by
    have h := (hc1 K le_rfl).2 j hj
    rwa [List.take_of_length_le (by simp only [cOps1, List.length_ofFn, le_rfl])] at h
  have hc2 : ∀ (t : ℕ) (ht : t ≤ K),
      (∀ r : Fin K, r.1 < t → runOps (offB + K) W₃a (cOps2.take t) (offB + K + r.1) =
        -(τ⁻¹ ^ (r.1 + 1) / ((r.1 + 1)! : ℝ)) * iteratedDeriv (r.1 + 1) f (x / τ)) ∧
      (∀ j < offB + K, runOps (offB + K) W₃a (cOps2.take t) j = W₃a j) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ hr ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht; obtain ⟨ihR, ihLt⟩ := ih (by omega)
      have hlen : (cOps2.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp only [cOps2, List.length_ofFn]; omega)]
      rw [List.take_succ_eq_append_getElem (by simp only [cOps2, List.length_ofFn]; omega)]
      refine ⟨fun r hr ↦ ?_, fun j hj ↦ ?_⟩
      · rw [runOps_append, hlen, runOps_cons, runOps_nil]
        by_cases hrt : r.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [cOps2, List.getElem_ofFn, RealOp.eval_mul]
          have hdt : derivs.2 (t + 1) < offB := hD.2.1 (t + 1) (by omega)
          have hdval : W₂ (derivs.2 (t + 1)) = (cFDerivs ⟨t + 1, by omega⟩).evalDet1 (W₁ 3) :=
            hD.2.2 (t + 1) (by omega)
          rw [ihLt _ (by omega), ihLt _ (by omega), hW₃a_val ⟨t, ht⟩, hW₃a_lt _ hdt, hdval,
            hW₁_3, hcF ⟨t + 1, by omega⟩ (x / τ), hrt]
        · rw [ite_eq_right (by omega)]; exact ihR r (by omega)
      · rw [runOps_append, hlen, runOps_cons, runOps_nil, ite_eq_right (by omega)]; exact ihLt j hj
  have hW₃b_val : ∀ r : Fin K, W₃b (offB + K + r.1) =
      -(τ⁻¹ ^ (r.1 + 1) / ((r.1 + 1)! : ℝ)) * iteratedDeriv (r.1 + 1) f (x / τ) := fun r ↦ by
    have h := (hc2 K le_rfl).1 r r.2
    rwa [List.take_of_length_le (by simp only [cOps2, List.length_ofFn, le_rfl])] at h
  have hW₃b_lt : ∀ j < offB + K, W₃b j = W₃a j := fun j hj ↦ by
    have h := (hc2 K le_rfl).2 j hj
    rwa [List.take_of_length_le (by simp only [cOps2, List.length_ofFn, le_rfl])] at h
  have hW₃b_1 : W₃b 1 = y := by rw [hW₃b_lt _ (by omega), hW₃a_lt _ (by omega), hW₂_1]
  have hW₃b_f0 : W₃b (derivs.2 0) = f (x / τ) := by
    have hlt : derivs.2 0 < offB := hD.2.1 0 (by omega)
    have hval0 : W₂ (derivs.2 0) = (cFDerivs ⟨0, by omega⟩).evalDet1 (W₁ 3) :=
      hD.2.2 0 (by omega)
    rw [hW₃b_lt _ (by omega), hW₃a_lt _ hlt, hval0, hW₁_3,
      hcF ⟨0, by omega⟩ (x / τ), iteratedDeriv_zero]
  have hc3 := runOps_cOps3 (offB + 2 * K) (derivs.2 0) W₃b
  have hW₃_h0 : W₃ (offB + 2 * K) = h x := by
    change runOps (offB + 2 * K) W₃b _ (offB + 2 * K) = _
    rw [hc3.1, hW₃b_1, hW₃b_f0]
  have hW₃_gauss : W₃ (offB + 2 * K + 7) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h x ^ 2 / 2)) := by
    change runOps (offB + 2 * K) W₃b _ (offB + 2 * K + 7) = _
    rw [hc3.2, hW₃b_1, hW₃b_f0]
  have hW₃_b : ∀ j, 1 ≤ j → j ≤ K →
      W₃ (offB + K + (j - 1)) = -(τ⁻¹ ^ j / (j ! : ℝ)) * iteratedDeriv j f (x / τ) := by
    intro j hj1 hj2
    dsimp only [W₃]
    rw [runOps_lt (by omega)]
    have h := hW₃b_val ⟨j - 1, by omega⟩
    simpa only [show j - 1 + 1 = j by omega] using h
  let offH := offB + 2 * K + 8
  let herm := emitHermite offH (offB + 2 * K) K
  let W₄ := runOps offH W₃ herm.1
  have hH_sp := emitHermite_spec offH (offB + 2 * K) (by dsimp [offH]; omega) W₃ K
  let offBell := offH + herm.1.length
  let bell := emitOrdBell offBell (fun j ↦ offB + K + (j - 1)) K K
  let W₅ := runOps offBell W₄ bell.1
  have hB_sp := emitOrdBell_spec offBell (fun j ↦ offB + K + (j - 1)) K W₄
    (fun j ↦ -(τ⁻¹ ^ j / (j ! : ℝ)) * iteratedDeriv j f (x / τ))
    (fun j hj1 hj2 ↦ ⟨by dsimp [offBell, offH]; omega,
      (runOps_lt (by dsimp [offH]; omega)).trans (hW₃_b j hj1 hj2)⟩) K le_rfl
  let offTerms := offBell + bell.1.length
  let terms := emitSignedTerms herm.2 bell.2 (offB + 2 * K + 7) offTerms (N + 1)
  let W₆ := runOps offTerms W₅ terms.1
  have hT_sp := emitSignedTerms_spec herm.2 bell.2 (offB + 2 * K + 7) offTerms N W₅ (h x)
    (fun j ↦ -(τ⁻¹ ^ j / (j ! : ℝ)) * iteratedDeriv j f (x / τ))
    (by dsimp [offTerms, offBell, offH]; omega)
    (fun k hk ↦ ⟨lt_of_lt_of_le (hH_sp.2.1 k hk) (by dsimp [offTerms, offBell, herm]; omega),
      (runOps_lt (hH_sp.2.1 k hk)).trans ((hH_sp.2.2 k hk).trans (by rw [hW₃_h0]))⟩)
    (fun r hr k hk ↦ ⟨hB_sp.2.1 (2 * r) (by omega) k (by omega),
      hB_sp.2.2 (2 * r) (by omega) k (by omega)⟩)
    (N + 1) le_rfl
  let offSum := offTerms + terms.1.length
  have hS_sp := emitSum_spec offSum terms.2 W₆ hT_sp.2.2.1
  rw [runOps_append, runOps_append, runOps_append, runOps_append, runOps_append, runOps_append,
    runOps_append, runOps_append]
  simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
    Nat.zero_add, ← Nat.add_assoc]
  rw [show (2 + 1 + 1 : ℕ) = 4 from rfl,
    show 4 + derivs.1.length = offB from rfl,
    show offB + K + K = offB + 2 * K by omega,
    show offB + 2 * K + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = offH by dsimp [offH]]
  change runOps offSum W₆ (emitSum offSum terms.2).1 (emitSum offSum terms.2).2 = _
  rw [hS_sp.2.2, hT_sp.2.2.2]
  have hG5 : W₅ (offB + 2 * K + 7) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h x ^ 2 / 2)) := by
    dsimp only [W₅, W₄]
    rw [runOps_lt (by dsimp [offBell, offH]; omega), runOps_lt (by dsimp [offH]; omega), hW₃_gauss]
  simp_rw [hG5]

/-- Full `RealCircuit` realizing `nonlinearReductionKernel f τ N T`. -/
def nonlinearReductionCircuit {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1) (τ : ℝ) (T : ℕ) :
    RealCircuit 1 (T * 1) (T * 1) [] 1 :=
  (rejCircuit (nonlinearProposalCircuit (cFDerivs 0) τ)
    (nonlinearProposalDensityCircuit (cFDerivs 0) τ)
    (nonlinearTruncKernelCircuit cFDerivs τ) (4 * Real.sqrt (2 * Real.pi)) 0 T).absLePiecewise τ 0

theorem cost_nonlinearReductionCircuit_le {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1) (τ : ℝ) (T : ℕ) :
    (nonlinearReductionCircuit cFDerivs τ T).cost ≤
      T * (2 * (cFDerivs 0).cost + (∑ j : Fin (2 * N + 1), (cFDerivs j).cost) +
        32 * (N + 1) ^ 3 + 78) + 6 := by
  rw [nonlinearReductionCircuit, RealCircuit.cost_absLePiecewise, cost_rejCircuit,
    cost_nonlinearProposalCircuit, cost_nonlinearProposalDensityCircuit]
  have hT := cost_nonlinearTruncKernelCircuit_le cFDerivs τ
  nlinarith

theorem toScalarKernel_nonlinearReductionCircuit {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hcF : ∀ j : Fin (2 * N + 1), ∀ t : ℝ, (cFDerivs j).evalDet1 t = iteratedDeriv j.1 f t)
    (τ : ℝ) (T : ℕ) :
    (nonlinearReductionCircuit cFDerivs τ T).toScalarKernel = nonlinearReductionKernel f τ N T := by
  have hf0 : ∀ t : ℝ, (cFDerivs 0).evalDet1 t = f t := fun t ↦ by
    simpa using hcF 0 t
  rw [nonlinearReductionCircuit, RealCircuit.toScalarKernel_absLePiecewise,
    toScalarKernel_rejCircuit (nonlinearProposalCircuit (cFDerivs 0) τ)
      (toScalarKernel_nonlinearProposalCircuit (cFDerivs 0) hf0 τ)
      (nonlinearProposalDensityCircuit (cFDerivs 0) τ)
      (nonlinearTruncKernelCircuit cFDerivs τ)
      (evalDet2_nonlinearProposalDensityCircuit (cFDerivs 0) hf0 τ)
      (evalDet2_nonlinearTruncKernelCircuit cFDerivs hf hcF τ)
      (4 * Real.sqrt (2 * Real.pi)) 0 T,
    nonlinearReductionKernel_eq]

/-! ### Zero-oracle quadratic link (`f θ = θ ^ 2`) and Submatrix Reduction circuit -/

/-- Concrete zero-oracle derivative circuits for `f θ = θ ^ 2` (`cost ≤ 2` for every `j`). -/
def quadDerivsCircuit (N : ℕ) : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1 := fun j ↦
  match j.1 with
  | 0 => { steps := [RealOp.mul 0 0], outputs := fun _ ↦ 1 }
  | 1 => { steps := [RealOp.const 2, RealOp.mul 1 0], outputs := fun _ ↦ 2 }
  | 2 => { steps := [RealOp.const 2], outputs := fun _ ↦ 1 }
  | _ => { steps := [RealOp.const 0], outputs := fun _ ↦ 1 }

theorem cost_quadDerivsCircuit_le (N : ℕ) (j : Fin (2 * N + 1)) :
    (quadDerivsCircuit N j).cost ≤ 2 := by
  simp only [quadDerivsCircuit, RealCircuit.cost_eq, haarCost_nil]
  rcases h : j.1 with _ | _ | _ | _ <;> simp

theorem evalDet1_quadDerivsCircuit (N : ℕ) (j : Fin (2 * N + 1)) (t : ℝ) :
    (quadDerivsCircuit N j).evalDet1 t = iteratedDeriv j.1 (fun θ : ℝ ↦ θ ^ 2) t := by
  have h1 : ∀ u : ℝ, iteratedDeriv 1 (fun θ : ℝ ↦ θ ^ 2) u = 2 * u := fun u ↦ by
    rw [iteratedDeriv_one]; simp
  have h2 : ∀ u : ℝ, iteratedDeriv 2 (fun θ : ℝ ↦ θ ^ 2) u = 2 := fun u ↦ by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, show iteratedDeriv 1 (fun θ : ℝ ↦ θ ^ 2) =
      fun x ↦ 2 * x from funext h1]
    simp
  have h3 : ∀ (m : ℕ) (u : ℝ), iteratedDeriv (m + 3) (fun θ : ℝ ↦ θ ^ 2) u = 0 := by
    intro m; induction m with
    | zero =>
      intro u
      rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ,
        show iteratedDeriv 2 (fun θ : ℝ ↦ θ ^ 2) = fun _ ↦ 2 from funext h2]
      simp
    | succ m ih =>
      intro u
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, iteratedDeriv_succ,
        show iteratedDeriv (m + 3) (fun θ : ℝ ↦ θ ^ 2) = fun _ ↦ 0 from funext ih]
      simp
  simp only [RealCircuit.evalDet1_eq, RealCircuit.evalDet_eq, quadDerivsCircuit,
    RealCircuit.totalIn_eq,
    haarWireCount_nil, add_zero]
  rcases h : j.1 with _ | _ | _ | m
  · simp [RealCircuit.initTape_eq, sq]
  · rw [h1 t]; simp [RealCircuit.initTape_eq]
  · rw [h2 t]; simp [RealCircuit.initTape_eq]
  · rw [h3 m t]; simp [RealCircuit.initTape_eq]

private def castCircuit1 {u₁ u₂ n₁ n₂ : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit 1 u₁ n₁ [] 1) : RealCircuit 1 u₂ n₂ [] 1 :=
  hu ▸ hn ▸ c

private lemma cost_castCircuit1 {u₁ u₂ n₁ n₂ : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit 1 u₁ n₁ [] 1) : (castCircuit1 hu hn c).cost = c.cost := by
  subst hu; subst hn; rfl

private lemma toScalarKernel_castCircuit1 {u₁ u₂ n₁ n₂ : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit 1 u₁ n₁ [] 1) :
    (castCircuit1 hu hn c).toScalarKernel = c.toScalarKernel := by
  subst hu; subst hn; rfl

/-- Zero-oracle `RealCircuit` realizing `nonlinearReductionKernel (fun z ↦ z ^ 2) τ N T`. -/
def quadNonlinearReductionCircuit (τ : ℝ) (N T : ℕ) : RealCircuit 1 T T [] 1 :=
  castCircuit1 (mul_one T) (mul_one T) (nonlinearReductionCircuit (quadDerivsCircuit N) τ T)

theorem cost_quadNonlinearReductionCircuit_le (τ : ℝ) (N T : ℕ) :
    (quadNonlinearReductionCircuit τ N T).cost ≤ T * (32 * (N + 1) ^ 3 + 4 * N + 84) + 6 := by
  rw [quadNonlinearReductionCircuit, cost_castCircuit1]
  have h1 := cost_nonlinearReductionCircuit_le (quadDerivsCircuit N) τ T
  have hsum : ∑ j : Fin (2 * N + 1), (quadDerivsCircuit N j).cost ≤ 2 * (2 * N + 1) := by
    calc ∑ j : Fin (2 * N + 1), (quadDerivsCircuit N j).cost
        ≤ ∑ _j : Fin (2 * N + 1), (2 : ℕ) :=
          Finset.sum_le_sum fun j _ ↦ cost_quadDerivsCircuit_le N j
      _ = 2 * (2 * N + 1) := by simp [mul_comm]
  have h0 : (quadDerivsCircuit N 0).cost ≤ 2 := cost_quadDerivsCircuit_le N 0
  nlinarith

theorem toScalarKernel_quadNonlinearReductionCircuit (τ : ℝ) (N T : ℕ) :
    (quadNonlinearReductionCircuit τ N T).toScalarKernel =
      nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T := by
  rw [quadNonlinearReductionCircuit, toScalarKernel_castCircuit1]
  exact toScalarKernel_nonlinearReductionCircuit (quadDerivsCircuit N) (contDiff_id.pow 2)
    (evalDet1_quadDerivsCircuit N) τ T

/-- Zero-oracle `RealCircuit` realizing the Section 3.3 matrix reduction
`submatrixReductionKernel n τ N T` (on flattened `Fin (n * n) → ℝ`). -/
def submatrixReductionCircuit (n : ℕ) (τ : ℝ) (N T : ℕ) :
    RealCircuit (n * n) (n * n * T) (n * n * T) [] (n * n) :=
  (quadNonlinearReductionCircuit τ N T).replicate (n * n)

theorem cost_submatrixReductionCircuit_le (n : ℕ) (τ : ℝ) (N T : ℕ) :
    (submatrixReductionCircuit n τ N T).cost ≤
      n ^ 2 * (T * (32 * (N + 1) ^ 3 + 4 * N + 84) + 7) := by
  have h1 := (quadNonlinearReductionCircuit τ N T).cost_replicate (n * n)
  have h2 := cost_quadNonlinearReductionCircuit_le τ N T
  dsimp only [submatrixReductionCircuit]
  rw [sq]; nlinarith

theorem cost_submatrixReductionCircuit_pos {n : ℕ} (hn : 0 < n) (τ : ℝ) (N T : ℕ) :
    0 < (submatrixReductionCircuit n τ N T).cost :=
  RealCircuit.cost_replicate_pos _ (Nat.mul_pos hn hn)

theorem toKernel_submatrixReductionCircuit (n : ℕ) (τ : ℝ) (N T : ℕ) :
    (((submatrixReductionCircuit n τ N T).toKernel.comap (matrixFlatMeasurableEquiv n)
        (matrixFlatMeasurableEquiv n).measurable).map (matrixFlatMeasurableEquiv n).symm) =
      submatrixReductionKernel n τ N T := by
  have hker := toScalarKernel_quadNonlinearReductionCircuit τ N T
  rw [submatrixReductionCircuit, RealCircuit.toKernel_replicate, submatrixReductionKernel_eq,
    entrywiseMatrixKernel_eq]
  simp only [hker]

end Papers.arxiv_2510_07250

