module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2502_01844.InputFeaturesAndActiveSampling
public import Papers.arxiv_2502_01844.NeuralSurrogate
public import Papers.arxiv_2502_01844.SmoothNlpBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Intended-Domain Witnesses and Sharpness Counterexamples (`arXiv:2502.01844`)

Constructs non-degenerate witnesses on genuine polar AC transmission networks (`PolarAcGrid`),
2-hidden-layer `tanh`–`softplus`–`sigmoid` neural classifiers (`SectionVClassifier`), and
strictly convex nonlinear generator costs (`GeneratorUnit`):

1. **Proposition 1, Input D, Active Search, and Smooth NLP KKT witness
   (`exists_intendedDomain_prop1_witness`)**: a 2-bus, 2-generator lossless Polar AC grid with
   strictly convex quadratic generator costs, one generator on the headroom branch (`θ_0 = 1`) and
   one on the maximum-reserve branch (`θ_1 = 0`), active Input D `SectionVClassifier` reserve
   pricing (`α > 0`), and simultaneous `IsSmoothTscOpfKktPoint`,
   `Optimization.NonlinearProgram.IsKKTPoint`, `IsProfitMaxOptimal`, and `IsActiveSearchOptimal`.
2. **Active Sampling trace witness (`exists_intendedDomain_activeSamplingTrace_witness`)**:
   2-iteration, batch-size-2 `ActiveSamplingTrace` on `witnessTwoBusGrid` with `SectionVClassifier`
   surrogate achieving exact zero `activeSearchObj` on the active-search batch across pairwise
   distinct load draws.
3. **Discriminatory real and reactive pricing witnesses (`exists_discriminatory_pricing_witness`)**:
   same-bus 2-generator `SectionVClassifier` KKT witnesses exhibiting distinct real-power prices
   `π_0 ≠ π_1` under Input B and distinct reactive-power prices `σ_0 ≠ σ_1` under Input A.
4. **Co-located and outed generator Input C vs. Input D witness
   (`exists_outed_and_colocated_inputC_vs_inputD_witness`)**: full KKT comparison showing strict bus
   real-power price and generator profit increases under Input D (`0 < α_sys`) over Input C.
5. **Sharpness counterexample for negative reserve prices
   (`exists_prop1_counterexample_of_neg_reservePrice`)**: concrete `PolarAcGrid` +
   `SectionVClassifier` KKT point satisfying every hypothesis of `prop1_incentiveAlignment` except
   `0 ≤ α`, where jumping across the non-convex reserve kink yields strictly higher profit.

## Main declarations

- `Papers.arxiv_2502_01844.exists_intendedDomain_prop1_witness`,
- `Papers.arxiv_2502_01844.exists_intendedDomain_activeSamplingTrace_witness`,
- `Papers.arxiv_2502_01844.exists_discriminatory_pricing_witness`,
- `Papers.arxiv_2502_01844.exists_outed_and_colocated_inputC_vs_inputD_witness`,
- `Papers.arxiv_2502_01844.exists_prop1_counterexample_of_neg_reservePrice`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section II-A & III-A–B (`\label{KKTdef}`, `\label{pprice}`–`\label{hprice}`).
  - Section IV & Section V-C (`Table I`): Input A–D pricing structures.
  - Section VI-D: outed-generator and co-located-generator pricing and profit comparison.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Finset

namespace Papers.arxiv_2502_01844

/-! ### Helper Derivatives for Quadratic Costs and `SectionVClassifier` -/

private noncomputable def quadCost (b : ℝ) (g r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g ^ 2 + b * g + r ^ 2

private lemma quadCost_convexOn (b : ℝ) :
    ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ quadCost b gr.1 gr.2) := by
  refine ⟨convex_univ, fun ⟨g₁, r₁⟩ _ ⟨g₂, r₂⟩ _ u v hu hv huv ↦ ?_⟩
  dsimp only [quadCost, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hid : (1 / 2 : ℝ) * (u * g₁ + v * g₂) ^ 2 + b * (u * g₁ + v * g₂) + (u * r₁ + v * r₂) ^ 2 +
      u * v * (1 / 2 : ℝ) * (g₁ - g₂) ^ 2 + u * v * (r₁ - r₂) ^ 2 =
      u * ((1 / 2 : ℝ) * g₁ ^ 2 + b * g₁ + r₁ ^ 2) +
        v * ((1 / 2 : ℝ) * g₂ ^ 2 + b * g₂ + r₂ ^ 2) := by
    calc (1 / 2 : ℝ) * (u * g₁ + v * g₂) ^ 2 + b * (u * g₁ + v * g₂) + (u * r₁ + v * r₂) ^ 2 +
          u * v * (1 / 2 : ℝ) * (g₁ - g₂) ^ 2 + u * v * (r₁ - r₂) ^ 2
        = (u + v) * ((1 / 2 : ℝ) * u * g₁ ^ 2 + (1 / 2 : ℝ) * v * g₂ ^ 2 +
            u * r₁ ^ 2 + v * r₂ ^ 2) + b * (u * g₁ + v * g₂) := by ring
      _ = u * ((1 / 2 : ℝ) * g₁ ^ 2 + b * g₁ + r₁ ^ 2) +
            v * ((1 / 2 : ℝ) * g₂ ^ 2 + b * g₂ + r₂ ^ 2) := by
          rw [huv, one_mul]; ring
  have hsq1 : 0 ≤ u * v * (1 / 2 : ℝ) * (g₁ - g₂) ^ 2 := by positivity
  have hsq2 : 0 ≤ u * v * (r₁ - r₂) ^ 2 := by positivity
  linarith

private lemma quadCost_differentiableAt (b g r : ℝ) :
    DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ quadCost b gr.1 gr.2) (g, r) := by
  simp only [quadCost]
  exact (((differentiableAt_fst.pow 2).const_mul (1 / 2 : ℝ)).add
    (differentiableAt_fst.const_mul b)).add (differentiableAt_snd.pow 2)

private lemma partialCostG_quadCost (b g r : ℝ) :
    partialCostG (quadCost b) g r = g + b := by
  rw [partialCostG_def]
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + b * t + r ^ 2) (g + b) g :=
    ((((hasDerivAt_pow 2 g).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_id g).const_mul b)).add_const (r ^ 2)).congr_deriv (by norm_num; ring)
  simpa [quadCost] using hd.deriv

private lemma partialCostR_quadCost (b g r : ℝ) :
    partialCostR (quadCost b) g r = 2 * r := by
  rw [partialCostR_def]
  simp [quadCost]

private lemma partialCostG_cond_unit (u₀ u₁ : GeneratorUnit) (j : Fin 2) (g r : ℝ) :
    partialCostG (if j = 0 then u₀ else u₁).cost g r =
      if j = 0 then partialCostG u₀.cost g r else partialCostG u₁.cost g r := by
  fin_cases j <;> rfl

private lemma partialCostR_cond_unit (u₀ u₁ : GeneratorUnit) (j : Fin 2) (g r : ℝ) :
    partialCostR (if j = 0 then u₀ else u₁).cost g r =
      if j = 0 then partialCostR u₀.cost g r else partialCostR u₁.cost g r := by
  fin_cases j <;> rfl

private noncomputable def quadCostReact (c : ℝ) (g r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g ^ 2 + r ^ 2 + c * r

private lemma partialCostG_quadCostReact (c g r : ℝ) :
    partialCostG (quadCostReact c) g r = g := by
  rw [partialCostG_def]
  simp [quadCostReact, add_assoc]

private lemma partialCostR_quadCostReact (c g r : ℝ) :
    partialCostR (quadCostReact c) g r = 2 * r + c := by
  rw [partialCostR_def]
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * g ^ 2 + t ^ 2 + c * t) (2 * r + c) r :=
    (((hasDerivAt_pow 2 r).const_add ((1 / 2 : ℝ) * g ^ 2)).add
      ((hasDerivAt_id r).const_mul c)).congr_deriv (by norm_num)
  simpa [quadCostReact] using hd.deriv

private lemma sectionVClassifier11_eval_and_deriv {inputDim : ℕ}
    (cls : SectionVClassifier inputDim 1 1) (x : Fin inputDim → ℝ)
    (hz1 : (cls.w1 *ᵥ x + cls.b1) 0 = 0) (hb2 : cls.b2 0 = 0)
    (hw3 : cls.w3 0 0 = 1) (hb3 : cls.b3 0 = -Real.log 2) :
    cls.eval x = 1 / 2 ∧
      ∀ col : Fin inputDim,
        deriv (fun t : ℝ ↦ cls.eval (Function.update x col t)) (x col) =
          (1 / 8 : ℝ) * cls.w2 0 0 * cls.w1 0 col := by
  have heval : cls.eval x = 1 / 2 := by
    rw [cls.eval_eq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    change Real.sigmoid
      (cls.w3 0 0 * Real.softplus
        (cls.w2 0 0 * Real.tanh ((cls.w1 *ᵥ x + cls.b1) 0) + cls.b2 0) + cls.b3 0) = 1 / 2
    rw [hz1, hb2, hw3, hb3]
    simp only [Real.tanh_zero, mul_zero, add_zero, one_mul, Real.softplus_def, Real.exp_zero]
    rw [one_add_one_eq_two, add_neg_cancel, Real.sigmoid_zero]
    norm_num
  refine ⟨heval, fun col ↦ ?_⟩
  rw [deriv_update_eq_fderiv_single (cls.hasFDerivAt_eval x) col, heval]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_one,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hwx : (∑ x_1, cls.w1 0 x_1 * x x_1 + cls.b1 0) = 0 := by
    have h0 := hz1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h0
    exact h0
  rw [hwx, hb2, hw3]
  simp only [Real.tanh_zero, mul_zero, add_zero, Real.exp_zero, Real.cosh_zero]
  ring

private lemma sectionVClassifier2_diffAt_zh {m : ℕ} (cls : SectionVClassifier 2 1 1)
    (p0 : ℝ) (Z : Matrix (Fin 1) (Fin m) ℝ) (h : Fin m → ℝ) :
    DifferentiableAt ℝ
      (fun zh' : Fin 1 → ℝ ↦ cls.eval ![p0, zh' 0]) (Z *ᵥ h) := by
  rw [show (fun zh' : Fin 1 → ℝ ↦ cls.eval ![p0, zh' 0]) =
      cls.eval ∘ (fun zh' : Fin 1 → ℝ ↦ ![p0, zh' 0]) from rfl]
  refine (cls.differentiable _).comp (Z *ᵥ h) ?_
  rw [differentiableAt_pi]
  intro idx
  fin_cases idx
  · exact differentiableAt_const p0
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt

private lemma update_vec1_eq {α : Type*} (a b t : α) :
    Function.update ![a, b] 1 t = ![a, t] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec2_eq {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 2 t = ![a, b, t] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec3_eq_0 {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 0 t = ![t, b, c] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec3_eq_1 {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 1 t = ![a, t, c] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec6_eq_0 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 0 t = ![t, b, c, d, e, f] := by
  ext idx; fin_cases idx <;> rfl

private lemma update_vec6_eq_1 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 1 t = ![a, t, c, d, e, f] := by
  ext idx; fin_cases idx <;> rfl

private lemma update_vec6_eq_3 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 3 t = ![a, b, c, t, e, f] := by
  ext idx; fin_cases idx <;> rfl

private lemma update_vec6_eq_4 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 4 t = ![a, b, c, d, t, f] := by
  ext idx; fin_cases idx <;> rfl

private lemma diffAt_state_g {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ y.1 j) x := (differentiableAt_pi.1 differentiableAt_fst) j

private lemma diffAt_state_r {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ y.2.1 j) x := (differentiableAt_pi.1 differentiableAt_snd.fst) j

private lemma diffAt_state_h {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.1 j) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.fst) j

private lemma diffAt_state_p {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.2.1 i) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.snd.fst) i

private lemma diffAt_state_q {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.2.2.1 i) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.snd.snd.fst) i

private lemma diffAt_state_u {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (s : Fin nAux) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.2.2.2 s) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.snd.snd.snd) s

private def oneBusUnitGrid : PolarAcGrid 1 := ⟨0, 0, ![1], ![1]⟩

private lemma oneBusUnitGrid_transMem :
    ((![0] : Fin 1 → ℝ), (![0] : Fin 1 → ℝ)) ∈ polarAcTransmissionSet oneBusUnitGrid := by
  refine ⟨![1], ![0], fun i ↦ by rw [Fin.eq_zero i]; exact ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · ext i; rw [Fin.eq_zero i]; simp [oneBusUnitGrid, polarAcRealInjection_apply]
  · ext i; rw [Fin.eq_zero i]; simp [oneBusUnitGrid, polarAcReactiveInjection_apply]

private abbrev mkStdMultipliers {n : ℕ} (lam mu : Fin n → ℝ) (gam : ℝ)
    (hEq cw : Fin 2 → ℝ) : TscOpfKktMultipliers n 2 1 where
  lambda := lam; mu := mu; gamma := ![gam]
  gLower := ![0, 0]; gUpper := ![0, 0]; rLower := ![0, 0]; rUpper := ![0, 0]
  hLower := ![0, 0]; hEq := hEq; clarkeWeight := cw

private lemma mkStdMultipliers_bounds {n : ℕ} (lam mu : Fin n → ℝ) (gam : ℝ)
    (hEq cw : Fin 2 → ℝ) (j : Fin 2) :
    (mkStdMultipliers lam mu gam hEq cw).gLower j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).gUpper j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).rLower j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).rUpper j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).hLower j = 0 := by
  fin_cases j <;> simp

private lemma oneBus_isTscOpfKktPoint {m : ℕ} (prob : TscOpfProblem 1 m 1 1)
    (g r h : Fin m → ℝ) (mult : TscOpfKktMultipliers 1 m 1)
    (hgenBus : prob.genBusMat = busIncidenceMatrix (fun _ : Fin m ↦ (0 : Fin 1)))
    (htrans : prob.transmissionSet = polarAcTransmissionSet oneBusUnitGrid)
    (hthresh : prob.threshold = ![1 / 2])
    (hpbal : (∑ j : Fin m, g j) = prob.pLoad 0)
    (hqbal : (∑ j : Fin m, r j) = prob.qLoad 0)
    (hgen : ∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet)
    (hstab : prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 = 1 / 2)
    (hgam : 0 ≤ mult.gamma 0)
    (hbounds : ∀ j : Fin m,
      mult.gLower j = 0 ∧ mult.gUpper j = 0 ∧
      mult.rLower j = 0 ∧ mult.rUpper j = 0 ∧ mult.hLower j = 0)
    (hbranch : ∀ j : Fin m,
      ((prob.units j).gMax - g j < (prob.units j).hMax ∧ mult.clarkeWeight j = 1) ∨
      ((prob.units j).hMax < (prob.units j).gMax - g j ∧ mult.clarkeWeight j = 0))
    (hstatG : ∀ j : Fin m,
      partialCostG (prob.units j).cost (g j) (r j) - mult.lambda 0 -
        mult.gamma 0 *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j -
        mult.hEq j * mult.clarkeWeight j = 0)
    (hstatR : ∀ j : Fin m,
      partialCostR (prob.units j).cost (g j) (r j) - mult.mu 0 -
        mult.gamma 0 *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j = 0)
    (hstatH : ∀ j : Fin m,
      -(mult.gamma 0 *
          deriv (fun t : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) ![0] 0) (h j)) -
        mult.hEq j = 0) :
    IsTscOpfKktPoint prob g r h ![0] ![0] mult := by
  refine ⟨⟨⟨?_, ?_, hgen, ?_⟩, fun rIdx ↦ ?_⟩,
    fun rIdx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun rIdx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · ext i; rw [Fin.eq_zero i, hgenBus]
    simp [Matrix.mulVec, dotProduct, busIncidenceMatrix_apply, hpbal]
  · ext i; rw [Fin.eq_zero i, hgenBus]
    simp [Matrix.mulVec, dotProduct, busIncidenceMatrix_apply, hqbal]
  · rw [htrans]; exact oneBusUnitGrid_transMem
  · rw [Fin.eq_zero rIdx, hthresh, hstab]; simp
  · rw [Fin.eq_zero rIdx]; exact hgam
  · rcases hbounds j with ⟨hgL, hgU, hrL, hrU, hhL⟩; simp [hgL, hgU, hrL, hrU, hhL]
  · rcases hbranch j with ⟨_, hcw⟩ | ⟨_, hcw⟩
    · exact ⟨by simp [hcw], by simp [hcw], fun hgt ↦ False.elim (by linarith), fun _ ↦ hcw⟩
    · exact ⟨by simp [hcw], by simp [hcw], fun _ ↦ hcw, fun hgt ↦ False.elim (by linarith)⟩
  · rw [Fin.eq_zero rIdx, hthresh, hstab]; simp
  · rcases hbounds j with ⟨hgL, hgU, hrL, hrU, hhL⟩; simp [hgL, hgU, hrL, hrU, hhL]
  · rcases hbounds j with ⟨hgL, hgU, _, _, _⟩
    have hlam : (prob.genBusMatᵀ *ᵥ mult.lambda) j = mult.lambda 0 := by
      simp [hgenBus, Matrix.mulVec, dotProduct, busIncidenceMatrix_apply]
    simp only [Fin.sum_univ_one, hlam, hgL, hgU, sub_zero, add_zero]; exact hstatG j
  · rcases hbounds j with ⟨_, _, hrL, hrU, _⟩
    have hmu : (prob.genBusMatᵀ *ᵥ mult.mu) j = mult.mu 0 := by
      simp [hgenBus, Matrix.mulVec, dotProduct, busIncidenceMatrix_apply]
    simp only [Fin.sum_univ_one, hmu, hrL, hrU, sub_zero, add_zero]; exact hstatR j
  · rcases hbounds j with ⟨_, _, _, _, hhL⟩
    simp only [Fin.sum_univ_one, hhL, sub_zero]; exact hstatH j

private lemma twoGenOneBus_isTscOpfKktPoint (prob : TscOpfProblem 1 2 1 1)
    (g r h : Fin 2 → ℝ) (lam mu : Fin 1 → ℝ) (gam : ℝ) (hEq cw : Fin 2 → ℝ)
    (hgenBus : prob.genBusMat = busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)))
    (htrans : prob.transmissionSet = polarAcTransmissionSet oneBusUnitGrid)
    (hthresh : prob.threshold = ![1 / 2])
    (hpbal : g 0 + g 1 = prob.pLoad 0) (hqbal : r 0 + r 1 = prob.qLoad 0)
    (hgen : ∀ j : Fin 2, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet)
    (hstab : prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 = 1 / 2)
    (hgam : 0 ≤ gam)
    (hbranch : ∀ j : Fin 2,
      ((prob.units j).gMax - g j < (prob.units j).hMax ∧ cw j = 1) ∨
      ((prob.units j).hMax < (prob.units j).gMax - g j ∧ cw j = 0))
    (hstatG : ∀ j : Fin 2,
      partialCostG (prob.units j).cost (g j) (r j) - lam 0 -
        gam * partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j -
        hEq j * cw j = 0)
    (hstatR : ∀ j : Fin 2,
      partialCostR (prob.units j).cost (g j) (r j) - mu 0 -
        gam *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j = 0)
    (hstatH : ∀ j : Fin 2,
      -(gam *
          deriv (fun t : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) ![0] 0) (h j)) -
        hEq j = 0) :
    IsTscOpfKktPoint prob g r h ![0] ![0] (mkStdMultipliers lam mu gam hEq cw) :=
  oneBus_isTscOpfKktPoint prob g r h (mkStdMultipliers lam mu gam hEq cw) hgenBus htrans hthresh
    (by rw [Fin.sum_univ_two]; exact hpbal) (by rw [Fin.sum_univ_two]; exact hqbal)
    hgen hstab hgam (mkStdMultipliers_bounds lam mu gam hEq cw) hbranch hstatG hstatR hstatH

private lemma polarAcSpec_eqCon_left {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).eqCon (Fin.castAdd n i) p q u =
      p i - polarAcRealInjection grid (fun j ↦ u (Fin.castAdd n j))
        (fun j ↦ u (Fin.natAdd n j)) i :=
  @Fin.addCases_left n n (fun _ ↦ ℝ)
    (fun i' ↦ p i' - polarAcRealInjection grid (fun j ↦ u (Fin.castAdd n j))
      (fun j ↦ u (Fin.natAdd n j)) i')
    (fun i' ↦ q i' - polarAcReactiveInjection grid (fun j ↦ u (Fin.castAdd n j))
      (fun j ↦ u (Fin.natAdd n j)) i') i

private lemma polarAcSpec_eqCon_right {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).eqCon (Fin.natAdd n i) p q u =
      q i - polarAcReactiveInjection grid (fun j ↦ u (Fin.castAdd n j))
        (fun j ↦ u (Fin.natAdd n j)) i :=
  @Fin.addCases_right n n (fun _ ↦ ℝ)
    (fun i' ↦ p i' - polarAcRealInjection grid (fun j ↦ u (Fin.castAdd n j))
      (fun j ↦ u (Fin.natAdd n j)) i')
    (fun i' ↦ q i' - polarAcReactiveInjection grid (fun j ↦ u (Fin.castAdd n j))
      (fun j ↦ u (Fin.natAdd n j)) i') i

private lemma polarAcSpec_ineqCon_left {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).ineqCon (Fin.castAdd n i) p q u =
      u (Fin.castAdd n i) - grid.vMin i :=
  @Fin.addCases_left n n (fun _ ↦ ℝ)
    (fun i' ↦ u (Fin.castAdd n i') - grid.vMin i')
    (fun i' ↦ grid.vMax i' - u (Fin.castAdd n i')) i

private lemma polarAcSpec_ineqCon_right {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).ineqCon (Fin.natAdd n i) p q u =
      grid.vMax i - u (Fin.castAdd n i) :=
  @Fin.addCases_right n n (fun _ ↦ ℝ)
    (fun i' ↦ u (Fin.castAdd n i') - grid.vMin i')
    (fun i' ↦ grid.vMax i' - u (Fin.castAdd n i')) i

private lemma toNlp_obj {n m z ρ nAux nEq nIneq : ℕ} (prob : TscOpfProblem n m z ρ)
    (trans : SmoothTransmissionSpec n nAux nEq nIneq) :
    (toNonlinearProgram prob trans).obj = fun x ↦
      ∑ j : Fin m, (prob.units j).cost (x.1 j) (x.2.1 j) := rfl

private lemma toNlp_eqCon_p {n m z ρ nAux nEq nIneq : ℕ} (prob : TscOpfProblem n m z ρ)
    (trans : SmoothTransmissionSpec n nAux nEq nIneq) (i : Fin n) :
    (toNonlinearProgram prob trans).eqCon (Sum.inl i) = fun x ↦
      (∑ j : Fin m, prob.genBusMat i j * x.1 j) - prob.pLoad i - x.2.2.2.1 i := by
  funext x
  change (prob.genBusMat *ᵥ x.1) i - prob.pLoad i - x.2.2.2.1 i = _
  simp only [Matrix.mulVec, dotProduct]

private lemma toNlp_eqCon_q {n m z ρ nAux nEq nIneq : ℕ} (prob : TscOpfProblem n m z ρ)
    (trans : SmoothTransmissionSpec n nAux nEq nIneq) (i : Fin n) :
    (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inl i)) = fun x ↦
      (∑ j : Fin m, prob.genBusMat i j * x.2.1 j) - prob.qLoad i - x.2.2.2.2.1 i := by
  funext x
  change (prob.genBusMat *ᵥ x.2.1) i - prob.qLoad i - x.2.2.2.2.1 i = _
  simp only [Matrix.mulVec, dotProduct]

private lemma toNlp_eqCon_h {n m z ρ nAux nEq nIneq : ℕ} (prob : TscOpfProblem n m z ρ)
    (trans : SmoothTransmissionSpec n nAux nEq nIneq) (j : Fin m) :
    (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inr (Sum.inl j))) = fun x ↦
      x.2.2.1 j - min (prob.units j).hMax ((prob.units j).gMax - x.1 j) := rfl

private lemma toNlp_eqCon_trans {n m z ρ nAux nEq nIneq : ℕ} (prob : TscOpfProblem n m z ρ)
    (trans : SmoothTransmissionSpec n nAux nEq nIneq) (k : Fin nEq) :
    (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inr (Sum.inr k))) = fun x ↦
      trans.eqCon k x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := rfl

private lemma toNlp_ineqCon_trans {n m z ρ nAux nEq nIneq : ℕ} (prob : TscOpfProblem n m z ρ)
    (trans : SmoothTransmissionSpec n nAux nEq nIneq) (l : Fin nIneq) :
    (toNonlinearProgram prob trans).ineqCon
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) = fun x ↦
      trans.ineqCon l x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := rfl

/-! ### 1. Intended-Domain Proposition 1, Input D, Active Search, and Smooth NLP KKT Witness -/

/-- Canonical 2-bus lossless polar AC transmission grid (`B_{01} = B_{10} = 1`, `v ∈ [0.9, 1.1]`)
for the non-degenerate Proposition 1, Input D, Active Search, and smooth NLP witness. -/
noncomputable def witnessTwoBusGrid : PolarAcGrid 2 where
  cond := 0
  susc := !![0, 1; 1, 0]
  vMin := fun _ ↦ 9 / 10
  vMax := fun _ ↦ 11 / 10

private noncomputable def witnessInputDCls : SectionVClassifier 3 1 1 where
  w1 := !![1, 1, 1]; b1 := ![-3]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

private noncomputable def witnessInputDProb : TscOpfProblem 2 2 1 1 where
  units j :=
    if j = 0 then
      { gMin := 0, gMax := 3, rMin := -2, rMax := 2, hMax := 4, cost := quadCost 0 }
    else
      { gMin := 0, gMax := 5, rMin := -2, rMax := 2, hMax := 1, cost := quadCost 0 }
  busOf j := j
  zoneOfBus _ := 0
  genBusMat := busIncidenceMatrix (fun j : Fin 2 ↦ j)
  zoneMat := systemZoneMatrix 2
  pLoad := ![1, 2]
  qLoad := ![1, 1]
  transmissionSet := polarAcTransmissionSet witnessTwoBusGrid
  stabilityMap _ _ _ _ zh p _ := witnessInputDCls.eval ![p 0, p 1, zh 0]
  threshold := ![1 / 2]

private lemma witnessInputDCls_eval_deriv (p : Fin 2 → ℝ) (zh : Fin 1 → ℝ)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hzh : zh 0 = 3) :
    witnessInputDCls.eval ![p 0, p 1, zh 0] = 1 / 2 ∧
      ∀ col : Fin 3,
        deriv (fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, zh 0] col t))
          (![p 0, p 1, zh 0] col) = 1 / 8 := by
  have hz1 : (witnessInputDCls.w1 *ᵥ ![p 0, p 1, zh 0] + witnessInputDCls.b1) 0 = 0 := by
    simp [witnessInputDCls, hp0, hp1, hzh]
  obtain ⟨heval, hderiv⟩ := sectionVClassifier11_eval_and_deriv witnessInputDCls
    ![p 0, p 1, zh 0] hz1 rfl rfl rfl
  refine ⟨heval, fun col ↦ ?_⟩
  have hc := hderiv col
  fin_cases col <;> simp [witnessInputDCls] at hc ⊢ <;> linarith

private lemma witnessTwoBusGrid_transMem :
    ((![0, 0] : Fin 2 → ℝ), (![-1, -1] : Fin 2 → ℝ)) ∈
      polarAcTransmissionSet witnessTwoBusGrid := by
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨v, θ,
    fun i ↦ ⟨by norm_num [witnessTwoBusGrid, v], by norm_num [witnessTwoBusGrid, v]⟩, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [witnessTwoBusGrid, polarAcRealInjection_apply, v, θ]
  · ext i; fin_cases i <;>
      simp [witnessTwoBusGrid, polarAcReactiveInjection_apply, Fin.sum_univ_two, v, θ]

private lemma update_append_castAdd {n : ℕ} (v θ : Fin n → ℝ) (s : Fin n) (t : ℝ) :
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.castAdd n s) t (Fin.castAdd n i')) =
      Function.update v s t ∧
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.castAdd n s) t (Fin.natAdd n i')) = θ := by
  refine ⟨funext fun i' ↦ ?_, funext fun i' ↦ ?_⟩
  · by_cases hi : i' = s
    · subst hi; simp
    · have hne : Fin.castAdd n i' ≠ Fin.castAdd n s :=
        fun h ↦ hi (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))
      rw [Function.update_of_ne hne, Fin.append_left, Function.update_of_ne hi]
  · rw [Function.update_of_ne ?_, Fin.append_right]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega

private lemma update_append_natAdd {n : ℕ} (v θ : Fin n → ℝ) (s : Fin n) (t : ℝ) :
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.natAdd n s) t (Fin.castAdd n i')) = v ∧
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.natAdd n s) t (Fin.natAdd n i')) =
      Function.update θ s t := by
  refine ⟨funext fun i' ↦ ?_, funext fun i' ↦ ?_⟩
  · rw [Function.update_of_ne ?_, Fin.append_left]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · by_cases hi : i' = s
    · subst hi; simp
    · have hne : Fin.natAdd n i' ≠ Fin.natAdd n s :=
        fun h ↦ hi (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))
      rw [Function.update_of_ne hne, Fin.append_right, Function.update_of_ne hi]

private lemma polarAc_twoBus_eqCon_deriv_u (s : Fin 2) (k : Fin (2 + 2))
    (p q : Fin 2 → ℝ) :
    (deriv (fun t : ℝ ↦
      (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
        (Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
          (Fin.castAdd 2 s) t)) 1 =
      Fin.addCases (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) k) ∧
    (deriv (fun t : ℝ ↦
      (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
        (Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
          (Fin.natAdd 2 s) t)) 0 =
      Fin.addCases (fun i : Fin 2 ↦ if i = s then (-1 : ℝ) else 1)
        (fun _ : Fin 2 ↦ (0 : ℝ)) k) := by
  refine ⟨?_, ?_⟩
  · induction k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]; simp_rw [polarAcSpec_eqCon_left]
      have hre : (fun t : ℝ ↦ p i - polarAcRealInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.natAdd 2 i')) i) = fun _ ↦ p i := by
        ext t
        rw [(update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases i <;> simp [witnessTwoBusGrid, polarAcRealInjection_apply]
      rw [hre, deriv_const]
    | right i =>
      rw [Fin.addCases_right]; simp_rw [polarAcSpec_eqCon_right]
      have him : (fun t : ℝ ↦ q i - polarAcReactiveInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.natAdd 2 i')) i) = fun t ↦ q i + t := by
        ext t
        rw [(update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases s <;> fin_cases i <;>
          simp [witnessTwoBusGrid, polarAcReactiveInjection_apply, Fin.sum_univ_two]
      rw [him]; exact ((hasDerivAt_id (1 : ℝ)).const_add (q i)).deriv
  · induction k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]; simp_rw [polarAcSpec_eqCon_left]
      have hre : (fun t : ℝ ↦ p i - polarAcRealInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.natAdd 2 i')) i) =
          fun t ↦ p i - (if i = s then Real.sin t else -Real.sin t) := by
        ext t
        rw [(update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases s <;> fin_cases i <;>
          simp [witnessTwoBusGrid, polarAcRealInjection_apply, Fin.sum_univ_two]
      rw [hre]
      by_cases his : i = s
      · subst his; simp [((Real.hasDerivAt_sin 0).const_sub (p i)).deriv]
      · simp only [his, ↓reduceIte]
        rw [show (fun t : ℝ ↦ p i - -Real.sin t) = fun t ↦ p i + Real.sin t from by ext t; ring]
        simp [((Real.hasDerivAt_sin 0).const_add (p i)).deriv]
    | right i =>
      rw [Fin.addCases_right]; simp_rw [polarAcSpec_eqCon_right]
      have him : (fun t : ℝ ↦ q i - polarAcReactiveInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.natAdd 2 i')) i) =
          fun t ↦ q i + Real.cos t := by
        ext t
        rw [(update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases s <;> fin_cases i <;>
          simp [witnessTwoBusGrid, polarAcReactiveInjection_apply, Fin.sum_univ_two]
      rw [him]; simp [((Real.hasDerivAt_cos 0).const_add (q i)).deriv]

/-- **Non-degenerate intended-domain witness for Proposition 1, Input D, Active Search OPF,
and the smooth NLP KKT bridge (`arXiv:2502.01844`)**:
there exists a 2-bus, 2-generator lossless Polar AC grid (`PolarAcGrid 2`), a 2-hidden-layer
`tanh`–`softplus`–`sigmoid` classifier (`SectionVClassifier 3 1 1`) with Input D features
`(p, 1ᵀ h)`, strictly convex quadratic generator costs, one generator strictly on the headroom
branch (`θ_0 = 1`) and one strictly on the maximum-reserve branch (`θ_1 = 0`), a strictly positive
system-wide reserve price `α_0 = α_1 = 1 > 0`, and a feasible dispatch `(g, r, h, p, q, u)` that is:
1. A full smooth-transmission KKT point (`IsSmoothTscOpfKktPoint`),
2. An equivalent KKT point of the lifted NLP (`Optimization.NonlinearProgram.IsKKTPoint`),
3. Globally profit-maximizing for every generator (`IsProfitMaxOptimal`), and
4. Globally optimal for Active Search OPF (`IsActiveSearchOptimal`) with zero uncertainty
   objective. -/
theorem exists_intendedDomain_prop1_witness :
    ∃ (prob : TscOpfProblem 2 2 1 1)
      (g r h : Fin 2 → ℝ) (p q : Fin 2 → ℝ) (u : Fin (2 + 2) → ℝ)
      (mult : TscOpfKktMultipliers 2 2 1)
      (tauEq : Fin (2 + 2) → ℝ) (tauIneq : Fin (2 + 2) → ℝ)
      (nlpMu : Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin (2 + 2) → ℝ)
      (nlpLam : Fin 1 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin (2 + 2) → ℝ),
      IsInputDFeatureMap prob.stabilityMap ∧
      (prob.units 0).gMax - g 0 < (prob.units 0).hMax ∧
      mult.clarkeWeight 0 = 1 ∧
      (prob.units 1).hMax < (prob.units 1).gMax - g 1 ∧
      mult.clarkeWeight 1 = 0 ∧
      0 < (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice ∧
      IsSmoothTscOpfKktPoint prob (polarAcTransmissionSpec witnessTwoBusGrid)
        g r h p q u mult tauEq tauIneq ∧
      (toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).IsKKTPoint
        (g, r, h, p, q, u) nlpMu nlpLam ∧
      (∀ j : Fin 2, IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j)) ∧
      IsActiveSearchOptimal prob g r h p q := by
  let prob := witnessInputDProb
  let g : Fin 2 → ℝ := ![1, 2]
  let r : Fin 2 → ℝ := ![0, 0]
  let h : Fin 2 → ℝ := ![2, 1]
  let p : Fin 2 → ℝ := ![0, 0]
  let q : Fin 2 → ℝ := ![-1, -1]
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  let u : Fin (2 + 2) → ℝ := Fin.append v θ
  let mult : TscOpfKktMultipliers 2 2 1 :=
    mkStdMultipliers ![2, 2] ![0, 0] 8 ![-1, -1] ![1, 0]
  let tauEq : Fin (2 + 2) → ℝ :=
    Fin.addCases (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))
  let tauIneq : Fin (2 + 2) → ℝ := fun _ ↦ 0
  have hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf :=
    isGeneratorBusMatrix_busIncidenceMatrix _
  have hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen :=
    isZoneMatrix_systemZoneMatrix 2
  have hfD : IsInputDFeatureMap prob.stabilityMap :=
    ⟨fun p' zh0 _ ↦ witnessInputDCls.eval ![p' 0, p' 1, zh0], fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hk0 : (prob.units 0).gMax - g 0 < (prob.units 0).hMax := by
    simp [prob, witnessInputDProb, g]; norm_num
  have hcw0 : mult.clarkeWeight 0 = 1 := rfl
  have hk1 : (prob.units 1).hMax < (prob.units 1).gMax - g 1 := by
    simp [prob, witnessInputDProb, g]; norm_num
  have hcw1 : mult.clarkeWeight 1 = 0 := rfl
  have hzm : prob.zoneMat *ᵥ h = ![3] := by
    ext k; rw [Fin.eq_zero k]
    simp [prob, witnessInputDProb, systemZoneMatrix_mulVec, Fin.sum_univ_two, h]; norm_num
  have hcls0 := witnessInputDCls_eval_deriv p ![3] rfl rfl rfl
  have hpartZH :
      partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 0 =
        1 / 8 := by
    rw [partialZH_def, hzm]
    have hfn : (fun t : ℝ ↦
        prob.stabilityMap g prob.pLoad r prob.qLoad
          (Function.update (![3] : Fin 1 → ℝ) 0 t) p 0) =
        fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, 3] 2 t) := by
      ext t; simp [prob, witnessInputDProb, update_vec2_eq]
    rw [hfn]
    simpa using hcls0.2 2
  have hAlpha :
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice = 1 := by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one]
    change partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 0 *
      mult.gamma 0 = 1
    rw [hpartZH]; norm_num [mult]
  have hAlphaPos :
      0 < (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice := by
    rw [hAlpha]; norm_num
  have htransMem : (p, q) ∈ prob.transmissionSet := witnessTwoBusGrid_transMem
  have hacFeas : prob.IsAcOpfFeasible g r h p q := by
    rw [TscOpfProblem.isAcOpfFeasible_iff]
    refine ⟨?_, ?_, fun j ↦ ?_, htransMem⟩
    · ext i; fin_cases i <;> dsimp <;>
        simp [prob, witnessInputDProb, g, p, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> dsimp <;>
        simp [prob, witnessInputDProb, r, q, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
    · fin_cases j <;>
        · rw [GeneratorUnit.mem_genFeasibleSet_iff]
          simp [prob, witnessInputDProb, g, r, h]; norm_num
  have htscFeas : prob.IsTscOpfFeasible g r h p q := by
    rw [TscOpfProblem.isTscOpfFeasible_iff]
    refine ⟨hacFeas, fun rIdx ↦ ?_⟩
    rw [Fin.eq_zero rIdx, hzm]
    change (1 / 2 : ℝ) ≤ witnessInputDCls.eval ![p 0, p 1, 3]
    rw [show witnessInputDCls.eval ![p 0, p 1, 3] = 1 / 2 from by simpa using hcls0.1]
  have hpartP : ∀ i : Fin 2,
      partialP prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 i =
        1 / 8 := by
    intro i
    rw [partialP_def, hzm]
    fin_cases i <;> dsimp
    · have hfn : (fun t : ℝ ↦
          prob.stabilityMap g prob.pLoad r prob.qLoad ![3] (Function.update p 0 t) 0) =
          fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, 3] 0 t) := by
        ext t; simp [prob, witnessInputDProb, update_vec3_eq_0]
      rw [hfn]; simpa [p] using hcls0.2 0
    · have hfn : (fun t : ℝ ↦
          prob.stabilityMap g prob.pLoad r prob.qLoad ![3] (Function.update p 1 t) 0) =
          fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, 3] 1 t) := by
        ext t; simp [prob, witnessInputDProb, update_vec3_eq_1]
      rw [hfn]; simpa [p] using hcls0.2 1
  have hzd : ∀ rIdx : Fin 1,
      DifferentiableAt ℝ
        (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    rw [Fin.eq_zero rIdx]
    have hpi : DifferentiableAt ℝ
        (fun zh' : Fin 1 → ℝ ↦ ![p 0, p 1, zh' 0]) (prob.zoneMat *ᵥ h) := by
      rw [differentiableAt_pi]
      intro idx
      fin_cases idx
      · exact differentiableAt_const (p 0)
      · exact differentiableAt_const (p 1)
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
    rw [show (fun zh' : Fin 1 → ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p 0) =
        witnessInputDCls.eval ∘ (fun zh' : Fin 1 → ℝ ↦ ![p 0, p 1, zh' 0]) from rfl]
    exact (witnessInputDCls.differentiable _).comp (prob.zoneMat *ᵥ h) hpi
  have hkkt : IsTscOpfKktPoint prob g r h p q mult := by
    refine ⟨htscFeas, fun rIdx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun rIdx ↦ ?_, fun j ↦ ?_,
      fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.eq_zero rIdx]; norm_num [mult]
    · fin_cases j <;> simp [mult]
    · fin_cases j
      · refine ⟨by simp [mult], by simp [mult], fun hlt ↦ ?_, fun _ ↦ rfl⟩
        exfalso; simp [prob, witnessInputDProb, g] at hlt; linarith
      · refine ⟨by simp [mult], by simp [mult], fun _ ↦ rfl, fun hlt ↦ ?_⟩
        exfalso; simp [prob, witnessInputDProb, g] at hlt; linarith
    · rw [Fin.eq_zero rIdx, hzm]
      change mult.gamma 0 * (witnessInputDCls.eval ![p 0, p 1, 3] - 1 / 2) = 0
      rw [show witnessInputDCls.eval ![p 0, p 1, 3] = 1 / 2 from by simpa using hcls0.1,
        sub_self, mul_zero]
    · fin_cases j <;> simp [mult]
    · rw [hM.transpose_mulVec_apply]
      have hG0 :
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j = 0 :=
        hfD.isBusZonalFeatureMap.partialG_eq_zero
          g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j
      simp only [Fin.sum_univ_one, hG0, mul_zero, sub_zero]
      dsimp [prob, witnessInputDProb]
      rw [partialCostG_cond_unit, partialCostG_quadCost]
      fin_cases j <;> simp [g, mult]; norm_num
    · rw [hM.transpose_mulVec_apply]
      have hR0 :
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j = 0 :=
        hfD.isBusZonalFeatureMap.partialR_eq_zero
          g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j
      simp only [Fin.sum_univ_one, hR0, mul_zero, sub_zero]
      dsimp [prob, witnessInputDProb]
      rw [partialCostR_cond_unit, partialCostR_quadCost]
      fin_cases j <;> simp [r, mult]
    · simp only [Fin.sum_univ_one]
      rw [deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r prob.qLoad h p 0
        (hzd 0) j, Fin.eq_zero (prob.zoneOfGen j), hpartZH]
      fin_cases j <;> norm_num [mult]
  have hsmooth : IsSmoothTscOpfKktPoint prob (polarAcTransmissionSpec witnessTwoBusGrid)
      g r h p q u mult tauEq tauIneq := by
    have hineq0 : ∀ φ : Fin (2 + 2) → ℝ, (∑ l : Fin (2 + 2), tauIneq l * φ l) = 0 :=
      fun φ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [tauIneq]
    refine ⟨hkkt, fun k ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩
    · induction k using Fin.addCases with
      | left i =>
        rw [polarAcSpec_eqCon_left,
          show (fun j : Fin 2 ↦ u (Fin.castAdd 2 j)) = v from funext (Fin.append_left v θ),
          show (fun j : Fin 2 ↦ u (Fin.natAdd 2 j)) = θ from funext (Fin.append_right v θ)]
        fin_cases i <;> simp [p, witnessTwoBusGrid, polarAcRealInjection_apply, v, θ]
      | right i =>
        rw [polarAcSpec_eqCon_right,
          show (fun j : Fin 2 ↦ u (Fin.castAdd 2 j)) = v from funext (Fin.append_left v θ),
          show (fun j : Fin 2 ↦ u (Fin.natAdd 2 j)) = θ from funext (Fin.append_right v θ)]
        fin_cases i <;> simp [q, witnessTwoBusGrid, polarAcReactiveInjection_apply, v, θ]
    · induction l using Fin.addCases with
      | left i =>
        rw [polarAcSpec_ineqCon_left]; dsimp [u]; simp only [Fin.append_left]
        exact ⟨by norm_num [v, witnessTwoBusGrid], le_rfl, zero_mul _⟩
      | right i =>
        rw [polarAcSpec_ineqCon_right]; dsimp [u]; simp only [Fin.append_left]
        exact ⟨by norm_num [v, witnessTwoBusGrid], le_rfl, zero_mul _⟩
    · simp only [Fin.sum_univ_one, hpartP i]; rw [hineq0 _, sub_zero]
      have heqSum : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
          (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k (Function.update p i t) q u)
          (p i)) = 1 := by
        rw [Fin.sum_univ_add]
        simp only [tauEq, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero,
          Fin.addCases_left, one_mul]
        simp_rw [polarAcSpec_eqCon_left]
        have hleft : ∀ k' : Fin 2, deriv (fun t : ℝ ↦ Function.update p i t k' -
            polarAcRealInjection witnessTwoBusGrid
              (fun j' ↦ u (Fin.castAdd 2 j')) (fun j' ↦ u (Fin.natAdd 2 j')) k') (p i) =
            if k' = i then 1 else 0 := fun k' ↦ by
          by_cases hki : k' = i
          · subst hki; simp only [↓reduceIte, Function.update_self]
            exact ((hasDerivAt_id (p k')).sub_const
              (polarAcRealInjection witnessTwoBusGrid
                (fun j' ↦ u (Fin.castAdd 2 j')) (fun j' ↦ u (Fin.natAdd 2 j')) k')).deriv
          · simp only [hki, ↓reduceIte, Function.update_of_ne hki]; rw [deriv_const]
        simp_rw [hleft]; simp
      rw [heqSum]; fin_cases i <;> norm_num [mult]
    · have heq0 : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
          (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p (Function.update q i t) u)
          (q i)) = 0 := by
        rw [Fin.sum_univ_add]
        have hright : (∑ k' : Fin 2, tauEq (Fin.natAdd 2 k') * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.natAdd 2 k') p
              (Function.update q i t) u) (q i)) = 0 :=
          Finset.sum_eq_zero fun k' _ ↦ by dsimp [tauEq]; rw [Fin.addCases_right, zero_mul]
        have hleft : (∑ k' : Fin 2, tauEq (Fin.castAdd 2 k') * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.castAdd 2 k') p
              (Function.update q i t) u) (q i)) = 0 :=
          Finset.sum_eq_zero fun k' _ ↦ by
            simp_rw [polarAcSpec_eqCon_left]; rw [deriv_const, mul_zero]
        rw [hleft, hright, add_zero]
      rw [heq0, hineq0 _, sub_zero, sub_zero]; fin_cases i <;> simp [mult]
    · rw [hineq0 _, sub_zero]
      induction s using Fin.addCases with
      | left j =>
        rw [show u (Fin.castAdd 2 j) = 1 from Fin.append_left v θ j]
        have heq0 : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
              (Function.update u (Fin.castAdd 2 j) t)) 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          dsimp [u]; rw [(polarAc_twoBus_eqCon_deriv_u j k p q).1]
          induction k using Fin.addCases with
          | left i => rw [Fin.addCases_left]; simp
          | right i => dsimp [tauEq]; rw [Fin.addCases_right, Fin.addCases_right]; simp
        rw [heq0, neg_zero]
      | right j =>
        rw [show u (Fin.natAdd 2 j) = 0 from Fin.append_right v θ j]
        have heq0 : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
              (Function.update u (Fin.natAdd 2 j) t)) 0) = 0 := by
          rw [Fin.sum_univ_add]
          have hright : (∑ k' : Fin 2, tauEq (Fin.natAdd 2 k') * deriv (fun t : ℝ ↦
              (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.natAdd 2 k') p q
                (Function.update u (Fin.natAdd 2 j) t)) 0) = 0 :=
            Finset.sum_eq_zero fun k' _ ↦ by dsimp [tauEq]; rw [Fin.addCases_right, zero_mul]
          have hleft : (∑ k' : Fin 2, tauEq (Fin.castAdd 2 k') * deriv (fun t : ℝ ↦
              (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.castAdd 2 k') p q
                (Function.update u (Fin.natAdd 2 j) t)) 0) = 0 := by
            have hterm : ∀ k' : Fin 2, tauEq (Fin.castAdd 2 k') * deriv (fun t : ℝ ↦
                (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.castAdd 2 k') p q
                  (Function.update u (Fin.natAdd 2 j) t)) 0 =
                if k' = j then (-1 : ℝ) else 1 := fun k' ↦ by
              dsimp [u]; rw [(polarAc_twoBus_eqCon_deriv_u j (Fin.castAdd 2 k') p q).2]
              dsimp [tauEq]; rw [Fin.addCases_left, one_mul, Fin.addCases_left]
            simp_rw [hterm]; fin_cases j <;> simp [Fin.sum_univ_two]
          rw [hleft, hright, add_zero]
        rw [heq0, neg_zero]
  let x0 : SmoothTscOpfState 2 2 (2 + 2) := (g, r, h, p, q, u)
  have hkink : ∀ j : Fin 2, (prob.units j).hMax ≠ (prob.units j).gMax - g j := fun j ↦ by
    fin_cases j <;> [exact hk0.ne'; exact hk1.ne]
  have hobjDiff : DifferentiableAt ℝ
      (toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).obj x0 := by
    rw [toNlp_obj]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hcost : (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦ (prob.units j).cost (y.1 j) (y.2.1 j)) =
        fun y ↦ quadCost 0 (y.1 j) (y.2.1 j) := by fin_cases j <;> rfl
    rw [hcost]
    exact (quadCost_differentiableAt 0 (g j) (r j)).comp x0
      ((diffAt_state_g x0 j).prodMk (diffAt_state_r x0 j))
  have hstabDiff : DifferentiableAt ℝ
      (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
        prob.stabilityMap y.1 prob.pLoad y.2.1 prob.qLoad (prob.zoneMat *ᵥ y.2.2.1)
          y.2.2.2.1 0) x0 := by
    have hinp : DifferentiableAt ℝ (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
        ![y.2.2.2.1 0, y.2.2.2.1 1, (prob.zoneMat *ᵥ y.2.2.1) 0]) x0 := by
      rw [differentiableAt_pi]; intro idx; fin_cases idx
      · exact diffAt_state_p x0 0
      · exact diffAt_state_p x0 1
      · simp only [prob, witnessInputDProb, systemZoneMatrix_mulVec, Fin.sum_univ_two]
        exact (diffAt_state_h x0 0).add (diffAt_state_h x0 1)
    rw [show (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
          prob.stabilityMap y.1 prob.pLoad y.2.1 prob.qLoad (prob.zoneMat *ᵥ y.2.2.1)
            y.2.2.2.1 0) =
        witnessInputDCls.eval ∘ (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
          ![y.2.2.2.1 0, y.2.2.2.1 1, (prob.zoneMat *ᵥ y.2.2.1) 0]) from rfl]
    exact (witnessInputDCls.differentiable _).comp x0 hinp
  have hvMap : DifferentiableAt ℝ (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
      (fun i : Fin 2 ↦ y.2.2.2.2.2 (Fin.castAdd 2 i),
       fun i : Fin 2 ↦ y.2.2.2.2.2 (Fin.natAdd 2 i))) x0 :=
    (differentiableAt_pi.2 fun i ↦ diffAt_state_u x0 (Fin.castAdd 2 i)).prodMk
      (differentiableAt_pi.2 fun i ↦ diffAt_state_u x0 (Fin.natAdd 2 i))
  have heqDiff : ∀ idx,
      DifferentiableAt ℝ
        ((toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).eqCon idx) x0 := by
    rintro (i | i | j | k)
    · rw [toNlp_eqCon_p]
      exact ((DifferentiableAt.fun_sum fun j _ ↦
        (diffAt_state_g x0 j).const_mul _).sub (differentiableAt_const _)).sub
        (diffAt_state_p x0 i)
    · rw [toNlp_eqCon_q]
      exact ((DifferentiableAt.fun_sum fun j _ ↦
        (diffAt_state_r x0 j).const_mul _).sub (differentiableAt_const _)).sub
        (diffAt_state_q x0 i)
    · rw [toNlp_eqCon_h]
      have hmin : DifferentiableAt ℝ
          (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
            min (prob.units j).hMax ((prob.units j).gMax - y.1 j)) x0 := by
        have hc : Continuous (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
            (prob.units j).gMax - y.1 j) := by fun_prop
        rcases lt_or_gt_of_ne (hkink j) with hlt | hgt
        · exact ((Filter.EventuallyEq.differentiableAt_iff
            (by filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds (by simpa using hlt)]
                with y hy; exact min_eq_left hy.le)).mpr (differentiableAt_const _))
        · exact ((Filter.EventuallyEq.differentiableAt_iff
            (by filter_upwards [(isOpen_Iio.preimage hc).mem_nhds (by simpa using hgt)]
                with y hy; exact min_eq_right hy.le)).mpr
            ((differentiableAt_const _).sub (diffAt_state_g x0 j)))
      exact (diffAt_state_h x0 j).sub hmin
    · rw [toNlp_eqCon_trans]
      induction k using Fin.addCases with
      | left i =>
        simp_rw [polarAcSpec_eqCon_left]
        exact (diffAt_state_p x0 i).sub
          ((contDiff_polarAcRealInjection witnessTwoBusGrid i).differentiable
            (by decide) _ |>.comp x0 hvMap)
      | right i =>
        simp_rw [polarAcSpec_eqCon_right]
        exact (diffAt_state_q x0 i).sub
          ((contDiff_polarAcReactiveInjection witnessTwoBusGrid i).differentiable
            (by decide) _ |>.comp x0 hvMap)
  have hineqDiff : ∀ idx,
      DifferentiableAt ℝ
        ((toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).ineqCon idx)
        x0 := by
    rintro (rIdx | j | j | j | j | j | l)
    · rw [Fin.eq_zero rIdx]; exact hstabDiff.sub (differentiableAt_const _)
    · exact (diffAt_state_g x0 j).sub (differentiableAt_const _)
    · exact (differentiableAt_const _).sub (diffAt_state_g x0 j)
    · exact (diffAt_state_r x0 j).sub (differentiableAt_const _)
    · exact (differentiableAt_const _).sub (diffAt_state_r x0 j)
    · exact diffAt_state_h x0 j
    · rw [toNlp_ineqCon_trans]
      induction l using Fin.addCases with
      | left i =>
        simp_rw [polarAcSpec_ineqCon_left]
        exact (diffAt_state_u x0 (Fin.castAdd 2 i)).sub (differentiableAt_const _)
      | right i =>
        simp_rw [polarAcSpec_ineqCon_right]
        exact (differentiableAt_const _).sub (diffAt_state_u x0 (Fin.castAdd 2 i))
  obtain ⟨nlpMu, nlpLam, hnlp⟩ :=
    (isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint prob (polarAcTransmissionSpec witnessTwoBusGrid)
      (feasibleSet_polarAcTransmissionSpec witnessTwoBusGrid).symm hkink hobjDiff heqDiff
      hineqDiff).1 ⟨mult, tauEq, tauIneq, hsmooth⟩
  have hprofit := hsmooth.incentiveAlignment hM hZ hzd
    (fun j ↦ by fin_cases j <;> exact quadCost_convexOn 0)
    (fun j ↦ by fin_cases j <;> exact quadCost_differentiableAt 0 (g _) (r _))
    (fun j ↦ by
      rw [IsInputDFeatureMap.systemWideReservePrice prob g r h p mult.lambda mult.mu mult.gamma j 0]
      exact hAlphaPos.le)
  have hasOpt : IsActiveSearchOptimal prob g r h p q := by
    refine isActiveSearchOptimal_of_eq_half prob hacFeas ?_; rw [hzm]; exact hcls0.1
  exact ⟨prob, g, r, h, p, q, u, mult, tauEq, tauIneq, nlpMu, nlpLam,
    hfD, hk0, hcw0, hk1, hcw1, hAlphaPos, hsmooth, hnlp, hprofit, hasOpt⟩

/-! ### 2. Intended-Domain Active Search and Active Sampling Trace Witness -/

/-- **Intended-domain witness for Active Search OPF and Algorithm 1 (`arXiv:2502.01844`,
Section IV & V-C)**:
on the 2-bus lossless Polar AC network `witnessTwoBusGrid` with Input D `SectionVClassifier 3 1 1`
surrogate `witnessInputDCls`, there exists a 2-iteration, batch-size-2 `ActiveSamplingTrace`
whose iteration-1 (`k = 0`) samples solve AC-OPF and whose iteration-2 (`k = 1`) active-search
samples achieve exact zero active-search uncertainty (`activeSearchObj = 0`,
`IsActiveSearchOptimal`) across four pairwise distinct load draws, with every sample AC-OPF
feasible (`trace.all_acOpfFeasible`) and accumulated dataset cardinality
`(trace.dataset (Fin.last 2)).card = 4` (`trace.card_dataset_full`). -/
theorem exists_intendedDomain_activeSamplingTrace_witness :
    ∃ (baseProb : TscOpfProblem 2 2 1 1) (cls : SectionVClassifier 3 1 1)
      (trace : ActiveSamplingTrace baseProb 2 2),
      baseProb.transmissionSet = polarAcTransmissionSet witnessTwoBusGrid ∧
      (∀ k g d r l zh p,
        trace.surrogate k g d r l zh p = ![cls.eval ![p 0, p 1, zh 0]]) ∧
      IsInputDFeatureMap baseProb.stabilityMap ∧
      Function.Injective (fun idx : Fin 2 × Fin 2 ↦ trace.batch idx.1 idx.2) ∧
      (∀ (k : Fin 2) (sIdx : Fin 2),
        let samp := trace.batch k sIdx
        (samp.toProblem baseProb).IsAcOpfFeasible
          samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus) ∧
      (∀ sIdx : Fin 2,
        let samp := trace.batch ⟨1, by decide⟩ sIdx
        let prob1 : TscOpfProblem 2 2 1 1 :=
          { (samp.toProblem baseProb) with stabilityMap := trace.surrogate 1 }
        IsActiveSearchOptimal prob1 samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus ∧
        activeSearchObj prob1 samp.gGen samp.rGen samp.hRes samp.pBus = 0) ∧
      (trace.dataset (Fin.last 2)).card = 4 := by
  let mkSample : Fin 2 → Fin 2 → ActiveSamplePoint 2 2 := fun k sIdx ↦
    let load1 : ℝ := 1 + (2 * k.1 + sIdx.1 : ℝ)
    { gGen := ![1, load1], rGen := ![0, 0], hRes := ![2, 1], pBus := ![0, 0], qBus := ![-1, -1],
      dLoad := ![1, load1], lLoad := ![1, 1], stableLabel := true }
  have hac : ∀ (k sIdx : Fin 2),
      ((mkSample k sIdx).toProblem witnessInputDProb).IsAcOpfFeasible
        (mkSample k sIdx).gGen (mkSample k sIdx).rGen (mkSample k sIdx).hRes
        (mkSample k sIdx).pBus (mkSample k sIdx).qBus := fun k sIdx ↦ by
    rw [TscOpfProblem.isAcOpfFeasible_iff]
    refine ⟨?_, ?_, fun j ↦ ?_, witnessTwoBusGrid_transMem⟩
    · ext i; fin_cases i
      · change (mkSample k sIdx).dLoad 0 -
          (witnessInputDProb.genBusMat *ᵥ (mkSample k sIdx).gGen) 0 +
          (mkSample k sIdx).pBus 0 = 0
        simp [mkSample, witnessInputDProb, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
      · change (mkSample k sIdx).dLoad 1 -
          (witnessInputDProb.genBusMat *ᵥ (mkSample k sIdx).gGen) 1 +
          (mkSample k sIdx).pBus 1 = 0
        simp [mkSample, witnessInputDProb, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i
      · change (mkSample k sIdx).lLoad 0 -
          (witnessInputDProb.genBusMat *ᵥ (mkSample k sIdx).rGen) 0 +
          (mkSample k sIdx).qBus 0 = 0
        simp [mkSample, witnessInputDProb, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
      · change (mkSample k sIdx).lLoad 1 -
          (witnessInputDProb.genBusMat *ᵥ (mkSample k sIdx).rGen) 1 +
          (mkSample k sIdx).qBus 1 = 0
        simp [mkSample, witnessInputDProb, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
    · fin_cases j <;>
        change ((mkSample k sIdx).gGen _, (mkSample k sIdx).rGen _, (mkSample k sIdx).hRes _) ∈
          (witnessInputDProb.units _).genFeasibleSet <;>
        rw [GeneratorUnit.mem_genFeasibleSet_iff] <;>
        fin_cases k <;> fin_cases sIdx <;> simp [mkSample, witnessInputDProb] <;> norm_num
  have hstabEq : ∀ (k sIdx : Fin 2),
      witnessInputDCls.eval
        ![(mkSample k sIdx).pBus 0, (mkSample k sIdx).pBus 1,
          (witnessInputDProb.zoneMat *ᵥ (mkSample k sIdx).hRes) 0] = 1 / 2 := fun k sIdx ↦ by
    have hzm : witnessInputDProb.zoneMat *ᵥ (mkSample k sIdx).hRes = ![3] := by
      ext idx; rw [Fin.eq_zero idx]
      simp [witnessInputDProb, mkSample, systemZoneMatrix_mulVec, Fin.sum_univ_two]; norm_num
    rw [hzm]
    exact (witnessInputDCls_eval_deriv ![0, 0] ![3] rfl rfl rfl).1
  let trace : ActiveSamplingTrace witnessInputDProb 2 2 :=
    { surrogate := fun _ _ _ _ _ zh p ↦ ![witnessInputDCls.eval ![p 0, p 1, zh 0]]
      batch := mkSample
      sample_spec := fun k sIdx ↦ by
        split_ifs with hk
        · exact hac k sIdx
        · exact isActiveSearchOptimal_of_eq_half _ (hac k sIdx) (hstabEq k sIdx) }
  have hinj : Function.Injective (fun idx : Fin 2 × Fin 2 ↦ trace.batch idx.1 idx.2) := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h
    have hd := congrArg (fun s : ActiveSamplePoint 2 2 ↦ s.dLoad 1) h
    fin_cases k₁ <;> fin_cases s₁ <;> fin_cases k₂ <;> fin_cases s₂ <;>
      simp [trace, mkSample] at hd ⊢ <;> norm_num at hd
  refine ⟨witnessInputDProb, witnessInputDCls, trace, rfl, fun _ _ _ _ _ _ _ ↦ rfl,
    ⟨fun p' zh0 _ ↦ witnessInputDCls.eval ![p' 0, p' 1, zh0], fun _ _ _ _ _ _ _ ↦ rfl⟩,
    hinj, fun k sIdx ↦ trace.all_acOpfFeasible k sIdx, fun sIdx ↦ ?_,
    trace.card_dataset_full hinj⟩
  have hspec1 := trace.sample_spec ⟨1, by decide⟩ sIdx
  change IsActiveSearchOptimal _ _ _ _ _ _ at hspec1
  exact ⟨hspec1, (activeSearchObj_eq_zero_iff _ _ _ _ _).2 (hstabEq ⟨1, by decide⟩ sIdx)⟩

/-! ### 3. Discriminatory Pricing Witnesses Under Input B and Input A -/

private noncomputable def discRealCls : SectionVClassifier 3 1 1 where
  w1 := !![1, 2, -3]; b1 := ![3]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

private noncomputable def discReactCls : SectionVClassifier 6 1 1 where
  w1 := !![1, 1, -1, 1, 3, 0]
  b1 := ![0]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

/-- **Discriminatory real and reactive pricing witnesses for co-located generators**:
at the exact same bus (`busOf 0 = busOf 1 = 0`) on a Polar AC network with a 2-hidden-layer
`SectionVClassifier`:
1. Under **Input B** (`(g, d)`), two co-located generators can receive strictly different
   real-power prices `π_0 ≠ π_1`, and
2. Under **Input A** (`(g, d, r, l)`), two co-located generators can receive strictly different
   reactive-power prices `σ_0 ≠ σ_1`. -/
theorem exists_discriminatory_pricing_witness :
    (∃ (probB : TscOpfProblem 1 2 1 1) (g r h : Fin 2 → ℝ) (p q : Fin 1 → ℝ)
        (mult : TscOpfKktMultipliers 1 2 1),
      IsInputBFeatureMap probB.stabilityMap ∧
      probB.busOf 0 = probB.busOf 1 ∧
      IsTscOpfKktPoint probB g r h p q mult ∧
      (tscOpfGeneratorPrices probB g r h p mult.lambda mult.mu mult.gamma 0).realPrice ≠
        (tscOpfGeneratorPrices probB g r h p mult.lambda mult.mu mult.gamma 1).realPrice) ∧
    (∃ (probA : TscOpfProblem 1 2 1 1) (g r h : Fin 2 → ℝ) (p q : Fin 1 → ℝ)
        (mult : TscOpfKktMultipliers 1 2 1),
      probA.busOf 0 = probA.busOf 1 ∧
      IsTscOpfKktPoint probA g r h p q mult ∧
      (tscOpfGeneratorPrices probA g r h p mult.lambda mult.mu mult.gamma 0).reactivePrice ≠
        (tscOpfGeneratorPrices probA g r h p mult.lambda mult.mu mult.gamma 1).reactivePrice) := by
  let g : Fin 2 → ℝ := ![1, 1]
  let r : Fin 2 → ℝ := ![0, 0]
  let h : Fin 2 → ℝ := ![1, 1]
  let p : Fin 1 → ℝ := ![0]
  let q : Fin 1 → ℝ := ![0]
  let d : Fin 1 → ℝ := ![2]
  let l : Fin 1 → ℝ := ![0]
  let unitB : Fin 2 → GeneratorUnit := fun j ↦
    if j = 0 then
      { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 1, cost := quadCost 0 }
    else
      { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 1, cost := quadCost 1 }
  let probB : TscOpfProblem 1 2 1 1 :=
    { units := unitB
      busOf := fun _ ↦ 0
      zoneOfBus := fun _ ↦ 0
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1))
      zoneMat := systemZoneMatrix 2
      pLoad := d
      qLoad := l
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid
      stabilityMap := fun g' d' _ _ _ _ _ ↦ discRealCls.eval ![g' 0, g' 1, d' 0]
      threshold := ![1 / 2] }
  let multB : TscOpfKktMultipliers 1 2 1 :=
    mkStdMultipliers ![0] ![0] 8 ![0, 0] ![0, 0]
  have hzB : (discRealCls.w1 *ᵥ ![g 0, g 1, d 0] + discRealCls.b1) 0 = 0 := by
    simp [discRealCls, g, d]; norm_num
  have hclsB := sectionVClassifier11_eval_and_deriv discRealCls ![g 0, g 1, d 0] hzB rfl rfl rfl
  have hpGB : ∀ j : Fin 2,
      partialG probB.stabilityMap g d r l (probB.zoneMat *ᵥ h) p 0 j =
        if j = 0 then 1 / 8 else 1 / 4 := by
    intro j; rw [partialG_def]; fin_cases j <;> dsimp
    · rw [show (fun t : ℝ ↦
          probB.stabilityMap (Function.update g 0 t) d r l (probB.zoneMat *ᵥ h) p 0) =
          fun t : ℝ ↦ discRealCls.eval (Function.update ![g 0, g 1, d 0] 0 t) from
          funext fun t ↦ by simp [probB, update_vec3_eq_0]]
      simpa [g, discRealCls] using hclsB.2 0
    · rw [show (fun t : ℝ ↦
          probB.stabilityMap (Function.update g 1 t) d r l (probB.zoneMat *ᵥ h) p 0) =
          fun t : ℝ ↦ discRealCls.eval (Function.update ![g 0, g 1, d 0] 1 t) from
          funext fun t ↦ by simp [probB, update_vec3_eq_1]]
      have hd1 := hclsB.2 1; simp [discRealCls, g] at hd1 ⊢; linarith
  have hkktB : IsTscOpfKktPoint probB g r h p q multB := by
    refine twoGenOneBus_isTscOpfKktPoint probB g r h ![0] ![0] 8 ![0, 0] ![0, 0] rfl rfl rfl
      (by simp [g, probB, d]; norm_num) (by simp [r, probB, l])
      (fun j ↦ by
        fin_cases j <;>
          (rw [GeneratorUnit.mem_genFeasibleSet_iff]; simp [probB, unitB, g, r, h]; norm_num))
      hclsB.1 (by norm_num)
      (fun j ↦ Or.inr ⟨by fin_cases j <;> simp [probB, unitB, g] <;> norm_num,
        by fin_cases j <;> rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [hpGB j]; dsimp [probB, unitB]; rw [partialCostG_cond_unit]
      fin_cases j <;> simp [partialCostG_quadCost, g]; norm_num
    · rw [partialR_eq_zero_of_indep (fun _ _ ↦ rfl) j]
      dsimp [probB, unitB]; rw [partialCostR_cond_unit]
      fin_cases j <;> simp [partialCostR_quadCost, r]
    · have hpZH0 : (fun t : ℝ ↦ probB.stabilityMap g d r l
          (probB.zoneMat *ᵥ Function.update h j t) p 0) =
          fun _ ↦ probB.stabilityMap g d r l (probB.zoneMat *ᵥ h) p 0 := rfl
      rw [hpZH0, deriv_const, mul_zero, neg_zero]; fin_cases j <;> norm_num
  have hpiNeB :
      (tscOpfGeneratorPrices probB g r h p multB.lambda multB.mu multB.gamma 0).realPrice ≠
        (tscOpfGeneratorPrices probB g r h p multB.lambda multB.mu multB.gamma 1).realPrice := by
    simp only [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, Fin.sum_univ_one]
    rw [hpGB 0, hpGB 1]; norm_num [multB]
  let unitA : Fin 2 → GeneratorUnit := fun j ↦
    if j = 0 then
      { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 1, cost := quadCostReact 1 }
    else
      { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 1, cost := quadCostReact 3 }
  let probA : TscOpfProblem 1 2 1 1 :=
    { units := unitA, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := d, qLoad := l,
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun g' d' r' l' _ _ _ ↦
        discReactCls.eval ![g' 0, g' 1, d' 0, r' 0, r' 1, l' 0],
      threshold := ![1 / 2] }
  let multA : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![0] ![0] 8 ![0, 0] ![0, 0]
  have hzA : (discReactCls.w1 *ᵥ ![g 0, g 1, d 0, r 0, r 1, l 0] + discReactCls.b1) 0 = 0 := by
    simp [discReactCls, g, d, r, l]; norm_num
  have hclsA := sectionVClassifier11_eval_and_deriv discReactCls
    ![g 0, g 1, d 0, r 0, r 1, l 0] hzA rfl rfl rfl
  have hpGA : ∀ j : Fin 2,
      partialG probA.stabilityMap g d r l (probA.zoneMat *ᵥ h) p 0 j = 1 / 8 := by
    intro j; rw [partialG_def]; fin_cases j <;> dsimp
    · rw [show (fun t : ℝ ↦
          probA.stabilityMap (Function.update g 0 t) d r l (probA.zoneMat *ᵥ h) p 0) =
          fun t : ℝ ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 0 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_0]]
      simpa [g, discReactCls] using hclsA.2 0
    · rw [show (fun t : ℝ ↦
          probA.stabilityMap (Function.update g 1 t) d r l (probA.zoneMat *ᵥ h) p 0) =
          fun t : ℝ ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 1 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_1]]
      simpa [g, discReactCls] using hclsA.2 1
  have hpRA : ∀ j : Fin 2,
      partialR probA.stabilityMap g d r l (probA.zoneMat *ᵥ h) p 0 j =
        if j = 0 then 1 / 8 else 3 / 8 := by
    intro j; rw [partialR_def]; fin_cases j <;> dsimp
    · rw [show (fun t : ℝ ↦
          probA.stabilityMap g d (Function.update r 0 t) l (probA.zoneMat *ᵥ h) p 0) =
          fun t : ℝ ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 3 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_3]]
      simpa [r, discReactCls] using hclsA.2 3
    · rw [show (fun t : ℝ ↦
          probA.stabilityMap g d (Function.update r 1 t) l (probA.zoneMat *ᵥ h) p 0) =
          fun t : ℝ ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 4 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_4]]
      have hd4 := hclsA.2 4; simp [discReactCls, r] at hd4 ⊢; linarith
  have hkktA : IsTscOpfKktPoint probA g r h p q multA := by
    refine twoGenOneBus_isTscOpfKktPoint probA g r h ![0] ![0] 8 ![0, 0] ![0, 0] rfl rfl rfl
      (by simp [g, probA, d]; norm_num) (by simp [r, probA, l])
      (fun j ↦ by
        fin_cases j <;>
          (rw [GeneratorUnit.mem_genFeasibleSet_iff]; simp [probA, unitA, g, r, h]; norm_num))
      hclsA.1 (by norm_num)
      (fun j ↦ Or.inr ⟨by fin_cases j <;> simp [probA, unitA, g] <;> norm_num,
        by fin_cases j <;> rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [hpGA j]; dsimp [probA, unitA]; rw [partialCostG_cond_unit]
      fin_cases j <;> simp [partialCostG_quadCostReact, g]
    · rw [hpRA j]; dsimp [probA, unitA]; rw [partialCostR_cond_unit]
      fin_cases j <;> simp [partialCostR_quadCostReact, r]; norm_num
    · have hpZH0 : (fun t : ℝ ↦ probA.stabilityMap g d r l
          (probA.zoneMat *ᵥ Function.update h j t) p 0) =
          fun _ ↦ probA.stabilityMap g d r l (probA.zoneMat *ᵥ h) p 0 := rfl
      rw [hpZH0, deriv_const, mul_zero, neg_zero]; fin_cases j <;> norm_num
  have hsigmaNeA :
      (tscOpfGeneratorPrices probA g r h p multA.lambda multA.mu multA.gamma 0).reactivePrice ≠
        (tscOpfGeneratorPrices probA g r h p
          multA.lambda multA.mu multA.gamma 1).reactivePrice := by
    simp only [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, Fin.sum_univ_one]
    rw [hpRA 0, hpRA 1]; norm_num [multA]
  exact ⟨⟨probB, g, r, h, p, q, multB, ⟨fun g' d' _ ↦ discRealCls.eval ![g' 0, g' 1, d' 0],
    fun _ _ _ _ _ _ _ ↦ rfl⟩, rfl, hkktB, hpiNeB⟩,
    ⟨probA, g, r, h, p, q, multA, rfl, hkktA, hsigmaNeA⟩⟩

/-! ### 4. Outed-Generator and Co-Located-Generator Input C vs. Input D Witness -/

private noncomputable def compInputCCls : SectionVClassifier 1 1 1 where
  w1 := !![1]; b1 := ![0]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

private noncomputable def compInputDCls : SectionVClassifier 2 1 1 where
  w1 := !![0, 1]; b1 := ![-2]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

/-- **Outed-generator and co-located-generator Input C vs. Input D witness (Section VI-D)**:
for two co-located generators (`busOf 0 = busOf 1 = 0`) operating on the active headroom branch
(`gMax - g < hMax`) under Input C (`probC`) and Input D (`probD`), Input D induces a strictly
positive system reserve price `0 < α_sys`, a strictly higher bus real-power price `λ^C < λ^D`, and
strictly higher profits for both the outed and co-located generators. -/
theorem exists_outed_and_colocated_inputC_vs_inputD_witness :
    ∃ (probC probD : TscOpfProblem 1 2 1 1)
      (g r h : Fin 2 → ℝ) (p q : Fin 1 → ℝ)
      (multC multD : TscOpfKktMultipliers 1 2 1),
      probD.units = probC.units ∧
      probD.busOf = probC.busOf ∧
      IsInputCFeatureMap probC.stabilityMap ∧
      IsInputDFeatureMap probD.stabilityMap ∧
      IsTscOpfKktPoint probC g r h p q multC ∧
      IsTscOpfKktPoint probD g r h p q multD ∧
      multC.lambda 0 < multD.lambda 0 ∧
      ∀ j : Fin 2,
        generatorProfit (probC.units j)
          (tscOpfGeneratorPrices probC g r h p multC.lambda multC.mu multC.gamma j)
          (g j, r j, h j) <
        generatorProfit (probD.units j)
          (tscOpfGeneratorPrices probD g r h p multD.lambda multD.mu multD.gamma j)
          (g j, r j, h j) := by
  let sharedUnits : Fin 2 → GeneratorUnit := fun j ↦
    if j = 0 then
      { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 4, cost := quadCost 0 }
    else
      { gMin := 0, gMax := 2, rMin := -1, rMax := 1, hMax := 4, cost := quadCost 1 }
  let probC : TscOpfProblem 1 2 1 1 :=
    { units := sharedUnits, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := ![3], qLoad := ![0],
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun _ _ _ _ _ p' _ ↦ compInputCCls.eval ![p' 0], threshold := ![1 / 2] }
  let probD : TscOpfProblem 1 2 1 1 :=
    { units := sharedUnits, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := ![3], qLoad := ![0],
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun _ _ _ _ zh p' _ ↦ compInputDCls.eval ![p' 0, zh 0],
      threshold := ![1 / 2] }
  let g : Fin 2 → ℝ := ![2, 1]
  let r : Fin 2 → ℝ := ![0, 0]
  let h : Fin 2 → ℝ := ![1, 1]
  let p : Fin 1 → ℝ := ![0]
  let q : Fin 1 → ℝ := ![0]
  let multC : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![2] ![0] 0 ![0, 0] ![1, 1]
  let multD : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![3] ![0] 8 ![-1, -1] ![1, 1]
  have hM : IsGeneratorBusMatrix probD.genBusMat probD.busOf :=
    isGeneratorBusMatrix_busIncidenceMatrix _
  have hZ : IsZoneMatrix probD.zoneMat probD.zoneOfGen := isZoneMatrix_systemZoneMatrix 2
  have hfC : IsInputCFeatureMap probC.stabilityMap :=
    ⟨fun p' _ ↦ compInputCCls.eval ![p' 0], fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hfD : IsInputDFeatureMap probD.stabilityMap :=
    ⟨fun p' zh0 _ ↦ compInputDCls.eval ![p' 0, zh0], fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hzC : (compInputCCls.w1 *ᵥ ![p 0] + compInputCCls.b1) 0 = 0 := by simp [compInputCCls, p]
  have hclsC := sectionVClassifier11_eval_and_deriv compInputCCls ![p 0] hzC rfl rfl rfl
  have hzD : (compInputDCls.w1 *ᵥ ![p 0, (probD.zoneMat *ᵥ h) 0] + compInputDCls.b1) 0 = 0 := by
    simp [compInputDCls, probD, Fin.sum_univ_two, p, h]; norm_num
  have hclsD := sectionVClassifier11_eval_and_deriv compInputDCls
    ![p 0, (probD.zoneMat *ᵥ h) 0] hzD rfl rfl rfl
  have hkktC : IsTscOpfKktPoint probC g r h p q multC := by
    refine twoGenOneBus_isTscOpfKktPoint probC g r h ![2] ![0] 0 ![0, 0] ![1, 1] rfl rfl rfl
      (by simp [g, probC]; norm_num) (by simp [r, probC])
      (fun j ↦ by
        fin_cases j <;>
          (rw [GeneratorUnit.mem_genFeasibleSet_iff]; simp [probC, sharedUnits, g, r, h]; norm_num))
      hclsC.1 le_rfl
      (fun j ↦ Or.inl ⟨by fin_cases j <;> simp [probC, sharedUnits, g] <;> norm_num,
        by fin_cases j <;> rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [hfC.isBusZonalFeatureMap.partialG_eq_zero]
      dsimp [probC, sharedUnits]; rw [partialCostG_cond_unit]
      fin_cases j <;> simp [partialCostG_quadCost, g]; norm_num
    · rw [hfC.isBusZonalFeatureMap.partialR_eq_zero]
      dsimp [probC, sharedUnits]; rw [partialCostR_cond_unit]
      fin_cases j <;> simp [partialCostR_quadCost, r]
    · have hH0 : (fun t : ℝ ↦ probC.stabilityMap g probC.pLoad r probC.qLoad
          (probC.zoneMat *ᵥ Function.update h j t) p 0) =
          fun _ ↦ probC.stabilityMap g probC.pLoad r probC.qLoad (probC.zoneMat *ᵥ h) p 0 := rfl
      rw [hH0, deriv_const, mul_zero, neg_zero]; fin_cases j <;> norm_num
  have hzdD : ∀ rIdx : Fin 1,
      DifferentiableAt ℝ
        (fun zh' ↦ probD.stabilityMap g probD.pLoad r probD.qLoad zh' p rIdx)
        (probD.zoneMat *ᵥ h) := fun rIdx ↦ by
    rw [Fin.eq_zero rIdx]; exact sectionVClassifier2_diffAt_zh compInputDCls (p 0) probD.zoneMat h
  have hpZHD :
      partialZH probD.stabilityMap g probD.pLoad r probD.qLoad (probD.zoneMat *ᵥ h) p 0 0 =
        1 / 8 := by
    rw [partialZH_def, show (fun t : ℝ ↦
        probD.stabilityMap g probD.pLoad r probD.qLoad
          (Function.update (probD.zoneMat *ᵥ h) 0 t) p 0) =
        fun t : ℝ ↦ compInputDCls.eval (Function.update ![p 0, (probD.zoneMat *ᵥ h) 0] 1 t) from
        funext fun t ↦ by simp [probD, update_vec1_eq]]
    simpa [compInputDCls] using hclsD.2 1
  have hkktD : IsTscOpfKktPoint probD g r h p q multD := by
    refine twoGenOneBus_isTscOpfKktPoint probD g r h ![3] ![0] 8 ![-1, -1] ![1, 1] rfl rfl rfl
      (by simp [g, probD]; norm_num) (by simp [r, probD])
      (fun j ↦ by
        fin_cases j <;>
          (rw [GeneratorUnit.mem_genFeasibleSet_iff]; simp [probD, sharedUnits, g, r, h]; norm_num))
      hclsD.1 (by norm_num)
      (fun j ↦ Or.inl ⟨by fin_cases j <;> simp [probD, sharedUnits, g] <;> norm_num,
        by fin_cases j <;> rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [hfD.isBusZonalFeatureMap.partialG_eq_zero]
      dsimp [probD, sharedUnits]; rw [partialCostG_cond_unit]
      fin_cases j <;> simp [partialCostG_quadCost, g] <;> norm_num
    · rw [hfD.isBusZonalFeatureMap.partialR_eq_zero]
      dsimp [probD, sharedUnits]; rw [partialCostR_cond_unit]
      fin_cases j <;> simp [partialCostR_quadCost, r]
    · rw [deriv_zoneMat_mulVec_update hZ probD.stabilityMap g probD.pLoad r probD.qLoad h p 0
        (hzdD 0) j, Fin.eq_zero (probD.zoneOfGen j), hpZHD]
      fin_cases j <;> norm_num
  have hAlphaD : ∀ j : Fin 2,
      (tscOpfGeneratorPrices probD g r h p multD.lambda multD.mu multD.gamma j).reservePrice = 1 :=
    fun j ↦ by
      rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
        Fin.eq_zero (probD.zoneOfGen j), hpZHD]
      norm_num [multD]
  have hPriceLt : multC.lambda 0 < multD.lambda 0 :=
    inputC_busRealPrice_lt_inputD probC probD rfl rfl
      (isGeneratorBusMatrix_busIncidenceMatrix _) (isZoneMatrix_systemZoneMatrix 2) hM hZ hfC hfD
      hkktC hkktD hzdD 0
      (by simp [probC, sharedUnits, g]) (by simp [probC, sharedUnits, g]; norm_num)
      (by simp [h]) (by simp [probC, sharedUnits, g]; norm_num)
      (by simp [probD, sharedUnits, g]) (by simp [probD, sharedUnits, g]; norm_num)
      (by simp [h]) (by simp [probD, sharedUnits, g]; norm_num)
      le_rfl (by rw [hAlphaD 0]; norm_num)
  refine ⟨probC, probD, g, r, h, p, q, multC, multD, rfl, rfl, hfC, hfD, hkktC, hkktD,
    hPriceLt, fun j ↦ ?_⟩
  have hEqC : tscOpfGeneratorPrices probC g r h p multC.lambda multC.mu multC.gamma j =
      ⟨2, 0, 0⟩ := GeneratorPrices.ext
    (by rw [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, Fin.sum_univ_one,
      hfC.isBusZonalFeatureMap.partialG_eq_zero, zero_mul, add_zero]; rfl)
    (by rw [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, Fin.sum_univ_one,
      hfC.isBusZonalFeatureMap.partialR_eq_zero, zero_mul, add_zero]; rfl)
    (by rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
      hfC.partialZH_eq_zero, zero_mul])
  have hEqD : tscOpfGeneratorPrices probD g r h p multD.lambda multD.mu multD.gamma j =
      ⟨3, 0, 1⟩ := GeneratorPrices.ext
    (by rw [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, Fin.sum_univ_one,
      hfD.isBusZonalFeatureMap.partialG_eq_zero, zero_mul, add_zero]; rfl)
    (by rw [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, Fin.sum_univ_one,
      hfD.isBusZonalFeatureMap.partialR_eq_zero, zero_mul, add_zero]; rfl)
    (hAlphaD j)
  rw [hEqC, hEqD]
  refine inputD_profit_gt_inputC (probC.units j) (by norm_num) one_pos ?_ (by simp)
  fin_cases j <;> norm_num [g, h]

/-! ### 5. Sharpness Counterexample When Reserve Price Is Negative (`α < 0`) -/

private noncomputable def negAlphaCls : SectionVClassifier 2 1 1 where
  w1 := !![0, -1]; b1 := ![10]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

/-- **Sharpness counterexample showing that nonnegativity of reserve prices (`0 ≤ α_j`) is
essential for Proposition 1**:
on a concrete 1-bus Polar AC network (`PolarAcGrid 1`) with a 2-hidden-layer `SectionVClassifier`
whose total-reserve derivative is negative (`∂_h f = -1/8`), there exists a KKT point
`(g, r, h, p, q, mult)` satisfying every hypothesis of `prop1_incentiveAlignment` (including convex
quadratic cost and differentiability) except `0 ≤ α_0` (`α_0 = -30 < 0`), for which the KKT dispatch
`(40, 0, 10)` fails global profit optimality because jumping across the non-convex reserve kink
`h = min(20, 50 - g)` to `(10, 0, 20)` yields strictly higher profit (`-550 > -700`). -/
theorem exists_prop1_counterexample_of_neg_reservePrice :
    ∃ (prob : TscOpfProblem 1 1 1 1) (g r h : Fin 1 → ℝ) (p q : Fin 1 → ℝ)
      (mult : TscOpfKktMultipliers 1 1 1),
      IsGeneratorBusMatrix prob.genBusMat prob.busOf ∧
      IsZoneMatrix prob.zoneMat prob.zoneOfGen ∧
      IsTscOpfKktPoint prob g r h p q mult ∧
      (∀ rIdx : Fin 1,
        DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
          (prob.zoneMat *ᵥ h)) ∧
      (∀ j : Fin 1, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2)) ∧
      (∀ j : Fin 1,
        DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) ∧
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice < 0 ∧
      ¬ IsProfitMaxOptimal (prob.units 0)
          (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0)
          (g 0, r 0, h 0) := by
  let prob : TscOpfProblem 1 1 1 1 :=
    { units := fun _ ↦
        { gMin := 0, gMax := 50, rMin := 0, rMax := 0, hMax := 20, cost := quadCost 0 }
      busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 1 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 1, pLoad := ![40], qLoad := ![0],
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun _ _ _ _ zh p' _ ↦ negAlphaCls.eval ![p' 0, zh 0],
      threshold := ![1 / 2] }
  let g : Fin 1 → ℝ := ![40]
  let r : Fin 1 → ℝ := ![0]
  let h : Fin 1 → ℝ := ![10]
  let p : Fin 1 → ℝ := ![0]
  let q : Fin 1 → ℝ := ![0]
  let mult : TscOpfKktMultipliers 1 1 1 :=
    { lambda := ![10], mu := ![0], gamma := ![240], gLower := ![0], gUpper := ![0],
      rLower := ![0], rUpper := ![0], hLower := ![0], hEq := ![30], clarkeWeight := ![1] }
  have hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf :=
    isGeneratorBusMatrix_busIncidenceMatrix _
  have hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen := isZoneMatrix_systemZoneMatrix 1
  have hz : (negAlphaCls.w1 *ᵥ ![p 0, (prob.zoneMat *ᵥ h) 0] + negAlphaCls.b1) 0 = 0 := by
    simp [negAlphaCls, prob, p, h]
  have hcls := sectionVClassifier11_eval_and_deriv negAlphaCls
    ![p 0, (prob.zoneMat *ᵥ h) 0] hz rfl rfl rfl
  have hpZH :
      partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 0 =
        -1 / 8 := by
    rw [partialZH_def, show (fun t : ℝ ↦
        prob.stabilityMap g prob.pLoad r prob.qLoad
          (Function.update (prob.zoneMat *ᵥ h) 0 t) p 0) =
        fun t : ℝ ↦ negAlphaCls.eval (Function.update ![p 0, (prob.zoneMat *ᵥ h) 0] 1 t) from
        funext fun t ↦ by simp [prob, update_vec1_eq]]
    have hd1 := hcls.2 1; simp [negAlphaCls] at hd1 ⊢; linarith
  have hzd : ∀ rIdx : Fin 1,
      DifferentiableAt ℝ
        (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    rw [Fin.eq_zero rIdx]; exact sectionVClassifier2_diffAt_zh negAlphaCls (p 0) prob.zoneMat h
  have hkkt : IsTscOpfKktPoint prob g r h p q mult := by
    refine oneBus_isTscOpfKktPoint prob g r h mult rfl rfl rfl
      (by simp [g, prob]) (by simp [r, prob])
      (fun j ↦ by
        rw [Fin.eq_zero j, GeneratorUnit.mem_genFeasibleSet_iff]
        simp [prob, g, r, h]; norm_num)
      hcls.1 (by norm_num [mult]) (fun j ↦ by rw [Fin.eq_zero j]; simp [mult])
      (fun j ↦ Or.inl ⟨by rw [Fin.eq_zero j]; simp [prob, g]; norm_num,
        by rw [Fin.eq_zero j]; rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [Fin.eq_zero j, partialG_eq_zero_of_indep (fun _ _ ↦ rfl) 0]
      dsimp [prob]; rw [partialCostG_quadCost]; simp [g, mult]; norm_num
    · rw [Fin.eq_zero j, partialR_eq_zero_of_indep (fun _ _ ↦ rfl) 0]
      dsimp [prob]; rw [partialCostR_quadCost]; simp [r, mult]
    · rw [Fin.eq_zero j, deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r
        prob.qLoad h p 0 (hzd 0) 0, Fin.eq_zero (prob.zoneOfGen 0), hpZH]
      norm_num [mult]
  have hAlphaNeg :
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice < 0 := by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
      Fin.eq_zero (prob.zoneOfGen 0), hpZH]
    norm_num [mult]
  have hNotOpt :
      ¬ IsProfitMaxOptimal (prob.units 0)
          (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0)
          (g 0, r 0, h 0) := by
    intro hopt
    have haltMem : (10, 0, 20) ∈ (prob.units 0).genFeasibleSet := by
      rw [GeneratorUnit.mem_genFeasibleSet_iff]; simp [prob]; norm_num
    have hle := hopt.2 haltMem
    have hEq : tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0 =
        ⟨10, 0, -30⟩ := GeneratorPrices.ext
      (by rw [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, Fin.sum_univ_one,
        partialG_eq_zero_of_indep (fun _ _ ↦ rfl) 0, zero_mul, add_zero]; rfl)
      (by rw [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, Fin.sum_univ_one,
        partialR_eq_zero_of_indep (fun _ _ ↦ rfl) 0, zero_mul, add_zero]; rfl)
      (by rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
        Fin.eq_zero (prob.zoneOfGen 0), hpZH]; norm_num [mult])
    simp only [hEq, generatorProfit_apply] at hle
    simp [prob, quadCost, g, r, h] at hle; norm_num at hle
  exact ⟨prob, g, r, h, p, q, mult, hM, hZ, hkkt, hzd,
    fun j ↦ quadCost_convexOn 0, fun j ↦ quadCost_differentiableAt 0 (g j) (r j),
    hAlphaNeg, hNotOpt⟩

end Papers.arxiv_2502_01844
