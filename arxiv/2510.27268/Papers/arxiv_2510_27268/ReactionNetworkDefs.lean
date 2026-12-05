module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Papers.arxiv_2510_27268.Defs

/-!
# Chemical Reaction Network and Cosh-Potential Core Definitions

This module defines the positive concentration orthant, `cosh`-type dual and `arsinh`-type primal
dissipation potentials, and reversible chemical reaction networks (`ReversibleCRN`) with mass-action
kinetics, generalized Kullback-Leibler free energy, frenetic activity, and external reservoir
driving forces from Section 2.3 (Example 2.1) of `arXiv:2510.27268v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.27268».posOrthant`
- `Papers.«arxiv-2510.27268».coshDualPot`, `Papers.«arxiv-2510.27268».coshPrimalPot`
- `Papers.«arxiv-2510.27268».ReversibleCRN`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.massActionFlux`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.crnEnergy`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.freneticActivity`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.crnDualPot`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.crnExtForce`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 2.3 (Example 2.1, CRNs as perturbed gradient
  flow systems) and Section 4.2.1 (`cosh`-type systems).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Set

/-- Positive concentration orthant `X = ℝ^V_{>0} = {x | ∀ i, 0 < x i}`. -/
def posOrthant (V : Type*) : Set (EuclideanSpace ℝ V) :=
  {x | ∀ i : V, 0 < x i}

theorem posOrthant_def (V : Type*) :
    posOrthant V = {x : EuclideanSpace ℝ V | ∀ i : V, 0 < x i} := by
  rw [posOrthant]

@[simp, grind =]
theorem mem_posOrthant_iff {V : Type*} (x : EuclideanSpace ℝ V) :
    x ∈ posOrthant V ↔ ∀ i : V, 0 < x i := by
  rw [posOrthant, Set.mem_ofPred_eq]

/-- Openness of `posOrthant V` for finite species set `V`. -/
theorem isOpen_posOrthant (V : Type*) [Finite V] : IsOpen (posOrthant V) := by
  have heq : posOrthant V = ⋂ i : V, (fun x : EuclideanSpace ℝ V ↦ x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)

/-- Dual `cosh`-type dissipation potential `Ψ*(f) = 4 ∑_r ω_r (cosh(f_r / 2) - 1)` on edge force
space `EuclideanSpace ℝ E`. -/
def coshDualPot {E : Type*} [Fintype E] (ω : E → ℝ) (f : EuclideanSpace ℝ E) : ℝ :=
  4 * ∑ r : E, ω r * (Real.cosh (f r / 2) - 1)

theorem coshDualPot_def {E : Type*} [Fintype E] (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    coshDualPot ω f = 4 * ∑ r : E, ω r * (Real.cosh (f r / 2) - 1) := by
  rw [coshDualPot]

@[simp, grind =]
theorem coshDualPot_apply {E : Type*} [Fintype E] (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    coshDualPot ω f = 4 * ∑ r : E, ω r * (Real.cosh (f r / 2) - 1) := by
  rw [coshDualPot]

/-- Explicit primal `arsinh`-type dissipation potential formula
`Ψ(j) = ∑_r [2 j_r arsinh(j_r / (2 ω_r)) - 2 √(4 ω_r² + j_r²) + 4 ω_r]`. -/
def coshPrimalPot {E : Type*} [Fintype E] (ω : E → ℝ) (j : EuclideanSpace ℝ E) : ℝ :=
  ∑ r : E, (2 * j r * Real.arsinh (j r / (2 * ω r)) -
    2 * Real.sqrt (4 * ω r ^ 2 + j r ^ 2) + 4 * ω r)

theorem coshPrimalPot_def {E : Type*} [Fintype E] (ω : E → ℝ) (j : EuclideanSpace ℝ E) :
    coshPrimalPot ω j = ∑ r : E, (2 * j r * Real.arsinh (j r / (2 * ω r)) -
      2 * Real.sqrt (4 * ω r ^ 2 + j r ^ 2) + 4 * ω r) := by
  rw [coshPrimalPot]

@[simp, grind =]
theorem coshPrimalPot_apply {E : Type*} [Fintype E] (ω : E → ℝ) (j : EuclideanSpace ℝ E) :
    coshPrimalPot ω j = ∑ r : E, (2 * j r * Real.arsinh (j r / (2 * ω r)) -
      2 * Real.sqrt (4 * ω r ^ 2 + j r ^ 2) + 4 * ω r) := by
  rw [coshPrimalPot]

/-- Coordinatewise logarithm vector `(log x)_i = Real.log (x i)` on `EuclideanSpace ℝ ι`. -/
def logVec {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ Real.log (x i)

@[simp, grind =]
theorem logVec_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) :
    logVec x i = Real.log (x i) := by
  rw [logVec]

/-- A reversible chemical reaction network (CRN) on finite species set `V` and finite reaction set
`E`, equipped with positive reaction rate constants `k⁺, k⁻`, a reference state `x* ∈ ℝ^V_{>0}`,
and positive reference rate constants `κ⁺, κ⁻` satisfying detailed balance
`grad_H(log x*) = log(κ⁺ / κ⁻)`. -/
structure ReversibleCRN (V E : Type*) [Fintype V] [Fintype E] where
  /-- Stoichiometric oriented hypergraph `(V, E)` with integer head and tail maps. -/
  hypergraph : OrientedHypergraph V E
  /-- Forward mass-action rate constants `k⁺_r > 0`. -/
  kPlus : E → ℝ
  /-- Backward mass-action rate constants `k⁻_r > 0`. -/
  kMinus : E → ℝ
  /-- Positivity of forward rates `k⁺`. -/
  kPlus_pos : ∀ r : E, 0 < kPlus r
  /-- Positivity of backward rates `k⁻`. -/
  kMinus_pos : ∀ r : E, 0 < kMinus r
  /-- Detailed-balanced positive reference concentration vector `x* ∈ ℝ^V_{>0}`. -/
  xStar : EuclideanSpace ℝ V
  /-- Positivity of every species concentration in `x*`. -/
  xStar_mem : xStar ∈ posOrthant V
  /-- Detailed-balanced forward reference rates `κ⁺_r > 0`. -/
  kappaPlus : E → ℝ
  /-- Detailed-balanced backward reference rates `κ⁻_r > 0`. -/
  kappaMinus : E → ℝ
  /-- Positivity of `κ⁺`. -/
  kappaPlus_pos : ∀ r : E, 0 < kappaPlus r
  /-- Positivity of `κ⁻`. -/
  kappaMinus_pos : ∀ r : E, 0 < kappaMinus r
  /-- Logarithmic detailed-balance condition `grad_H(log x*)_r = log(κ⁺_r / κ⁻_r)`. -/
  detailed_balance :
    ∀ r : E, hypergraph.gradH (logVec xStar) r = Real.log (kappaPlus r / kappaMinus r)

namespace ReversibleCRN

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Mass-action reaction flux `j_r(x) = k⁺_r ∏_i x_i^{t(r, i)} - k⁻_r ∏_i x_i^{h(r, i)}`. -/
def massActionFlux (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun r ↦
    C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i -
      C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i

@[simp, grind =]
theorem massActionFlux_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.massActionFlux x r =
      C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i -
        C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i := by
  rw [massActionFlux]

/-- Generalized Kullback-Leibler free-energy driving functional
`E(x) = ∑_i (x_i log(x_i / x*_i) - x_i + x*_i)`. -/
def crnEnergy (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) : ℝ :=
  ∑ i : V, (x i * Real.log (x i / C.xStar i) - x i + C.xStar i)

theorem crnEnergy_def (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) :
    C.crnEnergy x = ∑ i : V, (x i * Real.log (x i / C.xStar i) - x i + C.xStar i) := by
  rw [crnEnergy]

@[simp, grind =]
theorem crnEnergy_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) :
    C.crnEnergy x = ∑ i : V, (x i * Real.log (x i / C.xStar i) - x i + C.xStar i) := by
  rw [crnEnergy]

/-- State-dependent frenetic activity
`ω_r(x) = √(k⁺_r k⁻_r ∏_i x_i^{t(r, i) + h(r, i)})`. -/
def freneticActivity (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) : ℝ :=
  Real.sqrt (C.kPlus r * C.kMinus r *
    ∏ i : V, x i ^ (C.hypergraph.tail r i + C.hypergraph.head r i))

theorem freneticActivity_def (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.freneticActivity x r = Real.sqrt (C.kPlus r * C.kMinus r *
      ∏ i : V, x i ^ (C.hypergraph.tail r i + C.hypergraph.head r i)) := by
  rw [freneticActivity]

@[simp, grind =]
theorem freneticActivity_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.freneticActivity x r = Real.sqrt (C.kPlus r * C.kMinus r *
      ∏ i : V, x i ^ (C.hypergraph.tail r i + C.hypergraph.head r i)) := by
  rw [freneticActivity]

/-- Dual `cosh` dissipation potential `Ψ*(x, f) = 4 ∑_r ω_r(x) (cosh(f_r / 2) - 1)` of a CRN. -/
def crnDualPot (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (f : EuclideanSpace ℝ E) : ℝ :=
  coshDualPot (C.freneticActivity x) f

theorem crnDualPot_def (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V)
    (f : EuclideanSpace ℝ E) :
    C.crnDualPot x f = coshDualPot (C.freneticActivity x) f := by
  rw [crnDualPot]

@[simp, grind =]
theorem crnDualPot_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V)
    (f : EuclideanSpace ℝ E) :
    C.crnDualPot x f = coshDualPot (C.freneticActivity x) f := by
  rw [crnDualPot]

/-- External chemical driving force `f^{ext}_r = log(k⁺_r / k⁻_r) - log(κ⁺_r / κ⁻_r)`. -/
def crnExtForce (C : ReversibleCRN V E) (_x : EuclideanSpace ℝ V) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun r ↦
    Real.log (C.kPlus r / C.kMinus r) - Real.log (C.kappaPlus r / C.kappaMinus r)

@[simp, grind =]
theorem crnExtForce_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.crnExtForce x r =
      Real.log (C.kPlus r / C.kMinus r) - Real.log (C.kappaPlus r / C.kappaMinus r) := by
  rw [crnExtForce]

end ReversibleCRN

end Papers.arxiv_2510_27268
