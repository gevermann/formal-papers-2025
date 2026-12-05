module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Gabriele Loli, Marco
   Veneroni, "On the computation of the infinity Wasserstein distance and the Wasserstein
   Projection Problem", arXiv:2508.10589v1, https://arxiv.org/abs/2508.10589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Discrete Optimal Transport and Infinity Wasserstein Distance

This module formalizes Sections 2.1–2.2 (and the discrete metric properties of Section 2.3) of
Auricchio, Loli, and Veneroni (*On the computation of the infinity Wasserstein distance and the
Wasserstein Projection Problem*, arXiv:2508.10589v1). The Wasserstein Projection Problem itself and
the three-point non-uniqueness example are formalized in `ProjectionProblem.lean`.

## Main declarations

1. **Positive measures, total mass, and discrete Euclidean space** (`Section 2.1`):
   `euclideanDist_eq_sqrt_sum`, `IsPosMeasure`, `posMeasureMass`, `matrixMass`,
   `isWeightVec_iff_isPosMeasure_and_mass`, `nonempty_setOf_isDiscreteCoupling_of_sum_eq`,
   `nonempty_setOf_isDiscreteCoupling`, `finiteProbMeasure_inj_of_injective`.
2. **Discrete transportation costs and finite-exponent Wasserstein distances** (`Section 2.1`):
   `discreteTransportCost`, `discreteTransportCostP`, `discreteWassersteinCost`,
   `discreteWassersteinPow`, `discreteWasserstein`, attainment on the compact transportation
   polytope (`exists_isDiscreteCoupling_discreteTransportCost_eq`,
   `exists_isDiscreteCoupling_discreteTransportCostP_eq`,
   `exists_isDiscreteCoupling_discreteWasserstein_eq`), and exact bridge theorems to
   `TauCeti.wassersteinEDist` (`wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein`,
   `discreteWasserstein_eq_toReal_wassersteinEDist`,
   `discreteWasserstein_euclidean_eq_toReal_wassersteinEDist`).
3. **Infinity Wasserstein distance and exponent limit** (`Section 2.2`):
   `discreteSupCost`, `discreteSupDist`, `discreteWassersteinInfCost`, `discreteWassersteinInf`,
   finite attainment (`exists_isDiscreteCoupling_discreteSupCost_eq`,
   `exists_isDiscreteCoupling_discreteSupDist_eq`), threshold characterization
   (`discreteWassersteinInf_le_iff`), exact bridge to `TauCeti.wassersteinEDist ∞`
   (`wassersteinEDist_top_finiteProbMeasure_eq_ofReal`,
   `discreteWassersteinInf_eq_toReal_wassersteinEDist_top`,
   `discreteWassersteinInf_euclidean_eq_toReal_wassersteinEDist_top`), exponent monotonicity
   (`discreteWasserstein_le_discreteWassersteinInf`, `discreteWasserstein_mono_exponent`), and the
   limit theorem `tendsto_discreteWasserstein_atTop` (`W_p → W_∞` as `p → ∞`) plus
   `discreteWassersteinInf_eq_iSup`.
4. **Metric structure on discrete probability vectors** (`Section 2.3`):
   `discreteWasserstein_self`, `discreteWasserstein_comm`, `discreteWasserstein_eq_zero_iff`,
   `discreteWasserstein_triangle`, `discreteWassersteinInf_self`, `discreteWassersteinInf_comm`,
   `discreteWassersteinInf_eq_zero_iff`, `discreteWassersteinInf_triangle`,
   `wassersteinEDist_finiteProbMeasure_eq_zero_iff`.

## Source correspondence

- `main.tex` (Section 2, lines 751–845):
  - Euclidean distance, positive measures `\MM(X)`, probability measures `\PP(X)`, transportation
    plans `\Pi_{\mu,\nu}`, cost `\mathbb{T}_p`, and `W_p` (Section 2.1, Eqs. (4)–(8)).
  - Infinity cost `\mathbb{T}_\infty`, `W_\infty` (Section 2.2, Eq. (9)), and
    `lim_{p → ∞} W_p = W_\infty`.
  - Metric properties of `W_p` (`1 ≤ p ≤ ∞`) on `\PP(X)` (Section 2.3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_10589

/-! ### 1. Positive measures, total mass, and discrete Euclidean space -/

section Preliminaries

/-- The Euclidean distance on `EuclideanSpace ℝ (Fin n)` equals `√(∑ i, (x i - y i) ^ 2)`. -/
theorem euclideanDist_eq_sqrt_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = √(∑ i : Fin n, (x i - y i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.dist_eq, sq_abs]

/-- A real-valued function `f : ι → ℝ` is a **positive measure** if all entries are nonnegative. -/
def IsPosMeasure {ι : Type*} (f : ι → ℝ) : Prop := ∀ i, 0 ≤ f i

/-- Definitional equation for `IsPosMeasure`. -/
theorem isPosMeasure_def {ι : Type*} (f : ι → ℝ) : IsPosMeasure f = (∀ i, 0 ≤ f i) := rfl

/-- Characterization of `IsPosMeasure`. -/
@[simp, grind =]
theorem isPosMeasure_iff {ι : Type*} (f : ι → ℝ) : IsPosMeasure f ↔ ∀ i, 0 ≤ f i := Iff.rfl

/-- Every entry of a positive measure is nonnegative. -/
theorem IsPosMeasure.nonneg {ι : Type*} {f : ι → ℝ} (hf : IsPosMeasure f) (i : ι) : 0 ≤ f i :=
  hf i

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The total mass `∑ i, f i` of a function on a finite index type. -/
def posMeasureMass (f : ι → ℝ) : ℝ := ∑ i, f i

/-- Definitional equation for `posMeasureMass`. -/
theorem posMeasureMass_def (f : ι → ℝ) : posMeasureMass f = ∑ i, f i := rfl

/-- Total mass of a nonnegative function is nonnegative. -/
theorem posMeasureMass_nonneg {f : ι → ℝ} (hf : IsPosMeasure f) : 0 ≤ posMeasureMass f :=
  Finset.sum_nonneg fun i _ ↦ hf.nonneg i

/-- Total mass is monotone with respect to pointwise order. -/
theorem posMeasureMass_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    posMeasureMass f ≤ posMeasureMass g :=
  Finset.sum_le_sum fun i _ ↦ h i

/-- The total mass `∑ i, ∑ j, g i j` of a real matrix on finite index types. -/
def matrixMass (g : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, g i j

/-- Definitional equation for `matrixMass`. -/
theorem matrixMass_def (g : ι → κ → ℝ) : matrixMass g = ∑ i, ∑ j, g i j := rfl

/-- Characterization of `MeasureTheory.IsWeightVec` in terms of `IsPosMeasure` and
`posMeasureMass`. -/
theorem isWeightVec_iff_isPosMeasure_and_mass (μ : ι → ℝ) :
    MeasureTheory.IsWeightVec μ ↔ IsPosMeasure μ ∧ posMeasureMass μ = 1 := by
  rw [MeasureTheory.isWeightVec_iff, isPosMeasure_def, posMeasureMass_def]

/-- Total mass of a discrete coupling equals the total mass of its left marginal. -/
theorem matrixMass_of_isDiscreteCoupling_left {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling w v W) : matrixMass W = posMeasureMass w :=
  hW.sum_sum_eq_sum_left

/-- Total mass of a discrete coupling equals the total mass of its right marginal. -/
theorem matrixMass_of_isDiscreteCoupling_right {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling w v W) : matrixMass W = posMeasureMass v :=
  hW.sum_sum_eq_sum_right

/-- Any two nonnegative vectors of equal total mass admit at least one discrete coupling. -/
theorem nonempty_setOf_isDiscreteCoupling_of_sum_eq {w : ι → ℝ} {v : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (hsum : ∑ i, w i = ∑ j, v j) :
    {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty := by
  by_cases hS : ∑ i, w i = 0
  · have hw0 : ∀ i, w i = 0 := fun i ↦
      le_antisymm (hS ▸ Finset.single_le_sum (fun i' _ ↦ hw i') (Finset.mem_univ i)) (hw i)
    have hv0 : ∀ j, v j = 0 := fun j ↦
      le_antisymm ((hsum ▸ hS) ▸ Finset.single_le_sum (fun j' _ ↦ hv j') (Finset.mem_univ j))
        (hv j)
    refine ⟨0, fun _ _ ↦ le_rfl, fun i ↦ by simp [hw0 i], fun j ↦ by simp [hv0 j]⟩
  · let S : ℝ := ∑ i, w i
    have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hw i) (Ne.symm hS)
    refine ⟨fun i j ↦ w i * v j / S, fun i j ↦ div_nonneg (mul_nonneg (hw i) (hv j)) hSpos.le,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← hsum]; exact mul_div_cancel_right₀ (w i) hS
    · simp_rw [← Finset.sum_div, ← Finset.sum_mul]; exact mul_div_cancel_left₀ (v j) hS

/-- Any two weight vectors admit at least one discrete coupling. -/
theorem nonempty_setOf_isDiscreteCoupling {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty :=
  ⟨fun i j ↦ w i * v j, MeasureTheory.isDiscreteCoupling_mul hw hv⟩

/-- If `x : ι → α` is injective and `w, v` are nonnegative, then `finiteProbMeasure x w`
uniquely determines `w`. -/
theorem finiteProbMeasure_inj_of_injective {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x : ι → α} (hx : Function.Injective x)
    {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    MeasureTheory.finiteProbMeasure x w = MeasureTheory.finiteProbMeasure x v ↔ w = v := by
  classical
  refine ⟨fun heq ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  have hsing := congrArg (fun m : Measure α ↦ m {x i}) heq
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass] at hsing
  have heval : ∀ u : ι → ℝ,
      (∑ j : ι, ENNReal.ofReal (u j) * ({x i} : Set α).indicator 1 (x j)) =
        ENNReal.ofReal (u i) := fun u ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Set.indicator_of_notMem (fun h ↦ hj (hx h)), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heval w, heval v] at hsing
  exact (ENNReal.ofReal_eq_ofReal_iff (hw i) (hv i)).1 hsing

end Preliminaries

/-! ### 2. Discrete transportation cost and finite-exponent Wasserstein distance -/

section FiniteExponent

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- The discrete transportation cost `∑ i, ∑ j, c i j * W i j`. -/
def discreteTransportCost (c : ι → κ → ℝ) (W : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, c i j * W i j

/-- Definitional equation for `discreteTransportCost`. -/
theorem discreteTransportCost_def (c : ι → κ → ℝ) (W : ι → κ → ℝ) :
    discreteTransportCost c W = ∑ i, ∑ j, c i j * W i j := rfl

/-- Nonnegativity of `discreteTransportCost` for nonnegative cost and matrix entries. -/
theorem discreteTransportCost_nonneg {c W : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hW : ∀ i j, 0 ≤ W i j) : 0 ≤ discreteTransportCost c W :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hW i j)

/-- Continuity of `W ↦ discreteTransportCost c W`. -/
theorem continuous_discreteTransportCost (c : ι → κ → ℝ) : Continuous (discreteTransportCost c) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

/-- The discrete `p`-transportation cost `∑ i, ∑ j, dist (x i) (y j) ^ p * W i j`. -/
def discreteTransportCostP [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (W : ι → κ → ℝ) : ℝ := discreteTransportCost (fun i j ↦ dist (x i) (y j) ^ p) W

/-- Definitional equation for `discreteTransportCostP`. -/
theorem discreteTransportCostP_def [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (W : ι → κ → ℝ) :
    discreteTransportCostP p x y W = discreteTransportCost (fun i j ↦ dist (x i) (y j) ^ p) W := rfl

/-- Sum formula for `discreteTransportCostP`. -/
theorem discreteTransportCostP_eq_sum [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (W : ι → κ → ℝ) : discreteTransportCostP p x y W = ∑ i, ∑ j, dist (x i) (y j) ^ p * W i j := rfl

/-- Nonnegativity of `discreteTransportCostP` for entrywise nonnegative matrices. -/
theorem discreteTransportCostP_nonneg [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    {W : ι → κ → ℝ} (hW : ∀ i j, 0 ≤ W i j) : 0 ≤ discreteTransportCostP p x y W :=
  discreteTransportCost_nonneg (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hW

/-- Continuity of `W ↦ discreteTransportCostP p x y W`. -/
theorem continuous_discreteTransportCostP [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α) :
    Continuous (discreteTransportCostP p x y) := continuous_discreteTransportCost _

/-- The optimal discrete transportation cost between `w` and `v` for cost matrix `c`. -/
def discreteWassersteinCost (c : ι → κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) : ℝ :=
  sInf ((fun W ↦ discreteTransportCost c W) '' {W | MeasureTheory.IsDiscreteCoupling w v W})

/-- Definitional equation for `discreteWassersteinCost`. -/
theorem discreteWassersteinCost_def (c : ι → κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) :
    discreteWassersteinCost c w v = sInf ((fun W ↦ discreteTransportCost c W) ''
      {W | MeasureTheory.IsDiscreteCoupling w v W}) := rfl

/-- Every discrete coupling bounds `discreteWassersteinCost` from above. -/
theorem discreteWassersteinCost_le_of_isDiscreteCoupling {c : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    discreteWassersteinCost c w v ≤ discreteTransportCost c W :=
  csInf_le ⟨0, by rintro _ ⟨W', hW', rfl⟩; exact discreteTransportCost_nonneg hc hW'.nonneg⟩
    ⟨W, hW, rfl⟩

/-- A lower bound on every discrete coupling bounds `discreteWassersteinCost` from below. -/
theorem le_discreteWassersteinCost {c : ι → κ → ℝ} {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) {a : ℝ}
    (h : ∀ W, MeasureTheory.IsDiscreteCoupling w v W → a ≤ discreteTransportCost c W) :
    a ≤ discreteWassersteinCost c w v :=
  le_csInf (hne.image _) (by rintro _ ⟨W, hW, rfl⟩; exact h W hW)

/-- Nonnegativity of `discreteWassersteinCost` for nonnegative cost matrices. -/
theorem discreteWassersteinCost_nonneg {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (w : ι → ℝ) (v : κ → ℝ) : 0 ≤ discreteWassersteinCost c w v :=
  Real.sInf_nonneg (by rintro _ ⟨W, hW, rfl⟩; exact discreteTransportCost_nonneg hc hW.nonneg)

/-- Attainment of `discreteWassersteinCost` on any nonempty discrete transportation polytope. -/
theorem exists_isDiscreteCoupling_discreteTransportCost_eq (c : ι → κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
      discreteTransportCost c W = discreteWassersteinCost c w v := by
  obtain ⟨W₀, hW₀, hmin⟩ :=
    (MeasureTheory.isCompact_setOf_isDiscreteCoupling w v).exists_isMinOn hne
      (continuous_discreteTransportCost c).continuousOn
  refine ⟨W₀, hW₀, le_antisymm ?_ (csInf_le ⟨discreteTransportCost c W₀, ?_⟩ ⟨W₀, hW₀, rfl⟩)⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨W, hW, rfl⟩; exact isMinOn_iff.1 hmin W hW)
  · rintro _ ⟨W, hW, rfl⟩; exact isMinOn_iff.1 hmin W hW

/-- The `p`-th power `W_p^p(w, v)` of the discrete `p`-Wasserstein distance. -/
def discreteWassersteinPow [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : ℝ := discreteWassersteinCost (fun i j ↦ dist (x i) (y j) ^ p) w v

/-- Definitional equation for `discreteWassersteinPow`. -/
theorem discreteWassersteinPow_def [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    discreteWassersteinPow p x y w v =
      discreteWassersteinCost (fun i j ↦ dist (x i) (y j) ^ p) w v := rfl

/-- Infimum formulation of `discreteWassersteinPow`. -/
theorem discreteWassersteinPow_eq_sInf [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    discreteWassersteinPow p x y w v = sInf ((fun W ↦ discreteTransportCostP p x y W) ''
      {W | MeasureTheory.IsDiscreteCoupling w v W}) := rfl

/-- Every discrete coupling bounds `discreteWassersteinPow` from above. -/
theorem discreteWassersteinPow_le_of_isDiscreteCoupling [PseudoMetricSpace α] (p : ℝ)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    discreteWassersteinPow p x y w v ≤ discreteTransportCostP p x y W :=
  discreteWassersteinCost_le_of_isDiscreteCoupling (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hW

/-- A lower bound on every discrete coupling bounds `discreteWassersteinPow` from below. -/
theorem le_discreteWassersteinPow [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) {a : ℝ}
    (h : ∀ W, MeasureTheory.IsDiscreteCoupling w v W → a ≤ discreteTransportCostP p x y W) :
    a ≤ discreteWassersteinPow p x y w v := le_discreteWassersteinCost hne h

/-- Nonnegativity of `discreteWassersteinPow`. -/
theorem discreteWassersteinPow_nonneg [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : 0 ≤ discreteWassersteinPow p x y w v :=
  discreteWassersteinCost_nonneg (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) w v

/-- Attainment of `discreteWassersteinPow` on any nonempty transportation polytope. -/
theorem exists_isDiscreteCoupling_discreteTransportCostP_eq [PseudoMetricSpace α] (p : ℝ)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
      discreteTransportCostP p x y W = discreteWassersteinPow p x y w v :=
  exists_isDiscreteCoupling_discreteTransportCost_eq _ hne

/-- The discrete `p`-Wasserstein distance `W_p(w, v)`. -/
def discreteWasserstein [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : ℝ := (discreteWassersteinPow p x y w v) ^ (1 / p)

/-- Definitional equation for `discreteWasserstein`. -/
theorem discreteWasserstein_def [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    discreteWasserstein p x y w v = (discreteWassersteinPow p x y w v) ^ (1 / p) := rfl

/-- Nonnegativity of `discreteWasserstein`. -/
theorem discreteWasserstein_nonneg [PseudoMetricSpace α] (p : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : 0 ≤ discreteWasserstein p x y w v :=
  Real.rpow_nonneg (discreteWassersteinPow_nonneg p x y w v) (1 / p)

/-- For `0 < p`, raising `discreteWasserstein p` to power `p` recovers `discreteWassersteinPow`. -/
theorem discreteWasserstein_rpow [PseudoMetricSpace α] {p : ℝ} (hp : 0 < p) (x : ι → α)
    (y : κ → α) (w : ι → ℝ) (v : κ → ℝ) :
    discreteWasserstein p x y w v ^ p = discreteWassersteinPow p x y w v := by
  rw [discreteWasserstein_def, one_div]
  exact Real.rpow_inv_rpow (discreteWassersteinPow_nonneg p x y w v) hp.ne'

/-- Every discrete coupling bounds `discreteWasserstein p` from above for `0 < p`. -/
theorem discreteWasserstein_le_rpow_of_isDiscreteCoupling [PseudoMetricSpace α] {p : ℝ}
    (hp : 0 < p) (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    discreteWasserstein p x y w v ≤ discreteTransportCostP p x y W ^ (1 / p) :=
  Real.rpow_le_rpow (discreteWassersteinPow_nonneg p x y w v)
    (discreteWassersteinPow_le_of_isDiscreteCoupling p x y hW) (one_div_nonneg.2 hp.le)

/-- Attainment of `discreteWasserstein p` on any nonempty transportation polytope. -/
theorem exists_isDiscreteCoupling_discreteWasserstein_eq [PseudoMetricSpace α] (p : ℝ)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
      discreteTransportCostP p x y W ^ (1 / p) = discreteWasserstein p x y w v := by
  obtain ⟨W, hW, heq⟩ := exists_isDiscreteCoupling_discreteTransportCostP_eq p x y hne
  exact ⟨W, hW, by rw [heq, discreteWasserstein_def]⟩

end FiniteExponent

/-! ### 3. Exact bridge between discrete W_p and TauCeti.wassersteinEDist -/

section BridgeFinite

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [PseudoMetricSpace α]

/-- Converts the `ℝ≥0∞`-valued discrete `p`-transport cost to `ENNReal.ofReal` of
`discreteTransportCostP`. -/
theorem sum_ofReal_mul_edist_rpow (p : ℝ) (hp : 0 ≤ p) (x : ι → α) (y : κ → α)
    {W : ι → κ → ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    (∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ p) =
      ENNReal.ofReal (discreteTransportCostP p x y W) := by
  rw [discreteTransportCostP_eq_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (hW i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (hW i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp,
    ← ENNReal.ofReal_mul (hW i j), mul_comm (W i j)]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Exact bridge (`ℝ≥0∞` form) for `0 < p < ∞`.** `TauCeti.wassersteinEDist (ENNReal.ofReal p)`
between two `finiteProbMeasure`s equals `ENNReal.ofReal (discreteWasserstein p x y w v)`. -/
theorem wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein {p : ℝ} (hp : 0 < p)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v) =
      ENNReal.ofReal (discreteWasserstein p x y w v) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hptoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpow : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v) ^ p =
      ENNReal.ofReal (discreteWassersteinPow p x y w v) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteTransportCostP_eq p x y
        (nonempty_setOf_isDiscreteCoupling hw hv)
      have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
        hp0 hptop x y hW
      rwa [hptoReal, sum_ofReal_mul_edist_rpow p hp.le x y hW.nonneg, hWeq] at hle
    · obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
        hp0 hptop x y hw hv
      rw [hptoReal, sum_ofReal_mul_edist_rpow p hp.le x y hW.nonneg] at hWeq
      rw [hWeq]
      exact ENNReal.ofReal_le_ofReal (discreteWassersteinPow_le_of_isDiscreteCoupling p x y hW)
  calc
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v)
        = (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (MeasureTheory.finiteProbMeasure x w)
            (MeasureTheory.finiteProbMeasure y v) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (discreteWassersteinPow p x y w v) ^ (1 / p) := by rw [hpow]
    _ = ENNReal.ofReal (discreteWasserstein p x y w v) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (discreteWassersteinPow_nonneg p x y w v)
            (one_div_nonneg.2 hp.le), discreteWasserstein_def]

/-- **Exact bridge (`ℝ` form) for `0 < p < ∞`.** `discreteWasserstein p x y w v` equals the
`.toReal` value of `TauCeti.wassersteinEDist (ENNReal.ofReal p)`. -/
theorem discreteWasserstein_eq_toReal_wassersteinEDist {p : ℝ} (hp : 0 < p)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteWasserstein p x y w v =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v)).toReal := by
  rw [wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp x y hw hv,
    ENNReal.toReal_ofReal (discreteWasserstein_nonneg p x y w v)]

/-- Specialization of the finite-exponent Wasserstein bridge to a finite subset
`X : Finset (EuclideanSpace ℝ (Fin n))` via `Subtype.val`. -/
theorem discreteWasserstein_euclidean_eq_toReal_wassersteinEDist {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {p : ℝ} (hp : 0 < p)
    {μ ν : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    discreteWasserstein p Subtype.val Subtype.val μ ν =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure Subtype.val μ)
        (MeasureTheory.finiteProbMeasure Subtype.val ν)).toReal :=
  discreteWasserstein_eq_toReal_wassersteinEDist hp Subtype.val Subtype.val hμ hν

end BridgeFinite

/-! ### 4. The infinity Wasserstein distance -/

section InfinityExponent

variable {ι κ α : Type*}

/-- The supremal cost `max {c i j | 0 < W i j}` of a coupling matrix `W`. Defaults to `0` when
no entry of `W` is strictly positive. -/
def discreteSupCost (c : ι → κ → ℝ) (W : ι → κ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i j, 0 < W i j ∧ r = c i j}

/-- Definitional equation for `discreteSupCost`. -/
theorem discreteSupCost_def (c : ι → κ → ℝ) (W : ι → κ → ℝ) :
    discreteSupCost c W = sSup {r : ℝ | ∃ i j, 0 < W i j ∧ r = c i j} := rfl

private lemma finite_setOf_pos_cost [Finite ι] [Finite κ] (c : ι → κ → ℝ) (W : ι → κ → ℝ) :
    {r : ℝ | ∃ i j, 0 < W i j ∧ r = c i j}.Finite :=
  (Set.finite_range (Function.uncurry c)).subset (fun _ ⟨i, j, _, h⟩ ↦ ⟨(i, j), h.symm⟩)

/-- Every positive-entry cost is bounded above by `discreteSupCost`. -/
theorem le_discreteSupCost [Finite ι] [Finite κ] {c : ι → κ → ℝ} {W : ι → κ → ℝ}
    {i : ι} {j : κ} (hij : 0 < W i j) : c i j ≤ discreteSupCost c W :=
  le_csSup (finite_setOf_pos_cost c W).bddAbove ⟨i, j, hij, rfl⟩

/-- When `W` has a positive entry, `discreteSupCost c W` is attained at some pair `(i, j)`. -/
theorem exists_eq_discreteSupCost [Finite ι] [Finite κ] {c : ι → κ → ℝ} {W : ι → κ → ℝ}
    (hne : ∃ i j, 0 < W i j) : ∃ i j, 0 < W i j ∧ discreteSupCost c W = c i j := by
  classical
  have hfin := finite_setOf_pos_cost c W
  obtain ⟨i, j, hij⟩ := hne
  have hsne : hfin.toFinset.Nonempty := ⟨c i j, hfin.mem_toFinset.2 ⟨i, j, hij, rfl⟩⟩
  have hm_mem : hfin.toFinset.max' hsne ∈ {r : ℝ | ∃ i j, 0 < W i j ∧ r = c i j} :=
    hfin.mem_toFinset.1 (Finset.max'_mem _ hsne)
  have hsup : discreteSupCost c W = hfin.toFinset.max' hsne := by
    rw [discreteSupCost_def]
    refine le_antisymm (csSup_le ⟨c i j, i, j, hij, rfl⟩ fun r hr ↦
      Finset.le_max' hfin.toFinset r (hfin.mem_toFinset.2 hr)) (le_csSup hfin.bddAbove hm_mem)
  rcases hm_mem with ⟨i₀, j₀, hij₀, h⟩
  exact ⟨i₀, j₀, hij₀, hsup.trans h⟩

/-- Nonnegativity of `discreteSupCost` for nonnegative cost matrices. -/
theorem discreteSupCost_nonneg {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j) (W : ι → κ → ℝ) :
    0 ≤ discreteSupCost c W :=
  Real.sSup_nonneg (by rintro r ⟨i, j, _, rfl⟩; exact hc i j)

/-- Threshold characterization of `discreteSupCost` when `W` has a positive entry. -/
theorem discreteSupCost_le_iff [Finite ι] [Finite κ] {c : ι → κ → ℝ} {W : ι → κ → ℝ}
    (hne : ∃ i j, 0 < W i j) (t : ℝ) :
    discreteSupCost c W ≤ t ↔ ∀ i j, 0 < W i j → c i j ≤ t := by
  refine ⟨fun h i j hij ↦ (le_discreteSupCost hij).trans h, fun h ↦ ?_⟩
  obtain ⟨i, j, hij, heq⟩ := exists_eq_discreteSupCost (c := c) hne
  exact heq ▸ h i j hij

/-- Zero-entry threshold characterization of `discreteSupCost` for nonnegative `W` with a
positive entry. -/
theorem discreteSupCost_le_iff_eq_zero [Finite ι] [Finite κ] {c : ι → κ → ℝ} {W : ι → κ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hne : ∃ i j, 0 < W i j) (t : ℝ) :
    discreteSupCost c W ≤ t ↔ ∀ i j, t < c i j → W i j = 0 := by
  rw [discreteSupCost_le_iff hne]
  refine ⟨fun h i j hlt ↦ ?_, fun h i j hij ↦ not_lt.1 fun hlt ↦ hij.ne' (h i j hlt)⟩
  by_contra hne0
  exact not_lt_of_ge (h i j (lt_of_le_of_ne (hW i j) (Ne.symm hne0))) hlt

/-- The infinity-transportation cost `𝕋_∞(W) = max {dist (x i) (y j) | 0 < W i j}`. -/
def discreteSupDist [PseudoMetricSpace α] (x : ι → α) (y : κ → α) (W : ι → κ → ℝ) : ℝ :=
  discreteSupCost (fun i j ↦ dist (x i) (y j)) W

/-- Definitional equation for `discreteSupDist`. -/
theorem discreteSupDist_def [PseudoMetricSpace α] (x : ι → α) (y : κ → α) (W : ι → κ → ℝ) :
    discreteSupDist x y W = discreteSupCost (fun i j ↦ dist (x i) (y j)) W := rfl

/-- Nonnegativity of `discreteSupDist`. -/
theorem discreteSupDist_nonneg [PseudoMetricSpace α] (x : ι → α) (y : κ → α) (W : ι → κ → ℝ) :
    0 ≤ discreteSupDist x y W :=
  discreteSupCost_nonneg (fun _ _ ↦ dist_nonneg) W

/-- Every active pair `(i, j)` with `0 < W i j` has distance at most `discreteSupDist x y W`. -/
theorem dist_le_discreteSupDist [Finite ι] [Finite κ] [PseudoMetricSpace α]
    {x : ι → α} {y : κ → α} {W : ι → κ → ℝ} {i : ι} {j : κ} (hij : 0 < W i j) :
    dist (x i) (y j) ≤ discreteSupDist x y W :=
  le_discreteSupCost (c := fun i j ↦ dist (x i) (y j)) hij

/-- When `W` has a positive entry, `discreteSupDist` is attained at some active pair `(i, j)`. -/
theorem exists_dist_eq_discreteSupDist [Finite ι] [Finite κ] [PseudoMetricSpace α]
    (x : ι → α) (y : κ → α) {W : ι → κ → ℝ} (hne : ∃ i j, 0 < W i j) :
    ∃ i j, 0 < W i j ∧ discreteSupDist x y W = dist (x i) (y j) :=
  exists_eq_discreteSupCost hne

/-- Threshold characterization of `discreteSupDist` when `W` has a positive entry. -/
theorem discreteSupDist_le_iff [Finite ι] [Finite κ] [PseudoMetricSpace α]
    (x : ι → α) (y : κ → α) {W : ι → κ → ℝ} (hne : ∃ i j, 0 < W i j) (t : ℝ) :
    discreteSupDist x y W ≤ t ↔ ∀ i j, 0 < W i j → dist (x i) (y j) ≤ t :=
  discreteSupCost_le_iff hne t

/-- Zero-entry threshold characterization of `discreteSupDist` for nonnegative `W` with a
positive entry. -/
theorem discreteSupDist_le_iff_eq_zero [Finite ι] [Finite κ] [PseudoMetricSpace α]
    (x : ι → α) (y : κ → α) {W : ι → κ → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hne : ∃ i j, 0 < W i j) (t : ℝ) :
    discreteSupDist x y W ≤ t ↔ ∀ i j, t < dist (x i) (y j) → W i j = 0 :=
  discreteSupCost_le_iff_eq_zero hW hne t

private lemma finite_image_discreteSupCost [Finite ι] [Finite κ]
    (c : ι → κ → ℝ) (S : Set (ι → κ → ℝ)) :
    ((fun W ↦ discreteSupCost c W) '' S).Finite := by
  refine ((Set.finite_range (Function.uncurry c)).insert 0).subset ?_
  rintro r ⟨W, -, rfl⟩
  by_cases hne : ∃ i j, 0 < W i j
  · obtain ⟨i, j, _, heq⟩ := exists_eq_discreteSupCost (c := c) hne
    exact Or.inr ⟨(i, j), heq.symm⟩
  · have hemp : {r : ℝ | ∃ i j, 0 < W i j ∧ r = c i j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, j, hij, _⟩ ↦ hne ⟨i, j, hij⟩
    change discreteSupCost c W ∈ _
    rw [discreteSupCost_def, hemp, Real.sSup_empty]
    exact Or.inl rfl

variable [Fintype ι] [Fintype κ]

/-- The discrete supremal optimal transport value `min_{W ∈ Π(w, v)} discreteSupCost c W`. -/
def discreteWassersteinInfCost (c : ι → κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) : ℝ :=
  sInf ((fun W ↦ discreteSupCost c W) '' {W | MeasureTheory.IsDiscreteCoupling w v W})

/-- Definitional equation for `discreteWassersteinInfCost`. -/
theorem discreteWassersteinInfCost_def (c : ι → κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) :
    discreteWassersteinInfCost c w v =
      sInf ((fun W ↦ discreteSupCost c W) '' {W | MeasureTheory.IsDiscreteCoupling w v W}) := rfl

/-- Every discrete coupling bounds `discreteWassersteinInfCost` from above. -/
theorem discreteWassersteinInfCost_le_of_isDiscreteCoupling (c : ι → κ → ℝ)
    {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ} (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    discreteWassersteinInfCost c w v ≤ discreteSupCost c W :=
  csInf_le (finite_image_discreteSupCost c _).bddBelow ⟨W, hW, rfl⟩

/-- A lower bound on every discrete coupling bounds `discreteWassersteinInfCost` from below. -/
theorem le_discreteWassersteinInfCost {c : ι → κ → ℝ} {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) {a : ℝ}
    (h : ∀ W, MeasureTheory.IsDiscreteCoupling w v W → a ≤ discreteSupCost c W) :
    a ≤ discreteWassersteinInfCost c w v :=
  le_csInf (hne.image _) (by rintro _ ⟨W, hW, rfl⟩; exact h W hW)

/-- Nonnegativity of `discreteWassersteinInfCost` for nonnegative cost matrices. -/
theorem discreteWassersteinInfCost_nonneg {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (w : ι → ℝ) (v : κ → ℝ) : 0 ≤ discreteWassersteinInfCost c w v :=
  Real.sInf_nonneg (by rintro _ ⟨W, _, rfl⟩; exact discreteSupCost_nonneg hc W)

/-- Attainment of `discreteWassersteinInfCost` on any nonempty discrete transportation polytope. -/
theorem exists_isDiscreteCoupling_discreteSupCost_eq (c : ι → κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
      discreteSupCost c W = discreteWassersteinInfCost c w v := by
  classical
  have hfin := finite_image_discreteSupCost c {W | MeasureTheory.IsDiscreteCoupling w v W}
  have ⟨W₀, hW₀⟩ := hne
  have hsne : hfin.toFinset.Nonempty :=
    ⟨discreteSupCost c W₀, hfin.mem_toFinset.2 ⟨W₀, hW₀, rfl⟩⟩
  have hm_mem : hfin.toFinset.min' hsne ∈ (fun W ↦ discreteSupCost c W) ''
      {W | MeasureTheory.IsDiscreteCoupling w v W} :=
    hfin.mem_toFinset.1 (Finset.min'_mem _ hsne)
  have hinf : discreteWassersteinInfCost c w v = hfin.toFinset.min' hsne :=
    le_antisymm (csInf_le hfin.bddBelow hm_mem)
      (le_csInf (hne.image _) fun r hr ↦ Finset.min'_le hfin.toFinset r (hfin.mem_toFinset.2 hr))
  rcases hm_mem with ⟨W, hW, h⟩
  exact ⟨W, hW, h.trans hinf.symm⟩

/-- Every discrete coupling of a weight vector has at least one strictly positive entry. -/
theorem exists_pos_of_isDiscreteCoupling {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    ∃ i j, 0 < W i j := by
  by_contra hno
  push Not at hno
  have hzero : ∀ i j, W i j = 0 := fun i j ↦ le_antisymm (hno i j) (hW.nonneg i j)
  have hsum := hW.sum_sum_eq_one hw
  simp [hzero] at hsum

/-- Threshold characterization of `discreteWassersteinInfCost` for weight vectors. -/
theorem discreteWassersteinInfCost_le_iff (c : ι → κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) (t : ℝ) :
    discreteWassersteinInfCost c w v ≤ t ↔
      ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧ ∀ i j, t < c i j → W i j = 0 := by
  constructor
  · intro h
    obtain ⟨W, hW, heq⟩ := exists_isDiscreteCoupling_discreteSupCost_eq c
      (nonempty_setOf_isDiscreteCoupling hw hv)
    refine ⟨W, hW, ?_⟩
    rwa [← discreteSupCost_le_iff_eq_zero hW.nonneg (exists_pos_of_isDiscreteCoupling hw hW), heq]
  · rintro ⟨W, hW, h0⟩
    exact (discreteWassersteinInfCost_le_of_isDiscreteCoupling c hW).trans
      ((discreteSupCost_le_iff_eq_zero hW.nonneg (exists_pos_of_isDiscreteCoupling hw hW) t).2 h0)

/-- The discrete infinity Wasserstein distance `W_∞(w, v)`. -/
def discreteWassersteinInf [PseudoMetricSpace α] (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : ℝ :=
  discreteWassersteinInfCost (fun i j ↦ dist (x i) (y j)) w v

/-- Definitional equation for `discreteWassersteinInf`. -/
theorem discreteWassersteinInf_def [PseudoMetricSpace α] (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    discreteWassersteinInf x y w v =
      discreteWassersteinInfCost (fun i j ↦ dist (x i) (y j)) w v := rfl

/-- Nonnegativity of `discreteWassersteinInf`. -/
theorem discreteWassersteinInf_nonneg [PseudoMetricSpace α] (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : 0 ≤ discreteWassersteinInf x y w v :=
  discreteWassersteinInfCost_nonneg (fun _ _ ↦ dist_nonneg) w v

/-- Every discrete coupling bounds `discreteWassersteinInf` from above. -/
theorem discreteWassersteinInf_le_of_isDiscreteCoupling [PseudoMetricSpace α]
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    discreteWassersteinInf x y w v ≤ discreteSupDist x y W :=
  discreteWassersteinInfCost_le_of_isDiscreteCoupling _ hW

/-- A lower bound on every discrete coupling bounds `discreteWassersteinInf` from below. -/
theorem le_discreteWassersteinInf [PseudoMetricSpace α] (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) {a : ℝ}
    (h : ∀ W, MeasureTheory.IsDiscreteCoupling w v W → a ≤ discreteSupDist x y W) :
    a ≤ discreteWassersteinInf x y w v :=
  le_discreteWassersteinInfCost hne h

/-- Attainment of `discreteWassersteinInf` on any nonempty discrete transportation polytope. -/
theorem exists_isDiscreteCoupling_discreteSupDist_eq [PseudoMetricSpace α]
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
      discreteSupDist x y W = discreteWassersteinInf x y w v :=
  exists_isDiscreteCoupling_discreteSupCost_eq _ hne

/-- Threshold characterization of `discreteWassersteinInf` for weight vectors. -/
theorem discreteWassersteinInf_le_iff [PseudoMetricSpace α] (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) (t : ℝ) :
    discreteWassersteinInf x y w v ≤ t ↔
      ∃ W : ι → κ → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
        ∀ i j, t < dist (x i) (y j) → W i j = 0 :=
  discreteWassersteinInfCost_le_iff _ hw hv t

end InfinityExponent

/-! ### 5. Exact bridge for W_∞ and limit W_p → W_∞ -/

section BridgeInfAndLimit

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [PseudoMetricSpace α]

section BridgeInf

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Computes the `L^∞` seminorm of `edist` against a `discreteCouplingMeasure`. -/
theorem eLpNorm_top_discreteCouplingMeasure (x : ι → α) (y : κ → α) {W : ι → κ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) :
    eLpNorm (fun z : α × α ↦ edist z.1 z.2) ∞ (MeasureTheory.discreteCouplingMeasure x y W) =
      ENNReal.ofReal (discreteSupDist x y W) := by
  classical
  let π : Measure (α × α) := MeasureTheory.discreteCouplingMeasure x y W
  have hae : AEStronglyMeasurable (fun z : α × α ↦ edist z.1 z.2) π :=
    (MeasureTheory.aemeasurable_discreteCouplingMeasure x y W _).aestronglyMeasurable
  rw [eLpNorm_exponent_top hae]
  by_cases hne : ∃ i j, 0 < W i j
  · refine le_antisymm ?_ ?_
    · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      rw [ae_iff]
      simp only [π, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : 0 < W i j
      · have hnot : (x i, y j) ∉
            {z : α × α | ¬ ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal (discreteSupDist x y W)} := by
          simp only [Set.mem_ofPred_eq, not_not, eNorm_eq_self, edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_discreteSupDist hij)
        rw [Set.indicator_of_notMem hnot]
        simp
      · simp [ENNReal.ofReal_eq_zero.2 (not_lt.1 hij)]
    · obtain ⟨i₀, j₀, hij₀, heq⟩ := exists_dist_eq_discreteSupDist x y hne
      have hpos : π {(x i₀, y j₀)} ≠ 0 := by
        have hle : ENNReal.ofReal (W i₀ j₀) ≤ π {(x i₀, y j₀)} := by
          simp only [π, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure,
            MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
            Fintype.sum_prod_type]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i₀))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ j₀))
          simp
        exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hij₀) hle)
      have hae_le := ae_le_eLpNormEssSup (f := fun z : α × α ↦ edist z.1 z.2) (μ := π)
      have hpt : ‖edist (x i₀) (y j₀)‖ₑ ≤ eLpNormEssSup (fun z : α × α ↦ edist z.1 z.2) π := by
        by_contra hnot
        have hsub : ({(x i₀, y j₀)} : Set (α × α)) ⊆
            {z : α × α | ¬ ‖edist z.1 z.2‖ₑ ≤
              eLpNormEssSup (fun z : α × α ↦ edist z.1 z.2) π} := fun z hz ↦ by
          rw [Set.mem_singleton_iff] at hz; simpa [hz] using hnot
        exact hpos (measure_mono_null hsub (ae_iff.1 hae_le))
      simpa [eNorm_eq_self, edist_dist, heq] using hpt
  · push Not at hne
    have hzero : ∀ i j, W i j = 0 := fun i j ↦ le_antisymm (hne i j) (hW i j)
    have hπ0 : π = 0 := by simp [π, MeasureTheory.discreteCouplingMeasure_def, hzero]
    have hemp : {r : ℝ | ∃ i j, 0 < W i j ∧ r = dist (x i) (y j)} = ∅ := by
      ext r; simp [hzero]
    have hsup0 : discreteSupDist x y W = 0 := by
      rw [discreteSupDist_def, discreteSupCost_def, hemp, Real.sSup_empty]
    simp [hπ0, hsup0]

/-- **Exact bridge (`ℝ≥0∞` form) for `p = ∞`.** `TauCeti.wassersteinEDist ∞` between two
`finiteProbMeasure`s equals `ENNReal.ofReal (discreteWassersteinInf x y w v)`. -/
theorem wassersteinEDist_top_finiteProbMeasure_eq_ofReal (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    TauCeti.wassersteinEDist ∞
        (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v) =
      ENNReal.ofReal (discreteWassersteinInf x y w v) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupDist_eq x y
      (nonempty_setOf_isDiscreteCoupling hw hv)
    calc
      TauCeti.wassersteinEDist ∞
          (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v)
          ≤ eLpNorm (fun z : α × α ↦ edist z.1 z.2) ∞
              (MeasureTheory.discreteCouplingMeasure x y W) :=
            TauCeti.wassersteinEDist_le (MeasureTheory.isCoupling_discreteCouplingMeasure x y hW) ∞
      _ = ENNReal.ofReal (discreteSupDist x y W) :=
            eLpNorm_top_discreteCouplingMeasure x y hW.nonneg
      _ = ENNReal.ofReal (discreteWassersteinInf x y w v) := by rw [hWeq]
  · refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    obtain ⟨W, hW, rfl⟩ :=
      MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y hw hv hπ
    rw [eLpNorm_top_discreteCouplingMeasure x y hW.nonneg]
    exact ENNReal.ofReal_le_ofReal (discreteWassersteinInf_le_of_isDiscreteCoupling x y hW)

/-- **Exact bridge (`ℝ` form) for `p = ∞`.** `discreteWassersteinInf x y w v` equals the
`.toReal` value of `TauCeti.wassersteinEDist ∞`. -/
theorem discreteWassersteinInf_eq_toReal_wassersteinEDist_top (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteWassersteinInf x y w v =
      (TauCeti.wassersteinEDist ∞
        (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v)).toReal := by
  rw [wassersteinEDist_top_finiteProbMeasure_eq_ofReal x y hw hv,
    ENNReal.toReal_ofReal (discreteWassersteinInf_nonneg x y w v)]

/-- Specialization of the infinity-Wasserstein bridge to a finite subset
`X : Finset (EuclideanSpace ℝ (Fin n))` via `Subtype.val`. -/
theorem discreteWassersteinInf_euclidean_eq_toReal_wassersteinEDist_top {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ ν : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    discreteWassersteinInf Subtype.val Subtype.val μ ν =
      (TauCeti.wassersteinEDist ∞
        (MeasureTheory.finiteProbMeasure Subtype.val μ)
        (MeasureTheory.finiteProbMeasure Subtype.val ν)).toReal :=
  discreteWassersteinInf_eq_toReal_wassersteinEDist_top Subtype.val Subtype.val hμ hν

end BridgeInf

section Limit

/-- For any `0 < p`, `discreteWasserstein p ≤ discreteWassersteinInf`. -/
theorem discreteWasserstein_le_discreteWassersteinInf {p : ℝ} (hp : 0 < p)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteWasserstein p x y w v ≤ discreteWassersteinInf x y w v := by
  obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupDist_eq x y
    (nonempty_setOf_isDiscreteCoupling hw hv)
  have hle : discreteTransportCostP p x y W ≤ discreteSupDist x y W ^ p := by
    rw [discreteTransportCostP_eq_sum]
    calc
      ∑ i, ∑ j, dist (x i) (y j) ^ p * W i j
          ≤ ∑ i, ∑ j, discreteSupDist x y W ^ p * W i j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hij : 0 < W i j
            · exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow dist_nonneg (dist_le_discreteSupDist hij) hp.le)
                (hW.nonneg i j)
            · simp [le_antisymm (not_lt.1 hij) (hW.nonneg i j)]
      _ = discreteSupDist x y W ^ p * ∑ i, ∑ j, W i j := by simp_rw [← Finset.mul_sum]
      _ = discreteSupDist x y W ^ p := by rw [hW.sum_sum_eq_one hw, mul_one]
  calc
    discreteWasserstein p x y w v ≤ discreteTransportCostP p x y W ^ (1 / p) :=
      discreteWasserstein_le_rpow_of_isDiscreteCoupling hp x y hW
    _ ≤ (discreteSupDist x y W ^ p) ^ (1 / p) := Real.rpow_le_rpow
        (discreteTransportCostP_nonneg p x y hW.nonneg) hle (one_div_nonneg.2 hp.le)
    _ = discreteSupDist x y W := by
        rw [← Real.rpow_mul (discreteSupDist_nonneg x y W), mul_one_div_cancel hp.ne',
          Real.rpow_one]
    _ = discreteWassersteinInf x y w v := hWeq

/-- Monotonicity of `discreteWasserstein p` in the exponent `p` for `0 < p ≤ q`. -/
theorem discreteWasserstein_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteWasserstein p x y w v ≤ discreteWasserstein q x y w v := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure x w) :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure x hw
  have hW := TauCeti.wassersteinEDist_mono_exponent (X := α) (ENNReal.ofReal_le_ofReal hpq)
    (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure y v)
  rw [wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp x y hw hv,
    wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hq x y hw hv] at hW
  exact (ENNReal.ofReal_le_ofReal_iff (discreteWasserstein_nonneg q x y w v)).1 hW

/-- **Limit theorem.** As `p → ∞`, `discreteWasserstein p x y w v` converges to
`discreteWassersteinInf x y w v`. -/
theorem tendsto_discreteWasserstein_atTop (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    Tendsto (fun p : ℝ ↦ discreteWasserstein p x y w v) atTop
      (𝓝 (discreteWassersteinInf x y w v)) := by
  classical
  let d : ℝ := discreteWassersteinInf x y w v
  have hd : 0 ≤ d := discreteWassersteinInf_nonneg x y w v
  by_cases hd0 : d = 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
      simpa [d, hd0] using discreteWasserstein_nonneg p x y w v
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      simpa [d, hd0] using discreteWasserstein_le_discreteWassersteinInf hp x y hw hv
  let g : (ι → κ → ℝ) → ℝ := fun W ↦ ∑ i, ∑ j, if d ≤ dist (x i) (y j) then W i j else 0
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ by
      split_ifs <;> [exact (continuous_apply j).comp (continuous_apply i); exact continuous_const]
  obtain ⟨W₀, hW₀, hmin⟩ :=
    (MeasureTheory.isCompact_setOf_isDiscreteCoupling w v).exists_isMinOn
      (nonempty_setOf_isDiscreteCoupling hw hv) hg_cont.continuousOn
  let δ : ℝ := g W₀
  have hδpos : 0 < δ := by
    have hsup : d ≤ discreteSupDist x y W₀ :=
      discreteWassersteinInf_le_of_isDiscreteCoupling x y hW₀
    obtain ⟨i₀, j₀, hij₀, heq⟩ :=
      exists_dist_eq_discreteSupDist x y (exists_pos_of_isDiscreteCoupling hw hW₀)
    have hge : d ≤ dist (x i₀) (y j₀) := heq ▸ hsup
    have hle : W₀ i₀ j₀ ≤ g W₀ := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> [exact hW₀.nonneg i j; exact le_rfl]) (Finset.mem_univ i₀))
      refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ by
        split_ifs <;> [exact hW₀.nonneg i₀ j; exact le_rfl]) (Finset.mem_univ j₀))
      simp [hge]
    exact lt_of_lt_of_le hij₀ hle
  have hlower : ∀ p : ℝ, 0 < p → d * δ ^ (1 / p) ≤ discreteWasserstein p x y w v := fun p hp ↦ by
    have hpow_le : d ^ p * δ ≤ discreteWassersteinPow p x y w v := by
      refine le_discreteWassersteinPow p x y (nonempty_setOf_isDiscreteCoupling hw hv)
        fun W hW ↦ ?_
      calc
        d ^ p * δ ≤ d ^ p * g W :=
            mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin W hW) (Real.rpow_nonneg hd p)
        _ = ∑ i, ∑ j, d ^ p * (if d ≤ dist (x i) (y j) then W i j else 0) := by
            simp only [g, Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, dist (x i) (y j) ^ p * W i j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with h
            · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd h hp.le) (hW.nonneg i j)
            · rw [mul_zero]; exact mul_nonneg (Real.rpow_nonneg dist_nonneg p) (hW.nonneg i j)
        _ = discreteTransportCostP p x y W := (discreteTransportCostP_eq_sum p x y W).symm
    calc
      d * δ ^ (1 / p) = (d ^ p) ^ (1 / p) * δ ^ (1 / p) := by
          rw [← Real.rpow_mul hd, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ = (d ^ p * δ) ^ (1 / p) := (Real.mul_rpow (Real.rpow_nonneg hd p) hδpos.le).symm
      _ ≤ discreteWassersteinPow p x y w v ^ (1 / p) := Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hd p) hδpos.le) hpow_le (one_div_nonneg.2 hp.le)
      _ = discreteWasserstein p x y w v := (discreteWasserstein_def p x y w v).symm
  have hlim_low : Tendsto (fun p : ℝ ↦ d * δ ^ (1 / p)) atTop (𝓝 d) := by
    have hrpow : Tendsto (fun p : ℝ ↦ δ ^ (1 / p)) atTop (𝓝 (δ ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (a := δ) hδpos.ne').tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [Real.rpow_zero] using tendsto_const_nhds.mul hrpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; exact hlower p hp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact discreteWasserstein_le_discreteWassersteinInf hp x y hw hv

/-- `discreteWassersteinInf` equals the supremum of `discreteWasserstein p` over `p > 0`. -/
theorem discreteWassersteinInf_eq_iSup (x : ι → α) (y : κ → α)
    {w : ι → ℝ} {v : κ → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteWassersteinInf x y w v =
      ⨆ p : {r : ℝ // 0 < r}, discreteWasserstein p.1 x y w v := by
  have hbdd : BddAbove (Set.range fun p : {r : ℝ // 0 < r} ↦
      discreteWasserstein p.1 x y w v) :=
    ⟨discreteWassersteinInf x y w v, by
      rintro _ ⟨p, rfl⟩; exact discreteWasserstein_le_discreteWassersteinInf p.2 x y hw hv⟩
  refine le_antisymm ?_
    (ciSup_le fun p ↦ discreteWasserstein_le_discreteWassersteinInf p.2 x y hw hv)
  refine le_of_tendsto (tendsto_discreteWasserstein_atTop x y hw hv) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  exact le_ciSup hbdd ⟨p, hp⟩

end Limit

end BridgeInfAndLimit

/-! ### 6. Metric structure and the Wasserstein Projection Problem -/

section MetricAndProjection

section MetricProperties

variable {ι α : Type*} [Fintype ι] [PseudoMetricSpace α]

/-- Self-distance vanishes for `discreteWasserstein p` (`0 < p`). -/
theorem discreteWasserstein_self {p : ℝ} (hp : 0 < p) (x : ι → α)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : discreteWasserstein p x x w w = 0 := by
  classical
  refine le_antisymm ?_ (discreteWasserstein_nonneg p x x w w)
  have hle := discreteWasserstein_le_rpow_of_isDiscreteCoupling hp x x
    (MeasureTheory.isDiscreteCoupling_diag hw)
  have hcost : discreteTransportCostP p x x (fun i j ↦ if i = j then w i else 0) = 0 := by
    rw [discreteTransportCostP_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · subst h; simp [Real.zero_rpow hp.ne']
    · simp
  rwa [hcost, Real.zero_rpow (one_div_pos.2 hp).ne'] at hle

private lemma discreteWassersteinPow_le_comm {ι' κ' α' : Type*} [Fintype ι'] [Fintype κ']
    [PseudoMetricSpace α'] (p : ℝ) (x : ι' → α') (y : κ' → α') (w : ι' → ℝ) (v : κ' → ℝ) :
    discreteWassersteinPow p x y w v ≤ discreteWassersteinPow p y x v w := by
  by_cases hne : {W : κ' → ι' → ℝ | MeasureTheory.IsDiscreteCoupling v w W}.Nonempty
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteTransportCostP_eq p y x hne
    have hWt : discreteTransportCostP p x y (fun i j ↦ W j i) = discreteTransportCostP p y x W := by
      rw [discreteTransportCostP_eq_sum, discreteTransportCostP_eq_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [dist_comm]
    exact (discreteWassersteinPow_le_of_isDiscreteCoupling p x y
      (MeasureTheory.isDiscreteCoupling_symm hW)).trans_eq (hWt.trans hWeq)
  · have hemp : {W : ι' → κ' → ℝ | MeasureTheory.IsDiscreteCoupling w v W} = ∅ := by
      ext W; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hW ↦ hne ⟨fun j i ↦ W i j, MeasureTheory.isDiscreteCoupling_symm hW⟩
    rw [discreteWassersteinPow_eq_sInf, discreteWassersteinPow_eq_sInf, hemp,
      Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty, Set.image_empty]

/-- Symmetry of `discreteWasserstein p` on arbitrary pseudometric spaces. -/
theorem discreteWasserstein_comm (p : ℝ) (x : ι → α) {κ : Type*} [Fintype κ] (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    discreteWasserstein p x y w v = discreteWasserstein p y x v w := by
  rw [discreteWasserstein_def, discreteWasserstein_def,
    le_antisymm (discreteWassersteinPow_le_comm p x y w v)
      (discreteWassersteinPow_le_comm p y x v w)]

/-- Self-distance vanishes for `discreteWassersteinInf`. -/
theorem discreteWassersteinInf_self (x : ι → α) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    discreteWassersteinInf x x w w = 0 := by
  classical
  refine le_antisymm ?_ (discreteWassersteinInf_nonneg x x w w)
  refine (discreteWassersteinInf_le_of_isDiscreteCoupling x x
    (MeasureTheory.isDiscreteCoupling_diag hw)).trans_eq ?_
  rw [discreteSupDist_def, discreteSupCost_def]
  have hsub : {r : ℝ | ∃ i j, 0 < (if i = j then w i else 0) ∧ r = dist (x i) (x j)} ⊆ {0} := by
    rintro r ⟨i, j, hij, rfl⟩
    by_cases h : i = j <;> [subst h; simp [h] at hij]
    simp
  refine le_antisymm ?_ (Real.sSup_nonneg fun r ⟨i, j, _, hr⟩ ↦ hr ▸ dist_nonneg)
  by_cases hne : {r : ℝ | ∃ i j, 0 < (if i = j then w i else 0) ∧ r = dist (x i) (x j)}.Nonempty
  · exact csSup_le hne fun r hr ↦ le_of_eq (Set.mem_singleton_iff.1 (hsub hr))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

private lemma discreteWassersteinInf_le_comm {ι' κ' α' : Type*} [Fintype ι'] [Fintype κ']
    [PseudoMetricSpace α'] (x : ι' → α') (y : κ' → α') (w : ι' → ℝ) (v : κ' → ℝ) :
    discreteWassersteinInf x y w v ≤ discreteWassersteinInf y x v w := by
  by_cases hne : {W : κ' → ι' → ℝ | MeasureTheory.IsDiscreteCoupling v w W}.Nonempty
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupDist_eq y x hne
    have hsup : discreteSupDist x y (fun i j ↦ W j i) = discreteSupDist y x W := by
      rw [discreteSupDist_def, discreteSupCost_def, discreteSupDist_def, discreteSupCost_def]
      congr 1; ext r; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨j, i, hij, h.trans (dist_comm _ _)⟩,
        fun ⟨j, i, hji, h⟩ ↦ ⟨i, j, hji, h.trans (dist_comm _ _)⟩⟩
    exact (discreteWassersteinInf_le_of_isDiscreteCoupling x y
      (MeasureTheory.isDiscreteCoupling_symm hW)).trans_eq (hsup.trans hWeq)
  · have hemp : {W : ι' → κ' → ℝ | MeasureTheory.IsDiscreteCoupling w v W} = ∅ := by
      ext W; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hW ↦ hne ⟨fun j i ↦ W i j, MeasureTheory.isDiscreteCoupling_symm hW⟩
    rw [discreteWassersteinInf_def, discreteWassersteinInfCost_def,
      discreteWassersteinInf_def, discreteWassersteinInfCost_def, hemp,
      Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty, Set.image_empty]

/-- Symmetry of `discreteWassersteinInf` on arbitrary pseudometric spaces. -/
theorem discreteWassersteinInf_comm (x : ι → α) {κ : Type*} [Fintype κ] (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    discreteWassersteinInf x y w v = discreteWassersteinInf y x v w :=
  le_antisymm (discreteWassersteinInf_le_comm x y w v) (discreteWassersteinInf_le_comm y x v w)

end MetricProperties

section EuclideanMetric

variable {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}

/-- Separation of `TauCeti.wassersteinEDist` on weight vectors supported on `X`, for `p ≠ 0`. -/
theorem wassersteinEDist_finiteProbMeasure_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0)
    {μ ν : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    TauCeti.wassersteinEDist p
        (MeasureTheory.finiteProbMeasure Subtype.val μ)
        (MeasureTheory.finiteProbMeasure Subtype.val ν) = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ TauCeti.wassersteinEDist_self p _⟩
  have hmeas := TauCeti.eq_of_wassersteinEDist_eq_zero hp
    (MeasureTheory.finiteProbMeasure Subtype.val μ)
    (MeasureTheory.finiteProbMeasure Subtype.val ν) h
  exact (finiteProbMeasure_inj_of_injective Subtype.val_injective hμ.nonneg hν.nonneg).1 hmeas

/-- Separation of `discreteWasserstein p` (`0 < p`) on weight vectors supported on `X`. -/
theorem discreteWasserstein_eq_zero_iff {p : ℝ} (hp : 0 < p)
    {μ ν : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    discreteWasserstein p Subtype.val Subtype.val μ ν = 0 ↔ μ = ν := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hle : discreteWasserstein p Subtype.val Subtype.val μ ν ≤ 0 ↔
      discreteWasserstein p Subtype.val Subtype.val μ ν = 0 :=
    ⟨fun h ↦ le_antisymm h (discreteWasserstein_nonneg p Subtype.val Subtype.val μ ν), le_of_eq⟩
  rw [← wassersteinEDist_finiteProbMeasure_eq_zero_iff (X := X) hp0 hμ hν,
    wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp Subtype.val Subtype.val
      hμ hν, ENNReal.ofReal_eq_zero, hle]

/-- Separation of `discreteWassersteinInf` on weight vectors supported on `X`. -/
theorem discreteWassersteinInf_eq_zero_iff
    {μ ν : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    discreteWassersteinInf Subtype.val Subtype.val μ ν = 0 ↔ μ = ν := by
  have hle : discreteWassersteinInf Subtype.val Subtype.val μ ν ≤ 0 ↔
      discreteWassersteinInf Subtype.val Subtype.val μ ν = 0 :=
    ⟨fun h ↦ le_antisymm h (discreteWassersteinInf_nonneg Subtype.val Subtype.val μ ν), le_of_eq⟩
  rw [← wassersteinEDist_finiteProbMeasure_eq_zero_iff (X := X) ENNReal.top_ne_zero hμ hν,
    wassersteinEDist_top_finiteProbMeasure_eq_ofReal Subtype.val Subtype.val hμ hν,
    ENNReal.ofReal_eq_zero, hle]

/-- Triangle inequality for `discreteWasserstein p` (`1 ≤ p`) on weight vectors supported on `X`. -/
theorem discreteWasserstein_triangle {p : ℝ} (hp : 1 ≤ p)
    {μ ν ρ : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hν : MeasureTheory.IsWeightVec ν) (hρ : MeasureTheory.IsWeightVec ρ) :
    discreteWasserstein p Subtype.val Subtype.val μ ρ ≤
      discreteWasserstein p Subtype.val Subtype.val μ ν +
      discreteWasserstein p Subtype.val Subtype.val ν ρ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin n))
    measurable_edist hp1
    (MeasureTheory.finiteProbMeasure Subtype.val μ)
    (MeasureTheory.finiteProbMeasure Subtype.val ν)
    (MeasureTheory.finiteProbMeasure Subtype.val ρ)
  rw [wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp0 _ _ hμ hρ,
    wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp0 _ _ hμ hν,
    wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp0 _ _ hν hρ,
    ← ENNReal.ofReal_add (discreteWasserstein_nonneg p _ _ μ ν)
      (discreteWasserstein_nonneg p _ _ ν ρ)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (discreteWasserstein_nonneg p _ _ μ ν)
    (discreteWasserstein_nonneg p _ _ ν ρ))).1 htri

/-- Triangle inequality for `discreteWassersteinInf` on weight vectors supported on `X`. -/
theorem discreteWassersteinInf_triangle {μ ν ρ : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hρ : MeasureTheory.IsWeightVec ρ) :
    discreteWassersteinInf Subtype.val Subtype.val μ ρ ≤
      discreteWassersteinInf Subtype.val Subtype.val μ ν +
      discreteWassersteinInf Subtype.val Subtype.val ν ρ := by
  have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin n))
    measurable_edist le_top
    (MeasureTheory.finiteProbMeasure Subtype.val μ)
    (MeasureTheory.finiteProbMeasure Subtype.val ν)
    (MeasureTheory.finiteProbMeasure Subtype.val ρ)
  rw [wassersteinEDist_top_finiteProbMeasure_eq_ofReal _ _ hμ hρ,
    wassersteinEDist_top_finiteProbMeasure_eq_ofReal _ _ hμ hν,
    wassersteinEDist_top_finiteProbMeasure_eq_ofReal _ _ hν hρ,
    ← ENNReal.ofReal_add (discreteWassersteinInf_nonneg _ _ μ ν)
      (discreteWassersteinInf_nonneg _ _ ν ρ)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (discreteWassersteinInf_nonneg _ _ μ ν)
    (discreteWassersteinInf_nonneg _ _ ν ρ))).1 htri

end EuclideanMetric

end MetricAndProjection

end Papers.arxiv_2508_10589
