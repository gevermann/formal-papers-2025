module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Clarke, Bartolomeo Stellato,
   "Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization", arXiv:2512.03547,
   https://arxiv.org/abs/2512.03547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03547.Setup
public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Convex Surrogate Losses for Hierarchical Mixed-Integer Optimization

Formalizes Sections 3.1–3.5 and Table 1 of Clarke and Stellato (`arXiv:2512.03547`), excluding
Lemma 3.1 and Theorem 3.1(4): cost regularity assumptions (`Assumption 3.1`), the general surrogate
loss (`\eqref{eq:linloss}`), convexity, exact and `ε`-subgradients, zero-loss optimality and
uniqueness (`Theorem 3.1(1)–(3)`), the GSPO+, ASL (including the Euclidean `ℓ²` instantiation),
zero-loss (with sharp uniqueness repair and counterexample), generalized-penalty, and
Fenchel–Young specializations (Sections 3.1–3.4, including the canonical `VariationalAnalysis`
Fenchel–Young gap bridge and positive/negative Table 1 results), and the approximation-error bound
(`Theorem 3.2`).

## Source correspondence

Read against `main_arxiv.tex` (`arXiv:2512.03547`, lines 553–896):
- Section 3: `CostAssumption`, `genLoss`
  (`\eqref{eq:linloss}`), `Theorem 3.1` (`\label{thm:derivative}`, items (1)–(3)), `Table 1`
  (`\label{tab:losses}`, lines 695–701).
- Sections 3.1–3.4: `gspoPlusLoss` (`\eqref{eq:gspo}`), `aslLoss` (`\eqref{eq:asl}`), `l2Dist`
  (Table 1, line 699), `zeroLoss` (`\eqref{eq:oloss}`, Table 1, line 700), `nonlinearMinimizers`
  (`\eqref{eq:nonlinearpredictor}`), `nonlinearSuboptimalityLoss`, `generalizedPenaltyLoss`
  (`\eqref{eq:genloss}`), `fenchelYoungLoss`, `sqNorm` (Table 1, line 701), and
  `fenchelYoungLoss_coe_eq_fenchelYoungGap`.
- Section 3.5: `approxGenLoss`, `suboptimality_le_of_approxGenLoss_le`.

## Formalization Notes

- Table 1 (`\label{tab:losses}`, line 700, `Z`-loss): the table claims
  `\ell_Z(cHat) = 0 \implies \ell_{SUB}(cHat) = 0` whenever `cHat ≠ 0`. This fails whenever
  `upperMinimizers X cHat` is non-singleton (`counterexample_table1_zeroLoss_nonzero`); the sharp
  repair requires uniqueness of the upper minimizer
  (`suboptimalityLoss_eq_zero_of_zeroLoss_eq_zero_of_unique`).
- Section 3.4 (`\eqref{eq:genloss}`, lines 810 & 815): `\eqref{eq:genloss}` uses
  `+ cHat ⬝ᵥ (x - xStar)` rather than `- cHat ⬝ᵥ (x - xStar)`, so setting `Ω = 0` recovers
  `genLoss` at `-cHat` (`generalizedPenaltyLoss_zero_neg`) rather than at `cHat`
  (`counterexample_genloss_sign`).
- Table 1 (`\label{tab:losses}`, line 701, `FY`-loss): the table claims
  `\ell_{FY}(cHat) = 0 \implies \ell_{SUB}(cHat) = 0` for `Ω(x) = ‖x‖₂²`. This holds on convex `X`
  with strictly convex `Ω` (`nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_neg_eq_zero`,
  `nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_sqNorm_neg_eq_zero`), but fails on
  non-convex binary sets (`counterexample_table1_fenchelYoung_nonconvex`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_03547

open Set

/-! ### Private Boundedness, Supremum-Shift, and Convexity Helpers -/

section PrivateHelpers

private lemma bddAbove_zero_image {α : Type*} (S : Set α) :
    BddAbove ((fun _ : α ↦ (0 : ℝ)) '' S) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩

private lemma bddBelow_zero_image {α : Type*} (S : Set α) :
    BddBelow ((fun _ : α ↦ (0 : ℝ)) '' S) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩

private lemma bddAbove_image_add_mul_dotProduct_of_isBounded {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {φ : (n → ℝ) → ℝ}
    (hφ : BddAbove (φ '' X)) (x₀ cHat : n → ℝ) (σ : ℝ) :
    BddAbove ((fun x ↦ φ x + σ * (cHat ⬝ᵥ (x - x₀))) '' X) := by
  obtain ⟨M, hM⟩ := hφ
  have hcoord : ∀ i : n, ∃ R : ℝ, ∀ x ∈ X, |x i| ≤ R := fun i ↦ by
    obtain ⟨R, hR⟩ := (hX.image_eval i).subset_closedBall 0
    exact ⟨R, fun x hx ↦ by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hR ⟨x, hx, rfl⟩⟩
  choose R hR using hcoord
  refine ⟨M + |σ| * ∑ i : n, |cHat i| * (R i + |x₀ i|), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdot : |cHat ⬝ᵥ (x - x₀)| ≤ ∑ i : n, |cHat i| * (R i + |x₀ i|) := by
    calc |cHat ⬝ᵥ (x - x₀)|
        = |∑ i : n, cHat i * (x i - x₀ i)| := rfl
      _ ≤ ∑ i : n, |cHat i * (x i - x₀ i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : n, |cHat i| * |x i - x₀ i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : n, |cHat i| * (R i + |x₀ i|) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((abs_sub (x i) (x₀ i)).trans (add_le_add (hR i x hx) le_rfl))
          (abs_nonneg _)
  have hmul : σ * (cHat ⬝ᵥ (x - x₀)) ≤ |σ| * ∑ i : n, |cHat i| * (R i + |x₀ i|) :=
    (le_abs_self _).trans ((abs_mul σ _).trans_le (mul_le_mul_of_nonneg_left hdot (abs_nonneg _)))
  exact add_le_add (hM (mem_image_of_mem φ hx)) hmul

private lemma sSup_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} (hf : BddAbove (f '' S)) (a : ℝ) :
    sSup ((fun x ↦ f x + a) '' S) = sSup (f '' S) + a := by
  have hfa : BddAbove ((fun x ↦ f x + a) '' S) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨M + a, by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hM (mem_image_of_mem f hx)) le_rfl⟩
  refine le_antisymm (csSup_le (hS.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact add_le_add (le_csSup hf (mem_image_of_mem f hx)) le_rfl
  · suffices h : sSup (f '' S) ≤ sSup ((fun x ↦ f x + a) '' S) - a by linarith
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle := le_csSup hfa (mem_image_of_mem (fun z ↦ f z + a) hx)
    linarith

private lemma convexOn_sSup_affine {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) (hne : X.Nonempty) {φ : (n → ℝ) → ℝ}
    (hφ : BddAbove (φ '' X)) (x₀ : n → ℝ) (σ : ℝ) :
    ConvexOn ℝ Set.univ
      (fun cHat ↦ sSup ((fun x ↦ φ x + σ * (cHat ⬝ᵥ (x - x₀))) '' X)) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ csSup_le (hne.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have h1 := le_csSup (bddAbove_image_add_mul_dotProduct_of_isBounded hX hφ x₀ c₁ σ) ⟨x, hx, rfl⟩
  have h2 := le_csSup (bddAbove_image_add_mul_dotProduct_of_isBounded hX hφ x₀ c₂ σ) ⟨x, hx, rfl⟩
  have hid : φ x + σ * ((a • c₁ + b • c₂) ⬝ᵥ (x - x₀)) =
      a * (φ x + σ * (c₁ ⬝ᵥ (x - x₀))) + b * (φ x + σ * (c₂ ⬝ᵥ (x - x₀))) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc φ x + σ * (a * (c₁ ⬝ᵥ (x - x₀)) + b * (c₂ ⬝ᵥ (x - x₀)))
        = (a + b) * φ x + σ * (a * (c₁ ⬝ᵥ (x - x₀)) + b * (c₂ ⬝ᵥ (x - x₀))) := by
          rw [hab, one_mul]
      _ = a * (φ x + σ * (c₁ ⬝ᵥ (x - x₀))) + b * (φ x + σ * (c₂ ⬝ᵥ (x - x₀))) := by ring
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma continuous_dotProduct_sub {n : Type*} [Fintype n] (cHat x₀ : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ cHat ⬝ᵥ (x - x₀)) := by
  simp only [dotProduct, Pi.sub_apply]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).sub continuous_const)

end PrivateHelpers

/-! ### Assumption 3.1 and General Surrogate Loss -/

section GeneralSurrogate

/-- Regularity assumptions on the surrogate target function `g` and reference minimizer `xStar` on
the upper-level decision set `X` (`Assumption 3.1`). -/
structure CostAssumption {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g : (n → ℝ) → ℝ)
    (xStar : n → ℝ) : Prop where
  /-- Feasibility of the optimal reference decision `xStar ∈ X`. -/
  mem : xStar ∈ X
  /-- Optimality of `xStar` for `g` on `X`. -/
  isMin : IsMinOn g X xStar
  /-- Upper boundedness of `g` on `X`. -/
  bddAbove : BddAbove (g '' X)
  /-- Lower boundedness of `g` on `X`. -/
  bddBelow : BddBelow (g '' X)
  /-- Upper semicontinuity of `g` on `X`. -/
  upperSemicontinuous : UpperSemicontinuousOn g X

/-- Under `CostAssumption X g xStar`, the feasible set `X` is nonempty. -/
lemma CostAssumption.nonempty {n : Type*} [Fintype n] {X : Set (n → ℝ)} {g : (n → ℝ) → ℝ}
    {xStar : n → ℝ} (hcost : CostAssumption X g xStar) : X.Nonempty :=
  ⟨xStar, hcost.mem⟩

/-- General surrogate loss `\ell_{GEN}(cHat) = sup_{x ∈ X} {g(x) - g(xStar) - cHat ⬝ᵥ (x - xStar)}`
from `\eqref{eq:linloss}`. -/
def genLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) : ℝ :=
  sSup ((fun x ↦ g x - g xStar - cHat ⬝ᵥ (x - xStar)) '' X)

/-- Unfolding lemma for `genLoss`. -/
lemma genLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) :
    genLoss X g xStar cHat = sSup ((fun x ↦ g x - g xStar - cHat ⬝ᵥ (x - xStar)) '' X) := rfl

/-- Boundedness of `X` and upper boundedness of `g` on `X` bound the inner `genLoss` image. -/
lemma bddAbove_genLoss_image_of_isBounded {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    (xStar cHat : n → ℝ) :
    BddAbove ((fun x ↦ g x - g xStar - cHat ⬝ᵥ (x - xStar)) '' X) := by
  have hgsub : BddAbove ((fun x ↦ g x - g xStar) '' X) := by
    obtain ⟨M, hM⟩ := hg
    exact ⟨M - g xStar, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_right (hM ⟨x, hx, rfl⟩) _⟩
  simpa only [neg_one_mul, ← sub_eq_add_neg] using
    bddAbove_image_add_mul_dotProduct_of_isBounded hX hgsub xStar cHat (-1)

/-- Pointwise lower bound `g x - g xStar - cHat ⬝ᵥ (x - xStar) ≤ genLoss X g xStar cHat`. -/
lemma le_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)} {g : (n → ℝ) → ℝ}
    (xStar cHat : n → ℝ) {x : n → ℝ}
    (hbdd : BddAbove ((fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) '' X)) (hx : x ∈ X) :
    g x - g xStar - cHat ⬝ᵥ (x - xStar) ≤ genLoss X g xStar cHat :=
  le_csSup hbdd (mem_image_of_mem _ hx)

/-- Pointwise lower bound on `genLoss` when `X` is bounded and `g` is bounded above on `X`. -/
lemma le_genLoss_of_isBounded {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    (xStar cHat : n → ℝ) {x : n → ℝ} (hx : x ∈ X) :
    g x - g xStar - cHat ⬝ᵥ (x - xStar) ≤ genLoss X g xStar cHat :=
  le_genLoss xStar cHat (bddAbove_genLoss_image_of_isBounded hX hg xStar cHat) hx

/-- Nonnegativity of `genLoss` when `xStar ∈ X` and the inner objective is bounded above. -/
theorem genLoss_nonneg {n : Type*} [Fintype n] {X : Set (n → ℝ)} {g : (n → ℝ) → ℝ}
    {xStar cHat : n → ℝ} (hxStar : xStar ∈ X)
    (hbdd : BddAbove ((fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) '' X)) :
    0 ≤ genLoss X g xStar cHat := by
  simpa only [sub_self, dotProduct_zero, sub_zero] using le_genLoss xStar cHat hbdd hxStar

/-- Nonnegativity of `genLoss` on a bounded set `X` containing `xStar`. -/
theorem genLoss_nonneg_of_isBounded {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    {xStar : n → ℝ} (hxStar : xStar ∈ X) (cHat : n → ℝ) :
    0 ≤ genLoss X g xStar cHat :=
  genLoss_nonneg hxStar (bddAbove_genLoss_image_of_isBounded hX hg xStar cHat)

/-- If `x ∈ X` maximizes the inner objective of `genLoss`, then `genLoss` attains that value. -/
lemma genLoss_eq_of_isMaxOn {n : Type*} [Fintype n] {X : Set (n → ℝ)} {g : (n → ℝ) → ℝ}
    {xStar cHat x : n → ℝ} (hx : x ∈ X)
    (hmax : IsMaxOn (fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) X x) :
    genLoss X g xStar cHat = g x - g xStar - cHat ⬝ᵥ (x - xStar) := by
  have hbdd : BddAbove ((fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) '' X) :=
    ⟨g x - g xStar - cHat ⬝ᵥ (x - xStar), by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  exact le_antisymm (csSup_le (Set.Nonempty.image _ ⟨x, hx⟩) fun _ ⟨_, hz, h⟩ ↦ h ▸ hmax hz)
    (le_genLoss xStar cHat hbdd hx)

/-- On a compact set `X`, `Assumption 3.1` guarantees attainment of the supremum in `genLoss`. -/
theorem exists_isMaxOn_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) (cHat : n → ℝ) :
    ∃ x ∈ X, IsMaxOn (fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) X x ∧
      genLoss X g xStar cHat = g x - g xStar - cHat ⬝ᵥ (x - xStar) := by
  have hcont : Continuous (fun z : n → ℝ ↦ -(g xStar) - cHat ⬝ᵥ (z - xStar)) :=
    continuous_const.sub (continuous_dotProduct_sub cHat xStar)
  have husc : UpperSemicontinuousOn (fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) X := by
    have heq : (fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) =
        fun z ↦ g z + (-(g xStar) - cHat ⬝ᵥ (z - xStar)) := by ext z; ring
    exact heq ▸ hcost.upperSemicontinuous.add hcont.continuousOn.upperSemicontinuousOn
  obtain ⟨x, hx, hmax⟩ := husc.exists_isMaxOn hcost.nonempty hcomp
  exact ⟨x, hx, hmax, genLoss_eq_of_isMaxOn hx hmax⟩

end GeneralSurrogate

/-! ### Theorem 3.1(1)–(3): Convexity, Subgradients, and Zero-Loss Optimality -/

section TheoremDerivative

/-- `Theorem 3.1(1)`: `genLoss X g xStar` is convex on `ℝ^n`. -/
theorem convexOn_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    {xStar : n → ℝ} (hxStar : xStar ∈ X) :
    ConvexOn ℝ Set.univ (genLoss X g xStar) := by
  have hgsub : BddAbove ((fun x ↦ g x - g xStar) '' X) := by
    obtain ⟨M, hM⟩ := hg
    exact ⟨M - g xStar, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_right (hM ⟨x, hx, rfl⟩) _⟩
  have hconv := convexOn_sSup_affine hX ⟨xStar, hxStar⟩ hgsub xStar (-1)
  have heq : (fun cHat ↦ sSup ((fun x ↦ g x - g xStar + (-1) * (cHat ⬝ᵥ (x - xStar))) '' X)) =
      genLoss X g xStar := by
    ext cHat; simp only [genLoss_def, neg_one_mul, ← sub_eq_add_neg]
  rwa [heq] at hconv

/-- `Theorem 3.1(1)` under compactness of `X` and `Assumption 3.1`. -/
theorem convexOn_genLoss_of_isCompact {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) :
    ConvexOn ℝ Set.univ (genLoss X g xStar) :=
  convexOn_genLoss hcomp.isBounded hcost.bddAbove hcost.mem

/-- `Theorem 3.1(2)` (`\label{thm:derivative}`, `ε`-subgradient): any `ε`-optimal `xEps ∈ X` for
`\eqref{eq:linloss}` gives `xStar - xEps ∈ ∂_ε (genLoss X g xStar) cHat`. -/
theorem sub_mem_epsSubdifferential_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    {xStar cHat xEps : n → ℝ} {ε : ℝ} (hxEps : xEps ∈ X)
    (happrox : genLoss X g xStar cHat - ε ≤ g xEps - g xStar - cHat ⬝ᵥ (xEps - xStar)) :
    xStar - xEps ∈
      TauCeti.epsSubdifferential (dotProductBilin ℝ ℝ) (fun c ↦ (genLoss X g xStar c : EReal))
        ε cHat := by
  rw [TauCeti.mem_epsSubdifferential_coe_iff]
  intro c'
  simp only [dotProductBilin_apply_apply]
  have hle := le_genLoss_of_isBounded hX hg xStar c' hxEps
  have hid : g xEps - g xStar - cHat ⬝ᵥ (xEps - xStar) + (c' - cHat) ⬝ᵥ (xStar - xEps) =
      g xEps - g xStar - c' ⬝ᵥ (xEps - xStar) := by
    rw [← neg_sub xEps xStar, dotProduct_neg, sub_dotProduct]; ring
  linarith

/-- `Theorem 3.1(2)` (`\label{thm:derivative}`, exact subgradient): any exact maximizer `x ∈ X` of
`\eqref{eq:linloss}` gives `xStar - x ∈ ∂ (genLoss X g xStar) cHat`. -/
theorem sub_mem_subdifferential_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    {xStar cHat x : n → ℝ} (hx : x ∈ X)
    (hmax : IsMaxOn (fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) X x) :
    xStar - x ∈
      TauCeti.subdifferential (dotProductBilin ℝ ℝ) (fun c ↦ (genLoss X g xStar c : EReal))
        cHat := by
  rw [← TauCeti.epsSubdifferential_zero]
  refine sub_mem_epsSubdifferential_genLoss hX hg hx ?_
  rw [genLoss_eq_of_isMaxOn hx hmax, sub_zero]

/-- On a compact set `X` under `Assumption 3.1`, `genLoss` admits an exact subgradient
`xStar - x` at every `cHat`. -/
theorem exists_subgradient_genLoss_of_isCompact {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) (cHat : n → ℝ) :
    ∃ x ∈ X, IsMaxOn (fun z ↦ g z - g xStar - cHat ⬝ᵥ (z - xStar)) X x ∧
      xStar - x ∈
        TauCeti.subdifferential (dotProductBilin ℝ ℝ) (fun c ↦ (genLoss X g xStar c : EReal))
          cHat := by
  obtain ⟨x, hx, hmax, _⟩ := exists_isMaxOn_genLoss hcomp hcost cHat
  exact ⟨x, hx, hmax, sub_mem_subdifferential_genLoss hcomp.isBounded hcost.bddAbove hx hmax⟩

/-- `Theorem 3.1(3)`: if `genLoss X g xStar cHat = 0`, then `xStar`
minimizes `z ↦ cHat ⬝ᵥ z` on `X`. -/
theorem isMinOn_of_genLoss_eq_zero {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} {xStar cHat : n → ℝ}
    (hcost : CostAssumption X g xStar) (h0 : genLoss X g xStar cHat = 0) :
    IsMinOn (fun z ↦ cHat ⬝ᵥ z) X xStar := by
  intro x hx
  change cHat ⬝ᵥ xStar ≤ cHat ⬝ᵥ x
  have hle := le_genLoss_of_isBounded hX hcost.bddAbove xStar cHat hx
  rw [h0, dotProduct_sub] at hle
  have hmin : g xStar ≤ g x := hcost.isMin hx
  linarith

/-- If `genLoss X g xStar cHat = 0` under `Assumption 3.1`, `xStar ∈ upperMinimizers X cHat`. -/
theorem mem_upperMinimizers_of_genLoss_eq_zero {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} {xStar cHat : n → ℝ}
    (hcost : CostAssumption X g xStar) (h0 : genLoss X g xStar cHat = 0) :
    xStar ∈ upperMinimizers X cHat :=
  ⟨hcost.mem, isMinOn_of_genLoss_eq_zero hX hcost h0⟩

/-- `Theorem 3.1(3)`: if `genLoss X g xStar cHat = 0`, every `x ∈ upperMinimizers X cHat`
attains `g x = g xStar` and minimizes `g` on `X`. -/
theorem isMinOn_cost_of_mem_upperMinimizers_of_genLoss_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} {xStar cHat x : n → ℝ}
    (hcost : CostAssumption X g xStar) (h0 : genLoss X g xStar cHat = 0)
    (hx : x ∈ upperMinimizers X cHat) :
    g x = g xStar ∧ IsMinOn g X x := by
  have hle := le_genLoss_of_isBounded hX hcost.bddAbove xStar cHat hx.1
  rw [h0, dotProduct_sub] at hle
  have hcmin : cHat ⬝ᵥ x ≤ cHat ⬝ᵥ xStar := hx.2 hcost.mem
  have hgmin : g xStar ≤ g x := hcost.isMin hx.1
  have hgx : g x = g xStar := by linarith
  exact ⟨hgx, fun z hz ↦ hgx.symm ▸ hcost.isMin hz⟩

/-- `Theorem 3.1(3)`: `genLoss X g xStar cHat = 0` implies `suboptimalityLoss X g xStar cHat = 0`.
-/
theorem suboptimalityLoss_eq_zero_of_genLoss_eq_zero {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} {xStar cHat : n → ℝ}
    (hcost : CostAssumption X g xStar) (h0 : genLoss X g xStar cHat = 0) :
    suboptimalityLoss X g xStar cHat = 0 :=
  suboptimalityLoss_eq_zero_of_isMinOn
    ⟨xStar, mem_upperMinimizers_of_genLoss_eq_zero hX hcost h0⟩
    fun _ hx ↦ (isMinOn_cost_of_mem_upperMinimizers_of_genLoss_eq_zero hX hcost h0 hx).1

/-- `Theorem 3.1(3)` (uniqueness): if `genLoss X g xStar cHat = 0` and `xStar` is the unique
minimizer of `g` on `X`, then `upperMinimizers X cHat = {xStar}`. -/
theorem upperMinimizers_eq_singleton_of_genLoss_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} {xStar cHat : n → ℝ}
    (hcost : CostAssumption X g xStar) (h0 : genLoss X g xStar cHat = 0)
    (huniq : ∀ x ∈ X, IsMinOn g X x → x = xStar) :
    upperMinimizers X cHat = {xStar} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_singleton_iff]
    exact huniq x hx.1 (isMinOn_cost_of_mem_upperMinimizers_of_genLoss_eq_zero hX hcost h0 hx).2
  · rw [mem_singleton_iff] at hx; exact hx ▸ mem_upperMinimizers_of_genLoss_eq_zero hX hcost h0

end TheoremDerivative

/-! ### Section 3.1: Exact Penalty (`GSPO+` Loss) -/

section ExactPenalty

/-- Generalized SPO+ (`GSPO+`) loss `\ell_{GSPO+}(cHat)` from `\eqref{eq:gspo}`. -/
def gspoPlusLoss {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (xStar cHat : n₁ → ℝ) : ℝ :=
  sSup ((fun x ↦ P.trueCost θ x - cHat ⬝ᵥ x) '' P.X θ) + cHat ⬝ᵥ xStar - P.trueCost θ xStar

/-- Unfolding lemma for `gspoPlusLoss`. -/
lemma gspoPlusLoss_def {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (xStar cHat : n₁ → ℝ) :
    gspoPlusLoss P θ xStar cHat =
      sSup ((fun x ↦ P.trueCost θ x - cHat ⬝ᵥ x) '' P.X θ) +
        cHat ⬝ᵥ xStar - P.trueCost θ xStar := rfl

/-- On nonempty bounded `P.X θ` with `P.trueCost θ` bounded above, `gspoPlusLoss` equals
`genLoss`. -/
theorem gspoPlusLoss_eq_genLoss {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} (hne : (P.X θ).Nonempty)
    (hX : Bornology.IsBounded (P.X θ)) (hbdd : BddAbove (P.trueCost θ '' P.X θ))
    (xStar cHat : n₁ → ℝ) :
    gspoPlusLoss P θ xStar cHat = genLoss (P.X θ) (P.trueCost θ) xStar cHat := by
  have hsub : BddAbove ((fun x ↦ P.trueCost θ x - cHat ⬝ᵥ x) '' P.X θ) := by
    simpa only [sub_zero, neg_one_mul, ← sub_eq_add_neg] using
      bddAbove_image_add_mul_dotProduct_of_isBounded hX hbdd 0 cHat (-1)
  rw [gspoPlusLoss_def, genLoss_def, add_sub_assoc,
    ← sSup_image_add_const hne hsub (cHat ⬝ᵥ xStar - P.trueCost θ xStar)]
  congr 1; ext y
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp only [dotProduct_sub]; ring⟩

/-- Convexity of `gspoPlusLoss` (`Theorem 3.1(1)` for `\eqref{eq:gspo}`). -/
theorem convexOn_gspoPlusLoss {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} (hX : Bornology.IsBounded (P.X θ))
    (hbdd : BddAbove (P.trueCost θ '' P.X θ)) {xStar : n₁ → ℝ} (hxStar : xStar ∈ P.X θ) :
    ConvexOn ℝ Set.univ (gspoPlusLoss P θ xStar) :=
  (convexOn_genLoss hX hbdd hxStar).congr fun cHat _ ↦
    (gspoPlusLoss_eq_genLoss P ⟨xStar, hxStar⟩ hX hbdd xStar cHat).symm

/-- Exact subgradient of `gspoPlusLoss` (`Theorem 3.1(2)` for `\eqref{eq:gspo}`). -/
theorem sub_mem_subdifferential_gspoPlusLoss {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} (hX : Bornology.IsBounded (P.X θ))
    (hbdd : BddAbove (P.trueCost θ '' P.X θ)) {xStar cHat x : n₁ → ℝ} (hx : x ∈ P.X θ)
    (hmax : IsMaxOn (fun z ↦ P.trueCost θ z - P.trueCost θ xStar - cHat ⬝ᵥ (z - xStar))
      (P.X θ) x) :
    xStar - x ∈
      TauCeti.subdifferential (dotProductBilin ℝ ℝ) (fun c ↦ (gspoPlusLoss P θ xStar c : EReal))
        cHat := by
  have heq : (fun c ↦ (gspoPlusLoss P θ xStar c : EReal)) =
      fun c ↦ (genLoss (P.X θ) (P.trueCost θ) xStar c : EReal) :=
    funext fun c ↦ congrArg Real.toEReal (gspoPlusLoss_eq_genLoss P ⟨x, hx⟩ hX hbdd xStar c)
  exact heq ▸ sub_mem_subdifferential_genLoss hX hbdd hx hmax

/-- Approximate `ε`-subgradient of `gspoPlusLoss` (`Theorem 3.1(2)`). -/
theorem sub_mem_epsSubdifferential_gspoPlusLoss {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} (hX : Bornology.IsBounded (P.X θ))
    (hbdd : BddAbove (P.trueCost θ '' P.X θ)) {xStar cHat xEps : n₁ → ℝ} {ε : ℝ}
    (hxEps : xEps ∈ P.X θ)
    (happrox : gspoPlusLoss P θ xStar cHat - ε ≤
      P.trueCost θ xEps - P.trueCost θ xStar - cHat ⬝ᵥ (xEps - xStar)) :
    xStar - xEps ∈
      TauCeti.epsSubdifferential (dotProductBilin ℝ ℝ)
        (fun c ↦ (gspoPlusLoss P θ xStar c : EReal)) ε cHat := by
  have heq : (fun c ↦ (gspoPlusLoss P θ xStar c : EReal)) =
      fun c ↦ (genLoss (P.X θ) (P.trueCost θ) xStar c : EReal) :=
    funext fun c ↦ congrArg Real.toEReal (gspoPlusLoss_eq_genLoss P ⟨xEps, hxEps⟩ hX hbdd xStar c)
  rw [gspoPlusLoss_eq_genLoss P ⟨xEps, hxEps⟩ hX hbdd] at happrox
  exact heq ▸ sub_mem_epsSubdifferential_genLoss hX hbdd hxEps happrox

/-- Zero-loss optimality and uniqueness transfer for `gspoPlusLoss` (`Theorem 3.1(3)`). -/
theorem suboptimalityLoss_eq_zero_of_gspoPlusLoss_eq_zero {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ}
    (hX : Bornology.IsBounded (P.X θ)) {xStar cHat : n₁ → ℝ}
    (hcost : CostAssumption (P.X θ) (P.trueCost θ) xStar)
    (h0 : gspoPlusLoss P θ xStar cHat = 0) :
    xStar ∈ upperMinimizers (P.X θ) cHat ∧
      suboptimalityLoss (P.X θ) (P.trueCost θ) xStar cHat = 0 := by
  rw [gspoPlusLoss_eq_genLoss P hcost.nonempty hX hcost.bddAbove] at h0
  exact ⟨mem_upperMinimizers_of_genLoss_eq_zero hX hcost h0,
    suboptimalityLoss_eq_zero_of_genLoss_eq_zero hX hcost h0⟩

/-- Uniqueness transfer for `gspoPlusLoss` (`Theorem 3.1(3)`). -/
theorem upperMinimizers_eq_singleton_of_gspoPlusLoss_eq_zero {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ}
    (hX : Bornology.IsBounded (P.X θ)) {xStar cHat : n₁ → ℝ}
    (hcost : CostAssumption (P.X θ) (P.trueCost θ) xStar)
    (h0 : gspoPlusLoss P θ xStar cHat = 0)
    (huniq : ∀ x ∈ P.X θ, IsMinOn (P.trueCost θ) (P.X θ) x → x = xStar) :
    upperMinimizers (P.X θ) cHat = {xStar} := by
  rw [gspoPlusLoss_eq_genLoss P hcost.nonempty hX hcost.bddAbove] at h0
  exact upperMinimizers_eq_singleton_of_genLoss_eq_zero hX hcost h0 huniq

end ExactPenalty

/-! ### Section 3.2: Augmented Suboptimality (`ASL` Loss) -/

section AugmentedSuboptimality

/-- Augmented suboptimality loss `\ell_{ASL}^{\nu}(cHat)` from `\eqref{eq:asl}`. -/
def aslLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (d : (n → ℝ) → (n → ℝ) → ℝ)
    (ν : ℝ) (xStar cHat : n → ℝ) : ℝ :=
  sSup ((fun x ↦ ν * d x xStar - cHat ⬝ᵥ x) '' X) + cHat ⬝ᵥ xStar

/-- Unfolding lemma for `aslLoss`. -/
lemma aslLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (d : (n → ℝ) → (n → ℝ) → ℝ)
    (ν : ℝ) (xStar cHat : n → ℝ) :
    aslLoss X d ν xStar cHat = sSup ((fun x ↦ ν * d x xStar - cHat ⬝ᵥ x) '' X) + cHat ⬝ᵥ xStar :=
  rfl

/-- On bounded nonempty `X` with `d xStar xStar = 0`, `aslLoss` equals `genLoss`. -/
theorem aslLoss_eq_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hne : X.Nonempty) (hX : Bornology.IsBounded X) {d : (n → ℝ) → (n → ℝ) → ℝ}
    {ν : ℝ} {xStar : n → ℝ} (hd0 : d xStar xStar = 0)
    (hbdd : BddAbove ((fun x ↦ ν * d x xStar) '' X)) (cHat : n → ℝ) :
    aslLoss X d ν xStar cHat = genLoss X (fun x ↦ ν * d x xStar) xStar cHat := by
  have hsub : BddAbove ((fun x ↦ ν * d x xStar - cHat ⬝ᵥ x) '' X) := by
    simpa only [sub_zero, neg_one_mul, ← sub_eq_add_neg] using
      bddAbove_image_add_mul_dotProduct_of_isBounded hX hbdd 0 cHat (-1)
  rw [aslLoss_def, genLoss_def, ← sSup_image_add_const hne hsub (cHat ⬝ᵥ xStar)]
  congr 1; ext y
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    simp only [hd0, mul_zero, sub_zero, dotProduct_sub] <;> ring

/-- On compact `X`, nonnegative upper semicontinuous `ν * d(·, xStar)` satisfies
`CostAssumption`. -/
theorem costAssumption_asl_of_isCompact {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {d : (n → ℝ) → (n → ℝ) → ℝ} {ν : ℝ} {xStar : n → ℝ}
    (hxStar : xStar ∈ X) (hν : 0 ≤ ν) (hd0 : d xStar xStar = 0)
    (hdnonneg : ∀ x ∈ X, 0 ≤ d x xStar)
    (hdusc : UpperSemicontinuousOn (fun x ↦ d x xStar) X) :
    CostAssumption X (fun x ↦ ν * d x xStar) xStar := by
  have husc : UpperSemicontinuousOn (fun x ↦ ν * d x xStar) X :=
    (continuous_const.mul continuous_id').comp_upperSemicontinuousOn hdusc fun _ _ h ↦
      mul_le_mul_of_nonneg_left h hν
  refine ⟨hxStar, fun x hx ↦ ?_, husc.bddAbove_of_isCompact hcomp, ⟨0, ?_⟩, husc⟩
  · change ν * d xStar xStar ≤ ν * d x xStar
    rw [hd0, mul_zero]; exact mul_nonneg hν (hdnonneg x hx)
  · rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg hν (hdnonneg x hx)

/-- Convexity of `aslLoss` in `cHat` (`Theorem 3.1(1)` for `\eqref{eq:asl}`). -/
theorem convexOn_aslLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {d : (n → ℝ) → (n → ℝ) → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    {xStar : n → ℝ} (hxStar : xStar ∈ X) (hbdd : BddAbove ((fun x ↦ d x xStar) '' X)) :
    ConvexOn ℝ Set.univ (aslLoss X d ν xStar) := by
  have hbddMul : BddAbove ((fun x ↦ ν * d x xStar) '' X) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨ν * M, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) hν⟩
  have hconv := convexOn_sSup_affine hX ⟨xStar, hxStar⟩ hbddMul 0 (-1)
  have hlin : ConvexOn ℝ Set.univ (fun cHat : n → ℝ ↦ cHat ⬝ᵥ xStar) :=
    ⟨convex_univ, fun c₁ _ c₂ _ a b _ _ _ ↦ by
      dsimp only; rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]⟩
  have heq : (fun cHat ↦ sSup ((fun x ↦ ν * d x xStar + (-1) * (cHat ⬝ᵥ (x - 0))) '' X) +
      cHat ⬝ᵥ xStar) = aslLoss X d ν xStar := by
    ext cHat; simp only [aslLoss_def, sub_zero, neg_one_mul, ← sub_eq_add_neg]
  exact heq ▸ hconv.add hlin

/-- For `0 < ν` and definite `d`, `aslLoss X d ν xStar cHat = 0` forces
`upperMinimizers X cHat = {xStar}` and zero `suboptimalityLoss` for any objective `f`. -/
theorem upperMinimizers_eq_singleton_of_aslLoss_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {d : (n → ℝ) → (n → ℝ) → ℝ} {ν : ℝ}
    (hν : 0 < ν) {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) (hd0 : d xStar xStar = 0)
    (hdnonneg : ∀ x ∈ X, 0 ≤ d x xStar) (hddef : ∀ x ∈ X, d x xStar = 0 → x = xStar)
    (hbdd : BddAbove ((fun x ↦ d x xStar) '' X)) (hasl : aslLoss X d ν xStar cHat = 0) :
    upperMinimizers X cHat = {xStar} := by
  have hbddMul : BddAbove ((fun x ↦ ν * d x xStar) '' X) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨ν * M, by
      rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) hν.le⟩
  have hgen : genLoss X (fun x ↦ ν * d x xStar) xStar cHat = 0 := by
    rw [← aslLoss_eq_genLoss ⟨xStar, hxStar⟩ hX hd0 hbddMul cHat]; exact hasl
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_singleton_iff]
    have hle := le_genLoss_of_isBounded hX hbddMul xStar cHat hx.1
    rw [hgen, hd0, mul_zero, sub_zero, dotProduct_sub] at hle
    have hc : cHat ⬝ᵥ x ≤ cHat ⬝ᵥ xStar := hx.2 hxStar
    have hmul : ν * d x xStar ≤ 0 := by linarith
    exact hddef x hx.1 (le_antisymm (by nlinarith) (hdnonneg x hx.1))
  · rw [mem_singleton_iff] at hx; rw [hx]
    refine ⟨hxStar, fun z hz ↦ ?_⟩
    change cHat ⬝ᵥ xStar ≤ cHat ⬝ᵥ z
    have hle := le_genLoss_of_isBounded hX hbddMul xStar cHat hz
    rw [hgen, hd0, mul_zero, sub_zero, dotProduct_sub] at hle
    have hz_nonneg : 0 ≤ ν * d z xStar := mul_nonneg hν.le (hdnonneg z hz)
    linarith

/-- Consequence: `suboptimalityLoss X f xStar cHat = 0` for any `f` under zero definite ASL. -/
theorem suboptimalityLoss_eq_zero_of_aslLoss_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {d : (n → ℝ) → (n → ℝ) → ℝ} {ν : ℝ}
    (hν : 0 < ν) {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) (hd0 : d xStar xStar = 0)
    (hdnonneg : ∀ x ∈ X, 0 ≤ d x xStar) (hddef : ∀ x ∈ X, d x xStar = 0 → x = xStar)
    (hbdd : BddAbove ((fun x ↦ d x xStar) '' X)) (hasl : aslLoss X d ν xStar cHat = 0)
    (f : (n → ℝ) → ℝ) :
    suboptimalityLoss X f xStar cHat = 0 := by
  have hsing := upperMinimizers_eq_singleton_of_aslLoss_eq_zero hX hν hxStar hd0 hdnonneg hddef
    hbdd hasl
  rw [suboptimalityLoss_def, hsing, image_singleton, csSup_singleton, sub_self]

/-- Euclidean `ℓ²` distance `‖x - y‖₂ = √(∑ i, (x i - y i)²)` on `n → ℝ` (Table 1, line 699). -/
def l2Dist {n : Type*} [Fintype n] (x y : n → ℝ) : ℝ :=
  Real.sqrt (∑ i : n, (x i - y i) ^ 2)

/-- Unfolding lemma for `l2Dist`. -/
lemma l2Dist_def {n : Type*} [Fintype n] (x y : n → ℝ) :
    l2Dist x y = Real.sqrt (∑ i : n, (x i - y i) ^ 2) :=
  rfl

/-- `l2Dist` vanishes on the diagonal (`l2Dist x x = 0`). -/
lemma l2Dist_self {n : Type*} [Fintype n] (x : n → ℝ) : l2Dist x x = 0 := by
  simp [l2Dist_def]

/-- `l2Dist` is nonnegative. -/
lemma l2Dist_nonneg {n : Type*} [Fintype n] (x y : n → ℝ) : 0 ≤ l2Dist x y :=
  Real.sqrt_nonneg _

/-- `l2Dist` is definite: `l2Dist x y = 0` iff `x = y`. -/
lemma l2Dist_eq_zero_iff {n : Type*} [Fintype n] {x y : n → ℝ} : l2Dist x y = 0 ↔ x = y := by
  rw [l2Dist_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by rw [h, sub_self, sq_eq_zero_iff]⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))

/-- Continuity of `x ↦ l2Dist x xStar` on `n → ℝ`. -/
lemma continuous_l2Dist_right {n : Type*} [Fintype n] (xStar : n → ℝ) :
    Continuous (fun x ↦ l2Dist x xStar) :=
  Real.continuous_sqrt.comp <|
    continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).sub continuous_const).pow 2

/-- Table 1 (`\label{tab:losses}`, line 699): on compact `X`, `ν * l2Dist · xStar` satisfies
`CostAssumption` for any `ν ≥ 0`. -/
theorem costAssumption_asl_l2_of_isCompact {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {ν : ℝ} {xStar : n → ℝ} (hxStar : xStar ∈ X) (hν : 0 ≤ ν) :
    CostAssumption X (fun x ↦ ν * l2Dist x xStar) xStar :=
  costAssumption_asl_of_isCompact hcomp hxStar hν (l2Dist_self xStar)
    (fun x _ ↦ l2Dist_nonneg x xStar)
    (continuous_l2Dist_right xStar).continuousOn.upperSemicontinuousOn

/-- Table 1 (`\label{tab:losses}`, line 699): on compact `X` with `ν > 0`, zero Euclidean `ℓ²` ASL
loss forces `upperMinimizers X cHat = {xStar}`. -/
theorem upperMinimizers_eq_singleton_of_aslLoss_l2_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hcomp : IsCompact X) {ν : ℝ} (hν : 0 < ν) {xStar cHat : n → ℝ}
    (hxStar : xStar ∈ X) (hasl : aslLoss X l2Dist ν xStar cHat = 0) :
    upperMinimizers X cHat = {xStar} :=
  upperMinimizers_eq_singleton_of_aslLoss_eq_zero hcomp.isBounded hν hxStar (l2Dist_self xStar)
    (fun x _ ↦ l2Dist_nonneg x xStar) (fun _ _ h ↦ l2Dist_eq_zero_iff.mp h)
    (hcomp.bddAbove_image (continuous_l2Dist_right xStar).continuousOn) hasl

/-- Table 1 (`\label{tab:losses}`, line 699): on compact `X` with `ν > 0`, zero Euclidean `ℓ²` ASL
loss implies `suboptimalityLoss X f xStar cHat = 0` for any objective `f`. -/
theorem suboptimalityLoss_eq_zero_of_aslLoss_l2_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hcomp : IsCompact X) {ν : ℝ} (hν : 0 < ν) {xStar cHat : n → ℝ}
    (hxStar : xStar ∈ X) (hasl : aslLoss X l2Dist ν xStar cHat = 0) (f : (n → ℝ) → ℝ) :
    suboptimalityLoss X f xStar cHat = 0 :=
  suboptimalityLoss_eq_zero_of_aslLoss_eq_zero hcomp.isBounded hν hxStar (l2Dist_self xStar)
    (fun x _ ↦ l2Dist_nonneg x xStar) (fun _ _ h ↦ l2Dist_eq_zero_iff.mp h)
    (hcomp.bddAbove_image (continuous_l2Dist_right xStar).continuousOn) hasl f

end AugmentedSuboptimality

/-! ### Section 3.3: No Penalty (`Z`-Loss) -/

section ZeroLoss

/-- Zero loss (`Z`-loss) `\ell_Z(cHat)` from `\eqref{eq:oloss}`, obtained by setting `g = 0`. -/
def zeroLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (xStar cHat : n → ℝ) : ℝ :=
  sSup ((fun x ↦ -(cHat ⬝ᵥ x)) '' X) + cHat ⬝ᵥ xStar

/-- Unfolding lemma for `zeroLoss`. -/
lemma zeroLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (xStar cHat : n → ℝ) :
    zeroLoss X xStar cHat = sSup ((fun x ↦ -(cHat ⬝ᵥ x)) '' X) + cHat ⬝ᵥ xStar := rfl

/-- `zeroLoss` equals `genLoss` with zero target function `g = 0` on nonempty bounded sets. -/
lemma zeroLoss_eq_genLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hne : X.Nonempty) (hX : Bornology.IsBounded X) (xStar cHat : n → ℝ) :
    zeroLoss X xStar cHat = genLoss X (fun _ ↦ 0) xStar cHat := by
  have hsub : BddAbove ((fun x ↦ -(cHat ⬝ᵥ x)) '' X) := by
    simpa only [sub_zero, neg_one_mul, zero_add] using
      bddAbove_image_add_mul_dotProduct_of_isBounded hX (bddAbove_zero_image X) 0 cHat (-1)
  rw [zeroLoss_def, genLoss_def, ← sSup_image_add_const hne hsub (cHat ⬝ᵥ xStar)]
  congr 1; ext y
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    simp only [sub_self, zero_sub, dotProduct_sub] <;> ring

/-- The constant zero function satisfies `CostAssumption` whenever `xStar ∈ X`. -/
lemma costAssumption_zero {n : Type*} [Fintype n] {X : Set (n → ℝ)} {xStar : n → ℝ}
    (hxStar : xStar ∈ X) : CostAssumption X (fun _ ↦ 0) xStar :=
  ⟨hxStar, fun _ _ ↦ le_rfl, bddAbove_zero_image X, bddBelow_zero_image X,
    upperSemicontinuousOn_const⟩

/-- Convexity of `zeroLoss` on bounded nonempty sets. -/
theorem convexOn_zeroLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {xStar : n → ℝ} (hxStar : xStar ∈ X) :
    ConvexOn ℝ Set.univ (zeroLoss X xStar) :=
  (convexOn_genLoss hX (bddAbove_zero_image X) hxStar).congr fun cHat _ ↦
    (zeroLoss_eq_genLoss ⟨xStar, hxStar⟩ hX xStar cHat).symm

/-- Nonnegativity of `zeroLoss` on bounded sets containing `xStar`. -/
theorem zeroLoss_nonneg {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {xStar : n → ℝ} (hxStar : xStar ∈ X) (cHat : n → ℝ) :
    0 ≤ zeroLoss X xStar cHat := by
  rw [zeroLoss_eq_genLoss ⟨xStar, hxStar⟩ hX]
  exact genLoss_nonneg_of_isBounded hX (bddAbove_zero_image X) hxStar cHat

/-- `cHat = 0` always achieves zero `Z`-loss (`zeroLoss X xStar 0 = 0`). -/
theorem zeroLoss_zero_eq_zero {n : Type*} [Fintype n] (X : Set (n → ℝ)) (xStar : n → ℝ) :
    zeroLoss X xStar 0 = 0 := by
  rw [zeroLoss_def, zero_dotProduct, add_zero]
  simp only [zero_dotProduct, neg_zero]
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : ((fun _ : n → ℝ ↦ (0 : ℝ)) '' X) = {0} := by ext y; simp [hne]
    rw [himg, csSup_singleton]

/-- `zeroLoss X xStar cHat = 0` if and only if `xStar ∈ upperMinimizers X cHat`. -/
theorem zeroLoss_eq_zero_iff {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) :
    zeroLoss X xStar cHat = 0 ↔ xStar ∈ upperMinimizers X cHat := by
  have hcost := costAssumption_zero hxStar
  rw [zeroLoss_eq_genLoss ⟨xStar, hxStar⟩ hX]
  refine ⟨fun h0 ↦ mem_upperMinimizers_of_genLoss_eq_zero hX hcost h0, fun hmem ↦ ?_⟩
  refine le_antisymm ?_ (genLoss_nonneg_of_isBounded hX (bddAbove_zero_image X) hxStar cHat)
  refine csSup_le (Set.Nonempty.image _ ⟨xStar, hxStar⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hc : cHat ⬝ᵥ xStar ≤ cHat ⬝ᵥ x := hmem.2 hx
  rw [dotProduct_sub]; linarith

/-- Global minimizers of `zeroLoss X xStar` are precisely
`{cHat | xStar ∈ upperMinimizers X cHat}`. -/
theorem isMinOn_zeroLoss_iff {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) :
    IsMinOn (zeroLoss X xStar) Set.univ cHat ↔ xStar ∈ upperMinimizers X cHat := by
  rw [← zeroLoss_eq_zero_iff hX hxStar]
  refine ⟨fun hmin ↦ ?_, fun h0 c _ ↦ h0.symm ▸ zeroLoss_nonneg hX hxStar c⟩
  have hle := (hmin (mem_univ 0)).trans_eq (zeroLoss_zero_eq_zero X xStar)
  exact le_antisymm hle (zeroLoss_nonneg hX hxStar cHat)

/-- Sharp repair for Table 1 (`\label{tab:losses}`, line 700, `Z`-loss): zero `Z`-loss implies zero
suboptimality loss when `xStar` is the unique minimizer in `upperMinimizers X cHat`. -/
theorem suboptimalityLoss_eq_zero_of_zeroLoss_eq_zero_of_unique {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {xStar cHat : n → ℝ} (hxStar : xStar ∈ X)
    (h0 : zeroLoss X xStar cHat = 0) (huniq : ∀ x ∈ upperMinimizers X cHat, x = xStar)
    (f : (n → ℝ) → ℝ) :
    suboptimalityLoss X f xStar cHat = 0 :=
  suboptimalityLoss_eq_zero_of_isMinOn ⟨xStar, (zeroLoss_eq_zero_iff hX hxStar).mp h0⟩
    fun x hx ↦ by rw [huniq x hx]

end ZeroLoss

/-! ### Section 3.4: Generalized Penalty and Fenchel–Young Loss Functions -/

section FenchelYoung

/-- Optimal decisions for the nonlinear regularized predictor `\eqref{eq:nonlinearpredictor}`
minimizing `x ↦ cHat ⬝ᵥ x + Ω x` over `X`. -/
def nonlinearMinimizers {n : Type*} [Fintype n] (X : Set (n → ℝ)) (Ω : (n → ℝ) → ℝ)
    (cHat : n → ℝ) : Set (n → ℝ) :=
  {x ∈ X | IsMinOn (fun z ↦ cHat ⬝ᵥ z + Ω z) X x}

/-- Membership characterization for `nonlinearMinimizers`. -/
@[simp, grind =]
lemma mem_nonlinearMinimizers_iff {n : Type*} [Fintype n] {X : Set (n → ℝ)} {Ω : (n → ℝ) → ℝ}
    {cHat x : n → ℝ} :
    x ∈ nonlinearMinimizers X Ω cHat ↔ x ∈ X ∧ IsMinOn (fun z ↦ cHat ⬝ᵥ z + Ω z) X x := Iff.rfl

/-- Generalized penalty loss `\ell_{GEN}^{\Omega}(cHat)` from `\eqref{eq:genloss}`. -/
def generalizedPenaltyLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g Ω : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) : ℝ :=
  sSup ((fun x ↦ g x - g xStar + cHat ⬝ᵥ (x - xStar) + Ω xStar - Ω x) '' X)

/-- Unfolding lemma for `generalizedPenaltyLoss`. -/
lemma generalizedPenaltyLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g Ω : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) :
    generalizedPenaltyLoss X g Ω xStar cHat =
      sSup ((fun x ↦ g x - g xStar + cHat ⬝ᵥ (x - xStar) + Ω xStar - Ω x) '' X) := rfl

/-- When `Ω = 0`, `generalizedPenaltyLoss` evaluated at `-cHat` recovers `genLoss` at `cHat`. -/
lemma generalizedPenaltyLoss_zero_neg {n : Type*} [Fintype n] (X : Set (n → ℝ))
    (g : (n → ℝ) → ℝ) (xStar cHat : n → ℝ) :
    generalizedPenaltyLoss X g (fun _ ↦ 0) xStar (-cHat) = genLoss X g xStar cHat := by
  rw [generalizedPenaltyLoss_def, genLoss_def]
  congr 1; ext y
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    simp only [neg_dotProduct] <;> ring

/-- Convexity of `generalizedPenaltyLoss` in `cHat` (line 813). -/
theorem convexOn_generalizedPenaltyLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g Ω : (n → ℝ) → ℝ}
    (hbdd : BddAbove ((fun x ↦ g x - Ω x) '' X)) {xStar : n → ℝ} (hxStar : xStar ∈ X) :
    ConvexOn ℝ Set.univ (generalizedPenaltyLoss X g Ω xStar) := by
  have hshift : BddAbove ((fun x ↦ g x - g xStar + Ω xStar - Ω x) '' X) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M - g xStar + Ω xStar, by
      rintro _ ⟨x, hx, rfl⟩
      have h := hM (mem_image_of_mem (fun z ↦ g z - Ω z) hx); linarith⟩
  have hconv := convexOn_sSup_affine hX ⟨xStar, hxStar⟩ hshift xStar 1
  have heq : (fun cHat ↦
      sSup ((fun x ↦ g x - g xStar + Ω xStar - Ω x + 1 * (cHat ⬝ᵥ (x - xStar))) '' X)) =
      generalizedPenaltyLoss X g Ω xStar := by
    ext cHat; rw [generalizedPenaltyLoss_def]
    congr 1; ext y; refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by ring⟩
  rwa [heq] at hconv

/-- Convexity of `generalizedPenaltyLoss` when `g` is bounded above and `Ω` bounded below. -/
theorem convexOn_generalizedPenaltyLoss_of_bddAbove_bddBelow {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) {g Ω : (n → ℝ) → ℝ}
    (hg : BddAbove (g '' X)) (hΩ : BddBelow (Ω '' X)) {xStar : n → ℝ} (hxStar : xStar ∈ X) :
    ConvexOn ℝ Set.univ (generalizedPenaltyLoss X g Ω xStar) := by
  refine convexOn_generalizedPenaltyLoss hX ?_ hxStar
  obtain ⟨M, hM⟩ := hg; obtain ⟨m, hm⟩ := hΩ
  exact ⟨M - m, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub (hM ⟨x, hx, rfl⟩) (hm ⟨x, hx, rfl⟩)⟩

/-- Fenchel–Young loss `\ell_{FY}^{\Omega}(cHat)` (Section 3.4, line 829). -/
def fenchelYoungLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (Ω : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) : ℝ :=
  sSup ((fun x ↦ Ω xStar - Ω x + cHat ⬝ᵥ (x - xStar)) '' X)

/-- Unfolding lemma for `fenchelYoungLoss`. -/
lemma fenchelYoungLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (Ω : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) :
    fenchelYoungLoss X Ω xStar cHat =
      sSup ((fun x ↦ Ω xStar - Ω x + cHat ⬝ᵥ (x - xStar)) '' X) := rfl

/-- `fenchelYoungLoss` is `generalizedPenaltyLoss` with `g = 0`. -/
lemma fenchelYoungLoss_eq_generalizedPenaltyLoss_zero {n : Type*} [Fintype n] (X : Set (n → ℝ))
    (Ω : (n → ℝ) → ℝ) (xStar cHat : n → ℝ) :
    fenchelYoungLoss X Ω xStar cHat = generalizedPenaltyLoss X (fun _ ↦ 0) Ω xStar cHat := by
  simp only [fenchelYoungLoss_def, generalizedPenaltyLoss_def, sub_self, zero_add]
  congr 1; ext y; refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by ring⟩

/-- Convexity of `fenchelYoungLoss` in `cHat` on bounded sets where `Ω` is bounded below. -/
theorem convexOn_fenchelYoungLoss {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {Ω : (n → ℝ) → ℝ} (hΩ : BddBelow (Ω '' X))
    {xStar : n → ℝ} (hxStar : xStar ∈ X) :
    ConvexOn ℝ Set.univ (fenchelYoungLoss X Ω xStar) :=
  (convexOn_generalizedPenaltyLoss_of_bddAbove_bddBelow hX (bddAbove_zero_image X) hΩ
    hxStar).congr fun cHat _ ↦ (fenchelYoungLoss_eq_generalizedPenaltyLoss_zero X Ω xStar cHat).symm

/-- Nonnegativity of `fenchelYoungLoss` on bounded sets containing `xStar`. -/
theorem fenchelYoungLoss_nonneg {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {Ω : (n → ℝ) → ℝ} (hΩ : BddBelow (Ω '' X))
    {xStar : n → ℝ} (hxStar : xStar ∈ X) (cHat : n → ℝ) :
    0 ≤ fenchelYoungLoss X Ω xStar cHat := by
  have hneg : BddAbove ((fun x ↦ Ω xStar - Ω x) '' X) := by
    obtain ⟨m, hm⟩ := hΩ
    exact ⟨Ω xStar - m, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_left (hm ⟨x, hx, rfl⟩) _⟩
  have hbdd : BddAbove ((fun x ↦ Ω xStar - Ω x + cHat ⬝ᵥ (x - xStar)) '' X) := by
    simpa only [one_mul] using bddAbove_image_add_mul_dotProduct_of_isBounded hX hneg xStar cHat 1
  have hle := le_csSup hbdd (mem_image_of_mem _ hxStar)
  rw [sub_self, sub_self, dotProduct_zero, add_zero] at hle
  exact hle

/-- `fenchelYoungLoss X Ω xStar cHat = 0` iff `xStar` minimizes `x ↦ -(cHat ⬝ᵥ x) + Ω x` on `X`. -/
theorem fenchelYoungLoss_eq_zero_iff {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {Ω : (n → ℝ) → ℝ} (hΩ : BddBelow (Ω '' X))
    {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) :
    fenchelYoungLoss X Ω xStar cHat = 0 ↔ IsMinOn (fun x ↦ -(cHat ⬝ᵥ x) + Ω x) X xStar := by
  have hneg : BddAbove ((fun x ↦ Ω xStar - Ω x) '' X) := by
    obtain ⟨m, hm⟩ := hΩ
    exact ⟨Ω xStar - m, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_left (hm ⟨x, hx, rfl⟩) _⟩
  have hbdd : BddAbove ((fun x ↦ Ω xStar - Ω x + cHat ⬝ᵥ (x - xStar)) '' X) := by
    simpa only [one_mul] using bddAbove_image_add_mul_dotProduct_of_isBounded hX hneg xStar cHat 1
  refine ⟨fun h0 x hx ↦ ?_, fun hmin ↦ ?_⟩
  · change -(cHat ⬝ᵥ xStar) + Ω xStar ≤ -(cHat ⬝ᵥ x) + Ω x
    have hle : Ω xStar - Ω x + cHat ⬝ᵥ (x - xStar) ≤ 0 := h0 ▸ le_csSup hbdd ⟨x, hx, rfl⟩
    rw [dotProduct_sub] at hle; linarith
  · refine le_antisymm ?_ (fenchelYoungLoss_nonneg hX hΩ hxStar cHat)
    refine csSup_le (Set.Nonempty.image _ ⟨xStar, hxStar⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hxle : -(cHat ⬝ᵥ xStar) + Ω xStar ≤ -(cHat ⬝ᵥ x) + Ω x := hmin hx
    rw [dotProduct_sub]; linarith

/-- Under `cHat ↦ -cHat`, `fenchelYoungLoss X Ω xStar (-cHat) = 0` iff `xStar` solves
`\eqref{eq:nonlinearpredictor}` (`xStar ∈ nonlinearMinimizers X Ω cHat`). -/
theorem fenchelYoungLoss_neg_eq_zero_iff {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {Ω : (n → ℝ) → ℝ} (hΩ : BddBelow (Ω '' X))
    {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) :
    fenchelYoungLoss X Ω xStar (-cHat) = 0 ↔ xStar ∈ nonlinearMinimizers X Ω cHat := by
  rw [fenchelYoungLoss_eq_zero_iff hX hΩ hxStar, mem_nonlinearMinimizers_iff]
  have heq : (fun x ↦ -(-cHat ⬝ᵥ x) + Ω x) = fun x ↦ cHat ⬝ᵥ x + Ω x := by
    ext x; rw [neg_dotProduct, neg_neg]
  exact heq ▸ ⟨fun h ↦ ⟨hxStar, h⟩, fun h ↦ h.2⟩

/-- Suboptimality loss `\sup_{x \in X^\star_\Omega(cHat)} f(x) - f(xStar)` for the nonlinear
regularized predictor `\eqref{eq:nonlinearpredictor}` (Table 1, line 701). -/
def nonlinearSuboptimalityLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (Ω f : (n → ℝ) → ℝ)
    (xStar cHat : n → ℝ) : ℝ :=
  sSup (f '' nonlinearMinimizers X Ω cHat) - f xStar

/-- Unfolding lemma for `nonlinearSuboptimalityLoss`. -/
lemma nonlinearSuboptimalityLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ))
    (Ω f : (n → ℝ) → ℝ) (xStar cHat : n → ℝ) :
    nonlinearSuboptimalityLoss X Ω f xStar cHat =
      sSup (f '' nonlinearMinimizers X Ω cHat) - f xStar :=
  rfl

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `n → ℝ` (Table 1, line 701). -/
def sqNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  ∑ i : n, x i ^ 2

/-- Unfolding lemma for `sqNorm`. -/
lemma sqNorm_def {n : Type*} [Fintype n] (x : n → ℝ) : sqNorm x = ∑ i : n, x i ^ 2 :=
  rfl

/-- `sqNorm` is strictly convex on any convex subset `X ⊆ ℝ^n`. -/
theorem strictConvexOn_sqNorm {n : Type*} [Fintype n] {X : Set (n → ℝ)} (hX : Convex ℝ X) :
    StrictConvexOn ℝ X sqNorm := by
  refine ⟨hX, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [sqNorm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hne : ∃ i₀ : n, x i₀ ≠ y i₀ := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hdiff_pos : 0 < ∑ i : n, (x i - y i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
  have hid :
      (∑ i : n, (a * x i + b * y i) ^ 2) + a * b * ∑ i : n, (x i - y i) ^ 2 =
        (∑ i : n, a * x i ^ 2) + ∑ i : n, b * y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (a * x i + b * y i) ^ 2 + a * b * (x i - y i) ^ 2
        = (a + b) * (a * x i ^ 2 + b * y i ^ 2) := by ring
      _ = a * x i ^ 2 + b * y i ^ 2 := by rw [hab, one_mul]
  have hab_pos : 0 < a * b * ∑ i : n, (x i - y i) ^ 2 :=
    mul_pos (mul_pos ha hb) hdiff_pos
  linarith

/-- Table 1 (`\label{tab:losses}`, line 701, positive theorem): on a bounded convex set `X` with
strictly convex regularizer `Ω`, zero Fenchel–Young loss at `-cHat` forces
`nonlinearMinimizers X Ω cHat = {xStar}`. -/
theorem nonlinearMinimizers_eq_singleton_of_fenchelYoungLoss_neg_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) (hconv : Convex ℝ X) {Ω : (n → ℝ) → ℝ}
    (hΩ : BddBelow (Ω '' X)) (hstrict : StrictConvexOn ℝ X Ω) {xStar cHat : n → ℝ}
    (hxStar : xStar ∈ X) (h0 : fenchelYoungLoss X Ω xStar (-cHat) = 0) :
    nonlinearMinimizers X Ω cHat = {xStar} := by
  have hxStarMin : xStar ∈ nonlinearMinimizers X Ω cHat :=
    (fenchelYoungLoss_neg_eq_zero_iff hX hΩ hxStar).mp h0
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_singleton_iff.mp hx ▸ hxStarMin⟩
  rw [mem_singleton_iff]
  by_contra hne
  let m : n → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar
  have hmX : m ∈ X := hconv hx.1 hxStar (by norm_num) (by norm_num) (by norm_num)
  have hΩlt : Ω m < (1 / 2 : ℝ) * Ω x + (1 / 2 : ℝ) * Ω xStar := by
    simpa only [smul_eq_mul] using
      hstrict.2 hx.1 hxStar hne (by norm_num) (by norm_num) (by norm_num)
  have hdot : cHat ⬝ᵥ m = (1 / 2 : ℝ) * (cHat ⬝ᵥ x) + (1 / 2 : ℝ) * (cHat ⬝ᵥ xStar) := by
    simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hxle : cHat ⬝ᵥ x + Ω x ≤ cHat ⬝ᵥ m + Ω m := hx.2 hmX
  have hxStarle : cHat ⬝ᵥ xStar + Ω xStar ≤ cHat ⬝ᵥ m + Ω m := hxStarMin.2 hmX
  linarith

/-- Consequence for Table 1 (`\label{tab:losses}`, line 701): on bounded convex `X` with strictly
convex `Ω`, zero Fenchel–Young loss at `-cHat` implies zero `nonlinearSuboptimalityLoss`. -/
theorem nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_neg_eq_zero {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) (hconv : Convex ℝ X) {Ω : (n → ℝ) → ℝ}
    (hΩ : BddBelow (Ω '' X)) (hstrict : StrictConvexOn ℝ X Ω) {xStar cHat : n → ℝ}
    (hxStar : xStar ∈ X) (h0 : fenchelYoungLoss X Ω xStar (-cHat) = 0) (f : (n → ℝ) → ℝ) :
    nonlinearSuboptimalityLoss X Ω f xStar cHat = 0 := by
  have hsing := nonlinearMinimizers_eq_singleton_of_fenchelYoungLoss_neg_eq_zero hX hconv hΩ
    hstrict hxStar h0
  rw [nonlinearSuboptimalityLoss_def, hsing, image_singleton, csSup_singleton, sub_self]

/-- Specialization of `nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_neg_eq_zero` to the
Table 1 quadratic regularizer `Ω = sqNorm`. -/
theorem nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_sqNorm_neg_eq_zero {n : Type*}
    [Fintype n] {X : Set (n → ℝ)} (hX : Bornology.IsBounded X) (hconv : Convex ℝ X)
    {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) (h0 : fenchelYoungLoss X sqNorm xStar (-cHat) = 0)
    (f : (n → ℝ) → ℝ) :
    nonlinearSuboptimalityLoss X sqNorm f xStar cHat = 0 := by
  have hΩ : BddBelow (sqNorm '' X) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  exact nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_neg_eq_zero hX hconv hΩ
    (strictConvexOn_sqNorm hconv) hxStar h0 f

/-- Canonical bridge to `VariationalAnalysis.fenchelYoungGap`: on a bounded set `X` containing
`xStar` with `Ω` bounded below on `X`, `(fenchelYoungLoss X Ω xStar cHat : EReal)` coincides with
the Fenchel–Young gap of `VariationalAnalysis.extendedIndicatorCost Ω X` under `dotProductBilin`. -/
theorem fenchelYoungLoss_coe_eq_fenchelYoungGap {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {Ω : (n → ℝ) → ℝ} (hΩ : BddBelow (Ω '' X))
    {xStar cHat : n → ℝ} (hxStar : xStar ∈ X) :
    (fenchelYoungLoss X Ω xStar cHat : EReal) =
      VariationalAnalysis.fenchelYoungGap (dotProductBilin ℝ ℝ)
        (VariationalAnalysis.extendedIndicatorCost Ω X) xStar cHat := by
  have hnegΩ : BddAbove ((fun x ↦ -Ω x) '' X) := by
    obtain ⟨m, hm⟩ := hΩ
    exact ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm ⟨x, hx, rfl⟩)⟩
  have hbdd : BddAbove ((fun x ↦ cHat ⬝ᵥ x - Ω x) '' X) := by
    have h := bddAbove_image_add_mul_dotProduct_of_isBounded hX hnegΩ 0 cHat 1
    have heq : (fun x ↦ -Ω x + 1 * (cHat ⬝ᵥ (x - 0))) = fun x ↦ cHat ⬝ᵥ x - Ω x := by
      ext x; simp only [sub_zero, one_mul]; ring
    rwa [heq] at h
  let S : ℝ := sSup ((fun x ↦ cHat ⬝ᵥ x - Ω x) '' X)
  have hfc_eq :
      TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
        (VariationalAnalysis.extendedIndicatorCost Ω X) cHat = (S : EReal) := by
    have hle :
        TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
          (VariationalAnalysis.extendedIndicatorCost Ω X) cHat ≤ (S : EReal) := by
      refine TauCeti.fenchelConjugate_le (dotProductBilin ℝ ℝ) fun z ↦ ?_
      by_cases hz : z ∈ X
      · rw [VariationalAnalysis.extendedIndicatorCost_of_mem hz, dotProductBilin_apply_apply,
          ← EReal.coe_sub, EReal.coe_le_coe_iff, dotProduct_comm z cHat]
        exact le_csSup hbdd ⟨z, hz, rfl⟩
      · rw [VariationalAnalysis.extendedIndicatorCost_of_notMem hz]
        simp
    have hge_pt : ∀ z ∈ X, ((cHat ⬝ᵥ z - Ω z : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
          (VariationalAnalysis.extendedIndicatorCost Ω X) cHat := fun z hz ↦ by
      rw [TauCeti.fenchelConjugate_apply]
      refine le_trans ?_ (le_iSup (fun w ↦
        ((dotProductBilin ℝ ℝ w cHat : ℝ) : EReal) -
          VariationalAnalysis.extendedIndicatorCost Ω X w) z)
      rw [VariationalAnalysis.extendedIndicatorCost_of_mem hz, dotProductBilin_apply_apply,
        ← EReal.coe_sub, dotProduct_comm z cHat]
    have hne_top :
        TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
          (VariationalAnalysis.extendedIndicatorCost Ω X) cHat ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top S) hle
    have hne_bot :
        TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
          (VariationalAnalysis.extendedIndicatorCost Ω X) cHat ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hge_pt xStar hxStar)
    refine le_antisymm hle ?_
    induction hfc :
        TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
          (VariationalAnalysis.extendedIndicatorCost Ω X) cHat with
    | bot => exact absurd hfc hne_bot
    | top => exact absurd hfc hne_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le (Set.Nonempty.image _ ⟨xStar, hxStar⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hzr := hge_pt z hz
      rw [hfc, EReal.coe_le_coe_iff] at hzr
      exact hzr
  rw [VariationalAnalysis.fenchelYoungGap_apply, VariationalAnalysis.extendedIndicatorCost_of_mem
    hxStar, hfc_eq, dotProductBilin_apply_apply, ← EReal.coe_add, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]
  have hshift :
      fenchelYoungLoss X Ω xStar cHat = S + (Ω xStar - cHat ⬝ᵥ xStar) := by
    rw [fenchelYoungLoss_def, ← sSup_image_add_const ⟨xStar, hxStar⟩ hbdd (Ω xStar - cHat ⬝ᵥ xStar)]
    congr 1; ext y
    refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      simp only [dotProduct_sub] <;> ring
  rw [hshift, dotProduct_comm xStar cHat]
  ring

end FenchelYoung

/-! ### Section 3.5: Effect of Approximation Error (`Theorem 3.2`) -/

section ApproximationError

/-- Misspecified general surrogate loss `\ell_{GEN}^\epsilon(cHat)` (Section 3.5, line 864). -/
def approxGenLoss {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g : (n → ℝ) → ℝ)
    (xStarEps cHat : n → ℝ) : ℝ :=
  genLoss X g xStarEps cHat

/-- Unfolding lemma for `approxGenLoss`. -/
lemma approxGenLoss_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (g : (n → ℝ) → ℝ)
    (xStarEps cHat : n → ℝ) :
    approxGenLoss X g xStarEps cHat = genLoss X g xStarEps cHat := rfl

/-- `Theorem 3.2`: if `xStarEps ∈ X` is `ε`-optimal for `g` relative
to `xStar` and `approxGenLoss X g xStarEps cHat ≤ δ`, then every `x ∈ upperMinimizers X cHat`
satisfies `g x ≤ g xStar + ε + δ`. -/
theorem suboptimality_le_of_approxGenLoss_le {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    {xStar xStarEps cHat x : n → ℝ} {ε δ : ℝ} (hxStarEps : xStarEps ∈ X)
    (heps : g xStarEps ≤ g xStar + ε) (hdelta : approxGenLoss X g xStarEps cHat ≤ δ)
    (hx : x ∈ upperMinimizers X cHat) :
    g x ≤ g xStar + ε + δ := by
  have hle : g x - g xStarEps - cHat ⬝ᵥ (x - xStarEps) ≤ δ :=
    (le_genLoss_of_isBounded hX hg xStarEps cHat hx.1).trans hdelta
  have hc : cHat ⬝ᵥ x ≤ cHat ⬝ᵥ xStarEps := hx.2 hxStarEps
  rw [dotProduct_sub] at hle; linarith

/-- Consequence of `Theorem 3.2`: when `upperMinimizers X cHat` is nonempty,
`suboptimalityLoss X g xStar cHat ≤ ε + δ`. -/
theorem suboptimalityLoss_le_of_approxGenLoss_le {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : Bornology.IsBounded X) {g : (n → ℝ) → ℝ} (hg : BddAbove (g '' X))
    {xStar xStarEps cHat : n → ℝ} {ε δ : ℝ} (hxStarEps : xStarEps ∈ X)
    (heps : g xStarEps ≤ g xStar + ε) (hdelta : approxGenLoss X g xStarEps cHat ≤ δ)
    (hne : (upperMinimizers X cHat).Nonempty) :
    suboptimalityLoss X g xStar cHat ≤ ε + δ := by
  rw [suboptimalityLoss_def]
  have hsup : sSup (g '' upperMinimizers X cHat) ≤ g xStar + ε + δ :=
    csSup_le (hne.image g) fun _ ⟨_, hx, h⟩ ↦
      h ▸ suboptimality_le_of_approxGenLoss_le hX hg hxStarEps heps hdelta hx
  linarith

end ApproximationError

/-! ### Non-degenerate Concrete Example on `Fin 2 → ℝ` -/

section ConcreteExample

/-- Three-vertex binary decision set `{![0, 0], ![1, 0], ![0, 1]} ⊆ ℝ²`. -/
def simplexVertices2 : Set (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![0, 1]}

/-- Unfolding lemma for `simplexVertices2`. -/
lemma simplexVertices2_def : simplexVertices2 = {![0, 0], ![1, 0], ![0, 1]} := rfl

/-- Membership characterization for `simplexVertices2`. -/
@[simp]
lemma mem_simplexVertices2_iff {x : Fin 2 → ℝ} :
    x ∈ simplexVertices2 ↔ x = ![0, 0] ∨ x = ![1, 0] ∨ x = ![0, 1] :=
  Iff.rfl

/-- Nonlinear upper cost `g(x₀, x₁) = (x₀ - 1)² + 2 x₁` uniquely minimized at `![1, 0]`. -/
def quadraticCost2 (x : Fin 2 → ℝ) : ℝ := (x 0 - 1) ^ 2 + 2 * x 1

/-- `ℓ¹`-distance `|x₀ - y₀| + |x₁ - y₁|` on `Fin 2 → ℝ`. -/
def l1Dist2 (x y : Fin 2 → ℝ) : ℝ := |x 0 - y 0| + |x 1 - y 1|

/-- Squared Euclidean norm penalty `x₀² + x₁²` on `Fin 2 → ℝ`. -/
def sqNorm2 (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

private lemma sSup_image_simplexVertices2 (f : (Fin 2 → ℝ) → ℝ) :
    sSup (f '' simplexVertices2) = max (f ![0, 0]) (max (f ![1, 0]) (f ![0, 1])) := by
  have himg : f '' simplexVertices2 = {f ![0, 0], f ![1, 0], f ![0, 1]} := by
    simp only [simplexVertices2, image_insert_eq, image_singleton]
  rw [himg]
  have hfin : ({f ![0, 0], f ![1, 0], f ![0, 1]} : Set ℝ).Finite := by simp
  refine le_antisymm (csSup_le (by simp) ?_) (max_le (le_csSup hfin.bddAbove (by simp))
    (max_le (le_csSup hfin.bddAbove (by simp)) (le_csSup hfin.bddAbove (by simp))))
  rintro y (rfl | rfl | rfl)
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- `quadraticCost2` satisfies `CostAssumption` at `![1, 0]` on `simplexVertices2`, and `![1, 0]`
is its unique minimizer. -/
theorem simplexVertices2_costAssumption :
    CostAssumption simplexVertices2 quadraticCost2 ![1, 0] ∧
      ∀ x ∈ simplexVertices2, IsMinOn quadraticCost2 simplexVertices2 x → x = ![1, 0] := by
  have hmem : ![1, 0] ∈ simplexVertices2 := by simp [simplexVertices2]
  have hcont : Continuous quadraticCost2 :=
    (((continuous_apply 0).sub continuous_const).pow 2).add
      (continuous_const.mul (continuous_apply 1))
  have hfin : simplexVertices2.Finite := (Set.finite_singleton _).insert _ |>.insert _
  have hcost : CostAssumption simplexVertices2 quadraticCost2 ![1, 0] := by
    refine ⟨hmem, fun x hx ↦ ?_, (hfin.image quadraticCost2).bddAbove,
      (hfin.image quadraticCost2).bddBelow, hcont.continuousOn.upperSemicontinuousOn⟩
    change quadraticCost2 ![1, 0] ≤ quadraticCost2 x
    rcases hx with rfl | rfl | rfl <;> simp [quadraticCost2]; norm_num
  refine ⟨hcost, fun x hx hmin ↦ ?_⟩
  have hle : quadraticCost2 x ≤ quadraticCost2 ![1, 0] := hmin hmem
  rcases hx with rfl | rfl | rfl
  · simp [quadraticCost2] at hle; norm_num at hle
  · rfl
  · simp [quadraticCost2] at hle; norm_num at hle

/-- Joint concrete verification of `genLoss`, Theorem 3.1(1)–(3) (including exact and `ε`-
subgradients), `aslLoss`, `zeroLoss`, `fenchelYoungLoss`, and Theorem 3.2 on `simplexVertices2`. -/
theorem simplexVertices2_surrogate_faithful :
    genLoss simplexVertices2 quadraticCost2 ![1, 0] ![-2, 1] = 0 ∧
      upperMinimizers simplexVertices2 ![-2, 1] = {![1, 0]} ∧
      suboptimalityLoss simplexVertices2 quadraticCost2 ![1, 0] ![-2, 1] = 0 ∧
      (![1, -1] ∈ TauCeti.subdifferential (dotProductBilin ℝ ℝ)
        (fun c ↦ (genLoss simplexVertices2 quadraticCost2 ![1, 0] c : EReal)) ![0, 1]) ∧
      (![1, 0] ∈ TauCeti.epsSubdifferential (dotProductBilin ℝ ℝ)
        (fun c ↦ (genLoss simplexVertices2 quadraticCost2 ![1, 0] c : EReal)) 1 ![0, 1]) ∧
      aslLoss simplexVertices2 l1Dist2 1 ![1, 0] ![-2, 1] = 0 ∧
      zeroLoss simplexVertices2 ![1, 0] 0 = 0 ∧
      zeroLoss simplexVertices2 ![1, 0] ![-2, 1] = 0 ∧
      zeroLoss simplexVertices2 ![1, 0] ![1, 1] = 1 ∧
      fenchelYoungLoss simplexVertices2 sqNorm2 ![1, 0] ![2, 0] = 0 ∧
      ![1, 0] ∈ nonlinearMinimizers simplexVertices2 sqNorm2 ![-2, 0] ∧
      (quadraticCost2 ![0, 0] ≤ quadraticCost2 ![1, 0] + 1 ∧
        approxGenLoss simplexVertices2 quadraticCost2 ![0, 0] ![0, 2] = 0 ∧
        ![0, 0] ∈ upperMinimizers simplexVertices2 ![0, 2] ∧
        quadraticCost2 ![0, 0] ≤ quadraticCost2 ![1, 0] + 1 + 0) := by
  have hcomp : IsCompact simplexVertices2 :=
    ((Set.finite_singleton _).insert _ |>.insert _).isCompact
  have hbdd := hcomp.isBounded
  obtain ⟨hcost, huniq⟩ := simplexVertices2_costAssumption
  have hgen0 : genLoss simplexVertices2 quadraticCost2 ![1, 0] ![-2, 1] = 0 := by
    rw [genLoss_def, sSup_image_simplexVertices2]
    simp [quadraticCost2, dotProduct, Fin.sum_univ_two]; norm_num
  have hsing := upperMinimizers_eq_singleton_of_genLoss_eq_zero hbdd hcost hgen0 huniq
  have hsub0 := suboptimalityLoss_eq_zero_of_genLoss_eq_zero hbdd hcost hgen0
  have hx01 : ![0, 1] ∈ simplexVertices2 := by simp [simplexVertices2]
  have hx00 : ![0, 0] ∈ simplexVertices2 := by simp [simplexVertices2]
  have hmax01 :
      IsMaxOn (fun z ↦ quadraticCost2 z - quadraticCost2 ![1, 0] - ![0, 1] ⬝ᵥ (z - ![1, 0]))
        simplexVertices2 ![0, 1] := by
    intro z hz
    rcases hz with rfl | rfl | rfl <;>
      simp [quadraticCost2, dotProduct, Fin.sum_univ_two]; norm_num
  have hsubg' : ![1, -1] ∈ TauCeti.subdifferential (dotProductBilin ℝ ℝ)
      (fun c ↦ (genLoss simplexVertices2 quadraticCost2 ![1, 0] c : EReal)) ![0, 1] := by
    have heq : (![1, 0] : Fin 2 → ℝ) - ![0, 1] = ![1, -1] := by
      ext i; fin_cases i <;> norm_num
    exact heq ▸ sub_mem_subdifferential_genLoss hbdd hcost.bddAbove hx01 hmax01
  have hgen01 : genLoss simplexVertices2 quadraticCost2 ![1, 0] ![0, 1] = 2 := by
    rw [genLoss_def, sSup_image_simplexVertices2]
    simp [quadraticCost2, dotProduct, Fin.sum_univ_two]
  have heps : genLoss simplexVertices2 quadraticCost2 ![1, 0] ![0, 1] - 1 ≤
      quadraticCost2 ![0, 0] - quadraticCost2 ![1, 0] - ![0, 1] ⬝ᵥ (![0, 0] - ![1, 0]) := by
    rw [hgen01]; simp [quadraticCost2, dotProduct, Fin.sum_univ_two]; norm_num
  have hepsg' : ![1, 0] ∈ TauCeti.epsSubdifferential (dotProductBilin ℝ ℝ)
      (fun c ↦ (genLoss simplexVertices2 quadraticCost2 ![1, 0] c : EReal)) 1 ![0, 1] := by
    have heq : (![1, 0] : Fin 2 → ℝ) = ![1, 0] - ![0, 0] := by ext i; fin_cases i <;> norm_num
    let T := TauCeti.epsSubdifferential (dotProductBilin ℝ ℝ)
      (fun c ↦ (genLoss simplexVertices2 quadraticCost2 ![1, 0] c : EReal)) 1 ![0, 1]
    change ![1, 0] ∈ T; rw [heq]
    exact sub_mem_epsSubdifferential_genLoss hbdd hcost.bddAbove hx00 heps
  have hasl0 : aslLoss simplexVertices2 l1Dist2 1 ![1, 0] ![-2, 1] = 0 := by
    rw [aslLoss_def, sSup_image_simplexVertices2]; simp [l1Dist2, dotProduct, Fin.sum_univ_two]
  have hzero0 := zeroLoss_zero_eq_zero simplexVertices2 ![1, 0]
  have hzeroGood : zeroLoss simplexVertices2 ![1, 0] ![-2, 1] = 0 := by
    refine (zeroLoss_eq_zero_iff hbdd hcost.mem).2 ?_; rw [hsing]; exact mem_singleton _
  have hzeroBad : zeroLoss simplexVertices2 ![1, 0] ![1, 1] = 1 := by
    rw [zeroLoss_def, sSup_image_simplexVertices2]; simp [dotProduct, Fin.sum_univ_two]
  have hfy0 : fenchelYoungLoss simplexVertices2 sqNorm2 ![1, 0] ![2, 0] = 0 := by
    rw [fenchelYoungLoss_def, sSup_image_simplexVertices2]
    simp [sqNorm2, dotProduct, Fin.sum_univ_two]
  have hfybdd : BddBelow (sqNorm2 '' simplexVertices2) :=
    ((Set.finite_singleton _).insert _ |>.insert _ |>.image sqNorm2).bddBelow
  have hfyMin : ![1, 0] ∈ nonlinearMinimizers simplexVertices2 sqNorm2 ![-2, 0] := by
    refine (fenchelYoungLoss_neg_eq_zero_iff hbdd hfybdd hcost.mem).1 ?_
    have hneg : -(![-2, 0] : Fin 2 → ℝ) = ![2, 0] := by ext i; fin_cases i <;> norm_num
    rw [hneg, hfy0]
  have happroxEps : quadraticCost2 ![0, 0] ≤ quadraticCost2 ![1, 0] + 1 := by
    simp [quadraticCost2]
  have happroxDelta : approxGenLoss simplexVertices2 quadraticCost2 ![0, 0] ![0, 2] = 0 := by
    rw [approxGenLoss_def, genLoss_def, sSup_image_simplexVertices2]
    simp [quadraticCost2, dotProduct, Fin.sum_univ_two]
  have happroxMin : ![0, 0] ∈ upperMinimizers simplexVertices2 ![0, 2] := by
    refine ⟨hx00, fun z hz ↦ ?_⟩
    change ![0, 2] ⬝ᵥ ![0, 0] ≤ ![0, 2] ⬝ᵥ z
    rcases hz with rfl | rfl | rfl <;> simp [dotProduct, Fin.sum_univ_two]
  have happroxBound := suboptimality_le_of_approxGenLoss_le hbdd hcost.bddAbove hx00 happroxEps
    happroxDelta.le happroxMin
  exact ⟨hgen0, hsing, hsub0, hsubg', hepsg', hasl0, hzero0, hzeroGood, hzeroBad, hfy0, hfyMin,
    happroxEps, happroxDelta, happroxMin, happroxBound⟩

/-- Compact convex 2D unit simplex `{x ∈ ℝ² | 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ x₀ + x₁ ≤ 1}`. -/
def unitSimplex2 : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- Counterexample refuting Table 1 (`\label{tab:losses}`, line 700) for `Z`-loss: on the compact
convex simplex `unitSimplex2` with smooth strictly convex `quadraticCost2`, `cHat = ![0, 1] ≠ 0`
achieves `zeroLoss = 0` yet `suboptimalityLoss = 1 ≠ 0` because `upperMinimizers` is an entire edge.
-/
theorem counterexample_table1_zeroLoss_nonzero :
    IsCompact unitSimplex2 ∧ Convex ℝ unitSimplex2 ∧
      CostAssumption unitSimplex2 quadraticCost2 ![1, 0] ∧
      (∀ x ∈ unitSimplex2, IsMinOn quadraticCost2 unitSimplex2 x → x = ![1, 0]) ∧
      (![0, 1] : Fin 2 → ℝ) ≠ 0 ∧
      zeroLoss unitSimplex2 ![1, 0] ![0, 1] = 0 ∧
      suboptimalityLoss unitSimplex2 quadraticCost2 ![1, 0] ![0, 1] = 1 ∧ (1 : ℝ) ≠ 0 := by
  have hcomp : IsCompact unitSimplex2 := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · have heq : unitSimplex2 =
          {x : Fin 2 → ℝ | 0 ≤ x 0} ∩ ({x | 0 ≤ x 1} ∩ {x | x 0 + x 1 ≤ 1}) := by
        ext x; simp [unitSimplex2]
      rw [heq]
      exact (isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun x hx ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
      rcases hx with ⟨h0, h1, hsum⟩
      fin_cases i
      · dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hconv : Convex ℝ unitSimplex2 := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1, hxsum⟩; rcases hy with ⟨hy0, hy1, hysum⟩
    simp only [unitSimplex2, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hx10 : (![1, 0] : Fin 2 → ℝ) ∈ unitSimplex2 := by
    simp [unitSimplex2]
  have hx00 : (![0, 0] : Fin 2 → ℝ) ∈ unitSimplex2 := by
    simp [unitSimplex2]
  have hcont : Continuous quadraticCost2 :=
    (((continuous_apply 0).sub continuous_const).pow 2).add
      (continuous_const.mul (continuous_apply 1))
  have hcost : CostAssumption unitSimplex2 quadraticCost2 ![1, 0] := by
    refine ⟨hx10, fun x hx ↦ ?_, hcomp.bddAbove_image hcont.continuousOn, ⟨0, ?_⟩,
      hcont.continuousOn.upperSemicontinuousOn⟩
    · change quadraticCost2 ![1, 0] ≤ quadraticCost2 x
      simp only [quadraticCost2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 0 - 1), hx.2.1]
    · rintro _ ⟨x, hx, rfl⟩
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hx.2.1)
  have huniq : ∀ x ∈ unitSimplex2, IsMinOn quadraticCost2 unitSimplex2 x → x = ![1, 0] := by
    intro x hx hmin
    have hle : quadraticCost2 x ≤ quadraticCost2 ![1, 0] := hmin hx10
    simp only [quadraticCost2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - 1), hx.2.1]
    have hx0 : x 0 = 1 := by nlinarith [sq_nonneg (x 0 - 1)]
    ext i; fin_cases i <;> assumption
  have hne0 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have h1 := congr_fun h 1; norm_num at h1
  have hmem_min : ∀ z ∈ unitSimplex2, z 1 = 0 → z ∈ upperMinimizers unitSimplex2 ![0, 1] := by
    intro z hz hz1
    refine ⟨hz, fun w hw ↦ ?_⟩
    change ![0, 1] ⬝ᵥ z ≤ ![0, 1] ⬝ᵥ w
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
    linarith [hw.2.1]
  have hz0 : zeroLoss unitSimplex2 ![1, 0] ![0, 1] = 0 :=
    (zeroLoss_eq_zero_iff hcomp.isBounded hx10).mpr (hmem_min ![1, 0] hx10 rfl)
  have hsub : suboptimalityLoss unitSimplex2 quadraticCost2 ![1, 0] ![0, 1] = 1 := by
    rw [suboptimalityLoss_def]
    have hq10 : quadraticCost2 ![1, 0] = 0 := by simp [quadraticCost2]
    have hq00 : quadraticCost2 ![0, 0] = 1 := by simp [quadraticCost2]
    have h00_min : (![0, 0] : Fin 2 → ℝ) ∈ upperMinimizers unitSimplex2 ![0, 1] :=
      hmem_min ![0, 0] hx00 rfl
    have hle1 : ∀ y ∈ quadraticCost2 '' upperMinimizers unitSimplex2 ![0, 1], y ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : x 1 = 0 := by
        have hdot : ![0, 1] ⬝ᵥ x ≤ ![0, 1] ⬝ᵥ ![1, 0] := hx.2 hx10
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add] at hdot
        linarith [hx.1.2.1]
      have hx0lo : 0 ≤ x 0 := hx.1.1
      have hx0hi : x 0 ≤ 1 := by linarith [hx.1.2.2]
      simp only [quadraticCost2, hx1, mul_zero, add_zero]
      nlinarith
    have hsup : sSup (quadraticCost2 '' upperMinimizers unitSimplex2 ![0, 1]) = 1 :=
      le_antisymm (csSup_le (Set.Nonempty.image _ ⟨![0, 0], h00_min⟩) hle1)
        (le_trans (le_of_eq hq00.symm) (le_csSup ⟨1, hle1⟩ ⟨![0, 0], h00_min, rfl⟩))
    rw [hsup, hq10, sub_zero]
  exact ⟨hcomp, hconv, hcost, huniq, hne0, hz0, hsub, one_ne_zero⟩

/-- Counterexample witnessing the sign discrepancy between `\eqref{eq:linloss}` and
`\eqref{eq:genloss}` (`main_arxiv.tex`, lines 810 & 815): with `Ω = 0`, `genLoss` vanishes at
`cHat = ![-2, 1]` on `simplexVertices2`, whereas `generalizedPenaltyLoss` evaluates to `6 ≠ 0`. -/
theorem counterexample_genloss_sign :
    genLoss simplexVertices2 quadraticCost2 ![1, 0] ![-2, 1] = 0 ∧
      generalizedPenaltyLoss simplexVertices2 quadraticCost2 (fun _ ↦ 0) ![1, 0] ![-2, 1] = 6 ∧
      (0 : ℝ) ≠ 6 := by
  have hgen : genLoss simplexVertices2 quadraticCost2 ![1, 0] ![-2, 1] = 0 := by
    rw [genLoss_def, sSup_image_simplexVertices2]
    simp [quadraticCost2, dotProduct, Fin.sum_univ_two]; norm_num
  have hgp :
      generalizedPenaltyLoss simplexVertices2 quadraticCost2 (fun _ ↦ 0) ![1, 0] ![-2, 1] = 6 := by
    rw [generalizedPenaltyLoss_def, sSup_image_simplexVertices2]
    simp [quadraticCost2, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hgen, hgp, by norm_num⟩

/-- Four-point binary hypercube `{![0, 0], ![1, 0], ![0, 1], ![1, 1]} ⊆ ℝ²`. -/
def binaryCube2 : Set (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

/-- Counterexample refuting Table 1 (`\label{tab:losses}`, line 701) for Fenchel–Young loss on
non-convex binary sets: on compact `binaryCube2` with `quadraticCost2` and `Ω = sqNorm`,
`fenchelYoungLoss` vanishes at `-![-1, -1]`, yet `nonlinearMinimizers` is all of `binaryCube2` and
`nonlinearSuboptimalityLoss = 3 ≠ 0`. -/
theorem counterexample_table1_fenchelYoung_nonconvex :
    IsCompact binaryCube2 ∧ CostAssumption binaryCube2 quadraticCost2 ![1, 0] ∧
      (∀ x ∈ binaryCube2, IsMinOn quadraticCost2 binaryCube2 x → x = ![1, 0]) ∧
      fenchelYoungLoss binaryCube2 sqNorm ![1, 0] (-(![-1, -1] : Fin 2 → ℝ)) = 0 ∧
      nonlinearMinimizers binaryCube2 sqNorm ![-1, -1] = binaryCube2 ∧
      nonlinearSuboptimalityLoss binaryCube2 sqNorm quadraticCost2 ![1, 0] ![-1, -1] = 3 ∧
      (3 : ℝ) ≠ 0 := by
  have hfin : binaryCube2.Finite := (((Set.finite_singleton _).insert _).insert _).insert _
  have hcomp : IsCompact binaryCube2 := hfin.isCompact
  have hx10 : (![1, 0] : Fin 2 → ℝ) ∈ binaryCube2 := by simp [binaryCube2]
  have hcont : Continuous quadraticCost2 :=
    (((continuous_apply 0).sub continuous_const).pow 2).add
      (continuous_const.mul (continuous_apply 1))
  have hcost : CostAssumption binaryCube2 quadraticCost2 ![1, 0] := by
    refine ⟨hx10, fun x hx ↦ ?_, (hfin.image quadraticCost2).bddAbove,
      (hfin.image quadraticCost2).bddBelow, hcont.continuousOn.upperSemicontinuousOn⟩
    change quadraticCost2 ![1, 0] ≤ quadraticCost2 x
    rcases hx with rfl | rfl | rfl | rfl <;> simp [quadraticCost2]; norm_num
  have huniq : ∀ x ∈ binaryCube2, IsMinOn quadraticCost2 binaryCube2 x → x = ![1, 0] := by
    intro x hx hmin
    have hle : quadraticCost2 x ≤ quadraticCost2 ![1, 0] := hmin hx10
    rcases hx with rfl | rfl | rfl | rfl
    · simp [quadraticCost2] at hle; norm_num at hle
    · rfl
    · simp [quadraticCost2] at hle; norm_num at hle
    · simp [quadraticCost2] at hle; norm_num at hle
  have hval0 : ∀ x ∈ binaryCube2, (![-1, -1] : Fin 2 → ℝ) ⬝ᵥ x + sqNorm x = 0 := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [sqNorm_def, dotProduct, Fin.sum_univ_two]
  have hnl : nonlinearMinimizers binaryCube2 sqNorm ![-1, -1] = binaryCube2 := by
    ext x
    simp only [mem_nonlinearMinimizers_iff, and_iff_left_iff_imp]
    intro hx y hy
    change (![-1, -1] : Fin 2 → ℝ) ⬝ᵥ x + sqNorm x ≤ ![-1, -1] ⬝ᵥ y + sqNorm y
    rw [hval0 x hx, hval0 y hy]
  have hfy : fenchelYoungLoss binaryCube2 sqNorm ![1, 0] (-(![-1, -1] : Fin 2 → ℝ)) = 0 := by
    refine (fenchelYoungLoss_neg_eq_zero_iff hcomp.isBounded (hfin.image sqNorm).bddBelow hx10).mpr
      ?_
    rw [hnl]; exact hx10
  have hsub :
      nonlinearSuboptimalityLoss binaryCube2 sqNorm quadraticCost2 ![1, 0] ![-1, -1] = 3 := by
    rw [nonlinearSuboptimalityLoss_def, hnl]
    have hq10 : quadraticCost2 ![1, 0] = 0 := by simp [quadraticCost2]
    have hq01 : quadraticCost2 ![0, 1] = 3 := by simp [quadraticCost2]; norm_num
    have hle3 : ∀ y ∈ quadraticCost2 '' binaryCube2, y ≤ 3 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl <;> simp [quadraticCost2] <;> norm_num
    have hsup : sSup (quadraticCost2 '' binaryCube2) = 3 :=
      le_antisymm (csSup_le (Set.Nonempty.image _ ⟨![1, 0], hx10⟩) hle3)
        (le_trans (le_of_eq hq01.symm) (le_csSup ⟨3, hle3⟩ ⟨![0, 1], by simp [binaryCube2], rfl⟩))
    rw [hsup, hq10, sub_zero]
  exact ⟨hcomp, hcost, huniq, hfy, hnl, hsub, by norm_num⟩

end ConcreteExample

end Papers.arxiv_2512_03547
