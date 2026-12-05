module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Consciousness as Entropy Reduction

Core scenario distributions on Mathlib's `Convexity.StdSimplex ℝ Ω`, subset probabilities,
determined and unintegrated distributions, channel marginals, convex tracking, and the
refusal/Shannon/weighted/S2C entropy functionals for Yifeng Chen and J. W. Sanders
(`arXiv:2510.06297v1`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_06297

open Convexity

/-- Total probability mass $x_S = \sum_{r \in S} x(r)$ of a finite subset $S$ of scenarios. -/
@[expose] def subsetProb {Ω : Type*} (x : StdSimplex ℝ Ω) (S : Finset Ω) : ℝ :=
  ∑ r ∈ S, x.weights r

/-- Sum formula for `subsetProb`. -/
theorem subsetProb_def {Ω : Type*} (x : StdSimplex ℝ Ω) (S : Finset Ω) :
    subsetProb x S = ∑ r ∈ S, x.weights r := rfl

@[simp, grind =]
theorem subsetProb_empty {Ω : Type*} (x : StdSimplex ℝ Ω) :
    subsetProb x ∅ = 0 := by simp [subsetProb]

@[simp, grind =]
theorem subsetProb_univ {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    subsetProb x Finset.univ = 1 := by simp [subsetProb]

@[simp, grind =]
theorem subsetProb_singleton {Ω : Type*} (x : StdSimplex ℝ Ω) (r : Ω) :
    subsetProb x {r} = x.weights r := by simp [subsetProb]

/-- Construct an element of `StdSimplex ℝ Ω` on a finite type from nonnegative weights
summing to $1$. -/
noncomputable def mkSimplex {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (h0 : ∀ r, 0 ≤ f r) (h1 : ∑ r, f r = 1) : StdSimplex ℝ Ω where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg r := by simpa using h0 r
  total := by simpa [Finsupp.sum_fintype] using h1

@[simp, grind =]
theorem mkSimplex_weights_apply {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (h0 : ∀ r, 0 ≤ f r) (h1 : ∑ r, f r = 1) (r : Ω) :
    (mkSimplex f h0 h1).weights r = f r := by simp [mkSimplex]

/-- A scenario distribution is determined if it is a point-mass distribution assigning
probability $1$ to one scenario and $0$ to all other scenarios. -/
@[expose] def IsDetermined {Ω : Type*} (x : StdSimplex ℝ Ω) : Prop :=
  ∃ r : Ω, x.weights r = 1 ∧ ∀ s : Ω, s ≠ r → x.weights s = 0

/-- Unfolding characterization of `IsDetermined`. -/
theorem isDetermined_iff {Ω : Type*} (x : StdSimplex ℝ Ω) :
    IsDetermined x ↔ ∃ r : Ω, x.weights r = 1 ∧ ∀ s : Ω, s ≠ r → x.weights s = 0 := Iff.rfl

@[simp]
theorem isDetermined_single {Ω : Type*} (r : Ω) :
    IsDetermined (StdSimplex.single (R := ℝ) r) :=
  ⟨r, by simp, fun s hsr ↦ by simp [hsr.symm]⟩

/-- Convert a finite simplex distribution `x : StdSimplex ℝ Ω` to a `PMF Ω`. -/
noncomputable def toPMF {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) : PMF Ω :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (x.weights r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ x.weights_nonneg r,
      x.total_of_fintype, ENNReal.ofReal_one])

/-- Pointwise evaluation of `toPMF` in `ℝ≥0∞`. -/
theorem toPMF_apply {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) (r : Ω) :
    toPMF x r = ENNReal.ofReal (x.weights r) := by rfl

@[simp, grind =]
theorem toPMF_apply_toReal {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) (r : Ω) :
    (toPMF x r).toReal = x.weights r := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (x.weights_nonneg r)]

/-- Cartesian product of two finite scenario distributions on `Ω₁` and `Ω₂`. -/
noncomputable def prodDist {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (x : StdSimplex ℝ Ω₁) (y : StdSimplex ℝ Ω₂) : StdSimplex ℝ (Ω₁ × Ω₂) :=
  mkSimplex (fun p ↦ x.weights p.1 * y.weights p.2)
    (fun p ↦ mul_nonneg (x.weights_nonneg p.1) (y.weights_nonneg p.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, y.total_of_fintype, mul_one, x.total_of_fintype])

@[simp, grind =]
theorem prodDist_weights_apply {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (x : StdSimplex ℝ Ω₁) (y : StdSimplex ℝ Ω₂) (p : Ω₁ × Ω₂) :
    (prodDist x y).weights p = x.weights p.1 * y.weights p.2 := by simp [prodDist]

/-- Independent concatenation $(x \times y) : P^{n + m} \to [0, 1]$ of an $n$-channel
distribution and an $m$-channel distribution. -/
noncomputable def channelProd {n m : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) (y : StdSimplex ℝ (Fin m → P)) :
    StdSimplex ℝ (Fin (n + m) → P) :=
  (prodDist x y).map (Fin.appendEquiv n m)

@[simp, grind =]
theorem channelProd_weights_append {n m : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) (y : StdSimplex ℝ (Fin m → P))
    (r : Fin n → P) (s : Fin m → P) :
    (channelProd x y).weights (Fin.append r s) = x.weights r * y.weights s := by
  change ((prodDist x y).map (Fin.appendEquiv n m)).weights (Fin.appendEquiv n m (r, s)) = _
  rw [StdSimplex.weights_map_apply_of_injective (Fin.appendEquiv n m).injective,
    prodDist_weights_apply]

/-- Joint $n$-channel product distribution $\prod_{i=1}^n f_i$ of $n$ single-channel
distributions. -/
noncomputable def productDist {n : ℕ} {P : Type*} [Fintype P]
    (f : Fin n → StdSimplex ℝ P) : StdSimplex ℝ (Fin n → P) :=
  mkSimplex (fun r ↦ ∏ i : Fin n, (f i).weights (r i))
    (fun r ↦ Finset.prod_nonneg fun i _ ↦ (f i).weights_nonneg (r i))
    (by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (f i).total_of_fintype)

@[simp, grind =]
theorem productDist_weights_apply {n : ℕ} {P : Type*} [Fintype P]
    (f : Fin n → StdSimplex ℝ P) (r : Fin n → P) :
    (productDist f).weights r = ∏ i : Fin n, (f i).weights (r i) := by simp [productDist]

/-- An $n$-channel scenario distribution is fully unintegrated if it factors as the Cartesian
product of $n$ single-channel distributions. -/
@[expose] def IsUnintegrated {n : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) : Prop :=
  ∃ f : Fin n → StdSimplex ℝ P, x = productDist f

/-- Unfolding characterization of `IsUnintegrated`. -/
theorem isUnintegrated_iff {n : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) :
    IsUnintegrated x ↔ ∃ f : Fin n → StdSimplex ℝ P, x = productDist f := Iff.rfl

@[simp]
theorem isUnintegrated_productDist {n : ℕ} {P : Type*} [Fintype P]
    (f : Fin n → StdSimplex ℝ P) : IsUnintegrated (productDist f) := ⟨f, rfl⟩

/-- Single-channel marginal of an $n$-channel scenario distribution on channel `i`. -/
noncomputable def channelMarginal {n : ℕ} {P : Type*}
    (x : StdSimplex ℝ (Fin n → P)) (i : Fin n) : StdSimplex ℝ P :=
  x.map (fun r ↦ r i)

/-- Pushforward formula for `channelMarginal` via `StdSimplex.map`. -/
theorem channelMarginal_def {n : ℕ} {P : Type*}
    (x : StdSimplex ℝ (Fin n → P)) (i : Fin n) :
    channelMarginal x i = x.map (fun r ↦ r i) := by rfl

/-- Linear tracking convex combination $\lambda v + (1 - \lambda) x$ of two distributions. -/
noncomputable def trackDist {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (v x : StdSimplex ℝ Ω) : StdSimplex ℝ Ω :=
  convexCombPair lam (1 - lam) h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1) v x

/-- Defining `convexCombPair` formula for `trackDist`. -/
theorem trackDist_def {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (v x : StdSimplex ℝ Ω) :
    trackDist lam h0 h1 v x =
      convexCombPair lam (1 - lam) h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1) v x := by rfl

@[simp, grind =]
theorem trackDist_weights_apply {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (v x : StdSimplex ℝ Ω) (r : Ω) :
    (trackDist lam h0 h1 v x).weights r = lam * v.weights r + (1 - lam) * x.weights r := by
  simp [trackDist]

/-- Refusal entropy $R(a) = a \log_2(e / a)$ of a probability $a \in \mathbb{R}$. -/
@[expose] noncomputable def refusalEntropy (a : ℝ) : ℝ :=
  a * Real.logb 2 (Real.exp 1 / a)

/-- Defining formula for `refusalEntropy`. -/
theorem refusalEntropy_def (a : ℝ) :
    refusalEntropy a = a * Real.logb 2 (Real.exp 1 / a) := rfl

@[simp, grind =]
theorem refusalEntropy_zero : refusalEntropy 0 = 0 := by simp [refusalEntropy]

@[simp, grind =]
theorem refusalEntropy_one : refusalEntropy 1 = Real.logb 2 (Real.exp 1) := by
  simp [refusalEntropy]

/-- Shannon entropy $\mathbf{H}(x) = \sum_r R(x_{\{r\}}) - \log_2 e$. -/
@[expose] noncomputable def shannonEntropy {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) : ℝ :=
  (∑ r : Ω, refusalEntropy (subsetProb x {r})) - Real.logb 2 (Real.exp 1)

/-- Defining formula for `shannonEntropy`. -/
theorem shannonEntropy_def {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    shannonEntropy x =
      (∑ r : Ω, refusalEntropy (subsetProb x {r})) - Real.logb 2 (Real.exp 1) := rfl

/-- Weighted general entropy $\mathbf{E}_w(x) = \sum_{S \subseteq \Omega} w_S R(x_S)$. -/
@[expose] noncomputable def weightedEntropy {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (x : StdSimplex ℝ Ω) : ℝ :=
  ∑ S : Finset Ω, w S * refusalEntropy (subsetProb x S)

/-- Defining formula for `weightedEntropy`. -/
theorem weightedEntropy_def {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (x : StdSimplex ℝ Ω) :
    weightedEntropy w x = ∑ S : Finset Ω, w S * refusalEntropy (subsetProb x S) := rfl

/-- Singleton subset weights $w_S = 1$ when $|S| = 1$ and $w_S = 0$ otherwise. -/
@[expose] def shannonWeights {Ω : Type*} (S : Finset Ω) : ℝ :=
  if S.card = 1 then 1 else 0

/-- Defining formula for `shannonWeights`. -/
theorem shannonWeights_def {Ω : Type*} (S : Finset Ω) :
    shannonWeights S = if S.card = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem shannonWeights_singleton {Ω : Type*} (r : Ω) :
    shannonWeights ({r} : Finset Ω) = 1 := by simp [shannonWeights]

/-- Perturbed S2C entropy
$\mathbf{SC}_{w, \varepsilon}(x) = \mathbf{E}_w(x) + \sum_r \varepsilon_r x_r$. -/
@[expose] noncomputable def s2cEntropy {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (x : StdSimplex ℝ Ω) : ℝ :=
  weightedEntropy w x + ∑ r : Ω, ε r * x.weights r

/-- Defining formula for `s2cEntropy`. -/
theorem s2cEntropy_def {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (x : StdSimplex ℝ Ω) :
    s2cEntropy w ε x = weightedEntropy w x + ∑ r : Ω, ε r * x.weights r := rfl

/-- Active support $\{r \in \Omega \mid x(r) > 0\}$ of a scenario distribution `x`. -/
@[expose] def activeSupport {Ω : Type*} (x : StdSimplex ℝ Ω) : Finset Ω :=
  x.weights.support

/-- Defining formula for `activeSupport`. -/
theorem activeSupport_def {Ω : Type*} (x : StdSimplex ℝ Ω) :
    activeSupport x = x.weights.support := rfl

@[simp, grind =]
theorem mem_activeSupport {Ω : Type*} {x : StdSimplex ℝ Ω} {r : Ω} :
    r ∈ activeSupport x ↔ 0 < x.weights r := by
  rw [activeSupport, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (x.weights_nonneg r) h.symm, ne_of_gt⟩

/-- The active support of any scenario distribution is nonempty. -/
theorem activeSupport_nonempty {Ω : Type*} (x : StdSimplex ℝ Ω) :
    (activeSupport x).Nonempty := x.support_weights_nonempty

end Papers.arxiv_2510_06297
