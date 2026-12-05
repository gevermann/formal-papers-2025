/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Shabani, Michael Breuß,
   "Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery",
   arXiv:2503.13099v1, https://arxiv.org/abs/2503.13099. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition

/-!
# Definitions for the Semi-Monotone Goldstein Line Search Strategy

Core mathematical definitions and `@[simp]` / unfolding APIs for composite nonsmooth minimization
`F(x) = f(x) + μ c(x)`, proximal gradient descent directions, monotone and semi-monotone
Goldstein quotients, nonmonotone reference values, first-order epigraph stationarity, and
gradient strong convexity.

## Main declarations

* `Papers.arxiv_2503_13099.compositeObj`: composite objective `F(x) = f(x) + μ c(x)`.
* `Papers.arxiv_2503_13099.proxOp`, `Papers.arxiv_2503_13099.proxStep`,
  `Papers.arxiv_2503_13099.proxDir`, `Papers.arxiv_2503_13099.descentMeasure`: proximal
  operator `𝒫_c(x, ϑ)`, proximal gradient step `x_k^+`, search direction `d_k`, and directional
  descent measure `Δ_k`.
* `Papers.arxiv_2503_13099.goldsteinQuot`, `Papers.arxiv_2503_13099.windowMaxObj`,
  `Papers.arxiv_2503_13099.refObj`, `Papers.arxiv_2503_13099.relaxedGoldsteinQuot`:
  nonsmooth Goldstein quotient `ν(α_k)`, nonmonotone window maximum `F_{l(k)}`, convex-combination
  reference value `R_k`, and relaxed Goldstein quotient `λ(α_k)`.
* `Papers.arxiv_2503_13099.semiMonotoneGoldsteinBracket`,
  `Papers.arxiv_2503_13099.IsSemiMonotoneSufficientDescent`,
  `Papers.arxiv_2503_13099.IsSemiMonotoneCurvatureBound`: semi-monotone Goldstein step-size
  acceptance conditions.
* `Papers.arxiv_2503_13099.epigraphSet`, `Papers.arxiv_2503_13099.IsStationary`,
  `Papers.arxiv_2503_13099.HasStrongConvexGrad`: epigraph reformulation `Ω`, first-order
  optimality condition, and strong convexity gradient inequality.

## Source correspondence

Read against `arXiv:2503.13099v1`:

* Eq. (1): `compositeObj`, `convexOn_compositeObj`.
* Eq. (4): `descentMeasure`.
* Eq. (5): `monotoneGoldsteinCond`.
* Eqs. (7)–(8): `proxOp`, `proxStep`, `proxDir`.
* Eq. (10): `goldsteinQuot`.
* Eqs. (12)–(13): `windowMaxObj`, `IsValidMemorySeq`, `refObj`.
* Eqs. (14)–(16): `semiMonotoneGoldsteinBracket`, `relaxedGoldsteinQuot`,
  `IsSemiMonotoneSufficientDescent`.
* Eq. (19): `IsSemiMonotoneCurvatureBound`.
* Eqs. (29)–(30): `epigraphSet`, `IsStationary`.
* Remark 2, Eq. (32): `HasStrongConvexGrad`.
-/

public section

noncomputable section

open Finset Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_13099

section CompositeObjective

variable {H : Type*}

/-- Composite objective functional `F(x) = f(x) + μ * c(x)` for smooth term `f`, nonsmooth
regularizer `c`, and trade-off parameter `μ`. -/
@[expose] def compositeObj (f c : H → ℝ) (μ : ℝ) (x : H) : ℝ := f x + μ * c x

/-- Defining formula for `compositeObj`. -/
theorem compositeObj_def (f c : H → ℝ) (μ : ℝ) (x : H) :
    compositeObj f c μ x = f x + μ * c x := rfl

/-- When `μ = 0`, `compositeObj f c 0 x` simplifies to `f x`. -/
@[simp, grind =]
theorem compositeObj_zero_mu (f c : H → ℝ) (x : H) : compositeObj f c 0 x = f x := by
  simp [compositeObj_def]

/-- When `c = 0`, `compositeObj f 0 μ x` simplifies to `f x`. -/
@[simp, grind =]
theorem compositeObj_zero_right (f : H → ℝ) (μ : ℝ) (x : H) : compositeObj f 0 μ x = f x := by
  simp [compositeObj_def]

/-- When `f = 0`, `compositeObj 0 c μ x` simplifies to `μ * c x`. -/
@[simp, grind =]
theorem compositeObj_zero_left (c : H → ℝ) (μ : ℝ) (x : H) : compositeObj 0 c μ x = μ * c x := by
  simp [compositeObj_def]

/-- Increment decomposition `F(y) - F(x) = (f(y) - f(x)) + μ * (c(y) - c(x))`. -/
theorem compositeObj_sub (f c : H → ℝ) (μ : ℝ) (x y : H) :
    compositeObj f c μ y - compositeObj f c μ x = (f y - f x) + μ * (c y - c x) := by
  simp only [compositeObj_def]
  ring

/-- Convexity of `compositeObj f c μ` on `Set.univ` when `f` and `c` are convex and `0 ≤ μ`. -/
theorem convexOn_compositeObj [AddCommMonoid H] [Module ℝ H] {f c : H → ℝ} {μ : ℝ}
    (hf : ConvexOn ℝ univ f) (hc : ConvexOn ℝ univ c) (hμ : 0 ≤ μ) :
    ConvexOn ℝ univ (compositeObj f c μ) :=
  hf.add (hc.smul hμ)

end CompositeObjective

section ProximalDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Proximal operator `𝒫_c(x, ϑ) = argmin_y { ϑ c(y) + (1 / 2) ‖x - y‖ ^ 2 }`, realized via
`TauCeti.proximalMap` on `(fun y ↦ (c y : EReal))` with nonnegative parameter `Real.toNNReal ϑ`. -/
@[expose] def proxOp (c : H → ℝ) (ϑ : ℝ) (x : H) : H :=
  TauCeti.proximalMap (fun y ↦ (c y : EReal)) (Real.toNNReal ϑ) x

/-- Defining formula for `proxOp`. -/
theorem proxOp_def (c : H → ℝ) (ϑ : ℝ) (x : H) :
    proxOp c ϑ x = TauCeti.proximalMap (fun y ↦ (c y : EReal)) (Real.toNNReal ϑ) x := rfl

end ProximalDefs

section ProximalStepDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Forward–backward proximal step `x^+ = 𝒫_c(x - τ • g x, μ * τ)`. -/
@[expose] def proxStep (c : H → ℝ) (g : H → H) (μ τ : ℝ) (x : H) : H :=
  proxOp c (μ * τ) (x - τ • g x)

/-- Defining formula for `proxStep`. -/
theorem proxStep_def (c : H → ℝ) (g : H → H) (μ τ : ℝ) (x : H) :
    proxStep c g μ τ x = proxOp c (μ * τ) (x - τ • g x) := rfl

/-- Proximal gradient descent direction `d = x^+ - x`. -/
@[expose] def proxDir (c : H → ℝ) (g : H → H) (μ τ : ℝ) (x : H) : H :=
  proxStep c g μ τ x - x

/-- Defining formula for `proxDir`. -/
theorem proxDir_def (c : H → ℝ) (g : H → H) (μ τ : ℝ) (x : H) :
    proxDir c g μ τ x = proxStep c g μ τ x - x := rfl

/-- Adding `proxDir` to `x` recovers `proxStep`. -/
@[simp, grind =]
theorem add_proxDir_eq_proxStep (c : H → ℝ) (g : H → H) (μ τ : ℝ) (x : H) :
    x + proxDir c g μ τ x = proxStep c g μ τ x := by
  rw [proxDir_def, add_sub_cancel]

end ProximalStepDefs

section DescentMeasureDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directional descent measure `Δ = ⟪g x, d⟫ + μ * (c(x + d) - c(x))` for composite objective
`f + μ c` at `x` along direction `d`. -/
@[expose] def descentMeasure (g : H → H) (c : H → ℝ) (μ : ℝ) (x d : H) : ℝ :=
  ⟪g x, d⟫ + μ * (c (x + d) - c x)

/-- Defining formula for `descentMeasure`. -/
theorem descentMeasure_def (g : H → H) (c : H → ℝ) (μ : ℝ) (x d : H) :
    descentMeasure g c μ x d = ⟪g x, d⟫ + μ * (c (x + d) - c x) := rfl

/-- Along the zero direction `d = 0`, `descentMeasure` vanishes. -/
@[simp, grind =]
theorem descentMeasure_zero_dir (g : H → H) (c : H → ℝ) (μ : ℝ) (x : H) :
    descentMeasure g c μ x 0 = 0 := by
  simp [descentMeasure_def]

end DescentMeasureDefs

section MemoryAndRefDefs

/-- Maximum objective value `F_{l(k)} = max_{0 ≤ j ≤ m} F_{k - j}` over a window of size `m`. -/
@[expose] def windowMaxObj (F_seq : ℕ → ℝ) (m k : ℕ) : ℝ :=
  ((Finset.range (m + 1)).image (fun j : ℕ ↦ F_seq (k - j))).max'
    (Finset.image_nonempty.2 Finset.nonempty_range_add_one)

/-- Defining formula for `windowMaxObj`. -/
theorem windowMaxObj_def (F_seq : ℕ → ℝ) (m k : ℕ) :
    windowMaxObj F_seq m k =
      ((Finset.range (m + 1)).image (fun j : ℕ ↦ F_seq (k - j))).max'
        (Finset.image_nonempty.2 Finset.nonempty_range_add_one) := rfl

/-- Every iterate value `F_{k - j}` with `j ≤ m` is bounded above by `windowMaxObj F_seq m k`. -/
theorem le_windowMaxObj (F_seq : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) (k : ℕ) :
    F_seq (k - j) ≤ windowMaxObj F_seq m k := by
  rw [windowMaxObj_def]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun j : ℕ ↦ F_seq (k - j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

/-- The current iterate value `F_k` satisfies `F_k ≤ windowMaxObj F_seq m k`. -/
theorem self_le_windowMaxObj (F_seq : ℕ → ℝ) (m k : ℕ) :
    F_seq k ≤ windowMaxObj F_seq m k := by
  simpa only [Nat.sub_zero] using le_windowMaxObj F_seq (Nat.zero_le m) k

/-- There exists an offset `j ≤ m` realizing `windowMaxObj F_seq m k = F_{k - j}`. -/
theorem exists_windowMaxObj_eq (F_seq : ℕ → ℝ) (m k : ℕ) :
    ∃ j ≤ m, windowMaxObj F_seq m k = F_seq (k - j) := by
  have hmem : windowMaxObj F_seq m k ∈ (Finset.range (m + 1)).image (fun j : ℕ ↦ F_seq (k - j)) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.1 hmem with ⟨j, hj, hEq⟩
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hEq.symm⟩

/-- Validity predicate for the nonmonotone memory schedule `(m, l)` with window bound `N ≥ 1`:
`m 0 = 0`, `m (k + 1) ≤ min (m k + 1) (N - 1)`, and `k - m k ≤ l k ≤ k`. -/
@[expose] def IsValidMemorySeq (N : ℕ) (m l : ℕ → ℕ) : Prop :=
  1 ≤ N ∧ m 0 = 0 ∧ (∀ k : ℕ, m (k + 1) ≤ min (m k + 1) (N - 1)) ∧
    (∀ k : ℕ, k - m k ≤ l k ∧ l k ≤ k)

/-- Unfolding equivalence for `IsValidMemorySeq`. -/
@[simp, grind =]
theorem isValidMemorySeq_iff {N : ℕ} {m l : ℕ → ℕ} :
    IsValidMemorySeq N m l ↔
      1 ≤ N ∧ m 0 = 0 ∧ (∀ k : ℕ, m (k + 1) ≤ min (m k + 1) (N - 1)) ∧
        (∀ k : ℕ, k - m k ≤ l k ∧ l k ≤ k) := Iff.rfl

/-- Nonmonotone reference value `R_k = η * F_{l(k)} + (1 - η) * F_k`. -/
@[expose] def refObj (η F_l F_k : ℝ) : ℝ := η * F_l + (1 - η) * F_k

/-- Defining formula for `refObj`. -/
theorem refObj_def (η F_l F_k : ℝ) : refObj η F_l F_k = η * F_l + (1 - η) * F_k := rfl

/-- When `η = 0`, `refObj 0 F_l F_k` reduces to `F_k` (monotone regime). -/
@[simp, grind =]
theorem refObj_zero_eta (F_l F_k : ℝ) : refObj 0 F_l F_k = F_k := by
  simp [refObj_def]

/-- When `η = 1`, `refObj 1 F_l F_k` reduces to `F_l` (Grippo–Lampariello–Lucidi regime). -/
@[simp, grind =]
theorem refObj_one_eta (F_l F_k : ℝ) : refObj 1 F_l F_k = F_l := by
  simp [refObj_def]

/-- When `0 ≤ η` and `F_k ≤ F_l`, the reference value satisfies `F_k ≤ refObj η F_l F_k`. -/
theorem self_le_refObj {η F_l F_k : ℝ} (hη : 0 ≤ η) (hF : F_k ≤ F_l) :
    F_k ≤ refObj η F_l F_k := by
  rw [refObj_def]
  nlinarith

/-- When `η ≤ 1` and `F_k ≤ F_l`, the reference value satisfies `refObj η F_l F_k ≤ F_l`. -/
theorem refObj_le_max {η F_l F_k : ℝ} (hη : η ≤ 1) (hF : F_k ≤ F_l) :
    refObj η F_l F_k ≤ F_l := by
  rw [refObj_def]
  nlinarith

end MemoryAndRefDefs

section GoldsteinDefinitions

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Nonsmooth Goldstein quotient `ν(α) = (F(x + α • d) - F(x)) / (α * Δ)`. -/
@[expose] def goldsteinQuot (F : H → ℝ) (x d : H) (Δ α : ℝ) : ℝ :=
  (F (x + α • d) - F x) / (α * Δ)

/-- Defining formula for `goldsteinQuot`. -/
theorem goldsteinQuot_def (F : H → ℝ) (x d : H) (Δ α : ℝ) :
    goldsteinQuot F x d Δ α = (F (x + α • d) - F x) / (α * Δ) := rfl

/-- Clearing the denominator of `goldsteinQuot` when `α ≠ 0` and `Δ ≠ 0`. -/
theorem mul_goldsteinQuot_eq {F : H → ℝ} {x d : H} {Δ α : ℝ} (hα : α ≠ 0) (hΔ : Δ ≠ 0) :
    α * Δ * goldsteinQuot F x d Δ α = F (x + α • d) - F x := by
  rw [goldsteinQuot_def, mul_div_cancel₀ _ (mul_ne_zero hα hΔ)]

/-- Classical monotone Goldstein two-sided step-size condition
`F(x) + θ₂ * α * Δ ≤ F(x + α • d) ≤ F(x) + θ₁ * α * Δ`. -/
@[expose] def monotoneGoldsteinCond (F : H → ℝ) (x d : H) (Δ θ₁ θ₂ α : ℝ) : Prop :=
  F x + θ₂ * α * Δ ≤ F (x + α • d) ∧ F (x + α • d) ≤ F x + θ₁ * α * Δ

/-- Defining formula for `monotoneGoldsteinCond`. -/
theorem monotoneGoldsteinCond_def (F : H → ℝ) (x d : H) (Δ θ₁ θ₂ α : ℝ) :
    monotoneGoldsteinCond F x d Δ θ₁ θ₂ α ↔
      F x + θ₂ * α * Δ ≤ F (x + α • d) ∧ F (x + α • d) ≤ F x + θ₁ * α * Δ := Iff.rfl

/-- Unfolding equivalence for `monotoneGoldsteinCond`. -/
@[simp, grind =]
theorem monotoneGoldsteinCond_iff {F : H → ℝ} {x d : H} {Δ θ₁ θ₂ α : ℝ} :
    monotoneGoldsteinCond F x d Δ θ₁ θ₂ α ↔
      F x + θ₂ * α * Δ ≤ F (x + α • d) ∧ F (x + α • d) ≤ F x + θ₁ * α * Δ := Iff.rfl

/-- Relaxed nonsmooth Goldstein quotient `λ(α) = (F(x + α • d) - R) / (α * Δ)` relative to
reference value `R`. -/
@[expose] def relaxedGoldsteinQuot (F : H → ℝ) (R : ℝ) (x d : H) (Δ α : ℝ) : ℝ :=
  (F (x + α • d) - R) / (α * Δ)

/-- Defining formula for `relaxedGoldsteinQuot`. -/
theorem relaxedGoldsteinQuot_def (F : H → ℝ) (R : ℝ) (x d : H) (Δ α : ℝ) :
    relaxedGoldsteinQuot F R x d Δ α = (F (x + α • d) - R) / (α * Δ) := rfl

/-- Clearing the denominator of `relaxedGoldsteinQuot` when `α ≠ 0` and `Δ ≠ 0`. -/
theorem mul_relaxedGoldsteinQuot_eq {F : H → ℝ} {R : ℝ} {x d : H} {Δ α : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) :
    α * Δ * relaxedGoldsteinQuot F R x d Δ α = F (x + α • d) - R := by
  rw [relaxedGoldsteinQuot_def, mul_div_cancel₀ _ (mul_ne_zero hα hΔ)]

/-- Semi-monotone Goldstein two-sided bracket
`F(x) + θ₂ * α * Δ ≤ F(x + α • d) ≤ R + θ₁ * α * Δ`. -/
@[expose] def semiMonotoneGoldsteinBracket (F : H → ℝ) (R : ℝ) (x d : H) (Δ θ₁ θ₂ α : ℝ) : Prop :=
  F x + θ₂ * α * Δ ≤ F (x + α • d) ∧ F (x + α • d) ≤ R + θ₁ * α * Δ

/-- Defining formula for `semiMonotoneGoldsteinBracket`. -/
theorem semiMonotoneGoldsteinBracket_def (F : H → ℝ) (R : ℝ) (x d : H) (Δ θ₁ θ₂ α : ℝ) :
    semiMonotoneGoldsteinBracket F R x d Δ θ₁ θ₂ α ↔
      F x + θ₂ * α * Δ ≤ F (x + α • d) ∧ F (x + α • d) ≤ R + θ₁ * α * Δ := Iff.rfl

/-- Unfolding equivalence for `semiMonotoneGoldsteinBracket`. -/
@[simp, grind =]
theorem semiMonotoneGoldsteinBracket_iff {F : H → ℝ} {R : ℝ} {x d : H} {Δ θ₁ θ₂ α : ℝ} :
    semiMonotoneGoldsteinBracket F R x d Δ θ₁ θ₂ α ↔
      F x + θ₂ * α * Δ ≤ F (x + α • d) ∧ F (x + α • d) ≤ R + θ₁ * α * Δ := Iff.rfl

/-- Semi-monotone sufficient descent condition `ν(α) * |1 - λ(α)| ≥ θ`. -/
@[expose] def IsSemiMonotoneSufficientDescent (F : H → ℝ) (R : ℝ) (x d : H) (Δ θ α : ℝ) : Prop :=
  θ ≤ goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α|

/-- Defining formula for `IsSemiMonotoneSufficientDescent`. -/
theorem isSemiMonotoneSufficientDescent_def (F : H → ℝ) (R : ℝ) (x d : H) (Δ θ α : ℝ) :
    IsSemiMonotoneSufficientDescent F R x d Δ θ α ↔
      θ ≤ goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α| := Iff.rfl

/-- Unfolding equivalence for `IsSemiMonotoneSufficientDescent`. -/
@[simp, grind =]
theorem isSemiMonotoneSufficientDescent_iff {F : H → ℝ} {R : ℝ} {x d : H} {Δ θ α : ℝ} :
    IsSemiMonotoneSufficientDescent F R x d Δ θ α ↔
      θ ≤ goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α| := Iff.rfl

end GoldsteinDefinitions

section CurvatureBoundDef

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Lower curvature bound `-(α ^ 2 / 2) * L * ‖d‖ ^ 2 + α * Δ ≤ F(x + α • d) - R` ensuring
step sizes are not overly small relative to the Lipschitz curvature `L`. -/
@[expose] def IsSemiMonotoneCurvatureBound (F : H → ℝ) (R : ℝ) (x d : H) (Δ L α : ℝ) : Prop :=
  -(α ^ 2 / 2) * L * ‖d‖ ^ 2 + α * Δ ≤ F (x + α • d) - R

/-- Defining formula for `IsSemiMonotoneCurvatureBound`. -/
theorem isSemiMonotoneCurvatureBound_def (F : H → ℝ) (R : ℝ) (x d : H) (Δ L α : ℝ) :
    IsSemiMonotoneCurvatureBound F R x d Δ L α ↔
      -(α ^ 2 / 2) * L * ‖d‖ ^ 2 + α * Δ ≤ F (x + α • d) - R := Iff.rfl

/-- Unfolding equivalence for `IsSemiMonotoneCurvatureBound`. -/
@[simp, grind =]
theorem isSemiMonotoneCurvatureBound_iff {F : H → ℝ} {R : ℝ} {x d : H} {Δ L α : ℝ} :
    IsSemiMonotoneCurvatureBound F R x d Δ L α ↔
      -(α ^ 2 / 2) * L * ‖d‖ ^ 2 + α * Δ ≤ F (x + α • d) - R := Iff.rfl

end CurvatureBoundDef

section EpigraphDefs

variable {H : Type*}

/-- Epigraph set `Ω = { (x, ζ) ∈ H × ℝ | c(x) ≤ ζ }` used in the smooth epigraph reformulation
of `min_{x} f(x) + μ c(x)`. -/
@[expose] def epigraphSet (c : H → ℝ) : Set (H × ℝ) := {p : H × ℝ | c p.1 ≤ p.2}

/-- Defining formula for `epigraphSet`. -/
theorem epigraphSet_def (c : H → ℝ) : epigraphSet c = {p : H × ℝ | c p.1 ≤ p.2} := rfl

/-- Membership characterization for `epigraphSet`. -/
@[simp, grind =]
theorem mem_epigraphSet_iff {c : H → ℝ} {p : H × ℝ} : p ∈ epigraphSet c ↔ c p.1 ≤ p.2 := Iff.rfl

/-- A convex function `c : H → ℝ` on `Set.univ` has a convex epigraph `epigraphSet c`. -/
theorem convex_epigraphSet_of_convexOn [AddCommMonoid H] [Module ℝ H] {c : H → ℝ}
    (hc : ConvexOn ℝ univ c) : Convex ℝ (epigraphSet c) := by
  intro p hp q hq a b ha hb hab
  rw [mem_epigraphSet_iff] at hp hq ⊢
  calc c ((a • p + b • q).1)
      = c (a • p.1 + b • q.1) := rfl
    _ ≤ a * c p.1 + b * c q.1 := hc.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = (a • p + b • q).2 := rfl

end EpigraphDefs

section StationarityAndStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order epigraph stationarity condition for `f + μ c` at `xStar`:
`⟪g xStar, x - xStar⟫ + μ * (ζ - c xStar) ≥ 0` for all `(x, ζ) ∈ epigraphSet c`. -/
@[expose] def IsStationary (g : H → H) (c : H → ℝ) (μ : ℝ) (xStar : H) : Prop :=
  ∀ p ∈ epigraphSet c, 0 ≤ ⟪g xStar, p.1 - xStar⟫ + μ * (p.2 - c xStar)

/-- Defining formula for `IsStationary`. -/
theorem isStationary_def (g : H → H) (c : H → ℝ) (μ : ℝ) (xStar : H) :
    IsStationary g c μ xStar ↔
      ∀ p ∈ epigraphSet c, 0 ≤ ⟪g xStar, p.1 - xStar⟫ + μ * (p.2 - c xStar) := Iff.rfl

/-- Unfolding equivalence for `IsStationary`. -/
@[simp, grind =]
theorem isStationary_iff {g : H → H} {c : H → ℝ} {μ : ℝ} {xStar : H} :
    IsStationary g c μ xStar ↔
      ∀ p ∈ epigraphSet c, 0 ≤ ⟪g xStar, p.1 - xStar⟫ + μ * (p.2 - c xStar) := Iff.rfl

/-- Gradient strong convexity condition `0 < L' ∧ ∀ x y, L' * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫`. -/
@[expose] def HasStrongConvexGrad (g : H → H) (L' : ℝ) : Prop :=
  0 < L' ∧ ∀ x y : H, L' * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫

/-- Defining formula for `HasStrongConvexGrad`. -/
theorem hasStrongConvexGrad_def (g : H → H) (L' : ℝ) :
    HasStrongConvexGrad g L' ↔
      0 < L' ∧ ∀ x y : H, L' * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := Iff.rfl

/-- Unfolding equivalence for `HasStrongConvexGrad`. -/
@[simp, grind =]
theorem hasStrongConvexGrad_iff {g : H → H} {L' : ℝ} :
    HasStrongConvexGrad g L' ↔
      0 < L' ∧ ∀ x y : H, L' * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := Iff.rfl

end StationarityAndStrongConvexity

end Papers.arxiv_2503_13099
