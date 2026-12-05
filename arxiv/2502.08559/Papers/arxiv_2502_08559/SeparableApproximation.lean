module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08559.DecayingSensitivity

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Separable Approximations and Quadratic Error Estimate

This module formalizes Section 3.2 (up through Lemma `\label{lem:SepApprox:QuadraticEstimate}`)
of *Separable approximations of high-dimensional functions with decaying sensitivity*
(`arXiv:2502.08559`), establishing `d`-separable function spaces, forward graph neighborhoods
and the separable approximation `Ψ_l`, the decay truncation matrices `D_l` and
`symmDecayTruncMatrix`, the quadratic error estimate, and the domain-closure counterexample.
Exponential/polynomial decay rates and the anchored decomposition follow in
`Papers.arxiv-2502.08559.SeparableApproximationRates`.

## Main declarations

- **Section 1 (`d`-separability)**: `DecayingSensitivity.IsDSeparable`,
  `DecayingSensitivity.IsDSeparableAgent`, `DecayingSensitivity.isDSeparableAgent_iff_flat`,
  `DecayingSensitivity.isDSeparable_fin2_add`, `DecayingSensitivity.not_isDSeparable_one_fin2_mul`,
  `DecayingSensitivity.not_isDSeparable_one_fin2_sin_mul`.
- **Section 2 (Forward graph neighborhoods & separable approximation `Ψ_l`)**:
  `DecayingSensitivity.forwardNeighborhood`, `DecayingSensitivity.neighborhoodDim`,
  `DecayingSensitivity.maxNeighborhoodDim`, `DecayingSensitivity.localCoordEmb`,
  `DecayingSensitivity.localStateProj`, `DecayingSensitivity.localStateLift`,
  `DecayingSensitivity.sepComponent`, `DecayingSensitivity.sepApprox`,
  `DecayingSensitivity.isDSeparableAgent_add_sepApprox`,
  `DecayingSensitivity.sepApprox_eq_of_pred_le`.
- **Section 3 (Quadratic error estimate & domain erratum counterexample)**:
  `DecayingSensitivity.decayTruncMatrix`, `DecayingSensitivity.symmDecayTruncMatrix`,
  `DecayingSensitivity.eq_add_sepApprox_of_pred_le`,
  `DecayingSensitivity.abs_sub_sepApprox_le_symmDecayTruncMatrix`,
  `DecayingSensitivity.abs_sub_sepApprox_le_decayTruncMatrix`,
  `DecayingSensitivity.exists_counterexample_quadraticEstimate_without_blockZeroClosed`.

## Source correspondence

- `sections/separableApproximation.tex`:
  - `\label{def:separable}`: `IsDSeparable`, `IsDSeparableAgent`.
  - `\label{eq:SepApprox:CDC_approx}`, `\label{rem.role_l}`:
    `forwardNeighborhood`, `neighborhoodDim`, `maxNeighborhoodDim`, `localCoordEmb`,
    `localStateProj`, `localStateLift`, `sepComponent`, `sepApprox`,
    `isDSeparableAgent_add_sepApprox`, `forwardNeighborhood_eq_of_pred_le`,
    `sepApprox_eq_of_pred_le`.
  - `\label{lem:SepApprox:QuadraticEstimate}`, `\label{def.D}`: `decayTruncMatrix`,
    `symmDecayTruncMatrix`, `eq_add_sepApprox_of_pred_le`,
    `abs_sub_sepApprox_le_symmDecayTruncMatrix`, `abs_sub_sepApprox_le_decayTruncMatrix`.

## Formalization Notes

1. **Missing `IsBlockZeroClosed Ω` in `\label{lem:SepApprox:QuadraticEstimate}`**
   (`separableApproximation.tex`, lines 114–165): the telescoping zeroing proof evaluates `V` and
   `g_j` along intermediate coordinate-zeroed states down to `0 ∈ Ω`, requiring
   `IsBlockZeroClosed Ω`. Counterexample:
   `exists_counterexample_quadraticEstimate_without_blockZeroClosed`. Sharp repairs:
   `abs_sub_sepApprox_le_symmDecayTruncMatrix` and `abs_sub_sepApprox_le_decayTruncMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2502_08559

open Filter Finset Function Matrix Set Topology
open scoped Matrix.Norms.L2Operator NNReal

namespace DecayingSensitivity

/-! ### 1. `d`-Separability -/

section DSeparable

/-- A function `F : EuclideanSpace ℝ (Fin N) → ℝ` is `d`-separable on `Ω` if on `Ω` it decomposes
as a finite sum of component functions each depending on at most `d` coordinates of `x`. -/
def IsDSeparable (d : ℕ) {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (F : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ (k : ℕ) (d_j : Fin k → ℕ) (_ : ∀ j : Fin k, d_j j ≤ d)
    (κ : ∀ j : Fin k, Fin (d_j j) → Fin N)
    (F_j : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d_j j)) → ℝ),
    ∀ x ∈ Ω, F x = ∑ j : Fin k, F_j j (WithLp.toLp 2 (fun i ↦ x.ofLp (κ j i)))

lemma isDSeparable_def (d : ℕ) {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDSeparable d Ω F =
      ∃ (k : ℕ) (d_j : Fin k → ℕ) (_ : ∀ j : Fin k, d_j j ≤ d)
        (κ : ∀ j : Fin k, Fin (d_j j) → Fin N)
        (F_j : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d_j j)) → ℝ),
        ∀ x ∈ Ω, F x = ∑ j : Fin k, F_j j (WithLp.toLp 2 (fun i ↦ x.ofLp (κ j i))) := rfl

@[grind =] theorem isDSeparable_iff {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsDSeparable d Ω F ↔
      ∃ (k : ℕ) (d_j : Fin k → ℕ) (_ : ∀ j : Fin k, d_j j ≤ d)
        (κ : ∀ j : Fin k, Fin (d_j j) → Fin N)
        (F_j : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d_j j)) → ℝ),
        ∀ x ∈ Ω, F x = ∑ j : Fin k, F_j j (WithLp.toLp 2 (fun i ↦ x.ofLp (κ j i))) := .rfl

/-- Multi-agent counterpart of `d`-separability on `AgentState n` via flattened coordinates. -/
def IsDSeparableAgent (d : ℕ) {s : ℕ} {n : Fin s → ℕ} (Ω : Set (AgentState n))
    (F : AgentState n → ℝ) : Prop :=
  ∃ (k : ℕ) (d_j : Fin k → ℕ) (_ : ∀ j : Fin k, d_j j ≤ d)
    (κ : ∀ j : Fin k, Fin (d_j j) → Fin (∑ i : Fin s, n i))
    (F_j : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d_j j)) → ℝ),
    ∀ x ∈ Ω, F x = ∑ j : Fin k, F_j j (WithLp.toLp 2 (fun r ↦ (agentStateFlatEquiv x).ofLp (κ j r)))

lemma isDSeparableAgent_def (d : ℕ) {s : ℕ} {n : Fin s → ℕ} (Ω : Set (AgentState n))
    (F : AgentState n → ℝ) :
    IsDSeparableAgent d Ω F =
      ∃ (k : ℕ) (d_j : Fin k → ℕ) (_ : ∀ j : Fin k, d_j j ≤ d)
        (κ : ∀ j : Fin k, Fin (d_j j) → Fin (∑ i : Fin s, n i))
        (F_j : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d_j j)) → ℝ),
        ∀ x ∈ Ω, F x =
          ∑ j : Fin k, F_j j (WithLp.toLp 2 (fun r ↦ (agentStateFlatEquiv x).ofLp (κ j r))) := rfl

@[grind =] theorem isDSeparableAgent_iff {d s : ℕ} {n : Fin s → ℕ} {Ω : Set (AgentState n)}
    {F : AgentState n → ℝ} :
    IsDSeparableAgent d Ω F ↔
      ∃ (k : ℕ) (d_j : Fin k → ℕ) (_ : ∀ j : Fin k, d_j j ≤ d)
        (κ : ∀ j : Fin k, Fin (d_j j) → Fin (∑ i : Fin s, n i))
        (F_j : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d_j j)) → ℝ),
        ∀ x ∈ Ω, F x =
          ∑ j : Fin k, F_j j (WithLp.toLp 2 (fun r ↦ (agentStateFlatEquiv x).ofLp (κ j r))) := .rfl

/-- Equivalence between `IsDSeparableAgent` on `AgentState n` and `IsDSeparable` on flattened
Euclidean space via `agentStateFlatEquiv`. -/
@[simp, grind =] theorem isDSeparableAgent_iff_flat {d s : ℕ} {n : Fin s → ℕ}
    {Ω : Set (AgentState n)} {F : AgentState n → ℝ} :
    IsDSeparableAgent d Ω F ↔
      IsDSeparable d (agentStateFlatEquiv '' Ω) (F ∘ agentStateFlatEquiv.symm) := by
  rw [isDSeparableAgent_iff, isDSeparable_iff]
  refine ⟨fun ⟨k, d_j, hd, κ, F_j, hF⟩ ↦ ⟨k, d_j, hd, κ, F_j, ?_⟩,
    fun ⟨k, d_j, hd, κ, F_j, hF⟩ ↦ ⟨k, d_j, hd, κ, F_j, ?_⟩⟩
  · rintro y ⟨x, hx, rfl⟩
    simpa using hF x hx
  · intro x hx
    simpa using hF (agentStateFlatEquiv x) ⟨x, hx, rfl⟩

/-- Monotonicity of `IsDSeparable` in the separability order `d`. -/
theorem IsDSeparable.mono_dim {d₁ d₂ N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hd : d₁ ≤ d₂) (h : IsDSeparable d₁ Ω F) :
    IsDSeparable d₂ Ω F := by
  obtain ⟨k, d_j, hdj, κ, F_j, hF⟩ := h
  exact ⟨k, d_j, fun j ↦ (hdj j).trans hd, κ, F_j, hF⟩

/-- Monotonicity of `IsDSeparable` under domain restriction `Ω' ⊆ Ω`. -/
theorem IsDSeparable.mono_set {d N : ℕ} {Ω' Ω : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hsub : Ω' ⊆ Ω) (h : IsDSeparable d Ω F) :
    IsDSeparable d Ω' F := by
  obtain ⟨k, d_j, hdj, κ, F_j, hF⟩ := h
  exact ⟨k, d_j, hdj, κ, F_j, fun x hx ↦ hF x (hsub hx)⟩

/-- Every constant function on `EuclideanSpace ℝ (Fin N)` is `d`-separable for every `d : ℕ`. -/
theorem isDSeparable_const (d : ℕ) {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ) :
    IsDSeparable d Ω (fun _ ↦ c) :=
  ⟨1, fun _ ↦ 0, fun _ ↦ Nat.zero_le d, fun _ i ↦ Fin.elim0 i, fun _ _ ↦ c, fun _ _ ↦ by simp⟩

/-- The zero function on `EuclideanSpace ℝ (Fin N)` is `d`-separable for every `d : ℕ`. -/
theorem isDSeparable_zero (d : ℕ) {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsDSeparable d Ω 0 := isDSeparable_const d Ω 0

/-- Closure of `IsDSeparable` under pointwise addition. -/
theorem IsDSeparable.add {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {F G : EuclideanSpace ℝ (Fin N) → ℝ} (hF : IsDSeparable d Ω F) (hG : IsDSeparable d Ω G) :
    IsDSeparable d Ω (fun x ↦ F x + G x) := by
  obtain ⟨k₁, d₁, hd₁, κ₁, F₁, hF₁⟩ := hF
  obtain ⟨k₂, d₂, hd₂, κ₂, F₂, hF₂⟩ := hG
  let e := finSumFinEquiv (m := k₁) (n := k₂)
  let dSum : Fin k₁ ⊕ Fin k₂ → ℕ := fun u ↦ Sum.casesOn u d₁ d₂
  refine ⟨k₁ + k₂, fun j ↦ dSum (e.symm j),
    fun j ↦ by
      dsimp only
      rcases e.symm j with j₁ | j₂
      · exact hd₁ j₁
      · exact hd₂ j₂,
    fun j ↦ Sum.casesOn (motive := fun u ↦ Fin (dSum u) → Fin N) (e.symm j) κ₁ κ₂,
    fun j ↦ Sum.casesOn (motive := fun u ↦ EuclideanSpace ℝ (Fin (dSum u)) → ℝ) (e.symm j) F₁ F₂,
    fun x hx ↦ ?_⟩
  dsimp only
  have hsum := Equiv.sum_comp e.symm (fun u : Fin k₁ ⊕ Fin k₂ ↦
    Sum.casesOn (motive := fun u ↦ EuclideanSpace ℝ (Fin (dSum u)) → ℝ) u F₁ F₂
      (WithLp.toLp 2 fun i ↦ x.ofLp
        (Sum.casesOn (motive := fun u ↦ Fin (dSum u) → Fin N) u κ₁ κ₂ i)))
  rw [hF₁ x hx, hF₂ x hx, hsum, Fintype.sum_sum_type]

/-- Closure of `IsDSeparable` under scalar multiplication. -/
theorem IsDSeparable.const_mul {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ) (hF : IsDSeparable d Ω F) :
    IsDSeparable d Ω (fun x ↦ c * F x) := by
  obtain ⟨k, d_j, hdj, κ, F_j, h⟩ := hF
  refine ⟨k, d_j, hdj, κ, fun j y ↦ c * F_j j y, fun x hx ↦ ?_⟩
  dsimp only
  rw [h x hx, Finset.mul_sum]

/-- Monotonicity of `IsDSeparableAgent` in `d`. -/
theorem IsDSeparableAgent.mono_dim {d₁ d₂ s : ℕ} {n : Fin s → ℕ} {Ω : Set (AgentState n)}
    {F : AgentState n → ℝ} (hd : d₁ ≤ d₂) (h : IsDSeparableAgent d₁ Ω F) :
    IsDSeparableAgent d₂ Ω F := by
  rw [isDSeparableAgent_iff_flat] at h ⊢; exact h.mono_dim hd

/-- Monotonicity of `IsDSeparableAgent` under domain restriction `Ω' ⊆ Ω`. -/
theorem IsDSeparableAgent.mono_set {d s : ℕ} {n : Fin s → ℕ} {Ω' Ω : Set (AgentState n)}
    {F : AgentState n → ℝ} (hsub : Ω' ⊆ Ω) (h : IsDSeparableAgent d Ω F) :
    IsDSeparableAgent d Ω' F := by
  rw [isDSeparableAgent_iff_flat] at h ⊢; exact h.mono_set (Set.image_mono hsub)

/-- Closure of `IsDSeparableAgent` under pointwise addition. -/
theorem IsDSeparableAgent.add {d s : ℕ} {n : Fin s → ℕ} {Ω : Set (AgentState n)}
    {F G : AgentState n → ℝ} (hF : IsDSeparableAgent d Ω F) (hG : IsDSeparableAgent d Ω G) :
    IsDSeparableAgent d Ω (fun x ↦ F x + G x) := by
  rw [isDSeparableAgent_iff_flat] at hF hG ⊢; exact hF.add hG

/-- Closure of `IsDSeparableAgent` under scalar multiplication. -/
theorem IsDSeparableAgent.const_mul {d s : ℕ} {n : Fin s → ℕ} {Ω : Set (AgentState n)}
    {F : AgentState n → ℝ} (c : ℝ) (hF : IsDSeparableAgent d Ω F) :
    IsDSeparableAgent d Ω (fun x ↦ c * F x) := by
  rw [isDSeparableAgent_iff_flat] at hF ⊢; exact hF.const_mul c

/-- Every `1`-separable function on `EuclideanSpace ℝ (Fin 2)` satisfies the vanishes-on-rectangles
alternating difference identity `(F(a₁, b₁) - F(a₁, b₀)) - (F(a₀, b₁) - F(a₀, b₀)) = 0`. -/
theorem IsDSeparable.alternating_rect_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsDSeparable 1 Ω F) {a₀ a₁ b₀ b₁ : ℝ}
    (h11 : WithLp.toLp 2 ![a₁, b₁] ∈ Ω) (h10 : WithLp.toLp 2 ![a₁, b₀] ∈ Ω)
    (h01 : WithLp.toLp 2 ![a₀, b₁] ∈ Ω) (h00 : WithLp.toLp 2 ![a₀, b₀] ∈ Ω) :
    (F (WithLp.toLp 2 ![a₁, b₁]) - F (WithLp.toLp 2 ![a₁, b₀])) -
      (F (WithLp.toLp 2 ![a₀, b₁]) - F (WithLp.toLp 2 ![a₀, b₀])) = 0 := by
  obtain ⟨k, d_j, hdj, κ, F_j, hsum⟩ := hF
  rw [hsum _ h11, hsum _ h10, hsum _ h01, hsum _ h00, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hdj1 : d_j j = 0 ∨ d_j j = 1 := by have := hdj j; omega
  rcases hdj1 with h0 | h1
  · have hconst : ∀ x y : EuclideanSpace ℝ (Fin 2),
        (WithLp.toLp 2 (fun i : Fin (d_j j) ↦ x.ofLp (κ j i))) =
          (WithLp.toLp 2 (fun i : Fin (d_j j) ↦ y.ofLp (κ j i))) := fun x y ↦ by
      ext i; exact Fin.elim0 (h0 ▸ i)
    rw [hconst (WithLp.toLp 2 ![a₁, b₁]) (WithLp.toLp 2 ![a₁, b₀]),
      hconst (WithLp.toLp 2 ![a₀, b₁]) (WithLp.toLp 2 ![a₀, b₀]), sub_self, sub_self, sub_self]
  · let i₀ : Fin (d_j j) := ⟨0, by omega⟩
    have hi_eq : ∀ i : Fin (d_j j), i = i₀ := fun i ↦ Fin.ext (by omega)
    have hκ : κ j i₀ = 0 ∨ κ j i₀ = 1 := by
      have hlt := (κ j i₀).isLt
      have hval : (κ j i₀).val = 0 ∨ (κ j i₀).val = 1 := by omega
      exact hval.imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h)
    rcases hκ with hc0 | hc1
    · have hrow1 : (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₁, b₁]).ofLp (κ j i))) =
          (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₁, b₀]).ofLp (κ j i))) := by
        ext i; dsimp only; rw [hi_eq i, hc0]; rfl
      have hrow0 : (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₀, b₁]).ofLp (κ j i))) =
          (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₀, b₀]).ofLp (κ j i))) := by
        ext i; dsimp only; rw [hi_eq i, hc0]; rfl
      rw [hrow1, hrow0, sub_self, sub_self, sub_self]
    · have hcol1 : (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₁, b₁]).ofLp (κ j i))) =
          (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₀, b₁]).ofLp (κ j i))) := by
        ext i; dsimp only; rw [hi_eq i, hc1]; rfl
      have hcol0 : (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₁, b₀]).ofLp (κ j i))) =
          (WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 ![a₀, b₀]).ofLp (κ j i))) := by
        ext i; dsimp only; rw [hi_eq i, hc1]; rfl
      rw [hcol1, hcol0]; ring

/-- Nontrivial positive witness for `IsDSeparable`: `x ↦ x₀ + x₁` on `ℝ²` is `1`-separable on
every subset `Ω`. -/
theorem isDSeparable_fin2_add (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsDSeparable 1 Ω (fun x ↦ x.ofLp 0 + x.ofLp 1) := by
  refine ⟨2, fun _ ↦ 1, fun _ ↦ le_rfl, fun j _ ↦ j, fun _ y ↦ y.ofLp 0, fun x _ ↦ ?_⟩
  rw [Fin.sum_univ_two]

/-- Nontrivial negative witness for `IsDSeparable`: `x ↦ x₀ * x₁` is not `1`-separable on
`[-1, 1]²` (nor on `Set.univ`). -/
theorem not_isDSeparable_one_fin2_mul :
    ¬ IsDSeparable 1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1}
        (fun x ↦ x.ofLp 0 * x.ofLp 1) := by
  intro h
  have hrect := h.alternating_rect_eq_zero (a₀ := 0) (a₁ := 1) (b₀ := 0) (b₁ := 1)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
  norm_num at hrect

/-- Nontrivial smooth negative witness for `IsDSeparable`: `x ↦ sin(x₀) * sin(x₁)` is not
`1`-separable on `[-1, 1]²`. -/
theorem not_isDSeparable_one_fin2_sin_mul :
    ¬ IsDSeparable 1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1}
        (fun x ↦ Real.sin (x.ofLp 0) * Real.sin (x.ofLp 1)) := by
  intro h
  have hrect := h.alternating_rect_eq_zero (a₀ := 0) (a₁ := 1) (b₀ := 0) (b₁ := 1)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sin_zero,
    mul_zero, zero_mul, sub_zero] at hrect
  nlinarith [mul_pos hsin1 hsin1]

end DSeparable

/-! ### 2. Forward Graph Neighborhoods and Separable Approximation `Ψ_l` -/

section ForwardNeighborhood

/-- Forward `l`-neighborhood `{i ∈ {1, …, s} | j ≤ i ∧ edist_G(i, j) ≤ l}` of agent `j`. -/
noncomputable def forwardNeighborhood {s : ℕ} (G : Digraph (Fin s)) (l : ℕ) (j : Fin s) :
    Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun i ↦ j ≤ i ∧ G.edist i j ≤ (l : ℕ∞))

lemma forwardNeighborhood_def {s : ℕ} (G : Digraph (Fin s)) (l : ℕ) (j : Fin s)
    [DecidablePred fun i : Fin s ↦ j ≤ i ∧ G.edist i j ≤ (l : ℕ∞)] :
    forwardNeighborhood G l j = Finset.univ.filter (fun i ↦ j ≤ i ∧ G.edist i j ≤ (l : ℕ∞)) := by
  classical
  unfold forwardNeighborhood
  congr!

@[simp, grind =] theorem mem_forwardNeighborhood_iff {s : ℕ} {G : Digraph (Fin s)} {l : ℕ}
    {j i : Fin s} :
    i ∈ forwardNeighborhood G l j ↔ j ≤ i ∧ G.edist i j ≤ (l : ℕ∞) := by
  classical
  rw [forwardNeighborhood_def, Finset.mem_filter]
  simp

/-- Every agent `j` belongs to its own forward `l`-neighborhood. -/
theorem self_mem_forwardNeighborhood {s : ℕ} (G : Digraph (Fin s)) (l : ℕ)
    (j : Fin s) : j ∈ forwardNeighborhood G l j := by simp

/-- Every forward neighborhood is monotonic in the radius `l`. -/
theorem forwardNeighborhood_mono {s : ℕ} (G : Digraph (Fin s)) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    (j : Fin s) : forwardNeighborhood G l₁ j ⊆ forwardNeighborhood G l₂ j := fun _ hi ↦ by
  rw [mem_forwardNeighborhood_iff] at hi ⊢
  exact ⟨hi.1, hi.2.trans (Nat.cast_le.mpr hl)⟩

/-- At radius `l = 0`, `forwardNeighborhood G 0 j` is the singleton `{j}`. -/
@[simp, grind =] theorem forwardNeighborhood_zero {s : ℕ} (G : Digraph (Fin s)) (j : Fin s) :
    forwardNeighborhood G 0 j = {j} := by
  ext i
  simp only [mem_forwardNeighborhood_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    Digraph.edist_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨le_rfl, rfl⟩⟩

/-- Every finite shortest-path distance in `Digraph (Fin s)` is at most `s - 1`. -/
theorem edist_le_pred_of_ne_top {s : ℕ} (G : Digraph (Fin s)) {u v : Fin s}
    (h : G.edist u v ≠ ⊤) : G.edist u v ≤ ((s - 1 : ℕ) : ℕ∞) := by
  lift G.edist u v to ℕ using h with m hm
  obtain ⟨p, hp, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hm.symm
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length (Fin s) ⟨G.AdjHom⟩ u v p
  have hcard : p.vertices.length ≤ Fintype.card (Fin s) := hnodup.length_le_card
  rw [hvlen, hlen, Fintype.card_fin] at hcard
  exact Nat.cast_le.mpr (by omega)

/-- Forward `l`-neighborhoods stabilize once `l ≥ s - 1`. -/
theorem forwardNeighborhood_eq_of_pred_le {s : ℕ} (G : Digraph (Fin s)) {l : ℕ}
    (hl : s - 1 ≤ l) (j : Fin s) :
    forwardNeighborhood G l j = forwardNeighborhood G (s - 1) j := by
  refine Subset.antisymm (fun i hi ↦ ?_) (forwardNeighborhood_mono G hl j)
  rw [mem_forwardNeighborhood_iff] at hi ⊢
  exact ⟨hi.1, edist_le_pred_of_ne_top G (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hi.2)⟩

/-- Combined Euclidean dimension `d_{j, l} = ∑_{i ∈ forwardNeighborhood G l j} n_i` of the forward
`l`-neighborhood of agent `j`. -/
noncomputable def neighborhoodDim {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : ℕ := ∑ i ∈ forwardNeighborhood G l j, n i

lemma neighborhoodDim_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s) :
    neighborhoodDim G n l j = ∑ i ∈ forwardNeighborhood G l j, n i := rfl

/-- Maximum neighborhood dimension `d = max_j d_{j, l}` across all subsystems (`0` when `s = 0`). -/
noncomputable def maxNeighborhoodDim {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) : ℕ :=
  Finset.univ.sup (neighborhoodDim G n l)

lemma maxNeighborhoodDim_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) :
    maxNeighborhoodDim G n l = Finset.univ.sup (neighborhoodDim G n l) := rfl

/-- Every subsystem neighborhood dimension is at most `maxNeighborhoodDim G n l`. -/
theorem neighborhoodDim_le_maxNeighborhoodDim {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l : ℕ) (j : Fin s) : neighborhoodDim G n l j ≤ maxNeighborhoodDim G n l :=
  Finset.le_sup (f := neighborhoodDim G n l) (Finset.mem_univ j)

/-- Monotonicity of `neighborhoodDim` in the radius `l`. -/
theorem neighborhoodDim_mono {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (j : Fin s) : neighborhoodDim G n l₁ j ≤ neighborhoodDim G n l₂ j :=
  Finset.sum_le_sum_of_subset (forwardNeighborhood_mono G hl j)

/-- Monotonicity of `maxNeighborhoodDim` in the radius `l`. -/
theorem maxNeighborhoodDim_mono {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) : maxNeighborhoodDim G n l₁ ≤ maxNeighborhoodDim G n l₂ :=
  Finset.sup_mono_fun fun j _ ↦ neighborhoodDim_mono G n hl j

/-- Stabilization of `neighborhoodDim` for `l ≥ s - 1`. -/
theorem neighborhoodDim_eq_of_pred_le {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) {l : ℕ}
    (hl : s - 1 ≤ l) (j : Fin s) : neighborhoodDim G n l j = neighborhoodDim G n (s - 1) j := by
  rw [neighborhoodDim_def, neighborhoodDim_def, forwardNeighborhood_eq_of_pred_le G hl j]

/-- Stabilization of `maxNeighborhoodDim` for `l ≥ s - 1`. -/
theorem maxNeighborhoodDim_eq_of_pred_le {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) {l : ℕ}
    (hl : s - 1 ≤ l) : maxNeighborhoodDim G n l = maxNeighborhoodDim G n (s - 1) := by
  rw [maxNeighborhoodDim_def, maxNeighborhoodDim_def]
  exact Finset.sup_congr rfl fun j _ ↦ neighborhoodDim_eq_of_pred_le G n hl j

/-- Flattened coordinate index subset corresponding to subsystems in `forwardNeighborhood G l j`. -/
noncomputable def localCoordFinset {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : Finset (Fin (∑ i : Fin s, n i)) :=
  Finset.univ.filter fun k ↦ (finSigmaFinEquiv.symm k).1 ∈ forwardNeighborhood G l j

lemma localCoordFinset_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s) :
    localCoordFinset G n l j =
      Finset.univ.filter fun k ↦ (finSigmaFinEquiv.symm k).1 ∈ forwardNeighborhood G l j := rfl

@[simp, grind =] theorem mem_localCoordFinset_iff {s : ℕ} {G : Digraph (Fin s)} {n : Fin s → ℕ}
    {l : ℕ} {j : Fin s} {k : Fin (∑ i : Fin s, n i)} :
    k ∈ localCoordFinset G n l j ↔ (finSigmaFinEquiv.symm k).1 ∈ forwardNeighborhood G l j := by
  simp [localCoordFinset_def]

/-- The cardinality of `localCoordFinset G n l j` equals `neighborhoodDim G n l j`. -/
theorem card_localCoordFinset {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : (localCoordFinset G n l j).card = neighborhoodDim G n l j := by
  rw [localCoordFinset_def, neighborhoodDim_def]
  have heq : (Finset.univ.filter fun k : Fin (∑ i : Fin s, n i) ↦
        (finSigmaFinEquiv.symm k).1 ∈ forwardNeighborhood G l j).card =
      (Finset.univ.filter fun p : Σ i : Fin s, Fin (n i) ↦
        p.1 ∈ forwardNeighborhood G l j).card :=
    Finset.card_bij (fun k _ ↦ finSigmaFinEquiv.symm k)
      (fun k hk ↦ by simpa using hk)
      (fun _ _ _ _ h ↦ finSigmaFinEquiv.symm.injective h)
      (fun p hp ↦ ⟨finSigmaFinEquiv p, by simpa using hp, by simp⟩)
  rw [heq]
  have hsigma : (Finset.univ.filter fun p : Σ i : Fin s, Fin (n i) ↦
        p.1 ∈ forwardNeighborhood G l j) =
      (forwardNeighborhood G l j).sigma fun i ↦ (Finset.univ : Finset (Fin (n i))) := by
    ext ⟨i, r⟩; simp
  rw [hsigma, Finset.card_sigma]
  simp

/-- Canonical order-preserving coordinate index embedding of `Fin (neighborhoodDim G n l j)` into
the flattened ambient coordinate index type `Fin (∑ i, n i)`. -/
noncomputable def localCoordEmb {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : Fin (neighborhoodDim G n l j) ↪ Fin (∑ i : Fin s, n i) :=
  ((localCoordFinset G n l j).orderEmbOfFin (card_localCoordFinset G n l j)).toEmbedding

lemma localCoordEmb_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s) :
    localCoordEmb G n l j =
      ((localCoordFinset G n l j).orderEmbOfFin (card_localCoordFinset G n l j)).toEmbedding := rfl

/-- Exact range of `localCoordEmb`: flattened coordinate indices belonging to subsystems in
`forwardNeighborhood G l j`. -/
theorem range_localCoordEmb {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s) :
    Set.range (localCoordEmb G n l j) =
      {k : Fin (∑ i : Fin s, n i) | (finSigmaFinEquiv.symm k).1 ∈ forwardNeighborhood G l j} := by
  rw [localCoordEmb_def, RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
  ext k
  exact mem_localCoordFinset_iff

private lemma sum_localCoordEmb_sq_le {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) (x : AgentState n) :
    (∑ r : Fin (neighborhoodDim G n l j),
        ((agentStateFlatEquiv x).ofLp (localCoordEmb G n l j r)) ^ 2) ≤
      ∑ k : Fin (∑ i : Fin s, n i), ((agentStateFlatEquiv x).ofLp k) ^ 2 := by
  rw [← Finset.sum_map Finset.univ (localCoordEmb G n l j)
    (fun k ↦ ((agentStateFlatEquiv x).ofLp k) ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Continuous linear projection `z_{j, l}` extracting the local state in `ℝ^{d_{j, l}}` of
subsystems in `forwardNeighborhood G l j`. -/
noncomputable def localStateProj {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : AgentState n →L[ℝ] EuclideanSpace ℝ (Fin (neighborhoodDim G n l j)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        WithLp.toLp 2 (fun r ↦ (agentStateFlatEquiv x).ofLp (localCoordEmb G n l j r))
      map_add' := fun x y ↦ by ext r; simp
      map_smul' := fun c x ↦ by ext r; simp }
    1 (fun x ↦ by
      dsimp only
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        ← agentStateFlatEquiv.norm_map x, EuclideanSpace.real_norm_sq_eq]
      exact sum_localCoordEmb_sq_le G n l j x)

lemma localStateProj_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s)
    (x : AgentState n) :
    localStateProj G n l j x =
      WithLp.toLp 2 (fun r ↦ (agentStateFlatEquiv x).ofLp (localCoordEmb G n l j r)) := rfl

@[simp, grind =] theorem localStateProj_apply {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l : ℕ) (j : Fin s) (x : AgentState n) (r : Fin (neighborhoodDim G n l j)) :
    (localStateProj G n l j x).ofLp r =
      (agentStateFlatEquiv x).ofLp (localCoordEmb G n l j r) := rfl

/-- `localStateProj G n l j` is norm-nonexpansive. -/
theorem norm_localStateProj_apply_le {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) (x : AgentState n) : ‖localStateProj G n l j x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    ← agentStateFlatEquiv.norm_map x, EuclideanSpace.real_norm_sq_eq]
  exact sum_localCoordEmb_sq_le G n l j x

/-- Operator norm bound `‖localStateProj G n l j‖ ≤ 1`. -/
theorem opNorm_localStateProj_le {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : ‖localStateProj G n l j‖ ≤ 1 :=
  (localStateProj G n l j).opNorm_le_bound zero_le_one fun x ↦ by
    simpa using norm_localStateProj_apply_le G n l j x

/-- Linear isometric zero-padding lift `x_{j, l}` embedding a local neighborhood vector
`z ∈ ℝ^{d_{j, l}}` into `AgentState n` by setting coordinates outside `forwardNeighborhood G l j`
to `0`. -/
noncomputable def localStateLift {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j)) →ₗᵢ[ℝ] AgentState n :=
  { toFun := fun z ↦
      agentStateFlatEquiv.symm
        (WithLp.toLp 2 (Function.extend (localCoordEmb G n l j) z.ofLp 0))
    map_add' := fun z₁ z₂ ↦ by
      apply agentStateFlatEquiv.injective
      ext k
      simp only [map_add, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_add,
        WithLp.ofLp_toLp, Pi.add_apply]
      by_cases hk : ∃ r, localCoordEmb G n l j r = k
      · obtain ⟨r, rfl⟩ := hk
        simp [(localCoordEmb G n l j).injective.extend_apply]
      · simp [Function.extend_apply' _ _ _ hk]
    map_smul' := fun c z ↦ by
      apply agentStateFlatEquiv.injective
      ext k
      simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply,
        WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
      by_cases hk : ∃ r, localCoordEmb G n l j r = k
      · obtain ⟨r, rfl⟩ := hk
        simp [(localCoordEmb G n l j).injective.extend_apply]
      · simp [Function.extend_apply' _ _ _ hk]
    norm_map' := fun z ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [agentStateFlatEquiv.symm.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hsub : (Finset.univ.map (localCoordEmb G n l j)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [(localCoordEmb G n l j).injective.extend_apply]
      · intro k _ hk
        have hnot : ¬ ∃ r, localCoordEmb G n l j r = k := by simpa using hk
        simp [Function.extend_apply' _ _ _ hnot] }

lemma localStateLift_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s)
    (z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))) :
    localStateLift G n l j z =
      agentStateFlatEquiv.symm
        (WithLp.toLp 2 (Function.extend (localCoordEmb G n l j) z.ofLp 0)) := rfl

@[simp, grind =] theorem localStateProj_localStateLift {s : ℕ} (G : Digraph (Fin s))
    (n : Fin s → ℕ) (l : ℕ) (j : Fin s)
    (z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))) :
    localStateProj G n l j (localStateLift G n l j z) = z := by
  ext r
  simp [localStateLift_def, (localCoordEmb G n l j).injective.extend_apply]

@[simp, grind =] theorem localStateLift_localStateProj {s : ℕ} (G : Digraph (Fin s))
    (n : Fin s → ℕ) (l : ℕ) (j : Fin s) (x : AgentState n) :
    localStateLift G n l j (localStateProj G n l j x) =
      subsetZero (forwardNeighborhood G l j) x := by
  ext i c
  let k := finSigmaFinEquiv ⟨i, c⟩
  have hmem : (∃ r, localCoordEmb G n l j r = k) ↔ i ∈ forwardNeighborhood G l j := by
    change k ∈ Set.range (localCoordEmb G n l j) ↔ i ∈ forwardNeighborhood G l j
    rw [range_localCoordEmb]
    simp [k]
  rw [localStateLift_def, agentStateFlatEquiv_symm_apply]
  change Function.extend (localCoordEmb G n l j) (localStateProj G n l j x).ofLp 0 k =
    (subsetZero (forwardNeighborhood G l j) x i).ofLp c
  by_cases hi : i ∈ forwardNeighborhood G l j
  · obtain ⟨r, hr⟩ := hmem.mpr hi
    rw [subsetZero_apply_of_mem hi, ← hr, (localCoordEmb G n l j).injective.extend_apply,
      localStateProj_apply, hr, agentStateFlatEquiv_apply_finSigmaFinEquiv]
  · have hnot : ¬ ∃ r, localCoordEmb G n l j r = k := fun h ↦ hi (hmem.mp h)
    rw [subsetZero_apply_of_notMem hi, Function.extend_apply' _ _ _ hnot]
    rfl

/-- Projecting a state `x ∈ agentCube n R` stays in `[-R, R]^{d_{j, l}}`. -/
theorem localStateProj_mem_Icc_of_mem_agentCube {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l : ℕ) (j : Fin s) {R : ℝ} {x : AgentState n} (hx : x ∈ agentCube n R)
    (r : Fin (neighborhoodDim G n l j)) :
    (localStateProj G n l j x).ofLp r ∈ Set.Icc (-R) R := by
  obtain ⟨⟨i, c⟩, heq⟩ := finSigmaFinEquiv.surjective (localCoordEmb G n l j r)
  rw [localStateProj_apply, ← heq, agentStateFlatEquiv_apply_finSigmaFinEquiv]
  exact hx i c

/-- Lifting a local vector `z ∈ [-R, R]^{d_{j, l}}` (`0 ≤ R`) lands in `agentCube n R`. -/
theorem localStateLift_mem_agentCube {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ)
    (j : Fin s) {R : ℝ} (hR : 0 ≤ R) {z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))}
    (hz : ∀ r, z.ofLp r ∈ Set.Icc (-R) R) :
    localStateLift G n l j z ∈ agentCube n R := by
  intro i c
  rw [localStateLift_def, agentStateFlatEquiv_symm_apply, WithLp.ofLp_toLp]
  by_cases hk : ∃ r, localCoordEmb G n l j r = finSigmaFinEquiv ⟨i, c⟩
  · obtain ⟨r, hr⟩ := hk
    rw [← hr, (localCoordEmb G n l j).injective.extend_apply]
    exact hz r
  · rw [Function.extend_apply' _ _ _ hk]
    exact ⟨neg_nonpos.mpr hR, hR⟩

/-- Local separable component `Ψ_l^j(z) = V(x_{j, l}) - V(Λ_j x_{j, l})`. -/
noncomputable def sepComponent {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (j : Fin s)
    (z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))) : ℝ :=
  V (localStateLift G n l j z) - V (blockZero j (localStateLift G n l j z))

lemma sepComponent_def {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s)) (V : AgentState n → ℝ)
    (l : ℕ) (j : Fin s) (z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))) :
    sepComponent G V l j z =
      V (localStateLift G n l j z) - V (blockZero j (localStateLift G n l j z)) := rfl

/-- Representation of `sepComponent` via `influenceMap`. -/
theorem sepComponent_eq_influenceMap {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (j : Fin s)
    (z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))) :
    sepComponent G V l j z = influenceMap V j (localStateLift G n l j z) :=
  (influenceMap_def V j _).symm

/-- Evaluating `sepComponent` on `localStateProj G n l j x` equals `influenceMap V j` on
`subsetZero (forwardNeighborhood G l j) x`. -/
@[simp, grind =] theorem sepComponent_localStateProj {s : ℕ} {n : Fin s → ℕ}
    (G : Digraph (Fin s)) (V : AgentState n → ℝ) (l : ℕ) (j : Fin s) (x : AgentState n) :
    sepComponent G V l j (localStateProj G n l j x) =
      influenceMap V j (subsetZero (forwardNeighborhood G l j) x) := by
  rw [sepComponent_eq_influenceMap, localStateLift_localStateProj]

@[simp, grind =] theorem sepComponent_zero {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (j : Fin s) : sepComponent G V l j 0 = 0 := by
  simp [sepComponent_eq_influenceMap]

/-- Separable approximation sum `Ψ_l(x) = ∑_{j=1}^s Ψ_l^j(z_{j, l})`. -/
noncomputable def sepApprox {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (x : AgentState n) : ℝ :=
  ∑ j : Fin s, sepComponent G V l j (localStateProj G n l j x)

lemma sepApprox_def {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s)) (V : AgentState n → ℝ)
    (l : ℕ) (x : AgentState n) :
    sepApprox G V l x = ∑ j : Fin s, sepComponent G V l j (localStateProj G n l j x) := rfl

/-- Subset-zeroing formula for `sepApprox`:
`Ψ_l(x) = ∑_j g_j(subsetZero (forwardNeighborhood G l j) x)`. -/
theorem sepApprox_eq_sum_influenceMap {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (x : AgentState n) :
    sepApprox G V l x =
      ∑ j : Fin s, influenceMap V j (subsetZero (forwardNeighborhood G l j) x) := by
  simp [sepApprox_def]

@[simp, grind =] theorem sepApprox_zero_state {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) : sepApprox G V l 0 = 0 := by
  simp [sepApprox_eq_sum_influenceMap]

/-- **Separability of `V 0 + Ψ_l`**: `x ↦ V 0 + sepApprox G V l x` is
`(maxNeighborhoodDim G n l)`-separable on every subset `Ω ⊆ AgentState n`. -/
theorem isDSeparableAgent_add_sepApprox {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (Ω : Set (AgentState n)) :
    IsDSeparableAgent (maxNeighborhoodDim G n l) Ω (fun x ↦ V 0 + sepApprox G V l x) := by
  let e := finSumFinEquiv (m := 1) (n := s)
  let dSum : Fin 1 ⊕ Fin s → ℕ := fun u ↦ Sum.casesOn u (fun _ ↦ 0) (neighborhoodDim G n l)
  refine ⟨1 + s, fun j ↦ dSum (e.symm j),
    fun j ↦ by
      dsimp only
      rcases e.symm j with _ | j₂
      · exact Nat.zero_le _
      · exact neighborhoodDim_le_maxNeighborhoodDim G n l j₂,
    fun j ↦ Sum.casesOn (motive := fun u ↦ Fin (dSum u) → Fin (∑ i : Fin s, n i)) (e.symm j)
      (fun _ r ↦ Fin.elim0 r) (fun j₂ ↦ ⇑(localCoordEmb G n l j₂)),
    fun j ↦ Sum.casesOn (motive := fun u ↦ EuclideanSpace ℝ (Fin (dSum u)) → ℝ) (e.symm j)
      (fun _ _ ↦ V 0) (fun j₂ ↦ sepComponent G V l j₂),
    fun x _ ↦ ?_⟩
  dsimp only
  have hsum := Equiv.sum_comp e.symm (fun u : Fin 1 ⊕ Fin s ↦
    Sum.casesOn (motive := fun u ↦ EuclideanSpace ℝ (Fin (dSum u)) → ℝ) u
      (fun _ _ ↦ V 0) (fun j₂ ↦ sepComponent G V l j₂)
      (WithLp.toLp 2 fun r ↦ (agentStateFlatEquiv x).ofLp
        (Sum.casesOn (motive := fun u ↦ Fin (dSum u) → Fin (∑ i : Fin s, n i)) u
          (fun _ r ↦ Fin.elim0 r) (fun j₂ ↦ ⇑(localCoordEmb G n l j₂)) r)))
  rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_one, sepApprox_def]
  rfl

/-- **Stabilization of `Ψ_l` at `l ≥ s - 1`**: for all `l ≥ s - 1`,
`sepApprox G V l x = sepApprox G V (s - 1) x`. -/
theorem sepApprox_eq_of_pred_le {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (V : AgentState n → ℝ) {l : ℕ} (hl : s - 1 ≤ l) (x : AgentState n) :
    sepApprox G V l x = sepApprox G V (s - 1) x := by
  simp only [sepApprox_eq_sum_influenceMap, forwardNeighborhood_eq_of_pred_le G hl]

end ForwardNeighborhood

/-! ### 3. Quadratic Error Estimate -/

section QuadraticEstimate

/-- Paper's decay truncation matrix `D_l ∈ ℝ^{s × s}`: `γ(edist_G(i, j))` when
`edist_G(i, j) > l`, and `0` otherwise. -/
noncomputable def decayTruncMatrix {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ) (l : ℕ) :
    Matrix (Fin s) (Fin s) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if (l : ℕ∞) < G.edist i j then evalClassLENat γ (G.edist i j) else 0

lemma decayTruncMatrix_def {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ) (l : ℕ)
    [DecidableRel fun i j : Fin s ↦ (l : ℕ∞) < G.edist i j] :
    decayTruncMatrix G γ l =
      Matrix.of fun i j ↦ if (l : ℕ∞) < G.edist i j then evalClassLENat γ (G.edist i j) else 0 := by
  classical
  unfold decayTruncMatrix
  congr!

theorem decayTruncMatrix_apply_of_lt {s : ℕ} {G : Digraph (Fin s)} {γ : ℝ → ℝ} {l : ℕ}
    {i j : Fin s} (h : (l : ℕ∞) < G.edist i j) :
    decayTruncMatrix G γ l i j = evalClassLENat γ (G.edist i j) := by
  classical
  rw [decayTruncMatrix_def]
  simp [h]

theorem decayTruncMatrix_apply_of_le {s : ℕ} {G : Digraph (Fin s)} {γ : ℝ → ℝ} {l : ℕ}
    {i j : Fin s} (h : G.edist i j ≤ (l : ℕ∞)) :
    decayTruncMatrix G γ l i j = 0 := by
  classical
  rw [decayTruncMatrix_def]
  simp [not_lt.mpr h]

@[simp, grind =] theorem decayTruncMatrix_diag {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ) (l : ℕ)
    (i : Fin s) : decayTruncMatrix G γ l i i = 0 :=
  decayTruncMatrix_apply_of_le (by simp)

/-- For `l ≥ s - 1`, `decayTruncMatrix G γ l` vanishes identically. -/
theorem decayTruncMatrix_eq_zero_of_pred_le {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ) {l : ℕ}
    (hl : s - 1 ≤ l) : decayTruncMatrix G γ l = 0 := by
  ext i j
  by_cases htop : G.edist i j = ⊤
  · classical
    rw [decayTruncMatrix_def]
    simp [htop]
  · exact decayTruncMatrix_apply_of_le ((edist_le_pred_of_ne_top G htop).trans (Nat.cast_le.mpr hl))

/-- Sharper symmetrized decay truncation matrix: `min(γ(edist_G(i, j)), γ(edist_G(j, i)))` when
`edist_G(i, j) > l`, and `0` otherwise. -/
noncomputable def symmDecayTruncMatrix {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ) (l : ℕ) :
    Matrix (Fin s) (Fin s) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if (l : ℕ∞) < G.edist i j then
      min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i))
    else 0

lemma symmDecayTruncMatrix_def {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ) (l : ℕ)
    [DecidableRel fun i j : Fin s ↦ (l : ℕ∞) < G.edist i j] :
    symmDecayTruncMatrix G γ l =
      Matrix.of fun i j ↦
        if (l : ℕ∞) < G.edist i j then
          min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i))
        else 0 := by
  classical
  unfold symmDecayTruncMatrix
  congr!

theorem symmDecayTruncMatrix_apply_of_lt {s : ℕ} {G : Digraph (Fin s)} {γ : ℝ → ℝ} {l : ℕ}
    {i j : Fin s} (h : (l : ℕ∞) < G.edist i j) :
    symmDecayTruncMatrix G γ l i j =
      min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i)) := by
  classical
  rw [symmDecayTruncMatrix_def]
  simp [h]

theorem symmDecayTruncMatrix_apply_of_le {s : ℕ} {G : Digraph (Fin s)} {γ : ℝ → ℝ} {l : ℕ}
    {i j : Fin s} (h : G.edist i j ≤ (l : ℕ∞)) :
    symmDecayTruncMatrix G γ l i j = 0 := by
  classical
  rw [symmDecayTruncMatrix_def]
  simp [not_lt.mpr h]

@[simp, grind =] theorem symmDecayTruncMatrix_diag {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ)
    (l : ℕ) (i : Fin s) : symmDecayTruncMatrix G γ l i i = 0 :=
  symmDecayTruncMatrix_apply_of_le (by simp)

/-- On a symmetric digraph (`G.IsSymmetric`), `symmDecayTruncMatrix` coincides with
`decayTruncMatrix`. -/
theorem symmDecayTruncMatrix_eq_decayTruncMatrix_of_isSymmetric {s : ℕ} {G : Digraph (Fin s)}
    (hG : G.IsSymmetric) (γ : ℝ → ℝ) (l : ℕ) :
    symmDecayTruncMatrix G γ l = decayTruncMatrix G γ l := by
  classical
  ext i j
  have hed : G.edist j i = G.edist i j := by
    rw [← G.edist_reverse i j, Digraph.isSymmetric_iff_reverse_eq.mp hG]
  rw [symmDecayTruncMatrix_def, decayTruncMatrix_def]
  simp [hed]

/-- For `l ≥ s - 1`, `symmDecayTruncMatrix G γ l` vanishes identically (`γ ∈ ℒ`). -/
theorem symmDecayTruncMatrix_eq_zero_of_pred_le {s : ℕ} (G : Digraph (Fin s)) {γ : ℝ → ℝ}
    (hγ : IsClassL γ) {l : ℕ} (hl : s - 1 ≤ l) : symmDecayTruncMatrix G γ l = 0 := by
  ext i j
  by_cases htop : G.edist i j = ⊤
  · classical
    rw [symmDecayTruncMatrix_def]
    simp [htop, hγ.evalClassLENat_nonneg _]
  · exact symmDecayTruncMatrix_apply_of_le
      ((edist_le_pred_of_ne_top G htop).trans (Nat.cast_le.mpr hl))

/-- For `γ ∈ ℒ`, every entry of `decayTruncMatrix G γ l` is nonnegative. -/
theorem IsClassL.decayTruncMatrix_nonneg {s : ℕ} {γ : ℝ → ℝ} (hγ : IsClassL γ)
    (G : Digraph (Fin s)) (l : ℕ) (i j : Fin s) : 0 ≤ decayTruncMatrix G γ l i j := by
  by_cases h : (l : ℕ∞) < G.edist i j
  · rw [decayTruncMatrix_apply_of_lt h]
    exact hγ.evalClassLENat_nonneg _
  · rw [decayTruncMatrix_apply_of_le (not_lt.mp h)]

/-- For `γ ∈ ℒ`, every entry of `symmDecayTruncMatrix G γ l` is nonnegative. -/
theorem IsClassL.symmDecayTruncMatrix_nonneg {s : ℕ} {γ : ℝ → ℝ} (hγ : IsClassL γ)
    (G : Digraph (Fin s)) (l : ℕ) (i j : Fin s) : 0 ≤ symmDecayTruncMatrix G γ l i j := by
  by_cases h : (l : ℕ∞) < G.edist i j
  · rw [symmDecayTruncMatrix_apply_of_lt h]
    exact le_min (hγ.evalClassLENat_nonneg _) (hγ.evalClassLENat_nonneg _)
  · rw [symmDecayTruncMatrix_apply_of_le (not_lt.mp h)]

/-- Entrywise dominance `symmDecayTruncMatrix G γ l i j ≤ decayTruncMatrix G γ l i j`. -/
theorem symmDecayTruncMatrix_le_decayTruncMatrix {s : ℕ} (G : Digraph (Fin s)) (γ : ℝ → ℝ)
    (l : ℕ) (i j : Fin s) : symmDecayTruncMatrix G γ l i j ≤ decayTruncMatrix G γ l i j := by
  by_cases h : (l : ℕ∞) < G.edist i j
  · rw [symmDecayTruncMatrix_apply_of_lt h, decayTruncMatrix_apply_of_lt h]
    exact min_le_left _ _
  · rw [symmDecayTruncMatrix_apply_of_le (not_lt.mp h), decayTruncMatrix_apply_of_le (not_lt.mp h)]

private lemma suffixSet_insert_erase {s : ℕ} (j : Fin s) :
    (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)).erase j =
      Finset.univ.filter (fun i : Fin s ↦ j < i) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne.symm, fun hlt ↦ ⟨hlt.ne', hlt.le⟩⟩

/-- Exact telescoping decomposition across subsystems ordered by `Fin s`:
`V x - V 0 = ∑ j : Fin s, influenceMap V j (subsetZero {i | j ≤ i} x)`. -/
theorem sub_apply_zero_eq_sum_influenceMap_suffix {s : ℕ} {n : Fin s → ℕ}
    (V : AgentState n → ℝ) (x : AgentState n) :
    V x - V 0 =
      ∑ j : Fin s,
        influenceMap V j (subsetZero (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)) x) := by
  let S : ℕ → Finset (Fin s) := fun k ↦ Finset.univ.filter (fun i : Fin s ↦ k ≤ i.val)
  have hS0 : S 0 = Finset.univ := by ext i; simp [S]
  have hSs : S s = ∅ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact not_le_of_gt i.isLt
  have hstep : ∀ j : Fin s,
      influenceMap V j (subsetZero (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)) x) =
        V (subsetZero (S j.val) x) - V (subsetZero (S (j.val + 1)) x) := fun j ↦ by
    rw [influenceMap_def, blockZero_subsetZero, suffixSet_insert_erase]
    have h1 : Finset.univ.filter (fun i : Fin s ↦ j ≤ i) = S j.val := rfl
    have h2 : Finset.univ.filter (fun i : Fin s ↦ j < i) = S (j.val + 1) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Nat.succ_le_iff]
    rw [h1, h2]
  simp_rw [hstep]
  have htel : ∀ m : ℕ, m ≤ s →
      (∑ j : Fin m, (V (subsetZero (S j.val) x) - V (subsetZero (S (j.val + 1)) x))) =
        V (subsetZero (S 0) x) - V (subsetZero (S m) x) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have h := htel s le_rfl
  rw [hS0, subsetZero_univ, hSs, subsetZero_empty] at h
  exact h.symm

private lemma abs_influenceMap_subsetZero_diff_le {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (hV : HasDecayingSensitivity G Ω γ V) (hΩ : IsBlockZeroClosed Ω) {x : AgentState n}
    (hx : x ∈ Ω) (j : Fin s) {A B : Finset (Fin s)} (hAB : A ⊆ B) (hjA : j ∈ A) :
    |influenceMap V j (subsetZero B x) - influenceMap V j (subsetZero A x)| ≤
      ∑ i ∈ B \ A,
        min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i)) * ‖x i‖ * ‖x j‖ := by
  classical
  have hmain : ∀ D : Finset (Fin s), Disjoint A D →
      |influenceMap V j (subsetZero (A ∪ D) x) - influenceMap V j (subsetZero A x)| ≤
        ∑ i ∈ D, min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i)) *
          ‖x i‖ * ‖x j‖ := by
    intro D
    induction D using Finset.induction with
    | empty => intro _; simp
    | insert i W hiW ih =>
      intro hdisj
      have hdisjW : Disjoint A W := Disjoint.mono_right (Finset.subset_insert i W) hdisj
      have hiA : i ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self i W)
      have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
      have hins : A ∪ insert i W = insert i (A ∪ W) := Finset.union_insert i A W
      have herase : (insert i (A ∪ W)).erase i = A ∪ W :=
        Finset.erase_insert (by simp [hiA, hiW])
      have hmem : subsetZero (insert i (A ∪ W)) x ∈ Ω := hΩ.subsetZero_mem hx _
      have hstep := abs_influenceMap_sub_blockZero_le_min hV hΩ hij hmem
      have hxj : subsetZero (insert i (A ∪ W)) x j = x j :=
        subsetZero_apply_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left W hjA)) x
      have hxi : subsetZero (insert i (A ∪ W)) x i = x i :=
        subsetZero_apply_of_mem (Finset.mem_insert_self i _) x
      rw [blockZero_subsetZero, herase, hxi, hxj] at hstep
      rw [hins, Finset.sum_insert hiW]
      calc
        |influenceMap V j (subsetZero (insert i (A ∪ W)) x) - influenceMap V j (subsetZero A x)|
          = |(influenceMap V j (subsetZero (insert i (A ∪ W)) x) -
                influenceMap V j (subsetZero (A ∪ W) x)) +
              (influenceMap V j (subsetZero (A ∪ W) x) - influenceMap V j (subsetZero A x))| := by
            ring_nf
        _ ≤ |influenceMap V j (subsetZero (insert i (A ∪ W)) x) -
              influenceMap V j (subsetZero (A ∪ W) x)| +
            |influenceMap V j (subsetZero (A ∪ W) x) - influenceMap V j (subsetZero A x)| :=
            abs_add_le _ _
        _ ≤ min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i)) * ‖x i‖ * ‖x j‖ +
            ∑ k ∈ W, min (evalClassLENat γ (G.edist k j)) (evalClassLENat γ (G.edist j k)) *
              ‖x k‖ * ‖x j‖ := add_le_add hstep (ih hdisjW)
  simpa [Finset.union_sdiff_of_subset hAB] using hmain (B \ A) disjoint_sdiff_self_right

private lemma quadratic_nonneg_matrix_bound {s : ℕ} {n : Fin s → ℕ}
    (M : Matrix (Fin s) (Fin s) ℝ) (hM : ∀ i j, 0 ≤ M i j) (x : AgentState n) :
    (∑ j : Fin s, ∑ i : Fin s, M i j * ‖x i‖ * ‖x j‖) ≤ ‖x‖ ^ 2 * ‖M‖ := by
  let u : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun i : Fin s ↦ ‖x i‖)
  have hu_sq : ‖u‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, agentState_norm_sq]
  have hsum_eq : (∑ j : Fin s, ∑ i : Fin s, M i j * ‖x i‖ * ‖x j‖) =
      inner ℝ (WithLp.toLp 2 (Mᵀ *ᵥ u.ofLp)) u := by
    rw [PiLp.inner_apply]
    simp only [mulVec, dotProduct, transpose_apply, RCLike.inner_apply, conj_trivial, u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hMT_norm : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hnonneg : 0 ≤ ∑ j : Fin s, ∑ i : Fin s, M i j * ‖x i‖ * ‖x j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (hM _ _) (norm_nonneg _)) (norm_nonneg _)
  calc
    (∑ j : Fin s, ∑ i : Fin s, M i j * ‖x i‖ * ‖x j‖)
      ≤ |∑ j : Fin s, ∑ i : Fin s, M i j * ‖x i‖ * ‖x j‖| := le_abs_self _
    _ = |inner ℝ (WithLp.toLp 2 (Mᵀ *ᵥ u.ofLp)) u| := by rw [hsum_eq]
    _ ≤ ‖(WithLp.toLp 2 (Mᵀ *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin s))‖ * ‖u‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (‖Mᵀ‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (Mᵀ.l2_opNorm_mulVec u) (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖M‖ := by rw [hMT_norm]; ring
    _ = ‖x‖ ^ 2 * ‖M‖ := by rw [hu_sq]

/-- **Sharper symmetrized quadratic error estimate**: on any block-zero-closed domain `Ω` and any
directed graph `G`, `HasDecayingSensitivity G Ω γ V` implies
`|V x - sepApprox G V l x - V 0| ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖` for all `x ∈ Ω`. -/
theorem abs_sub_sepApprox_le_symmDecayTruncMatrix {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (hV : HasDecayingSensitivity G Ω γ V) (hΩ : IsBlockZeroClosed Ω) (l : ℕ)
    {x : AgentState n} (hx : x ∈ Ω) :
    |V x - sepApprox G V l x - V 0| ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖ := by
  classical
  have hrewrite : V x - sepApprox G V l x - V 0 =
      ∑ j : Fin s,
        (influenceMap V j (subsetZero (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)) x) -
          influenceMap V j (subsetZero (forwardNeighborhood G l j) x)) := by
    rw [sub_right_comm, sub_apply_zero_eq_sum_influenceMap_suffix, sepApprox_eq_sum_influenceMap,
      ← Finset.sum_sub_distrib]
  rw [hrewrite]
  have hterm : ∀ j : Fin s,
      |influenceMap V j (subsetZero (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)) x) -
          influenceMap V j (subsetZero (forwardNeighborhood G l j) x)| ≤
        ∑ i : Fin s, symmDecayTruncMatrix G γ l i j * ‖x i‖ * ‖x j‖ := fun j ↦ by
    let B := Finset.univ.filter (fun i : Fin s ↦ j ≤ i)
    let A := forwardNeighborhood G l j
    have hAB : A ⊆ B := fun i hi ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, (mem_forwardNeighborhood_iff.mp hi).1⟩
    have hjA : j ∈ A := self_mem_forwardNeighborhood G l j
    refine (abs_influenceMap_subsetZero_diff_le hV hΩ hx j hAB hjA).trans ?_
    calc
      (∑ i ∈ B \ A,
          min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i)) * ‖x i‖ * ‖x j‖)
        = ∑ i ∈ B \ A, symmDecayTruncMatrix G γ l i j * ‖x i‖ * ‖x j‖ := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_sdiff, Finset.mem_filter, mem_forwardNeighborhood_iff] at hi
            have hlt : (l : ℕ∞) < G.edist i j := not_le.mp fun hle ↦ hi.2 ⟨hi.1.2, hle⟩
            rw [symmDecayTruncMatrix_apply_of_lt hlt]
      _ ≤ ∑ i : Fin s, symmDecayTruncMatrix G γ l i j * ‖x i‖ * ‖x j‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              mul_nonneg (mul_nonneg (hV.isClassL.symmDecayTruncMatrix_nonneg G l i j)
                (norm_nonneg _)) (norm_nonneg _)
  calc
    |∑ j : Fin s,
        (influenceMap V j (subsetZero (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)) x) -
          influenceMap V j (subsetZero (forwardNeighborhood G l j) x))|
      ≤ ∑ j : Fin s,
          |influenceMap V j (subsetZero (Finset.univ.filter (fun i : Fin s ↦ j ≤ i)) x) -
            influenceMap V j (subsetZero (forwardNeighborhood G l j) x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin s, ∑ i : Fin s, symmDecayTruncMatrix G γ l i j * ‖x i‖ * ‖x j‖ :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖ :=
        quadratic_nonneg_matrix_bound _ (hV.isClassL.symmDecayTruncMatrix_nonneg G l) x

/-- **Exact recovery at `l ≥ s - 1`**: on a
block-zero-closed domain `Ω`, if `V` has `γ`-decaying sensitivity and `l ≥ s - 1`, then
`V x = V 0 + sepApprox G V l x` for every `x ∈ Ω`. -/
theorem eq_add_sepApprox_of_pred_le {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (hV : HasDecayingSensitivity G Ω γ V) (hΩ : IsBlockZeroClosed Ω) {l : ℕ} (hl : s - 1 ≤ l)
    {x : AgentState n} (hx : x ∈ Ω) :
    V x = V 0 + sepApprox G V l x := by
  have hle := abs_sub_sepApprox_le_symmDecayTruncMatrix hV hΩ l hx
  rw [symmDecayTruncMatrix_eq_zero_of_pred_le G hV.isClassL hl, norm_zero, mul_zero,
    abs_nonpos_iff] at hle
  linarith

private lemma opNorm_le_of_nonneg_le {s : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun j ↦ ‖x.ofLp j‖)
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [y]
  have hcoord : ∀ i : Fin s, ‖(toEuclideanLin A x).ofLp i‖ ≤ (B *ᵥ y.ofLp) i := fun i ↦ by
    calc
      ‖(toEuclideanLin A x).ofLp i‖ = ‖∑ j : Fin s, A i j * x.ofLp j‖ := rfl
      _ ≤ ∑ j : Fin s, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : Fin s, A i j * ‖x.ofLp j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, Real.norm_of_nonneg (hA i j)]
      _ ≤ ∑ j : Fin s, B i j * ‖x.ofLp j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (norm_nonneg _)
      _ = (B *ᵥ y.ofLp) i := rfl
  have hsq : ‖toEuclideanLin A x‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (B *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin s))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb_nonneg : 0 ≤ (B *ᵥ y.ofLp) i := (norm_nonneg _).trans (hcoord i)
    simpa [Real.norm_of_nonneg hb_nonneg] using pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans
    ((B.l2_opNorm_mulVec y).trans_eq (by rw [hy_norm]))

/-- Operator norm monotonicity `‖symmDecayTruncMatrix G γ l‖ ≤ ‖decayTruncMatrix G γ l‖` for
`γ ∈ ℒ`. -/
theorem opNorm_symmDecayTruncMatrix_le_decayTruncMatrix {s : ℕ} {γ : ℝ → ℝ} (hγ : IsClassL γ)
    (G : Digraph (Fin s)) (l : ℕ) :
    ‖symmDecayTruncMatrix G γ l‖ ≤ ‖decayTruncMatrix G γ l‖ :=
  opNorm_le_of_nonneg_le (hγ.symmDecayTruncMatrix_nonneg G l)
    (symmDecayTruncMatrix_le_decayTruncMatrix G γ l)

/-- **Quadratic Error Estimate**: on any
block-zero-closed domain `Ω` and any directed graph `G`, `HasDecayingSensitivity G Ω γ V` implies
`|V x - sepApprox G V l x - V 0| ≤ ‖x‖ ^ 2 * ‖decayTruncMatrix G γ l‖` for all `x ∈ Ω`. -/
theorem abs_sub_sepApprox_le_decayTruncMatrix {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (hV : HasDecayingSensitivity G Ω γ V) (hΩ : IsBlockZeroClosed Ω) (l : ℕ)
    {x : AgentState n} (hx : x ∈ Ω) :
    |V x - sepApprox G V l x - V 0| ≤ ‖x‖ ^ 2 * ‖decayTruncMatrix G γ l‖ :=
  (abs_sub_sepApprox_le_symmDecayTruncMatrix hV hΩ l hx).trans
    (mul_le_mul_of_nonneg_left (opNorm_symmDecayTruncMatrix_le_decayTruncMatrix hV.isClassL G l)
      (sq_nonneg ‖x‖))

/-- **Erratum counterexample for missing `IsBlockZeroClosed Ω` in
`\label{lem:SepApprox:QuadraticEstimate}`**: on the open convex domain
`Ω = {x ∈ ℝ² | 1 < x₁ ∧ 1 < x₂}` (`0 ∉ Ω`), there exists `V ∈ C^∞(Ω)` satisfying
`HasDecayingSensitivity ⊥ Ω γ V` such that
`|V x - sepApprox ⊥ V 0 x - V 0| > ‖x‖ ^ 2 * ‖decayTruncMatrix ⊥ γ 0‖` at `x = (2, 2) ∈ Ω`. -/
theorem exists_counterexample_quadraticEstimate_without_blockZeroClosed :
    ∃ (Ω : Set (AgentState (fun _ : Fin 2 ↦ 1))) (γ : ℝ → ℝ)
      (V : AgentState (fun _ : Fin 2 ↦ 1) → ℝ) (l : ℕ)
      (x : AgentState (fun _ : Fin 2 ↦ 1)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ UniqueDiffOn ℝ Ω ∧ Ω.Nonempty ∧ ContDiffOn ℝ (⊤ : ℕ∞) V Ω ∧
      HasDecayingSensitivity (⊥ : Digraph (Fin 2)) Ω γ V ∧ x ∈ Ω ∧
      ‖x‖ ^ 2 * ‖decayTruncMatrix (⊥ : Digraph (Fin 2)) γ l‖ <
        |V x - sepApprox (⊥ : Digraph (Fin 2)) V l x - V 0| := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let coord0 : AgentState n →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin (n j))) 0)
  let coord1 : AgentState n →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin (n j))) 1)
  let Ω : Set (AgentState n) := {x | 1 < coord0 x ∧ 1 < coord1 x}
  let γ : ℝ → ℝ := fun τ ↦ 1 * (1 / 2 : ℝ) ^ τ
  let V : AgentState n → ℝ := fun x ↦
    if coord0 x ≤ 1 / 2 ∧ coord1 x ≤ 1 / 2 then 1 else 0
  have hopen : IsOpen Ω :=
    (isOpen_lt continuous_const coord0.continuous).inter
      (isOpen_lt continuous_const coord1.continuous)
  have hconv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
    refine ⟨?_, ?_⟩ <;> simp only [map_add, map_smul, smul_eq_mul]
    · rcases lt_or_eq_of_le ha with ha' | rfl
      · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx0 ha')
          (mul_le_mul_of_nonneg_left hy0.le hb)]
      · simp only [zero_add] at hab; subst hab; simpa using hy0
    · rcases lt_or_eq_of_le ha with ha' | rfl
      · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 ha')
          (mul_le_mul_of_nonneg_left hy1.le hb)]
      · simp only [zero_add] at hab; subst hab; simpa using hy1
  have hV_zero_of_gt : ∀ y : AgentState n, 1 < coord0 y ∨ 1 < coord1 y → V y = 0 := by
    intro y hy
    dsimp only [V]
    split_ifs with hc
    · rcases hy with h0 | h1 <;> linarith [hc.1, hc.2]
    · rfl
  have hEqZero : Set.EqOn V (fun _ ↦ (0 : ℝ)) Ω := fun y hy ↦ hV_zero_of_gt y (Or.inl hy.1)
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) V Ω := contDiffOn_const.congr hEqZero
  have hγ : IsClassL γ := isClassL_exp_decay zero_lt_one ⟨by norm_num, by norm_num⟩
  have hg_zero : ∀ j : Fin 2, ∀ y ∈ Ω, influenceMap V j y = 0 := fun j y hy ↦ by
    rw [influenceMap_def, hEqZero hy, hV_zero_of_gt (blockZero j y)]
    · ring
    · fin_cases j
      · exact Or.inr (by simpa [coord1] using hy.2)
      · exact Or.inl (by simpa [coord0] using hy.1)
  have hDS : HasDecayingSensitivity (⊥ : Digraph (Fin 2)) Ω γ V := by
    refine ⟨hγ, fun i j _ x hx z_i hz ↦ ?_⟩
    rw [hg_zero j x hx, hg_zero j _ hz, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (hγ.evalClassLENat_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  let x₀ : AgentState n := WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (2 : ℝ)))
  have hx₀ : x₀ ∈ Ω := ⟨by change (1 : ℝ) < 2; norm_num, by change (1 : ℝ) < 2; norm_num⟩
  have hD0 : decayTruncMatrix (⊥ : Digraph (Fin 2)) γ 0 = 0 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · classical
      rw [decayTruncMatrix_def]
      simp [Digraph.edist_bot_of_ne hij]
  have hv0 : V 0 = 1 := by simp [V]
  have hsep0 : sepApprox (⊥ : Digraph (Fin 2)) V 0 x₀ = -2 := by
    rw [sepApprox_eq_sum_influenceMap]
    have hterm : ∀ j : Fin 2, influenceMap V j (subsetZero (forwardNeighborhood ⊥ 0 j) x₀) = -1 :=
      fun j ↦ by
        rw [forwardNeighborhood_zero, influenceMap_def, blockZero_subsetZero,
          Finset.erase_singleton, subsetZero_empty, hv0]
        have hv1 : V (subsetZero {j} x₀) = 0 := by
          refine hV_zero_of_gt _ ?_
          fin_cases j
          · exact Or.inl (by change (1 : ℝ) < 2; norm_num)
          · exact Or.inr (by change (1 : ℝ) < 2; norm_num)
        rw [hv1]; norm_num
    rw [Fin.sum_univ_two, hterm 0, hterm 1]
    norm_num
  refine ⟨Ω, γ, V, 0, x₀, hopen, hconv, hopen.uniqueDiffOn, ⟨x₀, hx₀⟩, hsmooth, hDS, hx₀, ?_⟩
  rw [hD0, norm_zero, mul_zero, hEqZero hx₀, hsep0, hv0]
  norm_num

end QuadraticEstimate

end DecayingSensitivity

end Papers.arxiv_2502_08559
