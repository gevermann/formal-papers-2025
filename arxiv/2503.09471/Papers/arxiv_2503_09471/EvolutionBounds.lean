module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.ConePreliminaries
public import Papers.arxiv_2503_09471.LinearEvolution

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cone-Positive Operators, Wazewski Systems, Stability, and Evolution Bounds

Formalizes the Wazewski-system, cone/whole-space stability, `2 × 2` block-operator, decoupled
evolution bound `\eqref{4}`, and weight-integral `\eqref{weights_q_i}` definitions of Atamas,
Dashkovskiy, and Slynko (`arXiv:2503.09471v1`, Section II, `main.tex` lines 177–227):
* Cone-positive operators (`IsConePositiveOp`) on canonical `ProperCone ℝ H`, with closedness under
  sums, nonnegative scaling, limits, interval/improper integrals, and adjoint duality.
* Wazewski systems (`IsWazewskiSystem`) with respect to generating self-dual proper cones.
* Cone and whole-space stability predicates (`IsStableInCone`, `IsUniformlyStableInCone`,
  `IsAsymptoticallyStableInCone`, repaired `IsUniformlyAsymptoticallyStableInCone`, literal
  `IsWeaklyUniformlyAsymptoticallyStableInCone`, and whole-space equivalents).
* Coupled `2 × 2` block operators (`blockOp`, `blockOpCLM`,
  `isLocBochnerIntegrableFrom_blockOp_iff`) on `WithLp 2 (H₁ × H₂)`.
* Decoupled evolution norm bounds (`IsDecoupledEvolutionBound`, `\eqref{4}`), reference
  realization (`isDecoupledEvolutionBound_of_evolutionOp_ref`), admissible weights
  (`IsAdmissibleWeight`), and scalar weight integrals (`phiWeight`, `gWeight`,
  `phiWeight_pos_of_admissible`).

## Source correspondence

* `main.tex` lines 177–202 (`\label{positiveness}`, `\eqref{2}`): `IsConePositiveOp`,
  `IsWazewskiSystem`, `IsStableInCone`, `IsUniformlyStableInCone`, `IsAsymptoticallyStableInCone`,
  `IsUniformlyAsymptoticallyStableInCone`, `IsStableSystem`, `IsUniformlyStableSystem`,
  `IsAsymptoticallyStableSystem`, `IsUniformlyAsymptoticallyStableSystem`, `blockOp`,
  `isLocBochnerIntegrableFrom_blockOp_iff`.
* `main.tex` lines 209–227 (`\eqref{4}`, `\eqref{weights_q_i}`): `IsDecoupledEvolutionBound`,
  `isDecoupledEvolutionBound_of_evolutionOp_ref`, `IsAdmissibleWeight`, `phiWeight`, `gWeight`.

## Formalization Notes

* In `main.tex` line 186 (`Definition 2`), uniform asymptotic stability is written with a
  `t₀`-independent initial ball `B_η(0)` and pointwise `lim_{t → ∞} ‖x(t; t₀, x₀)‖ = 0` without
  requiring uniform convergence time `T(ε)` independent of `(t₀, x₀)`. In a linear system this
  literal condition (`IsWeaklyUniformlyAsymptoticallyStableSystem`) already follows from uniform
  stability and asymptotic stability; `IsUniformlyAsymptoticallyStableInCone` and
  `IsUniformlyAsymptoticallyStableSystem` formalize standard uniform attractivity, while
  `IsWeaklyUniformlyAsymptoticallyStableInCone` / `IsWeaklyUniformlyAsymptoticallyStableSystem`
  preserve the literal `main.tex` line 186 formulation.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2503_09471

section WazewskiAndBlocks

section ConePositive

variable {H_j H_i : Type*} [NormedAddCommGroup H_j] [InnerProductSpace ℝ H_j]
  [NormedAddCommGroup H_i] [InnerProductSpace ℝ H_i]

/-- An operator `O : H_j →L[ℝ] H_i` is *positive* with respect to proper cones `K_j` and `K_i` if
`O(K_j) ⊆ K_i`. -/
@[expose] def IsConePositiveOp (K_j : ProperCone ℝ H_j) (K_i : ProperCone ℝ H_i)
    (O : H_j →L[ℝ] H_i) : Prop :=
  ∀ x ∈ K_j, O x ∈ K_i

theorem isConePositiveOp_def (K_j : ProperCone ℝ H_j) (K_i : ProperCone ℝ H_i)
    (O : H_j →L[ℝ] H_i) :
    IsConePositiveOp K_j K_i O = ∀ x ∈ K_j, O x ∈ K_i := rfl

@[simp, grind =]
theorem isConePositiveOp_iff (K_j : ProperCone ℝ H_j) (K_i : ProperCone ℝ H_i)
    (O : H_j →L[ℝ] H_i) :
    IsConePositiveOp K_j K_i O ↔ ∀ x ∈ K_j, O x ∈ K_i := Iff.rfl

theorem isConePositiveOp_id (K : ProperCone ℝ H_i) :
    IsConePositiveOp K K (ContinuousLinearMap.id ℝ H_i) := fun _ hx ↦ hx

theorem isConePositiveOp_zero (K_j : ProperCone ℝ H_j) (K_i : ProperCone ℝ H_i) :
    IsConePositiveOp K_j K_i (0 : H_j →L[ℝ] H_i) := fun _ _ ↦ K_i.zero_mem

theorem IsConePositiveOp.comp {H_k : Type*} [NormedAddCommGroup H_k] [InnerProductSpace ℝ H_k]
    {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i} {K_k : ProperCone ℝ H_k}
    {P : H_i →L[ℝ] H_k} {O : H_j →L[ℝ] H_i}
    (hP : IsConePositiveOp K_i K_k P) (hO : IsConePositiveOp K_j K_i O) :
    IsConePositiveOp K_j K_k (P.comp O) := fun _ hx ↦ hP _ (hO _ hx)

theorem IsConePositiveOp.add {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i}
    {O₁ O₂ : H_j →L[ℝ] H_i} (h₁ : IsConePositiveOp K_j K_i O₁)
    (h₂ : IsConePositiveOp K_j K_i O₂) : IsConePositiveOp K_j K_i (O₁ + O₂) :=
  fun x hx ↦ K_i.add_mem (h₁ x hx) (h₂ x hx)

theorem IsConePositiveOp.smul_of_nonneg {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i}
    {c : ℝ} (hc : 0 ≤ c) {O : H_j →L[ℝ] H_i} (hO : IsConePositiveOp K_j K_i O) :
    IsConePositiveOp K_j K_i (c • O) := fun x hx ↦ K_i.smul_mem (hO x hx) hc

theorem isConePositiveOp_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i} {F : ι → H_j →L[ℝ] H_i}
    {O : H_j →L[ℝ] H_i} (hlim : Tendsto F l (𝓝 O))
    (hF : ∀ᶠ i in l, IsConePositiveOp K_j K_i (F i)) : IsConePositiveOp K_j K_i O := by
  intro x hx
  have hFx : Tendsto (fun i ↦ F i x) l (𝓝 (O x)) :=
    ((ContinuousLinearMap.apply ℝ H_i x).continuous.tendsto O).comp hlim
  exact K_i.isClosed.mem_of_tendsto hFx (hF.mono fun _ hi ↦ hi x hx)

theorem isConePositiveOp_intervalIntegral [CompleteSpace H_i]
    {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i}
    {F : ℝ → H_j →L[ℝ] H_i} {a b : ℝ} (hab : a ≤ b)
    (hF : IntegrableOn F (Ioc a b) volume)
    (hFpos : ∀ᵐ s ∂volume.restrict (Ioc a b), IsConePositiveOp K_j K_i (F s)) :
    IsConePositiveOp K_j K_i (∫ s in a..b, F s) := by
  intro x hx
  have hF_iv : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hF
  have hev := (ContinuousLinearMap.apply ℝ H_i x).intervalIntegral_comp_comm hF_iv
  change ∫ s in a..b, F s x = (∫ s in a..b, F s) x at hev
  rw [← hev]
  exact intervalIntegral_mem_properCone hab ((ContinuousLinearMap.apply ℝ H_i x).integrable_comp hF)
    (hFpos.mono fun _ hs ↦ hs x hx)

theorem isConePositiveOp_setIntegral_Ioi [CompleteSpace H_i]
    {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i}
    {F : ℝ → H_j →L[ℝ] H_i} {t : ℝ} (hF : IntegrableOn F (Ioi t) volume)
    (hFpos : ∀ᵐ s ∂volume.restrict (Ioi t), IsConePositiveOp K_j K_i (F s)) :
    IsConePositiveOp K_j K_i (∫ s in Ioi t, F s) := by
  intro x hx
  have hev := (ContinuousLinearMap.apply ℝ H_i x).integral_comp_comm hF
  change ∫ s in Ioi t, F s x = (∫ s in Ioi t, F s) x at hev
  rw [← hev]
  exact setIntegral_Ioi_mem_properCone ((ContinuousLinearMap.apply ℝ H_i x).integrable_comp hF)
    (hFpos.mono fun _ hs ↦ hs x hx)

/-- An operator between Hilbert spaces with self-dual proper cones is positive iff its adjoint is
positive in the reversed direction. -/
theorem isConePositiveOp_adjoint_iff [CompleteSpace H_j] [CompleteSpace H_i]
    {K_j : ProperCone ℝ H_j} {K_i : ProperCone ℝ H_i}
    (hK_j : K_j.IsSelfDual) (hK_i : K_i.IsSelfDual) (O : H_j →L[ℝ] H_i) :
    IsConePositiveOp K_j K_i O ↔ IsConePositiveOp K_i K_j O.adjoint := by
  constructor
  · intro hO y hy
    rw [hK_j.mem_iff_forall_inner_nonneg]
    intro x hx
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hK_i.mem_iff_forall_inner_nonneg.mp hy (O x) (hO x hx)
  · intro hO x hx
    rw [hK_i.mem_iff_forall_inner_nonneg]
    intro y hy
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left]
    exact hK_j.mem_iff_forall_inner_nonneg.mp (hO y hy) x hx

end ConePositive

section WazewskiAndStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- System `ẋ = A(t)x` is a *Wazewski system* with respect to a generating self-dual proper cone
`K` if `A` is locally Bochner integrable on `[τ, ∞)` and `evolutionOp A t s` preserves `K` for all
`τ ≤ s ≤ t`. -/
@[expose] def IsWazewskiSystem (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) : Prop :=
  IsLocBochnerIntegrableFrom τ A ∧ IsGeneratingProperCone K ∧ K.IsSelfDual ∧
    ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K K (evolutionOp A t s)

theorem isWazewskiSystem_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsWazewskiSystem τ A K =
      (IsLocBochnerIntegrableFrom τ A ∧ IsGeneratingProperCone K ∧ K.IsSelfDual ∧
        ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K K (evolutionOp A t s)) := rfl

@[simp, grind =]
theorem isWazewskiSystem_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsWazewskiSystem τ A K ↔
      IsLocBochnerIntegrableFrom τ A ∧ IsGeneratingProperCone K ∧ K.IsSelfDual ∧
        ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K K (evolutionOp A t s) := Iff.rfl

theorem IsWazewskiSystem.locIntegrable {τ : ℝ} {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H}
    (hW : IsWazewskiSystem τ A K) : IsLocBochnerIntegrableFrom τ A := hW.1

theorem IsWazewskiSystem.isGenerating {τ : ℝ} {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H}
    (hW : IsWazewskiSystem τ A K) : IsGeneratingProperCone K := hW.2.1

theorem IsWazewskiSystem.isSelfDual {τ : ℝ} {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H}
    (hW : IsWazewskiSystem τ A K) : K.IsSelfDual := hW.2.2.1

theorem IsWazewskiSystem.isSalient {τ : ℝ} {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H}
    (hW : IsWazewskiSystem τ A K) : K.IsSalient := hW.isSelfDual.isSalient

theorem IsWazewskiSystem.isNonflatCone_one {τ : ℝ} {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H}
    (hW : IsWazewskiSystem τ A K) : IsNonflatCone K 1 :=
  isNonflatCone_one_of_isSelfDual hW.isSelfDual

theorem IsWazewskiSystem.evolutionOp_pos {τ : ℝ} {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H}
    (hW : IsWazewskiSystem τ A K) {t s : ℝ} (hs : τ ≤ s) (hst : s ≤ t) :
    IsConePositiveOp K K (evolutionOp A t s) := hW.2.2.2 t s hs hst

/-- Stability in `K` on `[τ, ∞)`. -/
@[expose] def IsStableInCone (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, τ ≤ t₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ K, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε

/-- Uniform stability in `K` on `[τ, ∞)`. -/
@[expose] def IsUniformlyStableInCone (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
      ∀ x₀ ∈ K, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε

/-- Asymptotic stability in `K` on `[τ, ∞)`. -/
@[expose] def IsAsymptoticallyStableInCone (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    Prop :=
  IsStableInCone τ A K ∧
    ∀ t₀ : ℝ, τ ≤ t₀ → ∃ η : ℝ, 0 < η ∧
      ∀ x₀ ∈ K, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)

/-- Standard uniform asymptotic stability in `K` on `[τ, ∞)` (uniform stability together with
uniform attractivity across `t₀ ≥ τ` and `x₀ ∈ K ∩ B_η(0)`). -/
@[expose] def IsUniformlyAsymptoticallyStableInCone (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (K : ProperCone ℝ H) : Prop :=
  IsUniformlyStableInCone τ A K ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ t₀ : ℝ, τ ≤ t₀ → ∀ x₀ ∈ K, ‖x₀‖ < η →
        ∀ t : ℝ, t₀ + T ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε

/-- Literal `main.tex` line 186 weak uniform asymptotic stability in `K` (uniform stability with
`t₀`-independent `η` and pointwise convergence `lim_{t → ∞} ‖x(t; t₀, x₀)‖ = 0`). -/
@[expose] def IsWeaklyUniformlyAsymptoticallyStableInCone (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (K : ProperCone ℝ H) : Prop :=
  IsUniformlyStableInCone τ A K ∧
    ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
      ∀ x₀ ∈ K, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)

/-- Whole-space stability on `[τ, ∞)`. -/
@[expose] def IsStableSystem (τ : ℝ) (A : ℝ → H →L[ℝ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, τ ≤ t₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : H, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε

/-- Whole-space uniform stability on `[τ, ∞)`. -/
@[expose] def IsUniformlyStableSystem (τ : ℝ) (A : ℝ → H →L[ℝ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
      ∀ x₀ : H, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε

/-- Whole-space asymptotic stability on `[τ, ∞)`. -/
@[expose] def IsAsymptoticallyStableSystem (τ : ℝ) (A : ℝ → H →L[ℝ] H) : Prop :=
  IsStableSystem τ A ∧
    ∀ t₀ : ℝ, τ ≤ t₀ → ∃ η : ℝ, 0 < η ∧
      ∀ x₀ : H, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)

/-- Standard whole-space uniform asymptotic stability on `[τ, ∞)` (uniform stability together with
uniform attractivity across `t₀ ≥ τ` and `‖x₀‖ < η`). -/
@[expose] def IsUniformlyAsymptoticallyStableSystem (τ : ℝ) (A : ℝ → H →L[ℝ] H) : Prop :=
  IsUniformlyStableSystem τ A ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ t₀ : ℝ, τ ≤ t₀ → ∀ x₀ : H, ‖x₀‖ < η →
        ∀ t : ℝ, t₀ + T ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε

/-- Literal `main.tex` line 186 whole-space weak uniform asymptotic stability. -/
@[expose] def IsWeaklyUniformlyAsymptoticallyStableSystem (τ : ℝ) (A : ℝ → H →L[ℝ] H) : Prop :=
  IsUniformlyStableSystem τ A ∧
    ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
      ∀ x₀ : H, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)

theorem isStableInCone_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsStableInCone τ A K =
      (∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, τ ≤ t₀ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ K, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε) := rfl

@[simp, grind =]
theorem isStableInCone_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsStableInCone τ A K ↔
      ∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, τ ≤ t₀ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ K, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε :=
  Iff.rfl

theorem isUniformlyStableInCone_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsUniformlyStableInCone τ A K =
      (∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ ∈ K, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε) := rfl

@[simp, grind =]
theorem isUniformlyStableInCone_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsUniformlyStableInCone τ A K ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ ∈ K, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε := Iff.rfl

theorem isAsymptoticallyStableInCone_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsAsymptoticallyStableInCone τ A K =
      (IsStableInCone τ A K ∧
        ∀ t₀ : ℝ, τ ≤ t₀ → ∃ η : ℝ, 0 < η ∧
          ∀ x₀ ∈ K, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isAsymptoticallyStableInCone_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) (K : ProperCone ℝ H) :
    IsAsymptoticallyStableInCone τ A K ↔
      IsStableInCone τ A K ∧
        ∀ t₀ : ℝ, τ ≤ t₀ → ∃ η : ℝ, 0 < η ∧
          ∀ x₀ ∈ K, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0) := Iff.rfl

theorem isUniformlyAsymptoticallyStableInCone_def (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (K : ProperCone ℝ H) :
    IsUniformlyAsymptoticallyStableInCone τ A K =
      (IsUniformlyStableInCone τ A K ∧
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
          ∀ t₀ : ℝ, τ ≤ t₀ → ∀ x₀ ∈ K, ‖x₀‖ < η →
            ∀ t : ℝ, t₀ + T ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε) := rfl

@[simp, grind =]
theorem isUniformlyAsymptoticallyStableInCone_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (K : ProperCone ℝ H) :
    IsUniformlyAsymptoticallyStableInCone τ A K ↔
      IsUniformlyStableInCone τ A K ∧
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
          ∀ t₀ : ℝ, τ ≤ t₀ → ∀ x₀ ∈ K, ‖x₀‖ < η →
            ∀ t : ℝ, t₀ + T ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε := Iff.rfl

theorem isWeaklyUniformlyAsymptoticallyStableInCone_def (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (K : ProperCone ℝ H) :
    IsWeaklyUniformlyAsymptoticallyStableInCone τ A K =
      (IsUniformlyStableInCone τ A K ∧
        ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ ∈ K, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isWeaklyUniformlyAsymptoticallyStableInCone_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (K : ProperCone ℝ H) :
    IsWeaklyUniformlyAsymptoticallyStableInCone τ A K ↔
      IsUniformlyStableInCone τ A K ∧
        ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ ∈ K, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0) := Iff.rfl

theorem isStableSystem_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsStableSystem τ A =
      (∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, τ ≤ t₀ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : H, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε) := rfl

@[simp, grind =]
theorem isStableSystem_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsStableSystem τ A ↔
      ∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, τ ≤ t₀ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : H, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε :=
  Iff.rfl

theorem isUniformlyStableSystem_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsUniformlyStableSystem τ A =
      (∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ : H, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε) := rfl

@[simp, grind =]
theorem isUniformlyStableSystem_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsUniformlyStableSystem τ A ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ : H, ‖x₀‖ < δ → ∀ t : ℝ, t₀ ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε := Iff.rfl

theorem isAsymptoticallyStableSystem_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsAsymptoticallyStableSystem τ A =
      (IsStableSystem τ A ∧
        ∀ t₀ : ℝ, τ ≤ t₀ → ∃ η : ℝ, 0 < η ∧
          ∀ x₀ : H, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isAsymptoticallyStableSystem_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsAsymptoticallyStableSystem τ A ↔
      IsStableSystem τ A ∧
        ∀ t₀ : ℝ, τ ≤ t₀ → ∃ η : ℝ, 0 < η ∧
          ∀ x₀ : H, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0) := Iff.rfl

theorem isUniformlyAsymptoticallyStableSystem_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsUniformlyAsymptoticallyStableSystem τ A =
      (IsUniformlyStableSystem τ A ∧
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
          ∀ t₀ : ℝ, τ ≤ t₀ → ∀ x₀ : H, ‖x₀‖ < η →
            ∀ t : ℝ, t₀ + T ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε) := rfl

@[simp, grind =]
theorem isUniformlyAsymptoticallyStableSystem_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsUniformlyAsymptoticallyStableSystem τ A ↔
      IsUniformlyStableSystem τ A ∧
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
          ∀ t₀ : ℝ, τ ≤ t₀ → ∀ x₀ : H, ‖x₀‖ < η →
            ∀ t : ℝ, t₀ + T ≤ t → ‖trajFrom A t₀ x₀ t‖ < ε := Iff.rfl

theorem isWeaklyUniformlyAsymptoticallyStableSystem_def (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsWeaklyUniformlyAsymptoticallyStableSystem τ A =
      (IsUniformlyStableSystem τ A ∧
        ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ : H, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isWeaklyUniformlyAsymptoticallyStableSystem_iff (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsWeaklyUniformlyAsymptoticallyStableSystem τ A ↔
      IsUniformlyStableSystem τ A ∧
        ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
          ∀ x₀ : H, ‖x₀‖ < η → Tendsto (fun t ↦ ‖trajFrom A t₀ x₀ t‖) atTop (𝓝 0) := Iff.rfl

theorem isStableSystem_iff_isStableInCone_top (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsStableSystem τ A ↔ IsStableInCone τ A (⊤ : ProperCone ℝ H) := by simp

theorem isUniformlyStableSystem_iff_isUniformlyStableInCone_top (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsUniformlyStableSystem τ A ↔ IsUniformlyStableInCone τ A (⊤ : ProperCone ℝ H) := by simp

theorem isAsymptoticallyStableSystem_iff_isAsymptoticallyStableInCone_top
    (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsAsymptoticallyStableSystem τ A ↔
      IsAsymptoticallyStableInCone τ A (⊤ : ProperCone ℝ H) := by simp

theorem isUniformlyAsymptoticallyStableSystem_iff_isUniformlyAsymptoticallyStableInCone_top
    (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsUniformlyAsymptoticallyStableSystem τ A ↔
      IsUniformlyAsymptoticallyStableInCone τ A (⊤ : ProperCone ℝ H) := by simp

theorem isWeaklyUniformlyAsymptoticallyStableSystem_iff_top (τ : ℝ) (A : ℝ → H →L[ℝ] H) :
    IsWeaklyUniformlyAsymptoticallyStableSystem τ A ↔
      IsWeaklyUniformlyAsymptoticallyStableInCone τ A (⊤ : ProperCone ℝ H) := by simp

theorem IsUniformlyAsymptoticallyStableInCone.isWeakly {τ : ℝ} {A : ℝ → H →L[ℝ] H}
    {K : ProperCone ℝ H} (h : IsUniformlyAsymptoticallyStableInCone τ A K) :
    IsWeaklyUniformlyAsymptoticallyStableInCone τ A K := by
  refine ⟨h.1, ?_⟩
  obtain ⟨η, hη, hunif⟩ := h.2
  refine ⟨η, hη, fun t₀ ht₀ x₀ hx₀ hx₀η ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T, _, hT⟩ := hunif ε hε
  exact ⟨t₀ + T, fun t ht ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hT t₀ ht₀ x₀ hx₀ hx₀η t ht⟩

theorem IsUniformlyAsymptoticallyStableSystem.isWeakly {τ : ℝ} {A : ℝ → H →L[ℝ] H}
    (h : IsUniformlyAsymptoticallyStableSystem τ A) :
    IsWeaklyUniformlyAsymptoticallyStableSystem τ A :=
  (isWeaklyUniformlyAsymptoticallyStableSystem_iff_top τ A).mpr
    ((isUniformlyAsymptoticallyStableSystem_iff_isUniformlyAsymptoticallyStableInCone_top τ
      A).mp h).isWeakly

end WazewskiAndStability

section BlockOperators

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The `2 × 2` block continuous linear operator on `WithLp 2 (H₁ × H₂)` assembled from
`A₁₁, A₁₂, A₂₁, A₂₂`. -/
@[expose] def blockOp (A₁₁ : H₁ →L[ℝ] H₁) (A₁₂ : H₂ →L[ℝ] H₁)
    (A₂₁ : H₁ →L[ℝ] H₂) (A₂₂ : H₂ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    ((A₁₁.comp (WithLp.fstL 2 ℝ H₁ H₂) + A₁₂.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod
     (A₂₁.comp (WithLp.fstL 2 ℝ H₁ H₂) + A₂₂.comp (WithLp.sndL 2 ℝ H₁ H₂)))

theorem blockOp_def (A₁₁ : H₁ →L[ℝ] H₁) (A₁₂ : H₂ →L[ℝ] H₁)
    (A₂₁ : H₁ →L[ℝ] H₂) (A₂₂ : H₂ →L[ℝ] H₂) :
    blockOp A₁₁ A₁₂ A₂₁ A₂₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
        ((A₁₁.comp (WithLp.fstL 2 ℝ H₁ H₂) + A₁₂.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod
         (A₂₁.comp (WithLp.fstL 2 ℝ H₁ H₂) + A₂₂.comp (WithLp.sndL 2 ℝ H₁ H₂))) := rfl

@[simp, grind =]
theorem blockOp_apply (A₁₁ : H₁ →L[ℝ] H₁) (A₁₂ : H₂ →L[ℝ] H₁)
    (A₂₁ : H₁ →L[ℝ] H₂) (A₂₂ : H₂ →L[ℝ] H₂) (x : WithLp 2 (H₁ × H₂)) :
    blockOp A₁₁ A₁₂ A₂₁ A₂₂ x =
      WithLp.toLp 2 (A₁₁ x.fst + A₁₂ x.snd, A₂₁ x.fst + A₂₂ x.snd) := rfl

theorem norm_blockOp_le (A₁₁ : H₁ →L[ℝ] H₁) (A₁₂ : H₂ →L[ℝ] H₁)
    (A₂₁ : H₁ →L[ℝ] H₂) (A₂₂ : H₂ →L[ℝ] H₂) :
    ‖blockOp A₁₁ A₁₂ A₂₁ A₂₂‖ ≤ ‖A₁₁‖ + ‖A₁₂‖ + ‖A₂₁‖ + ‖A₂₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 : ‖A₁₁ x.fst + A₁₂ x.snd‖ ≤ (‖A₁₁‖ + ‖A₁₂‖) * ‖x‖ := by
    calc ‖A₁₁ x.fst + A₁₂ x.snd‖ ≤ ‖A₁₁ x.fst‖ + ‖A₁₂ x.snd‖ := norm_add_le _ _
      _ ≤ ‖A₁₁‖ * ‖x.fst‖ + ‖A₁₂‖ * ‖x.snd‖ := add_le_add (A₁₁.le_opNorm _) (A₁₂.le_opNorm _)
      _ ≤ ‖A₁₁‖ * ‖x‖ + ‖A₁₂‖ * ‖x‖ := by
          gcongr
          · exact WithLp.norm_fst_le (p := 2) (α := H₁) x
          · exact WithLp.norm_snd_le (p := 2) (α := H₁) x
      _ = (‖A₁₁‖ + ‖A₁₂‖) * ‖x‖ := by ring
  have h2 : ‖A₂₁ x.fst + A₂₂ x.snd‖ ≤ (‖A₂₁‖ + ‖A₂₂‖) * ‖x‖ := by
    calc ‖A₂₁ x.fst + A₂₂ x.snd‖ ≤ ‖A₂₁ x.fst‖ + ‖A₂₂ x.snd‖ := norm_add_le _ _
      _ ≤ ‖A₂₁‖ * ‖x.fst‖ + ‖A₂₂‖ * ‖x.snd‖ := add_le_add (A₂₁.le_opNorm _) (A₂₂.le_opNorm _)
      _ ≤ ‖A₂₁‖ * ‖x‖ + ‖A₂₂‖ * ‖x‖ := by
          gcongr
          · exact WithLp.norm_fst_le (p := 2) (α := H₁) x
          · exact WithLp.norm_snd_le (p := 2) (α := H₁) x
      _ = (‖A₂₁‖ + ‖A₂₂‖) * ‖x‖ := by ring
  rw [blockOp_apply, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  have hsq : ‖A₁₁ x.fst + A₁₂ x.snd‖ ^ 2 + ‖A₂₁ x.fst + A₂₂ x.snd‖ ^ 2 ≤
      ((‖A₁₁‖ + ‖A₁₂‖ + ‖A₂₁‖ + ‖A₂₂‖) * ‖x‖) ^ 2 := by
    have hsq1 : ‖A₁₁ x.fst + A₁₂ x.snd‖ ^ 2 ≤ ((‖A₁₁‖ + ‖A₁₂‖) * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : ‖A₂₁ x.fst + A₂₂ x.snd‖ ^ 2 ≤ ((‖A₂₁‖ + ‖A₂₂‖) * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [mul_nonneg (show 0 ≤ ‖A₁₁‖ + ‖A₁₂‖ by positivity) (norm_nonneg x),
      mul_nonneg (show 0 ≤ ‖A₂₁‖ + ‖A₂₂‖ by positivity) (norm_nonneg x)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Bundled continuous linear map assembling a `2 × 2` block operator on `WithLp 2 (H₁ × H₂)`. -/
@[expose] noncomputable def blockOpCLM :
    ((H₁ →L[ℝ] H₁) × (H₂ →L[ℝ] H₁) × (H₁ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)) →L[ℝ]
      (WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ blockOp p.1 p.2.1 p.2.2.1 p.2.2.2
      map_add' := fun p q ↦ by
        apply ContinuousLinearMap.ext; intro x
        apply WithLp.ofLp_injective 2
        ext <;> simp [blockOp_apply] <;> abel
      map_smul' := fun c p ↦ by
        apply ContinuousLinearMap.ext; intro x
        apply WithLp.ofLp_injective 2
        ext <;> simp [blockOp_apply] }
    4 fun p ↦ by
      refine (norm_blockOp_le p.1 p.2.1 p.2.2.1 p.2.2.2).trans ?_
      have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have h2 : ‖p.2.1‖ ≤ ‖p‖ := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : ‖p.2.2.1‖ ≤ ‖p‖ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have h4 : ‖p.2.2.2‖ ≤ ‖p‖ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith

private def inlL : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ H₁ H₂)

private def inrL : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ H₁ H₂)

private lemma isLocBochnerIntegrableFrom_postComp {τ : ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hB : IsLocBochnerIntegrableFrom τ (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)))
    (L : (WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) →L[ℝ] (G →L[ℝ] F))
    {C : ℝ → G →L[ℝ] F} (hC : ∀ t, C t = L (blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t))) :
    IsLocBochnerIntegrableFrom τ C := by
  intro a b ha hab
  have hCeq : C = fun t ↦ L (blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) := funext hC
  rw [hCeq]
  refine ⟨L.continuous.comp_aestronglyMeasurable (hB.aestronglyMeasurable ha hab), ?_⟩
  exact ((hB.integrableOn_norm ha hab).const_mul ‖L‖).mono'
    (L.continuous.comp_aestronglyMeasurable (hB.aestronglyMeasurable ha hab)).norm
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_norm]
      exact L.le_opNorm _)

theorem isLocBochnerIntegrableFrom_blockOp_iff {τ : ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂} :
    IsLocBochnerIntegrableFrom τ (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) ↔
      IsLocBochnerIntegrableFrom τ A₁₁ ∧ IsLocBochnerIntegrableFrom τ A₁₂ ∧
        IsLocBochnerIntegrableFrom τ A₂₁ ∧ IsLocBochnerIntegrableFrom τ A₂₂ := by
  constructor
  · intro hB
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isLocBochnerIntegrableFrom_postComp hB
        ((ContinuousLinearMap.compL ℝ H₁ (WithLp 2 (H₁ × H₂)) H₁
          (WithLp.fstL 2 ℝ H₁ H₂)).comp
        ((ContinuousLinearMap.compL ℝ H₁ (WithLp 2 (H₁ × H₂)) (WithLp 2 (H₁ × H₂))).flip inlL))
        fun t ↦ by
          apply ContinuousLinearMap.ext; intro x
          simp [inlL, blockOp_apply]
    · refine isLocBochnerIntegrableFrom_postComp hB
        ((ContinuousLinearMap.compL ℝ H₂ (WithLp 2 (H₁ × H₂)) H₁
          (WithLp.fstL 2 ℝ H₁ H₂)).comp
        ((ContinuousLinearMap.compL ℝ H₂ (WithLp 2 (H₁ × H₂)) (WithLp 2 (H₁ × H₂))).flip inrL))
        fun t ↦ by
          apply ContinuousLinearMap.ext; intro x
          simp [inrL, blockOp_apply]
    · refine isLocBochnerIntegrableFrom_postComp hB
        ((ContinuousLinearMap.compL ℝ H₁ (WithLp 2 (H₁ × H₂)) H₂
          (WithLp.sndL 2 ℝ H₁ H₂)).comp
        ((ContinuousLinearMap.compL ℝ H₁ (WithLp 2 (H₁ × H₂)) (WithLp 2 (H₁ × H₂))).flip inlL))
        fun t ↦ by
          apply ContinuousLinearMap.ext; intro x
          simp [inlL, blockOp_apply]
    · refine isLocBochnerIntegrableFrom_postComp hB
        ((ContinuousLinearMap.compL ℝ H₂ (WithLp 2 (H₁ × H₂)) H₂
          (WithLp.sndL 2 ℝ H₁ H₂)).comp
        ((ContinuousLinearMap.compL ℝ H₂ (WithLp 2 (H₁ × H₂)) (WithLp 2 (H₁ × H₂))).flip inrL))
        fun t ↦ by
          apply ContinuousLinearMap.ext; intro x
          simp [inrL, blockOp_apply]
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ a b ha hab
    have hmeas : AEStronglyMeasurable
        (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) (volume.restrict (Icc a b)) := by
      let L₁₁ : (H₁ →L[ℝ] H₁) →L[ℝ] (WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ blockOp M 0 0 0
            map_add' := fun M N ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply]
            map_smul' := fun c M ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply] }
          1 fun M ↦ by simpa using norm_blockOp_le M (0 : H₂ →L[ℝ] H₁) (0 : H₁ →L[ℝ] H₂) 0
      let L₁₂ : (H₂ →L[ℝ] H₁) →L[ℝ] (WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ blockOp 0 M 0 0
            map_add' := fun M N ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply]
            map_smul' := fun c M ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply] }
          1 fun M ↦ by simpa using norm_blockOp_le (0 : H₁ →L[ℝ] H₁) M (0 : H₁ →L[ℝ] H₂) 0
      let L₂₁ : (H₁ →L[ℝ] H₂) →L[ℝ] (WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ blockOp 0 0 M 0
            map_add' := fun M N ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply]
            map_smul' := fun c M ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply] }
          1 fun M ↦ by simpa using norm_blockOp_le (0 : H₁ →L[ℝ] H₁) (0 : H₂ →L[ℝ] H₁) M 0
      let L₂₂ : (H₂ →L[ℝ] H₂) →L[ℝ] (WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ blockOp 0 0 0 M
            map_add' := fun M N ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply]
            map_smul' := fun c M ↦ by
              apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
              ext <;> simp [blockOp_apply] }
          1 fun M ↦ by simpa using norm_blockOp_le (0 : H₁ →L[ℝ] H₁) (0 : H₂ →L[ℝ] H₁) 0 M
      have heq : (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) =
          (fun t ↦ L₁₁ (A₁₁ t) + L₁₂ (A₁₂ t) + L₂₁ (A₂₁ t) + L₂₂ (A₂₂ t)) := by
        ext t x
        apply WithLp.ofLp_injective 2
        ext <;> simp [L₁₁, L₁₂, L₂₁, L₂₂, blockOp_apply]
      rw [heq]
      exact (((L₁₁.continuous.comp_aestronglyMeasurable (h₁₁.aestronglyMeasurable ha hab)).add
        (L₁₂.continuous.comp_aestronglyMeasurable (h₁₂.aestronglyMeasurable ha hab))).add
        (L₂₁.continuous.comp_aestronglyMeasurable (h₂₁.aestronglyMeasurable ha hab))).add
        (L₂₂.continuous.comp_aestronglyMeasurable (h₂₂.aestronglyMeasurable ha hab))
    refine ⟨hmeas, ?_⟩
    have hsum : IntegrableOn (fun t ↦ ‖A₁₁ t‖ + ‖A₁₂ t‖ + ‖A₂₁ t‖ + ‖A₂₂ t‖) (Icc a b) volume :=
      (((h₁₁.integrableOn_norm ha hab).add (h₁₂.integrableOn_norm ha hab)).add
        (h₂₁.integrableOn_norm ha hab)).add (h₂₂.integrableOn_norm ha hab)
    have hbound : ∀ t : ℝ,
        ‖blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)‖ ≤ ‖A₁₁ t‖ + ‖A₁₂ t‖ + ‖A₂₁ t‖ + ‖A₂₂ t‖ :=
      fun t ↦ norm_blockOp_le (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)
    refine hsum.mono' hmeas.norm (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound t

end BlockOperators
end WazewskiAndBlocks

/-! ### Decoupled Evolution Bounds (`\eqref{4}`) and Weight Integrals (`\eqref{weights_q_i}`) -/

section BoundsAndWeights

/-- Two-sided decoupled evolution operator norm bounds Eq. (4) (`\eqref{4}`) for `Ωᵢ(t, s)` on
`[τ, ∞)`:
* `‖Ωᵢ(t, s)‖ ≤ αᵢ(t) βᵢ(s)` for `τ ≤ s ≤ t` (forward propagation), and
* `‖Ωᵢ(t, s)‖ ≤ (γᵢ(t))⁻¹ (δᵢ(s))⁻¹` for `τ ≤ t ≤ s` (backward propagation),
with `αᵢ, βᵢ, γᵢ, δᵢ : ℝ → ℝ` continuous and strictly positive on `[τ, ∞)`. -/
@[expose] def IsDecoupledEvolutionBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (τ : ℝ) (A : ℝ → H →L[ℝ] H)
    (α β γ δ : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ici τ) ∧ ContinuousOn β (Ici τ) ∧
    ContinuousOn γ (Ici τ) ∧ ContinuousOn δ (Ici τ) ∧
    (∀ t : ℝ, τ ≤ t → 0 < α t ∧ 0 < β t ∧ 0 < γ t ∧ 0 < δ t) ∧
    (∀ t s : ℝ, τ ≤ s → s ≤ t → ‖evolutionOp A t s‖ ≤ α t * β s) ∧
    (∀ t s : ℝ, τ ≤ t → t ≤ s → ‖evolutionOp A t s‖ ≤ (γ t)⁻¹ * (δ s)⁻¹)

theorem isDecoupledEvolutionBound_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (τ : ℝ) (A : ℝ → H →L[ℝ] H) (α β γ δ : ℝ → ℝ) :
    IsDecoupledEvolutionBound τ A α β γ δ =
      (ContinuousOn α (Ici τ) ∧ ContinuousOn β (Ici τ) ∧
        ContinuousOn γ (Ici τ) ∧ ContinuousOn δ (Ici τ) ∧
        (∀ t : ℝ, τ ≤ t → 0 < α t ∧ 0 < β t ∧ 0 < γ t ∧ 0 < δ t) ∧
        (∀ t s : ℝ, τ ≤ s → s ≤ t → ‖evolutionOp A t s‖ ≤ α t * β s) ∧
        (∀ t s : ℝ, τ ≤ t → t ≤ s → ‖evolutionOp A t s‖ ≤ (γ t)⁻¹ * (δ s)⁻¹)) := rfl

@[simp, grind =]
theorem isDecoupledEvolutionBound_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (τ : ℝ) (A : ℝ → H →L[ℝ] H) (α β γ δ : ℝ → ℝ) :
    IsDecoupledEvolutionBound τ A α β γ δ ↔
      ContinuousOn α (Ici τ) ∧ ContinuousOn β (Ici τ) ∧
        ContinuousOn γ (Ici τ) ∧ ContinuousOn δ (Ici τ) ∧
        (∀ t : ℝ, τ ≤ t → 0 < α t ∧ 0 < β t ∧ 0 < γ t ∧ 0 < δ t) ∧
        (∀ t s : ℝ, τ ≤ s → s ≤ t → ‖evolutionOp A t s‖ ≤ α t * β s) ∧
        (∀ t s : ℝ, τ ≤ t → t ≤ s → ‖evolutionOp A t s‖ ≤ (γ t)⁻¹ * (δ s)⁻¹) := Iff.rfl

/-- Lower bound on `‖Ω(t, s) x‖` deduced from the backward bound of Eq. (4) and
`Ω(s, t) Ω(t, s) = I`: for `τ ≤ s ≤ t`, `γ(s) δ(t) ‖x‖ ≤ ‖Ω(t, s) x‖`. -/
theorem IsDecoupledEvolutionBound.norm_apply_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ} {A : ℝ → H →L[ℝ] H}
    {α β γ δ : ℝ → ℝ} (hA : IsLocBochnerIntegrableFrom τ A)
    (hB : IsDecoupledEvolutionBound τ A α β γ δ) {t s : ℝ} (hs : τ ≤ s) (hst : s ≤ t)
    (x : H) :
    γ s * δ t * ‖x‖ ≤ ‖evolutionOp A t s x‖ := by
  have hτt : τ ≤ t := hs.trans hst
  have hγs : 0 < γ s := (hB.2.2.2.2.1 s hs).2.2.1
  have hδt : 0 < δ t := (hB.2.2.2.2.1 t hτt).2.2.2
  have hback := hB.2.2.2.2.2.2 s t hs hst
  have hcancel : evolutionOp A s t (evolutionOp A t s x) = x :=
    congrArg (fun L : H →L[ℝ] H ↦ L x) (evolutionOp_comp_swap hA hτt hs)
  have hnorm : ‖x‖ ≤ (γ s)⁻¹ * (δ t)⁻¹ * ‖evolutionOp A t s x‖ := by
    calc ‖x‖ = ‖evolutionOp A s t (evolutionOp A t s x)‖ := by rw [hcancel]
      _ ≤ ‖evolutionOp A s t‖ * ‖evolutionOp A t s x‖ := (evolutionOp A s t).le_opNorm _
      _ ≤ ((γ s)⁻¹ * (δ t)⁻¹) * ‖evolutionOp A t s x‖ := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hnorm (mul_pos hγs hδt).le
  have hsimp : γ s * δ t * ((γ s)⁻¹ * (δ t)⁻¹ * ‖evolutionOp A t s x‖) = ‖evolutionOp A t s x‖ := by
    field_simp
  rwa [hsimp] at hmul

/-- **Reference instantiation of Eq. (4)** (`\eqref{4}`, `main.tex` line 219):
for any fixed `p ≥ τ`, setting `α(t) = ‖Ω(t, p)‖`, `β(s) = ‖Ω(p, s)‖`, `γ(t) = ‖Ω(t, p)‖⁻¹`,
`δ(s) = ‖Ω(p, s)‖⁻¹` realizes `IsDecoupledEvolutionBound τ A α β γ δ` whenever `Nontrivial H`. -/
theorem isDecoupledEvolutionBound_of_evolutionOp_ref {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {τ p : ℝ} (hp : τ ≤ p)
    {A : ℝ → H →L[ℝ] H} (hA : IsLocBochnerIntegrableFrom τ A) :
    IsDecoupledEvolutionBound τ A
      (fun t ↦ ‖evolutionOp A t p‖) (fun s ↦ ‖evolutionOp A p s‖)
      (fun t ↦ ‖evolutionOp A t p‖⁻¹) (fun s ↦ ‖evolutionOp A p s‖⁻¹) := by
  have hunit_pos : ∀ t s : ℝ, τ ≤ t → τ ≤ s → 0 < ‖evolutionOp A t s‖ := by
    intro t s ht hs
    have hinv : (evolutionOp A s t).comp (evolutionOp A t s) = 1 := evolutionOp_comp_swap hA ht hs
    have h1 : (1 : ℝ) ≤ ‖evolutionOp A s t‖ * ‖evolutionOp A t s‖ := by
      have hnid : ‖(1 : H →L[ℝ] H)‖ = 1 :=
        ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := H)
      calc (1 : ℝ) = ‖(1 : H →L[ℝ] H)‖ := hnid.symm
        _ = ‖(evolutionOp A s t).comp (evolutionOp A t s)‖ := by rw [hinv]
        _ ≤ ‖evolutionOp A s t‖ * ‖evolutionOp A t s‖ := ContinuousLinearMap.opNorm_comp_le _ _
    rcases le_or_gt ‖evolutionOp A t s‖ 0 with hle | hpos
    · have h0 : ‖evolutionOp A t s‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at h1
      linarith
    · exact hpos
  have hf_cont : ContinuousOn (fun t ↦ ‖evolutionOp A t p‖) (Ici τ) :=
    (continuousOn_evolutionOp_fst hA hp).norm
  have hb_cont : ContinuousOn (fun s ↦ ‖evolutionOp A p s‖) (Ici τ) :=
    (continuousOn_evolutionOp_snd hA hp).norm
  refine ⟨hf_cont, hb_cont, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf_cont.inv₀ fun t ht ↦ (hunit_pos t p ht hp).ne'
  · exact hb_cont.inv₀ fun s hs ↦ (hunit_pos p s hp hs).ne'
  · intro t ht
    exact ⟨hunit_pos t p ht hp, hunit_pos p t hp ht,
      inv_pos.mpr (hunit_pos t p ht hp), inv_pos.mpr (hunit_pos p t hp ht)⟩
  · intro t s hs hst
    calc ‖evolutionOp A t s‖
      _ = ‖(evolutionOp A t p).comp (evolutionOp A p s)‖ := by
          rw [evolutionOp_comp hA (hs.trans hst) hp hs]
      _ ≤ ‖evolutionOp A t p‖ * ‖evolutionOp A p s‖ := ContinuousLinearMap.opNorm_comp_le _ _
  · intro t s ht hts
    rw [inv_inv, inv_inv]
    calc ‖evolutionOp A t s‖
      _ = ‖(evolutionOp A t p).comp (evolutionOp A p s)‖ := by
          rw [evolutionOp_comp hA ht hp (ht.trans hts)]
      _ ≤ ‖evolutionOp A t p‖ * ‖evolutionOp A p s‖ := ContinuousLinearMap.opNorm_comp_le _ _

/-- An admissible weight function `ω : ℝ → ℝ` on `[τ, ∞)` is continuous and strictly positive on
`[τ, ∞)`. -/
@[expose] def IsAdmissibleWeight (τ : ℝ) (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici τ) ∧ ∀ t : ℝ, τ ≤ t → 0 < ω t

theorem isAdmissibleWeight_def (τ : ℝ) (ω : ℝ → ℝ) :
    IsAdmissibleWeight τ ω = (ContinuousOn ω (Ici τ) ∧ ∀ t : ℝ, τ ≤ t → 0 < ω t) := rfl

@[simp, grind =]
theorem isAdmissibleWeight_iff (τ : ℝ) (ω : ℝ → ℝ) :
    IsAdmissibleWeight τ ω ↔ ContinuousOn ω (Ici τ) ∧ ∀ t : ℝ, τ ≤ t → 0 < ω t := Iff.rfl

/-- Scalar weight integral (`\eqref{weights_q_i}`):
`φ_i(t) = γ_i(t)^2 ∫_{t}^{∞} q_i(s) δ_i(s)^2 ds`. -/
@[expose] noncomputable def phiWeight (q γ δ : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ t ^ 2 * ∫ s in Ioi t, q s * δ s ^ 2

theorem phiWeight_def (q γ δ : ℝ → ℝ) (t : ℝ) :
    phiWeight q γ δ t = γ t ^ 2 * ∫ s in Ioi t, q s * δ s ^ 2 := rfl

/-- Scalar weight integral (`\eqref{weights_q_i}`):
`g_i(t) = β_i(t)^2 ∫_{t}^{∞} q_i(s) α_i(s)^2 ds`. -/
@[expose] noncomputable def gWeight (q α β : ℝ → ℝ) (t : ℝ) : ℝ :=
  β t ^ 2 * ∫ s in Ioi t, q s * α s ^ 2

theorem gWeight_def (q α β : ℝ → ℝ) (t : ℝ) :
    gWeight q α β t = β t ^ 2 * ∫ s in Ioi t, q s * α s ^ 2 := rfl

/-- Strict positivity `0 < φ_i(t)` deduced automatically from `IsAdmissibleWeight`,
`IsDecoupledEvolutionBound`, and ray integrability of `q_i * δ_i^2`. -/
theorem phiWeight_pos_of_admissible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ t : ℝ} {q α β γ δ : ℝ → ℝ}
    {A : ℝ → H →L[ℝ] H} (hq : IsAdmissibleWeight τ q)
    (hB : IsDecoupledEvolutionBound τ A α β γ δ) (ht : τ ≤ t)
    (hint : IntegrableOn (fun s ↦ q s * δ s ^ 2) (Ioi t) volume) :
    0 < phiWeight q γ δ t := by
  rw [phiWeight_def]
  have hγt : 0 < γ t := (hB.2.2.2.2.1 t ht).2.2.1
  refine mul_pos (sq_pos_of_pos hγt) ?_
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi t), 0 ≤ q s * δ s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    exact mul_nonneg (hq.2 s (ht.trans hs.le)).le (sq_nonneg _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi t ⊆ (Function.support fun s ↦ q s * δ s ^ 2) ∩ Ioi t :=
    fun s (hs : t < s) ↦
      ⟨(mul_pos (hq.2 s (ht.trans hs.le))
        (sq_pos_of_pos (hB.2.2.2.2.1 s (ht.trans hs.le)).2.2.2)).ne', hs⟩
  exact lt_of_lt_of_le (by simp only [Real.volume_Ioi, ENNReal.zero_lt_top]) (measure_mono hsub)

end BoundsAndWeights

end Papers.arxiv_2503_09471
