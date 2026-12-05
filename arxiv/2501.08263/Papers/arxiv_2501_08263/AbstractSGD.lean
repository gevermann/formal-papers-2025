module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# General SGD Properties (Part 1: Setup and Lemmas 1–2 of Appendix B.2)

This module formalizes the abstract filtration-adapted oracle setup and Lemmas 1–2 of Appendix B.2
(`1_arxiv.tex:903-996`) on a real Hilbert space with a `𝒢 0`-measurable random `L`-smooth (and,
where needed, convex) gradient operator `grad ω` and martingale-difference stochastic oracle
`gStoch`. Lemmas 3–6 and `recursion_unrolling` live in `Papers.arxiv_2501_08263.AbstractSGDDiff`.

## Main declarations

- `Papers.arxiv_2501_08263.shiftFiltration`: time-shifted subfiltration `s ↦ ℱ (k₀ + s)`.
- `Papers.arxiv_2501_08263.AbstractGradOracle`, `Papers.arxiv_2501_08263.GradCocoercive`:
  filtration-adapted stochastic oracle and pointwise Baillon–Haddad cocoercivity predicates.
- `Papers.arxiv_2501_08263.sgdSeq`, `Papers.arxiv_2501_08263.detSeq`: stochastic and
  deterministic constant-stepsize GD sequences.
- `Papers.arxiv_2501_08263.sgd_one_step_grad_norm_sq_le`,
  `Papers.arxiv_2501_08263.sgd_grad_norm_sq_le`: Lemmas 1–2 of Appendix B.2.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section FiltrationAndOracle

/-- Time-shifted filtration `s ↦ ℱ (k₀ + s)` starting at step `k₀`. -/
@[expose] def shiftFiltration {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : MeasureTheory.Filtration ℕ m₀) (k₀ : ℕ) : MeasureTheory.Filtration ℕ m₀ where
  seq s := ℱ (k₀ + s)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_left h k₀)
  le' s := ℱ.le (k₀ + s)

/-- Coordinate evaluation of `shiftFiltration`. -/
@[simp]
theorem shiftFiltration_apply {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : MeasureTheory.Filtration ℕ m₀) (k₀ s : ℕ) :
    shiftFiltration ℱ k₀ s = ℱ (k₀ + s) :=
  rfl

/-- Abstract filtration-adapted stochastic gradient oracle with Lipschitz parameter `L` and
conditional variance bound `ρ²` (`1_arxiv.tex:905-918`). -/
structure AbstractGradOracle {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Measure[m₀] Ω) (𝒢 : MeasureTheory.Filtration ℕ m₀)
    (grad : Ω → H → H) (gStoch : ℕ → Ω → H → H) (L ρ : ℝ) : Prop where
  /-- Nonnegativity of smoothness constant `L`. -/
  L_nonneg : 0 ≤ L
  /-- Nonnegativity of standard-deviation bound `ρ`. -/
  rho_nonneg : 0 ≤ ρ
  /-- Global `L`-Lipschitzness of `grad ω`. -/
  grad_lipschitz : ∀ ω (y z : H), ‖grad ω y - grad ω z‖ ≤ L * ‖y - z‖
  /-- Evaluating `grad` on an `m`-measurable query (`𝒢 0 ≤ m ≤ m₀`) preserves `m`-strong
  measurability. -/
  grad_stronglyMeasurable : ∀ (m : MeasurableSpace Ω) (Y : Ω → H),
    𝒢 0 ≤ m → m ≤ m₀ → StronglyMeasurable[m] Y → StronglyMeasurable[m] (fun ω ↦ grad ω (Y ω))
  /-- `𝒢 (s + 1)`-measurability and `L²(P)` membership of oracle outputs on `𝒢 s` queries. -/
  oracle_memLp : ∀ (s : ℕ) (Y : Ω → H),
    StronglyMeasurable[𝒢 s] Y → MemLp Y 2 P →
      StronglyMeasurable[𝒢 (s + 1)] (fun ω ↦ gStoch s ω (Y ω)) ∧
        MemLp (fun ω ↦ gStoch s ω (Y ω)) 2 P
  /-- Unbiasedness of `gStoch s` given `𝒢 s`. -/
  unbiased : ∀ (s : ℕ) (Y : Ω → H),
    StronglyMeasurable[𝒢 s] Y → MemLp Y 2 P →
      P[fun ω ↦ gStoch s ω (Y ω) | 𝒢 s] =ᵐ[P] fun ω ↦ grad ω (Y ω)
  /-- Conditional bounded variance `𝔼[‖gStoch s (Y) - grad (Y)‖² | 𝒢 s] ≤ ρ²`. -/
  var_le : ∀ (s : ℕ) (Y : Ω → H),
    StronglyMeasurable[𝒢 s] Y → MemLp Y 2 P →
      P[fun ω ↦ ‖gStoch s ω (Y ω) - grad ω (Y ω)‖ ^ 2 | 𝒢 s] ≤ᵐ[P] fun _ ↦ ρ ^ 2

/-- Pointwise `(1 / L)`-cocoercivity (Baillon–Haddad form avoiding division by `L = 0`):
`‖grad ω y - grad ω z‖² ≤ L * ⟪grad ω y - grad ω z, y - z⟫_ℝ`. -/
@[expose] def GradCocoercive {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ) (grad : Ω → H → H) : Prop :=
  ∀ ω (y z : H), ‖grad ω y - grad ω z‖ ^ 2 ≤ L * ⟪grad ω y - grad ω z, y - z⟫_ℝ

/-- Shifting time by `k₀` preserves `AbstractGradOracle` with `shiftFiltration 𝒢 k₀`. -/
theorem AbstractGradOracle.shift {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure[m₀] Ω} {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (k₀ : ℕ) :
    AbstractGradOracle P (shiftFiltration 𝒢 k₀) grad (fun s ↦ gStoch (k₀ + s)) L ρ where
  L_nonneg := hor.L_nonneg
  rho_nonneg := hor.rho_nonneg
  grad_lipschitz := hor.grad_lipschitz
  grad_stronglyMeasurable m Y hm hm₀ hYm :=
    hor.grad_stronglyMeasurable m Y ((𝒢.mono (Nat.zero_le k₀)).trans hm) hm₀ hYm
  oracle_memLp s Y hYm hYlp := hor.oracle_memLp (k₀ + s) Y hYm hYlp
  unbiased s Y hYm hYlp := hor.unbiased (k₀ + s) Y hYm hYlp
  var_le s Y hYm hYlp := hor.var_le (k₀ + s) Y hYm hYlp

/-- Constant-stepsize stochastic gradient descent sequence (`1_arxiv.tex:980`). -/
@[expose] def sgdSeq {Ω H : Type*} [Sub H] [SMul ℝ H]
    (gStoch : ℕ → Ω → H → H) (γ : ℝ) (x₀ : Ω → H) : ℕ → Ω → H
  | 0, ω => x₀ ω
  | s + 1, ω => sgdSeq gStoch γ x₀ s ω - γ • gStoch s ω (sgdSeq gStoch γ x₀ s ω)

/-- Constant-stepsize deterministic gradient descent sequence (`1_arxiv.tex:1007`). -/
@[expose] def detSeq {Ω H : Type*} [Sub H] [SMul ℝ H]
    (grad : Ω → H → H) (γ : ℝ) (x₀ : Ω → H) : ℕ → Ω → H
  | 0, ω => x₀ ω
  | s + 1, ω => detSeq grad γ x₀ s ω - γ • grad ω (detSeq grad γ x₀ s ω)

/-- Base case for `sgdSeq`. -/
@[simp]
theorem sgdSeq_zero {Ω H : Type*} [Sub H] [SMul ℝ H]
    (gStoch : ℕ → Ω → H → H) (γ : ℝ) (x₀ : Ω → H) :
    sgdSeq gStoch γ x₀ 0 = x₀ := rfl

/-- Step equation for `sgdSeq`. -/
@[simp]
theorem sgdSeq_succ {Ω H : Type*} [Sub H] [SMul ℝ H]
    (gStoch : ℕ → Ω → H → H) (γ : ℝ) (x₀ : Ω → H) (s : ℕ) (ω : Ω) :
    sgdSeq gStoch γ x₀ (s + 1) ω =
      sgdSeq gStoch γ x₀ s ω - γ • gStoch s ω (sgdSeq gStoch γ x₀ s ω) := rfl

/-- Base case for `detSeq`. -/
@[simp]
theorem detSeq_zero {Ω H : Type*} [Sub H] [SMul ℝ H]
    (grad : Ω → H → H) (γ : ℝ) (x₀ : Ω → H) :
    detSeq grad γ x₀ 0 = x₀ := rfl

/-- Step equation for `detSeq`. -/
@[simp]
theorem detSeq_succ {Ω H : Type*} [Sub H] [SMul ℝ H]
    (grad : Ω → H → H) (γ : ℝ) (x₀ : Ω → H) (s : ℕ) (ω : Ω) :
    detSeq grad γ x₀ (s + 1) ω =
      detSeq grad γ x₀ s ω - γ • grad ω (detSeq grad γ x₀ s ω) := rfl

/-- Time-shift property `sgdSeq gStoch γ x₀ (k₀ + r) = sgdSeq (gStoch (k₀ + ·)) γ ... r`. -/
theorem sgdSeq_add {Ω H : Type*} [Sub H] [SMul ℝ H]
    (gStoch : ℕ → Ω → H → H) (γ : ℝ) (x₀ : Ω → H) (k₀ r : ℕ) :
    sgdSeq gStoch γ x₀ (k₀ + r) =
      sgdSeq (fun s ↦ gStoch (k₀ + s)) γ (sgdSeq gStoch γ x₀ k₀) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext ω
    rw [← Nat.add_assoc, sgdSeq_succ, sgdSeq_succ, ih]

/-- Telescoping difference `x₀ - sgdSeq gStoch γ x₀ t = γ • ∑_{s < t} gStoch s (x_s)`. -/
theorem sub_sgdSeq_eq_smul_sum {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (gStoch : ℕ → Ω → H → H) (γ : ℝ) (x₀ : Ω → H) (t : ℕ) (ω : Ω) :
    x₀ ω - sgdSeq gStoch γ x₀ t ω =
      γ • ∑ s ∈ Finset.range t, gStoch s ω (sgdSeq gStoch γ x₀ s ω) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, smul_add, sgdSeq_succ]
    have hsplit : x₀ ω - (sgdSeq gStoch γ x₀ t ω - γ • gStoch t ω (sgdSeq gStoch γ x₀ t ω)) =
        (x₀ ω - sgdSeq gStoch γ x₀ t ω) + γ • gStoch t ω (sgdSeq gStoch γ x₀ t ω) := by abel
    rw [hsplit, ih]

end FiltrationAndOracle

section Helpers

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrability of the pointwise inner product of two `L²(P)` functions. -/
theorem integrable_inner_of_memLp_two {X Y : Ω → H}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hY.toLp Y)).congr ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hXω hYω
  rw [hXω, hYω]

/-- Pointwise a.e. additivity of conditional expectation on `ℝ`-valued functions. -/
theorem condExp_add_apply (m : MeasurableSpace Ω)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    P[fun ω ↦ f ω + g ω | m] =ᵐ[P] fun ω ↦ P[f | m] ω + P[g | m] ω :=
  condExp_add hf hg m

/-- Pointwise a.e. scalar linearity of conditional expectation on `ℝ`-valued functions. -/
theorem condExp_smul_apply (m : MeasurableSpace Ω)
    (c : ℝ) (f : Ω → ℝ) :
    P[fun ω ↦ c * f ω | m] =ᵐ[P] fun ω ↦ c * P[f | m] ω :=
  condExp_smul c f m

/-- Pointwise a.e. finite-sum linearity of conditional expectation on `ℝ`-valued functions. -/
theorem condExp_finsetSum_apply (m : MeasurableSpace Ω)
    {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [heq]
  filter_upwards [condExp_finsetSum hf m] with ω hω
  simpa only [Finset.sum_apply] using hω

omit [InnerProductSpace ℝ H] in
/-- Finite sums of `m`-strongly measurable functions remain `m`-strongly measurable. -/
theorem stronglyMeasurable_finsetSum_apply {m : MeasurableSpace Ω}
    {κ : Type*} (s : Finset κ) (f : κ → Ω → H)
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [heq]
  exact Finset.sum_induction f (fun g ↦ StronglyMeasurable[m] g)
    (fun _ _ ha hb ↦ ha.add hb) stronglyMeasurable_const hf

omit [InnerProductSpace ℝ H] in
/-- Finite sums of `L²(P)` functions remain in `L²(P)`. -/
theorem memLp_finsetSum_apply {κ : Type*} (s : Finset κ) (f : κ → Ω → H)
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [heq]
  exact Finset.sum_induction f (fun g ↦ MemLp g 2 P)
    (fun _ _ ha hb ↦ ha.add hb) (MemLp.zero (p := 2)) hf

private lemma condExp_inner_of_stronglyMeasurable_right [CompleteSpace H] [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (_hm : m ≤ m₀) {X Z : Ω → H} (hX : MemLp X 2 P)
    (hZm : StronglyMeasurable[m] Z) (hZ : MemLp Z 2 P) :
    P[fun ω ↦ ⟪X ω, Z ω⟫_ℝ | m] =ᵐ[P] fun ω ↦ ⟪P[X | m] ω, Z ω⟫_ℝ := by
  have hint : Integrable (fun ω ↦ innerSL ℝ (X ω) (Z ω)) P :=
    integrable_inner_of_memLp_two hX hZ
  exact condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hZm hint
    (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))

/-- Conditional orthogonality of martingale differences `X - Y` against `m`-measurable `Z`. -/
theorem condExp_inner_sub_eq_zero [CompleteSpace H] [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {X Y Z : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hunb : P[X | m] =ᵐ[P] Y) (hYm : StronglyMeasurable[m] Y)
    (hZm : StronglyMeasurable[m] Z) (hZ : MemLp Z 2 P) :
    P[fun ω ↦ ⟪X ω - Y ω, Z ω⟫_ℝ | m] =ᵐ[P] 0 := by
  have hsub : MemLp (fun ω ↦ X ω - Y ω) 2 P := hX.sub hY
  have hce : P[fun ω ↦ X ω - Y ω | m] =ᵐ[P] 0 := by
    have h1 := condExp_sub (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))
      (memLp_one_iff_integrable.mp (hY.mono_exponent one_le_two)) m
    have h2 : P[Y | m] = Y :=
      condExp_of_stronglyMeasurable hm hYm
        (memLp_one_iff_integrable.mp (hY.mono_exponent one_le_two))
    have h1' : P[fun ω ↦ X ω - Y ω | m] =ᵐ[P] fun ω ↦ P[X | m] ω - P[Y | m] ω := h1
    filter_upwards [h1', hunb] with ω hω1 hω2
    have h2ω : P[Y | m] ω = Y ω := congrFun h2 ω
    simp only [Pi.zero_apply]
    rw [hω1, hω2, h2ω, sub_self]
  refine (condExp_inner_of_stronglyMeasurable_right hm hsub hZm hZ).trans ?_
  filter_upwards [hce] with ω hω
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, inner_zero_left]

omit [InnerProductSpace ℝ H] in
/-- Conditional expectation of `‖X‖²` given `m` when `X` is `m`-strongly measurable. -/
theorem condExp_norm_sq_of_stronglyMeasurable [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {X : Ω → H} (hXm : StronglyMeasurable[m] X)
    (hX : MemLp X 2 P) :
    P[fun ω ↦ ‖X ω‖ ^ 2 | m] = fun ω ↦ ‖X ω‖ ^ 2 :=
  condExp_of_stronglyMeasurable hm (by fun_prop) (hX.integrable_norm_pow two_ne_zero)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Tower-rule propagation of a constant upper bound on `P[f | m]` down to `m' ≤ m`. -/
theorem condExp_mono_const_le [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → ℝ} (_hf : Integrable f P) {c : ℝ} (hc : P[f | m] ≤ᵐ[P] fun _ ↦ c)
    {m' : MeasurableSpace Ω} (hm'm : m' ≤ m) (hm' : m' ≤ m₀) :
    P[f | m'] ≤ᵐ[P] fun _ ↦ c := by
  have h1 := (condExp_condExp_of_le (μ := P) (f := f) hm'm hm).symm
  have h2 := condExp_mono (m := m') integrable_condExp (integrable_const c) hc
  have h3 : P[fun _ : Ω ↦ c | m'] = fun _ ↦ c := condExp_const hm' c
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [h3] at hω2
  exact hω1.le.trans hω2

private lemma memLp_grad_of_memLp [CompleteSpace H]
    {𝒢 : MeasureTheory.Filtration ℕ m₀} {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) {x₀ : Ω → H}
    (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    {m : MeasurableSpace Ω} (hm0 : 𝒢 0 ≤ m) (hm : m ≤ m₀) {Y : Ω → H}
    (hYm : StronglyMeasurable[m] Y) (hYlp : MemLp Y 2 P) :
    MemLp (fun ω ↦ grad ω (Y ω)) 2 P := by
  have hg0 : MemLp (fun ω ↦ grad ω (x₀ ω)) 2 P := by
    have hor0 := (hor.oracle_memLp 0 x₀ hx₀m hx₀lp).2
    have hce : MemLp (P[fun ω ↦ gStoch 0 ω (x₀ ω) | 𝒢 0]) 2 P := hor0.condExp one_le_two
    exact hce.ae_eq (hor.unbiased 0 x₀ hx₀m hx₀lp)
  have hsm0 : StronglyMeasurable[m₀] (fun ω ↦ grad ω (Y ω)) :=
    (hor.grad_stronglyMeasurable m Y hm0 hm hYm).mono hm
  have hbound : MemLp (fun ω ↦ ‖grad ω (x₀ ω)‖ + L * ‖Y ω - x₀ ω‖) 2 P :=
    hg0.norm.add ((hYlp.sub hx₀lp).norm.const_mul L)
  refine hbound.mono' hsm0.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  calc
    ‖grad ω (Y ω)‖ = ‖grad ω (x₀ ω) + (grad ω (Y ω) - grad ω (x₀ ω))‖ := by abel_nf
    _ ≤ ‖grad ω (x₀ ω)‖ + ‖grad ω (Y ω) - grad ω (x₀ ω)‖ := norm_add_le _ _
    _ ≤ ‖grad ω (x₀ ω)‖ + L * ‖Y ω - x₀ ω‖ :=
      add_le_add_right (hor.grad_lipschitz ω (Y ω) (x₀ ω)) _

end Helpers

section AdaptednessAndMeasurability

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `sgdSeq` is `𝒢 s`-strongly measurable and `L²(P)`-integrable for every `s`, and its evaluated
gradient `grad · (sgdSeq ... s ·)` is `𝒢 s`-strongly measurable and `L²(P)`-integrable. -/
theorem sgdSeq_stronglyMeasurable_memLp {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (γ : ℝ)
    {x₀ : Ω → H} (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    ∀ s : ℕ,
      StronglyMeasurable[𝒢 s] (sgdSeq gStoch γ x₀ s) ∧
      MemLp (sgdSeq gStoch γ x₀ s) 2 P ∧
      StronglyMeasurable[𝒢 s] (fun ω ↦ grad ω (sgdSeq gStoch γ x₀ s ω)) ∧
      MemLp (fun ω ↦ grad ω (sgdSeq gStoch γ x₀ s ω)) 2 P
  | 0 => ⟨hx₀m, hx₀lp,
      hor.grad_stronglyMeasurable (𝒢 0) x₀ le_rfl (𝒢.le 0) hx₀m,
      memLp_grad_of_memLp hor hx₀m hx₀lp le_rfl (𝒢.le 0) hx₀m hx₀lp⟩
  | s + 1 => by
    obtain ⟨hsm, hslp, _, _⟩ := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
    have hg := hor.oracle_memLp s (sgdSeq gStoch γ x₀ s) hsm hslp
    have hsm' : StronglyMeasurable[𝒢 (s + 1)] (sgdSeq gStoch γ x₀ s) :=
      hsm.mono (𝒢.mono (Nat.le_succ s))
    have hnextm : StronglyMeasurable[𝒢 (s + 1)] (sgdSeq gStoch γ x₀ (s + 1)) :=
      hsm'.sub (hg.1.const_smul γ)
    have hnextlp : MemLp (sgdSeq gStoch γ x₀ (s + 1)) 2 P :=
      hslp.sub (hg.2.const_smul γ)
    refine ⟨hnextm, hnextlp,
      hor.grad_stronglyMeasurable (𝒢 (s + 1)) _ (𝒢.mono (Nat.zero_le (s + 1))) (𝒢.le (s + 1))
        hnextm,
      memLp_grad_of_memLp hor hx₀m hx₀lp (𝒢.mono (Nat.zero_le (s + 1))) (𝒢.le (s + 1))
        hnextm hnextlp⟩

/-- Deterministic `detSeq` is `𝒢 0`-strongly measurable and `L²(P)`-integrable for every `s`,
as is `grad · (detSeq ... s ·)`. -/
theorem detSeq_stronglyMeasurable_memLp {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (γ : ℝ)
    {x₀ : Ω → H} (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    ∀ s : ℕ,
      StronglyMeasurable[𝒢 0] (detSeq grad γ x₀ s) ∧
      MemLp (detSeq grad γ x₀ s) 2 P ∧
      StronglyMeasurable[𝒢 0] (fun ω ↦ grad ω (detSeq grad γ x₀ s ω)) ∧
      MemLp (fun ω ↦ grad ω (detSeq grad γ x₀ s ω)) 2 P
  | 0 => ⟨hx₀m, hx₀lp,
      hor.grad_stronglyMeasurable (𝒢 0) x₀ le_rfl (𝒢.le 0) hx₀m,
      memLp_grad_of_memLp hor hx₀m hx₀lp le_rfl (𝒢.le 0) hx₀m hx₀lp⟩
  | s + 1 => by
    obtain ⟨hsm, hslp, hgm, hglp⟩ := detSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
    have hnextm : StronglyMeasurable[𝒢 0] (detSeq grad γ x₀ (s + 1)) :=
      hsm.sub (hgm.const_smul γ)
    have hnextlp : MemLp (detSeq grad γ x₀ (s + 1)) 2 P :=
      hslp.sub (hglp.const_smul γ)
    refine ⟨hnextm, hnextlp,
      hor.grad_stronglyMeasurable (𝒢 0) _ le_rfl (𝒢.le 0) hnextm,
      memLp_grad_of_memLp hor hx₀m hx₀lp le_rfl (𝒢.le 0) hnextm hnextlp⟩

end AdaptednessAndMeasurability

section AppendixB2Lemmas

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure P]

/-- **Appendix B.2, Lemma 1** (`lemma:stochastic-gradient-descent-grad-norm-bound-abstract-version`,
`1_arxiv.tex:920-928`): for one SGD step `y = x₀ - γ • gStoch 0 x₀` of a convex `L`-smooth
objective with `0 < γ` and `γ * L ≤ 2`,
`𝔼[‖grad (y)‖² | 𝒢 0] ≤ ‖grad (x₀)‖² + 2 γ L ρ²`. -/
theorem sgd_one_step_grad_norm_sq_le {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (hcoco : GradCocoercive L grad)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    {x₀ : Ω → H} (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ 1 ω)‖ ^ 2 | 𝒢 0] ≤ᵐ[P]
      fun ω ↦ ‖grad ω (x₀ ω)‖ ^ 2 + 2 * γ * L * ρ ^ 2 := by
  have hx0 := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp 0
  have hx1 := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp 1
  have hdet1 := detSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp 1
  have hor0 := hor.oracle_memLp 0 x₀ hx₀m hx₀lp
  let gx : Ω → H := fun ω ↦ grad ω (x₀ ω)
  let gy : Ω → H := fun ω ↦ grad ω (sgdSeq gStoch γ x₀ 1 ω)
  let g0 : Ω → H := fun ω ↦ gStoch 0 ω (x₀ ω)
  let gdet : Ω → H := fun ω ↦ grad ω (detSeq grad γ x₀ 1 ω)
  have hgm_x : StronglyMeasurable[𝒢 0] gx := hx0.2.2.1
  have hglp_x : MemLp gx 2 P := hx0.2.2.2
  have hglp_y : MemLp gy 2 P := hx1.2.2.2
  have hgm_det : StronglyMeasurable[𝒢 0] gdet := hdet1.2.2.1
  have hglp_det : MemLp gdet 2 P := hdet1.2.2.2
  have hunb0 := hor.unbiased 0 x₀ hx₀m hx₀lp
  rcases hor.L_nonneg.eq_or_lt with hL0 | hLpos
  · have hgy_eq : gy = gx := by
      ext ω
      have hl := hor.grad_lipschitz ω (sgdSeq gStoch γ x₀ 1 ω) (x₀ ω)
      rw [← hL0, zero_mul] at hl
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)
    have hce : P[fun ω ↦ ‖gy ω‖ ^ 2 | 𝒢 0] = fun ω ↦ ‖gx ω‖ ^ 2 := by
      rw [hgy_eq]
      exact condExp_norm_sq_of_stronglyMeasurable (𝒢.le 0) hgm_x hglp_x
    filter_upwards with ω
    rw [hce, ← hL0]
    simp [gx]
  · have hpt : ∀ ω, ‖gy ω‖ ^ 2 ≤
        ‖gx ω‖ ^ 2 + 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ +
          2 * γ * L * ‖g0 ω - gx ω‖ ^ 2 + 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ := by
      intro ω
      have hcb := hcoco ω (x₀ ω) (sgdSeq gStoch γ x₀ 1 ω)
      have hxsub : x₀ ω - sgdSeq gStoch γ x₀ 1 ω = γ • g0 ω := by
        simp [sgdSeq_succ, sgdSeq_zero, g0]
      have hnn : 0 ≤ ⟪gx ω - gy ω, x₀ ω - sgdSeq gStoch γ x₀ 1 ω⟫_ℝ :=
        nonneg_of_mul_nonneg_right ((sq_nonneg ‖gx ω - gy ω‖).trans hcb) hLpos
      have hkey : (γ / 2) * ‖gx ω - gy ω‖ ^ 2 ≤ ⟪gx ω - gy ω, γ • g0 ω⟫_ℝ := by
        have h1 : (γ / 2) * L ≤ 1 := by linarith
        calc
          (γ / 2) * ‖gx ω - gy ω‖ ^ 2
              ≤ ((γ / 2) * L) * ⟪gx ω - gy ω, x₀ ω - sgdSeq gStoch γ x₀ 1 ω⟫_ℝ := by
                have hcb' : ‖gx ω - gy ω‖ ^ 2 ≤
                    L * ⟪gx ω - gy ω, x₀ ω - sgdSeq gStoch γ x₀ 1 ω⟫_ℝ := hcb
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hcb' (by positivity : 0 ≤ γ / 2)
          _ ≤ 1 * ⟪gx ω - gy ω, x₀ ω - sgdSeq gStoch γ x₀ 1 ω⟫_ℝ :=
                mul_le_mul_of_nonneg_right h1 hnn
          _ = ⟪gx ω - gy ω, γ • g0 ω⟫_ℝ := by rw [one_mul, hxsub]
      rw [real_inner_smul_right] at hkey
      have hdiv : ‖gx ω - gy ω‖ ^ 2 ≤ 2 * ⟪g0 ω, gx ω - gy ω⟫_ℝ := by
        rw [real_inner_comm] at hkey
        nlinarith
      have hnorm : ‖gy ω‖ ^ 2 = ‖gx ω‖ ^ 2 + ‖gx ω - gy ω‖ ^ 2 - 2 * ⟪gx ω, gx ω - gy ω⟫_ℝ := by
        calc
          ‖gy ω‖ ^ 2 = ‖gx ω - (gx ω - gy ω)‖ ^ 2 := by congr 1; abel_nf
          _ = ‖gx ω‖ ^ 2 - 2 * ⟪gx ω, gx ω - gy ω⟫_ℝ + ‖gx ω - gy ω‖ ^ 2 := norm_sub_sq_real _ _
          _ = ‖gx ω‖ ^ 2 + ‖gx ω - gy ω‖ ^ 2 - 2 * ⟪gx ω, gx ω - gy ω⟫_ℝ := by ring
      have hstep : ‖gy ω‖ ^ 2 ≤
          ‖gx ω‖ ^ 2 + 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ + 2 * ⟪gx ω - g0 ω, gy ω⟫_ℝ := by
        have hsub : ⟪g0 ω, gx ω - gy ω⟫_ℝ - ⟪gx ω, gx ω - gy ω⟫_ℝ =
            ⟪g0 ω - gx ω, gx ω⟫_ℝ + ⟪gx ω - g0 ω, gy ω⟫_ℝ := by
          rw [← inner_sub_left, inner_sub_right, show g0 ω - gx ω = -(gx ω - g0 ω) by abel,
            inner_neg_left, inner_neg_left]
          ring
        linarith
      have hcs : ⟪gx ω - g0 ω, gy ω - gdet ω⟫_ℝ ≤ γ * L * ‖g0 ω - gx ω‖ ^ 2 := by
        have hlip := hor.grad_lipschitz ω (sgdSeq gStoch γ x₀ 1 ω) (detSeq grad γ x₀ 1 ω)
        have hdiff : sgdSeq gStoch γ x₀ 1 ω - detSeq grad γ x₀ 1 ω = γ • (gx ω - g0 ω) := by
          simp only [sgdSeq_succ, sgdSeq_zero, detSeq_succ, detSeq_zero, g0, gx]
          rw [smul_sub]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg hγ.le] at hlip
        calc
          ⟪gx ω - g0 ω, gy ω - gdet ω⟫_ℝ
              ≤ ‖gx ω - g0 ω‖ * ‖gy ω - gdet ω‖ := real_inner_le_norm _ _
          _ ≤ ‖gx ω - g0 ω‖ * (L * (γ * ‖gx ω - g0 ω‖)) :=
                mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
          _ = γ * L * ‖g0 ω - gx ω‖ ^ 2 := by
                rw [norm_sub_rev (g0 ω) (gx ω)]
                ring
      have hsplit2 : ⟪gx ω - g0 ω, gy ω⟫_ℝ =
          ⟪gx ω - g0 ω, gy ω - gdet ω⟫_ℝ + ⟪gx ω - g0 ω, gdet ω⟫_ℝ := by
        rw [← inner_add_right, sub_add_cancel]
      linarith
    have hint_gy : Integrable (fun ω ↦ ‖gy ω‖ ^ 2) P := hglp_y.integrable_norm_pow two_ne_zero
    have hint_gx : Integrable (fun ω ↦ ‖gx ω‖ ^ 2) P := hglp_x.integrable_norm_pow two_ne_zero
    have hint_i1 : Integrable (fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two (hor0.2.sub hglp_x) hglp_x).const_mul 2
    have hint_var : Integrable (fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2) P :=
      ((hor0.2.sub hglp_x).integrable_norm_pow two_ne_zero).const_mul _
    have hint_i2 : Integrable (fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two (hglp_x.sub hor0.2) hglp_det).const_mul 2
    have hce_mono := condExp_mono (m := 𝒢 0) hint_gy
      (((hint_gx.add hint_i1).add hint_var).add hint_i2) (ae_of_all P hpt)
    have hce_gx : P[fun ω ↦ ‖gx ω‖ ^ 2 | 𝒢 0] = fun ω ↦ ‖gx ω‖ ^ 2 :=
      condExp_norm_sq_of_stronglyMeasurable (𝒢.le 0) hgm_x hglp_x
    have hce_i1 : P[fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ | 𝒢 0] =ᵐ[P] 0 := by
      have h0 := condExp_inner_sub_eq_zero (𝒢.le 0) hor0.2 hglp_x hunb0 hgm_x hgm_x hglp_x
      have hsm := condExp_smul_apply (P := P) (𝒢 0) 2 (fun ω ↦ ⟪g0 ω - gx ω, gx ω⟫_ℝ)
      filter_upwards [hsm, h0] with ω hω1 hω2
      simp only [Pi.zero_apply] at hω2 ⊢
      rw [hω1, hω2, mul_zero]
    have hce_i2 : P[fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ | 𝒢 0] =ᵐ[P] 0 := by
      have h0 := condExp_inner_sub_eq_zero (𝒢.le 0) hor0.2 hglp_x hunb0 hgm_x hgm_det hglp_det
      have hneg : (fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ) =
          fun ω ↦ (-2 : ℝ) * ⟪g0 ω - gx ω, gdet ω⟫_ℝ := by
        ext ω
        rw [show gx ω - g0 ω = -(g0 ω - gx ω) by abel, inner_neg_left]
        ring
      rw [hneg]
      filter_upwards [condExp_smul_apply (P := P) (𝒢 0) (-2)
        (fun ω ↦ ⟪g0 ω - gx ω, gdet ω⟫_ℝ), h0] with ω hω1 hω2
      simp only [Pi.zero_apply] at hω2 ⊢
      rw [hω1, hω2, mul_zero]
    have hce_var : P[fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P]
        fun _ ↦ 2 * γ * L * ρ ^ 2 := by
      have hsm := condExp_smul_apply (P := P) (𝒢 0) (2 * γ * L) (fun ω ↦ ‖g0 ω - gx ω‖ ^ 2)
      have hv := hor.var_le 0 x₀ hx₀m hx₀lp
      filter_upwards [hsm, hv] with ω hω1 hω2
      rw [hω1]
      exact mul_le_mul_of_nonneg_left hω2 (by positivity)
    have hadd1 := condExp_add_apply (P := P) (𝒢 0) ((hint_gx.add hint_i1).add hint_var) hint_i2
    have hadd2 := condExp_add_apply (P := P) (𝒢 0) (hint_gx.add hint_i1) hint_var
    have hadd3 := condExp_add_apply (P := P) (𝒢 0) hint_gx hint_i1
    filter_upwards [hce_mono, hadd1, hadd2, hadd3, hce_i1, hce_i2, hce_var] with
      ω hm ha1 ha2 ha3 hi1 hi2 hv
    simp only [Pi.zero_apply] at hi1 hi2
    have ha1' : P[(((fun ω ↦ ‖gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ) +
          fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ | 𝒢 0] ω =
        P[((fun ω ↦ ‖gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ) +
            fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2 | 𝒢 0] ω +
          P[fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ | 𝒢 0] ω := ha1
    have ha2' : P[((fun ω ↦ ‖gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ) +
          fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2 | 𝒢 0] ω =
        P[(fun ω ↦ ‖gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ | 𝒢 0] ω +
          P[fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2 | 𝒢 0] ω := ha2
    have ha3' : P[(fun ω ↦ ‖gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ | 𝒢 0] ω =
        P[fun ω ↦ ‖gx ω‖ ^ 2 | 𝒢 0] ω +
          P[fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ | 𝒢 0] ω := ha3
    have hce_gxω : P[fun ω ↦ ‖gx ω‖ ^ 2 | 𝒢 0] ω = ‖gx ω‖ ^ 2 := congrFun hce_gx ω
    calc
      P[fun ω ↦ ‖gy ω‖ ^ 2 | 𝒢 0] ω
          ≤ P[(((fun ω ↦ ‖gx ω‖ ^ 2) + fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ) +
              fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2) +
              fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ | 𝒢 0] ω := hm
      _ = P[fun ω ↦ ‖gx ω‖ ^ 2 | 𝒢 0] ω + P[fun ω ↦ 2 * ⟪g0 ω - gx ω, gx ω⟫_ℝ | 𝒢 0] ω +
            P[fun ω ↦ 2 * γ * L * ‖g0 ω - gx ω‖ ^ 2 | 𝒢 0] ω +
            P[fun ω ↦ 2 * ⟪gx ω - g0 ω, gdet ω⟫_ℝ | 𝒢 0] ω := by rw [ha1', ha2', ha3']
      _ ≤ ‖gx ω‖ ^ 2 + 2 * γ * L * ρ ^ 2 := by rw [hce_gxω, hi1, hi2]; linarith

/-- **Appendix B.2, Lemma 2**
(`lemma:stochastic-gradient-descent-grad-norm-bound-abstract-version-for-skipped-iterates`,
`1_arxiv.tex:974-988`): for all `s`,
`𝔼[‖grad (x_s)‖² | 𝒢 0] ≤ ‖grad (x₀)‖² + 2 s γ L ρ²`. -/
theorem sgd_grad_norm_sq_le {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (hcoco : GradCocoercive L grad)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    {x₀ : Ω → H} (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    ∀ s : ℕ,
      P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 | 𝒢 0] ≤ᵐ[P]
        fun ω ↦ ‖grad ω (x₀ ω)‖ ^ 2 + 2 * (s : ℝ) * γ * L * ρ ^ 2
  | 0 => by
    have hx0 := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp 0
    have hce := condExp_norm_sq_of_stronglyMeasurable (𝒢.le 0) hx0.2.2.1 hx0.2.2.2
    filter_upwards with ω
    simp only [sgdSeq_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact (congrFun hce ω).le
  | s + 1 => by
    have ih := sgd_grad_norm_sq_le hor hcoco hγ hγL hx₀m hx₀lp s
    have hxs := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
    have hxs1 := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp (s + 1)
    have hshift := sgd_one_step_grad_norm_sq_le (hor.shift s) hcoco hγ hγL hxs.1 hxs.2.1
    have hstep_eq : sgdSeq (fun r ↦ gStoch (s + r)) γ (sgdSeq gStoch γ x₀ s) 1 =
        sgdSeq gStoch γ x₀ (s + 1) := by
      simpa using (sgdSeq_add gStoch γ x₀ s 1).symm
    rw [hstep_eq] at hshift
    have htower := condExp_condExp_of_le (μ := P) (m₁ := 𝒢 0) (m₂ := 𝒢 s)
      (f := fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ (s + 1) ω)‖ ^ 2)
      (𝒢.mono (Nat.zero_le s)) (𝒢.le s)
    have hint_s : Integrable (fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2) P :=
      hxs.2.2.2.integrable_norm_pow two_ne_zero
    have hmono := condExp_mono (m := 𝒢 0) (integrable_condExp (μ := P) (m := 𝒢 s))
      (hint_s.add (integrable_const (2 * γ * L * ρ ^ 2))) hshift
    have hadd := condExp_add_apply (P := P) (𝒢 0) hint_s (integrable_const (2 * γ * L * ρ ^ 2))
    have hconst : P[fun _ : Ω ↦ 2 * γ * L * ρ ^ 2 | 𝒢 0] = fun _ ↦ 2 * γ * L * ρ ^ 2 :=
      condExp_const (𝒢.le 0) _
    filter_upwards [htower, hmono, hadd, ih] with ω ht hm ha hih
    have hm' : P[P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ (s + 1) ω)‖ ^ 2 | 𝒢 s] | 𝒢 0] ω ≤
        P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 + 2 * γ * L * ρ ^ 2 | 𝒢 0] ω := hm
    have hle : P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ (s + 1) ω)‖ ^ 2 | 𝒢 0] ω ≤
        P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 | 𝒢 0] ω + 2 * γ * L * ρ ^ 2 := by
      calc
        P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ (s + 1) ω)‖ ^ 2 | 𝒢 0] ω
            = P[P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ (s + 1) ω)‖ ^ 2 | 𝒢 s] | 𝒢 0] ω := ht.symm
        _ ≤ P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 + 2 * γ * L * ρ ^ 2 | 𝒢 0] ω := hm'
        _ = P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 | 𝒢 0] ω + 2 * γ * L * ρ ^ 2 := by
              rw [ha, hconst]
    push_cast
    linarith

end AppendixB2Lemmas

end Papers.arxiv_2501_08263

end
