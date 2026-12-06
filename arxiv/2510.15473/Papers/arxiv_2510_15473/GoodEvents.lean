module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.CollisionEvents
public import Papers.arxiv_2510_15473.Concentration
public import Papers.arxiv_2510_15473.HeightProcess
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Section 5.1 (Part 2): Good Mixing Events and Future Collision Expectations

Formalizes Definition 4 (`Camera-Ready-arXiv-long.tex:1537-1551`), future collision weights
`avgCollisionWeight`, and past/future measurability and independence tools from Section 5.1 of
`arXiv:2510.15473v1`:
1. Future conditional expected collision count `condFutCollisionExp` given the milestone
   configuration and local mixing event `\Gamma_\ell^{(e(k))}(u)`, together with the averaged
   collision weights `avgCollisionWeight` (`avgCollisionWeight_props`, `condFutCollisionExp_le`).
2. Events `goodEventL` (`\cL^{(e(k))}(u)`), `goodEventEAt` (`\cE^{(e(k))}(u)`), and
   `goodEventE` (`\cE^{(e(k))}`), with `processFiltration` measurability.

All proofs use standard Lean axioms only.

## Source note

* In Definition 4 (`Camera-Ready-arXiv-long.tex:1537-1551`), `\cL^{(e(k))}(u)` conditions on
  `cfg^{(e(k-1))}` (equivalently `\mathfrak{F}^{(e(k-1))}`) and requires the bound for every
  token `i` located at `u` at round `e(k-1)`, which keeps `\cL^{(e(k))}(u)`
  `\mathfrak{F}^{(e(k-1))}`-measurable and makes Claim 1 (`Camera-Ready-arXiv-long.tex:1723-1730`)
  and Claim 3 (`Camera-Ready-arXiv-long.tex:1853-1861`) hold unconditionally.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section FutureCollisionAndWeights

/-- Future conditional expected collision count of token `i` after `τl` rounds starting from
configuration `cfg₁` at time `t₁`, conditioned on `gammaLocal M τl (t₁ + τl) u`. -/
noncomputable def condFutCollisionExp {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (P : Measure Ω)
    (τl t₁ : ℕ) (u : V) (cfg₁ : TokenConfig V T) (i : T) : ℝ :=
  ∫ ω, (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hM (t₁ + s) ω)
    (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ) ∂(P[|gammaLocal M τl (t₁ + τl) u])

/-- Definitional unfolding of `condFutCollisionExp`. -/
theorem condFutCollisionExp_def {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (P : Measure Ω)
    (τl t₁ : ℕ) (u : V) (cfg₁ : TokenConfig V T) (i : T) :
    condFutCollisionExp M hM coins P τl t₁ u cfg₁ i =
      ∫ ω, (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hM (t₁ + s) ω)
        (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ)
        ∂(P[|gammaLocal M τl (t₁ + τl) u]) := by rfl

/-- Averaged collision weights `a_w` conditioned on `gammaLocal M τl (t₁ + τl) u`. -/
noncomputable def avgCollisionWeight {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (P : Measure Ω)
    (τl t₁ : ℕ) (u w : V) : ℝ :=
  ∫ ω, ∑ v : V,
    matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
    matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v
    ∂(P[|gammaLocal M τl (t₁ + τl) u])

/-- Definitional unfolding of `avgCollisionWeight`. -/
theorem avgCollisionWeight_def {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (P : Measure Ω)
    (τl t₁ : ℕ) (u w : V) :
    avgCollisionWeight M P τl t₁ u w =
      ∫ ω, ∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v
        ∂(P[|gammaLocal M τl (t₁ + τl) u]) := by rfl

/-- Congruence of `matrixProd A a b` when factors agree on `[a, b]`. -/
theorem matrixProd_congr_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (A₁ A₂ : ℕ → Matrix V V ℝ) {a b : ℕ}
    (h : ∀ s, a ≤ s → s ≤ b → A₁ s = A₂ s) :
    matrixProd A₁ a b = matrixProd A₂ a b := by
  by_cases hab : a ≤ b
  · simp only [matrixProd_def, hab, ↓reduceIte]
    suffices ∀ len : ℕ, a + len ≤ b + 1 →
        matrixProdFrom A₁ a len = matrixProdFrom A₂ a len by
      exact this (b - a + 1) (by omega)
    intro len hlen
    induction len with
    | zero => simp
    | succ len ih =>
      rw [matrixProdFrom_succ, matrixProdFrom_succ, ih (by omega),
        h (a + len) (by omega) (by omega)]
  · simp [matrixProd_def, hab]

private lemma finite_subgraph_ge {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurable_of_finite_subgraph {V ι : Type*} [Finite V] [Finite ι]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {β : Type*} [MeasurableSpace β] (φ : (ι → Subgraph G) → β) : Measurable φ := by
  have := finite_subgraph_ge G
  exact fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma measurable_matrixProd_entry {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hmM : ∀ t, Measurable (M t))
    (t₁ τl : ℕ) (u v : V) :
    Measurable (fun ω ↦ matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v) := by
  have := finite_subgraph_ge G
  let extM (f : Finset.Icc 1 τl → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : s ∈ Finset.Icc 1 τl then f ⟨s, hs⟩ else ⊥
  have heq : (fun ω ↦ matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v) =
      (fun f : Finset.Icc 1 τl → Subgraph G ↦
        matrixProd (fun s ↦ balancingMatrix (extM f s)) 1 τl u v) ∘
      (fun ω (j : Finset.Icc 1 τl) ↦ M (t₁ + j.1) ω) := by
    ext ω
    rw [Function.comp_apply]
    have hmp := matrixProd_congr_Icc
      (fun s ↦ balancingMatrix (M (t₁ + s) ω))
      (fun s ↦ balancingMatrix (extM (fun j ↦ M (t₁ + j.1) ω) s))
      (a := 1) (b := τl) fun s hs1 hs2 ↦ by
        have hmem : s ∈ Finset.Icc 1 τl := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
        simp only [extM, hmem, ↓reduceDIte]
    rw [hmp]
  rw [heq]
  exact (measurable_of_finite_subgraph _).comp (Measurable.of_eval fun j ↦ hmM (t₁ + j.1))

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  let m := ∫ ω, g ω ∂μ
  have hnn : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have heq : ∫ ω, (g ω - m) ^ 2 ∂μ = (∫ ω, g ω ^ 2 ∂μ) - m ^ 2 := by
    calc ∫ ω, (g ω - m) ^ 2 ∂μ
        = ∫ ω, (g ω ^ 2 - 2 * m * g ω) + m ^ 2 ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      _ = (∫ ω, g ω ^ 2 - 2 * m * g ω ∂μ) + ∫ _ : Ω, m ^ 2 ∂μ :=
          integral_add (hg2.sub (hg.const_mul (2 * m))) (integrable_const _)
      _ = ((∫ ω, g ω ^ 2 ∂μ) - ∫ ω, (2 * m) * g ω ∂μ) + m ^ 2 := by
          rw [integral_sub hg2 (hg.const_mul (2 * m)), integral_const, smul_eq_mul,
            show μ.real Set.univ = 1 by simp [measureReal_def], one_mul]
      _ = (∫ ω, g ω ^ 2 ∂μ) - m ^ 2 := by
          rw [integral_const_mul]; change _ - 2 * m * m + m ^ 2 = _; ring
  linarith

/-- Properties of `avgCollisionWeight`: nonnegativity, sum `1`, and `ℓ₂` bound `≤ (log n)^(-10)`
when `P (gammaLocal M τl (t₁ + τl) u) ≠ 0`. -/
theorem avgCollisionWeight_props {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    (hM : ∀ t ω, (M t ω).IsMatching) (hmM : ∀ t, Measurable (M t))
    {P : Measure Ω} [IsProbabilityMeasure P] (τl t₁ : ℕ) (u : V)
    (hPl : P (gammaLocal M τl (t₁ + τl) u) ≠ 0) :
    let a := avgCollisionWeight M P τl t₁ u
    (∀ w : V, 0 ≤ a w) ∧
    (∑ w : V, a w = 1) ∧
    (∑ w : V, a w ^ 2 ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹) := by
  classical
  intro a
  let Γ := gammaLocal M τl (t₁ + τl) u
  let μ := P[|Γ]
  have hμ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hPl
  let f : V → Ω → ℝ := fun w ω ↦ ∑ v : V,
    matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
    matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v
  have hA_ds (ω : Ω) :
      matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM _ ω)) 1 τl
  have hf_nn (w : V) (ω : Ω) : 0 ≤ f w ω :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic (hA_ds ω))
      (nonneg_of_mem_doublyStochastic (hA_ds ω))
  have hf_le1 (w : V) (ω : Ω) : f w ω ≤ 1 := by
    calc f w ω ≤ ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v * 1 :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
            (le_one_of_mem_doublyStochastic (hA_ds ω))
            (nonneg_of_mem_doublyStochastic (hA_ds ω))
      _ = 1 := by simp [sum_row_of_mem_doublyStochastic (hA_ds ω) u]
  have hf_meas (w : V) : Measurable (f w) :=
    Finset.measurable_fun_sum _ fun v _ ↦
      (measurable_matrixProd_entry hmM t₁ τl u v).mul
        (measurable_matrixProd_entry hmM t₁ τl w v)
  have hf_int (w : V) : Integrable (f w) μ :=
    Integrable.of_bound (hf_meas w).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn w ω)]; exact hf_le1 w ω)
  have hf2_int (w : V) : Integrable (fun ω ↦ f w ω ^ 2) μ :=
    Integrable.of_bound ((hf_meas w).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (pow_le_one₀ (hf_nn w ω) (hf_le1 w ω)))
  have hsum_f (ω : Ω) : ∑ w : V, f w ω = 1 := by
    simp only [f]
    rw [Finset.sum_comm]
    calc ∑ v : V, ∑ w : V,
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v
        = ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
            ∑ w : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v :=
          Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [sum_col_of_mem_doublyStochastic (hA_ds ω) v, mul_one]
      _ = 1 := sum_row_of_mem_doublyStochastic (hA_ds ω) u
  have hl2 (ω : Ω) (hω : ω ∈ Γ) : ∑ w : V, f w ω ^ 2 ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
    let A := matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl
    have hA_eq : A = matrixProd (fun s ↦ balancingMatrix (M s ω)) (t₁ + 1) (t₁ + τl) :=
      matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) t₁ 1 τl
    have hΓ : rowNormSq A u ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
      rw [hA_eq]
      simpa [Γ, gammaLocal_def, Nat.add_sub_cancel] using hω
    have hstep := sum_vecMul_sq_le_of_mem_doublyStochastic
      (transpose_mem_doublyStochastic_iff.mpr (hA_ds ω)) (fun v ↦ A u v)
    refine hstep.trans' ?_ |>.trans (by simpa [rowNormSq_apply] using hΓ)
    refine le_of_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
    simp [f, Matrix.vecMul, dotProduct, A]
  refine ⟨fun w ↦ integral_nonneg (hf_nn w), ?_, ?_⟩
  · change ∑ w : V, ∫ ω, f w ω ∂μ = 1
    rw [← integral_finsetSum _ fun w _ ↦ hf_int w]
    simp_rw [hsum_f]
    simp [measureReal_def]
  · change ∑ w : V, (∫ ω, f w ω ∂μ) ^ 2 ≤ _
    have h1 : ∑ w : V, (∫ ω, f w ω ∂μ) ^ 2 ≤ ∑ w : V, ∫ ω, f w ω ^ 2 ∂μ :=
      Finset.sum_le_sum fun w _ ↦ sq_integral_le_integral_sq (hf_int w) (hf2_int w)
    have h2 : ∑ w : V, ∫ ω, f w ω ^ 2 ∂μ = ∫ ω, ∑ w : V, f w ω ^ 2 ∂μ :=
      (integral_finsetSum _ fun w _ ↦ hf2_int w).symm
    have hΓ_ae : ∀ᵐ ω ∂μ, ω ∈ Γ := by
      have hmΓ : MeasurableSet Γ :=
        (processFiltration_le hmM (fun _ _ _ ↦ measurable_const (a := false)) (t₁ + τl)) _
          (measurableSet_processFiltration_gammaLocal M (fun _ _ _ _ ↦ false) τl (t₁ + τl) u)
      rw [ae_iff, cond_apply hmΓ, show Γ ∩ {a | a ∉ Γ} = ∅ by ext; simp, measure_empty, mul_zero]
    have h3 : ∫ ω, ∑ w : V, f w ω ^ 2 ∂μ ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
      refine (integral_mono_ae (integrable_finsetSum _ fun w _ ↦ hf2_int w)
        (integrable_const _) (hΓ_ae.mono fun ω hω ↦ hl2 ω hω)).trans_eq ?_
      simp [measureReal_def]
    exact (h1.trans_eq h2).trans h3

/-- If `X` and `Y` are independent under `P` and `A` is `comap X`-measurable, then integrating a
bounded measurable function `g ∘ Y` over `A` factors as `P.real A * ∫ ω, g (Y ω) ∂P`. -/
theorem integral_set_eq_mul_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap X inferInstance] A)
    {g : β → ℝ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ b, |g b| ≤ C) :
    ∫ ω in A, g (Y ω) ∂P = P.real A * ∫ ω, g (Y ω) ∂P := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hAm : MeasurableSet A := hX.comap_le _ hA
  have h1 : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const _).indicator hAm
  have h2 : Integrable (fun ω ↦ g (Y ω)) P :=
    Integrable.of_bound (hg.comp hY).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).symm ▸ hC (Y ω))
  have hind : IndepFun (A.indicator (fun _ ↦ (1 : ℝ))) (fun ω ↦ g (Y ω)) P := by
    obtain ⟨S, hSm, rfl⟩ := hA
    have heq : (X ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) =
        (S.indicator (fun _ ↦ (1 : ℝ))) ∘ X := by
      ext ω; by_cases h : X ω ∈ S <;> simp [h]
    rw [heq]
    exact hXY.comp (measurable_const.indicator hSm) hg
  have hmul := hind.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable
  have hL : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * g (Y ω) ∂P = ∫ ω in A, g (Y ω) ∂P := by
    rw [← integral_indicator hAm]
    congr 1; ext ω; by_cases h : ω ∈ A <;> simp [h]
  have hR : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real A := by
    rw [integral_indicator_const _ hAm, smul_eq_mul, mul_one]
  rw [hL, hR] at hmul
  exact hmul

/-- Conditional future collision expectation bound via negative association and independence of
matchings and coins:
`condFutCollisionExp ≤ ∑ w, avgCollisionWeight * load`. -/
theorem condFutCollisionExp_le {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    (t₁ : ℕ) (u : V) {cfg₁ : TokenConfig V T} (hvalid : IsValidConfig cfg₁)
    {i : T} (hi : cfg₁.loc i = u) :
    condFutCollisionExp M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
      coins P τl t₁ u cfg₁ i ≤
      ∑ w : V, avgCollisionWeight M P τl t₁ u w * (cfg₁.load w : ℝ) := by
  classical
  let Γ := gammaLocal M τl (t₁ + τl) u
  by_cases hΓ0 : P Γ = 0
  · simp [condFutCollisionExp, avgCollisionWeight, ProbabilityTheory.cond, Γ, hΓ0]
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  have hsc := hc.shift t₁
  have hscr := (isFairCoinProcess_iff _ _ P).mp hsc
  let I := Finset.Icc 1 τl
  have := finite_subgraph_ge G
  have := Fintype.ofFinite (I → Subgraph G)
  let extM (f : I → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : s ∈ I then f ⟨s, hs⟩ else ⊥
  let hextM (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) (s : ℕ) :
      (extM f.1 s).IsMatching := by
    dsimp only [extM]; split_ifs with hs
    · exact f.2 ⟨s, hs⟩
    · exact fun v hv ↦ by simp at hv
  let goodF := (Finset.univ : Finset {f : I → Subgraph G // ∀ j, (f j).IsMatching}).filter
    fun f ↦ rowNormSq (matrixProd (fun s ↦ balancingMatrix (extM f.1 s)) 1 τl) u ≤
      (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹
  let cell (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) : Set Ω :=
    ⋂ j : I, {ω | M (t₁ + j.1) ω = f.1 j}
  have hcell_M (f) :
      MeasurableSet[MeasurableSpace.comap (fun ω t ↦ M t ω) inferInstance] (cell f) := by
    refine MeasurableSet.iInter fun j ↦ ?_
    exact ⟨{g : ℕ → Subgraph G | g (t₁ + j.1) = f.1 j},
      (measurable_pi_apply (t₁ + j.1)) (measurableSet_singleton _), by ext; simp⟩
  have hcell_meas (f) : MeasurableSet (cell f) :=
    (measurable_pi_iff.2 hMr.2.2.2).comap_le _ (hcell_M f)
  have hcell_disj : (goodF : Set _).PairwiseDisjoint cell := fun f₁ _ f₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    refine Subtype.ext (funext fun j' ↦ ?_)
    have a1 := Set.mem_iInter.mp h1 j'
    have a2 := Set.mem_iInter.mp h2 j'
    simp only [Set.mem_ofPred_eq] at a1 a2
    exact a1.symm.trans a2
  have hΓ_eq : Γ = ⋃ f ∈ goodF, cell f := by
    ext ω
    have hprod_eq :
        matrixProd (fun s ↦ balancingMatrix (M s ω)) (t₁ + τl - τl + 1) (t₁ + τl) =
          matrixProd (fun s ↦ balancingMatrix
            (extM (fun j : I ↦ M (t₁ + j.1) ω) s)) 1 τl := by
      rw [Nat.add_sub_cancel, ← matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) t₁ 1 τl]
      exact matrixProd_congr_Icc _ _ fun s hs1 hs2 ↦ by
        have hmem : s ∈ I := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
        simp only [extM, hmem, ↓reduceDIte]
    simp only [Γ, gammaLocal_def, Set.mem_ofPred_eq, Set.mem_iUnion, cell, Set.mem_iInter,
      goodF, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, exists_prop]
    constructor
    · intro hω
      refine ⟨fun j ↦ M (t₁ + j.1) ω, fun j ↦ hMr.2.2.1 _ ω, ?_, fun _ ↦ rfl⟩
      rwa [← hprod_eq]
    · rintro ⟨f, _, hnorm, hmatch⟩
      have heq : extM f = extM (fun j : I ↦ M (t₁ + j.1) ω) := funext fun s ↦ by
        dsimp only [extM]; split_ifs with hs
        · exact (hmatch ⟨s, hs⟩).symm
        · rfl
      rw [hprod_eq, ← heq]; exact hnorm
  have hX_meas (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) :
      Measurable (fun g : ℕ → Sym2 V → ℕ → Bool ↦
        (collisionCount (hsRun (extM f.1) (hextM f) g cfg₁ τl) i : ℝ)) := by
    refine measurable_from_top.comp (f := fun g ↦
      collisionCount (hsRun (extM f.1) (hextM f) g cfg₁ τl) i) ?_
    let _ : MeasurableSpace (TokenConfig V T) := ⊤
    exact fun s _ ↦ by
      have hm1 : ∀ (r : ℕ) (e : Sym2 V) (h : ℕ),
          Measurable (fun g : ℕ → Sym2 V → ℕ → Bool ↦ g r e h) := fun r e h ↦
        (measurable_pi_apply h).comp ((measurable_pi_apply e).comp (measurable_pi_apply r))
      have _ : Countable (TokenConfig V T) := by
        refine Function.Injective.countable (f := fun c : TokenConfig V T ↦ (c.loc, c.height))
          fun _ _ h ↦ ?_
        ext j <;> [exact congrFun (Prod.ext_iff.mp h).1 j; exact congrFun (Prod.ext_iff.mp h).2 j]
      have hset : (fun g : ℕ → Sym2 V → ℕ → Bool ↦
            collisionCount (hsRun (extM f.1) (hextM f) g cfg₁ τl) i) ⁻¹' s =
          ⋃ c ∈ {c : TokenConfig V T | collisionCount c i ∈ s},
            {g | hsRun (extM f.1) (hextM f) g cfg₁ τl = c} := by
        ext g; simp
      rw [hset]
      refine MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun _ ↦ ?_
      exact (coinFiltration_le hm1 τl) _
        (measurableSet_coinFiltration_hsRun (Ω := ℕ → Sym2 V → ℕ → Bool)
          (extM f.1) (hextM f) (fun r e h (g : ℕ → Sym2 V → ℕ → Bool) ↦ g r e h) cfg₁ τl c)
  have hY_meas : Measurable (fun ω ↦ ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) * (cfg₁.load w : ℝ)) :=
    Finset.measurable_fun_sum _ fun w _ ↦
      (Finset.measurable_fun_sum _ fun v _ ↦
        (measurable_matrixProd_entry hMr.2.2.2 t₁ τl u v).mul
          (measurable_matrixProd_entry hMr.2.2.2 t₁ τl w v)).mul_const _
  have hY_bnd (ω : Ω) :
      ‖∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) *
        (cfg₁.load w : ℝ)‖ ≤ (Fintype.card T : ℝ) := by
    have hds := matrixProd_mem_doublyStochastic
      (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.2.2.1 (t₁ + s) ω)) 1 τl
    have hnn (a b : V) :
        0 ≤ matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl a b :=
      nonneg_of_mem_doublyStochastic hds
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn _ _) (hnn _ _))
        (Nat.cast_nonneg _))]
    calc ∑ w : V, (∑ v : V,
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) * (cfg₁.load w : ℝ)
        ≤ ∑ w : V, 1 * (cfg₁.load w : ℝ) := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          calc ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
                matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v
              ≤ ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v * 1 :=
                Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
                  (le_one_of_mem_doublyStochastic hds) (hnn u v)
            _ = 1 := by simp [sum_row_of_mem_doublyStochastic hds u]
      _ = (Fintype.card T : ℝ) := by
          simp_rw [one_mul]; exact_mod_cast cfg₁.sum_load
  have hcell_bound (f) (_ : f ∈ goodF) :
      ∫ ω in cell f, (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hMr.2.2.1 _ ω)
        (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ) ∂P ≤
      ∫ ω in cell f, ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) * (cfg₁.load w : ℝ) ∂P := by
    have hL_eq : ∀ ω ∈ cell f,
        (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hMr.2.2.1 _ ω)
          (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ) =
        (collisionCount (hsRun (extM f.1) (hextM f)
          (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ) := fun ω hω ↦ by
      congr 2
      exact hsRun_congr_pos cfg₁ (fun s hs1 hs2 ↦ by
        have hmem : s ∈ I := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
        have hm := Set.mem_iInter.mp hω ⟨s, hmem⟩
        simp only [Set.mem_ofPred_eq] at hm
        simp only [extM, hmem, ↓reduceDIte, hm]) (fun _ _ _ ↦ rfl)
    have hR_eq : ∀ ω ∈ cell f,
        (∑ w : V, (∑ v : V,
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) *
          (cfg₁.load w : ℝ)) =
        ∑ w : V, (∑ v : V,
          matrixProd (fun s ↦ balancingMatrix (extM f.1 s)) 1 τl u v *
          matrixProd (fun s ↦ balancingMatrix (extM f.1 s)) 1 τl w v) *
          (cfg₁.load w : ℝ) := fun ω hω ↦ by
      have hmp : matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl =
          matrixProd (fun s ↦ balancingMatrix (extM f.1 s)) 1 τl :=
        matrixProd_congr_Icc _ _ fun s hs1 hs2 ↦ by
          have hmem : s ∈ I := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
          have hm := Set.mem_iInter.mp hω ⟨s, hmem⟩
          simp only [Set.mem_ofPred_eq] at hm
          simp only [extM, hmem, ↓reduceDIte, hm]
      simp_rw [hmp]
    rw [setIntegral_congr_fun (hcell_meas f) hL_eq, setIntegral_congr_fun (hcell_meas f) hR_eq]
    have hm_M : Measurable (fun ω t ↦ M t ω) := measurable_pi_iff.2 hMr.2.2.2
    have hm_c : Measurable (fun ω s e h ↦ coins (t₁ + s) e h ω) :=
      measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun h ↦
        hscr.1 s e h
    have hshift_c : (fun ω (s : ℕ) (e : Sym2 V) (h : ℕ) ↦ coins (t₁ + s) e h ω) =
        (fun (c : ℕ → Sym2 V → ℕ → Bool) s e h ↦ c (t₁ + s) e h) ∘
          (fun ω s e h ↦ coins s e h ω) := rfl
    have hm_shift : Measurable (fun (c : ℕ → Sym2 V → ℕ → Bool) s e h ↦ c (t₁ + s) e h) :=
      measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun h ↦
        ((@measurable_pi_apply ℕ (fun _ ↦ Bool) _ h).comp
          ((@measurable_pi_apply (Sym2 V) (fun _ ↦ ℕ → Bool) _ e).comp
            (@measurable_pi_apply ℕ (fun _ ↦ Sym2 V → ℕ → Bool) _ (t₁ + s))))
    have hind_fut : IndepFun (fun ω t ↦ M t ω) (fun ω s e h ↦ coins (t₁ + s) e h ω) P := by
      rw [hshift_c]
      exact hcr.2.2.2.comp measurable_id hm_shift
    rw [integral_set_eq_mul_of_indepFun hm_M hm_c hind_fut (hcell_M f) (hX_meas f)
        ⟨(Fintype.card T : ℝ), fun g ↦ by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast collisionCount_le_card _ i⟩,
      setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hcoll := collision_expectation_fixed_zero_le (extM f.1) (hextM f)
      (fun s ↦ coins (t₁ + s)) cfg₁ hvalid hscr.1 hscr.2.1 hscr.2.2.1 τl i
    exact hcoll.trans_eq (Finset.sum_congr rfl fun w _ ↦ by
      refine congrArg (· * (cfg₁.load w : ℝ)) (Finset.sum_congr rfl fun v _ ↦ ?_)
      rw [hi])
  have hm_all : ∀ f ∈ goodF, MeasurableSet (cell f) := fun f _ ↦ hcell_meas f
  have hInt1 (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) :
      IntegrableOn (fun ω ↦ (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω)
        (fun s ↦ hMr.2.2.1 _ ω) (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ))
        (cell f) P := by
    refine Integrable.integrableOn (Integrable.of_bound ?_ (Fintype.card T : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast collisionCount_le_card _ i))
    have hpt : (fun ω ↦ (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω)
        (fun s ↦ hMr.2.2.1 _ ω) (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ)) =
        fun ω ↦ ∑ f : {f : I → Subgraph G // ∀ j, (f j).IsMatching},
          (cell f).indicator (fun ω' ↦ (collisionCount (hsRun (extM f.1) (hextM f)
            (fun s e h ↦ coins (t₁ + s) e h ω') cfg₁ τl) i : ℝ)) ω := by
      ext ω
      let f₀ : {f : I → Subgraph G // ∀ j, (f j).IsMatching} :=
        ⟨fun j ↦ M (t₁ + j.1) ω, fun j ↦ hMr.2.2.1 _ ω⟩
      rw [Finset.sum_eq_single f₀ (fun g _ hg ↦ by
          have hnot : ω ∉ cell g := fun hmem ↦ hg (Subtype.ext (funext fun j ↦ by
            have hj := Set.mem_iInter.mp hmem j
            simp only [Set.mem_ofPred_eq] at hj
            exact hj.symm))
          simp [hnot]) (by simp)]
      have hmem : ω ∈ cell f₀ := Set.mem_iInter.mpr fun j ↦ by simp [f₀]
      rw [Set.indicator_of_mem hmem]
      congr 2
      exact hsRun_congr_pos cfg₁ (fun s hs1 hs2 ↦ by
        have hmemI : s ∈ I := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
        simp only [extM, hmemI, ↓reduceDIte, f₀]) (fun _ _ _ ↦ rfl)
    rw [hpt]
    exact (Finset.measurable_fun_sum _ fun g _ ↦
      ((hX_meas g).comp (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦
        measurable_pi_iff.2 fun h ↦ hscr.1 s e h)).indicator (hcell_meas g)).aestronglyMeasurable
  have hInt2 (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) :
      IntegrableOn (fun ω ↦ ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) * (cfg₁.load w : ℝ))
        (cell f) P :=
    Integrable.integrableOn (Integrable.of_bound hY_meas.aestronglyMeasurable
      (Fintype.card T : ℝ) (Filter.Eventually.of_forall hY_bnd))
  have hsum_le :
      ∫ ω in Γ, (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hMr.2.2.1 _ ω)
        (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ) ∂P ≤
      ∫ ω in Γ, ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
        matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) *
        (cfg₁.load w : ℝ) ∂P := by
    rw [hΓ_eq, integral_biUnion_finset goodF hm_all hcell_disj fun f _ ↦ hInt1 f,
      integral_biUnion_finset goodF hm_all hcell_disj fun f _ ↦ hInt2 f]
    exact Finset.sum_le_sum hcell_bound
  have hcond_eq (g : Ω → ℝ) :
      ∫ ω, g ω ∂(P[|Γ]) = (P.real Γ)⁻¹ * ∫ ω in Γ, g ω ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      Measure.real_def]
  have hm_w (w : V) : Measurable (fun ω ↦ ∑ v : V,
      matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
      matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) :=
    Finset.measurable_fun_sum _ fun v _ ↦
      (measurable_matrixProd_entry hMr.2.2.2 t₁ τl u v).mul
        (measurable_matrixProd_entry hMr.2.2.2 t₁ τl w v)
  have hterm_int (w : V) : Integrable (fun ω ↦ (∑ v : V,
      matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
      matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) * (cfg₁.load w : ℝ))
      (P[|Γ]) :=
    (Integrable.of_bound (hm_w w).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        have hds := matrixProd_mem_doublyStochastic
          (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.2.2.1 (t₁ + s) ω)) 1 τl
        have hnn (a b : V) :
            0 ≤ matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl a b :=
          nonneg_of_mem_doublyStochastic hds
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn _ _)
          (hnn _ _))]
        calc ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
              matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v
            ≤ ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v * 1 :=
              Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
                (le_one_of_mem_doublyStochastic hds) (hnn u v)
          _ = 1 := by simp [sum_row_of_mem_doublyStochastic hds u])).mul_const _
  calc condFutCollisionExp M (fun s ω ↦ hMr.2.2.1 s ω) coins P τl t₁ u cfg₁ i
      = (P.real Γ)⁻¹ * ∫ ω in Γ, (collisionCount (hsRun (fun s ↦ M (t₁ + s) ω)
          (fun s ↦ hMr.2.2.1 _ ω) (fun s e h ↦ coins (t₁ + s) e h ω) cfg₁ τl) i : ℝ) ∂P :=
        hcond_eq _
    _ ≤ (P.real Γ)⁻¹ * ∫ ω in Γ, ∑ w : V, (∑ v : V,
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) *
          (cfg₁.load w : ℝ) ∂P :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr measureReal_nonneg)
    _ = ∫ ω, ∑ w : V, (∑ v : V,
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl u v *
          matrixProd (fun s ↦ balancingMatrix (M (t₁ + s) ω)) 1 τl w v) *
          (cfg₁.load w : ℝ) ∂(P[|Γ]) := (hcond_eq _).symm
    _ = ∑ w : V, avgCollisionWeight M P τl t₁ u w * (cfg₁.load w : ℝ) := by
        rw [integral_finsetSum _ fun w _ ↦ hterm_int w]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [integral_mul_const, avgCollisionWeight_def]

end FutureCollisionAndWeights

section GoodEventsDefinitions

/-- Event `\cL^{(e(k))}(u)` for milestone `k ≥ 1`: for every token `i`
located at `u` at milestone `e(k - 1)`, the conditional future expected collision count given the
milestone configuration and `\Gamma_\ell^{(e(k))}(u)` is at most `L - ε + 1 / (log n)^4`. -/
def goodEventL {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (P : Measure Ω)
    (τg τl : ℕ) (L : ℕ) (ε : ℝ) (k : ℕ) (u : V) : Set Ω :=
  {ω | let cfg₁ := hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω)
        cfg₀ (milestone τg τl (k - 1))
      ∀ i : T, cfg₁.loc i = u →
        condFutCollisionExp M hM coins P τl (milestone τg τl (k - 1)) u cfg₁ i ≤
          (L : ℝ) - ε + (Real.log (Fintype.card V : ℝ) ^ 4)⁻¹}

/-- Definitional unfolding of `goodEventL`. -/
theorem goodEventL_def {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (P : Measure Ω)
    (τg τl : ℕ) (L : ℕ) (ε : ℝ) (k : ℕ) (u : V) :
    goodEventL M hM coins cfg₀ P τg τl L ε k u =
      {ω | let cfg₁ := hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω)
            cfg₀ (milestone τg τl (k - 1))
          ∀ i : T, cfg₁.loc i = u →
            condFutCollisionExp M hM coins P τl (milestone τg τl (k - 1)) u cfg₁ i ≤
              (L : ℝ) - ε + (Real.log (Fintype.card V : ℝ) ^ 4)⁻¹} := by rfl

/-- Local epoch good event `\cE^{(e(k))}(u)` (Definition 4,
`Camera-Ready-arXiv-long.tex:1537-1551`; `gammaGlobal` at `k = 0`). -/
def goodEventEAt {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (P : Measure Ω)
    (τg τl : ℕ) (L : ℕ) (ε : ℝ) (k : ℕ) (u : V) : Set Ω :=
  if k = 0 then gammaGlobal M (milestone τg τl 0)
  else gammaGlobal M (milestone τg τl (k - 1)) ∩
    ((gammaLocal M τl (milestone τg τl k) u)ᶜ ∪
      goodEventL M hM coins cfg₀ P τg τl L ε k u)

/-- Definitional unfolding of `goodEventEAt`. -/
theorem goodEventEAt_def {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl : ℕ) (L : ℕ) (ε : ℝ) (k : ℕ) (u : V) :
    goodEventEAt M hM coins cfg₀ P τg τl L ε k u =
      if k = 0 then gammaGlobal M (milestone τg τl 0)
      else gammaGlobal M (milestone τg τl (k - 1)) ∩
        ((gammaLocal M τl (milestone τg τl k) u)ᶜ ∪
          goodEventL M hM coins cfg₀ P τg τl L ε k u) := by rfl

/-- Epoch good event `\cE^{(e(k))} := ⋂_{u ∈ V} \cE^{(e(k))}(u)`. -/
def goodEventE {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (P : Measure Ω)
    (τg τl : ℕ) (L : ℕ) (ε : ℝ) (k : ℕ) : Set Ω :=
  ⋂ u : V, goodEventEAt M hM coins cfg₀ P τg τl L ε k u

/-- Definitional unfolding of `goodEventE`. -/
theorem goodEventE_def {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (P : Measure Ω)
    (τg τl : ℕ) (L : ℕ) (ε : ℝ) (k : ℕ) :
    goodEventE M hM coins cfg₀ P τg τl L ε k =
      ⋂ u : V, goodEventEAt M hM coins cfg₀ P τg τl L ε k u := by rfl

private lemma finite_valid_config {V T : Type*} [Finite V] [Fintype T] :
    Finite {c : TokenConfig V T // IsValidConfig c} := by
  have hle : ∀ c : {c : TokenConfig V T // IsValidConfig c}, ∀ i : T,
      c.1.height i ≤ Fintype.card T := fun c i ↦ by
    have := Fintype.ofFinite V
    calc c.1.height i ≤ c.1.load (c.1.loc i) := (((isValidConfig_def c.1).mp c.2).1 i).2
      _ ≤ ∑ u : V, c.1.load u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      _ = Fintype.card T := TokenConfig.sum_load c.1
  refine Finite.of_injective (fun c : {c : TokenConfig V T // IsValidConfig c} ↦
      (c.1.loc, fun i ↦ (⟨c.1.height i, Nat.lt_succ_of_le (hle c i)⟩ :
        Fin (Fintype.card T + 1)))) fun c₁ c₂ h ↦ ?_
  exact Subtype.ext (TokenConfig.ext (Prod.ext_iff.mp h).1
    (funext fun i ↦ congrArg Fin.val (congrFun (Prod.ext_iff.mp h).2 i)))

/-- Any predicate of the valid milestone configuration `hsRun ... t` is
`processFiltration M coins t`-measurable. -/
theorem measurableSet_processFiltration_hsRun_pred {V T Ω : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (t : ℕ) (Q : TokenConfig V T → Prop) :
    MeasurableSet[processFiltration M coins t]
      {ω | Q (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t)} := by
  classical
  have := finite_valid_config (V := V) (T := T)
  have : Finite {c : {c : TokenConfig V T // IsValidConfig c} // Q c.1} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have heq : {ω | Q (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω)
        cfg₀ t)} =
      ⋃ c : {c : {c : TokenConfig V T // IsValidConfig c} // Q c.1},
        {ω | hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω)
          cfg₀ t = c.1.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hQ ↦ ?_, ?_⟩
    · exact ⟨hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t,
        hsRun_preserves_isValidConfig _ _ _ hvalid t, hQ, rfl⟩
    · rintro ⟨c, _, hQ, rfl⟩; exact hQ
  rw [heq]
  exact MeasurableSet.iUnion fun c ↦
    measurableSet_processFiltration_hsRun M hM coins cfg₀ t c.1.1

/-- `goodEventL` is `processFiltration M coins (milestone τg τl (k - 1))`-measurable. -/
theorem measurableSet_processFiltration_goodEventL {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (P : Measure Ω)
    (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (u : V) :
    MeasurableSet[processFiltration M coins (milestone τg τl (k - 1))]
      (goodEventL M hM coins cfg₀ P τg τl L ε k u) := by
  simpa [goodEventL_def] using measurableSet_processFiltration_hsRun_pred M hM coins cfg₀ hvalid
    (milestone τg τl (k - 1)) fun cfg₁ ↦ ∀ i : T, cfg₁.loc i = u →
      condFutCollisionExp M hM coins P τl (milestone τg τl (k - 1)) u cfg₁ i ≤
        (L : ℝ) - ε + (Real.log (Fintype.card V : ℝ) ^ 4)⁻¹

/-- `goodEventE` is `processFiltration M coins (milestone τg τl k)`-measurable. -/
theorem measurableSet_processFiltration_goodEventE {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (P : Measure Ω)
    (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    MeasurableSet[processFiltration M coins (milestone τg τl k)]
      (goodEventE M hM coins cfg₀ P τg τl L ε k) := by
  rw [goodEventE_def]
  refine MeasurableSet.iInter fun u ↦ ?_
  rw [goodEventEAt_def]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    exact measurableSet_processFiltration_gammaGlobal M coins (milestone τg τl 0)
  · simp only [hk, ↓reduceIte]
    have hle : milestone τg τl (k - 1) ≤ milestone τg τl k := by
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [← milestone_pred_add τg τl hk1]
      exact Nat.le_add_right _ _
    have hm1 := processFiltration_mono M coins hle _
      (measurableSet_processFiltration_gammaGlobal M coins (milestone τg τl (k - 1)))
    have hm2 := (measurableSet_processFiltration_gammaLocal M coins τl (milestone τg τl k) u).compl
    have hm3 := processFiltration_mono M coins hle _
      (measurableSet_processFiltration_goodEventL M hM coins cfg₀ hvalid P τg τl L ε k u)
    exact hm1.inter (hm2.union hm3)

end GoodEventsDefinitions

end Papers.arxiv_2510_15473
