module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.DeterminantalProjection
public import Papers.arxiv_2504_03427.ContinuousHodge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Semigroup Approximation, Andréief's Identity, and the Continuous Hodge Bias Bound

This module formalizes the semigroup approximation of the carré du champ operator, the self-pairing
specialization of Andréief's identity, the entrywise matrix determinant perturbation bound, and the
continuous Hodge approximation bound for empirical forms from Section 6 (`\label{section:bias}`)
of `arXiv:2504.03427v2`.

## Main declarations

* `abs_inner_mgradient_le`, `abs_inner_mgradient_sub_heatIntegral_le`: gradient bound and semigroup
  approximation of the carré du champ operator.
* `andreief_identity_self`: self-pairing specialization of Andréief's identity.
* `abs_det_sub_det_le`: entrywise perturbation bound for matrix determinants.
* `biasConst`, `biasConst_pos`, `bias_bound`: continuous Hodge approximation bound.

## Source correspondence

Corresponds to `arXiv:2504.03427v2`, Section `\label{section:bias}`:
Proposition `\label{prop:bias}`, Lemma `\label{lemma:tech:1}`,
Lemma `\label{andreief:identity}`, and Lemma `\label{lemma:tech:2}`.
-/

public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2504_03427

/-! ### Section 4: Semigroup approximation of the carré du champ, Andréief, and determinants -/

section TechnicalLemmas

private theorem integrable_continuous_riemannianVolume
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → ℝ} (hg : Continuous g) :
    Integrable g (riemannianVolume I M) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Uniform pointwise bound on `|⟪∇f_a(x), ∇f_b(x)⟫|` from the heat-Taylor bound. -/
theorem abs_inner_mgradient_le {ℓ : ℕ} {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {C₂ : ℝ}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) 2 (f a))
    (hS : IsHeatTaylorBounded I k f C₂) (a b : Fin ℓ) (x : M) :
    |inner ℝ (TauCeti.Manifold.mgradient I (f a) x) (TauCeti.Manifold.mgradient I (f b) x)| ≤
      C₂ ^ 2 + C₂ / 2 := by
  rw [isHeatTaylorBounded_iff] at hS
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hC₂ : 0 ≤ C₂ := hS.1.le
  have hfa : |f a x| ≤ C₂ := (hS.2 (some a) none x 1 h1).1
  have hfb : |f b x| ≤ C₂ := (hS.2 (some b) none x 1 h1).1
  have hLa : |posLaplaceBeltrami I (f a) x| ≤ C₂ := by
    have := (hS.2 (some a) none x 1 h1).2.1
    simpa [extendOne_some_eq, extendOne_none_eq, Pi.mul_def] using this
  have hLb : |posLaplaceBeltrami I (f b) x| ≤ C₂ := by
    have := (hS.2 (some b) none x 1 h1).2.1
    simpa [extendOne_some_eq, extendOne_none_eq, Pi.mul_def] using this
  have hLab : |posLaplaceBeltrami I (f a * f b) x| ≤ C₂ := (hS.2 (some a) (some b) x 1 h1).2.1
  rw [inner_mgradient_eq_posLaplaceBeltrami (hf a) (hf b) x]
  have htri :
      |(1 / 2 : ℝ) * (f a x * posLaplaceBeltrami I (f b) x +
          f b x * posLaplaceBeltrami I (f a) x -
          posLaplaceBeltrami I (f a * f b) x)| ≤
        (1 / 2 : ℝ) * (|f a x| * |posLaplaceBeltrami I (f b) x| +
          |f b x| * |posLaplaceBeltrami I (f a) x| +
          |posLaplaceBeltrami I (f a * f b) x|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    gcongr
    calc |f a x * posLaplaceBeltrami I (f b) x + f b x * posLaplaceBeltrami I (f a) x -
            posLaplaceBeltrami I (f a * f b) x|
        ≤ |f a x * posLaplaceBeltrami I (f b) x + f b x * posLaplaceBeltrami I (f a) x| +
            |posLaplaceBeltrami I (f a * f b) x| := abs_sub _ _
      _ ≤ |f a x * posLaplaceBeltrami I (f b) x| + |f b x * posLaplaceBeltrami I (f a) x| +
            |posLaplaceBeltrami I (f a * f b) x| := by gcongr; exact abs_add_le _ _
      _ = |f a x| * |posLaplaceBeltrami I (f b) x| + |f b x| * |posLaplaceBeltrami I (f a) x| +
            |posLaplaceBeltrami I (f a * f b) x| := by rw [abs_mul, abs_mul]
  have hbound :
      (1 / 2 : ℝ) * (|f a x| * |posLaplaceBeltrami I (f b) x| +
          |f b x| * |posLaplaceBeltrami I (f a) x| +
          |posLaplaceBeltrami I (f a * f b) x|) ≤
        (1 / 2 : ℝ) * (C₂ * C₂ + C₂ * C₂ + C₂) := by
    gcongr
  calc _ ≤ (1 / 2 : ℝ) * (C₂ * C₂ + C₂ * C₂ + C₂) := htri.trans hbound
    _ = C₂ ^ 2 + C₂ / 2 := by ring

/-- Quantitative semigroup approximation of the carré du champ operator:
`|⟪∇f_a(x), ∇f_b(x)⟫ - (1 / (2t)) ∫ k_t(x, y) (f_a(x) - f_a(y))(f_b(x) - f_b(y)) dy|
  ≤ (C₂² + C₂ / 2) t`. -/
theorem abs_inner_mgradient_sub_heatIntegral_le {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {C₂ t : ℝ}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) 2 (f a))
    (hk : IsHeatKernel I k)
    (hS : IsHeatTaylorBounded I k f C₂)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (a b : Fin ℓ) (x : M) :
    |inner ℝ (TauCeti.Manifold.mgradient I (f a) x) (TauCeti.Manifold.mgradient I (f b) x) -
        (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
          ∂riemannianVolume I M| ≤
      (C₂ ^ 2 + C₂ / 2) * t := by
  rw [isHeatKernel_iff] at hk
  rw [isHeatTaylorBounded_iff] at hS
  have htpos : 0 < t := ht.1
  have htne : t ≠ 0 := htpos.ne'
  obtain ⟨hk_cont, _, _, hk_markov⟩ := hk.1 t htpos
  have hk_y : Continuous (fun y : M ↦ k t x y) :=
    hk_cont.comp (Continuous.prodMk_right x)
  have hfa_cont : Continuous (f a) := (hf a).continuous
  have hfb_cont : Continuous (f b) := (hf b).continuous
  have hint_k : Integrable (fun y ↦ k t x y) (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume hk_y
  have hint_a : Integrable (fun y ↦ k t x y * f a y) (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume (hk_y.mul hfa_cont)
  have hint_b : Integrable (fun y ↦ k t x y * f b y) (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume (hk_y.mul hfb_cont)
  have hint_ab : Integrable (fun y ↦ k t x y * (f a y * f b y)) (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume (hk_y.mul (hfa_cont.mul hfb_cont))
  -- Expand the heat integral into `heatOp` terms using the Markov property `∫ k_t(x, y) dy = 1`.
  have hstar :
      (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y) ∂riemannianVolume I M =
        (1 / 2 : ℝ) * (-(f a x * ((heatOp I k t (f b) x - f b x) / t)) -
          f b x * ((heatOp I k t (f a) x - f a x) / t) +
          (heatOp I k t (f a * f b) x - (f a * f b) x) / t) := by
    let g1 : M → ℝ := fun y ↦ (f a x * f b x) * k t x y
    let g2 : M → ℝ := fun y ↦ f a x * (k t x y * f b y)
    let g3 : M → ℝ := fun y ↦ f b x * (k t x y * f a y)
    let g4 : M → ℝ := fun y ↦ k t x y * (f a y * f b y)
    have hint1 : Integrable g1 (riemannianVolume I M) := hint_k.const_mul _
    have hint2 : Integrable g2 (riemannianVolume I M) := hint_b.const_mul _
    have hint3 : Integrable g3 (riemannianVolume I M) := hint_a.const_mul _
    have hint4 : Integrable g4 (riemannianVolume I M) := hint_ab
    have hexpand :
        (fun y : M ↦ k t x y * (f a x - f a y) * (f b x - f b y)) =
          fun y ↦ ((g1 y - g2 y) - g3 y) + g4 y := by
      funext y; simp only [g1, g2, g3, g4]; ring
    have hsplit :
        ∫ y, (((g1 y - g2 y) - g3 y) + g4 y) ∂riemannianVolume I M =
          (∫ y, g1 y ∂riemannianVolume I M) - (∫ y, g2 y ∂riemannianVolume I M) -
            (∫ y, g3 y ∂riemannianVolume I M) + (∫ y, g4 y ∂riemannianVolume I M) := by
      have h12 : Integrable (fun y ↦ g1 y - g2 y) (riemannianVolume I M) := hint1.sub hint2
      have h123 : Integrable (fun y ↦ (g1 y - g2 y) - g3 y) (riemannianVolume I M) := h12.sub hint3
      rw [integral_add h123 hint4, integral_sub h12 hint3, integral_sub hint1 hint2]
    rw [hexpand, hsplit]
    simp only [g1, g2, g3, g4, integral_const_mul, hk_markov x, mul_one, heatOp_def, Pi.mul_apply]
    field_simp [htne]
    ring
  -- Remainder `(∗∗)` identity: `⟪∇f_a, ∇f_b⟫ - (∗) = (∗∗)`.
  have hdiff :
      inner ℝ (TauCeti.Manifold.mgradient I (f a) x) (TauCeti.Manifold.mgradient I (f b) x) -
          (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
            ∂riemannianVolume I M =
        (1 / 2 : ℝ) * (f a x * ((heatOp I k t (f b) x - f b x +
              t * posLaplaceBeltrami I (f b) x) / t ^ 2) * t +
          f b x * ((heatOp I k t (f a) x - f a x +
              t * posLaplaceBeltrami I (f a) x) / t ^ 2) * t -
          ((heatOp I k t (f a * f b) x - (f a * f b) x +
              t * posLaplaceBeltrami I (f a * f b) x) / t ^ 2) * t) := by
    rw [inner_mgradient_eq_posLaplaceBeltrami (hf a) (hf b) x, hstar]
    field_simp [htne]
    ring
  rw [hdiff]
  -- Extract the smoothness bounds for `a`, `b`, and `(a, b)`.
  have hC₂ : 0 ≤ C₂ := hS.1.le
  have hfa : |f a x| ≤ C₂ := (hS.2 (some a) none x t ht).1
  have hfb : |f b x| ≤ C₂ := (hS.2 (some b) none x t ht).1
  have hRa : |(heatOp I k t (f a) x - f a x + t * posLaplaceBeltrami I (f a) x) / t ^ 2| ≤ C₂ := by
    have := (hS.2 (some a) none x t ht).2.2
    simpa [extendOne_some_eq, extendOne_none_eq, Pi.mul_def] using this
  have hRb : |(heatOp I k t (f b) x - f b x + t * posLaplaceBeltrami I (f b) x) / t ^ 2| ≤ C₂ := by
    have := (hS.2 (some b) none x t ht).2.2
    simpa [extendOne_some_eq, extendOne_none_eq, Pi.mul_def] using this
  have hRab : |(heatOp I k t (f a * f b) x - (f a * f b) x +
      t * posLaplaceBeltrami I (f a * f b) x) / t ^ 2| ≤ C₂ :=
    (hS.2 (some a) (some b) x t ht).2.2
  set Ra := (heatOp I k t (f a) x - f a x + t * posLaplaceBeltrami I (f a) x) / t ^ 2
  set Rb := (heatOp I k t (f b) x - f b x + t * posLaplaceBeltrami I (f b) x) / t ^ 2
  set Rab := (heatOp I k t (f a * f b) x - (f a * f b) x +
    t * posLaplaceBeltrami I (f a * f b) x) / t ^ 2
  have hfact :
      (1 / 2 : ℝ) * (f a x * Rb * t + f b x * Ra * t - Rab * t) =
        ((1 / 2 : ℝ) * (f a x * Rb + f b x * Ra - Rab)) * t := by
    ring
  rw [hfact, abs_mul, abs_of_pos htpos]
  gcongr
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |f a x * Rb + f b x * Ra - Rab|
      ≤ (1 / 2 : ℝ) * (|f a x * Rb + f b x * Ra| + |Rab|) := by gcongr; exact abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * (|f a x * Rb| + |f b x * Ra| + |Rab|) := by gcongr; exact abs_add_le _ _
    _ = (1 / 2 : ℝ) * (|f a x| * |Rb| + |f b x| * |Ra| + |Rab|) := by rw [abs_mul, abs_mul]
    _ ≤ (1 / 2 : ℝ) * (C₂ * C₂ + C₂ * C₂ + C₂) := by gcongr
    _ = C₂ ^ 2 + C₂ / 2 := by ring

end TechnicalLemmas

section AndreiefAndDet

/-- **Andréief's identity** for a self-pairing of `L²(ν)` functions `φ : Fin ℓ → X → ℝ`:
`det(∫ φ_a φ_b dν) = (ℓ!)⁻¹ ∫_{X^ℓ} (det(φ_a(y_b)))² dν^⊗ℓ`. -/
theorem andreief_identity_self {X : Type*} [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
    {ℓ : ℕ} {φ : Fin ℓ → X → ℝ} (hφ : ∀ a, MemLp (φ a) 2 ν) :
    (Matrix.of fun a b : Fin ℓ ↦ ∫ y, φ a y * φ b y ∂ν).det =
      ((ℓ.factorial : ℝ)⁻¹) *
        ∫ y : Fin ℓ → X, ((Matrix.of fun a b : Fin ℓ ↦ φ a (y b)).det) ^ 2
          ∂(Measure.pi fun _ : Fin ℓ ↦ ν) := by
  have hint : ∀ a b : Fin ℓ, Integrable (fun y ↦ φ a y * φ b y) ν :=
    fun a b ↦ (hφ a).integrable_mul (hφ b)
  rw [← ProbabilityTheory.andreief_integral_eq_det_measure hint]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [sq, ← Matrix.det_transpose (Matrix.of fun a b : Fin ℓ ↦ φ a (y b))]
  rfl

/-- Helper: product perturbation bound for a single permutation product. -/
private theorem abs_prod_sub_prod_le {ℓ : ℕ} {u v : Fin ℓ → ℝ} {a C t : ℝ}
    (ha : 0 < a) (hC : 1 ≤ C) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hu : ∀ i, |u i| ≤ a) (huv : ∀ i, |u i - v i| ≤ C * t) :
    |∏ i : Fin ℓ, v i - ∏ i : Fin ℓ, u i| ≤ (C * (a + 1)) ^ ℓ * t := by
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t ≤ 1 := ht.2
  have hC0 : 0 ≤ C := by linarith
  have ha0 : 0 ≤ a := ha.le
  -- Step 1: induction over `s : Finset (Fin ℓ)` gives `|∏ v - ∏ u| ≤ (a + C * t)^|s| - a^|s|`.
  have hbin : ∀ s : Finset (Fin ℓ),
      |∏ i ∈ s, v i - ∏ i ∈ s, u i| ≤ (a + C * t) ^ s.card - a ^ s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hdecomp :
          v i * ∏ j ∈ s, v j - u i * ∏ j ∈ s, u j =
            v i * (∏ j ∈ s, v j - ∏ j ∈ s, u j) + (v i - u i) * ∏ j ∈ s, u j := by
        ring
      have hvi_diff : |v i - u i| ≤ C * t := by rw [abs_sub_comm]; exact huv i
      have hvi : |v i| ≤ a + C * t := by
        calc |v i| = |(v i - u i) + u i| := by ring_nf
          _ ≤ |v i - u i| + |u i| := abs_add_le _ _
          _ ≤ C * t + a := add_le_add hvi_diff (hu i)
          _ = a + C * t := add_comm _ _
      have hprod_u : |∏ j ∈ s, u j| ≤ a ^ s.card := by
        rw [Finset.abs_prod]
        calc ∏ j ∈ s, |u j| ≤ ∏ _j ∈ s, a := by
              gcongr with j _
              exact hu j
          _ = a ^ s.card := by rw [Finset.prod_const]
      have hpow_diff : 0 ≤ (a + C * t) ^ s.card - a ^ s.card := by
        have hle : a ^ s.card ≤ (a + C * t) ^ s.card :=
          pow_le_pow_left₀ ha0 (by linarith [mul_nonneg hC0 ht0]) s.card
        linarith
      calc |v i * ∏ j ∈ s, v j - u i * ∏ j ∈ s, u j|
          = |v i * (∏ j ∈ s, v j - ∏ j ∈ s, u j) + (v i - u i) * ∏ j ∈ s, u j| := by
            rw [hdecomp]
        _ ≤ |v i * (∏ j ∈ s, v j - ∏ j ∈ s, u j)| + |(v i - u i) * ∏ j ∈ s, u j| :=
            abs_add_le _ _
        _ = |v i| * |∏ j ∈ s, v j - ∏ j ∈ s, u j| + |v i - u i| * |∏ j ∈ s, u j| := by
            rw [abs_mul, abs_mul]
        _ ≤ (a + C * t) * ((a + C * t) ^ s.card - a ^ s.card) + (C * t) * a ^ s.card := by
            gcongr
        _ = (a + C * t) ^ (s.card + 1) - a ^ (s.card + 1) := by
            rw [pow_succ', pow_succ']; ring
  -- Step 2: `(a + C * t)^ℓ - a^ℓ ≤ (C * (a + 1))^ℓ * t` via binomial expansion.
  have hstep2 : (a + C * t) ^ ℓ - a ^ ℓ ≤ (C * (a + 1)) ^ ℓ * t := by
    rw [add_pow]
    have hsub : (∑ m ∈ Finset.range (ℓ + 1), a ^ m * (C * t) ^ (ℓ - m) *
          (ℓ.choose m : ℝ)) - a ^ ℓ =
        ∑ m ∈ Finset.range ℓ, a ^ m * (C * t) ^ (ℓ - m) * (ℓ.choose m : ℝ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_sub_cancel_right]
    rw [hsub]
    have hsum_bound :
        ∑ m ∈ Finset.range ℓ, a ^ m * (C * t) ^ (ℓ - m) * (ℓ.choose m : ℝ) ≤
          ∑ m ∈ Finset.range ℓ,
            (a ^ m * 1 ^ (ℓ - m) * (ℓ.choose m : ℝ)) * (C ^ ℓ * t) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hlt : m < ℓ := Finset.mem_range.mp hm
      have hpos : 1 ≤ ℓ - m := by omega
      have hpow_t : t ^ (ℓ - m) ≤ t := by
        calc t ^ (ℓ - m) ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 hpos
          _ = t := pow_one t
      have hpow_C : C ^ (ℓ - m) ≤ C ^ ℓ := pow_le_pow_right₀ hC (Nat.sub_le ℓ m)
      have hct : (C * t) ^ (ℓ - m) ≤ C ^ ℓ * t := by
        rw [mul_pow]
        exact mul_le_mul hpow_C hpow_t (pow_nonneg ht0 _) (pow_nonneg hC0 _)
      rw [one_pow, mul_one]
      have hcoef_nn : 0 ≤ a ^ m * (ℓ.choose m : ℝ) := by positivity
      calc a ^ m * (C * t) ^ (ℓ - m) * (ℓ.choose m : ℝ)
          = (a ^ m * (ℓ.choose m : ℝ)) * (C * t) ^ (ℓ - m) := by ring
        _ ≤ (a ^ m * (ℓ.choose m : ℝ)) * (C ^ ℓ * t) := by gcongr
        _ = a ^ m * (ℓ.choose m : ℝ) * (C ^ ℓ * t) := rfl
    calc ∑ m ∈ Finset.range ℓ, a ^ m * (C * t) ^ (ℓ - m) * (ℓ.choose m : ℝ)
        ≤ ∑ m ∈ Finset.range ℓ,
            (a ^ m * 1 ^ (ℓ - m) * (ℓ.choose m : ℝ)) * (C ^ ℓ * t) := hsum_bound
      _ = (∑ m ∈ Finset.range ℓ,
            a ^ m * 1 ^ (ℓ - m) * (ℓ.choose m : ℝ)) * (C ^ ℓ * t) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ m ∈ Finset.range (ℓ + 1),
            a ^ m * 1 ^ (ℓ - m) * (ℓ.choose m : ℝ)) * (C ^ ℓ * t) := by
          have hle : ∑ m ∈ Finset.range ℓ, a ^ m * 1 ^ (ℓ - m) * (ℓ.choose m : ℝ) ≤
              ∑ m ∈ Finset.range (ℓ + 1), a ^ m * 1 ^ (ℓ - m) * (ℓ.choose m : ℝ) := by
            rw [Finset.sum_range_succ]
            have : 0 ≤ a ^ ℓ * 1 ^ (ℓ - ℓ) * (ℓ.choose ℓ : ℝ) := by positivity
            linarith
          gcongr
      _ = (a + 1) ^ ℓ * (C ^ ℓ * t) := by rw [← add_pow]
      _ = (C * (a + 1)) ^ ℓ * t := by rw [mul_pow]; ring
  calc |∏ i : Fin ℓ, v i - ∏ i : Fin ℓ, u i|
      ≤ (a + C * t) ^ (Finset.univ : Finset (Fin ℓ)).card -
          a ^ (Finset.univ : Finset (Fin ℓ)).card := hbin Finset.univ
    _ = (a + C * t) ^ ℓ - a ^ ℓ := by simp only [Finset.card_univ, Fintype.card_fin]
    _ ≤ (C * (a + 1)) ^ ℓ * t := hstep2

/-- **Determinant perturbation bound**: if `A, B ∈ ℝ^{ℓ × ℓ}` satisfy `|A i j| ≤ a` and
`|A i j - B i j| ≤ C * t` with `0 < a`, `1 ≤ C`, `t ∈ (0, 1]`, then
`|det B - det A| ≤ (C * (a + 1)) ^ ℓ * ℓ! * t`. -/
theorem abs_det_sub_det_le {ℓ : ℕ} (A B : Matrix (Fin ℓ) (Fin ℓ) ℝ) {a C t : ℝ}
    (ha : 0 < a) (hC : 1 ≤ C) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hA : ∀ i j, |A i j| ≤ a) (hAB : ∀ i j, |A i j - B i j| ≤ C * t) :
    |B.det - A.det| ≤ (C * (a + 1)) ^ ℓ * (ℓ.factorial : ℝ) * t := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc |∑ σ : Equiv.Perm (Fin ℓ),
          (Equiv.Perm.sign σ • ∏ i : Fin ℓ, B (σ i) i -
            Equiv.Perm.sign σ • ∏ i : Fin ℓ, A (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin ℓ),
          |Equiv.Perm.sign σ • ∏ i : Fin ℓ, B (σ i) i -
            Equiv.Perm.sign σ • ∏ i : Fin ℓ, A (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin ℓ), (C * (a + 1)) ^ ℓ * t := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [← smul_sub, Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        exact abs_prod_sub_prod_le ha hC ht (fun i ↦ hA (σ i) i) (fun i ↦ hAB (σ i) i)
    _ = (C * (a + 1)) ^ ℓ * (ℓ.factorial : ℝ) * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

end AndreiefAndDet

/-! ### Section 5: Continuous Hodge bias bound -/


/-- Helper: integrating a jointly continuous function on compact `M × M` against a finite Borel
measure yields a continuous function on `M` (without needing `FirstCountableTopology`). -/
private theorem continuous_integral_of_continuous_prod
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : M → M → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x : M ↦ ∫ y, F x y ∂riemannianVolume I M) := by
  rw [Metric.continuous_iff']
  intro x ε hε
  have hvol_nn : 0 ≤ (riemannianVolume I M).real univ := measureReal_nonneg
  have hδ : 0 < ε / ((riemannianVolume I M).real univ + 1) := by positivity
  -- By compactness of `M`, find a neighborhood `U` of `x` where `|F x' y - F x y| < δ` for all `y`.
  have htube : ∀ y : M, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x' ∈ U, ∀ y' ∈ V,
      |F x' y' - F x y'| < ε / ((riemannianVolume I M).real univ + 1) := by
    intro y
    have hcont_xy : ContinuousAt (fun p : M × M ↦ F p.1 p.2 - F x p.2) (x, y) :=
      (hF.continuousAt.sub (hF.comp (Continuous.prodMk_right x) |>.continuousAt.comp
        continuousAt_snd))
    have hpre : {p : M × M | |F p.1 p.2 - F x p.2| < ε / ((riemannianVolume I M).real univ + 1)} ∈
        𝓝 (x, y) := by
      have hopen : IsOpen {r : ℝ | |r| < ε / ((riemannianVolume I M).real univ + 1)} :=
        isOpen_lt continuous_abs continuous_const
      have h0 : (0 : ℝ) ∈ {r : ℝ | |r| < ε / ((riemannianVolume I M).real univ + 1)} := by
        simpa [abs_zero] using hδ
      exact hcont_xy.preimage_mem_nhds (hopen.mem_nhds (by simpa using h0))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V, hV, hUV⟩ := hpre
    exact ⟨U, hU, V, hV, fun x' hx' y' hy' ↦ by
      have hmem := hUV (show (x', y') ∈ U ×ˢ V from ⟨hx', hy'⟩)
      simpa only [Set.mem_ofPred_eq] using hmem⟩
  choose U hU V hV hUV using htube
  have hcover : (univ : Set M) ⊆ ⋃ y : M, interior (V y) := fun y _ ↦
    mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ interior (V y))
    (fun _ ↦ isOpen_interior) hcover
  have hU_nhds : (⋂ y ∈ s, U y) ∈ 𝓝 x := (Filter.biInter_finset_mem s).mpr fun y _ ↦ hU y
  filter_upwards [hU_nhds] with x' hx'
  rw [Real.dist_eq]
  have hint_x' : Integrable (fun y ↦ F x' y) (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume (hF.comp (Continuous.prodMk_right x'))
  have hint_x : Integrable (fun y ↦ F x y) (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume (hF.comp (Continuous.prodMk_right x))
  rw [← integral_sub hint_x' hint_x]
  have hpt (y : M) : |F x' y - F x y| ≤ ε / ((riemannianVolume I M).real univ + 1) := by
    have hy : y ∈ ⋃ z ∈ s, interior (V z) := hs (mem_univ y)
    rw [mem_iUnion₂] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    exact (hUV z x' (mem_iInter₂.mp hx' z hz) y (interior_subset hyz)).le
  calc |∫ y, (F x' y - F x y) ∂riemannianVolume I M|
      ≤ ∫ y, |F x' y - F x y| ∂riemannianVolume I M := abs_integral_le_integral_abs
    _ ≤ ∫ _y, ε / ((riemannianVolume I M).real univ + 1) ∂riemannianVolume I M :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = (riemannianVolume I M).real univ * (ε / ((riemannianVolume I M).real univ + 1)) := by
        rw [integral_const, smul_eq_mul]
    _ < ε := by
        have hpos : 0 < (riemannianVolume I M).real univ + 1 := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith


section BiasBound

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Explicit constant in the continuous Hodge approximation bound, depending only on the degree
parameter `ℓ` and the heat-Taylor constant `C₂`. -/
def biasConst (ℓ : ℕ) (C₂ : ℝ) : ℝ :=
  (max 1 (C₂ ^ 2 + C₂ / 2) * (C₂ ^ 2 + C₂ / 2 + 1)) ^ ℓ * (ℓ.factorial : ℝ)

/-- Unfolding lemma for `biasConst`. -/
theorem biasConst_def (ℓ : ℕ) (C₂ : ℝ) :
    biasConst ℓ C₂ =
      (max 1 (C₂ ^ 2 + C₂ / 2) * (C₂ ^ 2 + C₂ / 2 + 1)) ^ ℓ * (ℓ.factorial : ℝ) :=
  (rfl)

/-- Positivity of `biasConst` whenever `0 < C₂`. -/
theorem biasConst_pos (ℓ : ℕ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    0 < biasConst ℓ C₂ := by
  rw [biasConst_def]
  have h1 : (0 : ℝ) < max 1 (C₂ ^ 2 + C₂ / 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2 : (0 : ℝ) < C₂ ^ 2 + C₂ / 2 + 1 := by positivity
  have h3 : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  exact mul_pos (pow_pos (mul_pos h1 h2) ℓ) h3


/-- Helper: rewrites the determinant of the scaled heat-kernel inner-product matrix via Andréief's
identity on the probability measure `k_t(x, ·) dVol`. -/
private theorem det_heatIntegral_eq_piIntegral {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {t : ℝ}
    (hf : ∀ a, Continuous (f a))
    (hk : IsHeatKernel I k) (ht : 0 < t) (x : M) :
    (Matrix.of fun a b : Fin ℓ ↦
        (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
          ∂riemannianVolume I M).det =
      (((ℓ.factorial : ℝ) * (2 * t) ^ ℓ)⁻¹) *
        ∫ y : Fin ℓ → M,
          ((Matrix.of fun a b : Fin ℓ ↦ f a (y b) - f a x).det) ^ 2 *
            (∏ b : Fin ℓ, k t x (y b))
          ∂(Measure.pi fun _ : Fin ℓ ↦ riemannianVolume I M) := by
  obtain ⟨hk_cont, _, hk_pos, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  have hk_y : Continuous (fun y : M ↦ k t x y) :=
    hk_cont.comp (Continuous.prodMk_right x)
  have h2t : 0 < 2 * t := by linarith
  -- Set `φ a y = √(k_t(x, y)) * (f_a(y) - f_a(x))` so `φ a y * φ b y` matches the integrand.
  let φ : Fin ℓ → M → ℝ := fun a y ↦ Real.sqrt (k t x y) * (f a y - f a x)
  have hφ_cont (a : Fin ℓ) : Continuous (φ a) :=
    (Real.continuous_sqrt.comp hk_y).mul ((hf a).sub continuous_const)
  have hφ_memLp (a : Fin ℓ) : MemLp (φ a) 2 (riemannianVolume I M) :=
    (hφ_cont a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Pull `(1 / (2 * t))` out of the determinant.
  have hscale :
      (Matrix.of fun a b : Fin ℓ ↦
          (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
            ∂riemannianVolume I M) =
        (1 / (2 * t)) • Matrix.of (fun a b : Fin ℓ ↦ ∫ y, φ a y * φ b y ∂riemannianVolume I M) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [φ]
    have hsq : Real.sqrt (k t x y) * Real.sqrt (k t x y) = k t x y :=
      Real.mul_self_sqrt (hk_pos x y).le
    calc k t x y * (f a x - f a y) * (f b x - f b y)
        = (Real.sqrt (k t x y) * Real.sqrt (k t x y)) * ((f a y - f a x) * (f b y - f b x)) := by
          rw [hsq]; ring
      _ = Real.sqrt (k t x y) * (f a y - f a x) * (Real.sqrt (k t x y) * (f b y - f b x)) := by
          ring
  rw [hscale, Matrix.det_smul, Fintype.card_fin, andreief_identity_self hφ_memLp]
  have hcoef :
      (1 / (2 * t)) ^ ℓ * (ℓ.factorial : ℝ)⁻¹ = ((ℓ.factorial : ℝ) * (2 * t) ^ ℓ)⁻¹ := by
    rw [one_div, inv_pow, mul_inv, mul_comm]
  rw [← mul_assoc, hcoef]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  -- Factor `√(k_t(x, y_b))` out of column `b` of the matrix `(φ a (y b))`.
  have hcol :
      (Matrix.of fun a b : Fin ℓ ↦ φ a (y b)).det =
        (∏ b : Fin ℓ, Real.sqrt (k t x (y b))) *
          (Matrix.of fun a b : Fin ℓ ↦ f a (y b) - f a x).det := by
    rw [← Matrix.det_mul_row (fun b : Fin ℓ ↦ Real.sqrt (k t x (y b)))]
    congr 1
  rw [hcol, mul_pow, ← Finset.prod_pow, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  exact Real.sq_sqrt (hk_pos x (y b)).le

/-- **Continuous Hodge approximation bound**: on a compact unit-volume smooth Riemannian manifold,
the up Dirichlet energy of the empirical `m`-form `ω = f_0 (df_1 ∧ ⋯ ∧ df_m)` is approximated
within `biasConst (m + 1) C₂ * t` by the continuous non-local integral energy built from the heat
kernel `k_t`. -/
theorem bias_bound {m : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin (m + 1) → M → ℝ} {C₂ t : ℝ}
    (hvol : riemannianTotalVolume I M = 1)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a))
    (hk : IsHeatKernel I k)
    (hS : IsHeatTaylorBounded I k f C₂)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    |contUpDirichletEnergy I (contEmpiricalForm (I := I) f hf) -
        (((m + 1).factorial : ℝ) * (2 * t) ^ (m + 1))⁻¹ *
          ∫ x, (∫ y : Fin (m + 1) → M,
            ((Matrix.of fun a b : Fin (m + 1) ↦ f a (y b) - f a x).det) ^ 2 *
              (∏ b : Fin (m + 1), k t x (y b))
            ∂(Measure.pi fun _ : Fin (m + 1) ↦ riemannianVolume I M))
          ∂riemannianVolume I M| ≤
      biasConst (m + 1) C₂ * t := by
  have htpos : 0 < t := ht.1
  have hf2 : ∀ a, ContMDiff I 𝓘(ℝ) 2 (f a) := fun a ↦ (hf a).of_le (by simp)
  have hf_cont : ∀ a, Continuous (f a) := fun a ↦ (hf a).continuous
  -- Define the pointwise integrand functions `g₁` (Gram det) and `g₂` (heat-integral det).
  let g₁ : M → ℝ := fun x ↦
    (Matrix.of fun a b : Fin (m + 1) ↦
      inner ℝ (TauCeti.Manifold.mgradient I (f a) x)
        (TauCeti.Manifold.mgradient I (f b) x)).det
  let g₂ : M → ℝ := fun x ↦
    (Matrix.of fun a b : Fin (m + 1) ↦
      (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
        ∂riemannianVolume I M).det
  -- Continuity of `g₁` and `g₂` on compact `M` gives integrability.
  have hg₁_cont : Continuous g₁ := by
    let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
      simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
    have heq : g₁ = fun x ↦ alternatingFormInner (TangentSpace I x) (m + 1)
        ((mextDerivₗ I m (contEmpiricalForm (I := I) f hf)).1 x)
        ((mextDerivₗ I m (contEmpiricalForm (I := I) f hf)).1 x) := by
      funext x
      rw [mextDerivₗ_apply, mextDeriv_contEmpiricalForm,
        alternatingFormInner_wedgeFamily_mextDeriv_ofFunction]
    rw [heq]
    have hsm : IsSmoothForm I (0 : ℕ∞ω) (mextDerivₗ I m (contEmpiricalForm (I := I) f hf)).1 :=
      (mextDerivₗ I m (contEmpiricalForm (I := I) f hf)).isSmoothForm.of_le bot_le
    exact (hsm.contMDiff_alternatingFormInner hsm).continuous
  have hg₂_cont : Continuous g₂ := by
    obtain ⟨hk_cont, _, _, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t htpos
    have hentry (a b : Fin (m + 1)) : Continuous (fun x : M ↦
        (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
          ∂riemannianVolume I M) := by
      refine continuous_const.mul (continuous_integral_of_continuous_prod (I := I) ?_)
      have h1 : Continuous (fun p : M × M ↦ f a p.1 - f a p.2) :=
        ((hf_cont a).comp continuous_fst).sub ((hf_cont a).comp continuous_snd)
      have h2 : Continuous (fun p : M × M ↦ f b p.1 - f b p.2) :=
        ((hf_cont b).comp continuous_fst).sub ((hf_cont b).comp continuous_snd)
      exact (hk_cont.mul h1).mul h2
    simp only [g₂, Matrix.det_apply]
    have hsum : ∀ s : Finset (Equiv.Perm (Fin (m + 1))),
        Continuous (fun x : M ↦ ∑ σ ∈ s,
          Equiv.Perm.sign σ • ∏ i : Fin (m + 1),
            ((1 / (2 * t)) * ∫ y, k t x y * (f (σ i) x - f (σ i) y) * (f i x - f i y)
              ∂riemannianVolume I M)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert σ s hσ ih =>
        simp only [Finset.sum_insert hσ]
        refine Continuous.add ?_ ih
        have hprod : ∀ t' : Finset (Fin (m + 1)),
            Continuous (fun x : M ↦ ∏ i ∈ t',
              ((1 / (2 * t)) * ∫ y, k t x y * (f (σ i) x - f (σ i) y) * (f i x - f i y)
                ∂riemannianVolume I M)) := by
          intro t'
          induction t' using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert i t' hi iht =>
            simp only [Finset.prod_insert hi]
            exact (hentry (σ i) i).mul iht
        exact (hprod Finset.univ).const_smul (Equiv.Perm.sign σ)
    exact hsum Finset.univ
  have hg₁_int : Integrable g₁ (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume hg₁_cont
  have hg₂_int : Integrable g₂ (riemannianVolume I M) :=
    integrable_continuous_riemannianVolume hg₂_cont
  -- Rewrite the LHS difference as `|∫ x, (g₁ x - g₂ x) dVol|`.
  have hlhs :
      contUpDirichletEnergy I (contEmpiricalForm (I := I) f hf) -
          (((m + 1).factorial : ℝ) * (2 * t) ^ (m + 1))⁻¹ *
            ∫ x, (∫ y : Fin (m + 1) → M,
              ((Matrix.of fun a b : Fin (m + 1) ↦ f a (y b) - f a x).det) ^ 2 *
                (∏ b : Fin (m + 1), k t x (y b))
              ∂(Measure.pi fun _ : Fin (m + 1) ↦ riemannianVolume I M))
            ∂riemannianVolume I M =
        ∫ x, (g₁ x - g₂ x) ∂riemannianVolume I M := by
    rw [contUpDirichletEnergy_contEmpiricalForm, ← integral_const_mul]
    have hg₂_eq :
        ∫ x, g₂ x ∂riemannianVolume I M =
          ∫ x, (((m + 1).factorial : ℝ) * (2 * t) ^ (m + 1))⁻¹ *
            (∫ y : Fin (m + 1) → M,
              ((Matrix.of fun a b : Fin (m + 1) ↦ f a (y b) - f a x).det) ^ 2 *
                (∏ b : Fin (m + 1), k t x (y b))
              ∂(Measure.pi fun _ : Fin (m + 1) ↦ riemannianVolume I M))
            ∂riemannianVolume I M := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact det_heatIntegral_eq_piIntegral hf_cont hk htpos x
    rw [← hg₂_eq, ← integral_sub hg₁_int hg₂_int]
  rw [hlhs]
  -- Pointwise bound on `|g₁ x - g₂ x|` via Lemmas 5 and 7.
  have hpt (x : M) : |g₁ x - g₂ x| ≤ biasConst (m + 1) C₂ * t := by
    rw [abs_sub_comm]
    have ha_pos : 0 < C₂ ^ 2 + C₂ / 2 := by
      have := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1; positivity
    have hC_ge : 1 ≤ max 1 (C₂ ^ 2 + C₂ / 2) := le_max_left _ _
    have hdet := abs_det_sub_det_le
      (Matrix.of fun a b : Fin (m + 1) ↦
        inner ℝ (TauCeti.Manifold.mgradient I (f a) x)
          (TauCeti.Manifold.mgradient I (f b) x))
      (Matrix.of fun a b : Fin (m + 1) ↦
        (1 / (2 * t)) * ∫ y, k t x y * (f a x - f a y) * (f b x - f b y)
          ∂riemannianVolume I M)
      ha_pos hC_ge ht
      (fun a b ↦ abs_inner_mgradient_le hf2 hS a b x)
      (fun a b ↦ (abs_inner_mgradient_sub_heatIntegral_le hf2 hk hS ht a b x).trans (by
        have : C₂ ^ 2 + C₂ / 2 ≤ max 1 (C₂ ^ 2 + C₂ / 2) := le_max_right _ _
        gcongr))
    simpa only [biasConst_def, g₁, g₂] using hdet
  -- Integrate the uniform pointwise bound over the unit-volume manifold.
  have hprob : (riemannianVolume I M).real univ = 1 := by
    rw [← riemannianTotalVolume_def, hvol]
  calc |∫ x, (g₁ x - g₂ x) ∂riemannianVolume I M|
      ≤ ∫ x, |g₁ x - g₂ x| ∂riemannianVolume I M := abs_integral_le_integral_abs
    _ ≤ ∫ _x, biasConst (m + 1) C₂ * t ∂riemannianVolume I M := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = biasConst (m + 1) C₂ * t := by
        rw [integral_const, smul_eq_mul, hprob, one_mul]

end BiasBound


end Papers.arxiv_2504_03427
