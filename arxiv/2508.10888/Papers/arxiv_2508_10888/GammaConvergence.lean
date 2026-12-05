module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.GammaDecomposition
public import PaperLib.Analysis.CalculusOfVariations.FilterGamma

import Papers.arxiv_2508_10888.PolishWeak
import Papers.arxiv_2508_10888.BoundsAndRobustness
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Convergence and Limit to `GW_2` for Conic Gromov–Wasserstein

Formalizes the liminf estimate (Corollary 2), `Γ`-convergence theorem (Theorem 14), and
convergence of minimal values and optimal semi-couplings to
`GW_2` (Corollary 3) in Section 4.2 of `CGW_arXiv_revised.tex`
(`arXiv:2508.10888v2`) on arbitrary Polish measure networks under standard Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 4.2, Corollary 2 (`\label{cor:liminf_bound}`, lines 954–960):
    `liminf_augmentedCGWLoss_ge_filter`, `liminf_augmentedCGWLoss_ge`.
  - Section 4.2, Theorem 14 (`\label{thm:Gamma_convergence}`, lines 889–909): `limitCGWLoss`,
    `tendstoGammaFilter_augmentedCGWLoss_of_tendsto`, `tendstoGammaFilter_augmentedCGWLoss`,
    `tendstoGamma_augmentedCGWLoss`.
  - Section 4.2, Corollary 3 (`\label{cor:Gamma_convergence_to_GW}`, lines 1032–1038):
    `tendsto_cgwDist_atTop_gwDist`, `exists_subseq_tendsto_optimal_cgwDist`,
    `isCoupling_and_optimal_gwDist_of_tendsto_optimal_cgwDist`,
    `exists_subseq_tendsto_optimal_gwDist`.

## Formalization Notes

- Section 4.2, Corollary 3 (`CGW_arXiv_revised.tex:1032-1038`): since `gwDist 2` in `Defs.lean`
  includes the `1 / 2`
  factor of `GW_2`, the limit as `δ → ∞` is `2 * Real.sqrt (2 * C) * gwDist 2 NX NY` (the source
  statement omits the factor of `2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v

/-! ### 1. Section 4.2: Liminf Estimate, Γ-Convergence, and Convergence to `GW_2` -/

section GammaConvergence

private lemma exists_omega_diff_bound (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| ≤ M := by
  obtain ⟨MX, hMX⟩ := NX.bdd_ω; obtain ⟨MY, hMY⟩ := NY.bdd_ω
  refine ⟨max (max MX 0) (max MY 0), (le_max_right MX 0).trans (le_max_left _ _),
    fun q ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [NX.nonneg_ω (q.1.1, q.2.1), hMY (q.1.2, q.2.2),
      (le_max_left MY 0).trans (le_max_right (max MX 0) (max MY 0))]
  · linarith [NY.nonneg_ω (q.1.2, q.2.2), hMX (q.1.1, q.2.1),
      (le_max_left MX 0).trans (le_max_left (max MX 0) (max MY 0))]

private lemma lscOn_const_mul {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    {c : ℝ} (hc : 0 ≤ c) (hf : LowerSemicontinuousOn f s) :
    LowerSemicontinuousOn (fun x ↦ c * f x) s := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa only [zero_mul] using continuousOn_const.lowerSemicontinuousOn
  · intro x hx y hy
    filter_upwards [hf x hx (y / c) ((div_lt_iff₀' hcpos).2 hy)] with z hz
    exact (div_lt_iff₀' hcpos).1 hz

private lemma lowerSemicontinuous_restrict_ereal {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {f : FiniteMeasure (NX.Carrier × NY.Carrier) ×
        FiniteMeasure (NX.Carrier × NY.Carrier) → ℝ}
    (hf : LowerSemicontinuousOn f
      {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ})
    {ι : Type*} {l : Filter ι} {p : SemiCouplingSpace NX NY} {u : ι → SemiCouplingSpace NX NY}
    (hu : Tendsto u l (𝓝 p)) :
    (f p.1 : EReal) ≤ liminf (fun ν ↦ (f (u ν).1 : EReal)) l := by
  rw [le_liminf_iff]; intro y hy
  induction y using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim ((EReal.coe_lt_top _).not_ge hy.le)
  | coe r =>
    have hlt : r < f p.1 := EReal.coe_lt_coe_iff.1 hy
    have hev : ∀ᶠ q : SemiCouplingSpace NX NY in 𝓝 p, r < f q.1 := by
      have hnh := eventually_nhdsWithin_iff.1 (hf p.1 p.2 r hlt)
      exact ((continuous_subtype_val.tendsto p).eventually hnh).mono fun q hq ↦ hq q.2
    exact (hu.eventually hev).mono fun _ h ↦ EReal.coe_lt_coe_iff.2 h

private lemma augmentedCGWLoss_ge_sub_bound {δ₁ δ₂ δ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hδ₂ : δ₂ ≤ δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) {C C' R M : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R) (hM : 0 ≤ M)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hω : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| ≤ M)
    (hδ₁R : M / (2 * δ₁) ≤ R) {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    augmentedCGWLoss δ₁ Ω NX NY γ₀ γ₁ + 8 * (δ₂ ^ 2 - δ₁ ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ -
        ((C' / 2) * (M ^ 4 * NX.μ.real Set.univ * NY.μ.real Set.univ)) / δ₁ ^ 2 ≤
      augmentedCGWLoss δ Ω NX NY γ₀ γ₁ := by
  have hδpos : 0 < δ := hδ₁.trans_le (hδ₁₂.trans hδ₂)
  have hδR : M / (2 * δ) ≤ R :=
    (div_le_div_of_nonneg_left hM (by positivity) (by linarith)).trans hδ₁R
  rw [augmentedCGWLoss_eq_decomposition hδ₁ hΩ hlo hhi NX NY hω hδ₁R hγ,
    augmentedCGWLoss_eq_decomposition hδpos hΩ hlo hhi NX NY hω hδR hγ]
  have hU_le : (δ₂ ^ 2 - δ₁ ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ ≤
      (δ ^ 2 - δ₁ ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ :=
    mul_le_mul_of_nonneg_right (by nlinarith [hδ₁, hδ₁₂, hδ₂]) (cgwFunctionalU_nonneg hγ)
  have hC'nn : 0 ≤ C' := (hasQuarticUpperBound_iff.1 hhi).2.1
  have hW₁ := mul_nonneg (div_nonneg hC'nn (by positivity : 0 ≤ 2 * δ₁ ^ 2))
    (cgwFunctionalW_nonneg hδ₁ hlo hC'nn NX NY γ₀ γ₁)
  have hWδ_le := cgwFunctionalW_le hδpos hΩ hlo hhi hM NX NY hω hδR hγ
  have hWδ_term : C' / (2 * δ ^ 2) * cgwFunctionalW δ C C' Ω NX NY γ₀ γ₁ ≤
      ((C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)) / δ₁ ^ 2 := by
    have hinv : δ₁ ^ 2 ≤ δ ^ 2 := by nlinarith [hδ₁, hδ₁₂, hδ₂]
    calc C' / (2 * δ ^ 2) * cgwFunctionalW δ C C' Ω NX NY γ₀ γ₁
        ≤ C' / (2 * δ ^ 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ) :=
          mul_le_mul_of_nonneg_left hWδ_le (div_nonneg hC'nn (by positivity))
      _ = ((C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)) / δ ^ 2 := by ring
      _ ≤ ((C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)) / δ₁ ^ 2 := by
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ₁) hinv
  linarith

/-- Filter-indexed **Corollary 2**: uniform `liminf` lower bound
along any proper filter `l` with `δ_f → ∞` and `u → p` in `SemiCouplingSpace NX NY`. -/
theorem liminf_augmentedCGWLoss_ge_filter {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ₁ δ₂ : ℝ}, δ₀ ≤ δ₁ → δ₁ ≤ δ₂ →
      ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {δ_f : ι → ℝ}, Tendsto δ_f l atTop →
      ∀ {p : SemiCouplingSpace NX NY} {u : ι → SemiCouplingSpace NX NY},
      Tendsto u l (𝓝 p) →
      (augmentedCGWLoss δ₁ Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal) +
        ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
          cgwFunctionalU NX NY p.1.1.toMeasure p.1.2.toMeasure : ℝ) : EReal) -
        ((K / δ₁ ^ 2 : ℝ) : EReal) ≤
        liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
          (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l := by
  obtain ⟨M, hM, hω⟩ := exists_omega_diff_bound NX NY
  have hC'nn : 0 ≤ C' := (hasQuarticUpperBound_iff.1 hhi).2.1
  set δ₀ : ℝ := (M + 1) / (2 * R)
  have hR : 0 < R := (hasQuarticUpperBound_iff.1 hhi).2.2.1
  have hδ₀ : 0 < δ₀ := by positivity
  set K : ℝ := (C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)
  have hK : 0 ≤ K := by positivity
  refine ⟨δ₀, hδ₀, K, hK, fun {δ₁ δ₂} hδ₁₀ hδ₁₂ {ι l} _ {δ_f} hδ {p u} hu ↦ ?_⟩
  have hδ₁ : 0 < δ₁ := hδ₀.trans_le hδ₁₀
  have hδ₁R : M / (2 * δ₁) ≤ R := by
    have hM1 : M ≤ M + 1 := by linarith
    calc M / (2 * δ₁) ≤ (M + 1) / (2 * δ₀) := by gcongr
      _ = R := by dsimp only [δ₀]; field_simp [hR.ne']
  have hlsc₁ := lowerSemicontinuous_restrict_ereal
    (lowerSemicontinuousOn_augmentedCGWLoss hδ₁ hΩ hΩc NX NY) hu
  have hsc_U := lowerSemicontinuous_restrict_ereal
    (lscOn_const_mul (by nlinarith [hδ₁, hδ₁₂] : 0 ≤ 8 * (δ₂ ^ 2 - δ₁ ^ 2))
      (lowerSemicontinuousOn_cgwFunctionalU NX NY)) hu
  have hev : ∀ᶠ ν in l,
      (augmentedCGWLoss δ₁ Ω NX NY (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal) +
        ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
          cgwFunctionalU NX NY (u ν).1.1.toMeasure (u ν).1.2.toMeasure : ℝ) : EReal) +
        ((- (K / δ₁ ^ 2) : ℝ) : EReal) ≤
      (augmentedCGWLoss (δ_f ν) Ω NX NY (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal) := by
    filter_upwards [hδ.eventually_ge_atTop δ₂] with ν hν
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hpt := augmentedCGWLoss_ge_sub_bound hδ₁ hδ₁₂ hν hΩ hlo hhi hM NX NY hω hδ₁R (u ν).2
    dsimp only [K]; linarith
  calc (augmentedCGWLoss δ₁ Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal) +
        ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
          cgwFunctionalU NX NY p.1.1.toMeasure p.1.2.toMeasure : ℝ) : EReal) -
        ((K / δ₁ ^ 2 : ℝ) : EReal)
      = (augmentedCGWLoss δ₁ Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal) +
          ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
            cgwFunctionalU NX NY p.1.1.toMeasure p.1.2.toMeasure : ℝ) : EReal) +
          ((- (K / δ₁ ^ 2) : ℝ) : EReal) := by rw [sub_eq_add_neg, EReal.coe_neg]
    _ ≤ liminf (fun ν ↦ (augmentedCGWLoss δ₁ Ω NX NY
            (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l +
          liminf (fun ν ↦ ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
            cgwFunctionalU NX NY (u ν).1.1.toMeasure (u ν).1.2.toMeasure : ℝ) : EReal)) l +
          liminf (fun _ : ι ↦ ((- (K / δ₁ ^ 2) : ℝ) : EReal)) l := by
          rw [liminf_const]; exact add_le_add (add_le_add hlsc₁ hsc_U) le_rfl
    _ ≤ liminf (fun ν ↦ ((augmentedCGWLoss δ₁ Ω NX NY
            (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal) +
          ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
            cgwFunctionalU NX NY (u ν).1.1.toMeasure (u ν).1.2.toMeasure : ℝ) : EReal)) +
          ((- (K / δ₁ ^ 2) : ℝ) : EReal)) l :=
          (add_le_add EReal.le_liminf_add le_rfl).trans EReal.le_liminf_add
    _ ≤ liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
            (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l :=
          liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)

/-- **Corollary 2**: Sequential `liminf` lower bound for
`augmentedCGWLoss` along `δ_n → ∞` and `(γ_{0,n}, γ_{1,n}) → (γ₀, γ₁)`. -/
theorem liminf_augmentedCGWLoss_ge {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ₁ δ₂ : ℝ}, δ₀ ≤ δ₁ → δ₁ ≤ δ₂ →
      ∀ {δ_n : ℕ → ℝ}, Tendsto δ_n atTop atTop →
      ∀ {p : SemiCouplingSpace NX NY} {u : ℕ → SemiCouplingSpace NX NY},
      Tendsto u atTop (𝓝 p) →
      (augmentedCGWLoss δ₁ Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal) +
        ((8 * (δ₂ ^ 2 - δ₁ ^ 2) *
          cgwFunctionalU NX NY p.1.1.toMeasure p.1.2.toMeasure : ℝ) : EReal) -
        ((K / δ₁ ^ 2 : ℝ) : EReal) ≤
        liminf (fun n ↦ (augmentedCGWLoss (δ_n n) Ω NX NY
          (u n).1.1.toMeasure (u n).1.2.toMeasure : EReal)) atTop := by
  obtain ⟨δ₀, hδ₀, K, hK, h⟩ := liminf_augmentedCGWLoss_ge_filter hΩ hΩc hlo hhi NX NY
  exact ⟨δ₀, hδ₀, K, hK, fun h1 h2 δ_n hδ p u hu ↦ h h1 h2 hδ hu⟩

/-- **Section 4.2 (`CGW_arXiv_revised.tex:889-902`)**: Limiting `Γ`-functional `H_∞` on
`Γ(μ_X, μ_Y)` extended to `EReal`. -/
def limitCGWLoss (C : ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : EReal := by
  classical
  exact if γ₀ = 0 ∨ γ₁ = 0 then 0
  else if 0 < NX.μ.real Set.univ ∧
      γ₁ = ENNReal.ofReal (NY.μ.real Set.univ / NX.μ.real Set.univ) • γ₀ then
    ((2 * C * (NY.μ.real Set.univ / NX.μ.real Set.univ) *
      ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(γ₀.prod γ₀) : ℝ) : EReal)
  else ⊤

theorem limitCGWLoss_eq_zero_of_zero (C : ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (h : γ₀ = 0 ∨ γ₁ = 0) :
    limitCGWLoss C NX NY γ₀ γ₁ = 0 := by
  dsimp only [limitCGWLoss]; split_ifs; rfl

theorem limitCGWLoss_eq_of_smul (C : ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ₀ : γ₀ ≠ 0) (hγ₁ : γ₁ ≠ 0)
    (hX : 0 < NX.μ.real Set.univ)
    (hsmul : γ₁ = ENNReal.ofReal (NY.μ.real Set.univ / NX.μ.real Set.univ) • γ₀) :
    limitCGWLoss C NX NY γ₀ γ₁ =
      ((2 * C * (NY.μ.real Set.univ / NX.μ.real Set.univ) *
        ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(γ₀.prod γ₀) : ℝ) : EReal) := by
  dsimp only [limitCGWLoss]
  split_ifs with h1 h2
  · exact False.elim (h1.elim hγ₀ hγ₁)
  · rfl
  · exact False.elim (h2 ⟨hX, hsmul⟩)

theorem limitCGWLoss_eq_top (C : ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ₀ : γ₀ ≠ 0) (hγ₁ : γ₁ ≠ 0)
    (hnot : ¬ (0 < NX.μ.real Set.univ ∧
      γ₁ = ENNReal.ofReal (NY.μ.real Set.univ / NX.μ.real Set.univ) • γ₀)) :
    limitCGWLoss C NX NY γ₀ γ₁ = ⊤ := by
  dsimp only [limitCGWLoss]
  split_ifs with h1
  · exact False.elim (h1.elim hγ₀ hγ₁)
  · rfl

private lemma augmentedCGWLoss_eq_zero_of_zero (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ)
    (hz : γ₀ = 0 ∨ γ₁ = 0) :
    augmentedCGWLoss δ Ω NX NY γ₀ γ₁ = 0 := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  rw [augmentedCGWLoss_eq δ hΩ hγ]
  rcases hz with rfl | rfl
  · have hX : NX.μ = 0 := by rw [← hγ.fst_eq, Measure.map_zero]
    have hP : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) 0 γ₁ 0 γ₁ = 0 := by
      rw [prodHellingerPairing_eq_of_ac (measurable_cgwDistortionKernel δ NX NY hΩ)
        (fun q ↦ by rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _)
        (Measure.zero_le _).absolutelyContinuous .rfl
        (Measure.zero_le _).absolutelyContinuous .rfl]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_zero γ₁)] with q hq
      simp [hq]
    simp [hX, hP]
  · have hY : NY.μ = 0 := by rw [← hγ.snd_eq, Measure.map_zero]
    have hP : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ 0 γ₀ 0 = 0 := by
      rw [prodHellingerPairing_eq_of_ac (measurable_cgwDistortionKernel δ NX NY hΩ)
        (fun q ↦ by rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _)
        .rfl (Measure.zero_le _).absolutelyContinuous
        .rfl (Measure.zero_le _).absolutelyContinuous]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_zero γ₀)] with q hq
      simp [hq]
    simp [hY, hP]

private lemma augmentedCGWLoss_le_quadratic_bound {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) {C : ℝ} (hlo : HasQuadraticLowerBound Ω C)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    augmentedCGWLoss δ Ω NX NY γ₀ γ₁ ≤
      8 * δ ^ 2 * cgwFunctionalU NX NY γ₀ γ₁ + 2 * C * cgwFunctionalV NX NY γ₀ γ₁ := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  obtain ⟨hCnn, hlo_pt⟩ := hasQuadraticLowerBound_iff.1 hlo
  obtain ⟨M, _, hω⟩ := exists_omega_diff_bound NX NY
  let Φ : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ := fun q ↦
    1 + (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2
  have hpt : ∀ q, Φ q ≤ cgwDistortionKernel δ Ω NX NY q := fun q ↦ by
    have hz0 : 0 ≤ |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ) := by positivity
    have h1 := hlo_pt _ hz0; rw [div_pow, sq_abs] at h1
    rw [cgwDistortionKernel_apply]; dsimp only [Φ]
    have heq : 1 - C * ((NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 / (2 * δ) ^ 2) =
        1 + (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 := by
      field_simp [hδ.ne']; ring
    linarith [h1, heq]
  have hmono : prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ ≤
      prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ := by
    refine prodHellingerPairing_mono
      (measurable_const.add (measurable_const.mul (measurable_cgwDiffSq NX NY)))
      (measurable_cgwDistortionKernel δ NX NY hΩ) (M := 1 + (C / (4 * δ ^ 2)) * M ^ 2)
      (fun q ↦ ?_) (fun q ↦ ?_) hpt γ₀ γ₁ γ₀ γ₁
    · refine (abs_add_le _ _).trans ?_; rw [abs_one]
      have hterm : |(-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2| ≤
          (C / (4 * δ ^ 2)) * M ^ 2 := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hCnn,
          abs_of_nonneg (by positivity : 0 ≤ 4 * δ ^ 2), abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω q) 2
      change _ ≤ 1 + (C / (4 * δ ^ 2)) * M ^ 2
      exact add_le_add_right hterm 1
    · rw [cgwDistortionKernel_apply, abs_of_nonneg (hΩ.nonneg _)]
      have hC0 : 0 ≤ (C / (4 * δ ^ 2)) * M ^ 2 :=
        mul_nonneg (div_nonneg hCnn (by positivity)) (sq_nonneg _)
      exact (hΩ.le_one _).trans (le_add_of_nonneg_right hC0)
  rw [prodHellingerPairing_one_sub_sq hδ hCnn NX NY hω γ₀ γ₁] at hmono
  rw [augmentedCGWLoss_eq δ hΩ hγ, cgwFunctionalU_def]
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 8 * δ ^ 2)
  have hid : 8 * δ ^ 2 * (prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ +
      (-C / (4 * δ ^ 2)) * cgwFunctionalV NX NY γ₀ γ₁) =
      8 * δ ^ 2 * prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ -
        2 * C * cgwFunctionalV NX NY γ₀ γ₁ := by field_simp [hδ.ne']; ring
  linarith

/-- General filter-indexed **Theorem 14**:
`TendstoGammaFilter l (fun ν p ↦ augmentedCGWLoss (δ_f ν) Ω NX NY p.1 p.2) (limitCGWLoss C NX NY)`
along any proper filter `l` with `Tendsto δ_f l atTop`. -/
theorem tendstoGammaFilter_augmentedCGWLoss_of_tendsto {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) {ι : Type*} {l : Filter ι}
    [l.NeBot] {δ_f : ι → ℝ} (hδ : Tendsto δ_f l atTop) :
    PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter l
      (fun ν (p : SemiCouplingSpace NX NY) ↦
        (augmentedCGWLoss (δ_f ν) Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal))
      (fun p : SemiCouplingSpace NX NY ↦
        limitCGWLoss C NX NY p.1.1.toMeasure p.1.2.toMeasure) := by
  obtain ⟨δ₀, hδ₀, K, hK, hcor⟩ := liminf_augmentedCGWLoss_ge_filter hΩ hΩc hlo hhi NX NY
  obtain ⟨_, hC'nn, hR, _⟩ := hasQuarticUpperBound_iff.1 hhi
  obtain ⟨M, hM, hω⟩ := exists_omega_diff_bound NX NY
  set δ_cut : ℝ := max δ₀ ((M + 1) / (2 * R))
  have hδ_cut : 0 < δ_cut := lt_of_lt_of_le hδ₀ (le_max_left _ _)
  have hδ_cut_R : ∀ {δ₁ : ℝ}, δ_cut ≤ δ₁ → M / (2 * δ₁) ≤ R := fun {δ₁} h ↦ by
    have h1 : (M + 1) / (2 * R) ≤ δ₁ := (le_max_right _ _).trans h
    have hM1 : M ≤ M + 1 := by linarith
    calc M / (2 * δ₁) ≤ (M + 1) / (2 * ((M + 1) / (2 * R))) := by gcongr
      _ = R := by field_simp [hR.ne']
  constructor
  · intro p u hu
    dsimp only
    let γ₀ := p.1.1.toMeasure; let γ₁ := p.1.2.toMeasure; have hp := p.2
    change limitCGWLoss C NX NY γ₀ γ₁ ≤ _
    by_cases hzero : γ₀ = 0 ∨ γ₁ = 0
    · rw [limitCGWLoss_eq_zero_of_zero C NX NY hzero]
      exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun ν ↦
        EReal.coe_nonneg.2 (augmentedCGWLoss_nonneg (δ_f ν) hΩ (u ν).2))
    · have hγ₀ : γ₀ ≠ 0 := (not_or.1 hzero).1; have hγ₁ : γ₁ ≠ 0 := (not_or.1 hzero).2
      by_cases hsmul : 0 < NX.μ.real Set.univ ∧
          γ₁ = ENNReal.ofReal (NY.μ.real Set.univ / NX.μ.real Set.univ) • γ₀
      · rw [limitCGWLoss_eq_of_smul C NX NY hγ₀ hγ₁ hsmul.1 hsmul.2]
        set L : ℝ := 2 * C * (NY.μ.real Set.univ / NX.μ.real Set.univ) *
          ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(γ₀.prod γ₀)
        have hU0 : cgwFunctionalU NX NY γ₀ γ₁ = 0 :=
          (cgwFunctionalU_eq_zero_iff_cases hp).2 (Or.inr (Or.inr hsmul))
        have hV : 2 * C * cgwFunctionalV NX NY γ₀ γ₁ = L := by
          have := hp.isFiniteMeasure_fst
          rw [hsmul.2, cgwFunctionalV_eq_of_eq_smul NX NY γ₀ (div_nonneg measureReal_nonneg
            measureReal_nonneg)]; dsimp only [L]; ring
        set K₁ : ℝ := K + (C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)
        have hK₁ : 0 ≤ K₁ := by positivity
        have heps : ∀ ε : ℝ, 0 < ε → ((L - ε : ℝ) : EReal) ≤
            liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
              (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l := fun ε hε ↦ by
          set δ₁ : ℝ := max δ_cut (Real.sqrt (K₁ / ε) + 1)
          have hδ₁c : δ_cut ≤ δ₁ := le_max_left _ _
          have hδ₁pos : 0 < δ₁ := hδ_cut.trans_le hδ₁c
          have hδ₁sq : K₁ / ε ≤ δ₁ ^ 2 := by
            have h1 : Real.sqrt (K₁ / ε) ≤ δ₁ := by
              have : Real.sqrt (K₁ / ε) + 1 ≤ δ₁ := le_max_right _ _; linarith
            calc K₁ / ε = Real.sqrt (K₁ / ε) ^ 2 := (Real.sq_sqrt (div_nonneg hK₁ hε.le)).symm
              _ ≤ δ₁ ^ 2 := by gcongr
          have hK₁_le : K₁ / δ₁ ^ 2 ≤ ε := by
            rw [div_le_iff₀ (sq_pos_of_pos hδ₁pos)]
            calc K₁ = (K₁ / ε) * ε := by field_simp [hε.ne']
              _ ≤ δ₁ ^ 2 * ε := by gcongr
              _ = ε * δ₁ ^ 2 := mul_comm _ _
          have h1 := hcor ((le_max_left _ _).trans hδ₁c) (le_rfl : δ₁ ≤ δ₁) hδ hu
          have hdecomp := augmentedCGWLoss_eq_decomposition hδ₁pos hΩ hlo hhi NX NY hω
            (hδ_cut_R hδ₁c) hp
          have hWle := cgwFunctionalW_le hδ₁pos hΩ hlo hhi hM NX NY hω (hδ_cut_R hδ₁c) hp
          have hW_term : C' / (2 * δ₁ ^ 2) * cgwFunctionalW δ₁ C C' Ω NX NY γ₀ γ₁ ≤
              ((C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)) / δ₁ ^ 2 := by
            calc C' / (2 * δ₁ ^ 2) * cgwFunctionalW δ₁ C C' Ω NX NY γ₀ γ₁
                ≤ C' / (2 * δ₁ ^ 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ) :=
                  mul_le_mul_of_nonneg_left hWle (div_nonneg hC'nn (by positivity))
              _ = ((C' / 2) * (M ^ 4 * NX.μ.real univ * NY.μ.real univ)) / δ₁ ^ 2 := by ring
          have hreal_le : L - ε ≤ augmentedCGWLoss δ₁ Ω NX NY γ₀ γ₁ +
              8 * (δ₁ ^ 2 - δ₁ ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ - K / δ₁ ^ 2 := by
            rw [hdecomp, hU0, hV]; dsimp only [K₁] at hK₁_le; rw [add_div] at hK₁_le; linarith
          have h1' :
              ((augmentedCGWLoss δ₁ Ω NX NY γ₀ γ₁ +
                8 * (δ₁ ^ 2 - δ₁ ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ - K / δ₁ ^ 2 : ℝ) : EReal) ≤
              liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
                (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l := by
            simpa only [EReal.coe_sub, EReal.coe_add] using h1
          exact (EReal.coe_le_coe_iff.2 hreal_le).trans h1'
        by_contra! hlt
        set x := liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
          (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l
        have hx_ne_bot : x ≠ ⊥ := fun hbot ↦
          not_le_of_gt (EReal.bot_lt_coe (L - 1)) (hbot ▸ heps 1 zero_lt_one)
        have hx_ne_top : x ≠ ⊤ := hlt.ne_top
        have hx_coe : x = (x.toReal : EReal) := (EReal.coe_toReal hx_ne_top hx_ne_bot).symm
        have hr : x.toReal < L := EReal.coe_lt_coe_iff.1 (hx_coe ▸ hlt)
        have hbad : L - (L - x.toReal) / 2 ≤ x.toReal :=
          EReal.coe_le_coe_iff.1 (hx_coe ▸ heps ((L - x.toReal) / 2) (by linarith))
        linarith
      · rw [limitCGWLoss_eq_top C NX NY hγ₀ hγ₁ hsmul]
        have hUpos : 0 < cgwFunctionalU NX NY γ₀ γ₁ := lt_of_le_of_ne (cgwFunctionalU_nonneg hp)
          (Ne.symm ((cgwFunctionalU_eq_zero_iff_cases hp).not.2
            (fun h ↦ h.elim hγ₀ (fun h ↦ h.elim hγ₁ hsmul))))
        have hge_all : ∀ r : ℝ, (r : EReal) ≤
            liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
              (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l := fun r ↦ by
          set A : ℝ := max 0 (r - augmentedCGWLoss δ_cut Ω NX NY γ₀ γ₁ + K / δ_cut ^ 2)
          set δ₂ : ℝ := δ_cut + Real.sqrt (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) + 1
          have hs_nn : 0 ≤ Real.sqrt (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) := Real.sqrt_nonneg _
          have hδ₁₂ : δ_cut ≤ δ₂ := by dsimp only [δ₂]; linarith
          have hsq : A / (8 * cgwFunctionalU NX NY γ₀ γ₁) ≤ δ₂ ^ 2 - δ_cut ^ 2 := by
            have h1 : Real.sqrt (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) ≤ δ₂ - δ_cut := by
              dsimp only [δ₂]; linarith
            have h2 : Real.sqrt (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) ≤ δ₂ + δ_cut := by
              dsimp only [δ₂]; linarith
            calc A / (8 * cgwFunctionalU NX NY γ₀ γ₁)
                = Real.sqrt (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) *
                    Real.sqrt (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) :=
                  (Real.mul_self_sqrt (div_nonneg (le_max_left _ _) (by positivity))).symm
              _ ≤ (δ₂ - δ_cut) * (δ₂ + δ_cut) := mul_le_mul h1 h2 hs_nn (by linarith)
              _ = δ₂ ^ 2 - δ_cut ^ 2 := by ring
          have hreal : r ≤ augmentedCGWLoss δ_cut Ω NX NY γ₀ γ₁ +
              8 * (δ₂ ^ 2 - δ_cut ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ - K / δ_cut ^ 2 := by
            have h8U : 0 < 8 * cgwFunctionalU NX NY γ₀ γ₁ := by positivity
            have hmul : A ≤ 8 * (δ₂ ^ 2 - δ_cut ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ := by
              calc A = (A / (8 * cgwFunctionalU NX NY γ₀ γ₁)) *
                    (8 * cgwFunctionalU NX NY γ₀ γ₁) := by field_simp [h8U.ne']
                _ ≤ (δ₂ ^ 2 - δ_cut ^ 2) * (8 * cgwFunctionalU NX NY γ₀ γ₁) := by gcongr
                _ = 8 * (δ₂ ^ 2 - δ_cut ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ := by ring
            have := le_max_right (0 : ℝ) (r - augmentedCGWLoss δ_cut Ω NX NY γ₀ γ₁ + K / δ_cut ^ 2)
            linarith
          have hcor' := hcor (le_max_left _ _) hδ₁₂ hδ hu
          change (augmentedCGWLoss δ_cut Ω NX NY γ₀ γ₁ : EReal) +
            ((8 * (δ₂ ^ 2 - δ_cut ^ 2) * cgwFunctionalU NX NY γ₀ γ₁ : ℝ) : EReal) -
            ((K / δ_cut ^ 2 : ℝ) : EReal) ≤ _ at hcor'
          refine le_trans ?_ hcor'
          rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]; exact hreal
        set x := liminf (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY
          (u ν).1.1.toMeasure (u ν).1.2.toMeasure : EReal)) l
        have hx_nn : 0 ≤ x := le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun ν ↦
          EReal.coe_nonneg.2 (augmentedCGWLoss_nonneg (δ_f ν) hΩ (u ν).2))
        by_contra! hlt
        have hx_coe : x = (x.toReal : EReal) :=
          (EReal.coe_toReal hlt.ne (lt_of_lt_of_le (EReal.bot_lt_coe 0) hx_nn).ne').symm
        have hbad : x.toReal + 1 ≤ x.toReal :=
          EReal.coe_le_coe_iff.1 (hx_coe ▸ hge_all (x.toReal + 1))
        linarith
  · intro p
    dsimp only
    refine ⟨fun _ ↦ p, tendsto_const_nhds, ?_⟩
    let γ₀ := p.1.1.toMeasure; let γ₁ := p.1.2.toMeasure; have hp := p.2
    change limsup (fun ν ↦ (augmentedCGWLoss (δ_f ν) Ω NX NY γ₀ γ₁ : EReal)) l ≤
      limitCGWLoss C NX NY γ₀ γ₁
    by_cases hzero : γ₀ = 0 ∨ γ₁ = 0
    · rw [limitCGWLoss_eq_zero_of_zero C NX NY hzero]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun ν ↦ ?_)
      rw [augmentedCGWLoss_eq_zero_of_zero (δ_f ν) hΩ hp hzero]; rfl
    · have hγ₀ : γ₀ ≠ 0 := (not_or.1 hzero).1; have hγ₁ : γ₁ ≠ 0 := (not_or.1 hzero).2
      by_cases hsmul : 0 < NX.μ.real Set.univ ∧
          γ₁ = ENNReal.ofReal (NY.μ.real Set.univ / NX.μ.real Set.univ) • γ₀
      · rw [limitCGWLoss_eq_of_smul C NX NY hγ₀ hγ₁ hsmul.1 hsmul.2]
        have hU0 : cgwFunctionalU NX NY γ₀ γ₁ = 0 :=
          (cgwFunctionalU_eq_zero_iff_cases hp).2 (Or.inr (Or.inr hsmul))
        have hV : 2 * C * cgwFunctionalV NX NY γ₀ γ₁ =
            2 * C * (NY.μ.real Set.univ / NX.μ.real Set.univ) *
              ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(γ₀.prod γ₀) := by
          have := hp.isFiniteMeasure_fst
          rw [hsmul.2, cgwFunctionalV_eq_of_eq_smul NX NY γ₀ (div_nonneg measureReal_nonneg
            measureReal_nonneg)]; ring
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hδ.eventually_gt_atTop 0] with ν hν
        rw [EReal.coe_le_coe_iff]
        calc augmentedCGWLoss (δ_f ν) Ω NX NY γ₀ γ₁
            ≤ 8 * δ_f ν ^ 2 * cgwFunctionalU NX NY γ₀ γ₁ + 2 * C * cgwFunctionalV NX NY γ₀ γ₁ :=
              augmentedCGWLoss_le_quadratic_bound hν hΩ hlo NX NY hp
          _ = _ := by rw [hU0, mul_zero, zero_add, hV]
      · rw [limitCGWLoss_eq_top C NX NY hγ₀ hγ₁ hsmul]; exact le_top

/-- **Theorem 14 (`\label{thm:Gamma_convergence}`, filter form)**:
`TauCeti.TendstoGammaFilter atTop` as `δ → ∞` over `ℝ`. -/
theorem tendstoGammaFilter_augmentedCGWLoss {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter (atTop : Filter ℝ)
      (fun δ (p : SemiCouplingSpace NX NY) ↦
        (augmentedCGWLoss δ Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal))
      (fun p : SemiCouplingSpace NX NY ↦
        limitCGWLoss C NX NY p.1.1.toMeasure p.1.2.toMeasure) :=
  tendstoGammaFilter_augmentedCGWLoss_of_tendsto hΩ hΩc hlo hhi NX NY tendsto_id

/-- **Theorem 14 (`\label{thm:Gamma_convergence}`, sequential form)**:
`TauCeti.TendstoGamma` for any sequence `δ_n → ∞`. -/
theorem tendstoGamma_augmentedCGWLoss {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop atTop) :
    TauCeti.TendstoGamma
      (fun n (p : SemiCouplingSpace NX NY) ↦
        (augmentedCGWLoss (δ n) Ω NX NY p.1.1.toMeasure p.1.2.toMeasure : EReal))
      (fun p : SemiCouplingSpace NX NY ↦
        limitCGWLoss C NX NY p.1.1.toMeasure p.1.2.toMeasure) :=
  PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_atTop_iff.1
    (tendstoGammaFilter_augmentedCGWLoss_of_tendsto hΩ hΩc hlo hhi NX NY hδ)

private lemma gromovWassersteinDistortion_two_sq_eq (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) (hX : NX.IsProbability) (hY : NY.IsProbability)
    {π : Measure (NX.Carrier × NY.Carrier)} (hπ : TauCeti.IsCoupling π NX.μ NY.μ) :
    TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π ≠ ⊤ ∧
      (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π).toReal ^ 2 =
        ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(π.prod π) := by
  have : IsProbabilityMeasure NX.μ := hX.isProbabilityMeasure
  have : IsProbabilityMeasure NY.μ := hY.isProbabilityMeasure
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨M, _, hω⟩ := exists_omega_diff_bound NX NY
  have hf_int : Integrable (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2) (π.prod π) :=
    (integrable_const (M ^ 2)).mono' (measurable_cgwDiffSq NX NY).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω q) 2)
  have hed_meas : Measurable (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      edist (NX.ω (q.1.1, q.2.1)) (NY.ω (q.1.2, q.2.2))) :=
    (NX.measurable_ω.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).edist (NY.measurable_ω.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hl := TauCeti.eLpNorm_rpow_eq_lintegral (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hed_meas.aemeasurable (μ := π.prod π)
  rw [← TauCeti.gromovWassersteinDistortion_def, ENNReal.toReal_ofNat] at hl
  have hed_eq : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      edist (NX.ω (q.1.1, q.2.1)) (NY.ω (q.1.2, q.2.2)) ^ (2 : ℝ) =
        ENNReal.ofReal ((NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2) := fun q ↦ by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
  simp_rw [hed_eq] at hl
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hl
  have hntop : TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hl; exact ENNReal.ofReal_ne_top hl.symm
  refine ⟨hntop, ?_⟩
  rw [← Real.rpow_two, ENNReal.toReal_rpow, hl,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma semiCoupling_ne_zero_of_prob (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability) (p : SemiCouplingSpace NX NY) :
    p.1.1.toMeasure ≠ 0 ∧ p.1.2.toMeasure ≠ 0 :=
  ⟨fun h0 ↦ zero_ne_one (by
      have := p.2.measure_univ_left
      rwa [h0, FunLike.coe_zero, Pi.zero_apply, hX.measure_univ] at this),
   fun h0 ↦ zero_ne_one (by
      have := p.2.measure_univ_right
      rwa [h0, FunLike.coe_zero, Pi.zero_apply, hY.measure_univ] at this)⟩

private lemma limitCGWLoss_prob_eq (C : ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability) {γ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : γ ≠ 0) :
    limitCGWLoss C NX NY γ γ =
      ((2 * C * ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(γ.prod γ) : ℝ) : EReal) := by
  rw [limitCGWLoss_eq_of_smul C NX NY hγ hγ (by simp [hX.real_univ])
      (by simp [hX.real_univ, hY.real_univ]), hX.real_univ, hY.real_univ, div_one, mul_one]

private lemma augmentedCGWLoss_eq_cgwLoss_of_prob {NX : MeasureNetwork.{u}}
    {NY : MeasureNetwork.{v}} (hX : NX.IsProbability) (hY : NY.IsProbability) (δ : ℝ)
    (Ω : ℝ → ℝ) (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    augmentedCGWLoss δ Ω NX NY γ₀ γ₁ = cgwLoss δ Ω NX NY γ₀ γ₁ := by
  rw [augmentedCGWLoss_def, hX.real_univ, hY.real_univ]; ring

private lemma eight_mul_gwDist_sq_le_limitCGWLoss {C : ℝ} (hC : 0 ≤ C)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability) (p : SemiCouplingSpace NX NY) :
    ((8 * C * gwDist 2 NX NY ^ 2 : ℝ) : EReal) ≤
      limitCGWLoss C NX NY p.1.1.toMeasure p.1.2.toMeasure := by
  obtain ⟨hγ₀, hγ₁⟩ := semiCoupling_ne_zero_of_prob NX NY hX hY p
  by_cases heq : p.1.1.toMeasure = p.1.2.toMeasure
  · have hcp : TauCeti.IsCoupling p.1.1.toMeasure NX.μ NY.μ := ⟨p.2.fst_eq, heq ▸ p.2.snd_eq⟩
    obtain ⟨hntop, hint⟩ := gromovWassersteinDistortion_two_sq_eq NX NY hX hY hcp
    have hle_real : 2 * gwDist 2 NX NY ≤
        (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p.1.1.toMeasure).toReal := by
      rw [gwDist_def, show 2 * ((1 / 2 : ℝ) * _) =
        (TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω).toReal by ring]
      exact ENNReal.toReal_mono hntop (TauCeti.gromovWassersteinEDist_le hcp _ _ _)
    have hsq_le : 4 * gwDist 2 NX NY ^ 2 ≤
        ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2
          ∂(p.1.1.toMeasure.prod p.1.1.toMeasure) := by
      rw [← hint, show 4 * gwDist 2 NX NY ^ 2 = (2 * gwDist 2 NX NY) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity [gwDist_nonneg 2 NX NY]) hle_real 2
    rw [← heq, limitCGWLoss_prob_eq C NX NY hX hY hγ₀, EReal.coe_le_coe_iff]
    nlinarith [mul_le_mul_of_nonneg_left hsq_le hC]
  · rw [limitCGWLoss_eq_top C NX NY hγ₀ hγ₁ (by simp [hX.real_univ, hY.real_univ, Ne.symm heq])]
    exact le_top

private lemma exists_subseq_tendsto_of_cgwLoss_bdd {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability)
    {δ_n : ℕ → ℝ} (hδ : Tendsto δ_n atTop atTop)
    (p : ℕ → SemiCouplingSpace NX NY) {B : ℝ}
    (hbdd : ∀ᶠ n in atTop,
      cgwLoss (δ_n n) Ω NX NY (p n).1.1.toMeasure (p n).1.2.toMeasure ≤ B) :
    ∃ (p₀ : SemiCouplingSpace NX NY) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 p₀) := by
  have : IsProbabilityMeasure NX.μ := hX.isProbabilityMeasure
  have : IsProbabilityMeasure NY.μ := hY.isProbabilityMeasure
  let H : ℕ → ℝ := fun n ↦
    hellingerPairing (fun _ ↦ (1 : ℝ)) (p n).1.1.toMeasure (p n).1.2.toMeasure
  have hH_nn : ∀ n, 0 ≤ H n := fun _ ↦ hellingerPairing_nonneg (fun _ ↦ zero_le_one) _ _
  have hH_le_one : ∀ n, H n ≤ 1 := fun n ↦ by
    have := (p n).2.isFiniteMeasure_fst; have := (p n).2.isFiniteMeasure_snd
    calc H n ≤ Real.sqrt ((p n).1.1.toMeasure.real univ * (p n).1.2.toMeasure.real univ) :=
          hellingerPairing_const_one_le_sqrt _ _
      _ = 1 := by
          rw [(p n).2.real_univ_left, (p n).2.real_univ_right, hX.real_univ, hY.real_univ,
            mul_one, Real.sqrt_one]
  have hloss_ge : ∀ n, 8 * δ_n n ^ 2 * (1 - H n ^ 2) ≤
      cgwLoss (δ_n n) Ω NX NY (p n).1.1.toMeasure (p n).1.2.toMeasure := fun n ↦ by
    have := (p n).2.isFiniteMeasure_fst; have := (p n).2.isFiniteMeasure_snd
    have hmono : prodHellingerPairing (cgwDistortionKernel (δ_n n) Ω NX NY)
        (p n).1.1.toMeasure (p n).1.2.toMeasure (p n).1.1.toMeasure (p n).1.2.toMeasure ≤
        H n ^ 2 := by
      rw [sq, ← prodHellingerPairing_const_one]
      exact prodHellingerPairing_mono (measurable_cgwDistortionKernel (δ_n n) NX NY hΩ)
        measurable_const
        (fun q ↦ by rw [cgwDistortionKernel_apply, abs_of_nonneg (hΩ.nonneg _)]; exact hΩ.le_one _)
        (fun _ ↦ by norm_num)
        (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.le_one _) _ _ _ _
    rw [cgwLoss_eq_prodHellingerPairing (δ_n n) hΩ (p n).2, hX.real_univ, hY.real_univ]
    nlinarith [sq_nonneg (δ_n n)]
  set B₀ : ℝ := max B 0
  have htop : Tendsto (fun n ↦ B₀ / (8 * δ_n n ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop two_ne_zero).comp hδ).const_mul_atTop (by norm_num : (0 : ℝ) < 8))
  have h_sub_tend : Tendsto (fun n ↦ 1 - H n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ sub_nonneg.2 (hH_le_one n)) ?_ htop
    filter_upwards [hbdd, hδ.eventually_gt_atTop 0] with n hbn hδn
    have h1 : 1 - H n ≤ 1 - H n ^ 2 := by nlinarith [hH_nn n, hH_le_one n]
    have h2 : 8 * δ_n n ^ 2 * (1 - H n) ≤ B₀ := by
      have := hloss_ge n
      have hB : B ≤ B₀ := le_max_left B 0
      nlinarith [sq_pos_of_pos hδn]
    exact (le_div_iff₀' (by positivity : 0 < 8 * δ_n n ^ 2)).2 h2
  have hH_tend : Tendsto H atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_sub_tend
  obtain ⟨q₀, φ, hq₀, hφ, htend⟩ :=
    exists_subseq_tendsto_semiCoupling_of_hellinger_tendsto_one
      (fun n ↦ (p n).1.1) (fun n ↦ (p n).1.2) (fun n ↦ (p n).2) hH_tend
  exact ⟨⟨q₀, hq₀⟩, φ, hφ, tendsto_subtype_rng.2 htend⟩

/-- **Corollary 3 (Part 1)**: For arbitrary Polish
probability measure networks, `cgwDist δ Ω NX NY → 2 * Real.sqrt (2 * C) * gwDist 2 NX NY` as
`δ → ∞` (repaired with factor `2` matching `Defs.gwDist`). -/
theorem tendsto_cgwDist_atTop_gwDist {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability) :
    Tendsto (fun δ : ℝ ↦ cgwDist δ Ω NX NY) atTop
      (𝓝 (2 * Real.sqrt (2 * C) * gwDist 2 NX NY)) := by
  have hCnn : 0 ≤ C := (hasQuadraticLowerBound_iff.1 hlo).1
  set L : ℝ := 2 * Real.sqrt (2 * C) * gwDist 2 NX NY
  have hL_sq : L ^ 2 = 8 * C * gwDist 2 NX NY ^ 2 := by
    dsimp only [L]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hCnn])]; ring
  have hub : ∀ {δ : ℝ}, 0 < δ → cgwDist δ Ω NX NY ≤ L := fun {δ} hδ ↦
    cgwDist_le_of_quadraticLowerBound hδ hCnn (hasQuadraticLowerBound_iff.1 hlo).2 hX hY
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlb : ∃ M : ℝ, ∀ δ ≥ M, L - ε < cgwDist δ Ω NX NY := by
    by_contra! hnot
    choose δ_n hδ_ge hδ_le using fun n : ℕ ↦ hnot ((n : ℝ) + 1)
    have hδ_pos : ∀ n, 0 < δ_n n := fun n ↦ by
      linarith [hδ_ge n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hδ_tend : Tendsto δ_n atTop atTop :=
      tendsto_atTop_mono hδ_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hneX : Nonempty NX.Carrier := by
      by_contra h
      have : IsEmpty NX.Carrier := not_nonempty_iff.1 h
      exact zero_ne_one (by rw [← hX.measure_univ, Measure.eq_zero_of_isEmpty NX.μ]; rfl)
    have hneY : Nonempty NY.Carrier := by
      by_contra h
      have : IsEmpty NY.Carrier := not_nonempty_iff.1 h
      exact zero_ne_one (by rw [← hY.measure_univ, Measure.eq_zero_of_isEmpty NY.μ]; rfl)
    have happrox : ∀ n : ℕ, ∃ p : SemiCouplingSpace NX NY,
        cgwLoss (δ_n n) Ω NX NY p.1.1.toMeasure p.1.2.toMeasure <
          cgwDist (δ_n n) Ω NX NY ^ 2 + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hset_ne : {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
          cgwLoss (δ_n n) Ω NX NY γ₀ γ₁ = r}.Nonempty := by
        obtain ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling NX.μ NY.μ
        exact ⟨_, γ₀, γ₁, hγ, rfl⟩
      have hlt : sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
          cgwLoss (δ_n n) Ω NX NY γ₀ γ₁ = r} <
          cgwDist (δ_n n) Ω NX NY ^ 2 + 1 / ((n : ℝ) + 1) := by
        rw [← cgwDist_sq_eq_sInf]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨r, ⟨γ₀, γ₁, hγ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hset_ne hlt
      have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
      exact ⟨⟨(⟨γ₀, inferInstance⟩, ⟨γ₁, inferInstance⟩), hγ⟩, hr⟩
    choose p hp using happrox
    have hbdd : ∀ᶠ n in atTop,
        cgwLoss (δ_n n) Ω NX NY (p n).1.1.toMeasure (p n).1.2.toMeasure ≤ L ^ 2 + 1 :=
      Eventually.of_forall fun n ↦ by
        have h1 : cgwDist (δ_n n) Ω NX NY ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (cgwDist_nonneg _ _ _ _) (hub (hδ_pos n)) 2
        have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [hp n]
    obtain ⟨p₀, φ, hφ, htend⟩ :=
      exists_subseq_tendsto_of_cgwLoss_bdd hΩ NX NY hX hY hδ_tend p hbdd
    have hgam := tendstoGamma_augmentedCGWLoss hΩ hΩc hlo hhi NX NY (hδ_tend.comp hφ.tendsto_atTop)
    have hLε_nn : 0 ≤ L - ε := (cgwDist_nonneg (δ_n 0) Ω NX NY).trans (hδ_le 0)
    have hlim_le : liminf (fun k ↦ (augmentedCGWLoss (δ_n (φ k)) Ω NX NY
        (p (φ k)).1.1.toMeasure (p (φ k)).1.2.toMeasure : EReal)) atTop ≤
        (((L - ε) ^ 2 : ℝ) : EReal) := by
      have hpt : ∀ k, (augmentedCGWLoss (δ_n (φ k)) Ω NX NY
          (p (φ k)).1.1.toMeasure (p (φ k)).1.2.toMeasure : EReal) ≤
          (((L - ε) ^ 2 + 1 / ((φ k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
        rw [augmentedCGWLoss_eq_cgwLoss_of_prob hX hY, EReal.coe_le_coe_iff]
        have hsq : cgwDist (δ_n (φ k)) Ω NX NY ^ 2 ≤ (L - ε) ^ 2 :=
          pow_le_pow_left₀ (cgwDist_nonneg _ _ _ _) (hδ_le (φ k)) 2
        linarith [hp (φ k)]
      have ht_real :
          Tendsto (fun k ↦ (L - ε) ^ 2 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ((L - ε) ^ 2)) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds))
      have ht_ereal : Tendsto (fun k ↦ (((L - ε) ^ 2 + 1 / ((φ k : ℝ) + 1) : ℝ) : EReal))
          atTop (𝓝 (((L - ε) ^ 2 : ℝ) : EReal)) :=
        ((EReal.continuous_coe_iff.2 continuous_id).tendsto _).comp ht_real
      exact (liminf_le_liminf (Eventually.of_forall hpt) (by isBoundedDefault)
        (by isBoundedDefault)).trans_eq ht_ereal.liminf_eq
    have hchain : ((L ^ 2 : ℝ) : EReal) ≤ (((L - ε) ^ 2 : ℝ) : EReal) :=
      calc ((L ^ 2 : ℝ) : EReal)
          = ((8 * C * gwDist 2 NX NY ^ 2 : ℝ) : EReal) := by rw [hL_sq]
        _ ≤ limitCGWLoss C NX NY p₀.1.1.toMeasure p₀.1.2.toMeasure :=
            eight_mul_gwDist_sq_le_limitCGWLoss hCnn NX NY hX hY p₀
        _ ≤ liminf (fun k ↦ (augmentedCGWLoss (δ_n (φ k)) Ω NX NY
              (p (φ k)).1.1.toMeasure (p (φ k)).1.2.toMeasure : EReal)) atTop :=
            hgam.le_liminf htend
        _ ≤ (((L - ε) ^ 2 : ℝ) : EReal) := hlim_le
    have hreal : L ^ 2 ≤ (L - ε) ^ 2 := EReal.coe_le_coe_iff.1 hchain
    nlinarith
  obtain ⟨M, hM⟩ := hlb
  refine ⟨max M 1, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hδpos : 0 < δ := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hδ)
  exact ⟨by linarith [hM δ ((le_max_left M 1).trans hδ)], by linarith [hub hδpos]⟩

/-- Existence of a weakly convergent subsequence for any sequence of semi-couplings in
`SemiCouplingSpace NX NY` when the underlying carriers are compact. -/
theorem exists_subseq_tendsto_optimal_cgwDist (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    [CompactSpace NX.Carrier] [CompactSpace NY.Carrier] (p : ℕ → SemiCouplingSpace NX NY) :
    ∃ p₀ : SemiCouplingSpace NX NY, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 p₀) := by
  obtain ⟨p₀, -, φ, hφ, htend⟩ :=
    (isCompact_univ (X := SemiCouplingSpace NX NY)).tendsto_subseq (fun _ ↦ mem_univ _)
  exact ⟨p₀, φ, hφ, htend⟩

/-- **Corollary 3 (Part 2a)**: On arbitrary Polish
probability measure networks, any convergent subsequence of optimal semi-couplings for
`cgwDist (δ_n n) Ω NX NY` converges weakly to a diagonal pair `(π₀, π₀)` where `π₀` is an optimal
coupling attaining `gwDist 2 NX NY`. -/
theorem isCoupling_and_optimal_gwDist_of_tendsto_optimal_cgwDist {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability)
    {δ_n : ℕ → ℝ} (hδ : Tendsto δ_n atTop atTop) {p : ℕ → SemiCouplingSpace NX NY}
    (hopt : ∀ᶠ n in atTop,
      cgwLoss (δ_n n) Ω NX NY (p n).1.1.toMeasure (p n).1.2.toMeasure = cgwDist (δ_n n) Ω NX NY ^ 2)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {p₀ : SemiCouplingSpace NX NY}
    (htend : Tendsto (p ∘ φ) atTop (𝓝 p₀)) :
    p₀.1.1.toMeasure = p₀.1.2.toMeasure ∧
      TauCeti.IsCoupling p₀.1.1.toMeasure NX.μ NY.μ ∧
      TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure =
        TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω ∧
      (1 / 2 : ℝ) * (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal =
        gwDist 2 NX NY := by
  have : IsProbabilityMeasure NX.μ := hX.isProbabilityMeasure
  have : IsProbabilityMeasure NY.μ := hY.isProbabilityMeasure
  have hCnn : 0 ≤ C := (hasQuadraticLowerBound_iff.1 hlo).1
  have hCpos : 0 < C := hlo.pos_of_isConeKernel hΩ
  have hgam := tendstoGamma_augmentedCGWLoss hΩ hΩc hlo hhi NX NY (hδ.comp hφ)
  have hev_ub : ∀ᶠ k in atTop,
      (augmentedCGWLoss (δ_n (φ k)) Ω NX NY
        (p (φ k)).1.1.toMeasure (p (φ k)).1.2.toMeasure : EReal) ≤
      ((8 * C * gwDist 2 NX NY ^ 2 : ℝ) : EReal) := by
    filter_upwards [hφ.eventually hopt, (hδ.comp hφ).eventually_gt_atTop 0] with k hk hδk
    dsimp only [Function.comp_apply] at hδk
    rw [augmentedCGWLoss_eq_cgwLoss_of_prob hX hY, EReal.coe_le_coe_iff, hk]
    have hle := cgwDist_le_of_quadraticLowerBound hδk hCnn
      (hasQuadraticLowerBound_iff.1 hlo).2 hX hY
    have hsq := pow_le_pow_left₀ (cgwDist_nonneg _ _ _ _) hle 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hCnn])] at hsq
    exact hsq.trans_eq (by ring)
  have hval_le : limitCGWLoss C NX NY p₀.1.1.toMeasure p₀.1.2.toMeasure ≤
      ((8 * C * gwDist 2 NX NY ^ 2 : ℝ) : EReal) :=
    (hgam.le_liminf htend).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_le_of_le (by isBoundedDefault) hev_ub))
  obtain ⟨hγ₀, hγ₁⟩ := semiCoupling_ne_zero_of_prob NX NY hX hY p₀
  have heq_m : p₀.1.1.toMeasure = p₀.1.2.toMeasure := by
    by_contra hne
    rw [limitCGWLoss_eq_top C NX NY hγ₀ hγ₁ (by simp [hX.real_univ, hY.real_univ, Ne.symm hne])]
      at hval_le
    exact (EReal.coe_lt_top _).not_ge hval_le
  have hcp : TauCeti.IsCoupling p₀.1.1.toMeasure NX.μ NY.μ := ⟨p₀.2.fst_eq, heq_m ▸ p₀.2.snd_eq⟩
  obtain ⟨hntop, hint⟩ := gromovWassersteinDistortion_two_sq_eq NX NY hX hY hcp
  have hint_le : ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂
      (p₀.1.1.toMeasure.prod p₀.1.1.toMeasure) ≤ 4 * gwDist 2 NX NY ^ 2 := by
    rw [← heq_m, limitCGWLoss_prob_eq C NX NY hX hY hγ₀, EReal.coe_le_coe_iff] at hval_le
    nlinarith [hCpos]
  have hgw_eq : (1 / 2 : ℝ) *
      (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal =
        gwDist 2 NX NY := by
    have hle_real : 2 * gwDist 2 NX NY ≤
        (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal := by
      rw [gwDist_def, show 2 * ((1 / 2 : ℝ) * _) =
        (TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω).toReal by ring]
      exact ENNReal.toReal_mono hntop (TauCeti.gromovWassersteinEDist_le hcp _ _ _)
    have hdist_le : (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal ≤
        2 * gwDist 2 NX NY := by
      have hsq :
          (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal ^ 2 ≤
          (2 * gwDist 2 NX NY) ^ 2 := by linarith
      calc (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal
          = Real.sqrt ((TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω
              p₀.1.1.toMeasure).toReal ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
        _ ≤ Real.sqrt ((2 * gwDist 2 NX NY) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * gwDist 2 NX NY := Real.sqrt_sq (by positivity [gwDist_nonneg 2 NX NY])
    linarith
  have hed_eq : TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure =
      TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω := by
    have hntop_ed : TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω ≠ ⊤ :=
      ((TauCeti.gromovWassersteinEDist_le hcp _ _ _).trans_lt hntop.lt_top).ne
    have hreal_eq : (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal =
        (TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω).toReal := by
      rw [gwDist_def] at hgw_eq; linarith
    exact (ENNReal.toReal_eq_toReal_iff' hntop hntop_ed).1 hreal_eq
  exact ⟨heq_m, hcp, hed_eq, hgw_eq⟩

/-- **Corollary 3 (Part 2b)**: On arbitrary Polish
probability measure networks, any sequence of optimal semi-couplings for `cgwDist (δ_n n) Ω NX NY`
as `δ_n → ∞` admits a weakly convergent subsequence whose limit is a diagonal pair `(π₀, π₀)`
attaining `gwDist 2 NX NY`. -/
theorem exists_subseq_tendsto_optimal_gwDist {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Set.Ici 0)) {C C' R : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hX : NX.IsProbability) (hY : NY.IsProbability)
    {δ_n : ℕ → ℝ} (hδ : Tendsto δ_n atTop atTop) {p : ℕ → SemiCouplingSpace NX NY}
    (hopt : ∀ᶠ n in atTop,
      cgwLoss (δ_n n) Ω NX NY (p n).1.1.toMeasure (p n).1.2.toMeasure =
        cgwDist (δ_n n) Ω NX NY ^ 2) :
    ∃ (p₀ : SemiCouplingSpace NX NY) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧
      p₀.1.1.toMeasure = p₀.1.2.toMeasure ∧
      TauCeti.IsCoupling p₀.1.1.toMeasure NX.μ NY.μ ∧
      TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure =
        TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω ∧
      (1 / 2 : ℝ) * (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω p₀.1.1.toMeasure).toReal =
        gwDist 2 NX NY := by
  have hCnn : 0 ≤ C := (hasQuadraticLowerBound_iff.1 hlo).1
  have hbdd : ∀ᶠ n in atTop,
      cgwLoss (δ_n n) Ω NX NY (p n).1.1.toMeasure (p n).1.2.toMeasure ≤
        8 * C * gwDist 2 NX NY ^ 2 := by
    filter_upwards [hopt, hδ.eventually_gt_atTop 0] with n hn hδn
    rw [hn]
    have hle := cgwDist_le_of_quadraticLowerBound hδn hCnn
      (hasQuadraticLowerBound_iff.1 hlo).2 hX hY
    have hsq := pow_le_pow_left₀ (cgwDist_nonneg _ _ _ _) hle 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hCnn])] at hsq
    exact hsq.trans_eq (by ring)
  obtain ⟨p₀, φ, hφ, htend⟩ := exists_subseq_tendsto_of_cgwLoss_bdd hΩ NX NY hX hY hδ p hbdd
  obtain ⟨heq, hcp, hed, hgw⟩ := isCoupling_and_optimal_gwDist_of_tendsto_optimal_cgwDist
    hΩ hΩc hlo hhi NX NY hX hY hδ hopt hφ.tendsto_atTop htend
  exact ⟨p₀, φ, hφ, htend, heq, hcp, hed, hgw⟩

end GammaConvergence

end Papers.arxiv_2508_10888
