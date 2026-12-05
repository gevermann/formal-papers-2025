module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.SLayer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Riemannian Limit on Charge Manifolds (`arXiv:2512.12944v1`, §7.1)

Formalizes Section 7.1 (Definition 7.1 and Proposition 7.2) of Kazuyuki Yoshida, *Intrinsic
Geometry of Operational Contexts: A Riemannian-Style Framework for Quantum Channels*
(`arXiv:2512.12944v1`), proved entirely under standard Lean axioms:

- **Charge manifold and induced pullback metric** (`pullbackMetric`, `pullbackMetric_apply`,
  `pullbackMetric_symm`, `pullbackMetric_posDef`, `intrinsicMetric_comp_eq_pullback`):
  pullback metric `g^{(ξ)}_{ij} = (∂q_a / ∂ξ^i) g_{ab}(C) (∂q_b / ∂ξ^j)` along a local chart
  `q : ℝ^d → ℝ^r`, symmetry, positive definiteness for immersions, and equality with
  `intrinsicMetric (f ∘ q)` at stationary points of `f`.
- **Constant-metric charge geodesics** (`chargePathEnergy`, `affineGeodesic`,
  `affineGeodesic_minimizes_chargePathEnergy`,
  `minimizes_chargePathEnergy_iff_eq_affineGeodesic`): straight-line affine interpolations are
  the unique `C¹` minimizers of `(1/2) ∫_0^1 q̇(τ)ᵀ g(C) q̇(τ) dτ` with fixed endpoints.
- **Curved Riemannian manifold geodesics in local coordinates** (`riemannianPathEnergy`,
  `christoffelLower`, `christoffelSymbol`, `IsRiemannianGeodesic`,
  `firstVariation_riemannianEnergy`, `firstVariation_riemannianEnergy_eq_zero_iff_geodesic`,
  `firstVariation_pullbackEnergy_eq_zero_iff_geodesic`):
  exact first variation of the local-coordinate Riemannian path energy for position-dependent
  `C¹` symmetric metrics `g(x)`, showing vanishing of the first variation for all `C²`
  endpoint-fixing variations is equivalent to `γ̈^m + Γ^m_{ij}(γ) γ̇^i γ̇^j = 0`, together with its
  direct specialization to the pullback metric `pullbackMetric gC q` of a `C²` immersion `q`.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`, §7.1):
- Definition 7.1 (lines 785–801): `pullbackMetric`, `pullbackMetric_apply`, `pullbackMetric_symm`,
  `pullbackMetric_posDef`, `intrinsicMetric_comp_eq_pullback`.
- Proposition 7.2 (lines 803–814): `chargePathEnergy`, `affineGeodesic`,
  `affineGeodesic_minimizes_chargePathEnergy`,
  `minimizes_chargePathEnergy_iff_eq_affineGeodesic`, `riemannianPathEnergy`, `christoffelLower`,
  `christoffelSymbol`, `IsRiemannianGeodesic`, `firstVariation_riemannianEnergy`,
  `firstVariation_riemannianEnergy_eq_zero_iff_geodesic`,
  `firstVariation_pullbackEnergy_eq_zero_iff_geodesic`.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_12944

/-! ### Private Euclidean-Space and Variational Helpers -/

section Helpers

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma fderiv_apply_eq_sum {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ h x v = ∑ k : Fin n, v k * fderiv ℝ h x (EuclideanSpace.single k 1) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

private lemma fderiv_coord_apply {d r : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    {ξ : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q ξ)
    (a : Fin r) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun η ↦ q η a) ξ v = fderiv ℝ q ξ v a := by
  have hcomp : HasFDerivAt (fun η ↦ q η a) ((EuclideanSpace.proj a).comp (fderiv ℝ q ξ)) ξ := by
    simpa [Function.comp_def] using (EuclideanSpace.proj a).hasFDerivAt.comp ξ hq.hasFDerivAt
  rw [hcomp.fderiv]; rfl

private lemma inner_toEuclideanLin_self {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin M u) =
      ∑ i : Fin n, ∑ j : Fin n, M i j * u i * u j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toLpLin_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin M y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toLpLin_apply, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hM.apply j i]; ring

private lemma inner_toEuclideanLin_nonneg {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ x (Matrix.toEuclideanLin M x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos := hM.dotProduct_mulVec_pos (fun h0 ↦ hx (by ext i; exact congr_fun h0 i))
    simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm]
    simpa only [star_trivial] using hpos.le

private lemma eq_zero_of_inner_toEuclideanLin_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {x : EuclideanSpace ℝ (Fin n)}
    (h0 : inner ℝ x (Matrix.toEuclideanLin M x) = 0) : x = 0 := by
  by_contra hx
  have hpos := hM.dotProduct_mulVec_pos (fun h ↦ hx (by ext i; exact congr_fun h i))
  simp only [star_trivial] at hpos
  simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h0
  rw [dotProduct_comm] at h0
  linarith

private lemma hasDerivAt_ite_Icc {a b : ℝ} {p p' : ℝ → ℝ}
    (hp : ∀ τ, HasDerivAt p (p' τ) τ)
    (hpa : p a = 0) (hpb : p b = 0) (hp'a : p' a = 0) (hp'b : p' b = 0) (τ : ℝ) :
    HasDerivAt (fun t ↦ if t ∈ Set.Icc a b then p t else 0)
      (if τ ∈ Set.Icc a b then p' τ else 0) τ := by
  by_cases hIoo : τ ∈ Set.Ioo a b
  · have hmem : τ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hIoo
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
    refine (hp τ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hIoo] with t ht
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.Ioo_subset_Icc_self ht))
  · by_cases hIcc : τ ∈ Set.Icc a b
    · have hbd : τ = a ∨ τ = b := by
        rcases eq_or_lt_of_le hIcc.1 with rfl | hlt
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hIcc.2 with rfl | hgt
          · exact Or.inr rfl
          · exact False.elim (hIoo ⟨hlt, hgt⟩)
      have hpτ : p τ = 0 := by rcases hbd with rfl | rfl <;> assumption
      have hp'τ : p' τ = 0 := by rcases hbd with rfl | rfl <;> assumption
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hIcc), hp'τ, hasDerivAt_iff_isLittleO]
      have hpo : (fun t ↦ p t) =o[𝓝 τ] (fun t ↦ t - τ) := by
        simpa [hpτ, hp'τ] using (hasDerivAt_iff_isLittleO.mp (hp τ))
      have hle : (fun t ↦ (if t ∈ Set.Icc a b then p t else 0) - 0) =O[𝓝 τ] p := by
        refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
        split_ifs <;> simp
      simpa [hIcc, hpτ] using hle.trans_isLittleO hpo
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hIcc h)]
      refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hIcc] with t ht
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)

private lemma continuous_ite_Icc {a b : ℝ} {q : ℝ → ℝ}
    (hq : Continuous q) (hqa : q a = 0) (hqb : q b = 0) :
    Continuous (fun t ↦ if t ∈ Set.Icc a b then q t else 0) := by
  refine Continuous.if ?_ hq continuous_const
  intro t ht
  change t ∈ frontier (Set.Icc a b) at ht
  have hcl : t ∈ Set.Icc a b := by simpa [isClosed_Icc.closure_eq] using ht.1
  have hint : t ∉ Set.Ioo a b := by simpa [interior_Icc] using ht.2
  rcases eq_or_lt_of_le hcl.1 with rfl | h1
  · exact hqa
  · rcases eq_or_lt_of_le hcl.2 with rfl | h2
    · exact hqb
    · exact False.elim (hint ⟨h1, h2⟩)

private lemma exists_contDiff_two_bump {a b : ℝ} (hab : a < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (∀ τ, τ ∉ Set.Icc a b → φ τ = 0) ∧
      (∀ τ ∈ Set.Icc a b, 0 ≤ φ τ) ∧
      (∀ τ ∈ Set.Ioo a b, 0 < φ τ) ∧
      φ a = 0 ∧ φ b = 0 := by
  let p₀ : ℝ → ℝ := fun τ ↦ ((τ - a) * (b - τ)) ^ 3
  let p₁ : ℝ → ℝ := fun τ ↦ 3 * ((τ - a) * (b - τ)) ^ 2 * (a + b - 2 * τ)
  let p₂ : ℝ → ℝ := fun τ ↦
    6 * ((τ - a) * (b - τ)) * ((a + b - 2 * τ) ^ 2 - (τ - a) * (b - τ))
  let φ₀ : ℝ → ℝ := fun τ ↦ if τ ∈ Set.Icc a b then p₀ τ else 0
  let φ₁ : ℝ → ℝ := fun τ ↦ if τ ∈ Set.Icc a b then p₁ τ else 0
  let φ₂ : ℝ → ℝ := fun τ ↦ if τ ∈ Set.Icc a b then p₂ τ else 0
  have hprod : ∀ τ, HasDerivAt (fun t ↦ (t - a) * (b - t)) (a + b - 2 * τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun t ↦ t - a) 1 τ := (hasDerivAt_id τ).sub_const a
    have h2 : HasDerivAt (fun t ↦ b - t) (-1) τ := by
      simpa using (hasDerivAt_const τ b).fun_sub (hasDerivAt_id τ)
    convert h1.fun_mul h2 using 1; ring
  have hp₀ : ∀ τ, HasDerivAt p₀ (p₁ τ) τ := fun τ ↦ by
    convert (hprod τ).pow 3 using 1
  have hp₁ : ∀ τ, HasDerivAt p₁ (p₂ τ) τ := by
    intro τ
    have hsq : HasDerivAt (fun t ↦ 3 * ((t - a) * (b - t)) ^ 2)
        (6 * ((τ - a) * (b - τ)) * (a + b - 2 * τ)) τ := by
      convert ((hprod τ).pow 2).const_mul 3 using 1; ring
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul 2
    have hlin : HasDerivAt (fun t ↦ a + b - 2 * t) (-2) τ := by
      simpa using (hasDerivAt_const τ (a + b)).fun_sub h2t
    convert hsq.fun_mul hlin using 1; ring
  have hφ₀_deriv : ∀ τ, HasDerivAt φ₀ (φ₁ τ) τ :=
    hasDerivAt_ite_Icc hp₀ (by simp [p₀]) (by simp [p₀]) (by simp [p₁]) (by simp [p₁])
  have hφ₁_deriv : ∀ τ, HasDerivAt φ₁ (φ₂ τ) τ :=
    hasDerivAt_ite_Icc hp₁ (by simp [p₁]) (by simp [p₁]) (by simp [p₂]) (by simp [p₂])
  have hφ₂_cont : Continuous φ₂ :=
    continuous_ite_Icc (by fun_prop) (by simp [p₂]) (by simp [p₂])
  have hφ₁_cd1 : ContDiff ℝ 1 φ₁ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun τ ↦ (hφ₁_deriv τ).differentiableAt, ?_⟩
    rwa [show deriv φ₁ = φ₂ from funext fun τ ↦ (hφ₁_deriv τ).deriv]
  have hφ₀_cd2 : ContDiff ℝ 2 φ₀ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hφ₀_deriv τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rwa [show deriv φ₀ = φ₁ from funext fun τ ↦ (hφ₀_deriv τ).deriv]
  refine ⟨φ₀, hφ₀_cd2, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hτ h)
  · intro τ hτ
    simp only [φ₀, p₀, ite_eq_left_iff.mpr fun h ↦ False.elim (h hτ)]
    exact pow_nonneg (mul_nonneg (sub_nonneg.mpr hτ.1) (sub_nonneg.mpr hτ.2)) 3
  · intro τ hτ
    simp only [φ₀, p₀, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.Ioo_subset_Icc_self hτ))]
    exact pow_pos (mul_pos (sub_pos.mpr hτ.1) (sub_pos.mpr hτ.2)) 3
  · simp [φ₀, p₀, hab.le]
  · simp [φ₀, p₀, hab.le]

private lemma eq_zero_on_Icc_of_integral_mul_eq_zero
    {f : ℝ → ℝ} (hf : Continuous f)
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → φ 0 = 0 → φ 1 = 0 →
      ∫ τ in (0 : ℝ)..1, φ τ * f τ = 0) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, f τ = 0 := by
  intro τ₀ hτ₀
  by_contra hne
  have hpos_case : ∀ g : ℝ → ℝ, Continuous g →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → φ 0 = 0 → φ 1 = 0 →
        ∫ τ in (0 : ℝ)..1, φ τ * g τ = 0) →
      0 < g τ₀ → False := by
    intro g hg hz hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g τ₀ / 2) (by linarith)
    let a : ℝ := max (0 : ℝ) (τ₀ - δ / 2)
    let b : ℝ := min (1 : ℝ) (τ₀ + δ / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [hτ₀.1]))
      (lt_min (by linarith [hτ₀.2]) (by linarith))
    obtain ⟨φ, hφ_cd, hφ_out, hφ_nn, hφ_pos, hφ_a, hφ_b⟩ := exists_contDiff_two_bump hab
    have hφ0 : φ 0 = 0 := by
      rcases eq_or_lt_of_le ha0 with ha0' | ha0'
      · exact ha0' ▸ hφ_a
      · exact hφ_out 0 fun h ↦ not_le_of_gt ha0' h.1
    have hφ1 : φ 1 = 0 := by
      rcases eq_or_lt_of_le hb1 with hb1' | hb1'
      · exact hb1'.symm ▸ hφ_b
      · exact hφ_out 1 fun h ↦ not_le_of_gt hb1' h.2
    have hg_pos_Icc : ∀ τ ∈ Set.Icc a b, 0 < g τ := by
      intro τ hτ
      have hdist : dist τ τ₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hτ.1, hτ.2, le_max_right (0 : ℝ) (τ₀ - δ / 2),
          min_le_right (1 : ℝ) (τ₀ + δ / 2)]
      have hval := hδ hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    have hprod_nn : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, (0 : ℝ) ≤ φ τ * g τ := by
      intro τ _
      by_cases hτ : τ ∈ Set.Icc a b
      · exact mul_nonneg (hφ_nn τ hτ) (hg_pos_Icc τ hτ).le
      · simp [hφ_out τ hτ]
    let m : ℝ := (a + b) / 2
    have hm_Ioo : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_Icc01 : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hprod_pos : (0 : ℝ) < φ m * g m :=
      mul_pos (hφ_pos m hm_Ioo) (hg_pos_Icc m (Set.Ioo_subset_Icc_self hm_Ioo))
    have hint_pos : (0 : ℝ) < ∫ τ in (0 : ℝ)..1, φ τ * g τ := by
      have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one continuousOn_const (hφ_cd.continuous.mul hg).continuousOn hprod_nn
        ⟨m, hm_Icc01, hprod_pos⟩
      simpa using hlt
    linarith [hz φ hφ_cd hφ0 hφ1]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_case (fun τ ↦ -f τ) hf.neg ?_ (by linarith)
    intro φ hφ hφ0 hφ1
    have hmul : (fun τ ↦ φ τ * -f τ) = fun τ ↦ -(φ τ * f τ) := by funext τ; ring
    rw [hmul, intervalIntegral.integral_neg, hzero φ hφ hφ0 hφ1, neg_zero]
  · exact hpos_case f hf hzero hgt

end Helpers

/-! ### Definition 7.1: Charge Manifold and Induced Pullback Metric -/

section PullbackMetric

variable {d r : ℕ}

/-- Pullback metric `g^{(ξ)}_{ij} = (∂q_a / ∂ξ^i) g_{ab}(C) (∂q_b / ∂ξ^j)` induced on local
coordinates `ξ ∈ ℝ^d` of a charge manifold parametrized by `q : ℝ^d → ℝ^r` (Definition 7.1). -/
noncomputable def pullbackMetric
    (gC : Matrix (Fin r) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (ξ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    ∑ a : Fin r, ∑ b : Fin r,
      fderiv ℝ (fun η ↦ q η a) ξ (EuclideanSpace.single i 1) * gC a b *
        fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1)

@[simp]
theorem pullbackMetric_apply
    (gC : Matrix (Fin r) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (ξ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    pullbackMetric gC q ξ i j =
      ∑ a : Fin r, ∑ b : Fin r,
        fderiv ℝ (fun η ↦ q η a) ξ (EuclideanSpace.single i 1) * gC a b *
          fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1) := by
  rfl

/-- If the ambient charge metric `gC` is symmetric, then its pullback `pullbackMetric gC q ξ`
is symmetric. -/
theorem pullbackMetric_symm
    {gC : Matrix (Fin r) (Fin r) ℝ} (hSymm : gC.IsSymm)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (pullbackMetric gC q ξ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, pullbackMetric_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hSymm.apply a b]; ring

/-- If the ambient charge metric `gC` is positive definite and the differential `Dq(ξ)` is
injective (an immersion), then `pullbackMetric gC q ξ` is positive definite. -/
theorem pullbackMetric_posDef
    {gC : Matrix (Fin r) (Fin r) ℝ} (hPos : gC.PosDef)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    {ξ : EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective (fderiv ℝ q ξ)) :
    (pullbackMetric gC q ξ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · have hsymm : (pullbackMetric gC q ξ).IsSymm := pullbackMetric_symm hPos.isHermitian q ξ
    ext i j
    simpa [Matrix.conjTranspose_apply] using hsymm.apply i j
  · intro v hv
    have hd : Nonempty (Fin d) := by
      by_contra hne; apply hv; funext i; exact False.elim (hne ⟨i⟩)
    obtain ⟨i₀⟩ := hd
    have hq_diff : DifferentiableAt ℝ q ξ := by
      by_contra hnd
      have hf0 : fderiv ℝ q ξ = 0 := fderiv_zero_of_not_differentiableAt hnd
      have hsingle0 : EuclideanSpace.single i₀ (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin d)) :=
        hinj (by simp [hf0])
      have h10 : (1 : ℝ) = 0 := by
        have := congr_fun (congr_arg WithLp.ofLp hsingle0) i₀
        simp at this
      exact one_ne_zero h10
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := fun hw0 ↦
      hv (funext fun i ↦ by simpa [w] using congr_fun (congr_arg WithLp.ofLp hw0) i)
    let u : EuclideanSpace ℝ (Fin r) := fderiv ℝ q ξ w
    have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne (hinj (by simpa [u] using hu0))
    have hu_ofLp_ne : u.ofLp ≠ 0 := fun h ↦ hu_ne (by ext a; exact congr_fun h a)
    have hcoord : ∀ a : Fin r,
        u a = ∑ i : Fin d, v i * fderiv ℝ (fun η ↦ q η a) ξ (EuclideanSpace.single i 1) := by
      intro a
      have hw_sum : w = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
        simpa [w] using euclideanSpace_eq_sum_single w
      have hu_eq : u = ∑ i : Fin d, v i • fderiv ℝ q ξ (EuclideanSpace.single i 1) := by
        calc
          u = fderiv ℝ q ξ (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) := by
                simp only [u]; rw [← hw_sum]
          _ = ∑ i : Fin d, v i • fderiv ℝ q ξ (EuclideanSpace.single i 1) := by
                rw [map_sum]
                exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      change EuclideanSpace.proj a u = _
      rw [hu_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, fderiv_coord_apply hq_diff]
      rfl
    have hquad :
        star v ⬝ᵥ (pullbackMetric gC q ξ).mulVec v = star u.ofLp ⬝ᵥ gC.mulVec u.ofLp := by
      let J : Fin d → Fin r → ℝ := fun i a ↦
        fderiv ℝ (fun η ↦ q η a) ξ (EuclideanSpace.single i 1)
      simp only [star_trivial, dotProduct, Matrix.mulVec, pullbackMetric_apply]
      have hlhs :
          ∑ i : Fin d, v i * ∑ j : Fin d, (∑ a : Fin r, ∑ b : Fin r, J i a * gC a b * J j b) * v j =
            ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin r, ∑ b : Fin r,
              v i * J i a * gC a b * (v j * J j b) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hrhs :
          ∑ a : Fin r, u a * ∑ b : Fin r, gC a b * u b =
            ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin d, ∑ j : Fin d,
              v i * J i a * gC a b * (v j * J j b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hcoord a, hcoord b]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlhs, hrhs]
      calc
        ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin r, ∑ b : Fin r, v i * J i a * gC a b * (v j * J j b)
          = ∑ i : Fin d, ∑ a : Fin r, ∑ j : Fin d, ∑ b : Fin r,
              v i * J i a * gC a b * (v j * J j b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin r, ∑ i : Fin d, ∑ j : Fin d, ∑ b : Fin r,
              v i * J i a * gC a b * (v j * J j b) := Finset.sum_comm
        _ = ∑ a : Fin r, ∑ i : Fin d, ∑ b : Fin r, ∑ j : Fin d,
              v i * J i a * gC a b * (v j * J j b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin d, ∑ j : Fin d,
              v i * J i a * gC a b * (v j * J j b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hquad]
    exact hPos.dotProduct_mulVec_pos hu_ofLp_ne

/-- At a stationary point `q ξ₀` of a `C²` functional `f`, the intrinsic NQS-metric of the
pulled-back functional `ξ ↦ f (q ξ)` equals the pullback metric of `intrinsicMetric f (q ξ₀)`
along `q` (Definition 7.1). -/
theorem intrinsicMetric_comp_eq_pullback
    {f : EuclideanSpace ℝ (Fin r) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (q ξ₀)) (hq : ContDiffAt ℝ 2 q ξ₀)
    (hstat : fderiv ℝ f (q ξ₀) = 0) :
    intrinsicMetric (fun ξ ↦ f (q ξ)) ξ₀ = pullbackMetric (intrinsicMetric f (q ξ₀)) q ξ₀ := by
  ext i j
  rw [intrinsicMetric_apply, pullbackMetric_apply]
  have hq_cd1 : ContDiffAt ℝ 1 q ξ₀ := hq.of_le (by norm_num)
  have hf_cd1 : ContDiffAt ℝ 1 f (q ξ₀) := hf.of_le (by norm_num)
  have hq_diff : DifferentiableAt ℝ q ξ₀ := hq_cd1.differentiableAt one_ne_zero
  have hq_diff_ev : ∀ᶠ ξ in 𝓝 ξ₀, DifferentiableAt ℝ q ξ :=
    (hq_cd1.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have hf_diff_ev : ∀ᶠ ξ in 𝓝 ξ₀, DifferentiableAt ℝ f (q ξ) :=
    hq_cd1.continuousAt.eventually
      ((hf_cd1.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hfirst_ev :
      (fun ξ ↦ fderiv ℝ (fun η ↦ f (q η)) ξ (EuclideanSpace.single j 1)) =ᶠ[𝓝 ξ₀]
      (fun ξ ↦ ∑ b : Fin r,
        fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1) *
          fderiv ℝ f (q ξ) (EuclideanSpace.single b 1)) := by
    filter_upwards [hq_diff_ev, hf_diff_ev] with ξ hqξ hfξ
    have hcomp : HasFDerivAt (fun η ↦ f (q η)) ((fderiv ℝ f (q ξ)).comp (fderiv ℝ q ξ)) ξ := by
      simpa [Function.comp_def] using hfξ.hasFDerivAt.comp ξ hqξ.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [fderiv_coord_apply hqξ]
  rw [hfirst_ev.fderiv_eq]
  have hterm : ∀ b : Fin r,
      HasFDerivAt
        (fun ξ ↦ fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1) *
          fderiv ℝ f (q ξ) (EuclideanSpace.single b 1))
        (fderiv ℝ (fun η ↦ q η b) ξ₀ (EuclideanSpace.single j 1) •
          ((fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) (q ξ₀)).comp
            (fderiv ℝ q ξ₀))) ξ₀ := by
    intro b
    have hA_cd : ContDiffAt ℝ 1 (fun ξ ↦ fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1))
        ξ₀ := by
      have hqb : ContDiffAt ℝ 2 (fun η ↦ q η b) ξ₀ := by
        simpa [Function.comp_def] using (EuclideanSpace.proj b).contDiff.contDiffAt.comp ξ₀ hq
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp
          ξ₀ (hqb.fderiv_right (m := 1) (by norm_num))
    have hB_base : ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) (q ξ₀) := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).contDiff.contDiffAt.comp
          (q ξ₀) (hf.fderiv_right (m := 1) (by norm_num))
    have hA_d : DifferentiableAt ℝ
        (fun ξ ↦ fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1)) ξ₀ :=
      hA_cd.differentiableAt one_ne_zero
    have hB_d : HasFDerivAt (fun ξ ↦ fderiv ℝ f (q ξ) (EuclideanSpace.single b 1))
        ((fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) (q ξ₀)).comp
          (fderiv ℝ q ξ₀)) ξ₀ := by
      simpa [Function.comp_def] using
        (hB_base.differentiableAt one_ne_zero).hasFDerivAt.comp ξ₀ hq_diff.hasFDerivAt
    have hB0 : fderiv ℝ f (q ξ₀) (EuclideanSpace.single b 1) = 0 := by simp [hstat]
    simpa [hB0] using hA_d.hasFDerivAt.fun_mul hB_d
  have hsum : HasFDerivAt
      (fun ξ ↦ ∑ b : Fin r, fderiv ℝ (fun η ↦ q η b) ξ (EuclideanSpace.single j 1) *
        fderiv ℝ f (q ξ) (EuclideanSpace.single b 1))
      (∑ b : Fin r, fderiv ℝ (fun η ↦ q η b) ξ₀ (EuclideanSpace.single j 1) •
        ((fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) (q ξ₀)).comp
          (fderiv ℝ q ξ₀))) ξ₀ :=
    HasFDerivAt.fun_sum fun b _ ↦ hterm b
  rw [hsum.fderiv, sum_apply]
  calc
    ∑ b : Fin r,
        (fderiv ℝ (fun η ↦ q η b) ξ₀ (EuclideanSpace.single j 1) •
          ((fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) (q ξ₀)).comp
            (fderiv ℝ q ξ₀))) (EuclideanSpace.single i 1)
      = ∑ b : Fin r, fderiv ℝ (fun η ↦ q η b) ξ₀ (EuclideanSpace.single j 1) *
          ∑ a : Fin r, fderiv ℝ (fun η ↦ q η a) ξ₀ (EuclideanSpace.single i 1) *
            intrinsicMetric f (q ξ₀) a b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        congr 1
        rw [fderiv_apply_eq_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [fderiv_coord_apply hq_diff, intrinsicMetric_apply]
    _ = ∑ a : Fin r, ∑ b : Fin r,
          fderiv ℝ (fun η ↦ q η a) ξ₀ (EuclideanSpace.single i 1) *
            intrinsicMetric f (q ξ₀) a b *
            fderiv ℝ (fun η ↦ q η b) ξ₀ (EuclideanSpace.single j 1) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end PullbackMetric

/-! ### Proposition 7.2 (Flat Case): Constant-Metric Charge Geodesics -/

section ChargeGeodesics

variable {r : ℕ}

/-- Second-order self-preservation path energy `(1/2) ∫_0^1 q̇(τ)ᵀ g(C) q̇(τ) dτ` along a curve
`q : ℝ → EuclideanSpace ℝ (Fin r)` (Proposition 7.2). -/
noncomputable def chargePathEnergy
    (G_mat : Matrix (Fin r) (Fin r) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, inner ℝ (deriv q τ) (Matrix.toEuclideanLin G_mat (deriv q τ))

theorem chargePathEnergy_def
    (G_mat : Matrix (Fin r) (Fin r) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin r)) :
    chargePathEnergy G_mat q =
      (1 / 2 : ℝ) *
        ∫ τ in (0 : ℝ)..1, inner ℝ (deriv q τ) (Matrix.toEuclideanLin G_mat (deriv q τ)) := by
  rfl

/-- Constant-velocity affine geodesic `τ ↦ q₀ + τ • (q₁ - q₀)` on `[0, 1]`. -/
noncomputable def affineGeodesic
    (q₀ q₁ : EuclideanSpace ℝ (Fin r)) (τ : ℝ) : EuclideanSpace ℝ (Fin r) :=
  q₀ + τ • (q₁ - q₀)

theorem affineGeodesic_def
    (q₀ q₁ : EuclideanSpace ℝ (Fin r)) (τ : ℝ) :
    affineGeodesic q₀ q₁ τ = q₀ + τ • (q₁ - q₀) := by
  rfl

private lemma chargePathEnergy_eq_affine_add_deviation
    {G_mat : Matrix (Fin r) (Fin r) ℝ} (hG_symm : G_mat.IsSymm)
    (q₀ q₁ : EuclideanSpace ℝ (Fin r))
    {q : ℝ → EuclideanSpace ℝ (Fin r)} (hq_diff : ContDiff ℝ 1 q)
    (hq0 : q 0 = q₀) (hq1 : q 1 = q₁) :
    chargePathEnergy G_mat q =
      chargePathEnergy G_mat (affineGeodesic q₀ q₁) +
        chargePathEnergy G_mat (fun τ ↦ q τ - affineGeodesic q₀ q₁ τ) := by
  let A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (Matrix.toEuclideanLin G_mat).toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin r) := q₁ - q₀
  let η : ℝ → EuclideanSpace ℝ (Fin r) := fun τ ↦ q τ - affineGeodesic q₀ q₁ τ
  have hgeo_cd : ContDiff ℝ 1 (affineGeodesic q₀ q₁) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hgeo_deriv : ∀ τ : ℝ, deriv (affineGeodesic q₀ q₁) τ = v := fun τ ↦ by
    have hd : HasDerivAt (affineGeodesic q₀ q₁) ((1 : ℝ) • v) τ :=
      ((hasDerivAt_id τ).smul_const v).const_add q₀
    simpa using hd.deriv
  have hη_deriv : ∀ τ : ℝ, deriv η τ = deriv q τ - v := fun τ ↦ by
    have hsub := ((hq_diff.differentiable one_ne_zero τ).hasDerivAt).fun_sub
      ((hgeo_cd.differentiable one_ne_zero τ).hasDerivAt)
    rw [hsub.deriv, hgeo_deriv τ]
  have hη_cont : Continuous (deriv η) := (hq_diff.sub hgeo_cd).continuous_deriv le_rfl
  have hcross_zero : ∫ τ in (0 : ℝ)..1, inner ℝ (A v) (deriv η τ) = 0 := by
    let lin : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := innerSL ℝ (A v)
    have hderiv_lin : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ lin (η s)) (inner ℝ (A v) (deriv η τ)) τ := fun τ _ ↦ by
      simpa [lin, innerSL_apply_apply, Function.comp_def] using
        lin.hasFDerivAt.comp_hasDerivAt τ
          ((hq_diff.sub hgeo_cd).differentiable one_ne_zero τ).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_lin
      ((continuous_const.inner hη_cont).intervalIntegrable 0 1)]
    have hη0 : η 0 = 0 := by simp [η, affineGeodesic_def, hq0]
    have hη1 : η 1 = 0 := by simp [η, affineGeodesic_def, hq1]
    simp [hη0, hη1]
  have hint_expand :
      ∫ τ in (0 : ℝ)..1, inner ℝ (deriv q τ) (A (deriv q τ)) =
        ∫ τ in (0 : ℝ)..1, (inner ℝ v (A v) + 2 * inner ℝ (A v) (deriv η τ) +
          inner ℝ (deriv η τ) (A (deriv η τ))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hsplit : deriv q τ = v + deriv η τ := by rw [hη_deriv τ]; abel
    have hsym : inner ℝ v (A (deriv η τ)) = inner ℝ (A v) (deriv η τ) :=
      inner_toEuclideanLin_symm hG_symm v (deriv η τ)
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
      hsym, real_inner_comm (deriv η τ) (A v)]
    ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ inner ℝ v (A v)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ 2 * inner ℝ (A v) (deriv η τ)) volume 0 1 :=
    (continuous_const.mul (continuous_const.inner hη_cont)).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun τ : ℝ ↦ inner ℝ (deriv η τ) (A (deriv η τ))) volume 0 1 :=
    (hη_cont.inner (A.continuous.comp hη_cont)).intervalIntegrable 0 1
  simp only [chargePathEnergy_def]
  have hgeo_int :
      ∫ τ in (0 : ℝ)..1, inner ℝ (deriv (affineGeodesic q₀ q₁) τ)
        (Matrix.toEuclideanLin G_mat (deriv (affineGeodesic q₀ q₁) τ)) =
        ∫ _ in (0 : ℝ)..1, inner ℝ v (Matrix.toEuclideanLin G_mat v) := by
    simp only [hgeo_deriv]
  rw [hgeo_int]
  dsimp only [A, η, LinearMap.coe_toContinuousLinearMap'] at *
  rw [hint_expand, intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hcross_zero]
  ring

/-- **Geodesics minimize second-order self-preservation cost** (Proposition 7.2): for a positive
definite symmetric metric `g(C)` and any `C¹` curve `q` with `q(0) = q₀` and `q(1) = q₁`,
`E[affineGeodesic q₀ q₁] ≤ E[q]`. -/
theorem affineGeodesic_minimizes_chargePathEnergy
    {G_mat : Matrix (Fin r) (Fin r) ℝ} (hG_symm : G_mat.IsSymm) (hG_pos : G_mat.PosDef)
    (q₀ q₁ : EuclideanSpace ℝ (Fin r))
    {q : ℝ → EuclideanSpace ℝ (Fin r)} (hq_diff : ContDiff ℝ 1 q)
    (hq0 : q 0 = q₀) (hq1 : q 1 = q₁) :
    chargePathEnergy G_mat (affineGeodesic q₀ q₁) ≤ chargePathEnergy G_mat q := by
  rw [chargePathEnergy_eq_affine_add_deviation hG_symm q₀ q₁ hq_diff hq0 hq1]
  have hnonneg : 0 ≤ chargePathEnergy G_mat (fun τ ↦ q τ - affineGeodesic q₀ q₁ τ) := by
    rw [chargePathEnergy_def]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦ inner_toEuclideanLin_nonneg hG_pos _)
  linarith

/-- **Uniqueness of constant-metric charge geodesics** (Proposition 7.2): for a positive definite
symmetric metric `g(C)`, a `C¹` path `q` connecting `q₀` to `q₁` minimizes `chargePathEnergy`
among all `C¹` paths with the same endpoints if and only if `q` coincides with
`affineGeodesic q₀ q₁` on `[0, 1]`. -/
theorem minimizes_chargePathEnergy_iff_eq_affineGeodesic
    {G_mat : Matrix (Fin r) (Fin r) ℝ} (hG_symm : G_mat.IsSymm) (hG_pos : G_mat.PosDef)
    (q₀ q₁ : EuclideanSpace ℝ (Fin r))
    {q : ℝ → EuclideanSpace ℝ (Fin r)} (hq_diff : ContDiff ℝ 1 q)
    (hq0 : q 0 = q₀) (hq1 : q 1 = q₁) :
    (∀ q' : ℝ → EuclideanSpace ℝ (Fin r), ContDiff ℝ 1 q' → q' 0 = q₀ → q' 1 = q₁ →
      chargePathEnergy G_mat q ≤ chargePathEnergy G_mat q') ↔
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, q τ = affineGeodesic q₀ q₁ τ := by
  constructor
  · intro hmin
    have hgeo_cd : ContDiff ℝ 1 (affineGeodesic q₀ q₁) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hle := hmin (affineGeodesic q₀ q₁) hgeo_cd (by simp [affineGeodesic_def])
      (by simp [affineGeodesic_def])
    rw [chargePathEnergy_eq_affine_add_deviation hG_symm q₀ q₁ hq_diff hq0 hq1] at hle
    let η : ℝ → EuclideanSpace ℝ (Fin r) := fun τ ↦ q τ - affineGeodesic q₀ q₁ τ
    have hη_cd : ContDiff ℝ 1 η := hq_diff.sub hgeo_cd
    have hη_cont : Continuous (deriv η) := hη_cd.continuous_deriv le_rfl
    let A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
      (Matrix.toEuclideanLin G_mat).toContinuousLinearMap
    have hf_cont : Continuous (fun τ ↦ inner ℝ (deriv η τ) (A (deriv η τ))) :=
      hη_cont.inner (A.continuous.comp hη_cont)
    have hint_le : ∫ τ in (0 : ℝ)..1, inner ℝ (deriv η τ) (A (deriv η τ)) ≤ 0 := by
      have : chargePathEnergy G_mat η ≤ 0 := by linarith
      rw [chargePathEnergy_def] at this
      simpa only [A, LinearMap.coe_toContinuousLinearMap'] using (by linarith : _)
    have hderiv_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, deriv η τ = 0 := by
      intro τ hτ
      apply eq_zero_of_inner_toEuclideanLin_eq_zero hG_pos
      have hnn := inner_toEuclideanLin_nonneg hG_pos (deriv η τ)
      by_contra hne
      have hpos : (0 : ℝ) < inner ℝ (deriv η τ) (A (deriv η τ)) := lt_of_le_of_ne hnn (Ne.symm hne)
      have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one continuousOn_const hf_cont.continuousOn
        (fun t _ ↦ inner_toEuclideanLin_nonneg hG_pos (deriv η t)) ⟨τ, hτ, hpos⟩
      simp only [intervalIntegral.integral_zero] at hlt
      linarith
    intro τ hτ
    have hftc : ∫ s in (0 : ℝ)..τ, deriv η s = η τ - η 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hη_cd.differentiable one_ne_zero s).hasDerivAt)
        (hη_cont.intervalIntegrable 0 τ)
    have hint0 : ∫ s in (0 : ℝ)..τ, deriv η s = 0 := by
      have hcongr :
          ∫ s in (0 : ℝ)..τ, deriv η s = ∫ _ in (0 : ℝ)..τ, (0 : EuclideanSpace ℝ (Fin r)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hτ.1] at hs
        exact hderiv_zero s ⟨hs.1, hs.2.trans hτ.2⟩
      simp [hcongr]
    have hη0 : η 0 = 0 := by simp [η, affineGeodesic_def, hq0]
    have hητ : η τ = 0 := by simpa [hη0] using hftc.symm.trans hint0
    exact sub_eq_zero.mp hητ
  · intro heq q' hq'_diff hq'0 hq'1
    have henergy_eq : chargePathEnergy G_mat q = chargePathEnergy G_mat (affineGeodesic q₀ q₁) := by
      simp only [chargePathEnergy_def]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ τ : ℝ ∂volume, τ ≠ 1 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with τ hτ1 hτ_mem
      rw [Set.uIoc_of_le zero_le_one] at hτ_mem
      have hτ_Ioo : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ_mem.1, lt_of_le_of_ne hτ_mem.2 hτ1⟩
      have hev : q =ᶠ[𝓝 τ] affineGeodesic q₀ q₁ := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ_Ioo] with t ht
        exact heq t (Set.Ioo_subset_Icc_self ht)
      rw [hev.deriv_eq]
    rw [henergy_eq]
    exact affineGeodesic_minimizes_chargePathEnergy hG_symm hG_pos q₀ q₁ hq'_diff hq'0 hq'1

end ChargeGeodesics

/-! ### Proposition 7.2 (Curved Case): Local-Coordinate Riemannian Geodesics -/

section CurvedGeodesics

variable {d : ℕ}

/-- Riemannian path energy `(1/2) ∫_0^1 γ̇(τ)ᵀ g(γ(τ)) γ̇(τ) dτ` in local coordinates
(Proposition 7.2). -/
noncomputable def riemannianPathEnergy
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ τ in (0 : ℝ)..1, inner ℝ (deriv γ τ) (Matrix.toEuclideanLin (g (γ τ)) (deriv γ τ))

theorem riemannianPathEnergy_def
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    riemannianPathEnergy g γ =
      (1 / 2 : ℝ) *
        ∫ τ in (0 : ℝ)..1, inner ℝ (deriv γ τ) (Matrix.toEuclideanLin (g (γ τ)) (deriv γ τ)) := by
  rfl

/-- Christoffel symbol of the first kind:
`Γ_{k,ij}(x) = (1/2) (∂_i g_{jk}(x) + ∂_j g_{ik}(x) - ∂_k g_{ij}(x))`. -/
noncomputable def christoffelLower
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  (1 / 2 : ℝ) *
    (fderiv ℝ (fun y ↦ g y j k) x (EuclideanSpace.single i 1) +
      fderiv ℝ (fun y ↦ g y i k) x (EuclideanSpace.single j 1) -
      fderiv ℝ (fun y ↦ g y i j) x (EuclideanSpace.single k 1))

theorem christoffelLower_def
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    christoffelLower g x k i j =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y ↦ g y j k) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ g y i k) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun y ↦ g y i j) x (EuclideanSpace.single k 1)) := by
  rfl

/-- Christoffel symbol of the second kind:
`Γ^m_{ij}(x) = ∑_k g^{mk}(x) Γ_{k,ij}(x)`. -/
noncomputable def christoffelSymbol
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m i j : Fin d) : ℝ :=
  ∑ k : Fin d, (g x)⁻¹ m k * christoffelLower g x k i j

theorem christoffelSymbol_def
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m i j : Fin d) :
    christoffelSymbol g x m i j =
      ∑ k : Fin d, (g x)⁻¹ m k * christoffelLower g x k i j := by
  rfl

/-- Local-coordinate geodesic equation on `[0, 1]`:
`γ̈^m(τ) + ∑_{i,j} Γ^m_{ij}(γ(τ)) γ̇^i(τ) γ̇^j(τ) = 0` for all `τ ∈ [0, 1]` and `m : Fin d`. -/
def IsRiemannianGeodesic
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin d,
    deriv (deriv γ) τ m +
      ∑ i : Fin d, ∑ j : Fin d,
        christoffelSymbol g (γ τ) m i j * deriv γ τ i * deriv γ τ j = 0

theorem isRiemannianGeodesic_def
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsRiemannianGeodesic g γ =
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin d,
        deriv (deriv γ) τ m +
          ∑ i : Fin d, ∑ j : Fin d,
            christoffelSymbol g (γ τ) m i j * deriv γ τ i * deriv γ τ j = 0) := by
  rfl

@[simp]
theorem isRiemannianGeodesic_iff
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsRiemannianGeodesic g γ ↔
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin d,
        deriv (deriv γ) τ m +
          ∑ i : Fin d, ∑ j : Fin d,
            christoffelSymbol g (γ τ) m i j * deriv γ τ i * deriv γ τ j = 0 := by
  exact Iff.rfl

private lemma contDiff_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ) : ContDiff ℝ 1 (deriv γ) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv] at hγ
  exact hγ.2.2

private lemma continuous_metric_partial
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_diff : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ g x i j))
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hcγ : Continuous γ) (i j k : Fin d) :
    Continuous (fun τ ↦ fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1)) :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
    ((hg_diff i j).continuous_fderiv one_ne_zero)).comp hcγ

/-- **First variation formula for the Riemannian path energy** (Proposition 7.2): for a `C¹`
symmetric metric field `g`, a `C²` curve `γ`, and any `C²` variation `η` vanishing at the
endpoints `0` and `1`, the first variation at `s = 0` equals the negated pairing of `η` with the
covariant geodesic operator. -/
theorem firstVariation_riemannianEnergy
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_diff : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ g x i j))
    (hg_symm : ∀ x, (g x).IsSymm)
    {γ η : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_diff : ContDiff ℝ 2 γ) (hη_diff : ContDiff ℝ 2 η)
    (hη0 : η 0 = 0) (hη1 : η 1 = 0) :
    HasDerivAt (fun s : ℝ ↦ riemannianPathEnergy g (fun τ ↦ γ τ + s • η τ))
      (-∫ τ in (0 : ℝ)..1, ∑ k : Fin d, η τ k *
        (∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i +
          ∑ i : Fin d, ∑ j : Fin d,
            christoffelLower g (γ τ) k i j * deriv γ τ i * deriv γ τ j)) 0 := by
  have hγ_d1 : ContDiff ℝ 1 γ := hγ_diff.of_le (by norm_num)
  have hη_d1 : ContDiff ℝ 1 η := hη_diff.of_le (by norm_num)
  have hdγ_d1 : ContDiff ℝ 1 (deriv γ) := contDiff_deriv_of_two hγ_diff
  have hdη_d1 : ContDiff ℝ 1 (deriv η) := contDiff_deriv_of_two hη_diff
  let F : ℝ → ℝ → ℝ := fun s τ ↦
    ∑ i : Fin d, ∑ j : Fin d,
      g (γ τ + s • η τ) i j * (deriv γ τ i + s * deriv η τ i) *
        (deriv γ τ j + s * deriv η τ j)
  let F' : ℝ → ℝ := fun τ ↦
    (∑ k : Fin d, η τ k *
        ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1) *
            deriv γ τ i * deriv γ τ j) +
      2 * ∑ k : Fin d, deriv η τ k * ∑ i : Fin d, g (γ τ) k i * deriv γ τ i
  have hE_eq :
      (fun s : ℝ ↦ riemannianPathEnergy g (fun τ ↦ γ τ + s • η τ)) =
      (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, F s τ) := by
    funext s
    rw [riemannianPathEnergy_def]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hdt : deriv (fun t ↦ γ t + s • η t) τ = deriv γ τ + s • deriv η τ :=
      (((hγ_d1.differentiable one_ne_zero τ).hasDerivAt).fun_add
        (((hη_d1.differentiable one_ne_zero τ).hasDerivAt).const_smul s)).deriv
    rw [hdt, inner_toEuclideanLin_self]
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have hpath : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ γ p.2 + p.1 • η p.2) :=
      (hγ_d1.comp contDiff_snd).add (contDiff_fst.smul (hη_d1.comp contDiff_snd))
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have hvi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv γ p.2 i + p.1 * deriv η p.2 i) :=
      (((EuclideanSpace.proj i).contDiff.comp hdγ_d1).comp contDiff_snd).add
        (contDiff_fst.mul (((EuclideanSpace.proj i).contDiff.comp hdη_d1).comp contDiff_snd))
    have hvj : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv γ p.2 j + p.1 * deriv η p.2 j) :=
      (((EuclideanSpace.proj j).contDiff.comp hdγ_d1).comp contDiff_snd).add
        (contDiff_fst.mul (((EuclideanSpace.proj j).contDiff.comp hdη_d1).comp contDiff_snd))
    exact (((hg_diff i j).comp hpath).mul hvi).mul hvj
  have hF_deriv : ∀ τ : ℝ, HasDerivAt (fun s ↦ F s τ) (F' τ) 0 := by
    intro τ
    have hterm : ∀ i j : Fin d,
        HasDerivAt
          (fun s ↦ g (γ τ + s • η τ) i j * (deriv γ τ i + s * deriv η τ i) *
            (deriv γ τ j + s * deriv η τ j))
          ((∑ k : Fin d, η τ k * fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1)) *
              deriv γ τ i * deriv γ τ j +
            g (γ τ) i j * deriv η τ i * deriv γ τ j +
            g (γ τ) i j * deriv γ τ i * deriv η τ j) 0 := by
      intro i j
      have harg : HasDerivAt (fun s : ℝ ↦ γ τ + s • η τ) (η τ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η τ)).const_add (γ τ)
      have hg0 : HasDerivAt (fun s : ℝ ↦ g (γ τ + s • η τ) i j)
          (∑ k : Fin d, η τ k *
            fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1)) 0 := by
        have hg_d := (hg_diff i j).differentiable one_ne_zero (γ τ + (0 : ℝ) • η τ)
        have hcomp := hg_d.hasFDerivAt.comp_hasDerivAt 0 harg
        rw [← fderiv_apply_eq_sum]
        simpa [Function.comp_def] using hcomp
      have hvi : HasDerivAt (fun s : ℝ ↦ deriv γ τ i + s * deriv η τ i) (deriv η τ i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv η τ i)).const_add (deriv γ τ i)
      have hvj : HasDerivAt (fun s : ℝ ↦ deriv γ τ j + s * deriv η τ j) (deriv η τ j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv η τ j)).const_add (deriv γ τ j)
      convert (hg0.fun_mul hvi).fun_mul hvj using 1
      simp only [zero_smul, add_zero, zero_mul]
      ring
    convert HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j using 1
    simp only [F']
    have hpart1 :
        ∑ k : Fin d, η τ k *
            ∑ i : Fin d, ∑ j : Fin d,
              fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1) *
                deriv γ τ i * deriv γ τ j =
          ∑ i : Fin d, ∑ j : Fin d,
            (∑ k : Fin d, η τ k * fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1)) *
              deriv γ τ i * deriv γ τ j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have hpart2 :
        2 * ∑ k : Fin d, deriv η τ k * ∑ i : Fin d, g (γ τ) k i * deriv γ τ i =
          (∑ i : Fin d, ∑ j : Fin d, g (γ τ) i j * deriv η τ i * deriv γ τ j) +
          (∑ i : Fin d, ∑ j : Fin d, g (γ τ) i j * deriv γ τ i * deriv η τ j) := by
      have hswap :
          ∑ i : Fin d, ∑ j : Fin d, g (γ τ) i j * deriv γ τ i * deriv η τ j =
            ∑ i : Fin d, ∑ j : Fin d, g (γ τ) i j * deriv η τ i * deriv γ τ j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [(hg_symm (γ τ)).apply j i]; ring
      rw [hswap, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpart1, hpart2]; simp_rw [Finset.sum_add_distrib]; ring
  have hcγ : Continuous γ := hγ_d1.continuous
  have hcdγ : Continuous (deriv γ) := hdγ_d1.continuous
  have hcddγ : Continuous (deriv (deriv γ)) := hdγ_d1.continuous_deriv le_rfl
  have hcη : Continuous η := hη_d1.continuous
  have hcdη : Continuous (deriv η) := hdη_d1.continuous
  have hcg : ∀ i j : Fin d, Continuous (fun τ ↦ g (γ τ) i j) := fun i j ↦
    (hg_diff i j).continuous.comp hcγ
  have hcdg : ∀ i j k : Fin d,
      Continuous (fun τ ↦ fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1)) :=
    continuous_metric_partial hg_diff hcγ
  have hF'_cont : Continuous F' := by
    refine Continuous.add ?_ (continuous_const.mul ?_)
    · exact continuous_finsetSum _ fun k _ ↦
        ((EuclideanSpace.proj k).continuous.comp hcη).mul
          (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
            ((hcdg i j k).mul ((EuclideanSpace.proj i).continuous.comp hcdγ)).mul
              ((EuclideanSpace.proj j).continuous.comp hcdγ))
    · exact continuous_finsetSum _ fun k _ ↦
        ((EuclideanSpace.proj k).continuous.comp hcdη).mul
          (continuous_finsetSum _ fun i _ ↦
            (hcg k i).mul ((EuclideanSpace.proj i).continuous.comp hcdγ))
  have hint_deriv :
      HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..1, F s τ) (∫ τ in (0 : ℝ)..1, F' τ) 0 := by
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (x₀ := (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ)) Filter.univ_mem hF_cd.contDiffOn
    have hderiv := hfd.hasDerivAt
    have hfd_eq : ∀ τ : ℝ,
        fderiv ℝ (fun s ↦ F s τ) 0 = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' τ) :=
      fun τ ↦ (hF_deriv τ).hasFDerivAt.fderiv
    have hint_clm : IntervalIntegrable (fun τ ↦ fderiv ℝ (fun s ↦ F s τ) 0) volume 0 1 := by
      simp_rw [hfd_eq]
      exact (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous).comp
        hF'_cont).intervalIntegrable 0 1
    have heval :
        (∫ τ in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F s τ) 0) (1 : ℝ) = ∫ τ in (0 : ℝ)..1, F' τ := by
      simpa [hfd_eq] using
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_clm).symm
    rwa [heval] at hderiv
  let B : ℝ → ℝ := fun τ ↦ ∑ k : Fin d, η τ k * ∑ i : Fin d, g (γ τ) k i * deriv γ τ i
  let B' : ℝ → ℝ := fun τ ↦
    (∑ k : Fin d, deriv η τ k * ∑ i : Fin d, g (γ τ) k i * deriv γ τ i) +
      ∑ k : Fin d, η τ k *
        ((∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i) +
          ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
              deriv γ τ i * deriv γ τ j)
  have hB_deriv : ∀ τ : ℝ, HasDerivAt B (B' τ) τ := by
    intro τ
    have hterm : ∀ k : Fin d,
        HasDerivAt (fun t ↦ η t k * ∑ i : Fin d, g (γ t) k i * deriv γ t i)
          (deriv η τ k * (∑ i : Fin d, g (γ τ) k i * deriv γ τ i) +
            η τ k * ((∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i) +
              ∑ i : Fin d, ∑ j : Fin d,
                fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
                  deriv γ τ i * deriv γ τ j)) τ := by
      intro k
      have hηk : HasDerivAt (fun t ↦ η t k) (deriv η τ k) τ := by
        simpa [Function.comp_def] using
          (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt τ
            (hη_d1.differentiable one_ne_zero τ).hasDerivAt
      have hinner : ∀ i : Fin d,
          HasDerivAt (fun t ↦ g (γ t) k i * deriv γ t i)
            ((∑ j : Fin d,
                fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
                  deriv γ τ i * deriv γ τ j) +
              g (γ τ) k i * deriv (deriv γ) τ i) τ := by
        intro i
        have hg_t : HasDerivAt (fun t ↦ g (γ t) k i)
            (∑ j : Fin d, deriv γ τ j *
              fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1)) τ := by
          rw [← fderiv_apply_eq_sum]
          simpa [Function.comp_def] using
            ((hg_diff k i).differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ
              (hγ_d1.differentiable one_ne_zero τ).hasDerivAt
        have hdγi : HasDerivAt (fun t ↦ deriv γ t i) (deriv (deriv γ) τ i) τ := by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt τ
              (hdγ_d1.differentiable one_ne_zero τ).hasDerivAt
        convert hg_t.fun_mul hdγi using 1
        rw [Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      convert hηk.fun_mul (HasDerivAt.fun_sum fun i _ ↦ hinner i) using 1
      simp_rw [Finset.sum_add_distrib]; ring
    convert HasDerivAt.fun_sum fun k _ ↦ hterm k using 1
    simp only [B', Finset.sum_add_distrib]
  have hB'_cont : Continuous B' := by
    refine Continuous.add ?_ ?_
    · exact continuous_finsetSum _ fun k _ ↦
        ((EuclideanSpace.proj k).continuous.comp hcdη).mul
          (continuous_finsetSum _ fun i _ ↦
            (hcg k i).mul ((EuclideanSpace.proj i).continuous.comp hcdγ))
    · exact continuous_finsetSum _ fun k _ ↦
        ((EuclideanSpace.proj k).continuous.comp hcη).mul (Continuous.add
          (continuous_finsetSum _ fun i _ ↦
            (hcg k i).mul ((EuclideanSpace.proj i).continuous.comp hcddγ))
          (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
            ((hcdg k i j).mul ((EuclideanSpace.proj i).continuous.comp hcdγ)).mul
              ((EuclideanSpace.proj j).continuous.comp hcdγ)))
  have hB_int_zero : ∫ τ in (0 : ℝ)..1, B' τ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hB_deriv τ)
      (hB'_cont.intervalIntegrable 0 1)]
    simp [B, hη0, hη1]
  have hdiff_pt : ∀ τ : ℝ,
      (1 / 2 : ℝ) * F' τ - B' τ =
        -(∑ k : Fin d, η τ k *
          (∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i +
            ∑ i : Fin d, ∑ j : Fin d,
              christoffelLower g (γ τ) k i j * deriv γ τ i * deriv γ τ j)) := by
    intro τ
    have hchrist : ∀ k : Fin d,
        ∑ i : Fin d, ∑ j : Fin d,
            christoffelLower g (γ τ) k i j * deriv γ τ i * deriv γ τ j =
          (∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
              deriv γ τ i * deriv γ τ j) -
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1) *
              deriv γ τ i * deriv γ τ j := by
      intro k
      have hsym_k : ∀ j : Fin d, (fun y ↦ g y j k) = (fun y ↦ g y k j) := fun j ↦
        funext fun y ↦ (hg_symm y).apply k j
      have hswap :
          ∑ i : Fin d, ∑ j : Fin d,
              fderiv ℝ (fun y ↦ g y k j) (γ τ) (EuclideanSpace.single i 1) *
                deriv γ τ i * deriv γ τ j =
            ∑ i : Fin d, ∑ j : Fin d,
              fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
                deriv γ τ i * deriv γ τ j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      calc
        ∑ i : Fin d, ∑ j : Fin d,
            christoffelLower g (γ τ) k i j * deriv γ τ i * deriv γ τ j
          = (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
                fderiv ℝ (fun y ↦ g y k j) (γ τ) (EuclideanSpace.single i 1) *
                  deriv γ τ i * deriv γ τ j) +
            (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
                fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
                  deriv γ τ i * deriv γ τ j) -
            (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
                fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1) *
                  deriv γ τ i * deriv γ τ j) := by
            simp_rw [christoffelLower_def, hsym_k, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by rw [hswap]; ring
    simp only [F', B']
    have hneg_sum :
        -(∑ k : Fin d, η τ k *
            (∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i +
              ∑ i : Fin d, ∑ j : Fin d,
                christoffelLower g (γ τ) k i j * deriv γ τ i * deriv γ τ j)) =
          (1 / 2 : ℝ) * (∑ k : Fin d, η τ k * ∑ i : Fin d, ∑ j : Fin d,
              fderiv ℝ (fun y ↦ g y i j) (γ τ) (EuclideanSpace.single k 1) *
                deriv γ τ i * deriv γ τ j) -
          ∑ k : Fin d, η τ k *
            ((∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i) +
              ∑ i : Fin d, ∑ j : Fin d,
                fderiv ℝ (fun y ↦ g y k i) (γ τ) (EuclideanSpace.single j 1) *
                  deriv γ τ i * deriv γ τ j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hchrist k]; ring
    rw [hneg_sum]; ring
  rw [hE_eq]
  convert hint_deriv.const_mul (1 / 2 : ℝ) using 1
  have h1 : (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, F' τ =
      ∫ τ in (0 : ℝ)..1, ((1 / 2 : ℝ) * F' τ - B' τ) := by
    have hhalf : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) * F' τ) volume 0 1 :=
      (continuous_const.mul hF'_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hhalf (hB'_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hB_int_zero, sub_zero]
  rw [h1, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun τ _ ↦ (hdiff_pt τ).symm

/-- **Variational characterization of curved Riemannian geodesics** (Proposition 7.2): for a `C¹`
symmetric positive definite metric field `g` and a `C²` curve `γ`, the first variation of
`riemannianPathEnergy g` vanishes for every `C²` endpoint-fixing variation `η` if and only if
`γ` satisfies the local-coordinate Riemannian geodesic equation `IsRiemannianGeodesic g γ`. -/
theorem firstVariation_riemannianEnergy_eq_zero_iff_geodesic
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_diff : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ g x i j))
    (hg_symm : ∀ x, (g x).IsSymm) (hg_pos : ∀ x, (g x).PosDef)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_diff : ContDiff ℝ 2 γ) :
    (∀ η : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 η → η 0 = 0 → η 1 = 0 →
      deriv (fun s : ℝ ↦ riemannianPathEnergy g (fun τ ↦ γ τ + s • η τ)) 0 = 0) ↔
      IsRiemannianGeodesic g γ := by
  let R : ℝ → Fin d → ℝ := fun τ k ↦
    ∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i +
      ∑ i : Fin d, ∑ j : Fin d,
        christoffelLower g (γ τ) k i j * deriv γ τ i * deriv γ τ j
  have hR_iff_geo : ∀ τ : ℝ,
      (∀ k : Fin d, R τ k = 0) ↔
        ∀ m : Fin d, deriv (deriv γ) τ m +
          ∑ i : Fin d, ∑ j : Fin d,
            christoffelSymbol g (γ τ) m i j * deriv γ τ i * deriv γ τ j = 0 := by
    intro τ
    have hdet : IsUnit (g (γ τ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hg_pos (γ τ)).isUnit
    have hinv_mul : (g (γ τ))⁻¹ * g (γ τ) = 1 := Matrix.nonsing_inv_mul _ hdet
    have hmul_inv : g (γ τ) * (g (γ τ))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have hraise : ∀ m : Fin d,
        ∑ k : Fin d, (g (γ τ))⁻¹ m k * R τ k =
          deriv (deriv γ) τ m +
            ∑ i : Fin d, ∑ j : Fin d,
              christoffelSymbol g (γ τ) m i j * deriv γ τ i * deriv γ τ j := by
      intro m
      simp only [R, mul_add, Finset.sum_add_distrib]
      congr 1
      · calc
          ∑ k : Fin d, (g (γ τ))⁻¹ m k * ∑ i : Fin d, g (γ τ) k i * deriv (deriv γ) τ i
            = ∑ i : Fin d, (∑ k : Fin d, (g (γ τ))⁻¹ m k * g (γ τ) k i) * deriv (deriv γ) τ i := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ i : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) m i * deriv (deriv γ) τ i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hmi := congr_fun (congr_fun hinv_mul m) i
                simpa [Matrix.mul_apply] using congr_arg (· * deriv (deriv γ) τ i) hmi
          _ = deriv (deriv γ) τ m := by simp [Matrix.one_apply]
      · simp_rw [christoffelSymbol_def, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
    constructor
    · intro hR m
      rw [← hraise m]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hR k, mul_zero]
    · intro hgeo k
      have hsum0 : ∑ m : Fin d, g (γ τ) k m * ∑ l : Fin d, (g (γ τ))⁻¹ m l * R τ l = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [hraise m, hgeo m, mul_zero]
      have hlower :
          ∑ m : Fin d, g (γ τ) k m * ∑ l : Fin d, (g (γ τ))⁻¹ m l * R τ l = R τ k := by
        calc
          ∑ m : Fin d, g (γ τ) k m * ∑ l : Fin d, (g (γ τ))⁻¹ m l * R τ l
            = ∑ l : Fin d, (∑ m : Fin d, g (γ τ) k m * (g (γ τ))⁻¹ m l) * R τ l := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) k l * R τ l := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                have hkl := congr_fun (congr_fun hmul_inv k) l
                simpa [Matrix.mul_apply] using congr_arg (· * R τ l) hkl
          _ = R τ k := by simp [Matrix.one_apply]
      linarith
  constructor
  · intro hvar
    rw [isRiemannianGeodesic_iff]
    have hR_cont : ∀ k : Fin d, Continuous (fun τ ↦ R τ k) := by
      intro k
      have hcγ : Continuous γ := hγ_diff.continuous
      have hdγ_d1 : ContDiff ℝ 1 (deriv γ) := contDiff_deriv_of_two hγ_diff
      have hcdγ : Continuous (deriv γ) := hdγ_d1.continuous
      have hcddγ : Continuous (deriv (deriv γ)) := hdγ_d1.continuous_deriv le_rfl
      have hcdg := continuous_metric_partial hg_diff hcγ
      refine Continuous.add
        (continuous_finsetSum _ fun i _ ↦
          ((hg_diff k i).continuous.comp hcγ).mul ((EuclideanSpace.proj i).continuous.comp hcddγ))
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)
      have hch : Continuous (fun τ ↦ christoffelLower g (γ τ) k i j) := by
        simp_rw [christoffelLower_def]
        exact continuous_const.mul (((hcdg j k i).add (hcdg i k j)).sub (hcdg i j k))
      exact (hch.mul ((EuclideanSpace.proj i).continuous.comp hcdγ)).mul
        ((EuclideanSpace.proj j).continuous.comp hcdγ)
    have hR_zero : ∀ k : Fin d, ∀ τ ∈ Set.Icc (0 : ℝ) 1, R τ k = 0 := fun k ↦
      eq_zero_on_Icc_of_integral_mul_eq_zero (hR_cont k) fun φ hφ hφ0 hφ1 ↦ by
        let η : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ φ τ • EuclideanSpace.single k 1
        have hη_cd : ContDiff ℝ 2 η := hφ.smul contDiff_const
        have hη0 : η 0 = 0 := by simp [η, hφ0]
        have hη1 : η 1 = 0 := by simp [η, hφ1]
        have hd0 := (firstVariation_riemannianEnergy hg_diff hg_symm hγ_diff hη_cd hη0 hη1).deriv
        have hint0 : ∫ τ in (0 : ℝ)..1, ∑ l : Fin d, η τ l * R τ l = 0 := by
          have : -(∫ τ in (0 : ℝ)..1, ∑ l : Fin d, η τ l * R τ l) = 0 :=
            hd0.symm.trans (hvar η hη_cd hη0 hη1)
          linarith
        have hcollapse : ∀ τ : ℝ, ∑ l : Fin d, η τ l * R τ l = φ τ * R τ k := fun τ ↦ by
          simp [η]
        simpa [hcollapse] using hint0
    intro τ hτ
    exact (hR_iff_geo τ).mp fun k ↦ hR_zero k τ hτ
  · intro hgeo η hη_diff hη0 hη1
    rw [(firstVariation_riemannianEnergy hg_diff hg_symm hγ_diff hη_diff hη0 hη1).deriv]
    have hint0 : ∫ τ in (0 : ℝ)..1, ∑ k : Fin d, η τ k * R τ k = 0 := by
      have hcongr :
          ∫ τ in (0 : ℝ)..1, ∑ k : Fin d, η τ k * R τ k = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hτ
        exact Finset.sum_eq_zero fun k _ ↦ by rw [(hR_iff_geo τ).mpr (hgeo τ hτ) k, mul_zero]
      simp [hcongr]
    simpa [R] using congr_arg Neg.neg hint0

private lemma contDiff_pullbackMetric {r : ℕ}
    (gC : Matrix (Fin r) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)} (hq : ContDiff ℝ 2 q)
    (i j : Fin d) :
    ContDiff ℝ 1 (fun ξ ↦ pullbackMetric gC q ξ i j) := by
  have hpart : ∀ (a : Fin r) (k : Fin d),
      ContDiff ℝ 1 (fun ξ ↦ fderiv ℝ (fun η ↦ q η a) ξ (EuclideanSpace.single k 1)) := by
    intro a k
    have hqa : ContDiff ℝ 2 (fun η ↦ q η a) := by
      simpa [Function.comp_def] using (EuclideanSpace.proj a).contDiff.comp hq
    have hfd : ContDiff ℝ 1 (fderiv ℝ (fun η ↦ q η a)) := hqa.fderiv_right (by norm_num)
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.comp hfd
  simp_rw [pullbackMetric_apply]
  exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    ((hpart a i).mul contDiff_const).mul (hpart b j)

/-- **Variational characterization of pullback-metric geodesics**: for a symmetric positive
definite ambient charge metric `gC` and a `C²` immersion `q : ℝ^d → ℝ^r`, the induced pullback
metric `pullbackMetric gC q` is `C¹`, symmetric, and positive definite, so a `C²` coordinate
curve `γ` has vanishing first variation of `riemannianPathEnergy (pullbackMetric gC q)` for all
`C²` endpoint-fixing variations `η` if and only if `γ` satisfies the local-coordinate Riemannian
geodesic equation `IsRiemannianGeodesic (pullbackMetric gC q) γ`. -/
theorem firstVariation_pullbackEnergy_eq_zero_iff_geodesic {r : ℕ}
    {gC : Matrix (Fin r) (Fin r) ℝ} (hgC_symm : gC.IsSymm) (hgC_pos : gC.PosDef)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hq : ContDiff ℝ 2 q) (hq_imm : ∀ ξ, Function.Injective (fderiv ℝ q ξ))
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_diff : ContDiff ℝ 2 γ) :
    (∀ η : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 η → η 0 = 0 → η 1 = 0 →
      deriv (fun s : ℝ ↦
        riemannianPathEnergy (pullbackMetric gC q) (fun τ ↦ γ τ + s • η τ)) 0 = 0) ↔
      IsRiemannianGeodesic (pullbackMetric gC q) γ :=
  firstVariation_riemannianEnergy_eq_zero_iff_geodesic
    (fun i j ↦ contDiff_pullbackMetric gC hq i j)
    (fun ξ ↦ pullbackMetric_symm hgC_symm q ξ)
    (fun ξ ↦ pullbackMetric_posDef hgC_pos (hq_imm ξ))
    hγ_diff

end CurvedGeodesics

end Papers.arxiv_2512_12944
