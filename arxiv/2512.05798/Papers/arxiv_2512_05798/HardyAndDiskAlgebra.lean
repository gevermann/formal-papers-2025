module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Papers.arxiv_2512_05798.Basic

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Multiplicative Operators on $H^\infty(\mathbb{D})$, $A(\mathbb{D})$, and $H^p(\mathbb{D})$

This module formalizes Section 2 and the Hardy-space consequences in
Section 6 of Behera, Liu, and Muthukumar (`arXiv:2512.05798v1`) under
standard Lean axioms:

1. **Bounded analytic algebra $H^\infty(\mathbb{D})$**: bounded composition operators
   `hInftyCompOp`, non-invertibility of `z - w` for $w \in \mathbb{T}$, Gelfand construction of
   nonzero multiplicative operators that are not composition operators
   (`exists_multiplicative_not_compOp_hInfty_of_mem_sphere`,
   `exists_multiplicative_not_compOp_hInfty`), unitality (`map_one_of_multiplicative_hInfty`),
   closed-disc symbol bound (`apply_coord_mem_closedBall_of_multiplicative_hInfty`), and recovery
   of $T = C_\varphi$ when $\varphi(\mathbb{D}) \subseteq \mathbb{D}$
   (`eq_hInftyCompOp_of_multiplicative`).
2. **The disc algebra $A(\mathbb{D})$**: self-map composition operators `diskAlgebraSelfMapCompOp`
   and the complete dichotomy between composition operators and unimodular boundary evaluations for
   nonzero multiplicative operators (`multiplicative_diskAlgebra_dichotomy`).
3. **Logarithmic Hardy membership and Taylor norm convergence**: `diskLogOneSub`, its membership in
   $H^p(\mathbb{D})$ for all $0 < p < \infty$ (`satisfiesHardyBound_diskLogOneSub`,
   `memDiskHardySpace_diskLogOneSub`), and norm convergence of its Taylor polynomials
   `hardyLogTaylorPoly` to `hardyLogOneSub` in `Complex.DiskHardySpace p` ($1 \le p < \infty$) via
   Abel summation by parts (`tendsto_hardyLogTaylorPoly`).
4. **Almost multiplicative operators, multipliers, and algebraic consistency on $H^p(\mathbb{D})$**:
   polynomial norm density (`denseRange_ofPolynomialHardy`), bounded polynomial multipliers
   (`exists_mul_polynomial_hardy`, `polynomialMulOpHardy`), characterization of nonzero almost
   multiplicative operators as composition operators
   (`isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace`,
   `isAlmostMultiplicative_iff_exists_compOp_diskHardySpace`), and algebraic consistency
   (`isAlgebraicallyConsistent_diskHardySpace`).

## Main declarations

* `Papers.arxiv_2512_05798.hInftyCompOp`,
  `Papers.arxiv_2512_05798.exists_multiplicative_not_compOp_hInfty`,
  `Papers.arxiv_2512_05798.eq_hInftyCompOp_of_multiplicative`
* `Papers.arxiv_2512_05798.diskAlgebraSelfMapCompOp`,
  `Papers.arxiv_2512_05798.multiplicative_diskAlgebra_dichotomy`
* `Papers.arxiv_2512_05798.diskLogOneSub`,
  `Papers.arxiv_2512_05798.memDiskHardySpace_diskLogOneSub`,
  `Papers.arxiv_2512_05798.hardyLogOneSub`, `Papers.arxiv_2512_05798.hardyLogTaylorPoly`,
  `Papers.arxiv_2512_05798.tendsto_hardyLogTaylorPoly`
* `Papers.arxiv_2512_05798.ofPolynomialHardy`, `Papers.arxiv_2512_05798.polynomialMulOpHardy`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_exists_compOp_diskHardySpace`,
  `Papers.arxiv_2512_05798.isAlgebraicallyConsistent_diskHardySpace`

## Source correspondence

In `Multiplicative_operators_5-12-2025.tex`:
* `\label{Hinfnotcompmult}` (lines 257–281): `hInftyCompOp`,
  `not_isUnit_hInftyCoord_sub_of_mem_sphere`,
  `exists_multiplicative_not_compOp_hInfty_of_mem_sphere`,
  `exists_multiplicative_not_compOp_hInfty`, `map_one_of_multiplicative_hInfty`,
  `norm_apply_coord_le_one_of_multiplicative_hInfty`, `eq_hInftyCompOp_of_multiplicative`.
* `\label{multHinfty}` (lines 286–317): `diskAlgebraSelfMapCompOp`,
  `apply_diskCoord_mem_closedBall`, `eq_compOp_of_multiplicative_diskAlgebra`,
  `eq_eval_const_of_multiplicative_diskAlgebra`, `multiplicative_diskAlgebra_dichotomy`.
* `\label{Log1_zc}` (lines 330–348): `diskLogOneSub`, `satisfiesHardyBound_diskLogOneSub`,
  `memDiskHardySpace_diskLogOneSub`, `hardyLogOneSub`, `hardyLogTaylorPoly`,
  `tendsto_hardyLogTaylorPoly`.
* Section 2 Hardy theorem (lines 350–404) and `\label{fnspalgcon}` (lines 784–800):
  `ofPolynomialHardy`, `denseRange_ofPolynomialHardy`, `exists_mul_polynomial_hardy`,
  `polynomialMulOpHardy`, `isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace`,
  `isAlmostMultiplicative_iff_exists_compOp_diskHardySpace`,
  `isAlgebraicallyConsistent_diskHardySpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_05798

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

/-! ### Auxiliary Maximum-Modulus, Idempotent, and Power-Bound Lemmas -/

section Helpers

private lemma le_one_of_forall_pow_le {r B : ℝ} (hpow : ∀ n : ℕ, r ^ n ≤ B) : r ≤ 1 := by
  by_contra! hgt
  obtain ⟨n, hn⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) (B + 1)).exists
  linarith [hpow n]

private lemma eq_zero_or_eq_one_on_ball_of_idem {u : ℂ → ℂ}
    (hu : ContinuousOn u (ball (0 : ℂ) 1))
    (hidem : ∀ z ∈ ball (0 : ℂ) 1, u z * (1 - u z) = 0) :
    (∀ z ∈ ball (0 : ℂ) 1, u z = 0) ∨ (∀ z ∈ ball (0 : ℂ) 1, u z = 1) := by
  have hmem : u '' ball (0 : ℂ) 1 ⊆ ({0} : Set ℂ) ∪ {1} := by
    rintro _ ⟨w, hw, rfl⟩
    exact (mul_eq_zero.mp (hidem w hw)).imp id fun h1 ↦ (sub_eq_zero.mp h1).symm
  have hpre : IsPreconnected (u '' ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image u hu
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre {0} {1} isClosed_singleton
      isClosed_singleton hmem (by ext x; simp) with h0 | h1
  · exact Or.inl fun z hz ↦ h0 ⟨z, hz, rfl⟩
  · exact Or.inr fun z hz ↦ h1 ⟨z, hz, rfl⟩

private lemma mapsTo_ball_or_eq_const_mem_sphere {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) :
    MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∨
      ∃ c ∈ sphere (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, ψ z = c := by
  by_cases hall : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ < 1
  · exact Or.inl fun z hz ↦ mem_ball_zero_iff.mpr (hall z hz)
  · push Not at hall
    rcases hall with ⟨v, hv, hv_ge⟩
    have hv_norm : ‖ψ v‖ = 1 := le_antisymm (hle v hv) hv_ge
    have hmax : IsMaxOn (norm ∘ ψ) (ball (0 : ℂ) 1) v := fun w hw ↦ by
      change ‖ψ w‖ ≤ ‖ψ v‖; rw [hv_norm]; exact hle w hw
    have heq := Complex.eq_const_of_exists_max hψ hv hmax
    exact Or.inr ⟨ψ v, mem_sphere_zero_iff_norm.mpr hv_norm, fun z hz ↦ heq hz⟩

end Helpers

/-! ### Section 1: Bounded Analytic Algebra $H^\infty(\mathbb{D})$ -/

section HInftyAlgebra

private lemma isBoundedHolomorphicOn_comp_selfMap {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ Complex.bcfZeroExtend f.1 (φ z)) :=
  Complex.isBoundedHolomorphicOn_iff.mpr
    ⟨(Complex.mem_HInftyBanachAlg_iff.mp f.2).comp hφ.differentiableOn hφ.mapsTo,
      ‖f‖, norm_nonneg f, fun z _ ↦ Complex.norm_bcfZeroExtend_le_norm f (φ z)⟩

/-- The bounded composition operator $C_\varphi : H^\infty(\mathbb{D}) \to H^\infty(\mathbb{D})$
induced by an analytic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def hInftyCompOp {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
      Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.toHInftyBanachAlg (isBoundedHolomorphicOn_comp_selfMap hφ f)
      map_add' := fun _ _ ↦ by
        apply Subtype.ext; ext z
        simp [Complex.coe_toHInftyBanachAlg_apply,
          Complex.bcfZeroExtend_of_mem _ (hφ.apply_mem z.2)]
      map_smul' := fun _ _ ↦ by
        apply Subtype.ext; ext z
        simp [Complex.coe_toHInftyBanachAlg_apply,
          Complex.bcfZeroExtend_of_mem _ (hφ.apply_mem z.2)] }
    1 (fun f ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_
      change ‖(Complex.toHInftyBanachAlg (isBoundedHolomorphicOn_comp_selfMap hφ f)).1 z‖ ≤ ‖f‖
      rw [Complex.coe_toHInftyBanachAlg_apply,
        Complex.bcfZeroExtend_of_mem f.1 (hφ.apply_mem z.2)]
      exact BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨φ z.1, hφ.apply_mem z.2⟩)

/-- Definitional expansion of `hInftyCompOp` via `Complex.toHInftyBanachAlg`. -/
theorem hInftyCompOp_def {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyCompOp hφ f =
      Complex.toHInftyBanachAlg
        (Complex.isBoundedHolomorphicOn_iff.mpr
          ⟨(Complex.mem_HInftyBanachAlg_iff.mp f.2).comp hφ.differentiableOn hφ.mapsTo,
            ‖f‖, norm_nonneg f, fun z _ ↦ Complex.norm_bcfZeroExtend_le_norm f (φ z)⟩) := by rfl

@[simp, grind =]
theorem coe_hInftyCompOp_apply {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1) :
    (hInftyCompOp hφ f).1 z = f.1 ⟨φ z.1, hφ.apply_mem z.2⟩ := by
  change (Complex.toHInftyBanachAlg (isBoundedHolomorphicOn_comp_selfMap hφ f)).1 z = _
  rw [Complex.coe_toHInftyBanachAlg_apply, Complex.bcfZeroExtend_of_mem f.1 (hφ.apply_mem z.2)]

/-- Every composition operator `hInftyCompOp hφ` on $H^\infty(\mathbb{D})$ is multiplicative. -/
theorem hInftyCompOp_map_mul {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyCompOp hφ (f * g) = hInftyCompOp hφ f * hInftyCompOp hφ g := by
  apply Subtype.ext; ext z
  change (hInftyCompOp hφ (f * g)).1 z = (hInftyCompOp hφ f).1 z * (hInftyCompOp hφ g).1 z
  simp only [coe_hInftyCompOp_apply]; rfl

/-- Every composition operator `hInftyCompOp hφ` on $H^\infty(\mathbb{D})$ fixes `1`. -/
@[simp]
theorem hInftyCompOp_map_one {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    hInftyCompOp hφ 1 = 1 := by
  apply Subtype.ext; ext z; change (hInftyCompOp hφ 1).1 z = 1
  simp only [coe_hInftyCompOp_apply]; rfl

/-- Every composition operator `hInftyCompOp hφ` on $H^\infty(\mathbb{D})$ is contractive. -/
theorem norm_hInftyCompOp_le {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    ‖hInftyCompOp hφ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For every unimodular constant `w ∈ Metric.sphere (0 : ℂ) 1`, the element `z - w` is not
invertible in `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
theorem not_isUnit_hInftyCoord_sub_of_mem_sphere {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ¬ IsUnit (Complex.hInftyCoord -
      algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) w) := by
  intro hunit
  obtain ⟨δ, hδ, hlow⟩ :=
    (Complex.isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound _).mp hunit
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  let r : ℝ := max 0 (1 - δ / 2)
  have hr0 : 0 ≤ r := le_max_left 0 _
  have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
  have hrz_mem : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hw1, mul_one]
    exact hr1
  have hle := hlow ⟨(r : ℂ) * w, hrz_mem⟩
  have heval : (Complex.hInftyCoord -
      algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) w).1 ⟨(r : ℂ) * w, hrz_mem⟩ =
      ((r - 1 : ℝ) : ℂ) * w := by
    change Complex.hInftyCoord.1 ⟨(r : ℂ) * w, hrz_mem⟩ -
      (algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) w).1 ⟨(r : ℂ) * w, hrz_mem⟩ = _
    simp only [Complex.coe_hInftyCoord_apply, Algebra.algebraMap_eq_smul_one]
    change (r : ℂ) * w - w * 1 = ((r - 1 : ℝ) : ℂ) * w; push_cast; ring
  rw [heval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1), hw1,
    mul_one] at hle
  linarith [le_max_right (0 : ℝ) (1 - δ / 2)]

/-- For every unimodular constant `w ∈ Metric.sphere (0 : ℂ) 1`, there exists a nonzero continuous
linear multiplicative operator `T` on `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` mapping
`Complex.hInftyCoord` to the constant `w` that is not a composition operator. -/
theorem exists_multiplicative_not_compOp_hInfty_of_mem_sphere {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ∃ T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
        Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      T ≠ 0 ∧ (∀ f g, T (f * g) = T f * T g) ∧
      T Complex.hInftyCoord = algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) w ∧
      (¬ ∃ (φ : ℂ → ℂ) (hφ : IsAnalyticSelfMap φ), T = hInftyCompOp hφ) ∧
      (¬ ∃ (φ : ℂ → ℂ) (hφ : IsAnalyticSelfMap φ),
        ∀ (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1),
          (T f).1 z = f.1 ⟨φ z.1, hφ.apply_mem z.2⟩) := by
  let A := Complex.HInftyBanachAlg (ball (0 : ℂ) 1)
  let x : A := Complex.hInftyCoord - algebraMap ℂ A w
  have htop : Ideal.span ({x} : Set A) ≠ ⊤ :=
    Ideal.span_singleton_eq_top.not.mpr (not_isUnit_hInftyCoord_sub_of_mem_sphere hw)
  obtain ⟨M, hM_max, hsub⟩ := (Ideal.span ({x} : Set A)).exists_le_maximal htop
  let _ : M.IsMaximal := hM_max
  let χ_alg : A →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom M.toCharacterSpace
  let T : A →L[ℂ] A := ContinuousLinearMap.smulRight χ_alg.toContinuousLinearMap (1 : A)
  have hT_eq : ∀ f : A, T f = algebraMap ℂ A (χ_alg f) := fun f ↦ by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  have hχ_coord : χ_alg Complex.hInftyCoord = w := by
    have hχx : χ_alg x = 0 :=
      M.toCharacterSpace_apply_eq_zero_of_mem (hsub (Ideal.subset_span rfl))
    exact sub_eq_zero.mp (by simpa [x, map_sub, AlgHom.commutes] using hχx)
  have hT0 : T ≠ 0 := fun h0 ↦ by
    have h1 : T 1 = 0 := by rw [h0]; rfl
    rw [hT_eq 1, map_one, map_one] at h1
    exact one_ne_zero (congrArg (fun u : A ↦ u.1 ⟨0, mem_ball_self zero_lt_one⟩) h1)
  have hTm : ∀ f g : A, T (f * g) = T f * T g := fun f g ↦ by
    rw [hT_eq, hT_eq, hT_eq, map_mul, map_mul]
  have hT_coord : T Complex.hInftyCoord = algebraMap ℂ A w := by rw [hT_eq, hχ_coord]
  have hnot_pt : ¬ ∃ (φ : ℂ → ℂ) (hφ : IsAnalyticSelfMap φ),
      ∀ (f : A) (z : ball (0 : ℂ) 1), (T f).1 z = f.1 ⟨φ z.1, hφ.apply_mem z.2⟩ := by
    rintro ⟨φ, hφ, hpt⟩
    let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    have heq := hpt Complex.hInftyCoord z0
    rw [hT_coord, Complex.coe_hInftyCoord_apply] at heq
    have hw_eq : w = φ 0 := by simpa [Algebra.algebraMap_eq_smul_one, z0] using heq
    linarith [mem_ball_zero_iff.mp (hw_eq ▸ hφ.apply_mem z0.2), mem_sphere_zero_iff_norm.mp hw]
  refine ⟨T, hT0, hTm, hT_coord, ?_, hnot_pt⟩
  rintro ⟨φ, hφ, hTeq⟩
  exact hnot_pt ⟨φ, hφ, fun f z ↦ by rw [hTeq, coe_hInftyCompOp_apply]⟩

/-- There exist nonzero continuous linear multiplicative operators on
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` that are not composition operators. -/
theorem exists_multiplicative_not_compOp_hInfty :
    ∃ T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
        Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      T ≠ 0 ∧ (∀ f g, T (f * g) = T f * T g) ∧
      ¬ ∃ (φ : ℂ → ℂ) (hφ : IsAnalyticSelfMap φ), T = hInftyCompOp hφ := by
  obtain ⟨T, hT0, hTm, -, hnot, -⟩ :=
    exists_multiplicative_not_compOp_hInfty_of_mem_sphere (w := 1) (by simp)
  exact ⟨T, hT0, hTm, hnot⟩

/-- Any nonzero continuous linear multiplicative operator on
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` maps `1` to `1`. -/
theorem map_one_of_multiplicative_hInfty
    {T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
      Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) : T 1 = 1 := by
  let e := T 1
  have hidem : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.bcfZeroExtend e.1 z * (1 - Complex.bcfZeroExtend e.1 z) = 0 := fun z hz ↦ by
    rw [Complex.bcfZeroExtend_of_mem e.1 hz]
    have hsq : e.1 ⟨z, hz⟩ = e.1 ⟨z, hz⟩ * e.1 ⟨z, hz⟩ := by
      simpa [e] using congrArg
        (fun u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨z, hz⟩) (hTm 1 1)
    linear_combination hsq
  rcases eq_zero_or_eq_one_on_ball_of_idem
      (Complex.mem_HInftyBanachAlg_iff.mp e.2).continuousOn hidem with h0 | h1
  · exfalso
    have he0 : e = 0 := by
      apply Subtype.ext; ext z; simpa [Complex.bcfZeroExtend_of_mem e.1 z.2] using h0 z.1 z.2
    apply hT0; ext f
    have hmul : T f = T f * e := by simpa [e] using hTm f 1
    rw [he0, mul_zero] at hmul; simp [hmul]
  · apply Subtype.ext; ext z; simpa [Complex.bcfZeroExtend_of_mem e.1 z.2] using h1 z.1 z.2

private lemma map_pow_of_multiplicative_hInfty
    {T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
      Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g)
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : ∀ n : ℕ, T (f ^ n) = (T f) ^ n
  | 0 => by simpa using map_one_of_multiplicative_hInfty hT0 hTm
  | n + 1 => by rw [pow_succ, hTm, map_pow_of_multiplicative_hInfty hT0 hTm f n, pow_succ]

/-- For any nonzero continuous linear multiplicative operator `T` on
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, `‖(T Complex.hInftyCoord).1 z‖ ≤ 1` for every
`z : Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_coord_le_one_of_multiplicative_hInfty
    {T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
      Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) (z : ball (0 : ℂ) 1) :
    ‖(T Complex.hInftyCoord).1 z‖ ≤ 1 := by
  refine le_one_of_forall_pow_le (B := ‖T‖) fun n ↦ ?_
  have hzn : ‖Complex.hInftyCoord ^ n‖ ≤ 1 := by
    rcases n with _ | k
    · rw [pow_zero, Complex.norm_one_hInftyBanachAlg_ball]
    · exact (norm_pow_le' Complex.hInftyCoord (Nat.succ_pos k)).trans_eq
        (by rw [Complex.norm_hInftyCoord, one_pow])
  have hp_ev : ((T Complex.hInftyCoord) ^ n).1 z = ((T Complex.hInftyCoord).1 z) ^ n :=
    map_pow (WeakDual.CharacterSpace.toAlgHom (Complex.evalCharacter z)) (T Complex.hInftyCoord) n
  calc ‖(T Complex.hInftyCoord).1 z‖ ^ n
      = ‖((T Complex.hInftyCoord) ^ n).1 z‖ := by rw [hp_ev, norm_pow]
    _ ≤ ‖(T Complex.hInftyCoord) ^ n‖ := BoundedContinuousFunction.norm_coe_le_norm _ z
    _ = ‖T (Complex.hInftyCoord ^ n)‖ := by rw [map_pow_of_multiplicative_hInfty hT0 hTm]
    _ ≤ ‖T‖ * ‖Complex.hInftyCoord ^ n‖ := T.le_opNorm _
    _ ≤ ‖T‖ := (mul_le_mul_of_nonneg_left hzn (norm_nonneg T)).trans_eq (mul_one ‖T‖)

/-- For any nonzero continuous linear multiplicative operator `T` on
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, `T Complex.hInftyCoord` maps
`Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`. -/
theorem apply_coord_mem_closedBall_of_multiplicative_hInfty
    {T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
      Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) (z : ball (0 : ℂ) 1) :
    (T Complex.hInftyCoord).1 z ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.mpr (norm_apply_coord_le_one_of_multiplicative_hInfty hT0 hTm z)

private lemma exists_sub_eq_coord_sub_mul_hInfty
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      f - algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (f.1 ⟨a, ha⟩) =
        (Complex.hInftyCoord - algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) a) * g := by
  let A := Complex.HInftyBanachAlg (ball (0 : ℂ) 1)
  let F : ℂ → ℂ := Complex.bcfZeroExtend f.1
  have hd_diff : DifferentiableOn ℂ (dslope F a) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr
      (Complex.mem_HInftyBanachAlg_iff.mp f.2)
  let r : ℝ := (1 - ‖a‖) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [mem_ball_zero_iff.mp ha]
  have hcl_sub : closedBall a r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
    have htri := norm_add_le a (z - a); rw [add_sub_cancel] at htri
    dsimp only [r] at hz; linarith [mem_ball_zero_iff.mp ha]
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn
    (hd_diff.continuousOn.mono hcl_sub)
  let M : ℝ := max (max 0 M₁) (2 * ‖f‖ / r)
  have hd_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (dslope F a) := by
    refine Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨hd_diff, M, (le_max_left 0 M₁).trans (le_max_left _ _), fun z _ ↦ ?_⟩
    by_cases hzc : z ∈ closedBall a r
    · exact (hM₁ z hzc).trans ((le_max_right 0 M₁).trans (le_max_left _ _))
    · have hdist : r < ‖z - a‖ := by rw [mem_closedBall, dist_eq_norm] at hzc; linarith
      have hne : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (hr_pos.trans hdist))
      rw [dslope_of_ne F hne, slope_def_field, norm_div]
      have hnum : ‖F z - F a‖ ≤ 2 * ‖f‖ := by
        linarith [norm_sub_le (F z) (F a), Complex.norm_bcfZeroExtend_le_norm f z,
          Complex.norm_bcfZeroExtend_le_norm f a]
      exact ((div_le_div_of_nonneg_left (by positivity) hr_pos hdist.le).trans'
        (div_le_div_of_nonneg_right hnum (hr_pos.trans hdist).le)).trans (le_max_right _ _)
  refine ⟨Complex.toHInftyBanachAlg hd_bh, ?_⟩
  apply Subtype.ext; ext z
  have hident : (z.1 - a) * dslope F a z.1 = F z.1 - F a := by
    simpa [smul_eq_mul] using sub_smul_dslope F a z.1
  change f.1 z - (algebraMap ℂ A (f.1 ⟨a, ha⟩)).1 z =
    (Complex.hInftyCoord.1 z - (algebraMap ℂ A a).1 z) * (Complex.toHInftyBanachAlg hd_bh).1 z
  simp only [Complex.coe_hInftyCoord_apply, Complex.coe_toHInftyBanachAlg_apply,
    Algebra.algebraMap_eq_smul_one]
  change f.1 z - f.1 ⟨a, ha⟩ * 1 = (z.1 - a * 1) * dslope F a z.1
  rw [mul_one, mul_one, hident]; dsimp only [F]
  rw [Complex.bcfZeroExtend_of_mem f.1 z.2, Complex.bcfZeroExtend_of_mem f.1 ha]

/-- If `T` is a nonzero continuous linear multiplicative operator on
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` such that `T Complex.hInftyCoord` maps
`Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`, then `φ := bcfZeroExtend (T hInftyCoord).1`
is an analytic self-map of `Metric.ball (0 : ℂ) 1` and `T = hInftyCompOp hφ`. -/
theorem eq_hInftyCompOp_of_multiplicative
    {T : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ]
      Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g)
    (hmaps : ∀ z : ball (0 : ℂ) 1, (T Complex.hInftyCoord).1 z ∈ ball (0 : ℂ) 1) :
    ∃ hφ : IsAnalyticSelfMap (Complex.bcfZeroExtend (T Complex.hInftyCoord).1),
      T = hInftyCompOp hφ := by
  let A := Complex.HInftyBanachAlg (ball (0 : ℂ) 1)
  have hφ : IsAnalyticSelfMap (Complex.bcfZeroExtend (T Complex.hInftyCoord).1) :=
    isAnalyticSelfMap_iff.mpr
      ⟨Complex.mem_HInftyBanachAlg_iff.mp (T Complex.hInftyCoord).2, fun z hz ↦ by
        rw [Complex.bcfZeroExtend_of_mem _ hz]; exact hmaps ⟨z, hz⟩⟩
  refine ⟨hφ, ?_⟩
  have hT1 : T 1 = 1 := map_one_of_multiplicative_hInfty hT0 hTm
  have hT_alg : ∀ c : ℂ, T (algebraMap ℂ A c) = algebraMap ℂ A c := fun c ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hT1]
  ext f : 1; apply Subtype.ext; ext w
  let a : ℂ := (T Complex.hInftyCoord).1 w
  have ha : a ∈ ball (0 : ℂ) 1 := hmaps w
  obtain ⟨g, hfg⟩ := exists_sub_eq_coord_sub_mul_hInfty f ha
  have hTfg := congrArg T hfg
  rw [map_sub, hTm, map_sub, hT_alg, hT_alg] at hTfg
  have hev := congrArg (fun u : A ↦ u.1 w) hTfg
  have hlhs : (T f - algebraMap ℂ A (f.1 ⟨a, ha⟩)).1 w = (T f).1 w - f.1 ⟨a, ha⟩ := by
    change (T f).1 w - (algebraMap ℂ A (f.1 ⟨a, ha⟩)).1 w = _
    simp [Algebra.algebraMap_eq_smul_one]
  have hrhs : ((T Complex.hInftyCoord - algebraMap ℂ A a) * T g).1 w = 0 := by
    change ((T Complex.hInftyCoord).1 w - (algebraMap ℂ A a).1 w) * (T g).1 w = 0
    simp [Algebra.algebraMap_eq_smul_one, a]
  rw [hlhs, hrhs] at hev
  rw [coe_hInftyCompOp_apply, sub_eq_zero.mp hev]
  congr 1; apply Subtype.ext
  exact (Complex.bcfZeroExtend_of_mem (T Complex.hInftyCoord).1 w.2).symm

end HInftyAlgebra

/-! ### Section 2: The Disc Algebra $A(\mathbb{D})$ -/

section DiskAlgebra

/-- Any element `φ : Complex.DiskAlgebra` mapping `Metric.ball (0 : ℂ) 1` into itself maps
`Metric.closedBall (0 : ℂ) 1` into itself. -/
theorem apply_mem_closedBall_of_mapsTo_ball_diskAlgebra (φ : Complex.DiskAlgebra)
    (hmaps : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : φ.1 z ∈ closedBall (0 : ℂ) 1 := by
  have hnorm_h : ‖Complex.diskAlgebraToHInfty φ‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦ ?_
    change ‖(Complex.diskAlgebraToHInfty φ).1 w‖ ≤ 1
    rw [Complex.coe_diskAlgebraToHInfty_apply]; exact (mem_ball_zero_iff.mp (hmaps w)).le
  have hnorm : ‖φ‖ ≤ 1 := (Complex.norm_diskAlgebraToHInfty φ).symm.trans_le hnorm_h
  exact mem_closedBall_zero_iff.mpr ((Complex.norm_diskAlgebra_apply_le φ z).trans hnorm)

/-- The bounded composition operator $C_\varphi : A(\mathbb{D}) \to A(\mathbb{D})$ on
`Complex.DiskAlgebra` induced by an element `φ : Complex.DiskAlgebra` mapping
`Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskAlgebraSelfMapCompOp (φ : Complex.DiskAlgebra)
    (hmaps : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1) :
    Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra :=
  let hcl := apply_mem_closedBall_of_mapsTo_ball_diskAlgebra φ hmaps
  let mkComp : Complex.DiskAlgebra → Complex.DiskAlgebra := fun f ↦
    ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ f.1 ⟨φ.1 z, hcl z⟩,
        f.1.continuous.comp (φ.1.continuous.subtype_mk hcl)⟩, by
      rw [Complex.mem_diskAlgebra_iff]
      have hdiff_comp : DifferentiableOn ℂ
          (fun z : ℂ ↦ Complex.diskZeroExtend f.1 (Complex.diskZeroExtend φ.1 z))
          (ball (0 : ℂ) 1) :=
        (Complex.mem_diskAlgebra_iff.mp f.2).comp (Complex.mem_diskAlgebra_iff.mp φ.2)
          fun z hz ↦ by
            rw [Complex.diskZeroExtend_of_mem φ.1 (ball_subset_closedBall hz)]
            exact hmaps ⟨z, hz⟩
      refine hdiff_comp.congr fun z hz ↦ ?_
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      rw [Complex.diskZeroExtend_of_mem _ hzc, Complex.diskZeroExtend_of_mem φ.1 hzc,
        Complex.diskZeroExtend_of_mem f.1 (hcl ⟨z, hzc⟩)]
      rfl⟩
  LinearMap.mkContinuous
    { toFun := mkComp
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext z; rfl
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext z; rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦
        Complex.norm_diskAlgebra_apply_le f ⟨φ.1 z, hcl z⟩)

/-- Underlying evaluation formula for `diskAlgebraSelfMapCompOp`. -/
theorem diskAlgebraSelfMapCompOp_def (φ : Complex.DiskAlgebra)
    (hmaps : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskAlgebra) :
    ((diskAlgebraSelfMapCompOp φ hmaps f).1 : closedBall (0 : ℂ) 1 → ℂ) =
      fun z ↦ f.1 ⟨φ.1 z, apply_mem_closedBall_of_mapsTo_ball_diskAlgebra φ hmaps z⟩ := by rfl

@[simp, grind =]
theorem coe_diskAlgebraSelfMapCompOp_apply (φ : Complex.DiskAlgebra)
    (hmaps : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskAlgebra) (z : closedBall (0 : ℂ) 1) :
    (diskAlgebraSelfMapCompOp φ hmaps f).1 z =
      f.1 ⟨φ.1 z, apply_mem_closedBall_of_mapsTo_ball_diskAlgebra φ hmaps z⟩ := by rfl

/-- `diskAlgebraSelfMapCompOp φ hmaps` is multiplicative on `Complex.DiskAlgebra`. -/
theorem diskAlgebraSelfMapCompOp_map_mul (φ : Complex.DiskAlgebra)
    (hmaps : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1)
    (f g : Complex.DiskAlgebra) :
    diskAlgebraSelfMapCompOp φ hmaps (f * g) =
      diskAlgebraSelfMapCompOp φ hmaps f * diskAlgebraSelfMapCompOp φ hmaps g := by
  apply Subtype.ext; ext z; rfl

/-- Any nonzero continuous linear multiplicative operator on `Complex.DiskAlgebra` maps `1` to `1`.
-/
theorem map_one_of_multiplicative_diskAlgebra
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) : T 1 = 1 := by
  let e := T 1
  have hidem : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.diskZeroExtend e.1 z * (1 - Complex.diskZeroExtend e.1 z) = 0 := fun z hz ↦ by
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [Complex.diskZeroExtend_of_mem e.1 hzc]
    have hsq : e.1 ⟨z, hzc⟩ = e.1 ⟨z, hzc⟩ * e.1 ⟨z, hzc⟩ := by
      simpa [e] using congrArg (fun u : Complex.DiskAlgebra ↦ u.1 ⟨z, hzc⟩) (hTm 1 1)
    linear_combination hsq
  rcases eq_zero_or_eq_one_on_ball_of_idem
      (Complex.mem_diskAlgebra_iff.mp e.2).continuousOn hidem with h0 | h1
  · exfalso
    have he0 : e = 0 := Complex.eq_of_eqOn_ball_diskAlgebra fun z ↦ by
      simpa [Complex.diskZeroExtend_of_mem e.1 (ball_subset_closedBall z.2)] using h0 z.1 z.2
    apply hT0; ext f
    have hmul : T f = T f * e := by simpa [e] using hTm f 1
    rw [he0, mul_zero] at hmul; simp [hmul]
  · exact Complex.eq_of_eqOn_ball_diskAlgebra fun z ↦ by
      simpa [Complex.diskZeroExtend_of_mem e.1 (ball_subset_closedBall z.2)] using h1 z.1 z.2

private noncomputable def toAlgHomOfMultiplicativeDiskAlgebra
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) :
    Complex.DiskAlgebra →ₐ[ℂ] Complex.DiskAlgebra where
  toFun := T
  map_one' := map_one_of_multiplicative_diskAlgebra hT0 hTm
  map_mul' := hTm
  map_zero' := map_zero T
  map_add' := map_add T
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_of_multiplicative_diskAlgebra hT0 hTm]

private lemma apply_polynomialToDiskAlgebra_of_multiplicative
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g)
    (P : Polynomial ℂ) (z : closedBall (0 : ℂ) 1) :
    (T (Complex.polynomialToDiskAlgebra P)).1 z = P.eval ((T Complex.diskCoord).1 z) := by
  let T_alg := toAlgHomOfMultiplicativeDiskAlgebra hT0 hTm
  let ev : Complex.DiskAlgebra →ₐ[ℂ] ℂ :=
    WeakDual.CharacterSpace.toAlgHom (Complex.diskAlgebraEvalCharacter z)
  change ev (T_alg (Complex.polynomialToDiskAlgebra P)) = P.eval (ev (T_alg Complex.diskCoord))
  rw [Complex.polynomialToDiskAlgebra_def, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply]
  simp [Polynomial.aeval_def]

/-- For any nonzero continuous linear multiplicative operator `T` on `Complex.DiskAlgebra`,
`T Complex.diskCoord` maps `Metric.closedBall (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`. -/
theorem apply_diskCoord_mem_closedBall
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) (z : closedBall (0 : ℂ) 1) :
    (T Complex.diskCoord).1 z ∈ closedBall (0 : ℂ) 1 := by
  let T_alg := toAlgHomOfMultiplicativeDiskAlgebra hT0 hTm
  rw [mem_closedBall_zero_iff]
  refine le_one_of_forall_pow_le (B := ‖T‖) fun n ↦ ?_
  have hzn : ‖Complex.diskCoord ^ n‖ ≤ 1 := by
    rcases n with _ | k
    · rw [pow_zero, Complex.norm_one_diskAlgebra]
    · exact (norm_pow_le' Complex.diskCoord (Nat.succ_pos k)).trans_eq
        (by rw [Complex.norm_diskCoord, one_pow])
  have hp_ev : ((T Complex.diskCoord) ^ n).1 z = ((T Complex.diskCoord).1 z) ^ n :=
    map_pow (WeakDual.CharacterSpace.toAlgHom (Complex.diskAlgebraEvalCharacter z))
      (T Complex.diskCoord) n
  calc ‖(T Complex.diskCoord).1 z‖ ^ n
      = ‖((T Complex.diskCoord) ^ n).1 z‖ := by rw [hp_ev, norm_pow]
    _ ≤ ‖(T Complex.diskCoord) ^ n‖ := Complex.norm_diskAlgebra_apply_le _ z
    _ = ‖T (Complex.diskCoord ^ n)‖ := congrArg norm (map_pow T_alg Complex.diskCoord n).symm
    _ ≤ ‖T‖ * ‖Complex.diskCoord ^ n‖ := T.le_opNorm _
    _ ≤ ‖T‖ := (mul_le_mul_of_nonneg_left hzn (norm_nonneg T)).trans_eq (mul_one ‖T‖)

/-- If `T` is a nonzero continuous linear multiplicative operator on `Complex.DiskAlgebra` and
`φ := T Complex.diskCoord` maps `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`, then
`T = diskAlgebraSelfMapCompOp φ hmaps`. -/
theorem eq_compOp_of_multiplicative_diskAlgebra
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g)
    (hmaps : ∀ z : ball (0 : ℂ) 1,
      (T Complex.diskCoord).1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1) :
    T = diskAlgebraSelfMapCompOp (T Complex.diskCoord) hmaps := by
  let Cφ := diskAlgebraSelfMapCompOp (T Complex.diskCoord) hmaps
  have heq_fun : (T : Complex.DiskAlgebra → Complex.DiskAlgebra) = Cφ := by
    refine Complex.denseRange_polynomialToDiskAlgebra.equalizer T.continuous Cφ.continuous ?_
    ext P : 1; apply Subtype.ext; ext z
    change (T (Complex.polynomialToDiskAlgebra P)).1 z =
      (Cφ (Complex.polynomialToDiskAlgebra P)).1 z
    rw [apply_polynomialToDiskAlgebra_of_multiplicative hT0 hTm P z,
      coe_diskAlgebraSelfMapCompOp_apply, Complex.coe_polynomialToDiskAlgebra_apply]
  ext f : 1; exact congrFun heq_fun f

/-- If `T` is a nonzero continuous linear multiplicative operator on `Complex.DiskAlgebra` and
`T Complex.diskCoord` equals a unimodular constant `c ∈ Metric.sphere (0 : ℂ) 1` on
`Metric.ball (0 : ℂ) 1`, then `T f` is the constant function `f(c)` for every
`f : Complex.DiskAlgebra`. -/
theorem eq_eval_const_of_multiplicative_diskAlgebra
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) {c : ℂ} (hc : c ∈ sphere (0 : ℂ) 1)
    (hconst : ∀ z : ball (0 : ℂ) 1,
      (T Complex.diskCoord).1 ⟨z.1, ball_subset_closedBall z.2⟩ = c)
    (f : Complex.DiskAlgebra) :
    T f = algebraMap ℂ Complex.DiskAlgebra (f.1 ⟨c, sphere_subset_closedBall hc⟩) := by
  let zc : closedBall (0 : ℂ) 1 := ⟨c, sphere_subset_closedBall hc⟩
  have hφ_eq : T Complex.diskCoord = algebraMap ℂ Complex.DiskAlgebra c :=
    Complex.eq_of_eqOn_ball_diskAlgebra fun z ↦ by
      rw [hconst z]; simp [Algebra.algebraMap_eq_smul_one]
  let ev_clm : Complex.DiskAlgebra →L[ℂ] ℂ :=
    (WeakDual.CharacterSpace.toAlgHom (Complex.diskAlgebraEvalCharacter zc)).toContinuousLinearMap
  let E : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra :=
    ContinuousLinearMap.smulRight ev_clm (1 : Complex.DiskAlgebra)
  have hE_apply : ∀ g : Complex.DiskAlgebra, E g = algebraMap ℂ Complex.DiskAlgebra (g.1 zc) :=
    fun g ↦ by rw [Algebra.algebraMap_eq_smul_one]; rfl
  have heq_fun : (T : Complex.DiskAlgebra → Complex.DiskAlgebra) = E := by
    refine Complex.denseRange_polynomialToDiskAlgebra.equalizer T.continuous E.continuous ?_
    ext P : 1; apply Subtype.ext; ext z
    change (T (Complex.polynomialToDiskAlgebra P)).1 z =
      (E (Complex.polynomialToDiskAlgebra P)).1 z
    rw [apply_polynomialToDiskAlgebra_of_multiplicative hT0 hTm P z, hφ_eq,
      hE_apply, Complex.coe_polynomialToDiskAlgebra_apply]
    simp [Algebra.algebraMap_eq_smul_one, zc]
  exact (congrFun heq_fun f).trans (hE_apply f)

/-- Complete classification of nonzero continuous linear multiplicative operators `T` on
`Complex.DiskAlgebra`: with `φ := T Complex.diskCoord`, either `φ` maps `Metric.ball (0 : ℂ) 1`
into itself and `T = diskAlgebraSelfMapCompOp φ hmaps`, or `φ` is a unimodular constant
`c ∈ Metric.sphere (0 : ℂ) 1` and `T f = algebraMap ℂ _ (f(c))` for all `f : Complex.DiskAlgebra`.
-/
theorem multiplicative_diskAlgebra_dichotomy
    {T : Complex.DiskAlgebra →L[ℂ] Complex.DiskAlgebra}
    (hT0 : T ≠ 0) (hTm : ∀ f g, T (f * g) = T f * T g) :
    (∃ hmaps : ∀ z : ball (0 : ℂ) 1,
        (T Complex.diskCoord).1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1,
      T = diskAlgebraSelfMapCompOp (T Complex.diskCoord) hmaps) ∨
    ∃ c : ℂ, ∃ hc : c ∈ sphere (0 : ℂ) 1,
      (∀ z : ball (0 : ℂ) 1,
        (T Complex.diskCoord).1 ⟨z.1, ball_subset_closedBall z.2⟩ = c) ∧
      ∀ f : Complex.DiskAlgebra,
        T f = algebraMap ℂ Complex.DiskAlgebra (f.1 ⟨c, sphere_subset_closedBall hc⟩) := by
  let φ := T Complex.diskCoord
  have hdiff : DifferentiableOn ℂ (Complex.diskZeroExtend φ.1) (ball (0 : ℂ) 1) :=
    Complex.mem_diskAlgebra_iff.mp φ.2
  have hle : ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.diskZeroExtend φ.1 z‖ ≤ 1 := fun z hz ↦ by
    rw [Complex.diskZeroExtend_of_mem φ.1 (ball_subset_closedBall hz)]
    exact mem_closedBall_zero_iff.mp
      (apply_diskCoord_mem_closedBall hT0 hTm ⟨z, ball_subset_closedBall hz⟩)
  rcases mapsTo_ball_or_eq_const_mem_sphere hdiff hle with hmaps_ext | ⟨c, hc, hconst_ext⟩
  · have hmaps : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ ∈ ball (0 : ℂ) 1 :=
      fun z ↦ by
        simpa [Complex.diskZeroExtend_of_mem φ.1 (ball_subset_closedBall z.2)] using hmaps_ext z.2
    exact Or.inl ⟨hmaps, eq_compOp_of_multiplicative_diskAlgebra hT0 hTm hmaps⟩
  · have hconst : ∀ z : ball (0 : ℂ) 1, φ.1 ⟨z.1, ball_subset_closedBall z.2⟩ = c := fun z ↦ by
      simpa [Complex.diskZeroExtend_of_mem φ.1 (ball_subset_closedBall z.2)] using
        hconst_ext z.1 z.2
    exact Or.inr ⟨c, hc, hconst, eq_eval_const_of_multiplicative_diskAlgebra hT0 hTm hc hconst⟩

end DiskAlgebra

/-! ### Section 3: Logarithmic Singularity and Taylor Norm Convergence in $H^p(\mathbb{D})$ -/

section LogarithmicHardy

/-- The analytic logarithmic function $z \mapsto \log \frac{1}{1 - c z}$ on the unit disc. -/
noncomputable def diskLogOneSub (c : ℂ) (z : ℂ) : ℂ := Complex.log (1 / (1 - c * z))

/-- Definitional formula for `diskLogOneSub`. -/
theorem diskLogOneSub_def (c z : ℂ) : diskLogOneSub c z = Complex.log (1 / (1 - c * z)) := by rfl

@[simp, grind =]
theorem diskLogOneSub_apply (c z : ℂ) : diskLogOneSub c z = Complex.log (1 / (1 - c * z)) := by rfl

private lemma one_sub_mul_mem_slitPlane {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - c * z ∈ Complex.slitPlane := by
  have hlt : ‖-(c * z)‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hc) (mem_ball_zero_iff.mp hz)
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hlt

private lemma diskLogOneSub_eq_neg_log {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskLogOneSub c z = -Complex.log (1 - c * z) := by
  rw [diskLogOneSub_def, one_div]
  exact Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (one_sub_mul_mem_slitPlane hc hz))

/-- For `‖c‖ ≤ 1`, `diskLogOneSub c` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_diskLogOneSub {c : ℂ} (hc : ‖c‖ ≤ 1) :
    DifferentiableOn ℂ (diskLogOneSub c) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.congr (f := fun z : ℂ ↦ -Complex.log (1 - c * z)) ?_
    fun z hz ↦ diskLogOneSub_eq_neg_log hc hz
  intro z hz
  exact (((Complex.differentiableAt_log (one_sub_mul_mem_slitPlane hc hz)).comp z
    ((differentiableAt_const 1).sub
      ((differentiableAt_const c).mul differentiableAt_id))).neg).differentiableWithinAt

/-- Power-series expansion $\sum_{k=0}^\infty \frac{(c z)^k}{k} = \log\frac{1}{1 - c z}$ (with
the `k = 0` term equal to `0`) for `‖c‖ ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylor_diskLogOneSub {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (c * z) ^ k / (k : ℂ)) (diskLogOneSub c z) := by
  have hlt : ‖c * z‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hc) (mem_ball_zero_iff.mp hz)
  rw [diskLogOneSub_eq_neg_log hc hz]
  exact Complex.hasSum_taylorSeries_neg_log hlt

private lemma partialSum_taylor_tendsto {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w ^ k / (k : ℂ)) atTop (𝓝 (diskLogOneSub 1 w)) := by
  have hhas : HasSum (fun k : ℕ ↦ w ^ k / (k : ℂ)) (diskLogOneSub 1 w) := by
    simpa using hasSum_taylor_diskLogOneSub (c := 1) (by simp) hw
  refine (hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  dsimp only [Function.comp_apply]; rw [hrange, Finset.sum_insert (by simp)]; simp

private lemma norm_geom_sum_Ico_le {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hw_ne : w ≠ 1) (m d : ℕ) :
    ‖∑ k ∈ Finset.Ico m (m + d), w ^ k‖ ≤ 2 / ‖1 - w‖ := by
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne.symm)
  have hgeom : (1 - w) * ∑ k ∈ Finset.Ico m (m + d), w ^ k = w ^ m - w ^ (m + d) := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add, ih, pow_succ]; ring
  have hprod : ‖(1 - w) * ∑ k ∈ Finset.Ico m (m + d), w ^ k‖ ≤ 2 := by
    rw [hgeom]; refine (norm_sub_le _ _).trans ?_; rw [norm_pow, norm_pow]
    exact (add_le_add (pow_le_one₀ (norm_nonneg w) hw1)
      (pow_le_one₀ (norm_nonneg w) hw1)).trans_eq (by norm_num)
  rw [norm_mul] at hprod; rwa [le_div_iff₀' h1w_pos]

private lemma abel_sum_identity (w : ℂ) (m : ℕ) :
    ∀ d : ℕ,
      (∑ j ∈ Finset.range d, w ^ (m + j) / ((m + j : ℕ) : ℂ)) =
        (∑ k ∈ Finset.Ico m (m + d), w ^ k) / ((m + d : ℕ) : ℂ) +
          ∑ j ∈ Finset.range d,
            (∑ k ∈ Finset.Ico m (m + (j + 1)), w ^ k) *
              (1 / ((m + j : ℕ) : ℂ) - 1 / ((m + j + 1 : ℕ) : ℂ))
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, abel_sum_identity w m d, Finset.sum_range_succ,
      show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    push_cast; ring

private lemma telescope_inv_range (m : ℕ) :
    ∀ d : ℕ,
      1 / ((m + d : ℕ) : ℝ) +
        ∑ j ∈ Finset.range d, (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) = 1 / (m : ℝ)
  | 0 => by simp
  | d + 1 => by rw [Finset.sum_range_succ, ← telescope_inv_range m d]; push_cast; ring

private lemma norm_sum_Icc_pow_div_le {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hw_ne : w ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc m n, w ^ k / (k : ℂ)‖ ≤ 2 / ((m : ℝ) * ‖1 - w‖) := by
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne.symm)
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  by_cases hmn : m ≤ n
  · let d : ℕ := n + 1 - m
    have hIcc : Finset.Icc m n = Finset.Ico m (n + 1) := by ext k; simp
    have hrew : (∑ k ∈ Finset.Icc m n, w ^ k / (k : ℂ)) =
        ∑ j ∈ Finset.range d, w ^ (m + j) / ((m + j : ℕ) : ℂ) := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
    rw [hrew, abel_sum_identity w m d]
    let B : ℕ → ℂ := fun j ↦ ∑ k ∈ Finset.Ico m (m + j), w ^ k
    have hB : ∀ j : ℕ, ‖B j‖ ≤ 2 / ‖1 - w‖ := fun j ↦ norm_geom_sum_Ico_le hw1 hw_ne m j
    have hdiff_nn : ∀ j : ℕ, 0 ≤ 1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ) := fun j ↦
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    have hdiff_norm : ∀ j : ℕ, ‖(1 / ((m + j : ℕ) : ℂ) - 1 / ((m + j + 1 : ℕ) : ℂ))‖ =
        1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ) := fun j ↦ by
      have hcast : (1 / ((m + j : ℕ) : ℂ) - 1 / ((m + j + 1 : ℕ) : ℂ)) =
          (((1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (hdiff_nn j)]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans ?_
    refine (add_le_add (b := (2 / ‖1 - w‖) * (1 / ((m + d : ℕ) : ℝ))) ?_
      (Finset.sum_le_sum (g := fun j ↦ (2 / ‖1 - w‖) *
        (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ))) fun j _ ↦ ?_)).trans_eq ?_
    · rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (hB d) (by positivity)
    · rw [norm_mul, hdiff_norm j]; exact mul_le_mul_of_nonneg_right (hB (j + 1)) (hdiff_nn j)
    · rw [← Finset.mul_sum, ← mul_add, telescope_inv_range]; ring
  · rw [Finset.Icc_eq_empty hmn, Finset.sum_empty, norm_zero]; positivity

private lemma harmonic_sum_le_one_add_log :
    ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ))
  | 0 => by simp
  | 1 => by simp
  | N + 2 => by
    have ih := harmonic_sum_le_one_add_log (N + 1)
    rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ N + 1))] at ih
    rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ N + 2)),
      show N + 2 = (N + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega)]
    have hpos1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((N + 1 + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hdiff : ((N + 1 : ℕ) : ℝ) / ((N + 1 + 1 : ℕ) : ℝ) - 1 =
        -(1 / ((N + 1 + 1 : ℕ) : ℝ)) := by field_simp [hpos2.ne']; push_cast; ring
    linarith

private lemma log_le_harmonic_sum :
    ∀ N : ℕ, Real.log ((N : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)
  | 0 => by simp
  | N + 1 => by
    have ih := log_le_harmonic_sum N
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have hdiff : (((N + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) - 1 = 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hpos1.ne']; ring
    linarith

private lemma norm_partialSum_taylor_le_three_add_log {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hw_ne : w ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, w ^ k / (k : ℂ)‖ ≤ 3 + Real.log (2 / ‖1 - w‖) := by
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne.symm)
  have h1w_le2 : ‖1 - w‖ ≤ 2 := (norm_sub_le 1 w).trans (by rw [norm_one]; linarith)
  let N : ℕ := Nat.floor (1 / ‖1 - w‖)
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (min n N) ∪ Finset.Icc (N + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min n N)) (Finset.Icc (N + 1) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ‖∑ k ∈ Finset.Icc 1 (min n N), w ^ k / (k : ℂ)‖ ≤ 1 + Real.log (2 / ‖1 - w‖) := by
    have hN_le : (N : ℝ) ≤ 2 / ‖1 - w‖ :=
      (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (by norm_num) h1w_pos.le)
    refine (norm_sum_le _ _).trans (((Finset.sum_le_sum (g := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
      fun k _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (min_le_right n N)) fun _ _ _ ↦ by positivity)).trans
      ((harmonic_sum_le_one_add_log N).trans (add_le_add le_rfl
        (Real.log_le_log (by positivity) (max_le ((one_le_div h1w_pos).mpr h1w_le2) hN_le)))))
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw1) (by positivity)
  have htail : ‖∑ k ∈ Finset.Icc (N + 1) n, w ^ k / (k : ℂ)‖ ≤ 2 := by
    have hgt : 1 / ‖1 - w‖ < ((N + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / ‖1 - w‖)
    have hprod_gt : 1 < ((N + 1 : ℕ) : ℝ) * ‖1 - w‖ := (div_lt_iff₀ h1w_pos).mp hgt
    exact (norm_sum_Icc_pow_div_le hw1 hw_ne (by omega) n).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_diskLogOneSub_one_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖diskLogOneSub 1 w‖ ≤ 3 + Real.log (2 / ‖1 - w‖) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_ne : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (partialSum_taylor_tendsto hw))
    (Eventually.of_forall fun n ↦ norm_partialSum_taylor_le_three_add_log hw_lt.le hw_ne n)

private lemma norm_diskLogOneSub_one_sub_partialSum_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (n : ℕ) :
    ‖diskLogOneSub 1 w - ∑ k ∈ Finset.Icc 1 n, w ^ k / (k : ℂ)‖ ≤
      2 / (((n + 1 : ℕ) : ℝ) * ‖1 - w‖) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_ne : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    ((partialSum_taylor_tendsto hw).sub_const _)) ?_
  filter_upwards [eventually_ge_atTop n] with M hM
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 n ∪ Finset.Icc (n + 1) M := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) M) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  change ‖(∑ k ∈ Finset.Icc 1 M, w ^ k / (k : ℂ)) - ∑ k ∈ Finset.Icc 1 n, w ^ k / (k : ℂ)‖ ≤ _
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  exact norm_sum_Icc_pow_div_le hw_lt.le hw_ne (by omega) M

private lemma norm_one_sub_le_two_mul_norm_one_sub_radial {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ‖1 - ζ‖ ≤ 2 * ‖1 - (r : ℂ) * ζ‖ := by
  have h1 : 1 - r ≤ ‖1 - (r : ℂ) * ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ζ)
    rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one] at h
  have h2 : ‖1 - ζ‖ ≤ ‖1 - (r : ℂ) * ζ‖ + (1 - r) := by
    calc ‖1 - ζ‖ = ‖(1 - (r : ℂ) * ζ) + (((r - 1 : ℝ) : ℂ) * ζ)‖ := by congr 1; push_cast; ring
      _ ≤ ‖1 - (r : ℂ) * ζ‖ + ‖((r - 1 : ℝ) : ℂ) * ζ‖ := norm_add_le _ _
      _ = ‖1 - (r : ℂ) * ζ‖ + (1 - r) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1), hζ,
            mul_one]; ring
  linarith

private lemma two_div_pi_mul_abs_le_norm_one_sub_exp {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    (2 / Real.pi) * |θ| ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have habs_half : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]; exact abs_le.mpr hθ
  have hsin : (1 / Real.pi) * |θ| ≤ |Real.sin (θ / 2)| := by
    have h := Real.mul_le_sin (abs_nonneg (θ / 2)) habs_half
    have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
      rcases le_or_gt 0 (θ / 2) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [hθ.2]))]
      · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          h0.le (by linarith [hθ.1]))]
    rw [hsin_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    linarith [show 2 / Real.pi * (|θ| / 2) = 1 / Real.pi * |θ| by ring]
  have hsq : ((2 / Real.pi) * |θ|) ^ 2 ≤
      ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hrhs : (1 - Real.cos θ) * (1 - Real.cos θ) +
        (0 - Real.sin θ) * (0 - Real.sin θ) = 4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination hsc - 2 * hcos
    rw [hrhs, show ((2 / Real.pi) * |θ|) ^ 2 = 4 * ((1 / Real.pi) * |θ|) ^ 2 by ring]
    have hsin_sq : ((1 / Real.pi) * |θ|) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      simpa only [sq_abs] using
        pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg θ)) hsin 2
    linarith
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 / Real.pi by positivity) (abs_nonneg θ),
    norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)))]

private lemma three_add_log_le_rpow {x p : ℝ} (hx : 1 ≤ x) (hp : 0 < p) :
    3 + Real.log x ≤ (3 + 2 * p) * x ^ (1 / (2 * p)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrpow_ge1 : 1 ≤ x ^ (1 / (2 * p)) := Real.one_le_rpow hx (by positivity)
  have hlog_rpow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / (2 * p)))
  rw [Real.log_rpow hx_pos] at hlog_rpow
  have hlog_le : Real.log x ≤ (2 * p) * x ^ (1 / (2 * p)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_rpow (by positivity : 0 ≤ 2 * p)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hmul; linarith
  nlinarith

private lemma mul_exp_I_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1

private lemma continuous_radial_norm_rpow {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {p r : ℝ} (hp0 : 0 ≤ p)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) :=
  ((hg.continuousOn.comp_continuous
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
    (mul_exp_I_mem_ball hr0 hr1)).norm).rpow_const fun _ ↦ Or.inr hp0

private lemma radial_log_majorant_rpow {p r θ : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ : θ ∈ Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    (3 + Real.log (2 / ‖1 - w‖)) ^ p ≤
      ((3 + 2 * p) ^ p * (2 * Real.pi) ^ (1 / 2 : ℝ)) * |θ| ^ (-(1 / 2 : ℝ)) := by
  intro w
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hlb_ζ : (2 / Real.pi) * |θ| ≤ ‖1 - ζ‖ := two_div_pi_mul_abs_le_norm_one_sub_exp hθ
  have hlb_w : (1 / Real.pi) * |θ| ≤ ‖1 - w‖ := by
    have h2 : ‖1 - ζ‖ ≤ 2 * ‖1 - w‖ := norm_one_sub_le_two_mul_norm_one_sub_radial hr0 hr1 hζ_norm
    have hrew : (2 / Real.pi) * |θ| = 2 * ((1 / Real.pi) * |θ|) := by ring
    linarith
  have hw_pos : 0 < ‖1 - w‖ := lt_of_lt_of_le (by positivity) hlb_w
  have hw_le2 : ‖1 - w‖ ≤ 2 := (norm_sub_le 1 w).trans (by
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ_norm, mul_one]; linarith)
  have hx_ge1 : 1 ≤ 2 / ‖1 - w‖ := (one_le_div hw_pos).mpr hw_le2
  have hx_le : 2 / ‖1 - w‖ ≤ (2 * Real.pi) / |θ| := by
    rw [div_le_div_iff₀ hw_pos habs_pos]
    have hmul := mul_le_mul_of_nonneg_left hlb_w (zero_le_two : (0 : ℝ) ≤ 2)
    calc 2 * |θ| = Real.pi * (2 * ((1 / Real.pi) * |θ|)) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.pi * (2 * ‖1 - w‖) := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      _ = 2 * Real.pi * ‖1 - w‖ := by ring
  have hstep1 : 3 + Real.log (2 / ‖1 - w‖) ≤
      (3 + 2 * p) * ((2 * Real.pi) / |θ|) ^ (1 / (2 * p)) :=
    (three_add_log_le_rpow hx_ge1 hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hx_le (by positivity)) (by positivity))
  refine (Real.rpow_le_rpow (add_nonneg (by norm_num) (Real.log_nonneg hx_ge1))
    hstep1 hp.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    show (1 / (2 * p)) * p = (1 / 2 : ℝ) by field_simp [hp.ne'], div_eq_mul_inv,
    Real.mul_rpow Real.two_pi_pos.le (inv_nonneg.mpr habs_pos.le), Real.inv_rpow habs_pos.le,
    ← Real.rpow_neg habs_pos.le, mul_assoc]

private lemma periodic_radial_exp (h : ℂ → ℝ) (r : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      (2 * Real.pi) := fun θ ↦ by
  have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [hexp]

private lemma radialMean_comp_mul_sphere (p : ℝ) (f : ℂ → ℂ) {c : ℂ}
    (hc : c ∈ sphere (0 : ℂ) 1) (r : ℝ) :
    Complex.DiskHardySpace.radialMean p (fun z ↦ f (c * z)) r =
      Complex.DiskHardySpace.radialMean p f r := by
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
    Complex.DiskHardySpace.radialMean_eq_intervalIntegral]; congr 1
  let α : ℝ := Complex.arg c
  have hc_exp : c = Complex.exp (Complex.I * (α : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [mem_sphere_zero_iff_norm.mp hc, Complex.ofReal_one, one_mul,
      mul_comm (α : ℂ) Complex.I] at h; exact h.symm
  let g : ℝ → ℝ := fun θ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  have hper : Function.Periodic g (2 * Real.pi) := periodic_radial_exp (fun z ↦ ‖f z‖ ^ p) r
  have hrew : ∀ θ : ℝ,
      ‖f (c * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p = g (θ + α) := fun θ ↦ by
    have hc_mul : c * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (r : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) := by
      rw [hc_exp, mul_left_comm _ (r : ℂ) _, ← Complex.exp_add]; congr 2; push_cast; ring
    dsimp only [g]; rw [hc_mul]
  simp_rw [hrew]
  have hcomp := intervalIntegral.integral_comp_add_right g α (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) α] at hcomp
  have hper_int := hper.intervalIntegral_add_eq α 0
  rw [zero_add] at hper_int; exact hcomp.trans hper_int

private lemma intervalIntegral_two_pi_eq_neg_pi_to_pi (g : ℂ → ℝ) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ θ in (-Real.pi)..Real.pi, g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  have h := (periodic_radial_exp g r).intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h; exact h.symm

private lemma integral_neg_to_pos_le_rpow_neg_half {G : ℝ → ℝ} (hG : Continuous G)
    {b K : ℝ} (hb : 0 < b)
    (hpt : ∀ θ ∈ Icc (-b) b, θ ≠ 0 → G θ ≤ K * |θ| ^ (-(1 / 2 : ℝ))) :
    (∫ θ in (-b)..b, G θ) ≤ 4 * K * b ^ (1 / 2 : ℝ) := by
  have hint_maj : IntervalIntegrable (fun θ : ℝ ↦ K * θ ^ (-(1 / 2 : ℝ))) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K
  have heval : (∫ θ in (0 : ℝ)..b, K * θ ^ (-(1 / 2 : ℝ))) = 2 * K * b ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring]; ring
  have hne0 : ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) b), θ ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hpos : (∫ θ in (0 : ℝ)..b, G θ) ≤ 2 * K * b ^ (1 / 2 : ℝ) := by
    rw [← heval]
    refine intervalIntegral.integral_mono_ae_restrict hb.le (hG.intervalIntegrable _ _) hint_maj ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθ0
    simpa [abs_of_pos (lt_of_le_of_ne hθ.1 hθ0.symm)] using hpt θ ⟨by linarith [hθ.1], hθ.2⟩ hθ0
  have hneg : (∫ θ in (-b)..(0 : ℝ), G θ) ≤ 2 * K * b ^ (1 / 2 : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := G) (a := (0 : ℝ)) (b := b)
    simp only [neg_zero] at hcomp; rw [← hcomp, ← heval]
    refine intervalIntegral.integral_mono_ae_restrict hb.le
      ((hG.comp continuous_neg).intervalIntegrable _ _) hint_maj ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθ0
    simpa [abs_neg, abs_of_pos (lt_of_le_of_ne hθ.1 hθ0.symm)] using
      hpt (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (neg_ne_zero.mpr hθ0)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]; linarith

/-- For every unimodular constant `c ∈ Metric.sphere (0 : ℂ) 1` and every `0 < p < ∞`,
`diskLogOneSub c` satisfies `Complex.DiskHardySpace.SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_diskLogOneSub {c : ℂ} (hc : c ∈ sphere (0 : ℂ) 1)
    {p : ℝ} (hp : 0 < p) : Complex.DiskHardySpace.SatisfiesHardyBound p (diskLogOneSub c) := by
  rw [Complex.DiskHardySpace.satisfiesHardyBound_iff]
  let K : ℝ := (3 + 2 * p) ^ p * (2 * Real.pi) ^ (1 / 2 : ℝ)
  refine ⟨(2 * Real.pi)⁻¹ * (4 * K * Real.pi ^ (1 / 2 : ℝ)), fun r hr ↦ ?_⟩
  have hrot : Complex.DiskHardySpace.radialMean p (diskLogOneSub c) r =
      Complex.DiskHardySpace.radialMean p (diskLogOneSub 1) r := by
    have hfun : diskLogOneSub c = fun z ↦ diskLogOneSub 1 (c * z) := by ext z; simp
    rw [hfun]; exact radialMean_comp_mul_sphere p (diskLogOneSub 1) hc r
  rw [hrot, Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
    intervalIntegral_two_pi_eq_neg_pi_to_pi (fun z ↦ ‖diskLogOneSub 1 z‖ ^ p) r]
  refine mul_le_mul_of_nonneg_left
    (integral_neg_to_pos_le_rpow_neg_half
      (continuous_radial_norm_rpow (differentiableOn_diskLogOneSub (c := 1) (by simp))
        hp.le hr.1 hr.2) Real.pi_pos fun θ hθ hθ0 ↦ ?_) (inv_nonneg.mpr Real.two_pi_pos.le)
  exact (Real.rpow_le_rpow (norm_nonneg _)
    (norm_diskLogOneSub_one_le (mul_exp_I_mem_ball hr.1 hr.2 θ)) hp.le).trans
    (radial_log_majorant_rpow hp hr.1 hr.2 hθ hθ0)

/-- For every unimodular constant `c ∈ Metric.sphere (0 : ℂ) 1` and every `0 < p < ∞`,
`diskLogOneSub c` belongs to the analytic Hardy space `Complex.MemDiskHardySpace · p`. -/
theorem memDiskHardySpace_diskLogOneSub {c : ℂ} (hc : c ∈ sphere (0 : ℂ) 1)
    {p : ℝ} (hp : 0 < p) : Complex.MemDiskHardySpace (diskLogOneSub c) p := by
  have hc1 : ‖c‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hc).le
  obtain ⟨M, hM⟩ := (Complex.DiskHardySpace.satisfiesHardyBound_iff p _).mp
    (satisfiesHardyBound_diskLogOneSub hc hp)
  refine Complex.memDiskHardySpace_iff.mpr ⟨differentiableOn_diskLogOneSub hc1, hp,
    (max 0 M) ^ (1 / p), Real.rpow_nonneg (le_max_left 0 M) _, fun r hr ↦ ?_⟩
  have hmean_eq : Complex.diskIntegralMeanLp p r (diskLogOneSub c) =
      (Complex.DiskHardySpace.radialMean p (diskLogOneSub c) r) ^ (1 / p) := by
    rw [Complex.diskIntegralMeanLp_def, Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 3; ext θ; rw [mul_comm Complex.I (θ : ℂ)]
  rw [hmean_eq]
  exact Real.rpow_le_rpow (Complex.DiskHardySpace.radialMean_nonneg p _ r)
    ((hM r hr).trans (le_max_right 0 M)) (by positivity)

/-- The logarithmic function $z \mapsto \log \frac{1}{1 - c z}$ bundled as an element of
`Complex.DiskHardySpace p` ($1 \le p < \infty$) for `c ∈ Metric.sphere (0 : ℂ) 1`. -/
noncomputable def hardyLogOneSub (p : ℝ) [Fact (1 ≤ p)] (c : ℂ)
    (hc : c ∈ sphere (0 : ℂ) 1) : Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.mkOfDifferentiableOn (diskLogOneSub c)
    (differentiableOn_diskLogOneSub (mem_sphere_zero_iff_norm.mp hc).le)
    (satisfiesHardyBound_diskLogOneSub hc (lt_of_lt_of_le zero_lt_one Fact.out))

/-- Definitional expansion of `hardyLogOneSub`. -/
theorem hardyLogOneSub_def (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (hc : c ∈ sphere (0 : ℂ) 1) :
    hardyLogOneSub p c hc =
      Complex.DiskHardySpace.mkOfDifferentiableOn (diskLogOneSub c)
        (differentiableOn_diskLogOneSub (mem_sphere_zero_iff_norm.mp hc).le)
        (satisfiesHardyBound_diskLogOneSub hc (lt_of_lt_of_le zero_lt_one Fact.out)) := by rfl

@[simp, grind =]
theorem hardyLogOneSub_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (c : ℂ)
    (hc : c ∈ sphere (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyLogOneSub p c hc z = diskLogOneSub c z :=
  Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- The `n`-th Taylor polynomial $\sum_{k=1}^n \frac{(c z)^k}{k}$ of `hardyLogOneSub` in
`Complex.DiskHardySpace p`. -/
noncomputable def hardyLogTaylorPoly (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (n : ℕ) :
    Complex.DiskHardySpace p :=
  ∑ k ∈ Finset.Icc 1 n, (c ^ k / (k : ℂ)) • Complex.DiskHardySpace.monomial p k

/-- Definitional formula for `hardyLogTaylorPoly`. -/
theorem hardyLogTaylorPoly_def (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (n : ℕ) :
    hardyLogTaylorPoly p c n =
      ∑ k ∈ Finset.Icc 1 n, (c ^ k / (k : ℂ)) • Complex.DiskHardySpace.monomial p k := by rfl

@[simp, grind =]
theorem hardyLogTaylorPoly_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyLogTaylorPoly p c n z = ∑ k ∈ Finset.Icc 1 n, (c * z) ^ k / (k : ℂ) := by
  rw [hardyLogTaylorPoly_def, IsAnalyticDiskSpace.sum_apply_of_mem _ _ hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.monomial_apply_of_mem k hz,
    mul_pow, div_mul_eq_mul_div]

/-- For every `1 ≤ p < ∞` and every unimodular constant `c ∈ Metric.sphere (0 : ℂ) 1`, the Taylor
polynomials `hardyLogTaylorPoly p c n` converge in `Complex.DiskHardySpace p` norm to
`hardyLogOneSub p c hc` as `n → ∞`. -/
theorem tendsto_hardyLogTaylorPoly (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (hc : c ∈ sphere (0 : ℂ) 1) :
    Tendsto (hardyLogTaylorPoly p c) atTop (𝓝 (hardyLogOneSub p c hc)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ) ≤ p)
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := (ε / 2) ^ p
  have hη : 0 < η := Real.rpow_pos_of_pos (half_pos hε) p
  let K : ℝ := (2 : ℝ) ^ p * ((3 + 2 * p) ^ p * (2 * Real.pi) ^ (1 / 2 : ℝ))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let δ : ℝ := min Real.pi (((η * Real.pi) / (4 * K)) ^ 2)
  have hδ_pos : 0 < δ := lt_min Real.pi_pos (by positivity)
  have hδ_le_pi : δ ≤ Real.pi := min_le_left _ _
  have hδ_rpow : δ ^ (1 / 2 : ℝ) ≤ (η * Real.pi) / (4 * K) :=
    (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num)
  have hsmall_mid : (2 * Real.pi)⁻¹ * (4 * K * δ ^ (1 / 2 : ℝ)) ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_rpow (by positivity))
      (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by field_simp [Real.pi_ne_zero, hK_pos.ne'])
  have hlim_tail : Tendsto (fun n : ℕ ↦ ((2 * Real.pi) / (((n + 1 : ℕ) : ℝ) * δ)) ^ p)
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ (2 * Real.pi) / (((n + 1 : ℕ) : ℝ) * δ)) atTop (𝓝 0) := by
      have hinv := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        tendsto_natCast_atTop_atTop).const_mul ((2 * Real.pi) / δ)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinv
    have hrp := hbase.rpow_const (Or.inr hp0.le); rwa [Real.zero_rpow hp0.ne'] at hrp
  obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp hlim_tail).2 (η / 2) (half_pos hη) |> eventually_atTop.mp
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  let df : Complex.DiskHardySpace p := hardyLogOneSub p c hc - hardyLogTaylorPoly p c n
  refine (Complex.DiskHardySpace.norm_le_of_forall_radialMean_le df (half_pos hε).le
    fun r hr ↦ ?_).trans_lt (half_lt_self hε)
  change Complex.DiskHardySpace.radialMean p df r ≤ η
  let Δ₁ : ℂ → ℂ := fun z ↦ diskLogOneSub 1 z - ∑ k ∈ Finset.Icc 1 n, z ^ k / (k : ℂ)
  have hrad_eq : Complex.DiskHardySpace.radialMean p df r =
      Complex.DiskHardySpace.radialMean p Δ₁ r := by
    have hcongr_c : Complex.DiskHardySpace.radialMean p df r =
        Complex.DiskHardySpace.radialMean p (fun z ↦ Δ₁ (c * z)) r := by
      rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have hm : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
      change ‖df ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p =
        ‖Δ₁ (c * ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p
      rw [show df ((r : ℂ) * PolydiscHardyCore.circleChar θ) =
        hardyLogOneSub p c hc ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          hardyLogTaylorPoly p c n ((r : ℂ) * PolydiscHardyCore.circleChar θ) from
        Complex.DiskHardySpace.sub_apply _ _ _,
        hardyLogOneSub_apply_of_mem p c hc hm, hardyLogTaylorPoly_apply_of_mem p c n hm]
      dsimp only [Δ₁]; rw [diskLogOneSub_def, diskLogOneSub_def, one_mul]
    rw [hcongr_c, radialMean_comp_mul_sphere p Δ₁ hc r]
  rw [hrad_eq, Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
    intervalIntegral_two_pi_eq_neg_pi_to_pi (fun z ↦ ‖Δ₁ z‖ ^ p) r]
  have hΔ_diff : DifferentiableOn ℂ Δ₁ (ball (0 : ℂ) 1) :=
    (differentiableOn_diskLogOneSub (c := 1) (by simp)).sub
      (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_id.pow k).div_const (k : ℂ))
  let G : ℝ → ℝ := fun θ ↦ ‖Δ₁ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  have hG_cont : Continuous G := continuous_radial_norm_rpow hΔ_diff hp0.le hr.1 hr.2
  have hsplit_int : (∫ θ in (-Real.pi)..Real.pi, G θ) =
      ((∫ θ in (-Real.pi)..(-δ), G θ) + (∫ θ in (-δ)..δ, G θ)) + (∫ θ in δ..Real.pi, G θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hG_cont.intervalIntegrable _ _)
        (hG_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hG_cont.intervalIntegrable _ _)
        (hG_cont.intervalIntegrable _ _)]
  change (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, G θ) ≤ η
  rw [hsplit_int]
  have hmid : (∫ θ in (-δ)..δ, G θ) ≤ 4 * K * δ ^ (1 / 2 : ℝ) := by
    refine integral_neg_to_pos_le_rpow_neg_half hG_cont hδ_pos fun θ hθ hθ0 ↦ ?_
    have hθ_pi : θ ∈ Icc (-Real.pi) Real.pi :=
      ⟨(neg_le_neg hδ_le_pi).trans hθ.1, hθ.2.trans hδ_le_pi⟩
    let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw : w ∈ ball (0 : ℂ) 1 := mul_exp_I_mem_ball hr.1 hr.2 θ
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw_ne : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
    have hlog_bd := norm_diskLogOneSub_one_le hw
    have hΔ_bd : ‖Δ₁ w‖ ≤ 2 * (3 + Real.log (2 / ‖1 - w‖)) :=
      (norm_sub_le _ _).trans
        (by linarith [norm_partialSum_taylor_le_three_add_log hw_lt.le hw_ne n])
    exact (Real.rpow_le_rpow (norm_nonneg _) hΔ_bd hp0.le).trans
      ((Real.mul_rpow zero_le_two ((norm_nonneg _).trans hlog_bd)).trans_le
        ((mul_le_mul_of_nonneg_left (radial_log_majorant_rpow hp0 hr.1 hr.2 hθ_pi hθ0)
          (by positivity)).trans_eq (by dsimp only [K]; ring)))
  let B_tail : ℝ := ((2 * Real.pi) / (((n + 1 : ℕ) : ℝ) * δ)) ^ p
  have hB_nn : 0 ≤ B_tail := by dsimp only [B_tail]; positivity
  have hpt_tail : ∀ θ ∈ Icc (-Real.pi) Real.pi, δ ≤ |θ| → G θ ≤ B_tail := fun θ hθ hδθ ↦ by
    let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let w : ℂ := (r : ℂ) * ζ
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]; rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hlb_ζ : (2 / Real.pi) * δ ≤ ‖1 - ζ‖ :=
      (mul_le_mul_of_nonneg_left hδθ (by positivity)).trans
        (two_div_pi_mul_abs_le_norm_one_sub_exp hθ)
    have hlb_w : (1 / Real.pi) * δ ≤ ‖1 - w‖ := by
      have h2 : ‖1 - ζ‖ ≤ 2 * ‖1 - w‖ :=
        norm_one_sub_le_two_mul_norm_one_sub_radial hr.1 hr.2 hζ_norm
      have hrew : (2 / Real.pi) * δ = 2 * ((1 / Real.pi) * δ) := by ring
      linarith
    have hΔ_tail : ‖Δ₁ w‖ ≤ (2 * Real.pi) / (((n + 1 : ℕ) : ℝ) * δ) := by
      refine (norm_diskLogOneSub_one_sub_partialSum_le
        (mul_exp_I_mem_ball hr.1 hr.2 θ) n).trans ?_
      have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) * ((1 / Real.pi) * δ) := by positivity
      exact (div_le_div_of_nonneg_left zero_le_two hden_pos
        (mul_le_mul_of_nonneg_left hlb_w (by positivity))).trans_eq
        (by field_simp [Real.pi_ne_zero])
    exact Real.rpow_le_rpow (norm_nonneg _) hΔ_tail hp0.le
  have hout_pos : (∫ θ in δ..Real.pi, G θ) ≤ Real.pi * B_tail := by
    have hle := intervalIntegral.integral_mono_on hδ_le_pi (hG_cont.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ B_tail) volume _ _)
      fun θ hθ ↦ hpt_tail θ ⟨by linarith [hθ.1, hδ_pos, Real.pi_pos], hθ.2⟩
        (by rw [abs_of_pos (lt_of_lt_of_le hδ_pos hθ.1)]; exact hθ.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hB_nn)
  have hout_neg : (∫ θ in (-Real.pi)..(-δ), G θ) ≤ Real.pi * B_tail := by
    have hle := intervalIntegral.integral_mono_on (neg_le_neg hδ_le_pi)
      (hG_cont.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ B_tail) volume _ _)
      fun θ hθ ↦ hpt_tail θ ⟨hθ.1, by linarith [hθ.2, hδ_pos, Real.pi_pos]⟩
        (by rw [abs_of_neg (lt_of_le_of_lt hθ.2 (neg_neg_of_pos hδ_pos))]; linarith [hθ.2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hB_nn)
  calc (2 * Real.pi)⁻¹ *
        (((∫ θ in (-Real.pi)..(-δ), G θ) + (∫ θ in (-δ)..δ, G θ)) + (∫ θ in δ..Real.pi, G θ))
      ≤ (2 * Real.pi)⁻¹ * ((Real.pi * B_tail + 4 * K * δ ^ (1 / 2 : ℝ)) + Real.pi * B_tail) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hout_neg hmid) hout_pos)
          (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = (2 * Real.pi)⁻¹ * (4 * K * δ ^ (1 / 2 : ℝ)) + B_tail := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ η := (add_le_add hsmall_mid (hN₀ n hn).le).trans_eq (add_halves η)

end LogarithmicHardy

/-! ### Section 4: Almost Multiplicative Operators and Algebraic Consistency on $H^p(\mathbb{D})$ -/

section HardyOperators

/-- Canonical embedding of a complex polynomial `P : Polynomial ℂ` into
`Complex.DiskHardySpace p` ($1 \le p < \infty$). -/
noncomputable def ofPolynomialHardy (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) :
    Complex.DiskHardySpace p :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • Complex.DiskHardySpace.monomial p k

/-- Definitional formula for `ofPolynomialHardy`. -/
theorem ofPolynomialHardy_def (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) :
    ofPolynomialHardy p P =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • Complex.DiskHardySpace.monomial p k := by
  rfl

@[simp, grind =]
theorem ofPolynomialHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ofPolynomialHardy p P z = P.eval z := by
  rw [ofPolynomialHardy_def, IsAnalyticDiskSpace.sum_apply_of_mem _ _ hz,
    Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.monomial_apply_of_mem k hz]

/-- Complex polynomials embedded via `ofPolynomialHardy p` have dense range in
`Complex.DiskHardySpace p` for `1 ≤ p < ∞`. -/
theorem denseRange_ofPolynomialHardy (p : ℝ) [Fact (1 ≤ p)] :
    DenseRange (ofPolynomialHardy p) := by
  let L : Polynomial ℂ →ₗ[ℂ] Complex.DiskHardySpace p :=
    { toFun := ofPolynomialHardy p
      map_add' := fun P Q ↦ Complex.DiskHardySpace.ext fun z hz ↦ by simp [hz, Polynomial.eval_add]
      map_smul' := fun (c : ℂ) P ↦ Complex.DiskHardySpace.ext fun z hz ↦ by simp [hz] }
  have hsub : Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial p)) ≤
      LinearMap.range L := Submodule.span_le.mpr fun _ ⟨n, h⟩ ↦
    h ▸ ⟨Polynomial.X ^ n, Complex.DiskHardySpace.ext fun z hz ↦ by simp [L, hz]⟩
  exact (Complex.DiskHardySpace.dense_span_monomial p).mono hsub

/-- Every bounded holomorphic function `ψ` on `Metric.ball (0 : ℂ) 1` multiplies
`Complex.DiskHardySpace p` ($1 \le p < \infty$) into itself. -/
theorem exists_mul_boundedHolomorphic_hardy (p : ℝ) [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) (f : Complex.DiskHardySpace p) :
    ∃ g : Complex.DiskHardySpace p, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  obtain ⟨hψ_diff, C, hC0, hC⟩ := Complex.isBoundedHolomorphicOn_iff.mp hψ
  have hb : Complex.DiskHardySpace.SatisfiesHardyBound p (fun z ↦ ψ z * f z) := by
    rw [Complex.DiskHardySpace.satisfiesHardyBound_iff]
    refine ⟨(C * ‖f‖) ^ p, fun r hr ↦ ?_⟩
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
    have hcont_f := continuous_radial_norm_rpow f.differentiableOn hp0.le hr.1 hr.2
    have hcont_p := continuous_radial_norm_rpow (hψ_diff.mul f.differentiableOn) hp0.le hr.1 hr.2
    have hint_le : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖ψ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) ≤
        C ^ p * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_p.intervalIntegrable _ _) ((hcont_f.intervalIntegrable _ _).const_mul _) fun θ _ ↦ ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hC _ (mul_exp_I_mem_ball hr.1 hr.2 θ)) hp0.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    refine (?_ : _ ≤ C ^ p * Complex.DiskHardySpace.radialMean p f r).trans
      ((mul_le_mul_of_nonneg_left (Complex.DiskHardySpace.radialMean_le_norm_rpow f hr)
        (Real.rpow_nonneg hC0 p)).trans_eq (Real.mul_rpow hC0 (norm_nonneg f)).symm)
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
  exact ⟨Complex.DiskHardySpace.mkOfDifferentiableOn (fun z ↦ ψ z * f z)
    (hψ_diff.mul f.differentiableOn) hb,
    fun z hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz⟩

/-- Every complex polynomial `P : Polynomial ℂ` multiplies `Complex.DiskHardySpace p`
($1 \le p < \infty$) into itself. -/
theorem exists_mul_polynomial_hardy (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ)
    (f : Complex.DiskHardySpace p) :
    ∃ g : Complex.DiskHardySpace p, ∀ z ∈ ball (0 : ℂ) 1, g z = P.eval z * f z := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  exact exists_mul_boundedHolomorphic_hardy p
    (Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨P.differentiable.differentiableOn, max 0 M, le_max_left 0 M, fun z hz ↦
        (hM z (ball_subset_closedBall hz)).trans (le_max_right 0 M)⟩) f

/-- Continuous linear multiplication operator `f ↦ P · f` on `Complex.DiskHardySpace p`
($1 \le p < \infty$) induced by a complex polynomial `P : Polynomial ℂ`. -/
noncomputable def polynomialMulOpHardy (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  mulOpCLM (fun z hz ↦ (Complex.DiskHardySpace.evalCLM p z hz).continuous)
    (exists_mul_polynomial_hardy p P)

/-- Definitional expansion of `polynomialMulOpHardy` via `mulOpCLM`. -/
theorem polynomialMulOpHardy_def (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) :
    polynomialMulOpHardy p P =
      mulOpCLM (fun z hz ↦ (Complex.DiskHardySpace.evalCLM p z hz).continuous)
        (exists_mul_polynomial_hardy p P) := by rfl

@[simp, grind =]
theorem polynomialMulOpHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    polynomialMulOpHardy p P f z = P.eval z * f z :=
  mulOpCLM_apply_of_mem _ _ f hz

/-- For `1 ≤ p < ∞`, a nonzero continuous linear operator `T` on `Complex.DiskHardySpace p` is
almost multiplicative if and only if it is a composition operator (`IsCompositionOp T`). -/
theorem isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    {T : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  have hpoly_mem : ∀ P : Polynomial ℂ,
      ∃ f : Complex.DiskHardySpace p, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z :=
    fun P ↦ ⟨ofPolynomialHardy p P, fun z hz ↦ ofPolynomialHardy_apply_of_mem p P hz⟩
  have hpoly_dense : Dense {f : Complex.DiskHardySpace p |
      ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} :=
    (denseRange_ofPolynomialHardy p).mono <| by
      rintro _ ⟨P, rfl⟩; exact ⟨P, fun z hz ↦ ofPolynomialHardy_apply_of_mem p P hz⟩
  have heval : ∀ a ∈ ball (0 : ℂ) 1, Continuous (fun f : Complex.DiskHardySpace p ↦ f a) :=
    fun a ha ↦ (Complex.DiskHardySpace.evalCLM p a ha).continuous
  refine (isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials
    hT hpoly_mem hpoly_dense ?_ heval).mp hTm
  intro coord hcoord
  let φ : Complex.DiskHardySpace p := T coord
  have hmon_apply : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      T (Complex.DiskHardySpace.monomial p n) z = (φ z) ^ n := fun n {z} hz ↦ by
    simpa [φ] using apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord
      (Polynomial.X ^ n) (f_P := Complex.DiskHardySpace.monomial p n) (fun w hw ↦ by simp [hw]) hz
  have hφ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    refine le_one_of_forall_pow_le (B := ‖Complex.DiskHardySpace.evalCLM p z hz‖ * ‖T‖) fun n ↦ ?_
    calc ‖φ z‖ ^ n
        = ‖Complex.DiskHardySpace.evalCLM p z hz
            (T (Complex.DiskHardySpace.monomial p n))‖ := by
          change ‖φ z‖ ^ n = ‖T (Complex.DiskHardySpace.monomial p n) z‖
          rw [hmon_apply n hz, norm_pow]
      _ ≤ ‖Complex.DiskHardySpace.evalCLM p z hz‖ *
            (‖T‖ * ‖Complex.DiskHardySpace.monomial p n‖) :=
          ((Complex.DiskHardySpace.evalCLM p z hz).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
      _ = ‖Complex.DiskHardySpace.evalCLM p z hz‖ * ‖T‖ := by
          rw [Complex.DiskHardySpace.norm_monomial, mul_one]
  rcases mapsTo_ball_or_eq_const_mem_sphere φ.differentiableOn hφ_le with hmaps | ⟨c, hc, hconst⟩
  · exact hmaps
  · exfalso
    have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
    have hc_star : star c ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm, norm_star, hc1]
    have hmul_c : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', hc1, Complex.ofReal_one, one_pow]
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hlim_conv : Tendsto (fun n : ℕ ↦ ‖T (hardyLogTaylorPoly p (star c) n) 0‖)
        atTop (𝓝 ‖T (hardyLogOneSub p (star c) hc_star) 0‖) := by
      have hev0 := (Complex.DiskHardySpace.evalCLM p 0 h0_mem).continuous.tendsto
        (T (hardyLogOneSub p (star c) hc_star))
      exact continuous_norm.continuousAt.tendsto.comp
        (hev0.comp (T.continuous.tendsto _ |>.comp
          (tendsto_hardyLogTaylorPoly p (star c) hc_star)))
    have hTf_eval : ∀ n : ℕ, ‖T (hardyLogTaylorPoly p (star c) n) 0‖ =
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := fun n ↦ by
      have hval : T (hardyLogTaylorPoly p (star c) n) 0 =
          ((∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
        rw [hardyLogTaylorPoly_def, map_sum, IsAnalyticDiskSpace.sum_apply_of_mem _ _ h0_mem,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, Complex.DiskHardySpace.smul_apply, hmon_apply k h0_mem, hconst 0 h0_mem,
          div_mul_eq_mul_div, ← mul_pow, hmul_c, one_pow]
        push_cast; ring
      rw [hval, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [hTf_eval] at hlim_conv
    let B : ℝ := ‖T (hardyLogOneSub p (star c) hc_star) 0‖ + 1
    obtain ⟨N₁, hN₁⟩ :=
      (tendsto_order.mp hlim_conv).2 B (by dsimp only [B]; linarith) |> eventually_atTop.mp
    let M : ℕ := max N₁ (Nat.ceil (Real.exp B))
    have hlt_B : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) < B := hN₁ M (le_max_left _ _)
    have hexp_le : Real.exp B ≤ (M : ℝ) + 1 := by
      have h2 : (Nat.ceil (Real.exp B) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N₁ _
      linarith [Nat.le_ceil (Real.exp B)]
    have hB_le_log : B ≤ Real.log ((M : ℝ) + 1) :=
      (Real.log_exp B).symm.trans_le (Real.log_le_log (Real.exp_pos B) hexp_le)
    linarith [log_le_harmonic_sum M]

/-- Concrete operator form of composition rigidity on `Complex.DiskHardySpace p`
($1 \le p < \infty$): a nonzero continuous linear operator `T` is almost multiplicative if and only
if `T = Complex.DiskHardySpace.compOp p hφ hmaps` for some holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1`. -/
theorem isAlmostMultiplicative_iff_exists_compOp_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    {T : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔
      ∃ (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
        (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
        T = Complex.DiskHardySpace.compOp p hφ hmaps := by
  rw [isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace hT, isCompositionOp_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hTφ⟩
    refine ⟨φ, hφ.differentiableOn, hφ.mapsTo, ?_⟩
    ext f z hz
    rw [hTφ f z hz,
      Complex.DiskHardySpace.compOp_apply_of_mem p hφ.differentiableOn hφ.mapsTo f hz]
  · rintro ⟨φ, hφ, hmaps, rfl⟩
    exact ⟨φ, isAnalyticSelfMap_iff.mpr ⟨hφ, hmaps⟩, fun f z hz ↦
      Complex.DiskHardySpace.compOp_apply_of_mem p hφ hmaps f hz⟩

/-- For every `1 ≤ p < ∞`, the Hardy space `Complex.DiskHardySpace p` is algebraically consistent:
point evaluations on `Metric.ball (0 : ℂ) 1` are continuous and every nonzero almost multiplicative
continuous linear functional on `Complex.DiskHardySpace p` is given by evaluation at some point of
`Metric.ball (0 : ℂ) 1`. -/
theorem isAlgebraicallyConsistent_diskHardySpace (p : ℝ) [Fact (1 ≤ p)] :
    IsAlgebraicallyConsistent (Complex.DiskHardySpace p) :=
  isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp
    (fun z hz ↦ (Complex.DiskHardySpace.evalCLM p z hz).continuous)
    ⟨Complex.DiskHardySpace.monomial p 0, fun z hz ↦ by simp [hz]⟩
    (fun _ hT0 hTm ↦
      (isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace hT0).mp hTm)

end HardyOperators

end Papers.arxiv_2512_05798
