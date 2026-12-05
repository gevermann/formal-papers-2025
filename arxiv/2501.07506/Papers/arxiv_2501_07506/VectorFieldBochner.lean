module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Manzoni, "On the solution of the
   harmonic-divgrad PDEs system", arXiv:2501.07506 (v2), https://arxiv.org/abs/2501.07506, DOI:
   https://doi.org/10.1007/s10958-026-08676-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07506.HarmonicDivGradSystem
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Bochner–Yano Vector-Field Identities and Coupled Energy Bounds

This module develops the closed-manifold Bochner–Yano–Weitzenböck $L^2$ energy machinery for
smooth vector fields and for `IsRiemannianHarmonicDivGradSolution` in Federico Manzoni, *"On the
solution of the harmonic-divgrad PDEs system"* (`arXiv:2501.07506`), under standard Lean axioms:

1. **Algebraic matrix trace-square inequality (`sq_sum_diag_sub_trace_sq_le`)**:
   For $n \ge 2$ and $a : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \mathbb{R}$,
   $(\sum_i a_{ii})^2 - \sum_{i,j} a_{ij} a_{ji} \le (n - 1) \sum_{i,j} a_{ij}^2$.
2. **Pointwise Bochner norm-square identity and closed-manifold Dirichlet identity**:
   $\frac{1}{2} \Delta(\|X\|^2) = \|\nabla X\|^2 - \langle \nabla^*\nabla X, X \rangle$, giving
   $\int_M \langle \nabla^*\nabla X, X \rangle\, dV = \int_M \|\nabla X\|^2\, dV \ge 0$.
3. **Pointwise Yano Ricci–divergence identity (`divergence_cov_self_sub_divergence_smul`)**:
   $\mathrm{div}(\nabla_X X - (\mathrm{div}\, X) X) = \mathrm{Ric}(X, X) + \mathrm{tr}((\nabla X)^2)
   - (\mathrm{div}\, X)^2$.
4. **Sharp rough-Laplacian $L^2$ lower bound
   (`mul_integral_norm_sq_le_integral_inner_roughLaplacian`)**:
   On a closed Riemannian manifold of dimension $n \ge 2$ with $\mathrm{Ric} \ge (n - 1) K g$,
   $K \int_M \|X\|^2\, dV \le \int_M \langle \nabla^*\nabla X, X \rangle\, dV$.
5. **Coupled $L^2$ energy identity and Ricci-bounded master inequality**:
   Every closed-manifold solution of `IsRiemannianHarmonicDivGradSolution` satisfies
   $\int_M \|\nabla f - 2 X\|^2\, dV + k_1 \int_M f^2\, dV +
   \int_M \langle \nabla^*\nabla X, X \rangle\, dV + (k_2 - 4) \int_M \|X\|^2\, dV = 0$, hence
   $\int_M \|\nabla f - 2 X\|^2\, dV + k_1 \int_M f^2\, dV + (k_2 + K - 4) \int_M \|X\|^2\, dV
   \le 0$ whenever $\mathrm{Ric} \ge (n - 1) K g$.

## Main declarations

- `Papers.«arxiv-2501.07506».sq_sum_diag_sub_trace_sq_le`
- `Papers.«arxiv-2501.07506».half_mul_laplaceBeltrami_norm_sq_vec`,
  `Papers.«arxiv-2501.07506».integral_inner_roughLaplacian_self_eq`,
  `Papers.«arxiv-2501.07506».integral_inner_roughLaplacian_self_nonneg`
- `Papers.«arxiv-2501.07506».mvfderiv_divergence_eq_sum_secondCovariantDerivative`,
  `Papers.«arxiv-2501.07506».divergence_cov_self_sub_divergence_smul`
- `Papers.«arxiv-2501.07506».mul_norm_sq_sub_divergence_le_roughLaplacian`,
  `Papers.«arxiv-2501.07506».mul_integral_norm_sq_le_integral_inner_roughLaplacian`
- `Papers.«arxiv-2501.07506».IsRiemannianHarmonicDivGradSolution.scalar_energy_eq`,
  `IsRiemannianHarmonicDivGradSolution.vec_energy_eq`,
  `IsRiemannianHarmonicDivGradSolution.coupled_energy_eq`,
  `IsRiemannianHarmonicDivGradSolution.coupled_energy_le_zero_of_ricci_ge`,
  `IsRiemannianHarmonicDivGradSolution.vec_eq_zero_and_mgradient_eq_zero_of_ricci_ge`,
  `IsRiemannianHarmonicDivGradSolution.eq_zero_of_ricci_ge`,
  `IsRiemannianHarmonicDivGradSolution.eq_zero_of_ricci_ge_of_gt`

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Definition 3.1 (`main.tex:125–151`, `\label{C1a}`, `\label{C1b}`): supplementary closed-manifold
    Bochner–Yano–Weitzenböck energy estimates yielding an independent trivialization criterion
    (`0 < k₁`, `4 ≤ K + k₂`) and `k₁ = 0` classification (`4 < K + k₂`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

/-! ### 1. Algebraic Matrix Trace-Square Inequality -/

/-- For any integer `n ≥ 2` and any real `n × n` array `a`, the difference between the squared
trace and the trace of the square is bounded by `(n - 1)` times the Frobenius norm squared:
`(∑ i, a i i) ^ 2 - ∑ i, ∑ j, a i j * a j i ≤ ((n : ℝ) - 1) * ∑ i, ∑ j, a i j ^ 2`. -/
theorem sq_sum_diag_sub_trace_sq_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ) :
    (∑ i, a i i) ^ 2 - ∑ i, ∑ j, a i j * a j i ≤
      ((n : ℝ) - 1) * ∑ i, ∑ j, a i j ^ 2 := by
  let s : Fin n → Fin n → ℝ := fun i j ↦ (a i j + a j i) / 2
  let w : Fin n → Fin n → ℝ := fun i j ↦ (a i j - a j i) / 2
  have hnorm : ∑ i, ∑ j, a i j ^ 2 = ∑ i, ∑ j, s i j ^ 2 + ∑ i, ∑ j, w i j ^ 2 := by
    have hpt (i j : Fin n) : s i j ^ 2 + w i j ^ 2 = (a i j ^ 2 + a j i ^ 2) / 2 := by
      dsimp [s, w]; ring
    have hswap : ∑ i, ∑ j, a j i ^ 2 = ∑ i, ∑ j, a i j ^ 2 := Finset.sum_comm
    calc
      ∑ i, ∑ j, a i j ^ 2
          = (∑ i, ∑ j, a i j ^ 2 + ∑ i, ∑ j, a j i ^ 2) / 2 := by rw [hswap]; ring
      _ = ∑ i, ∑ j, (a i j ^ 2 + a j i ^ 2) / 2 := by
            simp only [← Finset.sum_add_distrib, Finset.sum_div]
      _ = ∑ i, ∑ j, (s i j ^ 2 + w i j ^ 2) := by simp only [hpt]
      _ = ∑ i, ∑ j, s i j ^ 2 + ∑ i, ∑ j, w i j ^ 2 := by simp only [Finset.sum_add_distrib]
  have htr2 : ∑ i, ∑ j, a i j * a j i = ∑ i, ∑ j, s i j ^ 2 - ∑ i, ∑ j, w i j ^ 2 := by
    have hpt (i j : Fin n) : a i j * a j i = s i j ^ 2 - w i j ^ 2 := by dsimp [s, w]; ring
    simp only [hpt, Finset.sum_sub_distrib]
  have hdiag : ∑ i, a i i = ∑ i : Fin n, 1 * s i i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [s]; ring
  have hcs : (∑ i, a i i) ^ 2 ≤ (n : ℝ) * ∑ i, s i i ^ 2 := by
    rw [hdiag]
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ s i i)
  have hdiag_le : ∑ i, s i i ^ 2 ≤ ∑ i, ∑ j, s i j ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (s i j)) (Finset.mem_univ i)
  have hsymm_bound : (∑ i, a i i) ^ 2 ≤ (n : ℝ) * ∑ i, ∑ j, s i j ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg n))
  have hw_nonneg : 0 ≤ ∑ i, ∑ j, w i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hw_bound : ∑ i, ∑ j, w i j ^ 2 ≤ ((n : ℝ) - 1) * ∑ i, ∑ j, w i j ^ 2 := by nlinarith
  rw [hnorm, htr2, mul_add]
  nlinarith

section RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_inner_vec {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪X y, Y y⟫_ℝ) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hX hY

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_norm_sq_vec {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖X y‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_vec hX hX

/-! ### 2. Pointwise Bochner Identity and Closed-Manifold Rough-Laplacian Dirichlet Identity -/

/-- **Pointwise Bochner norm-square identity for smooth vector fields**: for any smooth vector
field `X` on a Riemannian manifold and any orthonormal basis `b` of `TangentSpace I x`,
`(1 / 2) Δ(‖X‖²)(x) = ∑ i, ‖∇_{b i} X‖² - ⟪(∇*∇ X)(x), X(x)⟫`. -/
theorem half_mul_laplaceBeltrami_norm_sq_vec {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x =
      (∑ i, ‖(leviCivitaConnection I M) X x (b i)‖ ^ 2) -
        ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x, X x⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  rw [laplaceBeltrami_eq_sum_hessian I (fun y ↦ ‖X y‖ ^ 2) x b,
    cov.roughLaplacian_eq_sum cov X x b, inner_neg_left, sum_inner]
  have hterm (i : ι) :
      hessian I (fun y ↦ ‖X y‖ ^ 2) x (b i) (b i) =
        2 * ⟪cov.secondCovariantDerivative cov X x (b i) (b i), X x⟫_ℝ +
          2 * ‖cov X x (b i)‖ ^ 2 := by
    rw [(isMetricCompatible_leviCivitaConnection I).hessian_norm_sq hX x (b i) (b i),
      real_inner_self_eq_norm_sq]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

section ClosedDirichlet

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Closed-manifold Dirichlet energy identity for the rough Laplacian**: on a compact smooth
boundaryless Riemannian manifold, the $L^2$ pairing of `roughLaplacian X` with `X` equals the
integrated Hilbert–Schmidt norm squared of `∇ X`. -/
theorem integral_inner_roughLaplacian_self_eq {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) :
    ∫ x, ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x, X x⟫_ℝ
        ∂TauCeti.riemannianVolume I M =
      ∫ x, (∑ i, ‖(leviCivitaConnection I M) X x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have hnorm := contMDiff_norm_sq_vec hX
  have hlap_int : Integrable (fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x)
      (TauCeti.riemannianVolume I M) :=
    (continuous_const.mul (continuous_laplaceBeltrami (hnorm.of_le (by simp))))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrough_int : Integrable (fun x ↦ ⟪cov.roughLaplacian cov X x, X x⟫_ℝ)
      (TauCeti.riemannianVolume I M) :=
    (contMDiff_inner_vec (contMDiff_roughLaplacian hX) hX).continuous
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlap_zero :
      ∫ x, (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x ∂TauCeti.riemannianVolume I M =
        0 := by
    rw [integral_const_mul,
      integral_laplaceBeltrami_eq_zero (I := I) (hnorm.of_le (by simp)) (.of_compactSpace _),
      mul_zero]
  have hpt (x : M) :
      (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x +
          ⟪cov.roughLaplacian cov X x, X x⟫_ℝ =
        ∑ i, ‖cov X x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 := by
    linarith [half_mul_laplaceBeltrami_norm_sq_vec hX x
      (stdOrthonormalBasis ℝ (TangentSpace I x))]
  calc
    ∫ x, ⟪cov.roughLaplacian cov X x, X x⟫_ℝ ∂TauCeti.riemannianVolume I M
        = ∫ x, (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x
            ∂TauCeti.riemannianVolume I M +
          ∫ x, ⟪cov.roughLaplacian cov X x, X x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
            rw [hlap_zero, zero_add]
    _ = ∫ x, ((1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x +
            ⟪cov.roughLaplacian cov X x, X x⟫_ℝ) ∂TauCeti.riemannianVolume I M :=
          (integral_add hlap_int hrough_int).symm
    _ = ∫ x, (∑ i, ‖cov X x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2)
          ∂TauCeti.riemannianVolume I M :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- On a compact smooth boundaryless Riemannian manifold, the rough Laplacian is nonnegative in
$L^2$: `0 ≤ ∫ ⟪(∇*∇ X)(x), X(x)⟫ dV`. -/
theorem integral_inner_roughLaplacian_self_nonneg {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) :
    0 ≤ ∫ x, ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x, X x⟫_ℝ
      ∂TauCeti.riemannianVolume I M := by
  rw [integral_inner_roughLaplacian_self_eq hX]
  exact integral_nonneg fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end ClosedDirichlet

/-! ### 3. Pointwise Yano Ricci–Divergence Identity -/

omit [T2Space M] in
private theorem mdifferentiableAt_inner_cov {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) {σ τ : Π y : M, TangentSpace I y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ ⟪(leviCivitaConnection I M) X y (σ y), τ y⟫_ℝ) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y ((leviCivitaConnection I M) X y)) Set.univ :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (n := ∞) (m := ∞) (k := ∞)
      isOpen_univ (by simp) (by simp) (by simpa using hX.contMDiffOn)
  have hcovσ : MDiffAt (T% (fun y ↦ (leviCivitaConnection I M) X y (σ y))) x :=
    ((contMDiffOn_univ.mp hA x).mdifferentiableAt (by simp)).clm_bundle_apply hσ
  exact TauCeti.Manifold.mdifferentiableAt_inner hcovσ hτ

private theorem derivBilinearTensor_inner_cov_eq {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor
        (fun y ↦ (innerSL ℝ).comp ((leviCivitaConnection I M) X y)) x u v w =
      ⟪(leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) X x w u, v⟫_ℝ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (innerSL ℝ).comp (cov X y)
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun _ _ hσ hτ ↦
    mdifferentiableAt_inner_cov hX x hσ hτ
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hXU : CMDiff ∞ (T% (fun y ↦ cov X y (U y))) := cov.contMDiff_apply hU hX
  have hd : mvfderiv I (fun y ↦ B y (U y) (V y)) x w =
      ⟪cov (fun y ↦ cov X y (U y)) x w, V x⟫_ℝ + ⟪cov X x (U x), cov V x w⟫_ℝ := by
    simpa [B] using hcov.mvfderiv_inner_eq (FiberBundle.extend E w)
      ((hXU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp))
  change cov.derivBilinearTensor B x (U x) (V x) w = _
  rw [cov.derivBilinearTensor_apply hb ((hU x).mdifferentiableAt (by simp))
      ((hV x).mdifferentiableAt (by simp)) w,
    hd, cov.secondCovariantDerivative_apply cov hX x hU w]
  simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left]
  ring

/-- Directional derivative of the divergence of a smooth vector field `X` as the metric trace of
its second covariant derivative: `d(div X)_x(v) = ∑ i, ⟪(∇² X)_x(v, b i), b i⟫`. -/
theorem mvfderiv_divergence_eq_sum_secondCovariantDerivative {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    mvfderiv I (divergence I X) x v =
      ∑ i, ⟪(leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) X x v (b i), b i⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (innerSL ℝ).comp (cov X y)
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun _ _ hσ hτ ↦
    mdifferentiableAt_inner_cov hX x hσ hτ
  have htr : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (B y))) =
      divergence I X := by
    funext y
    let e := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.bilinFormTrace_eq_sum _ e, divergence_eq_sum_inner I X y e]
    rfl
  rw [← htr, hcov.mvfderiv_bilinFormTrace hb b v]
  exact Finset.sum_congr rfl fun i _ ↦ derivBilinearTensor_inner_cov_eq hX x (b i) (b i) v

/-- **Pointwise Yano Ricci–divergence identity**: for any smooth vector field `X` on a Riemannian
manifold and any orthonormal basis `b` of `TangentSpace I x`,
`div (∇_X X - (div X) X)(x) = Ric_x(X x, X x) + ∑ i, ∑ j, ⟪∇_{b i} X, b j⟫ * ⟪∇_{b j} X, b i⟫
- (div X)(x)²`. -/
theorem divergence_cov_self_sub_divergence_smul {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let cov := leviCivitaConnection I M
    divergence I (fun y ↦ cov X y (X y) - divergence I X y • X y) x =
      cov.ricciTensor x (X x) (X x) +
        (∑ i, ∑ j, ⟪cov X x (b i), b j⟫_ℝ * ⟪cov X x (b j), b i⟫_ℝ) -
          divergence I X x ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have htor : cov.IsTorsionFree :=
    (cov.isTorsionFree_iff_torsion_eq_zero).2 (torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hXX : CMDiff ∞ (T% (fun y ↦ cov X y (X y))) := cov.contMDiff_apply hX hX
  have hdiv : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using hX)
  have hsmul : CMDiff ∞ (T% (divergence I X • X)) := hdiv.smul_section hX
  have hneg_smul : CMDiff ∞ (T% ((-1 : ℝ) • (divergence I X • X))) :=
    (contMDiff_const (c := (-1 : ℝ))).smul_section hsmul
  have hsub_eq : (fun y ↦ cov X y (X y) - divergence I X y • X y) =
      (fun y ↦ cov X y (X y)) + (-1 : ℝ) • (divergence I X • X) := by
    funext y; simp [sub_eq_add_neg]
  have hdiv_diff :
      divergence I (fun y ↦ cov X y (X y) - divergence I X y • X y) x =
        divergence I (fun y ↦ cov X y (X y)) x - divergence I (divergence I X • X) x := by
    rw [hsub_eq,
      divergence_add I _ _ x ((hXX x).mdifferentiableAt (by simp))
        ((hneg_smul x).mdifferentiableAt (by simp)),
      divergence_smul I (-1 : ℝ) _ x ((hsmul x).mdifferentiableAt (by simp))]
    ring
  have hdiv_smul :
      divergence I (divergence I X • X) x =
        divergence I X x ^ 2 +
          ∑ i, ⟪cov.secondCovariantDerivative cov X x (X x) (b i), b i⟫_ℝ := by
    rw [divergence_smul_function I (divergence I X) X x ((hdiv x).mdifferentiableAt (by simp))
        ((hX x).mdifferentiableAt (by simp)),
      mvfderiv_divergence_eq_sum_secondCovariantDerivative hX x b (X x), sq]
  have hdiv_XX :
      divergence I (fun y ↦ cov X y (X y)) x =
        (∑ i, ⟪cov.secondCovariantDerivative cov X x (b i) (X x), b i⟫_ℝ) +
          ∑ i, ∑ j, ⟪cov X x (b i), b j⟫_ℝ * ⟪cov X x (b j), b i⟫_ℝ := by
    rw [divergence_eq_sum_inner I (fun y ↦ cov X y (X y)) x b]
    have hterm (i : ι) :
        ⟪cov (fun y ↦ cov X y (X y)) x (b i), b i⟫_ℝ =
          ⟪cov.secondCovariantDerivative cov X x (b i) (X x), b i⟫_ℝ +
            ∑ j, ⟪cov X x (b i), b j⟫_ℝ * ⟪cov X x (b j), b i⟫_ℝ := by
      have h2 := (eq_sub_iff_add_eq.mp (cov.secondCovariantDerivative_apply cov hX x hX (b i))).symm
      have hrepr : cov X x (b i) = ∑ j, ⟪cov X x (b i), b j⟫_ℝ • b j := by
        simpa [real_inner_comm] using (b.sum_repr' (cov X x (b i))).symm
      have hexp : ⟪cov X x (cov X x (b i)), b i⟫_ℝ =
          ∑ j, ⟪cov X x (b i), b j⟫_ℝ * ⟪cov X x (b j), b i⟫_ℝ := by
        conv_lhs => rw [hrepr]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, real_inner_smul_left]
      rw [h2, inner_add_left, hexp]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  have hric :
      (∑ i, ⟪cov.secondCovariantDerivative cov X x (b i) (X x), b i⟫_ℝ) -
          (∑ i, ⟪cov.secondCovariantDerivative cov X x (X x) (b i), b i⟫_ℝ) =
        cov.ricciTensor x (X x) (X x) := by
    rw [← Finset.sum_sub_distrib, cov.ricciTensor_eq_sum_inner x b (X x) (X x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_sub_left, cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov htor hX x
      (b i) (X x), real_inner_comm]
  dsimp only
  rw [hdiv_diff, hdiv_XX, hdiv_smul]
  linarith

/-! ### 4. Sharp Vector-Field Rough-Laplacian Lower Bound Under Ricci Lower Bounds -/

/-- **Pointwise Bochner–Yano differential inequality**: when `dim E ≥ 2` and
`Ric_x(v, v) ≥ (dim E - 1) K ‖v‖²`, every smooth vector field `X` satisfies
`(dim E - 1) K ‖X x‖² - div(∇_X X - (div X) X)(x) ≤
(dim E - 1) ((1 / 2) Δ(‖X‖²)(x) + ⟪∇*∇ X, X⟫)`. -/
theorem mul_norm_sq_sub_divergence_le_roughLaplacian {K : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    let cov := leviCivitaConnection I M
    ((Module.finrank ℝ E : ℝ) - 1) * K * ‖X x‖ ^ 2 -
        divergence I (fun y ↦ cov X y (X y) - divergence I X y • X y) x ≤
      ((Module.finrank ℝ E : ℝ) - 1) *
        ((1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x +
          ⟪cov.roughLaplacian cov X x, X x⟫_ℝ) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) x))
  let a : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j ↦ ⟪cov X x (b i), b j⟫_ℝ
  have htr : ∑ i, a i i = divergence I X x := (divergence_eq_sum_inner I X x b).symm
  have hparseval : ∑ i, ∑ j, a i j ^ 2 = ∑ i, ‖cov X x (b i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa [a, real_inner_comm] using b.sum_sq_inner_right (cov X x (b i))
  have halg := sq_sum_diag_sub_trace_sq_le hdim a
  have hsum_eq :
      ∑ i, ‖cov X x (b i)‖ ^ 2 =
        (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x +
          ⟪cov.roughLaplacian cov X x, X x⟫_ℝ := by
    linarith [half_mul_laplaceBeltrami_norm_sq_vec hX x b]
  rw [htr, hparseval, hsum_eq] at halg
  have hyano := divergence_cov_self_sub_divergence_smul hX x b
  have hR := hRic x (X x)
  dsimp only [cov, a] at halg hyano ⊢
  linarith

/-- **Sharp $L^2$ rough-Laplacian lower bound under Ricci lower bounds**: on a compact smooth
boundaryless Riemannian manifold of dimension `n ≥ 2` satisfying
`Ric_x(v, v) ≥ (n - 1) K ‖v‖²` for all `x` and `v`, every smooth vector field `X` satisfies
`K * ∫ ‖X‖² dV ≤ ∫ ⟪(∇*∇ X), X⟫ dV`. -/
theorem mul_integral_norm_sq_le_integral_inner_roughLaplacian
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {K : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    K * ∫ x, ‖X x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x, X x⟫_ℝ
        ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  let μ := TauCeti.riemannianVolume I M
  let Y : Π y : M, TangentSpace I y := fun y ↦ cov X y (X y) - divergence I X y • X y
  have hdivX : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using hX)
  have hY : CMDiff ∞ (T% Y) := (cov.contMDiff_apply hX hX).sub_section (hdivX.smul_section hX)
  have hdivY : ContMDiff I 𝓘(ℝ) ∞ (divergence I Y) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using hY)
  have hnorm := contMDiff_norm_sq_vec hX
  have hnorm_int : Integrable (fun x ↦ ‖X x‖ ^ 2) μ :=
    hnorm.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdivY_int : Integrable (divergence I Y) μ :=
    hdivY.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlap_int : Integrable (fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x) μ :=
    (continuous_const.mul (continuous_laplaceBeltrami (hnorm.of_le (by simp))))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrough_int : Integrable (fun x ↦ ⟪cov.roughLaplacian cov X x, X x⟫_ℝ) μ :=
    (contMDiff_inner_vec (contMDiff_roughLaplacian hX) hX).continuous
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hLHS_int :
      Integrable (fun x ↦ ((Module.finrank ℝ E : ℝ) - 1) * K * ‖X x‖ ^ 2 - divergence I Y x) μ :=
    (hnorm_int.const_mul (((Module.finrank ℝ E : ℝ) - 1) * K)).sub hdivY_int
  have hsum_int :
      Integrable (fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x +
        ⟪cov.roughLaplacian cov X x, X x⟫_ℝ) μ :=
    hlap_int.add hrough_int
  have hRHS_int :
      Integrable (fun x ↦ ((Module.finrank ℝ E : ℝ) - 1) *
        ((1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x +
          ⟪cov.roughLaplacian cov X x, X x⟫_ℝ)) μ :=
    hsum_int.const_mul ((Module.finrank ℝ E : ℝ) - 1)
  have hint_le := integral_mono hLHS_int hRHS_int
    (mul_norm_sq_sub_divergence_le_roughLaplacian hdim hRic hX)
  have hdivY_zero : ∫ x, divergence I Y x ∂μ = 0 :=
    integral_divergence_eq_zero (I := I) (hY.of_le (by simp)) (.of_compactSpace _)
  have hlap_zero : ∫ x, (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x ∂μ = 0 := by
    rw [integral_const_mul,
      integral_laplaceBeltrami_eq_zero (I := I) (hnorm.of_le (by simp)) (.of_compactSpace _),
      mul_zero]
  rw [integral_sub (hnorm_int.const_mul _) hdivY_int, integral_const_mul, hdivY_zero, sub_zero,
    integral_const_mul, integral_add hlap_int hrough_int, hlap_zero, zero_add] at hint_le
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.ofNat_le_cast.mpr hdim
    linarith
  exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hint_le) hdim_pos

/-! ### 5. Coupled $L^2$ Energy Identity and Ricci-Bounded Master Inequality -/

section IntegralIdentities

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Scalar $L^2$ energy identity** for a closed-manifold solution `(f, X)` of
`IsRiemannianHarmonicDivGradSolution`:
`∫ ‖grad f‖² dV + k₁ ∫ f² dV = 2 ∫ ⟪grad f, X⟫ dV`. -/
theorem IsRiemannianHarmonicDivGradSolution.scalar_energy_eq {k₁ k₂ : ℝ} {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    ∫ x, ‖mgradient I f x‖ ^ 2 ∂TauCeti.riemannianVolume I M +
        k₁ * ∫ x, f x ^ 2 ∂TauCeti.riemannianVolume I M =
      2 * ∫ x, ⟪mgradient I f x, X x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hf := hsol.contMDiff_scalar
  have hX := hsol.contMDiff_vec
  have hgreen := integral_mul_laplaceBeltrami (I := I) (hf.of_le (by simp)) (.of_compactSpace f)
    (hf.of_le (by simp))
  simp only [real_inner_self_eq_norm_sq] at hgreen
  have hdivX : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using hX)
  have hf2_int : Integrable (fun x ↦ k₁ * f x ^ 2) μ :=
    (continuous_const.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hfdiv_int : Integrable (fun x ↦ 2 * (f x * divergence I X x)) μ :=
    (continuous_const.mul (hf.continuous.mul hdivX.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpt (x : M) :
      f x * laplaceBeltrami I f x = k₁ * f x ^ 2 + 2 * (f x * divergence I X x) := by
    have hlap : laplaceBeltrami I f x = k₁ * f x + 2 * divergence I X x := by
      linarith [hsol.scalar_eq x]
    rw [hlap]; ring
  have hibp := integral_mul_divergence (I := I) (hf.of_le (by simp)) (.of_compactSpace f)
    (hX.of_le (by simp))
  have hmgrad : (fun x ↦ mvfderiv I f x (X x)) = fun x ↦ ⟪mgradient I f x, X x⟫_ℝ :=
    funext fun x ↦ (inner_mgradient (X x)).symm
  rw [hmgrad] at hibp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hf2_int hfdiv_int,
    integral_const_mul, integral_const_mul, hibp] at hgreen
  linarith

omit [I.Boundaryless] in
/-- **Vector $L^2$ energy identity** for a closed-manifold solution `(f, X)` of
`IsRiemannianHarmonicDivGradSolution`:
`∫ ⟪(∇*∇ X), X⟫ dV + k₂ ∫ ‖X‖² dV = 2 ∫ ⟪grad f, X⟫ dV`. -/
theorem IsRiemannianHarmonicDivGradSolution.vec_energy_eq {k₁ k₂ : ℝ} {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    ∫ x, ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x, X x⟫_ℝ
        ∂TauCeti.riemannianVolume I M +
        k₂ * ∫ x, ‖X x‖ ^ 2 ∂TauCeti.riemannianVolume I M =
      2 * ∫ x, ⟪mgradient I f x, X x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
  let cov := leviCivitaConnection I M
  let μ := TauCeti.riemannianVolume I M
  have hX := hsol.contMDiff_vec
  have hrough_int : Integrable (fun x ↦ ⟪cov.roughLaplacian cov X x, X x⟫_ℝ) μ :=
    (contMDiff_inner_vec (contMDiff_roughLaplacian hX) hX).continuous
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm_int : Integrable (fun x ↦ k₂ * ‖X x‖ ^ 2) μ :=
    (continuous_const.mul (contMDiff_norm_sq_vec hX).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpt (x : M) :
      ⟪cov.roughLaplacian cov X x, X x⟫_ℝ + k₂ * ‖X x‖ ^ 2 = 2 * ⟪mgradient I f x, X x⟫_ℝ := by
    have hv := congrArg (fun v ↦ ⟪v, X x⟫_ℝ) (hsol.vec_eq x)
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, inner_zero_left] at hv
    linarith
  calc
    ∫ x, ⟪cov.roughLaplacian cov X x, X x⟫_ℝ ∂μ + k₂ * ∫ x, ‖X x‖ ^ 2 ∂μ
        = ∫ x, ⟪cov.roughLaplacian cov X x, X x⟫_ℝ ∂μ + ∫ x, k₂ * ‖X x‖ ^ 2 ∂μ := by
            rw [integral_const_mul]
    _ = ∫ x, (⟪cov.roughLaplacian cov X x, X x⟫_ℝ + k₂ * ‖X x‖ ^ 2) ∂μ :=
          (integral_add hrough_int hnorm_int).symm
    _ = ∫ x, 2 * ⟪mgradient I f x, X x⟫_ℝ ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = 2 * ∫ x, ⟪mgradient I f x, X x⟫_ℝ ∂μ := integral_const_mul 2 _

/-- **Exact coupled $L^2$ energy identity** for a closed-manifold solution `(f, X)` of
`IsRiemannianHarmonicDivGradSolution`: completing the square between `grad f` and `2 X` yields
`∫ ‖grad f - 2 X‖² dV + k₁ ∫ f² dV + ∫ ⟪∇*∇ X, X⟫ dV + (k₂ - 4) ∫ ‖X‖² dV = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.coupled_energy_eq {k₁ k₂ : ℝ} {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂TauCeti.riemannianVolume I M +
        k₁ * ∫ x, f x ^ 2 ∂TauCeti.riemannianVolume I M +
        ∫ x, ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x, X x⟫_ℝ
          ∂TauCeti.riemannianVolume I M +
        (k₂ - 4) * ∫ x, ‖X x‖ ^ 2 ∂TauCeti.riemannianVolume I M = 0 := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (n := ∞) (by simpa using hsol.contMDiff_scalar)
  have hX := hsol.contMDiff_vec
  have hgrad_norm_int : Integrable (fun x ↦ ‖mgradient I f x‖ ^ 2) μ :=
    (contMDiff_norm_sq_vec hgrad).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hinner_int : Integrable (fun x ↦ 4 * ⟪mgradient I f x, X x⟫_ℝ) μ :=
    (continuous_const.mul (contMDiff_inner_vec hgrad hX).continuous)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsub_int : Integrable (fun x ↦ ‖mgradient I f x‖ ^ 2 - 4 * ⟪mgradient I f x, X x⟫_ℝ) μ :=
    hgrad_norm_int.sub hinner_int
  have hX_norm_int : Integrable (fun x ↦ 4 * ‖X x‖ ^ 2) μ :=
    (continuous_const.mul (contMDiff_norm_sq_vec hX).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsq_pt (x : M) :
      ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 =
        (‖mgradient I f x‖ ^ 2 - 4 * ⟪mgradient I f x, X x⟫_ℝ) + 4 * ‖X x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_ofNat]; ring
  have hsq_int :
      ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂μ =
        ∫ x, ‖mgradient I f x‖ ^ 2 ∂μ - 4 * ∫ x, ⟪mgradient I f x, X x⟫_ℝ ∂μ +
          4 * ∫ x, ‖X x‖ ^ 2 ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq_pt), integral_add hsub_int hX_norm_int,
      integral_sub hgrad_norm_int hinner_int, integral_const_mul, integral_const_mul]
  linarith [hsol.scalar_energy_eq, hsol.vec_energy_eq]

/-- **Ricci-bounded master $L^2$ energy inequality** for `IsRiemannianHarmonicDivGradSolution`:
on a compact smooth boundaryless Riemannian manifold of dimension `n ≥ 2` with
`Ric_x(v, v) ≥ (n - 1) K ‖v‖²`, every solution `(f, X)` satisfies
`∫ ‖grad f - 2 X‖² dV + k₁ ∫ f² dV + (k₂ + K - 4) ∫ ‖X‖² dV ≤ 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.coupled_energy_le_zero_of_ricci_ge
    {K : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂TauCeti.riemannianVolume I M +
        k₁ * ∫ x, f x ^ 2 ∂TauCeti.riemannianVolume I M +
        (k₂ + K - 4) * ∫ x, ‖X x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤ 0 := by
  linarith [hsol.coupled_energy_eq,
    mul_integral_norm_sq_le_integral_inner_roughLaplacian hdim hRic hsol.contMDiff_vec]

end IntegralIdentities

section VanishingConsequences

variable [I.Boundaryless] [CompactSpace M]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] in
private theorem eq_zero_of_continuous_nonneg_integral_eq_zero [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : M → ℝ} (hφ_cont : Continuous φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_int0 : ∫ x, φ x ∂TauCeti.riemannianVolume I M = 0) :
    ∀ x, φ x = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro x
  by_contra hx
  have hpos : 0 < φ x := lt_of_le_of_ne (hφ_nonneg x) (Ne.symm hx)
  have hlint := TauCeti.lintegral_riemannianVolume_pos (I := I) hφ_cont ⟨x, hpos⟩
  have hφ_int : Integrable φ (TauCeti.riemannianVolume I M) :=
    hφ_cont.integrable_of_hasCompactSupport (.of_compactSpace φ)
  rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (Filter.Eventually.of_forall hφ_nonneg),
    hφ_int0, ENNReal.ofReal_zero] at hlint
  exact lt_irrefl 0 hlint

/-- On a closed smooth Riemannian manifold of dimension `n ≥ 2` with
`Ric_x(v, v) ≥ (n - 1) K ‖v‖²`, if `0 ≤ k₁` and `4 < k₂ + K`, then every solution `(f, X)` of
`IsRiemannianHarmonicDivGradSolution` has `X = 0` and `mgradient I f = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.vec_eq_zero_and_mgradient_eq_zero_of_ricci_ge
    {K : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂K : 4 < k₂ + K) {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    X = 0 ∧ mgradient I f = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hle := hsol.coupled_energy_le_zero_of_ricci_ge hdim hRic
  have h1_nonneg : 0 ≤ ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  have h2_nonneg : 0 ≤ k₁ * ∫ x, f x ^ 2 ∂μ :=
    mul_nonneg hk₁ (integral_nonneg fun x ↦ sq_nonneg _)
  have hX_nonneg : 0 ≤ ∫ x, ‖X x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hX_int0 : ∫ x, ‖X x‖ ^ 2 ∂μ = 0 := by nlinarith
  have hdiff_int0 : ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂μ = 0 := by
    have : 0 ≤ (k₂ + K - 4) * ∫ x, ‖X x‖ ^ 2 ∂μ := mul_nonneg (by linarith) hX_nonneg
    linarith
  have hX_zero_pt := eq_zero_of_continuous_nonneg_integral_eq_zero
    (contMDiff_norm_sq_vec hsol.contMDiff_vec).continuous (fun x ↦ sq_nonneg _) hX_int0
  have hX0 : X = 0 := funext fun x ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hX_zero_pt x))
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (n := ∞) (by simpa using hsol.contMDiff_scalar)
  have h2X : CMDiff ∞ (T% ((2 : ℝ) • X)) :=
    (contMDiff_const (c := (2 : ℝ))).smul_section hsol.contMDiff_vec
  have hdiff_zero_pt := eq_zero_of_continuous_nonneg_integral_eq_zero
    (contMDiff_norm_sq_vec (hgrad.sub_section h2X)).continuous (fun x ↦ sq_nonneg _) hdiff_int0
  refine ⟨hX0, funext fun x ↦ ?_⟩
  have hx := norm_eq_zero.mp (sq_eq_zero_iff.mp (hdiff_zero_pt x))
  rw [hX0] at hx
  simpa using hx

/-- On a closed smooth Riemannian manifold of dimension `n ≥ 2` with
`Ric_x(v, v) ≥ (n - 1) K ‖v‖²`, if `0 < k₁` and `4 ≤ k₂ + K`, then `(f = 0, X = 0)` is the unique
solution of `IsRiemannianHarmonicDivGradSolution`. -/
theorem IsRiemannianHarmonicDivGradSolution.eq_zero_of_ricci_ge
    {K : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂K : 4 ≤ k₂ + K) {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    f = 0 ∧ X = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hle := hsol.coupled_energy_le_zero_of_ricci_ge hdim hRic
  have hdiff_nonneg : 0 ≤ ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hf_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hX_term_nonneg : 0 ≤ (k₂ + K - 4) * ∫ x, ‖X x‖ ^ 2 ∂μ :=
    mul_nonneg (by linarith) (integral_nonneg fun x ↦ sq_nonneg _)
  have hf_int0 : ∫ x, f x ^ 2 ∂μ = 0 := by nlinarith
  have hf_zero_pt := eq_zero_of_continuous_nonneg_integral_eq_zero
    (hsol.contMDiff_scalar.continuous.pow 2) (fun x ↦ sq_nonneg _) hf_int0
  have hf0 : f = 0 := funext fun x ↦ sq_eq_zero_iff.mp (hf_zero_pt x)
  have hdiff_int0 : ∫ x, ‖mgradient I f x - (2 : ℝ) • X x‖ ^ 2 ∂μ = 0 := by
    have hf_term0 : k₁ * ∫ x, f x ^ 2 ∂μ = 0 := by rw [hf_int0, mul_zero]
    linarith
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (n := ∞) (by simpa using hsol.contMDiff_scalar)
  have h2X : CMDiff ∞ (T% ((2 : ℝ) • X)) :=
    (contMDiff_const (c := (2 : ℝ))).smul_section hsol.contMDiff_vec
  have hdiff_zero_pt := eq_zero_of_continuous_nonneg_integral_eq_zero
    (contMDiff_norm_sq_vec (hgrad.sub_section h2X)).continuous (fun x ↦ sq_nonneg _) hdiff_int0
  refine ⟨hf0, funext fun x ↦ ?_⟩
  have hx := norm_eq_zero.mp (sq_eq_zero_iff.mp (hdiff_zero_pt x))
  have hmgrad0 : mgradient I f x = 0 := by
    rw [hf0]
    exact congrFun (mgradient_const (I := I) (c := (0 : ℝ))) x
  rw [Pi.sub_apply, hmgrad0, zero_sub, neg_eq_zero, Pi.smul_apply, smul_eq_zero] at hx
  exact hx.resolve_left two_ne_zero

/-- On a closed smooth Riemannian manifold of dimension `n ≥ 2` with
`Ric_x(v, v) ≥ (n - 1) K ‖v‖²`, if `0 < k₁` and `4 < k₂ + K`, then `(f = 0, X = 0)` is the unique
solution of `IsRiemannianHarmonicDivGradSolution`. -/
theorem IsRiemannianHarmonicDivGradSolution.eq_zero_of_ricci_ge_of_gt
    {K : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂K : 4 < k₂ + K) {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    f = 0 ∧ X = 0 :=
  hsol.eq_zero_of_ricci_ge hdim hRic hk₁ hk₂K.le

end VanishingConsequences

end RiemannianManifold

end Papers.arxiv_2501_07506

end
