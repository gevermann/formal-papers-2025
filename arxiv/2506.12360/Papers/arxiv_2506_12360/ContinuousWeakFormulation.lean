module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12360.AT1Existence
public import Papers.arxiv_2506_12360.SharpCrackModel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous Weak Variational Formulation, Lax–Milgram Well-Posedness, and Unit-Square Sharpness

This module formalizes under standard Lean axioms the decoupled continuous weak variational
sub-problems for the anti-plane displacement $u_n$ and the `AT1` phase field $v_n$ on planar
Sobolev spaces $\mathcal{V} = H^1(\Omega)$:

1. **Continuous weak forms**: `contBilinearA1`, `contLinearL1`, `contBilinearA2`, `contLinearL2`
   (Eqs. `(22)` and `(23a)`–`(23d)`), with `_def`, symmetry, bilinearity, and $H^1$-boundedness.
2. **Displacement Lax–Milgram well-posedness**: `existsUnique_contWeakDisplacement` proving unique
   solvability of $u_n \in \mathcal{V}_f$ against $\varphi \in \mathcal{V}_d$ when
   $\sigma_\partial(\Omega_d) > 0$.
3. **Crack-subspace test mismatch and repaired $\mathcal{V}_c$ well-posedness**:
   `not_exists_contWeakPhase_allTest_unitSquare` (when tested on $H^1(\Omega)$ with non-empty
   interior of $CR$), paired with `existsUnique_contWeakPhase_crackSubspace_of_poincare` and
   `existsUnique_contWeakPhase_crackSubspace_unitSquare` on $\mathcal{V}_c$.
4. **Zero-strain degeneracy and non-constant-strain well-posedness on $H^1(\Omega)$**:
   `not_exists_contWeakPhase_zeroGrad_unitSquare` at $u = 0$, paired with global Peetre /
   Rellich–Kondrachov coercivity (`exists_coercive_contBilinearA2_of_grad_ne_zero`) and
   `existsUnique_contWeakPhase_of_grad_ne_zero` when $0 < \|\nabla u\|_{L^2(\Omega)}$.

## Main declarations

* `Papers.«arxiv-2506.12360».contBilinearA1`, `Papers.«arxiv-2506.12360».contLinearL1`,
  `Papers.«arxiv-2506.12360».contBilinearA2`, `Papers.«arxiv-2506.12360».contLinearL2`.
* `Papers.«arxiv-2506.12360».existsUnique_contWeakDisplacement`.
* `Papers.«arxiv-2506.12360».not_exists_contWeakPhase_allTest_unitSquare`,
  `Papers.«arxiv-2506.12360».existsUnique_contWeakPhase_crackSubspace_of_poincare`,
  `Papers.«arxiv-2506.12360».existsUnique_contWeakPhase_crackSubspace_unitSquare`.
* `Papers.«arxiv-2506.12360».not_exists_contWeakPhase_zeroGrad_unitSquare`,
  `Papers.«arxiv-2506.12360».exists_coercive_contBilinearA2_of_grad_ne_zero`,
  `Papers.«arxiv-2506.12360».existsUnique_contWeakPhase_of_grad_ne_zero`.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`),
Subsection 3.1, lines 404–423 (Equations `(22)` and `(23a)`–`(23d)`).

## Formalization notes

In `arXiv:2506.12360v1` (Subsection 3.1, lines 407 and 416–420):
1. Equations `(23c)`–`(23d)` test $v_n \in \mathcal{V}_c$ against $\forall \phi \in \mathcal{V}$
   instead of $\forall \phi \in \mathcal{V}_c$ (`not_exists_contWeakPhase_allTest_unitSquare` vs.
   `existsUnique_contWeakPhase_crackSubspace_of_poincare`).
2. When $CR = \emptyset$ and $\nabla u = 0$, $\phi \equiv 1$ refutes existence on $H^1(\Omega)$
   (`not_exists_contWeakPhase_zeroGrad_unitSquare`), while $\|\nabla u\|_{L^2} > 0$ restores
   global $H^1(\Omega)$ coercivity (`existsUnique_contWeakPhase_of_grad_ne_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Continuous Weak Variational Forms and Boundedness API -/

/-- Continuous weak displacement bilinear form:
$a_1(u, \varphi; v) = \int_\Omega \mu ((1 - \eta) v^2 + \eta) \langle \nabla u, \nabla \varphi
\rangle \, dx$. -/
def contBilinearA1 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (v u φ : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    μ * degradationWeight η (TauCeti.W1p.value v x) *
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume

/-- Definitional unfolding of `contBilinearA1`. -/
theorem contBilinearA1_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (v u φ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v u φ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        μ * degradationWeight η (TauCeti.W1p.value v x) *
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume := by rfl

/-- Continuous weak displacement linear functional $l_1(\varphi) = 0$, reflecting zero body force
and homogeneous traction outside $\Omega_d$. -/
def contLinearL1 {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (_φ : TauCeti.W1p volume Ω 2) : ℝ := 0

/-- Definitional unfolding of `contLinearL1`. -/
theorem contLinearL1_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    contLinearL1 (Ω := Ω) = fun _ ↦ 0 := by rfl

/-- Evaluation of `contLinearL1` is identically zero. -/
@[simp, grind =]
theorem contLinearL1_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : TauCeti.W1p volume Ω 2) : contLinearL1 φ = 0 := by rfl

/-- Continuous weak phase-field bilinear form:
$a_2(v, \varphi; u, \xi) = \int_\Omega (\mu \|\nabla u\|^2 (1 - \eta) v \varphi +
\tfrac{2 G_c}{c_v} \xi \langle \nabla v, \nabla \varphi \rangle) \, dx$. -/
def contBilinearA2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    (μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x +
      (2 * Gc / cv) * ξ x *
        ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) ∂volume

/-- Definitional unfolding of `contBilinearA2`. -/
theorem contBilinearA2_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u v φ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x +
          (2 * Gc / cv) * ξ x *
            ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) ∂volume := by rfl

/-- Continuous weak phase-field linear functional:
$l_2(\varphi; \xi) = \tfrac{G_c}{c_v} \int_\Omega \frac{\varphi(x)}{\xi(x)} \, dx$. -/
def contLinearL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : TauCeti.W1p volume Ω 2) : ℝ :=
  (Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    TauCeti.W1p.value φ x / ξ x ∂volume

/-- Definitional unfolding of `contLinearL2`. -/
theorem contLinearL2_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : TauCeti.W1p volume Ω 2) :
    contLinearL2 Ω Gc cv ξ φ =
      (Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value φ x / ξ x ∂volume := by rfl

/-- Symmetry of the displacement bilinear form `contBilinearA1` in `(u, φ)`. -/
theorem contBilinearA1_symm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (v u φ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v u φ = contBilinearA1 Ω μ η v φ u := by
  rw [contBilinearA1_def, contBilinearA1_def]; congr 1 with x; rw [real_inner_comm]

/-- Symmetry of the phase-field bilinear form `contBilinearA2` in `(v, φ)`. -/
theorem contBilinearA2_symm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u v φ = contBilinearA2 Ω μ Gc cv η ξ u φ v := by
  rw [contBilinearA2_def, contBilinearA2_def]
  congr 1 with x; rw [real_inner_comm (TauCeti.W1p.gradient v x)]; ring

/-- `contBilinearA1` vanishes when the trial displacement is zero. -/
@[simp]
theorem contBilinearA1_zero_left (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (v φ : TauCeti.W1p volume Ω 2) : contBilinearA1 Ω μ η v 0 φ = 0 := by
  rw [contBilinearA1_def]
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E2 2 (volume.restrict (Ω : Set E2))] with x hx
  rw [hg0, hx]; simp

/-- `contBilinearA1` vanishes when the test function is zero. -/
@[simp]
theorem contBilinearA1_zero_right (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (v u : TauCeti.W1p volume Ω 2) : contBilinearA1 Ω μ η v u 0 = 0 := by
  rw [contBilinearA1_symm, contBilinearA1_zero_left]

/-- Left scalar homogeneity of `contBilinearA1`. -/
theorem contBilinearA1_smul_left (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η c : ℝ)
    (v u φ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v (c • u) φ = c * contBilinearA1 Ω μ η v u φ := by
  rw [contBilinearA1_def, contBilinearA1_def, ← integral_const_mul]
  have hg : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u)] with x hx
  rw [hg, hx, Pi.smul_apply, real_inner_smul_left]; ring

/-- Right scalar homogeneity of `contBilinearA1`. -/
theorem contBilinearA1_smul_right (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η c : ℝ)
    (v u φ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v u (c • φ) = c * contBilinearA1 Ω μ η v u φ := by
  rw [contBilinearA1_symm, contBilinearA1_smul_left, contBilinearA1_symm]

/-- `contBilinearA2` vanishes when the trial phase field is zero. -/
@[simp]
theorem contBilinearA2_zero_left (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u 0 φ = 0 := by
  rw [contBilinearA2_def]
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E2)),
    Lp.coeFn_zero E2 2 (volume.restrict (Ω : Set E2))] with x hval hgrad
  rw [hv0, hg0, hval, hgrad]; simp

/-- `contBilinearA2` vanishes when the test function is zero. -/
@[simp]
theorem contBilinearA2_zero_right (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u v 0 = 0 := by
  rw [contBilinearA2_symm, contBilinearA2_zero_left]

/-- Left scalar homogeneity of `contBilinearA2`. -/
theorem contBilinearA2_smul_left (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u (c • v) φ = c * contBilinearA2 Ω μ Gc cv η ξ u v φ := by
  rw [contBilinearA2_def, contBilinearA2_def, ← integral_const_mul]
  have hg : TauCeti.W1p.gradient (c • v) = c • TauCeti.W1p.gradient v := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_smul_ae c v,
    Lp.coeFn_smul c (TauCeti.W1p.gradient v)] with x hv hg_ae
  rw [hv, Pi.smul_apply, smul_eq_mul, hg, hg_ae, Pi.smul_apply, real_inner_smul_left]; ring

/-- Right scalar homogeneity of `contBilinearA2`. -/
theorem contBilinearA2_smul_right (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u v (c • φ) = c * contBilinearA2 Ω μ Gc cv η ξ u v φ := by
  rw [contBilinearA2_symm, contBilinearA2_smul_left, contBilinearA2_symm]

/-- `contLinearL2` vanishes at zero. -/
@[simp]
theorem contLinearL2_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) : contLinearL2 Ω Gc cv ξ 0 = 0 := by
  rw [contLinearL2_def]
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hint : (∫ x in (Ω : Set E2),
      TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) x / ξ x ∂volume) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E2))] with x hx
    rw [hv0, hx]; simp
  rw [hint, mul_zero]

/-- Scalar homogeneity of `contLinearL2`. -/
theorem contLinearL2_smul (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : TauCeti.W1p volume Ω 2) :
    contLinearL2 Ω Gc cv ξ (c • φ) = c * contLinearL2 Ω Gc cv ξ φ := by
  rw [contLinearL2_def, contLinearL2_def]
  have hcongr : (∫ x in (Ω : Set E2), TauCeti.W1p.value (c • φ) x / ξ x ∂volume) =
      c * ∫ x in (Ω : Set E2), TauCeti.W1p.value φ x / ξ x ∂volume := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_smul_ae c φ] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [hcongr]; ring

section WeightedL2Estimates

private theorem memLp_mulWeight {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure α}
    (a : α → ℝ) (f : Lp F 2 ν) (ha_meas : AEStronglyMeasurable a ν)
    {C : ℝ} (ha_bdd : ∀ᵐ x ∂ν, |a x| ≤ C) : MemLp (fun x ↦ a x • f x) 2 ν := by
  refine MemLp.of_le_mul (Lp.memLp f) (ha_meas.smul (Lp.aestronglyMeasurable f)) (c := C) ?_
  filter_upwards [ha_bdd] with x hx
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

private theorem exists_mulWeightCLM {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure α}
    (a : α → ℝ) (ha_meas : AEStronglyMeasurable a ν)
    {C : ℝ} (hC0 : 0 ≤ C) (ha_bdd : ∀ᵐ x ∂ν, |a x| ≤ C) :
    ∃ M : Lp F 2 ν →L[ℝ] Lp F 2 ν, (∀ f : Lp F 2 ν, ‖M f‖ ≤ C * ‖f‖) ∧
      ∀ f : Lp F 2 ν, (M f : α → F) =ᵐ[ν] fun x ↦ a x • f x := by
  let m (f : Lp F 2 ν) : Lp F 2 ν := (memLp_mulWeight a f ha_meas ha_bdd).toLp (fun x ↦ a x • f x)
  have hm_ae (f : Lp F 2 ν) : (m f : α → F) =ᵐ[ν] fun x ↦ a x • f x :=
    (memLp_mulWeight a f ha_meas ha_bdd).coeFn_toLp
  have hnorm_le (f : Lp F 2 ν) : ‖m f‖ ≤ C * ‖f‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg f)),
      MemLp.norm_toLp_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq f, ← integral_const_mul]
    refine integral_mono_ae ((memLp_mulWeight a f ha_meas ha_bdd).norm.integrable_sq)
      ((Lp.memLp f).norm.integrable_sq.const_mul (C ^ 2)) ?_
    filter_upwards [ha_bdd] with x hx; rw [norm_smul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  let M : Lp F 2 ν →L[ℝ] Lp F 2 ν := LinearMap.mkContinuous
    { toFun := m
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [hm_ae (f + g), Lp.coeFn_add (m f) (m g), hm_ae f, hm_ae g,
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_in, Pi.add_apply, smul_add])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [hm_ae (c • f), Lp.coeFn_smul c (m f), hm_ae f,
          Lp.coeFn_smul c f] with x hcf hsm hf hcf_in
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf, hcf_in, Pi.smul_apply, smul_comm]) }
    C (fun f ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact hnorm_le f)
  exact ⟨M, fun f ↦ by dsimp only [M]; rw [LinearMap.mkContinuous_apply]; exact hnorm_le f,
    fun f ↦ by dsimp only [M]; rw [LinearMap.mkContinuous_apply]; exact hm_ae f⟩

private theorem integrable_and_abs_integral_mul_inner_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ν : Measure α}
    (a : α → ℝ) (ha_meas : AEStronglyMeasurable a ν)
    {C : ℝ} (hC0 : 0 ≤ C) (ha_bdd : ∀ᵐ x ∂ν, |a x| ≤ C) (f g : Lp F 2 ν) :
    Integrable (fun x ↦ a x * ⟪f x, g x⟫_ℝ) ν ∧
      |∫ x, a x * ⟪f x, g x⟫_ℝ ∂ν| ≤ C * ‖f‖ * ‖g‖ := by
  obtain ⟨M, hM_norm, hM_ae⟩ := exists_mulWeightCLM (F := F) a ha_meas hC0 ha_bdd
  have hcongr : (fun x ↦ ⟪M f x, g x⟫_ℝ) =ᵐ[ν] fun x ↦ a x * ⟪f x, g x⟫_ℝ := by
    filter_upwards [hM_ae f] with x hx; rw [hx, real_inner_smul_left]
  refine ⟨(L2.integrable_inner (M f) g).congr hcongr, ?_⟩
  rw [(by rw [L2.inner_def]; exact integral_congr_ae hcongr.symm :
    (∫ x, a x * ⟪f x, g x⟫_ℝ ∂ν) = ⟪M f, g⟫_ℝ)]
  exact (abs_real_inner_le_norm (M f) g).trans
    (mul_le_mul_of_nonneg_right (hM_norm f) (norm_nonneg g))

private theorem abs_degradationWeight_le_of_abs_le_one {η s : ℝ} (hs : |s| ≤ 1) :
    |degradationWeight η s| ≤ |1 - η| + |η| := by
  rw [degradationWeight_def]
  have hsq : s ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr (by simpa using hs : |s| ≤ |1|)
  calc |(1 - η) * s ^ 2 + η| ≤ |(1 - η) * s ^ 2| + |η| := abs_add_le _ _
    _ = |1 - η| * s ^ 2 + |η| := by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    _ ≤ |1 - η| * 1 + |η| := add_le_add (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) le_rfl
    _ = |1 - η| + |η| := by ring

private theorem integrable_and_bound_contBilinearA1 {Ω : Opens E2} (μ η : ℝ)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set E2), |TauCeti.W1p.value v x| ≤ 1)
    (u φ : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ μ * degradationWeight η (TauCeti.W1p.value v x) *
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient φ x⟫_ℝ)
      (volume.restrict (Ω : Set E2)) ∧
      |contBilinearA1 Ω μ η v u φ| ≤
        |μ| * (|1 - η| + |η|) * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient φ‖ := by
  have ha_meas : AEStronglyMeasurable
      (fun x ↦ μ * degradationWeight η (TauCeti.W1p.value v x)) (volume.restrict (Ω : Set E2)) :=
    ((continuous_degradationWeight η).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value v))).const_mul μ
  have ha_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      |μ * degradationWeight η (TauCeti.W1p.value v x)| ≤ |μ| * (|1 - η| + |η|) := by
    filter_upwards [hv] with x hx; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_degradationWeight_le_of_abs_le_one hx) (abs_nonneg μ)
  have h := integrable_and_abs_integral_mul_inner_le _ ha_meas (by positivity) ha_bdd
    (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient φ)
  rwa [← contBilinearA1_def] at h

private theorem integrable_parts_and_bound_contBilinearA2 {Ω : Opens E2} (μ Gc cv η : ℝ)
    {ξ : E2 → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    {u : TauCeti.W1p volume Ω 2} {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ‖TauCeti.W1p.gradient u x‖ ≤ M)
    (v φ : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x +
      (2 * Gc / cv) * ξ x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ)
      (volume.restrict (Ω : Set E2)) ∧
      |contBilinearA2 Ω μ Gc cv η ξ u v φ| ≤
        (|μ| * max M 0 ^ 2 * |1 - η| + |2 * Gc / cv| * max ξMax ξMin) * ‖v‖ * ‖φ‖ := by
  have hβ₁_meas : AEStronglyMeasurable
      (fun x ↦ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η)) (volume.restrict (Ω : Set E2)) :=
    (((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).norm.pow 2).const_mul μ).mul_const
      (1 - η)
  have hβ₁_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      |μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η)| ≤ |μ| * max M 0 ^ 2 * |1 - η| := by
    filter_upwards [hu_grad] with x hx
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖TauCeti.W1p.gradient u x‖)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left M 0)) 2) (abs_nonneg μ))
      (abs_nonneg _)
  have hβ₂_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      |(2 * Gc / cv) * ξ x| ≤ |2 * Gc / cv| * max ξMax ξMin := by
    filter_upwards [hξ_bounds] with x hx; rw [abs_mul, abs_of_pos (hξMin.trans_le hx.1)]
    exact mul_le_mul_of_nonneg_left (hx.2.trans (le_max_left _ _)) (abs_nonneg _)
  have hCξ0 : 0 ≤ max ξMax ξMin := hξMin.le.trans (le_max_right _ _)
  have h1 := integrable_and_abs_integral_mul_inner_le _ hβ₁_meas (by positivity) hβ₁_bdd
    (TauCeti.W1p.value v) (TauCeti.W1p.value φ)
  have h2 := integrable_and_abs_integral_mul_inner_le _
    (hξ_meas.aestronglyMeasurable.const_mul (2 * Gc / cv)) (by positivity) hβ₂_bdd
    (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient φ)
  have h1_eq : (fun x ↦ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        ⟪TauCeti.W1p.value v x, TauCeti.W1p.value φ x⟫_ℝ) =
      fun x ↦ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x := by
    ext x; simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
  rw [h1_eq] at h1; refine ⟨h1.1.add h2.1, ?_⟩
  rw [contBilinearA2_def, integral_add h1.1 h2.1]
  have hb1 := h1.2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v) (by positivity))
      (TauCeti.W1p.norm_value_le φ) (norm_nonneg _) (by positivity))
  have hb2 := h2.2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v) (by positivity))
      (TauCeti.W1p.norm_gradient_le φ) (norm_nonneg _) (by positivity))
  exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

private theorem integrable_and_bound_contLinearL2 {Ω : Opens E2}
    [IsFiniteMeasure (volume.restrict (Ω : Set E2))]
    (Gc cv : ℝ) {ξ : E2 → ℝ} (hξ_meas : Measurable ξ) {ξMin : ℝ} (hξMin : 0 < ξMin)
    (hξ_lo : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ξMin ≤ ξ x) (φ : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ TauCeti.W1p.value φ x / ξ x) (volume.restrict (Ω : Set E2)) ∧
      |contLinearL2 Ω Gc cv ξ φ| ≤
        |Gc / cv| * ξMin⁻¹ * Real.sqrt (volume.real (Ω : Set E2)) * ‖φ‖ := by
  have hinv_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2), |(ξ x)⁻¹| ≤ ξMin⁻¹ := by
    filter_upwards [hξ_lo] with x hx
    rw [abs_of_pos (inv_pos.mpr (hξMin.trans_le hx))]; exact inv_anti₀ hξMin hx
  have h := integrable_and_abs_integral_mul_inner_le _ (hξ_meas.inv).aestronglyMeasurable
    (inv_nonneg.mpr hξMin.le) hinv_bdd (Lp.const 2 (volume.restrict (Ω : Set E2)) (1 : ℝ))
    (TauCeti.W1p.value φ)
  have hcongr : (fun x ↦ (ξ x)⁻¹ *
        ⟪Lp.const 2 (volume.restrict (Ω : Set E2)) (1 : ℝ) x, TauCeti.W1p.value φ x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set E2)] fun x ↦ TauCeti.W1p.value φ x / ξ x := by
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E2)) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply]; simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
  refine ⟨h.1.congr hcongr, ?_⟩
  have hconst_norm : ‖Lp.const 2 (volume.restrict (Ω : Set E2)) (1 : ℝ)‖ =
      Real.sqrt (volume.real (Ω : Set E2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]; congr 1
    have h1 : (∫ x, ‖Lp.const 2 (volume.restrict (Ω : Set E2)) (1 : ℝ) x‖ ^ 2
        ∂volume.restrict (Ω : Set E2)) = ∫ _, (1 : ℝ) ∂volume.restrict (Ω : Set E2) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E2)) (1 : ℝ)] with x hx
      rw [hx, Function.const_apply, norm_one, one_pow]
    rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ,
      Measure.real_def]
  rw [contLinearL2_def, abs_mul, ← integral_congr_ae hcongr]
  have hb := h.2; rw [hconst_norm] at hb
  exact ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le φ) (by positivity))
      (abs_nonneg _))).trans_eq (by ring)

end WeightedL2Estimates

/-- Left additivity of `contBilinearA1` when $|v| \le 1$ a.e. on $\Omega$. -/
theorem contBilinearA1_add_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (μ η : ℝ)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ 1)
    (u₁ u₂ φ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v (u₁ + u₂) φ =
      contBilinearA1 Ω μ η v u₁ φ + contBilinearA1 Ω μ η v u₂ φ := by
  rw [contBilinearA1_def, contBilinearA1_def, contBilinearA1_def,
    ← integral_add (integrable_and_bound_contBilinearA1 μ η hv u₁ φ).1
      (integrable_and_bound_contBilinearA1 μ η hv u₂ φ).1]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u₁) (TauCeti.W1p.gradient u₂)] with x hx
  rw [TauCeti.W1p.gradient_add, hx, Pi.add_apply, inner_add_left]; ring

/-- Right additivity of `contBilinearA1` when $|v| \le 1$ a.e. on $\Omega$. -/
theorem contBilinearA1_add_right {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (μ η : ℝ)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ 1)
    (u φ₁ φ₂ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v u (φ₁ + φ₂) =
      contBilinearA1 Ω μ η v u φ₁ + contBilinearA1 Ω μ η v u φ₂ := by
  rw [contBilinearA1_symm, contBilinearA1_add_left μ η hv φ₁ φ₂ u,
    contBilinearA1_symm Ω μ η v φ₁ u, contBilinearA1_symm Ω μ η v φ₂ u]

/-- Boundedness of `contBilinearA1` under $|v| \le 1$ a.e. on $\Omega$. -/
theorem abs_contBilinearA1_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (μ η : ℝ)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ 1)
    (u φ : TauCeti.W1p volume Ω 2) :
    |contBilinearA1 Ω μ η v u φ| ≤ |μ| * (|1 - η| + |η|) * ‖u‖ * ‖φ‖ :=
  (integrable_and_bound_contBilinearA1 μ η hv u φ).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u) (by positivity))
      (TauCeti.W1p.norm_gradient_le φ) (norm_nonneg _) (by positivity))

/-- Left additivity of `contBilinearA2` under a.e. bounds on $\xi$ and $\|\nabla u\|$. -/
theorem contBilinearA2_add_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (μ Gc cv η : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    {u : TauCeti.W1p volume Ω 2} {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M)
    (v₁ v₂ φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u (v₁ + v₂) φ =
      contBilinearA2 Ω μ Gc cv η ξ u v₁ φ + contBilinearA2 Ω μ Gc cv η ξ u v₂ φ := by
  have hi1 := (integrable_parts_and_bound_contBilinearA2 μ Gc cv η hξ_meas hξMin hξ_bounds
    hu_grad v₁ φ).1
  have hi2 := (integrable_parts_and_bound_contBilinearA2 μ Gc cv η hξ_meas hξMin hξ_bounds
    hu_grad v₂ φ).1
  rw [contBilinearA2_def, contBilinearA2_def, contBilinearA2_def, ← integral_add hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂,
    Lp.coeFn_add (TauCeti.W1p.gradient v₁) (TauCeti.W1p.gradient v₂)] with x hv hg
  rw [hv, Pi.add_apply, TauCeti.W1p.gradient_add, hg, Pi.add_apply, inner_add_left]; ring

/-- Right additivity of `contBilinearA2` under a.e. bounds on $\xi$ and $\|\nabla u\|$. -/
theorem contBilinearA2_add_right {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (μ Gc cv η : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    {u : TauCeti.W1p volume Ω 2} {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M)
    (v φ₁ φ₂ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u v (φ₁ + φ₂) =
      contBilinearA2 Ω μ Gc cv η ξ u v φ₁ + contBilinearA2 Ω μ Gc cv η ξ u v φ₂ := by
  rw [contBilinearA2_symm, contBilinearA2_add_left μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad,
    contBilinearA2_symm Ω μ Gc cv η ξ u φ₁ v, contBilinearA2_symm Ω μ Gc cv η ξ u φ₂ v]

/-- Boundedness of `contBilinearA2` on $H^1(\Omega) \times H^1(\Omega)$ under a.e. bounds on
$\xi$ and $\|\nabla u\|$. -/
theorem abs_contBilinearA2_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (μ Gc cv η : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    {u : TauCeti.W1p volume Ω 2} {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M)
    (v φ : TauCeti.W1p volume Ω 2) :
    |contBilinearA2 Ω μ Gc cv η ξ u v φ| ≤
      (|μ| * max M 0 ^ 2 * |1 - η| + |2 * Gc / cv| * max ξMax ξMin) * ‖v‖ * ‖φ‖ :=
  (integrable_parts_and_bound_contBilinearA2 μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad v φ).2

/-- Additivity of `contLinearL2` on finite-measure domains when $0 < \xi_{\min} \le \xi$ a.e. -/
theorem contLinearL2_add {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (Gc cv : ℝ) {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin : ℝ}
    (hξMin : 0 < ξMin)
    (hξ_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), ξMin ≤ ξ x)
    (φ₁ φ₂ : TauCeti.W1p volume Ω 2) :
    contLinearL2 Ω Gc cv ξ (φ₁ + φ₂) =
      contLinearL2 Ω Gc cv ξ φ₁ + contLinearL2 Ω Gc cv ξ φ₂ := by
  have h1 := (integrable_and_bound_contLinearL2 Gc cv hξ_meas hξMin hξ_lo φ₁).1
  have h2 := (integrable_and_bound_contLinearL2 Gc cv hξ_meas hξMin hξ_lo φ₂).1
  rw [contLinearL2_def, contLinearL2_def, contLinearL2_def, ← mul_add, ← integral_add h1 h2]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_add_ae φ₁ φ₂] with x hx; rw [hx, Pi.add_apply, add_div]

/-- Boundedness of `contLinearL2` on $H^1(\Omega)$ on finite-measure domains when
$0 < \xi_{\min} \le \xi$ a.e. -/
theorem abs_contLinearL2_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (Gc cv : ℝ) {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin : ℝ}
    (hξMin : 0 < ξMin)
    (hξ_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), ξMin ≤ ξ x)
    (φ : TauCeti.W1p volume Ω 2) :
    |contLinearL2 Ω Gc cv ξ φ| ≤ |Gc / cv| * ξMin⁻¹ *
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) * ‖φ‖ :=
  (integrable_and_bound_contLinearL2 Gc cv hξ_meas hξMin hξ_lo φ).2

section BundledVariationalCLMs

private theorem isCoercive_subspace_of_sq_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (W : Submodule ℝ E)
    (B_full : E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ w : E, w ∈ W → c * ‖w‖ ^ 2 ≤ B_full w w) :
    IsCoercive (B_full.bilinearComp W.subtypeL W.subtypeL) := by
  refine ⟨c, hc, fun w ↦ ?_⟩
  have h1 : c * ‖w‖ * ‖w‖ = c * ‖(w : E)‖ ^ 2 := by rw [Submodule.norm_coe]; ring
  have h2 : (B_full.bilinearComp W.subtypeL W.subtypeL) w w = B_full w.1 w.1 := by
    rw [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply]
  exact h1.trans_le ((h w.1 w.2).trans_eq h2.symm)

private theorem existsUnique_iff {α : Type*} {p q : α → Prop}
    (hpq : ∀ x, p x ↔ q x) (h : ∃! x, p x) : ∃! x, q x := by
  obtain ⟨x, hx, huniq⟩ := h; exact ⟨x, (hpq x).mp hx, fun y hy ↦ huniq y ((hpq y).mpr hy)⟩

private theorem existsUnique_subspace_inhom {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E) [CompleteSpace W]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (f : E) {c : ℝ} (hc : 0 < c) (h : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ B w w) :
    ∃! u : E, u - f ∈ W ∧ ∀ φ ∈ W, B u φ = 0 := by
  obtain ⟨w₀, hw₀, hw₀_uniq⟩ :=
    (isCoercive_subspace_of_sq_le W B hc h).existsUnique_forall_eq (-(B f).comp W.subtypeL)
  refine ⟨w₀.1 + f, ⟨by simpa only [add_sub_cancel_right] using w₀.2, fun φ hφ ↦ ?_⟩, ?_⟩
  · have htest := hw₀ ⟨φ, hφ⟩
    rw [ContinuousLinearMap.bilinearComp_apply, neg_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Submodule.subtypeL_apply] at htest
    rw [map_add, add_apply, htest, neg_add_cancel]
  · rintro u' ⟨hu'_mem, hu'_eq⟩
    have hval : u' - f = w₀.1 := congrArg Subtype.val (hw₀_uniq ⟨u' - f, hu'_mem⟩ fun ψ ↦ by
      rw [ContinuousLinearMap.bilinearComp_apply, neg_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, Submodule.subtypeL_apply, map_sub,
        sub_apply, hu'_eq ψ.1 ψ.2, zero_sub])
    rw [← sub_add_cancel u' f, hval]

private theorem existsUnique_subspace_hom {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E) [CompleteSpace W]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : StrongDual ℝ E) {c : ℝ} (hc : 0 < c)
    (h : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ B w w) : ∃! v : E, v ∈ W ∧ ∀ φ ∈ W, B v φ = ℓ φ := by
  obtain ⟨w₀, hw₀, hw₀_uniq⟩ :=
    (isCoercive_subspace_of_sq_le W B hc h).existsUnique_forall_eq (ℓ.comp W.subtypeL)
  refine ⟨w₀.1, ⟨w₀.2, fun φ hφ ↦ ?_⟩, ?_⟩
  · simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using hw₀ ⟨φ, hφ⟩
  · rintro v' ⟨hv'_mem, hv'_eq⟩
    refine congrArg Subtype.val (hw₀_uniq ⟨v', hv'_mem⟩ fun ψ ↦ ?_)
    simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using hv'_eq ψ.1 ψ.2

private theorem isCoercive_of_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ w : V, c * ‖w‖ ^ 2 ≤ B w w) :
    IsCoercive B := ⟨c, hc, fun w ↦ (by ring : c * ‖w‖ * ‖w‖ = c * ‖w‖ ^ 2).trans_le (h w)⟩

private theorem mul_sq_le_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ c) :
    a ^ 2 * b ^ 2 ≤ c ^ 2 := by simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg ha hb) h 2

private theorem sq_le_mul_sq {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ a * b) :
    c ^ 2 ≤ a ^ 2 * b ^ 2 := by simpa only [mul_pow] using pow_le_pow_left₀ hc h 2

private theorem min_mul_add_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min a b * (x + y) ≤ a * x + b * y := by
  linarith [mul_le_mul_of_nonneg_right (min_le_left a b) hx,
    mul_le_mul_of_nonneg_right (min_le_right a b) hy]

private theorem max_sq_le_add_sq (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg a)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg b)

private theorem exists_contBilinearA1CLM {Ω : Opens E2} (μ η : ℝ) {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set E2), |TauCeti.W1p.value v x| ≤ 1) :
    ∃ B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ,
      ∀ u φ, B u φ = contBilinearA1 Ω μ η v u φ :=
  ⟨LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (contBilinearA1 Ω μ η v) (contBilinearA1_add_left μ η hv)
      (fun c u φ ↦ contBilinearA1_smul_left Ω μ η c v u φ) (contBilinearA1_add_right μ η hv)
      (fun c u φ ↦ contBilinearA1_smul_right Ω μ η c v u φ))
    (|μ| * (|1 - η| + |η|)) (fun u φ ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]; exact abs_contBilinearA1_le μ η hv u φ),
    fun u φ ↦ by rw [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]⟩

private theorem exists_contBilinearA2CLM {Ω : Opens E2} (μ Gc cv η : ℝ)
    {ξ : E2 → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    {u : TauCeti.W1p volume Ω 2} {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ‖TauCeti.W1p.gradient u x‖ ≤ M) :
    ∃ B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ,
      ∀ v φ, B v φ = contBilinearA2 Ω μ Gc cv η ξ u v φ :=
  ⟨LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (contBilinearA2 Ω μ Gc cv η ξ u)
      (contBilinearA2_add_left μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad)
      (fun c v φ ↦ contBilinearA2_smul_left Ω μ Gc cv η c ξ u v φ)
      (contBilinearA2_add_right μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad)
      (fun c v φ ↦ contBilinearA2_smul_right Ω μ Gc cv η c ξ u v φ))
    (|μ| * max M 0 ^ 2 * |1 - η| + |2 * Gc / cv| * max ξMax ξMin) (fun v φ ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      exact abs_contBilinearA2_le μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad v φ),
    fun v φ ↦ by rw [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]⟩

private theorem exists_contLinearL2CLM {Ω : Opens E2}
    [IsFiniteMeasure (volume.restrict (Ω : Set E2))]
    (Gc cv : ℝ) {ξ : E2 → ℝ} (hξ_meas : Measurable ξ) {ξMin : ℝ} (hξMin : 0 < ξMin)
    (hξ_lo : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ξMin ≤ ξ x) :
    ∃ ℓ : StrongDual ℝ (TauCeti.W1p volume Ω 2), ∀ φ, ℓ φ = contLinearL2 Ω Gc cv ξ φ :=
  ⟨LinearMap.mkContinuous
    { toFun := contLinearL2 Ω Gc cv ξ, map_add' := contLinearL2_add Gc cv hξ_meas hξMin hξ_lo
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, smul_eq_mul]; exact contLinearL2_smul Ω Gc cv c ξ φ }
    (|Gc / cv| * ξMin⁻¹ * Real.sqrt (volume.real (Ω : Set E2)))
    (fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs]; exact abs_contLinearL2_le Gc cv hξ_meas hξMin hξ_lo φ),
    fun φ ↦ LinearMap.mkContinuous_apply _ _ _ φ⟩

end BundledVariationalCLMs

/-! ### Section 2: Continuous Displacement Sub-Problem Lax–Milgram Well-Posedness -/

/-- **Lax–Milgram well-posedness of the continuous weak displacement sub-problem.** On any
connected bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^2$ with Dirichlet boundary
$\Omega_d$ of positive surface measure $\sigma_\partial(\Omega_d) > 0$, shear modulus $\mu > 0$,
residual stiffness $0 < \eta \le 1$, phase field $v \in H^1(\Omega)$ satisfying $|v| \le 1$ a.e.
on $\Omega$, and Dirichlet lift $f \in H^1(\Omega)$, there exists a unique $u_n \in \mathcal{V}_f$
solving $a_1(u_n, \varphi; v) = l_1(\varphi)$ for every $\varphi \in \mathcal{V}_d$. -/
theorem existsUnique_contWeakDisplacement
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Ωd : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩd : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Ωd)
    {μ η : ℝ} (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (v : TauCeti.W1p volume Ω 2)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ 1)
    (f : TauCeti.W1p volume Ω 2) :
    ∃! u_n : TauCeti.W1p volume Ω 2,
      u_n ∈ contInhomDirichletSet hΩ Ωd f ∧
        ∀ φ ∈ contDirichletSubspace hΩ Ωd,
          contBilinearA1 Ω μ η v u_n φ = contLinearL1 φ := by
  obtain ⟨B_full, hB_full⟩ := exists_contBilinearA1CLM μ η hv
  obtain ⟨Cp, hCp_pos, hCp⟩ :=
    TauCeti.PDE.exists_poincare_scalarMixedDirichlet (by decide : 0 < 2) hΩ hconn hΩd
  have hsol := existsUnique_subspace_inhom (contDirichletSubspace hΩ Ωd) B_full f
    (c := μ * η * Cp) (by positivity) fun w hw ↦ by
      have hgrad_lower : μ * η * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ contBilinearA1 Ω μ η v w w := by
        rw [contBilinearA1_def, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          ← integral_const_mul (μ * η)]
        refine integral_mono_ae
          (((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).const_mul (μ * η))
          (integrable_and_bound_contBilinearA1 μ η hv w w).1 ?_
        filter_upwards [] with x
        rw [real_inner_self_eq_norm_sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_degradationWeight hη1 _) hμ.le) (sq_nonneg _)
      have hw_mem : w ∈ TauCeti.PDE.scalarMixedDirichletSubmodule (by decide : 0 < 2) hΩ Ωd := by
        rwa [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff, ← mem_contDirichletSubspace_iff]
      exact ((by ring : μ * η * Cp * ‖w‖ ^ 2 = μ * η * (Cp * ‖w‖ ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left (hCp w hw_mem) (by positivity))).trans
        (hgrad_lower.trans_eq (hB_full w w).symm)
  refine existsUnique_iff (fun u_n ↦ and_congr ?_ (forall₂_congr fun φ _ ↦ ?_)) hsol
  · rw [contInhomDirichletSet_def, mem_ofPred_eq]
  · rw [hB_full, contLinearL1_apply]

/-! ### Section 3: Crack-Subspace Test Mismatch and Repaired `\mathcal{V}_c` Well-Posedness -/

section UnitSquareGeometry

private theorem isBounded_unitSquareOpens :
    Bornology.IsBounded (unitSquareOpens : Set E2) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
  rw [mem_unitSquareOpens_coe_iff] at hx
  rw [← sq_le_sq₀ (norm_nonneg x) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hx0 := hx.1; have hx1 := hx.2
  simp only [mem_Ioo] at hx0 hx1; nlinarith

private theorem convex_unitSquareOpens : Convex ℝ (unitSquareOpens : Set E2) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquareOpens_coe_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · refine ⟨⟨by nlinarith [hx.1.1, hy.1.1, mul_nonneg hb hy.1.1.le], ?_⟩,
        ⟨by nlinarith [hx.2.1, hy.2.1, mul_nonneg hb hy.2.1.le], ?_⟩⟩
    · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1.2 ha_pos)
        (mul_le_mul_of_nonneg_left hy.1.2.le hb)]
    · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 ha_pos)
        (mul_le_mul_of_nonneg_left hy.2.2.le hb)]

private instance instIsFiniteMeasureUnitSquareOpens :
    IsFiniteMeasure (volume.restrict (unitSquareOpens : Set E2)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquareOpens.measure_lt_top⟩

private theorem center_mem_unitSquareOpens :
    WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∈ (unitSquareOpens : Set E2) := by
  rw [mem_unitSquareOpens_coe_iff]; simp [mem_Ioo]; norm_num

private theorem exists_crack_ball_unitSquareOpens {vPrev : E2 → ℝ} (hvPrev : Continuous vPrev)
    {tol : ℝ} (htol : vPrev (WithLp.toLp 2 ![1 / 2, 1 / 2]) < tol) :
    ∃ δ : ℝ, 0 < δ ∧ ball (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) δ ⊆ (unitSquareOpens : Set E2) ∧
      ∀ w ∈ contCrackSubspace unitSquareOpens
          (crackSublevelSet (unitSquareOpens : Set E2) vPrev tol),
        ∀ᵐ x ∂volume.restrict (ball (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) δ),
          TauCeti.W1p.value w x = 0 := by
  let x₀ : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
    (unitSquareOpens.isOpen.inter (isOpen_lt hvPrev continuous_const)) x₀
    ⟨center_mem_unitSquareOpens, htol⟩
  have hball_Ω : ball x₀ δ ⊆ (unitSquareOpens : Set E2) := fun _ hx ↦ (hδ_sub hx).1
  have hball_CR : ball x₀ δ ⊆ crackSublevelSet (unitSquareOpens : Set E2) vPrev tol := fun _ hx ↦
    (mem_crackSublevelSet_iff _ _ _ _).mpr ⟨subset_closure (hδ_sub hx).1, (hδ_sub hx).2⟩
  have hCR_meas : MeasurableSet (crackSublevelSet (unitSquareOpens : Set E2) vPrev tol) := by
    rw [crackSublevelSet_def]
    exact isClosed_closure.measurableSet.inter (isOpen_lt hvPrev continuous_const).measurableSet
  refine ⟨δ, hδ_pos, hball_Ω, fun w hw ↦ ?_⟩
  refine ae_restrict_of_ae_restrict_of_subset (subset_inter hball_CR hball_Ω) ?_
  rw [← Measure.restrict_restrict hCR_meas]
  exact (mem_contCrackSubspace_iff unitSquareOpens _ w).mp hw

private theorem contLinearL2_unitSquareOpens_pos_of_ball {Gc cv : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv)
    {ξ : E2 → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set E2), ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (φ : TauCeti.W1p volume unitSquareOpens 2) {x₀ : E2} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ (unitSquareOpens : Set E2)) {ψ : E2 → ℝ} (hψ_meas : Measurable ψ)
    (hφ_ae : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set E2), TauCeti.W1p.value φ x = ψ x)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_le : ∀ x, ψ x ≤ 1) (hψ_ball : ∀ x ∈ ball x₀ r, ψ x = 1) :
    0 < contLinearL2 unitSquareOpens Gc cv ξ φ := by
  rw [contLinearL2_def]; refine mul_pos (div_pos hGc hcv) ?_
  let S : Set E2 := ball x₀ r
  have hcongr : (fun x ↦ TauCeti.W1p.value φ x / ξ x) =ᵐ[
      volume.restrict (unitSquareOpens : Set E2)] fun x ↦ ψ x / ξ x := by
    filter_upwards [hφ_ae] with x hx; rw [hx]
  rw [integral_congr_ae hcongr]
  have hint : Integrable (fun x ↦ ψ x / ξ x) (volume.restrict (unitSquareOpens : Set E2)) := by
    refine (integrable_const (1 / ξMin)).mono' ((hψ_meas.div hξ_meas).aestronglyMeasurable) ?_
    filter_upwards [hξ_bounds] with x hx
    have hξx : 0 < ξ x := hξMin.trans_le hx.1
    rw [Real.norm_of_nonneg (div_nonneg (hψ_nn x) hξx.le)]
    exact (div_le_div_of_nonneg_right (hψ_le x) hξx.le).trans
      (one_div_le_one_div_of_le hξMin hx.1)
  have hnn : 0 ≤ᵐ[volume.restrict (unitSquareOpens : Set E2)] fun x ↦ ψ x / ξ x := by
    filter_upwards [hξ_bounds] with x hx; exact div_nonneg (hψ_nn x) (hξMin.trans_le hx.1).le
  have hsub_int : (∫ x in S, ψ x / ξ x ∂volume.restrict (unitSquareOpens : Set E2)) ≤
      ∫ x, ψ x / ξ x ∂volume.restrict (unitSquareOpens : Set E2) := by
    simpa only [Measure.restrict_univ] using
      setIntegral_mono_set (by rwa [IntegrableOn, Measure.restrict_univ])
        (ae_restrict_of_ae hnn) (Eventually.of_forall (subset_univ S))
  have hrest_eq : (volume.restrict (unitSquareOpens : Set E2)).restrict S =
      volume.restrict S := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_self_of_subset_left hball]
  have hS_pos : 0 < volume S := Metric.measure_ball_pos volume x₀ hr
  have hS_bounds : ∀ᵐ x ∂volume.restrict S, ξMin ≤ ξ x ∧ ξ x ≤ ξMax :=
    ae_restrict_of_ae_restrict_of_subset hball hξ_bounds
  have hξMax_pos : 0 < ξMax := by
    have : NeBot (ae (volume.restrict S)) :=
      ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hS_pos.ne')
    obtain ⟨x, hx⟩ := hS_bounds.exists; exact hξMin.trans_le (hx.1.trans hx.2)
  have hlower_S : volume.real S * (1 / ξMax) ≤ ∫ x in S, ψ x / ξ x ∂volume := by
    have hconst_int : (∫ _ in S, (1 / ξMax : ℝ) ∂volume) = volume.real S * (1 / ξMax) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst_int]
    have hint_S : Integrable (fun x ↦ ψ x / ξ x) (volume.restrict S) := by
      rw [← hrest_eq]; exact hint.integrableOn
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine integral_mono_ae (integrable_const _) hint_S ?_
    filter_upwards [hS_bounds, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxS
    rw [hψ_ball x hxS]; exact one_div_le_one_div_of_le (hξMin.trans_le hx.1) hx.2
  rw [hrest_eq] at hsub_int
  exact (mul_pos (ENNReal.toReal_pos hS_pos.ne' measure_ball_lt_top.ne)
    (one_div_pos.mpr hξMax_pos)).trans_le (hlower_S.trans hsub_int)

end UnitSquareGeometry

/-- **Counterexample to testing the crack-constrained phase-field problem against all of
$H^1(\Omega)$.** On `unitSquareOpens`, whenever $v_{\mathrm{prev}}(1/2, 1/2) < \mathrm{tol}$, no
$v_n \in \mathcal{V}_c$ can satisfy $a_2(v_n, \varphi) = l_2(\varphi)$ against all unconstrained
$\varphi \in H^1(\Omega)$. -/
theorem not_exists_contWeakPhase_allTest_unitSquare
    {Gc cv : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (μ η : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ)
    {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (u : TauCeti.W1p volume unitSquareOpens 2)
    {vPrev : EuclideanSpace ℝ (Fin 2) → ℝ} (hvPrev : Continuous vPrev)
    {tol : ℝ} (htol : vPrev (WithLp.toLp 2 ![1 / 2, 1 / 2]) < tol) :
    ¬ ∃ v_n : TauCeti.W1p volume unitSquareOpens 2,
      v_n ∈ contCrackSubspace unitSquareOpens
          (crackSublevelSet (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) vPrev tol) ∧
        ∀ φ : TauCeti.W1p volume unitSquareOpens 2,
          contBilinearA2 unitSquareOpens μ Gc cv η ξ u v_n φ =
            contLinearL2 unitSquareOpens Gc cv ξ φ := by
  rintro ⟨v_n, hv_n, hvar⟩
  let x₀ : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  obtain ⟨δ, hδ_pos, hball_Ω, hzero_ball⟩ := exists_crack_ball_unitSquareOpens hvPrev htol
  let B : Opens E2 := ⟨ball x₀ δ, isOpen_ball⟩
  have hv_B : ∀ᵐ x ∂volume.restrict (B : Set E2), TauCeti.W1p.value v_n x = 0 :=
    hzero_ball v_n hv_n
  have hg_B : ∀ᵐ x ∂volume.restrict (B : Set E2), TauCeti.W1p.gradient v_n x = 0 :=
    TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (hball_Ω : B ≤ unitSquareOpens) hv_B
  have hv_on_B : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set E2),
      x ∈ ball x₀ δ → TauCeti.W1p.value v_n x = 0 ∧ TauCeti.W1p.gradient v_n x = 0 := by
    have hv' := (ae_restrict_iff' isOpen_ball.measurableSet).mp hv_B
    have hg' := (ae_restrict_iff' isOpen_ball.measurableSet).mp hg_B
    exact ae_restrict_of_ae (hv'.mp (hg'.mono fun x hgx hvx hxB ↦ ⟨hvx hxB, hgx hxB⟩))
  let ψ : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  obtain ⟨φ, hφ_val, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitSquareOpens) (p := 2) isOpen_univ
      (ψ.contDiff (n := 1)).contDiffOn isBounded_unitSquareOpens.isCompact_closure
      subset_closure (subset_univ _)
  have hφ_val_off : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set E2),
      x ∉ closedBall x₀ (δ / 2) → TauCeti.W1p.value φ x = 0 := by
    filter_upwards [hφ_val] with x hx hx_not
    rw [hx]; exact ψ.zero_of_le_dist (not_le.mp (hx_not ∘ mem_closedBall.mpr)).le
  have hφ_grad_off : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set E2),
      x ∉ closedBall x₀ (δ / 2) → TauCeti.W1p.gradient φ x = 0 :=
    TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed isClosed_closedBall hφ_val_off
  have hLHS_zero : contBilinearA2 unitSquareOpens μ Gc cv η ξ u v_n φ = 0 := by
    rw [contBilinearA2_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hv_on_B, hφ_val_off, hφ_grad_off] with x hvB hφv hφg
    by_cases hxB : x ∈ ball x₀ δ
    · obtain ⟨hv0, hg0⟩ := hvB hxB; rw [hv0, hg0]; simp
    · have hxK : x ∉ closedBall x₀ (δ / 2) := fun hxK ↦
        hxB (closedBall_subset_ball (by linarith) hxK)
      rw [hφv hxK, hφg hxK]; simp
  have hRHS_pos : 0 < contLinearL2 unitSquareOpens Gc cv ξ φ :=
    contLinearL2_unitSquareOpens_pos_of_ball hGc hcv hξ_meas hξMin hξ_bounds φ (r := δ / 4)
      (by positivity) ((ball_subset_ball (by linarith)).trans hball_Ω) ψ.continuous.measurable
      hφ_val ψ.nonneg' (fun _ ↦ ψ.le_one)
      (fun _ hxS ↦ ψ.one_of_mem_closedBall (ball_subset_closedBall hxS))
  linarith [hvar φ]

/-- **Repaired Lax–Milgram well-posedness of the continuous weak phase-field sub-problem on
$\mathcal{V}_c$.** When tested against $\varphi \in \mathcal{V}_c =
\mathrm{contCrackSubspace}\ \Omega\ CR$ on a finite-measure open domain $\Omega$ where
$\mathcal{V}_c$ satisfies a Poincaré bound $\|w\|_{H^1} \le C_P \|\nabla w\|_{L^2}$, there exists a
unique $v_n \in \mathcal{V}_c$ solving $a_2(v_n, \varphi) = l_2(\varphi)$ for all
$\varphi \in \mathcal{V}_c$. -/
theorem existsUnique_contWeakPhase_crackSubspace_of_poincare
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (CR : Set (EuclideanSpace ℝ (Fin 2)))
    {μ Gc cv η : ℝ} (hμ : 0 ≤ μ) (hη1 : η ≤ 1)
    (hGc : 0 < Gc) (hcv : 0 < cv)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ)
    {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (u : TauCeti.W1p volume Ω 2) {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M)
    (hPoincare : ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ w ∈ contCrackSubspace Ω CR, ‖w‖ ≤ Cp * ‖TauCeti.W1p.gradient w‖) :
    ∃! v_n : TauCeti.W1p volume Ω 2,
      v_n ∈ contCrackSubspace Ω CR ∧
        ∀ φ ∈ contCrackSubspace Ω CR,
          contBilinearA2 Ω μ Gc cv η ξ u v_n φ = contLinearL2 Ω Gc cv ξ φ := by
  have hξ_lo : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ξMin ≤ ξ x := hξ_bounds.mono fun _ hx ↦ hx.1
  obtain ⟨B_full, hB_full⟩ := exists_contBilinearA2CLM μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad
  obtain ⟨ℓ_full, hℓ_full⟩ := exists_contLinearL2CLM Gc cv hξ_meas hξMin hξ_lo
  obtain ⟨Cp, hCp0, hCp⟩ := hPoincare
  have hCp'_pos : 0 < Cp + 1 := by linarith
  have hsol := existsUnique_subspace_hom (contCrackSubspace Ω CR) B_full ℓ_full
    (c := (2 * Gc / cv) * ξMin / (Cp + 1) ^ 2) (by positivity) fun w hw ↦ by
      have hi := (integrable_parts_and_bound_contBilinearA2 μ Gc cv η hξ_meas hξMin hξ_bounds
        hu_grad w w).1
      have hgrad_lower : (2 * Gc / cv) * ξMin * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤
          contBilinearA2 Ω μ Gc cv η ξ u w w := by
        rw [contBilinearA2_def, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          ← integral_const_mul ((2 * Gc / cv) * ξMin)]
        refine integral_mono_ae
          (((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).const_mul
            ((2 * Gc / cv) * ξMin)) hi ?_
        filter_upwards [hξ_lo] with x hx
        rw [real_inner_self_eq_norm_sq]
        have hreact_nn : 0 ≤ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
            TauCeti.W1p.value w x * TauCeti.W1p.value w x := by
          rw [mul_assoc _ (TauCeti.W1p.value w x), ← sq]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg hμ (sq_nonneg _)) (sub_nonneg.mpr hη1)) (sq_nonneg _)
        have hdiff_le : (2 * Gc / cv) * ξMin * ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
            (2 * Gc / cv) * ξ x * ‖TauCeti.W1p.gradient w x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (sq_nonneg _)
        linarith
      have hw_poinc : ‖w‖ ≤ (Cp + 1) * ‖TauCeti.W1p.gradient w‖ :=
        (hCp w hw).trans (by rw [add_one_mul]; exact le_add_of_nonneg_right (norm_nonneg _))
      have hw_sq : ‖w‖ ^ 2 / (Cp + 1) ^ 2 ≤ ‖TauCeti.W1p.gradient w‖ ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hCp'_pos), mul_comm _ ((Cp + 1) ^ 2)]
        exact sq_le_mul_sq (norm_nonneg w) hw_poinc
      exact ((by ring : ((2 * Gc / cv) * ξMin / (Cp + 1) ^ 2) * ‖w‖ ^ 2 =
          (2 * Gc / cv) * ξMin * (‖w‖ ^ 2 / (Cp + 1) ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left hw_sq (by positivity))).trans
        (hgrad_lower.trans_eq (hB_full w w).symm)
  exact existsUnique_iff
    (fun _ ↦ and_congr_right' (forall₂_congr fun φ _ ↦ by rw [hB_full, hℓ_full])) hsol

/-- **Unit-square specialization of `existsUnique_contWeakPhase_crackSubspace_of_poincare`**:
whenever $v_{\mathrm{prev}}(1/2, 1/2) < \mathrm{tol}$, Poincaré–Wirtinger discharges `hPoincare`
automatically on `unitSquareOpens`, yielding unique solvability on $\mathcal{V}_c$. -/
theorem existsUnique_contWeakPhase_crackSubspace_unitSquare
    {μ Gc cv η : ℝ} (hμ : 0 ≤ μ) (hη1 : η ≤ 1)
    (hGc : 0 < Gc) (hcv : 0 < cv)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ)
    {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (u : TauCeti.W1p volume unitSquareOpens 2) {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M)
    {vPrev : EuclideanSpace ℝ (Fin 2) → ℝ} (hvPrev : Continuous vPrev)
    {tol : ℝ} (htol : vPrev (WithLp.toLp 2 ![1 / 2, 1 / 2]) < tol) :
    let CR := crackSublevelSet (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) vPrev tol
    ∃! v_n : TauCeti.W1p volume unitSquareOpens 2,
      v_n ∈ contCrackSubspace unitSquareOpens CR ∧
        ∀ φ ∈ contCrackSubspace unitSquareOpens CR,
          contBilinearA2 unitSquareOpens μ Gc cv η ξ u v_n φ =
            contLinearL2 unitSquareOpens Gc cv ξ φ := by
  intro CR
  let x₀ : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  obtain ⟨δ, hδ_pos, hS_Ω, hzero_ball⟩ := exists_crack_ball_unitSquareOpens hvPrev htol
  let S : Set E2 := ball x₀ δ
  have hS_ne : volume S ≠ 0 := (Metric.measure_ball_pos volume x₀ hδ_pos).ne'
  let Cpw : ℝ := volume.real (ball (0 : E2) 1) *
    Metric.diam (unitSquareOpens : Set E2) ^ (Module.finrank ℝ E2 + 1) / volume.real S
  have hCpw0 : 0 ≤ Cpw := div_nonneg
    (mul_nonneg measureReal_nonneg (pow_nonneg Metric.diam_nonneg _)) measureReal_nonneg
  refine existsUnique_contWeakPhase_crackSubspace_of_poincare CR hμ hη1 hGc hcv hξ_meas hξMin
    hξ_bounds u hu_grad ⟨Cpw + 1, by positivity, fun w hw ↦ ?_⟩
  have havg_zero : (⨍ y in S, TauCeti.W1p.value w y ∂volume) = 0 := by
    rw [setAverage_eq, integral_congr_ae (hzero_ball w hw), integral_zero, smul_zero]
  have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex (p := 2) (by simp)
    convex_unitSquareOpens isBounded_unitSquareOpens isOpen_ball.measurableSet.nullMeasurableSet
    hS_Ω hS_ne w
  rw [havg_zero] at hpw
  have heq : eLpNorm (fun x ↦ TauCeti.W1p.value w x - 0) 2
      (volume.restrict (unitSquareOpens : Set E2)) = ‖TauCeti.W1p.value w‖ₑ := by
    simp_rw [sub_zero]; exact (Lp.eNorm_def (TauCeti.W1p.value w)).symm
  rw [heq, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCpw0] at hpw
  have hval_le : ‖TauCeti.W1p.value w‖ ≤ Cpw * ‖TauCeti.W1p.gradient w‖ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCpw0 (norm_nonneg _))).mp hpw
  calc ‖w‖ ≤ ‖TauCeti.W1p.value w‖ + ‖TauCeti.W1p.gradient w‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient w
    _ ≤ Cpw * ‖TauCeti.W1p.gradient w‖ + ‖TauCeti.W1p.gradient w‖ := add_le_add hval_le le_rfl
    _ = (Cpw + 1) * ‖TauCeti.W1p.gradient w‖ := by ring

/-! ### Section 4: Zero-Strain Degeneracy and Non-Constant-Strain Well-Posedness -/

/-- **Counterexample to unconstrained $H^1(\Omega)$ phase-field solvability at zero strain
$u = 0$.** On `unitSquareOpens` with $u = 0$, testing with $\varphi \equiv 1$ gives
$a_2(v_n, 1) = 0 < l_2(1)$, so no $v_n \in H^1(\Omega)$ solves the unconstrained weak phase-field
equation. -/
theorem not_exists_contWeakPhase_zeroGrad_unitSquare
    {Gc cv : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (μ η : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ)
    {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax) :
    ¬ ∃ v_n : TauCeti.W1p volume unitSquareOpens 2,
      ∀ φ : TauCeti.W1p volume unitSquareOpens 2,
        contBilinearA2 unitSquareOpens μ Gc cv η ξ 0 v_n φ =
          contLinearL2 unitSquareOpens Gc cv ξ φ := by
  rintro ⟨v_n, hvar⟩
  let φ : TauCeti.W1p volume unitSquareOpens 2 := TauCeti.W1p.const 1
  have hLHS_zero : contBilinearA2 unitSquareOpens μ Gc cv η ξ 0 v_n φ = 0 := by
    rw [contBilinearA2_def]
    have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume unitSquareOpens 2) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    have hgφ : TauCeti.W1p.gradient φ = 0 := TauCeti.W1p.gradient_const 1
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero E2 2 (volume.restrict (unitSquareOpens : Set E2))] with x hx
    rw [hg0, hgφ, hx]; simp
  let x₀ : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  obtain ⟨δ, hδ_pos, hball_Ω⟩ := Metric.isOpen_iff.mp unitSquareOpens.isOpen x₀
    center_mem_unitSquareOpens
  have hφ_ae : ∀ᵐ x ∂volume.restrict (unitSquareOpens : Set E2), TauCeti.W1p.value φ x = 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitSquareOpens : Set E2)) 1
  have hRHS_pos : 0 < contLinearL2 unitSquareOpens Gc cv ξ φ :=
    contLinearL2_unitSquareOpens_pos_of_ball hGc hcv hξ_meas hξMin hξ_bounds φ hδ_pos hball_Ω
      measurable_const hφ_ae (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
  linarith [hvar φ]

private theorem exists_gradWeightedValueCLM {Ω : Opens E2}
    (u : TauCeti.W1p volume Ω 2) {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ‖TauCeti.W1p.gradient u x‖ ≤ M) :
    ∃ Su : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)),
      ∀ w : TauCeti.W1p volume Ω 2,
        ‖Su w‖ ^ 2 = ∫ x in (Ω : Set E2),
          ‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2 ∂volume ∧
        Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2)
          (volume.restrict (Ω : Set E2)) := by
  have hgu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      |‖TauCeti.W1p.gradient u x‖| ≤ max M 0 := by
    filter_upwards [hu_grad] with x hx
    rw [abs_of_nonneg (norm_nonneg _)]; exact hx.trans (le_max_left M 0)
  obtain ⟨Mul, _, hMul_ae⟩ := exists_mulWeightCLM (F := ℝ)
    (fun x ↦ ‖TauCeti.W1p.gradient u x‖)
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).norm (le_max_right M 0) hgu_bdd
  refine ⟨Mul.comp TauCeti.W1p.valueL, fun w ↦ ?_⟩
  have hae : (fun x ↦ ‖(Mul.comp TauCeti.W1p.valueL) w x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set E2)]
      fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
    filter_upwards [hMul_ae (TauCeti.W1p.value w)] with x hx
    rw [hx, norm_smul, mul_pow, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  refine ⟨?_, (Lp.memLp ((Mul.comp TauCeti.W1p.valueL) w)).norm.integrable_sq.congr hae⟩
  rw [← Lp.integral_norm_sq_eq_norm_sq]; exact integral_congr_ae hae

private theorem exists_sq_le_add_sq_of_compact_estimate {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (T₁ : E →L[ℝ] F₁) (T₂ : E →L[ℝ] F₂) {K : E →L[ℝ] G}
    (hK : IsCompactOperator K) (hbound : ∀ x : E, ‖x‖ ≤ ‖T₂ x‖ + ‖K x‖)
    (hker : ∀ x : E, T₁ x = 0 → T₂ x = 0 → x = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : E, c₀ ^ 2 * ‖x‖ ^ 2 ≤ ‖T₁ x‖ ^ 2 + ‖T₂ x‖ ^ 2 := by
  have hb : ∀ x : E, ‖x‖ ≤ 1 * ‖(T₁.prod T₂) x‖ + ‖K x‖ := fun x ↦ by
    rw [one_mul, ContinuousLinearMap.prod_apply, Prod.norm_def]
    exact (hbound x).trans (add_le_add (le_max_right _ _) le_rfl)
  have hdisj : Disjoint (T₁.prod T₂).ker (⊤ : Submodule ℝ E) := by
    rw [Submodule.disjoint_def]; intro x hx _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at hx
    exact hker x hx.1 hx.2
  obtain ⟨c₀, hc₀, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (T₁.prod T₂) hK hb (M := ⊤) isClosed_univ hdisj
  refine ⟨c₀, hc₀, fun x ↦ ?_⟩
  refine (mul_sq_le_sq hc₀.le (norm_nonneg x) (hlin x Submodule.mem_top)).trans ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]; exact max_sq_le_add_sq _ _

private theorem eq_zero_of_gradWeighted_and_gradient_eq_zero {Ω : Opens E2}
    (hconn : IsPreconnected (Ω : Set E2))
    (u : TauCeti.W1p volume Ω 2) (hu_pos : 0 < ‖TauCeti.W1p.gradient u‖)
    (Su : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)))
    (hSu : ∀ w : TauCeti.W1p volume Ω 2,
      ‖Su w‖ ^ 2 = ∫ x in (Ω : Set E2),
        ‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2 ∂volume)
    (w : TauCeti.W1p volume Ω 2) (hSu0 : Su w = 0)
    (hgradL0 : TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) w = 0) : w = 0 := by
  have hgrad0 : TauCeti.W1p.gradient w = 0 := by rwa [TauCeti.W1p.gradientL_apply] at hgradL0
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
  have hcongr : (fun x ↦ c ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set E2)]
      fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2 := by
    filter_upwards [hc] with x hx; rw [hx, mul_comm]
  have hSu_sq0 : ‖Su w‖ ^ 2 = 0 := by rw [hSu0, norm_zero, sq, zero_mul]
  have hsq_zero : c ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 = 0 :=
    ((congrArg (c ^ 2 * ·)
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm).trans
      ((integral_const_mul _ _).symm.trans
        ((integral_congr_ae hcongr).trans (hSu w).symm))).trans hSu_sq0
  have hc0 : c = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_zero).resolve_right (sq_pos_of_pos hu_pos).ne')
  refine TauCeti.W1p.ext_value ?_
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_zero, TauCeti.W1p.valueL_apply]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hc] with x hx; rw [hx, hc0]; rfl

private theorem exists_peetre_gradWeighted_lower_bound {Ω : Opens E2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set E2)) (hconn : IsPreconnected (Ω : Set E2))
    (u : TauCeti.W1p volume Ω 2) (hu_pos : 0 < ‖TauCeti.W1p.gradient u‖)
    (Su : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)))
    (hSu : ∀ w : TauCeti.W1p volume Ω 2,
      ‖Su w‖ ^ 2 = ∫ x in (Ω : Set E2),
        ‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2 ∂volume) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : TauCeti.W1p volume Ω 2,
      c₀ ^ 2 * ‖w‖ ^ 2 ≤ ‖Su w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  obtain ⟨c₀, hc₀, h⟩ := exists_sq_le_add_sq_of_compact_estimate Su
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (TauCeti.PDE.isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain Nat.zero_lt_two hΩ)
    (fun w ↦ by
      rw [add_comm, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
      exact TauCeti.W1p.norm_le_norm_value_add_norm_gradient w)
    (eq_zero_of_gradWeighted_and_gradient_eq_zero hconn u hu_pos Su hSu)
  exact ⟨c₀, hc₀, fun w ↦ (h w).trans_eq
    (congrArg (fun g ↦ ‖Su w‖ ^ 2 + ‖g‖ ^ 2) (TauCeti.W1p.gradientL_apply w))⟩

/-- **Global $H^1(\Omega)$ coercivity of `contBilinearA2` for non-constant displacement** via
Rellich–Kondrachov compactness (`isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain`) and
Peetre's compact-error estimate whenever $0 < \|\nabla u\|_{L^2(\Omega)}$. -/
theorem exists_coercive_contBilinearA2_of_grad_ne_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {μ Gc cv η : ℝ} (hμ : 0 < μ) (hη1 : η < 1) (hGc : 0 < Gc) (hcv : 0 < cv)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (u : TauCeti.W1p volume Ω 2) (hu_pos : 0 < ‖TauCeti.W1p.gradient u‖) {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ w : TauCeti.W1p volume Ω 2, c * ‖w‖ ^ 2 ≤ contBilinearA2 Ω μ Gc cv η ξ u w w := by
  obtain ⟨Su, hSu⟩ := exists_gradWeightedValueCLM u hu_grad
  obtain ⟨c₀, hc₀_pos, hpeetre⟩ :=
    exists_peetre_gradWeighted_lower_bound hΩ hconn u hu_pos Su fun w ↦ (hSu w).1
  let γ : ℝ := min (μ * (1 - η)) ((2 * Gc / cv) * ξMin)
  have hγ_pos : 0 < γ := lt_min (mul_pos hμ (sub_pos.mpr hη1)) (by positivity)
  refine ⟨γ * c₀ ^ 2, by positivity, fun w ↦ ?_⟩
  have hA2_lower : γ * (‖Su w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2) ≤
      contBilinearA2 Ω μ Gc cv η ξ u w w := by
    refine (min_mul_add_le (sq_nonneg ‖Su w‖) (sq_nonneg ‖TauCeti.W1p.gradient w‖)).trans ?_
    have hi := (integrable_parts_and_bound_contBilinearA2 μ Gc cv η hξ_meas hξMin hξ_bounds
      hu_grad w w).1
    have hi_lhs1 := (hSu w).2.const_mul (μ * (1 - η))
    have hi_lhs2 :=
      ((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).const_mul ((2 * Gc / cv) * ξMin)
    have hlhs_eq : μ * (1 - η) * ‖Su w‖ ^ 2 +
          (2 * Gc / cv) * ξMin * ‖TauCeti.W1p.gradient w‖ ^ 2 =
        ∫ x in (Ω : Set E2), (μ * (1 - η) *
            (‖TauCeti.W1p.gradient u x‖ ^ 2 * (TauCeti.W1p.value w x) ^ 2) +
          (2 * Gc / cv) * ξMin * ‖TauCeti.W1p.gradient w x‖ ^ 2) ∂volume :=
      (congrArg₂ (· + ·)
        ((congrArg (μ * (1 - η) * ·) (hSu w).1).trans (integral_const_mul _ _).symm)
        ((congrArg ((2 * Gc / cv) * ξMin * ·)
          (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w).symm).trans
          (integral_const_mul _ _).symm)).trans (integral_add hi_lhs1 hi_lhs2).symm
    refine hlhs_eq.trans_le ((integral_mono_ae (hi_lhs1.add hi_lhs2) hi ?_).trans_eq
      (contBilinearA2_def Ω μ Gc cv η ξ u w w).symm)
    have hreord (a b c d : ℝ) : a * c * (b ^ 2 * d ^ 2) = a * b ^ 2 * c * d * d := by ring
    filter_upwards [hξ_bounds] with x hx
    refine add_le_add (le_of_eq (hreord μ _ (1 - η) _)) ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.1 (by positivity)) (sq_nonneg _)).trans_eq
      (congrArg ((2 * Gc / cv) * ξ x * ·)
        (real_inner_self_eq_norm_sq (TauCeti.W1p.gradient w x)).symm)
  exact ((mul_assoc γ (c₀ ^ 2) (‖w‖ ^ 2)).trans_le
    (mul_le_mul_of_nonneg_left (hpeetre w) hγ_pos.le)).trans hA2_lower

/-- **Non-constant-strain Lax–Milgram well-posedness of the unconstrained continuous weak
phase-field sub-problem.** On any connected bounded Lipschitz domain $\Omega \subseteq
\mathbb{R}^2$, if $0 < \|\nabla u\|_{L^2(\Omega)}$ and $\|\nabla u(x)\| \le M$ a.e., there exists
a unique $v_n \in H^1(\Omega)$ solving $a_2(v_n, \varphi) = l_2(\varphi)$ for every
$\varphi \in H^1(\Omega)$. -/
theorem existsUnique_contWeakPhase_of_grad_ne_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {μ Gc cv η : ℝ} (hμ : 0 < μ) (hη1 : η < 1) (hGc : 0 < Gc) (hcv : 0 < cv)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ_meas : Measurable ξ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (u : TauCeti.W1p volume Ω 2) (hu_pos : 0 < ‖TauCeti.W1p.gradient u‖) {M : ℝ}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient u x‖ ≤ M) :
    ∃! v_n : TauCeti.W1p volume Ω 2,
      ∀ φ : TauCeti.W1p volume Ω 2,
        contBilinearA2 Ω μ Gc cv η ξ u v_n φ = contLinearL2 Ω Gc cv ξ φ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E2)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hξ_lo : ∀ᵐ x ∂volume.restrict (Ω : Set E2), ξMin ≤ ξ x := hξ_bounds.mono fun _ hx ↦ hx.1
  obtain ⟨B, hB_eq⟩ := exists_contBilinearA2CLM μ Gc cv η hξ_meas hξMin hξ_bounds hu_grad
  obtain ⟨ℓ, hℓ_eq⟩ := exists_contLinearL2CLM Gc cv hξ_meas hξMin hξ_lo
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_coercive_contBilinearA2_of_grad_ne_zero hΩ hconn
    hμ hη1 hGc hcv hξ_meas hξMin hξ_bounds u hu_pos hu_grad
  have hB_coerc : IsCoercive B :=
    isCoercive_of_sq_le hc_pos fun w ↦ (hcoerc w).trans_eq (hB_eq w w).symm
  exact existsUnique_iff (fun _ ↦ forall_congr' fun φ ↦ by rw [hB_eq, hℓ_eq])
    (hB_coerc.existsUnique_forall_eq ℓ)

end Papers.arxiv_2506_12360
end
end
