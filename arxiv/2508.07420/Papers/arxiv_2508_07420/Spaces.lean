module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Functional Spaces, Poincaré Inequality, and Difference Quotients (`arXiv:2508.07420`, §2.1)

This module formalizes the canonical Sobolev and Bochner-Lebesgue spaces, the Dirichlet Poincaré
inequality, dual norm on $H^{-1}(\Omega)$, elementary algebraic identities, Young's inequality,
and mean-value properties of scalar difference quotients from Section 2.1 of Javed, Mitra, and Pop
(`arXiv:2508.07420v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.L2Space`, `L1Space`, `H1Space`, `H10Space`, `HMinusOneSpace`,
  `VSpace`, `ZSpace`: canonical function spaces $L^2(\Omega)$, $L^1(\Omega)$, $H^1(\Omega)$,
  $H^1_0(\Omega)$, $H^{-1}(\Omega)$, $\mathcal{V} = L^2(\Omega) \times H^1_0(\Omega)$, and
  $\mathcal{Z} = L^2(\Omega) \times L^2(\Omega) \times H^1_0(\Omega)$.
* `Papers.arxiv_2508_07420.norm_h10Value_le_domainDiam_mul_norm_h10Grad`,
  `exists_poincare_const`: Dirichlet Poincaré inequality on $H^1_0(\Omega)$.
* `Papers.arxiv_2508_07420.sub_mul_self_eq_half`, `sub_mul_right_eq_half`,
  `mul_le_weighted_sq_half`: elementary identities and Young's inequality used in the energy
  analysis.
* `Papers.arxiv_2508_07420.diffQuot`: difference quotient $\rho[t, v]$ and mean-value bounds.

## Source correspondence

* `main.tex:362-393`: functional spaces, norms, Poincaré inequality, and
  algebraic inequalities.
* `main.tex:741-746, 1011-1018`: scalar difference quotients and Lipschitz-derivative deviation
  bounds.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 2.1: Functional Spaces, Projections, and Basic Inequalities -/

section Spaces

variable {d : ℕ}

/-- Restricted Lebesgue measure on an open domain $\Omega \subseteq \mathbb{R}^d$. -/
noncomputable abbrev DomainMeasure (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Square-integrable scalar fields $L^2(\Omega)$. -/
noncomputable abbrev L2Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 2 (DomainMeasure Ω)

/-- Square-integrable vector fields $L^2(\Omega; \mathbb{R}^d)$. -/
noncomputable abbrev L2VecSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp (EuclideanSpace ℝ (Fin d)) 2 (DomainMeasure Ω)

/-- Integrable scalar fields $L^1(\Omega)$. -/
noncomputable abbrev L1Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 1 (DomainMeasure Ω)

/-- First-order Hilbert Sobolev space $H^1(\Omega) = W^{1,2}(\Omega)$. -/
noncomputable abbrev H1Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  W1p volume Ω 2

/-- Homogeneous Dirichlet Sobolev space $H^1_0(\Omega) = W^{1,2}_0(\Omega)$. -/
noncomputable abbrev H10Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  W1p0 volume Ω 2

/-- Topological dual space $H^{-1}(\Omega) = (H^1_0(\Omega))^*$. -/
noncomputable abbrev HMinusOneSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  StrongDual ℝ (H10Space Ω)

/-- Paired Hilbert space $\mathcal{V} = L^2(\Omega) \times H^1_0(\Omega)$ (`eq:V`). -/
noncomputable abbrev VSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  WithLp 2 (L2Space Ω × H10Space Ω)

/-- Compositional Hilbert space $\mathcal{Z} = L^2(\Omega) \times L^2(\Omega) \times H^1_0(\Omega)$
(`eq:Z`). -/
noncomputable abbrev ZSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  WithLp 2 (L2Space Ω × VSpace Ω)

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Continuous linear embedding $H^1_0(\Omega) \to L^2(\Omega)$ sending $w$ to its $L^2$ value. -/
noncomputable def h10ValueL : H10Space Ω →L[ℝ] L2Space Ω :=
  W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)

/-- Underlying $L^2(\Omega)$ function of $w \in H^1_0(\Omega)$. -/
noncomputable def h10Value (w : H10Space Ω) : L2Space Ω :=
  h10ValueL w

theorem h10Value_def (w : H10Space Ω) :
    h10Value w = W1p.value (w : H1Space Ω) := by
  unfold h10Value h10ValueL
  exact W1p0.valueL_apply w

@[simp]
theorem h10ValueL_apply (w : H10Space Ω) : h10ValueL w = h10Value w := by
  unfold h10Value; rfl

@[simp]
theorem h10Value_zero : h10Value (0 : H10Space Ω) = 0 := by
  unfold h10Value; exact map_zero h10ValueL

@[simp]
theorem h10Value_add (w₁ w₂ : H10Space Ω) :
    h10Value (w₁ + w₂) = h10Value w₁ + h10Value w₂ := by
  unfold h10Value; exact map_add h10ValueL w₁ w₂

@[simp]
theorem h10Value_sub (w₁ w₂ : H10Space Ω) :
    h10Value (w₁ - w₂) = h10Value w₁ - h10Value w₂ := by
  unfold h10Value; exact map_sub h10ValueL w₁ w₂

@[simp]
theorem h10Value_neg (w : H10Space Ω) :
    h10Value (-w) = -h10Value w := by
  unfold h10Value; exact map_neg h10ValueL w

@[simp]
theorem h10Value_smul (c : ℝ) (w : H10Space Ω) :
    h10Value (c • w) = c • h10Value w := by
  unfold h10Value; exact map_smul h10ValueL c w

/-- Continuous linear weak-gradient operator $\nabla : H^1_0(\Omega) \to L^2(\Omega; \mathbb{R}^d)$.
-/
noncomputable def h10GradL : H10Space Ω →L[ℝ] L2VecSpace Ω :=
  (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
    (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

/-- Weak gradient $\nabla w \in L^2(\Omega; \mathbb{R}^d)$ of $w \in H^1_0(\Omega)$. -/
noncomputable def h10Grad (w : H10Space Ω) : L2VecSpace Ω :=
  h10GradL w

theorem h10Grad_def (w : H10Space Ω) :
    h10Grad w = W1p.gradient (w : H1Space Ω) := by
  unfold h10Grad h10GradL
  exact W1p.gradientL_apply (w : H1Space Ω)

@[simp]
theorem h10GradL_apply (w : H10Space Ω) : h10GradL w = h10Grad w := by
  unfold h10Grad; rfl

@[simp]
theorem h10Grad_zero : h10Grad (0 : H10Space Ω) = 0 := by
  unfold h10Grad; exact map_zero h10GradL

@[simp]
theorem h10Grad_add (w₁ w₂ : H10Space Ω) :
    h10Grad (w₁ + w₂) = h10Grad w₁ + h10Grad w₂ := by
  unfold h10Grad; exact map_add h10GradL w₁ w₂

@[simp]
theorem h10Grad_sub (w₁ w₂ : H10Space Ω) :
    h10Grad (w₁ - w₂) = h10Grad w₁ - h10Grad w₂ := by
  unfold h10Grad; exact map_sub h10GradL w₁ w₂

@[simp]
theorem h10Grad_neg (w : H10Space Ω) :
    h10Grad (-w) = -h10Grad w := by
  unfold h10Grad; exact map_neg h10GradL w

@[simp]
theorem h10Grad_smul (c : ℝ) (w : H10Space Ω) :
    h10Grad (c • w) = c • h10Grad w := by
  unfold h10Grad; exact map_smul h10GradL c w

/-- Squared $H^1(\Omega)$ norm identity $\|w\|_{H^1}^2 = \|w\|_{L^2}^2 + \|\nabla w\|_{L^2}^2$. -/
theorem norm_h10_sq_eq (w : H10Space Ω) :
    ‖w‖ ^ 2 = ‖h10Value w‖ ^ 2 + ‖h10Grad w‖ ^ 2 := by
  rw [h10Value_def, h10Grad_def]
  exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : H1Space Ω)

theorem norm_h10Value_le (w : H10Space Ω) : ‖h10Value w‖ ≤ ‖w‖ := by
  rw [h10Value_def]
  exact W1p.norm_value_le (w : H1Space Ω)

theorem norm_h10Grad_le (w : H10Space Ω) : ‖h10Grad w‖ ≤ ‖w‖ := by
  rw [h10Grad_def]
  exact W1p.norm_gradient_le (w : H1Space Ω)

/-- Pair constructor for $\mathcal{V} = L^2(\Omega) \times H^1_0(\Omega)$. -/
@[expose] noncomputable def mkV (s : L2Space Ω) (w : H10Space Ω) : VSpace Ω :=
  WithLp.toLp 2 (s, w)

/-- First component projection $\mathcal{V} \to L^2(\Omega)$. -/
@[expose] noncomputable def vS (v : VSpace Ω) : L2Space Ω :=
  (WithLp.ofLp v).1

/-- Second component projection $\mathcal{V} \to H^1_0(\Omega)$. -/
@[expose] noncomputable def vW (v : VSpace Ω) : H10Space Ω :=
  (WithLp.ofLp v).2

/-- Continuous linear first projection $\mathcal{V} \toL[\mathbb{R}] L^2(\Omega)$. -/
noncomputable def vSL : VSpace Ω →L[ℝ] L2Space Ω :=
  (ContinuousLinearMap.fst ℝ (L2Space Ω) (H10Space Ω)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Space Ω) (H10Space Ω)).toContinuousLinearMap

/-- Continuous linear second projection $\mathcal{V} \toL[\mathbb{R}] H^1_0(\Omega)$. -/
noncomputable def vWL : VSpace Ω →L[ℝ] H10Space Ω :=
  (ContinuousLinearMap.snd ℝ (L2Space Ω) (H10Space Ω)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Space Ω) (H10Space Ω)).toContinuousLinearMap

@[simp] theorem vSL_apply (v : VSpace Ω) : vSL v = vS v := by unfold vSL vS; rfl
@[simp] theorem vWL_apply (v : VSpace Ω) : vWL v = vW v := by unfold vWL vW; rfl
@[simp] theorem vS_mkV (s : L2Space Ω) (w : H10Space Ω) : vS (mkV s w) = s := rfl
@[simp] theorem vW_mkV (s : L2Space Ω) (w : H10Space Ω) : vW (mkV s w) = w := rfl
@[simp] theorem mkV_vS_vW (v : VSpace Ω) : mkV (vS v) (vW v) = v := rfl
@[simp] theorem vS_zero : vS (0 : VSpace Ω) = 0 := rfl
@[simp] theorem vW_zero : vW (0 : VSpace Ω) = 0 := rfl
@[simp] theorem vS_add (v₁ v₂ : VSpace Ω) : vS (v₁ + v₂) = vS v₁ + vS v₂ := rfl
@[simp] theorem vW_add (v₁ v₂ : VSpace Ω) : vW (v₁ + v₂) = vW v₁ + vW v₂ := rfl
@[simp] theorem vS_sub (v₁ v₂ : VSpace Ω) : vS (v₁ - v₂) = vS v₁ - vS v₂ := rfl
@[simp] theorem vW_sub (v₁ v₂ : VSpace Ω) : vW (v₁ - v₂) = vW v₁ - vW v₂ := rfl
@[simp] theorem vS_neg (v : VSpace Ω) : vS (-v) = -vS v := rfl
@[simp] theorem vW_neg (v : VSpace Ω) : vW (-v) = -vW v := rfl
@[simp] theorem vS_smul (c : ℝ) (v : VSpace Ω) : vS (c • v) = c • vS v := rfl
@[simp] theorem vW_smul (c : ℝ) (v : VSpace Ω) : vW (c • v) = c • vW v := rfl

theorem ext_vSpace {v₁ v₂ : VSpace Ω} (hs : vS v₁ = vS v₂) (hw : vW v₁ = vW v₂) :
    v₁ = v₂ := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext hs hw

theorem norm_vSpace_sq (v : VSpace Ω) :
    ‖v‖ ^ 2 = ‖vS v‖ ^ 2 + ‖vW v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 v

/-- Triple constructor for $\mathcal{Z} = L^2(\Omega) \times L^2(\Omega) \times H^1_0(\Omega)$. -/
@[expose] noncomputable def mkZ (s u : L2Space Ω) (w : H10Space Ω) : ZSpace Ω :=
  WithLp.toLp 2 (s, mkV u w)

/-- First ($s$) component of a triple in $\mathcal{Z}$. -/
@[expose] noncomputable def zS (z : ZSpace Ω) : L2Space Ω :=
  (WithLp.ofLp z).1

/-- Second ($u$) component of a triple in $\mathcal{Z}$. -/
@[expose] noncomputable def zU (z : ZSpace Ω) : L2Space Ω :=
  vS (WithLp.ofLp z).2

/-- Third ($w$) component of a triple in $\mathcal{Z}$. -/
@[expose] noncomputable def zW (z : ZSpace Ω) : H10Space Ω :=
  vW (WithLp.ofLp z).2

@[simp] theorem zS_mkZ (s u : L2Space Ω) (w : H10Space Ω) : zS (mkZ s u w) = s := rfl
@[simp] theorem zU_mkZ (s u : L2Space Ω) (w : H10Space Ω) : zU (mkZ s u w) = u := rfl
@[simp] theorem zW_mkZ (s u : L2Space Ω) (w : H10Space Ω) : zW (mkZ s u w) = w := rfl
@[simp] theorem mkZ_zS_zU_zW (z : ZSpace Ω) : mkZ (zS z) (zU z) (zW z) = z := rfl
@[simp] theorem zS_zero : zS (0 : ZSpace Ω) = 0 := rfl
@[simp] theorem zU_zero : zU (0 : ZSpace Ω) = 0 := rfl
@[simp] theorem zW_zero : zW (0 : ZSpace Ω) = 0 := rfl
@[simp] theorem zS_add (z₁ z₂ : ZSpace Ω) : zS (z₁ + z₂) = zS z₁ + zS z₂ := rfl
@[simp] theorem zU_add (z₁ z₂ : ZSpace Ω) : zU (z₁ + z₂) = zU z₁ + zU z₂ := rfl
@[simp] theorem zW_add (z₁ z₂ : ZSpace Ω) : zW (z₁ + z₂) = zW z₁ + zW z₂ := rfl
@[simp] theorem zS_sub (z₁ z₂ : ZSpace Ω) : zS (z₁ - z₂) = zS z₁ - zS z₂ := rfl
@[simp] theorem zU_sub (z₁ z₂ : ZSpace Ω) : zU (z₁ - z₂) = zU z₁ - zU z₂ := rfl
@[simp] theorem zW_sub (z₁ z₂ : ZSpace Ω) : zW (z₁ - z₂) = zW z₁ - zW z₂ := rfl

theorem ext_zSpace {z₁ z₂ : ZSpace Ω} (hs : zS z₁ = zS z₂) (hu : zU z₁ = zU z₂)
    (hw : zW z₁ = zW z₂) : z₁ = z₂ := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext hs (ext_vSpace hu hw)

theorem norm_zSpace_sq (z : ZSpace Ω) :
    ‖z‖ ^ 2 = ‖zS z‖ ^ 2 + ‖zU z‖ ^ 2 + ‖zW z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_vSpace_sq]
  change ‖zS z‖ ^ 2 + (‖zU z‖ ^ 2 + ‖zW z‖ ^ 2) = ‖zS z‖ ^ 2 + ‖zU z‖ ^ 2 + ‖zW z‖ ^ 2
  ring

theorem tendsto_zSpace_iff {ι : Type*} {l : Filter ι} {seq : ι → ZSpace Ω} {z : ZSpace Ω} :
    Tendsto seq l (nhds z) ↔
      Tendsto (fun i ↦ zS (seq i)) l (nhds (zS z)) ∧
      Tendsto (fun i ↦ zU (seq i)) l (nhds (zU z)) ∧
      Tendsto (fun i ↦ zW (seq i)) l (nhds (zW z)) := by
  let e1 := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Space Ω) (VSpace Ω)
  let e2 := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Space Ω) (H10Space Ω)
  constructor
  · intro h
    have hp1 : Tendsto (fun i ↦ e1 (seq i)) l (nhds (e1 z)) := e1.continuous.tendsto z |>.comp h
    rw [Prod.tendsto_iff] at hp1
    have hp2 : Tendsto (fun i ↦ e2 (e1 (seq i)).2) l (nhds (e2 (e1 z).2)) :=
      e2.continuous.tendsto (e1 z).2 |>.comp hp1.2
    rw [Prod.tendsto_iff] at hp2
    exact ⟨hp1.1, hp2.1, hp2.2⟩
  · rintro ⟨hS, hU, hW⟩
    have hp2 : Tendsto (fun i ↦ e2.symm (zU (seq i), zW (seq i))) l
        (nhds (e2.symm (zU z, zW z))) :=
      (e2.symm.continuous.tendsto _).comp (hU.prodMk_nhds hW)
    have hp1 : Tendsto (fun i ↦ e1.symm (zS (seq i), e2.symm (zU (seq i), zW (seq i)))) l
        (nhds (e1.symm (zS z, e2.symm (zU z, zW z)))) :=
      (e1.symm.continuous.tendsto _).comp (hS.prodMk_nhds hp2)
    exact hp1

/-- Diameter $h_\Omega = \mathrm{diam}(\Omega)$ of the spatial domain $\Omega$. -/
noncomputable def domainDiam (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d)))

theorem domainDiam_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    domainDiam Ω = Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  unfold domainDiam; rfl

theorem domainDiam_nonneg : 0 ≤ domainDiam Ω := by
  rw [domainDiam_def]; exact Metric.diam_nonneg

/-- Every nonempty bounded open domain in $\mathbb{R}^d$ ($d \ge 1$) has strictly positive
diameter $h_\Omega > 0$. -/
theorem domainDiam_pos [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < domainDiam Ω := by
  rw [domainDiam_def]
  obtain ⟨x, hx⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖e₀ i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hsum, Real.sqrt_one]
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • e₀
  have hdist : dist x y = r / 2 := by
    rw [dist_eq_norm, show x - y = -(r / 2) • e₀ by module,
      norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
  have hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    apply hball
    rw [Metric.mem_ball, dist_comm, hdist]
    linarith
  have hle : dist x y ≤ Metric.diam (Ω : Set _) := Metric.dist_le_diam_of_mem hΩ_bdd hx hy
  linarith

/-- Finite Lebesgue measure of any bounded open domain $\Omega \subseteq \mathbb{R}^d$. -/
theorem measure_lt_top_of_isBounded (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
  hΩ_bdd.measure_lt_top

theorem isFiniteMeasure_domainMeasure
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (DomainMeasure Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top_of_isBounded hΩ_bdd⟩

/-- Continuous embedding $L^2(\Omega) \to L^1(\Omega)$ on a bounded open domain $\Omega$. -/
noncomputable def toL1 (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : L2Space Ω) : L1Space Ω :=
  let _ := isFiniteMeasure_domainMeasure hΩ_bdd
  ((Lp.memLp u).mono_exponent one_le_two).toLp u

theorem coeFn_toL1 (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : L2Space Ω) :
    (toL1 hΩ_bdd u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] u := by
  unfold toL1
  exact MemLp.coeFn_toLp _

@[simp]
theorem toL1_zero (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    toL1 hΩ_bdd (0 : L2Space Ω) = 0 := by
  ext1
  filter_upwards [coeFn_toL1 hΩ_bdd 0, Lp.coeFn_zero ℝ 2 (DomainMeasure Ω),
    Lp.coeFn_zero ℝ 1 (DomainMeasure Ω)] with x h1 h2 h3
  rw [h1, h2, h3]

theorem toL1_sub (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : L2Space Ω) :
    toL1 hΩ_bdd (u - v) = toL1 hΩ_bdd u - toL1 hΩ_bdd v := by
  ext1
  filter_upwards [coeFn_toL1 hΩ_bdd (u - v), Lp.coeFn_sub u v,
    coeFn_toL1 hΩ_bdd u, coeFn_toL1 hΩ_bdd v,
    Lp.coeFn_sub (toL1 hΩ_bdd u) (toL1 hΩ_bdd v)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h5, Pi.sub_apply, h3, h4]

theorem norm_toL1_eq_integral_abs (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : L2Space Ω) :
    ‖toL1 hΩ_bdd u‖ = ∫ x, |u x| ∂DomainMeasure Ω := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL1 hΩ_bdd u] with x hx
  rw [hx, Real.norm_eq_abs]

theorem norm_toL1_le_mul_norm (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : L2Space Ω) :
    ‖toL1 hΩ_bdd u‖ ≤ ((DomainMeasure Ω Set.univ).toReal) ^ (1 / 2 : ℝ) * ‖u‖ := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  have h1 : eLpNorm (toL1 hΩ_bdd u) 1 (DomainMeasure Ω) = eLpNorm u 1 (DomainMeasure Ω) :=
    eLpNorm_congr_ae (coeFn_toL1 hΩ_bdd u)
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    (Lp.aestronglyMeasurable u)
  have hfin : eLpNorm u 2 (DomainMeasure Ω) ≠ ⊤ := Lp.eLpNorm_ne_top u
  have hmfin : DomainMeasure Ω Set.univ ≠ ⊤ := measure_ne_top (DomainMeasure Ω) Set.univ
  have hrhs_fin : eLpNorm u 2 (DomainMeasure Ω) *
      DomainMeasure Ω Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hfin (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmfin)
  rw [Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono hrhs_fin (h1.le.trans hle)).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp, mul_comm]

/-- **Dirichlet Poincaré inequality** (`eq:P` with $C_\Omega = 1$): for every bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) and $w \in H^1_0(\Omega)$,
$\|w\|_{L^2(\Omega)} \le h_\Omega \|\nabla w\|_{L^2(\Omega)}$. -/
theorem norm_h10Value_le_domainDiam_mul_norm_h10Grad [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : H10Space Ω) :
    ‖h10Value w‖ ≤ domainDiam Ω * ‖h10Grad w‖ := by
  rw [h10Value_def, h10Grad_def, domainDiam_def]
  rcases (Ω : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hEmpty | hNe
  · have h0 : eLpNorm (W1p.value (w : H1Space Ω)) 2 (DomainMeasure Ω) = 0 := by
      have hμ : DomainMeasure Ω = 0 := by simp [DomainMeasure, hEmpty]
      rw [hμ, eLpNorm_measure_zero]
    rw [Lp.norm_def, h0, ENNReal.toReal_zero]
    exact mul_nonneg Metric.diam_nonneg (norm_nonneg _)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    let i₀ : Fin (n + 1) := 0
    let S : Set ℝ := (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i₀) '' (Ω : Set _)
    have hS_ne : S.Nonempty := hNe.image _
    have hproj_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i₀) := by
      intro x y
      simpa [edist_dist, dist_eq_norm] using
        ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (x - y) i₀)
    have hS_bdd : IsBounded S := hproj_lip.isBounded_image hΩ_bdd
    have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        x i₀ ∈ Icc (sInf S) (sSup S) := fun x hx ↦
      ⟨csInf_le hS_bdd.bddBelow ⟨x, hx, rfl⟩, le_csSup hS_bdd.bddAbove ⟨x, hx, rfl⟩⟩
    have hpoin := W1p.norm_value_le_mul_norm_gradient_of_subset_slab
      (Omega := Ω) (p := 2) hslab w.property
    have hdiff_le : sSup S - sInf S ≤
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [sub_le_iff_le_add]
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      suffices x i₀ - Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤ sInf S by linarith
      refine le_csInf hS_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      have hcoord : x i₀ - y i₀ ≤ ‖x - y‖ :=
        (le_abs_self (x i₀ - y i₀)).trans (PiLp.norm_apply_le (x - y) i₀)
      linarith [hcoord.trans (dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hΩ_bdd hx hy)]
    exact hpoin.trans (mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _))

/-- Existential form of the Dirichlet Poincaré inequality (`eq:P`): there exists $C_\Omega > 0$
such that $\|w\|_{L^2(\Omega)} \le C_\Omega h_\Omega \|\nabla w\|_{L^2(\Omega)}$ for all
$w \in H^1_0(\Omega)$. -/
theorem exists_poincare_const [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_Ω : ℝ, 0 < C_Ω ∧ ∀ w : H10Space Ω,
      ‖h10Value w‖ ≤ C_Ω * domainDiam Ω * ‖h10Grad w‖ :=
  ⟨1, one_pos, fun w ↦ by
    simpa [one_mul] using norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd w⟩

/-- On a bounded open domain in $\mathbb{R}^d$ ($d \ge 1$), $\nabla w = 0$ in $L^2(\Omega)$
implies $w = 0$ in $H^1_0(\Omega)$. -/
theorem eq_zero_of_h10Grad_eq_zero [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : H10Space Ω} (hg : h10Grad w = 0) : w = 0 := by
  have hv : ‖h10Value w‖ ≤ 0 := by
    simpa [hg] using norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd w
  have hv0 : h10Value w = 0 := norm_le_zero_iff.mp hv
  have h0v : W1p.value ((0 : H10Space Ω) : H1Space Ω) = 0 := by
    rw [← h10Value_def 0, h10Value_zero]
  have h0g : W1p.gradient ((0 : H10Space Ω) : H1Space Ω) = 0 := by
    rw [← h10Grad_def 0, h10Grad_zero]
  have hv' : W1p.value (w : H1Space Ω) = W1p.value ((0 : H10Space Ω) : H1Space Ω) := by
    rw [← h10Value_def w, hv0, h0v]
  have hg' : W1p.gradient (w : H1Space Ω) = W1p.gradient ((0 : H10Space Ω) : H1Space Ω) := by
    rw [← h10Grad_def w, hg, h0g]
  apply Subtype.ext
  exact W1p.ext hv' hg'

/-- Gradient-normalized dual norm $\|f\|_{H^{-1}(\Omega)} = \sup_{\phi \in H^1_0} \frac{\langle f,
\phi \rangle}{\|\nabla \phi\|}$ (`main.tex:368`). -/
noncomputable def hMinusOneNorm (f : HMinusOneSpace Ω) : ℝ :=
  sSup { r : ℝ | ∃ φ : H10Space Ω, h10Grad φ ≠ 0 ∧ r = f φ / ‖h10Grad φ‖ }

theorem hMinusOneNorm_def (f : HMinusOneSpace Ω) :
    hMinusOneNorm f = sSup { r : ℝ | ∃ φ : H10Space Ω, h10Grad φ ≠ 0 ∧ r = f φ / ‖h10Grad φ‖ } := by
  unfold hMinusOneNorm; rfl

theorem hMinusOneNorm_nonneg [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (f : HMinusOneSpace Ω) :
    0 ≤ hMinusOneNorm f := by
  rw [hMinusOneNorm_def]
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hΩ_ne
  have hg : h10Grad w ≠ 0 := by
    intro hg0
    apply hw
    have hw0 : w = 0 := eq_zero_of_h10Grad_eq_zero hΩ_bdd hg0
    rw [← h10Value_def w, hw0, h10Value_zero]
  have hbdd : BddAbove { r : ℝ | ∃ φ : H10Space Ω, h10Grad φ ≠ 0 ∧ r = f φ / ‖h10Grad φ‖ } := by
    refine ⟨‖f‖ * Real.sqrt (domainDiam Ω ^ 2 + 1), ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    have hpos : 0 < ‖h10Grad φ‖ := norm_pos_iff.mpr hφ
    rw [div_le_iff₀ hpos]
    have hφ_norm : ‖φ‖ ≤ Real.sqrt (domainDiam Ω ^ 2 + 1) * ‖h10Grad φ‖ := by
      have hsq : ‖φ‖ ^ 2 ≤ (Real.sqrt (domainDiam Ω ^ 2 + 1) * ‖h10Grad φ‖) ^ 2 := by
        rw [norm_h10_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
        have hp := norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd φ
        have hp2 : ‖h10Value φ‖ ^ 2 ≤ (domainDiam Ω * ‖h10Grad φ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp 2
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    exact (le_abs_self (f φ)).trans ((f.le_opNorm φ).trans
      (by nlinarith [norm_nonneg f, norm_nonneg (h10Grad φ)]))
  by_cases hfw : 0 ≤ f w
  · exact le_csSup_of_le hbdd ⟨w, hg, rfl⟩ (div_nonneg hfw (norm_nonneg _))
  · refine le_csSup_of_le hbdd ⟨-w, by simpa using hg, rfl⟩ ?_
    rw [map_neg, h10Grad_neg, norm_neg]
    exact div_nonneg (by linarith) (norm_nonneg _)

end Spaces

/-! ### Elementary Algebraic Inequalities and Difference Quotients -/

section AlgebraicInequalities

/-- Elementary identity $(a - b)a = \frac{1}{2}(a^2 - b^2 + (a - b)^2)$ (`eq:equality`,
`main.tex:387`). -/
theorem sub_mul_self_eq_half (a b : ℝ) :
    (a - b) * a = (1 / 2 : ℝ) * (a ^ 2 - b ^ 2 + (a - b) ^ 2) := by
  ring

/-- Companion identity $(a - b)b = \frac{1}{2}(a^2 - b^2 - (a - b)^2)$ used in `eq:big`. -/
theorem sub_mul_right_eq_half (a b : ℝ) :
    (a - b) * b = (1 / 2 : ℝ) * (a ^ 2 - b ^ 2 - (a - b) ^ 2) := by
  ring

/-- Weighted Young's inequality $a b \le \frac{1}{2\rho} a^2 + \frac{\rho}{2} b^2$ for $\rho > 0$
(`young`, `main.tex:388`). -/
theorem mul_le_weighted_sq_half {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    a * b ≤ 1 / (2 * ρ) * a ^ 2 + ρ / 2 * b ^ 2 := by
  have hsq : 0 ≤ (a - ρ * b) ^ 2 := sq_nonneg (a - ρ * b)
  have hdiv : 0 ≤ (a - ρ * b) ^ 2 / (2 * ρ) := div_nonneg hsq (by positivity)
  have hid : 1 / (2 * ρ) * a ^ 2 + ρ / 2 * b ^ 2 - a * b = (a - ρ * b) ^ 2 / (2 * ρ) := by
    field_simp
    ring
  linarith

/-- Closed unordered interval $I(a, b) = [a, b] \cup [b, a]$ (`main.tex:392`), represented on the
canonical `Set.uIcc` carrier. -/
abbrev closedIntervalBetween (a b : ℝ) : Set ℝ :=
  Set.uIcc a b

/-- Difference quotient $\rho[t, v]$ (`eq:def_errors_c`, `main.tex:742-745`), equal to
$(\rho(t) - \rho(v)) / (t - v)$ for $t \ne v$ and $\mathrm{deriv}\,\rho(t)$ for $t = v$. -/
noncomputable def diffQuot (ρ : ℝ → ℝ) (t v : ℝ) : ℝ :=
  if t = v then deriv ρ t else (ρ t - ρ v) / (t - v)

theorem diffQuot_def (ρ : ℝ → ℝ) (t v : ℝ) :
    diffQuot ρ t v = if t = v then deriv ρ t else (ρ t - ρ v) / (t - v) := by
  unfold diffQuot; rfl

@[simp]
theorem diffQuot_self (ρ : ℝ → ℝ) (t : ℝ) :
    diffQuot ρ t t = deriv ρ t := by
  simp [diffQuot_def]

theorem diffQuot_of_ne (ρ : ℝ → ℝ) {t v : ℝ} (h : t ≠ v) :
    diffQuot ρ t v = (ρ t - ρ v) / (t - v) := by
  simp [diffQuot_def, h]

theorem diffQuot_comm (ρ : ℝ → ℝ) (t v : ℝ) :
    diffQuot ρ t v = diffQuot ρ v t := by
  by_cases h : t = v
  · subst h; rfl
  · rw [diffQuot_of_ne ρ h, diffQuot_of_ne ρ (Ne.symm h)]
    have hsub : v - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hsub' : t - v ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring

/-- Fundamental factorization $\rho(t) - \rho(v) = \rho[t, v] \cdot (t - v)$ (`main.tex:750`). -/
@[simp]
theorem diffQuot_mul_sub (ρ : ℝ → ℝ) (t v : ℝ) :
    diffQuot ρ t v * (t - v) = ρ t - ρ v := by
  by_cases h : t = v
  · subst h; simp
  · rw [diffQuot_of_ne ρ h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

/-- Mean-value representation of $\rho[t, v]$: for $\rho \in C^1(\mathbb{R})$, there exists
$\Upsilon \in I(t, v)$ such that $\rho[t, v] = \rho'(\Upsilon)$ (`def_MVT`, `main.tex:1012`). -/
theorem exists_mem_uIcc_deriv_eq_diffQuot {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (t v : ℝ) :
    ∃ υ ∈ Set.uIcc t v, deriv ρ υ = diffQuot ρ t v := by
  by_cases htv : t = v
  · subst htv
    exact ⟨t, Set.left_mem_uIcc, (diffQuot_self ρ t).symm⟩
  · have hdiff : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
    rcases lt_or_gt_of_ne htv with hlt | hgt
    · obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope ρ hlt hdiff.continuous.continuousOn
        hdiff.differentiableOn
      refine ⟨c, Set.uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hc, ?_⟩
      rw [diffQuot_comm, diffQuot_of_ne ρ (Ne.symm htv), hEq]
    · obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope ρ hgt hdiff.continuous.continuousOn
        hdiff.differentiableOn
      refine ⟨c, Set.uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hc, ?_⟩
      rw [diffQuot_of_ne ρ htv, hEq]

/-- Any global lower and upper derivative bounds on $\rho \in C^1(\mathbb{R})$ transfer to
$\rho[t, v]$. -/
theorem diffQuot_mem_Icc_of_deriv_mem_Icc {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {m M : ℝ} (hm : ∀ s, m ≤ deriv ρ s) (hM : ∀ s, deriv ρ s ≤ M) (t v : ℝ) :
    diffQuot ρ t v ∈ Icc m M := by
  obtain ⟨υ, -, hυ⟩ := exists_mem_uIcc_deriv_eq_diffQuot hρ t v
  rw [← hυ]
  exact ⟨hm υ, hM υ⟩

/-- Linearity of the difference quotient in the function argument: $(\rho_1 + \rho_2)[t, v] =
\rho_1[t, v] + \rho_2[t, v]$ for differentiable $\rho_1, \rho_2$. -/
theorem diffQuot_add {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : Differentiable ℝ ρ₁) (h₂ : Differentiable ℝ ρ₂)
    (t v : ℝ) :
    diffQuot (fun s ↦ ρ₁ s + ρ₂ s) t v = diffQuot ρ₁ t v + diffQuot ρ₂ t v := by
  by_cases h : t = v
  · subst h
    simp only [diffQuot_self]
    exact deriv_add (h₁ t) (h₂ t)
  · simp only [diffQuot_of_ne _ h]
    ring

/-- Deviation between $\rho[t, v]$ and $\rho'(t)$ under a Lipschitz derivative bound
(`eq:B-min-B`, `main.tex:1016-1017`). -/
theorem abs_diffQuot_sub_deriv_le {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {K : ℝ≥0}
    (hLip : LipschitzWith K (deriv ρ)) (t v : ℝ) :
    |diffQuot ρ t v - deriv ρ t| ≤ (K : ℝ) * |v - t| := by
  obtain ⟨υ, hυ, hEq⟩ := exists_mem_uIcc_deriv_eq_diffQuot hρ t v
  rw [← hEq, ← Real.dist_eq, ← Real.dist_eq]
  have hdist : dist υ t ≤ dist v t := by
    rw [Set.mem_uIcc] at hυ
    rcases hυ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Real.dist_eq, abs_le] <;> constructor <;> linarith [le_abs_self (v - t),
        neg_abs_le (v - t)]
  exact (hLip.dist_le_mul υ t).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)

end AlgebraicInequalities


end Papers.arxiv_2508_07420
