module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2503_19899.SemidirectObservability

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Observability on the Simply Connected Subgroups of $R_2$

This module formalizes Subsection 3.2 (`Subgroups of R_2`, lines 390–925) of Victor Ayala,
Thiago Matheus Cavalheiro, and Alexandre José Santana,
*"Observability on the classes of non-nilpotent solvable three-dimensional Lie groups"*
(`arXiv:2503.19899v1`):

1. **Simply connected subgroups of $R_2$**: explicit definitions of the three 2D simply connected
   subgroups $G_1, G_2, G_3$ and three 1D simply connected subgroups $G_4, G_5, G_6$ of $R_2$ and
   their explicit group isomorphisms onto $\mathbb{R}^2$, $\mathrm{Aff}^+_2(\mathbb{R})$, and
   $\mathbb{R}$.
2. **Homomorphism classifications and kernels**: complete classification of all continuous group
   homomorphisms $h : R_2 \to G_i$ ($i = 1, \dots, 6$) and their kernels (both $\det B \ne 0$ and
   $\det B = 0$ regimes).
3. **Local and global observability criteria on $R_2$**: complete proofs of Propositions 3.1, 3.2,
   3.4, 3.5, 3.6, 3.7, 3.8, 3.9, and 3.10, Remark 3.3 (including the exact $\xi_2 \ne 0$
   criterion and the $\xi = (1, 0)$ counterexample), Remark 3.7,
   the counterexample for $K = \{t = -c x\}$ ($c \ne 0$) in Propositions 3.2 and 3.9, and the 1D
   subgroup analysis for $G_4, G_5, G_6$.

## Main declarations

* `r2SubgroupG1`, `r2SubgroupG2`, `r2SubgroupG3`, `r2SubgroupG4`, `r2SubgroupG5`, `r2SubgroupG6`:
  the six simply connected subgroups of $R_2$ and their explicit `MulEquiv` isomorphisms.
* `r2HomG1`, `r2HomG2`, `r2HomG3`, `r2HomG4`, `r2HomG5`, `r2HomG6`,
  `continuous_monoidHom_r2Group_G1_iff`, `r2HomG1_ker_of_det_ne_zero`,
  `r2HomG1_ker_det_eq_zero`: continuous homomorphisms from $R_2$ into each $G_i$ and their
  kernel classifications.
* `r2Group_G1_case1_observability`, `r2Group_G1_case2_not_locallyObservable`,
  `r2Group_G1_case2_line_kernel_counterexample`, `r2Group_G1_remark_example`,
  `r2Group_G1_remark_nilpotent_counterexample`, `r2Group_G2_observability`,
  `r2Group_G3_G4_G5_G6_observability`: the complete observability classification on $R_2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.19899v1`), Subsection 3.2
(lines 390–925):
* Lines 402–415: `r2SubgroupG1` through `r2SubgroupG6` and their `MulEquiv` isomorphisms.
* Lines 416–472: `r2HomG1` and `continuous_monoidHom_r2Group_G1_iff`.
* Proposition 3.1 (lines 507–544) & Proposition 3.4 (lines 669–691):
  `r2Group_G1_case1_observability`.
* Proposition 3.2 (lines 567–584) & Proposition 3.9 (lines 875–888):
  `r2Group_G1_case2_not_locallyObservable` and `r2Group_G1_case2_line_kernel_counterexample`.
* Remark 3.3 (lines 586–665): `r2Group_G1_remark_example` and
  `r2Group_G1_remark_nilpotent_counterexample`.
* Proposition 3.5 (lines 724–759), Proposition 3.6 (lines 763–767), and
  Remark 3.7 (lines 769–779): `r2Group_G2_observability`.
* Proposition 3.8 (lines 832–872), Proposition 3.9 (lines 875–888), and
  Proposition 3.10 (lines 893–906):
  `r2Group_G3_G4_G5_G6_observability`.
* Lines 908–925: `r2HomG4`, `r2HomG5`, `r2HomG6` and their kernel reductions.

## Formalization Notes

* In `arXiv:2503.19899v1`, Section 3.2.2 (lines 548–563), for $\det B = 0$, the paper inspects
  only the first row $\alpha_1 t + \alpha_2 x = 0$ and concludes $K = G$ when $\alpha_1 = \alpha_2
  = 0$; if $(\beta_1, \beta_2) \ne (0, 0)$ while $\alpha_1 = \alpha_2 = 0$, the second row
  $\beta_1 t + \beta_2 x = 0$ still determines a proper hyperplane kernel. Our kernel theorem
  (`r2HomG1_ker_det_eq_zero`) covers all $\det B = 0$ matrices via both rows of $B$.
* In `arXiv:2503.19899v1`, Proposition 3.2 (lines 567–584) and Proposition 3.9 (lines 875–888)
  assert that for $K = \{(t, x, y) \in R_2 : t = -\frac{\alpha_2}{\alpha_1} x\}$
  ($\alpha_1 \ne 0, \alpha_2 \ne 0$), every trajectory starting in $K$ remains in $K$ and hence
  $(\mathcal{X}, \pi_K)$ is never locally observable. This holds when $\mathcal{D}^*_{1,2} = 0$
  (`r2Group_G1_case2_not_locallyObservable`), but fails in general because $t = -c x(s)$ requires
  $x(s)$ to stay constant: for $\mathcal{D}^* = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ and
  $\xi = (0, 1)$, $I = \{(0, 0, 0)\}$ and $(\mathcal{X}, \pi_K)$ is locally and globally
  observable (`r2Group_G1_case2_line_kernel_counterexample`).
* In `arXiv:2503.19899v1`, Remark 3.3 (lines 657–663), for
  $\mathcal{D}^* = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ and $K = \{x = 0\}$, the text
  assumes $\xi \ne 0$ and concludes $I = \{(0, 0, 0)\}$; when $\xi_2 = 0$ and $\xi_1 \ne 0$,
  $I = \{(t, 0, -t\xi_1) : t \in \mathbb{R}\}$ is one-dimensional and not discrete. Both the exact
  criterion $I = \{(0, 0, 0)\} \iff \xi_2 \ne 0$ and a concrete witness at $\xi = (1, 0)$ are
  formalized below.
* In `arXiv:2503.19899v1`, Section 3.2.4 (lines 824–827 vs. line 875), the displayed list
  (Eq. (12)) numbers $\{x = 0\}$ as case 2 and $\{t = 0\}$ as case 3, whereas
  Proposition 3.9 (line 875) refers to "cases 1, 2 and 4" for the non-observable
  kernels $\{G, \{t = 0\}, \{t = -\frac{\alpha_2}{\alpha_1} x\}\}$.
-/

public section

namespace Papers.arxiv_2503_19899

open Filter Function LieGroup Manifold Set
open scoped ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. The Six Simply Connected Subgroups of $R_2$ -/

section R2Subgroups

/-- $G_1 = \mathbb{R} \times (\mathbb{R} \times \{0\}) \le R_2$, isomorphic to $\mathbb{R}^2$. -/
def r2SubgroupG1 : Subgroup R₂Group where
  carrier := {p | p.y = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t p.x 0 :=
      SemidirectLieGroup3D.ext_coord rfl rfl hp
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t q.x 0 :=
      SemidirectLieGroup3D.ext_coord rfl rfl hq
    rw [hp', hq', r2Group_mkCoord_mul]
    simp
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.v 1 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR2]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagMat2_one_zero,
      diagMat2_one_one, zero_mul, zero_add, neg_eq_zero]
    exact mul_eq_zero_of_right _ hp

/-- $G_2 = \mathbb{R} \ltimes_\rho (\{0\} \times \mathbb{R}) \le R_2$, isomorphic to
$\mathrm{Aff}^+_2(\mathbb{R})$. -/
def r2SubgroupG2 : Subgroup R₂Group where
  carrier := {p | p.x = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t 0 p.y :=
      SemidirectLieGroup3D.ext_coord rfl hp rfl
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t 0 q.y :=
      SemidirectLieGroup3D.ext_coord rfl hq rfl
    rw [hp', hq', r2Group_mkCoord_mul]
    simp
  one_mem' := by simp
  inv_mem' {p} hp := by
    change p⁻¹.v 0 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR2]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagMat2_zero_zero,
      diagMat2_zero_one, one_mul, zero_mul, add_zero, neg_eq_zero]
    exact hp

/-- $G_3 = \{0\} \ltimes_\rho \mathbb{R}^2 \le R_2$, isomorphic to $\mathbb{R}^2$. -/
def r2SubgroupG3 : Subgroup R₂Group where
  carrier := {p | p.t = 0}
  mul_mem' {p q} hp hq := by
    change (p * q).t = 0
    rw [SemidirectLieGroup3D.t_mul, hp, hq, add_zero]
  one_mem' := by simp
  inv_mem' {p} hp := by
    change p⁻¹.t = 0
    rw [SemidirectLieGroup3D.t_inv, hp, neg_zero]

/-- $G_4 = \{0\} \times (\{0\} \times \mathbb{R}) \le R_2$, isomorphic to $\mathbb{R}$. -/
def r2SubgroupG4 : Subgroup R₂Group := r2SubgroupG2 ⊓ r2SubgroupG3

/-- $G_5 = \{0\} \times (\mathbb{R} \times \{0\}) \le R_2$, isomorphic to $\mathbb{R}$. -/
def r2SubgroupG5 : Subgroup R₂Group := r2SubgroupG1 ⊓ r2SubgroupG3

/-- $G_6 = \mathbb{R} \times (\{0\} \times \{0\}) \le R_2$, isomorphic to $\mathbb{R}$. -/
def r2SubgroupG6 : Subgroup R₂Group := r2SubgroupG1 ⊓ r2SubgroupG2

@[simp] theorem mem_r2SubgroupG1 (p : R₂Group) : p ∈ r2SubgroupG1 ↔ p.y = 0 := by
  simp only [r2SubgroupG1]; rfl
@[simp] theorem mem_r2SubgroupG2 (p : R₂Group) : p ∈ r2SubgroupG2 ↔ p.x = 0 := by
  simp only [r2SubgroupG2]; rfl
@[simp] theorem mem_r2SubgroupG3 (p : R₂Group) : p ∈ r2SubgroupG3 ↔ p.t = 0 := by
  simp only [r2SubgroupG3]; rfl
theorem mem_r2SubgroupG4 (p : R₂Group) : p ∈ r2SubgroupG4 ↔ p.x = 0 ∧ p.t = 0 := by
  simp [r2SubgroupG4, Subgroup.mem_inf]
theorem mem_r2SubgroupG5 (p : R₂Group) : p ∈ r2SubgroupG5 ↔ p.y = 0 ∧ p.t = 0 := by
  simp [r2SubgroupG5, Subgroup.mem_inf]
theorem mem_r2SubgroupG6 (p : R₂Group) : p ∈ r2SubgroupG6 ↔ p.y = 0 ∧ p.x = 0 := by
  simp [r2SubgroupG6, Subgroup.mem_inf]

/-- Explicit group isomorphism `Multiplicative (ℝ × ℝ) ≃* r2SubgroupG1`. -/
def r2SubgroupG1MulEquiv : Multiplicative (ℝ × ℝ) ≃* r2SubgroupG1 where
  toFun tx := ⟨SemidirectLieGroup3D.mkCoord tx.toAdd.1 tx.toAdd.2 0, by simp⟩
  invFun p := Multiplicative.ofAdd (p.1.t, p.1.x)
  left_inv tx := by ext <;> rfl
  right_inv p := Subtype.ext (SemidirectLieGroup3D.ext_coord rfl rfl p.2.symm)
  map_mul' a b := Subtype.ext (by
    simpa [toAdd_mul] using
      (r2Group_mkCoord_mul a.toAdd.1 a.toAdd.2 0 b.toAdd.1 b.toAdd.2 0).symm)

/-- Explicit group isomorphism `AffPlus2R ≃* r2SubgroupG2`. -/
def r2SubgroupG2MulEquiv : AffPlus2R ≃* r2SubgroupG2 where
  toFun tx := ⟨SemidirectLieGroup3D.mkCoord tx.t 0 tx.x, by simp⟩
  invFun p := AffPlus2R.mk p.1.t p.1.y
  left_inv _ := rfl
  right_inv p := Subtype.ext (SemidirectLieGroup3D.ext_coord rfl p.2.symm rfl)
  map_mul' a b := Subtype.ext (by
    simpa [AffPlus2R.t_mul, AffPlus2R.x_mul] using
      (r2Group_mkCoord_mul a.t 0 a.x b.t 0 b.x).symm)

/-- Explicit group isomorphism `Multiplicative (ℝ × ℝ) ≃* r2SubgroupG3`. -/
def r2SubgroupG3MulEquiv : Multiplicative (ℝ × ℝ) ≃* r2SubgroupG3 where
  toFun xy := ⟨SemidirectLieGroup3D.mkCoord 0 xy.toAdd.1 xy.toAdd.2, by simp⟩
  invFun p := Multiplicative.ofAdd (p.1.x, p.1.y)
  left_inv xy := by ext <;> rfl
  right_inv p := Subtype.ext (SemidirectLieGroup3D.ext_coord p.2.symm rfl rfl)
  map_mul' a b := Subtype.ext (by
    simpa [toAdd_mul] using
      (r2Group_mkCoord_mul 0 a.toAdd.1 a.toAdd.2 0 b.toAdd.1 b.toAdd.2).symm)

end R2Subgroups

/-! ### 2. Homomorphisms $R_2 \to G_i$ and Kernel Classifications -/

section R2Homomorphisms

/-- Smooth/continuous group homomorphism $R_2 \to G_1$,
$h(t, x, y) = (\alpha_1 t + \alpha_2 x, \beta_1 t + \beta_2 x, 0)$. -/
def r2HomG1 (α₁ α₂ β₁ β₂ : ℝ) : R₂Group →* r2SubgroupG1 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦
        SemidirectLieGroup3D.mkCoord (θ := thetaR2) (α₁ * p.t + α₂ * p.x)
          (β₁ * p.t + β₂ * p.x) 0
      map_one' := SemidirectLieGroup3D.ext_coord (by simp) (by simp) rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp; ring) (by simp; ring) (by simp) }
    r2SubgroupG1 (fun _ ↦ rfl)

@[simp] theorem r2HomG1_apply (α₁ α₂ β₁ β₂ : ℝ) (p : R₂Group) :
    ((r2HomG1 α₁ α₂ β₁ β₂ p : r2SubgroupG1) : R₂Group) =
      SemidirectLieGroup3D.mkCoord (θ := thetaR2) (α₁ * p.t + α₂ * p.x)
        (β₁ * p.t + β₂ * p.x) 0 := by
  dsimp [r2HomG1]; rfl

/-- Complete characterization of continuous group homomorphisms $h : R_2 \to G_1$: every
continuous homomorphism has the form
$h(t, x, y) = (\alpha_1 t + \alpha_2 x, \beta_1 t + \beta_2 x, 0)$ with $\alpha_3 = \beta_3 = 0$. -/
theorem continuous_monoidHom_r2Group_G1_iff (h : R₂Group →* r2SubgroupG1) :
    Continuous h ↔ ∃ α₁ α₂ β₁ β₂ : ℝ, h = r2HomG1 α₁ α₂ β₁ β₂ := by
  constructor
  · intro hcont
    have hcont' : Continuous (fun p : R₂Group ↦ (h p : R₂Group)) :=
      continuous_subtype_val.comp hcont
    have hy0 : ∀ y : ℝ, (h (SemidirectLieGroup3D.mkCoord 0 0 y) : R₂Group) = 1 := by
      intro y
      have hconj : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 1 0 0 *
          SemidirectLieGroup3D.mkCoord 0 0 y *
          (SemidirectLieGroup3D.mkCoord 1 0 0)⁻¹ =
          SemidirectLieGroup3D.mkCoord 0 0 (Real.exp 1 * y) := by
        rw [r2Group_mkCoord_mul]
        have hinv : (SemidirectLieGroup3D.mkCoord (θ := thetaR2) 1 0 0)⁻¹ =
            SemidirectLieGroup3D.mkCoord (-1) 0 0 := by
          apply inv_eq_of_mul_eq_one_right
          rw [r2Group_mkCoord_mul]
          exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp)
        rw [hinv, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp)
      have hmap := congrArg (fun g : r2SubgroupG1 ↦ (g : R₂Group)) (congrArg h hconj)
      rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv] at hmap
      have hcomm : ∀ a b : r2SubgroupG1, a * b * a⁻¹ = b := fun a b ↦ by
        apply Subtype.ext
        have ha : (a : R₂Group) = SemidirectLieGroup3D.mkCoord a.1.t a.1.x 0 :=
          SemidirectLieGroup3D.ext_coord rfl rfl a.2
        have hb : (b : R₂Group) = SemidirectLieGroup3D.mkCoord b.1.t b.1.x 0 :=
          SemidirectLieGroup3D.ext_coord rfl rfl b.2
        have hmul : (a : R₂Group) * (b : R₂Group) = (b : R₂Group) * (a : R₂Group) := by
          rw [ha, hb, r2Group_mkCoord_mul, r2Group_mkCoord_mul]
          exact SemidirectLieGroup3D.ext_coord (add_comm _ _) (add_comm _ _) (by simp)
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hmul, mul_inv_cancel_right]
      have heq1 : (h (SemidirectLieGroup3D.mkCoord 0 0 (Real.exp 1 * y)) : R₂Group) =
          (h (SemidirectLieGroup3D.mkCoord 0 0 y) : R₂Group) := by
        rw [← hmap]
        exact congrArg Subtype.val (hcomm _ _)
      let f₁Fun : ℝ → ℝ := fun r ↦ (h (SemidirectLieGroup3D.mkCoord 0 0 r) : R₂Group).t
      let f₂Fun : ℝ → ℝ := fun r ↦ (h (SemidirectLieGroup3D.mkCoord 0 0 r) : R₂Group).x
      let f₁ : ℝ →+ ℝ :=
        { toFun := f₁Fun
          map_zero' := by
            have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 0 = 1 :=
              SemidirectLieGroup3D.ext_coord rfl rfl rfl
            simp [f₁Fun, h0]
          map_add' := fun a b ↦ by
            have hadd : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 (a + b) =
                SemidirectLieGroup3D.mkCoord 0 0 a * SemidirectLieGroup3D.mkCoord 0 0 b := by
              rw [r2Group_mkCoord_mul]
              exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp)
            simp only [f₁Fun, hadd, map_mul, Subgroup.coe_mul, SemidirectLieGroup3D.t_mul] }
      let f₂ : ℝ →+ ℝ :=
        { toFun := f₂Fun
          map_zero' := by
            have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 0 = 1 :=
              SemidirectLieGroup3D.ext_coord rfl rfl rfl
            simp [f₂Fun, h0]
          map_add' := fun a b ↦ by
            have hadd : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 (a + b) =
                SemidirectLieGroup3D.mkCoord 0 0 a * SemidirectLieGroup3D.mkCoord 0 0 b := by
              rw [r2Group_mkCoord_mul]
              exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp)
            simp only [f₂Fun, hadd, map_mul, Subgroup.coe_mul]
            have ha : (h (SemidirectLieGroup3D.mkCoord 0 0 a) : R₂Group) =
                SemidirectLieGroup3D.mkCoord (f₁Fun a) (f₂Fun a) 0 :=
              SemidirectLieGroup3D.ext_coord rfl rfl (h _).2
            have hb : (h (SemidirectLieGroup3D.mkCoord 0 0 b) : R₂Group) =
                SemidirectLieGroup3D.mkCoord (f₁Fun b) (f₂Fun b) 0 :=
              SemidirectLieGroup3D.ext_coord rfl rfl (h _).2
            rw [ha, hb, r2Group_mkCoord_mul]
            simp }
      have hcurve : Continuous (fun r : ℝ ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 r) :=
        continuous_const.prodMk (continuous_pi fun i ↦ by fin_cases i <;> continuity)
      have hf1_cont : Continuous f₁ := continuous_fst.comp (hcont'.comp hcurve)
      have hf2_cont : Continuous f₂ :=
        ((continuous_apply 0).comp continuous_snd).comp (hcont'.comp hcurve)
      let hf1_lin := f₁.toRealLinearMap hf1_cont
      let hf2_lin := f₂.toRealLinearMap hf2_cont
      have he1 : Real.exp 1 ≠ 1 := by
        have : 1 < Real.exp 1 := by simp
        linarith
      have ht0 : f₁ y = 0 := by
        have h1 : hf1_lin (Real.exp 1 * y) = hf1_lin y := congrArg SemidirectLieGroup3D.t heq1
        rw [← smul_eq_mul, map_smul, smul_eq_mul] at h1
        have hmul0 : (Real.exp 1 - 1) * hf1_lin y = 0 := by linear_combination h1
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr he1)
      have hx0 : f₂ y = 0 := by
        have h2 : hf2_lin (Real.exp 1 * y) = hf2_lin y := congrArg SemidirectLieGroup3D.x heq1
        rw [← smul_eq_mul, map_smul, smul_eq_mul] at h2
        have hmul0 : (Real.exp 1 - 1) * hf2_lin y = 0 := by linear_combination h2
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr he1)
      exact SemidirectLieGroup3D.ext_coord ht0 hx0 (h (SemidirectLieGroup3D.mkCoord 0 0 y)).2
    let gt1Fun : ℝ → ℝ := fun t ↦ (h (SemidirectLieGroup3D.mkCoord t 0 0) : R₂Group).t
    let gt2Fun : ℝ → ℝ := fun t ↦ (h (SemidirectLieGroup3D.mkCoord t 0 0) : R₂Group).x
    let gt1 : ℝ →+ ℝ :=
      { toFun := gt1Fun
        map_zero' := by
          have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 0 = 1 :=
            SemidirectLieGroup3D.ext_coord rfl rfl rfl
          simp [gt1Fun, h0]
        map_add' := fun t s ↦ by
          have hadd : SemidirectLieGroup3D.mkCoord (θ := thetaR2) (t + s) 0 0 =
              SemidirectLieGroup3D.mkCoord t 0 0 * SemidirectLieGroup3D.mkCoord s 0 0 := by
            rw [r2Group_mkCoord_mul]
            exact SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
          simp only [gt1Fun, hadd, map_mul, Subgroup.coe_mul, SemidirectLieGroup3D.t_mul] }
    let gt2 : ℝ →+ ℝ :=
      { toFun := gt2Fun
        map_zero' := by
          have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 0 = 1 :=
            SemidirectLieGroup3D.ext_coord rfl rfl rfl
          simp [gt2Fun, h0]
        map_add' := fun t s ↦ by
          have hadd : SemidirectLieGroup3D.mkCoord (θ := thetaR2) (t + s) 0 0 =
              SemidirectLieGroup3D.mkCoord t 0 0 * SemidirectLieGroup3D.mkCoord s 0 0 := by
            rw [r2Group_mkCoord_mul]
            exact SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
          simp only [gt2Fun, hadd, map_mul, Subgroup.coe_mul]
          have ha : (h (SemidirectLieGroup3D.mkCoord t 0 0) : R₂Group) =
              SemidirectLieGroup3D.mkCoord (gt1Fun t) (gt2Fun t) 0 :=
            SemidirectLieGroup3D.ext_coord rfl rfl (h _).2
          have hb : (h (SemidirectLieGroup3D.mkCoord s 0 0) : R₂Group) =
              SemidirectLieGroup3D.mkCoord (gt1Fun s) (gt2Fun s) 0 :=
            SemidirectLieGroup3D.ext_coord rfl rfl (h _).2
          rw [ha, hb, r2Group_mkCoord_mul]
          simp }
    let gx1Fun : ℝ → ℝ := fun x ↦ (h (SemidirectLieGroup3D.mkCoord 0 x 0) : R₂Group).t
    let gx2Fun : ℝ → ℝ := fun x ↦ (h (SemidirectLieGroup3D.mkCoord 0 x 0) : R₂Group).x
    let gx1 : ℝ →+ ℝ :=
      { toFun := gx1Fun
        map_zero' := by
          have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 0 = 1 :=
            SemidirectLieGroup3D.ext_coord rfl rfl rfl
          simp [gx1Fun, h0]
        map_add' := fun x z ↦ by
          have hadd : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 (x + z) 0 =
              SemidirectLieGroup3D.mkCoord 0 x 0 * SemidirectLieGroup3D.mkCoord 0 z 0 := by
            rw [r2Group_mkCoord_mul]
            exact SemidirectLieGroup3D.ext_coord (by simp) rfl (by simp)
          simp only [gx1Fun, hadd, map_mul, Subgroup.coe_mul, SemidirectLieGroup3D.t_mul] }
    let gx2 : ℝ →+ ℝ :=
      { toFun := gx2Fun
        map_zero' := by
          have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 0 = 1 :=
            SemidirectLieGroup3D.ext_coord rfl rfl rfl
          simp [gx2Fun, h0]
        map_add' := fun x z ↦ by
          have hadd : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 (x + z) 0 =
              SemidirectLieGroup3D.mkCoord 0 x 0 * SemidirectLieGroup3D.mkCoord 0 z 0 := by
            rw [r2Group_mkCoord_mul]
            exact SemidirectLieGroup3D.ext_coord (by simp) rfl (by simp)
          simp only [gx2Fun, hadd, map_mul, Subgroup.coe_mul]
          have ha : (h (SemidirectLieGroup3D.mkCoord 0 x 0) : R₂Group) =
              SemidirectLieGroup3D.mkCoord (gx1Fun x) (gx2Fun x) 0 :=
            SemidirectLieGroup3D.ext_coord rfl rfl (h _).2
          have hb : (h (SemidirectLieGroup3D.mkCoord 0 z 0) : R₂Group) =
              SemidirectLieGroup3D.mkCoord (gx1Fun z) (gx2Fun z) 0 :=
            SemidirectLieGroup3D.ext_coord rfl rfl (h _).2
          rw [ha, hb, r2Group_mkCoord_mul]
          simp }
    have htCurve : Continuous (fun t : ℝ ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) t 0 0) :=
      continuous_id.prodMk continuous_const
    have hxCurve : Continuous (fun x : ℝ ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 x 0) :=
      continuous_const.prodMk (continuous_pi fun i ↦ by fin_cases i <;> continuity)
    have hgt1 : Continuous gt1 := continuous_fst.comp (hcont'.comp htCurve)
    have hgt2 : Continuous gt2 :=
      ((continuous_apply 0).comp continuous_snd).comp (hcont'.comp htCurve)
    have hgx1 : Continuous gx1 := continuous_fst.comp (hcont'.comp hxCurve)
    have hgx2 : Continuous gx2 :=
      ((continuous_apply 0).comp continuous_snd).comp (hcont'.comp hxCurve)
    refine ⟨gt1 1, gx1 1, gt2 1, gx2 1, DFunLike.ext _ _ fun p ↦ Subtype.ext ?_⟩
    have hdecomp : p = SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 p.y *
        SemidirectLieGroup3D.mkCoord p.t 0 0 * SemidirectLieGroup3D.mkCoord 0 p.x 0 := by
      rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
      exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp)
    have hval := congrArg (fun g : r2SubgroupG1 ↦ (g : R₂Group)) (congrArg h hdecomp)
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hy0 p.y, one_mul] at hval
    have h1 : (h (SemidirectLieGroup3D.mkCoord p.t 0 0) : R₂Group) =
        SemidirectLieGroup3D.mkCoord (gt1 1 * p.t) (gt2 1 * p.t) 0 := by
      have e1 : gt1 p.t = gt1 1 * p.t := by
        simpa [smul_eq_mul, mul_comm] using map_smul (gt1.toRealLinearMap hgt1) p.t (1 : ℝ)
      have e2 : gt2 p.t = gt2 1 * p.t := by
        simpa [smul_eq_mul, mul_comm] using map_smul (gt2.toRealLinearMap hgt2) p.t (1 : ℝ)
      exact SemidirectLieGroup3D.ext_coord e1 e2 (h _).2
    have h2 : (h (SemidirectLieGroup3D.mkCoord 0 p.x 0) : R₂Group) =
        SemidirectLieGroup3D.mkCoord (gx1 1 * p.x) (gx2 1 * p.x) 0 := by
      have e1 : gx1 p.x = gx1 1 * p.x := by
        simpa [smul_eq_mul, mul_comm] using map_smul (gx1.toRealLinearMap hgx1) p.x (1 : ℝ)
      have e2 : gx2 p.x = gx2 1 * p.x := by
        simpa [smul_eq_mul, mul_comm] using map_smul (gx2.toRealLinearMap hgx2) p.x (1 : ℝ)
      exact SemidirectLieGroup3D.ext_coord e1 e2 (h _).2
    rw [h1, h2, r2Group_mkCoord_mul] at hval
    rw [hval, r2HomG1_apply]
    exact SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
  · rintro ⟨α₁, α₂, β₁, β₂, rfl⟩
    refine Continuous.subtype_mk ?_ _
    dsimp only [MonoidHom.codRestrict, MonoidHom.coe_mk, OneHom.coe_mk]
    have hc1 : Continuous (fun p : SemidirectLieGroup3D thetaR2 ↦ α₁ * p.t + α₂ * p.x) :=
      (continuous_const.mul continuous_fst).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_snd))
    have hc2 : Continuous (fun p : SemidirectLieGroup3D thetaR2 ↦ β₁ * p.t + β₂ * p.x) :=
      (continuous_const.mul continuous_fst).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_snd))
    exact hc1.prodMk (continuous_pi fun i ↦ by
      fin_cases i
      · exact hc2
      · exact continuous_const)

/-- Kernel of `r2HomG1 α₁ α₂ β₁ β₂` when `det B = α₁ * β₂ - α₂ * β₁ ≠ 0`:
`ker h = G_4 = {(t, x, y) : t = x = 0}`. -/
theorem r2HomG1_ker_of_det_ne_zero {α₁ α₂ β₁ β₂ : ℝ} (hdet : α₁ * β₂ - α₂ * β₁ ≠ 0) :
    (r2HomG1 α₁ α₂ β₁ β₂).ker = r2SubgroupG4 := by
  ext p
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG4, r2HomG1_apply]
  constructor
  · intro heq
    have h1 := congrArg SemidirectLieGroup3D.t heq
    have h2 := congrArg SemidirectLieGroup3D.x heq
    simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.x_mkCoord,
      SemidirectLieGroup3D.t_one, SemidirectLieGroup3D.x_one] at h1 h2
    have htx : (α₁ * β₂ - α₂ * β₁) * p.t = 0 := by linear_combination β₂ * h1 - α₂ * h2
    have hxx : (α₁ * β₂ - α₂ * β₁) * p.x = 0 := by linear_combination -β₁ * h1 + α₁ * h2
    exact ⟨(mul_eq_zero.mp hxx).resolve_left hdet, (mul_eq_zero.mp htx).resolve_left hdet⟩
  · rintro ⟨hx, ht⟩
    exact SemidirectLieGroup3D.ext_coord (by simp [hx, ht]) (by simp [hx, ht]) rfl

/-- Kernel of `r2HomG1 α₁ α₂ β₁ β₂` when `det B = 0` (`α₁ * β₂ = α₂ * β₁`): complete four-case
classification covering both rows of $B$. -/
theorem r2HomG1_ker_det_eq_zero {α₁ α₂ β₁ β₂ : ℝ} (hdet : α₁ * β₂ - α₂ * β₁ = 0) :
    ((r2HomG1 α₁ α₂ β₁ β₂).ker = ⊤) ∨
    ((r2HomG1 α₁ α₂ β₁ β₂).ker = r2SubgroupG3) ∨
    ((r2HomG1 α₁ α₂ β₁ β₂).ker = r2SubgroupG2) ∨
    (∃ c : ℝ, c ≠ 0 ∧ ∀ p : R₂Group, p ∈ (r2HomG1 α₁ α₂ β₁ β₂).ker ↔ p.t = -c * p.x) := by
  by_cases hα : α₁ = 0 ∧ α₂ = 0
  · rcases hα with ⟨rfl, rfl⟩
    by_cases hβ : β₁ = 0 ∧ β₂ = 0
    · rcases hβ with ⟨rfl, rfl⟩
      left; ext p
      simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG1_apply,
        Subgroup.mem_top, iff_true]
      exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) rfl
    · right
      by_cases hβ2 : β₂ = 0
      · have hβ1 : β₁ ≠ 0 := fun h ↦ hβ ⟨h, hβ2⟩
        left; ext p
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG3,
          r2HomG1_apply]
        constructor
        · intro heq
          have hx := congrArg SemidirectLieGroup3D.x heq
          simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.x_one, hβ2,
            zero_mul, add_zero] at hx
          exact (mul_eq_zero.mp hx).resolve_left hβ1
        · intro ht
          exact SemidirectLieGroup3D.ext_coord (by simp) (by simp [ht, hβ2]) rfl
      · right
        by_cases hβ1 : β₁ = 0
        · left; ext p
          simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG2,
            r2HomG1_apply]
          constructor
          · intro heq
            have hx := congrArg SemidirectLieGroup3D.x heq
            simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.x_one, hβ1,
              zero_mul, zero_add] at hx
            exact (mul_eq_zero.mp hx).resolve_left hβ2
          · intro hx
            exact SemidirectLieGroup3D.ext_coord (by simp) (by simp [hx, hβ1]) rfl
        · right
          refine ⟨β₂ / β₁, div_ne_zero hβ2 hβ1, fun p ↦ ?_⟩
          simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG1_apply]
          constructor
          · intro heq
            have hx := congrArg SemidirectLieGroup3D.x heq
            simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.x_one] at hx
            rw [neg_mul, eq_neg_iff_add_eq_zero, div_mul_eq_mul_div, add_div' _ _ _ hβ1,
              div_eq_zero_iff]
            exact Or.inl (by linarith)
          · intro ht
            refine SemidirectLieGroup3D.ext_coord (by simp) ?_ rfl
            simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.x_one, ht, neg_mul]
            field_simp [hβ1]; ring
  · right
    by_cases hα2 : α₂ = 0
    · have hα1 : α₁ ≠ 0 := fun h ↦ hα ⟨h, hα2⟩
      have hβ2 : β₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination hdet + β₁ * hα2 : α₁ * β₂ = 0)).resolve_left hα1
      left; ext p
      simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG3,
        r2HomG1_apply]
      constructor
      · intro heq
        have ht := congrArg SemidirectLieGroup3D.t heq
        simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one, hα2,
          zero_mul, add_zero] at ht
        exact (mul_eq_zero.mp ht).resolve_left hα1
      · intro ht
        exact SemidirectLieGroup3D.ext_coord (by simp [ht, hα2]) (by simp [ht, hβ2]) rfl
    · right
      by_cases hα1 : α₁ = 0
      · have hβ1 : β₁ = 0 :=
          (mul_eq_zero.mp (by linear_combination -hdet + β₂ * hα1 : α₂ * β₁ = 0)).resolve_left hα2
        left; ext p
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG2,
          r2HomG1_apply]
        constructor
        · intro heq
          have ht := congrArg SemidirectLieGroup3D.t heq
          simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one, hα1,
            zero_mul, zero_add] at ht
          exact (mul_eq_zero.mp ht).resolve_left hα2
        · intro hx
          exact SemidirectLieGroup3D.ext_coord (by simp [hx, hα1]) (by simp [hx, hβ1]) rfl
      · right
        refine ⟨α₂ / α₁, div_ne_zero hα2 hα1, fun p ↦ ?_⟩
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG1_apply]
        constructor
        · intro heq
          have ht := congrArg SemidirectLieGroup3D.t heq
          simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one] at ht
          rw [neg_mul, eq_neg_iff_add_eq_zero, div_mul_eq_mul_div, add_div' _ _ _ hα1,
            div_eq_zero_iff]
          exact Or.inl (by linarith)
        · intro ht
          have hrow1 : α₁ * p.t + α₂ * p.x = 0 := by
            rw [ht, neg_mul]; field_simp [hα1]; ring
          have hrow2 : β₁ * p.t + β₂ * p.x = 0 := by
            have hmul : α₁ * (β₁ * p.t + β₂ * p.x) = 0 := by
              linear_combination β₁ * hrow1 + p.x * hdet
            exact (mul_eq_zero.mp hmul).resolve_left hα1
          exact SemidirectLieGroup3D.ext_coord hrow1 hrow2 rfl

/-- Group homomorphism $R_2 \to G_2$, $h(t, x, y) = (t, 0, \beta_3 y)$ (lines 711–715). -/
def r2HomG2 (β₃ : ℝ) : R₂Group →* r2SubgroupG2 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) p.t 0 (β₃ * p.y)
      map_one' := SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp; ring) }
    r2SubgroupG2 (fun _ ↦ rfl)

@[simp] theorem r2HomG2_apply (β₃ : ℝ) (p : R₂Group) :
    ((r2HomG2 β₃ p : r2SubgroupG2) : R₂Group) =
      SemidirectLieGroup3D.mkCoord (θ := thetaR2) p.t 0 (β₃ * p.y) := by
  dsimp [r2HomG2]; rfl

theorem r2HomG2_ker_of_ne_zero {β₃ : ℝ} (hβ : β₃ ≠ 0) :
    (r2HomG2 β₃).ker = r2SubgroupG5 := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG5, r2HomG2_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨hy, ht⟩ ↦ SemidirectLieGroup3D.ext_coord ht rfl (by simp [hy])⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  have hy := congrArg SemidirectLieGroup3D.y heq
  simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.y_mkCoord,
    SemidirectLieGroup3D.t_one, SemidirectLieGroup3D.y_one] at ht hy
  exact ⟨(mul_eq_zero.mp hy).resolve_left hβ, ht⟩

theorem r2HomG2_ker_zero : (r2HomG2 0).ker = r2SubgroupG3 := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG3, r2HomG2_apply]
  refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord ht rfl (by simp)⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  simpa using ht

/-- Group homomorphism $R_2 \to G_3$,
$h(t, x, y) = (0, \alpha_1 t + \alpha_2 x, \beta_1 t + \beta_2 x)$ (line 795). -/
def r2HomG3 (α₁ α₂ β₁ β₂ : ℝ) : R₂Group →* r2SubgroupG3 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦
        SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 (α₁ * p.t + α₂ * p.x)
          (β₁ * p.t + β₂ * p.x)
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp; ring) }
    r2SubgroupG3 (fun _ ↦ rfl)

@[simp] theorem r2HomG3_apply (α₁ α₂ β₁ β₂ : ℝ) (p : R₂Group) :
    ((r2HomG3 α₁ α₂ β₁ β₂ p : r2SubgroupG3) : R₂Group) =
      SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 (α₁ * p.t + α₂ * p.x)
        (β₁ * p.t + β₂ * p.x) := by
  dsimp [r2HomG3]; rfl

theorem r2HomG3_ker_eq_r2HomG1_ker (α₁ α₂ β₁ β₂ : ℝ) :
    (r2HomG3 α₁ α₂ β₁ β₂).ker = (r2HomG1 α₁ α₂ β₁ β₂).ker := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG3_apply, r2HomG1_apply]
  refine ⟨fun h ↦ SemidirectLieGroup3D.ext_coord (by simpa using congrArg SemidirectLieGroup3D.x h)
      (by simpa using congrArg SemidirectLieGroup3D.y h) rfl,
    fun h ↦ SemidirectLieGroup3D.ext_coord rfl (by simpa using congrArg SemidirectLieGroup3D.t h)
      (by simpa using congrArg SemidirectLieGroup3D.x h)⟩

/-- Group homomorphisms $R_2 \to G_4$, $R_2 \to G_5$, and $R_2 \to G_6$ (lines 910–925). -/
def r2HomG4 (α β : ℝ) : R₂Group →* r2SubgroupG4 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 (α * p.t + β * p.x)
      map_one' := SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp; ring) }
    r2SubgroupG4 (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r2HomG4_apply (α β : ℝ) (p : R₂Group) :
    ((r2HomG4 α β p : r2SubgroupG4) : R₂Group) =
      SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 (α * p.t + β * p.x) := by
  dsimp [r2HomG4]; rfl

/-- Continuous group homomorphism $R_2 \to G_5$, $h(t, x, y) = (0, \alpha t + \beta x, 0)$. -/
def r2HomG5 (α β : ℝ) : R₂Group →* r2SubgroupG5 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 (α * p.t + β * p.x) 0
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp) }
    r2SubgroupG5 (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r2HomG5_apply (α β : ℝ) (p : R₂Group) :
    ((r2HomG5 α β p : r2SubgroupG5) : R₂Group) =
      SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 (α * p.t + β * p.x) 0 := by
  dsimp [r2HomG5]; rfl

/-- Continuous group homomorphism $R_2 \to G_6$, $h(t, x, y) = (\alpha t + \beta x, 0, 0)$. -/
def r2HomG6 (α β : ℝ) : R₂Group →* r2SubgroupG6 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) (α * p.t + β * p.x) 0 0
      map_one' := SemidirectLieGroup3D.ext_coord (by simp) rfl rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r2Group_mkCoord_mul, r2Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp; ring) (by simp) (by simp) }
    r2SubgroupG6 (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r2HomG6_apply (α β : ℝ) (p : R₂Group) :
    ((r2HomG6 α β p : r2SubgroupG6) : R₂Group) =
      SemidirectLieGroup3D.mkCoord (θ := thetaR2) (α * p.t + β * p.x) 0 0 := by
  dsimp [r2HomG6]; rfl

theorem r2HomG4_ker_eq (α β : ℝ) : (r2HomG4 α β).ker = (r2HomG1 α β 0 0).ker := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG4_apply, r2HomG1_apply]
  refine ⟨fun h ↦ SemidirectLieGroup3D.ext_coord
      (by simpa using congrArg SemidirectLieGroup3D.y h) (by simp) rfl,
    fun h ↦ SemidirectLieGroup3D.ext_coord rfl rfl
      (by simpa using congrArg SemidirectLieGroup3D.t h)⟩

theorem r2HomG5_ker_eq (α β : ℝ) : (r2HomG5 α β).ker = (r2HomG1 α β 0 0).ker := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG5_apply, r2HomG1_apply]
  refine ⟨fun h ↦ SemidirectLieGroup3D.ext_coord
      (by simpa using congrArg SemidirectLieGroup3D.x h) (by simp) rfl,
    fun h ↦ SemidirectLieGroup3D.ext_coord rfl
      (by simpa using congrArg SemidirectLieGroup3D.t h) rfl⟩

theorem r2HomG6_ker_eq (α β : ℝ) : (r2HomG6 α β).ker = (r2HomG1 α β 0 0).ker := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r2HomG6_apply, r2HomG1_apply]
  refine ⟨fun h ↦ SemidirectLieGroup3D.ext_coord
      (by simpa using congrArg SemidirectLieGroup3D.t h) (by simp) rfl,
    fun h ↦ SemidirectLieGroup3D.ext_coord
      (by simpa using congrArg SemidirectLieGroup3D.t h) rfl rfl⟩

end R2Homomorphisms

/-! ### 3. Observability Results on $R_2$ (Subsections 3.2.1–3.2.5) -/

section R2ObservabilityResults

private lemma hscale_r2SubgroupG4 (c : ℝ) (v : Fin 2 → ℝ)
    (hv : SemidirectLieGroup3D.mk (θ := thetaR2) 0 v ∈ r2SubgroupG4) :
    SemidirectLieGroup3D.mk (θ := thetaR2) 0 (c • v) ∈ r2SubgroupG4 := by
  rw [mem_r2SubgroupG4] at hv ⊢
  rw [SemidirectLieGroup3D.x_mk] at hv
  refine ⟨?_, rfl⟩
  rw [SemidirectLieGroup3D.x_mk]
  simp [hv.1]

private lemma hscale_r2SubgroupG5 (c : ℝ) (v : Fin 2 → ℝ)
    (hv : SemidirectLieGroup3D.mk (θ := thetaR2) 0 v ∈ r2SubgroupG5) :
    SemidirectLieGroup3D.mk (θ := thetaR2) 0 (c • v) ∈ r2SubgroupG5 := by
  rw [mem_r2SubgroupG5] at hv ⊢
  rw [SemidirectLieGroup3D.y_mk] at hv
  refine ⟨?_, rfl⟩
  rw [SemidirectLieGroup3D.y_mk]
  simp [hv.1]

private lemma eq_of_hasDerivAt_eq {f g : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (f' x) x)
    (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have hconst :=
    is_const_of_deriv_eq_zero (fun y ↦ ((hf y).sub (hg y)).differentiableAt)
      (fun y ↦ by rw [((hf y).sub (hg y)).deriv, sub_self])
  have h := hconst x 0
  simp only [Pi.sub_apply] at h
  linarith

/-- Closed-form `x`-coordinate of the drift flow on `R₂Group` for `Dstar = [[0, 1], [0, 0]]`. -/
private lemma r2FlowMap_jordanZero_x (ξ : Fin 2 → ℝ) (s : ℝ) (p : R₂Group) :
    (semidirectFlowMap thetaR2 (Matrix.of ![![0, 1], ![0, 0]]) ξ s p).x =
      p.x + s * p.y + s * p.t * ξ 0 + (s ^ 2 / 2) * (Real.exp p.t - 1) * ξ 1 := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hN_eq : N = jordanMat2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hp00 : propIntegralMatrix (jordanMat2 0) s 0 0 = s := by
    rw [propIntegralMatrix_def, cocycleMatrix_apply]
    exact eq_of_hasDerivAt_eq
      (fun r ↦ by
        have hd := hasDerivAt_cocycleMatrix_apply (jordanMat2 0) r 0 0
        rw [exp_smul_jordanMat2] at hd
        simpa [Matrix.of_apply, Matrix.cons_val_zero, Real.exp_zero] using hd)
      (fun r ↦ hasDerivAt_id r)
      (by simp) s
  have hp01 : propIntegralMatrix (jordanMat2 0) s 0 1 = s ^ 2 / 2 := by
    rw [propIntegralMatrix_def, cocycleMatrix_apply]
    exact eq_of_hasDerivAt_eq
      (fun r ↦ by
        have hd := hasDerivAt_cocycleMatrix_apply (jordanMat2 0) r 0 1
        rw [exp_smul_jordanMat2] at hd
        simpa [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero] using hd)
      (fun r ↦ by simpa using ((hasDerivAt_pow 2 r).div_const 2))
      (by simp) s
  rw [SemidirectLieGroup3D.x_def, v_semidirectFlowMap]
  dsimp only [N] at hN_eq
  rw [hN_eq, exp_smul_jordanMat2, cocycleMatrix_thetaR2]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    diagMat2_zero_zero, diagMat2_zero_one, diagMat2_one_zero, diagMat2_one_one,
    mul_zero, Real.exp_zero, mul_one, hp00, hp01, SemidirectLieGroup3D.v_apply_zero,
    SemidirectLieGroup3D.v_apply_one]
  ring

/-- **Proposition 3.1 (lines 507–544) & Proposition 3.4 (lines 669–691)** for
`K = G_4 = {t = x = 0}` (`det B ≠ 0`):
1. If `P * Dstar * P⁻¹ = jordanMat2 lam` with `(P⁻¹) 0 0 ≠ 0` (in particular for canonical
   `Dstar = jordanMat2 lam`, or whenever `P` preserves `{x = 0}`), `(X, π_K)` is locally
   observable and globally observable.
2. If `IsSimilarGL2 Dstar (rotScaleMat2 a b)` with `b ≠ 0` (for any `P ∈ GL_2(ℝ)`), `(X, π_K)` is
   locally observable and globally observable.
3. If `P * Dstar * P⁻¹ = diagMat2 lam mu` with `(P⁻¹) 0 1 = 0` (in particular for canonical
   `Dstar = diagMat2 lam mu`, or whenever `P` preserves `{x = 0}`), `(X, π_K)` is not locally
   observable (nor globally observable). -/
theorem r2Group_G1_case1_observability (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (∀ (lam : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 →
      semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG4 ∧
      semidirectIsObservable thetaR2 Dstar ξ r2SubgroupG4) ∧
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG4 ∧
      semidirectIsObservable thetaR2 Dstar ξ r2SubgroupG4) ∧
    (∀ (lam mu : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam mu →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 →
      ¬ semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG4) := by
  obtain ⟨hobs_iff, hloc_iff⟩ := semidirectIsObservable_iff_of_subset_t_eq_zero
    (θ := thetaR2) (Dstar := Dstar) (ξ := ξ) (K := r2SubgroupG4)
    (fun _ hp ↦ hp.2) hscale_r2SubgroupG4
  refine ⟨?_, ?_, ?_⟩
  · intro lam P hP hP00
    have htriv : ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := thetaR2) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈
          r2SubgroupG4) → v = 0 := by
      intro v hv
      let w : Fin 2 → ℝ := (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
      let c₀ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let c₁ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      have hlin : ∀ s : ℝ,
          c₀ * ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) 0 +
          c₁ * ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) 1 = 0 := by
        intro s
        have hs : (SemidirectLieGroup3D.mk (θ := thetaR2) 0
            (NormedSpace.exp (s • Dstar) *ᵥ v)).x = 0 := (hv s).1
        rw [SemidirectLieGroup3D.x_mk] at hs
        have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
            jordanMat2 lam := by simpa using hP
        have hconj := exp_smul_conj_mulVec P Dstar s v
        rw [hP'] at hconj
        have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v =
            (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) := by
          calc NormedSpace.exp (s • Dstar) *ᵥ v
              = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
                  NormedSpace.exp (s • Dstar)) *ᵥ v := by simp
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) := by
                rw [← hconj]
        rw [hv_eq] at hs
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c₀, c₁] using hs
      have heq0 : c₀ * w 0 + c₁ * w 1 = 0 := by
        have h0 := hlin 0
        rw [exp_smul_jordanMat2] at h0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have heq1 : c₀ * (w 0 + w 1) + c₁ * w 1 = 0 := by
        have h1 := hlin 1
        rw [exp_smul_jordanMat2] at h1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
          one_mul, zero_mul, zero_add] at h1
        have hfac : Real.exp lam * (c₀ * (w 0 + w 1) + c₁ * w 1) = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_ne_zero _)
      have hw1 : w 1 = 0 := by
        have hmul1 : c₀ * w 1 = 0 := by linear_combination heq1 - heq0
        exact (mul_eq_zero.mp hmul1).resolve_left hP00
      have hw0 : w 0 = 0 := by
        have hmul0 : c₀ * w 0 = 0 := by linear_combination heq0 - c₁ * hw1
        exact (mul_eq_zero.mp hmul0).resolve_left hP00
      have hwvec : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
      calc v = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v := by
            simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwvec, Matrix.mulVec_zero]
    exact ⟨hloc_iff.mpr htriv, hobs_iff.mpr htriv⟩
  · intro a b hb hsim
    rw [isSimilarGL2_iff] at hsim
    obtain ⟨P, hP⟩ := hsim
    have htriv : ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := thetaR2) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈
          r2SubgroupG4) → v = 0 := by
      intro v hv
      let w : Fin 2 → ℝ := (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
      let c₀ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let c₁ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      have hc_ne : c₀ ^ 2 + c₁ ^ 2 ≠ 0 := by
        intro hsum
        have hc0 : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hmul : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          simp
        have h00 := congrFun (congrFun hmul 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
        change c₀ * (P : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          c₁ * (P : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 at h00
        rw [hc0, hc1] at h00
        norm_num at h00
      have hlin : ∀ s : ℝ,
          c₀ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 0 +
          c₁ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 1 = 0 := by
        intro s
        have hs : (SemidirectLieGroup3D.mk (θ := thetaR2) 0
            (NormedSpace.exp (s • Dstar) *ᵥ v)).x = 0 := (hv s).1
        rw [SemidirectLieGroup3D.x_mk] at hs
        have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
            rotScaleMat2 a b := by simpa using hP
        have hconj := exp_smul_conj_mulVec P Dstar s v
        rw [hP'] at hconj
        have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v =
            (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
          calc NormedSpace.exp (s • Dstar) *ᵥ v
              = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
                  NormedSpace.exp (s • Dstar)) *ᵥ v := by simp
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
                rw [← hconj]
        rw [hv_eq] at hs
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c₀, c₁] using hs
      have heq0 : c₀ * w 0 + c₁ * w 1 = 0 := by
        have h0 := hlin 0
        rw [exp_smul_rotScaleMat2] at h0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have heq1 : c₀ * w 1 - c₁ * w 0 = 0 := by
        have hpi := hlin (Real.pi / (2 * b))
        rw [exp_smul_rotScaleMat2] at hpi
        have harg : Real.pi / (2 * b) * b = Real.pi / 2 := by
          calc Real.pi / (2 * b) * b = (Real.pi / 2) * (b / b) := by ring
            _ = Real.pi / 2 := by rw [div_self hb, mul_one]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harg, Real.cos_pi_div_two,
          Real.sin_pi_div_two, rotScaleMat2_zero_zero, rotScaleMat2_zero_one,
          rotScaleMat2_one_zero, rotScaleMat2_one_one, Matrix.smul_apply,
          smul_eq_mul, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hpi
        have hfac : Real.exp (Real.pi / (2 * b) * a) * (c₀ * w 1 - c₁ * w 0) = 0 := by
          linarith
        exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_ne_zero _)
      have hw0 : w 0 = 0 := by
        have hmul0 : (c₀ ^ 2 + c₁ ^ 2) * w 0 = 0 := by
          linear_combination c₀ * heq0 - c₁ * heq1
        exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
      have hw1 : w 1 = 0 := by
        have hmul1 : (c₀ ^ 2 + c₁ ^ 2) * w 1 = 0 := by
          linear_combination c₁ * heq0 + c₀ * heq1
        exact (mul_eq_zero.mp hmul1).resolve_left hc_ne
      have hwvec : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
      calc v = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v := by
            simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwvec, Matrix.mulVec_zero]
    exact ⟨hloc_iff.mpr htriv, hobs_iff.mpr htriv⟩
  · intro lam mu P hP hP01 hloc
    let v₀ : Fin 2 → ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) h0
      simp [v₀, Matrix.mulVec_mulVec] at h1
    apply hloc_iff.mp hloc v₀ (fun s ↦ ?_) |> hv₀
    rw [mem_r2SubgroupG4]
    refine ⟨?_, rfl⟩
    rw [SemidirectLieGroup3D.x_mk]
    have hPv : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v₀ = ![0, 1] := by
      simp [v₀, Matrix.mulVec_mulVec]
    have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        diagMat2 lam mu := by simpa using hP
    have hconj := exp_smul_conj_mulVec P Dstar s v₀
    rw [hP', hPv] at hconj
    have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v₀ =
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![0, 1]) := by
      calc NormedSpace.exp (s • Dstar) *ᵥ v₀
          = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
              NormedSpace.exp (s • Dstar)) *ᵥ v₀ := by simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v₀)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![0, 1]) := by
            rw [← hconj]
    rw [hv_eq, exp_smul_diagMat2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP01]

/-- **Proposition 3.2 (lines 567–584) & Proposition 3.9 (lines 875–888)**:
for `K = G` (`⊤`) and `K = {t = 0}` (`r2SubgroupG3`), `(X, π_K)` is never locally observable; for
`K = {t = -c * x}`, `(X, π_K)` is not locally observable whenever `Dstar 0 1 = 0` (so the vertical
line `{0} × {0} × ℝ` is invariant under `exp(s • Dstar)`). -/
theorem r2Group_G1_case2_not_locallyObservable (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (¬ semidirectIsLocallyObservable thetaR2 Dstar ξ ⊤) ∧
    (¬ semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG3) ∧
    (Dstar 0 1 = 0 → ∀ (K : Subgroup R₂Group) (c : ℝ),
      (∀ p : R₂Group, p ∈ K ↔ p.t = -c * p.x) →
      ¬ semidirectIsLocallyObservable thetaR2 Dstar ξ K) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ trivial)
  · exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ rfl)
  · intro hD01 K c hK
    have hexp0 : ∀ s : ℝ, (NormedSpace.exp (s • Dstar)) 0 1 = 0 := by
      intro s
      have hprod : Real.exp (-s * Dstar 1 1) * (NormedSpace.exp (s • Dstar)) 0 1 = 0 := by
        have hconst :=
          is_const_of_deriv_eq_zero
            (fun r : ℝ ↦
              (((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id r).neg.mul_const (Dstar 1 1))).mul
                (hasDerivAt_exp_smul_matrix_elem Dstar r 0 1)).differentiableAt)
            (fun r : ℝ ↦ by
              rw [(((Real.hasDerivAt_exp _).comp r
                  ((hasDerivAt_id r).neg.mul_const (Dstar 1 1))).mul
                (hasDerivAt_exp_smul_matrix_elem Dstar r 0 1)).deriv]
              simp only [Matrix.mul_apply, Fin.sum_univ_two, hD01, mul_zero, zero_add,
                Function.comp_apply]
              ring)
        have h0 := hconst s 0
        dsimp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, id_eq] at h0
        rw [neg_zero, zero_mul, Real.exp_zero, zero_smul, NormedSpace.exp_zero, one_mul] at h0
        exact h0
      exact (mul_eq_zero.mp hprod).resolve_left (Real.exp_ne_zero _)
    exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun a s ↦ by
        rw [hK]
        simp [SemidirectLieGroup3D.t_mk, SemidirectLieGroup3D.x_mk, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hexp0 s])

/-- **Counterexample to Proposition 3.2 (lines 578–584) & Proposition 3.9
(lines 883–887) for `K = {t = -c * x}` (`c ≠ 0`)**:
when `Dstar = [[0, 1], [0, 0]]` and `ξ = ![0, 1]`, `I = {1}` and `(X, π_K)` is both locally
observable and globally observable on `R₂Group`. -/
theorem r2Group_G1_case2_line_kernel_counterexample {K : Subgroup R₂Group} {c : ℝ} (hc : c ≠ 0)
    (hK : ∀ p : R₂Group, p ∈ K ↔ p.t = -c * p.x) :
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let ξ : Fin 2 → ℝ := ![0, 1]
    semidirectIndistinguishableSet thetaR2 N ξ K = {1} ∧
    semidirectIsLocallyObservable thetaR2 N ξ K ∧
    semidirectIsObservable thetaR2 N ξ K := by
  dsimp only
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let ξ : Fin 2 → ℝ := ![0, 1]
  have hobs : semidirectIsObservable thetaR2 N ξ K := by
    rw [semidirectIsObservable_def]
    intro x₁ x₂ hxne
    have hval : ∀ s : ℝ,
        (semidirectFlowMap thetaR2 N ξ s x₁ *
          (semidirectFlowMap thetaR2 N ξ s x₂)⁻¹).t +
        c * (semidirectFlowMap thetaR2 N ξ s x₁ *
          (semidirectFlowMap thetaR2 N ξ s x₂)⁻¹).x =
          ((x₁.t - x₂.t) + c * (x₁.x - x₂.x)) +
          s * (c * (x₁.y - x₂.y)) +
          s ^ 2 * ((c / 2) * (Real.exp x₁.t - Real.exp x₂.t)) := by
      intro s
      have h1 : (semidirectFlowMap thetaR2 N ξ s x₁).x =
          x₁.x + s * x₁.y + (s ^ 2 / 2) * (Real.exp x₁.t - 1) := by
        simpa [N, ξ] using r2FlowMap_jordanZero_x ξ s x₁
      have h2 : (semidirectFlowMap thetaR2 N ξ s x₂).x =
          x₂.x + s * x₂.y + (s ^ 2 / 2) * (Real.exp x₂.t - 1) := by
        simpa [N, ξ] using r2FlowMap_jordanZero_x ξ s x₂
      have ht1 : (semidirectFlowMap thetaR2 N ξ s x₁).t = x₁.t := t_semidirectFlowMap _ _ _ _ _
      have ht2 : (semidirectFlowMap thetaR2 N ξ s x₂).t = x₂.t := t_semidirectFlowMap _ _ _ _ _
      rw [SemidirectLieGroup3D.x_def, SemidirectLieGroup3D.t_mul, SemidirectLieGroup3D.t_inv,
        SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.v_inv, ht1, ht2]
      simp only [Pi.add_apply, Pi.neg_apply, exp_smul_thetaR2, diagMat2_zero_zero,
        diagMat2_zero_one, diagMat2_one_zero, diagMat2_one_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, SemidirectLieGroup3D.v_apply_zero, h1, h2]
      ring
    by_contra hnone
    push Not at hnone
    have hP0 : (semidirectFlowMap thetaR2 N ξ 0 x₁ *
        (semidirectFlowMap thetaR2 N ξ 0 x₂)⁻¹).t +
        c * (semidirectFlowMap thetaR2 N ξ 0 x₁ *
          (semidirectFlowMap thetaR2 N ξ 0 x₂)⁻¹).x = 0 := by
      have h0 := hnone 0 le_rfl
      rw [cosetProj_eq_iff, hK] at h0
      linarith
    have hP1 : (semidirectFlowMap thetaR2 N ξ 1 x₁ *
        (semidirectFlowMap thetaR2 N ξ 1 x₂)⁻¹).t +
        c * (semidirectFlowMap thetaR2 N ξ 1 x₁ *
          (semidirectFlowMap thetaR2 N ξ 1 x₂)⁻¹).x = 0 := by
      have h1 := hnone 1 zero_le_one
      rw [cosetProj_eq_iff, hK] at h1
      linarith
    have hP2 : (semidirectFlowMap thetaR2 N ξ 2 x₁ *
        (semidirectFlowMap thetaR2 N ξ 2 x₂)⁻¹).t +
        c * (semidirectFlowMap thetaR2 N ξ 2 x₁ *
          (semidirectFlowMap thetaR2 N ξ 2 x₂)⁻¹).x = 0 := by
      have h2 := hnone 2 (by norm_num)
      rw [cosetProj_eq_iff, hK] at h2
      linarith
    rw [hval 0] at hP0
    rw [hval 1] at hP1
    rw [hval 2] at hP2
    have hquad : (c / 2) * (Real.exp x₁.t - Real.exp x₂.t) = 0 := by linarith
    have hexp_eq : Real.exp x₁.t = Real.exp x₂.t :=
      sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left (div_ne_zero hc two_ne_zero))
    have ht : x₁.t = x₂.t := Real.exp_injective hexp_eq
    rw [ht] at hP0 hP1
    have hy : x₁.y = x₂.y := by
      have hcy : c * (x₁.y - x₂.y) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcy).resolve_left hc)
    have hx : x₁.x = x₂.x := by
      have hcx : c * (x₁.x - x₂.x) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcx).resolve_left hc)
    exact hxne (SemidirectLieGroup3D.ext_coord ht.symm hx.symm hy.symm)
  have hflow1 : ∀ s : ℝ, semidirectFlowMap thetaR2 N ξ s 1 = 1 := fun s ↦
    SemidirectLieGroup3D.ext (by simp [t_semidirectFlowMap]) (by simp)
  refine ⟨?_, hobs.isLocallyObservable, hobs⟩
  ext p
  rw [mem_semidirectIndistinguishableSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun h1 s ↦ ?_⟩
  · by_contra hp1
    obtain ⟨s, _, hne⟩ := (semidirectIsObservable_def _ _ _ _).mp hobs 1 p hp1
    apply hne
    rw [cosetProj_eq_iff, hflow1 s, one_mul]
    exact K.inv_mem (hp s)
  · rw [h1, hflow1 s]
    exact K.one_mem

/-- **Remark 3.3 (lines 586–665)** for `K = G_2 = {x = 0}`:
1. If `Dstar = diagMat2 0 mu` (`mu ≠ 0`), `(X, π_K)` is not locally observable.
2. If `Dstar = [[0, 1], [0, 0]]`, `I = {1}` (and `(X, π_K)` is locally observable) if and only if
   `ξ 1 ≠ 0` (`ξ₂ ≠ 0`), with concrete counterexample at `ξ = ![1, 0]` (`ξ ≠ 0` yet `ξ₂ = 0`). -/
theorem r2Group_G1_remark_example (ξ : Fin 2 → ℝ) :
    (∀ mu : ℝ, ¬ semidirectIsLocallyObservable thetaR2 (diagMat2 0 mu) ξ r2SubgroupG2) ∧
    (semidirectIndistinguishableSet thetaR2 (Matrix.of ![![0, 1], ![0, 0]]) ξ r2SubgroupG2 = {1} ↔
      ξ 1 ≠ 0) ∧
    (semidirectIsLocallyObservable thetaR2 (Matrix.of ![![0, 1], ![0, 0]]) ξ r2SubgroupG2 ↔
      ξ 1 ≠ 0) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hN_eq : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = jordanMat2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hflowN := r2FlowMap_jordanZero_x ξ
  have hI_iff : semidirectIndistinguishableSet thetaR2 N ξ r2SubgroupG2 = {1} ↔ ξ 1 ≠ 0 := by
    constructor
    · intro hI hξ1
      have hmem : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 1 0 (-ξ 0) ∈
          semidirectIndistinguishableSet thetaR2 N ξ r2SubgroupG2 :=
        (mem_semidirectIndistinguishableSet_iff _ _ _ _ _).mpr fun s ↦ by
          rw [mem_r2SubgroupG2, hflowN]
          simp [hξ1]
      rw [hI, Set.mem_singleton_iff] at hmem
      exact one_ne_zero (congrArg SemidirectLieGroup3D.t hmem)
    · intro hξ1
      ext p
      rw [mem_semidirectIndistinguishableSet_iff, Set.mem_singleton_iff]
      constructor
      · intro hp
        have hx0 : p.x = 0 := by
          have h0 := hp 0
          rw [mem_r2SubgroupG2, hflowN] at h0
          simpa using h0
        have hpoly : ∀ s : ℝ,
            s * (p.y + p.t * ξ 0) + (s ^ 2 / 2) * (Real.exp p.t - 1) * ξ 1 = 0 := fun s ↦ by
          have hs := hp s
          rw [mem_r2SubgroupG2, hflowN, hx0] at hs
          linarith
        have h1 := hpoly 1
        have h2 := hpoly 2
        have hquad : (Real.exp p.t - 1) * ξ 1 = 0 := by linarith
        have hexp1 : Real.exp p.t = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right hξ1)
        have ht0 : p.t = 0 := Real.exp_injective (by simpa using hexp1)
        have hy0 : p.y = 0 := by
          rw [ht0, Real.exp_zero] at h1
          linarith
        exact SemidirectLieGroup3D.ext_coord ht0 hx0 hy0
      · rintro rfl s
        rw [mem_r2SubgroupG2, hflowN]
        simp
  refine ⟨?_, hI_iff, ?_⟩
  · intro mu
    exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun a s ↦ by
        rw [mem_r2SubgroupG2, SemidirectLieGroup3D.x_mk, exp_smul_diagMat2]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · constructor
    · intro hloc
      by_contra hξ1
      have hcont : Continuous
          (fun t : ℝ ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) t 0 (-t * ξ 0)) :=
        continuous_id.prodMk (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_id.neg.mul continuous_const)
      have h0 : SemidirectLieGroup3D.mkCoord (θ := thetaR2) (0 : ℝ) 0 (-(0 : ℝ) * ξ 0) = 1 :=
        SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
      have hcontAt : ContinuousAt
          (fun t : ℝ ↦ SemidirectLieGroup3D.mkCoord (θ := thetaR2) t 0 (-t * ξ 0)) 0 :=
        hcont.continuousAt
      rw [ContinuousAt, h0] at hcontAt
      have hnhds := hcontAt ((semidirectIsLocallyObservable_def _ _ _ _).mp hloc 1)
      rw [Filter.mem_map, Metric.mem_nhds_iff] at hnhds
      obtain ⟨δ, hδpos, hball⟩ := hnhds
      have ht_mem : (δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
        linarith
      have ht_ne : SemidirectLieGroup3D.mkCoord (θ := thetaR2) (δ / 2) 0 (-(δ / 2) * ξ 0) ≠ 1 :=
        fun h1 ↦ (half_pos hδpos).ne' (congrArg SemidirectLieGroup3D.t h1)
      obtain ⟨s, _, hne⟩ := hball ht_mem ht_ne
      apply hne
      have hflow1 : semidirectFlowMap thetaR2 N ξ s 1 = 1 :=
        SemidirectLieGroup3D.ext (by simp [t_semidirectFlowMap]) (by simp)
      rw [cosetProj_eq_iff, hflow1, one_mul, mem_r2SubgroupG2]
      have hinv_x : ∀ q : R₂Group, q⁻¹.x = 0 ↔ q.x = 0 := fun q ↦ by
        rw [SemidirectLieGroup3D.x_def, SemidirectLieGroup3D.v_inv, exp_smul_thetaR2]
        simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagMat2_zero_zero,
          diagMat2_zero_one, one_mul, zero_mul, add_zero, neg_eq_zero, SemidirectLieGroup3D.x_def]
      rw [hinv_x, hflowN]
      simp [hξ1]; ring
    · intro hξ1
      rw [semidirectIsLocallyObservable_def]
      intro x₁
      refine Filter.Eventually.of_forall fun x₂ hxne ↦ ?_
      by_cases ht : x₁.t = x₂.t
      · by_cases hx : x₁.x = x₂.x
        · have hyne : x₁.y ≠ x₂.y := fun hy ↦
            hxne (SemidirectLieGroup3D.ext_coord ht.symm hx.symm hy.symm)
          refine ⟨1, zero_le_one, ?_⟩
          rw [cosetProj_ne_iff]
          have h1eq : x₁ = SemidirectLieGroup3D.mk x₁.t x₁.v := rfl
          have h2eq : x₂ = SemidirectLieGroup3D.mk x₁.t x₂.v :=
            SemidirectLieGroup3D.ext ht.symm rfl
          rw [h1eq, h2eq, semidirectFlowMap_mul_inv_same_t, mem_r2SubgroupG2,
            SemidirectLieGroup3D.x_mk, hN_eq, exp_smul_jordanMat2]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
            one_mul, Real.exp_zero, zero_add, Pi.sub_apply,
            SemidirectLieGroup3D.v_apply_zero, SemidirectLieGroup3D.v_apply_one, hx, sub_self]
          exact sub_ne_zero.mpr hyne
        · refine ⟨0, le_rfl, ?_⟩
          rw [cosetProj_ne_iff]
          have h1eq : x₁ = SemidirectLieGroup3D.mk x₁.t x₁.v := rfl
          have h2eq : x₂ = SemidirectLieGroup3D.mk x₁.t x₂.v :=
            SemidirectLieGroup3D.ext ht.symm rfl
          rw [h1eq, h2eq, semidirectFlowMap_mul_inv_same_t, mem_r2SubgroupG2,
            SemidirectLieGroup3D.x_mk, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
          simp only [Pi.sub_apply, SemidirectLieGroup3D.v_apply_zero, sub_eq_zero]
          exact hx
      · by_cases hx : x₁.x = x₂.x
        · have hexp_ne : Real.exp x₁.t - Real.exp x₂.t ≠ 0 :=
            sub_ne_zero.mpr (Real.exp_injective.ne ht)
          have hcoeff : ((Real.exp x₁.t - Real.exp x₂.t) * ξ 1) / 2 ≠ 0 :=
            div_ne_zero (mul_ne_zero hexp_ne hξ1) (by norm_num)
          have hval : ∀ s : ℝ, (semidirectFlowMap thetaR2 N ξ s x₁ *
              (semidirectFlowMap thetaR2 N ξ s x₂)⁻¹).x =
              s * ((x₁.y - x₂.y) + (x₁.t - x₂.t) * ξ 0) +
                s ^ 2 * (((Real.exp x₁.t - Real.exp x₂.t) * ξ 1) / 2) := by
            intro s
            have h1 : (semidirectFlowMap thetaR2 N ξ s x₁).x =
                x₁.x + s * x₁.y + s * x₁.t * ξ 0 + (s ^ 2 / 2) * (Real.exp x₁.t - 1) * ξ 1 :=
              hflowN s x₁
            have h2 : (semidirectFlowMap thetaR2 N ξ s x₂).x =
                x₂.x + s * x₂.y + s * x₂.t * ξ 0 + (s ^ 2 / 2) * (Real.exp x₂.t - 1) * ξ 1 :=
              hflowN s x₂
            have ht1 : (semidirectFlowMap thetaR2 N ξ s x₁).t = x₁.t :=
              t_semidirectFlowMap _ _ _ _ _
            have ht2 : (semidirectFlowMap thetaR2 N ξ s x₂).t = x₂.t :=
              t_semidirectFlowMap _ _ _ _ _
            rw [SemidirectLieGroup3D.x_def, SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.v_inv,
              ht1, ht2]
            simp only [Pi.add_apply, Pi.neg_apply, exp_smul_thetaR2, diagMat2_zero_zero,
              diagMat2_zero_one, diagMat2_one_zero, diagMat2_one_one, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two, SemidirectLieGroup3D.v_apply_zero, h1, h2, hx]
            ring
          by_cases hs1 : (semidirectFlowMap thetaR2 N ξ 1 x₁ *
              (semidirectFlowMap thetaR2 N ξ 1 x₂)⁻¹).x = 0
          · refine ⟨2, by norm_num, ?_⟩
            rw [cosetProj_ne_iff, mem_r2SubgroupG2, hval 2]
            have h1 := hval 1
            rw [hs1] at h1
            intro h2
            apply hcoeff
            linear_combination (h2 + 2 * h1) / 2
          · refine ⟨1, zero_le_one, ?_⟩
            rwa [cosetProj_ne_iff, mem_r2SubgroupG2]
        · refine ⟨0, le_rfl, ?_⟩
          rw [cosetProj_ne_iff, semidirectFlowMap_zero, semidirectFlowMap_zero, mem_r2SubgroupG2,
            SemidirectLieGroup3D.x_def, SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.v_inv]
          simp only [Pi.add_apply, Pi.neg_apply, exp_smul_thetaR2, diagMat2_zero_zero,
            diagMat2_zero_one, diagMat2_one_zero, diagMat2_one_one, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, SemidirectLieGroup3D.v_apply_zero,
            one_mul, zero_mul, add_zero, add_neg_eq_zero]
          exact hx

/-- Concrete counterexample for Remark 3.3: at `ξ = ![1, 0]` (`ξ ≠ 0` yet
`ξ 1 = 0`), `I` contains the non-discrete line `{(t, 0, -t) : t ∈ ℝ}` and `(X, π_K)` is not
locally observable. -/
theorem r2Group_G1_remark_nilpotent_counterexample :
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let ξ : Fin 2 → ℝ := ![1, 0]
    ξ ≠ 0 ∧ ξ 1 = 0 ∧
    semidirectIndistinguishableSet thetaR2 N ξ r2SubgroupG2 ≠ {1} ∧
    ¬ semidirectIsLocallyObservable thetaR2 N ξ r2SubgroupG2 := by
  dsimp only
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), rfl, ?_, ?_⟩
  · intro hI
    have hne : (![1, 0] : Fin 2 → ℝ) 1 ≠ 0 := (r2Group_G1_remark_example ![1, 0]).2.1.mp hI
    exact hne rfl
  · intro hloc
    have hne : (![1, 0] : Fin 2 → ℝ) 1 ≠ 0 := (r2Group_G1_remark_example ![1, 0]).2.2.mp hloc
    exact hne rfl

/-- **Proposition 3.5 (lines 724–759), Proposition 3.6 (lines 763–767), &
Remark 3.7 (lines 769–779)** for subgroup $G_2$:
1. For `K = G_5 = {t = y = 0}` (`β₃ ≠ 0`):
   - If `IsSimilarGL2 Dstar (rotScaleMat2 a b)` with `b ≠ 0` (for any `P ∈ GL_2(ℝ)`),
     `(X, π_K)` is locally observable and observable.
   - If `P * Dstar * P⁻¹ = diagMat2 lam mu` with `(P⁻¹) 1 0 = 0` (in particular for canonical
     `Dstar = diagMat2 lam mu`, or whenever `P` preserves `{y = 0}`), `(X, π_K)` is not locally
     observable.
   - If `P * Dstar * P⁻¹ = jordanMat2 lam` with `(P⁻¹) 1 0 = 0` (in particular for canonical
     `Dstar = jordanMat2 lam`, or whenever `P` preserves `{y = 0}`), `(X, π_K)` is not locally
     observable.
2. For `K = G_3 = {t = 0}` (`β₃ = 0`), `(X, π_K)` is not locally observable. -/
theorem r2Group_G2_observability (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG5 ∧
      semidirectIsObservable thetaR2 Dstar ξ r2SubgroupG5) ∧
    (∀ (lam mu : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam mu →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG5) ∧
    (∀ (lam : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG5) ∧
    (¬ semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG3) := by
  obtain ⟨hobs_iff, hloc_iff⟩ := semidirectIsObservable_iff_of_subset_t_eq_zero
    (θ := thetaR2) (Dstar := Dstar) (ξ := ξ) (K := r2SubgroupG5)
    (fun _ hp ↦ hp.2) hscale_r2SubgroupG5
  refine ⟨?_, ?_, ?_, (r2Group_G1_case2_not_locallyObservable Dstar ξ).2.1⟩
  · intro a b hb hsim
    rw [isSimilarGL2_iff] at hsim
    obtain ⟨P, hP⟩ := hsim
    have htriv : ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := thetaR2) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈
          r2SubgroupG5) → v = 0 := by
      intro v hv
      let w : Fin 2 → ℝ := (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
      let c₀ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      let c₁ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      have hc_ne : c₀ ^ 2 + c₁ ^ 2 ≠ 0 := by
        intro hsum
        have hc0 : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hmul : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          simp
        have h11 := congrFun (congrFun hmul 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
        change c₀ * (P : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
          c₁ * (P : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 at h11
        rw [hc0, hc1] at h11
        norm_num at h11
      have hlin : ∀ s : ℝ,
          c₀ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 0 +
          c₁ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 1 = 0 := by
        intro s
        have hs : (SemidirectLieGroup3D.mk (θ := thetaR2) 0
            (NormedSpace.exp (s • Dstar) *ᵥ v)).y = 0 := (hv s).1
        rw [SemidirectLieGroup3D.y_mk] at hs
        have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
            rotScaleMat2 a b := by simpa using hP
        have hconj := exp_smul_conj_mulVec P Dstar s v
        rw [hP'] at hconj
        have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v =
            (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
          calc NormedSpace.exp (s • Dstar) *ᵥ v
              = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
                  NormedSpace.exp (s • Dstar)) *ᵥ v := by simp
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
                rw [← hconj]
        rw [hv_eq] at hs
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c₀, c₁] using hs
      have heq0 : c₀ * w 0 + c₁ * w 1 = 0 := by
        have h0 := hlin 0
        rw [exp_smul_rotScaleMat2] at h0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have heq1 : c₀ * w 1 - c₁ * w 0 = 0 := by
        have hpi := hlin (Real.pi / (2 * b))
        rw [exp_smul_rotScaleMat2] at hpi
        have harg : Real.pi / (2 * b) * b = Real.pi / 2 := by
          calc Real.pi / (2 * b) * b = (Real.pi / 2) * (b / b) := by ring
            _ = Real.pi / 2 := by rw [div_self hb, mul_one]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harg, Real.cos_pi_div_two,
          Real.sin_pi_div_two, rotScaleMat2_zero_zero, rotScaleMat2_zero_one,
          rotScaleMat2_one_zero, rotScaleMat2_one_one, Matrix.smul_apply,
          smul_eq_mul, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hpi
        have hfac : Real.exp (Real.pi / (2 * b) * a) * (c₀ * w 1 - c₁ * w 0) = 0 := by
          linarith
        exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_ne_zero _)
      have hw0 : w 0 = 0 := by
        have hmul0 : (c₀ ^ 2 + c₁ ^ 2) * w 0 = 0 := by
          linear_combination c₀ * heq0 - c₁ * heq1
        exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
      have hw1 : w 1 = 0 := by
        have hmul1 : (c₀ ^ 2 + c₁ ^ 2) * w 1 = 0 := by
          linear_combination c₁ * heq0 + c₀ * heq1
        exact (mul_eq_zero.mp hmul1).resolve_left hc_ne
      have hwvec : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
      calc v = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v := by
            simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwvec, Matrix.mulVec_zero]
    exact ⟨hloc_iff.mpr htriv, hobs_iff.mpr htriv⟩
  · intro lam mu P hP hP10 hloc
    let v₀ : Fin 2 → ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) h0
      simp [v₀, Matrix.mulVec_mulVec] at h1
    apply hloc_iff.mp hloc v₀ (fun s ↦ ?_) |> hv₀
    rw [mem_r2SubgroupG5]
    refine ⟨?_, rfl⟩
    rw [SemidirectLieGroup3D.y_mk]
    have hPv : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v₀ = ![1, 0] := by
      simp [v₀, Matrix.mulVec_mulVec]
    have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        diagMat2 lam mu := by simpa using hP
    have hconj := exp_smul_conj_mulVec P Dstar s v₀
    rw [hP', hPv] at hconj
    have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v₀ =
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![1, 0]) := by
      calc NormedSpace.exp (s • Dstar) *ᵥ v₀
          = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
              NormedSpace.exp (s • Dstar)) *ᵥ v₀ := by simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v₀)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![1, 0]) := by
            rw [← hconj]
    rw [hv_eq, exp_smul_diagMat2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP10]
  · intro lam P hP hP10 hloc
    let v₀ : Fin 2 → ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) h0
      simp [v₀, Matrix.mulVec_mulVec] at h1
    apply hloc_iff.mp hloc v₀ (fun s ↦ ?_) |> hv₀
    rw [mem_r2SubgroupG5]
    refine ⟨?_, rfl⟩
    rw [SemidirectLieGroup3D.y_mk]
    have hPv : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v₀ = ![1, 0] := by
      simp [v₀, Matrix.mulVec_mulVec]
    have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        jordanMat2 lam := by simpa using hP
    have hconj := exp_smul_conj_mulVec P Dstar s v₀
    rw [hP', hPv] at hconj
    have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v₀ =
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (NormedSpace.exp (s • jordanMat2 lam) *ᵥ ![1, 0]) := by
      calc NormedSpace.exp (s • Dstar) *ᵥ v₀
          = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
              NormedSpace.exp (s • Dstar)) *ᵥ v₀ := by simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v₀)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (NormedSpace.exp (s • jordanMat2 lam) *ᵥ ![1, 0]) := by
            rw [← hconj]
    rw [hv_eq, exp_smul_jordanMat2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP10]

/-- **Propositions 3.8, 3.9, & 3.10 (lines 832–906)** for
subgroup $G_3$ and **Subsubsection 3.2.5 (lines 908–925)** for $G_4, G_5, G_6$:
when $\det B \ne 0$ for $h : R_2 \to G_3$, $\ker h = G_4 = \{t = x = 0\}$ so observability matches
`r2Group_G1_case1_observability`; when $\det B = 0$ (or for $h : R_2 \to G_4, G_5, G_6$), all
kernels except $\{x = 0\}$ fail local observability. -/
theorem r2Group_G3_G4_G5_G6_observability (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    {α₁ α₂ β₁ β₂ : ℝ} (hdet : α₁ * β₂ - α₂ * β₁ ≠ 0) :
    (r2HomG3 α₁ α₂ β₁ β₂).ker = r2SubgroupG4 ∧
    (∀ (lam : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 →
      semidirectIsLocallyObservable thetaR2 Dstar ξ (r2HomG3 α₁ α₂ β₁ β₂).ker ∧
      semidirectIsObservable thetaR2 Dstar ξ (r2HomG3 α₁ α₂ β₁ β₂).ker) ∧
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable thetaR2 Dstar ξ (r2HomG3 α₁ α₂ β₁ β₂).ker ∧
      semidirectIsObservable thetaR2 Dstar ξ (r2HomG3 α₁ α₂ β₁ β₂).ker) := by
  have hker : (r2HomG3 α₁ α₂ β₁ β₂).ker = r2SubgroupG4 := by
    rw [r2HomG3_ker_eq_r2HomG1_ker, r2HomG1_ker_of_det_ne_zero hdet]
  obtain ⟨hjord, hrot, _⟩ := r2Group_G1_case1_observability Dstar ξ
  refine ⟨hker, ?_, ?_⟩
  · intro lam P hP hP00; rw [hker]; exact hjord lam P hP hP00
  · intro a b hb hsim; rw [hker]; exact hrot a b hb hsim

end R2ObservabilityResults

end
end Papers.arxiv_2503_19899
