module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Spherical Coordinates and Jacobian Gram Determinant

This module formalizes the spherical coordinate parameterization
$h : \Phi \to \mathbb{S}^{n-1}$ (`\label{eq:spherical}`), the parameter domain
$\Phi = [0, \pi]^{n-2} \times [0, 2\pi)$, the Jacobian factor
$\prod_{i=1}^{n-2} \sin^{n-1-i}(\phi_i)$, and the Gram determinant identity
$\sqrt{\det(Dh(\phi)^\top Dh(\phi))} = \prod_{i=1}^{n-2} \sin^{n-1-i}(\phi_i)$
(`\label{eq:determinantForm}`).

## Main declarations

- `sphericalCoord`, `sphericalCoord_two_zero`, `sphericalCoord_two_one`,
  `sphericalCoord_succ_zero`, `sphericalCoord_succ_succ`, `sphericalCoord_zero`,
  `sphericalCoord_mid`, `sphericalCoord_penultimate`, `sphericalCoord_last`,
  `norm_sphericalCoord_eq_one`, `sphericalCoord_mem_sphere`: the spherical coordinate
  parameterization and its coordinate and norm identities.
- `sphericalBox`, `sphericalOpenBox`, `sphericalJacobianFactor`: the domain $\Phi$, its
  open interior $\Phi^\circ$, and the Jacobian product factor.
- `sphericalJacobianMatrix`, `normDet_fderiv_sphericalCoord`, `sqrt_det_gram_sphericalCoord`:
  the Jacobian matrix $Dh(\phi)$ and the Gram determinant identity.

## Source correspondence

- `elementary.tex` (`\label{eq:spherical}`, `\label{eq:determinantForm}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set Filter Module
open scoped ENNReal Topology

public section

/-! ### Spherical Coordinate Parameterization -/

/-- Spherical coordinate parameterization $h : \mathbb{R}^{n-1} \to \mathbb{R}^n$
(`\label{eq:spherical}`). -/
noncomputable def sphericalCoord : {n : ℕ} → (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin n)
  | 0, _ => WithLp.toLp 2 Fin.elim0
  | 1, _ => WithLp.toLp 2 (fun _ ↦ 1)
  | 2, φ => WithLp.toLp 2 fun k ↦
      if k.1 = 0 then Real.sin (φ ⟨0, Nat.zero_lt_one⟩) else Real.cos (φ ⟨0, Nat.zero_lt_one⟩)
  | m + 3, φ => WithLp.toLp 2 <|
      Fin.cons (Real.cos (φ ⟨0, by omega⟩))
        (fun j ↦ Real.sin (φ ⟨0, by omega⟩) * (sphericalCoord (Fin.tail φ)).ofLp j)

@[simp]
lemma sphericalCoord_two_zero (φ : Fin 1 → ℝ) :
    (sphericalCoord (n := 2) φ).ofLp 0 = Real.sin (φ 0) := by
  simp [sphericalCoord]

@[simp]
lemma sphericalCoord_two_one (φ : Fin 1 → ℝ) :
    (sphericalCoord (n := 2) φ).ofLp 1 = Real.cos (φ 0) := by
  simp [sphericalCoord]

@[simp]
lemma sphericalCoord_succ_zero {m : ℕ} (φ : Fin (m + 2) → ℝ) :
    (sphericalCoord (n := m + 3) φ).ofLp 0 = Real.cos (φ 0) := by
  simp [sphericalCoord]

@[simp]
lemma sphericalCoord_succ_succ {m : ℕ} (φ : Fin (m + 2) → ℝ) (j : Fin (m + 2)) :
    (sphericalCoord (n := m + 3) φ).ofLp j.succ =
      Real.sin (φ 0) * (sphericalCoord (n := m + 2) (Fin.tail φ)).ofLp j := by
  simp [sphericalCoord]

/-- Closed-form first coordinate of $h(\phi)$ for $n \ge 3$. -/
lemma sphericalCoord_zero {n : ℕ} (hn : 3 ≤ n) (φ : Fin (n - 1) → ℝ) :
    (sphericalCoord φ).ofLp ⟨0, by omega⟩ = Real.cos (φ ⟨0, by omega⟩) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' => exact sphericalCoord_succ_zero φ

/-- Closed-form intermediate coordinate $k$ ($1 \le k \le n - 3$) of $h(\phi)$. -/
lemma sphericalCoord_mid {n : ℕ} (hn : 4 ≤ n) (φ : Fin (n - 1) → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 3) :
    (sphericalCoord φ).ofLp ⟨k, by omega⟩ =
      Real.cos (φ ⟨k, by omega⟩) * ∏ i : Fin k, Real.sin (φ ⟨i.1, by omega⟩) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
        have hidx : (⟨1 + j, by omega⟩ : Fin (m'' + 3)) =
            (⟨j, by omega⟩ : Fin (m'' + 2)).succ := by
          ext; simp [Nat.add_comm]
        rw [hidx, sphericalCoord_succ_succ]
        cases j with
        | zero =>
          rw [sphericalCoord_zero (by omega), Fin.prod_univ_one]
          simp [Fin.tail, mul_comm]
        | succ j' =>
          have hih := ih (by omega) (Fin.tail φ) (j' + 1) (by omega) (by omega)
          rw [hih, Fin.prod_univ_succ]
          simp only [Fin.tail, Fin.succ_mk, Fin.val_zero, Fin.val_succ]
          have hcos : (⟨j' + 1 + 1, by omega⟩ : Fin (m'' + 2)) =
              ⟨1 + (j' + 1), by omega⟩ := by
            ext; simp [Nat.add_comm]
          have h1 : 1 + (j' + 1) = j' + 2 := by omega
          have hreidx : (∏ i : Fin (1 + (j' + 1)), Real.sin (φ ⟨i.1, by omega⟩)) =
              ∏ i : Fin (j' + 2), Real.sin (φ ⟨i.1, by omega⟩) :=
            Finset.prod_equiv (finCongr h1) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
          rw [hcos, hreidx, Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ]
          have h0 : (⟨0, by omega⟩ : Fin (m'' + 2)) = 0 := rfl
          rw [h0]
          ring

/-- Closed-form coordinate $n - 2$ of $h(\phi)$ for $n \ge 2$. -/
lemma sphericalCoord_penultimate {n : ℕ} (hn : 2 ≤ n) (φ : Fin (n - 1) → ℝ) :
    (sphericalCoord φ).ofLp ⟨n - 2, by omega⟩ =
      Real.sin (φ ⟨n - 2, by omega⟩) * ∏ i : Fin (n - 2), Real.sin (φ ⟨i.1, by omega⟩) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => simp
      | succ m'' =>
        have hidx : (⟨m'' + 1, by omega⟩ : Fin (m'' + 3)) =
            (⟨m'', by omega⟩ : Fin (m'' + 2)).succ := rfl
        have hih := ih (by omega) (Fin.tail φ)
        change (sphericalCoord (n := m'' + 2) (Fin.tail φ)).ofLp ⟨m'', by omega⟩ =
          Real.sin (Fin.tail φ ⟨m'', by omega⟩) *
            ∏ i : Fin m'', Real.sin (Fin.tail φ ⟨i.1, by omega⟩) at hih
        change (sphericalCoord (n := m'' + 3) φ).ofLp ⟨m'' + 1, by omega⟩ =
          Real.sin (φ ⟨m'' + 1, by omega⟩) *
            ∏ i : Fin (m'' + 1), Real.sin (φ ⟨i.1, by omega⟩)
        rw [hidx, sphericalCoord_succ_succ, hih, Fin.prod_univ_succ]
        simp only [Fin.tail, Fin.succ_mk, Fin.val_zero, Fin.val_succ]
        have h0 : (⟨0, by omega⟩ : Fin (m'' + 2)) = 0 := rfl
        rw [h0]
        ring

/-- Closed-form coordinate $n - 1$ of $h(\phi)$ for $n \ge 2$. -/
lemma sphericalCoord_last {n : ℕ} (hn : 2 ≤ n) (φ : Fin (n - 1) → ℝ) :
    (sphericalCoord φ).ofLp ⟨n - 1, by omega⟩ =
      Real.cos (φ ⟨n - 2, by omega⟩) * ∏ i : Fin (n - 2), Real.sin (φ ⟨i.1, by omega⟩) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => simp
      | succ m'' =>
        have hidx : (⟨m'' + 2, by omega⟩ : Fin (m'' + 3)) =
            (⟨m'' + 1, by omega⟩ : Fin (m'' + 2)).succ := rfl
        have hih := ih (by omega) (Fin.tail φ)
        change (sphericalCoord (n := m'' + 2) (Fin.tail φ)).ofLp ⟨m'' + 1, by omega⟩ =
          Real.cos (Fin.tail φ ⟨m'', by omega⟩) *
            ∏ i : Fin m'', Real.sin (Fin.tail φ ⟨i.1, by omega⟩) at hih
        change (sphericalCoord (n := m'' + 3) φ).ofLp ⟨m'' + 2, by omega⟩ =
          Real.cos (φ ⟨m'' + 1, by omega⟩) *
            ∏ i : Fin (m'' + 1), Real.sin (φ ⟨i.1, by omega⟩)
        rw [hidx, sphericalCoord_succ_succ, hih, Fin.prod_univ_succ]
        simp only [Fin.tail, Fin.succ_mk, Fin.val_zero, Fin.val_succ]
        have h0 : (⟨0, by omega⟩ : Fin (m'' + 2)) = 0 := rfl
        rw [h0]
        ring

/-- Every point $h(\phi)$ lies on the unit sphere $\mathbb{S}^{n-1}$ for $n \ge 1$. -/
lemma norm_sphericalCoord_eq_one {n : ℕ} (hn : 1 ≤ n) (φ : Fin (n - 1) → ℝ) :
    ‖sphericalCoord φ‖ = 1 := by
  suffices hsq : ‖sphericalCoord φ‖ ^ 2 = 1 by
    nlinarith [norm_nonneg (sphericalCoord φ)]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [sphericalCoord]
    | succ m' =>
      cases m' with
      | zero =>
        rw [Fin.sum_univ_two, sphericalCoord_two_zero, sphericalCoord_two_one]
        exact Real.sin_sq_add_cos_sq _
      | succ m'' =>
        rw [Fin.sum_univ_succ, sphericalCoord_succ_zero]
        simp_rw [sphericalCoord_succ_succ, mul_pow, ← Finset.mul_sum]
        rw [ih (by omega) (Fin.tail φ), mul_one, Real.cos_sq_add_sin_sq]

lemma sphericalCoord_mem_sphere {n : ℕ} (hn : 1 ≤ n) (φ : Fin (n - 1) → ℝ) :
    sphericalCoord φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_sphericalCoord_eq_one hn φ

/-! ### Parameter Domain $\Phi$ and Jacobian Factor -/

/-- Parameter domain $\Phi = [0, \pi]^{n-2} \times [0, 2\pi)$ for spherical coordinates. -/
noncomputable def sphericalBox (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  Set.pi univ fun i : Fin (n - 1) ↦
    if i.1 + 1 < n - 1 then Icc 0 Real.pi else Ico 0 (2 * Real.pi)

lemma mem_sphericalBox_iff {n : ℕ} {φ : Fin (n - 1) → ℝ} :
    φ ∈ sphericalBox n ↔
      ∀ i : Fin (n - 1),
        if i.1 + 1 < n - 1 then φ i ∈ Icc 0 Real.pi else φ i ∈ Ico 0 (2 * Real.pi) := by
  unfold sphericalBox
  simp only [mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> rfl

lemma measurableSet_sphericalBox (n : ℕ) : MeasurableSet (sphericalBox n) := by
  unfold sphericalBox
  refine MeasurableSet.univ_pi fun i ↦ ?_
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- Open interior $\Phi^\circ = (0, \pi)^{n-2} \times (0, 2\pi)$ of the spherical angle box. -/
noncomputable def sphericalOpenBox (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  Set.pi univ fun i : Fin (n - 1) ↦
    if i.1 + 1 < n - 1 then Ioo 0 Real.pi else Ioo 0 (2 * Real.pi)

lemma mem_sphericalOpenBox_iff {n : ℕ} {φ : Fin (n - 1) → ℝ} :
    φ ∈ sphericalOpenBox n ↔
      ∀ i : Fin (n - 1),
        if i.1 + 1 < n - 1 then φ i ∈ Ioo 0 Real.pi else φ i ∈ Ioo 0 (2 * Real.pi) := by
  unfold sphericalOpenBox
  simp only [mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> rfl

lemma measurableSet_sphericalOpenBox (n : ℕ) : MeasurableSet (sphericalOpenBox n) := by
  unfold sphericalOpenBox
  refine MeasurableSet.univ_pi fun i ↦ ?_
  split_ifs <;> exact measurableSet_Ioo

lemma sphericalOpenBox_subset_sphericalBox (n : ℕ) : sphericalOpenBox n ⊆ sphericalBox n := by
  intro φ hφ
  rw [mem_sphericalBox_iff]
  rw [mem_sphericalOpenBox_iff] at hφ
  intro i
  have hi := hφ i
  split_ifs at hi ⊢
  · exact Ioo_subset_Icc_self hi
  · exact Ioo_subset_Ico_self hi

/-- Spherical coordinate Jacobian factor $\prod_{i=1}^{n-2} \sin^{n-1-i}(\phi_i)$. -/
noncomputable def sphericalJacobianFactor {n : ℕ} (φ : Fin (n - 1) → ℝ) : ℝ :=
  ∏ i : Fin (n - 2), (Real.sin (φ ⟨i.1, by omega⟩)) ^ (n - 1 - (i.1 + 1))

lemma sphericalJacobianFactor_def {n : ℕ} (φ : Fin (n - 1) → ℝ) :
    sphericalJacobianFactor φ =
      ∏ i : Fin (n - 2), (Real.sin (φ ⟨i.1, by omega⟩)) ^ (n - 1 - (i.1 + 1)) := by
  unfold sphericalJacobianFactor; rfl

@[simp]
lemma sphericalJacobianFactor_two (φ : Fin 1 → ℝ) :
    sphericalJacobianFactor (n := 2) φ = 1 := by
  rw [sphericalJacobianFactor_def]; simp

@[simp]
lemma sphericalJacobianFactor_succ {m : ℕ} (φ : Fin (m + 2) → ℝ) :
    sphericalJacobianFactor (n := m + 3) φ =
      Real.sin (φ 0) ^ (m + 1) * sphericalJacobianFactor (n := m + 2) (Fin.tail φ) := by
  rw [sphericalJacobianFactor_def, sphericalJacobianFactor_def]
  change ∏ i : Fin (m + 1), Real.sin (φ ⟨i.1, by omega⟩) ^ (m + 2 - (i.1 + 1)) =
    Real.sin (φ 0) ^ (m + 1) *
      ∏ i : Fin m, Real.sin (Fin.tail φ ⟨i.1, by omega⟩) ^ (m + 1 - (i.1 + 1))
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, zero_add, Fin.val_succ, Fin.tail, Fin.succ_mk]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hexp : m + 2 - (j.1 + 1 + 1) = m + 1 - (j.1 + 1) := by omega
  rw [hexp]

lemma sphericalJacobianFactor_nonneg {n : ℕ} {φ : Fin (n - 1) → ℝ} (hφ : φ ∈ sphericalBox n) :
    0 ≤ sphericalJacobianFactor φ := by
  rw [sphericalJacobianFactor_def]
  rw [mem_sphericalBox_iff] at hφ
  refine Finset.prod_nonneg fun i _ ↦ pow_nonneg ?_ _
  have hi := hφ ⟨i.1, by omega⟩
  have hlt : i.1 + 1 < n - 1 := by omega
  simp only [hlt, ↓reduceIte] at hi
  exact Real.sin_nonneg_of_mem_Icc hi

lemma sphericalJacobianFactor_pos {n : ℕ} {φ : Fin (n - 1) → ℝ} (hφ : φ ∈ sphericalOpenBox n) :
    0 < sphericalJacobianFactor φ := by
  rw [sphericalJacobianFactor_def]
  rw [mem_sphericalOpenBox_iff] at hφ
  refine Finset.prod_pos fun i _ ↦ pow_pos ?_ _
  have hi := hφ ⟨i.1, by omega⟩
  have hlt : i.1 + 1 < n - 1 := by omega
  simp only [hlt, ↓reduceIte] at hi
  exact Real.sin_pos_of_mem_Ioo hi

/-! ### Differentiability and Jacobian Gram Determinant -/

/-- Spherical coordinates viewed as a map between Euclidean $L^2$ spaces. -/
noncomputable def sphericalCoordLp (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
  sphericalCoord ∘ WithLp.ofLp

lemma sphericalCoordLp_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n - 1))) :
    sphericalCoordLp n x = sphericalCoord x.ofLp := by
  unfold sphericalCoordLp; rfl

private lemma differentiable_sphericalCoord_coord (n : ℕ) (r : Fin n) :
    Differentiable ℝ (fun φ : Fin (n - 1) → ℝ ↦ (sphericalCoord φ).ofLp r) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    cases m with
    | zero =>
      simp only [sphericalCoord, WithLp.ofLp_toLp]
      exact differentiable_const 1
    | succ m' =>
      cases m' with
      | zero =>
        cases r using Fin.cases with
        | zero =>
          simp only [sphericalCoord_two_zero]
          exact Real.differentiable_sin.comp (differentiable_apply 0)
        | succ j =>
          have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          simp only [Fin.succ_zero_eq_one, sphericalCoord_two_one]
          exact Real.differentiable_cos.comp (differentiable_apply 0)
      | succ m'' =>
        refine Fin.cases ?_ (fun j ↦ ?_) r
        · simp only [sphericalCoord_succ_zero]
          exact Real.differentiable_cos.comp (differentiable_apply _)
        · simp only [sphericalCoord_succ_succ]
          refine (Real.differentiable_sin.comp (differentiable_apply _)).mul ?_
          exact (ih j).comp (differentiable_pi.mpr fun i ↦ differentiable_apply i.succ)

lemma differentiable_sphericalCoordLp (n : ℕ) :
    Differentiable ℝ (sphericalCoordLp n) := by
  have heq : sphericalCoordLp n =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘
        (fun φ : Fin (n - 1) → ℝ ↦ (sphericalCoord φ).ofLp) ∘
        (WithLp.linearEquiv 2 ℝ (Fin (n - 1) → ℝ)).toContinuousLinearMap := by
    ext x r; rfl
  rw [heq]
  refine ContinuousLinearMap.differentiable _ |>.comp ?_
  refine (differentiable_pi.mpr (differentiable_sphericalCoord_coord n)).comp ?_
  exact ContinuousLinearMap.differentiable _

lemma contDiff_sphericalCoordLp (n : ℕ) :
    ContDiff ℝ 1 (sphericalCoordLp n) := by
  have h1 : ContDiff ℝ 1
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  have hcoord : ∀ k : ℕ, ∀ r : Fin k,
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (k - 1)) ↦ (sphericalCoord x.ofLp).ofLp r) := by
    intro k
    induction k with
    | zero => intro r; exact Fin.elim0 r
    | succ m ih =>
      cases m with
      | zero => intro _; simp only [sphericalCoord, WithLp.ofLp_toLp]; exact contDiff_const
      | succ m' =>
        cases m' with
        | zero =>
          intro r
          cases r using Fin.cases with
          | zero =>
            simp only [sphericalCoord_two_zero]
            exact Real.contDiff_sin.comp
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
                (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap).contDiff)
          | succ j =>
            have hj0 : j = 0 := Subsingleton.elim j 0
            subst hj0
            simp only [Fin.succ_zero_eq_one, sphericalCoord_two_one]
            exact Real.contDiff_cos.comp
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
                (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap).contDiff)
        | succ m'' =>
          intro r
          cases r using Fin.cases with
          | zero =>
            simp only [sphericalCoord_succ_zero]
            exact Real.contDiff_cos.comp
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m'' + 2) ↦ ℝ) 0).comp
                (WithLp.linearEquiv 2 ℝ (Fin (m'' + 2) → ℝ)).toContinuousLinearMap).contDiff)
          | succ j =>
            simp only [sphericalCoord_succ_succ]
            refine (Real.contDiff_sin.comp
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m'' + 2) ↦ ℝ) 0).comp
                (WithLp.linearEquiv 2 ℝ (Fin (m'' + 2) → ℝ)).toContinuousLinearMap).contDiff)).mul
              ?_
            let tailCLM :
                EuclideanSpace ℝ (Fin (m'' + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m'' + 1)) :=
              (WithLp.linearEquiv 2 ℝ (Fin (m'' + 1) → ℝ)).symm.toContinuousLinearMap.comp
                ((ContinuousLinearMap.pi fun i : Fin (m'' + 1) ↦
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m'' + 2) ↦ ℝ) i.succ).comp
                  (WithLp.linearEquiv 2 ℝ (Fin (m'' + 2) → ℝ)).toContinuousLinearMap)
            exact (ih j).comp tailCLM.contDiff
  have heq : sphericalCoordLp n =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘
        (fun x : EuclideanSpace ℝ (Fin (n - 1)) ↦ fun r ↦ (sphericalCoord x.ofLp).ofLp r) := by
    ext x r; rfl
  rw [heq]
  exact h1.comp (contDiff_pi.mpr (hcoord n))

attribute [local irreducible] sphericalCoord

private lemma coord_fderiv_single {p q : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hF : Differentiable ℝ F) (x : EuclideanSpace ℝ (Fin p))
    (c : Fin p) (r : Fin q) {val : ℝ}
    (hderiv : HasDerivAt (fun t : ℝ ↦ (F (x + t • EuclideanSpace.single c 1)).ofLp r) val 0) :
    (fderiv ℝ F x (EuclideanSpace.single c 1)).ofLp r = val := by
  let projR : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) r).comp
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ (F y).ofLp r)
      (projR.comp (fderiv ℝ F x)) x :=
    projR.hasFDerivAt.comp x (hF x).hasFDerivAt
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single c (1 : ℝ))
      (EuclideanSpace.single c (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single c (1 : ℝ))).const_add x
  have hchain : HasDerivAt (fun t : ℝ ↦ (F (x + t • EuclideanSpace.single c 1)).ofLp r)
      ((fderiv ℝ F x (EuclideanSpace.single c 1)).ofLp r) 0 :=
    hcomp.comp_hasDerivAt_of_eq (0 : ℝ) hray (by simp)
  exact hchain.unique hderiv

private lemma fderiv_sphericalCoordLp_two_single (φ : Fin 1 → ℝ) :
    fderiv ℝ (sphericalCoordLp 2) (WithLp.toLp 2 φ) (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 (fun r : Fin 2 ↦ if r.1 = 0 then Real.cos (φ 0) else -Real.sin (φ 0)) := by
  ext r
  refine coord_fderiv_single (differentiable_sphericalCoordLp 2) (WithLp.toLp 2 φ) 0 r ?_
  fin_cases r
  · change HasDerivAt (fun t : ℝ ↦
        (sphericalCoordLp 2 (WithLp.toLp 2 φ + t • EuclideanSpace.single 0 1)).ofLp 0)
        (Real.cos (φ 0)) 0
    have heq : (fun t : ℝ ↦
        (sphericalCoordLp 2 (WithLp.toLp 2 φ + t • EuclideanSpace.single 0 1)).ofLp 0) =
        fun t : ℝ ↦ Real.sin (φ 0 + t) := by
      ext t; simp [sphericalCoordLp_def, sphericalCoord_two_zero]
    rw [heq]
    have hadd : HasDerivAt (fun t : ℝ ↦ φ 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (φ 0)
    have hsin : HasDerivAt Real.sin (Real.cos (φ 0)) (φ 0 + 0) := by
      simpa using Real.hasDerivAt_sin (φ 0)
    have hcomp := hsin.comp (0 : ℝ) hadd
    rwa [mul_one] at hcomp
  · change HasDerivAt (fun t : ℝ ↦
        (sphericalCoordLp 2 (WithLp.toLp 2 φ + t • EuclideanSpace.single 0 1)).ofLp 1)
        (-Real.sin (φ 0)) 0
    have heq : (fun t : ℝ ↦
        (sphericalCoordLp 2 (WithLp.toLp 2 φ + t • EuclideanSpace.single 0 1)).ofLp 1) =
        fun t : ℝ ↦ Real.cos (φ 0 + t) := by
      ext t; simp [sphericalCoordLp_def, sphericalCoord_two_one]
    rw [heq]
    have hadd : HasDerivAt (fun t : ℝ ↦ φ 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (φ 0)
    have hcos : HasDerivAt Real.cos (-Real.sin (φ 0)) (φ 0 + 0) := by
      simpa using Real.hasDerivAt_cos (φ 0)
    have hcomp := hcos.comp (0 : ℝ) hadd
    rwa [mul_one] at hcomp

private lemma fderiv_sphericalCoordLp_succ_single_zero {m : ℕ} (φ : Fin (m + 2) → ℝ) :
    fderiv ℝ (sphericalCoordLp (m + 3)) (WithLp.toLp 2 φ)
      (EuclideanSpace.single (0 : Fin (m + 2)) 1) =
      WithLp.toLp 2 (Fin.cons (-Real.sin (φ 0))
        (fun k ↦ Real.cos (φ 0) * (sphericalCoord (Fin.tail φ)).ofLp k)) := by
  ext r
  let z0 : Fin (m + 2) := 0
  refine coord_fderiv_single (differentiable_sphericalCoordLp (m + 3)) (WithLp.toLp 2 φ) z0 r ?_
  have hadd : HasDerivAt (fun t : ℝ ↦ φ z0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (φ z0)
  have hcos : HasDerivAt Real.cos (-Real.sin (φ z0)) (φ z0 + 0) := by
    simpa using Real.hasDerivAt_cos (φ z0)
  have hsin : HasDerivAt Real.sin (Real.cos (φ z0)) (φ z0 + 0) := by
    simpa using Real.hasDerivAt_sin (φ z0)
  refine Fin.cases ?_ (fun k ↦ ?_) r
  · have heq : (fun t : ℝ ↦
        (sphericalCoordLp (m + 3)
          (WithLp.toLp 2 φ + t • EuclideanSpace.single z0 1)).ofLp 0) =
        fun t : ℝ ↦ Real.cos (φ z0 + t) := by
      ext t; simp [sphericalCoordLp_def, sphericalCoord_succ_zero, z0]
    rw [heq]
    have hcomp := hcos.comp (0 : ℝ) hadd
    rwa [mul_one] at hcomp
  · have heq : (fun t : ℝ ↦
        (sphericalCoordLp (m + 3)
          (WithLp.toLp 2 φ + t • EuclideanSpace.single z0 1)).ofLp k.succ) =
        fun t : ℝ ↦ Real.sin (φ z0 + t) * (sphericalCoord (Fin.tail φ)).ofLp k := by
      ext t
      have htail : Fin.tail (φ + t • Pi.single z0 1) = Fin.tail φ := by
        ext i; simp [Fin.tail, z0]
      simp [sphericalCoordLp_def, sphericalCoord_succ_succ, htail, z0]
    rw [heq]
    have hcomp := (hsin.comp (0 : ℝ) hadd).mul_const ((sphericalCoord (Fin.tail φ)).ofLp k)
    rwa [mul_one] at hcomp

private lemma fderiv_sphericalCoordLp_succ_single_succ {m : ℕ} (φ : Fin (m + 2) → ℝ)
    (j : Fin (m + 1)) :
    fderiv ℝ (sphericalCoordLp (m + 3)) (WithLp.toLp 2 φ) (EuclideanSpace.single j.succ 1) =
      WithLp.toLp 2 (Fin.cons 0 (fun k ↦ Real.sin (φ 0) *
        (fderiv ℝ (sphericalCoordLp (m + 2)) (WithLp.toLp 2 (Fin.tail φ))
          (EuclideanSpace.single j 1)).ofLp k)) := by
  ext r
  refine coord_fderiv_single (differentiable_sphericalCoordLp (m + 3)) (WithLp.toLp 2 φ) j.succ r ?_
  refine Fin.cases ?_ (fun k ↦ ?_) r
  · have heq : (fun t : ℝ ↦
        (sphericalCoordLp (m + 3)
          (WithLp.toLp 2 φ + t • EuclideanSpace.single j.succ 1)).ofLp 0) =
        fun _ ↦ Real.cos (φ 0) := by
      ext t; simp [sphericalCoordLp_def, sphericalCoord_succ_zero]
    rw [heq]
    exact hasDerivAt_const 0 (Real.cos (φ 0))
  · have hline2 : HasDerivAt (fun t : ℝ ↦
        (sphericalCoordLp (m + 2)
          (WithLp.toLp 2 (Fin.tail φ) + t • EuclideanSpace.single j 1)).ofLp k)
        ((fderiv ℝ (sphericalCoordLp (m + 2)) (WithLp.toLp 2 (Fin.tail φ))
          (EuclideanSpace.single j 1)).ofLp k) 0 := by
      let projK : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) ↦ ℝ) k).comp
          (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℝ)).toContinuousLinearMap
      have hcomp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (sphericalCoordLp (m + 2) y).ofLp k)
          (projK.comp (fderiv ℝ (sphericalCoordLp (m + 2)) (WithLp.toLp 2 (Fin.tail φ))))
          (WithLp.toLp 2 (Fin.tail φ)) :=
        projK.hasFDerivAt.comp _
          (differentiable_sphericalCoordLp (m + 2) (WithLp.toLp 2 (Fin.tail φ))).hasFDerivAt
      have hray2 : HasDerivAt (fun t : ℝ ↦
          WithLp.toLp 2 (Fin.tail φ) + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
          (WithLp.toLp 2 (Fin.tail φ))
      exact hcomp2.comp_hasDerivAt_of_eq (0 : ℝ) hray2 (by simp)
    have heq : (fun t : ℝ ↦
        (sphericalCoordLp (m + 3)
          (WithLp.toLp 2 φ + t • EuclideanSpace.single j.succ 1)).ofLp k.succ) =
        fun t : ℝ ↦ Real.sin (φ 0) *
          (sphericalCoordLp (m + 2)
            (WithLp.toLp 2 (Fin.tail φ) + t • EuclideanSpace.single j 1)).ofLp k := by
      ext t
      have htail : Fin.tail (φ + t • Pi.single j.succ 1) = Fin.tail φ + t • Pi.single j 1 := by
        ext i; simp [Fin.tail, Pi.single_apply]
      simp [sphericalCoordLp_def, sphericalCoord_succ_succ, htail]
    rw [heq]
    exact hline2.const_mul (Real.sin (φ 0))

/-- Jacobian matrix $Dh(\phi) \in \mathbb{R}^{n \times (n-1)}$ of spherical coordinates. -/
noncomputable def sphericalJacobianMatrix {n : ℕ} (φ : Fin (n - 1) → ℝ) :
    Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun (r : Fin n) (c : Fin (n - 1)) ↦
    (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ) (EuclideanSpace.single c 1)).ofLp r

private lemma normDet_fderiv_sphericalCoord_two (φ : Fin 1 → ℝ) :
    (fderiv ℝ (sphericalCoordLp 2) (WithLp.toLp 2 φ)).normDet = 1 := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hsq :=
    (fderiv ℝ (sphericalCoordLp 2) (WithLp.toLp 2 φ)).toLinearMap.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
  have hdet :
      (Matrix.gram ℝ fun i ↦ fderiv ℝ (sphericalCoordLp 2) (WithLp.toLp 2 φ) (b i)).det = 1 := by
    rw [Matrix.det_unique]
    have h0 : (default : Fin 1) = 0 := rfl
    simp only [Matrix.gram_apply, b, EuclideanSpace.basisFun_apply, h0]
    rw [fderiv_sphericalCoordLp_two_single]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.one_mod, ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [Real.cos_sq_add_sin_sq (φ 0)]
  rw [hdet] at hsq
  have hnonneg := (fderiv ℝ (sphericalCoordLp 2) (WithLp.toLp 2 φ)).normDet_nonneg
  nlinarith

/-- Precomposing a linear map with a linear isometry equivalence preserves `normDet`. -/
private lemma normDet_comp_linearIsometryEquiv {U₁ U₂ V : Type*}
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [FiniteDimensional ℝ U₁]
    [NormedAddCommGroup U₂] [InnerProductSpace ℝ U₂] [FiniteDimensional ℝ U₂]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : U₂ →ₗ[ℝ] V) (e : U₁ ≃ₗᵢ[ℝ] U₂) :
    (T ∘ₗ e.toLinearEquiv.toLinearMap).normDet = T.normDet := by
  let b₁ := stdOrthonormalBasis ℝ U₁
  let b₂ := b₁.map e
  have hsq₁ := (T ∘ₗ e.toLinearEquiv.toLinearMap).normDet_sq_eq_det_gram b₁
  have hsq₂ := T.normDet_sq_eq_det_gram b₂
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq₁ hsq₂
  have hgram : (Matrix.gram ℝ fun i ↦ (T ∘ₗ e.toLinearEquiv.toLinearMap) (b₁ i)) =
      Matrix.gram ℝ fun i ↦ T (b₂ i) := by
    ext i j; simp [Matrix.gram_apply, b₂]
  rw [hgram, ← hsq₂] at hsq₁
  nlinarith [(T ∘ₗ e.toLinearEquiv.toLinearMap).normDet_nonneg, T.normDet_nonneg]

/-- Postcomposing a linear map with a linear isometry preserves `normDet`. -/
private lemma normDet_linearIsometry_comp {U V₁ V₂ : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    (e : V₁ →ₗᵢ[ℝ] V₂) (T : U →ₗ[ℝ] V₁) :
    (e.toLinearMap ∘ₗ T).normDet = T.normDet := by
  let b := stdOrthonormalBasis ℝ U
  have hsq₁ := (e.toLinearMap ∘ₗ T).normDet_sq_eq_det_gram b
  have hsq₂ := T.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq₁ hsq₂
  have hgram : (Matrix.gram ℝ fun i ↦ (e.toLinearMap ∘ₗ T) (b i)) =
      Matrix.gram ℝ fun i ↦ T (b i) := by
    ext i j; simp [Matrix.gram_apply, e.inner_map_map]
  rw [hgram, ← hsq₂] at hsq₁
  nlinarith [(e.toLinearMap ∘ₗ T).normDet_nonneg, T.normDet_nonneg]

private lemma normDet_fderiv_sphericalCoord_succ {m : ℕ} {φ : Fin (m + 2) → ℝ}
    (hsin : 0 ≤ Real.sin (φ 0)) :
    (fderiv ℝ (sphericalCoordLp (m + 3)) (WithLp.toLp 2 φ)).normDet =
      Real.sin (φ 0) ^ (m + 1) *
        (fderiv ℝ (sphericalCoordLp (m + 2)) (WithLp.toLp 2 (Fin.tail φ))).normDet := by
  let T : EuclideanSpace ℝ (Fin (m + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
    (fderiv ℝ (sphericalCoordLp (m + 3)) (WithLp.toLp 2 φ)).toLinearMap
  let T' : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
    (fderiv ℝ (sphericalCoordLp (m + 2)) (WithLp.toLp 2 (Fin.tail φ))).toLinearMap
  let ψTail : Fin (m + 2 - 1) → ℝ := Fin.tail φ
  let e₀ : EuclideanSpace ℝ (Fin (m + 3)) :=
    WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (φ 0))
      (fun k ↦ Real.cos (φ 0) * (sphericalCoord ψTail).ofLp k))
  have he₀_norm : ‖e₀‖ = 1 := by
    suffices hsq : ‖e₀‖ ^ 2 = 1 by nlinarith [norm_nonneg e₀]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs, e₀, Fin.cons_zero, Fin.cons_succ, mul_pow,
      ← Finset.mul_sum]
    have htail_sq : ∑ i : Fin (m + 2), (sphericalCoord ψTail).ofLp i ^ 2 = 1 := by
      have h1 := norm_sphericalCoord_eq_one (n := m + 2) (by omega) ψTail
      have h2 : ‖sphericalCoord ψTail‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    rw [htail_sq, mul_one]
    nlinarith [Real.sin_sq_add_cos_sq (φ 0)]
  let iTail : EuclideanSpace ℝ (Fin (m + 2)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
    { toFun := fun y ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 y.ofLp)
      map_add' := fun x y ↦ by ext r; refine Fin.cases ?_ (fun k ↦ ?_) r <;> simp
      map_smul' := fun c x ↦ by ext r; refine Fin.cases ?_ (fun k ↦ ?_) r <;> simp
      norm_map' := fun y ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp }
  let eSplit : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 2)) :=
    { toFun := fun p ↦
        WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (WithLp.ofLp p).1 (WithLp.ofLp p).2.ofLp)
      invFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp [Fin.tail]
      right_inv := fun x ↦ by
        ext r; refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [Fin.tail]
      map_add' := fun p q ↦ by ext r; refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp
      map_smul' := fun c p ↦ by ext r; refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp }
  have hcomp_eq : T ∘ₗ eSplit.toLinearEquiv.toLinearMap =
      ((LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin (m + 3))) e₀).coprod
        (Real.sin (φ 0) • (iTail.toLinearMap ∘ₗ T'))) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))).toLinearMap := by
    apply LinearMap.ext
    intro p
    apply WithLp.ofLp_injective 2
    ext r
    have hp : eSplit.toLinearEquiv p =
        (WithLp.ofLp p).1 • EuclideanSpace.single 0 1 +
          ∑ j : Fin (m + 1), (WithLp.ofLp p).2.ofLp j • EuclideanSpace.single j.succ 1 := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [eSplit, Finset.sum_apply]
      · simp [eSplit, Pi.single_apply, Finset.sum_apply]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coprod_apply, WithLp.linearEquiv_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.smul_apply]
    rw [hp, map_add, map_smul, map_sum]
    simp_rw [map_smul]
    have hT0 : T (EuclideanSpace.single 0 1) = e₀ := fderiv_sphericalCoordLp_succ_single_zero φ
    have hTj : ∀ j : Fin (m + 1),
        T (EuclideanSpace.single j.succ 1) =
          Real.sin (φ 0) • iTail (T' (EuclideanSpace.single j 1)) := by
      intro j
      ext i
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 3)) ↦ v.ofLp i)
        (fderiv_sphericalCoordLp_succ_single_succ φ j)
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at h
        simpa [T, iTail] using h
      | succ k =>
        simp only [Fin.cons_succ] at h
        simpa [T, T', iTail] using h
    simp_rw [hT0, hTj]
    have hu : (WithLp.ofLp p).2 =
        ∑ j : Fin (m + 1), (WithLp.ofLp p).2.ofLp j • EuclideanSpace.single j 1 := by
      ext j; simp [Pi.single_apply, Finset.sum_apply]
    have hsum_eq : ∑ j : Fin (m + 1),
          (WithLp.ofLp p).2.ofLp j • (Real.sin (φ 0) • iTail (T' (EuclideanSpace.single j 1))) =
        Real.sin (φ 0) • iTail (T' (WithLp.ofLp p).2) := by
      calc ∑ j : Fin (m + 1),
            (WithLp.ofLp p).2.ofLp j • (Real.sin (φ 0) • iTail (T' (EuclideanSpace.single j 1)))
          = Real.sin (φ 0) • iTail (T' (∑ j : Fin (m + 1),
              (WithLp.ofLp p).2.ofLp j • EuclideanSpace.single j 1)) := by
            rw [map_sum, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, map_smul, smul_comm]
        _ = Real.sin (φ 0) • iTail (T' (WithLp.ofLp p).2) := by rw [← hu]
    rw [hsum_eq]
    rfl
  have horth : ∀ u : EuclideanSpace ℝ (Fin (m + 1)),
      inner ℝ e₀ (Real.sin (φ 0) • (iTail.toLinearMap ∘ₗ T') u) = 0 := by
    intro u
    have hloc : IsLocalExtr (fun y ↦ ‖sphericalCoordLp (m + 2) y‖) (WithLp.toLp 2 ψTail) :=
      Or.inl (Eventually.of_forall fun y ↦
        ((norm_sphericalCoord_eq_one (by omega) ψTail).trans
          (norm_sphericalCoord_eq_one (by omega) y.ofLp).symm).le)
    have horth' : inner ℝ (sphericalCoord ψTail) (T' u) = 0 :=
      hloc.inner_fderiv_eq_zero u
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at horth'
    simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap,
      Function.comp_apply, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Fin.sum_univ_succ]
    simp only [e₀, iTail, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    calc Real.sin (φ 0) * ∑ x : Fin (m + 2),
          (T' u).ofLp x * (Real.cos (φ 0) * (sphericalCoord ψTail).ofLp x)
        = Real.sin (φ 0) * Real.cos (φ 0) *
            ∑ x : Fin (m + 2), (T' u).ofLp x * (sphericalCoord ψTail).ofLp x := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [horth', mul_zero]
  rw [← normDet_comp_linearIsometryEquiv T eSplit, hcomp_eq,
    LinearMap.normDet_toSpanSingleton_coprod he₀_norm horth,
    LinearMap.normDet_smul, normDet_linearIsometry_comp,
    finrank_euclideanSpace_fin, Real.norm_of_nonneg hsin]

/-- The geometric Jacobian $\mathrm{normDet}(Dh(\phi))$ equals
$\prod_{i=1}^{n-2} \sin^{n-1-i}(\phi_i)$ on $\Phi$ (`\label{eq:determinantForm}`). -/
theorem normDet_fderiv_sphericalCoord {n : ℕ} (hn : 2 ≤ n)
    {φ : Fin (n - 1) → ℝ} (hφ : φ ∈ sphericalBox n) :
    (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ)).normDet = sphericalJacobianFactor φ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        rw [sphericalJacobianFactor_two]
        exact normDet_fderiv_sphericalCoord_two φ
      | succ m'' =>
        have hφ0 : φ ⟨0, by omega⟩ ∈ Icc 0 Real.pi := by
          rw [mem_sphericalBox_iff] at hφ
          have h0 := hφ ⟨0, by omega⟩
          have hlt : (⟨0, by omega⟩ : Fin (m'' + 3 - 1)).1 + 1 < m'' + 3 - 1 := by simp
          simp only [hlt, ↓reduceIte] at h0
          exact h0
        have hφtail : Fin.tail φ ∈ sphericalBox (m'' + 2) := by
          rw [mem_sphericalBox_iff] at hφ ⊢
          intro j
          have hj := hφ ⟨j.1 + 1, by omega⟩
          have hiff : j.1 + 1 < m'' + 2 - 1 ↔
              (⟨j.1 + 1, by omega⟩ : Fin (m'' + 3 - 1)).1 + 1 < m'' + 3 - 1 := by
            simp
          split_ifs at hj ⊢ with h1 h2 h2
          · exact hj
          · exfalso; exact h2 (hiff.mp h1)
          · exfalso; exact h1 (hiff.mpr h2)
          · exact hj
        rw [sphericalJacobianFactor_succ,
          normDet_fderiv_sphericalCoord_succ (Real.sin_nonneg_of_mem_Icc hφ0),
          ih (by omega) hφtail]

/-- Gram determinant identity $\sqrt{\det(Dh(\phi)^\top Dh(\phi))} =
\prod_{i=1}^{n-2} \sin^{n-1-i}(\phi_i)$ on $\Phi$ (`\label{eq:determinantForm}`). -/
theorem sqrt_det_gram_sphericalCoord {n : ℕ} (hn : 2 ≤ n)
    {φ : Fin (n - 1) → ℝ} (hφ : φ ∈ sphericalBox n) :
    Real.sqrt (Matrix.transpose (sphericalJacobianMatrix φ) * sphericalJacobianMatrix φ).det =
      sphericalJacobianFactor φ := by
  let b := EuclideanSpace.basisFun (Fin (n - 1)) ℝ
  have hgram : Matrix.transpose (sphericalJacobianMatrix φ) * sphericalJacobianMatrix φ =
      Matrix.gram ℝ fun c ↦ fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ) (b c) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sphericalJacobianMatrix,
      Matrix.of_apply, Matrix.gram_apply, b,
      EuclideanSpace.basisFun_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsq :=
    (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ)).toLinearMap.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
  rw [hgram, ← hsq, Real.sqrt_sq (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ)).normDet_nonneg,
    normDet_fderiv_sphericalCoord hn hφ]

end

end Papers.arxiv_2510_05386
