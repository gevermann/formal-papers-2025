module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2510_02889.AugmentedErgodicity

import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Quadratic Stein Norm and Exact Consensus Error Contraction

Quadratic Lyapunov matrix induced by the discrete Stein equation for `augDeflation`, the
corresponding block norm `steinBlockNorm`, uniform norm equivalence with `augEuclidNorm`, and
exact single-step consensus error contraction:

1. **Augmented Stein Lyapunov matrix `augLyapunovMatrix`**: symmetry, positive definiteness,
   `augLyapunovMatrix - 1 ≥ 0`, and `steinLinearMap_augLyapunovMatrix`.
2. **Quadratic Stein block norm `steinBlockNorm`**: seminorm properties, Cauchy–Schwarz,
   definiteness, and uniform equivalence with `augEuclidNorm`
   (`steinBlockNorm_augEuclidNorm_bounds`).
3. **Exact single-step Stein contraction**: `steinBlockNorm_augDeflation_sq_sub` and
   `steinBlockNorm_augConsensusMatrix_contraction`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2510_02889

/-! ### 1. Quadratic Stein norm and exact contraction -/

section SteinNormAndContraction

/-- Canonical Stein Lyapunov matrix `Matrix.steinSeries (augDeflation C τ τbar) 1`. -/
noncomputable def augLyapunovMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (τbar : ℕ) :
    Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ :=
  Matrix.steinSeries (augDeflation C τ τbar) 1

/-- Definitional unfolding of `augLyapunovMatrix`. -/
theorem augLyapunovMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) :
    augLyapunovMatrix C τ τbar = Matrix.steinSeries (augDeflation C τ τbar) 1 := rfl

/-- `augLyapunovMatrix C τ τbar` is symmetric. -/
theorem augLyapunovMatrix_isSymm {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    (augLyapunovMatrix C τ τbar).IsSymm :=
  (augDeflation_isSchurStable hC hC_irr hτ hdiag).isSymm_steinSeries Matrix.isSymm_one

/-- `augLyapunovMatrix C τ τbar` is positive definite. -/
theorem augLyapunovMatrix_posDef {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    (augLyapunovMatrix C τ τbar).PosDef :=
  (augDeflation_isSchurStable hC hC_irr hτ hdiag).posDef_steinSeries Matrix.PosDef.one

/-- `augLyapunovMatrix C τ τbar - 1` is positive semidefinite. -/
theorem augLyapunovMatrix_posSemidef_sub_one {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    (augLyapunovMatrix C τ τbar - 1).PosSemidef :=
  (augDeflation_isSchurStable hC hC_irr hτ hdiag).posSemidef_steinSeries_sub_self
    Matrix.PosDef.one.posSemidef

/-- `augLyapunovMatrix C τ τbar` solves the Stein equation `steinLinearMap augDeflation P = 1`. -/
theorem steinLinearMap_augLyapunovMatrix {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    Matrix.steinLinearMap (augDeflation C τ τbar) (augLyapunovMatrix C τ τbar) = 1 :=
  (augDeflation_isSchurStable hC hC_irr hτ hdiag).steinLinearMap_steinSeries 1

private lemma sum_mul_inner_eq_sum_dotProduct {ι : Type*} [Fintype ι] {m : ℕ}
    (P : Matrix ι ι ℝ) (u v : ι → EuclideanSpace ℝ (Fin m)) :
    ∑ a, ∑ b, P a b * inner ℝ (u a) (v b) =
      ∑ k : Fin m, (fun a ↦ u a k) ⬝ᵥ (P *ᵥ fun b ↦ v b k) := by
  have hinner : ∀ a b, P a b * inner ℝ (u a) (v b) =
      ∑ k : Fin m, u a k * (P a b * v b k) := fun a b ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner, RCLike.re_to_real, star_trivial]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Quadratic Stein norm `√(∑ a b, P a b * inner ℝ (w a) (w b))` on `ι → EuclideanSpace ℝ (Fin m)`.
-/
noncomputable def steinBlockNorm {ι : Type*} [Fintype ι] {m : ℕ} (P : Matrix ι ι ℝ)
    (w : ι → EuclideanSpace ℝ (Fin m)) : ℝ :=
  √(∑ a, ∑ b, P a b * inner ℝ (w a) (w b))

/-- Definitional unfolding of `steinBlockNorm`. -/
theorem steinBlockNorm_def {ι : Type*} [Fintype ι] {m : ℕ} (P : Matrix ι ι ℝ)
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P w = √(∑ a, ∑ b, P a b * inner ℝ (w a) (w b)) := rfl

/-- Nonnegativity of `steinBlockNorm`. -/
theorem steinBlockNorm_nonneg {ι : Type*} [Fintype ι] {m : ℕ} (P : Matrix ι ι ℝ)
    (w : ι → EuclideanSpace ℝ (Fin m)) : 0 ≤ steinBlockNorm P w :=
  Real.sqrt_nonneg _

/-- `steinBlockNorm P 0 = 0`. -/
@[simp, grind =]
theorem steinBlockNorm_zero {ι : Type*} [Fintype ι] {m : ℕ} (P : Matrix ι ι ℝ) :
    steinBlockNorm P (0 : ι → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [steinBlockNorm_def]

/-- `steinBlockNorm P (-w) = steinBlockNorm P w`. -/
@[simp, grind =]
theorem steinBlockNorm_neg {ι : Type*} [Fintype ι] {m : ℕ} (P : Matrix ι ι ℝ)
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P (-w) = steinBlockNorm P w := by
  simp [steinBlockNorm_def]

/-- Homogeneity of `steinBlockNorm P` under scalar multiplication. -/
@[simp, grind =]
theorem steinBlockNorm_smul {ι : Type*} [Fintype ι] {m : ℕ} (P : Matrix ι ι ℝ) (c : ℝ)
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P (c • w) = |c| * steinBlockNorm P w := by
  rw [steinBlockNorm_def, steinBlockNorm_def]
  have heq : (∑ a, ∑ b, P a b * inner ℝ ((c • w) a) ((c • w) b)) =
      c ^ 2 * ∑ a, ∑ b, P a b * inner ℝ (w a) (w b) := by
    simp only [Pi.smul_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Squared quadratic identity for `steinBlockNorm` when `P` is positive semidefinite. -/
theorem steinBlockNorm_sq {ι : Type*} [Fintype ι] {m : ℕ} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (w : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P w ^ 2 = ∑ a, ∑ b, P a b * inner ℝ (w a) (w b) := by
  rw [steinBlockNorm_def, Real.sq_sqrt]
  rw [sum_mul_inner_eq_sum_dotProduct]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa using hP.dotProduct_mulVec_nonneg (fun a ↦ w a k)

/-- Cauchy–Schwarz inequality for the quadratic form induced by a positive semidefinite matrix `P`.
-/
theorem abs_sum_inner_le_steinBlockNorm {ι : Type*} [Fintype ι] {m : ℕ} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (u v : ι → EuclideanSpace ℝ (Fin m)) :
    |∑ a, ∑ b, P a b * inner ℝ (u a) (v b)| ≤ steinBlockNorm P u * steinBlockNorm P v := by
  let B : (ι → EuclideanSpace ℝ (Fin m)) → (ι → EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun x y ↦ ∑ a, ∑ b, P a b * inner ℝ (x a) (y b)
  have hB_nn : ∀ x, 0 ≤ B x x := fun x ↦ by
    dsimp [B]; rw [← steinBlockNorm_sq hP x]; exact sq_nonneg _
  have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
    dsimp [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hPsym : P a b = P b a := (congr_fun₂ hP.isHermitian a b).symm
    rw [hPsym, real_inner_comm]
  have hB_expand : ∀ r : ℝ, B (u + r • v) (u + r • v) =
      B u u + 2 * r * B u v + r ^ 2 * B v v := fun r ↦ by
    have h1 : ∀ a b, P a b * inner ℝ ((u + r • v) a) ((u + r • v) b) =
        P a b * inner ℝ (u a) (u b) +
          r * (P a b * inner ℝ (u a) (v b) + P a b * inner ℝ (v a) (u b)) +
          r ^ 2 * (P a b * inner ℝ (v a) (v b)) := fun a b ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    simp only [B, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have huv : B u v = B v u := hB_symm u v
    dsimp [B] at huv ⊢
    rw [← huv]
    ring
  have hsq : B u v ^ 2 ≤ B u u * B v v := by
    by_cases hvv : B v v = 0
    · have huv0 : B u v = 0 := by
        by_contra hne
        have hr := hB_nn (u + (-(B u u + 1) / (2 * B u v)) • v)
        rw [hB_expand, hvv, mul_zero, add_zero] at hr
        have hcalc : 2 * (-(B u u + 1) / (2 * B u v)) * B u v = -(B u u + 1) := by
          field_simp [hne]
        rw [hcalc] at hr
        linarith
      rw [huv0, hvv]; norm_num
    · have hvv_pos : 0 < B v v := lt_of_le_of_ne (hB_nn v) (Ne.symm hvv)
      have hr := hB_nn (u + (-(B u v) / B v v) • v)
      rw [hB_expand] at hr
      have hcalc : B u u + 2 * (-(B u v) / B v v) * B u v + (-(B u v) / B v v) ^ 2 * B v v =
          B u u - B u v ^ 2 / B v v := by
        field_simp [hvv_pos.ne']
        ring
      rw [hcalc] at hr
      have hle : B u v ^ 2 / B v v ≤ B u u := by linarith
      exact (div_le_iff₀ hvv_pos).mp hle
  have hsq' : B u v ^ 2 ≤ (steinBlockNorm P u * steinBlockNorm P v) ^ 2 := by
    rw [mul_pow, steinBlockNorm_sq hP u, steinBlockNorm_sq hP v]
    exact hsq
  rw [← sq_abs] at hsq'
  change |B u v| ≤ steinBlockNorm P u * steinBlockNorm P v
  exact le_of_sq_le_sq hsq' (mul_nonneg (steinBlockNorm_nonneg P u) (steinBlockNorm_nonneg P v))

/-- Triangle inequality for `steinBlockNorm P` when `P` is positive semidefinite. -/
theorem steinBlockNorm_add_le {ι : Type*} [Fintype ι] {m : ℕ} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (u v : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P (u + v) ≤ steinBlockNorm P u + steinBlockNorm P v := by
  have hsq : steinBlockNorm P (u + v) ^ 2 ≤ (steinBlockNorm P u + steinBlockNorm P v) ^ 2 := by
    rw [steinBlockNorm_sq hP (u + v)]
    have hexpand : ∑ a, ∑ b, P a b * inner ℝ ((u + v) a) ((u + v) b) =
        (∑ a, ∑ b, P a b * inner ℝ (u a) (u b)) +
          2 * (∑ a, ∑ b, P a b * inner ℝ (u a) (v b)) +
          (∑ a, ∑ b, P a b * inner ℝ (v a) (v b)) := by
      have hterm : ∀ a b, P a b * inner ℝ ((u + v) a) ((u + v) b) =
          P a b * inner ℝ (u a) (u b) +
            (P a b * inner ℝ (u a) (v b) + P a b * inner ℝ (v a) (u b)) +
            P a b * inner ℝ (v a) (v b) := fun a b ↦ by
        simp only [Pi.add_apply, inner_add_left, inner_add_right]
        ring
      have hsym : ∑ a, ∑ b, P a b * inner ℝ (v a) (u b) =
          ∑ a, ∑ b, P a b * inner ℝ (u a) (v b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hPsym : P a b = P b a := (congr_fun₂ hP.isHermitian a b).symm
        rw [hPsym, real_inner_comm]
      simp only [hterm, Finset.sum_add_distrib]
      linarith
    rw [hexpand, ← steinBlockNorm_sq hP u, ← steinBlockNorm_sq hP v]
    have hcs := (le_abs_self _).trans (abs_sum_inner_le_steinBlockNorm hP u v)
    linarith [add_sq (steinBlockNorm P u) (steinBlockNorm P v)]
  exact le_of_sq_le_sq hsq (add_nonneg (steinBlockNorm_nonneg P u) (steinBlockNorm_nonneg P v))

/-- Triangle inequality for differences under `steinBlockNorm P`. -/
theorem steinBlockNorm_sub_le {ι : Type*} [Fintype ι] {m : ℕ} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (u v : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P (u - v) ≤ steinBlockNorm P u + steinBlockNorm P v := by
  simpa [sub_eq_add_neg] using steinBlockNorm_add_le hP u (-v)

/-- Definiteness of `steinBlockNorm P` when `P` is positive definite. -/
theorem steinBlockNorm_eq_zero_iff {ι : Type*} [Fintype ι] {m : ℕ}
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (w : ι → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm P w = 0 ↔ w = 0 := by
  constructor
  · intro h0
    rw [← augEuclidNorm_eq_zero_iff]
    have hsq : steinBlockNorm P w ^ 2 = 0 := by simp [h0]
    rw [steinBlockNorm_sq hP.posSemidef, sum_mul_inner_eq_sum_dotProduct] at hsq
    have hcoord : ∀ k : Fin m, (fun a ↦ w a k) = 0 := fun k ↦ by
      by_contra hne
      have hk_pos : 0 < (fun a ↦ w a k) ⬝ᵥ (P *ᵥ fun b ↦ w b k) := hP.dotProduct_mulVec_pos hne
      have hk_le : (fun a ↦ w a k) ⬝ᵥ (P *ᵥ fun b ↦ w b k) ≤ 0 := by
        rw [← hsq]
        exact Finset.single_le_sum
          (f := fun j : Fin m ↦ (fun a ↦ w a j) ⬝ᵥ (P *ᵥ fun b ↦ w b j))
          (fun j _ ↦ by simpa using hP.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ w a j))
          (Finset.mem_univ k)
      linarith
    have hw0 : w = 0 := by
      ext a k
      simpa using congrFun (hcoord k) a
    rw [hw0]
    exact augEuclidNorm_zero
  · rintro rfl; exact steinBlockNorm_zero P

private lemma steinBlockNorm_augEuclidNorm_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hP1 : (P - 1).PosSemidef)
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm w ≤ steinBlockNorm P w := by
  have hsq : augEuclidNorm w ^ 2 ≤ steinBlockNorm P w ^ 2 := by
    rw [augEuclidNorm_sq, steinBlockNorm_sq hP, sum_mul_inner_eq_sum_dotProduct]
    have heq : ∑ a : ι, ‖w a‖ ^ 2 =
        ∑ k : Fin m, (fun a ↦ w a k) ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ fun b ↦ w b k) := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [dotProduct, sq]
    rw [heq, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hsub := hP1.dotProduct_mulVec_nonneg (fun a ↦ w a k)
    simpa [Matrix.sub_mulVec, dotProduct_sub] using hsub
  exact le_of_sq_le_sq hsq (steinBlockNorm_nonneg P w)

/-- Norm equivalence between `augEuclidNorm` and `steinBlockNorm (augLyapunovMatrix C τ τbar)`,
uniform across all state dimensions `m`. -/
theorem steinBlockNorm_augEuclidNorm_bounds {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    ∃ d : ℝ, 1 < d ∧ ∀ {m : ℕ} (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)),
      augEuclidNorm w ≤ steinBlockNorm (augLyapunovMatrix C τ τbar) w ∧
        steinBlockNorm (augLyapunovMatrix C τ τbar) w ≤ d * augEuclidNorm w := by
  let P := augLyapunovMatrix C τ τbar
  have hP : P.PosDef := augLyapunovMatrix_posDef hC hC_irr hτ hdiag
  have hP1 : (P - 1).PosSemidef := augLyapunovMatrix_posSemidef_sub_one hC hC_irr hτ hdiag
  obtain ⟨_, β, _, hβ_pos, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  let β' := max β 2
  have hβ'_gt1 : 1 < β' := lt_of_lt_of_le (by norm_num) (le_max_right β 2)
  let d := √β'
  have hd_gt1 : 1 < d := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hβ'_gt1)
  refine ⟨d, hd_gt1, fun {m} w ↦ ⟨steinBlockNorm_augEuclidNorm_lower hP.posSemidef hP1 w, ?_⟩⟩
  have hsq : steinBlockNorm P w ^ 2 ≤ (d * augEuclidNorm w) ^ 2 := by
    rw [steinBlockNorm_sq hP.posSemidef, sum_mul_inner_eq_sum_dotProduct, mul_pow,
      Real.sq_sqrt (by linarith), augEuclidNorm_sq]
    have hrhs : β' * ∑ a, ‖w a‖ ^ 2 = ∑ k : Fin m, β' * ∑ a, (w a k) ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hbd := (hP_bds () (WithLp.toLp 2 (fun a ↦ w a k))).2
    have hnorm : ‖WithLp.toLp 2 (fun a ↦ w a k)‖ ^ 2 = ∑ a, (w a k) ^ 2 := by
      simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (fun a ↦ w a k))
    rw [Matrix.toQuadraticForm'_apply, hnorm] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left β 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (augEuclidNorm_nonneg w))

/-- Exact quadratic Stein step identity for `P := augLyapunovMatrix C τ τbar` and
`Q := augDeflation C τ τbar`:
`steinBlockNorm P w ^ 2 - steinBlockNorm P (augMulVec Q w) ^ 2 = augEuclidNorm w ^ 2`. -/
theorem steinBlockNorm_augDeflation_sq_sub {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {m : ℕ} (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    steinBlockNorm (augLyapunovMatrix C τ τbar) w ^ 2 -
        steinBlockNorm (augLyapunovMatrix C τ τbar)
          (augMulVec (augDeflation C τ τbar) w) ^ 2 =
      augEuclidNorm w ^ 2 := by
  let P := augLyapunovMatrix C τ τbar
  let Q := augDeflation C τ τbar
  have hP := (augLyapunovMatrix_posDef hC hC_irr hτ hdiag).posSemidef
  have hstein := steinLinearMap_augLyapunovMatrix hC hC_irr hτ hdiag
  rw [steinBlockNorm_sq hP, steinBlockNorm_sq hP, augEuclidNorm_sq]
  rw [sum_mul_inner_eq_sum_dotProduct, sum_mul_inner_eq_sum_dotProduct]
  simp_rw [augMulVec_apply_coord]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin m,
      ((fun a ↦ w a k) ⬝ᵥ (P *ᵥ fun b ↦ w b k) -
        (Q *ᵥ fun a ↦ w a k) ⬝ᵥ (P *ᵥ (Q *ᵥ fun b ↦ w b k))) =
        ∑ a, (w a k) ^ 2 := fun k ↦ by
    rw [Matrix.dotProduct_steinLinearMap_mulVec, hstein]
    simp [Matrix.one_mulVec, dotProduct, sq]
  calc ∑ k : Fin m,
        ((fun a ↦ w a k) ⬝ᵥ (P *ᵥ fun b ↦ w b k) -
          (Q *ᵥ fun a ↦ w a k) ⬝ᵥ (P *ᵥ (Q *ᵥ fun b ↦ w b k)))
      = ∑ k : Fin m, ∑ a, (w a k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ a, ∑ k : Fin m, (w a k) ^ 2 := Finset.sum_comm
    _ = ∑ a, ‖w a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ (EuclideanSpace.real_norm_sq_eq (w a)).symm

/-- Exact Stein-norm contraction for `augDeflation` and `augConsensusMatrix` (the consensus error
contraction lemma): there exists `σ ∈ (0, 1)` such that for every `s₀ ≠ 0` (`y_∞ = s₀ • πbar`,
`ā = s₀⁻¹ • ∑ x, a x`),
`steinBlockNorm P (augMulVec C̄ a - fun b ↦ y_∞ b • ā) ≤
  σ * steinBlockNorm P (a - fun b ↦ y_∞ b • ā)`. -/
theorem steinBlockNorm_augConsensusMatrix_contraction {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ {m : ℕ} (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)),
        steinBlockNorm (augLyapunovMatrix C τ τbar)
          (augMulVec (augDeflation C τ τbar) w) ≤
          σ * steinBlockNorm (augLyapunovMatrix C τ τbar) w) ∧
      (∀ {m : ℕ} {s₀ : ℝ}, s₀ ≠ 0 →
        ∀ (a : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)),
          let y_inf := s₀ • augStationaryVec C τ τbar
          let a_bar := s₀⁻¹ • ∑ x, a x
          steinBlockNorm (augLyapunovMatrix C τ τbar)
            (augMulVec (augConsensusMatrix (τbar := τbar) C τ) a - fun b ↦ y_inf b • a_bar) ≤
            σ * steinBlockNorm (augLyapunovMatrix C τ τbar) (a - fun b ↦ y_inf b • a_bar)) := by
  let P := augLyapunovMatrix C τ τbar
  let Cbar := augConsensusMatrix (τbar := τbar) C τ
  let πbar := augStationaryVec C τ τbar
  let Q := augDeflation C τ τbar
  obtain ⟨d, hd_gt1, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  let σ : ℝ := √(1 - (d ^ 2)⁻¹)
  have hd2_gt1 : 1 < d ^ 2 := by nlinarith
  have hinv_pos : 0 < (d ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_lt1 : (d ^ 2)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hd2_gt1)
  have hσ_mem : σ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr (by linarith),
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩
  have hQ_le : ∀ {m : ℕ} (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)),
      steinBlockNorm P (augMulVec Q w) ≤ σ * steinBlockNorm P w := by
    intro m w
    have hid := steinBlockNorm_augDeflation_sq_sub hC hC_irr hτ hdiag w
    have hw_up := (hbds w).2
    have hlow_sq : (d ^ 2)⁻¹ * steinBlockNorm P w ^ 2 ≤ augEuclidNorm w ^ 2 := by
      have hsq : steinBlockNorm P w ^ 2 ≤ d ^ 2 * augEuclidNorm w ^ 2 := by
        have h := pow_le_pow_left₀ (steinBlockNorm_nonneg P w) hw_up 2
        rwa [mul_pow] at h
      calc (d ^ 2)⁻¹ * steinBlockNorm P w ^ 2
          ≤ (d ^ 2)⁻¹ * (d ^ 2 * augEuclidNorm w ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hinv_pos.le
        _ = augEuclidNorm w ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hQw_sq : steinBlockNorm P (augMulVec Q w) ^ 2 ≤ (σ * steinBlockNorm P w) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have heq : steinBlockNorm P (augMulVec Q w) ^ 2 =
          steinBlockNorm P w ^ 2 - augEuclidNorm w ^ 2 := by linarith
      rw [heq]
      linarith [show (1 - (d ^ 2)⁻¹) * steinBlockNorm P w ^ 2 =
          steinBlockNorm P w ^ 2 - (d ^ 2)⁻¹ * steinBlockNorm P w ^ 2 by ring]
    exact le_of_sq_le_sq hQw_sq (mul_nonneg hσ_mem.1.le (steinBlockNorm_nonneg P w))
  refine ⟨σ, hσ_mem, hQ_le, fun {m} {s₀} hs₀ a ↦ ?_⟩
  dsimp only
  let y_inf := s₀ • πbar
  let a_bar := s₀⁻¹ • ∑ x, a x
  let w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m) := a - fun b ↦ y_inf b • a_bar
  have hCw : augMulVec Cbar (fun b ↦ y_inf b • a_bar) = fun b ↦ y_inf b • a_bar := by
    rw [augMulVec_const_smul]
    ext b k
    have hfix : Cbar *ᵥ y_inf = y_inf := by
      change Cbar *ᵥ (s₀ • πbar) = s₀ • πbar
      rw [Matrix.mulVec_smul, augConsensusMatrix_mulVec_augStationaryVec hC hC_irr hτ]
    rw [hfix]
  have hPw : augMulVec (Matrix.vecMulVec πbar 1) w = 0 := by
    rw [augMulVec_vecMulVec]
    ext b k
    simp only [Pi.one_apply, one_smul, Pi.zero_apply, PiLp.zero_apply, euclideanSpace_sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hsum_w : ∑ x, w x k = 0 := by
      simp only [w, Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib]
      have hconst : ∑ x, y_inf x * a_bar k = ∑ x, a x k := by
        simp only [y_inf, a_bar, πbar, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
          ← Finset.sum_mul, ← Finset.mul_sum, sum_augStationaryVec hC hC_irr hτ, mul_one,
          euclideanSpace_sum_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hs₀, one_mul]
      rw [hconst, sub_self]
    rw [hsum_w, mul_zero]
  have hQ_eq : augMulVec Q w = augMulVec Cbar a - fun b ↦ y_inf b • a_bar := by
    dsimp only [Q, y_inf, a_bar, w]
    rw [augDeflation_def, augMulVec_sub_matrix, hPw, sub_zero, augMulVec_sub, hCw]
  simpa only [hQ_eq] using hQ_le w

end SteinNormAndContraction

end Papers.arxiv_2510_02889
