module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2503_20378.Basic
public import Papers.arxiv_2503_20378.Defs

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2503_20378.SpeedGradient

/-!
# Section 4: Suboptimal robustness of adaptive passification output feedback

Formalizes the adaptive passification output-feedback example from Section 4 of Alexander
Fradkov, *Estimated optimality and robustness of nonlinear adaptive control systems under bounded
disturbances* (`arXiv:2503.20378v1`):

* Disturbed linear plant `(plant-dist)` (`IsPassifiedPlantSol`) and output-feedback speed-gradient
  adaptation law `(adap-out-con)` (`IsPassificationOutputController`) with quadratic goal
  `Q(x) = (1 / 2) xᵀ H x` (`passificationGoalQ`);
* Equivalence `passification_iff_kyp_posSemidef` bridging `(H B = L g, H A_* + A_*ᵀ H ≤ -2 σ_* H)`
  to nonpositivity of the passivity KYP LMI matrix (`passivityKypMatrix`);
* Verification of `ProblemAssumptions` (`passification_problemAssumptions`) with parameters
  `σ = 1 / 2`, `α₀ = 2 σ_*`, and `α₁ = √(2 λ⁺)` (with `λ⁺ = λ_max(H)`), yielding ultimate
  boundedness (`passification_ultimateBounded`) and the repaired state accuracy bound
  (`passification_error_bound` and `passification_error_bound_printed_eps`, correcting the missing
  factor of `2` in `(error-bound)` and the parameter conditions `(param)` from `ε θ^*` / `α λ > 0`
  to `ε σ_*` / `α λ ≥ σ_*`);
* Joint `n = 2, l = 2` non-vacuity witness (`passification_witness`).

## Main declarations

* `Papers.«arxiv-2503.20378».passificationPlantF`,
  `Papers.«arxiv-2503.20378».passificationGoalQ`,
  `Papers.«arxiv-2503.20378».IsPassifiedPlantSol`,
  `Papers.«arxiv-2503.20378».IsPassificationOutputController`.
* `Papers.«arxiv-2503.20378».passivityKypMatrix`,
  `Papers.«arxiv-2503.20378».passification_iff_kyp_posSemidef`,
  `Papers.«arxiv-2503.20378».passification_problemAssumptions`,
  `Papers.«arxiv-2503.20378».passification_ultimateBounded`,
  `Papers.«arxiv-2503.20378».passification_error_bound`,
  `Papers.«arxiv-2503.20378».passification_error_bound_printed_eps`,
  `Papers.«arxiv-2503.20378».passification_witness`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix Real Set
open scoped Topology InnerProductSpace

section PassificationSetup

/-- Nominal closed-loop drift of the passification plant (`plant-dist`) under `u = ⟪θ, Lᵀ x⟫`:
`F(x, θ, t) = A x + ⟪θ, Lᵀ x⟫ B`. -/
noncomputable def passificationPlantF {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin l)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp) + ⟪θ, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ • B

lemma passificationPlantF_def {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin l)) (t : ℝ) :
    passificationPlantF A B L x θ t =
      WithLp.toLp 2 (A *ᵥ x.ofLp) + ⟪θ, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ • B := by
  unfold passificationPlantF
  rfl

/-- Quadratic goal function `Q(x) = (1 / 2) xᵀ H x` (Section 4). -/
noncomputable def passificationGoalQ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 : ℝ)⁻¹ * (x.ofLp ⬝ᵥ H *ᵥ x.ofLp)

lemma passificationGoalQ_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    passificationGoalQ H x = (2 : ℝ)⁻¹ * (x.ofLp ⬝ᵥ H *ᵥ x.ofLp) := by
  unfold passificationGoalQ
  rfl

/-- Disturbed linear plant (`plant-dist`) under output feedback `u = ⟪θ, y⟫` (`y = Lᵀ x`):
`ẋ(t) = A x(t) + u(t) B + f(x(t), u(t), t)` for `t ≥ 0`. -/
def IsPassifiedPlantSol {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin l)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivAt x (passificationPlantF A B L (x t) (θ t) t +
      f (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t) t

@[simp]
lemma isPassifiedPlantSol_iff {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin l)) :
    IsPassifiedPlantSol A B L f x θ ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt x (passificationPlantF A B L (x t) (θ t) t +
        f (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t) t := Iff.rfl

/-- Adaptive passification output-feedback law (`adap-out-con`, Section 4):
`θ̇(t) = -Γ [κ (gᵀ y) y + α (θ - θ̄)]` where `y = Lᵀ x`. -/
def IsPassificationOutputController {n l : ℕ}
    (L : Matrix (Fin n) (Fin l) ℝ) (Γ : Matrix (Fin l) (Fin l) ℝ)
    (κ α : ℝ) (g θbar : EuclideanSpace ℝ (Fin l))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin l)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivAt θ (-Γ.toEuclideanLin
      ((κ * ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ) • WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) +
        α • (θ t - θbar))) t

@[simp]
lemma isPassificationOutputController_iff {n l : ℕ}
    (L : Matrix (Fin n) (Fin l) ℝ) (Γ : Matrix (Fin l) (Fin l) ℝ)
    (κ α : ℝ) (g θbar : EuclideanSpace ℝ (Fin l))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin l)) :
    IsPassificationOutputController L Γ κ α g θbar x θ ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt θ (-Γ.toEuclideanLin
        ((κ * ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ) • WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) +
          α • (θ t - θbar))) t := Iff.rfl

end PassificationSetup

section KYPBridgeAndAssumptions

/-- Exact gradient of the quadratic goal `passificationGoalQ H` when `H` is Hermitian. -/
private lemma hasGradientAt_passificationGoalQ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (passificationGoalQ H) (H.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hQuad : passificationGoalQ H = fun v ↦ (2 : ℝ)⁻¹ * ⟪v, H.toEuclideanLin v⟫_ℝ := by
    ext v
    rw [passificationGoalQ_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, dotProduct_comm]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have h1 := (hasFDerivAt_id x (𝕜 := ℝ)).inner ℝ
    (H.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := x))
  have h2 := h1.const_smul (2 : ℝ)⁻¹
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    congrFun hQuad z)
  ext v
  have hsym_xv : ⟪x, H.toEuclideanLin v⟫_ℝ = ⟪v, H.toEuclideanLin x⟫_ℝ := by
    rw [← hsym x v, real_inner_comm]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', fderivInnerCLM_apply,
    id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [hsym_xv, real_inner_comm (H.toEuclideanLin x) v]
  ring

/-- Passivity Kalman–Yakubovich–Popov (KYP) LMI block matrix
`[[Aᵀ P + P A, P B - (1 / 2) C], [(P B - (1 / 2) C)ᵀ, 0]]` on `Fin n ⊕ Unit` for a SISO
system `(A, B, C)` with storage matrix `P` and supply rate `u y`. -/
noncomputable def passivityKypMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B C : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl r, Sum.inl c => (Aᵀ * P + P * A) r c
    | Sum.inl r, Sum.inr _ => (P *ᵥ B - (2 : ℝ)⁻¹ • C) r
    | Sum.inr _, Sum.inl c => (P *ᵥ B - (2 : ℝ)⁻¹ • C) c
    | Sum.inr _, Sum.inr _ => 0

private lemma isHermitian_passivityKypMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B C : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) :
    (passivityKypMatrix A B C P).IsHermitian := by
  ext i j
  have hPsymm : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP).eq
  cases i with
  | inl r =>
    cases j with
    | inl c =>
      simp only [Matrix.conjTranspose_apply, star_trivial, passivityKypMatrix, Matrix.of_apply]
      have hT : (Aᵀ * P + P * A)ᵀ = Aᵀ * P + P * A := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hPsymm, add_comm]
      have hrc := congr_fun (congr_fun hT r) c
      simpa only [Matrix.transpose_apply] using hrc
    | inr u =>
      simp [passivityKypMatrix]
  | inr u =>
    cases j with
    | inl c =>
      simp [passivityKypMatrix]
    | inr v =>
      simp [passivityKypMatrix]

private lemma dotProduct_passivityKypMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B C : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian)
    (e : Fin n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ))
      (passivityKypMatrix A B C P *ᵥ Sum.elim e (fun _ ↦ δ)) =
      2 * (e ⬝ᵥ (P *ᵥ (A *ᵥ e))) + 2 * δ * (e ⬝ᵥ (P *ᵥ B - (2 : ℝ)⁻¹ • C)) := by
  have hPsymm : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP).eq
  have hmv_inl : ∀ r : Fin n,
      (passivityKypMatrix A B C P *ᵥ Sum.elim e (fun _ ↦ δ)) (Sum.inl r) =
        ((Aᵀ * P + P * A) *ᵥ e) r + δ * (P *ᵥ B - (2 : ℝ)⁻¹ • C) r := by
    intro r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, passivityKypMatrix, Matrix.of_apply]
    ring
  have hmv_inr :
      (passivityKypMatrix A B C P *ᵥ Sum.elim e (fun _ ↦ δ)) (Sum.inr ()) =
        e ⬝ᵥ (P *ᵥ B - (2 : ℝ)⁻¹ • C) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, passivityKypMatrix, Matrix.of_apply, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hquad_sym : e ⬝ᵥ ((Aᵀ * P) *ᵥ e) = e ⬝ᵥ (P *ᵥ (A *ᵥ e)) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm,
      dotProduct_comm]
  calc
    dotProduct (Sum.elim e (fun _ ↦ δ))
        (passivityKypMatrix A B C P *ᵥ Sum.elim e (fun _ ↦ δ))
        = (∑ r : Fin n, e r * (passivityKypMatrix A B C P *ᵥ Sum.elim e (fun _ ↦ δ)) (Sum.inl r)) +
            δ * (passivityKypMatrix A B C P *ᵥ Sum.elim e (fun _ ↦ δ)) (Sum.inr ()) := by
          simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
            Sum.elim_inl, Sum.elim_inr]
    _ = (∑ r : Fin n, e r * (((Aᵀ * P + P * A) *ᵥ e) r + δ * (P *ᵥ B - (2 : ℝ)⁻¹ • C) r)) +
          δ * (e ⬝ᵥ (P *ᵥ B - (2 : ℝ)⁻¹ • C)) := by
          simp_rw [hmv_inl, hmv_inr]
    _ = e ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ e) +
          δ * (e ⬝ᵥ (P *ᵥ B - (2 : ℝ)⁻¹ • C)) +
          δ * (e ⬝ᵥ (P *ᵥ B - (2 : ℝ)⁻¹ • C)) := by
          simp only [mul_add, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = 2 * (e ⬝ᵥ (P *ᵥ (A *ᵥ e))) + 2 * δ * (e ⬝ᵥ (P *ᵥ B - (2 : ℝ)⁻¹ • C)) := by
          rw [Matrix.add_mulVec, dotProduct_add, hquad_sym, ← Matrix.mulVec_mulVec]
          ring

/-- Equivalence between the shifted passification conditions `(H B = L g, H A_* + A_*ᵀ H ≤
-2 σ_* H)` and nonpositivity of the passivity KYP LMI matrix (`passivityKypMatrix`) for the
shifted system `(A_* + σ_* I, B, L g)` with storage matrix `(1 / 2) • H`. -/
theorem passification_iff_kyp_posSemidef {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (θstar g : EuclideanSpace ℝ (Fin l)) (σstar : ℝ) :
    let Astar : Matrix (Fin n) (Fin n) ℝ := A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)
    (H *ᵥ B.ofLp = L *ᵥ g.ofLp ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          v.ofLp ⬝ᵥ (H *ᵥ (Astar *ᵥ v.ofLp)) ≤ -σstar * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) ↔
      (-passivityKypMatrix (Astar + σstar • (1 : Matrix (Fin n) (Fin n) ℝ))
        B.ofLp (L *ᵥ g.ofLp) ((2 : ℝ)⁻¹ • H)).PosSemidef := by
  intro Astar
  have hH2 : ((2 : ℝ)⁻¹ • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have hneg_herm : (-passivityKypMatrix (Astar + σstar • (1 : Matrix (Fin n) (Fin n) ℝ))
      B.ofLp (L *ᵥ g.ofLp) ((2 : ℝ)⁻¹ • H)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
      (isHermitian_passivityKypMatrix _ _ _ hH2).eq]
  have hpsd_iff :
      (-passivityKypMatrix (Astar + σstar • (1 : Matrix (Fin n) (Fin n) ℝ))
        B.ofLp (L *ᵥ g.ofLp) ((2 : ℝ)⁻¹ • H)).PosSemidef ↔
      ∀ v : Fin n ⊕ Unit → ℝ,
        v ⬝ᵥ (passivityKypMatrix (Astar + σstar • (1 : Matrix (Fin n) (Fin n) ℝ))
          B.ofLp (L *ᵥ g.ofLp) ((2 : ℝ)⁻¹ • H) *ᵥ v) ≤ 0 := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · intro ⟨_, hnn⟩ v
      have h := hnn v
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] at h
      exact h
    · intro hle
      refine ⟨hneg_herm, fun v ↦ ?_⟩
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
      exact hle v
  have hform : ∀ (e : Fin n → ℝ) (δ : ℝ),
      dotProduct (Sum.elim e (fun _ ↦ δ))
        (passivityKypMatrix (Astar + σstar • (1 : Matrix (Fin n) (Fin n) ℝ))
          B.ofLp (L *ᵥ g.ofLp) ((2 : ℝ)⁻¹ • H) *ᵥ Sum.elim e (fun _ ↦ δ)) =
        (e ⬝ᵥ (H *ᵥ (Astar *ᵥ e)) + σstar * (e ⬝ᵥ (H *ᵥ e))) +
          δ * (e ⬝ᵥ (H *ᵥ B.ofLp - L *ᵥ g.ofLp)) := by
    intro e δ
    rw [dotProduct_passivityKypMatrix _ _ _ hH2 e δ]
    have h1 : ((2 : ℝ)⁻¹ • H) *ᵥ ((Astar + σstar • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ e) =
        (2 : ℝ)⁻¹ • (H *ᵥ (Astar *ᵥ e) + σstar • (H *ᵥ e)) := by
      ext i
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : ((2 : ℝ)⁻¹ • H) *ᵥ B.ofLp - (2 : ℝ)⁻¹ • (L *ᵥ g.ofLp) =
        (2 : ℝ)⁻¹ • (H *ᵥ B.ofLp - L *ᵥ g.ofLp) := by
      ext i
      simp only [Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hpsd_iff]
  constructor
  · rintro ⟨hHB, hlyap⟩ v
    let e : Fin n → ℝ := v ∘ Sum.inl
    let δ : ℝ := v (Sum.inr ())
    have hv : v = Sum.elim e (fun _ ↦ δ) := by
      ext i
      cases i with
      | inl k => rfl
      | inr u => cases u; rfl
    rw [hv, hform, hHB, sub_self, dotProduct_zero, mul_zero, add_zero]
    have hl := hlyap (WithLp.toLp 2 e)
    linarith
  · intro hkyp
    refine ⟨?_, fun v ↦ ?_⟩
    · have hlin : ∀ e : Fin n → ℝ, e ⬝ᵥ (H *ᵥ B.ofLp - L *ᵥ g.ofLp) = 0 := by
        intro e
        set q := e ⬝ᵥ (H *ᵥ (Astar *ᵥ e)) + σstar * (e ⬝ᵥ (H *ᵥ e))
        set r := e ⬝ᵥ (H *ᵥ B.ofLp - L *ᵥ g.ofLp)
        by_contra hr
        let δ : ℝ := (|q| + 1) / r
        have hpos : 0 < q + δ * r := by
          have hmul : δ * r = |q| + 1 := div_mul_cancel₀ _ hr
          rw [hmul]
          linarith [neg_abs_le q]
        have hle := hkyp (Sum.elim e (fun _ ↦ δ))
        rw [hform] at hle
        exact not_lt_of_ge hle hpos
      ext i
      let ei : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
      have hi := hlin ei
      simp only [ei, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.sub_apply] at hi
      exact sub_eq_zero.mp hi
    · have hle := hkyp (Sum.elim v.ofLp (fun _ ↦ 0))
      rw [hform, zero_mul, add_zero] at hle
      linarith

private lemma dotProduct_mulVec_eq_inner_transpose {n l : ℕ}
    (L : Matrix (Fin n) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin l)) :
    (L *ᵥ u.ofLp) ⬝ᵥ x.ofLp = ⟪u, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma speedFunction_passification {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    {g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin l)) (t : ℝ) :
    speedFunction (passificationPlantF A B L) (passificationGoalQ H) x θ t =
      x.ofLp ⬝ᵥ (H *ᵥ (A *ᵥ x.ofLp)) +
        ⟪θ, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ * ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ := by
  rw [speedFunction_def, (hasGradientAt_passificationGoalQ hH x).gradient, passificationPlantF_def,
    inner_add_right, inner_smul_right]
  have h1 : ⟪H.toEuclideanLin x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ =
      x.ofLp ⬝ᵥ (H *ᵥ (A *ᵥ x.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.isHermitian_iff_isSymm.mp hH |>.eq, dotProduct_comm]
  have h2 : ⟪H.toEuclideanLin x, B⟫_ℝ = ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.isHermitian_iff_isSymm.mp hH |>.eq, hHB]
    exact dotProduct_mulVec_eq_inner_transpose L x g
  rw [h1, h2]

private lemma hasGradientAt_speed_passification {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    {g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin l)) (t : ℝ) :
    HasGradientAt (fun ϑ ↦ speedFunction (passificationPlantF A B L) (passificationGoalQ H) x ϑ t)
      (⟪g, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫_ℝ • WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let y : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)
  let v₀ : EuclideanSpace ℝ (Fin l) := ⟪g, y⟫_ℝ • y
  have hlin : HasFDerivAt (fun ϑ ↦ x.ofLp ⬝ᵥ (H *ᵥ (A *ᵥ x.ofLp)) + ⟪v₀, ϑ⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l)) v₀) θ := by
    have h1 := (hasFDerivAt_const (x.ofLp ⬝ᵥ (H *ᵥ (A *ᵥ x.ofLp))) θ).add
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l)) v₀).hasFDerivAt
    refine (h1.congr_fderiv (by ext u; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun ϑ ↦ by simp [InnerProductSpace.toDual_apply_apply])
  refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun ϑ ↦ ?_)
  dsimp only
  rw [speedFunction_passification A B L hH hHB]
  simp only [v₀, y, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm ϑ _]
  ring

/-- The output-feedback controller (`adap-out-con`) is identically the additive negative-feedback
speed-gradient law (`2.43`) with `ζ(θ) = α • (θ - θ̄)` when `H B = L g`. -/
lemma isPassificationOutputController_iff_additive {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    {g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    (Γ : Matrix (Fin l) (Fin l) ℝ) (κ α : ℝ) (θbar : EuclideanSpace ℝ (Fin l))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin l)) :
    IsPassificationOutputController L Γ κ α g θbar x θ ↔
      IsAdditiveFeedbackSGLaw (passificationPlantF A B L) (passificationGoalQ H) Γ κ
        (fun ϑ ↦ α • (ϑ - θbar)) x θ := by
  rw [isPassificationOutputController_iff, isAdditiveFeedbackSGLaw_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hg := (hasGradientAt_speed_passification A B L hH hHB (x t) (θ t) t).gradient
  rw [hg, smul_smul]

/-- Under passifiability (`H.PosDef`, `H B = L g`, and `vᵀ H A_* v ≤ -σ_* vᵀ H v`), the linear
plant (`plant-dist`) with bounded trajectory disturbance `‖f_traj(t)‖ ≤ Δ_f` satisfies
`ProblemAssumptions` with `α₀ = 2 σ_*`, `α₁ = √(2 λ_max(H))`, and `σ = 1 / 2`. -/
theorem passification_problemAssumptions {n l : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin l) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {θstar g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    {σstar : ℝ} (hσstar : 0 < σstar)
    (hlyap : ∀ v : EuclideanSpace ℝ (Fin n),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -σstar * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)))
    {Δf : ℝ} (hΔf : 0 ≤ Δf) {f_traj : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_bdd : ∀ t ≥ 0, ‖f_traj t‖ ≤ Δf) :
    let admissible :
        ((ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin l)) → Prop) → Prop :=
      fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀
    let ξ : ControlProblem n l :=
      ⟨passificationPlantF A B L, f_traj, passificationGoalQ H, admissible⟩
    ProblemAssumptions ξ (2 * σstar) (√(2 * hH.isHermitian.maxEigenvalue)) (1 / 2) Δf θstar := by
  intro admissible ξ
  have hmax_pos : 0 < hH.isHermitian.maxEigenvalue :=
    hH.minEigenvalue_pos.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
  have hL_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin l))) := by
    have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ Lᵀ.toEuclideanLin y) :=
      Lᵀ.toEuclideanLin.toContinuousLinearMap.continuous
    simpa [Matrix.toLpLin_apply] using hlin
  refine
    { Q_nonneg := fun y ↦ mul_nonneg (by positivity) (hH.posSemidef.dotProduct_mulVec_nonneg y.ofLp)
      Q_diff := fun y ↦ (hasGradientAt_passificationGoalQ hH.isHermitian y).differentiableAt
      w_diff_theta := fun y t _ ϑ ↦
        (hasGradientAt_speed_passification A B L hH.isHermitian hHB y ϑ t).differentiableAt
      F_loc_bdd := fun R ↦ ?_
      gradQ_loc_bdd := fun R ↦ ?_
      gradW_loc_bdd := fun R ↦ ?_
      Q_continuous := ?_
      Q_coercive := ?_
      w_convex := fun y ϑ ϑ' t _ ↦ ?_
      alpha0_pos := mul_pos two_pos hσstar
      attainability := fun y t _ ↦ ?_
      alpha1_pos := Real.sqrt_pos.mpr (mul_pos two_pos hmax_pos)
      sigma_nonneg := by norm_num
      sigma_lt_one := by norm_num
      gradQ_bound := fun y ↦ ?_
      deltaF_nonneg := hΔf
      f_bound := fun t ht ↦ hf_bdd t ht
      admissible_iff_const := fun _ ↦ Iff.rfl }
  · let CA := ‖A.toEuclideanLin.toContinuousLinearMap‖
    let CL := ‖Lᵀ.toEuclideanLin.toContinuousLinearMap‖
    refine ⟨CA * max R 0 + CL * max R 0 * max R 0 * ‖B‖, fun y ϑ _ hy hϑ _ ↦ ?_⟩
    have hy' : ‖y‖ ≤ max R 0 := hy.trans (le_max_left R 0)
    have hϑ' : ‖ϑ‖ ≤ max R 0 := hϑ.trans (le_max_left R 0)
    dsimp [ξ]
    rw [passificationPlantF_def]
    have hA_y : ‖(WithLp.toLp 2 (A *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ CA * max R 0 := by
      simpa [Matrix.toLpLin_apply, CA] using
        (A.toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))
    have hL_y : ‖(WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin l))‖ ≤ CL * max R 0 := by
      simpa [Matrix.toLpLin_apply, CL] using
        (Lᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))
    have hin : ‖⟪ϑ, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ • B‖ ≤
        CL * max R 0 * max R 0 * ‖B‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |⟪ϑ, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ| ≤
          ‖ϑ‖ * ‖(WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin l))‖ :=
        abs_real_inner_le_norm _ _
      have h2 := h1.trans (mul_le_mul hϑ' hL_y (norm_nonneg _) (le_max_right R 0))
      calc |⟪ϑ, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ| * ‖B‖
          ≤ (max R 0 * (CL * max R 0)) * ‖B‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = CL * max R 0 * max R 0 * ‖B‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add hA_y hin)
  · refine ⟨‖H.toEuclideanLin.toContinuousLinearMap‖ * max R 0, fun y hy ↦ ?_⟩
    rw [show gradient ξ.Q y = H.toEuclideanLin y from
      (hasGradientAt_passificationGoalQ hH.isHermitian y).gradient]
    exact (H.toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (hy.trans (le_max_left R 0)) (norm_nonneg _))
  · let CL := ‖Lᵀ.toEuclideanLin.toContinuousLinearMap‖
    refine ⟨‖g‖ * (CL * max R 0) * (CL * max R 0), fun y ϑ t hy _ _ ↦ ?_⟩
    have hy' : ‖y‖ ≤ max R 0 := hy.trans (le_max_left R 0)
    have hL_y : ‖(WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin l))‖ ≤ CL * max R 0 := by
      simpa [Matrix.toLpLin_apply, CL] using
        (Lᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))
    dsimp [ξ]
    rw [(hasGradientAt_speed_passification A B L hH.isHermitian hHB y ϑ t).gradient,
      norm_smul, Real.norm_eq_abs]
    have hCL_nn : 0 ≤ CL * max R 0 := mul_nonneg (norm_nonneg _) (le_max_right R 0)
    have h1 : |⟪g, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ| ≤
        ‖g‖ * (CL * max R 0) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hL_y (norm_nonneg _))
    exact mul_le_mul h1 hL_y (norm_nonneg _) (mul_nonneg (norm_nonneg _) hCL_nn)
  · dsimp [ξ]
    have hQuad : passificationGoalQ H = fun v ↦ (2 : ℝ)⁻¹ * ⟪v, H.toEuclideanLin v⟫_ℝ := by
      ext v
      rw [passificationGoalQ_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, dotProduct_comm]
    rw [hQuad]
    exact continuous_const.mul
      (continuous_id.inner H.toEuclideanLin.toContinuousLinearMap.continuous)
  · dsimp [ξ]
    have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
        (cocompact (EuclideanSpace ℝ (Fin n))) atTop := tendsto_norm_cocompact_atTop
    have hsq : Tendsto
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (hH.isHermitian.minEigenvalue / 2) * ‖y‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin n))) atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm).const_mul_atTop
        (div_pos hH.minEigenvalue_pos two_pos)
    refine tendsto_atTop_mono (fun y ↦ ?_) hsq
    have hray := minEigenvalue_mul_norm_sq_le_dotProduct hH y
    rw [passificationGoalQ_def]
    linarith
  · dsimp [ξ]
    rw [(hasGradientAt_speed_passification A B L hH.isHermitian hHB y ϑ t).gradient,
      speedFunction_passification A B L hH.isHermitian hHB,
      speedFunction_passification A B L hH.isHermitian hHB,
      inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    have hcomm1 : ⟪WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp), ϑ'⟫_ℝ = ⟪ϑ', WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ :=
      real_inner_comm _ _
    have hcomm2 : ⟪WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp), ϑ⟫_ℝ = ⟪ϑ, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm1, hcomm2]
    linarith
  · dsimp [ξ]
    rw [speedFunction_passification A B L hH.isHermitian hHB, passificationGoalQ_def]
    have h_ast : y.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ y.ofLp)) =
        y.ofLp ⬝ᵥ (H *ᵥ (A *ᵥ y.ofLp)) +
          ⟪θstar, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ * ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ := by
      rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
      congr 1
      have hvec : Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp) *ᵥ y.ofLp =
          ⟪θstar, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ • B.ofLp := by
        have hdot := dotProduct_mulVec_eq_inner_transpose L y θstar
        ext i
        rw [← hdot]
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hHB]
      have hdot2 : y.ofLp ⬝ᵥ (L *ᵥ g.ofLp) = ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ y.ofLp)⟫_ℝ := by
        rw [dotProduct_comm]
        exact dotProduct_mulVec_eq_inner_transpose L y g
      rw [hdot2]
    have hl := hlyap y
    rw [h_ast] at hl
    linarith
  · rw [show gradient ξ.Q y = H.toEuclideanLin y from
      (hasGradientAt_passificationGoalQ hH.isHermitian y).gradient]
    have hquad_nn : 0 ≤ ξ.Q y :=
      mul_nonneg (by positivity) (hH.posSemidef.dotProduct_mulVec_nonneg y.ofLp)
    have hnorm_sq : ‖H.toEuclideanLin y‖ ^ 2 ≤
        (√(2 * hH.isHermitian.maxEigenvalue) * (ξ.Q y) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.sqrt_eq_rpow, Real.sq_sqrt hquad_nn]
      have hspec := norm_sq_mulVec_le_maxEigenvalue_mul_dotProduct hH y
      dsimp [ξ]
      rw [passificationGoalQ_def]
      linarith
    exact le_of_sq_le_sq hnorm_sq (by positivity)

/-- Ultimate boundedness (`L`-dissipativity) and goal estimate for the adaptive passification
system (`plant-dist`), (`adap-out-con`), applying Theorem 1. -/
theorem passification_ultimateBounded {n l : ℕ} [NeZero n] [NeZero l]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : EuclideanSpace ℝ (Fin n)} {L : Matrix (Fin n) (Fin l) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {θstar g θbar : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    {σstar : ℝ} (hσstar : 0 < σstar)
    (hlyap : ∀ v : EuclideanSpace ℝ (Fin n),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -σstar * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)))
    {Γ : Matrix (Fin l) (Fin l) ℝ} (hΓ : Γ.PosDef)
    {κ α Δf : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hΔf : 0 ≤ Δf)
    (hcond : σstar ≤ α * hΓ.isHermitian.minEigenvalue)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x u t, ‖f x u t‖ ≤ Δf)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hx : IsPassifiedPlantSol A B L f x θ)
    (hθ : IsPassificationOutputController L Γ κ α g θbar x θ) :
    (limsup (fun t ↦ passificationGoalQ H (x t)) atTop ≤
        Δf ^ 2 * hH.isHermitian.maxEigenvalue / (2 * σstar ^ 2) +
          α * ‖θbar - θstar‖ ^ 2 / (2 * κ * σstar)) ∧
      (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      (∃ Bθ : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ Bθ) := by
  let f_traj : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ f (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t
  have hA := passification_problemAssumptions A B L hH hHB hσstar hlyap hΔf
    (f_traj := f_traj) fun t _ ↦ hf (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t
  let Δstar : ℝ := Δf ^ 2 * hH.isHermitian.maxEigenvalue / (2 * σstar ^ 2)
  have hmax_pos : 0 < hH.isHermitian.maxEigenvalue :=
    hH.minEigenvalue_pos.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
  have hΔ : (Δf * √(2 * hH.isHermitian.maxEigenvalue) / (2 * σstar)) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤
      Δstar := by
    have hpow : (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    rw [hpow, Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    dsimp [Δstar]
    field_simp [hσstar.ne']
    ring_nf
    exact le_rfl
  have hNF : ConditionNF (fun ϑ ↦ α • (ϑ - θbar)) θstar (α / 2)
      (α * ‖θbar - θstar‖ ^ 2 / 2 + 1) :=
    conditionNF_smul_sub hα θbar θstar (by positivity) (by linarith)
  have hx_sol : IsDisturbedPlantSol (passificationPlantF A B L) f_traj x θ :=
    (isDisturbedPlantSol_iff _ _ _ _).2 fun t ht ↦
      (isPassifiedPlantSol_iff A B L f x θ).1 hx t ht
  have hθ_sol : IsAdditiveFeedbackSGLaw (passificationPlantF A B L) (passificationGoalQ H) Γ κ
      (fun ϑ ↦ α • (ϑ - θbar)) x θ :=
    (isPassificationOutputController_iff_additive A B L hH.isHermitian hHB Γ κ α θbar x θ).1 hθ
  have hcond' : (2 * σstar) * (1 - (1 / 2 : ℝ)) ≤
      2 * (α / 2) * hΓ.isHermitian.minEigenvalue := by
    linarith
  have h1 := theorem1_additiveFeedback hA hΔ hΓ hκ hNF hcond' hx_sol hθ_sol
  refine ⟨?_, h1.2.1, h1.2.2.1⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ρ'_δ : ℝ := α * ‖θbar - θstar‖ ^ 2 / 2 + δ * κ * σstar
  have hρ'_δ_pos : 0 < ρ'_δ := by positivity
  have hNF_δ : ConditionNF (fun ϑ ↦ α • (ϑ - θbar)) θstar (α / 2) ρ'_δ :=
    conditionNF_smul_sub hα θbar θstar hρ'_δ_pos
      (by dsimp [ρ'_δ]; linarith [show 0 ≤ δ * κ * σstar by positivity])
  have hq_δ := (theorem1_additiveFeedback hA hΔ hΓ hκ hNF_δ hcond' hx_sol hθ_sol).1
  have hrw : Δstar + ρ'_δ / (κ * (2 * σstar) * (1 - (1 / 2 : ℝ))) =
      Δstar + α * ‖θbar - θstar‖ ^ 2 / (2 * κ * σstar) + δ := by
    dsimp [ρ'_δ, Δstar]
    field_simp [hκ.ne', hσstar.ne']
    ring
  linarith [hq_δ, hrw]

/-- **Repaired Section 4 accuracy bound (`error-bound` and `param`)**:
under the passification hypotheses and the corrected parameter conditions
`κ > α ‖θ̄ - θ_*‖² / (ε σ_*)` and `α λ_min(Γ) ≥ σ_*`, every trajectory is bounded on `[0, ∞)` and
satisfies
`Δ_x = limsup_{t → ∞} ‖x(t)‖ ≤ √(λ⁺ / λ⁻) (Δ_f / σ_*) + ε σ_* / (2 Δ_f √(λ⁺ λ⁻))`. -/
theorem passification_error_bound {n l : ℕ} [NeZero n] [NeZero l]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : EuclideanSpace ℝ (Fin n)} {L : Matrix (Fin n) (Fin l) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {θstar g θbar : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    {σstar : ℝ} (hσstar : 0 < σstar)
    (hlyap : ∀ v : EuclideanSpace ℝ (Fin n),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -σstar * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)))
    {Γ : Matrix (Fin l) (Fin l) ℝ} (hΓ : Γ.PosDef)
    {κ α Δf ε : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hΔf : 0 < Δf) (hε : 0 < ε)
    (hκ_lb : α * ‖θbar - θstar‖ ^ 2 / (ε * σstar) < κ)
    (hcond : σstar ≤ α * hΓ.isHermitian.minEigenvalue)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x u t, ‖f x u t‖ ≤ Δf)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hx : IsPassifiedPlantSol A B L f x θ)
    (hθ : IsPassificationOutputController L Γ κ α g θbar x θ) :
    (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      limsup (fun t ↦ ‖x t‖) atTop ≤
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) +
          ε * σstar /
            (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) := by
  have hmin_pos : 0 < hH.isHermitian.minEigenvalue := hH.minEigenvalue_pos
  have hmax_pos : 0 < hH.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
  obtain ⟨hQ_lim, ⟨Bx, hBx⟩, _⟩ :=
    passification_ultimateBounded hH hHB hσstar hlyap hΓ hκ hα hΔf.le hcond hf hx hθ
  refine ⟨⟨Bx, hBx⟩, ?_⟩
  have hκ_mul : α * ‖θbar - θstar‖ ^ 2 / (2 * κ * σstar) < ε / 2 := by
    have hden1 : 0 < ε * σstar := mul_pos hε hσstar
    have hden2 : 0 < 2 * κ * σstar := by positivity
    rw [div_lt_iff₀ hden1] at hκ_lb
    rw [div_lt_iff₀ hden2]
    linarith
  have hQ_eps : limsup (fun t ↦ passificationGoalQ H (x t)) atTop ≤
      Δf ^ 2 * hH.isHermitian.maxEigenvalue / (2 * σstar ^ 2) + ε / 2 :=
    hQ_lim.trans (by linarith)
  have hx_sq_le : ∀ t, ‖x t‖ ^ 2 ≤
      (2 / hH.isHermitian.minEigenvalue) * passificationGoalQ H (x t) := by
    intro t
    have hray := minEigenvalue_mul_norm_sq_le_dotProduct hH (x t)
    rw [passificationGoalQ_def]
    rw [div_mul_eq_mul_div, le_div_iff₀' hmin_pos]
    linarith
  have hQ_ev_bdd : ∀ᶠ t in atTop,
      (2 / hH.isHermitian.minEigenvalue) * passificationGoalQ H (x t) ≤
        (2 / hH.isHermitian.minEigenvalue) * (2⁻¹ * hH.isHermitian.maxEigenvalue * Bx ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hup := dotProduct_mulVec_le_maxEigenvalue hH (x t)
    have hBx2 : ‖x t‖ ^ 2 ≤ Bx ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBx t ht) 2
    have hQt : passificationGoalQ H (x t) ≤ 2⁻¹ * hH.isHermitian.maxEigenvalue * Bx ^ 2 := by
      rw [passificationGoalQ_def]
      nlinarith [hH.isHermitian.minEigenvalue_le_maxEigenvalue]
    exact mul_le_mul_of_nonneg_left hQt (by positivity)
  have hsq_lim :
      (limsup (fun t ↦ ‖x t‖) atTop) ^ 2 ≤
        limsup (fun t ↦ (2 / hH.isHermitian.minEigenvalue) * passificationGoalQ H (x t)) atTop := by
    have h1 := sq_limsup_le_limsup_sq (u := fun t ↦ ‖x t‖)
      (Eventually.of_forall fun t ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hBx t ht)
    have h2 : limsup (fun t ↦ ‖x t‖ ^ 2) atTop ≤
        limsup (fun t ↦ (2 / hH.isHermitian.minEigenvalue) * passificationGoalQ H (x t)) atTop :=
      limsup_le_limsup_of_eventually_le (Eventually.of_forall hx_sq_le)
        (Eventually.of_forall fun t ↦ sq_nonneg _) hQ_ev_bdd
    exact h1.trans h2
  have hmul_lim :
      limsup (fun t ↦ (2 / hH.isHermitian.minEigenvalue) * passificationGoalQ H (x t)) atTop ≤
        (hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) ^ 2 +
          ε / hH.isHermitian.minEigenvalue := by
    have hconst_pos : 0 < 2 / hH.isHermitian.minEigenvalue := by positivity
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let C := 2 / hH.isHermitian.minEigenvalue
    have hC_pos : 0 < C := hconst_pos
    let B₀ := Δf ^ 2 * hH.isHermitian.maxEigenvalue / (2 * σstar ^ 2) + ε / 2
    have hB : ∃ M, ∀ᶠ t in atTop, passificationGoalQ H (x t) ≤ M :=
      ⟨2⁻¹ * hH.isHermitian.maxEigenvalue * Bx ^ 2,
        (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
          have hup := dotProduct_mulVec_le_maxEigenvalue hH (x t)
          have hBx2 : ‖x t‖ ^ 2 ≤ Bx ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBx t ht) 2
          rw [passificationGoalQ_def]
          nlinarith⟩
    have hQ_lt : limsup (fun t ↦ passificationGoalQ H (x t)) atTop < B₀ + δ / C :=
      lt_add_of_le_of_pos hQ_eps (div_pos hδ hC_pos)
    have hev_Q : ∀ᶠ t in atTop, passificationGoalQ H (x t) < B₀ + δ / C :=
      Filter.eventually_lt_of_limsup_lt hQ_lt hB
    have hev_scaled : ∀ᶠ t in atTop,
        C * passificationGoalQ H (x t) ≤
          (hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) ^ 2 +
            ε / hH.isHermitian.minEigenvalue + δ := by
      filter_upwards [hev_Q] with t ht
      have hmul := mul_le_mul_of_nonneg_left ht.le hC_pos.le
      have h_eq : C * (B₀ + δ / C) =
          (hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) ^ 2 +
            ε / hH.isHermitian.minEigenvalue + δ := by
        dsimp [C, B₀]
        field_simp [hmin_pos.ne', hσstar.ne']
      exact hmul.trans_eq h_eq
    have hlow : ∀ᶠ t in atTop, (0 : ℝ) ≤ C * passificationGoalQ H (x t) :=
      Eventually.of_forall fun t ↦ mul_nonneg hC_pos.le
        (mul_nonneg (by positivity) (hH.posSemidef.dotProduct_mulVec_nonneg (x t).ofLp))
    exact limsup_le_of_eventually_le hlow hev_scaled
  let p : ℝ := (hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) ^ 2
  let q : ℝ := ε / hH.isHermitian.minEigenvalue
  have hp : 0 < p := by positivity
  have hq : 0 ≤ q := by positivity
  have hΔx_sq : (limsup (fun t ↦ ‖x t‖) atTop) ^ 2 ≤ p + q := hsq_lim.trans hmul_lim
  have hΔx_le_sqrt : limsup (fun t ↦ ‖x t‖) atTop ≤ √(p + q) := Real.le_sqrt_of_sq_le hΔx_sq
  have hlin := sqrt_add_le_add_div hp hq
  have h_sqrt_p : √p =
      √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) := by
    dsimp [p]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h_q_term : q / (2 * √p) =
      ε * σstar / (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) := by
    rw [h_sqrt_p]
    dsimp [q]
    have hmul_sqrt :
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) *
          hH.isHermitian.minEigenvalue =
        √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue) := by
      rw [Real.sqrt_div hmax_pos.le, Real.sqrt_mul hmax_pos.le]
      field_simp [(Real.sqrt_pos.mpr hmin_pos).ne']
      rw [Real.sq_sqrt hmin_pos.le]
    calc (ε / hH.isHermitian.minEigenvalue) /
          (2 * (√(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar)))
        = (ε * σstar) /
            (2 * Δf * (√(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) *
              hH.isHermitian.minEigenvalue)) := by
          field_simp [hmin_pos.ne', hσstar.ne', hΔf.ne',
            (Real.sqrt_pos.mpr (div_pos hmax_pos hmin_pos)).ne']
      _ = ε * σstar /
            (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) := by
          rw [hmul_sqrt]
  exact (hΔx_le_sqrt.trans hlin).trans_eq (congrArg₂ (· + ·) h_sqrt_p h_q_term)

/-- Corollary matching the `ε`-term coefficient in (`error-bound`) with the repaired first term
`√(λ⁺ / λ⁻) (Δ_f / σ_*)`, together with boundedness of `x(t)` on `[0, ∞)`. -/
theorem passification_error_bound_printed_eps {n l : ℕ} [NeZero n] [NeZero l]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : EuclideanSpace ℝ (Fin n)} {L : Matrix (Fin n) (Fin l) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {θstar g θbar : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    {σstar : ℝ} (hσstar : 0 < σstar)
    (hlyap : ∀ v : EuclideanSpace ℝ (Fin n),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -σstar * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)))
    {Γ : Matrix (Fin l) (Fin l) ℝ} (hΓ : Γ.PosDef)
    {κ α Δf ε : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hΔf : 0 < Δf) (hε : 0 < ε)
    (hκ_lb : α * ‖θbar - θstar‖ ^ 2 / (ε * σstar) < κ)
    (hcond : σstar ≤ α * hΓ.isHermitian.minEigenvalue)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x u t, ‖f x u t‖ ≤ Δf)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hx : IsPassifiedPlantSol A B L f x θ)
    (hθ : IsPassificationOutputController L Γ κ α g θbar x θ) :
    (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      limsup (fun t ↦ ‖x t‖) atTop ≤
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / σstar) +
          ε * σstar /
            (Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) := by
  obtain ⟨hBx, h1⟩ :=
    passification_error_bound hH hHB hσstar hlyap hΓ hκ hα hΔf hε hκ_lb hcond hf hx hθ
  refine ⟨hBx, ?_⟩
  have h2 : 0 ≤ ε * σstar /
      (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) := by
    have := hH.minEigenvalue_pos
    have := this.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
    positivity
  have h3 : ε * σstar /
      (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) ≤
      ε * σstar / (Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue)) := by
    have hden : 0 < Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue) := by
      have := hH.minEigenvalue_pos
      have := this.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
      positivity
    rw [div_le_div_iff₀ (by linarith) hden]
    nlinarith [mul_pos hε hσstar]
  linarith

/-- Joint non-vacuity witness for Section 4 (`passification_ultimateBounded` and
`passification_error_bound`): an explicit anisotropic `2 × 2` passifiable system
(`A = diag(-2, -3)`, `B = e₀`, `L = I`, `H = I`, `g = e₀`, `θ_* = 0`, `σ_* = 2`, `Δ_f = 2`,
`Γ = I`, `α = 2`, `κ = 3`, `ε = 1`, `θ̄ = (3/2) e₀`) with stationary trajectory
`x(t) ≡ e₀, θ(t) ≡ 0`. -/
theorem passification_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -2 else if i = 1 ∧ j = 1 then -3 else 0
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ (2 : ℝ) • e₀
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ∃ (_ : H.PosDef) (hΓ : Γ.PosDef),
      H *ᵥ e₀.ofLp = L *ᵥ e₀.ofLp ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec e₀.ofLp
          (L *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp)) *ᵥ v.ofLp)) ≤
            -(2 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) ∧
      (2 : ℝ) ≤ (2 : ℝ) * hΓ.isHermitian.minEigenvalue ∧
      (2 : ℝ) * ‖(3 / 2 : ℝ) • e₀ - 0‖ ^ 2 / ((1 : ℝ) * 2) < 3 ∧
      (∀ y u t, ‖f y u t‖ ≤ 2) ∧
      IsPassifiedPlantSol A e₀ L f x θ ∧
      IsPassificationOutputController L Γ 3 2 e₀ ((3 / 2 : ℝ) • e₀) x θ := by
  intro A e₀ L H Γ f x θ
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v hv ↦ by
      simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> simp_all)
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)⟩
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  refine ⟨hI, hI, by simp [H, L], fun v ↦ ?_, ?_, ?_, fun _ _ _ ↦ ?_, ?_, ?_⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := rfl
    rw [h0, Matrix.mulVec_zero, Matrix.vecMulVec_zero, add_zero]
    dsimp [H, A]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  · rw [Matrix.IsHermitian.minEigenvalue_one]
    norm_num
  · rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  · rw [isPassifiedPlantSol_iff]
    intro t _
    have hzero : passificationPlantF A e₀ L (x t) (θ t) t +
        f (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t = 0 := by
      rw [passificationPlantF_def]
      dsimp [x, θ, f]
      rw [inner_zero_left, zero_smul, add_zero]
      ext i
      fin_cases i <;> simp [A, e₀, Matrix.mulVec, dotProduct]
    rw [hzero]
    exact hasDerivAt_const t _
  · rw [isPassificationOutputController_iff]
    intro t _
    have hzero : -Γ.toEuclideanLin
        ((3 * ⟪e₀, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ) • WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) +
          (2 : ℝ) • (θ t - (3 / 2 : ℝ) • e₀)) = 0 := by
      dsimp [x, θ]
      have hL : (WithLp.toLp 2 (Lᵀ *ᵥ e₀.ofLp) : EuclideanSpace ℝ (Fin 2)) = e₀ := by
        ext i; simp [L]
      rw [hL, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one, zero_sub, smul_neg,
        smul_smul, show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num, add_neg_cancel, map_zero, neg_zero]
    rw [hzero]
    exact hasDerivAt_const t _

end KYPBridgeAndAssumptions

end Papers.arxiv_2503_20378
