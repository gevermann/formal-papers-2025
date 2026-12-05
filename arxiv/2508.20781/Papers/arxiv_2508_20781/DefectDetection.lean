module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20781.OptimizationAndGrid

import Mathlib.Tactic.FinCases

/-!
# Detection of a Defect on Combinatorial Graphs

This module formalizes the general Section 4 (`bc.tex:695-703, 725-728`, `\eqref{defect}`)
forced scattering theory of Moysey Brio and Jean-Guy Caputo, "Numerical analysis of scattering
on combinatorial graphs" (`arXiv:2508.20781v1`). Concrete `g3` bound-state singularity and
numerical defect evaluations are formalized in `Papers.arxiv_2508_20781.DefectGridNumerics`.

## Main declarations

- `Papers.arxiv_2508_20781.ForcedSatisfiesCoupledSystem`,
  `Papers.arxiv_2508_20781.forcedScatteringBlockRhs`,
  `Papers.arxiv_2508_20781.forcedCoupledSystem_iff_scatSys`: forced graph-lead Helmholtz
  equations with interior source `F_k` and equivalence with the block scattering system.
- `Papers.arxiv_2508_20781.forcedScattering_energy_balance`,
  `Papers.arxiv_2508_20781.forcedScattering_energy_conservation_of_zero`,
  `Papers.arxiv_2508_20781.forcedScattering_energy_balance_div`: unconditional exact
  energy-balance identity `sin α(k) * (∑ ‖b‖^2 - ∑ ‖a‖^2) = Im(φᴴ F_k)` and corollaries.
- `Papers.arxiv_2508_20781.forcedScattering_superposition`: explicit linear superposition
  formula `b = S a - H⁻¹ Wᵀ F⁻¹ F_k` and `φ = F⁻¹ (W (a + b) - F_k)` away from resonances.
- `Papers.arxiv_2508_20781.defectSource`,
  `Papers.arxiv_2508_20781.forcedDefect_deviation_bound`: Gaussian point defect and
  exponential off-peak deviation bound.
- `Papers.arxiv_2508_20781.forcedScattering_iso_eq`,
  `Papers.arxiv_2508_20781.g3_forcedDefect_refl_symm`: graph isomorphism covariance and
  reflection symmetry (`1 ↔ 2`, `3 ↔ 5`, `6 ↔ 8`, i.e., paper `2 ↔ 3`, `4 ↔ 6`, `7 ↔ 9`) on `g3`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## Forced / Defect Scattering Linear System -/

/-- Forced coupled interior and lead-interface Helmholtz equations with interior source term
`F_k`. -/
def ForcedSatisfiesCoupledSystem {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a b : L → ℂ) (φ F_k : V → ℂ) : Prop :=
  (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ leadPsi0 a b = F_k ∧
    (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
      (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
      ((k : ℂ) ^ 2) • leadPsi0 a b = 0

/-- Definitional unfolding of `ForcedSatisfiesCoupledSystem`. -/
theorem forcedSatisfiesCoupledSystem_def {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a b : L → ℂ) (φ F_k : V → ℂ) :
    ForcedSatisfiesCoupledSystem G attach v k a b φ F_k =
      ((internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ leadPsi0 a b = F_k ∧
        (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
          (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
          ((k : ℂ) ^ 2) • leadPsi0 a b = 0) := by rfl

/-- Equivalence expanding `ForcedSatisfiesCoupledSystem`. -/
@[simp]
theorem forcedSatisfiesCoupledSystem_iff {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a b : L → ℂ) (φ F_k : V → ℂ) :
    ForcedSatisfiesCoupledSystem G attach v k a b φ F_k ↔
      (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ leadPsi0 a b = F_k ∧
        (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
          (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
          ((k : ℂ) ^ 2) • leadPsi0 a b = 0 := by rfl

/-- Setting `F_k = 0` in `ForcedSatisfiesCoupledSystem` recovers `SatisfiesCoupledSystem`. -/
theorem forcedSatisfiesCoupledSystem_zero {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a b : L → ℂ) (φ : V → ℂ) :
    ForcedSatisfiesCoupledSystem G attach v k a b φ 0 ↔
      SatisfiesCoupledSystem G attach v k a b φ := by
  rw [forcedSatisfiesCoupledSystem_iff, satisfiesCoupledSystem_iff]

/-- Right-hand side vector of the forced block scattering linear system with interior source
`F_k`. -/
noncomputable def forcedScatteringBlockRhs {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) (F_k : V → ℂ) : V ⊕ L → ℂ :=
  Sum.elim
    (-((leadMatrix attach).map Complex.ofReal *ᵥ a) + F_k)
    (Complex.exp (Complex.I * dispersionAlpha k) • a)

/-- Definitional unfolding of `forcedScatteringBlockRhs`. -/
theorem forcedScatteringBlockRhs_def {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) (F_k : V → ℂ) :
    forcedScatteringBlockRhs attach k a F_k =
      Sum.elim
        (-((leadMatrix attach).map Complex.ofReal *ᵥ a) + F_k)
        (Complex.exp (Complex.I * dispersionAlpha k) • a) := by rfl

/-- Interior component of `forcedScatteringBlockRhs`. -/
@[simp]
theorem forcedScatteringBlockRhs_inl {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) (F_k : V → ℂ) (i : V) :
    forcedScatteringBlockRhs attach k a F_k (Sum.inl i) =
      -(∑ l : L, if i = attach l then a l else 0) + F_k i := by
  simp [forcedScatteringBlockRhs_def]

/-- Lead component of `forcedScatteringBlockRhs`. -/
@[simp]
theorem forcedScatteringBlockRhs_inr {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) (F_k : V → ℂ) (l : L) :
    forcedScatteringBlockRhs attach k a F_k (Sum.inr l) =
      Complex.exp (Complex.I * dispersionAlpha k) * a l := by rfl

/-- Zero interior source `F_k = 0` recovers the homogeneous block right-hand side
`scatteringBlockRhs`. -/
@[simp]
theorem forcedScatteringBlockRhs_zero {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) :
    forcedScatteringBlockRhs attach k a 0 = scatteringBlockRhs attach k a := by
  rw [forcedScatteringBlockRhs_def, scatteringBlockRhs_def, add_zero]

private theorem sum_elim_eq_iff {V L α : Type*} (u₁ u₂ : V → α) (v₁ v₂ : L → α) :
    Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun l ↦ congrFun h (Sum.inr l)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Equivalence between the forced coupled Helmholtz system and the forced block matrix system
on the propagating band `k ∈ [0, 2]`. -/
theorem forcedCoupledSystem_iff_scatSys {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ) {k : ℝ}
    (hk : k ∈ Set.Icc 0 2) (a b : L → ℂ) (φ F_k : V → ℂ) :
    ForcedSatisfiesCoupledSystem G attach v k a b φ F_k ↔
      scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
        forcedScatteringBlockRhs attach k a F_k := by
  rw [forcedSatisfiesCoupledSystem_iff, scatteringBlockMatrix_mulVec,
    forcedScatteringBlockRhs_def, sum_elim_eq_iff]
  have hdisp : Complex.exp (Complex.I * dispersionAlpha k) +
      Complex.exp (-Complex.I * dispersionAlpha k) = 2 - (k : ℂ) ^ 2 :=
    cexp_dispersionAlpha_add_neg hk.1 hk.2
  refine and_congr ?_ ?_
  · rw [leadPsi0_def, Matrix.mulVec_add]
    constructor
    · intro h; rw [← h]; abel
    · intro h
      calc (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
            ((leadMatrix attach).map Complex.ofReal *ᵥ a +
              (leadMatrix attach).map Complex.ofReal *ᵥ b)
          = ((internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
              (leadMatrix attach).map Complex.ofReal *ᵥ b) +
            (leadMatrix attach).map Complex.ofReal *ᵥ a := by abel
        _ = F_k := by rw [h]; abel
  · have heq :
        (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
            (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
            ((k : ℂ) ^ 2) • leadPsi0 a b =
          ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ -
              Complex.exp (-Complex.I * dispersionAlpha k) • b) -
            Complex.exp (Complex.I * dispersionAlpha k) • a := by
      ext l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leadPsi0_apply,
        leadPsi1_apply]
      rw [eq_sub_of_add_eq hdisp]
      ring
    rw [heq, sub_eq_zero]

/-! ## Exact Forced Energy-Balance Identity -/

private theorem star_dotProduct {n : Type*} [Fintype n] (u w : n → ℂ) :
    star (u ⬝ᵥ w) = star w ⬝ᵥ star u := by
  simp [dotProduct, mul_comm]

private theorem star_dotProduct_self_eq_sum_norm_sq {n : Type*} [Fintype n] (u : n → ℂ) :
    star u ⬝ᵥ u = ((∑ l : n, ‖u l‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem isHermitian_internalHelmholtz_complex {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    ((internalHelmholtz G attach v k).map Complex.ofReal).IsHermitian := by
  have hF := interiorMatrix_isHermitian_complex G attach v k
  have hneg : internalHelmholtz G attach v k = -(interiorMatrix G attach v k) := by
    rw [interiorMatrix_def, neg_neg]
  rw [hneg, show (-(interiorMatrix G attach v k)).map Complex.ofReal =
    -((interiorMatrix G attach v k).map Complex.ofReal) by ext i j; simp]
  exact hF.neg

/-- Unconditional exact forced energy-balance identity: for any solution `(φ, b)` of the forced
block scattering linear system (without requiring invertibility of `interiorMatrix` or
`scatteringDenom`), `sin α(k) * (∑ l, ‖b l‖^2 - ∑ l, ‖a l‖^2) = Im(φᴴ F_k)`. -/
theorem forcedScattering_energy_balance {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    {a b : L → ℂ} {φ F_k : V → ℂ}
    (hSys : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
      forcedScatteringBlockRhs attach k a F_k) :
    Real.sin (dispersionAlpha k) * (∑ l : L, ‖b l‖ ^ 2 - ∑ l : L, ‖a l‖ ^ 2) =
      (star φ ⬝ᵥ F_k).im := by
  rw [scatteringBlockMatrix_mulVec, forcedScatteringBlockRhs_def, sum_elim_eq_iff] at hSys
  obtain ⟨h1, h2⟩ := hSys
  set H_C := (internalHelmholtz G attach v k).map Complex.ofReal
  set W_C := (leadMatrix attach).map Complex.ofReal
  set WT_C := (leadMatrix attach)ᵀ.map Complex.ofReal
  set c : ℂ := Complex.exp (Complex.I * dispersionAlpha k)
  set cInv : ℂ := Complex.exp (-Complex.I * dispersionAlpha k)
  have hFk : F_k = H_C *ᵥ φ + W_C *ᵥ (a + b) := by
    rw [Matrix.mulVec_add]; calc F_k = (H_C *ᵥ φ + W_C *ᵥ b) + W_C *ᵥ a := by rw [h1]; abel
      _ = _ := by abel
  have hHherm : H_C.IsHermitian := isHermitian_internalHelmholtz_complex G attach v k
  have himH : (star φ ⬝ᵥ (H_C *ᵥ φ)).im = 0 := by
    have hconj : (starRingEnd ℂ) (star φ ⬝ᵥ (H_C *ᵥ φ)) = star φ ⬝ᵥ (H_C *ᵥ φ) := by
      change star (star φ ⬝ᵥ (H_C *ᵥ φ)) = star φ ⬝ᵥ (H_C *ᵥ φ)
      rw [star_dotProduct, Matrix.star_mulVec, star_star, ← Matrix.dotProduct_mulVec, hHherm.eq]
    exact Complex.conj_eq_iff_im.mp hconj
  have hWTconj : WT_Cᴴ = W_C := by ext i l; simp [WT_C, W_C]
  have hWTphi : WT_C *ᵥ φ = c • a + cInv • b := by
    calc WT_C *ᵥ φ = (WT_C *ᵥ φ - cInv • b) + cInv • b := by abel
      _ = c • a + cInv • b := by rw [h2]
  have hstar_c : star c = cInv := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * dispersionAlpha k)) =
      Complex.exp (-Complex.I * dispersionAlpha k)
    rw [← Complex.exp_conj]; simp
  have hstar_cInv : star cInv = c := by rw [← hstar_c, star_star]
  have hWab : star φ ⬝ᵥ (W_C *ᵥ (a + b)) =
      cInv * (star a ⬝ᵥ a) + c * (star b ⬝ᵥ b) +
        (cInv * (star a ⬝ᵥ b) + c * (star b ⬝ᵥ a)) := by
    have h1' : star φ ⬝ᵥ (W_C *ᵥ (a + b)) = star (WT_C *ᵥ φ) ⬝ᵥ (a + b) := by
      rw [Matrix.star_mulVec, hWTconj, Matrix.dotProduct_mulVec]
    have hstar_vec : star (WT_C *ᵥ φ) = cInv • star a + c • star b := by
      rw [hWTphi, star_add, star_smul, star_smul, hstar_c, hstar_cInv]
    rw [h1', hstar_vec, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, smul_eq_mul]
    ring
  have hcross_im : (cInv * (star a ⬝ᵥ b) + c * (star b ⬝ᵥ a)).im = 0 := by
    set z : ℂ := cInv * (star a ⬝ᵥ b)
    have hz : star z = c * (star b ⬝ᵥ a) := by
      simp [z, star_mul, hstar_cInv, star_dotProduct, mul_comm]
    rw [← hz]; change (z + (starRingEnd ℂ) z).im = 0; simp
  have hc_im : c.im = Real.sin (dispersionAlpha k) := by
    rw [show c = Complex.exp ((dispersionAlpha k : ℂ) * Complex.I) by simp [c, mul_comm],
      Complex.exp_ofReal_mul_I_im]
  have hcInv_im : cInv.im = -Real.sin (dispersionAlpha k) := cexp_neg_dispersionAlpha_im k
  have hdot : star φ ⬝ᵥ F_k = star φ ⬝ᵥ (H_C *ᵥ φ) + star φ ⬝ᵥ (W_C *ᵥ (a + b)) := by
    rw [hFk, dotProduct_add]
  rw [hdot, Complex.add_im, himH, zero_add, hWab, Complex.add_im, hcross_im, add_zero,
    Complex.add_im, star_dotProduct_self_eq_sum_norm_sq a, star_dotProduct_self_eq_sum_norm_sq b]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    hcInv_im, hc_im]
  ring

/-- Exact forced energy-balance identity for solutions of `ForcedSatisfiesCoupledSystem` on the
propagating band `[0, 2]`. -/
theorem forcedCoupledSystem_energy_balance {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hk : k ∈ Set.Icc 0 2) {a b : L → ℂ} {φ F_k : V → ℂ}
    (hSys : ForcedSatisfiesCoupledSystem G attach v k a b φ F_k) :
    Real.sin (dispersionAlpha k) * (∑ l : L, ‖b l‖ ^ 2 - ∑ l : L, ‖a l‖ ^ 2) =
      (star φ ⬝ᵥ F_k).im := by
  classical
  exact forcedScattering_energy_balance
    ((forcedCoupledSystem_iff_scatSys G attach v hk a b φ F_k).mp hSys)

/-- Unforced energy conservation `∑ l, ‖b l‖^2 = ∑ l, ‖a l‖^2` in `(0, 2)` without assuming
`IsUnit interiorMatrix`. -/
theorem forcedScattering_energy_conservation_of_zero {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hk0 : 0 < k) (hk2 : k < 2) {a b : L → ℂ} {φ : V → ℂ}
    (hSys : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
      forcedScatteringBlockRhs attach k a 0) :
    ∑ l : L, ‖b l‖ ^ 2 = ∑ l : L, ‖a l‖ ^ 2 := by
  have hbal := forcedScattering_energy_balance hSys
  simp only [dotProduct_zero, Complex.zero_im, mul_eq_zero] at hbal
  rcases hbal with hsin | hdiff
  · exact (sin_dispersionAlpha_ne_zero hk0 hk2 hsin).elim
  · exact sub_eq_zero.mp hdiff

/-- Divided forced energy-balance identity on the open propagating band `(0, 2)`. -/
theorem forcedScattering_energy_balance_div {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hk0 : 0 < k) (hk2 : k < 2) {a b : L → ℂ} {φ F_k : V → ℂ}
    (hSys : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
      forcedScatteringBlockRhs attach k a F_k) :
    ∑ l : L, ‖b l‖ ^ 2 - ∑ l : L, ‖a l‖ ^ 2 =
      (star φ ⬝ᵥ F_k).im / Real.sin (dispersionAlpha k) :=
  eq_div_of_mul_eq (sin_dispersionAlpha_ne_zero hk0 hk2)
    ((mul_comm _ _).trans (forcedScattering_energy_balance hSys))

/-! ## Forced Superposition Formula -/

private theorem map_ofReal_mul_local {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Forced linear superposition formula in the non-resonant propagating band `(0, 2)` when
`interiorMatrix` is invertible: `(φ, b)` solves the forced block system iff
`b = S a - H⁻¹ Wᵀ F⁻¹ F_k` and `φ = F⁻¹ (W (a + b) - F_k)`. -/
theorem forcedScattering_superposition {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2)
    (a b : L → ℂ) (φ F_k : V → ℂ) :
    scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
        forcedScatteringBlockRhs attach k a F_k ↔
      b = scatteringMatrix G attach v k *ᵥ a -
          (scatteringDenom G attach v k)⁻¹ *ᵥ
            ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ
              ((interiorMatrix G attach v k)⁻¹.map Complex.ofReal *ᵥ F_k)) ∧
        φ = (interiorMatrix G attach v k)⁻¹.map Complex.ofReal *ᵥ
          ((leadMatrix attach).map Complex.ofReal *ᵥ (a + b) - F_k) := by
  set F := interiorMatrix G attach v k
  set F_C := F.map Complex.ofReal
  set Finv_C := F⁻¹.map Complex.ofReal
  set W_C := (leadMatrix attach).map Complex.ofReal
  set WT_C := (leadMatrix attach)ᵀ.map Complex.ofReal
  set H := scatteringDenom G attach v k
  set d_L : L → ℂ := WT_C *ᵥ (Finv_C *ᵥ F_k)
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFmul : F_C * Finv_C = 1 := by
    rw [← map_ofReal_mul_local, Matrix.mul_nonsing_inv F hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hFinv : Finv_C * F_C = 1 := by
    rw [← map_ofReal_mul_local, Matrix.nonsing_inv_mul F hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hInt : (internalHelmholtz G attach v k).map Complex.ofReal = -F_C := by
    have hneg : internalHelmholtz G attach v k = -F := by
      dsimp only [F]
      rw [interiorMatrix_def, neg_neg]
    rw [hneg, Matrix.map_neg _ Complex.ofReal_neg]
  have hH : IsUnit H := isUnit_scatteringDenom hF hk0 hk2
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHdet
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet
  rw [scatteringBlockMatrix_mulVec, forcedScatteringBlockRhs_def, sum_elim_eq_iff, hInt]
  have hRow1 : (-F_C) *ᵥ φ + W_C *ᵥ b = -(W_C *ᵥ a) + F_k ↔
      φ = Finv_C *ᵥ (W_C *ᵥ (a + b) - F_k) := by
    rw [Matrix.neg_mulVec]
    have hF_eq : -(F_C *ᵥ φ) + W_C *ᵥ b = -(W_C *ᵥ a) + F_k ↔
        F_C *ᵥ φ = W_C *ᵥ (a + b) - F_k := by
      rw [Matrix.mulVec_add]; constructor
      · intro h; calc F_C *ᵥ φ = -(-(F_C *ᵥ φ) + W_C *ᵥ b) + W_C *ᵥ b := by abel
          _ = -(-(W_C *ᵥ a) + F_k) + W_C *ᵥ b := by rw [h]
          _ = W_C *ᵥ a + W_C *ᵥ b - F_k := by abel
      · intro h; calc -(F_C *ᵥ φ) + W_C *ᵥ b = -(W_C *ᵥ a + W_C *ᵥ b - F_k) + W_C *ᵥ b := by rw [h]
          _ = -(W_C *ᵥ a) + F_k := by abel
    rw [hF_eq]; constructor
    · intro h; calc φ = (Finv_C * F_C) *ᵥ φ := by rw [hFinv, Matrix.one_mulVec]
        _ = Finv_C *ᵥ (F_C *ᵥ φ) := by rw [← Matrix.mulVec_mulVec]
        _ = Finv_C *ᵥ (W_C *ᵥ (a + b) - F_k) := by rw [h]
    · intro h
      calc F_C *ᵥ φ = (F_C * Finv_C) *ᵥ (W_C *ᵥ (a + b) - F_k) := by
            rw [h, Matrix.mulVec_mulVec]
        _ = W_C *ᵥ (a + b) - F_k := by rw [hFmul, Matrix.one_mulVec]
  have hR_eq : ∀ u : L → ℂ, WT_C *ᵥ (Finv_C *ᵥ (W_C *ᵥ u)) =
      couplingResolvent G attach v k *ᵥ u := fun u ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, couplingResolvent_def]
    congr 1; rw [← map_ofReal_mul_local, ← map_ofReal_mul_local]
  constructor
  · rintro ⟨h1, h2⟩
    have hφ : φ = Finv_C *ᵥ (W_C *ᵥ (a + b) - F_k) := hRow1.mp h1
    have hWT : WT_C *ᵥ φ = couplingResolvent G attach v k *ᵥ (a + b) - d_L := by
      rw [hφ, Matrix.mulVec_sub, Matrix.mulVec_sub, hR_eq (a + b)]
    rw [hWT, Matrix.mulVec_add] at h2
    have hHb : H *ᵥ b = -(Hᴴ *ᵥ a) - d_L := by
      dsimp only [H]
      rw [scatteringDenom_conjTranspose_eq, scatteringDenom_def, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec]
      calc Complex.exp (-Complex.I * dispersionAlpha k) • b - couplingResolvent G attach v k *ᵥ b
          = -(couplingResolvent G attach v k *ᵥ a + couplingResolvent G attach v k *ᵥ b - d_L -
              Complex.exp (-Complex.I * dispersionAlpha k) • b) +
              couplingResolvent G attach v k *ᵥ a - d_L := by abel
        _ = -(Complex.exp (Complex.I * dispersionAlpha k) • a) +
              couplingResolvent G attach v k *ᵥ a - d_L := by rw [h2]
        _ = -(Complex.exp (Complex.I * dispersionAlpha k) • a -
              couplingResolvent G attach v k *ᵥ a) - d_L := by abel
    have hb : b = scatteringMatrix G attach v k *ᵥ a - H⁻¹ *ᵥ d_L := by
      calc b = (H⁻¹ * H) *ᵥ b := by rw [hHinv, Matrix.one_mulVec]
        _ = H⁻¹ *ᵥ (H *ᵥ b) := by rw [← Matrix.mulVec_mulVec]
        _ = H⁻¹ *ᵥ (-(Hᴴ *ᵥ a) - d_L) := by rw [hHb]
        _ = (-H⁻¹ * Hᴴ) *ᵥ a - H⁻¹ *ᵥ d_L := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_neg, ← Matrix.neg_mulVec, Matrix.mulVec_mulVec]
        _ = scatteringMatrix G attach v k *ᵥ a - H⁻¹ *ᵥ d_L := by rw [scatteringMatrix_def]
    exact ⟨hb, hφ⟩
  · rintro ⟨hb, hφ⟩
    refine ⟨hRow1.mpr hφ, ?_⟩
    have hWT : WT_C *ᵥ φ = couplingResolvent G attach v k *ᵥ (a + b) - d_L := by
      rw [hφ, Matrix.mulVec_sub, Matrix.mulVec_sub, hR_eq (a + b)]
    have hHb : H *ᵥ b = -(Hᴴ *ᵥ a) - d_L := by
      calc H *ᵥ b = H *ᵥ (scatteringMatrix G attach v k *ᵥ a - H⁻¹ *ᵥ d_L) := by rw [hb]
        _ = (H * (-H⁻¹ * Hᴴ)) *ᵥ a - (H * H⁻¹) *ᵥ d_L := by
            rw [Matrix.mulVec_sub, scatteringMatrix_def, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec]
        _ = -((H * H⁻¹) * Hᴴ) *ᵥ a - (H * H⁻¹) *ᵥ d_L := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Hᴴ *ᵥ a) - d_L := by
            rw [hHmul, Matrix.one_mul, Matrix.one_mulVec, Matrix.neg_mulVec]
    dsimp only [H] at hHb
    rw [scatteringDenom_conjTranspose_eq, scatteringDenom_def, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec] at hHb
    rw [hWT, Matrix.mulVec_add]
    calc couplingResolvent G attach v k *ᵥ a + couplingResolvent G attach v k *ᵥ b - d_L -
          Complex.exp (-Complex.I * dispersionAlpha k) • b
        = couplingResolvent G attach v k *ᵥ a - d_L -
            (Complex.exp (-Complex.I * dispersionAlpha k) • b -
              couplingResolvent G attach v k *ᵥ b) := by abel
      _ = couplingResolvent G attach v k *ᵥ a - d_L -
            (-(Complex.exp (Complex.I * dispersionAlpha k) • a -
              couplingResolvent G attach v k *ᵥ a) - d_L) := by rw [hHb]
      _ = Complex.exp (Complex.I * dispersionAlpha k) • a := by abel

/-- Setting `F_k = 0` in `forcedScattering_superposition` recovers
`scatSys_iff_scatteringMatrix`. -/
theorem forcedScattering_superposition_zero {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2)
    (a b : L → ℂ) (φ : V → ℂ) :
    scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b = scatteringBlockRhs attach k a ↔
      b = scatteringMatrix G attach v k *ᵥ a ∧
        φ = (interiorMatrix G attach v k)⁻¹.map Complex.ofReal *ᵥ
          ((leadMatrix attach).map Complex.ofReal *ᵥ (a + b)) := by
  simpa using forcedScattering_superposition hF hk0 hk2 a b φ 0

/-- Unique solvability of the forced block scattering system when `interiorMatrix` is invertible
and `0 < k < 2`. -/
theorem forcedScattering_existsUnique {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2)
    (a : L → ℂ) (F_k : V → ℂ) :
    ∃! x : (V → ℂ) × (L → ℂ),
      scatteringBlockMatrix G attach v k *ᵥ Sum.elim x.1 x.2 =
        forcedScatteringBlockRhs attach k a F_k := by
  let b₀ := scatteringMatrix G attach v k *ᵥ a -
    (scatteringDenom G attach v k)⁻¹ *ᵥ
      ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ
        ((interiorMatrix G attach v k)⁻¹.map Complex.ofReal *ᵥ F_k))
  let φ₀ := (interiorMatrix G attach v k)⁻¹.map Complex.ofReal *ᵥ
    ((leadMatrix attach).map Complex.ofReal *ᵥ (a + b₀) - F_k)
  refine ⟨⟨φ₀, b₀⟩, (forcedScattering_superposition hF hk0 hk2 a b₀ φ₀ F_k).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨φ, b⟩ hx
  obtain ⟨hb, hφ⟩ := (forcedScattering_superposition hF hk0 hk2 a b φ F_k).mp hx
  have hb' : b = b₀ := hb
  subst hb'
  exact Prod.ext hφ rfl

/-! ## Gaussian Point Defect (`defectSource`) -/

/-- Gaussian point-defect source vector `F_k(i) = d * exp(-w_d * (k - k_d)^2)` supported at a
single graph vertex `i_d`. -/
noncomputable def defectSource {V : Type*} [DecidableEq V]
    (d w_d k_d : ℝ) (i_d : V) (k : ℝ) : V → ℂ :=
  Pi.single i_d ((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `defectSource`. -/
theorem defectSource_def {V : Type*} [DecidableEq V]
    (d w_d k_d : ℝ) (i_d : V) (k : ℝ) :
    defectSource d w_d k_d i_d k =
      Pi.single i_d ((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `defectSource`. -/
@[simp]
theorem defectSource_apply {V : Type*} [DecidableEq V]
    (d w_d k_d : ℝ) (i_d : V) (k : ℝ) (i : V) :
    defectSource d w_d k_d i_d k i =
      if i = i_d then ((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ) else 0 := by
  rw [defectSource_def, Pi.single_apply]

/-- Value of `defectSource` at the defect center frequency `k = k_d`. -/
@[simp]
theorem defectSource_at_center {V : Type*} [DecidableEq V]
    (d w_d k_d : ℝ) (i_d : V) :
    defectSource d w_d k_d i_d k_d = Pi.single i_d (d : ℂ) := by
  simp [defectSource_def]

/-- Equivariance of `defectSource` under any vertex bijection `σ : V₁ ≃ V₂`. -/
theorem defectSource_iso_comp {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (σ : V₁ ≃ V₂) (d w_d k_d : ℝ) (i_d : V₁) (k : ℝ) (i : V₁) :
    defectSource d w_d k_d (σ i_d) k (σ i) = defectSource d w_d k_d i_d k i := by
  simp [σ.injective.eq_iff]

/-- Strict off-peak attenuation of a Gaussian point defect when `w_d > 0`, `k ≠ k_d`, and
`d ≠ 0`. -/
theorem defectSource_offPeak_lt {V : Type*} [DecidableEq V]
    {d w_d k_d k : ℝ} (hw : 0 < w_d) (hk : k ≠ k_d) (hd : d ≠ 0) (i_d : V) :
    ‖defectSource d w_d k_d i_d k i_d‖ < |d| := by
  rw [defectSource_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hneg : -w_d * (k - k_d) ^ 2 < 0 := by
    have hsq : 0 < (k - k_d) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk)
    nlinarith
  exact mul_lt_of_lt_one_right (abs_pos.mpr hd) (Real.exp_lt_one_iff.mpr hneg)

/-- Exponential off-peak deviation bound for a Gaussian point defect on `(0, 2)`:
`‖b‖^2 - ‖a‖^2` satisfies `|∑ ‖b‖^2 - ∑ ‖a‖^2| ≤ ‖φ i_d‖ * |d| * exp(-w_d*(k-k_d)^2)/sin α(k)`. -/
theorem forcedDefect_deviation_bound {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hk0 : 0 < k) (hk2 : k < 2) (d w_d k_d : ℝ) (i_d : V)
    {a b : L → ℂ} {φ : V → ℂ}
    (hSys : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
      forcedScatteringBlockRhs attach k a (defectSource d w_d k_d i_d k)) :
    |∑ l : L, ‖b l‖ ^ 2 - ∑ l : L, ‖a l‖ ^ 2| ≤
      ‖φ i_d‖ * |d| * Real.exp (-w_d * (k - k_d) ^ 2) / Real.sin (dispersionAlpha k) := by
  have hbal := forcedScattering_energy_balance_div hk0 hk2 hSys
  have hsin : 0 < Real.sin (dispersionAlpha k) := sin_dispersionAlpha_pos hk0 hk2
  have hdot : star φ ⬝ᵥ defectSource d w_d k_d i_d k =
      star (φ i_d) * ((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ) := by
    rw [defectSource_def, dotProduct_single, Pi.star_apply]
  have him : |(star φ ⬝ᵥ defectSource d w_d k_d i_d k).im| ≤
      ‖φ i_d‖ * |d| * Real.exp (-w_d * (k - k_d) ^ 2) := by
    rw [hdot]
    calc |(star (φ i_d) * ((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ)).im|
        ≤ ‖star (φ i_d) * ((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ)‖ :=
          Complex.abs_im_le_norm _
      _ = ‖star (φ i_d)‖ * ‖((d * Real.exp (-w_d * (k - k_d) ^ 2) : ℝ) : ℂ)‖ := norm_mul _ _
      _ = ‖φ i_d‖ * |d * Real.exp (-w_d * (k - k_d) ^ 2)| := by
          rw [norm_star, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖φ i_d‖ * |d| * Real.exp (-w_d * (k - k_d) ^ 2) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  rw [hbal, abs_div, abs_of_pos hsin]
  exact div_le_div_of_nonneg_right him hsin.le

/-! ## Automorphism Covariance and `g3` Reflection Symmetry -/

private theorem perm_mul_transpose_self {α β R : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq β] [NonAssocSemiring R] (e : β ≃ α) :
    (e.toPEquiv.toMatrix : Matrix β α R) * (e.toPEquiv.toMatrix : Matrix β α R)ᵀ = 1 := by
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

private theorem perm_transpose_mul_self {α β R : Type*}
    [Fintype β] [DecidableEq α] [NonAssocSemiring R] (e : β ≃ α) :
    (e.toPEquiv.toMatrix : Matrix β α R)ᵀ * (e.toPEquiv.toMatrix : Matrix β α R) = 1 := by
  classical
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

private theorem perm_mulVec_of_comp {α β : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ β) {u₁ : α → ℂ} {u₂ : β → ℂ} (hu : ∀ i, u₂ (e i) = u₁ i) :
    (e.symm.toPEquiv.toMatrix : Matrix β α ℝ).map Complex.ofReal *ᵥ u₁ = u₂ := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · have h1 := hu (e.symm j)
    rw [e.apply_symm_apply] at h1
    simp [PEquiv.toMatrix_apply, h1]
  · intro i _ hi
    have h0 : e.symm.toPEquiv.toMatrix j i = (0 : ℝ) := by
      simp [PEquiv.toMatrix_apply, hi.symm]
    rw [h0]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem perm_mulVec_injective {α β : Type*} [Fintype α] [DecidableEq α] (e : α ≃ β) :
    Function.Injective
      (fun x : α → ℂ ↦ (e.symm.toPEquiv.toMatrix : Matrix β α ℝ).map Complex.ofReal *ᵥ x) := by
  classical
  intro x y hxy
  have hx := perm_mulVec_of_comp e (u₁ := x) (u₂ := fun j ↦ x (e.symm j)) fun i ↦ by simp
  have hy := perm_mulVec_of_comp e (u₁ := y) (u₂ := fun j ↦ y (e.symm j)) fun i ↦ by simp
  have hfn : (fun j ↦ x (e.symm j)) = (fun j ↦ y (e.symm j)) := hx.symm.trans (hxy.trans hy)
  exact funext fun i ↦ by simpa using congrFun hfn (e i)

/-- Equivalence of forced block scattering systems under compatible graph and lead isomorphisms
with transformed source term `F₂ ∘ σ = F₁`. -/
theorem forcedScattering_iso_iff {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁] [DecidableEq L₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ)
    {φ₁ : V₁ → ℂ} {φ₂ : V₂ → ℂ} (hPhi : ∀ i, φ₂ (σ i) = φ₁ i)
    {a₁ : L₁ → ℂ} {a₂ : L₂ → ℂ} (ha : ∀ l, a₂ (π l) = a₁ l)
    {b₁ : L₁ → ℂ} {b₂ : L₂ → ℂ} (hb : ∀ l, b₂ (π l) = b₁ l)
    {F₁ : V₁ → ℂ} {F₂ : V₂ → ℂ} (hF : ∀ i, F₂ (σ i) = F₁ i) :
    scatteringBlockMatrix G₂ attach₂ v k *ᵥ Sum.elim φ₂ b₂ =
        forcedScatteringBlockRhs attach₂ k a₂ F₂ ↔
      scatteringBlockMatrix G₁ attach₁ v k *ᵥ Sum.elim φ₁ b₁ =
        forcedScatteringBlockRhs attach₁ k a₁ F₁ := by
  have hAttach' : ∀ l, attach₂ (π l) = σ.toEquiv (attach₁ l) := hAttach
  set P : Matrix V₂ V₁ ℝ := σ.toEquiv.symm.toPEquiv.toMatrix
  set Q : Matrix L₂ L₁ ℝ := π.symm.toPEquiv.toMatrix
  set P_C : Matrix V₂ V₁ ℂ := P.map Complex.ofReal
  set Q_C : Matrix L₂ L₁ ℂ := Q.map Complex.ofReal
  have hH : P_C * (internalHelmholtz G₁ attach₁ v k).map Complex.ofReal * P_Cᵀ =
      (internalHelmholtz G₂ attach₂ v k).map Complex.ofReal := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul_local, ← map_ofReal_mul_local,
      internalHelmholtz_iso_conj σ π hAttach]
  have hW : P_C * (leadMatrix attach₁).map Complex.ofReal * Q_Cᵀ =
      (leadMatrix attach₂).map Complex.ofReal := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul_local, ← map_ofReal_mul_local,
      leadMatrix_iso_conj hAttach']
  have hWT : Q_C * (leadMatrix attach₁)ᵀ.map Complex.ofReal * P_Cᵀ =
      (leadMatrix attach₂)ᵀ.map Complex.ofReal := by
    have ht := congrArg Matrix.transpose (leadMatrix_iso_conj hAttach')
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc] at ht
    rw [← Matrix.transpose_map, ← map_ofReal_mul_local, ← map_ofReal_mul_local, ht]
  have hPT_P : P_Cᵀ * P_C = 1 := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul_local, perm_transpose_mul_self σ.toEquiv.symm,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hQT_Q : Q_Cᵀ * Q_C = 1 := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul_local, perm_transpose_mul_self π.symm,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hPhiP : φ₂ = P_C *ᵥ φ₁ :=
    (perm_mulVec_of_comp σ.toEquiv (by simpa [RelIso.coe_fn_toEquiv] using hPhi)).symm
  have haQ : a₂ = Q_C *ᵥ a₁ := (perm_mulVec_of_comp π ha).symm
  have hbQ : b₂ = Q_C *ᵥ b₁ := (perm_mulVec_of_comp π hb).symm
  have hFP : F₂ = P_C *ᵥ F₁ :=
    (perm_mulVec_of_comp σ.toEquiv (by simpa [RelIso.coe_fn_toEquiv] using hF)).symm
  have hL1 :
      (internalHelmholtz G₂ attach₂ v k).map Complex.ofReal *ᵥ φ₂ +
          (leadMatrix attach₂).map Complex.ofReal *ᵥ b₂ =
        P_C *ᵥ ((internalHelmholtz G₁ attach₁ v k).map Complex.ofReal *ᵥ φ₁ +
          (leadMatrix attach₁).map Complex.ofReal *ᵥ b₁) := by
    rw [hPhiP, hbQ, ← hH, ← hW, Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hPT_P, hQT_Q, Matrix.mul_one, Matrix.mul_one]
  have hR1 :
      -((leadMatrix attach₂).map Complex.ofReal *ᵥ a₂) + F₂ =
        P_C *ᵥ (-((leadMatrix attach₁).map Complex.ofReal *ᵥ a₁) + F₁) := by
    rw [haQ, hFP, ← hW, Matrix.mulVec_add, Matrix.mulVec_neg]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rw [hQT_Q, Matrix.mul_one]
  have hL2 :
      (leadMatrix attach₂)ᵀ.map Complex.ofReal *ᵥ φ₂ -
          Complex.exp (-Complex.I * dispersionAlpha k) • b₂ =
        Q_C *ᵥ ((leadMatrix attach₁)ᵀ.map Complex.ofReal *ᵥ φ₁ -
          Complex.exp (-Complex.I * dispersionAlpha k) • b₁) := by
    rw [hPhiP, hbQ, ← hWT, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rw [hPT_P, Matrix.mul_one]
  have hR2 :
      Complex.exp (Complex.I * dispersionAlpha k) • a₂ =
        Q_C *ᵥ (Complex.exp (Complex.I * dispersionAlpha k) • a₁) := by
    rw [haQ, Matrix.mulVec_smul]
  rw [scatteringBlockMatrix_mulVec, scatteringBlockMatrix_mulVec,
    forcedScatteringBlockRhs_def, forcedScatteringBlockRhs_def,
    sum_elim_eq_iff, sum_elim_eq_iff, hL1, hR1, hL2, hR2]
  exact and_congr (perm_mulVec_injective σ.toEquiv).eq_iff (perm_mulVec_injective π).eq_iff

/-- Forced scattering solution invariance under compatible graph and lead isomorphisms in the
non-resonant propagating band `(0, 2)`: when `a₂ ∘ π = a₁` and `F₂ ∘ σ = F₁`, the unique
solutions satisfy `b₂ ∘ π = b₁` and `φ₂ ∘ σ = φ₁`. -/
theorem forcedScattering_iso_eq {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁] [DecidableEq L₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) {v k : ℝ}
    (hF₁ : IsUnit (interiorMatrix G₁ attach₁ v k)) (hk0 : 0 < k) (hk2 : k < 2)
    {a₁ : L₁ → ℂ} {a₂ : L₂ → ℂ} (ha : ∀ l, a₂ (π l) = a₁ l)
    {F₁ : V₁ → ℂ} {F₂ : V₂ → ℂ} (hFsrc : ∀ i, F₂ (σ i) = F₁ i)
    {φ₁ : V₁ → ℂ} {b₁ : L₁ → ℂ} {φ₂ : V₂ → ℂ} {b₂ : L₂ → ℂ}
    (hSys₁ : scatteringBlockMatrix G₁ attach₁ v k *ᵥ Sum.elim φ₁ b₁ =
      forcedScatteringBlockRhs attach₁ k a₁ F₁)
    (hSys₂ : scatteringBlockMatrix G₂ attach₂ v k *ᵥ Sum.elim φ₂ b₂ =
      forcedScatteringBlockRhs attach₂ k a₂ F₂) :
    (∀ l, b₂ (π l) = b₁ l) ∧ (∀ i, φ₂ (σ i) = φ₁ i) := by
  let φ' : V₂ → ℂ := fun j ↦ φ₁ (σ.symm j)
  let b' : L₂ → ℂ := fun l ↦ b₁ (π.symm l)
  have hPhi' : ∀ i, φ' (σ i) = φ₁ i := fun i ↦ by simp [φ']
  have hb' : ∀ l, b' (π l) = b₁ l := fun l ↦ by simp [b']
  have hSys' : scatteringBlockMatrix G₂ attach₂ v k *ᵥ Sum.elim φ' b' =
      forcedScatteringBlockRhs attach₂ k a₂ F₂ :=
    (forcedScattering_iso_iff σ π hAttach v k hPhi' ha hb' hFsrc).mpr hSys₁
  have hF₂ : IsUnit (interiorMatrix G₂ attach₂ v k) := by
    set F₁' := interiorMatrix G₁ attach₁ v k
    set P : Matrix V₂ V₁ ℝ := σ.toEquiv.symm.toPEquiv.toMatrix
    have hF₁mul : F₁' * F₁'⁻¹ = 1 :=
      Matrix.mul_nonsing_inv F₁' ((Matrix.isUnit_iff_isUnit_det F₁').mp hF₁)
    have hrinv : interiorMatrix G₂ attach₂ v k * (P * F₁'⁻¹ * Pᵀ) = 1 := by
      rw [← interiorMatrix_iso_conj σ π hAttach v k]
      calc (P * F₁' * Pᵀ) * (P * F₁'⁻¹ * Pᵀ)
          = P * F₁' * (Pᵀ * P) * F₁'⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * (F₁' * F₁'⁻¹) * Pᵀ := by
            rw [perm_transpose_mul_self σ.toEquiv.symm, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = P * Pᵀ := by rw [hF₁mul, Matrix.mul_one]
        _ = 1 := perm_mul_transpose_self σ.toEquiv.symm
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hrinv)
  have hsol₂ := (forcedScattering_superposition hF₂ hk0 hk2 a₂ b₂ φ₂ F₂).mp hSys₂
  have hsol' := (forcedScattering_superposition hF₂ hk0 hk2 a₂ b' φ' F₂).mp hSys'
  have hbeq : b₂ = b' := hsol₂.1.trans hsol'.1.symm
  have hphieq : φ₂ = φ' := by rw [hsol₂.2, hsol'.2, hbeq]
  exact ⟨fun l ↦ hbeq ▸ hb' l, fun i ↦ hphieq ▸ hPhi' i⟩

/-- Point-defect reflection invariance on `g3`: placing the defect at `i_d` or `g3Refl i_d` yields
identical outgoing scattering amplitudes `b` for the same incident wave `a`. -/
theorem g3_forcedDefect_refl {v k : ℝ}
    (hF : IsUnit (interiorMatrix g3Graph (g3Attach 7) v k)) (hk0 : 0 < k) (hk2 : k < 2)
    (a : Fin 2 → ℂ) (d w_d k_d : ℝ) (i_d : Fin 9)
    {φ₁ φ₂ : Fin 9 → ℂ} {b₁ b₂ : Fin 2 → ℂ}
    (hSys₁ : scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₁ b₁ =
      forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d i_d k))
    (hSys₂ : scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₂ b₂ =
      forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d (g3Refl i_d) k)) :
    b₁ = b₂ ∧ ∀ i, φ₂ (g3Refl i) = φ₁ i := by
  have hAttach : ∀ l : Fin 2, g3Attach 7 (Equiv.refl (Fin 2) l) = g3Refl (g3Attach 7 l) := by
    intro l; fin_cases l <;> simp
  have hFsrc : ∀ i : Fin 9,
      defectSource d w_d k_d (g3Refl i_d) k (g3Refl i) = defectSource d w_d k_d i_d k i :=
    fun i ↦ defectSource_iso_comp g3Refl.toEquiv d w_d k_d i_d k i
  obtain ⟨hb, hφ⟩ := forcedScattering_iso_eq g3Refl (Equiv.refl (Fin 2)) hAttach hF hk0 hk2
    (fun _ ↦ rfl) hFsrc hSys₁ hSys₂
  exact ⟨funext fun l ↦ (hb l).symm, hφ⟩

/-- Exact `g3` reflection symmetry for mirrored point-defect locations `(1, 2)` (paper `2 ↔ 3`),
`(3, 5)` (`4 ↔ 6`), and `(6, 8)` (`7 ↔ 9`): mirrored defects produce identical outgoing scattering
amplitudes `b`. -/
theorem g3_forcedDefect_refl_symm {v k : ℝ}
    (hF : IsUnit (interiorMatrix g3Graph (g3Attach 7) v k)) (hk0 : 0 < k) (hk2 : k < 2)
    (a : Fin 2 → ℂ) (d w_d k_d : ℝ) :
    (∀ {φ₁ φ₂ : Fin 9 → ℂ} {b₁ b₂ : Fin 2 → ℂ},
      scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₁ b₁ =
        forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d 1 k) →
      scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₂ b₂ =
        forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d 2 k) →
      b₁ = b₂) ∧
    (∀ {φ₁ φ₂ : Fin 9 → ℂ} {b₁ b₂ : Fin 2 → ℂ},
      scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₁ b₁ =
        forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d 3 k) →
      scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₂ b₂ =
        forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d 5 k) →
      b₁ = b₂) ∧
    (∀ {φ₁ φ₂ : Fin 9 → ℂ} {b₁ b₂ : Fin 2 → ℂ},
      scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₁ b₁ =
        forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d 6 k) →
      scatteringBlockMatrix g3Graph (g3Attach 7) v k *ᵥ Sum.elim φ₂ b₂ =
        forcedScatteringBlockRhs (g3Attach 7) k a (defectSource d w_d k_d 8 k) →
      b₁ = b₂) := by
  refine ⟨fun ha hb ↦ ?_, fun ha hb ↦ ?_, fun ha hb ↦ ?_⟩
  · exact (g3_forcedDefect_refl hF hk0 hk2 a d w_d k_d 1 ha ((by simp : g3Refl 1 = 2) ▸ hb)).1
  · exact (g3_forcedDefect_refl hF hk0 hk2 a d w_d k_d 3 ha ((by simp : g3Refl 3 = 5) ▸ hb)).1
  · exact (g3_forcedDefect_refl hF hk0 hk2 a d w_d k_d 6 ha ((by simp : g3Refl 6 = 8) ▸ hb)).1

end Papers.arxiv_2508_20781
