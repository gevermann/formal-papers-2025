module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mou Cai, Josef Dick, Takashi Goda, "A
   lattice algorithm with multiple shifts for function approximation in Korobov spaces",
   arXiv:2511.09071, https://arxiv.org/abs/2511.09071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09071.Defs
public import Papers.arxiv_2511_09071.HyperbolicCross
public import Papers.arxiv_2511_09071.LatticeFibers
public import Papers.arxiv_2511_09071.ShiftConditioning

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Finite-`N` Approximation Error Bounds and CBC Instantiation

This module bridges the definitions and building blocks from `Defs`, `HyperbolicCross`,
`LatticeFibers`, and `ShiftConditioning` to establish:

1. **Algorithm evaluation formulas** (`eq_alg_det`, `eq_alg_rand`): finite-sum expansions of
   `approxAlgRand` over `hypCross` and `approxAlgDet` over residue fibers.
2. **Concrete CBC bounds for `cbcGenVec`**: DKP22 Theorem 3.7 (`korobovP_cbcGenVec_rpow_le`,
   `korobovP_cbcGenVec_le`), strict figure-of-merit bound `chosenRadius_lt_meritRho_cbcGenVec`
   (`cbc_rho`), and the CBC branch of Lemma 4 (`cbcGenVec_fiberLength_le`).
3. **Finite-`N` deterministic `L_∞` error bound** (`wce_split`, `eq:truncation_error`,
   `wce_est_main`, `worstCaseLInfError_le`): under `GoodShifts`,
   `e_∞^{wor} ≤ (1 + R^2) √(∑_{k ∉ A} r(k)^{-2})`.
4. **Finite-`N` randomized `L_2` error bound** (`integral_norm_toL2_sub_approxAlgRand_sq_le`,
   `randCaseL2Error_le`): under `GoodShifts`, `e_2^{ran} ≤ √(1 + R^3) / M`.

## Source correspondence

* `Lat_Approx2.tex`:
  * Section 3.1–3.2:
    `evalFun_approxAlgDet_eq_sum_fibers`, `evalFun_approxAlgRand_eq_sum_hypCross`.
  * Section 3.5–3.6: `korobovP_cbcGenVec_le`, `chosenRadius_lt_meritRho_cbcGenVec`,
    `cbcGenVec_fiberLength_le`.
  * Section 4.1 (`\label{wce_split}`–`\label{wce_est_main}`):
    `truncation_l1_error_le`, `aliasing_l1_error_le`, `norm_evalFun_sub_approxAlgDet_le`,
    `worstCaseLInfError_le`.
  * Section 4.2 (L1219–1289): `integral_norm_toL2_sub_approxAlgRand_sq_le`, `randCaseL2Error_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator
open Finset MeasureTheory UnitAddTorus

namespace Papers.arxiv_2511_09071

/-- Cauchy–Schwarz inequality for nonnegative square-summable `tsum`s over any index type. -/
private theorem tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    (∑' i : ι, a i * b i) ≤ Real.sqrt (∑' i : ι, a i ^ 2) * Real.sqrt (∑' i : ι, b i ^ 2) := by
  set A := Real.sqrt (∑' i : ι, a i ^ 2)
  set B := Real.sqrt (∑' i : ι, b i ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · have hsum0 : ∑' i : ι, a i ^ 2 = 0 :=
      (Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hAz.symm
    have ha_zero : ∀ i, a i = 0 := fun i ↦ by
      have hle : a i ^ 2 ≤ 0 := hsum0 ▸ ha.le_tsum i fun _ _ ↦ sq_nonneg _
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [ha_zero, ← hAz]
  · rcases eq_or_lt_of_le hB0 with hBz | hBpos
    · have hsum0 : ∑' i : ι, b i ^ 2 = 0 :=
        (Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hBz.symm
      have hb_zero : ∀ i, b i = 0 := fun i ↦ by
        have hle : b i ^ 2 ≤ 0 := hsum0 ▸ hb.le_tsum i fun _ _ ↦ sq_nonneg _
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [hb_zero, ← hBz]
    · have hpw : ∀ i, a i * b i ≤ (B / (2 * A)) * a i ^ 2 + (A / (2 * B)) * b i ^ 2 := fun i ↦ by
        have hsq : 0 ≤ (B * a i - A * b i) ^ 2 := sq_nonneg _
        have hmul : 2 * A * B * (a i * b i) ≤ B ^ 2 * a i ^ 2 + A ^ 2 * b i ^ 2 := by nlinarith
        have hpos : 0 < 2 * A * B := by positivity
        have hdiv := div_le_div_of_nonneg_right hmul hpos.le
        have hL : 2 * A * B * (a i * b i) / (2 * A * B) = a i * b i := by
          field_simp [hApos.ne', hBpos.ne']
        have hR : (B ^ 2 * a i ^ 2 + A ^ 2 * b i ^ 2) / (2 * A * B) =
            (B / (2 * A)) * a i ^ 2 + (A / (2 * B)) * b i ^ 2 := by
          field_simp [hApos.ne', hBpos.ne']
        rwa [hL, hR] at hdiv
      have hsumm_rhs : Summable fun i ↦ (B / (2 * A)) * a i ^ 2 + (A / (2 * B)) * b i ^ 2 :=
        (ha.mul_left _).add (hb.mul_left _)
      have hsumm_ab : Summable fun i ↦ a i * b i :=
        hsumm_rhs.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) hpw
      have hle := hsumm_ab.tsum_le_tsum hpw hsumm_rhs
      rw [Summable.tsum_add (ha.mul_left _) (hb.mul_left _), tsum_mul_left, tsum_mul_left] at hle
      have hAsq : ∑' i : ι, a i ^ 2 = A ^ 2 := (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm
      have hBsq : ∑' i : ι, b i ^ 2 = B ^ 2 := (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm
      rw [hAsq, hBsq] at hle
      refine hle.trans_eq ?_
      field_simp [hApos.ne', hBpos.ne']
      ring

/-! ### 1. Algorithm Evaluation Identities -/

/-- Randomized algorithm Fourier sum (`eq_alg_rand`, L537). -/
theorem evalFun_approxAlgRand_eq_sum_hypCross {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    WeightedFourierSpace.evalFun (approxAlgRand d α γ N g M hR y Δ f) x =
      ∑ k ∈ hypCross d α γ M,
        recoveredCoeff α γ N g M hR y Δ f k * UnitAddTorus.mFourier k x := by
  rw [WeightedFourierSpace.evalFun_apply, tsum_eq_sum (s := hypCross d α γ M)]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_approxAlgRand]
  · intro k hk
    rw [coeff_approxAlgRand, recoveredCoeff_of_notMem hR y Δ f hk, zero_mul]

/-- Deterministic algorithm fiber-partitioned Fourier sum (`eq_alg_det`, L499). -/
theorem evalFun_approxAlgDet_eq_sum_fibers {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (f : KorobovSpace d α γ)
    (x : UnitAddTorus (Fin d)) :
    WeightedFourierSpace.evalFun (approxAlgDet d α γ N g M hR y f) x =
      ∑ r ∈ fiberResidues d α γ N g M, ∑ k ∈ residueFiber d α γ N g M r,
        recoveredCoeff α γ N g M hR y 0 f k * UnitAddTorus.mFourier k x := by
  rw [approxAlgDet_def, evalFun_approxAlgRand_eq_sum_hypCross,
    ← biUnion_residueFiber d α γ N g M, Finset.sum_biUnion]
  intro r₁ _ r₂ _ hne
  exact pairwiseDisjoint_residueFiber d α γ N g M (Set.mem_univ r₁) (Set.mem_univ r₂) hne

/-! ### 2. Concrete CBC Bounds on `cbcGenVec` -/

/-- DKP22 Theorem 3.7 (`sec_g_construction`, L814) instantiated on `cbcGenVec` (Algorithm 2). -/
theorem korobovP_cbcGenVec_rpow_le {d N : ℕ} {α lam' : ℝ} {γ : Fin d → ℝ}
    (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    (hlam' : lam' ∈ Set.Ioc (1 / (2 * α)) 1) :
    (korobovP d α γ N (cbcGenVec d N hNp.two_le α γ)) ^ lam' ≤
      ((N : ℝ) - 1)⁻¹ * (targetProd d α γ (2 * lam') - 1) := by
  let γExt : ℕ → ℝ := fun i ↦ if h : i < d then γ ⟨i, h⟩ else 1
  have hγExt : ∀ i, 0 < γExt i := fun i ↦ by
    dsimp [γExt]; split_ifs with h
    · exact hγ ⟨i, h⟩
    · exact zero_lt_one
  have hfin : (fun j : Fin d ↦ γExt j.1) = γ := by ext j; simp [γExt, j.2]
  have h := korobovP_rpow_le_of_step_min (d := d) hNp hα hγExt hlam'
    (cbcPrefix N hNp.two_le α γExt)
    (fun _ ↦ cbcPrefix_mem_Ico N hNp.two_le α γExt 1 0)
    (fun m hm _ z hz ↦ cbcPrefix_succ_le N hNp.two_le α γExt hm hz)
  rw [hfin] at h
  rwa [cbcGenVec_def]

/-- DKP22 Theorem 3.7 (`L817`) instantiated on `cbcGenVec` for `λ ∈ (1/α, 2]`. -/
theorem korobovP_cbcGenVec_le {d N : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    (hlam : lam ∈ Set.Ioc (1 / α) 2) :
    korobovP d α γ N (cbcGenVec d N hNp.two_le α γ) ≤
      ((2 / (N : ℝ)) * targetProd d α γ lam) ^ (2 / lam) := by
  let γExt : ℕ → ℝ := fun i ↦ if h : i < d then γ ⟨i, h⟩ else 1
  have hγExt : ∀ i, 0 < γExt i := fun i ↦ by
    dsimp [γExt]; split_ifs with h
    · exact hγ ⟨i, h⟩
    · exact zero_lt_one
  have hfin : (fun j : Fin d ↦ γExt j.1) = γ := by ext j; simp [γExt, j.2]
  have h := korobovP_le_of_step_min (d := d) hNp hα hγExt hlam
    (cbcPrefix N hNp.two_le α γExt)
    (fun _ ↦ cbcPrefix_mem_Ico N hNp.two_le α γExt 1 0)
    (fun m hm _ z hz ↦ cbcPrefix_succ_le N hNp.two_le α γExt hm hz)
  rw [hfin] at h
  rwa [cbcGenVec_def]

/-- Strict CBC figure-of-merit bound (`cbc_rho`, L820) for `cbcGenVec`. -/
theorem chosenRadius_lt_meritRho_cbcGenVec {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) :
    chosenRadius d α γ ((N : ℝ) / 2) <
      meritRho d α γ N (cbcGenVec d N hNp.two_le α γ) := by
  let γExt : ℕ → ℝ := fun i ↦ if h : i < d then γ ⟨i, h⟩ else 1
  have hγExt : ∀ i, 0 < γExt i := fun i ↦ by
    dsimp [γExt]; split_ifs with h
    · exact hγ ⟨i, h⟩
    · exact zero_lt_one
  have hfin : (fun j : Fin d ↦ γExt j.1) = γ := by ext j; simp [γExt, j.2]
  have hN2pos : (0 : ℝ) < (N : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hNp.pos) zero_lt_two
  obtain ⟨lam, hlam, hEq⟩ := exists_mem_Ioc_chosenRadius_eq hd hα hγ hN2pos
  rw [hEq, cbcGenVec_def]
  have h := optObjective_lt_meritRho_of_step_min hd hNp hα hγExt hlam
    (cbcPrefix N hNp.two_le α γExt)
    (fun _ ↦ cbcPrefix_mem_Ico N hNp.two_le α γExt 1 0)
    (fun m hm _ z hz ↦ cbcPrefix_succ_le N hNp.two_le α γExt hm hz)
  rwa [hfin] at h

/-- Lemma 4 (`lem_g_exist`, CBC branch, L837–841 & L920–935) instantiated on `cbcGenVec`:
at `M = chosenRadius d α γ (N / 2)`, `|A| ≤ N / 2`, `M < ρ(g)`, the fiber bound holds, and
`m < 1 + log₂ N`. -/
theorem cbcGenVec_fiberLength_le {d N m : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hNp : Nat.Prime N) (hα : 1 / 2 < α)
    (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hm_lo : (2 : ℝ) ^ (m - 1 : ℤ) < (chosenRadius d α γ ((N : ℝ) / 2)) ^ (1 / α))
    (hm_hi : (chosenRadius d α γ ((N : ℝ) / 2)) ^ (1 / α) ≤ (2 : ℝ) ^ m) :
    let M := chosenRadius d α γ ((N : ℝ) / 2)
    let g := cbcGenVec d N hNp.two_le α γ
    ((hypCross d α γ M).card : ℝ) ≤ (N : ℝ) / 2 ∧
      M < meritRho d α γ N g ∧
      maxFiberLength d α γ N g M ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) ∧
      (m : ℝ) < 1 + Real.logb 2 (N : ℝ) := by
  intro M g
  have hα0 : 0 < α := by linarith
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  have hN2pos : (0 : ℝ) < (N : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hNp.pos) zero_lt_two
  have hMpos : 0 < M := chosenRadius_pos hα (fun j ↦ (hγp j).le) hN2pos
  have hcard : ((hypCross d α γ M).card : ℝ) ≤ (N : ℝ) / 2 :=
    card_hypCross_le_of_chosenRadius hd hα hγp hN2pos.le
  have hrho : M < meritRho d α γ N g := chosenRadius_lt_meritRho_cbcGenVec hd hNp hα hγp
  have hfib : maxFiberLength d α γ N g M ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) :=
    maxFiberLength_le_of_le_meritRho hα0 hγ hMpos.le hm_hi hrho.le
  have hMN : M ≤ (N : ℝ) ^ α :=
    chosenRadius_le_rpow_of_le hα0 hγp hN2pos.le (by linarith) (by exact_mod_cast hNp.pos)
  have hm_lt : (m : ℝ) < 1 + Real.logb 2 (N : ℝ) :=
    (m_lt_one_add_logb_two hNp.pos hα0 hMpos.le hMN hm_lo).2
  exact ⟨hcard, hrho, hfib, hm_lt⟩

/-! ### 3. Fiber Error Vector Representation and Norm Bound -/

/-- Phase vector `a_k = (e^{2πi k · y_m^{(s)}})_{m < v, s < S}` on a fiber `Γ` of size `v ≤ R`. -/
def fiberPhaseVec {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (k : Fin d → ℤ) : Fin Γ.card × Fin S → ℂ :=
  fun ms ↦ UnitAddTorus.mFourier k (y (Fin.castLE hR ms.1) ms.2)

/-- Error response vector `e_Γ(k) = (B^H B)⁻¹ B^H a_k` appearing in Sections 4.1–4.2. -/
def fiberErrorVec {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (k : Fin d → ℤ) : Fin Γ.card → ℂ :=
  (fiberGram Γ hR y)⁻¹ *ᵥ ((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k)

/-- Entrywise bound `‖(B^H a_k)_i‖ ≤ v S` and Euclidean norm bound `‖e_Γ(k)‖₂ ≤ v^{3/2}`
from Sections 4.1 (L1137–1142) and 4.2 (L1265–1271). -/
theorem norm_fiberErrorVec_le {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (k : Fin d → ℤ)
    (hGinv : ‖(fiberGram Γ hR y)⁻¹‖ ≤ (S : ℝ)⁻¹) :
    ‖WithLp.toLp 2 (fiberErrorVec Γ hR y k)‖ ≤ (Γ.card : ℝ) ^ ((3 : ℝ) / 2) := by
  by_cases hS0 : S = 0
  · subst hS0
    have hzero : (fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k = 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    have he0 : fiberErrorVec Γ hR y k = 0 := by
      simp [fiberErrorVec, hzero]
    rw [he0]
    have h0 : WithLp.toLp 2 (0 : Fin Γ.card → ℂ) = 0 := rfl
    rw [h0, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hcomp : ∀ i : Fin Γ.card,
        ‖((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k) i‖ ≤ (Γ.card : ℝ) * (S : ℝ) := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      calc
        ‖∑ ms : Fin Γ.card × Fin S,
            (fiberMatrix Γ hR y)ᴴ i ms * fiberPhaseVec Γ hR y k ms‖
            ≤ ∑ ms : Fin Γ.card × Fin S,
                ‖(fiberMatrix Γ hR y)ᴴ i ms * fiberPhaseVec Γ hR y k ms‖ := norm_sum_le _ _
        _ = ∑ _ms : Fin Γ.card × Fin S, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun ms _ ↦ ?_
              rw [norm_mul, Matrix.conjTranspose_apply, norm_star, fiberMatrix_apply,
                fiberPhaseVec, UnitAddTorus.norm_mFourier_apply,
                UnitAddTorus.norm_mFourier_apply, mul_one]
        _ = (Γ.card : ℝ) * (S : ℝ) := by simp
    have hBa_sq :
        ‖WithLp.toLp 2 ((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k)‖ ^ 2 ≤
          ((Γ.card : ℝ) * ((Γ.card : ℝ) * (S : ℝ)) ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ i : Fin Γ.card, ‖((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k) i‖ ^ 2
            ≤ ∑ _i : Fin Γ.card, ((Γ.card : ℝ) * (S : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
        _ = (Γ.card : ℝ) * ((Γ.card : ℝ) * (S : ℝ)) ^ 2 := by simp
    have hBa_norm :
        ‖WithLp.toLp 2 ((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k)‖ ≤
          (Γ.card : ℝ) ^ ((3 : ℝ) / 2) * (S : ℝ) := by
      have h_rhs_nn : 0 ≤ (Γ.card : ℝ) ^ ((3 : ℝ) / 2) * (S : ℝ) :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hSpos.le
      refine (sq_le_sq₀ (norm_nonneg _) h_rhs_nn).mp ?_
      refine hBa_sq.trans_eq ?_
      have hrhs : ((Γ.card : ℝ) ^ ((3 : ℝ) / 2) * (S : ℝ)) ^ 2 =
          (Γ.card : ℝ) ^ 3 * (S : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((Γ.card : ℝ) ^ ((3 : ℝ) / 2)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num,
          Real.rpow_natCast]
      rw [hrhs]; ring
    have hlin :
        WithLp.toLp 2 (fiberErrorVec Γ hR y k) =
          (Matrix.toEuclideanLin (fiberGram Γ hR y)⁻¹).toContinuousLinearMap
            (WithLp.toLp 2 ((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k)) := by
      rfl
    have hop :
        ‖(Matrix.toEuclideanLin (fiberGram Γ hR y)⁻¹).toContinuousLinearMap‖ =
          ‖(fiberGram Γ hR y)⁻¹‖ := rfl
    calc
      ‖WithLp.toLp 2 (fiberErrorVec Γ hR y k)‖
          ≤ ‖(fiberGram Γ hR y)⁻¹‖ *
              ‖WithLp.toLp 2 ((fiberMatrix Γ hR y)ᴴ *ᵥ fiberPhaseVec Γ hR y k)‖ := by
            rw [hlin, ← hop]
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (S : ℝ)⁻¹ * ((Γ.card : ℝ) ^ ((3 : ℝ) / 2) * (S : ℝ)) :=
            mul_le_mul hGinv hBa_norm (norm_nonneg _) (inv_nonneg.mpr hSpos.le)
      _ = (Γ.card : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← mul_assoc, mul_comm ((S : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hSpos.ne', mul_one]

/-- Unified fiber aliasing expansion (L1109–1111 and L1241–1250):
`D(Δ) (c_Γ(Δ) - f_Γ) = ∑'_{k ∈ Z_r \ A} f̂(k) e^{2πi k · Δ} e_Γ(k)`. -/
theorem shiftDiagMatrix_mulVec_fiberCoeffRand_sub {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (Δ : UnitAddTorus (Fin d)) (f : KorobovSpace d α γ) (r : ZMod N)
    (hG : IsUnit (fiberGram (residueFiber d α γ N g M r)
      ((card_residueFiber_le_maxFiberLength r).trans hR) y))
    (i : Fin (residueFiber d α γ N g M r).card) :
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    (shiftDiagMatrix Γ Δ *ᵥ
        (fiberCoeffRand N g f Γ hΓ y Δ - fun j ↦ f.coeff (fiberEnum Γ j).1)) i =
      ∑' k : Fin d → ℤ,
        if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          f.coeff k * UnitAddTorus.mFourier k Δ * fiberErrorVec Γ hΓ y k i
        else 0 := by
  intro Γ hΓ
  set B := fiberMatrix Γ hΓ y
  set G := fiberGram Γ hΓ y
  set D := shiftDiagMatrix Γ Δ
  set q := algFiberRHSVec N g f Γ hΓ y Δ
  set fΓ : Fin Γ.card → ℂ := fun j ↦ f.coeff (fiberEnum Γ j).1
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_shiftDiagMatrix Γ Δ)
  have hvec_eq : D *ᵥ (fiberCoeffRand N g f Γ hΓ y Δ - fΓ) =
      G⁻¹ *ᵥ (Bᴴ *ᵥ (q - B *ᵥ (D *ᵥ fΓ))) := by
    rw [Matrix.mulVec_sub, fiberCoeffRand_def, Matrix.mulVec_mulVec _ D D⁻¹,
      Matrix.mul_nonsing_inv D hDdet, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec (D *ᵥ fΓ) Bᴴ B, ← fiberGram_def,
      Matrix.mulVec_mulVec (D *ᵥ fΓ) G⁻¹ G, Matrix.nonsing_inv_mul G hGdet, Matrix.one_mulVec]
  have hres_entry (ms : Fin Γ.card × Fin S) :
      (q - B *ᵥ (D *ᵥ fΓ)) ms =
        ∑' k : Fin d → ℤ,
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            f.coeff k * UnitAddTorus.mFourier k Δ * fiberPhaseVec Γ hΓ y k ms
          else 0 := by
    rcases ms with ⟨m, s⟩
    have hm_r : (QMC.intDot (fiberEnum Γ m).1 g : ZMod N) = r :=
      (mem_residueFiber.mp (fiberEnum Γ m).2).2
    have hdvd_iff (k : Fin d → ℤ) :
        ((N : ℤ) ∣ QMC.intDot (k - (fiberEnum Γ m).1) g) ↔
          (QMC.intDot k g : ZMod N) = r := by
      rw [QMC.intDot_sub_left, ← dvd_sub_comm, ← ZMod.intCast_eq_intCast_iff_dvd_sub, hm_r, eq_comm]
    have hq_ms : q (m, s) =
        ∑' k : Fin d → ℤ,
          if (QMC.intDot k g : ZMod N) = r then
            f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ)
          else 0 := by
      dsimp only [q]
      rw [algFiberRHSVec_apply, discreteFourierCoeff_eq_tsum hN g f _ _]
      exact tsum_congr fun k ↦ by simp only [hdvd_iff]
    have hBD_ms : (B *ᵥ (D *ᵥ fΓ)) (m, s) =
        ∑ k ∈ Γ, f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ) := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : (fun j : Fin Γ.card ↦ B (m, s) j * (D *ᵥ fΓ) j) =
          fun j ↦ f.coeff (fiberEnum Γ j).1 *
            UnitAddTorus.mFourier (fiberEnum Γ j).1 (y (Fin.castLE hΓ m) s + Δ) := by
        ext j
        dsimp only [B, D, fΓ]
        rw [fiberMatrix_apply, shiftDiagMatrix_def, Matrix.mulVec_diagonal,
          UnitAddTorus.mFourier_apply_add]
        ring
      rw [hterm]
      exact (Fintype.sum_equiv (fiberEnum Γ) _
        (fun x : Γ ↦ f.coeff x.1 * UnitAddTorus.mFourier x.1 (y (Fin.castLE hΓ m) s + Δ))
        fun _ ↦ rfl).trans
        (Finset.sum_coe_sort Γ fun k ↦
          f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ))
    have hsum_in :
        (∑' k : Fin d → ℤ, if k ∈ Γ then
            f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ) else 0) =
          ∑ k ∈ Γ, f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ) :=
      (tsum_eq_sum (s := Γ) fun k hk ↦ by simp [hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    have hsplit : (∑' k : Fin d → ℤ,
        if (QMC.intDot k g : ZMod N) = r then
          f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ)
        else 0) =
        (∑' k : Fin d → ℤ, if k ∈ Γ then
          f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ) else 0) +
        (∑' k : Fin d → ℤ, if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          f.coeff k * UnitAddTorus.mFourier k (y (Fin.castLE hΓ m) s + Δ) else 0) := by
      rw [← Summable.tsum_add]
      · refine tsum_congr fun k ↦ ?_
        by_cases hrk : (QMC.intDot k g : ZMod N) = r <;> by_cases hA : k ∈ hypCross d α γ M <;>
          simp [Γ, mem_residueFiber, hrk, hA]
      · exact summable_of_ne_finset_zero (s := Γ) fun k hk ↦ by simp [hk]
      · refine Summable.of_norm ((WeightedFourierSpace.summable_norm_coeff f).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
        split_ifs <;> simp [UnitAddTorus.norm_mFourier_apply]
    rw [Pi.sub_apply, hq_ms, hBD_ms, hsplit, hsum_in, add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    split_ifs
    · rw [fiberPhaseVec, UnitAddTorus.mFourier_apply_add]; ring
    · rfl
  let M_mat : Matrix (Fin Γ.card) (Fin Γ.card × Fin S) ℂ := G⁻¹ * Bᴴ
  have hM_mul (v : Fin Γ.card × Fin S → ℂ) : G⁻¹ *ᵥ (Bᴴ *ᵥ v) = M_mat *ᵥ v :=
    Matrix.mulVec_mulVec v G⁻¹ Bᴴ
  have hsumm_term (ms : Fin Γ.card × Fin S) :
      Summable fun k : Fin d → ℤ ↦
        M_mat i ms * (if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          f.coeff k * UnitAddTorus.mFourier k Δ * fiberPhaseVec Γ hΓ y k ms else 0) := by
    refine Summable.of_norm (((WeightedFourierSpace.summable_norm_coeff f).mul_left
      ‖M_mat i ms‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    split_ifs
    · simp only [norm_mul, fiberPhaseVec, UnitAddTorus.norm_mFourier_apply, mul_one, le_rfl]
    · rw [mul_zero, norm_zero]; positivity
  rw [hvec_eq, hM_mul, Matrix.mulVec, dotProduct]
  calc
    ∑ ms : Fin Γ.card × Fin S, M_mat i ms * (q - B *ᵥ (D *ᵥ fΓ)) ms
        = ∑ ms : Fin Γ.card × Fin S, ∑' k : Fin d → ℤ,
            M_mat i ms * (if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
              f.coeff k * UnitAddTorus.mFourier k Δ * fiberPhaseVec Γ hΓ y k ms else 0) := by
          refine Finset.sum_congr rfl fun ms _ ↦ ?_
          rw [hres_entry ms, tsum_mul_left]
    _ = ∑' k : Fin d → ℤ, ∑ ms : Fin Γ.card × Fin S,
            M_mat i ms * (if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
              f.coeff k * UnitAddTorus.mFourier k Δ * fiberPhaseVec Γ hΓ y k ms else 0) :=
          (Summable.tsum_finsetSum fun ms _ ↦ hsumm_term ms).symm
    _ = ∑' k : Fin d → ℤ,
            if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
              f.coeff k * UnitAddTorus.mFourier k Δ * fiberErrorVec Γ hΓ y k i
            else 0 := by
          refine tsum_congr fun k ↦ ?_
          split_ifs
          · have hek : fiberErrorVec Γ hΓ y k i =
                ∑ ms : Fin Γ.card × Fin S, M_mat i ms * fiberPhaseVec Γ hΓ y k ms := by
              rw [fiberErrorVec, hM_mul, Matrix.mulVec, dotProduct]
            rw [hek, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ms _ ↦ by ring
          · simp

/-! ### 4. Finite-`N` Deterministic `L_∞` Error Bound -/

/-- Truncation `ℓ¹` tail bound (`eq:truncation_error`, L1091–1094). -/
theorem truncation_l1_error_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (M : ℝ) (f : KorobovSpace d α γ) :
    (∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else ‖f.coeff k‖) ≤
      ‖f‖ * Real.sqrt (∑' k : Fin d → ℤ,
        if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by
  have hr_pos : ∀ k, 0 < korobovSqWeight α γ k := Fact.out
  have hr_inv : Summable fun k ↦ (korobovSqWeight α γ k)⁻¹ := Fact.out
  let a : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ hypCross d α γ M then 0 else Real.sqrt (korobovSqWeight α γ k) * ‖f.coeff k‖
  let b : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ hypCross d α γ M then 0 else Real.sqrt (korobovSqWeight α γ k)⁻¹
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by dsimp [a]; split_ifs <;> positivity
  have hb0 : ∀ k, 0 ≤ b k := fun k ↦ by dsimp [b]; split_ifs <;> positivity
  have ha_sq : Summable fun k ↦ a k ^ 2 := by
    refine f.summable_weighted_sq.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    dsimp only [a]; split_ifs
    · rw [zero_pow two_ne_zero]; exact mul_nonneg (hr_pos k).le (sq_nonneg _)
    · rw [mul_pow, Real.sq_sqrt (hr_pos k).le]
  have hb_sq : Summable fun k ↦ b k ^ 2 := by
    refine hr_inv.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    dsimp only [b]; split_ifs
    · rw [zero_pow two_ne_zero]; exact inv_nonneg.mpr (hr_pos k).le
    · rw [Real.sq_sqrt (inv_nonneg.mpr (hr_pos k).le)]
  have hprod : (fun k ↦ if k ∈ hypCross d α γ M then (0 : ℝ) else ‖f.coeff k‖) =
      fun k ↦ a k * b k := by
    ext k; dsimp only [a, b]; split_ifs
    · simp
    · rw [mul_right_comm, ← Real.sqrt_mul (hr_pos k).le, mul_inv_cancel₀ (hr_pos k).ne',
        Real.sqrt_one, one_mul]
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha0 hb0 ha_sq hb_sq
  have ha_le : ∑' k : Fin d → ℤ, a k ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [WeightedFourierSpace.norm_sq_eq_tsum]
    refine ha_sq.tsum_le_tsum (fun k ↦ ?_) f.summable_weighted_sq
    dsimp only [a]; split_ifs
    · rw [zero_pow two_ne_zero]; exact mul_nonneg (hr_pos k).le (sq_nonneg _)
    · rw [mul_pow, Real.sq_sqrt (hr_pos k).le]
  have hb_eq : ∑' k : Fin d → ℤ, b k ^ 2 =
      ∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹ := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [b]; split_ifs
    · simp
    · rw [Real.sq_sqrt (inv_nonneg.mpr (hr_pos k).le)]
  rw [hprod]
  refine hcs.trans ?_
  rw [hb_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt ha_le).trans_eq (Real.sqrt_sq (norm_nonneg f))

/-- Aliasing `ℓ¹` error bound (`wce_est_main`, L1153) under `GoodShifts`. -/
theorem aliasing_l1_error_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (hGood : GoodShifts d α γ N g M hR y) (f : KorobovSpace d α γ) :
    ∑ k ∈ hypCross d α γ M, ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖ ≤
      ‖f‖ * (maxFiberLength d α γ N g M : ℝ) ^ 2 *
        Real.sqrt (∑' k : Fin d → ℤ,
          if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by
  have hr_pos : ∀ k, 0 < korobovSqWeight α γ k := Fact.out
  have hr_inv : Summable fun k ↦ (korobovSqWeight α γ k)⁻¹ := Fact.out
  let R₀ := maxFiberLength d α γ N g M
  let F_r (r : ZMod N) : ℝ := ∑' k : Fin d → ℤ,
    if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
      korobovSqWeight α γ k * ‖f.coeff k‖ ^ 2 else 0
  let W_r (r : ZMod N) : ℝ := ∑' k : Fin d → ℤ,
    if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
      (korobovSqWeight α γ k)⁻¹ else 0
  have hF_summ (r : ZMod N) : Summable fun k : Fin d → ℤ ↦
      if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
        korobovSqWeight α γ k * ‖f.coeff k‖ ^ 2 else 0 := by
    refine f.summable_weighted_sq.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · split_ifs
      · exact mul_nonneg (hr_pos k).le (sq_nonneg _)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (hr_pos k).le (sq_nonneg _)
  have hW_summ (r : ZMod N) : Summable fun k : Fin d → ℤ ↦
      if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
        (korobovSqWeight α γ k)⁻¹ else 0 := by
    refine hr_inv.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · split_ifs
      · exact inv_nonneg.mpr (hr_pos k).le
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (hr_pos k).le
  have hfiber_bound (r : ZMod N) (hr : r ∈ fiberResidues d α γ N g M) :
      ∑ k ∈ residueFiber d α γ N g M r, ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖ ≤
        (R₀ : ℝ) ^ 2 * (Real.sqrt (F_r r) * Real.sqrt (W_r r)) := by
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    obtain ⟨hGunit, hGinv⟩ := (goodShifts_def _ _ _ _ _ _ _ _).mp hGood r hr
    let err : Fin Γ.card → ℂ := fun i ↦
      fiberCoeffRand N g f Γ hΓ y 0 i - f.coeff (fiberEnum Γ i).1
    have hsum_eq : ∑ k ∈ Γ, ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖ =
        ∑ i : Fin Γ.card, ‖err i‖ := by
      have h1 : ∑ i : Fin Γ.card, ‖f.coeff (fiberEnum Γ i).1 -
            recoveredCoeff α γ N g M hR y 0 f (fiberEnum Γ i).1‖ =
          ∑ k ∈ Γ, ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖ :=
        (Fintype.sum_equiv (fiberEnum Γ) _
          (fun x : Γ ↦ ‖f.coeff x.1 - recoveredCoeff α γ N g M hR y 0 f x.1‖)
          fun _ ↦ rfl).trans
          (Finset.sum_coe_sort Γ fun k ↦ ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖)
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [recoveredCoeff_fiberEnum hR y 0 f r i, norm_sub_rev]
    have hl1_l2 : ∑ i : Fin Γ.card, ‖err i‖ ≤ Real.sqrt (Γ.card : ℝ) * ‖WithLp.toLp 2 err‖ := by
      have hsq : (∑ i : Fin Γ.card, ‖err i‖) ^ 2 ≤ (Γ.card : ℝ) * ‖WithLp.toLp 2 err‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Γ.card))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖err i‖)
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    have herr_tsum : WithLp.toLp 2 err = ∑' k : Fin d → ℤ,
        if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          f.coeff k • WithLp.toLp 2 (fiberErrorVec Γ hΓ y k) else 0 := by
      have hsumm_vec : Summable fun k : Fin d → ℤ ↦
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            f.coeff k • WithLp.toLp 2 (fiberErrorVec Γ hΓ y k) else 0 := by
        refine Summable.of_norm (((WeightedFourierSpace.summable_norm_coeff f).mul_right
          ((Γ.card : ℝ) ^ ((3 : ℝ) / 2))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
        split_ifs
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_fiberErrorVec_le Γ hΓ y k hGinv) (norm_nonneg _)
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      ext i
      have hcoord : (∑' k : Fin d → ℤ,
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            f.coeff k • WithLp.toLp 2 (fiberErrorVec Γ hΓ y k) else 0) i =
          ∑' k : Fin d → ℤ,
            if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
              f.coeff k * fiberErrorVec Γ hΓ y k i else 0 := by
        let eval_i : EuclideanSpace ℂ (Fin Γ.card) →L[ℂ] ℂ := EuclideanSpace.proj i
        change eval_i (∑' k : Fin d → ℤ, _) = _
        rw [eval_i.map_tsum hsumm_vec]
        refine tsum_congr fun k ↦ ?_
        split_ifs <;> simp [eval_i]
      rw [hcoord]
      have hsh := shiftDiagMatrix_mulVec_fiberCoeffRand_sub hN g M hR y 0 f r hGunit i
      dsimp only at hsh
      rw [shiftDiagMatrix_zero, Matrix.one_mulVec] at hsh
      refine hsh.trans (tsum_congr fun k ↦ ?_)
      split_ifs
      · rw [show UnitAddTorus.mFourier k 0 = 1 by simp [UnitAddTorus.mFourier], mul_one]
      · rfl
    have herr_norm : ‖WithLp.toLp 2 err‖ ≤
        (Γ.card : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt (F_r r) * Real.sqrt (W_r r)) := by
      rw [herr_tsum]
      have hsumm_norm : Summable fun k : Fin d → ℤ ↦
          ‖if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            f.coeff k • WithLp.toLp 2 (fiberErrorVec Γ hΓ y k) else 0‖ := by
        refine ((WeightedFourierSpace.summable_norm_coeff f).mul_right
          ((Γ.card : ℝ) ^ ((3 : ℝ) / 2))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        split_ifs
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_fiberErrorVec_le Γ hΓ y k hGinv) (norm_nonneg _)
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h1 : ‖∑' k : Fin d → ℤ,
            if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
              f.coeff k • WithLp.toLp 2 (fiberErrorVec Γ hΓ y k) else 0‖ ≤
          (Γ.card : ℝ) ^ ((3 : ℝ) / 2) * ∑' k : Fin d → ℤ,
            if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then ‖f.coeff k‖ else 0 := by
        refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
        rw [← tsum_mul_left]
        refine hsumm_norm.tsum_le_tsum (fun k ↦ ?_) ?_
        · split_ifs
          · rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_fiberErrorVec_le Γ hΓ y k hGinv) (norm_nonneg _)
          · simp
        · refine ((WeightedFourierSpace.summable_norm_coeff f).mul_left
              ((Γ.card : ℝ) ^ ((3 : ℝ) / 2))).of_nonneg_of_le
            (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
          split_ifs
          · exact le_rfl
          · rw [mul_zero]; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      let a : (Fin d → ℤ) → ℝ := fun k ↦
        if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          Real.sqrt (korobovSqWeight α γ k) * ‖f.coeff k‖ else 0
      let b : (Fin d → ℤ) → ℝ := fun k ↦
        if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          Real.sqrt (korobovSqWeight α γ k)⁻¹ else 0
      have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by dsimp [a]; split_ifs <;> positivity
      have hb0 : ∀ k, 0 ≤ b k := fun k ↦ by dsimp [b]; split_ifs <;> positivity
      have ha_sq : (fun k ↦ a k ^ 2) = fun k ↦
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            korobovSqWeight α γ k * ‖f.coeff k‖ ^ 2 else 0 := by
        ext k; dsimp only [a]; split_ifs
        · rw [mul_pow, Real.sq_sqrt (hr_pos k).le]
        · simp
      have hb_sq : (fun k ↦ b k ^ 2) = fun k ↦
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            (korobovSqWeight α γ k)⁻¹ else 0 := by
        ext k; dsimp only [b]; split_ifs
        · rw [Real.sq_sqrt (inv_nonneg.mpr (hr_pos k).le)]
        · simp
      have hab : (fun k ↦ if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
          ‖f.coeff k‖ else 0) = fun k ↦ a k * b k := by
        ext k; dsimp only [a, b]; split_ifs
        · rw [mul_right_comm, ← Real.sqrt_mul (hr_pos k).le, mul_inv_cancel₀ (hr_pos k).ne',
            Real.sqrt_one, one_mul]
        · simp
      rw [hab]
      have hcs := tsum_mul_le_sqrt_mul_sqrt ha0 hb0 (ha_sq ▸ hF_summ r) (hb_sq ▸ hW_summ r)
      simpa only [ha_sq, hb_sq] using hcs
    have hpow_le : Real.sqrt (Γ.card : ℝ) * (Γ.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (R₀ : ℝ) ^ 2 := by
      have hcard_le : (Γ.card : ℝ) ≤ (R₀ : ℝ) := by
        exact_mod_cast card_residueFiber_le_maxFiberLength r
      rw [Real.sqrt_eq_rpow]
      by_cases h0 : Γ.card = 0
      · simp [h0]
      · have hpos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [← Real.rpow_add hpos, show (1 : ℝ) / 2 + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ hpos.le hcard_le 2
    rw [hsum_eq]
    calc
      ∑ i : Fin Γ.card, ‖err i‖
          ≤ Real.sqrt (Γ.card : ℝ) * ‖WithLp.toLp 2 err‖ := hl1_l2
      _ ≤ Real.sqrt (Γ.card : ℝ) *
            ((Γ.card : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt (F_r r) * Real.sqrt (W_r r))) :=
          mul_le_mul_of_nonneg_left herr_norm (Real.sqrt_nonneg _)
      _ = (Real.sqrt (Γ.card : ℝ) * (Γ.card : ℝ) ^ ((3 : ℝ) / 2)) *
            (Real.sqrt (F_r r) * Real.sqrt (W_r r)) := by ring
      _ ≤ (R₀ : ℝ) ^ 2 * (Real.sqrt (F_r r) * Real.sqrt (W_r r)) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum_F : ∑ r ∈ fiberResidues d α γ N g M, F_r r ≤ ‖f‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun r _ ↦ hF_summ r, WeightedFourierSpace.norm_sq_eq_tsum]
    refine (summable_sum fun r _ ↦ hF_summ r).tsum_le_tsum (fun k ↦ ?_) f.summable_weighted_sq
    by_cases hk : k ∈ hypCross d α γ M
    · have : ∑ r ∈ fiberResidues d α γ N g M,
          (if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
            korobovSqWeight α γ k * ‖f.coeff k‖ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [hk]
      rw [this]; exact mul_nonneg (hr_pos k).le (sq_nonneg _)
    · by_cases hrmem : (QMC.intDot k g : ZMod N) ∈ fiberResidues d α γ N g M
      · rw [Finset.sum_eq_single (QMC.intDot k g : ZMod N)]
        · simp [hk]
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hrmem h
      · have : ∑ r ∈ fiberResidues d α γ N g M,
            (if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
              korobovSqWeight α γ k * ‖f.coeff k‖ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have hne : (QMC.intDot k g : ZMod N) ≠ r := fun heq ↦ hrmem (heq ▸ hr)
            simp [hne]
        rw [this]; exact mul_nonneg (hr_pos k).le (sq_nonneg _)
  have hsum_W : ∑ r ∈ fiberResidues d α γ N g M, W_r r ≤
      ∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹ := by
    rw [← Summable.tsum_finsetSum fun r _ ↦ hW_summ r]
    refine (summable_sum fun r _ ↦ hW_summ r).tsum_le_tsum (fun k ↦ ?_)
      (hr_inv.of_nonneg_of_le
        (fun k ↦ by by_cases hk : k ∈ hypCross d α γ M <;> simp [hk, inv_nonneg.mpr (hr_pos k).le])
        (fun k ↦ by by_cases hk : k ∈ hypCross d α γ M <;> simp [hk, inv_nonneg.mpr (hr_pos k).le]))
    by_cases hk : k ∈ hypCross d α γ M
    · simp [hk]
    · by_cases hrmem : (QMC.intDot k g : ZMod N) ∈ fiberResidues d α γ N g M
      · rw [Finset.sum_eq_single (QMC.intDot k g : ZMod N)]
        · simp [hk]
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hrmem h
      · rw [Finset.sum_eq_zero fun r hr ↦ by
          have hne : (QMC.intDot k g : ZMod N) ≠ r := fun heq ↦ hrmem (heq ▸ hr)
          simp [hne]]
        simp [hk, inv_nonneg.mpr (hr_pos k).le]
  have hF_nn (r : ZMod N) : 0 ≤ F_r r := tsum_nonneg fun k ↦ by
    split_ifs
    · exact mul_nonneg (hr_pos k).le (sq_nonneg _)
    · exact le_rfl
  have hW_nn (r : ZMod N) : 0 ≤ W_r r := tsum_nonneg fun k ↦ by
    split_ifs
    · exact inv_nonneg.mpr (hr_pos k).le
    · exact le_rfl
  have hcs_fin : ∑ r ∈ fiberResidues d α γ N g M, Real.sqrt (F_r r) * Real.sqrt (W_r r) ≤
      Real.sqrt (∑ r ∈ fiberResidues d α γ N g M, F_r r) *
        Real.sqrt (∑ r ∈ fiberResidues d α γ N g M, W_r r) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (fiberResidues d α γ N g M)
      (fun r ↦ Real.sqrt (F_r r)) (fun r ↦ Real.sqrt (W_r r))
    have h1 := Real.sqrt_le_sqrt hsq
    simp_rw [Real.sq_sqrt (hF_nn _), Real.sq_sqrt (hW_nn _)] at h1
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)), Real.sqrt_mul (Finset.sum_nonneg fun r _ ↦ hF_nn r)] at h1
  conv_lhs =>
    rw [← biUnion_residueFiber d α γ N g M, Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦
      pairwiseDisjoint_residueFiber d α γ N g M (Set.mem_univ r₁) (Set.mem_univ r₂) hne]
  calc
    ∑ r ∈ fiberResidues d α γ N g M, ∑ k ∈ residueFiber d α γ N g M r,
        ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖
        ≤ ∑ r ∈ fiberResidues d α γ N g M, (R₀ : ℝ) ^ 2 * (Real.sqrt (F_r r) * Real.sqrt (W_r r)) :=
          Finset.sum_le_sum hfiber_bound
    _ = (R₀ : ℝ) ^ 2 * ∑ r ∈ fiberResidues d α γ N g M,
          Real.sqrt (F_r r) * Real.sqrt (W_r r) := (Finset.mul_sum _ _ _).symm
    _ ≤ (R₀ : ℝ) ^ 2 * (Real.sqrt (∑ r ∈ fiberResidues d α γ N g M, F_r r) *
          Real.sqrt (∑ r ∈ fiberResidues d α γ N g M, W_r r)) :=
          mul_le_mul_of_nonneg_left hcs_fin (sq_nonneg _)
    _ ≤ (R₀ : ℝ) ^ 2 * (‖f‖ * Real.sqrt (∑' k : Fin d → ℤ,
          if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (Real.sqrt_le_sqrt hsum_W)
            (Real.sqrt_nonneg _) (norm_nonneg f)) (sq_nonneg _)
          exact (Real.sqrt_le_sqrt hsum_F).trans_eq (Real.sqrt_sq (norm_nonneg f))
    _ = ‖f‖ * (R₀ : ℝ) ^ 2 * Real.sqrt (∑' k : Fin d → ℤ,
          if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by ring

/-- Pointwise `L_∞` error bound for `approxAlgDet` (L1163). -/
theorem norm_evalFun_sub_approxAlgDet_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (hGood : GoodShifts d α γ N g M hR y) (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    ‖WeightedFourierSpace.evalFun f x -
        WeightedFourierSpace.evalFun (approxAlgDet d α γ N g M hR y f) x‖ ≤
      ‖f‖ * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
        Real.sqrt (∑' k : Fin d → ℤ,
          if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by
  have hdiff : WeightedFourierSpace.evalFun f x -
      WeightedFourierSpace.evalFun (approxAlgDet d α γ N g M hR y f) x =
      WeightedFourierSpace.evalFun (f - approxAlgDet d α γ N g M hR y f) x := by
    have hadd := evalFun_add (f - approxAlgDet d α γ N g M hR y f)
      (approxAlgDet d α γ N g M hR y f) x
    rw [sub_add_cancel] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [hdiff, WeightedFourierSpace.evalFun_apply]
  have hsumm : Summable fun k : Fin d → ℤ ↦
      ‖(f - approxAlgDet d α γ N g M hR y f).coeff k * UnitAddTorus.mFourier k x‖ := by
    simpa only [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one] using
      WeightedFourierSpace.summable_norm_coeff (f - approxAlgDet d α γ N g M hR y f)
  have hsplit : ∑' k : Fin d → ℤ, ‖(f - approxAlgDet d α γ N g M hR y f).coeff k‖ =
      (∑ k ∈ hypCross d α γ M, ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖) +
      (∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else ‖f.coeff k‖) := by
    have h1 : (fun k : Fin d → ℤ ↦ ‖(f - approxAlgDet d α γ N g M hR y f).coeff k‖) =
        fun k ↦ (if k ∈ hypCross d α γ M then
            ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖ else 0) +
          (if k ∈ hypCross d α γ M then 0 else ‖f.coeff k‖) := by
      ext k
      rw [WeightedFourierSpace.coeff_sub, coeff_approxAlgDet]
      by_cases hk : k ∈ hypCross d α γ M
      · simp [hk]
      · simp [hk]
    rw [h1, Summable.tsum_add
      (summable_of_ne_finset_zero (s := hypCross d α γ M) fun k hk ↦ by simp [hk])
      ((WeightedFourierSpace.summable_norm_coeff f).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp))]
    congr 1
    exact (tsum_eq_sum (s := hypCross d α γ M) fun k hk ↦ by simp [hk]).trans
      (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
  have hnorm_le : ‖∑' k : Fin d → ℤ,
      (f - approxAlgDet d α γ N g M hR y f).coeff k * UnitAddTorus.mFourier k x‖ ≤
      ∑' k : Fin d → ℤ, ‖(f - approxAlgDet d α γ N g M hR y f).coeff k‖ := by
    refine (norm_tsum_le_tsum_norm hsumm).trans_eq (tsum_congr fun k ↦ ?_)
    rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  calc
    ‖∑' k : Fin d → ℤ, (f - approxAlgDet d α γ N g M hR y f).coeff k * UnitAddTorus.mFourier k x‖
        ≤ (∑ k ∈ hypCross d α γ M, ‖f.coeff k - recoveredCoeff α γ N g M hR y 0 f k‖) +
            (∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else ‖f.coeff k‖) :=
          hnorm_le.trans_eq hsplit
    _ ≤ ‖f‖ * (maxFiberLength d α γ N g M : ℝ) ^ 2 *
            Real.sqrt (∑' k : Fin d → ℤ,
              if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) +
          ‖f‖ * Real.sqrt (∑' k : Fin d → ℤ,
            if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) :=
          add_le_add (aliasing_l1_error_le hN g M hR y hGood f) (truncation_l1_error_le M f)
    _ = ‖f‖ * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
          Real.sqrt (∑' k : Fin d → ℤ,
            if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by ring

/-- Finite-`N` worst-case `L_∞` error bound for `approxAlgDet` (L1163). -/
theorem worstCaseLInfError_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (hGood : GoodShifts d α γ N g M hR y) :
    worstCaseLInfError (d := d) (α := α) (γ := γ) N g M hR y ≤
      (1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
        Real.sqrt (∑' k : Fin d → ℤ,
          if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by
  rw [worstCaseLInfError_def]
  refine RKHS.worstCaseError_le_of_forall fun f hf ↦ ?_
  have hC_nn : 0 ≤ (1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
      Real.sqrt (∑' k : Fin d → ℤ,
        if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := by positivity
  refine (ContinuousMap.norm_le _ hC_nn).mpr fun x ↦ ?_
  simp only [ContinuousMap.coe_sub, Pi.sub_apply, evalContCLM_apply]
  calc
    ‖WeightedFourierSpace.evalFun f x -
        WeightedFourierSpace.evalFun (approxAlgDet d α γ N g M hR y f) x‖
        ≤ ‖f‖ * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
            Real.sqrt (∑' k : Fin d → ℤ,
              if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) :=
          norm_evalFun_sub_approxAlgDet_le hN g M hR y hGood f x
    _ = ‖f‖ * ((1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
            Real.sqrt (∑' k : Fin d → ℤ,
              if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹)) := by ring
    _ ≤ 1 * ((1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
            Real.sqrt (∑' k : Fin d → ℤ,
              if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹)) :=
          mul_le_mul_of_nonneg_right hf hC_nn
    _ = (1 + (maxFiberLength d α γ N g M : ℝ) ^ 2) *
          Real.sqrt (∑' k : Fin d → ℤ,
            if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) := one_mul _

/-! ### 5. Finite-`N` Randomized `L_2` Error Bound -/

/-- Parseval identity for an absolutely convergent trigonometric series on `UnitAddTorus`. -/
private theorem integral_norm_tsum_mFourier_sq {d : ℕ} (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun k ↦ ‖c k‖) :
    ∫ Δ : UnitAddTorus (Fin d), ‖∑' k : Fin d → ℤ, c k * UnitAddTorus.mFourier k Δ‖ ^ 2 ∂volume =
      ∑' k : Fin d → ℤ, ‖c k‖ ^ 2 := by
  have hc_sq : Summable fun k ↦ ‖c k‖ ^ 2 := by
    have hbd : ∃ B : ℝ, ∀ k, ‖c k‖ ≤ B :=
      ⟨∑' k, ‖c k‖, fun k ↦ hc.le_tsum k fun _ _ ↦ norm_nonneg _⟩
    obtain ⟨B, hB⟩ := hbd
    refine (hc.mul_left B).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)
  let s : UnitAddTorus (Fin d) → ℂ := fun Δ ↦ ∑' k : Fin d → ℤ, c k * UnitAddTorus.mFourier k Δ
  have hs_cont : Continuous s := by
    refine continuous_tsum (u := fun k ↦ ‖c k‖)
      (fun k ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous) hc fun k Δ ↦ ?_
    change ‖c k * UnitAddTorus.mFourier k Δ‖ ≤ ‖c k‖
    rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  let F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ :=
    fun k Δ ↦ c k * UnitAddTorus.mFourier k Δ * conj (s Δ)
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ Δ, ‖s Δ‖ ≤ M := by
    refine ⟨∑' k, ‖c k‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun Δ ↦ ?_⟩
    refine (norm_tsum_le_tsum_norm (hc.congr fun k ↦ by
      rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])).trans_eq (tsum_congr fun k ↦ ?_)
    rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  obtain ⟨M, hM0, hMle⟩ := hM
  have hF_int (k : Fin d → ℤ) : Integrable (F k) volume :=
    ((continuous_const.mul (UnitAddTorus.mFourier k).continuous).mul
      (Complex.continuous_conj.comp hs_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_sum : Summable fun k : Fin d → ℤ ↦ ∫ Δ : UnitAddTorus (Fin d), ‖F k Δ‖ ∂volume := by
    refine (hc.mul_right M).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc
      ∫ Δ : UnitAddTorus (Fin d), ‖F k Δ‖ ∂volume
          ≤ ∫ _ : UnitAddTorus (Fin d), ‖c k‖ * M ∂volume :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun Δ ↦ by
            simp only [F, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one, RCLike.norm_conj]
            exact mul_le_mul_of_nonneg_left (hMle Δ) (norm_nonneg _))
      _ = ‖c k‖ * M := by simp [MeasureTheory.probReal_univ]
  have hcoef (k : Fin d → ℤ) :
      ∫ Δ : UnitAddTorus (Fin d), UnitAddTorus.mFourier k Δ * conj (s Δ) ∂volume = conj (c k) := by
    let G : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ :=
      fun j Δ ↦ conj (c j) * UnitAddTorus.mFourier (k - j) Δ
    have hG_eq : (fun Δ ↦ UnitAddTorus.mFourier k Δ * conj (s Δ)) = fun Δ ↦ ∑' j, G j Δ := by
      ext Δ
      have hconj :
          Complex.conjCLE (∑' j : Fin d → ℤ, c j * UnitAddTorus.mFourier j Δ) =
            ∑' j : Fin d → ℤ, Complex.conjCLE (c j * UnitAddTorus.mFourier j Δ) :=
        Complex.conjCLE.map_tsum
      dsimp only [s]
      rw [show conj (∑' j, c j * UnitAddTorus.mFourier j Δ) =
          ∑' j, conj (c j) * UnitAddTorus.mFourier (-j) Δ by
        simpa [Complex.conjCLE_apply, map_mul, UnitAddTorus.mFourier_neg] using hconj]
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp only [G]
      rw [mul_left_comm, ← UnitAddTorus.mFourier_add, ← sub_eq_add_neg]
    have hG_int (j : Fin d → ℤ) : Integrable (G j) volume :=
      (continuous_const.mul
        (UnitAddTorus.mFourier (k - j)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hG_sum : Summable fun j ↦ ∫ Δ : UnitAddTorus (Fin d), ‖G j Δ‖ ∂volume := by
      refine hc.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
      calc
        ∫ Δ : UnitAddTorus (Fin d), ‖G j Δ‖ ∂volume
            ≤ ∫ _ : UnitAddTorus (Fin d), ‖c j‖ ∂volume :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun Δ ↦ by
              simp [G, UnitAddTorus.norm_mFourier_apply])
        _ = ‖c j‖ := by simp [MeasureTheory.probReal_univ]
    rw [hG_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum,
      tsum_eq_single k]
    · simp [G, UnitAddTorus.mFourier_zero, MeasureTheory.probReal_univ]
    · intro j hjk
      have hsub : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
      simp only [G, integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier, hsub, ↓reduceIte,
        mul_zero]
  have hcomplex :
      ∫ Δ : UnitAddTorus (Fin d), ((‖s Δ‖ ^ 2 : ℝ) : ℂ) ∂volume =
        ∑' k : Fin d → ℤ, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hpw : (fun Δ ↦ ((‖s Δ‖ ^ 2 : ℝ) : ℂ)) = fun Δ ↦ ∑' k, F k Δ := by
      ext Δ
      have hsumm_c : Summable fun k ↦ c k * UnitAddTorus.mFourier k Δ :=
        Summable.of_norm (hc.congr fun k ↦ by
          rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← hsumm_c.tsum_mul_right]
    rw [hpw, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun k ↦ ?_
    have hfac : (fun Δ ↦ F k Δ) = fun Δ ↦ c k * (UnitAddTorus.mFourier k Δ * conj (s Δ)) :=
      funext fun Δ ↦ by simp [F, mul_assoc]
    rw [hfac, integral_const_mul, hcoef k, Complex.mul_conj', ← Complex.ofReal_pow]
  have hL : (∫ Δ : UnitAddTorus (Fin d), ((‖s Δ‖ ^ 2 : ℝ) : ℂ)) =
      (((∫ Δ : UnitAddTorus (Fin d), ‖s Δ‖ ^ 2) : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm
        ((hs_cont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)))
  rw [hL] at hcomplex
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re, Complex.re_tsum (Complex.summable_ofReal.mpr hc_sq)] at hre
  simpa only [Complex.ofReal_re] using hre

/-- Fiber-level mean-square aliasing bound (L1273–1275). -/
theorem integral_norm_fiberCoeffRand_sub_sq_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (hGood : GoodShifts d α γ N g M hR y) (f : KorobovSpace d α γ)
    {r : ZMod N} (hr : r ∈ fiberResidues d α γ N g M) :
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    ∫ Δ : UnitAddTorus (Fin d),
        ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ - fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2
        ∂volume ≤
      (maxFiberLength d α γ N g M : ℝ) ^ 3 *
        ∑' k : Fin d → ℤ,
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then ‖f.coeff k‖ ^ 2 else 0 := by
  intro Γ hΓ
  obtain ⟨hGunit, hGinv⟩ := (goodShifts_def _ _ _ _ _ _ _ _).mp hGood r hr
  let coeff_i (i : Fin Γ.card) (k : Fin d → ℤ) : ℂ :=
    if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
      f.coeff k * fiberErrorVec Γ hΓ y k i else 0
  have hnorm_e_coord (k : Fin d → ℤ) (i : Fin Γ.card) :
      ‖fiberErrorVec Γ hΓ y k i‖ ≤ (Γ.card : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : ‖fiberErrorVec Γ hΓ y k i‖ ≤ ‖WithLp.toLp 2 (fiberErrorVec Γ hΓ y k)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (fiberErrorVec Γ hΓ y k)) i
    exact h1.trans (norm_fiberErrorVec_le Γ hΓ y k hGinv)
  have hsumm_ci (i : Fin Γ.card) : Summable fun k ↦ ‖coeff_i i k‖ := by
    refine ((WeightedFourierSpace.summable_norm_coeff f).mul_right
      ((Γ.card : ℝ) ^ ((3 : ℝ) / 2))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [coeff_i]; split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hnorm_e_coord k i) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcoord_cont (i : Fin Γ.card) :
      Continuous fun Δ : UnitAddTorus (Fin d) ↦
        ‖∑' k : Fin d → ℤ, coeff_i i k * UnitAddTorus.mFourier k Δ‖ ^ 2 := by
    refine (continuous_tsum (u := fun k ↦ ‖coeff_i i k‖)
      (fun k ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous) (hsumm_ci i)
      fun k Δ ↦ ?_).norm.pow 2
    change ‖coeff_i i k * UnitAddTorus.mFourier k Δ‖ ≤ ‖coeff_i i k‖
    rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  have hpw (Δ : UnitAddTorus (Fin d)) :
      ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ - fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2 =
        ∑ i : Fin Γ.card, ‖∑' k : Fin d → ℤ, coeff_i i k * UnitAddTorus.mFourier k Δ‖ ^ 2 := by
    rw [← norm_toLp_shiftDiagMatrix_mulVec Γ Δ, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(shiftDiagMatrix Γ Δ *ᵥ
        (fiberCoeffRand N g f Γ hΓ y Δ - fun j ↦ f.coeff (fiberEnum Γ j).1)) i‖ ^ 2 = _
    have hsh := shiftDiagMatrix_mulVec_fiberCoeffRand_sub hN g M hR y Δ f r hGunit i
    dsimp only at hsh
    rw [hsh]
    refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (tsum_congr fun k ↦ ?_)
    dsimp only [coeff_i]; split_ifs
    · ring
    · simp
  have hint_eq :
      ∫ Δ : UnitAddTorus (Fin d),
          ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ - fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2
          ∂volume =
        ∑ i : Fin Γ.card, ∑' k : Fin d → ℤ, ‖coeff_i i k‖ ^ 2 := by
    simp_rw [hpw]
    rw [integral_finsetSum _ fun i _ ↦
      (hcoord_cont i).integrable_of_hasCompactSupport (.of_compactSpace _)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_norm_tsum_mFourier_sq (coeff_i i) (hsumm_ci i)
  have hsumm_sq_ci (i : Fin Γ.card) : Summable fun k ↦ ‖coeff_i i k‖ ^ 2 := by
    refine ((WeightedFourierSpace.summable_norm_coeff_sq f).mul_right
      (((Γ.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    dsimp only [coeff_i]; split_ifs
    · rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_e_coord k i) 2)
        (sq_nonneg _)
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hcard_le : (Γ.card : ℝ) ≤ (maxFiberLength d α γ N g M : ℝ) := by
    exact_mod_cast card_residueFiber_le_maxFiberLength r
  rw [hint_eq, ← Summable.tsum_finsetSum fun i _ ↦ hsumm_sq_ci i, ← tsum_mul_left]
  refine (summable_sum fun i _ ↦ hsumm_sq_ci i).tsum_le_tsum (fun k ↦ ?_) ?_
  · dsimp only [coeff_i]
    split_ifs
    · calc
        ∑ i : Fin Γ.card, ‖f.coeff k * fiberErrorVec Γ hΓ y k i‖ ^ 2
            = ‖f.coeff k‖ ^ 2 * ∑ i : Fin Γ.card, ‖fiberErrorVec Γ hΓ y k i‖ ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, mul_pow]
        _ = ‖f.coeff k‖ ^ 2 * ‖WithLp.toLp 2 (fiberErrorVec Γ hΓ y k)‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
        _ ≤ ‖f.coeff k‖ ^ 2 * ((Γ.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (norm_fiberErrorVec_le Γ hΓ y k hGinv) 2)
                (sq_nonneg _)
        _ = (Γ.card : ℝ) ^ 3 * ‖f.coeff k‖ ^ 2 := by
              rw [← Real.rpow_natCast ((Γ.card : ℝ) ^ ((3 : ℝ) / 2)) 2,
                ← Real.rpow_mul (Nat.cast_nonneg _),
                show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, mul_comm]
        _ ≤ (maxFiberLength d α γ N g M : ℝ) ^ 3 * ‖f.coeff k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 3) (sq_nonneg _)
    · simp
  · refine ((WeightedFourierSpace.summable_norm_coeff_sq f).mul_left
      ((maxFiberLength d α γ N g M : ℝ) ^ 3)).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [mul_zero]; positivity

/-- Mean-square `L_2` error bound for `approxAlgRand` (L1284). -/
theorem integral_norm_toL2_sub_approxAlgRand_sq_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) {M : ℝ} (hM : 0 < M)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (hGood : GoodShifts d α γ N g M hR y) (f : KorobovSpace d α γ) :
    ∫ Δ : UnitAddTorus (Fin d),
        ‖WeightedFourierSpace.toL2 f -
          WeightedFourierSpace.toL2 (approxAlgRand d α γ N g M hR y Δ f)‖ ^ 2 ∂volume ≤
      ‖f‖ ^ 2 / M ^ 2 * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) := by
  have hr_pos : ∀ k, 0 < korobovSqWeight α γ k := Fact.out
  let R₀ := maxFiberLength d α γ N g M
  let tailSq : ℝ := ∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else ‖f.coeff k‖ ^ 2
  have htail_le : tailSq ≤ ‖f‖ ^ 2 / M ^ 2 := by
    have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hM
    rw [le_div_iff₀ hM2pos, WeightedFourierSpace.norm_sq_eq_tsum, ← tsum_mul_right]
    refine ((WeightedFourierSpace.summable_norm_coeff_sq f).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp)).mul_right (M ^ 2)
      |>.tsum_le_tsum (fun k ↦ ?_) f.summable_weighted_sq
    by_cases hk : k ∈ hypCross d α γ M
    · simp only [hk, ↓reduceIte, zero_mul]
      exact mul_nonneg (hr_pos k).le (sq_nonneg _)
    · simp only [hk, ↓reduceIte]
      have hge : M ≤ rWeight α γ k := not_lt.mp ((mem_hypCross hα hγ).not.mp hk)
      rw [korobovSqWeight_eq_sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le hge 2) (sq_nonneg _)
  have hpw_L2 (Δ : UnitAddTorus (Fin d)) :
      ‖WeightedFourierSpace.toL2 f -
          WeightedFourierSpace.toL2 (approxAlgRand d α γ N g M hR y Δ f)‖ ^ 2 =
        (∑ r ∈ fiberResidues d α γ N g M,
          let Γ := residueFiber d α γ N g M r
          let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
          ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ -
            fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2) + tailSq := by
    rw [← map_sub, WeightedFourierSpace.norm_toL2_sq_eq_tsum]
    have hsplit : (fun k : Fin d → ℤ ↦ ‖(f - approxAlgRand d α γ N g M hR y Δ f).coeff k‖ ^ 2) =
        fun k ↦ (if k ∈ hypCross d α γ M then
            ‖f.coeff k - recoveredCoeff α γ N g M hR y Δ f k‖ ^ 2 else 0) +
          (if k ∈ hypCross d α γ M then 0 else ‖f.coeff k‖ ^ 2) := by
      ext k
      rw [WeightedFourierSpace.coeff_sub, coeff_approxAlgRand]
      by_cases hk : k ∈ hypCross d α γ M
      · simp [hk]
      · simp [hk]
    rw [hsplit, Summable.tsum_add
      (summable_of_ne_finset_zero (s := hypCross d α γ M) fun k hk ↦ by simp [hk])
      ((WeightedFourierSpace.summable_norm_coeff_sq f).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp))]
    congr 1
    have htsum_A : (∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then
        ‖f.coeff k - recoveredCoeff α γ N g M hR y Δ f k‖ ^ 2 else 0) =
        ∑ k ∈ hypCross d α γ M, ‖f.coeff k - recoveredCoeff α γ N g M hR y Δ f k‖ ^ 2 :=
      (tsum_eq_sum (s := hypCross d α γ M) fun k hk ↦ by simp [hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    rw [htsum_A]
    conv_lhs =>
      rw [← biUnion_residueFiber d α γ N g M, Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦
        pairwiseDisjoint_residueFiber d α γ N g M (Set.mem_univ r₁) (Set.mem_univ r₂) hne]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    rw [PiLp.norm_sq_eq_of_L2]
    have h2 : ∑ i : Fin Γ.card, ‖f.coeff (fiberEnum Γ i).1 -
          recoveredCoeff α γ N g M hR y Δ f (fiberEnum Γ i).1‖ ^ 2 =
        ∑ k ∈ Γ, ‖f.coeff k - recoveredCoeff α γ N g M hR y Δ f k‖ ^ 2 :=
      (Fintype.sum_equiv (fiberEnum Γ) _
        (fun x : Γ ↦ ‖f.coeff x.1 - recoveredCoeff α γ N g M hR y Δ f x.1‖ ^ 2)
        fun _ ↦ rfl).trans
        (Finset.sum_coe_sort Γ fun k ↦ ‖f.coeff k - recoveredCoeff α γ N g M hR y Δ f k‖ ^ 2)
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖f.coeff (fiberEnum Γ i).1 - recoveredCoeff α γ N g M hR y Δ f (fiberEnum Γ i).1‖ ^ 2 =
      ‖fiberCoeffRand N g f Γ hΓ y Δ i - f.coeff (fiberEnum Γ i).1‖ ^ 2
    rw [recoveredCoeff_fiberEnum hR y Δ f r i, norm_sub_rev]
  have hint_fiber (r : ZMod N) :
      Integrable (fun Δ : UnitAddTorus (Fin d) ↦
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
        ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ -
          fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2) volume := by
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    have hcont_q : Continuous fun Δ : UnitAddTorus (Fin d) ↦ algFiberRHSVec N g f Γ hΓ y Δ := by
      refine continuous_pi fun ⟨m, s⟩ ↦ ?_
      simp only [algFiberRHSVec_apply, discreteFourierCoeff_def]
      refine continuous_const.mul (continuous_finsetSum _ fun n _ ↦ ?_)
      exact ((WeightedFourierSpace.continuous_evalFun f).comp
        (continuous_const.add (continuous_const.add continuous_id))).mul continuous_const
    have hcont_Dinv : Continuous fun Δ : UnitAddTorus (Fin d) ↦ (shiftDiagMatrix Γ Δ)⁻¹ := by
      have heq : (fun Δ : UnitAddTorus (Fin d) ↦ (shiftDiagMatrix Γ Δ)⁻¹) =
          fun Δ ↦ Matrix.diagonal fun i ↦ UnitAddTorus.mFourier (-(fiberEnum Γ i).1) Δ := by
        ext Δ i j
        rw [shiftDiagMatrix_inv_eq_conjTranspose, shiftDiagMatrix_conjTranspose]
      rw [heq]
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using (UnitAddTorus.mFourier (-(fiberEnum Γ i).1)).continuous
      · simp [hij, continuous_const]
    have hcont_fc : Continuous fun Δ : UnitAddTorus (Fin d) ↦ fiberCoeffRand N g f Γ hΓ y Δ := by
      refine continuous_pi fun i ↦ ?_
      simp only [fiberCoeffRand_def, Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp ((continuous_apply i).comp
        hcont_Dinv)).mul (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun ms _ ↦ continuous_const.mul
          ((continuous_apply ms).comp hcont_q)))
    have hcont_sq : Continuous fun Δ : UnitAddTorus (Fin d) ↦
        ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ -
          fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2 := by
      simp_rw [PiLp.norm_sq_eq_of_L2]
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact (((continuous_apply i).comp hcont_fc).sub continuous_const).norm.pow 2
    exact hcont_sq.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_tail :
      ∑ r ∈ fiberResidues d α γ N g M,
        (∑' k : Fin d → ℤ,
          if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then ‖f.coeff k‖ ^ 2 else 0) ≤
        tailSq := by
    have hsumm_r (r : ZMod N) : Summable fun k : Fin d → ℤ ↦
        if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then ‖f.coeff k‖ ^ 2 else 0 :=
      (WeightedFourierSpace.summable_norm_coeff_sq f).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp)
    rw [← Summable.tsum_finsetSum fun r _ ↦ hsumm_r r]
    refine (summable_sum fun r _ ↦ hsumm_r r).tsum_le_tsum (fun k ↦ ?_)
      ((WeightedFourierSpace.summable_norm_coeff_sq f).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp))
    by_cases hk : k ∈ hypCross d α γ M
    · simp [hk]
    · by_cases hrmem : (QMC.intDot k g : ZMod N) ∈ fiberResidues d α γ N g M
      · rw [Finset.sum_eq_single (QMC.intDot k g : ZMod N)]
        · simp [hk]
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hrmem h
      · rw [Finset.sum_eq_zero fun r hr ↦ by
          have hne : (QMC.intDot k g : ZMod N) ≠ r := fun heq ↦ hrmem (heq ▸ hr)
          simp [hne]]
        simp [hk]
  simp_rw [hpw_L2]
  rw [integral_add (integrable_finsetSum _ fun r _ ↦ hint_fiber r) (integrable_const _),
    integral_finsetSum _ fun r _ ↦ hint_fiber r, integral_const, MeasureTheory.probReal_univ,
    one_smul]
  calc
    (∑ r ∈ fiberResidues d α γ N g M,
        ∫ Δ : UnitAddTorus (Fin d),
          let Γ := residueFiber d α γ N g M r
          let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
          ‖WithLp.toLp 2 (fiberCoeffRand N g f Γ hΓ y Δ -
            fun i ↦ f.coeff (fiberEnum Γ i).1)‖ ^ 2 ∂volume) + tailSq
        ≤ (∑ r ∈ fiberResidues d α γ N g M, (R₀ : ℝ) ^ 3 *
            ∑' k : Fin d → ℤ,
              if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
                ‖f.coeff k‖ ^ 2 else 0) + tailSq :=
          add_le_add (Finset.sum_le_sum fun r hr ↦
            integral_norm_fiberCoeffRand_sub_sq_le hN g M hR y hGood f hr) le_rfl
    _ = (R₀ : ℝ) ^ 3 * (∑ r ∈ fiberResidues d α γ N g M,
            ∑' k : Fin d → ℤ,
              if (QMC.intDot k g : ZMod N) = r ∧ k ∉ hypCross d α γ M then
                ‖f.coeff k‖ ^ 2 else 0) + tailSq := by rw [← Finset.mul_sum]
    _ ≤ (R₀ : ℝ) ^ 3 * tailSq + tailSq :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_tail (by positivity)) le_rfl
    _ = tailSq * (1 + (R₀ : ℝ) ^ 3) := by ring
    _ ≤ ‖f‖ ^ 2 / M ^ 2 * (1 + (R₀ : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right htail_le (by positivity)

/-- Finite-`N` randomized `L_2` error bound (L1288):
`e_2^{ran} ≤ √(1 + R^3) / M`. -/
theorem randCaseL2Error_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) {M : ℝ} (hM : 0 < M)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d))
    (hGood : GoodShifts d α γ N g M hR y) :
    randCaseL2Error (d := d) (α := α) (γ := γ) N g M hR y ≤
      Real.sqrt (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) / M := by
  rw [randCaseL2Error_def]
  have hne : {t : ℝ | ∃ f : KorobovSpace d α γ, ‖f‖ ≤ 1 ∧
      t = Real.sqrt (∫ Δ : UnitAddTorus (Fin d),
        ‖WeightedFourierSpace.toL2 f -
          WeightedFourierSpace.toL2 (approxAlgRand d α γ N g M hR y Δ f)‖ ^ 2)}.Nonempty :=
    ⟨_, 0, by simp, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  have h1 := integral_norm_toL2_sub_approxAlgRand_sq_le hα hγ hN g hM hR y hGood f
  have h2 : ‖f‖ ^ 2 / M ^ 2 * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) ≤
      (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) / M ^ 2 := by
    have hf2 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    have hdiv : ‖f‖ ^ 2 / M ^ 2 ≤ 1 / M ^ 2 :=
      div_le_div_of_nonneg_right hf2 (sq_nonneg M)
    calc
      ‖f‖ ^ 2 / M ^ 2 * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3)
          ≤ 1 / M ^ 2 * (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) / M ^ 2 := by ring
  calc
    Real.sqrt (∫ Δ : UnitAddTorus (Fin d),
        ‖WeightedFourierSpace.toL2 f -
          WeightedFourierSpace.toL2 (approxAlgRand d α γ N g M hR y Δ f)‖ ^ 2)
        ≤ Real.sqrt ((1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) / M ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans h2)
    _ = Real.sqrt (1 + (maxFiberLength d α γ N g M : ℝ) ^ 3) / M := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hM.le]

end Papers.arxiv_2511_09071
