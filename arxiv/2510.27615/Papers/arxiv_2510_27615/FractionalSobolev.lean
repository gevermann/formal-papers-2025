module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2510_27615.FractionalSobolevEval

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Smooth $H^\sigma$ Multiplier Estimates and Lipschitz Counterexample

This module builds on `Papers.«arxiv-2510.27615».FractionalSobolevEval` to establish:
1. Smooth $H^\sigma$-multiplier operators (`mulModeOp`, `mulSmoothFracSobolev`,
   `norm_mulSmoothFracSobolev_le`, and `norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le`)
   showing how smooth nonlinearities $F \circ \mathcal{P}_K \mu$ act continuously on $H^\sigma$
   with explicit constants.
2. An explicit counterexample (`not_mem_fracSobolev_two_lipschitz_comp_trigPoly`) proving that mere
   boundedness and Lipschitz continuity do not preserve $H^2(\mathbb{T}^1)$ regularity even on
   pure trigonometric polynomials, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.27615».mulModeOp`, `Papers.«arxiv-2510.27615».mulSmoothFracSobolev`,
  `Papers.«arxiv-2510.27615».norm_mulSmoothFracSobolev_le`, and
  `Papers.«arxiv-2510.27615».norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le`: $H^\sigma$
  multiplier operator bounds for smooth periodic functions and smooth compositions with
  $\mathcal{P}_K \mu$.
* `Papers.«arxiv-2510.27615».not_mem_fracSobolev_two_lipschitz_comp_trigPoly`: bounded Lipschitz
  composition counterexample in $H^2(\mathbb{T}^1)$.

## Source correspondence

* Section 3 (`prop:u_K_mu`, `prop:u_u_K`, and surrounding energy estimates in `arXiv:2510.27615v3`).

## Formalization notes

* See `Papers/arxiv-2510.27615/README.md (## Formalization Notes)` for why Section 3 $H^{s-1}$
  multiplier bounds require smoothness of $a, r$ beyond boundedness and Lipschitz continuity
  (`not_mem_fracSobolev_two_lipschitz_comp_trigPoly`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 5. Agmon $C^0$/$C^1$ Evaluation Embeddings, Smooth Multiplier Bounds, and Counterexample -/

section EvaluationAndMultipliers

private theorem mulMode_summable_and_norm {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (l : Fin d → ℤ)
    (w : TorusFracSobolev d σ) :
    Summable (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ σ * (∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m) ^ 2) ∧
    ∀ F : Finset (Fin d → ℤ),
      ∑ k ∈ F, torusModeWeight k ^ σ * (∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m) ^ 2 ≤
        ((2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖) ^ 2 := by
  classical
  have hw_nonneg (k : Fin d → ℤ) (r : ℝ) : 0 ≤ torusModeWeight k ^ r :=
    (torusModeWeight_rpow_pos r k).le
  have h2_nonneg (r : ℝ) : 0 ≤ (2 : ℝ) ^ r := Real.rpow_nonneg zero_le_two r
  let K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k m ↦
    torusModeWeight k ^ (σ / 2) * |mulCoeff l m k| * torusModeWeight m ^ (-σ / 2)
  have hK_nonneg (k m : Fin d → ℤ) : 0 ≤ K k m := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (hw_nonneg k _) (abs_nonneg _)) (hw_nonneg m _)
  have hK_le (k m : Fin d → ℤ) :
      K k m ≤ (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * |mulCoeff l m k| := by
    by_cases hkm : k ∈ modeBox l m
    · have hw := torusModeWeight_le_of_mem_modeBox hkm
      have hw' : torusModeWeight k ^ (σ / 2) ≤
          (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * torusModeWeight m ^ (σ / 2) := by
        calc torusModeWeight k ^ (σ / 2)
            ≤ (2 * torusModeWeight l * torusModeWeight m) ^ (σ / 2) :=
              Real.rpow_le_rpow (torusModeWeight_pos k).le hw (by positivity)
          _ = (2 * torusModeWeight l) ^ (σ / 2) * torusModeWeight m ^ (σ / 2) :=
              Real.mul_rpow (mul_nonneg zero_le_two (torusModeWeight_pos l).le)
                (torusModeWeight_pos m).le
          _ = (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * torusModeWeight m ^ (σ / 2) := by
              rw [Real.mul_rpow zero_le_two (torusModeWeight_pos l).le]
      have hpos : torusModeWeight m ^ (σ / 2) * torusModeWeight m ^ (-σ / 2) = 1 := by
        rw [← Real.rpow_add (torusModeWeight_pos m), show σ / 2 + -σ / 2 = 0 by ring,
          Real.rpow_zero]
      calc K k m
          = (torusModeWeight k ^ (σ / 2) * torusModeWeight m ^ (-σ / 2)) * |mulCoeff l m k| := by
            dsimp [K]; ring
        _ ≤ ((2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * torusModeWeight m ^ (σ / 2) *
              torusModeWeight m ^ (-σ / 2)) * |mulCoeff l m k| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw'
              (torusModeWeight_rpow_pos _ m).le) (abs_nonneg _)
        _ = (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * |mulCoeff l m k| := by
            rw [mul_assoc ((2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2)), hpos, mul_one]
    · have h0 : mulCoeff l m k = 0 := mulCoeff_eq_zero_of_not_mem hkm
      simp [K, h0]
  let C : ℝ := (2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2)
  have hC_nonneg : 0 ≤ C := mul_nonneg (h2_nonneg _) (hw_nonneg l _)
  have hC_eq : C = (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * (2 : ℝ) ^ d := by
    dsimp [C]; rw [Real.rpow_add zero_lt_two, Real.rpow_natCast]; ring
  have hrow (k : Fin d → ℤ) : ∑ m ∈ modeBox l k, K k m ≤ C := by
    calc ∑ m ∈ modeBox l k, K k m
        ≤ ∑ m ∈ modeBox l k,
            (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * |mulCoeff l m k| :=
          Finset.sum_le_sum fun m _ ↦ hK_le k m
      _ = (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) *
            ∑ m ∈ modeBox l k, |mulCoeff l k m| := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ by rw [mulCoeff_comm_mk]
      _ ≤ (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (sum_abs_mulCoeff_le l k)
            (mul_nonneg (h2_nonneg _) (hw_nonneg l _))
      _ = C := hC_eq.symm
  have hcol (m : Fin d → ℤ) (F : Finset (Fin d → ℤ)) : ∑ k ∈ F, K k m ≤ C := by
    calc ∑ k ∈ F, K k m
        = ∑ k ∈ F ∩ modeBox l m, K k m := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun k hk hnot ↦ ?_
          have hnm : k ∉ modeBox l m := fun hm ↦ hnot (Finset.mem_inter.2 ⟨hk, hm⟩)
          simp [K, mulCoeff_eq_zero_of_not_mem hnm]
      _ ≤ ∑ k ∈ modeBox l m, K k m :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ hK_nonneg _ _
      _ ≤ ∑ k ∈ modeBox l m,
            (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) * |mulCoeff l m k| :=
          Finset.sum_le_sum fun k _ ↦ hK_le k m
      _ = (2 : ℝ) ^ (σ / 2) * torusModeWeight l ^ (σ / 2) *
            ∑ k ∈ modeBox l m, |mulCoeff l m k| := by rw [← Finset.mul_sum]
      _ ≤ C := hC_eq ▸ mul_le_mul_of_nonneg_left (sum_abs_mulCoeff_le l m)
            (mul_nonneg (h2_nonneg _) (hw_nonneg l _))
  have hbound : ∀ F : Finset (Fin d → ℤ),
      ∑ k ∈ F, torusModeWeight k ^ σ * (∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m) ^ 2 ≤
        (C * ‖w‖) ^ 2 := fun F ↦ by
    let MF : Finset (Fin d → ℤ) := F.biUnion (modeBox l)
    have hterm (k : Fin d → ℤ) :
        torusModeWeight k ^ σ * (∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m) ^ 2 ≤
          C * ∑ m ∈ modeBox l k, K k m * (torusModeWeight m ^ σ * (w.coeff m) ^ 2) := by
      have habs : torusModeWeight k ^ (σ / 2) *
          |∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m| ≤
          ∑ m ∈ modeBox l k,
            Real.sqrt (K k m) *
              (Real.sqrt (K k m) * (torusModeWeight m ^ (σ / 2) * |w.coeff m|)) := by
        calc torusModeWeight k ^ (σ / 2) *
              |∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m|
            ≤ torusModeWeight k ^ (σ / 2) *
                ∑ m ∈ modeBox l k, |mulCoeff l m k| * |w.coeff m| := by
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
                (torusModeWeight_rpow_pos _ k).le
              refine Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
          _ = ∑ m ∈ modeBox l k,
                torusModeWeight k ^ (σ / 2) * |mulCoeff l m k| * |w.coeff m| := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ m ∈ modeBox l k,
                Real.sqrt (K k m) *
                  (Real.sqrt (K k m) * (torusModeWeight m ^ (σ / 2) * |w.coeff m|)) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← mul_assoc, Real.mul_self_sqrt (hK_nonneg k m)]
              dsimp [K]
              have hpm : torusModeWeight m ^ (-σ / 2) * torusModeWeight m ^ (σ / 2) = 1 := by
                rw [← Real.rpow_add (torusModeWeight_pos m), show -σ / 2 + σ / 2 = 0 by ring,
                  Real.rpow_zero]
              calc torusModeWeight k ^ (σ / 2) * |mulCoeff l m k| * |w.coeff m|
                  = torusModeWeight k ^ (σ / 2) * |mulCoeff l m k| *
                      (torusModeWeight m ^ (-σ / 2) * torusModeWeight m ^ (σ / 2)) *
                        |w.coeff m| := by
                    rw [hpm, mul_one]
                _ = _ := by ring
      have hcs : (∑ m ∈ modeBox l k,
            Real.sqrt (K k m) *
              (Real.sqrt (K k m) * (torusModeWeight m ^ (σ / 2) * |w.coeff m|))) ^ 2 ≤
            (∑ m ∈ modeBox l k, K k m) *
              (∑ m ∈ modeBox l k, K k m * (torusModeWeight m ^ σ * (w.coeff m) ^ 2)) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (modeBox l k)
          (fun m ↦ Real.sqrt (K k m))
          (fun m ↦ Real.sqrt (K k m) * (torusModeWeight m ^ (σ / 2) * |w.coeff m|))
        refine h.trans_eq ?_
        congr 1
        · exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hK_nonneg k m)
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hK_nonneg k m), mul_pow, sq_abs,
            ← Real.rpow_natCast (torusModeWeight m ^ (σ / 2)) 2,
            ← Real.rpow_mul (torusModeWeight_pos m).le,
            show σ / 2 * (2 : ℕ) = σ by push_cast; ring]
      have hsq_lhs : torusModeWeight k ^ σ * (∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m) ^ 2 =
          (torusModeWeight k ^ (σ / 2) * |∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m|) ^ 2 := by
        rw [mul_pow, sq_abs, ← Real.rpow_natCast (torusModeWeight k ^ (σ / 2)) 2,
          ← Real.rpow_mul (torusModeWeight_pos k).le]
        congr 2; push_cast; ring
      rw [hsq_lhs]
      have hpow2 : (torusModeWeight k ^ (σ / 2) *
            |∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m|) ^ 2 ≤
          (∑ m ∈ modeBox l k, Real.sqrt (K k m) *
            (Real.sqrt (K k m) * (torusModeWeight m ^ (σ / 2) * |w.coeff m|))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (torusModeWeight_rpow_pos _ k).le (abs_nonneg _)) habs 2
      refine hpow2.trans (hcs.trans ?_)
      exact mul_le_mul_of_nonneg_right (hrow k) (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hK_nonneg k m) (mul_nonneg (torusModeWeight_rpow_pos σ m).le (sq_nonneg _)))
    calc ∑ k ∈ F, torusModeWeight k ^ σ * (∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m) ^ 2
        ≤ ∑ k ∈ F, C * ∑ m ∈ modeBox l k, K k m * (torusModeWeight m ^ σ * (w.coeff m) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = C * ∑ k ∈ F, ∑ m ∈ modeBox l k, K k m * (torusModeWeight m ^ σ * (w.coeff m) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ C * ∑ k ∈ F, ∑ m ∈ MF, K k m * (torusModeWeight m ^ σ * (w.coeff m) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hC_nonneg
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem _ hk)
            fun m _ _ ↦ mul_nonneg (hK_nonneg k m)
              (mul_nonneg (torusModeWeight_rpow_pos σ m).le (sq_nonneg _))
      _ = C * ∑ m ∈ MF, (∑ k ∈ F, K k m) * (torusModeWeight m ^ σ * (w.coeff m) ^ 2) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
      _ ≤ C * ∑ m ∈ MF, C * (torusModeWeight m ^ σ * (w.coeff m) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hC_nonneg
          exact mul_le_mul_of_nonneg_right (hcol m F)
            (mul_nonneg (torusModeWeight_rpow_pos σ m).le (sq_nonneg _))
      _ = C ^ 2 * ∑ m ∈ MF, torusModeWeight m ^ σ * (w.coeff m) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C ^ 2 * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [TorusFracSobolev.norm_sq_eq_tsum]
          exact w.summable_sq.sum_le_tsum MF fun m _ ↦
            mul_nonneg (torusModeWeight_rpow_pos σ m).le (sq_nonneg _)
      _ = (C * ‖w‖) ^ 2 := by ring
  refine ⟨summable_of_sum_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos σ k).le (sq_nonneg _))
    hbound, hbound⟩

/-- Single-mode multiplication operator `w ↦ realTrigProd l * w` on `TorusFracSobolev d σ`
(`0 ≤ σ`). -/
def mulModeOp {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (l : Fin d → ℤ) :
    TorusFracSobolev d σ →L[ℝ] TorusFracSobolev d σ :=
  LinearMap.mkContinuous
    { toFun w :=
        { coeff k := ∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m
          summable_sq := (mulMode_summable_and_norm hσ l w).1 }
      map_add' u v := by
        ext k; simp only [TorusFracSobolev.add_coeff, mul_add, Finset.sum_add_distrib]
      map_smul' c u := by
        ext k
        simp only [RingHom.id_apply, TorusFracSobolev.smul_coeff, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring }
    ((2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2)) fun w ↦ by
      let w' : TorusFracSobolev d σ :=
        { coeff k := ∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m
          summable_sq := (mulMode_summable_and_norm hσ l w).1 }
      change ‖w'‖ ≤ (2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖
      have hsq : ‖w'‖ ^ 2 ≤ ((2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖) ^ 2 := by
        rw [TorusFracSobolev.norm_sq_eq_tsum]
        exact (mulMode_summable_and_norm hσ l w).1.tsum_le_of_sum_le
          (mulMode_summable_and_norm hσ l w).2
      have hnonneg : 0 ≤ (2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _) (torusModeWeight_rpow_pos _ l).le
      exact (sq_le_sq₀ (norm_nonneg w') (mul_nonneg hnonneg (norm_nonneg w))).1 hsq

/-- Fourier coefficient formula for `mulModeOp hσ l w`. -/
@[simp, grind =] theorem mulModeOp_coeff {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (l : Fin d → ℤ)
    (w : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    (mulModeOp hσ l w).coeff k = ∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m := by rfl

/-- Exact Schur operator bound on `mulModeOp`:
`‖mulModeOp hσ l w‖ ≤ 2^(σ/2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖`. -/
theorem norm_mulModeOp_le {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (l : Fin d → ℤ)
    (w : TorusFracSobolev d σ) :
    ‖mulModeOp hσ l w‖ ≤ (2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖ := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (torusModeWeight_rpow_pos _ l).le
  exact ((mulModeOp hσ l).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hnonneg _) (norm_nonneg w))

/-- Realization of `mulModeOp hσ l w` in `L^2` agrees a.e. with `realTrigProd l * w`. -/
theorem fracSobolevToL2_mulModeOp {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (l : Fin d → ℤ)
    (w : TorusFracSobolev d σ) :
    (fracSobolevToL2 hσ (mulModeOp hσ l w) : Torus2Pi d → ℝ) =ᵐ[torusMeasure d]
      fun x ↦ realTrigProd l x * fracSobolevToL2 hσ w x := by
  have hmem : MemLp (fun x : Torus2Pi d ↦ realTrigProd l x * fracSobolevToL2 hσ w x) 2
      (torusMeasure d) :=
    (Lp.memLp (fracSobolevToL2 hσ w)).of_le_mul
      ((continuous_realTrigProd l).aestronglyMeasurable.mul
        (Lp.memLp (fracSobolevToL2 hσ w)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_realTrigProd_le_one l x))
  have heq : fracSobolevToL2 hσ (mulModeOp hσ l w) =
      hmem.toLp (fun x ↦ realTrigProd l x * fracSobolevToL2 hσ w x) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_cubeTrigCoeff_eq_zero fun k ↦ ?_
    rw [cubeTrigCoeff_congr_ae (Lp.coeFn_sub _ _), cubeTrigCoeff_def]
    simp_rw [Pi.sub_apply]
    have h1 := integrable_mul_realTrigProd
      ((Lp.memLp (fracSobolevToL2 hσ (mulModeOp hσ l w))).integrable one_le_two) k
    have h2 := integrable_mul_realTrigProd
      ((Lp.memLp (hmem.toLp (fun x ↦ realTrigProd l x * fracSobolevToL2 hσ w x))).integrable
        one_le_two) k
    rw [show (fun x : Torus2Pi d ↦
          ((fracSobolevToL2 hσ (mulModeOp hσ l w) : Torus2Pi d → ℝ) x -
            (hmem.toLp (fun y ↦ realTrigProd l y * fracSobolevToL2 hσ w y) : Torus2Pi d → ℝ) x) *
            realTrigProd k x) =
        fun x ↦ (fracSobolevToL2 hσ (mulModeOp hσ l w) : Torus2Pi d → ℝ) x * realTrigProd k x -
          (hmem.toLp (fun y ↦ realTrigProd l y * fracSobolevToL2 hσ w y) : Torus2Pi d → ℝ) x *
            realTrigProd k x from funext fun _ ↦ sub_mul _ _ _,
      integral_sub h1 h2, ← cubeTrigCoeff_def, ← cubeTrigCoeff_def,
      cubeTrigCoeff_fracSobolevToL2, mulModeOp_coeff,
      cubeTrigCoeff_congr_ae hmem.coeFn_toLp, cubeTrigCoeff_def]
    have hpt : (fun x : Torus2Pi d ↦
          realTrigProd l x * (fracSobolevToL2 hσ w : Torus2Pi d → ℝ) x * realTrigProd k x) =
        fun x ↦ ∑ m ∈ modeBox l k, mulCoeff l k m *
          ((fracSobolevToL2 hσ w : Torus2Pi d → ℝ) x * realTrigProd m x) := by
      ext x
      rw [mul_assoc, mul_comm (fracSobolevToL2 hσ w x), ← mul_assoc, realTrigProd_mul_eq_sum l k x,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hint : ∀ m ∈ modeBox l k, Integrable
        (fun x : Torus2Pi d ↦
          mulCoeff l k m * ((fracSobolevToL2 hσ w : Torus2Pi d → ℝ) x * realTrigProd m x))
        (torusMeasure d) := fun m _ ↦
      (integrable_mul_realTrigProd ((Lp.memLp (fracSobolevToL2 hσ w)).integrable one_le_two)
        m).const_mul _
    rw [hpt, integral_finsetSum _ hint]
    have hrhs : ∑ m ∈ modeBox l k, ∫ x : Torus2Pi d,
          mulCoeff l k m * ((fracSobolevToL2 hσ w : Torus2Pi d → ℝ) x * realTrigProd m x)
            ∂torusMeasure d = ∑ m ∈ modeBox l k, mulCoeff l m k * w.coeff m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_const_mul, ← cubeTrigCoeff_def, cubeTrigCoeff_fracSobolevToL2, mulCoeff_comm_mk]
    rw [hrhs, sub_self]
  exact heq ▸ hmem.coeFn_toLp

/-- Quantitative summability and Sobolev Cauchy–Schwarz bound on weighted Fourier coefficients of
`g ∈ C^{2q}` when `(d : ℝ) / 2 + σ < 2 * q`. -/
theorem summable_torusModeWeight_half_mul_abs_cubeTrigCoeff {d q : ℕ} {σ : ℝ}
    {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) :
    Summable (fun l : Fin d → ℤ ↦ torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l|) ∧
    ∑' l : Fin d → ℤ, torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l| ≤
      Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
        ‖smoothToFracSobolev hg‖ := by
  have hdiff : (d : ℝ) / 2 < 2 * (q : ℝ) - σ := by linarith
  have hsum_neg := summable_torusModeWeight_neg_rpow hdiff
  have hle_fin : ∀ F : Finset (Fin d → ℤ),
      ∑ l ∈ F, torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l| ≤
        Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
          ‖smoothToFracSobolev hg‖ := fun F ↦ by
    have hsplit (l : Fin d → ℤ) :
        torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l| =
          torusModeWeight l ^ (-(2 * (q : ℝ) - σ) / 2) *
            (torusModeWeight l ^ (q : ℝ) * |cubeTrigCoeff g l|) := by
      calc torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l|
          = (torusModeWeight l ^ (-(2 * (q : ℝ) - σ) / 2) * torusModeWeight l ^ (q : ℝ)) *
              |cubeTrigCoeff g l| := by
            rw [← Real.rpow_add (torusModeWeight_pos l)]
            congr 2; ring
        _ = _ := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun l ↦ torusModeWeight l ^ (-(2 * (q : ℝ) - σ) / 2))
      (fun l ↦ torusModeWeight l ^ (q : ℝ) * |cubeTrigCoeff g l|)
    simp_rw [← hsplit] at hcs
    have hs1 : ∑ l ∈ F, (torusModeWeight l ^ (-(2 * (q : ℝ) - σ) / 2)) ^ 2 ≤
        ∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ)) := by
      have hsq : ∀ l : Fin d → ℤ,
          (torusModeWeight l ^ (-(2 * (q : ℝ) - σ) / 2)) ^ 2 =
            torusModeWeight l ^ (-(2 * (q : ℝ) - σ)) := fun l ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (torusModeWeight_pos l).le]; congr 1; ring
      simp_rw [hsq]
      exact hsum_neg.sum_le_tsum F fun l _ ↦ (torusModeWeight_rpow_pos _ l).le
    have hs2 : ∑ l ∈ F, (torusModeWeight l ^ (q : ℝ) * |cubeTrigCoeff g l|) ^ 2 ≤
        ‖smoothToFracSobolev hg‖ ^ 2 := by
      have hsq : ∀ l : Fin d → ℤ,
          (torusModeWeight l ^ (q : ℝ) * |cubeTrigCoeff g l|) ^ 2 =
            torusModeWeight l ^ ((2 * q : ℕ) : ℝ) * ((smoothToFracSobolev hg).coeff l) ^ 2 :=
        fun l ↦ by
          rw [mul_pow, sq_abs, smoothToFracSobolev_coeff, ← Real.rpow_natCast,
            ← Real.rpow_mul (torusModeWeight_pos l).le]
          congr 2; push_cast; ring
      simp_rw [hsq]
      rw [TorusFracSobolev.norm_sq_eq_tsum]
      exact (smoothToFracSobolev hg).summable_sq.sum_le_tsum F fun l _ ↦
        mul_nonneg (torusModeWeight_rpow_pos _ l).le (sq_nonneg _)
    have hprod_sq :
        (∑ l ∈ F, torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l|) ^ 2 ≤
          (Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
            ‖smoothToFracSobolev hg‖) ^ 2 := by
      calc (∑ l ∈ F, torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l|) ^ 2
          ≤ (∑ l ∈ F, (torusModeWeight l ^ (-(2 * (q : ℝ) - σ) / 2)) ^ 2) *
              (∑ l ∈ F, (torusModeWeight l ^ (q : ℝ) * |cubeTrigCoeff g l|) ^ 2) := hcs
        _ ≤ (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
              ‖smoothToFracSobolev hg‖ ^ 2 :=
            mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (tsum_nonneg fun _ ↦ (torusModeWeight_rpow_pos _ _).le)
        _ = (Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
              ‖smoothToFracSobolev hg‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ (torusModeWeight_rpow_pos _ _).le)]
    exact (sq_le_sq₀
      (Finset.sum_nonneg fun l _ ↦
        mul_nonneg (torusModeWeight_rpow_pos (σ / 2) l).le (abs_nonneg (cubeTrigCoeff g l)))
      (mul_nonneg
        (Real.sqrt_nonneg (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))))
        (norm_nonneg (smoothToFracSobolev hg)))).1 hprod_sq
  have hsum := summable_of_sum_le
    (fun l ↦ mul_nonneg (torusModeWeight_rpow_pos (σ / 2) l).le (abs_nonneg _)) hle_fin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hle_fin⟩

private theorem mulSmooth_norm_summable {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) (w : TorusFracSobolev d σ) :
    Summable fun l : Fin d → ℤ ↦ ‖(cubeTrigCoeff g l) • mulModeOp hσ l w‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    ((summable_torusModeWeight_half_mul_abs_cubeTrigCoeff hg hq).1.mul_left
      ((2 : ℝ) ^ (σ / 2 + d) * ‖w‖))
  rw [norm_smul, Real.norm_eq_abs]
  calc |cubeTrigCoeff g l| * ‖mulModeOp hσ l w‖
      ≤ |cubeTrigCoeff g l| * ((2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (norm_mulModeOp_le hσ l w) (abs_nonneg _)
    _ = (2 : ℝ) ^ (σ / 2 + d) * ‖w‖ * (torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l|) := by
        ring

private theorem mulSmooth_summable {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) (w : TorusFracSobolev d σ) :
    Summable fun l : Fin d → ℤ ↦ (cubeTrigCoeff g l) • mulModeOp hσ l w :=
  Summable.of_norm (mulSmooth_norm_summable hσ hg hq w)

/-- Smooth $H^\sigma$-multiplier operator `w ↦ g * w` on `TorusFracSobolev d σ` for
`0 ≤ σ`, `g ∈ C^{2q}`, and `(d : ℝ) / 2 + σ < 2 * q`. -/
def mulSmoothFracSobolev {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) :
    TorusFracSobolev d σ →L[ℝ] TorusFracSobolev d σ :=
  LinearMap.mkContinuous
    { toFun w := ∑' l : Fin d → ℤ, (cubeTrigCoeff g l) • mulModeOp hσ l w
      map_add' u v := by
        simp_rw [map_add, smul_add]
        exact (mulSmooth_summable hσ hg hq u).tsum_add (mulSmooth_summable hσ hg hq v)
      map_smul' c u := by
        simp_rw [map_smul, smul_comm (cubeTrigCoeff g _) c]
        rw [((mulSmooth_summable hσ hg hq u).hasSum.const_smul c).tsum_eq]
        simp [RingHom.id_apply] }
    ((2 : ℝ) ^ (σ / 2 + d) *
      Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
      ‖smoothToFracSobolev hg‖) fun w ↦ by
      have hnorm : ‖∑' l : Fin d → ℤ, (cubeTrigCoeff g l) • mulModeOp hσ l w‖ ≤
          ∑' l : Fin d → ℤ, ‖(cubeTrigCoeff g l) • mulModeOp hσ l w‖ :=
        norm_tsum_le_tsum_norm (mulSmooth_norm_summable hσ hg hq w)
      have hbd : ∑' l : Fin d → ℤ, ‖(cubeTrigCoeff g l) • mulModeOp hσ l w‖ ≤
          ((2 : ℝ) ^ (σ / 2 + d) * ‖w‖) *
            ∑' l : Fin d → ℤ, torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l| := by
        rw [← tsum_mul_left]
        refine (mulSmooth_norm_summable hσ hg hq w).tsum_le_tsum (fun l ↦ ?_)
          ((summable_torusModeWeight_half_mul_abs_cubeTrigCoeff hg hq).1.mul_left _)
        rw [norm_smul, Real.norm_eq_abs]
        calc |cubeTrigCoeff g l| * ‖mulModeOp hσ l w‖
            ≤ |cubeTrigCoeff g l| * ((2 : ℝ) ^ (σ / 2 + d) * torusModeWeight l ^ (σ / 2) * ‖w‖) :=
              mul_le_mul_of_nonneg_left (norm_mulModeOp_le hσ l w) (abs_nonneg _)
          _ = (2 : ℝ) ^ (σ / 2 + d) * ‖w‖ *
                (torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l|) := by ring
      have hcs := (summable_torusModeWeight_half_mul_abs_cubeTrigCoeff hg hq).2
      have h2_nonneg : 0 ≤ (2 : ℝ) ^ (σ / 2 + d) := Real.rpow_nonneg zero_le_two _
      calc ‖∑' l : Fin d → ℤ, (cubeTrigCoeff g l) • mulModeOp hσ l w‖
          ≤ ((2 : ℝ) ^ (σ / 2 + d) * ‖w‖) *
              ∑' l : Fin d → ℤ, torusModeWeight l ^ (σ / 2) * |cubeTrigCoeff g l| :=
            hnorm.trans hbd
        _ ≤ ((2 : ℝ) ^ (σ / 2 + d) * ‖w‖) *
              (Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
                ‖smoothToFracSobolev hg‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring

/-- Explicit operator norm bound on `mulSmoothFracSobolev`:
`‖mulSmoothFracSobolev hσ hg hq w‖ ≤ 2^(σ/2 + d) * √(∑_l ⟨l⟩^{-(2q-σ)}) * ‖g‖_{H^{2q}} * ‖w‖`. -/
theorem norm_mulSmoothFracSobolev_le {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) (w : TorusFracSobolev d σ) :
    ‖mulSmoothFracSobolev hσ hg hq w‖ ≤
      (2 : ℝ) ^ (σ / 2 + d) *
        Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
        ‖smoothToFracSobolev hg‖ * ‖w‖ := by
  have h2_nonneg : 0 ≤ (2 : ℝ) ^ (σ / 2 + d) := Real.rpow_nonneg zero_le_two _
  exact ((mulSmoothFracSobolev hσ hg hq).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _)
      (norm_nonneg w))

private noncomputable def fracCoeffCLM (d : ℕ) (σ : ℝ) (k : Fin d → ℤ) :
    TorusFracSobolev d σ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun u := u.coeff k
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (torusModeWeight k ^ (-σ / 2)) fun u ↦ by
      rw [Real.norm_eq_abs]; exact TorusFracSobolev.abs_coeff_le u k

/-- Realization of `mulSmoothFracSobolev hσ hg hq w` in `L^2` agrees a.e. with
`fun x ↦ g x * fracSobolevToL2 hσ w x`. -/
theorem fracSobolevToL2_mulSmoothFracSobolev {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) (w : TorusFracSobolev d σ) :
    (fracSobolevToL2 hσ (mulSmoothFracSobolev hσ hg hq w) : Torus2Pi d → ℝ) =ᵐ[torusMeasure d]
      fun x ↦ g x * fracSobolevToL2 hσ w x := by
  obtain ⟨Cg, hCg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hg_mem : MemLp g 2 (torusMeasure d) :=
    MemLp.of_bound hg.continuous.aestronglyMeasurable Cg
      (Eventually.of_forall fun x ↦ hCg x (Set.mem_univ x))
  have hgu_mem : MemLp (fun x : Torus2Pi d ↦ g x * fracSobolevToL2 hσ w x) 2 (torusMeasure d) :=
    (Lp.memLp (fracSobolevToL2 hσ w)).of_le_mul
      (hg.continuous.aestronglyMeasurable.mul
        (Lp.memLp (fracSobolevToL2 hσ w)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using hCg x (Set.mem_univ x)) (abs_nonneg _))
  have heq : fracSobolevToL2 hσ (mulSmoothFracSobolev hσ hg hq w) =
      hgu_mem.toLp (fun x ↦ g x * fracSobolevToL2 hσ w x) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_cubeTrigCoeff_eq_zero fun k ↦ ?_
    rw [cubeTrigCoeff_congr_ae (Lp.coeFn_sub _ _), cubeTrigCoeff_def]
    simp_rw [Pi.sub_apply]
    have h1 := integrable_mul_realTrigProd
      ((Lp.memLp (fracSobolevToL2 hσ (mulSmoothFracSobolev hσ hg hq w))).integrable
        one_le_two) k
    have h2 := integrable_mul_realTrigProd
      ((Lp.memLp (hgu_mem.toLp (fun x ↦ g x * fracSobolevToL2 hσ w x))).integrable one_le_two) k
    rw [show (fun x : Torus2Pi d ↦
          ((fracSobolevToL2 hσ (mulSmoothFracSobolev hσ hg hq w) : Torus2Pi d → ℝ) x -
            (hgu_mem.toLp (fun y ↦ g y * fracSobolevToL2 hσ w y) : Torus2Pi d → ℝ) x) *
            realTrigProd k x) =
        fun x ↦ (fracSobolevToL2 hσ (mulSmoothFracSobolev hσ hg hq w) : Torus2Pi d → ℝ) x *
          realTrigProd k x -
          (hgu_mem.toLp (fun y ↦ g y * fracSobolevToL2 hσ w y) : Torus2Pi d → ℝ) x *
            realTrigProd k x from funext fun _ ↦ sub_mul _ _ _,
      integral_sub h1 h2, ← cubeTrigCoeff_def, ← cubeTrigCoeff_def,
      cubeTrigCoeff_fracSobolevToL2, cubeTrigCoeff_congr_ae hgu_mem.coeFn_toLp]
    have hlhs : (mulSmoothFracSobolev hσ hg hq w).coeff k =
        ∑' l : Fin d → ℤ, cubeTrigCoeff g l * (mulModeOp hσ l w).coeff k := by
      change fracCoeffCLM d σ k (∑' l : Fin d → ℤ, (cubeTrigCoeff g l) • mulModeOp hσ l w) = _
      rw [(fracCoeffCLM d σ k).map_tsum (mulSmooth_summable hσ hg hq w)]
      exact tsum_congr fun l ↦ rfl
    have huk_mem : MemLp (fun x : Torus2Pi d ↦ fracSobolevToL2 hσ w x * realTrigProd k x) 2
        (torusMeasure d) :=
      (Lp.memLp (fracSobolevToL2 hσ w)).of_le_mul
        ((Lp.memLp (fracSobolevToL2 hσ w)).aestronglyMeasurable.mul
          (continuous_realTrigProd k).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_realTrigProd_le_one k x) (abs_nonneg _))
    have hrhs : cubeTrigCoeff (fun x : Torus2Pi d ↦ g x * fracSobolevToL2 hσ w x) k =
        ∑' l : Fin d → ℤ, cubeTrigCoeff g l * (mulModeOp hσ l w).coeff k := by
      rw [cubeTrigCoeff_def]
      simp_rw [mul_assoc]
      rw [← (hasSum_cubeTrigCoeff_mul hg_mem huk_mem).tsum_eq]
      refine tsum_congr fun l ↦ ?_
      congr 1
      have hsub := fracSobolevToL2_mulModeOp hσ l w
      rw [← cubeTrigCoeff_fracSobolevToL2 hσ (mulModeOp hσ l w) k,
        cubeTrigCoeff_congr_ae hsub, cubeTrigCoeff_def, cubeTrigCoeff_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; ring
    rw [hlhs, hrhs, sub_self]
  exact heq ▸ hgu_mem.coeFn_toLp

/-- Pointwise evaluation identity `fracSobolevEval (mulSmoothFracSobolev hσ hg hq w) x =
g x * fracSobolevEval w x` when `(d : ℝ) / 2 < σ`. -/
theorem fracSobolevEval_mulSmoothFracSobolev {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : (d : ℝ) / 2 < σ) {g : Torus2Pi d → ℝ} (hg : TorusContDiff (2 * q : ℕ) g)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) (w : TorusFracSobolev d σ) :
    fracSobolevEval (mulSmoothFracSobolev hσ hg hq w) =
      fun x ↦ g x * fracSobolevEval w x := by
  have hae1 := fracSobolevToL2_ae_eq_fracSobolevEval hσ hs (mulSmoothFracSobolev hσ hg hq w)
  have hae2 := fracSobolevToL2_ae_eq_fracSobolevEval hσ hs w
  have hae_mul : (fracSobolevToL2 hσ (mulSmoothFracSobolev hσ hg hq w) : Torus2Pi d → ℝ)
      =ᵐ[torusMeasure d] fun x ↦ g x * fracSobolevEval w x :=
    (fracSobolevToL2_mulSmoothFracSobolev hσ hg hq w).trans
      (hae2.mono fun x hx ↦ by dsimp only; rw [hx])
  have hae_ev : fracSobolevEval (mulSmoothFracSobolev hσ hg hq w) =ᵐ[torusMeasure d]
      fun x ↦ g x * fracSobolevEval w x := hae1.symm.trans hae_mul
  rw [torusMeasure_eq_volume] at hae_ev
  exact ((continuous_fracSobolevEval hs (mulSmoothFracSobolev hσ hg hq w)).ae_eq_iff_eq
    (μ := volume) (hg.continuous.mul (continuous_fracSobolevEval hs w))).1 hae_ev

/-- Derivative bound along `shiftedLaplacianPow`: if all iterated derivatives of `torusLift u`
up to order `m + 2 * q` are bounded by `M`, then those of `shiftedLaplacianPow q u` up to order
`m` are bounded by `(1 + d)^q * M`. -/
theorem norm_iteratedFDeriv_torusLift_shiftedLaplacianPow_le {d : ℕ} :
    ∀ (q m : ℕ) {u : Torus2Pi d → ℝ} {M : ℝ},
      TorusContDiff (m + 2 * q) u →
      (∀ r ≤ m + 2 * q, ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ r (torusLift u) x‖ ≤ M) →
      ∀ r ≤ m, ∀ x : Fin d → ℝ,
        ‖iteratedFDeriv ℝ r (torusLift (shiftedLaplacianPow q u)) x‖ ≤ (1 + (d : ℝ)) ^ q * M
  | 0, m, u, M, _, hM, r, hr, x => by
    rw [shiftedLaplacianPow_zero, pow_zero, one_mul]
    exact hM r (by omega) x
  | q + 1, m, u, M, hu, hM, r, hr, x => by
    have hu_step : TorusContDiff (m + 2 * q) (shiftedLaplacianStep u) := by
      have hu' : TorusContDiff (((m + 2 * q : ℕ) : ℕ∞) + 2) u := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one,
          add_assoc] using hu
      exact torusContDiff_shiftedLaplacianStep hu'
    have hu_nat : ContDiff ℝ (m + 2 * (q + 1)) (torusLift u) := by
      rw [torusContDiff_def] at hu
      exact_mod_cast hu
    have hstep_bound : ∀ r' ≤ m + 2 * q, ∀ y : Fin d → ℝ,
        ‖iteratedFDeriv ℝ r' (torusLift (shiftedLaplacianStep u)) y‖ ≤ (1 + (d : ℝ)) * M := by
      intro r' hr' y
      have hle1 : (r' + 1 : ℕ) ≤ m + 2 * (q + 1) := by omega
      have hle2 : (r' + 2 : ℕ) ≤ m + 2 * (q + 1) := by omega
      have hu_r1 : TorusContDiff ((r' + 1 : ℕ) + 1) u := by
        rw [torusContDiff_def] at hu ⊢
        exact hu.of_le (by exact_mod_cast hle2)
      have hcd_pd (j : Fin d) :
          ContDiff ℝ r' (torusLift (torusPartialDeriv j (torusPartialDeriv j u))) := by
        have h1 : TorusContDiff r' (torusPartialDeriv j (torusPartialDeriv j u)) :=
          torusContDiff_torusPartialDeriv j (torusContDiff_torusPartialDeriv j hu_r1)
        rw [torusContDiff_def] at h1
        exact_mod_cast h1
      have hcd_u : ContDiff ℝ r' (torusLift u) :=
        hu_nat.of_le (by exact_mod_cast (by omega : r' ≤ m + 2 * (q + 1)))
      have hcd_lap : ContDiff ℝ r' (torusLift (torusLaplacian u)) := by
        have hu_lap : TorusContDiff (r' + 2) u := by
          rw [torusContDiff_def] at hu ⊢
          exact hu.of_le (by exact_mod_cast hle2)
        have h1 : TorusContDiff r' (torusLaplacian u) := torusContDiff_torusLaplacian hu_lap
        rw [torusContDiff_def] at h1
        exact_mod_cast h1
      have hlift_step : torusLift (shiftedLaplacianStep u) =
          fun z ↦ torusLift u z - torusLift (torusLaplacian u) z := by
        ext z; simp [torusLift_def, shiftedLaplacianStep_def]
      have hlift_lap : torusLift (torusLaplacian u) =
          fun z ↦ ∑ j : Fin d, torusLift (torusPartialDeriv j (torusPartialDeriv j u)) z := by
        ext z; simp [torusLift_def, torusLaplacian_def]
      have happly_norm (j : Fin d) :
          ‖ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
        have h1 : ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
            by_cases hij : i = j <;> simp [hij]
        calc ‖L (Pi.single j (1 : ℝ))‖ ≤ ‖L‖ * ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ :=
              L.le_opNorm _
          _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = 1 * ‖L‖ := by ring
      have hpd_bound (j : Fin d) :
          ‖iteratedFDeriv ℝ r'
            (torusLift (torusPartialDeriv j (torusPartialDeriv j u))) y‖ ≤ M := by
        have hpd1_cd : ContDiff ℝ (r' + 1) (torusLift (torusPartialDeriv j u)) := by
          have h1 : TorusContDiff (r' + 1) (torusPartialDeriv j u) :=
            torusContDiff_torusPartialDeriv j hu_r1
          rw [torusContDiff_def] at h1
          exact_mod_cast h1
        have hlift1 : torusLift (torusPartialDeriv j (torusPartialDeriv j u)) =
            fun z ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)
              (fderiv ℝ (torusLift (torusPartialDeriv j u)) z) := by
          ext z; simp [torusLift_def, torusPartialDeriv_coe]
        have hlift0 : torusLift (torusPartialDeriv j u) =
            fun z ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)
              (fderiv ℝ (torusLift u) z) := by
          ext z; simp [torusLift_def, torusPartialDeriv_coe]
        let evj := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)
        have hstep1 :
            ‖iteratedFDeriv ℝ r' (torusLift (torusPartialDeriv j (torusPartialDeriv j u))) y‖ ≤
              ‖iteratedFDeriv ℝ (r' + 1) (torusLift (torusPartialDeriv j u)) y‖ := by
          rw [hlift1]
          calc ‖iteratedFDeriv ℝ r'
                  (fun z ↦ evj (fderiv ℝ (torusLift (torusPartialDeriv j u)) z)) y‖
              ≤ ‖evj‖ * ‖iteratedFDeriv ℝ r' (fderiv ℝ (torusLift (torusPartialDeriv j u))) y‖ :=
                evj.norm_iteratedFDeriv_comp_left
                  (hpd1_cd.contDiffAt.fderiv_right le_rfl) le_rfl
            _ ≤ 1 * ‖iteratedFDeriv ℝ (r' + 1) (torusLift (torusPartialDeriv j u)) y‖ := by
                rw [norm_iteratedFDeriv_fderiv]
                exact mul_le_mul_of_nonneg_right (happly_norm j) (norm_nonneg _)
            _ = _ := one_mul _
        have hstep2 :
            ‖iteratedFDeriv ℝ (r' + 1) (torusLift (torusPartialDeriv j u)) y‖ ≤
              ‖iteratedFDeriv ℝ (r' + 2) (torusLift u) y‖ := by
          rw [hlift0]
          calc ‖iteratedFDeriv ℝ (r' + 1) (fun z ↦ evj (fderiv ℝ (torusLift u) z)) y‖
              ≤ ‖evj‖ * ‖iteratedFDeriv ℝ (r' + 1) (fderiv ℝ (torusLift u)) y‖ :=
                evj.norm_iteratedFDeriv_comp_left
                  ((hu_nat.of_le (by exact_mod_cast hle2)).contDiffAt.fderiv_right le_rfl) le_rfl
            _ ≤ 1 * ‖iteratedFDeriv ℝ (r' + 2) (torusLift u) y‖ := by
                rw [norm_iteratedFDeriv_fderiv]
                exact mul_le_mul_of_nonneg_right (happly_norm j) (norm_nonneg _)
            _ = _ := one_mul _
        exact hstep1.trans (hstep2.trans (hM (r' + 2) (by omega) y))
      have hlap_bound : ‖iteratedFDeriv ℝ r' (torusLift (torusLaplacian u)) y‖ ≤ (d : ℝ) * M := by
        rw [hlift_lap, iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hcd_pd j).contDiffAt)]
        calc ‖∑ j : Fin d, iteratedFDeriv ℝ r'
                (torusLift (torusPartialDeriv j (torusPartialDeriv j u))) y‖
            ≤ ∑ j : Fin d, ‖iteratedFDeriv ℝ r'
                (torusLift (torusPartialDeriv j (torusPartialDeriv j u))) y‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, M := Finset.sum_le_sum fun j _ ↦ hpd_bound j
          _ = (d : ℝ) * M := by simp
      rw [hlift_step, fun_iteratedFDeriv_sub_apply hcd_u.contDiffAt hcd_lap.contDiffAt]
      calc ‖iteratedFDeriv ℝ r' (torusLift u) y -
              iteratedFDeriv ℝ r' (torusLift (torusLaplacian u)) y‖
          ≤ ‖iteratedFDeriv ℝ r' (torusLift u) y‖ +
              ‖iteratedFDeriv ℝ r' (torusLift (torusLaplacian u)) y‖ := norm_sub_le _ _
        _ ≤ M + (d : ℝ) * M := add_le_add (hM r' (by omega) y) hlap_bound
        _ = (1 + (d : ℝ)) * M := by ring
    have ih := norm_iteratedFDeriv_torusLift_shiftedLaplacianPow_le q m hu_step hstep_bound r hr x
    rw [shiftedLaplacianPow_succ]
    calc ‖iteratedFDeriv ℝ r (torusLift (shiftedLaplacianPow q (shiftedLaplacianStep u))) x‖
        ≤ (1 + (d : ℝ)) ^ q * ((1 + (d : ℝ)) * M) := ih
      _ = (1 + (d : ℝ)) ^ (q + 1) * M := by rw [pow_succ]; ring

/-- Smooth composition `F ∘ u` preserves `TorusContDiff m`. -/
theorem torusContDiff_comp {d m : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ m F) {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff m u) : TorusContDiff m (fun x ↦ F (u x)) := by
  rw [torusContDiff_def] at hu ⊢
  have hF' : ContDiff ℝ (m : ℕ∞) F := by exact_mod_cast hF
  rw [show torusLift (fun x ↦ F (u x)) = F ∘ torusLift u from by
    ext z; simp [torusLift_def]]
  exact hF'.comp hu

/-- Explicit $H^{2q}$ Sobolev norm bound for smooth compositions `F ∘ u`:
`‖smoothToFracSobolev (torusContDiff_comp hF hu)‖ ≤
√((2π)^d) * (1 + d)^q * ((2q)! * B * D^(2q))`. -/
theorem norm_smoothToFracSobolev_comp_le {d q : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ (2 * q) F)
    {u : Torus2Pi d → ℝ} (hu : TorusContDiff (2 * q) u) {R B D : ℝ} (hB_nonneg : 0 ≤ B)
    (hD : 1 ≤ D) (hR : ∀ x : Torus2Pi d, |u x| ≤ R)
    (hB : ∀ i ≤ 2 * q, ∀ y ∈ Set.Icc (-R) R, |iteratedDeriv i F y| ≤ B)
    (huD : ∀ i, 1 ≤ i → i ≤ 2 * q → ∀ x : Fin d → ℝ,
      ‖iteratedFDeriv ℝ i (torusLift u) x‖ ≤ D ^ i) :
    ‖smoothToFracSobolev (torusContDiff_comp hF hu)‖ ≤
      Real.sqrt ((2 * Real.pi) ^ d) * (1 + (d : ℝ)) ^ q *
        (((2 * q).factorial : ℝ) * B * D ^ (2 * q)) := by
  have hg := torusContDiff_comp hF hu
  have hu_nat : ContDiff ℝ (2 * q) (torusLift u) := by
    rw [torusContDiff_def] at hu; exact_mod_cast hu
  let M : ℝ := ((2 * q).factorial : ℝ) * B * D ^ (2 * q)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM : ∀ r ≤ 0 + 2 * q, ∀ x : Fin d → ℝ,
      ‖iteratedFDeriv ℝ r (torusLift (fun z ↦ F (u z))) x‖ ≤ M := by
    intro r hr x
    have hr' : r ≤ 2 * q := by omega
    have hC : ∀ i ≤ r, ‖iteratedFDeriv ℝ i F (torusLift u x)‖ ≤ B := fun i hir ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, torusLift_def]
      have hux : u (fun j ↦ (x j : AddCircle (2 * Real.pi))) ∈ Set.Icc (-R) R :=
        abs_le.1 (hR (fun j ↦ (x j : AddCircle (2 * Real.pi))))
      exact hB i (hir.trans hr') _ hux
    have hD_i : ∀ i, 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i (torusLift u) x‖ ≤ D ^ i :=
      fun i hi1 hir ↦ huD i hi1 (hir.trans hr') x
    have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := ((2 * q : ℕ) : WithTop ℕ∞))
      (by exact_mod_cast hF) (by exact_mod_cast hu_nat) (by exact_mod_cast hr') x hC hD_i
    have hlift_comp : torusLift (fun z ↦ F (u z)) = F ∘ torusLift u := by
      ext z; simp [torusLift_def]
    rw [hlift_comp]
    refine hcomp.trans ?_
    have hfac : (r.factorial : ℝ) ≤ ((2 * q).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hr'
    have hpow : D ^ r ≤ D ^ (2 * q) := pow_le_pow_right₀ hD hr'
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hB_nonneg) hpow (by positivity)
      (by positivity)
  have hg_zero : TorusContDiff (((0 + 2 * q : ℕ) : ℕ∞)) (fun z ↦ F (u z)) := by
    simpa only [zero_add] using hg
  have hpow_bound : ∀ z : Torus2Pi d,
      |shiftedLaplacianPow q (fun w ↦ F (u w)) z| ≤ (1 + (d : ℝ)) ^ q * M := fun z ↦ by
    let x₀ : Fin d → ℝ := fun i ↦ (z i).out
    have hx₀ : (fun i ↦ (x₀ i : AddCircle (2 * Real.pi))) = z :=
      funext fun i ↦ QuotientAddGroup.out_eq' (z i)
    have h0 := norm_iteratedFDeriv_torusLift_shiftedLaplacianPow_le q 0 hg_zero hM 0 le_rfl x₀
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, torusLift_def, hx₀] at h0
    exact h0
  have hint_sq : ‖smoothToFracSobolev hg‖ ^ 2 ≤
      (2 * Real.pi) ^ d * ((1 + (d : ℝ)) ^ q * M) ^ 2 := by
    rw [norm_smoothToFracSobolev_sq_even hg]
    have hg0 : TorusContDiff 0 (shiftedLaplacianPow q (fun w ↦ F (u w))) :=
      torusContDiff_shiftedLaplacianPow q hg_zero
    have hint : Integrable
        (fun z : Torus2Pi d ↦ (shiftedLaplacianPow q (fun w ↦ F (u w)) z) ^ 2)
        (torusMeasure d) :=
      (hg0.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc ∫ z : Torus2Pi d, (shiftedLaplacianPow q (fun w ↦ F (u w)) z) ^ 2 ∂torusMeasure d
        ≤ ∫ _ : Torus2Pi d, ((1 + (d : ℝ)) ^ q * M) ^ 2 ∂torusMeasure d :=
          integral_mono hint (integrable_const _) fun z ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpow_bound z) 2
      _ = ((1 + (d : ℝ)) ^ q * M) ^ 2 * (torusMeasure d).real Set.univ := by simp [mul_comm]
      _ = (2 * Real.pi) ^ d * ((1 + (d : ℝ)) ^ q * M) ^ 2 := by
          rw [Measure.real, torusMeasure_univ, ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hrhs_sq : (Real.sqrt ((2 * Real.pi) ^ d) * ((1 + (d : ℝ)) ^ q * M)) ^ 2 =
      (2 * Real.pi) ^ d * ((1 + (d : ℝ)) ^ q * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hrhs_sq] at hint_sq
  nlinarith [norm_nonneg (smoothToFracSobolev hg),
    show 0 ≤ Real.sqrt ((2 * Real.pi) ^ d) * ((1 + (d : ℝ)) ^ q * M) by positivity]

/-- Explicit $L^\infty$ bound `cubeProjMassBound d K M` on `cubeProjMeasure K μ` for
`μ.real Set.univ ≤ M`. -/
def cubeProjMassBound (d K : ℕ) (M : ℝ) : ℝ :=
  (cubeModes d K).card * (((Real.sqrt Real.pi)⁻¹) ^ d * M)

/-- Explicit derivative base constant `cubeProjDerivBase d K M` for `cubeProjMeasure K μ`. -/
def cubeProjDerivBase (d K : ℕ) (M : ℝ) : ℝ :=
  max 1 (cubeProjMassBound d K M) * (1 + (d : ℝ) * K)

/-- Pointwise bound `|cubeProjMeasure K μ x| ≤ cubeProjMassBound d K M` when
`μ.real Set.univ ≤ M`. -/
theorem abs_cubeProjMeasure_le {d : ℕ} (K : ℕ) (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ]
    {M : ℝ} (hμ : μ.real Set.univ ≤ M) (x : Torus2Pi d) :
    |cubeProjMeasure K μ x| ≤ cubeProjMassBound d K M := by
  rw [cubeProjMeasure_def, cubeProjMassBound]
  calc |∑ k ∈ cubeModes d K, cubeMeasureCoeff μ k * realTrigProd k x|
      ≤ ∑ k ∈ cubeModes d K, |cubeMeasureCoeff μ k * realTrigProd k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ cubeModes d K, (((Real.sqrt Real.pi)⁻¹) ^ d * M) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        calc |cubeMeasureCoeff μ k| * |realTrigProd k x|
            ≤ |cubeMeasureCoeff μ k| * 1 :=
              mul_le_mul_of_nonneg_left (abs_realTrigProd_le_one k x) (abs_nonneg _)
          _ = |cubeMeasureCoeff μ k| := mul_one _
          _ ≤ ((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ := abs_cubeMeasureCoeff_le μ k
          _ ≤ ((Real.sqrt Real.pi)⁻¹) ^ d * M :=
              mul_le_mul_of_nonneg_left hμ (by positivity)
    _ = _ := by simp

/-- Quantitative iterated derivative bound on `torusLift (cubeProjMeasure K μ)` when
`μ.real Set.univ ≤ M` and `1 ≤ i`. -/
theorem norm_iteratedFDeriv_torusLift_cubeProjMeasure_le {d : ℕ} (K : ℕ)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hμ : μ.real Set.univ ≤ M) {i : ℕ} (hi : 1 ≤ i) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ i (torusLift (cubeProjMeasure K μ)) x‖ ≤ (cubeProjDerivBase d K M) ^ i := by
  have hlift : torusLift (cubeProjMeasure K μ) =
      fun z ↦ ∑ k ∈ cubeModes d K, cubeMeasureCoeff μ k * torusLift (realTrigProd k) z := by
    ext z; rw [torusLift_def, cubeProjMeasure_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [torusLift_def]
  have hcd (k : Fin d → ℤ) : ContDiff ℝ i (torusLift (realTrigProd k)) := by
    have h := torusContDiff_realTrigProd (i : ℕ∞) k
    rw [torusContDiff_def] at h
    exact_mod_cast h
  have hterm_le (k : Fin d → ℤ) (hk : k ∈ cubeModes d K) :
      (∑ j : Fin d, |(k j : ℝ)|) ^ i ≤ ((d : ℝ) * K) ^ i := by
    rw [mem_cubeModes_iff] at hk
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_ i
    calc ∑ j : Fin d, |(k j : ℝ)| ≤ ∑ _j : Fin d, (K : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hk j
      _ = (d : ℝ) * K := by simp
  have hmass_nonneg : 0 ≤ cubeProjMassBound d K M := by
    dsimp [cubeProjMassBound]; positivity
  rw [hlift, iteratedFDeriv_fun_sum_apply fun k _ ↦ (contDiff_const.mul (hcd k)).contDiffAt]
  calc ‖∑ k ∈ cubeModes d K, iteratedFDeriv ℝ i
          (fun z ↦ cubeMeasureCoeff μ k * torusLift (realTrigProd k) z) x‖
      ≤ ∑ k ∈ cubeModes d K, ‖iteratedFDeriv ℝ i
          (fun z ↦ cubeMeasureCoeff μ k * torusLift (realTrigProd k) z) x‖ := norm_sum_le _ _
    _ = ∑ k ∈ cubeModes d K, |cubeMeasureCoeff μ k| *
          ‖iteratedFDeriv ℝ i (torusLift (realTrigProd k)) x‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (fun z ↦ cubeMeasureCoeff μ k * torusLift (realTrigProd k) z) =
            fun z ↦ cubeMeasureCoeff μ k • torusLift (realTrigProd k) z from rfl,
          iteratedFDeriv_const_smul_apply' ((hcd k).contDiffAt), norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _k ∈ cubeModes d K, (((Real.sqrt Real.pi)⁻¹) ^ d * M) * ((d : ℝ) * K) ^ i := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul
          ((abs_cubeMeasureCoeff_le μ k).trans (mul_le_mul_of_nonneg_left hμ (by positivity)))
          ((norm_iteratedFDeriv_torusLift_realTrigProd_le i k x).trans (hterm_le k hk))
          (norm_nonneg _) (by positivity)
    _ = cubeProjMassBound d K M * ((d : ℝ) * K) ^ i := by
        simp [cubeProjMassBound, mul_assoc]
    _ ≤ (max 1 (cubeProjMassBound d K M)) ^ i * (1 + (d : ℝ) * K) ^ i := by
        have hbase : cubeProjMassBound d K M ≤ (max 1 (cubeProjMassBound d K M)) ^ i :=
          (le_max_right 1 _).trans (le_self_pow₀ (le_max_left 1 _) (by omega))
        exact mul_le_mul hbase (pow_le_pow_left₀ (by positivity) (by linarith) i)
          (by positivity) (by positivity)
    _ = (cubeProjDerivBase d K M) ^ i := by
        rw [cubeProjDerivBase, mul_pow]

/-- **Uniform smooth multiplier bound on $F \circ \mathcal{P}_K \mu$**: for `0 ≤ σ`,
`d/2 + σ < 2q`, `F ∈ C^{2q}(ℝ)` bounded with derivatives `≤ B` on `[-cubeProjMassBound d K M,
cubeProjMassBound d K M]`, and any finite measure `μ` with `μ.real Set.univ ≤ M`, the multiplier
operator by `fun x ↦ F (cubeProjMeasure K μ x)` maps `TorusFracSobolev d σ` to itself with
explicit bound independent of `μ`. -/
theorem norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le {d q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hq : (d : ℝ) / 2 + σ < 2 * (q : ℝ)) {F : ℝ → ℝ} (hF : ContDiff ℝ (2 * q) F)
    (K : ℕ) {M B : ℝ} (hM_nonneg : 0 ≤ M) (hB_nonneg : 0 ≤ B)
    (hB : ∀ i ≤ 2 * q, ∀ y ∈ Set.Icc (-cubeProjMassBound d K M) (cubeProjMassBound d K M),
      |iteratedDeriv i F y| ≤ B)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ M)
    (w : TorusFracSobolev d σ) :
    ‖mulSmoothFracSobolev hσ
        (torusContDiff_comp hF
          (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ)) hq w‖ ≤
      (2 : ℝ) ^ (σ / 2 + d) *
        Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
        (Real.sqrt ((2 * Real.pi) ^ d) * (1 + (d : ℝ)) ^ q *
          (((2 * q).factorial : ℝ) * B * (cubeProjDerivBase d K M) ^ (2 * q))) * ‖w‖ := by
  have hmult := norm_mulSmoothFracSobolev_le hσ
    (torusContDiff_comp hF (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ)) hq w
  have hD : 1 ≤ cubeProjDerivBase d K M := by
    rw [cubeProjDerivBase]
    exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _)
      (by linarith [show 0 ≤ (d : ℝ) * K by positivity])
  have hcomp := norm_smoothToFracSobolev_comp_le hF
    (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ)
    hB_nonneg hD (abs_cubeProjMeasure_le K μ hμ) hB
    fun i hi1 _ x ↦ norm_iteratedFDeriv_torusLift_cubeProjMeasure_le K μ hM_nonneg hμ hi1 x
  refine hmult.trans ?_
  gcongr

/-- Clamped absolute value `F(z) = max (-1) (min 1 |z|)`, bounded by `1` and `1`-Lipschitz. -/
def clampedAbs (z : ℝ) : ℝ := max (-1) (min 1 |z|)

/-- Trigonometric polynomial `sinTorus x = sin(x₀)` on `Torus2Pi 1`. -/
def sinTorus (x : Torus2Pi 1) : ℝ :=
  -Real.sqrt Real.pi * realTrigProd (fun _ : Fin 1 ↦ (-1 : ℤ)) x

/-- `|clampedAbs z| ≤ 1` for all `z : ℝ`. -/
theorem abs_clampedAbs_le_one (z : ℝ) : |clampedAbs z| ≤ 1 := by
  rw [clampedAbs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- `clampedAbs` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clampedAbs : LipschitzWith 1 clampedAbs := by
  convert @LipschitzWith.of_dist_le' ℝ ℝ _ _ clampedAbs 1 fun x y ↦ ?_
  · norm_num
  rw [one_mul, Real.dist_eq, Real.dist_eq, clampedAbs, clampedAbs]
  have hmin : abs (min (1 : ℝ) |x| - min (1 : ℝ) |y|) ≤ |x - y| := by
    rcases le_total |x| 1 with hx | hx <;> rcases le_total |y| 1 with hy | hy
    · simp only [min_eq_right hx, min_eq_right hy]; exact abs_abs_sub_abs_le_abs_sub x y
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      exact ⟨by linarith [abs_le.1 (abs_abs_sub_abs_le_abs_sub x y)],
        by linarith [abs_le.1 (abs_abs_sub_abs_le_abs_sub x y)]⟩
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      exact ⟨by linarith [abs_le.1 (abs_abs_sub_abs_le_abs_sub x y)],
        by linarith [abs_le.1 (abs_abs_sub_abs_le_abs_sub x y)]⟩
    · simp [min_eq_left hx, min_eq_left hy]
  have hmax : ∀ a b : ℝ, -1 ≤ a → -1 ≤ b → max (-1) a - max (-1) b = a - b := fun a b ha hb ↦ by
    rw [max_eq_right ha, max_eq_right hb]
  rw [hmax _ _ (le_min (by norm_num) (by linarith [abs_nonneg x]))
    (le_min (by norm_num) (by linarith [abs_nonneg y]))]
  exact hmin

/-- Evaluation of `sinTorus` at `fun _ ↦ (t : AddCircle (2 * Real.pi))`. -/
theorem sinTorus_coe (t : ℝ) :
    sinTorus (fun _ : Fin 1 ↦ (t : AddCircle (2 * Real.pi))) = Real.sin t := by
  rw [sinTorus, realTrigProd_def, Fin.prod_univ_one]
  have hneg : (-1 : ℤ) ≠ 0 := by decide
  have hnot : ¬ (0 < (-1 : ℤ)) := by decide
  simp only [realTrig1D_coe, hneg, hnot, ↓reduceIte]
  rw [show ((-1 : ℤ) : ℝ) * t = -t by norm_num, Real.sin_neg, mul_neg, neg_mul_neg,
    ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', one_mul]

/-- Exact even Fourier coefficients of `clampedAbs ∘ sinTorus` on `Torus2Pi 1`:
for `1 ≤ n`, `cubeTrigCoeff (fun x ↦ clampedAbs (sinTorus x)) (fun _ ↦ (2 * n : ℤ)) =
-(4 / √π) / (4 n^2 - 1)`. -/
theorem cubeTrigCoeff_clampedAbs_sinTorus {n : ℕ} (hn : 1 ≤ n) :
    cubeTrigCoeff (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x)) (fun _ : Fin 1 ↦ (2 * n : ℤ)) =
      -(4 / Real.sqrt Real.pi) / (4 * (n : ℝ) ^ 2 - 1) := by
  have hn0 : (2 * n : ℤ) ≠ 0 := by omega
  have hnpos : 0 < (2 * n : ℤ) := by omega
  have h1d : cubeTrigCoeff (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x))
      (fun _ : Fin 1 ↦ (2 * n : ℤ)) =
      ∫ y : AddCircle (2 * Real.pi),
        clampedAbs (sinTorus (fun _ ↦ y)) * realTrig1D (2 * n) y := by
    rw [cubeTrigCoeff_def, torusMeasure_def]
    have hpt : (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x) *
          realTrigProd (fun _ ↦ (2 * n : ℤ)) x) =
        fun x ↦ ∏ i : Fin 1, (clampedAbs (sinTorus (fun _ ↦ x i)) *
          realTrig1D (2 * n) (x i)) := by
      ext x
      rw [Fin.prod_univ_one, realTrigProd_def, Fin.prod_univ_one]
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
      rw [hx]
    rw [hpt, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun _ y ↦ clampedAbs (sinTorus (fun _ ↦ y)) * realTrig1D (2 * n) y),
      Fin.prod_univ_one]
  rw [h1d, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun y ↦ clampedAbs (sinTorus (fun _ ↦ y)) * realTrig1D (2 * n) y), zero_add]
  have hsimp_int : (∫ t in (0 : ℝ)..(2 * Real.pi),
        clampedAbs (sinTorus (fun _ ↦ (t : AddCircle (2 * Real.pi)))) *
          realTrig1D (2 * n) (t : AddCircle (2 * Real.pi))) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin t| * Real.cos ((2 * (n : ℝ)) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sinTorus_coe, clampedAbs, min_eq_right (Real.abs_sin_le_one t),
      max_eq_right (by linarith [abs_nonneg (Real.sin t)]),
      realTrig1D_coe, ite_eq_right_iff.2 (fun h ↦ absurd h hn0),
      ite_eq_left_iff.2 (fun h ↦ absurd hnpos h)]
    push_cast; ring
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ |Real.sin t| * Real.cos ((2 * (n : ℝ)) * t))
      volume 0 Real.pi :=
    ((Real.continuous_sin.abs).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hint_neg : IntervalIntegrable (fun t : ℝ ↦ |Real.sin t| * Real.cos ((2 * (n : ℝ)) * t))
      volume Real.pi (2 * Real.pi) :=
    ((Real.continuous_sin.abs).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable Real.pi (2 * Real.pi)
  have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin t| * Real.cos ((2 * (n : ℝ)) * t)) =
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.cos ((2 * (n : ℝ)) * t)) +
        ∫ t in Real.pi..(2 * Real.pi), (-Real.sin t) * Real.cos ((2 * (n : ℝ)) * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_pos hint_neg]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have ht' : t - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsin_le : Real.sin t ≤ 0 := by
        have h := Real.sin_nonneg_of_mem_Icc ht'
        rw [Real.sin_sub_pi] at h
        linarith
      rw [abs_of_nonpos hsin_le]
  have hshift : (∫ t in Real.pi..(2 * Real.pi), (-Real.sin t) * Real.cos ((2 * (n : ℝ)) * t)) =
      ∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.cos ((2 * (n : ℝ)) * t) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (a := Real.pi) (b := 2 * Real.pi)
      (fun u ↦ Real.sin u * Real.cos ((2 * (n : ℝ)) * u)) Real.pi
    rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h1 : Real.sin (t - Real.pi) = -Real.sin t := Real.sin_sub_pi t
    have h2 : Real.cos ((2 * (n : ℝ)) * (t - Real.pi)) = Real.cos ((2 * (n : ℝ)) * t) := by
      have heq : (2 * (n : ℝ)) * (t - Real.pi) = (2 * (n : ℝ)) * t - (n : ℝ) * (2 * Real.pi) := by
        ring
      rw [heq, Real.cos_sub_nat_mul_two_pi]
    rw [h1, h2]
  have hp1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hm1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let F : ℝ → ℝ := fun t ↦
    -Real.cos ((2 * (n : ℝ) + 1) * t) / (2 * (2 * (n : ℝ) + 1)) +
      Real.cos ((2 * (n : ℝ) - 1) * t) / (2 * (2 * (n : ℝ) - 1))
  have hF : ∀ t ∈ Set.uIcc 0 Real.pi,
      HasDerivAt F (Real.sin t * Real.cos ((2 * (n : ℝ)) * t)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun x ↦ -Real.cos ((2 * (n : ℝ) + 1) * x) / (2 * (2 * (n : ℝ) + 1)))
        (Real.sin ((2 * (n : ℝ) + 1) * t) / 2) t := by
      have h := ((Real.hasDerivAt_cos ((2 * (n : ℝ) + 1) * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * (n : ℝ) + 1))).neg.div_const (2 * (2 * (n : ℝ) + 1))
      refine h.congr_deriv ?_
      field_simp [hp1]
    have hd2 : HasDerivAt (fun x ↦ Real.cos ((2 * (n : ℝ) - 1) * x) / (2 * (2 * (n : ℝ) - 1)))
        (-Real.sin ((2 * (n : ℝ) - 1) * t) / 2) t := by
      have h := ((Real.hasDerivAt_cos ((2 * (n : ℝ) - 1) * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * (n : ℝ) - 1))).div_const (2 * (2 * (n : ℝ) - 1))
      refine h.congr_deriv ?_
      field_simp [hm1]
    refine (hd1.add hd2).congr_deriv ?_
    have ha := Real.sin_add ((2 * (n : ℝ)) * t) t
    have hb := Real.sin_sub ((2 * (n : ℝ)) * t) t
    have he1 : (2 * (n : ℝ) + 1) * t = (2 * (n : ℝ)) * t + t := by ring
    have he2 : (2 * (n : ℝ) - 1) * t = (2 * (n : ℝ)) * t - t := by ring
    rw [he1, he2]; linarith
  have hhalf : (∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.cos ((2 * (n : ℝ)) * t)) =
      -2 / (4 * (n : ℝ) ^ 2 - 1) := by
    have hint_f : IntervalIntegrable (fun t ↦ Real.sin t * Real.cos ((2 * (n : ℝ)) * t))
        volume 0 Real.pi :=
      (Real.continuous_sin.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_f]
    have hc1 : Real.cos ((2 * (n : ℝ) + 1) * Real.pi) = -1 := by
      have : (2 * (n : ℝ) + 1) * Real.pi = Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hc2 : Real.cos ((2 * (n : ℝ) - 1) * Real.pi) = -1 := by
      have : (2 * (n : ℝ) - 1) * Real.pi = -Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi]
    dsimp [F]
    rw [hc1, hc2, mul_zero, mul_zero, Real.cos_zero]
    have h4n : 4 * (n : ℝ) ^ 2 - 1 = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1) := by ring
    rw [h4n]
    field_simp [hp1, hm1]; ring
  rw [hsimp_int, hsplit, hshift, hhalf]
  ring

/-- **Lipschitz composition regularity counterexample**: there exist a globally bounded
`1`-Lipschitz nonlinearity `F : ℝ → ℝ` and a `C^∞` pure low-mode trigonometric polynomial
`p : Torus2Pi 1 → ℝ` (`cubeProjFun 1 p = p`) such that `F ∘ p` does not belong to `H^2(𝕋¹)`
(the case `d = 1, s = 3`, where `H^{s-1} = H^2`). -/
theorem not_mem_fracSobolev_two_lipschitz_comp_trigPoly :
    ∃ (F : ℝ → ℝ) (p : Torus2Pi 1 → ℝ),
      (∀ z : ℝ, |F z| ≤ 1) ∧ LipschitzWith 1 F ∧ TorusContDiff ⊤ p ∧ cubeProjFun 1 p = p ∧
        ¬ ∃ w : TorusFracSobolev 1 2,
          (fracSobolevToL2 (by norm_num) w : Torus2Pi 1 → ℝ) =ᵐ[torusMeasure 1]
            fun x ↦ F (p x) := by
  refine ⟨clampedAbs, sinTorus, abs_clampedAbs_le_one, lipschitzWith_clampedAbs, ?_, ?_, ?_⟩
  · have hsin : sinTorus =
        fun x ↦ (-Real.sqrt Real.pi) * realTrigProd (fun _ ↦ (-1 : ℤ)) x := rfl
    rw [hsin]
    exact (torusContDiff_realTrigProd ⊤ _).const_mul _
  · ext x
    rw [cubeProjFun_def]
    have hsingle : ∀ k ∈ cubeModes 1 1,
        cubeTrigCoeff sinTorus k * realTrigProd k x =
          if k = (fun _ : Fin 1 ↦ (-1 : ℤ)) then sinTorus x else 0 := fun k _ ↦ by
      rw [show sinTorus = fun z ↦ (-Real.sqrt Real.pi) * realTrigProd (fun _ ↦ (-1 : ℤ)) z from rfl,
        cubeTrigCoeff_def]
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_realTrigProd_mul]
      by_cases hk : k = (fun _ : Fin 1 ↦ (-1 : ℤ))
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    have hmem : (fun _ : Fin 1 ↦ (-1 : ℤ)) ∈ cubeModes 1 1 := by
      rw [mem_cubeModes_iff]; intro _; decide
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
    simp [hmem]
  · rintro ⟨w, hw⟩
    have hcoeff : ∀ k : Fin 1 → ℤ,
        w.coeff k = cubeTrigCoeff (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x)) k := fun k ↦ by
      rw [← cubeTrigCoeff_fracSobolevToL2 (by norm_num) w k, cubeTrigCoeff_congr_ae hw]
    have hsub : Summable fun n : ℕ ↦
        torusModeWeight (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ)) ^ (2 : ℝ) *
          (cubeTrigCoeff (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x))
            (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ))) ^ 2 := by
      have hinj : Function.Injective (fun n : ℕ ↦ (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ))) :=
        fun a b hab ↦ by
          have hab0 : (2 * ((a : ℤ) + 1)) = 2 * ((b : ℤ) + 1) := congrFun hab 0
          have habz : (a : ℤ) = (b : ℤ) := by omega
          exact_mod_cast habz
      exact (w.summable_sq.comp_injective hinj).congr fun n ↦ by
        simp only [Function.comp_def, hcoeff]
    have hlim : Tendsto (fun n : ℕ ↦
        torusModeWeight (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ)) ^ (2 : ℝ) *
          (cubeTrigCoeff (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x))
            (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ))) ^ 2) atTop (𝓝 0) :=
      hsub.tendsto_atTop_zero
    have hlb : ∀ n : ℕ, 16 / Real.pi ≤
        torusModeWeight (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ)) ^ (2 : ℝ) *
          (cubeTrigCoeff (fun x : Torus2Pi 1 ↦ clampedAbs (sinTorus x))
            (fun _ : Fin 1 ↦ (2 * (n + 1) : ℤ))) ^ 2 := fun n ↦ by
      rw [show (2 * (n + 1) : ℤ) = (2 * (n + 1 : ℕ) : ℤ) by push_cast; ring,
        cubeTrigCoeff_clampedAbs_sinTorus (Nat.succ_pos n)]
      have hw_eq : torusModeWeight (fun _ : Fin 1 ↦ (2 * (n + 1 : ℕ) : ℤ)) =
          1 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [torusModeWeight_def, Fin.sum_univ_one]
        push_cast; ring
      rw [hw_eq, Real.rpow_two]
      have hden_pos : 0 < 4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      have hratio : 1 ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) := by
        rw [one_le_div hden_pos]; linarith
      have hterm_eq :
          (1 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 *
            (-(4 / Real.sqrt Real.pi) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ 2 =
            (16 / Real.pi) *
              ((1 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ 2 := by
        rw [div_pow, neg_sq, div_pow, Real.sq_sqrt Real.pi_pos.le]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hden_ne : (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) ≠ 0 := hden_pos.ne'
        field_simp [hpi_ne, hden_ne]; norm_num
      rw [hterm_eq]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hratio)
    have h0_ge : 16 / Real.pi ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall fun n ↦ by
        simpa only [Nat.cast_add, Nat.cast_one] using hlb n)
    have hpi_pos : 0 < 16 / Real.pi := by positivity
    linarith

end EvaluationAndMultipliers

end Papers.arxiv_2510_27615
