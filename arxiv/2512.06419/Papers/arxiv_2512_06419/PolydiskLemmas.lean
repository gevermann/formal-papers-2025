/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, Ming-Sheng Liu, "Multidimensional analogues of the improved Bohr's
   inequality", arXiv:2512.06419, https://arxiv.org/abs/2512.06419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06419.Defs
public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
public import PaperLib.Analysis.Complex.BohrInequality.Goluzin
public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.Defs
public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.CaratheodoryBounds
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.TorusIntegral
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Polydisc Coefficient Bounds, Majorant Helpers, and Schwarz–Pick Inequality

Formalizes 1D radial slices, the unit-torus Parseval identity, majorant and area-sum helpers,
and Lemma 1 and Lemma 2 of
`arXiv:2512.06419`, including `coordZeroExtremal` sharpness, `polydiscExtremalScaled` disproofs,
domain-guarded `lemma1_part_c`, and its literal refutation.
-/

public section

open Filter MeasureTheory Metric Set Topology
open Finset.Nat (antidiagonalTuple mem_antidiagonalTuple)
open Complex (holomorphicTaylorCoeff homogTaylorPoly taylorCoeffAtZero lpUnitBall
  bohrExtremal isUnitDiscSelfMap_bohrExtremal)
open scoped ComplexConjugate Real

namespace Papers.arxiv_2512_06419

/-! ### Section 1: 1D Radial Slices and Torus Parseval Identity -/

private lemma mapsTo_smul_ball_lpUnitBall {n : ℕ} {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    MapsTo (fun t : ℂ ↦ t • w) (ball (0 : ℂ) 1) (lpUnitBall ⊤ n) := fun t ht ↦ by
  rw [Complex.lpUnitBall_top_eq_pi_ball]; intro j _
  simpa [mem_ball_zero_iff] using
    (mul_le_of_le_one_right (norm_nonneg t) (hw j)).trans_lt (mem_ball_zero_iff.mp ht)

private lemma isBoundedByOneOnDisc_slice {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    Complex.IsBoundedByOneOnDisc (fun t : ℂ ↦ f (t • w)) :=
  ⟨hf.differentiableOn.comp (differentiable_id.smul_const w).differentiableOn
    (mapsTo_smul_ball_lpUnitBall hw), hf.mapsTo.comp (mapsTo_smul_ball_lpUnitBall hw)⟩

private lemma norm_torusMap_unit {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) :
    ‖torusMap 0 (fun _ ↦ 1) θ j‖ = 1 := by
  simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j zero_le_one

/-- The `k`-th Maclaurin coefficient of `t ↦ f (t • w)` equals `Complex.homogTaylorPoly f k w`. -/
theorem taylorCoeffAtZero_slice {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {w : Fin n → ℂ}
    (hw : ∀ j, ‖w j‖ ≤ 1) (k : ℕ) :
    Complex.taylorCoeffAtZero (fun t : ℂ ↦ f (t • w)) k = Complex.homogTaylorPoly f k w := by
  let c : ℕ → ℂ := fun m ↦ homogTaylorPoly f m w
  have hp : HasFPowerSeriesAt (fun t ↦ f (t • w)) (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
    hasFPowerSeriesAt_iff.mpr <| (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun _ ht ↦
      (Complex.hasSum_homogTaylorPoly_of_isCompleteReinhardt (Complex.isOpen_lpUnitBall le_top n)
        (Complex.isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n) hf
        (mapsTo_smul_ball_lpUnitBall hw ht))).mono fun _ hz ↦ by
          rw [zero_add]; exact hz.congr_fun fun _ ↦ by simp [c, Complex.homogTaylorPoly_smul]
  simpa [Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm, c] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma inv_two_pi_pow_mul_setIntegral_le {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hg : IntegrableOn g (Icc 0 fun _ ↦ 2 * Real.pi))
    (hle : ∀ θ ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), g θ ≤ C) :
    (2 * Real.pi) ^ (-(n : ℤ)) * ∫ θ in Icc 0 fun _ ↦ 2 * Real.pi, g θ ≤ C := by
  have hm := setIntegral_mono_on hg continuous_const.integrableOn_Icc measurableSet_Icc hle
  rw [setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Icc_pi_toReal (fun _ ↦ by positivity)] at hm
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  exact (mul_le_mul_of_nonneg_left hm (zpow_nonneg Real.two_pi_pos.le _)).trans_eq <| by
    rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos Real.two_pi_pos n).ne',
      one_mul]

/-- **Unit-torus Parseval identity** for the $k$-homogeneous Taylor polynomial of `f`. -/
theorem sum_norm_sq_holomorphicTaylorCoeff_eq_torusIntegral {n : ℕ}
    (f : (Fin n → ℂ) → ℂ) (k : ℕ) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple n k, ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 =
      (2 * Real.pi) ^ (-(n : ℤ)) *
        ∫ θ in Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
          ‖Complex.homogTaylorPoly f k (torusMap 0 (fun _ ↦ 1) θ)‖ ^ 2 := by
  classical
  let S := antidiagonalTuple n k; let a := holomorphicTaylorCoeff f 0
  let R : Fin n → ℝ := fun _ ↦ 1; let B : Set (Fin n → ℝ) := Icc 0 fun _ ↦ 2 * Real.pi
  let J (θ : Fin n → ℝ) : ℂ := ∏ j, (R j : ℂ) * Complex.exp (θ j * Complex.I) * Complex.I
  let F α β θ : ℂ := (a α * starRingEnd ℂ (a β)) *
    (J θ * ∏ j, torusMap 0 R θ j ^ α j / torusMap 0 R θ j ^ (β j + 1))
  have hF α β : IntegrableOn (F α β) B := (continuous_const.mul ((continuous_finsetProd Finset.univ
    fun _ _ ↦ by fun_prop).mul (continuous_finsetProd Finset.univ fun _ _ ↦ Continuous.div
    (by fun_prop) (by fun_prop) fun θ ↦ pow_ne_zero _ (norm_ne_zero_iff.mp
    (by rw [norm_torusMap_unit]; norm_num))))).integrableOn_Icc
  have hpt θ : Complex.I ^ n * ((‖homogTaylorPoly f k (torusMap 0 R θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ S, ∑ β ∈ S, F α β θ := by
    let ζ := torusMap 0 R θ
    have hcj j : starRingEnd ℂ (ζ j) = (ζ j)⁻¹ := by
      have hne : ζ j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_torusMap_unit θ j]; norm_num)
      exact mul_left_cancel₀ hne <| (Complex.mul_conj (ζ j)).trans <| by
        rw [Complex.normSq_eq_norm_sq, norm_torusMap_unit θ j]; simp [mul_inv_cancel₀ hne]
    have hJp : J θ * (∏ j, (ζ j)⁻¹) = Complex.I ^ n := by
      rw [← Finset.prod_mul_distrib]; refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
        ((Finset.prod_const Complex.I).trans (by simp))
      simp only [ζ, torusMap, R, Pi.zero_apply, zero_add, Complex.ofReal_one, one_mul]
      rw [mul_right_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    have hch : starRingEnd ℂ (homogTaylorPoly f k ζ) =
        ∑ β ∈ S, starRingEnd ℂ (a β) * (∏ j, ζ j ^ β j)⁻¹ := by
      simp only [Complex.homogTaylorPoly_def, map_sum, map_mul, map_prod, map_pow, hcj, inv_pow,
        Finset.prod_inv_distrib]; rfl
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hch, Complex.homogTaylorPoly_def, ← hJp,
      mul_assoc]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hdiv : (∏ j : Fin n, (ζ j)⁻¹) * ((∏ j, ζ j ^ α j) * (∏ j, ζ j ^ β j)⁻¹) =
        ∏ j : Fin n, ζ j ^ α j / ζ j ^ (β j + 1) := by
      simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ', mul_inv]; ring
    dsimp [F, a]; rw [← hdiv]; ring
  have hR : ∀ j : Fin n, 0 < R j := fun _ ↦ zero_lt_one
  have hreal : ((∫ θ in B, ‖homogTaylorPoly f k (torusMap 0 R θ)‖ ^ 2 : ℝ) : ℂ) =
      (((2 * Real.pi) ^ n * ∑ α ∈ S, ‖a α‖ ^ 2 : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero n Complex.I_ne_zero)
    have hint : Complex.I ^ n *
        ((∫ θ in B, ‖homogTaylorPoly f k (torusMap 0 R θ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ α ∈ S, ∑ β ∈ S, ∫ θ in B, F α β θ := by
      rw [← integral_complex_ofReal, ← integral_const_mul]; simp_rw [hpt]
      rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hF α β]
      exact Finset.sum_congr rfl fun α _ ↦ integral_finsetSum _ fun β _ ↦ hF α β
    rw [hint, show Complex.I ^ n * (((2 * Real.pi) ^ n * ∑ α ∈ S, ‖a α‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I : ℂ) ^ n * ∑ α ∈ S, ((‖a α‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_pow]; push_cast; ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp_rw [show ∀ β, (∫ θ in B, F α β θ) = (a α * starRingEnd ℂ (a β)) *
      ∯ ζ in T(0, R), ∏ j, ζ j ^ α j / ζ j ^ (β j + 1) from fun β ↦ by
      dsimp [F]; rw [integral_const_mul]; congr 1, TauCeti.torusIntegral_prod_pow_div_pow _ α hR]
    rw [Finset.sum_eq_single α (fun _ _ hβα ↦ by simp [hβα.symm]) (fun h ↦ absurd hα h)]
    simp only [↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; ring
  rw [Complex.ofReal_injective hreal, ← mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_pos Real.two_pi_pos n).ne', one_mul]

private lemma tsum_weight_mul_sum_norm_sq_le_of_slice_bound {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : IsBoundedByOneOnPolydisc n f) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (C : ℝ)
    (hslice : ∀ g : ℂ → ℂ, Complex.IsBoundedByOneOnDisc g → g 0 = f 0 →
      ∀ N : ℕ, ∑ k ∈ Finset.range N, w k * ‖taylorCoeffAtZero g (k + 1)‖ ^ 2 ≤ C) :
    Summable (fun k : ℕ ↦ w k * ∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) ∧
    (∑' k : ℕ, w k * ∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) ≤ C := by
  have hk m : IntegrableOn (fun θ ↦ w m * ‖homogTaylorPoly f (m + 1)
      (torusMap 0 (fun _ ↦ 1) θ)‖ ^ 2) (Icc 0 fun _ ↦ 2 * Real.pi) :=
    (continuous_const.mul (((Complex.differentiable_homogTaylorPoly f (m + 1)).continuous.comp
      (TauCeti.continuous_torusMap 0 (fun _ ↦ 1))).norm.pow 2)).integrableOn_Icc
  have hpart N : ∑ k ∈ Finset.range N, w k * ∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2 ≤ C := by
    have hle := inv_two_pi_pow_mul_setIntegral_le (integrable_finsetSum _ fun m _ ↦ hk m)
      fun θ _ ↦ (Finset.sum_congr rfl fun m _ ↦ by
        rw [← taylorCoeffAtZero_slice hf.differentiableOn
          (fun j ↦ (norm_torusMap_unit θ j).le) (m + 1)]).trans_le (hslice _
            (isBoundedByOneOnDisc_slice hf fun j ↦ (norm_torusMap_unit θ j).le)
            (by simp only [zero_smul]) N)
    rw [integral_finsetSum _ fun m _ ↦ hk m, Finset.mul_sum] at hle
    simpa only [integral_const_mul, mul_left_comm _ (w _),
      ← sum_norm_sq_holomorphicTaylorCoeff_eq_torusIntegral f] using hle
  have hs := summable_of_sum_range_le
    (fun k ↦ mul_nonneg (hw k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

private lemma summable_sum_norm_sq_succ_and_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) :
    Summable (fun k : ℕ ↦ ∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) ∧
    (∑' k : ℕ, ∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) ≤
      1 - ‖f 0‖ ^ 2 := by
  simpa using tsum_weight_mul_sum_norm_sq_le_of_slice_bound f hf (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (1 - ‖f 0‖ ^ 2) fun g hg hg0 N ↦ by
      simp only [one_mul]; exact (((summable_nat_add_iff 1).mpr
        hg.summable_norm_taylorCoeffAtZero_sq).sum_le_tsum (Finset.range N)
        (fun _ _ ↦ sq_nonneg _)).trans
        (by simpa [hg0] using hg.tsum_norm_taylorCoeffAtZero_succ_sq_le)

/-- Multivariate $H^2$ Parseval coefficient bound:
$\sum_{k=1}^\infty \sum_{|\alpha|=k} |a_\alpha|^2 \le 1 - |f(0)|^2$. -/
theorem tsum_sum_norm_sq_holomorphicTaylorCoeff_succ_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) :
    (∑' k : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) ≤ 1 - ‖f 0‖ ^ 2 :=
  (summable_sum_norm_sq_succ_and_le hf).2

/-! ### Section 2: Majorant, Tail Majorant, and Area-Sum Series Helpers -/

/-- Summability of `polydiscBohrMajorant f z` for holomorphic `f` and `z ∈ lpUnitBall ⊤ n`. -/
theorem summable_polydiscBohrMajorant {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {z : Fin n → ℂ}
    (hz : z ∈ Complex.lpUnitBall ⊤ n) :
    Summable fun α : Fin n → ℕ ↦
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  have ho := Complex.isOpen_lpUnitBall le_top n
  have hc := Complex.isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n
  refine (Complex.summable_norm_of_mem_monomialConvDomain
    (Complex.logReinhardtHull_subset_monomialConvDomain ho hc hf
      (Complex.subset_logReinhardtHull ho hc.isReinhardt hz))).congr fun α ↦ ?_
  simp [norm_prod, mul_comm]

private noncomputable def nzIndexEquiv (n : ℕ) :
    (Σ k : ℕ, {α : Fin n → ℕ // α ∈ antidiagonalTuple n (k + 1)}) ≃
      ↥((({0} : Finset (Fin n → ℕ)) : Set (Fin n → ℕ))ᶜ) where
  toFun := fun ⟨_, α, hα⟩ ↦ ⟨α, fun h0 ↦ by
    have hm := mem_antidiagonalTuple.mp hα
    rw [Finset.mem_singleton.mp (Finset.mem_coe.mp h0)] at hm; simp at hm⟩
  invFun := fun ⟨α, hα⟩ ↦ ⟨(∑ j, α j) - 1, α, mem_antidiagonalTuple.mpr <| (Nat.sub_add_cancel <|
    Nat.pos_of_ne_zero fun h0 ↦ hα <| Finset.mem_coe.mpr <| Finset.mem_singleton.mpr <|
      funext fun j ↦ (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)).symm⟩
  left_inv := fun ⟨k, α, hα⟩ ↦ by
    have hk : (∑ j, α j) - 1 = k := by rw [mem_antidiagonalTuple.mp hα, Nat.add_sub_cancel]
    cases hk; rfl
  right_inv := fun _ ↦ rfl

private lemma summable_antidiagonalTuple_succ_of_compl {n : ℕ} {g : (Fin n → ℕ) → ℝ}
    (hg : Summable g) :
    (Summable fun k : ℕ ↦ ∑ α ∈ antidiagonalTuple n (k + 1), g α) ∧
      (∑' α : ↥((({0} : Finset (Fin n → ℕ)) : Set (Fin n → ℕ))ᶜ), g α.1) =
        ∑' k : ℕ, ∑ α ∈ antidiagonalTuple n (k + 1), g α := by
  have hs : Summable fun p : Σ k : ℕ, {α // α ∈ antidiagonalTuple n (k + 1)} ↦ g p.2.1 :=
    ((nzIndexEquiv n).summable_iff).mpr (hg.subtype _)
  have hfib k : (∑' α : {α // α ∈ antidiagonalTuple n (k + 1)}, g α.1) =
      ∑ α ∈ antidiagonalTuple n (k + 1), g α := (tsum_fintype _).trans (Finset.sum_coe_sort _ g)
  exact ⟨hs.sigma.congr hfib, (((nzIndexEquiv n).tsum_eq
    (fun α : ↥((({0} : Finset (Fin n → ℕ)) : Set (Fin n → ℕ))ᶜ) ↦ g α.1)).symm.trans
    (hs.tsum_sigma' fun _ ↦ Summable.of_finite)).trans (tsum_congr hfib)⟩

/-- Summability of `polydiscTailMajorant` terms for holomorphic `f` and `z ∈ lpUnitBall ⊤ n`. -/
theorem summable_polydiscTailMajorant {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {z : Fin n → ℂ}
    (hz : z ∈ Complex.lpUnitBall ⊤ n) :
    Summable fun k : ℕ ↦ ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j :=
  (summable_antidiagonalTuple_succ_of_compl (summable_polydiscBohrMajorant hf hz)).1

/-- `polydiscBohrMajorant f z = ‖f 0‖ + polydiscTailMajorant f z` for `z ∈ lpUnitBall ⊤ n`. -/
theorem polydiscBohrMajorant_eq_norm_zero_add_tail {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {z : Fin n → ℂ}
    (hz : z ∈ Complex.lpUnitBall ⊤ n) :
    polydiscBohrMajorant f z = ‖f 0‖ + polydiscTailMajorant f z := by
  have hs := summable_polydiscBohrMajorant hf hz
  rw [polydiscBohrMajorant_def, polydiscTailMajorant_def,
    ← hs.sum_add_tsum_compl (s := ({0} : Finset (Fin n → ℕ))), Finset.sum_singleton]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
    Complex.holomorphicTaylorCoeff_zero]
  exact congrArg (‖f 0‖ + ·) (summable_antidiagonalTuple_succ_of_compl hs).2

private lemma sum_antidiagonalTuple_tail_const {n : ℕ} (f : (Fin n → ℂ) → ℂ) (k : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ *
      ∏ j : Fin n, ‖(ρ : ℂ)‖ ^ α j) =
      (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖) * ρ ^ (k + 1) := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α hα ↦ by
    simp [Real.norm_of_nonneg hρ, Finset.prod_pow_eq_pow_sum, mem_antidiagonalTuple.mp hα]

/-- Homogeneous-degree form of `polydiscTailMajorant f (fun _ ↦ (ρ : ℂ))` for `0 ≤ ρ`. -/
theorem polydiscTailMajorant_const_real {n : ℕ} (f : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) =
      ∑' k : ℕ, (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖) * ρ ^ (k + 1) := by
  rw [polydiscTailMajorant_def]; exact tsum_congr fun k ↦ sum_antidiagonalTuple_tail_const f k hρ

private lemma const_real_mem_lpUnitBall {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (fun _ : Fin n ↦ (ρ : ℂ)) ∈ lpUnitBall ⊤ n :=
  (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun _ _ ↦ by
    rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0]

/-- Radial monotonicity of `polydiscTailMajorant` when `∀ j, ‖z j‖ ≤ ρ` and `ρ < 1`. -/
theorem polydiscTailMajorant_le_radial {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {z : Fin n → ℂ} {ρ : ℝ}
    (hz : ∀ j, ‖z j‖ ≤ ρ) (hρ : ρ < 1) :
    polydiscTailMajorant f z ≤ polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polydiscTailMajorant_def, Finset.Nat.antidiagonalTuple_zero_succ]
  have hρ0 : 0 ≤ ρ := (norm_nonneg (z ⟨0, hn⟩)).trans (hz ⟨0, hn⟩)
  have hz_mem : z ∈ lpUnitBall ⊤ n := (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦
    mem_ball_zero_iff.mpr ((hz j).trans_lt hρ)
  rw [polydiscTailMajorant_def, polydiscTailMajorant_def]
  exact (summable_polydiscTailMajorant hf hz_mem).tsum_le_tsum (fun _ ↦ Finset.sum_le_sum
    fun _ _ ↦ mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg
      (norm_nonneg _) _) fun j _ ↦ by
        rw [Complex.norm_of_nonneg hρ0]; exact pow_le_pow_left₀ (norm_nonneg _) (hz j) _)
      (norm_nonneg _)) (summable_polydiscTailMajorant hf (const_real_mem_lpUnitBall hρ0 hρ))

/-- Nonnegativity of `polydiscTailMajorant f z`. -/
theorem polydiscTailMajorant_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    0 ≤ polydiscTailMajorant f z := by
  rw [polydiscTailMajorant_def]; exact tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma sum_antidiagonalTuple_mul_pow_const {n : ℕ} (f : (Fin n → ℂ) → ℂ) (k : ℕ) (ρ : ℝ) :
    (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2 *
      ∏ j : Fin n, ρ ^ (2 * α j)) =
      (∑ α ∈ antidiagonalTuple n (k + 1),
        ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) * ρ ^ (2 * (k + 1)) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α hα ↦ ?_; simp_rw [pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, mem_antidiagonalTuple.mp hα, ← pow_mul]

/-- Summability of `polydiscAreaSum f r` for holomorphic `f` and `∀ j, |r j| < 1`. -/
theorem summable_polydiscAreaSum {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {r : Fin n → ℝ} (hr : ∀ j, |r j| < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, r j ^ (2 * α j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Finset.Nat.antidiagonalTuple_zero_succ]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let a α := ‖holomorphicTaylorCoeff f 0 α‖
  set ρ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |r j|)
  have hle j : |r j| ≤ ρ := Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ j)
  have hρ0 : 0 ≤ ρ := (abs_nonneg (r ⟨0, hn⟩)).trans (hle ⟨0, hn⟩)
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hr j
  set R := (ρ + 1) / 2; have hR0 : 0 < R := by dsimp [R]; positivity
  have hs_tail : Summable fun k : ℕ ↦ (∑ α ∈ antidiagonalTuple n (k + 1), a α) * R ^ (k + 1) :=
    (summable_polydiscTailMajorant hf (const_real_mem_lpUnitBall hR0.le
      (by dsimp [R]; linarith))).congr fun k ↦ sum_antidiagonalTuple_tail_const f k hR0.le
  set M := ∑' k : ℕ, (∑ α ∈ antidiagonalTuple n (k + 1), a α) * R ^ (k + 1)
  have hq : ‖(ρ / R) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ (div_nonneg hρ0 hR0.le) ((div_lt_one hR0).mpr (by dsimp [R]; linarith))
      two_ne_zero
  have hdom : Summable fun k : ℕ ↦ M ^ 2 * ((k + 1 : ℝ) * ((ρ / R) ^ 2) ^ (k + 1)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).comp_injective
      Nat.succ_injective).congr (fun _ ↦ by simp) |>.mul_left (M ^ 2)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (Finset.sum_nonneg
    fun _ _ ↦ mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))) (fun k ↦ ?_) hdom
  let S := antidiagonalTuple n (k + 1)
  have hsum_sq : (∑ α ∈ S, a α ^ 2) * R ^ (2 * (k + 1)) ≤ M ^ 2 := by
    rw [mul_comm 2 (k + 1), pow_mul]; exact (mul_le_mul_of_nonneg_right
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _) (sq_nonneg _)).trans
      ((mul_pow (∑ α ∈ S, a α) (R ^ (k + 1)) 2).symm ▸
        pow_le_pow_left₀ (by positivity) (hs_tail.le_tsum k fun _ _ ↦ by positivity) 2)
  have hsum_le : (∑ α ∈ S, a α ^ 2 * ∏ j : Fin n, r j ^ (2 * α j)) ≤
      M ^ 2 * ((ρ / R) ^ 2) ^ (k + 1) := by
    calc (∑ α ∈ S, a α ^ 2 * ∏ j : Fin n, r j ^ (2 * α j))
        ≤ ∑ α ∈ S, a α ^ 2 * ρ ^ (2 * (k + 1)) := by
          refine Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simp_rw [pow_mul, ← sq_abs (r _)]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (sq_nonneg _) _) fun j _ ↦
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (hle j) 2) _
            ).trans_eq (by
              rw [Finset.prod_pow_eq_pow_sum, mem_antidiagonalTuple.mp hα, ← pow_mul])
      _ = (∑ α ∈ S, a α ^ 2) * R ^ (2 * (k + 1)) * ((ρ / R) ^ 2) ^ (k + 1) := by
          rw [← Finset.sum_mul, show ρ ^ (2 * (k + 1)) =
            R ^ (2 * (k + 1)) * ((ρ / R) ^ 2) ^ (k + 1) by
              rw [← pow_mul, ← mul_pow, mul_div_cancel₀ _ hR0.ne'], ← mul_assoc]
      _ ≤ M ^ 2 * ((ρ / R) ^ 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hsum_sq (by positivity)
  push_cast; exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- Homogeneous-degree form of `polydiscAreaSum f (fun _ ↦ ρ)`. -/
theorem polydiscAreaSum_const {n : ℕ} (f : (Fin n → ℂ) → ℂ) (ρ : ℝ) :
    polydiscAreaSum f (fun _ ↦ ρ) =
      ∑' k : ℕ, (k + 1 : ℝ) * (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) * ρ ^ (2 * (k + 1)) := by
  rw [polydiscAreaSum_def]; refine tsum_congr fun k ↦ ?_
  rw [sum_antidiagonalTuple_mul_pow_const]; push_cast; ring

/-- Radial monotonicity of `polydiscAreaSum f r` when `∀ j, 0 ≤ r j ∧ r j ≤ ρ` and `ρ < 1`. -/
theorem polydiscAreaSum_le_radial {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n)) {r : Fin n → ℝ} {ρ : ℝ}
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ ρ) (hρ : ρ < 1) :
    polydiscAreaSum f r ≤ polydiscAreaSum f (fun _ ↦ ρ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polydiscAreaSum_def, Finset.Nat.antidiagonalTuple_zero_succ]
  have hρ0 : 0 ≤ ρ := (hr ⟨0, hn⟩).1.trans (hr ⟨0, hn⟩).2
  have hrb j : |r j| < 1 := by rw [abs_of_nonneg (hr j).1]; exact (hr j).2.trans_lt hρ
  rw [polydiscAreaSum_def, polydiscAreaSum_def]
  exact (summable_polydiscAreaSum hf hrb).tsum_le_tsum (fun _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun j _ ↦ pow_nonneg (hr j).1 _) fun j _ ↦ pow_le_pow_left₀ (hr j).1 (hr j).2 _)
      (sq_nonneg _)) (by positivity))
    (summable_polydiscAreaSum hf fun _ ↦ by rwa [abs_of_nonneg hρ0])

/-- Nonnegativity of `polydiscAreaSum f r`. -/
theorem polydiscAreaSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) :
    0 ≤ polydiscAreaSum f r := by
  rw [polydiscAreaSum_def]; exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))

/-- For `1 ≤ n` and `|a| ≤ 1`, `coordZeroExtremal n hn a` is in `IsBoundedByOneOnPolydisc`. -/
theorem isBoundedByOneOnPolydisc_coordZeroExtremal {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : |a| ≤ 1) :
    IsBoundedByOneOnPolydisc n (coordZeroExtremal n hn a) := by
  let j₀ : Fin n := ⟨0, hn⟩; have hb := Complex.isBoundedByOneOnDisc_bohrExtremal ha
  have hm : MapsTo (fun z : Fin n → ℂ ↦ z j₀) (lpUnitBall ⊤ n) (ball 0 1) := fun _ hz ↦
    mem_ball_zero_iff.mpr (Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz j₀)
  rw [show coordZeroExtremal n hn a = fun z ↦ bohrExtremal a (z j₀) from
    funext (coordZeroExtremal_apply n hn a)]
  exact (isBoundedByOneOnPolydisc_def _ _).mpr
    ⟨hb.differentiableOn.comp (differentiable_apply j₀).differentiableOn hm, hb.mapsTo.comp hm⟩

/-- For `1 ≤ n` and `|a| ≤ 1`, `polydiscExtremalScaled n a` is in `IsBoundedByOneOnPolydisc`. -/
theorem isBoundedByOneOnPolydisc_polydiscExtremalScaled {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : |a| ≤ 1) :
    IsBoundedByOneOnPolydisc n (polydiscExtremalScaled n a) := by
  have hb := Complex.isBoundedByOneOnDisc_bohrExtremal ha
  let L : (Fin n → ℂ) → ℂ := fun z ↦ (n : ℂ)⁻¹ * ∑ j : Fin n, z j
  have hL : MapsTo L (lpUnitBall ⊤ n) (ball 0 1) := fun z hz ↦ by
    have hz' j := Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz j
    rw [mem_ball_zero_iff]; dsimp [L]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (inv_mul_lt_one₀ (Nat.cast_pos.mpr hn)).mpr <| (norm_sum_le _ _).trans_lt <|
      (Finset.sum_lt_sum (fun j _ ↦ (hz' j).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hz' ⟨0, hn⟩⟩
      ).trans_eq (by simp)
  rw [show polydiscExtremalScaled n a = fun z ↦ bohrExtremal a (L z) from funext fun z ↦ by
    simp only [polydiscExtremalScaled_apply, Complex.bohrExtremal_apply, L, div_eq_mul_inv]; ring]
  exact (isBoundedByOneOnPolydisc_def _ _).mpr
    ⟨hb.differentiableOn.comp ((Differentiable.fun_sum fun j _ ↦
      differentiable_apply j).const_mul _).differentiableOn hL, hb.mapsTo.comp hL⟩

/-! ### Section 3: Goluzin-Type Polydisc Bound, Sharpness, and Scaled-Extremal Disproof -/

private lemma lt_one_of_le_inv_sqrt_two {ρ : ℝ} (hρ2 : ρ ≤ 1 / Real.sqrt 2) : ρ < 1 :=
  hρ2.trans_lt ((div_lt_one (by positivity)).mpr
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)))

private lemma tsum_succ_mul_eq_tsum {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) * ‖taylorCoeffAtZero g (k + 1)‖ ^ 2 * ρ ^ (2 * (k + 1))) =
      ∑' k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero g k‖ ^ 2 * ρ ^ (2 * k) := by
  rw [(Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hg
    (by rwa [abs_of_nonneg hρ0])).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact tsum_congr fun k ↦ by push_cast; rfl

/-- Multidimensional Goluzin weighted quadratic inequality on `Complex.lpUnitBall ⊤ n` for
`0 ≤ ρ ≤ 1 / Real.sqrt 2`. -/
theorem lemma1_part_a {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsBoundedByOneOnPolydisc n f)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 1 / Real.sqrt 2) :
    (∑' k : ℕ, (k + 1 : ℝ) *
      (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) * ρ ^ (2 * (k + 1))) ≤
      ρ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2 := by
  have hρ1 := lt_one_of_le_inv_sqrt_two hρ2
  refine (tsum_congr fun k ↦ by ring).trans_le (tsum_weight_mul_sum_norm_sq_le_of_slice_bound f hf
    (fun k ↦ (k + 1 : ℝ) * ρ ^ (2 * (k + 1))) (fun _ ↦ by positivity) _ fun g hg hg0 N ↦ ?_).2
  refine ((Finset.sum_congr rfl fun _ _ ↦ by ring).trans_le
    ((Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hg.differentiableOn
      (by rwa [abs_of_nonneg hρ0])).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)).trans ?_
  rw [tsum_succ_mul_eq_tsum hg.differentiableOn hρ0 hρ1, ← hg0]
  exact hg.tsum_mul_norm_taylorCoeffAtZero_sq_le hρ0 hρ2

/-- Corollary of `lemma1_part_a` for `polydiscAreaSum f r` when `∀ j, 0 ≤ r j ∧ r j ≤ ρ` and
`0 ≤ ρ ≤ 1 / Real.sqrt 2`. -/
theorem polydiscAreaSum_le_of_le_inv_sqrt_two {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {r : Fin n → ℝ} {ρ : ℝ}
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 1 / Real.sqrt 2) :
    polydiscAreaSum f r ≤ ρ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2 := by
  refine (polydiscAreaSum_le_radial hf.differentiableOn hr (lt_one_of_le_inv_sqrt_two hρ2)).trans ?_
  rw [polydiscAreaSum_const]; exact lemma1_part_a hf hρ0 hρ2

private lemma holomorphicTaylorCoeff_coordZeroExtremal {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : |a| < 1)
    (α : Fin n → ℕ) :
    holomorphicTaylorCoeff (coordZeroExtremal n hn a) 0 α =
      if α = Pi.single ⟨0, hn⟩ (α ⟨0, hn⟩) then
        taylorCoeffAtZero (Complex.bohrExtremal a) (α ⟨0, hn⟩) else 0 := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩; let e : ℕ → Fin n → ℕ := fun m ↦ Pi.single j₀ m
  let c : (Fin n → ℕ) → ℂ := fun β ↦
    if β = e (β j₀) then taylorCoeffAtZero (Complex.bohrExtremal a) (β j₀) else 0
  have ho := Complex.isOpen_lpUnitBall le_top n
  have hc := Complex.isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n
  have hd := (isBoundedByOneOnPolydisc_coordZeroExtremal hn ha.le).differentiableOn
  have huniq : holomorphicTaylorCoeff (coordZeroExtremal n hn a) 0 = c := by
    refine (Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (Complex.nonempty_lpUnitBall ENNReal.zero_lt_top n) ho hc hd).unique
      (fun _ hz ↦ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt ho hc hd hz)
      fun z hz ↦ ?_
    have hinj : Function.Injective e := fun _ _ h ↦ by simpa [e] using congr_fun h j₀
    refine (hinj.hasSum_iff fun β hβ ↦ by
      simp [c, e, show β ≠ e (β j₀) from fun h ↦ hβ ⟨β j₀, h.symm⟩]).mp ?_
    rw [coordZeroExtremal_apply]
    refine (Complex.hasSum_taylorCoeffAtZero_mul_pow (Complex.isUnitDiscSelfMap_bohrExtremal ha).1
      (mem_ball_zero_iff.mpr (Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top
        hz j₀))).congr_fun fun m ↦ ?_
    have hp : (∏ j : Fin n, z j ^ e m j) = z j₀ ^ m := (Finset.prod_eq_single j₀
      (fun _ _ hj ↦ by simp [e, Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h)
      ).trans (by simp [e])
    simp [e, c, hp, smul_eq_mul, mul_comm]
  exact congr_fun huniq α

private lemma sum_antidiagonalTuple_coordZeroExtremal {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : |a| < 1)
    (k : ℕ) :
    (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff (coordZeroExtremal n hn a) 0 α‖ ^ 2) =
      ‖taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 := by
  let j₀ : Fin n := ⟨0, hn⟩
  refine (Finset.sum_eq_single (Pi.single j₀ (k + 1)) (fun α hα hne ↦ ?_)
    (fun h ↦ absurd (mem_antidiagonalTuple.mpr (by simp)) h)).trans
    (by simp [holomorphicTaylorCoeff_coordZeroExtremal hn ha, j₀])
  have hnot : α ≠ Pi.single j₀ (α j₀) := fun heq ↦ hne <| by
    have hm : α j₀ = k + 1 := by
      have h := mem_antidiagonalTuple.mp hα
      rw [heq, Finset.sum_pi_single'] at h
      simpa [Finset.mem_univ j₀] using h
    exact heq.trans (hm ▸ rfl)
  simp [holomorphicTaylorCoeff_coordZeroExtremal hn ha α, j₀, hnot]

/-- Exact equality in `lemma1_part_a` on `coordZeroExtremal n hn a`. -/
theorem lemma1_part_a_eq_coordZeroExtremal {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : |a| < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) *
      (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff (coordZeroExtremal n hn a) 0 α‖ ^ 2) *
          ρ ^ (2 * (k + 1))) =
      ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  simp_rw [sum_antidiagonalTuple_coordZeroExtremal hn ha]
  rw [tsum_succ_mul_eq_tsum (Complex.isUnitDiscSelfMap_bohrExtremal ha).1 hρ0 hρ1]
  exact Complex.tsum_mul_norm_taylorCoeffAtZero_sq_bohrExtremal ha hρ0 hρ1

private lemma mem_antidiagonalTuple_one_iff {n : ℕ} {α : Fin n → ℕ} :
    α ∈ antidiagonalTuple n 1 ↔ ∃ j : Fin n, α = Pi.single j 1 := by
  rw [mem_antidiagonalTuple]; refine ⟨fun hsum ↦ ?_, by rintro ⟨j, rfl⟩; simp⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin n, α i ≠ 0)
  have hle := Finset.single_le_sum (fun k _ ↦ Nat.zero_le (α k)) (Finset.mem_univ j)
  refine ⟨j, funext fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [show α i = 1 by omega]
  · have := Nat.add_le_add_right (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (α k))
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)) (α j)
    rw [Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)] at this
    simp [Pi.single_eq_of_ne hij, show α i = 0 by omega]

private lemma coeff_single_one_eq_slice {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (lpUnitBall ⊤ n)) (j : Fin n) :
    holomorphicTaylorCoeff f 0 (Pi.single j (1 : ℕ)) =
      taylorCoeffAtZero (fun t : ℂ ↦ f (t • Pi.single j (1 : ℂ))) 1 := by
  rw [taylorCoeffAtZero_slice hf
    (fun i ↦ by by_cases hij : i = j <;> simp [Pi.single_eq_of_ne, hij]) 1,
    Complex.homogTaylorPoly_def, Finset.sum_eq_single (Pi.single j (1 : ℕ))]
  · rw [Finset.prod_eq_single j (fun _ _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  · intro α hα hne; obtain ⟨i, rfl⟩ := mem_antidiagonalTuple_one_iff.mp hα
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Pi.single_eq_of_ne (fun h : i = j ↦ hne (h ▸ rfl))]), mul_zero]
  · exact fun h ↦ absurd (mem_antidiagonalTuple_one_iff.mpr ⟨j, rfl⟩) h

private lemma polydiscExtremalScaled_slice (n : ℕ) (a : ℝ) (w : Fin n → ℂ) (t : ℂ) :
    polydiscExtremalScaled n a (t • w) =
      Complex.bohrExtremal a (((n : ℂ)⁻¹ * ∑ j : Fin n, w j) * t) := by
  simp only [polydiscExtremalScaled_apply, Complex.bohrExtremal_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, div_eq_mul_inv]; ring

private lemma sum_antidiagonalTuple_one_polydiscExtremalScaled {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : |a| < 1) :
    (∑ α ∈ antidiagonalTuple n 1,
      ‖holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2) = (1 - a ^ 2) ^ 2 / n := by
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha.le
  have hn_norm : ‖(n : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have ha2 : 0 ≤ 1 - a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg a, ha]
  have hcoeff (j : Fin n) :
      ‖holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 (Pi.single j 1)‖ ^ 2 =
        (1 - a ^ 2) ^ 2 / (n : ℝ) ^ 2 := by
    rw [coeff_single_one_eq_slice hf.differentiableOn j,
      show (fun t : ℂ ↦ polydiscExtremalScaled n a (t • Pi.single j (1 : ℂ))) =
        fun t : ℂ ↦ Complex.bohrExtremal a ((n : ℂ)⁻¹ * t) from
        funext fun t ↦ by rw [polydiscExtremalScaled_slice]; simp,
      Complex.taylorCoeffAtZero_comp_mul (Complex.isUnitDiscSelfMap_bohrExtremal ha).1 hn_norm 1,
      pow_one, Complex.taylorCoeffAtZero_bohrExtremal_succ ha 0, pow_zero, mul_one, norm_mul,
      norm_inv, Complex.norm_natCast, norm_neg, Complex.norm_of_nonneg ha2, mul_pow, inv_pow,
      inv_mul_eq_div]
  have himg : antidiagonalTuple n 1 =
      (Finset.univ : Finset (Fin n)).image (fun j ↦ Pi.single j 1) := by
    ext α; simp only [mem_antidiagonalTuple_one_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  rw [himg, Finset.sum_image fun j₁ _ j₂ _ h ↦ by
    by_contra hne; have := congr_fun h j₁; simp [Pi.single_eq_of_ne hne] at this]
  simp_rw [hcoeff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr hn).ne']

private lemma sum_antidiagonalTuple_succ_polydiscExtremalScaled_le {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : |a| < 1) (k : ℕ) :
    (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2) ≤
      ‖taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 := by
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha.le
  rw [sum_norm_sq_holomorphicTaylorCoeff_eq_torusIntegral]
  refine inv_two_pi_pow_mul_setIntegral_le (Continuous.pow (((Complex.differentiable_homogTaylorPoly
    (polydiscExtremalScaled n a) (k + 1)).continuous.comp
    (TauCeti.continuous_torusMap 0 (fun _ ↦ 1))).norm) 2).integrableOn_Icc fun θ _ ↦ ?_
  let w := torusMap 0 (fun _ ↦ 1) θ; let u : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, w j
  have hw j : ‖w j‖ ≤ 1 := (norm_torusMap_unit θ j).le
  have hu : ‖u‖ ≤ 1 := by
    dsimp [u]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (inv_mul_le_one₀ (Nat.cast_pos.mpr hn)).mpr
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hw j).trans_eq (by simp)))
  rw [← taylorCoeffAtZero_slice hf.differentiableOn hw (k + 1),
    show (fun t : ℂ ↦ polydiscExtremalScaled n a (t • w)) =
      fun t : ℂ ↦ Complex.bohrExtremal a (u * t) from funext (polydiscExtremalScaled_slice n a w),
    Complex.taylorCoeffAtZero_comp_mul (Complex.isUnitDiscSelfMap_bohrExtremal ha).1 hu (k + 1),
    norm_mul, norm_pow, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hu))

private lemma scaledExtremal_strict_lt_of_weights {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {w : ℕ → ℝ} (hw0 : 0 < w 0) (hw : ∀ k, 0 ≤ w k)
    (hs_f : Summable fun k : ℕ ↦ w k * ∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2)
    (hs_1d : Summable fun k : ℕ ↦ w k * ‖taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2) :
    (∑' k : ℕ, w k * ∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2) <
      ∑' k : ℕ, w k * ‖taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hn1 : 1 ≤ n := by omega
  rw [hs_f.tsum_eq_zero_add, hs_1d.tsum_eq_zero_add]
  refine add_lt_add_of_lt_of_le ?_ (((summable_nat_add_iff 1).mpr hs_f).tsum_le_tsum (fun k ↦
    mul_le_mul_of_nonneg_left (sum_antidiagonalTuple_succ_polydiscExtremalScaled_le hn1 ha_abs
      (k + 1)) (hw (k + 1))) ((summable_nat_add_iff 1).mpr hs_1d))
  rw [sum_antidiagonalTuple_one_polydiscExtremalScaled hn1 ha_abs,
    Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩ 0, pow_zero, mul_one]
  exact mul_lt_mul_of_pos_left (div_lt_self (sq_pos_of_pos (by nlinarith))
    (by exact_mod_cast (by omega : 1 < n))) hw0

/-- Standard-Lean-axioms disproof of the scaled-extremal evaluation in `L307` (`Eq-3.11`) for
`2 ≤ n`, `0 < a < 1`, and `0 < ρ ≤ 1 / Real.sqrt 2`. -/
theorem lemma1_part_a_scaledExtremal_strict_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 1 / Real.sqrt 2) :
    (∑' k : ℕ, (k + 1 : ℝ) *
      (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2) *
          ρ ^ (2 * (k + 1))) <
      ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hρ1 := lt_one_of_le_inv_sqrt_two hρ2
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled (by omega : 1 ≤ n) ha_abs.le
  let w : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * ρ ^ (2 * (k + 1))
  have hs_f : Summable fun k ↦ w k * ∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2 :=
    (summable_polydiscAreaSum hf.differentiableOn (fun _ ↦ by rwa [abs_of_pos hρ0])).congr
      fun k ↦ by dsimp [w]; push_cast; rw [sum_antidiagonalTuple_mul_pow_const]; ring
  have hs_1d : Summable fun k : ℕ ↦
      w k * ‖taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 :=
    (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
      (Complex.isUnitDiscSelfMap_bohrExtremal ha_abs).1 (by rwa [abs_of_pos hρ0])).congr
      fun k ↦ by dsimp [w]; ring
  have hlt := scaledExtremal_strict_lt_of_weights hn ha0 ha1 (by dsimp [w]; positivity)
    (fun k ↦ by dsimp [w]; positivity) hs_f hs_1d
  rw [← Complex.tsum_mul_norm_taylorCoeffAtZero_sq_bohrExtremal ha_abs hρ0.le hρ1,
    ← tsum_succ_mul_eq_tsum (Complex.isUnitDiscSelfMap_bohrExtremal ha_abs).1 hρ0.le hρ1]
  convert hlt using 1 <;> exact tsum_congr fun k ↦ by dsimp [w]; ring

/-! ### Section 4: Kayumov–Ponnusamy Quadratic Polydisc Bound, Sharpness, and Disproof -/

private lemma sum_norm_sq_eq_zero_of_norm_zero_eq_one {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) (hf1 : ‖f 0‖ = 1) (k : ℕ) :
    (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) = 0 := by
  have h := summable_sum_norm_sq_succ_and_le hf; rw [hf1, one_pow, sub_self] at h
  exact le_antisymm ((h.1.le_tsum k fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
    h.2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma summable_and_le_part_b {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) (ha0 : ‖f 0‖ < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Summable (fun k : ℕ ↦ (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) * u ^ (k + 1)) ∧
    (∑' k : ℕ, (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) * u ^ (k + 1)) ≤
      u * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u) := by
  have hres := tsum_weight_mul_sum_norm_sq_le_of_slice_bound f hf (fun k ↦ u ^ (k + 1))
    (fun k ↦ pow_nonneg hu0 _) (u * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u)) fun g hg hg0 N ↦
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans_le
        (((hg.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hu0 hu1).sum_le_tsum
          (Finset.range N) (fun _ _ ↦ by positivity)).trans (by
            simpa [hg0] using hg.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le (by rwa [hg0])
              hu0 hu1))
  exact ⟨hres.1.congr fun k ↦ mul_comm _ _, (tsum_congr fun k ↦ mul_comm _ _).trans_le hres.2⟩

/-- Multidimensional Kayumov–Ponnusamy quadratic coefficient inequality on `Complex.lpUnitBall ⊤ n`
for `0 ≤ ρ < 1` (covering both `‖f 0‖ < 1` and `‖f 0‖ = 1`). -/
theorem lemma1_part_b {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsBoundedByOneOnPolydisc n f)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) * ρ ^ (k + 1)) ≤
      ρ * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ) := by
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hf1 | ha0
  · simp [sum_norm_sq_eq_zero_of_norm_zero_eq_one hf hf1, hf1]
  · exact (summable_and_le_part_b hf ha0 hρ0 hρ1.le).2

/-- Exact equality in `lemma1_part_b` on `coordZeroExtremal n hn a`. -/
theorem lemma1_part_b_eq_coordZeroExtremal {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : |a| < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff (coordZeroExtremal n hn a) 0 α‖ ^ 2) * ρ ^ (k + 1)) =
      ρ * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ) := by
  simp_rw [sum_antidiagonalTuple_coordZeroExtremal hn ha]
  exact Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha hρ0 hρ1.le

/-- Standard-Lean-axioms disproof of the scaled-extremal evaluation in `L334` for `2 ≤ n`,
`0 < a < 1`, and `0 < ρ < 1`. -/
theorem lemma1_part_b_scaledExtremal_strict_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, (∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2) * ρ ^ (k + 1)) <
      ρ * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ) := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled (by omega : 1 ≤ n) ha_abs.le
  have ha0_f : ‖polydiscExtremalScaled n a 0‖ < 1 := by
    simpa [polydiscExtremalScaled_apply, Complex.norm_of_nonneg ha0.le] using ha_abs
  have hlt := scaledExtremal_strict_lt_of_weights hn ha0 ha1 (pow_pos hρ0 1)
    (fun k ↦ pow_nonneg hρ0.le _)
    (((summable_and_le_part_b hf ha0_f hρ0.le hρ1.le).1).congr fun _ ↦ mul_comm _ _)
    (((Complex.isUnitDiscSelfMap_bohrExtremal ha_abs
      ).summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hρ0.le hρ1.le).congr fun _ ↦ mul_comm _ _)
  rw [← Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha_abs hρ0.le hρ1.le]
  convert hlt using 1 <;> exact tsum_congr fun k ↦ mul_comm _ _

/-! ### Section 5: Repaired Tail Majorant Estimate, Literal Refutation, and Schwarz–Pick -/

private lemma card_antidiagonalTuple_le_pow (n m : ℕ) :
    (antidiagonalTuple n m).card ≤ n ^ m := by
  classical
  induction m with
  | zero => simp [Finset.Nat.antidiagonalTuple_zero_right]
  | succ m ih =>
    let step : Fin n × (Fin n → ℕ) → Fin n → ℕ := fun ⟨j, β⟩ i ↦ if i = j then β i + 1 else β i
    have hsub : antidiagonalTuple n (m + 1) ⊆
        (Finset.univ ×ˢ antidiagonalTuple n m).image step := by
      intro α hα; have hm := mem_antidiagonalTuple.mp hα
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin n, α i ≠ 0)
      refine Finset.mem_image.mpr ⟨(j, fun i ↦ if i = j then α i - 1 else α i),
        Finset.mem_product.mpr ⟨Finset.mem_univ j, mem_antidiagonalTuple.mpr ?_⟩,
        funext fun i ↦ by by_cases h : i = j <;> simp [step, h]; omega⟩
      have hsp : (∑ i : Fin n, if i = j then α i - 1 else α i) + 1 = ∑ i : Fin n, α i := by
        rw [show (1 : ℕ) = ∑ i : Fin n, if i = j then 1 else 0 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : i = j <;> simp [h]; omega
      dsimp only; omega
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans <| by
      simpa [Finset.card_product, pow_succ'] using Nat.mul_le_mul_left n ih

private lemma tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hsa : Summable fun k ↦ a k ^ 2) (hsb : Summable fun k ↦ b k ^ 2) :
    ∑' k : ℕ, a k * b k ≤ Real.sqrt (∑' k : ℕ, a k ^ 2) * Real.sqrt (∑' k : ℕ, b k ^ 2) := by
  have hfin s : ∑ k ∈ s, a k * b k ≤
      Real.sqrt (∑' k : ℕ, a k ^ 2) * Real.sqrt (∑' k : ℕ, b k ^ 2) :=
    (Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans <| mul_le_mul
      (hsa.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hsb.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)
  exact (summable_of_sum_le (fun k ↦ mul_nonneg (ha k) (hb k)) hfin).tsum_le_of_sum_le hfin

private lemma sum_norm_holomorphicTaylorCoeff_sq_le {n : ℕ} (f : (Fin n → ℂ) → ℂ) (k : ℕ) :
    (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖) ^ 2 ≤
      (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) *
        (n : ℝ) ^ (k + 1) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (antidiagonalTuple n (k + 1))
    (fun α ↦ ‖holomorphicTaylorCoeff f 0 α‖) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_antidiagonalTuple_le_pow n (k + 1)) (by positivity))

private lemma polydiscTailMajorant_const_le_of_weighted_l2 {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {ρ u q B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hu0 : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1) (huq : u * q = (n : ℝ) * ρ ^ 2)
    (hsa : Summable fun k : ℕ ↦
      (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) * u ^ (k + 1))
    (hB : (∑' k : ℕ, (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) * u ^ (k + 1)) ≤ B) :
    polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) ≤ Real.sqrt B * Real.sqrt (q / (1 - q)) := by
  rw [polydiscTailMajorant_const_real f hρ0]
  let c α := ‖holomorphicTaylorCoeff f 0 α‖
  let a k := Real.sqrt ((∑ α ∈ antidiagonalTuple n (k + 1), c α ^ 2) * u ^ (k + 1))
  let b k := Real.sqrt (q ^ (k + 1))
  have ha_sq k : a k ^ 2 = (∑ α ∈ antidiagonalTuple n (k + 1), c α ^ 2) * u ^ (k + 1) :=
    Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (pow_nonneg hu0 _))
  have hb_eq : (fun k : ℕ ↦ b k ^ 2) = fun k ↦ q * q ^ k :=
    funext fun k ↦ by rw [Real.sq_sqrt (pow_nonneg hq0 _), pow_succ']
  have hsa' : Summable fun k ↦ a k ^ 2 := by simpa [ha_sq] using hsa
  have hsb : Summable fun k ↦ b k ^ 2 :=
    hb_eq.symm ▸ (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hterm_le k : (∑ α ∈ antidiagonalTuple n (k + 1), c α) * ρ ^ (k + 1) ≤ a k * b k := by
    rw [← Real.sqrt_mul (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (pow_nonneg hu0 _))]
    refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
    calc (∑ α ∈ antidiagonalTuple n (k + 1), c α) ^ 2 * (ρ ^ 2) ^ (k + 1)
        ≤ ((∑ α ∈ antidiagonalTuple n (k + 1), c α ^ 2) * (n : ℝ) ^ (k + 1)) * (ρ ^ 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (sum_norm_holomorphicTaylorCoeff_sq_le f k) (by positivity)
      _ = (∑ α ∈ antidiagonalTuple n (k + 1), c α ^ 2) * u ^ (k + 1) * q ^ (k + 1) := by
          rw [mul_assoc, ← mul_pow, ← huq, mul_pow, mul_assoc]
  have hs_lhs := (summable_polydiscTailMajorant hf.differentiableOn
    (const_real_mem_lpUnitBall hρ0 hρ1)).congr fun k ↦ sum_antidiagonalTuple_tail_const f k hρ0
  have hs_ab : Summable fun k ↦ a k * b k := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by nlinarith [sq_nonneg (a k - b k)]) ((hsa'.add hsb).div_const 2)
  refine (hs_lhs.tsum_le_tsum hterm_le hs_ab).trans ((tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hsa' hsb).trans ?_)
  rw [show ∑' k : ℕ, b k ^ 2 = q / (1 - q) from by
    rw [hb_eq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((tsum_congr ha_sq).trans_le hB))
    (Real.sqrt_nonneg _)

/-- Domain-guarded Case 1 (`ρ ≤ ‖f 0‖` and `n * ‖f 0‖ * ρ < 1`) of `lemma1_part_c`. -/
theorem lemma1_part_c_of_le_norm_zero {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρf : ρ ≤ ‖f 0‖) (hdom : (n : ℝ) * ‖f 0‖ * ρ < 1) :
    polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) ≤
      Real.sqrt n * ρ * (1 - ‖f 0‖ ^ 2) / (1 - n * ‖f 0‖ * ρ) := by
  have hq_pos : 0 < 1 - (n : ℝ) * ‖f 0‖ * ρ := sub_pos.mpr hdom
  rcases eq_or_lt_of_le hρ0 with rfl | hρ0_pos
  · rw [polydiscTailMajorant_const_real f le_rfl]; simp
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hf1 | ha0
  · have hterm0 k : (∑ α ∈ antidiagonalTuple n (k + 1), ‖holomorphicTaylorCoeff f 0 α‖) = 0 := by
      have hsq := sum_norm_holomorphicTaylorCoeff_sq_le f k
      rw [sum_norm_sq_eq_zero_of_norm_zero_eq_one hf hf1 k, zero_mul] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    simp [polydiscTailMajorant_const_real f hρ0, hterm0, hf1]
  have ha0_pos : 0 < ‖f 0‖ := hρ0_pos.trans_le hρf
  have ha2 : 0 ≤ 1 - ‖f 0‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha0.le)
  set u : ℝ := ρ / ‖f 0‖; set q : ℝ := (n : ℝ) * ‖f 0‖ * ρ
  have hu0 : 0 ≤ u := div_nonneg hρ0 ha0_pos.le
  have hu1 : u ≤ 1 := (div_le_one ha0_pos).mpr hρf
  have h_uq : u * q = (n : ℝ) * ρ ^ 2 := by dsimp [u, q]; field_simp [ha0_pos.ne']
  have hkp := summable_and_le_part_b hf ha0 hu0 hu1
  refine (polydiscTailMajorant_const_le_of_weighted_l2 hf hρ0 hρ1 hu0 (by positivity) hdom h_uq
    hkp.1 hkp.2).trans ?_
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 - q ≤ 1 - ‖f 0‖ ^ 2 * u := by
    rw [show ‖f 0‖ ^ 2 * u = ‖f 0‖ * ρ by dsimp [u]; rw [sq, mul_assoc, mul_div_cancel₀ _
      ha0_pos.ne']]
    dsimp [q]; nlinarith [mul_nonneg ha0_pos.le hρ0]
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hu0 (sq_nonneg _)) (by linarith))]
  refine (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    hq_pos hden) (by positivity)).trans_eq ?_)).trans_eq (Real.sqrt_sq (by positivity))
  rw [div_mul_div_comm, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← sq (1 - q)]
  congr 1; rw [show u * (1 - ‖f 0‖ ^ 2) ^ 2 * q = u * q * (1 - ‖f 0‖ ^ 2) ^ 2 by ring, h_uq]

/-- Domain-guarded Case 2 (`‖f 0‖ < ρ` and `n * ρ ^ 2 < 1`) of `lemma1_part_c`. -/
theorem lemma1_part_c_of_norm_zero_lt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdom : (n : ℝ) * ρ ^ 2 < 1) :
    polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) ≤
      Real.sqrt n * ρ * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - n * ρ ^ 2) := by
  have h1 := summable_sum_norm_sq_succ_and_le hf
  refine (polydiscTailMajorant_const_le_of_weighted_l2 hf hρ0 hρ1 zero_le_one (by positivity) hdom
    (by ring) (by simpa using h1.1) (by simpa using h1.2)).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hρ0]; ring

/-- **Repaired multidimensional tail majorant bound** under the sharp domain guards
`n * ‖f 0‖ * ρ < 1` (Case 1) and `n * ρ ^ 2 < 1` (Case 2). -/
theorem lemma1_part_c {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (ρ ≤ ‖f 0‖ → (n : ℝ) * ‖f 0‖ * ρ < 1 →
      polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) ≤
        Real.sqrt n * ρ * (1 - ‖f 0‖ ^ 2) / (1 - n * ‖f 0‖ * ρ)) ∧
    (‖f 0‖ < ρ → (n : ℝ) * ρ ^ 2 < 1 →
      polydiscTailMajorant f (fun _ ↦ (ρ : ℂ)) ≤
        Real.sqrt n * ρ * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - n * ρ ^ 2)) :=
  ⟨fun hρf hdom ↦ lemma1_part_c_of_le_norm_zero hn hf hρ0 hρ1 hρf hdom,
   fun _ hdom ↦ lemma1_part_c_of_norm_zero_lt hf hρ0 hρ1 hdom⟩

/-- Standard-Lean-axioms disproof of the unguarded inequalities in `L236–240` under all
standing Section 1.3 (`r_j > 0`) and Lemma 1 (`ρ = ‖r‖_∞`) hypotheses: Case 1 fails even with
nonzero denominator `n * ‖f 0‖ * ρ ≠ 1`, and Case 2 violates the radical positivity condition
`0 < 1 - n * ρ ^ 2` and geometric-series summability required by `L342–346`. -/
theorem lemma1_part_c_literal_refutation :
    (¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) (ρ : ℝ),
      1 ≤ n → IsBoundedByOneOnPolydisc n f →
      (∀ j, 0 < r j ∧ r j ≤ ρ) → (∃ j, r j = ρ) →
      ρ < 1 → ρ ≤ ‖f 0‖ → (n : ℝ) * ‖f 0‖ * ρ ≠ 1 →
      polydiscTailMajorant f (fun j ↦ (r j : ℂ)) ≤
        Real.sqrt n * ρ * (1 - ‖f 0‖ ^ 2) / (1 - n * ‖f 0‖ * ρ)) ∧
    (∃ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) (ρ : ℝ),
      1 ≤ n ∧ IsBoundedByOneOnPolydisc n f ∧
      (∀ j, 0 < r j ∧ r j ≤ ρ) ∧ (∃ j, r j = ρ) ∧
      ρ < 1 ∧ ‖f 0‖ < ρ ∧
      1 - (n : ℝ) * ρ ^ 2 ≤ 0 ∧
      ¬ Summable (fun k : ℕ ↦ ((n : ℝ) * ρ ^ 2) ^ (k + 1))) := by
  constructor
  · intro hall
    let f : (Fin 2 → ℂ) → ℂ := coordZeroExtremal 2 (by norm_num) (3 / 4)
    have hf : IsBoundedByOneOnPolydisc 2 f :=
      isBoundedByOneOnPolydisc_coordZeroExtremal (by norm_num) (by norm_num)
    have hf0 : ‖f 0‖ = 3 / 4 := by
      simp [f, coordZeroExtremal_apply, Complex.bohrExtremal_apply]
    have hb := hall 2 f (fun _ ↦ 3 / 4) (3 / 4) (by norm_num) hf
      (fun _ ↦ ⟨by norm_num, le_rfl⟩) ⟨0, rfl⟩ (by norm_num) (by rw [hf0])
      (by rw [hf0]; norm_num)
    have hrhs : Real.sqrt 2 * (3 / 4) * (1 - ‖f 0‖ ^ 2) / (1 - 2 * ‖f 0‖ * (3 / 4)) < 0 := by
      rw [hf0]
      exact div_neg_of_pos_of_neg
        (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) (by norm_num))
        (by norm_num)
    linarith [polydiscTailMajorant_nonneg f (fun _ ↦ ((3 / 4 : ℝ) : ℂ)),
      show (polydiscTailMajorant f fun _ ↦ ((3 / 4 : ℝ) : ℂ)) ≤
        Real.sqrt 2 * (3 / 4) * (1 - ‖f 0‖ ^ 2) / (1 - 2 * ‖f 0‖ * (3 / 4)) by simpa using hb]
  · let f : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0
    have hf : IsBoundedByOneOnPolydisc 2 f := (isBoundedByOneOnPolydisc_def _ _).mpr
      ⟨(differentiable_apply 0).differentiableOn, fun z hz ↦ mem_closedBall_zero_iff.mpr
        (Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz 0).le⟩
    refine ⟨2, f, (fun _ ↦ 4 / 5), 4 / 5, by norm_num, hf,
      (fun _ ↦ ⟨by norm_num, le_rfl⟩), ⟨0, rfl⟩, by norm_num, by simp [f], by norm_num, ?_⟩
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hge : ∀ k : ℕ, (1 : ℝ) ≤ ((2 : ℝ) * (4 / 5 : ℝ) ^ 2) ^ (k + 1) := fun k ↦
      one_le_pow₀ (by norm_num)
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
    norm_num at hle0

/-- **Multivariate Schwarz–Pick origin inequality** on `Complex.lpUnitBall ⊤ n`. -/
theorem lemma2_schwarz_pick {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} (hz : z ∈ Complex.lpUnitBall ⊤ n) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hz_lt : ‖z‖ < 1 := by
    have h := Complex.mem_lpUnitBall_iff.mp hz; rwa [PiLp.norm_toLp] at h
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let w : Fin n → ℂ := ((‖z‖ : ℂ)⁻¹) • z
  have hw j : ‖w j‖ ≤ 1 := by
    rw [show w j = (‖z‖ : ℂ)⁻¹ * z j from rfl, norm_mul, norm_inv,
      Complex.norm_of_nonneg hz_pos.le]
    exact (inv_mul_le_one₀ hz_pos).mpr (norm_le_pi_norm z j)
  have hsp := (isBoundedByOneOnDisc_slice hf hw).norm_apply_le
    (mem_ball_zero_iff.mpr (by rw [Complex.norm_of_nonneg hz_pos.le]; exact hz_lt))
  rw [show ((‖z‖ : ℂ) • w) = z by ext j; simp [w, Complex.ofReal_ne_zero.mpr hz_pos.ne'],
    zero_smul, Complex.norm_of_nonneg hz_pos.le] at hsp
  linarith [show (‖z‖ + ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖) = (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) by ring]

end Papers.arxiv_2512_06419
