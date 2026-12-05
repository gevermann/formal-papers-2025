module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.SimplexOptimization

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Spectral Discretization and Dirichlet Gamma-Ratio Asymptotics

This module proves Step `(ii) Discretization` (`\label{eq:rigid}`–`\label{eq:expt}`, lines
235–257) and the Stirling / factorial Gamma-ratio asymptotics (`\label{eq:maxim}`, lines 261–268)
of Section 4 of Banerjee and Jana (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.blockLevel`:
  piecewise constant spectral profile on `Fin (K + 1)` assigning `J + J⁻¹` to the spike block `0`
  and `lamTilde i.castSucc` to bulk block `i.succ`.
- `Papers.arxiv_2511_18439.abs_diagFreeEnergy_sub_blockLevel_le`:
  explicit discretization bound comparing `diagFreeEnergy lam β` with
  `diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β`.
- `Papers.arxiv_2511_18439.spikeBlockCard`,
  `Papers.arxiv_2511_18439.dirichletNormConst`,
  `Papers.arxiv_2511_18439.dirichletNormConst_pos`,
  `Papers.arxiv_2511_18439.tendsto_log_dirichletNormConst_div_n`:
  Stirling / factorial asymptotics `(1 / n) * log (Γ(n / 2) / ∏ i, Γ(m_i / 2)) → (1 / 2) * log K`
  (`\label{eq:maxim}`, lines 264–268).

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 4 (`(ii) Discretization`, `\label{eq:rigid}`–`\label{eq:expt}`, lines 235–257):
  `blockLevel`, `abs_diagFreeEnergy_sub_blockLevel_le`.
- Section 4 (`(iii) Optimization` Gamma asymptotics, lines 261–268):
  `spikeBlockCard`, `dirichletNormConst`, `tendsto_log_dirichletNormConst_div_n`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2511_18439

/-! ### 1. Discretized Spectral Profile and Partition Function Comparison -/

section Discretization

/-- Piecewise constant spectral profile on `Fin (K + 1)` assigning `J + J⁻¹` to the two-spike
block `0` and `lamTilde i.castSucc` to bulk block `i.succ`. -/
def blockLevel (J : ℝ) {K : ℕ} (lamTilde : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  Fin.cases (J + J⁻¹) (fun i : Fin K ↦ lamTilde i.castSucc)

@[simp]
theorem blockLevel_zero (J : ℝ) {K : ℕ} (lamTilde : Fin (K + 1) → ℝ) :
    blockLevel J lamTilde 0 = J + J⁻¹ := rfl

@[simp]
theorem blockLevel_succ (J : ℝ) {K : ℕ} (lamTilde : Fin (K + 1) → ℝ) (i : Fin K) :
    blockLevel J lamTilde i.succ = lamTilde i.castSucc := rfl

private theorem sum_sq_eq_one_of_mem_sphere {n : ℕ}
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ j : Fin n, (η.val.ofLp j) ^ 2 = 1 := by
  have hnorm : ‖η.val‖ = 1 := by simp
  have hsq : ‖η.val‖ ^ 2 = ∑ j : Fin n, (η.val.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  linarith [show ‖η.val‖ ^ 2 = 1 by rw [hnorm]; norm_num]

/-- Explicit discretization bound comparing `diagFreeEnergy lam β` with the block-constant
diagonal free energy `diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β`
(`\label{eq:rigid}`, line 245). -/
theorem abs_diagFreeEnergy_sub_blockLevel_le {n K : ℕ} (hK : 0 < K) (hn : K + 2 ≤ n)
    {J c β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    {lam : Fin n → ℝ} {lamTilde : Fin (K + 1) → ℝ}
    (hlam0 : lam ⟨0, by omega⟩ = J + J⁻¹)
    (hlam1 : lam ⟨1, by omega⟩ = J + J⁻¹ - c / (n : ℝ))
    (hbulk : ∀ r : Fin (n - 2),
      |lam ⟨r.val + 2, by omega⟩ - lamTilde (spikeBlockAssign n K hK r).castSucc| ≤ ε) :
    |diagFreeEnergy lam β -
        diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β| ≤
      ((n : ℝ) * β / 2) * (|c| / (n : ℝ) + ε) := by
  let lamDisc : Fin n → ℝ := blockLevel J lamTilde ∘ spikeBlockMap n K hK
  let δ : ℝ := ((n : ℝ) * β / 2) * (|c| / (n : ℝ) + ε)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hcoord_diff : ∀ j : Fin n, |lam j - lamDisc j| ≤ |c| / (n : ℝ) + ε := by
    intro j
    rcases j with ⟨idx, hj⟩
    match idx with
    | 0 =>
      simp only [lamDisc, Function.comp_apply, hlam0, spikeBlockMap_zero (n := n) hK (by omega),
        blockLevel_zero, sub_self, abs_zero]
      exact add_nonneg (div_nonneg (abs_nonneg c) (Nat.cast_nonneg n)) hε
    | 1 =>
      simp only [lamDisc, Function.comp_apply, hlam1, spikeBlockMap_one (n := n) hK (by omega),
        blockLevel_zero, sub_sub_cancel_left, abs_neg, abs_div, Nat.abs_cast]
      linarith
    | r + 2 =>
      have hr : (⟨r + 2, hj⟩ : Fin n) = ⟨(⟨r, by omega⟩ : Fin (n - 2)).val + 2, by omega⟩ := rfl
      rw [hr]
      simp only [lamDisc, Function.comp_apply, spikeBlockMap_add_two (n := n) hK ⟨r, by omega⟩,
        blockLevel_succ]
      linarith [hbulk ⟨r, by omega⟩, show (0 : ℝ) ≤ |c| / (n : ℝ) by positivity]
  have hham_diff : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |β * diagHamiltonian lam η.val - β * diagHamiltonian lamDisc η.val| ≤ δ := by
    intro η
    rw [← mul_sub, abs_mul, abs_of_pos hβ, diagHamiltonian_def, diagHamiltonian_def,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / 2),
      ← Finset.sum_sub_distrib]
    have hsum_le : |∑ j : Fin n, (lam j * (η.val.ofLp j) ^ 2 - lamDisc j * (η.val.ofLp j) ^ 2)| ≤
        |c| / (n : ℝ) + ε := by
      calc |∑ j : Fin n, (lam j * (η.val.ofLp j) ^ 2 - lamDisc j * (η.val.ofLp j) ^ 2)|
          ≤ ∑ j : Fin n, |lam j * (η.val.ofLp j) ^ 2 - lamDisc j * (η.val.ofLp j) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |lam j - lamDisc j| * (η.val.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (η.val.ofLp j))]
        _ ≤ ∑ j : Fin n, (|c| / (n : ℝ) + ε) * (η.val.ofLp j) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcoord_diff j) (sq_nonneg _)
        _ = (|c| / (n : ℝ) + ε) * ∑ j : Fin n, (η.val.ofLp j) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = |c| / (n : ℝ) + ε := by rw [sum_sq_eq_one_of_mem_sphere η, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (n : ℝ) / 2)
    have hmul2 := mul_le_mul_of_nonneg_left hmul hβ.le
    have hid : β * (((n : ℝ) / 2) * (|c| / (n : ℝ) + ε)) = δ := by dsimp [δ]; ring
    linarith
  have hn1 : 1 ≤ n := by omega
  have hint_lam := integrable_exp_diagHamiltonian hn1 lam β
  have hint_disc := integrable_exp_diagHamiltonian hn1 lamDisc β
  have hZ_hi : diagPartitionFun lam β ≤ Real.exp δ * diagPartitionFun lamDisc β := by
    rw [diagPartitionFun_def, diagPartitionFun_def, ← integral_const_mul]
    refine integral_mono hint_lam (hint_disc.const_mul _) fun η ↦ ?_
    have hle : β * diagHamiltonian lam η.val ≤ δ + β * diagHamiltonian lamDisc η.val := by
      linarith [(abs_le.mp (hham_diff η)).2]
    calc Real.exp (β * diagHamiltonian lam η.val)
        ≤ Real.exp (δ + β * diagHamiltonian lamDisc η.val) := Real.exp_le_exp.mpr hle
      _ = Real.exp δ * Real.exp (β * diagHamiltonian lamDisc η.val) := Real.exp_add _ _
  have hZ_lo : Real.exp (-δ) * diagPartitionFun lamDisc β ≤ diagPartitionFun lam β := by
    rw [diagPartitionFun_def, diagPartitionFun_def, ← integral_const_mul]
    refine integral_mono (hint_disc.const_mul _) hint_lam fun η ↦ ?_
    have hle : -δ + β * diagHamiltonian lamDisc η.val ≤ β * diagHamiltonian lam η.val := by
      linarith [(abs_le.mp (hham_diff η)).1]
    calc Real.exp (-δ) * Real.exp (β * diagHamiltonian lamDisc η.val)
        = Real.exp (-δ + β * diagHamiltonian lamDisc η.val) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (β * diagHamiltonian lam η.val) := Real.exp_le_exp.mpr hle
  have hZ_lam_pos : 0 < diagPartitionFun lam β := diagPartitionFun_pos hn1 lam β
  have hZ_disc_pos : 0 < diagPartitionFun lamDisc β := diagPartitionFun_pos hn1 lamDisc β
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hZ_disc_pos) hZ_lo
    rw [Real.log_mul (Real.exp_ne_zero _) hZ_disc_pos.ne', Real.log_exp] at hlog
    change -δ ≤ diagFreeEnergy lam β - diagFreeEnergy lamDisc β
    rw [diagFreeEnergy_def, diagFreeEnergy_def]
    linarith
  · have hlog := Real.log_le_log hZ_lam_pos hZ_hi
    rw [Real.log_mul (Real.exp_ne_zero _) hZ_disc_pos.ne', Real.log_exp] at hlog
    change diagFreeEnergy lam β - diagFreeEnergy lamDisc β ≤ δ
    rw [diagFreeEnergy_def, diagFreeEnergy_def]
    linarith

end Discretization

/-! ### 2. Gamma Ratio Asymptotics -/

section GammaAsymptotics

/-- Cardinality `m_i` of bulk block `i.succ` (`i : Fin K`) under `spikeBlockMap n K hK`. -/
def spikeBlockCard (n K : ℕ) (hK : 0 < K) (i : Fin K) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = i.succ)).card

/-- Dirichlet normalizing constant `Γ(n / 2) / ∏ i, Γ(m_i / 2)` for the two-spike `K`-block
partition (`\label{eq:maxim}`, lines 262–268). -/
def dirichletNormConst (n K : ℕ) (hK : 0 < K) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / ∏ i : Fin K, Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)

/-- Unfolding identity for `dirichletNormConst`. -/
theorem dirichletNormConst_def (n K : ℕ) (hK : 0 < K) :
    dirichletNormConst n K hK =
      Real.Gamma ((n : ℝ) / 2) / ∏ i : Fin K, Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2) := rfl

theorem dirichletNormConst_pos {n K : ℕ} (hK : 0 < K) (hn : K + 2 ≤ n) :
    0 < dirichletNormConst n K hK := by
  unfold dirichletNormConst
  have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (n : ℝ) / 2 := by positivity
  refine div_pos (Real.Gamma_pos_of_pos hn_pos) (Finset.prod_pos fun i _ ↦ ?_)
  have hcard : 0 < spikeBlockCard n K hK i := by
    have hlo := (card_fiber_succ_spikeBlockMap_bounds (n := n) hK hn i).1
    have hdiv : 0 < (n - 2) / K := Nat.div_pos (by omega) hK
    exact lt_of_lt_of_le hdiv hlo
  have harg : 0 < (spikeBlockCard n K hK i : ℝ) / 2 := by positivity
  exact Real.Gamma_pos_of_pos harg

private theorem gamma_mem_Icc_of_mem_Icc_one_two {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    1 / 16 ≤ Real.Gamma y ∧ Real.Gamma y ≤ 2 := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  rw [Real.Gamma_eq_integral hy_pos]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent zero_lt_one
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp
  have hint_mul : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent zero_lt_two
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    norm_num
  have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) + Real.exp (-t) * t) (Set.Ioi 0) :=
    hint_exp.add hint_mul
  have hint_gam : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (y - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hy_pos
  refine ⟨?_, ?_⟩
  · have hmono : ∫ t in Set.Ioc (1 : ℝ) 2, Real.exp (-t) * t ^ (y - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (y - 1) :=
      setIntegral_mono_set hint_gam
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
        (Eventually.of_forall fun t ht ↦ zero_lt_one.trans ht.1)
    have hlo : ∫ t in Set.Ioc (1 : ℝ) 2, Real.exp (-2) ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, Real.exp (-t) * t ^ (y - 1) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_gam.mono_set (fun t ht ↦ zero_lt_one.trans ht.1)) measurableSet_Ioc
        fun t ht ↦ ?_
      have hr : 1 ≤ t ^ (y - 1) := Real.one_le_rpow ht.1.le (by linarith)
      have he : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      nlinarith [Real.exp_pos (-2)]
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hlo
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [h2]
      calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 2 := by norm_num
    have hexp1 : Real.exp 1 ≤ 4 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp2 : Real.exp 2 ≤ 16 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hinv : 1 / 16 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) hexp2
    linarith
  · have hhi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (y - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) + Real.exp (-t) * t) := by
      refine setIntegral_mono_on hint_gam hint_dom measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      by_cases ht1 : t ≤ 1
      · have hr : t ^ (y - 1) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
        have h1 : Real.exp (-t) * t ^ (y - 1) ≤ Real.exp (-t) :=
          mul_le_of_le_one_right (Real.exp_pos _).le hr
        have h2 : 0 ≤ Real.exp (-t) * t := mul_nonneg (Real.exp_pos _).le ht0.le
        linarith
      · push Not at ht1
        have hr : t ^ (y - 1) ≤ t := by
          simpa using Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : y - 1 ≤ 1)
        have h1 : Real.exp (-t) * t ^ (y - 1) ≤ Real.exp (-t) * t :=
          mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
        have h2 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
        linarith
    have hval1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
      have h := Real.Gamma_eq_integral zero_lt_one
      rw [Real.Gamma_one] at h
      symm
      refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
      simp
    have hval2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t = 1 := by
      have h := Real.Gamma_eq_integral zero_lt_two
      rw [Real.Gamma_two] at h
      symm
      refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
      norm_num
    rw [integral_add hint_exp hint_mul, hval1, hval2] at hhi
    linarith

private theorem gamma_sandwich_of_floor {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx1 : (k : ℝ) ≤ x) (hx2 : x ≤ (k : ℝ) + 1) :
    (1 / 16 : ℝ) * ((k - 1).factorial : ℝ) ≤ Real.Gamma x ∧
      Real.Gamma x ≤ 2 * (k.factorial : ℝ) := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · have hx1' : 1 ≤ x := by simpa using hx1
      have hx2' : x ≤ 2 := by
        have : x ≤ (1 : ℝ) + 1 := by simpa using hx2
        linarith
      simpa using gamma_mem_Icc_of_mem_Icc_one_two hx1' hx2'
    · have hm : 1 ≤ m' + 1 := by omega
      have hcast1 : ((m' + 1 + 1 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hx1' : ((m' + 1 : ℕ) : ℝ) + 1 ≤ x := by rwa [hcast1] at hx1
      have hx2' : x ≤ ((m' + 1 : ℕ) : ℝ) + 1 + 1 := by rwa [hcast1] at hx2
      have hx_pos : 0 < x - 1 := by
        have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hm
        linarith
      have hrec : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
        have h1 := Real.Gamma_add_one hx_pos.ne'
        simpa [sub_add_cancel] using h1
      have hih := ih hm (by linarith : ((m' + 1 : ℕ) : ℝ) ≤ x - 1)
        (by linarith : x - 1 ≤ ((m' + 1 : ℕ) : ℝ) + 1)
      rw [hrec]
      refine ⟨?_, ?_⟩
      · have hfac : ((m' + 1).factorial : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hgam_nonneg : 0 ≤ (1 / 16 : ℝ) * (m'.factorial : ℝ) := by positivity
        have h1 : (1 / 16 : ℝ) * ((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ) ≤
            (x - 1) * ((1 / 16 : ℝ) * (m'.factorial : ℝ)) := by
          nlinarith
        have h2 : (x - 1) * ((1 / 16 : ℝ) * (m'.factorial : ℝ)) ≤
            (x - 1) * Real.Gamma (x - 1) :=
          mul_le_mul_of_nonneg_left hih.1 (by linarith)
        rw [Nat.add_sub_cancel, hfac]
        linarith
      · have hfac : ((m' + 2).factorial : ℝ) =
            ((m' + 2 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast2 : ((m' + 2 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have h1 : (x - 1) * Real.Gamma (x - 1) ≤ (x - 1) * (2 * ((m' + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hih.2 (by linarith)
        have h2 : (x - 1) * (2 * ((m' + 1).factorial : ℝ)) ≤
            ((m' + 2 : ℕ) : ℝ) * (2 * ((m' + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [hfac]
        linarith

private theorem factorial_le_three_mul_div_exp_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ 3 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · rw [Nat.factorial_one, Nat.cast_one, pow_one, one_div]
      have hexp : Real.exp 1 ≤ 3 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hid : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rw [hid]
          calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
            _ = 2 := by norm_num
        have h3 : Real.exp 1 ≤ 4 := by
          have hid : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        -- Using `1 / 8`: `7 / 8 ≤ Real.exp (-1 / 8)` gives `(8 / 7) ^ 8 < 3`.
        have hq : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
        have hq2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
          have hid : Real.exp (1 / 8 : ℝ) = (Real.exp (-1 / 8 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rw [hid]
          calc (Real.exp (-1 / 8 : ℝ))⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
            _ = 8 / 7 := by norm_num
        have hpow : Real.exp 1 = (Real.exp (1 / 8 : ℝ)) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h8 : (Real.exp (1 / 8 : ℝ)) ^ 8 ≤ (8 / 7 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hq2 8
        linarith [show (8 / 7 : ℝ) ^ 8 ≤ 3 by norm_num]
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      linarith
    · let k : ℕ := m' + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hih := ih (by omega)
      have hstep : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
          (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
        have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-1 / ((k : ℝ) + 1)) := by
          have h := Real.add_one_le_exp (-1 / ((k : ℝ) + 1))
          have hid : -1 / ((k : ℝ) + 1) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
            field_simp [(by linarith : (k : ℝ) + 1 ≠ 0)]; ring
          linarith
        have h2 : Real.exp (1 / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
          have hid : Real.exp (1 / ((k : ℝ) + 1)) = (Real.exp (-1 / ((k : ℝ) + 1)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hid]
          calc (Real.exp (-1 / ((k : ℝ) + 1)))⁻¹
              ≤ ((k : ℝ) / ((k : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) h1
            _ = ((k : ℝ) + 1) / (k : ℝ) := inv_div _ _
        have hexp_pow : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
          have hid : Real.exp 1 = (Real.exp (1 / ((k : ℝ) + 1))) ^ (k + 1) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            field_simp [(by linarith : (k : ℝ) + 1 ≠ 0)]
          rw [hid]
          exact pow_le_pow_left₀ (Real.exp_pos _).le h2 (k + 1)
        have hmul := mul_le_mul_of_nonneg_left hexp_pow
          (show 0 ≤ (k : ℝ) ^ (k + 1) / (Real.exp 1) ^ (k + 1) by positivity)
        have hlhs : ((k : ℝ) ^ (k + 1) / (Real.exp 1) ^ (k + 1)) * Real.exp 1 =
            (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
          rw [pow_succ, pow_succ, div_pow]
          field_simp [(Real.exp_pos 1).ne']
          ring
        have hrhs : ((k : ℝ) ^ (k + 1) / (Real.exp 1) ^ (k + 1)) *
              (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) =
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          rw [hcast, div_pow, div_pow]
          field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
        linarith
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h1 : (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * (3 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left hih (by positivity)
      have h2 : 3 * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) ≤
          3 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      linarith

private theorem div_exp_pow_le_factorial {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hst := Stirling.le_factorial_stirling k
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.two_le_pi]
  have hpow_nonneg : 0 ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
  nlinarith

private theorem tendsto_log_natCast_div_natCast :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ ↦ (0 : ℝ)) (h := fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ))
    tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact div_nonneg (Real.log_nonneg hn1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_mul (Real.sqrt_pos.mpr hn_pos).ne' (Real.sqrt_pos.mpr hn_pos).ne']
      ring
    have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      Real.log_le_self (Real.sqrt_nonneg _)
    rw [hlog_eq, div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    nlinarith [Real.sqrt_pos.mpr hn_pos]

private theorem tendsto_stirling_term {m : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hm : Tendsto (fun n : ℕ ↦ m n / (n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (m n * Real.log (m n / c)) -
      (m n / (n : ℝ)) * Real.log (n : ℝ)) atTop (𝓝 (a * Real.log (a / c))) := by
  have hdiff : ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * (m n * Real.log (m n / c)) - (m n / (n : ℝ)) * Real.log (n : ℝ) =
      (m n / (n : ℝ)) * Real.log ((m n / (n : ℝ)) / c) := by
    have hev : ∀ᶠ n : ℕ in atTop, 0 < m n / (n : ℝ) := hm.eventually (Ioi_mem_nhds ha)
    filter_upwards [hev, eventually_gt_atTop 0] with n hmn hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hm_pos : 0 < m n := (div_pos_iff_of_pos_right hn_pos).mp hmn
    have hdiv_eq : (m n / (n : ℝ)) / c = (m n / c) / (n : ℝ) := by ring
    rw [hdiv_eq, Real.log_div (by positivity) hn_pos.ne']
    ring
  refine Tendsto.congr' (EventuallyEq.symm hdiff) ?_
  exact hm.mul ((Real.continuousAt_log (div_ne_zero ha.ne' hc.ne')).tendsto.comp (hm.div_const c))

private theorem tendsto_log_six_mul_div {m : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hm : Tendsto (fun n : ℕ ↦ m n / (n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (6 * m n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (6 * (m n / (n : ℝ))) +
      (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 (0 * Real.log (6 * a) + 0)) := by
    refine Tendsto.add ?_ tendsto_log_natCast_div_natCast
    refine (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop).mul ?_
    exact (Real.continuousAt_log (by positivity)).tendsto.comp (hm.const_mul 6)
  rw [zero_mul, zero_add] at h1
  refine h1.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, 0 < m n / (n : ℝ) := hm.eventually (Ioi_mem_nhds ha)
  filter_upwards [hev, eventually_gt_atTop 0] with n hmn hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hm_pos : 0 < m n := (div_pos_iff_of_pos_right hn_pos).mp hmn
  have hid : 6 * m n = (6 * (m n / (n : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne']
  rw [hid, Real.log_mul (by positivity) hn_pos.ne']
  ring

private theorem tendsto_half_nat_div :
    Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ ((n : ℝ) - 2) / (2 * (n : ℝ)))
    (h := fun _ : ℕ ↦ (1 / 2 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / 2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    field_simp [hn_pos.ne']
  · filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have h1 : n < 2 * (n / 2 + 1) := Nat.lt_mul_div_succ n two_pos
    have h2 : (n : ℝ) ≤ ((2 * (n / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1.le
    push_cast at h2; nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    rw [div_le_div_iff₀ hn_pos two_pos]
    have h1 : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
    have h2 : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith

private theorem tendsto_half_nat_sub_one_div :
    Tendsto (fun n : ℕ ↦ (((n / 2 - 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h1 := tendsto_half_nat_div.sub
    (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hsub : ((n / 2 - 1 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n / 2 by omega), Nat.cast_one]
  rw [hsub, sub_div]

private theorem tendsto_block_half_sub_one_div {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ ((((n - 2) / K) / 2 - 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (2 * (K : ℝ)))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ (1 / (2 * (K : ℝ))) - 4 / (n : ℝ))
    (h := fun _ : ℕ ↦ (1 / (2 * (K : ℝ)))) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds (x := 1 / (2 * (K : ℝ))).sub
      (tendsto_const_nhds (x := (4 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdivK : (n - 2) < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
    have hdiv2 : ((n - 2) / K) < 2 * (((n - 2) / K) / 2 + 1) := Nat.lt_mul_div_succ _ two_pos
    have hsub : ((((n - 2) / K) / 2 - 1 : ℕ) : ℝ) = ((((n - 2) / K) / 2 : ℕ) : ℝ) - 1 := by
      have hge : 1 ≤ ((n - 2) / K) / 2 := by
        have : 2 ≤ (n - 2) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
        omega
      rw [Nat.cast_sub hge, Nat.cast_one]
    rw [hsub, sub_div]
    have h1 : (((n - 2) / K : ℕ) : ℝ) ≤ 2 * ((((n - 2) / K) / 2 : ℕ) : ℝ) + 2 := by
      have : (((n - 2) / K : ℕ) : ℝ) ≤ ((2 * (((n - 2) / K) / 2 + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdiv2.le
      push_cast at this; linarith
    have h2 : ((n - 2 : ℕ) : ℝ) ≤ (K : ℝ) * (((n - 2) / K : ℕ) : ℝ) + (K : ℝ) := by
      have : ((n - 2 : ℕ) : ℝ) ≤ ((K * ((n - 2) / K + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdivK.le
      push_cast at this; linarith
    have h3 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
    have h4 : (n : ℝ) - 2 - 3 * (K : ℝ) ≤ 2 * (K : ℝ) * ((((n - 2) / K) / 2 : ℕ) : ℝ) := by
      nlinarith
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hdiv_step : ((n : ℝ) - 8 * (K : ℝ)) / (2 * (K : ℝ) * (n : ℝ)) ≤
        ((((n - 2) / K) / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
      rw [← sub_div, div_le_div_iff₀ (by positivity) hn_pos]
      have h4n := mul_le_mul_of_nonneg_right h4 hn_pos.le
      have hKn : 2 * (n : ℝ) ≤ 2 * (K : ℝ) * (n : ℝ) := by
        have h2K : (2 : ℝ) ≤ 2 * (K : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right h2K hn_pos.le
      nlinarith
    have hrew_lhs : 1 / (2 * (K : ℝ)) - 4 / (n : ℝ) =
        ((n : ℝ) - 8 * (K : ℝ)) / (2 * (K : ℝ) * (n : ℝ)) := by
      field_simp [hK_ne, hn_pos.ne']; ring
    linarith
  · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h1 : (((n - 2) / K) / 2 - 1) * 2 ≤ (n - 2) / K := by
      have := Nat.div_mul_le_self ((n - 2) / K) 2; omega
    have h2 : ((n - 2) / K) * K ≤ n - 2 := Nat.div_mul_le_self (n - 2) K
    have hnat : ((((n - 2) / K) / 2 - 1) * (2 * K)) ≤ n := by
      calc ((((n - 2) / K) / 2 - 1) * (2 * K))
          = ((((n - 2) / K) / 2 - 1) * 2) * K := by ring
        _ ≤ ((n - 2) / K) * K := Nat.mul_le_mul_right K h1
        _ ≤ n - 2 := h2
        _ ≤ n := Nat.sub_le n 2
    have h3 : ((((n - 2) / K) / 2 - 1 : ℕ) : ℝ) * (2 * (K : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast hnat
    linarith

private theorem tendsto_block_half_add_one_div {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ ((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (2 * (K : ℝ)))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ ↦ (1 / (2 * (K : ℝ))))
    (h := fun n : ℕ ↦ (1 / (2 * (K : ℝ))) + 2 / (n : ℝ)) tendsto_const_nhds ?_ ?_ ?_
  · simpa using tendsto_const_nhds (x := 1 / (2 * (K : ℝ))).add
      (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have hdivK : (n - 2) < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
    have hdiv2 : ((n - 2) / K + 1) < 2 * (((n - 2) / K + 1) / 2 + 1) :=
      Nat.lt_mul_div_succ _ two_pos
    have hnat : n ≤ ((((n - 2) / K + 1) / 2 + 1) * (2 * K)) := by
      have h1 : (n - 2) + 2 ≤ K * ((n - 2) / K + 1) + 2 := by omega
      have h2 : K * ((n - 2) / K + 1) < K * (2 * (((n - 2) / K + 1) / 2 + 1)) :=
        Nat.mul_lt_mul_of_pos_left hdiv2 hK
      have hcomm : K * (2 * (((n - 2) / K + 1) / 2 + 1)) =
          ((((n - 2) / K + 1) / 2 + 1) * (2 * K)) := by ring
      omega
    have hcast : (n : ℝ) ≤ ((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ) * (2 * (K : ℝ)) := by
      exact_mod_cast hnat
    linarith
  · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (((n - 2) / K + 1) / 2) * 2 ≤ (n - 2) / K + 1 := Nat.div_mul_le_self _ 2
    have h2 : ((n - 2) / K) * K ≤ n - 2 := Nat.div_mul_le_self (n - 2) K
    have hnat : ((((n - 2) / K + 1) / 2 + 1) * (2 * K)) ≤ n + 3 * K := by
      calc ((((n - 2) / K + 1) / 2 + 1) * (2 * K))
          = ((((n - 2) / K + 1) / 2) * 2) * K + 2 * K := by ring
        _ ≤ ((n - 2) / K + 1) * K + 2 * K := by have := Nat.mul_le_mul_right K h1; omega
        _ = ((n - 2) / K) * K + 3 * K := by ring
        _ ≤ (n - 2) + 3 * K := by omega
        _ ≤ n + 3 * K := by omega
    have hcast : ((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ) * (2 * (K : ℝ)) ≤
        (n : ℝ) + 3 * (K : ℝ) := by exact_mod_cast hnat
    have hrew_rhs : 1 / (2 * (K : ℝ)) + 2 / (n : ℝ) =
        ((n : ℝ) + 4 * (K : ℝ)) / (2 * (K : ℝ) * (n : ℝ)) := by
      field_simp [hK_ne, hn_pos.ne']; ring
    rw [hrew_rhs, div_le_div_iff₀ hn_pos (by positivity)]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    nlinarith

private theorem abs_half_sub_block_up_le {n K : ℕ} (hK : 0 < K) (hn : 10 * K + 4 ≤ n) :
    |((n / 2 : ℕ) : ℝ) - (K : ℝ) * (((((n - 2) / K) / 2 - 1 : ℕ) : ℝ))| ≤ 4 * (K : ℝ) + 4 := by
  have hge : 1 ≤ ((n - 2) / K) / 2 := by
    have : 2 ≤ (n - 2) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
    omega
  have hdivK : n - 2 < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
  have hdiv2 : (n - 2) / K < 2 * (((n - 2) / K) / 2 + 1) := Nat.lt_mul_div_succ _ two_pos
  have hmulK_hi : K * ((n - 2) / K) ≤ K * (2 * (((n - 2) / K) / 2 + 1)) :=
    Nat.mul_le_mul_left K hdiv2.le
  have hcomm0 : K * ((n - 2) / K + 1) = K * ((n - 2) / K) + K := by ring
  have hcomm1 : K * (2 * (((n - 2) / K) / 2 + 1)) =
      2 * (K * (((n - 2) / K) / 2 - 1)) + 4 * K := by
    have hsub : ((n - 2) / K) / 2 + 1 = (((n - 2) / K) / 2 - 1) + 2 := by omega
    calc K * (2 * (((n - 2) / K) / 2 + 1))
        = K * (2 * ((((n - 2) / K) / 2 - 1) + 2)) := by rw [hsub]
      _ = 2 * (K * (((n - 2) / K) / 2 - 1)) + 4 * K := by ring
  have hnat_hi : n / 2 ≤ K * (((n - 2) / K) / 2 - 1) + (4 * K + 4) := by omega
  have h1 : (((n - 2) / K) / 2) * 2 ≤ (n - 2) / K := Nat.div_mul_le_self _ 2
  have h2 : ((n - 2) / K) * K ≤ n - 2 := Nat.div_mul_le_self (n - 2) K
  have hmulK_lo : ((((n - 2) / K) / 2) * 2) * K ≤ ((n - 2) / K) * K :=
    Nat.mul_le_mul_right K h1
  have hcomm2 : ((((n - 2) / K) / 2) * 2) * K =
      2 * (K * (((n - 2) / K) / 2 - 1)) + 2 * K := by
    have hsub : ((n - 2) / K) / 2 = (((n - 2) / K) / 2 - 1) + 1 := by omega
    calc ((((n - 2) / K) / 2) * 2) * K
        = (((((n - 2) / K) / 2 - 1) + 1) * 2) * K := by conv_lhs => rw [hsub]
      _ = 2 * (K * (((n - 2) / K) / 2 - 1)) + 2 * K := by ring
  have hnat_lo : K * (((n - 2) / K) / 2 - 1) ≤ n / 2 + (4 * K + 4) := by omega
  have hcast_hi : ((n / 2 : ℕ) : ℝ) ≤
      (K : ℝ) * (((((n - 2) / K) / 2 - 1 : ℕ) : ℝ)) + (4 * (K : ℝ) + 4) := by
    have : ((n / 2 : ℕ) : ℝ) ≤ ((K * (((n - 2) / K) / 2 - 1) + (4 * K + 4) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_hi
    push_cast at this; linarith
  have hcast_lo : (K : ℝ) * (((((n - 2) / K) / 2 - 1 : ℕ) : ℝ)) ≤
      ((n / 2 : ℕ) : ℝ) + (4 * (K : ℝ) + 4) := by
    have : ((K * (((n - 2) / K) / 2 - 1) : ℕ) : ℝ) ≤ ((n / 2 + (4 * K + 4) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_lo
    push_cast at this; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_half_sub_block_lo_le {n K : ℕ} (hK : 0 < K) (hn : 10 * K + 4 ≤ n) :
    |((((n / 2 - 1 : ℕ) : ℝ)) - (K : ℝ) * (((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ)))| ≤
      4 * (K : ℝ) + 4 := by
  have hdivK : n - 2 < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
  have hdiv2 : (n - 2) / K + 1 < 2 * (((n - 2) / K + 1) / 2 + 1) :=
    Nat.lt_mul_div_succ _ two_pos
  have hmulK_hi : K * ((n - 2) / K + 1) ≤ K * (2 * (((n - 2) / K + 1) / 2 + 1)) :=
    Nat.mul_le_mul_left K hdiv2.le
  have hcomm0 : K * ((n - 2) / K + 1) = K * ((n - 2) / K) + K := by ring
  have hcomm1 : K * (2 * (((n - 2) / K + 1) / 2 + 1)) =
      2 * (K * (((n - 2) / K + 1) / 2 + 1)) := by ring
  have hnat_hi : n / 2 - 1 ≤ K * (((n - 2) / K + 1) / 2 + 1) + (4 * K + 4) := by omega
  have h1 : (((n - 2) / K + 1) / 2) * 2 ≤ (n - 2) / K + 1 := Nat.div_mul_le_self _ 2
  have h2 : ((n - 2) / K) * K ≤ n - 2 := Nat.div_mul_le_self (n - 2) K
  have hmulK_lo : ((((n - 2) / K + 1) / 2) * 2) * K ≤ ((n - 2) / K + 1) * K :=
    Nat.mul_le_mul_right K h1
  have hcomm2 : ((((n - 2) / K + 1) / 2) * 2) * K + 2 * K =
      2 * (K * (((n - 2) / K + 1) / 2 + 1)) := by ring
  have hcomm3 : ((n - 2) / K + 1) * K = ((n - 2) / K) * K + K := by ring
  have hnat_lo : K * (((n - 2) / K + 1) / 2 + 1) ≤ (n / 2 - 1) + (4 * K + 4) := by omega
  have hcast_hi : (((n / 2 - 1 : ℕ) : ℝ)) ≤
      (K : ℝ) * (((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ)) + (4 * (K : ℝ) + 4) := by
    have : (((n / 2 - 1 : ℕ) : ℝ)) ≤
        ((K * (((n - 2) / K + 1) / 2 + 1) + (4 * K + 4) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_hi
    push_cast at this ⊢; linarith
  have hcast_lo : (K : ℝ) * (((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ)) ≤
      (((n / 2 - 1 : ℕ) : ℝ)) + (4 * (K : ℝ) + 4) := by
    have : ((K * (((n - 2) / K + 1) / 2 + 1) : ℕ) : ℝ) ≤
        (((n / 2 - 1) + (4 * K + 4) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_lo
    push_cast at this ⊢; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Logarithmic asymptotics of the Dirichlet normalizing constant (`\label{eq:maxim}`,
lines 264–268): `(1 / n) * log (Γ(n / 2) / ∏ i, Γ(m_i / 2)) → (1 / 2) * log K` as `n → ∞`. -/
theorem tendsto_log_dirichletNormConst_div_n {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK))
      atTop (𝓝 ((1 / 2) * Real.log K)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let up : ℕ → ℝ := fun n ↦
    let k₀ : ℕ := n / 2
    let k₁ : ℕ := ((n - 2) / K) / 2
    (1 / (n : ℝ)) * (Real.log (6 * (k₀ : ℝ)) + (k₀ : ℝ) * Real.log ((k₀ : ℝ) / Real.exp 1) -
      (K : ℝ) * (Real.log (1 / 16) + ((k₁ - 1 : ℕ) : ℝ) *
        Real.log (((k₁ - 1 : ℕ) : ℝ) / Real.exp 1)))
  let lo : ℕ → ℝ := fun n ↦
    let k₀ : ℕ := n / 2
    let k₂ : ℕ := ((n - 2) / K + 1) / 2 + 1
    (1 / (n : ℝ)) * (Real.log (1 / 16) + ((k₀ - 1 : ℕ) : ℝ) *
        Real.log (((k₀ - 1 : ℕ) : ℝ) / Real.exp 1) -
      (K : ℝ) * (Real.log (6 * (k₂ : ℝ)) + (k₂ : ℝ) * Real.log ((k₂ : ℝ) / Real.exp 1)))
  have hbound : ∀ᶠ n : ℕ in atTop,
      lo n ≤ (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) ∧
        (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) ≤ up n := by
    rw [eventually_atTop]
    refine ⟨10 * K + 4, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let k₀ : ℕ := n / 2
    have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; omega
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk₀_lo : (k₀ : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self n 2
    have hk₀_hi : (n : ℝ) / 2 ≤ (k₀ : ℝ) + 1 := by
      rw [div_le_iff₀ two_pos]
      have h1 : n < 2 * (k₀ + 1) := Nat.lt_mul_div_succ n two_pos
      have h2 : (n : ℝ) ≤ 2 * ((k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2; linarith
    have hgam0 := gamma_sandwich_of_floor (by omega : 1 ≤ k₀) hk₀_lo hk₀_hi
    have hfac0_hi := factorial_le_three_mul_div_exp_pow (by omega : 1 ≤ k₀)
    have hfac0_lo := div_exp_pow_le_factorial (by omega : 1 ≤ k₀ - 1)
    have hlog_gam0_hi : Real.log (Real.Gamma ((n : ℝ) / 2)) ≤
        Real.log (6 * (k₀ : ℝ)) + (k₀ : ℝ) * Real.log ((k₀ : ℝ) / Real.exp 1) := by
      have h1 : Real.Gamma ((n : ℝ) / 2) ≤
          (6 * (k₀ : ℝ)) * ((k₀ : ℝ) / Real.exp 1) ^ k₀ := by linarith [hgam0.2]
      have h2 := Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
      exact h2
    have hlog_gam0_lo : Real.log (1 / 16) + ((k₀ - 1 : ℕ) : ℝ) *
        Real.log (((k₀ - 1 : ℕ) : ℝ) / Real.exp 1) ≤ Real.log (Real.Gamma ((n : ℝ) / 2)) := by
      have h1 : (1 / 16 : ℝ) * (((k₀ - 1 : ℕ) : ℝ) / Real.exp 1) ^ (k₀ - 1) ≤
          Real.Gamma ((n : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hfac0_lo (by norm_num : (0 : ℝ) ≤ 1 / 16)
        linarith [hgam0.1]
      have hk1_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      exact h2
    let k₁ : ℕ := ((n - 2) / K) / 2
    let k₂ : ℕ := ((n - 2) / K + 1) / 2 + 1
    have hdiv10 : 10 ≤ (n - 2) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
    have hk₁_ge : 5 ≤ k₁ := by dsimp [k₁]; omega
    have hk₂_ge : 2 ≤ k₂ := by dsimp [k₂]; omega
    have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_gami_lo : ∀ i : Fin K,
        Real.log (1 / 16) + ((k₁ - 1 : ℕ) : ℝ) * Real.log (((k₁ - 1 : ℕ) : ℝ) / Real.exp 1) ≤
          Real.log (Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)) := by
      intro i
      have hm_lo : (n - 2) / K ≤ spikeBlockCard n K hK i :=
        (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).1
      have hm_pos : (0 : ℝ) < (spikeBlockCard n K hK i : ℝ) := Nat.cast_pos.mpr (by omega)
      let ki : ℕ := spikeBlockCard n K hK i / 2
      have hki_ge : k₁ ≤ ki := Nat.div_le_div_right hm_lo
      have hki_lo : (ki : ℝ) ≤ (spikeBlockCard n K hK i : ℝ) / 2 := by
        rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self _ 2
      have hki_hi : (spikeBlockCard n K hK i : ℝ) / 2 ≤ (ki : ℝ) + 1 := by
        rw [div_le_iff₀ two_pos]
        have h1 : spikeBlockCard n K hK i < 2 * (ki + 1) := Nat.lt_mul_div_succ _ two_pos
        have h2 : (spikeBlockCard n K hK i : ℝ) ≤ 2 * ((ki + 1 : ℕ) : ℝ) := by exact_mod_cast h1.le
        push_cast at h2; linarith
      have hgami := gamma_sandwich_of_floor (by omega : 1 ≤ ki) hki_lo hki_hi
      have hfaci_lo := div_exp_pow_le_factorial (by omega : 1 ≤ ki - 1)
      have h1 : (1 / 16 : ℝ) * (((ki - 1 : ℕ) : ℝ) / Real.exp 1) ^ (ki - 1) ≤
          Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hfaci_lo (by norm_num : (0 : ℝ) ≤ 1 / 16)
        linarith [hgami.1]
      have hki1_pos : (0 : ℝ) < ((ki - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      have hmono_k : ((k₁ - 1 : ℕ) : ℝ) * Real.log (((k₁ - 1 : ℕ) : ℝ) / Real.exp 1) ≤
          ((ki - 1 : ℕ) : ℝ) * Real.log (((ki - 1 : ℕ) : ℝ) / Real.exp 1) := by
        have hle_cast : ((k₁ - 1 : ℕ) : ℝ) ≤ ((ki - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have h4_le : 4 ≤ ((k₁ - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        have hexp_le : Real.exp 1 ≤ ((k₁ - 1 : ℕ) : ℝ) := by
          have : Real.exp 1 ≤ 4 := by
            have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have h1' : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
                linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
              have h2' : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
                rw [← Real.exp_neg]; ring_nf
              rw [h2']
              calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1'
                _ = 2 := by norm_num
            have h1'' : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          linarith
        have hlog_nonneg : 0 ≤ Real.log (((k₁ - 1 : ℕ) : ℝ) / Real.exp 1) :=
          Real.log_nonneg ((one_le_div (Real.exp_pos 1)).mpr hexp_le)
        have hlog_le : Real.log (((k₁ - 1 : ℕ) : ℝ) / Real.exp 1) ≤
            Real.log (((ki - 1 : ℕ) : ℝ) / Real.exp 1) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hle_cast (Real.exp_pos 1).le)
        exact mul_le_mul hle_cast hlog_le hlog_nonneg (by positivity)
      linarith
    have hlog_gami_hi : ∀ i : Fin K,
        Real.log (Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)) ≤
          Real.log (6 * (k₂ : ℝ)) + (k₂ : ℝ) * Real.log ((k₂ : ℝ) / Real.exp 1) := by
      intro i
      have hm_lo : (n - 2) / K ≤ spikeBlockCard n K hK i :=
        (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).1
      have hm_hi : spikeBlockCard n K hK i ≤ (n - 2) / K + 1 :=
        (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).2
      have hm_pos : (0 : ℝ) < (spikeBlockCard n K hK i : ℝ) := Nat.cast_pos.mpr (by omega)
      let ki : ℕ := spikeBlockCard n K hK i / 2
      have hki_ge5 : 5 ≤ ki := by
        dsimp [ki]
        have h10 : 10 ≤ spikeBlockCard n K hK i := le_trans hdiv10 hm_lo
        exact Nat.div_le_div_right (c := 2) h10
      have hki_pos : (0 : ℝ) < (ki : ℝ) := Nat.cast_pos.mpr (by omega)
      have hki_le : ki ≤ k₂ := by
        have : ki ≤ ((n - 2) / K + 1) / 2 := Nat.div_le_div_right hm_hi
        dsimp [k₂]; omega
      have hki_lo : (ki : ℝ) ≤ (spikeBlockCard n K hK i : ℝ) / 2 := by
        rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self _ 2
      have hki_hi : (spikeBlockCard n K hK i : ℝ) / 2 ≤ (ki : ℝ) + 1 := by
        rw [div_le_iff₀ two_pos]
        have h1 : spikeBlockCard n K hK i < 2 * (ki + 1) := Nat.lt_mul_div_succ _ two_pos
        have h2 : (spikeBlockCard n K hK i : ℝ) ≤ 2 * ((ki + 1 : ℕ) : ℝ) := by exact_mod_cast h1.le
        push_cast at h2; linarith
      have hgami := gamma_sandwich_of_floor (by omega : 1 ≤ ki) hki_lo hki_hi
      have hfaci_hi := factorial_le_three_mul_div_exp_pow (by omega : 1 ≤ ki)
      have h1 : Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2) ≤
          (6 * (ki : ℝ)) * ((ki : ℝ) / Real.exp 1) ^ ki := by linarith [hgami.2]
      have h2 := Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
      have hle_cast : (ki : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hki_le
      have hexp_le : Real.exp 1 ≤ (ki : ℝ) := by
        have h5_le : 5 ≤ (ki : ℝ) := Nat.ofNat_le_cast.mpr hki_ge5
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1' : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
            linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          have h2' : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rw [h2']
          calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1'
            _ = 2 := by norm_num
        have h1'' : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlog_nonneg : 0 ≤ Real.log ((ki : ℝ) / Real.exp 1) :=
        Real.log_nonneg ((one_le_div (Real.exp_pos 1)).mpr hexp_le)
      have hlog_le : Real.log ((ki : ℝ) / Real.exp 1) ≤ Real.log ((k₂ : ℝ) / Real.exp 1) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hle_cast (Real.exp_pos 1).le)
      have hmono_k : (ki : ℝ) * Real.log ((ki : ℝ) / Real.exp 1) ≤
          (k₂ : ℝ) * Real.log ((k₂ : ℝ) / Real.exp 1) :=
        mul_le_mul hle_cast hlog_le hlog_nonneg (by positivity)
      have hlog6 : Real.log (6 * (ki : ℝ)) ≤ Real.log (6 * (k₂ : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hlog_norm : Real.log (dirichletNormConst n K hK) =
        Real.log (Real.Gamma ((n : ℝ) / 2)) -
          ∑ i : Fin K, Real.log (Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)) := by
      unfold dirichletNormConst
      have hm_pos : ∀ i : Fin K, (0 : ℝ) < (spikeBlockCard n K hK i : ℝ) := fun i ↦ by
        have hm_lo : (n - 2) / K ≤ spikeBlockCard n K hK i :=
          (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).1
        have hdiv_pos : 0 < (n - 2) / K := Nat.div_pos (by omega) hK
        exact Nat.cast_pos.mpr (lt_of_lt_of_le hdiv_pos hm_lo)
      have hprod_ne : (∏ i : Fin K, Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
          have := hm_pos i
          exact (Real.Gamma_pos_of_pos (by positivity)).ne'
      rw [Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne' hprod_ne,
        Real.log_prod fun i _ ↦ by
          have := hm_pos i
          exact (Real.Gamma_pos_of_pos (by positivity)).ne']
    have hsum_lo : (K : ℝ) * (Real.log (1 / 16) +
        ((k₁ - 1 : ℕ) : ℝ) * Real.log (((k₁ - 1 : ℕ) : ℝ) / Real.exp 1)) ≤
        ∑ i : Fin K, Real.log (Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) ↦ hlog_gami_lo i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsum_hi : ∑ i : Fin K, Real.log (Real.Gamma ((spikeBlockCard n K hK i : ℝ) / 2)) ≤
        (K : ℝ) * (Real.log (6 * (k₂ : ℝ)) + (k₂ : ℝ) * Real.log ((k₂ : ℝ) / Real.exp 1)) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) ↦ hlog_gami_hi i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    refine ⟨?_, ?_⟩
    · dsimp [lo]
      rw [hlog_norm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · dsimp [up]
      rw [hlog_norm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_asymp := @tendsto_stirling_term
  have hk₀_tendsto := tendsto_half_nat_div
  have hk₀_sub_tendsto := tendsto_half_nat_sub_one_div
  have hk₁_tendsto := tendsto_block_half_sub_one_div hK
  have hk₂_tendsto := tendsto_block_half_add_one_div hK
  have hlog6_div_tendsto := @tendsto_log_six_mul_div
  have hlim_eq : (1 / 2) * Real.log ((1 / 2) / Real.exp 1) -
      (K : ℝ) * ((1 / (2 * (K : ℝ))) * Real.log ((1 / (2 * (K : ℝ))) / Real.exp 1)) =
      (1 / 2) * Real.log K := by
    have hk_cancel : (K : ℝ) * (1 / (2 * (K : ℝ))) = 1 / 2 := by field_simp [hK_ne]
    have harg_eq : (1 / (2 * (K : ℝ))) / Real.exp 1 =
        ((1 / 2) / Real.exp 1) * (K : ℝ)⁻¹ := by
      field_simp [hK_ne, (Real.exp_pos 1).ne']
    rw [← mul_assoc, hk_cancel, harg_eq,
      Real.log_mul (by positivity) (inv_ne_zero hK_ne), Real.log_inv]
    ring
  have hzero_lim : 0 + ((1 / 2) * Real.log ((1 / 2) / Real.exp 1) -
      (K : ℝ) * ((1 / (2 * (K : ℝ))) * Real.log ((1 / (2 * (K : ℝ))) / Real.exp 1))) + 0 =
      (1 / 2) * Real.log K := by linarith [hlim_eq]
  have hup_tendsto : Tendsto up atTop (𝓝 ((1 / 2) * Real.log K)) := by
    have hA := tendsto_stirling_term (m := fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ))
      (by norm_num) (Real.exp_pos 1) hk₀_tendsto
    have hB := tendsto_stirling_term (m := fun n : ℕ ↦ ((((n - 2) / K) / 2 - 1 : ℕ) : ℝ))
      (by positivity) (Real.exp_pos 1) hk₁_tendsto
    have hL6 := tendsto_log_six_mul_div (m := fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ))
      (by norm_num) hk₀_tendsto
    have hconst0 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (6 * ((n / 2 : ℕ) : ℝ)) -
        (1 / (n : ℝ)) * ((K : ℝ) * Real.log (1 / 16))) atTop (𝓝 0) := by
      simpa using hL6.sub ((tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        tendsto_natCast_atTop_atTop).mul_const ((K : ℝ) * Real.log (1 / 16)))
    have hlogn : Tendsto (fun n : ℕ ↦
        (((n / 2 : ℕ) : ℝ) - (K : ℝ) * (((((n - 2) / K) / 2 - 1 : ℕ) : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ -(4 * (K : ℝ) + 4) * (Real.log (n : ℝ) / (n : ℝ)))
        (h := fun n : ℕ ↦ (4 * (K : ℝ) + 4) * (Real.log (n : ℝ) / (n : ℝ)))
        (by simpa using tendsto_log_natCast_div_natCast.const_mul (-(4 * (K : ℝ) + 4)))
        (by simpa using tendsto_log_natCast_div_natCast.const_mul (4 * (K : ℝ) + 4)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
        have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
        exact mul_le_mul_of_nonneg_right (abs_le.mp (abs_half_sub_block_up_le hK hn)).1 hlog_nn
      · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
        have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
        exact mul_le_mul_of_nonneg_right (abs_le.mp (abs_half_sub_block_up_le hK hn)).2 hlog_nn
    have hcomb := (hconst0.add (hA.sub (hB.const_mul (K : ℝ)))).add hlogn
    rw [hzero_lim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [up]
    field_simp [hn_pos.ne']
    ring
  have hlo_tendsto : Tendsto lo atTop (𝓝 ((1 / 2) * Real.log K)) := by
    have hA := tendsto_stirling_term (m := fun n : ℕ ↦ (((n / 2 - 1 : ℕ) : ℝ)))
      (by norm_num) (Real.exp_pos 1) hk₀_sub_tendsto
    have hB := tendsto_stirling_term (m := fun n : ℕ ↦ ((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ))
      (by positivity) (Real.exp_pos 1) hk₂_tendsto
    have hL6 := tendsto_log_six_mul_div (m := fun n : ℕ ↦ ((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ))
      (by positivity) hk₂_tendsto
    have hconst0 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (1 / 16) -
        (K : ℝ) * ((1 / (n : ℝ)) * Real.log (6 * ((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ))))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        tendsto_natCast_atTop_atTop).mul_const (Real.log (1 / 16))).sub (hL6.const_mul (K : ℝ))
    have hlogn : Tendsto (fun n : ℕ ↦
        ((((n / 2 - 1 : ℕ) : ℝ)) - (K : ℝ) * (((((n - 2) / K + 1) / 2 + 1 : ℕ) : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ -(4 * (K : ℝ) + 4) * (Real.log (n : ℝ) / (n : ℝ)))
        (h := fun n : ℕ ↦ (4 * (K : ℝ) + 4) * (Real.log (n : ℝ) / (n : ℝ)))
        (by simpa using tendsto_log_natCast_div_natCast.const_mul (-(4 * (K : ℝ) + 4)))
        (by simpa using tendsto_log_natCast_div_natCast.const_mul (4 * (K : ℝ) + 4)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
        have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
        exact mul_le_mul_of_nonneg_right (abs_le.mp (abs_half_sub_block_lo_le hK hn)).1 hlog_nn
      · filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
        have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
        exact mul_le_mul_of_nonneg_right (abs_le.mp (abs_half_sub_block_lo_le hK hn)).2 hlog_nn
    have hcomb := (hconst0.add (hA.sub (hB.const_mul (K : ℝ)))).add hlogn
    rw [hzero_lim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (10 * K + 4)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [lo]
    field_simp [hn_pos.ne']
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto hup_tendsto
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end GammaAsymptotics

end Papers.arxiv_2511_18439
