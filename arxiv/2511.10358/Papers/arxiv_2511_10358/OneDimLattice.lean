module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10358.Defs
public import Papers.arxiv_2511_10358.LatticesAndDensity
public import Papers.arxiv_2511_10358.LocalArithmetic

import PaperLib.Analysis.Semigroups.MillerHautus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# One-Dimensional Lattice Schrödinger and Heat Observability (`arXiv:2511.10358`)

This module formalizes the one-dimensional integer lattice characterizations and arithmetic
sharpness remarks in Zhiqiang Wan and Heng Zhang, *Observable sets for Schrödinger equations on
combinatorial graphs* (`arXiv:2511.10358`), under standard Lean axioms:
* `observableAtSomeTime_iff_satisfiesLAC`, `observableAtSomeTime_iff_observableAtAnyTime_lattice1`,
  `observableAtAnyTime_iff_satisfiesLAC`, `oneDimLattice_observability_tfae`: equivalence of
  some-time/any-time Schrödinger observability and LAC on `ℤ` when `V(n) → c` as `|n| → ∞`.
* `satisfiesLAC_of_isThickZ_half`, `evenInts`, `mem_evenInts_iff`, `isThickZ_evenInts_of_lt_half`,
  `not_satisfiesLAC_evenInts`, `evenInts_isThickZ_and_not_observable`, `mod9GapSet`,
  `mod9CoprimeSet`, `mem_mod9GapSet_iff`, `mem_mod9CoprimeSet_iff`, `mod9_witnesses`,
  `exists_isThickZ_of_satisfiesLAC`: sharp `(1 / 2)` thickness threshold, `2ℤ` obstruction,
  modulus-`9` witnesses of equal thickness `2 / 9`, and positive thickness necessity of LAC.
* `heatObservableAtSomeTime_iff_satisfiesLAC`, `heatObservableAtAnyTime_iff_satisfiesLAC`,
  `oneDimLattice_heat_observability_tfae`: equivalence of some-time/any-time heat observability and
  LAC for `∂_t u = -H u` on `ℤ` with `V(n) → c`.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_10358

open Complex Filter MeasureTheory Set Topology TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace Real

private abbrev L2Z := lp (fun _ : ℤ ↦ ℂ) 2

private def freeConstOp (c : ℝ) : L2Z →L[ℂ] L2Z :=
  -graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph +
    ((c : ℂ) • ContinuousLinearMap.id ℂ L2Z)

private lemma schrodingerOp_sub_freeConstOp (V_pot : ℤ → ℝ) (c : ℝ)
    (hV : ∃ M : ℝ, ∀ n : ℤ, |V_pot n| ≤ M) (hW : ∃ M : ℝ, ∀ n : ℤ, |V_pot n - c| ≤ M) (f : L2Z) :
    schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV f - freeConstOp c f =
      potentialCLM (fun n ↦ V_pot n - c) hW f := by
  ext n; simp only [lp.coeFn_sub, Pi.sub_apply, schrodingerOp_apply, freeConstOp, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_neg, lp.coeFn_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, graphLaplacianCLM_apply,
    potentialCLM_apply]; push_cast; ring

private lemma summable_norm_sq (g : L2Z) : Summable fun n : ℤ ↦ ‖g n‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using g.2.summable (by simp)

private lemma coord_norm_le (g : L2Z) (n : ℤ) : ‖g n‖ ≤ ‖g‖ :=
  le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg g) <| by
    rw [lp_norm_sq_eq_tsum g]; exact (summable_norm_sq g).le_tsum n fun _ _ ↦ sq_nonneg _

private lemma tendsto_finset_sum_nhds {α : Type*} (s : Finset α) {g : α → ℕ → ℝ} {b : α → ℝ}
    (hg : ∀ a ∈ s, Tendsto (g a) atTop (𝓝 (b a))) :
    Tendsto (fun j ↦ ∑ a ∈ s, g a j) atTop (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

private lemma tendsto_potentialCLM_sub_const_zero {V_pot : ℤ → ℝ} {c : ℝ}
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) (hW : ∃ M : ℝ, ∀ n : ℤ, |V_pot n - c| ≤ M)
    {f : ℕ → L2Z} (hf_norm : ∀ j : ℕ, ‖f j‖ ≤ 1)
    (hf_pt : ∀ n : ℤ, Tendsto (fun j ↦ f j n) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ‖potentialCLM (fun n ↦ V_pot n - c) hW (f j)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := (tendsto_cofinite_iff_abs_ge.mp hV_lim) (ε / Real.sqrt 2) (by positivity)
  let R : ℕ := Int.toNat (max R₀ 0); let box : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have htail : ∀ n : ℤ, n ∉ box → |V_pot n - c| ^ 2 ≤ ε ^ 2 / 2 := fun n hn ↦ by
    have hR : R₀ ≤ (R : ℤ) := (le_max_left R₀ 0).trans_eq
      (Int.toNat_of_nonneg (le_max_right R₀ 0)).symm
    rw [Finset.mem_Icc, not_and_or] at hn; have := le_abs_self n; have := neg_le_abs n
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hR₀ n (by rcases hn with _ | _ <;> omega)).le 2
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  let W := potentialCLM (fun n ↦ V_pot n - c) hW
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (by
    simpa using (tendsto_finset_sum_nhds box (b := fun _ ↦ 0) fun n _ ↦ by
      simpa [W] using ((show Tendsto (fun j ↦ ((V_pot n - c : ℝ) : ℂ) * f j n) atTop (𝓝 0) by
        simpa using (hf_pt n).const_mul (((V_pot n - c : ℝ) : ℂ))).norm.pow 2)) :
      Tendsto (fun j ↦ ∑ n ∈ box, ‖W (f j) n‖ ^ 2) atTop (𝓝 0))) (ε ^ 2 / 2) (by positivity)
  refine ⟨J, fun j hj ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsum_box : ∑ n ∈ box, ‖W (f j) n‖ ^ 2 < ε ^ 2 / 2 := by
    have := hJ j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
  have hle := (summable_norm_sq (W (f j))).tsum_le_of_sum_le
    (a₂ := (∑ n ∈ box, ‖W (f j) n‖ ^ 2) + (ε ^ 2 / 2) * ‖f j‖ ^ 2) fun S ↦ by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ box)]
      refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn ↦ (Finset.mem_filter.mp hn).2) fun _ _ _ ↦ sq_nonneg _) ?_
      refine (show ∑ n ∈ S.filter (· ∉ box), ‖W (f j) n‖ ^ 2 ≤
          (ε ^ 2 / 2) * ∑ n ∈ S.filter (· ∉ box), ‖f j n‖ ^ 2 from ?_).trans
        (mul_le_mul_of_nonneg_left (by
          rw [lp_norm_sq_eq_tsum (f j)]
          exact (summable_norm_sq (f j)).sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (by positivity))
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
      change ‖((V_pot n - c : ℝ) : ℂ) * f j n‖ ^ 2 ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (htail n (Finset.mem_filter.mp hn).2) (sq_nonneg _)
  rw [← lp_norm_sq_eq_tsum (W (f j))] at hle
  have hf1 : ‖f j‖ ^ 2 ≤ 1 := by nlinarith [hf_norm j, norm_nonneg (f j)]
  nlinarith [norm_nonneg (W (f j))]

private lemma quasimode_residual_tendsto_zero {E : Set ℤ} (hnotLAC : ¬ SatisfiesLAC E)
    {V_pot : ℤ → ℝ} {c : ℝ} (hV_lim : Tendsto V_pot cofinite (𝓝 c))
    (hV : ∃ M : ℝ, ∀ n : ℤ, |V_pot n| ≤ M) :
    ∃ (f : ℕ → L2Z) (μ : ℕ → ℝ),
      (∀ N : ℕ, μ N ∈ Set.Icc c (c + 4)) ∧ (∀ N : ℕ, ‖f N‖ = 1) ∧ (∀ N : ℕ, obsProj E (f N) = 0) ∧
      Tendsto (fun N ↦ ‖schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV (f N) -
        (μ N : ℂ) • f N‖) atTop (𝓝 0) := by
  obtain ⟨f, μ, hμ, hf_norm, hf_obs, hf_res, hf_linf⟩ := arithmetic_quasimodes_H0 hnotLAC c
  have hW_bdd : ∃ M_W : ℝ, ∀ n : ℤ, |V_pot n - c| ≤ M_W :=
    let ⟨M₀, hM₀⟩ := hV; ⟨M₀ + |c|, fun n ↦ (abs_sub (V_pot n) c).trans (add_le_add_left (hM₀ n) _)⟩
  have hW_tend := tendsto_potentialCLM_sub_const_zero hV_lim hW_bdd (fun N ↦ (hf_norm N).le)
    fun n ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [hf_linf ε hε] with N hN; simpa [dist_zero_right] using hN n
  refine ⟨f, μ, hμ, hf_norm, hf_obs, squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using hf_res.add hW_tend)⟩
  rw [show schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV (f N) -
      (μ N : ℂ) • f N = (freeConstOp c (f N) - (μ N : ℂ) • f N) +
        potentialCLM (fun n ↦ V_pot n - c) hW_bdd (f N) by
    rw [← schrodingerOp_sub_freeConstOp V_pot c hV hW_bdd (f N)]; abel]
  exact norm_add_le _ _

private lemma localGcd_shift {E : Set ℤ} {m : ℤ} {L : ℕ} (h : localGcd (localWindow E m L) = 1) :
    localGcd ((localWindow E m L).image (· - m)) = 1 :=
  (Nat.dvd_antisymm
    (dvd_localGcd fun x hx y hy ↦ by
      have := localGcd_dvd_sub (Finset.mem_image_of_mem (· - m) hx)
        (Finset.mem_image_of_mem (· - m) hy); rwa [sub_sub_sub_cancel_right] at this)
    (dvd_localGcd fun a ha b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      rw [sub_sub_sub_cancel_right]; exact localGcd_dvd_sub hx hy)).trans h

private lemma sum_window_le_norm_sq (L N : ℕ) (g : L2Z) :
    ∑ m ∈ Finset.Icc (-(N : ℤ) - (L : ℤ)) ((N : ℤ) + (L : ℤ)),
      ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖g k‖ ^ 2 ≤ (2 * (L : ℝ) + 1) * ‖g‖ ^ 2 := by
  let M_set := Finset.Icc (-(N : ℤ) - (L : ℤ)) ((N : ℤ) + (L : ℤ))
  let K_set := Finset.Icc (-(N : ℤ) - 2 * (L : ℤ)) ((N : ℤ) + 2 * (L : ℤ))
  rw [Finset.sum_congr rfl fun m (hm : m ∈ M_set) ↦ (by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp [M_set, K_set] at hm ⊢; omega) fun _ _ ↦ rfl :
      ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖g k‖ ^ 2 =
        ∑ k ∈ K_set, if k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)) then ‖g k‖ ^ 2 else 0),
    Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun k ↦ (2 * (L : ℝ) + 1) * ‖g k‖ ^ 2) fun k _ ↦ ?_).trans ?_
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : M_set.filter (fun m ↦ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ))) ⊆
        Finset.Icc (k - (L : ℤ)) (k + (L : ℤ)) := fun m hm ↦ by simp at hm ⊢; omega
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Icc]; omega)
  · rw [← Finset.mul_sum, lp_norm_sq_eq_tsum g]
    exact mul_le_mul_of_nonneg_left
      ((summable_norm_sq g).sum_le_tsum K_set fun _ _ ↦ sq_nonneg _) (by positivity)

private lemma sum_shift_Icc {α : Type*} [AddCommMonoid α] (m : ℤ) (L : ℕ) (h : ℤ → α) :
    ∑ n ∈ Finset.Icc (-L : ℤ) L, h (m + n) =
      ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), h k :=
  Finset.sum_bij (fun n _ ↦ m + n) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
    (fun _ _ _ _ heq ↦ by omega)
    (fun k hk ↦ ⟨k - m, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩) (fun _ _ ↦ rfl)

private lemma global_H0_estimate_of_satisfiesLAC {E : Set ℤ} (hE : SatisfiesLAC E)
    (K : ℝ) (hK : 0 < K) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), |lam| ≤ K → ∀ (f : L2Z),
      ‖f‖ ^ 2 ≤ C * ‖freeConstOp c f - (lam : ℂ) • f‖ ^ 2 + C * ‖obsProj E f‖ ^ 2 := by
  classical
  obtain ⟨L, hL, hLAC⟩ := hE; obtain ⟨C, hCpos, hC⟩ := localEstimate_H0_c L hL K hK c
  refine ⟨C, hCpos, fun lam hlam f ↦ ?_⟩
  let r : L2Z := freeConstOp c f - (lam : ℂ) • f
  have hr_apply : ∀ k : ℤ,
      r k = -f (k + 1) - f (k - 1) + ((2 + c - lam : ℝ) : ℂ) * f k := fun k ↦ by
    change (freeConstOp c f - (lam : ℂ) • f) k = _
    simp only [freeConstOp, lp.coeFn_sub, Pi.sub_apply, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, graphLaplacianCLM_apply,
      graphLaplacianFun_lattice1Graph]; push_cast; ring
  have hloc : ∀ m : ℤ, ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖f k‖ ^ 2 ≤
      C * (∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖r k‖ ^ 2 +
        ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖obsProj E f k‖ ^ 2) := fun m ↦ by
    let S := (localWindow E m L).image (· - m); let v : ℤ → ℂ := fun n ↦ f (m + n)
    have hest := hC S (fun s hs ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs; rw [mem_localWindow] at hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (localGcd_shift (hLAC m)) lam hlam v
    have hbij_r : ∑ n ∈ Finset.Icc (-L : ℤ) L,
        ‖-v (n + 1) - v (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v n‖ ^ 2 =
          ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖r k‖ ^ 2 := by
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (sum_shift_Icc m L fun k ↦ ‖r k‖ ^ 2)
      dsimp [v]; rw [show m + (n + 1) = m + n + 1 by omega,
        show m + (n - 1) = m + n - 1 by omega, ← hr_apply (m + n)]
    have hS_le : ∑ s ∈ S, ‖v s‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖obsProj E f k‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.mpr
          ⟨(mem_localWindow.mp hk).1, (mem_localWindow.mp hk).2.1⟩) fun _ _ _ ↦ sq_nonneg _)
      dsimp [v]; rw [show m + (k - m) = k by omega, ← obsProj_apply_mem (mem_localWindow.mp hk).2.2]
    rw [sum_shift_Icc m L fun k ↦ ‖f k‖ ^ 2, hbij_r] at hest
    exact hest.trans (mul_le_mul_of_nonneg_left (add_le_add_right hS_le _) hCpos.le)
  rw [lp_norm_sq_eq_tsum f]; refine (summable_norm_sq f).tsum_le_of_sum_le fun S ↦ ?_
  let N : ℕ := S.sup (fun x : ℤ ↦ x.natAbs)
  let M_set := Finset.Icc (-(N : ℤ) - (L : ℤ)) ((N : ℤ) + (L : ℤ))
  let I_N := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hfin_low : (2 * (L : ℝ) + 1) * (∑ k ∈ I_N, ‖f k‖ ^ 2) ≤
      ∑ m ∈ M_set, ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖f k‖ ^ 2 := by
    have hle1 : ∑ m ∈ M_set, ∑ k ∈ I_N,
        (if k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)) then ‖f k‖ ^ 2 else 0) ≤
        ∑ m ∈ M_set, ∑ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)), ‖f k‖ ^ 2 :=
      Finset.sum_le_sum fun m _ ↦ by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ (Finset.mem_filter.mp hk).2) fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k (hk : k ∈ I_N) ↦ (by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        show (M_set.filter (fun m ↦ k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)))) =
          Finset.Icc (k - (L : ℤ)) (k + (L : ℤ)) by
            ext m; simp only [Finset.mem_filter, M_set, I_N, Finset.mem_Icc] at hk ⊢; omega,
        show (Finset.Icc (k - (L : ℤ)) (k + (L : ℤ))).card = 2 * L + 1 by rw [Int.card_Icc]; omega]
      push_cast; ring : (∑ m ∈ M_set,
        if k ∈ Finset.Icc (m - (L : ℤ)) (m + (L : ℤ)) then ‖f k‖ ^ 2 else 0) =
          (2 * (L : ℝ) + 1) * ‖f k‖ ^ 2), ← Finset.mul_sum] at hle1
    exact hle1
  have hsum_loc := Finset.sum_le_sum fun m (_ : m ∈ M_set) ↦ hloc m
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_loc
  have hcomb : (2 * (L : ℝ) + 1) * ∑ k ∈ I_N, ‖f k‖ ^ 2 ≤
      (2 * (L : ℝ) + 1) * (C * ‖r‖ ^ 2 + C * ‖obsProj E f‖ ^ 2) :=
    (hfin_low.trans (hsum_loc.trans (mul_le_mul_of_nonneg_left
      (add_le_add (sum_window_le_norm_sq L N r) (sum_window_le_norm_sq L N (obsProj E f)))
      hCpos.le))).trans_eq (by ring)
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_Icc.mpr
      (by have := Finset.le_sup (f := fun y : ℤ ↦ y.natAbs) hx; dsimp [N]; omega))
    fun _ _ _ ↦ sq_nonneg _).trans
    (le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < 2 * (L : ℝ) + 1))

/-- On `ℤ` with `V(n) → c` as `|n| → ∞`, `E ⊂ ℤ` is observable at some time for `i ∂_t u = H u`
if and only if `E` satisfies LAC. -/
theorem observableAtSomeTime_iff_satisfiesLAC (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
      V_pot (bounded_of_tendsto_cofinite hV_lim) E ↔ SatisfiesLAC E := by
  let hV := bounded_of_tendsto_cofinite hV_lim
  let H := schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV
  have hhautus : ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph V_pot hV E ↔
      ∃ M m : ℝ, 0 < M ∧ 0 < m ∧
        ∀ (x : L2Z) (lam : ℝ), ‖x‖ ^ 2 ≤ M * ‖H x - (lam : ℂ) • x‖ ^ 2 + m * ‖obsProj E x‖ ^ 2 :=
    SemigroupObservability.isExactObservableAt_ofBoundedExp_iff_hautus
      (isSelfAdjoint_schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV) (obsProj E)
  rw [hhautus]
  have hW_bdd : ∃ M_W : ℝ, ∀ n : ℤ, |V_pot n - c| ≤ M_W :=
    let ⟨M₀, hM₀⟩ := hV; ⟨M₀ + |c|, fun n ↦ (abs_sub (V_pot n) c).trans (add_le_add_left (hM₀ n) _)⟩
  constructor
  · rintro ⟨M, _, hM, _, hH⟩; by_contra hnotLAC
    obtain ⟨f, μ, _, hf_norm, hf_obs, hH_res⟩ := quasimode_residual_tendsto_zero hnotLAC hV_lim hV
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by simpa using (hH_res.pow 2).const_mul M :
      Tendsto (fun N ↦ M * ‖H (f N) - (μ N : ℂ) • f N‖ ^ 2) atTop (𝓝 0))) (1 / 2) (by norm_num)
    have hN' := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    have hineq := hH (f N) (μ N)
    rw [hf_norm N, hf_obs N, norm_zero, one_pow, zero_pow (by norm_num), mul_zero,
      add_zero] at hineq; linarith
  · intro hLAC; by_contra hnot; push Not at hnot
    have hbad : ∀ j : ℕ, ∃ (f : L2Z) (lam : ℝ),
        ‖f‖ = 1 ∧ ‖H f - (lam : ℂ) • f‖ ^ 2 < 1 / ((j : ℝ) + 1) ∧
          ‖obsProj E f‖ ^ 2 < 1 / ((j : ℝ) + 1) := fun j ↦ by
      obtain ⟨x, lam, hx⟩ := hnot ((j : ℝ) + 1) ((j : ℝ) + 1) (by positivity) (by positivity)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, norm_zero, zero_pow (by norm_num)] at hx
        nlinarith [sq_nonneg ‖H 0 - (lam : ℂ) • (0 : L2Z)‖, sq_nonneg ‖obsProj E 0‖]
      let α : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ); let f : L2Z := α • x
      have hni : ‖α‖ = ‖x‖⁻¹ := by
        dsimp [α]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      have h1 : ‖H f - (lam : ℂ) • f‖ ^ 2 = (‖x‖ ^ 2)⁻¹ * ‖H x - (lam : ℂ) • x‖ ^ 2 := by
        rw [show H f - (lam : ℂ) • f = α • (H x - (lam : ℂ) • x) by
          change H (α • x) - (lam : ℂ) • (α • x) = _; rw [H.map_smul, smul_comm, ← smul_sub],
          norm_smul, hni, mul_pow, inv_pow]
      have h2 : ‖obsProj E f‖ ^ 2 = (‖x‖ ^ 2)⁻¹ * ‖obsProj E x‖ ^ 2 := by
        change ‖obsProj E (α • x)‖ ^ 2 = _
        rw [(obsProj E).map_smul, norm_smul, hni, mul_pow, inv_pow]
      have hsum_lt : (‖x‖ ^ 2)⁻¹ * ‖H x - (lam : ℂ) • x‖ ^ 2 +
          (‖x‖ ^ 2)⁻¹ * ‖obsProj E x‖ ^ 2 < 1 / ((j : ℝ) + 1) := by
        rw [← mul_add, inv_mul_lt_iff₀ (sq_pos_of_pos hx_pos),
          mul_one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]; linarith
      refine ⟨f, lam, by change ‖α • x‖ = 1; rw [norm_smul, hni, inv_mul_cancel₀ hx_pos.ne'],
        ?_, ?_⟩
      · rw [h1]; linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖)) (sq_nonneg ‖obsProj E x‖)]
      · rw [h2]; linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖))
          (sq_nonneg ‖H x - (lam : ℂ) • x‖)]
    choose f lam hf_norm hf_res hf_obs using hbad
    let K := ‖H‖ + 1; have hK_pos : 0 < K := by positivity
    have hlam_bdd : ∀ j : ℕ, |lam j| ≤ K := fun j ↦ by
      have h1 : ‖(lam j : ℂ) • f j‖ ≤ ‖H (f j)‖ + ‖H (f j) - (lam j : ℂ) • f j‖ := by
        simpa using norm_sub_le (H (f j)) (H (f j) - (lam j : ℂ) • f j)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hf_norm j, mul_one] at h1
      have h2 : ‖H (f j)‖ ≤ ‖H‖ := by simpa [hf_norm j] using H.le_opNorm (f j)
      have hlt := (hf_res j).le.trans (div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
      dsimp [K]; nlinarith [norm_nonneg (H (f j) - (lam j : ℂ) • f j)]
    obtain ⟨⟨lam_inf, g_inf⟩, _, φ, hφ_mono, htend⟩ :=
      (isCompact_Icc.prod (isCompact_univ_pi fun _ : ℤ ↦
        isCompact_closedBall (0 : ℂ) 1)).tendsto_subseq
        (s := Set.Icc (-K) K ×ˢ Set.pi Set.univ (fun _ : ℤ ↦ Metric.closedBall (0 : ℂ) 1))
        (x := fun j ↦ (lam j, fun n ↦ f j n)) fun j ↦ ⟨abs_le.mp (hlam_bdd j), fun n _ ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right, hf_norm j] using coord_norm_le (f j) n⟩
    have htend_lam : Tendsto (fun j ↦ lam (φ j)) atTop (𝓝 lam_inf) :=
      (continuous_fst.tendsto _).comp htend
    have htend_pt : ∀ n : ℤ, Tendsto (fun j ↦ f (φ j) n) atTop (𝓝 (g_inf n)) := fun n ↦
      (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp htend)) n
    let ψ : L2Z := ⟨g_inf, (memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <| by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine summable_of_sum_le (c := 1) (fun _ ↦ sq_nonneg _) fun S ↦
        le_of_tendsto (tendsto_finset_sum_nhds S fun n _ ↦ (htend_pt n).norm.pow 2)
          (Filter.Eventually.of_forall fun j ↦ ?_)
      have h1 := (summable_norm_sq (f (φ j))).sum_le_tsum S fun _ _ ↦ sq_nonneg _
      rwa [← lp_norm_sq_eq_tsum (f (φ j)), hf_norm (φ j), one_pow] at h1⟩
    have h_inv_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hres_sub_tend : Tendsto (fun j ↦ ‖H (f (φ j)) - (lam (φ j) : ℂ) • f (φ j)‖)
        atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun j ↦ (hf_res (φ j)).le) h_inv_tend).sqrt
    have hobs_sub_tend : Tendsto (fun j ↦ ‖obsProj E (f (φ j))‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun j ↦ (hf_obs (φ j)).le) h_inv_tend).sqrt
    have hψ_eig : H ψ = (lam_inf : ℂ) • ψ := by
      ext n
      have hlhs : Tendsto (fun j ↦ (H (f (φ j)) - (lam (φ j) : ℂ) • f (φ j)) n) atTop
          (𝓝 ((H ψ - (lam_inf : ℂ) • ψ) n)) := by
        simp_rw [show ∀ (g : L2Z) (μ : ℝ), (H g - (μ : ℂ) • g) n =
            -(g (n + 1) + g (n - 1) - 2 * g n) + (V_pot n : ℂ) * g n - (μ : ℂ) * g n from
          fun g μ ↦ by
            change H g n - ((μ : ℂ) • g) n = _
            rw [schrodingerOp_apply, graphLaplacianFun_lattice1Graph, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul]]
        exact (((((htend_pt (n + 1)).add (htend_pt (n - 1))).sub
          ((htend_pt n).const_mul 2)).neg).add ((htend_pt n).const_mul (V_pot n : ℂ))).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp htend_lam).mul (htend_pt n))
      exact sub_eq_zero.mp <| tendsto_nhds_unique hlhs <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ coord_norm_le _ n) hres_sub_tend
    have hψ_obs : obsProj E ψ = 0 := by
      ext n; rw [lp.coeFn_zero, Pi.zero_apply]; by_cases hn : n ∈ E
      · rw [obsProj_apply_mem hn]
        exact tendsto_nhds_unique (htend_pt n) <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ by rw [← obsProj_apply_mem hn (f (φ j))]; exact coord_norm_le _ n)
            hobs_sub_tend
      · exact obsProj_apply_not_mem hn ψ
    have hψ_zero : ψ = 0 :=
      no_hidden_eigenfunctions_asymptotic_c hLAC hV_lim lam_inf ψ hψ_eig hψ_obs
    have hW_sub_tend := tendsto_potentialCLM_sub_const_zero hV_lim hW_bdd
      (fun j ↦ (hf_norm (φ j)).le) fun n ↦ by
        have : g_inf n = 0 := congrArg (fun w : L2Z ↦ w n) hψ_zero; simpa [this] using htend_pt n
    have hH0_tend : Tendsto (fun j ↦ ‖freeConstOp c (f (φ j)) - (lam (φ j) : ℂ) • f (φ j)‖)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using hres_sub_tend.add hW_sub_tend)
      rw [show freeConstOp c (f (φ j)) - (lam (φ j) : ℂ) • f (φ j) =
          (H (f (φ j)) - (lam (φ j) : ℂ) • f (φ j)) -
            potentialCLM (fun n ↦ V_pot n - c) hW_bdd (f (φ j)) by
        rw [← schrodingerOp_sub_freeConstOp V_pot c hV hW_bdd (f (φ j))]; dsimp [H]; abel]
      exact norm_sub_le _ _
    obtain ⟨C, _, hC_est⟩ := global_H0_estimate_of_satisfiesLAC hLAC K hK_pos c
    obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp (by
      simpa using ((hH0_tend.pow 2).const_mul C).add ((hobs_sub_tend.pow 2).const_mul C) :
        Tendsto (fun j ↦ C * ‖freeConstOp c (f (φ j)) - (lam (φ j) : ℂ) • f (φ j)‖ ^ 2 +
          C * ‖obsProj E (f (φ j))‖ ^ 2) atTop (𝓝 0))) (1 / 2) (by norm_num)
    have hj' := hj j le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj'
    have h1 := hC_est (lam (φ j)) (hlam_bdd (φ j)) (f (φ j))
    rw [hf_norm (φ j), one_pow] at h1; linarith

/-- Observability at some time and observability at any time are equivalent on `ℤ`. -/
theorem observableAtSomeTime_iff_observableAtAnyTime_lattice1 (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
      V_pot (bounded_of_tendsto_cofinite hV_lim) E ↔
    ObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
      V_pot (bounded_of_tendsto_cofinite hV_lim) E :=
  ⟨observableAtAnyTime_of_observableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
    V_pot (bounded_of_tendsto_cofinite hV_lim),
   observableAtAnyTime_imp_someTime lattice1Graph boundedDegree_lattice1Graph
    V_pot (bounded_of_tendsto_cofinite hV_lim)⟩

/-- Direct equivalence between any-time Schrödinger observability and LAC on `ℤ`. -/
theorem observableAtAnyTime_iff_satisfiesLAC (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    ObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
      V_pot (bounded_of_tendsto_cofinite hV_lim) E ↔ SatisfiesLAC E :=
  (observableAtSomeTime_iff_observableAtAnyTime_lattice1 E V_pot c hV_lim).symm.trans
    (observableAtSomeTime_iff_satisfiesLAC E V_pot c hV_lim)

/-- For `G = ℤ`, `E ⊂ ℤ`, and `V(n) → c`, some-time observability, any-time observability, and LAC
are equivalent. -/
theorem oneDimLattice_observability_tfae (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    [ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
        V_pot (bounded_of_tendsto_cofinite hV_lim) E,
     ObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
        V_pot (bounded_of_tendsto_cofinite hV_lim) E,
     SatisfiesLAC E].TFAE := by
  tfae_have 1 ↔ 2 := observableAtSomeTime_iff_observableAtAnyTime_lattice1 E V_pot c hV_lim
  tfae_have 1 ↔ 3 := observableAtSomeTime_iff_satisfiesLAC E V_pot c hV_lim
  tfae_finish

/-- Every `(1 / 2)`-thick subset `E ⊂ ℤ` satisfies LAC. -/
theorem satisfiesLAC_of_isThickZ_half {E : Set ℤ} (hE : IsThickZ (1 / 2 : ℝ) E) :
    SatisfiesLAC E := by
  classical
  obtain ⟨L, hL, hcard⟩ := hE; refine ⟨L + 1, by omega, fun m ↦ ?_⟩
  have hcard_ge : ∀ x : ℤ, L + 1 ≤ (localWindow E x L).card := fun x ↦ by
    have hlt_nat : L < (localWindow E x L).card := by
      exact_mod_cast (show (L : ℝ) < (1 / 2 : ℝ) * (2 * (L : ℝ) + 1) by linarith).trans_le (hcard x)
    omega
  have hsub0 : localWindow E m L ⊆ localWindow E m (L + 1) := fun s hs ↦ by
    rw [mem_localWindow] at hs ⊢; exact ⟨by omega, by omega, hs.2.2⟩
  have hsub1 : localWindow E (m + 1) L ⊆ localWindow E m (L + 1) := fun s hs ↦ by
    rw [mem_localWindow] at hs ⊢; exact ⟨by omega, by omega, hs.2.2⟩
  have h2le : 2 ≤ (localWindow E m L).card := by have := hcard_ge m; omega
  let d := localGcd (localWindow E m (L + 1))
  have hd_pos : 0 < d := localGcd_pos_of_two_le_card (h2le.trans (Finset.card_le_card hsub0))
  by_contra hd_ne
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < (localWindow E m L).card)
  by_cases hd3 : 3 ≤ d
  · let a := (localWindow E m L).min' ⟨s₀, hs₀⟩
    have ha_mem : a ∈ localWindow E m L := Finset.min'_mem _ _
    let Q : ℕ := (2 * L) / d
    have hcard_le : (localWindow E m L).card ≤ Q + 1 :=
      (Finset.card_le_card (t := (Finset.range (Q + 1)).image (fun k : ℕ ↦ a + (d : ℤ) * (k : ℤ)))
        fun s hs ↦ by
          have ha_le : a ≤ s := Finset.min'_le _ s hs
          have hdiff_le : s - a ≤ 2 * (L : ℤ) := by
            have hs_w := mem_localWindow.mp hs; have ha_w := mem_localWindow.mp ha_mem; omega
          obtain ⟨k, hk⟩ := localGcd_dvd_natAbs (hsub0 hs) (hsub0 ha_mem)
          have habs : ((s - a).natAbs : ℤ) = s - a := Int.natAbs_of_nonneg (by omega)
          have hk_z : ((s - a).natAbs : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hk
          have hk_le : k ≤ Q := (Nat.le_div_iff_mul_le hd_pos).mpr <| by
            rw [mul_comm]; have : (s - a).natAbs ≤ 2 * L := by omega
            rwa [hk] at this
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by omega⟩).trans
        (Finset.card_image_le.trans (by simp))
    have hQ3 : Q ≤ (2 * L) / 3 := Nat.div_le_div_left hd3 (by omega)
    have := hcard_ge m; omega
  · have hd_eq2 : d = 2 := by change localGcd (localWindow E m (L + 1)) ≠ 1 at hd_ne; omega
    have hpar : ∀ s ∈ localWindow E m (L + 1), s % 2 = s₀ % 2 := fun s hs ↦ by
      have : (2 : ℤ) ∣ s - s₀ := by simpa [d, hd_eq2] using localGcd_dvd_sub hs (hsub0 hs₀)
      omega
    have hwin_le : ∀ x : ℤ, localWindow E x L ⊆ localWindow E m (L + 1) →
        (x - (L : ℤ)) % 2 ≠ s₀ % 2 → (localWindow E x L).card ≤ L := fun x hsubx hne_p ↦
      (Finset.card_le_card (t := (Finset.range L).image (fun k : ℕ ↦ x - (L : ℤ) + 1 + 2 * (k : ℤ)))
        fun s hs ↦ by
          have hs_w := mem_localWindow.mp hs; have := hpar s (hsubx hs)
          have := Int.emod_two_eq_zero_or_one s₀
          refine Finset.mem_image.mpr
            ⟨((s - (x - (L : ℤ) + 1)) / 2).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega).trans
        (Finset.card_image_le.trans (by simp))
    rcases (show (m - (L : ℤ)) % 2 ≠ s₀ % 2 ∨ (m + 1 - (L : ℤ)) % 2 ≠ s₀ % 2 by
        have := Int.emod_two_eq_zero_or_one s₀; omega) with hp0 | hp1
    · have := hwin_le m hsub0 hp0; have := hcard_ge m; omega
    · have := hwin_le (m + 1) hsub1 hp1; have := hcard_ge (m + 1); omega

/-- The sublattice `2ℤ = {n ∈ ℤ : 2 ∣ n}`. -/
@[expose] def evenInts : Set ℤ := {n | 2 ∣ n}
@[simp] theorem mem_evenInts_iff (n : ℤ) : n ∈ evenInts ↔ 2 ∣ n := Iff.rfl

/-- `2ℤ` is `γ`-thick for every `γ < 1 / 2`. -/
theorem isThickZ_evenInts_of_lt_half {γ : ℝ} (hγ : γ < (1 / 2 : ℝ)) : IsThickZ γ evenInts := by
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (1 / (1 - 2 * γ))
  let L' := L + 1; refine ⟨L', by omega, fun x ↦ ?_⟩
  let a : ℤ := if 2 ∣ x - (L' : ℤ) then x - (L' : ℤ) else x - (L' : ℤ) + 1
  have ha_even : 2 ∣ a := by dsimp [a]; split_ifs with h <;> [exact h; omega]
  have hsub : (Finset.range L').image (fun k : ℕ ↦ a + 2 * (k : ℤ)) ⊆
      localWindow evenInts x L' := fun s hs ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs; rw [Finset.mem_range] at hk
    rw [mem_localWindow, mem_evenInts_iff]
    refine ⟨?_, ?_, dvd_add ha_even ⟨k, rfl⟩⟩ <;> (dsimp [a]; split_ifs <;> omega)
  have hinj : Function.Injective (fun k : ℕ ↦ a + 2 * (k : ℤ)) := fun _ _ h ↦ by dsimp at h; omega
  have hreal : (L' : ℝ) ≤ (localWindow evenInts x L').card := by
    exact_mod_cast (by simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
      : L' ≤ (localWindow evenInts x L').card)
  have hL'_gt : 1 < (L' : ℝ) * (1 - 2 * γ) := (div_lt_iff₀ (by linarith : 0 < 1 - 2 * γ)).mp
    (hL_gt.trans (by dsimp [L']; push_cast; linarith))
  linarith

/-- `2ℤ` fails LAC. -/
theorem not_satisfiesLAC_evenInts : ¬ SatisfiesLAC evenInts := fun ⟨L, _, hLAC⟩ ↦ by
  have hdvd : 2 ∣ localGcd (localWindow evenInts 0 L) :=
    dvd_localGcd fun s hs s' hs' ↦ dvd_sub (mem_localWindow.mp hs).2.2 (mem_localWindow.mp hs').2.2
  rw [hLAC 0] at hdvd; omega

/-- Sharpness of `(1 / 2)`-thickness: `2ℤ` is `γ`-thick for every `γ < 1 / 2`, fails LAC, and is
unobservable on `ℤ` for any asymptotically constant `V(n) → c`. -/
theorem evenInts_isThickZ_and_not_observable (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    (∀ γ : ℝ, γ < (1 / 2 : ℝ) → IsThickZ γ evenInts) ∧ ¬ SatisfiesLAC evenInts ∧
      ¬ ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
          V_pot (bounded_of_tendsto_cofinite hV_lim) evenInts ∧
      ¬ ObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
          V_pot (bounded_of_tendsto_cofinite hV_lim) evenInts :=
  ⟨fun _ ↦ isThickZ_evenInts_of_lt_half, not_satisfiesLAC_evenInts,
   mt (observableAtSomeTime_iff_satisfiesLAC evenInts V_pot c hV_lim).mp not_satisfiesLAC_evenInts,
   mt (observableAtAnyTime_iff_satisfiesLAC evenInts V_pot c hV_lim).mp not_satisfiesLAC_evenInts⟩

/-- Non-observable modulus-`9` set `9ℤ ∪ (9ℤ + 3)`. -/
@[expose] def mod9GapSet : Set ℤ := {n | n % 9 = 0 ∨ n % 9 = 3}
/-- Observable modulus-`9` set `9ℤ ∪ (9ℤ + 1)`. -/
@[expose] def mod9CoprimeSet : Set ℤ := {n | n % 9 = 0 ∨ n % 9 = 1}
@[simp] theorem mem_mod9GapSet_iff (n : ℤ) : n ∈ mod9GapSet ↔ n % 9 = 0 ∨ n % 9 = 3 := Iff.rfl
@[simp] theorem mem_mod9CoprimeSet_iff (n : ℤ) : n ∈ mod9CoprimeSet ↔ n % 9 = 0 ∨ n % 9 = 1 :=
  Iff.rfl

private lemma isThickZ_two_ninths_of_two_residues {r : ℤ} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    IsThickZ (2 / 9 : ℝ) {n : ℤ | n % 9 = 0 ∨ n % 9 = r} := ⟨4, by norm_num, fun x ↦ by
  let a := x - 4; let q := a / 9; let rem := a % 9
  let s₁ : ℤ := if rem = 0 then 9 * q else 9 * (q + 1)
  let s₂ : ℤ := if rem ≤ r then 9 * q + r else 9 * (q + 1) + r
  have hs₁ : s₁ ∈ localWindow {n : ℤ | n % 9 = 0 ∨ n % 9 = r} x 4 := mem_localWindow.mpr <| by
    refine ⟨?_, ?_, Or.inl ?_⟩ <;> (dsimp [s₁, a, q, rem] at *; split_ifs <;> omega)
  have hs₂ : s₂ ∈ localWindow {n : ℤ | n % 9 = 0 ∨ n % 9 = r} x 4 := mem_localWindow.mpr <| by
    refine ⟨?_, ?_, Or.inr ?_⟩ <;> (dsimp [s₂, a, q, rem] at *; split_ifs <;> omega)
  have hge : (2 : ℝ) ≤ (localWindow {n : ℤ | n % 9 = 0 ∨ n % 9 = r} x 4).card := by
    exact_mod_cast Finset.one_lt_card.mpr ⟨s₁, hs₁, s₂, hs₂, fun heq ↦ by
      have : s₁ % 9 = 0 := by dsimp [s₁]; split_ifs <;> omega
      have : s₂ % 9 = r := by dsimp [s₂]; split_ifs <;> omega
      omega⟩
  linarith⟩

/-- Modulus-`9` arithmetic comparison: `9ℤ ∪ (9ℤ + 3)` and `9ℤ ∪ (9ℤ + 1)` are both `(2 / 9)`-thick,
yet the former fails LAC and is unobservable while the latter satisfies LAC and is observable. -/
theorem mod9_witnesses (V_pot : ℤ → ℝ) (c : ℝ) (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    IsThickZ (2 / 9 : ℝ) mod9GapSet ∧ ¬ SatisfiesLAC mod9GapSet ∧
      ¬ ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
          V_pot (bounded_of_tendsto_cofinite hV_lim) mod9GapSet ∧
      IsThickZ (2 / 9 : ℝ) mod9CoprimeSet ∧ SatisfiesLAC mod9CoprimeSet ∧
      ObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
          V_pot (bounded_of_tendsto_cofinite hV_lim) mod9CoprimeSet := by
  have hnot_gap : ¬ SatisfiesLAC mod9GapSet := fun ⟨L, _, hLAC⟩ ↦ by
    have hdvd : 3 ∣ localGcd (localWindow mod9GapSet 0 L) := dvd_localGcd fun s hs s' hs' ↦ by
      have hs1 := (mem_localWindow.mp hs).2.2; have hs2 := (mem_localWindow.mp hs').2.2
      rw [mem_mod9GapSet_iff] at hs1 hs2; omega
    rw [hLAC 0] at hdvd; omega
  have hlac_cop : SatisfiesLAC mod9CoprimeSet := ⟨5, by norm_num, fun m ↦ by
    let q := (m - 5 + 8) / 9
    have hdvd1 := localGcd_dvd_natAbs
      (show 9 * q + 1 ∈ localWindow mod9CoprimeSet m 5 from
        mem_localWindow.mpr ⟨by omega, by omega, Or.inr (by omega)⟩)
      (show 9 * q ∈ localWindow mod9CoprimeSet m 5 from
        mem_localWindow.mpr ⟨by omega, by omega, Or.inl (by omega)⟩)
    rw [show (9 * q + 1 - 9 * q).natAbs = 1 by omega] at hdvd1; exact Nat.dvd_one.mp hdvd1⟩
  exact ⟨isThickZ_two_ninths_of_two_residues (r := 3) (by norm_num) (by norm_num), hnot_gap,
    mt (observableAtSomeTime_iff_satisfiesLAC mod9GapSet V_pot c hV_lim).mp hnot_gap,
    isThickZ_two_ninths_of_two_residues (r := 1) (by norm_num) (by norm_num), hlac_cop,
    (observableAtAnyTime_iff_satisfiesLAC mod9CoprimeSet V_pot c hV_lim).mpr hlac_cop⟩

/-- LAC implies positive thickness. -/
theorem exists_isThickZ_of_satisfiesLAC {E : Set ℤ} (hE : SatisfiesLAC E) :
    ∃ γ : ℝ, 0 < γ ∧ IsThickZ γ E :=
  let ⟨L, hL, hLAC⟩ := hE; ⟨2 / (2 * (L : ℝ) + 1), by positivity, L, hL, fun x ↦ by
    rw [div_mul_cancel₀ 2 (by positivity : (0 : ℝ) < 2 * (L : ℝ) + 1).ne']
    exact_mod_cast two_le_card_of_localGcd_eq_one (hLAC x)⟩

private lemma continuous_heatEvo {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (V_pot : V → ℝ)
    (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) :
    Continuous (fun t : ℝ ↦ heatEvo G hdeg V_pot hV t) := by
  let +nondep : NormedAlgebra ℚ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.neg).smul continuous_const)

private lemma norm_heatEvo_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (V_pot : V → ℝ)
    (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖heatEvo G hdeg V_pot hV t‖ ≤ Real.exp (T * ‖schrodingerOp G hdeg V_pot hV‖) := by
  refine (TauCeti.norm_exp_smul_le
    (by rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le)
    (schrodingerOp G hdeg V_pot hV) (-(t : ℂ))).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0, mul_comm]
  exact mul_le_mul_of_nonneg_right htT (norm_nonneg _)

private lemma bounded_heat_duhamel_bound {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (V_pot : V → ℝ)
    (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) (μ : ℝ) (f : lp (fun _ : V ↦ ℂ) 2)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖heatEvo G hdeg V_pot hV t f - ((Real.exp (-t * μ) : ℂ) • f)‖ ≤
      t * Real.exp (T * (‖schrodingerOp G hdeg V_pot hV‖ + |μ|)) *
        ‖schrodingerOp G hdeg V_pot hV f - (μ : ℂ) • f‖ := by
  let H := schrodingerOp G hdeg V_pot hV; let S := heatEvo G hdeg V_pot hV
  let err := H f - (μ : ℂ) • f; let c : ℝ → ℂ := fun s ↦ (Real.exp (-s * μ) : ℂ)
  let g : ℝ → lp (fun _ : V ↦ ℂ) 2 := fun s ↦ c s • S (t - s) f
  let g' : ℝ → lp (fun _ : V ↦ ℂ) 2 := fun s ↦ c s • S (t - s) err
  have hexp_d : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ S u) ((-1 : ℂ) • (S r * H)) r := fun r ↦ by
    convert ((_root_.hasDerivAt_exp_smul_const H (-(r : ℂ))).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt r (Complex.ofRealCLM.hasDerivAt.neg) using 1; · rfl
    · change (-1 : ℂ) • (S r * H) = (-Complex.ofRealCLM 1) • (S r * H)
      simp [Complex.ofRealCLM_apply]
  have hS_sub : ∀ s : ℝ, HasDerivAt (fun s' : ℝ ↦ S (t - s') f) (S (t - s) (H f)) s := fun s ↦ by
    have h1 := ((ContinuousLinearMap.apply ℂ _ f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (t - s) (hexp_d (t - s))
    convert h1.scomp s (by simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add t :
      HasDerivAt (fun s' : ℝ ↦ t - s') (-1) s) using 1; · ext s'; rfl
    · change S (t - s) (H f) = (-1 : ℝ) • (((-1 : ℂ) • (S (t - s) * H)) f)
      simp [ContinuousLinearMap.mul_def]
  have hc_d : ∀ s : ℝ, HasDerivAt c ((-(μ : ℂ)) * c s) s := fun s ↦ by
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (by simpa [mul_comm] using ((hasDerivAt_id s).neg.mul_const μ).exp :
        HasDerivAt (fun s' : ℝ ↦ Real.exp (-s' * μ)) (-μ * Real.exp (-s * μ)) s) using 1
    · ext s'; rfl
    · simp [c, Complex.ofRealCLM_apply]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    convert (hc_d s).smul (hS_sub s) using 1
    change c s • (S (t - s)) (H f - (μ : ℂ) • f) =
      c s • (S (t - s)) (H f) + (-(μ : ℂ) * c s) • (S (t - s)) f
    rw [(S (t - s)).map_sub, (S (t - s)).map_smul, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  have hg'_cont : Continuous g' :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const))).smul
      (((continuous_heatEvo G hdeg V_pot hV).comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const)
  have hS0 : S 0 f = f := by
    let +nondep : NormedAlgebra ℚ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :=
      .restrictScalars ℚ ℂ _
    change (NormedSpace.exp (-(0 : ℂ) • H)) f = f
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [norm_sub_rev, show c t • f - S t f = g t - g 0 by
    change c t • f - S t f = c t • S (t - t) f - c 0 • S (t - 0) f
    rw [sub_self, hS0, sub_zero, show c 0 = 1 by simp [c], one_smul],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hg'_cont.intervalIntegrable (μ := volume) 0 t)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (T * (‖H‖ + |μ|)) * ‖err‖) fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg ht0]; ring)
  rw [Set.uIoc_of_le ht0] at hs; have hs0 : 0 ≤ s := hs.1.le; have hst : s ≤ t := hs.2
  change ‖c s • S (t - s) err‖ ≤ _
  rw [norm_smul, show ‖c s‖ = Real.exp (-s * μ) by
    dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
  have he1 : Real.exp (-s * μ) ≤ Real.exp (T * |μ|) := Real.exp_le_exp.mpr <|
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg, abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_right (hst.trans htT) (abs_nonneg μ)
  have he2 : ‖S (t - s) err‖ ≤ Real.exp (T * ‖H‖) * ‖err‖ :=
    ((S (t - s)).le_opNorm err).trans <| mul_le_mul_of_nonneg_right
      (norm_heatEvo_le G hdeg V_pot hV (by linarith) (by linarith)) (norm_nonneg err)
  refine (mul_le_mul he1 he2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, show T * |μ| + T * ‖H‖ = T * (‖H‖ + |μ|) by ring]

/-- Equivalence of some-time heat observability and LAC on `ℤ` with `V(n) → c`. -/
theorem heatObservableAtSomeTime_iff_satisfiesLAC (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    HeatObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
      V_pot (bounded_of_tendsto_cofinite hV_lim) E ↔ SatisfiesLAC E := by
  let hV := bounded_of_tendsto_cofinite hV_lim
  let H := schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV
  constructor
  · rintro ⟨T, hT, C_T, hC_T, hobs⟩; by_contra hnotLAC
    obtain ⟨f, μ, hμ, hf_norm, hf_obs, hH_res⟩ := quasimode_residual_tendsto_zero hnotLAC hV_lim hV
    let Mc : ℝ := max |c| |c + 4|
    have hμ_abs : ∀ N : ℕ, |μ N| ≤ Mc := fun N ↦ abs_le.mpr
      ⟨by have := (Set.mem_Icc.mp (hμ N)).1; have := neg_le_abs c; dsimp [Mc]
          linarith [le_max_left |c| |c + 4|],
       by have := (Set.mem_Icc.mp (hμ N)).2; have := le_abs_self (c + 4); dsimp [Mc]
          linarith [le_max_right |c| |c + 4|]⟩
    let K_exp := Real.exp (2 * T * (‖H‖ + Mc))
    have hint_bound : ∀ N : ℕ,
        ∫ t in (0 : ℝ)..T, ‖obsProj E (heatEvo lattice1Graph boundedDegree_lattice1Graph
          V_pot hV t (f N))‖ ^ 2 ≤
          (T ^ 3 / 3) * K_exp * ‖H (f N) - (μ N : ℂ) • f N‖ ^ 2 := fun N ↦ by
      refine (intervalIntegral.integral_mono_on hT.le
        ((((obsProj E).continuous.comp
          ((continuous_heatEvo _ _ _ _).clm_apply continuous_const)).norm.pow 2).intervalIntegrable
            (μ := volume) 0 T)
        (Continuous.intervalIntegrable
          (u := fun t : ℝ ↦ t ^ 2 * (K_exp * ‖H (f N) - (μ N : ℂ) • f N‖ ^ 2)) (by fun_prop) 0 T)
        fun t ht ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring)
      let α : ℂ := (Real.exp (-t * μ N) : ℂ)
      have h1 : ‖obsProj E (heatEvo lattice1Graph boundedDegree_lattice1Graph V_pot hV t (f N))‖ ≤
          ‖heatEvo lattice1Graph boundedDegree_lattice1Graph V_pot hV t (f N) - α • f N‖ := by
        rw [← sub_zero (obsProj E _), ← show obsProj E (α • f N) = 0 by
          rw [(obsProj E).map_smul, hf_obs N, smul_zero], ← map_sub]; exact norm_obsProj_le E _
      have hexp_le : Real.exp (T * (‖H‖ + |μ N|)) ≤ Real.exp (T * (‖H‖ + Mc)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_right (hμ_abs N) _) hT.le)
      have h3 := h1.trans ((bounded_heat_duhamel_bound lattice1Graph boundedDegree_lattice1Graph
        V_pot hV (μ N) (f N) ht.1 ht.2).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le ht.1) (norm_nonneg _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
      rw [mul_pow, mul_pow, show Real.exp (T * (‖H‖ + Mc)) ^ 2 = K_exp by
        dsimp [K_exp]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]; ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by
      simpa using ((hH_res.pow 2).const_mul ((T ^ 3 / 3) * K_exp)).const_mul C_T :
        Tendsto (fun N ↦ C_T * ((T ^ 3 / 3) * K_exp * ‖H (f N) - (μ N : ℂ) • f N‖ ^ 2))
          atTop (𝓝 0))) (1 / 2) (by norm_num)
    have hN' := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    have h1 := hobs (f N); rw [hf_norm N, one_pow] at h1
    linarith [mul_le_mul_of_nonneg_left (hint_bound N) hC_T.le]
  · exact fun hLAC ↦ ⟨1, zero_lt_one, heatObservableAtAnyTime_of_observableAtSomeTime
      lattice1Graph boundedDegree_lattice1Graph V_pot hV
      ((observableAtSomeTime_iff_satisfiesLAC E V_pot c hV_lim).mpr hLAC) 1 zero_lt_one⟩

/-- Equivalence of any-time heat observability and LAC on `ℤ` with `V(n) → c`. -/
theorem heatObservableAtAnyTime_iff_satisfiesLAC (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    HeatObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
      V_pot (bounded_of_tendsto_cofinite hV_lim) E ↔ SatisfiesLAC E :=
  ⟨fun hany ↦ (heatObservableAtSomeTime_iff_satisfiesLAC E V_pot c hV_lim).mp
    ⟨1, zero_lt_one, hany 1 zero_lt_one⟩,
   fun hLAC ↦ heatObservableAtAnyTime_of_observableAtSomeTime lattice1Graph
    boundedDegree_lattice1Graph V_pot (bounded_of_tendsto_cofinite hV_lim)
    ((observableAtSomeTime_iff_satisfiesLAC E V_pot c hV_lim).mpr hLAC)⟩

/-- On `ℤ` with `V(n) → c`, heat observability at some time, heat observability at any time, and
LAC are equivalent. -/
theorem oneDimLattice_heat_observability_tfae (E : Set ℤ) (V_pot : ℤ → ℝ) (c : ℝ)
    (hV_lim : Tendsto V_pot cofinite (𝓝 c)) :
    [HeatObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
        V_pot (bounded_of_tendsto_cofinite hV_lim) E,
     HeatObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
        V_pot (bounded_of_tendsto_cofinite hV_lim) E,
     SatisfiesLAC E].TFAE := by
  tfae_have 1 ↔ 3 := heatObservableAtSomeTime_iff_satisfiesLAC E V_pot c hV_lim
  tfae_have 2 ↔ 3 := heatObservableAtAnyTime_iff_satisfiesLAC E V_pot c hV_lim
  tfae_finish

end Papers.arxiv_2511_10358
end
