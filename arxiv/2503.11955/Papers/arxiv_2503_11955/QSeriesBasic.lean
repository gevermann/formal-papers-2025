module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.Defs
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Analysis.QCalculus.QThetaSeries

import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Basic $q$-Series Identities and Higher-Order $q$-Borel Summation

Formalization of the foundational summability bounds, single-variable specialization (1.16),
$\alpha = 1$ specialization (1.17), Lemma 1 (higher-order $q$-Kummer formal and convergent
solutions), Theorem 5 (higher-order $q$-Borel--Laplace representation of $\hat{\mu}_N$ and $f_N$),
and eq. (2.9) for $f_1$ from G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers'
multivariable $\mu$-function"* (`arXiv:2503.11955`).

## Main declarations

* Domain and summability: `xCoord_mul_qParam_zpow_ne_one`, `qThetaSeries_neg_xCoord_ne_zero`,
  `summable_multiMu`, `summable_multiGenMu`, `summable_fMulti`, `summable_genMu`,
  `summable_fMulti_one`.
* Specializations: `multiGenMu_one`, `multiGenMu_fin_one`.
* Higher-order $q$-Kummer equations: `qShiftSeries`, `qProdSeriesOp`, `qDiffSeriesOp`,
  `tildeFKSeries`, `qThetaSeries_div_mul_q`, `qDiffSeriesOp_tildeFKSeries_eq_zero`, `qProdOp`,
  `qDiffFunOp`, `convSolFun`, `summable_convSolFun`, `qDiffFunOp_convSolFun_eq_zero`,
  `tildeFMultiSeries`, `qDiffSpecialSeriesOp`, `qDiffSpecialSeries_tildeFMultiSeries_eq_zero`.
* $q$-Borel summation and $f_N$: `multiGenMu_eq_fMulti`, `qBorelOrder_tildeFMulti_eq`,
  `qLaplaceOrder_borel_eq_fMulti`, `multiGenMu_eq_qLaplaceOrder_borel`, `genMu_eq_fMulti_one`.

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`):
  - Section 1 (`L336-420`): eqs. (1.16) and (1.17).
  - Section 2 (`L692-915`): Lemma 1 (`lem: qK FS`), Theorem 5 (`thm: fN=muN`), and eq. (2.9).

## Formalization Notes

* Eq. (1.16) (`main.tex:412`): the second argument of $\hat{\mu}_1$ requires $\tau - v$ rather
  than $-v$, and the right-hand side evaluates $\mu(u_0, v; \alpha; \tau)$ rather than
  $\mu(u_0, u_1; \alpha; \tau)$.
-/

namespace Papers.arxiv_2503_11955

open Complex Filter MeasureTheory Set Topology
open scoped Real UpperHalfPlane

public section

/-! ### Section 1: Domain Non-Vanishing and Absolute Summability -/

/-- If `u ∉ τ.periodPair.lattice`, then `xCoord u * qParam τ ^ k ≠ 1` for every `k : ℤ`. -/
lemma xCoord_mul_qParam_zpow_ne_one {u : ℂ} {τ : ℍ} (hu : u ∉ τ.periodPair.lattice)
    (k : ℤ) : xCoord u * qParam τ ^ k ≠ 1 := by
  intro h
  apply hu
  have hexp : cexp (2 * π * I * (u + (k : ℂ) * (τ : ℂ))) = 1 := by
    rw [← xCoord_def, xCoord_add_int_mul_tau]; exact h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hu_eq : u = ((-k : ℤ) : ℂ) * (τ : ℂ) + (m : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc 2 * π * I * u
        = 2 * π * I * (u + (k : ℂ) * (τ : ℂ)) - 2 * π * I * ((k : ℂ) * τ) := by ring
      _ = (m : ℂ) * (2 * π * I) - 2 * π * I * ((k : ℂ) * τ) := by rw [hm]
      _ = 2 * π * I * (((-k : ℤ) : ℂ) * (τ : ℂ) + (m : ℂ)) := by push_cast; ring
  rw [hu_eq]
  exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (-k) m

/-- Bridge between `QCalculus.qThetaSeries (qParam τ) (-xCoord u)` and
`UpperHalfPlane.jacobiOddTheta`. -/
lemma qThetaSeries_neg_xCoord (τ : ℍ) (u : ℂ) :
    QCalculus.qThetaSeries (qParam τ) (-xCoord u) =
      I * cexp (π * I * u - π * I * (τ : ℂ) / 4) * τ.jacobiOddTheta u := by
  rw [qParam_def, xCoord_def, QCalculus.qThetaSeries_neg_cexp_eq_jacobiOddTheta]

/-- If `u ∉ τ.periodPair.lattice`, then `QCalculus.qThetaSeries (qParam τ) (-xCoord u) ≠ 0`. -/
lemma qThetaSeries_neg_xCoord_ne_zero {u : ℂ} {τ : ℍ} (hu : u ∉ τ.periodPair.lattice) :
    QCalculus.qThetaSeries (qParam τ) (-xCoord u) ≠ 0 := by
  rw [qThetaSeries_neg_xCoord]
  refine mul_ne_zero (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)) ?_
  rwa [ne_eq, UpperHalfPlane.jacobiOddTheta_eq_zero_iff]

/-- If `u ∉ τ.periodPair.lattice`, then `(xCoord u * qParam τ ^ k; qParam τ)_∞ ≠ 0` for all
`k : ℤ`. -/
lemma qPochhammerInf_xCoord_mul_qParam_ne_zero {u : ℂ} {τ : ℍ}
    (hu : u ∉ τ.periodPair.lattice) (k : ℤ) :
    TauCeti.qPochhammerInf (xCoord u * qParam τ ^ k) (qParam τ) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero (norm_qParam_lt_one τ) fun m ↦ ?_
  rw [mul_assoc, ← zpow_natCast (qParam τ) m, ← zpow_add₀ (qParam_ne_zero τ)]
  exact xCoord_mul_qParam_zpow_ne_one hu (k + m)

private lemma exists_bound_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, f m ≤ C := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let S := (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ f
  refine ⟨max 1 (max (L + 1) S), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
  rcases le_or_gt m M with hm | hm
  · exact (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · have hdm := hM m hm.le; rw [Real.dist_eq, abs_lt] at hdm
    exact (by linarith : f m ≤ L + 1).trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma sum_range_sub_eq_choose_two (m : ℕ) :
    ∑ r ∈ Finset.range m, (m - r) = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]; simp only [Nat.succ_sub_succ_eq_sub]
    rw [ih, Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]; ring

lemma exists_bound_qPochhammerInf_ratio {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hw : ∀ k : ℤ, w * q ^ k ≠ 1) (R₀ : ℝ) :
    ∃ (C R : ℝ), 0 < C ∧ 1 ≤ R ∧ ∀ a : ℂ, ‖a‖ ≤ R₀ → ∀ k : ℤ,
      ‖TauCeti.qPochhammerInf (a * w * q ^ k) q /
        TauCeti.qPochhammerInf (w * q ^ k) q‖ ≤ C * R ^ k.natAbs := by
  by_cases hw0 : w = 0
  · exact ⟨1, 1, one_pos, le_rfl, fun a _ k ↦ by simp [hw0]⟩
  set M₀ : ℝ := max R₀ 0
  set C₁ : ℝ := (1 + M₀ * ‖w‖) * Real.exp (‖q‖ * (M₀ * ‖w‖) / (1 - ‖q‖))
  have hC₁_pos : 0 < C₁ := by positivity
  have hnum_nat : ∀ a : ℂ, ‖a‖ ≤ R₀ → ∀ m : ℕ,
      ‖TauCeti.qPochhammerInf (a * w * q ^ m) q‖ ≤ C₁ := fun a ha m ↦ by
    have haw_le : ‖a * w * q ^ m‖ ≤ M₀ * ‖w‖ := by
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)).trans
        (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _)) (norm_nonneg w))
    exact (TauCeti.norm_qPochhammerInf_le hq _).trans (mul_le_mul
      ((norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_nonneg _) (by positivity))
  have hlim0 : Tendsto (fun m : ℕ ↦ w * q ^ m) atTop (𝓝 (w * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_of_tendsto
    ((TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by simpa using hlim0)).inv₀
      one_ne_zero).norm
  have hqw_inf_ne : TauCeti.qPochhammerInf (q / w) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun r hr ↦ hw (-(r + 1 : ℤ)) ?_
    rw [zpow_neg, zpow_add₀ hq0, zpow_one, zpow_natCast]
    calc w * (q ^ r * q)⁻¹ = (q / w * q ^ r)⁻¹ := by field_simp [hq0, hw0, pow_ne_zero r hq0]
      _ = 1 := by rw [hr, inv_one]
  obtain ⟨C₃, _, hC₃⟩ := exists_bound_of_tendsto
    ((TauCeti.tendsto_qPochhammer hq (q / w)).inv₀ hqw_inf_ne).norm
  set C₄ : ℝ := ‖(TauCeti.qPochhammerInf w q)⁻¹‖
  set C : ℝ := max (C₁ * C₂) (C₁ * C₃ * C₄)
  set R : ℝ := max 1 ((1 + M₀ * ‖w‖) / ‖w‖)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, R, hC_pos, le_max_left _ _, fun a ha k ↦ ?_⟩
  cases k with
  | ofNat m =>
    rw [show (Int.ofNat m).natAbs = m from rfl, Int.ofNat_eq_natCast, zpow_natCast,
      div_eq_mul_inv, norm_mul]
    exact (mul_le_mul (hnum_nat a ha m) (hC₂ m) (norm_nonneg _) hC₁_pos.le).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hC_pos.le (one_le_pow₀ (le_max_left _ _))))
  | negSucc m' =>
    set m : ℕ := m' + 1
    have hqk : q ^ Int.negSucc m' = (q ^ m)⁻¹ := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hqm0 : q ^ m ≠ 0 := pow_ne_zero m hq0
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hnum_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * w * (q ^ m)⁻¹) m
    have hden_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (w * (q ^ m)⁻¹) m
    rw [show a * w * (q ^ m)⁻¹ * q ^ m = a * w by field_simp [hqm0]] at hnum_split
    rw [show w * (q ^ m)⁻¹ * q ^ m = w by field_simp [hqm0]] at hden_split
    rw [show (Int.negSucc m').natAbs = m from rfl, hqk, hnum_split, hden_split,
      div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul]
    have hpoch_num : ‖TauCeti.qPochhammer (a * w * (q ^ m)⁻¹) q m‖ ≤
        (1 + M₀ * ‖w‖) ^ m * (‖q‖ ^ ((m + 1).choose 2))⁻¹ := by
      rw [TauCeti.qPochhammer_def, norm_prod]
      have hterm_le : ∀ r ∈ Finset.range m,
          ‖1 - a * w * (q ^ m)⁻¹ * q ^ r‖ ≤ (1 + M₀ * ‖w‖) * (‖q‖ ^ (m - r))⁻¹ := by
        intro r hr
        have hrm : r < m := Finset.mem_range.mp hr
        have hqmr : (q ^ m)⁻¹ * q ^ r = (q ^ (m - r))⁻¹ := by
          rw [show q ^ m = q ^ (m - r) * q ^ r by rw [← pow_add, Nat.sub_add_cancel hrm.le],
            mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hq0), mul_one]
        have hge1 : 1 ≤ (‖q‖ ^ (m - r))⁻¹ :=
          (one_le_inv₀ (pow_pos hq_pos _)).mpr (pow_le_one₀ hq_pos.le hq.le)
        have haw : ‖a‖ * ‖w‖ ≤ M₀ * ‖w‖ :=
          mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _)) hw_pos.le
        rw [mul_assoc (a * w), hqmr]
        refine (norm_sub_le (1 : ℂ) _).trans ?_
        rw [norm_one, norm_mul, norm_mul, norm_inv, norm_pow]; nlinarith [pow_pos hq_pos (m - r)]
      have hprod_aux : ∀ s : Finset ℕ,
          (∀ r ∈ s, ‖1 - a * w * (q ^ m)⁻¹ * q ^ r‖ ≤ (1 + M₀ * ‖w‖) * (‖q‖ ^ (m - r))⁻¹) →
          ∏ r ∈ s, ‖1 - a * w * (q ^ m)⁻¹ * q ^ r‖ ≤
            ∏ r ∈ s, ((1 + M₀ * ‖w‖) * (‖q‖ ^ (m - r))⁻¹) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert r s hrs ih =>
          rw [Finset.prod_insert hrs, Finset.prod_insert hrs]
          exact mul_le_mul (hs r (Finset.mem_insert_self r s))
            (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      calc ∏ r ∈ Finset.range m, ‖1 - a * w * (q ^ m)⁻¹ * q ^ r‖
          ≤ ∏ r ∈ Finset.range m, ((1 + M₀ * ‖w‖) * (‖q‖ ^ (m - r))⁻¹) :=
            hprod_aux (Finset.range m) hterm_le
        _ = (1 + M₀ * ‖w‖) ^ m * (‖q‖ ^ ((m + 1).choose 2))⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
              Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_range_sub_eq_choose_two]
    have hpoch_den : ‖(TauCeti.qPochhammer (w * (q ^ m)⁻¹) q m)⁻¹‖ ≤
        ‖w‖⁻¹ ^ m * ‖q‖ ^ ((m + 1).choose 2) * C₃ := by
      rw [QCalculus.qPochhammer_mul_inv_pow_eq hq0 hw0 m, mul_inv, mul_inv, mul_inv,
        norm_mul, norm_mul, norm_mul]
      simp only [norm_inv, norm_pow, norm_neg, norm_one, one_pow, inv_one, one_mul, inv_inv,
        ← inv_pow]
      exact mul_le_mul_of_nonneg_left (by simpa only [norm_inv] using hC₃ m) (by positivity)
    have hnum0 : ‖TauCeti.qPochhammerInf (a * w) q‖ ≤ C₁ := by simpa using hnum_nat a ha 0
    have hqch0 : ‖q‖ ^ ((m + 1).choose 2) ≠ 0 := pow_ne_zero _ hq_pos.ne'
    calc ‖TauCeti.qPochhammer (a * w * (q ^ m)⁻¹) q m‖ * ‖TauCeti.qPochhammerInf (a * w) q‖ *
            (‖(TauCeti.qPochhammer (w * (q ^ m)⁻¹) q m)⁻¹‖ * C₄)
        ≤ ((1 + M₀ * ‖w‖) ^ m * (‖q‖ ^ ((m + 1).choose 2))⁻¹) * C₁ *
            ((‖w‖⁻¹ ^ m * ‖q‖ ^ ((m + 1).choose 2) * C₃) * C₄) := by gcongr
      _ = (C₁ * C₃ * C₄) * ((1 + M₀ * ‖w‖) / ‖w‖) ^ m := by
          rw [div_pow, inv_pow]; field_simp [hqch0, hw_pos.ne']
      _ ≤ C * R ^ m := mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) m) (by positivity) hC_pos.le

private lemma summable_prod_fin_int_of_nonneg {N : ℕ} {g : Fin N → ℤ → ℝ}
    (hg_nn : ∀ j m, 0 ≤ g j m) (hg : ∀ j : Fin N, Summable (g j)) :
    Summable fun n : Fin N → ℤ ↦ ∏ j : Fin N, g j (n j) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ N ih =>
    let e : ℤ × (Fin N → ℤ) ≃ (Fin (N + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun n ↦ (n 0, Fin.tail n)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun n ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← e.summable_iff, show ((fun n ↦ ∏ j : Fin (N + 1), g j (n j)) ∘ e) =
        fun p ↦ g 0 p.1 * ∏ j : Fin N, g (Fin.succ j) (p.2 j) from by
      ext ⟨m, r⟩; exact Fin.prod_univ_succ fun j ↦ g j (Fin.cons (α := fun _ ↦ ℤ) m r j)]
    refine (summable_prod_of_nonneg fun ⟨m, r⟩ ↦
      mul_nonneg (hg_nn 0 m) (Finset.prod_nonneg fun j _ ↦ hg_nn (Fin.succ j) (r j))).mpr ⟨?_, ?_⟩
    · exact fun m ↦ (ih (fun j ↦ hg_nn (Fin.succ j)) (fun j ↦ hg (Fin.succ j))).mul_left (g 0 m)
    · simp_rw [tsum_mul_left]; exact (hg 0).mul_right _

private lemma summable_norm_zpow_neg_mul_q_tri {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) :
    Summable fun m : ℤ ↦ R ^ m.natAbs * ‖z ^ (-m) * q ^ (m * (m + 1) / 2)‖ := by
  have hterm : ∀ (c : ℝ) (hc : 0 < c) (m : ℤ),
      ‖((c : ℂ) * z) ^ (-m) * q ^ ((-m) * ((-m) - 1) / 2)‖ =
        c ^ (-m) * ‖z ^ (-m) * q ^ (m * (m + 1) / 2)‖ := fun c hc m ↦ by
    rw [show (-m) * ((-m) - 1) / 2 = m * (m + 1) / 2 by congr 1; ring, mul_zpow, mul_assoc,
      norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h1 := (QCalculus.summable_norm_qThetaSeries hq
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : R⁻¹ ≠ 0)) hz)).comp_injective
      neg_injective
  have h2 := (QCalculus.summable_norm_qThetaSeries hq
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith : R ≠ 0)) hz)).comp_injective
      neg_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (h1.add h2)
  dsimp only [Function.comp_apply]
  rw [hterm R⁻¹ (by positivity) m, hterm R (by linarith) m, inv_zpow, zpow_neg R m, inv_inv,
    ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  cases m with
  | ofNat k =>
    simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast, zpow_natCast]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg (by linarith) k))
  | negSucc k =>
    rw [Int.negSucc_eq, show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, ← zpow_natCast R (k + 1),
      zpow_neg, inv_inv, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (inv_nonneg.mpr (zpow_nonneg (by linarith) ((k : ℤ) + 1)))

/-- Absolute summability of the multivariable `q`-series `fMulti x a q`. -/
lemma summable_fMulti_norm {N : ℕ} {x : Fin (N + 1) → ℂ} {a q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1) (hxj : ∀ j : Fin N, x (Fin.succ j) ≠ 0) :
    Summable fun n : Fin N → ℤ ↦
      ‖(TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum n) q /
          TauCeti.qPochhammerInf (-x 0 * q ^ intSum n) q) *
        ∏ j : Fin N, x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ j))‖ := by
  obtain ⟨C, R, hC_pos, hR_ge, hbound⟩ := exists_bound_qPochhammerInf_ratio hq hq0 hx0 ‖a‖
  let g : Fin N → ℤ → ℝ := fun j m ↦ R ^ m.natAbs *
    ‖x (Fin.succ j) ^ (-m) * q ^ (m * (m + 1) / 2) / QCalculus.qThetaSeries q (x (Fin.succ j))‖
  have hg : ∀ j : Fin N, Summable (g j) := fun j ↦
    ((summable_norm_zpow_neg_mul_q_tri hq (hxj j) hR_ge).mul_right
      ‖(QCalculus.qThetaSeries q (x (Fin.succ j)))⁻¹‖).congr fun m ↦ by
        simp only [g, div_eq_mul_inv, norm_mul, mul_assoc]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_prod_fin_int_of_nonneg (fun _ _ ↦ by positivity) hg).mul_left C)
  rw [norm_mul, norm_prod]
  have hr_le : R ^ (intSum n).natAbs ≤ ∏ j : Fin N, R ^ (n j).natAbs :=
    (pow_le_pow_right₀ hR_ge (by rw [intSum_def]; exact Int.natAbs_sum_le Finset.univ n)).trans_eq
      (Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ (n j).natAbs) R).symm
  have h1 := hbound a le_rfl (intSum n)
  rw [show a * -x 0 = -a * x 0 by ring] at h1
  calc _ ≤ C * R ^ (intSum n).natAbs * ∏ j : Fin N, ‖x (Fin.succ j) ^ (-(n j)) *
          q ^ (n j * (n j + 1) / 2) / QCalculus.qThetaSeries q (x (Fin.succ j))‖ := by gcongr
    _ ≤ C * (∏ j : Fin N, R ^ (n j).natAbs) * ∏ j : Fin N, ‖x (Fin.succ j) ^ (-(n j)) *
          q ^ (n j * (n j + 1) / 2) / QCalculus.qThetaSeries q (x (Fin.succ j))‖ := by gcongr
    _ = C * ∏ j : Fin N, g j (n j) := by rw [mul_assoc, ← Finset.prod_mul_distrib]

/-- Summability of `fMulti x a q`. -/
lemma summable_fMulti {N : ℕ} {x : Fin (N + 1) → ℂ} {a q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1) (hxj : ∀ j : Fin N, x (Fin.succ j) ≠ 0) :
    Summable fun n : Fin N → ℤ ↦
      (TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum n) q /
          TauCeti.qPochhammerInf (-x 0 * q ^ intSum n) q) *
        ∏ j : Fin N, x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ j)) :=
  (summable_fMulti_norm hq hq0 hx0 hxj).of_norm

lemma neg_xCoord_zpow_neg (v : ℂ) (m : ℤ) :
    (-xCoord v) ^ (-m) = (-1 : ℂ) ^ m * cexp (-2 * π * I * (m : ℂ) * v) := by
  rw [neg_eq_neg_one_mul, mul_zpow, zpow_neg (-1 : ℂ) m, ← inv_zpow (-1 : ℂ) m,
    inv_neg, inv_one, xCoord_def, ← Complex.exp_int_mul]; congr 2; push_cast; ring

private lemma exists_bound_inv_one_sub_mul_zpow {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, ‖(1 - w * q ^ k)⁻¹‖ ≤ C := by
  by_cases hw0 : w = 0
  · exact ⟨1, one_pos, fun k ↦ by simp [hw0]⟩
  have ht1 : Tendsto (fun m : ℕ ↦ 1 - w * q ^ m) atTop (𝓝 (1 - w * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_of_tendsto
    ((by simpa using ht1 : Tendsto (fun m : ℕ ↦ 1 - w * q ^ m) atTop (𝓝 1)).inv₀
      one_ne_zero).norm
  have hnorm : Tendsto (fun m : ℕ ↦ ‖1 - w * q ^ (-(m : ℤ))‖) atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) (((tendsto_pow_atTop_atTop_of_one_lt
      ((one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq)).const_mul_atTop
        (norm_pos_iff.mpr hw0)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    rw [zpow_neg, zpow_natCast]
    have htri := norm_sub_norm_le (w * (q ^ m)⁻¹) (1 : ℂ)
    rw [norm_sub_rev, norm_one, norm_mul, norm_inv, norm_pow, ← inv_pow] at htri; linarith
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_bound_of_tendsto
    (hnorm.inv_tendsto_atTop.congr fun m ↦ (norm_inv _).symm :
      Tendsto (fun m : ℕ ↦ ‖(1 - w * q ^ (-(m : ℤ)))⁻¹‖) atTop (𝓝 0))
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | ofNat m => exact (hC₁ m).trans (le_max_left _ _)
  | negSucc m =>
    rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
    exact (hC₂ (m + 1)).trans (le_max_right _ _)

/-- Absolute summability of `multiMu u τ`. -/
lemma summable_multiMu {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    Summable fun n : Fin N → ℤ ↦
      (cexp (π * I * u 0) / (1 - xCoord (u 0) * qParam τ ^ intSum n)) *
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
  obtain ⟨C, _, hC⟩ :=
    exists_bound_inv_one_sub_mul_zpow (w := xCoord (u 0)) (norm_qParam_lt_one τ) (qParam_ne_zero τ)
  let g : Fin N → ℤ → ℝ := fun j m ↦
    ‖(-1 : ℂ) ^ m * cexp (-2 * π * I * (m : ℂ) * u (Fin.succ j)) *
      qParam τ ^ (m * (m + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))‖
  have hg : ∀ j : Fin N, Summable (g j) := fun j ↦ by
    have hsub : Summable fun m : ℤ ↦ ‖(-xCoord (u (Fin.succ j))) ^ (-m) *
        qParam τ ^ (m * (m + 1) / 2)‖ := by
      simpa using summable_norm_zpow_neg_mul_q_tri (norm_qParam_lt_one τ)
        (neg_ne_zero.mpr (xCoord_ne_zero (u (Fin.succ j)))) le_rfl
    exact (hsub.div_const ‖τ.jacobiOddTheta (u (Fin.succ j))‖).congr fun m ↦ by
      simp only [g, norm_div, neg_xCoord_zpow_neg]
  refine Summable.of_norm_bounded ((summable_prod_fin_int_of_nonneg (fun _ _ ↦ norm_nonneg _)
    hg).mul_left (‖cexp (π * I * u 0)‖ * C)) fun n ↦ ?_
  rw [norm_mul, norm_div, norm_prod, div_eq_mul_inv,
    ← norm_inv (1 - xCoord (u 0) * qParam τ ^ intSum n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC (intSum n)) (norm_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma multiGenMu_term_eq {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ)
    (n : Fin N → ℤ) :
    cexp (π * I * (α - 1) * sumVec u) *
      ((TauCeti.qPochhammerInf (xCoord (u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n) (qParam τ) /
          (cexp (-π * I * u 0) *
            TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) *
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))) =
      (I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)) *
        ((TauCeti.qPochhammerInf (-cexp (2 * π * I * α * (τ : ℂ)) * (-xCoord (u 0)) *
            qParam τ ^ intSum n) (qParam τ) /
          TauCeti.qPochhammerInf (-(-xCoord (u 0)) * qParam τ ^ intSum n) (qParam τ)) *
          ∏ j : Fin N, (-xCoord (u (Fin.succ j))) ^ (-(n j)) * qParam τ ^ (n j * (n j + 1) / 2) /
            QCalculus.qThetaSeries (qParam τ) (-xCoord (u (Fin.succ j)))) := by
  have hnum : -cexp (2 * π * I * α * (τ : ℂ)) * (-xCoord (u 0)) =
      xCoord (u 0 + α * (τ : ℂ)) := by
    rw [neg_mul, mul_neg, neg_neg, xCoord_def, xCoord_def, ← Complex.exp_add]; congr 1; ring
  have hpref : I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) =
      cexp (π * I * (α - 1) * sumVec u) * (cexp (-π * I * u 0))⁻¹ *
        ∏ j : Fin N, (I * cexp (π * I * u (Fin.succ j) - π * I * (τ : ℂ) / 4)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.exp_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← Complex.exp_neg, mul_assoc (I ^ N), ← Complex.exp_add,
      show cexp (π * I * (α - 1) * sumVec u) * cexp (-(-π * I * u 0)) *
          (I ^ N * cexp (π * I * ∑ j : Fin N, u (Fin.succ j) - (N : ℂ) * (π * I * (τ : ℂ) / 4))) =
        I ^ N * (cexp (π * I * (α - 1) * sumVec u) * cexp (-(-π * I * u 0)) *
          cexp (π * I * ∑ j : Fin N, u (Fin.succ j) - (N : ℂ) * (π * I * (τ : ℂ) / 4))) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; rw [sumVec_def, Fin.sum_univ_succ]; ring
  have hprod : (∏ j : Fin N, (I * cexp (π * I * u (Fin.succ j) - π * I * (τ : ℂ) / 4))) *
      (∏ j : Fin N, (-xCoord (u (Fin.succ j))) ^ (-(n j)) * qParam τ ^ (n j * (n j + 1) / 2) /
        QCalculus.qThetaSeries (qParam τ) (-xCoord (u (Fin.succ j)))) =
      ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
        qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_xCoord_zpow_neg, qThetaSeries_neg_xCoord, ← mul_div_assoc,
      mul_div_mul_left _ _ (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))]
  rw [hnum, neg_neg, hpref, ← hprod]
  have hscalar :
      cexp (π * I * (α - 1) * sumVec u) *
        (TauCeti.qPochhammerInf (xCoord (u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n) (qParam τ) /
          (cexp (-π * I * u 0) *
            TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) =
      cexp (π * I * (α - 1) * sumVec u) * (cexp (-π * I * u 0))⁻¹ *
        (TauCeti.qPochhammerInf (xCoord (u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n) (qParam τ) /
          TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ)) := by
    field_simp [Complex.exp_ne_zero]
  rw [← mul_assoc (cexp (π * I * (α - 1) * sumVec u)), hscalar]; ring


/-- Absolute summability of `multiGenMu u α τ` for `u 0 ∉ τ.periodPair.lattice`. -/
lemma summable_multiGenMu {N : ℕ} {u : Fin (N + 1) → ℂ} (α : ℂ) {τ : ℍ}
    (hu0 : u 0 ∉ τ.periodPair.lattice) :
    Summable fun n : Fin N → ℤ ↦
      (TauCeti.qPochhammerInf (xCoord (u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n) (qParam τ) /
        (cexp (-π * I * u 0) *
          TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) *
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
  have hf := (summable_fMulti (N := N) (x := fun j ↦ -xCoord (u j))
    (a := cexp (2 * π * I * α * (τ : ℂ))) (q := qParam τ)
    (norm_qParam_lt_one τ) (qParam_ne_zero τ)
    (fun k ↦ by simpa using xCoord_mul_qParam_zpow_ne_one hu0 k)
    (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _))).mul_left
      (I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4))
  refine ((hf.congr fun n ↦ (multiGenMu_term_eq u α τ n).symm).mul_left
    (cexp (π * I * (α - 1) * sumVec u))⁻¹).congr fun n ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- Absolute summability of `genMu u v α τ` for `u - α * (τ : ℂ) ∉ τ.periodPair.lattice`. -/
lemma summable_genMu {u v α : ℂ} {τ : ℍ} (hu : u - α * (τ : ℂ) ∉ τ.periodPair.lattice) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * cexp (2 * π * I * ((n : ℂ) + 1 / 2) * v) *
        qParam τ ^ (n * (n + 1) / 2) *
        (TauCeti.qPochhammerInf (xCoord u * qParam τ ^ (n + 1)) (qParam τ) /
          TauCeti.qPochhammerInf (xCoord (u - α * (τ : ℂ)) * qParam τ ^ (n + 1)) (qParam τ)) := by
  obtain ⟨C, R, hC_pos, hR_ge, hbound⟩ := exists_bound_qPochhammerInf_ratio
    (norm_qParam_lt_one τ) (qParam_ne_zero τ) (xCoord_mul_qParam_zpow_ne_one hu)
    ‖cexp (2 * π * I * α * (τ : ℂ))‖
  have hq := summable_norm_zpow_neg_mul_q_tri (norm_qParam_lt_one τ)
    (Complex.exp_ne_zero (-2 * π * I * v)) hR_ge
  refine Summable.of_norm_bounded (hq.mul_left (C * R * ‖cexp (π * I * v)‖)) fun n ↦ ?_
  have h1 := hbound (cexp (2 * π * I * α * (τ : ℂ))) le_rfl (n + 1)
  rw [show cexp (2 * π * I * α * (τ : ℂ)) * xCoord (u - α * (τ : ℂ)) = xCoord u by
    rw [xCoord_def, xCoord_def, ← Complex.exp_add]; congr 1; ring] at h1
  have hRnat : R ^ (n + 1).natAbs ≤ R * R ^ n.natAbs :=
    (pow_le_pow_right₀ hR_ge (by omega : (n + 1).natAbs ≤ n.natAbs + 1)).trans_eq (pow_succ' R _)
  have hexp : cexp (2 * π * I * ((n : ℂ) + 1 / 2) * v) =
      cexp (π * I * v) * (cexp (-2 * π * I * v)) ^ (-n) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [norm_mul, norm_mul, norm_mul, hexp, norm_mul, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, one_mul]
  have hbnd := h1.trans (mul_le_mul_of_nonneg_left hRnat hC_pos.le)
  calc _ ≤ ‖cexp (π * I * v)‖ * ‖(cexp (-2 * π * I * v)) ^ (-n)‖ *
          ‖qParam τ ^ (n * (n + 1) / 2)‖ * (C * (R * R ^ n.natAbs)) := by gcongr
    _ = C * R * ‖cexp (π * I * v)‖ *
          (R ^ n.natAbs * ‖(cexp (-2 * π * I * v)) ^ (-n) * qParam τ ^ (n * (n + 1) / 2)‖) := by
        rw [norm_mul]; ring

/-! ### Section 2: Specializations at $\alpha = 1$ and $N = 1$ -/

/-- Specialization at $\alpha = 1$: $\hat{\mu}_N(u_0, \dots, u_N; 1; \tau) =
\mu_N(u_0, \dots, u_N; \tau)$. -/
theorem multiGenMu_one {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice) :
    multiGenMu u 1 τ = multiMu u τ := by
  rw [multiGenMu_def, multiMu_def, sub_self, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  refine tsum_congr fun n ↦ ?_; congr 1
  rw [one_mul, xCoord_add_tau, show xCoord (u 0) * qParam τ * qParam τ ^ intSum n =
    xCoord (u 0) * qParam τ ^ intSum n * qParam τ by ring]
  have hinf_ne : TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n * qParam τ)
      (qParam τ) ≠ 0 := by
    rw [mul_assoc, ← zpow_add_one₀ (qParam_ne_zero τ)]
    exact qPochhammerInf_xCoord_mul_qParam_ne_zero hu0 (intSum n + 1)
  have h1sub_ne : 1 - xCoord (u 0) * qParam τ ^ intSum n ≠ 0 :=
    sub_ne_zero.mpr (xCoord_mul_qParam_zpow_ne_one hu0 (intSum n)).symm
  have hden := TauCeti.qPochhammerInf_eq_mul_shift (norm_qParam_lt_one τ)
    (xCoord (u 0) * qParam τ ^ intSum n)
  rw [hden]
  field_simp [hinf_ne, h1sub_ne, Complex.exp_ne_zero]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Shift identity $\vartheta(\tau - v; \tau) = e^{-\pi i \tau + 2\pi i v} \vartheta(v; \tau)$. -/
lemma jacobiOddTheta_tau_sub (τ : ℍ) (v : ℂ) :
    τ.jacobiOddTheta ((τ : ℂ) - v) =
      cexp (-π * I * (τ : ℂ) + 2 * π * I * v) * τ.jacobiOddTheta v := by
  have h := UpperHalfPlane.jacobiOddTheta_add_tau τ (-v)
  rw [show -v + (τ : ℂ) = (τ : ℂ) - v by ring, UpperHalfPlane.jacobiOddTheta_neg] at h
  rw [h, neg_mul, mul_neg, neg_neg]; congr 2; ring

/-- Specialization to one variable (with corrected second argument $\tau - v$ and right-hand
side $\mu(u_0, v; \alpha; \tau)$). -/
theorem multiGenMu_fin_one (u₀ v α : ℂ) (τ : ℍ) :
    -cexp (π * I * α * (α - 1) * (τ : ℂ)) *
        multiGenMu ![u₀ - α * (τ : ℂ), (τ : ℂ) - v] α τ =
      genMu u₀ v α τ := by
  rw [multiGenMu_def, genMu_def, ← mul_assoc (-cexp _), ← tsum_mul_left, ← tsum_mul_left]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.addRight (1 : ℤ)).trans (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.tsum_eq]; refine tsum_congr fun n ↦ ?_
  have hn0 : e n 0 = n + 1 := rfl
  have hint : intSum (e n) = n + 1 := by rw [intSum_def, Fin.sum_univ_one, hn0]
  have hsumVec : sumVec ![u₀ - α * (τ : ℂ), (τ : ℂ) - v] = u₀ - v - (α - 1) * (τ : ℂ) := by
    rw [sumVec_def, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [Fin.prod_univ_one, hn0, hint]
  simp only [Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
  rw [jacobiOddTheta_tau_sub, show u₀ - α * (τ : ℂ) + α * (τ : ℂ) = u₀ by ring,
    show (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) by rw [zpow_add₀ (by norm_num), zpow_one]; ring]
  have hq_exp : cexp (-2 * π * I * ((n + 1 : ℤ) : ℂ) * ((τ : ℂ) - v)) *
      qParam τ ^ ((n + 1) * (n + 1 + 1) / 2) =
      cexp (2 * π * I * ((n : ℂ) + 1) * v) * qParam τ ^ (n * (n + 1) / 2) := by
    have hqpow : qParam τ ^ ((n + 1) * (n + 1 + 1) / 2) =
        qParam τ ^ (n + 1) * qParam τ ^ (n * (n + 1) / 2) := by
      rw [← zpow_add₀ (qParam_ne_zero τ)]; congr 1
      have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [this, Int.add_mul_ediv_left _ _ (by norm_num)]; ring
    have hqp : qParam τ ^ (n + 1) = cexp (2 * π * I * ((n + 1 : ℤ) : ℂ) * (τ : ℂ)) := by
      rw [qParam_def, ← Complex.exp_int_mul]; congr 1; ring
    rw [hqpow, ← mul_assoc, hqp, ← Complex.exp_add]; congr 2; push_cast; ring
  have hcexp : cexp (π * I * α * (α - 1) * (τ : ℂ)) *
      cexp (π * I * (α - 1) * sumVec ![u₀ - α * (τ : ℂ), (τ : ℂ) - v]) /
      cexp (-π * I * (u₀ - α * (τ : ℂ))) / cexp (-π * I * (τ : ℂ) + 2 * π * I * v) *
      cexp (2 * π * I * ((n : ℂ) + 1) * v) =
      cexp (π * I * α * (u₀ - v)) * cexp (2 * π * I * ((n : ℂ) + 1 / 2) * v) := by
    rw [hsumVec, div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_neg,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hlhs : -cexp (π * I * α * (α - 1) * (τ : ℂ)) *
      cexp (π * I * (α - 1) * sumVec ![u₀ - α * (τ : ℂ), (τ : ℂ) - v]) *
      (TauCeti.qPochhammerInf (xCoord u₀ * qParam τ ^ (n + 1)) (qParam τ) /
          (cexp (-π * I * (u₀ - α * (τ : ℂ))) *
            TauCeti.qPochhammerInf (xCoord (u₀ - α * (τ : ℂ)) * qParam τ ^ (n + 1)) (qParam τ)) *
        (-((-1 : ℂ) ^ n) * cexp (-2 * π * I * ((n + 1 : ℤ) : ℂ) * ((τ : ℂ) - v)) *
            qParam τ ^ ((n + 1) * (n + 1 + 1) / 2) /
          (cexp (-π * I * (τ : ℂ) + 2 * π * I * v) * τ.jacobiOddTheta v))) =
      (cexp (π * I * α * (α - 1) * (τ : ℂ)) *
          cexp (π * I * (α - 1) * sumVec ![u₀ - α * (τ : ℂ), (τ : ℂ) - v]) /
          cexp (-π * I * (u₀ - α * (τ : ℂ))) / cexp (-π * I * (τ : ℂ) + 2 * π * I * v)) *
        (cexp (-2 * π * I * ((n + 1 : ℤ) : ℂ) * ((τ : ℂ) - v)) *
          qParam τ ^ ((n + 1) * (n + 1 + 1) / 2)) *
        ((-1 : ℂ) ^ n *
          (TauCeti.qPochhammerInf (xCoord u₀ * qParam τ ^ (n + 1)) (qParam τ) /
            TauCeti.qPochhammerInf (xCoord (u₀ - α * (τ : ℂ)) * qParam τ ^ (n + 1)) (qParam τ)) /
          τ.jacobiOddTheta v) := by
    by_cases hθ : τ.jacobiOddTheta v = 0
    · simp [hθ]
    · field_simp [Complex.exp_ne_zero, hθ]
  rw [hlhs, hq_exp]
  calc _ = (cexp (π * I * α * (α - 1) * (τ : ℂ)) *
        cexp (π * I * (α - 1) * sumVec ![u₀ - α * (τ : ℂ), (τ : ℂ) - v]) /
        cexp (-π * I * (u₀ - α * (τ : ℂ))) / cexp (-π * I * (τ : ℂ) + 2 * π * I * v) *
        cexp (2 * π * I * ((n : ℂ) + 1) * v)) *
      (qParam τ ^ (n * (n + 1) / 2) * (-1 : ℂ) ^ n *
        (TauCeti.qPochhammerInf (xCoord u₀ * qParam τ ^ (n + 1)) (qParam τ) /
          TauCeti.qPochhammerInf (xCoord (u₀ - α * (τ : ℂ)) * qParam τ ^ (n + 1)) (qParam τ)) /
        τ.jacobiOddTheta v) := by ring
    _ = _ := by rw [hcexp]; ring

/-! ### Section 3: Higher-Order $q$-Kummer Equations and Solutions -/

private lemma nat_tri_eq (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have h2 : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with | zero => simp | succ m => simp; ring
  rw [h2, Nat.add_mul_div_left _ _ (by norm_num)]

/-- The formal $q$-shift algebra endomorphism $T_q(g)(X) = g(qX)$ on `PowerSeries ℂ`. -/
noncomputable def qShiftSeries (q : ℂ) : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ :=
  { PowerSeries.rescale q with
    commutes' := fun c ↦ by
      ext n
      rw [RingHom.toFun_eq_coe, PowerSeries.algebraMap_eq, PowerSeries.coeff_rescale,
        PowerSeries.coeff_C]
      cases n <;> simp }

@[simp]
lemma coeff_qShiftSeries (q : ℂ) (g : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (qShiftSeries q g) = PowerSeries.coeff n g * q ^ n := by
  dsimp [qShiftSeries]; rw [PowerSeries.coeff_rescale, mul_comm]

@[simp]
lemma coeff_iterate_qShiftSeries (q : ℂ) (m : ℕ) (g : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n ((qShiftSeries q)^[m] g) = PowerSeries.coeff n g * q ^ (m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_qShiftSeries, ih, mul_assoc, ← pow_add, Nat.succ_mul]

/-- The product linear operator $\prod_{i=0}^{k-1} (1 - c_i T_q)$ on `PowerSeries ℂ`. -/
noncomputable def qProdSeriesOp (q : ℂ) :
    {k : ℕ} → (Fin k → ℂ) → PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ
  | 0, _ => LinearMap.id
  | _ + 1, c =>
    (LinearMap.id - c 0 • (qShiftSeries q).toLinearMap).comp (qProdSeriesOp q (Fin.tail c))

@[simp]
lemma coeff_qProdSeriesOp (q : ℂ) {k : ℕ} (c : Fin k → ℂ) (g : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (qProdSeriesOp q c g) =
      (∏ i : Fin k, (1 - c i * q ^ n)) * PowerSeries.coeff n g := by
  induction k with
  | zero => simp [qProdSeriesOp]
  | succ k ih =>
    rw [qProdSeriesOp, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_sub, map_smul, coeff_qShiftSeries,
      smul_eq_mul, ih (Fin.tail c), Fin.prod_univ_succ]
    simp only [Fin.tail]; ring

/-- Conjugated formal $q$-difference operator with characteristic multiplier `c`:
$c^{-(N - M)} T_x^{N - M} \prod_{s=0}^M (1 - (b_s / c) T_x) -
X \prod_{r=0}^N (1 - (a_r / c) T_x)$. -/
noncomputable def qDiffSeriesOp (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q c : ℂ) (g : PowerSeries ℂ) : PowerSeries ℂ :=
  c⁻¹ ^ (N - M) • (qShiftSeries q)^[N - M] (qProdSeriesOp q (fun s ↦ b s * c⁻¹) g) -
    PowerSeries.X * qProdSeriesOp q (fun r ↦ a r * c⁻¹) g

lemma qDiffSeriesOp_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q c : ℂ) (g : PowerSeries ℂ) :
    qDiffSeriesOp N M a b q c g =
      c⁻¹ ^ (N - M) • (qShiftSeries q)^[N - M] (qProdSeriesOp q (fun s ↦ b s * c⁻¹) g) -
        PowerSeries.X * qProdSeriesOp q (fun r ↦ a r * c⁻¹) g := by
  rw [qDiffSeriesOp]

/-- Formal hypergeometric power series solution $\tilde{f}_k$ of the higher-order $q$-Kummer
equation. -/
noncomputable def tildeFKSeries (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦
    QCalculus.basicHypergeomTerm (fun r : Fin (N + 1) ↦ a r / b k)
      (fun s : Fin M ↦ b (k.succAbove s) * q / b k) q ((-b k / q) ^ (N - M)) n

lemma coeff_tildeFKSeries (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) (n : ℕ) :
    PowerSeries.coeff n (tildeFKSeries N M a b q k) =
      QCalculus.basicHypergeomTerm (fun r : Fin (N + 1) ↦ a r / b k)
        (fun s : Fin M ↦ b (k.succAbove s) * q / b k) q ((-b k / q) ^ (N - M)) n := by
  rw [tildeFKSeries, PowerSeries.coeff_mk]

/-- Characteristic conjugation identity for $q$-theta quotients:
$\theta_q(b q x) / \theta_q(q x) = b^{-1} (\theta_q(b x) / \theta_q(x))$. -/
lemma qThetaSeries_div_mul_q {q b x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) :
    QCalculus.qThetaSeries q (b * (q * x)) / QCalculus.qThetaSeries q (q * x) =
      b⁻¹ * (QCalculus.qThetaSeries q (b * x) / QCalculus.qThetaSeries q x) := by
  have h1 := QCalculus.qThetaSeries_mul_q hq hq0 (mul_ne_zero hb hx)
  have h2 := QCalculus.qThetaSeries_mul_q hq hq0 hx
  rw [show b * (q * x) = (b * x) * q by ring, show q * x = x * q by ring,
    show QCalculus.qThetaSeries q (b * x * q) = (b * x)⁻¹ * QCalculus.qThetaSeries q (b * x) by
      rw [h1, inv_mul_cancel_left₀ (mul_ne_zero hb hx)],
    show QCalculus.qThetaSeries q (x * q) = x⁻¹ * QCalculus.qThetaSeries q x by
      rw [h2, inv_mul_cancel_left₀ hx]]
  by_cases hθ : QCalculus.qThetaSeries q x = 0
  · simp [hθ]
  · field_simp [hb, hx, hθ]

/-- Formal $q$-Kummer series solution property: for $M < N$, $b_k \ne 0$, $q \ne 0$, and
non-vanishing Pochhammer denominators, the $b_k^{-1}$-conjugated $q$-difference operator
annihilates `tildeFKSeries`. -/
theorem qDiffSeriesOp_tildeFKSeries_eq_zero {N M : ℕ} (hMN : M < N) (a : Fin (N + 1) → ℂ)
    {b : Fin (M + 1) → ℂ} {q : ℂ} (hq0 : q ≠ 0) (k : Fin (M + 1)) (hbk : b k ≠ 0)
    (hb_ne : ∀ s : Fin M, ∀ n : ℕ, (b (k.succAbove s) * q / b k) * q ^ n ≠ 1)
    (hq_ne : ∀ n : ℕ, q * q ^ n ≠ 1) :
    qDiffSeriesOp N M a b q (b k) (tildeFKSeries N M a b q k) = 0 := by
  have hden_ne : ∀ n : ℕ, (∏ s : Fin (M + 1), TauCeti.qPochhammer (b s * q / b k) q n) ≠ 0 :=
    fun n ↦ by
      rw [Fin.prod_univ_succAbove _ k, show b k * q / b k = q by field_simp [hbk]]
      exact mul_ne_zero (TauCeti.qPochhammer_ne_zero_iff.mpr fun r _ ↦ hq_ne r)
        (Finset.prod_ne_zero_iff.mpr fun s _ ↦
          TauCeti.qPochhammer_ne_zero_iff.mpr fun r _ ↦ hb_ne s r)
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (tildeFKSeries N M a b q k) =
      ((∏ r : Fin (N + 1), TauCeti.qPochhammer (a r / b k) q n) /
        (∏ s : Fin (M + 1), TauCeti.qPochhammer (b s * q / b k) q n)) *
        b k ^ ((N - M) * n) * q ^ (-(((N - M) * (n * (n + 1) / 2) : ℕ) : ℤ)) := by
    intro n; rw [coeff_tildeFKSeries, QCalculus.basicHypergeomTerm_def]
    have hprod_den : TauCeti.qPochhammer q q n *
        ∏ s : Fin M, TauCeti.qPochhammer (b (k.succAbove s) * q / b k) q n =
        ∏ s : Fin (M + 1), TauCeti.qPochhammer (b s * q / b k) q n := by
      rw [Fin.prod_univ_succAbove _ k, show b k * q / b k = q by field_simp [hbk]]
    have hn2 : (n.choose 2 : ℤ) + (n : ℤ) = (n * (n + 1) / 2 : ℤ) := by
      rw [Nat.choose_two_right]; exact_mod_cast (nat_tri_eq n).symm
    have hbase : ((-1 : ℂ) ^ n * q ^ n.choose 2)⁻¹ * (-b k / q) ^ n =
        b k ^ n * q ^ (-(n * (n + 1) / 2 : ℤ)) := by
      rw [mul_inv, neg_div, neg_eq_neg_one_mul (b k / q), mul_pow, div_pow, ← zpow_natCast q,
        ← zpow_natCast q, show ((-1 : ℂ) ^ n)⁻¹ * (q ^ (n.choose 2 : ℤ))⁻¹ *
          ((-1 : ℂ) ^ n * (b k ^ n / q ^ (n : ℤ))) = (((-1 : ℂ) ^ n)⁻¹ * (-1 : ℂ) ^ n) *
          b k ^ n * ((q ^ (n.choose 2 : ℤ))⁻¹ * (q ^ (n : ℤ))⁻¹) by ring,
        inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul, ← zpow_neg, ← zpow_neg,
        ← zpow_add₀ hq0, ← neg_add, hn2]
    have hzpow : ((-1 : ℂ) ^ n * q ^ n.choose 2) ^ ((1 : ℤ) + (M : ℕ) - ((N + 1 : ℕ) : ℤ)) *
        ((-b k / q) ^ (N - M)) ^ n =
        b k ^ ((N - M) * n) * q ^ (-(((N - M) * (n * (n + 1) / 2) : ℕ) : ℤ)) := by
      rw [show ((1 : ℤ) + (M : ℕ) - ((N + 1 : ℕ) : ℤ)) = -((N - M : ℕ) : ℤ) by omega,
        ← zpow_natCast ((-b k / q) ^ (N - M)) n, ← zpow_natCast (-b k / q) (N - M),
        ← zpow_mul, mul_comm ((N - M : ℕ) : ℤ), zpow_mul, zpow_neg, ← inv_zpow, ← mul_zpow,
        zpow_natCast (-b k / q) n, hbase, mul_zpow, zpow_natCast, ← pow_mul, ← zpow_mul]
      congr 2 <;> [ring; (push_cast; ring)]
    rw [hprod_den, mul_assoc, hzpow]; ring
  ext n
  rw [qDiffSeriesOp_def, map_zero, map_sub, PowerSeries.coeff_smul, coeff_iterate_qShiftSeries,
    coeff_qProdSeriesOp, smul_eq_mul]
  cases n with
  | zero =>
    simp only [mul_zero, pow_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hbk])]; simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_qProdSeriesOp, hcoeff (n + 1), hcoeff n]
    have hprod_num : ∏ r : Fin (N + 1), TauCeti.qPochhammer (a r / b k) q (n + 1) =
        (∏ r : Fin (N + 1), (1 - (a r * (b k)⁻¹) * q ^ n)) *
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (a r / b k) q n := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by
        rw [TauCeti.qPochhammer_succ, div_eq_mul_inv, mul_comm]
    have hprod_den : ∏ s : Fin (M + 1), TauCeti.qPochhammer (b s * q / b k) q (n + 1) =
        (∏ s : Fin (M + 1), (1 - (b s * (b k)⁻¹) * q ^ (n + 1))) *
          ∏ s : Fin (M + 1), TauCeti.qPochhammer (b s * q / b k) q n := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ by
        rw [TauCeti.qPochhammer_succ, show b s * q / b k * q ^ n = (b s * (b k)⁻¹) * q ^ (n + 1)
          by rw [pow_succ']; ring, mul_comm]
    have hden_n1 : (∏ s : Fin (M + 1), (1 - (b s * (b k)⁻¹) * q ^ (n + 1))) ≠ 0 := fun h0 ↦ by
      have hmem := hden_ne (n + 1); rw [hprod_den, h0, zero_mul] at hmem; exact hmem rfl
    have hq_exp : q ^ ((N - M) * (n + 1)) *
        q ^ (-(((N - M) * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℤ)) =
        q ^ (-(((N - M) * (n * (n + 1) / 2) : ℕ) : ℤ)) := by
      rw [← zpow_natCast q ((N - M) * (n + 1)), ← zpow_add₀ hq0]; congr 1
      have hdivZ : (((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) =
          (n * (n + 1) / 2 : ℕ) + (n + 1 : ℕ) := by
        have := nat_tri_eq (n + 1)
        simp only [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] at this; exact_mod_cast this
      simp_rw [Nat.cast_mul]; rw [hdivZ]; push_cast; ring
    have hb_exp : (b k)⁻¹ ^ (N - M) * b k ^ ((N - M) * (n + 1)) = b k ^ ((N - M) * n) := by
      rw [Nat.mul_succ, pow_add, mul_left_comm ((b k)⁻¹ ^ (N - M)), ← mul_pow,
        inv_mul_cancel₀ hbk, one_pow, mul_one]
    rw [hprod_num, hprod_den]
    set P₁ := ∏ s : Fin (M + 1), (1 - b s * (b k)⁻¹ * q ^ (n + 1))
    set P₂ := ∏ r : Fin (N + 1), (1 - a r * (b k)⁻¹ * q ^ n)
    set N₀ := ∏ r : Fin (N + 1), TauCeti.qPochhammer (a r / b k) q n
    set D₀ := ∏ s : Fin (M + 1), TauCeti.qPochhammer (b s * q / b k) q n
    have hkill : (b k)⁻¹ ^ (N - M) * (P₁ * (P₂ * N₀ / (P₁ * D₀) * b k ^ ((N - M) * (n + 1)) *
            q ^ (-(((N - M) * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℤ))) *
            q ^ ((N - M) * (n + 1))) =
          P₂ * (N₀ / D₀ * ((b k)⁻¹ ^ (N - M) * b k ^ ((N - M) * (n + 1))) *
            (q ^ ((N - M) * (n + 1)) *
              q ^ (-(((N - M) * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℤ)))) := by
      field_simp [hden_n1, hden_ne n]
    rw [hkill, hb_exp, hq_exp, sub_self]

/-- Analytic product operator $\prod_{i=0}^{k-1} (1 - c_i T_x)$ on functions `ℂ → ℂ`. -/
noncomputable def qProdOp (q : ℂ) : {k : ℕ} → (Fin k → ℂ) → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, f => f
  | _ + 1, c, f => fun x ↦
      qProdOp q (Fin.tail c) f x - c 0 * qProdOp q (Fin.tail c) f (q * x)

/-- Higher-order $q$-difference operator
$[T_x^{N-M} \prod_{s=0}^M (1 - b_s T_x) - x \prod_{r=0}^N (1 - a_r T_x)] f(x)$. -/
noncomputable def qDiffFunOp (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  qProdOp q b f (q ^ (N - M) * x) - x * qProdOp q a f x

lemma qDiffFunOp_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    qDiffFunOp N M a b q f x =
      qProdOp q b f (q ^ (N - M) * x) - x * qProdOp q a f x := by
  rw [qDiffFunOp]

/-- Convergent solution around $x = \infty$:
$\frac{\theta_q(a_j x)}{\theta_q(x)} {}_{N+1}\phi_N(\{a_j/b_s\}, 0\dots 0; \{a_j q/a_r\}^j; q,
(-1)^{N-M} \frac{b_0\cdots b_M}{a_0\cdots a_N} \frac{q^{N+1}}{x})$. -/
noncomputable def convSolFun (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (j : Fin (N + 1)) (x : ℂ) : ℂ :=
  (QCalculus.qThetaSeries q (a j * x) / QCalculus.qThetaSeries q x) *
    QCalculus.basicHypergeom
      (fun r : Fin (N + 1) ↦ if h : r.1 ≤ M then a j / b ⟨r.1, by omega⟩ else 0)
      (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
      ((-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) / (∏ r : Fin (N + 1), a r) *
        q ^ (N + 1) / x)

lemma convSolFun_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (j : Fin (N + 1)) (x : ℂ) :
    convSolFun N M a b q j x =
      (QCalculus.qThetaSeries q (a j * x) / QCalculus.qThetaSeries q x) *
        QCalculus.basicHypergeom
          (fun r : Fin (N + 1) ↦ if h : r.1 ≤ M then a j / b ⟨r.1, by omega⟩ else 0)
          (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
          ((-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) / (∏ r : Fin (N + 1), a r) *
            q ^ (N + 1) / x) := by
  rw [convSolFun]

/-- Summability of the ${}_{N+1}\phi_N$ series defining `convSolFun`. -/
lemma summable_convSolFun {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    {q : ℂ} (hq : ‖q‖ < 1) (j : Fin (N + 1)) {x : ℂ}
    (hconv : ‖(-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) / (∏ r : Fin (N + 1), a r) *
      q ^ (N + 1) / x‖ < 1)
    (ha_ne : ∀ r : Fin N, ∀ m : ℕ, (a j * q / a (j.succAbove r)) * q ^ m ≠ 1) :
    Summable (QCalculus.basicHypergeomTerm
      (fun r : Fin (N + 1) ↦ if h : r.1 ≤ M then a j / b ⟨r.1, by omega⟩ else 0)
      (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
      ((-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) / (∏ r : Fin (N + 1), a r) *
        q ^ (N + 1) / x)) :=
  QCalculus.summable_basicHypergeomTerm_of_eq_succ rfl _ hq hconv ha_ne

private lemma qProdOp_theta_mul {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {α : ℂ} (hα : α ≠ 0)
    (H : ℂ → ℂ) {k : ℕ} (c : Fin k → ℂ) {x : ℂ} (hx : x ≠ 0) :
    qProdOp q c (fun t ↦ (QCalculus.qThetaSeries q (α * t) / QCalculus.qThetaSeries q t) * H t) x =
      (QCalculus.qThetaSeries q (α * x) / QCalculus.qThetaSeries q x) *
        qProdOp q (fun i ↦ c i * α⁻¹) H x := by
  induction k generalizing x with
  | zero => simp [qProdOp]
  | succ k ih =>
    rw [qProdOp, qProdOp]; dsimp only
    rw [ih (Fin.tail c) hx, ih (Fin.tail c) (mul_ne_zero hq0 hx),
      qThetaSeries_div_mul_q hq hq0 hα hx]
    have htail : (fun i : Fin k ↦ Fin.tail c i * α⁻¹) = Fin.tail (fun i ↦ c i * α⁻¹) := rfl
    rw [htail]; ring

private lemma qProdOp_tsum_zpow_neg_aux {q : ℂ} (hq0 : q ≠ 0) (u : ℕ → ℂ) :
    ∀ {k : ℕ} (c : Fin k → ℂ) {x : ℂ}, x ≠ 0 →
      (∀ m : ℕ, m ≤ k → Summable fun n : ℕ ↦ u n * (q ^ m * x) ^ (-(n : ℤ))) →
      Summable (fun n : ℕ ↦ u n * (∏ i : Fin k, (1 - c i * q ^ (-(n : ℤ)))) * x ^ (-(n : ℤ))) ∧
      qProdOp q c (fun t ↦ ∑' n : ℕ, u n * t ^ (-(n : ℤ))) x =
        ∑' n : ℕ, u n * (∏ i : Fin k, (1 - c i * q ^ (-(n : ℤ)))) * x ^ (-(n : ℤ))
  | 0, _, x, _, hs => by simpa [qProdOp] using hs 0 (Nat.zero_le 0)
  | k + 1, c, x, hx, hs => by
    obtain ⟨hsum1, heq1⟩ := qProdOp_tsum_zpow_neg_aux hq0 u (Fin.tail c) hx fun m hm ↦
      hs m (Nat.le_succ_of_le hm)
    obtain ⟨hsum2, heq2⟩ := qProdOp_tsum_zpow_neg_aux hq0 u (Fin.tail c) (mul_ne_zero hq0 hx)
      fun m hm ↦ by simpa only [← mul_assoc, ← pow_succ] using hs (m + 1) (Nat.succ_le_succ hm)
    have hterm : (fun n : ℕ ↦ u n * (∏ i : Fin (k + 1), (1 - c i * q ^ (-(n : ℤ)))) *
        x ^ (-(n : ℤ))) = fun n ↦
          u n * (∏ i : Fin k, (1 - Fin.tail c i * q ^ (-(n : ℤ)))) * x ^ (-(n : ℤ)) -
            c 0 * (u n * (∏ i : Fin k, (1 - Fin.tail c i * q ^ (-(n : ℤ)))) *
              (q * x) ^ (-(n : ℤ))) := by
      ext n; rw [Fin.prod_univ_succ, mul_zpow]; simp only [Fin.tail]; ring
    refine ⟨hterm ▸ hsum1.sub (hsum2.mul_left (c 0)), ?_⟩
    rw [qProdOp]; dsimp only
    rw [heq1, heq2, ← tsum_mul_left, ← hsum1.tsum_sub (hsum2.mul_left (c 0)), hterm]

/-- Convergent solution property: for `M < N`, `‖q‖ < 1`, `q ≠ 0`, `x ≠ 0`, nonzero parameters,
non-vanishing theta and Pochhammer denominators, and `‖(∏ b) / ((∏ a) * x)‖ < 1`,
`convSolFun N M a b q j` solves the higher-order $q$-Kummer difference equation at `x`. -/
theorem qDiffFunOp_convSolFun_eq_zero {N M : ℕ} (hMN : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (j : Fin (N + 1)) (ha0 : ∀ r : Fin (N + 1), a r ≠ 0) (hb0 : ∀ s : Fin (M + 1), b s ≠ 0)
    (ha_ne : ∀ r : Fin N, ∀ m : ℕ, (a j * q / a (j.succAbove r)) * q ^ m ≠ 1)
    {x : ℂ} (hx : x ≠ 0) (hθx : QCalculus.qThetaSeries q x ≠ 0)
    (hconv : ‖(∏ s : Fin (M + 1), b s) / ((∏ r : Fin (N + 1), a r) * x)‖ < 1) :
    qDiffFunOp N M a b q (convSolFun N M a b q j) x = 0 := by
  let α : Fin (N + 1) → ℂ := fun r ↦ if h : r.1 ≤ M then a j / b ⟨r.1, by omega⟩ else 0
  let β : Fin N → ℂ := fun r ↦ a j * q / a (j.succAbove r)
  let C_val : ℂ := (-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) /
    (∏ r : Fin (N + 1), a r) * q ^ (N + 1)
  let u : ℕ → ℂ := fun n ↦ QCalculus.basicHypergeomTerm α β q C_val n
  let H : ℂ → ℂ := fun t ↦ ∑' n : ℕ, u n * t ^ (-(n : ℤ))
  have hterm_eq : ∀ t : ℂ, ∀ n : ℕ,
      QCalculus.basicHypergeomTerm α β q (C_val / t) n = u n * t ^ (-(n : ℤ)) := fun t n ↦ by
    change _ * _ * (C_val / t) ^ n = _ * _ * C_val ^ n * t ^ (-(n : ℤ))
    rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]; ring
  have hconv_fun : convSolFun N M a b q j =
      fun t ↦ (QCalculus.qThetaSeries q (a j * t) / QCalculus.qThetaSeries q t) * H t := by
    ext t; rw [convSolFun_def, QCalculus.basicHypergeom_def]; congr 1; exact tsum_congr (hterm_eq t)
  have hs_all : ∀ m : ℕ, m ≤ N + 1 → Summable fun n : ℕ ↦ u n * (q ^ m * x) ^ (-(n : ℤ)) := by
    intro m hm
    have hnorm : ‖C_val / (q ^ m * x)‖ < 1 := by
      have hdiv : C_val / (q ^ m * x) = (-1 : ℂ) ^ (N - M) * q ^ (N + 1 - m) *
          ((∏ s : Fin (M + 1), b s) / ((∏ r : Fin (N + 1), a r) * x)) := by
        simp only [C_val]
        rw [show q ^ (N + 1) = q ^ (N + 1 - m) * q ^ m by rw [← pow_add, Nat.sub_add_cancel hm]]
        field_simp [pow_ne_zero m hq0]
      rw [hdiv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hconv
    exact (QCalculus.summable_basicHypergeomTerm_of_eq_succ rfl α hq hnorm ha_ne).congr
      (hterm_eq (q ^ m * x))
  have hqx_ne : q ^ (N - M) * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) hx
  obtain ⟨_, hqprod_b⟩ := qProdOp_tsum_zpow_neg_aux hq0 u (fun s ↦ b s * (a j)⁻¹) hqx_ne
    fun m hm ↦ by simpa only [← mul_assoc, ← pow_add] using hs_all (m + (N - M)) (by omega)
  obtain ⟨hsum_a, hqprod_a⟩ := qProdOp_tsum_zpow_neg_aux hq0 u (fun r ↦ a r * (a j)⁻¹) hx
    fun m hm ↦ hs_all m (by omega)
  have hθ_ratio : QCalculus.qThetaSeries q (a j * (q ^ (N - M) * x)) /
      QCalculus.qThetaSeries q (q ^ (N - M) * x) =
      (a j) ^ (-((N - M : ℕ) : ℤ)) *
        (QCalculus.qThetaSeries q (a j * x) / QCalculus.qThetaSeries q x) := by
    have hnum := QCalculus.qThetaSeries_mul_zpow hq hq0 (mul_ne_zero (ha0 j) hx) ((N - M : ℕ) : ℤ)
    have hden := QCalculus.qThetaSeries_mul_zpow hq hq0 hx ((N - M : ℕ) : ℤ)
    rw [show a j * x * q ^ ((N - M : ℕ) : ℤ) = a j * (q ^ (N - M) * x) by
      rw [zpow_natCast]; ring] at hnum
    rw [show x * q ^ ((N - M : ℕ) : ℤ) = q ^ (N - M) * x by rw [zpow_natCast]; ring] at hden
    rw [hnum, hden, mul_zpow]; field_simp [zpow_ne_zero _ hx, zpow_ne_zero _ hq0, hθx]
  rw [qDiffFunOp_def, hconv_fun, qProdOp_theta_mul hq hq0 (ha0 j) H b hqx_ne,
    qProdOp_theta_mul hq hq0 (ha0 j) H a hx, hqprod_b, hqprod_a, hθ_ratio]
  have hterm0 : u 0 * (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((0 : ℕ) : ℤ)))) *
      x ^ (-((0 : ℕ) : ℤ)) = 0 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ha0 j]), mul_zero, zero_mul]
  rw [hsum_a.tsum_eq_zero_add, hterm0, zero_add]
  have hmatch : ∀ n : ℕ,
      (a j) ^ (-((N - M : ℕ) : ℤ)) *
        (u n * (∏ s : Fin (M + 1), (1 - b s * (a j)⁻¹ * q ^ (-(n : ℤ)))) *
          (q ^ (N - M) * x) ^ (-(n : ℤ))) =
      x * (u (n + 1) * (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((n + 1 : ℕ) : ℤ)))) *
        x ^ (-((n + 1 : ℕ) : ℤ))) := by
    intro n
    have hβ_ne : ∀ r : Fin N, 1 - β r * q ^ n ≠ 0 := fun r ↦ sub_ne_zero.mpr (ha_ne r n).symm
    have hq_ne1 : 1 - q * q ^ n ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
      have hn : ‖q * q ^ n‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
      rw [h.symm, norm_one] at hn; exact lt_irrefl _ hn)
    have hα_succ : ∏ r : Fin (N + 1), TauCeti.qPochhammer (α r) q (n + 1) =
        (∏ s : Fin (M + 1), (1 - (a j / b s) * q ^ n)) *
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (α r) q n := by
      let e1 : Fin (M + 1) ⊕ Fin (N - M) ≃ Fin (N + 1) :=
        finSumFinEquiv.trans (finCongr (by omega : M + 1 + (N - M) = N + 1))
      have hsplit : ∀ f : Fin (N + 1) → ℂ, ∏ r : Fin (N + 1), f r =
          (∏ s : Fin (M + 1), f ⟨s.1, by omega⟩) *
            ∏ r : Fin (N - M), f ⟨M + 1 + r.1, by omega⟩ := fun f ↦ by
        rw [← Fintype.prod_equiv e1 (fun y ↦ f (e1 y)) f (fun _ ↦ rfl), Fintype.prod_sum_type]
        congr 1
      rw [hsplit, hsplit (fun r ↦ TauCeti.qPochhammer (α r) q n)]
      have ht : ∀ m, ∏ r : Fin (N - M), TauCeti.qPochhammer (α ⟨M + 1 + r.1, by omega⟩) q m = 1 :=
        fun m ↦ Finset.prod_eq_one fun r _ ↦ by
          simp [α, show ¬(M + 1 + r.1 ≤ M) by omega, TauCeti.qPochhammer_zero_left]
      rw [ht (n + 1), ht n, mul_one, mul_one, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ by
        simp [α, show s.1 ≤ M from Nat.lt_succ_iff.mp s.isLt, TauCeti.qPochhammer_succ, mul_comm]
    have hβ_succ :
        TauCeti.qPochhammer q q (n + 1) * ∏ r : Fin N, TauCeti.qPochhammer (β r) q (n + 1) =
        ((1 - q * q ^ n) * ∏ r : Fin N, (1 - β r * q ^ n)) *
          (TauCeti.qPochhammer q q n * ∏ r : Fin N, TauCeti.qPochhammer (β r) q n) := by
      rw [TauCeti.qPochhammer_succ q q n, show ∏ r : Fin N, TauCeti.qPochhammer (β r) q (n + 1) =
          (∏ r : Fin N, (1 - β r * q ^ n)) * ∏ r : Fin N, TauCeti.qPochhammer (β r) q n from by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [TauCeti.qPochhammer_succ, mul_comm]]
      ring
    have hu_succ : u (n + 1) = u n * ((∏ s : Fin (M + 1), (1 - (a j / b s) * q ^ n)) /
        ((1 - q * q ^ n) * ∏ r : Fin N, (1 - β r * q ^ n))) * C_val := by
      simp only [u, QCalculus.basicHypergeomTerm_def, show (1 : ℤ) + (N : ℕ) - ((N + 1 : ℕ) : ℤ) =
        0 by omega, zpow_zero, mul_one, hα_succ, hβ_succ, pow_succ']
      have hden0 : TauCeti.qPochhammer q q n * ∏ r : Fin N, TauCeti.qPochhammer (β r) q n ≠ 0 :=
        mul_ne_zero (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n)
          (Finset.prod_ne_zero_iff.mpr fun r _ ↦
            TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ ↦ ha_ne r m)
      field_simp [hq_ne1, Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_ne r, hden0]
    have hprod_b : ∏ s : Fin (M + 1), (1 - b s * (a j)⁻¹ * q ^ (-(n : ℤ))) =
        (-1 : ℂ) ^ (M + 1) * (∏ s : Fin (M + 1), b s) * (a j) ^ (-((M + 1 : ℕ) : ℤ)) *
          q ^ (-(((M + 1) * n : ℕ) : ℤ)) * ∏ s : Fin (M + 1), (1 - (a j / b s) * q ^ n) := by
      rw [Finset.prod_congr rfl fun s _ ↦ show 1 - b s * (a j)⁻¹ * q ^ (-(n : ℤ)) =
          ((-1 : ℂ) * (b s * (a j)⁻¹ * q ^ (-(n : ℤ)))) * (1 - (a j / b s) * q ^ n) from by
        rw [zpow_neg, zpow_natCast]; field_simp [hb0 s, ha0 j, pow_ne_zero n hq0]; ring]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, zpow_neg, zpow_natCast,
        inv_pow, ← pow_mul]; rw [mul_comm n (M + 1)]; ring
    have hprod_a : ∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((n + 1 : ℕ) : ℤ))) =
        (-1 : ℂ) ^ (N + 1) * (∏ r : Fin (N + 1), a r) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
          (q ^ (((N + 1) * (n + 1) : ℕ) : ℤ))⁻¹ *
          ((1 - q * q ^ n) * ∏ r : Fin N, (1 - β r * q ^ n)) := by
      rw [Fin.prod_univ_succAbove _ j, mul_inv_cancel₀ (ha0 j), one_mul,
        show 1 - q ^ (-((n + 1 : ℕ) : ℤ)) = -(q ^ (-((n + 1 : ℕ) : ℤ))) * (1 - q * q ^ n) from by
          rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero (n + 1) hq0]; rw [pow_succ']; ring,
        Finset.prod_congr rfl fun r _ ↦ show
          1 - a (j.succAbove r) * (a j)⁻¹ * q ^ (-((n + 1 : ℕ) : ℤ)) =
          ((-1 : ℂ) * (a (j.succAbove r) * (a j)⁻¹ * q ^ (-((n + 1 : ℕ) : ℤ)))) *
            (1 - β r * q ^ n) from by
          dsimp only [β]; rw [zpow_neg, zpow_natCast]
          field_simp [ha0 _, ha0 j, hq0, pow_ne_zero n hq0]; rw [pow_succ']; ring,
        Finset.prod_mul_distrib]
      have hfac : -(q ^ (-((n + 1 : ℕ) : ℤ))) *
          ∏ r : Fin N, ((-1 : ℂ) * (a (j.succAbove r) * (a j)⁻¹ * q ^ (-((n + 1 : ℕ) : ℤ)))) =
          (-1 : ℂ) ^ (N + 1) * (∏ r : Fin (N + 1), a r) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
            (q ^ (((N + 1) * (n + 1) : ℕ) : ℤ))⁻¹ := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, zpow_neg,
          zpow_natCast, inv_pow, ← pow_mul]
        rw [Fin.prod_univ_succAbove a j, show (N + 1) * (n + 1) = (n + 1) + (n + 1) * N by ring,
          pow_add, mul_inv, pow_succ (-1 : ℂ), pow_succ (a j), mul_inv]
        field_simp [ha0 j, pow_ne_zero (n + 1) hq0, pow_ne_zero ((n + 1) * N) hq0]; ring
      rw [← hfac]; ring
    have hsign : (-1 : ℂ) ^ (N - M) * (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (M + 1) := by
      rw [← pow_add, show N - M + (N + 1) = (M + 1) + 2 * (N - M) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    have ha_exp : (a j) ^ (-((N - M : ℕ) : ℤ)) * (a j) ^ (-((M + 1 : ℕ) : ℤ)) =
        (a j) ^ (-((N + 1 : ℕ) : ℤ)) := by rw [← zpow_add₀ (ha0 j)]; congr 1; omega
    have hq_exp : q ^ (-(((M + 1) * n : ℕ) : ℤ)) * (q ^ (N - M)) ^ (-(n : ℤ)) =
        q ^ (N + 1) * (q ^ (((N + 1) * (n + 1) : ℕ) : ℤ))⁻¹ := by
      rw [← zpow_natCast q (N - M), ← zpow_mul, ← zpow_add₀ hq0, ← zpow_natCast q (N + 1),
        ← zpow_neg, ← zpow_add₀ hq0]; congr 1; push_cast
      have hNM : ((N - M : ℕ) : ℤ) + (M + 1 : ℤ) = (N : ℤ) + 1 := by omega
      linear_combination -(n : ℤ) * hNM
    have hx_exp : x * x ^ (-((n + 1 : ℕ) : ℤ)) = x ^ (-(n : ℤ)) := by
      rw [Nat.cast_succ, neg_add, zpow_add₀ hx, zpow_neg_one]; field_simp [hx]
    have hmul_a : ∏ r : Fin (N + 1), a r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
    have hβp : ∏ r : Fin N, (1 - β r * q ^ n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_ne r
    rw [hu_succ, hprod_b, hprod_a]; simp only [C_val, mul_zpow]
    set Bprod := ∏ s : Fin (M + 1), (1 - (a j / b s) * q ^ n)
    set Qprod := (1 - q * q ^ n) * ∏ r : Fin N, (1 - β r * q ^ n)
    have hQne : Qprod ≠ 0 := mul_ne_zero hq_ne1 hβp
    have hlhs : (a j) ^ (-((N - M : ℕ) : ℤ)) *
          (u n * ((-1 : ℂ) ^ (M + 1) * (∏ s : Fin (M + 1), b s) * (a j) ^ (-((M + 1 : ℕ) : ℤ)) *
            q ^ (-(((M + 1) * n : ℕ) : ℤ)) * Bprod) *
          ((q ^ (N - M)) ^ (-(n : ℤ)) * x ^ (-(n : ℤ)))) =
        u n * (-1 : ℂ) ^ (M + 1) * (∏ s : Fin (M + 1), b s) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
          (q ^ (-(((M + 1) * n : ℕ) : ℤ)) * (q ^ (N - M)) ^ (-(n : ℤ))) *
          x ^ (-(n : ℤ)) * Bprod := by
      rw [← ha_exp]; ring
    have hrhs : x * (u n * (Bprod / Qprod) * (((-1 : ℂ) ^ (N - M) * ∏ s : Fin (M + 1), b s) /
          (∏ r : Fin (N + 1), a r) * q ^ (N + 1)) *
          ((-1 : ℂ) ^ (N + 1) * (∏ r : Fin (N + 1), a r) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
            (q ^ (((N + 1) * (n + 1) : ℕ) : ℤ))⁻¹ * Qprod) * x ^ (-((n + 1 : ℕ) : ℤ))) =
        u n * (-1 : ℂ) ^ (M + 1) * (∏ s : Fin (M + 1), b s) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
          (q ^ (N + 1) * (q ^ (((N + 1) * (n + 1) : ℕ) : ℤ))⁻¹) *
          (x * x ^ (-((n + 1 : ℕ) : ℤ))) * Bprod := by
      rw [← hsign]; field_simp [hQne, hmul_a]
    rw [hlhs, hrhs, hq_exp, hx_exp]
  have hsum_eq : (a j) ^ (-((N - M : ℕ) : ℤ)) *
      ∑' n : ℕ, u n * (∏ s : Fin (M + 1), (1 - b s * (a j)⁻¹ * q ^ (-(n : ℤ)))) *
        (q ^ (N - M) * x) ^ (-(n : ℤ)) =
      x * ∑' n : ℕ, u (n + 1) *
        (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((n + 1 : ℕ) : ℤ)))) *
        x ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr hmatch
  linear_combination (QCalculus.qThetaSeries q (a j * x) / QCalculus.qThetaSeries q x) * hsum_eq

/-- Divergent formal series solution $\tilde{f}_N(a, x)$ of the specialized $q$-difference
equation. -/
noncomputable def tildeFMultiSeries (N : ℕ) (a q : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦
    (-1 : ℂ) ^ n * (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
      q ^ (-((N * (n * (n + 1) / 2) : ℕ) : ℤ))

lemma coeff_tildeFMultiSeries (N : ℕ) (a q : ℂ) (n : ℕ) :
    PowerSeries.coeff n (tildeFMultiSeries N a q) =
      (-1 : ℂ) ^ n * (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        q ^ (-((N * (n * (n + 1) / 2) : ℕ) : ℤ)) := by
  rw [tildeFMultiSeries, PowerSeries.coeff_mk]

/-- Specialized $q$-difference operator $[T_x^{N+1} - T_x^N + a X T_x - X]$. -/
noncomputable def qDiffSpecialSeriesOp (N : ℕ) (a q : ℂ) (g : PowerSeries ℂ) : PowerSeries ℂ :=
  (qShiftSeries q)^[N + 1] g - (qShiftSeries q)^[N] g +
    a • (PowerSeries.X * qShiftSeries q g) - PowerSeries.X * g

lemma qDiffSpecialSeriesOp_def (N : ℕ) (a q : ℂ) (g : PowerSeries ℂ) :
    qDiffSpecialSeriesOp N a q g =
      (qShiftSeries q)^[N + 1] g - (qShiftSeries q)^[N] g +
        a • (PowerSeries.X * qShiftSeries q g) - PowerSeries.X * g := by
  rw [qDiffSpecialSeriesOp]

/-- `tildeFMultiSeries N a q` is a formal power series solution of `qDiffSpecialSeriesOp N a q`. -/
theorem qDiffSpecialSeries_tildeFMultiSeries_eq_zero (N : ℕ) (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    qDiffSpecialSeriesOp N a q (tildeFMultiSeries N a q) = 0 := by
  ext n
  rw [qDiffSpecialSeriesOp_def, map_zero, map_sub, map_add, map_sub, PowerSeries.coeff_smul,
    coeff_iterate_qShiftSeries, coeff_iterate_qShiftSeries, smul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_qShiftSeries,
      coeff_tildeFMultiSeries, coeff_tildeFMultiSeries]
    have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have h1q : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      rw [h.symm, norm_one] at hlt; exact lt_irrefl _ hlt
    have hq_exp : q ^ (-((N * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℤ)) * q ^ (N * (n + 1)) =
        q ^ (-((N * (n * (n + 1) / 2) : ℕ) : ℤ)) := by
      rw [← zpow_natCast q (N * (n + 1)), ← zpow_add₀ hq0]; congr 1
      have htri := nat_tri_eq (n + 1); simp only [Nat.add_sub_cancel] at htri
      rw [show (n + 1) * n = n * (n + 1) by ring] at htri; rw [htri, Nat.mul_add]; push_cast; ring
    have hpow : q ^ ((N + 1) * (n + 1)) - q ^ (N * (n + 1)) =
        -q ^ (N * (n + 1)) * (1 - q ^ (n + 1)) := by rw [Nat.succ_mul, pow_add]; ring
    rw [TauCeti.qPochhammer_succ q q n, TauCeti.qPochhammer_succ a q n, pow_succ']
    have hsimpl : (-1 : ℂ) * (-1) ^ n * (TauCeti.qPochhammer a q n * (1 - a * q ^ n) /
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)))) *
          q ^ (-((N * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℤ)) *
            (q ^ ((N + 1) * (n + 1)) - q ^ (N * (n + 1))) =
        (-1 : ℂ) ^ n * (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
          (q ^ (-((N * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℤ)) * q ^ (N * (n + 1))) *
          (1 - a * q ^ n) := by rw [hpow]; field_simp [hqn, h1q]
    linear_combination hsimpl +
      (-1 : ℂ) ^ n * (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        (1 - a * q ^ n) * hq_exp

/-! ### Section 4: Higher-Order $q$-Borel Summation of $\hat{\mu}_N$ and $f_N$ -/

/-- Relation between $\hat{\mu}_N$ and $f_N$. -/
theorem multiGenMu_eq_fMulti {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ) :
    multiGenMu u α τ =
      I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) *
        fMulti (fun j ↦ -xCoord (u j)) (cexp (2 * π * I * α * (τ : ℂ))) (qParam τ) := by
  rw [multiGenMu_def, fMulti_def, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr (multiGenMu_term_eq u α τ)

/-- Explicit $q$-Borel transform of `tildeFMultiSeries N a q` via the $q$-binomial theorem. -/
theorem qBorelOrder_tildeFMulti_eq (N : ℕ) (a : ℂ) {q x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx : ‖x / q ^ N‖ < 1) :
    qBorelOrder N q (fun n ↦ PowerSeries.coeff n (tildeFMultiSeries N a q)) x =
      TauCeti.qPochhammerInf (-a * x * q ^ (-(N : ℤ))) q /
        TauCeti.qPochhammerInf (-x * q ^ (-(N : ℤ))) q := by
  rw [qBorelOrder_def,
    show -a * x * q ^ (-(N : ℤ)) = a * (-x / q ^ N) by rw [zpow_neg, zpow_natCast]; ring,
    show -x * q ^ (-(N : ℤ)) = -x / q ^ N by rw [zpow_neg, zpow_natCast]; ring,
    ← QCalculus.tsum_qBinomial a hq (by simpa [norm_neg] using hx)]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_tildeFMultiSeries]
  have hsub : N * (n * (n + 1) / 2) = N * (n * (n - 1) / 2) + N * n := by
    rw [nat_tri_eq n, Nat.mul_add]
  have hqpow : q ^ (-((N * (n * (n + 1) / 2) : ℕ) : ℤ)) * q ^ (N * (n * (n - 1) / 2)) =
      (q ^ N)⁻¹ ^ n := by
    rw [← zpow_natCast q (N * (n * (n - 1) / 2)), ← zpow_add₀ hq0, hsub, Nat.cast_add, neg_add,
      add_comm, add_neg_cancel_left, zpow_neg, zpow_natCast, pow_mul, inv_pow]
  rw [show (-1 : ℂ) ^ n * (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        q ^ (-((N * (n * (n + 1) / 2) : ℕ) : ℤ)) * q ^ (N * (n * (n - 1) / 2)) * x ^ n =
      (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        ((-1 : ℂ) ^ n * (q ^ (-((N * (n * (n + 1) / 2) : ℕ) : ℤ)) * q ^ (N * (n * (n - 1) / 2))) *
          x ^ n) by ring,
    hqpow,
    show (-1 : ℂ) ^ n * (q ^ N)⁻¹ ^ n * x ^ n = (-x / q ^ N) ^ n by
      rw [← mul_pow, ← mul_pow]; congr 1; ring]

/-- Explicit $N$-th order $q$-Laplace representation of $f_N$. -/
theorem qLaplaceOrder_borel_eq_fMulti {N : ℕ} (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {lam : Fin (N + 1) → ℂ} (hlam : ∀ j : Fin (N + 1), lam j ≠ 0) :
    qLaplaceOrder q
        (fun x ↦ TauCeti.qPochhammerInf (-a * x * q ^ (-(N : ℤ))) q /
          TauCeti.qPochhammerInf (-x * q ^ (-(N : ℤ))) q) lam =
      fMulti (Fin.cons (lam 0) (fun j : Fin N ↦ lam (Fin.succ j) / lam (Fin.castSucc j))) a q := by
  rw [qLaplaceOrder_def, fMulti_def]
  let e : (Fin N → ℤ) ≃ (Fin N → ℤ) := Equiv.piCongrRight fun _ ↦ Equiv.addRight (1 : ℤ)
  rw [← e.tsum_eq]; refine tsum_congr fun n ↦ ?_
  have he : ∀ j, e n j = n j + 1 := fun _ ↦ rfl
  have hint : intSum (e n) = intSum n + (N : ℤ) := by
    simp only [intSum_def, he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]
  simp only [Fin.cons_zero] at *
  rw [show -a * (lam 0 * q ^ intSum (e n)) * q ^ (-(N : ℤ)) = -a * lam 0 * q ^ intSum n by
      rw [hint, mul_assoc, mul_assoc, ← zpow_add₀ hq0, add_assoc, add_neg_cancel, add_zero]; ring,
    show -(lam 0 * q ^ intSum (e n)) * q ^ (-(N : ℤ)) = -lam 0 * q ^ intSum n by
      rw [hint, neg_mul, mul_assoc, ← zpow_add₀ hq0, add_assoc, add_neg_cancel, add_zero]; ring]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [Fin.cons_succ, he j]
  have hr_ne : lam (Fin.castSucc j) / lam (Fin.succ j) ≠ 0 := div_ne_zero (hlam _) (hlam _)
  have hinv := QCalculus.qThetaSeries_inv hq hr_ne
  rw [show (lam (Fin.castSucc j) / lam (Fin.succ j))⁻¹ =
      lam (Fin.succ j) / lam (Fin.castSucc j) by field_simp [hlam _]] at hinv
  have hzpow : (lam (Fin.castSucc j) / lam (Fin.succ j)) ^ (n j + 1) =
      (lam (Fin.castSucc j) / lam (Fin.succ j)) *
        (lam (Fin.succ j) / lam (Fin.castSucc j)) ^ (-(n j)) := by
    rw [zpow_add_one₀ hr_ne, zpow_neg, ← inv_zpow,
      show (lam (Fin.succ j) / lam (Fin.castSucc j))⁻¹ =
        lam (Fin.castSucc j) / lam (Fin.succ j) by field_simp [hlam _], mul_comm]
  rw [show (n j + 1) * ((n j + 1) - 1) / 2 = n j * (n j + 1) / 2 by congr 1; ring, hzpow, hinv]
  by_cases hθ : QCalculus.qThetaSeries q (lam (Fin.succ j) / lam (Fin.castSucc j)) = 0
  · simp [hθ]
  · field_simp [hlam _, hθ]

/-- Representation of $\hat{\mu}_N$ as the $N$-th order $q$-Borel--Laplace transform along
alternating cumulative exponentials. -/
theorem multiGenMu_eq_qLaplaceOrder_borel {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ) :
    multiGenMu u α τ =
      I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) *
        qLaplaceOrder (qParam τ)
          (fun x ↦ TauCeti.qPochhammerInf
              (-cexp (2 * π * I * α * (τ : ℂ)) * x * qParam τ ^ (-(N : ℤ))) (qParam τ) /
            TauCeti.qPochhammerInf (-x * qParam τ ^ (-(N : ℤ))) (qParam τ))
          (fun k : Fin (N + 1) ↦ (-1 : ℂ) ^ (k.1 + 1) *
            cexp (2 * π * I * ∑ j ∈ Finset.Iic k, u j)) := by
  rw [qLaplaceOrder_borel_eq_fMulti _ (norm_qParam_lt_one τ) (qParam_ne_zero τ)
    fun k ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _), multiGenMu_eq_fMulti]
  congr 2; ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
  · have hIic0 : Finset.Iic (0 : Fin (N + 1)) = {0} := by ext i; simp
    simp [hIic0, xCoord_def]
  · have hIic : Finset.Iic (Fin.succ j) = insert (Fin.succ j) (Finset.Iic (Fin.castSucc j)) := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, Fin.val_succ,
        Fin.val_castSucc]; omega
    rw [Fin.cons_succ, hIic, Finset.sum_insert (by simp [Finset.mem_Iic, Fin.le_def]), mul_add,
      Complex.exp_add, xCoord_def]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ', neg_one_mul]
    field_simp [Complex.exp_ne_zero, pow_ne_zero (j.1 + 1) (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Specialization of `fMulti` at $N = 1$ to the one-variable generalized $\mu$-function `genMu`. -/
theorem genMu_eq_fMulti_one (u v α : ℂ) (τ : ℍ) :
    -I * cexp (-π * I * (τ : ℂ) / 4) * cexp (π * I * α * (u - v)) *
        fMulti ![-xCoord (u - α * (τ : ℂ)), -xCoord ((τ : ℂ) - v)]
          (cexp (2 * π * I * α * (τ : ℂ))) (qParam τ) =
      genMu u v α τ := by
  rw [← multiGenMu_fin_one u v α τ, multiGenMu_eq_fMulti]
  have hsumVec : sumVec ![u - α * (τ : ℂ), (τ : ℂ) - v] = u - v - (α - 1) * (τ : ℂ) := by
    rw [sumVec_def, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have harg : (fun j : Fin 2 ↦ -xCoord (![u - α * (τ : ℂ), (τ : ℂ) - v] j)) =
      ![-xCoord (u - α * (τ : ℂ)), -xCoord ((τ : ℂ) - v)] := by ext j; fin_cases j <;> rfl
  have hexp : cexp (π * I * α * (α - 1) * (τ : ℂ)) *
      cexp (π * I * α * (u - v - (α - 1) * (τ : ℂ))) = cexp (π * I * α * (u - v)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsumVec, harg]; simp only [pow_one, Nat.cast_one, mul_one]; rw [← hexp]; ring

/-! ### Section 5: Shift, $q$-Difference, and Inversion Identities for $f_1$ -/

lemma fMulti_fin_one_eq (x₀ x₁ a q : ℂ) :
    fMulti ![x₀, x₁] a q =
      ∑' n : ℤ, (TauCeti.qPochhammerInf (-a * x₀ * q ^ n) q /
          TauCeti.qPochhammerInf (-x₀ * q ^ n) q) *
        (x₁ ^ (-n) * q ^ (n * (n + 1) / 2) / QCalculus.qThetaSeries q x₁) := by
  rw [fMulti_def, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  exact tsum_congr fun n ↦ by simp [intSum_def]

lemma summable_fMulti_one {x₀ x₁ a q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    Summable fun n : ℤ ↦
      (TauCeti.qPochhammerInf (-a * x₀ * q ^ n) q /
          TauCeti.qPochhammerInf (-x₀ * q ^ n) q) *
        (x₁ ^ (-n) * q ^ (n * (n + 1) / 2) / QCalculus.qThetaSeries q x₁) := by
  have h := summable_fMulti (N := 1) (x := ![x₀, x₁]) (a := a) hq hq0
    (by simpa using hx₀) (fun j ↦ by fin_cases j; simpa using hx₁)
  exact ((Equiv.funUnique (Fin 1) ℤ).symm.summable_iff.mpr h).congr fun n ↦ by simp [intSum_def]

lemma hx_mul_q_ne_one {x₀ q : ℂ} (hq0 : q ≠ 0) (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1)
    (k : ℤ) : -(x₀ * q) * q ^ k ≠ 1 := by
  rw [show -(x₀ * q) * q ^ k = -x₀ * q ^ (k + 1) by rw [zpow_add_one₀ hq0]; ring]
  exact hx₀ (k + 1)

lemma zpow_tri_succ (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    q ^ ((n + 1) * (n + 1 + 1) / 2) = q ^ (n + 1) * q ^ (n * (n + 1) / 2) := by
  rw [← zpow_add₀ hq0]; congr 1
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [this, Int.add_mul_ediv_left _ _ (by norm_num)]; ring

end

end Papers.arxiv_2503_11955
