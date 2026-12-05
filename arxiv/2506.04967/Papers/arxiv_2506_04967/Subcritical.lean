module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04967.Defs
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalCompactness
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalLions
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Pohozaev
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ProfileSplitting
import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $L^2$-Subcritical Ground States and $L^2$-Critical Nonexistence (`arXiv:2506.04967v1`, Section 3)

Formalizes Section 3 (`$L^2$-subcritical case`) together with **Theorem 1.1** and
**Theorem 1.2** of Alves, Ding, and Ji (`arXiv:2506.04967v1`) on
`TauCeti.PlanarKPEnergy` under standard Lean axioms:

* Constrained minimization level `upsilon` (`\Upsilon_a = \inf_{u \in S(a)} J(u)`, line 384).
* **Lemma 3.1**: Gagliardo--Nirenberg lower bound
  `powerEnergy_lower_bound_on_sphere`, boundedness from below `powerEnergy_bddBelow_on_sphere`,
  and coercivity `powerEnergy_coercive_on_sphere`.
* **Lemma 3.2**: strict negativity `upsilon_neg` (`-\infty < \Upsilon_a < 0`).
* **Lemma 3.3**: strict subhomogeneity `upsilon_strict_subhomog` and strict
  subadditivity `upsilon_strict_subadd`.
* **Lemma 3.4**: Brezis--Lieb compactness `minimizing_seq_compact_of_weak_ae` of
  minimizing sequences with nonzero weak/a.e. limit.
* **Theorem 1.1**: `exists_normalized_ground_state_subcritical` proving existence
  of a normalized ground state solution `(u, \lambda) \in S(a) \times (-\infty, 0)` for all
  `2 < q < 10 / 3` and `a > 0`.
* **Theorem 1.2**: explicit Gagliardo--Nirenberg mass threshold
  `criticalGNThreshold`, `upsilon_ten_thirds_eq_zero`, `no_normalized_solution_critical_of_lt`,
  and `exists_mass_threshold_no_solution_critical` at the $L^2$-critical exponent `q = 10 / 3`.
* Joint non-vacuity verification `subcritical_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Constrained minimization level `\Upsilon_a` and Lemma 3.1 -/

/-- The $L^2$-constrained minimization level `\Upsilon_a = \inf_{u \in S(a)} J(u)` for the
pure-power KP-II energy functional `powerEnergy q` (Section 3, line 384). -/
def upsilon (q a : ℝ) : ℝ :=
  sInf (powerEnergy q '' sphere a)

/-- Definitional unfolding lemma for `upsilon`. -/
theorem upsilon_def (q a : ℝ) :
    upsilon q a = sInf (powerEnergy q '' sphere a) := by rfl

/-- **Lemma 3.1** (Gagliardo--Nirenberg lower bound, lines 393--398):
for `2 < q < 10 / 3`, `0 < a`, and `u ∈ sphere a`,
`powerEnergy q u ≥ (1 / 2) * ‖u‖₀² - (1 / q) * C_q * a ^ ((1 - β_q) * q) * ‖u‖₀ ^ (q * β_q)`. -/
theorem powerEnergy_lower_bound_on_sphere {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    (1 / 2 : ℝ) * homoNorm u ^ 2 -
        (1 / q) * gnConst q * a ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q) ≤
      powerEnergy q u := by
  have hq_mem : q ∈ Icc (2 : ℝ) 6 := ⟨hq2.le, by linarith⟩
  have hgn := gagliardo_nirenberg_of_mem_sphere hq_mem ha.le hu
  have hq_pos : 0 < 1 / q := one_div_pos.mpr (by linarith)
  have hmul : (1 / q) * (∫ z : E₂, |u.val z| ^ q) ≤
      (1 / q) * gnConst q * a ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q) := by
    calc (1 / q) * (∫ z : E₂, |u.val z| ^ q)
        ≤ (1 / q) * (gnConst q * a ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q)) :=
          mul_le_mul_of_nonneg_left hgn hq_pos.le
      _ = (1 / q) * gnConst q * a ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q) := by ring
  rw [powerEnergy_def, ← sq_homoNorm]
  linarith

private lemma subcritical_poly_threshold {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      (∀ t : ℝ, 0 ≤ t → -C * T₀ ^ r ≤ (1 / 2 : ℝ) * t ^ 2 - C * t ^ r) ∧
      (∀ t : ℝ, T₀ ≤ t → (1 / 4 : ℝ) * t ^ 2 ≤ (1 / 2 : ℝ) * t ^ 2 - C * t ^ r) := by
  let T₀ : ℝ := max 1 ((4 * C + 1) ^ (1 / (2 - r)))
  have hT1 : 1 ≤ T₀ := le_max_left _ _
  have hT_pos : 0 < T₀ := zero_lt_one.trans_le hT1
  have hlarge : ∀ t : ℝ, T₀ ≤ t → (1 / 4 : ℝ) * t ^ 2 ≤ (1 / 2 : ℝ) * t ^ 2 - C * t ^ r := by
    intro t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have h4C : 4 * C + 1 ≤ t ^ (2 - r) := by
      have hp := Real.rpow_le_rpow (by positivity)
        ((le_max_right 1 ((4 * C + 1) ^ (1 / (2 - r)))).trans ht) (by linarith : 0 ≤ 2 - r)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 - r ≠ 0),
        Real.rpow_one] at hp
    have htr_eq : t ^ r * t ^ (2 - r) = t ^ 2 := by
      rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_two]
    have hCtr : C * t ^ r ≤ (1 / 4 : ℝ) * t ^ 2 := by
      have h1 : 4 * C * t ^ r ≤ (4 * C + 1) * t ^ r := by
        nlinarith [Real.rpow_nonneg ht_pos.le r]
      have h2 : (4 * C + 1) * t ^ r ≤ t ^ (2 - r) * t ^ r :=
        mul_le_mul_of_nonneg_right h4C (Real.rpow_nonneg ht_pos.le r)
      rw [mul_comm (t ^ (2 - r)) (t ^ r), htr_eq] at h2
      linarith
    linarith
  refine ⟨T₀, hT1, fun t ht0 ↦ ?_, hlarge⟩
  rcases le_or_gt t T₀ with ht_le | ht_gt
  · have htr : t ^ r ≤ T₀ ^ r := Real.rpow_le_rpow ht0 ht_le hr0.le
    have hC_tr : C * t ^ r ≤ C * T₀ ^ r := mul_le_mul_of_nonneg_left htr hC
    nlinarith [sq_nonneg t]
  · have hq := hlarge t ht_gt.le
    have hCT : 0 ≤ C * T₀ ^ r := mul_nonneg hC (Real.rpow_nonneg hT_pos.le r)
    nlinarith [sq_nonneg t]

/-- **Lemma 3.1** (boundedness from below, line 399):
for `2 < q < 10 / 3` and `0 < a`, `powerEnergy q` is bounded from below on `sphere a` under
standard Lean axioms. -/
theorem powerEnergy_bddBelow_on_sphere {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3) (ha : 0 < a) :
    BddBelow (powerEnergy q '' sphere a) := by
  let C : ℝ := (1 / q) * gnConst q * a ^ ((1 - gnBeta q) * q)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (gnConst_pos q).le)
    (Real.rpow_nonneg ha.le _)
  obtain ⟨T₀, _, hlow, -⟩ := subcritical_poly_threshold hC (mul_gnBeta_pos_of_two_lt hq2)
    (mul_gnBeta_lt_two_of_lt_ten_thirds (by linarith) hq10)
  refine ⟨-C * T₀ ^ (q * gnBeta q), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hlow (homoNorm u) (homoNorm_nonneg u)).trans
    (powerEnergy_lower_bound_on_sphere hq2 hq10 ha hu)

/-- **Lemma 3.1** (coercivity on `S(a)`, lines 387--400):
for `2 < q < 10 / 3` and `0 < a`, `powerEnergy q` is coercive on `sphere a` in `PlanarKPEnergy`
under standard Lean axioms. -/
theorem powerEnergy_coercive_on_sphere {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3) (ha : 0 < a) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ u ∈ sphere a, R ≤ ‖u‖ → M ≤ powerEnergy q u := by
  intro M
  let C : ℝ := (1 / q) * gnConst q * a ^ ((1 - gnBeta q) * q)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (gnConst_pos q).le)
    (Real.rpow_nonneg ha.le _)
  obtain ⟨T₀, hT1, -, hlarge⟩ := subcritical_poly_threshold hC (mul_gnBeta_pos_of_two_lt hq2)
    (mul_gnBeta_lt_two_of_lt_ten_thirds (by linarith) hq10)
  let K : ℝ := max T₀ (Real.sqrt (max 0 (4 * M)))
  have hK_pos : 0 < K := (zero_lt_one.trans_le hT1).trans_le (le_max_left _ _)
  let R : ℝ := Real.sqrt (a ^ 2 + K ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  refine ⟨R, hR_pos, fun u hu huR ↦ ?_⟩
  have hR_sq : a ^ 2 + K ^ 2 ≤ ‖u‖ ^ 2 := by
    have hsq : R ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) huR
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hnorm_u : ‖u‖ ^ 2 = a ^ 2 + homoNorm u ^ 2 := by
    rw [norm_sq_eq_val_sq_add_homoNorm_sq, norm_val_of_mem_sphere ha.le hu]
  have hhomo_sq : K ^ 2 ≤ homoNorm u ^ 2 := by linarith
  have hhomo_ge : K ≤ homoNorm u := by
    nlinarith [homoNorm_nonneg u, hK_pos]
  have hT_le : T₀ ≤ homoNorm u := (le_max_left _ _).trans hhomo_ge
  have h4M : 4 * M ≤ homoNorm u ^ 2 := by
    have hsqrt_le : Real.sqrt (max 0 (4 * M)) ≤ K := le_max_right _ _
    have hmax_le : max 0 (4 * M) ≤ K ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (le_max_left 0 (4 * M))] at hsq
    exact ((le_max_right 0 (4 * M)).trans hmax_le).trans hhomo_sq
  have h1 := hlarge (homoNorm u) hT_le
  have h2 := powerEnergy_lower_bound_on_sphere hq2 hq10 ha hu
  dsimp only [C] at h1
  linarith

private lemma upsilon_le_of_mem_sphere {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    upsilon q a ≤ powerEnergy q u :=
  csInf_le (powerEnergy_bddBelow_on_sphere hq2 hq10 ha) ⟨u, hu, rfl⟩

private lemma exists_minimizing_seq_sphere {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (ha : 0 < a) :
    ∃ u : ℕ → PlanarKPEnergy,
      (∀ n, u n ∈ sphere a) ∧
      Tendsto (fun n ↦ powerEnergy q (u n)) atTop (𝓝 (upsilon q a)) := by
  have hne : (powerEnergy q '' sphere a).Nonempty := (sphere_nonempty ha).image _
  have hstep : ∀ n : ℕ, ∃ v ∈ sphere a,
      powerEnergy q v < upsilon q a + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : upsilon q a < upsilon q a + 1 / ((n : ℝ) + 1) := by
      rw [lt_add_iff_pos_right]; positivity
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨v, hv, hv_lt⟩
  choose u hu_mem hu_lt using hstep
  refine ⟨u, hu_mem, ?_⟩
  have hupper : Tendsto (fun n : ℕ ↦ upsilon q a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (upsilon q a)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ upsilon_le_of_mem_sphere hq2 hq10 ha (hu_mem n)) (fun n ↦ (hu_lt n).le)

/-! ### Lemma 3.2 and Lemma 3.3 -/

/-- **Lemma 3.2** (`\label{L12}`, lines 402--411):
for any `2 < q < 10 / 3` and `0 < a`, `-\infty < \Upsilon_a < 0` under standard Lean axioms. -/
theorem upsilon_neg {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3) (ha : 0 < a) :
    BddBelow (powerEnergy q '' sphere a) ∧ upsilon q a < 0 := by
  have hbdd := powerEnergy_bddBelow_on_sphere hq2 hq10 ha
  refine ⟨hbdd, ?_⟩
  obtain ⟨u, hu⟩ := sphere_nonempty ha
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere ha hu
  have hIq : 0 < ∫ z : E₂, |u.val z| ^ q :=
    integral_abs_rpow_val_pos hu_ne hq2.le (by linarith)
  have hδ : 0 < 4 / 3 - (q - 2) := by linarith
  have hexp_lim : Tendsto (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.exp ((4 / 3 - (q - 2)) * t) * homoNormSq u -
        (1 / q) * ∫ z : E₂, |u.val z| ^ q)
      atBot (𝓝 (-(1 / q) * ∫ z : E₂, |u.val z| ^ q)) := by
    have he0 : Tendsto (fun t : ℝ ↦ Real.exp ((4 / 3 - (q - 2)) * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)
    have hmul := ((he0.const_mul (1 / 2 : ℝ)).mul_const (homoNormSq u)).sub_const
      ((1 / q) * ∫ z : E₂, |u.val z| ^ q)
    simpa [ sub_eq_add_neg ] using hmul
  have hneg_lim : -(1 / q) * (∫ z : E₂, |u.val z| ^ q) < 0 := by
    have hpos : 0 < (1 / q) * ∫ z : E₂, |u.val z| ^ q :=
      mul_pos (one_div_pos.mpr (by linarith)) hIq
    linarith
  obtain ⟨t, ht⟩ := (hexp_lim.eventually (gt_mem_nhds hneg_lim)).exists
  have hJt : powerEnergy q (kpScale u t) < 0 := by
    rw [powerEnergy_kpScale hq2.le (by linarith) u t]
    have hsplit : Real.exp (4 / 3 * t) =
        Real.exp ((q - 2) * t) * Real.exp ((4 / 3 - (q - 2)) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : (1 / 2 : ℝ) * Real.exp (4 / 3 * t) * homoNormSq u -
          (1 / q) * Real.exp ((q - 2) * t) * (∫ z : E₂, |u.val z| ^ q) =
        Real.exp ((q - 2) * t) *
          ((1 / 2 : ℝ) * Real.exp ((4 / 3 - (q - 2)) * t) * homoNormSq u -
            (1 / q) * ∫ z : E₂, |u.val z| ^ q) := by
      rw [hsplit]; ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) ht
  exact (upsilon_le_of_mem_sphere hq2 hq10 ha (kpScale_mem_sphere hu t)).trans_lt hJt

private lemma integral_abs_rpow_smul_pos {q c : ℝ} (hc : 0 ≤ c) (u : PlanarKPEnergy) :
    (∫ z : E₂, |(c • u).val z| ^ q) = c ^ q * ∫ z : E₂, |u.val z| ^ q := by
  have hae : (fun z : E₂ ↦ |(c • u).val z| ^ q) =ᵐ[volume] fun z ↦ c ^ q * |u.val z| ^ q :=
    (Lp.coeFn_smul c u.val).mono fun z hz ↦ by
      dsimp only
      rw [val_smul, hz, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
        Real.mul_rpow hc (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul]

/-- **Lemma 3.3** (`\label{L3}`, lines 414--449):
strict subhomogeneity `(a₁² / a₂²) * \Upsilon_{a₂} < \Upsilon_{a₁} < 0` for `2 < q < 10 / 3` and
`0 < a₁ < a₂`, proved under standard Lean axioms via radial rescaling `v_n = (a₂ / a₁) • u_n`. -/
theorem upsilon_strict_subhomog {q a₁ a₂ : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    (a₁ ^ 2 / a₂ ^ 2) * upsilon q a₂ < upsilon q a₁ ∧ upsilon q a₁ < 0 := by
  have ha₂ : 0 < a₂ := ha₁.trans ha₁₂
  have hneg₁ : upsilon q a₁ < 0 := (upsilon_neg hq2 hq10 ha₁).2
  refine ⟨?_, hneg₁⟩
  let ξ : ℝ := a₂ / a₁
  have hξ1 : 1 < ξ := (one_lt_div ha₁).mpr ha₁₂
  have hξ0 : 0 < ξ := zero_lt_one.trans hξ1
  obtain ⟨u, hu_mem, hu_lim⟩ := exists_minimizing_seq_sphere hq2 hq10 ha₁
  have hv_mem : ∀ n, ξ • u n ∈ sphere a₂ := fun n ↦ by
    rw [mem_sphere_iff_norm_val ha₂.le, val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hξ0,
      norm_val_of_mem_sphere ha₁.le (hu_mem n)]
    exact div_mul_cancel₀ a₂ ha₁.ne'
  have hv_J : ∀ n, powerEnergy q (ξ • u n) =
      ξ ^ 2 * powerEnergy q (u n) + ((ξ ^ 2 - ξ ^ q) / q) * ∫ z : E₂, |(u n).val z| ^ q :=
    fun n ↦ by
      have hq_ne : q ≠ 0 := by linarith
      rw [powerEnergy_def, powerEnergy_def, homoNormSq_smul, integral_abs_rpow_smul_pos hξ0.le]
      field_simp [hq_ne]
      ring
  let C : ℝ := q * (-upsilon q a₁ / 2)
  have hC_pos : 0 < C := mul_pos (by linarith) (by linarith)
  have hIq_ev : ∀ᶠ n in atTop, C ≤ ∫ z : E₂, |(u n).val z| ^ q := by
    filter_upwards [hu_lim.eventually (gt_mem_nhds (by linarith : upsilon q a₁ < upsilon q a₁ / 2))]
      with n hn
    rw [powerEnergy_def] at hn
    have hnn : 0 ≤ homoNormSq (u n) := homoNormSq_nonneg (u n)
    have hq_pos : 0 < q := by linarith
    have h1 : (1 / q) * (-upsilon q a₁ * (q / 2)) < (1 / q) * ∫ z : E₂, |(u n).val z| ^ q := by
      have hcalc : (1 / q) * (-upsilon q a₁ * (q / 2)) = -upsilon q a₁ / 2 := by
        field_simp [hq_pos.ne']
      linarith
    have h2 := lt_of_mul_lt_mul_left h1 (one_div_pos.mpr hq_pos).le
    dsimp only [C]
    linarith
  have hξ_diff_neg : ξ ^ 2 - ξ ^ q < 0 := by
    rw [← Real.rpow_two]
    exact sub_neg.mpr (Real.rpow_lt_rpow_of_exponent_lt hξ1 hq2)
  have hcoef_neg : (ξ ^ 2 - ξ ^ q) / q < 0 := div_neg_of_neg_of_pos hξ_diff_neg (by linarith)
  have hev_le : ∀ᶠ n in atTop,
      upsilon q a₂ ≤ ξ ^ 2 * powerEnergy q (u n) + ((ξ ^ 2 - ξ ^ q) / q) * C := by
    filter_upwards [hIq_ev] with n hn
    calc upsilon q a₂
        ≤ powerEnergy q (ξ • u n) := upsilon_le_of_mem_sphere hq2 hq10 ha₂ (hv_mem n)
      _ = ξ ^ 2 * powerEnergy q (u n) +
            ((ξ ^ 2 - ξ ^ q) / q) * ∫ z : E₂, |(u n).val z| ^ q := hv_J n
      _ ≤ ξ ^ 2 * powerEnergy q (u n) + ((ξ ^ 2 - ξ ^ q) / q) * C :=
          add_le_add_right (mul_le_mul_of_nonpos_left hn hcoef_neg.le) _
  have hrhs_lim : Tendsto
      (fun n ↦ ξ ^ 2 * powerEnergy q (u n) + ((ξ ^ 2 - ξ ^ q) / q) * C) atTop
      (𝓝 (ξ ^ 2 * upsilon q a₁ + ((ξ ^ 2 - ξ ^ q) / q) * C)) :=
    (hu_lim.const_mul (ξ ^ 2)).add_const _
  have hle_lim : upsilon q a₂ ≤ ξ ^ 2 * upsilon q a₁ + ((ξ ^ 2 - ξ ^ q) / q) * C :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hev_le
  have hlt_ξ : upsilon q a₂ < ξ ^ 2 * upsilon q a₁ :=
    hle_lim.trans_lt (by nlinarith [mul_neg_of_neg_of_pos hcoef_neg hC_pos])
  have hmul := mul_lt_mul_of_pos_left hlt_ξ (div_pos (sq_pos_of_pos ha₁) (sq_pos_of_pos ha₂))
  refine hmul.trans_eq ?_
  dsimp only [ξ]
  field_simp [ha₁.ne', ha₂.ne']

/-- Strict subadditivity of `\Upsilon_a` derived from **Lemma 3.3**:
for `2 < q < 10 / 3` and `0 < b < a`,
`upsilon q a < upsilon q b + upsilon q (Real.sqrt (a ^ 2 - b ^ 2))` under standard Lean axioms. -/
theorem upsilon_strict_subadd {q b a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (hb : 0 < b) (hba : b < a) :
    upsilon q a < upsilon q b + upsilon q (Real.sqrt (a ^ 2 - b ^ 2)) := by
  have ha : 0 < a := hb.trans hba
  have hdiff_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  let d : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos_of_pos hdiff_pos
  have hd_sq : d ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hda : d < a := by nlinarith [sq_pos_of_pos hb]
  have h1 := (upsilon_strict_subhomog hq2 hq10 hb hba).1
  have h2 := (upsilon_strict_subhomog hq2 hq10 hd_pos hda).1
  have hsum : (b ^ 2 / a ^ 2) * upsilon q a + (d ^ 2 / a ^ 2) * upsilon q a = upsilon q a := by
    calc (b ^ 2 / a ^ 2) * upsilon q a + (d ^ 2 / a ^ 2) * upsilon q a
        = ((b ^ 2 + d ^ 2) / a ^ 2) * upsilon q a := by ring
      _ = upsilon q a := by rw [hd_sq]; field_simp [ha.ne']; ring
  linarith

/-! ### Lemma 3.4 -/

private lemma hilbert_clm_weak_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : PlanarKPEnergy →L[ℝ] H) {u : ℕ → PlanarKPEnergy} {u₀ : PlanarKPEnergy}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (u n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy u₀))) :
    Tendsto (fun n ↦ ‖T (u n - u₀)‖ ^ 2 + ‖T u₀‖ ^ 2 - ‖T (u n)‖ ^ 2) atTop (𝓝 0) := by
  have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
    ((InnerProductSpace.toDual ℝ H (T u₀) : H →L[ℝ] ℝ).comp T)
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq] at hlim
  have heq : ∀ n : ℕ, ‖T (u n - u₀)‖ ^ 2 + ‖T u₀‖ ^ 2 - ‖T (u n)‖ ^ 2 =
      2 * (‖T u₀‖ ^ 2 - ⟪T u₀, T (u n)⟫_ℝ) := fun n ↦ by
    rw [map_sub, norm_sub_sq_real, real_inner_comm (T (u n)) (T u₀)]
    ring
  simp_rw [heq]
  have h2 := ((tendsto_const_nhds (x := ‖T u₀‖ ^ 2)).sub hlim).const_mul (2 : ℝ)
  simpa only [sub_self, mul_zero] using h2

/-- **Lemma 3.4** (`\label{C2}`, lines 450--499):
let `2 < q < 10 / 3`, `0 < a`, and `(u n)` be a minimizing sequence in `sphere a` for `upsilon q a`
converging weakly in `PlanarKPEnergy` and pointwise a.e. on `ℝ²` to `u₀ ≠ 0`. Then `u₀ ∈ sphere a`,
`powerEnergy q u₀ = upsilon q a`, and `u n → u₀` strongly in `PlanarKPEnergy` under standard Lean
axioms. -/
theorem minimizing_seq_compact_of_weak_ae {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (ha : 0 < a) {u : ℕ → PlanarKPEnergy} {u₀ : PlanarKPEnergy}
    (hu_sphere : ∀ n, u n ∈ sphere a)
    (hu_min : Tendsto (fun n ↦ powerEnergy q (u n)) atTop (𝓝 (upsilon q a)))
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (u n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy u₀)))
    (hu_ae : ∀ᵐ z ∂(volume : Measure E₂), Tendsto (fun n ↦ (u n).val z) atTop (𝓝 (u₀.val z)))
    (hu₀_ne : u₀ ≠ 0) :
    u₀ ∈ sphere a ∧ powerEnergy q u₀ = upsilon q a ∧ Tendsto u atTop (𝓝 u₀) := by
  -- Step 1: Uniform norm bound on `u n` via Lemma 3.1 coercivity
  obtain ⟨B_energy, hB_energy⟩ := hu_min.bddAbove_range
  obtain ⟨R, hR_pos, hR_coerc⟩ := powerEnergy_coercive_on_sphere hq2 hq10 ha (B_energy + 1)
  have hu_bdd : ∀ n, ‖u n‖ ≤ R := fun n ↦ by
    by_contra! hgt
    have h1 := hR_coerc (u n) (hu_sphere n) hgt.le
    have h2 : powerEnergy q (u n) ≤ B_energy := hB_energy (mem_range_self n)
    linarith
  -- Step 2: Hilbert weak splitting for `val`, `dx`, and `antiderivDy`
  let v : ℕ → PlanarKPEnergy := fun n ↦ u n - u₀
  have hval_sp : Tendsto (fun n ↦ ‖(v n).val‖ ^ 2) atTop (𝓝 (a ^ 2 - ‖u₀.val‖ ^ 2)) := by
    have hsp := (hilbert_clm_weak_split valCLM hu_weak).add_const (a ^ 2 - ‖u₀.val‖ ^ 2)
    rw [zero_add] at hsp
    refine hsp.congr fun n ↦ ?_
    simp only [valCLM_apply, norm_val_of_mem_sphere ha.le (hu_sphere n)]
    dsimp only [v]
    ring
  have hhomo_sp : Tendsto (fun n ↦ homoNormSq (v n) + homoNormSq u₀ - homoNormSq (u n))
      atTop (𝓝 0) := by
    have hsum := (hilbert_clm_weak_split dxCLM hu_weak).add
      (hilbert_clm_weak_split antiderivDyCLM hu_weak)
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    simp only [dxCLM_apply, antiderivDyCLM_apply]
    dsimp only [v]
    rw [homoNormSq_def, homoNormSq_def, homoNormSq_def]
    ring
  -- Step 3: Brezis--Lieb splitting for `L^q`
  have hq0 : 0 < q := by linarith
  have hq6 : q < 6 := by linarith
  obtain ⟨Cq, hCq_pos, hCq⟩ := exists_eLpNorm_val_le_of_two_le_le_six hq2.le hq6.le
  have hbdd_lq : ∃ M' < (⊤ : ℝ≥0∞), ∀ᶠ n in atTop,
      eLpNorm ((u n).val : E₂ → ℝ) (ENNReal.ofReal q) volume ≤ M' :=
    ⟨ENNReal.ofReal (Cq * R), ENNReal.ofReal_lt_top, .of_forall fun n ↦
      (hCq (u n)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hu_bdd n) hCq_pos.le))⟩
  have hbl_q : Tendsto (fun n ↦ (∫ z : E₂, |(v n).val z| ^ q) + (∫ z : E₂, |u₀.val z| ^ q) -
      ∫ z : E₂, |(u n).val z| ^ q) atTop (𝓝 0) := by
    have hlim := tendsto_integral_norm_rpow_sub_ofReal hq0
      (fun n ↦ Lp.aestronglyMeasurable _)
      (memLp_val_of_two_le_le_six hq2.le hq6.le u₀) hu_ae hbdd_lq
    simp only [Real.norm_eq_abs] at hlim
    have hlim' := hlim.congr fun n ↦ by
      have heq_int : (∫ z : E₂, |(u n).val z - u₀.val z| ^ q) = ∫ z : E₂, |(v n).val z| ^ q :=
        integral_congr_ae ((Lp.coeFn_sub (u n).val u₀.val).mono fun z hz ↦ by
          dsimp only [v]; rw [val_sub, hz, Pi.sub_apply])
      rw [heq_int]
    have hsub := (hlim'.sub_const (∫ z : E₂, |u₀.val z| ^ q)).neg
    rw [sub_self, neg_zero] at hsub
    exact hsub.congr fun n ↦ by ring
  have hJ_sp : Tendsto (fun n ↦ powerEnergy q (v n) + powerEnergy q u₀) atTop
      (𝓝 (upsilon q a)) := by
    have hdiff := (hhomo_sp.const_mul (1 / 2 : ℝ)).sub (hbl_q.const_mul (1 / q))
    rw [mul_zero, mul_zero, sub_self] at hdiff
    have hsum := hdiff.add hu_min
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [powerEnergy_def, powerEnergy_def, powerEnergy_def]
    ring
  -- Step 4: Rule out `‖u₀.val‖ < a` via Lemma 3.3 to deduce `u₀ ∈ sphere a`
  let b : ℝ := ‖u₀.val‖
  have hb_pos : 0 < b := norm_pos_iff.mpr fun h0 ↦
    hu₀_ne (val_injective (h0.trans val_zero.symm))
  have hb_sq_le : b ^ 2 ≤ a ^ 2 := by
    have hnn : 0 ≤ a ^ 2 - b ^ 2 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hval_sp (.of_forall fun n ↦ sq_nonneg ‖(v n).val‖)
    linarith
  have hba_le : b ≤ a := by nlinarith
  have hba_eq : b = a := by
    by_contra hne
    have hba_lt : b < a := lt_of_le_of_ne hba_le hne
    have hd_sq_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
    let d : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos_of_pos hd_sq_pos
    have hd_sq : d ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hd_sq_pos.le
    have hda_lt : d < a := by nlinarith [sq_pos_of_pos hb_pos]
    have hdn_lim : Tendsto (fun n ↦ ‖(v n).val‖) atTop (𝓝 d) := by
      have hs := (Real.continuous_sqrt.tendsto (a ^ 2 - b ^ 2)).comp hval_sp
      exact hs.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hdn_mem : ∀ᶠ n in atTop, ‖(v n).val‖ ∈ Ioo 0 a :=
      hdn_lim.eventually (isOpen_Ioo.mem_nhds ⟨hd_pos, hda_lt⟩)
    have hu₀_b : u₀ ∈ sphere b := (mem_sphere_iff_norm_val hb_pos.le).mpr rfl
    have hlow_ev : ∀ᶠ n in atTop,
        (‖(v n).val‖ ^ 2 / a ^ 2) * upsilon q a + upsilon q b ≤
          powerEnergy q (v n) + powerEnergy q u₀ := by
      filter_upwards [hdn_mem] with n ⟨hdn0, hdna⟩
      have hv_dn : v n ∈ sphere ‖(v n).val‖ := (mem_sphere_iff_norm_val hdn0.le).mpr rfl
      have h1 : (‖(v n).val‖ ^ 2 / a ^ 2) * upsilon q a ≤ powerEnergy q (v n) :=
        ((upsilon_strict_subhomog hq2 hq10 hdn0 hdna).1).le.trans
          (upsilon_le_of_mem_sphere hq2 hq10 hdn0 hv_dn)
      have h2 : upsilon q b ≤ powerEnergy q u₀ :=
        upsilon_le_of_mem_sphere hq2 hq10 hb_pos hu₀_b
      exact add_le_add h1 h2
    have hnewine : (d ^ 2 / a ^ 2) * upsilon q a + upsilon q b ≤ upsilon q a := by
      have hlim_le := le_of_tendsto_of_tendsto
        (((hval_sp.div_const (a ^ 2)).mul_const (upsilon q a)).add_const (upsilon q b))
        hJ_sp hlow_ev
      rwa [← hd_sq] at hlim_le
    have hb_sub := (upsilon_strict_subhomog hq2 hq10 hb_pos hba_lt).1
    have hsum_id : (d ^ 2 / a ^ 2) * upsilon q a + (b ^ 2 / a ^ 2) * upsilon q a =
        upsilon q a := by
      calc (d ^ 2 / a ^ 2) * upsilon q a + (b ^ 2 / a ^ 2) * upsilon q a
          = ((d ^ 2 + b ^ 2) / a ^ 2) * upsilon q a := by ring
        _ = upsilon q a := by rw [hd_sq]; field_simp [ha.ne']; ring
    linarith
  have hu₀_sphere : u₀ ∈ sphere a := (mem_sphere_iff_norm_val ha.le).mpr hba_eq
  -- Step 5: Strong convergence `v n → 0` in `L^2`, `L^q`, and `PlanarKPEnergy`
  have hv_val_sq0 : Tendsto (fun n ↦ ‖(v n).val‖ ^ 2) atTop (𝓝 0) := by
    simpa [b, hba_eq] using hval_sp
  have hv_val0 : Tendsto (fun n ↦ ‖(v n).val‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hv_val_sq0
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs
  have hv_lq0 : Tendsto (fun n ↦ ∫ z : E₂, |(v n).val z| ^ q) atTop (𝓝 0) := by
    have hexp_pos : 0 < (1 - gnBeta q) * q := by
      rw [one_sub_gnBeta_mul hq0.ne']; linarith
    have hv_rpow0 : Tendsto (fun n ↦ ‖(v n).val‖ ^ ((1 - gnBeta q) * q)) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 ((1 - gnBeta q) * q)
        (Or.inr hexp_pos.le)).tendsto.comp hv_val0
      rwa [Real.zero_rpow hexp_pos.ne'] at hc
    let Mv : ℝ := R + ‖u₀‖
    have hMv_nn : 0 ≤ Mv := add_nonneg hR_pos.le (norm_nonneg u₀)
    have hv_homo_le : ∀ n, homoNorm (v n) ≤ Mv := fun n ↦ by
      have h1 : homoNorm (v n) ≤ ‖v n‖ := by
        rw [homoNorm_def]
        exact (Real.sqrt_le_left (norm_nonneg _)).mpr (homoNormSq_le_norm_sq _)
      have h2 : ‖v n‖ ≤ Mv := by
        dsimp [v, Mv]
        linarith [norm_sub_le (u n) u₀, hu_bdd n]
      exact h1.trans h2
    have hbound0 : Tendsto
        (fun n ↦ gnConst q * ‖(v n).val‖ ^ ((1 - gnBeta q) * q) * Mv ^ (q * gnBeta q))
        atTop (𝓝 0) := by
      simpa using (hv_rpow0.const_mul (gnConst q)).mul_const (Mv ^ (q * gnBeta q))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound0
      (fun n ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun n ↦ ?_
    refine (gagliardo_nirenberg_homoNorm ⟨hq2.le, hq6.le⟩ (v n)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (homoNorm_nonneg _) (hv_homo_le n) (mul_gnBeta_pos_of_two_lt hq2).le)
      (mul_nonneg (gnConst_pos q).le (Real.rpow_nonneg (norm_nonneg _) _))
  have hhomo_u₀_lim : Tendsto (fun n ↦ (1 / 2 : ℝ) * homoNormSq (v n) + powerEnergy q u₀)
      atTop (𝓝 (upsilon q a)) := by
    have hadd := hJ_sp.add (hv_lq0.const_mul (1 / q))
    rw [mul_zero, add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [powerEnergy_def q (v n)]
    ring
  have hu₀_le_ups : powerEnergy q u₀ ≤ upsilon q a :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hhomo_u₀_lim (.of_forall fun n ↦ by
      have hnn := homoNormSq_nonneg (v n); linarith)
  have hu₀_eq_ups : powerEnergy q u₀ = upsilon q a :=
    le_antisymm hu₀_le_ups (upsilon_le_of_mem_sphere hq2 hq10 ha hu₀_sphere)
  have hhomo_v0 : Tendsto (fun n ↦ homoNormSq (v n)) atTop (𝓝 0) := by
    have h1 := (hhomo_u₀_lim.sub_const (powerEnergy q u₀)).const_mul (2 : ℝ)
    rw [hu₀_eq_ups, sub_self, mul_zero] at h1
    exact h1.congr fun n ↦ by ring
  have hv_norm_sq0 : Tendsto (fun n ↦ ‖v n‖ ^ 2) atTop (𝓝 0) := by
    simpa [← norm_sq_eq_val_add_homoNormSq] using hv_val_sq0.add hhomo_v0
  have hv_norm0 : Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hv_norm_sq0
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), v] using hs
  exact ⟨hu₀_sphere, hu₀_eq_ups, tendsto_iff_norm_sub_tendsto_zero.mpr hv_norm0⟩

/-! ### Theorem 1.1 -/

private lemma sphereDeriv_eq_zero_of_isMinOn_sphere {a : ℝ} (ha : 0 < a) {J : PlanarKPEnergy → ℝ}
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) (hJ : DifferentiableAt ℝ J u)
    (hmin : ∀ w ∈ sphere a, J u ≤ J w) :
    sphereDeriv J u = 0 := by
  ext v
  rw [sphereDeriv_apply, zero_apply]
  have horth : ⟪u.val, v.1.val⟫_ℝ = 0 := mem_sphereTangent_iff.mp v.2
  have hu_norm : ‖u.val‖ = a := norm_val_of_mem_sphere ha.le hu
  let N : ℝ → ℝ := fun t ↦ Real.sqrt (a ^ 2 + t ^ 2 * ‖v.1.val‖ ^ 2)
  have hN_pos : ∀ t : ℝ, 0 < N t := fun t ↦
    Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (by positivity))
  have hN_zero : N 0 = a := by simp [N, Real.sqrt_sq ha.le]
  have hnorm_add : ∀ t : ℝ, ‖(u + t • v.1).val‖ = N t := fun t ↦ by
    have hsq : ‖(u + t • v.1).val‖ ^ 2 = a ^ 2 + t ^ 2 * ‖v.1.val‖ ^ 2 := by
      rw [val_add, val_smul, norm_add_sq_real, hu_norm, inner_smul_right, horth, mul_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (u + t • v.1).val), hsq]
  let γ : ℝ → PlanarKPEnergy := fun t ↦ (a / N t) • (u + t • v.1)
  have hγ_zero : γ 0 = u := by simp [γ, hN_zero, div_self ha.ne']
  have hγ_mem : ∀ t : ℝ, γ t ∈ sphere a := fun t ↦ by
    rw [mem_sphere_iff_norm_val ha.le, val_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ha (hN_pos t)), hnorm_add t, div_mul_cancel₀ _ (hN_pos t).ne']
  have hN_sq_deriv : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2 * ‖v.1.val‖ ^ 2) 0 0 := by
    have ht2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v.1.val‖ ^ 2)).const_add (a ^ 2)
    exact ht2.congr_deriv (by simp)
  have hN_deriv : HasDerivAt N 0 0 :=
    (hN_sq_deriv.sqrt (by positivity : a ^ 2 + (0 : ℝ) ^ 2 * ‖v.1.val‖ ^ 2 ≠ 0)).congr_deriv
      (by simp)
  have hcoef_deriv : HasDerivAt (fun t : ℝ ↦ a / N t) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) a).div hN_deriv (hN_pos 0).ne').congr_deriv (by simp)
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ u + t • v.1) v.1 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add u).congr_deriv (by simp)
  have hγ_deriv : HasDerivAt γ v.1 0 :=
    (hcoef_deriv.smul hlin_deriv).congr_deriv (by simp [hN_zero, div_self ha.ne'])
  have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ J (γ t)) (fderiv ℝ J u v.1) 0 := by
    have hf : HasFDerivAt J (fderiv ℝ J u) (γ 0) := hγ_zero ▸ hJ.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ_deriv
  have hloc : IsLocalMin (fun t : ℝ ↦ J (γ t)) 0 := by
    refine IsMinOn.isLocalMin (s := univ) (fun t _ ↦ ?_) univ_mem
    simpa [hγ_zero] using hmin (γ t) (hγ_mem t)
  rw [← hcomp_deriv.deriv]
  exact hloc.deriv_eq_zero

/-- **Theorem 1.1** (`\label{Th1}`, lines 263--265 & 500--510):
for every `2 < q < 10 / 3` and `a > 0`, problem `\eqref{Equation}` with pure-power nonlinearity
`f(t) = |t| ^ (q - 2) * t` admits a normalized weak solution `(u, λ) ∈ sphere a × ℝ` with `λ < 0`
such that `u` is a normalized ground state achieving `powerEnergy q u = upsilon q a`, proved under
standard Lean axioms. -/
theorem exists_normalized_ground_state_subcritical {q a : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (ha : 0 < a) :
    ∃ (u : PlanarKPEnergy) (lam : ℝ),
      lam < 0 ∧
      IsNormalizedSolution (powerNonlin q) a u lam ∧
      IsNormalizedGroundState (powerNonlin q) (powerEnergy q) a u ∧
      powerEnergy q u = upsilon q a := by
  have hq0 : 0 < q := by linarith
  have hq6 : q < 6 := by linarith
  -- Step 1: Bounded minimizing sequence in `sphere a`
  obtain ⟨u_seq, hu_sphere, hu_min⟩ := exists_minimizing_seq_sphere hq2 hq10 ha
  obtain ⟨B_energy, hB_energy⟩ := hu_min.bddAbove_range
  obtain ⟨M, hM_pos, hM_coerc⟩ := powerEnergy_coercive_on_sphere hq2 hq10 ha (B_energy + 1)
  have hu_bdd : ∀ n, ‖u_seq n‖ ≤ M := fun n ↦ by
    by_contra! hgt
    have h1 := hM_coerc (u_seq n) (hu_sphere n) hgt.le
    have h2 : powerEnergy q (u_seq n) ≤ B_energy := hB_energy (mem_range_self n)
    linarith
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_norm_lpSix_le
  let M' : ℝ := max M (C₆ * M)
  have hu_bdd' : ∀ n, ‖u_seq n‖ ≤ M' := fun n ↦ (hu_bdd n).trans (le_max_left _ _)
  have hu_six : ∀ n, eLpNorm (u_seq n : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal M' := fun n ↦
    (hC₆ (u_seq n)).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hu_bdd n) hC₆_pos.le).trans (le_max_right _ _)))
  -- Step 2: Rule out Lions vanishing via `upsilon_neg` (`\Upsilon_a < 0`)
  have hnot_van : ¬ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : E₂,
      ∫ x in ball z 1, ((u_seq n).val x) ^ 2 ≤ ε := by
    intro hvan
    have he := PaperLib.PlanarKP.tendsto_eLpNorm_val_zero_of_vanishing
      hu_bdd' hu_six one_pos hvan hq2 hq6
    have hlq0 : Tendsto (fun n ↦ ∫ z : E₂, |(u_seq n).val z| ^ q) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ z : E₂, |(u_seq n).val z| ^ q =
          ((eLpNorm (u_seq n : E₂ → ℝ) (ENNReal.ofReal q) volume).toReal) ^ q := fun n ↦ by
        have hm := memLp_val_of_two_le_le_six hq2.le hq6.le (u_seq n)
        rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 hq0)
            ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le, ← one_div]
        have hcon : (∫ z : E₂, ‖(u_seq n : E₂ → ℝ) z‖ ^ q) = ∫ z : E₂, |(u_seq n).val z| ^ q := by
          simp_rw [Real.norm_eq_abs]
        rw [hcon, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
            Real.rpow_nonneg (abs_nonneg _) _) _),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      simp_rw [heq]
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
      rw [ENNReal.toReal_zero] at h0
      have h1 := (Real.continuousAt_rpow_const 0 q (Or.inr hq0.le)).tendsto.comp h0
      rwa [Real.zero_rpow hq0.ne'] at h1
    have hlow_lim : Tendsto (fun n ↦ -(1 / q) * ∫ z : E₂, |(u_seq n).val z| ^ q) atTop (𝓝 0) := by
      simpa using hlq0.const_mul (-(1 / q))
    have hups_nn : 0 ≤ upsilon q a := le_of_tendsto_of_tendsto hlow_lim hu_min
      (.of_forall fun n ↦ by
        dsimp only
        rw [powerEnergy_def]
        linarith [homoNormSq_nonneg (u_seq n)])
    exact not_lt_of_ge hups_nn (upsilon_neg hq2 hq10 ha).2
  -- Step 3: Extract non-vanishing subsequence and translate to unit ball at `0`
  push Not at hnot_van
  obtain ⟨β, hβ_pos, hfreq⟩ := hnot_van
  choose next_n hnext_ge next_z hnext_int using hfreq
  let ψ₀ : ℕ → ℕ := Nat.rec (next_n 0) (fun _ prev ↦ next_n (prev + 1))
  have hψ₀_mono : StrictMono ψ₀ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hnext_ge (ψ₀ n + 1))
  let z_shift : ℕ → E₂ := fun n ↦ next_z (if n = 0 then 0 else ψ₀ (n - 1) + 1)
  have hz_int : ∀ n : ℕ, β < ∫ x in ball (z_shift n) 1, ((u_seq (ψ₀ n)).val x) ^ 2 := fun n ↦ by
    cases n with
    | zero => exact hnext_int 0
    | succ n => exact hnext_int (ψ₀ n + 1)
  let w_seq : ℕ → PlanarKPEnergy := fun n ↦ translate (-z_shift n) (u_seq (ψ₀ n))
  have hw_sphere : ∀ n, w_seq n ∈ sphere a := fun n ↦
    translate_mem_sphere (hu_sphere (ψ₀ n)) (-z_shift n)
  have hw_min : Tendsto (fun n ↦ powerEnergy q (w_seq n)) atTop (𝓝 (upsilon q a)) := by
    simp_rw [w_seq, powerEnergy_translate]
    exact hu_min.comp hψ₀_mono.tendsto_atTop
  have hw_bdd : ∀ n, ‖w_seq n‖ ≤ M' := fun n ↦ by
    rw [norm_translate]; exact hu_bdd' (ψ₀ n)
  have hw_six : ∀ n, eLpNorm (w_seq n : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal M' := fun n ↦ by
    refine (hC₆ (w_seq n)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [norm_translate]
    exact (mul_le_mul_of_nonneg_left (hu_bdd (ψ₀ n)) hC₆_pos.le).trans (le_max_right _ _)
  -- Step 4: Extract weak, local `L^2`, and global a.e. limit `u`
  obtain ⟨u, φ, hφ, hw_weak, hw_loc, hw_ae, -⟩ :=
    exists_subseq_tendsto_lp_restrict_of_mem_bounded ENNReal.ofReal_ne_top w_seq hw_bdd hw_six
  have hu_ne : u ≠ 0 := by
    intro hu0
    have heq_ball : ∀ k : ℕ, ∫ x in ball (0 : E₂) 1, ((w_seq (φ k)).val x) ^ 2 =
        ∫ x in ball (z_shift (φ k)) 1, ((u_seq (ψ₀ (φ k))).val x) ^ 2 := fun k ↦ by
      have hae : (fun x : E₂ ↦ ((w_seq (φ k)).val x) ^ 2) =ᵐ[volume]
          fun x ↦ ((u_seq (ψ₀ (φ k))).val (x + z_shift (φ k))) ^ 2 :=
        (translate_val_ae (-z_shift (φ k)) (u_seq (ψ₀ (φ k)))).mono fun x hx ↦ by
          change ((translate (-z_shift (φ k)) (u_seq (ψ₀ (φ k)))).val x) ^ 2 = _
          dsimp only at hx; rw [hx, sub_neg_eq_add]
      rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun x hx _ ↦ hx)]
      have hpre : (fun x : E₂ ↦ x + z_shift (φ k)) '' ball (0 : E₂) 1 =
          ball (z_shift (φ k)) 1 := by ext x; simp [mem_ball, dist_eq_norm, add_comm]
      have hmp := (measurePreserving_add_right (volume : Measure E₂)
        (z_shift (φ k))).setIntegral_image_emb
        (MeasurableEquiv.addRight (z_shift (φ k))).measurableEmbedding
        (fun x : E₂ ↦ ((u_seq (ψ₀ (φ k))).val x) ^ 2) (ball (0 : E₂) 1)
      rw [hpre] at hmp; exact hmp.symm
    have hl2 := tendsto_integral_rpow_restrict_of_tendsto_eLpNorm (r := 2) le_rfl (by norm_num)
      (hw_loc (ball 0 1) measurableSet_ball isBounded_ball (ENNReal.ofReal 2)
        (ENNReal.one_le_ofReal.mpr (by norm_num)) (by
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)))
    have hl2' : Tendsto (fun k ↦ (∫ x in ball (0 : E₂) 1,
        |(w_seq (φ k)).val x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) atTop (𝓝 0) :=
      hl2.congr fun k ↦ by
        congr 1; refine setIntegral_congr_ae measurableSet_ball ?_
        exact (Lp.coeFn_zero ℝ 2 (volume : Measure E₂)).mono fun x hx _ ↦ by
          rw [hu0, val_zero, hx, Pi.zero_apply, sub_zero]
    have hl2_sq : Tendsto (fun k ↦ ∫ x in ball (0 : E₂) 1, ((w_seq (φ k)).val x) ^ 2)
        atTop (𝓝 0) :=
      (by simpa using hl2'.pow 2 : Tendsto (fun k ↦
          ((∫ x in ball (0 : E₂) 1, |(w_seq (φ k)).val x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2)
          atTop (𝓝 0)).congr fun k ↦ by
        have hnn : 0 ≤ ∫ x in ball (0 : E₂) 1, ((w_seq (φ k)).val x) ^ 2 :=
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by simpa [sq_abs] using hnn)]
        norm_num
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hl2_sq.eventually (gt_mem_nhds hβ_pos))
    have hlt := hK₀ K₀ le_rfl
    rw [heq_ball K₀] at hlt
    linarith [hz_int (φ K₀)]
  -- Step 5: Apply Lemma 3.4 to conclude `u ∈ sphere a` and `powerEnergy q u = upsilon q a`
  have hw_ae_val : ∀ᵐ z ∂(volume : Measure E₂),
      Tendsto (fun k ↦ (w_seq (φ k)).val z) atTop (𝓝 (u.val z)) := by
    simpa only [coe_apply] using hw_ae
  obtain ⟨hu_mem_a, hu_ups, -⟩ := minimizing_seq_compact_of_weak_ae hq2 hq10 ha
    (fun k ↦ hw_sphere (φ k)) (hw_min.comp hφ.tendsto_atTop) hw_weak hw_ae_val hu_ne
  -- Step 6: Optimality `sphereDeriv (powerEnergy q) u = 0`, multiplier `λ < 0`, ground state
  have hJ_diff : DifferentiableAt ℝ (powerEnergy q) u := by
    rw [powerEnergy_eq_kpCombinedFunctional hq2 hq6]
    exact (contDiff_kpCombinedFunctional 1 0 hq2 le_rfl hq6).differentiable one_ne_zero u
  have hcrit : sphereDeriv (powerEnergy q) u = 0 :=
    sphereDeriv_eq_zero_of_isMinOn_sphere ha hu_mem_a hJ_diff fun w hw ↦ by
      rw [hu_ups]; exact upsilon_le_of_mem_sphere hq2 hq10 ha hw
  obtain ⟨lam, hsol⟩ := (sphereDeriv_powerEnergy_eq_zero_iff hq2 hq6 ha hu_mem_a).mp hcrit
  obtain ⟨_, hweak_sol⟩ := (isNormalizedSolution_iff _ _ _ _).mp hsol
  have hweak_c : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lam * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, (1 * |u.val z| ^ (q - 2) * u.val z) * v.val z = 0 := by
    intro v
    simpa only [one_mul, ← powerNonlin_def] using
      (isWeakSolution_iff_dx_antiderivDy (powerNonlin q) u lam).mp hweak_sol v
  have hpoh_rel := pohozaev_lambda_relation_power_of_weak hq2 hq6 hweak_c
  rw [norm_val_of_mem_sphere ha.le hu_mem_a] at hpoh_rel
  have hhomo_pos : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero hu_ne
  have hlam_neg : lam < 0 := by
    have hprod_neg : 3 * (q - 2) * lam * a ^ 2 < 0 := by
      rw [← hpoh_rel]
      exact mul_neg_of_neg_of_pos (by linarith) hhomo_pos
    have hpos_coef : 0 < 3 * (q - 2) * a ^ 2 := mul_pos (by linarith) (sq_pos_of_pos ha)
    nlinarith
  have hground : IsNormalizedGroundState (powerNonlin q) (powerEnergy q) a u :=
    (isNormalizedGroundState_iff _ _ _ _).mpr ⟨⟨lam, hsol⟩, hcrit, fun w hw _ ↦ by
      rw [hu_ups]; exact upsilon_le_of_mem_sphere hq2 hq10 ha hw⟩
  exact ⟨u, lam, hlam_neg, hsol, hground, hu_ups⟩

/-! ### Theorem 1.2: $L^2$-critical threshold at `q = 10 / 3` -/

/-- The explicit Gagliardo--Nirenberg mass threshold `a^* = ((3 / 5) * C_{10/3}) ^ (-3 / 4)` at the
$L^2$-critical KP-II exponent `q = 10 / 3` (Section 3, line 531). -/
def criticalGNThreshold : ℝ :=
  ((3 / 5 : ℝ) * gnConst (10 / 3)) ^ (-(3 / 4 : ℝ))

/-- Definitional unfolding lemma for `criticalGNThreshold`. -/
theorem criticalGNThreshold_def :
    criticalGNThreshold = ((3 / 5 : ℝ) * gnConst (10 / 3)) ^ (-(3 / 4 : ℝ)) := by rfl

/-- Strict positivity `0 < criticalGNThreshold` of the $L^2$-critical mass threshold. -/
theorem criticalGNThreshold_pos : 0 < criticalGNThreshold :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) (gnConst_pos (10 / 3))) _

private lemma criticalGNThreshold_rpow_four_thirds :
    criticalGNThreshold ^ (4 / 3 : ℝ) = ((3 / 5 : ℝ) * gnConst (10 / 3))⁻¹ := by
  have hbase : 0 < (3 / 5 : ℝ) * gnConst (10 / 3) := mul_pos (by norm_num) (gnConst_pos (10 / 3))
  rw [criticalGNThreshold_def, ← Real.rpow_mul hbase.le,
    show -(3 / 4 : ℝ) * (4 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma gagliardo_nirenberg_ten_thirds_sphere {a : ℝ} (ha : 0 ≤ a) {u : PlanarKPEnergy}
    (hu : u ∈ sphere a) :
    (∫ z : E₂, |u.val z| ^ (10 / 3 : ℝ)) ≤
      gnConst (10 / 3) * a ^ (4 / 3 : ℝ) * homoNormSq u := by
  have hmem : (10 / 3 : ℝ) ∈ Icc (2 : ℝ) 6 := by constructor <;> norm_num
  have hgn := gagliardo_nirenberg_of_mem_sphere hmem ha hu
  have hexp1 : (1 - gnBeta (10 / 3)) * (10 / 3 : ℝ) = 4 / 3 := by
    rw [gnBeta_ten_thirds]; norm_num
  have hexp2 : (10 / 3 : ℝ) * gnBeta (10 / 3) = 2 := by
    rw [gnBeta_ten_thirds]; norm_num
  rw [hexp1, hexp2, homoNorm_rpow_two] at hgn
  exact hgn

/-- At `q = 10 / 3`, `\Upsilon_a = 0` for all `0 < a ≤ criticalGNThreshold` (lines 515--531),
proved under standard Lean axioms. -/
theorem upsilon_ten_thirds_eq_zero {a : ℝ} (ha : 0 < a) (hle : a ≤ criticalGNThreshold) :
    upsilon (10 / 3) a = 0 := by
  have hbase : 0 < (3 / 5 : ℝ) * gnConst (10 / 3) := mul_pos (by norm_num) (gnConst_pos (10 / 3))
  have ha_pow : a ^ (4 / 3 : ℝ) ≤ ((3 / 5 : ℝ) * gnConst (10 / 3))⁻¹ :=
    (Real.rpow_le_rpow ha.le hle (by norm_num)).trans_eq criticalGNThreshold_rpow_four_thirds
  have hcoef : (1 / (10 / 3 : ℝ)) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ) ≤ 1 / 2 := by
    calc (1 / (10 / 3 : ℝ)) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ)
        = (1 / 2 : ℝ) * (((3 / 5 : ℝ) * gnConst (10 / 3)) * a ^ (4 / 3 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (((3 / 5 : ℝ) * gnConst (10 / 3)) *
            ((3 / 5 : ℝ) * gnConst (10 / 3))⁻¹) := by gcongr
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hbase.ne', mul_one]
  have hJ_nonneg : ∀ v ∈ sphere a, 0 ≤ powerEnergy (10 / 3) v := fun v hv ↦ by
    have hgn := gagliardo_nirenberg_ten_thirds_sphere ha.le hv
    have hmul : (1 / (10 / 3 : ℝ)) * (∫ z : E₂, |v.val z| ^ (10 / 3 : ℝ)) ≤
        (1 / 2 : ℝ) * homoNormSq v := by
      calc (1 / (10 / 3 : ℝ)) * (∫ z : E₂, |v.val z| ^ (10 / 3 : ℝ))
          ≤ (1 / (10 / 3 : ℝ)) * (gnConst (10 / 3) * a ^ (4 / 3 : ℝ) * homoNormSq v) :=
            mul_le_mul_of_nonneg_left hgn (by norm_num)
        _ = ((1 / (10 / 3 : ℝ)) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ)) * homoNormSq v := by ring
        _ ≤ (1 / 2 : ℝ) * homoNormSq v :=
            mul_le_mul_of_nonneg_right hcoef (homoNormSq_nonneg v)
    rw [powerEnergy_def]
    linarith
  have hbdd : BddBelow (powerEnergy (10 / 3) '' sphere a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hJ_nonneg v hv
  have h0_le : 0 ≤ upsilon (10 / 3) a := by
    rw [upsilon_def]
    refine le_csInf ((sphere_nonempty ha).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hJ_nonneg v hv
  obtain ⟨u, hu⟩ := sphere_nonempty ha
  have hscale_lim : Tendsto (fun t : ℝ ↦ powerEnergy (10 / 3) (kpScale u t)) atBot (𝓝 0) := by
    have heq : ∀ t : ℝ, powerEnergy (10 / 3) (kpScale u t) =
        Real.exp (4 / 3 * t) * powerEnergy (10 / 3) u := fun t ↦ by
      rw [powerEnergy_kpScale (by norm_num) (by norm_num) u t, powerEnergy_def]
      rw [show ((10 / 3 : ℝ) - 2) * t = 4 / 3 * t by ring]
      ring
    simp_rw [heq]
    have he0 : Tendsto (fun t : ℝ ↦ Real.exp (4 / 3 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
    simpa using he0.mul_const (powerEnergy (10 / 3) u)
  have hle_0 : upsilon (10 / 3) a ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hscale_lim (.of_forall fun t ↦ by
      rw [upsilon_def]; exact csInf_le hbdd ⟨kpScale u t, kpScale_mem_sphere hu t, rfl⟩)
  exact le_antisymm hle_0 h0_le

/-- Nonexistence of normalized solutions at `q = 10 / 3` for `0 < a < criticalGNThreshold`
(lines 533--542), proved via the KP-II Pohozaev identity under standard Lean axioms. -/
theorem no_normalized_solution_critical_of_lt {a : ℝ} (ha : 0 < a) (hlt : a < criticalGNThreshold)
    (u : PlanarKPEnergy) (lam : ℝ) :
    ¬ IsNormalizedSolution (powerNonlin (10 / 3)) a u lam := by
  intro hsol
  obtain ⟨hu_mem, hweak⟩ := (isNormalizedSolution_iff _ _ _ _).mp hsol
  have hweak_c : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lam * ⟪u.val, v.val⟫_ℝ -
      ∫ z : E₂, (1 * |u.val z| ^ ((10 / 3 : ℝ) - 2) * u.val z) * v.val z = 0 := by
    intro v
    simpa only [one_mul, ← powerNonlin_def] using
      (isWeakSolution_iff_dx_antiderivDy (powerNonlin (10 / 3)) u lam).mp hweak v
  have hpoh := pohozaev_identity_power_of_weak (p := (10 / 3 : ℝ)) (by norm_num) (by norm_num)
    hweak_c
  have hpoh' : (2 / 3 : ℝ) * homoNormSq u =
      (2 / 5 : ℝ) * ∫ z : E₂, |u.val z| ^ (10 / 3 : ℝ) := by
    rw [hpoh]; ring
  have hgn := gagliardo_nirenberg_ten_thirds_sphere ha.le hu_mem
  have hbase : 0 < (3 / 5 : ℝ) * gnConst (10 / 3) := mul_pos (by norm_num) (gnConst_pos (10 / 3))
  have ha_pow : a ^ (4 / 3 : ℝ) < ((3 / 5 : ℝ) * gnConst (10 / 3))⁻¹ :=
    (Real.rpow_lt_rpow ha.le hlt (by norm_num)).trans_eq criticalGNThreshold_rpow_four_thirds
  have hcoef_lt : (2 / 5 : ℝ) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ) < 2 / 3 := by
    calc (2 / 5 : ℝ) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ)
        = (2 / 3 : ℝ) * (((3 / 5 : ℝ) * gnConst (10 / 3)) * a ^ (4 / 3 : ℝ)) := by ring
      _ < (2 / 3 : ℝ) * (((3 / 5 : ℝ) * gnConst (10 / 3)) *
            ((3 / 5 : ℝ) * gnConst (10 / 3))⁻¹) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ha_pow hbase) (by norm_num)
      _ = 2 / 3 := by rw [mul_inv_cancel₀ hbase.ne', mul_one]
  have hhomo_pos : 0 < homoNormSq u :=
    homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu_mem)
  have hle_gn : (2 / 5 : ℝ) * (∫ z : E₂, |u.val z| ^ (10 / 3 : ℝ)) ≤
      ((2 / 5 : ℝ) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ)) * homoNormSq u := by
    calc (2 / 5 : ℝ) * (∫ z : E₂, |u.val z| ^ (10 / 3 : ℝ))
        ≤ (2 / 5 : ℝ) * (gnConst (10 / 3) * a ^ (4 / 3 : ℝ) * homoNormSq u) :=
          mul_le_mul_of_nonneg_left hgn (by norm_num)
      _ = ((2 / 5 : ℝ) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ)) * homoNormSq u := by ring
  have hlt_homo : ((2 / 5 : ℝ) * gnConst (10 / 3) * a ^ (4 / 3 : ℝ)) * homoNormSq u <
      (2 / 3 : ℝ) * homoNormSq u :=
    mul_lt_mul_of_pos_right hcoef_lt hhomo_pos
  linarith

/-- **Theorem 1.2** (`\label{Th-1}`, lines 266--269 & 514--542):
at the $L^2$-critical exponent `q = 10 / 3`, there exists a mass threshold `aStar > 0` such that
for every `a ∈ (0, aStar]`, `\Upsilon_a = 0` and problem `\eqref{Equation}` has no normalized
solution `(u, λ) ∈ sphere a × ℝ`, proved under standard Lean axioms. -/
theorem exists_mass_threshold_no_solution_critical :
    ∃ aStar : ℝ, 0 < aStar ∧
      ∀ a ∈ Ioc 0 aStar,
        upsilon (10 / 3) a = 0 ∧
        ∀ u lam, ¬ IsNormalizedSolution (powerNonlin (10 / 3)) a u lam := by
  refine ⟨criticalGNThreshold / 2, half_pos criticalGNThreshold_pos, fun a ⟨ha0, ha_le⟩ ↦ ?_⟩
  have ha_lt : a < criticalGNThreshold :=
    ha_le.trans_lt (half_lt_self criticalGNThreshold_pos)
  exact ⟨upsilon_ten_thirds_eq_zero ha0 ha_lt.le, no_normalized_solution_critical_of_lt ha0 ha_lt⟩

/-! ### Joint Non-Vacuity Verification -/

/-- Joint intended-domain non-vacuity witness for **Theorem 1.1** (`q = 3 ∈ (2, 10 / 3)`, `a = 1`)
and **Theorem 1.2** (`q = 10 / 3`) on `TauCeti.PlanarKPEnergy` under standard Lean axioms. -/
theorem subcritical_nonvacuity_witness :
    (∃ (u : PlanarKPEnergy) (lam : ℝ),
      u ≠ 0 ∧ lam < 0 ∧ powerEnergy 3 u < 0 ∧
      IsNormalizedSolution (powerNonlin 3) 1 u lam ∧
      IsNormalizedGroundState (powerNonlin 3) (powerEnergy 3) 1 u ∧
      powerEnergy 3 u = upsilon 3 1) ∧
    ∃ aStar : ℝ, 0 < aStar ∧
      ∀ a ∈ Ioc 0 aStar,
        upsilon (10 / 3) a = 0 ∧
        ∀ u lam, ¬ IsNormalizedSolution (powerNonlin (10 / 3)) a u lam := by
  refine ⟨?_, exists_mass_threshold_no_solution_critical⟩
  obtain ⟨u, lam, hlam, hsol, hground, hups⟩ :=
    exists_normalized_ground_state_subcritical (q := 3) (a := 1) (by norm_num) (by norm_num)
      one_pos
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_pos ((isNormalizedSolution_iff _ _ _ _).mp hsol).1
  have hJ_neg : powerEnergy 3 u < 0 := by
    rw [hups]
    exact (upsilon_neg (q := 3) (a := 1) (by norm_num) (by norm_num) one_pos).2
  exact ⟨u, lam, hu_ne, hlam, hJ_neg, hsol, hground, hups⟩

end Papers.arxiv_2506_04967
