module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16313.BohrEvaluations

/-!
# Derivative Bohr Radii and Conjecture (`arXiv:2503.16313`)

Formalizes the remaining Section 4B results (`main.tex` lines 706–819) of R. S. Khasyanov,
*Area functional and majorant series estimates in the class of bounded functions in the disk*
(`arXiv:2503.16313v1`), under standard Lean axioms:

- **Theorem E (`\label{Th:3}`, `main.tex:706-715`)**: sharp `m`-th derivative Bohr radius
  `bohrRadiusInit id (fun g z ↦ (m ! : ℂ)⁻¹ * iteratedDeriv m g z) m 1 1 a =
    derivBohrRadiusFormula m a`
  under `(1 - 2 a ^ 2 / (m + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 a)` (`1 ≤ m`, `a ∈ (0, 1)`),
  together with the unnormalized `m! ‖f‖_∞` majorant-derivative corollary (`main.tex:712-714`).
- **Theorem E specialization (`m = 1`, `main.tex:717-719`)**:
  `bohrRadiusInit id deriv 1 1 1 a = derivBohrUpperBound a` for `a ∈ (derivBohrThresholdOne, 1)`
  (paired with `not_bohrRadiusInit_deriv_eq_upperBound_at_one` at `a = 1`).
- **Theorem 4 (`\label{BohrDiff}`, `main.tex:725-757`)**:
  `a * derivUravRoot a / (1 + derivUravRoot a) ≤ bohrRadiusInit id deriv 1 1 1 a ≤
    derivBohrUpperBound a`
  for `a ∈ (0, derivBohrThresholdOne]`, together with the intermediate bound `\eqref{qwe}` on
  `[⌊s⌋₊ / (⌊s⌋₊ + 1), (⌊s⌋₊ + 1) / (⌊s⌋₊ + 2)]`.
- **Numerical table comparison at `a = 2 / 5` (`main.tex:780`)**: strict improvement
  `derivBohrLowerBound (2 / 5) < (2 / 5) * derivUravRoot (2 / 5) / (1 + derivUravRoot (2 / 5))`
  together with the `bohrRadiusInit id deriv 1 1 1 (2 / 5)` upper/lower bounds.
- **Conjecture conditional result (`main.tex:814-819`)**: assuming
  `Complex.KhasyanovDerivBohrConjecture`, `bohrRadiusInit id deriv 1 1 1 a = derivBohrUpperBound a`
  for all `a ∈ (derivBohrConjThreshold, 1)`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Theorem E and `m = 1` Specialization (`main.tex:706-719`) -/

section TheoremE

private lemma iteratedDeriv_div_factorial_majorantFun_ofReal_eq (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m (majorantFun f) (r : ℂ))‖ =
      ∑' n : ℕ, (Nat.choose (n + m) m : ℝ) * ‖taylorCoeffZero f (n + m)‖ * r ^ n := by
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [norm_mul, norm_inv, Complex.norm_natCast,
    norm_iteratedDeriv_majorantFun_ofReal_eq m hf hr0 hr1, inv_mul_eq_div, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [mul_assoc (m.factorial : ℝ), mul_assoc (m.factorial : ℝ), mul_div_cancel_left₀ _ hm_ne]

private lemma hadamardShiftOp_derivKernel_eq_inv_factorial_smul_iteratedDeriv (m : ℕ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardShiftOp (derivKernel m) m (-(m : ℤ)) f z =
      (m.factorial : ℂ)⁻¹ * iteratedDeriv m f z := by
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [iteratedDeriv_eq_factorial_smul_hadamardShiftOp m hf hz, derivKernel_def]
  exact (inv_mul_cancel_left₀ hm_ne _).symm

private lemma iteratedDeriv_div_factorial_majorantFun_extremal_moebius (m : ℕ) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (har : a * r < 1) :
    ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f ∧
      BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (id f) = 1 ∧
      ‖taylorCoeffZero f m‖ = a ∧
      ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m (majorantFun f) (r : ℂ))‖ =
        a + (1 / a - a) * (1 / (1 - a * r) ^ (m + 1) - 1) := by
  obtain ⟨f, hf, hbdd, hsup, hfm, hfn⟩ :=
    exists_isAnalyticOrderOnDisc_extremal_moebius m ⟨ha.1.le, ha.2⟩
  have hfm_norm : ‖taylorCoeffZero f m‖ = a := by
    rw [hfm, norm_real, Real.norm_of_nonneg ha.1.le]
  refine ⟨f, hf, hbdd, hsup, hfm_norm, ?_⟩
  rw [iteratedDeriv_div_factorial_majorantFun_ofReal_eq m hf.differentiableOn hr0 hr1]
  have hsum_f :
      Summable (fun n : ℕ ↦ (Nat.choose (n + m) m : ℝ) * ‖taylorCoeffZero f (n + m)‖ * r ^ n) := by
    have hs := (summable_choose_norm_taylorCoeffZero_mul_pow m hf.differentiableOn hr0 hr1).mul_left
      (m.factorial : ℝ)⁻¹
    refine hs.congr fun n ↦ ?_
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [mul_assoc (m.factorial : ℝ), mul_assoc (m.factorial : ℝ), inv_mul_cancel_left₀ hm_ne]
  have hbin := hasSum_choose_add_mul_pow m (mul_nonneg ha.1.le hr0) har
  have htail_bin : HasSum (fun k : ℕ ↦ (Nat.choose (k + 1 + m) m : ℝ) * (a * r) ^ (k + 1))
      (1 / (1 - a * r) ^ (m + 1) - 1) := by
    have hs := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
      (Nat.choose (k + m) m : ℝ) * (a * r) ^ k) 1).mpr hbin
    simpa only [Finset.sum_range_one, Nat.zero_add, Nat.choose_self, Nat.cast_one, pow_zero,
      mul_one] using hs
  have htail :
      HasSum (fun k : ℕ ↦ (Nat.choose (k + 1 + m) m : ℝ) * ‖taylorCoeffZero f (k + 1 + m)‖ *
        r ^ (k + 1)) ((1 / a - a) * (1 / (1 - a * r) ^ (m + 1) - 1)) := by
    refine (htail_bin.mul_left (1 / a - a)).congr_fun fun k ↦ ?_
    have hk := hfn k
    rw [show k + m + 1 = k + 1 + m by omega] at hk
    rw [hk, mul_pow, pow_succ a k]
    field_simp [ha.1.ne']
  rw [hsum_f.tsum_eq_zero_add, Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, hfm_norm,
    pow_zero, mul_one, htail.tsum_eq]

private lemma iteratedDeriv_div_factorial_majorantFun_norm_le_unit {m : ℕ} {g : ℂ → ℂ}
    (hg : IsAnalyticOrderOnDisc m 1 g) (hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m (majorantFun g) (r : ℂ))‖ ≤
      1 / (1 - r) ^ (m + 1) := by
  obtain ⟨hsh_diff, hsh_coeff, hsh_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hg hg_le
  have hcoeff_le : ∀ n : ℕ, ‖taylorCoeffZero g (n + m)‖ ≤ 1 := fun n ↦ by
    rw [← hsh_coeff n]
    rcases n with _ | k
    · rw [taylorCoeffZero_zero]; exact hsh_le 0 (mem_ball_self one_pos)
    · have hmaps : Set.MapsTo (shiftOp m (-(m : ℤ)) g) (Metric.ball (0 : ℂ) 1)
          (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦ mem_closedBall_zero_iff.mpr (hsh_le z hz)
      exact (norm_taylorCoeffZero_le_one_sub_norm_sq hsh_diff hmaps (Nat.succ_pos k)).trans
        (sub_le_self 1 (sq_nonneg _))
  have hsum_g :
      Summable (fun n : ℕ ↦ (Nat.choose (n + m) m : ℝ) * ‖taylorCoeffZero g (n + m)‖ * r ^ n) := by
    have hs := (summable_choose_norm_taylorCoeffZero_mul_pow m hg.differentiableOn hr0 hr1).mul_left
      (m.factorial : ℝ)⁻¹
    refine hs.congr fun n ↦ ?_
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [mul_assoc (m.factorial : ℝ), mul_assoc (m.factorial : ℝ), inv_mul_cancel_left₀ hm_ne]
  have hbin := hasSum_choose_add_mul_pow m hr0 hr1
  rw [iteratedDeriv_div_factorial_majorantFun_ofReal_eq m hg.differentiableOn hr0 hr1,
    ← hbin.tsum_eq]
  refine hsum_g.tsum_le_tsum (fun n ↦ ?_) hbin.summable
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hcoeff_le n))
      (pow_nonneg hr0 n)

private lemma bohrBombieriInit_iteratedDeriv_div_factorial_eq {m : ℕ} (hm : 1 ≤ m) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiv_le : r / a ≤ weightRatioInf (fun n : ℕ ↦ (Nat.choose n m : ℝ)) (m + 1)) :
    let T₂ : (ℂ → ℂ) → (ℂ → ℂ) := fun g z ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m g z
    bohrBombieriInit id T₂ m 1 r a = a + (1 / a - a) * (1 / (1 - a * r) ^ (m + 1) - 1) ∧
      BddAbove { q : ℝ | ∃ ψ : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 ψ ∧
        BddAbove (norm '' (id ψ '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (id ψ) ∧
        ‖taylorCoeffZero ψ m‖ = a * discSupNorm (id ψ) ∧
        q = ‖T₂ (majorantFun ψ) (r : ℂ)‖ / discSupNorm (id ψ) } := by
  intro T₂
  have hrat_le : r / a ≤ 2 / ((m : ℝ) + 2) := (weightRatioInf_choose m) ▸ hdiv_le
  have hr_lt_a : r < a := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hlt1 : (2 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact (div_lt_one ha.1).mp (hrat_le.trans_lt hlt1)
  have har : a * r < 1 := by nlinarith [ha.1, ha.2, hr0, hr_lt_a]
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hcongr_bb : bohrBombieriInit id T₂ m 1 r a =
      bohrBombieriInit id (hadamardShiftOp (derivKernel m) m (-(m : ℤ))) m 1 r a := by
    rw [bohrBombieriInit_def, bohrBombieriInit_def]; congr 1; ext q
    refine exists_congr fun ψ ↦ and_congr_right fun hψ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [hadamardShiftOp_derivKernel_eq_inv_factorial_smul_iteratedDeriv m
      (hψ.majorantFun one_pos).differentiableOn hr_ball]
  have hc_pos_eq : ∀ n, m ≤ n →
      0 < (Nat.choose n m : ℝ) ∧ taylorCoeffZero (derivKernel m) n = ((Nat.choose n m : ℝ) : ℂ) :=
    fun n hn ↦ ⟨Nat.cast_pos.mpr (Nat.choose_pos hn), by
      rw [taylorCoeffZero_derivKernel, ite_eq_left_iff.mpr fun h ↦ absurd hn h]; norm_cast⟩
  have hbb_eval := bohrBombieriInit_hadamardShiftOp_eq_of_le_weightRatioInf (m := m) (l := -(m : ℤ))
    (by omega) one_pos (isAnalyticOrderOnDisc_derivKernel m) hc_pos_eq hr0 hr_lt_a ha.2.le hr1
    hdiv_le
  have hre_kern : (derivKernel m (((a * r : ℝ) : ℂ))).re = (a * r) ^ m / (1 - a * r) ^ (m + 1) :=
    derivKernel_ofReal_re m
  have hbb_val : bohrBombieriInit id T₂ m 1 r a =
      a + (1 / a - a) * (1 / (1 - a * r) ^ (m + 1) - 1) := by
    rw [hcongr_bb, hbb_eval, hre_kern]
    simp only [add_neg_cancel, Int.toNat_zero, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
    have ha_pow : a ^ m ≠ 0 := pow_ne_zero m ha.1.ne'
    rcases eq_or_ne r 0 with rfl | hr_ne
    · have hzm : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
      have hzpow : (0 : ℝ) ^ (-(m : ℤ)) = 0 := zero_zpow _ (by omega)
      simp [hzm, hzpow]
    · have har_pow : (a * r) ^ m = a ^ m * r ^ m := mul_pow a r m
      have h1ar_ne : (1 - a * r) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr har.ne')
      rw [show -(m : ℤ) = -((m : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        har_pow]
      have hm_pow : r ^ m ≠ 0 := pow_ne_zero m hr_ne
      field_simp [ha.1.ne', ha_pow, hm_pow, h1ar_ne]
  refine ⟨hbb_val, ⟨1 / (1 - r) ^ (m + 1), ?_⟩⟩
  rintro _ ⟨ψ, hψ, hψb, hψ_pos, _, rfl⟩
  dsimp only [id_eq] at hψb hψ_pos ⊢
  let g : ℂ → ℂ := fun z ↦ (discSupNorm ψ : ℂ)⁻¹ * ψ z
  have hg_diff : IsAnalyticOrderOnDisc m 1 g := hψ.const_mul _
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hψ_pos.le, inv_mul_le_iff₀ hψ_pos,
      mul_one]
    exact norm_le_discSupNorm hψb hz
  have hmaj_scale : majorantFun g = fun z ↦ ((discSupNorm ψ : ℝ)⁻¹ : ℂ) * majorantFun ψ z := by
    ext z; dsimp only [g]
    rw [majorantFun_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hψ_pos.le, ofReal_inv]
  have hiter_scale : iteratedDeriv m (majorantFun g) (r : ℂ) =
      ((discSupNorm ψ : ℝ)⁻¹ : ℂ) * iteratedDeriv m (majorantFun ψ) (r : ℂ) := by
    rw [hmaj_scale, iteratedDeriv_const_mul_field]
  have hdiv_eq : ‖T₂ (majorantFun ψ) (r : ℂ)‖ / discSupNorm ψ = ‖T₂ (majorantFun g) (r : ℂ)‖ := by
    dsimp only [T₂]
    rw [hiter_scale, mul_left_comm ((m.factorial : ℂ)⁻¹), norm_mul ((discSupNorm ψ : ℂ)⁻¹),
      norm_inv, norm_real, Real.norm_of_nonneg hψ_pos.le, inv_mul_eq_div, div_eq_inv_mul]
  rw [hdiv_eq]
  exact iteratedDeriv_div_factorial_majorantFun_norm_le_unit hg_diff hg_le hr0 hr1

private lemma iteratedDeriv_div_factorial_majorantFun_norm_le {m : ℕ} (hm : 1 ≤ m) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r)
    (hr_le : r ≤ derivBohrRadiusFormula m a)
    (hcond : (1 - 2 * a ^ 2 / ((m : ℝ) + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 * a))
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m 1 f)
    (hfb : BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1))) (hpos : 0 < discSupNorm (id f))
    (ha_eq : ‖taylorCoeffZero f m‖ = a * discSupNorm (id f)) :
    ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m (majorantFun f) (r : ℂ))‖ / discSupNorm (id f) ≤ 1 := by
  have har : a * r < 1 :=
    (mul_le_mul_of_nonneg_left hr_le ha.1.le).trans_lt
      (mul_derivBohrRadiusFormula_lt_one m ha.1)
  have hdiv_le : r / a ≤ weightRatioInf (fun n : ℕ ↦ (Nat.choose n m : ℝ)) (m + 1) := by
    rw [weightRatioInf_choose]
    exact ((div_le_div_iff_of_pos_right ha.1).mpr hr_le).trans
      ((derivBohrRadiusFormula_div_le_iff hm ha.1 ha.2).mpr hcond)
  have hrat_le : r / a ≤ 2 / ((m : ℝ) + 2) := (weightRatioInf_choose m) ▸ hdiv_le
  have hr_lt_a : r < a := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hlt1 : (2 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact (div_lt_one ha.1).mp (hrat_le.trans_lt hlt1)
  have hr1 : r < 1 := hr_lt_a.trans ha.2
  obtain ⟨hbb_val, hbdd⟩ := bohrBombieriInit_iteratedDeriv_div_factorial_eq hm ha hr0 hr1 hdiv_le
  refine (le_csSup hbdd ⟨f, hf, hfb, hpos, ha_eq, rfl⟩).trans ?_
  rw [← bohrBombieriInit_def (T₂ := fun g z ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m g z),
    hbb_val, derivBohrMajorantExpr_le_one_iff ha.1 ha.2 har]
  exact hr_le

/-- **Theorem E (`\label{Th:3}`, `main.tex:706-711`)**: if `1 ≤ m`, `a ∈ (0, 1)`, and
`(1 - 2 * a ^ 2 / (m + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 * a)`, then the `m`-th derivative Bohr
radius on `H_m(𝔻)` equals `derivBohrRadiusFormula m a`. -/
theorem bohrRadiusInit_iteratedDeriv_div_factorial_eq {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : (1 - 2 * a ^ 2 / ((m : ℝ) + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 * a)) :
    bohrRadiusInit id (fun g z ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m g z) m 1 1 a =
      derivBohrRadiusFormula m a := by
  let T₂ : (ℂ → ℂ) → (ℂ → ℂ) := fun g z ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m g z
  have hR_pos : 0 < derivBohrRadiusFormula m a := derivBohrRadiusFormula_pos m ha.1
  have hR_lt1 : derivBohrRadiusFormula m a < 1 := by
    rw [derivBohrRadiusFormula_apply, div_lt_one ha.1]
    have h1ma_pow : (1 - a) ^ (m + 1) ≤ (1 - a) ^ 2 :=
      pow_le_pow_of_le_one (sub_nonneg.mpr ha.2.le) (sub_le_self _ ha.1.le) (by omega)
    have hsq_lt : (1 - a) ^ 2 < (1 + a) / (1 + 2 * a) := by
      rw [lt_div_iff₀ (by linarith [ha.1])]
      have hdiff : (1 + a) - (1 - a) ^ 2 * (1 + 2 * a) = a ^ 2 * (3 - 2 * a) + a := by ring
      have hpos : 0 < a ^ 2 * (3 - 2 * a) + a := by nlinarith [ha.1, ha.2]
      linarith
    have hlt_pow : (1 - a) ^ (m + 1) < (1 + a) / (1 + 2 * a) := h1ma_pow.trans_lt hsq_lt
    have hq_nn : 0 ≤ (1 + a) / (1 + 2 * a) := div_nonneg (by linarith [ha.1]) (by linarith [ha.1])
    have hrpow : 1 - a < ((1 + a) / (1 + 2 * a)) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
      have hpow_lt : (1 - a) ^ (m + 1) <
          (((1 + a) / (1 + 2 * a)) ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) := by
        rw [← Real.rpow_natCast (((1 + a) / (1 + 2 * a)) ^ ((1 : ℝ) / ((m : ℝ) + 1))) (m + 1),
          ← Real.rpow_mul hq_nn,
          show (1 : ℝ) / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 from by
            push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)],
          Real.rpow_one]
        exact hlt_pow
      exact (pow_lt_pow_iff_left₀ (sub_nonneg.mpr ha.2.le) (Real.rpow_nonneg hq_nn _)
        (Nat.succ_ne_zero m)).mp hpow_lt
    linarith
  have hlo : derivBohrRadiusFormula m a ≤ bohrRadiusInit id T₂ m 1 1 a :=
    le_bohrRadiusInit_of_bohrBombieriInit_le id T₂ m 1 1 a (derivBohrRadiusFormula m a)
      ⟨hR_pos.le, hR_lt1⟩ fun r hr _ hf hfb hpos ha_eq ↦
        iteratedDeriv_div_factorial_majorantFun_norm_le hm ha hr.1 hr.2 hcond hf hfb hpos ha_eq
  have ha_ub_lt : a * derivBohrRadiusFormula m a < 1 :=
    mul_derivBohrRadiusFormula_lt_one m ha.1
  have hmin_gt : derivBohrRadiusFormula m a < min 1 (1 / a) :=
    lt_min hR_lt1 ((lt_div_iff₀' ha.1).mpr ha_ub_lt)
  have hhi : bohrRadiusInit id T₂ m 1 1 a ≤ derivBohrRadiusFormula m a := by
    refine ge_of_tendsto (continuous_id.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] derivBohrRadiusFormula m a ≤ 𝓝 (derivBohrRadiusFormula m a))) ?_
    filter_upwards [Ioo_mem_nhdsGT hmin_gt] with r ⟨hr_lo, hr_hi⟩
    have hr0 : 0 ≤ r := hR_pos.le.trans hr_lo.le
    have hr1 : r < 1 := hr_hi.trans_le (min_le_left _ _)
    have har : a * r < 1 := (lt_div_iff₀' ha.1).mp (hr_hi.trans_le (min_le_right _ _))
    obtain ⟨f, hf, hbdd, hsup, hfm, hval⟩ :=
      iteratedDeriv_div_factorial_majorantFun_extremal_moebius m ha hr0 hr1 har
    have hlt1 : 1 < ‖T₂ (majorantFun f) (r : ℂ)‖ := by
      dsimp only [T₂]
      rw [hval, one_lt_derivBohrMajorantExpr_iff ha.1 ha.2 har]
      exact hr_lo
    rw [bohrRadiusInit_def]
    refine Real.sSup_le (fun R hR ↦ ?_) hr0
    by_contra hltR; push Not at hltR
    have hbad := hR.2 r ⟨hr0, hltR.le⟩ f hf hbdd (by rw [hsup]; exact zero_lt_one)
      (by rw [hfm, hsup, mul_one])
    rw [hsup] at hbad; linarith
  exact le_antisymm hhi hlo

/-- **Theorem E, unnormalized derivative corollary (`main.tex:712-714`)**: if `1 ≤ m`,
`a ∈ (0, 1)` satisfies `(1 - 2 * a ^ 2 / (m + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 * a)`, and
`f ∈ H_m(𝔻)` is bounded with `‖taylorCoeffZero f m‖ = a * discSupNorm f`, then
`‖iteratedDeriv m (majorantFun f) r‖ ≤ m! * discSupNorm f` for all
`r ∈ [0, derivBohrRadiusFormula m a]`. -/
theorem norm_iteratedDeriv_majorantFun_le_factorial_mul_discSupNorm {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : (1 - 2 * a ^ 2 / ((m : ℝ) + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 * a))
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m 1 f)
    (hfb : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    (ha_eq : ‖taylorCoeffZero f m‖ = a * discSupNorm f)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (derivBohrRadiusFormula m a)) :
    ‖iteratedDeriv m (majorantFun f) (r : ℂ)‖ ≤ (m.factorial : ℝ) * discSupNorm f := by
  have hr1 : r < 1 := by
    have hdiv_le := (derivBohrRadiusFormula_div_le_iff hm ha.1 ha.2).mpr hcond
    have hr_div : r / a ≤ 2 / ((m : ℝ) + 2) :=
      ((div_le_div_iff_of_pos_right ha.1).mpr hr.2).trans hdiv_le
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hlt1 : (2 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ((div_lt_one ha.1).mp (hr_div.trans_lt hlt1)).trans ha.2
  rcases eq_or_lt_of_le (discSupNorm_nonneg f) with hM0 | hM_pos
  · have hf0 : ∀ n : ℕ, taylorCoeffZero f n = 0 := fun n ↦ by
      have hfz : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 := fun z hz ↦
        norm_eq_zero.mp (le_antisymm ((norm_le_discSupNorm hfb hz).trans hM0.symm.le)
          (norm_nonneg _))
      rw [taylorCoeffZero_def, (Set.EqOn.eventuallyEq_of_mem (f := f) (g := fun _ ↦ 0)
        (fun z hz ↦ hfz z hz) (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq,
        iteratedDeriv_const]
      simp [zero_div]
    rw [norm_iteratedDeriv_majorantFun_ofReal_eq m hf.differentiableOn hr.1 hr1]
    simp [hf0, ← hM0]
  · have hbound := iteratedDeriv_div_factorial_majorantFun_norm_le hm ha hr.1 hr.2 hcond hf
      (by simpa [id_eq] using hfb) (by simpa [id_eq] using hM_pos)
      (by simpa [id_eq] using ha_eq)
    have hm_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    dsimp only [id_eq] at hbound
    rw [norm_mul ((m.factorial : ℂ)⁻¹), norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_div,
      div_le_one (mul_pos hm_pos hM_pos)] at hbound
    exact hbound

/-- **Theorem E, `m = 1` specialization (`main.tex:717-719`)**:
for `a ∈ (derivBohrThresholdOne, 1)`,
`bohrRadiusInit id deriv 1 1 1 a = derivBohrUpperBound a`.
(The `a = 1` endpoint fails and is refuted by `not_bohrRadiusInit_deriv_eq_upperBound_at_one`.) -/
theorem bohrRadiusInit_deriv_eq_upperBound_of_threshold_lt {a : ℝ}
    (ha : a ∈ Set.Ioo derivBohrThresholdOne 1) :
    bohrRadiusInit id deriv 1 1 1 a = derivBohrUpperBound a := by
  have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨derivBohrThresholdOne_mem_Ioo.1.trans ha.1, ha.2⟩
  have hcond : (1 - 2 * a ^ 2 / ((1 : ℕ) + 2 : ℝ)) ^ (1 + 1) ≤ (1 + a) / (1 + 2 * a) := by
    rw [show (1 : ℕ) + 1 = 2 by omega, show (2 : ℝ) * a ^ 2 / ((1 : ℕ) + 2 : ℝ) =
      2 / 3 * a ^ 2 by ring]
    exact (sq_sub_le_iff_le_derivBohrThresholdOne ha01).mpr ha.1.le
  have hcongr : bohrRadiusInit id deriv 1 1 1 a =
      bohrRadiusInit id (fun g z ↦ ((1 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv 1 g z) 1 1 1 a := by
    rw [bohrRadiusInit_def, bohrRadiusInit_def]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]
  rw [hcongr, bohrRadiusInit_iteratedDeriv_div_factorial_eq le_rfl ha01 hcond,
    derivBohrRadiusFormula_one]

end TheoremE

/-! ### 2. Theorem 4, `\eqref{qwe}`, Table Comparison, and Conjecture -/

section Theorem4AndConjecture

private lemma floor_div_le_self_div_and_lt {s : ℝ} (hs : 2 ≤ s) :
    ((Nat.floor s : ℕ) : ℝ) / ((Nat.floor s : ℕ) + 1 : ℝ) ≤ s / (s + 1) ∧
      s / (s + 1) < (((Nat.floor s : ℕ) : ℝ) + 1) / (((Nat.floor s : ℕ) : ℝ) + 2) := by
  set k : ℕ := Nat.floor s
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast Nat.le_floor (by exact_mod_cast hs)
  have hk_le : (k : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hs_lt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
  refine ⟨(div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith),
    (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)⟩

private lemma deriv_qwe_cond0 {s_th : ℕ} (hs : 2 ≤ s_th) {x : ℝ}
    (hx_lo : (s_th : ℝ) / ((s_th : ℝ) + 1) ≤ x) :
    ∀ n : ℕ, 1 ≤ n → n < s_th →
      (1 + 1 : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * x ^ n ∧
        ((n + 1 : ℕ) : ℝ) * x ^ n ≤ ((1 + s_th : ℕ) : ℝ) * x ^ s_th := by
  have hs_pos : (0 : ℝ) < s_th := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hs_pos (by linarith)) hx_lo
  have hstep : ∀ k : ℕ, 1 ≤ k → k < s_th →
      ((k + 1 : ℕ) : ℝ) * x ^ k ≤ ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) := by
    intro k hk1 hks
    have hdiv : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ x := by
      refine le_trans ?_ hx_lo
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk_le : (k : ℝ) + 1 ≤ (s_th : ℝ) := by exact_mod_cast hks
      push_cast; nlinarith
    have hmul : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * x := by
      simpa only [mul_comm x] using
        (div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))).mp hdiv
    calc ((k + 1 : ℕ) : ℝ) * x ^ k ≤ (((k + 2 : ℕ) : ℝ) * x) * x ^ k :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hx_pos.le k)
      _ = ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) := by rw [pow_succ']; ring
  have hchain : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ s_th →
      ((a + 1 : ℕ) : ℝ) * x ^ a ≤ ((b + 1 : ℕ) : ℝ) * x ^ b := by
    intro a b ha1 hab hbs
    induction hab with
    | refl => exact le_rfl
    | @step m ham ih => exact (ih (by omega)).trans (hstep m (ha1.trans ham) (by omega))
  intro n hn1 hns
  refine ⟨?_, ?_⟩
  · have h := hchain le_rfl hn1 hns.le
    simpa only [show ((1 + 1 : ℕ) : ℝ) = (1 + 1 : ℝ) by norm_num, pow_one] using h
  · have h := hchain hn1 hns.le le_rfl
    simpa only [add_comm s_th 1] using h

/-- **Intermediate estimate `\eqref{qwe}` (`main.tex:748-754`)**: for
`a ∈ (0, derivBohrThresholdOne]` and
`r / a ∈ [⌊s⌋₊ / (⌊s⌋₊ + 1), (⌊s⌋₊ + 1) / (⌊s⌋₊ + 2)]` (`s := derivUravRoot a`, `r < a`),
`bohrBombieriInit id deriv 1 1 r a ≤
  a + √(((⌊s⌋₊ + 1) / 2) * (r / a) ^ (⌊s⌋₊ - 1)) * (1 / a - a) * (1 / (1 - a * r) ^ 2 - 1)`. -/
theorem bohrBombieriInit_deriv_le_qwe {a r : ℝ} (ha0 : 0 < a) (ha1 : a ≤ derivBohrThresholdOne)
    (hr0 : 0 ≤ r) (hra : r < a)
    (hr_mem : r / a ∈ Set.Icc
      ((Nat.floor (derivUravRoot a) : ℝ) / ((Nat.floor (derivUravRoot a) : ℝ) + 1))
      (((Nat.floor (derivUravRoot a) : ℝ) + 1) / ((Nat.floor (derivUravRoot a) : ℝ) + 2))) :
    let s_th : ℕ := Nat.floor (derivUravRoot a)
    bohrBombieriInit id deriv 1 1 r a ≤
      a + Real.sqrt (((s_th + 1 : ℕ) : ℝ) / 2 * (r / a) ^ (s_th - 1)) *
        (1 / a - a) * (1 / (1 - a * r) ^ 2 - 1) := by
  intro s_th
  have ha_lt1 : a < 1 := ha1.trans_lt derivBohrThresholdOne_mem_Ioo.2
  have hs_spec := derivUravRoot_spec ha0 ha1
  have hs_ge : 2 ≤ s_th := Nat.le_floor (by exact_mod_cast hs_spec.1)
  have hr1 : r < 1 := hra.trans ha_lt1
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hcongr_bb : bohrBombieriInit id deriv 1 1 r a =
      bohrBombieriInit id (hadamardShiftOp (derivKernel 1) 1 (-(1 : ℤ))) 1 1 r a := by
    rw [bohrBombieriInit_def, bohrBombieriInit_def]; congr 1; ext q
    refine exists_congr fun ψ ↦ and_congr_right fun hψ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hder := hadamardShiftOp_derivKernel_eq_inv_factorial_smul_iteratedDeriv 1
      (hψ.majorantFun one_pos).differentiableOn hr_ball
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one] at hder
    rw [← hder]
  let c : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hc_pos_eq : ∀ n, 1 ≤ n → 0 < c n ∧ taylorCoeffZero (derivKernel 1) n = (c n : ℂ) :=
    fun n hn ↦ ⟨Nat.cast_pos.mpr hn, by
      dsimp only [c]
      rw [taylorCoeffZero_derivKernel, ite_eq_left_iff.mpr fun h ↦ absurd hn h,
        Nat.choose_one_right]
      norm_cast⟩
  have hratio_lo : weightRatioInf c (s_th + 1 - 1) = (s_th : ℝ) / ((s_th : ℝ) + 1) := by
    rw [show s_th + 1 - 1 = s_th by omega, weightRatioInf_natCast]; push_cast; rfl
  have hratio_hi : weightRatioInf c (s_th + 1) = ((s_th : ℝ) + 1) / ((s_th : ℝ) + 2) := by
    rw [weightRatioInf_natCast]; push_cast; ring_nf
  have hmem_c : r / a ∈ Set.Icc (weightRatioInf c (s_th + 1 - 1)) (weightRatioInf c (s_th + 1)) :=
    ⟨hratio_lo ▸ hr_mem.1, hratio_hi ▸ hr_mem.2⟩
  have hcond := deriv_qwe_cond0 hs_ge hr_mem.1
  have hcond_c : ∀ n, 1 ≤ n → n < s_th →
      c (1 + 1) * (r / a) ≤ c (n + 1) * (r / a) ^ n ∧
        c (n + 1) * (r / a) ^ n ≤ c (1 + s_th) * (r / a) ^ s_th := fun n hn hns ↦ by
    dsimp only [c]
    have h := hcond n hn hns
    norm_cast at h ⊢
  obtain ⟨_, hth_hi⟩ := bohrBombieriInit_hadamardShiftOp_le_and_ge
    (m := 1) (s := s_th) (l := -(1 : ℤ)) hs_ge (by omega) one_pos
    (isAnalyticOrderOnDisc_derivKernel 1) (by dsimp only [c]; norm_num)
    (hc_pos_eq 1 le_rfl).2 (fun n hn ↦ hc_pos_eq n (by omega)) hr0 hra ha_lt1.le hr1 hcond_c
    hmem_c
  rw [← hcongr_bb] at hth_hi
  have hre_kern : (derivKernel 1 (((a * r : ℝ) : ℂ))).re = (a * r) ^ 1 / (1 - a * r) ^ 2 :=
    derivKernel_ofReal_re 1
  have har1 : a * r < 1 := by nlinarith [ha0, ha_lt1, hr0, hra]
  have h1ar : 1 - a * r ≠ 0 := sub_ne_zero.mpr har1.ne'
  have hr_pos : 0 < r := by
    have hs_pos : (0 : ℝ) < (s_th : ℝ) / ((s_th : ℝ) + 1) := by positivity
    exact (div_pos_iff_of_pos_right ha0).mp (hs_pos.trans_le hr_mem.1)
  have hlead_eq : r ^ (((1 : ℕ) : ℤ) + -(1 : ℤ)).toNat * c 1 * a = a := by
    simp [c]
  have htail_eq : (1 / a - a) * a ^ (-((1 : ℕ) : ℤ)) * r ^ (-(1 : ℤ)) *
      ((derivKernel 1 (((a * r : ℝ) : ℂ))).re - c 1 * (a * r) ^ 1) =
      (1 / a - a) * (1 / (1 - a * r) ^ 2 - 1) := by
    rw [hre_kern]
    dsimp only [c]
    rw [show -((1 : ℕ) : ℤ) = (-1 : ℤ) by rfl, zpow_neg_one, zpow_neg_one, pow_one, Nat.cast_one,
      one_mul]
    field_simp [ha0.ne', hr_pos.ne', h1ar]
  have hcoeff_eq : c (1 + s_th) / c (1 + 1) = ((s_th + 1 : ℕ) : ℝ) / 2 := by
    dsimp only [c]; push_cast; ring
  rw [hlead_eq, htail_eq, hcoeff_eq] at hth_hi
  linarith [hth_hi]

/-- **Theorem 4 (`\label{BohrDiff}`, `main.tex:725-733`)**: for `a ∈ (0, derivBohrThresholdOne]`,
`a * derivUravRoot a / (1 + derivUravRoot a) ≤ bohrRadiusInit id deriv 1 1 1 a ≤
  derivBohrUpperBound a`.
(At `a = 0`, `bohrRadiusInit_id_one_deriv_zero_le_half` proves `R_{id₁ → ∂}(0) ≤ 1 / 2`, matching
the continuous limit of `derivBohrUpperBound a` as `a → 0⁺`.) -/
theorem bohrRadiusInit_deriv_mem_Icc_of_le_threshold {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ derivBohrThresholdOne) :
    a * derivUravRoot a / (1 + derivUravRoot a) ≤ bohrRadiusInit id deriv 1 1 1 a ∧
      bohrRadiusInit id deriv 1 1 1 a ≤ derivBohrUpperBound a := by
  have ha_lt1 : a < 1 := ha1.trans_lt derivBohrThresholdOne_mem_Ioo.2
  refine ⟨?_, bohrRadiusInit_le_derivBohrUpperBound ⟨ha0, ha_lt1⟩⟩
  set s := derivUravRoot a
  set R := a * s / (1 + s)
  have hs_spec := derivUravRoot_spec ha0 ha1
  have hs2 : 2 ≤ s := hs_spec.1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_lt_a : R < a := by
    dsimp only [R]
    rw [mul_div_assoc]
    exact mul_lt_of_lt_one_right ha0 ((div_lt_one (by linarith)).mpr (by linarith))
  have hR_lt1 : R < 1 := hR_lt_a.trans ha_lt1
  have hR_div : R / a = s / (s + 1) := by
    dsimp only [R]; field_simp [ha0.ne', (by linarith : 1 + s ≠ 0)]; ring
  have hs_div_mem := floor_div_le_self_div_and_lt hs2
  have hqwe := bohrBombieriInit_deriv_le_qwe ha0 ha1 hR_pos.le hR_lt_a
    ⟨hR_div ▸ hs_div_mem.1, hR_div ▸ hs_div_mem.2.le⟩
  have har_eq : a * R = a ^ 2 * (s / (s + 1)) := by
    dsimp only [R]; field_simp [(by linarith : 1 + s ≠ 0)]; ring
  have hqwe_R : bohrBombieriInit id deriv 1 1 R a ≤ 1 := by
    have hrhs_eq : a + Real.sqrt (((Nat.floor s + 1 : ℕ) : ℝ) / 2 * (R / a) ^ (Nat.floor s - 1)) *
        (1 / a - a) * (1 / (1 - a * R) ^ 2 - 1) = derivUravAux a s := by
      rw [hR_div, har_eq, derivUravAux_apply]
    exact hqwe.trans (hrhs_eq ▸ hs_spec.2).le
  refine le_bohrRadiusInit_of_bohrBombieriInit_le id deriv 1 1 1 a R ⟨hR_pos.le, hR_lt1⟩
    fun r hr f hf hfb hpos ha_eq ↦ ?_
  dsimp only [id_eq] at hfb hpos ha_eq ⊢
  have hmono : ‖deriv (majorantFun f) (r : ℂ)‖ ≤ ‖deriv (majorantFun f) (R : ℂ)‖ :=
    mono_norm_deriv_majorantFun_ofReal hf.differentiableOn hr.1 hr.2 hR_lt1
  have hR_bound : ‖deriv (majorantFun f) (R : ℂ)‖ / discSupNorm f ≤
      bohrBombieriInit id deriv 1 1 R a := by
    rw [bohrBombieriInit_def]
    refine le_csSup ?_ ⟨f, hf, hfb, hpos, ha_eq, rfl⟩
    refine ⟨1 / (1 - R) ^ 2, ?_⟩
    rintro _ ⟨ψ, hψ, hψb, hψ_pos, _, rfl⟩
    dsimp only [id_eq] at hψb hψ_pos ⊢
    let g : ℂ → ℂ := fun z ↦ (discSupNorm ψ : ℂ)⁻¹ * ψ z
    have hg_diff : IsAnalyticOrderOnDisc 1 1 g := hψ.const_mul _
    have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
      dsimp only [g]
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hψ_pos.le, inv_mul_le_iff₀ hψ_pos,
        mul_one]
      exact norm_le_discSupNorm hψb hz
    have hmaj_scale : majorantFun g = fun z ↦ ((discSupNorm ψ : ℝ)⁻¹ : ℂ) * majorantFun ψ z := by
      ext z; dsimp only [g]
      rw [majorantFun_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hψ_pos.le, ofReal_inv]
    have hdiv_eq : ‖deriv (majorantFun ψ) (R : ℂ)‖ / discSupNorm ψ =
        ‖deriv (majorantFun g) (R : ℂ)‖ := by
      rw [hmaj_scale, deriv_const_mul_field, norm_mul, norm_inv, norm_real,
        Real.norm_of_nonneg hψ_pos.le, inv_mul_eq_div]
    rw [hdiv_eq]
    have hunit :=
      iteratedDeriv_div_factorial_majorantFun_norm_le_unit hg_diff hg_le hR_pos.le hR_lt1
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one] using hunit
  exact ((div_le_div_iff_of_pos_right hpos).mpr hmono).trans (hR_bound.trans hqwe_R)

/-- **Numerical table verification at `a = 2 / 5` (`main.tex:780`)**:
at `a = 2 / 5`, `⌊derivUravRoot (2 / 5)⌋ = 2`, the new lower bound strictly improves on the
classical bound `derivBohrLowerBound (2 / 5)`, and brackets `bohrRadiusInit id deriv 1 1 1 (2 / 5)`.
-/
theorem derivBohr_table_two_fifths :
    Nat.floor (derivUravRoot (2 / 5)) = 2 ∧
      derivBohrLowerBound (2 / 5) < (2 / 5) * derivUravRoot (2 / 5) / (1 + derivUravRoot (2 / 5)) ∧
      (2 / 5) * derivUravRoot (2 / 5) / (1 + derivUravRoot (2 / 5)) ≤
        bohrRadiusInit id deriv 1 1 1 (2 / 5) ∧
      bohrRadiusInit id deriv 1 1 1 (2 / 5) ≤ derivBohrUpperBound (2 / 5) := by
  have hgt := derivUravRoot_two_fifths_gt
  have hlt := derivUravRoot_two_fifths_lt_three
  have hfloor : Nat.floor (derivUravRoot (2 / 5)) = 2 :=
    (Nat.floor_eq_iff (by linarith [hgt.1])).mpr
      ⟨by norm_num; linarith [hgt.1], by norm_num; exact hlt⟩
  have ha1 : (2 / 5 : ℝ) ≤ derivBohrThresholdOne := by
    linarith [derivBohrThresholdOne_bounds.1]
  have hbounds := bohrRadiusInit_deriv_mem_Icc_of_le_threshold (by norm_num) ha1
  exact ⟨hfloor, hgt.2, hbounds.1, hbounds.2⟩

/-- **Conditional theorem (`main.tex:814-819`)**: assuming `Complex.KhasyanovDerivBohrConjecture`,
for every `a ∈ (derivBohrConjThreshold, 1)`,
`bohrRadiusInit id deriv 1 1 1 a = derivBohrUpperBound a`.
(The `a = 1` endpoint fails and is refuted by `not_bohrRadiusInit_deriv_eq_upperBound_at_one`.) -/
theorem bohrRadiusInit_deriv_eq_upperBound_of_conjecture
    (hconj : Complex.KhasyanovDerivBohrConjecture) {a : ℝ}
    (ha : a ∈ Set.Ioo derivBohrConjThreshold 1) :
    bohrRadiusInit id deriv 1 1 1 a = derivBohrUpperBound a := by
  have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨derivBohrConjThreshold_mem_Ioo.1.trans ha.1, ha.2⟩
  have hhi : bohrRadiusInit id deriv 1 1 1 a ≤ derivBohrUpperBound a :=
    bohrRadiusInit_le_derivBohrUpperBound ha01
  have hR_pos : 0 < derivBohrUpperBound a := derivBohrUpperBound_pos ha01.1
  have hR_lt1 : derivBohrUpperBound a < 1 := by
    rw [derivBohrUpperBound_apply, div_lt_one ha01.1]
    have h1 : (1 - a) ^ 2 < (1 + a) / (1 + 2 * a) := by
      rw [lt_div_iff₀ (by linarith [ha01.1])]
      have hdiff : (1 + a) - (1 - a) ^ 2 * (1 + 2 * a) = a ^ 2 * (3 - 2 * a) + a := by ring
      have hpos : 0 < a ^ 2 * (3 - 2 * a) + a := by nlinarith [ha01.1, ha01.2]
      linarith
    linarith [Real.lt_sqrt_of_sq_lt h1]
  have hlt_sq : 1 - Real.sqrt ((1 + a) / (1 + 2 * a)) < a ^ 2 :=
    (one_sub_sqrt_lt_sq_iff_derivBohrConjThreshold_lt ⟨ha01.1, ha01.2.le⟩).mpr ha.1
  have hlo : derivBohrUpperBound a ≤ bohrRadiusInit id deriv 1 1 1 a := by
    refine le_bohrRadiusInit_of_bohrBombieriInit_le id deriv 1 1 1 a (derivBohrUpperBound a)
      ⟨hR_pos.le, hR_lt1⟩ fun r hr f hf hfb hpos ha_eq ↦ ?_
    dsimp only [id_eq] at hfb hpos ha_eq ⊢
    let g : ℂ → ℂ := fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      hf.differentiableOn.const_mul _
    have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
      dsimp only [g]
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
      exact norm_le_discSupNorm hfb hz
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [← taylorCoeffZero_zero f, hf.taylorCoeffZero_eq_zero zero_lt_one, mul_zero]
    have hdg0 : ‖deriv g 0‖ = a := by
      have hderiv_zero : deriv f 0 = taylorCoeffZero f 1 := by
        rw [taylorCoeffZero_one]
      dsimp only [g]
      rw [deriv_const_mul_field, hderiv_zero, norm_mul, norm_inv, norm_real,
        Real.norm_of_nonneg hpos.le, ha_eq, mul_comm a (discSupNorm f),
        inv_mul_cancel_left₀ hpos.ne']
    have hr' : r ∈ Set.Icc (0 : ℝ) ((1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a) := by
      simpa only [derivBohrUpperBound_apply] using hr
    have hconj_g := khasyanovDerivBohrConjecture_iff.mp hconj a ha01 hlt_sq r hr' g hg_diff hg_le
      hg0 hdg0
    have hmaj_scale : majorantFun g = fun z ↦ ((discSupNorm f : ℝ)⁻¹ : ℂ) * majorantFun f z := by
      ext z; dsimp only [g]
      rw [majorantFun_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, ofReal_inv]
    have hderiv_eq : ‖deriv (majorantFun f) (r : ℂ)‖ / discSupNorm f =
        ‖deriv (majorantFun g) (r : ℂ)‖ := by
      rw [hmaj_scale, deriv_const_mul_field, norm_mul, norm_inv, norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_eq_div]
    have hmaj_sum : ‖deriv (majorantFun g) (r : ℂ)‖ =
        ∑' n : ℕ, ‖taylorCoeffZero (deriv g) n‖ * r ^ n := by
      rw [norm_deriv_majorantFun_ofReal_eq hg_diff hr.1 (hr.2.trans_lt hR_lt1)]
      refine tsum_congr fun n ↦ ?_
      rw [taylorCoeffZero_deriv g n, norm_mul, Complex.norm_natCast, mul_comm ((n + 1 : ℕ) : ℝ),
        mul_assoc]
    rw [hderiv_eq, hmaj_sum]
    exact hconj_g
  exact le_antisymm hhi hlo

end Theorem4AndConjecture

end Papers.arxiv_2503_16313
