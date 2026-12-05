module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.ChebyshevResonances
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pass-Band $I_\theta$ and Asymptotic Bounds as $\theta \to 0^+$ and $\theta \to 1$

Formalization of the pass-band $I_\theta$, Corollary 1 (small-$\theta$ asymptotic decay off
$k = \pi / 2$), and Corollary 3 (`\label{cor:upper_bound}`, eq. `(4.14)`, uniform convergence
$T_n(\theta, k) \to 1$ as $\theta \to 1$) in Subsection 4.2 (`main.tex:695-728`, `773-802`) of
`arXiv:2503.23837` under standard Lean axioms.

## Source correspondence

- `main.tex`, Subsection 4.2 (`main.tex:695-728`, `773-802`).
-/

public section

namespace Papers.arxiv_2503_23837

open Filter Topology Polynomial Polynomial.Chebyshev

private lemma two_mul_div_sq_add_one_pos' {θ : ℝ} (hθ0 : 0 < θ) :
    0 < 2 * θ / (θ ^ 2 + 1) := by positivity

private lemma two_mul_div_sq_add_one_lt_one' {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 * θ / (θ ^ 2 + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hθ1))]

private lemma cos_ne_zero_of_mem_Ioo_diff_pi_div_two
    {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi \ {Real.pi / 2}) : Real.cos k ≠ 0 := fun h0 =>
  hk.2 (Real.injOn_cos ⟨le_of_lt hk.1.1, le_of_lt hk.1.2⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (h0.trans Real.cos_pi_div_two.symm))

/-! ### Transmission pass-band $I_\theta$ -/

/-- The transmission pass-band $I_\theta \subset (0, \pi)$ (`main.tex:697-700`):
$$I_\theta = \Bigl(\frac{\pi}{2} - \arcsin\frac{2\theta}{\theta^2 + 1},\,
\frac{\pi}{2} + \arcsin\frac{2\theta}{\theta^2 + 1}\Bigr).$$ -/
@[expose] noncomputable def passBand (θ : ℝ) : Set ℝ :=
  Set.Ioo (Real.pi / 2 - Real.arcsin (2 * θ / (θ ^ 2 + 1)))
    (Real.pi / 2 + Real.arcsin (2 * θ / (θ ^ 2 + 1)))

theorem passBand_def (θ : ℝ) :
    passBand θ = Set.Ioo (Real.pi / 2 - Real.arcsin (2 * θ / (θ ^ 2 + 1)))
        (Real.pi / 2 + Real.arcsin (2 * θ / (θ ^ 2 + 1))) :=
  rfl

theorem passBand_subset_Ioo_zero_pi {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    passBand θ ⊆ Set.Ioo 0 Real.pi := by
  have ha_pos := Real.arcsin_pos.mpr (two_mul_div_sq_add_one_pos' hθ0)
  have ha_lt := Real.arcsin_lt_pi_div_two.mpr (two_mul_div_sq_add_one_lt_one' hθ0 hθ1)
  exact fun _ hk => ⟨by linarith [hk.1], by linarith [hk.2]⟩

theorem mem_passBand_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {k : ℝ} (hk : k ∈ Set.Icc 0 Real.pi) :
    k ∈ passBand θ ↔ ((θ ^ 2 + 1) / (2 * θ)) * |Real.cos k| < 1 := by
  set r := 2 * θ / (θ ^ 2 + 1)
  have hr_pos := two_mul_div_sq_add_one_pos' hθ0
  have hr_lt := two_mul_div_sq_add_one_lt_one' hθ0 hθ1
  set a := Real.arcsin r
  have ha_lt := Real.arcsin_lt_pi_div_two.mpr hr_lt
  have hsin_a : Real.sin a = r := Real.sin_arcsin (by linarith) (le_of_lt hr_lt)
  have habs_cos : |Real.cos k| = Real.sin |Real.pi / 2 - k| := by
    rw [← Real.sin_pi_div_two_sub]
    rcases le_total 0 (Real.pi / 2 - k) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [hk.1, Real.pi_pos]))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
        (by linarith [hk.2, Real.pi_pos]))]
  have habs_le : |Real.pi / 2 - k| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨by linarith [hk.2], by linarith [hk.1]⟩
  have hsin_iff : |Real.pi / 2 - k| < a ↔ |Real.cos k| < r := by
    rw [habs_cos, ← hsin_a]
    refine ⟨fun hlt => Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, abs_nonneg (Real.pi / 2 - k)]) (le_of_lt ha_lt) hlt, ?_⟩
    intro hlt; by_contra hge; push Not at hge
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, Real.arcsin_pos.mpr hr_pos]) habs_le hge]
  have hinv_iff : |Real.cos k| < r ↔ ((θ ^ 2 + 1) / (2 * θ)) * |Real.cos k| < 1 := by
    dsimp [r]; rw [lt_div_iff₀ (by positivity), ← div_lt_one (by positivity)]
    constructor <;> intro h <;> convert h using 1 <;>
      field_simp [ne_of_gt hθ0, show θ ^ 2 + 1 ≠ 0 by positivity]
  rw [passBand_def, Set.mem_Ioo, ← hinv_iff, ← hsin_iff, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

theorem pi_div_two_mem_passBand {θ : ℝ} (hθ0 : 0 < θ) : Real.pi / 2 ∈ passBand θ := by
  have ha_pos := Real.arcsin_pos.mpr (two_mul_div_sq_add_one_pos' hθ0)
  exact ⟨by linarith, by linarith⟩

theorem resonanceFreq_mem_passBand {n j : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) : resonanceFreq θ n j ∈ passBand θ := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hmem, hcos, _, _, _, _⟩ := thm4_resonance_points hn2 hθ0 hθ1
  have hk := hmem j ⟨hj1, hjn⟩
  rw [mem_passBand_iff hθ0 hθ1 ⟨le_of_lt hk.1, le_of_lt hk.2⟩, hcos j ⟨hj1, hjn⟩,
    abs_mul, abs_of_pos (two_mul_div_sq_add_one_pos' hθ0), ← mul_assoc,
    show ((θ ^ 2 + 1) / (2 * θ)) * (2 * θ / (θ ^ 2 + 1)) = 1 by
      field_simp [ne_of_gt hθ0, show θ ^ 2 + 1 ≠ 0 by positivity], one_mul, abs_lt]
  have harg_pos : 0 < Real.pi * (j : ℝ) / (n : ℝ) := by positivity
  have harg_lt : Real.pi * (j : ℝ) / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
    nlinarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt harg_pos) le_rfl harg_lt
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_of_lt harg_lt) harg_pos

/-! ### Corollary 1: Small-$\theta$ asymptotic and decay off $k = \pi / 2$ -/

private lemma coeff_U_sub_one_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (U ℝ (m : ℤ)).coeff (m - 1) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 => simp [U_one]
    | 2 =>
      have h2 : (U ℝ (2 : ℤ)) = 2 * X * U ℝ 1 - U ℝ 0 := by simpa using U_add_two ℝ 0
      simp [h2, U_one, U_zero, mul_assoc, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_one]
    | k + 3 =>
      have hrec : (U ℝ ((k + 3 : ℕ) : ℤ)) =
          2 * X * U ℝ ((k + 2 : ℕ) : ℤ) - U ℝ ((k + 1 : ℕ) : ℤ) := by
        rw [show ((k + 3 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 2 by omega, U_add_two,
          show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega]
      have hlow := Polynomial.coeff_eq_zero_of_natDegree_lt
        (show (U ℝ ((k + 1 : ℕ) : ℤ)).natDegree < k + 2 by rw [natDegree_U_natCast]; omega)
      have hih := ih (k + 2) (by omega) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega] at hih
      rw [show k + 3 - 1 = k + 2 by omega, hrec, Polynomial.coeff_sub, hlow, sub_zero,
        mul_assoc, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hih,
        mul_zero]

private lemma abs_one_add_pow_sub_one_le (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(1 + x) ^ m - 1| ≤ (m : ℝ) * (2 : ℝ) ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (1 + x) ^ (m + 1) - 1 = (1 + x) * ((1 + x) ^ m - 1) + x by ring]
    have htri := abs_add_le ((1 + x) * ((1 + x) ^ m - 1)) x
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + x), abs_of_nonneg hx0] at htri
    have h2 : (1 + x) * |(1 + x) ^ m - 1| ≤ 2 * ((m : ℝ) * (2 : ℝ) ^ m * x) :=
      mul_le_mul (by linarith) ih (abs_nonneg _) (by positivity)
    push_cast; rw [pow_succ' 2 m]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]

private lemma abs_eval_U_sub_lead_le {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (k : ℝ) :
    |(U ℝ (m : ℤ)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k) -
      (2 : ℝ) ^ m * ((1 + θ ^ 2) / (2 * θ) * Real.cos k) ^ m| ≤
    (∑ i ∈ Finset.range m, |(U ℝ (m : ℤ)).coeff i|) * θ ^ 2 / θ ^ m := by
  set P : ℝ[X] := U ℝ (m : ℤ)
  set α : ℝ := (1 + θ ^ 2) / (2 * θ) * Real.cos k
  have hdeg : P.natDegree = m := natDegree_U_natCast ℝ m
  have hsplit : P.eval α - (2 : ℝ) ^ m * α ^ m = ∑ i ∈ Finset.range m, P.coeff i * α ^ i := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
      Polynomial.coeff_natDegree, leadingCoeff_U_natCast ℝ m, hdeg]; ring
  have hα_le : |α| ≤ 1 / θ := by
    dsimp [α]; rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + θ ^ 2) / (2 * θ))]
    have hnum : (1 + θ ^ 2) / (2 * θ) ≤ 1 / θ := by
      rw [div_le_div_iff₀ (by positivity) hθ0]; nlinarith
    simpa [mul_one] using mul_le_mul hnum (Real.abs_cos_le_one k) (abs_nonneg _) (by positivity)
  have hinv_ge : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  rw [hsplit, mul_div_assoc, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul, abs_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases him : i = m - 1
  · subst him; rw [coeff_U_sub_one_eq_zero hm]; simp
  · have hpow1 := pow_le_pow_left₀ (abs_nonneg α) hα_le i
    have hpow2 := pow_le_pow_right₀ hinv_ge (show i ≤ m - 2 by omega)
    have hexp : (1 / θ) ^ (m - 2) = θ ^ 2 / θ ^ m := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ (ne_of_gt hθ0)]; congr 1; omega
    exact mul_le_mul_of_nonneg_left (le_trans hpow1 (hexp ▸ hpow2)) (abs_nonneg _)

private lemma cor1_asymptotic_off_midpoint {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi \ {Real.pi / 2}) : ∃ C ≥ 0, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo 0 θ₀,
      |transmissionProb θ k n - 4 * θ ^ (2 * n) / (Real.cos k) ^ (2 * (n - 1))| ≤
        C * θ ^ (2 * n + 2) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨12, by norm_num, 1, zero_lt_one, fun θ ⟨hθ0, hθ1⟩ => ?_⟩
    rw [transmissionProb_one (ne_of_gt hθ0) k]
    simp only [Nat.sub_self, mul_zero, pow_zero, div_one, mul_one]
    rw [show 4 * θ ^ 2 / (θ ^ 2 + 1) ^ 2 - 4 * θ ^ 2 =
        -(4 * θ ^ 4 * (θ ^ 2 + 2) / (θ ^ 2 + 1) ^ 2) by
      field_simp [show (θ ^ 2 + 1) ^ 2 ≠ 0 by positivity]; ring,
      abs_neg, abs_of_pos (by positivity)]
    have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
    have hθ4 : 0 ≤ θ ^ 4 := by positivity
    simpa [div_one] using div_le_div₀ (by positivity)
      (show 4 * θ ^ 4 * (θ ^ 2 + 2) ≤ 12 * θ ^ 4 by nlinarith) zero_lt_one (by nlinarith)
  · set m : ℕ := n - 1
    have hm : 1 ≤ m := by omega
    set d : ℝ := |Real.cos k|
    have hd_pos : 0 < d := abs_pos.mpr (cos_ne_zero_of_mem_Ioo_diff_pi_div_two hk)
    have hcos_sq_m : (Real.cos k) ^ (2 * m) = d ^ (2 * m) := by
      rw [pow_mul, pow_mul, (sq_abs (Real.cos k)).symm]
    set B : ℝ := ∑ i ∈ Finset.range m, |(U ℝ (m : ℤ)).coeff i|
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
    set C₁ : ℝ := (m : ℝ) * (2 : ℝ) ^ m + B
    set C₂ : ℝ := C₁ * (2 + C₁)
    set C₃ : ℝ := C₂ / 4 + 1 / 2
    set θ₀ : ℝ := min 1 (d ^ m / Real.sqrt (8 * C₃))
    refine ⟨32 * (C₃ + 1) / d ^ (4 * m), by positivity, θ₀, by positivity, fun θ hθ => ?_⟩
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : θ < 1 := lt_of_lt_of_le hθ.2 (min_le_left _ _)
    have hθ_small : 8 * C₃ * θ ^ 2 < d ^ (2 * m) := by
      have hlt : θ < d ^ m / Real.sqrt (8 * C₃) := lt_of_lt_of_le hθ.2 (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      have hsq := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2] at hsq; linarith
    set α : ℝ := (1 + θ ^ 2) / (2 * θ) * Real.cos k
    set u : ℝ := (U ℝ (m : ℤ)).eval α
    have hu_lead := abs_eval_U_sub_lead_le hm hθ0 (le_of_lt hθ1) k
    have hlead_eq : (2 : ℝ) ^ m * α ^ m = (1 + θ ^ 2) ^ m * (Real.cos k) ^ m / θ ^ m := by
      dsimp [α]; rw [mul_pow, div_pow, mul_pow, ← mul_assoc]
      field_simp [ne_of_gt hθ0, show (2 : ℝ) ^ m ≠ 0 by positivity]
    have hlead_diff : |(2 : ℝ) ^ m * α ^ m - (Real.cos k) ^ m / θ ^ m| ≤
        (m : ℝ) * (2 : ℝ) ^ m * θ ^ 2 / θ ^ m := by
      rw [hlead_eq, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < θ ^ m),
        show (1 + θ ^ 2) ^ m * (Real.cos k) ^ m - (Real.cos k) ^ m =
          ((1 + θ ^ 2) ^ m - 1) * (Real.cos k) ^ m by ring, abs_mul, abs_pow]
      have hmul := mul_le_mul (abs_one_add_pow_sub_one_le m (sq_nonneg θ) (by nlinarith))
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one k) : d ^ m ≤ 1)
        (pow_nonneg (abs_nonneg _) m) (by positivity)
      rw [mul_one] at hmul; exact div_le_div_of_nonneg_right hmul (by positivity)
    have hu_diff : |u - (Real.cos k) ^ m / θ ^ m| ≤ C₁ * θ ^ 2 / θ ^ m := by
      have htri := abs_add_le (u - (2 : ℝ) ^ m * α ^ m)
        ((2 : ℝ) ^ m * α ^ m - (Real.cos k) ^ m / θ ^ m)
      rw [sub_add_sub_cancel] at htri
      linarith [show C₁ * θ ^ 2 / θ ^ m =
        (m : ℝ) * (2 : ℝ) ^ m * θ ^ 2 / θ ^ m + B * θ ^ 2 / θ ^ m by dsimp [C₁]; ring]
    have hcos_div_le : |(Real.cos k) ^ m / θ ^ m| ≤ 1 / θ ^ m := by
      rw [abs_div, abs_of_pos (by positivity : 0 < θ ^ m), abs_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one k)) (by positivity)
    have hu_le : |u| ≤ (1 + C₁) / θ ^ m := by
      have h1 := abs_sub_abs_le_abs_sub u ((Real.cos k) ^ m / θ ^ m)
      have h2 : C₁ * θ ^ 2 / θ ^ m ≤ C₁ / θ ^ m :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by nlinarith))
          (by positivity)
      rw [add_div]; linarith
    have hu_sq_diff : |u ^ 2 - (Real.cos k) ^ (2 * m) / θ ^ (2 * m)| ≤
        C₂ * θ ^ 2 / θ ^ (2 * m) := by
      rw [show (Real.cos k) ^ (2 * m) / θ ^ (2 * m) = ((Real.cos k) ^ m / θ ^ m) ^ 2 by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m 2], sq_sub_sq, abs_mul]
      have hsum_le : |u + (Real.cos k) ^ m / θ ^ m| ≤ (2 + C₁) / θ ^ m := by
        linarith [abs_add_le u ((Real.cos k) ^ m / θ ^ m),
          show (1 + C₁) / θ ^ m + 1 / θ ^ m = (2 + C₁) / θ ^ m by ring]
      calc
        |u + (Real.cos k) ^ m / θ ^ m| * |u - (Real.cos k) ^ m / θ ^ m|
          ≤ ((2 + C₁) / θ ^ m) * (C₁ * θ ^ 2 / θ ^ m) :=
            mul_le_mul hsum_le hu_diff (abs_nonneg _) (by positivity)
        _ = C₂ * θ ^ 2 / θ ^ (2 * m) := by
            dsimp [C₂]; rw [div_mul_div_comm, ← pow_add, show m + m = 2 * m by omega]; ring
    set D : ℝ := ((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) * u ^ 2
    set D₀ : ℝ := d ^ (2 * m) / (4 * θ ^ (2 * n))
    have hpow_θ : θ ^ 2 * θ ^ (2 * m) = θ ^ (2 * n) := by rw [← pow_add]; congr 1; omega
    have hD_diff : |D - D₀| ≤ C₃ * θ ^ 2 / θ ^ (2 * n) := by
      rw [show D - D₀ =
          ((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) * (u ^ 2 - (Real.cos k) ^ (2 * m) / θ ^ (2 * m)) +
          (((1 - θ ^ 2) ^ 2 - 1) * (Real.cos k) ^ (2 * m)) / (4 * θ ^ (2 * n)) by
        dsimp [D, D₀]; rw [← hcos_sq_m, ← hpow_θ]
        field_simp [show (4 : ℝ) ≠ 0 by norm_num, show θ ^ 2 ≠ 0 by positivity,
          show θ ^ (2 * m) ≠ 0 by positivity]; ring]
      have htri := abs_add_le
        (((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) * (u ^ 2 - (Real.cos k) ^ (2 * m) / θ ^ (2 * m)))
        ((((1 - θ ^ 2) ^ 2 - 1) * (Real.cos k) ^ (2 * m)) / (4 * θ ^ (2 * n)))
      have hθ2_le : θ ^ 2 ≤ 1 := by nlinarith
      have hθ2_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
      have ht1 : |((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) *
          (u ^ 2 - (Real.cos k) ^ (2 * m) / θ ^ (2 * m))| ≤ (C₂ / 4) * θ ^ 2 / θ ^ (2 * n) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2))]
        calc ((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) * |u ^ 2 - (Real.cos k) ^ (2 * m) / θ ^ (2 * m)|
            ≤ (1 / (4 * θ ^ 2)) * (C₂ * θ ^ 2 / θ ^ (2 * m)) :=
              mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
                hu_sq_diff (abs_nonneg _) (by positivity)
          _ = (C₂ / 4) * θ ^ 2 / θ ^ (2 * n) := by
              rw [← hpow_θ]
              field_simp [show (4 : ℝ) ≠ 0 by norm_num, show θ ^ 2 ≠ 0 by positivity,
                show θ ^ (2 * m) ≠ 0 by positivity]
      have ht2 : |(((1 - θ ^ 2) ^ 2 - 1) * (Real.cos k) ^ (2 * m)) / (4 * θ ^ (2 * n))| ≤
          (1 / 2) * θ ^ 2 / θ ^ (2 * n) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * θ ^ (2 * n)), abs_mul, abs_pow]
        have hp1 : |(1 - θ ^ 2) ^ 2 - 1| ≤ 2 * θ ^ 2 := by
          rw [abs_of_nonpos (by nlinarith)]; nlinarith
        have hm2 := mul_le_mul hp1
          (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one k) : d ^ (2 * m) ≤ 1)
          (pow_nonneg (abs_nonneg _) _) (by positivity)
        rw [mul_one] at hm2
        exact le_trans (div_le_div_of_nonneg_right hm2 (by positivity)) (by ring_nf; rfl)
      linarith [show C₃ * θ ^ 2 / θ ^ (2 * n) =
        (C₂ / 4) * θ ^ 2 / θ ^ (2 * n) + (1 / 2) * θ ^ 2 / θ ^ (2 * n) by dsimp [C₃]; ring]
    have hD_lb : d ^ (2 * m) / (8 * θ ^ (2 * n)) ≤ D := by
      have h1 : D₀ - D ≤ C₃ * θ ^ 2 / θ ^ (2 * n) := by linarith [(abs_le.mp hD_diff).1]
      have h2 : C₃ * θ ^ 2 / θ ^ (2 * n) ≤ d ^ (2 * m) / (8 * θ ^ (2 * n)) := by
        rw [show d ^ (2 * m) / (8 * θ ^ (2 * n)) = (d ^ (2 * m) / 8) / θ ^ (2 * n) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show D₀ - d ^ (2 * m) / (8 * θ ^ (2 * n)) = d ^ (2 * m) / (8 * θ ^ (2 * n)) by
        dsimp [D₀]; ring]
    have hD0_pos : 0 < D₀ := by dsimp [D₀]; positivity
    have h1D_pos : 0 < 1 + D := by linarith [show 0 < d ^ (2 * m) / (8 * θ ^ (2 * n)) by positivity]
    rw [thm3_chebyshev_transmissionProb (ne_of_gt hθ0) k hn, show ((n : ℤ) - 1) = (m : ℤ) by omega,
      hcos_sq_m, show 4 * θ ^ (2 * n) / d ^ (2 * m) = D₀⁻¹ by dsimp [D₀]; rw [inv_div],
      show (1 + D)⁻¹ - D₀⁻¹ = (D₀ - (1 + D)) / ((1 + D) * D₀) by
        field_simp [ne_of_gt h1D_pos, ne_of_gt hD0_pos],
      abs_div, abs_of_pos (mul_pos h1D_pos hD0_pos)]
    have hnum_ub : |D₀ - (1 + D)| ≤ (C₃ + 1) * θ ^ 2 / θ ^ (2 * n) := by
      rw [show D₀ - (1 + D) = (D₀ - D) + (-1) by ring]
      have htri := abs_add_le (D₀ - D) (-1)
      rw [abs_sub_comm D₀ D, abs_neg, abs_one] at htri
      have hθ2n_le : 1 ≤ θ ^ 2 / θ ^ (2 * n) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_of_le_one (le_of_lt hθ0) (le_of_lt hθ1) (by omega)
      linarith [show (C₃ + 1) * θ ^ 2 / θ ^ (2 * n) =
        C₃ * θ ^ 2 / θ ^ (2 * n) + θ ^ 2 / θ ^ (2 * n) by ring]
    calc
      |D₀ - (1 + D)| / ((1 + D) * D₀)
        ≤ ((C₃ + 1) * θ ^ 2 / θ ^ (2 * n)) / ((d ^ (2 * m) / (8 * θ ^ (2 * n))) * D₀) :=
          div_le_div₀ (by positivity) hnum_ub (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hD0_pos))
      _ = (32 * (C₃ + 1) / d ^ (4 * m)) * θ ^ (2 * n + 2) := by
          dsimp [D₀]
          rw [show d ^ (4 * m) = d ^ (2 * m) * d ^ (2 * m) by rw [← pow_add]; congr 1; omega,
            show θ ^ (2 * n + 2) = θ ^ 2 * θ ^ (2 * n) by rw [← pow_add]; congr 1; ring]
          field_simp [show d ^ (2 * m) ≠ 0 by positivity, show θ ^ (2 * n) ≠ 0 by positivity]
          ring

/-- Corollary 1 (`main.tex:705-711`): for any $n \ge 1$ and $k \in (0, \pi) \setminus \{\pi/2\}$,
(1) $T_n(\theta, k) \le c\,\theta^{2n} / |\cos k|^{2(n-1)}$ as $\theta \to 0^+$ with a constant
$c = 5 > 0$ independent of $\theta$ and $k$;
(2) $T_n(\theta, k) = \frac{4\theta^{2n}}{\cos^{2n-2}k} + O_k(\theta^{2n+2})$ as $\theta \to 0^+$;
and (3) $T_n(\theta, k) \le C_k\,\theta^{2n} / |\cos k|^{2(n-1)}$ for all $\theta \in (0, 1/2]$. -/
theorem cor1_decay_off_midpoint {n : ℕ} (hn : 1 ≤ n) :
    (∃ c > 0, ∀ {k : ℝ}, k ∈ Set.Ioo 0 Real.pi \ {Real.pi / 2} → ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo 0 θ₀,
        transmissionProb θ k n ≤ c * θ ^ (2 * n) / |Real.cos k| ^ (2 * (n - 1))) ∧
    (∀ {k : ℝ}, k ∈ Set.Ioo 0 Real.pi \ {Real.pi / 2} → ∃ C ≥ 0, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo 0 θ₀,
        |transmissionProb θ k n - 4 * θ ^ (2 * n) / (Real.cos k) ^ (2 * (n - 1))| ≤
          C * θ ^ (2 * n + 2)) ∧ (∀ {k : ℝ}, k ∈ Set.Ioo 0 Real.pi \ {Real.pi / 2} →
      ∃ C_k > 0, ∀ θ ∈ Set.Ioc 0 (1 / 2),
        transmissionProb θ k n ≤ C_k * θ ^ (2 * n) / |Real.cos k| ^ (2 * (n - 1))) := by
  have hunif : ∃ c > 0, ∀ {k : ℝ}, k ∈ Set.Ioo 0 Real.pi \ {Real.pi / 2} →
      ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo 0 θ₀,
        transmissionProb θ k n ≤ c * θ ^ (2 * n) / |Real.cos k| ^ (2 * (n - 1)) := by
    refine ⟨5, by norm_num, fun {k} hk => ?_⟩
    obtain ⟨C, hC0, θ₀, _, hC⟩ := cor1_asymptotic_off_midpoint hn hk
    set d : ℝ := |Real.cos k|
    have hd_pos : 0 < d := abs_pos.mpr (cos_ne_zero_of_mem_Ioo_diff_pi_div_two hk)
    have hd_pow : 0 < d ^ (2 * (n - 1)) := pow_pos hd_pos _
    set θ₁ : ℝ := min θ₀ (1 / Real.sqrt ((C + 1) * d ^ (2 * (n - 1))))
    refine ⟨θ₁, by positivity, fun θ hθ => ?_⟩
    have hθ0 : 0 < θ := hθ.1
    have hθ_pow : 0 < θ ^ (2 * n) := pow_pos hθ0 _
    have hθ_lt1 : θ < 1 / Real.sqrt ((C + 1) * d ^ (2 * (n - 1))) :=
      lt_of_lt_of_le hθ.2 (min_le_right _ _)
    have hbound := hC θ ⟨hθ0, lt_of_lt_of_le hθ.2 (min_le_left _ _)⟩
    rw [show (Real.cos k) ^ (2 * (n - 1)) = d ^ (2 * (n - 1)) by
      rw [pow_mul, pow_mul, (sq_abs (Real.cos k)).symm]] at hbound
    have hrem : C * θ ^ (2 * n + 2) ≤ 1 * θ ^ (2 * n) / d ^ (2 * (n - 1)) := by
      rw [le_div_iff₀ hd_pow]
      have hsq : θ ^ 2 * ((C + 1) * d ^ (2 * (n - 1))) ≤ 1 := by
        rw [lt_div_iff₀ (by positivity)] at hθ_lt1
        have h1 := pow_le_pow_left₀
          (mul_nonneg (le_of_lt hθ0) (Real.sqrt_nonneg _)) (le_of_lt hθ_lt1) 2
        rwa [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h1
      rw [show θ ^ (2 * n + 2) = θ ^ 2 * θ ^ (2 * n) by rw [← pow_add]; congr 1; ring]
      have h1 : C * θ ^ 2 * d ^ (2 * (n - 1)) ≤ 1 := by
        have : 0 ≤ θ ^ 2 * d ^ (2 * (n - 1)) := by positivity
        linarith [show θ ^ 2 * ((C + 1) * d ^ (2 * (n - 1))) =
          C * θ ^ 2 * d ^ (2 * (n - 1)) + θ ^ 2 * d ^ (2 * (n - 1)) by ring]
      exact le_trans (by ring_nf; rfl) (mul_le_mul_of_nonneg_right h1 (le_of_lt hθ_pow))
    linarith [(abs_le.mp hbound).2,
      show 4 * θ ^ (2 * n) / d ^ (2 * (n - 1)) + 1 * θ ^ (2 * n) / d ^ (2 * (n - 1)) =
        5 * θ ^ (2 * n) / d ^ (2 * (n - 1)) by ring]
  refine ⟨hunif, fun {k} hk => cor1_asymptotic_off_midpoint hn hk, fun {k} hk => ?_⟩
  obtain ⟨c, _, h_small⟩ := hunif
  obtain ⟨θ₀, hθ₀, hbound⟩ := h_small hk
  set d : ℝ := |Real.cos k|
  have hd_pos : 0 < d := abs_pos.mpr (cos_ne_zero_of_mem_Ioo_diff_pi_div_two hk)
  have hd_pow : 0 < d ^ (2 * (n - 1)) := pow_pos hd_pos _
  set θ₁ : ℝ := min θ₀ (1 / 2)
  have hθ₁_pos : 0 < θ₁ := lt_min hθ₀ (by norm_num)
  refine ⟨max c (d ^ (2 * (n - 1)) / θ₁ ^ (2 * n)), by positivity, fun θ hθ => ?_⟩
  have hθ_pow : 0 < θ ^ (2 * n) := pow_pos hθ.1 _
  by_cases hlt : θ < θ₁
  · exact le_trans (hbound θ ⟨hθ.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hθ_pow)) (le_of_lt hd_pow))
  · push Not at hlt
    have h2 : 1 ≤ (d ^ (2 * (n - 1)) / θ₁ ^ (2 * n)) * θ ^ (2 * n) / d ^ (2 * (n - 1)) := by
      rw [one_le_div hd_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hθ₁_pos) hlt (2 * n)) (le_of_lt hd_pow)
    exact le_trans (transmissionProb_le_one (ne_of_gt hθ.1) k n)
      (le_trans h2 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hθ_pow)) (le_of_lt hd_pow)))

/-! ### Corollary 3: Uniform convergence $T_n(\theta, k) \to 1$ as $\theta \to 1$ -/

private lemma abs_eval_U_le_succ_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) (m : ℕ) :
    |(U ℝ (m : ℤ)).eval x| ≤ (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [U_zero]
    | 1 =>
      simp only [Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, abs_mul, Nat.abs_ofNat]; linarith
    | k + 2 =>
      rw [show (U ℝ ((k + 2 : ℕ) : ℤ)).eval x =
          2 * (T ℝ ((k + 2 : ℕ) : ℤ)).eval x + (U ℝ (k : ℤ)).eval x by
        rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, U_eq_two_mul_T_add_U]; simp]
      have habs := abs_add_le (2 * (T ℝ ((k + 2 : ℕ) : ℤ)).eval x) ((U ℝ (k : ℤ)).eval x)
      rw [abs_mul, Nat.abs_ofNat] at habs
      linarith [abs_eval_T_real_le_one ((k + 2 : ℕ) : ℤ) hx, ih k (by omega),
        show ((k + 2 : ℕ) : ℝ) + 1 = 2 * 1 + ((k : ℝ) + 1) by push_cast; ring]

private lemma abs_eval_U_le_four_thirds_succ {x : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hx : |x| ≤ 1 + 1 / (6 * (n : ℝ) ^ 2)) :
    |(U ℝ ((n - 1 : ℕ) : ℤ)).eval x| ≤ (4 / 3) * (n : ℝ) := by
  set m : ℕ := n - 1
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
    have h : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : m + 1 = n)
    linarith
  by_cases hx1 : |x| ≤ 1
  · linarith [abs_eval_U_le_succ_of_abs_le_one hx1 m, show (0 : ℝ) < (n : ℝ) by positivity]
  · push Not at hx1
    set y : ℝ := |x|
    set η : ℝ := 1 / (6 * (n : ℝ) ^ 2)
    have habs_eq : |(U ℝ (m : ℤ)).eval x| = |(U ℝ (m : ℤ)).eval y| := by
      rcases le_total 0 x with h0 | h0
      · dsimp [y]; rw [abs_of_nonneg h0]
      · dsimp [y]; rw [abs_of_nonpos h0]
        have hev := U_eval_neg ℝ m (-x); rw [neg_neg] at hev
        rw [hev, abs_mul, ← Int.cast_abs, Int.abs_negOnePow, Int.cast_one, one_mul]
    let B : ℕ → ℝ := fun k => (k : ℝ) + 1 + (2 / 3) * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * η
    let D : ℕ → ℝ := fun k => 1 + 2 * (k : ℝ) * ((k : ℝ) + 1) * η
    have hind : ∀ k : ℕ, k ≤ m → 0 ≤ (U ℝ (k : ℤ)).eval y ∧ (U ℝ (k : ℤ)).eval y ≤ B k ∧
        0 ≤ (U ℝ ((k + 1 : ℕ) : ℤ)).eval y - (U ℝ (k : ℤ)).eval y ∧
        (U ℝ ((k + 1 : ℕ) : ℤ)).eval y - (U ℝ (k : ℤ)).eval y ≤ D (k + 1) := by
      intro k hk; induction k with
      | zero =>
        simp only [Nat.cast_zero, U_zero, Polynomial.eval_one, zero_add, Nat.cast_one, U_one,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, B, D]
        exact ⟨zero_le_one, by norm_num, by linarith, by nlinarith⟩
      | succ k ih =>
        obtain ⟨hUk_nn, hUk_ub, _, _⟩ := ih (by omega)
        have hUk1_nn : 0 ≤ (U ℝ ((k + 1 : ℕ) : ℤ)).eval y := by linarith
        have hUk1_ub : (U ℝ ((k + 1 : ℕ) : ℤ)).eval y ≤ B (k + 1) := by
          linarith [show B k + D (k + 1) = B (k + 1) by dsimp [B, D]; push_cast; ring]
        have hrec : (U ℝ ((k + 2 : ℕ) : ℤ)).eval y - (U ℝ ((k + 1 : ℕ) : ℤ)).eval y =
            ((U ℝ ((k + 1 : ℕ) : ℤ)).eval y - (U ℝ (k : ℤ)).eval y) +
              2 * (y - 1) * (U ℝ ((k + 1 : ℕ) : ℤ)).eval y := by
          rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega, U_add_one,
            show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]; simp; ring
        have hsmall_step : (2 / 3) * ((k : ℝ) + 1) * ((k : ℝ) + 3) * η ≤ 1 := by
          have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) - 1 := by
            have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
            linarith
          have hprod : ((k : ℝ) + 1) * ((k : ℝ) + 3) ≤ (n : ℝ) ^ 2 - 1 := by
            nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
          dsimp [η]; rw [mul_one_div, div_le_one (by positivity)]
          nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        have hDk2_ub : (U ℝ ((k + 2 : ℕ) : ℤ)).eval y - (U ℝ ((k + 1 : ℕ) : ℤ)).eval y ≤
            D (k + 2) := by
          rw [hrec]
          have hmul1 : 2 * (y - 1) * (U ℝ ((k + 1 : ℕ) : ℤ)).eval y ≤ 2 * η * B (k + 1) :=
            mul_le_mul (by linarith) hUk1_ub hUk1_nn (by positivity)
          have hquad : 2 * η * B (k + 1) ≤ 4 * ((k : ℝ) + 2) * η := by
            dsimp [B]; push_cast
            rw [show 2 * η * ((k : ℝ) + 1 + 1 +
                  2 / 3 * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2) * η) =
                2 * ((k : ℝ) + 2) * η * (1 + (2 / 3) * ((k : ℝ) + 1) * ((k : ℝ) + 3) * η) by ring]
            nlinarith [show 0 ≤ 2 * ((k : ℝ) + 2) * η by positivity]
          linarith [show D (k + 1) + 4 * ((k : ℝ) + 2) * η = D (k + 2) by
            dsimp [D]; push_cast; ring]
        exact ⟨hUk1_nn, hUk1_ub, by rw [hrec]; nlinarith, hDk2_ub⟩
    obtain ⟨hUm_nn, hUm_ub, _, _⟩ := hind m le_rfl
    rw [habs_eq, abs_of_nonneg hUm_nn]
    have hBm : B m ≤ (4 / 3) * (n : ℝ) := by
      dsimp [B, η]; rw [hm_eq, show (n : ℝ) - 1 + 1 +
          2 / 3 * ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) * ((n : ℝ) - 1 + 2) *
            (1 / (6 * (n : ℝ) ^ 2)) = (n : ℝ) + ((n : ℝ) ^ 2 - 1) / (9 * (n : ℝ)) by
        field_simp [show (n : ℝ) ≠ 0 by positivity]; ring]
      have h1 : ((n : ℝ) ^ 2 - 1) / (9 * (n : ℝ)) ≤ (1 / 3) * (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      linarith
    exact le_trans hUm_ub hBm

/-- Corollary 3 (`\label{cor:upper_bound}`, eq. `(4.14)`): for every $n \ge 1$,
(1) $0 \le 1 - T_n(\theta, k) \le 4n^2(1 - \theta)^2$ for all $\theta > 0$ and
$k \in \mathbb{R}$; and
(2) $T_n(\theta, k) \to 1$ uniformly in $k \in \mathbb{R}$ as $\theta \to 1$. -/
theorem cor3_uniform_bound_near_one {n : ℕ} (hn : 1 ≤ n) :
    (∀ {θ : ℝ}, 0 < θ → ∀ k : ℝ, 0 ≤ 1 - transmissionProb θ k n ∧
        1 - transmissionProb θ k n ≤ 4 * (n : ℝ) ^ 2 * (1 - θ) ^ 2) ∧
    TendstoUniformly (fun θ : ℝ => fun k : ℝ => transmissionProb θ k n)
      (fun _ => 1) (nhds 1) := by
  have hunif_bound : ∀ {θ : ℝ}, 0 < θ → ∀ k : ℝ, 0 ≤ 1 - transmissionProb θ k n ∧
        1 - transmissionProb θ k n ≤ 4 * (n : ℝ) ^ 2 * (1 - θ) ^ 2 := by
    intro θ hθ0 k
    refine ⟨by linarith [transmissionProb_le_one (ne_of_gt hθ0) k n], ?_⟩
    by_cases hfar : 1 / (2 * (n : ℝ)) ≤ |θ - 1|
    · have h1 : 1 ≤ 4 * (n : ℝ) ^ 2 * (1 - θ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hfar 2
        rw [sq_abs, div_pow, one_pow, div_le_iff₀ (by positivity)] at hsq
        nlinarith [show (1 - θ) ^ 2 = (θ - 1) ^ 2 by ring]
      linarith [transmissionProb_pos (ne_of_gt hθ0) k n]
    · push Not at hfar
      by_cases hn1 : n = 1
      · subst hn1; rw [transmissionProb_one (ne_of_gt hθ0) k]
        simp only [Nat.cast_one, one_pow, mul_one]
        rw [show 1 - 4 * θ ^ 2 / (θ ^ 2 + 1) ^ 2 =
            ((θ + 1) ^ 2 / (θ ^ 2 + 1) ^ 2) * (1 - θ) ^ 2 by
          field_simp [show (θ ^ 2 + 1) ^ 2 ≠ 0 by positivity]; ring]
        exact mul_le_mul_of_nonneg_right
          (by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ ^ 2)])
          (sq_nonneg _)
      · have hn2 : 2 ≤ n := by omega
        have hθ_quarter : |θ - 1| < 1 / 4 := by
          have h2n : (4 : ℝ) ≤ 2 * (n : ℝ) := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) h2n]
        have hθ_lb : 3 / 4 < θ := by linarith [(abs_lt.mp hθ_quarter).1]
        set α : ℝ := (1 + θ ^ 2) / (2 * θ) * Real.cos k
        have hα_ub : |α| ≤ 1 + 1 / (6 * (n : ℝ) ^ 2) := by
          dsimp [α]; rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + θ ^ 2) / (2 * θ))]
          have hmul := mul_le_of_le_one_right
            (by positivity : 0 ≤ (1 + θ ^ 2) / (2 * θ)) (Real.abs_cos_le_one k)
          have hid : (1 + θ ^ 2) / (2 * θ) = 1 + (θ - 1) ^ 2 / (2 * θ) := by
            field_simp [ne_of_gt hθ0]; ring
          have hrem : (θ - 1) ^ 2 / (2 * θ) ≤ 1 / (6 * (n : ℝ) ^ 2) := by
            have hsq : (θ - 1) ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hfar) 2
            rw [div_pow, one_pow, le_div_iff₀ (by positivity)] at hsq
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          linarith
        have hU_sq : ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α) ^ 2 ≤ (16 / 9) * (n : ℝ) ^ 2 := by
          have hU := abs_eval_U_le_four_thirds_succ hn2 hα_ub
          nlinarith [sq_abs ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α),
            abs_nonneg ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α)]
        have hpref : (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2) ≤ (9 / 4) * (1 - θ) ^ 2 := by
          rw [show (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2) =
              ((1 + θ) ^ 2 / (4 * θ ^ 2)) * (1 - θ) ^ 2 by field_simp [ne_of_gt hθ0]; ring]
          exact mul_le_mul_of_nonneg_right
            (by rw [div_le_iff₀ (by positivity)]; nlinarith) (sq_nonneg _)
        set β : ℝ := ((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) * ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α) ^ 2
        have hβ_ub : β ≤ 4 * (n : ℝ) ^ 2 * (1 - θ) ^ 2 :=
          le_trans (mul_le_mul hpref hU_sq (sq_nonneg _) (by positivity)) (by ring_nf; rfl)
        rw [thm3_chebyshev_transmissionProb (ne_of_gt hθ0) k hn,
          show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, show 1 - (1 + β)⁻¹ = β / (1 + β) by
            field_simp [ne_of_gt (by linarith [show 0 ≤ β by dsimp [β]; positivity] : 0 < 1 + β)]
            ring]
        exact le_trans (div_le_self (by dsimp [β]; positivity)
          (by linarith [show 0 ≤ β by dsimp [β]; positivity])) hβ_ub
  refine ⟨hunif_bound, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  set δ : ℝ := min (1 / 2) (Real.sqrt (ε / (4 * (n : ℝ) ^ 2)) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, by positivity, fun {θ} hθ k => ?_⟩
  rw [Real.dist_eq] at hθ ⊢
  obtain ⟨hnonneg, hub⟩ := hunif_bound
    (by linarith [(abs_lt.mp (lt_of_lt_of_le hθ (min_le_left _ _))).1] : 0 < θ) k
  rw [abs_of_nonneg hnonneg]
  have h1 : |θ - 1| < Real.sqrt (ε / (4 * (n : ℝ) ^ 2)) := by
    linarith [lt_of_lt_of_le hθ (min_le_right _ _), Real.sqrt_nonneg (ε / (4 * (n : ℝ) ^ 2))]
  have h2 := pow_lt_pow_left₀ h1 (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs, Real.sq_sqrt (by positivity)] at h2
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith [show (1 - θ) ^ 2 = (θ - 1) ^ 2 by ring]

end Papers.arxiv_2503_23837
