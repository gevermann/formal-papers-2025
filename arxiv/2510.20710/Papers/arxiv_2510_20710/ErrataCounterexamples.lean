module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.DistortionCovering
public import Papers.arxiv_2510_20710.ExtremalRepresentation

import Mathlib.Topology.Order.IntermediateValue

/-!
# Errata Counterexamples and Non-Vacuity Witnesses (`arXiv:2510.20710`)

Concrete and universal counterexamples (under standard Lean axioms) for five discrepancies in
Section 2 of Altınkaya and Yalçın, *On the inclusion properties for harmonic error functions*
(`arXiv:2510.20710`), together with a non-vacuity witness for the repaired theorems:

1. **Erratum 1 (Theorem 1, `SA_SY_2023_Harmonik.tex:164-173`)**: Condition `(2'1)`
   implies neither univalence nor sense-preservingness on $\mathbb{U}$, even with `b_1 = 0` and
   nonvanishing $C_\lambda^k \mathcal{ERF}(z)$ on $\mathbb{U} \setminus \{0\}$.
2. **Erratum 2 (Theorem 3, `SA_SY_2023_Harmonik.tex:315-336`)**: Both distortion bounds fail
   universally on $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ since `‖f z‖` is
   unbounded at every nonzero point of $\mathbb{U}$.
3. **Erratum 3 (Corollary 1, `SA_SY_2023_Harmonik.tex:374-384`)**: Even for univalent
   sense-preserving `f(z) = z - (1/5) z^5` at `k = 2, lam = 1, γ = 0`, the claimed covering disk
   omits `4 / 5`.
4. **Erratum 4 (Theorem 4, `SA_SY_2023_Harmonik.tex:386-409`)**: `literalPaperH` and
   `literalPaperG` violate `HasAlternatingForm` for even `n ≥ 2`, and countable combinations can
   diverge on $\mathbb{U} \setminus \{0\}$.
5. **Erratum 5 (Theorem 5 proof, `SA_SY_2023_Harmonik.tex:470-510`)**: The infinite convex
   combination in the proof of Theorem 5 can diverge at every nonzero point of $\mathbb{U}$.
6. **Non-vacuity (`nonvacuity_standing_hypotheses`)**: Jointly inhabits all parameters,
   univalence/operator bounds, nonzero coefficients, and the repaired weight lower bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Literal constant-sign extremal functions from Theorem 4 -/

section LiteralExtremal

/-- Literal constant-sign analytic extremal function from Theorem 4 of `arXiv:2510.20710`:
$h_1(z) = z$ and $h_n(z) = z - \frac{z^n}{W_A(n)}$ for $n \ge 2$. -/
def literalPaperH (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if n ≤ 1 then z else z - (((1 / coeffWeightA k lam γ n : ℝ) : ℂ) * z ^ n)

/-- Unfolding definition of `literalPaperH`. -/
theorem literalPaperH_def (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    literalPaperH k lam γ n = fun z : ℂ ↦
      if n ≤ 1 then z else z - (((1 / coeffWeightA k lam γ n : ℝ) : ℂ) * z ^ n) := by rfl

/-- Pointwise evaluation of `literalPaperH`. -/
@[simp, grind =]
theorem literalPaperH_apply (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) :
    literalPaperH k lam γ n z =
      if n ≤ 1 then z else z - (((1 / coeffWeightA k lam γ n : ℝ) : ℂ) * z ^ n) := by rfl

/-- Literal constant-sign co-analytic extremal function from Theorem 4 of `arXiv:2510.20710`:
$g_n(z) = z + \frac{\overline{z}^n}{W_B(n)}$ for $n \ge 1$ (and $z$ at $n = 0$). -/
def literalPaperG (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then z
  else z + (((1 / coeffWeightB k lam γ n : ℝ) : ℂ) * starRingEnd ℂ (z ^ n))

/-- Unfolding definition of `literalPaperG`. -/
theorem literalPaperG_def (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    literalPaperG k lam γ n = fun z : ℂ ↦
      if n = 0 then z
      else z + (((1 / coeffWeightB k lam γ n : ℝ) : ℂ) * starRingEnd ℂ (z ^ n)) := by rfl

/-- Pointwise evaluation of `literalPaperG`. -/
@[simp, grind =]
theorem literalPaperG_apply (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) :
    literalPaperG k lam γ n z =
      if n = 0 then z
      else z + (((1 / coeffWeightB k lam γ n : ℝ) : ℂ) * starRingEnd ℂ (z ^ n)) := by rfl

end LiteralExtremal

/-! ### Shared private helpers -/

section Helpers

private lemma hasSum_ite_monomial (c z : ℂ) (n : ℕ) :
    HasSum (fun i : ℕ ↦ (if i = n then c else 0) * z ^ i) (c * z ^ n) :=
  (hasSum_ite_eq n (c * z ^ n)).congr_fun fun i ↦ by by_cases hi : i = n <;> simp [hi]

private lemma taylorCoeffZero_monomial (c : ℂ) (n j : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ c * z ^ n) j = if j = n then c else 0 :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_ite_monomial c z n) j

private lemma taylorCoeffZero_id_add_monomial (c : ℂ) (m j : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ (m + 2)) j =
      (if j = 1 then (1 : ℂ) else 0) + (if j = m + 2 then c else 0) :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ by
    have h1 : HasSum (fun i : ℕ ↦ (if i = 1 then (1 : ℂ) else 0) * z ^ i) z := by
      simpa using hasSum_ite_monomial 1 z 1
    exact (h1.add (hasSum_ite_monomial c z (m + 2))).congr_fun fun i ↦ by rw [add_mul]) j

private lemma isNormalizedAnalytic_id : Complex.IsNormalizedAnalytic (fun z : ℂ ↦ z) := by
  rw [Complex.isNormalizedAnalytic_iff]
  exact ⟨differentiableOn_id, rfl, (hasDerivAt_id (0 : ℂ)).deriv⟩

private lemma isNormalizedAnalytic_id_add_monomial (c : ℂ) (m : ℕ) :
    Complex.IsNormalizedAnalytic (fun z : ℂ ↦ z + c * z ^ (m + 2)) := by
  rw [Complex.isNormalizedAnalytic_iff]
  refine ⟨(differentiable_id.add ((differentiable_pow (m + 2)).const_mul c)).differentiableOn,
    by simp, ?_⟩
  have h2 : HasDerivAt (fun z : ℂ ↦ c * z ^ (m + 2)) 0 0 := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 2) (0 : ℂ)).const_mul c
  simpa using ((hasDerivAt_id (0 : ℂ)).fun_add h2).deriv

private lemma coeff_id_add_monomial (c : ℂ) (m : ℕ) :
    let f : ℂ → ℂ := fun z ↦ z + c * z ^ (m + 2)
    IsInClassH f ∧
      (∀ j : ℕ, harmonicCoeffA f j =
        (if j = 1 then (1 : ℂ) else 0) + (if j = m + 2 then c else 0)) ∧
      (∀ j : ℕ, harmonicCoeffB f j = 0) := by
  intro f
  have heq : Set.EqOn f (fun z ↦ (z + c * z ^ (m + 2)) + starRingEnd ℂ (0 : ℂ))
      (Metric.ball 0 1) := fun z _ ↦ by simp [f]
  refine ⟨⟨_, 0, isNormalizedAnalytic_id_add_monomial c m, differentiableOn_const 0, rfl, heq⟩,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [harmonicCoeffA_eq_of_eqOn (isNormalizedAnalytic_id_add_monomial c m)
      (differentiableOn_const 0) rfl heq j, taylorCoeffZero_id_add_monomial c m j]
  · rw [harmonicCoeffB_eq_of_eqOn (isNormalizedAnalytic_id_add_monomial c m)
      (differentiableOn_const 0) rfl heq j]
    simp [Complex.taylorCoeffZero_def]

private lemma alShaqsiDarusErF_ne_zero_of_eshBar {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hb1 : ‖harmonicCoeffB f 1‖ < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    alShaqsiDarusErF k lam f w ≠ 0 := by
  have halt := (isInClassESHBar_iff.mp hbar).1
  have hSH := alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo hγ0 hγ1
    (hasAlternatingForm_iff.mp halt).1 ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt).mp hbar)
    hb1
  exact fun heq ↦ hw0 ((isInClassSH_iff.mp hSH).2.1 hw (Metric.mem_ball_self zero_lt_one)
    (heq.trans (isInClassSH_iff.mp hSH).1.map_zero.symm))

private lemma eshBar_id_add_alt_monomial {k lam : ℕ} {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha : 0 ≤ a) (m : ℕ) (hwa : coeffWeightA k lam γ (m + 2) * a ≤ 1) :
    let f : ℂ → ℂ := fun z ↦ z + ((((-1 : ℝ) ^ (m + 2) * a : ℝ) : ℂ) * z ^ (m + 2))
    IsInClassH f ∧ HasAlternatingForm f ∧ CoeffSumLeTwo k lam γ f ∧
      IsInClassESHBar k lam γ f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → alShaqsiDarusErF k lam f w ≠ 0) := by
  intro f
  let c : ℂ := (((-1 : ℝ) ^ (m + 2) * a : ℝ) : ℂ)
  obtain ⟨hfH, hA, hB⟩ := coeff_id_add_monomial c m
  change IsInClassH f at hfH
  change ∀ j : ℕ, harmonicCoeffA f j =
    (if j = 1 then (1 : ℂ) else 0) + (if j = m + 2 then c else 0) at hA
  change ∀ j : ℕ, harmonicCoeffB f j = 0 at hB
  have hc_norm : ‖c‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg ha]
  have halt : HasAlternatingForm f := by
    refine ⟨hfH, fun j ↦ ?_, fun j ↦ by simp [hB (j + 1)]⟩
    have hj1 : j + 2 ≠ 1 := by omega
    rw [hA (j + 2)]; by_cases hjm : j = m
    · subst hjm; simp only [hj1, ↓reduceIte, zero_add, hc_norm]; rfl
    · have hne : j + 2 ≠ m + 2 := by omega
      simp only [hj1, hne, ↓reduceIte, add_zero, norm_zero, mul_zero, Complex.ofReal_zero]
  have hc : CoeffSumLeTwo k lam γ f := by
    rw [coeffSumLeTwo_iff_tail hγ0 hγ1 hfH]
    have hAterm : (fun j : ℕ ↦ coeffWeightA k lam γ (j + 2) * ‖harmonicCoeffA f (j + 2)‖) =
        fun j : ℕ ↦ if j = m then coeffWeightA k lam γ (m + 2) * a else 0 := by
      ext j; have hj1 : j + 2 ≠ 1 := by omega
      rw [hA (j + 2)]; by_cases hjm : j = m
      · subst hjm; simp only [hj1, ↓reduceIte, zero_add, hc_norm]
      · have hne : j + 2 ≠ m + 2 := by omega
        simp only [hj1, hne, ↓reduceIte, add_zero, norm_zero, mul_zero, hjm]
    have hBterm : (fun j : ℕ ↦ coeffWeightB k lam γ (j + 1) * ‖harmonicCoeffB f (j + 1)‖) =
        fun _ ↦ (0 : ℝ) := funext fun j ↦ by simp [hB (j + 1)]
    rw [hAterm, hBterm]
    exact ⟨(hasSum_ite_eq m _).summable, summable_zero,
      by rw [(hasSum_ite_eq m _).tsum_eq, tsum_zero, add_zero]; exact hwa⟩
  have hbar := (isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt).mpr hc
  have hB1 : harmonicCoeffB f 1 = 0 := hB 1
  exact ⟨hfH, halt, hc, hbar, hB1, fun w hw hw0 ↦
    alShaqsiDarusErF_ne_zero_of_eshBar hγ0 hγ1 hbar (by simp [hB1]) hw hw0⟩

private lemma eshBar_id_sub_odd_monomial {k lam : ℕ} {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha : 0 ≤ a) (j : ℕ) (hwa : coeffWeightA k lam γ (2 * j + 3) * a ≤ 1) :
    let f : ℂ → ℂ := fun z ↦ z - (a : ℂ) * z ^ (2 * j + 3)
    HasAlternatingForm f ∧ CoeffSumLeTwo k lam γ f ∧ IsInClassESHBar k lam γ f ∧
      harmonicCoeffB f 1 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → alShaqsiDarusErF k lam f w ≠ 0) := by
  intro f
  have hmain := eshBar_id_add_alt_monomial hγ0 hγ1 ha (2 * j + 1)
    (by simpa [Nat.add_assoc] using hwa)
  have hfeq : f = fun z : ℂ ↦
      z + ((((-1 : ℝ) ^ ((2 * j + 1) + 2) * a : ℝ) : ℂ) * z ^ ((2 * j + 1) + 2)) := by
    ext z
    have hodd : (-1 : ℝ) ^ ((2 * j + 1) + 2) = -1 := by
      rw [show (2 * j + 1) + 2 = 2 * (j + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hodd]; dsimp only [f]; push_cast; rw [show (2 * j + 1) + 2 = 2 * j + 3 by omega]; ring
  rw [← hfeq] at hmain
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

private lemma isInClassSH_id_add_monomial {c : ℂ} (m : ℕ) (hc : ((m + 2 : ℕ) : ℝ) * ‖c‖ ≤ 1) :
    IsInClassSH (fun z : ℂ ↦ z + c * z ^ (m + 2)) := by
  let f : ℂ → ℂ := fun z ↦ z + c * z ^ (m + 2)
  obtain ⟨hfH, hA, hB⟩ := coeff_id_add_monomial c m
  change IsInClassH f at hfH
  change ∀ j : ℕ, harmonicCoeffA f j =
    (if j = 1 then (1 : ℂ) else 0) + (if j = m + 2 then c else 0) at hA
  change ∀ j : ℕ, harmonicCoeffB f j = 0 at hB
  have hAterm : (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (j + 2)‖) =
      fun j : ℕ ↦ if j = m then ((m + 2 : ℕ) : ℝ) * ‖c‖ else 0 := by
    ext j; have hj1 : j + 2 ≠ 1 := by omega
    rw [hA (j + 2)]; by_cases hjm : j = m
    · subst hjm; simp only [hj1, ↓reduceIte, zero_add]
    · have hne : j + 2 ≠ m + 2 := by omega
      simp only [hj1, hne, ↓reduceIte, add_zero, norm_zero, mul_zero, hjm]
  have hBterm : (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖harmonicCoeffB f (j + 1)‖) =
      fun _ ↦ (0 : ℝ) := funext fun j ↦ by simp [hB (j + 1)]
  have hB1 : harmonicCoeffB f 1 = 0 := hB 1
  change IsInClassSH f
  refine isInClassSH_of_deriv_coeff_sum_le_one hfH (by simp [hB1])
    (hAterm ▸ (hasSum_ite_eq m _).summable) (hBterm ▸ summable_zero) ?_
  rw [hAterm, hBterm, (hasSum_ite_eq m _).tsum_eq, tsum_zero, add_zero]; exact hc

private lemma norm_extremalH_ge {k lam : ℕ} {γ : ℝ} (hγ1 : γ < 1) {n : ℕ} (hn : 2 ≤ n)
    (z : ℂ) : ‖z‖ ^ n / coeffWeightA k lam γ n - ‖z‖ ≤ ‖extremalH k lam γ n z‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hw := coeffWeightA_pos k lam hγ1 (by omega : 1 ≤ m + 2)
  have hfeq : extremalH k lam γ (m + 2) z =
      ((((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ) * z ^ (m + 2)) - (-z) := by
    rw [extremalH_add_two]; ring
  have hterm :
      ‖((((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ) * z ^ (m + 2))‖ =
        ‖z‖ ^ (m + 2) / coeffWeightA k lam γ (m + 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, abs_of_pos hw, norm_pow, one_div, inv_mul_eq_div]
  have hrev := norm_sub_norm_le
    (((((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ) * z ^ (m + 2))) (-z)
  rwa [← hfeq, norm_neg, hterm] at hrev

private lemma choose_add_le_pow (m lam : ℕ) : Nat.choose (m + lam) lam ≤ (m + 1) ^ lam := by
  induction lam with
  | zero => simp
  | succ l ih =>
    have hmul :
        (l + 1) * Nat.choose (m + l + 1) (l + 1) = (m + l + 1) * Nat.choose (m + l) l := by
      linarith [Nat.add_one_mul_choose_eq (m + l) l]
    have hlin : m + l + 1 ≤ (l + 1) * (m + 1) := by nlinarith
    have hle : (m + l + 1) * Nat.choose (m + l) l ≤
        (l + 1) * ((m + 1) * Nat.choose (m + l) l) :=
      (Nat.mul_le_mul_right _ hlin).trans_eq (Nat.mul_assoc _ _ _)
    have hstep : Nat.choose (m + (l + 1)) (l + 1) ≤ (m + 1) * Nat.choose (m + l) l := by
      rw [show m + (l + 1) = m + l + 1 by omega]
      exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) (Nat.succ_pos l)
    exact hstep.trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' (m + 1) l).symm)

private lemma tendsto_pow_mul_coeffWeightA_zero (k lam : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ ↦ B ^ n * coeffWeightA k lam γ n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (lam + k + 1) / (2 : ℝ) ^ m)
      atTop (𝓝 0) := by
    have hm := ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_const_div_const_pow_of_one_lt (lam + k + 1) one_lt_two)).const_mul (2 : ℝ)
    rw [mul_zero] at hm; exact hm.congr fun m ↦ by rw [pow_succ]; ring
  have h2 : Tendsto (fun m : ℕ ↦ (2 * B) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (2 * B)).tendsto_atTop_zero
  have hdom : Tendsto (fun m : ℕ ↦ (B / (1 - γ)) *
      (((m + 1 : ℕ) : ℝ) ^ (lam + k + 1) / (2 : ℝ) ^ m *
        ((2 * B) ^ m / (m.factorial : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.mul h2).const_mul (B / (1 - γ))
  have h1γ : 0 < 1 - γ := by linarith
  refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg hB _)
    (coeffWeightA_nonneg k lam hγ1 (m + 1))) (fun m ↦ ?_) hdom
  rw [coeffWeightA_succ, erOpWeight_succ]
  have hch : ((Nat.choose (m + lam) lam : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ lam := by
    exact_mod_cast choose_add_le_pow m lam
  have h2m1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnum_le : ((m + 1 : ℕ) : ℝ) - γ ≤ ((m + 1 : ℕ) : ℝ) := by linarith
  have hnum_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) - γ := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hpow2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  calc B ^ (m + 1) * ((((Nat.choose (m + lam) lam : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k /
          (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) * (((m + 1 : ℕ) : ℝ) - γ) / (1 - γ))
      ≤ B ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) ^ lam * ((m + 1 : ℕ) : ℝ) ^ k /
          (1 * (m.factorial : ℝ))) * ((m + 1 : ℕ) : ℝ) / (1 - γ)) := by gcongr
    _ = (B / (1 - γ)) * (((m + 1 : ℕ) : ℝ) ^ (lam + k + 1) / (2 : ℝ) ^ m *
          ((2 * B) ^ m / (m.factorial : ℝ))) := by
        rw [pow_succ' B m, one_mul, mul_pow, pow_add, pow_add, pow_one]
        field_simp [h1γ.ne', hpow2_ne, hfac_pos.ne']

private lemma coeffWeightA_1_1_0_5 : coeffWeightA 1 1 0 5 = 125 / 216 := by
  have h := coeffWeightA_succ 1 1 0 4
  change coeffWeightA 1 1 0 5 = _ at h
  rw [h, erOpWeight_succ, show Nat.choose (4 + 1) 1 = 5 by decide,
    show Nat.factorial 4 = 24 by decide]; norm_num

end Helpers

/-! ### Erratum 1: Univalence and sense-preservingness fail in Theorem 1 -/

section Erratum1

private lemma not_injOn_not_sensePreserving_id_sub_odd_pow {c r : ℝ} (hc0 : 0 < c)
    (hr0 : 0 < r) (hr1 : r < 1) {j : ℕ} (hc_gt : 1 < c * r ^ (2 * j + 2)) :
    let f : ℂ → ℂ := fun z ↦ z - (c : ℂ) * z ^ (2 * j + 3)
    ¬ Set.InjOn f (Metric.ball (0 : ℂ) 1) ∧
      ¬ Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1) := by
  intro f
  let n : ℕ := 2 * j + 3
  have hn1 : 1 ≤ n - 1 := by dsimp only [n]; omega
  have hpow_fac : ∀ x : ℝ, x ^ n = x * x ^ (n - 1) := fun x ↦ by
    conv_lhs => rw [show n = (n - 1) + 1 by dsimp only [n]; omega, pow_succ']
  constructor
  · intro hinj
    let x₁ : ℝ := min (r / 2) ((2 * c)⁻¹)
    have hx₁_pos : 0 < x₁ := lt_min (half_pos hr0) (inv_pos.mpr (by linarith))
    have hx₁_le1 : x₁ ≤ 1 := (min_le_left _ _).trans (by linarith)
    have hpow_le : x₁ ^ (n - 1) ≤ x₁ := by
      simpa using pow_le_pow_of_le_one hx₁_pos.le hx₁_le1 hn1
    have hc_x₁ : c * x₁ ^ (n - 1) ≤ 1 / 2 := by
      have h1 : c * x₁ ^ (n - 1) ≤ c * x₁ := mul_le_mul_of_nonneg_left hpow_le hc0.le
      have h2 : c * x₁ ≤ c * (2 * c)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
      have h3 : c * (2 * c)⁻¹ = 1 / 2 := by field_simp [hc0.ne']
      linarith
    let phi : ℝ → ℝ := fun x ↦ x - c * x ^ n
    have hphi_x₁ : 0 < phi x₁ := by
      rw [show phi x₁ = x₁ * (1 - c * x₁ ^ (n - 1)) by dsimp only [phi]; rw [hpow_fac]; ring]
      exact mul_pos hx₁_pos (by linarith)
    have hphi_r : phi r < 0 := by
      rw [show phi r = r * (1 - c * r ^ (2 * j + 2)) by
        dsimp only [phi]; rw [hpow_fac, show n - 1 = 2 * j + 2 by dsimp only [n]; omega]; ring]
      exact mul_neg_of_pos_of_neg hr0 (by linarith)
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc'
      ((min_le_left _ _).trans_lt (half_lt_self hr0)).le
      (by dsimp only [phi]; fun_prop : ContinuousOn phi (Set.Icc x₁ r)) ⟨hphi_r.le, hphi_x₁.le⟩
    have hx₀_pos : 0 < x₀ := hx₁_pos.trans_le hx₀_mem.1
    have hx₀_ball : (x₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]
      exact hx₀_mem.2.trans_lt hr1
    have hfx₀ : f (x₀ : ℂ) = 0 := by
      rw [show f (x₀ : ℂ) = ((phi x₀ : ℝ) : ℂ) by dsimp only [f, phi, n]; push_cast; ring,
        hx₀_eq, Complex.ofReal_zero]
    exact hx₀_pos.ne' (Complex.ofReal_eq_zero.mp (hinj hx₀_ball (Metric.mem_ball_self zero_lt_one)
      (hfx₀.trans (by simp [f, zero_pow (by omega : 2 * j + 3 ≠ 0)]))))
  · intro hsp
    let psi : ℝ → ℝ := fun x ↦ 1 - c * (n : ℝ) * x ^ (n - 1)
    have hpsi0 : 0 < psi 0 := by simp [psi, zero_pow (by dsimp only [n]; omega : n - 1 ≠ 0)]
    have hpsi_r : psi r < 0 := by
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp only [n]; omega : 3 ≤ n)
      rw [show psi r = 1 - (n : ℝ) * (c * r ^ (2 * j + 2)) by
        dsimp only [psi]; rw [show n - 1 = 2 * j + 2 by dsimp only [n]; omega]; ring]; nlinarith
    obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc' hr0.le
      (by dsimp only [psi]; fun_prop : ContinuousOn psi (Set.Icc 0 r)) ⟨hpsi_r.le, hpsi0.le⟩
    have hx₂_ball : (x₂ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx₂_mem.1]
      exact hx₂_mem.2.trans_lt hr1
    have hd : HasDerivAt f ((psi x₂ : ℝ) : ℂ) (x₂ : ℂ) := by
      have hpow := (hasDerivAt_pow n (x₂ : ℂ)).const_mul (c : ℂ)
      exact (show 1 - (c : ℂ) * ((n : ℂ) * (x₂ : ℂ) ^ (n - 1)) = ((psi x₂ : ℝ) : ℂ) by
        dsimp only [psi]; push_cast; ring) ▸ (hasDerivAt_id (x₂ : ℂ)).fun_sub hpow
    have hlt := (Complex.isSensePreservingOn_iff.mp hsp) (x₂ : ℂ) hx₂_ball
    rw [Complex.planarWirtingerDerivBar_of_hasDerivAt hd,
      Complex.planarWirtingerDeriv_of_hasDerivAt hd, hx₂_eq, Complex.ofReal_zero, norm_zero] at hlt
    exact lt_irrefl (0 : ℝ) hlt

/-- Concrete counterexample to Theorem 1: for `k = 1, lam = 1, γ = 0`,
`f(z) = z - (17/10) z^5` satisfies `HasAlternatingForm f`, `CoeffSumLeTwo 1 1 0 f`,
`IsInClassESHBar 1 1 0 f`, `b_1 = 0`, and nonvanishing `alShaqsiDarusErF 1 1 f z` on
`Metric.ball 0 1 \ {0}`, yet `f` is neither injective nor sense-preserving on `Metric.ball 0 1`.
-/
theorem erratum1_concrete_counterexample :
    let f : ℂ → ℂ := fun z ↦ z - (17 / 10 : ℂ) * z ^ 5
    HasAlternatingForm f ∧ CoeffSumLeTwo 1 1 0 f ∧ IsInClassESHBar 1 1 0 f ∧
      harmonicCoeffB f 1 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → alShaqsiDarusErF 1 1 f z ≠ 0) ∧
      ¬ Set.InjOn f (Metric.ball (0 : ℂ) 1) ∧
      ¬ Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1) := by
  intro f
  have hmain := eshBar_id_sub_odd_monomial (k := 1) (lam := 1) (γ := 0) (a := 17 / 10)
    (le_refl 0) zero_lt_one (by norm_num) 1
    (by rw [show 2 * 1 + 3 = 5 by rfl, coeffWeightA_1_1_0_5]; norm_num)
  have hbad := not_injOn_not_sensePreserving_id_sub_odd_pow (c := 17 / 10) (r := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (j := 1) (by norm_num)
  have hfeq : f = fun z : ℂ ↦ z - ((17 / 10 : ℝ) : ℂ) * z ^ (2 * 1 + 3) := by
    ext z; dsimp only [f]; norm_num
  rw [← hfeq] at hmain hbad
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, hbad.1, hbad.2⟩

/-- Universal refutation of univalence and sense-preservingness in Theorem 1:
for every `k, lam : ℕ` and `0 ≤ γ < 1`, there exists `f` satisfying `HasAlternatingForm f`,
`CoeffSumLeTwo k lam γ f`, `IsInClassESHBar k lam γ f`, `harmonicCoeffB f 1 = 0`, and
`∀ z ∈ Metric.ball 0 1, z ≠ 0 → alShaqsiDarusErF k lam f z ≠ 0`, yet `f` is neither
injective nor sense-preserving on `Metric.ball 0 1`. -/
theorem not_theorem1_univalent_sensePreserving (k lam : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ f : ℂ → ℂ, HasAlternatingForm f ∧ CoeffSumLeTwo k lam γ f ∧
      IsInClassESHBar k lam γ f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → alShaqsiDarusErF k lam f z ≠ 0) ∧
      ¬ Set.InjOn f (Metric.ball (0 : ℂ) 1) ∧
      ¬ Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1) := by
  have htend := tendsto_pow_mul_coeffWeightA_zero k lam hγ0 hγ1 (B := 2) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  let n : ℕ := 2 * N + 3
  have hw_pos : 0 < coeffWeightA k lam γ n :=
    coeffWeightA_pos k lam hγ1 (by dsimp only [n]; omega)
  have hlt : (2 : ℝ) ^ n * coeffWeightA k lam γ n < 1 / 2 := by
    have h := hN n (by dsimp only [n]; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hw_pos.le)] at h
  have hpow_lt : (2 : ℝ) ^ (2 * N + 2) * coeffWeightA k lam γ n < 1 := by
    have hle : (2 : ℝ) ^ (2 * N + 2) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [n]; omega)
    nlinarith
  let c : ℝ := 1 / coeffWeightA k lam γ n
  have hc0 : 0 < c := div_pos one_pos hw_pos
  have hc_gt : 1 < c * (1 / 2 : ℝ) ^ (2 * N + 2) := by
    rw [show c * (1 / 2 : ℝ) ^ (2 * N + 2) =
        1 / ((2 : ℝ) ^ (2 * N + 2) * coeffWeightA k lam γ n) by
      dsimp only [c]; rw [one_div_pow]; ring]
    exact one_lt_one_div (mul_pos (by positivity) hw_pos) hpow_lt
  have hwa : coeffWeightA k lam γ (2 * N + 3) * c ≤ 1 := by
    dsimp only [c, n]; rw [mul_one_div_cancel hw_pos.ne']
  have hmain := eshBar_id_sub_odd_monomial hγ0 hγ1 hc0.le N hwa
  have hbad := not_injOn_not_sensePreserving_id_sub_odd_pow hc0 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hc_gt
  exact ⟨_, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, hbad.1, hbad.2⟩

end Erratum1

/-! ### Erratum 2: Upper and lower distortion bounds fail in Theorem 3 -/

section Erratum2

/-- Concrete upper-distortion counterexample for Theorem 3 (`SA_SY_2023_Harmonik.tex:315-336`):
for `k = 1, lam = 1, γ = 0`, `f(z) = z + (21/32) z^4` belongs to `IsInClassESHBar 1 1 0`
(with `b_1 = 0` and nonvanishing `alShaqsiDarusErF`) and exceeds the claimed upper bound at
`z = 9 / 10`. -/
theorem erratum2_concrete_upper :
    let f : ℂ → ℂ := fun z ↦ z + (21 / 32 : ℂ) * z ^ 4
    let z : ℂ := 9 / 10
    z ∈ Metric.ball (0 : ℂ) 1 ∧ HasAlternatingForm f ∧ CoeffSumLeTwo 1 1 0 f ∧
      IsInClassESHBar 1 1 0 f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → alShaqsiDarusErF 1 1 f w ≠ 0) ∧
      (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ +
        paperDistortionCoeff 1 1 0 ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 < ‖f z‖ := by
  intro f z
  have hw : coeffWeightA 1 1 0 4 = 32 / 21 := by
    have h := coeffWeightA_succ 1 1 0 3; change coeffWeightA 1 1 0 4 = _ at h
    rw [h, erOpWeight_succ, show Nat.choose (3 + 1) 1 = 4 by decide,
      show Nat.factorial 3 = 6 by decide]; norm_num
  have hmain := eshBar_id_add_alt_monomial (k := 1) (lam := 1) (γ := 0) (a := 21 / 32)
    (le_refl 0) zero_lt_one (by norm_num) 2 (by rw [hw]; norm_num)
  have hfeq : f = fun w : ℂ ↦
      w + ((((-1 : ℝ) ^ (2 + 2) * (21 / 32 : ℝ) : ℝ) : ℂ) * w ^ (2 + 2)) := by
    ext w; dsimp only [f]; norm_num [show (2 + 2 : ℕ) = 4 by rfl]
  rw [← hfeq] at hmain
  have hfz : ‖f z‖ = (9 / 10 : ℝ) + (21 / 32 : ℝ) * (9 / 10 : ℝ) ^ 4 := by
    rw [show f z = (((9 / 10 : ℝ) + (21 / 32 : ℝ) * (9 / 10 : ℝ) ^ 4 : ℝ) : ℂ) by
      dsimp only [f, z]; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨by dsimp only [z]; rw [mem_ball_zero_iff]; norm_num, hmain.2.1, hmain.2.2.1,
    hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2, ?_⟩
  rw [hmain.2.2.2.2.1, norm_zero, show ‖z‖ = 9 / 10 by dsimp only [z]; norm_num,
    hfz, paperDistortionCoeff_def]; norm_num

/-- Concrete lower-distortion counterexample for Theorem 3 (`SA_SY_2023_Harmonik.tex:315-336`):
for `k = 1, lam = 1, γ = 0`, `f(z) = z - (216/125) z^5` belongs to `IsInClassESHBar 1 1 0`
(with `b_1 = 0` and nonvanishing `alShaqsiDarusErF`) and falls below the claimed lower bound at
`z = 9 / 10`. -/
theorem erratum2_concrete_lower :
    let f : ℂ → ℂ := fun z ↦ z - (216 / 125 : ℂ) * z ^ 5
    let z : ℂ := 9 / 10
    z ∈ Metric.ball (0 : ℂ) 1 ∧ HasAlternatingForm f ∧ CoeffSumLeTwo 1 1 0 f ∧
      IsInClassESHBar 1 1 0 f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → alShaqsiDarusErF 1 1 f w ≠ 0) ∧
      ‖f z‖ < (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ -
        paperDistortionCoeff 1 1 0 ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 := by
  intro f z
  have hmain := eshBar_id_sub_odd_monomial (k := 1) (lam := 1) (γ := 0) (a := 216 / 125)
    (le_refl 0) zero_lt_one (by norm_num) 1
    (by rw [show 2 * 1 + 3 = 5 by rfl, coeffWeightA_1_1_0_5]; norm_num)
  have hfeq : f = fun w : ℂ ↦ w - ((216 / 125 : ℝ) : ℂ) * w ^ (2 * 1 + 3) := by
    ext w; dsimp only [f]; norm_num
  rw [← hfeq] at hmain
  have hfz : ‖f z‖ = |(9 / 10 : ℝ) - (216 / 125 : ℝ) * (9 / 10 : ℝ) ^ 5| := by
    rw [show f z = (((9 / 10 : ℝ) - (216 / 125 : ℝ) * (9 / 10 : ℝ) ^ 5 : ℝ) : ℂ) by
      dsimp only [f, z]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨by dsimp only [z]; rw [mem_ball_zero_iff]; norm_num, hmain.1, hmain.2.1,
    hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, ?_⟩
  rw [hmain.2.2.2.1, norm_zero, show ‖z‖ = 9 / 10 by dsimp only [z]; norm_num,
    hfz, paperDistortionCoeff_def]; norm_num

/-- Unboundedness of `‖f z‖` on `IsInClassESHBar k lam γ` at every nonzero point `z : ℂ` (in
particular on the punctured unit disk `Metric.ball 0 1 \ {0}`), for all `k, lam : ℕ` and
`0 ≤ γ < 1`. -/
theorem unbounded_norm_on_classESHBar (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {z : ℂ} (hz0 : z ≠ 0) (M : ℝ) :
    ∃ f : ℂ → ℂ, IsInClassESHBar k lam γ f ∧ harmonicCoeffB f 1 = 0 ∧ M < ‖f z‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let T : ℝ := 1 + max 0 (M + ‖z‖)
  have hT_pos : 0 < T := by linarith [le_max_left (0 : ℝ) (M + ‖z‖)]
  have htend := tendsto_pow_mul_coeffWeightA_zero k lam hγ0 hγ1 (inv_nonneg.mpr hz_pos.le)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend T⁻¹ (inv_pos.mpr hT_pos)
  let n : ℕ := N + 2
  have hw_pos : 0 < coeffWeightA k lam γ n :=
    coeffWeightA_pos k lam hγ1 (by dsimp only [n]; omega)
  have hlt : ‖z‖⁻¹ ^ n * coeffWeightA k lam γ n < T⁻¹ := by
    have h := hN n (by dsimp only [n]; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hw_pos.le)] at h
  have hmul : T * coeffWeightA k lam γ n < ‖z‖ ^ n := by
    rw [inv_pow, inv_mul_lt_iff₀ (pow_pos hz_pos n)] at hlt
    calc T * coeffWeightA k lam γ n
        < T * (‖z‖ ^ n * T⁻¹) := mul_lt_mul_of_pos_left hlt hT_pos
      _ = ‖z‖ ^ n := by rw [mul_left_comm, mul_inv_cancel₀ hT_pos.ne', mul_one]
  have hdiv : M + ‖z‖ < ‖z‖ ^ n / coeffWeightA k lam γ n :=
    (lt_div_iff₀ hw_pos).mpr ((mul_lt_mul_of_pos_right
      (by linarith [le_max_right (0 : ℝ) (M + ‖z‖)]) hw_pos).trans hmul)
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  have hrev := norm_extremalH_ge (k := k) (lam := lam) hγ1 (n := n) hn2 z
  exact ⟨extremalH k lam γ n, isInClassESHBar_extremalH hγ0 hγ1 (by dsimp only [n]; omega),
    harmonicCoeffB_extremalH k lam γ n 1, by linarith⟩

/-- Universal refutation of the upper distortion bound in Theorem 3
(`SA_SY_2023_Harmonik.tex:315-336`): for every `k, lam : ℕ` and `0 ≤ γ < 1`, there exist
`f ∈ IsInClassESHBar k lam γ` (with `b_1 = 0` and nonvanishing `alShaqsiDarusErF`) and
`z ∈ Metric.ball 0 1` violating the upper bound. -/
theorem not_theorem3_upper_distortion (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ f : ℂ → ℂ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      IsInClassESHBar k lam γ f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → alShaqsiDarusErF k lam f w ≠ 0) ∧
      (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ +
        paperDistortionCoeff k lam γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 < ‖f z‖ := by
  let z : ℂ := 1 / 2
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by dsimp only [z]; rw [mem_ball_zero_iff]; norm_num
  let M : ℝ := (1 + 0) * ‖z‖ + paperDistortionCoeff k lam γ 0 * ‖z‖ ^ 2
  obtain ⟨f, hbar, hb1, hM⟩ :=
    unbounded_norm_on_classESHBar (z := z) k lam hγ0 hγ1 (by dsimp only [z]; norm_num) M
  refine ⟨f, z, hz_ball, hbar, hb1, fun w hw hw0 ↦
    alShaqsiDarusErF_ne_zero_of_eshBar hγ0 hγ1 hbar (by simp [hb1]) hw hw0, ?_⟩
  simpa [M, hb1] using hM

/-- Universal refutation of the lower distortion bound in Theorem 3
(`SA_SY_2023_Harmonik.tex:315-336`): for every `k, lam : ℕ` and `0 ≤ γ < 1`, there exist
`f ∈ IsInClassESHBar k lam γ` (with `b_1 = 0` and nonvanishing `alShaqsiDarusErF`) and
`z ∈ Metric.ball 0 1` violating the lower bound. -/
theorem not_theorem3_lower_distortion (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ f : ℂ → ℂ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      IsInClassESHBar k lam γ f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → alShaqsiDarusErF k lam f w ≠ 0) ∧
      ‖f z‖ < (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ -
        paperDistortionCoeff k lam γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 := by
  let C : ℝ := 1 + max 0 (paperDistortionCoeff k lam γ 0)
  have hC1 : 1 ≤ C := by linarith [le_max_left (0 : ℝ) (paperDistortionCoeff k lam γ 0)]
  have hC_pos : 0 < C := by linarith
  have htend := tendsto_pow_mul_coeffWeightA_zero k lam hγ0 hγ1 hC_pos.le
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  let n : ℕ := 2 * N + 3
  have hw_pos : 0 < coeffWeightA k lam γ n :=
    coeffWeightA_pos k lam hγ1 (by dsimp only [n]; omega)
  have hlt_n : C ^ n * coeffWeightA k lam γ n < 1 := by
    have h := hN n (by dsimp only [n]; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hC_pos.le _) hw_pos.le)] at h
  have hw_lt : coeffWeightA k lam γ n < (C⁻¹) ^ (n - 1) := by
    have hlt_pred : C ^ (n - 1) * coeffWeightA k lam γ n < 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (by dsimp only [n]; omega))
        hw_pos.le).trans_lt hlt_n
    simpa [inv_pow, one_div] using (lt_div_iff₀' (pow_pos hC_pos (n - 1))).mpr hlt_pred
  let r₀ : ℝ := (coeffWeightA k lam γ n) ^ (((n - 1 : ℕ) : ℝ)⁻¹)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hw_pos _
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by dsimp only [n]; omega : 0 < n - 1)
  have hr₀_lt_inv : r₀ < C⁻¹ := by
    have hrhs : ((C⁻¹) ^ (n - 1)) ^ (((n - 1 : ℕ) : ℝ)⁻¹) = C⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hC_pos.le),
        mul_inv_cancel₀ hn1_pos.ne', Real.rpow_one]
    exact hrhs ▸ Real.rpow_lt_rpow hw_pos.le hw_lt (inv_pos.mpr hn1_pos)
  have hz_ball : (r₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    exact hr₀_lt_inv.trans_le (inv_le_one_of_one_le₀ hC1)
  let f : ℂ → ℂ := extremalH k lam γ n
  have hbar : IsInClassESHBar k lam γ f :=
    isInClassESHBar_extremalH hγ0 hγ1 (by dsimp only [n]; omega)
  have hb1 : harmonicCoeffB f 1 = 0 := harmonicCoeffB_extremalH k lam γ n 1
  have hfz0 : f (r₀ : ℂ) = 0 := by
    have hodd : (-1 : ℝ) ^ n = -1 := by
      rw [show n = 2 * (N + 1) + 1 by dsimp only [n]; omega, pow_succ, pow_mul]; norm_num
    dsimp only [f]; rw [show n = (2 * N + 1) + 2 by omega, extremalH_add_two,
      show (2 * N + 1) + 2 = n by omega, hodd]
    have hrn : r₀ ^ n = r₀ * coeffWeightA k lam γ n := by
      have hr₀_pow : r₀ ^ (n - 1) = coeffWeightA k lam γ n := by
        dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le,
          inv_mul_cancel₀ hn1_pos.ne', Real.rpow_one]
      conv_lhs => rw [show n = (n - 1) + 1 by dsimp only [n]; omega, pow_succ]
      rw [hr₀_pow, mul_comm]
    have hreal : r₀ + (-1 / coeffWeightA k lam γ n) * r₀ ^ n = 0 := by
      rw [hrn]; field_simp [hw_pos.ne']; ring
    rw [show (r₀ : ℂ) + (((-1 : ℝ) / coeffWeightA k lam γ n : ℝ) : ℂ) * (r₀ : ℂ) ^ n =
      ((r₀ + (-1 / coeffWeightA k lam γ n) * r₀ ^ n : ℝ) : ℂ) by push_cast; ring, hreal,
      Complex.ofReal_zero]
  refine ⟨f, (r₀ : ℂ), hz_ball, hbar, hb1, fun w hw hw0 ↦
    alShaqsiDarusErF_ne_zero_of_eshBar hγ0 hγ1 hbar (by simp [hb1]) hw hw0, ?_⟩
  rw [hfz0, norm_zero, hb1, norm_zero, sub_zero, one_mul,
    show ‖(r₀ : ℂ)‖ = r₀ by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]]
  have hd_mul : paperDistortionCoeff k lam γ 0 * r₀ < 1 :=
    (mul_lt_mul_of_pos_right (by linarith [le_max_right (0 : ℝ) (paperDistortionCoeff k lam γ 0)])
      hr₀_pos).trans ((mul_lt_mul_of_pos_left hr₀_lt_inv hC_pos).trans_eq
        (mul_inv_cancel₀ hC_pos.ne'))
  linarith [mul_pos hr₀_pos (sub_pos.mpr hd_mul)]

end Erratum2

/-! ### Erratum 3: Covering disk fails in Corollary 1 -/

section Erratum3

/-- Concrete counterexample to Corollary 1 (`SA_SY_2023_Harmonik.tex:374-384`): for
`k = 2, lam = 1, γ = 0`, `f(z) = z - (1/5) z^5` satisfies `1 ≤ k`, `1 ≤ lam`, `0 ≤ γ < 1`,
`IsInClassESHBar k lam γ f`, `IsInClassSH f`, `harmonicCoeffB f 1 = 0`, and nonvanishing
`alShaqsiDarusErF k lam f z` on `Metric.ball 0 1 \ {0}`, yet `4 / 5` lies in the claimed covering
disk while `(4 / 5 : ℂ) ∉ f '' Metric.ball 0 1`. -/
theorem not_corollary1_covering :
    let k : ℕ := 2
    let lam : ℕ := 1
    let γ : ℝ := 0
    let f : ℂ → ℂ := fun z ↦ z - (1 / 5 : ℂ) * z ^ 5
    1 ≤ k ∧ 1 ≤ lam ∧ 0 ≤ γ ∧ γ < 1 ∧
      HasAlternatingForm f ∧ CoeffSumLeTwo k lam γ f ∧
      IsInClassESHBar k lam γ f ∧ IsInClassSH f ∧ harmonicCoeffB f 1 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → alShaqsiDarusErF k lam f z ≠ 0) ∧
      (4 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) (paperCoveringRadius k lam γ ‖harmonicCoeffB f 1‖) ∧
      (4 / 5 : ℂ) ∉ f '' Metric.ball (0 : ℂ) 1 := by
  intro k lam γ f
  have hw : coeffWeightA 2 1 0 5 = 625 / 216 := by
    have h := coeffWeightA_succ 2 1 0 4; change coeffWeightA 2 1 0 5 = _ at h
    rw [h, erOpWeight_succ, show Nat.choose (4 + 1) 1 = 5 by decide,
      show Nat.factorial 4 = 24 by decide]; norm_num
  have hmain := eshBar_id_sub_odd_monomial (k := 2) (lam := 1) (γ := 0) (a := 1 / 5)
    (le_refl 0) zero_lt_one (by norm_num) 1 (by rw [show 2 * 1 + 3 = 5 by rfl, hw]; norm_num)
  have hfeq : f = fun z : ℂ ↦ z - ((1 / 5 : ℝ) : ℂ) * z ^ (2 * 1 + 3) := by
    ext z; dsimp only [f]; norm_num
  rw [← hfeq] at hmain
  have hSH : IsInClassSH f := by
    rw [show f = fun z : ℂ ↦ z + (-1 / 5 : ℂ) * z ^ (3 + 2) by ext z; dsimp only [f]; ring]
    exact isInClassSH_id_add_monomial 3 (by norm_num)
  have hmem_ball : (4 / 5 : ℂ) ∈
      Metric.ball (0 : ℂ) (paperCoveringRadius k lam γ ‖harmonicCoeffB f 1‖) := by
    rw [hmain.2.2.2.1, norm_zero, mem_ball_zero_iff, paperCoveringRadius_def]; norm_num
  have hnot_mem : (4 / 5 : ℂ) ∉ f '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hfz⟩
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz_ne1 : z ≠ 1 := fun h1 ↦ lt_irrefl 1 (by simp [h1] at hz_lt)
    have hpoly : z ^ 5 - 5 * z + 4 = 0 := by dsimp only [f] at hfz; linear_combination -5 * hfz
    have hfac1 : (z - 1) ^ 2 * (z ^ 3 + 2 * z ^ 2 + 3 * z + 4) = z ^ 5 - 5 * z + 4 := by ring
    have hcub : z ^ 3 + 2 * z ^ 2 + 3 * z + 4 = 0 :=
      (mul_eq_zero.mp (hfac1.symm ▸ hpoly)).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hz_ne1))
    have hfac2 : (1 - z) * (z ^ 3 + 2 * z ^ 2 + 3 * z + 4) =
        4 - (z + z ^ 2 + z ^ 3 + z ^ 4) := by ring
    have hsum4 : z + z ^ 2 + z ^ 3 + z ^ 4 = 4 := by
      have h0 : 4 - (z + z ^ 2 + z ^ 3 + z ^ 4) = 0 := by rw [← hfac2, hcub, mul_zero]
      linear_combination -h0
    have hnorm4 : (4 : ℝ) ≤ ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 + ‖z‖ ^ 4 := by
      rw [show (4 : ℝ) = ‖(4 : ℂ)‖ by norm_num, ← hsum4]
      calc ‖z + z ^ 2 + z ^ 3 + z ^ 4‖
          ≤ ‖z + z ^ 2 + z ^ 3‖ + ‖z ^ 4‖ := norm_add_le _ _
        _ ≤ ‖z + z ^ 2‖ + ‖z ^ 3‖ + ‖z ^ 4‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖z‖ + ‖z ^ 2‖ + ‖z ^ 3‖ + ‖z ^ 4‖ := by gcongr; exact norm_add_le _ _
        _ = ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 + ‖z‖ ^ 4 := by simp [norm_pow]
    have hpow : ∀ d : ℕ, ‖z‖ ^ d ≤ 1 := fun d ↦ pow_le_one₀ (norm_nonneg z) hz_lt.le
    linarith [hpow 2, hpow 3, hpow 4]
  exact ⟨by decide, by decide, le_refl 0, zero_lt_one, hmain.1, hmain.2.1,
    hmain.2.2.1, hSH, hmain.2.2.2.1, hmain.2.2.2.2, hmem_ball, hnot_mem⟩

end Erratum3

/-! ### Errata 4 and 5: Theorem 4 signs/divergence and Theorem 5 proof divergence -/

section Errata4And5

/-- Even-indexed literal analytic functions `literalPaperH k lam γ (2 * (m + 1))` from Theorem 4
violate `HasAlternatingForm` and hence do not belong to `IsInClassESHBar k lam γ`. -/
theorem not_hasAlternatingForm_literalPaperH_even (k lam : ℕ) {γ : ℝ}
    (hγ1 : γ < 1) (m : ℕ) :
    ¬ HasAlternatingForm (literalPaperH k lam γ (2 * (m + 1))) ∧
      ¬ IsInClassESHBar k lam γ (literalPaperH k lam γ (2 * (m + 1))) := by
  let n : ℕ := 2 * (m + 1)
  have hnot_alt : ¬ HasAlternatingForm (literalPaperH k lam γ n) := by
    intro halt
    have hw_pos : 0 < coeffWeightA k lam γ n :=
      coeffWeightA_pos k lam hγ1 (by dsimp only [n]; omega)
    let c : ℂ := (((-1 : ℝ) / coeffWeightA k lam γ n : ℝ) : ℂ)
    have hne1 : ¬ n ≤ 1 := by dsimp only [n]; omega
    have heqOn : Set.EqOn (literalPaperH k lam γ n)
        (fun z : ℂ ↦ (z + c * z ^ (2 * m + 2)) + starRingEnd ℂ (0 : ℂ))
        (Metric.ball 0 1) := fun z _ ↦ by
      rw [literalPaperH_apply]; split_ifs
      dsimp only [c]; rw [show n = 2 * m + 2 by dsimp only [n]; omega, RingHom.map_zero, add_zero]
      push_cast; ring
    have hA : harmonicCoeffA (literalPaperH k lam γ n) (2 * m + 2) = c := by
      rw [harmonicCoeffA_eq_of_eqOn (isNormalizedAnalytic_id_add_monomial c (2 * m))
        (differentiableOn_const 0) rfl heqOn (2 * m + 2), taylorCoeffZero_id_add_monomial]
      simp [show 2 * m + 2 ≠ 1 by omega]
    have halt_eq := halt.2.1 (2 * m)
    rw [hA] at halt_eq
    have hre := congrArg Complex.re halt_eq
    have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    simp only [c, Complex.ofReal_re, heven, one_mul] at hre hnn
    have hneg : (-1 : ℝ) / coeffWeightA k lam γ n < 0 := div_neg_of_neg_of_pos (by norm_num) hw_pos
    linarith
  exact ⟨hnot_alt, fun hbar ↦ hnot_alt (isInClassESHBar_iff.mp hbar).1⟩

/-- Even-indexed literal co-analytic functions `literalPaperG k lam γ (2 * (m + 1))` from Theorem 4
violate `HasAlternatingForm` and hence do not belong to `IsInClassESHBar k lam γ`. -/
theorem not_hasAlternatingForm_literalPaperG_even (k lam : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m : ℕ) :
    ¬ HasAlternatingForm (literalPaperG k lam γ (2 * (m + 1))) ∧
      ¬ IsInClassESHBar k lam γ (literalPaperG k lam γ (2 * (m + 1))) := by
  let n : ℕ := 2 * (m + 1)
  have hnot_alt : ¬ HasAlternatingForm (literalPaperG k lam γ n) := by
    intro halt
    have hw_pos : 0 < coeffWeightB k lam γ n :=
      coeffWeightB_pos k lam hγ0 hγ1 (by dsimp only [n]; omega)
    let c : ℂ := ((1 / coeffWeightB k lam γ n : ℝ) : ℂ)
    have hne0 : n ≠ 0 := by dsimp only [n]; omega
    have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ c * z ^ n) (Metric.ball 0 1) :=
      ((differentiable_pow n).const_mul c).differentiableOn
    have hg0 : c * (0 : ℂ) ^ n = 0 := by simp [zero_pow hne0]
    have heqOn : Set.EqOn (literalPaperG k lam γ n)
        (fun z : ℂ ↦ z + starRingEnd ℂ (c * z ^ n)) (Metric.ball 0 1) := fun z _ ↦ by
      rw [literalPaperG_apply]; simp only [hne0, ↓reduceIte, c, map_mul, Complex.conj_ofReal]
    have hB : harmonicCoeffB (literalPaperG k lam γ n) ((2 * m + 1) + 1) = c := by
      rw [harmonicCoeffB_eq_of_eqOn isNormalizedAnalytic_id hg_diff hg0 heqOn ((2 * m + 1) + 1),
        taylorCoeffZero_monomial]
      simp [show (2 * m + 1) + 1 = n by dsimp only [n]; omega]
    have halt_eq := halt.2.2 (2 * m + 1)
    rw [hB] at halt_eq
    have hre := congrArg Complex.re halt_eq
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    simp only [c, Complex.ofReal_re, hodd, neg_one_mul] at hre hnn
    linarith [div_pos (one_pos : (0 : ℝ) < 1) hw_pos]
  exact ⟨hnot_alt, fun hbar ↦ hnot_alt (isInClassESHBar_iff.mp hbar).1⟩

private lemma hasSum_half_pow_succ : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  have hgeom : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  have hmul := hgeom.mul_left (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hmul
  exact hmul.congr_fun fun i ↦ by rw [pow_succ']

private lemma not_summable_half_pow_extremalH (k lam : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ¬ Summable (fun m : ℕ ↦ (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * extremalH k lam γ (m + 1) z) := by
  intro hsum
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let B : ℝ := 2 / ‖z‖
  have htend_w := tendsto_pow_mul_coeffWeightA_zero k lam hγ0 hγ1 (by positivity : 0 ≤ B)
  rw [Metric.tendsto_atTop] at htend_w
  obtain ⟨N₁, hN₁⟩ := htend_w (1 / 2) (by norm_num)
  have htend_t : Tendsto (fun m : ℕ ↦
      ‖(((1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * extremalH k lam γ (m + 1) z‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  rw [Metric.tendsto_atTop] at htend_t
  obtain ⟨N₂, hN₂⟩ := htend_t 1 zero_lt_one
  let j : ℕ := max N₁ N₂
  let m : ℕ := j + 1
  have hlt1 : ‖(((1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * extremalH k lam γ (m + 1) z‖ < 1 := by
    have h := hN₂ m (by dsimp only [m, j]; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hw_pos : 0 < coeffWeightA k lam γ (m + 1) := coeffWeightA_pos k lam hγ1 (Nat.succ_pos m)
  have hBw : B ^ (m + 1) * coeffWeightA k lam γ (m + 1) < 1 / 2 := by
    have h := hN₁ (m + 1) (by dsimp only [m, j]; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hw_pos.le)] at h
  have hdiv_gt : 2 < (‖z‖ / 2) ^ (m + 1) / coeffWeightA k lam γ (m + 1) := by
    rw [show B = (‖z‖ / 2)⁻¹ by dsimp only [B]; rw [inv_div],
      inv_pow, inv_mul_lt_iff₀ (pow_pos (half_pos hz_pos) _)] at hBw
    exact (lt_div_iff₀ hw_pos).mpr (by linarith)
  have hm2 : 2 ≤ m + 1 := by dsimp only [m]; omega
  have hrev := norm_extremalH_ge (k := k) (lam := lam) hγ1 (n := m + 1) hm2 z
  have hterm_norm : ‖(((1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * extremalH k lam γ (m + 1) z‖ =
      (1 / 2 : ℝ) ^ (m + 1) * ‖extremalH k lam γ (m + 1) z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  have hmul_half :=
    mul_le_mul_of_nonneg_left hrev (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1))
  have hlhs_eq :
      (1 / 2 : ℝ) ^ (m + 1) * (‖z‖ ^ (m + 1) / coeffWeightA k lam γ (m + 1) - ‖z‖) =
        (‖z‖ / 2) ^ (m + 1) / coeffWeightA k lam γ (m + 1) - (1 / 2 : ℝ) ^ (m + 1) * ‖z‖ := by
    rw [mul_sub, div_pow, div_pow, one_pow]; simp only [div_eq_mul_inv]; ring
  have hsmall : (1 / 2 : ℝ) ^ (m + 1) * ‖z‖ < 1 := by
    have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hp : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg z]
  rw [hterm_norm] at hlt1
  linarith

/-- Erratum 4 (Theorem 4 converse failure): for all `k, lam : ℕ` and `0 ≤ γ < 1`, the
nonnegative sequences `X n = if n = 0 then 0 else (1 / 2)^n` and `Y = 0` satisfy
`HasSum (fun m ↦ X (m + 1) + Y (m + 1)) 1`, yet the extremal series diverges at every nonzero
point of `Metric.ball 0 1`. -/
theorem divergent_extremal_comb (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let X : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (1 / 2 : ℝ) ^ n
    let Y : ℕ → ℝ := fun _ ↦ 0
    (∀ n, 0 ≤ X n) ∧ (∀ n, 0 ≤ Y n) ∧
      HasSum (fun m : ℕ ↦ X (m + 1) + Y (m + 1)) 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        ¬ Summable (fun m : ℕ ↦
          (X (m + 1) : ℂ) * extremalH k lam γ (m + 1) z +
            (Y (m + 1) : ℂ) * extremalG k lam γ (m + 1) z) := by
  intro X Y
  refine ⟨fun n ↦ by dsimp only [X]; split_ifs <;> positivity, fun _ ↦ le_refl 0,
    hasSum_half_pow_succ.congr_fun fun m ↦ by simp [X, Y],
    fun z hz hz0 ↦ by simpa [X, Y] using not_summable_half_pow_extremalH k lam hγ0 hγ1 hz hz0⟩

/-- Erratum 5 (Theorem 5 proof divergence): for all `k, lam : ℕ` and `0 ≤ γ < 1`, the convex
weights `t i = (1 / 2)^(i + 1)` and functions `fseq i = extremalH k lam γ (i + 1)` satisfy
`HasSum t 1` and `∀ i, IsInClassESHBar k lam γ (fseq i)`, yet `∑' i, t i * fseq i z` fails to
be summable at every nonzero point of `Metric.ball 0 1`. -/
theorem divergent_convex_comb (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let t : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1)
    let fseq : ℕ → ℂ → ℂ := fun i ↦ extremalH k lam γ (i + 1)
    (∀ i, 0 ≤ t i) ∧ HasSum t 1 ∧
      (∀ i, IsInClassESHBar k lam γ (fseq i)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        ¬ Summable (fun i : ℕ ↦ (t i : ℂ) * fseq i z) := by
  intro t fseq
  exact ⟨fun i ↦ by positivity, hasSum_half_pow_succ,
    fun i ↦ isInClassESHBar_extremalH hγ0 hγ1 (Nat.succ_pos i),
    fun z hz hz0 ↦ not_summable_half_pow_extremalH k lam hγ0 hγ1 hz hz0⟩

end Errata4And5

/-! ### Intended-domain non-vacuity witness -/

section NonVacuity

/-- Intended-domain non-vacuity witness for repaired Theorem 1, Theorem 2, Theorem 3, and
Corollary 1: `k = 1, lam = 1, γ = 1 / 3` and
`f(z) = z + (1/20) z^2 + (1/4) conj z - (1/40) conj(z^2)` jointly satisfy all parameter
bounds, `HasAlternatingForm`, `CoeffSumLeTwo`, `IsInClassESHBar`, `IsInClassSH f`,
`IsInClassSH (alShaqsiDarusErF 1 1 f)`, nonvanishing `harmonicCoeffA f 2`, `harmonicCoeffB f 1`,
`harmonicCoeffB f 2`, nonvanishing `alShaqsiDarusErF 1 1 f` on `Metric.ball 0 1 \ {0}`, and the
active-coefficient weight lower bounds `coeffWeightA 1 1 (1/3) 2 ≤ coeffWeightA 1 1 (1/3) (m+2)`
and `coeffWeightA 1 1 (1/3) 2 ≤ coeffWeightB 1 1 (1/3) (m+2)`. -/
theorem nonvacuity_standing_hypotheses :
    let k : ℕ := 1
    let lam : ℕ := 1
    let γ : ℝ := 1 / 3
    let f : ℂ → ℂ := fun z ↦
      z + (1 / 20 : ℂ) * z ^ 2 + (1 / 4 : ℂ) * starRingEnd ℂ z -
        (1 / 40 : ℂ) * starRingEnd ℂ (z ^ 2)
    1 ≤ k ∧ 1 ≤ lam ∧ 0 < γ ∧ γ < 1 ∧
      HasAlternatingForm f ∧ CoeffSumLeTwo k lam γ f ∧
      IsInClassESHBar k lam γ f ∧ IsInClassSH f ∧
      IsInClassSH (alShaqsiDarusErF k lam f) ∧
      harmonicCoeffA f 2 ≠ 0 ∧ harmonicCoeffB f 1 ≠ 0 ∧ harmonicCoeffB f 2 ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → alShaqsiDarusErF k lam f z ≠ 0) ∧
      (∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 →
        coeffWeightA k lam γ 2 ≤ coeffWeightA k lam γ (m + 2)) ∧
      (∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 →
        coeffWeightA k lam γ 2 ≤ coeffWeightB k lam γ (m + 2)) := by
  intro k lam γ f
  let h : ℂ → ℂ := fun z ↦ z + (1 / 20 : ℂ) * z ^ 2
  let g : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * z - (1 / 40 : ℂ) * z ^ 2
  have hh := isNormalizedAnalytic_id_add_monomial (1 / 20 : ℂ) 0
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((differentiable_id.const_mul (1 / 4 : ℂ)).sub
      ((differentiable_pow 2).const_mul (1 / 40 : ℂ))).differentiableOn
  have heq : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) := fun z _ ↦ by
    dsimp only [f, h, g]; simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat]; ring
  have hfH : IsInClassH f := ⟨h, g, hh, hg, by simp [g], heq⟩
  have hA : ∀ j : ℕ, harmonicCoeffA f j =
      (if j = 1 then (1 : ℂ) else 0) + (if j = 2 then (1 / 20 : ℂ) else 0) := fun j ↦ by
    rw [harmonicCoeffA_eq_of_eqOn hh hg (by simp [g]) heq j, taylorCoeffZero_id_add_monomial]
  have hB : ∀ j : ℕ, harmonicCoeffB f j =
      (if j = 1 then (1 / 4 : ℂ) else 0) + (if j = 2 then (-1 / 40 : ℂ) else 0) := fun j ↦ by
    rw [harmonicCoeffB_eq_of_eqOn hh hg (by simp [g]) heq j]
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := g)
      (a := fun i ↦ (if i = 1 then (1 / 4 : ℂ) else 0) +
        (if i = 2 then (-1 / 40 : ℂ) else 0)) (fun z _ ↦ ?_) j
    rw [show g z = (1 / 4 : ℂ) * z ^ 1 + (-1 / 40 : ℂ) * z ^ 2 by dsimp only [g]; ring]
    exact ((hasSum_ite_monomial (1 / 4 : ℂ) z 1).add
      (hasSum_ite_monomial (-1 / 40 : ℂ) z 2)).congr_fun fun i ↦ add_mul _ _ _
  have hA_tail :
      ∀ m : ℕ, harmonicCoeffA f (m + 2) = if m = 0 then (1 / 20 : ℂ) else 0 := fun m ↦ by
    rw [hA (m + 2), ite_eq_right_iff.mpr (by omega)]
    by_cases hm0 : m = 0 <;> [subst hm0; simp [hm0]]; simp
  have hB_tail : ∀ m : ℕ, harmonicCoeffB f (m + 1) =
      (if m = 0 then (1 / 4 : ℂ) else 0) + (if m = 1 then (-1 / 40 : ℂ) else 0) := fun m ↦ by
    rw [hB (m + 1)]; by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1 <;> [subst hm1; simp [hm0, hm1, show m + 1 ≠ 2 by omega]]; simp
  have halt : HasAlternatingForm f := by
    refine ⟨hfH, fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [hA_tail m]; by_cases hm0 : m = 0 <;> [subst hm0; simp [hm0]]; norm_num
    · rw [hB_tail m]; by_cases hm0 : m = 0
      · subst hm0; norm_num
      · by_cases hm1 : m = 1 <;> [subst hm1; simp [hm0, hm1]]; norm_num
  have hwA2 : coeffWeightA 1 1 (1 / 3) 2 = 10 / 3 := by rw [coeffWeightA_two]; norm_num
  have hwB1 : coeffWeightB 1 1 (1 / 3) 1 = 2 := by rw [coeffWeightB_one]; norm_num
  have hwB2 : coeffWeightB 1 1 (1 / 3) 2 = 14 / 3 := by
    have h := coeffWeightB_succ 1 1 (1 / 3) 1
    change coeffWeightB 1 1 (1 / 3) 2 = _ at h; rw [h, erOpWeight_two]; norm_num
  have hcoeff : CoeffSumLeTwo k lam γ f := by
    rw [coeffSumLeTwo_iff_tail (by norm_num) (by norm_num) hfH]
    have hA_eq : (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) =
        fun m : ℕ ↦ if m = 0 then (1 / 6 : ℝ) else 0 := by
      ext m; rw [hA_tail m]; by_cases hm0 : m = 0
      · subst hm0; dsimp only [k, lam, γ]
        rw [ite_eq_left_iff.mpr (by intro h; cases h rfl), hwA2]; norm_num
      · simp [hm0]
    have hB_eq : (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) =
        fun m : ℕ ↦ (if m = 0 then (1 / 2 : ℝ) else 0) + (if m = 1 then (7 / 60 : ℝ) else 0) := by
      ext m; rw [hB_tail m]; by_cases hm0 : m = 0
      · subst hm0; dsimp only [k, lam, γ]
        rw [ite_eq_left_iff.mpr (by intro h; cases h rfl),
          ite_eq_right_iff.mpr (by omega), add_zero, hwB1]; norm_num
      · by_cases hm1 : m = 1
        · subst hm1; dsimp only [k, lam, γ]
          rw [ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by intro h; cases h rfl), zero_add, hwB2]; norm_num
        · simp [hm0, hm1]
    rw [hA_eq, hB_eq]
    have hsA := hasSum_ite_eq 0 (1 / 6 : ℝ)
    have hsB := (hasSum_ite_eq 0 (1 / 2 : ℝ)).add (hasSum_ite_eq 1 (7 / 60 : ℝ))
    exact ⟨hsA.summable, hsB.summable, by rw [hsA.tsum_eq, hsB.tsum_eq]; norm_num⟩
  have hbar := (isInClassESHBar_iff_coeffSumLeTwo (by norm_num) (by norm_num) halt).mpr hcoeff
  have hb1_val : harmonicCoeffB f 1 = 1 / 4 := by rw [hB 1]; norm_num
  have hb1_norm : ‖harmonicCoeffB f 1‖ < 1 := by rw [hb1_val]; norm_num
  have hSH_f : IsInClassSH f := by
    have hA_eq : (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) =
        fun m : ℕ ↦ if m = 0 then (1 / 10 : ℝ) else 0 := by
      ext m; rw [hA_tail m]; by_cases hm0 : m = 0 <;> [subst hm0; simp [hm0]]; norm_num
    have hB_eq : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 1)‖) =
        fun m : ℕ ↦ (if m = 0 then (1 / 4 : ℝ) else 0) + (if m = 1 then (1 / 20 : ℝ) else 0) := by
      ext m; rw [hB_tail m]; by_cases hm0 : m = 0
      · subst hm0; norm_num
      · by_cases hm1 : m = 1 <;> [subst hm1; simp [hm0, hm1]]; norm_num
    have hsA := hasSum_ite_eq 0 (1 / 10 : ℝ)
    have hsB := (hasSum_ite_eq 0 (1 / 4 : ℝ)).add (hasSum_ite_eq 1 (1 / 20 : ℝ))
    refine isInClassSH_of_deriv_coeff_sum_le_one hfH hb1_norm
      (hA_eq ▸ hsA.summable) (hB_eq ▸ hsB.summable) ?_
    rw [hA_eq, hB_eq, hsA.tsum_eq, hsB.tsum_eq]; norm_num
  have hSH_op :=
    alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo (by norm_num) (by norm_num) hfH hcoeff hb1_norm
  have hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightA k lam γ (m + 2) := fun m hm ↦ by
    by_cases hm0 : m = 0
    · subst hm0; exact le_rfl
    · exact False.elim (hm (by simp [hA_tail m, hm0]))
  have hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightB k lam γ (m + 2) := fun m hm ↦ by
    by_cases hm0 : m = 0
    · subst hm0; exact coeffWeightA_le_coeffWeightB k lam (by norm_num) (by norm_num) 2
    · have hm_eq := hB_tail (m + 1)
      simp only [show m + 1 ≠ 0 by omega, ↓reduceIte, show m + 1 ≠ 1 by omega, add_zero] at hm_eq
      exact False.elim (hm (by simpa [Nat.add_assoc] using hm_eq))
  exact ⟨by decide, by decide, by norm_num, by norm_num, halt, hcoeff, hbar, hSH_f, hSH_op,
    by rw [hA 2]; norm_num, by rw [hb1_val]; norm_num, by rw [hB 2]; norm_num,
    fun z hz hz0 ↦ alShaqsiDarusErF_ne_zero_of_eshBar (by norm_num) (by norm_num)
      hbar hb1_norm hz hz0, hMA, hMB⟩

end NonVacuity

end Papers.arxiv_2510_20710
