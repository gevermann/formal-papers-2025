module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FockSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fock Space Completeness, Co-product, and 3-$j$ Symbols (Section 4.2)

Formalization of Sections 4.2 (completeness, orthonormality, basis change `VF1`, Definition 4.1
`FVdef`, Fubini associativity) and 4.2.1 (co-product $\mathbb{F} \otimes \mathbb{F}$ in the
$\mathbb{V}$-form `FF`/`FF2` and 3-$j$ symbols `{a, b, c}` `abc`/`abc-P`) of Sergey Sergeev,
*On algebraic structures underlying the rational Kashiwara-Miwa-type models*
(`arXiv:2508.12537v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

/-! ### Section 4.2: Measure $S_m$, Completeness, Orthonormality, and Definition 4.1 -/

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma tsum_int_shift (f : ℤ → ℂ) (k : ℤ) : (∑' m : ℤ, f (m + k)) = ∑' m : ℤ, f m :=
  (Equiv.addRight k).tsum_eq f

private lemma qBracket_qh_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℤ) :
    qBracket (qh ^ (2 * m + 1)) ≠ 0 := by
  apply qBracket_ne_zero (zpow_ne_zero _ hqh0); intro h
  have h1 : ‖qh‖ ^ (2 * (2 * m + 1)) = 1 := by
    rw [← norm_zpow, show qh ^ (2 * (2 * m + 1)) = (qh ^ (2 * m + 1)) ^ 2 by
      rw [← zpow_natCast _ 2, ← zpow_mul]; congr 1; ring, h, norm_one]
  rcases lt_or_gt_of_ne (show (2 * (2 * m + 1) : ℤ) ≠ 0 by omega) with hlt | hgt
  · lift -(2 * (2 * m + 1)) to ℕ using (by omega) with k hk
    have : 1 < ‖qh‖ ^ (2 * (2 * m + 1)) := by
      rw [show (2 * (2 * m + 1) : ℤ) = -(k : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
      exact one_lt_pow₀ ((one_lt_inv₀ (norm_pos_iff.mpr hqh0)).mpr hqh) (by omega)
    linarith
  · lift (2 * (2 * m + 1)) to ℕ using hgt.le with k hk
    rw [zpow_natCast] at h1; linarith [pow_lt_one₀ (norm_nonneg _) hqh (by omega : k ≠ 0)]

private lemma normFock_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) : normFock qh ≠ 0 := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  rw [normFock_def, bigTheta4Const_def, bigTheta4_def, mul_one, inv_one, mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hqh0))
    (mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))

private lemma normMF_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) : normMF qh ≠ 0 := by
  rw [normMF_def]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hqh0))
    (qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hqh) (norm_sq_lt_one hqh))

private lemma qPochhammer_q4_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (n : ℕ) :
    qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) n ≠ 0 := by
  rw [← fockSqrtPoch_sq]; exact pow_ne_zero 2 (fockSqrtPoch_ne_zero (norm_sq_lt_one hqh) n)

private lemma qBracket_mul_zpow {qh : ℂ} (hqh0 : qh ≠ 0) (c m : ℤ) :
    qh * qh ^ (c * m * (m + 1) + 2 * m) - qh⁻¹ * qh ^ (c * m * (m + 1) + -2 * m) =
      qBracket (qh ^ (2 * m + 1)) * qh ^ (c * m * (m + 1)) := by
  rw [qBracket_def, sub_mul, ← zpow_one_add₀ hqh0, ← zpow_neg_one, ← zpow_add₀ hqh0,
    ← zpow_add₀ hqh0, ← zpow_neg, ← zpow_add₀ hqh0]; congr 1 <;> congr 1 <;> ring

private lemma polyP_lat_rels {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (n : ℕ) (m : ℤ) :
    (polyP (qh ^ 2) (n + 1) (qh ^ (2 * m + 1)) * qBracket (qh ^ (2 * m + 1)) =
      (qh ^ 2) ^ (-(n : ℤ)) *
        ((qh ^ (2 * m + 1)) ^ 2 * polyP (qh ^ 2) n (qh ^ (2 * (m + 1) + 1)) -
          ((qh ^ (2 * m + 1))⁻¹) ^ 2 * polyP (qh ^ 2) n (qh ^ (2 * (m - 1) + 1)))) ∧
    ((1 - (qh ^ 2) ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) * polyP (qh ^ 2) n (qh ^ (2 * m + 1)) *
        qBracket (qh ^ (2 * m + 1)) =
      (qh ^ 2) ^ (-((n + 1 : ℕ) : ℤ)) * (polyP (qh ^ 2) (n + 1) (qh ^ (2 * (m + 1) + 1)) -
        polyP (qh ^ 2) (n + 1) (qh ^ (2 * (m - 1) + 1)))) ∧
    (polyP (qh ^ 2) n (qh ^ (2 * m + 1)) * qBracket (qh ^ (2 * m + 1)) =
      (qh ^ 2) ^ (-(n : ℤ)) * (qh ^ (2 * m + 1) * polyP (qh ^ 2) n (qh ^ (2 * (m + 1) + 1)) -
        (qh ^ (2 * m + 1))⁻¹ * polyP (qh ^ 2) n (qh ^ (2 * (m - 1) + 1)))) := by
  have hbr := qBracket_qh_ne_zero hqh hqh0 m
  have hxi1 : (qh ^ (2 * m + 1)) ^ 2 ≠ 1 := fun h => hbr (by
    rw [qBracket_def, sub_eq_zero]; exact eq_inv_of_mul_eq_one_left (by simpa [sq] using h))
  have hup : qh ^ 2 * qh ^ (2 * m + 1) = qh ^ (2 * (m + 1) + 1) := by
    rw [← zpow_natCast qh 2, ← zpow_add₀ hqh0]; congr 1; ring
  have hdn : qh ^ (2 * m + 1) / qh ^ 2 = qh ^ (2 * (m - 1) + 1) := by
    rw [← zpow_natCast qh 2, ← zpow_sub₀ hqh0]; congr 1; ring
  have hq0 := pow_ne_zero 2 hqh0; have hx0 := zpow_ne_zero (2 * m + 1) hqh0
  refine ⟨by have h := (eq_div_iff hbr).mp (polyP_rec_first hq0 hx0 hxi1 n); rwa [hup, hdn] at h,
    by have h := (eq_div_iff hbr).mp (polyP_rec_backward hq0 hx0 hxi1 n)
       rw [hup, hdn] at h; simpa only [Nat.cast_add, Nat.cast_one] using h,
    by have h := (eq_div_iff hbr).mp (polyP_diff_hom hq0 hx0 hxi1 n); rwa [hup, hdn] at h⟩

/-- Site normalisation weight $S_m = (-1)^m [q^{m+1/2}]$ on the Fock $\mathbb{V}$-lattice. -/
noncomputable def fockS (qh : ℂ) (m : ℤ) : ℂ := (-1 : ℂ) ^ m * qBracket (qh ^ (2 * m + 1))

theorem fockS_def (qh : ℂ) (m : ℤ) :
    fockS qh m = (-1 : ℂ) ^ m * qBracket (qh ^ (2 * m + 1)) := by rfl

theorem fockS_reflect (qh : ℂ) (m : ℤ) : fockS qh (-1 - m) = fockS qh m := by
  rw [fockS_def, fockS_def, show (-1 : ℂ) ^ (-1 - m) = -((-1 : ℂ) ^ m) by
      rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg_one, zpow_neg,
        ← inv_zpow]; norm_num,
    show qh ^ (2 * (-1 - m) + 1) = (qh ^ (2 * m + 1))⁻¹ by rw [← zpow_neg]; congr 1; ring,
    qBracket_inv]; ring

theorem fockS_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℤ) : fockS qh m ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (qBracket_qh_ne_zero hqh hqh0 m)

/-- Completeness of $\overline{\chi}_{m,a}$ and $\chi_{a,m'}$. -/
theorem fock_chi_completeness {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m m' : ℕ) :
    (∑' a : ℕ, fockChiBar qh m a * fockChi qh a m') =
      if m = m' then (-1 : ℂ) ^ m * (normFock qh / qBracket (qh ^ (2 * (m : ℤ) + 1))) else 0 := by
  have hq := norm_sq_lt_one hqh
  have hterm : ∀ a : ℕ, fockChiBar qh m a * fockChi qh a m' =
      qh ^ ((m : ℤ) * ((m : ℤ) + 1) + (m' : ℤ) * ((m' : ℤ) + 1)) *
        ((-1 : ℂ) ^ a * (qh ^ 2) ^ (a * (a + 1)) * (polyP (qh ^ 2) a (qh ^ (2 * m + 1)) *
          polyP (qh ^ 2) a (qh ^ (2 * m' + 1)) / qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a)) :=
    fun a => by
      rw [fockChiBar_def, fockChi_def, ← fockSqrtPoch_sq, sq (fockSqrtPoch _ _),
        show qh ^ (2 * (m : ℤ) + 1) = qh ^ (2 * m + 1) by norm_cast,
        show qh ^ (2 * (m' : ℤ) + 1) = qh ^ (2 * m' + 1) by norm_cast,
        show (qh ^ 2) ^ (a * (a + 1)) = qh ^ (a ^ 2 + 2 * a) * qh ^ (a ^ 2) by
          rw [← pow_add, ← pow_mul]; congr 1; ring, zpow_add₀ hqh0]
      field_simp [fockSqrtPoch_ne_zero hq a]
  simp_rw [hterm, tsum_mul_left, polyP_orthogonality hqh hqh0 m m']; split_ifs with hmm
  · subst hmm; rw [normFock_def, qBracket_def]
    have h1m : 1 - (qh ^ 2) ^ (2 * m + 1) ≠ 0 := fun h => by
      linarith [show ‖(qh ^ 2) ^ (2 * m + 1)‖ = 1 by rw [← sub_eq_zero.mp h, norm_one],
        show ‖(qh ^ 2) ^ (2 * m + 1)‖ < 1 by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)]
    have hqp : qh ^ ((m : ℤ) * ((m : ℤ) + 1) + (m : ℤ) * ((m : ℤ) + 1)) *
        (qh ^ 2) ^ (-((m : ℤ) ^ 2)) = qh⁻¹ * qh ^ (2 * (m : ℤ) + 1) := by
      rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_neg_one, ← zpow_add₀ hqh0]
      congr 1; ring
    have hbr_eq : qh ^ (2 * (m : ℤ) + 1) - (qh ^ (2 * (m : ℤ) + 1))⁻¹ =
        -(qh ^ (2 * (m : ℤ) + 1))⁻¹ * (1 - (qh ^ 2) ^ (2 * m + 1)) := by
      rw [show (qh ^ 2) ^ (2 * m + 1) = qh ^ (2 * (2 * (m : ℤ) + 1)) by
        rw [← pow_mul, ← zpow_natCast]; push_cast; ring]
      have h2 : (qh ^ (2 * (m : ℤ) + 1))⁻¹ * qh ^ (2 * (2 * (m : ℤ) + 1)) =
        qh ^ (2 * (m : ℤ) + 1) := by rw [← zpow_neg, ← zpow_add₀ hqh0]; congr 1; ring
      linear_combination h2.symm
    rw [hbr_eq, show qh ^ ((m : ℤ) * ((m : ℤ) + 1) + (m : ℤ) * ((m : ℤ) + 1)) *
        ((-1 : ℂ) ^ m * ((qh ^ 2) ^ (-((m : ℤ) ^ 2)) / (1 - (qh ^ 2) ^ (2 * m + 1))) *
          bigTheta4Const (qh ^ 2)) = (-1 : ℂ) ^ m * bigTheta4Const (qh ^ 2) *
          (qh ^ ((m : ℤ) * ((m : ℤ) + 1) + (m : ℤ) * ((m : ℤ) + 1)) *
            (qh ^ 2) ^ (-((m : ℤ) ^ 2))) / (1 - (qh ^ 2) ^ (2 * m + 1)) by ring, hqp]
    field_simp [hqh0, zpow_ne_zero _ hqh0, h1m]
  · simp

/-- Completeness of $\langle \mu, m | \lambda, a \rangle$ and
$\langle \lambda, a | \mu, m' \rangle$ for $m, m' \ge 0$. -/
theorem fock_completeness {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (m m' : ℕ) :
    (∑' a : ℕ, fockBra qh mu lam m a * fockKet qh lam mu a m') =
      if m = m' then (-1 : ℂ) ^ m / qBracket (qh ^ (2 * (m : ℤ) + 1)) else 0 := by
  have hterm : ∀ a : ℕ, fockBra qh mu lam m a * fockKet qh lam mu a m' =
      (normFock qh)⁻¹ * (fockChiBar qh m a * fockChi qh a m') := fun a => by
    rw [fockBra_def, fockKet_def]
    have hc : ((mu / lam)⁻¹) ^ a * (mu / lam) ^ a = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (div_ne_zero hmu hlam), one_pow]
    linear_combination (normFock qh)⁻¹ * fockChiBar qh m a * fockChi qh a m' * hc
  simp_rw [hterm, tsum_mul_left, fock_chi_completeness hqh hqh0 m m']
  split_ifs; · field_simp [normFock_ne_zero hqh hqh0]
  · simp

private lemma summable_int_q_quad {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (k : ℤ) :
    Summable (fun m : ℤ => r ^ (m * m) * r ^ (k * m)) := by
  by_cases hr' : r = 0
  · subst hr'; exact summable_of_ne_finset_zero (s := {0}) fun m hm => by
      rw [zero_zpow _ (mul_ne_zero (by simpa using hm) (by simpa using hm)), zero_mul]
  · have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    refine (QCalculus.summable_norm_jacobi_triple_product (q := r ^ 2) (z := r ^ (k + 1))
      (by rw [Real.norm_of_nonneg (sq_nonneg r)]; nlinarith) (zpow_ne_zero _ hpos.ne')).congr
      fun m => ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, Real.norm_of_nonneg (sq_nonneg r), Real.norm_of_nonneg (zpow_nonneg hr0 _),
      ← zpow_natCast r 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hpos.ne', ← zpow_add₀ hpos.ne']
    congr 1; have hdvd : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j * (j + j - 1), by ring⟩
      · exact ⟨(2 * j + 1) * j, by ring⟩
    push_cast; linear_combination Int.mul_ediv_cancel' hdvd

private noncomputable def qTerm (qh : ℂ) (c : ℤ) (a b d : ℕ) (s sa sb sd m : ℤ) : ℂ :=
  (-1 : ℂ) ^ m * qh ^ (c * m * (m + 1) + s * m) * polyP (qh ^ 2) a (qh ^ (2 * (m + sa) + 1)) *
    polyP (qh ^ 2) b (qh ^ (2 * (m + sb) + 1)) * polyP (qh ^ 2) d (qh ^ (2 * (m + sd) + 1))

private noncomputable def qSum (qh : ℂ) (c : ℤ) (a b d : ℕ) (s sa sb sd : ℤ) : ℂ :=
  ∑' m : ℤ, qTerm qh c a b d s sa sb sd m

private lemma summable_qTerm {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (c : ℤ) (hc : 1 ≤ c) (a b d : ℕ) (s sa sb sd : ℤ) :
    Summable (qTerm qh c a b d s sa sb sd) := by
  have hpos : 0 < ‖qh‖ := norm_pos_iff.mpr hqh0
  have hPb : ∀ (n : ℕ) (sn : ℤ), ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ,
      ‖polyP (qh ^ 2) n (qh ^ (2 * (m + sn) + 1))‖ ≤ C * ‖qh‖ ^ (-(2 * (n : ℤ) * |m|)) :=
    fun n sn => by
      refine ⟨(∑ k ∈ Finset.range (n + 1), ‖(qh ^ 2) ^ (-(2 * ((k : ℤ) * ((n : ℤ) - k)))) *
          QAnalogue.qBinom ((qh ^ 2) ^ 2) n k‖) * ‖qh‖ ^ (-(n : ℤ) * (2 * |sn| + 1)),
        mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity), fun m => ?_⟩
      rw [polyP_def, mul_assoc, ← zpow_add₀ hpos.ne', Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (qh ^ (2 * (m + sn) + 1)) ^ ((2 * (k : ℤ)) - n) *
            (qh ^ 2) ^ (-(2 * ((k : ℤ) * ((n : ℤ) - k)))) * QAnalogue.qBinom ((qh ^ 2) ^ 2) n k =
          ((qh ^ 2) ^ (-(2 * ((k : ℤ) * ((n : ℤ) - k)))) * QAnalogue.qBinom ((qh ^ 2) ^ 2) n k) *
          (qh ^ (2 * (m + sn) + 1)) ^ ((2 * (k : ℤ)) - n) by ring, norm_mul, norm_zpow, norm_zpow,
        ← zpow_mul]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hpos hqh.le ?_)
        (norm_nonneg _)
      have h1 : |2 * (k : ℤ) - n| ≤ n := abs_le.mpr ⟨by omega, by omega⟩
      have h2 : |2 * (m + sn) + 1| ≤ 2 * |m| + 2 * |sn| + 1 := by
        have := abs_add_le m sn
        have := abs_add_le (2 * (m + sn)) 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_one] at this; linarith
      have h3 := (abs_le.mp (show |(2 * (m + sn) + 1) * (2 * (k : ℤ) - n)| ≤
        (2 * |m| + 2 * |sn| + 1) * n by
          rw [abs_mul]; exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity))).1
      nlinarith
  obtain ⟨Ca, hCa, hPa⟩ := hPb a sa; obtain ⟨Cb, hCb, hPb'⟩ := hPb b sb
  obtain ⟨Cd, hCd, hPd⟩ := hPb d sd
  set K : ℤ := |s| + 2 * ((a : ℤ) + b + d)
  have hdom := ((summable_int_q_quad (norm_nonneg _) hqh (c - K)).add
    (summable_int_q_quad (norm_nonneg _) hqh (c + K))).mul_left (Ca * Cb * Cd)
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom).of_norm
  dsimp only [qTerm]; simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (hPa m) (hPb' m)
    (norm_nonneg _) (by positivity)) (hPd m) (norm_nonneg _) (by positivity))
    (zpow_nonneg (norm_nonneg qh) (c * m * (m + 1) + s * m))
  have hE : ‖qh‖ ^ (c * m * (m + 1) + s * m) * (Ca * ‖qh‖ ^ (-(2 * (a : ℤ) * |m|)) *
      (Cb * ‖qh‖ ^ (-(2 * (b : ℤ) * |m|))) * (Cd * ‖qh‖ ^ (-(2 * (d : ℤ) * |m|)))) =
      Ca * Cb * Cd * ‖qh‖ ^ (c * m * (m + 1) + s * m - 2 * ((a : ℤ) + b + d) * |m|) := by
    have : ‖qh‖ ^ (c * m * (m + 1) + s * m) * ‖qh‖ ^ (-(2 * (a : ℤ) * |m|)) *
        ‖qh‖ ^ (-(2 * (b : ℤ) * |m|)) * ‖qh‖ ^ (-(2 * (d : ℤ) * |m|)) =
        ‖qh‖ ^ (c * m * (m + 1) + s * m - 2 * ((a : ℤ) + b + d) * |m|) := by
      simp only [← zpow_add₀ hpos.ne']; congr 1; ring
    linear_combination Ca * Cb * Cd * this
  rw [mul_assoc (‖qh‖ ^ _), mul_assoc (‖qh‖ ^ _)]
  refine le_trans (h4.trans_eq hE) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs1 : -(|s| * |m|) ≤ s * m := by rw [← abs_mul]; exact neg_le_of_abs_le (le_refl _)
  have hc1 : m * m ≤ c * m * m := by nlinarith [sq_nonneg m]
  rcases le_or_gt 0 m with hm | hm
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← zpow_add₀ hpos.ne']; exact zpow_le_zpow_right_of_le_one₀ hpos hqh.le
      (by rw [abs_of_nonneg hm] at *; dsimp only [K]; nlinarith)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [← zpow_add₀ hpos.ne']; exact zpow_le_zpow_right_of_le_one₀ hpos hqh.le
      (by rw [abs_of_neg hm] at *; dsimp only [K]; nlinarith)

private lemma qSum_sub {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (c : ℤ) (hc : 1 ≤ c)
    {a₁ b₁ d₁ a₂ b₂ d₂ : ℕ} {s₁ sa₁ sb₁ sd₁ s₂ sa₂ sb₂ sd₂ : ℤ} (k₁ k₂ : ℂ) :
    k₁ * qSum qh c a₁ b₁ d₁ s₁ sa₁ sb₁ sd₁ - k₂ * qSum qh c a₂ b₂ d₂ s₂ sa₂ sb₂ sd₂ =
      ∑' m, (k₁ * qTerm qh c a₁ b₁ d₁ s₁ sa₁ sb₁ sd₁ m -
        k₂ * qTerm qh c a₂ b₂ d₂ s₂ sa₂ sb₂ sd₂ m) := by
  dsimp only [qSum]; rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_qTerm hqh hqh0 c hc a₁ b₁ d₁ s₁ sa₁ sb₁ sd₁).mul_left k₁).tsum_sub
      ((summable_qTerm hqh hqh0 c hc a₂ b₂ d₂ s₂ sa₂ sb₂ sd₂).mul_left k₂)]

private lemma qSum_shift {qh : ℂ} (hqh0 : qh ≠ 0) (c : ℤ) (a b d : ℕ) (s k : ℤ) :
    qSum qh c a b d s k 0 0 = (-1 : ℂ) ^ (-k) * qh ^ (c * k * (k - 1) - s * k) *
      qSum qh c a b d (s - 2 * c * k) 0 (-k) (-k) := by
  dsimp only [qSum, qTerm]; rw [← tsum_mul_left, ← tsum_int_shift _ (-k)]
  refine tsum_congr fun m => ?_
  have h1 : (-1 : ℂ) ^ (m + -k) = (-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ m := by
    rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), mul_comm]
  have h2 : qh ^ (c * (m + -k) * (m + -k + 1) + s * (m + -k)) =
      qh ^ (c * k * (k - 1) - s * k) * qh ^ (c * m * (m + 1) + (s - 2 * c * k) * m) := by
    rw [← zpow_add₀ hqh0]; congr 1; ring
  rw [h1, h2, show m + -k + k = m by ring, add_zero, add_zero]; ring

private lemma tsum_int_eq_two_mul_nat {f : ℤ → ℂ} (hf : Summable f)
    (href : ∀ m : ℤ, f (-1 - m) = f m) : (∑' m : ℤ, f m) = 2 * ∑' m : ℕ, f m := by
  have h1 := tsum_of_nat_of_neg_add_one (f := f)
    (hf.comp_injective Nat.cast_injective) (hf.comp_injective fun a b h => by omega)
  have h2 : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (n : ℤ) :=
    tsum_congr fun n => by rw [show -((n : ℤ) + 1) = -1 - (n : ℤ) by ring, href]
  rw [h1, h2, two_mul]

private lemma fockS_tsum_eq_qSum {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (c : ℤ) (hc : 1 ≤ c) (a b d : ℕ) :
    2 * (∑' m : ℕ, fockS qh m * qh ^ (c * (m : ℤ) * ((m : ℤ) + 1)) *
        polyP (qh ^ 2) a (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m : ℤ) + 1)) *
        polyP (qh ^ 2) d (qh ^ (2 * (m : ℤ) + 1))) =
      qh * qSum qh c a b d 2 0 0 0 - qh⁻¹ * qSum qh c a b d (-2) 0 0 0 := by
  have h1 := (summable_qTerm hqh hqh0 c hc a b d 2 0 0 0).mul_left qh
  have h2 := (summable_qTerm hqh hqh0 c hc a b d (-2) 0 0 0).mul_left qh⁻¹
  have hpt : ∀ m : ℤ, fockS qh m * qh ^ (c * m * (m + 1)) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) *
      polyP (qh ^ 2) b (qh ^ (2 * m + 1)) * polyP (qh ^ 2) d (qh ^ (2 * m + 1)) =
      qh * qTerm qh c a b d 2 0 0 0 m - qh⁻¹ * qTerm qh c a b d (-2) 0 0 0 m := fun m => by
    dsimp only [qTerm]; simp only [fockS_def, add_zero]
    linear_combination -((-1 : ℂ) ^ m * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) *
      polyP (qh ^ 2) b (qh ^ (2 * m + 1)) * polyP (qh ^ 2) d (qh ^ (2 * m + 1))) *
      qBracket_mul_zpow hqh0 c m
  rw [← tsum_int_eq_two_mul_nat ((h1.sub h2).congr fun m => (hpt m).symm) fun m => by
    rw [fockS_reflect, show c * (-1 - m) * (-1 - m + 1) = c * m * (m + 1) by ring,
      show 2 * (-1 - m) + 1 = -(2 * m + 1) by ring, zpow_neg, polyP_inv, polyP_inv, polyP_inv],
    qSum_sub hqh hqh0 c hc]; exact tsum_congr hpt

private noncomputable def fockOrthInt (qh : ℂ) (a b : ℕ) : ℂ :=
  ∑' m : ℕ, fockS qh m * qh ^ (2 * (m : ℤ) * ((m : ℤ) + 1)) *
    polyP (qh ^ 2) a (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m : ℤ) + 1))

private lemma fockOrthInt_eq_qSum {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b : ℕ) :
    2 * fockOrthInt qh a b = qh * qSum qh 2 a b 0 2 0 0 0 - qh⁻¹ * qSum qh 2 a b 0 (-2) 0 0 0 := by
  simpa only [fockOrthInt, polyP_zero,
    mul_one] using fockS_tsum_eq_qSum hqh hqh0 2 (by norm_num) a b 0

private lemma fockOrthInt_zero_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) :
    fockOrthInt qh 0 0 = normFock qh := by
  have h1 : qh * qSum qh 2 0 0 0 2 0 0 0 = -qh⁻¹ * bigTheta4Const (qh ^ 2) := by
    rw [bigTheta4Const_eq_tsum (norm_sq_lt_one hqh), qSum, ← tsum_mul_left, ← tsum_mul_left]
    conv_rhs => rw [← tsum_int_shift _ 1]
    refine tsum_congr fun m => ?_; dsimp only [qTerm]; simp only [polyP_zero, mul_one]
    rw [show (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) by
      rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero)]; ring]
    have hp : qh * qh ^ (2 * m * (m + 1) + 2 * m) = qh⁻¹ * (qh ^ 2) ^ ((m + 1) ^ 2) := by
      rw [← zpow_one_add₀ hqh0, ← zpow_neg_one, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0]
      congr 1; ring
    linear_combination (-1 : ℂ) ^ m * hp
  have h2 : qh⁻¹ * qSum qh 2 0 0 0 (-2) 0 0 0 = qh⁻¹ * bigTheta4Const (qh ^ 2) := by
    rw [bigTheta4Const_eq_tsum (norm_sq_lt_one hqh), qSum, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_; dsimp only [qTerm]; simp only [polyP_zero, mul_one]
    have hp : qh⁻¹ * qh ^ (2 * m * (m + 1) + -2 * m) = qh⁻¹ * (qh ^ 2) ^ (m ^ 2) := by
      rw [← zpow_neg_one, ← zpow_add₀ hqh0, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0]
      congr 1; ring
    linear_combination (-1 : ℂ) ^ m * hp
  apply mul_left_cancel₀ two_ne_zero; rw [fockOrthInt_eq_qSum hqh hqh0, h1, h2, normFock_def]; ring

private lemma fockOrthInt_zero_succ {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (b : ℕ) :
    fockOrthInt qh 0 (b + 1) = 0 := by
  have hLHS : 2 * fockOrthInt qh 0 (b + 1) = (qh ^ 2) ^ (-(b : ℤ)) *
      (qh ^ 2 * qSum qh 2 b 0 0 4 1 0 0 - (qh ^ 2)⁻¹ * qSum qh 2 b 0 0 (-4) (-1) 0 0) := by
    rw [fockOrthInt_eq_qSum hqh hqh0, qSum_sub hqh hqh0 2 (by norm_num),
      qSum_sub hqh hqh0 2 (by norm_num), ← tsum_mul_left]; refine tsum_congr fun m => ?_
    dsimp only [qTerm]; simp only [polyP_zero, add_zero, mul_one, ← sub_eq_add_neg]
    have hp1 : qh ^ 2 * qh ^ (2 * m * (m + 1) + 4 * m) =
        qh ^ (2 * m * (m + 1)) * (qh ^ (2 * m + 1)) ^ 2 := by
      rw [← zpow_natCast qh 2, ← zpow_add₀ hqh0, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hqh0]
      congr 1; ring
    have hp2 : (qh ^ 2)⁻¹ * qh ^ (2 * m * (m + 1) + -4 * m) =
        qh ^ (2 * m * (m + 1)) * ((qh ^ (2 * m + 1))⁻¹) ^ 2 := by
      rw [← zpow_natCast qh 2, ← zpow_neg, ← zpow_add₀ hqh0, ← zpow_neg, ← zpow_natCast _ 2,
        ← zpow_mul, ← zpow_add₀ hqh0]; congr 1; ring
    linear_combination (-1 : ℂ) ^ m * polyP (qh ^ 2) (b + 1) (qh ^ (2 * m + 1)) *
      qBracket_mul_zpow hqh0 2 m + (-1 : ℂ) ^ m * qh ^ (2 * m * (m + 1)) *
      (polyP_lat_rels hqh hqh0 b m).1 -
      (qh ^ 2) ^ (-(b : ℤ)) * (-1 : ℂ) ^ m * polyP (qh ^ 2) b (qh ^ (2 * (m + 1) + 1)) * hp1 +
      (qh ^ 2) ^ (-(b : ℤ)) * (-1 : ℂ) ^ m * polyP (qh ^ 2) b (qh ^ (2 * (m - 1) + 1)) * hp2
  have hsh1 := qSum_shift hqh0 2 b 0 0 4 1; have hsh2 := qSum_shift hqh0 2 b 0 0 (-4) (-1)
  norm_num at hsh1 hsh2
  have hqeq : qSum qh 2 b 0 0 0 0 (-1) (-1) = qSum qh 2 b 0 0 0 0 1 1 :=
    tsum_congr fun _ => by simp [qTerm, polyP_zero]
  rw [hsh1, hsh2, hqeq] at hLHS
  have hqp : qh ^ 2 * (qh ^ 4)⁻¹ = (qh ^ 2)⁻¹ := by field_simp [hqh0]
  apply mul_left_cancel₀ two_ne_zero; rw [mul_zero, hLHS]
  linear_combination -(qh ^ 2) ^ (-(b : ℤ)) * qSum qh 2 b 0 0 0 0 1 1 * hqp

private lemma fockOrthInt_succ_succ {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b : ℕ) :
    (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) * fockOrthInt qh a b =
      (qh ^ 2) ^ ((b : ℤ) - (a : ℤ)) * fockOrthInt qh (a + 1) (b + 1) := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hLHS : (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) * (2 * fockOrthInt qh a b) =
      (qh ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) *
        (1 * qSum qh 2 (a + 1) b 0 0 1 0 0 - 1 * qSum qh 2 (a + 1) b 0 0 (-1) 0 0) := by
    rw [fockOrthInt_eq_qSum hqh hqh0, qSum_sub hqh hqh0 2 (by norm_num),
      qSum_sub hqh hqh0 2 (by norm_num), ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [qTerm]; simp only [polyP_zero, add_zero, zero_mul, one_mul, mul_one,
      ← sub_eq_add_neg]
    linear_combination (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) * (-1 : ℂ) ^ m *
      polyP (qh ^ 2) a (qh ^ (2 * m + 1)) * polyP (qh ^ 2) b (qh ^ (2 * m + 1)) *
        qBracket_mul_zpow hqh0 2 m + (-1 : ℂ) ^ m * qh ^ (2 * m * (m + 1)) *
      polyP (qh ^ 2) b (qh ^ (2 * m + 1)) * (polyP_lat_rels hqh hqh0 a m).2.1
  have hsh1 := qSum_shift hqh0 2 (a + 1) b 0 0 1; have hsh2 := qSum_shift hqh0 2 (a + 1) b 0 0 (-1)
  norm_num at hsh1 hsh2; rw [hsh1, hsh2] at hLHS
  have hRHS : (qh ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) *
      ((-1 : ℂ) * qSum qh 2 (a + 1) b 0 (-4) 0 (-1) (-1) -
        (-(qh ^ 4)) * qSum qh 2 (a + 1) b 0 4 0 1 1) =
      (qh ^ 2) ^ ((b : ℤ) - (a : ℤ)) * (2 * fockOrthInt qh (a + 1) (b + 1)) := by
    rw [fockOrthInt_eq_qSum hqh hqh0, qSum_sub hqh hqh0 2 (by norm_num),
      qSum_sub hqh hqh0 2 (by norm_num), ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [qTerm]; simp only [polyP_zero, add_zero, mul_one, ← sub_eq_add_neg]
    have hqpow : (qh ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) * (qh ^ 2) * (qh ^ 2) ^ (b : ℤ) =
        (qh ^ 2) ^ ((b : ℤ) - (a : ℤ)) := by
      rw [← zpow_add_one₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hrec : (qh ^ 2) ^ (b : ℤ) * (polyP (qh ^ 2) (b + 1) (qh ^ (2 * m + 1)) *
        qBracket (qh ^ (2 * m + 1))) = (qh ^ (2 * m + 1)) ^ 2 *
          polyP (qh ^ 2) b (qh ^ (2 * (m + 1) + 1)) -
        ((qh ^ (2 * m + 1))⁻¹) ^ 2 * polyP (qh ^ 2) b (qh ^ (2 * (m - 1) + 1)) := by
      rw [(polyP_lat_rels hqh hqh0 b m).1, ← mul_assoc, ← zpow_add₀ hq0, add_neg_cancel,
        zpow_zero, one_mul]
    have hp1 : qh ^ (2 * m * (m + 1) + -4 * m) =
        qh ^ (2 * m * (m + 1)) * qh ^ 2 * ((qh ^ (2 * m + 1))⁻¹) ^ 2 := by
      rw [← zpow_natCast qh 2, ← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hqh0,
        ← zpow_add₀ hqh0]; congr 1; ring
    have hp2 : qh ^ 4 * qh ^ (2 * m * (m + 1) + 4 * m) =
        qh ^ (2 * m * (m + 1)) * qh ^ 2 * (qh ^ (2 * m + 1)) ^ 2 := by
      rw [← zpow_natCast qh 4, ← zpow_add₀ hqh0, ← zpow_natCast qh 2, ← zpow_natCast _ 2,
        ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
    rw [← hqpow, hp1]
    linear_combination (qh ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) * (-1 : ℂ) ^ m *
      polyP (qh ^ 2) (a + 1) (qh ^ (2 * m + 1)) *
      (polyP (qh ^ 2) b (qh ^ (2 * (m + 1) + 1)) * hp2 - qh ^ 2 * qh ^ (2 * m * (m + 1)) * hrec) -
      (qh ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) * qh ^ 2 * (qh ^ 2) ^ (b : ℤ) * (-1 : ℂ) ^ m *
      polyP (qh ^ 2) (a + 1) (qh ^ (2 * m + 1)) * polyP (qh ^ 2) (b + 1) (qh ^ (2 * m + 1)) *
        qBracket_mul_zpow hqh0 2 m
  apply mul_left_cancel₀ two_ne_zero; linear_combination hLHS + hRHS

private lemma fockOrthInt_eval {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b : ℕ) :
    fockOrthInt qh a b = if a = b then (-1 : ℂ) ^ a * (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) *
      qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a * normFock qh else 0 := by
  induction a generalizing b with
  | zero =>
    cases b
    · simp [fockOrthInt_zero_zero hqh hqh0]
    · simp [fockOrthInt_zero_succ hqh hqh0]
  | succ a ih =>
    cases b with
    | zero =>
      have hsym : fockOrthInt qh (a + 1) 0 = fockOrthInt qh 0 (a + 1) := tsum_congr fun _ => by ring
      simp [hsym, fockOrthInt_zero_succ hqh hqh0]
    | succ b =>
      have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
      have hstep := fockOrthInt_succ_succ hqh hqh0 a b; rw [ih b] at hstep; split_ifs with h
      · have hab : a = b := Nat.succ.inj h; subst hab
        simp only [↓reduceIte, sub_self, zpow_zero, one_mul] at hstep
        rw [← hstep, qPochhammer_succ]
        have hfac : 1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))) =
            -(qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))) * (1 - (qh ^ 2) ^ 2 * ((qh ^ 2) ^ 2) ^ a) := by
          have h1 : (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))) *
              ((qh ^ 2) ^ 2 * ((qh ^ 2) ^ 2) ^ a) = 1 := by
            rw [← pow_succ', ← pow_mul (qh ^ 2) 2 (a + 1), ← zpow_natCast (qh ^ 2),
              ← zpow_add₀ hq0, show -(2 * ((a + 1 : ℕ) : ℤ)) + ((2 * (a + 1) : ℕ) : ℤ) = 0 by
                push_cast; ring, zpow_zero]
          linear_combination h1.symm
        have hqp : (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))) *
            (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) =
            (qh ^ 2) ^ (-(((a + 1) * (a + 1 + 1) : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
        rw [hfac, pow_succ (-1 : ℂ) a]
        linear_combination -((-1 : ℂ) ^ a * qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a *
          (1 - (qh ^ 2) ^ 2 * ((qh ^ 2) ^ 2) ^ a) * normFock qh) * hqp
      · have hab : a ≠ b := fun h' => h (congrArg Nat.succ h')
        simp only [hab, ↓reduceIte, mul_zero] at hstep
        exact (mul_eq_zero.mp hstep.symm).resolve_left (zpow_ne_zero _ hq0)

/-- Orthogonality of $\chi_{a,m}$ and $\overline{\chi}_{m,b}$. -/
theorem fock_chi_orthogonality {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b : ℕ) :
    (∑' m : ℕ, fockChi qh a m * fockS qh m * fockChiBar qh m b) =
      if a = b then normFock qh else 0 := by
  have hq := norm_sq_lt_one hqh
  have hterm : ∀ m : ℕ, fockChi qh a m * fockS qh m * fockChiBar qh m b =
      (qh ^ (a ^ 2 + b ^ 2 + 2 * b) * (-1 : ℂ) ^ b /
        (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b)) *
      (fockS qh m * qh ^ (2 * (m : ℤ) * ((m : ℤ) + 1)) *
        polyP (qh ^ 2) a (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m : ℤ) + 1))) :=
    fun m => by
      rw [fockChi_def, fockChiBar_def, show qh ^ (2 * (m : ℤ) * ((m : ℤ) + 1)) =
        qh ^ ((m : ℤ) * ((m : ℤ) + 1)) * qh ^ ((m : ℤ) * ((m : ℤ) + 1)) by
          rw [← zpow_add₀ hqh0]; congr 1; ring,
        show qh ^ (a ^ 2 + b ^ 2 + 2 * b) = qh ^ (a ^ 2) * qh ^ (b ^ 2 + 2 * b) by
          rw [← pow_add]; congr 1; ring]
      field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b]
  simp_rw [hterm, tsum_mul_left]; change _ * fockOrthInt qh a b = _
  rw [fockOrthInt_eval hqh hqh0 a b]; split_ifs with hab
  · subst hab; rw [← fockSqrtPoch_sq, sq (fockSqrtPoch _ _)]
    have hqp : qh ^ (a ^ 2 + a ^ 2 + 2 * a) * (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast qh, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0,
        show ((a ^ 2 + a ^ 2 + 2 * a : ℕ) : ℤ) + (2 : ℕ) * -((a * (a + 1) : ℕ) : ℤ) = 0 by
          push_cast; ring, zpow_zero]
    have hneg : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by rw [← mul_pow]; norm_num
    calc _ = (qh ^ (a ^ 2 + a ^ 2 + 2 * a) * (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ))) *
          ((-1 : ℂ) ^ a * (-1 : ℂ) ^ a) * normFock qh := by field_simp [fockSqrtPoch_ne_zero hq a]
      _ = normFock qh := by rw [hqp, hneg, one_mul, one_mul]
  · simp

/-- Orthogonality of $\langle \lambda, a | \mu, m \rangle$ and
$\langle \mu, m | \lambda, b \rangle$. -/
theorem fock_orthogonality {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (a b : ℕ) :
    (∑' m : ℕ, fockKet qh lam mu a m * fockS qh m * fockBra qh mu lam m b) =
      if a = b then 1 else 0 := by
  have hterm : ∀ m : ℕ, fockKet qh lam mu a m * fockS qh m * fockBra qh mu lam m b =
      ((normFock qh)⁻¹ * (mu / lam) ^ a * ((mu / lam)⁻¹) ^ b) *
        (fockChi qh a m * fockS qh m * fockChiBar qh m b) := fun m => by
    rw [fockKet_def, fockBra_def]; ring
  simp_rw [hterm, tsum_mul_left, fock_chi_orthogonality hqh hqh0 a b]; split_ifs with hab
  · subst hab
    have hc : (mu / lam) ^ a * ((mu / lam)⁻¹) ^ a = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (div_ne_zero hmu hlam), one_pow]
    rw [mul_assoc (normFock qh)⁻¹, hc, mul_one, inv_mul_cancel₀ (normFock_ne_zero hqh hqh0)]
  · simp

/-- Bilateral vanishing identity $\sum_{m \in \mathbb{Z}} \chi_{a,m} [q^{m+1/2}]
\overline{\chi}_{m,b} = 0$ by antisymmetry under $m \mapsto -1 - m$. -/
theorem fock_chi_bilateral_zero (qh : ℂ) (a b : ℕ) :
    (∑' m : ℤ, fockChi qh a m * qBracket (qh ^ (2 * m + 1)) * fockChiBar qh m b) = 0 := by
  set f : ℤ → ℂ := fun m => fockChi qh a m * qBracket (qh ^ (2 * m + 1)) * fockChiBar qh m b
  let e : ℤ ≃ ℤ := ⟨fun m => -1 - m, fun m => -1 - m, fun _ => by dsimp; omega,
    fun _ => by dsimp; omega⟩
  have h2 : (∑' m : ℤ, f (e m)) = -(∑' m : ℤ, f m) := by
    rw [← tsum_neg]; refine tsum_congr fun m => ?_; change f (-1 - m) = -f m; dsimp only [f]
    rw [fockChi_reflect, fockChiBar_reflect,
      show 2 * (-1 - m) + 1 = -(2 * m + 1) by ring, zpow_neg, qBracket_inv]; ring
  exact mul_left_cancel₀ two_ne_zero (by linear_combination (e.tsum_eq f).symm.trans h2)

/-- Explicit ket basis change formula paired against $\langle \lambda, a |$. -/
theorem fock_basis_change_ket {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (a c : ℕ) :
    (lam / mu) ^ c * (∑' m : ℕ, fockKet qh lam mu a m * fockS qh m * fockChiBar qh m c) =
      fockBasisVec c a := by
  have hterm : ∀ m : ℕ, fockKet qh lam mu a m * fockS qh m * fockChiBar qh m c =
      (mu / lam) ^ c * (fockKet qh lam mu a m * fockS qh m * fockBra qh mu lam m c) := fun m => by
    rw [fockBra_def]
    have hc : (mu / lam) ^ c * ((mu / lam)⁻¹) ^ c = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (div_ne_zero hmu hlam), one_pow]
    linear_combination -fockKet qh lam mu a m * fockS qh m * fockChiBar qh m c * hc
  simp_rw [hterm, tsum_mul_left, fock_orthogonality hqh hqh0 hlam hmu a c]
  have hlm : (lam / mu) ^ c * (mu / lam) ^ c = 1 := by
    rw [← mul_pow, show (lam / mu) * (mu / lam) = 1 by field_simp [hlam, hmu], one_pow]
  rw [← mul_assoc, hlm, one_mul, fockBasisVec_apply]

/-- Explicit bra basis change formula paired against $| \lambda, b \rangle$. -/
theorem fock_basis_change_bra {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (c b : ℕ) :
    (normFock qh)⁻¹ * (mu / lam) ^ c *
        (∑' m : ℕ, fockChi qh c m * fockS qh m * fockBra qh mu lam m b) =
      fockBasisVec b c := by
  have hNF := normFock_ne_zero hqh hqh0
  have hlm : (mu / lam) ^ c * (lam / mu) ^ c = 1 := by
    rw [← mul_pow, show (mu / lam) * (lam / mu) = 1 by field_simp [hlam, hmu], one_pow]
  have hterm : ∀ m : ℕ, fockChi qh c m * fockS qh m * fockBra qh mu lam m b =
      (normFock qh * (lam / mu) ^ c) *
        (fockKet qh lam mu c m * fockS qh m * fockBra qh mu lam m b) := fun m => by
    rw [fockKet_def]; field_simp [hNF]
    linear_combination -fockChi qh c m * fockS qh m * fockBra qh mu lam m b * hlm
  simp_rw [hterm, tsum_mul_left, fock_orthogonality hqh hqh0 hlam hmu c b]
  rw [← mul_assoc, show (normFock qh)⁻¹ * (mu / lam) ^ c * (normFock qh * (lam / mu) ^ c) =
      ((normFock qh)⁻¹ * normFock qh) * ((mu / lam) ^ c * (lam / mu) ^ c) by ring,
    inv_mul_cancel₀ hNF, hlm, one_mul, one_mul, fockBasisVec_apply]

/-- A $\mathbb{V}$-form state $f : \mathbb{Z} \to \mathbb{C}$ lies in the Fock space $\mathbb{F}$
if it satisfies the reflection symmetry $f(-1 - m) = f(m)$ and decays exponentially as
$m \to \infty$. -/
structure IsFockVState (f : ℤ → ℂ) : Prop where
  symm : ∀ m : ℤ, f (-1 - m) = f m
  exp_decay : ∃ C A : ℝ, 0 ≤ A ∧ A < 1 ∧ ∀ m : ℕ, ‖f m‖ ≤ C * A ^ m

private lemma qPochhammer_lb {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖qPochhammer Q Q n‖ := by
  have hinf : 0 < ‖qPochhammerInf Q Q‖ :=
    norm_pos_iff.mpr (qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((TauCeti.tendsto_qPochhammer hQ Q).norm.eventually (lt_mem_nhds (half_lt_self hinf)))
  let S : Finset ℝ := insert (‖qPochhammerInf Q Q‖ / 2)
    ((Finset.range N).image fun m => ‖qPochhammer Q Q m‖)
  refine ⟨S.min' (Finset.insert_nonempty _ _),
    (Finset.lt_min'_iff S _).mpr fun y hy => ?_, fun m => ?_⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy'; · positivity
    rcases Finset.mem_image.mp hy' with ⟨m, _, rfl⟩
    exact norm_pos_iff.mpr (qPochhammer_ne_zero_iff.mpr fun k _ h => by
      have hn : ‖Q * Q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _)) (by simpa using hQ)
      rw [h, norm_one] at hn; exact lt_irrefl 1 hn)
  · by_cases hm : m < N
    · exact Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))
    · exact le_trans (Finset.min'_le S _ (Finset.mem_insert_self _ _)) (hN m (not_lt.mp hm)).le

private lemma fockChi_poly_expand {qh : ℂ} (hqh0 : qh ≠ 0) (a : ℕ) (m : ℤ) :
    qh ^ (a ^ 2) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) * qh ^ (m * (m + 1)) =
      ∑ k ∈ Finset.range (a + 1),
        qh ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) *
          QAnalogue.qBinom ((qh ^ 2) ^ 2) a k := by
  rw [polyP_def, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : qh ^ (a ^ 2) * ((qh ^ (2 * m + 1)) ^ ((2 * (k : ℤ)) - (a : ℤ)) *
      (qh ^ 2) ^ (-(2 * ((k : ℤ) * ((a : ℤ) - (k : ℤ)))))) * qh ^ (m * (m + 1)) =
      qh ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) := by
    rw [← zpow_natCast qh, ← zpow_mul, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0,
      ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; push_cast; ring
  linear_combination QAnalogue.qBinom ((qh ^ 2) ^ 2) a k * h1

/-- Fubini associativity of the $\mathbb{V}$-form completeness sum for any Fock state. -/
theorem isFockVState_fubini {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) {f : ℤ → ℂ} (hf : IsFockVState f) (m' : ℕ) :
    (∑' a : ℕ, fockBra qh mu lam m' a *
        ∑' m : ℕ, fockKet qh lam mu a m * fockS qh m * f m) =
      ∑' m : ℕ, (∑' a : ℕ, fockBra qh mu lam m' a * fockKet qh lam mu a m) *
        fockS qh m * f m := by
  have hpos : 0 < ‖qh‖ := norm_pos_iff.mpr hqh0
  have hq4 : ‖(qh ^ 2) ^ 2‖ < 1 := norm_sq_lt_one (norm_sq_lt_one hqh)
  obtain ⟨δ, hδpos, hδ⟩ := qPochhammer_lb hq4
  set B : ℝ := Real.exp (‖(qh ^ 2) ^ 2‖ / (1 - ‖(qh ^ 2) ^ 2‖)) / (δ * δ)
  have hB : ∀ a k : ℕ, k ≤ a → ‖QAnalogue.qBinom ((qh ^ 2) ^ 2) a k‖ ≤ B := fun a k hka => by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq4 hka, norm_div, norm_mul]
    exact div_le_div₀ (Real.exp_pos _).le (QCalculus.norm_qPochhammer_le_exp _ hq4 a)
      (mul_pos hδpos hδpos) (mul_le_mul (hδ k) (hδ (a - k)) hδpos.le (norm_nonneg _))
  have hsp : ∀ a : ℕ, Real.sqrt δ ≤ ‖fockSqrtPoch (qh ^ 2) a‖ := fun a => by
    have hle : (Real.sqrt δ) ^ 2 ≤ ‖fockSqrtPoch (qh ^ 2) a‖ ^ 2 := by
      rw [Real.sq_sqrt hδpos.le, ← norm_pow, fockSqrtPoch_sq]; exact hδ a
    nlinarith [Real.sqrt_nonneg δ, norm_nonneg (fockSqrtPoch (qh ^ 2) a)]
  have hS : ∀ s : ℤ, Summable (fun u : ℤ => ‖qh‖ ^ (u * (u + s))) := fun s =>
    (summable_int_q_quad (norm_nonneg qh) hqh s).congr fun u => by
      rw [← zpow_add₀ hpos.ne']; congr 1; ring
  set S0 : ℝ := ∑' u : ℤ, ‖qh‖ ^ (u * (u + 1)); set S1 : ℝ := ∑' u : ℤ, ‖qh‖ ^ (u * (u + -1))
  have hsum_img : ∀ (a : ℕ) (m s : ℤ),
      (∑ k ∈ Finset.range (a + 1),
        ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + s))) ≤
        ∑' u : ℤ, ‖qh‖ ^ (u * (u + s)) := fun a m s => by
    have hinj : Function.Injective (fun k : ℕ => 2 * (k : ℤ) - a + m) := fun _ _ h => by
      dsimp at h; omega
    rw [← Finset.sum_image (f := fun u : ℤ => ‖qh‖ ^ (u * (u + s))) (fun _ _ _ _ h => hinj h)]
    exact (hS s).sum_le_tsum _ fun _ _ => zpow_nonneg (norm_nonneg _) _
  have hchi : ∀ (a : ℕ) (m : ℤ), ‖fockChi qh a m‖ ≤ B / Real.sqrt δ * S0 := fun a m => by
    rw [fockChi_def, show qh ^ (a ^ 2) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) /
        fockSqrtPoch (qh ^ 2) a * qh ^ (m * (m + 1)) = (qh ^ (a ^ 2) *
        polyP (qh ^ 2) a (qh ^ (2 * m + 1)) * qh ^ (m * (m + 1))) /
        fockSqrtPoch (qh ^ 2) a by ring, norm_div, fockChi_poly_expand hqh0]
    have hnum : ‖∑ k ∈ Finset.range (a + 1), qh ^ ((2 * (k : ℤ) - a + m) *
        (2 * (k : ℤ) - a + m + 1)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) a k‖ ≤ B * S0 :=
      calc _ ≤ ∑ k ∈ Finset.range (a + 1), ‖qh ^ ((2 * (k : ℤ) - a + m) *
              (2 * (k : ℤ) - a + m + 1)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) a k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (a + 1),
              ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) * B :=
            Finset.sum_le_sum fun k hk => by
              rw [norm_mul, norm_zpow]
              exact mul_le_mul_of_nonneg_left
                (hB a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
                (zpow_nonneg (norm_nonneg _) _)
        _ ≤ B * S0 := by
            rw [← Finset.sum_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (hsum_img a m 1) (by positivity)
    exact (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr hδpos) (hsp a)).trans_eq (by ring)
  have hchi_inv : ∀ a m : ℕ, ‖(qh ^ 2) ^ a * fockChi qh a m * (qh ^ (2 * (m : ℤ) + 1))⁻¹‖ ≤
      B / (Real.sqrt δ * ‖qh‖) * (if 2 * m ≤ a then ‖qh‖ ^ a * S0 else S1) := fun a m => by
    rw [fockChi_def, show (qh ^ 2) ^ a * (qh ^ (a ^ 2) * polyP (qh ^ 2) a (qh ^ (2 * (m : ℤ) + 1)) /
        fockSqrtPoch (qh ^ 2) a * qh ^ ((m : ℤ) * ((m : ℤ) + 1))) * (qh ^ (2 * (m : ℤ) + 1))⁻¹ =
      (qh ^ 2) ^ a * (qh ^ (2 * (m : ℤ) + 1))⁻¹ * (qh ^ (a ^ 2) * polyP (qh ^ 2) a
        (qh ^ (2 * (m : ℤ) + 1)) * qh ^ ((m : ℤ) * ((m : ℤ) + 1))) / fockSqrtPoch (qh ^ 2) a by
        ring, norm_div, fockChi_poly_expand hqh0, Finset.mul_sum]
    have hnum : ‖∑ k ∈ Finset.range (a + 1), (qh ^ 2) ^ a * (qh ^ (2 * (m : ℤ) + 1))⁻¹ *
        (qh ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) *
          QAnalogue.qBinom ((qh ^ 2) ^ 2) a k)‖ ≤
        B * ‖qh‖⁻¹ * (if 2 * m ≤ a then ‖qh‖ ^ a * S0 else S1) :=
      calc _ ≤ ∑ k ∈ Finset.range (a + 1), ‖(qh ^ 2) ^ a * (qh ^ (2 * (m : ℤ) + 1))⁻¹ *
              (qh ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) *
                QAnalogue.qBinom ((qh ^ 2) ^ 2) a k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (a + 1), B * ‖qh‖⁻¹ *
              (if 2 * m ≤ a then ‖qh‖ ^ a *
                ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1))
               else ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + -1))) :=
            Finset.sum_le_sum fun k hk => by
              rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_zpow, norm_zpow]
              have hqeq : (‖qh‖ ^ 2) ^ a * (‖qh‖ ^ (2 * (m : ℤ) + 1))⁻¹ *
                  ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) = ‖qh‖⁻¹ *
                  ‖qh‖ ^ (2 * ((a : ℤ) - m) +
                    (2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1)) := by
                rw [← pow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hpos.ne',
                  ← zpow_add₀ hpos.ne', ← zpow_add₀ hpos.ne']; congr 1; push_cast; ring
              rw [← mul_assoc ((‖qh‖ ^ 2) ^ a * _), hqeq]
              have hleE : ‖qh‖ ^ (2 * ((a : ℤ) - m) + (2 * (k : ℤ) - a + m) *
                  (2 * (k : ℤ) - a + m + 1)) ≤ if 2 * m ≤ a then ‖qh‖ ^ a *
                  ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + 1))
                  else ‖qh‖ ^ ((2 * (k : ℤ) - a + m) * (2 * (k : ℤ) - a + m + -1)) := by
                split_ifs with hma
                · rw [← zpow_natCast, ← zpow_add₀ hpos.ne']
                  exact zpow_le_zpow_right_of_le_one₀ hpos hqh.le (by omega)
                · exact zpow_le_zpow_right_of_le_one₀ hpos hqh.le (by nlinarith)
              exact (mul_le_mul (mul_le_mul_of_nonneg_left hleE (by positivity))
                (hB a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)
                (by split_ifs <;> positivity)).trans_eq (by ring)
        _ ≤ B * ‖qh‖⁻¹ * (if 2 * m ≤ a then ‖qh‖ ^ a * S0 else S1) := by
            rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity); split_ifs
            · rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hsum_img a m 1) (by positivity)
            · exact hsum_img a m (-1)
    exact (div_le_div₀ (by split_ifs <;> positivity) hnum (Real.sqrt_pos.mpr hδpos)
      (hsp a)).trans_eq (by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)
  obtain ⟨Cf, A, hA0, hA1, hfm⟩ := hf.exp_decay
  set ρ₁ : ℝ := max ‖qh‖ (Real.sqrt (Real.sqrt A)); set ρ₂ : ℝ := Real.sqrt A
  have hρ₁_0 : 0 ≤ ρ₁ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hρ₁_1 : ρ₁ < 1 :=
    max_lt hqh (by rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos]; linarith)
  have hρ₂_0 : 0 ≤ ρ₂ := Real.sqrt_nonneg A
  have hρ₂_1 : ρ₂ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  set C1 : ℝ := B / Real.sqrt δ * S0; set C2 : ℝ := B / (Real.sqrt δ * ‖qh‖) * max S0 S1
  have hS0nn : 0 ≤ S0 := tsum_nonneg fun _ => zpow_nonneg (norm_nonneg _) _
  have hC1nn : 0 ≤ C1 := by positivity
  have hC2nn : 0 ≤ C2 := mul_nonneg (by positivity) (le_trans hS0nn (le_max_left _ _))
  set M : ℝ := ‖(normFock qh)⁻¹‖ * C1 * (C1 + C2) * max Cf 0
  have hdom : Summable (fun p : ℕ × ℕ => (M * ρ₁ ^ p.1) * ρ₂ ^ p.2) :=
    ((summable_geometric_of_lt_one hρ₁_0 hρ₁_1).mul_left M).mul_of_nonneg
      (summable_geometric_of_lt_one hρ₂_0 hρ₂_1) (fun _ => by positivity) (fun _ => by positivity)
  have hsumm : Summable (Function.uncurry fun a m : ℕ =>
      fockBra qh mu lam m' a * fockKet qh lam mu a m * fockS qh m * f m) := by
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨a, m⟩ => ?_) hdom).of_norm
    dsimp only [Function.uncurry]
    have hml : ((mu / lam)⁻¹) ^ a * (mu / lam) ^ a = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (div_ne_zero hmu hlam), one_pow]
    have hrew : fockBra qh mu lam m' a * fockKet qh lam mu a m * fockS qh m * f m =
        (normFock qh)⁻¹ * ((-1 : ℂ) ^ a * (-1 : ℂ) ^ (m : ℤ)) * fockChi qh a m' *
          ((qh ^ 2) ^ a * fockChi qh a m * qBracket (qh ^ (2 * (m : ℤ) + 1))) * f m := by
      rw [fockBra_def, fockKet_def, fockChiBar_eq_mul_fockChi, fockS_def]
      linear_combination (normFock qh)⁻¹ * (-1 : ℂ) ^ a * (qh ^ 2) ^ a * fockChi qh a m' *
        fockChi qh a m * (-1 : ℂ) ^ (m : ℤ) * qBracket (qh ^ (2 * (m : ℤ) + 1)) * f m * hml
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_zpow, norm_neg,
      norm_one, one_pow, one_zpow, one_mul, mul_one]
    have hbr : ‖(qh ^ 2) ^ a * fockChi qh a m * qBracket (qh ^ (2 * (m : ℤ) + 1))‖ ≤
        (C1 + C2) * (if 2 * m ≤ a then ‖qh‖ ^ a else 1) := by
      rw [qBracket_def, mul_sub]; refine le_trans (norm_sub_le _ _) ?_
      have h1 : ‖(qh ^ 2) ^ a * fockChi qh a m * qh ^ (2 * (m : ℤ) + 1)‖ ≤
          C1 * (if 2 * m ≤ a then ‖qh‖ ^ a else 1) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_zpow]
        have hq1 : ‖qh‖ ^ (2 * (m : ℤ) + 1) ≤ 1 := by
          rw [show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          exact pow_le_one₀ (norm_nonneg _) hqh.le
        have hq2 : (‖qh‖ ^ 2) ^ a ≤ if 2 * m ≤ a then ‖qh‖ ^ a else 1 := by
          rw [← pow_mul]; split_ifs
          · exact pow_le_pow_of_le_one (norm_nonneg _) hqh.le (by omega)
          · exact pow_le_one₀ (norm_nonneg _) hqh.le
        exact (mul_le_mul (mul_le_mul hq2 (hchi a m) (norm_nonneg _) (by split_ifs <;> positivity))
          hq1 (zpow_nonneg (norm_nonneg _) _) (by split_ifs <;> positivity)).trans_eq (by ring)
      have h2 : ‖(qh ^ 2) ^ a * fockChi qh a m * (qh ^ (2 * (m : ℤ) + 1))⁻¹‖ ≤
          C2 * (if 2 * m ≤ a then ‖qh‖ ^ a else 1) := by
        refine le_trans (hchi_inv a m) ?_; dsimp only [C2]; split_ifs
        · rw [mul_assoc, mul_comm (max S0 S1)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left S0 S1)
            (by positivity)) (by positivity)
        · rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_max_right S0 S1) (by positivity)
      linarith
    have hpow_le : (if 2 * m ≤ a then ‖qh‖ ^ a else 1) * A ^ m ≤ ρ₁ ^ a * ρ₂ ^ m := by
      have hA_le : A ≤ ρ₂ := by
        have h2 : Real.sqrt (A ^ 2) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hA0] at h2
      split_ifs with hma
      · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) a)
          (pow_le_pow_left₀ hA0 hA_le m) (pow_nonneg hA0 m) (pow_nonneg hρ₁_0 a)
      · rw [one_mul, ← Real.sq_sqrt hA0, ← pow_mul, mul_comm 2 m, pow_mul, sq]
        have hle1 : ρ₂ ^ m ≤ (Real.sqrt (Real.sqrt A)) ^ a := by
          rw [← Real.sq_sqrt hρ₂_0, ← pow_mul]
          exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hρ₂_1.le) (by omega)
        exact mul_le_mul_of_nonneg_right (le_trans hle1
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) a)) (pow_nonneg hρ₂_0 m)
    have hfm' : ‖f m‖ ≤ max Cf 0 * A ^ m :=
      le_trans (hfm m) (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hA0 m))
    calc _ ≤ ‖(normFock qh)⁻¹‖ * C1 * ((C1 + C2) * (if 2 * m ≤ a then ‖qh‖ ^ a else 1)) *
            (max Cf 0 * A ^ m) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hchi a m') (norm_nonneg _)) hbr
            (norm_nonneg _) (by positivity)) hfm' (norm_nonneg _) (by split_ifs <;> positivity)
      _ = M * ((if 2 * m ≤ a then ‖qh‖ ^ a else 1) * A ^ m) := by dsimp only [M]; ring
      _ ≤ M * (ρ₁ ^ a * ρ₂ ^ m) := mul_le_mul_of_nonneg_left hpow_le (by dsimp only [M]; positivity)
      _ = M * ρ₁ ^ a * ρ₂ ^ m := by ring
  calc (∑' a : ℕ, fockBra qh mu lam m' a * ∑' m : ℕ, fockKet qh lam mu a m * fockS qh m * f m)
      = ∑' a : ℕ, ∑' m : ℕ, fockBra qh mu lam m' a * fockKet qh lam mu a m * fockS qh m * f m :=
        tsum_congr fun a => by rw [← tsum_mul_left]; exact tsum_congr fun m => by ring
    _ = ∑' m : ℕ, ∑' a : ℕ, fockBra qh mu lam m' a * fockKet qh lam mu a m * fockS qh m * f m :=
        hsumm.tsum_comm.symm
    _ = _ := tsum_congr fun m => by rw [← tsum_mul_right, ← tsum_mul_right]

/-- Reproducing identity for a Fock state $|f\rangle \in \mathbb{F}$. -/
theorem isFockVState_reproducing {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) {f : ℤ → ℂ} (hf : IsFockVState f) (m' : ℕ) :
    (∑' a : ℕ, fockBra qh mu lam m' a *
        ∑' m : ℕ, fockKet qh lam mu a m * fockS qh m * f m) = f m' := by
  rw [isFockVState_fubini hqh hqh0 hlam hmu hf m']; simp_rw [fock_completeness hqh hqh0 hlam hmu m']
  rw [tsum_eq_single m']
  · simp only [↓reduceIte, fockS_def, zpow_natCast]
    have hbr := qBracket_qh_ne_zero hqh hqh0 m'
    have hneg : (-1 : ℂ) ^ m' * (-1 : ℂ) ^ m' = 1 := by rw [← mul_pow]; norm_num
    calc _ = ((-1 : ℂ) ^ m' * (-1 : ℂ) ^ m') *
          (qBracket (qh ^ (2 * (m' : ℤ) + 1)) / qBracket (qh ^ (2 * (m' : ℤ) + 1))) * f m' := by
          ring
      _ = f m' := by rw [hneg, div_self hbr, one_mul, one_mul]
  · intro m hm; simp [Ne.symm hm]

/-! ### Section 4.2.1: Co-product $\mathbb{F} \otimes \mathbb{F}$ and 3-$j$ Symbols $\{a, b, c\}$ -/

/-- Co-product $\mathbb{V}$-basis ket $\langle a, b |\!| \omega; \omega_1/\omega_2, m \rangle$. -/
noncomputable def fockDoubleKet (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (a b : ℕ) (m : ℤ) : ℂ :=
  (lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * fockChi qh a m * fockChi qh b m

theorem fockDoubleKet_def (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (a b : ℕ) (m : ℤ) :
    fockDoubleKet qh lam₁ lam₂ ω₁ ω₂ ω a b m =
      (lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * fockChi qh a m * fockChi qh b m := by
  rfl

/-- Co-product $\mathbb{V}$-basis bra
$\langle \omega; -q \omega_1/\omega_2, m |\!| a, b \rangle$. -/
noncomputable def fockDoubleBra (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (m : ℤ) (a b : ℕ) : ℂ :=
  (-(qh ^ 2) * lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (-(qh ^ 2) * lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b *
    fockChiBar qh m a * fockChiBar qh m b

theorem fockDoubleBra_def (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (m : ℤ) (a b : ℕ) :
    fockDoubleBra qh lam₁ lam₂ ω₁ ω₂ ω m a b =
      (-(qh ^ 2) * lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (-(qh ^ 2) * lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b *
        fockChiBar qh m a * fockChiBar qh m b := by rfl

/-- Co-product normalisation constant $M_F = -q^{-1/2}(q; q)_\infty$. -/
noncomputable abbrev fockMF (qh : ℂ) : ℂ := normMF qh

theorem fockMF_eq_tsum {qh : ℂ} (hqh : ‖qh‖ < 1) :
    fockMF qh = -qh⁻¹ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (m * (3 * m + 1)) := normMF_eq_tsum hqh

/-- Explicit finite 3-$j$ polynomial $\{a, b, c\}$ (eq. `abc`). -/
noncomputable def fockBrace (qh : ℂ) (a b c : ℕ) : ℂ :=
  let q := qh ^ 2
  qPochhammer (q ^ 2) (q ^ 2) a * qPochhammer (q ^ 2) (q ^ 2) b *
    qPochhammer (q ^ 2) (q ^ 2) c * q ^ (a * b + a * c + b * c) *
    ∑ k ∈ Finset.range (min a (min b c) + 1),
      (-1 : ℂ) ^ k * q ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * (k : ℤ) * ((a : ℤ) + b + c)) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (a - k) *
          qPochhammer (q ^ 2) (q ^ 2) (b - k) * qPochhammer (q ^ 2) (q ^ 2) (c - k))

theorem fockBrace_def (qh : ℂ) (a b c : ℕ) :
    fockBrace qh a b c =
      let q := qh ^ 2
      qPochhammer (q ^ 2) (q ^ 2) a * qPochhammer (q ^ 2) (q ^ 2) b *
        qPochhammer (q ^ 2) (q ^ 2) c * q ^ (a * b + a * c + b * c) *
        ∑ k ∈ Finset.range (min a (min b c) + 1),
          (-1 : ℂ) ^ k * q ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * (k : ℤ) * ((a : ℤ) + b + c)) /
            (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (a - k) *
              qPochhammer (q ^ 2) (q ^ 2) (b - k) * qPochhammer (q ^ 2) (q ^ 2) (c - k)) := by
  rfl

theorem fockBrace_zero_right {qh : ℂ} (hqh : ‖qh‖ < 1) (a b : ℕ) :
    fockBrace qh a b 0 = (qh ^ 2) ^ (a * b) := by
  rw [fockBrace_def]; dsimp only
  simp only [min_zero, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_zero,
    mul_zero, zero_mul, sub_zero, Nat.sub_zero, one_mul, mul_one, add_zero, qPochhammer_zero,
    zero_pow (by norm_num : 2 ≠ 0), zpow_zero]
  rw [mul_one_div, mul_comm _ ((qh ^ 2) ^ (a * b)), mul_div_assoc,
    div_self (mul_ne_zero (qPochhammer_q4_ne_zero hqh a) (qPochhammer_q4_ne_zero hqh b)), mul_one]

theorem fockBrace_symm_ab (qh : ℂ) (a b c : ℕ) : fockBrace qh a b c = fockBrace qh b a c := by
  simp only [fockBrace_def, show min a (min b c) = min b (min a c) by omega]
  rw [show qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a * qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) b
        = qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) b * qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a
      by ring, show a * b + a * c + b * c = b * a + b * c + a * c by ring]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ((a : ℤ) + b + c) = (b : ℤ) + a + c by ring]; congr 1; ring

theorem fockBrace_symm_bc (qh : ℂ) (a b c : ℕ) : fockBrace qh a b c = fockBrace qh a c b := by
  simp only [fockBrace_def, min_comm b c]
  rw [show qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a * qPochhammer ((qh ^ 2) ^ 2)
    ((qh ^ 2) ^ 2) b *
        qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) c =
      qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a * qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) c *
        qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) b by ring,
    show a * b + a * c + b * c = a * c + a * b + c * b by ring]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ((a : ℤ) + b + c) = (a : ℤ) + c + b by ring]; congr 1; ring

/-- Exact recursion for $\{a, b, c\}$ (sharp form with $(1 - q^{2a})(1 - q^{2b})$). -/
theorem fockBrace_rec {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b c : ℕ) :
    fockBrace qh a b (c + 1) = (qh ^ 2) ^ (a + b) * fockBrace qh a b c -
      if a = 0 ∨ b = 0 then 0 else (qh ^ 2)⁻¹ * (1 - (qh ^ 2) ^ (2 * a)) *
        (1 - (qh ^ 2) ^ (2 * b)) * fockBrace qh (a - 1) (b - 1) c := by
  set q := qh ^ 2; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hP : ∀ n, qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := qPochhammer_q4_ne_zero hqh
  set T : ℕ → ℕ → ℕ → ℕ → ℂ := fun a b c k =>
    if k ≤ min a (min b c) then
      qPochhammer (q ^ 2) (q ^ 2) a * qPochhammer (q ^ 2) (q ^ 2) b *
        qPochhammer (q ^ 2) (q ^ 2) c * (-1 : ℂ) ^ k *
        q ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * (k : ℤ) * ((a : ℤ) + b + c)) /
          (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (a - k) *
            qPochhammer (q ^ 2) (q ^ 2) (b - k) * qPochhammer (q ^ 2) (q ^ 2) (c - k))
    else 0
  have hB : ∀ a b c N, min a (min b c) ≤ N →
      fockBrace qh a b c = q ^ (a * b + a * c + b * c) * ∑ k ∈ Finset.range (N + 1), T a b c k := by
    intro a' b' c' N hN; rw [fockBrace_def]; dsimp only
    have hsum : (∑ k ∈ Finset.range (N + 1), T a' b' c' k) =
        ∑ k ∈ Finset.range (min a' (min b' c') + 1), T a' b' c' k := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      simp only [T, Finset.mem_range, not_lt] at hk ⊢
      exact ite_eq_right_iff.mpr fun h => by omega
    rw [hsum, show qPochhammer (q ^ 2) (q ^ 2) a' * qPochhammer (q ^ 2) (q ^ 2) b' *
          qPochhammer (q ^ 2) (q ^ 2) c' * q ^ (a' * b' + a' * c' + b' * c') =
        q ^ (a' * b' + a' * c' + b' * c') * (qPochhammer (q ^ 2) (q ^ 2) a' *
          qPochhammer (q ^ 2) (q ^ 2) b' * qPochhammer (q ^ 2) (q ^ 2) c') by ring,
      mul_assoc]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ min a' (min b' c') := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [T, hle, ↓reduceIte]; ring
  have hqS : ∀ n : ℕ, qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
      qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * (n + 1))) := fun n => by
    rw [qPochhammer_succ, ← pow_succ', ← pow_mul q 2 (n + 1)]
  rcases a with _ | a'
  · rw [fockBrace_symm_ab, fockBrace_symm_bc, fockBrace_zero_right hqh, fockBrace_symm_ab,
      fockBrace_symm_bc, fockBrace_zero_right hqh]
    simp only [true_or, ↓reduceIte, sub_zero, zero_add]; rw [← pow_add]; congr 1; ring
  · rcases b with _ | b'
    · rw [fockBrace_symm_bc, fockBrace_zero_right hqh, fockBrace_symm_bc, fockBrace_zero_right hqh]
      simp only [or_true, ↓reduceIte, sub_zero, add_zero]; rw [← pow_add]; congr 1; ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
        Nat.add_sub_cancel]
      set N := min (a' + 1) (min (b' + 1) (c + 1))
      rw [hB (a' + 1) (b' + 1) (c + 1) N le_rfl, hB (a' + 1) (b' + 1) c N (by omega),
        hB a' b' c N (by omega)]
      have hT0 : T (a' + 1) (b' + 1) (c + 1) 0 - T (a' + 1) (b' + 1) c 0 = 0 := by
        simp only [T, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, pow_zero, mul_zero,
          zero_mul, sub_zero, mul_one, qPochhammer_zero, one_mul]
        field_simp [hP (a' + 1), hP (b' + 1), hP (c + 1), hP c]; ring
      have hTj : ∀ j : ℕ, T (a' + 1) (b' + 1) (c + 1) (j + 1) - T (a' + 1) (b' + 1) c (j + 1) =
          -(q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c))) * (1 - q ^ (2 * (a' + 1))) *
            (1 - q ^ (2 * (b' + 1)))) * T a' b' c j := fun j => by
        by_cases hj : j ≤ min a' (min b' c)
        · have hj1 : j + 1 ≤ min (a' + 1) (min (b' + 1) (c + 1)) := by omega
          have hja : a' + 1 - (j + 1) = a' - j := by omega
          have hjb : b' + 1 - (j + 1) = b' - j := by omega
          have hjc : c + 1 - (j + 1) = c - j := by omega
          have hpow1 : q ^ (3 * ((j + 1 : ℕ) : ℤ) ^ 2 - ((j + 1 : ℕ) : ℤ) -
                2 * ((j + 1 : ℕ) : ℤ) * (((a' + 1 : ℕ) : ℤ) + ((b' + 1 : ℕ) : ℤ) +
                  ((c + 1 : ℕ) : ℤ))) =
              q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c))) *
                q ^ (3 * (j : ℤ) ^ 2 - (j : ℤ) - 2 * (j : ℤ) * ((a' : ℤ) + b' + c)) := by
            rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
          by_cases hjc0 : j + 1 ≤ min (a' + 1) (min (b' + 1) c)
          · have hcsub : c - j = (c - (j + 1)) + 1 := by omega
            have hpow2 : q ^ (3 * ((j + 1 : ℕ) : ℤ) ^ 2 - ((j + 1 : ℕ) : ℤ) -
                  2 * ((j + 1 : ℕ) : ℤ) * (((a' + 1 : ℕ) : ℤ) + ((b' + 1 : ℕ) : ℤ) + c)) =
                q ^ (2 * (j + 1)) * (q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c))) *
                  q ^ (3 * (j : ℤ) ^ 2 - (j : ℤ) - 2 * (j : ℤ) * ((a' : ℤ) + b' + c))) := by
              rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
            have hqmul : q ^ (2 * (c - (j + 1) + 1)) * q ^ (2 * (j + 1)) = q ^ (2 * (c + 1)) := by
              rw [← pow_add]; congr 1; omega
            simp only [T, hj, hj1, hjc0, ↓reduceIte, hja, hjb, hjc, hpow1, hpow2, pow_succ (-1 : ℂ),
              hqS a', hqS b', hqS c, hqS j]
            rw [hcsub, hqS (c - (j + 1))]
            have h1 : (1 - q ^ (2 * (j + 1))) ≠ 0 := by
              have hne := hP (j + 1); rw [hqS j] at hne; exact right_ne_zero_of_mul hne
            have h2 : (1 - q ^ (2 * (c - (j + 1) + 1))) ≠ 0 := by
              have hne := hP (c - (j + 1) + 1); rw [hqS] at hne; exact right_ne_zero_of_mul hne
            field_simp [hP j, hP (a' - j), hP (b' - j), hP (c - (j + 1)), h1, h2]
            rw [← hqmul]; ring
          · have hjce : j = c := by omega
            subst hjce
            simp only [T, hj, hj1, hjc0, ↓reduceIte, sub_zero, hja, hjb, hjc, Nat.sub_self,
              qPochhammer_zero, mul_one, hpow1, pow_succ (-1 : ℂ), hqS a', hqS b', hqS j]
            have h1 : (1 - q ^ (2 * (j + 1))) ≠ 0 := by
              have hne := hP (j + 1); rw [hqS j] at hne; exact right_ne_zero_of_mul hne
            field_simp [hP j, hP (a' - j), hP (b' - j), h1]
        · have hj1 : ¬(j + 1 ≤ min (a' + 1) (min (b' + 1) (c + 1))) := by omega
          have hj2 : ¬(j + 1 ≤ min (a' + 1) (min (b' + 1) c)) := by omega
          simp only [T, hj, hj1, hj2, ↓reduceIte, sub_self, mul_zero]
      have hdiff : (∑ k ∈ Finset.range (N + 1), T (a' + 1) (b' + 1) (c + 1) k) -
          (∑ k ∈ Finset.range (N + 1), T (a' + 1) (b' + 1) c k) =
          -(q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c))) * (1 - q ^ (2 * (a' + 1))) *
            (1 - q ^ (2 * (b' + 1)))) * ∑ k ∈ Finset.range (N + 1), T a' b' c k := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', hT0, add_zero, Finset.sum_range_succ]
        have hTN : T a' b' c N = 0 := ite_eq_right_iff.mpr fun h => by omega
        rw [hTN, add_zero, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hTj j
      have hq1 : q ^ ((a' + 1) * (b' + 1) + (a' + 1) * (c + 1) + (b' + 1) * (c + 1)) =
          q ^ ((a' + 1) + (b' + 1)) * q ^ ((a' + 1) * (b' + 1) + (a' + 1) * c + (b' + 1) * c) := by
        rw [← pow_add]; congr 1; ring
      have hq2 : q ^ ((a' + 1) * (b' + 1) + (a' + 1) * (c + 1) + (b' + 1) * (c + 1)) *
          q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c))) =
          q⁻¹ * q ^ (a' * b' + a' * c + b' * c) := by
        rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hq0]
        congr 1; push_cast; ring
      have hsub := congrArg (q ^ ((a' + 1) * (b' + 1) + (a' + 1) * (c + 1) + (b' + 1) * (c +
        1)) * ·)
        hdiff
      rw [mul_sub, ← mul_assoc _ (-(_)), mul_neg, show q ^ ((a' + 1) * (b' + 1) +
        (a' + 1) * (c + 1) + (b' + 1) * (c + 1)) * (q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c))) *
          (1 - q ^ (2 * (a' + 1))) * (1 - q ^ (2 * (b' + 1)))) =
        (q ^ ((a' + 1) * (b' + 1) + (a' + 1) * (c + 1) + (b' + 1) * (c + 1)) *
          q ^ (-(2 * ((a' + 1 : ℤ) + (b' + 1) + c)))) * (1 - q ^ (2 * (a' + 1))) *
          (1 - q ^ (2 * (b' + 1))) by ring, hq2] at hsub
      linear_combination hsub + (∑ k ∈ Finset.range (N + 1), T (a' + 1) (b' + 1) c k) * hq1

/-- Counterexample showing that replacing $q^{2b}$ by $a^{2b}$ in the recursion (source line 1296
misprint $1 - a^{2b}$ for $1 - q^{2b}$) fails at $q_h = 1/2$, $(a, b, c) = (2, 1, 0)$. -/
theorem fockBrace_rec_typo_counterexample :
    let qh : ℂ := 1 / 2; let q := qh ^ 2
    fockBrace qh 2 1 1 ≠
      q ^ (2 + 1) * fockBrace qh 2 1 0 -
        q⁻¹ * (1 - q ^ (2 * 2)) * (1 - (2 : ℂ) ^ (2 * 1)) * fockBrace qh 1 0 0 := by
  dsimp only; have hqh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hrec := fockBrace_rec hqh (by norm_num) 2 1 0
  simp only [fockBrace_zero_right hqh] at hrec
  intro h; rw [show fockBrace (1 / 2) 2 1 1 = fockBrace (1 / 2) 2 1 (0 + 1) from rfl, hrec,
    fockBrace_zero_right hqh, fockBrace_zero_right hqh] at h
  norm_num at h

/-- Adjoint shift identity for $\{a, b, c\}$ used to evaluate the `FKGn` normalisation sum. -/
theorem fockBrace_down {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b c : ℕ) :
    (qh ^ 2) ^ (a + b) * fockBrace qh a b c - (qh ^ 2)⁻¹ * fockBrace qh (a + 1) (b + 1) c =
      if c = 0 then 0 else ((qh ^ 2) ^ 2)⁻¹ * (1 - (qh ^ 2) ^ (2 * c)) *
        fockBrace qh a b (c - 1) := by
  set q := qh ^ 2; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  induction c generalizing a b with
  | zero =>
    simp only [↓reduceIte, fockBrace_zero_right hqh]
    have hp : q ^ (a + b) * q ^ (a * b) = q⁻¹ * q ^ ((a + 1) * (b + 1)) := by
      rw [← pow_add, show (a + 1) * (b + 1) = (a + b + a * b) + 1 by ring, pow_succ']
      field_simp [hq0]
    linear_combination hp
  | succ c ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := fockBrace_rec hqh hqh0 a b c
    have h2 := fockBrace_rec hqh hqh0 (a + 1) (b + 1) c
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
      Nat.add_sub_cancel] at h2
    have hih1 := ih a b
    have hpoly : q ^ (a + b) * q ^ (a + b) - q ^ (a + b + 2) * q ^ (a + b) +
        q⁻¹ * (q⁻¹ * (1 - q ^ (2 * (a + 1))) * (1 - q ^ (2 * (b + 1)))) =
        (q ^ 2)⁻¹ * (1 - q ^ 2) + (1 - q ^ (2 * a)) * (1 - q ^ (2 * b)) := by
      rw [show a + b + 2 = a + b + 2 by rfl, pow_add, pow_add, pow_add,
        show 2 * (a + 1) = 2 * a + 2 by ring, show 2 * (b + 1) = 2 * b + 2 by ring,
        pow_add, pow_add]; field_simp [hq0]; ring
    have hq_shift : q ^ (a + 1 + (b + 1)) = q ^ (a + b + 2) := by congr 1; ring
    by_cases hab : a = 0 ∨ b = 0
    · simp only [hab, ↓reduceIte, sub_zero] at h1
      have hfac0 : (1 - q ^ (2 * a)) * (1 - q ^ (2 * b)) = 0 := by
        rcases hab with rfl | rfl <;> simp
      cases c with
      | zero =>
        simp only [↓reduceIte] at hih1; rw [h1, h2, hq_shift]
        linear_combination fockBrace qh a b 0 * (hpoly + hfac0) + q ^ (a + b + 2) * hih1
      | succ c' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          at hih1
        have h1' := fockBrace_rec hqh hqh0 a b c'
        simp only [hab, ↓reduceIte, sub_zero] at h1'; rw [h1, h2, hq_shift]
        have hstep : (q ^ 2)⁻¹ * (1 - q ^ 2) + (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1))) * q ^ 2 =
            (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1 + 1))) := by
          rw [show 2 * (c' + 1 + 1) = 2 * (c' + 1) + 2 by ring, pow_add]; field_simp [hq0]; ring
        have hqab : q ^ (a + b + 2) = q ^ 2 * q ^ (a + b) := by rw [← pow_add]; congr 1; ring
        linear_combination fockBrace qh a b (c' + 1) * (hpoly + hfac0 - hstep) +
          q ^ (a + b + 2) * hih1 -
          (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1))) * q ^ 2 * h1' -
          (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1))) * fockBrace qh a b c' * hqab
    · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
      have ha_sub : a'.succ - 1 = a' := rfl; have hb_sub : b'.succ - 1 = b' := rfl
      simp only [Nat.succ_ne_zero, or_self, ↓reduceIte, ha_sub, hb_sub] at h1
      have hih2 := ih a' b'
      have hqab' : q ^ (a'.succ + b'.succ) * q⁻¹ = q * q ^ (a' + b') := by
        rw [show a'.succ + b'.succ = a' + b' + 2 by omega, pow_add]; field_simp [hq0]
      have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
      cases c with
      | zero =>
        simp only [↓reduceIte] at hih1 hih2; rw [h1, h2, hq_shift]
        linear_combination fockBrace qh a'.succ b'.succ 0 * hpoly +
          q ^ (a'.succ + b'.succ + 2) * hih1 -
          q * (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) * hih2 -
          (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) * fockBrace qh a' b' 0 * hqab' -
          (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) * fockBrace qh a'.succ b'.succ 0 * hqq
      | succ c' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          at hih1 hih2
        have h1' := fockBrace_rec hqh hqh0 a'.succ b'.succ c'
        simp only [Nat.succ_ne_zero, or_self, ↓reduceIte, ha_sub, hb_sub] at h1'
        rw [h1, h2, hq_shift]
        have hstep : (q ^ 2)⁻¹ * (1 - q ^ 2) + (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1))) * q ^ 2 =
            (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1 + 1))) := by
          rw [show 2 * (c' + 1 + 1) = 2 * (c' + 1) + 2 by ring, pow_add]; field_simp [hq0]; ring
        have hqab : q ^ (a'.succ + b'.succ + 2) = q ^ 2 * q ^ (a'.succ + b'.succ) := by
          rw [← pow_add]; congr 1; ring
        have hq2i : (q ^ 2)⁻¹ * q ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hq0)
        linear_combination fockBrace qh a'.succ b'.succ (c' + 1) * (hpoly - hstep) +
          q ^ (a'.succ + b'.succ + 2) * hih1 -
          q * (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) * hih2 -
          (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) *
            fockBrace qh a' b' (c' + 1) * hqab' -
          (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) *
            fockBrace qh a'.succ b'.succ (c' + 1) * hqq -
          (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1))) * q ^ 2 * h1' -
          (q ^ 2)⁻¹ * (1 - q ^ (2 * (c' + 1))) * fockBrace qh a'.succ b'.succ c' * hqab +
          (1 - q ^ (2 * a'.succ)) * (1 - q ^ (2 * b'.succ)) * (1 - q ^ (2 * (c' + 1))) *
            q⁻¹ * fockBrace qh a' b' c' * (hq2i - hqq)

/-- $\mathbb{V}$-lattice series representation of $\{a, b, c\}$ (eq. `abc-P`). -/
noncomputable def fockBraceSeries (qh : ℂ) (a b c : ℕ) : ℂ :=
  (normMF qh)⁻¹ * qh ^ (a ^ 2 + b ^ 2 + c ^ 2) *
    ∑' m : ℕ, fockS qh m * qh ^ (3 * (m : ℤ) * ((m : ℤ) + 1)) *
      polyP (qh ^ 2) a (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m : ℤ) + 1)) *
      polyP (qh ^ 2) c (qh ^ (2 * (m : ℤ) + 1))

theorem fockBraceSeries_def (qh : ℂ) (a b c : ℕ) :
    fockBraceSeries qh a b c = (normMF qh)⁻¹ * qh ^ (a ^ 2 + b ^ 2 + c ^ 2) *
      ∑' m : ℕ, fockS qh m * qh ^ (3 * (m : ℤ) * ((m : ℤ) + 1)) *
        polyP (qh ^ 2) a (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m : ℤ) + 1)) *
        polyP (qh ^ 2) c (qh ^ (2 * (m : ℤ) + 1)) := by rfl

private lemma fockBraceSeries_zero_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) :
    fockBraceSeries qh 0 0 0 = 1 := by
  have h1 : qh * qSum qh 3 0 0 0 2 0 0 0 = normMF qh := by
    rw [normMF_eq_tsum hqh, qSum, ← tsum_mul_left, ← tsum_mul_left]
    let e : ℤ ≃ ℤ := ⟨fun m => -1 - m, fun m => -1 - m, fun _ => by dsimp; omega,
      fun _ => by dsimp; omega⟩
    rw [← e.tsum_eq]; refine tsum_congr fun m => ?_
    simp only [e, Equiv.coe_fn_mk, qTerm, polyP_zero, mul_one]
    rw [show (-1 : ℂ) ^ (-1 - m) = -((-1 : ℂ) ^ m) by
      rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg_one, zpow_neg,
        ← inv_zpow]; norm_num]
    have hp : qh * qh ^ (3 * (-1 - m) * (-1 - m + 1) + 2 * (-1 - m)) =
        qh⁻¹ * qh ^ (m * (3 * m + 1)) := by
      rw [← zpow_one_add₀ hqh0, ← zpow_neg_one, ← zpow_add₀ hqh0]; congr 1; ring
    linear_combination -((-1 : ℂ) ^ m) * hp
  have h2 : qh⁻¹ * qSum qh 3 0 0 0 (-2) 0 0 0 = -normMF qh := by
    rw [normMF_eq_tsum hqh, qSum, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun m => ?_; dsimp only [qTerm]; simp only [polyP_zero, mul_one]
    have hp : qh ^ (3 * m * (m + 1) + -2 * m) = qh ^ (m * (3 * m + 1)) := by congr 1; ring
    rw [hp]; ring
  have hs := fockS_tsum_eq_qSum hqh hqh0 3 (by norm_num) 0 0 0
  rw [h1, h2] at hs
  have hsum : (∑' m : ℕ, fockS qh m * qh ^ (3 * (m : ℤ) * ((m : ℤ) + 1)) *
      polyP (qh ^ 2) 0 (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) 0 (qh ^ (2 * (m : ℤ) + 1)) *
      polyP (qh ^ 2) 0 (qh ^ (2 * (m : ℤ) + 1))) = normMF qh :=
    mul_left_cancel₀ two_ne_zero (by linear_combination hs)
  rw [fockBraceSeries_def, hsum]; simp [inv_mul_cancel₀ (normMF_ne_zero hqh hqh0)]

private lemma fockBraceSeries_rec {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b c : ℕ) :
    fockBraceSeries qh a b (c + 1) = (qh ^ 2) ^ (a + b) * fockBraceSeries qh a b c -
      if a = 0 ∨ b = 0 then 0 else (qh ^ 2)⁻¹ * (1 - (qh ^ 2) ^ (2 * a)) *
        (1 - (qh ^ 2) ^ (2 * b)) * fockBraceSeries qh (a - 1) (b - 1) c := by
  set T : ℕ → ℕ → ℕ → ℂ := fun a' b' c' => ∑' m : ℕ, fockS qh m *
    qh ^ (3 * (m : ℤ) * ((m : ℤ) + 1)) * polyP (qh ^ 2) a' (qh ^ (2 * (m : ℤ) + 1)) *
    polyP (qh ^ 2) b' (qh ^ (2 * (m : ℤ) + 1)) * polyP (qh ^ 2) c' (qh ^ (2 * (m : ℤ) + 1))
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hLHS : 2 * T a b (c + 1) = (qh ^ 2) ^ (-(c : ℤ)) *
      (qh ^ 2 * qSum qh 3 c a b 4 1 0 0 - (qh ^ 2)⁻¹ * qSum qh 3 c a b (-4) (-1) 0 0) := by
    have hrot : 2 * T a b (c + 1) =
        qh * qSum qh 3 (c + 1) a b 2 0 0 0 - qh⁻¹ * qSum qh 3 (c + 1) a b (-2) 0 0 0 := by
      have := fockS_tsum_eq_qSum hqh hqh0 3 (by norm_num) (c + 1) a b
      rw [← this]; congr 1; exact tsum_congr fun _ => by ring
    rw [hrot, qSum_sub hqh hqh0 3 (by norm_num), qSum_sub hqh hqh0 3 (by norm_num), ← tsum_mul_left]
    refine tsum_congr fun m => ?_; dsimp only [qTerm]; simp only [add_zero, ← sub_eq_add_neg]
    have hp1 : qh ^ 2 * qh ^ (3 * m * (m + 1) + 4 * m) =
        qh ^ (3 * m * (m + 1)) * (qh ^ (2 * m + 1)) ^ 2 := by
      rw [← zpow_natCast qh 2, ← zpow_add₀ hqh0, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hqh0]
      congr 1; ring
    have hp2 : (qh ^ 2)⁻¹ * qh ^ (3 * m * (m + 1) + -4 * m) =
        qh ^ (3 * m * (m + 1)) * ((qh ^ (2 * m + 1))⁻¹) ^ 2 := by
      rw [← zpow_natCast qh 2, ← zpow_neg, ← zpow_add₀ hqh0, ← zpow_neg, ← zpow_natCast _ 2,
        ← zpow_mul, ← zpow_add₀ hqh0]; congr 1; ring
    linear_combination (-1 : ℂ) ^ m * polyP (qh ^ 2) (c + 1) (qh ^ (2 * m + 1)) *
      polyP (qh ^ 2) a (qh ^ (2 * m + 1)) * polyP (qh ^ 2) b (qh ^ (2 * m + 1)) *
        qBracket_mul_zpow hqh0 3 m +
      (-1 : ℂ) ^ m * qh ^ (3 * m * (m + 1)) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) *
        polyP (qh ^ 2) b (qh ^ (2 * m + 1)) * (polyP_lat_rels hqh hqh0 c m).1 -
      (qh ^ 2) ^ (-(c : ℤ)) * (-1 : ℂ) ^ m * polyP (qh ^ 2) c (qh ^ (2 * (m + 1) + 1)) *
        polyP (qh ^ 2) a (qh ^ (2 * m + 1)) * polyP (qh ^ 2) b (qh ^ (2 * m + 1)) * hp1 +
      (qh ^ 2) ^ (-(c : ℤ)) * (-1 : ℂ) ^ m * polyP (qh ^ 2) c (qh ^ (2 * (m - 1) + 1)) *
        polyP (qh ^ 2) a (qh ^ (2 * m + 1)) * polyP (qh ^ 2) b (qh ^ (2 * m + 1)) * hp2
  have hsh1 := qSum_shift hqh0 3 c a b 4 1; have hsh2 := qSum_shift hqh0 3 c a b (-4) (-1)
  norm_num at hsh1 hsh2; rw [hsh1, hsh2] at hLHS
  have hcoef1 : qh ^ 2 * (qh ^ 4)⁻¹ = qh⁻¹ * qh⁻¹ := by field_simp [hqh0]
  have hcoef2 : (qh ^ 2)⁻¹ * qh ^ 2 = 1 := inv_mul_cancel₀ hq0
  have hS : qh ^ 2 * -((qh ^ 4)⁻¹ * qSum qh 3 c a b (-2) 0 (-1) (-1)) -
      (qh ^ 2)⁻¹ * -(qh ^ 2 * qSum qh 3 c a b 2 0 1 1) =
      qh⁻¹ * (qh * qSum qh 3 c a b 2 0 1 1 - qh⁻¹ * qSum qh 3 c a b (-2) 0 (-1) (-1)) := by
    linear_combination qSum qh 3 c a b (-2) 0 (-1) (-1) * (-hcoef1) +
      qSum qh 3 c a b 2 0 1 1 * (hcoef2 - mul_inv_cancel₀ hqh0)
  have hcomb : ∀ m : ℤ, qh * qTerm qh 3 c a b 2 0 1 1 m -
    qh⁻¹ * qTerm qh 3 c a b (-2) 0 (-1) (-1) m =
      (qh ^ 2) ^ ((a : ℤ) + b) * (qh * qTerm qh 3 c a b 2 0 0 0 m -
        qh⁻¹ * qTerm qh 3 c a b (-2) 0 0 0 m) -
      if a = 0 ∨ b = 0 then 0 else
        (qh ^ 2) ^ ((a : ℤ) + b) * (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
          (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) * (qh * qTerm qh 3 c (a - 1) (b - 1) 2 0 0 0 m -
            qh⁻¹ * qTerm qh 3 c (a - 1) (b - 1) (-2) 0 0 0 m) := fun m => by
    have hbr := qBracket_qh_ne_zero hqh hqh0 m
    set ξ := qh ^ (2 * m + 1)
    have hqeq1 : qh * qh ^ (3 * m * (m + 1) + 2 * m) = qh ^ (3 * m * (m + 1)) * ξ := by
      dsimp only [ξ]; rw [← zpow_one_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
    have hqeq2 : qh⁻¹ * qh ^ (3 * m * (m + 1) + -2 * m) = qh ^ (3 * m * (m + 1)) * ξ⁻¹ := by
      dsimp only [ξ]; rw [← zpow_neg_one, ← zpow_add₀ hqh0, ← zpow_neg, ← zpow_add₀ hqh0]
      congr 1; ring
    have hd : ∀ n : ℕ, ξ * polyP (qh ^ 2) n (qh ^ (2 * (m + 1) + 1)) -
        ξ⁻¹ * polyP (qh ^ 2) n (qh ^ (2 * (m - 1) + 1)) =
        (qh ^ 2) ^ (n : ℤ) * polyP (qh ^ 2) n ξ * qBracket ξ := fun n => by
      have h := congrArg ((qh ^ 2) ^ (n : ℤ) * ·) (polyP_lat_rels hqh hqh0 n m).2.2
      rw [← mul_assoc ((qh ^ 2) ^ (n : ℤ)) ((qh ^ 2) ^ (-(n : ℤ))), ← zpow_add₀ hq0,
        add_neg_cancel, zpow_zero, one_mul] at h
      linear_combination -h
    have hb : ∀ n : ℕ, polyP (qh ^ 2) (n + 1) (qh ^ (2 * (m + 1) + 1)) -
        polyP (qh ^ 2) (n + 1) (qh ^ (2 * (m - 1) + 1)) =
        (qh ^ 2) ^ ((n + 1 : ℕ) : ℤ) * (1 - (qh ^ 2) ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) *
          polyP (qh ^ 2) n ξ * qBracket ξ := fun n => by
      have h := congrArg ((qh ^ 2) ^ ((n + 1 : ℕ) : ℤ) * ·) (polyP_lat_rels hqh hqh0 n m).2.1
      rw [← mul_assoc ((qh ^ 2) ^ ((n + 1 : ℕ) : ℤ)) ((qh ^ 2) ^ (-((n + 1 : ℕ) : ℤ))),
        ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul] at h
      linear_combination -h
    have halg : ∀ ua da ub db : ℂ,
        qBracket ξ * (ξ * ua * ub - ξ⁻¹ * da * db) =
        (ξ * ua - ξ⁻¹ * da) * (ξ * ub - ξ⁻¹ * db) - (ua - da) * (ub - db) := fun ua da ub db => by
      have hxi : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ hqh0)
      rw [qBracket_def]; linear_combination (ua * db + da * ub - ua * ub - da * db) * hxi
    have hprod : ξ * polyP (qh ^ 2) a (qh ^ (2 * (m + 1) + 1)) *
          polyP (qh ^ 2) b (qh ^ (2 * (m + 1) + 1)) -
        ξ⁻¹ * polyP (qh ^ 2) a (qh ^ (2 * (m - 1) + 1)) *
          polyP (qh ^ 2) b (qh ^ (2 * (m - 1) + 1)) =
        (qh ^ 2) ^ ((a : ℤ) + b) * qBracket ξ * (polyP (qh ^ 2) a ξ * polyP (qh ^ 2) b ξ -
          if a = 0 ∨ b = 0 then 0 else (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
            (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) *
            polyP (qh ^ 2) (a - 1) ξ * polyP (qh ^ 2) (b - 1) ξ) := by
      apply mul_left_cancel₀ hbr
      rw [halg, hd a, hd b, zpow_add₀ hq0]; split_ifs with hab
      · rcases hab with rfl | rfl <;> (simp only [polyP_zero, Nat.cast_zero, zpow_zero, one_mul,
          mul_one, sub_self, zero_mul, mul_zero, sub_zero]; ring)
      · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
        rw [hb a', hb b']; simp only [Nat.succ_sub_one]; ring
    dsimp only [qTerm]; simp only [add_zero, ← sub_eq_add_neg]
    split_ifs with hab
    · simp only [hab, ↓reduceIte, sub_zero] at hprod ⊢
      linear_combination (-1 : ℂ) ^ m * polyP (qh ^ 2) c ξ *
        (polyP (qh ^ 2) a (qh ^ (2 * (m + 1) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m + 1) + 1)) *
            hqeq1 -
          polyP (qh ^ 2) a (qh ^ (2 * (m - 1) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m - 1) + 1)) *
            hqeq2 + qh ^ (3 * m * (m + 1)) * hprod) -
        (qh ^ 2) ^ ((a : ℤ) + b) * (-1 : ℂ) ^ m * polyP (qh ^ 2) c ξ *
          polyP (qh ^ 2) a ξ * polyP (qh ^ 2) b ξ * qBracket_mul_zpow hqh0 3 m
    · simp only [hab, ↓reduceIte] at hprod ⊢
      linear_combination (-1 : ℂ) ^ m * polyP (qh ^ 2) c ξ *
        (polyP (qh ^ 2) a (qh ^ (2 * (m + 1) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m + 1) + 1)) *
            hqeq1 -
          polyP (qh ^ 2) a (qh ^ (2 * (m - 1) + 1)) * polyP (qh ^ 2) b (qh ^ (2 * (m - 1) + 1)) *
            hqeq2 + qh ^ (3 * m * (m + 1)) * hprod) -
        (qh ^ 2) ^ ((a : ℤ) + b) * (-1 : ℂ) ^ m * polyP (qh ^ 2) c ξ *
          (polyP (qh ^ 2) a ξ * polyP (qh ^ 2) b ξ -
            (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) * (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) *
              polyP (qh ^ 2) (a - 1) ξ * polyP (qh ^ 2) (b - 1) ξ) * qBracket_mul_zpow hqh0 3 m
  have hsum_rel : qh * qSum qh 3 c a b 2 0 1 1 - qh⁻¹ * qSum qh 3 c a b (-2) 0 (-1) (-1) =
      (qh ^ 2) ^ ((a : ℤ) + b) * (2 * T a b c) - if a = 0 ∨ b = 0 then 0 else
        (qh ^ 2) ^ ((a : ℤ) + b) * (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
          (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) * (2 * T (a - 1) (b - 1) c) := by
    have hT : ∀ a' b', 2 * T a' b' c =
        qh * qSum qh 3 c a' b' 2 0 0 0 - qh⁻¹ * qSum qh 3 c a' b' (-2) 0 0 0 := fun a' b' => by
      have := fockS_tsum_eq_qSum hqh hqh0 3 (by norm_num) c a' b'
      rw [← this]; congr 1; exact tsum_congr fun _ => by ring
    rw [qSum_sub hqh hqh0 3 (by norm_num), hT a b, hT (a - 1) (b - 1)]
    split_ifs with hab
    · rw [sub_zero, qSum_sub hqh hqh0 3 (by norm_num), ← tsum_mul_left]
      exact tsum_congr fun m => by simpa [hab] using hcomb m
    · rw [qSum_sub hqh hqh0 3 (by norm_num), qSum_sub hqh hqh0 3 (by norm_num),
        ← tsum_mul_left, ← tsum_mul_left,
        ← ((((summable_qTerm hqh hqh0 3 (by norm_num) c a b 2 0 0 0).mul_left qh).sub
          ((summable_qTerm hqh hqh0 3 (by norm_num) c a b (-2) 0 0 0).mul_left qh⁻¹)).mul_left
            _).tsum_sub
          ((((summable_qTerm hqh hqh0 3 (by norm_num) c (a - 1) (b - 1) 2 0 0 0).mul_left qh).sub
            ((summable_qTerm hqh hqh0 3 (by norm_num) c (a - 1) (b - 1) (-2) 0 0 0).mul_left
              qh⁻¹)).mul_left _)]
      exact tsum_congr fun m => by simpa [hab] using hcomb m
  rw [hS, hsum_rel] at hLHS
  have hTrec : T a b (c + 1) = (qh ^ 2) ^ (-(c : ℤ)) * qh⁻¹ *
      ((qh ^ 2) ^ ((a : ℤ) + b) * T a b c - if a = 0 ∨ b = 0 then 0 else
        (qh ^ 2) ^ ((a : ℤ) + b) * (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
          (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) * T (a - 1) (b - 1) c) :=
    mul_left_cancel₀ two_ne_zero (by rw [hLHS]; split_ifs <;> ring)
  simp only [fockBraceSeries_def]; change (normMF qh)⁻¹ * qh ^ (a ^ 2 + b ^ 2 + (c + 1) ^ 2) *
    T a b (c + 1) = _
  rw [hTrec]
  have hp1 : qh ^ (a ^ 2 + b ^ 2 + (c + 1) ^ 2) * ((qh ^ 2) ^ (-(c : ℤ)) * qh⁻¹ *
      (qh ^ 2) ^ ((a : ℤ) + b)) = (qh ^ 2) ^ (a + b) * qh ^ (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [← pow_mul qh 2 (a + b), ← zpow_natCast qh, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg_one,
      ← zpow_mul, ← zpow_natCast qh (a ^ 2 + b ^ 2 + c ^ 2), ← zpow_natCast qh (2 * (a + b))]
    simp only [← zpow_add₀ hqh0]; congr 1; push_cast; ring
  split_ifs with hab
  · linear_combination (normMF qh)⁻¹ * T a b c * hp1
  · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
    simp only [Nat.succ_sub_one]
    have hp2 : (qh ^ 2) ^ (a'.succ + b'.succ) * qh ^ (a'.succ ^ 2 + b'.succ ^ 2 + c ^ 2) *
        (1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ)))) *
        (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ)))) =
        (qh ^ 2)⁻¹ * (1 - (qh ^ 2) ^ (2 * a'.succ)) * (1 - (qh ^ 2) ^ (2 * b'.succ)) *
          qh ^ (a' ^ 2 + b' ^ 2 + c ^ 2) := by
      have ha : (qh ^ 2) ^ (2 * a'.succ) * (1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ)))) =
          -(1 - (qh ^ 2) ^ (2 * a'.succ)) := by
        rw [mul_sub, mul_one, ← zpow_natCast (qh ^ 2), ← zpow_add₀ hq0,
          show ((2 * a'.succ : ℕ) : ℤ) + -(2 * (a'.succ : ℤ)) = 0 by push_cast; ring,
          zpow_zero]; ring
      have hb : (qh ^ 2) ^ (2 * b'.succ) * (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ)))) =
          -(1 - (qh ^ 2) ^ (2 * b'.succ)) := by
        rw [mul_sub, mul_one, ← zpow_natCast (qh ^ 2), ← zpow_add₀ hq0,
          show ((2 * b'.succ : ℕ) : ℤ) + -(2 * (b'.succ : ℤ)) = 0 by push_cast; ring,
          zpow_zero]; ring
      have hqrem : (qh ^ 2) ^ (a'.succ + b'.succ) * qh ^ (a'.succ ^ 2 + b'.succ ^ 2 + c ^ 2) =
          (qh ^ 2)⁻¹ * qh ^ (a' ^ 2 + b' ^ 2 + c ^ 2) * (qh ^ 2) ^ (2 * a'.succ) *
            (qh ^ 2) ^ (2 * b'.succ) := by
        rw [← pow_mul qh 2 (a'.succ + b'.succ), ← pow_mul qh 2 (2 * a'.succ),
          ← pow_mul qh 2 (2 * b'.succ), ← zpow_neg_one, ← zpow_natCast qh 2, ← zpow_mul,
          ← zpow_natCast qh, ← zpow_natCast qh, ← zpow_natCast qh, ← zpow_natCast qh,
          ← zpow_natCast qh]
        simp only [← zpow_add₀ hqh0]; congr 1; push_cast; ring
      rw [hqrem]
      calc _ = (qh ^ 2)⁻¹ * qh ^ (a' ^ 2 + b' ^ 2 + c ^ 2) *
            ((qh ^ 2) ^ (2 * a'.succ) * (1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ))))) *
            ((qh ^ 2) ^ (2 * b'.succ) * (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ))))) := by ring
        _ = _ := by rw [ha, hb]; ring
    linear_combination (normMF qh)⁻¹ * T a'.succ b'.succ c * hp1 -
      (normMF qh)⁻¹ * T a' b' c *
        ((1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ)))) *
          (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ)))) * hp1 + hp2)

/-- Equality of the $\mathbb{V}$-lattice series (`abc-P`) and finite polynomial (`abc`) forms of
the 3-$j$ symbol $\{a, b, c\}$. -/
theorem fockBraceSeries_eq_fockBrace {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b c : ℕ) :
    fockBraceSeries qh a b c = fockBrace qh a b c := by
  have hsym_bc : ∀ x y z, fockBraceSeries qh x y z = fockBraceSeries qh x z y := fun x y z => by
    simp only [fockBraceSeries_def, show x ^ 2 + y ^ 2 + z ^ 2 = x ^ 2 + z ^ 2 + y ^ 2 by ring]
    congr 1; exact tsum_congr fun _ => by ring
  have hsym_ab : ∀ x y z, fockBraceSeries qh x y z = fockBraceSeries qh y x z := fun x y z => by
    simp only [fockBraceSeries_def, show x ^ 2 + y ^ 2 + z ^ 2 = y ^ 2 + x ^ 2 + z ^ 2 by ring]
    congr 1; exact tsum_congr fun _ => by ring
  have h00 : ∀ n, fockBraceSeries qh 0 0 n = 1 := fun n => by
    induction n with
    | zero => exact fockBraceSeries_zero_zero hqh hqh0
    | succ n ih => simp [fockBraceSeries_rec hqh hqh0 0 0 n, ih]
  have ha0 : ∀ x y, fockBraceSeries qh x y 0 = (qh ^ 2) ^ (x * y) := fun x y => by
    rw [hsym_bc x y 0]; induction y with
    | zero => rw [hsym_ab x 0 0, hsym_bc 0 x 0, h00 x]; simp
    | succ y ih =>
      rw [fockBraceSeries_rec hqh hqh0 x 0 y]; simp [ih, ← pow_add, mul_add, add_comm]
  induction c generalizing a b with
  | zero => rw [ha0, fockBrace_zero_right hqh]
  | succ c ih =>
    rw [fockBraceSeries_rec hqh hqh0, fockBrace_rec hqh hqh0, ih a b]
    split_ifs; · rfl
    · rw [ih (a - 1) (b - 1)]

/-- Ket co-product expansion in terms of $\{a, b, c\}$ (eq. `FF` / L1180). -/
theorem fockBrace_ket_series {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b c : ℕ) :
    (fockMF qh)⁻¹ * (∑' m : ℕ, fockChi qh a m * fockChi qh b m * fockChiBar qh m c * fockS qh m) =
      (-(qh ^ 2)) ^ c / (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b *
        fockSqrtPoch (qh ^ 2) c) * fockBrace qh a b c := by
  have hq := norm_sq_lt_one hqh
  rw [← fockBraceSeries_eq_fockBrace hqh hqh0, fockBraceSeries_def, ← tsum_mul_left,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [fockChiBar_eq_mul_fockChi, fockChi_def, fockChi_def, fockChi_def,
    show qh ^ (3 * (m : ℤ) * ((m : ℤ) + 1)) = qh ^ ((m : ℤ) * ((m : ℤ) + 1)) *
      qh ^ ((m : ℤ) * ((m : ℤ) + 1)) * qh ^ ((m : ℤ) * ((m : ℤ) + 1)) by
        rw [← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring,
    show qh ^ (a ^ 2 + b ^ 2 + c ^ 2) = qh ^ (a ^ 2) * qh ^ (b ^ 2) * qh ^ (c ^ 2) by
      rw [← pow_add, ← pow_add], show (-(qh ^ 2)) ^ c = (-1 : ℂ) ^ c * (qh ^ 2) ^ c by
      rw [← mul_pow, neg_one_mul]]
  field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b, fockSqrtPoch_ne_zero hq c]

/-- Bra co-product expansion in terms of $\{a, b, c\}$ (eq. `FF2` / L1234). -/
theorem fockBrace_bra_series {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (a b c : ℕ) :
    (fockMF qh)⁻¹ * (∑' m : ℕ, fockChi qh c m * fockS qh m * fockChiBar qh m a *
        fockChiBar qh m b) =
      (-(qh ^ 2)) ^ (a + b) / (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b *
        fockSqrtPoch (qh ^ 2) c) * fockBrace qh a b c := by
  have hq := norm_sq_lt_one hqh
  rw [← fockBraceSeries_eq_fockBrace hqh hqh0, fockBraceSeries_def, ← tsum_mul_left,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [fockChiBar_eq_mul_fockChi, fockChiBar_eq_mul_fockChi, fockChi_def, fockChi_def, fockChi_def,
    show qh ^ (3 * (m : ℤ) * ((m : ℤ) + 1)) = qh ^ ((m : ℤ) * ((m : ℤ) + 1)) *
      qh ^ ((m : ℤ) * ((m : ℤ) + 1)) * qh ^ ((m : ℤ) * ((m : ℤ) + 1)) by
        rw [← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring,
    show qh ^ (a ^ 2 + b ^ 2 + c ^ 2) = qh ^ (a ^ 2) * qh ^ (b ^ 2) * qh ^ (c ^ 2) by
      rw [← pow_add, ← pow_add], pow_add,
    show (-(qh ^ 2)) ^ a = (-1 : ℂ) ^ a * (qh ^ 2) ^ a by rw [← mul_pow, neg_one_mul],
    show (-(qh ^ 2)) ^ b = (-1 : ℂ) ^ b * (qh ^ 2) ^ b by rw [← mul_pow, neg_one_mul]]
  field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b, fockSqrtPoch_ne_zero hq c]


end Papers.arxiv_2508_12537
