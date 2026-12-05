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

public import Papers.arxiv_2508_12537.KashiwaraMiwa
import PaperLib.Analysis.QCalculus.VeryWellPoised
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Rational Kashiwara–Miwa Star-Triangle Relations (Section 5.5)

Formalization of the Star-Triangle relations (eq. 5.28) for the rational Kashiwara–Miwa model
at $\gamma = i$ and $\gamma = i q^{1/2}$ ($\gamma^2 = -q$) and unconditional non-vacuity
witnesses from Section 5.5 of Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

private lemma norm_sq_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma zpow_two_mul_eq (a : ℂ) (n : ℤ) : a ^ (2 * n) = (a ^ 2) ^ n := by
  rw [← zpow_natCast a 2, ← zpow_mul]; rfl

private lemma qPochhammerZ_neg_div_symm {x Q : ℂ} (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (n : ℤ) :
    qPochhammerZ x Q (-n) / qPochhammerZ (Q / x) Q (-n) =
      (Q / x ^ 2) ^ n * (qPochhammerZ x Q n / qPochhammerZ (Q / x) Q n) := by
  have hQx0 : Q / x ≠ 0 := div_ne_zero hQ0 hx0
  cases n with
  | ofNat m =>
    rw [show (Int.ofNat m : ℤ) = (m : ℤ) by rfl, qPochhammerZ_neg_natCast_div hQ0 hx0 hQx0 m,
      qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast,
      show Q / (Q / x) = x by field_simp [hQ0, hx0],
      show Q / x / x = Q / x ^ 2 by field_simp [hx0]]; ring
  | negSucc m =>
    set k : ℕ := m + 1
    rw [show Int.negSucc m = -(k : ℤ) by rfl, neg_neg, qPochhammerZ_neg_natCast_div hQ0 hx0 hQx0 k,
      qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_neg, zpow_natCast,
      show Q / (Q / x) = x by field_simp [hQ0, hx0],
      show Q / x / x = Q / x ^ 2 by field_simp [hx0]]
    field_simp [pow_ne_zero k (div_ne_zero hQ0 (pow_ne_zero 2 hx0))]

/-! ### Star-Triangle relation machinery: extended weight `kmVExt`, base cases, and recurrences -/

/-- Extended Kashiwara–Miwa weight $V^{\mathrm{ext}}_u(m, m')$ defined on all pairs of integers,
restricting on even indices to $V_u(m, m')$ up to a normalization factor. -/
noncomputable def kmVExt (qh γ u : ℂ) (m m' : ℤ) : ℂ :=
  let q := qh ^ 2
  qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m') *
    (qPochhammerInf (γ ^ 2 * q ^ (2 + m + m') / u) (q ^ 2) *
      qPochhammerInf (q ^ (2 - m - m') / (γ ^ 2 * u)) (q ^ 2) *
      qPochhammerInf (q ^ (2 + m - m') / u) (q ^ 2) *
      qPochhammerInf (q ^ (2 - m + m') / u) (q ^ 2))

/-- Definitional unfolding lemma for `kmVExt`. -/
lemma kmVExt_def (qh γ u : ℂ) (m m' : ℤ) :
    kmVExt qh γ u m m' =
      qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m') *
        (qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m') / u) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 - m - m') / (γ ^ 2 * u)) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 + m - m') / u) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 - m + m') / u) ((qh ^ 2) ^ 2)) := by rfl

/-- Symmetry of the extended Kashiwara–Miwa weight `kmVExt` in its two spin indices. -/
lemma kmVExt_symm (qh γ u : ℂ) (m m' : ℤ) : kmVExt qh γ u m m' = kmVExt qh γ u m' m := by
  dsimp only [kmVExt]
  rw [add_comm (m ^ 2), add_comm m m', show 2 + m' + m = 2 + m + m' by ring,
    show 2 - m' - m = 2 - m - m' by ring, show 2 + m' - m = 2 - m + m' by ring,
    show 2 - m' + m = 2 + m - m' by ring]; ring

private lemma kmVExt_neg_arg {qh γ u : ℂ} (hγ0 : γ ≠ 0) (m k : ℤ) :
    kmVExt qh γ u m (-k) = kmVExt qh γ⁻¹ u (-m) k := by
  dsimp only [kmVExt]
  rw [neg_sq, neg_sq, inv_zpow, ← zpow_neg, show -(-m + k) = m + -k by ring,
    show 2 + m + -k = 2 - (-m) - k by ring, show 2 - m - -k = 2 + (-m) + k by ring,
    show 2 + m - -k = 2 - (-m) + k by ring, show 2 - m + -k = 2 + (-m) - k by ring,
    show (qh ^ 2) ^ (2 - -m - k) / ((γ⁻¹) ^ 2 * u) = γ ^ 2 * (qh ^ 2) ^ (2 - -m - k) / u by
      rw [inv_pow]; field_simp [pow_ne_zero 2 hγ0],
    show (γ⁻¹) ^ 2 * (qh ^ 2) ^ (2 + -m + k) / u = (qh ^ 2) ^ (2 + -m + k) / (γ ^ 2 * u) by
      rw [inv_pow]; field_simp [pow_ne_zero 2 hγ0]]; ring

/-- Restriction of `kmVExt` to even indices recovers `kmV` up to the `(0, 0)` value. -/
lemma kmVExt_even {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1) (hγ0 : γ ≠ 0) (hu0 : u ≠ 0)
    (hN : thetaH (qh ^ 2) γ ≠ 0) (hx2 : qPochhammerInf (qh ^ 4 / u ^ 2) (qh ^ 4) ≠ 0)
    (h1 : qPochhammerInf (qh ^ 4 / u) (qh ^ 4) ≠ 0)
    (h2 : qPochhammerInf (qh ^ 4 * γ ^ 2 / u) (qh ^ 4) ≠ 0)
    (h3 : qPochhammerInf (qh ^ 4 / (γ ^ 2 * u)) (qh ^ 4) ≠ 0) (m m' : ℤ) :
    kmVExt qh γ u (2 * m) (2 * m') = kmVExt qh γ u 0 0 * kmV (qh ^ 2) γ u m m' := by
  have hr := kmV_eq_vGammaV_ratio (ε := (1 : ℂ)) hqh hqh0 hγ0 hu0 (by norm_num) hN hx2 h1 h2 h3 m m'
  dsimp only at hr
  set q := qh ^ 2
  have hq4 : q ^ 2 = qh ^ 4 := by dsimp only [q]; ring
  rw [← hq4] at hx2 h1 h2 h3
  have hfact : ∀ a b : ℤ,
      (-2 * thetaH q γ)⁻¹ * (-1 : ℂ) ^ (2 * a) * (1 : ℂ) ^ (2 * b) *
          qh ^ ((2 * a) ^ 2 + (2 * b) ^ 2) * γ ^ (2 * a + 2 * b) *
          (qPochhammerInf (u⁻¹ * γ ^ 2 * q ^ (2 + 2 * a + 2 * b)) (q ^ 2) *
            qPochhammerInf (u⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - 2 * a - 2 * b)) (q ^ 2) *
            qPochhammerInf (u⁻¹ * q ^ (2 + 2 * a - 2 * b)) (q ^ 2) *
            qPochhammerInf (u⁻¹ * q ^ (2 - 2 * a + 2 * b)) (q ^ 2) /
            qPochhammerInf (q ^ 2 / u ^ 2) (q ^ 2)) =
        ((-2 * thetaH q γ)⁻¹ / qPochhammerInf (q ^ 2 / u ^ 2) (q ^ 2)) *
          kmVExt qh γ u (2 * a) (2 * b) := fun a b => by
    have h1a : (-1 : ℂ) ^ (2 * a) = 1 := by rw [zpow_two_mul_eq]; simp
    have h1b : (1 : ℂ) ^ (2 * b) = 1 := one_zpow _
    dsimp only [kmVExt]
    rw [h1a, h1b,
      show u⁻¹ * γ ^ 2 * q ^ (2 + 2 * a + 2 * b) = γ ^ 2 * q ^ (2 + 2 * a + 2 * b) / u by
        rw [div_eq_mul_inv]; ring,
      show u⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - 2 * a - 2 * b) = q ^ (2 - 2 * a - 2 * b) / (γ ^ 2 * u) by
        rw [div_eq_mul_inv, mul_inv, inv_pow]; ring,
      show u⁻¹ * q ^ (2 + 2 * a - 2 * b) = q ^ (2 + 2 * a - 2 * b) / u by
        rw [div_eq_mul_inv]; ring,
      show u⁻¹ * q ^ (2 - 2 * a + 2 * b) = q ^ (2 - 2 * a + 2 * b) / u by
        rw [div_eq_mul_inv]; ring]; ring
  have hfact0 := hfact 0 0
  simp only [mul_zero] at hfact0
  have hC0 : (-2 * thetaH q γ)⁻¹ / qPochhammerInf (q ^ 2 / u ^ 2) (q ^ 2) ≠ 0 :=
    div_ne_zero (inv_ne_zero (mul_ne_zero (by norm_num) hN)) hx2
  have hV00 : kmVExt qh γ u 0 0 ≠ 0 := by
    dsimp only [kmVExt]
    rw [show (0 : ℤ) ^ 2 + 0 ^ 2 = 0 by norm_num, add_zero, zpow_zero, zpow_zero, one_mul,
      one_mul, add_zero, add_zero, sub_zero, sub_zero, zpow_two, ← sq, mul_comm (γ ^ 2) (q ^ 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h1) h1
  rw [hfact m m', hfact0, mul_div_mul_left _ _ hC0] at hr
  rw [hr, mul_div_cancel₀ _ hV00]

/-- Even-parity reflection symmetry of `kmVExt` at `γ = i`. -/
lemma kmVExt_reflect_I (qh u : ℂ) (m m' : ℤ) (hpar : (2 : ℤ) ∣ m + m') :
    kmVExt qh Complex.I u (-m) (-m') = kmVExt qh Complex.I u m m' := by
  dsimp only [kmVExt]; obtain ⟨k, hk⟩ := hpar
  have hI : Complex.I ^ (-m + -m') = Complex.I ^ (m + m') := by
    rw [show -m + -m' = -(2 * k) by omega, show m + m' = 2 * k by omega, zpow_neg,
      zpow_two_mul_eq, Complex.I_sq, ← inv_zpow, inv_neg, inv_one]
  rw [neg_sq, neg_sq, hI, Complex.I_sq, show 2 + -m + -m' = 2 - m - m' by ring,
    show 2 - -m - -m' = 2 + m + m' by ring, show 2 + -m - -m' = 2 - m + m' by ring,
    show 2 - -m + -m' = 2 + m - m' by ring]
  simp only [neg_mul, one_mul, div_neg, neg_div]; ring

/-- Shifted reflection antisymmetry of `kmVExt` at `γ = i q^{1/2}` (`γ ^ 2 = -q`). -/
lemma kmVExt_reflect_I_qh {qh u : ℂ} (hqh0 : qh ≠ 0) (m m' : ℤ) (hpar : (2 : ℤ) ∣ m + m') :
    kmVExt qh (Complex.I * qh) u (-1 - m) (-1 - m') = -kmVExt qh (Complex.I * qh) u m m' := by
  dsimp only [kmVExt]; obtain ⟨k, hk⟩ := hpar
  have hγ2 : (Complex.I * qh) ^ 2 = -(qh ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hpre : qh ^ ((-1 - m) ^ 2 + (-1 - m') ^ 2) * (Complex.I * qh) ^ (-1 - m + (-1 - m')) =
      -(qh ^ (m ^ 2 + m' ^ 2) * (Complex.I * qh) ^ (m + m')) := by
    rw [mul_zpow, mul_zpow, show -1 - m + (-1 - m') = -(2 * (k + 1)) by omega,
      show m + m' = 2 * k by omega, zpow_neg, zpow_two_mul_eq Complex.I (k + 1),
      zpow_two_mul_eq Complex.I k, Complex.I_sq, ← inv_zpow, inv_neg, inv_one,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      show qh ^ ((-1 - m) ^ 2 + (-1 - m') ^ 2) * ((-1 : ℂ) ^ k * -1 * qh ^ (-(2 * (k + 1)))) =
        -((-1 : ℂ) ^ k * (qh ^ ((-1 - m) ^ 2 + (-1 - m') ^ 2) * qh ^ (-(2 * (k + 1))))) by ring,
      ← zpow_add₀ hqh0, show qh ^ (m ^ 2 + m' ^ 2) * ((-1 : ℂ) ^ k * qh ^ (2 * k)) =
        (-1 : ℂ) ^ k * (qh ^ (m ^ 2 + m' ^ 2) * qh ^ (2 * k)) by ring, ← zpow_add₀ hqh0]
    congr 3; linear_combination 2 * hk
  have hp1 : (qh ^ 2) ^ (2 - m - m') = (qh ^ 2) ^ (2 + (-1 - m) + (-1 - m')) * (qh ^ 2) ^ 2 := by
    rw [← zpow_natCast (qh ^ 2) 2, ← zpow_add₀ hq0]; congr 1; ring
  have hp2 : (qh ^ 2) ^ (2 - (-1 - m) - (-1 - m')) = (qh ^ 2) ^ (2 + m + m') * (qh ^ 2) ^ 2 := by
    rw [← zpow_natCast (qh ^ 2) 2, ← zpow_add₀ hq0]; congr 1; ring
  rw [hpre, hγ2,
    show -(qh ^ 2) * (qh ^ 2) ^ (2 + (-1 - m) + (-1 - m')) / u =
      (qh ^ 2) ^ (2 - m - m') / (-(qh ^ 2) * u) by rw [hp1]; field_simp [hq0],
    show (qh ^ 2) ^ (2 - (-1 - m) - (-1 - m')) / (-(qh ^ 2) * u) =
      -(qh ^ 2) * (qh ^ 2) ^ (2 + m + m') / u by rw [hp2]; field_simp [hq0],
    show 2 + (-1 - m) - (-1 - m') = 2 - m + m' by ring,
    show 2 - (-1 - m) + (-1 - m') = 2 + m - m' by ring]; ring

private lemma kmVExt_neighbors {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1) (hγ0 : γ ≠ 0)
    (hu0 : u ≠ 0) (m k : ℤ) :
    let q := qh ^ 2; let xm := γ * q ^ m; let xk := γ * q ^ k
    let a1 := 1 - xm * xk * q / u; let a2 := 1 - q / (xm * xk * u)
    let b1 := 1 - xm * q / (xk * u); let b2 := 1 - xk * q / (xm * u)
    ∃ P : ℂ,
      kmVExt qh γ u (m + 1) k = xm * γ * a2 * b2 * P ∧
      kmVExt qh γ u (m - 1) k = (γ / xm) * a1 * b1 * P ∧
      kmVExt qh γ u m (k + 1) = xk * γ * a2 * b1 * P ∧
      kmVExt qh γ u m (k - 1) = (γ / xk) * a1 * b2 * P := by
  intro q xm xk a1 a2 b1 b2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' (norm_sq_lt_one' hqh)
  let P : ℂ := qh ^ (m ^ 2 + k ^ 2 + 1) * γ ^ (m + k - 1) *
    (qPochhammerInf (γ ^ 2 * q ^ (3 + m + k) / u) (q ^ 2) *
      qPochhammerInf (q ^ (3 - m - k) / (γ ^ 2 * u)) (q ^ 2) *
      qPochhammerInf (q ^ (3 + m - k) / u) (q ^ 2) *
      qPochhammerInf (q ^ (3 - m + k) / u) (q ^ 2))
  have hsh : ∀ (c : ℂ) (e : ℤ), qPochhammerInf (c * q ^ e / u) (q ^ 2) =
      (1 - c * q ^ e / u) * qPochhammerInf (c * q ^ (e + 2) / u) (q ^ 2) := fun c e => by
    rw [qPochhammerInf_eq_mul_shift hq2, div_mul_eq_mul_div, mul_assoc, ← zpow_natCast q 2,
      ← zpow_add₀ hq0]; rfl
  have hsh' : ∀ (c : ℂ) (e : ℤ), qPochhammerInf (q ^ e / (c * u)) (q ^ 2) =
      (1 - q ^ e / (c * u)) * qPochhammerInf (q ^ (e + 2) / (c * u)) (q ^ 2) := fun c e => by
    rw [qPochhammerInf_eq_mul_shift hq2, div_mul_eq_mul_div, ← zpow_natCast q 2, ← zpow_add₀ hq0]
    rfl
  have hqp : ∀ r s : ℤ, q ^ (1 + r + s) = q * q ^ r * q ^ s := fun r s => by
    rw [← zpow_one_add₀ hq0, ← zpow_add₀ hq0]
  have hqm : ∀ r s : ℤ, q ^ (1 - r - s) = q / (q ^ r * q ^ s) := fun r s => by
    rw [div_eq_mul_inv, mul_inv, ← zpow_neg, ← zpow_neg, ← mul_assoc, ← zpow_one_add₀ hq0,
      ← zpow_add₀ hq0]; congr 1
  have hqd : ∀ r s : ℤ, q ^ (1 + r - s) = q * q ^ r / q ^ s := fun r s => by
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_one_add₀ hq0, ← zpow_add₀ hq0]; congr 1
  have hfold : ∀ a b : ℤ, kmVExt qh γ u a b =
      qh ^ (a ^ 2 + b ^ 2) * γ ^ (a + b) *
        (qPochhammerInf (γ ^ 2 * q ^ (2 + a + b) / u) (q ^ 2) *
          qPochhammerInf (q ^ (2 - a - b) / (γ ^ 2 * u)) (q ^ 2) *
          qPochhammerInf (q ^ (2 + a - b) / u) (q ^ 2) *
          qPochhammerInf (q ^ (2 - a + b) / u) (q ^ 2)) := fun _ _ => rfl
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hfold]; dsimp only [P, a2, b2, xm, xk]
    rw [show 2 + (m + 1) + k = 3 + m + k by ring, show 2 - (m + 1) - k = 1 - m - k by ring,
      show 2 + (m + 1) - k = 3 + m - k by ring, show 2 - (m + 1) + k = 1 + k - m by ring,
      hsh' (γ ^ 2) (1 - m - k), show 1 - m - k + 2 = 3 - m - k by ring,
      show q ^ (1 + k - m) / u = 1 * q ^ (1 + k - m) / u by rw [one_mul],
      hsh 1 (1 + k - m), one_mul, one_mul, show 1 + k - m + 2 = 3 - m + k by ring,
      show (m + 1) ^ 2 + k ^ 2 = (m ^ 2 + k ^ 2 + 1) + 2 * m by ring,
      zpow_add₀ hqh0, zpow_two_mul_eq qh m, show m + 1 + k = (m + k - 1) + 2 by ring,
      zpow_add₀ hγ0, zpow_two, hqm m k, hqd k m]
    field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
  · rw [hfold]; dsimp only [P, a1, b1, xm, xk]
    rw [show 2 + (m - 1) + k = 1 + m + k by ring, show 2 - (m - 1) - k = 3 - m - k by ring,
      show 2 + (m - 1) - k = 1 + m - k by ring, show 2 - (m - 1) + k = 3 - m + k by ring,
      hsh (γ ^ 2) (1 + m + k), show 1 + m + k + 2 = 3 + m + k by ring,
      show q ^ (1 + m - k) / u = 1 * q ^ (1 + m - k) / u by rw [one_mul],
      hsh 1 (1 + m - k), one_mul, one_mul, show 1 + m - k + 2 = 3 + m - k by ring,
      show (m - 1) ^ 2 + k ^ 2 = (m ^ 2 + k ^ 2 + 1) + -(2 * m) by ring,
      zpow_add₀ hqh0, zpow_neg, zpow_two_mul_eq qh m, show m - 1 + k = m + k - 1 by ring,
      hqp m k, hqd m k]
    field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
  · rw [hfold]; dsimp only [P, a2, b1, xm, xk]
    rw [show 2 + m + (k + 1) = 3 + m + k by ring, show 2 - m - (k + 1) = 1 - m - k by ring,
      show 2 + m - (k + 1) = 1 + m - k by ring, show 2 - m + (k + 1) = 3 - m + k by ring,
      hsh' (γ ^ 2) (1 - m - k), show 1 - m - k + 2 = 3 - m - k by ring,
      show q ^ (1 + m - k) / u = 1 * q ^ (1 + m - k) / u by rw [one_mul],
      hsh 1 (1 + m - k), one_mul, one_mul, show 1 + m - k + 2 = 3 + m - k by ring,
      show m ^ 2 + (k + 1) ^ 2 = (m ^ 2 + k ^ 2 + 1) + 2 * k by ring,
      zpow_add₀ hqh0, zpow_two_mul_eq qh k, show m + (k + 1) = (m + k - 1) + 2 by ring,
      zpow_add₀ hγ0, zpow_two, hqm m k, hqd m k]
    field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
  · rw [hfold]; dsimp only [P, a1, b2, xm, xk]
    rw [show 2 + m + (k - 1) = 1 + m + k by ring, show 2 - m - (k - 1) = 3 - m - k by ring,
      show 2 + m - (k - 1) = 3 + m - k by ring, show 2 - m + (k - 1) = 1 + k - m by ring,
      hsh (γ ^ 2) (1 + m + k), show 1 + m + k + 2 = 3 + m + k by ring,
      show q ^ (1 + k - m) / u = 1 * q ^ (1 + k - m) / u by rw [one_mul],
      hsh 1 (1 + k - m), one_mul, one_mul, show 1 + k - m + 2 = 3 - m + k by ring,
      show m ^ 2 + (k - 1) ^ 2 = (m ^ 2 + k ^ 2 + 1) + -(2 * k) by ring,
      zpow_add₀ hqh0, zpow_neg, zpow_two_mul_eq qh k, show m + (k - 1) = m + k - 1 by ring,
      hqp m k, hqd k m]
    field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring

private lemma kmVExt_intertwine {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hu0 : u ≠ 0) (m k : ℤ) :
    let q := qh ^ 2; let xm := γ * q ^ m; let xk := γ * q ^ k
    qBracket xk * (kmVExt qh γ u (m + 1) k - kmVExt qh γ u (m - 1) k) =
        qBracket xm * (kmVExt qh γ u m (k + 1) - kmVExt qh γ u m (k - 1)) ∧
    qBracket xk * (xm * kmVExt qh γ u (m - 1) k - xm⁻¹ * kmVExt qh γ u (m + 1) k) =
        -(q / u) * qBracket xm *
          (xk * kmVExt qh γ u m (k + 1) - xk⁻¹ * kmVExt qh γ u m (k - 1)) ∧
    qBracket xk * (xm * kmVExt qh γ u (m + 1) k - xm⁻¹ * kmVExt qh γ u (m - 1) k) =
        -(u / q) * qBracket xm *
          (xk * kmVExt qh γ u m (k - 1) - xk⁻¹ * kmVExt qh γ u m (k + 1)) := by
  intro q xm xk
  obtain ⟨P, h1, h2, h3, h4⟩ := kmVExt_neighbors (u := u) hqh0 hqh hγ0 hu0 m k
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hxm0 : xm ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero _ hq0)
  have hxk0 : xk ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero _ hq0)
  rw [h1, h2, h3, h4, qBracket_def, qBracket_def]
  exact ⟨by field_simp [hxm0, hxk0, hu0]; ring,
    by field_simp [hxm0, hxk0, hu0]; ring, by field_simp [hxm0, hxk0, hu0, hq0]; ring⟩

private lemma kmVExt_pair_shift {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1) (hγ0 : γ ≠ 0)
    (hu0 : u ≠ 0) (b c : ℤ) :
    let q := qh ^ 2; let xb := γ * q ^ b; let xc := γ * q ^ c; let w := q / u
    (∃ B, kmVExt qh γ u b c = (xb * xc - q * w) * B ∧
      kmVExt qh γ u (b - 1) (c - 1) = (q - xb * xc * w) * B) ∧
    (∃ B, kmVExt qh γ u b c = (1 - q * xb * xc * w) * B ∧
      kmVExt qh γ u (b + 1) (c + 1) = (q * xb * xc - w) * B) ∧
    (∃ B, kmVExt qh γ u b c = (xb - q * xc * w) * B ∧
      kmVExt qh γ u (b - 1) (c + 1) = (q * xc - xb * w) * B) ∧
    (∃ B, kmVExt qh γ u b c = (xc - q * xb * w) * B ∧
      kmVExt qh γ u (b + 1) (c - 1) = (q * xb - xc * w) * B) := by
  intro q xb xc w
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hstep1 : ∀ m k : ℤ, ∃ B,
      kmVExt qh γ u m (k + 1) = (γ * q ^ m * (γ * q ^ k) - w) * B ∧
      kmVExt qh γ u (m - 1) k = (1 - γ * q ^ m * (γ * q ^ k) * w) * B := fun m k => by
    obtain ⟨P, _, h2, h3, _⟩ := kmVExt_neighbors (u := u) hqh0 hqh hγ0 hu0 m k
    refine ⟨γ / (γ * q ^ m) * (1 - γ * q ^ m * q / (γ * q ^ k * u)) * P, ?_, ?_⟩
    · rw [h3]; dsimp only [w]
      field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
    · rw [h2]; dsimp only [w]; field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
  have hstep2 : ∀ m k : ℤ, ∃ B,
      kmVExt qh γ u (m - 1) k = (γ * q ^ k - γ * q ^ m * w) * B ∧
      kmVExt qh γ u m (k - 1) = (γ * q ^ m - γ * q ^ k * w) * B := fun m k => by
    obtain ⟨P, _, h2, _, h4⟩ := kmVExt_neighbors (u := u) hqh0 hqh hγ0 hu0 m k
    refine ⟨γ / (γ * q ^ m * (γ * q ^ k)) * (1 - γ * q ^ m * (γ * q ^ k) * q / u) * P, ?_, ?_⟩
    · rw [h2]; dsimp only [w]
      field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
    · rw [h4]; dsimp only [w]
      field_simp [hγ0, hu0, zpow_ne_zero m hq0, zpow_ne_zero k hq0]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨B, h1, h2⟩ := hstep1 b (c - 1)
    rw [sub_add_cancel] at h1
    refine ⟨B / q, ?_, ?_⟩
    · rw [h1, zpow_sub_one₀ hq0]; dsimp only [xb, xc]; field_simp [hq0]
    · rw [h2, zpow_sub_one₀ hq0]; dsimp only [xb, xc]; field_simp [hq0]
  · obtain ⟨B, h1, h2⟩ := hstep1 (b + 1) c
    rw [add_sub_cancel_right] at h2
    refine ⟨B, ?_, ?_⟩
    · rw [h2, zpow_add_one₀ hq0]; dsimp only [xb, xc]; ring
    · rw [h1, zpow_add_one₀ hq0]; dsimp only [xb, xc]; ring
  · obtain ⟨B, h1, h2⟩ := hstep2 b (c + 1)
    rw [add_sub_cancel_right] at h2
    refine ⟨B, ?_, ?_⟩
    · rw [h2, zpow_add_one₀ hq0]; dsimp only [xb, xc]; ring
    · rw [h1, zpow_add_one₀ hq0]; dsimp only [xb, xc]; ring
  · obtain ⟨B, h1, h2⟩ := hstep2 (b + 1) c
    rw [add_sub_cancel_right] at h1
    refine ⟨B, ?_, ?_⟩
    · rw [h1, zpow_add_one₀ hq0]; dsimp only [xb, xc]; ring
    · rw [h2, zpow_add_one₀ hq0]; dsimp only [xb, xc]; ring

private lemma qPochhammer_sq_eq_mul_neg (u q : ℂ) (n : ℕ) :
    qPochhammer (u ^ 2) (q ^ 2) n = qPochhammer u q n * qPochhammer (-u) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, ih,
      show 1 - u ^ 2 * (q ^ 2) ^ n = (1 - u * q ^ n) * (1 - -u * q ^ n) by
        rw [← pow_mul, mul_comm 2 n, pow_mul]; ring]; ring

private lemma qPochhammer_split_sq (u r : ℂ) (n : ℕ) :
    qPochhammer u r (2 * n) = qPochhammer u (r ^ 2) n * qPochhammer (u * r) (r ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ, ih,
      qPochhammer_succ, qPochhammer_succ, show r ^ (2 * n) = (r ^ 2) ^ n by rw [pow_mul],
      show r ^ (2 * n + 1) = r * (r ^ 2) ^ n by rw [pow_succ', pow_mul]]; ring

private lemma qPochhammerInf_split_sq {r : ℂ} (hr : ‖r‖ < 1) (u : ℂ) :
    qPochhammerInf u r = qPochhammerInf u (r ^ 2) * qPochhammerInf (u * r) (r ^ 2) := by
  have h2N : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  exact tendsto_nhds_unique ((tendsto_qPochhammer hr u).comp h2N)
    (((tendsto_qPochhammer (norm_sq_lt_one' hr) u).mul
      (tendsto_qPochhammer (norm_sq_lt_one' hr) (u * r))).congr
      fun n => (qPochhammer_split_sq u r n).symm)

/-- Nonvanishing and modulus bounds for spectral parameters satisfying `x * y * z = q` in the unit
disk. -/
lemma km_st_bounds {q x y z : ℂ} (hq0 : q ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (hxyz : x * y * z = q) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ ‖q‖ < 1 ∧ ‖q‖ < ‖x‖ ∧ ‖q‖ < ‖y‖ ∧ ‖q‖ < ‖z‖ := by
  have hx0 : x ≠ 0 := fun h => hq0 (by rw [← hxyz, h, zero_mul, zero_mul])
  have hy0 : y ≠ 0 := fun h => hq0 (by rw [← hxyz, h, mul_zero, zero_mul])
  have hz0 : z ≠ 0 := fun h => hq0 (by rw [← hxyz, h, mul_zero])
  have hxy : ‖x‖ * ‖y‖ < 1 := (mul_le_of_le_one_right (norm_nonneg x) hy.le).trans_lt hx
  have hxz : ‖x‖ * ‖z‖ < 1 := (mul_le_of_le_one_right (norm_nonneg x) hz.le).trans_lt hx
  have hyz : ‖y‖ * ‖z‖ < 1 := (mul_le_of_le_one_right (norm_nonneg y) hz.le).trans_lt hy
  have hq : ‖q‖ < 1 := by
    rw [← hxyz, norm_mul,
      norm_mul]; exact (mul_le_of_le_one_right (by positivity) hz.le).trans_lt hxy
  refine ⟨hx0, hy0, hz0, hq, ?_, ?_, ?_⟩
  · rw [← hxyz, norm_mul, norm_mul]; nlinarith [norm_pos_iff.mpr hx0]
  · rw [← hxyz, norm_mul, norm_mul]; nlinarith [norm_pos_iff.mpr hy0]
  · rw [← hxyz, norm_mul, norm_mul]; nlinarith [norm_pos_iff.mpr hz0]

/-- Zero-spin base case `(a, b, c) = (0, 0, 0)` of the rational Kashiwara–Miwa Star-Triangle
relation at `γ = i`. -/
lemma km_star_triangle_zero_I {q x y z : ℂ} (hq0 : q ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hxyz : x * y * z = q) :
    (∑' d : ℤ, kmS q Complex.I d * kmV q Complex.I x 0 d * kmV q Complex.I y 0 d *
        kmV q Complex.I z 0 d) =
      kmKappaI q x * kmKappaI q y * kmKappaI q z / kmKappaI q 1 := by
  obtain ⟨hx0, hy0, hz0, hq, hqx_lo, hqy_lo, hqz_lo⟩ := km_st_bounds hq0 hx hy hz hxyz
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq4 : ‖q ^ 4‖ < 1 := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact norm_sq_lt_one' hq2
  have hqu : ∀ {u : ℂ}, u ≠ 0 → ‖q‖ < ‖u‖ → ‖q ^ 4 / u ^ 2‖ < 1 := fun {u} hu0 hql => by
    rw [norm_div, norm_pow, norm_pow, div_lt_one (pow_pos (norm_pos_iff.mpr hu0) 2)]
    have h1 : ‖q‖ ^ 2 < ‖u‖ ^ 2 := pow_lt_pow_left₀ hql (norm_nonneg q) two_ne_zero
    have h2 : ‖q‖ ^ 4 ≤ ‖q‖ ^ 2 := by
      rw [show ‖q‖ ^ 4 = ‖q‖ ^ 2 * ‖q‖ ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
    linarith
  have h65 := QCalculus.tsum_sixPhiFive_vwp (a := (1 : ℂ)) (b := x ^ 2) (c := y ^ 2) (d := z ^ 2)
    (q := q ^ 4) hq4 (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0) (pow_ne_zero 2 hz0)
    (by rw [mul_one, show q ^ 4 / (x ^ 2 * y ^ 2 * z ^ 2) = q ^ 2 by
          rw [← mul_pow, ← mul_pow, hxyz]; field_simp [hq0]]; exact hq2)
    (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hqu hx0 hqx_lo))
    (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hqu hy0 hqy_lo))
    (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hqu hz0 hqz_lo))
  let f : ℤ → ℂ := fun d => kmS q Complex.I d * kmV q Complex.I x 0 d *
    kmV q Complex.I y 0 d * kmV q Complex.I z 0 d
  have hfeven : ∀ d : ℤ, f (-d) = f d := fun d => by
    have hS : kmS q Complex.I (-d) = kmS q Complex.I d := by
      rw [kmS_eq_wellPoised hq0 Complex.I_ne_zero, kmS_eq_wellPoised hq0 Complex.I_ne_zero,
        Complex.I_sq, show 2 * -d = -(2 * d) by ring, zpow_neg, zpow_neg, inv_inv,
        show (q ^ 2) ^ (-(2 * d)) = ((q ^ (2 * d)) ^ 2)⁻¹ by
          rw [zpow_neg, ← zpow_two_mul_eq q (2 * d), show 2 * (2 * d) = 2 * d + 2 * d by ring,
            zpow_add₀ hq0, sq],
        show (q ^ 2) ^ (2 * d) = (q ^ (2 * d)) ^ 2 by
          rw [← zpow_two_mul_eq q (2 * d), show 2 * (2 * d) = 2 * d + 2 * d by ring,
            zpow_add₀ hq0, sq]]
      field_simp [zpow_ne_zero (2 * d) hq0]; ring
    have hV : ∀ u : ℂ, u ≠ 0 → kmV q Complex.I u 0 (-d) = kmV q Complex.I u 0 d := fun u hu0 => by
      rw [kmV_def, kmV_def, Complex.I_sq]; simp only [mul_zero, zpow_zero, one_mul, zero_sub,
        zero_add, neg_neg, neg_one_mul, mul_neg_one, neg_div]
      rw [qPochhammerZ_neg_div_symm (pow_ne_zero 2 hq0) hu0 d]
      have hinv := qPochhammerZ_neg_div_symm (pow_ne_zero 2 hq0) (neg_ne_zero.mpr hu0) (-d)
      rw [neg_neg, neg_sq, show q ^ 2 / (-u) = -(q ^ 2 / u) by ring] at hinv
      rw [hinv, zpow_neg]
      have hpow : (q ^ 2 / u ^ 2) ^ d * ((q ^ 2 / u ^ 2) ^ d)⁻¹ = 1 :=
        mul_inv_cancel₀ (zpow_ne_zero d (div_ne_zero (pow_ne_zero 2 hq0) (pow_ne_zero 2 hu0)))
      linear_combination -(qPochhammerZ u (q ^ 2) d / qPochhammerZ (q ^ 2 / u) (q ^ 2) d) *
        (qPochhammerZ (-u) (q ^ 2) (-d) / qPochhammerZ (-(q ^ 2 / u)) (q ^ 2) (-d)) * hpow
    dsimp only [f]; rw [hS, hV x hx0, hV y hy0, hV z hz0]
  have hVnat : ∀ (u : ℂ) (n : ℕ), u ≠ 0 → kmV q Complex.I u 0 (n : ℤ) =
      (q / u) ^ (2 * n) * (qPochhammer (u ^ 2) (q ^ 4) n / qPochhammer (q ^ 4 / u ^ 2) (q ^ 4) n)
        := fun u n hu0 => by
    rw [kmV_symm hq0 hu0 0 n, kmV_def, Complex.I_sq]
    simp only [sub_zero, add_zero, neg_one_mul, mul_neg_one, neg_div, qPochhammerZ_natCast]
    rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast,
      show q ^ 4 = (q ^ 2) ^ 2 by ring, show (q ^ 2) ^ 2 / u ^ 2 = (q ^ 2 / u) ^ 2 by ring,
      qPochhammer_sq_eq_mul_neg u (q ^ 2) n, qPochhammer_sq_eq_mul_neg (q ^ 2 / u) (q ^ 2) n]; ring
  have hterm : ∀ k : ℕ, (if k = 0 then f 0 else 2 * f (k : ℤ)) =
      veryWellPoisedFactor (1 : ℂ) (q ^ 4) k * qPochhammer (x ^ 2) (q ^ 4) k *
        qPochhammer (y ^ 2) (q ^ 4) k * qPochhammer (z ^ 2) (q ^ 4) k /
        (qPochhammer (q ^ 4) (q ^ 4) k * qPochhammer (1 * q ^ 4 / x ^ 2) (q ^ 4) k *
          qPochhammer (1 * q ^ 4 / y ^ 2) (q ^ 4) k * qPochhammer (1 * q ^ 4 / z ^ 2) (q ^ 4) k) *
        (q ^ 4 * 1 / (x ^ 2 * y ^ 2 * z ^ 2)) ^ k := fun k => by
    cases k with
    | zero =>
      dsimp only [f]
      simp [kmS_zero q (qBracket_ne_zero Complex.I_ne_zero (by rw [Complex.I_sq]; norm_num))]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul, mul_one]; dsimp only [f]
      rw [kmS_eq_wellPoised hq0 Complex.I_ne_zero, Complex.I_sq, hVnat x (m + 1) hx0,
        hVnat y (m + 1) hy0, hVnat z (m + 1) hz0, veryWellPoisedFactor_succ,
        qPochhammer_succ (q ^ 4) (q ^ 4) m, one_mul]
      have hqm_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq4 m
      have h1q : 1 - (q ^ 4) ^ (m + 1) ≠ 0 := sub_ne_zero.mpr fun h => lt_irrefl (1 : ℝ) <| by
        have hlt : ‖(q ^ 4) ^ (m + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq4 (Nat.succ_ne_zero m)
        rwa [← h, norm_one] at hlt
      have hfac : (1 - (q ^ 4) ^ (2 * (m + 1))) * qPochhammer (q ^ 4) (q ^ 4) m /
            (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ 4 * (q ^ 4) ^ m)) =
          1 + (q ^ 4) ^ (m + 1) := by
        rw [show q ^ 4 * (q ^ 4) ^ m = (q ^ 4) ^ (m + 1) by rw [pow_succ' (q ^ 4) m],
          show (q ^ 4) ^ (2 * (m + 1)) = ((q ^ 4) ^ (m + 1)) ^ 2 by rw [mul_comm, pow_mul]]
        field_simp [hqm_ne, h1q]; ring
      have hpow : q ^ (-(2 * ((m + 1 : ℕ) : ℤ))) * (q / x) ^ (2 * (m + 1)) *
          (q / y) ^ (2 * (m + 1)) * (q / z) ^ (2 * (m + 1)) =
          (q ^ 4 / (x ^ 2 * y ^ 2 * z ^ 2)) ^ (m + 1) := by
        rw [show -(2 * ((m + 1 : ℕ) : ℤ)) = -((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, mul_assoc ((q ^ _)⁻¹), mul_assoc ((q ^ _)⁻¹), ← mul_pow,
          ← mul_pow, show q / x * (q / y) * (q / z) =
            q ^ 2 by rw [← hxyz]; field_simp [hx0, hy0, hz0],
          show q ^ 4 / (x ^ 2 * y ^ 2 * z ^ 2) = q ^ 2 by
            rw [← mul_pow, ← mul_pow, hxyz]; field_simp [hq0],
          pow_mul q 2 (m + 1),
          show (q ^ 2) ^ (2 * (m + 1)) = (q ^ 2) ^ (m + 1) * (q ^ 2) ^ (m + 1) by
            rw [← pow_add]; congr 1; ring]
        field_simp [pow_ne_zero (m + 1) (pow_ne_zero 2 hq0)]
      have hS4 : (q ^ 2) ^ (2 * ((m + 1 : ℕ) : ℤ)) = (q ^ 4) ^ (m + 1) := by
        rw [show 2 * ((m + 1 : ℕ) : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
      rw [hS4, show (1 : ℂ) - -1 * (q ^ 4) ^ (m + 1) = 1 + (q ^ 4) ^ (m + 1) by ring,
        show (1 : ℂ) - -1 = 2 by ring, ← hpow, ← hfac]
      simp only [div_eq_mul_inv, mul_inv]; ring
  have hsum_nat : Summable fun k : ℕ => if k = 0 then f 0 else 2 * f (k : ℤ) := by
    have h65_sum : Summable fun k : ℕ =>
        veryWellPoisedFactor (1 : ℂ) (q ^ 4) k * qPochhammer (x ^ 2) (q ^ 4) k *
          qPochhammer (y ^ 2) (q ^ 4) k * qPochhammer (z ^ 2) (q ^ 4) k /
          (qPochhammer (q ^ 4) (q ^ 4) k * qPochhammer (1 * q ^ 4 / x ^ 2) (q ^ 4) k *
            qPochhammer (1 * q ^ 4 / y ^ 2) (q ^ 4) k *
            qPochhammer (1 * q ^ 4 / z ^ 2) (q ^ 4) k) *
          (q ^ 4 * 1 / (x ^ 2 * y ^ 2 * z ^ 2)) ^ k := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at h65
      have hlt : ∀ u : ℂ, ‖u‖ < 1 → ‖q ^ 2 * u ^ 2‖ < 1 := fun u hu => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu.le)).trans_lt hq2
      simp only [one_mul, mul_one,
        show q ^ 4 / (x ^ 2 * y ^ 2) = q ^ 2 * z ^ 2 by rw [← hxyz]; field_simp [hx0, hy0],
        show q ^ 4 / (x ^ 2 * z ^ 2) = q ^ 2 * y ^ 2 by rw [← hxyz]; field_simp [hx0, hz0],
        show q ^ 4 / (y ^ 2 * z ^ 2) = q ^ 2 * x ^ 2 by rw [← hxyz]; field_simp [hy0, hz0],
        show q ^ 4 / (x ^ 2 * y ^ 2 * z ^ 2) = q ^ 2 by rw [← hxyz]; field_simp [hx0, hy0, hz0]]
        at h65
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4)
        (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hlt z hz)))
        (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hlt y hy)))
        (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hlt x hx)))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hqu hx0 hqx_lo))
          (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hqu hy0 hqy_lo)))
          (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (hqu hz0 hqz_lo)))
          (qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq2)) h65.symm
    exact h65_sum.congr fun k => (hterm k).symm
  have hfnat : Summable fun n : ℕ => f (n : ℤ) :=
    (summable_nat_add_iff 1).mp <|
      ((hsum_nat.comp_injective Nat.succ_injective).mul_left (2 : ℂ)⁻¹).congr fun m => by
        simp [Nat.cast_add, Nat.cast_one]
  have hfneg : Summable fun m : ℕ => f (-((m : ℤ) + 1)) :=
    (hfnat.comp_injective Nat.succ_injective).congr fun m => by
      simpa [Nat.cast_add, Nat.cast_one] using (hfeven ((m : ℤ) + 1)).symm
  have htsum_eq : (∑' d : ℤ, f d) = ∑' k : ℕ, (if k = 0 then f 0 else 2 * f (k : ℤ)) := by
    rw [tsum_of_nat_of_neg_add_one hfnat hfneg,
      show (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f ((n : ℤ) + 1) from
        tsum_congr fun n => hfeven _,
      hfnat.tsum_eq_zero_add, hsum_nat.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one, tsum_mul_left]; ring
  change (∑' d : ℤ, f d) = _
  rw [htsum_eq, tsum_congr hterm, h65, kmKappaI_def, kmKappaI_def, kmKappaI_def, kmKappaI_def]
  simp only [one_mul, mul_one, one_pow, div_one, div_div_eq_mul_div,
    show q ^ 4 / (x ^ 2 * y ^ 2) = q ^ 2 * z ^ 2 by rw [← hxyz]; field_simp [hx0, hy0],
    show q ^ 4 / (x ^ 2 * z ^ 2) = q ^ 2 * y ^ 2 by rw [← hxyz]; field_simp [hx0, hz0],
    show q ^ 4 / (y ^ 2 * z ^ 2) = q ^ 2 * x ^ 2 by rw [← hxyz]; field_simp [hy0, hz0],
    show q ^ 4 / (x ^ 2 * y ^ 2 * z ^ 2) = q ^ 2 by rw [← hxyz]; field_simp [hx0, hy0, hz0]]
  ring

/-- Zero-spin base case `(a, b, c) = (0, 0, 0)` of the rational Kashiwara–Miwa Star-Triangle
relation at `γ ^ 2 = -q`. -/
lemma km_star_triangle_zero_I_qh {q γ x y z : ℂ} (hq0 : q ≠ 0) (hγ : γ ^ 2 = -q)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = q) :
    (∑' d : ℤ, kmS q γ d * kmV q γ x 0 d * kmV q γ y 0 d * kmV q γ z 0 d) =
      kmKappaIQh q x * kmKappaIQh q y * kmKappaIQh q z / kmKappaIQh q 1 := by
  obtain ⟨hx0, hy0, hz0, hq, hqx_lo, hqy_lo, hqz_lo⟩ := km_st_bounds hq0 hx hy hz hxyz
  have hγ0 : γ ≠ 0 := fun h => hq0 (by rw [h, zero_pow two_ne_zero] at hγ; linear_combination hγ)
  set r := -q
  have hr : ‖r‖ < 1 := by simpa [r] using hq
  have hr1 : r ≠ 1 := fun h => lt_irrefl (1 : ℝ) (by rwa [h, norm_one] at hr)
  have hqu : ∀ {u : ℂ}, u ≠ 0 → ‖q‖ < ‖u‖ → ‖q ^ 2 / u‖ < 1 := fun {u} hu0 hql => by
    rw [show q ^ 2 / u = q * (q / u) by ring, norm_mul, norm_div]
    exact (mul_le_of_le_one_right (norm_nonneg q)
      ((div_lt_one (norm_pos_iff.mpr hu0)).mpr hql).le).trans_lt hq
  have hrr_eq : r * r = q ^ 2 := by dsimp only [r]; ring
  have h65 := QCalculus.tsum_sixPhiFive (a := r) (b := x) (c := y) (d := z) (q := r) hr1 hr
    hx0 hy0 hz0
    (by rw [hrr_eq, show q ^ 2 / (x * y * z) = q by rw [hxyz]; field_simp [hq0]]; exact hq)
    (by rw [hrr_eq]; exact qPochhammerInf_ne_zero_of_norm_lt_one hr (hqu hx0 hqx_lo))
    (by rw [hrr_eq]; exact qPochhammerInf_ne_zero_of_norm_lt_one hr (hqu hy0 hqy_lo))
    (by rw [hrr_eq]; exact qPochhammerInf_ne_zero_of_norm_lt_one hr (hqu hz0 hqz_lo))
  let g : ℕ → ℂ := fun k => ((1 - r * r ^ (2 * k)) / (1 - r)) * qPochhammer r r k *
    qPochhammer x r k * qPochhammer y r k * qPochhammer z r k /
    (qPochhammer r r k * qPochhammer (r * r / x) r k * qPochhammer (r * r / y) r k *
      qPochhammer (r * r / z) r k) * (r * r / (x * y * z)) ^ k
  have hg_simp : ∀ k : ℕ, g k = ((1 - r * r ^ (2 * k)) / (1 - r)) *
      (qPochhammer x r k / qPochhammer (q ^ 2 / x) r k) *
      (qPochhammer y r k / qPochhammer (q ^ 2 / y) r k) *
      (qPochhammer z r k / qPochhammer (q ^ 2 / z) r k) * q ^ k := fun k => by
    dsimp only [g]; rw [hrr_eq, show q ^ 2 / (x * y * z) = q by rw [hxyz]; field_simp [hq0]]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hr k]
  have hV_nat : ∀ (u : ℂ) (m : ℕ), u ≠ 0 → kmV q γ u 0 (m : ℤ) =
      (q / u) ^ (2 * m) * (qPochhammer u r (2 * m) / qPochhammer (q ^ 2 / u) r (2 * m)) :=
    fun u m hu0 => by
      rw [kmV_symm hq0 hu0 0 m, kmV_def, hγ, qPochhammer_split_sq u r m,
        qPochhammer_split_sq (q ^ 2 / u) r m]
      simp only [sub_zero, add_zero, qPochhammerZ_natCast]
      rw [show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast,
        show r ^ 2 = q ^ 2 by dsimp only [r]; ring, show u * r = -q * u by dsimp only [r]; ring,
        show q ^ 2 / u * r = q ^ 2 * (-q) / u by dsimp only [r]; ring]; ring
  have hV_neg : ∀ (u : ℂ) (m : ℕ), u ≠ 0 → ‖q‖ < ‖u‖ → kmV q γ u 0 (-((m : ℤ) + 1)) =
      (q / u) ^ (2 * m + 1) *
        (qPochhammer u r (2 * m + 1) / qPochhammer (q ^ 2 / u) r (2 * m + 1)) :=
    fun u m hu0 hql => by
      set n : ℕ := m + 1
      rw [show -((m : ℤ) + 1) = -(n : ℤ) by dsimp only [n]; push_cast; ring, kmV_def, hγ]
      simp only [mul_zero, zpow_zero, one_mul, zero_sub, zero_add, neg_neg, qPochhammerZ_natCast]
      rw [qPochhammerZ_neg_natCast_div (pow_ne_zero 2 hq0) (mul_ne_zero (neg_ne_zero.mpr hq0) hu0)
          (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) (neg_ne_zero.mpr hq0)) hu0) n,
        show q ^ 2 / (q ^ 2 * -q / u) = -(u / q) by field_simp [hq0, hu0],
        show q ^ 2 / (-q * u) = -(q / u) by field_simp [hq0, hu0],
        show q ^ 2 * -q / u / (-q * u) = (q / u) ^ 2 by field_simp [hq0, hu0],
        qPochhammer_succ_left (-(u / q)) (q ^ 2) m, qPochhammer_succ_left (-(q / u)) (q ^ 2) m,
        show -(u / q) * q ^ 2 = u * r by dsimp only [r]; field_simp [hq0],
        show -(q / u) * q ^ 2 = q ^ 2 / u * r by dsimp only [r]; field_simp [hq0],
        qPochhammer_succ u r (2 * m), qPochhammer_succ (q ^ 2 / u) r (2 * m),
        qPochhammer_split_sq u r m, qPochhammer_split_sq (q ^ 2 / u) r m,
        show r ^ 2 = q ^ 2 by dsimp only [r]; ring,
        show r ^ (2 * m) = (q ^ 2) ^ m by dsimp only [r]; rw [pow_mul, neg_sq],
        qPochhammer_succ u (q ^ 2) m, qPochhammer_succ (q ^ 2 / u) (q ^ 2) m,
        show ((q / u) ^ 2) ^ n =
          (q / u) ^ 2 * (q / u) ^ (2 * m) by dsimp only [n]; rw [pow_succ', ← pow_mul],
        show (q / u) ^ (2 * m + 1) = (q / u) * (q / u) ^ (2 * m) by rw [pow_succ']]
      have h0 : 1 - -(q / u) ≠ 0 := fun h => by
        have : ‖q / u‖ = 1 := by
          rw [← norm_neg, show -(q / u) = 1 by linear_combination -h, norm_one]
        rw [norm_div, div_eq_iff (norm_pos_iff.mpr hu0).ne', one_mul] at this
        linarith
      have hrat : (1 - -(u / q)) / (1 - -(q / u)) * (q / u) ^ 2 = q / u := by
        rw [div_mul_eq_mul_div, div_eq_iff h0]; field_simp [hq0, hu0]; ring
      set P1 := qPochhammer u (q ^ 2) m
      set P2 := qPochhammer (u * r) (q ^ 2) m
      set Q1 := qPochhammer (q ^ 2 / u) (q ^ 2) m
      set Q2 := qPochhammer (q ^ 2 / u * r) (q ^ 2) m
      set F1 := 1 - u * (q ^ 2) ^ m
      set F2 := 1 - q ^ 2 / u * (q ^ 2) ^ m
      calc _ = ((1 - -(u / q)) / (1 - -(q / u)) * (q / u) ^ 2) * (q / u) ^ (2 * m) *
              (P1 * P2 * F1 / (Q1 * Q2 * F2)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = (q / u) * (q / u) ^ (2 * m) * (P1 * P2 * F1 / (Q1 * Q2 * F2)) := by rw [hrat]
        _ = _ := by simp only [div_eq_mul_inv, mul_inv]
  have hpowN : ∀ k : ℕ, (q ^ k)⁻¹ * (q / x) ^ k * (q / y) ^ k * (q / z) ^ k = q ^ k := fun k => by
    rw [mul_assoc ((q ^ k)⁻¹), mul_assoc ((q ^ k)⁻¹), ← mul_pow, ← mul_pow,
      show q / x * (q / y) * (q / z) = q ^ 2 by rw [← hxyz]; field_simp [hx0, hy0, hz0],
      show (q ^ 2) ^ k = q ^ k * q ^ k by rw [← pow_mul, ← pow_add]; congr 1; ring]
    field_simp [pow_ne_zero k hq0]
  have heven : ∀ m : ℕ, kmS q γ (m : ℤ) * kmV q γ x 0 (m : ℤ) * kmV q γ y 0 (m : ℤ) *
      kmV q γ z 0 (m : ℤ) = g (2 * m) := fun m => by
    rw [hg_simp (2 * m), kmS_eq_wellPoised hq0 hγ0 m, hγ, hV_nat x m hx0, hV_nat y m hy0,
      hV_nat z m hz0, show -(2 * (m : ℤ)) = -((2 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      show 1 - r * r ^ (2 * (2 * m)) = 1 - -q * (q ^ 2) ^ (2 * (m : ℤ)) by
        dsimp only [r]; rw [show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast,
          pow_mul (-q) 2, neg_sq], show 1 - r = 1 - -q by dsimp only [r]]
    linear_combination ((1 - -q * (q ^ 2) ^ (2 * (m : ℤ))) / (1 - -q)) *
      (qPochhammer x r (2 * m) / qPochhammer (q ^ 2 / x) r (2 * m)) *
      (qPochhammer y r (2 * m) / qPochhammer (q ^ 2 / y) r (2 * m)) *
      (qPochhammer z r (2 * m) / qPochhammer (q ^ 2 / z) r (2 * m)) * hpowN (2 * m)
  have hodd : ∀ m : ℕ, kmS q γ (-((m : ℤ) + 1)) * kmV q γ x 0 (-((m : ℤ) + 1)) *
      kmV q γ y 0 (-((m : ℤ) + 1)) * kmV q γ z 0 (-((m : ℤ) + 1)) = g (2 * m + 1) :=
    fun m => by
      rw [hg_simp (2 * m + 1), kmS_eq_wellPoised hq0 hγ0 (-((m : ℤ) + 1)), hγ,
        hV_neg x m hx0 hqx_lo, hV_neg y m hy0 hqy_lo, hV_neg z m hz0 hqz_lo]
      have hS : q ^ (-(2 * -((m : ℤ) + 1))) *
          ((1 - -q * (q ^ 2) ^ (2 * -((m : ℤ) + 1))) / (1 - -q)) =
          (q ^ (2 * m + 1))⁻¹ * ((1 - r * r ^ (2 * (2 * m + 1))) / (1 - r)) := by
        rw [show -(2 * -((m : ℤ) + 1)) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring,
          show 2 * -((m : ℤ) + 1) = -((2 * m + 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, zpow_neg, zpow_natCast,
          show r * r ^ (2 * (2 * m + 1)) = -q * q ^ (4 * m + 2) by
            dsimp only [r]; rw [pow_mul (-q) 2, neg_sq, ← pow_mul]; ring,
          show 1 - r = 1 - -q by dsimp only [r],
          show (q ^ 2) ^ (2 * m + 2) =
            q ^ (4 * m + 2) * q ^ 2 by rw [← pow_mul, ← pow_add]; congr 1; ring,
          show q ^ (2 * m + 2) = q ^ (2 * m + 1) * q by rw [pow_succ],
          show q ^ (4 * m + 2) = q ^ (2 * m + 1) * q ^ (2 * m + 1) by rw [← pow_add]; congr 1; ring]
        field_simp [pow_ne_zero (2 * m + 1) hq0, hq0]; ring
      rw [hS]
      linear_combination ((1 - r * r ^ (2 * (2 * m + 1))) / (1 - r)) *
        (qPochhammer x r (2 * m + 1) / qPochhammer (q ^ 2 / x) r (2 * m + 1)) *
        (qPochhammer y r (2 * m + 1) / qPochhammer (q ^ 2 / y) r (2 * m + 1)) *
        (qPochhammer z r (2 * m + 1) / qPochhammer (q ^ 2 / z) r (2 * m + 1)) * hpowN (2 * m + 1)
  have hg_sum : Summable g := by
    by_contra hns; change (∑' k : ℕ, g k) = _ at h65; rw [tsum_eq_zero_of_not_summable hns] at h65
    have hlt : ∀ u : ℂ, ‖u‖ < 1 → ‖q * u‖ < 1 := fun u hu => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg q) hu.le).trans_lt hq
    rw [hrr_eq, show q ^ 2 / (x * y) = q * z by rw [← hxyz]; field_simp [hx0, hy0],
      show q ^ 2 / (x * z) = q * y by rw [← hxyz]; field_simp [hx0, hz0],
      show q ^ 2 / (y * z) = q * x by rw [← hxyz]; field_simp [hy0, hz0],
      show q ^ 2 / (x * y * z) = q by rw [hxyz]; field_simp [hq0]] at h65
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hr (norm_sq_lt_one' hq))
      (qPochhammerInf_ne_zero_of_norm_lt_one hr (hlt z hz)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hr (hlt y hy)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hr (hlt x hx)))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qPochhammerInf_ne_zero_of_norm_lt_one hr (hqu hx0 hqx_lo))
        (qPochhammerInf_ne_zero_of_norm_lt_one hr (hqu hy0 hqy_lo)))
        (qPochhammerInf_ne_zero_of_norm_lt_one hr (hqu hz0 hqz_lo)))
        (qPochhammerInf_ne_zero_of_norm_lt_one hr hq)) h65.symm
  have hge : Summable fun m : ℕ => g (2 * m) := hg_sum.comp_injective fun _ _ h => by omega
  have hgo : Summable fun m : ℕ => g (2 * m + 1) := hg_sum.comp_injective fun _ _ h => by omega
  rw [tsum_of_nat_of_neg_add_one (hge.congr fun m => (heven m).symm)
    (hgo.congr fun m => (hodd m).symm), tsum_congr heven, tsum_congr hodd,
    tsum_even_add_odd hge hgo]
  change (∑' k : ℕ, g k) = _
  rw [h65, kmKappaIQh_def, kmKappaIQh_def, kmKappaIQh_def, kmKappaIQh_def, hrr_eq,
    show q ^ 2 / (x * y) = q * z by rw [← hxyz]; field_simp [hx0, hy0],
    show q ^ 2 / (x * z) = q * y by rw [← hxyz]; field_simp [hx0, hz0],
    show q ^ 2 / (y * z) = q * x by rw [← hxyz]; field_simp [hy0, hz0],
    show q ^ 2 / (x * y * z) = q by rw [hxyz]; field_simp [hq0],
    qPochhammerInf_split_sq hr (q ^ 2), qPochhammerInf_split_sq hr (q * z),
    qPochhammerInf_split_sq hr (q * y), qPochhammerInf_split_sq hr (q * x),
    qPochhammerInf_split_sq hr (q ^ 2 / x), qPochhammerInf_split_sq hr (q ^ 2 / y),
    qPochhammerInf_split_sq hr (q ^ 2 / z), qPochhammerInf_split_sq hr q]
  simp only [mul_one, div_one, show r ^ 2 = q ^ 2 by dsimp only [r]; ring,
    show q ^ 2 * r = -(q ^ 3) by dsimp only [r]; ring,
    show q * z * r = -(q ^ 2) * z by dsimp only [r]; ring,
    show q * y * r = -(q ^ 2) * y by dsimp only [r]; ring,
    show q * x * r = -(q ^ 2) * x by dsimp only [r]; ring,
    show q ^ 2 / x * r = -(q ^ 3) / x by dsimp only [r]; ring,
    show q ^ 2 / y * r = -(q ^ 3) / y by dsimp only [r]; ring,
    show q ^ 2 / z * r = -(q ^ 3) / z by dsimp only [r]; ring,
    show q * r = -(q ^ 2) by dsimp only [r]; ring]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-! ### Decay bounds, summability, and difference equations for `kmVExt` -/

private lemma kmVExt_step2_rel {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hu0 : u ≠ 0) (m k : ℤ) :
    let q := qh ^ 2
    kmVExt qh γ u m (k + 2) * (1 - γ ^ 2 * q ^ (2 + m + k) / u) * (1 - q ^ (2 - m + k) / u) =
      (q ^ 2 / u ^ 2) * (γ ^ 2 * u * q ^ (m + k) - 1) * (u * q ^ (k - m) - 1) *
        kmVExt qh γ u m k := by
  intro q
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' (norm_sq_lt_one' hqh)
  have hsh : ∀ (c : ℂ) (e : ℤ), qPochhammerInf (c * q ^ e / u) (q ^ 2) =
      (1 - c * q ^ e / u) * qPochhammerInf (c * q ^ (e + 2) / u) (q ^ 2) := fun c e => by
    rw [qPochhammerInf_eq_mul_shift hq2, div_mul_eq_mul_div, mul_assoc, ← zpow_natCast q 2,
      ← zpow_add₀ hq0]; rfl
  have hsh' : ∀ (c : ℂ) (e : ℤ), qPochhammerInf (q ^ e / (c * u)) (q ^ 2) =
      (1 - q ^ e / (c * u)) * qPochhammerInf (q ^ (e + 2) / (c * u)) (q ^ 2) := fun c e => by
    rw [qPochhammerInf_eq_mul_shift hq2, div_mul_eq_mul_div, ← zpow_natCast q 2, ← zpow_add₀ hq0]
    rfl
  have hfold : ∀ a b : ℤ, kmVExt qh γ u a b =
      qh ^ (a ^ 2 + b ^ 2) * γ ^ (a + b) *
        (qPochhammerInf (γ ^ 2 * q ^ (2 + a + b) / u) (q ^ 2) *
          qPochhammerInf (q ^ (2 - a - b) / (γ ^ 2 * u)) (q ^ 2) *
          qPochhammerInf (q ^ (2 + a - b) / u) (q ^ 2) *
          qPochhammerInf (q ^ (2 - a + b) / u) (q ^ 2)) := fun _ _ => rfl
  rw [hfold m (k + 2), hfold m k,
    show 2 + m + (k + 2) = (2 + m + k) + 2 by ring,
    show 2 - m - (k + 2) = -(m + k) by ring,
    show 2 + m - (k + 2) = m - k by ring,
    show 2 - m + (k + 2) = (2 - m + k) + 2 by ring,
    hsh (γ ^ 2) (2 + m + k), hsh' (γ ^ 2) (-(m + k)),
    show -(m + k) + 2 = 2 - m - k by ring,
    show q ^ (m - k) / u = 1 * q ^ (m - k) / u by rw [one_mul],
    hsh 1 (m - k), one_mul, one_mul, show m - k + 2 = 2 + m - k by ring,
    show q ^ (2 - m + k) / u = 1 * q ^ (2 - m + k) / u by rw [one_mul],
    hsh 1 (2 - m + k), one_mul, one_mul,
    show m ^ 2 + (k + 2) ^ 2 = (m ^ 2 + k ^ 2) + 2 * (2 * k + 2) by ring,
    zpow_add₀ hqh0, zpow_two_mul_eq qh (2 * k + 2),
    show m + (k + 2) = (m + k) + 2 by ring, zpow_add₀ hγ0, zpow_two,
    show q ^ (2 * k + 2) = q ^ 2 * q ^ (m + k) * q ^ (k - m) by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring,
    zpow_neg, show q ^ (m - k) = (q ^ (k - m))⁻¹ by rw [← zpow_neg]; congr 1; ring]
  field_simp [hγ0, hu0, zpow_ne_zero (m + k) hq0, zpow_ne_zero (k - m) hq0]

private lemma kmVExt_decay_pos {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hu0 : u ≠ 0) (m p : ℤ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ ≤ C * (ρ * ‖qh ^ 2 / u‖ ^ 2) ^ n := by
  set q := qh ^ 2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq : ‖q‖ < 1 := norm_sq_lt_one' hqh
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  set R : ℝ := ρ * ‖q / u‖ ^ 2
  have hRpos : 0 < R := mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr (div_ne_zero hq0 hu0)) 2)
  set ε : ℝ := min (1 / 2) ((ρ - 1) / (2 * (ρ + 1)))
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hεle : ε ≤ 1 / 2 := min_le_left _ _
  have hεrho : (1 + ε) ^ 2 ≤ ρ * (1 - ε) ^ 2 := by
    have h1 : ε * (2 * (ρ + 1)) ≤ ρ - 1 :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith [sq_nonneg ε]
  set M : ℝ := max (max ‖γ ^ 2 * q ^ (2 + m + p) / u‖ ‖q ^ (2 - m + p) / u‖)
    (max ‖γ ^ 2 * u * q ^ (m + p)‖ ‖u * q ^ (p - m)‖)
  have hlim : Filter.Tendsto (fun n : ℕ => M * ‖q ^ 2‖ ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2).const_mul M
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hεpos
  have hstep : ∀ n : ℕ, N ≤ n →
      ‖kmVExt qh γ u m (2 * ((n + 1 : ℕ) : ℤ) + p)‖ ≤
        R * ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ := fun n hn => by
    have hMn : M * ‖q ^ 2‖ ^ n ≤ ε := by
      have hdist := (hN n hn).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_trans (le_max_of_le_left
        (le_max_of_le_left (norm_nonneg _))) le_rfl) (pow_nonneg (norm_nonneg _) _))] at hdist
      exact hdist
    have hqp : ∀ e : ℤ, q ^ (e + 2 * (n : ℤ)) = q ^ e * (q ^ 2) ^ n := fun e => by
      rw [zpow_add₀ hq0, zpow_two_mul_eq, zpow_natCast]
    have hb1 : ‖γ ^ 2 * q ^ (2 + m + (2 * (n : ℤ) + p)) / u‖ ≤ ε := by
      rw [show 2 + m + (2 * (n : ℤ) + p) = (2 + m + p) + 2 * (n : ℤ) by ring, hqp,
        show γ ^ 2 * (q ^ (2 + m + p) * (q ^ 2) ^ n) / u =
          (γ ^ 2 * q ^ (2 + m + p) / u) * (q ^ 2) ^ n by ring, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
        (pow_nonneg (norm_nonneg _) _)).trans hMn
    have hb2 : ‖q ^ (2 - m + (2 * (n : ℤ) + p)) / u‖ ≤ ε := by
      rw [show 2 - m + (2 * (n : ℤ) + p) = (2 - m + p) + 2 * (n : ℤ) by ring, hqp,
        show q ^ (2 - m + p) * (q ^ 2) ^ n / u =
          (q ^ (2 - m + p) / u) * (q ^ 2) ^ n by ring, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
        (pow_nonneg (norm_nonneg _) _)).trans hMn
    have hb3 : ‖γ ^ 2 * u * q ^ (m + (2 * (n : ℤ) + p))‖ ≤ ε := by
      rw [show m + (2 * (n : ℤ) + p) = (m + p) + 2 * (n : ℤ) by ring, hqp,
        ← mul_assoc, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
        (pow_nonneg (norm_nonneg _) _)).trans hMn
    have hb4 : ‖u * q ^ (2 * (n : ℤ) + p - m)‖ ≤ ε := by
      rw [show 2 * (n : ℤ) + p - m = (p - m) + 2 * (n : ℤ) by ring, hqp,
        ← mul_assoc, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
        (pow_nonneg (norm_nonneg _) _)).trans hMn
    have hrel := congrArg norm (kmVExt_step2_rel hqh0 hqh hγ0 hu0 m (2 * (n : ℤ) + p))
    rw [show 2 * (n : ℤ) + p + 2 = 2 * ((n + 1 : ℕ) : ℤ) + p by push_cast; ring,
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      show ‖q ^ 2 / u ^ 2‖ = ‖q / u‖ ^ 2 by rw [← div_pow, norm_pow]] at hrel
    have hd1 : 1 - ε ≤ ‖1 - γ ^ 2 * q ^ (2 + m + (2 * (n : ℤ) + p)) / u‖ := by
      linarith [norm_sub_norm_le (1 : ℂ) (γ ^ 2 * q ^ (2 + m + (2 * (n : ℤ) + p)) / u),
        norm_one (α := ℂ)]
    have hd2 : 1 - ε ≤ ‖1 - q ^ (2 - m + (2 * (n : ℤ) + p)) / u‖ := by
      linarith [norm_sub_norm_le (1 : ℂ) (q ^ (2 - m + (2 * (n : ℤ) + p)) / u),
        norm_one (α := ℂ)]
    have hn1 : ‖γ ^ 2 * u * q ^ (m + (2 * (n : ℤ) + p)) - 1‖ ≤ 1 + ε := by
      linarith [norm_sub_le (γ ^ 2 * u * q ^ (m + (2 * (n : ℤ) + p))) (1 : ℂ),
        norm_one (α := ℂ)]
    have hn2 : ‖u * q ^ (2 * (n : ℤ) + p - m) - 1‖ ≤ 1 + ε := by
      linarith [norm_sub_le (u * q ^ (2 * (n : ℤ) + p - m)) (1 : ℂ), norm_one (α := ℂ)]
    have h1e : 0 < (1 - ε) ^ 2 := by nlinarith
    have hle1 : ‖kmVExt qh γ u m (2 * ((n + 1 : ℕ) : ℤ) + p)‖ * (1 - ε) ^ 2 ≤
        ‖q / u‖ ^ 2 * (1 + ε) ^ 2 * ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ := by
      calc ‖kmVExt qh γ u m (2 * ((n + 1 : ℕ) : ℤ) + p)‖ * (1 - ε) ^ 2
            = ‖kmVExt qh γ u m (2 * ((n + 1 : ℕ) : ℤ) + p)‖ * (1 - ε) * (1 - ε) := by ring
        _ ≤ ‖kmVExt qh γ u m (2 * ((n + 1 : ℕ) : ℤ) + p)‖ *
              ‖1 - γ ^ 2 * q ^ (2 + m + (2 * (n : ℤ) + p)) / u‖ *
              ‖1 - q ^ (2 - m + (2 * (n : ℤ) + p)) / u‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd1 (norm_nonneg _)) hd2 (by linarith)
              (by positivity)
        _ = ‖q / u‖ ^ 2 * ‖γ ^ 2 * u * q ^ (m + (2 * (n : ℤ) + p)) - 1‖ *
              ‖u * q ^ (2 * (n : ℤ) + p - m) - 1‖ * ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ := hrel
        _ ≤ ‖q / u‖ ^ 2 * (1 + ε) * (1 + ε) * ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hn1 (by positivity)) hn2 (norm_nonneg _)
                (by positivity)) (norm_nonneg _)
        _ = _ := by ring
    have hle2 : ‖q / u‖ ^ 2 * (1 + ε) ^ 2 * ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ ≤
        R * ‖kmVExt qh γ u m (2 * (n : ℤ) + p)‖ * (1 - ε) ^ 2 := by
      dsimp only [R]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεrho (sq_nonneg ‖q / u‖))
        (norm_nonneg (kmVExt qh γ u m (2 * (n : ℤ) + p)))
      linarith
    exact le_of_mul_le_mul_right (hle1.trans hle2) h1e
  let C : ℝ := ∑ j ∈ Finset.range (N + 1), ‖kmVExt qh γ u m (2 * (j : ℤ) + p)‖ / R ^ j
  refine ⟨C, Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hRpos.le j), ?_⟩
  intro n
  induction n with
  | zero =>
    have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    have hle := Finset.single_le_sum
      (fun (j : ℕ) _ => div_nonneg (norm_nonneg (kmVExt qh γ u m (2 * (j : ℤ) + p)))
        (pow_nonneg hRpos.le j)) h0
    simpa using hle
  | succ k ih =>
    by_cases hk : k + 1 ≤ N
    · have hmem : k + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (fun (j : ℕ) _ => div_nonneg (norm_nonneg (kmVExt qh γ u m (2 * (j : ℤ) + p)))
          (pow_nonneg hRpos.le j)) hmem
      exact (div_le_iff₀ (pow_pos hRpos _)).mp hle
    · calc ‖kmVExt qh γ u m (2 * ((k + 1 : ℕ) : ℤ) + p)‖
            ≤ R * ‖kmVExt qh γ u m (2 * (k : ℤ) + p)‖ := hstep k (by omega)
        _ ≤ R * (C * R ^ k) := mul_le_mul_of_nonneg_left ih hRpos.le
        _ = C * R ^ (k + 1) := by rw [pow_succ']; ring

private lemma kmSTR_summable_shift {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (a b c px py pz : ℤ) (r : ℂ) (hrlo : ‖qh ^ 2‖ ^ 2 ≤ ‖r‖) (hrhi : ‖r‖ ≤ (‖qh ^ 2‖ ^ 2)⁻¹) :
    Summable fun d : ℤ => r ^ d * kmVExt qh γ x a (2 * d + px) *
      kmVExt qh γ y b (2 * d + py) * kmVExt qh γ z c (2 * d + pz) := by
  set q := qh ^ 2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  obtain ⟨hx0, hy0, hz0, hq, _, _, _⟩ := km_st_bounds hq0 hx hy hz hxyz
  have hq2pos : 0 < ‖q‖ ^ 2 := pow_pos (norm_pos_iff.mpr hq0) 2
  have hq2lt : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  set δ : ℝ := min 1 ((1 - ‖q‖ ^ 2) / 14)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  set ρ : ℝ := 1 + δ
  have hρgt : 1 < ρ := by linarith
  have hρ3 : ρ ^ 3 * ‖q‖ ^ 2 < 1 := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ (1 - ‖q‖ ^ 2) / 14 := min_le_right _ _
    have hcube : ρ ^ 3 ≤ 1 + 7 * δ := by dsimp only [ρ]; nlinarith [sq_nonneg δ]
    nlinarith
  have hprod_norm : ‖q / x‖ ^ 2 * ‖q / y‖ ^ 2 * ‖q / z‖ ^ 2 = ‖q‖ ^ 4 := by
    have hnx : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx0).ne'
    have hny : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy0).ne'
    have hnz : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz0).ne'
    have hxyzN : ‖x‖ * ‖y‖ * ‖z‖ = ‖q‖ := by rw [← norm_mul, ← norm_mul, hxyz]
    have hxyzN2 : ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 = ‖q‖ ^ 2 := by
      linear_combination (‖x‖ * ‖y‖ * ‖z‖ + ‖q‖) * hxyzN
    rw [norm_div, norm_div, norm_div]
    field_simp [hnx, hny, hnz]
    linear_combination -hxyzN2
  have hpos_dir : ∀ (γ' : ℂ) (a' b' c' px' py' pz' : ℤ) (r' : ℂ),
      γ' ≠ 0 → ‖r'‖ ≤ (‖q‖ ^ 2)⁻¹ →
      Summable fun n : ℕ => r' ^ n * kmVExt qh γ' x a' (2 * (n : ℤ) + px') *
        kmVExt qh γ' y b' (2 * (n : ℤ) + py') * kmVExt qh γ' z c' (2 * (n : ℤ) + pz') := by
    intro γ' a' b' c' px' py' pz' r' hγ' hr'
    obtain ⟨Cx, hCx, hVx⟩ := kmVExt_decay_pos hqh0 hqh hγ' hx0 a' px' hρgt
    obtain ⟨Cy, hCy, hVy⟩ := kmVExt_decay_pos hqh0 hqh hγ' hy0 b' py' hρgt
    obtain ⟨Cz, hCz, hVz⟩ := kmVExt_decay_pos hqh0 hqh hγ' hz0 c' pz' hρgt
    have hdom : Summable fun n : ℕ => Cx * Cy * Cz * (ρ ^ 3 * ‖q‖ ^ 2) ^ n :=
      (summable_geometric_of_lt_one (by positivity) hρ3).mul_left _
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom).of_norm
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg r') hr' n)
      (hVx n) (norm_nonneg _) (by positivity)) (hVy n) (norm_nonneg _) (by positivity))
      (hVz n) (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    change (‖q‖ ^ 2)⁻¹ ^ n * (Cx * (ρ * ‖q / x‖ ^ 2) ^ n) * (Cy * (ρ * ‖q / y‖ ^ 2) ^ n) *
        (Cz * (ρ * ‖q / z‖ ^ 2) ^ n) = _
    have hbase : (‖q‖ ^ 2)⁻¹ * (ρ * ‖q / x‖ ^ 2 * (ρ * ‖q / y‖ ^ 2) * (ρ * ‖q / z‖ ^ 2)) =
        ρ ^ 3 * ‖q‖ ^ 2 := by
      have hq4 : ‖q‖ ^ 4 = ‖q‖ ^ 2 * ‖q‖ ^ 2 := by ring
      calc _ = (‖q‖ ^ 2)⁻¹ * (ρ ^ 3 * (‖q / x‖ ^ 2 * ‖q / y‖ ^ 2 * ‖q / z‖ ^ 2)) := by ring
        _ = (‖q‖ ^ 2)⁻¹ * (ρ ^ 3 * (‖q‖ ^ 2 * ‖q‖ ^ 2)) := by rw [hprod_norm, hq4]
        _ = _ := by field_simp [hq2pos.ne']
    calc (‖q‖ ^ 2)⁻¹ ^ n * (Cx * (ρ * ‖q / x‖ ^ 2) ^ n) * (Cy * (ρ * ‖q / y‖ ^ 2) ^ n) *
          (Cz * (ρ * ‖q / z‖ ^ 2) ^ n)
        = Cx * Cy * Cz * ((‖q‖ ^ 2)⁻¹ *
            (ρ * ‖q / x‖ ^ 2 * (ρ * ‖q / y‖ ^ 2) * (ρ * ‖q / z‖ ^ 2))) ^ n := by
          rw [mul_pow, mul_pow, mul_pow]; ring
      _ = _ := by rw [hbase]
  have hnat : Summable fun n : ℕ => r ^ (n : ℤ) * kmVExt qh γ x a (2 * (n : ℤ) + px) *
      kmVExt qh γ y b (2 * (n : ℤ) + py) * kmVExt qh γ z c (2 * (n : ℤ) + pz) :=
    (hpos_dir γ a b c px py pz r hγ0 hrhi).congr fun n => by simp [zpow_natCast]
  have hneg : Summable fun n : ℕ => r ^ (-((n : ℤ) + 1)) *
      kmVExt qh γ x a (2 * (-((n : ℤ) + 1)) + px) *
      kmVExt qh γ y b (2 * (-((n : ℤ) + 1)) + py) *
      kmVExt qh γ z c (2 * (-((n : ℤ) + 1)) + pz) := by
    have hr_inv : ‖r⁻¹‖ ≤ (‖q‖ ^ 2)⁻¹ := by
      rw [norm_inv]; exact (inv_le_inv₀ (lt_of_lt_of_le hq2pos hrlo) hq2pos).mpr hrlo
    have hbase := (hpos_dir γ⁻¹ (-a) (-b) (-c) (2 - px) (2 - py) (2 - pz) r⁻¹
      (inv_ne_zero hγ0) hr_inv).mul_left r⁻¹
    refine hbase.congr fun n => ?_
    rw [show 2 * (-((n : ℤ) + 1)) + px = -(2 * (n : ℤ) + (2 - px)) by ring,
      show 2 * (-((n : ℤ) + 1)) + py = -(2 * (n : ℤ) + (2 - py)) by ring,
      show 2 * (-((n : ℤ) + 1)) + pz = -(2 * (n : ℤ) + (2 - pz)) by ring,
      kmVExt_neg_arg hγ0, kmVExt_neg_arg hγ0, kmVExt_neg_arg hγ0,
      show r ^ (-((n : ℤ) + 1)) = r⁻¹ * (r⁻¹) ^ n by
        rw [zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          pow_succ', mul_inv, inv_pow]]; ring
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, (summable_nat_add_iff 1).mp ?_⟩
  exact hneg.congr fun n => by simp [Nat.cast_add]

/-- Parity-indexed extended Star-Triangle sum `L_p(a, b, c)` over indices `2d + p`. -/
noncomputable def kmSTRL (qh γ x y z : ℂ) (p a b c : ℤ) : ℂ :=
  let q := qh ^ 2
  ∑' d : ℤ, qBracket (γ * q ^ (2 * d + p)) *
    kmVExt qh γ x a (2 * d + p) * kmVExt qh γ y b (2 * d + p) * kmVExt qh γ z c (2 * d + p)

/-- Definitional unfolding lemma for `kmSTRL`. -/
lemma kmSTRL_def (qh γ x y z : ℂ) (p a b c : ℤ) :
    kmSTRL qh γ x y z p a b c =
      ∑' d : ℤ, qBracket (γ * (qh ^ 2) ^ (2 * d + p)) *
        kmVExt qh γ x a (2 * d + p) * kmVExt qh γ y b (2 * d + p) *
        kmVExt qh γ z c (2 * d + p) := by rfl

/-- Periodicity of `kmSTRL` in its parity shift `p` by `2`. -/
lemma kmSTRL_shift2 (qh γ x y z : ℂ) (p a b c : ℤ) :
    kmSTRL qh γ x y z (p + 2) a b c = kmSTRL qh γ x y z p a b c := by
  dsimp only [kmSTRL]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun d => ?_
  simp only [Equiv.coe_addRight, show 2 * (d + 1) + p = 2 * d + (p + 2) by ring]

/-- Symmetry of `kmSTRL` under swapping `(x, a)` and `(y, b)`. -/
lemma kmSTRL_swap_xy (qh γ x y z : ℂ) (p a b c : ℤ) :
    kmSTRL qh γ y x z p b a c = kmSTRL qh γ x y z p a b c := by
  dsimp only [kmSTRL]; refine tsum_congr fun d => ?_; ring

private lemma kmSTRL_summable {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (p a b c : ℤ) :
    Summable fun d : ℤ => qBracket (γ * (qh ^ 2) ^ (2 * d + p)) *
      kmVExt qh γ x a (2 * d + p) * kmVExt qh γ y b (2 * d + p) *
      kmVExt qh γ z c (2 * d + p) := by
  set q := qh ^ 2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq : ‖q‖ < 1 := norm_sq_lt_one' hqh
  have hq2le : ‖q‖ ^ 2 ≤ (‖q‖ ^ 2)⁻¹ :=
    le_trans (by nlinarith [norm_nonneg q])
      ((one_le_inv₀ (pow_pos (norm_pos_iff.mpr hq0) 2)).mpr (by nlinarith [norm_nonneg q]))
  have hnq2 : ‖q ^ 2‖ = ‖q‖ ^ 2 := norm_pow q 2
  have h1 := (kmSTR_summable_shift hqh0 hqh hγ0 hx hy hz hxyz a b c p p p (q ^ 2)
    (by change ‖q‖ ^ 2 ≤ ‖q ^ 2‖; rw [hnq2])
    (by change ‖q ^ 2‖ ≤ (‖q‖ ^ 2)⁻¹; rw [hnq2]; exact hq2le)).mul_left (γ * q ^ p)
  have h2 := (kmSTR_summable_shift hqh0 hqh hγ0 hx hy hz hxyz a b c p p p ((q ^ 2)⁻¹)
    (by change ‖q‖ ^ 2 ≤ ‖(q ^ 2)⁻¹‖; rw [norm_inv, hnq2]; exact hq2le)
    (by change ‖(q ^ 2)⁻¹‖ ≤ (‖q‖ ^ 2)⁻¹; rw [norm_inv, hnq2])).mul_left
    ((γ * q ^ p)⁻¹)
  refine (h1.sub h2).congr fun d => ?_
  rw [qBracket_def, zpow_add₀ hq0, zpow_two_mul_eq q d, mul_inv, mul_inv, inv_zpow]; ring

/-- Coupled pair of linear difference equations satisfied by the Star-Triangle LHS `kmSTRL`. -/
lemma kmSTR_lhs_diffeq {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (p a b c : ℤ) :
    let q := qh ^ 2; let ξ : ℤ → ℂ := fun k => γ * q ^ k
    let L := kmSTRL qh γ x y z
    qBracket (ξ b) * x * (((ξ a)⁻¹ - q * y * ξ c) * L p (a + 1) b (c + 1) -
        (ξ a - q * y * ξ c) * L p (a - 1) b (c + 1)) =
      -qBracket (ξ a) * q * ((ξ c - x * ξ b) * L (p + 1) a (b + 1) c -
        (ξ c - x * (ξ b)⁻¹) * L (p + 1) a (b - 1) c) ∧
    qBracket (ξ b) * ((1 - q * y * ξ c * ξ a) * L p (a + 1) b (c + 1) -
        (1 - q * y * ξ c * (ξ a)⁻¹) * L p (a - 1) b (c + 1)) =
      qBracket (ξ a) * y * ((x - ξ c * (ξ b)⁻¹) * L (p + 1) a (b + 1) c -
        (x - ξ c * ξ b) * L (p + 1) a (b - 1) c) := by
  intro q ξ L
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq : ‖q‖ < 1 := norm_sq_lt_one' hqh
  obtain ⟨hx0, hy0, hz0, _, _, _, _⟩ := km_st_bounds hq0 hx hy hz hxyz
  have hξ0 : ∀ k : ℤ, ξ k ≠ 0 := fun k => mul_ne_zero hγ0 (zpow_ne_zero k hq0)
  have hξ_step : ∀ k : ℤ, ξ (k + 1) = q * ξ k := fun k => by
    dsimp only [ξ]; rw [zpow_add_one₀ hq0]; ring
  have hξ_sub : ∀ k : ℤ, ξ (k - 1) = q⁻¹ * ξ k := fun k => by
    dsimp only [ξ]; rw [zpow_sub_one₀ hq0]; ring
  have hqz : q / z = x * y := by dsimp only [q]; rw [← hxyz]; field_simp [hx0, hy0, hz0]
  have hZ1 : ∀ k : ℤ, (ξ k - q * x * y * ξ c) * kmVExt qh γ z (c + 1) (k - 1) =
      (q * ξ c - x * y * ξ k) * kmVExt qh γ z c k := fun k => by
    obtain ⟨B, h1, h2⟩ := (kmVExt_pair_shift hqh0 hqh hγ0 hz0 k c).2.2.1
    rw [hqz] at h1 h2
    rw [kmVExt_symm qh γ z (c + 1) (k - 1), kmVExt_symm qh γ z c k, h1, h2]; ring
  have hZ2 : ∀ k : ℤ, (1 - q * x * y * ξ c * ξ k) * kmVExt qh γ z (c + 1) (k + 1) =
      (q * ξ c * ξ k - x * y) * kmVExt qh γ z c k := fun k => by
    obtain ⟨B, h1, h2⟩ := (kmVExt_pair_shift hqh0 hqh hγ0 hz0 k c).2.1
    rw [hqz] at h1 h2
    rw [kmVExt_symm qh γ z (c + 1) (k + 1), kmVExt_symm qh γ z c k, h1, h2]; ring
  have hZ1' : ∀ k : ℤ, (1 - q * x * y * ξ c * (ξ k)⁻¹) * kmVExt qh γ z (c + 1) (k - 1) =
      (q * ξ c * (ξ k)⁻¹ - x * y) * kmVExt qh γ z c k := fun k =>
    mul_left_cancel₀ (hξ0 k) (by
      have hi : ξ k * (ξ k)⁻¹ = 1 := mul_inv_cancel₀ (hξ0 k)
      linear_combination hZ1 k - q * ξ c * (x * y * kmVExt qh γ z (c + 1) (k - 1) +
        kmVExt qh γ z c k) * hi)
  have hZ2' : ∀ k : ℤ, ((ξ k)⁻¹ - q * x * y * ξ c) * kmVExt qh γ z (c + 1) (k + 1) =
      (q * ξ c - x * y * (ξ k)⁻¹) * kmVExt qh γ z c k := fun k =>
    mul_left_cancel₀ (hξ0 k) (by
      have hi : ξ k * (ξ k)⁻¹ = 1 := mul_inv_cancel₀ (hξ0 k)
      linear_combination hZ2 k + (kmVExt qh γ z (c + 1) (k + 1) +
        x * y * kmVExt qh γ z c k) * hi)
  have hq2le : ‖q‖ ^ 2 ≤ (‖q‖ ^ 2)⁻¹ :=
    le_trans (by nlinarith [norm_nonneg q])
      ((one_le_inv₀ (pow_pos (norm_pos_iff.mpr hq0) 2)).mpr (by nlinarith [norm_nonneg q]))
  have h1le : ‖q‖ ^ 2 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ (‖q‖ ^ 2)⁻¹ := by
    refine ⟨by rw [norm_one]; nlinarith [norm_nonneg q], ?_⟩
    rw [norm_one]
    exact (one_le_inv₀ (pow_pos (norm_pos_iff.mpr hq0) 2)).mpr (by nlinarith [norm_nonneg q])
  have hnq2 : ‖q ^ 2‖ = ‖q‖ ^ 2 := norm_pow q 2
  have hS : ∀ (px py : ℤ) (r : ℂ), ‖q‖ ^ 2 ≤ ‖r‖ → ‖r‖ ≤ (‖q‖ ^ 2)⁻¹ →
      Summable fun d : ℤ => r ^ d * kmVExt qh γ x a (2 * d + px) *
        kmVExt qh γ y b (2 * d + py) * kmVExt qh γ z (c + 1) (2 * d + py) :=
    fun px py r h1 h2 => kmSTR_summable_shift hqh0 hqh hγ0 hx hy hz hxyz a b (c + 1) px py py r
      h1 h2
  have hS_lin : ∀ (px py : ℤ) (A B : ℂ) (e : ℤ),
      Summable fun d : ℤ => (A * ξ (2 * d + e) + B) * kmVExt qh γ x a (2 * d + px) *
        kmVExt qh γ y b (2 * d + py) * kmVExt qh γ z (c + 1) (2 * d + py) := fun px py A B e => by
    have h1 := (hS px py (q ^ 2) (by rw [hnq2]) (by rw [hnq2]; exact hq2le)).mul_left
      (A * γ * q ^ e)
    have h2 := (hS px py 1 h1le.1 h1le.2).mul_left B
    refine (h1.add h2).congr fun d => ?_
    dsimp only [ξ]; rw [zpow_add₀ hq0, zpow_two_mul_eq q d, one_zpow]; ring
  have hS_inv : ∀ (px py : ℤ) (A B : ℂ) (e : ℤ),
      Summable fun d : ℤ => (A * (ξ (2 * d + e))⁻¹ + B) * kmVExt qh γ x a (2 * d + px) *
        kmVExt qh γ y b (2 * d + py) * kmVExt qh γ z (c + 1) (2 * d + py) := fun px py A B e => by
    have h1 := (hS px py ((q ^ 2)⁻¹) (by rw [norm_inv, hnq2]; exact hq2le)
      (by rw [norm_inv, hnq2])).mul_left (A * (γ * q ^ e)⁻¹)
    have h2 := (hS px py 1 h1le.1 h1le.2).mul_left B
    refine (h1.add h2).congr fun d => ?_
    dsimp only [ξ]; rw [zpow_add₀ hq0, zpow_two_mul_eq q d, mul_inv, mul_inv, inv_zpow, one_zpow]
    ring
  have hL1 := kmSTRL_summable hqh0 hqh hγ0 hx hy hz hxyz p (a + 1) b (c + 1)
  have hL2 := kmSTRL_summable hqh0 hqh hγ0 hx hy hz hxyz p (a - 1) b (c + 1)
  have hR1 := kmSTRL_summable hqh0 hqh hγ0 hx hy hz hxyz (p + 1) a (b + 1) c
  have hR2 := kmSTRL_summable hqh0 hqh hγ0 hx hy hz hxyz (p + 1) a (b - 1) c
  constructor
  · have hLHS : qBracket (ξ b) * x * (((ξ a)⁻¹ - q * y * ξ c) * L p (a + 1) b (c + 1) -
          (ξ a - q * y * ξ c) * L p (a - 1) b (c + 1)) =
        qBracket (ξ a) * qBracket (ξ b) * q *
          ((∑' d : ℤ, (1 * ξ (2 * d + p) + -(x * y * ξ c)) * kmVExt qh γ x a (2 * d + (p + 1)) *
              kmVExt qh γ y b (2 * d + p) * kmVExt qh γ z (c + 1) (2 * d + p)) -
           (∑' d : ℤ, (1 * (ξ (2 * d + p))⁻¹ + -(x * y * ξ c)) *
              kmVExt qh γ x a (2 * d + (p - 1)) * kmVExt qh γ y b (2 * d + p) *
              kmVExt qh γ z (c + 1) (2 * d + p))) := by
      rw [show qBracket (ξ b) * x * (((ξ a)⁻¹ - q * y * ξ c) * L p (a + 1) b (c + 1) -
            (ξ a - q * y * ξ c) * L p (a - 1) b (c + 1)) =
          (qBracket (ξ b) * x * ((ξ a)⁻¹ - q * y * ξ c)) * L p (a + 1) b (c + 1) -
          (qBracket (ξ b) * x * (ξ a - q * y * ξ c)) * L p (a - 1) b (c + 1) by ring]
      dsimp only [L, kmSTRL]
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hL1.mul_left _).tsum_sub (hL2.mul_left _),
        ← (hS_lin (p + 1) p 1 (-(x * y * ξ c)) p).tsum_sub
          (hS_inv (p - 1) p 1 (-(x * y * ξ c)) p), ← tsum_mul_left]
      refine tsum_congr fun d => ?_
      set k := 2 * d + p
      obtain ⟨hI0, hIm, _⟩ := kmVExt_intertwine (u := x) hqh0 hqh hγ0 hx0 a k
      have hx_comb : x * qBracket (ξ k) * (((ξ a)⁻¹ - q * y * ξ c) * kmVExt qh γ x (a + 1) k -
            (ξ a - q * y * ξ c) * kmVExt qh γ x (a - 1) k) =
          qBracket (ξ a) * q * ((ξ k - x * y * ξ c) * kmVExt qh γ x a (k + 1) -
            ((ξ k)⁻¹ - x * y * ξ c) * kmVExt qh γ x a (k - 1)) := by
        have hIm' : x * (qBracket (ξ k) * (ξ a * kmVExt qh γ x (a - 1) k -
            (ξ a)⁻¹ * kmVExt qh γ x (a + 1) k)) =
            -q * qBracket (ξ a) * (ξ k * kmVExt qh γ x a (k + 1) -
              (ξ k)⁻¹ * kmVExt qh γ x a (k - 1)) := by
          rw [hIm]; dsimp only [ξ, q]; field_simp [hx0]
        linear_combination -hIm' - q * x * y * ξ c * hI0
      rw [show 2 * d + (p + 1) = k + 1 by dsimp only [k]; ring,
        show 2 * d + (p - 1) = k - 1 by dsimp only [k]; ring]
      linear_combination qBracket (ξ b) * kmVExt qh γ y b k * kmVExt qh γ z (c + 1) k * hx_comb
    have hRHS : -qBracket (ξ a) * q * ((ξ c - x * ξ b) * L (p + 1) a (b + 1) c -
          (ξ c - x * (ξ b)⁻¹) * L (p + 1) a (b - 1) c) =
        qBracket (ξ a) * qBracket (ξ b) * ∑' d : ℤ,
          kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ z c (2 * d + (p + 1)) *
            ((q * ξ c - x * y * ξ (2 * d + (p + 1))) * kmVExt qh γ y b (2 * d + (p + 1) - 1) -
             (q * ξ c - x * y * (ξ (2 * d + (p + 1)))⁻¹) *
              kmVExt qh γ y b (2 * d + (p + 1) + 1)) := by
      rw [show -qBracket (ξ a) * q * ((ξ c - x * ξ b) * L (p + 1) a (b + 1) c -
            (ξ c - x * (ξ b)⁻¹) * L (p + 1) a (b - 1) c) =
          (-qBracket (ξ a) * q * (ξ c - x * ξ b)) * L (p + 1) a (b + 1) c -
          (-qBracket (ξ a) * q * (ξ c - x * (ξ b)⁻¹)) * L (p + 1) a (b - 1) c by ring]
      dsimp only [L, kmSTRL]
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hR1.mul_left _).tsum_sub (hR2.mul_left _),
        ← tsum_mul_left]
      refine tsum_congr fun d => ?_
      set k := 2 * d + (p + 1)
      obtain ⟨hI0, _, hIp⟩ := kmVExt_intertwine (u := y) hqh0 hqh hγ0 hy0 b k
      have hy_comb : -q * qBracket (ξ k) * ((ξ c - x * ξ b) * kmVExt qh γ y (b + 1) k -
            (ξ c - x * (ξ b)⁻¹) * kmVExt qh γ y (b - 1) k) =
          qBracket (ξ b) * ((q * ξ c - x * y * ξ k) * kmVExt qh γ y b (k - 1) -
            (q * ξ c - x * y * (ξ k)⁻¹) * kmVExt qh γ y b (k + 1)) := by
        have hIp' : q * (qBracket (ξ k) * (ξ b * kmVExt qh γ y (b + 1) k -
            (ξ b)⁻¹ * kmVExt qh γ y (b - 1) k)) =
            -y * qBracket (ξ b) * (ξ k * kmVExt qh γ y b (k - 1) -
              (ξ k)⁻¹ * kmVExt qh γ y b (k + 1)) := by
          rw [hIp]; dsimp only [ξ, q]; field_simp [hq0]
        linear_combination -q * ξ c * hI0 + x * hIp'
      linear_combination qBracket (ξ a) * kmVExt qh γ x a k * kmVExt qh γ z c k * hy_comb
    rw [hLHS, hRHS]
    have hshift2 : (∑' d : ℤ, (1 * (ξ (2 * d + p))⁻¹ + -(x * y * ξ c)) *
          kmVExt qh γ x a (2 * d + (p - 1)) * kmVExt qh γ y b (2 * d + p) *
          kmVExt qh γ z (c + 1) (2 * d + p)) =
        ∑' d : ℤ, (1 * (ξ (2 * d + (p + 1) + 1))⁻¹ + -(x * y * ξ c)) *
          kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ y b (2 * d + (p + 1) + 1) *
          kmVExt qh γ z (c + 1) (2 * d + (p + 1) + 1) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun d => ?_
      simp only [Equiv.coe_addRight, show 2 * (d + 1) + p = 2 * d + (p + 1) + 1 by ring,
        show 2 * (d + 1) + (p - 1) = 2 * d + (p + 1) by ring]
    have hsh2_sum : Summable fun d : ℤ => (1 * (ξ (2 * d + (p + 1) + 1))⁻¹ + -(x * y * ξ c)) *
        kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ y b (2 * d + (p + 1) + 1) *
        kmVExt qh γ z (c + 1) (2 * d + (p + 1) + 1) := by
      simpa only [add_assoc, show p + 1 + 1 = p + 2 by ring] using
        hS_inv (p + 1) (p + 2) 1 (-(x * y * ξ c)) (p + 2)
    rw [hshift2, ← (hS_lin (p + 1) p 1 (-(x * y * ξ c)) p).tsum_sub hsh2_sum,
      mul_assoc (qBracket (ξ a) * qBracket (ξ b)), ← tsum_mul_left]
    congr 1; refine tsum_congr fun d => ?_
    set k := 2 * d + (p + 1)
    rw [show 2 * d + p = k - 1 by dsimp only [k]; ring, hξ_sub k, hξ_step k, mul_inv]
    have hqqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
    linear_combination kmVExt qh γ x a k * kmVExt qh γ y b (k - 1) * hZ1 k -
      kmVExt qh γ x a k * kmVExt qh γ y b (k + 1) * hZ2' k +
      (ξ k * kmVExt qh γ x a k * kmVExt qh γ y b (k - 1) * kmVExt qh γ z (c + 1) (k - 1) -
        (ξ k)⁻¹ * kmVExt qh γ x a k * kmVExt qh γ y b (k + 1) *
          kmVExt qh γ z (c + 1) (k + 1)) * hqqi
  · have hLHS : qBracket (ξ b) * ((1 - q * y * ξ c * ξ a) * L p (a + 1) b (c + 1) -
          (1 - q * y * ξ c * (ξ a)⁻¹) * L p (a - 1) b (c + 1)) =
        qBracket (ξ a) * qBracket (ξ b) *
          ((∑' d : ℤ, (-(x * y * ξ c) * (ξ (2 * d + p))⁻¹ + 1) *
              kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ y b (2 * d + p) *
              kmVExt qh γ z (c + 1) (2 * d + p)) -
           (∑' d : ℤ, (-(x * y * ξ c) * ξ (2 * d + p) + 1) *
              kmVExt qh γ x a (2 * d + (p - 1)) * kmVExt qh γ y b (2 * d + p) *
              kmVExt qh γ z (c + 1) (2 * d + p))) := by
      rw [show qBracket (ξ b) * ((1 - q * y * ξ c * ξ a) * L p (a + 1) b (c + 1) -
            (1 - q * y * ξ c * (ξ a)⁻¹) * L p (a - 1) b (c + 1)) =
          (qBracket (ξ b) * (1 - q * y * ξ c * ξ a)) * L p (a + 1) b (c + 1) -
          (qBracket (ξ b) * (1 - q * y * ξ c * (ξ a)⁻¹)) * L p (a - 1) b (c + 1) by ring]
      dsimp only [L, kmSTRL]
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hL1.mul_left _).tsum_sub (hL2.mul_left _),
        ← (hS_inv (p + 1) p (-(x * y * ξ c)) 1 p).tsum_sub
          (hS_lin (p - 1) p (-(x * y * ξ c)) 1 p), ← tsum_mul_left]
      refine tsum_congr fun d => ?_
      set k := 2 * d + p
      obtain ⟨hI0, _, hIp⟩ := kmVExt_intertwine (u := x) hqh0 hqh hγ0 hx0 a k
      have hx_comb : qBracket (ξ k) * ((1 - q * y * ξ c * ξ a) * kmVExt qh γ x (a + 1) k -
            (1 - q * y * ξ c * (ξ a)⁻¹) * kmVExt qh γ x (a - 1) k) =
          qBracket (ξ a) * ((1 - x * y * ξ c * (ξ k)⁻¹) * kmVExt qh γ x a (k + 1) -
            (1 - x * y * ξ c * ξ k) * kmVExt qh γ x a (k - 1)) := by
        have hIp' : q * (qBracket (ξ k) * (ξ a * kmVExt qh γ x (a + 1) k -
            (ξ a)⁻¹ * kmVExt qh γ x (a - 1) k)) =
            -x * qBracket (ξ a) * (ξ k * kmVExt qh γ x a (k - 1) -
              (ξ k)⁻¹ * kmVExt qh γ x a (k + 1)) := by
          rw [hIp]; dsimp only [ξ, q]; field_simp [hq0]
        linear_combination hI0 - y * ξ c * hIp'
      rw [show 2 * d + (p + 1) = k + 1 by dsimp only [k]; ring,
        show 2 * d + (p - 1) = k - 1 by dsimp only [k]; ring]
      linear_combination qBracket (ξ b) * kmVExt qh γ y b k * kmVExt qh γ z (c + 1) k * hx_comb
    have hRHS : qBracket (ξ a) * y * ((x - ξ c * (ξ b)⁻¹) * L (p + 1) a (b + 1) c -
          (x - ξ c * ξ b) * L (p + 1) a (b - 1) c) =
        qBracket (ξ a) * qBracket (ξ b) * ∑' d : ℤ,
          kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ z c (2 * d + (p + 1)) *
            ((q * ξ c * (ξ (2 * d + (p + 1)))⁻¹ - x * y) *
              kmVExt qh γ y b (2 * d + (p + 1) - 1) -
             (q * ξ c * ξ (2 * d + (p + 1)) - x * y) *
              kmVExt qh γ y b (2 * d + (p + 1) + 1)) := by
      rw [show qBracket (ξ a) * y * ((x - ξ c * (ξ b)⁻¹) * L (p + 1) a (b + 1) c -
            (x - ξ c * ξ b) * L (p + 1) a (b - 1) c) =
          (qBracket (ξ a) * y * (x - ξ c * (ξ b)⁻¹)) * L (p + 1) a (b + 1) c -
          (qBracket (ξ a) * y * (x - ξ c * ξ b)) * L (p + 1) a (b - 1) c by ring]
      dsimp only [L, kmSTRL]
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hR1.mul_left _).tsum_sub (hR2.mul_left _),
        ← tsum_mul_left]
      refine tsum_congr fun d => ?_
      set k := 2 * d + (p + 1)
      obtain ⟨hI0, hIm, _⟩ := kmVExt_intertwine (u := y) hqh0 hqh hγ0 hy0 b k
      have hy_comb : y * qBracket (ξ k) * ((x - ξ c * (ξ b)⁻¹) * kmVExt qh γ y (b + 1) k -
            (x - ξ c * ξ b) * kmVExt qh γ y (b - 1) k) =
          qBracket (ξ b) * ((q * ξ c * (ξ k)⁻¹ - x * y) * kmVExt qh γ y b (k - 1) -
            (q * ξ c * ξ k - x * y) * kmVExt qh γ y b (k + 1)) := by
        have hIm' : y * (qBracket (ξ k) * (ξ b * kmVExt qh γ y (b - 1) k -
            (ξ b)⁻¹ * kmVExt qh γ y (b + 1) k)) =
            -q * qBracket (ξ b) * (ξ k * kmVExt qh γ y b (k + 1) -
              (ξ k)⁻¹ * kmVExt qh γ y b (k - 1)) := by
          rw [hIm]; dsimp only [ξ, q]; field_simp [hy0]
        linear_combination x * y * hI0 + ξ c * hIm'
      linear_combination qBracket (ξ a) * kmVExt qh γ x a k * kmVExt qh γ z c k * hy_comb
    rw [hLHS, hRHS]
    have hshift2 : (∑' d : ℤ, (-(x * y * ξ c) * ξ (2 * d + p) + 1) *
          kmVExt qh γ x a (2 * d + (p - 1)) * kmVExt qh γ y b (2 * d + p) *
          kmVExt qh γ z (c + 1) (2 * d + p)) =
        ∑' d : ℤ, (-(x * y * ξ c) * ξ (2 * d + (p + 1) + 1) + 1) *
          kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ y b (2 * d + (p + 1) + 1) *
          kmVExt qh γ z (c + 1) (2 * d + (p + 1) + 1) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun d => ?_
      simp only [Equiv.coe_addRight, show 2 * (d + 1) + p = 2 * d + (p + 1) + 1 by ring,
        show 2 * (d + 1) + (p - 1) = 2 * d + (p + 1) by ring]
    have hsh2_sum : Summable fun d : ℤ => (-(x * y * ξ c) * ξ (2 * d + (p + 1) + 1) + 1) *
        kmVExt qh γ x a (2 * d + (p + 1)) * kmVExt qh γ y b (2 * d + (p + 1) + 1) *
        kmVExt qh γ z (c + 1) (2 * d + (p + 1) + 1) := by
      simpa only [add_assoc, show p + 1 + 1 = p + 2 by ring] using
        hS_lin (p + 1) (p + 2) (-(x * y * ξ c)) 1 (p + 2)
    rw [hshift2, ← (hS_inv (p + 1) p (-(x * y * ξ c)) 1 p).tsum_sub hsh2_sum]
    congr 1; refine tsum_congr fun d => ?_
    set k := 2 * d + (p + 1)
    rw [show 2 * d + p = k - 1 by dsimp only [k]; ring, hξ_sub k, hξ_step k, mul_inv, inv_inv]
    linear_combination kmVExt qh γ x a k * kmVExt qh γ y b (k - 1) * hZ1' k -
      kmVExt qh γ x a k * kmVExt qh γ y b (k + 1) * hZ2 k

/-- Coupled pair of linear difference equations satisfied by the Star-Triangle RHS product. -/
lemma kmSTR_rhs_diffeq {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (C : ℂ) (a b c : ℤ) :
    let q := qh ^ 2; let ξ : ℤ → ℂ := fun k => γ * q ^ k
    let R : ℤ → ℤ → ℤ → ℂ := fun i j l =>
      C * kmVExt qh γ (q / x) j l * kmVExt qh γ (q / y) i l * kmVExt qh γ (q / z) i j
    qBracket (ξ b) * x * (((ξ a)⁻¹ - q * y * ξ c) * R (a + 1) b (c + 1) -
        (ξ a - q * y * ξ c) * R (a - 1) b (c + 1)) =
      -qBracket (ξ a) * q * ((ξ c - x * ξ b) * R a (b + 1) c -
        (ξ c - x * (ξ b)⁻¹) * R a (b - 1) c) ∧
    qBracket (ξ b) * ((1 - q * y * ξ c * ξ a) * R (a + 1) b (c + 1) -
        (1 - q * y * ξ c * (ξ a)⁻¹) * R (a - 1) b (c + 1)) =
      qBracket (ξ a) * y * ((x - ξ c * (ξ b)⁻¹) * R a (b + 1) c -
        (x - ξ c * ξ b) * R a (b - 1) c) := by
  intro q ξ R
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  obtain ⟨hx0, hy0, hz0, _, _, _, _⟩ := km_st_bounds hq0 hx hy hz hxyz
  have hqx0 : q / x ≠ 0 := div_ne_zero hq0 hx0
  have hqy0 : q / y ≠ 0 := div_ne_zero hq0 hy0
  have hqz0 : q / z ≠ 0 := div_ne_zero hq0 hz0
  have hξ0 : ∀ k : ℤ, ξ k ≠ 0 := fun k => mul_ne_zero hγ0 (zpow_ne_zero k hq0)
  have hξ_step : ∀ k : ℤ, ξ (k + 1) = q * ξ k := fun k => by
    dsimp only [ξ]; rw [zpow_add_one₀ hq0]; ring
  have hξ_sub : ∀ k : ℤ, ξ (k - 1) = q⁻¹ * ξ k := fun k => by
    dsimp only [ξ]; rw [zpow_sub_one₀ hq0]; ring
  have hwy : q / (q / y) = y := by field_simp [hq0, hy0]
  have hwx : q / (q / x) = x := by field_simp [hq0, hx0]
  have hqz : q / z = x * y := by dsimp only [q]; rw [← hxyz]; field_simp [hx0, hy0, hz0]
  have hY1 : (ξ a - q * y * ξ c) * kmVExt qh γ (q / y) (a - 1) (c + 1) =
      (q * ξ c - y * ξ a) * kmVExt qh γ (q / y) a c := by
    obtain ⟨B, h1, h2⟩ := (kmVExt_pair_shift hqh0 hqh hγ0 hqy0 a c).2.2.1
    rw [hwy] at h1 h2; rw [h1, h2]; ring
  have hY2 : (1 - q * y * ξ c * ξ a) * kmVExt qh γ (q / y) (a + 1) (c + 1) =
      (q * ξ c * ξ a - y) * kmVExt qh γ (q / y) a c := by
    obtain ⟨B, h1, h2⟩ := (kmVExt_pair_shift hqh0 hqh hγ0 hqy0 a c).2.1
    rw [hwy] at h1 h2; rw [h1, h2]; ring
  have hY1' : (1 - q * y * ξ c * (ξ a)⁻¹) * kmVExt qh γ (q / y) (a - 1) (c + 1) =
      (q * ξ c * (ξ a)⁻¹ - y) * kmVExt qh γ (q / y) a c :=
    mul_left_cancel₀ (hξ0 a) (by
      have hi : ξ a * (ξ a)⁻¹ = 1 := mul_inv_cancel₀ (hξ0 a)
      linear_combination hY1 - q * ξ c * (y * kmVExt qh γ (q / y) (a - 1) (c + 1) +
        kmVExt qh γ (q / y) a c) * hi)
  have hY2' : ((ξ a)⁻¹ - q * y * ξ c) * kmVExt qh γ (q / y) (a + 1) (c + 1) =
      (q * ξ c - y * (ξ a)⁻¹) * kmVExt qh γ (q / y) a c :=
    mul_left_cancel₀ (hξ0 a) (by
      have hi : ξ a * (ξ a)⁻¹ = 1 := mul_inv_cancel₀ (hξ0 a)
      linear_combination hY2 + (kmVExt qh γ (q / y) (a + 1) (c + 1) +
        y * kmVExt qh γ (q / y) a c) * hi)
  have hX1 : (x * ξ c - ξ b) * kmVExt qh γ (q / x) b (c + 1) =
      -(ξ c - x * ξ b) * kmVExt qh γ (q / x) (b + 1) c := by
    obtain ⟨B, h1, h2⟩ := (kmVExt_pair_shift hqh0 hqh hγ0 hqx0 (b + 1) c).2.2.1
    rw [hwx, show γ * (qh ^ 2) ^ (b + 1) = q * ξ b from hξ_step b] at h1 h2
    rw [add_sub_cancel_right] at h2
    exact mul_left_cancel₀ hq0 (by rw [h1, h2]; dsimp only [ξ, q]; ring)
  have hX2 : (x * ξ c * ξ b - 1) * kmVExt qh γ (q / x) b (c + 1) =
      (x - ξ c * ξ b) * kmVExt qh γ (q / x) (b - 1) c := by
    obtain ⟨B, h1, h2⟩ := (kmVExt_pair_shift hqh0 hqh hγ0 hqx0 (b - 1) c).2.1
    rw [hwx, show γ * (qh ^ 2) ^ (b - 1) = q⁻¹ * ξ b from hξ_sub b] at h1 h2
    rw [sub_add_cancel] at h2
    have hqqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
    rw [h1, h2]; dsimp only [ξ, q]
    linear_combination -B * (1 - x * (γ * (qh ^ 2) ^ c) * (γ * (qh ^ 2) ^ b)) *
        (γ * (qh ^ 2) ^ b) * (γ * (qh ^ 2) ^ c) * hqqi +
      B * (x - (γ * (qh ^ 2) ^ c) * (γ * (qh ^ 2) ^ b)) * x *
        (γ * (qh ^ 2) ^ b) * (γ * (qh ^ 2) ^ c) * hqqi
  have hX1' : (x * ξ c * (ξ b)⁻¹ - 1) * kmVExt qh γ (q / x) b (c + 1) =
      (x - ξ c * (ξ b)⁻¹) * kmVExt qh γ (q / x) (b + 1) c :=
    mul_left_cancel₀ (hξ0 b) (by
      have hi : ξ b * (ξ b)⁻¹ = 1 := mul_inv_cancel₀ (hξ0 b)
      linear_combination hX1 + ξ c * (x * kmVExt qh γ (q / x) b (c + 1) +
        kmVExt qh γ (q / x) (b + 1) c) * hi)
  have hX2' : (x * ξ c - (ξ b)⁻¹) * kmVExt qh γ (q / x) b (c + 1) =
      -(ξ c - x * (ξ b)⁻¹) * kmVExt qh γ (q / x) (b - 1) c :=
    mul_left_cancel₀ (hξ0 b) (by
      have hi : ξ b * (ξ b)⁻¹ = 1 := mul_inv_cancel₀ (hξ0 b)
      linear_combination hX2 - (kmVExt qh γ (q / x) b (c + 1) +
        x * kmVExt qh γ (q / x) (b - 1) c) * hi)
  obtain ⟨hP0, hPm, hPp⟩ := kmVExt_intertwine (u := q / z) hqh0 hqh hγ0 hqz0 a b
  have hPm' : x * y * (qBracket (ξ b) * (ξ a * kmVExt qh γ (q / z) (a - 1) b -
      (ξ a)⁻¹ * kmVExt qh γ (q / z) (a + 1) b)) =
      -q * qBracket (ξ a) * (ξ b * kmVExt qh γ (q / z) a (b + 1) -
        (ξ b)⁻¹ * kmVExt qh γ (q / z) a (b - 1)) := by
    rw [hPm, hqz]; dsimp only [ξ, q]; field_simp [hx0, hy0, hγ0, zpow_ne_zero b hq0]
  have hPp' : q * (qBracket (ξ b) * (ξ a * kmVExt qh γ (q / z) (a + 1) b -
      (ξ a)⁻¹ * kmVExt qh γ (q / z) (a - 1) b)) =
      -(x * y) * qBracket (ξ a) * (ξ b * kmVExt qh γ (q / z) a (b - 1) -
        (ξ b)⁻¹ * kmVExt qh γ (q / z) a (b + 1)) := by
    rw [hPp, hqz]; dsimp only [ξ, q]; field_simp [hq0, hγ0, zpow_ne_zero b hq0]
  dsimp only [R]
  constructor
  · linear_combination
      C * qBracket (ξ b) * x * kmVExt qh γ (q / x) b (c + 1) * kmVExt qh γ (q / z) (a + 1) b *
        hY2' -
      C * qBracket (ξ b) * x * kmVExt qh γ (q / x) b (c + 1) * kmVExt qh γ (q / z) (a - 1) b *
        hY1 +
      C * kmVExt qh γ (q / x) b (c + 1) * kmVExt qh γ (q / y) a c *
        (x * q * ξ c * hP0 + hPm') +
      C * qBracket (ξ a) * q * kmVExt qh γ (q / y) a c * kmVExt qh γ (q / z) a (b + 1) * hX1 -
      C * qBracket (ξ a) * q * kmVExt qh γ (q / y) a c * kmVExt qh γ (q / z) a (b - 1) * hX2'
  · linear_combination
      C * qBracket (ξ b) * kmVExt qh γ (q / x) b (c + 1) * kmVExt qh γ (q / z) (a + 1) b * hY2 -
      C * qBracket (ξ b) * kmVExt qh γ (q / x) b (c + 1) * kmVExt qh γ (q / z) (a - 1) b * hY1' +
      C * kmVExt qh γ (q / x) b (c + 1) * kmVExt qh γ (q / y) a c *
        (ξ c * hPp' - y * hP0) +
      C * qBracket (ξ a) * y * kmVExt qh γ (q / y) a c * kmVExt qh γ (q / z) a (b + 1) * hX1' -
      C * qBracket (ξ a) * y * kmVExt qh γ (q / y) a c * kmVExt qh γ (q / z) a (b - 1) * hX2

end Papers.arxiv_2508_12537
