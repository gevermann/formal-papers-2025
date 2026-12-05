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

public import Papers.arxiv_2508_12537.SpecialFunctions
public import PaperLib.Analysis.QCalculus.BaileyPsi

import PaperLib.Analysis.QCalculus.VeryWellPoised
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Rational Kashiwara–Miwa Model (Section 5.5)

Formalization of Section 5.5 of Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- Repaired Boltzmann weight `kmV` and comparison with the printed formula `kmVPrinted`
  (Case-1 erratum `errata_eq_5_21_counterexample` for eq. `VKM`, agreement at $\gamma^2 = -1$,
  and exact ratio match `kmV_eq_vGammaV_ratio` to the `V-V-1` matrix elements).
- Spin weight `kmS`, normalisation factor `kmPhi`, and dual weight `kmVBar`.
- Symmetry, specialisation, and inversion identities (`kmV_symm`, `kmV_one`, `kmV_inv_prod`,
  `kmV_q`, `kmPhi_one`).
- Generic-$\gamma$ summation and inversion formulas (`km_sum`, `km_inversion`) via Bailey's
  ${}_6\psi_6$ summation.
- Rational Kashiwara–Miwa Star-Triangle relations for $\gamma = i$ and $\gamma^2 = -q$
  (`km_star_triangle_gamma_I`, `km_star_triangle_gamma_I_qh`), the $\kappa$ shift identity at
  $\gamma = i$ (`kmKappa_shift_at_I`), and unconditional non-vacuity witnesses.
- Partition functions $\mathbf{z}(x)$, $\log \mathbf{z}(x)$, and central spin weight
  $\mathbf{z}_s = \kappa(1)^{-1} = \kappa(q)$ with convergence, inversion, and functional ratio
  equations.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

/-! ### Definitions (Section 5.5) -/

/-- Repaired Boltzmann weight $\boldsymbol{V}_x(m, m')$ of the rational Kashiwara–Miwa model
(repaired denominator $(q^2 \gamma^2 / x; q^2)_{m+m'}$ matching the `V-V-1` ratio). -/
noncomputable def kmV (q γ x : ℂ) (m m' : ℤ) : ℂ :=
  (q / x) ^ (2 * m) *
    (qPochhammerZ x (q ^ 2) (m - m') / qPochhammerZ (q ^ 2 / x) (q ^ 2) (m - m')) *
    (qPochhammerZ (γ ^ 2 * x) (q ^ 2) (m + m') /
      qPochhammerZ (q ^ 2 * γ ^ 2 / x) (q ^ 2) (m + m'))

theorem kmV_def (q γ x : ℂ) (m m' : ℤ) :
    kmV q γ x m m' = (q / x) ^ (2 * m) *
      (qPochhammerZ x (q ^ 2) (m - m') / qPochhammerZ (q ^ 2 / x) (q ^ 2) (m - m')) *
      (qPochhammerZ (γ ^ 2 * x) (q ^ 2) (m + m') /
        qPochhammerZ (q ^ 2 * γ ^ 2 / x) (q ^ 2) (m + m')) := by rfl

@[simp] theorem kmV_zero_zero (q γ x : ℂ) : kmV q γ x 0 0 = 1 := by simp [kmV_def]

/-- Literal printed Boltzmann weight from eq. `VKM` with denominator
$(q^2 / (\gamma^2 x); q^2)_{m+m'}$. -/
noncomputable def kmVPrinted (q γ x : ℂ) (m m' : ℤ) : ℂ :=
  (q / x) ^ (2 * m) *
    (qPochhammerZ x (q ^ 2) (m - m') / qPochhammerZ (q ^ 2 / x) (q ^ 2) (m - m')) *
    (qPochhammerZ (γ ^ 2 * x) (q ^ 2) (m + m') /
      qPochhammerZ (q ^ 2 / (γ ^ 2 * x)) (q ^ 2) (m + m'))

theorem kmVPrinted_def (q γ x : ℂ) (m m' : ℤ) :
    kmVPrinted q γ x m m' = (q / x) ^ (2 * m) *
      (qPochhammerZ x (q ^ 2) (m - m') / qPochhammerZ (q ^ 2 / x) (q ^ 2) (m - m')) *
      (qPochhammerZ (γ ^ 2 * x) (q ^ 2) (m + m') /
        qPochhammerZ (q ^ 2 / (γ ^ 2 * x)) (q ^ 2) (m + m')) := by rfl

/-- Central spin weight $\boldsymbol{S}_m = [\gamma q^{2m}] / [\gamma]$. -/
noncomputable def kmS (q γ : ℂ) (m : ℤ) : ℂ := qBracket (γ * q ^ (2 * m)) / qBracket γ

theorem kmS_def (q γ : ℂ) (m : ℤ) :
    kmS q γ m = qBracket (γ * q ^ (2 * m)) / qBracket γ := by rfl

@[simp] theorem kmS_zero (q : ℂ) {γ : ℂ} (hγ : qBracket γ ≠ 0) : kmS q γ 0 = 1 := by
  simp [kmS_def, div_self hγ]

/-- Normalisation factor $\Phi(x)$ for the generic-$\gamma$ summation relation. -/
noncomputable def kmPhi (q γ x : ℂ) : ℂ :=
  (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / x ^ 2) (q ^ 2) *
      qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2)) /
    (qPochhammerInf (q ^ 2 / x) (q ^ 2) * qPochhammerInf (q ^ 2 / x) (q ^ 2) *
      qPochhammerInf (q ^ 2 * γ ^ 2 / x) (q ^ 2) *
      qPochhammerInf (q ^ 2 / (γ ^ 2 * x)) (q ^ 2))

theorem kmPhi_def (q γ x : ℂ) :
    kmPhi q γ x =
      (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / x ^ 2) (q ^ 2) *
          qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2)) /
        (qPochhammerInf (q ^ 2 / x) (q ^ 2) * qPochhammerInf (q ^ 2 / x) (q ^ 2) *
          qPochhammerInf (q ^ 2 * γ ^ 2 / x) (q ^ 2) *
          qPochhammerInf (q ^ 2 / (γ ^ 2 * x)) (q ^ 2)) := by rfl

/-- Dual Boltzmann weight $\overline{\boldsymbol{V}}_x(a, b) = \boldsymbol{V}_{q/x}(a, b)$. -/
noncomputable def kmVBar (q γ x : ℂ) (a b : ℤ) : ℂ := kmV q γ (q / x) a b

theorem kmVBar_def (q γ x : ℂ) (a b : ℤ) : kmVBar q γ x a b = kmV q γ (q / x) a b := by rfl

/-- Star-Triangle scalar function $\kappa(x)$ for $\gamma = i$. -/
noncomputable def kmKappaI (q x : ℂ) : ℂ :=
  qPochhammerInf (q ^ 2 * x ^ 2) (q ^ 4) / qPochhammerInf (q ^ 4 / x ^ 2) (q ^ 4)

theorem kmKappaI_def (q x : ℂ) :
    kmKappaI q x =
      qPochhammerInf (q ^ 2 * x ^ 2) (q ^ 4) / qPochhammerInf (q ^ 4 / x ^ 2) (q ^ 4) := by rfl

/-- Star-Triangle scalar function $\kappa(x)$ for $\gamma = i q^{1/2}$ ($\gamma^2 = -q$). -/
noncomputable def kmKappaIQh (q x : ℂ) : ℂ :=
  (qPochhammerInf (q * x) (q ^ 2) * qPochhammerInf (-(q ^ 2) * x) (q ^ 2)) /
    (qPochhammerInf (q ^ 2 / x) (q ^ 2) * qPochhammerInf (-(q ^ 3) / x) (q ^ 2))

theorem kmKappaIQh_def (q x : ℂ) :
    kmKappaIQh q x =
      (qPochhammerInf (q * x) (q ^ 2) * qPochhammerInf (-(q ^ 2) * x) (q ^ 2)) /
        (qPochhammerInf (q ^ 2 / x) (q ^ 2) * qPochhammerInf (-(q ^ 3) / x) (q ^ 2)) := by rfl

/-- Logarithm of the partition function per weight $\log \mathbf{z}(x)$ for $\gamma = i$. -/
noncomputable def kmLogZI (q x : ℂ) : ℂ :=
  -∑' m : ℕ,
    q ^ (2 * (m + 1)) * (x ^ (2 * (m + 1)) - q ^ (4 * (m + 1)) / x ^ (2 * (m + 1))) /
      (((m + 1 : ℕ) : ℂ) * (1 - q ^ (4 * (m + 1))) * (1 + q ^ (2 * (m + 1))))

theorem kmLogZI_def (q x : ℂ) :
    kmLogZI q x = -∑' m : ℕ,
      q ^ (2 * (m + 1)) * (x ^ (2 * (m + 1)) - q ^ (4 * (m + 1)) / x ^ (2 * (m + 1))) /
        (((m + 1 : ℕ) : ℂ) * (1 - q ^ (4 * (m + 1))) * (1 + q ^ (2 * (m + 1)))) := by rfl

/-- Partition function per weight $\mathbf{z}(x) = \exp(\log \mathbf{z}(x))$ for $\gamma = i$. -/
noncomputable def kmZI (q x : ℂ) : ℂ := Complex.exp (kmLogZI q x)

theorem kmZI_def (q x : ℂ) : kmZI q x = Complex.exp (kmLogZI q x) := by rfl

/-- Logarithm of the partition function per weight $\log \mathbf{z}(x)$ for
$\gamma = i q^{\pm 1/2}$. -/
noncomputable def kmLogZIQh (q x : ℂ) : ℂ :=
  -∑' m : ℕ,
    (q ^ (m + 1) + (-(q ^ 2)) ^ (m + 1)) /
      (((m + 1 : ℕ) : ℂ) * (1 - q ^ (2 * (m + 1))) * (1 + q ^ (m + 1))) *
      (x ^ (m + 1) - q ^ (2 * (m + 1)) / x ^ (m + 1))

theorem kmLogZIQh_def (q x : ℂ) :
    kmLogZIQh q x = -∑' m : ℕ,
      (q ^ (m + 1) + (-(q ^ 2)) ^ (m + 1)) /
        (((m + 1 : ℕ) : ℂ) * (1 - q ^ (2 * (m + 1))) * (1 + q ^ (m + 1))) *
        (x ^ (m + 1) - q ^ (2 * (m + 1)) / x ^ (m + 1)) := by rfl

/-- Partition function per weight $\mathbf{z}(x) = \exp(\log \mathbf{z}(x))$ for
$\gamma = i q^{\pm 1/2}$. -/
noncomputable def kmZIQh (q x : ℂ) : ℂ := Complex.exp (kmLogZIQh q x)

theorem kmZIQh_def (q x : ℂ) : kmZIQh q x = Complex.exp (kmLogZIQh q x) := by rfl

/-! ### Private algebraic helpers -/

private lemma norm_sq_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma zpow_two_mul_eq (a : ℂ) (n : ℤ) : a ^ (2 * n) = (a ^ 2) ^ n := by
  rw [← zpow_natCast a 2, ← zpow_mul]; rfl

private lemma zpow_sq_neg_half (q : ℂ) (k : ℤ) :
    (q ^ 2) ^ (-(k * (k - 1) / 2)) = q ^ (-(k * (k - 1))) := by
  have hd : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (j + j - 1), by ring⟩
    · exact ⟨(2 * j + 1) * j, by ring⟩
  rw [← zpow_two_mul_eq]; congr 1; linarith [Int.mul_ediv_cancel' hd]

private lemma int_mul_pred_div_two_eq_choose (m : ℕ) :
    ((m : ℤ) * ((m : ℤ) - 1) / 2) = (m.choose 2 : ℤ) := by
  have h1 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have h2 : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    cases m with
    | zero => simp
    | succ k => have := congrArg (Nat.cast (R := ℤ)) h1; push_cast at this ⊢; linarith
  omega

private lemma int_neg_mul_pred_div_two_eq_choose (k : ℕ) :
    ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) = (k : ℤ) + (k.choose 2 : ℤ) := by
  have h := int_mul_pred_div_two_eq_choose (k + 1)
  rw [show (k + 1).choose 2 = k + k.choose 2 by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1] at h
  rw [show (-(k : ℤ)) * (-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) by
    push_cast; ring, h]; push_cast; ring

private lemma qPochhammer_mul_inv_pow_eq' {a Q : ℂ} (hQ0 : Q ≠ 0) (ha0 : a ≠ 0) (m : ℕ) :
    qPochhammer (a * Q ^ (-(m : ℤ))) Q m =
      (-1 : ℂ) ^ m * (a / Q) ^ m * Q ^ (-(m.choose 2 : ℤ)) * qPochhammer (Q / a) Q m := by
  rw [zpow_neg, zpow_natCast, QCalculus.qPochhammer_mul_inv_pow_eq hQ0 ha0 m,
    show (m + 1).choose 2 = m + m.choose 2 by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ m 1,
    pow_add, zpow_neg, zpow_natCast, div_pow]
  field_simp [pow_ne_zero m hQ0, pow_ne_zero (m.choose 2) hQ0]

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

private lemma qPochhammerZ_ne_zero_of_forall' {a Q : ℂ} (hQ0 : Q ≠ 0)
    (ha : ∀ k : ℤ, a * Q ^ k ≠ 1) (n : ℤ) : qPochhammerZ a Q n ≠ 0 := by
  cases n with
  | ofNat m =>
    rw [show (Int.ofNat m : ℤ) = (m : ℤ) by rfl, qPochhammerZ_natCast, qPochhammer_ne_zero_iff]
    exact fun j _ => by rw [← zpow_natCast]; exact ha j
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, qPochhammerZ_neg_natCast]
    refine inv_ne_zero (qPochhammer_ne_zero_iff.mpr fun j _ => ?_)
    rw [mul_assoc, ← zpow_natCast Q j, ← zpow_add₀ hQ0]; exact ha _

private lemma qPochhammerInf_pair_ratio {a b Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hb0 : b ≠ 0) (ha : qPochhammerInf a Q ≠ 0) (hb : qPochhammerInf b Q ≠ 0) (n : ℤ) :
    (qPochhammerInf (a * Q ^ n) Q * qPochhammerInf (b * Q ^ (-n)) Q) /
        (qPochhammerInf a Q * qPochhammerInf b Q) =
      (-1 : ℂ) ^ n * (b / Q) ^ n * Q ^ (-(n * (n - 1) / 2)) *
        (qPochhammerZ (Q / b) Q n / qPochhammerZ a Q n) := by
  cases n with
  | ofNat m =>
    rw [show (Int.ofNat m : ℤ) = (m : ℤ) by rfl, qPochhammerZ_natCast, qPochhammerZ_natCast]
    have h1 := qPochhammerInf_eq_qPochhammer_mul hQ a m
    have h2 := qPochhammerInf_eq_qPochhammer_mul hQ (b * Q ^ (-(m : ℤ))) m
    rw [show b * Q ^ (-(m : ℤ)) * Q ^ m = b by
      rw [mul_assoc, ← zpow_natCast Q m, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero, mul_one]] at h2
    rw [h2, zpow_natCast, h1, qPochhammer_mul_inv_pow_eq' hQ0 hb0 m,
      int_mul_pred_div_two_eq_choose m, zpow_natCast (-1 : ℂ), zpow_natCast (b / Q)]
    field_simp [ha, hb, left_ne_zero_of_mul (h1 ▸ ha), right_ne_zero_of_mul (h1 ▸ ha)]
  | negSucc m =>
    set k : ℕ := m + 1
    rw [show Int.negSucc m = -(k : ℤ) by rfl, neg_neg]
    have h1 := qPochhammerInf_eq_qPochhammer_mul hQ b k
    have h2 := qPochhammerInf_eq_qPochhammer_mul hQ (a * Q ^ (-(k : ℤ))) k
    rw [show a * Q ^ (-(k : ℤ)) * Q ^ k = a by
      rw [mul_assoc, ← zpow_natCast Q k, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero, mul_one]] at h2
    rw [h2, zpow_natCast, h1, qPochhammerZ_neg_natCast a Q k,
      qPochhammerZ_neg_natCast_eq_div hQ0 (div_ne_zero hQ0 hb0) k,
      show Q / (Q / b) = b by field_simp [hQ0, hb0],
      show -Q / (Q / b) = -b by field_simp [hQ0, hb0],
      int_neg_mul_pred_div_two_eq_choose k, div_inv_eq_mul]
    have hpow : (-1 : ℂ) ^ (-(k : ℤ)) * (b / Q) ^ (-(k : ℤ)) *
        Q ^ (-((k : ℤ) + (k.choose 2 : ℤ))) * ((-b) ^ k * Q ^ k.choose 2) = 1 := by
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_add₀ hQ0,
        zpow_natCast, zpow_natCast, show (-b) ^ k = (-1 : ℂ) ^ k * b ^ k by
          rw [neg_eq_neg_one_mul, mul_pow], div_pow]
      field_simp [pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0), pow_ne_zero k hb0,
        pow_ne_zero k hQ0, pow_ne_zero (k.choose 2) hQ0]
    have hL : qPochhammer (a * Q ^ (-(k : ℤ))) Q k * qPochhammerInf a Q *
          qPochhammerInf (b * Q ^ k) Q /
          (qPochhammerInf a Q * (qPochhammer b Q k * qPochhammerInf (b * Q ^ k) Q)) =
        qPochhammer (a * Q ^ (-(k : ℤ))) Q k / qPochhammer b Q k := by
      field_simp [ha, left_ne_zero_of_mul (h1 ▸ hb), right_ne_zero_of_mul (h1 ▸ hb)]
    rw [hL]
    calc qPochhammer (a * Q ^ (-(k : ℤ))) Q k / qPochhammer b Q k
          = 1 * (qPochhammer (a * Q ^ (-(k : ℤ))) Q k / qPochhammer b Q k) := (one_mul _).symm
      _ = _ := by
          linear_combination -(qPochhammer (a * Q ^ (-(k : ℤ))) Q k / qPochhammer b Q k) * hpow

private lemma kmV_eq_inf_ratio {q γ u : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hγ0 : γ ≠ 0) (hu0 : u ≠ 0) (h1 : qPochhammerInf (q ^ 2 / u) (q ^ 2) ≠ 0)
    (h2 : qPochhammerInf (q ^ 2 * γ ^ 2 / u) (q ^ 2) ≠ 0)
    (h3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * u)) (q ^ 2) ≠ 0) (m m' : ℤ) :
    (qPochhammerInf (q ^ 2 * γ ^ 2 / u * (q ^ 2) ^ (m + m')) (q ^ 2) *
        qPochhammerInf (q ^ 2 / (γ ^ 2 * u) * (q ^ 2) ^ (-(m + m'))) (q ^ 2) *
        qPochhammerInf (q ^ 2 / u * (q ^ 2) ^ (m - m')) (q ^ 2) *
        qPochhammerInf (q ^ 2 / u * (q ^ 2) ^ (-(m - m'))) (q ^ 2)) /
      (qPochhammerInf (q ^ 2 * γ ^ 2 / u) (q ^ 2) * qPochhammerInf (q ^ 2 / (γ ^ 2 * u)) (q ^ 2) *
        qPochhammerInf (q ^ 2 / u) (q ^ 2) * qPochhammerInf (q ^ 2 / u) (q ^ 2)) =
      q ^ (-(2 * m ^ 2 + 2 * m' ^ 2)) * γ ^ (-(2 * m + 2 * m')) * kmV q γ u m m' := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0; have hγ20 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  rw [show _ / (qPochhammerInf (q ^ 2 * γ ^ 2 / u) (q ^ 2) *
        qPochhammerInf (q ^ 2 / (γ ^ 2 * u)) (q ^ 2) *
        qPochhammerInf (q ^ 2 / u) (q ^ 2) * qPochhammerInf (q ^ 2 / u) (q ^ 2)) =
      ((qPochhammerInf (q ^ 2 * γ ^ 2 / u * (q ^ 2) ^ (m + m')) (q ^ 2) *
          qPochhammerInf (q ^ 2 / (γ ^ 2 * u) * (q ^ 2) ^ (-(m + m'))) (q ^ 2)) /
        (qPochhammerInf (q ^ 2 * γ ^ 2 / u) (q ^ 2) * qPochhammerInf (q ^ 2 / (γ ^ 2 * u))
          (q ^ 2))) *
      ((qPochhammerInf (q ^ 2 / u * (q ^ 2) ^ (m - m')) (q ^ 2) *
          qPochhammerInf (q ^ 2 / u * (q ^ 2) ^ (-(m - m'))) (q ^ 2)) /
        (qPochhammerInf (q ^ 2 / u) (q ^ 2) * qPochhammerInf (q ^ 2 / u) (q ^ 2))) by
      field_simp [h1, h2, h3],
    qPochhammerInf_pair_ratio hq20 hq2 (div_ne_zero hq20 hu0) h1 h1 (m - m'),
    qPochhammerInf_pair_ratio hq20 hq2 (div_ne_zero hq20 (mul_ne_zero hγ20 hu0)) h2 h3 (m + m'),
    kmV_def, show q ^ 2 / (q ^ 2 / u) = u by field_simp [hq20, hu0],
    show q ^ 2 / (q ^ 2 / (γ ^ 2 * u)) = γ ^ 2 * u by field_simp [hq20, hγ20, hu0],
    show q ^ 2 / u / q ^ 2 = u⁻¹ by field_simp [hq20, hu0],
    show q ^ 2 / (γ ^ 2 * u) / q ^ 2 = (γ ^ 2 * u)⁻¹ by field_simp [hq20, hγ20, hu0]]
  have hexp :
      ((-1 : ℂ) ^ (m + m') * (γ ^ 2 * u)⁻¹ ^ (m + m') *
        (q ^ 2) ^ (-((m + m') * (m + m' - 1) / 2))) *
      ((-1 : ℂ) ^ (m - m') * u⁻¹ ^ (m - m') * (q ^ 2) ^ (-((m - m') * (m - m' - 1) / 2))) =
      q ^ (-(2 * m ^ 2 + 2 * m' ^ 2)) * γ ^ (-(2 * m + 2 * m')) * (q / u) ^ (2 * m) := by
    have hsign : (-1 : ℂ) ^ (m + m') * (-1 : ℂ) ^ (m - m') = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (m + m') + (m - m') = 2 * m by ring,
        zpow_two_mul_eq]; simp
    rw [mul_inv, mul_zpow, zpow_sq_neg_half q (m + m'), zpow_sq_neg_half q (m - m'),
      div_zpow, div_eq_mul_inv, inv_zpow, ← zpow_neg, ← zpow_two_mul_eq γ (-(m + m')),
      inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, ← zpow_neg]
    have hqp : q ^ (-((m + m') * (m + m' - 1))) * q ^ (-((m - m') * (m - m' - 1))) =
        q ^ (-(2 * m ^ 2 + 2 * m' ^ 2)) * q ^ (2 * m) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have hup : u ^ (-(m + m')) * u ^ (-(m - m')) = u ^ (-(2 * m)) := by
      rw [← zpow_add₀ hu0]; congr 1; ring
    rw [show 2 * -(m + m') = -(2 * m + 2 * m') by ring]
    calc _ = (q ^ (-((m + m') * (m + m' - 1))) * q ^ (-((m - m') * (m - m' - 1)))) *
          γ ^ (-(2 * m + 2 * m')) * ((-1 : ℂ) ^ (m + m') * (-1 : ℂ) ^ (m - m')) *
          (u ^ (-(m + m')) * u ^ (-(m - m'))) := by ring
      _ = _ := by rw [hqp, hsign, hup]; ring
  linear_combination (qPochhammerZ u (q ^ 2) (m - m') / qPochhammerZ (q ^ 2 / u) (q ^ 2) (m - m')) *
    (qPochhammerZ (γ ^ 2 * u) (q ^ 2) (m + m') /
      qPochhammerZ (q ^ 2 * γ ^ 2 / u) (q ^ 2) (m + m')) * hexp

/-! ### Ratio match to `V-V-1`, eq. `VKM` erratum, and $\Phi(x)$ relation -/

/-- Exact ratio match of `kmV` to the `V-V-1` matrix elements at even indices $(2m, 2m')$ divided
by $(0, 0)$ (for $\epsilon = \pm 1$). -/
theorem kmV_eq_vGammaV_ratio {qh γ x ε : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hγ0 : γ ≠ 0) (hx0 : x ≠ 0) (hε : ε ^ 2 = 1) (hN : thetaH (qh ^ 2) γ ≠ 0)
    (hx2 : qPochhammerInf (qh ^ 4 / x ^ 2) (qh ^ 4) ≠ 0)
    (h1 : qPochhammerInf (qh ^ 4 / x) (qh ^ 4) ≠ 0)
    (h2 : qPochhammerInf (qh ^ 4 * γ ^ 2 / x) (qh ^ 4) ≠ 0)
    (h3 : qPochhammerInf (qh ^ 4 / (γ ^ 2 * x)) (qh ^ 4) ≠ 0) (m m' : ℤ) :
    let q := qh ^ 2
    let vGamma := fun (a b : ℤ) =>
      (-2 * thetaH q γ)⁻¹ * (-ε) ^ a * ε ^ b * qh ^ (a ^ 2 + b ^ 2) * γ ^ (a + b) *
        (qPochhammerInf (x⁻¹ * γ ^ 2 * q ^ (2 + a + b)) (q ^ 2) *
          qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - a - b)) (q ^ 2) *
          qPochhammerInf (x⁻¹ * q ^ (2 + a - b)) (q ^ 2) *
          qPochhammerInf (x⁻¹ * q ^ (2 - a + b)) (q ^ 2) /
          qPochhammerInf (q ^ 2 / x ^ 2) (q ^ 2))
    kmV q γ x m m' = vGamma (2 * m) (2 * m') / vGamma 0 0 := by
  intro q vGamma
  have hq : ‖q‖ < 1 := norm_sq_lt_one' hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq4 : q ^ 2 = qh ^ 4 := by dsimp only [q]; ring
  rw [← hq4] at hx2 h1 h2 h3
  have hεev : (-ε) ^ (2 * m) * ε ^ (2 * m') = 1 := by
    rw [zpow_two_mul_eq (-ε) m, zpow_two_mul_eq ε m', neg_sq, hε, one_zpow, one_zpow, mul_one]
  have hq2z : ∀ k : ℤ, q ^ (2 + 2 * k) = q ^ 2 * (q ^ 2) ^ k := fun k => by
    rw [zpow_add₀ hq0, zpow_two, ← sq, zpow_two_mul_eq]
  have hrat : vGamma (2 * m) (2 * m') / vGamma 0 0 =
      q ^ (2 * m ^ 2 + 2 * m' ^ 2) * γ ^ (2 * m + 2 * m') *
        ((qPochhammerInf (q ^ 2 * γ ^ 2 / x * (q ^ 2) ^ (m + m')) (q ^ 2) *
            qPochhammerInf (q ^ 2 / (γ ^ 2 * x) * (q ^ 2) ^ (-(m + m'))) (q ^ 2) *
            qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ (m - m')) (q ^ 2) *
            qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ (-(m - m'))) (q ^ 2)) /
          (qPochhammerInf (q ^ 2 * γ ^ 2 / x) (q ^ 2) *
            qPochhammerInf (q ^ 2 / (γ ^ 2 * x)) (q ^ 2) *
            qPochhammerInf (q ^ 2 / x) (q ^ 2) * qPochhammerInf (q ^ 2 / x) (q ^ 2))) := by
    dsimp only [vGamma]
    rw [show x⁻¹ * γ ^ 2 * q ^ (2 + 2 * m + 2 * m') = q ^ 2 * γ ^ 2 / x * (q ^ 2) ^ (m + m') by
          rw [show 2 + 2 * m + 2 * m' = 2 + 2 * (m + m') by ring, hq2z]; ring,
      show x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - 2 * m - 2 * m') = q ^ 2 / (γ ^ 2 * x) * (q ^ 2) ^ (-(m + m')) by
          rw [show 2 - 2 * m - 2 * m' = 2 + 2 * (-(m + m')) by ring, hq2z, div_eq_mul_inv,
            mul_inv, inv_pow]; ring,
      show x⁻¹ * q ^ (2 + 2 * m - 2 * m') = q ^ 2 / x * (q ^ 2) ^ (m - m') by
          rw [show 2 + 2 * m - 2 * m' = 2 + 2 * (m - m') by ring, hq2z]; ring,
      show x⁻¹ * q ^ (2 - 2 * m + 2 * m') = q ^ 2 / x * (q ^ 2) ^ (-(m - m')) by
          rw [show 2 - 2 * m + 2 * m' = 2 + 2 * (-(m - m')) by ring, hq2z]; ring,
      show x⁻¹ * γ ^ 2 * q ^ (2 + (0 : ℤ) + 0) = q ^ 2 * γ ^ 2 / x by simp [div_eq_mul_inv]; ring,
      show x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - (0 : ℤ) - 0) = q ^ 2 / (γ ^ 2 * x) by
          simp [div_eq_mul_inv, inv_pow]; ring,
      show x⁻¹ * q ^ (2 + (0 : ℤ) - 0) = q ^ 2 / x by simp [div_eq_mul_inv, mul_comm],
      show x⁻¹ * q ^ (2 - (0 : ℤ) + 0) = q ^ 2 / x by simp [div_eq_mul_inv, mul_comm],
      show qh ^ ((2 * m) ^ 2 + (2 * m') ^ 2) = q ^ (2 * m ^ 2 + 2 * m' ^ 2) by
        dsimp only [q]; rw [show (2 * m) ^ 2 + (2 * m') ^ 2 = 2 * (2 * m ^ 2 + 2 * m' ^ 2) by ring,
          zpow_two_mul_eq]]
    simp only [mul_zero, add_zero, zpow_zero, mul_one, sq]
    rw [show (-2 * thetaH q γ)⁻¹ * (-ε) ^ (2 * m) * ε ^ (2 * m') =
      (-2 * thetaH q γ)⁻¹ * ((-ε) ^ (2 * m) * ε ^ (2 * m')) by ring, hεev, mul_one]
    have hN' : thetaH q γ ≠ 0 := hN
    field_simp [hN', inv_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hN'), hx2, h1, h2, h3]
  rw [hrat, kmV_eq_inf_ratio hq0 hq hγ0 hx0 h1 h2 h3 m m', zpow_neg, zpow_neg]
  field_simp [zpow_ne_zero (2 * m ^ 2 + 2 * m' ^ 2) hq0, zpow_ne_zero (2 * m + 2 * m') hγ0]

/-- Relation $\Phi(x) = (2 [\gamma] V_x^{(\epsilon)}(0, 0))^{-1}$ linking `kmPhi` to the `V-V-1`
matrix element at $(0, 0)$ (eq. 5.23). -/
theorem kmPhi_eq_inv_two_qBracket_mul_vGamma {q γ x : ℂ} (hq : ‖q‖ < 1) (hγ0 : γ ≠ 0)
    (hbr : qBracket γ ≠ 0) :
    let v00 := (-2 * thetaH q γ)⁻¹ *
      (qPochhammerInf (x⁻¹ * γ ^ 2 * q ^ 2) (q ^ 2) *
        qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * q ^ 2) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ 2) (q ^ 2) * qPochhammerInf (x⁻¹ * q ^ 2) (q ^ 2) /
        qPochhammerInf (q ^ 2 / x ^ 2) (q ^ 2))
    kmPhi q γ x = (2 * qBracket γ * v00)⁻¹ := by
  intro v00
  have hH : -2 * thetaH q γ = 2 * qBracket γ *
      (qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 2) (q ^ 2)) := by
    rw [thetaH_def, qPochhammerInf_eq_mul_shift (norm_sq_lt_one' hq) (γ ^ 2), qBracket_def,
      show q ^ 2 * γ⁻¹ ^ 2 = q ^ 2 / γ ^ 2 by rw [div_eq_mul_inv, inv_pow],
      mul_comm (γ ^ 2) (q ^ 2)]
    have hγ' : -2 * (γ⁻¹ * (1 - γ ^ 2)) = 2 * (γ - γ⁻¹) := by field_simp [hγ0]; ring
    linear_combination qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) *
      qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) * hγ'
  dsimp only [v00]
  rw [kmPhi_def, hH,
    show x⁻¹ * γ ^ 2 * q ^ 2 = q ^ 2 * γ ^ 2 / x by rw [div_eq_mul_inv]; ring,
    show x⁻¹ * γ⁻¹ ^ 2 * q ^ 2 = q ^ 2 / (γ ^ 2 * x) by rw [div_eq_mul_inv, mul_inv, inv_pow]; ring,
    show x⁻¹ * q ^ 2 = q ^ 2 / x by rw [div_eq_mul_inv, mul_comm]]
  simp only [mul_inv, inv_inv, div_eq_mul_inv]
  have hc : (2 : ℂ)⁻¹ * (qBracket γ)⁻¹ * (2 * qBracket γ) = 1 := by field_simp [hbr]
  calc _ = ((2 : ℂ)⁻¹ * (qBracket γ)⁻¹ * (2 * qBracket γ)) *
        (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 * (x ^ 2)⁻¹) (q ^ 2) *
          qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 * (γ ^ 2)⁻¹) (q ^ 2) *
          ((qPochhammerInf (q ^ 2 * x⁻¹) (q ^ 2))⁻¹ * (qPochhammerInf (q ^ 2 * x⁻¹) (q ^ 2))⁻¹ *
            (qPochhammerInf (q ^ 2 * γ ^ 2 * x⁻¹) (q ^ 2))⁻¹ *
            (qPochhammerInf (q ^ 2 * ((γ ^ 2)⁻¹ * x⁻¹)) (q ^ 2))⁻¹)) := by rw [hc, one_mul]
    _ = _ := by ring

/-- At $\gamma^2 = -1$ (in particular $\gamma = i$), the repaired weight `kmV` and the printed
weight `kmVPrinted` coincide identically. -/
theorem kmV_eq_kmVPrinted_of_sq_eq_neg_one {q γ x : ℂ} (hγ : γ ^ 2 = -1) (m m' : ℤ) :
    kmV q γ x m m' = kmVPrinted q γ x m m' := by
  rw [kmV_def, kmVPrinted_def, hγ]
  simp only [mul_neg_one, neg_mul, one_mul, div_neg, neg_div]

/-- Case-1 erratum counterexample to the literal printed denominator in eq. `VKM` (`kmVPrinted`):
at $q = 1/4$, $\gamma = i/2$ ($\gamma^2 = -1/4 = -q$), and $x = 1/2$, `kmVPrinted` fails
$V_q(1,0) = 1$, inversion $V_x(1,0) V_{q^2/x}(1,0) = 1$, $V_1(1,1) = \boldsymbol{S}_1^{-1}$, and
disagrees with the repaired weight `kmV`. -/
theorem errata_eq_5_21_counterexample :
    let q : ℂ := 1 / 4
    let γ : ℂ := Complex.I / 2
    let x : ℂ := 1 / 2
    kmVPrinted q γ q 1 0 ≠ 1 ∧
      kmVPrinted q γ x 1 0 * kmVPrinted q γ (q ^ 2 / x) 1 0 ≠ 1 ∧
      kmVPrinted q γ 1 1 1 ≠ (kmS q γ 1)⁻¹ ∧
      kmVPrinted q γ x 1 0 ≠ kmV q γ x 1 0 := by
  intro q γ x
  have hγ2 : γ ^ 2 = -1 / 4 := by dsimp only [γ]; rw [div_pow, Complex.I_sq]; norm_num
  have h1 : kmVPrinted q γ q 1 0 = 17 / 32 := by
    rw [kmVPrinted_def, hγ2]; dsimp only [q]
    simp only [sub_zero, add_zero, qPochhammerZ_one]; norm_num
  have h2 : kmVPrinted q γ x 1 0 * kmVPrinted q γ (q ^ 2 / x) 1 0 = 33 / 128 := by
    rw [kmVPrinted_def, kmVPrinted_def, hγ2]; dsimp only [q, x]
    simp only [sub_zero, add_zero, qPochhammerZ_one]; norm_num
  have h3a : kmVPrinted q γ 1 1 1 = 1 / 16 := by
    rw [kmVPrinted_def, hγ2]; dsimp only [q]
    simp only [sub_self, qPochhammerZ_zero, div_one, mul_one,
      show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, qPochhammerZ_natCast, qPochhammer_succ]; norm_num
  have h3b : (kmS q γ 1)⁻¹ = 16 / 205 := by
    rw [kmS_def, qBracket_def, qBracket_def, inv_div]
    have hγ0 : γ ≠ 0 := by dsimp only [γ]; exact div_ne_zero Complex.I_ne_zero (by norm_num)
    have hq0 : q ≠ 0 := by dsimp only [q]; norm_num
    have hden1 : 1 - γ ^ 2 * q ^ 4 ≠ 0 := by rw [hγ2]; dsimp only [q]; norm_num
    have hden2 : γ * q ^ 2 - (γ * q ^ 2)⁻¹ ≠ 0 := fun h => hden1 (by
      have h0 : γ * q ^ 2 * (γ * q ^ 2 - (γ * q ^ 2)⁻¹) = 0 := by rw [h, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ (mul_ne_zero hγ0 (pow_ne_zero 2 hq0))] at h0
      linear_combination -h0)
    have hsimp : (γ - γ⁻¹) / (γ * q ^ (2 * (1 : ℤ)) - (γ * q ^ (2 * (1 : ℤ)))⁻¹) =
        q ^ 2 * (1 - γ ^ 2) / (1 - γ ^ 2 * q ^ 4) := by
      rw [show (2 : ℤ) * 1 = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, div_eq_div_iff hden2 hden1]
      field_simp [hγ0, hq0]; ring
    rw [hsimp, hγ2]; dsimp only [q]; norm_num
  have h4a : kmVPrinted q γ x 1 0 = 3 / 28 := by
    rw [kmVPrinted_def, hγ2]; dsimp only [q, x]
    simp only [sub_zero, add_zero, qPochhammerZ_one]; norm_num
  have h4b : kmV q γ x 1 0 = 12 / 77 := by
    rw [kmV_def, hγ2]; dsimp only [q, x]
    simp only [sub_zero, add_zero, qPochhammerZ_one]; norm_num
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3a, h3b]; norm_num,
    by rw [h4a, h4b]; norm_num⟩

/-! ### Symmetry, specialisation, and inversion properties (eq. 5.25) -/

/-- Symmetry $\boldsymbol{V}_x(a, b) = \boldsymbol{V}_x(b, a)$. -/
theorem kmV_symm {q γ x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (a b : ℤ) :
    kmV q γ x a b = kmV q γ x b a := by
  rw [kmV_def, kmV_def, add_comm b a]
  have hsym := qPochhammerZ_neg_div_symm (x := x) (Q := q ^ 2) (pow_ne_zero 2 hq0) hx0 (a - b)
  rw [show -(a - b) = b - a by ring] at hsym; rw [hsym]
  have hpow : (q / x) ^ (2 * b) * (q ^ 2 / x ^ 2) ^ (a - b) = (q / x) ^ (2 * a) := by
    rw [show q ^ 2 / x ^ 2 = (q / x) ^ 2 by rw [div_pow], ← zpow_two_mul_eq (q / x) (a - b),
      ← zpow_add₀ (div_ne_zero hq0 hx0)]; congr 1; ring
  linear_combination (qPochhammerZ x (q ^ 2) (a - b) / qPochhammerZ (q ^ 2 / x) (q ^ 2) (a - b)) *
    (qPochhammerZ (γ ^ 2 * x) (q ^ 2) (a + b) /
      qPochhammerZ (q ^ 2 * γ ^ 2 / x) (q ^ 2) (a + b)) * hpow.symm

/-- Spin weight in reduced well-poised form:
$\boldsymbol{S}_m = q^{-2m} (1 - \gamma^2 (q^2)^{2m}) / (1 - \gamma^2)$. -/
theorem kmS_eq_wellPoised {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (m : ℤ) :
    kmS q γ m = q ^ (-(2 * m)) * ((1 - γ ^ 2 * (q ^ 2) ^ (2 * m)) / (1 - γ ^ 2)) := by
  rw [kmS_def, qBracket_def, qBracket_def, mul_inv, ← zpow_neg, zpow_neg q (2 * m),
    show (q ^ 2) ^ (2 * m) = (q ^ (2 * m)) ^ 2 by
      rw [← zpow_two_mul_eq q (2 * m), show 2 * (2 * m) = 2 * m + 2 * m by ring,
        zpow_add₀ hq0, sq]]
  have hqm : q ^ (2 * m) ≠ 0 := zpow_ne_zero _ hq0
  by_cases h1 : 1 - γ ^ 2 = 0
  · have hbr : γ - γ⁻¹ = 0 := by
      have : γ * (γ - γ⁻¹) = 0 := by
        rw [mul_sub, mul_inv_cancel₀ hγ0, ← sq]; linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left hγ0
    rw [h1, hbr, div_zero, div_zero, mul_zero]
  · have hbr : γ - γ⁻¹ ≠ 0 := fun h => h1 (by
      have : γ * (γ - γ⁻¹) = 0 := by rw [h, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ hγ0, ← sq] at this; linear_combination -this)
    rw [mul_div_assoc', div_eq_div_iff hbr h1]; field_simp [hγ0, hqm]; ring

/-- Specialisation $\boldsymbol{V}_1(a, b) = \delta_{a,b} / \boldsymbol{S}_a$ for all
$a, b \in \mathbb{Z}$. -/
theorem kmV_one {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0)
    (hγ : ∀ k : ℤ, γ ^ 2 * (q ^ 2) ^ k ≠ 1) (a b : ℤ) :
    kmV q γ 1 a b = if a = b then (kmS q γ a)⁻¹ else 0 := by
  split_ifs with hab
  · subst hab
    rw [kmV_def]; simp only [sub_self, qPochhammerZ_zero, div_one, mul_one]
    have h0 : γ ^ 2 ≠ 1 := by have := hγ 0; rwa [zpow_zero, mul_one] at this
    rw [mul_comm (q ^ 2) (γ ^ 2), qPochhammerZ_div_mul_self (pow_ne_zero 2 hq0) hγ (a + a),
      kmS_eq_wellPoised hq0 hγ0 a, show a + a = 2 * a by ring, zpow_neg]
    field_simp [sub_ne_zero.mpr h0.symm, sub_ne_zero.mpr (hγ (2 * a)).symm,
      zpow_ne_zero (2 * a) hq0]
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [kmV_symm hq0 one_ne_zero, kmV_def]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, b - a = ((k + 1 : ℕ) : ℤ) := ⟨(b - a - 1).toNat, by omega⟩
      rw [hk, qPochhammerZ_natCast, qPochhammer_one_left_succ, zero_div, mul_zero, zero_mul]
    · rw [kmV_def]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, a - b = ((k + 1 : ℕ) : ℤ) := ⟨(a - b - 1).toNat, by omega⟩
      rw [hk, qPochhammerZ_natCast, qPochhammer_one_left_succ, zero_div, mul_zero, zero_mul]

/-- Inversion product $\boldsymbol{V}_x(a, b) \boldsymbol{V}_{q^2/x}(a, b) = 1$. -/
theorem kmV_inv_prod {q γ x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x * (q ^ 2) ^ k ≠ 1) (hqx : ∀ k : ℤ, (q ^ 2 / x) * (q ^ 2) ^ k ≠ 1)
    (hγx : ∀ k : ℤ, (γ ^ 2 * x) * (q ^ 2) ^ k ≠ 1)
    (hγqx : ∀ k : ℤ, (q ^ 2 * γ ^ 2 / x) * (q ^ 2) ^ k ≠ 1) (a b : ℤ) :
    kmV q γ x a b * kmV q γ (q ^ 2 / x) a b = 1 := by
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  rw [kmV_def, kmV_def, show q / (q ^ 2 / x) = (q / x)⁻¹ by field_simp [hq0, hx0],
    show q ^ 2 / (q ^ 2 / x) = x by field_simp [hq0, hx0],
    show γ ^ 2 * (q ^ 2 / x) = q ^ 2 * γ ^ 2 / x by ring,
    show q ^ 2 * γ ^ 2 / (q ^ 2 / x) = γ ^ 2 * x by field_simp [hq0, hx0]]
  have hp : (q / x) ^ (2 * a) * (q / x)⁻¹ ^ (2 * a) = 1 := by
    rw [inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ (div_ne_zero hq0 hx0))]
  have hp1 := qPochhammerZ_ne_zero_of_forall' hq20 hx (a - b)
  have hp2 := qPochhammerZ_ne_zero_of_forall' hq20 hqx (a - b)
  have hp3 := qPochhammerZ_ne_zero_of_forall' hq20 hγx (a + b)
  have hp4 := qPochhammerZ_ne_zero_of_forall' hq20 hγqx (a + b)
  calc _ = ((q / x) ^ (2 * a) * (q / x)⁻¹ ^ (2 * a)) *
        ((qPochhammerZ x (q ^ 2) (a - b) / qPochhammerZ (q ^ 2 / x) (q ^ 2) (a - b)) *
          (qPochhammerZ (q ^ 2 / x) (q ^ 2) (a - b) / qPochhammerZ x (q ^ 2) (a - b))) *
        ((qPochhammerZ (γ ^ 2 * x) (q ^ 2) (a + b) /
            qPochhammerZ (q ^ 2 * γ ^ 2 / x) (q ^ 2) (a + b)) *
          (qPochhammerZ (q ^ 2 * γ ^ 2 / x) (q ^ 2) (a + b) /
            qPochhammerZ (γ ^ 2 * x) (q ^ 2) (a + b))) := by ring
    _ = 1 := by rw [hp, div_mul_div_cancel₀ hp2, div_self hp1, div_mul_div_cancel₀ hp4,
      div_self hp3]; ring

/-- Specialisation $\boldsymbol{V}_q(a, b) = 1$. -/
theorem kmV_q {q γ : ℂ} (hq0 : q ≠ 0)
    (hq : ∀ k : ℤ, q * (q ^ 2) ^ k ≠ 1) (hγq : ∀ k : ℤ, (γ ^ 2 * q) * (q ^ 2) ^ k ≠ 1)
    (a b : ℤ) : kmV q γ q a b = 1 := by
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  rw [kmV_def, div_self hq0, one_zpow, one_mul, show q ^ 2 / q = q by field_simp [hq0],
    show q ^ 2 * γ ^ 2 / q = γ ^ 2 * q by field_simp [hq0],
    div_self (qPochhammerZ_ne_zero_of_forall' hq20 hq (a - b)),
    div_self (qPochhammerZ_ne_zero_of_forall' hq20 hγq (a + b)), mul_one]

/-- Normalisation at $x = 1$: $\Phi(1) = 1$. -/
theorem kmPhi_one {q γ : ℂ} (hq : ‖q‖ < 1)
    (h1 : qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) ≠ 0)
    (h2 : qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2) ≠ 0) : kmPhi q γ 1 = 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  rw [kmPhi_def]; simp only [one_pow, div_one, mul_one]
  field_simp [qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2, h1, h2]

/-! ### Generic-$\gamma$ summation and inversion formulas (eqs. 5.26–5.27) -/

private lemma kmV_bailey_factor {q γ x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hγ0 : γ ≠ 0) (hx0 : x ≠ 0) (a b : ℤ)
    (h1 : qPochhammerInf (q ^ 2 / x) (q ^ 2) ≠ 0)
    (h2 : qPochhammerInf (q ^ 2 * γ ^ 2 / x) (q ^ 2) ≠ 0)
    (h3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * x)) (q ^ 2) ≠ 0)
    (ha1 : qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ (-a)) (q ^ 2) ≠ 0)
    (ha2 : qPochhammerInf (q ^ 2 * γ ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) ≠ 0)
    (ha3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * x) * (q ^ 2) ^ (-a)) (q ^ 2) ≠ 0)
    (ha4 : qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) ≠ 0) :
    kmV q γ x a b =
      kmV q γ x a 0 * (q / x) ^ (2 * b) *
        (qPochhammerZ (γ ^ 2 * x * (q ^ 2) ^ a) (q ^ 2) b *
          qPochhammerZ (x * (q ^ 2) ^ (-a)) (q ^ 2) b /
          (qPochhammerZ (q ^ 2 / x * (q ^ 2) ^ (-a)) (q ^ 2) b *
            qPochhammerZ (q ^ 2 * γ ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) b)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0; have hγ20 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  have hba : ∀ (u v : ℂ) (k : ℤ), v ≠ 0 →
      qPochhammerInf u (q ^ 2) ≠ 0 → qPochhammerInf v (q ^ 2) ≠ 0 →
      qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) ≠ 0 →
      qPochhammerInf (v * (q ^ 2) ^ (-k)) (q ^ 2) ≠ 0 →
      qPochhammerZ (q ^ 2 / v) (q ^ 2) (k + b) / qPochhammerZ u (q ^ 2) (k + b) =
        (qPochhammerZ (q ^ 2 / v) (q ^ 2) k / qPochhammerZ u (q ^ 2) k) *
          (qPochhammerZ (q ^ 2 / v * (q ^ 2) ^ k) (q ^ 2) b /
            qPochhammerZ (u * (q ^ 2) ^ k) (q ^ 2) b) := fun u v k hv0 hu hv huk hvk => by
    have hL := qPochhammerInf_pair_ratio hq20 hq2 hv0 hu hv (k + b)
    have hK := qPochhammerInf_pair_ratio hq20 hq2 hv0 hu hv k
    have hB := qPochhammerInf_pair_ratio hq20 hq2 (mul_ne_zero hv0 (zpow_ne_zero _ hq20)) huk hvk b
    rw [mul_assoc, ← zpow_add₀ hq20, mul_assoc, ← zpow_add₀ hq20, show -k + -b = -(k + b) by ring,
      show q ^ 2 / (v * (q ^ 2) ^ (-k)) = q ^ 2 / v * (q ^ 2) ^ k by
        rw [zpow_neg]; field_simp [zpow_ne_zero k hq20, hv0],
      show v * (q ^ 2) ^ (-k) / q ^ 2 = (v / q ^ 2) * (q ^ 2) ^ (-k) by ring] at hB
    have hP : ((-1 : ℂ) ^ k * (v / q ^ 2) ^ k * (q ^ 2) ^ (-(k * (k - 1) / 2))) *
        ((-1 : ℂ) ^ b * (v / q ^ 2 * (q ^ 2) ^ (-k)) ^ b * (q ^ 2) ^ (-(b * (b - 1) / 2))) =
        (-1 : ℂ) ^ (k + b) * (v / q ^ 2) ^ (k + b) * (q ^ 2) ^ (-((k + b) * (k + b - 1) / 2)) := by
      rw [zpow_sq_neg_half q k, zpow_sq_neg_half q b, zpow_sq_neg_half q (k + b), mul_zpow,
        ← zpow_mul (q ^ 2) (-k) b, ← zpow_two_mul_eq q (-k * b),
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (div_ne_zero hv0 hq20)]
      have hqp : q ^ (-(k * (k - 1))) * q ^ (2 * (-k * b)) * q ^ (-(b * (b - 1))) =
          q ^ (-((k + b) * (k + b - 1))) := by rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
      linear_combination (-1 : ℂ) ^ k * (-1 : ℂ) ^ b * (v / q ^ 2) ^ k * (v / q ^ 2) ^ b * hqp
    have hprod : (qPochhammerInf (u * (q ^ 2) ^ (k + b)) (q ^ 2) *
          qPochhammerInf (v * (q ^ 2) ^ (-(k + b))) (q ^ 2)) /
          (qPochhammerInf u (q ^ 2) * qPochhammerInf v (q ^ 2)) =
        ((qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) * qPochhammerInf (v * (q ^ 2) ^ (-k)) (q ^ 2)) /
          (qPochhammerInf u (q ^ 2) * qPochhammerInf v (q ^ 2))) *
        ((qPochhammerInf (u * (q ^ 2) ^ (k + b)) (q ^ 2) *
            qPochhammerInf (v * (q ^ 2) ^ (-(k + b))) (q ^ 2)) /
          (qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) *
            qPochhammerInf (v * (q ^ 2) ^ (-k)) (q ^ 2))) := by field_simp [hu, hv, huk, hvk]
    rw [hL, hK, hB] at hprod
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero (k + b) (by norm_num : (-1 : ℂ) ≠ 0))
      (zpow_ne_zero (k + b) (div_ne_zero hv0 hq20)))
      (zpow_ne_zero (-((k + b) * (k + b - 1) / 2)) hq20)) ?_
    calc _ = _ := hprod
      _ = _ := by rw [← hP]; ring
  have hs1 := hba (q ^ 2 / x) (q ^ 2 / x) (-a) (div_ne_zero hq20 hx0) h1 h1 ha1 (by simpa using ha4)
  have hs2 := hba (q ^ 2 * γ ^ 2 / x) (q ^ 2 / (γ ^ 2 * x)) a
    (div_ne_zero hq20 (mul_ne_zero hγ20 hx0)) h2 h3 ha2 ha3
  rw [show q ^ 2 / (q ^ 2 / x) = x by field_simp [hq20, hx0], show -a + b = b - a by ring] at hs1
  rw [show q ^ 2 / (q ^ 2 / (γ ^ 2 * x)) = γ ^ 2 * x by field_simp [hq20, hγ20, hx0],
    show a + b = b + a by ring] at hs2
  rw [kmV_symm hq0 hx0 a b, kmV_symm hq0 hx0 a 0, kmV_def, kmV_def]
  simp only [mul_zero, zpow_zero, one_mul, zero_sub, zero_add]; rw [hs1, hs2]; ring

/-- Summation (transitivity) formula for the rational Kashiwara–Miwa weight with generic $\gamma$
(eq. 5.26), proved directly via Bailey's very-well-poised ${}_6\psi_6$ summation. -/
theorem km_sum {q γ x y : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hγ0 : γ ≠ 0) (hγ1 : γ ^ 2 ≠ 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hconv : ‖q ^ 2 / (x ^ 2 * y ^ 2)‖ < 1) (a c : ℤ)
    (hγq1 : qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) ≠ 0)
    (hγq2 : qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2) ≠ 0)
    (hx1 : qPochhammerInf (q ^ 2 / x) (q ^ 2) ≠ 0)
    (hx2 : qPochhammerInf (q ^ 2 * γ ^ 2 / x) (q ^ 2) ≠ 0)
    (hx3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * x)) (q ^ 2) ≠ 0)
    (hy1 : qPochhammerInf (q ^ 2 / y) (q ^ 2) ≠ 0)
    (hy2 : qPochhammerInf (q ^ 2 * γ ^ 2 / y) (q ^ 2) ≠ 0)
    (hy3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * y)) (q ^ 2) ≠ 0)
    (hxy1 : qPochhammerInf (q ^ 2 / (x * y)) (q ^ 2) ≠ 0)
    (hxy2 : qPochhammerInf (q ^ 2 * γ ^ 2 / (x * y)) (q ^ 2) ≠ 0)
    (hxy3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * (x * y))) (q ^ 2) ≠ 0)
    (ha1 : qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ (-a)) (q ^ 2) ≠ 0)
    (ha2 : qPochhammerInf (q ^ 2 * γ ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) ≠ 0)
    (ha3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * x) * (q ^ 2) ^ (-a)) (q ^ 2) ≠ 0)
    (ha4 : qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) ≠ 0)
    (hc1 : qPochhammerInf (q ^ 2 / y * (q ^ 2) ^ (-c)) (q ^ 2) ≠ 0)
    (hc2 : qPochhammerInf (q ^ 2 * γ ^ 2 / y * (q ^ 2) ^ c) (q ^ 2) ≠ 0)
    (hc3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * y) * (q ^ 2) ^ (-c)) (q ^ 2) ≠ 0)
    (hc4 : qPochhammerInf (q ^ 2 / y * (q ^ 2) ^ c) (q ^ 2) ≠ 0) :
    (∑' b : ℤ, kmV q γ x a b * kmS q γ b * kmV q γ y b c) =
      (kmPhi q γ x * kmPhi q γ y / kmPhi q γ (x * y)) * kmV q γ (x * y) a c := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0; have hγ20 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  set Q := q ^ 2; set P := γ ^ 2
  set B := P * x * Q ^ a; set C := x * Q ^ (-a); set D := P * y * Q ^ c; set E := y * Q ^ (-c)
  have hQa : Q ^ a * Q ^ (-a) = 1 := by rw [← zpow_add₀ hq20, add_neg_cancel, zpow_zero]
  have hQc : Q ^ c * Q ^ (-c) = 1 := by rw [← zpow_add₀ hq20, add_neg_cancel, zpow_zero]
  have hPQB : P * Q / B = Q / x * Q ^ (-a) := by
    dsimp only [B]; rw [zpow_neg]; field_simp [hγ20, hx0, zpow_ne_zero a hq20]
  have hPQC : P * Q / C = Q * P / x * Q ^ a := by
    dsimp only [C]; rw [zpow_neg]; field_simp [hx0, zpow_ne_zero a hq20]
  have hPQD : P * Q / D = Q / y * Q ^ (-c) := by
    dsimp only [D]; rw [zpow_neg]; field_simp [hγ20, hy0, zpow_ne_zero c hq20]
  have hPQE : P * Q / E = Q * P / y * Q ^ c := by
    dsimp only [E]; rw [zpow_neg]; field_simp [hy0, zpow_ne_zero c hq20]
  have hQB : Q / B = Q / (P * x) * Q ^ (-a) := by
    dsimp only [B]; rw [zpow_neg]; field_simp [hγ20, hx0, zpow_ne_zero a hq20]
  have hQC : Q / C = Q / x * Q ^ a := by
    dsimp only [C]; rw [zpow_neg]; field_simp [hx0, zpow_ne_zero a hq20]
  have hQD : Q / D = Q / (P * y) * Q ^ (-c) := by
    dsimp only [D]; rw [zpow_neg]; field_simp [hγ20, hy0, zpow_ne_zero c hq20]
  have hQE : Q / E = Q / y * Q ^ c := by
    dsimp only [E]; rw [zpow_neg]; field_simp [hy0, zpow_ne_zero c hq20]
  have hBCDE : Q * P ^ 2 / (B * C * D * E) = Q / (x ^ 2 * y ^ 2) := by
    dsimp only [B, C, D, E]
    rw [show P * x * Q ^ a * (x * Q ^ (-a)) * (P * y * Q ^ c) * (y * Q ^ (-c)) =
      P ^ 2 * x ^ 2 * y ^ 2 * (Q ^ a * Q ^ (-a)) * (Q ^ c * Q ^ (-c)) by ring, hQa, hQc]
    field_simp [hγ20, hx0, hy0]
  have hterm : ∀ b : ℤ, kmV q γ x a b * kmS q γ b * kmV q γ y b c =
      (kmV q γ x a 0 * kmV q γ y c 0) * baileyPsi66Term P B C D E Q b := fun b => by
    rw [kmV_symm hq0 hy0 b c, kmV_bailey_factor hq0 hq hγ0 hx0 a b hx1 hx2 hx3 ha1 ha2 ha3 ha4,
      kmV_bailey_factor hq0 hq hγ0 hy0 c b hy1 hy2 hy3 hc1 hc2 hc3 hc4,
      kmS_eq_wellPoised hq0 hγ0 b, baileyPsi66Term_def, hPQB, hPQC, hPQD, hPQE, hBCDE]
    have hpow : (q / x) ^ (2 * b) * q ^ (-(2 * b)) * (q / y) ^ (2 * b) =
        (Q / (x ^ 2 * y ^ 2)) ^ b := by
      dsimp only [Q]; rw [div_zpow, div_zpow, div_zpow, zpow_neg, ← zpow_two_mul_eq q b,
        mul_zpow, ← zpow_two_mul_eq x b, ← zpow_two_mul_eq y b]
      field_simp [zpow_ne_zero (2 * b) hq0, zpow_ne_zero (2 * b) hx0, zpow_ne_zero (2 * b) hy0]
    linear_combination (kmV q γ x a 0 * kmV q γ y c 0) * ((1 - P * Q ^ (2 * b)) / (1 - P) *
      (qPochhammerZ B Q b * qPochhammerZ C Q b * qPochhammerZ D Q b * qPochhammerZ E Q b) /
      (qPochhammerZ (Q / x * Q ^ (-a)) Q b * qPochhammerZ (Q * P / x * Q ^ a) Q b *
        qPochhammerZ (Q / y * Q ^ (-c)) Q b * qPochhammerZ (Q * P / y * Q ^ c) Q b)) * hpow
  simp_rw [hterm, tsum_mul_left]
  rw [QCalculus.tsum_bailey_psi66 (P := P) (Q := B) (R := C) (S := D) (T := E) (q := Q)
    hq20 hq2 hγ20 hγ1 (mul_ne_zero (mul_ne_zero hγ20 hx0) (zpow_ne_zero _ hq20))
    (mul_ne_zero hx0 (zpow_ne_zero _ hq20))
    (mul_ne_zero (mul_ne_zero hγ20 hy0) (zpow_ne_zero _ hq20))
    (mul_ne_zero hy0 (zpow_ne_zero _ hq20)) (by rwa [hBCDE])
    (by rwa [hPQB]) (by rwa [hPQC]) (by rwa [hPQD]) (by rwa [hPQE])
    (by rwa [hQB]) (by rwa [hQC]) (by rwa [hQD]) (by rwa [hQE]),
    hPQB, hPQC, hPQD, hPQE, hQB, hQC, hQD, hQE, hBCDE,
    show P * Q / (B * C) = Q / x ^ 2 by
      dsimp only [B, C]; rw [show P * x * Q ^ a * (x * Q ^ (-a)) = P * x ^ 2 * (Q ^ a * Q ^ (-a))
        by ring, hQa, mul_one]; field_simp [hγ20, hx0],
    show P * Q / (D * E) = Q / y ^ 2 by
      dsimp only [D, E]; rw [show P * y * Q ^ c * (y * Q ^ (-c)) = P * y ^ 2 * (Q ^ c * Q ^ (-c))
        by ring, hQc, mul_one]; field_simp [hγ20, hy0],
    show P * Q / (B * D) = Q / (P * (x * y)) * Q ^ (-(a + c)) by
      dsimp only [B, D]; rw [neg_add, zpow_add₀ hq20, zpow_neg, zpow_neg]
      field_simp [hγ20, hx0, hy0, zpow_ne_zero a hq20, zpow_ne_zero c hq20],
    show P * Q / (B * E) = Q / (x * y) * Q ^ (-(a - c)) by
      dsimp only [B, E]; rw [show -(a - c) = c + -a by ring, zpow_add₀ hq20, zpow_neg, zpow_neg]
      field_simp [hγ20, hx0, hy0, zpow_ne_zero a hq20, zpow_ne_zero c hq20],
    show P * Q / (C * D) = Q / (x * y) * Q ^ (a - c) by
      dsimp only [C, D]; rw [sub_eq_add_neg, zpow_add₀ hq20, zpow_neg, zpow_neg]
      field_simp [hγ20, hx0, hy0, zpow_ne_zero a hq20, zpow_ne_zero c hq20],
    show P * Q / (C * E) = Q * P / (x * y) * Q ^ (a + c) by
      dsimp only [C, E]; rw [zpow_add₀ hq20, zpow_neg, zpow_neg]
      field_simp [hγ20, hx0, hy0, zpow_ne_zero a hq20, zpow_ne_zero c hq20]]
  have hWx := kmV_eq_inf_ratio hq0 hq hγ0 hx0 hx1 hx2 hx3 a 0
  have hWy := kmV_eq_inf_ratio hq0 hq hγ0 hy0 hy1 hy2 hy3 c 0
  have hWxy := kmV_eq_inf_ratio hq0 hq hγ0 (mul_ne_zero hx0 hy0) hxy1 hxy2 hxy3 a c
  simp only [add_zero, sub_zero, mul_zero, zero_pow two_ne_zero] at hWx hWy
  have hVx : kmV q γ x a 0 = q ^ (2 * a ^ 2) * γ ^ (2 * a) *
      ((qPochhammerInf (Q * P / x * Q ^ a) Q * qPochhammerInf (Q / (P * x) * Q ^ (-a)) Q *
          qPochhammerInf (Q / x * Q ^ a) Q * qPochhammerInf (Q / x * Q ^ (-a)) Q) /
        (qPochhammerInf (Q * P / x) Q * qPochhammerInf (Q / (P * x)) Q *
          qPochhammerInf (Q / x) Q * qPochhammerInf (Q / x) Q)) := by
    rw [hWx, zpow_neg, zpow_neg]; field_simp [zpow_ne_zero (2 * a ^ 2) hq0,
      zpow_ne_zero (2 * a) hγ0]
  have hVy : kmV q γ y c 0 = q ^ (2 * c ^ 2) * γ ^ (2 * c) *
      ((qPochhammerInf (Q * P / y * Q ^ c) Q * qPochhammerInf (Q / (P * y) * Q ^ (-c)) Q *
          qPochhammerInf (Q / y * Q ^ c) Q * qPochhammerInf (Q / y * Q ^ (-c)) Q) /
        (qPochhammerInf (Q * P / y) Q * qPochhammerInf (Q / (P * y)) Q *
          qPochhammerInf (Q / y) Q * qPochhammerInf (Q / y) Q)) := by
    rw [hWy, zpow_neg, zpow_neg]; field_simp [zpow_ne_zero (2 * c ^ 2) hq0,
      zpow_ne_zero (2 * c) hγ0]
  have hVxy : qPochhammerInf (Q * P / (x * y) * Q ^ (a + c)) Q *
      qPochhammerInf (Q / (P * (x * y)) * Q ^ (-(a + c))) Q *
      qPochhammerInf (Q / (x * y) * Q ^ (a - c)) Q *
      qPochhammerInf (Q / (x * y) * Q ^ (-(a - c))) Q =
      qPochhammerInf (Q * P / (x * y)) Q * qPochhammerInf (Q / (P * (x * y))) Q *
        qPochhammerInf (Q / (x * y)) Q * qPochhammerInf (Q / (x * y)) Q *
        (q ^ (-(2 * a ^ 2 + 2 * c ^ 2)) * γ ^ (-(2 * a + 2 * c)) * kmV q γ (x * y) a c) := by
    have hWxy' : _ / (qPochhammerInf (Q * P / (x * y)) Q * qPochhammerInf (Q / (P * (x * y))) Q *
        qPochhammerInf (Q / (x * y)) Q * qPochhammerInf (Q / (x * y)) Q) = _ := hWxy
    rw [← hWxy']
    exact (mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hxy2 hxy3) hxy1) hxy1)).symm
  have hpow0 : q ^ (2 * a ^ 2) * γ ^ (2 * a) * (q ^ (2 * c ^ 2) * γ ^ (2 * c)) *
      (q ^ (-(2 * a ^ 2 + 2 * c ^ 2)) * γ ^ (-(2 * a + 2 * c))) = 1 := by
    rw [show q ^ (2 * a ^ 2) * γ ^ (2 * a) * (q ^ (2 * c ^ 2) * γ ^ (2 * c)) *
        (q ^ (-(2 * a ^ 2 + 2 * c ^ 2)) * γ ^ (-(2 * a + 2 * c))) =
      (q ^ (2 * a ^ 2) * q ^ (2 * c ^ 2) * q ^ (-(2 * a ^ 2 + 2 * c ^ 2))) *
        (γ ^ (2 * a) * γ ^ (2 * c) * γ ^ (-(2 * a + 2 * c))) by ring,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hγ0, ← zpow_add₀ hγ0,
      show 2 * a ^ 2 + 2 * c ^ 2 + -(2 * a ^ 2 + 2 * c ^ 2) = 0 by ring,
      show 2 * a + 2 * c + -(2 * a + 2 * c) = 0 by ring, zpow_zero, zpow_zero, mul_one]
  rw [hVx, hVy, ← one_mul (kmPhi q γ x * kmPhi q γ y / kmPhi q γ (x * y) * kmV q γ (x * y) a c),
    ← hpow0, kmPhi_def q γ x, kmPhi_def q γ y, kmPhi_def q γ (x * y), mul_pow, mul_comm P Q]
  rw [show qPochhammerInf (Q * P) Q * qPochhammerInf (Q / x ^ 2) Q *
      qPochhammerInf (Q / (P * (x * y)) * Q ^ (-(a + c))) Q *
      qPochhammerInf (Q / (x * y) * Q ^ (-(a - c))) Q * qPochhammerInf (Q / (x * y) * Q ^ (a -
        c)) Q *
      qPochhammerInf (Q * P / (x * y) * Q ^ (a + c)) Q * qPochhammerInf (Q / y ^ 2) Q *
      qPochhammerInf Q Q * qPochhammerInf (Q / P) Q =
      (qPochhammerInf (Q * P) Q * qPochhammerInf (Q / x ^ 2) Q * qPochhammerInf (Q / y ^ 2) Q *
        qPochhammerInf Q Q * qPochhammerInf (Q / P) Q) *
      (qPochhammerInf (Q * P / (x * y) * Q ^ (a + c)) Q *
        qPochhammerInf (Q / (P * (x * y)) * Q ^ (-(a + c))) Q *
        qPochhammerInf (Q / (x * y) * Q ^ (a - c)) Q *
        qPochhammerInf (Q / (x * y) * Q ^ (-(a - c))) Q) by ring, hVxy]
  simp only [div_mul_eq_mul_div, mul_assoc] at ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4
  simp only [div_mul_eq_mul_div, div_div, mul_assoc] at hx3 hy3 hxy3 ⊢
  have hden := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hcv := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hconv
  dsimp only [Q, P] at *
  have ha2' : qPochhammerInf (q ^ 2 * γ ^ 2 * (q ^ 2) ^ a * x⁻¹) (q ^ 2) ≠ 0 := by
    convert ha2 using 2; ring
  have hc2' : qPochhammerInf (q ^ 2 * γ ^ 2 * (q ^ 2) ^ c * y⁻¹) (q ^ 2) ≠ 0 := by
    convert hc2 using 2; ring
  field_simp [hden, hγq1, hγq2, hx1, hx2, hx3, hy1, hy2, hy3, hxy1, hxy2, hxy3,
    ha1, ha2, ha2', ha3, ha4, hc1, hc2, hc2', hc3, hc4, hcv]
  have hcancel : ∀ A B X : ℂ, A ≠ 0 → B ≠ 0 → A * B * X * A⁻¹ * B⁻¹ = X := fun A B X hA hB => by
    rw [show A * B * X * A⁻¹ * B⁻¹ = (A * A⁻¹) * (B * B⁻¹) * X by ring,
      mul_inv_cancel₀ hA, mul_inv_cancel₀ hB, one_mul, one_mul]
  convert hcancel _ _ _ ha2' hc2' using 1; ring

/-- Inversion relation for the rational Kashiwara–Miwa weight with generic $\gamma$ (eq. 5.27),
obtained as the $y = x^{-1}$ specialization of `km_sum`. -/
theorem km_inversion {q γ x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hγ0 : γ ≠ 0)
    (hγ : ∀ k : ℤ, γ ^ 2 * (q ^ 2) ^ k ≠ 1) (hx0 : x ≠ 0) (a c : ℤ)
    (hx1 : qPochhammerInf (q ^ 2 / x) (q ^ 2) ≠ 0)
    (hx2 : qPochhammerInf (q ^ 2 * γ ^ 2 / x) (q ^ 2) ≠ 0)
    (hx3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * x)) (q ^ 2) ≠ 0)
    (hy1 : qPochhammerInf (q ^ 2 * x) (q ^ 2) ≠ 0)
    (hy2 : qPochhammerInf (q ^ 2 * γ ^ 2 * x) (q ^ 2) ≠ 0)
    (hy3 : qPochhammerInf (q ^ 2 / γ ^ 2 * x) (q ^ 2) ≠ 0)
    (ha1 : qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ (-a)) (q ^ 2) ≠ 0)
    (ha2 : qPochhammerInf (q ^ 2 * γ ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) ≠ 0)
    (ha3 : qPochhammerInf (q ^ 2 / (γ ^ 2 * x) * (q ^ 2) ^ (-a)) (q ^ 2) ≠ 0)
    (ha4 : qPochhammerInf (q ^ 2 / x * (q ^ 2) ^ a) (q ^ 2) ≠ 0)
    (hc1 : qPochhammerInf (q ^ 2 * x * (q ^ 2) ^ (-c)) (q ^ 2) ≠ 0)
    (hc2 : qPochhammerInf (q ^ 2 * γ ^ 2 * x * (q ^ 2) ^ c) (q ^ 2) ≠ 0)
    (hc3 : qPochhammerInf (q ^ 2 / γ ^ 2 * x * (q ^ 2) ^ (-c)) (q ^ 2) ≠ 0)
    (hc4 : qPochhammerInf (q ^ 2 * x * (q ^ 2) ^ c) (q ^ 2) ≠ 0) :
    (∑' b : ℤ, kmV q γ x a b * kmS q γ b * kmV q γ x⁻¹ b c) =
      kmPhi q γ x * kmPhi q γ x⁻¹ * (if a = c then (kmS q γ a)⁻¹ else 0) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0; have hγ20 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  have hγq1 : qPochhammerInf (q ^ 2 * γ ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero hq2 fun k hk => hγ ((k + 1 : ℕ) : ℤ) (by
      rw [zpow_natCast, pow_succ']; linear_combination hk)
  have hγq2 : qPochhammerInf (q ^ 2 / γ ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero hq2 fun k hk => hγ (-((k + 1 : ℕ) : ℤ)) (by
      rw [zpow_neg, zpow_natCast]
      have h1 : q ^ 2 / γ ^ 2 * (q ^ 2) ^ k = (γ ^ 2 * ((q ^ 2) ^ (k + 1))⁻¹)⁻¹ := by
        field_simp [hγ20, hq20]; exact (pow_succ' _ _).symm
      rw [h1, inv_eq_one] at hk; exact hk)
  have hs := km_sum hq0 hq hγ0 (by simpa using hγ 0) hx0 (inv_ne_zero hx0)
    (by rwa [← mul_pow, mul_inv_cancel₀ hx0, one_pow, div_one]) a c hγq1 hγq2 hx1 hx2 hx3
    (by simpa [div_inv_eq_mul] using hy1) (by simpa [div_inv_eq_mul] using hy2)
    (by rwa [show q ^ 2 / (γ ^ 2 * x⁻¹) = q ^ 2 / γ ^ 2 * x by field_simp [hγ20, hx0]])
    (by simpa [mul_inv_cancel₀ hx0] using qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    (by simpa [mul_inv_cancel₀ hx0] using hγq1) (by simpa [mul_inv_cancel₀ hx0] using hγq2)
    ha1 ha2 ha3 ha4 (by simpa [div_inv_eq_mul] using hc1) (by simpa [div_inv_eq_mul] using hc2)
    (by rwa [show q ^ 2 / (γ ^ 2 * x⁻¹) * (q ^ 2) ^ (-c) = q ^ 2 / γ ^ 2 * x * (q ^ 2) ^ (-c) by
      field_simp [hγ20, hx0]]) (by simpa [div_inv_eq_mul] using hc4)
  rwa [mul_inv_cancel₀ hx0, kmPhi_one hq hγq1 hγq2, div_one, kmV_one hq0 hγ0 hγ a c] at hs

/-! ### $\kappa$ shift identity, central spin weight $\mathbf{z}_s$, and partition functions -/

/-- Shift identity for $\kappa(x, \gamma)$ at $\gamma = i$ (eq. 5.29):
$\kappa(x, i q^{1/2}) / \kappa(x, i) =
(-q^2 x, -q^2/x; q^2)_\infty / (-q x, -q^3/x; q^2)_\infty$. -/
theorem kmKappa_shift_at_I {q x : ℂ} (hq : ‖q‖ < 1)
    (h1 : qPochhammerInf (q * x) (q ^ 2) ≠ 0) (h3 : qPochhammerInf (q ^ 2 / x) (q ^ 2) ≠ 0) :
    kmKappaIQh q x / kmKappaI q x =
      (qPochhammerInf (q ^ 2 * Complex.I ^ 2 * x) (q ^ 2) *
          qPochhammerInf (q ^ 2 / (Complex.I ^ 2 * x)) (q ^ 2)) /
        (qPochhammerInf (q * x / Complex.I ^ 2) (q ^ 2) *
          qPochhammerInf (q ^ 3 * Complex.I ^ 2 / x) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  rw [kmKappaIQh_def, kmKappaI_def, Complex.I_sq, show q ^ 2 * x ^ 2 = (q * x) ^ 2 by ring,
    show q ^ 4 = (q ^ 2) ^ 2 by ring, show (q ^ 2) ^ 2 / x ^ 2 = (q ^ 2 / x) ^ 2 by ring,
    QCalculus.qPochhammerInf_sq_eq_mul_neg (q * x) hq2,
    QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2 / x) hq2]
  simp only [mul_neg_one, neg_mul, one_mul, div_neg, neg_div]
  rw [show -(q * x) = -q * x by ring, show -(q ^ 2 / x) = -q ^ 2 / x by ring]
  field_simp [h1, h3]

/-- Central spin partition function identity $\mathbf{z}_s = \kappa(1)^{-1} = \kappa(q)$ for
$\gamma = i$ (eq. 5.33). -/
theorem kmKappaI_one_inv {q : ℂ} (hq0 : q ≠ 0) : (kmKappaI q 1)⁻¹ = kmKappaI q q := by
  rw [kmKappaI_def, kmKappaI_def, inv_div]
  simp only [one_pow, mul_one, div_one, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
    show q ^ 4 / q ^ 2 = q ^ 2 by field_simp [hq0]]

/-- Central spin partition function identity $\mathbf{z}_s = \kappa(1)^{-1} = \kappa(q)$ for
$\gamma = i q^{1/2}$ (eq. 5.33). -/
theorem kmKappaIQh_one_inv {q : ℂ} (hq0 : q ≠ 0) : (kmKappaIQh q 1)⁻¹ = kmKappaIQh q q := by
  rw [kmKappaIQh_def, kmKappaIQh_def, inv_div]
  simp only [mul_one, div_one, show q * q = q ^ 2 by ring, show -(q ^ 2) * q = -(q ^ 3) by ring,
    show q ^ 2 / q = q by field_simp [hq0], show -(q ^ 3) / q = -(q ^ 2) by field_simp [hq0]]

private lemma norm_one_sub_pow_ge {r : ℂ} (hr : ‖r‖ < 1) (m : ℕ) :
    1 - ‖r‖ ≤ ‖1 - r ^ (m + 1)‖ := by
  have hle : ‖r ^ (m + 1)‖ ≤ ‖r‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg r) hr.le (Nat.succ_ne_zero m)
  linarith [norm_sub_norm_le (1 : ℂ) (r ^ (m + 1)), norm_one (α := ℂ)]

private lemma norm_one_add_pow_ge {r : ℂ} (hr : ‖r‖ < 1) (m : ℕ) :
    1 - ‖r‖ ≤ ‖1 + r ^ (m + 1)‖ := by
  have hle : ‖r ^ (m + 1)‖ ≤ ‖r‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg r) hr.le (Nat.succ_ne_zero m)
  have htr := norm_sub_norm_le (1 : ℂ) (-(r ^ (m + 1)))
  rw [sub_neg_eq_add, norm_neg, norm_one] at htr; linarith

private lemma summable_pow_div_one_sub {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun m : ℕ => w ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1))) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (((summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective
      (add_left_injective 1)).mul_left (1 - ‖q‖)⁻¹)).of_norm
  have hd1 : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
  rw [norm_div, norm_mul, norm_pow, Function.comp_apply, inv_mul_eq_div]
  refine div_le_div₀ (pow_nonneg (norm_nonneg w) _) le_rfl h1q ?_
  calc 1 - ‖q‖ = 1 * (1 - ‖q‖) := (one_mul _).symm
    _ ≤ ‖((m + 1 : ℕ) : ℂ)‖ * ‖1 - q ^ (m + 1)‖ :=
      mul_le_mul hd1 (norm_one_sub_pow_ge hq m) h1q.le (by positivity)

private lemma qPochhammerInf_eq_exp_neg_tsum' {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    qPochhammerInf w q =
      Complex.exp (-∑' m : ℕ, w ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1)))) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hwk_lt : ∀ k : ℕ, ‖w * q ^ k‖ < 1 := fun k => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hw
  have hhs_sh : ∀ k : ℕ, HasSum (fun m : ℕ => (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
      (-Complex.log (1 - w * q ^ k)) := fun k => by
    have hhs := Complex.hasSum_taylorSeries_neg_log (hwk_lt k)
    rw [← hasSum_nat_add_iff' 1] at hhs; simpa [Finset.sum_range_one] using hhs
  have hN : ∀ N : ℕ, qPochhammer w q N = Complex.exp (-∑' m : ℕ,
      w ^ (m + 1) * (1 - (q ^ (m + 1)) ^ N) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1)))) :=
        fun N => by
    rw [qPochhammer_def]
    have hlog : ∀ k : ℕ, 1 - w * q ^ k =
        Complex.exp (-∑' m : ℕ, (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := fun k => by
      rw [(hhs_sh k).tsum_eq, neg_neg, Complex.exp_log (sub_ne_zero.mpr fun h => by
        have := hwk_lt k; rw [← h, norm_one] at this; exact lt_irrefl 1 this)]
    simp_rw [hlog, ← Complex.exp_sum, Finset.sum_neg_distrib]; congr 2
    rw [← Summable.tsum_finsetSum (fun k _ => (hhs_sh k).summable)]
    refine tsum_congr fun m => ?_
    have hqm1 : q ^ (m + 1) ≠ 1 := fun h => by
      have : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      rw [h, norm_one] at this; exact lt_irrefl 1 this
    have hgeom : ∑ k ∈ Finset.range N, (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) =
        w ^ (m + 1) / ((m + 1 : ℕ) : ℂ) * ∑ k ∈ Finset.range N, (q ^ (m + 1)) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm k (m + 1), pow_mul]; ring
    rw [hgeom, geom_sum_eq hqm1]
    field_simp [sub_ne_zero.mpr hqm1, sub_ne_zero.mpr hqm1.symm,
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]; ring
  have hlim_sum : Filter.Tendsto (fun N : ℕ => ∑' m : ℕ,
      w ^ (m + 1) * (1 - (q ^ (m + 1)) ^ N) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1))))
      Filter.atTop (nhds (∑' m : ℕ, w ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1))))) := by
    refine tendsto_tsum_of_dominated_convergence
      (((summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective
        (add_left_injective 1)).mul_left (2 / (1 - ‖q‖))) (fun m => ?_)
      (Filter.Eventually.of_forall fun N m => ?_)
    · have hqm : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      simpa using ((tendsto_const_nhds (x := w ^ (m + 1))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqm))).div_const
        (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1)))
    · have hd1 : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
        rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
      have hnum : ‖1 - (q ^ (m + 1)) ^ N‖ ≤ 2 := by
        have hle : ‖(q ^ (m + 1)) ^ N‖ ≤ 1 := by
          rw [norm_pow,
            norm_pow]; exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
        linarith [norm_sub_le (1 : ℂ) ((q ^ (m + 1)) ^ N), norm_one (α := ℂ)]
      rw [norm_div, norm_mul, norm_mul, norm_pow, Function.comp_apply, div_mul_eq_mul_div]
      refine div_le_div₀ (by positivity) (by nlinarith [pow_nonneg (norm_nonneg w) (m + 1)]) h1q ?_
      calc 1 - ‖q‖ = 1 * (1 - ‖q‖) := (one_mul _).symm
        _ ≤ ‖((m + 1 : ℕ) : ℂ)‖ * ‖1 - q ^ (m + 1)‖ :=
          mul_le_mul hd1 (norm_one_sub_pow_ge hq m) h1q.le (by positivity)
  exact tendsto_nhds_unique (tendsto_qPochhammer hq w)
    (((Complex.continuous_exp.tendsto _).comp hlim_sum.neg).congr fun N => (hN N).symm)

/-- Convergence of the $\log \mathbf{z}(x)$ series for $\gamma = i$ (eq. 5.31a) when
$\lVert q \rVert < 1$, $\lVert q^2 x^2 \rVert < 1$, and $\lVert q^6 / x^2 \rVert < 1$. -/
theorem kmLogZI_summable {q x : ℂ} (hq : ‖q‖ < 1) (hx1 : ‖q ^ 2 * x ^ 2‖ < 1)
    (hx2 : ‖q ^ 6 / x ^ 2‖ < 1) :
    Summable fun m : ℕ =>
      q ^ (2 * (m + 1)) * (x ^ (2 * (m + 1)) - q ^ (4 * (m + 1)) / x ^ (2 * (m + 1))) /
        (((m + 1 : ℕ) : ℂ) * (1 - q ^ (4 * (m + 1))) * (1 + q ^ (2 * (m + 1)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq4 : ‖q ^ 4‖ < 1 := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact norm_sq_lt_one' hq2
  have h1q2 : 0 < 1 - ‖q ^ 2‖ := sub_pos.mpr hq2; have h1q4 : 0 < 1 - ‖q ^ 4‖ := sub_pos.mpr hq4
  have hdom : Summable fun m : ℕ =>
      (1 - ‖q ^ 4‖)⁻¹ * (1 - ‖q ^ 2‖)⁻¹ * (‖q ^ 2 * x ^ 2‖ ^ (m + 1) + ‖q ^ 6 / x ^ 2‖ ^ (m + 1)) :=
    (((summable_geometric_of_lt_one (norm_nonneg _) hx1).comp_injective (add_left_injective 1)).add
      ((summable_geometric_of_lt_one (norm_nonneg _) hx2).comp_injective
        (add_left_injective 1))).mul_left _
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom).of_norm
  have hnum : ‖q ^ (2 * (m + 1)) * (x ^ (2 * (m + 1)) - q ^ (4 * (m + 1)) / x ^ (2 * (m + 1)))‖ ≤
      ‖q ^ 2 * x ^ 2‖ ^ (m + 1) + ‖q ^ 6 / x ^ 2‖ ^ (m + 1) := by
    rw [mul_sub, mul_div_assoc', ← pow_add, show 2 * (m + 1) + 4 * (m + 1) = 6 * (m + 1) by ring,
      pow_mul q 2, pow_mul x 2, pow_mul q 6, ← mul_pow, ← div_pow]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, norm_pow])
  have hd1 : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
  have hden : (1 - ‖q ^ 4‖) * (1 - ‖q ^ 2‖) ≤
      ‖((m + 1 : ℕ) : ℂ) * (1 - q ^ (4 * (m + 1))) * (1 + q ^ (2 * (m + 1)))‖ := by
    rw [norm_mul, norm_mul, pow_mul q 4, pow_mul q 2]
    calc (1 - ‖q ^ 4‖) * (1 - ‖q ^ 2‖) = 1 * (1 - ‖q ^ 4‖) * (1 - ‖q ^ 2‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hd1 (norm_one_sub_pow_ge hq4 m) h1q4.le (by positivity))
        (norm_one_add_pow_ge hq2 m) h1q2.le (by positivity)
  rw [norm_div]
  calc _ ≤ (‖q ^ 2 * x ^ 2‖ ^ (m + 1) + ‖q ^ 6 / x ^ 2‖ ^ (m + 1)) /
        ((1 - ‖q ^ 4‖) * (1 - ‖q ^ 2‖)) := div_le_div₀ (by positivity) hnum (mul_pos h1q4 h1q2) hden
    _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring

/-- Convergence of the $\log \mathbf{z}(x)$ series for $\gamma = i q^{\pm 1/2}$ (eq. 5.31b) when
$\lVert q \rVert < 1$, $\lVert q x \rVert < 1$, and $\lVert q^3 / x \rVert < 1$. -/
theorem kmLogZIQh_summable {q x : ℂ} (hq : ‖q‖ < 1) (hx1 : ‖q * x‖ < 1) (hx2 : ‖q ^ 3 / x‖ < 1) :
    Summable fun m : ℕ =>
      (q ^ (m + 1) + (-(q ^ 2)) ^ (m + 1)) /
        (((m + 1 : ℕ) : ℂ) * (1 - q ^ (2 * (m + 1))) * (1 + q ^ (m + 1))) *
        (x ^ (m + 1) - q ^ (2 * (m + 1)) / x ^ (m + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq; have h1q2 : 0 < 1 - ‖q ^ 2‖ := sub_pos.mpr hq2
  have hdom : Summable fun m : ℕ =>
      (2 * (1 - ‖q ^ 2‖)⁻¹ * (1 - ‖q‖)⁻¹) * (‖q * x‖ ^ (m + 1) + ‖q ^ 3 / x‖ ^ (m + 1)) :=
    (((summable_geometric_of_lt_one (norm_nonneg _) hx1).comp_injective (add_left_injective 1)).add
      ((summable_geometric_of_lt_one (norm_nonneg _) hx2).comp_injective
        (add_left_injective 1))).mul_left _
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom).of_norm
  have hnum : ‖(q ^ (m + 1) + (-(q ^ 2)) ^ (m + 1)) * (x ^ (m + 1) - q ^ (2 * (m + 1)) / x ^ (m +
    1))‖ ≤
      2 * (‖q * x‖ ^ (m + 1) + ‖q ^ 3 / x‖ ^ (m + 1)) := by
    have hq2le : ‖(-(q ^ 2)) ^ (m + 1)‖ ≤ ‖q‖ ^ (m + 1) := by
      rw [norm_pow, norm_neg, norm_pow, ← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have h1 : ‖q ^ (m + 1) + (-(q ^ 2)) ^ (m + 1)‖ ≤ 2 * ‖q‖ ^ (m + 1) := by
      linarith [norm_add_le (q ^ (m + 1)) ((-(q ^ 2)) ^ (m + 1)), norm_pow q (m + 1)]
    have h2 : ‖x ^ (m + 1) - q ^ (2 * (m + 1)) / x ^ (m + 1)‖ ≤
        ‖x‖ ^ (m + 1) + ‖q ^ 2 / x‖ ^ (m + 1) := by
      rw [pow_mul q 2, ← div_pow]; exact (norm_sub_le _ _).trans (by rw [norm_pow, norm_pow])
    rw [norm_mul]
    calc _ ≤ (2 * ‖q‖ ^ (m + 1)) * (‖x‖ ^ (m + 1) + ‖q ^ 2 / x‖ ^ (m + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 * ((‖q‖ * ‖x‖) ^ (m + 1) + (‖q‖ * ‖q ^ 2 / x‖) ^ (m + 1)) := by
        rw [mul_pow, mul_pow]; ring
      _ = 2 * (‖q * x‖ ^ (m + 1) + ‖q ^ 3 / x‖ ^ (m + 1)) := by
          rw [← norm_mul, ← norm_mul, mul_div_assoc', show q * q ^ 2 = q ^ 3 by ring]
  have hd1 : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
  have hden : (1 - ‖q ^ 2‖) * (1 - ‖q‖) ≤
      ‖((m + 1 : ℕ) : ℂ) * (1 - q ^ (2 * (m + 1))) * (1 + q ^ (m + 1))‖ := by
    rw [norm_mul, norm_mul, pow_mul q 2]
    calc (1 - ‖q ^ 2‖) * (1 - ‖q‖) = 1 * (1 - ‖q ^ 2‖) * (1 - ‖q‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hd1 (norm_one_sub_pow_ge hq2 m) h1q2.le (by positivity))
        (norm_one_add_pow_ge hq m) h1q.le (by positivity)
  rw [div_mul_eq_mul_div, norm_div]
  calc _ ≤ (2 * (‖q * x‖ ^ (m + 1) + ‖q ^ 3 / x‖ ^ (m + 1))) /
        ((1 - ‖q ^ 2‖) * (1 - ‖q‖)) := div_le_div₀ (by positivity) hnum (mul_pos h1q2 h1q) hden
    _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring

/-- Partition function inversion $\mathbf{z}(x) \mathbf{z}(q^2 / x) = 1$ for $\gamma = i$
(eq. 5.30). -/
theorem kmZI_inv {q : ℂ} (hq0 : q ≠ 0) (x : ℂ) : kmZI q x * kmZI q (q ^ 2 / x) = 1 := by
  rw [kmZI_def, kmZI_def, ← Complex.exp_add]
  have hneg : kmLogZI q (q ^ 2 / x) = -kmLogZI q x := by
    rw [kmLogZI_def, kmLogZI_def, neg_neg, ← tsum_neg]; refine tsum_congr fun m => ?_
    rw [div_pow, ← pow_mul, show 2 * (2 * (m + 1)) = 4 * (m + 1) by ring,
      div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hq0)]; ring
  rw [hneg, add_neg_cancel, Complex.exp_zero]

/-- Partition function inversion $\mathbf{z}(x) \mathbf{z}(q^2 / x) = 1$ for
$\gamma = i q^{\pm 1/2}$ (eq. 5.30). -/
theorem kmZIQh_inv {q : ℂ} (hq0 : q ≠ 0) (x : ℂ) : kmZIQh q x * kmZIQh q (q ^ 2 / x) = 1 := by
  rw [kmZIQh_def, kmZIQh_def, ← Complex.exp_add]
  have hneg : kmLogZIQh q (q ^ 2 / x) = -kmLogZIQh q x := by
    rw [kmLogZIQh_def, kmLogZIQh_def, neg_neg, ← tsum_neg]; refine tsum_congr fun m => ?_
    rw [div_pow, ← pow_mul, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hq0)]; ring
  rw [hneg, add_neg_cancel, Complex.exp_zero]

/-- Functional ratio equation $\mathbf{z}(x) / \mathbf{z}(q / x) = \kappa(x)$ for $\gamma = i$
(eq. 5.30). -/
theorem kmZI_ratio {q x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (h1 : ‖q ^ 2 * x ^ 2‖ < 1) (h2 : ‖q ^ 4 / x ^ 2‖ < 1) :
    kmZI q x / kmZI q (q / x) = kmKappaI q x := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have hq4 : ‖q ^ 4‖ < 1 := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact norm_sq_lt_one' hq2
  have hs1 := kmLogZI_summable hq h1 (by
    rw [show q ^ 6 / x ^ 2 = q ^ 2 * (q ^ 4 / x ^ 2) by ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans_lt h2)
  have hs2 := kmLogZI_summable hq
    (by rwa [show q ^ 2 * (q / x) ^ 2 = q ^ 4 / x ^ 2 by field_simp [hx0]])
    (by rw [show q ^ 6 / (q / x) ^ 2 = q ^ 2 * (q ^ 2 * x ^ 2) by field_simp [hq0, hx0], norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans_lt h1)
  have hp1 := summable_pow_div_one_sub hq4 h1; have hp2 := summable_pow_div_one_sub hq4 h2
  rw [kmZI_def, kmZI_def, ← Complex.exp_sub, kmKappaI_def,
    qPochhammerInf_eq_exp_neg_tsum' hq4 h1, qPochhammerInf_eq_exp_neg_tsum' hq4 h2,
    ← Complex.exp_sub]; congr 1
  rw [kmLogZI_def, kmLogZI_def, neg_sub_neg, neg_sub_neg, ← hs2.tsum_sub hs1, ← hp2.tsum_sub hp1]
  refine tsum_congr fun m => ?_
  have h1p : 1 + q ^ (2 * (m + 1)) ≠ 0 := norm_pos_iff.mp <|
    lt_of_lt_of_le (sub_pos.mpr hq2) (by rw [pow_mul q 2]; exact norm_one_add_pow_ge hq2 m)
  have h1m : 1 - q ^ (4 * (m + 1)) ≠ 0 := norm_pos_iff.mp <|
    lt_of_lt_of_le (sub_pos.mpr hq4) (by rw [pow_mul q 4]; exact norm_one_sub_pow_ge hq4 m)
  rw [div_pow, div_div_eq_mul_div, mul_pow, div_pow, ← pow_mul q 2, ← pow_mul x 2, ← pow_mul q 4,
    show q ^ (4 * (m + 1)) = q ^ (2 * (m + 1)) * q ^ (2 * (m + 1)) by rw [← pow_add]; congr 1; ring]
  field_simp [h1p, h1m, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), pow_ne_zero _ hq0,
    pow_ne_zero _ hx0]; ring

/-- Functional ratio equation $\mathbf{z}(x) / \mathbf{z}(q / x) = \kappa(x)$ for
$\gamma = i q^{\pm 1/2}$ (eq. 5.30). -/
theorem kmZIQh_ratio {q x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (h1 : ‖q * x‖ < 1) (h2 : ‖q ^ 2 / x‖ < 1) :
    kmZIQh q x / kmZIQh q (q / x) = kmKappaIQh q x := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one' hq
  have h1' : ‖-(q ^ 2) * x‖ < 1 := by
    rw [show -(q ^ 2) * x = -q * (q * x) by ring, norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt h1
  have h2' : ‖-(q ^ 3) / x‖ < 1 := by
    rw [show -(q ^ 3) / x = -q * (q ^ 2 / x) by ring, norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt h2
  have hs1 := kmLogZIQh_summable hq h1 (by simpa [neg_div, norm_neg] using h2')
  have hs2 := kmLogZIQh_summable hq (by rwa [mul_div_assoc', ← sq]) (by
    rw [show q ^ 3 / (q / x) = q * (q * x) by field_simp [hq0, hx0], norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt h1)
  have hp1 := summable_pow_div_one_sub hq2 h1; have hp1' := summable_pow_div_one_sub hq2 h1'
  have hp2 := summable_pow_div_one_sub hq2 h2; have hp2' := summable_pow_div_one_sub hq2 h2'
  rw [kmZIQh_def, kmZIQh_def, ← Complex.exp_sub, kmKappaIQh_def,
    qPochhammerInf_eq_exp_neg_tsum' hq2 h1, qPochhammerInf_eq_exp_neg_tsum' hq2 h1',
    qPochhammerInf_eq_exp_neg_tsum' hq2 h2, qPochhammerInf_eq_exp_neg_tsum' hq2 h2',
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]; congr 1
  have hrhs : (-∑' m : ℕ, (q * x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1))) +
        -∑' m : ℕ, (-(q ^ 2) * x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1)))) -
      (-∑' m : ℕ, (q ^ 2 / x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1))) +
        -∑' m : ℕ, (-(q ^ 3) / x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1)))) =
      ∑' m : ℕ, (((q ^ 2 / x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1))) +
        (-(q ^ 3) / x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1)))) -
      ((q * x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1))) +
        (-(q ^ 2) * x) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q ^ 2) ^ (m + 1))))) := by
    rw [(hp2.add hp2').tsum_sub (hp1.add hp1'), hp2.tsum_add hp2', hp1.tsum_add hp1']; ring
  rw [kmLogZIQh_def, kmLogZIQh_def, neg_sub_neg, ← hs2.tsum_sub hs1, hrhs]
  refine tsum_congr fun m => ?_
  have h1p : 1 + q ^ (m + 1) ≠ 0 := norm_pos_iff.mp <|
    lt_of_lt_of_le (sub_pos.mpr hq) (norm_one_add_pow_ge hq m)
  have h1m : 1 - q ^ (2 * (m + 1)) ≠ 0 := norm_pos_iff.mp <|
    lt_of_lt_of_le (sub_pos.mpr hq2) (by rw [pow_mul q 2]; exact norm_one_sub_pow_ge hq2 m)
  rw [div_pow, div_div_eq_mul_div, mul_pow, mul_pow, div_pow, div_pow, ← pow_mul q 2,
    show -(q ^ 3) = -(q ^ 2) * q by ring, mul_pow (-(q ^ 2)) q,
    show q ^ (2 * (m + 1)) = q ^ (m + 1) * q ^ (m + 1) by rw [← pow_add]; congr 1; ring]
  field_simp [h1p, h1m, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), pow_ne_zero _ hq0,
    pow_ne_zero _ hx0]; ring


end Papers.arxiv_2508_12537
