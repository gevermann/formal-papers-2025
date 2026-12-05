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

public import Papers.arxiv_2508_12537.KashiwaraMiwaSTR

/-!
# Rational Kashiwara–Miwa Star-Triangle Relations: Main Theorems (Section 5.5)

Main theorems establishing the Star-Triangle relation (eq. 5.28) for the rational Kashiwara–Miwa
model at $\gamma = i$ and $\gamma^2 = -q$ for all integer spins $a, b, c \in \mathbb{Z}$, together
with unconditional non-vacuity witnesses, from Section 5.5 of Sergey Sergeev, *On algebraic
structures underlying the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

private lemma norm_sq_lt_one_m {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma norm_ne_zpow_of_between {r : ℝ} {w : ℂ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlo : r < ‖w‖) (hhi : ‖w‖ < 1) (n : ℤ) : ‖w‖ ≠ r ^ n := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => rw [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero]; exact hhi.ne
    | succ k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      have hle : r ^ (k + 1) ≤ r := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
      exact (hle.trans_lt hlo).ne'
  | negSucc m =>
    rw [zpow_negSucc]
    have hge : 1 ≤ (r ^ (m + 1))⁻¹ :=
      (one_le_inv₀ (pow_pos hr0 _)).mpr (pow_le_one₀ hr0.le hr1.le)
    exact (hhi.trans_le hge).ne

private lemma sub_ne_zero_of_norm_ne {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) : a - b ≠ 0 :=
  fun hab => h (by rw [sub_eq_zero.mp hab])

private noncomputable def kmSTRDiff (qh γ x y z C : ℂ) (p a b c : ℤ) : ℂ :=
  kmSTRL qh γ x y z p a b c -
    C * kmVExt qh γ (qh ^ 2 / x) b c * kmVExt qh γ (qh ^ 2 / y) a c *
      kmVExt qh γ (qh ^ 2 / z) a b

private lemma kmSTRDiff_shift2 (qh γ x y z C : ℂ) (p a b c : ℤ) :
    kmSTRDiff qh γ x y z C (p + 2) a b c = kmSTRDiff qh γ x y z C p a b c := by
  dsimp only [kmSTRDiff]; rw [kmSTRL_shift2]

private lemma kmSTRDiff_shift_sub2 (qh γ x y z C : ℂ) (p a b c : ℤ) :
    kmSTRDiff qh γ x y z C (p - 2) a b c = kmSTRDiff qh γ x y z C p a b c := by
  have h := kmSTRDiff_shift2 qh γ x y z C (p - 2) a b c
  rw [sub_add_cancel] at h; exact h.symm

private lemma kmSTRDiff_swap_xy (qh γ x y z C : ℂ) (p a b c : ℤ) :
    kmSTRDiff qh γ y x z C p b a c = kmSTRDiff qh γ x y z C p a b c := by
  dsimp only [kmSTRDiff]
  rw [kmSTRL_swap_xy, kmVExt_symm qh γ (qh ^ 2 / z) b a]; ring

private lemma kmSTRDiff_swap_yz (qh γ x y z C : ℂ) (p a b c : ℤ) :
    kmSTRDiff qh γ x z y C p a c b = kmSTRDiff qh γ x y z C p a b c := by
  dsimp only [kmSTRDiff]
  have hL : kmSTRL qh γ x z y p a c b = kmSTRL qh γ x y z p a b c := by
    rw [kmSTRL_def, kmSTRL_def]; refine tsum_congr fun d => ?_; ring
  rw [hL, kmVExt_symm qh γ (qh ^ 2 / x) c b]; ring

private lemma kmSTRDiff_diffeq {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (C : ℂ) (p a b c : ℤ) :
    let q := qh ^ 2; let ξ : ℤ → ℂ := fun k => γ * q ^ k
    let D := kmSTRDiff qh γ x y z C
    qBracket (ξ b) * x * (((ξ a)⁻¹ - q * y * ξ c) * D p (a + 1) b (c + 1) -
        (ξ a - q * y * ξ c) * D p (a - 1) b (c + 1)) =
      -qBracket (ξ a) * q * ((ξ c - x * ξ b) * D (p + 1) a (b + 1) c -
        (ξ c - x * (ξ b)⁻¹) * D (p + 1) a (b - 1) c) ∧
    qBracket (ξ b) * ((1 - q * y * ξ c * ξ a) * D p (a + 1) b (c + 1) -
        (1 - q * y * ξ c * (ξ a)⁻¹) * D p (a - 1) b (c + 1)) =
      qBracket (ξ a) * y * ((x - ξ c * (ξ b)⁻¹) * D (p + 1) a (b + 1) c -
        (x - ξ c * ξ b) * D (p + 1) a (b - 1) c) := by
  obtain ⟨hl1, hl2⟩ := kmSTR_lhs_diffeq hqh0 hqh hγ0 hx hy hz hxyz p a b c
  obtain ⟨hr1, hr2⟩ := kmSTR_rhs_diffeq hqh0 hqh hγ0 hx hy hz hxyz C a b c
  exact ⟨by dsimp only [kmSTRDiff]; linear_combination hl1 - hr1,
    by dsimp only [kmSTRDiff]; linear_combination hl2 - hr2⟩

private lemma kmSTRDiff_step_iff {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (hqB : ∀ k : ℤ, qBracket (γ * (qh ^ 2) ^ k) ≠ 0)
    (hγn : ∃ s : ℤ, ‖γ ^ 2‖ = ‖qh ^ 2‖ ^ s) (C : ℂ) (p a b c : ℤ) :
    (kmSTRDiff qh γ x y z C p (a + 1) b (c + 1) = 0 ∧
        kmSTRDiff qh γ x y z C p (a - 1) b (c + 1) = 0) ↔
      (kmSTRDiff qh γ x y z C (p + 1) a (b + 1) c = 0 ∧
        kmSTRDiff qh γ x y z C (p + 1) a (b - 1) c = 0) := by
  set q := qh ^ 2; set ξ : ℤ → ℂ := fun k => γ * q ^ k
  set D := kmSTRDiff qh γ x y z C
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  obtain ⟨hx0, hy0, _, hq, hqx, hqy, _⟩ := km_st_bounds hq0 hx hy hz hxyz
  obtain ⟨s, hs⟩ := hγn
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hξn2 : ∀ m n : ℤ, ‖ξ m * ξ n‖ = ‖q‖ ^ (s + m + n) := fun m n => by
    dsimp only [ξ]
    rw [show γ * q ^ m * (γ * q ^ n) = γ ^ 2 * q ^ (m + n) by rw [zpow_add₀ hq0]; ring,
      norm_mul, hs, norm_zpow, ← zpow_add₀ hqpos.ne']; congr 1; ring
  have hξni : ∀ m n : ℤ, ‖ξ m * (ξ n)⁻¹‖ = ‖q‖ ^ (m - n) := fun m n => by
    dsimp only [ξ]
    rw [mul_inv, show γ * q ^ m * (γ⁻¹ * (q ^ n)⁻¹) = (γ * γ⁻¹) * q ^ (m - n) by
        rw [zpow_sub₀ hq0, div_eq_mul_inv]; ring,
      mul_inv_cancel₀ hγ0, one_mul, norm_zpow]
  have hA1 : 1 - q * y * ξ c * ξ a ≠ 0 := by
    refine sub_ne_zero_of_norm_ne fun h => ?_
    rw [norm_one, mul_assoc (q * y), norm_mul, norm_mul, hξn2 c a,
      show ‖q‖ * ‖y‖ * ‖q‖ ^ (s + c + a) = ‖y‖ * ‖q‖ ^ (1 + s + c + a) by
        rw [show (1 : ℤ) + s + c + a = (s + c + a) + 1 by ring, zpow_add_one₀ hqpos.ne']; ring] at h
    have heq : ‖y‖ = ‖q‖ ^ (-(1 + s + c + a)) := by
      rw [zpow_neg, eq_inv_of_mul_eq_one_left h.symm]
    exact norm_ne_zpow_of_between hqpos hq hqy hy (-(1 + s + c + a)) heq
  have hA2 : 1 - q * y * ξ c * (ξ a)⁻¹ ≠ 0 := by
    refine sub_ne_zero_of_norm_ne fun h => ?_
    rw [norm_one, mul_assoc (q * y), norm_mul, norm_mul, hξni c a,
      show ‖q‖ * ‖y‖ * ‖q‖ ^ (c - a) = ‖y‖ * ‖q‖ ^ (1 + c - a) by
        rw [show (1 : ℤ) + c - a = (c - a) + 1 by ring, zpow_add_one₀ hqpos.ne']; ring] at h
    have heq : ‖y‖ = ‖q‖ ^ (-(1 + c - a)) := by
      rw [zpow_neg, eq_inv_of_mul_eq_one_left h.symm]
    exact norm_ne_zpow_of_between hqpos hq hqy hy (-(1 + c - a)) heq
  have hB1 : x - ξ c * ξ b ≠ 0 :=
    sub_ne_zero_of_norm_ne (by rw [hξn2 c b]; exact norm_ne_zpow_of_between hqpos hq hqx hx _)
  have hB2 : x - ξ c * (ξ b)⁻¹ ≠ 0 :=
    sub_ne_zero_of_norm_ne (by rw [hξni c b]; exact norm_ne_zpow_of_between hqpos hq hqx hx _)
  obtain ⟨he1, he2⟩ := kmSTRDiff_diffeq hqh0 hqh hγ0 hx hy hz hxyz C p a b c
  have hξa0 : ξ a ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero a hq0)
  have hξb0 : ξ b ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero b hq0)
  have hqBa : qBracket (ξ a) ≠ 0 := hqB a
  have hqBb : qBracket (ξ b) ≠ 0 := hqB b
  have hdetA : qBracket (ξ a) * (1 - q * y * ξ c * ξ a) * (1 - q * y * ξ c * (ξ a)⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hqBa hA1) hA2
  have hdetB : qBracket (ξ b) * (x - ξ c * ξ b) * (x - ξ c * (ξ b)⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hqBb hB1) hB2
  constructor
  · rintro ⟨hL1, hL2⟩
    dsimp only [D] at hL1 hL2
    rw [hL1, hL2, mul_zero, mul_zero, sub_self, mul_zero] at he1 he2
    have hr1 : (ξ c - x * ξ b) * D (p + 1) a (b + 1) c -
        (ξ c - x * (ξ b)⁻¹) * D (p + 1) a (b - 1) c = 0 :=
      (mul_eq_zero.mp he1.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hqBa) hq0)
    have hr2 : (x - ξ c * (ξ b)⁻¹) * D (p + 1) a (b + 1) c -
        (x - ξ c * ξ b) * D (p + 1) a (b - 1) c = 0 :=
      (mul_eq_zero.mp he2.symm).resolve_left (mul_ne_zero hqBa hy0)
    have hhi : ξ b * (ξ b)⁻¹ = 1 := mul_inv_cancel₀ hξb0
    have hD1 : qBracket (ξ b) * (x - ξ c * ξ b) * (x - ξ c * (ξ b)⁻¹) *
        D (p + 1) a (b + 1) c = 0 := by
      rw [qBracket_def]
      linear_combination -(x - ξ c * ξ b) * hr1 + (ξ c - x * (ξ b)⁻¹) * hr2 +
        (ξ c ^ 2 * D (p + 1) a (b + 1) c) * (ξ b - (ξ b)⁻¹) * hhi
    have hD2 : qBracket (ξ b) * (x - ξ c * ξ b) * (x - ξ c * (ξ b)⁻¹) *
        D (p + 1) a (b - 1) c = 0 := by
      rw [qBracket_def]
      linear_combination -(x - ξ c * (ξ b)⁻¹) * hr1 + (ξ c - x * ξ b) * hr2 +
        (ξ c ^ 2 * D (p + 1) a (b - 1) c) * (ξ b - (ξ b)⁻¹) * hhi
    exact ⟨(mul_eq_zero.mp hD1).resolve_left hdetB, (mul_eq_zero.mp hD2).resolve_left hdetB⟩
  · rintro ⟨hR1, hR2⟩
    dsimp only [D] at hR1 hR2
    rw [hR1, hR2, mul_zero, mul_zero, sub_self, mul_zero] at he1 he2
    have hl1 : ((ξ a)⁻¹ - q * y * ξ c) * D p (a + 1) b (c + 1) -
        (ξ a - q * y * ξ c) * D p (a - 1) b (c + 1) = 0 :=
      (mul_eq_zero.mp he1).resolve_left (mul_ne_zero hqBb hx0)
    have hl2 : (1 - q * y * ξ c * ξ a) * D p (a + 1) b (c + 1) -
        (1 - q * y * ξ c * (ξ a)⁻¹) * D p (a - 1) b (c + 1) = 0 :=
      (mul_eq_zero.mp he2).resolve_left hqBb
    have hhi : ξ a * (ξ a)⁻¹ = 1 := mul_inv_cancel₀ hξa0
    have hD1 : qBracket (ξ a) * (1 - q * y * ξ c * ξ a) * (1 - q * y * ξ c * (ξ a)⁻¹) *
        D p (a + 1) b (c + 1) = 0 := by
      rw [qBracket_def]
      linear_combination -(1 - q * y * ξ c * (ξ a)⁻¹) * hl1 + (ξ a - q * y * ξ c) * hl2 +
        ((q * y * ξ c) ^ 2 * D p (a + 1) b (c + 1)) * (ξ a - (ξ a)⁻¹) * hhi
    have hD2 : qBracket (ξ a) * (1 - q * y * ξ c * ξ a) * (1 - q * y * ξ c * (ξ a)⁻¹) *
        D p (a - 1) b (c + 1) = 0 := by
      rw [qBracket_def]
      linear_combination -(1 - q * y * ξ c * ξ a) * hl1 + ((ξ a)⁻¹ - q * y * ξ c) * hl2 +
        ((q * y * ξ c) ^ 2 * D p (a - 1) b (c + 1)) * (ξ a - (ξ a)⁻¹) * hhi
    exact ⟨(mul_eq_zero.mp hD1).resolve_left hdetA, (mul_eq_zero.mp hD2).resolve_left hdetA⟩

private lemma lattice3d_nonaxis_pos (D : ℤ → ℤ → ℤ → ℤ → ℂ) (M : ℕ)
    (step_xy_z : ∀ p a b c, (D p (a + 1) b (c + 1) = 0 ∧ D p (a - 1) b (c + 1) = 0) ↔
      (D (p + 1) a (b + 1) c = 0 ∧ D (p + 1) a (b - 1) c = 0))
    (step_yx_z : ∀ p a b c, (D p a (b + 1) (c + 1) = 0 ∧ D p a (b - 1) (c + 1) = 0) ↔
      (D (p + 1) (a + 1) b c = 0 ∧ D (p + 1) (a - 1) b c = 0))
    (step_xz_y : ∀ p a b c, (D p (a + 1) (b + 1) c = 0 ∧ D p (a - 1) (b + 1) c = 0) ↔
      (D (p + 1) a b (c + 1) = 0 ∧ D (p + 1) a b (c - 1) = 0))
    (step_zx_y : ∀ p a b c, (D p a (b + 1) (c + 1) = 0 ∧ D p a (b + 1) (c - 1) = 0) ↔
      (D (p + 1) (a + 1) b c = 0 ∧ D (p + 1) (a - 1) b c = 0))
    (step_yz_x : ∀ p a b c, (D p (a + 1) (b + 1) c = 0 ∧ D p (a + 1) (b - 1) c = 0) ↔
      (D (p + 1) a b (c + 1) = 0 ∧ D (p + 1) a b (c - 1) = 0))
    (step_zy_x : ∀ p a b c, (D p (a + 1) b (c + 1) = 0 ∧ D p (a + 1) b (c - 1) = 0) ↔
      (D (p + 1) a (b + 1) c = 0 ∧ D (p + 1) a (b - 1) c = 0))
    (ihM : ∀ p a b c : ℤ, (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
      a.natAbs + b.natAbs + c.natAbs ≤ M → D p a b c = 0)
    (p a b c : ℤ) (ha : (2 : ℤ) ∣ a + p) (hb : (2 : ℤ) ∣ b + p) (hc : (2 : ℤ) ∣ c + p)
    (hsum : a.natAbs + b.natAbs + c.natAbs = M + 1)
    (hcond : (1 ≤ c ∧ a ≠ 0) ∨ (1 ≤ c ∧ b ≠ 0) ∨ (1 ≤ b ∧ a ≠ 0) ∨ (1 ≤ b ∧ c ≠ 0) ∨
      (1 ≤ a ∧ b ≠ 0) ∨ (1 ≤ a ∧ c ≠ 0)) : D p a b c = 0 := by
  rcases hcond with ⟨hc1, ha0⟩ | ⟨hc1, hb0⟩ | ⟨hb1, ha0⟩ | ⟨hb1, hc0⟩ |
    ⟨ha1, hb0⟩ | ⟨ha1, hc0⟩
  · by_cases ha1 : 1 ≤ a
    · have h := (step_xy_z p (a - 1) b (c - 1)).mpr
        ⟨ihM (p + 1) (a - 1) (b + 1) (c - 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [sub_add_cancel] using h.1
    · have h := (step_xy_z p (a + 1) b (c - 1)).mpr
        ⟨ihM (p + 1) (a + 1) (b + 1) (c - 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a + 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [add_sub_cancel_right, sub_add_cancel] using h.2
  · by_cases hb1 : 1 ≤ b
    · have h := (step_yx_z p a (b - 1) (c - 1)).mpr
        ⟨ihM (p + 1) (a + 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [sub_add_cancel] using h.1
    · have h := (step_yx_z p a (b + 1) (c - 1)).mpr
        ⟨ihM (p + 1) (a + 1) (b + 1) (c - 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b + 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [add_sub_cancel_right, sub_add_cancel] using h.2
  · by_cases ha1 : 1 ≤ a
    · have h := (step_xz_y p (a - 1) (b - 1) c).mpr
        ⟨ihM (p + 1) (a - 1) (b - 1) (c + 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [sub_add_cancel] using h.1
    · have h := (step_xz_y p (a + 1) (b - 1) c).mpr
        ⟨ihM (p + 1) (a + 1) (b - 1) (c + 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a + 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [add_sub_cancel_right, sub_add_cancel] using h.2
  · by_cases hc1 : 1 ≤ c
    · have h := (step_zx_y p a (b - 1) (c - 1)).mpr
        ⟨ihM (p + 1) (a + 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [sub_add_cancel] using h.1
    · have h := (step_zx_y p a (b - 1) (c + 1)).mpr
        ⟨ihM (p + 1) (a + 1) (b - 1) (c + 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c + 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [add_sub_cancel_right, sub_add_cancel] using h.2
  · by_cases hb1 : 1 ≤ b
    · have h := (step_yz_x p (a - 1) (b - 1) c).mpr
        ⟨ihM (p + 1) (a - 1) (b - 1) (c + 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [sub_add_cancel] using h.1
    · have h := (step_yz_x p (a - 1) (b + 1) c).mpr
        ⟨ihM (p + 1) (a - 1) (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b + 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [add_sub_cancel_right, sub_add_cancel] using h.2
  · by_cases hc1 : 1 ≤ c
    · have h := (step_zy_x p (a - 1) b (c - 1)).mpr
        ⟨ihM (p + 1) (a - 1) (b + 1) (c - 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c - 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [sub_add_cancel] using h.1
    · have h := (step_zy_x p (a - 1) b (c + 1)).mpr
        ⟨ihM (p + 1) (a - 1) (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega),
         ihM (p + 1) (a - 1) (b - 1) (c + 1) (by omega) (by omega) (by omega) (by omega)⟩
      simpa [add_sub_cancel_right, sub_add_cancel] using h.2

private lemma kmSTRDiff_eq_zero_of_ball2 {qh γ x y z : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ0 : γ ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (hqB : ∀ k : ℤ, qBracket (γ * (qh ^ 2) ^ k) ≠ 0)
    (hγn : ∃ s : ℤ, ‖γ ^ 2‖ = ‖qh ^ 2‖ ^ s) (C : ℂ)
    (hball2 : ∀ p a b c : ℤ, (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
      a.natAbs + b.natAbs + c.natAbs ≤ 2 → kmSTRDiff qh γ x y z C p a b c = 0)
    (hrefl : (∀ p a b c : ℤ, (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
        kmSTRDiff qh γ x y z C p (-a) (-b) (-c) = kmSTRDiff qh γ x y z C p a b c) ∨
      (∀ p a b c : ℤ, (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
        kmSTRDiff qh γ x y z C (1 - p) (-1 - a) (-1 - b) (-1 - c) =
          -kmSTRDiff qh γ x y z C p a b c)) :
    ∀ p a b c : ℤ, (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
      kmSTRDiff qh γ x y z C p a b c = 0 := by
  set D := kmSTRDiff qh γ x y z C
  have hxy : y * x * z = qh ^ 2 := by linear_combination hxyz
  have hxz : x * z * y = qh ^ 2 := by linear_combination hxyz
  have hzy : z * y * x = qh ^ 2 := by linear_combination hxyz
  have hyzx : y * z * x = qh ^ 2 := by linear_combination hxyz
  have hzxy : z * x * y = qh ^ 2 := by linear_combination hxyz
  have step_xy_z : ∀ p a b c, (D p (a + 1) b (c + 1) = 0 ∧ D p (a - 1) b (c + 1) = 0) ↔
      (D (p + 1) a (b + 1) c = 0 ∧ D (p + 1) a (b - 1) c = 0) :=
    fun p a b c => kmSTRDiff_step_iff hqh0 hqh hγ0 hx hy hz hxyz hqB hγn C p a b c
  have step_yx_z : ∀ p a b c, (D p a (b + 1) (c + 1) = 0 ∧ D p a (b - 1) (c + 1) = 0) ↔
      (D (p + 1) (a + 1) b c = 0 ∧ D (p + 1) (a - 1) b c = 0) := fun p a b c => by
    have h := kmSTRDiff_step_iff hqh0 hqh hγ0 hy hx hz hxy hqB hγn C p b a c
    simpa only [kmSTRDiff_swap_xy] using h
  have step_xz_y : ∀ p a b c, (D p (a + 1) (b + 1) c = 0 ∧ D p (a - 1) (b + 1) c = 0) ↔
      (D (p + 1) a b (c + 1) = 0 ∧ D (p + 1) a b (c - 1) = 0) := fun p a b c => by
    have h := kmSTRDiff_step_iff hqh0 hqh hγ0 hx hz hy hxz hqB hγn C p a c b
    simpa only [kmSTRDiff_swap_yz] using h
  have step_zx_y : ∀ p a b c, (D p a (b + 1) (c + 1) = 0 ∧ D p a (b + 1) (c - 1) = 0) ↔
      (D (p + 1) (a + 1) b c = 0 ∧ D (p + 1) (a - 1) b c = 0) := fun p a b c => by
    have h := kmSTRDiff_step_iff hqh0 hqh hγ0 hz hx hy hzxy hqB hγn C p c a b
    have hsw : ∀ q i j l, kmSTRDiff qh γ z x y C q i j l = D q j l i := fun q i j l => by
      rw [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz]
    simpa only [hsw] using h
  have step_yz_x : ∀ p a b c, (D p (a + 1) (b + 1) c = 0 ∧ D p (a + 1) (b - 1) c = 0) ↔
      (D (p + 1) a b (c + 1) = 0 ∧ D (p + 1) a b (c - 1) = 0) := fun p a b c => by
    have h := kmSTRDiff_step_iff hqh0 hqh hγ0 hy hz hx hyzx hqB hγn C p b c a
    have hsw : ∀ q i j l, kmSTRDiff qh γ y z x C q i j l = D q l i j := fun q i j l => by
      rw [kmSTRDiff_swap_yz, kmSTRDiff_swap_xy]
    simpa only [hsw] using h
  have step_zy_x : ∀ p a b c, (D p (a + 1) b (c + 1) = 0 ∧ D p (a + 1) b (c - 1) = 0) ↔
      (D (p + 1) a (b + 1) c = 0 ∧ D (p + 1) a (b - 1) c = 0) := fun p a b c => by
    have h := kmSTRDiff_step_iff hqh0 hqh hγ0 hz hy hx hzy hqB hγn C p c b a
    have hsw : ∀ q i j l, kmSTRDiff qh γ z y x C q i j l = D q l j i := fun q i j l => by
      rw [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz, kmSTRDiff_swap_xy]
    simpa only [hsw] using h
  have hmain : ∀ N : ℕ, 2 ≤ N → ∀ p a b c : ℤ,
      (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
      a.natAbs + b.natAbs + c.natAbs ≤ N → D p a b c = 0 := by
    intro N hN
    induction N with
    | zero => omega
    | succ M ih =>
      by_cases hM : M < 2
      · intro p a b c ha hb hc hle; exact hball2 p a b c ha hb hc (by omega)
      · have ihM := ih (by omega)
        have hnonaxis_pos := lattice3d_nonaxis_pos D M step_xy_z step_yx_z step_xz_y step_zx_y
          step_yz_x step_zy_x ihM
        have hnonaxis : ∀ p a b c : ℤ, (2 : ℤ) ∣ a + p → (2 : ℤ) ∣ b + p → (2 : ℤ) ∣ c + p →
            a.natAbs + b.natAbs + c.natAbs = M + 1 →
            ((a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ c ≠ 0)) → D p a b c = 0 := by
          intro p a b c ha hb hc hsum h2
          by_cases hpos : 1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c
          · exact hnonaxis_pos p a b c ha hb hc hsum (by omega)
          · rcases hrefl with hev | hodd
            · rw [← hev p a b c ha hb hc]
              exact hnonaxis_pos p (-a) (-b) (-c) (by omega) (by omega) (by omega) (by omega)
                (by omega)
            · have h1 := hodd p a b c ha hb hc
              have h0 : D (1 - p) (-1 - a) (-1 - b) (-1 - c) = 0 :=
                ihM (1 - p) (-1 - a) (-1 - b) (-1 - c) (by omega) (by omega) (by omega) (by omega)
              linear_combination h1 - h0
        have haxis_y_pos : ∀ p : ℤ, (2 : ℤ) ∣ (M + 1 : ℤ) + p → (2 : ℤ) ∣ p →
            D p 0 (M + 1 : ℤ) 0 = 0 := by
          intro p hMp hp
          have hp0 : (2 : ℤ) ∣ 0 + p := by simpa using hp
          have hM3 : 3 ≤ M := by omega
          have hstep1 := step_xz_y (p - 1) 0 ((M : ℤ) - 1) 1
          rw [sub_add_cancel, sub_add_cancel, zero_add, zero_sub, sub_self] at hstep1
          have h11 := hstep1.mpr
            ⟨hnonaxis p 0 ((M : ℤ) - 1) 2 hp0 (by omega) (by omega) (by omega) (by omega),
             ihM p 0 ((M : ℤ) - 1) 0 hp0 (by omega) hp0 (by omega)⟩
          have hstep2 := step_xy_z (p - 1) 0 (M : ℤ) 0
          rw [sub_add_cancel, zero_add, zero_sub] at hstep2
          exact (hstep2.mp h11).1
        have haxis_y_neg : ∀ p : ℤ, (2 : ℤ) ∣ -(M + 1 : ℤ) + p → (2 : ℤ) ∣ p →
            D p 0 (-(M + 1 : ℤ)) 0 = 0 := by
          intro p hMp hp
          have hp0 : (2 : ℤ) ∣ 0 + p := by simpa using hp
          rcases hrefl with hev | hodd
          · have h1 := hev p 0 (M + 1 : ℤ) 0 hp0 (by omega) hp0
            rw [neg_zero] at h1; rw [h1]; exact haxis_y_pos p (by omega) hp
          · have hM3 : 3 ≤ M := by omega
            have hstep1 := step_xz_y (1 - p) 0 ((M : ℤ) - 1) (-1)
            rw [sub_add_cancel, zero_add, zero_sub, neg_add_cancel,
              show (-1 : ℤ) - 1 = -2 by norm_num] at hstep1
            have h11 := hstep1.mpr
              ⟨ihM (1 - p + 1) 0 ((M : ℤ) - 1) 0 (by omega) (by omega) (by omega) (by omega),
               hnonaxis (1 - p + 1) 0 ((M : ℤ) - 1) (-2) (by omega) (by omega) (by omega)
                 (by omega) (by omega)⟩
            have href := hodd p 0 (-(M + 1 : ℤ)) 0 hp0 hMp hp0
            rw [sub_zero, show (-1 : ℤ) - -(M + 1 : ℤ) = (M : ℤ) by omega] at href
            linear_combination href - h11.2
        have haxis_x_pos : ∀ p : ℤ, (2 : ℤ) ∣ (M + 1 : ℤ) + p → (2 : ℤ) ∣ p →
            D p (M + 1 : ℤ) 0 0 = 0 := by
          intro p hMp hp
          have hp0 : (2 : ℤ) ∣ 0 + p := by simpa using hp
          have hM3 : 3 ≤ M := by omega
          have hstep1 := step_yz_x (p - 1) ((M : ℤ) - 1) 0 1
          rw [sub_add_cancel, sub_add_cancel, zero_add, zero_sub, sub_self] at hstep1
          have h11 := hstep1.mpr
            ⟨hnonaxis p ((M : ℤ) - 1) 0 2 (by omega) hp0 (by omega) (by omega) (by omega),
             ihM p ((M : ℤ) - 1) 0 0 (by omega) hp0 hp0 (by omega)⟩
          have hstep2 := step_yx_z (p - 1) (M : ℤ) 0 0
          rw [sub_add_cancel, zero_add, zero_sub] at hstep2
          exact (hstep2.mp h11).1
        have haxis_x_neg : ∀ p : ℤ, (2 : ℤ) ∣ -(M + 1 : ℤ) + p → (2 : ℤ) ∣ p →
            D p (-(M + 1 : ℤ)) 0 0 = 0 := by
          intro p hMp hp
          have hp0 : (2 : ℤ) ∣ 0 + p := by simpa using hp
          rcases hrefl with hev | hodd
          · have h1 := hev p (M + 1 : ℤ) 0 0 (by omega) hp0 hp0
            rw [neg_zero] at h1; rw [h1]; exact haxis_x_pos p (by omega) hp
          · have hM3 : 3 ≤ M := by omega
            have hstep1 := step_yz_x (1 - p) ((M : ℤ) - 1) 0 (-1)
            rw [sub_add_cancel, zero_add, zero_sub, neg_add_cancel,
              show (-1 : ℤ) - 1 = -2 by norm_num] at hstep1
            have h11 := hstep1.mpr
              ⟨ihM (1 - p + 1) ((M : ℤ) - 1) 0 0 (by omega) (by omega) (by omega) (by omega),
               hnonaxis (1 - p + 1) ((M : ℤ) - 1) 0 (-2) (by omega) (by omega) (by omega)
                 (by omega) (by omega)⟩
            have href := hodd p (-(M + 1 : ℤ)) 0 0 hMp hp0 hp0
            rw [sub_zero, show (-1 : ℤ) - -(M + 1 : ℤ) = (M : ℤ) by omega] at href
            linear_combination href - h11.2
        have haxis_z_pos : ∀ p : ℤ, (2 : ℤ) ∣ (M + 1 : ℤ) + p → (2 : ℤ) ∣ p →
            D p 0 0 (M + 1 : ℤ) = 0 := by
          intro p hMp hp
          have hp0 : (2 : ℤ) ∣ 0 + p := by simpa using hp
          have hM3 : 3 ≤ M := by omega
          have hstep1 := step_xy_z (p - 1) 0 1 ((M : ℤ) - 1)
          rw [sub_add_cancel, sub_add_cancel, zero_add, zero_sub, sub_self] at hstep1
          have h11 := hstep1.mpr
            ⟨hnonaxis p 0 2 ((M : ℤ) - 1) hp0 (by omega) (by omega) (by omega) (by omega),
             ihM p 0 0 ((M : ℤ) - 1) hp0 hp0 (by omega) (by omega)⟩
          have hstep2 := step_xz_y (p - 1) 0 0 (M : ℤ)
          rw [sub_add_cancel, zero_add, zero_sub] at hstep2
          exact (hstep2.mp h11).1
        have haxis_z_neg : ∀ p : ℤ, (2 : ℤ) ∣ -(M + 1 : ℤ) + p → (2 : ℤ) ∣ p →
            D p 0 0 (-(M + 1 : ℤ)) = 0 := by
          intro p hMp hp
          have hp0 : (2 : ℤ) ∣ 0 + p := by simpa using hp
          rcases hrefl with hev | hodd
          · have h1 := hev p 0 0 (M + 1 : ℤ) hp0 hp0 (by omega)
            rw [neg_zero] at h1; rw [h1]; exact haxis_z_pos p (by omega) hp
          · have hM3 : 3 ≤ M := by omega
            have hstep1 := step_xy_z (1 - p) 0 (-1) ((M : ℤ) - 1)
            rw [sub_add_cancel, zero_add, zero_sub, neg_add_cancel,
              show (-1 : ℤ) - 1 = -2 by norm_num] at hstep1
            have h11 := hstep1.mpr
              ⟨ihM (1 - p + 1) 0 0 ((M : ℤ) - 1) (by omega) (by omega) (by omega) (by omega),
               hnonaxis (1 - p + 1) 0 (-2) ((M : ℤ) - 1) (by omega) (by omega) (by omega)
                 (by omega) (by omega)⟩
            have href := hodd p 0 0 (-(M + 1 : ℤ)) hp0 hp0 hMp
            rw [sub_zero, show (-1 : ℤ) - -(M + 1 : ℤ) = (M : ℤ) by omega] at href
            linear_combination href - h11.2
        intro p a b c ha hb hc hle
        by_cases hlt : a.natAbs + b.natAbs + c.natAbs ≤ M
        · exact ihM p a b c ha hb hc hlt
        · have heq : a.natAbs + b.natAbs + c.natAbs = M + 1 := by omega
          by_cases h2 : (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ c ≠ 0)
          · exact hnonaxis p a b c ha hb hc heq h2
          · by_cases ha0 : a ≠ 0
            · have hb0 : b = 0 := by omega
              have hc0 : c = 0 := by omega
              subst hb0; subst hc0
              rcases (by omega : a = (M + 1 : ℤ) ∨ a = -(M + 1 : ℤ)) with rfl | rfl
              · exact haxis_x_pos p ha (by simpa using hb)
              · exact haxis_x_neg p ha (by simpa using hb)
            · by_cases hb0 : b ≠ 0
              · have ha' : a = 0 := by omega
                have hc0 : c = 0 := by omega
                subst ha'; subst hc0
                rcases (by omega : b = (M + 1 : ℤ) ∨ b = -(M + 1 : ℤ)) with rfl | rfl
                · exact haxis_y_pos p hb (by simpa using ha)
                · exact haxis_y_neg p hb (by simpa using ha)
              · have ha' : a = 0 := by omega
                have hb' : b = 0 := by omega
                subst ha'; subst hb'
                rcases (by omega : c = (M + 1 : ℤ) ∨ c = -(M + 1 : ℤ)) with rfl | rfl
                · exact haxis_z_pos p hc (by simpa using ha)
                · exact haxis_z_neg p hc (by simpa using ha)
  intro p a b c ha hb hc
  exact hmain (max 2 (a.natAbs + b.natAbs + c.natAbs)) (le_max_left _ _) p a b c ha hb hc
    (le_max_right _ _)

private lemma qBracket_I_zpow_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    qBracket (Complex.I * q ^ k) ≠ 0 := by
  refine qBracket_ne_zero (mul_ne_zero Complex.I_ne_zero (zpow_ne_zero k hq0)) ?_
  rw [mul_pow, Complex.I_sq, ← zpow_natCast, ← zpow_mul]
  intro h
  have h1 : q ^ (k * 2) = -1 := by linear_combination -h
  rcases eq_or_ne k 0 with rfl | hk0
  · norm_num at h1
  · have hn : ‖q ^ (k * 2)‖ = 1 := by rw [h1, norm_neg, norm_one]
    rw [norm_zpow] at hn
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · have hge : 1 < ‖q‖ ^ (k * 2) := by
        rw [show k * 2 = -((-k * 2).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
        exact (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hq0) _)).mpr
          (pow_lt_one₀ (norm_nonneg q) hq (by omega))
      linarith
    · have hle : ‖q‖ ^ (k * 2) < 1 := by
        rw [show k * 2 = ((k * 2).toNat : ℤ) by omega, zpow_natCast]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith

private lemma qBracket_Iqh_zpow_ne_zero {qh : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1) (k : ℤ) :
    qBracket (Complex.I * qh * (qh ^ 2) ^ k) ≠ 0 := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hq : ‖qh ^ 2‖ < 1 := norm_sq_lt_one_m hqh
  refine qBracket_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hqh0) (zpow_ne_zero k hq0)) ?_
  rw [mul_pow, mul_pow, Complex.I_sq, ← zpow_natCast ((qh ^ 2) ^ k) 2, ← zpow_mul, Nat.cast_ofNat,
    show (-1 : ℂ) * qh ^ 2 * (qh ^ 2) ^ (k * 2) = -((qh ^ 2) ^ (2 * k + 1)) by
      rw [show (2 : ℤ) * k + 1 = k * 2 + 1 by ring, zpow_add_one₀ hq0]; ring]
  intro h
  have h1 : (qh ^ 2) ^ (2 * k + 1) = -1 := by linear_combination -h
  have hn : ‖(qh ^ 2) ^ (2 * k + 1)‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_zpow] at hn
  rcases lt_or_gt_of_ne (by omega : 2 * k + 1 ≠ 0) with hlt | hgt
  · have hge : 1 < ‖qh ^ 2‖ ^ (2 * k + 1) := by
      rw [show 2 * k + 1 = -((-(2 * k + 1)).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
      exact (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hq0) _)).mpr
        (pow_lt_one₀ (norm_nonneg _) hq (by omega))
    linarith
  · have hle : ‖qh ^ 2‖ ^ (2 * k + 1) < 1 := by
      rw [show 2 * k + 1 = ((2 * k + 1).toNat : ℤ) by omega, zpow_natCast]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith

private lemma kmSTRDiff_reflect_I (qh x y z C : ℂ) (hqh0 : qh ≠ 0) (p a b c : ℤ)
    (ha : (2 : ℤ) ∣ a + p) (hb : (2 : ℤ) ∣ b + p) (hc : (2 : ℤ) ∣ c + p) :
    kmSTRDiff qh Complex.I x y z C p (-a) (-b) (-c) = kmSTRDiff qh Complex.I x y z C p a b c := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hL : kmSTRL qh Complex.I x y z p (-a) (-b) (-c) = kmSTRL qh Complex.I x y z p a b c := by
    rw [kmSTRL_def, kmSTRL_def]
    conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
    conv_lhs => rw [← (Equiv.addRight p).tsum_eq]
    refine tsum_congr fun d => ?_
    simp only [Equiv.coe_addRight, Equiv.neg_apply]
    have hidx : 2 * -(d + p) + p = -(2 * d + p) := by ring
    rw [hidx, kmVExt_reflect_I qh x a (2 * d + p) (by omega),
      kmVExt_reflect_I qh y b (2 * d + p) (by omega),
      kmVExt_reflect_I qh z c (2 * d + p) (by omega)]
    have hqB : qBracket (Complex.I * (qh ^ 2) ^ (-(2 * d + p))) =
        qBracket (Complex.I * (qh ^ 2) ^ (2 * d + p)) := by
      rw [qBracket_def, qBracket_def, zpow_neg, mul_inv, mul_inv, inv_inv, Complex.inv_I]; ring
    rw [hqB]
  dsimp only [kmSTRDiff]
  rw [hL, kmVExt_reflect_I qh _ b c (by omega), kmVExt_reflect_I qh _ a c (by omega),
    kmVExt_reflect_I qh _ a b (by omega)]

private lemma kmSTRDiff_reflect_I_qh (qh x y z C : ℂ) (hqh0 : qh ≠ 0) (p a b c : ℤ)
    (ha : (2 : ℤ) ∣ a + p) (hb : (2 : ℤ) ∣ b + p) (hc : (2 : ℤ) ∣ c + p) :
    kmSTRDiff qh (Complex.I * qh) x y z C (1 - p) (-1 - a) (-1 - b) (-1 - c) =
      -kmSTRDiff qh (Complex.I * qh) x y z C p a b c := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hL : kmSTRL qh (Complex.I * qh) x y z (1 - p) (-1 - a) (-1 - b) (-1 - c) =
      -kmSTRL qh (Complex.I * qh) x y z p a b c := by
    rw [kmSTRL_def, kmSTRL_def, ← tsum_neg]
    conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
    conv_lhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun d => ?_
    simp only [Equiv.coe_addRight, Equiv.neg_apply]
    have hidx : 2 * -(d + 1) + (1 - p) = -1 - (2 * d + p) := by ring
    rw [hidx, kmVExt_reflect_I_qh hqh0 a (2 * d + p) (by omega),
      kmVExt_reflect_I_qh hqh0 b (2 * d + p) (by omega),
      kmVExt_reflect_I_qh hqh0 c (2 * d + p) (by omega)]
    have hqB : qBracket (Complex.I * qh * (qh ^ 2) ^ (-1 - (2 * d + p))) =
        qBracket (Complex.I * qh * (qh ^ 2) ^ (2 * d + p)) := by
      have harg : Complex.I * qh * (qh ^ 2) ^ (-1 - (2 * d + p)) =
          -(Complex.I * qh * (qh ^ 2) ^ (2 * d + p))⁻¹ := by
        rw [show (-1 : ℤ) - (2 * d + p) = -(2 * d + p) - 1 by ring, zpow_sub_one₀ hq0,
          zpow_neg, mul_inv, mul_inv, Complex.inv_I]
        field_simp [hqh0, zpow_ne_zero (2 * d + p) hq0]
      rw [harg, qBracket_def, qBracket_def, inv_neg, inv_inv]; ring
    rw [hqB]; ring
  dsimp only [kmSTRDiff]
  rw [hL, kmVExt_reflect_I_qh hqh0 b c (by omega), kmVExt_reflect_I_qh hqh0 a c (by omega),
    kmVExt_reflect_I_qh hqh0 a b (by omega)]; ring

private lemma kmSTRDiff_base_I {qh x y z C : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (h0 : kmSTRDiff qh Complex.I x y z C 0 0 0 0 = 0) :
    kmSTRDiff qh Complex.I x y z C 0 0 2 0 = 0 := by
  set q := qh ^ 2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  obtain ⟨hx0, hy0, hz0, hq, _, _, _⟩ := km_st_bounds hq0 hx hy hz hxyz
  have h1qx : 1 - q * x ≠ 0 := sub_ne_zero_of_norm_ne (by
    rw [norm_one, norm_mul]; exact ((mul_le_of_le_one_right (norm_nonneg q) hx.le).trans_lt hq).ne')
  have h1qx' : 1 + q * x ≠ 0 := by
    have : 1 - -(q * x) ≠ 0 := sub_ne_zero_of_norm_ne (by
      rw [norm_one, norm_neg, norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg q) hx.le).trans_lt hq).ne')
    simpa [sub_neg_eq_add] using this
  have h1qz' : 1 + q * z ≠ 0 := by
    have : 1 - -(q * z) ≠ 0 := sub_ne_zero_of_norm_ne (by
      rw [norm_one, norm_neg, norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg q) hz.le).trans_lt hq).ne')
    simpa [sub_neg_eq_add] using this
  have hqz1 : q - z⁻¹ ≠ 0 := sub_ne_zero_of_norm_ne (by
    rw [norm_inv]
    exact (hq.trans_le ((one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr hz.le)).ne)
  have hqBI : qBracket Complex.I ≠ 0 := by
    simpa using qBracket_I_zpow_ne_zero hq0 hq 0
  have hrel : ∀ (x' y' z' : ℂ), ‖x'‖ < 1 → ‖y'‖ < 1 → ‖z'‖ < 1 → x' * y' * z' = q →
      kmSTRDiff qh Complex.I x' y' z' C 0 0 0 0 = 0 →
      (2 * x' * qBracket (Complex.I * q) * (1 + q * y') *
          kmSTRDiff qh Complex.I x' y' z' C 1 1 1 1 =
          qBracket Complex.I * (1 - q * x') * (q - z'⁻¹) *
            kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0) ∧
      ((1 - q * y') * (1 - q * z') * kmSTRDiff qh Complex.I x' y' z' C 1 (-1) 1 1 =
          -(1 + q * y') * (1 + q * z') * kmSTRDiff qh Complex.I x' y' z' C 1 1 1 1) := by
    intro x' y' z' hx' hy' hz' hxyz' hD0
    obtain ⟨hx'0, hy'0, hz'0, _, _, _, _⟩ := km_st_bounds hq0 hx' hy' hz' hxyz'
    obtain ⟨e1, e2⟩ := kmSTRDiff_diffeq hqh0 hqh Complex.I_ne_zero hx' hy' hz' hxyz' C 1 0 1 0
    have hD2 : kmSTRDiff qh Complex.I x' y' z' C (1 + 1) 0 (1 + 1) 0 =
        kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 := by
      have := kmSTRDiff_shift2 qh Complex.I x' y' z' C 0 0 2 0; simpa using this
    have hD0' : kmSTRDiff qh Complex.I x' y' z' C (1 + 1) 0 (1 - 1) 0 = 0 := by
      have := kmSTRDiff_shift2 qh Complex.I x' y' z' C 0 0 0 0; simpa [hD0] using this
    rw [hD2, hD0'] at e1 e2
    simp only [zpow_zero, zpow_one, mul_one, zero_add, zero_sub, Complex.inv_I, mul_inv,
      mul_zero, sub_zero] at e1 e2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
    have hq_z : x' * y' * q⁻¹ = z'⁻¹ := by rw [← hxyz']; field_simp [hx'0, hy'0, hz'0]
    have he1' : qBracket (Complex.I * q) * x' *
          (-(1 + q * y') * kmSTRDiff qh Complex.I x' y' z' C 1 1 1 1 -
            (1 - q * y') * kmSTRDiff qh Complex.I x' y' z' C 1 (-1) 1 1) =
        -qBracket Complex.I * q * (1 - q * x') * kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination e1)
    have he2' : qBracket (Complex.I * q) *
          ((1 + q * y') * kmSTRDiff qh Complex.I x' y' z' C 1 1 1 1 -
            (1 - q * y') * kmSTRDiff qh Complex.I x' y' z' C 1 (-1) 1 1) =
        qBracket Complex.I * y' * (x' - q⁻¹) * kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 := by
      linear_combination e2 +
        qBracket (Complex.I * q) * q * y' *
          (kmSTRDiff qh Complex.I x' y' z' C 1 1 1 1 +
            kmSTRDiff qh Complex.I x' y' z' C 1 (-1) 1 1) * hI2 +
        qBracket Complex.I * y' * q⁻¹ * kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 * hI2
    have h1 : 2 * x' * qBracket (Complex.I * q) * (1 + q * y') *
          kmSTRDiff qh Complex.I x' y' z' C 1 1 1 1 =
        qBracket Complex.I * (1 - q * x') * (q - z'⁻¹) *
          kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 := by
      have hxy : x' * y' * x' - x' * y' * q⁻¹ + q * (1 - q * x') = (1 - q * x') * (q - z'⁻¹) := by
        rw [← hq_z]; linear_combination -x' * x' * y' * hqq
      linear_combination x' * he2' - he1' +
        qBracket Complex.I * kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 * hxy
    have h2 : 2 * x' * qBracket (Complex.I * q) * (1 - q * y') *
          kmSTRDiff qh Complex.I x' y' z' C 1 (-1) 1 1 =
        qBracket Complex.I * (1 - q * x') * (q + z'⁻¹) *
          kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 := by
      have hxy : -(x' * y' * x' - x' * y' * q⁻¹) + q * (1 - q * x') =
          (1 - q * x') * (q + z'⁻¹) := by
        rw [← hq_z]; linear_combination x' * x' * y' * hqq
      linear_combination -x' * he2' - he1' +
        qBracket Complex.I * kmSTRDiff qh Complex.I x' y' z' C 0 0 2 0 * hxy
    refine ⟨h1, ?_⟩
    have hfac : (1 - q * z') = -z' * (q - z'⁻¹) := by field_simp [hz'0]; ring
    have hfac2 : (1 + q * z') = z' * (q + z'⁻¹) := by field_simp [hz'0]; ring
    have hnz : 2 * x' * qBracket (Complex.I * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hx'0) (by simpa using qBracket_I_zpow_ne_zero hq0 hq 1)
    apply mul_left_cancel₀ hnz
    rw [hfac, hfac2]
    linear_combination -z' * (q - z'⁻¹) * h2 + z' * (q + z'⁻¹) * h1
  obtain ⟨hmain1, hrel_xy⟩ := hrel x y z hx hy hz hxyz h0
  have h0_yx : kmSTRDiff qh Complex.I y x z C 0 0 0 0 = 0 := by
    rwa [kmSTRDiff_swap_xy]
  obtain ⟨_, hrel_yx⟩ := hrel y x z hy hx hz (by linear_combination hxyz) h0_yx
  rw [kmSTRDiff_swap_xy qh Complex.I x y z C 1 1 (-1) 1,
    kmSTRDiff_swap_xy qh Complex.I x y z C 1 1 1 1] at hrel_yx
  obtain ⟨f1, f2⟩ := kmSTRDiff_diffeq hqh0 hqh Complex.I_ne_zero hx hy hz hxyz C 1 0 (-1) 0
  have hf_ref : kmSTRDiff qh Complex.I x y z C (1 + 1) 0 (-1 - 1) 0 =
      kmSTRDiff qh Complex.I x y z C 0 0 2 0 := by
    have hsh := kmSTRDiff_shift2 qh Complex.I x y z C 0 0 (-2) 0
    have href := kmSTRDiff_reflect_I qh x y z C hqh0 0 0 2 0 (by omega) (by omega) (by omega)
    simpa using hsh.trans href
  have hf0 : kmSTRDiff qh Complex.I x y z C (1 + 1) 0 (-1 + 1) 0 = 0 := by
    have := kmSTRDiff_shift2 qh Complex.I x y z C 0 0 0 0; simpa [h0] using this
  have hqB_neg : qBracket (Complex.I * (qh ^ 2)⁻¹) = qBracket (Complex.I * q) := by
    rw [qBracket_def, qBracket_def, mul_inv, mul_inv, inv_inv, Complex.inv_I]; dsimp only [q]; ring
  rw [hf_ref, hf0] at f1 f2
  simp only [zpow_zero, zpow_neg, zpow_one, mul_one, zero_add, zero_sub,
    Complex.inv_I, mul_inv, inv_inv, mul_zero, hqB_neg] at f1 f2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  have hq_z : x * y * q⁻¹ = z⁻¹ := by rw [← hxyz]; field_simp [hx0, hy0, hz0]
  have hf1' : qBracket (Complex.I * q) * x *
        (-(1 + q * y) * kmSTRDiff qh Complex.I x y z C 1 1 (-1) 1 -
          (1 - q * y) * kmSTRDiff qh Complex.I x y z C 1 (-1) (-1) 1) =
      qBracket Complex.I * q * (1 + q * x) * kmSTRDiff qh Complex.I x y z C 0 0 2 0 :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination f1)
  have hf2' : qBracket (Complex.I * q) *
        ((1 + q * y) * kmSTRDiff qh Complex.I x y z C 1 1 (-1) 1 -
          (1 - q * y) * kmSTRDiff qh Complex.I x y z C 1 (-1) (-1) 1) =
      -qBracket Complex.I * y * (x + q⁻¹) * kmSTRDiff qh Complex.I x y z C 0 0 2 0 := by
    linear_combination f2 +
      qBracket (Complex.I * q) * q * y *
        (kmSTRDiff qh Complex.I x y z C 1 1 (-1) 1 +
          kmSTRDiff qh Complex.I x y z C 1 (-1) (-1) 1) * hI2 +
      qBracket Complex.I * y * q⁻¹ * kmSTRDiff qh Complex.I x y z C 0 0 2 0 * hI2
  have h3 : 2 * x * qBracket (Complex.I * q) * (1 + q * y) *
        kmSTRDiff qh Complex.I x y z C 1 1 (-1) 1 =
      -qBracket Complex.I * (1 + q * x) * (q + z⁻¹) *
        kmSTRDiff qh Complex.I x y z C 0 0 2 0 := by
    have hxy : -(x * y * (x + q⁻¹)) - q * (1 + q * x) = -(1 + q * x) * (q + z⁻¹) := by
      rw [← hq_z]; linear_combination x * x * y * hqq
    linear_combination x * hf2' - hf1' +
      qBracket Complex.I * kmSTRDiff qh Complex.I x y z C 0 0 2 0 * hxy
  have hrel_opp : (1 - q * x) * (1 - q * z) * kmSTRDiff qh Complex.I x y z C 1 1 (-1) 1 =
      (1 + q * x) * (1 + q * z) * kmSTRDiff qh Complex.I x y z C 1 1 1 1 := by
    have hfac : (1 - q * z) = -z * (q - z⁻¹) := by field_simp [hz0]; ring
    have hfac2 : (1 + q * z) = z * (q + z⁻¹) := by field_simp [hz0]; ring
    have hnz : 2 * x * qBracket (Complex.I * q) * (1 + q * y) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) ?_) ?_
      · simpa using qBracket_I_zpow_ne_zero hq0 hq 1
      · have : 1 - -(q * y) ≠ 0 := sub_ne_zero_of_norm_ne (by
          rw [norm_one, norm_neg, norm_mul]
          exact ((mul_le_of_le_one_right (norm_nonneg q) hy.le).trans_lt hq).ne')
        simpa [sub_neg_eq_add] using this
    apply mul_left_cancel₀ hnz
    rw [hfac, hfac2]
    linear_combination -z * (1 - q * x) * (q - z⁻¹) * h3 -
      z * (1 + q * x) * (q + z⁻¹) * hmain1
  have hu0 : kmSTRDiff qh Complex.I x y z C 1 1 1 1 = 0 := by
    have h2u : 2 * (1 + q * x) * (1 + q * z) * kmSTRDiff qh Complex.I x y z C 1 1 1 1 = 0 := by
      linear_combination hrel_yx - hrel_opp
    exact (mul_eq_zero.mp h2u).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) h1qx') h1qz')
  rw [hu0, mul_zero] at hmain1
  exact (mul_eq_zero.mp hmain1.symm).resolve_left (mul_ne_zero (mul_ne_zero hqBI h1qx) hqz1)

private lemma kmSTRDiff_base_I_qh {qh x y z C : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = qh ^ 2)
    (h0 : kmSTRDiff qh (Complex.I * qh) x y z C 0 0 0 0 = 0) :
    kmSTRDiff qh (Complex.I * qh) x y z C 0 (-2) 0 0 = 0 ∧
      kmSTRDiff qh (Complex.I * qh) x y z C 1 (-1) 1 (-1) = 0 := by
  set q := qh ^ 2; set γ := Complex.I * qh
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hγ0 : γ ≠ 0 := mul_ne_zero Complex.I_ne_zero hqh0
  obtain ⟨hx0, hy0, hz0, hq, _, _, _⟩ := km_st_bounds hq0 hx hy hz hxyz
  have h111 : kmSTRDiff qh γ x y z C 1 (-1) (-1) (-1) = 0 := by
    have := kmSTRDiff_reflect_I_qh qh x y z C hqh0 0 0 0 0 (by omega) (by omega) (by omega)
    simpa [γ, h0] using this
  obtain ⟨e1, e2⟩ := kmSTRDiff_diffeq hqh0 hqh hγ0 hx hy hz hxyz C 0 (-1) 0 (-1)
  have h2 : (-1 : ℤ) - 1 = -2 := by norm_num
  rw [h2] at e1 e2
  simp only [zero_add, neg_add_cancel, h0, h111, mul_zero, zero_sub, sub_zero, zpow_zero,
    mul_one, zpow_neg, zpow_one] at e1 e2
  have hqB0 : qBracket γ ≠ 0 := by simpa using qBracket_Iqh_zpow_ne_zero hqh0 hqh 0
  have hqB1 : qBracket (γ * q⁻¹) ≠ 0 := by
    simpa [zpow_neg] using qBracket_Iqh_zpow_ne_zero hqh0 hqh (-1)
  have h1qy : 1 - q * y ≠ 0 := sub_ne_zero_of_norm_ne (by
    rw [norm_one, norm_mul]; exact ((mul_le_of_le_one_right (norm_nonneg q) hy.le).trans_lt hq).ne')
  have hqx_ne : q⁻¹ - x ≠ 0 := sub_ne_zero_of_norm_ne (by
    rw [norm_inv]; exact (hx.trans_le ((one_le_inv₀ (norm_pos_iff.mpr hq0)).mpr hq.le)).ne')
  have hqz_ne : q - z⁻¹ ≠ 0 := sub_ne_zero_of_norm_ne (by
    rw [norm_inv]; exact (hq.trans_le ((one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr hz.le)).ne)
  have he1' : qBracket γ * x * (γ * q⁻¹) * (1 - q * y) * kmSTRDiff qh γ x y z C 0 (-2) 0 0 =
      qBracket (γ * q⁻¹) * q * (γ * q⁻¹ - x * γ) * kmSTRDiff qh γ x y z C 1 (-1) 1 (-1) := by
    linear_combination -e1
  have hγq_inv : γ * q⁻¹ * (γ * q⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero hγ0 (inv_ne_zero hq0))
  have hγ_inv : γ * q⁻¹ * γ⁻¹ = q⁻¹ := by field_simp [hγ0]
  have he2' : qBracket γ * (1 - q * y) * kmSTRDiff qh γ x y z C 0 (-2) 0 0 =
      -qBracket (γ * q⁻¹) * y * (x - q⁻¹) * kmSTRDiff qh γ x y z C 1 (-1) 1 (-1) := by
    rw [mul_assoc (q * y), hγq_inv, mul_one, hγ_inv] at e2
    linear_combination -e2
  have hY0 : kmSTRDiff qh γ x y z C 1 (-1) 1 (-1) = 0 := by
    have hcomb : qBracket (γ * q⁻¹) * γ * (q⁻¹ - x) * (q - z⁻¹) *
        kmSTRDiff qh γ x y z C 1 (-1) 1 (-1) = 0 := by
      have hxy : x * y * q⁻¹ = z⁻¹ := by rw [← hxyz]; field_simp [hx0, hy0, hz0]
      have hfac : q * (γ * q⁻¹ - x * γ) + x * (γ * q⁻¹) * (y * (x - q⁻¹)) =
          γ * (q⁻¹ - x) * (q - z⁻¹) := by
        rw [← hxy]; ring
      linear_combination -he1' + x * (γ * q⁻¹) * he2' -
        qBracket (γ * q⁻¹) * kmSTRDiff qh γ x y z C 1 (-1) 1 (-1) * hfac
    exact (mul_eq_zero.mp hcomb).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hqB1 hγ0) hqx_ne) hqz_ne)
  rw [hY0, mul_zero] at he2'
  exact ⟨(mul_eq_zero.mp he2').resolve_left (mul_ne_zero hqB0 h1qy), hY0⟩

private lemma kmVExt_even_all {qh γ u : ℂ} (hqh0 : qh ≠ 0) (hqh : ‖qh‖ < 1)
    (hγ : γ = Complex.I ∨ γ = Complex.I * qh) (hu0 : u ≠ 0) (hlo : ‖qh ^ 2‖ < ‖u‖) :
    kmVExt qh γ u 0 0 ≠ 0 ∧
      ∀ m m' : ℤ, kmVExt qh γ u (2 * m) (2 * m') = kmVExt qh γ u 0 0 * kmV (qh ^ 2) γ u m m' := by
  set q := qh ^ 2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq : ‖q‖ < 1 := norm_sq_lt_one_m hqh
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_m hq
  have hq4 : q ^ 2 = qh ^ 4 := by dsimp only [q]; ring
  have hqu : ‖q / u‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hu0)).mpr hlo
  have hqu2 : ‖q ^ 2 / u ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqu two_ne_zero
  have hq2u : ‖q ^ 2 / u‖ < 1 := by
    rw [show q ^ 2 / u = q * (q / u) by ring, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg q) hqu.le).trans_lt hq
  have hγ0 : γ ≠ 0 := by
    rcases hγ with rfl | rfl
    · exact Complex.I_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero hqh0
  have hN : thetaH q γ ≠ 0 := by
    rw [thetaH_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hγ0) ?_) ?_)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    · rcases hγ with rfl | rfl
      · rw [Complex.I_sq, qPochhammerInf_eq_mul_shift hq2]
        exact mul_ne_zero (by norm_num) (qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa))
      · rw [mul_pow, Complex.I_sq]
        exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [q] using hq)
    · rcases hγ with rfl | rfl
      · rw [Complex.inv_I, neg_sq, Complex.I_sq]
        exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hq2)
      · rw [inv_pow, mul_pow, Complex.I_sq]
        have heq : q ^ 2 * (-1 * qh ^ 2)⁻¹ = -q := by
          dsimp only [q]; field_simp [hq0]
        rw [heq]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hq)
  have h1 : qPochhammerInf (qh ^ 4 / u) (qh ^ 4) ≠ 0 := by
    rw [← hq4]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2u
  have hx2 : qPochhammerInf (qh ^ 4 / u ^ 2) (qh ^ 4) ≠ 0 := by
    rw [← hq4]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 hqu2
  have h2 : qPochhammerInf (qh ^ 4 * γ ^ 2 / u) (qh ^ 4) ≠ 0 := by
    rw [← hq4]
    rcases hγ with rfl | rfl
    · rw [Complex.I_sq]
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [neg_div] using hq2u)
    · rw [mul_pow, Complex.I_sq]
      refine qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [show q ^ 2 * (-1 * qh ^ 2) / u = -(q * (q ^ 2 / u)) by dsimp only [q]; ring,
        norm_neg, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg q) hq2u.le).trans_lt hq
  have h3 : qPochhammerInf (qh ^ 4 / (γ ^ 2 * u)) (qh ^ 4) ≠ 0 := by
    rw [← hq4]
    rcases hγ with rfl | rfl
    · rw [Complex.I_sq]
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [div_neg] using hq2u)
    · rw [mul_pow, Complex.I_sq]
      have heq : q ^ 2 / (-1 * qh ^ 2 * u) = -(q / u) := by
        dsimp only [q]; field_simp [hq0, hu0]
      rw [heq]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hqu)
  have hV00 : kmVExt qh γ u 0 0 ≠ 0 := by
    rw [kmVExt_def, show (0 : ℤ) ^ 2 + 0 ^ 2 = 0 by norm_num, add_zero, zpow_zero, zpow_zero,
      one_mul, one_mul, add_zero, add_zero, add_zero, sub_zero, sub_zero, zpow_two, ← sq,
      hq4, mul_comm (γ ^ 2) (qh ^ 4)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h1) h1
  exact ⟨hV00, kmVExt_even hqh0 hqh hγ0 hu0 hN hx2 h1 h2 h3⟩

private lemma kmSTRDiff_even_shift (qh γ x y z C : ℂ) {r : ℤ} (hr : (2 : ℤ) ∣ r) (u v w : ℤ) :
    kmSTRDiff qh γ x y z C r u v w = kmSTRDiff qh γ x y z C 0 u v w := by
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 by ring, kmSTRDiff_shift2, ih]
  | pred n ih =>
    rw [show 2 * (-(n : ℤ) - 1) = 2 * (-(n : ℤ)) - 2 by ring, kmSTRDiff_shift_sub2, ih]

private lemma ball2_even_cases {p i j l : ℤ} (hi : (2 : ℤ) ∣ i + p) (hj : (2 : ℤ) ∣ j + p)
    (hl : (2 : ℤ) ∣ l + p) (hle : i.natAbs + j.natAbs + l.natAbs ≤ 2) :
    (2 : ℤ) ∣ p ∧ ((i = 0 ∧ j = 0 ∧ l = 0) ∨ (i = 2 ∧ j = 0 ∧ l = 0) ∨
      (i = -2 ∧ j = 0 ∧ l = 0) ∨ (i = 0 ∧ j = 2 ∧ l = 0) ∨ (i = 0 ∧ j = -2 ∧ l = 0) ∨
      (i = 0 ∧ j = 0 ∧ l = 2) ∨ (i = 0 ∧ j = 0 ∧ l = -2)) := by
  have hp : (2 : ℤ) ∣ p := by omega
  obtain ⟨i', rfl⟩ : (2 : ℤ) ∣ i := by omega
  obtain ⟨j', rfl⟩ : (2 : ℤ) ∣ j := by omega
  obtain ⟨l', rfl⟩ : (2 : ℤ) ∣ l := by omega
  refine ⟨hp, ?_⟩
  have h1 : i'.natAbs + j'.natAbs + l'.natAbs ≤ 1 := by omega
  have hi1 : i' = -1 ∨ i' = 0 ∨ i' = 1 := by omega
  have hj1 : j' = -1 ∨ j' = 0 ∨ j' = 1 := by omega
  have hl1 : l' = -1 ∨ l' = 0 ∨ l' = 1 := by omega
  rcases hi1 with rfl | rfl | rfl <;> rcases hj1 with rfl | rfl | rfl <;>
    rcases hl1 with rfl | rfl | rfl <;> simp_all

/-- **Star-Triangle Relation for the Rational Kashiwara–Miwa Model at $\gamma = i$**
(Section 5.5, eq. `KMSTR`, eq. 5.28): for $q \ne 0$ and $x, y, z \in \mathbb{C}$ with
$|x|, |y|, |z| < 1$ and $xyz = q$, and for all integer spins $a, b, c \in \mathbb{Z}$,
$$\sum_{d \in \mathbb{Z}} S_d\, V_x(a, d)\, V_y(b, d)\, V_z(c, d)
  = \frac{\kappa(x)\kappa(y)\kappa(z)}{\kappa(1)}\,
    V_{q/x}(b, c)\, V_{q/y}(a, c)\, V_{q/z}(a, b),$$
where $\kappa(u) = \kappa^{(i)}(u)$ (`kmKappaI`). -/
theorem km_star_triangle_gamma_I {q x y z : ℂ} (hq0 : q ≠ 0)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = q) (a b c : ℤ) :
    (∑' d : ℤ, kmS q Complex.I d * kmV q Complex.I x a d * kmV q Complex.I y b d *
        kmV q Complex.I z c d) =
      (kmKappaI q x * kmKappaI q y * kmKappaI q z / kmKappaI q 1) *
        kmV q Complex.I (q / x) b c * kmV q Complex.I (q / y) a c *
        kmV q Complex.I (q / z) a b := by
  obtain ⟨hx0, hy0, hz0, hq, hqx_lo, hqy_lo, hqz_lo⟩ := km_st_bounds hq0 hx hy hz hxyz
  set qh := Complex.exp (Complex.log q / 2)
  have hqh2 : qh ^ 2 = q := by
    dsimp only [qh]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hq0]
  have hqh0 : qh ≠ 0 := Complex.exp_ne_zero _
  have hqh : ‖qh‖ < 1 := by
    have hsq : ‖qh‖ ^ 2 < 1 := by rw [← norm_pow, hqh2]; exact hq
    nlinarith [norm_nonneg qh]
  have hqu_b : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 1 → ‖q‖ < ‖q / u‖ := fun u hu0 hhi => by
    rw [norm_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hu0)).mpr (by nlinarith [norm_pos_iff.mpr hq0])
  obtain ⟨hVx0, hVx⟩ := kmVExt_even_all hqh0 hqh (Or.inl rfl) hx0 (by rwa [hqh2])
  obtain ⟨hVy0, hVy⟩ := kmVExt_even_all hqh0 hqh (Or.inl rfl) hy0 (by rwa [hqh2])
  obtain ⟨hVz0, hVz⟩ := kmVExt_even_all hqh0 hqh (Or.inl rfl) hz0 (by rwa [hqh2])
  obtain ⟨hVqx0, hVqx⟩ := kmVExt_even_all hqh0 hqh (Or.inl rfl) (div_ne_zero hq0 hx0)
    (by rw [hqh2]; exact hqu_b x hx0 hx)
  obtain ⟨hVqy0, hVqy⟩ := kmVExt_even_all hqh0 hqh (Or.inl rfl) (div_ne_zero hq0 hy0)
    (by rw [hqh2]; exact hqu_b y hy0 hy)
  obtain ⟨hVqz0, hVqz⟩ := kmVExt_even_all hqh0 hqh (Or.inl rfl) (div_ne_zero hq0 hz0)
    (by rw [hqh2]; exact hqu_b z hz0 hz)
  have hqBI : qBracket Complex.I ≠ 0 := by simpa using qBracket_I_zpow_ne_zero hq0 hq 0
  set K := kmKappaI q x * kmKappaI q y * kmKappaI q z / kmKappaI q 1
  set P_L := qBracket Complex.I * kmVExt qh Complex.I x 0 0 *
    kmVExt qh Complex.I y 0 0 * kmVExt qh Complex.I z 0 0
  set P_R := kmVExt qh Complex.I (q / x) 0 0 *
    kmVExt qh Complex.I (q / y) 0 0 * kmVExt qh Complex.I (q / z) 0 0
  have hPL0 : P_L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hqBI hVx0) hVy0) hVz0
  have hPR0 : P_R ≠ 0 := mul_ne_zero (mul_ne_zero hVqx0 hVqy0) hVqz0
  set C := P_L / P_R * K
  have hL_eq : ∀ i j l : ℤ, kmSTRL qh Complex.I x y z 0 (2 * i) (2 * j) (2 * l) =
      P_L * ∑' d : ℤ, kmS q Complex.I d * kmV q Complex.I x i d * kmV q Complex.I y j d *
        kmV q Complex.I z l d := fun i j l => by
    rw [kmSTRL_def, ← tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [add_zero, hVx i d, hVy j d, hVz l d, hqh2, kmS_def]
    dsimp only [P_L]; field_simp [hqBI]
  have h0 : kmSTRDiff qh Complex.I x y z C 0 0 0 0 = 0 := by
    dsimp only [kmSTRDiff]
    have hL0 := hL_eq 0 0 0; simp only [mul_zero] at hL0
    rw [hL0, km_star_triangle_zero_I hq0 hx hy hz hxyz, hqh2]
    dsimp only [C, P_R, K]; field_simp [hPR0]; ring
  have he2 : kmSTRDiff qh Complex.I x y z C 0 0 2 0 = 0 :=
    kmSTRDiff_base_I hqh0 hqh hx hy hz (by rwa [hqh2]) h0
  have he1 : kmSTRDiff qh Complex.I x y z C 0 2 0 0 = 0 := by
    rw [← kmSTRDiff_swap_xy]
    exact kmSTRDiff_base_I hqh0 hqh hy hx hz (by rw [hqh2]; linear_combination hxyz)
      (by rwa [kmSTRDiff_swap_xy])
  have he3 : kmSTRDiff qh Complex.I x y z C 0 0 0 2 = 0 := by
    rw [← kmSTRDiff_swap_yz]
    exact kmSTRDiff_base_I hqh0 hqh hx hz hy (by rw [hqh2]; linear_combination hxyz)
      (by rwa [kmSTRDiff_swap_yz])
  have hball2 : ∀ p i j l : ℤ, (2 : ℤ) ∣ i + p → (2 : ℤ) ∣ j + p → (2 : ℤ) ∣ l + p →
      i.natAbs + j.natAbs + l.natAbs ≤ 2 → kmSTRDiff qh Complex.I x y z C p i j l = 0 := by
    intro p i j l hi hj hl hle
    obtain ⟨hp, hcases⟩ := ball2_even_cases hi hj hl hle
    rw [kmSTRDiff_even_shift _ _ _ _ _ _ hp]
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h0
    · exact he1
    · rw [← kmSTRDiff_reflect_I qh x y z C hqh0 0 2 0 0 (by omega) (by omega) (by omega)] at he1
      simpa using he1
    · exact he2
    · rw [← kmSTRDiff_reflect_I qh x y z C hqh0 0 0 2 0 (by omega) (by omega) (by omega)] at he2
      simpa using he2
    · exact he3
    · rw [← kmSTRDiff_reflect_I qh x y z C hqh0 0 0 0 2 (by omega) (by omega) (by omega)] at he3
      simpa using he3
  have hall := kmSTRDiff_eq_zero_of_ball2 hqh0 hqh Complex.I_ne_zero hx hy hz (by rwa [hqh2])
    (fun k => by rw [hqh2]; exact qBracket_I_zpow_ne_zero hq0 hq k)
    ⟨0, by simp⟩ C hball2 (Or.inl (kmSTRDiff_reflect_I qh x y z C hqh0))
    0 (2 * a) (2 * b) (2 * c) (by omega) (by omega) (by omega)
  have heq : kmSTRL qh Complex.I x y z 0 (2 * a) (2 * b) (2 * c) =
      C * kmVExt qh Complex.I (q / x) (2 * b) (2 * c) *
        kmVExt qh Complex.I (q / y) (2 * a) (2 * c) *
        kmVExt qh Complex.I (q / z) (2 * a) (2 * b) := by
    dsimp only [kmSTRDiff] at hall; rw [hqh2] at hall; exact sub_eq_zero.mp hall
  rw [hL_eq a b c, hVqx b c, hVqy a c, hVqz a b, hqh2] at heq
  apply mul_left_cancel₀ hPL0
  rw [heq]; dsimp only [C, P_R, K]; field_simp [hPR0]

/-- **Star-Triangle Relation for the Rational Kashiwara–Miwa Model at $\gamma^2 = -q$**
(Section 5.5, eq. `KMSTR`, eq. 5.28): for $q \ne 0$, $\gamma^2 = -q$, $x, y, z \in \mathbb{C}$
with $|x|, |y|, |z| < 1$ and $xyz = q$, and for all integer spins $a, b, c \in \mathbb{Z}$,
$$\sum_{d \in \mathbb{Z}} S_d\, V_x(a, d)\, V_y(b, d)\, V_z(c, d)
  = \frac{\kappa(x)\kappa(y)\kappa(z)}{\kappa(1)}\,
    V_{q/x}(b, c)\, V_{q/y}(a, c)\, V_{q/z}(a, b),$$
where $\kappa(u) = \kappa^{(i q^{1/2})}(u)$ (`kmKappaIQh`). -/
theorem km_star_triangle_gamma_I_qh {q γ x y z : ℂ} (hq0 : q ≠ 0) (hγ : γ ^ 2 = -q)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hxyz : x * y * z = q) (a b c : ℤ) :
    (∑' d : ℤ, kmS q γ d * kmV q γ x a d * kmV q γ y b d * kmV q γ z c d) =
      (kmKappaIQh q x * kmKappaIQh q y * kmKappaIQh q z / kmKappaIQh q 1) *
        kmV q γ (q / x) b c * kmV q γ (q / y) a c * kmV q γ (q / z) a b := by
  obtain ⟨hx0, hy0, hz0, hq, hqx_lo, hqy_lo, hqz_lo⟩ := km_st_bounds hq0 hx hy hz hxyz
  set qh := -Complex.I * γ
  have hqh2 : qh ^ 2 = q := by
    dsimp only [qh]; rw [mul_pow, neg_sq, Complex.I_sq, hγ]; ring
  have hγ_eq : γ = Complex.I * qh := by
    dsimp only [qh]; rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
  have hqh0 : qh ≠ 0 := fun h => hq0 (by rw [← hqh2, h, zero_pow two_ne_zero])
  have hγ0 : γ ≠ 0 := by rw [hγ_eq]; exact mul_ne_zero Complex.I_ne_zero hqh0
  have hqh : ‖qh‖ < 1 := by
    have hsq : ‖qh‖ ^ 2 < 1 := by rw [← norm_pow, hqh2]; exact hq
    nlinarith [norm_nonneg qh]
  have hqu_b : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 1 → ‖q‖ < ‖q / u‖ := fun u hu0 hhi => by
    rw [norm_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hu0)).mpr (by nlinarith [norm_pos_iff.mpr hq0])
  obtain ⟨hVx0, hVx⟩ := kmVExt_even_all hqh0 hqh (Or.inr hγ_eq) hx0 (by rwa [hqh2])
  obtain ⟨hVy0, hVy⟩ := kmVExt_even_all hqh0 hqh (Or.inr hγ_eq) hy0 (by rwa [hqh2])
  obtain ⟨hVz0, hVz⟩ := kmVExt_even_all hqh0 hqh (Or.inr hγ_eq) hz0 (by rwa [hqh2])
  obtain ⟨hVqx0, hVqx⟩ := kmVExt_even_all hqh0 hqh (Or.inr hγ_eq) (div_ne_zero hq0 hx0)
    (by rw [hqh2]; exact hqu_b x hx0 hx)
  obtain ⟨hVqy0, hVqy⟩ := kmVExt_even_all hqh0 hqh (Or.inr hγ_eq) (div_ne_zero hq0 hy0)
    (by rw [hqh2]; exact hqu_b y hy0 hy)
  obtain ⟨hVqz0, hVqz⟩ := kmVExt_even_all hqh0 hqh (Or.inr hγ_eq) (div_ne_zero hq0 hz0)
    (by rw [hqh2]; exact hqu_b z hz0 hz)
  have hqBγ : qBracket γ ≠ 0 := by
    rw [hγ_eq]; simpa using qBracket_Iqh_zpow_ne_zero hqh0 hqh 0
  set K := kmKappaIQh q x * kmKappaIQh q y * kmKappaIQh q z / kmKappaIQh q 1
  set P_L := qBracket γ * kmVExt qh γ x 0 0 * kmVExt qh γ y 0 0 * kmVExt qh γ z 0 0
  set P_R := kmVExt qh γ (q / x) 0 0 * kmVExt qh γ (q / y) 0 0 * kmVExt qh γ (q / z) 0 0
  have hPL0 : P_L ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqBγ hVx0) hVy0) hVz0
  have hPR0 : P_R ≠ 0 := mul_ne_zero (mul_ne_zero hVqx0 hVqy0) hVqz0
  set C := P_L / P_R * K
  have hL_eq : ∀ i j l : ℤ, kmSTRL qh γ x y z 0 (2 * i) (2 * j) (2 * l) =
      P_L * ∑' d : ℤ, kmS q γ d * kmV q γ x i d * kmV q γ y j d * kmV q γ z l d := fun i j l => by
    rw [kmSTRL_def, ← tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [add_zero, hVx i d, hVy j d, hVz l d, hqh2, kmS_def]
    dsimp only [P_L]; field_simp [hqBγ]
  have h0 : kmSTRDiff qh (Complex.I * qh) x y z C 0 0 0 0 = 0 := by
    rw [← hγ_eq]; dsimp only [kmSTRDiff]
    have hL0 := hL_eq 0 0 0; simp only [mul_zero] at hL0
    rw [hL0, km_star_triangle_zero_I_qh hq0 hγ hx hy hz hxyz, hqh2]
    dsimp only [C, P_R, K]; field_simp [hPR0]; ring
  have hqB : ∀ k : ℤ, qBracket (Complex.I * qh * (qh ^ 2) ^ k) ≠ 0 :=
    qBracket_Iqh_zpow_ne_zero hqh0 hqh
  have hγn : ∃ s : ℤ, ‖(Complex.I * qh) ^ 2‖ = ‖qh ^ 2‖ ^ s :=
    ⟨1, by rw [mul_pow, Complex.I_sq, zpow_one]; simp⟩
  have hxyz' : x * y * z = qh ^ 2 := by rwa [hqh2]
  obtain ⟨hm2_x, hm1_p1_m1⟩ := kmSTRDiff_base_I_qh hqh0 hqh hx hy hz hxyz' h0
  obtain ⟨hm2_y, _⟩ := kmSTRDiff_base_I_qh hqh0 hqh hy hx hz (by linear_combination hxyz')
    (by rwa [kmSTRDiff_swap_xy])
  rw [kmSTRDiff_swap_xy] at hm2_y
  obtain ⟨hm2_z, _⟩ := kmSTRDiff_base_I_qh hqh0 hqh hz hy hx (by linear_combination hxyz')
    (by rw [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz, kmSTRDiff_swap_xy]; exact h0)
  rw [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz, kmSTRDiff_swap_xy] at hm2_z
  have h2_eq : ∀ u v w, kmSTRDiff qh (Complex.I * qh) x y z C 2 u v w =
      kmSTRDiff qh (Complex.I * qh) x y z C 0 u v w :=
    fun u v w => kmSTRDiff_even_shift _ _ _ _ _ _ (by norm_num : (2 : ℤ) ∣ 2) u v w
  have hp1_m1_m1 : kmSTRDiff qh (Complex.I * qh) x y z C 1 1 (-1) (-1) = 0 := by
    have := kmSTRDiff_reflect_I_qh qh x y z C hqh0 0 (-2) 0 0 (by omega) (by omega) (by omega)
    simpa [hm2_x] using this
  have h1_m1_1 : kmSTRDiff qh (Complex.I * qh) x y z C 1 1 (-1) 1 = 0 := by
    have h := (kmSTRDiff_step_iff hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0) hx hy hz hxyz'
      hqB hγn C 1 0 (-1) 0).mpr ⟨by simpa [h2_eq] using h0, by simpa [h2_eq] using hm2_y⟩
    simpa using h.1
  have hm1_1_1 : kmSTRDiff qh (Complex.I * qh) x y z C 1 (-1) 1 1 = 0 := by
    have h := (kmSTRDiff_step_iff hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0) hy hx hz
      (by linear_combination hxyz') hqB hγn C 1 0 (-1) 0).mpr
      ⟨by simpa [kmSTRDiff_swap_xy, h2_eq] using h0,
       by simpa [kmSTRDiff_swap_xy, h2_eq] using hm2_x⟩
    simpa [kmSTRDiff_swap_xy] using h.1
  have h1_1_m1 : kmSTRDiff qh (Complex.I * qh) x y z C 1 1 1 (-1) = 0 := by
    have h := kmSTRDiff_swap_yz qh (Complex.I * qh) x y z C 1 1 1 (-1)
    rw [← h]
    have h' := (kmSTRDiff_step_iff hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0) hx hz hy
      (by linear_combination hxyz') hqB hγn C 1 0 (-1) 0).mpr
      ⟨by simpa [kmSTRDiff_swap_yz, h2_eq] using h0,
       by simpa [kmSTRDiff_swap_yz, h2_eq] using hm2_z⟩
    simpa using h'.1
  have hp2_x : kmSTRDiff qh (Complex.I * qh) x y z C 0 2 0 0 = 0 := by
    have h := (kmSTRDiff_step_iff hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0) hx hy hz hxyz'
      hqB hγn C 0 1 0 (-1)).mpr ⟨by simpa using h1_1_m1, by simpa using hp1_m1_m1⟩
    simpa using h.1
  have hp2_y : kmSTRDiff qh (Complex.I * qh) x y z C 0 0 2 0 = 0 := by
    have h := (kmSTRDiff_step_iff hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0) hy hx hz
      (by linear_combination hxyz') hqB hγn C 0 1 0 (-1)).mpr
      ⟨by simpa [kmSTRDiff_swap_xy] using h1_1_m1,
       by simpa [kmSTRDiff_swap_xy] using hm1_p1_m1⟩
    simpa [kmSTRDiff_swap_xy] using h.1
  have hp2_z : kmSTRDiff qh (Complex.I * qh) x y z C 0 0 0 2 = 0 := by
    have h := (kmSTRDiff_step_iff hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0) hz hy hx
      (by linear_combination hxyz') hqB hγn C 0 1 0 (-1)).mpr
      ⟨by simpa [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz] using hm1_1_1,
       by
         have hsw := kmSTRDiff_reflect_I_qh qh x y z C hqh0 0 0 0 (-2)
           (by omega) (by omega) (by omega)
         have hm1_m1_1 : kmSTRDiff qh (Complex.I * qh) x y z C 1 (-1) (-1) 1 = 0 := by
           simpa [hm2_z] using hsw
         simpa [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz] using hm1_m1_1⟩
    simpa [kmSTRDiff_swap_xy, kmSTRDiff_swap_yz] using h.1
  have hball2 : ∀ p i j l : ℤ, (2 : ℤ) ∣ i + p → (2 : ℤ) ∣ j + p → (2 : ℤ) ∣ l + p →
      i.natAbs + j.natAbs + l.natAbs ≤ 2 →
      kmSTRDiff qh (Complex.I * qh) x y z C p i j l = 0 := by
    intro p i j l hi hj hl hle
    obtain ⟨hp, hcases⟩ := ball2_even_cases hi hj hl hle
    rw [kmSTRDiff_even_shift _ _ _ _ _ _ hp]
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h0
    · exact hp2_x
    · exact hm2_x
    · exact hp2_y
    · exact hm2_y
    · exact hp2_z
    · exact hm2_z
  have hall := kmSTRDiff_eq_zero_of_ball2 hqh0 hqh (mul_ne_zero Complex.I_ne_zero hqh0)
    hx hy hz hxyz' hqB hγn C hball2 (Or.inr (kmSTRDiff_reflect_I_qh qh x y z C hqh0))
    0 (2 * a) (2 * b) (2 * c) (by omega) (by omega) (by omega)
  rw [← hγ_eq] at hall
  have heq : kmSTRL qh γ x y z 0 (2 * a) (2 * b) (2 * c) =
      C * kmVExt qh γ (q / x) (2 * b) (2 * c) *
        kmVExt qh γ (q / y) (2 * a) (2 * c) *
        kmVExt qh γ (q / z) (2 * a) (2 * b) := by
    dsimp only [kmSTRDiff] at hall; rw [hqh2] at hall; exact sub_eq_zero.mp hall
  rw [hL_eq a b c, hVqx b c, hVqy a c, hVqz a b, hqh2] at heq
  apply mul_left_cancel₀ hPL0
  rw [heq]; dsimp only [C, P_R, K]; field_simp [hPR0]

/-- Unconditional non-vacuity witness for `km_star_triangle_gamma_I` at
$q = 1/8$, $x = y = z = 1/2$, $(a, b, c) = (1, 0, -1)$. -/
theorem km_star_triangle_nonvacuous_I :
    ∃ q x y z : ℂ, q ≠ 0 ∧ ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ ‖z‖ < 1 ∧ x * y * z = q ∧
      (∑' d : ℤ, kmS q Complex.I d * kmV q Complex.I x 1 d * kmV q Complex.I y 0 d *
          kmV q Complex.I z (-1) d) =
        (kmKappaI q x * kmKappaI q y * kmKappaI q z / kmKappaI q 1) *
          kmV q Complex.I (q / x) 0 (-1) * kmV q Complex.I (q / y) 1 (-1) *
          kmV q Complex.I (q / z) 1 0 := by
  refine ⟨(1 / 8 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ), by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  exact km_star_triangle_gamma_I (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1 0 (-1)

/-- Unconditional non-vacuity witness for `km_star_triangle_gamma_I_qh` at
$q = 1/16$, $\gamma = i/4$, $x = 1/4$, $y = z = 1/2$, $(a, b, c) = (1, -1, 0)$. -/
theorem km_star_triangle_nonvacuous_I_qh :
    ∃ q γ x y z : ℂ, q ≠ 0 ∧ γ ^ 2 = -q ∧ ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ ‖z‖ < 1 ∧ x * y * z = q ∧
      (∑' d : ℤ, kmS q γ d * kmV q γ x 1 d * kmV q γ y (-1) d * kmV q γ z 0 d) =
        (kmKappaIQh q x * kmKappaIQh q y * kmKappaIQh q z / kmKappaIQh q 1) *
          kmV q γ (q / x) (-1) 0 * kmV q γ (q / y) 1 0 * kmV q γ (q / z) 1 (-1) := by
  refine ⟨(1 / 16 : ℂ), Complex.I / 4, (1 / 4 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ), by norm_num,
    by rw [div_pow, Complex.I_sq]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_⟩
  exact km_star_triangle_gamma_I_qh (by norm_num) (by rw [div_pow, Complex.I_sq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (-1) 0

end Papers.arxiv_2508_12537
