module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.OneDimXYSpectrumBase

/-!
# Bogoliubov Modes and Commuting Parity Involutions for the 1D XY+Z Chain

This module constructs the complex Bogoliubov fermionic modes `fMode`, the commuting Hermitian
mode-parity involutions `qOp`, the diagonalization `oneDimXYZ_H_odd_eq_sum_qOp`, the mode-flip
operators `wOp`, and continuity of `qOp` in the coupling `J` for `arXiv:2510.07267v1`.

## Main declarations

- `Papers.arxiv_2510_07267.fMode`: Bogoliubov fermionic annihilation operator.
- `Papers.arxiv_2510_07267.qOp`: commuting Hermitian involution $Q_k(J) = 1 - 2 f_k^\dagger f_k$.
- `Papers.arxiv_2510_07267.oneDimXYZ_H_odd_eq_sum_qOp`: odd-sector decomposition
  $H_{\mathrm{odd}}(J) = \sum_k E_k(J) Q_k(J)$.
- `Papers.arxiv_2510_07267.wOp`: unitary mode-flip involution $W_k(J) = f_k + f_k^\dagger$.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2510_07267

section BogoliubovModes

open QuantumInformation

/-- Normalization denominator $\sqrt{2(1 + E_k^2)}$ for Bogoliubov modes. -/
def bogoDenom (n : ℕ) (J : ℝ) (k : Fin n) : ℝ :=
  Real.sqrt (2 * (1 + bogoliubovE n J k ^ 2))

lemma bogoDenom_def (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoDenom n J k = Real.sqrt (2 * (1 + bogoliubovE n J k ^ 2)) := by
  rfl

private lemma bogoDenom_pos (n : ℕ) (J : ℝ) (k : Fin n) : 0 < bogoDenom n J k :=
  Real.sqrt_pos.mpr (by positivity)

private lemma bogoDenom_sq (n : ℕ) (J : ℝ) (k : Fin n) :
    (bogoDenom n J k : ℂ) ^ 2 = 2 * (1 + (bogoliubovE n J k : ℂ) ^ 2) := by
  rw [bogoDenom, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast; ring

/-- Complex coefficient $u_k = -i / \sqrt{2(1 + E_k^2)}$ in the Bogoliubov mode. -/
def bogoU (n : ℕ) (J : ℝ) (k : Fin n) : ℂ :=
  -Complex.I / (bogoDenom n J k : ℂ)

lemma bogoU_def (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoU n J k = -Complex.I / (bogoDenom n J k : ℂ) := by
  rfl

/-- Real-valued coefficient $v_k = E_k / \sqrt{2(1 + E_k^2)}$ in the Bogoliubov mode. -/
def bogoV (n : ℕ) (J : ℝ) (k : Fin n) : ℂ :=
  (bogoliubovE n J k : ℂ) / (bogoDenom n J k : ℂ)

lemma bogoV_def (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoV n J k = (bogoliubovE n J k : ℂ) / (bogoDenom n J k : ℂ) := by
  rfl

private lemma star_bogoU (n : ℕ) (J : ℝ) (k : Fin n) :
    star (bogoU n J k) = Complex.I / (bogoDenom n J k : ℂ) := by
  simp [bogoU]

private lemma star_bogoV (n : ℕ) (J : ℝ) (k : Fin n) :
    star (bogoV n J k) = (bogoliubovE n J k : ℂ) / (bogoDenom n J k : ℂ) := by
  simp [bogoV]

private lemma bogoU_mul_negMod_add_bogoV (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoU n J k * bogoU n J (negMod k) + bogoV n J k * bogoV n J (negMod k) = 0 := by
  have hd1 : (bogoDenom n J k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bogoDenom_pos n J k).ne'
  have hd2 : (bogoDenom n J (negMod k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bogoDenom_pos n J (negMod k)).ne'
  rw [bogoU, bogoU, bogoV, bogoV]
  have hE : (bogoliubovE n J k : ℂ) * (bogoliubovE n J (negMod k) : ℂ) = 1 := by
    exact_mod_cast bogoliubovE_mul_negMod n J k
  field_simp [hd1, hd2]
  rw [Complex.I_sq, hE]; ring

private lemma star_bogoU_mul_self_add_bogoV (n : ℕ) (J : ℝ) (k : Fin n) :
    star (bogoU n J k) * bogoU n J k + star (bogoV n J k) * bogoV n J k = (1 / 2 : ℂ) := by
  have hd : (bogoDenom n J k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bogoDenom_pos n J k).ne'
  rw [star_bogoU, star_bogoV, bogoU, bogoV]
  field_simp [hd]
  rw [Complex.I_sq, bogoDenom_sq]
  ring

/-- Canonical fermionic Bogoliubov mode `fMode k J` annihilating an excitation at `k`. -/
def fMode {n : ℕ} (k : Fin n) (J : ℝ) : Mat n :=
  bogoU n J k • gA k + bogoV n J k • gB k

lemma fMode_def {n : ℕ} (k : Fin n) (J : ℝ) :
    fMode k J = bogoU n J k • gA k + bogoV n J k • gB k := by
  rfl

private lemma fMode_conjTranspose {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    (fMode k J)ᴴ = star (bogoU n J k) • gA (negMod k) + star (bogoV n J k) • gB (negMod k) := by
  rw [fMode, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    gA_conjTranspose hn0 k, gB_conjTranspose hn0 k]

private lemma linear_majorana_anticomm {n : ℕ} (hn0 : 0 < n) (a₁ b₁ a₂ b₂ : ℂ) (k l : Fin n) :
    (a₁ • gA k + b₁ • gB k) * (a₂ • gA l + b₂ • gB l) +
      (a₂ • gA l + b₂ • gB l) * (a₁ • gA k + b₁ • gB k) =
    if k = negMod l then (2 * (a₁ * a₂ + b₁ * b₂)) • 1 else 0 := by
  have hmul : ∀ (u₁ v₁ u₂ v₂ : ℂ) (k₁ l₁ : Fin n),
      (u₁ • gA k₁ + v₁ • gB k₁) * (u₂ • gA l₁ + v₂ • gB l₁) =
      (u₁ * u₂) • (gA k₁ * gA l₁) + (u₁ * v₂) • (gA k₁ * gB l₁) +
      (v₁ * u₂) • (gB k₁ * gA l₁) + (v₁ * v₂) • (gB k₁ * gB l₁) := by
    intro u₁ v₁ u₂ v₂ k₁ l₁
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  rw [hmul a₁ b₁ a₂ b₂ k l, hmul a₂ b₂ a₁ b₁ l k]
  have h1 : (a₁ * a₂) • (gA k * gA l) + (a₂ * a₁) • (gA l * gA k) =
      (a₁ * a₂) • (gA k * gA l + gA l * gA k) := by
    rw [mul_comm a₂ a₁, smul_add]
  have h2 : (b₁ * b₂) • (gB k * gB l) + (b₂ * b₁) • (gB l * gB k) =
      (b₁ * b₂) • (gB k * gB l + gB l * gB k) := by
    rw [mul_comm b₂ b₁, smul_add]
  have h3 : (a₁ * b₂) • (gA k * gB l) + (b₂ * a₁) • (gB l * gA k) = 0 := by
    rw [mul_comm b₂ a₁, ← smul_add, gA_gB_anticomm, smul_zero]
  have h4 : (b₁ * a₂) • (gB k * gA l) + (a₂ * b₁) • (gA l * gB k) = 0 := by
    rw [mul_comm b₁ a₂, ← smul_add, add_comm (gB k * gA l), gA_gB_anticomm, smul_zero]
  have hre : ∀ A B C D E F G H : Mat n,
      (A + B + C + D) + (E + F + G + H) = (A + E) + (B + G) + (C + F) + (D + H) := by
    intros; abel
  rw [hre, h1, h2, h3, h4, gA_anticomm hn0 k l, gB_anticomm hn0 k l]
  split_ifs
  · rw [add_zero, add_zero, smul_smul, smul_smul, ← add_smul]; congr 1; ring
  · simp

private lemma fMode_anticomm {n : ℕ} (hn0 : 0 < n) (k l : Fin n) (J : ℝ) :
    fMode k J * fMode l J + fMode l J * fMode k J = 0 := by
  rw [fMode, fMode, linear_majorana_anticomm hn0]
  split_ifs with hkl
  · subst hkl
    rw [mul_comm (bogoU n J (negMod l)), mul_comm (bogoV n J (negMod l)),
      bogoU_mul_negMod_add_bogoV, mul_zero, zero_smul]
  · rfl

private lemma fMode_conjTranspose_anticomm {n : ℕ} (hn0 : 0 < n) (k l : Fin n) (J : ℝ) :
    (fMode k J)ᴴ * fMode l J + fMode l J * (fMode k J)ᴴ = if k = l then 1 else 0 := by
  rw [fMode_conjTranspose hn0, fMode, linear_majorana_anticomm hn0]
  simp_rw [(negMod_injective n).eq_iff]
  split_ifs with hkl
  · subst hkl
    rw [star_bogoU_mul_self_add_bogoV, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  · rfl

private lemma fMode_mul_self {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    fMode k J * fMode k J = 0 := by
  have h := fMode_anticomm hn0 k k J
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (two_ne_zero' ℂ)

private lemma fMode_conjTranspose_mul_self {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    (fMode k J)ᴴ * (fMode k J)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (fMode_mul_self hn0 k J)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h

private lemma bogo_inv_aux {n : ℕ} (J : ℝ) (k : Fin n) :
    star (bogoU n J k) * bogoU n J k + bogoU n J (negMod k) * star (bogoU n J (negMod k)) =
        (1 / 2 : ℂ) ∧
      star (bogoU n J k) * bogoV n J k + bogoU n J (negMod k) * star (bogoV n J (negMod k)) = 0 ∧
      star (bogoV n J k) * bogoV n J k + bogoV n J (negMod k) * star (bogoV n J (negMod k)) =
        (1 / 2 : ℂ) ∧
      star (bogoV n J k) * bogoU n J k + bogoV n J (negMod k) * star (bogoU n J (negMod k)) =
        0 := by
  have h1 : (bogoDenom n J k : ℂ) ^ 2 = 2 * (1 + (bogoliubovE n J k : ℂ) ^ 2) :=
    bogoDenom_sq n J k
  have h2 : (bogoDenom n J (negMod k) : ℂ) ^ 2 =
      2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2) := bogoDenom_sq n J (negMod k)
  have hE : (bogoliubovE n J k : ℂ) * (bogoliubovE n J (negMod k) : ℂ) = 1 := by
    exact_mod_cast bogoliubovE_mul_negMod n J k
  have h1E : 1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2 ≠ 0 := by
    have : 0 < 1 + bogoliubovE n J (negMod k) ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h1E0 : 1 + (bogoliubovE n J k : ℂ) ^ 2 ≠ 0 := by
    have : 0 < 1 + bogoliubovE n J k ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hrat1 : 1 / (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2)) =
      (bogoliubovE n J k : ℂ) ^ 2 / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2)) := by
    field_simp [h1E, h1E0]
    calc 1 + (bogoliubovE n J k : ℂ) ^ 2
        = ((bogoliubovE n J k : ℂ) * (bogoliubovE n J (negMod k) : ℂ)) ^ 2 +
            (bogoliubovE n J k : ℂ) ^ 2 := by rw [hE, one_pow]
      _ = (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2) * (bogoliubovE n J k : ℂ) ^ 2 := by ring
  have hrat2 : (bogoliubovE n J (negMod k) : ℂ) / (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2)) =
      (bogoliubovE n J k : ℂ) / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2)) := by
    field_simp [h1E, h1E0]
    calc (bogoliubovE n J (negMod k) : ℂ) * (1 + (bogoliubovE n J k : ℂ) ^ 2)
        = (bogoliubovE n J (negMod k) : ℂ) +
            ((bogoliubovE n J k : ℂ) * (bogoliubovE n J (negMod k) : ℂ)) *
              (bogoliubovE n J k : ℂ) := by ring
      _ = (bogoliubovE n J (negMod k) : ℂ) + (bogoliubovE n J k : ℂ) := by rw [hE, one_mul]
      _ = (bogoliubovE n J k : ℂ) +
            ((bogoliubovE n J k : ℂ) * (bogoliubovE n J (negMod k) : ℂ)) *
              (bogoliubovE n J (negMod k) : ℂ) := by rw [hE, one_mul]; ring
      _ = (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2) * (bogoliubovE n J k : ℂ) := by ring
  have hrat3 : (bogoliubovE n J (negMod k) : ℂ) ^ 2 /
      (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2)) =
      1 / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2)) := by
    field_simp [h1E, h1E0]
    calc (bogoliubovE n J (negMod k) : ℂ) ^ 2 * (1 + (bogoliubovE n J k : ℂ) ^ 2)
        = (bogoliubovE n J (negMod k) : ℂ) ^ 2 +
            ((bogoliubovE n J k : ℂ) * (bogoliubovE n J (negMod k) : ℂ)) ^ 2 := by ring
      _ = 1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2 := by rw [hE, one_pow]; ring
  rw [star_bogoU, star_bogoU, star_bogoV, star_bogoV, bogoU, bogoU, bogoV, bogoV]
  have hi : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hi' : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, h1, h2, hi, hi', hrat1]
    field_simp [h1E0]
  · rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, h1, h2]
    calc (Complex.I * (bogoliubovE n J k : ℂ)) / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2)) +
          (-Complex.I * (bogoliubovE n J (negMod k) : ℂ)) /
            (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2))
        = Complex.I * ((bogoliubovE n J k : ℂ) / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2))) -
          Complex.I * ((bogoliubovE n J (negMod k) : ℂ) /
            (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2))) := by ring
      _ = 0 := by rw [hrat2, sub_self]
  · rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, ← sq, ← sq, h1, h2, hrat3]
    field_simp [h1E0]; ring
  · rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, h1, h2]
    calc ((bogoliubovE n J k : ℂ) * -Complex.I) / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2)) +
          ((bogoliubovE n J (negMod k) : ℂ) * Complex.I) /
            (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2))
        = (-Complex.I) * ((bogoliubovE n J k : ℂ) / (2 * (1 + (bogoliubovE n J k : ℂ) ^ 2))) +
          Complex.I * ((bogoliubovE n J (negMod k) : ℂ) /
            (2 * (1 + (bogoliubovE n J (negMod k) : ℂ) ^ 2))) := by ring
      _ = 0 := by rw [hrat2]; ring

lemma gA_eq_fMode {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    gA k = (2 : ℂ) • (star (bogoU n J k) • fMode k J +
      bogoU n J (negMod k) • (fMode (negMod k) J)ᴴ) := by
  obtain ⟨h1, h2, _, _⟩ := bogo_inv_aux J k
  rw [fMode, fMode_conjTranspose hn0, negMod_negMod]
  simp only [smul_add, smul_smul]
  rw [show ∀ A B C D : Mat n, (A + B) + (C + D) = (A + C) + (B + D) by intros; abel]
  rw [← add_smul, ← add_smul, ← mul_add, ← mul_add, h1, h2]
  norm_num

lemma gB_eq_fMode {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    gB k = (2 : ℂ) • (star (bogoV n J k) • fMode k J +
      bogoV n J (negMod k) • (fMode (negMod k) J)ᴴ) := by
  obtain ⟨_, _, h3, h4⟩ := bogo_inv_aux J k
  rw [fMode, fMode_conjTranspose hn0, negMod_negMod]
  simp only [smul_add, smul_smul]
  rw [show ∀ A B C D : Mat n, (A + B) + (C + D) = (A + C) + (B + D) by intros; abel]
  rw [← add_smul, ← add_smul, ← mul_add, ← mul_add, h3, h4]
  norm_num

/-- Parity involution $Q_k = I - 2 f_k^\dagger f_k$ associated with Bogoliubov mode `k`. -/
def qOp {n : ℕ} (k : Fin n) (J : ℝ) : Mat n :=
  1 - (2 : ℂ) • ((fMode k J)ᴴ * fMode k J)

lemma qOp_def {n : ℕ} (k : Fin n) (J : ℝ) :
    qOp k J = 1 - (2 : ℂ) • ((fMode k J)ᴴ * fMode k J) := by
  rfl

lemma qOp_isHermitian {n : ℕ} (k : Fin n) (J : ℝ) : (qOp k J).IsHermitian := by
  rw [Matrix.IsHermitian, qOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show star (2 : ℂ) = 2 by simp]

lemma qOp_mul_self {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    qOp k J * qOp k J = 1 := by
  let N := (fMode k J)ᴴ * fMode k J
  have hNN : N * N = N := by
    have hac : fMode k J * (fMode k J)ᴴ = 1 - N := by
      have h := fMode_conjTranspose_anticomm hn0 k k J
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    calc N * N = (fMode k J)ᴴ * (fMode k J * (fMode k J)ᴴ) * fMode k J := by
          simp only [N, Matrix.mul_assoc]
      _ = (fMode k J)ᴴ * (1 - N) * fMode k J := by rw [hac]
      _ = (fMode k J)ᴴ * fMode k J -
          ((fMode k J)ᴴ * (fMode k J)ᴴ) * (fMode k J * fMode k J) := by
          simp only [N, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = N := by rw [fMode_mul_self hn0 k J, fMode_conjTranspose_mul_self hn0 k J, mul_zero,
          sub_zero]
  change (1 - (2 : ℂ) • N) * (1 - (2 : ℂ) • N) = 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNN]
  rw [show (2 : ℂ) * 2 = 4 by norm_num,
    show (4 : ℂ) • N = (2 : ℂ) • N + (2 : ℂ) • N by rw [← add_smul]; norm_num]
  abel

lemma fMode_commute_qOp_ne {n : ℕ} (hn0 : 0 < n) {k l : Fin n} (hkl : k ≠ l) (J : ℝ) :
    Commute (fMode l J) (qOp k J) ∧ Commute ((fMode l J)ᴴ) (qOp k J) := by
  have h1 : fMode l J * (fMode k J)ᴴ = -((fMode k J)ᴴ * fMode l J) := by
    have h := fMode_conjTranspose_anticomm hn0 k l J
    simp only [hkl, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  have h2 : fMode l J * fMode k J = -(fMode k J * fMode l J) :=
    eq_neg_of_add_eq_zero_left (fMode_anticomm hn0 l k J)
  have h3 : (fMode l J)ᴴ * (fMode k J)ᴴ = -((fMode k J)ᴴ * (fMode l J)ᴴ) := by
    have := congrArg Matrix.conjTranspose (fMode_anticomm hn0 k l J)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have h4 : (fMode l J)ᴴ * fMode k J = -(fMode k J * (fMode l J)ᴴ) := by
    have h := fMode_conjTranspose_anticomm hn0 l k J
    simp only [hkl.symm, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  constructor
  · rw [commute_iff_eq, qOp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    calc fMode l J * ((fMode k J)ᴴ * fMode k J)
        = (fMode l J * (fMode k J)ᴴ) * fMode k J := (Matrix.mul_assoc _ _ _).symm
      _ = (-((fMode k J)ᴴ * fMode l J)) * fMode k J := by rw [h1]
      _ = -((fMode k J)ᴴ * (fMode l J * fMode k J)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = (fMode k J)ᴴ * fMode k J * fMode l J := by
          rw [h2, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  · rw [commute_iff_eq, qOp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    calc (fMode l J)ᴴ * ((fMode k J)ᴴ * fMode k J)
        = ((fMode l J)ᴴ * (fMode k J)ᴴ) * fMode k J := (Matrix.mul_assoc _ _ _).symm
      _ = (-((fMode k J)ᴴ * (fMode l J)ᴴ)) * fMode k J := by rw [h3]
      _ = -((fMode k J)ᴴ * ((fMode l J)ᴴ * fMode k J)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = (fMode k J)ᴴ * fMode k J * (fMode l J)ᴴ := by
          rw [h4, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

lemma qOp_commute {n : ℕ} (hn0 : 0 < n) (k l : Fin n) (J : ℝ) :
    Commute (qOp k J) (qOp l J) := by
  by_cases hkl : k = l
  · subst hkl; rfl
  · obtain ⟨hc1, hc2⟩ := fMode_commute_qOp_ne hn0 (Ne.symm hkl) J
    rw [commute_iff_eq]
    calc qOp k J * qOp l J
        = (1 - (2 : ℂ) • ((fMode k J)ᴴ * fMode k J)) * qOp l J := rfl
      _ = qOp l J - (2 : ℂ) • ((fMode k J)ᴴ * (fMode k J * qOp l J)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = qOp l J - (2 : ℂ) • ((fMode k J)ᴴ * (qOp l J * fMode k J)) := by rw [hc1.eq]
      _ = qOp l J - (2 : ℂ) • (((fMode k J)ᴴ * qOp l J) * fMode k J) := by
          rw [Matrix.mul_assoc]
      _ = qOp l J - (2 : ℂ) • ((qOp l J * (fMode k J)ᴴ) * fMode k J) := by rw [hc2.eq]
      _ = qOp l J * (1 - (2 : ℂ) • ((fMode k J)ᴴ * fMode k J)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]

lemma qOp_anticomm_fMode {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    qOp k J * fMode k J + fMode k J * qOp k J = 0 ∧
      qOp k J * (fMode k J)ᴴ + (fMode k J)ᴴ * qOp k J = 0 := by
  have hf := fMode_mul_self hn0 k J
  have hac : fMode k J * (fMode k J)ᴴ = 1 - (fMode k J)ᴴ * fMode k J := by
    have h := fMode_conjTranspose_anticomm hn0 k k J
    simp only [↓reduceIte] at h
    exact eq_sub_of_add_eq' h
  have h1 : qOp k J * fMode k J = fMode k J := by
    rw [qOp, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hf, Matrix.mul_zero,
      smul_zero, sub_zero]
  have h2 : fMode k J * qOp k J = -fMode k J := by
    rw [qOp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hac,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hf, Matrix.mul_zero, sub_zero,
      two_smul, sub_add_cancel_left]
  constructor
  · rw [h1, h2, add_neg_cancel]
  · have h3 := congrArg Matrix.conjTranspose h2
    rw [Matrix.conjTranspose_mul, (qOp_isHermitian k J).eq, Matrix.conjTranspose_neg] at h3
    have h4 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, (qOp_isHermitian k J).eq] at h4
    rw [h3, h4, neg_add_cancel]

private lemma qOp_expand {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    qOp k J = 1 - (1 / (1 + (bogoliubovE n J k : ℂ) ^ 2)) • (gA (negMod k) * gA k) -
      ((bogoliubovE n J k : ℂ) ^ 2 / (1 + (bogoliubovE n J k : ℂ) ^ 2)) • (gB (negMod k) * gB k) -
      (Complex.I * (bogoliubovE n J k : ℂ) / (1 + (bogoliubovE n J k : ℂ) ^ 2)) •
        (gA (negMod k) * gB k + gA k * gB (negMod k)) := by
  have hd : 1 + (bogoliubovE n J k : ℂ) ^ 2 ≠ 0 := by
    have : 0 < 1 + bogoliubovE n J k ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hsq : (bogoDenom n J k : ℂ) ^ 2 = 2 * (1 + (bogoliubovE n J k : ℂ) ^ 2) :=
    bogoDenom_sq n J k
  have hba : gB (negMod k) * gA k = -(gA k * gB (negMod k)) :=
    eq_neg_of_add_eq_zero_right (gA_gB_anticomm k (negMod k))
  have hprod : (fMode k J)ᴴ * fMode k J =
      (star (bogoU n J k) * bogoU n J k) • (gA (negMod k) * gA k) +
      (star (bogoV n J k) * bogoV n J k) • (gB (negMod k) * gB k) +
      (star (bogoU n J k) * bogoV n J k) • (gA (negMod k) * gB k) +
      (-star (bogoV n J k) * bogoU n J k) • (gA k * gB (negMod k)) := by
    rw [fMode_conjTranspose hn0, fMode, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul, smul_smul, hba, smul_neg, ← neg_smul, ← neg_mul]
    abel
  have h2uu : (2 : ℂ) * (star (bogoU n J k) * bogoU n J k) =
      1 / (1 + (bogoliubovE n J k : ℂ) ^ 2) := by
    rw [star_bogoU, bogoU, div_mul_div_comm, ← sq, hsq,
      show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
    field_simp [hd]
  have h2vv : (2 : ℂ) * (star (bogoV n J k) * bogoV n J k) =
      (bogoliubovE n J k : ℂ) ^ 2 / (1 + (bogoliubovE n J k : ℂ) ^ 2) := by
    rw [star_bogoV, bogoV, div_mul_div_comm, ← sq, ← sq, hsq]
    field_simp [hd]
  have h2uv : (2 : ℂ) * (star (bogoU n J k) * bogoV n J k) =
      Complex.I * (bogoliubovE n J k : ℂ) / (1 + (bogoliubovE n J k : ℂ) ^ 2) := by
    rw [star_bogoU, bogoV, div_mul_div_comm, ← sq, hsq]
    field_simp [hd]
  have h2vu : (2 : ℂ) * (-star (bogoV n J k) * bogoU n J k) =
      Complex.I * (bogoliubovE n J k : ℂ) / (1 + (bogoliubovE n J k : ℂ) ^ 2) := by
    rw [star_bogoV, bogoU, neg_div, neg_mul_neg, div_mul_div_comm, ← sq, hsq]
    field_simp [hd]
  rw [qOp, hprod]
  simp only [smul_add, smul_smul, h2uu, h2vv, h2uv, h2vu]
  abel

lemma oneDimXYZ_H_odd_eq_sum_qOp {n : ℕ} (hn0 : 0 < n) (hn1 : n ≠ 1) (J : ℝ) :
    oneDimXYZ_H_odd n J = ∑ k : Fin n, (bogoliubovE n J k : ℂ) • qOp k J := by
  have hpair : ∀ k : Fin n,
      (bogoliubovE n J k : ℂ) • qOp k J + (bogoliubovE n J (negMod k) : ℂ) • qOp (negMod k) J =
        (2 * ((J * keatingFreq n k : ℝ) : ℂ)) • (gB (negMod k) * gB k - 1) -
          Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k)) := by
    intro k
    rw [qOp_expand hn0 k J, qOp_expand hn0 (negMod k) J, negMod_negMod]
    set E : ℂ := (bogoliubovE n J k : ℂ)
    set E' : ℂ := (bogoliubovE n J (negMod k) : ℂ)
    have hE0 : E ≠ 0 := Complex.ofReal_ne_zero.mpr (bogoliubovE_ne_zero n J k)
    have hEE' : E * E' = 1 := by
      dsimp only [E, E']
      exact_mod_cast bogoliubovE_mul_negMod n J k
    have hE' : E' = 1 / E := eq_div_of_mul_eq hE0 (by rw [mul_comm, hEE'])
    have hd0 : 1 + E ^ 2 ≠ 0 := by
      have : 0 < 1 + bogoliubovE n J k ^ 2 := by positivity
      dsimp only [E]
      exact_mod_cast this.ne'
    have hd0' : E ^ 2 + 1 ≠ 0 := by rw [add_comm]; exact hd0
    have hEE2 : 1 + E' ^ 2 = (1 + E ^ 2) / E ^ 2 := by
      rw [hE']; field_simp [hE0]; ring
    have hsub : E' - E = 2 * ((J * keatingFreq n k : ℝ) : ℂ) := by
      dsimp only [E, E']
      exact_mod_cast bogoliubovE_sub_negMod n J k
    have hgA_anti : gA (negMod k) * gA k + gA k * gA (negMod k) = (2 : ℂ) • 1 := by
      simpa using gA_anticomm hn0 (negMod k) k
    have hgB_anti : gB k * gB (negMod k) = (2 : ℂ) • 1 - gB (negMod k) * gB k := by
      have h := gB_anticomm hn0 k (negMod k)
      rw [negMod_negMod] at h
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq h
    simp only [smul_sub, smul_smul]
    rw [hgB_anti, smul_sub, smul_smul]
    have hga : -((E * (1 / (1 + E ^ 2))) • (gA (negMod k) * gA k)) -
        ((E' * (1 / (1 + E' ^ 2))) • (gA k * gA (negMod k))) =
        -((2 * E / (1 + E ^ 2)) • (1 : Mat n)) := by
      have hc : E' * (1 / (1 + E' ^ 2)) = E * (1 / (1 + E ^ 2)) := by
        rw [hEE2, hE']; field_simp [hE0, hd0, hd0']
      rw [hc, ← neg_add', ← smul_add, hgA_anti, smul_smul]
      congr 1; ring
    have h1_c : E + E' - (2 * E / (1 + E ^ 2)) - (E' * (E' ^ 2 / (1 + E' ^ 2))) * 2 =
        -(2 * ((J * keatingFreq n k : ℝ) : ℂ)) := by
      rw [← hsub, hEE2, hE']
      field_simp [hE0, hd0, hd0']
      ring
    have hB_c : -(E * (E ^ 2 / (1 + E ^ 2))) + E' * (E' ^ 2 / (1 + E' ^ 2)) =
        2 * ((J * keatingFreq n k : ℝ) : ℂ) := by
      rw [← hsub, hEE2, hE']
      field_simp [hE0, hd0, hd0']
      ring
    have hAB_c : E * (Complex.I * E / (1 + E ^ 2)) + E' * (Complex.I * E' / (1 + E' ^ 2)) =
        Complex.I := by
      rw [hEE2, hE']
      field_simp [hE0, hd0, hd0']
      ring
    have hcomb : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : Mat n,
        (x1 - x2 - x3 - x4) + (y1 - y2 - y3 - y4) =
          (x1 + y1) + (-x2 - y2) + (-x3 - y3) + (-x4 - y4) := by
      intros; abel
    rw [hcomb, hga]
    have hB : -((E * (E ^ 2 / (1 + E ^ 2))) • (gB (negMod k) * gB k)) -
        ((E' * (E' ^ 2 / (1 + E' ^ 2)) * 2) • (1 : Mat n) -
          (E' * (E' ^ 2 / (1 + E' ^ 2))) • (gB (negMod k) * gB k)) =
        (-((E' * (E' ^ 2 / (1 + E' ^ 2))) * 2)) • (1 : Mat n) +
          (-(E * (E ^ 2 / (1 + E ^ 2))) + E' * (E' ^ 2 / (1 + E' ^ 2))) •
            (gB (negMod k) * gB k) := by
      simp only [add_smul, neg_smul]; abel
    have hAB : -((E * (Complex.I * E / (1 + E ^ 2))) •
          (gA (negMod k) * gB k + gA k * gB (negMod k))) -
        ((E' * (Complex.I * E' / (1 + E' ^ 2))) •
          (gA k * gB (negMod k) + gA (negMod k) * gB k)) =
        -Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k)) := by
      rw [add_comm (gA k * gB (negMod k)), ← neg_add', ← add_smul, hAB_c, neg_smul]
    rw [hB, hAB]
    calc (E • (1 : Mat n) + E' • (1 : Mat n)) + -((2 * E / (1 + E ^ 2)) • (1 : Mat n)) +
          ((-((E' * (E' ^ 2 / (1 + E' ^ 2))) * 2)) • (1 : Mat n) +
            (-(E * (E ^ 2 / (1 + E ^ 2))) + E' * (E' ^ 2 / (1 + E' ^ 2))) •
              (gB (negMod k) * gB k)) +
          -Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k))
        = (E + E' - (2 * E / (1 + E ^ 2)) - (E' * (E' ^ 2 / (1 + E' ^ 2))) * 2) • (1 : Mat n) +
            (-(E * (E ^ 2 / (1 + E ^ 2))) + E' * (E' ^ 2 / (1 + E' ^ 2))) •
              (gB (negMod k) * gB k) -
            Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k)) := by
          simp only [add_smul, sub_smul, neg_smul]; abel
      _ = (-(2 * ((J * keatingFreq n k : ℝ) : ℂ))) • (1 : Mat n) +
            (2 * ((J * keatingFreq n k : ℝ) : ℂ)) • (gB (negMod k) * gB k) -
            Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k)) := by
          rw [h1_c, hB_c]
      _ = (2 * ((J * keatingFreq n k : ℝ) : ℂ)) • (gB (negMod k) * gB k) -
            (2 * ((J * keatingFreq n k : ℝ) : ℂ)) • (1 : Mat n) -
            Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k)) := by
          rw [neg_smul]; abel
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) ↦ hpair k)
  have heq_sum : (∑ x : Fin n, (bogoliubovE n J (negMod x) : ℂ) • qOp (negMod x) J) =
      ∑ x : Fin n, (bogoliubovE n J x : ℂ) • qOp x J :=
    Equiv.sum_comp (Equiv.ofBijective negMod (negMod_bijective n))
      (fun x ↦ (bogoliubovE n J x : ℂ) • qOp x J)
  rw [Finset.sum_add_distrib, heq_sum,
    ← two_smul ℂ (∑ k : Fin n, (bogoliubovE n J k : ℂ) • qOp k J)] at hsum
  have hsin_zero : (∑ k : Fin n, ((J * keatingFreq n k : ℝ) : ℂ)) = 0 := by
    have hs : (∑ k : Fin n, ((J * keatingFreq n k : ℝ) : ℂ)) =
        -∑ k : Fin n, ((J * keatingFreq n k : ℝ) : ℂ) := by
      calc (∑ k : Fin n, ((J * keatingFreq n k : ℝ) : ℂ))
          = ∑ k : Fin n, ((J * keatingFreq n (negMod k) : ℝ) : ℂ) :=
            (Equiv.sum_comp (Equiv.ofBijective negMod (negMod_bijective n))
              (fun k ↦ ((J * keatingFreq n k : ℝ) : ℂ))).symm
        _ = ∑ k : Fin n, -((J * keatingFreq n k : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [keatingFreq_negMod]; push_cast; ring
        _ = -∑ k : Fin n, ((J * keatingFreq n k : ℝ) : ℂ) := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ k : Fin n, ((J * keatingFreq n k : ℝ) : ℂ) = 0 := by
      calc (2 : ℂ) * _ = _ + _ := two_mul _
        _ = _ + -_ := by conv_lhs => rhs; rw [hs]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (two_ne_zero' ℂ)
  have hrhs : (∑ k : Fin n, ((2 * ((J * keatingFreq n k : ℝ) : ℂ)) • (gB (negMod k) * gB k - 1) -
        Complex.I • (gA (negMod k) * gB k + gA k * gB (negMod k)))) =
      (2 : ℂ) • oneDimXYZ_H_odd n J := by
    rw [oneDimXYZ_H_odd_eq_fourier hn0 hn1 J, Finset.sum_sub_distrib]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show (∑ k : Fin n, 2 * ((J * keatingFreq n k : ℝ) : ℂ)) = 0 by
      rw [← Finset.mul_sum, hsin_zero, mul_zero], zero_smul, sub_zero]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hAB_eq : (∑ k : Fin n, Complex.I • (gA k * gB (negMod k))) =
        ∑ k : Fin n, Complex.I • (gA (negMod k) * gB k) := by
      have heq_ab : (∑ k : Fin n, Complex.I • (gA (negMod k) * gB (negMod (negMod k)))) =
          ∑ k : Fin n, Complex.I • (gA k * gB (negMod k)) :=
        Equiv.sum_comp (Equiv.ofBijective negMod (negMod_bijective n))
          (fun k ↦ Complex.I • (gA k * gB (negMod k)))
      rw [← heq_ab]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [negMod_negMod]
    rw [hAB_eq, ← two_smul ℂ (∑ k : Fin n, Complex.I • (gA (negMod k) * gB k)), smul_sub]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  have h2 := hsum.trans hrhs
  have hhalf := congrArg ((2 : ℂ)⁻¹ • ·) h2
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at hhalf
  exact hhalf.symm

/-- Unitary Hermitian operator $W_k = f_k + f_k^\dagger$ flipping `qOp k J`. -/
def wOp {n : ℕ} (k : Fin n) (J : ℝ) : Mat n :=
  fMode k J + (fMode k J)ᴴ

lemma wOp_def {n : ℕ} (k : Fin n) (J : ℝ) :
    wOp k J = fMode k J + (fMode k J)ᴴ := by
  rfl

lemma wOp_mul_self {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    wOp k J * wOp k J = 1 := by
  rw [wOp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, fMode_mul_self hn0 k J,
    fMode_conjTranspose_mul_self hn0 k J, zero_add, add_zero, add_comm]
  have h := fMode_conjTranspose_anticomm hn0 k k J
  simpa using h

lemma wOp_conj_qOp_same {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    wOp k J * qOp k J * wOp k J = -qOp k J := by
  obtain ⟨h1, h2⟩ := qOp_anticomm_fMode hn0 k J
  have hanti : qOp k J * wOp k J = -(wOp k J * qOp k J) := by
    rw [wOp, Matrix.mul_add, Matrix.add_mul, eq_neg_of_add_eq_zero_left h1,
      eq_neg_of_add_eq_zero_left h2, neg_add]
  rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, wOp_mul_self hn0 k J,
    Matrix.one_mul]

lemma wOp_conj_qOp_ne {n : ℕ} (hn0 : 0 < n) {k l : Fin n} (hkl : k ≠ l) (J : ℝ) :
    wOp k J * qOp l J * wOp k J = qOp l J := by
  obtain ⟨hc1, hc2⟩ := fMode_commute_qOp_ne hn0 hkl.symm J
  have hcomm : Commute (wOp k J) (qOp l J) := by
    rw [commute_iff_eq, wOp, Matrix.add_mul, Matrix.mul_add, hc1.eq, hc2.eq]
  rw [hcomm.eq, Matrix.mul_assoc, wOp_mul_self hn0 k J, Matrix.mul_one]

lemma continuous_matrix_mul {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℂ}
    (hA : ∀ i j, Continuous (fun t ↦ A t i j)) (hB : ∀ i j, Continuous (fun t ↦ B t i j)) :
    ∀ i j, Continuous (fun t ↦ (A t * B t) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert x s hx ih =>
    have hterm : Continuous
        (fun t ↦ A t i x * B t x j + ∑ j_1 ∈ s, A t i j_1 * B t j_1 j) :=
      ((hA i x).mul (hB x j)).add ih
    simpa [Finset.sum_insert hx] using hterm

lemma continuous_qOp {n : ℕ} (k : Fin n) (a b : Fin n → Bool) :
    Continuous (fun t : ℝ ↦ qOp k t a b) := by
  have hE : ∀ l : Fin n, Continuous (fun t : ℝ ↦ bogoliubovE n t l) := fun l ↦ by
    simp only [bogoliubovE_def]
    exact (continuous_neg.mul continuous_const).sub
      (((continuous_id.mul continuous_const).pow 2).add continuous_const).sqrt
  have hden : ∀ l : Fin n, Continuous (fun t : ℝ ↦ (bogoDenom n t l : ℂ)) := fun l ↦
    Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.add ((hE l).pow 2))).sqrt
  have hU : ∀ l : Fin n, Continuous (fun t : ℝ ↦ bogoU n t l) := fun l ↦
    continuous_const.div (hden l) fun t ↦ Complex.ofReal_ne_zero.mpr (bogoDenom_pos n t l).ne'
  have hV : ∀ l : Fin n, Continuous (fun t : ℝ ↦ bogoV n t l) := fun l ↦
    (Complex.continuous_ofReal.comp (hE l)).div (hden l)
      fun t ↦ Complex.ofReal_ne_zero.mpr (bogoDenom_pos n t l).ne'
  have hf : ∀ a' b', Continuous (fun t : ℝ ↦ fMode k t a' b') := fun a' b' ↦ by
    simp only [fMode, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hU k).mul continuous_const).add ((hV k).mul continuous_const)
  have hfH : ∀ a' b', Continuous (fun t : ℝ ↦ (fMode k t)ᴴ a' b') := fun a' b' ↦ by
    simp only [Matrix.conjTranspose_apply]
    exact Complex.continuous_conj.comp (hf b' a')
  simp only [qOp, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.sub (continuous_const.mul (continuous_matrix_mul hfH hf a b))

end BogoliubovModes

end Papers.arxiv_2510_07267
