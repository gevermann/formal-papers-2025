module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2512_24812.ProjectiveStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Instability of the Periodic Pattern $13223122$ and Unstable Witness at $r = 1/10$

Section 7.2 of Castorrini & Dolmaire, `arXiv:2512.24812v2` (under standard Lean axioms): Eq.
`(7.15)`–`(7.24)`, Theorem 7.3 (`not_exists_isLocallyStableWordPoint_pat1322`), and Remark 7.4
witness at $r = 1/10$ (`exists_isPeriodicWordPoint_pat1322_one_tenth`). Source discrepancies:
none in
Section 7.2 (Eq. `(7.24)` clears $-r/64$ in `eigTestPoly2_1322J`).
-/

@[expose] public section
open Matrix Polynomial
open scoped Matrix RealInnerProductSpace Topology
namespace Papers.arxiv_2512_24812
noncomputable section
local notation "α" => restitutionAlpha
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
/-! ### Words, reduced collision matrix, characteristic polynomial, and Cardano discriminant -/
/-- Half-period branch word `1322` of the palindromic pattern `13223122`. -/
def pat1322HalfWord : List BranchSymbol := [.one, .three, .two, .two]
theorem pat1322HalfWord_def : pat1322HalfWord = [.one, .three, .two, .two] := rfl
/-- Periodic palindromic branch word `13223122` of Section 7.2. -/
def pat1322Word : List BranchSymbol := [.one, .three, .two, .two, .three, .one, .two, .two]
theorem pat1322Word_def :
    pat1322Word = [.one, .three, .two, .two, .three, .one, .two, .two] := rfl
@[simp, grind =] theorem pat1322Word_eq_append :
    pat1322Word = pat1322HalfWord ++ pat1322HalfWord.map BranchSymbol.swap13 := rfl
/-- Reduced half-period matrix $\widetilde{P}_{1322^J} = J P_2^2 P_3 P_1$ of Section 7.2. -/
def redMat1322J (r : ℝ) : M3 := revMatrixJ * wordMatrix r pat1322HalfWord
theorem redMat1322J_def (r : ℝ) : redMat1322J r = revMatrixJ * wordMatrix r pat1322HalfWord := rfl
/-- Coefficient of $\lambda^2$ in $\chi_{\widetilde{P}_{1322^J}}(\lambda)$ (Eq. `(7.15)`). -/
def charpolyCoeffB1322J (r : ℝ) : ℝ := (-7 * r ^ 8 + 42 * r ^ 7 - 18 * r ^ 6 - 58 * r ^ 5 +
  24 * r ^ 4 + 38 * r ^ 3 - 30 * r ^ 2 + 10 * r - 1) / 64
theorem charpolyCoeffB1322J_def (r : ℝ) : charpolyCoeffB1322J r = (-7 * r ^ 8 + 42 * r ^ 7 -
    18 * r ^ 6 - 58 * r ^ 5 + 24 * r ^ 4 + 38 * r ^ 3 - 30 * r ^ 2 + 10 * r - 1) / 64 := rfl
/-- Coefficient of $\lambda$ in $\chi_{\widetilde{P}_{1322^J}}(\lambda)$ (Eq. `(7.15)`). -/
def charpolyCoeffC1322J (r : ℝ) : ℝ := (-r ^ 14 + 10 * r ^ 13 - 30 * r ^ 12 + 38 * r ^ 11 +
  24 * r ^ 10 - 58 * r ^ 9 - 18 * r ^ 8 + 42 * r ^ 7 - 7 * r ^ 6) / 64
theorem charpolyCoeffC1322J_def (r : ℝ) : charpolyCoeffC1322J r = (-r ^ 14 + 10 * r ^ 13 - 30 *
    r ^ 12 + 38 * r ^ 11 + 24 * r ^ 10 - 58 * r ^ 9 - 18 * r ^ 8 + 42 * r ^ 7 - 7 * r ^ 6) / 64 :=
  rfl
/-- Monic cubic structure representing $\chi_{\widetilde{P}_{1322^J}}(\lambda)$ (Eq. `(7.15)`). -/
def cubic1322J (r : ℝ) : Cubic ℝ := ⟨1, charpolyCoeffB1322J r, charpolyCoeffC1322J r, r ^ 14⟩
theorem cubic1322J_def (r : ℝ) : cubic1322J r = ⟨1, charpolyCoeffB1322J r, charpolyCoeffC1322J r,
    r ^ 14⟩ := rfl
/-- Degree-$26$ reciprocal factor $Q_{\Delta_{1322^J}}(r)$ in Eq. `(7.18)`. -/
def discPoly1322J (r : ℝ) : ℝ := 49 * r ^ 26 - 1666 * r ^ 25 + 25057 * r ^ 24 - 221216 * r ^ 23 +
  1281770 * r ^ 22 - 5145140 * r ^ 21 + 14717738 * r ^ 20 - 31143328 * r ^ 19 + 54462799 * r ^ 18
  - 92352670 * r ^ 17 + 144006079 * r ^ 16 - 174418496 * r ^ 15 + 197859020 * r ^ 14 - 246451544 *
  r ^ 13 + 197859020 * r ^ 12 - 174418496 * r ^ 11 + 144006079 * r ^ 10 - 92352670 * r ^ 9 +
  54462799 * r ^ 8 - 31143328 * r ^ 7 + 14717738 * r ^ 6 - 5145140 * r ^ 5 + 1281770 * r ^ 4 -
  221216 * r ^ 3 + 25057 * r ^ 2 - 1666 * r + 49
theorem discPoly1322J_def (r : ℝ) : discPoly1322J r = 49 * r ^ 26 - 1666 * r ^ 25 + 25057 * r ^ 24 -
    221216 * r ^ 23 + 1281770 * r ^ 22 - 5145140 * r ^ 21 + 14717738 * r ^ 20 - 31143328 * r ^ 19 +
    54462799 * r ^ 18 - 92352670 * r ^ 17 + 144006079 * r ^ 16 - 174418496 * r ^ 15 + 197859020 * r
    ^ 14 - 246451544 * r ^ 13 + 197859020 * r ^ 12 - 174418496 * r ^ 11 + 144006079 * r ^ 10 -
    92352670 * r ^ 9 + 54462799 * r ^ 8 - 31143328 * r ^ 7 + 14717738 * r ^ 6 - 5145140 * r ^ 5 +
    1281770 * r ^ 4 - 221216 * r ^ 3 + 25057 * r ^ 2 - 1666 * r + 49 := rfl
/-- Cardano cubic discriminant $\Delta_{\chi_{\widetilde{P}_{1322^J}}}(r)$ from Eq. `(7.17)`. -/
def cardanoDiscr1322J (r : ℝ) : ℝ := -(1 / 108) * (cubic1322J r).discr
theorem cardanoDiscr1322J_def (r : ℝ) : cardanoDiscr1322J r = -(1 / 108) * (cubic1322J r).discr :=
  rfl
/-- Reciprocal factor $4096 (b(r) c(r) - r^{14}) / r^6$ defining `critR1322J_1` (Eq. `(7.19)`). -/
def critPoly1_1322J (r : ℝ) : ℝ := 7 * r ^ 16 - 112 * r ^ 15 + 648 * r ^ 14 - 1648 * r ^ 13 +
  1364 * r ^ 12 + 2672 * r ^ 11 - 5256 * r ^ 10 - 1936 * r ^ 9 + 4426 * r ^ 8 - 1936 * r ^ 7 -
  5256 * r ^ 6 + 2672 * r ^ 5 + 1364 * r ^ 4 - 1648 * r ^ 3 + 648 * r ^ 2 - 112 * r + 7
theorem critPoly1_1322J_def (r : ℝ) : critPoly1_1322J r = 7 * r ^ 16 - 112 * r ^ 15 + 648 * r ^ 14 -
    1648 * r ^ 13 + 1364 * r ^ 12 + 2672 * r ^ 11 - 5256 * r ^ 10 - 1936 * r ^ 9 + 4426 * r ^ 8 -
    1936 * r ^ 7 - 5256 * r ^ 6 + 2672 * r ^ 5 + 1364 * r ^ 4 - 1648 * r ^ 3 + 648 * r ^ 2 -
    112 * r + 7 := rfl
/-- Scaled evaluation $64 u^{-28} \chi_{\widetilde{P}_{1322^J}(u^3)}(-u^{14})$ for Eq. `(7.20)`. -/
def critPoly2_1322J (u : ℝ) : ℝ := u ^ 28 - 10 * u ^ 25 - 7 * u ^ 24 + 30 * u ^ 22 + 42 * u ^ 21 -
  38 * u ^ 19 - 18 * u ^ 18 - 24 * u ^ 16 - 58 * u ^ 15 + 58 * u ^ 13 + 24 * u ^ 12 + 18 * u ^ 10 +
  38 * u ^ 9 - 42 * u ^ 7 - 30 * u ^ 6 + 7 * u ^ 4 + 10 * u ^ 3 - 1
theorem critPoly2_1322J_def (u : ℝ) : critPoly2_1322J u = u ^ 28 - 10 * u ^ 25 - 7 * u ^ 24 +
    30 * u ^ 22 + 42 * u ^ 21 - 38 * u ^ 19 - 18 * u ^ 18 - 24 * u ^ 16 - 58 * u ^ 15 + 58 * u ^ 13
    + 24 * u ^ 12 + 18 * u ^ 10 + 38 * u ^ 9 - 42 * u ^ 7 - 30 * u ^ 6 + 7 * u ^ 4 + 10 * u ^ 3 -
    1 := rfl
/-- First eigenvector polynomial $Q_{1322^J,1}(r)$ from Eq. `(7.23)`. -/
def eigTestPoly1_1322J (r : ℝ) : ℝ :=
  r * (r - 1) ^ 2 / 32 * (r ^ 3 + r ^ 2 + r + 1) * (r ^ 2 - 6 * r + 1)
theorem eigTestPoly1_1322J_def (r : ℝ) : eigTestPoly1_1322J r =
    r * (r - 1) ^ 2 / 32 * (r ^ 3 + r ^ 2 + r + 1) * (r ^ 2 - 6 * r + 1) := rfl
/-- Second eigenvector polynomial $Q_{1322^J,2}(r)$ from Eq. `(7.24)`. -/
def eigTestPoly2_1322J (r : ℝ) : ℝ := -4 * r * (r ^ 3 + r ^ 2 + r + 1) * (r ^ 2 - 6 * r + 1)
theorem eigTestPoly2_1322J_def (r : ℝ) : eigTestPoly2_1322J r =
    -4 * r * (r ^ 3 + r ^ 2 + r + 1) * (r ^ 2 - 6 * r + 1) := rfl
private lemma redMat1322J_eq (r : ℝ) : redMat1322J r = Matrix.of ![
    ![(-10 * r ^ 7 + 24 * r ^ 6 + 50 * r ^ 5 - 6 * r ^ 3 + 8 * r ^ 2 - 2 * r) / 64, (5 * r ^ 8 -
      11 * r ^ 7 - 17 * r ^ 6 - 41 * r ^ 5 - 13 * r ^ 4 + 19 * r ^ 3 - 7 * r ^ 2 + r) / 64,
      (2 * r ^ 8 - 16 * r ^ 7 + 14 * r ^ 6 + 14 * r ^ 4 - 16 * r ^ 3 + 2 * r ^ 2) / 64],
    ![(-10 * r ^ 7 + 34 * r ^ 6 + 22 * r ^ 5 + 2 * r ^ 4 + 10 * r ^ 3 - 2 * r ^ 2 + 10 * r - 2) /
      64, (5 * r ^ 8 - 16 * r ^ 7 - 4 * r ^ 6 - 24 * r ^ 5 - 22 * r ^ 4 - 16 * r ^ 3 + 20 * r ^ 2 -
      8 * r + 1) / 64, (2 * r ^ 8 - 18 * r ^ 7 + 18 * r ^ 6 + 30 * r ^ 5 + 30 * r ^ 4 + 18 * r ^ 3
      - 18 * r ^ 2 + 2 * r) / 64],
    ![(-10 * r ^ 7 + 24 * r ^ 6 + 2 * r ^ 5 + 32 * r ^ 4 + 10 * r ^ 3 + 8 * r ^ 2 - 2 * r) / 64,
      (5 * r ^ 8 - 11 * r ^ 7 + 7 * r ^ 6 - r ^ 5 - 5 * r ^ 4 + 11 * r ^ 3 - 7 * r ^ 2 + r) / 64,
      (2 * r ^ 8 - 16 * r ^ 7 - 2 * r ^ 6 + 32 * r ^ 5 - 2 * r ^ 4 - 16 * r ^ 3 + 2 * r ^ 2) / 64]
    ] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [redMat1322J, pat1322HalfWord, bToBMatrix1_def, bToBMatrix2_def, bToBMatrix3_def,
      revMatrixJ_def, restitutionAlpha_def, Matrix.mul_apply, Fin.sum_univ_three]; ring)
/-- Exact characteristic polynomial of $\widetilde{P}_{1322^J}$ (Eq. `(7.15)`). -/
theorem charpoly_redMat1322J (r : ℝ) : (redMat1322J r).charpoly = (cubic1322J r).toPoly := by
  refine charpoly_fin_three_eq_cubic fun t ↦ ?_; rw [redMat1322J_eq, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val, charpolyCoeffB1322J, charpolyCoeffC1322J, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false]; ring
/-- Determinant of $\widetilde{P}_{1322^J}$ equals $-r^{14}$. -/
@[simp] theorem det_redMat1322J (r : ℝ) : (redMat1322J r).det = -r ^ 14 := by
  rw [redMat1322J_def, Matrix.det_mul, det_revMatrixJ]; simp [pat1322HalfWord]; ring
/-- Factorization of Cardano discriminant $\Delta_{\chi_{\widetilde{P}_{1322^J}}}$ (Eq. 7.17–18). -/
theorem cardanoDiscr1322J_eq (r : ℝ) : cardanoDiscr1322J r = -r ^ 12 * (r ^ 3 + r ^ 2 + r + 1) ^ 2 /
    1811939328 * discPoly1322J r := by
  simp only [cardanoDiscr1322J, cubic1322J, Cubic.discr, charpolyCoeffB1322J, charpolyCoeffC1322J,
    discPoly1322J]; ring
private def p12Disc1322J (t : ℝ) : ℝ := t ^ 12 * 49 - t ^ 11 * 196 - t ^ 10 * 1060 + t ^ 9 * 4064 +
  t ^ 8 * 1904 - t ^ 7 * 10048 + t ^ 6 * 133440 - t ^ 5 * 277504 - t ^ 4 * 1043456 + t ^ 3 *
  2539520 + t ^ 2 * 1032192 - t * 7077888 + 7077888
private lemma discPoly1322J_mul_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ discPoly1322J r = (r ^ 2 - 6 * r + 1) * K := by
  set t := (1 - r) ^ 2 / r; have ht : 0 < t := div_pos (sq_pos_of_pos (sub_pos.mpr hr.2)) hr.1
  have hp12 : 0 < p12Disc1322J t := by
    set u1 := 7 * t ^ 6 - 14 * t ^ 5 - 122 * t ^ 4 + 128 * t ^ 3 + 195 * t ^ 2 - 537 * t + 1779
    set v1 := -21 * t ^ 5 + 27 * t ^ 4 + 303 * t ^ 3 - 419 * t ^ 2 - 1306 * t + 1978
    set u2 := 55 * t ^ 5 - 25 * t ^ 4 - 411 * t ^ 3 + 240 * t ^ 2 + 366 * t + 237
    set v2 := -95 * t ^ 4 - 45 * t ^ 3 + 93 * t ^ 2 + 586 * t - 314
    set u3 := 595 * t ^ 4 + 175 * t ^ 3 - 1115 * t ^ 2 - 1204 * t + 135
    set v3 := 29 * t ^ 3 + 555 * t ^ 2 - 1957 * t - 481
    set r6 := (8 * t ^ 3 - 8 * t ^ 2) ^ 2 + (t ^ 3 - t ^ 2) ^ 2 + (15 * t ^ 2 - 15) ^ 2 +
      4 * t ^ 6 + 1411 * t ^ 4 + 1118 * t ^ 3 + 156 * t + 89
    have hid : 275 * 4165 * p12Disc1322J t = 275 * 4165 * (u1 ^ 2 + v1 ^ 2) + 4165 * (u2 ^ 2 +
        v2 ^ 2) + (u3 ^ 2 + v3 ^ 2) + r6 := by
      dsimp [p12Disc1322J, u1, v1, u2, v2, u3, v3, r6]; ring
    nlinarith [sq_nonneg u1, sq_nonneg v1, sq_nonneg u2, sq_nonneg v2, sq_nonneg u3, sq_nonneg v3,
      show 0 < r6 by dsimp [r6]; positivity]
  refine ⟨r ^ 12 * p12Disc1322J t, mul_pos (pow_pos hr.1 12) hp12, ?_⟩
  dsimp [discPoly1322J, p12Disc1322J, t]; field_simp [hr.1.ne']; ring
private lemma quad_root_iff {r : ℝ} (hr : r < 1) :
    r ^ 2 - 6 * r + 1 = 0 ↔ r = 3 - 2 * Real.sqrt 2 := by
  have hs2 := Real.sq_sqrt zero_le_two; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; nlinarith⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (r - 3) ^ 2 = (2 * Real.sqrt 2) ^ 2) with
    h' | h' <;> linarith [Real.sqrt_nonneg 2]
/-- On $(0, 1)$, $Q_{\Delta_{1322^J}}(r) = 0$ if and only if $r = 3 - 2\sqrt{2}$ (Eq. `(7.18)`). -/
theorem discPoly1322J_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    discPoly1322J r = 0 ↔ r = 3 - 2 * Real.sqrt 2 := by
  obtain ⟨K, hK, hfac⟩ := discPoly1322J_mul_pos hr; rw [← quad_root_iff hr.2]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_right hK.ne',
    fun h ↦ by rw [h, zero_mul] at hfac; linarith⟩
private lemma quad_discr_neg_of_gt {r lam p q : ℝ} (hr1 : 3 - 2 * Real.sqrt 2 < r) (hr2 : r < 1)
    (hcub : (cubic1322J r).toPoly = (⟨1, p - lam, q - lam * p, -(lam * q)⟩ : Cubic ℝ).toPoly) :
    p ^ 2 - 4 * q < 0 := by
  have hs2 := Real.sq_sqrt zero_le_two; have hrr : 0 < r := by nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨K, hK, hfac⟩ := discPoly1322J_mul_pos ⟨hrr, hr2⟩
  have hneg : 0 < -discPoly1322J r := by
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hr1)
      (by linarith [Real.sqrt_nonneg 2] : r - (3 + 2 * Real.sqrt 2) < 0)]
  have hcard := cardanoDiscr1322J_eq r; rw [cardanoDiscr1322J_def] at hcard
  have hd_neg : (cubic1322J r).discr < 0 := by linarith [show 0 < r ^ 12 *
    (r ^ 3 + r ^ 2 + r + 1) ^ 2 / 1811939328 * (-discPoly1322J r) by positivity]
  have hcd : (cubic1322J r).discr = (p ^ 2 - 4 * q) * (lam ^ 2 + p * lam + q) ^ 2 := by
    rw [← cubic_discr_of_factor]; congr 1; ext <;> [exact Cubic.a_of_eq hcub;
      exact Cubic.b_of_eq hcub; exact Cubic.c_of_eq hcub; exact Cubic.d_of_eq hcub]
  by_contra hge; push Not at hge; nlinarith [sq_nonneg (lam ^ 2 + p * lam + q)]

/-! ### Exclusion of $r \notin (4/25, 27/100)$ when a negative root dominates -/
private def p7Crit1 (s : ℝ) : ℝ := -4096 - 512 * s + 18304 * s ^ 2 + 18512 * s ^ 3 +
  7648 * s ^ 4 + 1600 * s ^ 5 + 168 * s ^ 6 + 7 * s ^ 7
private def r11Crit2 (t : ℝ) : ℝ := 336 - 812 * t - 3818 * t ^ 2 - 918 * t ^ 3 + 8703 * t ^ 4 +
  13853 * t ^ 5 + 10443 * t ^ 6 + 4685 * t ^ 7 + 1321 * t ^ 8 + 231 * t ^ 9 + 23 * t ^ 10 + t ^ 11
private lemma critPoly1_factor {x : ℝ} (hx : x ≠ 0) :
    critPoly1_1322J x = (x + 1) ^ 2 * x ^ 7 * p7Crit1 ((1 - x) ^ 2 / x - 4) := by
  dsimp [critPoly1_1322J, p7Crit1]; field_simp [hx]; ring
private lemma critPoly2_factor {u : ℝ} (hu : u ≠ 0) :
    critPoly2_1322J u = (u - 1) ^ 2 * (u + 1) * (u ^ 3 - 1) * u ^ 11 * r11Crit2 ((1 - u) ^ 2 / u)
    := by dsimp [critPoly2_1322J, r11Crit2]; field_simp [hu]; ring
private lemma coeffC_neg_of_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 9 / 50) :
    charpolyCoeffC1322J r < 0 := by
  have ⟨_, _, _⟩ : 0 < 7 - 42 * r + 18 * r ^ 2 ∧ 0 < 58 - 24 * r - 38 * r ^ 2 ∧
      0 < 30 - 10 * r + r ^ 2 := ⟨by nlinarith [show 7 - 42 * r + 18 * r ^ 2 = 29 / 1250 +
        (9 / 50 - r) * (42 - 18 * (r + 9 / 50)) by ring], by nlinarith, by nlinarith⟩
  have hid : -64 * charpolyCoeffC1322J r = r ^ 6 * ((7 - 42 * r + 18 * r ^ 2) + r ^ 3 *
      (58 - 24 * r - 38 * r ^ 2) + r ^ 6 * (30 - 10 * r + r ^ 2)) := by
    rw [charpolyCoeffC1322J_def]; ring
  linarith [show 0 < r ^ 6 * ((7 - 42 * r + 18 * r ^ 2) + r ^ 3 * (58 - 24 * r - 38 * r ^ 2) +
    r ^ 6 * (30 - 10 * r + r ^ 2)) by positivity]
private lemma interval_of_dom_neg_eig {r lam₀ p q : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hlam₀ : lam₀ < 0) (hcp : (redMat1322J r).charpoly = (X - C lam₀) * (X ^ 2 + C p * X + C q))
    (hdom : ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < -lam₀) :
    r ∈ Set.Ioo (4 / 25 : ℝ) (27 / 100) := by
  have hcub : (cubic1322J r).toPoly = (⟨1, p - lam₀, q - lam₀ * p, -(lam₀ * q)⟩ : Cubic ℝ).toPoly
      := by rw [← charpoly_redMat1322J, hcp]; dsimp [Cubic.toPoly]; simp only [map_one, map_sub,
        map_mul, map_neg]; ring
  have hb := Cubic.b_of_eq hcub; have hc := Cubic.c_of_eq hcub; have hd := Cubic.d_of_eq hcub
  dsimp [cubic1322J] at hb hc hd; have hq : 0 < q := by nlinarith [pow_pos hr.1 14]
  obtain ⟨_, hp_abs⟩ := (quadratic_roots_norm_lt_iff (neg_pos.mpr hlam₀)).mp hdom
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · push Not at hle; have hC := coeffC_neg_of_le hr.1 (by linarith)
    have hp_neg : p < 0 := by nlinarith
    have hpos : 0 < lam₀ ^ 2 - lam₀ * p + q := by rw [abs_of_neg hp_neg] at hp_abs; linarith
    set w := (1 - r) ^ 2 / r - 22 / 5
    have hw : 0 ≤ w := by dsimp [w]; rw [sub_nonneg, le_div_iff₀ hr.1]; nlinarith
      [show (1 - r) ^ 2 - 22 / 5 * r = 1 / 625 + (4 / 25 - r) * (32 / 5 - (r + 4 / 25)) by ring]
    have hP7 : 0 < p7Crit1 ((1 - r) ^ 2 / r - 4) := by
      rw [show p7Crit1 ((1 - r) ^ 2 / r - 4) = 1990656 / 78125 + 393596416 / 15625 * w +
        152970304 / 3125 * w ^ 2 + 4191264 / 125 * w ^ 3 + 281672 / 25 * w ^ 4 +
        50668 / 25 * w ^ 5 + 938 / 5 * w ^ 6 + 7 * w ^ 7 by dsimp [p7Crit1, w]; ring]; positivity
    have hid : 4096 * (charpolyCoeffB1322J r * charpolyCoeffC1322J r - r ^ 14) =
        r ^ 6 * critPoly1_1322J r := by
      simp [charpolyCoeffB1322J, charpolyCoeffC1322J, critPoly1_1322J]; ring
    rw [hb, hc, hd, critPoly1_factor hr.1.ne'] at hid
    nlinarith [show 0 < r ^ 6 * ((r + 1) ^ 2 * r ^ 7 * p7Crit1 ((1 - r) ^ 2 / r - 4)) by
      have := hr.1; positivity, mul_neg_of_neg_of_pos hp_neg hpos]
  · push Not at hge
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ : ∃ u ∈ Set.Icc (16 / 25 : ℝ) 1, u ^ 3 = r :=
      intermediate_value_Icc (by norm_num) (by fun_prop : Continuous fun x : ℝ ↦ x ^ 3).continuousOn
        ⟨by norm_num; linarith, by simpa using hr.2.le⟩
    have hu_lt : u < 1 := lt_of_le_of_ne hu2 fun h ↦ by rw [h, one_pow] at hu3; linarith [hr.2]
    have hu0 : 0 < u := by linarith
    have hult : lam₀ < -u ^ 14 := by_contra fun hle ↦ by
      have hpow : (u ^ 14) ^ 3 < (-lam₀) ^ 3 := by
        rw [← pow_mul, mul_comm 14 3, pow_mul, hu3]
        nlinarith [show r ^ 14 = (-lam₀) * q by linarith]
      exact hpow.not_ge (pow_le_pow_left₀ (neg_pos.mpr hlam₀).le (by linarith) 3)
    have hpq := quad_discr_neg_of_gt
      (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]) hr.2 hcub
    have hc2 : critPoly2_1322J u < 0 := by
      set t := (1 - u) ^ 2 / u; have ht0 : 0 < t := div_pos (sq_pos_of_pos (sub_pos.mpr hu_lt)) hu0
      have ht1 : t ≤ 81 / 400 := by dsimp [t]; rw [div_le_iff₀ hu0]; nlinarith
        [show (1 - u) ^ 2 - 81 / 400 * u = (u - 16 / 25) * (u - 25 / 16) by ring]
      have hR11 : 0 < r11Crit2 t := by
        have h2 := pow_le_pow_left₀ ht0.le ht1 2; have h3 := pow_le_pow_left₀ ht0.le ht1 3
        norm_num at h2 h3; dsimp [r11Crit2]
        linarith [show 0 ≤ 8703 * t ^ 4 + 13853 * t ^ 5 + 10443 * t ^ 6 + 4685 * t ^ 7 +
          1321 * t ^ 8 + 231 * t ^ 9 + 23 * t ^ 10 + t ^ 11 by positivity]
      have hu3' : u ^ 3 - 1 < 0 := sub_neg.mpr (pow_lt_one₀ hu0.le hu_lt (by norm_num))
      have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_lt.ne)
      rw [critPoly2_factor hu0.ne']
      exact mul_neg_of_neg_of_pos
        (by nlinarith [show 0 < (u - 1) ^ 2 * (u + 1) * u ^ 11 by positivity]) hR11
    have hev_neg : (cubic1322J r).toPoly.eval (-u ^ 14) < 0 := by
      rw [show (cubic1322J r).toPoly.eval (-u ^ 14) = u ^ 28 / 64 * critPoly2_1322J u by
        rw [← hu3]; simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J,
          critPoly2_1322J]; ring]
      exact mul_neg_of_pos_of_neg (by positivity) hc2
    rw [hcub] at hev_neg
    simp only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hev_neg
    have hfac : (-u ^ 14) ^ 3 + (p - lam₀) * (-u ^ 14) ^ 2 + (q - lam₀ * p) * (-u ^ 14) +
        -(lam₀ * q) = (-u ^ 14 - lam₀) * ((-u ^ 14) ^ 2 + p * (-u ^ 14) + q) := by ring
    nlinarith [mul_pos (by linarith : 0 < -u ^ 14 - lam₀)
      (by nlinarith [sq_nonneg (-u ^ 14 + p / 2)] : 0 < (-u ^ 14) ^ 2 + p * (-u ^ 14) + q)]

/-! ### Unique negative real eigenvalue, continuous eigenvector, and critical enclosures -/
private lemma realEig_simple_factor {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam < 0)
    (hroot : (cubic1322J r).toPoly.eval lam = 0) : ∃ p q : ℝ, (redMat1322J r).charpoly =
    (X - C lam) * (X ^ 2 + C p * X + C q) ∧ 0 < lam ^ 2 + p * lam + q ∧
    (∀ x < 0, x ^ 2 + p * x + q ≠ 0) := by
  set B := charpolyCoeffB1322J r; set C₀ := charpolyCoeffC1322J r
  set p := B + lam; set q := C₀ + B * lam + lam ^ 2
  have hcp : (redMat1322J r).charpoly = (X - C lam) * (X ^ 2 + C p * X + C q) := by
    have hd : r ^ 14 = -lam * q := by
      simp only [cubic1322J, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hroot
      dsimp [q, B, C₀]; linear_combination hroot
    rw [charpoly_redMat1322J, cubic1322J_def, hd]; dsimp [Cubic.toPoly, p, q, B, C₀]
    simp only [map_one, map_add, map_mul, map_neg, map_pow]; ring
  have hcub2 : (cubic1322J r).toPoly = (⟨1, p - lam, q - lam * p, -(lam * q)⟩ : Cubic ℝ).toPoly :=
    by rw [← charpoly_redMat1322J, hcp]; dsimp [Cubic.toPoly]; simp only [map_one, map_sub, map_mul,
      map_neg]; ring
  have hq_pos : 0 < q := by
    have := Cubic.d_of_eq hcub2; dsimp [cubic1322J] at this; nlinarith [pow_pos hr.1 14]
  refine ⟨p, q, hcp, ?_⟩
  rcases le_or_gt r (9 / 50 : ℝ) with hr_le | hr_gt
  · have hC := coeffC_neg_of_le hr.1 hr_le
    have hp_neg : p < 0 := by dsimp [p, q] at hC ⊢; nlinarith
    exact ⟨by nlinarith, fun x hx ↦ by nlinarith⟩
  · have hpq := quad_discr_neg_of_gt
      (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]) hr.2 hcub2
    exact ⟨by nlinarith [sq_nonneg (lam + p / 2)], fun x _ ↦ by nlinarith [sq_nonneg (x + p / 2)]⟩
/-- Unique negative eigenvalue of $\widetilde{P}_{1322^J}(r)$ on $(0, 1)$. -/
theorem existsUnique_realEig1322J {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! lam : ℝ, lam < 0 ∧ (cubic1322J r).toPoly.eval lam = 0 := by
  have hp (k : ℕ) : 0 ≤ r ^ k := pow_nonneg hr.1.le k
  have hq (k : ℕ) : r ^ k ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  have hb : |charpolyCoeffB1322J r| < 2 := by
    rw [charpolyCoeffB1322J_def, abs_lt]
    constructor <;> linarith [hr.1, hr.2, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8,
      hq 2, hq 3, hq 4, hq 5, hq 6, hq 7, hq 8]
  have hc : |charpolyCoeffC1322J r| < 2 := by
    rw [charpolyCoeffC1322J_def, abs_lt]
    constructor <;> linarith [hp 6, hp 7, hp 8, hp 9, hp 10, hp 11, hp 12, hp 13, hp 14,
      hq 6, hq 7, hq 8, hq 9, hq 10, hq 11, hq 12, hq 13, hq 14]
  have hm4 : (cubic1322J r).toPoly.eval (-4) < 0 := by
    have := pow_lt_one₀ hr.1.le hr.2 (by norm_num : 14 ≠ 0)
    simp only [cubic1322J, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linarith [abs_lt.mp hb, abs_lt.mp hc]
  obtain ⟨lam, ⟨_, hl2⟩, hroot⟩ := intermediate_value_Ioo (by norm_num : (-4 : ℝ) ≤ 0)
    (cubic1322J r).toPoly.continuous.continuousOn
    ⟨hm4, by simpa [cubic1322J, Cubic.toPoly] using pow_pos hr.1 14⟩
  refine ⟨lam, ⟨hl2, hroot⟩, fun lam' ⟨hl', hroot'⟩ ↦ ?_⟩
  obtain ⟨p, q, hcp, _, hne⟩ := realEig_simple_factor hr hl2 hroot
  rw [← charpoly_redMat1322J, hcp] at hroot'; simp at hroot'
  exact sub_eq_zero.mp (hroot'.resolve_right (hne lam' hl'))
/-- Negative real eigenvalue $\lambda^{\mathrm{real}}_{1322^J}(r)$ of $\widetilde{P}_{1322^J}$. -/
def realEig1322J (r : ℝ) : ℝ := if h : r ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose
  (existsUnique_realEig1322J h).exists else 0
theorem realEig1322J_def (r : ℝ) : realEig1322J r = if h : r ∈ Set.Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_realEig1322J h).exists else 0 := rfl
/-- `realEig1322J r` is a negative root of `(redMat1322J r).charpoly` for $r \in (0, 1)$. -/
theorem isRoot_charpoly_realEig1322J {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    realEig1322J r < 0 ∧ (redMat1322J r).charpoly.eval (realEig1322J r) = 0 := by
  rw [realEig1322J_def, dite_eq_left hr, charpoly_redMat1322J]
  exact Classical.choose_spec (existsUnique_realEig1322J hr).exists
private lemma eq_realEig1322J_of_neg {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam < 0)
    (hroot : (cubic1322J r).toPoly.eval lam = 0) : lam = realEig1322J r := by
  rw [realEig1322J_def, dite_eq_left hr]; exact (existsUnique_realEig1322J hr).unique
    ⟨hlam, hroot⟩ (Classical.choose_spec (existsUnique_realEig1322J hr).exists)
private lemma continuousOn_realEig1322J : ContinuousOn realEig1322J (Set.Ioo (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε
  obtain ⟨hl₀, hroot₀⟩ := isRoot_charpoly_realEig1322J hr₀
  obtain ⟨p, q, hcp, hquad₀, _⟩ := realEig_simple_factor hr₀ hl₀ (charpoly_redMat1322J r₀ ▸ hroot₀)
  obtain ⟨δq, hδq, hqb⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + p * x + q).continuousAt
    (realEig1322J r₀ ^ 2 + p * realEig1322J r₀ + q) hquad₀
  set η := min (ε / 2) (min ((-realEig1322J r₀) / 2) (δq / 2))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hqp {x : ℝ} (hx : dist x (realEig1322J r₀) ≤ η) : 0 < x ^ 2 + p * x + q := by
    have := Real.dist_eq _ _ ▸ hqb (lt_of_le_of_lt hx (lt_of_le_of_lt ((min_le_right _ _).trans
      (min_le_right _ _)) (by linarith))); linarith [abs_lt.mp this]
  set a := realEig1322J r₀ - η; set b := realEig1322J r₀ + η
  have hfac (x : ℝ) : (cubic1322J r₀).toPoly.eval x =
      (x - realEig1322J r₀) * (x ^ 2 + p * x + q) := by
    rw [← charpoly_redMat1322J, hcp]; simp [eval_mul, eval_sub, eval_add, eval_pow]
  have hcev (x : ℝ) : Continuous (fun r : ℝ ↦ (cubic1322J r).toPoly.eval x) := by
    simp only [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J, eval_add,
      eval_mul, eval_C, eval_X, eval_pow]; fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (((hcev a).continuousAt.eventually
    (gt_mem_nhds (hfac a ▸ mul_neg_of_neg_of_pos (by dsimp [a]; linarith)
      (hqp (by simp [a, abs_of_pos hη]))))).and ((hcev b).continuousAt.eventually (lt_mem_nhds
    (hfac b ▸ mul_pos (by dsimp [b]; linarith) (hqp (by simp [b, abs_of_pos hη]))))))
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩; obtain ⟨ha', hb'⟩ := hball hdist
  obtain ⟨lam, ⟨hla, hlb⟩, hroot⟩ := intermediate_value_Ioo (by dsimp [a, b]; linarith)
    (cubic1322J r).toPoly.continuous.continuousOn ⟨ha', hb'⟩
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ (-realEig1322J r₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  rw [← eq_realEig1322J_of_neg hr (hlb.trans (by dsimp [b]; linarith)) hroot, Real.dist_eq, abs_lt]
  constructor <;> dsimp [a, b] at hla hlb <;> linarith
private lemma realEig1322J_bracket {r lo hi : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hlo : lo < hi)
    (hhi : hi ≤ 0) (hev_lo : (cubic1322J r).toPoly.eval lo < 0)
    (hev_hi : 0 < (cubic1322J r).toPoly.eval hi) : realEig1322J r ∈ Set.Ioo lo hi := by
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Ioo hlo.le
    (cubic1322J r).toPoly.continuous.continuousOn ⟨hev_lo, hev_hi⟩
  rwa [← eq_realEig1322J_of_neg hr (lt_of_lt_of_le hmem.2 hhi) hroot]
/-- Raw cross-product eigenvector of $\widetilde{P}_{1322^J}(r)$ for `realEig1322J r`. -/
def rawVec1322J (r : ℝ) : Vec3 :=
  let M := redMat1322J r; let lam := realEig1322J r
  vec3Mk ((M 1 1 - lam) * (M 2 2 - lam) - M 1 2 * M 2 1)
    (M 1 2 * M 2 0 - M 1 0 * (M 2 2 - lam)) (M 1 0 * M 2 1 - (M 1 1 - lam) * M 2 0)
theorem rawVec1322J_def (r : ℝ) : rawVec1322J r = let M := redMat1322J r; let lam := realEig1322J r
    vec3Mk ((M 1 1 - lam) * (M 2 2 - lam) - M 1 2 * M 2 1) (M 1 2 * M 2 0 - M 1 0 * (M 2 2 - lam))
      (M 1 0 * M 2 1 - (M 1 1 - lam) * M 2 0) := rfl
private lemma rawVec1322J_eig {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    matAct (redMat1322J r) (rawVec1322J r) = realEig1322J r • rawVec1322J r := by
  have hdet : (Matrix.scalar (Fin 3) (realEig1322J r) - redMat1322J r).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact (isRoot_charpoly_realEig1322J hr).2
  rw [Matrix.det_fin_three] at hdet; simp only [Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at hdet
  apply vec3_ext <;> simp only [rawVec1322J, matAct_apply_zero, matAct_apply_one, matAct_apply_two,
    PiLp.smul_apply, smul_eq_mul, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] <;>
    [linear_combination -hdet; ring; ring]
private lemma continuousOn_rawVec1322J_coord (i : Fin 3) :
    ContinuousOn (fun r ↦ rawVec1322J r i) (Set.Ioo (0 : ℝ) 1) := by
  have hM (a b : Fin 3) : ContinuousOn (fun r ↦ redMat1322J r a b) (Set.Ioo (0 : ℝ) 1) := by
    fin_cases a <;> fin_cases b <;> simp only [redMat1322J_eq, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      exact (by fun_prop : Continuous _).continuousOn
  have hl := continuousOn_realEig1322J; fin_cases i
  · exact (((hM 1 1).sub hl).mul ((hM 2 2).sub hl)).sub ((hM 1 2).mul (hM 2 1))
  · exact ((hM 1 2).mul (hM 2 0)).sub ((hM 1 0).mul ((hM 2 2).sub hl))
  · exact ((hM 1 0).mul (hM 2 1)).sub (((hM 1 1).sub hl).mul (hM 2 0))
private lemma exists_critR1322J_1_dec : ∃ r ∈ Set.Ioo ((1602898915 : ℝ) / 10 ^ 10)
    ((1602898916 : ℝ) / 10 ^ 10), critPoly1_1322J r = 0 :=
  intermediate_value_Ioo' (by norm_num) (by simp only [funext critPoly1_1322J_def]; fun_prop :
    Continuous critPoly1_1322J).continuousOn (by norm_num [critPoly1_1322J] :
    (0 : ℝ) ∈ Set.Ioo (critPoly1_1322J ((1602898916 : ℝ) / 10 ^ 10))
      (critPoly1_1322J ((1602898915 : ℝ) / 10 ^ 10)))
/-- Existence and uniqueness of $r_{\mathrm{crit},1322^J,1} \in (0, 3 - 2\sqrt{2})$ (Eq. 7.19). -/
theorem existsUnique_critR1322J_1 :
    ∃! r ∈ Set.Ioo (0 : ℝ) (3 - 2 * Real.sqrt 2), critPoly1_1322J r = 0 := by
  have hs2 := Real.sq_sqrt zero_le_two; obtain ⟨r, hr, hzero⟩ := exists_critR1322J_1_dec
  have hrt_lt : 3 - 2 * Real.sqrt 2 < 1 := by nlinarith [Real.sqrt_nonneg 2]
  have hr_bnd : r ∈ Set.Ioo (0 : ℝ) (3 - 2 * Real.sqrt 2) :=
    ⟨by linarith [hr.1], by nlinarith [hr.2, Real.sqrt_nonneg 2]⟩
  refine ⟨r, ⟨hr_bnd, hzero⟩, fun r' ⟨hr', hzero'⟩ ↦ ?_⟩; by_contra hne
  have hP0 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (3 - 2 * Real.sqrt 2)) (hz : critPoly1_1322J x = 0) :
      p7Crit1 ((1 - x) ^ 2 / x - 4) = 0 ∧ 1 / 50 < (1 - x) ^ 2 / x - 4 := by
    have hpz := (mul_eq_zero.mp ((critPoly1_factor hx.1.ne').symm.trans hz)).resolve_left
      (by have := hx.1; positivity)
    set s := (1 - x) ^ 2 / x - 4
    have h4 : 0 < x ^ 2 - 6 * x + 1 := by
      have h2 : 0 < 3 + 2 * Real.sqrt 2 - x := by linarith [hx.2, Real.sqrt_nonneg 2]
      nlinarith [mul_pos (sub_pos.mpr hx.2) h2]
    have hs0 : 0 < s := by dsimp [s]; rw [sub_pos, lt_div_iff₀ hx.1]; linarith
    refine ⟨hpz, by_contra fun hle ↦ ?_⟩; push Not at hle
    have hp (k : ℕ) : s ^ k ≤ (1 / 50 : ℝ) ^ k := pow_le_pow_left₀ hs0.le hle k
    have h2 := hp 2; have h3 := hp 3; have h4' := hp 4; have h5 := hp 5; have h6 := hp 6
    have h7 := hp 7; norm_num at h2 h3 h4' h5 h6 h7; dsimp [p7Crit1] at hpz; linarith
  obtain ⟨hpr, hsr⟩ := hP0 hr_bnd hzero; obtain ⟨hpr', hsr'⟩ := hP0 hr' hzero'
  set s := (1 - r) ^ 2 / r - 4; set s' := (1 - r') ^ 2 / r' - 4
  have hss : s ≠ s' := fun heq ↦ by
    have hmul : (r - r') * (r * r' - 1) = 0 := by
      have hdiv : (1 - r) ^ 2 / r = (1 - r') ^ 2 / r' := by dsimp [s, s'] at heq; linarith
      field_simp [hr_bnd.1.ne', hr'.1.ne'] at hdiv; linear_combination hdiv
    exact (mul_eq_zero.mp hmul).elim (fun h ↦ hne (by linarith)) fun h ↦ by
      nlinarith [hr_bnd.1, hr'.1, hr_bnd.2.trans hrt_lt, hr'.2.trans hrt_lt]
  set R := 18512 * (s' ^ 2 + s' * s + s ^ 2) + 7648 * (s' + s) * (s' ^ 2 + s ^ 2) + 1600 *
    (s' ^ 4 + s' ^ 3 * s + s' ^ 2 * s ^ 2 + s' * s ^ 3 + s ^ 4) + 168 * (s' + s) * (s' ^ 4 +
    s' ^ 2 * s ^ 2 + s ^ 4) + 7 * (s' ^ 6 + s' ^ 5 * s + s' ^ 4 * s ^ 2 + s' ^ 3 * s ^ 3 +
    s' ^ 2 * s ^ 4 + s' * s ^ 5 + s ^ 6)
  have hdiff : p7Crit1 s' - p7Crit1 s = (s' - s) * (-512 + 18304 * (s' + s) + R) := by
    dsimp [p7Crit1, R]; ring
  rw [hpr', hpr, sub_self] at hdiff
  have hR : 0 ≤ R := by
    have : 0 < s := by linarith
    have : 0 < s' := by linarith
    dsimp [R]; positivity
  exact hss.symm (sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_right (by linarith)))
/-- First critical restitution threshold $r_{\mathrm{crit},1322^J,1} \simeq 0.1602898915$ (7.19). -/
def critR1322J_1 : ℝ := Classical.choose existsUnique_critR1322J_1.exists
theorem critR1322J_1_def : critR1322J_1 = Classical.choose existsUnique_critR1322J_1.exists := rfl
/-- 10-decimal enclosure of $r_{\mathrm{crit},1322^J,1}$ matching Eq. `(7.19)`. -/
theorem critR1322J_1_mem_Ioo_decimal : critR1322J_1 ∈
    Set.Ioo ((1602898915 : ℝ) / 10 ^ 10) ((1602898916 : ℝ) / 10 ^ 10) := by
  have hsp := Classical.choose_spec existsUnique_critR1322J_1.exists
  obtain ⟨r, hr, hzero⟩ := exists_critR1322J_1_dec
  rwa [critR1322J_1_def, existsUnique_critR1322J_1.unique hsp ⟨⟨by linarith [hr.1],
    by nlinarith [hr.2, Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]⟩, hzero⟩]
private lemma r11Crit2_neg_on_right {t : ℝ} (ht1 : 11 / 50 ≤ t) (ht2 : t ≤ 9 / 25) :
    r11Crit2 t < 0 := by
  have hp (k : ℕ) : t ^ (k + 4) ≤ (9 / 25 : ℝ) ^ k * t ^ 4 := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ht2 k)
      (by positivity)
  have h5 := hp 1; have h6 := hp 2; have h7 := hp 3; have h8 := hp 4; have h9 := hp 5
  have h10 := hp 6; have h11 := hp 7; norm_num at h5 h6 h7 h8 h9 h10 h11
  set w := t - 11 / 50; have hw0 : 0 ≤ w := sub_nonneg.mpr ht1
  have hw2 : w ≤ 7 / 50 := by dsimp [w]; linarith
  have hid : 336 - 812 * t - 3818 * t ^ 2 - 918 * t ^ 3 + 15286 * t ^ 4 = -8735574 / 6250000 -
      123384518 / 62500 * w + 37936 / 2500 * w ^ 2 + 1253368 / 100 * w ^ 3 + 15286 * w ^ 4 := by
    dsimp [w]; ring
  dsimp [r11Crit2]; nlinarith [show 0 ≤ t ^ 4 by positivity, pow_le_pow_left₀ hw0 hw2 2,
    pow_le_pow_left₀ hw0 hw2 3]
private lemma r11Crit2_strictAnti : StrictAntiOn r11Crit2 (Set.Icc 0 (11 / 50)) :=
    fun a ha b hb hab ↦ by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp : ∀ n : ℕ, b ^ n - a ^ n ≤ (b - a) * ((n : ℝ) * (11 / 50 : ℝ) ^ (n - 1)) := fun n ↦ by
    induction n with | zero => simp | succ k ih =>
      rcases k with _ | k
      · simp
      · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 hb.2 (k + 1)) hba.le
        have h2 := mul_le_mul ha.2 ih (sub_nonneg.mpr (pow_le_pow_left₀ ha.1 hab.le _))
          (by norm_num)
        have h3 : (b - a) * (11 / 50 : ℝ) ^ (k + 1) + (11 / 50) * ((b - a) * (((k + 1 : ℕ) : ℝ) *
            (11 / 50 : ℝ) ^ k)) = (b - a) * (((k + 1 + 1 : ℕ) : ℝ) * (11 / 50 : ℝ) ^ (k + 1)) := by
          push_cast; rw [pow_succ']; ring
        rw [Nat.add_sub_cancel] at h2 ⊢
        linarith [show b ^ (k + 1 + 1) - a ^ (k + 1 + 1) =
          (b - a) * b ^ (k + 1) + a * (b ^ (k + 1) - a ^ (k + 1)) by ring]
  have hid : (336 - 812 * b - 3818 * b ^ 2 - 918 * b ^ 3) - (336 - 812 * a - 3818 * a ^ 2 -
      918 * a ^ 3) = (b - a) * (-812 - 3818 * (a + b) - 918 * (a ^ 2 + a * b + b ^ 2)) := by ring
  have h4 := hp 4; have h5 := hp 5; have h6 := hp 6; have h7 := hp 7; have h8 := hp 8
  have h9 := hp 9; have h10 := hp 10; have h11 := hp 11
  norm_num at h4 h5 h6 h7 h8 h9 h10 h11; dsimp [r11Crit2]
  nlinarith [show -812 - 3818 * (a + b) - 918 * (a ^ 2 + a * b + b ^ 2) ≤ -812 by
    nlinarith [ha.1, hb.1]]
private lemma exists_critR1322J_2_dec : ∃ u₀ : ℝ, u₀ ∈ Set.Ioo (5 / 9 : ℝ) 1 ∧
    u₀ ^ 3 ∈ Set.Ioo ((2511274954 : ℝ) / 10 ^ 10) ((2511274955 : ℝ) / 10 ^ 10) ∧
    critPoly2_1322J u₀ = 0 := by
  set u₁ : ℝ := 6309061416 / 10 ^ 10; set u₂ : ℝ := 63090614165 / 10 ^ 11
  obtain ⟨u₀, hu₀, hz₀⟩ := intermediate_value_Ioo' (by dsimp [u₁, u₂]; norm_num)
    (by simp only [funext critPoly2_1322J_def]; fun_prop : Continuous critPoly2_1322J).continuousOn
    (by dsimp [u₁, u₂]; norm_num [critPoly2_1322J] :
      (0 : ℝ) ∈ Set.Ioo (critPoly2_1322J u₂) (critPoly2_1322J u₁))
  have h1 := pow_lt_pow_left₀ hu₀.1 (by dsimp [u₁]; norm_num) (by norm_num : 3 ≠ 0)
  have h2 := pow_lt_pow_left₀ hu₀.2 (by dsimp [u₁] at hu₀; linarith [hu₀.1]) (by norm_num : 3 ≠ 0)
  dsimp [u₁, u₂] at hu₀ h1 h2; norm_num at h1 h2
  exact ⟨u₀, ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩, ⟨by linarith, by linarith⟩, hz₀⟩
/-- Existence and uniqueness of $r_{\mathrm{crit},1322^J,2} \in (3 - 2\sqrt{2}, 1)$ (7.20–21). -/
theorem existsUnique_critR1322J_2 : ∃! r ∈ Set.Ioo (3 - 2 * Real.sqrt 2) 1, ∃ u : ℝ, 0 < u ∧
    u ^ 3 = r ∧ critPoly2_1322J u = 0 := by
  have hs2 := Real.sq_sqrt zero_le_two; obtain ⟨u₀, hu₀, hdec, hz₀⟩ := exists_critR1322J_2_dec
  have hu₀_pos : 0 < u₀ := by linarith [hu₀.1]
  refine ⟨u₀ ^ 3, ⟨⟨by nlinarith [hdec.1, Real.sqrt_nonneg 2], by linarith [hdec.2]⟩, u₀, hu₀_pos,
    rfl, hz₀⟩, fun r' ⟨hr', u', hu'p, hu'3, hz'⟩ ↦ ?_⟩; by_contra hne
  have hu'_lo : 5 / 9 < u' := by_contra fun hle ↦ by
    have := pow_le_pow_left₀ hu'p.le (not_lt.mp hle) 3; rw [hu'3] at this
    nlinarith [hr'.1, Real.sqrt_nonneg 2]
  have hu'_hi : u' < 1 := by_contra fun hge ↦ by
    have : 1 ≤ u' ^ 3 := one_le_pow₀ (not_lt.mp hge); rw [hu'3] at this; linarith [hr'.2]
  have hr11 {u : ℝ} (hu : u ∈ Set.Ioo (5 / 9 : ℝ) 1) (hz : critPoly2_1322J u = 0) :
      (1 - u) ^ 2 / u ∈ Set.Ioo (0 : ℝ) (11 / 50) ∧ r11Crit2 ((1 - u) ^ 2 / u) = 0 := by
    set t := (1 - u) ^ 2 / u; have hu0 : 0 < u := by linarith [hu.1]
    have ht_ub : t ≤ 9 / 25 := by dsimp [t]; rw [div_le_iff₀ hu0]; nlinarith
      [show (1 - u) ^ 2 - 9 / 25 * u = (u - 5 / 9) * (u - 9 / 5) - 1 / 225 * u by ring, hu.1, hu.2]
    have hfac : (u - 1) ^ 2 * (u + 1) * (u ^ 3 - 1) * u ^ 11 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hu.2.ne))
        (by linarith)) (sub_ne_zero.mpr (pow_lt_one₀ hu0.le hu.2 (by norm_num)).ne))
        (pow_ne_zero 11 hu0.ne')
    have hR0 := (mul_eq_zero.mp ((critPoly2_factor hu0.ne').symm.trans hz)).resolve_left hfac
    exact ⟨⟨div_pos (sq_pos_of_pos (sub_pos.mpr hu.2)) hu0,
      by_contra fun hge ↦ (r11Crit2_neg_on_right (not_lt.mp hge) ht_ub).ne hR0⟩, hR0⟩
  have h1 := hr11 hu₀ hz₀; have h2 := hr11 ⟨hu'_lo, hu'_hi⟩ hz'
  have ht_eq := r11Crit2_strictAnti.injOn ⟨h1.1.1.le, h1.1.2.le⟩ ⟨h2.1.1.le, h2.1.2.le⟩
    (h1.2.trans h2.2.symm)
  have hu_mul : (u₀ - u') * (u₀ * u' - 1) = 0 := by
    field_simp [hu₀_pos.ne', hu'p.ne'] at ht_eq; linear_combination ht_eq
  exact (mul_eq_zero.mp hu_mul).elim (fun h ↦ hne (by rw [← hu'3, show u' = u₀ by linarith]))
    fun h ↦ by nlinarith [hu₀_pos, hu'p, hu₀.2, hu'_hi]
/-- Second critical threshold $r_{\mathrm{crit},1322^J,2} \simeq 0.2511274954$ (Eq. `(7.21)`). -/
def critR1322J_2 : ℝ := Classical.choose existsUnique_critR1322J_2.exists
theorem critR1322J_2_def : critR1322J_2 = Classical.choose existsUnique_critR1322J_2.exists := rfl
/-- 10-decimal enclosure of $r_{\mathrm{crit},1322^J,2}$ matching Eq. `(7.21)`. -/
theorem critR1322J_2_mem_Ioo_decimal : critR1322J_2 ∈
    Set.Ioo ((2511274954 : ℝ) / 10 ^ 10) ((2511274955 : ℝ) / 10 ^ 10) := by
  obtain ⟨u₀, hu₀, hdec, hz₀⟩ := exists_critR1322J_2_dec
  have hlo : 3 - 2 * Real.sqrt 2 < u₀ ^ 3 := by
    nlinarith [hdec.1, Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  rwa [critR1322J_2_def, existsUnique_critR1322J_2.unique
    (Classical.choose_spec existsUnique_critR1322J_2.exists)
    ⟨⟨hlo, by linarith [hdec.2]⟩, u₀, by linarith [hu₀.1], rfl, hz₀⟩]
/-! ### Eigenvector polynomials (Eq. 7.23–7.24), Kalman determinants, and Theorem 7.3 -/
/-- Action of $\widetilde{P}_{1322^J}(r)$ on $u_\alpha = (\alpha, 1, 0)$ (Eq. `(7.23)`–`(7.24)`). -/
theorem matAct_redMat1322J_vecAlpha_eq (r : ℝ) :
    let v := matAct (redMat1322J r) (vec3Mk (α r) 1 0)
    v 0 - α r * v 1 = eigTestPoly1_1322J r ∧ v 2 = r / 64 * eigTestPoly2_1322J r ∧
      v 0 = (-4 * r ^ 7 + 20 * r ^ 6 - 16 * r ^ 5 - 16 * r ^ 4 + 20 * r ^ 3 - 4 * r ^ 2) / 64 := by
  dsimp only; simp only [matAct_apply_zero, matAct_apply_one, matAct_apply_two, vec3Mk_apply_zero,
    vec3Mk_apply_one, vec3Mk_apply_two, redMat1322J_eq, restitutionAlpha_def, eigTestPoly1_1322J,
    eigTestPoly2_1322J, Matrix.of_apply, Matrix.cons_val]; exact ⟨by ring, by ring, by ring⟩
/-- $u_\alpha = (\alpha,1,0)$ is an eigenvector of $\widetilde{P}_{1322^J}$ iff $r=3-2\sqrt2$. -/
theorem isEig_redMat1322J_vecAlpha_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ lam : ℝ, matAct (redMat1322J r) (vec3Mk (α r) 1 0) = lam • vec3Mk (α r) 1 0) ↔
      r = 3 - 2 * Real.sqrt 2 := by
  have hact := matAct_redMat1322J_vecAlpha_eq r; dsimp only at hact
  have h1p : r * (r - 1) ^ 2 / 32 * (r ^ 3 + r ^ 2 + r + 1) > 0 := by
    have := hr.1; have : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne); positivity
  refine ⟨fun ⟨lam, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [PiLp.smul_apply, smul_eq_mul, vec3Mk_apply_zero, vec3Mk_apply_one] at h0 h1
    have hQ : eigTestPoly1_1322J r = 0 := by linear_combination h0 - α r * h1 - hact.1
    rw [eigTestPoly1_1322J_def] at hQ
    exact (quad_root_iff hr.2).mp ((mul_eq_zero.mp hQ).resolve_left h1p.ne')
  · set v := matAct (redMat1322J r) (vec3Mk (α r) 1 0)
    have hq0 := (quad_root_iff hr.2).mpr h
    have hv1 : v 0 - α r * v 1 = 0 := by rw [hact.1, eigTestPoly1_1322J_def, hq0, mul_zero]
    have hv2 : v 2 = 0 := by rw [hact.2.1, eigTestPoly2_1322J_def, hq0, mul_zero, mul_zero]
    refine ⟨v 1, vec3_ext ?_ (by simp) ?_⟩ <;> simp <;> linarith
private lemma rawVec1322J_ne_zero_on_Icc {r : ℝ} (hr1 : 4 / 25 ≤ r) (hr2 : r ≤ 27 / 100) :
    rawVec1322J r ≠ 0 := by
  intro hz; have h1 := congrArg (· 1) hz; have h2 := congrArg (· 2) hz
  simp only [PiLp.zero_apply] at h1 h2; set s := r - 1 / 5
  have ⟨_, _, _, _, _⟩ : 0 ≤ 179 / 25 - 382 / 5 * s - 199 * s ^ 2 - 297 * s ^ 3 ∧
      0 ≤ 28 - 47 * r - 200 * r ^ 2 ∧ 0 ≤ 233 - 9 * r ∧ 0 ≤ 236 - 202 * r ∧ 0 ≤ 57 - 5 * r :=
    ⟨by have : s ^ 2 ≤ 49 / 10000 := by dsimp [s]; nlinarith
        dsimp [s] at this ⊢; nlinarith [show s ^ 3 ≤ 343 / 1000000 by dsimp [s]; nlinarith],
      by nlinarith, by linarith, by linarith, by linarith⟩
  set R := 32 * (s - 1 / 400) ^ 2 + 339 / 25000 +
    s ^ 2 * (179 / 25 - 382 / 5 * s - 199 * s ^ 2 - 297 * s ^ 3) +
    r ^ 5 * (28 - 47 * r - 200 * r ^ 2) + 102 * r ^ 8 +
    r ^ 9 * (233 - 9 * r) + r ^ 11 * (236 - 202 * r) + r ^ 13 * (57 - 5 * r)
  have hid : redMat1322J r 1 0 * rawVec1322J r 2 - redMat1322J r 2 0 * rawVec1322J r 1 =
      r ^ 6 / 1024 * R := by simp [R, s, rawVec1322J, redMat1322J_eq]; ring
  rw [h1, h2, mul_zero, mul_zero, sub_zero] at hid
  linarith [show 0 < r ^ 6 / 1024 * R by dsimp [R]; positivity]
private lemma eig_redMat1322J_eq_smul {r : ℝ} {u : Vec3} (hr1 : 4 / 25 ≤ r) (hr2 : r ≤ 27 / 100)
    (heig : matAct (redMat1322J r) u = realEig1322J r • u) :
    u = (⟪rawVec1322J r, u⟫ / ‖rawVec1322J r‖ ^ 2) • rawVec1322J r := by
  set w := rawVec1322J r; set M := redMat1322J r; set lam := realEig1322J r
  have hwn : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (rawVec1322J_ne_zero_on_Icc hr1 hr2))
  have hr1' : M 1 0 * u 0 + (M 1 1 - lam) * u 1 + M 1 2 * u 2 = 0 := by
    have h := congrArg (· 1) heig; simp at h; dsimp [M, lam]; linarith
  have hr2' : M 2 0 * u 0 + M 2 1 * u 1 + (M 2 2 - lam) * u 2 = 0 := by
    have h := congrArg (· 2) heig; simp at h; dsimp [M, lam]; linarith
  have h01 : w 0 * u 1 = u 0 * w 1 := by
    simp [w, rawVec1322J]; linear_combination (M 2 2 - lam) * hr1' - M 1 2 * hr2'
  have h02 : w 0 * u 2 = u 0 * w 2 := by
    simp [w, rawVec1322J]; linear_combination -M 2 1 * hr1' + (M 1 1 - lam) * hr2'
  have h12 : w 1 * u 2 = u 1 * w 2 := by
    simp [w, rawVec1322J]; linear_combination M 2 0 * hr1' - M 1 0 * hr2'
  have hs : ‖w‖ ^ 2 • u = ⟪w, u⟫ • w := by
    rw [norm_sq_eq_sum, inner_eq_sum]; apply vec3_ext <;>
      simp only [PiLp.smul_apply, smul_eq_mul] <;>
      [linear_combination -w 1 * h01 - w 2 * h02; linear_combination w 0 * h01 - w 2 * h12;
        linear_combination w 0 * h02 + w 1 * h12]
  have hsm := congrArg ((‖w‖ ^ 2)⁻¹ • ·) hs
  rwa [smul_smul, inv_mul_cancel₀ hwn.ne', one_smul, smul_smul, inv_mul_eq_div] at hsm
/-- Quadratic feasibility invariant $H(r) := u_z (\alpha u_y - u_x)$ along `rawVec1322J r`. -/
def quadInvariant1322J (r : ℝ) : ℝ := rawVec1322J r 2 * (α r * rawVec1322J r 1 - rawVec1322J r 0)
theorem quadInvariant1322J_def (r : ℝ) : quadInvariant1322J r =
    rawVec1322J r 2 * (α r * rawVec1322J r 1 - rawVec1322J r 0) := rfl
private lemma quadInvariant1322J_ne_zero {x : ℝ} (hx1 : 4 / 25 ≤ x) (hx2 : x ≤ 27 / 100)
    (hneq : x ≠ 3 - 2 * Real.sqrt 2) : quadInvariant1322J x ≠ 0 := fun h0 ↦ by
  have hx_ne := rawVec1322J_ne_zero_on_Icc hx1 hx2
  have heig := rawVec1322J_eig (r := x) ⟨by linarith, by linarith⟩
  have hq0 : x ^ 2 - 6 * x + 1 = 0 := by
    rcases mul_eq_zero.mp h0 with hz2 | hsw
    · have hdet := det_kalman_eq_zero_of_eig_orth (l := ![0, 0, 1]) hx_ne heig (by simp [hz2])
      have ⟨_, _, _, _, _, _⟩ : 0 ≤ x - 4 / 25 ∧ 0 ≤ 27 / 100 - x ∧ 0 ≤ 211 / 10 - 78 * x ∧
          0 ≤ 28 - 102 * x ∧ 0 ≤ 48 - 49 * x ∧ 0 ≤ 26 - 5 * x :=
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      set Q1 := (x - 4 / 25) * (27 / 100 - x) * (51 / 10 * x + 23193 / 1000) + 1211 / 625000 +
        24733 / 100000 * x + x ^ 3 * (211 / 10 - 78 * x) + x ^ 5 * (28 - 102 * x) +
        x ^ 7 * (48 - 49 * x) + x ^ 9 * (26 - 5 * x)
      rw [show (Matrix.of ![![(0 : ℝ), 0, 1], vecMul ![0, 0, 1] (redMat1322J x),
          vecMul (vecMul ![0, 0, 1] (redMat1322J x)) (redMat1322J x)]).det =
          -(x ^ 2 - 6 * x + 1) * x ^ 7 * (x + 1) / 1024 * Q1 by
        rw [redMat1322J_eq, Matrix.det_fin_three]; simp [Q1]; ring] at hdet
      nlinarith [show 0 < x ^ 7 * (x + 1) / 1024 * Q1 by dsimp [Q1]; positivity]
    · have hdet := det_kalman_eq_zero_of_eig_orth (l := ![-1, α x, 0]) hx_ne heig
        (by simp; linarith)
      have ⟨_, _, _, _⟩ : 0 < 1 + 2 * x - 48 * x ^ 3 ∧ 0 ≤ 102 - 28 * x ∧ 0 ≤ 78 - 16 * x ∧
          0 ≤ 21 - 10 * x := ⟨by have := pow_le_pow_left₀ (by linarith : 0 ≤ x) hx2 3
                                 norm_num at this; linarith, by linarith, by linarith, by linarith⟩
      set Q2 := (7 * x - 2) ^ 2 + (1 + 2 * x - 48 * x ^ 3) + x ^ 4 * (102 - 28 * x) +
        x ^ 6 * (78 - 16 * x) + x ^ 8 * (21 - 10 * x) + x ^ 10
      rw [show (Matrix.of ![![(-1 : ℝ), α x, 0], vecMul ![-1, α x, 0] (redMat1322J x),
          vecMul (vecMul ![-1, α x, 0] (redMat1322J x)) (redMat1322J x)]).det =
          -(x ^ 2 - 6 * x + 1) * x ^ 8 * (x + 1) / 1024 * Q2 by
        rw [redMat1322J_eq, Matrix.det_fin_three]; simp [Q2, restitutionAlpha_def]; ring] at hdet
      nlinarith [show 0 < x ^ 8 * (x + 1) / 1024 * Q2 by dsimp [Q2]; positivity]
  exact hneq ((quad_root_iff (by linarith)).mp hq0)
private lemma quadInvariant1322J_nonneg_on_Icc {r : ℝ} (hr1 : 4 / 25 ≤ r) (hr2 : r ≤ 27 / 100) :
    0 ≤ quadInvariant1322J r := by
  have hs2 := Real.sq_sqrt zero_le_two
  have hαc : ContinuousOn α (Set.Ioo (0 : ℝ) 1) := by
    change ContinuousOn (fun x : ℝ ↦ (x + 1) / 2) _; fun_prop
  have hcont : ContinuousOn quadInvariant1322J (Set.Ioo (0 : ℝ) 1) :=
    (continuousOn_rawVec1322J_coord 2).mul
      ((hαc.mul (continuousOn_rawVec1322J_coord 1)).sub (continuousOn_rawVec1322J_coord 0))
  have hpos6 : 0 < quadInvariant1322J (1 / 6) := by
    have hl := realEig1322J_bracket (r := 1 / 6) (lo := -7 / 10 ^ 4) (hi := -69 / 10 ^ 5)
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J]; norm_num)
      (by simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J]; norm_num)
    set l := realEig1322J (1 / 6)
    exact mul_pos (by rw [show rawVec1322J (1 / 6) 2 = -12469 / 34828517376 - 5513 / 8957952 * l by
      simp [l, rawVec1322J, redMat1322J_eq]; ring]; nlinarith [hl.1, hl.2])
      (by rw [show α (1 / 6) * rawVec1322J (1 / 6) 1 - rawVec1322J (1 / 6) 0 = -l ^ 2 -
        71375 / 53747712 * l - 637 / 2902376448 by
        simp [l, rawVec1322J, redMat1322J_eq, restitutionAlpha_def]; ring]; nlinarith [hl.1, hl.2])
  have hpos5 : 0 < quadInvariant1322J (1 / 5) := by
    have hl := realEig1322J_bracket (r := 1 / 5) (lo := -19 / 10 ^ 4) (hi := -18 / 10 ^ 4)
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J]; norm_num)
      (by simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J]; norm_num)
    set l := realEig1322J (1 / 5)
    exact mul_pos_of_neg_of_neg (by rw [show rawVec1322J (1 / 5) 2 = -91 / 244140625 +
      13 / 15625 * l by simp [l, rawVec1322J, redMat1322J_eq]; ring]; nlinarith [hl.1, hl.2])
      (by rw [show α (1 / 5) * rawVec1322J (1 / 5) 1 - rawVec1322J (1 / 5) 0 = -l ^ 2 -
        32 / 390625 * l - 27 / 48828125 by
        simp [l, rawVec1322J, redMat1322J_eq, restitutionAlpha_def]; ring]; nlinarith [hl.1, hl.2])
  have hpos_of_ne {x : ℝ} (hx1 : 4 / 25 ≤ x) (hx2 : x ≤ 27 / 100)
      (hneq : x ≠ 3 - 2 * Real.sqrt 2) : 0 < quadInvariant1322J x := by
    have hseg {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (4 / 25 : ℝ) (27 / 100))
        (hp₀ : 0 < quadInvariant1322J x₀)
        (hsep : ∀ t ∈ Set.Icc (min x x₀) (max x x₀), t ≠ 3 - 2 * Real.sqrt 2) :
        0 < quadInvariant1322J x := by
      by_contra hle; have hlt := lt_of_le_of_ne (not_lt.mp hle) (quadInvariant1322J_ne_zero hx1 hx2
        hneq)
      have hcs : ContinuousOn quadInvariant1322J (Set.Icc (min x x₀) (max x x₀)) := hcont.mono
        fun t ht ↦ ⟨by linarith [ht.1, le_min hx1 hx₀.1], by linarith [ht.2, max_le hx2 hx₀.2]⟩
      obtain ⟨c, hc, h0⟩ := isPreconnected_Icc.intermediate_value ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_right _ _⟩ hcs ⟨hlt.le, hp₀.le⟩
      exact quadInvariant1322J_ne_zero (le_trans (le_min hx1 hx₀.1) hc.1)
        (le_trans hc.2 (max_le hx2 hx₀.2)) (hsep c hc) h0
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact hseg (by norm_num) hpos6 fun t ht ↦
        (lt_of_le_of_lt ht.2 (max_lt hlt (by nlinarith [Real.sqrt_nonneg 2]))).ne
    · exact hseg (by norm_num) hpos5 fun t ht ↦
        (lt_of_lt_of_le (lt_min hgt (by nlinarith [Real.sqrt_nonneg 2])) ht.1).ne'
  by_cases hneq : r = 3 - 2 * Real.sqrt 2
  · by_contra hneg; have hrio : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.continuousAt (isOpen_Ioo.mem_nhds hrio)).eventually (gt_mem_nhds (not_le.mp hneg)))
    set x := min (27 / 100 : ℝ) (r + δ / 2)
    have hrx : r < x := lt_min (by nlinarith [Real.sqrt_nonneg 2]) (by linarith)
    have hdx : dist x r < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrx)]
      linarith [min_le_right (27 / 100 : ℝ) (r + δ / 2)]
    linarith [hball hdx, hpos_of_ne (by linarith) (min_le_left _ _) (hneq ▸ hrx.ne')]
  · exact (hpos_of_ne hr1 hr2 hneq).le
/-- **Theorem 7.3**: for every $r \in (0, 1)$, no point in $X$ generates the periodic orbit
`13223122` in a locally stable manner. -/
theorem not_exists_isLocallyStableWordPoint_pat1322 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ u, IsLocallyStableWordPoint r pat1322Word u := by
  rintro ⟨u₀, hstab⟩; rw [pat1322Word_eq_append] at hstab
  obtain ⟨hcone0, _, lam₀, p, q, hlam₀, heig₀, hcp₀, hdom₀⟩ :=
    hstab.palindromic_neg_dominant_eig hr.1 (by simp [pat1322HalfWord])
  rw [← redMat1322J_def] at heig₀ hcp₀
  have hr_win := interval_of_dom_neg_eig hr hlam₀ hcp₀ hdom₀
  have hroot₀ : (cubic1322J r).toPoly.eval lam₀ = 0 := by rw [← charpoly_redMat1322J, hcp₀]; simp
  rw [eq_realEig1322J_of_neg hr hlam₀ hroot₀] at heig₀
  set c := ⟪rawVec1322J r, u₀⟫ / ‖rawVec1322J r‖ ^ 2
  have hsmul : u₀ = c • rawVec1322J r := eig_redMat1322J_eq_smul hr_win.1.le hr_win.2.le heig₀
  have hid : u₀ 2 * (α r * u₀ 1 - u₀ 0) = c ^ 2 * quadInvariant1322J r := by
    rw [hsmul, quadInvariant1322J_def]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  nlinarith [mul_neg_of_neg_of_pos (branchCone_subset_openQuadrantCone r _ hcone0).2
    ((mem_branchCone_one_iff r u₀).mp (by simpa [pat1322HalfWord] using hcone0)).2.2.2,
    sq_nonneg c, quadInvariant1322J_nonneg_on_Icc hr_win.1.le hr_win.2.le]
/-! ### Remark 7.4: Unstable periodic orbit witness at $r = 1/10$ -/
/-- **Remark 7.4**: at $r = 1/10$, an (unstable) periodic orbit exists for `13223122`. -/
theorem exists_isPeriodicWordPoint_pat1322_one_tenth :
    ∃ u : Vec3, IsPeriodicWordPoint (1 / 10) pat1322Word u := by
  have hr : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hl := realEig1322J_bracket (r := 1 / 10) (lo := -119 / 10 ^ 7) (hi := -118 / 10 ^ 7) hr
    (by norm_num) (by norm_num)
    (by simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J]; norm_num)
    (by simp [cubic1322J, Cubic.toPoly, charpolyCoeffB1322J, charpolyCoeffC1322J]; norm_num)
  set lam := realEig1322J (1 / 10); set u := rawVec1322J (1 / 10)
  set v₁ := matAct (bToBMatrix1 (1 / 10)) u; set v₂ := matAct (bToBMatrix3 (1 / 10)) v₁
  set v₃ := matAct (bToBMatrix2 (1 / 10)) v₂
  have hu0 : 0 < u 0 := by
    rw [show u 0 = lam ^ 2 - 38567087 / 6400000000 * lam - 160158141 / 6400000000000000 by
      simp [u, lam, rawVec1322J, redMat1322J_eq]; ring]; nlinarith [hl.1, hl.2]
  have hu2 : u 2 < 0 := by
    rw [show u 2 = -106757 / 64000000 * lam - 581861 / 16000000000000 by
      simp [u, lam, rawVec1322J, redMat1322J_eq]; ring]; nlinarith [hl.1, hl.2]
  have hu1 : 0 < u 1 := by
    rw [show u 1 = -1009547 / 64000000 * lam - 19927831 / 320000000000000 by
      simp [u, lam, rawVec1322J, redMat1322J_eq]; ring]; nlinarith [hl.1, hl.2]
  have hsw : 0 < α (1 / 10) * u 1 - u 0 := by
    rw [show α (1 / 10) * u 1 - u 0 = -lam ^ 2 - 8478999 / 3200000000 * lam - 7381 / 800000000000
      by simp [u, lam, rawVec1322J, redMat1322J_eq, restitutionAlpha_def]; ring]
    nlinarith [hl.1, hl.2]
  have hv1_1 : v₁ 1 < 0 := by
    rw [show v₁ 1 = -11 / 20 * lam ^ 2 + 453519 / 16000000000 * lam - 67771 / 80000000000000 by
      simp [v₁, u, lam, bToBMatrix1_def, rawVec1322J, redMat1322J_eq, restitutionAlpha_def]; ring]
    nlinarith [hl.1, hl.2]
  have hv1_sw : α (1 / 10) * v₁ 1 - v₁ 2 < 0 := by
    rw [show α (1 / 10) * v₁ 1 - v₁ 2 = -121 / 400 * lam ^ 2 + 10326559 / 320000000000 * lam -
      8181 / 80000000000000 by
      simp [v₁, u, lam, bToBMatrix1_def, rawVec1322J, redMat1322J_eq, restitutionAlpha_def]; ring]
    nlinarith [hl.1, hl.2]
  have hv2_sw0 : α (1 / 10) * v₂ 1 - v₂ 0 < 0 := by
    rw [show α (1 / 10) * v₂ 1 - v₂ 0 = -81 / 1280 * lam ^ 2 + 9079159 / 3200000000000 * lam -
      121 / 40000000000000 by simp [v₂, v₁, u, lam, bToBMatrix1_def, bToBMatrix3_def, rawVec1322J,
        redMat1322J_eq, restitutionAlpha_def]; ring]; nlinarith [hl.1, hl.2]
  have hv2_sw2 : 0 < α (1 / 10) * v₂ 1 - v₂ 2 := by
    rw [show α (1 / 10) * v₂ 1 - v₂ 2 = -1089 / 32000 * lam ^ 2 - 9726399 / 3200000000000 * lam -
      81 / 40000000000000 by simp [v₂, v₁, u, lam, bToBMatrix1_def, bToBMatrix3_def, rawVec1322J,
        redMat1322J_eq, restitutionAlpha_def]; ring]; nlinarith [hl.1, hl.2]
  have huc1 : u ∈ branchCone (1 / 10) .one := (mem_branchCone_one_iff _ _).mpr ⟨hu0, hu2, hu1, hsw⟩
  have hv1c3 : v₁ ∈ branchCone (1 / 10) .three := (mem_branchCone_three_iff _ _).mpr
    ⟨by simp [v₁, matAct_bToBMatrix1]; linarith, by simp [v₁, matAct_bToBMatrix1]; linarith,
      hv1_1, hv1_sw⟩
  have hv2c2 : v₂ ∈ branchCone (1 / 10) .two := (mem_branchCone_two_iff _ _).mpr
    ⟨by simp [v₂, matAct_bToBMatrix3]; linarith [((mem_branchCone_three_iff _ _).mp hv1c3).1],
      by simp [v₂, matAct_bToBMatrix3]; linarith, hv2_sw0, hv2_sw2⟩
  have hv4_eq : matAct (bToBMatrix2 (1 / 10)) v₃ = lam • matAct revMatrixJ u := by
    rw [show matAct (bToBMatrix2 (1 / 10)) v₃ = matAct (wordMatrix (1 / 10) pat1322HalfWord) u by
        simp [v₃, v₂, v₁, pat1322HalfWord],
      show matAct (wordMatrix (1 / 10) pat1322HalfWord) u = matAct revMatrixJ (matAct (redMat1322J
        (1 / 10)) u) by rw [redMat1322J_def, ← matAct_mul, ← Matrix.mul_assoc, revMatrixJ_mul_self,
          Matrix.one_mul], rawVec1322J_eig hr, matAct_smul]
  have hv3c2 : v₃ ∈ branchCone (1 / 10) .two := by
    rw [mem_branchCone_two_iff]
    have h0' := congrArg (· 0) hv4_eq; have h2' := congrArg (· 2) hv4_eq
    rw [matAct_bToBMatrix2, vec3Mk_apply_zero] at h0'
    rw [matAct_bToBMatrix2, vec3Mk_apply_two] at h2'; simp [revMatrixJ_def] at h0' h2'
    exact ⟨by simp [v₃, matAct_bToBMatrix2]; linarith, by simp [v₃, matAct_bToBMatrix2]; linarith,
      by nlinarith [hl.2], by nlinarith [hl.2]⟩
  have hfw : FollowsWord (1 / 10) pat1322HalfWord u := by
    rw [pat1322HalfWord_def, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone huc1,
      bToBMatrix_one, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone hv1c3,
      bToBMatrix_three, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone hv2c2,
      bToBMatrix_two, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone hv3c2]
    exact ⟨huc1, hv1c3, hv2c2, hv3c2, followsWord_nil _ _⟩
  exact ⟨‖u‖⁻¹ • u, pat1322Word_eq_append ▸ isPeriodicWordPoint_palindromic_of_neg_eig hr.1
    (by simp [pat1322HalfWord]) hfw (redMat1322J_def _ ▸ rawVec1322J_eig hr)
    (hl.2.trans (by norm_num))⟩

end
end Papers.arxiv_2512_24812
