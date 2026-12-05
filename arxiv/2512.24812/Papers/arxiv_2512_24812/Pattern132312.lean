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
# Existence, Uniqueness, and Stability of the Periodic Pattern $132312$

Section 7.1 of Castorrini & Dolmaire, `arXiv:2512.24812v2` (under standard Lean axioms): reduced
half-period matrix $\widetilde{P}_{132^J} = J P_2 P_3 P_1$, characteristic polynomial Eq. `(7.8)`,
Cardano cubic discriminant Eq. `(7.12)`–`(7.13)`, dominant negative eigenvalue `domEig132J`,
critical threshold `critR132J` (Eq. `(7.4)`), Theorem 7.1 (`isLocallyStableWordPoint_pat132`,
`isPeriodicWordPoint_pat132_iff`, `existsUnique_isPeriodicWordPoint_pat132`), and Remark 7.2
(`not_exists_isLocallyStableWordPoint_pat132_of_le_critR132J`). Source discrepancies: none.
-/

@[expose] public section
open Matrix Polynomial
open scoped Matrix RealInnerProductSpace Topology
namespace Papers.arxiv_2512_24812
noncomputable section
local notation "α" => restitutionAlpha
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Section 7.1: Spectrum, Cardano discriminant, and stability of the pattern $132312$ -/
/-- Half-period branch word `132` of the palindromic pattern `132312`. -/
def pat132HalfWord : List BranchSymbol := [.one, .three, .two]
theorem pat132HalfWord_def : pat132HalfWord = [.one, .three, .two] := rfl
/-- Periodic palindromic branch word `132312` of Section 7.1. -/
def pat132Word : List BranchSymbol := [.one, .three, .two, .three, .one, .two]
theorem pat132Word_def : pat132Word = [.one, .three, .two, .three, .one, .two] := rfl
@[simp, grind =] theorem pat132Word_eq_append :
    pat132Word = pat132HalfWord ++ pat132HalfWord.map BranchSymbol.swap13 := rfl
/-- Reduced half-period matrix $\widetilde{P}_{132^J} = J P_2 P_3 P_1$ of Eq. `(7.8)`. -/
def redMat132J (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := revMatrixJ * wordMatrix r pat132HalfWord
theorem redMat132J_def (r : ℝ) : redMat132J r = revMatrixJ * wordMatrix r pat132HalfWord := rfl
/-- Coefficient of $\lambda^2$ in $\chi_{\widetilde{P}_{132^J}}(\lambda)$ (Eq. `(7.8)`). -/
def charpolyCoeffB132J (r : ℝ) : ℝ :=
  (7 * r ^ 6 - 24 * r ^ 5 - 29 * r ^ 4 + 21 * r ^ 2 - 8 * r + 1) / 32
theorem charpolyCoeffB132J_def (r : ℝ) : charpolyCoeffB132J r =
    (7 * r ^ 6 - 24 * r ^ 5 - 29 * r ^ 4 + 21 * r ^ 2 - 8 * r + 1) / 32 := rfl
/-- Coefficient of $\lambda$ in $\chi_{\widetilde{P}_{132^J}}(\lambda)$ (Eq. `(7.8)`). -/
def charpolyCoeffC132J (r : ℝ) : ℝ :=
  (r ^ 11 - 8 * r ^ 10 + 21 * r ^ 9 - 29 * r ^ 7 - 24 * r ^ 6 + 7 * r ^ 5) / 32
theorem charpolyCoeffC132J_def (r : ℝ) : charpolyCoeffC132J r =
    (r ^ 11 - 8 * r ^ 10 + 21 * r ^ 9 - 29 * r ^ 7 - 24 * r ^ 6 + 7 * r ^ 5) / 32 := rfl
/-- Monic cubic structure representing $\chi_{\widetilde{P}_{132^J}}(\lambda)$ (Eq. `(7.8)`). -/
def cubic132J (r : ℝ) : Cubic ℝ := ⟨1, charpolyCoeffB132J r, charpolyCoeffC132J r, r ^ 11⟩
theorem cubic132J_def (r : ℝ) :
    cubic132J r = ⟨1, charpolyCoeffB132J r, charpolyCoeffC132J r, r ^ 11⟩ := rfl
/-- Degree-$18$ reciprocal polynomial factor $Q_{\Delta_{132312}}(r)$ in Eq. `(7.12)`. -/
def discPoly132J (r : ℝ) : ℝ := 49 * r ^ 18 - 1150 * r ^ 17 + 11561 * r ^ 16 - 64272 * r ^ 15 +
  210772 * r ^ 14 - 445384 * r ^ 13 + 907556 * r ^ 12 - 1807728 * r ^ 11 + 1753646 * r ^ 10 -
  3227252 * r ^ 9 + 1753646 * r ^ 8 - 1807728 * r ^ 7 + 907556 * r ^ 6 - 445384 * r ^ 5 + 210772 *
  r ^ 4 - 64272 * r ^ 3 + 11561 * r ^ 2 - 1150 * r + 49
theorem discPoly132J_def (r : ℝ) : discPoly132J r = 49 * r ^ 18 - 1150 * r ^ 17 + 11561 * r ^ 16 -
    64272 * r ^ 15 + 210772 * r ^ 14 - 445384 * r ^ 13 + 907556 * r ^ 12 - 1807728 * r ^ 11 +
    1753646 * r ^ 10 - 3227252 * r ^ 9 + 1753646 * r ^ 8 - 1807728 * r ^ 7 + 907556 * r ^ 6 -
    445384 * r ^ 5 + 210772 * r ^ 4 - 64272 * r ^ 3 + 11561 * r ^ 2 - 1150 * r + 49 := rfl
/-- Cardano cubic discriminant $\Delta_{\chi_{\widetilde{P}_{132^J}}}(r)$ from Eq. `(7.12)`. -/
def cardanoDiscr132J (r : ℝ) : ℝ := -(1 / 108) * (cubic132J r).discr
theorem cardanoDiscr132J_def (r : ℝ) : cardanoDiscr132J r = -(1 / 108) * (cubic132J r).discr := rfl
/-- Quartic $r^4 - 6 r^3 - 2 r^2 - 22 r + 5$ whose unique root in $(0, 1)$ is `critR132J`. -/
def critPoly132J (r : ℝ) : ℝ := r ^ 4 - 6 * r ^ 3 - 2 * r ^ 2 - 22 * r + 5
theorem critPoly132J_def (r : ℝ) :
    critPoly132J r = r ^ 4 - 6 * r ^ 3 - 2 * r ^ 2 - 22 * r + 5 := rfl
private lemma redMat132J_eq (r : ℝ) : redMat132J r = Matrix.of ![ ![(2 * r - 8 * r ^ 2 - 12 * r ^ 3
    + 8 * r ^ 4 + 10 * r ^ 5) / 32, (-r + 7 * r ^ 2 - 10 * r ^ 3 - 18 * r ^ 4 - 5 * r ^ 5 - 5 * r ^
    6) / 32, (-2 * r ^ 2 + 16 * r ^ 3 + 4 * r ^ 4 + 16 * r ^ 5 - 2 * r ^ 6) / 32], ![(2 - 6 * r - 4
    * r ^ 2 - 20 * r ^ 3 - 14 * r ^ 4 + 10 * r ^ 5) / 32, (-1 + 6 * r - 11 * r ^ 2 + 4 * r ^ 3 + r
    ^ 4 + 6 * r ^ 5 - 5 * r ^ 6) / 32, (-2 * r + 14 * r ^ 2 + 4 * r ^ 3 + 4 * r ^ 4 + 14 * r ^ 5 -
    2 * r ^ 6) / 32], ![(2 * r + 4 * r ^ 3 - 16 * r ^ 4 + 10 * r ^ 5) / 32, (-r + 3 * r ^ 2 - 6 * r
    ^ 3 + 2 * r ^ 4 + 7 * r ^ 5 - 5 * r ^ 6) / 32, (-2 * r ^ 2 + 8 * r ^ 3 + 20 * r ^ 4 + 8 * r ^ 5
    - 2 * r ^ 6) / 32]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [redMat132J, pat132HalfWord, bToBMatrix1_def, bToBMatrix2_def, bToBMatrix3_def,
      revMatrixJ_def, restitutionAlpha_def, Matrix.mul_apply, Fin.sum_univ_three]; ring)
/-- Exact characteristic polynomial of $\widetilde{P}_{132^J} = J P_2 P_3 P_1$ (Eq. `(7.8)`). -/
theorem charpoly_redMat132J (r : ℝ) : (redMat132J r).charpoly = (cubic132J r).toPoly := by
  refine charpoly_fin_three_eq_cubic fun t ↦ ?_; rw [redMat132J_eq, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val, charpolyCoeffB132J, charpolyCoeffC132J, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false]; ring
/-- Factorization of the Cardano discriminant $\Delta_{\chi_{\widetilde{P}_{132^J}}}(r)$ (Eq.
`(7.12)`). -/
theorem cardanoDiscr132J_eq (r : ℝ) : cardanoDiscr132J r = -r ^ 10 * (r - 1) ^ 4 * (r + 1) ^ 2 /
    113246208 * discPoly132J r := by
  simp only [cardanoDiscr132J, cubic132J, Cubic.discr, charpolyCoeffB132J, charpolyCoeffC132J,
    discPoly132J]; ring
private lemma discPoly132J_mul_pos {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ 256 * discPoly132J r =
    (r ^ 2 - 6 * r + 1) * K := by
  set Ad := 111 * (r - 1) ^ 8 - 84 * r * (r - 1) ^ 6 - 2681 * r ^ 2 * (r - 1) ^ 4 + 1361 * r ^ 3 *
    (r - 1) ^ 2 + 10565 * r ^ 4
  set Bd := -674 * r * (r - 1) ^ 6 + 52 * r ^ 2 * (r - 1) ^ 4 + 7148 * r ^ 3 * (r - 1) ^ 2 + 4727 *
    r ^ 4
  set Rd := 223 * (r - 1) ^ 16 + 216 * r * (r - 1) ^ 14 + 2778 * r ^ 2 * (r - 1) ^ 12 + 5674 * r ^
    3 * (r - 1) ^ 10 + 577 * r ^ 4 * (r - 1) ^ 8 + 21142 * r ^ 5 * (r - 1) ^ 6 + 65969 * r ^ 6 * (r
    - 1) ^ 4 + 133870 * r ^ 7 * (r - 1) ^ 2 + 253974 * r ^ 8
  exact ⟨Ad ^ 2 + Bd ^ 2 + Rd, by dsimp [Rd]; positivity, by dsimp [discPoly132J, Ad, Bd, Rd]; ring⟩
/-- On $(0, 1)$, $Q_{\Delta_{132312}}(r) = 0$ if and only if $r = 3 - 2\sqrt{2}$ (Eq. `(7.13)`). -/
theorem discPoly132J_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    discPoly132J r = 0 ↔ r = 3 - 2 * Real.sqrt 2 := by
  obtain ⟨K, hK, hfac⟩ := discPoly132J_mul_pos hr.1; have hs2 := Real.sq_sqrt zero_le_two
  have hgt : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hq : r ^ 2 - 6 * r + 1 = 0 ↔ r = 3 - 2 * Real.sqrt 2 := ⟨fun h ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (r - 3) ^ 2 = (2 * Real.sqrt 2) ^ 2) with
      h' | h' <;> linarith [hr.2], fun h ↦ by rw [h]; nlinarith⟩
  rw [← hq]; exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_right hK.ne',
    fun h ↦ by rw [h, zero_mul] at hfac; linarith⟩
private lemma discr_cubic132J_neg_of_gt {r : ℝ} (hr1 : 3 - 2 * Real.sqrt 2 < r) (hr2 : r < 1) :
    (cubic132J r).discr < 0 := by
  have hs2 := Real.sq_sqrt zero_le_two; have hrr : 0 < r := by nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨K, hK, hfac⟩ := discPoly132J_mul_pos hrr
  have hq : r ^ 2 - 6 * r + 1 < 0 := by
    have h1 : 0 < r - (3 - 2 * Real.sqrt 2) := by linarith
    have h2 : r - (3 + 2 * Real.sqrt 2) < 0 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith [mul_neg_of_pos_of_neg h1 h2]
  have hmul : 0 < (r ^ 10 * (1 - r) ^ 4 * (r + 1) ^ 2 / 113246208) * (-discPoly132J r) :=
    mul_pos (div_pos (mul_pos (mul_pos (pow_pos hrr 10) (pow_pos (sub_pos.mpr hr2) 4))
      (sq_pos_of_pos (by linarith))) (by norm_num)) (neg_pos.mpr (by nlinarith))
  have hcard := cardanoDiscr132J_eq r; rw [cardanoDiscr132J_def] at hcard; nlinarith
private lemma eval_cubic132J_barrier_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < (cubic132J
    r).toPoly.eval (-r ^ 3 * (2 * r + 1) / 3) := by
  set u := r; set v := 1 - r; have hu : 0 < u := hr.1; have hv : 0 < v := sub_pos.mpr hr.2
  set S := u ^ 6 * v * ((5 * (17 * u - 4 * v) ^ 2 + v ^ 2) * (9 * v ^ 6 + 121 * u * v ^ 5 + 626 * u
    ^ 2 * v ^ 4 + 1642 * u ^ 3 * v ^ 3 + 2275 * u ^ 4 * v ^ 2 + 1552 * u ^ 5 * v + 408 * u ^ 6) +
    (39 * v ^ 8 + 159 * u * v ^ 7 + 137 * u ^ 2 * v ^ 6 + 585 * u ^ 3 * v ^ 5 + 67 * u ^ 4 * v ^ 4
    + 918 * u ^ 5 * v ^ 3 + 25 * u ^ 6 * v ^ 2 + 880 * u ^ 7 * v + 264 * u ^ 8))
  have hid : 256 * 864 * (cubic132J r).toPoly.eval (-r ^ 3 * (2 * r + 1) / 3) = S := by
    simp [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J, S, u, v]; ring
  linarith [show 0 < S by dsimp [S]; clear_value u v; positivity]
private lemma eval_cubic132J_neg_one_neg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : (cubic132J
    r).toPoly.eval (-1) < 0 := by
  have hp {n : ℕ} (hn : n ≠ 0) : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 hn)
  set S := (1 - r ^ 7) * (31 - 21 * r ^ 2) + 31 * r ^ 7 * (1 - r ^ 4) + 8 * r * (1 - r ^ 9) + 29 *
    r ^ 4 * (1 - r ^ 3) + 31 * r ^ 5 * (1 - r)
  have hid : 32 * (cubic132J r).toPoly.eval (-1) = -S := by
    simp [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J, S]; ring
  have hS : 0 < S := by
    have : 0 < 31 - 21 * r ^ 2 := by nlinarith [hr.1, hr.2]
    have h7 := hp (n := 7) (by norm_num); have h4 := hp (n := 4) (by norm_num)
    have h9 := hp (n := 9) (by norm_num); have h3 := hp (n := 3) (by norm_num)
    have := sub_pos.mpr hr.2; have := hr.1; dsimp [S]; positivity
  linarith
private lemma domEig132J_factor_props {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hroot : (cubic132J
    r).toPoly.eval lam = 0) (hlam_lt : lam < -r ^ 3 * (2 * r + 1) / 3) : ∃ p q : ℝ, (redMat132J
    r).charpoly = (X - C lam) * (X ^ 2 + C p * X + C q) ∧ (∀ x ≤ -r ^ 3 * (2 * r + 1) / 3, 0 < x ^
    2 + p * x + q) ∧ (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < -lam) ∧ (1 / 5 < r → p ^ 2
    - 4 * q < 0) := by
  obtain ⟨p, q, hcp⟩ := charpoly_factor_of_isRoot (charpoly_redMat132J r ▸ hroot)
  set m := -r ^ 3 * (2 * r + 1) / 3
  have hm_neg : m < 0 := by dsimp [m]; nlinarith [hr.1, pow_pos hr.1 3]
  have hlam_neg : lam < 0 := hlam_lt.trans hm_neg
  have hcub : (cubic132J r).toPoly = (⟨1, p - lam, q - lam * p, -(lam * q)⟩ : Cubic ℝ).toPoly
      := by rw [← charpoly_redMat132J, hcp]; dsimp [Cubic.toPoly]; simp only [map_one, map_sub,
        map_mul, map_neg]; ring
  have hq : -lam * q = r ^ 11 := by have := Cubic.d_of_eq hcub; dsimp [cubic132J] at this; linarith
  have hq_pos : 0 < q := by nlinarith [pow_pos hr.1 11]
  have hm3 : r ^ 11 < (-m) ^ 3 := by
    have : 0 < r ^ 9 * (1 - r) ^ 2 * (8 * r + 1) / 27 := by
      have := hr.1; have := sub_pos.mpr hr.2; positivity
    linarith [show (-m) ^ 3 - r ^ 11 = r ^ 9 * (1 - r) ^ 2 * (8 * r + 1) / 27 by dsimp [m]; ring]
  have hq_lt : q < m ^ 2 := by nlinarith [show (-m) * m ^ 2 = (-m) ^ 3 by ring]
  have hqm : 0 < m ^ 2 + p * m + q := by
    have hev := eval_cubic132J_barrier_pos hr; rw [← charpoly_redMat132J, hcp] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow] at hev
    have hmul : 0 < (m - lam) * (m ^ 2 + p * m + q) := by simpa [m] using hev
    nlinarith
  have hqp : ∀ x ≤ m, 0 < x ^ 2 + p * x + q := fun x hx ↦ by
    by_contra hle; push Not at hle
    have hid : m * (x ^ 2 + p * x + q) - x * (m ^ 2 + p * m + q) = (m - x) * (q - m * x) := by ring
    nlinarith [show m * x ≥ m ^ 2 by nlinarith, show 0 ≤ m - x by linarith]
  have hdisc5 : 1 / 5 < r → p ^ 2 - 4 * q < 0 := fun hr5 ↦ by
    have hs2 : 3 - 2 * Real.sqrt 2 < r := by
      have := Real.sq_sqrt zero_le_two; nlinarith [Real.sqrt_nonneg 2]
    have hcd : (cubic132J r).discr = (p ^ 2 - 4 * q) * (lam ^ 2 + p * lam + q) ^ 2 := by
      rw [← cubic_discr_of_factor]; congr 1; ext <;> [exact Cubic.a_of_eq hcub;
        exact Cubic.b_of_eq hcub; exact Cubic.c_of_eq hcub; exact Cubic.d_of_eq hcub]
    nlinarith [discr_cubic132J_neg_of_gt hs2 hr.2, sq_nonneg (lam ^ 2 + p * lam + q)]
  refine ⟨p, q, hcp, hqp, ?_, hdisc5⟩
  rcases le_or_gt r (1 / 5 : ℝ) with hr5 | hr5
  · refine (quadratic_roots_norm_lt_iff (neg_pos.mpr hlam_neg)).mpr ⟨by nlinarith, ?_⟩
    have hB_pos : 0 < charpolyCoeffB132J r := by
      have : 0 < 5 - 29 * r ^ 2 - 24 * r ^ 3 := by nlinarith [hr.1, sq_nonneg r]
      nlinarith [sq_nonneg (1 - 4 * r), sq_pos_of_pos hr.1, pow_pos hr.1 6, show 32 *
        charpolyCoeffB132J r = (1 - 4 * r) ^ 2 + r ^ 2 * (5 - 29 * r ^ 2 - 24 * r ^ 3) + 7 * r ^ 6
        by dsimp [charpolyCoeffB132J]; ring]
    have hpl : p - lam = charpolyCoeffB132J r := by
      have := Cubic.b_of_eq hcub; dsimp [cubic132J] at this; linarith
    rw [show |p| * (-lam) = |p * (-lam)| by rw [abs_mul, abs_of_pos (neg_pos.mpr hlam_neg)], abs_lt]
    have := hqp lam hlam_lt.le; constructor <;> nlinarith
  · obtain ⟨z₁, z₂, _, _, hiff, hcplx, _⟩ := quad_complex_roots p q
    obtain ⟨hn1, hn2⟩ := hcplx (hdisc5 hr5); intro z hz; rcases (hiff z).mp hz with rfl | rfl <;>
      nlinarith [norm_nonneg z]
/-- Existence and uniqueness of the root of $\chi_{\widetilde{P}_{132^J}}$ below $-r^3(2r+1)/3$ for
$r \in (0, 1)$. -/
theorem existsUnique_domEig132J {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ∃! lam : ℝ, lam < -r ^ 3 *
    (2 * r + 1) / 3 ∧ (cubic132J r).toPoly.eval lam = 0 := by
  have hm : -1 < -r ^ 3 * (2 * r + 1) / 3 := by
    nlinarith [pow_lt_one₀ hr.1.le hr.2 (by norm_num : 3 ≠ 0), hr.1, hr.2, pow_pos hr.1 3]
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Ioo hm.le (cubic132J
    r).toPoly.continuous.continuousOn ⟨eval_cubic132J_neg_one_neg hr, eval_cubic132J_barrier_pos
    hr⟩; refine ⟨lam, ⟨hmem.2, hroot⟩, fun lam' ⟨hlt', hroot'⟩ ↦ ?_⟩
  obtain ⟨p, q, hcp, hquad, _, _⟩ := domEig132J_factor_props hr hroot hmem.2
  rw [← charpoly_redMat132J, hcp] at hroot'; simp at hroot'
  exact sub_eq_zero.mp (hroot'.resolve_right (hquad lam' hlt'.le).ne')
/-- Dominant negative eigenvalue $\lambda^{\mathrm{dom}}_{132^J}(r)$ of $\widetilde{P}_{132^J}$. -/
def domEig132J (r : ℝ) : ℝ := if h : r ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose
  (existsUnique_domEig132J h).exists else 0
theorem domEig132J_def (r : ℝ) : domEig132J r = if h : r ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose
  (existsUnique_domEig132J h).exists else 0 := rfl
/-- `domEig132J r` is a negative root of `(redMat132J r).charpoly` below $-r^3(2r+1)/3$. -/
theorem isRoot_charpoly_domEig132J {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : domEig132J r < -r ^ 3 *
    (2 * r + 1) / 3 ∧ domEig132J r < 0 ∧ (redMat132J r).charpoly.eval (domEig132J r) = 0 := by
  have hsp := Classical.choose_spec (existsUnique_domEig132J hr).exists
  rw [domEig132J_def, dite_eq_left hr, charpoly_redMat132J]
  exact ⟨hsp.1, hsp.1.trans (by nlinarith [hr.1, pow_pos hr.1 3]), hsp.2⟩
private lemma eq_domEig132J_of_lt {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hlt : lam < -r ^ 3 * (2
    * r + 1) / 3) (hroot : (cubic132J r).toPoly.eval lam = 0) : lam = domEig132J r := by
  rw [domEig132J_def, dite_eq_left hr]; exact (existsUnique_domEig132J hr).unique ⟨hlt, hroot⟩
    (Classical.choose_spec (existsUnique_domEig132J hr).exists)
/-- Strict spectral dominance of `domEig132J r` over the other two roots of
$\widetilde{P}_{132^J}$. -/
theorem domEig132J_dominant {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ∃ p q : ℝ, (redMat132J
    r).charpoly = (X - C (domEig132J r)) * (X ^ 2 + C p * X + C q) ∧ ∀ z : ℂ, z ^ 2 + (p : ℂ) * z +
    (q : ℂ) = 0 → ‖z‖ < -domEig132J r := by
  obtain ⟨hlt, _, hroot⟩ := isRoot_charpoly_domEig132J hr
  obtain ⟨p, q, hcp, _, hdom, _⟩ := domEig132J_factor_props hr (charpoly_redMat132J r ▸ hroot) hlt
  exact ⟨p, q, hcp, hdom⟩
private lemma unique_real_root_of_gt_fifth {r lam : ℝ} (hr : r ∈ Set.Ioo (1 / 5 : ℝ) 1) (hroot :
    (redMat132J r).charpoly.eval lam = 0) : lam = domEig132J r := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨hlt, _, hd⟩ := isRoot_charpoly_domEig132J hr01
  obtain ⟨p, q, hcp, _, _, hd5⟩ := domEig132J_factor_props hr01 (charpoly_redMat132J r ▸ hd) hlt
  have hpq := hd5 hr.1; rw [hcp] at hroot; simp at hroot
  exact sub_eq_zero.mp (hroot.resolve_right (by nlinarith [sq_nonneg (lam + p / 2)]))
private lemma continuousOn_domEig132J : ContinuousOn domEig132J (Set.Ioo (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε; set m₀ := -r₀ ^ 3 * (2 * r₀ + 1) / 3
  obtain ⟨hlt₀, _, hroot₀⟩ := isRoot_charpoly_domEig132J hr₀
  obtain ⟨p₀, q₀, hcp₀, hquad₀, _, _⟩ := domEig132J_factor_props hr₀
    (charpoly_redMat132J r₀ ▸ hroot₀) hlt₀
  set η := min (ε / 2) ((m₀ - domEig132J r₀) / 2); have hη : 0 < η := by positivity
  set a := domEig132J r₀ - η; set b := domEig132J r₀ + η
  have hb_lt : b < m₀ := by dsimp [b, η]; linarith [min_le_right (ε / 2) ((m₀ - domEig132J r₀) / 2)]
  have ha_neg : (cubic132J r₀).toPoly.eval a < 0 := by
    rw [← charpoly_redMat132J, hcp₀]
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow]
    exact mul_neg_of_neg_of_pos (by dsimp [a]; linarith) (hquad₀ a (by dsimp [a]; linarith))
  have hb_pos : 0 < (cubic132J r₀).toPoly.eval b := by
    rw [← charpoly_redMat132J, hcp₀]
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow]
    exact mul_pos (by dsimp [b]; linarith) (hquad₀ b hb_lt.le)
  have hcev (x : ℝ) : Continuous (fun r : ℝ ↦ (cubic132J r).toPoly.eval x) := by
    simp only [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J, eval_add, eval_mul,
      eval_C, eval_X, eval_pow]; fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (((hcev a).continuousAt.eventually
    (gt_mem_nhds ha_neg)).and (((hcev b).continuousAt.eventually (lt_mem_nhds hb_pos)).and
      ((by fun_prop : Continuous fun r : ℝ ↦ -r ^ 3 * (2 * r + 1) / 3).continuousAt.eventually
        (lt_mem_nhds hb_lt))))
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩; obtain ⟨ha', hb', hbm'⟩ := hball hdist
  obtain ⟨lam, ⟨hla, hlb⟩, hroot⟩ := intermediate_value_Ioo (by dsimp [a, b]; linarith) (cubic132J
    r).toPoly.continuous.continuousOn ⟨ha', hb'⟩
  rw [← eq_domEig132J_of_lt hr (hlb.trans hbm') hroot, Real.dist_eq, abs_lt]
  have : η ≤ ε / 2 := min_le_left _ _; constructor <;> dsimp [a, b] at hla hlb <;> linarith
/-- Raw cross-product eigenvector of $\widetilde{P}_{132^J}(r)$ for `domEig132J r`. -/
def rawDomVec132J (r : ℝ) : Vec3 :=
  let M := redMat132J r; let lam := domEig132J r
  vec3Mk ((M 1 1 - lam) * (M 2 2 - lam) - M 1 2 * M 2 1)
    (M 1 2 * M 2 0 - M 1 0 * (M 2 2 - lam)) (M 1 0 * M 2 1 - (M 1 1 - lam) * M 2 0)
theorem rawDomVec132J_def (r : ℝ) : rawDomVec132J r = let M := redMat132J r; let lam := domEig132J r
    vec3Mk ((M 1 1 - lam) * (M 2 2 - lam) - M 1 2 * M 2 1) (M 1 2 * M 2 0 - M 1 0 * (M 2 2 - lam))
      (M 1 0 * M 2 1 - (M 1 1 - lam) * M 2 0) := rfl
/-- Normalized dominant eigenvector $u_{\lambda^{\mathrm{dom}}_{132^J}}$ with coordinate $0$
equal $1$. -/
def domVec132J (r : ℝ) : Vec3 := (rawDomVec132J r 0)⁻¹ • rawDomVec132J r
theorem domVec132J_def (r : ℝ) : domVec132J r = (rawDomVec132J r 0)⁻¹ • rawDomVec132J r := rfl
private lemma rawDomVec132J_eig {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : matAct (redMat132J r)
    (rawDomVec132J r) = domEig132J r • rawDomVec132J r := by
  have hdet : (Matrix.scalar (Fin 3) (domEig132J r) - redMat132J r).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact (isRoot_charpoly_domEig132J hr).2.2
  rw [Matrix.det_fin_three] at hdet; simp only [Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at hdet
  apply vec3_ext <;> simp only [rawDomVec132J, matAct_apply_zero, matAct_apply_one,
    matAct_apply_two, PiLp.smul_apply, smul_eq_mul, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two] <;> [linear_combination -hdet; ring; ring]
private lemma rawDomVec132J_two_neg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    rawDomVec132J r 2 < 0 := by
  have hM20 : 0 < redMat132J r 2 0 := by
    have : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [hr.1, hr.2])
    nlinarith [hr.1, sq_nonneg (r * (r - 1)), show 16 * redMat132J r 2 0 = r * (4 * r ^ 2 * (r - 1)
      ^ 2 + (1 - r ^ 2) ^ 2) by rw [redMat132J_eq]; simp; ring]
  have hbm : redMat132J r 1 0 * redMat132J r 2 1 -
      (redMat132J r 1 1 - (-r ^ 3 * (2 * r + 1) / 3)) * redMat132J r 2 0 < 0 := by
    set S := r ^ 4 * (1 - r) ^ 2 * ((1 - r) ^ 3 + r * (1 - r) ^ 2 + 8 * r ^ 2 * (1 - r) +
      12 * r ^ 3)
    have : 0 < S := by dsimp [S]; have := hr.1; have := sub_pos.mpr hr.2; positivity
    linarith [show -48 * (redMat132J r 1 0 * redMat132J r 2 1 - (redMat132J r 1 1 - (-r ^
      3 * (2 * r + 1) / 3)) * redMat132J r 2 0) = S by rw [redMat132J_eq]; simp [S]; ring]
  have := (isRoot_charpoly_domEig132J hr).1; simp only [rawDomVec132J, vec3Mk_apply_two]; nlinarith
private lemma eig_redMat132J_eq_smul {r : ℝ} {u : Vec3} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (heig : matAct
    (redMat132J r) u = domEig132J r • u) : u = (u 2 / rawDomVec132J r 2) • rawDomVec132J r := by
  have h2ne : rawDomVec132J r 2 ≠ 0 := (rawDomVec132J_two_neg hr).ne
  have hr1 : redMat132J r 1 0 * u 0 + (redMat132J r 1 1 - domEig132J r) * u 1 + redMat132J r 1 2 *
      u 2 = 0 := by have h := congrArg (· 1) heig; simp at h; linarith
  have hr2 : redMat132J r 2 0 * u 0 + redMat132J r 2 1 * u 1 + (redMat132J r 2 2 - domEig132J r) *
      u 2 = 0 := by have h := congrArg (· 2) heig; simp at h; linarith
  apply vec3_ext <;> simp only [PiLp.smul_apply, smul_eq_mul]
  · refine mul_right_cancel₀ h2ne ?_; rw [mul_right_comm, div_mul_cancel₀ _ h2ne]
    simp only [rawDomVec132J, vec3Mk_apply_zero, vec3Mk_apply_two]
    linear_combination (redMat132J r 2 1) * hr1 - (redMat132J r 1 1 - domEig132J r) * hr2
  · refine mul_right_cancel₀ h2ne ?_; rw [mul_right_comm, div_mul_cancel₀ _ h2ne]
    simp only [rawDomVec132J, vec3Mk_apply_one, vec3Mk_apply_two]
    linear_combination -(redMat132J r 2 0) * hr1 + (redMat132J r 1 0) * hr2
  · field_simp [h2ne]
private lemma critPoly132J_strictAnti :
    StrictAntiOn critPoly132J (Set.Icc 0 1) := fun a ha b hb hab ↦ by
  have hid : critPoly132J a - critPoly132J b = (b - a) * (22 + 2 * (a + b) + 6 * (a ^ 2 + a * b + b
      ^ 2) - (a + b) * (a ^ 2 + b ^ 2)) := by dsimp [critPoly132J]; ring
  have : (a + b) * (a ^ 2 + b ^ 2) ≤ 4 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hsub : 0 < critPoly132J a - critPoly132J b := by
    rw [hid]; exact mul_pos (sub_pos.mpr hab) (by nlinarith [ha.1, hb.1, mul_nonneg ha.1 hb.1])
  linarith
/-- Existence and uniqueness of the root of `critPoly132J` in $(0, 1)$. -/
theorem existsUnique_critR132J : ∃! r ∈ Set.Ioo (0 : ℝ) 1, critPoly132J r = 0 := by
  have hcont : ContinuousOn critPoly132J (Set.Icc 0 1) := by
    change ContinuousOn (fun r : ℝ ↦ r ^ 4 - 6 * r ^ 3 - 2 * r ^ 2 - 22 * r + 5) _; fun_prop
  obtain ⟨r, hr, hzero⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont
    (by norm_num [critPoly132J] : (0 : ℝ) ∈ Set.Ioo (critPoly132J 1) (critPoly132J 0))
  exact ⟨r, ⟨hr, hzero⟩, fun r' ⟨hr', hzero'⟩ ↦ critPoly132J_strictAnti.injOn ⟨hr'.1.le, hr'.2.le⟩
    ⟨hr.1.le, hr.2.le⟩ (hzero'.trans hzero.symm)⟩
/-- Critical restitution threshold $r_{\mathrm{crit},132^J} \simeq 0.22006978614631047521$ (Theorem
7.1, Eq. `(7.4)` / `(7.15)`). -/
def critR132J : ℝ := Classical.choose existsUnique_critR132J.exists
theorem critR132J_def : critR132J = Classical.choose existsUnique_critR132J.exists := rfl
private lemma critR132J_spec : critR132J ∈ Set.Ioo (0 : ℝ) 1 ∧ critPoly132J critR132J = 0 :=
  Classical.choose_spec existsUnique_critR132J.exists
/-- Exact 20-decimal enclosure of $r_{\mathrm{crit},132^J}$ matching Eq. `(7.4)`. -/
theorem critR132J_mem_Ioo_decimal : critR132J ∈ Set.Ioo ((22006978614631047520 : ℝ) / 10 ^ 20)
    ((22006978614631047522 : ℝ) / 10 ^ 20) := by
  obtain ⟨hr, hzero⟩ := critR132J_spec
  exact ⟨(critPoly132J_strictAnti.lt_iff_gt (a := critR132J) (b := (22006978614631047520 : ℝ) / 10
    ^ 20) ⟨hr.1.le, hr.2.le⟩ (by norm_num)).mp (by rw [hzero]; norm_num [critPoly132J]),
    (critPoly132J_strictAnti.lt_iff_gt (a := (22006978614631047522 : ℝ) / 10 ^ 20) (b := critR132J)
    (by norm_num) ⟨hr.1.le, hr.2.le⟩).mp (by rw [hzero]; norm_num [critPoly132J])⟩
private lemma critR132J_gt_fifth : (1 / 5 : ℝ) < critR132J := by
  have := critR132J_mem_Ioo_decimal.1; norm_num at this ⊢; linarith
private lemma continuousOn_rawDomVec132J_coord (i : Fin 3) : ContinuousOn (fun r ↦ rawDomVec132J r
    i) (Set.Ioo (0 : ℝ) 1) := by
  have hM (a b : Fin 3) : ContinuousOn (fun r ↦ redMat132J r a b) (Set.Ioo (0 : ℝ) 1) := by
    fin_cases a <;> fin_cases b <;> (simp only [redMat132J_eq, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact
      (by fun_prop : Continuous _).continuousOn)
  have hl := continuousOn_domEig132J; fin_cases i
  · exact (((hM 1 1).sub hl).mul ((hM 2 2).sub hl)).sub ((hM 1 2).mul (hM 2 1))
  · exact ((hM 1 2).mul (hM 2 0)).sub ((hM 1 0).mul ((hM 2 2).sub hl))
  · exact ((hM 1 0).mul (hM 2 1)).sub (((hM 1 1).sub hl).mul (hM 2 0))
private def kalmanDet (M : M3) (l : Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![l, vecMul l M, vecMul (vecMul l M) M]).det
private lemma kalman_sw_132J (r : ℝ) : kalmanDet (redMat132J r) ![-1, α r, 0] = -r ^ 7 * (r - 1) ^
    4 * (r + 1) / 256 * critPoly132J r := by
  rw [kalmanDet, redMat132J_eq, Matrix.det_fin_three]
  simp [restitutionAlpha_def, critPoly132J]; ring
private lemma domEig132J_bracket {r lo hi : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hlo : lo < hi) (hhi :
    hi < -r ^ 3 * (2 * r + 1) / 3) (hev_lo : (cubic132J r).toPoly.eval lo < 0) (hev_hi : 0 <
    (cubic132J r).toPoly.eval hi) : domEig132J r ∈ Set.Ioo lo hi := by
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Ioo hlo.le
    (cubic132J r).toPoly.continuous.continuousOn ⟨hev_lo, hev_hi⟩
  rwa [← eq_domEig132J_of_lt hr (hmem.2.trans hhi) hroot]
private lemma sign_const_of_ne_zero {f : ℝ → ℝ} {a b x₀ : ℝ} (hcont : ContinuousOn f (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) (hx₀ : x₀ ∈ Set.Ioo a b) (hpos : 0 < f x₀) {x : ℝ} (hx : x ∈
    Set.Ioo a b) : 0 < f x := by
  by_contra hle; push Not at hle; have hlt : f x < 0 := lt_of_le_of_ne hle (hne x hx)
  rcases lt_or_ge x x₀ with h | h
  · obtain ⟨c, hc, h0⟩ := intermediate_value_Ioo h.le (hcont.mono fun t ht ↦ ⟨hx.1.trans_le ht.1,
      ht.2.trans_lt hx₀.2⟩) ⟨hlt, hpos⟩; exact hne c ⟨hx.1.trans hc.1, hc.2.trans hx₀.2⟩ h0
  · obtain ⟨c, hc, h0⟩ := intermediate_value_Ioo' h (hcont.mono fun t ht ↦ ⟨hx₀.1.trans_le ht.1,
      ht.2.trans_lt hx.2⟩) ⟨hlt, hpos⟩; exact hne c ⟨hx₀.1.trans hc.1, hc.2.trans hx.2⟩ h0
private lemma rawDomVec132J_sw_sign {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : (α r * rawDomVec132J r 1
    - rawDomVec132J r 0 = 0 ↔ r = critR132J) ∧ (critR132J < r → 0 < α r * rawDomVec132J r 1 -
    rawDomVec132J r 0) ∧ (r < critR132J → α r * rawDomVec132J r 1 - rawDomVec132J r 0 < 0) := by
  set f : ℝ → ℝ := fun x ↦ α x * rawDomVec132J x 1 - rawDomVec132J x 0
  have hne : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ critR132J → f x ≠ 0 := fun x hx hneq h0 ↦ by
    have hraw_ne : rawDomVec132J x ≠ 0 := fun hz ↦ by
      have := rawDomVec132J_two_neg hx; simp [hz] at this
    have hdet : kalmanDet (redMat132J x) ![-1, α x, 0] = 0 := det_kalman_eq_zero_of_eig_orth
      hraw_ne (rawDomVec132J_eig hx) (by simp [f] at h0 ⊢; linarith)
    rw [kalman_sw_132J] at hdet; have hpref : -x ^ 7 * (x - 1) ^ 4 * (x + 1) / 256 ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 7 hx.1.ne'))
        (pow_ne_zero 4 (sub_ne_zero.mpr hx.2.ne))) (by linarith [hx.1])) (by norm_num)
    exact hneq (existsUnique_critR132J.unique ⟨hx, (mul_eq_zero.mp hdet).resolve_left hpref⟩
      critR132J_spec)
  have hαc : ContinuousOn α (Set.Ioo 0 1) := by
    change ContinuousOn (fun x : ℝ ↦ (x + 1) / 2) _; fun_prop
  have hcont : ContinuousOn f (Set.Ioo 0 1) :=
    (hαc.mul (continuousOn_rawDomVec132J_coord 1)).sub (continuousOn_rawDomVec132J_coord 0)
  have hcm := critR132J_spec.1
  have hpos2 : 0 < f (1 / 2) := by
    have hl := domEig132J_bracket (r := 1 / 2) (lo := -3 / 25) (hi := -119 / 1000) (by norm_num)
      (by norm_num) (by norm_num)
      (by simp [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J]; norm_num)
      (by simp [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J]; norm_num)
    rw [show f (1 / 2) = -domEig132J (1 / 2) ^ 2 - 61 / 1024 * domEig132J (1 / 2) + 9 / 1024 by
      simp [f, rawDomVec132J, redMat132J_eq, restitutionAlpha_def]; ring]; nlinarith [hl.1, hl.2]
  have hpos_gt : ∀ x ∈ Set.Ioo critR132J 1, 0 < f x := fun x hx ↦ sign_const_of_ne_zero (hcont.mono
    fun t ht ↦ ⟨hcm.1.trans ht.1, ht.2⟩) (fun t ht ↦ hne t ⟨hcm.1.trans ht.1, ht.2⟩ ht.1.ne') ⟨by
    have := critR132J_mem_Ioo_decimal.2; norm_num at this ⊢; linarith, by norm_num⟩ hpos2 hx
  have hneg5 : f (1 / 5) < 0 := by
    have hl := domEig132J_bracket (r := 1 / 5) (lo := -223 / 50000) (hi := -89 / 20000)
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J]; norm_num)
      (by simp [cubic132J, Cubic.toPoly, charpolyCoeffB132J, charpolyCoeffC132J]; norm_num)
    rw [show f (1 / 5) = -domEig132J (1 / 5) ^ 2 + 44 / 15625 * domEig132J (1 / 5) + 9 / 390625
      by simp [f, rawDomVec132J, redMat132J_eq, restitutionAlpha_def]; ring]
    nlinarith [hl.1, hl.2]
  have hneg_lt : ∀ x ∈ Set.Ioo 0 critR132J, f x < 0 := fun x hx ↦ by
    have hpos := sign_const_of_ne_zero (f := fun t ↦ -f t) (hcont.neg.mono fun t ht ↦ ⟨ht.1,
      ht.2.trans hcm.2⟩) (fun t ht ↦ neg_ne_zero.mpr (hne t ⟨ht.1, ht.2.trans hcm.2⟩ ht.2.ne))
      ⟨by norm_num, critR132J_gt_fifth⟩ (neg_pos.mpr hneg5) hx
    linarith
  have hat_crit : f critR132J = 0 := by
    obtain ⟨c, hc, h0⟩ := intermediate_value_Ioo (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
      (hcont.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨hneg5, hpos2⟩
    rwa [← by_contra fun hneq ↦ hne c ⟨by linarith [hc.1], by linarith [hc.2]⟩ hneq h0]
  exact ⟨⟨fun h0 ↦ by_contra fun hneq ↦ hne r hr hneq h0, fun heq ↦ heq ▸ hat_crit⟩,
    fun hgt ↦ hpos_gt r ⟨hgt, hr.2⟩, fun hlt ↦ hneg_lt r ⟨hr.1, hlt⟩⟩
private lemma rawDomVec132J_u0_pos {r : ℝ} (hr : r ∈ Set.Ioo (1 / 5 : ℝ) 1) :
    0 < rawDomVec132J r 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  set d := -r ^ 3 * (2 * r + 1) / 3 - domEig132J r
  have hd : 0 < d := sub_pos.mpr (isRoot_charpoly_domEig132J hr01).1
  set x := 5 * r - 1; set y := 1 - r; have hx : 0 < x := by dsimp [x]; linarith [hr.1]
  have hy : 0 < y := sub_pos.mpr hr.2; have hrr : 0 < r := hr01.1
  set S₁ := 77 * y ^ 6 + 1718 * x * y ^ 5 + 2543 * x ^ 2 * y ^ 4 + 1892 * x ^ 3 * y ^ 3 +
    731 * x ^ 4 * y ^ 2 + 134 * x ^ 5 * y + 9 * x ^ 6
  set S₀ := 2821 * y ^ 8 + 30006 * x * y ^ 7 + 51252 * x ^ 2 * y ^ 6 + 44634 * x ^ 3 * y ^ 5 +
    24402 * x ^ 4 * y ^ 4 + 8490 * x ^ 5 * y ^ 3 + 1772 * x ^ 6 * y ^ 2 + 198 * x ^ 7 * y +
    9 * x ^ 8
  have h1 : 0 < S₁ := by dsimp [S₁]; clear_value x y; positivity
  have h0 : 0 < S₀ := by dsimp [S₀]; clear_value x y; positivity
  have hid : 294912 * rawDomVec132J r 0 = 294912 * d ^ 2 + 24 * S₁ * d + r ^ 3 * S₀ := by
    simp [rawDomVec132J, redMat132J_eq, show domEig132J r = -r ^ 3 * (2 * r + 1) / 3 - d by
      dsimp [d]; ring, S₁, S₀, x, y]; ring
  linarith [show 0 < 294912 * d ^ 2 + 24 * S₁ * d + r ^ 3 * S₀ by positivity]
/-- On $(1/5, 1)$, $\alpha (u_{\lambda^{\mathrm{dom}}_{132^J}})_y -
(u_{\lambda^{\mathrm{dom}}_{132^J}})_x = 0 \iff r = r_{\mathrm{crit},132^J}$ (Eq. `(7.3)`). -/
theorem domVec132J_switching_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (1 / 5 : ℝ) 1) :
    α r * domVec132J r 1 - domVec132J r 0 = 0 ↔ r = critR132J := by
  have hu0 := rawDomVec132J_u0_pos hr
  rw [show α r * domVec132J r 1 - domVec132J r 0 = (rawDomVec132J r 0)⁻¹ *
      (α r * rawDomVec132J r 1 - rawDomVec132J r 0) by simp [domVec132J, smul_eq_mul]; ring,
    mul_eq_zero, inv_eq_zero, or_iff_right hu0.ne']
  exact (rawDomVec132J_sw_sign ⟨by linarith [hr.1], hr.2⟩).1
/-- All three half-period feasibility inequalities hold for `domVec132J r` on
$(r_{\mathrm{crit},132^J}, 1)$ (Section 7.1, Eq. `(7.14)`). -/
theorem followsWord_pat132HalfWord_domVec132J {r : ℝ} (hr : r ∈ Set.Ioo critR132J 1) :
    FollowsWord r pat132HalfWord (domVec132J r) := by
  have hr5 : r ∈ Set.Ioo (1 / 5 : ℝ) 1 := ⟨critR132J_gt_fifth.trans hr.1, hr.2⟩
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr5.1], hr.2⟩
  have hu0 := rawDomVec132J_u0_pos hr5; rw [domVec132J_def]
  refine followsWord_smul_of_pos (inv_pos.mpr hu0) ?_; set u := rawDomVec132J r
  set v := matAct (bToBMatrix1 r) u; set w := matAct (bToBMatrix3 r) v
  have hu2 := rawDomVec132J_two_neg hr01; have hsw := (rawDomVec132J_sw_sign hr01).2.1 hr.1
  have hα_pos : 0 < α r := by rw [restitutionAlpha_def]; linarith [hr01.1]
  have hu_c1 : u ∈ branchCone r .one :=
    (mem_branchCone_one_iff r u).mpr ⟨hu0, hu2, by nlinarith, hsw⟩
  set d := -r ^ 3 * (2 * r + 1) / 3 - domEig132J r
  have hd : 0 < d := sub_pos.mpr (isRoot_charpoly_domEig132J hr01).1
  have hlam : domEig132J r = -r ^ 3 * (2 * r + 1) / 3 - d := by dsimp [d]; ring
  set y := 1 - r; have hy : 0 < y := sub_pos.mpr hr.2; have hrr : 0 < r := hr01.1
  have hp1_neg : v 1 < 0 := by
    set S₁ := 5 * y ^ 4 + 62 * r * y ^ 3 + 184 * r ^ 2 * y ^ 2 + 196 * r ^ 3 * y + 72 * r ^ 4
    set S₀ := y ^ 5 + 19 * r * y ^ 4 + 164 * r ^ 2 * y ^ 3 + 440 * r ^ 3 * y ^ 2 +
      432 * r ^ 4 * y + 144 * r ^ 5
    have h1 : 0 < S₁ := by dsimp [S₁]; clear_value y; positivity
    have h0 : 0 < S₀ := by dsimp [S₀]; clear_value y; positivity
    have hid : -72 * v 1 = 72 * α r * d ^ 2 + 3 * r ^ 3 * S₁ * d + r ^ 6 * S₀ := by simp [v,
      bToBMatrix1_def, rawDomVec132J, redMat132J_eq, restitutionAlpha_def, u, hlam, S₁, S₀, y]; ring
    linarith [show 0 < 72 * α r * d ^ 2 + 3 * r ^ 3 * S₁ * d + r ^ 6 * S₀ by positivity]
  have hp1a2_neg : α r * v 1 - v 2 < 0 := by
    set S₁ := 2 * y ^ 5 + 57 * r * y ^ 4 + 272 * r ^ 2 * y ^ 3 + 540 * r ^ 3 * y ^ 2 +
      464 * r ^ 4 * y + 144 * r ^ 5
    set S₀ := (175 * r ^ 2 - 2 * y ^ 2) * y ^ 4 + 15 * r * y ^ 5 + 708 * r ^ 3 * y ^ 3 +
      1276 * r ^ 4 * y ^ 2 + 1008 * r ^ 5 * y + 288 * r ^ 6
    have h1 : 0 < S₁ := by dsimp [S₁]; clear_value y; positivity
    have h0 : 0 < S₀ := by
      have : 0 < 175 * r ^ 2 - 2 * y ^ 2 := by dsimp [y]; nlinarith [hr5.1, hr5.2]
      dsimp [S₀]; clear_value y; positivity
    have hid : -144 * (α r * v 1 - v 2) = 144 * α r ^ 2 * d ^ 2 + 3 * r ^ 3 * S₁ * d + r ^ 6
        * S₀ := by simp [v, bToBMatrix1_def, rawDomVec132J, redMat132J_eq, restitutionAlpha_def,
          u, hlam, S₁, S₀, y]; ring
    linarith [show 0 < 144 * α r ^ 2 * d ^ 2 + 3 * r ^ 3 * S₁ * d + r ^ 6 * S₀ by positivity]
  have hv0 : 0 < v 0 := by simpa [v, matAct_bToBMatrix1] using mul_pos hrr hsw
  have hv2 : v 2 < 0 := by
    simpa [v, matAct_bToBMatrix1] using mul_neg_of_pos_of_neg (sq_pos_of_pos hrr) hu2
  have hv_c3 : v ∈ branchCone r .three :=
    (mem_branchCone_three_iff r v).mpr ⟨hv0, hv2, hp1_neg, hp1a2_neg⟩
  have hw0 : 0 < w 0 := by simpa [w, matAct_bToBMatrix3] using mul_pos (sq_pos_of_pos hrr) hv0
  have hw2 : w 2 < 0 := by
    simpa [w, matAct_bToBMatrix3] using mul_neg_of_pos_of_neg hrr hp1a2_neg
  have hP2w : matAct (bToBMatrix2 r) w = domEig132J r • matAct revMatrixJ u := by
    rw [show matAct (bToBMatrix2 r) w = matAct (wordMatrix r pat132HalfWord) u by
        simp [w, v, pat132HalfWord],
      show matAct (wordMatrix r pat132HalfWord) u = matAct revMatrixJ (matAct (redMat132J r) u) by
        rw [redMat132J_def, ← matAct_mul, ← Matrix.mul_assoc, revMatrixJ_mul_self, Matrix.one_mul],
      rawDomVec132J_eig hr01, matAct_smul]
  have hlam_neg := (isRoot_charpoly_domEig132J hr01).2.1; have hw_c2 : w ∈ branchCone r .two := by
    rw [mem_branchCone_two_iff]; have h0' := congrArg (· 0) hP2w; have h2' := congrArg (· 2) hP2w
    rw [matAct_bToBMatrix2, vec3Mk_apply_zero] at h0'
    rw [matAct_bToBMatrix2, vec3Mk_apply_two] at h2'
    simp [revMatrixJ_def] at h0' h2'; exact ⟨hw0, hw2, by nlinarith, by nlinarith⟩
  rw [pat132HalfWord_def, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone hu_c1,
    bToBMatrix_one, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone hv_c3,
    bToBMatrix_three, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone hw_c2]
  exact ⟨hu_c1, hv_c3, hw_c2, followsWord_nil r _⟩
/-- **Theorem 7.1 (existence and local stability of `132312`)**: for $r \in
(r_{\mathrm{crit},132^J}, 1)$, `‖domVec132J r‖⁻¹ • domVec132J r` generates `132312` and is locally
asymptotically stable on $X$. -/
theorem isLocallyStableWordPoint_pat132 {r : ℝ} (hr : r ∈ Set.Ioo critR132J 1) :
    IsLocallyStableWordPoint r pat132Word (‖domVec132J r‖⁻¹ • domVec132J r) := by
  have hr5 : r ∈ Set.Ioo (1 / 5 : ℝ) 1 := ⟨critR132J_gt_fifth.trans hr.1, hr.2⟩
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr5.1], hr.2⟩
  have hu0_pos := rawDomVec132J_u0_pos hr5
  have heig : matAct (revMatrixJ * wordMatrix r pat132HalfWord) (domVec132J r) = domEig132J r •
      domVec132J r := by
    rw [← redMat132J_def, domVec132J_def, matAct_smul, rawDomVec132J_eig hr01, smul_comm]
  obtain ⟨_, hlam_neg, _⟩ := isRoot_charpoly_domEig132J hr01
  obtain ⟨hfw2, _⟩ := followsWord_palindromic_of_neg_eig (followsWord_pat132HalfWord_domVec132J hr)
    heig hlam_neg
  have hnorm : 0 < ‖domVec132J r‖ := norm_pos_iff.mpr fun h0 ↦ by
    simpa [domVec132J_def, inv_mul_cancel₀ hu0_pos.ne'] using congrArg (· 0) h0
  set u₁ := ‖domVec132J r‖⁻¹ • domVec132J r; obtain ⟨p, q, hcp, hdom⟩ := domEig132J_dominant hr01
  have hcp_full : (wordMatrix r pat132Word).charpoly = (X - C (domEig132J r ^ 2)) * (X ^ 2 + C (2 *
      q - p ^ 2) * X + C (q ^ 2)) := by
    rw [pat132Word_eq_append, wordMatrix_append_map_swap13, ← redMat132J_def]
    exact charpoly_sq_of_charpoly hcp
  have hdom_full : ∀ z : ℂ, z ^ 2 + ((2 * q - p ^ 2 : ℝ) : ℂ) * z + ((q ^ 2 : ℝ) : ℂ) = 0 →
      ‖z‖ < domEig132J r ^ 2 := by
    obtain ⟨z₁, z₂, hsum, hprod, hiff, _, _⟩ := quad_complex_roots p q; intro z hz
    rw [show z ^ 2 + ((2 * q - p ^ 2 : ℝ) : ℂ) * z + ((q ^ 2 : ℝ) : ℂ) = (z - z₁ ^ 2) * (z - z₂ ^ 2)
      by push_cast; linear_combination z * ((z₁ + z₂ - (p : ℂ)) * hsum - 2 * hprod) -
        (z₁ * z₂ + (q : ℂ)) * hprod, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl
    · have := hdom z₁ ((hiff z₁).mpr (.inl rfl)); rw [norm_pow]; nlinarith [norm_nonneg z₁]
    · have := hdom z₂ ((hiff z₂).mpr (.inr rfl)); rw [norm_pow]; nlinarith [norm_nonneg z₂]
  have heig_full : matAct (wordMatrix r pat132Word) u₁ = domEig132J r ^ 2 • u₁ := by
    rw [pat132Word_eq_append, wordMatrix_append_map_swap13, sq, matAct_mul]
    simp only [u₁, matAct_smul, heig, smul_smul]; congr 1; ring
  exact isLocallyStableWordPoint_of_dominant_eig hr01.1 (by simp [pat132Word])
    (by simp [u₁, norm_smul, inv_mul_cancel₀ hnorm.ne']) (followsWord_smul_of_pos (inv_pos.mpr
    hnorm) hfw2) heig_full (sq_pos_of_ne_zero hlam_neg.ne) hcp_full hdom_full
/-- **Theorem 7.1 (uniqueness)**: on $(r_{\mathrm{crit},132^J}, 1)$, `u` generates `132312` iff
`u = ‖domVec132J r‖⁻¹ • domVec132J r`. -/
theorem isPeriodicWordPoint_pat132_iff {r : ℝ} (hr : r ∈ Set.Ioo critR132J 1) (u : Vec3) :
    IsPeriodicWordPoint r pat132Word u ↔ u = ‖domVec132J r‖⁻¹ • domVec132J r := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ (isLocallyStableWordPoint_pat132 hr).1⟩
  have hr5 : r ∈ Set.Ioo (1 / 5 : ℝ) 1 := ⟨critR132J_gt_fifth.trans hr.1, hr.2⟩
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr5.1], hr.2⟩
  obtain ⟨_, hnorm, _, hcone0, _, hμ₀, heig2⟩ := hp.properties hr01.1 (by simp [pat132Word])
  rw [pat132Word_eq_append, wordMatrix_append_map_swap13, ← redMat132J_def] at hμ₀ heig2
  set μ₀ := ‖matAct (redMat132J r ^ 2) u‖; set s := Real.sqrt μ₀; have hs_sq := Real.sq_sqrt hμ₀.le
  have hdet2 : ((redMat132J r ^ 2).charpoly).eval μ₀ = 0 := by
    rw [Matrix.eval_charpoly]; by_contra hne
    exact matAct_ne_zero_of_det_ne_zero hne (by rw [← norm_pos_iff, hnorm]; exact zero_lt_one)
      (by rw [matAct_sub_left, heig2]; ext i; simp [Matrix.scalar_apply])
  have hprod : (redMat132J r).charpoly.eval s * (redMat132J r).charpoly.eval (-s) = 0 := by
    have h := eval_charpoly_sq (redMat132J r) s; rw [hs_sq, hdet2] at h; linarith
  have hs_ne : (redMat132J r).charpoly.eval s ≠ 0 := fun h0 ↦ by
    linarith [unique_real_root_of_gt_fifth hr5 h0, Real.sqrt_nonneg μ₀,
      (isRoot_charpoly_domEig132J hr01).2.1]
  have hns_eq : -s = domEig132J r :=
    unique_real_root_of_gt_fifth hr5 ((mul_eq_zero.mp hprod).resolve_left hs_ne)
  have heig : matAct (redMat132J r) u = domEig132J r • u :=
    eig_of_sq_eig (by rw [← hns_eq, neg_sq]; exact hs_sq) heig2 (by rwa [← hns_eq, neg_neg])
  set c := u 2 / rawDomVec132J r 2; have hsmul := eig_redMat132J_eq_smul hr01 heig
  have hu0_pos := rawDomVec132J_u0_pos hr5
  have hc_pos : 0 < c := div_pos_of_neg_of_neg (branchCone_subset_openQuadrantCone r _ hcone0).2
    (rawDomVec132J_two_neg hr01)
  have hnorm_u : c * ‖rawDomVec132J r‖ = 1 := by have h := congrArg norm hsmul; rwa [hnorm,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, eq_comm] at h
  have hraw_pos : 0 < ‖rawDomVec132J r‖ := by nlinarith
  dsimp only [c] at hnorm_u; rw [hsmul, eq_inv_of_mul_eq_one_left hnorm_u, domVec132J_def,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0_pos), mul_inv, inv_inv, smul_smul]
  congr 1; field_simp [hu0_pos.ne', hraw_pos.ne']
/-- **Theorem 7.1 (combined uniqueness and local stability)**. -/
theorem existsUnique_isPeriodicWordPoint_pat132 {r : ℝ} (hr : r ∈ Set.Ioo critR132J 1) : ∃! u :
    Vec3, IsPeriodicWordPoint r pat132Word u ∧ IsLocallyStableWordPoint r pat132Word u :=
  ⟨‖domVec132J r‖⁻¹ • domVec132J r, ⟨(isLocallyStableWordPoint_pat132 hr).1,
  isLocallyStableWordPoint_pat132 hr⟩, fun u hu ↦ (isPeriodicWordPoint_pat132_iff hr u).mp hu.1⟩
/-- **Remark 7.2**: on $(0, r_{\mathrm{crit},132^J}]$, no point in $X$ generates `132312` stably. -/
theorem not_exists_isLocallyStableWordPoint_pat132_of_le_critR132J {r : ℝ} (hr : r ∈ Set.Ioc (0 :
    ℝ) critR132J) : ¬ ∃ u, IsLocallyStableWordPoint r pat132Word u := by
  rintro ⟨u₀, hstab⟩; have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt critR132J_spec.1.2⟩
  rw [pat132Word_eq_append] at hstab
  obtain ⟨hcone0, _, lam₀, p₀, q₀, hlam₀_neg, heig₀, hcp₀, hdom₀⟩ :=
    hstab.palindromic_neg_dominant_eig hr01.1 (by simp [pat132HalfWord])
  rw [← redMat132J_def] at heig₀ hcp₀
  have hlam₀_eq : lam₀ = domEig132J r := by
    by_contra hne; have hrootD := (isRoot_charpoly_domEig132J hr01).2.2; rw [hcp₀] at hrootD
    simp at hrootD; have hlt1 := hdom₀ (domEig132J r : ℝ)
      (by exact_mod_cast hrootD.resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
    obtain ⟨p₁, q₁, hcp₁, hdom₁⟩ := domEig132J_dominant hr01
    have hroot0 : (redMat132J r).charpoly.eval lam₀ = 0 := by rw [hcp₀]; simp
    rw [hcp₁] at hroot0; simp at hroot0
    have hlt2 := hdom₁ (lam₀ : ℝ) (by exact_mod_cast hroot0.resolve_left (sub_ne_zero.mpr hne))
    simp [Complex.norm_real, abs_of_neg (isRoot_charpoly_domEig132J hr01).2.1,
      abs_of_neg hlam₀_neg] at hlt1 hlt2; linarith
  rw [hlam₀_eq] at heig₀; have hc_pos : 0 < u₀ 2 / rawDomVec132J r 2 := div_pos_of_neg_of_neg
    (branchCone_subset_openQuadrantCone r _ hcone0).2 (rawDomVec132J_two_neg hr01)
  have hsw_pos : 0 < α r * u₀ 1 - u₀ 0 := ((mem_branchCone_one_iff r u₀).mp (by simpa
    [pat132HalfWord] using hcone0)).2.2.2
  rw [eig_redMat132J_eq_smul hr01 heig₀] at hsw_pos; simp only [PiLp.smul_apply, smul_eq_mul]
    at hsw_pos
  have hraw_pos : 0 < α r * rawDomVec132J r 1 - rawDomVec132J r 0 := by nlinarith
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · linarith [((rawDomVec132J_sw_sign hr01).1).mpr rfl]
  · linarith [(rawDomVec132J_sw_sign hr01).2.2 hlt]

end
end Papers.arxiv_2512_24812
