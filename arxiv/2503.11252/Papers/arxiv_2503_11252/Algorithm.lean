module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11252.Embedding

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Modulated $\ell_1$ Schur Stability Algorithm (`arXiv:2503.11252`, Section 5)

Formalization of Section 5 (`\label{algorithm}`, lines 738–862) of Ziyad AlSharawi, Jose S.
Cánovas, and Sadok Kallel, *"Constrained polynomial roots and a modulated approach to Schur
stability"* (`arXiv:2503.11252v1`, `RevisedV4.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_11252.coeffTau`, `Papers.arxiv_2503_11252.isTauMonotone_linearDiffMap`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_linearDiffMap_of_sum_abs_lt_one`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_of_monic_of_polyL1Norm_lt_two`
- `Papers.arxiv_2503_11252.eval_one_pos_of_isSchurStablePoly`,
  `Papers.arxiv_2503_11252.neg_one_pow_mul_eval_neg_one_pos_of_isSchurStablePoly`,
  `Papers.arxiv_2503_11252.abs_eval_zero_lt_one_of_isSchurStablePoly`,
  `Papers.arxiv_2503_11252.jury_necessary_of_polyL1Norm_lt_two`
- `Papers.arxiv_2503_11252.isSchurStablePoly_iff_polyL1Norm_lt_two_of_nonpos`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_iff_polyL1Norm_lt_two_of_neg`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_iff_polyL1Norm_lt_two_of_alternating_nonpos`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_iff_polyL1Norm_lt_two_of_alternating_neg`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_three_iff_polyL1Norm_lt_two`
- `Papers.arxiv_2503_11252.iterCoeffs`, `Papers.arxiv_2503_11252.iterPoly`,
  `Papers.arxiv_2503_11252.monicOfCoeff_dvd_iterPoly`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_of_iterCoeffs_sum_lt_one`
- `Papers.arxiv_2503_11252.firstStepCoeffs`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_of_firstStepCoeffs_sum_lt_one`,
  `Papers.arxiv_2503_11252.substAtVarCoeffs`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_of_substAtVarCoeffs_sum_lt_one`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`):

- Section 5, Proposition 5.1 (`\label{Pr-MainTheorem}`, lines 753–794):
  mixed-monotone embedding proof of the $\ell_1$-stability criterion (`\|p\|_1 < 2`), Smithies /
  Jury necessary conditions, and exact $\ell_1$ necessity and sufficiency on the negative and
  sign-alternating orthants as well as the degree-$3$ regime $a_1 < 0$, $a_2 a_0 > 0$.
- Section 5, Theorem 5.2 (`\label{Th-Algorithm}`, `\eqref{Eq-higherorder2}`, lines 808–840):
  companion-column multi-step iteration (`iterCoeffs`, `iterPoly`), explicit first-nonzero
  single-step substitution (`firstStepCoeffs`), and arbitrary-variable substitution
  (`substAtVarCoeffs`, line 827).
- Section 5, Remark 5.1 (lines 844–848): `jury_necessary_of_polyL1Norm_lt_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_11252

open PaperLib

/-! ### 1. Mixed-Monotone Sufficiency of the $\ell_1$ Condition -/

/-- Sign signature associated with the coefficients of `linearDiffMap a`, assigning `-1` on
coordinates where `0 ≤ a i.rev` (antitone action) and `1` where `a i.rev < 0` (monotone
action). -/
noncomputable def coeffTau {n : ℕ} (a : Fin n → ℝ) : Fin n → ℤ := by
  classical
  exact fun i ↦ if 0 ≤ a i.rev then -1 else 1

theorem coeffTau_def {n : ℕ} (a : Fin n → ℝ) :
    coeffTau a = fun i ↦ by classical exact if 0 ≤ a i.rev then -1 else 1 := by
  rfl

theorem coeffTau_apply {n : ℕ} (a : Fin n → ℝ) (i : Fin n) [Decidable (0 ≤ a i.rev)] :
    coeffTau a i = if 0 ≤ a i.rev then -1 else 1 := by
  classical
  simp [coeffTau]

/-- The coefficient-induced signature `coeffTau a` takes values in `{-1, 1}`. -/
theorem isSignSignature_coeffTau {n : ℕ} (a : Fin n → ℝ) : IsSignSignature (coeffTau a) := by
  classical
  rw [isSignSignature_iff]
  intro i
  rw [coeffTau_apply]
  split_ifs <;> simp

/-- Every linear difference map `linearDiffMap a` is monotone with respect to the partial order
induced by `coeffTau a`. -/
theorem isTauMonotone_linearDiffMap {n : ℕ} (a : Fin n → ℝ) :
    IsTauMonotone (coeffTau a) (linearDiffMap a) := by
  classical
  rw [isTauMonotone_iff]
  intro u v huv
  simp only [linearDiffMap_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := leTau_iff.mp huv j.rev
  rw [coeffTau_apply, Fin.rev_rev] at hj
  by_cases ha : 0 ≤ a j
  · have hvu : v j.rev ≤ u j.rev := hj.2 (by simp [ha])
    exact mul_le_mul_of_nonpos_left hvu (neg_nonpos.mpr ha)
  · have huv' : u j.rev ≤ v j.rev := hj.1 (by simp [ha])
    exact mul_le_mul_of_nonneg_left huv' (neg_nonneg.mpr (le_of_not_ge ha))

/-- Sum $s = \sum_{a_j < 0} (-a_j) \ge 0$ of the positive linear weights of `linearDiffMap a`. -/
noncomputable def linearPosSum {n : ℕ} (a : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ j : Fin n, if a j < 0 then -a j else 0

theorem linearPosSum_def {n : ℕ} (a : Fin n → ℝ) :
    linearPosSum a = ∑ j : Fin n, by classical exact if a j < 0 then -a j else 0 := by
  rfl

/-- Sum $t = \sum_{a_j \ge 0} (-a_j) \le 0$ of the nonpositive linear weights of
`linearDiffMap a`. -/
noncomputable def linearNegSum {n : ℕ} (a : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ j : Fin n, if 0 ≤ a j then -a j else 0

theorem linearNegSum_def {n : ℕ} (a : Fin n → ℝ) :
    linearNegSum a = ∑ j : Fin n, by classical exact if 0 ≤ a j then -a j else 0 := by
  rfl

/-- The positive-weight sum `linearPosSum a` is nonnegative. -/
theorem linearPosSum_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ linearPosSum a := by
  classical
  rw [linearPosSum_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with h <;> linarith

/-- The nonpositive-weight sum `linearNegSum a` is nonpositive. -/
theorem linearNegSum_nonpos {n : ℕ} (a : Fin n → ℝ) : linearNegSum a ≤ 0 := by
  classical
  rw [linearNegSum_def]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  split_ifs with h <;> linarith

/-- The difference `linearPosSum a - linearNegSum a` equals the $\ell_1$ coefficient sum
$\sum_j |a_j|$. -/
theorem linearPosSum_sub_linearNegSum {n : ℕ} (a : Fin n → ℝ) :
    linearPosSum a - linearNegSum a = ∑ j : Fin n, |a j| := by
  classical
  rw [linearPosSum_def, linearNegSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : 0 ≤ a j
  · have hnot : ¬ a j < 0 := not_lt_of_ge h
    simp [h, hnot, abs_of_nonneg h]
  · have hlt : a j < 0 := lt_of_not_ge h
    simp [h, hlt, abs_of_neg hlt]

/-- Evaluation of `linearDiffMap a` at the minimal corner `pTau (coeffTau a) x y`. -/
theorem linearDiffMap_pTau_coeffTau {n : ℕ} (a : Fin n → ℝ) (x y : ℝ) :
    linearDiffMap a (pTau (coeffTau a) x y) = linearPosSum a * x + linearNegSum a * y := by
  classical
  rw [linearDiffMap_apply, linearPosSum_def, linearNegSum_def, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pTau_apply, coeffTau_apply, Fin.rev_rev]
  by_cases h : 0 ≤ a j
  · have hnot : ¬ a j < 0 := not_lt_of_ge h
    simp [h, hnot, show (-1 : ℤ) ≠ 1 by decide]
  · have hlt : a j < 0 := lt_of_not_ge h
    simp [h, hlt]

/-- Evaluation of `linearDiffMap a` at the maximal corner `pTauDual (coeffTau a) x y`. -/
theorem linearDiffMap_pTauDual_coeffTau {n : ℕ} (a : Fin n → ℝ) (x y : ℝ) :
    linearDiffMap a (pTauDual (coeffTau a) x y) = linearNegSum a * x + linearPosSum a * y := by
  rw [pTauDual_def, linearDiffMap_pTau_coeffTau, add_comm]

/-- When $n \ge 1$ and $\sum_{j=0}^{n-1} |a_j| < 1$, the zero equilibrium is a global attractor
of `linearDiffMap a`. -/
theorem isGlobalAttractor_linearDiffMap_of_sum_abs_lt_one {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∑ j : Fin n, |a j| < 1) :
    IsGlobalAttractor (linearDiffMap a) 0 := by
  let s := linearPosSum a
  let t := linearNegSum a
  have ht_nonpos : t ≤ 0 := linearNegSum_nonpos a
  have hst : s - t < 1 := by
    simpa [s, t, linearPosSum_sub_linearNegSum] using ha
  refine isGlobalAttractor_of_tauMonotone_box hn (isSignSignature_coeffTau a)
    (continuous_linearDiffMap a) (isTauMonotone_linearDiffMap a)
    (isScalarFixedPt_linearDiffMap_zero a) ?_ ?_ ?_
  · intro c hc
    rw [isScalarFixedPt_iff, ← pTau_same (coeffTau a) c, linearDiffMap_pTau_coeffTau] at hc
    change s * c + t * c = c at hc
    have h1 : 0 < 1 - s - t := by linarith
    have hmul : (1 - s - t) * c = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left h1.ne'
  · intro x y hps
    rcases isPseudoFixedPt_iff.mp hps with ⟨hne, hx, hy⟩
    rw [linearDiffMap_pTau_coeffTau] at hx
    rw [linearDiffMap_pTauDual_coeffTau] at hy
    change s * x + t * y = x at hx
    change t * x + s * y = y at hy
    have h1 : 0 < 1 - (s - t) := by linarith
    have hmul : (1 - (s - t)) * (x - y) = 0 := by linarith
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1.ne'))
  · intro X₀
    obtain ⟨x, y, hfeas, hlo, hhi⟩ :=
      exists_strictFeasiblePair_box_of_sub_lt_one (isSignSignature_coeffTau a) hst X₀
    rcases strictFeasiblePair_iff.mp hfeas with ⟨hxy, h1, h2⟩
    refine ⟨x, y, hxy, hlo, hhi, ?_, ?_⟩
    · rw [linearDiffMap_pTau_coeffTau]; exact h1
    · rw [linearDiffMap_pTauDual_coeffTau]; exact h2

/-- If $\sum_{j=0}^{n-1} |a_j| < 1$, then the monic polynomial `TauCeti.Polynomial.monicOfCoeff a`
is Schur-stable. -/
theorem isSchurStablePoly_monicOfCoeff_of_sum_abs_lt_one {n : ℕ} {a : Fin n → ℝ}
    (ha : ∑ j : Fin n, |a j| < 1) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isSchurStablePoly_iff]
    intro z hz
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, TauCeti.Polynomial.map_monicOfCoeff,
      TauCeti.Polynomial.eval_monicOfCoeff] at hz
    simp at hz
  · exact (isGlobalAttractor_linearDiffMap_zero_iff hn a).mp
      (isGlobalAttractor_linearDiffMap_of_sum_abs_lt_one hn ha)

/-- If $\|p\|_1 < 2$ for $p = \mathrm{monicOfCoeff}(a)$, then $p$ is Schur-stable. -/
theorem isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two {n : ℕ} {a : Fin n → ℝ}
    (ha : polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  rw [polyL1Norm_monicOfCoeff] at ha
  exact isSchurStablePoly_monicOfCoeff_of_sum_abs_lt_one (by linarith)

/-- Every monic real polynomial $p \in \mathbb{R}[X]$ satisfying `polyL1Norm p < 2` is
Schur-stable. -/
theorem isSchurStablePoly_of_monic_of_polyL1Norm_lt_two {p : Polynomial ℝ} (hp : p.Monic)
    (h : polyL1Norm p < 2) : IsSchurStablePoly p := by
  have heq := TauCeti.Polynomial.monicOfCoeff_coeff hp rfl
  rw [← heq] at h ⊢
  exact isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two h

/-! ### 2. Jury / Smithies Necessary Conditions and Exact $\ell_1$ Regimes -/

/-- Every Schur-stable monic real polynomial `TauCeti.Polynomial.monicOfCoeff a` takes a strictly
positive value at $1$. -/
theorem eval_one_pos_of_isSchurStablePoly {n : ℕ} {a : Fin n → ℝ}
    (h : IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a)) :
    0 < (TauCeti.Polynomial.monicOfCoeff a).eval 1 := by
  let p := TauCeti.Polynomial.monicOfCoeff a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [TauCeti.Polynomial.eval_monicOfCoeff]
  · by_contra hle
    push Not at hle
    let S : ℝ := ∑ j : Fin n, |a j|
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ abs_nonneg (a j)
    let R : ℝ := 2 + S
    have hR_ge_one : 1 ≤ R := by linarith
    have hR_pos : 0 < R := by linarith
    have hpR_pos : 0 < p.eval R := by
      have hterm : -S * R ^ (n - 1) ≤ ∑ j : Fin n, a j * R ^ j.1 := by
        have hS_mul : -S * R ^ (n - 1) = ∑ j : Fin n, -(|a j| * R ^ (n - 1)) := by
          dsimp [S]
          rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
        rw [hS_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow : R ^ j.1 ≤ R ^ (n - 1) :=
          pow_le_pow_right₀ hR_ge_one (by omega)
        have hpow_nonneg : 0 ≤ R ^ j.1 := pow_nonneg hR_pos.le j.1
        have h1 : -(|a j| * R ^ (n - 1)) ≤ -(|a j| * R ^ j.1) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hpow (abs_nonneg (a j)))
        have h2 : -(|a j| * R ^ j.1) ≤ a j * R ^ j.1 := by
          simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le (a j)) hpow_nonneg
        exact h1.trans h2
      have hRn : R ^ n = R * R ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hpR_eq : p.eval R = R * R ^ (n - 1) + ∑ j : Fin n, a j * R ^ j.1 := by
        rw [← hRn]
        exact TauCeti.Polynomial.eval_monicOfCoeff a R
      have hpow_pos : 0 < R ^ (n - 1) := pow_pos hR_pos (n - 1)
      have h2R : 2 * R ^ (n - 1) ≤ p.eval R := by
        have hRS : (R - S) * R ^ (n - 1) = 2 * R ^ (n - 1) := by simp [R]
        linarith
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (p.eval 1) (p.eval R) := ⟨hle, hpR_pos.le⟩
    obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hR_ge_one p.continuousOn hmem
    have haeval : Polynomial.aeval (r : ℂ) p = 0 := by
      have hr_eval : p.eval r = 0 := hr0
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change Polynomial.eval (algebraMap ℝ ℂ r) (Polynomial.map (algebraMap ℝ ℂ) p) = 0
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hr_eval, map_zero]
    have hlt : ‖(r : ℂ)‖ < 1 := isSchurStablePoly_iff.mp h (r : ℂ) haeval
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hrIcc.1])] at hlt
    linarith [hrIcc.1]

private lemma aeval_monicOfCoeff_signFlip {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
    (a : Fin n → ℝ) (z : A) :
    Polynomial.aeval z
        (TauCeti.Polynomial.monicOfCoeff (fun j : Fin n ↦ (-1 : ℝ) ^ (n + j.1) * a j)) =
      (-1 : A) ^ n * Polynomial.aeval (-z) (TauCeti.Polynomial.monicOfCoeff a) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map,
    TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.map_monicOfCoeff,
    TauCeti.Polynomial.eval_monicOfCoeff, TauCeti.Polynomial.eval_monicOfCoeff, mul_add,
    Finset.mul_sum]
  congr 1
  · rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_neg, map_one, neg_eq_neg_one_mul z, mul_pow, pow_add]
    ring

/-- Every Schur-stable monic real polynomial `TauCeti.Polynomial.monicOfCoeff a` of degree $n$
satisfies $0 < (-1)^n p(-1)$. -/
theorem neg_one_pow_mul_eval_neg_one_pos_of_isSchurStablePoly {n : ℕ} {a : Fin n → ℝ}
    (h : IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a)) :
    0 < (-1 : ℝ) ^ n * (TauCeti.Polynomial.monicOfCoeff a).eval (-1) := by
  let a' : Fin n → ℝ := fun j ↦ (-1 : ℝ) ^ (n + j.1) * a j
  have hschur : IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a') := by
    rw [isSchurStablePoly_iff]
    intro z hz
    rw [aeval_monicOfCoeff_signFlip] at hz
    have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hneg : Polynomial.aeval (-z) (TauCeti.Polynomial.monicOfCoeff a) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hpow_ne
    simpa using isSchurStablePoly_iff.mp h (-z) hneg
  have hpos := eval_one_pos_of_isSchurStablePoly hschur
  have heval := aeval_monicOfCoeff_signFlip (A := ℝ) a 1
  simp only [Polynomial.aeval_def] at heval
  change (TauCeti.Polynomial.monicOfCoeff a').eval 1 =
      (-1 : ℝ) ^ n * (TauCeti.Polynomial.monicOfCoeff a).eval (-1) at heval
  rw [← heval]
  exact hpos

private lemma norm_multiset_prod_le_one {m : Multiset ℂ} (hm : ∀ z ∈ m, ‖z‖ ≤ 1) :
    ‖m.prod‖ ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons w rest ih =>
    rw [Multiset.prod_cons, norm_mul]
    have hw : ‖w‖ ≤ 1 := hm w (Multiset.mem_cons_self w rest)
    have hrest : ‖rest.prod‖ ≤ 1 := ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
    nlinarith [norm_nonneg w, norm_nonneg rest.prod]

/-- Every Schur-stable monic real polynomial `TauCeti.Polynomial.monicOfCoeff a` of positive
degree $n \ge 1$ satisfies $|p(0)| < 1$. -/
theorem abs_eval_zero_lt_one_of_isSchurStablePoly {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (h : IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a)) :
    |(TauCeti.Polynomial.monicOfCoeff a).eval 0| < 1 := by
  let p := TauCeti.Polynomial.monicOfCoeff a
  let aC : Fin n → ℂ := fun i ↦ algebraMap ℝ ℂ (a i)
  let s : Sym ℂ n := (Sym.coeffEquiv ℂ n).symm aC
  have hs_poly : (Sym.toMonic s : Polynomial ℂ) = p.map (algebraMap ℝ ℂ) := by
    rw [Sym.toMonic_coeffEquiv_symm, TauCeti.Polynomial.map_monicOfCoeff]
  have hs_lt : ∀ z ∈ (s : Multiset ℂ), ‖z‖ < 1 := by
    intro z hz
    have hroot : (Sym.toMonic s : Polynomial ℂ).IsRoot z := Sym.mem_iff_isRoot.mp hz
    rw [Polynomial.IsRoot.def, hs_poly, Polynomial.eval_map, ← Polynomial.aeval_def] at hroot
    exact isSchurStablePoly_iff.mp h z hroot
  have hcard : 0 < (s : Multiset ℂ).card := by
    rw [Sym.card_coe]
    exact hn
  obtain ⟨z₀, hz₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hz₀
  have hm'_le : ‖m'.prod‖ ≤ 1 := norm_multiset_prod_le_one fun z hz ↦ by
    refine (hs_lt z ?_).le
    rw [hm']
    exact Multiset.mem_cons_of_mem hz
  have hprod_lt : ‖(s : Multiset ℂ).prod‖ < 1 := by
    rw [hm', Multiset.prod_cons, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z₀) hm'_le) (hs_lt z₀ hz₀)
  have heval0 : algebraMap ℝ ℂ (p.eval 0) = (-1 : ℂ) ^ n * (s : Multiset ℂ).prod := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_map, ← hs_poly,
      Sym.coeff_zero_toMonic]
  have hnorm_eq : |p.eval 0| = ‖(s : Multiset ℂ).prod‖ := by
    have h1 : ‖algebraMap ℝ ℂ (p.eval 0)‖ = |p.eval 0| := by simp
    rw [← h1, heval0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rwa [hnorm_eq]

/-- When $n \ge 1$, the $\ell_1$-condition `polyL1Norm (monicOfCoeff a) < 2` directly implies all
three Jury necessary conditions: $|p(0)| < 1$, $0 < p(1)$, and $0 < (-1)^n p(-1)$. -/
theorem jury_necessary_of_polyL1Norm_lt_two {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2) :
    |(TauCeti.Polynomial.monicOfCoeff a).eval 0| < 1 ∧
      0 < (TauCeti.Polynomial.monicOfCoeff a).eval 1 ∧
      0 < (-1 : ℝ) ^ n * (TauCeti.Polynomial.monicOfCoeff a).eval (-1) := by
  have hp := isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two ha
  exact ⟨abs_eval_zero_lt_one_of_isSchurStablePoly hn hp,
    eval_one_pos_of_isSchurStablePoly hp,
    neg_one_pow_mul_eval_neg_one_pos_of_isSchurStablePoly hp⟩

/-- When every coefficient $a_k \le 0$, Schur stability of `TauCeti.Polynomial.monicOfCoeff a` is
equivalent to `polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2`. -/
theorem isSchurStablePoly_iff_polyL1Norm_lt_two_of_nonpos {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, a k ≤ 0) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) ↔
      polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2 := by
  refine ⟨fun h ↦ ?_, isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two⟩
  have h1 := eval_one_pos_of_isSchurStablePoly h
  rw [TauCeti.Polynomial.eval_monicOfCoeff] at h1
  simp only [one_pow, mul_one] at h1
  have habs : ∑ k : Fin n, |a k| = -∑ k : Fin n, a k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonpos (ha k)
  rw [polyL1Norm_monicOfCoeff, habs]
  linarith

/-- When every coefficient $a_k < 0$, Schur stability of `TauCeti.Polynomial.monicOfCoeff a` is
equivalent to `polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2`. -/
theorem isSchurStablePoly_iff_polyL1Norm_lt_two_of_neg {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, a k < 0) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) ↔
      polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2 :=
  isSchurStablePoly_iff_polyL1Norm_lt_two_of_nonpos fun k ↦ (ha k).le

/-- Under the alternating sign condition $(-1)^{k + n} a_k \le 0$ for all $k$, Schur stability of
`TauCeti.Polynomial.monicOfCoeff a` is equivalent to
`polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2`. -/
theorem isSchurStablePoly_iff_polyL1Norm_lt_two_of_alternating_nonpos {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, (-1 : ℝ) ^ (k.1 + n) * a k ≤ 0) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) ↔
      polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2 := by
  refine ⟨fun h ↦ ?_, isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two⟩
  have hneg1 := neg_one_pow_mul_eval_neg_one_pos_of_isSchurStablePoly h
  have hexp : (-1 : ℝ) ^ n * (TauCeti.Polynomial.monicOfCoeff a).eval (-1) =
      1 + ∑ k : Fin n, (-1 : ℝ) ^ (k.1 + n) * a k := by
    rw [TauCeti.Polynomial.eval_monicOfCoeff, mul_add, Finset.mul_sum, ← pow_add, ← two_mul,
      pow_mul]
    simp only [neg_one_sq, one_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  have habs : ∑ k : Fin n, |a k| = -∑ k : Fin n, (-1 : ℝ) ^ (k.1 + n) * a k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnorm : |(-1 : ℝ) ^ (k.1 + n) * a k| = |a k| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← hnorm, abs_of_nonpos (ha k)]
  rw [polyL1Norm_monicOfCoeff, habs]
  linarith

/-- Under the strict alternating sign condition $(-1)^{k + n} a_k < 0$ for all $k$, Schur
stability of `TauCeti.Polynomial.monicOfCoeff a` is equivalent to
`polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2`. -/
theorem isSchurStablePoly_iff_polyL1Norm_lt_two_of_alternating_neg {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, (-1 : ℝ) ^ (k.1 + n) * a k < 0) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) ↔
      polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2 :=
  isSchurStablePoly_iff_polyL1Norm_lt_two_of_alternating_nonpos fun k ↦ (ha k).le

/-- For cubic monic real polynomials $x^3 + a_2 x^2 + a_1 x + a_0$ satisfying $a_1 < 0$ and
$0 < a_2 a_0$, Schur stability is equivalent to
`polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2`. -/
theorem isSchurStablePoly_three_iff_polyL1Norm_lt_two {a : Fin 3 → ℝ} (ha₁ : a 1 < 0)
    (ha₂₀ : 0 < a 2 * a 0) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) ↔
      polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) < 2 := by
  rcases mul_pos_iff.mp ha₂₀ with ⟨ha₂, ha₀⟩ | ⟨ha₂, ha₀⟩
  · refine isSchurStablePoly_iff_polyL1Norm_lt_two_of_alternating_neg fun k ↦ ?_
    fin_cases k <;> norm_num <;> linarith
  · refine isSchurStablePoly_iff_polyL1Norm_lt_two_of_neg fun k ↦ ?_
    fin_cases k <;> assumption

/-! ### 3. Multi-Step Companion Iteration, Single-Step Formula, and Variable Substitution -/

/-- Multi-step companion-column coefficient sequence associated with
`TauCeti.Polynomial.monicOfCoeff a`: step `0` is `-a`, and step `m + 1` applies the companion
matrix `Matrix.companion n (TauCeti.Polynomial.monicOfCoeff a)`. -/
noncomputable def iterCoeffs {n : ℕ} (a : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => fun r ↦ -a r
  | m + 1 => (Matrix.companion n (TauCeti.Polynomial.monicOfCoeff a)).mulVec (iterCoeffs a m)

@[simp] theorem iterCoeffs_zero {n : ℕ} (a : Fin n → ℝ) :
    iterCoeffs a 0 = fun r ↦ -a r := by rfl

@[simp] theorem iterCoeffs_succ {n : ℕ} (a : Fin n → ℝ) (m : ℕ) :
    iterCoeffs a (m + 1) =
      (Matrix.companion n (TauCeti.Polynomial.monicOfCoeff a)).mulVec (iterCoeffs a m) := by rfl

/-- Explicit coordinate recurrence for `iterCoeffs` in positive degree `d + 1`. -/
theorem iterCoeffs_succ_apply {d : ℕ} (a : Fin (d + 1) → ℝ) (m : ℕ) (r : Fin (d + 1)) :
    iterCoeffs a (m + 1) r =
      (if h : 0 < r.1 then iterCoeffs a m ⟨r.1 - 1, by omega⟩ else 0) -
        a r * iterCoeffs a m (Fin.last d) := by
  rw [iterCoeffs_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.companion_last_apply, TauCeti.Polynomial.coeff_monicOfCoeff]
  have hshift : (∑ i : Fin d,
      Matrix.companion (d + 1) (TauCeti.Polynomial.monicOfCoeff a) r i.castSucc *
        iterCoeffs a m i.castSucc) =
      if h : 0 < r.1 then iterCoeffs a m ⟨r.1 - 1, by omega⟩ else 0 := by
    simp only [Matrix.companion_castSucc_apply, ite_mul, one_mul, zero_mul]
    refine Fin.cases ?_ ?_ r
    · simp [(Fin.succ_ne_zero _).symm]
    · intro k
      have hk : (⟨(k.succ : Fin (d + 1)).1 - 1, by omega⟩ : Fin (d + 1)) = k.castSucc := by
        ext
        simp
      have hpos : 0 < (k.succ : Fin (d + 1)).1 := Fin.succ_pos k
      simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hpos, ↓reduceDIte]
      rw [hk]
  rw [hshift]
  ring

/-- Closed-form matrix-power representation of `iterCoeffs a m`. -/
theorem iterCoeffs_eq_companion_pow_mulVec {n : ℕ} (a : Fin n → ℝ) (m : ℕ) :
    iterCoeffs a m =
      ((Matrix.companion n (TauCeti.Polynomial.monicOfCoeff a)) ^ m).mulVec (fun r ↦ -a r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterCoeffs_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- The degree-`(n + m)` monic polynomial associated with step `m` of `iterCoeffs a`. -/
noncomputable def iterPoly {n : ℕ} (a : Fin n → ℝ) (m : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ (n + m) -
    ∑ r : Fin n, Polynomial.C (iterCoeffs a m r) * Polynomial.X ^ r.1

theorem iterPoly_def {n : ℕ} (a : Fin n → ℝ) (m : ℕ) :
    iterPoly a m = Polynomial.X ^ (n + m) -
      ∑ r : Fin n, Polynomial.C (iterCoeffs a m r) * Polynomial.X ^ r.1 := by rfl

/-- At step `0`, `iterPoly a 0` coincides with `TauCeti.Polynomial.monicOfCoeff a`. -/
theorem iterPoly_zero {n : ℕ} (a : Fin n → ℝ) :
    iterPoly a 0 = TauCeti.Polynomial.monicOfCoeff a := by
  let p := TauCeti.Polynomial.monicOfCoeff a
  have hp_monic : p.Monic := TauCeti.Polynomial.monic_monicOfCoeff a
  have hp_deg : p.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero,
      TauCeti.Polynomial.natDegree_monicOfCoeff]
  have hchar := (Matrix.charpoly_companion hp_monic hp_deg).symm.trans
    (Matrix.charpoly_companion_eq n p)
  rw [iterPoly_def, Nat.add_zero]
  change Polynomial.X ^ n - ∑ r : Fin n, Polynomial.C (iterCoeffs a 0 r) * Polynomial.X ^ r.1 = p
  rw [hchar]
  simp only [iterCoeffs_zero, map_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [TauCeti.Polynomial.coeff_monicOfCoeff]

/-- Step-`m + 1` polynomial identity relating `iterPoly a (m + 1)` and `iterPoly a m`. -/
theorem iterPoly_succ {d : ℕ} (a : Fin (d + 1) → ℝ) (m : ℕ) :
    iterPoly a (m + 1) = Polynomial.X * iterPoly a m +
      Polynomial.C (iterCoeffs a m (Fin.last d)) * TauCeti.Polynomial.monicOfCoeff a := by
  rw [← iterPoly_zero a, iterPoly_def a (m + 1), iterPoly_def a m, iterPoly_def a 0]
  simp only [Nat.add_zero, iterCoeffs_zero, map_neg, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add]
  rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hpow : Polynomial.X * (Polynomial.X : Polynomial ℝ) ^ (d + 1 + m) =
      Polynomial.X ^ (d + 1 + (m + 1)) := by
    rw [← pow_succ', show d + 1 + m + 1 = d + 1 + (m + 1) by omega]
  have hshift : (∑ r : Fin (d + 1),
      Polynomial.X * (Polynomial.C (iterCoeffs a m r) * Polynomial.X ^ r.1)) =
      (∑ j : Fin d, Polynomial.C (iterCoeffs a m j.castSucc) * Polynomial.X ^ (j.succ).1) +
        Polynomial.C (iterCoeffs a m (Fin.last d)) * Polynomial.X ^ (d + 1) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    · rw [Fin.val_last, pow_succ]
      ring
  have hnext : (∑ r : Fin (d + 1), Polynomial.C (iterCoeffs a (m + 1) r) * Polynomial.X ^ r.1) =
      (∑ j : Fin d, Polynomial.C (iterCoeffs a m j.castSucc) * Polynomial.X ^ (j.succ).1) -
        ∑ r : Fin (d + 1),
          Polynomial.C (iterCoeffs a m (Fin.last d)) *
            (Polynomial.C (a r) * Polynomial.X ^ r.1) := by
    rw [Fin.sum_univ_succ (f := fun r : Fin (d + 1) ↦
        Polynomial.C (iterCoeffs a (m + 1) r) * Polynomial.X ^ r.1),
      Fin.sum_univ_succ (f := fun r : Fin (d + 1) ↦
        Polynomial.C (iterCoeffs a m (Fin.last d)) * (Polynomial.C (a r) * Polynomial.X ^ r.1))]
    simp only [iterCoeffs_succ_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_sub,
      pow_zero, mul_one, map_neg, map_sub, map_mul]
    have hsucc : (∑ i : Fin d,
        (Polynomial.C (if h : 0 < (i.succ).1 then
            iterCoeffs a m ⟨(i.succ).1 - 1, by omega⟩ else 0) -
          Polynomial.C (a i.succ) * Polynomial.C (iterCoeffs a m (Fin.last d))) *
            Polynomial.X ^ (i.succ).1) =
        (∑ i : Fin d, Polynomial.C (iterCoeffs a m i.castSucc) * Polynomial.X ^ (i.succ).1) -
          ∑ i : Fin d,
            Polynomial.C (iterCoeffs a m (Fin.last d)) *
              (Polynomial.C (a i.succ) * Polynomial.X ^ (i.succ).1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : 0 < (i.succ).1 := Fin.succ_pos i
      have hk : (⟨(i.succ : Fin (d + 1)).1 - 1, by omega⟩ : Fin (d + 1)) = i.castSucc := by
        ext
        simp
      simp only [hi, ↓reduceDIte, hk]
      ring
    rw [hsucc]
    ring
  rw [hpow, hshift, hnext]
  ring

/-- The base polynomial `TauCeti.Polynomial.monicOfCoeff a` divides `iterPoly a m` at every
iteration depth `m`. -/
theorem monicOfCoeff_dvd_iterPoly {n : ℕ} (a : Fin n → ℝ) (m : ℕ) :
    TauCeti.Polynomial.monicOfCoeff a ∣ iterPoly a m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp1 : TauCeti.Polynomial.monicOfCoeff a = 1 := by
      simpa [iterPoly_def] using (iterPoly_zero a).symm
    rw [hp1]
    exact one_dvd _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction m with
    | zero =>
      rw [iterPoly_zero]
    | succ m ih =>
      rw [iterPoly_succ]
      exact dvd_add (dvd_mul_of_dvd_right ih Polynomial.X) (dvd_mul_left _ _)

/-- Every solution `x` of `linearDiffMap a` satisfies the `m`-step higher-order recurrence
`x (t + (n + m)) = ∑ r : Fin n, iterCoeffs a m r * x (t + r.1)` for all `m, t : ℕ`. -/
theorem apply_add_eq_sum_iterCoeffs_of_isDiffEqSolution {n : ℕ} {a : Fin n → ℝ} {x : ℕ → ℝ}
    (hx : IsDiffEqSolution (linearDiffMap a) x) (m t : ℕ) :
    x (t + (n + m)) = ∑ r : Fin n, iterCoeffs a m r * x (t + r.1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 := isDiffEqSolution_iff.mp hx (t + m)
    simpa [linearDiffMap_apply] using hx0
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction m generalizing t with
    | zero =>
      have hxt := isDiffEqSolution_iff.mp hx t
      rw [linearDiffMap_apply] at hxt
      simp only [Fin.rev_rev, neg_mul] at hxt
      simpa [Nat.add_zero, iterCoeffs_zero] using hxt
    | succ m ih =>
      have hidx : t + (d + 1 + (m + 1)) = (t + 1) + (d + 1 + m) := by omega
      rw [hidx, ih (t + 1), Fin.sum_univ_castSucc]
      have hbase : x (t + 1 + (Fin.last d).1) = ∑ r : Fin (d + 1), -a r * x (t + r.1) := by
        have hlast : t + 1 + (Fin.last d).1 = t + (d + 1) := by
          simp [Fin.val_last]
          omega
        rw [hlast]
        have hxt := isDiffEqSolution_iff.mp hx t
        rw [linearDiffMap_apply] at hxt
        simpa [Fin.rev_rev] using hxt
      rw [hbase, Finset.mul_sum,
        Fin.sum_univ_succ (f := fun r : Fin (d + 1) ↦ iterCoeffs a (m + 1) r * x (t + r.1)),
        Fin.sum_univ_succ (f := fun r : Fin (d + 1) ↦
          iterCoeffs a m (Fin.last d) * (-a r * x (t + r.1)))]
      simp only [iterCoeffs_succ_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_sub]
      have hsum : (∑ i : Fin d,
          ((if h : 0 < (i.succ).1 then iterCoeffs a m ⟨(i.succ).1 - 1, by omega⟩ else 0) -
            a i.succ * iterCoeffs a m (Fin.last d)) * x (t + (i.succ).1)) =
          (∑ i : Fin d, iterCoeffs a m i.castSucc * x (t + 1 + i.castSucc.1)) +
            ∑ i : Fin d, iterCoeffs a m (Fin.last d) * (-a i.succ * x (t + (i.succ).1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : 0 < (i.succ).1 := Fin.succ_pos i
        have hk : (⟨(i.succ : Fin (d + 1)).1 - 1, by omega⟩ : Fin (d + 1)) = i.castSucc := by
          ext
          simp
        have ht_eq : t + (i.succ).1 = t + 1 + i.castSucc.1 := by
          simp [Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [hi, ↓reduceDIte, hk, ht_eq]
        ring
      rw [hsum]
      ring

/-- Multi-step $\ell_1$ stability criterion: if at some step `m : ℕ` the companion-iterated
coefficients satisfy $\sum_{r=0}^{n-1} |\mathrm{iterCoeffs}\,a\,m\,r| < 1$, then
`TauCeti.Polynomial.monicOfCoeff a` is Schur-stable. -/
theorem isSchurStablePoly_of_iterCoeffs_sum_lt_one {n : ℕ} {a : Fin n → ℝ} {m : ℕ}
    (hm : ∑ r : Fin n, |iterCoeffs a m r| < 1) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isSchurStablePoly_monicOfCoeff_of_sum_abs_lt_one (by simp)
  · let b : Fin (n + m) → ℝ := fun k ↦
      if hk : k.1 < n then -iterCoeffs a m ⟨k.1, hk⟩ else 0
    have hb_sum : ∑ k : Fin (n + m), |b k| < 1 := by
      let f : ℕ → ℝ := fun i ↦ if hi : i < n then |iterCoeffs a m ⟨i, hi⟩| else 0
      have h1 : ∑ k : Fin (n + m), |b k| = ∑ i ∈ Finset.range (n + m), f i := by
        rw [← Fin.sum_univ_eq_sum_range f (n + m)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [b, f]
        split_ifs <;> simp
      have h2 : ∑ i ∈ Finset.range (n + m), f i = ∑ i ∈ Finset.range n, f i := by
        rw [Finset.sum_range_add]
        have hzero : ∑ i ∈ Finset.range m, f (n + i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            dsimp [f]
            by_cases hi : n + i < n
            · omega
            · simp [hi]
        rw [hzero, add_zero]
      have h3 : ∑ i ∈ Finset.range n, f i = ∑ r : Fin n, |iterCoeffs a m r| := by
        rw [← Fin.sum_univ_eq_sum_range f n]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [f]
        simp [r.2]
      rw [h1, h2, h3]
      exact hm
    have hnm : 1 ≤ n + m := by omega
    have hattr_b : IsGlobalAttractor (linearDiffMap b) 0 :=
      isGlobalAttractor_linearDiffMap_of_sum_abs_lt_one hnm hb_sum
    refine (isGlobalAttractor_linearDiffMap_zero_iff hn a).mp ?_
    rw [isGlobalAttractor_iff]
    refine ⟨isScalarFixedPt_linearDiffMap_zero a, fun x hx ↦ ?_⟩
    refine (isGlobalAttractor_iff.mp hattr_b).2 x ?_
    rw [isDiffEqSolution_iff]
    intro t
    have hrec := apply_add_eq_sum_iterCoeffs_of_isDiffEqSolution hx m t
    rw [hrec, linearDiffMap_apply]
    let g : ℕ → ℝ := fun i ↦ if hi : i < n then iterCoeffs a m ⟨i, hi⟩ * x (t + i) else 0
    have hs1 : (∑ k : Fin (n + m), -b k * x (t + k.rev.rev.1)) =
        ∑ i ∈ Finset.range (n + m), g i := by
      rw [← Fin.sum_univ_eq_sum_range g (n + m)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.rev_rev]
      dsimp [b, g]
      split_ifs <;> simp
    have hs2 : ∑ i ∈ Finset.range (n + m), g i = ∑ i ∈ Finset.range n, g i := by
      rw [Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range m, g (n + i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          dsimp [g]
          by_cases hi : n + i < n
          · omega
          · simp [hi]
      rw [hzero, add_zero]
    have hs3 : ∑ i ∈ Finset.range n, g i = ∑ r : Fin n, iterCoeffs a m r * x (t + r.1) := by
      rw [← Fin.sum_univ_eq_sum_range g n]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [g]
      simp [r.2]
    exact (hs1.trans (hs2.trans hs3)).symm

/-! ### 4. First-Nonzero Single-Step Formula and Arbitrary-Variable Substitution -/

/-- Explicit single-step coefficients `b_j, ..., b_{j+n-1}` obtained by substituting `F` into the
first nonzero-coefficient slot `x_{k - j + 1}` (`j ≥ 1`, `j ≤ n`). Here `r : Fin n` indexes the
polynomial degree term `x^r` (equivalently `iterCoeffs a j r`), matching the companion-column
order `b_{j + n - 1 - r}` in the paper's delay expansion. -/
noncomputable def firstStepCoeffs {n : ℕ} (a : Fin n → ℝ) (j : ℕ) (_hj1 : 1 ≤ j)
    (_hjn : j ≤ n) (r : Fin n) : ℝ :=
  (if h : j ≤ r.1 then -a ⟨r.1 - j, by omega⟩ else 0) +
    a ⟨n - j, by omega⟩ * a r

theorem firstStepCoeffs_def {n : ℕ} (a : Fin n → ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (r : Fin n) :
    firstStepCoeffs a j hj1 hjn r =
      (if j ≤ r.1 then -a ⟨r.1 - j, by omega⟩ else 0) + a ⟨n - j, by omega⟩ * a r := by
  rfl

/-- Under `∀ k, n - j < k.1 → a k = 0`, `firstStepCoeffs a j hj1 hjn` equals `iterCoeffs a j`. -/
theorem firstStepCoeffs_eq_iterCoeffs {n : ℕ} (a : Fin n → ℝ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n) (hzero : ∀ k : Fin n, n - j < k.1 → a k = 0) (r : Fin n) :
    firstStepCoeffs a j hj1 hjn r = iterCoeffs a j r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hiter : ∀ m : ℕ, m < j → ∀ u : Fin (d + 1),
      iterCoeffs a m u = if h : m ≤ u.1 then -a ⟨u.1 - m, by omega⟩ else 0 := by
    intro m hm
    induction m with
    | zero =>
      intro u
      simp [iterCoeffs_zero]
    | succ m ih =>
      intro u
      rw [iterCoeffs_succ_apply]
      have hlast : iterCoeffs a m (Fin.last d) = 0 := by
        rw [ih (by omega) (Fin.last d)]
        split_ifs with h
        · have hk : d + 1 - j < (⟨(Fin.last d).1 - m, by omega⟩ : Fin (d + 1)).1 := by
            simp; omega
          rw [hzero _ hk, neg_zero]
        · rfl
      rw [hlast, mul_zero, sub_zero]
      by_cases hu0 : 0 < u.1
      · simp only [hu0, ↓reduceDIte, ih (by omega)]
        by_cases hm1 : m + 1 ≤ u.1
        · have hm_le : m ≤ (⟨u.1 - 1, by omega⟩ : Fin (d + 1)).1 := by dsimp; omega
          simp only [hm_le, ↓reduceDIte, hm1]
          congr 2; ext; dsimp; omega
        · have hnot : ¬ m ≤ (⟨u.1 - 1, by omega⟩ : Fin (d + 1)).1 := by dsimp; omega
          simp only [hnot, ↓reduceDIte, hm1]
      · have hnot : ¬ m + 1 ≤ u.1 := by omega
        simp [hu0, hnot]
  have hj_sub : j - 1 < j := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  conv_rhs => rw [← hj_eq, iterCoeffs_succ_apply (d := d) a (j - 1) r]
  have hlast : iterCoeffs a (j - 1) (Fin.last d) = -a ⟨d + 1 - j, by omega⟩ := by
    rw [hiter (j - 1) hj_sub (Fin.last d)]
    have hle : j - 1 ≤ (Fin.last d).1 := by simp; omega
    simp only [hle, ↓reduceDIte]
    congr 2; ext; simp; omega
  rw [hlast, firstStepCoeffs_def]
  by_cases hr0 : 0 < r.1
  · simp only [hr0, ↓reduceDIte, hiter (j - 1) hj_sub]
    by_cases hjr : j ≤ r.1
    · have hle : j - 1 ≤ (⟨r.1 - 1, by omega⟩ : Fin (d + 1)).1 := by dsimp; omega
      simp only [hjr, ↓reduceIte, hle, ↓reduceDIte]
      have hidx : (⟨r.1 - 1 - (j - 1), by omega⟩ : Fin (d + 1)) = ⟨r.1 - j, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx]
      ring
    · have hnot : ¬ j - 1 ≤ (⟨r.1 - 1, by omega⟩ : Fin (d + 1)).1 := by dsimp; omega
      simp only [hjr, ↓reduceIte, hnot, ↓reduceDIte]
      ring
  · have hnot : ¬ j ≤ r.1 := by omega
    simp only [hr0, ↓reduceDIte, hnot, ↓reduceIte]
    ring

/-- Single-step $\ell_1$ stability criterion for the first nonzero-coefficient expansion: if
all coefficients above `n - j` vanish and `∑ r : Fin n, |firstStepCoeffs a j hj1 hjn r| < 1`,
then `TauCeti.Polynomial.monicOfCoeff a` is Schur-stable. -/
theorem isSchurStablePoly_of_firstStepCoeffs_sum_lt_one {n : ℕ} {a : Fin n → ℝ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hzero : ∀ k : Fin n, n - j < k.1 → a k = 0)
    (hb : ∑ r : Fin n, |firstStepCoeffs a j hj1 hjn r| < 1) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  have hsum : ∑ r : Fin n, |iterCoeffs a j r| < 1 := by
    have heq : (∑ r : Fin n, |iterCoeffs a j r|) =
        ∑ r : Fin n, |firstStepCoeffs a j hj1 hjn r| :=
      Finset.sum_congr rfl fun r _ ↦ by rw [firstStepCoeffs_eq_iterCoeffs a hj1 hjn hzero r]
    rwa [heq]
  exact isSchurStablePoly_of_iterCoeffs_sum_lt_one hsum

/-- Arbitrary-variable substitution coefficients obtained by expanding variable `idx : Fin n` in
`linearDiffMap a` via `x_{t + n - idx.1 + idx.1} = x_{t + n} = F(...)`, yielding a linear
difference equation of order `n + (n - idx.1)`. -/
noncomputable def substAtVarCoeffs {n : ℕ} (a : Fin n → ℝ) (idx : Fin n) :
    Fin (n + (n - idx.1)) → ℝ := by
  classical
  exact fun r ↦
    (if h : n - idx.1 ≤ r.1 then
      (if r.1 - (n - idx.1) = idx.1 then 0 else -a ⟨r.1 - (n - idx.1), by omega⟩)
    else 0) +
    (if h : r.1 < n then -a idx * (-a ⟨r.1, h⟩) else 0)

theorem substAtVarCoeffs_def {n : ℕ} (a : Fin n → ℝ) (idx : Fin n)
    (r : Fin (n + (n - idx.1))) :
    substAtVarCoeffs a idx r =
      (by classical exact if h : n - idx.1 ≤ r.1 then
        (if r.1 - (n - idx.1) = idx.1 then 0 else -a ⟨r.1 - (n - idx.1), by omega⟩)
      else 0) +
      (by classical exact if h : r.1 < n then -a idx * (-a ⟨r.1, h⟩) else 0) := by
  classical
  rfl

/-- Every solution `x` of `linearDiffMap a` satisfies the substituted linear recurrence with
coefficients `substAtVarCoeffs a idx`. -/
theorem apply_add_eq_sum_substAtVarCoeffs {n : ℕ} {a : Fin n → ℝ} {x : ℕ → ℝ}
    (hx : IsDiffEqSolution (linearDiffMap a) x) (idx : Fin n) (t : ℕ) :
    x (t + (n + (n - idx.1))) =
      ∑ r : Fin (n + (n - idx.1)), substAtVarCoeffs a idx r * x (t + r.1) := by
  classical
  have h1 := isDiffEqSolution_iff.mp hx (t + (n - idx.1))
  have h2 := isDiffEqSolution_iff.mp hx t
  rw [linearDiffMap_apply] at h1 h2
  simp only [Fin.rev_rev] at h1 h2
  have hidx_eq : t + (n - idx.1) + idx.1 = t + n := by omega
  have hsum1 : x (t + (n + (n - idx.1))) =
      (-a idx * x (t + n)) +
        ∑ j : Fin n, (if j = idx then 0 else -a j * x (t + (n - idx.1) + j.1)) := by
    rw [show t + (n + (n - idx.1)) = t + (n - idx.1) + n by omega, h1, ← hidx_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun j _ ↦ rfl
  rw [hsum1, h2, Finset.mul_sum]
  let m : ℕ := n - idx.1
  let f₁ : ℕ → ℝ := fun k ↦
    if hk : m ≤ k ∧ k < n + m then
      (if k - m = idx.1 then 0 else -a ⟨k - m, by omega⟩ * x (t + k))
    else 0
  let f₂ : ℕ → ℝ := fun k ↦
    if hk : k < n then -a idx * (-a ⟨k, hk⟩ * x (t + k)) else 0
  have hf1_eq : (∑ j : Fin n, if j = idx then 0 else -a j * x (t + m + j.1)) =
      ∑ r : Fin (n + m),
        (if h : m ≤ r.1 then
          if r.1 - m = idx.1 then 0 else -a ⟨r.1 - m, by omega⟩ else 0) * x (t + r.1) := by
    have hshift : (∑ j : Fin n, if j = idx then 0 else -a j * x (t + m + j.1)) =
        ∑ k ∈ Finset.range n, f₁ (m + k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f₁ (m + k)) n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hk1 : m ≤ m + j.1 := by omega
      have hk2 : m + j.1 < n + m := by omega
      dsimp [f₁]
      simp only [hk1, hk2, and_self, ↓reduceDIte]
      have hsub : m + j.1 - m = j.1 := by omega
      have hidx_iff : m + j.1 - m = idx.1 ↔ j = idx := by rw [Fin.ext_iff, hsub]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 (hidx_iff.mpr h1))
      · exact False.elim (h1 (hidx_iff.mp h2))
      · have hj' : (⟨m + j.1 - m, by omega⟩ : Fin n) = j := by ext; exact hsub
        rw [hj', show t + m + j.1 = t + (m + j.1) by omega]
    have hpad : ∑ k ∈ Finset.range n, f₁ (m + k) = ∑ k ∈ Finset.range (n + m), f₁ k := by
      rw [add_comm n m, Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range m, f₁ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_lt : k < m := Finset.mem_range.mp hk
          dsimp [f₁]
          by_cases hlt : m ≤ k ∧ k < n + m
          · omega
          · simp [hlt]
      rw [hzero, zero_add]
    have hfin : ∑ k ∈ Finset.range (n + m), f₁ k =
        ∑ r : Fin (n + m),
          (if h : m ≤ r.1 then
            if r.1 - m = idx.1 then 0 else -a ⟨r.1 - m, by omega⟩ else 0) * x (t + r.1) := by
      rw [← Fin.sum_univ_eq_sum_range f₁ (n + m)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [f₁]
      by_cases hm : m ≤ r.1
      · simp only [hm, r.2, and_self, ↓reduceDIte]
        split_ifs <;> simp
      · simp [hm]
    exact hshift.trans (hpad.trans hfin)
  have hf2_eq : (∑ j : Fin n, -a idx * (-a j * x (t + j.1))) =
      ∑ r : Fin (n + m), (if h : r.1 < n then -a idx * (-a ⟨r.1, h⟩) else 0) * x (t + r.1) := by
    have h1 : (∑ j : Fin n, -a idx * (-a j * x (t + j.1))) = ∑ k ∈ Finset.range n, f₂ k := by
      rw [← Fin.sum_univ_eq_sum_range f₂ n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f₂]
      simp [j.2]
    have h2 : ∑ k ∈ Finset.range n, f₂ k = ∑ k ∈ Finset.range (n + m), f₂ k := by
      rw [Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range m, f₂ (n + k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by dsimp [f₂]; split_ifs with h <;> [omega; rfl]
      rw [hzero, add_zero]
    have h3 : ∑ k ∈ Finset.range (n + m), f₂ k =
        ∑ r : Fin (n + m), (if h : r.1 < n then -a idx * (-a ⟨r.1, h⟩) else 0) * x (t + r.1) := by
      rw [← Fin.sum_univ_eq_sum_range f₂ (n + m)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [f₂]
      split_ifs with hr <;> [ring; simp]
    exact h1.trans (h2.trans h3)
  rw [hf1_eq, hf2_eq, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [substAtVarCoeffs_def]
  simp only [m]
  ring

/-- Arbitrary-variable substitution $\ell_1$ stability criterion: if substituting `linearDiffMap a`
into any single variable `idx : Fin n` produces coefficient sum
`∑ r, |substAtVarCoeffs a idx r| < 1`, then `TauCeti.Polynomial.monicOfCoeff a` is Schur-stable.
-/
theorem isSchurStablePoly_of_substAtVarCoeffs_sum_lt_one {n : ℕ} {a : Fin n → ℝ} (idx : Fin n)
    (h : ∑ r : Fin (n + (n - idx.1)), |substAtVarCoeffs a idx r| < 1) :
    IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ idx))
  let b : Fin (n + (n - idx.1)) → ℝ := fun r ↦ -substAtVarCoeffs a idx r
  have hb_sum : ∑ r : Fin (n + (n - idx.1)), |b r| < 1 := by
    simpa [b] using h
  have hattr_b : IsGlobalAttractor (linearDiffMap b) 0 :=
    isGlobalAttractor_linearDiffMap_of_sum_abs_lt_one (by omega) hb_sum
  refine (isGlobalAttractor_linearDiffMap_zero_iff hn a).mp ?_
  rw [isGlobalAttractor_iff]
  refine ⟨isScalarFixedPt_linearDiffMap_zero a, fun x hx ↦ ?_⟩
  refine (isGlobalAttractor_iff.mp hattr_b).2 x ?_
  rw [isDiffEqSolution_iff]
  intro t
  have hrec := apply_add_eq_sum_substAtVarCoeffs hx idx t
  rw [hrec, linearDiffMap_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [b]

end Papers.arxiv_2503_11252
