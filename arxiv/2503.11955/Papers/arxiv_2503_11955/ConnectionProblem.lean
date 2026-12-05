module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.Defs
public import PaperLib.Analysis.QCalculus.WatsonConnection
public import PaperLib.Analysis.QCalculus.QThetaSeries

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Connection Formula and Functional Equations for ${}_N\tilde{\phi}_M$

Formalization of the Appendix results from G. Shibukawa and S. Tsuchimi, *"A generalization of
Zwegers' multivariable $\mu$-function"* (`arXiv:2503.11955`):

1. **Lemma 7 (`lem: qK CP`)**: The $q$-Borel continuation `watsonAnalyticK` of the divergent
   series solution $\tilde{f}_k$ via Watson's confluent connection formula, its $(N-M)$-th order
   $q$-Laplace transform identity (eq. (A.1)), and the $k = 0$, $b_0 = 1$ specialization to
   `tildePhi` (eq. (A.2)).
2. **Proposition 3 (`prop: appendix 1`)**: Permutation symmetries in `x`, `a`, and `b`, the
   higher-order $q$-difference equation `qDiffTildePhiOp` annihilating `tildePhi`, and the
   Riemann-type theta translation identity for `tildePhi` (eq. (A.3)).

All results are proved under standard Lean axioms.

## Main declarations

* `tildeFKCoeff`, `watsonAnalyticK`.
* `qBorelOrder_tildeFK_eq_watsonAnalyticK`, `qLaplaceOrder_watsonAnalyticK_eq`,
  `qLaplaceOrder_watsonAnalytic_zero_eq_tildePhi`.
* `tildePhi_perm_x`, `tildePhi_perm_a`, `tildePhi_perm_b`.
* `qShiftOp`, `qDiffFactorProd`, `qDiffTildePhiOp`, `tildePhi_qDiff`, `tildePhi_sub_shift`.

## Source correspondence

* Section 2, Lemma 1 (`main.tex:746-770`, `lem: qK FS`):
  `tildeFKCoeff`.
* Appendix, Lemma 7 (`main.tex:1935-2001`, `lem: qK CP`):
  `watsonAnalyticK`, `qBorelOrder_tildeFK_eq_watsonAnalyticK`,
  `qLaplaceOrder_watsonAnalyticK_eq`, `qLaplaceOrder_watsonAnalytic_zero_eq_tildePhi`.
* Appendix, Proposition 3 (`main.tex:2028-2053`,
  `prop: appendix 1`): `tildePhi_perm_x`, `tildePhi_perm_a`, `tildePhi_perm_b`, `tildePhi_qDiff`,
  `tildePhi_sub_shift`.
-/

namespace Papers.arxiv_2503_11955

open Complex

public section

/-! ### Divergent series $\tilde{f}_k$ and Watson continuation -/

/-- Coefficients of the formal series solution $\tilde{f}_k(x)$ (`main.tex:756`). -/
noncomputable def tildeFKCoeff (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) (n : ℕ) : ℂ :=
  QCalculus.basicHypergeomTerm (fun r : Fin (N + 1) ↦ a r / b k)
    (fun s : Fin M ↦ b (k.succAbove s) * q / b k) q ((-b k / q) ^ (N - M)) n

lemma tildeFKCoeff_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) (q : ℂ)
    (k : Fin (M + 1)) (n : ℕ) :
    tildeFKCoeff N M a b q k n =
      QCalculus.basicHypergeomTerm (fun r : Fin (N + 1) ↦ a r / b k)
        (fun s : Fin M ↦ b (k.succAbove s) * q / b k) q ((-b k / q) ^ (N - M)) n := by
  rw [tildeFKCoeff]

/-- Meromorphic analytic continuation of $\mathcal{B}_q^{N-M}(\tilde{f}_k)(x)$ via Watson's
confluent connection formula (`main.tex:1977-1983`). -/
noncomputable def watsonAnalyticK (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) (x : ℂ) : ℂ :=
  let A : Fin (N + 1) → ℂ := fun r ↦ a r / b k
  let B : Fin M → ℂ := fun s ↦ b (k.succAbove s) * q / b k
  let x' : ℂ := (b k / q) ^ (N - M) * x
  ∑ j : Fin (N + 1),
    (((∏ i : Fin N, TauCeti.qPochhammerInf (A (j.succAbove i)) q) *
        TauCeti.qPochhammerInf (A j * x') q * TauCeti.qPochhammerInf (q / (A j * x')) q *
        ∏ s : Fin M, TauCeti.qPochhammerInf (B s / A j) q) /
      (TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q *
        (∏ s : Fin M, TauCeti.qPochhammerInf (B s) q) *
        ∏ i : Fin N, TauCeti.qPochhammerInf (A (j.succAbove i) / A j) q)) *
      QCalculus.basicHypergeom (Fin.cons (A j) (fun s : Fin M ↦ A j * q / B s))
        (fun i : Fin N ↦ A j * q / A (j.succAbove i)) q
        ((A j * q) ^ (N - M) * q * (∏ s : Fin M, B s) / (x' * ∏ r : Fin (N + 1), A r))

lemma watsonAnalyticK_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) (x : ℂ) :
    watsonAnalyticK N M a b q k x =
      let A : Fin (N + 1) → ℂ := fun r ↦ a r / b k
      let B : Fin M → ℂ := fun s ↦ b (k.succAbove s) * q / b k
      let x' : ℂ := (b k / q) ^ (N - M) * x
      ∑ j : Fin (N + 1),
        (((∏ i : Fin N, TauCeti.qPochhammerInf (A (j.succAbove i)) q) *
            TauCeti.qPochhammerInf (A j * x') q * TauCeti.qPochhammerInf (q / (A j * x')) q *
            ∏ s : Fin M, TauCeti.qPochhammerInf (B s / A j) q) /
          (TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q *
            (∏ s : Fin M, TauCeti.qPochhammerInf (B s) q) *
            ∏ i : Fin N, TauCeti.qPochhammerInf (A (j.succAbove i) / A j) q)) *
          QCalculus.basicHypergeom (Fin.cons (A j) (fun s : Fin M ↦ A j * q / B s))
            (fun i : Fin N ↦ A j * q / A (j.succAbove i)) q
            ((A j * q) ^ (N - M) * q * (∏ s : Fin M, B s) / (x' * ∏ r : Fin (N + 1), A r)) := by
  rw [watsonAnalyticK]

private lemma prod_fin_ite_lt_qPochhammer_right {N M : ℕ} (hMN : M ≤ N) (B : Fin M → ℂ)
    (q : ℂ) (n : ℕ) :
    (∏ s : Fin N, TauCeti.qPochhammer (if h : (s : ℕ) < M then B ⟨s, h⟩ else 0) q n) =
      ∏ s : Fin M, TauCeti.qPochhammer (B s) q n := by
  let f : Fin N → ℂ := fun s ↦
    TauCeti.qPochhammer (if h : (s : ℕ) < M then B ⟨s, h⟩ else 0) q n
  change ∏ s : Fin N, f s = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin N ↦ (s : ℕ) < M) f,
    Finset.prod_eq_one (s := Finset.univ.filter (fun s : Fin N ↦ ¬(s : ℕ) < M))
      fun s hs ↦ by simp [f, (Finset.mem_filter.mp hs).2], mul_one]
  exact Finset.prod_bij (fun s hs ↦ (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin M))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    (fun s hs ↦ by simp only [f, (Finset.mem_filter.mp hs).2, ↓reduceDIte])

private lemma qBorelOrder_tildeFK_eq_basicHypergeom {N M : ℕ} (hMN : M ≤ N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (hq0 : q ≠ 0) (k : Fin (M + 1))
    (x : ℂ) :
    qBorelOrder (N - M) q (tildeFKCoeff N M a b q k) x =
      QCalculus.basicHypergeom (fun r : Fin (N + 1) ↦ a r / b k)
        (fun s : Fin N ↦ if h : (s : ℕ) < M then b (k.succAbove ⟨s, h⟩) * q / b k else 0)
        q ((b k / q) ^ (N - M) * x) := by
  rw [qBorelOrder_def, QCalculus.basicHypergeom_def]; refine tsum_congr fun n ↦ ?_
  rw [tildeFKCoeff_def, QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    prod_fin_ite_lt_qPochhammer_right hMN (fun s : Fin M ↦ b (k.succAbove s) * q / b k) q n,
    show ((1 : ℤ) + (M : ℤ) - ((N + 1 : ℕ) : ℤ)) = -((N - M : ℕ) : ℤ) by omega,
    show ((1 : ℤ) + (N : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 by omega, zpow_zero, mul_one, zpow_neg,
    zpow_natCast]
  have hfac : (((-1 : ℂ) ^ n * q ^ (n.choose 2)) ^ (N - M))⁻¹ *
      ((-b k / q) ^ (N - M)) ^ n * q ^ ((N - M) * (n * (n - 1) / 2)) * x ^ n =
      ((b k / q) ^ (N - M) * x) ^ n := by
    rw [Nat.choose_two_right, mul_pow, ← pow_mul q _ (N - M), mul_comm (n * (n - 1) / 2) (N - M),
      show -b k / q = (-1 : ℂ) * (b k / q) by ring, mul_pow (-1 : ℂ) (b k / q) (N - M), mul_pow,
      ← pow_mul (-1 : ℂ) n, ← pow_mul (-1 : ℂ) (N - M), mul_comm (N - M) n, mul_pow]
    have hpow_m1 : ((-1 : ℂ) ^ (n * (N - M))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp [pow_ne_zero (n * (N - M)) (by norm_num : (-1 : ℂ) ≠ 0),
      pow_ne_zero ((N - M) * (n * (n - 1) / 2)) hq0]
  calc _ = ((∏ i : Fin (N + 1), TauCeti.qPochhammer (a i / b k) q n) / (TauCeti.qPochhammer q q n *
          ∏ j : Fin M, TauCeti.qPochhammer (b (k.succAbove j) * q / b k) q n)) *
        ((((-1 : ℂ) ^ n * q ^ (n.choose 2)) ^ (N - M))⁻¹ * ((-b k / q) ^ (N - M)) ^ n *
          q ^ ((N - M) * (n * (n - 1) / 2)) * x ^ n) := by ring
    _ = _ := by rw [hfac]

/-- Lemma 7 (`lem: qK CP`, Borel continuation step, `main.tex:1977-1983`): for $M < N$ and
$\|(b_k / q)^{N - M} x\| < 1$, the $(N - M)$-th order $q$-Borel transform of $\tilde{f}_k$ agrees
with `watsonAnalyticK`. -/
theorem qBorelOrder_tildeFK_eq_watsonAnalyticK {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1)) {x : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx1 : ‖(b k / q) ^ (N - M) * x‖ < 1)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ s, b s ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℤ, a r ≠ a j * q ^ m)
    (ha_one : ∀ r, ∀ m : ℤ, a r ≠ b k * q ^ m)
    (hb_inf : ∀ s : Fin (M + 1), s ≠ k → TauCeti.qPochhammerInf (b s * q / b k) q ≠ 0)
    (hθ : QCalculus.qThetaSeries q (-b k ^ (N - M) * x) ≠ 0) :
    qBorelOrder (N - M) q (tildeFKCoeff N M a b q k) x = watsonAnalyticK N M a b q k x := by
  rw [qBorelOrder_tildeFK_eq_basicHypergeom hNM.le a b hq0 k x, watsonAnalyticK_def]
  have hbk : b k ≠ 0 := hb0 k
  have hx'0 : (b k / q) ^ (N - M) * x ≠ 0 := mul_ne_zero (pow_ne_zero _ (div_ne_zero hbk hq0)) hx0
  have hx_pole : ∀ m : ℤ, (b k / q) ^ (N - M) * x ≠ q ^ m := fun m hm ↦ by
    apply hθ
    rw [QCalculus.qThetaSeries_eq_zero_iff hq hq0
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) hx0)]
    refine ⟨m + ((N - M : ℕ) : ℤ), ?_⟩
    rw [zpow_add₀ hq0, zpow_natCast]
    have hm' : b k ^ (N - M) * x = q ^ m * q ^ (N - M) := by
      rw [div_pow] at hm; field_simp [pow_ne_zero (N - M) hq0] at hm; linear_combination hm
    linear_combination -hm'
  refine QCalculus.watson_connection_formula_confluent hNM.le (fun r ↦ a r / b k)
    (fun s : Fin M ↦ b (k.succAbove s) * q / b k) hq hq0 hx'0 hx1 (fun hEq ↦ by omega)
    (fun r ↦ div_ne_zero (ha0 r) hbk) (fun s ↦ div_ne_zero (mul_ne_zero (hb0 _) hq0) hbk)
    (fun r j hrj m hm ↦ ha_sep r j hrj m (by field_simp [hbk] at hm ⊢; exact hm))
    (fun r m hm ↦ ha_one r m (by field_simp [hbk] at hm ⊢; exact hm))
    (fun s ↦ hb_inf (k.succAbove s) (Fin.succAbove_ne k s)) hx_pole

private lemma watsonAnalyticK_eq_theta_form {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1)) {x : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ s, b s ≠ 0)
    (hθ : QCalculus.qThetaSeries q (-b k ^ (N - M) * x) ≠ 0) :
    watsonAnalyticK N M a b q k x =
      ∑ j : Fin (N + 1),
        (((∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / a j) q) *
            ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / b k) q) /
          ((∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / b k) q) *
            ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)) *
        (a j / b k) ^ (N - M) *
        (QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * x) /
          QCalculus.qThetaSeries q (-b k ^ (N - M) * x)) *
        QCalculus.basicHypergeom (fun s : Fin (M + 1) ↦ a j / b s)
          (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
          ((a j * q / b k) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
            ((∏ r : Fin (N + 1), a r) * x)) := by
  have hbk : b k ≠ 0 := hb0 k
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let x' : ℂ := (b k / q) ^ (N - M) * x
  have hx'0 : x' ≠ 0 := mul_ne_zero (pow_ne_zero _ (div_ne_zero hbk hq0)) hx0
  have hx'_eq : -x' = (-b k ^ (N - M) * x) * q ^ (-((N - M : ℕ) : ℤ)) := by
    dsimp only [x']; rw [div_pow, zpow_neg, zpow_natCast]; field_simp [pow_ne_zero (N - M) hq0]
  have hθ_x' : QCalculus.qThetaSeries q (-x') ≠ 0 := by
    rw [hx'_eq, QCalculus.qThetaSeries_mul_zpow hq hq0
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) hx0)]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) hx0)) (zpow_ne_zero _ hq0)) hθ
  have hθ_prod_x' : QCalculus.qThetaSeries q (-x') =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf x' q *
        TauCeti.qPochhammerInf (q / x') q := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      QCalculus.qThetaSeries_eq_tripleProduct hq (neg_ne_zero.mpr hx'0)
  have hden_x' : TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q ≠ 0 := by
    intro h0; apply hθ_x'; rw [hθ_prod_x', mul_assoc, h0, mul_zero]
  rw [watsonAnalyticK_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have haj : a j ≠ 0 := ha0 j
  have hpow_bk : b k ^ (N - M) = b k ^ (N - M - 1) * b k := by
    conv_lhs => rw [show N - M = (N - M - 1) + 1 by omega, pow_succ]
  have hθ_ratio :
      (TauCeti.qPochhammerInf ((a j / b k) * x') q *
          TauCeti.qPochhammerInf (q / ((a j / b k) * x')) q) /
        (TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q) =
      (a j / b k) ^ (N - M) *
        (QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * x) /
          QCalculus.qThetaSeries q (-b k ^ (N - M) * x)) := by
    have hθ_prod_Ajx' : QCalculus.qThetaSeries q (-((a j / b k) * x')) =
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf ((a j / b k) * x') q *
          TauCeti.qPochhammerInf (q / ((a j / b k) * x')) q := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        QCalculus.qThetaSeries_eq_tripleProduct hq
          (neg_ne_zero.mpr (mul_ne_zero (div_ne_zero haj hbk) hx'0))
    have hAjx'_eq : -((a j / b k) * x') =
        (-a j * b k ^ (N - M - 1) * x) * q ^ (-((N - M : ℕ) : ℤ)) := by
      dsimp only [x']; rw [div_pow, zpow_neg, zpow_natCast, hpow_bk]
      field_simp [hbk, pow_ne_zero (N - M) hq0]
    have h1 : (TauCeti.qPochhammerInf ((a j / b k) * x') q *
          TauCeti.qPochhammerInf (q / ((a j / b k) * x')) q) /
        (TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q) =
        QCalculus.qThetaSeries q (-((a j / b k) * x')) / QCalculus.qThetaSeries q (-x') := by
      rw [hθ_prod_Ajx', hθ_prod_x']; field_simp [hqinf, hden_x']
    rw [h1, hAjx'_eq, hx'_eq,
      QCalculus.qThetaSeries_mul_zpow hq hq0
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr haj) (pow_ne_zero _ hbk)) hx0),
      QCalculus.qThetaSeries_mul_zpow hq hq0
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) hx0), neg_neg]
    simp_rw [zpow_natCast]
    have hnum_ne : (-b k ^ (N - M) * x) ^ (N - M) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) hx0)
    have hq_exp_ne : q ^ (-(-((N - M : ℕ) : ℤ) * (-((N - M : ℕ) : ℤ) - 1) / 2)) ≠ 0 :=
      zpow_ne_zero _ hq0
    have hpow_rat : (-a j * b k ^ (N - M - 1) * x) ^ (N - M) /
        (-b k ^ (N - M) * x) ^ (N - M) = (a j / b k) ^ (N - M) := by
      rw [← div_pow, hpow_bk]; congr 1; field_simp [hbk, hx0]
    rw [show ((-a j * b k ^ (N - M - 1) * x) ^ (N - M) *
          q ^ (-(-((N - M : ℕ) : ℤ) * (-((N - M : ℕ) : ℤ) - 1) / 2)) *
          QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * x)) /
        ((-b k ^ (N - M) * x) ^ (N - M) *
          q ^ (-(-((N - M : ℕ) : ℤ) * (-((N - M : ℕ) : ℤ) - 1) / 2)) *
          QCalculus.qThetaSeries q (-b k ^ (N - M) * x)) =
        ((-a j * b k ^ (N - M - 1) * x) ^ (N - M) / (-b k ^ (N - M) * x) ^ (N - M)) *
          (QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * x) /
            QCalculus.qThetaSeries q (-b k ^ (N - M) * x)) by
      field_simp [hq_exp_ne, hnum_ne, hθ], hpow_rat]
  have hbh_eq : QCalculus.basicHypergeom
      (Fin.cons (a j / b k) (fun s : Fin M ↦ (a j / b k) * q / (b (k.succAbove s) * q / b k)))
      (fun i : Fin N ↦ (a j / b k) * q / (a (j.succAbove i) / b k)) q
      (((a j / b k) * q) ^ (N - M) * q * (∏ s : Fin M, b (k.succAbove s) * q / b k) /
        (x' * ∏ r : Fin (N + 1), a r / b k)) =
      QCalculus.basicHypergeom (fun s : Fin (M + 1) ↦ a j / b s)
        (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
        ((a j * q / b k) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
          ((∏ r : Fin (N + 1), a r) * x)) := by
    have hupper : ∀ m : ℕ,
        (∏ s : Fin (M + 1), TauCeti.qPochhammer (Fin.cons (a j / b k)
          (fun s : Fin M ↦ (a j / b k) * q / (b (k.succAbove s) * q / b k)) s) q m) =
          ∏ s : Fin (M + 1), TauCeti.qPochhammer (a j / b s) q m := fun m ↦ by
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [show ∀ s : Fin M, (a j / b k) * q / (b (k.succAbove s) * q / b k) =
        a j / b (k.succAbove s) from fun s ↦ by field_simp [hbk, hq0, hb0 _]]
      rw [← Fin.prod_univ_succAbove (fun s : Fin (M + 1) ↦ TauCeti.qPochhammer (a j / b s) q m)
        k]
    have harg : ((a j / b k) * q) ^ (N - M) * q * (∏ s : Fin M, b (k.succAbove s) * q / b k) /
          (x' * ∏ r : Fin (N + 1), a r / b k) =
        (a j * q / b k) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
          ((∏ r : Fin (N + 1), a r) * x) := by
      have hprod_b : (∏ s : Fin M, b (k.succAbove s) * q / b k) =
          (∏ s : Fin M, b (k.succAbove s)) * (q / b k) ^ M := by
        simp_rw [mul_div_assoc]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hprod_a : (∏ r : Fin (N + 1), a r / b k) = (∏ r : Fin (N + 1), a r) / b k ^ (N + 1) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      have ha_prod_ne : (∏ r : Fin (N + 1), a r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
      have hq_exp : q ^ (N + 1) = q ^ (N - M) * q ^ M * q := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hbk_exp : b k ^ (N + 1) = b k ^ (N - M) * b k ^ M * b k := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      dsimp only [x']
      rw [hprod_b, hprod_a, Fin.prod_univ_succAbove b k, hq_exp, hbk_exp]
      simp only [div_pow, mul_pow]; field_simp [hbk, hq0, hx0, ha_prod_ne]
    rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def]
    refine tsum_congr fun m ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, hupper m, harg]
    simp_rw [show ∀ i : Fin N, (a j / b k) * q / (a (j.succAbove i) / b k) =
      a j * q / a (j.succAbove i) from fun i ↦ by field_simp [hbk, ha0 _]]
  dsimp only
  simp_rw [show ∀ s : Fin M, (b (k.succAbove s) * q / b k) / (a j / b k) =
      b (k.succAbove s) * q / a j from fun s ↦ by field_simp [hbk, haj],
    show ∀ i : Fin N, (a (j.succAbove i) / b k) / (a j / b k) =
      a (j.succAbove i) / a j from fun i ↦ by field_simp [hbk, haj]]
  rw [hbh_eq]
  change ((_ * TauCeti.qPochhammerInf ((a j / b k) * x') q *
      TauCeti.qPochhammerInf (q / ((a j / b k) * x')) q * _) /
    (TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q * _ * _)) * _ = _
  set Qn := TauCeti.qPochhammerInf ((a j / b k) * x') q *
    TauCeti.qPochhammerInf (q / ((a j / b k) * x')) q
  set Qd := TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q
  set Pn := (∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / b k) q) *
    ∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / a j) q
  set Pd := (∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / b k) q) *
    ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q
  rw [show (((∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / b k) q) *
        TauCeti.qPochhammerInf ((a j / b k) * x') q *
        TauCeti.qPochhammerInf (q / ((a j / b k) * x')) q *
        ∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / a j) q) /
      (TauCeti.qPochhammerInf x' q * TauCeti.qPochhammerInf (q / x') q *
        (∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / b k) q) *
        ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q)) =
      (Pn / Pd) * (Qn / Qd) by dsimp only [Pn, Pd, Qn, Qd]; ring, hθ_ratio]
  dsimp only [Pn, Pd]; ring

private lemma prod_div_succ_eq :
    ∀ {K : ℕ} (lam : Fin (K + 1) → ℂ), (∀ l, lam l ≠ 0) →
      (∏ l : Fin K, lam l.castSucc / lam l.succ) = lam 0 / lam (Fin.last K)
  | 0, lam, hlam => by simp [Fin.last, div_self (hlam 0)]
  | K + 1, lam, hlam => by
    rw [Fin.prod_univ_succ]
    have ih := prod_div_succ_eq (fun i : Fin (K + 1) ↦ lam i.succ) (fun i ↦ hlam i.succ)
    change (lam 0 / lam (1 : Fin (K + 2))) *
      (∏ l : Fin K, lam l.succ.castSucc / lam l.succ.succ) = lam 0 / lam (Fin.last (K + 1))
    have hcast : (fun l : Fin K ↦ lam l.succ.castSucc / lam l.succ.succ) =
        fun l : Fin K ↦ lam l.castSucc.succ / lam l.succ.succ := rfl
    rw [hcast, ih]
    have h1 : (0 : Fin (K + 1)).succ = (1 : Fin (K + 2)) := rfl
    have hlast : (Fin.last K).succ = Fin.last (K + 1) := rfl
    rw [h1, hlast]
    field_simp [hlam 1]

private lemma summable_norm_fin_pi_prod :
    ∀ {K : ℕ} (v : Fin K → ℤ → ℂ), (∀ l, Summable fun z : ℤ ↦ ‖v l z‖) →
      Summable fun k : Fin K → ℤ ↦ ‖∏ l : Fin K, v l (k l)‖
  | 0, v, _ => (hasSum_fintype fun k : Fin 0 → ℤ ↦ ‖∏ l : Fin 0, v l (k l)‖).summable
  | K + 1, v, hv => by
    have ih := summable_norm_fin_pi_prod (fun l : Fin K ↦ v l.succ) (fun l ↦ hv l.succ)
    have hprod : Summable fun p : ℤ × (Fin K → ℤ) ↦
        ‖v 0 p.1 * ∏ l : Fin K, v l.succ (p.2 l)‖ :=
      (hv 0).mul_norm ih
    let e : ℤ × (Fin K → ℤ) ≃ (Fin (K + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun p ↦ Prod.ext (by simp) (by ext i; simp)
        right_inv := fun k ↦ Fin.cons_self_tail k }
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    change ‖v 0 p.1 * ∏ l : Fin K, v l.succ (p.2 l)‖ =
      ‖∏ l : Fin (K + 1), v l (e p l)‖
    rw [Fin.prod_univ_succ]
    rfl

private lemma tsum_fin_pi_prod :
    ∀ {K : ℕ} (v : Fin K → ℤ → ℂ), (∀ l, Summable fun z : ℤ ↦ ‖v l z‖) →
      (∑' k : Fin K → ℤ, ∏ l : Fin K, v l (k l)) = ∏ l : Fin K, ∑' z : ℤ, v l z
  | 0, v, _ => by
    rw [Fin.prod_univ_zero, tsum_eq_single (0 : Fin 0 → ℤ)]
    · simp
    · intro k hk; exact False.elim (hk (Subsingleton.elim k 0))
  | K + 1, v, hv => by
    have ih := tsum_fin_pi_prod (fun l : Fin K ↦ v l.succ) (fun l ↦ hv l.succ)
    have hnorm := summable_norm_fin_pi_prod (fun l : Fin K ↦ v l.succ) (fun l ↦ hv l.succ)
    have hmul := tsum_mul_tsum_of_summable_norm (hv 0) hnorm
    let e : ℤ × (Fin K → ℤ) ≃ (Fin (K + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun p ↦ Prod.ext (by simp) (by ext i; simp)
        right_inv := fun k ↦ Fin.cons_self_tail k }
    rw [Fin.prod_univ_succ, ← ih, hmul, ← e.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    change (∏ l : Fin (K + 1), v l (e p l)) = v 0 p.1 * ∏ l : Fin K, v l.succ (p.2 l)
    rw [Fin.prod_univ_succ]
    rfl

private lemma qTheta_div_mul_zpow {q a b x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (K : ℕ) (hK : 1 ≤ K) (n : ℤ) :
    QCalculus.qThetaSeries q (-a * b ^ (K - 1) * (x * q ^ n)) /
        QCalculus.qThetaSeries q (-b ^ K * (x * q ^ n)) =
      (b / a) ^ n *
        (QCalculus.qThetaSeries q (-a * b ^ (K - 1) * x) /
          QCalculus.qThetaSeries q (-b ^ K * x)) := by
  have h1 : -a * b ^ (K - 1) * (x * q ^ n) = (-a * b ^ (K - 1) * x) * q ^ n := by ring
  have h2 : -b ^ K * (x * q ^ n) = (-b ^ K * x) * q ^ n := by ring
  have hne1 : -a * b ^ (K - 1) * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero _ hb)) hx
  have hne2 : -b ^ K * x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) hx
  rw [h1, h2, QCalculus.qThetaSeries_mul_zpow hq hq0 hne1 n,
    QCalculus.qThetaSeries_mul_zpow hq hq0 hne2 n]
  have hpow_bk : b ^ K = b ^ (K - 1) * b := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
  have hpow_eq : (-a * b ^ (K - 1) * x) ^ (-n) / (-b ^ K * x) ^ (-n) = (b / a) ^ n := by
    rw [← div_zpow, zpow_neg, ← inv_zpow, hpow_bk]
    congr 1
    field_simp [ha, hb, hx]
  have hq_ne : q ^ (-(n * (n - 1) / 2)) ≠ 0 := zpow_ne_zero _ hq0
  by_cases hθ0 : QCalculus.qThetaSeries q (-b ^ K * x) = 0
  · simp only [hθ0, mul_zero, div_zero]
  · calc
      ((-a * b ^ (K - 1) * x) ^ (-n) * q ^ (-(n * (n - 1) / 2)) *
          QCalculus.qThetaSeries q (-a * b ^ (K - 1) * x)) /
        ((-b ^ K * x) ^ (-n) * q ^ (-(n * (n - 1) / 2)) *
          QCalculus.qThetaSeries q (-b ^ K * x)) =
          ((-a * b ^ (K - 1) * x) ^ (-n) / (-b ^ K * x) ^ (-n)) *
            (QCalculus.qThetaSeries q (-a * b ^ (K - 1) * x) /
              QCalculus.qThetaSeries q (-b ^ K * x)) := by
            field_simp [hq_ne, zpow_ne_zero _ hne2, hθ0]
      _ = _ := by rw [hpow_eq]

private lemma zpow_finset_sum_complex {ι : Type*} (s : Finset ι) (c : ℂ) (hc : c ≠ 0) (f : ι → ℤ) :
    c ^ (∑ i ∈ s, f i) = ∏ i ∈ s, c ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hc, ih]

private lemma int_qexp_shift (k : ℤ) (m : ℕ) :
    (k + m) * (k + m - 1) / 2 + (m.choose 2 : ℤ) + m - m * (k + m) = k * (k - 1) / 2 := by
  have hm_cho : (2 * m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rw [← Nat.choose_two_right] at h1
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at h1
      have h1' : ((2 * (m + 1).choose 2 : ℕ) : ℤ) = (((m + 1) * m : ℕ) : ℤ) := by
        exact_mod_cast h1
      push_cast at h1' ⊢; linarith
  have hd1 := Int.ediv_mul_cancel (Int.even_mul_pred_self (k + m)).two_dvd
  have hd2 := Int.ediv_mul_cancel (Int.even_mul_pred_self k).two_dvd
  have h2 : 2 * ((k + m) * (k + m - 1) / 2 + (m.choose 2 : ℤ) + m - m * (k + m)) =
      2 * (k * (k - 1) / 2) := by linear_combination hd1 + hm_cho - hd2
  omega

private noncomputable def watsonZ {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (lam : Fin (N - M + 1) → ℂ) : ℂ :=
  (-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
    ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))

private noncomputable def watsonFmn {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) (lam : Fin (N - M + 1) → ℂ) (j : Fin (N + 1))
    (p : ℕ × (Fin (N - M) → ℤ)) : ℂ :=
  (b k / a j) ^ intSum p.2 *
    (∏ l : Fin (N - M),
      (lam l.castSucc / lam l.succ) ^ (p.2 l) * q ^ (p.2 l * (p.2 l - 1) / 2) /
        QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) *
    QCalculus.basicHypergeomTerm (fun s : Fin (M + 1) ↦ a j / b s)
      (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
      ((a j * q / b k) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * (lam 0 * q ^ intSum p.2))) p.1

private noncomputable def watsonU {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (lam : Fin (N - M + 1) → ℂ) (j : Fin (N + 1)) (m : ℕ) : ℂ :=
  QCalculus.basicHypergeomTerm
    (fun s : Fin (N + 1) ↦ if h : (s : ℕ) < M + 1 then a j / b ⟨s, h⟩ else 0)
    (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q (watsonZ a b q lam) m

private noncomputable def watsonV {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ)
    (q : ℂ) (k : Fin (M + 1)) (lam : Fin (N - M + 1) → ℂ) (j : Fin (N + 1))
    (l : Fin (N - M)) (z : ℤ) : ℂ :=
  ((b k * lam l.castSucc / (a j * lam l.succ)) ^ z * q ^ (z * (z - 1) / 2)) /
    QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)

private def watsonShiftEquiv (K : ℕ) : ℕ × (Fin K → ℤ) ≃ ℕ × (Fin K → ℤ) where
  toFun p := (p.1, fun l ↦ p.2 l + (p.1 : ℤ))
  invFun p := (p.1, fun l ↦ p.2 l - (p.1 : ℤ))
  left_inv p := Prod.ext rfl (funext fun l ↦ by ring)
  right_inv p := Prod.ext rfl (funext fun l ↦ by ring)

private lemma qLaplaceOrder_F_shift {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1))
    (lam : Fin (N - M + 1) → ℂ) (hq0 : q ≠ 0) (ha0 : ∀ r, a r ≠ 0)
    (hbk : b k ≠ 0) (hlam0 : ∀ l, lam l ≠ 0) (j : Fin (N + 1))
    (p : ℕ × (Fin (N - M) → ℤ)) :
    watsonFmn a b q k lam j (watsonShiftEquiv (N - M) p) =
      watsonU a b q lam j p.1 * ∏ l : Fin (N - M), watsonV a b q k lam j l (p.2 l) := by
  rcases p with ⟨m, n'⟩
  have hp1 : (watsonShiftEquiv (N - M) (m, n')).1 = m := rfl
  have hp2 : (watsonShiftEquiv (N - M) (m, n')).2 = fun l ↦ n' l + (m : ℤ) := rfl
  dsimp only [watsonFmn, watsonU, watsonV]
  rw [hp1, hp2]
  let n : Fin (N - M) → ℤ := fun l ↦ n' l + (m : ℤ)
  have haj : a j ≠ 0 := ha0 j
  have ha_prod_ne : (∏ r : Fin (N + 1), a r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    prod_fin_ite_lt_qPochhammer_right (by omega : M + 1 ≤ N + 1)
      (fun s : Fin (M + 1) ↦ a j / b s) q m,
    show ((1 : ℤ) + (N : ℤ) - ((M + 1 : ℕ) : ℤ)) = ((N - M : ℕ) : ℤ) by omega,
    show ((1 : ℤ) + (N : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 by omega,
    zpow_natCast, zpow_zero, mul_one]
  have hbk_aj_ne : b k / a j ≠ 0 := div_ne_zero hbk haj
  have hbk_aj_zpow : (b k / a j) ^ intSum n =
      (∏ l : Fin (N - M), (b k / a j) ^ (n' l)) * ((b k / a j) ^ m) ^ (N - M) := by
    rw [intSum_def, zpow_finset_sum_complex Finset.univ (b k / a j) hbk_aj_ne]
    simp_rw [n, zpow_add₀ hbk_aj_ne, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      zpow_natCast]
  have hlam_prod : (∏ l : Fin (N - M), (lam l.castSucc / lam l.succ) ^ (n l) /
        QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) =
      (lam 0 / lam (Fin.last (N - M))) ^ m * ∏ l : Fin (N - M),
        (lam l.castSucc / lam l.succ) ^ (n' l) /
          QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ) := by
    have hsub : ∀ l : Fin (N - M), (lam l.castSucc / lam l.succ) ^ (n' l + (m : ℤ)) /
          QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ) =
        (lam l.castSucc / lam l.succ) ^ m * ((lam l.castSucc / lam l.succ) ^ (n' l) /
          QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) := fun l ↦ by
      rw [zpow_add₀ (div_ne_zero (hlam0 _) (hlam0 _)), zpow_natCast]; ring
    dsimp only [n]
    simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_pow, prod_div_succ_eq lam hlam0]
  have hq_denom : q ^ intSum n = ∏ l : Fin (N - M), q ^ (n l) := by
    rw [intSum_def, zpow_finset_sum_complex Finset.univ q hq0]
  have hq_combine : (q ^ (m.choose 2)) ^ (N - M) * (q ^ (N - M)) ^ m *
      ((∏ l : Fin (N - M), q ^ (n l)) ^ m)⁻¹ *
      (∏ l : Fin (N - M), q ^ (n l * (n l - 1) / 2)) =
      ∏ l : Fin (N - M), q ^ (n' l * (n' l - 1) / 2) := by
    have hq_num_m : ((q ^ (m.choose 2)) ^ (N - M)) * ((q ^ (N - M)) ^ m) =
        ∏ _l : Fin (N - M), q ^ ((m.choose 2 : ℤ) + (m : ℤ)) := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul, ← pow_mul, mul_comm (N - M) m,
        ← pow_add, ← add_mul, pow_mul, ← zpow_natCast q (m.choose 2 + m), Nat.cast_add]
    have hq_inv_m : ((∏ l : Fin (N - M), q ^ (n l)) ^ m)⁻¹ =
        ∏ l : Fin (N - M), q ^ (-((m : ℤ) * (n l))) := by
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun l _ ↦ by
        rw [← zpow_natCast _ m, ← zpow_mul, ← zpow_neg, mul_comm]
    rw [hq_num_m, hq_inv_m, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1
    dsimp only [n]; linarith [int_qexp_shift (n' l) m]
  have hZ_split : ((a j * q / b k) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * (lam 0 * q ^ intSum n))) ^ m =
      ((a j / b k) ^ (N - M)) ^ m * (q ^ (N - M)) ^ m *
        ((∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
          ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))) ^ m *
        (lam (Fin.last (N - M)) / lam 0) ^ m * ((∏ l : Fin (N - M), q ^ (n l)) ^ m)⁻¹ := by
    rw [← hq_denom, show a j * q / b k = (a j / b k) * q by ring, mul_pow]
    simp only [div_pow, mul_pow]
    field_simp [ha_prod_ne, hlam0 0, hlam0 (Fin.last (N - M)), zpow_ne_zero _ hq0]
  have h_aj_bk_cancel : ((a j / b k) ^ (N - M)) ^ m * ((b k / a j) ^ m) ^ (N - M) = 1 := by
    rw [← pow_mul, ← pow_mul, mul_comm m (N - M), ← mul_pow,
      show (a j / b k) * (b k / a j) = 1 by field_simp [haj, hbk], one_pow]
  have hlam_cancel : (lam (Fin.last (N - M)) / lam 0) ^ m *
      (lam 0 / lam (Fin.last (N - M))) ^ m = 1 := by
    rw [← mul_pow, show (lam (Fin.last (N - M)) / lam 0) * (lam 0 / lam (Fin.last (N - M))) = 1 by
      field_simp [hlam0 0, hlam0 (Fin.last (N - M))], one_pow]
  set P_m := (∏ i : Fin (M + 1), TauCeti.qPochhammer (a j / b i) q m) /
    (TauCeti.qPochhammer q q m * ∏ r : Fin N, TauCeti.qPochhammer (a j * q / a (j.succAbove r)) q m)
  set PB := ∏ l : Fin (N - M), (b k / a j) ^ (n' l)
  set PL := ∏ l : Fin (N - M), (lam l.castSucc / lam l.succ) ^ (n' l) /
    QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)
  set PQ := ∏ l : Fin (N - M), q ^ (n l * (n l - 1) / 2)
  set PQ' := ∏ l : Fin (N - M), q ^ (n' l * (n' l - 1) / 2)
  have hq_exp_prod :
      (((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (N - M)) *
        ((a j * q / b k) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
          ((∏ r : Fin (N + 1), a r) * (lam 0 * q ^ intSum n))) ^ m *
        ((b k / a j) ^ m) ^ (N - M) * (lam 0 / lam (Fin.last (N - M))) ^ m * PQ =
      (watsonZ a b q lam) ^ m * PQ' := by
    calc _ = ((((-1 : ℂ) ^ (N - M)) ^ m *
              ((∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
                ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))) ^ m) *
            (((a j / b k) ^ (N - M)) ^ m * ((b k / a j) ^ m) ^ (N - M)) *
            ((lam (Fin.last (N - M)) / lam 0) ^ m * (lam 0 / lam (Fin.last (N - M))) ^ m) *
            ((q ^ (m.choose 2)) ^ (N - M) * (q ^ (N - M)) ^ m *
              ((∏ l : Fin (N - M), q ^ (n l)) ^ m)⁻¹ * PQ)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m (N - M), pow_mul, hZ_split]; ring
      _ = _ := by
          rw [h_aj_bk_cancel, hlam_cancel, hq_combine, watsonZ]
          simp only [PQ', div_pow, mul_pow]; ring
  have hprod_split : (∏ l : Fin (N - M), (lam l.castSucc / lam l.succ) ^ (n l) *
        q ^ (n l * (n l - 1) / 2) / QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) =
      (∏ l : Fin (N - M), (lam l.castSucc / lam l.succ) ^ (n l) /
        QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) * PQ := by
    simp_rw [div_eq_mul_inv, mul_assoc, Finset.prod_mul_distrib]; dsimp only [PQ]; ring
  have hv_prod : (∏ l : Fin (N - M), ((b k * lam l.castSucc / (a j * lam l.succ)) ^ (n' l) *
        q ^ (n' l * (n' l - 1) / 2)) / QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) =
      PB * PL * PQ' := by
    have hterm : ∀ l : Fin (N - M), ((b k * lam l.castSucc / (a j * lam l.succ)) ^ (n' l) *
          q ^ (n' l * (n' l - 1) / 2)) / QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ) =
        (b k / a j) ^ (n' l) * ((lam l.castSucc / lam l.succ) ^ (n' l) /
          QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) *
          q ^ (n' l * (n' l - 1) / 2) := fun l ↦ by
      rw [show b k * lam l.castSucc / (a j * lam l.succ) =
        (b k / a j) * (lam l.castSucc / lam l.succ) by ring, mul_zpow]; ring
    simp_rw [hterm, Finset.prod_mul_distrib]; rfl
  change (b k / a j) ^ intSum n * (∏ l : Fin (N - M),
        (lam l.castSucc / lam l.succ) ^ (n l) * q ^ (n l * (n l - 1) / 2) /
          QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) * _ = _
  rw [hbk_aj_zpow, hprod_split, hlam_prod, hv_prod]
  linear_combination P_m * PB * PL * hq_exp_prod

private lemma watsonU_norm_summable {N M : ℕ}
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ}
    (lam : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ‖watsonZ a b q lam‖ < 1) (j : Fin (N + 1)) :
    Summable fun m ↦ ‖watsonU a b q lam j m‖ :=
  QCalculus.summable_norm_basicHypergeomTerm_of_eq_succ rfl _ hq hconv
    fun r m ↦ ha_sep (j.succAbove r) j (Fin.succAbove_ne j r) m

private lemma watsonV_norm_summable {N M : ℕ}
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1))
    (lam : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1)
    (ha0 : ∀ r, a r ≠ 0) (hbk : b k ≠ 0) (hlam0 : ∀ l, lam l ≠ 0) (j : Fin (N + 1)) :
    ∀ l, Summable fun z : ℤ ↦ ‖watsonV a b q k lam j l z‖ := fun l ↦ by
  exact ((QCalculus.summable_norm_qThetaSeries hq (div_ne_zero (mul_ne_zero hbk
    (hlam0 l.castSucc)) (mul_ne_zero (ha0 j) (hlam0 l.succ)))).div_const
    ‖QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)‖).congr
    fun z ↦ (norm_div _ _).symm

private lemma watsonUV_summable {N M : ℕ}
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1))
    (lam : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1)
    (ha0 : ∀ r, a r ≠ 0) (hbk : b k ≠ 0) (hlam0 : ∀ l, lam l ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ‖watsonZ a b q lam‖ < 1) (j : Fin (N + 1)) :
    Summable fun p : ℕ × (Fin (N - M) → ℤ) ↦
      watsonU a b q lam j p.1 * ∏ l : Fin (N - M), watsonV a b q k lam j l (p.2 l) := by
  have hu := watsonU_norm_summable a b lam hq ha_sep hconv j
  have hv_prod := summable_norm_fin_pi_prod (watsonV a b q k lam j)
    (watsonV_norm_summable a b k lam hq ha0 hbk hlam0 j)
  let u : ℕ → ℂ := watsonU a b q lam j
  let g : (Fin (N - M) → ℤ) → ℂ := fun n ↦ ∏ l : Fin (N - M), watsonV a b q k lam j l (n l)
  exact summable_mul_of_summable_norm (f := u) (g := g) hu hv_prod

private lemma watsonFmn_summable {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1))
    (lam : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha0 : ∀ r, a r ≠ 0) (hbk : b k ≠ 0) (hlam0 : ∀ l, lam l ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ‖watsonZ a b q lam‖ < 1) (j : Fin (N + 1)) :
    Summable (watsonFmn a b q k lam j) := by
  rw [← (watsonShiftEquiv (N - M)).summable_iff]
  change Summable fun p ↦ watsonFmn a b q k lam j (watsonShiftEquiv (N - M) p)
  simp_rw [qLaplaceOrder_F_shift hNM a b k lam hq0 ha0 hbk hlam0 j]
  exact watsonUV_summable a b k lam hq ha0 hbk hlam0 ha_sep hconv j

private lemma qLaplaceOrder_watsonAnalyticK_double_sum {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1))
    (lam : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha0 : ∀ r, a r ≠ 0) (hbk : b k ≠ 0) (hlam0 : ∀ l, lam l ≠ 0)
    (hθ_lam : ∀ l : Fin (N - M), QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ) ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ‖watsonZ a b q lam‖ < 1) (j : Fin (N + 1)) :
    Summable (fun n : Fin (N - M) → ℤ ↦ ∑' m : ℕ, watsonFmn a b q k lam j (m, n)) ∧
      (∑' n : Fin (N - M) → ℤ, ∑' m : ℕ, watsonFmn a b q k lam j (m, n)) =
        (b k / a j) ^ (N - M) *
          (∏ l : Fin (N - M),
            QCalculus.qThetaSeries q (a j * lam l.succ / (b k * lam l.castSucc)) /
              QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc)) *
          QCalculus.basicHypergeom
            (fun s : Fin (N + 1) ↦ if h : (s : ℕ) < M + 1 then a j / b ⟨s, h⟩ else 0)
            (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q (watsonZ a b q lam) := by
  let e_shift := watsonShiftEquiv (N - M)
  have hu_summable := watsonU_norm_summable a b lam hq ha_sep hconv j
  have hv_summable := watsonV_norm_summable a b k lam hq ha0 hbk hlam0 j
  have hF_shift : ∀ p : ℕ × (Fin (N - M) → ℤ),
      watsonFmn a b q k lam j (e_shift p) =
        watsonU a b q lam j p.1 * ∏ l : Fin (N - M), watsonV a b q k lam j l (p.2 l) :=
    qLaplaceOrder_F_shift hNM a b k lam hq0 ha0 hbk hlam0 j
  have hF_summable := watsonFmn_summable hNM a b k lam hq hq0 ha0 hbk hlam0 ha_sep hconv j
  constructor
  · exact hF_summable.prod_symm.prod
  have hprod_eq : (∑' p : (Fin (N - M) → ℤ) × ℕ, watsonFmn a b q k lam j (p.2, p.1)) =
      ∑' (n : Fin (N - M) → ℤ) (m : ℕ), watsonFmn a b q k lam j (m, n) :=
    hF_summable.prod_symm.tsum_prod' hF_summable.prod_symm.prod_factor
  have hcomm : (∑' p : (Fin (N - M) → ℤ) × ℕ, watsonFmn a b q k lam j (p.2, p.1)) =
      ∑' p : ℕ × (Fin (N - M) → ℤ), watsonFmn a b q k lam j p :=
    (Equiv.prodComm (Fin (N - M) → ℤ) ℕ).tsum_eq (watsonFmn a b q k lam j)
  have hv_eval : (∏ l : Fin (N - M), ∑' z : ℤ, watsonV a b q k lam j l z) =
      (b k / a j) ^ (N - M) * ∏ l : Fin (N - M),
        QCalculus.qThetaSeries q (a j * lam l.succ / (b k * lam l.castSucc)) /
          QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc) := by
    have hv_l : ∀ l : Fin (N - M), (∑' z : ℤ, watsonV a b q k lam j l z) =
        (b k / a j) * (QCalculus.qThetaSeries q (a j * lam l.succ / (b k * lam l.castSucc)) /
          QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc)) := fun l ↦ by
      dsimp only [watsonV]; rw [tsum_div_const, ← QCalculus.qThetaSeries_def]
      have h1 := QCalculus.qThetaSeries_inv hq
        (div_ne_zero (mul_ne_zero hbk (hlam0 l.castSucc)) (mul_ne_zero (ha0 j) (hlam0 l.succ)))
      have h2 := QCalculus.qThetaSeries_inv hq (div_ne_zero (hlam0 l.castSucc) (hlam0 l.succ))
      rw [inv_div] at h1 h2; rw [h1, h2]
      have hθ_inv_ne : QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc) ≠ 0 := fun h0 ↦
        hθ_lam l (by rw [h2, h0, mul_zero])
      field_simp [hlam0 l.castSucc, hlam0 l.succ, ha0 j, hbk, hθ_inv_ne]
    simp_rw [hv_l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hu_eq : (∑' m : ℕ, watsonU a b q lam j m) = QCalculus.basicHypergeom
      (fun s : Fin (N + 1) ↦ if h : (s : ℕ) < M + 1 then a j / b ⟨s, h⟩ else 0)
      (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q (watsonZ a b q lam) := by
    dsimp only [watsonU]; exact (QCalculus.basicHypergeom_def _ _ _ _).symm
  rw [← hprod_eq, hcomm, ← e_shift.tsum_eq (watsonFmn a b q k lam j)]
  simp_rw [hF_shift]
  rw [← tsum_mul_tsum_of_summable_norm hu_summable
      (summable_norm_fin_pi_prod (watsonV a b q k lam j) hv_summable),
    tsum_fin_pi_prod (watsonV a b q k lam j) hv_summable, hv_eval, hu_eq]
  exact mul_comm _ _

/-- Lemma 7 (`lem: qK CP`, eq. (A.1), `main.tex:1938-1944`): $(N-M)$-th order $q$-Laplace
transform of `watsonAnalyticK`. -/
theorem qLaplaceOrder_watsonAnalyticK_eq {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (k : Fin (M + 1))
    (lam : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ s, b s ≠ 0) (hlam0 : ∀ l, lam l ≠ 0)
    (hθ_lam : ∀ l : Fin (N - M), QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ) ≠ 0)
    (hθ_bk : QCalculus.qThetaSeries q (-b k ^ (N - M) * lam 0) ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ‖(-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
      ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))‖ < 1) :
    qLaplaceOrder q (watsonAnalyticK N M a b q k) lam =
      ∑ j : Fin (N + 1),
        (((∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / a j) q) *
            ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / b k) q) /
          ((∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / b k) q) *
            ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)) *
        (QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * lam 0) /
          QCalculus.qThetaSeries q (-b k ^ (N - M) * lam 0)) *
        (∏ l : Fin (N - M),
          QCalculus.qThetaSeries q (a j * lam l.succ / (b k * lam l.castSucc)) /
            QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc)) *
        QCalculus.basicHypergeom
          (fun s : Fin (N + 1) ↦ if h : (s : ℕ) < M + 1 then a j / b ⟨s, h⟩ else 0)
          (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
          ((-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
            ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))) := by
  have hbk : b k ≠ 0 := hb0 k
  have hK : 1 ≤ N - M := by omega
  have hconv' : ‖watsonZ a b q lam‖ < 1 := by simpa [watsonZ] using hconv
  have hds := fun j ↦ qLaplaceOrder_watsonAnalyticK_double_sum hNM a b k lam hq hq0 ha0 hbk hlam0
    hθ_lam ha_sep hconv' j
  let C_inf : Fin (N + 1) → ℂ := fun j ↦
    ((∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / a j) q) *
        ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / b k) q) /
      ((∏ s : Fin M, TauCeti.qPochhammerInf (b (k.succAbove s) * q / b k) q) *
        ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)
  have h_rewritten : ∀ n : Fin (N - M) → ℤ,
      watsonAnalyticK N M a b q k (lam 0 * q ^ intSum n) *
        (∏ l : Fin (N - M), (lam l.castSucc / lam l.succ) ^ (n l) *
          q ^ (n l * (n l - 1) / 2) / QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ)) =
      ∑ j : Fin (N + 1),
        (C_inf j * (a j / b k) ^ (N - M) *
          (QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * lam 0) /
            QCalculus.qThetaSeries q (-b k ^ (N - M) * lam 0))) *
        ∑' m : ℕ, watsonFmn a b q k lam j (m, n) := by
    intro n
    have hlam_n0 : lam 0 * q ^ intSum n ≠ 0 := mul_ne_zero (hlam0 0) (zpow_ne_zero _ hq0)
    have hθ_bk_n : QCalculus.qThetaSeries q (-b k ^ (N - M) * (lam 0 * q ^ intSum n)) ≠ 0 := by
      rw [show -b k ^ (N - M) * (lam 0 * q ^ intSum n) =
        (-b k ^ (N - M) * lam 0) * q ^ intSum n by ring,
        QCalculus.qThetaSeries_mul_zpow hq hq0
          (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) (hlam0 0))]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hbk)) (hlam0 0))) (zpow_ne_zero _ hq0)) hθ_bk
    rw [watsonAnalyticK_eq_theta_form hNM a b k hq hq0 hlam_n0 ha0 hb0 hθ_bk_n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [qTheta_div_mul_zpow hq hq0 (ha0 j) hbk (hlam0 0) (N - M) hK (intSum n),
      QCalculus.basicHypergeom_def]
    rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [watsonFmn]; ring
  rw [qLaplaceOrder_def]; simp_rw [h_rewritten]
  rw [Summable.tsum_finsetSum fun j _ ↦ (hds j).1.mul_left _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, (hds j).2, watsonZ]
  have hcancel : (a j / b k) ^ (N - M) * (b k / a j) ^ (N - M) = 1 := by
    rw [← mul_pow, show (a j / b k) * (b k / a j) = 1 by field_simp [ha0 j, hbk], one_pow]
  linear_combination (C_inf j * (QCalculus.qThetaSeries q (-a j * b k ^ (N - M - 1) * lam 0) /
      QCalculus.qThetaSeries q (-b k ^ (N - M) * lam 0)) *
    (∏ l : Fin (N - M), QCalculus.qThetaSeries q (a j * lam l.succ / (b k * lam l.castSucc)) /
      QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc)) *
    QCalculus.basicHypergeom
      (fun s : Fin (N + 1) ↦ if h : (s : ℕ) < M + 1 then a j / b ⟨s, h⟩ else 0)
      (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
      ((-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M))))) * hcancel

/-- Lemma 7 (`lem: qK CP`, eq. (A.2), `main.tex:1948-1951`): specialization of (A.1) at $k = 0$
and $b_0 = 1$ yields ${}_N\tilde{\phi}_M$. -/
theorem qLaplaceOrder_watsonAnalytic_zero_eq_tildePhi {N M : ℕ} (hNM : M < N)
    (a : Fin (N + 1) → ℂ) (b : Fin (M + 1) → ℂ) {q : ℂ} (lam : Fin (N - M + 1) → ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hb00 : b 0 = 1)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ s, b s ≠ 0) (hlam0 : ∀ l, lam l ≠ 0)
    (hθ_lam : ∀ l : Fin (N - M), QCalculus.qThetaSeries q (lam l.castSucc / lam l.succ) ≠ 0)
    (hθ_lam0 : QCalculus.qThetaSeries q (-lam 0) ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ‖(∏ s : Fin M, b s.succ) * q ^ (N + 1) /
      ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))‖ < 1) :
    qLaplaceOrder q (watsonAnalyticK N M a b q 0) lam =
      tildePhi N M a (fun s : Fin M ↦ b s.succ) q
        (Fin.cons (lam 0) (fun l : Fin (N - M) ↦ -(lam l.succ / lam l.castSucc))) := by
  let x_vec : Fin (N - M + 1) → ℂ :=
    Fin.cons (lam 0) (fun l : Fin (N - M) ↦ -(lam l.succ / lam l.castSucc))
  change qLaplaceOrder q (watsonAnalyticK N M a b q 0) lam =
    tildePhi N M a (fun s : Fin M ↦ b s.succ) q x_vec
  have hθ_bk : QCalculus.qThetaSeries q (-b 0 ^ (N - M) * lam 0) ≠ 0 := by
    simpa [hb00] using hθ_lam0
  have hprod_b : (∏ s : Fin (M + 1), b s) = ∏ s : Fin M, b s.succ := by
    rw [Fin.prod_univ_succ, hb00, one_mul]
  have hconv' : ‖(-1 : ℂ) ^ (N - M) * (∏ s : Fin (M + 1), b s) * q ^ (N + 1) /
      ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))‖ < 1 := by
    rw [hprod_b, show (-1 : ℂ) ^ (N - M) * (∏ s : Fin M, b s.succ) * q ^ (N + 1) /
      ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M))) =
      (-1 : ℂ) ^ (N - M) * ((∏ s : Fin M, b s.succ) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))) by ring,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hconv
  rw [qLaplaceOrder_watsonAnalyticK_eq hNM a b 0 lam hq hq0 ha0 hb0 hlam0 hθ_lam hθ_bk ha_sep
    hconv', tildePhi_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsucc0 : ∀ s : Fin M, (0 : Fin (M + 1)).succAbove s = s.succ :=
    fun s ↦ congrFun Fin.succAbove_zero s
  simp_rw [hsucc0, hprod_b, hb00, div_one, one_pow, mul_one, one_mul, neg_one_mul]
  have htheta_prod : (QCalculus.qThetaSeries q (-a j * lam 0) / QCalculus.qThetaSeries q (-lam 0)) *
        (∏ l : Fin (N - M), QCalculus.qThetaSeries q (a j * lam l.succ / lam l.castSucc) /
          QCalculus.qThetaSeries q (lam l.succ / lam l.castSucc)) =
      ∏ l : Fin (N - M + 1),
        QCalculus.qThetaSeries q (-a j * x_vec l) / QCalculus.qThetaSeries q (-x_vec l) := by
    rw [Fin.prod_univ_succ (f := fun l ↦ QCalculus.qThetaSeries q (-a j * x_vec l) /
      QCalculus.qThetaSeries q (-x_vec l))]
    simp only [x_vec, Fin.cons_zero, Fin.cons_succ]
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ by ring_nf
  have harg_eq : (-1 : ℂ) ^ (N - M) * (∏ s : Fin M, b s.succ) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M))) =
      (∏ s : Fin M, b s.succ) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * ∏ l : Fin (N - M + 1), x_vec l) := by
    rw [Fin.prod_univ_succ (f := x_vec)]; simp only [x_vec, Fin.cons_zero, Fin.cons_succ]
    have hneg_prod : (∏ l : Fin (N - M), -(lam l.succ / lam l.castSucc)) =
        (-1 : ℂ) ^ (N - M) * (lam (Fin.last (N - M)) / lam 0) := by
      simp_rw [show ∀ l : Fin (N - M), -(lam l.succ / lam l.castSucc) =
          (-1 : ℂ) * (lam l.succ / lam l.castSucc) from fun _ ↦ by ring,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      congr 1
      rw [show (∏ l : Fin (N - M), lam l.succ / lam l.castSucc) =
          (∏ l : Fin (N - M), lam l.castSucc / lam l.succ)⁻¹ by
        rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun l _ ↦ by rw [inv_div],
        prod_div_succ_eq lam hlam0, inv_div]
    rw [hneg_prod]
    have hm1_sq : (-1 : ℂ) ^ (N - M) * (-1 : ℂ) ^ (N - M) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have ha_prod_ne : (∏ r : Fin (N + 1), a r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
    have hden : lam 0 * ((-1 : ℂ) ^ (N - M) * (lam (Fin.last (N - M)) / lam 0)) =
        (-1 : ℂ) ^ (N - M) * lam (Fin.last (N - M)) := by field_simp [hlam0 0]
    rw [hden, div_eq_div_iff (mul_ne_zero ha_prod_ne (hlam0 (Fin.last (N - M))))
      (mul_ne_zero ha_prod_ne (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (hlam0 (Fin.last (N - M)))))]
    linear_combination ((∏ s : Fin M, b s.succ) * q ^ (N + 1) *
      ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))) * hm1_sq
  have hseries_eq : QCalculus.basicHypergeom
      (fun s : Fin (N + 1) ↦ if h : (s : ℕ) < M + 1 then a j / b ⟨s, h⟩ else 0)
      (fun r : Fin N ↦ a j * q / a (j.succAbove r)) q
      ((-1 : ℂ) ^ (N - M) * (∏ s : Fin M, b s.succ) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * lam (Fin.last (N - M)))) =
      ∑' m : ℕ, (TauCeti.qPochhammer (a j) q m *
          (∏ s : Fin M, TauCeti.qPochhammer (a j / b s.succ) q m) /
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
        ((∏ s : Fin M, b s.succ) * q ^ (N + 1) /
          ((∏ r : Fin (N + 1), a r) * ∏ l : Fin (N - M + 1), x_vec l)) ^ m := by
    rw [QCalculus.basicHypergeom_def]; refine tsum_congr fun m ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def,
      prod_fin_ite_lt_qPochhammer_right (by omega : M + 1 ≤ N + 1)
        (fun s : Fin (M + 1) ↦ a j / b s) q m,
      show (∏ s : Fin (M + 1), TauCeti.qPochhammer (a j / b s) q m) =
        TauCeti.qPochhammer (a j) q m * ∏ s : Fin M, TauCeti.qPochhammer (a j / b s.succ) q m by
        rw [Fin.prod_univ_succ, hb00, div_one],
      show TauCeti.qPochhammer q q m *
          ∏ r : Fin N, TauCeti.qPochhammer (a j * q / a (j.succAbove r)) q m =
        ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m by
        rw [Fin.prod_univ_succAbove (fun r ↦ TauCeti.qPochhammer (a j * q / a r) q m) j,
          mul_div_cancel_left₀ q (ha0 j)],
      show ((1 : ℤ) + (N : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 by omega, zpow_zero, mul_one, harg_eq]
  rw [mul_assoc _ (QCalculus.qThetaSeries q (-a j * lam 0) / QCalculus.qThetaSeries q (-lam 0)) _,
    htheta_prod, hseries_eq]

/-! ### Proposition 3: Symmetries, $q$-difference equation, and Riemann-type relation -/

/-- Proposition 3 (`prop: appendix 1`, (1), `main.tex:2031`): symmetry of ${}_N\tilde{\phi}_M$
under permutations of $x_0, \dots, x_{N-M}$. -/
theorem tildePhi_perm_x (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) (σ : Equiv.Perm (Fin (N - M + 1))) :
    tildePhi N M a b q (x ∘ σ) = tildePhi N M a b q x := by
  rw [tildePhi_def, tildePhi_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hθ := Equiv.prod_comp σ fun l ↦
    QCalculus.qThetaSeries q (-a j * x l) / QCalculus.qThetaSeries q (-x l)
  have hx := Equiv.prod_comp σ x
  simp only [Function.comp_apply] at hθ hx ⊢; rw [hθ, hx]

/-- Proposition 3 (`prop: appendix 1`, (1), `main.tex:2031`): symmetry of ${}_N\tilde{\phi}_M$
under permutations of $b_1, \dots, b_M$. -/
theorem tildePhi_perm_b (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) (σ : Equiv.Perm (Fin M)) :
    tildePhi N M a (b ∘ σ) q x = tildePhi N M a b q x := by
  rw [tildePhi_def, tildePhi_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb1 := Equiv.prod_comp σ fun s : Fin M ↦ TauCeti.qPochhammerInf (b s * q / a j) q
  have hb2 := Equiv.prod_comp σ fun s : Fin M ↦ TauCeti.qPochhammerInf (b s * q) q
  have hb3 : ∀ m : ℕ, (∏ s : Fin M, TauCeti.qPochhammer (a j / (b ∘ σ) s) q m) =
      ∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m :=
    fun m ↦ Equiv.prod_comp σ fun s ↦ TauCeti.qPochhammer (a j / b s) q m
  have hb4 := Equiv.prod_comp σ b
  simp only [Function.comp_apply] at hb1 hb2 hb3 hb4 ⊢; simp_rw [hb1, hb2, hb3, hb4]

private lemma prod_succAbove_perm {N : ℕ} {α : Type*} [CommMonoid α] (f : Fin (N + 1) → α)
    (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1)) :
    (∏ r : Fin N, f (σ (j.succAbove r))) = ∏ r : Fin N, f ((σ j).succAbove r) := by
  let e : Fin N ≃ Fin N := (finSuccAboveEquiv j).trans
    ((Equiv.subtypeEquiv (p := (· ≠ j)) (q := (· ≠ σ j)) σ fun _ ↦
      σ.injective.ne_iff.symm).trans (finSuccAboveEquiv (σ j)).symm)
  refine (Finset.prod_congr rfl fun r _ ↦ congrArg f ?_).trans
    (Equiv.prod_comp e fun r ↦ f ((σ j).succAbove r))
  exact congrArg Subtype.val ((finSuccAboveEquiv (σ j)).apply_symm_apply
    ⟨σ (j.succAbove r), σ.injective.ne (Fin.succAbove_ne j r)⟩).symm

/-- Proposition 3 (`prop: appendix 1`, (1), `main.tex:2031`): symmetry of ${}_N\tilde{\phi}_M$
under permutations of $a_0, \dots, a_N$. -/
theorem tildePhi_perm_a (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) (σ : Equiv.Perm (Fin (N + 1))) :
    tildePhi N M (a ∘ σ) b q x = tildePhi N M a b q x := by
  rw [tildePhi_def, tildePhi_def]; conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha1 := prod_succAbove_perm (fun r ↦ TauCeti.qPochhammerInf (a r) q) σ j
  have ha2 := prod_succAbove_perm (fun r ↦ TauCeti.qPochhammerInf (a r / a (σ j)) q) σ j
  have ha3 : ∀ m : ℕ, (∏ r : Fin (N + 1), TauCeti.qPochhammer (a (σ j) * q / a (σ r)) q m) =
      ∏ r : Fin (N + 1), TauCeti.qPochhammer (a (σ j) * q / a r) q m :=
    fun m ↦ Equiv.prod_comp σ fun r ↦ TauCeti.qPochhammer (a (σ j) * q / a r) q m
  have ha4 := Equiv.prod_comp σ a
  simp only [Function.comp_apply] at *; simp_rw [ha1, ha2, ha3, ha4]

/-- The $q$-shift operator $(T_t f)(t) = f(q t)$. -/
def qShiftOp (q : ℂ) (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  f (q * t)

lemma qShiftOp_def (q : ℂ) (f : ℂ → ℂ) (t : ℂ) : qShiftOp q f t = f (q * t) := by rw [qShiftOp]

@[simp]
lemma qShiftOp_apply (q : ℂ) (f : ℂ → ℂ) (t : ℂ) : qShiftOp q f t = f (q * t) := by rw [qShiftOp]

@[simp]
lemma iterate_qShiftOp_apply (q : ℂ) (k : ℕ) (f : ℂ → ℂ) (t : ℂ) :
    (qShiftOp q)^[k] f t = f (q ^ k * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', qShiftOp_apply, ih, pow_succ, mul_assoc]

/-- Iterated linear $q$-difference product operator $\prod_{i=0}^{k-1} (1 - c_i T_t)$. -/
def qDiffFactorProd (q : ℂ) : {k : ℕ} → (Fin k → ℂ) → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, f => f
  | _ + 1, c, f => fun t ↦
      qDiffFactorProd q (Fin.tail c) f t - c 0 * qShiftOp q (qDiffFactorProd q (Fin.tail c) f) t

@[simp]
lemma qDiffFactorProd_zero (q : ℂ) (c : Fin 0 → ℂ) (f : ℂ → ℂ) (t : ℂ) :
    qDiffFactorProd q c f t = f t := by rw [qDiffFactorProd]

lemma qDiffFactorProd_succ (q : ℂ) {k : ℕ} (c : Fin (k + 1) → ℂ) (f : ℂ → ℂ) (t : ℂ) :
    qDiffFactorProd q c f t =
      qDiffFactorProd q (Fin.tail c) f t -
        c 0 * qShiftOp q (qDiffFactorProd q (Fin.tail c) f) t := by rw [qDiffFactorProd]

/-- The $(N+1)$-st order $q$-difference operator of Proposition 3 (2) (`main.tex:2034`)
acting in the variable $x_0$. -/
noncomputable def qDiffTildePhiOp (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) (F : (Fin (N - M + 1) → ℂ) → ℂ) : ℂ :=
  let f : ℂ → ℂ := fun t ↦ F (Function.update x 0 t)
  (qShiftOp q)^[N - M] (qDiffFactorProd q (Fin.cons 1 b) f) (x 0) -
    (-1 : ℂ) ^ (N - M) * (∏ l : Fin (N - M + 1), x l) * qDiffFactorProd q a f (x 0)

lemma qDiffTildePhiOp_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) (F : (Fin (N - M + 1) → ℂ) → ℂ) :
    qDiffTildePhiOp N M a b q x F =
      let f : ℂ → ℂ := fun t ↦ F (Function.update x 0 t)
      (qShiftOp q)^[N - M] (qDiffFactorProd q (Fin.cons 1 b) f) (x 0) -
        (-1 : ℂ) ^ (N - M) * (∏ l : Fin (N - M + 1), x l) * qDiffFactorProd q a f (x 0) := by
  rw [qDiffTildePhiOp]

private lemma qDiffFactorProd_congr_pow (q : ℂ) :
    ∀ {k : ℕ} (c : Fin k → ℂ) {f g : ℂ → ℂ} {t : ℂ},
      (∀ d : ℕ, d ≤ k → f (q ^ d * t) = g (q ^ d * t)) →
      qDiffFactorProd q c f t = qDiffFactorProd q c g t
  | 0, _, _, _, t, h => by simpa using h 0 (le_refl 0)
  | _ + 1, c, f, g, t, h => by
    have h1 := qDiffFactorProd_congr_pow q (Fin.tail c) fun d hd ↦ h d (Nat.le_succ_of_le hd)
    have h2 : qDiffFactorProd q (Fin.tail c) f (q * t) =
        qDiffFactorProd q (Fin.tail c) g (q * t) :=
      qDiffFactorProd_congr_pow q (Fin.tail c) fun d hd ↦ by
        simpa only [← mul_assoc, ← pow_succ] using h (d + 1) (Nat.succ_le_succ hd)
    rw [qDiffFactorProd_succ, qDiffFactorProd_succ, qShiftOp_apply, qShiftOp_apply, h1, h2]

private lemma qDiffFactorProd_const_mul (q c0 : ℂ) :
    ∀ {k : ℕ} (c : Fin k → ℂ) (f : ℂ → ℂ) (t : ℂ),
      qDiffFactorProd q c (fun s ↦ c0 * f s) t = c0 * qDiffFactorProd q c f t
  | 0, _, _, _ => rfl
  | _ + 1, c, f, t => by
    rw [qDiffFactorProd_succ, qDiffFactorProd_succ, qShiftOp_apply, qShiftOp_apply,
      qDiffFactorProd_const_mul q c0 (Fin.tail c) f t,
      qDiffFactorProd_const_mul q c0 (Fin.tail c) f (q * t)]
    ring

private lemma qDiffFactorProd_sum {ι : Type*} (s : Finset ι) (q : ℂ) :
    ∀ {k : ℕ} (c : Fin k → ℂ) (f : ι → ℂ → ℂ) (t : ℂ),
      qDiffFactorProd q c (fun u ↦ ∑ j ∈ s, f j u) t = ∑ j ∈ s, qDiffFactorProd q c (f j) t
  | 0, _, _, _ => rfl
  | _ + 1, c, f, t => by
    rw [qDiffFactorProd_succ, qShiftOp_apply, qDiffFactorProd_sum s q (Fin.tail c) f t,
      qDiffFactorProd_sum s q (Fin.tail c) f (q * t), Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [qDiffFactorProd_succ, qShiftOp_apply]

private lemma qTheta_neg_div_mul_q {q a t : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (ht : t ≠ 0) :
    QCalculus.qThetaSeries q (-a * (q * t)) / QCalculus.qThetaSeries q (-(q * t)) =
      a⁻¹ * (QCalculus.qThetaSeries q (-a * t) / QCalculus.qThetaSeries q (-t)) := by
  have h1 := QCalculus.qThetaSeries_mul_q hq hq0 (mul_ne_zero (neg_ne_zero.mpr ha) ht)
  have h2 := QCalculus.qThetaSeries_mul_q hq hq0 (neg_ne_zero.mpr ht)
  rw [show -a * (q * t) = (-a * t) * q by ring, show -(q * t) = (-t) * q by ring,
    show QCalculus.qThetaSeries q (-a * t * q) = (-a * t)⁻¹ * QCalculus.qThetaSeries q (-a * t) by
      rw [h1, inv_mul_cancel_left₀ (mul_ne_zero (neg_ne_zero.mpr ha) ht)],
    show QCalculus.qThetaSeries q (-t * q) = (-t)⁻¹ * QCalculus.qThetaSeries q (-t) by
      rw [h2, inv_mul_cancel_left₀ (neg_ne_zero.mpr ht)]]
  by_cases hθ : QCalculus.qThetaSeries q (-t) = 0
  · simp [hθ]
  · field_simp [ha, ht, hθ]

private lemma qDiffFactorProd_theta_mul {q a : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (H : ℂ → ℂ) :
    ∀ {k : ℕ} (c : Fin k → ℂ) {t : ℂ}, t ≠ 0 →
      qDiffFactorProd q c
          (fun s ↦ (QCalculus.qThetaSeries q (-a * s) / QCalculus.qThetaSeries q (-s)) * H s)
          t =
        (QCalculus.qThetaSeries q (-a * t) / QCalculus.qThetaSeries q (-t)) *
          qDiffFactorProd q (fun i ↦ c i * a⁻¹) H t
  | 0, _, _, _ => rfl
  | _ + 1, c, t, ht => by
    rw [qDiffFactorProd_succ, qDiffFactorProd_succ, qShiftOp_apply, qShiftOp_apply,
      qDiffFactorProd_theta_mul hq hq0 ha H (Fin.tail c) ht,
      qDiffFactorProd_theta_mul hq hq0 ha H (Fin.tail c) (mul_ne_zero hq0 ht),
      qTheta_neg_div_mul_q hq hq0 ha ht]
    have htail : (fun i ↦ Fin.tail c i * a⁻¹) = Fin.tail (fun i ↦ c i * a⁻¹) := rfl
    rw [htail]; ring

private lemma qDiffFactorProd_tsum_zpow_neg {q : ℂ} (hq0 : q ≠ 0) (u : ℕ → ℂ) :
    ∀ {k : ℕ} (c : Fin k → ℂ) {t : ℂ}, t ≠ 0 →
      (∀ d : ℕ, d ≤ k → Summable fun m : ℕ ↦ u m * (q ^ d * t) ^ (-(m : ℤ))) →
      Summable (fun m : ℕ ↦
          u m * (∏ i : Fin k, (1 - c i * q ^ (-(m : ℤ)))) * t ^ (-(m : ℤ))) ∧
        qDiffFactorProd q c (fun s ↦ ∑' m : ℕ, u m * s ^ (-(m : ℤ))) t =
          ∑' m : ℕ, u m * (∏ i : Fin k, (1 - c i * q ^ (-(m : ℤ)))) * t ^ (-(m : ℤ))
  | 0, _, _, _, hs => by simpa using hs 0 (le_refl 0)
  | _ + 1, c, t, ht, hs => by
    obtain ⟨hsum1, heq1⟩ := qDiffFactorProd_tsum_zpow_neg hq0 u (Fin.tail c) ht
      fun d hd ↦ hs d (Nat.le_succ_of_le hd)
    obtain ⟨hsum2, heq2⟩ := qDiffFactorProd_tsum_zpow_neg hq0 u (Fin.tail c) (mul_ne_zero hq0 ht)
      fun d hd ↦ by simpa only [← mul_assoc, ← pow_succ] using hs (d + 1) (Nat.succ_le_succ hd)
    have hterm : (fun m : ℕ ↦ u m * (∏ i : Fin (_ + 1), (1 - c i * q ^ (-(m : ℤ)))) *
        t ^ (-(m : ℤ))) = fun m ↦
          u m * (∏ i, (1 - Fin.tail c i * q ^ (-(m : ℤ)))) * t ^ (-(m : ℤ)) -
            c 0 * (u m * (∏ i, (1 - Fin.tail c i * q ^ (-(m : ℤ)))) *
              (q * t) ^ (-(m : ℤ))) := by
      ext m; rw [Fin.prod_univ_succ, mul_zpow]; simp only [Fin.tail]; ring
    refine ⟨hterm ▸ hsum1.sub (hsum2.mul_left (c 0)), ?_⟩
    rw [qDiffFactorProd_succ, qShiftOp_apply, heq1, heq2, ← tsum_mul_left,
      ← hsum1.tsum_sub (hsum2.mul_left (c 0)), hterm]

private lemma tildePhi_qDiff_term {N M : ℕ} (hMN : M ≤ N) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ)
    {q : ℂ} (x : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : ∀ r, a r ≠ 0)
    (hb0 : ∀ s, b s ≠ 0) (hx0 : ∀ l, x l ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ∀ k : ℕ, k ≤ N + 1 →
      ‖(∏ s : Fin M, b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * (q ^ k * ∏ l : Fin (N - M + 1), x l))‖ < 1)
    (j : Fin (N + 1)) :
    let X_rest : ℂ := ∏ l : Fin (N - M), x l.succ
    let g_j : ℂ → ℂ := fun t ↦
      (QCalculus.qThetaSeries q (-a j * t) / QCalculus.qThetaSeries q (-t)) *
        ∑' m : ℕ,
          (TauCeti.qPochhammer (a j) q m * (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
            ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
          ((∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * (t * X_rest))) ^ m
    qDiffFactorProd q (Fin.cons 1 b) g_j (q ^ (N - M) * x 0) -
      (-1 : ℂ) ^ (N - M) * (x 0 * X_rest) * qDiffFactorProd q a g_j (x 0) = 0 := by
  intro X_rest g_j
  let b' : Fin (M + 1) → ℂ := Fin.cons 1 b
  let C_val : ℂ := (∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * X_rest)
  let u : ℕ → ℂ := fun m ↦
    (TauCeti.qPochhammer (a j) q m * (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
      ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) * C_val ^ m
  let H : ℂ → ℂ := fun t ↦ ∑' m : ℕ, u m * t ^ (-(m : ℤ))
  have hb'0 : ∀ i : Fin (M + 1), b' i ≠ 0 := Fin.cases one_ne_zero hb0
  have hX_all : (∏ l : Fin (N - M + 1), x l) = x 0 * X_rest := Fin.prod_univ_succ x
  have hterm_eq : ∀ t ≠ 0, ∀ m : ℕ,
      (TauCeti.qPochhammer (a j) q m * (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
        ((∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * (t * X_rest))) ^ m =
      u m * t ^ (-(m : ℤ)) := fun t _ m ↦ by
    dsimp only [u, C_val]
    rw [show (∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * (t * X_rest)) =
      ((∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * X_rest)) / t by ring,
      div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]; ring
  have hg_eq : ∀ t ≠ 0,
      g_j t = (QCalculus.qThetaSeries q (-a j * t) / QCalculus.qThetaSeries q (-t)) * H t :=
    fun t ht ↦ by dsimp only [g_j, H]; congr 1; exact tsum_congr (hterm_eq t ht)
  have hs_all : ∀ k : ℕ, k ≤ N + 1 →
      Summable fun m : ℕ ↦ u m * (q ^ k * x 0) ^ (-(m : ℤ)) := by
    intro k hk
    let α : Fin (N + 1) → ℂ := fun s ↦ if h : (s : ℕ) < M + 1 then a j / b' ⟨s, h⟩ else 0
    have hnorm : ‖(∏ s : Fin M, b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * (q ^ k * x 0 * X_rest))‖ < 1 := by
      simpa only [hX_all, mul_assoc] using hconv k hk
    refine (QCalculus.summable_basicHypergeomTerm_of_eq_succ rfl α hq hnorm
      fun r m ↦ ha_sep (j.succAbove r) j (Fin.succAbove_ne j r) m).congr fun m ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def,
      prod_fin_ite_lt_qPochhammer_right (by omega : M + 1 ≤ N + 1)
        (fun s : Fin (M + 1) ↦ a j / b' s) q m,
      Fin.prod_univ_succ (f := fun s ↦ TauCeti.qPochhammer (a j / b' s) q m)]
    simp only [b', Fin.cons_zero, Fin.cons_succ, div_one]
    rw [show TauCeti.qPochhammer q q m *
          ∏ r : Fin N, TauCeti.qPochhammer (a j * q / a (j.succAbove r)) q m =
        ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m by
        rw [Fin.prod_univ_succAbove (fun r ↦ TauCeti.qPochhammer (a j * q / a r) q m) j,
          mul_div_cancel_left₀ q (ha0 j)],
      show ((1 : ℤ) + (N : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 by omega, zpow_zero, mul_one]
    exact hterm_eq (q ^ k * x 0) (mul_ne_zero (pow_ne_zero _ hq0) (hx0 0)) m
  have hqx_ne : q ^ (N - M) * x 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) (hx0 0)
  have hg_congr_b : qDiffFactorProd q b' g_j (q ^ (N - M) * x 0) = qDiffFactorProd q b'
      (fun s ↦ (QCalculus.qThetaSeries q (-a j * s) / QCalculus.qThetaSeries q (-s)) * H s)
      (q ^ (N - M) * x 0) :=
    qDiffFactorProd_congr_pow q b' fun d _ ↦ hg_eq _ (mul_ne_zero (pow_ne_zero _ hq0) hqx_ne)
  have hg_congr_a : qDiffFactorProd q a g_j (x 0) = qDiffFactorProd q a
      (fun s ↦ (QCalculus.qThetaSeries q (-a j * s) / QCalculus.qThetaSeries q (-s)) * H s)
      (x 0) :=
    qDiffFactorProd_congr_pow q a fun d _ ↦ hg_eq _ (mul_ne_zero (pow_ne_zero _ hq0) (hx0 0))
  obtain ⟨_, hqprod_b⟩ := qDiffFactorProd_tsum_zpow_neg hq0 u
    (fun i : Fin (M + 1) ↦ b' i * (a j)⁻¹) hqx_ne fun d hd ↦ by
      simpa only [← mul_assoc, ← pow_add] using hs_all (d + (N - M)) (by omega)
  obtain ⟨hsum_a, hqprod_a⟩ := qDiffFactorProd_tsum_zpow_neg hq0 u
    (fun r ↦ a r * (a j)⁻¹) (hx0 0) fun d hd ↦ hs_all d hd
  have hθ_ratio : QCalculus.qThetaSeries q (-a j * (q ^ (N - M) * x 0)) /
        QCalculus.qThetaSeries q (-(q ^ (N - M) * x 0)) =
      (a j) ^ (-((N - M : ℕ) : ℤ)) *
        (QCalculus.qThetaSeries q (-a j * x 0) / QCalculus.qThetaSeries q (-x 0)) := by
    have h1 := QCalculus.qThetaSeries_mul_zpow hq hq0 (mul_ne_zero (neg_ne_zero.mpr (ha0 j))
      (hx0 0)) ((N - M : ℕ) : ℤ)
    have h2 := QCalculus.qThetaSeries_mul_zpow hq hq0 (neg_ne_zero.mpr (hx0 0)) ((N - M : ℕ) : ℤ)
    rw [show -a j * x 0 * q ^ ((N - M : ℕ) : ℤ) = -a j * (q ^ (N - M) * x 0) by
      rw [zpow_natCast]; ring] at h1
    rw [show -x 0 * q ^ ((N - M : ℕ) : ℤ) = -(q ^ (N - M) * x 0) by
      rw [zpow_natCast]; ring] at h2
    rw [h1, h2, ← div_mul_div_comm, mul_div_mul_right _ _ (zpow_ne_zero _ hq0), ← div_zpow,
      show (-a j * x 0) / (-x 0) = a j by field_simp [hx0 0]]
  change qDiffFactorProd q b' g_j (q ^ (N - M) * x 0) - _ = 0
  rw [hg_congr_b, hg_congr_a, qDiffFactorProd_theta_mul hq hq0 (ha0 j) H b' hqx_ne,
    qDiffFactorProd_theta_mul hq hq0 (ha0 j) H a (hx0 0), hqprod_b, hqprod_a, hθ_ratio]
  have hterm0 : u 0 * (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((0 : ℕ) : ℤ)))) *
      (x 0) ^ (-((0 : ℕ) : ℤ)) = 0 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ha0 j]), mul_zero, zero_mul]
  rw [hsum_a.tsum_eq_zero_add, hterm0, zero_add]
  have hmatch : ∀ m : ℕ,
      (a j) ^ (-((N - M : ℕ) : ℤ)) *
        (u m * (∏ i : Fin (M + 1), (1 - b' i * (a j)⁻¹ * q ^ (-(m : ℤ)))) *
          (q ^ (N - M) * x 0) ^ (-(m : ℤ))) =
      (-1 : ℂ) ^ (N - M) * (x 0 * X_rest) *
        (u (m + 1) * (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((m + 1 : ℕ) : ℤ)))) *
          (x 0) ^ (-((m + 1 : ℕ) : ℤ))) := by
    intro m
    have hden_ne : ∀ r : Fin (N + 1), ∀ k : ℕ, (a j * q / a r) * q ^ k ≠ 1 := fun r k ↦ by
      by_cases hrj : r = j
      · subst hrj; rw [mul_div_cancel_left₀ q (ha0 r)]; intro h
        have hn : ‖q * q ^ k‖ < 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg q)
            (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
        rw [h, norm_one] at hn; exact lt_irrefl _ hn
      · exact ha_sep r j hrj k
    have hprod_den_ne : (∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hden_ne r k
    have hden_fac_ne : (∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr (hden_ne r m).symm
    have hprod_r_succ : (∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q (m + 1)) =
        (∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m)) *
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [TauCeti.qPochhammer_succ, mul_comm]
    have hprod_s_succ : (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q (m + 1)) =
        (∏ s : Fin M, (1 - (a j / b s) * q ^ m)) *
          ∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ by rw [TauCeti.qPochhammer_succ, mul_comm]
    have hu_succ : u (m + 1) = u m * (((1 - a j * q ^ m) *
          ∏ s : Fin M, (1 - (a j / b s) * q ^ m)) /
        ∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m)) * C_val := by
      dsimp only [u]; rw [TauCeti.qPochhammer_succ (a j) q m, hprod_s_succ, hprod_r_succ, pow_succ]
      field_simp [hden_fac_ne, hprod_den_ne]
    have hqm : q ^ (-(m : ℤ)) * q ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hq0)]
    have hqm1 : q ^ (-((m + 1 : ℕ) : ℤ)) * (q * q ^ m) = 1 := by
      rw [zpow_neg, zpow_natCast, pow_succ',
        inv_mul_cancel₀ (mul_ne_zero hq0 (pow_ne_zero m hq0))]
    have hprod_b : (∏ i : Fin (M + 1), (1 - b' i * (a j)⁻¹ * q ^ (-(m : ℤ)))) =
        (-1 : ℂ) ^ (M + 1) * (∏ s : Fin M, b s) * (a j) ^ (-((M + 1 : ℕ) : ℤ)) *
          q ^ (-(((M + 1) * m : ℕ) : ℤ)) *
          ((1 - a j * q ^ m) * ∏ s : Fin M, (1 - (a j / b s) * q ^ m)) := by
      have hterm_b : ∀ i : Fin (M + 1), 1 - b' i * (a j)⁻¹ * q ^ (-(m : ℤ)) =
          ((-1 : ℂ) * b' i * (a j)⁻¹ * q ^ (-(m : ℤ))) * (1 - (a j / b' i) * q ^ m) := fun i ↦ by
        have hid : b' i * (a j)⁻¹ * q ^ (-(m : ℤ)) * (a j / b' i * q ^ m) = 1 := by
          calc _ = (b' i * (b' i)⁻¹) * ((a j)⁻¹ * a j) * (q ^ (-(m : ℤ)) * q ^ m) := by ring
            _ = 1 := by
              rw [mul_inv_cancel₀ (hb'0 i), inv_mul_cancel₀ (ha0 j), hqm, mul_one, mul_one]
        linear_combination -hid
      simp_rw [hterm_b, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [show (∏ i : Fin (M + 1), b' i) = ∏ s : Fin M, b s by rw [Fin.prod_univ_succ]; simp [b'],
        show (∏ i : Fin (M + 1), (1 - (a j / b' i) * q ^ m)) =
          (1 - a j * q ^ m) * ∏ s : Fin M, (1 - (a j / b s) * q ^ m) by
          rw [Fin.prod_univ_succ]; simp [b'],
        show ((a j)⁻¹) ^ (M + 1) = (a j) ^ (-((M + 1 : ℕ) : ℤ)) by
          rw [zpow_neg, zpow_natCast, inv_pow],
        show (q ^ (-(m : ℤ))) ^ (M + 1) = q ^ (-(((M + 1) * m : ℕ) : ℤ)) by
          rw [← zpow_natCast _ (M + 1), ← zpow_mul]; congr 1; push_cast; ring]
    have hprod_a : (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((m + 1 : ℕ) : ℤ)))) =
        (-1 : ℂ) ^ (N + 1) * (∏ r : Fin (N + 1), a r) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
          q ^ (-(((N + 1) * (m + 1) : ℕ) : ℤ)) *
          ∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m) := by
      have hterm_a : ∀ r : Fin (N + 1), 1 - a r * (a j)⁻¹ * q ^ (-((m + 1 : ℕ) : ℤ)) =
            ((-1 : ℂ) * a r * (a j)⁻¹ * q ^ (-((m + 1 : ℕ) : ℤ))) *
              (1 - (a j * q / a r) * q ^ m) := fun r ↦ by
        have hid : a r * (a j)⁻¹ * q ^ (-((m + 1 : ℕ) : ℤ)) * (a j * q / a r * q ^ m) = 1 := by
          calc _ = (a r * (a r)⁻¹) * ((a j)⁻¹ * a j) *
                (q ^ (-((m + 1 : ℕ) : ℤ)) * (q * q ^ m)) := by ring
            _ = 1 := by
              rw [mul_inv_cancel₀ (ha0 r), inv_mul_cancel₀ (ha0 j), hqm1, mul_one, mul_one]
        linear_combination -hid
      simp_rw [hterm_a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [show ((a j)⁻¹) ^ (N + 1) = (a j) ^ (-((N + 1 : ℕ) : ℤ)) by
          rw [zpow_neg, zpow_natCast, inv_pow],
        show (q ^ (-((m + 1 : ℕ) : ℤ))) ^ (N + 1) = q ^ (-(((N + 1) * (m + 1) : ℕ) : ℤ)) by
          rw [← zpow_natCast _ (N + 1), ← zpow_mul]; congr 1; push_cast; ring]
    have ha_prod_ne : (∏ r : Fin (N + 1), a r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
    have hX_rest_ne : X_rest ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hx0 l.succ
    have hqx_zpow : (q ^ (N - M) * x 0) ^ (-(m : ℤ)) =
        q ^ (-(((N - M) * m : ℕ) : ℤ)) * (x 0) ^ (-(m : ℤ)) := by
      rw [mul_zpow, ← zpow_natCast q (N - M), ← zpow_mul]; congr 2; push_cast; ring
    have hx_step : x 0 * (x 0) ^ (-((m + 1 : ℕ) : ℤ)) = (x 0) ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ']; field_simp [hx0 0]
    have haj_pow : (a j) ^ (-((N - M : ℕ) : ℤ)) * (a j) ^ (-((M + 1 : ℕ) : ℤ)) =
        (a j) ^ (-((N + 1 : ℕ) : ℤ)) := by rw [← zpow_add₀ (ha0 j)]; congr 1; omega
    have hm1_pow : (-1 : ℂ) ^ (N - M) * (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (M + 1) := by
      rw [← pow_add, show N - M + (N + 1) = 2 * (N - M) + (M + 1) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]
    have hq_lhs : q ^ (-(((N - M) * m : ℕ) : ℤ)) * q ^ (-(((M + 1) * m : ℕ) : ℤ)) =
        q ^ (-(((N + 1) * m : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; zify [hMN]; ring
    have hq_rhs : q ^ (N + 1) * q ^ (-(((N + 1) * (m + 1) : ℕ) : ℤ)) =
        q ^ (-(((N + 1) * m : ℕ) : ℤ)) := by
      rw [← zpow_natCast q (N + 1), ← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [hprod_b, hprod_a, hu_succ, hqx_zpow]; dsimp only [C_val]
    set fac := (1 - a j * q ^ m) * ∏ s : Fin M, (1 - (a j / b s) * q ^ m)
    set target := u m * (-1 : ℂ) ^ (M + 1) * (∏ s : Fin M, b s) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
      q ^ (-(((N + 1) * m : ℕ) : ℤ)) * (x 0) ^ (-(m : ℤ)) * fac
    have hL : (a j) ^ (-((N - M : ℕ) : ℤ)) * (u m * ((-1 : ℂ) ^ (M + 1) * (∏ s : Fin M, b s) *
          (a j) ^ (-((M + 1 : ℕ) : ℤ)) * q ^ (-(((M + 1) * m : ℕ) : ℤ)) * fac) *
        (q ^ (-(((N - M) * m : ℕ) : ℤ)) * (x 0) ^ (-(m : ℤ)))) = target := by
      dsimp only [target]; rw [← haj_pow, ← hq_lhs]; ring
    have hR : (-1 : ℂ) ^ (N - M) * (x 0 * X_rest) * (u m * (fac /
          ∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m)) *
        ((∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * X_rest)) *
        ((-1 : ℂ) ^ (N + 1) * (∏ r : Fin (N + 1), a r) * (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
          q ^ (-(((N + 1) * (m + 1) : ℕ) : ℤ)) *
          ∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m)) *
        (x 0) ^ (-((m + 1 : ℕ) : ℤ))) = target := by
      dsimp only [target]
      calc _ = u m * ((-1 : ℂ) ^ (N - M) * (-1 : ℂ) ^ (N + 1)) * (∏ s : Fin M, b s) *
            (a j) ^ (-((N + 1 : ℕ) : ℤ)) *
            (q ^ (N + 1) * q ^ (-(((N + 1) * (m + 1) : ℕ) : ℤ))) *
            (x 0 * (x 0) ^ (-((m + 1 : ℕ) : ℤ))) * fac *
            (((∏ r : Fin (N + 1), a r) / ∏ r : Fin (N + 1), a r) * (X_rest / X_rest) *
              ((∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m)) /
                ∏ r : Fin (N + 1), (1 - (a j * q / a r) * q ^ m))) := by ring
        _ = _ := by
          rw [hm1_pow, hq_rhs, hx_step, div_self ha_prod_ne, div_self hX_rest_ne,
            div_self hden_fac_ne, mul_one, mul_one, mul_one]
    rw [hL, hR]
  have hsub_zero : (a j) ^ (-((N - M : ℕ) : ℤ)) *
        (∑' m : ℕ, u m * (∏ i : Fin (M + 1), (1 - b' i * (a j)⁻¹ * q ^ (-(m : ℤ)))) *
          (q ^ (N - M) * x 0) ^ (-(m : ℤ))) =
      (-1 : ℂ) ^ (N - M) * (x 0 * X_rest) *
        ∑' m : ℕ, u (m + 1) *
          (∏ r : Fin (N + 1), (1 - a r * (a j)⁻¹ * q ^ (-((m + 1 : ℕ) : ℤ)))) *
          (x 0) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr hmatch
  linear_combination (QCalculus.qThetaSeries q (-a j * x 0) / QCalculus.qThetaSeries q (-x 0)) *
    hsub_zero

/-- Proposition 3 (`prop: appendix 1`, (2), `main.tex:2034`): the $(N+1)$-st order
$q$-difference operator `qDiffTildePhiOp` annihilates ${}_N\tilde{\phi}_M$. -/
theorem tildePhi_qDiff {N M : ℕ} (hMN : M ≤ N) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) {q : ℂ}
    (x : Fin (N - M + 1) → ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : ∀ r, a r ≠ 0)
    (hb0 : ∀ s, b s ≠ 0) (hx0 : ∀ l, x l ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℕ, (a j * q / a r) * q ^ m ≠ 1)
    (hconv : ∀ k : ℕ, k ≤ N + 1 →
      ‖(∏ s : Fin M, b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * (q ^ k * ∏ l : Fin (N - M + 1), x l))‖ < 1) :
    qDiffTildePhiOp N M a b q x (tildePhi N M a b q) = 0 := by
  rw [qDiffTildePhiOp_def]
  dsimp only
  rw [iterate_qShiftOp_apply]
  let X_rest : ℂ := ∏ l : Fin (N - M), x l.succ
  let C_j : Fin (N + 1) → ℂ := fun j ↦
    (((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q / a j) q) *
        ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r)) q) /
      ((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q) q) *
        ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)) *
      ∏ l : Fin (N - M),
        QCalculus.qThetaSeries q (-a j * x l.succ) / QCalculus.qThetaSeries q (-x l.succ)
  let g_j : Fin (N + 1) → ℂ → ℂ := fun j t ↦
    (QCalculus.qThetaSeries q (-a j * t) / QCalculus.qThetaSeries q (-t)) *
      ∑' m : ℕ,
        (TauCeti.qPochhammer (a j) q m * (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
        ((∏ s : Fin M, b s) * q ^ (N + 1) / ((∏ r : Fin (N + 1), a r) * (t * X_rest))) ^ m
  have hsplit : (fun t : ℂ ↦ tildePhi N M a b q (Function.update x 0 t)) =
      fun t ↦ ∑ j : Fin (N + 1), C_j j * g_j j t := by
    ext t; rw [tildePhi_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∏ l : Fin (N - M + 1), QCalculus.qThetaSeries q (-a j * Function.update x 0 t l) /
          QCalculus.qThetaSeries q (-Function.update x 0 t l)) =
        (QCalculus.qThetaSeries q (-a j * t) / QCalculus.qThetaSeries q (-t)) *
          ∏ l : Fin (N - M), QCalculus.qThetaSeries q (-a j * x l.succ) /
            QCalculus.qThetaSeries q (-x l.succ) by
        rw [Fin.prod_univ_succ]
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)],
      show (∏ l : Fin (N - M + 1), Function.update x 0 t l) = t * X_rest by
        rw [Fin.prod_univ_succ]
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), X_rest]]
    dsimp only [C_j, g_j]; ring
  rw [hsplit, qDiffFactorProd_sum, qDiffFactorProd_sum]
  simp_rw [qDiffFactorProd_const_mul, Fin.prod_univ_succ (f := x)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hterm := tildePhi_qDiff_term hMN a b x hq hq0 ha0 hb0 hx0 ha_sep hconv j
  dsimp only [X_rest, g_j] at hterm ⊢
  linear_combination C_j j * hterm

private lemma prod_fin_split_two {K M : ℕ} (hKM : M + 2 = K) {α : Type*} [CommMonoid α]
    (f : Fin K → α) :
    (∏ l : Fin K, f l) =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * ∏ l : Fin M, f ⟨l.1 + 2, by omega⟩ := by
  let e : Fin 2 ⊕ Fin M ≃ Fin K := finSumFinEquiv.trans (finCongr (by omega : 2 + M = K))
  rw [← Equiv.prod_comp e f, Fintype.prod_sum_type, Fin.prod_univ_two]
  have he0 : e (Sum.inl 0) = ⟨0, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv_apply_left])
  have he1 : e (Sum.inl 1) = ⟨1, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv_apply_left])
  have her : ∀ l : Fin M, e (Sum.inr l) = ⟨l.1 + 2, by omega⟩ := fun l ↦
    Fin.ext (by simp [e, finSumFinEquiv_apply_right, Nat.add_comm])
  simp_rw [he0, he1, her]

/-- Proposition 3 (`prop: appendix 1`, (3), eq. (A.3), `main.tex:2038-2045`): Riemann-type
theta translation identity for ${}_N\tilde{\phi}_M$. -/
theorem tildePhi_sub_shift {N M : ℕ} (hNM : M < N) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ)
    {q : ℂ} (x : Fin (N - M + 1) → ℂ) (y : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha0 : ∀ r, a r ≠ 0) (hx0 : ∀ l, x l ≠ 0) (hy0 : y ≠ 0)
    (hθx : ∀ l, QCalculus.qThetaSeries q (-x l) ≠ 0)
    (hθ_x0y : QCalculus.qThetaSeries q (-x 0 / y) ≠ 0)
    (hθ_x1y : QCalculus.qThetaSeries q (-x 1 * y) ≠ 0) :
    tildePhi N M a b q x -
        tildePhi N M a b q (Function.update (Function.update x 0 (x 0 / y)) 1 (x 1 * y)) =
      (QCalculus.qThetaSeries q (-y) * QCalculus.qThetaSeries q (-x 1 * y / x 0) /
          (QCalculus.qThetaSeries q (-y / x 0) * QCalculus.qThetaSeries q (-x 1 * y) *
            ∏ l : Fin (N - M + 1), QCalculus.qThetaSeries q (-x l))) *
        ∑ j : Fin (N + 1),
          (((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q / a j) q) *
              ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r)) q) /
            ((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q) q) *
              ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)) *
          QCalculus.qThetaSeries q (-a j) * QCalculus.qThetaSeries q (-a j * x 0 * x 1) *
          (∏ l : Fin (N - M - 1), QCalculus.qThetaSeries q (-a j * x ⟨l.1 + 2, by omega⟩)) *
          ∑' m : ℕ,
            (TauCeti.qPochhammer (a j) q m *
              (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
              ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
            ((∏ s : Fin M, b s) * q ^ (N + 1) /
              ((∏ r : Fin (N + 1), a r) * ∏ l : Fin (N - M + 1), x l)) ^ m := by
  have hK : N - M - 1 + 2 = N - M + 1 := by omega
  have h1_val : ((1 : Fin (N - M + 1)) : ℕ) = 1 :=
    Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.sub_pos_of_lt hNM))
  have h0_eq : (⟨0, by omega⟩ : Fin (N - M + 1)) = 0 := Fin.ext rfl
  have h1_eq : (⟨1, by omega⟩ : Fin (N - M + 1)) = 1 := Fin.ext h1_val.symm
  have h01 : (0 : Fin (N - M + 1)) ≠ 1 := Fin.ne_of_val_ne (by rw [Fin.val_zero, h1_val]; omega)
  let x' : Fin (N - M + 1) → ℂ := Function.update (Function.update x 0 (x 0 / y)) 1 (x 1 * y)
  change tildePhi N M a b q x - tildePhi N M a b q x' = _
  have hx'0 : x' 0 = x 0 / y := by
    dsimp only [x']; rw [Function.update_of_ne h01, Function.update_self]
  have hx'1 : x' 1 = x 1 * y := by dsimp only [x']; rw [Function.update_self]
  have hx'rest : ∀ l : Fin (N - M - 1), x' ⟨l.1 + 2, by omega⟩ = x ⟨l.1 + 2, by omega⟩ := fun l ↦ by
    dsimp only [x']
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by rw [h1_val]; simp)),
      Function.update_of_ne (Fin.ne_of_val_ne (by simp))]
  have hx'_prod : (∏ l : Fin (N - M + 1), x' l) = ∏ l : Fin (N - M + 1), x l := by
    rw [prod_fin_split_two hK x', prod_fin_split_two hK x, h0_eq, h1_eq, hx'0, hx'1]
    simp_rw [hx'rest]; field_simp [hy0]
  have hθ_prod_x : (∏ l : Fin (N - M + 1), QCalculus.qThetaSeries q (-x l)) =
      QCalculus.qThetaSeries q (-x 0) * QCalculus.qThetaSeries q (-x 1) *
        ∏ l : Fin (N - M - 1), QCalculus.qThetaSeries q (-x ⟨l.1 + 2, by omega⟩) := by
    rw [prod_fin_split_two hK (fun l ↦ QCalculus.qThetaSeries q (-x l)), h0_eq, h1_eq]
  have hθyx0 : QCalculus.qThetaSeries q (-y / x 0) ≠ 0 := by
    have hinv := QCalculus.qThetaSeries_inv hq (div_ne_zero (neg_ne_zero.mpr (hx0 0)) hy0)
    rw [show (-x 0 / y)⁻¹ = -y / x 0 by field_simp [hx0 0, hy0]] at hinv
    intro h0; apply hθ_x0y; rw [hinv, h0, mul_zero]
  have hθ_rest_ne :
      (∏ l : Fin (N - M - 1), QCalculus.qThetaSeries q (-x ⟨l.1 + 2, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ hθx _
  rw [tildePhi_def, tildePhi_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx'_prod]
  set P_num := ∏ l : Fin (N - M - 1), QCalculus.qThetaSeries q (-a j * x ⟨l.1 + 2, by omega⟩)
  set P_den := ∏ l : Fin (N - M - 1), QCalculus.qThetaSeries q (-x ⟨l.1 + 2, by omega⟩)
  have hθ1 : (∏ l : Fin (N - M + 1),
        QCalculus.qThetaSeries q (-a j * x l) / QCalculus.qThetaSeries q (-x l)) =
      (QCalculus.qThetaSeries q (-a j * x 0) * QCalculus.qThetaSeries q (-a j * x 1) /
          (QCalculus.qThetaSeries q (-x 0) * QCalculus.qThetaSeries q (-x 1))) *
        (P_num / P_den) := by
    rw [prod_fin_split_two hK (fun l ↦ QCalculus.qThetaSeries q (-a j * x l) /
      QCalculus.qThetaSeries q (-x l)), h0_eq, h1_eq, Finset.prod_div_distrib]; ring
  have hθ2 : (∏ l : Fin (N - M + 1),
        QCalculus.qThetaSeries q (-a j * x' l) / QCalculus.qThetaSeries q (-x' l)) =
      (QCalculus.qThetaSeries q (-a j * x 0 / y) * QCalculus.qThetaSeries q (-a j * x 1 * y) /
          (QCalculus.qThetaSeries q (-x 0 / y) * QCalculus.qThetaSeries q (-x 1 * y))) *
        (P_num / P_den) := by
    rw [prod_fin_split_two hK (fun l ↦ QCalculus.qThetaSeries q (-a j * x' l) /
      QCalculus.qThetaSeries q (-x' l)), h0_eq, h1_eq, hx'0, hx'1]
    simp_rw [hx'rest]
    rw [Finset.prod_div_distrib, show -a j * (x 0 / y) = -a j * x 0 / y by ring,
      show -(x 0 / y) = -x 0 / y by ring, show -a j * (x 1 * y) = -a j * x 1 * y by ring,
      show -(x 1 * y) = -x 1 * y by ring]; ring
  have hriem := QCalculus.riemann_theta_identity hq hq0 (ha0 j) (hx0 0) (hx0 1) hy0
    (hθx 0) (hθx 1) hθ_x0y hθ_x1y
  set C_j := ((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q / a j) q) *
      ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r)) q) /
    ((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q) q) *
      ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)
  set S_j := ∑' m : ℕ,
    (TauCeti.qPochhammer (a j) q m * (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
      ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
    ((∏ s : Fin M, b s) * q ^ (N + 1) /
      ((∏ r : Fin (N + 1), a r) * ∏ l : Fin (N - M + 1), x l)) ^ m
  change C_j * _ * S_j - C_j * _ * S_j =
    _ / (_ * _ * ∏ l : Fin (N - M + 1), QCalculus.qThetaSeries q (-x l)) *
      (C_j * _ * _ * P_num * S_j)
  rw [hθ1, hθ2, hθ_prod_x,
    show C_j * ((_ * _ / (_ * _)) * (P_num / P_den)) * S_j -
        C_j * ((_ * _ / (_ * _)) * (P_num / P_den)) * S_j =
      C_j * S_j * (P_num / P_den) *
        (QCalculus.qThetaSeries q (-a j * x 0) * QCalculus.qThetaSeries q (-a j * x 1) /
            (QCalculus.qThetaSeries q (-x 0) * QCalculus.qThetaSeries q (-x 1)) -
          QCalculus.qThetaSeries q (-a j * x 0 / y) * QCalculus.qThetaSeries q (-a j * x 1 * y) /
            (QCalculus.qThetaSeries q (-x 0 / y) * QCalculus.qThetaSeries q (-x 1 * y))) by ring,
    hriem]
  field_simp [hθx 0, hθx 1, hθyx0, hθ_x1y, hθ_rest_ne]

end

end Papers.arxiv_2503_11955
