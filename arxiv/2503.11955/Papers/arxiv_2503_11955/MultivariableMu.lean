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

public import Papers.arxiv_2503_11955.FMultiProperties
public import Papers.arxiv_2503_11955.ThetaAndR

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Functional Equations of the Multivariable $\mu$-Functions $\hat{\mu}_N$, $\mu_N$, and $M_N$

Formalization of Theorem 1 (`thm: mul mua`, eqs. (1.18)--(1.23)), Corollary 1 (`prop: muN`,
eqs. (1.24)--(1.30), including the unnumbered factorized $q$-difference equation), Theorem 2
(`prop: MN`, eqs. (1.32)--(1.36)), and the iterated $m N \tau$ shift formulas (4.x) from
G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers' multivariable $\mu$-function"*
(`arXiv:2503.11955`), proved strictly under standard Lean axioms.

## Main declarations

* Theorem 1 (`thm: mul mua`, (1.18)--(1.23)): `multiGenMu_add_tau_swap`,
  `multiGenMu_qdiff_alpha_u0`, `multiGenMu_qdiff_u0`, `multiGenMu_sub_add_cleared`,
  `multiGenMu_sub_add`, `multiGenMu_perm`, `multiGenMu_neg_alpha_shift`.
* Corollary 1 (`prop: muN`, (1.24)--(1.30)): `multiMu_add_one`, `multiMu_add_N_tau`,
  `multiMu_factorized_qdiff`, `multiMu_add_sub_tau`, `multiMu_neg`, `multiMu_perm`,
  `multiMu_sub_add`, plus iterated shift lemmas `multiMu_add_nat_tau`, `multiMu_sub_nat_tau`.
* Theorem 2 (`prop: MN`, (1.32)--(1.36)): `vecMu_add_one`, `vecMu_add_tau`, `vecMu_sub_add`,
  `vecMu_perm`, `vecMu_sub_add_tau`.

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`):
  - Section 1, Theorem 1 (`thm: mul mua`, `L451-505`, eqs. (1.18)--(1.23)).
  - Section 1, Corollary 1 (`prop: muN`, `L514-557`, eqs. (1.24)--(1.30)).
  - Section 1, Theorem 2 (`prop: MN`, `L561-623`, eqs. (1.32)--(1.36)).
  - Section 2, proofs (`L1239-1255`).
  - Section 4, iterated shift formulas (`L1779-1791`, eqs. `+mNtau` and `-mNtau`).

## Formalization Notes

* Theorem 1 eq. (1.20) (`main.tex:470`): the literal formula omits $(-1)^{N+1}$ on both $X_N$
  terms and omits $X_N$ on the constant term $-\sqrt{a^{N+1}}$. `multiGenMu_qdiff_u0` proves the
  repaired identity derived from (2.27).
* Corollary 1 eq. (1.27) (`main.tex:533`) and Theorem 2 eq. (1.36) (`main.tex:612`) shift two
  distinct coordinates $r \ne s$, formalized with an explicit hypothesis `hrs : r ≠ s`.
-/

namespace Papers.arxiv_2503_11955

open Complex Matrix
open scoped UpperHalfPlane Real

public section

/-! ### Private Helpers: Lattice Guards, Coordinate Algebra, Eta Bridge, and $N = 0$ Cases -/

private lemma fin_val_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma notMem_lattice_add_int_mul_tau {τ : ℍ} {w : ℂ}
    (hw : w ∉ τ.periodPair.lattice) (m : ℤ) :
    w + (m : ℂ) * (τ : ℂ) ∉ τ.periodPair.lattice := fun h ↦ hw <| by
  have hm : (m : ℂ) * (τ : ℂ) ∈ τ.periodPair.lattice := by
    simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ m 0
  exact (τ.periodPair.lattice.add_mem_iff_left hm).mp h

private lemma notMem_lattice_sub_int_mul_tau {τ : ℍ} {w : ℂ}
    (hw : w ∉ τ.periodPair.lattice) (m : ℤ) :
    w - (m : ℂ) * (τ : ℂ) ∉ τ.periodPair.lattice := by
  rw [sub_eq_add_neg, show -((m : ℂ) * (τ : ℂ)) = ((-m : ℤ) : ℂ) * (τ : ℂ) by push_cast; ring]
  exact notMem_lattice_add_int_mul_tau hw (-m)

private lemma notMem_lattice_sub_left {τ : ℍ} {z w : ℂ}
    (h : z - w ∉ τ.periodPair.lattice) : w - z ∉ τ.periodPair.lattice := fun hm ↦
  h (by rw [show z - w = -(w - z) by ring]; exact τ.periodPair.lattice.neg_mem hm)

private lemma jacobiOddTheta_ne_zero {τ : ℍ} {w : ℂ} (hw : w ∉ τ.periodPair.lattice) :
    τ.jacobiOddTheta w ≠ 0 :=
  mt (UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ w).mp hw

private lemma prod_jacobiOddTheta_ne_zero {N : ℕ} {τ : ℍ} {u : Fin (N + 1) → ℂ}
    (hu : ∀ j, u j ∉ τ.periodPair.lattice) :
    (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ jacobiOddTheta_ne_zero (hu j)

private lemma update_zero_add_tau_notMem {N : ℕ} {τ : ℍ} {u : Fin (N + 1) → ℂ}
    (hu : ∀ j, u j ∉ τ.periodPair.lattice) (m : ℤ) (j : Fin (N + 1)) :
    Function.update u 0 (u 0 + (m : ℂ) * (τ : ℂ)) j ∉ τ.periodPair.lattice := by
  by_cases hj : j = 0
  · subst hj; rw [Function.update_self]; exact notMem_lattice_add_int_mul_tau (hu 0) m
  · rw [Function.update_of_ne hj]; exact hu j

private lemma update_add_apply {α : Type*} [DecidableEq α] {u : α → ℂ} (r : α) (c : ℂ)
    (j : α) : Function.update u r (u r + c) j = u j + if j = r then c else 0 := by
  by_cases hj : j = r <;> simp [hj]

private lemma update_sub_add_apply {α : Type*} [DecidableEq α] {u : α → ℂ} {r s : α}
    (hrs : r ≠ s) (c d : ℂ) (j : α) :
    Function.update (Function.update u r (u r - c)) s (u s + d) j =
      u j - (if j = r then c else 0) + (if j = s then d else 0) := by
  by_cases hjs : j = s
  · subst hjs; simp [hrs.symm]
  · by_cases hjr : j = r
    · subst hjr; simp [hjs]
    · simp [hjs, hjr]

private lemma update_add_sub_apply {α : Type*} [DecidableEq α] {u : α → ℂ} {r s : α}
    (hrs : r ≠ s) (c d : ℂ) (j : α) :
    Function.update (Function.update u r (u r + c)) s (u s - d) j =
      u j + (if j = r then c else 0) - (if j = s then d else 0) := by
  by_cases hjs : j = s
  · subst hjs; simp [hrs.symm]
  · by_cases hjr : j = r
    · subst hjr; simp [hjs]
    · simp [hjs, hjr]

private lemma sumVec_update_add {N : ℕ} (u : Fin (N + 1) → ℂ) (r : Fin (N + 1)) (c : ℂ) :
    sumVec (Function.update u r (u r + c)) = sumVec u + c := by
  rw [sumVec_def, sumVec_def, Finset.sum_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, Finset.sum_erase_eq_sub (Finset.mem_univ r)]; ring

private lemma sumVec_update_sub_add {N : ℕ} (u : Fin (N + 1) → ℂ) {r s : Fin (N + 1)}
    (hrs : r ≠ s) (z : ℂ) :
    sumVec (Function.update (Function.update u r (u r - z)) s (u s + z)) = sumVec u := by
  have hs : sumVec (Function.update (Function.update u r (u r - z)) s (u s + z)) =
      sumVec (Function.update u r (u r - z)) + z := by
    conv_lhs => rw [show u s + z = Function.update u r (u r - z) s + z by
      rw [Function.update_of_ne hrs.symm]]
    exact sumVec_update_add (Function.update u r (u r - z)) s z
  rw [hs, show u r - z = u r + (-z) by ring, sumVec_update_add]; ring

private lemma prodX_neg_xCoord {N : ℕ} (u : Fin (N + 1) → ℂ) :
    prodX (fun j ↦ -xCoord (u j)) = (-1 : ℂ) ^ (N + 1) * cexp (2 * π * I * sumVec u) := by
  rw [prodX_def, sumVec_def]
  simp_rw [show ∀ j : Fin (N + 1), -xCoord (u j) = (-1 : ℂ) * cexp (2 * π * I * u j) from
      fun j ↦ by rw [xCoord_def, neg_one_mul],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.exp_sum,
    Finset.mul_sum]

private lemma neg_xCoord_update_add_nat_tau {N : ℕ} (u : Fin (N + 1) → ℂ) (r : Fin (N + 1))
    (m : ℕ) (τ : ℍ) :
    (fun j ↦ -xCoord (Function.update u r (u r + (m : ℂ) * (τ : ℂ)) j)) =
      Function.update (fun j ↦ -xCoord (u j)) r (-xCoord (u r) * qParam τ ^ m) := by
  ext j; by_cases hj : j = r
  · subst hj; rw [Function.update_self, Function.update_self, ← zpow_natCast (qParam τ) m,
      ← Int.cast_natCast m, xCoord_add_int_mul_tau]; ring
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

private lemma neg_xCoord_update_add_tau {N : ℕ} (u : Fin (N + 1) → ℂ) (r : Fin (N + 1))
    (τ : ℍ) :
    (fun j ↦ -xCoord (Function.update u r (u r + (τ : ℂ)) j)) =
      Function.update (fun j ↦ -xCoord (u j)) r (-xCoord (u r) * qParam τ) := by
  simpa using neg_xCoord_update_add_nat_tau u r 1 τ

private lemma eta_cube_eq (τ : ℍ) :
    ModularForm.eta (τ : ℂ) ^ 3 =
      cexp (π * I * (τ : ℂ) / 4) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 3 := by
  have hqinf : (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) =
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) := by
    rw [← qParam_def, TauCeti.qPochhammerInf_def]
    simpa only [mul_one] using TauCeti.tprod_one_sub_pow_mul_eq (norm_qParam_lt_one τ) (1 : ℂ)
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hqinf, mul_pow, ← Complex.exp_nat_mul]
  congr 1; congr 1; push_cast; ring

private lemma cexp_pi_mul_I_mul_nat (n : ℕ) : cexp (π * I * (n : ℂ) / 2) = I ^ n := by
  have hI : I = cexp (π * I / 2) := by
    rw [show π * I / 2 = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  nth_rw 2 [hI]; rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma cexp_pi_mul_I_nat (n : ℕ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show π * I * (n : ℂ) = (n : ℂ) * (π * I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

private lemma fMulti_zero_eq (x : Fin 1 → ℂ) (a q : ℂ) :
    fMulti x a q = TauCeti.qPochhammerInf (-a * x 0) q / TauCeti.qPochhammerInf (-x 0) q := by
  rw [fMulti_def, tsum_eq_single (0 : Fin 0 → ℤ) (fun b hb ↦ absurd (Subsingleton.elim b 0) hb)]
  simp [intSum_def]

private lemma qPoch_neg_x_shift (x : Fin 1 → ℂ) (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1) :
    TauCeti.qPochhammerInf (-a * x 0) q =
        (1 + a * x 0) * TauCeti.qPochhammerInf (-a * (x 0 * q)) q ∧
      TauCeti.qPochhammerInf (-x 0) q =
        (1 + x 0) * TauCeti.qPochhammerInf (-(x 0 * q)) q ∧
      1 + x 0 ≠ 0 ∧ TauCeti.qPochhammerInf (-x 0) q ≠ 0 ∧
      TauCeti.qPochhammerInf (-(x 0 * q)) q ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [sub_neg_eq_add, mul_assoc] using TauCeti.qPochhammerInf_eq_mul_shift hq (-a * x 0)
  · simpa [sub_neg_eq_add, mul_assoc] using TauCeti.qPochhammerInf_eq_mul_shift hq (-x 0)
  · exact fun h ↦ hx0 0 (by rw [zpow_zero, mul_one]; linear_combination -h)
  · exact TauCeti.qPochhammerInf_ne_zero hq fun m h ↦
      hx0 (m : ℤ) (by simpa [zpow_natCast] using h)
  · exact TauCeti.qPochhammerInf_ne_zero hq fun m h ↦ hx0 ((m + 1 : ℕ) : ℤ) <| by
      rw [zpow_natCast, pow_succ]; linear_combination h

private lemma fMulti_zero_qdiff_a_x0 (x : Fin 1 → ℂ) (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1) :
    (1 - a) * fMulti x (a * q) q + a * fMulti (Function.update x 0 (x 0 * q)) a q -
        fMulti x a q = 0 := by
  obtain ⟨h1, h2, h1x, hne1, hne2⟩ := qPoch_neg_x_shift x a hq hx0
  rw [fMulti_zero_eq, fMulti_zero_eq, fMulti_zero_eq, Function.update_self,
    show -(a * q) * x 0 = -a * (x 0 * q) by ring, h1, h2]
  field_simp [hne1, hne2, h1x]; ring

private lemma fMulti_zero_qdiff_x0 (x : Fin 1 → ℂ) (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1) :
    fMulti (Function.update x 0 (x 0 * q ^ 1)) a q -
        fMulti (Function.update x 0 (x 0 * q ^ 0)) a q +
        a * prodX x * fMulti (Function.update x 0 (x 0 * q)) a q -
        prodX x * fMulti x a q = 0 := by
  obtain ⟨h1, h2, h1x, hne1, hne2⟩ := qPoch_neg_x_shift x a hq hx0
  simp only [pow_one, pow_zero, mul_one, Function.update_eq_self]
  rw [fMulti_zero_eq, fMulti_zero_eq, Function.update_self, prodX_def, Fin.prod_univ_one, h1, h2]
  field_simp [hne1, hne2, h1x]; ring

private lemma fMulti_zero_inversion (x : Fin 1 → ℂ) (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hx0 : x 0 ≠ 0) (hθx : QCalculus.qThetaSeries q (x 0) ≠ 0)
    (hθax : QCalculus.qThetaSeries q (a * x 0) ≠ 0) :
    fMulti x a q =
      (∏ j : Fin 1, QCalculus.qThetaSeries q (a * x j) / QCalculus.qThetaSeries q (x j)) *
        fMulti (fun j ↦ q / (a * x j)) a q := by
  rw [fMulti_zero_eq, fMulti_zero_eq, Fin.prod_univ_one]
  rw [QCalculus.qThetaSeries_eq_tripleProduct hq (mul_ne_zero ha hx0)] at hθax ⊢
  rw [QCalculus.qThetaSeries_eq_tripleProduct hq hx0] at hθx ⊢
  have h1 : TauCeti.qPochhammerInf (-q / (a * x 0)) q ≠ 0 := fun h0 ↦ hθax (by simp [h0])
  have h2 : TauCeti.qPochhammerInf (-q / x 0) q ≠ 0 := fun h0 ↦ hθx (by simp [h0])
  have h3 : TauCeti.qPochhammerInf (-x 0) q ≠ 0 := fun h0 ↦ hθx (by simp [h0])
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [show -a * x 0 = -(a * x 0) by ring,
    show -a * (q / (a * x 0)) = -q / x 0 by field_simp [ha],
    show -(q / (a * x 0)) = -q / (a * x 0) by ring]
  set P0 := TauCeti.qPochhammerInf q q; set P1 := TauCeti.qPochhammerInf (-(a * x 0)) q
  set P2 := TauCeti.qPochhammerInf (-q / (a * x 0)) q
  set P3 := TauCeti.qPochhammerInf (-x 0) q; set P4 := TauCeti.qPochhammerInf (-q / x 0) q
  field_simp [hqinf, h1, h3, h2]

private def midPermEquiv (N : ℕ) : Fin (N - 1) ≃ Fin (N - 1) :=
  if h2 : 2 ≤ N then
    { toFun := fun k ↦ if h : k.1 + 1 < N - 1 then ⟨k.1 + 1, by omega⟩ else ⟨0, by omega⟩
      invFun := fun j ↦ if h : j.1 = 0 then ⟨N - 2, by omega⟩ else ⟨j.1 - 1, by omega⟩
      left_inv := fun k ↦ by
        ext; dsimp only; rcases lt_or_ge (k.1 + 1) (N - 1) with hlt | hge
        · simp [hlt]
        · have hk := k.isLt; simp [hge.not_gt]; omega
      right_inv := fun j ↦ by
        ext; dsimp only; rcases eq_or_ne j.1 0 with hj0 | hj0
        · simp [hj0, show ¬(N - 2 + 1 < N - 1) by omega]
        · have hlt : j.1 - 1 + 1 < N - 1 := by have := j.isLt; omega
          simp [hj0, hlt]; omega }
  else Equiv.refl _

private lemma midPermEquiv_spec {N : ℕ} (hN : 0 < N) (k : Fin (N - 1)) :
    Equiv.swap (⟨1, by omega⟩ : Fin (N + 1)) ⟨N, by omega⟩
        ⟨(midPermEquiv N k).1 + 1, by omega⟩ =
      ⟨k.1 + 2, by omega⟩ := by
  have hk := k.isLt; have h2 : 2 ≤ N := by omega
  have hmid : (midPermEquiv N k).1 = if k.1 + 1 < N - 1 then k.1 + 1 else 0 := by
    by_cases hlt : k.1 + 1 < N - 1 <;> simp [midPermEquiv, h2, hlt]
  have hpt : (⟨(midPermEquiv N k).1 + 1, by omega⟩ : Fin (N + 1)) =
      if k.1 + 1 < N - 1 then ⟨k.1 + 2, by omega⟩ else ⟨1, by omega⟩ := by
    ext; dsimp; rw [hmid]; split_ifs <;> rfl
  rw [hpt]; split_ifs with hlt
  · rw [Equiv.swap_apply_of_ne_of_ne (fin_val_ne (by dsimp; omega))
      (fin_val_ne (by dsimp; omega))]
  · rw [Equiv.swap_apply_left]; exact Fin.ext (by dsimp; omega)

private lemma matrixTheta_sHat_vVec_eq {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    (∑' n : Fin (N - 1) → ℤ,
        qParam τ ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) *
          ∏ j : Fin (N - 1), cexp (2 * π * I * (n j : ℂ) * vVec hN u j)) =
      ModularForm.matrixTheta (sHat N) (vVec hN u) τ := by
  rw [ModularForm.matrixTheta_def]; refine tsum_congr fun n ↦ ?_
  rw [ModularForm.matrixThetaTerm_def]
  have hquad_int :
      (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ)) =
        (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2 : ℤ) : ℂ) := by
    have hsplit : ∀ i : Fin (N - 1),
        ∑ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) =
          (n i : ℂ) ^ 2 + (n i : ℂ) * ∑ j : Fin (N - 1), (n j : ℂ) := fun i ↦ by
      have hterm : ∀ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) =
          (if i = j then (n i : ℂ) ^ 2 else 0) + (n i : ℂ) * (n j : ℂ) := fun j ↦ by
        rw [sHat_apply]; split_ifs with hij <;> push_cast <;> [subst hij; skip] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, intSum_def]; push_cast; ring
  have heven : Even ((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) := by
    have h1 : ∀ m : ℤ, Even (m ^ 2 - m) := fun m ↦ by
      obtain ⟨q, hq⟩ := Int.even_mul_pred_self m; exact ⟨q, by linear_combination hq⟩
    convert ((Finset.even_sum (fun i : Fin (N - 1) ↦ n i ^ 2 - n i) fun i _ ↦ h1 (n i)).add
      (h1 (intSum n))).add (⟨intSum n, by ring⟩ : Even (2 * intSum n)) using 1
    rw [intSum_def, Finset.sum_sub_distrib]; ring
  have hdiv2 : ((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2 : ℤ) =
      2 * (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) :=
    (Int.mul_ediv_cancel' heven.two_dvd).symm
  have hq_exp : qParam τ ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) =
      cexp (π * I * (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ)) * (τ : ℂ)) := by
    rw [qParam_def, ← Complex.exp_int_mul]; conv_rhs => rw [hquad_int, hdiv2]
    congr 1; push_cast; ring
  have hlin_exp : (∏ j : Fin (N - 1), cexp (2 * π * I * (n j : ℂ) * vVec hN u j)) =
      cexp (2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * (n j : ℂ)) := by
    rw [← Complex.exp_sum, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq_exp, hlin_exp, ← Complex.exp_add]

/-! ### 1. Theorem 1: Identities for $\hat{\mu}_N$ (`main.tex:451-505`, (1.18)--(1.23)) -/

/-- Theorem 1 (`thm: mul mua`, (1.18), `main.tex:460-462`): invariance under shifting any
coordinate $u_r \mapsto u_r + \tau$ vs. $u_s \mapsto u_s + \tau$. -/
theorem multiGenMu_add_tau_swap {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) (r s : Fin (N + 1)) :
    multiGenMu (Function.update u r (u r + (τ : ℂ))) α τ =
      multiGenMu (Function.update u s (u s + (τ : ℂ))) α τ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Fin.ext (by omega : r.1 = s.1)]
  · rw [multiGenMu_eq_fMulti, multiGenMu_eq_fMulti, sumVec_update_add, sumVec_update_add,
      neg_xCoord_update_add_tau, neg_xCoord_update_add_tau]
    congr 1
    exact fMulti_shift_eq_shift hN (fun j ↦ -xCoord (u j)) (cexp (2 * π * I * α * (τ : ℂ)))
      (norm_qParam_lt_one τ) (qParam_ne_zero τ) (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero (u j)))
      (fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu j)) r s

/-- Theorem 1 (`thm: mul mua`, (1.19), `main.tex:465-467`): first-order $q$-difference equation
$[(a - 1) T_a - \sqrt{a X_N} T_{x_0} + \sqrt{X_N}] \hat{\mu}_N = 0$. -/
theorem multiGenMu_qdiff_alpha_u0 {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice) :
    (cexp (2 * π * I * α * (τ : ℂ)) - 1) * multiGenMu u (α + 1) τ -
        cexp (π * I * α * (τ : ℂ) + π * I * sumVec u) *
          multiGenMu (Function.update u 0 (u 0 + (τ : ℂ))) α τ +
        cexp (π * I * sumVec u) * multiGenMu u α τ = 0 := by
  let x : Fin (N + 1) → ℂ := fun j ↦ -xCoord (u j)
  let a : ℂ := cexp (2 * π * I * α * (τ : ℂ))
  have hx0 : ∀ k : ℤ, -x 0 * qParam τ ^ k ≠ 1 := fun k ↦ by
    simpa [x] using xCoord_mul_qParam_zpow_ne_one hu0 k
  have hqdiff :
      (1 - a) * fMulti x (a * qParam τ) (qParam τ) +
          a * fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ) -
          fMulti x a (qParam τ) = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact fMulti_zero_qdiff_a_x0 x a (norm_qParam_lt_one τ) hx0
    · exact fMulti_qdiff_a_x0 hN x a (norm_qParam_lt_one τ) (qParam_ne_zero τ) hx0
        fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero (u (Fin.succ j)))
  have haq : cexp (2 * π * I * (α + 1) * (τ : ℂ)) = a * qParam τ := by
    dsimp only [a]; rw [qParam_def, ← Complex.exp_add]; congr 1; ring
  have ha2 : cexp (π * I * α * (τ : ℂ)) ^ 2 = a := by
    dsimp only [a]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hP1 : cexp (π * I * (α + 1) * sumVec u) =
      cexp (π * I * sumVec u) * cexp (π * I * α * sumVec u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hP2 : cexp (π * I * α * sumVec (Function.update u 0 (u 0 + (τ : ℂ)))) =
      cexp (π * I * α * (τ : ℂ)) * cexp (π * I * α * sumVec u) := by
    rw [sumVec_update_add, ← Complex.exp_add]; congr 1; ring
  set P : ℂ := I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)
  rw [multiGenMu_eq_fMulti, multiGenMu_eq_fMulti, multiGenMu_eq_fMulti,
    show (fun j ↦ -xCoord (Function.update u 0 (u 0 + (τ : ℂ)) j)) =
      Function.update x 0 (x 0 * qParam τ) from by
      simpa [x, neg_mul] using neg_xCoord_update_add_tau u 0 τ, haq, hP1, hP2]
  change (a - 1) * _ - cexp (π * I * α * (τ : ℂ) + π * I * sumVec u) * _ + _ = 0
  rw [Complex.exp_add, show (fun j ↦ -xCoord (u j)) = x from rfl,
    show cexp (2 * π * I * α * (τ : ℂ)) = a from rfl]
  linear_combination -(cexp (π * I * sumVec u) * P) * hqdiff -
    (cexp (π * I * sumVec u) * P *
      fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ)) * ha2

/-- Theorem 1 (`thm: mul mua`, (1.20), `main.tex:470`, Verified Erratum 3 repair): order-$(N+1)$
$q$-difference equation
$[T_{x_0}^{N+1} - \sqrt{a} T_{x_0}^N + (-1)^{N+1}\sqrt{a^{N+2}} X_N T_{x_0} -
(-1)^{N+1}\sqrt{a^{N+1}} X_N] \hat{\mu}_N = 0$. -/
theorem multiGenMu_qdiff_u0 {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    multiGenMu (Function.update u 0 (u 0 + ((N : ℂ) + 1) * (τ : ℂ))) α τ -
        cexp (π * I * α * (τ : ℂ)) *
          multiGenMu (Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))) α τ +
        (-1 : ℂ) ^ (N + 1) * cexp (π * I * ((N : ℂ) + 2) * α * (τ : ℂ)) *
          cexp (2 * π * I * sumVec u) *
          multiGenMu (Function.update u 0 (u 0 + (τ : ℂ))) α τ -
        (-1 : ℂ) ^ (N + 1) * cexp (π * I * ((N : ℂ) + 1) * α * (τ : ℂ)) *
          cexp (2 * π * I * sumVec u) * multiGenMu u α τ = 0 := by
  let x : Fin (N + 1) → ℂ := fun j ↦ -xCoord (u j)
  let a : ℂ := cexp (2 * π * I * α * (τ : ℂ))
  have hqdiff :
      fMulti (Function.update x 0 (x 0 * qParam τ ^ (N + 1))) a (qParam τ) -
          fMulti (Function.update x 0 (x 0 * qParam τ ^ N)) a (qParam τ) +
          a * prodX x * fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ) -
          prodX x * fMulti x a (qParam τ) = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact fMulti_zero_qdiff_x0 x a (norm_qParam_lt_one τ)
        fun k ↦ by simpa [x] using xCoord_mul_qParam_zpow_ne_one (hu 0) k
    · exact fMulti_qdiff_x0 hN x a (norm_qParam_lt_one τ) (qParam_ne_zero τ)
        (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero (u j)))
        (fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu j))
  have hx_upd : ∀ m : ℕ,
      (fun j ↦ -xCoord (Function.update u 0 (u 0 + (m : ℂ) * (τ : ℂ)) j)) =
        Function.update x 0 (x 0 * qParam τ ^ m) := fun m ↦ by
    simpa [x, neg_mul] using neg_xCoord_update_add_nat_tau u 0 m τ
  have hx1 : (fun j ↦ -xCoord (Function.update u 0 (u 0 + (τ : ℂ)) j)) =
      Function.update x 0 (x 0 * qParam τ) := by
    simpa [x, neg_mul] using neg_xCoord_update_add_tau u 0 τ
  set P : ℂ := I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)
  have hP_shift : ∀ c : ℂ,
      I ^ N * cexp (π * I * α * sumVec (Function.update u 0 (u 0 + c))) *
          cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) = cexp (π * I * α * c) * P := fun c ↦ by
    rw [sumVec_update_add, mul_add, Complex.exp_add]; dsimp only [P]; ring
  have he1 : cexp (π * I * α * (τ : ℂ)) * cexp (π * I * α * ((N : ℂ) * (τ : ℂ))) =
      cexp (π * I * α * (((N : ℂ) + 1) * (τ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : cexp (π * I * ((N : ℂ) + 2) * α * (τ : ℂ)) * cexp (π * I * α * (τ : ℂ)) =
      cexp (π * I * α * (((N : ℂ) + 1) * (τ : ℂ))) * a := by
    dsimp only [a]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hprod : (-1 : ℂ) ^ (N + 1) * cexp (2 * π * I * sumVec u) = prodX x :=
    (prodX_neg_xCoord u).symm
  rw [multiGenMu_eq_fMulti, multiGenMu_eq_fMulti, multiGenMu_eq_fMulti, multiGenMu_eq_fMulti,
    show ((N : ℂ) + 1) * (τ : ℂ) = ((N + 1 : ℕ) : ℂ) * (τ : ℂ) by push_cast; ring,
    hx_upd (N + 1), hx_upd N, hx1, hP_shift, hP_shift, hP_shift,
    show ((N + 1 : ℕ) : ℂ) = (N : ℂ) + 1 by push_cast; ring,
    show (fun j ↦ -xCoord (u j)) = x from rfl, show cexp (2 * π * I * α * (τ : ℂ)) = a from rfl,
    show π * I * ((N : ℂ) + 1) * α * (τ : ℂ) = π * I * α * (((N : ℂ) + 1) * (τ : ℂ)) by ring]
  set L := cexp (π * I * α * (((N : ℂ) + 1) * (τ : ℂ))) * P
  have ht1 : (-1 : ℂ) ^ (N + 1) * cexp (π * I * ((N : ℂ) + 2) * α * (τ : ℂ)) *
      cexp (2 * π * I * sumVec u) * (cexp (π * I * α * (τ : ℂ)) * P *
        fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ)) =
      L * (a * prodX x * fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ)) := by
    rw [show (-1 : ℂ) ^ (N + 1) * cexp (π * I * ((N : ℂ) + 2) * α * (τ : ℂ)) *
        cexp (2 * π * I * sumVec u) * (cexp (π * I * α * (τ : ℂ)) * P *
          fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ)) =
        (cexp (π * I * ((N : ℂ) + 2) * α * (τ : ℂ)) * cexp (π * I * α * (τ : ℂ))) *
          ((-1 : ℂ) ^ (N + 1) * cexp (2 * π * I * sumVec u)) * P *
          fMulti (Function.update x 0 (x 0 * qParam τ)) a (qParam τ) by ring, he2, hprod]
    dsimp only [L]; ring
  rw [ht1, show (-1 : ℂ) ^ (N + 1) * cexp (π * I * α * (((N : ℂ) + 1) * (τ : ℂ))) *
        cexp (2 * π * I * sumVec u) * (P * fMulti x a (qParam τ)) =
        L * (prodX x * fMulti x a (qParam τ)) by
      linear_combination (cexp (π * I * α * (((N : ℂ) + 1) * (τ : ℂ))) *
        P * fMulti x a (qParam τ)) * hprod,
    show cexp (π * I * α * (τ : ℂ)) * (cexp (π * I * α * ((N : ℂ) * (τ : ℂ))) * P *
          fMulti (Function.update x 0 (x 0 * qParam τ ^ N)) a (qParam τ)) =
        L * fMulti (Function.update x 0 (x 0 * qParam τ ^ N)) a (qParam τ) by
      linear_combination (P * fMulti (Function.update x 0 (x 0 * qParam τ ^ N)) a (qParam τ)) *
        he1]
  linear_combination L * hqdiff

/-- Cleared version of Theorem 1 (`thm: mul mua`, (1.21), `main.tex:475-485`), valid for all
$\alpha \in \mathbb{C}$. -/
theorem multiGenMu_sub_add_cleared {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z α : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (hzu0 : z - u 0 ∉ τ.periodPair.lattice)
    (hzu1 : z + u ⟨1, by omega⟩ ∉ τ.periodPair.lattice) :
    multiGenMu u α τ -
        multiGenMu (Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩
          (u ⟨1, by omega⟩ + z)) α τ =
      (-I * cexp (π * I * (α - 1) * sumVec u + π * I * (τ : ℂ) / 4) *
          TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 *
          TauCeti.qPochhammerInf (cexp (2 * π * I * α * (τ : ℂ))) (qParam τ) *
          τ.jacobiOddTheta z * τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) /
        (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
          ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) *
        ∑' n : Fin (N - 1) → ℤ,
          qParam τ ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) *
            (∑' m : ℕ,
              (f1SubShiftCoeff (cexp (2 * π * I * α * (τ : ℂ))) (qParam τ) m /
                TauCeti.qPochhammer (qParam τ) (qParam τ) m) *
              (cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩)) * qParam τ ^ intSum n) ^ m) *
            ∏ j : Fin (N - 1), cexp (2 * π * I * (n j : ℂ) * vVec hN u j) := by
  let i₁ : Fin (N + 1) := ⟨1, by omega⟩; let iN : Fin (N + 1) := ⟨N, by omega⟩
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap i₁ iN
  let u_swap : Fin (N + 1) → ℂ := u ∘ σ
  let u' : Fin (N + 1) → ℂ := Function.update (Function.update u 0 (u 0 - z)) i₁ (u i₁ + z)
  have h10 : i₁ ≠ 0 := fin_val_ne (by dsimp [i₁]; omega)
  have hN0 : iN ≠ 0 := fin_val_ne (by dsimp [iN]; omega)
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm hN0.symm
  have hσiN : σ iN = i₁ := Equiv.swap_apply_right i₁ iN
  have hu_swap0 : u_swap 0 = u 0 := by simp [u_swap, hσ0]
  have hu_swapiN : u_swap iN = u i₁ := by simp [u_swap, hσiN]
  have hu'_notMem : ∀ j : Fin (N + 1), u' j ∉ τ.periodPair.lattice := fun j ↦ by
    dsimp only [u']; by_cases hj1 : j = i₁
    · subst hj1; rw [Function.update_self, add_comm]; exact hzu1
    · rw [Function.update_of_ne hj1]; by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self]; exact notMem_lattice_sub_left hzu0
      · rw [Function.update_of_ne hj0]; exact hu j
  let x : Fin (N + 1) → ℂ := fun j ↦ -xCoord (u_swap j)
  let x' : Fin (N + 1) → ℂ := fun j ↦ -xCoord (u' (σ j))
  let y : ℂ := xCoord z; let a : ℂ := cexp (2 * π * I * α * (τ : ℂ))
  have hx_ne : ∀ j : Fin (N + 1), x j ≠ 0 := fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _)
  have hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries (qParam τ) (x j) ≠ 0 :=
    fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu (σ j))
  have hx'_upd : x' = Function.update (Function.update x 0 (x 0 * y⁻¹)) iN (x iN * y) := by
    ext j; dsimp only [x', x, y, u', u_swap, Function.comp_apply]; by_cases hjN : j = iN
    · subst hjN; rw [Function.update_self, hσiN, Function.update_self, xCoord_def, xCoord_def,
        xCoord_def, mul_add, Complex.exp_add]; ring
    · rw [Function.update_of_ne hjN]; by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self, hσ0, Function.update_of_ne h10.symm,
          Function.update_self, xCoord_def, xCoord_def, xCoord_def, mul_sub, Complex.exp_sub,
          div_eq_mul_inv]; ring
      · rw [Function.update_of_ne hj0,
          Function.update_of_ne fun h ↦ hjN (σ.injective (h.trans hσiN.symm)),
          Function.update_of_ne fun h ↦ hj0 (σ.injective (h.trans hσ0.symm))]
  have hyx0 : y / x 0 = -xCoord (z - u 0) := by
    dsimp only [y, x]; rw [hu_swap0, xCoord_def, xCoord_def, xCoord_def, mul_sub, Complex.exp_sub]
    ring
  have hxNy : x iN * y = -xCoord (z + u i₁) := by
    dsimp only [x, y]; rw [hu_swapiN]
    rw [xCoord_def, xCoord_def, xCoord_def, mul_add, Complex.exp_add]; ring
  have hxNy0 : -((x iN * y) / x 0) = -xCoord (z - u 0 + u i₁) := by
    dsimp only [x, y]; rw [hu_swapiN, hu_swap0, xCoord_def, xCoord_def, xCoord_def, xCoord_def,
      show 2 * π * I * (z - u 0 + u i₁) =
        2 * π * I * z - 2 * π * I * u 0 + 2 * π * I * u i₁ by ring,
      Complex.exp_add, Complex.exp_sub]; ring
  have hf_perm1 : fMulti (fun j ↦ -xCoord (u j)) a (qParam τ) = fMulti x a (qParam τ) :=
    (fMulti_perm hN _ a (norm_qParam_lt_one τ) (qParam_ne_zero τ)
      (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _))
      (fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu j)) σ).symm
  have hf_perm2 : fMulti (fun j ↦ -xCoord (u' j)) a (qParam τ) = fMulti x' a (qParam τ) :=
    (fMulti_perm hN _ a (norm_qParam_lt_one τ) (qParam_ne_zero τ)
      (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _))
      (fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu'_notMem j)) σ).symm
  have hf_sub := fMulti_sub_shift_cleared hN x y a (norm_qParam_lt_one τ) (qParam_ne_zero τ)
    (xCoord_ne_zero z) hx_ne hθx (by rw [hyx0]; exact qThetaSeries_neg_xCoord_ne_zero hzu0)
    (by rw [hxNy]; exact qThetaSeries_neg_xCoord_ne_zero hzu1)
  rw [← hx'_upd] at hf_sub
  rw [multiGenMu_eq_fMulti, multiGenMu_eq_fMulti, sumVec_update_sub_add u h10.symm z,
    ← mul_sub, hf_perm1, hf_perm2, hf_sub]
  have hθ_prod : (∏ j : Fin (N + 1), QCalculus.qThetaSeries (qParam τ) (x j)) =
      I ^ (N + 1) * cexp (π * I * sumVec u - ((N : ℂ) + 1) * (π * I * (τ : ℂ) / 4)) *
        ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j) := by
    dsimp only [x, u_swap, Function.comp_apply]
    rw [Equiv.prod_comp σ fun j ↦ QCalculus.qThetaSeries (qParam τ) (-xCoord (u j))]
    simp_rw [qThetaSeries_neg_xCoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← Complex.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← sumVec_def]; push_cast; rfl
  have hpre :
      I ^ N * cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) *
          (TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 *
              TauCeti.qPochhammerInf a (qParam τ) *
              QCalculus.qThetaSeries (qParam τ) (-y) *
              QCalculus.qThetaSeries (qParam τ) (-((x iN * y) / x 0)) /
            (QCalculus.qThetaSeries (qParam τ) (y / x 0) *
              QCalculus.qThetaSeries (qParam τ) (x iN * y) *
              ∏ j : Fin (N + 1), QCalculus.qThetaSeries (qParam τ) (x j))) =
        -I * cexp (π * I * (α - 1) * sumVec u + π * I * (τ : ℂ) / 4) *
            TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 *
            TauCeti.qPochhammerInf a (qParam τ) * τ.jacobiOddTheta z *
            τ.jacobiOddTheta (z - u 0 + u i₁) /
          (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u i₁) *
            ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) := by
    rw [hyx0, hxNy0, hxNy, show -y = -xCoord z from rfl, qThetaSeries_neg_xCoord,
      qThetaSeries_neg_xCoord, qThetaSeries_neg_xCoord, qThetaSeries_neg_xCoord, hθ_prod]
    set E0 := cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)
    set E1 := cexp (π * I * z - π * I * (τ : ℂ) / 4)
    set E2 := cexp (π * I * (z - u 0 + u i₁) - π * I * (τ : ℂ) / 4)
    set E3 := cexp (π * I * (z - u 0) - π * I * (τ : ℂ) / 4)
    set E4 := cexp (π * I * (z + u i₁) - π * I * (τ : ℂ) / 4)
    set E5 := cexp (π * I * sumVec u - ((N : ℂ) + 1) * (π * I * (τ : ℂ) / 4))
    have hI : I ^ N * (I * I) / (I * I * I ^ (N + 1)) = -I := by
      rw [pow_succ]; field_simp [pow_ne_zero N I_ne_zero, I_ne_zero]; rw [I_sq, neg_neg]
    have hexp : E0 * (E1 * E2) / (E3 * E4 * E5) =
        cexp (π * I * (α - 1) * sumVec u + π * I * (τ : ℂ) / 4) := by
      dsimp only [E0, E1, E2, E3, E4, E5]
      simp_rw [← Complex.exp_add]; rw [← Complex.exp_sub]; congr 1; ring
    have halg : ∀ a0 b0 c0 e0 e1 e2 e3 e4 e5 q jz j01 j0 j1 jp : ℂ,
        a0 * e0 * (q * (b0 * e1 * jz) * (b0 * e2 * j01) /
            ((b0 * e3 * j0) * (b0 * e4 * j1) * (c0 * e5 * jp))) =
          (a0 * (b0 * b0) / (b0 * b0 * c0)) * (e0 * (e1 * e2) / (e3 * e4 * e5)) *
            (q * jz * j01 / (j0 * j1 * jp)) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [mul_assoc (I ^ N),
      show cexp (π * I * α * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) = E0 from rfl,
      halg (I ^ N) I (I ^ (N + 1)) E0 E1 E2 E3 E4 E5, hI, hexp]; ring
  let e_n : (Fin (N - 1) → ℤ) ≃ (Fin (N - 1) → ℤ) :=
    { toFun := fun n ↦ n ∘ (midPermEquiv N).symm, invFun := fun n ↦ n ∘ midPermEquiv N
      left_inv := fun n ↦ by ext k; simp, right_inv := fun n ↦ by ext k; simp }
  rw [← mul_assoc, hpre]; congr 1; rw [← e_n.tsum_eq]; refine tsum_congr fun n ↦ ?_
  dsimp only [e_n, Equiv.coe_fn_mk]
  have hsq_eq : ∑ j : Fin (N - 1), (n ∘ (midPermEquiv N).symm) j ^ 2 =
      ∑ k : Fin (N - 1), n k ^ 2 := Equiv.sum_comp (midPermEquiv N).symm (fun j ↦ n j ^ 2)
  have hint_eq : intSum (n ∘ (midPermEquiv N).symm) = intSum n := by
    rw [intSum_def, intSum_def]; exact Equiv.sum_comp (midPermEquiv N).symm n
  have hx0N : x 0 * x iN = cexp (2 * π * I * (u 0 + u i₁)) := by
    dsimp only [x]; rw [hu_swap0, hu_swapiN, xCoord_def, xCoord_def, mul_add, Complex.exp_add]
    ring
  have hprod_eq :
      (∏ j : Fin (N - 1),
          (-(x 0 * x iN / x ⟨j.1 + 1, by omega⟩)) ^ (n ∘ (midPermEquiv N).symm) j) =
        ∏ k : Fin (N - 1), cexp (2 * π * I * (n k : ℂ) * vVec hN u k) := by
    rw [← (midPermEquiv N).prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hidx : x ⟨(midPermEquiv N k).1 + 1, by omega⟩ = -xCoord (u ⟨k.1 + 2, by omega⟩) := by
      dsimp only [x, u_swap, Function.comp_apply]; rw [midPermEquiv_spec hN k]
    rw [hidx, hx0N, div_neg, neg_neg, xCoord_def, ← Complex.exp_sub,
      ← Complex.exp_int_mul, vVec_apply]; congr 1; ring
  rw [hsq_eq, hint_eq, hprod_eq,
    show x 0 * qParam τ ^ intSum n * x iN = (x 0 * x iN) * qParam τ ^ intSum n by ring, hx0N]

/-- Theorem 1 (`thm: mul mua`, (1.21), `main.tex:475-485`): translation difference identity for
$\hat{\mu}_N(u_0, \dots, u_N; \alpha; \tau)$ under $u_0 \mapsto u_0 - z$,
$u_1 \mapsto u_1 + z$. -/
theorem multiGenMu_sub_add {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z α : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (hzu0 : z - u 0 ∉ τ.periodPair.lattice)
    (hzu1 : z + u ⟨1, by omega⟩ ∉ τ.periodPair.lattice)
    (hqa : TauCeti.qPochhammerInf (cexp (2 * π * I * (1 - α) * (τ : ℂ))) (qParam τ) ≠ 0) :
    multiGenMu u α τ -
        multiGenMu (Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩
          (u ⟨1, by omega⟩ + z)) α τ =
      (cexp (π * I * (α - 1) * sumVec u + π * I * α * (τ : ℂ)) *
          τ.jacobiOddTheta (α * (τ : ℂ)) * τ.jacobiOddTheta z *
          τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) *
          TauCeti.qPochhammerInf (qParam τ) (qParam τ) /
        (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
          (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) *
          TauCeti.qPochhammerInf (cexp (2 * π * I * (1 - α) * (τ : ℂ))) (qParam τ))) *
        ∑' n : Fin (N - 1) → ℤ,
          qParam τ ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) *
            (∏ j : Fin (N - 1), cexp (2 * π * I * (n j : ℂ) * vVec hN u j)) *
            QCalculus.basicHypergeom ![cexp (2 * π * I * (1 - α) * (τ : ℂ))] ![0] (qParam τ)
              (cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩ + α * (τ : ℂ))) *
                qParam τ ^ intSum n) := by
  rw [multiGenMu_sub_add_cleared hN u z α τ hu hzu0 hzu1]
  let a : ℂ := cexp (2 * π * I * α * (τ : ℂ))
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hqa_eq : qParam τ / a = cexp (2 * π * I * (1 - α) * (τ : ℂ)) := by
    dsimp only [a]; rw [qParam_def, ← Complex.exp_sub]; congr 1; ring
  have hθa : QCalculus.qThetaSeries (qParam τ) (-a) =
      I * cexp (π * I * α * (τ : ℂ) - π * I * (τ : ℂ) / 4) *
        τ.jacobiOddTheta (α * (τ : ℂ)) := by
    simpa [a, xCoord_def, mul_assoc] using qThetaSeries_neg_xCoord τ (α * (τ : ℂ))
  have htriple := QCalculus.qThetaSeries_eq_tripleProduct (norm_qParam_lt_one τ)
    (neg_ne_zero.mpr ha)
  rw [neg_neg, show -qParam τ / -a = qParam τ / a by field_simp [ha], hqa_eq, hθa] at htriple
  set Q1 := TauCeti.qPochhammerInf (cexp (2 * π * I * (1 - α) * (τ : ℂ))) (qParam τ)
  have hpoch_mul :
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 * TauCeti.qPochhammerInf a (qParam τ) *
          Q1 = I * cexp (π * I * α * (τ : ℂ) - π * I * (τ : ℂ) / 4) *
        τ.jacobiOddTheta (α * (τ : ℂ)) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) := by
    linear_combination -TauCeti.qPochhammerInf (qParam τ) (qParam τ) * htriple
  have hser : ∀ n : Fin (N - 1) → ℤ,
      (∑' m : ℕ, (f1SubShiftCoeff a (qParam τ) m / TauCeti.qPochhammer (qParam τ) (qParam τ) m) *
          (cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩)) * qParam τ ^ intSum n) ^ m) =
        QCalculus.basicHypergeom ![cexp (2 * π * I * (1 - α) * (τ : ℂ))] ![0] (qParam τ)
          (cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩ + α * (τ : ℂ))) * qParam τ ^ intSum n) := by
    intro n; rw [← hqa_eq, QCalculus.basicHypergeom_def]; refine tsum_congr fun m ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one]
    rw [show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) by norm_num, zpow_one,
      ← f1SubShiftCoeff_eq_qPochhammer ha (qParam_ne_zero τ) m,
      show cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩ + α * (τ : ℂ))) * qParam τ ^ intSum n =
        a * (cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩)) * qParam τ ^ intSum n) by
          dsimp only [a]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring,
      mul_pow]; ring
  dsimp only [a] at hser; simp_rw [hser, mul_right_comm _ _ (QCalculus.basicHypergeom _ _ _ _)]
  congr 1
  have hexp : cexp (π * I * (α - 1) * sumVec u + π * I * (τ : ℂ) / 4) *
      cexp (π * I * α * (τ : ℂ) - π * I * (τ : ℂ) / 4) =
      cexp (π * I * (α - 1) * sumVec u + π * I * α * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  set D := τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
    ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)
  have hD : D ≠ 0 := mul_ne_zero
    (mul_ne_zero (jacobiOddTheta_ne_zero hzu0) (jacobiOddTheta_ne_zero hzu1))
    (prod_jacobiOddTheta_ne_zero hu)
  rw [show cexp (2 * π * I * α * (τ : ℂ)) = a from rfl,
    show τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
      (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) * Q1 = D * Q1 by rfl,
    div_eq_div_iff hD (mul_ne_zero hD hqa)]
  set J := τ.jacobiOddTheta z * τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩)
  calc _ = -I * cexp (π * I * (α - 1) * sumVec u + π * I * (τ : ℂ) / 4) *
          (TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 *
            TauCeti.qPochhammerInf a (qParam τ) * Q1) * J * D := by ring
    _ = (-I * I) * (cexp (π * I * (α - 1) * sumVec u + π * I * (τ : ℂ) / 4) *
            cexp (π * I * α * (τ : ℂ) - π * I * (τ : ℂ) / 4)) *
          τ.jacobiOddTheta (α * (τ : ℂ)) * J *
          TauCeti.qPochhammerInf (qParam τ) (qParam τ) * D := by rw [hpoch_mul]; ring
    _ = _ := by rw [neg_mul, I_mul_I, neg_neg, hexp]; ring

/-- Theorem 1 (`thm: mul mua`, (1.22), `main.tex:487-489`): full permutation symmetry of
$\hat{\mu}_N(u_0, \dots, u_N; \alpha; \tau)$ under $\sigma \in \mathfrak{S}_{N+1}$. -/
theorem multiGenMu_perm {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (σ : Equiv.Perm (Fin (N + 1))) :
    multiGenMu (u ∘ σ) α τ = multiGenMu u α τ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show σ = 1 from Equiv.ext fun j ↦ Fin.ext (by omega)]; rfl
  · rw [multiGenMu_eq_fMulti, multiGenMu_eq_fMulti,
      show sumVec (u ∘ σ) = sumVec u by rw [sumVec_def, sumVec_def]; exact Equiv.sum_comp σ u]
    congr 1
    exact fMulti_perm hN (fun j ↦ -xCoord (u j)) (cexp (2 * π * I * α * (τ : ℂ)))
      (norm_qParam_lt_one τ) (qParam_ne_zero τ) (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _))
      (fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu j)) σ

/-- Theorem 1 (`thm: mul mua`, (1.23), `main.tex:492-497`): inversion symmetry relating
$\hat{\mu}_N(-\alpha \tau - u; \alpha + 1; \tau)$ and $\hat{\mu}_N(u; \alpha + 1; \tau)$. -/
theorem multiGenMu_neg_alpha_shift {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (huα : ∀ j : Fin (N + 1), u j + α * (τ : ℂ) ∉ τ.periodPair.lattice) :
    cexp (2 * π * I * α * sumVec u) * cexp (π * I * α ^ 2 * ((N : ℂ) + 1) * (τ : ℂ)) *
        multiGenMu (fun j ↦ -α * (τ : ℂ) - u j) (α + 1) τ =
      ((-1 : ℂ) ^ (N + 1) * (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) /
        (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j + α * (τ : ℂ)))) *
        multiGenMu u (α + 1) τ := by
  let x : Fin (N + 1) → ℂ := fun j ↦ -xCoord (u j)
  let a : ℂ := cexp (2 * π * I * (α + 1) * (τ : ℂ))
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hx_ne : ∀ j : Fin (N + 1), x j ≠ 0 := fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _)
  have hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries (qParam τ) (x j) ≠ 0 :=
    fun j ↦ qThetaSeries_neg_xCoord_ne_zero (hu j)
  have ha_mul : ∀ j : Fin (N + 1), a * x j = -xCoord (u j + α * (τ : ℂ) + (τ : ℂ)) := fun j ↦ by
    dsimp only [a, x]; rw [xCoord_def, xCoord_def, mul_neg, ← Complex.exp_add]; congr 2; ring
  have hθax : ∀ j : Fin (N + 1), QCalculus.qThetaSeries (qParam τ) (a * x j) ≠ 0 := fun j ↦ by
    rw [ha_mul j]; exact qThetaSeries_neg_xCoord_ne_zero
      (by simpa only [Int.cast_one, one_mul] using notMem_lattice_add_int_mul_tau (huα j) 1)
  have hinv :
      fMulti x a (qParam τ) =
        (∏ j : Fin (N + 1),
            QCalculus.qThetaSeries (qParam τ) (a * x j) /
              QCalculus.qThetaSeries (qParam τ) (x j)) *
          fMulti (fun j ↦ qParam τ / (a * x j)) a (qParam τ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact fMulti_zero_inversion x a (norm_qParam_lt_one τ) ha (hx_ne 0) (hθx 0) (hθax 0)
    · exact fMulti_inversion hN x a (norm_qParam_lt_one τ) (qParam_ne_zero τ) ha hx_ne hθx hθax
  have hy_eq : (fun j : Fin (N + 1) ↦ qParam τ / (a * x j)) =
      fun j ↦ -xCoord (-α * (τ : ℂ) - u j) := by
    ext j; dsimp only [a, x]
    rw [qParam_def, xCoord_def, xCoord_def, mul_neg, div_neg, ← Complex.exp_add,
      ← Complex.exp_sub]; congr 2; ring
  have hprod_ratio :
      (∏ j : Fin (N + 1),
          QCalculus.qThetaSeries (qParam τ) (a * x j) / QCalculus.qThetaSeries (qParam τ) (x j)) =
        (-1 : ℂ) ^ (N + 1) *
          cexp (-π * I * ((N : ℂ) + 1) * α * (τ : ℂ) - 2 * π * I * sumVec u) *
          (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j + α * (τ : ℂ))) /
          (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) := by
    have hterm : ∀ j : Fin (N + 1),
        QCalculus.qThetaSeries (qParam τ) (a * x j) / QCalculus.qThetaSeries (qParam τ) (x j) =
          (-1 : ℂ) * (cexp (-π * I * α * (τ : ℂ) - 2 * π * I * u j) *
            (τ.jacobiOddTheta (u j + α * (τ : ℂ)) / τ.jacobiOddTheta (u j))) := fun j ↦ by
      rw [ha_mul j, show x j = -xCoord (u j) from rfl, qThetaSeries_neg_xCoord,
        qThetaSeries_neg_xCoord, UpperHalfPlane.jacobiOddTheta_add_tau]
      set E1 := cexp (π * I * (u j + α * (τ : ℂ) + (τ : ℂ)) - π * I * (τ : ℂ) / 4)
      set E2 := cexp (-π * I * (τ : ℂ) - 2 * π * I * (u j + α * (τ : ℂ)))
      set E3 := cexp (π * I * u j - π * I * (τ : ℂ) / 4)
      have hexp : E1 * E2 / E3 = cexp (-π * I * α * (τ : ℂ) - 2 * π * I * u j) := by
        dsimp only [E1, E2, E3]; rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
      rw [← hexp]; field_simp [I_ne_zero, Complex.exp_ne_zero _, jacobiOddTheta_ne_zero (hu j)]
    have hexp_sum :
        (∏ j : Fin (N + 1), cexp (-π * I * α * (τ : ℂ) - 2 * π * I * u j)) =
          cexp (-π * I * ((N : ℂ) + 1) * α * (τ : ℂ) - 2 * π * I * sumVec u) := by
      rw [← Complex.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← sumVec_def]; congr 1; push_cast; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_fin, hexp_sum]; ring
  rw [hy_eq, hprod_ratio] at hinv
  have hf_solve :
      fMulti (fun j ↦ -xCoord (-α * (τ : ℂ) - u j)) a (qParam τ) =
        (-1 : ℂ) ^ (N + 1) *
          cexp (π * I * ((N : ℂ) + 1) * α * (τ : ℂ) + 2 * π * I * sumVec u) *
          ((∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) /
            (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j + α * (τ : ℂ)))) *
          fMulti x a (qParam τ) := by
    set E := cexp (-π * I * ((N : ℂ) + 1) * α * (τ : ℂ) - 2 * π * I * sumVec u)
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    have hE_inv : E⁻¹ = cexp (π * I * ((N : ℂ) + 1) * α * (τ : ℂ) + 2 * π * I * sumVec u) := by
      dsimp only [E]; rw [← Complex.exp_neg]; congr 1; ring
    have hdiv : fMulti (fun j ↦ -xCoord (-α * (τ : ℂ) - u j)) a (qParam τ) =
        ((∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) / ((-1 : ℂ) ^ (N + 1) * E *
          ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j + α * (τ : ℂ)))) *
          fMulti x a (qParam τ) := by
      rw [hinv]; field_simp [prod_jacobiOddTheta_ne_zero hu, prod_jacobiOddTheta_ne_zero huα,
        hE, pow_ne_zero (N + 1) (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [hdiv, div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow, inv_neg_one, hE_inv]; ring
  have hsum_neg : sumVec (fun j ↦ -α * (τ : ℂ) - u j) =
      -((N : ℂ) + 1) * α * (τ : ℂ) - sumVec u := by
    rw [sumVec_def, sumVec_def]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Finset.sum_neg_distrib]; push_cast; ring
  have hexp_all :
      cexp (2 * π * I * α * sumVec u) * cexp (π * I * α ^ 2 * ((N : ℂ) + 1) * (τ : ℂ)) *
          cexp (π * I * (α + 1) * (-((N : ℂ) + 1) * α * (τ : ℂ) - sumVec u)) *
          cexp (π * I * ((N : ℂ) + 1) * α * (τ : ℂ) + 2 * π * I * sumVec u) =
        cexp (π * I * (α + 1) * sumVec u) := by
    simp_rw [← Complex.exp_add]; congr 1; ring
  rw [multiGenMu_eq_fMulti, multiGenMu_eq_fMulti, hsum_neg,
    show cexp (2 * π * I * (α + 1) * (τ : ℂ)) = a from rfl,
    show (fun j ↦ -xCoord (u j)) = x from rfl, hf_solve]
  linear_combination ((-1 : ℂ) ^ (N + 1) * (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) /
      (∏ j : Fin (N + 1), τ.jacobiOddTheta (u j + α * (τ : ℂ)))) *
    (I ^ N * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) * fMulti x a (qParam τ)) * hexp_all

/-! ### 2. Corollary 1: Identities for $\mu_N$ (`main.tex:514-557`, (1.24)--(1.30)) -/

/-- Corollary 1 (`prop: muN`, (1.24), `main.tex:520-522`): shift of $u_0$ by $1$ negates
$\mu_N$, proved directly from `multiMu_def` for all $N \in \mathbb{N}$ and $u$. -/
theorem multiMu_add_one {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMu (Function.update u 0 (u 0 + 1)) τ = -multiMu u τ := by
  rw [multiMu_def, multiMu_def, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
  have hexp : cexp (π * I * (u 0 + 1)) = -cexp (π * I * u 0) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hprod :
      (∏ j : Fin N, ((-1 : ℂ) ^ (n j) *
          cexp (-2 * π * I * (n j : ℂ) * Function.update u 0 (u 0 + 1) (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) /
          τ.jacobiOddTheta (Function.update u 0 (u 0 + 1) (Fin.succ j)))) =
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero j)]
  rw [Function.update_self, xCoord_add_one, hexp, hprod]; ring

/-- Corollary 1 (`prop: muN`, (1.25), `main.tex:525-527`): $N$-fold $\tau$-shift relation
$\mu_N(u_0 + N\tau, u_1, \dots, u_N; \tau) =
(-1)^N e^{2\pi i u} q^{N/2} \mu_N(u; \tau) + i^N e^{\pi i u} q^{3N/8}$, valid for all
$N \in \mathbb{N}$. -/
theorem multiMu_add_N_tau {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice)
    (huj : ∀ j : Fin N, u (Fin.succ j) ∉ τ.periodPair.lattice) :
    multiMu (Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))) τ =
      (-1 : ℂ) ^ N * cexp (2 * π * I * sumVec u) * cexp (π * I * (N : ℂ) * (τ : ℂ)) *
          multiMu u τ +
        I ^ N * cexp (π * I * sumVec u) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) := by
  let u' := Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))
  have hu'0 : u' 0 ∉ τ.periodPair.lattice := by
    dsimp only [u']; rw [Function.update_self]
    exact_mod_cast notMem_lattice_add_int_mul_tau hu0 (N : ℤ)
  let x : Fin (N + 1) → ℂ := fun j ↦ -xCoord (u j)
  have hf := fMulti_q_shift_N x (norm_qParam_lt_one τ) (qParam_ne_zero τ)
    (fun k ↦ by simpa [x] using xCoord_mul_qParam_zpow_ne_one hu0 k)
    (fun j ↦ neg_ne_zero.mpr (xCoord_ne_zero _))
    (fun j ↦ qThetaSeries_neg_xCoord_ne_zero (huj j))
  have hx' : (fun j : Fin (N + 1) ↦ -xCoord (u' j)) =
      Function.update x 0 (x 0 * qParam τ ^ N) := by
    simpa [x, neg_mul] using neg_xCoord_update_add_nat_tau u 0 N τ
  have hprod : -prodX x = (-1 : ℂ) ^ N * cexp (2 * π * I * sumVec u) := by
    rw [prodX_neg_xCoord, pow_succ]; ring
  set E_mid := cexp (π * I * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)
  have hexp1 : cexp (π * I * (sumVec u + (N : ℂ) * (τ : ℂ))) *
      cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) = cexp (π * I * (N : ℂ) * (τ : ℂ)) * E_mid := by
    dsimp only [E_mid]; simp_rw [← Complex.exp_add]; congr 1; ring
  have hexp2 : cexp (π * I * (N : ℂ) * (τ : ℂ)) * E_mid =
      cexp (π * I * sumVec u) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) := by
    dsimp only [E_mid]; simp_rw [← Complex.exp_add]; congr 1; ring
  rw [← multiGenMu_one u' τ hu'0, ← multiGenMu_one u τ hu0, multiGenMu_eq_fMulti,
    multiGenMu_eq_fMulti, show cexp (2 * π * I * (1 : ℂ) * (τ : ℂ)) = qParam τ by
      rw [mul_one, qParam_def], hx', sumVec_update_add, hf]
  rw [show (fun j ↦ -xCoord (u j)) = x from rfl]; simp_rw [mul_one]
  have hlhs : I ^ N * cexp (π * I * (sumVec u + (N : ℂ) * (τ : ℂ))) *
      cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) =
      I ^ N * (cexp (π * I * (N : ℂ) * (τ : ℂ)) * E_mid) := by rw [mul_assoc, hexp1]
  rw [hlhs, mul_add, mul_one]; nth_rw 2 [hexp2]
  linear_combination (I ^ N * (cexp (π * I * (N : ℂ) * (τ : ℂ)) * E_mid) *
    fMulti x (qParam τ) (qParam τ)) * hprod

/-- Corollary 1 (`prop: muN`, unnumbered (1.26), `main.tex:529-530`): factorized
$q$-difference equation $[T_{x_0} - q^{1/2}][T_{x_0}^N - (-1)^N X_N q^{N/2}] \mu_N = 0$. -/
theorem multiMu_factorized_qdiff {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice)
    (huj : ∀ j : Fin N, u (Fin.succ j) ∉ τ.periodPair.lattice) :
    (multiMu (Function.update u 0 (u 0 + ((N : ℂ) + 1) * (τ : ℂ))) τ -
        (-1 : ℂ) ^ N * cexp (2 * π * I * sumVec (Function.update u 0 (u 0 + (τ : ℂ)))) *
          cexp (π * I * (N : ℂ) * (τ : ℂ)) *
          multiMu (Function.update u 0 (u 0 + (τ : ℂ))) τ) -
      cexp (π * I * (τ : ℂ)) *
        (multiMu (Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))) τ -
          (-1 : ℂ) ^ N * cexp (2 * π * I * sumVec u) * cexp (π * I * (N : ℂ) * (τ : ℂ)) *
            multiMu u τ) = 0 := by
  let u₁ := Function.update u 0 (u 0 + (τ : ℂ))
  have hu₁0 : u₁ 0 ∉ τ.periodPair.lattice := by
    dsimp only [u₁]; rw [Function.update_self]; simpa using notMem_lattice_add_int_mul_tau hu0 1
  have hu₁j : ∀ j : Fin N, u₁ (Fin.succ j) ∉ τ.periodPair.lattice := fun j ↦ by
    dsimp only [u₁]; rw [Function.update_of_ne (Fin.succ_ne_zero j)]; exact huj j
  have h1 := multiMu_add_N_tau u₁ τ hu₁0 hu₁j
  have h0 := multiMu_add_N_tau u τ hu0 huj
  have hupd : Function.update u₁ 0 (u₁ 0 + (N : ℂ) * (τ : ℂ)) =
      Function.update u 0 (u 0 + ((N : ℂ) + 1) * (τ : ℂ)) := by
    ext j; rw [update_add_apply]; dsimp only [u₁]; rw [update_add_apply, update_add_apply]
    split_ifs <;> ring
  rw [hupd] at h1
  have hexp :
      cexp (π * I * (sumVec u + (τ : ℂ))) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) =
        cexp (π * I * (τ : ℂ)) *
          (cexp (π * I * sumVec u) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4)) := by
    simp_rw [← Complex.exp_add]; congr 1; ring
  rw [show Function.update u 0 (u 0 + (τ : ℂ)) = u₁ from rfl, h1, h0, sumVec_update_add]
  linear_combination I ^ N * hexp

/-- Corollary 1 (`prop: muN`, (1.27), `main.tex:533-535`): invariance of $\mu_N$ under
simultaneously shifting distinct coordinates $u_r \mapsto u_r + \tau$ and
$u_s \mapsto u_s - \tau$. -/
theorem multiMu_add_sub_tau {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    {r s : Fin (N + 1)} (hrs : r ≠ s) :
    multiMu (Function.update (Function.update u r (u r + (τ : ℂ))) s (u s - (τ : ℂ))) τ =
      multiMu u τ := by
  let v : Fin (N + 1) → ℂ := Function.update u s (u s - (τ : ℂ))
  have hv : ∀ j : Fin (N + 1), v j ∉ τ.periodPair.lattice := fun j ↦ by
    dsimp only [v]; by_cases hjs : j = s
    · subst hjs; rw [Function.update_self]; simpa using notMem_lattice_sub_int_mul_tau (hu j) 1
    · rw [Function.update_of_ne hjs]; exact hu j
  have hvs : Function.update v s (v s + (τ : ℂ)) = u := by
    ext j; dsimp only [v]; by_cases hjs : j = s <;> simp [hjs]
  have hvr : Function.update v r (v r + (τ : ℂ)) =
      Function.update (Function.update u r (u r + (τ : ℂ))) s (u s - (τ : ℂ)) := by
    dsimp only [v]; rw [Function.update_of_ne hrs, Function.update_comm hrs.symm]
  have hvr0 : Function.update v r (v r + (τ : ℂ)) 0 ∉ τ.periodPair.lattice := by
    by_cases hr0 : r = 0
    · rw [← hr0, Function.update_self]; simpa using notMem_lattice_add_int_mul_tau (hv r) 1
    · rw [Function.update_of_ne (Ne.symm hr0)]; exact hv 0
  have hswap := multiGenMu_add_tau_swap v 1 τ hv r s
  rw [hvs, hvr] at hswap; rw [hvr] at hvr0
  rw [← multiGenMu_one _ τ hvr0, ← multiGenMu_one u τ (hu 0)]; exact hswap

/-- Corollary 1 (`prop: muN`, (1.28), `main.tex:538-539`): parity symmetry
$\mu_N(-u_0, \dots, -u_N; \tau) = (-1)^{N+1} \mu_N(u_0, \dots, u_N; \tau)$, valid for all
$N \in \mathbb{N}$ and $u$. -/
theorem multiMu_neg {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMu (-u) τ = (-1 : ℂ) ^ (N + 1) * multiMu u τ := by
  rw [multiMu_def, multiMu_def, ← tsum_mul_left, ← (Equiv.neg (Fin N → ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_; simp only [Equiv.neg_apply, Pi.neg_apply]
  have hint_neg : intSum (-n) = -intSum n := by
    simp only [intSum_def, Pi.neg_apply, Finset.sum_neg_distrib]
  set w : ℂ := xCoord (u 0) * qParam τ ^ intSum n
  have hw0 : w ≠ 0 := mul_ne_zero (xCoord_ne_zero _) (zpow_ne_zero _ (qParam_ne_zero τ))
  have hxneg : xCoord (-u 0) * qParam τ ^ intSum (-n) = w⁻¹ := by
    dsimp only [w]
    rw [hint_neg, _root_.zpow_neg, mul_inv, xCoord_def, xCoord_def, mul_neg, Complex.exp_neg]
  have hfront :
      cexp (π * I * (-u 0)) / (1 - xCoord (-u 0) * qParam τ ^ intSum (-n)) =
        -(cexp (π * I * u 0) / (1 - w)) * qParam τ ^ intSum n := by
    have hexp_u0 : cexp (π * I * (-u 0)) = cexp (π * I * u 0) * (xCoord (u 0))⁻¹ := by
      rw [xCoord_def, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have hx_eq : xCoord (u 0) = w / qParam τ ^ intSum n := by
      dsimp only [w]; field_simp [zpow_ne_zero (intSum n) (qParam_ne_zero τ)]
    rw [hxneg, hexp_u0, hx_eq]
    by_cases h1w : 1 - w = 0
    · rw [(sub_eq_zero.mp h1w).symm]; simp
    · have hw1' : w - 1 ≠ 0 := fun h ↦ h1w (by linear_combination -h)
      have h1winv : 1 - w⁻¹ ≠ 0 := fun h ↦ h1w <| by
        rw [sub_eq_zero] at h ⊢; exact (inv_eq_one.mp h.symm).symm
      field_simp [hw0, h1w, hw1', h1winv, zpow_ne_zero (intSum n) (qParam_ne_zero τ)]; ring
  have hq_cancel : qParam τ ^ intSum n * ∏ j : Fin N, qParam τ ^ (-n j) = 1 := by
    have hprod : (∏ j : Fin N, qParam τ ^ (-n j)) = qParam τ ^ (-intSum n) := by
      rw [intSum_def, ← Finset.sum_neg_distrib]; clear hfront
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ (qParam_ne_zero τ)]
    rw [hprod, ← zpow_add₀ (qParam_ne_zero τ), add_neg_cancel, zpow_zero]
  have htail :
      (∏ j : Fin N, ((-1 : ℂ) ^ (-n j) *
          cexp (-2 * π * I * -(n j : ℂ) * (-u (Fin.succ j))) *
          qParam τ ^ ((-n j) * (-n j + 1) / 2) / τ.jacobiOddTheta (-u (Fin.succ j)))) =
        (-1 : ℂ) ^ N * (∏ j : Fin N, qParam τ ^ (-n j)) *
          ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
            qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
    rw [show (-1 : ℂ) ^ N = ∏ _ : Fin N, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpow1 : (-1 : ℂ) ^ (-n j) = (-1 : ℂ) ^ (n j) := by
      rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg_one]
    have hqpow : qParam τ ^ ((-n j) * (-n j + 1) / 2) =
        qParam τ ^ (-n j) * qParam τ ^ (n j * (n j + 1) / 2) := by
      rw [← zpow_add₀ (qParam_ne_zero τ)]; congr 1
      rw [show n j * (n j + 1) = (-n j) * (-n j + 1) + 2 * n j by ring,
        Int.add_mul_ediv_left _ _ (by norm_num)]; ring
    rw [UpperHalfPlane.jacobiOddTheta_neg, hpow1, hqpow,
      show -2 * π * I * -(n j : ℂ) * -u (Fin.succ j) =
        -2 * π * I * (n j : ℂ) * u (Fin.succ j) by ring, div_neg]; ring
  simp_rw [Int.cast_neg]; rw [hfront, htail]
  linear_combination -((-1 : ℂ) ^ N * (cexp (π * I * u 0) / (1 - w)) *
    ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
      qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))) * hq_cancel

/-- Corollary 1 (`prop: muN`, (1.29), `main.tex:542-544`): full permutation symmetry of
$\mu_N(u_0, \dots, u_N; \tau)$ under $\sigma \in \mathfrak{S}_{N+1}$. -/
theorem multiMu_perm {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (σ : Equiv.Perm (Fin (N + 1))) :
    multiMu (u ∘ σ) τ = multiMu u τ := by
  rw [← multiGenMu_one (u ∘ σ) τ (hu (σ 0)), ← multiGenMu_one u τ (hu 0)]
  exact multiGenMu_perm u 1 τ hu σ

/-- Corollary 1 (`prop: muN`, (1.30), `main.tex:546-551`): translation identity for
$\mu_N(u_0 - z, u_1 + z, u_2, \dots, u_N; \tau)$ in terms of $\eta(\tau)^3$ and
$\theta_{\widehat{S}}(v; \tau)$. -/
theorem multiMu_sub_add {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (hzu0 : z - u 0 ∉ τ.periodPair.lattice)
    (hzu1 : z + u ⟨1, by omega⟩ ∉ τ.periodPair.lattice) :
    multiMu (Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩
        (u ⟨1, by omega⟩ + z)) τ =
      multiMu u τ +
        (I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
            τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) /
          (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
            ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) *
          ModularForm.matrixTheta (sHat N) (vVec hN u) τ := by
  let u' := Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩ (u ⟨1, by omega⟩ + z)
  have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
  have hu'0 : u' 0 ∉ τ.periodPair.lattice := by
    dsimp only [u']; rw [Function.update_of_ne h10.symm, Function.update_self]
    exact notMem_lattice_sub_left hzu0
  have h := multiGenMu_sub_add_cleared hN u z 1 τ hu hzu0 hzu1
  rw [multiGenMu_one u τ (hu 0), multiGenMu_one u' τ hu'0] at h; simp_rw [mul_one] at h
  have hser : ∀ n : Fin (N - 1) → ℤ,
      (∑' m : ℕ, (f1SubShiftCoeff (cexp (2 * π * I * (τ : ℂ))) (qParam τ) m /
          TauCeti.qPochhammer (qParam τ) (qParam τ) m) *
        (cexp (2 * π * I * (u 0 + u ⟨1, by omega⟩)) * qParam τ ^ intSum n) ^ m) = 1 := by
    intro n; rw [← qParam_def, tsum_eq_single 0]
    · simp
    · intro m hm; rw [f1SubShiftCoeff_at_q (qParam τ) (Nat.pos_of_ne_zero hm), zero_div, zero_mul]
  simp_rw [hser, mul_one] at h; rw [matrixTheta_sHat_vVec_eq hN u τ] at h
  have heta : -I * cexp (π * I * (1 - 1) * sumVec u + π * I * (τ : ℂ) / 4) *
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 *
      TauCeti.qPochhammerInf (cexp (2 * π * I * (τ : ℂ))) (qParam τ) =
      -(I * ModularForm.eta (τ : ℂ) ^ 3) := by
    rw [sub_self, mul_zero, zero_mul, zero_add, ← qParam_def, eta_cube_eq]; ring
  rw [heta] at h; change multiMu u τ - multiMu u' τ = _ at h; linear_combination -h

/-- Iterated positive $m N \tau$ shift formula (`main.tex:1779`, eq. `+mNtau`), proved by
induction on `m : ℕ` from `multiMu_add_N_tau`, valid for all $N \in \mathbb{N}$. -/
theorem multiMu_add_nat_tau {N : ℕ} (m : ℕ) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice)
    (huj : ∀ j : Fin N, u (Fin.succ j) ∉ τ.periodPair.lattice) :
    multiMu (Function.update u 0 (u 0 + (m : ℂ) * (N : ℂ) * (τ : ℂ))) τ =
      (-1 : ℂ) ^ (m * N) * cexp (2 * π * I * (m : ℂ) * sumVec u) *
          cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * multiMu u τ +
        ∑ j ∈ Finset.Icc 1 m,
          cexp (π * I * (2 * (j : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
              (4 * (m : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u_m := Function.update u 0 (u 0 + (m : ℂ) * (N : ℂ) * (τ : ℂ))
    have hu_m0 : u_m 0 ∉ τ.periodPair.lattice := by
      dsimp only [u_m]; rw [Function.update_self]
      simpa [Nat.cast_mul] using notMem_lattice_add_int_mul_tau hu0 ((m * N : ℕ) : ℤ)
    have hu_mj : ∀ j : Fin N, u_m (Fin.succ j) ∉ τ.periodPair.lattice := fun j ↦ by
      dsimp only [u_m]; rw [Function.update_of_ne (Fin.succ_ne_zero j)]; exact huj j
    have hstep := multiMu_add_N_tau u_m τ hu_m0 hu_mj
    have hupd : Function.update u_m 0 (u_m 0 + (N : ℂ) * (τ : ℂ)) =
        Function.update u 0 (u 0 + ((m + 1 : ℕ) : ℂ) * (N : ℂ) * (τ : ℂ)) := by
      ext j; rw [update_add_apply]; dsimp only [u_m]; rw [update_add_apply, update_add_apply]
      split_ifs <;> push_cast <;> ring
    rw [hupd, sumVec_update_add, ih] at hstep
    have hmain :
        (-1 : ℂ) ^ N * cexp (2 * π * I * (sumVec u + (m : ℂ) * (N : ℂ) * (τ : ℂ))) *
            cexp (π * I * (N : ℂ) * (τ : ℂ)) *
            ((-1 : ℂ) ^ (m * N) * cexp (2 * π * I * (m : ℂ) * sumVec u) *
              cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * multiMu u τ) =
          (-1 : ℂ) ^ ((m + 1) * N) * cexp (2 * π * I * ((m + 1 : ℕ) : ℂ) * sumVec u) *
            cexp (π * I * ((m + 1 : ℕ) : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * multiMu u τ := by
      rw [← cexp_pi_mul_I_nat N, ← cexp_pi_mul_I_nat (m * N), ← cexp_pi_mul_I_nat ((m + 1) * N)]
      have h1 : cexp (π * I * (N : ℂ)) *
          cexp (2 * π * I * (sumVec u + (m : ℂ) * (N : ℂ) * (τ : ℂ))) *
          cexp (π * I * (N : ℂ) * (τ : ℂ)) * (cexp (π * I * ((m * N : ℕ) : ℂ)) *
            cexp (2 * π * I * (m : ℂ) * sumVec u) *
            cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ))) =
          cexp (π * I * (((m + 1) * N : ℕ) : ℂ)) *
            cexp (2 * π * I * ((m + 1 : ℕ) : ℂ) * sumVec u) *
            cexp (π * I * ((m + 1 : ℕ) : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) := by
        simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (multiMu u τ) * h1
    have hj1 :
        I ^ N * cexp (π * I * (sumVec u + (m : ℂ) * (N : ℂ) * (τ : ℂ))) *
            cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) =
          cexp (π * I * (2 * ((1 : ℕ) : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * ((1 : ℕ) : ℂ) - 1) *
              (4 * ((m + 1 : ℕ) : ℂ) - 2 * ((1 : ℕ) : ℂ) + 1) * (τ : ℂ) / 4) := by
      rw [← cexp_pi_mul_I_mul_nat N]; simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hshift :
        (-1 : ℂ) ^ N * cexp (2 * π * I * (sumVec u + (m : ℂ) * (N : ℂ) * (τ : ℂ))) *
            cexp (π * I * (N : ℂ) * (τ : ℂ)) *
            ∑ j ∈ Finset.Icc 1 m,
              cexp (π * I * (2 * (j : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
                cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
                  (4 * (m : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) =
          ∑ j ∈ Finset.Icc 2 (m + 1),
            cexp (π * I * (2 * (j : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
              cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
                (4 * ((m + 1 : ℕ) : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by simp_all only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, by simp only [Finset.mem_Icc] at hb ⊢; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩) fun j _ ↦ by
        rw [← cexp_pi_mul_I_nat N]; simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hIcc_eq : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, mul_add, hmain, hIcc_eq, Finset.sum_insert (by simp), ← hj1, ← hshift]; ring

/-- Iterated negative $m N \tau$ shift formula (`main.tex:1790`, eq. `-mNtau`), deduced from
`multiMu_add_nat_tau` for all $N \in \mathbb{N}$. -/
theorem multiMu_sub_nat_tau {N : ℕ} (m : ℕ) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice)
    (huj : ∀ j : Fin N, u (Fin.succ j) ∉ τ.periodPair.lattice) :
    multiMu (Function.update u 0 (u 0 - (m : ℂ) * (N : ℂ) * (τ : ℂ))) τ =
      (-1 : ℂ) ^ (m * N) * cexp (-2 * π * I * (m : ℂ) * sumVec u) *
          cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * multiMu u τ -
        ∑ j ∈ Finset.Icc 1 m,
          cexp (-π * I * (2 * (j : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
              (4 * (m : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) := by
  let v := Function.update u 0 (u 0 - (m : ℂ) * (N : ℂ) * (τ : ℂ))
  have hv0 : v 0 ∉ τ.periodPair.lattice := by
    dsimp only [v]; rw [Function.update_self]
    simpa [Nat.cast_mul] using notMem_lattice_sub_int_mul_tau hu0 ((m * N : ℕ) : ℤ)
  have hvj : ∀ j : Fin N, v (Fin.succ j) ∉ τ.periodPair.lattice := fun j ↦ by
    dsimp only [v]; rw [Function.update_of_ne (Fin.succ_ne_zero j)]; exact huj j
  have hadd := multiMu_add_nat_tau m v τ hv0 hvj
  have hupd : Function.update v 0 (v 0 + (m : ℂ) * (N : ℂ) * (τ : ℂ)) = u := by
    ext j; dsimp only [v]; by_cases hj : j = 0 <;> simp [hj]
  have hsum_v : sumVec v = sumVec u - (m : ℂ) * (N : ℂ) * (τ : ℂ) := by
    dsimp only [v]
    rw [show u 0 - (m : ℂ) * (N : ℂ) * (τ : ℂ) = u 0 + (-(m : ℂ) * (N : ℂ) * (τ : ℂ)) by ring,
      sumVec_update_add u 0]; ring
  rw [hupd, hsum_v] at hadd
  set P : ℂ := (-1 : ℂ) ^ (m * N) * cexp (-2 * π * I * (m : ℂ) * sumVec u) *
    cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ))
  have h2mN : cexp (2 * π * I * ((m * N : ℕ) : ℂ)) = 1 := by
    rw [show 2 * π * I * ((m * N : ℕ) : ℂ) = ((m * N : ℕ) : ℂ) * (2 * π * I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hcancel :
      P * ((-1 : ℂ) ^ (m * N) *
          cexp (2 * π * I * (m : ℂ) * (sumVec u - (m : ℂ) * (N : ℂ) * (τ : ℂ))) *
          cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ))) = 1 := by
    dsimp only [P]; rw [← cexp_pi_mul_I_nat (m * N)]
    have h2 : cexp (π * I * ((m * N : ℕ) : ℂ)) * cexp (-2 * π * I * (m : ℂ) * sumVec u) *
        cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * (cexp (π * I * ((m * N : ℕ) : ℂ)) *
          cexp (2 * π * I * (m : ℂ) * (sumVec u - (m : ℂ) * (N : ℂ) * (τ : ℂ))) *
          cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ))) = 1 := by
      simp_rw [← Complex.exp_add]; rw [← h2mN]; congr 1; push_cast; ring
    linear_combination h2
  have hsum_rev :
      P * ∑ j ∈ Finset.Icc 1 m,
          cexp (π * I * (2 * (j : ℂ) - 1) * (sumVec u - (m : ℂ) * (N : ℂ) * (τ : ℂ) +
            (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
              (4 * (m : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) =
        ∑ k ∈ Finset.Icc 1 m,
          cexp (-π * I * (2 * (k : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * (k : ℂ) - 1) *
              (4 * (m : ℂ) - 2 * (k : ℂ) + 1) * (τ : ℂ) / 4) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun j _ ↦ m + 1 - j)
      (fun j hj ↦ by simp_all only [Finset.mem_Icc]; omega)
      (fun a ha b hb h ↦ by simp_all only [Finset.mem_Icc]; omega)
      (fun k hk ↦ ⟨m + 1 - k, by simp only [Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_Icc] at hk; omega⟩) fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hk_cast : ((m + 1 - j : ℕ) : ℂ) = (m : ℂ) + 1 - (j : ℂ) := by
      rw [Nat.cast_sub (by omega : j ≤ m + 1), Nat.cast_add, Nat.cast_one]
    dsimp only [P]; rw [← cexp_pi_mul_I_nat (m * N)]
    rw [show cexp (π * I * ((m * N : ℕ) : ℂ)) * cexp (-2 * π * I * (m : ℂ) * sumVec u) *
        cexp (π * I * (m : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) *
        (cexp (π * I * (2 * (j : ℂ) - 1) *
            (sumVec u - (m : ℂ) * (N : ℂ) * (τ : ℂ) + (N : ℂ) / 2)) *
          cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
            (4 * (m : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4)) =
        cexp (2 * π * I * ((m * N : ℕ) : ℂ)) *
          (cexp (-π * I * (2 * ((m + 1 - j : ℕ) : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * ((m + 1 - j : ℕ) : ℂ) - 1) *
              (4 * (m : ℂ) - 2 * ((m + 1 - j : ℕ) : ℂ) + 1) * (τ : ℂ) / 4)) by
        simp_rw [← Complex.exp_add]; congr 1; rw [hk_cast]; push_cast; ring,
      h2mN, one_mul]
  have hmul := congrArg (P * ·) hadd
  rw [mul_add, ← mul_assoc, hcancel, one_mul, hsum_rev] at hmul
  exact eq_sub_of_add_eq hmul.symm

/-! ### 3. Theorem 2: Identities for the Vector-Valued Function $M_N$ (`main.tex:561-623`) -/

/-- Theorem 2 (`prop: MN`, (1.32), `main.tex:570-572`): quasi-periodicity of $M_N$ under
$u_0 \mapsto u_0 + 1$. -/
theorem vecMu_add_one {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    diagZetaMatrix N *ᵥ vecMu (Function.update u 0 (u 0 + 1)) τ = -vecMu u τ := by
  funext k; rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 k
  · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hupd : Function.update (Function.update u 0 (u 0 + 1)) 0
        (Function.update u 0 (u 0 + 1) 0 + (k : ℂ) * (τ : ℂ)) =
        Function.update (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) 0
          (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ)) 0 + 1) := by
      ext j; rw [update_add_apply, update_add_apply, update_add_apply, update_add_apply]; ring
    have hzeta : zetaRoot N ^ (k : ℕ) *
        cexp (-2 * π * I * (k : ℂ) * (sumVec u + 1) / (N : ℂ) -
          π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) =
        cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
          π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
      rw [zetaRoot_pow_nat, ← Complex.exp_add]; congr 1; field_simp [hN0]; ring
    simp only [Pi.neg_apply, diagZetaMatrix_mulVec, vecMu_apply, sumVec_update_add, hupd,
      multiMu_add_one]
    linear_combination
      (-(-1 : ℂ) ^ (k : ℕ) * multiMu (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) τ) * hzeta

/-- Theorem 2 (`prop: MN`, (1.33), `main.tex:588-599`): quasi-periodicity of $M_N$ under
$u_0 \mapsto u_0 + \tau$. -/
theorem vecMu_add_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu0 : u 0 ∉ τ.periodPair.lattice)
    (huj : ∀ j : Fin N, u (Fin.succ j) ∉ τ.periodPair.lattice) :
    (cexp (-2 * π * I * sumVec u / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ))) •
        (cyclicShiftMatrix N *ᵥ vecMu (Function.update u 0 (u 0 + (τ : ℂ))) τ) =
      -vecMu u τ -
        ((-I) ^ N * cexp (-π * I * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)) •
          Pi.single (⟨0, hN⟩ : Fin N) 1 := by
  funext j; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set k₀ : Fin N := ⟨(j.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  have hk0_lt : j.1 < N := j.isLt
  have hupd_k0 : Function.update (Function.update u 0 (u 0 + (τ : ℂ))) 0
      (Function.update u 0 (u 0 + (τ : ℂ)) 0 + (k₀ : ℂ) * (τ : ℂ)) =
      Function.update u 0 (u 0 + ((k₀ : ℂ) + 1) * (τ : ℂ)) := by
    ext r; rw [update_add_apply, update_add_apply, update_add_apply]; split_ifs <;> ring
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, cyclicShiftMatrix_mulVec hN,
    vecMu_apply, sumVec_update_add]
  rw [hupd_k0]; by_cases hj0 : j = ⟨0, hN⟩
  · subst hj0
    have hk0_val : k₀.1 = N - 1 := by
      dsimp only [k₀]; simp [Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    have hk0_cast : (k₀ : ℂ) = (N : ℂ) - 1 := by rw [hk0_val, Nat.cast_sub hN, Nat.cast_one]
    have hN_upd : Function.update u 0 (u 0 + ((k₀ : ℂ) + 1) * (τ : ℂ)) =
        Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ)) := by congr 2; rw [hk0_cast]; ring
    set E_pre := cexp (-2 * π * I * sumVec u / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ)) *
      cexp (-2 * π * I * (k₀ : ℂ) * (sumVec u + (τ : ℂ)) / (N : ℂ) -
        π * I * (k₀ : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
    have hexp_all : E_pre = cexp (-2 * π * I * sumVec u - π * I * (N : ℂ) * (τ : ℂ)) := by
      dsimp only [E_pre]; simp_rw [← Complex.exp_add]; rw [hk0_cast]; congr 1
      field_simp [hN0]; ring
    have hsign1 : (-1 : ℂ) ^ k₀.1 * (-1 : ℂ) ^ N = -1 := by
      rw [hk0_val, ← pow_add, show N - 1 + N = 2 * (N - 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    have hsign2 : (-1 : ℂ) ^ k₀.1 * I ^ N = -((-I) ^ N) := by
      rw [show I ^ N = (-1 : ℂ) ^ N * (-I) ^ N by rw [← mul_pow]; ring]
      linear_combination (-I) ^ N * hsign1
    set E1 := cexp (2 * π * I * sumVec u) * cexp (π * I * (N : ℂ) * (τ : ℂ))
    set E2 := cexp (π * I * sumVec u) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4)
    have hexp1 : E_pre * E1 = 1 := by
      rw [hexp_all]; dsimp only [E1]; simp_rw [← Complex.exp_add]
      convert Complex.exp_zero using 2; ring
    have hexp2 : E_pre * E2 =
        cexp (-π * I * sumVec u) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) := by
      rw [hexp_all]; dsimp only [E2]; simp_rw [← Complex.exp_add]; congr 1; ring
    have h0 : (-1 : ℂ) ^ (⟨0, hN⟩ : Fin N).1 = 1 ∧
        cexp (-2 * π * I * ((⟨0, hN⟩ : Fin N) : ℂ) * sumVec u / (N : ℂ) -
          π * I * ((⟨0, hN⟩ : Fin N) : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) = 1 ∧
        Function.update u 0 (u 0 + ((⟨0, hN⟩ : Fin N) : ℂ) * (τ : ℂ)) = u := by simp
    rw [hN_upd, multiMu_add_N_tau u τ hu0 huj, Pi.single_eq_same, h0.1, h0.2.1, h0.2.2,
      one_mul, one_mul, mul_one]
    calc _ = ((-1 : ℂ) ^ k₀.1 * (-1 : ℂ) ^ N) * (E_pre * E1) * multiMu u τ +
          ((-1 : ℂ) ^ k₀.1 * I ^ N) * (E_pre * E2) := by dsimp only [E_pre, E1, E2]; ring
      _ = _ := by rw [hsign1, hexp1, hsign2, hexp2]; ring
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    have hj_succ : j.1 = k₀.1 + 1 := by
      dsimp only [k₀]; rw [show j.1 + N - 1 = (j.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.1 - 1 < N)]; omega
    have hj_cast : (j : ℂ) = (k₀ : ℂ) + 1 := by exact_mod_cast hj_succ
    have hsign : (-1 : ℂ) ^ k₀.1 = -((-1 : ℂ) ^ j.1) := by rw [hj_succ, pow_succ]; ring
    have hexp_j :
        cexp (-2 * π * I * sumVec u / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ)) *
            cexp (-2 * π * I * (k₀ : ℂ) * (sumVec u + (τ : ℂ)) / (N : ℂ) -
              π * I * (k₀ : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) =
          cexp (-2 * π * I * (j : ℂ) * sumVec u / (N : ℂ) -
            π * I * (j : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
      simp_rw [← Complex.exp_add]; rw [hj_cast]; congr 1; field_simp [hN0]; ring
    rw [Pi.single_eq_of_ne hj0, mul_zero, sub_zero, ← hj_cast]
    linear_combination ((-1 : ℂ) ^ k₀.1 *
        multiMu (Function.update u 0 (u 0 + (j : ℂ) * (τ : ℂ))) τ) * hexp_j +
      (cexp (-2 * π * I * (j : ℂ) * sumVec u / (N : ℂ) -
          π * I * (j : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
        multiMu (Function.update u 0 (u 0 + (j : ℂ) * (τ : ℂ))) τ) * hsign

/-- Theorem 2 (`prop: MN`, (1.34), `main.tex:602-604`): translation error formula
$M_N(u_0 - z, u_1 + z, u_2, \dots, u_N; \tau) - M_N(u_0, \dots, u_N; \tau) =
\Phi_N(u_0, \dots, u_N; z; \tau)$. -/
theorem vecMu_sub_add {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (hzu0 : z - u 0 ∉ τ.periodPair.lattice)
    (hzu1 : z + u ⟨1, by omega⟩ ∉ τ.periodPair.lattice) :
    vecMu (Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩
        (u ⟨1, by omega⟩ + z)) τ - vecMu u τ = phiVec hN u z τ := by
  funext k; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
  let u' := Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩ (u ⟨1, by omega⟩ + z)
  let u_k := Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))
  have hzu_k0 : z - u_k 0 ∉ τ.periodPair.lattice := by
    dsimp only [u_k]; rw [Function.update_self, show z - (u 0 + (k : ℂ) * (τ : ℂ)) =
      (z - u 0) - (k : ℂ) * (τ : ℂ) by ring]; exact notMem_lattice_sub_int_mul_tau hzu0 k
  have hupd_k :
      Function.update u' 0 (u' 0 + (k : ℂ) * (τ : ℂ)) =
        Function.update (Function.update u_k 0 (u_k 0 - z)) ⟨1, by omega⟩
          (u_k ⟨1, by omega⟩ + z) := by
    ext j; rw [update_add_apply]; dsimp only [u']
    rw [update_sub_add_apply h10.symm, update_sub_add_apply h10.symm]; dsimp only [u_k]
    rw [update_add_apply]; ring
  have hmu := multiMu_sub_add hN u_k z τ (update_zero_add_tau_notMem hu k) hzu_k0
    (by dsimp only [u_k]; rw [Function.update_of_ne h10]; exact hzu1)
  have hu_k0 : u_k 0 = u 0 + (k : ℂ) * (τ : ℂ) := Function.update_self 0 _ u
  have hu_k1 : u_k ⟨1, by omega⟩ = u ⟨1, by omega⟩ := Function.update_of_ne h10 _ u
  have hθ_shift : ∀ w : ℂ, τ.jacobiOddTheta (w - (k : ℂ) * (τ : ℂ)) =
      (-1 : ℂ) ^ (-(k : ℤ)) *
        cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) + 2 * π * I * (k : ℂ) * w) *
        τ.jacobiOddTheta w := fun w ↦ by
    rw [show w - (k : ℂ) * (τ : ℂ) = w + (-(k : ℤ) : ℤ) * (τ : ℂ) + (0 : ℤ) by push_cast; ring,
      UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int]
    simp only [add_zero, Int.cast_neg, Int.cast_natCast]; congr 1; ring_nf
  have hθ_prod :
      (∏ j : Fin (N + 1), τ.jacobiOddTheta (u_k j)) =
        (-1 : ℂ) ^ (k : ℤ) *
          cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (k : ℂ) * u 0) *
          ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j) := by
    have htail : ∏ j : Fin N, τ.jacobiOddTheta (u_k (Fin.succ j)) =
        ∏ j : Fin N, τ.jacobiOddTheta (u (Fin.succ j)) := Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [u_k]; rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, htail, hu_k0,
      show u 0 + (k : ℂ) * (τ : ℂ) = u 0 + ((k : ℤ) : ℂ) * (τ : ℂ) + (0 : ℤ) by
        push_cast; ring, UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int]
    simp only [add_zero, Int.cast_natCast]; ring
  have hv_k : vVec hN u_k = fun j ↦ vVec hN u j + (k : ℂ) * (τ : ℂ) := by
    ext j; simp only [vVec_apply, hu_k0, hu_k1]
    dsimp only [u_k]; rw [Function.update_of_ne (fin_val_ne (by dsimp; omega))]; ring
  have hnu := nuShift_eq_matrixTheta hN u (k : ℤ) τ; simp only [Int.cast_natCast] at hnu
  have hsign : (-1 : ℂ) ^ (k : ℕ) * ((-1 : ℂ) ^ (-(k : ℤ)) /
      ((-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ (k : ℤ))) = 1 := by
    rw [← zpow_natCast, div_mul_eq_div_div, div_self (zpow_ne_zero _ (by norm_num)),
      one_div, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))]
  have hexp_cancel :
      cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
          π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
        (cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) +
            2 * π * I * (k : ℂ) * (z - u 0 + u ⟨1, by omega⟩)) /
          (cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) + 2 * π * I * (k : ℂ) * (z - u 0)) *
            cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (k : ℂ) * u 0))) =
        cexp (2 * π * I * (k : ℂ) * (u 0 + u ⟨1, by omega⟩) -
          2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) +
          π * I * (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; field_simp [hN0]; ring
  simp only [Pi.sub_apply, vecMu_apply, phiVec_apply]
  rw [show Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩
      (u ⟨1, by omega⟩ + z) = u' from rfl, sumVec_update_sub_add u h10.symm z, hupd_k,
    show Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ)) = u_k from rfl, ← mul_sub, hmu, hθ_prod,
    hu_k1, hu_k0, hv_k,
    show z - (u 0 + (k : ℂ) * (τ : ℂ)) + u ⟨1, by omega⟩ =
      (z - u 0 + u ⟨1, by omega⟩) - (k : ℂ) * (τ : ℂ) by ring,
    show z - (u 0 + (k : ℂ) * (τ : ℂ)) = (z - u 0) - (k : ℂ) * (τ : ℂ) by ring,
    hθ_shift, hθ_shift]
  set E_num := cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) +
    2 * π * I * (k : ℂ) * (z - u 0 + u ⟨1, by omega⟩))
  set E_den1 := cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) + 2 * π * I * (k : ℂ) * (z - u 0))
  set E_den2 := cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (k : ℂ) * u 0)
  set E_vec := cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
    π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
  set Jz := τ.jacobiOddTheta z; set J01 := τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩)
  set J0 := τ.jacobiOddTheta (z - u 0); set J1 := τ.jacobiOddTheta (z + u ⟨1, by omega⟩)
  set Jp := ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)
  set s1 := (-1 : ℂ) ^ (-(k : ℤ)); set s2 := (-1 : ℂ) ^ (k : ℤ)
  set Mθ := ModularForm.matrixTheta (sHat N) (fun j ↦ vVec hN u j + (k : ℂ) * (τ : ℂ)) τ
  have hrearr :
      (-1 : ℂ) ^ (k : ℕ) * E_vec * (multiMu u_k τ + (I * ModularForm.eta (τ : ℂ) ^ 3 * Jz *
          (s1 * E_num * J01) / ((s1 * E_den1 * J0) * J1 * (s2 * E_den2 * Jp))) * Mθ -
          multiMu u_k τ) =
        ((-1 : ℂ) ^ (k : ℕ) * (s1 / (s1 * s2))) *
          (I * ModularForm.eta (τ : ℂ) ^ 3 * Jz * J01 / (J0 * J1 * Jp)) *
          ((E_vec * (E_num / (E_den1 * E_den2))) * Mθ) := by
    field_simp [Complex.exp_ne_zero _, zpow_ne_zero (-(k : ℤ)) (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_ne_zero (k : ℤ) (by norm_num : (-1 : ℂ) ≠ 0), jacobiOddTheta_ne_zero hzu0,
      jacobiOddTheta_ne_zero hzu1, prod_jacobiOddTheta_ne_zero hu]; ring
  rw [hrearr, hsign, one_mul, hexp_cancel, ← hnu]

/-- Theorem 2 (`prop: MN`, (1.36), `main.tex:612-614`): invariance of $M_N$ under
simultaneously shifting distinct coordinates $u_r \mapsto u_r - \tau$ and
$u_s \mapsto u_s + \tau$. -/
theorem vecMu_sub_add_tau {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    {r s : Fin (N + 1)} (hrs : r ≠ s) :
    vecMu (Function.update (Function.update u r (u r - (τ : ℂ))) s (u s + (τ : ℂ))) τ =
      vecMu u τ := by
  funext k; let u' := Function.update (Function.update u r (u r - (τ : ℂ))) s (u s + (τ : ℂ))
  let u_k := Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))
  have hupd_eq :
      Function.update u' 0 (u' 0 + (k : ℂ) * (τ : ℂ)) =
        Function.update (Function.update u_k s (u_k s + (τ : ℂ))) r (u_k r - (τ : ℂ)) := by
    ext j; rw [update_add_apply]; dsimp only [u']
    rw [update_sub_add_apply hrs, update_add_sub_apply hrs.symm]; dsimp only [u_k]
    rw [update_add_apply]; ring
  simp only [vecMu_apply]
  change _ * _ * multiMu (Function.update u' 0 (u' 0 + (k : ℂ) * (τ : ℂ))) τ = _
  rw [show sumVec (Function.update (Function.update u r (u r - (τ : ℂ))) s (u s + (τ : ℂ))) =
      sumVec u' from rfl, sumVec_update_sub_add u hrs (τ : ℂ), hupd_eq,
    multiMu_add_sub_tau u_k τ (update_zero_add_tau_notMem hu k) hrs.symm]

private lemma multiMu_add_nat_sub_nat_tau {N : ℕ} (m : ℕ) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    {r s : Fin (N + 1)} (hrs : r ≠ s) :
    multiMu (Function.update (Function.update u r (u r + (m : ℂ) * (τ : ℂ))) s
        (u s - (m : ℂ) * (τ : ℂ))) τ =
      multiMu u τ := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Function.update_eq_self]
  | succ m ih =>
    let u_m := Function.update (Function.update u r (u r + (m : ℂ) * (τ : ℂ))) s
      (u s - (m : ℂ) * (τ : ℂ))
    have hu_m : ∀ j : Fin (N + 1), u_m j ∉ τ.periodPair.lattice := fun j ↦ by
      dsimp only [u_m]; by_cases hjs : j = s
      · subst hjs; rw [Function.update_self]; exact notMem_lattice_sub_int_mul_tau (hu j) m
      · rw [Function.update_of_ne hjs]; by_cases hjr : j = r
        · subst hjr; rw [Function.update_self]; exact notMem_lattice_add_int_mul_tau (hu j) m
        · rw [Function.update_of_ne hjr]; exact hu j
    have hupd :
        Function.update (Function.update u r (u r + ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) s
            (u s - ((m + 1 : ℕ) : ℂ) * (τ : ℂ)) =
          Function.update (Function.update u_m r (u_m r + (τ : ℂ))) s (u_m s - (τ : ℂ)) := by
      ext j; rw [update_add_sub_apply hrs, update_add_sub_apply hrs]; dsimp only [u_m]
      rw [update_add_sub_apply hrs]; split_ifs <;> push_cast <;> ring
    rw [hupd, multiMu_add_sub_tau u_m τ hu_m hrs, ih]

private lemma vecMu_perm_fix_zero {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    {σ : Equiv.Perm (Fin (N + 1))} (hσ0 : σ 0 = 0) :
    vecMu (u ∘ σ) τ = vecMu u τ := by
  funext k
  have hsum : sumVec (u ∘ σ) = sumVec u := by
    rw [sumVec_def, sumVec_def]; exact Equiv.sum_comp σ u
  have hupd : Function.update (u ∘ σ) 0 ((u ∘ σ) 0 + (k : ℂ) * (τ : ℂ)) =
      (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) ∘ σ := by
    ext j; rw [update_add_apply, Function.comp_apply, Function.comp_apply, update_add_apply]
    simp only [show ∀ j, (σ j = 0) ↔ j = 0 from
      fun j ↦ ⟨fun h ↦ σ.injective (h.trans hσ0.symm), fun h ↦ h ▸ hσ0⟩]
  simp only [vecMu_apply]
  rw [hsum, hupd,
    multiMu_perm _ τ (by simpa only [Int.cast_natCast] using update_zero_add_tau_notMem hu k) σ]

private lemma vecMu_swap_zero {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) (s : Fin (N + 1)) :
    vecMu (u ∘ Equiv.swap 0 s) τ = vecMu u τ := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · funext k
    have hsum : sumVec (u ∘ Equiv.swap 0 s) = sumVec u := by
      rw [sumVec_def, sumVec_def]; exact Equiv.sum_comp (Equiv.swap 0 s) u
    let v := Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))
    have hv := update_zero_add_tau_notMem hu k
    have hupd :
        Function.update (u ∘ Equiv.swap 0 s) 0 ((u ∘ Equiv.swap 0 s) 0 + (k : ℂ) * (τ : ℂ)) =
          Function.update (Function.update (v ∘ Equiv.swap 0 s) 0
              ((v ∘ Equiv.swap 0 s) 0 + (k : ℂ) * (τ : ℂ))) s
            ((v ∘ Equiv.swap 0 s) s - (k : ℂ) * (τ : ℂ)) := by
      ext j; rw [update_add_apply, Function.comp_apply, update_add_sub_apply (Ne.symm hs0),
        Function.comp_apply]
      dsimp only [v]; rw [update_add_apply]
      simp only [show ∀ j, (Equiv.swap (0 : Fin (N + 1)) s j = 0) ↔ j = s from fun j ↦
        (Equiv.swap (0 : Fin (N + 1)) s).eq_symm_apply.symm.trans (by simp)]
      ring
    simp only [vecMu_apply]
    rw [hsum, hupd, multiMu_add_nat_sub_nat_tau k.1 (v ∘ Equiv.swap 0 s) τ
      (fun j ↦ hv (Equiv.swap 0 s j)) (Ne.symm hs0), multiMu_perm v τ hv (Equiv.swap 0 s)]

/-- Theorem 2 (`prop: MN`, (1.35), `main.tex:607-609`): full permutation symmetry of the
vector-valued function $M_N(u_0, \dots, u_N; \tau)$ under $\sigma \in \mathfrak{S}_{N+1}$. -/
theorem vecMu_perm {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (σ : Equiv.Perm (Fin (N + 1))) :
    vecMu (u ∘ σ) τ = vecMu u τ := by
  let p : Fin (N + 1) := σ 0; let σ' : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 p * σ
  have hσ'0 : σ' 0 = 0 := by dsimp only [σ', p]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hcomp : u ∘ σ = (u ∘ Equiv.swap 0 p) ∘ σ' := by
    ext j; simp only [Function.comp_apply, σ', Equiv.Perm.mul_apply]; congr 1
    exact ((Equiv.swap 0 p).apply_symm_apply (σ j)).symm.trans (by rw [Equiv.symm_swap])
  rw [hcomp, vecMu_perm_fix_zero (u ∘ Equiv.swap 0 p) τ (fun j ↦ hu _) hσ'0,
    vecMu_swap_zero u τ hu p]

end

end Papers.arxiv_2503_11955
