module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2501_01152.CatalanSetup

import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01152.LagrangeFormula

/-!
# Generalized Catalan Enumeration, Linear Weights, and Fuss–Catalan Bridges

This module formalizes the general ascent-weighted $k$-Catalan enumeration theorem and its
linear-weight corollaries from Section 3 of Jun
Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`) under standard
Lean axioms, together with canonical bridges to `Nat.raneyCatalan` and Mathlib's `catalan`:

- **Theorem `\label{thm:catalan}`**: `catalanWeightedSum_eq` proves
  $c_n = \frac{1}{k n + 1} [x^n] F(x)^{k n + 1}$, `catalanSeries_eq` proves the functional
  equation $C(x) = F(x C(x)^k)$, and `eq_of_eq_subst_X_mul_pow` / `eq_catalanSeries_of_eq_subst`
  establish uniqueness of formal power series solutions.
- **Corollary `\label{cor:cat1}` and canonical Fuss--Catalan bridges**: `card_catalanPathFinset`,
  `mul_card_catalanPathFinset_eq_choose`, `card_catalanPathFinset_nat`,
  `catalanSeries_const_one_eq`, and `catalanSeries_const_one_mul` establish the unweighted
  Fuss--Catalan enumeration, while `card_catalanPathFinset_eq_raneyCatalan` and
  `card_catalanPathFinset_one_eq_catalan` identify $|\mathcal{C}_n^{(k)}|$ with
  `Nat.raneyCatalan (k + 1) n` and $|\mathcal{C}_n^{(1)}|$ with `catalan n`.
- **Corollaries `\label{cor:cat2}` and `\label{cor:cat3}`**: `cor_cat2_erratum_at_zero`,
  `catalanWeightedSum_mul_id_zero`, `catalanWeightedSum_mul_id_of_pos`, `catalanSeries_mul_id_eq`,
  `catalanSeries_mul_id_mul_sq`, `catalanWeightedSum_one_add_mul_id`,
  `catalanSeries_one_add_mul_id_eq`, `catalanSeries_one_add_mul_id_mul_sq`, and
  `catalanWeightedSum_one_add_id`.

## Main declarations

- `Papers.arxiv_2501_01152.catalanWeightedSum_eq`, `Papers.arxiv_2501_01152.catalanSeries_eq`,
  `Papers.arxiv_2501_01152.eq_of_eq_subst_X_mul_pow`,
  `Papers.arxiv_2501_01152.eq_catalanSeries_of_eq_subst`: `\label{thm:catalan}`.
- `Papers.arxiv_2501_01152.card_catalanPathFinset`,
  `Papers.arxiv_2501_01152.mul_card_catalanPathFinset_eq_choose`,
  `Papers.arxiv_2501_01152.card_catalanPathFinset_nat`,
  `Papers.arxiv_2501_01152.card_catalanPathFinset_eq_raneyCatalan`,
  `Papers.arxiv_2501_01152.card_catalanPathFinset_one_eq_catalan`,
  `Papers.arxiv_2501_01152.catalanSeries_const_one_eq`,
  `Papers.arxiv_2501_01152.catalanSeries_const_one_mul`: `\label{cor:cat1}` and canonical
  `Nat.raneyCatalan` / `catalan` bridges.
- `Papers.arxiv_2501_01152.cor_cat2_erratum_at_zero`,
  `Papers.arxiv_2501_01152.catalanWeightedSum_mul_id_zero`,
  `Papers.arxiv_2501_01152.catalanWeightedSum_mul_id_of_pos`,
  `Papers.arxiv_2501_01152.catalanSeries_mul_id_eq`,
  `Papers.arxiv_2501_01152.catalanSeries_mul_id_mul_sq`: `\label{cor:cat2}`.
- `Papers.arxiv_2501_01152.catalanWeightedSum_one_add_mul_id`,
  `Papers.arxiv_2501_01152.catalanSeries_one_add_mul_id_eq`,
  `Papers.arxiv_2501_01152.catalanSeries_one_add_mul_id_mul_sq`,
  `Papers.arxiv_2501_01152.catalanWeightedSum_one_add_id`: `\label{cor:cat3}` and its $m = 1$
  specialization.

## Source correspondence

- `main.tex`, Section 3, `\label{thm:catalan}` (lines 252–269),
  `\label{cor:cat}` (`\label{cor:cat1}`, lines 272–302),
  and $m = 1$ specialization (line 318).

## Formalization Notes

- **Erratum 2** (`main.tex`, Corollary `\label{cor:cat}`, Part
  `\label{cor:cat2}`, line 279): Corollary `\label{cor:cat}` quantifies over all
  $n \in \mathbb{Z}_{\ge 0}$, but at $n = 0$ the left-hand side of `\label{cor:cat2}` equals $1$
  (the empty product on the unique empty path in $\mathcal{C}_0^{(k)}$) whereas the stated sum
  $\frac{1}{k n + 1} \sum_{i=1}^n \binom{k n + 1}{i} \binom{n + i - 1}{n - i} m^i$ is empty and
  evaluates to $0$. See `cor_cat2_erratum_at_zero`, `catalanWeightedSum_mul_id_zero`, and the
  repaired $1 \le n$ theorem `catalanWeightedSum_mul_id_of_pos`.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset PowerSeries
open scoped PowerSeries

/-! ### General weighted enumeration and functional equation (`thm:catalan`) -/

section MainCatalan

private lemma evalFstOne_empty :
    evalFstOne (bivariateStepSeries (R := ℂ) Empty.elim Empty.elim) = 0 := by
  have h0 : bivariateStepSeries (R := ℂ) Empty.elim Empty.elim = 0 := by
    rw [bivariateStepSeries_eq_sum_of_fintype]
    simp
  ext m
  rw [coeff_evalFstOne, h0]
  simp

private lemma weightedPathSum_catalan_eq (k : ℕ+) (f : ℕ+ → ℂ) (m : ℕ) :
    weightedPathSum (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ)) Empty.elim Empty.elim
        (fun _ : Fin 1 ↦ 1) f m =
      if ((k : ℕ) + 1) ∣ m then
        (((k : ℕ) * (m / ((k : ℕ) + 1)) + 1 : ℕ) : ℂ)⁻¹ *
          coeff (m / ((k : ℕ) + 1))
            (weightSeries f ^ ((k : ℕ) * (m / ((k : ℕ) + 1)) + 1))
      else 0 := by
  let rU : Fin 1 → ℕ+ := fun _ ↦ 1
  let sU : Fin 1 → ℕ := fun _ ↦ (k : ℕ)
  let rV : Empty → ℕ+ := Empty.elim
  let sV : Empty → ℕ := Empty.elim
  let rW : Fin 1 → ℕ+ := fun _ ↦ 1
  have hU : stepSetU rU sU = {((1 : ℤ), ((k : ℕ) : ℤ))} := by ext s; simp [rU, sU, eq_comm]
  have hW : stepSetW rW = {((1 : ℤ), -1)} := by ext s; simp [rW, eq_comm]
  have hdisj : Disjoint (stepSetU rU sU) (stepSetV rV sV) := by
    rw [Set.disjoint_right]
    intro _ h
    obtain ⟨j, _⟩ := mem_stepSetV_iff.mp h
    exact j.elim
  rw [weightedPathSum_main_A1 rU sU rV sV rW (fun a ↦ Empty.elim a) hdisj (k : ℕ) hU
    (fun j ↦ Empty.elim j) hW f m, evalFstOne_empty, mul_zero, add_zero]
  simp only [one_pow, coeff_one]
  by_cases hdvd : ((k : ℕ) + 1) ∣ m
  · rw [ite_eq_left hdvd]
    let n := m / ((k : ℕ) + 1)
    have hm : m = ((k : ℕ) + 1) * n := (Nat.mul_div_cancel' hdvd).symm
    rw [sum_eq_single n]
    · have hsub : m - ((k : ℕ) + 1) * n = 0 := by omega
      have hkn : m - n + 1 = (k : ℕ) * n + 1 := by rw [hm, add_mul, one_mul]; omega
      simp [hsub, hkn, n]
    · intro i hi hne
      rw [mem_range] at hi
      have hle : ((k : ℕ) + 1) * i + ((k : ℕ) + 1) ≤ m := by
        rw [← Nat.mul_succ]
        exact (Nat.mul_le_mul_left _
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne)).trans (Nat.mul_div_le m ((k : ℕ) + 1))
      simp [show m - ((k : ℕ) + 1) * i ≠ 0 by omega]
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (Nat.lt_succ_self _)))
  · rw [ite_eq_right hdvd]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [mem_range] at hi
    have hle : ((k : ℕ) + 1) * i ≤ m :=
      (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp hi)).trans (Nat.mul_div_le m ((k : ℕ) + 1))
    simp [show m - ((k : ℕ) + 1) * i ≠ 0 from fun h0 ↦ hdvd ⟨i, by omega⟩]

/-- Explicit Lagrange coefficient formula for the ascent-weighted sum of $k$-Catalan paths:
$c_n = \frac{1}{kn + 1} [x^n] F(x)^{kn + 1}$. -/
theorem catalanWeightedSum_eq (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    catalanWeightedSum k f n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ * coeff n (weightSeries f ^ ((k : ℕ) * n + 1)) := by
  rw [catalanWeightedSum_eq_weightedPathSum, weightedPathSum_catalan_eq,
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Functional equation $C(x) = F(x C(x)^k)$ satisfied by the ascent-weighted $k$-Catalan
generating series `catalanSeries k f`. -/
theorem catalanSeries_eq (k : ℕ+) (f : ℕ+ → ℂ) :
    catalanSeries k f = (weightSeries f).subst (X * catalanSeries k f ^ (k : ℕ)) := by
  let rU : Fin 1 → ℕ+ := fun _ ↦ 1
  let sU : Fin 1 → ℕ := fun _ ↦ (k : ℕ)
  let rV : Empty → ℕ+ := Empty.elim
  let sV : Empty → ℕ := Empty.elim
  let rW : Fin 1 → ℕ+ := fun _ ↦ 1
  let P := pathSeries rU sU rV sV rW f
  let C := catalanSeries k f
  have hP_sub : P = C.subst (X ^ ((k : ℕ) + 1)) := by
    ext m
    rw [coeff_pathSeries, coeff_subst_X_pow (Nat.succ_ne_zero _),
      Algebra.algebraMap_self, RingHom.id_apply, coeff_catalanSeries, catalanWeightedSum_eq,
      weightedPathSum_catalan_eq]
  have hdisj : Disjoint (stepSetU rU sU) (stepSetV rV sV) := by
    rw [Set.disjoint_right]
    intro _ h
    obtain ⟨j, _⟩ := mem_stepSetV_iff.mp h
    exact j.elim
  have hmaster := master_functional_equation rU sU rV sV rW (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun a ↦ Empty.elim a) (fun _ _ _ ↦ Subsingleton.elim _ _) hdisj f
  have hW_eq : univarStepSeries (R := ℂ) rW = X := by
    rw [univarStepSeries_eq_sum_of_fintype]
    simp [rW]
  have hy0 : constantCoeff (univarStepSeries (R := ℂ) rW * P) = 0 := by
    simp [map_mul, constantCoeff_univarStepSeries]
  have hU_eq : bivariateStepSeries (R := ℂ) rU sU = PowerSeries.C (X : ℂ⟦X⟧) * X ^ (k : ℕ) := by
    rw [bivariateStepSeries_eq_sum_of_fintype]
    simp [rU, sU]
  have hV_eq : bivariateStepSeries (R := ℂ) rV sV = 0 := by
    rw [bivariateStepSeries_eq_sum_of_fintype]
    simp
  have heV : evalOuter (univarStepSeries rW * P) (bivariateStepSeries rV sV) = 0 := by
    rw [hV_eq, ← evalOuterHom_apply _ hy0, map_zero]
  have heU : evalOuter (univarStepSeries rW * P) (bivariateStepSeries rU sU) =
      X ^ ((k : ℕ) + 1) * P ^ (k : ℕ) := by
    rw [hU_eq, ← evalOuterHom_apply _ hy0, map_mul, map_pow, evalOuterHom_apply,
      evalOuterHom_apply, evalOuter_C, evalOuter_X _ hy0, hW_eq, mul_pow, ← mul_assoc, ← pow_succ']
  rw [heV, mul_zero, add_zero, mul_one, heU] at hmaster
  let Xk : ℂ⟦X⟧ := X ^ ((k : ℕ) + 1)
  have hsubX : HasSubst Xk := HasSubst.X_pow (Nat.succ_ne_zero _)
  have harg : (X * C ^ (k : ℕ)).subst Xk = Xk * P ^ (k : ℕ) := by
    rw [subst_mul hsubX, subst_pow hsubX, subst_X hsubX, ← hP_sub]
  have hsub_eq : C.subst Xk = subst Xk ((weightSeries f).subst (X * C ^ (k : ℕ))) := by
    have hsubC : HasSubst (X * C ^ (k : ℕ)) := HasSubst.of_constantCoeff_zero' (by simp)
    rw [← hP_sub, subst_comp_subst_apply hsubC hsubX, harg]
    exact hmaster
  ext n
  have hcoeff := congrArg (coeff (((k : ℕ) + 1) * n)) hsub_eq
  rw [coeff_subst_X_pow (Nat.succ_ne_zero _), coeff_subst_X_pow (Nat.succ_ne_zero _),
    Algebra.algebraMap_self, RingHom.id_apply, ite_eq_left (dvd_mul_right _ _),
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hcoeff
  exact hcoeff

private lemma coeff_pow_eq_of_forall_coeff_le {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, coeff m f = coeff m g) (ℓ : ℕ) :
    ∀ m ≤ n, coeff m (f ^ ℓ) = coeff m (g ^ ℓ) := by
  induction ℓ with
  | zero => intro m _; simp
  | succ ℓ ih =>
    intro m hm
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    rw [ih ab.1 (by omega), h ab.2 (by omega)]

/-- Uniqueness of formal power series solutions to $C = F(x C^k)$ over any commutative ring `R`. -/
theorem eq_of_eq_subst_X_mul_pow {R : Type*} [CommRing R] (F : R⟦X⟧) (k : ℕ) {C₁ C₂ : R⟦X⟧}
    (h₁ : C₁ = F.subst (X * C₁ ^ k)) (h₂ : C₂ = F.subst (X * C₂ ^ k)) : C₁ = C₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have harg : ∀ m ≤ n, coeff m (X * C₁ ^ k) = coeff m (X * C₂ ^ k) := fun m hm ↦ by
      rcases m with _ | m
      · simp
      · rw [coeff_succ_X_mul, coeff_succ_X_mul]
        exact coeff_pow_eq_of_forall_coeff_le (fun j hj ↦ ih j (by omega)) k m le_rfl
    have hc0 (C : R⟦X⟧) : constantCoeff (X * C ^ k) = 0 := by simp
    have hsub (C : R⟦X⟧) :
        coeff n (F.subst (X * C ^ k)) =
          ∑ d ∈ range (n + 1), coeff d F * coeff n ((X * C ^ k) ^ d) := by
      rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' (hc0 C))]
      refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
      simp only [Function.mem_support, ne_eq, mem_coe, mem_range] at hd ⊢
      by_contra hge
      have hlt : (n : ℕ∞) < ((X * C ^ k) ^ d).order :=
        (Nat.cast_lt.mpr (by omega : n < d)).trans_le
          (le_order_pow_of_constantCoeff_eq_zero d (hc0 C))
      rw [coeff_of_lt_order n hlt, smul_zero] at hd
      exact hd rfl
    rw [h₁, h₂, hsub C₁, hsub C₂]
    exact sum_congr rfl fun d _ ↦ by rw [coeff_pow_eq_of_forall_coeff_le harg d n le_rfl]

/-- Any `C : ℂ⟦X⟧` satisfying $C = F(x C^k)$ equals `catalanSeries k f`. -/
theorem eq_catalanSeries_of_eq_subst (k : ℕ+) (f : ℕ+ → ℂ) {C : ℂ⟦X⟧}
    (hC : C = (weightSeries f).subst (X * C ^ (k : ℕ))) : C = catalanSeries k f :=
  eq_of_eq_subst_X_mul_pow (weightSeries f) (k : ℕ) hC (catalanSeries_eq k f)

end MainCatalan

/-! ### Explicit linear weight corollaries and Fuss–Catalan bridges (`cor:cat1`--`cor:cat3`) -/

section Corollaries

private lemma inv_one_sub_X_eq_mk_one : (1 - (X : ℂ⟦X⟧))⁻¹ = PowerSeries.mk 1 := by
  rw [← weightSeries_const_one, weightSeries_const_one_eq_mk_one]

private lemma coeff_inv_one_sub_X_pow (d m : ℕ) :
    coeff m ((1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) = ((Nat.choose (d + m) d : ℕ) : ℂ) := by
  rw [inv_one_sub_X_eq_mk_one, mk_one_pow_eq_mk_choose_add, coeff_mk]

private lemma subst_inv_one_sub_X {u : ℂ⟦X⟧} (hu : constantCoeff u = 0) :
    ((1 - (X : ℂ⟦X⟧))⁻¹).subst u = (1 - u)⁻¹ := by
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  rw [eq_inv_iff_mul_eq_one (by simp [hu]), ← coe_substAlgHom hsub,
    show (1 - u : ℂ⟦X⟧) = substAlgHom hsub (1 - (X : ℂ⟦X⟧)) by
      rw [map_sub, map_one, substAlgHom_X], ← map_mul, coe_substAlgHom,
    PowerSeries.inv_mul_cancel (1 - (X : ℂ⟦X⟧)) (by simp), ← coe_substAlgHom hsub, map_one]

private lemma subst_C_eq (r : ℂ) (a : ℂ⟦X⟧) : (C r).subst a = C r := by
  ext n
  rw [subst_C]
  rfl

private lemma coeff_one_add_C_mul_X_pow_mul_inv (c : ℂ) {a d r : ℕ} (hra : r ≤ a) :
    coeff r ((1 + C c * X) ^ a * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) =
      ∑ i ∈ range (r + 1),
        ((a.choose i : ℕ) : ℂ) * (((d + r - i).choose d : ℕ) : ℂ) * c ^ i := by
  rw [add_comm 1 (C c * X), add_pow (C c * X) 1 a, sum_mul, map_sum]
  have hterm (i : ℕ) :
      coeff r ((C c * X) ^ i * (1 : ℂ⟦X⟧) ^ (a - i) * (a.choose i : ℂ⟦X⟧) *
        (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) =
      if i ≤ r then ((a.choose i : ℕ) : ℂ) * (((d + r - i).choose d : ℕ) : ℂ) * c ^ i else 0 := by
    rw [one_pow, mul_one, mul_pow, ← map_pow C,
      show (C (c ^ i) * X ^ i) * (a.choose i : ℂ⟦X⟧) * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1) =
        X ^ i * (C (((a.choose i : ℕ) : ℂ) * c ^ i) * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) by
        rw [map_mul, map_natCast]; ring, PowerSeries.coeff_X_pow_mul']
    by_cases hir : i ≤ r
    · rw [ite_eq_left hir, ite_eq_left hir, coeff_C_mul,
        coeff_inv_one_sub_X_pow d (r - i), show d + (r - i) = d + r - i by omega]
      ring
    · rw [ite_eq_right hir, ite_eq_right hir]
  simp_rw [hterm]
  rw [← sum_filter, show (range (a + 1)).filter (fun i ↦ i ≤ r) = range (r + 1) by
    ext i; simp only [mem_filter, mem_range]; omega]

/-- Fuss--Catalan cardinality formula in $\mathbb{C}$:
$|\mathcal{C}_n^{(k)}| = \frac{1}{kn + 1} \binom{(k + 1)n}{n}$. -/
theorem card_catalanPathFinset (k : ℕ+) (n : ℕ) :
    ((catalanPathFinset k n).card : ℂ) =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ * ((((k : ℕ) + 1) * n).choose n : ℂ) := by
  rw [← catalanWeightedSum_const_one, catalanWeightedSum_eq, weightSeries_const_one,
    coeff_inv_one_sub_X_pow ((k : ℕ) * n) n,
    show ((k : ℕ) * n + n).choose ((k : ℕ) * n) = (((k : ℕ) + 1) * n).choose n by
      rw [add_mul, one_mul, ← Nat.choose_symm (Nat.le_add_right _ n), Nat.add_sub_cancel_left]]

/-- Cleared-denominator Fuss--Catalan identity in `ℕ`:
$(kn + 1) |\mathcal{C}_n^{(k)}| = \binom{(k + 1)n}{n}$. -/
theorem mul_card_catalanPathFinset_eq_choose (k : ℕ+) (n : ℕ) :
    ((k : ℕ) * n + 1) * (catalanPathFinset k n).card = (((k : ℕ) + 1) * n).choose n := by
  have h := congrArg (((((k : ℕ) * n + 1 : ℕ) : ℂ)) * ·) (card_catalanPathFinset k n)
  have hne : (((k : ℕ) * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h
  exact_mod_cast h

/-- Natural-number Fuss--Catalan formula:
$|\mathcal{C}_n^{(k)}| = \binom{(k + 1)n}{n} / (kn + 1)$. -/
theorem card_catalanPathFinset_nat (k : ℕ+) (n : ℕ) :
    (catalanPathFinset k n).card = (((k : ℕ) + 1) * n).choose n / ((k : ℕ) * n + 1) :=
  Nat.eq_div_of_mul_eq_right (Nat.add_one_ne_zero _) (mul_card_catalanPathFinset_eq_choose k n)

/-- Canonical Fuss--Catalan bridge: the number of $k$-Catalan paths of size $n$ equals Raney's
$((k : ℕ) + 1)$-Fuss--Catalan number `Nat.raneyCatalan ((k : ℕ) + 1) n`. -/
theorem card_catalanPathFinset_eq_raneyCatalan (k : ℕ+) (n : ℕ) :
    (catalanPathFinset k n).card = Nat.raneyCatalan ((k : ℕ) + 1) n := by
  let a := ((k : ℕ) + 1) * n
  let b := (k : ℕ) * n
  have hab : a = b + n := by dsimp only [a, b]; rw [add_mul, one_mul]
  have hab1 : a + 1 = n + (b + 1) := by omega
  have hpos : 0 < (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (a + 1) * (b + 1) * (catalanPathFinset k n).card
      = (a + 1) * ((b + 1) * (catalanPathFinset k n).card) := by ring
    _ = (a + 1) * a.choose n := by rw [mul_card_catalanPathFinset_eq_choose]
    _ = (a + 1) * a.choose b := by rw [← Nat.choose_symm_of_eq_add hab]
    _ = (a + 1).choose (b + 1) * (b + 1) := Nat.add_one_mul_choose_eq a b
    _ = (a + 1).choose n * (b + 1) := by rw [← Nat.choose_symm_of_eq_add hab1]
    _ = ((a + 1) * Nat.raneyCatalan ((k : ℕ) + 1) n) * (b + 1) := by
      rw [Nat.mul_raneyCatalan_eq_choose]
    _ = (a + 1) * (b + 1) * Nat.raneyCatalan ((k : ℕ) + 1) n := by ring

/-- Canonical Catalan bridge: at $k = 1$, the number of Dyck paths in `catalanPathFinset 1 n`
equals Mathlib's `catalan n`. -/
theorem card_catalanPathFinset_one_eq_catalan (n : ℕ) :
    (catalanPathFinset 1 n).card = catalan n := by
  simpa using (card_catalanPathFinset_eq_raneyCatalan 1 n).trans (Nat.raneyCatalan_two n)

/-- Functional equation $C(x) = (1 - x C(x)^k)^{-1}$ for unweighted $k$-Catalan paths. -/
theorem catalanSeries_const_one_eq (k : ℕ+) :
    catalanSeries k (fun _ ↦ 1) = (1 - X * catalanSeries k (fun _ ↦ 1) ^ (k : ℕ))⁻¹ := by
  have h := catalanSeries_eq k (fun _ ↦ 1)
  rwa [weightSeries_const_one, subst_inv_one_sub_X (by simp)] at h

/-- Cleared-denominator functional equation $(1 - x C(x)^k) C(x) = 1$ for unweighted $k$-Catalan
paths. -/
theorem catalanSeries_const_one_mul (k : ℕ+) :
    (1 - X * catalanSeries k (fun _ ↦ 1) ^ (k : ℕ)) * catalanSeries k (fun _ ↦ 1) = 1 := by
  nth_rw 2 [catalanSeries_const_one_eq k]
  exact PowerSeries.mul_inv_cancel _ (by simp)

/-- Boundary counterexample at $n = 0$ for the $m \ell$-weighted $k$-Catalan sum:
the weighted sum is `1` whereas the $\sum_{i=1}^0$ formula evaluates to `0`. -/
theorem cor_cat2_erratum_at_zero (k : ℕ+) (m : ℂ) :
    catalanWeightedSum k (fun ℓ ↦ m * (ℓ : ℂ)) 0 = 1 ∧
      (((k : ℕ) * 0 + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Icc 1 0, ((((k : ℕ) * 0 + 1).choose i : ℕ) : ℂ) *
          (((0 + i - 1).choose (0 - i) : ℕ) : ℂ) * m ^ i = 0 ∧
      catalanWeightedSum k (fun ℓ ↦ m * (ℓ : ℂ)) 0 ≠
        (((k : ℕ) * 0 + 1 : ℕ) : ℂ)⁻¹ *
          ∑ i ∈ Icc 1 0, ((((k : ℕ) * 0 + 1).choose i : ℕ) : ℂ) *
            (((0 + i - 1).choose (0 - i) : ℕ) : ℂ) * m ^ i := by
  have hL : catalanWeightedSum k (fun ℓ ↦ m * (ℓ : ℂ)) 0 = 1 := catalanWeightedSum_zero k _
  have hR : (((k : ℕ) * 0 + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Icc 1 0,
      ((((k : ℕ) * 0 + 1).choose i : ℕ) : ℂ) * (((0 + i - 1).choose (0 - i) : ℕ) : ℂ) *
        m ^ i = 0 := by simp
  exact ⟨hL, hR, by rw [hL, hR]; exact one_ne_zero⟩

/-- Base value $n = 0$ of the $m \ell$-weighted $k$-Catalan sum: `catalanWeightedSum` equals `1`. -/
theorem catalanWeightedSum_mul_id_zero (k : ℕ+) (m : ℂ) :
    catalanWeightedSum k (fun ℓ ↦ m * (ℓ : ℂ)) 0 = 1 :=
  catalanWeightedSum_zero k _

/-- Closed-form binomial sum for `catalanWeightedSum k (fun ℓ ↦ m * ℓ) n` when $1 \le n$. -/
theorem catalanWeightedSum_mul_id_of_pos (k : ℕ+) (m : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    catalanWeightedSum k (fun ℓ ↦ m * (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Icc 1 n, ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
          (((n + i - 1).choose (n - i) : ℕ) : ℂ) * m ^ i := by
  rw [catalanWeightedSum_eq, weightSeries_mul_id, add_comm 1 _,
    add_pow (C m * X * (1 - (X : ℂ⟦X⟧))⁻¹ ^ 2) 1 ((k : ℕ) * n + 1), map_sum]
  congr 1
  have hterm (i : ℕ) :
      coeff n ((C m * X * (1 - (X : ℂ⟦X⟧))⁻¹ ^ 2) ^ i *
        (1 : ℂ⟦X⟧) ^ ((k : ℕ) * n + 1 - i) * (((k : ℕ) * n + 1).choose i : ℂ⟦X⟧)) =
      if 1 ≤ i ∧ i ≤ n then
        ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) * (((n + i - 1).choose (n - i) : ℕ) : ℂ) * m ^ i
      else 0 := by
    rw [one_pow, mul_one, mul_comm _ ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ⟦X⟧),
      ← map_natCast (C (R := ℂ)), coeff_C_mul]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [show n ≠ 0 by omega]
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      rw [mul_pow, mul_pow, ← map_pow C, ← pow_mul,
        show C (m ^ i) * X ^ i * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (2 * i) =
          X ^ i * (C (m ^ i) * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (2 * i)) by ring,
        PowerSeries.coeff_X_pow_mul']
      by_cases hin : i ≤ n
      · rw [ite_eq_left hin, ite_eq_left ⟨hi1, hin⟩, coeff_C_mul,
          show 2 * i = (2 * i - 1) + 1 by omega, coeff_inv_one_sub_X_pow (2 * i - 1) (n - i),
          show (2 * i - 1 + (n - i)).choose (2 * i - 1) = (n + i - 1).choose (n - i) by
            rw [show 2 * i - 1 + (n - i) = n + i - 1 by omega,
              ← Nat.choose_symm (by omega : 2 * i - 1 ≤ n + i - 1),
              show n + i - 1 - (2 * i - 1) = n - i by omega]]
        ring
      · rw [ite_eq_right hin, ite_eq_right (fun h ↦ hin h.2), mul_zero]
  simp_rw [hterm]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Icc]
  have hk : n ≤ (k : ℕ) * n := Nat.le_mul_of_pos_left n k.pos
  omega

/-- Functional equation $C(x) = 1 + m x C(x)^k (1 - x C(x)^k)^{-2}$ for $f(\ell) = m \ell$. -/
theorem catalanSeries_mul_id_eq (k : ℕ+) (m : ℂ) :
    catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) =
      1 + PowerSeries.C m * X * catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) ^ (k : ℕ) *
        (1 - X * catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) ^ (k : ℕ))⁻¹ ^ 2 := by
  let C := catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ))
  let u := X * C ^ (k : ℕ)
  have hu : constantCoeff u = 0 := by simp [u]
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have h := catalanSeries_eq k (fun ℓ ↦ m * (ℓ : ℂ))
  change C = (weightSeries (fun ℓ ↦ m * (ℓ : ℂ))).subst u at h
  rw [weightSeries_mul_id, ← coe_substAlgHom hsub, map_add, map_one, map_mul, map_mul,
    map_pow, substAlgHom_X, coe_substAlgHom, subst_C_eq, subst_inv_one_sub_X hu] at h
  simpa only [C, u, mul_assoc] using h

/-- Cleared-denominator functional equation $(1 - x C(x)^k)^2 C(x) = (1 - x C(x)^k)^2 + m x C(x)^k$
for $f(\ell) = m \ell$. -/
theorem catalanSeries_mul_id_mul_sq (k : ℕ+) (m : ℂ) :
    (1 - X * catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) ^ (k : ℕ)) ^ 2 *
        catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) =
      (1 - X * catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) ^ (k : ℕ)) ^ 2 +
        C m * X * catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ)) ^ (k : ℕ) := by
  let C := catalanSeries k (fun ℓ ↦ m * (ℓ : ℂ))
  let u := X * C ^ (k : ℕ)
  have hC : C = 1 + PowerSeries.C m * u * (1 - u)⁻¹ ^ 2 := by
    simpa only [C, u, mul_assoc] using catalanSeries_mul_id_eq k m
  have hinv : (1 - u) * (1 - u)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [u])
  calc (1 - u) ^ 2 * C = (1 - u) ^ 2 + PowerSeries.C m * u * ((1 - u) * (1 - u)⁻¹) ^ 2 := by
        rw [hC]; ring
    _ = (1 - X * C ^ (k : ℕ)) ^ 2 + PowerSeries.C m * X * C ^ (k : ℕ) := by
        rw [hinv, one_pow, mul_one]; dsimp only [u]; ring

/-- Closed-form binomial sum for `catalanWeightedSum k (fun ℓ ↦ 1 + m * ℓ) n`, valid for all
$n \ge 0$. -/
theorem catalanWeightedSum_one_add_mul_id (k : ℕ+) (m : ℂ) (n : ℕ) :
    catalanWeightedSum k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ range (n + 1), ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
          ((((2 * (k : ℕ) + 1) * n - i + 1).choose (n - i) : ℕ) : ℂ) * (m - 1) ^ i := by
  have hkn : n ≤ (k : ℕ) * n + 1 := le_trans (Nat.le_mul_of_pos_left n k.pos) (Nat.le_succ _)
  rw [catalanWeightedSum_eq, weightSeries_one_add_mul_id, mul_pow, ← pow_mul,
    show 2 * ((k : ℕ) * n + 1) = (2 * (k : ℕ) * n + 1) + 1 by ring,
    coeff_one_add_C_mul_X_pow_mul_inv (m - 1) hkn]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show (2 * (k : ℕ) * n + 1 + n - i).choose (2 * (k : ℕ) * n + 1) =
      ((2 * (k : ℕ) + 1) * n - i + 1).choose (n - i) by
    have hsum : 2 * (k : ℕ) * n + 1 + n - i = (2 * (k : ℕ) + 1) * n - i + 1 := by
      rw [add_mul, one_mul]; omega
    rw [hsum, ← Nat.choose_symm (by rw [add_mul, one_mul]; omega),
      show (2 * (k : ℕ) + 1) * n - i + 1 - (2 * (k : ℕ) * n + 1) = n - i by
        rw [add_mul, one_mul]; omega]]

/-- Functional equation $C(x) = (1 + (m - 1) x C(x)^k) (1 - x C(x)^k)^{-2}$ for
$f(\ell) = 1 + m \ell$. -/
theorem catalanSeries_one_add_mul_id_eq (k : ℕ+) (m : ℂ) :
    catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) =
      (1 + C (m - 1) * X * catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) ^ (k : ℕ)) *
        (1 - X * catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) ^ (k : ℕ))⁻¹ ^ 2 := by
  let C := catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ))
  let u := X * C ^ (k : ℕ)
  have hu : constantCoeff u = 0 := by simp [u]
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have h := catalanSeries_eq k (fun ℓ ↦ 1 + m * (ℓ : ℂ))
  change C = (weightSeries (fun ℓ ↦ 1 + m * (ℓ : ℂ))).subst u at h
  rw [weightSeries_one_add_mul_id, ← coe_substAlgHom hsub, map_mul, map_add, map_one,
    map_mul, map_pow, substAlgHom_X, coe_substAlgHom, subst_C_eq, subst_inv_one_sub_X hu] at h
  simpa only [C, u, mul_assoc] using h

/-- Cleared-denominator functional equation $(1 - x C(x)^k)^2 C(x) = 1 + (m - 1) x C(x)^k$ for
$f(\ell) = 1 + m \ell$. -/
theorem catalanSeries_one_add_mul_id_mul_sq (k : ℕ+) (m : ℂ) :
    (1 - X * catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) ^ (k : ℕ)) ^ 2 *
        catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) =
      1 + C (m - 1) * X * catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ)) ^ (k : ℕ) := by
  let C := catalanSeries k (fun ℓ ↦ 1 + m * (ℓ : ℂ))
  let u := X * C ^ (k : ℕ)
  have hC : C = (1 + PowerSeries.C (m - 1) * u) * (1 - u)⁻¹ ^ 2 := by
    simpa only [C, u, mul_assoc] using catalanSeries_one_add_mul_id_eq k m
  have hinv : (1 - u) * (1 - u)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [u])
  calc (1 - u) ^ 2 * C = (1 + PowerSeries.C (m - 1) * u) * ((1 - u) * (1 - u)⁻¹) ^ 2 := by
        rw [hC]; ring
    _ = 1 + PowerSeries.C (m - 1) * X * C ^ (k : ℕ) := by
        rw [hinv, one_pow, mul_one]; dsimp only [u]; ring

/-- Closed-form binomial identity $\frac{1}{kn + 1} \binom{(2k + 1)n + 1}{n}$ for
`catalanWeightedSum k (fun ℓ ↦ 1 + ℓ) n`. -/
theorem catalanWeightedSum_one_add_id (k : ℕ+) (n : ℕ) :
    catalanWeightedSum k (fun ℓ ↦ 1 + (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ * ((((2 * (k : ℕ) + 1) * n + 1).choose n : ℕ) : ℂ) := by
  have h := catalanWeightedSum_one_add_mul_id k 1 n
  simp only [one_mul, sub_self] at h
  rw [h, sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · intro hnot
    exact False.elim (hnot (mem_range.mpr (Nat.succ_pos n)))

end Corollaries

end Papers.arxiv_2501_01152
