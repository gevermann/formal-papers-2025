module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02432.CycleIndex
public import Papers.arxiv_2502_02432.Defs
public import Papers.arxiv_2502_02432.ModularDefs

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Quasimodular Representations of the $\widehat{A}$- and $L$-Genera

This module proves Pólya's cycle index generating function identity, the formal exponential
generating function identities for the $\widehat{A}$- and $L$-genera in $\mathbb{Q}\llbracket X
\rrbracket$, the partition trace Theorem (`thm_1_4_quasimodular_genera`), and the explicit
low-degree topological and quasimodular examples from
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`).

## Main declarations

* `Papers.arxiv_2502_02432.lemma_3_1_polya_gen_function`: Pólya's exponential generating
  function for symmetric-group cycle index polynomials, together with `symmCycleIndex_one_eq`,
  `symmCycleIndex_two_eq`, and `symmCycleIndex_three_eq`.
* `Papers.arxiv_2502_02432.formalAHatSeries_eq_subst_exp`,
  `Papers.arxiv_2502_02432.formalCoshOneSeries_eq_subst_exp`,
  `Papers.arxiv_2502_02432.formalLSeries_eq_subst_exp`: formal Bernoulli
  exponential generating function identities in $\mathbb{Q}\llbracket X \rrbracket$.
* `Papers.arxiv_2502_02432.powerSumCoeff_subst_exp`,
  `Papers.arxiv_2502_02432.bernoulli_two_mul_ne_zero_local`,
  `Papers.arxiv_2502_02432.bernoulliModifiedCoeff_formalAHatSeries`,
  `Papers.arxiv_2502_02432.bernoulliModifiedCoeff_formalLSeries`,
  `Papers.arxiv_2502_02432.thm_1_4_quasimodular_genera`,
  `Papers.arxiv_2502_02432.thm_1_4_quasimodular_genera_aHat`,
  `Papers.arxiv_2502_02432.thm_1_4_quasimodular_genera_lGenus`: partition power-sum expansion and
  the quasimodular trace formulas $\widehat{\mathcal{A}}_k(\tau) = \mathrm{Tr}_k(\phi_{\widehat{A}};
  \tau)$ and $\mathcal{L}_k(\tau) = \mathrm{Tr}_k(\phi_L; \tau)$.
* `Papers.arxiv_2502_02432.aHatPoly_zero`–`Papers.arxiv_2502_02432.aHatPoly_three`,
  `Papers.arxiv_2502_02432.lGenusPoly_zero`–`Papers.arxiv_2502_02432.lGenusPoly_three`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_three_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_four_eq`,
  `Papers.arxiv_2502_02432.aHatPoly_three_eq`,
  `Papers.arxiv_2502_02432.aHatPoly_four_eq`: explicit low-degree evaluations.

## Source correspondence

Corresponds to Section 1 (Theorem 1.4 and low-degree examples) and Section 3.1–3.2 (Lemma 3.1,
Example, equation `(3.2)` and the unnumbered displays at lines 804–807, and the proof of
Theorem 1.4) of `GenusJacobi_Revision.tex`.

## Formalization notes

None (see `Papers.arxiv_2502_02432.ModularDefs` for the corrected exponent $m_j$ in `phiL`).
-/

public section

namespace Papers.arxiv_2502_02432

open Finset
open UpperHalfPlane hiding I
open scoped Nat PowerSeries UpperHalfPlane

/-! ### 1. Pólya's Cycle Index Generating Function and Examples -/

section PolyaCycleIndex

/-- Pólya's exponential generating function for the symmetric-group cycle index polynomials over any
commutative $\mathbb{Q}$-algebra:
$\sum_{k \ge 0} Z(\mathfrak{S}_k; x) X^k = \exp\bigl(\sum_{k \ge 1} x_k X^k / k\bigr)$. -/
theorem lemma_3_1_polya_gen_function {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndexSeries x =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun k ↦ if k = 0 then 0 else x k * algebraMap ℚ R (k : ℚ)⁻¹) := by
  rw [symmCycleIndexSeries_eq_subst_exp x]
  congr 1
  ext k
  simp only [PowerSeries.coeff_mk]
  split_ifs with hk
  · rfl
  · rw [mul_comm]

/-- Degree-$1$ cycle index evaluation $Z(\mathfrak{S}_1; x) = x_1$. -/
theorem symmCycleIndex_one_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 1 x = x 1 :=
  symmCycleIndex_one x

/-- Degree-$2$ cycle index evaluation $Z(\mathfrak{S}_2; x) = \frac{1}{2!}(x_1^2 + x_2)$. -/
theorem symmCycleIndex_two_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 2 x = algebraMap ℚ R (1 / 2) * (x 1 ^ 2 + x 2) :=
  symmCycleIndex_two x

/-- Degree-$3$ cycle index evaluation
$Z(\mathfrak{S}_3; x) = \frac{1}{3!}(x_1^3 + 3 x_1 x_2 + 2 x_3)$. -/
theorem symmCycleIndex_three_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 3 x =
      algebraMap ℚ R (1 / 6) * (x 1 ^ 3 + 3 * x 1 * x 2 + 2 * x 3) :=
  symmCycleIndex_three x

end PolyaCycleIndex

/-! ### 2. Formal Exponential Generating Function Identities -/

section FormalEGF

private lemma expand_subst_ps {p : ℕ} (hp : p ≠ 0) {f g : ℚ⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.expand p hp (f.subst g) = f.subst (PowerSeries.expand p hp g) := by
  have hg' : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.expand_apply, PowerSeries.expand_apply,
    PowerSeries.subst_comp_subst_apply hg' (PowerSeries.HasSubst.X_pow hp)]

private lemma rescale_subst_ps {A : Type*} [CommRing A] (r : A) {f g : A⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.rescale r (f.subst g) = f.subst (PowerSeries.rescale r g) := by
  have hg' : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hg' (PowerSeries.HasSubst.smul_X' r)]

private lemma exp_subst_add_ps {g₁ g₂ : ℚ⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0) :
    (PowerSeries.exp ℚ).subst (g₁ + g₂) =
      (PowerSeries.exp ℚ).subst g₁ * (PowerSeries.exp ℚ).subst g₂ := by
  have hg12 : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by rw [map_add, hg₁, hg₂, add_zero]
  have hcL : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (g₁ + g₂)) = 1 :=
    PowerSeries.constantCoeff_subst_exp hg12
  have hc1 : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst g₁) = 1 :=
    PowerSeries.constantCoeff_subst_exp hg₁
  have hc2 : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst g₂) = 1 :=
    PowerSeries.constantCoeff_subst_exp hg₂
  have hcR : PowerSeries.constantCoeff
      ((PowerSeries.exp ℚ).subst g₁ * (PowerSeries.exp ℚ).subst g₂) = 1 := by
    rw [map_mul, hc1, hc2, one_mul]
  rw [← PowerSeries.logOf_inj hcL hcR, PowerSeries.logOf_subst_exp hg12,
    PowerSeries.logOf_mul hc1 hc2, PowerSeries.logOf_subst_exp hg₁,
    PowerSeries.logOf_subst_exp hg₂]

private lemma derivative_rescale_ps (a : ℚ) (f : ℚ⟦X⟧) :
    d⁄dX (PowerSeries.rescale a f) = a • PowerSeries.rescale a (d⁄dX f) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    smul_eq_mul, pow_succ']
  ring

private lemma X_mul_expand_formalSinhSeries :
    PowerSeries.X * PowerSeries.expand 2 two_ne_zero formalSinhSeries =
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
        PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
      simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply]
      have hneg : (-1 / 2 : ℚ) ^ (2 * n + 1 + 1) = (1 / 2 : ℚ) ^ (2 * n + 1 + 1) := by
        rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num]
        exact Even.neg_pow ⟨n + 1, by omega⟩ (1 / 2 : ℚ)
      rw [hneg]
      ring
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, coeff_formalSinhSeries]
    simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hpow1 : (1 / 2 : ℚ) ^ (2 * k + 1) = 1 / 2 * (1 / 4 : ℚ) ^ k := by
      rw [pow_succ', pow_mul]; norm_num
    have hpow2 : (-1 / 2 : ℚ) ^ (2 * k + 1) = -(1 / 2 * (1 / 4 : ℚ) ^ k) := by
      rw [pow_succ', pow_mul]; norm_num
    have h4 : (1 / 4 : ℚ) ^ k = ((4 : ℚ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow1, hpow2, h4]
    simp only [one_div, mul_inv]
    ring

private lemma X_mul_expand_formalSinhOneSeries :
    PowerSeries.X * PowerSeries.expand 2 two_ne_zero formalSinhOneSeries =
      (1 / 2 : ℚ) • (PowerSeries.exp ℚ - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp
    | succ n =>
      have hev : Even (2 * n + 1 + 1) := ⟨n + 1, by omega⟩
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
      simp only [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, hev.neg_one_pow]
      ring
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, coeff_formalSinhOneSeries]
    simp only [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Odd.neg_one_pow ⟨k, rfl⟩]
    ring

private lemma expand_formalCoshOneSeries :
    PowerSeries.expand 2 two_ne_zero formalCoshOneSeries =
      (1 / 2 : ℚ) • (PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hev : Even (2 * k) := ⟨k, two_mul k⟩
    rw [PowerSeries.coeff_expand_mul, coeff_formalCoshOneSeries]
    simp only [PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, hev.neg_one_pow]
    ring
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
    simp only [PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Odd.neg_one_pow ⟨k, rfl⟩]
    ring

private lemma X_mul_cancel_ps {f g : ℚ⟦X⟧} (h : PowerSeries.X * f = PowerSeries.X * g) :
    f = g := by
  ext n
  simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

private lemma formalSinhSeries_mul_formalAHatSeries_aux :
    (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) *
        (PowerSeries.exp ℚ).subst
          (PowerSeries.mk fun m ↦ if m = 0 then 0 else -bernoulli m / (m * m.factorial)) =
      PowerSeries.X := by
  let g : ℚ⟦X⟧ :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else -bernoulli m / (m * m.factorial)
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hXg : PowerSeries.X * d⁄dX g = 1 - bernoulliPowerSeries ℚ := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_zero_one,
        bernoulliPowerSeries, PowerSeries.coeff_mk]
      simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        map_sub, PowerSeries.coeff_one, ite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero m)]
      simp only [zero_sub, bernoulliPowerSeries, PowerSeries.coeff_mk,
        Algebra.algebraMap_self, RingHom.id_apply, g, Nat.succ_ne_zero, ↓reduceIte]
      have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; rfl
      rw [hcast] at hm0 ⊢
      field_simp [hm0]
  let k : ℚ⟦X⟧ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
  have hk_mul : k * PowerSeries.exp ℚ = 1 := by
    have h := PowerSeries.rescale_exp_mul_rescale_neg_exp (1 : ℚ)
    rw [PowerSeries.rescale_one, RingHom.id_apply, mul_comm] at h
    exact h
  have hk_bern : (1 - k) * bernoulliPowerSeries ℚ = PowerSeries.X * k := by
    have h1k : 1 - k = k * (PowerSeries.exp ℚ - 1) := by
      rw [mul_sub, mul_one, hk_mul]
    rw [h1k, mul_assoc, mul_comm (PowerSeries.exp ℚ - 1),
      bernoulliPowerSeries_mul_exp_sub_one ℚ, mul_comm]
  have hdk : d⁄dX (1 - k) = k := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub]
    simp only [k, derivative_rescale_ps, PowerSeries.derivative_exp]
    rw [_root_.neg_smul, one_smul, neg_neg]
  let y : ℚ⟦X⟧ := (1 - k) * (PowerSeries.exp ℚ).subst g
  have hdy : PowerSeries.X * d⁄dX y = y := by
    have hde : d⁄dX ((PowerSeries.exp ℚ).subst g) = (PowerSeries.exp ℚ).subst g * d⁄dX g := by
      rw [PowerSeries.derivative_subst hg_sub, PowerSeries.derivative_exp]
    calc PowerSeries.X * d⁄dX y
        = PowerSeries.X * ((1 - k) * ((PowerSeries.exp ℚ).subst g * d⁄dX g) +
            (PowerSeries.exp ℚ).subst g * k) := by
          simp only [y, Derivation.leibniz, hde, hdk, smul_eq_mul, add_comm]
      _ = (PowerSeries.exp ℚ).subst g *
            (PowerSeries.X * k + (1 - k) * (PowerSeries.X * d⁄dX g)) := by
          ring
      _ = (PowerSeries.exp ℚ).subst g * (PowerSeries.X * k + (1 - k) -
            (1 - k) * bernoulliPowerSeries ℚ) := by
          rw [hXg]; ring
      _ = y := by rw [hk_bern]; dsimp only [y]; ring
  have hy1 : PowerSeries.coeff 1 y = 1 := by
    have hc1 : PowerSeries.constantCoeff (1 - k) = 0 := by
      simp [k]
    have h1k1 : PowerSeries.coeff 1 (1 - k) = 1 := by
      simp [k, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    rw [PowerSeries.coeff_one_mul, PowerSeries.constantCoeff_subst_exp hg0, hc1, mul_zero,
      add_zero, h1k1, mul_one]
  ext n
  rcases n with _ | _ | m
  · have h0 := congrArg (PowerSeries.coeff 0) hdy.symm
    simp [PowerSeries.coeff_zero_X_mul] at h0 ⊢
  · simpa [hy1]
  · have hcoeff := congrArg (PowerSeries.coeff (m + 2)) hdy
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcoeff
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmul0 : ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 2) y = 0 := by
      push_cast at hcoeff ⊢
      linarith
    have hy0 : PowerSeries.coeff (m + 2) y = 0 := (mul_eq_zero.mp hmul0).resolve_left hm1
    simpa [PowerSeries.coeff_X] using hy0

/-- Exponential generating function identity for the formal $\widehat{A}$-series in
$\mathbb{Q}\llbracket X \rrbracket$:
$Q_{\widehat{A}}(X) = \exp\bigl(-\sum_{j=1}^\infty \frac{B_{2j}}{(2j)(2j)!} X^j\bigr)$. -/
theorem formalAHatSeries_eq_subst_exp :
    formalAHatSeries =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun j ↦
          if j = 0 then 0 else -bernoulli (2 * j) / ((2 * j) * (2 * j).factorial)) := by
  let hA : ℚ⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else -bernoulli (2 * j) / ((2 * j) * (2 * j).factorial)
  let g : ℚ⟦X⟧ := PowerSeries.mk fun m ↦
    if m = 0 then 0 else -bernoulli m / (m * m.factorial)
  have hhA0 : PowerSeries.constantCoeff hA = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hPhi_hA : PowerSeries.expand 2 two_ne_zero hA = g - (1 / 2 : ℚ) • PowerSeries.X := by
    rw [eq_sub_iff_add_eq]
    ext m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · cases j with
      | zero => simp [hA, g]
      | succ r =>
        simp only [map_add, PowerSeries.coeff_expand_mul, PowerSeries.coeff_smul,
          PowerSeries.coeff_X, smul_eq_mul, hA, g, PowerSeries.coeff_mk, Nat.succ_ne_zero,
          ↓reduceIte, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        simp [show 2 * (r + 1) ≠ 1 by omega]
    · cases j with
      | zero =>
        simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X, smul_eq_mul, mul_zero,
          g, hA]
        rw [PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), zero_add,
          PowerSeries.coeff_mk]
        norm_num [Nat.factorial]
      | succ r =>
        have hodd : Odd (2 * (r + 1) + 1) := ⟨r + 1, rfl⟩
        have hlt : 1 < 2 * (r + 1) + 1 := by omega
        simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X, smul_eq_mul, g, hA]
        rw [PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega),
          ite_eq_right fun h ↦ absurd h (by omega), mul_zero, add_zero,
          PowerSeries.coeff_mk, ite_eq_right fun h ↦ absurd h (by omega),
          bernoulli_eq_zero_of_odd hodd hlt]
        simp
  have hexp_half : (PowerSeries.exp ℚ).subst ((-1 / 2 : ℚ) • PowerSeries.X) =
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) :=
    (PowerSeries.rescale_eq_subst (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).symm
  have hPhi_A : PowerSeries.expand 2 two_ne_zero ((PowerSeries.exp ℚ).subst hA) =
      (PowerSeries.exp ℚ).subst g * PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) := by
    rw [expand_subst_ps two_ne_zero hhA0, hPhi_hA, sub_eq_add_neg, ← _root_.neg_smul,
      show -(1 / 2 : ℚ) = -1 / 2 by norm_num,
      exp_subst_add_ps hg0 (by simp), hexp_half]
  have hmul1 : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) = 1 := by
    have h := PowerSeries.rescale_exp_mul_rescale_neg_exp (1 / 2 : ℚ)
    rw [show -(1 / 2 : ℚ) = -(2⁻¹ : ℚ) by norm_num] at h
    simpa [show (-1 / 2 : ℚ) = -(2⁻¹ : ℚ) by norm_num] using h
  have hmul2 : PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) =
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
    rw [PowerSeries.rescale_exp_mul_self]
    norm_num
  have hprod : formalSinhSeries * (PowerSeries.exp ℚ).subst hA = 1 := by
    refine PowerSeries.expand_injective 2 two_ne_zero ?_
    refine X_mul_cancel_ps ?_
    rw [map_one, mul_one, map_mul, ← mul_assoc, X_mul_expand_formalSinhSeries, hPhi_A]
    calc (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
            PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)) *
          ((PowerSeries.exp ℚ).subst g * PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))
        = (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
              PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) -
            PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) *
              PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)) *
            (PowerSeries.exp ℚ).subst g := by ring
      _ = (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) * (PowerSeries.exp ℚ).subst g := by
          rw [hmul1, hmul2]
      _ = PowerSeries.X := formalSinhSeries_mul_formalAHatSeries_aux
  refine isUnit_formalSinhSeries.mul_left_cancel ?_
  rw [formalSinhSeries_mul_formalAHatSeries]
  exact hprod.symm

private lemma formalSinhOneSeries_mul_formalCoshOneSeries :
    formalSinhOneSeries * formalCoshOneSeries =
      PowerSeries.rescale (4 : ℚ) formalSinhOneSeries := by
  refine PowerSeries.expand_injective 2 two_ne_zero ?_
  refine X_mul_cancel_ps ?_
  rw [map_mul, ← mul_assoc, X_mul_expand_formalSinhOneSeries, expand_formalCoshOneSeries]
  have hres : PowerSeries.rescale (2 : ℚ)
      (PowerSeries.X * PowerSeries.expand 2 two_ne_zero formalSinhOneSeries) =
      (2 : ℚ) • (PowerSeries.X * PowerSeries.expand 2 two_ne_zero
        (PowerSeries.rescale (4 : ℚ) formalSinhOneSeries)) := by
    ext n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · simp only [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]
        have hpow : (2 : ℚ) ^ (2 * k + 1) = (2 : ℚ) * (4 : ℚ) ^ k := by
          rw [pow_succ', pow_mul]
          norm_num
        rw [hpow]
        ring
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega),
          PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
        ring
  have hres2 : PowerSeries.rescale (2 : ℚ)
      ((1 / 2 : ℚ) • (PowerSeries.exp ℚ - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ))) =
      (1 / 2 : ℚ) • (PowerSeries.rescale 2 (PowerSeries.exp ℚ) -
        PowerSeries.rescale (-2 : ℚ) (PowerSeries.exp ℚ)) := by
    ext n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, map_sub, smul_eq_mul]
    have hpow : (2 : ℚ) ^ n * (-1 : ℚ) ^ n = (-2 : ℚ) ^ n := by
      rw [← mul_pow]
      norm_num
    calc (2 : ℚ) ^ n * ((1 / 2 : ℚ) * (PowerSeries.coeff n (PowerSeries.exp ℚ) -
          (-1 : ℚ) ^ n * PowerSeries.coeff n (PowerSeries.exp ℚ)))
        = (1 / 2 : ℚ) * ((2 : ℚ) ^ n * PowerSeries.coeff n (PowerSeries.exp ℚ) -
            ((2 : ℚ) ^ n * (-1 : ℚ) ^ n) * PowerSeries.coeff n (PowerSeries.exp ℚ)) := by
          ring
      _ = (1 / 2 : ℚ) * ((2 : ℚ) ^ n * PowerSeries.coeff n (PowerSeries.exp ℚ) -
            (-2 : ℚ) ^ n * PowerSeries.coeff n (PowerSeries.exp ℚ)) := by
          rw [hpow]
  have hhalf : (1 / 2 : ℚ) • PowerSeries.rescale (2 : ℚ)
      (PowerSeries.X * PowerSeries.expand 2 two_ne_zero formalSinhOneSeries) =
      PowerSeries.X * PowerSeries.expand 2 two_ne_zero
        (PowerSeries.rescale (4 : ℚ) formalSinhOneSeries) := by
    rw [hres, smul_smul]; norm_num
  rw [← hhalf, X_mul_expand_formalSinhOneSeries, hres2, smul_smul]
  have he1 : PowerSeries.exp ℚ * PowerSeries.exp ℚ =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) := by
    simpa [PowerSeries.rescale_one] using PowerSeries.rescale_exp_mul_self (1 : ℚ)
  have he2 : PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) =
      PowerSeries.rescale (-2 : ℚ) (PowerSeries.exp ℚ) := by
    rw [PowerSeries.rescale_exp_mul_self]; norm_num
  have he_mul : (1 / 2 : ℚ) • (PowerSeries.exp ℚ -
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) *
      ((1 / 2 : ℚ) • (PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ))) =
      ((1 / 2 : ℚ) * (1 / 2 : ℚ)) • (PowerSeries.exp ℚ * PowerSeries.exp ℚ -
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  rw [he_mul, he1, he2]

private lemma rescale_four_formalSinhSeries :
    PowerSeries.rescale (4 : ℚ) formalSinhSeries = formalSinhOneSeries := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_formalSinhSeries, coeff_formalSinhOneSeries]
  have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [h4]

/-- Exponential representation of $\cosh(\sqrt{X})$ in $\mathbb{Q}\llbracket X \rrbracket$:
$\cosh(\sqrt{X}) = \exp\bigl(\sum_{j=1}^\infty \frac{4^j(4^j - 1) B_{2j}}{(2j)(2j)!} X^j\bigr)$. -/
theorem formalCoshOneSeries_eq_subst_exp :
    formalCoshOneSeries =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun j ↦
          if j = 0 then 0 else ((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 1) * bernoulli (2 * j)) /
            ((2 * j) * (2 * j).factorial)) := by
  let hA : ℚ⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else -bernoulli (2 * j) / ((2 * j) * (2 * j).factorial)
  have hhA0 : PowerSeries.constantCoeff hA = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hA_eq : formalAHatSeries = (PowerSeries.exp ℚ).subst hA := formalAHatSeries_eq_subst_exp
  have h4 : formalSinhOneSeries * PowerSeries.rescale (4 : ℚ) formalAHatSeries = 1 := by
    have h := congrArg (PowerSeries.rescale (4 : ℚ)) formalSinhSeries_mul_formalAHatSeries
    rwa [map_mul, map_one, rescale_four_formalSinhSeries] at h
  have h16 : PowerSeries.rescale (4 : ℚ) formalSinhOneSeries *
      PowerSeries.rescale (16 : ℚ) formalAHatSeries = 1 := by
    have h := congrArg (PowerSeries.rescale (4 : ℚ)) h4
    rwa [map_mul, map_one, PowerSeries.rescale_rescale, show (4 : ℚ) * 4 = 16 by norm_num] at h
  have hcosh_mul : formalCoshOneSeries * PowerSeries.rescale (16 : ℚ) formalAHatSeries =
      PowerSeries.rescale (4 : ℚ) formalAHatSeries := by
    refine isUnit_formalSinhOneSeries.mul_left_cancel ?_
    calc formalSinhOneSeries * (formalCoshOneSeries * PowerSeries.rescale (16 : ℚ) formalAHatSeries)
        = (formalSinhOneSeries * formalCoshOneSeries) *
            PowerSeries.rescale (16 : ℚ) formalAHatSeries := by ring
      _ = PowerSeries.rescale (4 : ℚ) formalSinhOneSeries *
            PowerSeries.rescale (16 : ℚ) formalAHatSeries := by
          rw [formalSinhOneSeries_mul_formalCoshOneSeries]
      _ = 1 := h16
      _ = formalSinhOneSeries * PowerSeries.rescale (4 : ℚ) formalAHatSeries := h4.symm
  have hc16 : PowerSeries.constantCoeff (PowerSeries.rescale (16 : ℚ) formalAHatSeries) = 1 := by
    simp
  have hlog := congrArg PowerSeries.logOf hcosh_mul
  rw [PowerSeries.logOf_mul constantCoeff_formalCoshOneSeries hc16,
    hA_eq, rescale_subst_ps 4 hhA0, rescale_subst_ps 16 hhA0,
    PowerSeries.logOf_subst_exp (by simp [hhA0]),
    PowerSeries.logOf_subst_exp (by simp [hhA0])] at hlog
  have hlog_eq : PowerSeries.logOf formalCoshOneSeries =
      PowerSeries.mk fun j ↦
        if j = 0 then 0 else ((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 1) * bernoulli (2 * j)) /
          ((2 * j) * (2 * j).factorial) := by
    rw [eq_sub_iff_add_eq.mpr hlog]
    ext j
    cases j with
    | zero => simp [hA]
    | succ m =>
      simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.succ_ne_zero,
        ↓reduceIte, hA]
      rw [show (16 : ℚ) ^ (m + 1) = (4 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (m + 1) by
        rw [← mul_pow]; norm_num]
      ring
  conv_lhs => rw [← PowerSeries.subst_exp_logOf constantCoeff_formalCoshOneSeries, hlog_eq]

/-- Exponential generating function identity for the formal $L$-series in
$\mathbb{Q}\llbracket X \rrbracket$:
$Q_L(X) = \exp\bigl(\sum_{j=1}^\infty \frac{4^j(4^j - 2) B_{2j}}{(2j)(2j)!} X^j\bigr)$. -/
theorem formalLSeries_eq_subst_exp :
    formalLSeries =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun j ↦
          if j = 0 then 0 else ((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 2) * bernoulli (2 * j)) /
            ((2 * j) * (2 * j).factorial)) := by
  let hA : ℚ⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else -bernoulli (2 * j) / ((2 * j) * (2 * j).factorial)
  let hC : ℚ⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else ((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 1) * bernoulli (2 * j)) /
      ((2 * j) * (2 * j).factorial)
  let hL : ℚ⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else ((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 2) * bernoulli (2 * j)) /
      ((2 * j) * (2 * j).factorial)
  have hhA0 : PowerSeries.constantCoeff hA = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hhC0 : PowerSeries.constantCoeff hC = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hhL : hL = hC + PowerSeries.rescale (4 : ℚ) hA := by
    ext j
    cases j with
    | zero => simp [hL, hC, hA]
    | succ m =>
      simp only [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.succ_ne_zero,
        ↓reduceIte, hL, hC, hA]
      ring
  have hrhs_eq : (PowerSeries.exp ℚ).subst hL =
      formalCoshOneSeries * PowerSeries.rescale (4 : ℚ) formalAHatSeries := by
    rw [hhL, exp_subst_add_ps hhC0 (by simp [hhA0]), formalCoshOneSeries_eq_subst_exp,
      formalAHatSeries_eq_subst_exp]
    change (PowerSeries.exp ℚ).subst hC * (PowerSeries.exp ℚ).subst (PowerSeries.rescale 4 hA) =
      (PowerSeries.exp ℚ).subst hC * PowerSeries.rescale 4 ((PowerSeries.exp ℚ).subst hA)
    rw [rescale_subst_ps 4 hhA0]
  have h4 : formalSinhOneSeries * PowerSeries.rescale (4 : ℚ) formalAHatSeries = 1 := by
    have h := congrArg (PowerSeries.rescale (4 : ℚ)) formalSinhSeries_mul_formalAHatSeries
    rwa [map_mul, map_one, rescale_four_formalSinhSeries] at h
  refine isUnit_formalSinhOneSeries.mul_left_cancel ?_
  rw [formalSinhOneSeries_mul_formalLSeries]
  change formalCoshOneSeries = formalSinhOneSeries * (PowerSeries.exp ℚ).subst hL
  rw [hrhs_eq]
  calc formalCoshOneSeries
      = (formalSinhOneSeries * PowerSeries.rescale (4 : ℚ) formalAHatSeries) *
          formalCoshOneSeries := by rw [h4, one_mul]
    _ = formalSinhOneSeries *
          (formalCoshOneSeries * PowerSeries.rescale (4 : ℚ) formalAHatSeries) := by ring

end FormalEGF

/-! ### 3. Partition Power-Sum Expansion and Quasimodular Trace Theorem -/

section QuasimodularTraceTheorem

/-- Explicit partition coefficient $\beta_F(\mu)$ for any formal characteristic series of the form
$Q(X) = \exp\bigl(\sum_{j \ge 1} c_j X^j\bigr)$. -/
theorem powerSumCoeff_subst_exp (c : ℕ → ℚ) {k : ℕ} (μ : k.Partition) :
    powerSumCoeff
        ((PowerSeries.exp ℚ).subst (PowerSeries.mk fun j ↦ if j = 0 then 0 else c j)) μ =
      ∏ j ∈ Finset.Icc 1 k,
        ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
          (c j) ^ TauCeti.partMultiplicity μ j := by
  let g : ℚ⟦X⟧ := PowerSeries.mk fun j ↦ if j = 0 then 0 else c j
  let Q : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst g
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hfactor : ∀ i : Fin k,
      PowerSeries.mk (fun n ↦ MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X i) ^ n) =
        (PowerSeries.exp (MvPolynomial (Fin k) ℚ)).subst
          (PowerSeries.mk fun j ↦
            if j = 0 then 0 else MvPolynomial.C (c j) * (MvPolynomial.X i) ^ j) := by
    intro i
    have h1 : PowerSeries.mk (fun n ↦
          MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X i) ^ n) =
        PowerSeries.rescale (MvPolynomial.X i) (Q.map MvPolynomial.C) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_map, mul_comm]
    have hexpC : (PowerSeries.exp ℚ).map (MvPolynomial.C (R := ℚ) (σ := Fin k)) =
        PowerSeries.exp (MvPolynomial (Fin k) ℚ) :=
      PowerSeries.map_exp _
    have hQmap : Q.map (MvPolynomial.C (R := ℚ) (σ := Fin k)) =
        (PowerSeries.exp (MvPolynomial (Fin k) ℚ)).subst
          (g.map (MvPolynomial.C (R := ℚ) (σ := Fin k))) := by
      have hms : (PowerSeries.subst g (PowerSeries.exp ℚ)).map
            (MvPolynomial.C (R := ℚ) (σ := Fin k)) =
          ((PowerSeries.exp ℚ).map (MvPolynomial.C (R := ℚ) (σ := Fin k))).subst
            (g.map (MvPolynomial.C (R := ℚ) (σ := Fin k))) :=
        PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg0) (PowerSeries.exp ℚ)
      exact hms.trans (by rw [hexpC])
    have hres_g : PowerSeries.rescale (MvPolynomial.X i) (g.map MvPolynomial.C) =
        PowerSeries.mk fun j ↦
          if j = 0 then 0 else MvPolynomial.C (c j) * (MvPolynomial.X i) ^ j := by
      refine PowerSeries.ext fun j ↦ ?_
      cases j with
      | zero => simp [g]
      | succ m =>
        dsimp only [g]
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk]
        simp only [Nat.succ_ne_zero, ↓reduceIte, mul_comm]
    rw [h1, hQmap,
      rescale_subst_ps _ (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, hg0, map_zero]),
      hres_g]
  refine powerSumCoeff_eq_of_coeff_eq Q k
    (fun ν ↦ ∏ j ∈ Finset.Icc 1 k,
      ((TauCeti.partMultiplicity ν j).factorial : ℚ)⁻¹ *
        (c j) ^ TauCeti.partMultiplicity ν j) ?_ μ
  rw [genusProdSeries_def]
  simp_rw [hfactor, coeff_prod_subst_exp_mk_C_mul_X_pow k c]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

/-- Nonvanishing of the even Bernoulli numbers $B_{2j}$ for $j \ge 1$. -/
theorem bernoulli_two_mul_ne_zero_local {j : ℕ} (hj : 1 ≤ j) : bernoulli (2 * j) ≠ 0 := by
  intro h0
  have hpos := Real.logCosCoeff_pos hj
  rw [Real.logCosCoeff_def hj, h0] at hpos
  simp at hpos

/-- Evaluation of the Bernoulli-modified partition coefficient for the $\widehat{A}$-genus:
$\beta_{\widehat{A}}^\star(\mu) = \phi_{\widehat{A}}(\mu)$. -/
theorem bernoulliModifiedCoeff_formalAHatSeries {k : ℕ} (μ : k.Partition) :
    bernoulliModifiedCoeff formalAHatSeries μ = phiAHat μ := by
  rw [bernoulliModifiedCoeff_def, formalAHatSeries_eq_subst_exp, powerSumCoeff_subst_exp,
    phiAHat_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hb0 : bernoulli (2 * j) ≠ 0 := bernoulli_two_mul_ne_zero_local hj1
  have hj0 : (2 * (j : ℚ)) ≠ 0 := by positivity
  rw [mul_assoc, ← mul_pow]
  congr 2
  field_simp [hb0, hj0]

/-- Evaluation of the Bernoulli-modified partition coefficient for Hirzebruch's $L$-genus:
$\beta_L^\star(\mu) = \phi_L(\mu)$. -/
theorem bernoulliModifiedCoeff_formalLSeries {k : ℕ} (μ : k.Partition) :
    bernoulliModifiedCoeff formalLSeries μ = phiL μ := by
  rw [bernoulliModifiedCoeff_def, formalLSeries_eq_subst_exp, powerSumCoeff_subst_exp,
    phiL_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hb0 : bernoulli (2 * j) ≠ 0 := bernoulli_two_mul_ne_zero_local hj1
  have hj0 : (2 * (j : ℚ)) ≠ 0 := by positivity
  rw [mul_assoc, ← mul_pow]
  congr 2
  field_simp [hb0, hj0]

/-- Quasimodular partition trace representation of the $\widehat{A}$-genus and $L$-genus: for
every $k \ge 1$ and $\tau \in \mathbb{H}$,
$\widehat{\mathcal{A}}_k(\tau) = \mathrm{Tr}_k(\phi_{\widehat{A}}; \tau)$ and
$\mathcal{L}_k(\tau) = \mathrm{Tr}_k(\phi_L; \tau)$. -/
theorem thm_1_4_quasimodular_genera {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    aHatQuasimodular k τ = partitionTrace (fun μ ↦ (phiAHat μ : ℂ)) k τ ∧
      lGenusQuasimodular k τ = partitionTrace (fun μ ↦ (phiL μ : ℂ)) k τ := by
  refine ⟨?_, ?_⟩
  · rw [aHatQuasimodular_def, quasimodularGenus_def, partitionTrace_of_pos _ hk τ,
      partitionTrace_of_pos _ hk τ]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [bernoulliModifiedCoeff_formalAHatSeries]
  · rw [lGenusQuasimodular_def, quasimodularGenus_def, partitionTrace_of_pos _ hk τ,
      partitionTrace_of_pos _ hk τ]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [bernoulliModifiedCoeff_formalLSeries]

/-- Quasimodular partition trace representation of the $\widehat{A}$-genus:
$\widehat{\mathcal{A}}_k(\tau) = \mathrm{Tr}_k(\phi_{\widehat{A}}; \tau)$ for $k \ge 1$. -/
theorem thm_1_4_quasimodular_genera_aHat {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    aHatQuasimodular k τ = partitionTrace (fun μ ↦ (phiAHat μ : ℂ)) k τ :=
  (thm_1_4_quasimodular_genera hk τ).1

/-- Quasimodular partition trace representation of the $L$-genus:
$\mathcal{L}_k(\tau) = \mathrm{Tr}_k(\phi_L; \tau)$ for $k \ge 1$. -/
theorem thm_1_4_quasimodular_genera_lGenus {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    lGenusQuasimodular k τ = partitionTrace (fun μ ↦ (phiL μ : ℂ)) k τ :=
  (thm_1_4_quasimodular_genera hk τ).2

end QuasimodularTraceTheorem

/-! ### 4. Low-Degree Topological Polynomials and Quasimodular Examples -/

section LowDegreeExamples

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma sum_Icc_mul_count_parts {k : ℕ} (μ : k.Partition) :
    ∑ j ∈ Finset.Icc 1 k, j * μ.parts.count j = k := by
  calc ∑ j ∈ Finset.Icc 1 k, j * μ.parts.count j
      = ∑ j ∈ Finset.Icc 1 k, μ.parts.count j • j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
    _ = μ.parts.sum := (Finset.sum_multiset_count_of_subset μ.parts _ fun j hj ↦ by
        rw [Multiset.mem_toFinset] at hj
        exact Finset.mem_Icc.mpr ⟨μ.parts_pos hj, Nat.Partition.le_of_mem_parts hj⟩).symm
    _ = k := μ.parts_sum

private lemma ofSums_parts_eq {k : ℕ} {l : Multiset ℕ} (hl : l.sum = k)
    (hpos : ∀ x ∈ l, x ≠ 0) : (Nat.Partition.ofSums k l hl).parts = l := by
  simp only [Nat.Partition.ofSums, Multiset.filter_eq_self]
  exact hpos

private lemma count_zero_parts_eq_zero {k : ℕ} (ν : k.Partition) : ν.parts.count 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h ↦ Nat.ne_of_gt (ν.parts_pos h) rfl

private def p2_2 : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {2} (by decide)
private def p2_11 : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {1, 1} (by decide)

private lemma p2_2_parts : p2_2.parts = {2} := ofSums_parts_eq _ (by decide)
private lemma p2_11_parts : p2_11.parts = {1, 1} := ofSums_parts_eq _ (by decide)

private def part2Equiv : Fin 2 ≃ (2 : ℕ).Partition where
  toFun := ![p2_2, p2_11]
  invFun μ := if μ.parts.count 2 = 1 then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv μ := by
    have hsum := sum_Icc_mul_count_parts μ
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton] at hsum
    ext j
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj
    · rw [count_zero_parts_eq_zero, count_zero_parts_eq_zero]
    · dsimp only
      split_ifs <;> simp [p2_2_parts, p2_11_parts] <;> omega
    · dsimp only
      split_ifs <;> simp [p2_2_parts, p2_11_parts] <;> omega
    · have hnot : j ∉ μ.parts := fun h ↦ by
        have := Nat.Partition.le_of_mem_parts h
        omega
      dsimp only
      split_ifs <;> simp [Multiset.count_eq_zero_of_notMem hnot, p2_2_parts, p2_11_parts] <;>
        omega

private def p3_3 : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {3} (by decide)
private def p3_21 : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {2, 1} (by decide)
private def p3_111 : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {1, 1, 1} (by decide)

private lemma p3_3_parts : p3_3.parts = {3} := ofSums_parts_eq _ (by decide)
private lemma p3_21_parts : p3_21.parts = {2, 1} := ofSums_parts_eq _ (by decide)
private lemma p3_111_parts : p3_111.parts = {1, 1, 1} := ofSums_parts_eq _ (by decide)

private def part3Equiv : Fin 3 ≃ (3 : ℕ).Partition where
  toFun := ![p3_3, p3_21, p3_111]
  invFun μ := if μ.parts.count 3 = 1 then 0 else if μ.parts.count 2 = 1 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv μ := by
    have hsum := sum_Icc_mul_count_parts μ
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
    ext j
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with
      rfl | rfl | rfl | rfl | hj
    · rw [count_zero_parts_eq_zero, count_zero_parts_eq_zero]
    · dsimp only
      split_ifs <;> simp [p3_3_parts, p3_21_parts, p3_111_parts] <;> omega
    · dsimp only
      split_ifs <;> simp [p3_3_parts, p3_21_parts, p3_111_parts] <;> omega
    · dsimp only
      split_ifs <;> simp [p3_3_parts, p3_21_parts, p3_111_parts] <;> omega
    · have hnot : j ∉ μ.parts := fun h ↦ by
        have := Nat.Partition.le_of_mem_parts h
        omega
      dsimp only
      split_ifs <;>
        simp [Multiset.count_eq_zero_of_notMem hnot, p3_3_parts, p3_21_parts, p3_111_parts] <;>
        omega

private def p4_4 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {4} (by decide)
private def p4_31 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {3, 1} (by decide)
private def p4_22 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 2} (by decide)
private def p4_211 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
private def p4_1111 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {1, 1, 1, 1} (by decide)

private lemma p4_4_parts : p4_4.parts = {4} := ofSums_parts_eq _ (by decide)
private lemma p4_31_parts : p4_31.parts = {3, 1} := ofSums_parts_eq _ (by decide)
private lemma p4_22_parts : p4_22.parts = {2, 2} := ofSums_parts_eq _ (by decide)
private lemma p4_211_parts : p4_211.parts = {2, 1, 1} := ofSums_parts_eq _ (by decide)
private lemma p4_1111_parts : p4_1111.parts = {1, 1, 1, 1} := ofSums_parts_eq _ (by decide)

private def part4Equiv : Fin 5 ≃ (4 : ℕ).Partition where
  toFun := ![p4_4, p4_31, p4_22, p4_211, p4_1111]
  invFun μ :=
    if μ.parts.count 4 = 1 then 0
    else if μ.parts.count 3 = 1 then 1
    else if μ.parts.count 2 = 2 then 2
    else if μ.parts.count 2 = 1 then 3
    else 4
  left_inv i := by fin_cases i <;> decide
  right_inv μ := by
    have hsum := sum_Icc_mul_count_parts μ
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
    ext j
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j) with
      rfl | rfl | rfl | rfl | rfl | hj
    · rw [count_zero_parts_eq_zero, count_zero_parts_eq_zero]
    · dsimp only
      split_ifs <;> simp [p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts, p4_1111_parts] <;>
        omega
    · dsimp only
      split_ifs <;> simp [p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts, p4_1111_parts] <;>
        omega
    · dsimp only
      split_ifs <;> simp [p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts, p4_1111_parts] <;>
        omega
    · dsimp only
      split_ifs <;> simp [p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts, p4_1111_parts] <;>
        omega
    · have hnot : j ∉ μ.parts := fun h ↦ by
        have := Nat.Partition.le_of_mem_parts h
        omega
      dsimp only
      split_ifs <;> simp [Multiset.count_eq_zero_of_notMem hnot,
        p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts, p4_1111_parts] <;> omega

private lemma prod_Icc_one_two {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 2, f j = f 1 * f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_insert (by decide),
    Finset.prod_singleton]

private lemma prod_Icc_one_three {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 3, f j = f 1 * f 2 * f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, ← mul_assoc]

private lemma prod_Icc_one_four {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 4, f j = f 1 * f 2 * f 3 * f 4 := by
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    ← mul_assoc, ← mul_assoc]

/-- Explicit weight-$6$ quasimodular $\widehat{A}$-genus:
$\widehat{\mathcal{A}}_3(\tau) = \frac{1}{6!}(-G_6(\tau) + 15 G_2(\tau) G_4(\tau) -
15 G_2(\tau)^3)$. -/
theorem aHatQuasimodular_three_eq (τ : ℍ) :
    aHatQuasimodular 3 τ =
      (1 / 720 : ℂ) * (-eisensteinG 3 τ + 15 * eisensteinG 1 τ * eisensteinG 2 τ -
        15 * eisensteinG 1 τ ^ 3) := by
  rw [(thm_1_4_quasimodular_genera (by decide) τ).1, partitionTrace_of_pos _ (by decide) τ,
    Fintype.sum_equiv part3Equiv.symm _ (fun i ↦
      (phiAHat (part3Equiv i) : ℂ) * partitionEisensteinG (part3Equiv i) τ) (fun μ ↦ by simp),
    Fin.sum_univ_three]
  simp only [part3Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, phiAHat_def, partitionEisensteinG_def, prod_Icc_one_three,
    TauCeti.partMultiplicity_eq_count, p3_3_parts, p3_21_parts, p3_111_parts]
  norm_num [Nat.factorial]
  ring

/-- Explicit weight-$8$ quasimodular $\widehat{A}$-genus:
$\widehat{\mathcal{A}}_4(\tau) = \frac{1}{8!}(-G_8(\tau) + 28 G_2(\tau) G_6(\tau) +
35 G_4(\tau)^2 - 210 G_2(\tau)^2 G_4(\tau) + 105 G_2(\tau)^4)$. -/
theorem aHatQuasimodular_four_eq (τ : ℍ) :
    aHatQuasimodular 4 τ =
      (1 / 40320 : ℂ) * (-eisensteinG 4 τ + 28 * eisensteinG 1 τ * eisensteinG 3 τ +
        35 * eisensteinG 2 τ ^ 2 - 210 * eisensteinG 1 τ ^ 2 * eisensteinG 2 τ +
        105 * eisensteinG 1 τ ^ 4) := by
  rw [(thm_1_4_quasimodular_genera (by decide) τ).1, partitionTrace_of_pos _ (by decide) τ,
    Fintype.sum_equiv part4Equiv.symm _ (fun i ↦
      (phiAHat (part4Equiv i) : ℂ) * partitionEisensteinG (part4Equiv i) τ) (fun μ ↦ by simp),
    Fin.sum_univ_five]
  simp only [part4Equiv, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, phiAHat_def, partitionEisensteinG_def, prod_Icc_one_four,
    TauCeti.partMultiplicity_eq_count, p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts,
    p4_1111_parts]
  norm_num [Nat.factorial]
  ring

private def InSymmDeg (k : ℕ) (p : MvPolynomial ℕ ℚ) : Prop :=
  ∃ y : TauCeti.stableSymmetricSubmodule ℚ k,
    TauCeti.SymmetricFunction.esymmAlgEquiv ℚ p = DirectSum.of _ k y

private lemma inSymmDeg_cast {a b : ℕ} {p : MvPolynomial ℕ ℚ}
    (h : InSymmDeg a p) (hab : a = b := by norm_num) : InSymmDeg b p :=
  hab ▸ h

private lemma inSymmDeg_C (c : ℚ) : InSymmDeg 0 (MvPolynomial.C c) := by
  refine ⟨c • TauCeti.stableSymmetricOne ℚ, ?_⟩
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
    ← TauCeti.SymmetricFunction.of_stableSymmetricOne, DirectSum.of_smul]

private lemma inSymmDeg_ofNat (n : ℕ) [n.AtLeastTwo] : InSymmDeg 0 (OfNat.ofNat n) := by
  rw [← Nat.cast_ofNat (R := MvPolynomial ℕ ℚ), ← MvPolynomial.C_eq_natCast]
  exact inSymmDeg_C (n : ℚ)

private lemma inSymmDeg_X (r : ℕ) : InSymmDeg (r + 1) (MvPolynomial.X r) :=
  ⟨TauCeti.stableEsymm ℚ (r + 1), by simp⟩

private lemma inSymmDeg_add {k : ℕ} {p q : MvPolynomial ℕ ℚ}
    (hp : InSymmDeg k p) (hq : InSymmDeg k q) : InSymmDeg k (p + q) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩

private lemma inSymmDeg_sub {k : ℕ} {p q : MvPolynomial ℕ ℚ}
    (hp : InSymmDeg k p) (hq : InSymmDeg k q) : InSymmDeg k (p - q) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  exact ⟨x - y, by rw [map_sub, hx, hy, map_sub]⟩

private lemma inSymmDeg_neg {k : ℕ} {p : MvPolynomial ℕ ℚ}
    (hp : InSymmDeg k p) : InSymmDeg k (-p) := by
  obtain ⟨x, hx⟩ := hp
  exact ⟨-x, by rw [map_neg, hx, map_neg]⟩

private lemma inSymmDeg_mul {a b : ℕ} {p q : MvPolynomial ℕ ℚ}
    (hp : InSymmDeg a p) (hq : InSymmDeg b q) : InSymmDeg (a + b) (p * q) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  exact ⟨_, by rw [map_mul, hx, hy, DirectSum.of_mul_of]⟩

private lemma inSymmDeg_pow {a : ℕ} {p : MvPolynomial ℕ ℚ}
    (hp : InSymmDeg a p) : ∀ m : ℕ, InSymmDeg (a * m) (p ^ m)
  | 0 => by simpa using inSymmDeg_C 1
  | m + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact inSymmDeg_mul (inSymmDeg_pow hp m) hp

private lemma formalGenusPoly_eq_of_eq_coeff (Q : ℚ⟦X⟧) {k : ℕ} {P : MvPolynomial ℕ ℚ}
    (hdeg : InSymmDeg k P)
    (heq : MvPolynomial.aeval (fun r ↦ MvPolynomial.esymm (Fin k) ℚ (r + 1)) P =
      PowerSeries.coeff k (genusProdSeries Q k)) :
    formalGenusPoly Q k = P := by
  obtain ⟨y, hy⟩ := hdeg
  have hspec := congrArg (TauCeti.SymmetricFunction.specialization ℚ k) hy
  rw [TauCeti.SymmetricFunction.esymmAlgEquiv_apply,
    TauCeti.SymmetricFunction.specialization_esymmAlgHom,
    TauCeti.SymmetricFunction.specialization_of, heq,
    ← coe_stableSymmetricProj_formalGenusComponent_self Q k] at hspec
  have hy_eq : y = formalGenusComponent Q k :=
    TauCeti.stableSymmetricProj_injective le_rfl (Subtype.ext hspec.symm)
  rw [formalGenusPoly_def, ← hy_eq, ← hy, AlgEquiv.symm_apply_apply]

private lemma psum_one_eq_esymm (d : ℕ) :
    MvPolynomial.psum (Fin (d + 1)) ℚ 1 = MvPolynomial.esymm (Fin (d + 1)) ℚ 1 := by
  have h := TauCeti.aeval_esymm_newtonMvPolynomial ℚ (d + 1) 1
  rw [TauCeti.newtonMvPolynomial_one_right] at h
  simp only [MvPolynomial.aeval_X, Fin.val_zero, zero_add] at h
  exact h.symm

private lemma psum_two_eq_esymm (d : ℕ) :
    MvPolynomial.psum (Fin (d + 2)) ℚ 2 =
      MvPolynomial.esymm (Fin (d + 2)) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin (d + 2)) ℚ 2 := by
  have h := TauCeti.aeval_esymm_newtonMvPolynomial ℚ (d + 2) 2
  rw [TauCeti.newtonMvPolynomial_two_right] at h
  simp only [map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, Fin.val_zero,
    Fin.val_one] at h
  exact h.symm

private lemma psum_three_eq_esymm (d : ℕ) :
    MvPolynomial.psum (Fin (d + 3)) ℚ 3 =
      MvPolynomial.esymm (Fin (d + 3)) ℚ 1 ^ 3 -
        3 * MvPolynomial.esymm (Fin (d + 3)) ℚ 1 * MvPolynomial.esymm (Fin (d + 3)) ℚ 2 +
        3 * MvPolynomial.esymm (Fin (d + 3)) ℚ 3 := by
  have h := TauCeti.aeval_esymm_newtonMvPolynomial ℚ (d + 3) 3
  have h2 : (2 : Fin (d + 3)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < d + 3)
  rw [TauCeti.newtonMvPolynomial_three_right] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, Fin.val_zero,
    Fin.val_one, h2] at h
  exact h.symm

private lemma multiset_sum_map_pow_four_eq_esymm {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map (· ^ 4)).sum =
      s.esymm 1 ^ 4 - 4 * s.esymm 1 ^ 2 * s.esymm 2 + 4 * s.esymm 1 * s.esymm 3 +
        2 * s.esymm 2 ^ 2 - 4 * s.esymm 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.esymm_cons, Multiset.esymm_zero, ih]
    ring

private lemma psum_four_eq_esymm :
    MvPolynomial.psum (Fin 4) ℚ 4 =
      MvPolynomial.esymm (Fin 4) ℚ 1 ^ 4 -
        4 * MvPolynomial.esymm (Fin 4) ℚ 1 ^ 2 * MvPolynomial.esymm (Fin 4) ℚ 2 +
        4 * MvPolynomial.esymm (Fin 4) ℚ 1 * MvPolynomial.esymm (Fin 4) ℚ 3 +
        2 * MvPolynomial.esymm (Fin 4) ℚ 2 ^ 2 - 4 * MvPolynomial.esymm (Fin 4) ℚ 4 := by
  have h := multiset_sum_map_pow_four_eq_esymm
    (Finset.univ.val.map (MvPolynomial.X (R := ℚ) (σ := Fin 4)))
  simp only [MvPolynomial.esymm_eq_multiset_esymm, MvPolynomial.psum, Multiset.map_map,
    Function.comp_def, Finset.sum_eq_multiset_sum] at h ⊢
  exact h

private lemma formalGenusPoly_zero_eq (Q : ℚ⟦X⟧) : formalGenusPoly Q 0 = 1 := by
  refine formalGenusPoly_eq_of_eq_coeff Q (inSymmDeg_C 1) ?_
  rw [map_one, genusProdSeries_def, Finset.prod_eq_one fun i _ ↦ Fin.elim0 i,
    PowerSeries.coeff_one, ite_eq_left rfl]

/-- Zeroth $\widehat{A}$-polynomial: $\widehat{A}_0 = 1$. -/
theorem aHatPoly_zero : aHatPoly 0 = 1 := by
  rw [aHatPoly_def, formalGenusPoly_zero_eq]

/-- First $\widehat{A}$-polynomial: $\widehat{A}_1(p_1) = -\frac{1}{24} p_1$. -/
theorem aHatPoly_one : aHatPoly 1 = MvPolynomial.C (-1 / 24 : ℚ) * MvPolynomial.X 0 := by
  rw [aHatPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 1) (inSymmDeg_mul (inSymmDeg_C _) (inSymmDeg_X 0))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff, Fintype.sum_unique, formalAHatSeries_eq_subst_exp,
    powerSumCoeff_subst_exp, Finset.Icc_self, Finset.prod_singleton]
  have hpart : (default : (1 : ℕ).Partition) = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
  simp only [hpart, TauCeti.partMultiplicity_eq_count, Nat.Partition.indiscrete_parts one_ne_zero,
    Multiset.count_singleton_self, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one,
    MvPolynomial.psumPart_indiscrete _ _ one_ne_zero, psum_one_eq_esymm 0,
    MvPolynomial.smul_eq_C_mul]
  norm_num [Nat.factorial]
  simp

private lemma multiset_prod_map_pair {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    (Multiset.map f {a, b}).prod = f a * f b := by
  simp

private lemma multiset_prod_map_triple {M : Type*} [CommMonoid M] (f : ℕ → M) (a b c : ℕ) :
    (Multiset.map f {a, b, c}).prod = f a * f b * f c := by
  simp [mul_left_comm, mul_comm]

private lemma multiset_prod_map_quad {M : Type*} [CommMonoid M] (f : ℕ → M) (a b c d : ℕ) :
    (Multiset.map f {a, b, c, d}).prod = f a * f b * f c * f d := by
  simp [mul_left_comm, mul_comm]

/-- Second $\widehat{A}$-polynomial:
$\widehat{A}_2(p_1, p_2) = \frac{1}{5760}(-4 p_2 + 7 p_1^2)$. -/
theorem aHatPoly_two :
    aHatPoly 2 =
      MvPolynomial.C (1 / 5760 : ℚ) * (-4 * MvPolynomial.X 1 + 7 * MvPolynomial.X 0 ^ 2) := by
  rw [aHatPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 2)
      (inSymmDeg_mul (inSymmDeg_C _)
        (inSymmDeg_add
          (inSymmDeg_cast (b := 2)
            (inSymmDeg_mul (inSymmDeg_neg (inSymmDeg_ofNat 4)) (inSymmDeg_X 1)))
          (inSymmDeg_cast (b := 2)
            (inSymmDeg_mul (inSymmDeg_ofNat 7) (inSymmDeg_pow (inSymmDeg_X 0) 2)))))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff,
    Fintype.sum_equiv part2Equiv.symm _ (fun i ↦
      powerSumCoeff formalAHatSeries (part2Equiv i) •
        MvPolynomial.psumPart (Fin 2) ℚ (part2Equiv i)) (fun μ ↦ by simp),
    Fin.sum_univ_two]
  simp only [part2Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    formalAHatSeries_eq_subst_exp, powerSumCoeff_subst_exp, prod_Icc_one_two,
    TauCeti.partMultiplicity_eq_count, p2_2_parts, p2_11_parts, MvPolynomial.psumPart,
    Multiset.map_singleton, Multiset.prod_singleton, multiset_prod_map_pair,
    MvPolynomial.smul_eq_C_mul]
  have hp1 : MvPolynomial.psum (Fin 2) ℚ 1 = MvPolynomial.esymm (Fin 2) ℚ 1 :=
    psum_one_eq_esymm 1
  have hp2 : MvPolynomial.psum (Fin 2) ℚ 2 =
      MvPolynomial.esymm (Fin 2) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin 2) ℚ 2 :=
    psum_two_eq_esymm 0
  rw [hp1, hp2]
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  rw [bernoulli_two, bernoulli_four_eq]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, MvPolynomial.eval_C,
    Multiset.count_singleton, Nat.reduceEqDiff, zero_add]
  norm_num [Nat.factorial]
  ring

/-- Third $\widehat{A}$-polynomial:
$\widehat{A}_3(p_1, p_2, p_3) = \frac{1}{967680}(-16 p_3 + 44 p_1 p_2 - 31 p_1^3)$. -/
theorem aHatPoly_three :
    aHatPoly 3 =
      MvPolynomial.C (1 / 967680 : ℚ) *
        (-16 * MvPolynomial.X 2 + 44 * MvPolynomial.X 0 * MvPolynomial.X 1 -
          31 * MvPolynomial.X 0 ^ 3) := by
  rw [aHatPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 3)
      (inSymmDeg_mul (inSymmDeg_C _)
        (inSymmDeg_sub
          (inSymmDeg_add
            (inSymmDeg_cast (b := 3)
              (inSymmDeg_mul (inSymmDeg_neg (inSymmDeg_ofNat 16)) (inSymmDeg_X 2)))
            (inSymmDeg_cast (b := 3)
              (inSymmDeg_mul (inSymmDeg_mul (inSymmDeg_ofNat 44) (inSymmDeg_X 0))
                (inSymmDeg_X 1))))
          (inSymmDeg_cast (b := 3)
            (inSymmDeg_mul (inSymmDeg_ofNat 31) (inSymmDeg_pow (inSymmDeg_X 0) 3)))))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff,
    Fintype.sum_equiv part3Equiv.symm _ (fun i ↦
      powerSumCoeff formalAHatSeries (part3Equiv i) •
        MvPolynomial.psumPart (Fin 3) ℚ (part3Equiv i)) (fun μ ↦ by simp),
    Fin.sum_univ_three]
  simp only [part3Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, formalAHatSeries_eq_subst_exp, powerSumCoeff_subst_exp, prod_Icc_one_three,
    TauCeti.partMultiplicity_eq_count, p3_3_parts, p3_21_parts, p3_111_parts,
    MvPolynomial.psumPart, Multiset.map_singleton, Multiset.prod_singleton,
    multiset_prod_map_pair, multiset_prod_map_triple, MvPolynomial.smul_eq_C_mul]
  have hp1 : MvPolynomial.psum (Fin 3) ℚ 1 = MvPolynomial.esymm (Fin 3) ℚ 1 :=
    psum_one_eq_esymm 2
  have hp2 : MvPolynomial.psum (Fin 3) ℚ 2 =
      MvPolynomial.esymm (Fin 3) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin 3) ℚ 2 :=
    psum_two_eq_esymm 1
  have hp3 : MvPolynomial.psum (Fin 3) ℚ 3 =
      MvPolynomial.esymm (Fin 3) ℚ 1 ^ 3 -
        3 * MvPolynomial.esymm (Fin 3) ℚ 1 * MvPolynomial.esymm (Fin 3) ℚ 2 +
        3 * MvPolynomial.esymm (Fin 3) ℚ 3 :=
    psum_three_eq_esymm 0
  rw [hp1, hp2, hp3]
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, MvPolynomial.eval_C,
    Multiset.count_singleton, Nat.reduceEqDiff, zero_add]
  norm_num [Nat.factorial]
  ring

/-- Third $\widehat{A}$-polynomial (Section 1 Example after Theorem 1.4). -/
theorem aHatPoly_three_eq :
    aHatPoly 3 =
      MvPolynomial.C (1 / 967680 : ℚ) *
        (-16 * MvPolynomial.X 2 + 44 * MvPolynomial.X 0 * MvPolynomial.X 1 -
          31 * MvPolynomial.X 0 ^ 3) :=
  aHatPoly_three

/-- Fourth $\widehat{A}$-polynomial:
$\widehat{A}_4(p_1, p_2, p_3, p_4) = \frac{1}{464486400}(-192 p_4 + 512 p_1 p_3 + 208 p_2^2 -
904 p_1^2 p_2 + 381 p_1^4)$. -/
theorem aHatPoly_four_eq :
    aHatPoly 4 =
      MvPolynomial.C (1 / 464486400 : ℚ) *
        (-192 * MvPolynomial.X 3 + 512 * MvPolynomial.X 0 * MvPolynomial.X 2 +
          208 * MvPolynomial.X 1 ^ 2 - 904 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          381 * MvPolynomial.X 0 ^ 4) := by
  rw [aHatPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 4)
      (inSymmDeg_mul (inSymmDeg_C _)
        (inSymmDeg_add
          (inSymmDeg_sub
            (inSymmDeg_add
              (inSymmDeg_add
                (inSymmDeg_cast (b := 4)
                  (inSymmDeg_mul (inSymmDeg_neg (inSymmDeg_ofNat 192)) (inSymmDeg_X 3)))
                (inSymmDeg_cast (b := 4)
                  (inSymmDeg_mul (inSymmDeg_mul (inSymmDeg_ofNat 512) (inSymmDeg_X 0))
                    (inSymmDeg_X 2))))
              (inSymmDeg_cast (b := 4)
                (inSymmDeg_mul (inSymmDeg_ofNat 208) (inSymmDeg_pow (inSymmDeg_X 1) 2))))
            (inSymmDeg_cast (b := 4)
              (inSymmDeg_mul (inSymmDeg_mul (inSymmDeg_ofNat 904) (inSymmDeg_pow (inSymmDeg_X 0) 2))
                (inSymmDeg_X 1))))
          (inSymmDeg_cast (b := 4)
            (inSymmDeg_mul (inSymmDeg_ofNat 381) (inSymmDeg_pow (inSymmDeg_X 0) 4)))))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff,
    Fintype.sum_equiv part4Equiv.symm _ (fun i ↦
      powerSumCoeff formalAHatSeries (part4Equiv i) •
        MvPolynomial.psumPart (Fin 4) ℚ (part4Equiv i)) (fun μ ↦ by simp),
    Fin.sum_univ_five]
  simp only [part4Equiv, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, formalAHatSeries_eq_subst_exp, powerSumCoeff_subst_exp, prod_Icc_one_four,
    TauCeti.partMultiplicity_eq_count, p4_4_parts, p4_31_parts, p4_22_parts, p4_211_parts,
    p4_1111_parts, MvPolynomial.psumPart, Multiset.map_singleton, Multiset.prod_singleton,
    multiset_prod_map_pair, multiset_prod_map_triple, multiset_prod_map_quad,
    MvPolynomial.smul_eq_C_mul]
  have hp1 : MvPolynomial.psum (Fin 4) ℚ 1 = MvPolynomial.esymm (Fin 4) ℚ 1 :=
    psum_one_eq_esymm 3
  have hp2 : MvPolynomial.psum (Fin 4) ℚ 2 =
      MvPolynomial.esymm (Fin 4) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin 4) ℚ 2 :=
    psum_two_eq_esymm 2
  have hp3 : MvPolynomial.psum (Fin 4) ℚ 3 =
      MvPolynomial.esymm (Fin 4) ℚ 1 ^ 3 -
        3 * MvPolynomial.esymm (Fin 4) ℚ 1 * MvPolynomial.esymm (Fin 4) ℚ 2 +
        3 * MvPolynomial.esymm (Fin 4) ℚ 3 :=
    psum_three_eq_esymm 1
  rw [hp1, hp2, hp3, psum_four_eq_esymm]
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.eval_C, Multiset.count_singleton, Nat.reduceEqDiff, zero_add]
  norm_num [Nat.factorial]
  ring

/-- Zeroth $L$-polynomial: $L_0 = 1$. -/
theorem lGenusPoly_zero : lGenusPoly 0 = 1 := by
  rw [lGenusPoly_def, formalGenusPoly_zero_eq]

/-- First $L$-polynomial: $L_1(p_1) = \frac{1}{3} p_1$. -/
theorem lGenusPoly_one : lGenusPoly 1 = MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 0 := by
  rw [lGenusPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 1) (inSymmDeg_mul (inSymmDeg_C _) (inSymmDeg_X 0))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff, Fintype.sum_unique, formalLSeries_eq_subst_exp,
    powerSumCoeff_subst_exp, Finset.Icc_self, Finset.prod_singleton]
  have hpart : (default : (1 : ℕ).Partition) = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
  simp only [hpart, TauCeti.partMultiplicity_eq_count, Nat.Partition.indiscrete_parts one_ne_zero,
    Multiset.count_singleton_self, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one,
    MvPolynomial.psumPart_indiscrete _ _ one_ne_zero, psum_one_eq_esymm 0,
    MvPolynomial.smul_eq_C_mul]
  norm_num [Nat.factorial]
  simp

/-- Second $L$-polynomial: $L_2(p_1, p_2) = \frac{1}{45}(7 p_2 - p_1^2)$. -/
theorem lGenusPoly_two :
    lGenusPoly 2 =
      MvPolynomial.C (1 / 45 : ℚ) * (7 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) := by
  rw [lGenusPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 2)
      (inSymmDeg_mul (inSymmDeg_C _)
        (inSymmDeg_sub
          (inSymmDeg_cast (b := 2) (inSymmDeg_mul (inSymmDeg_ofNat 7) (inSymmDeg_X 1)))
          (inSymmDeg_cast (b := 2) (inSymmDeg_pow (inSymmDeg_X 0) 2))))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff,
    Fintype.sum_equiv part2Equiv.symm _ (fun i ↦
      powerSumCoeff formalLSeries (part2Equiv i) •
        MvPolynomial.psumPart (Fin 2) ℚ (part2Equiv i)) (fun μ ↦ by simp),
    Fin.sum_univ_two]
  simp only [part2Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    formalLSeries_eq_subst_exp, powerSumCoeff_subst_exp, prod_Icc_one_two,
    TauCeti.partMultiplicity_eq_count, p2_2_parts, p2_11_parts, MvPolynomial.psumPart,
    Multiset.map_singleton, Multiset.prod_singleton, multiset_prod_map_pair,
    MvPolynomial.smul_eq_C_mul]
  have hp1 : MvPolynomial.psum (Fin 2) ℚ 1 = MvPolynomial.esymm (Fin 2) ℚ 1 :=
    psum_one_eq_esymm 1
  have hp2 : MvPolynomial.psum (Fin 2) ℚ 2 =
      MvPolynomial.esymm (Fin 2) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin 2) ℚ 2 :=
    psum_two_eq_esymm 0
  rw [hp1, hp2]
  simp only [map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  rw [bernoulli_two, bernoulli_four_eq]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.eval_C, Multiset.count_singleton, Nat.reduceEqDiff, zero_add]
  norm_num [Nat.factorial]
  ring

/-- Third $L$-polynomial:
$L_3(p_1, p_2, p_3) = \frac{1}{945}(62 p_3 - 13 p_1 p_2 + 2 p_1^3)$. -/
theorem lGenusPoly_three :
    lGenusPoly 3 =
      MvPolynomial.C (1 / 945 : ℚ) *
        (62 * MvPolynomial.X 2 - 13 * MvPolynomial.X 0 * MvPolynomial.X 1 +
          2 * MvPolynomial.X 0 ^ 3) := by
  rw [lGenusPoly_def]
  refine formalGenusPoly_eq_of_eq_coeff _
    (inSymmDeg_cast (b := 3)
      (inSymmDeg_mul (inSymmDeg_C _)
        (inSymmDeg_add
          (inSymmDeg_sub
            (inSymmDeg_cast (b := 3) (inSymmDeg_mul (inSymmDeg_ofNat 62) (inSymmDeg_X 2)))
            (inSymmDeg_cast (b := 3)
              (inSymmDeg_mul (inSymmDeg_mul (inSymmDeg_ofNat 13) (inSymmDeg_X 0))
                (inSymmDeg_X 1))))
          (inSymmDeg_cast (b := 3)
            (inSymmDeg_mul (inSymmDeg_ofNat 2) (inSymmDeg_pow (inSymmDeg_X 0) 3)))))) ?_
  rw [coeff_genusProdSeries_eq_sum_powerSumCoeff,
    Fintype.sum_equiv part3Equiv.symm _ (fun i ↦
      powerSumCoeff formalLSeries (part3Equiv i) •
        MvPolynomial.psumPart (Fin 3) ℚ (part3Equiv i)) (fun μ ↦ by simp),
    Fin.sum_univ_three]
  simp only [part3Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, formalLSeries_eq_subst_exp, powerSumCoeff_subst_exp, prod_Icc_one_three,
    TauCeti.partMultiplicity_eq_count, p3_3_parts, p3_21_parts, p3_111_parts,
    MvPolynomial.psumPart, Multiset.map_singleton, Multiset.prod_singleton,
    multiset_prod_map_pair, multiset_prod_map_triple, MvPolynomial.smul_eq_C_mul]
  have hp1 : MvPolynomial.psum (Fin 3) ℚ 1 = MvPolynomial.esymm (Fin 3) ℚ 1 :=
    psum_one_eq_esymm 2
  have hp2 : MvPolynomial.psum (Fin 3) ℚ 2 =
      MvPolynomial.esymm (Fin 3) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin 3) ℚ 2 :=
    psum_two_eq_esymm 1
  have hp3 : MvPolynomial.psum (Fin 3) ℚ 3 =
      MvPolynomial.esymm (Fin 3) ℚ 1 ^ 3 -
        3 * MvPolynomial.esymm (Fin 3) ℚ 1 * MvPolynomial.esymm (Fin 3) ℚ 2 +
        3 * MvPolynomial.esymm (Fin 3) ℚ 3 :=
    psum_three_eq_esymm 0
  rw [hp1, hp2, hp3]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.eval_C, Multiset.count_singleton, Nat.reduceEqDiff, zero_add]
  norm_num [Nat.factorial]
  ring

end LowDegreeExamples

end Papers.arxiv_2502_02432

end
