module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.Connections
public import Papers.arxiv_2511_04561.PVNormalForm

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic.LinearCombination

/-!
# Gauge Equivalence & Elementary Transformations (`Section 1.3`, Part 1)

Formalization of Section 1.3 (`\label{resspecd}`, lines 431–545) of Mattia Morbello's paper
`arXiv:2511.04561` in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Holomorphic gauge equivalence (`Definition`, lines 436–441):** `HolomorphicGaugeEquiv`,
  equivalence relation, horizontal-section preservation (`holomorphicGaugeEquiv_horizontal_iff`),
  and **Example 1.7 (`\label{gaugeloc}`, lines 443–449):** local double-pole transformation
  `example_1_7_doublePole_gauge` and principal-part diagonalization
  `exists_doublePole_principalPart_diag`.
- **Meromorphic gauge & elementary transformations (`Definitions`, lines 454–486):**
  `MeromorphicGaugeEquivConn`, local matrices `elmPlusMatrix`/`elmMinusMatrix`
  (`\eqref{elemtransexpr}`),
  global parabolic elementary transformations `elmPlusBundle`/`elmMinusBundle` at any `(x₀, v)`,
  and **Proposition 1.8 (`\label{propelmdeg}`):** `det(E^±) ≅ det(E) ⊗ O(±1)` and
  `deg E^± = deg E ± 1`.
- **Global residue theorem & Fuchs' relation (`Remark \label{fuchs}`, lines 494–524):**
  `ratFuncOneForm_sum_residue_add_infty_eq_zero`, `fuchs_relation` (`∑ Res tr Ω = -deg E`),
  `IsGenericConnSpectralData`, and Remark 1.11 (`\label{remfuchs}`).
- **Irreducibility, splitting gap bound & Proposition 1.13 (`\label{corO1}`, lines 521–544):**
  `Rank2MeromorphicConnection.IsIrreducible`, `splitting_gap_le_polarDegree_sub_two`
  (`b - a ≤ deg D - 2` on `O(a) ⊕ O(b)`), `splitBundle_classification_deg_four`, and
  `prop_1_13_exists_meromorphicGaugeEquiv_O_neg_one_O`.
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### 1. Basic Matrix and Regularity Helpers -/

section Helpers

theorem gl_mul_inv (G : GL (Fin 2) (RatFunc ℂ)) :
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) = 1 :=
  congrArg Units.val (mul_inv_cancel G)

theorem gl_inv_mul (G : GL (Fin 2) (RatFunc ℂ)) :
    ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * G = 1 :=
  congrArg Units.val (inv_mul_cancel G)

theorem x_ne_zero : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero (K := ℂ)

theorem intDegree_X_zpow (k : ℤ) : ((RatFunc.X : RatFunc ℂ) ^ k).intDegree = k := by
  classical
  have h := RatFunc.inftyValuation.X_zpow ℂ k
  rw [RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero ℂ (zpow_ne_zero k x_ne_zero)] at h
  exact WithZero.exp_injective h

theorem gaugeTransform_inv_eq {G : GL (Fin 2) (RatFunc ℂ)}
    {Ω Ω' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)} (h : Ω = gaugeTransform G Ω') :
    Ω' = gaugeTransform G⁻¹ Ω := by
  rw [h, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]

theorem isRegAt_const (a c : ℂ) : IsRegAt a (RatFunc.C c) := by
  rw [isRegAt_def, show (RatFunc.C c : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) by
    simp, RatFunc.denom_algebraMap]; simp

theorem isRegAt_one (a : ℂ) : IsRegAt a 1 := by
  simpa using isRegAt_const a 1

theorem isRegAt_zero (a : ℂ) : IsRegAt a 0 := by
  simpa using isRegAt_const a 0

theorem isRegAt_X (a : ℂ) : IsRegAt a (RatFunc.X : RatFunc ℂ) := by
  rw [isRegAt_def, show (RatFunc.X : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X by
    simp, RatFunc.denom_algebraMap]; simp

theorem isRegAt_poly (a : ℂ) (p : ℂ[X]) :
    IsRegAt a (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  rw [isRegAt_def, RatFunc.denom_algebraMap]; simp

private theorem ratFunc_add_eq_div (r s : RatFunc ℂ) :
    r + s = algebraMap ℂ[X] (RatFunc ℂ) (r.num * s.denom + s.num * r.denom) /
      algebraMap ℂ[X] (RatFunc ℂ) (r.denom * s.denom) := by
  have h1 : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have h2 : algebraMap ℂ[X] (RatFunc ℂ) s.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s)
  conv_lhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
  simp only [map_add, map_mul]; field_simp

theorem isRegAt_add {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) : IsRegAt a (r + s) := by
  rw [isRegAt_def] at hr hs ⊢
  exact (ratFunc_eval_eq_div_of_ne_zero (ratFunc_add_eq_div r s) (by simp [hr, hs])).1

theorem isRegAt_neg {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) : IsRegAt a (-r) := by
  rw [isRegAt_def] at hr ⊢
  have hneg : -r = algebraMap ℂ[X] (RatFunc ℂ) (-r.num) / algebraMap ℂ[X] (RatFunc ℂ) r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_neg, neg_div]
  exact (ratFunc_eval_eq_div_of_ne_zero hneg hr).1

theorem isRegAt_sub {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) : IsRegAt a (r - s) := by
  rw [sub_eq_add_neg]; exact isRegAt_add hr (isRegAt_neg hs)

theorem isRegAt_mul {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) : IsRegAt a (r * s) := by
  rw [isRegAt_def] at hr hs ⊢
  have hmul : r * s = algebraMap ℂ[X] (RatFunc ℂ) (r.num * s.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (r.denom * s.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
    simp only [map_mul]; ring
  exact (ratFunc_eval_eq_div_of_ne_zero hmul (by simp [hr, hs])).1

theorem isRegAt_div {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) (hs0 : s.eval (RingHom.id ℂ) a ≠ 0) :
    IsRegAt a (r / s) := by
  rw [isRegAt_def] at hr hs ⊢
  have hsn : s.num.eval a ≠ 0 := fun h0 ↦ hs0 <| by
    rw [(ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom s).symm hs).2, h0, zero_div]
  have hdiv : r / s = algebraMap ℂ[X] (RatFunc ℂ) (r.num * s.denom) /
      algebraMap ℂ[X] (RatFunc ℂ) (r.denom * s.num) := by
    have hd : algebraMap ℂ[X] (RatFunc ℂ) s.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s)
    have hn : algebraMap ℂ[X] (RatFunc ℂ) s.num ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h ↦ hsn (by simp [h]))
    conv_lhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
    simp only [map_mul]; field_simp
  exact (ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [hr, hsn])).1

theorem isRegAt_deriv {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) :
    IsRegAt a (ratFuncDeriv r) := by
  rw [isRegAt_def] at hr ⊢
  have hd : ratFuncDeriv r = algebraMap ℂ[X] (RatFunc ℂ)
      (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) /
      algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [ratFuncDeriv_div_poly _ _ (RatFunc.denom_ne_zero r)]
  exact (ratFunc_eval_eq_div_of_ne_zero hd (by simp [hr])).1

theorem eval_add_of_isRegAt {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) :
    (r + s).eval (RingHom.id ℂ) a = r.eval (RingHom.id ℂ) a + s.eval (RingHom.id ℂ) a := by
  rw [isRegAt_def] at hr hs
  rw [(ratFunc_eval_eq_div_of_ne_zero (ratFunc_add_eq_div r s) (by simp [hr, hs])).2,
    (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom r).symm hr).2,
    (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom s).symm hs).2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp

private theorem eval_neg_of_isRegAt {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) :
    (-r).eval (RingHom.id ℂ) a = -r.eval (RingHom.id ℂ) a := by
  rw [isRegAt_def] at hr
  have hneg : -r = algebraMap ℂ[X] (RatFunc ℂ) (-r.num) / algebraMap ℂ[X] (RatFunc ℂ) r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_neg, neg_div]
  rw [(ratFunc_eval_eq_div_of_ne_zero hneg hr).2,
    (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom r).symm hr).2]
  simp only [Polynomial.eval_neg, neg_div]

theorem eval_sub_of_isRegAt {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) :
    (r - s).eval (RingHom.id ℂ) a = r.eval (RingHom.id ℂ) a - s.eval (RingHom.id ℂ) a := by
  rw [sub_eq_add_neg, eval_add_of_isRegAt hr (isRegAt_neg hs), eval_neg_of_isRegAt hs,
    sub_eq_add_neg]

theorem eval_mul_of_isRegAt {a : ℂ} {r s : RatFunc ℂ}
    (hr : IsRegAt a r) (hs : IsRegAt a s) :
    (r * s).eval (RingHom.id ℂ) a = r.eval (RingHom.id ℂ) a * s.eval (RingHom.id ℂ) a :=
  RatFunc.eval_mul (RingHom.id ℂ) a (by rwa [isRegAt_def] at hr) (by rwa [isRegAt_def] at hs)

theorem eval_C (a c : ℂ) : (RatFunc.C c : RatFunc ℂ).eval (RingHom.id ℂ) a = c := by
  rw [show (RatFunc.C c : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) by simp,
    RatFunc.eval_algebraMap]; simp

theorem eval_X (a : ℂ) : (RatFunc.X : RatFunc ℂ).eval (RingHom.id ℂ) a = a := by
  rw [show (RatFunc.X : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X by simp,
    RatFunc.eval_algebraMap]; simp

private theorem isRegAt_matMul {z : ℂ} {A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hA : ∀ i j, IsRegAt z (A i j)) (hB : ∀ i j, IsRegAt z (B i j)) :
    ∀ i j, IsRegAt z ((A * B) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact isRegAt_add (isRegAt_mul (hA i 0) (hB 0 j)) (isRegAt_mul (hA i 1) (hB 1 j))

private theorem eval_matMul_of_isRegAt {z : ℂ} {A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hA : ∀ i j, IsRegAt z (A i j)) (hB : ∀ i j, IsRegAt z (B i j)) (i j : Fin 2) :
    ((A * B) i j).eval (RingHom.id ℂ) z =
      ((Matrix.of fun r s ↦ (A r s).eval (RingHom.id ℂ) z) *
        (Matrix.of fun r s ↦ (B r s).eval (RingHom.id ℂ) z)) i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  rw [eval_add_of_isRegAt (isRegAt_mul (hA i 0) (hB 0 j)) (isRegAt_mul (hA i 1) (hB 1 j)),
    eval_mul_of_isRegAt (hA i 0) (hB 0 j), eval_mul_of_isRegAt (hA i 1) (hB 1 j)]

private theorem residue_coe_eq_zero_of_isRegAt {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) :
    (ratFuncOneForm r).residue (a : OnePoint ℂ) = 0 := by
  have h1 : IsRegAt a ((RatFunc.X - RatFunc.C a) * r) :=
    isRegAt_mul (isRegAt_sub (isRegAt_X a) (isRegAt_const a a)) hr
  rw [ratFuncOneForm_residue_coe_eq_eval (r := r) (z₀ := a) ((isRegAt_def a _).mp h1)]
  exact eval_X_sub_C_mul_of_isRegAt hr

theorem residue_coe_C_div_X_sub (a c : ℂ) :
    (ratFuncOneForm (RatFunc.C c / (RatFunc.X - RatFunc.C a))).residue (a : OnePoint ℂ) = c := by
  have h1 : (RatFunc.X - RatFunc.C a) * (RatFunc.C c / (RatFunc.X - RatFunc.C a)) = RatFunc.C c :=
    mul_div_cancel₀ _ (ratFunc_X_sub_C_ne_zero a)
  rw [ratFuncOneForm_residue_coe_eq_eval
    (by rw [h1]; exact (isRegAt_def a _).mp (isRegAt_const a c)),
    h1, eval_C]

theorem isRegularOnOverlap_add {r s : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (hs : IsRegularOnOverlap s) : IsRegularOnOverlap (r + s) := by
  rw [isRegularOnOverlap_def] at hr hs ⊢
  rcases hr with ⟨p, k, rfl⟩; rcases hs with ⟨q, m, rfl⟩
  refine ⟨p * Polynomial.X ^ m + q * Polynomial.X ^ k, k + m, ?_⟩
  have h1 : (RatFunc.X : RatFunc ℂ) ^ k ≠ 0 := pow_ne_zero k x_ne_zero
  have h2 : (RatFunc.X : RatFunc ℂ) ^ m ≠ 0 := pow_ne_zero m x_ne_zero
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, pow_add]; field_simp

theorem isRegularOnOverlap_sub {r s : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (hs : IsRegularOnOverlap s) : IsRegularOnOverlap (r - s) := by
  rw [isRegularOnOverlap_def] at hs; rcases hs with ⟨q, m, rfl⟩; rw [sub_eq_add_neg]
  exact isRegularOnOverlap_add hr ((isRegularOnOverlap_def _).mpr ⟨-q, m, by simp [neg_div]⟩)

theorem isRegularOnOverlap_mul {r s : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (hs : IsRegularOnOverlap s) : IsRegularOnOverlap (r * s) := by
  rw [isRegularOnOverlap_def] at hr hs ⊢
  rcases hr with ⟨p, k, rfl⟩; rcases hs with ⟨q, m, rfl⟩
  exact ⟨p * q, k + m, by simp only [map_mul, pow_add]; ring⟩

theorem isRegularOnOverlap_const (c : ℂ) : IsRegularOnOverlap (RatFunc.C c) :=
  (isRegularOnOverlap_def _).mpr ⟨Polynomial.C c, 0, by simp⟩

theorem isRegularOnOverlap_X : IsRegularOnOverlap (RatFunc.X : RatFunc ℂ) :=
  (isRegularOnOverlap_def _).mpr ⟨Polynomial.X, 0, by simp⟩

theorem isRegularOnOverlap_X_inv : IsRegularOnOverlap (RatFunc.X : RatFunc ℂ)⁻¹ :=
  (isRegularOnOverlap_def _).mpr ⟨1, 1, by simp [one_div]⟩

theorem isRegularOnOverlap_X_zpow (k : ℤ) :
    IsRegularOnOverlap ((RatFunc.X : RatFunc ℂ) ^ k) := by
  rw [isRegularOnOverlap_def]
  rcases k with n | n
  · exact ⟨Polynomial.X ^ n, 0, by simp⟩
  · exact ⟨1, n + 1, by simp [zpow_negSucc, one_div]⟩

theorem isRegAt_of_isRegularOnOverlap {a : ℂ} (ha : a ≠ 0) {r : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) : IsRegAt a r := by
  rw [isRegularOnOverlap_def] at hr; rcases hr with ⟨p, k, rfl⟩
  rw [isRegAt_def]
  have hdiv : algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ k) := by simp
  exact (ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [ha])).1

theorem isRegularOnOverlap_div_X_sub_of_eval_eq_zero {a : ℂ} (ha : a ≠ 0) {r : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (h0 : r.eval (RingHom.id ℂ) a = 0) :
    IsRegularOnOverlap (r / (RatFunc.X - RatFunc.C a)) := by
  rw [isRegularOnOverlap_def] at hr ⊢; rcases hr with ⟨p, k, rfl⟩
  have hdiv : algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ k) := by simp
  have hpow : (Polynomial.X ^ k : ℂ[X]).eval a ≠ 0 := by
    rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero k ha
  have hev := (ratFunc_eval_eq_div_of_ne_zero hdiv hpow).2
  rw [h0] at hev
  have hp0 : p.eval a = 0 := (div_eq_zero_iff.mp hev.symm).resolve_right hpow
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
  refine ⟨q, k, ?_⟩
  have hxa : (RatFunc.X - RatFunc.C a : RatFunc ℂ) ≠ 0 := ratFunc_X_sub_C_ne_zero a
  have hxk : (RatFunc.X : RatFunc ℂ) ^ k ≠ 0 := pow_ne_zero k x_ne_zero
  rw [hq, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  field_simp [hxa, hxk]

theorem isRegularOnOverlap_of_mul_const_left {A : Matrix (Fin 2) (Fin 2) ℂ}
    {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hM : ∀ i j, IsRegularOnOverlap (M i j)) :
    ∀ i j, IsRegularOnOverlap ((A.map RatFunc.C * M) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
  exact isRegularOnOverlap_add (isRegularOnOverlap_mul (isRegularOnOverlap_const _) (hM 0 j))
    (isRegularOnOverlap_mul (isRegularOnOverlap_const _) (hM 1 j))

theorem isRegularOnOverlap_of_mul_const_right {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, IsRegularOnOverlap (M i j)) :
    ∀ i j, IsRegularOnOverlap ((M * A.map RatFunc.C) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
  exact isRegularOnOverlap_add (isRegularOnOverlap_mul (hM i 0) (isRegularOnOverlap_const _))
    (isRegularOnOverlap_mul (hM i 1) (isRegularOnOverlap_const _))

/-- Embed a constant complex invertible matrix `M ∈ GL₂(ℂ)` into `GL₂(ℂ(X))`. -/
noncomputable def liftGLC (M : GL (Fin 2) ℂ) : GL (Fin 2) (RatFunc ℂ) where
  val := (M : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C
  inv := ((M⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C
  val_inv := by
    rw [← Matrix.map_mul, show (M : Matrix (Fin 2) (Fin 2) ℂ) *
      ((M⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 from
      congrArg Units.val (mul_inv_cancel M)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [← Matrix.map_mul, show ((M⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (M : Matrix (Fin 2) (Fin 2) ℂ) = 1 from congrArg Units.val (inv_mul_cancel M)]
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem liftGLC_val (M : GL (Fin 2) ℂ) :
    ((liftGLC M : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      (M : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C := by rfl

theorem liftGLC_inv_val (M : GL (Fin 2) ℂ) :
    (((liftGLC M)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      ((M⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C := by rfl

theorem exists_gl2_col1 (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    ∃ A : GL (Fin 2) ℂ, (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = w 0 ∧
      (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = w 1 := by
  by_cases h0 : w 0 ≠ 0
  · let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, w 0; 1, w 1]
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simp [M, h0])
    exact ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by simp [M], by simp [M]⟩
  · push Not at h0
    have h1 : w 1 ≠ 0 := fun h1 ↦ hw (funext fun i ↦ by fin_cases i <;> assumption)
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, w 0; 0, w 1]
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simp [M, h1])
    exact ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by simp [M], by simp [M]⟩

private theorem exists_gl2_col0 (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ A : GL (Fin 2) ℂ, (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧
      (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 := by
  by_cases h0 : v 0 ≠ 0
  · let M : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, 0; v 1, 1]
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simp [M, h0])
    exact ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by simp [M], by simp [M]⟩
  · push Not at h0
    have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, 1; v 1, 0]
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simp [M, h1])
    exact ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by simp [M], by simp [M]⟩

end Helpers

/-! ### 2. Holomorphic Gauge Transformations & Example 1.7 (`\label{gaugeloc}`) -/

section HolomorphicGauge

/-- **Definition (`Section 1.3`, lines 436–441):** two rank-2 meromorphic connections
`(E, D, ∇)` and `(E', D, ∇')` on `ℙ¹_ℂ` are holomorphically gauge equivalent if they share the same
polar divisor and there exists a holomorphic bundle isomorphism `Φ : E ≅ E'` with `∇ = Φ* ∇'`. -/
def HolomorphicGaugeEquiv (C C' : Rank2MeromorphicConnection) : Prop :=
  C.divisor = C'.divisor ∧
    ∃ Φ : Rank2BundleIso C.bundle C'.bundle,
      C.omega0 = gaugeTransform Φ.mat0 C'.omega0 ∧
      C.omegaInf = gaugeTransform Φ.matInf C'.omegaInf

theorem holomorphicGaugeEquiv_def (C C' : Rank2MeromorphicConnection) :
    HolomorphicGaugeEquiv C C' ↔
      C.divisor = C'.divisor ∧
        ∃ Φ : Rank2BundleIso C.bundle C'.bundle,
          C.omega0 = gaugeTransform Φ.mat0 C'.omega0 ∧
          C.omegaInf = gaugeTransform Φ.matInf C'.omegaInf := Iff.rfl

/-- In a holomorphic bundle isomorphism `Φ : E ≅ E'`, compatibility on `U₀` implies compatibility
on `U_∞`. -/
theorem holomorphicGaugeEquiv_omegaInf_of_omega0 {C C' : Rank2MeromorphicConnection}
    (Φ : Rank2BundleIso C.bundle C'.bundle)
    (h0 : C.omega0 = gaugeTransform Φ.mat0 C'.omega0) :
    C.omegaInf = gaugeTransform Φ.matInf C'.omegaInf := by
  have h1 : gaugeTransform C.bundle.cocycle C.omegaInf =
      gaugeTransform (C'.bundle.cocycle * Φ.mat0) C'.omegaInf := by
    rw [← C.compat, h0, C'.compat, ← gaugeTransform_mul]
  rw [← Φ.compat, gaugeTransform_mul] at h1
  have h2 := congrArg (gaugeTransform C.bundle.cocycle⁻¹) h1
  rw [← gaugeTransform_mul, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one,
    gaugeTransform_one] at h2
  exact h2

theorem holomorphicGaugeEquiv_refl (C : Rank2MeromorphicConnection) :
    HolomorphicGaugeEquiv C C :=
  ⟨rfl, Rank2BundleIso.refl C.bundle,
    by rw [Rank2BundleIso.refl_mat0, gaugeTransform_one],
    by rw [Rank2BundleIso.refl_matInf, gaugeTransform_one]⟩

theorem holomorphicGaugeEquiv_symm {C C' : Rank2MeromorphicConnection}
    (h : HolomorphicGaugeEquiv C C') : HolomorphicGaugeEquiv C' C := by
  rcases h with ⟨hD, Φ, h0, hInf⟩
  exact ⟨hD.symm, Φ.symm,
    by rw [Rank2BundleIso.symm_mat0]; exact gaugeTransform_inv_eq h0,
    by rw [Rank2BundleIso.symm_matInf]; exact gaugeTransform_inv_eq hInf⟩

theorem holomorphicGaugeEquiv_trans {C₁ C₂ C₃ : Rank2MeromorphicConnection}
    (h₁₂ : HolomorphicGaugeEquiv C₁ C₂) (h₂₃ : HolomorphicGaugeEquiv C₂ C₃) :
    HolomorphicGaugeEquiv C₁ C₃ := by
  rcases h₁₂ with ⟨hD₁₂, Φ, h0₁, hInf₁⟩; rcases h₂₃ with ⟨hD₂₃, Ψ, h0₂, hInf₂⟩
  exact ⟨hD₁₂.trans hD₂₃, Φ.trans Ψ,
    by rw [h0₁, h0₂, ← gaugeTransform_mul, Rank2BundleIso.trans_mat0],
    by rw [hInf₁, hInf₂, ← gaugeTransform_mul, Rank2BundleIso.trans_matInf]⟩

/-- Holomorphic gauge transformations map `∇`-horizontal sections bijectively to `∇'`-horizontal
sections (`Section 1.3`, lines 437–438). -/
theorem holomorphicGaugeEquiv_horizontal_iff {C C' : Rank2MeromorphicConnection}
    (Φ : Rank2BundleIso C.bundle C'.bundle)
    (h0 : C.omega0 = gaugeTransform Φ.mat0 C'.omega0) (Y : Fin 2 → RatFunc ℂ) :
    covariantDeriv C'.omega0 ((Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ Y) = 0 ↔
      covariantDeriv C.omega0 Y = 0 := by
  rw [h0]; exact covariantDeriv_cocycle_horizontal_iff Φ.mat0 C'.omega0 Y

/-- **Example 1.7 (`\label{gaugeloc}`, lines 443–448):** around a double pole at `x = 0`,
`Ω = A₂ / x² + A₁ / x + H` transformed by a local holomorphic gauge matrix
`Φ = M₀ + M₁ x + x² R` (`M₀ ∈ GL₂(ℂ)`, `H, R` regular at `0`) has:
- order-`(-2)` coefficient `M₀⁻¹ A₂ M₀`, and
- order-`(-1)` coefficient `M₀⁻¹ A₁ M₀ + M₀⁻¹ A₂ M₁ - M₀⁻¹ M₁ M₀⁻¹ A₂ M₀`. -/
theorem example_1_7_doublePole_gauge
    (A₂ A₁ M₁ : Matrix (Fin 2) (Fin 2) ℂ) (M₀ : GL (Fin 2) ℂ)
    (H R : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (hH : ∀ i j, IsRegAt 0 (H i j)) (hR : ∀ i j, IsRegAt 0 (R i j))
    (Φ : GL (Fin 2) (RatFunc ℂ))
    (hΦ : (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      (M₀ : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C +
      (RatFunc.X : RatFunc ℂ) • M₁.map RatFunc.C +
      ((RatFunc.X : RatFunc ℂ) ^ 2) • R) :
    let Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
      ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ • A₂.map RatFunc.C +
      (RatFunc.X : RatFunc ℂ)⁻¹ • A₁.map RatFunc.C + H
    let M0i : Matrix (Fin 2) (Fin 2) ℂ := (M₀⁻¹ : GL (Fin 2) ℂ)
    connDoublePoleAt (gaugeTransform Φ Ω) 0 = M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) ∧
    connResAt (gaugeTransform Φ Ω) ((0 : ℂ) : OnePoint ℂ) =
      M0i * A₁ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) + M0i * A₂ * M₁ -
        M0i * M₁ * M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro Ω M0i
  have hΦ_reg : ∀ i j, IsRegAt 0 ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun i j ↦ by
    rw [hΦ]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact isRegAt_add
      (isRegAt_add (isRegAt_const 0 _) (isRegAt_mul (isRegAt_X 0) (isRegAt_const 0 _)))
      (isRegAt_mul (by rw [sq]; exact isRegAt_mul (isRegAt_X 0) (isRegAt_X 0)) (hR i j))
  have hΦ_eval : ∀ i j,
      ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).eval (RingHom.id ℂ) 0 =
        (M₀ : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j ↦ by
    rw [hΦ]
    have hX2 : IsRegAt 0 ((RatFunc.X : RatFunc ℂ) ^ 2) := by
      rw [sq]; exact isRegAt_mul (isRegAt_X 0) (isRegAt_X 0)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [eval_add_of_isRegAt (isRegAt_add (isRegAt_const 0 _)
      (isRegAt_mul (isRegAt_X 0) (isRegAt_const 0 _))) (isRegAt_mul hX2 (hR i j)),
      eval_add_of_isRegAt (isRegAt_const 0 _) (isRegAt_mul (isRegAt_X 0) (isRegAt_const 0 _)),
      eval_mul_of_isRegAt (isRegAt_X 0) (isRegAt_const 0 _),
      eval_mul_of_isRegAt hX2 (hR i j), eval_C, eval_X, zero_mul, add_zero,
      show ((RatFunc.X : RatFunc ℂ) ^ 2).eval (RingHom.id ℂ) 0 = 0 by
        rw [sq, eval_mul_of_isRegAt (isRegAt_X 0) (isRegAt_X 0), eval_X, mul_zero],
      zero_mul, add_zero]
  have hdet_reg : IsRegAt 0 ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) := by
    rw [Matrix.det_fin_two]
    exact isRegAt_sub (isRegAt_mul (hΦ_reg 0 0) (hΦ_reg 1 1))
      (isRegAt_mul (hΦ_reg 0 1) (hΦ_reg 1 0))
  have hdet_eval : ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).eval (RingHom.id ℂ) 0 =
      (M₀ : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two,
      eval_sub_of_isRegAt (isRegAt_mul (hΦ_reg 0 0) (hΦ_reg 1 1))
        (isRegAt_mul (hΦ_reg 0 1) (hΦ_reg 1 0)),
      eval_mul_of_isRegAt (hΦ_reg 0 0) (hΦ_reg 1 1),
      eval_mul_of_isRegAt (hΦ_reg 0 1) (hΦ_reg 1 0),
      hΦ_eval 0 0, hΦ_eval 1 1, hΦ_eval 0 1, hΦ_eval 1 0]
  have hdet0 : (M₀ : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := M₀.det_ne_zero
  have hΦi_eq : ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)⁻¹ •
        (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).adjugate := by
    have hmul : (((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)⁻¹ •
        (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).adjugate) *
        (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ Φ.det_ne_zero, one_smul]
    have hright := congrArg (· * ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) hmul
    rw [Matrix.mul_assoc, gl_mul_inv, Matrix.mul_one, Matrix.one_mul] at hright; exact hright.symm
  have hΦi_reg : ∀ i j, IsRegAt 0
      (((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun i j ↦ by
    rw [hΦi_eq, Matrix.adjugate_fin_two]
    have hinv_reg : IsRegAt 0 ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)⁻¹ := by
      rw [inv_eq_one_div]
      exact isRegAt_div (isRegAt_one 0) hdet_reg (by rw [hdet_eval]; exact hdet0)
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    · exact isRegAt_mul hinv_reg (hΦ_reg 1 1)
    · exact isRegAt_mul hinv_reg (isRegAt_neg (hΦ_reg 0 1))
    · exact isRegAt_mul hinv_reg (isRegAt_neg (hΦ_reg 1 0))
    · exact isRegAt_mul hinv_reg (hΦ_reg 0 0)
  have hΦi_eval : ∀ i j,
      (((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).eval
        (RingHom.id ℂ) 0 = M0i i j := by
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ (((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).eval (RingHom.id ℂ) 0
    have hEM : E * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext i j
      have h2 := congrArg (fun r : RatFunc ℂ ↦ r.eval (RingHom.id ℂ) 0)
        (congrFun (congrFun (gl_inv_mul Φ) i) j)
      rw [eval_matMul_of_isRegAt hΦi_reg hΦ_reg i j,
        show (Matrix.of fun r s ↦ ((Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) r s).eval
          (RingHom.id ℂ) 0) = (M₀ : Matrix (Fin 2) (Fin 2) ℂ) from Matrix.ext hΦ_eval] at h2
      have hev1 : (1 : RatFunc ℂ).eval (RingHom.id ℂ) 0 = 1 := by rw [← map_one RatFunc.C, eval_C]
      have hev0 : (0 : RatFunc ℂ).eval (RingHom.id ℂ) 0 = 0 := by rw [← map_zero RatFunc.C, eval_C]
      rw [h2]; fin_cases i <;> fin_cases j <;> simp [hev1, hev0]
    have hE_eq : E = M0i := by
      calc E = E * ((M₀ : Matrix (Fin 2) (Fin 2) ℂ) * M0i) := by
            rw [show (M₀ : Matrix (Fin 2) (Fin 2) ℂ) * M0i = 1 from
              congrArg Units.val (mul_inv_cancel M₀), Matrix.mul_one]
        _ = (E * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)) * M0i := (Matrix.mul_assoc _ _ _).symm
        _ = M0i := by rw [hEM, Matrix.one_mul]
    intro i j; exact congrFun (congrFun hE_eq i) j
  have hMR_reg : ∀ i j, IsRegAt 0 ((M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R) i j) :=
    fun i j ↦ isRegAt_add (isRegAt_const 0 _) (isRegAt_mul (isRegAt_X 0) (hR i j))
  let Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
    ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
      (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R)
  have hQ_reg : ∀ i j, IsRegAt 0 (Q i j) := isRegAt_matMul hΦi_reg hMR_reg
  have hQ_eval : ∀ i j, (Q i j).eval (RingHom.id ℂ) 0 = (M0i * M₁) i j := fun i j ↦ by
    rw [show (Q i j).eval (RingHom.id ℂ) 0 = _ from eval_matMul_of_isRegAt hΦi_reg hMR_reg i j]
    refine congrFun (congrFun (congrArg₂ (· * ·) ?_ ?_) i) j
    · ext r s; exact hΦi_eval r s
    · ext r s; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      rw [eval_add_of_isRegAt (isRegAt_const 0 _) (isRegAt_mul (isRegAt_X 0) (hR r s)),
        eval_mul_of_isRegAt (isRegAt_X 0) (hR r s), eval_C, eval_X, zero_mul, add_zero]
  have hΦi_exp : ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      M0i.map RatFunc.C - (RatFunc.X : RatFunc ℂ) • (Q * M0i.map RatFunc.C) := by
    have h1 : (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
        (M₀ : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C +
          (RatFunc.X : RatFunc ℂ) • (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R) := by
      rw [hΦ, smul_add, smul_smul, ← sq, add_assoc]
    have h2 : (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
        ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          (M₀ : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C + (RatFunc.X : RatFunc ℂ) • Q := by
      calc (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
            ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * Φ :=
              (gl_inv_mul Φ).symm
        _ = _ := by rw [h1, Matrix.mul_add, Matrix.mul_smul]
    have h3 := congrArg (· * M0i.map RatFunc.C) h2
    rw [Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      show (M₀ : Matrix (Fin 2) (Fin 2) ℂ) * M0i = 1 from congrArg Units.val (mul_inv_cancel M₀),
      show (1 : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      Matrix.mul_one, Matrix.smul_mul] at h3
    exact eq_sub_of_add_eq h3.symm
  let B₂ : Matrix (Fin 2) (Fin 2) ℂ := M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    M0i * A₁ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) + M0i * A₂ * M₁ -
      M0i * M₁ * M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)
  let S : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
    gaugeTransform Φ Ω - ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ • B₂.map RatFunc.C -
      (RatFunc.X : RatFunc ℂ)⁻¹ • B₁.map RatFunc.C
  have hS_reg : ∀ i j, IsRegAt 0 (S i j) := by
    have hS_eq : S =
        (RatFunc.X : RatFunc ℂ)⁻¹ •
          (((M0i * M₁) * B₂).map RatFunc.C - Q * B₂.map RatFunc.C) +
        (M0i.map RatFunc.C * A₂.map RatFunc.C * R -
          Q * M0i.map RatFunc.C * A₂.map RatFunc.C *
            (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R) +
          M0i.map RatFunc.C * A₁.map RatFunc.C *
            (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R) -
          Q * M0i.map RatFunc.C * A₁.map RatFunc.C * Φ +
          ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * H * Φ +
          ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            ratFuncMatrixDeriv Φ) := by
      have hΦ1 : (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          (M₀ : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C +
            (RatFunc.X : RatFunc ℂ) • (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R) := by
        rw [hΦ, smul_add, smul_smul, ← sq, add_assoc]
      have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := x_ne_zero
      have hx2 : (RatFunc.X : RatFunc ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      dsimp only [S]; rw [gaugeTransform_def]; dsimp only [Ω, B₂, B₁]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [show ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            A₂.map RatFunc.C * (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          (M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)).map RatFunc.C + (RatFunc.X : RatFunc ℂ) •
            ((M0i * A₂ * M₁).map RatFunc.C -
              Q * (M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)).map RatFunc.C) +
          ((RatFunc.X : RatFunc ℂ) ^ 2) •
            (M0i.map RatFunc.C * A₂.map RatFunc.C * R -
              Q * M0i.map RatFunc.C * A₂.map RatFunc.C *
                (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R)) by
        conv_lhs => rw [hΦi_exp, hΦ1]
        simp only [Matrix.map_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_sub, smul_smul, ← sq]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_assoc,
          smul_eq_mul]; ring,
        show ((Φ⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            A₁.map RatFunc.C * (Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          (M0i * A₁ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)).map RatFunc.C + (RatFunc.X : RatFunc ℂ) •
            (M0i.map RatFunc.C * A₁.map RatFunc.C *
              (M₁.map RatFunc.C + (RatFunc.X : RatFunc ℂ) • R) -
              Q * M0i.map RatFunc.C * A₁.map RatFunc.C * Φ) by
        conv_lhs => rw [hΦi_exp]
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
        conv_lhs => arg 1; rw [hΦ1]
        simp only [Matrix.map_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hx0, inv_mul_cancel₀ hx2, one_smul,
        show ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ * (RatFunc.X : RatFunc ℂ) =
          (RatFunc.X : RatFunc ℂ)⁻¹ by field_simp [hx0]]
      ext a b
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.map_apply, map_add, map_sub, Matrix.mul_assoc, smul_eq_mul]
      ring
    have hQdiff : ∀ i j, IsRegAt 0
        ((RatFunc.X : RatFunc ℂ)⁻¹ *
          (((M0i * M₁) * B₂).map RatFunc.C - Q * B₂.map RatFunc.C) i j) := by
      intro i j
      set f : RatFunc ℂ := (((M0i * M₁) * B₂).map RatFunc.C - Q * B₂.map RatFunc.C) i j
      have hB2 : ∀ r s, IsRegAt 0 ((B₂.map RatFunc.C) r s) := fun _ _ ↦ isRegAt_const 0 _
      have hf_reg : IsRegAt 0 f := isRegAt_sub (isRegAt_const 0 _) (isRegAt_matMul hQ_reg hB2 i j)
      have hf0 : f.eval (RingHom.id ℂ) 0 = 0 := by
        dsimp only [f]
        rw [Matrix.sub_apply, Matrix.map_apply,
          eval_sub_of_isRegAt (isRegAt_const 0 _) (isRegAt_matMul hQ_reg hB2 i j), eval_C,
          eval_matMul_of_isRegAt hQ_reg hB2 i j,
          show (Matrix.of fun r s ↦ (Q r s).eval (RingHom.id ℂ) 0) = M0i * M₁ from
            Matrix.ext hQ_eval,
          show (Matrix.of fun r s ↦ (B₂.map RatFunc.C r s).eval (RingHom.id ℂ) 0) = B₂ from
            Matrix.ext fun r s ↦ eval_C 0 (B₂ r s), sub_self]
      have hfn0 : f.num.eval 0 = 0 := by
        have h1 := (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom f).symm
          ((isRegAt_def 0 f).mp hf_reg)).2
        rw [hf0] at h1
        exact (div_eq_zero_iff.mp h1.symm).resolve_right ((isRegAt_def 0 f).mp hf_reg)
      obtain ⟨p, hp⟩ := Polynomial.dvd_iff_isRoot.mpr hfn0
      have hxf : (RatFunc.X : RatFunc ℂ)⁻¹ * f =
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) f.denom := by
        conv_lhs => rw [← RatFunc.num_div_denom f, hp, map_mul, map_sub, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C, map_zero, sub_zero]
        have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := x_ne_zero; field_simp [hx0]
      exact (isRegAt_def 0 _).mpr
        (ratFunc_eval_eq_div_of_ne_zero hxf ((isRegAt_def 0 f).mp hf_reg)).1
    have hC_reg : ∀ (C : Matrix (Fin 2) (Fin 2) ℂ) i j, IsRegAt 0 ((C.map RatFunc.C) i j) :=
      fun _ _ _ ↦ isRegAt_const 0 _
    intro i j; rw [hS_eq]
    refine isRegAt_add (hQdiff i j) (isRegAt_add (isRegAt_add (isRegAt_sub (isRegAt_add
      (isRegAt_sub (isRegAt_matMul (isRegAt_matMul (hC_reg M0i) (hC_reg A₂)) hR i j)
        (isRegAt_matMul (isRegAt_matMul (isRegAt_matMul hQ_reg (hC_reg M0i)) (hC_reg A₂))
          hMR_reg i j))
      (isRegAt_matMul (isRegAt_matMul (hC_reg M0i) (hC_reg A₁)) hMR_reg i j))
      (isRegAt_matMul (isRegAt_matMul (isRegAt_matMul hQ_reg (hC_reg M0i)) (hC_reg A₁))
        hΦ_reg i j))
      (isRegAt_matMul (isRegAt_matMul hΦi_reg hH) hΦ_reg i j))
      (isRegAt_matMul hΦi_reg (fun a b ↦ by
        rw [ratFuncMatrixDeriv_apply]; exact isRegAt_deriv (hΦ_reg a b)) i j))
  have hG_eq : gaugeTransform Φ Ω =
      ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ • B₂.map RatFunc.C +
      (RatFunc.X : RatFunc ℂ)⁻¹ • B₁.map RatFunc.C + S := by dsimp only [S]; abel
  constructor
  · ext i j
    rw [connDoublePoleAt_def, connResAt_apply, hG_eq]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul, sub_zero,
      map_zero]
    have hmul : (RatFunc.X : RatFunc ℂ) *
        (((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ * RatFunc.C (B₂ i j) +
          (RatFunc.X : RatFunc ℂ)⁻¹ * RatFunc.C (B₁ i j) + S i j) =
        RatFunc.C (B₂ i j) / (RatFunc.X - RatFunc.C 0) +
          (RatFunc.C (B₁ i j) + RatFunc.X * S i j) := by
      have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := x_ne_zero
      rw [map_zero, sub_zero]; field_simp [hx0]; ring
    rw [hmul, ratFuncOneForm_residue_add, residue_coe_C_div_X_sub,
      residue_coe_eq_zero_of_isRegAt (isRegAt_add (isRegAt_const 0 _)
        (isRegAt_mul (isRegAt_X 0) (hS_reg i j))), add_zero]
  · ext i j
    rw [connResAt_apply, hG_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [ratFuncOneForm_residue_add, ratFuncOneForm_residue_add,
      show ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ * RatFunc.C (B₂ i j) =
        RatFunc.C (B₂ i j) / (RatFunc.X - RatFunc.C 0) ^ 2 by
          rw [map_zero, sub_zero, div_eq_inv_mul],
      ratFuncOneForm_residue_coe_div_sub_sq, zero_add,
      show (RatFunc.X : RatFunc ℂ)⁻¹ * RatFunc.C (B₁ i j) =
        RatFunc.C (B₁ i j) / (RatFunc.X - RatFunc.C 0) by rw [map_zero, sub_zero, div_eq_inv_mul],
      residue_coe_C_div_X_sub, residue_coe_eq_zero_of_isRegAt (hS_reg i j), add_zero]

/-- **Remark after Example 1.7 (`Section 1.3`, line 449):** when the leading double-pole matrix
`A₂` has distinct eigenvalues `l₁ ≠ l₂` (`M₀⁻¹ A₂ M₀ = diag(l₁, l₂)`), a linear holomorphic
gauge transformation `Φ = M₀ + M₁ x` diagonalizes BOTH the order-`(-2)` and order-`(-1)` terms
of the principal part at `x = 0`. -/
theorem exists_doublePole_principalPart_diag
    (A₂ A₁ : Matrix (Fin 2) (Fin 2) ℂ) (M₀ : GL (Fin 2) ℂ) (l₁ l₂ : ℂ) (hne : l₁ ≠ l₂)
    (hdiag : ((M₀⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * A₂ *
      (M₀ : Matrix (Fin 2) (Fin 2) ℂ) = !![l₁, 0; 0, l₂]) :
    ∃ (M₁ : Matrix (Fin 2) (Fin 2) ℂ) (d₁ d₂ : ℂ),
      let M0i : Matrix (Fin 2) (Fin 2) ℂ := (M₀⁻¹ : GL (Fin 2) ℂ)
      M0i * A₁ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) + M0i * A₂ * M₁ -
        M0i * M₁ * M0i * A₂ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) = !![d₁, 0; 0, d₂] := by
  let M0i : Matrix (Fin 2) (Fin 2) ℂ := (M₀⁻¹ : GL (Fin 2) ℂ)
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := M0i * A₁ * (M₀ : Matrix (Fin 2) (Fin 2) ℂ)
  let K : Matrix (Fin 2) (Fin 2) ℂ := !![0, B₁ 0 1 / (l₂ - l₁); B₁ 1 0 / (l₁ - l₂), 0]
  refine ⟨(M₀ : Matrix (Fin 2) (Fin 2) ℂ) * K, B₁ 0 0, B₁ 1 1, ?_⟩
  have hMMi : M0i * (M₀ : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    congrArg Units.val (inv_mul_cancel M₀)
  have hterm1 : M0i * A₂ * ((M₀ : Matrix (Fin 2) (Fin 2) ℂ) * K) = !![l₁, 0; 0, l₂] * K := by
    rw [← Matrix.mul_assoc, hdiag]
  have hterm2 : M0i * ((M₀ : Matrix (Fin 2) (Fin 2) ℂ) * K) * M0i * A₂ *
      (M₀ : Matrix (Fin 2) (Fin 2) ℂ) = K * !![l₁, 0; 0, l₂] := by
    rw [← Matrix.mul_assoc M0i, hMMi, Matrix.one_mul, Matrix.mul_assoc K, Matrix.mul_assoc K, hdiag]
  dsimp only
  rw [hterm1, hterm2]
  have h12 : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  have h21 : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, K, B₁, M0i]
  · ring
  · field_simp [h21]; ring
  · field_simp [h12]; ring
  · ring

end HolomorphicGauge

/-! ### 3. Meromorphic Gauge Transformations & Elementary Transformations (`Prop. 1.8`) -/

section MeromorphicGaugeAndElm

/-- **Definition (`Section 1.3`, lines 454–456):** two rank-2 meromorphic connections
`(E, D, ∇)` and `(E', D', ∇')` on `ℙ¹_ℂ` are meromorphically gauge equivalent if there exists a
birational bundle isomorphism `(Ψ₀, Ψ_∞)` (`Ψ_∞ g = g' Ψ₀`) with `∇ = Ψ* ∇'`. -/
def MeromorphicGaugeEquivConn (C C' : Rank2MeromorphicConnection) : Prop :=
  ∃ Ψ₀ ΨInf : GL (Fin 2) (RatFunc ℂ),
    ΨInf * C.bundle.cocycle = C'.bundle.cocycle * Ψ₀ ∧
    C.omega0 = gaugeTransform Ψ₀ C'.omega0 ∧
    C.omegaInf = gaugeTransform ΨInf C'.omegaInf

theorem meromorphicGaugeEquivConn_def (C C' : Rank2MeromorphicConnection) :
    MeromorphicGaugeEquivConn C C' ↔
      ∃ Ψ₀ ΨInf : GL (Fin 2) (RatFunc ℂ),
        ΨInf * C.bundle.cocycle = C'.bundle.cocycle * Ψ₀ ∧
        C.omega0 = gaugeTransform Ψ₀ C'.omega0 ∧
        C.omegaInf = gaugeTransform ΨInf C'.omegaInf := by rfl

theorem meromorphicGaugeEquivConn_refl (C : Rank2MeromorphicConnection) :
    MeromorphicGaugeEquivConn C C :=
  ⟨1, 1, by simp, by simp, by simp⟩

theorem meromorphicGaugeEquivConn_symm {C C' : Rank2MeromorphicConnection}
    (h : MeromorphicGaugeEquivConn C C') : MeromorphicGaugeEquivConn C' C := by
  rcases h with ⟨Ψ₀, ΨInf, hcompat, h0, hInf⟩
  refine ⟨Ψ₀⁻¹, ΨInf⁻¹, ?_, gaugeTransform_inv_eq h0, gaugeTransform_inv_eq hInf⟩
  calc ΨInf⁻¹ * C'.bundle.cocycle = ΨInf⁻¹ * (C'.bundle.cocycle * Ψ₀) * Ψ₀⁻¹ := by group
    _ = ΨInf⁻¹ * (ΨInf * C.bundle.cocycle) * Ψ₀⁻¹ := by rw [hcompat]
    _ = C.bundle.cocycle * Ψ₀⁻¹ := by group

theorem meromorphicGaugeEquivConn_trans {C₁ C₂ C₃ : Rank2MeromorphicConnection}
    (h₁₂ : MeromorphicGaugeEquivConn C₁ C₂) (h₂₃ : MeromorphicGaugeEquivConn C₂ C₃) :
    MeromorphicGaugeEquivConn C₁ C₃ := by
  rcases h₁₂ with ⟨Ψ₀, ΨInf, hc₁, h0₁, hInf₁⟩; rcases h₂₃ with ⟨Φ₀, ΦInf, hc₂, h0₂, hInf₂⟩
  exact ⟨Φ₀ * Ψ₀, ΦInf * ΨInf, by rw [mul_assoc, hc₁, ← mul_assoc, hc₂, mul_assoc],
    by rw [h0₁, h0₂, ← gaugeTransform_mul], by rw [hInf₁, hInf₂, ← gaugeTransform_mul]⟩

theorem holomorphicGaugeEquiv_imp_meromorphic {C C' : Rank2MeromorphicConnection}
    (h : HolomorphicGaugeEquiv C C') : MeromorphicGaugeEquivConn C C' := by
  rcases h with ⟨_, Φ, h0, hInf⟩; exact ⟨Φ.mat0, Φ.matInf, Φ.compat, h0, hInf⟩

private noncomputable def diagGL (a b : RatFunc ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    GL (Fin 2) (RatFunc ℂ) where
  val := !![a, 0; 0, b]
  inv := !![a⁻¹, 0; 0, b⁻¹]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]

/-- **Equation `\eqref{elemtransexpr}` (`Section 1.3`, line 472):** local matrix of the positive
elementary transformation `elm⁺_{l, x₀} = diag(x - x₀, 1)`. -/
noncomputable def elmPlusMatrix (x₀ : ℂ) : GL (Fin 2) (RatFunc ℂ) :=
  diagGL (RatFunc.X - RatFunc.C x₀) 1 (ratFunc_X_sub_C_ne_zero x₀) one_ne_zero

theorem elmPlusMatrix_val (x₀ : ℂ) :
    ((elmPlusMatrix x₀ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![RatFunc.X - RatFunc.C x₀, 0; 0, 1] := by rfl

theorem elmPlusMatrix_inv_val (x₀ : ℂ) :
    (((elmPlusMatrix x₀)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![(RatFunc.X - RatFunc.C x₀)⁻¹, 0; 0, 1] := by
  change !![(RatFunc.X - RatFunc.C x₀)⁻¹, 0; 0, 1⁻¹] = _; simp

/-- **Equation `\eqref{elemtransexpr}` (`Section 1.3`, line 472):** local matrix of the negative
elementary transformation `elm⁻_{l, x₀} = diag(1, (x - x₀)⁻¹)`. -/
noncomputable def elmMinusMatrix (x₀ : ℂ) : GL (Fin 2) (RatFunc ℂ) :=
  diagGL 1 (RatFunc.X - RatFunc.C x₀)⁻¹ one_ne_zero (inv_ne_zero (ratFunc_X_sub_C_ne_zero x₀))

theorem elmMinusMatrix_val (x₀ : ℂ) :
    ((elmMinusMatrix x₀ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![1, 0; 0, (RatFunc.X - RatFunc.C x₀)⁻¹] := by rfl

theorem elmMinusMatrix_inv_val (x₀ : ℂ) :
    (((elmMinusMatrix x₀)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![1, 0; 0, RatFunc.X - RatFunc.C x₀] := by
  change !![1⁻¹, 0; 0, (RatFunc.X - RatFunc.C x₀)⁻¹⁻¹] = _; simp

/-- Diagonal rational gauge matrix `diag((X - x₀) / X, 1)` used to match `elmPlusMatrix` at `∞`. -/
noncomputable def diagRatioPlus (x₀ : ℂ) : GL (Fin 2) (RatFunc ℂ) :=
  diagGL ((RatFunc.X - RatFunc.C x₀) / RatFunc.X) 1
    (div_ne_zero (ratFunc_X_sub_C_ne_zero x₀) x_ne_zero) one_ne_zero

theorem diagRatioPlus_val (x₀ : ℂ) :
    ((diagRatioPlus x₀ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![(RatFunc.X - RatFunc.C x₀) / RatFunc.X, 0; 0, 1] := by rfl

theorem diagRatioPlus_inv_val (x₀ : ℂ) :
    (((diagRatioPlus x₀)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![RatFunc.X / (RatFunc.X - RatFunc.C x₀), 0; 0, 1] := by
  change !![((RatFunc.X - RatFunc.C x₀) / RatFunc.X)⁻¹, 0; 0, 1⁻¹] = _
  simp [inv_div]

private noncomputable def diagRatioMinus (x₀ : ℂ) : GL (Fin 2) (RatFunc ℂ) :=
  diagGL 1 (RatFunc.X / (RatFunc.X - RatFunc.C x₀)) one_ne_zero
    (div_ne_zero x_ne_zero (ratFunc_X_sub_C_ne_zero x₀))

/-- Rational functions regular at `∞ ∈ ℙ¹_ℂ` (`intDegree r ≤ 0`). -/
def IsRegularAtInfty (r : RatFunc ℂ) : Prop := r.intDegree ≤ 0

theorem isRegularAtInfty_def (r : RatFunc ℂ) : IsRegularAtInfty r ↔ r.intDegree ≤ 0 := by rfl
theorem isRegularAtInfty_zero : IsRegularAtInfty 0 := by simp [IsRegularAtInfty]
theorem isRegularAtInfty_one : IsRegularAtInfty 1 := by simp [IsRegularAtInfty]
theorem isRegularAtInfty_const (c : ℂ) : IsRegularAtInfty (RatFunc.C c) := by
  simp [IsRegularAtInfty]

theorem isRegularAtInfty_add {r s : RatFunc ℂ}
    (hr : IsRegularAtInfty r) (hs : IsRegularAtInfty s) : IsRegularAtInfty (r + s) := by
  rw [isRegularAtInfty_def] at hr hs ⊢
  rcases eq_or_ne r 0 with rfl | _; · simpa using hs
  rcases eq_or_ne s 0 with rfl | _; · simpa using hr
  rcases eq_or_ne (r + s) 0 with h0 | h0; · simp [h0]
  exact (RatFunc.intDegree_add_le h0).trans (max_le hr hs)

theorem isRegularAtInfty_neg {r : RatFunc ℂ} (hr : IsRegularAtInfty r) :
    IsRegularAtInfty (-r) := by rw [isRegularAtInfty_def, RatFunc.intDegree_neg]; exact hr

theorem isRegularAtInfty_sub {r s : RatFunc ℂ}
    (hr : IsRegularAtInfty r) (hs : IsRegularAtInfty s) : IsRegularAtInfty (r - s) := by
  rw [sub_eq_add_neg]; exact isRegularAtInfty_add hr (isRegularAtInfty_neg hs)

theorem isRegularAtInfty_mul {r s : RatFunc ℂ}
    (hr : IsRegularAtInfty r) (hs : IsRegularAtInfty s) : IsRegularAtInfty (r * s) := by
  rw [isRegularAtInfty_def] at hr hs ⊢
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  rw [RatFunc.intDegree_mul hr0 hs0]; linarith

private theorem isRegularAtInfty_matMul {A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hA : ∀ i j, IsRegularAtInfty (A i j)) (hB : ∀ i j, IsRegularAtInfty (B i j)) :
    ∀ i j, IsRegularAtInfty ((A * B) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact isRegularAtInfty_add (isRegularAtInfty_mul (hA i 0) (hB 0 j))
    (isRegularAtInfty_mul (hA i 1) (hB 1 j))

private theorem intDegree_X_sub_C (x₀ : ℂ) :
    (RatFunc.X - RatFunc.C x₀ : RatFunc ℂ).intDegree = 1 := by
  rw [show (RatFunc.X - RatFunc.C x₀ : RatFunc ℂ) =
    algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C x₀) by simp,
    RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]; rfl

private theorem isRegularAtInfty_X_sub_div_X (x₀ : ℂ) :
    IsRegularAtInfty ((RatFunc.X - RatFunc.C x₀) / RatFunc.X) := by
  rw [isRegularAtInfty_def, div_eq_mul_inv,
    RatFunc.intDegree_mul (ratFunc_X_sub_C_ne_zero x₀) (inv_ne_zero x_ne_zero),
    intDegree_X_sub_C, RatFunc.intDegree_inv, RatFunc.intDegree_X]; omega

private theorem isRegularAtInfty_X_div_X_sub (x₀ : ℂ) :
    IsRegularAtInfty (RatFunc.X / (RatFunc.X - RatFunc.C x₀)) := by
  rw [isRegularAtInfty_def, div_eq_mul_inv,
    RatFunc.intDegree_mul x_ne_zero (inv_ne_zero (ratFunc_X_sub_C_ne_zero x₀)),
    RatFunc.intDegree_X, RatFunc.intDegree_inv, intDegree_X_sub_C]; omega

private theorem isRegularAtInfty_one_gl : ∀ i j,
    IsRegularAtInfty (((1 : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [isRegularAtInfty_one, isRegularAtInfty_zero]

private theorem isRegularOnOverlap_X_sub_div_X (x₀ : ℂ) :
    IsRegularOnOverlap ((RatFunc.X - RatFunc.C x₀) / RatFunc.X) := by
  rw [div_eq_mul_inv]
  exact isRegularOnOverlap_mul (isRegularOnOverlap_sub isRegularOnOverlap_X
    (isRegularOnOverlap_const _)) isRegularOnOverlap_X_inv

private theorem det_intDegree_eq_zero_of_isRegularAtInfty {Q : GL (Fin 2) (RatFunc ℂ)}
    (hQ : ∀ i j, IsRegularAtInfty ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (hQi : ∀ i j, IsRegularAtInfty
      (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) :
    ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree = 0 := by
  have hle : ∀ M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ),
      (∀ i j, IsRegularAtInfty (M i j)) → M.det.intDegree ≤ 0 := fun M hM ↦ by
    rw [Matrix.det_fin_two]
    exact isRegularAtInfty_sub (isRegularAtInfty_mul (hM 0 0) (hM 1 1))
      (isRegularAtInfty_mul (hM 0 1) (hM 1 0))
  have h1 := hle _ hQ; have h2 := hle _ hQi
  have hinv : (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) =
      ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)⁻¹ := by
    have hm := congrArg Matrix.det (gl_mul_inv Q)
    rw [Matrix.det_mul, Matrix.det_one] at hm; exact eq_inv_of_mul_eq_one_right hm
  rw [hinv, RatFunc.intDegree_inv] at h2; omega

private theorem isRegAt_inv_X_sub {z x₀ : ℂ} (hz : z ≠ x₀) :
    IsRegAt z (RatFunc.X - RatFunc.C x₀)⁻¹ := by
  rw [← one_div]
  refine isRegAt_div (isRegAt_one z) (isRegAt_sub (isRegAt_X z) (isRegAt_const z x₀)) ?_
  rw [eval_sub_of_isRegAt (isRegAt_X z) (isRegAt_const z x₀), eval_X, eval_C]
  exact sub_ne_zero.mpr hz

/-- **Positive elementary transformation (`Section 1.3`, lines 461–474):** `EPlus` is obtained from
`E` by `elm⁺_{l, x₀}` at `x₀ ∈ ℂ` along `l = ℂ · v` if there exist `A ∈ GL₂(ℂ)` with first column
`v` and `ΨInf ∈ GL₂(𝒪_{ℙ¹, ∞})` satisfying
`ΨInf * E.cocycle = EPlus.cocycle * (elmPlusMatrix x₀ * (liftGLC A)⁻¹)`. -/
def IsElemTransPlus (E EPlus : Rank2BundleP1) (x₀ : ℂ) (v : Fin 2 → ℂ) : Prop :=
  ∃ (A : GL (Fin 2) ℂ) (ΨInf : GL (Fin 2) (RatFunc ℂ)),
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
    ΨInf * E.cocycle = EPlus.cocycle * (elmPlusMatrix x₀ * (liftGLC A)⁻¹) ∧
    (∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
    (∀ i j, IsRegularAtInfty
      (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))

theorem isElemTransPlus_def (E EPlus : Rank2BundleP1) (x₀ : ℂ) (v : Fin 2 → ℂ) :
    IsElemTransPlus E EPlus x₀ v ↔
      ∃ (A : GL (Fin 2) ℂ) (ΨInf : GL (Fin 2) (RatFunc ℂ)),
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
        ΨInf * E.cocycle = EPlus.cocycle * (elmPlusMatrix x₀ * (liftGLC A)⁻¹) ∧
        (∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
        (∀ i j, IsRegularAtInfty
          (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) := by
  rfl

/-- **Negative elementary transformation (`Section 1.3`, lines 461–474):** `EMinus` is obtained from
`E` by `elm⁻_{l, x₀}` at `x₀ ∈ ℂ` along `l = ℂ · v` if there exist `A ∈ GL₂(ℂ)` with first column
`v` and `ΨInf ∈ GL₂(𝒪_{ℙ¹, ∞})` satisfying
`ΨInf * E.cocycle = EMinus.cocycle * (elmMinusMatrix x₀ * (liftGLC A)⁻¹)`. -/
def IsElemTransMinus (E EMinus : Rank2BundleP1) (x₀ : ℂ) (v : Fin 2 → ℂ) : Prop :=
  ∃ (A : GL (Fin 2) ℂ) (ΨInf : GL (Fin 2) (RatFunc ℂ)),
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
    ΨInf * E.cocycle = EMinus.cocycle * (elmMinusMatrix x₀ * (liftGLC A)⁻¹) ∧
    (∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
    (∀ i j, IsRegularAtInfty
      (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))

theorem isElemTransMinus_def (E EMinus : Rank2BundleP1) (x₀ : ℂ) (v : Fin 2 → ℂ) :
    IsElemTransMinus E EMinus x₀ v ↔
      ∃ (A : GL (Fin 2) ℂ) (ΨInf : GL (Fin 2) (RatFunc ℂ)),
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
        ΨInf * E.cocycle = EMinus.cocycle * (elmMinusMatrix x₀ * (liftGLC A)⁻¹) ∧
        (∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
        (∀ i j, IsRegularAtInfty
          (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) := by
  rfl

private theorem isRegAt_psiInf_of_elm {E E' : Rank2BundleP1} {x₀ : ℂ}
    {A : GL (Fin 2) ℂ} {D ΨInf : GL (Fin 2) (RatFunc ℂ)}
    (hcompat : ΨInf * E.cocycle = E'.cocycle * (D * (liftGLC A)⁻¹))
    (hD : ∀ z : ℂ, z ≠ x₀ → ∀ i j, IsRegAt z ((D : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (hDi : ∀ z : ℂ, z ≠ x₀ → ∀ i j, IsRegAt z
      (((D⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) :
    ∀ z : ℂ, z ≠ 0 → z ≠ x₀ → ∀ i j,
      IsRegAt z ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) ∧
      IsRegAt z
        (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
  have h1 : ΨInf = E'.cocycle * (D * (liftGLC A)⁻¹) * E.cocycle⁻¹ := by
    calc ΨInf = (ΨInf * E.cocycle) * E.cocycle⁻¹ := by group
      _ = E'.cocycle * (D * (liftGLC A)⁻¹) * E.cocycle⁻¹ := by rw [hcompat]
  have h2 : ΨInf⁻¹ = E.cocycle * (liftGLC A * D⁻¹) * E'.cocycle⁻¹ := by rw [h1]; group
  intro z hz0 hzx i j
  constructor
  · rw [h1]; simp only [Units.val_mul]
    exact isRegAt_matMul (isRegAt_matMul (fun a b ↦ isRegAt_of_isRegularOnOverlap hz0
      (E'.cocycle_mem a b)) (isRegAt_matMul (hD z hzx) (fun _ _ ↦ isRegAt_const z _)))
      (fun a b ↦ isRegAt_of_isRegularOnOverlap hz0 (E.inv_mem a b)) i j
  · rw [h2]; simp only [Units.val_mul]
    exact isRegAt_matMul (isRegAt_matMul (fun a b ↦ isRegAt_of_isRegularOnOverlap hz0
      (E.cocycle_mem a b)) (isRegAt_matMul (fun _ _ ↦ isRegAt_const z _) (hDi z hzx)))
      (fun a b ↦ isRegAt_of_isRegularOnOverlap hz0 (E'.inv_mem a b)) i j

private theorem gl2_inv_mul_col0_zero {Q : GL (Fin 2) ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : M 0 0 = (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h1 : M 1 0 = (Q : Matrix (Fin 2) (Fin 2) ℂ) 1 0) :
    (((Q⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * M) 1 0 = 0 := by
  have h : ((Q⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (Q : Matrix (Fin 2) (Fin 2) ℂ) = 1 := congrArg Units.val (inv_mul_cancel Q)
  have h10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; exact h10

private theorem liftGLC_inv_mul (A₁ A₂ : GL (Fin 2) ℂ) :
    (liftGLC A₂)⁻¹ * liftGLC A₁ = liftGLC (A₂⁻¹ * A₁) := by
  apply Units.ext
  rw [Units.val_mul, liftGLC_inv_val, liftGLC_val, liftGLC_val, ← Matrix.map_mul]; rfl

private theorem elmPlus_conj_isRegularOnU0 (x₀ : ℂ) {C : GL (Fin 2) ℂ}
    (hC : (C : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ∀ i j, IsRegularOnU0 (((elmPlusMatrix x₀ * liftGLC C * (elmPlusMatrix x₀)⁻¹ :
      GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
  intro i j; rw [isRegularOnU0_def]
  simp only [Units.val_mul, elmPlusMatrix_val, elmPlusMatrix_inv_val, liftGLC_val]
  have hxa := ratFunc_X_sub_C_ne_zero x₀
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, hC, map_zero]
  · exact ⟨Polynomial.C ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0), by
      rw [RatFunc.algebraMap_C]; field_simp [hxa]⟩
  · exact ⟨(Polynomial.X - Polynomial.C x₀) * Polynomial.C ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1),
      by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨Polynomial.C ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 1), by simp⟩

private theorem elmMinus_conj_isRegularOnU0 (x₀ : ℂ) {C : GL (Fin 2) ℂ}
    (hC : (C : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ∀ i j, IsRegularOnU0 (((elmMinusMatrix x₀ * liftGLC C * (elmMinusMatrix x₀)⁻¹ :
      GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
  intro i j; rw [isRegularOnU0_def]
  simp only [Units.val_mul, elmMinusMatrix_val, elmMinusMatrix_inv_val, liftGLC_val]
  have hxa := ratFunc_X_sub_C_ne_zero x₀
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, hC, map_zero]
  · exact ⟨Polynomial.C ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0), by simp⟩
  · exact ⟨Polynomial.C ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * (Polynomial.X - Polynomial.C x₀),
      by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨Polynomial.C ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 1), by
      rw [RatFunc.algebraMap_C]; field_simp [hxa]⟩

private theorem unique_iso_of_elm {E E₁ E₂ : Rank2BundleP1} {v : Fin 2 → ℂ}
    {D : GL (Fin 2) (RatFunc ℂ)} {A₁ A₂ : GL (Fin 2) ℂ} {Ψ₁ Ψ₂ : GL (Fin 2) (RatFunc ℂ)}
    (hconj : ∀ C : GL (Fin 2) ℂ, (C : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 →
      ∀ i j, IsRegularOnU0 (((D * liftGLC C * D⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (h10 : (A₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0)
    (h11 : (A₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1)
    (h20 : (A₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0)
    (h21 : (A₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1)
    (hc₁ : Ψ₁ * E.cocycle = E₁.cocycle * (D * (liftGLC A₁)⁻¹))
    (hc₂ : Ψ₂ * E.cocycle = E₂.cocycle * (D * (liftGLC A₂)⁻¹))
    (h1 : ∀ i j, IsRegularAtInfty ((Ψ₁ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (h1i : ∀ i j, IsRegularAtInfty
      (((Ψ₁⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (h2 : ∀ i j, IsRegularAtInfty ((Ψ₂ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (h2i : ∀ i j, IsRegularAtInfty
      (((Ψ₂⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) :
    Nonempty (Rank2BundleIso E₁ E₂) := by
  let P₀ : GL (Fin 2) (RatFunc ℂ) := D * liftGLC (A₂⁻¹ * A₁) * D⁻¹
  have hP0 : ∀ i j, IsRegularOnU0 ((P₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    hconj _ (gl2_inv_mul_col0_zero (h10.trans h20.symm) (h11.trans h21.symm))
  have hP0i : ∀ i j, IsRegularOnU0
      (((P₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    rw [show P₀⁻¹ = D * liftGLC (A₁⁻¹ * A₂) * D⁻¹ by
      dsimp only [P₀]; rw [← liftGLC_inv_mul, ← liftGLC_inv_mul]; group]
    exact hconj _ (gl2_inv_mul_col0_zero (h20.trans h10.symm) (h21.trans h11.symm))
  have hcompat : Ψ₂ * Ψ₁⁻¹ * E₁.cocycle = E₂.cocycle * P₀ := by
    have hE : E.cocycle = Ψ₁⁻¹ * E₁.cocycle * (D * (liftGLC A₁)⁻¹) := by
      calc E.cocycle = Ψ₁⁻¹ * (Ψ₁ * E.cocycle) := by group
        _ = Ψ₁⁻¹ * E₁.cocycle * (D * (liftGLC A₁)⁻¹) := by rw [hc₁]; group
    have hc2' : Ψ₂ * (Ψ₁⁻¹ * E₁.cocycle * (D * (liftGLC A₁)⁻¹)) =
        E₂.cocycle * (D * (liftGLC A₂)⁻¹) := by rw [← hE, hc₂]
    dsimp only [P₀]; rw [← liftGLC_inv_mul]
    calc Ψ₂ * Ψ₁⁻¹ * E₁.cocycle
        = Ψ₂ * (Ψ₁⁻¹ * E₁.cocycle * (D * (liftGLC A₁)⁻¹)) * (liftGLC A₁ * D⁻¹) := by group
      _ = E₂.cocycle * (D * (liftGLC A₂)⁻¹) * (liftGLC A₁ * D⁻¹) := by rw [hc2']
      _ = E₂.cocycle * (D * ((liftGLC A₂)⁻¹ * liftGLC A₁) * D⁻¹) := by group
  have hmul_ov : ∀ A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ),
      (∀ i j, IsRegularOnOverlap (A i j)) → (∀ i j, IsRegularOnOverlap (B i j)) →
      ∀ i j, IsRegularOnOverlap ((A * B) i j) := fun A B hA hB i j ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact isRegularOnOverlap_add (isRegularOnOverlap_mul (hA i 0) (hB 0 j))
      (isRegularOnOverlap_mul (hA i 1) (hB 1 j))
  have hU0_ov : ∀ {r : RatFunc ℂ}, IsRegularOnU0 r → IsRegularOnOverlap r := fun h ↦ by
    rcases (isRegularOnU0_def _).mp h with ⟨p, hp⟩
    exact (isRegularOnOverlap_def _).mpr ⟨p, 0, by simp [hp]⟩
  have hPInf : Ψ₂ * Ψ₁⁻¹ = E₂.cocycle * P₀ * E₁.cocycle⁻¹ := by
    calc Ψ₂ * Ψ₁⁻¹ = (Ψ₂ * Ψ₁⁻¹ * E₁.cocycle) * E₁.cocycle⁻¹ := by group
      _ = E₂.cocycle * P₀ * E₁.cocycle⁻¹ := by rw [hcompat]
  have hPInfi : (Ψ₂ * Ψ₁⁻¹)⁻¹ = E₁.cocycle * P₀⁻¹ * E₂.cocycle⁻¹ := by rw [hPInf]; group
  refine ⟨⟨P₀, Ψ₂ * Ψ₁⁻¹, hP0, hP0i, fun i j ↦ ?_, fun i j ↦ ?_, hcompat⟩⟩
  · refine (isRegularOnUInf_def _).mpr ⟨?_, isRegularAtInfty_matMul h2 h1i i j⟩
    rw [hPInf]; simp only [Units.val_mul]
    exact hmul_ov _ _ (hmul_ov _ _ E₂.cocycle_mem fun a b ↦ hU0_ov (hP0 a b)) E₁.inv_mem i j
  · refine (isRegularOnUInf_def _).mpr ⟨?_, ?_⟩
    · rw [hPInfi]; simp only [Units.val_mul]
      exact hmul_ov _ _ (hmul_ov _ _ E₁.cocycle_mem fun a b ↦ hU0_ov (hP0i a b)) E₂.inv_mem i j
    · rw [show (Ψ₂ * Ψ₁⁻¹)⁻¹ = Ψ₁ * Ψ₂⁻¹ by group, Units.val_mul]
      exact isRegularAtInfty_matMul h1 h2i i j

/-- **Uniqueness of positive elementary transformation up to holomorphic bundle isomorphism:**
any two bundles `E₁, E₂` satisfying `IsElemTransPlus E Eᵢ x₀ v` are holomorphically isomorphic. -/
theorem isElemTransPlus_unique_iso {E E₁ E₂ : Rank2BundleP1} {x₀ : ℂ} {v : Fin 2 → ℂ}
    (h₁ : IsElemTransPlus E E₁ x₀ v) (h₂ : IsElemTransPlus E E₂ x₀ v) :
    Nonempty (Rank2BundleIso E₁ E₂) := by
  rcases h₁ with ⟨_, _, h10, h11, hc₁, hΨ₁, hΨ₁i⟩
  rcases h₂ with ⟨_, _, h20, h21, hc₂, hΨ₂, hΨ₂i⟩
  exact unique_iso_of_elm (fun _ hC ↦ elmPlus_conj_isRegularOnU0 x₀ hC)
    h10 h11 h20 h21 hc₁ hc₂ hΨ₁ hΨ₁i hΨ₂ hΨ₂i

/-- **Uniqueness of negative elementary transformation up to holomorphic bundle isomorphism:**
any two bundles `E₁, E₂` satisfying `IsElemTransMinus E Eᵢ x₀ v` are holomorphically isomorphic. -/
theorem isElemTransMinus_unique_iso {E E₁ E₂ : Rank2BundleP1} {x₀ : ℂ} {v : Fin 2 → ℂ}
    (h₁ : IsElemTransMinus E E₁ x₀ v) (h₂ : IsElemTransMinus E E₂ x₀ v) :
    Nonempty (Rank2BundleIso E₁ E₂) := by
  rcases h₁ with ⟨_, _, h10, h11, hc₁, hΨ₁, hΨ₁i⟩
  rcases h₂ with ⟨_, _, h20, h21, hc₂, hΨ₂, hΨ₂i⟩
  exact unique_iso_of_elm (fun _ hC ↦ elmMinus_conj_isRegularOnU0 x₀ hC)
    h10 h11 h20 h21 hc₁ hc₂ hΨ₁ hΨ₁i hΨ₂ hΨ₂i

private theorem elm_det_deg {E E' : Rank2BundleP1} {A : GL (Fin 2) ℂ}
    {D ΨInf : GL (Fin 2) (RatFunc ℂ)} {d : ℤ}
    (hcompat : ΨInf * E.cocycle = E'.cocycle * (D * (liftGLC A)⁻¹))
    (hΨ : ∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (hΨi : ∀ i j, IsRegularAtInfty
      (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (hDdeg : ((D : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree = d) :
    E'.detBundle.IsIso (E.detBundle.tensor (LineBundleP1.O d)) ∧ E'.degree = E.degree + d := by
  have hdet := congrArg (fun u : GL (Fin 2) (RatFunc ℂ) ↦
    ((u : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree) hcompat
  simp only [Units.val_mul, Matrix.det_mul] at hdet
  have hAdet : (((liftGLC A)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      RatFunc.C ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [liftGLC_inv_val, Matrix.det_fin_two, Matrix.det_fin_two]; simp
  have hdeg : E'.degree = E.degree + d := by
    rw [RatFunc.intDegree_mul ΨInf.det_ne_zero E.cocycle.det_ne_zero,
      RatFunc.intDegree_mul E'.cocycle.det_ne_zero
        (mul_ne_zero D.det_ne_zero (liftGLC A)⁻¹.det_ne_zero),
      RatFunc.intDegree_mul D.det_ne_zero (liftGLC A)⁻¹.det_ne_zero,
      det_intDegree_eq_zero_of_isRegularAtInfty hΨ hΨi, hDdeg, hAdet, RatFunc.intDegree_C] at hdet
    rw [Rank2BundleP1.degree_def, Rank2BundleP1.degree_def]; omega
  exact ⟨LineBundleP1.isIso_of_degree_eq (by
    rw [Rank2BundleP1.detBundle_degree, LineBundleP1.degree_tensor, LineBundleP1.degree_O,
      Rank2BundleP1.detBundle_degree]; exact hdeg), hdeg⟩

/-- **Universal Proposition 1.8 (`\label{propelmdeg}`, positive elementary transformation):**
for ANY rank-2 bundle `EPlus` satisfying `IsElemTransPlus E EPlus x₀ v`,
`det(EPlus) ≅ det(E) ⊗ O(+1)` and `deg EPlus = deg E + 1`. -/
theorem prop_1_8_elmPlus_det_deg {E EPlus : Rank2BundleP1} {x₀ : ℂ} {v : Fin 2 → ℂ}
    (h : IsElemTransPlus E EPlus x₀ v) :
    EPlus.detBundle.IsIso (E.detBundle.tensor (LineBundleP1.O 1)) ∧
      EPlus.degree = E.degree + 1 := by
  rcases h with ⟨_, _, _, _, hc, hΨ, hΨi⟩
  exact elm_det_deg hc hΨ hΨi (by
    rw [elmPlusMatrix_val, Matrix.det_fin_two]; simpa using intDegree_X_sub_C x₀)

/-- **Universal Proposition 1.8 (`\label{propelmdeg}`, negative elementary transformation):**
for ANY rank-2 bundle `EMinus` satisfying `IsElemTransMinus E EMinus x₀ v`,
`det(EMinus) ≅ det(E) ⊗ O(-1)` and `deg EMinus = deg E - 1`. -/
theorem prop_1_8_elmMinus_det_deg {E EMinus : Rank2BundleP1} {x₀ : ℂ} {v : Fin 2 → ℂ}
    (h : IsElemTransMinus E EMinus x₀ v) :
    EMinus.detBundle.IsIso (E.detBundle.tensor (LineBundleP1.O (-1))) ∧
      EMinus.degree = E.degree - 1 := by
  rcases h with ⟨_, _, _, _, hc, hΨ, hΨi⟩
  have h1 := elm_det_deg (d := -1) hc hΨ hΨi (by
    rw [elmMinusMatrix_val, Matrix.det_fin_two]
    simp [RatFunc.intDegree_inv, intDegree_X_sub_C])
  exact ⟨h1.1, by omega⟩

private theorem exists_aligned_frames (E : Rank2BundleP1) {x₀ : ℂ} (hx₀ : x₀ ≠ 0)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ A B : GL (Fin 2) ℂ,
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
      ((((liftGLC B)⁻¹ * E.cocycle * liftGLC A : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0).eval (RingHom.id ℂ) x₀ = 0 ∧
      (((((liftGLC B)⁻¹ * E.cocycle * liftGLC A)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0).eval (RingHom.id ℂ) x₀ = 0 := by
  obtain ⟨A, hA0, hA1⟩ := exists_gl2_col0 v hv
  let ev : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun M ↦ Matrix.of fun i j ↦ (M i j).eval (RingHom.id ℂ) x₀
  let G0 := ev E.cocycle; let G0i := ev (E.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ))
  have hreg : ∀ i j, IsRegAt x₀ ((E.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    fun i j ↦ isRegAt_of_isRegularOnOverlap hx₀ (E.cocycle_mem i j)
  have hregi : ∀ i j, IsRegAt x₀
      (((E.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    fun i j ↦ isRegAt_of_isRegularOnOverlap hx₀ (E.inv_mem i j)
  have hG0iG0 : G0i * G0 = 1 := by
    ext i j
    have h1 := congrArg (fun r : RatFunc ℂ ↦ r.eval (RingHom.id ℂ) x₀)
      (congrFun (congrFun (gl_inv_mul E.cocycle) i) j)
    rw [eval_matMul_of_isRegAt hregi hreg i j] at h1
    have hev1 : (1 : RatFunc ℂ).eval (RingHom.id ℂ) x₀ = 1 := by rw [← map_one RatFunc.C, eval_C]
    have hev0 : (0 : RatFunc ℂ).eval (RingHom.id ℂ) x₀ = 0 := by rw [← map_zero RatFunc.C, eval_C]
    rw [h1]; fin_cases i <;> fin_cases j <;> simp [hev1, hev0]
  have hw_ne : G0 *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have := congrArg (Matrix.mulVec G0i) h0
    rw [Matrix.mulVec_mulVec, hG0iG0, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
  obtain ⟨B, hB0, hB1⟩ := exists_gl2_col0 (G0 *ᵥ v) hw_ne
  have hevC : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, ev (C.map RatFunc.C) = C := fun C ↦ by
    ext i j; simp [ev]
  have htriple : ∀ (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)),
      (∀ i j, IsRegAt x₀ (M i j)) →
      ((C₁.map RatFunc.C * M * C₂.map RatFunc.C) 1 0).eval (RingHom.id ℂ) x₀ =
        (C₁ * (ev M * C₂)) 1 0 := fun C₁ C₂ M hM ↦ by
    have hC1 : ∀ i j, IsRegAt x₀ ((C₁.map RatFunc.C) i j) := fun _ _ ↦ isRegAt_const _ _
    have hC2 : ∀ i j, IsRegAt x₀ ((C₂.map RatFunc.C) i j) := fun _ _ ↦ isRegAt_const _ _
    have hmid : ev (C₁.map RatFunc.C * M) = C₁ * ev M := by
      ext i j; have h0 := eval_matMul_of_isRegAt hC1 hM i j
      change ev (C₁.map RatFunc.C * M) i j = (ev (C₁.map RatFunc.C) * ev M) i j at h0
      rw [h0, hevC]
    have h1 := eval_matMul_of_isRegAt (isRegAt_matMul hC1 hM) hC2 1 0
    change _ = (ev (C₁.map RatFunc.C * M) * ev (C₂.map RatFunc.C)) 1 0 at h1
    rw [h1, hmid, hevC, Matrix.mul_assoc]
  refine ⟨A, B, hA0, hA1, ?_, ?_⟩
  · rw [show ((((liftGLC B)⁻¹ * E.cocycle * liftGLC A : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0).eval (RingHom.id ℂ) x₀ =
      (((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (G0 * (A : Matrix (Fin 2) (Fin 2) ℂ)))
        1 0 by simpa only [Units.val_mul, liftGLC_inv_val, liftGLC_val] using htriple _ _ _ hreg]
    refine gl2_inv_mul_col0_zero ?_ ?_ <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA0, hA1, hB0, hB1]
  · rw [show (((liftGLC B)⁻¹ * E.cocycle * liftGLC A)⁻¹ : GL (Fin 2) (RatFunc ℂ)) =
        (liftGLC A)⁻¹ * E.cocycle⁻¹ * liftGLC B by group,
      show ((((liftGLC A)⁻¹ * E.cocycle⁻¹ * liftGLC B : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0).eval (RingHom.id ℂ) x₀ =
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (G0i * (B : Matrix (Fin 2) (Fin 2) ℂ)))
        1 0 by simpa only [Units.val_mul, liftGLC_inv_val, liftGLC_val] using htriple _ _ _ hregi]
    have hv_eq : G0i *ᵥ (G0 *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hG0iG0, Matrix.one_mulVec]
    refine gl2_inv_mul_col0_zero ?_ ?_
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB0, hB1, hA0]
        using congrFun hv_eq 0
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB0, hB1, hA1]
        using congrFun hv_eq 1

private theorem isRegularOnOverlap_conj_gl {E : Rank2BundleP1} (A B : GL (Fin 2) ℂ) :
    (∀ i j, IsRegularOnOverlap ((((liftGLC B)⁻¹ * E.cocycle * liftGLC A :
      GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
    (∀ i j, IsRegularOnOverlap (((((liftGLC B)⁻¹ * E.cocycle * liftGLC A)⁻¹ :
      GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) := by
  refine ⟨isRegularOnOverlap_of_mul_const_right
      (isRegularOnOverlap_of_mul_const_left E.cocycle_mem), ?_⟩
  rw [show ((liftGLC B)⁻¹ * E.cocycle * liftGLC A)⁻¹ =
    (liftGLC A)⁻¹ * E.cocycle⁻¹ * liftGLC B by group]
  exact isRegularOnOverlap_of_mul_const_right (isRegularOnOverlap_of_mul_const_left E.inv_mem)

/-- **Proposition 1.8 (`\label{propelmdeg}`, lines 476–486, positive elementary transformation):**
for any rank-2 bundle `E` on `ℙ¹_ℂ`, point `x₀ ∈ ℂ`, and parabolic line `l = ℂ · v ⊆ E_{x₀}`
(`v ≠ 0`), there exists a genuine positive elementary transformation `(Ψ⁺₀, Ψ⁺_∞) : E ⇢ E⁺` with
`Ψ⁺₀ = elmPlusMatrix x₀ * (liftGLC A)⁻¹` (`A` sending `e₀ ↦ v`), `Ψ⁺_∞` regular and invertible at
`∞` and on `U_∞ \ {x₀}`, `det(E⁺) ≅ det(E) ⊗ O(+1)`, and `deg E⁺ = deg E + 1`. -/
theorem prop_1_8_elmPlus (E : Rank2BundleP1) (x₀ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ (EPlus : Rank2BundleP1) (A : GL (Fin 2) ℂ) (ΨInf : GL (Fin 2) (RatFunc ℂ)),
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
      ΨInf * E.cocycle = EPlus.cocycle * (elmPlusMatrix x₀ * (liftGLC A)⁻¹) ∧
      (∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) ∧
        IsRegularAtInfty
          (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      (∀ z : ℂ, z ≠ 0 → z ≠ x₀ → ∀ i j,
        IsRegAt z ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) ∧
        IsRegAt z
          (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      EPlus.detBundle.IsIso (E.detBundle.tensor (LineBundleP1.O 1)) ∧
      EPlus.degree = E.degree + 1 := by
  have hDreg : ∀ z : ℂ, z ≠ x₀ → ∀ i j,
      IsRegAt z ((elmPlusMatrix x₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun z _ i j ↦ by
    rw [elmPlusMatrix_val]; fin_cases i <;> fin_cases j <;>
      simp [isRegAt_sub, isRegAt_X, isRegAt_const, isRegAt_one, isRegAt_zero]
  have hDireg : ∀ z : ℂ, z ≠ x₀ → ∀ i j, IsRegAt z
      ((((elmPlusMatrix x₀)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun z hzx i j ↦ by
    rw [elmPlusMatrix_inv_val]; fin_cases i <;> fin_cases j <;>
      simp [isRegAt_inv_X_sub hzx, isRegAt_one, isRegAt_zero]
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    obtain ⟨A, hA0, hA1⟩ := exists_gl2_col0 v hv
    let gPlus : GL (Fin 2) (RatFunc ℂ) := E.cocycle * liftGLC A * (elmPlusMatrix 0)⁻¹
    have hg_mem : ∀ i j, IsRegularOnOverlap ((gPlus : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      have hEA := isRegularOnOverlap_of_mul_const_right (A := (A : Matrix (Fin 2) (Fin 2) ℂ))
        E.cocycle_mem
      intro i j; dsimp only [gPlus]
      rw [Units.val_mul, Units.val_mul, liftGLC_val, elmPlusMatrix_inv_val]
      fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          isRegularOnOverlap_mul (hEA i 0) isRegularOnOverlap_X_inv
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hEA i 1
    have hgi_mem : ∀ i j, IsRegularOnOverlap
        (((gPlus⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      have hAEi := isRegularOnOverlap_of_mul_const_left
        (A := ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) E.inv_mem
      intro i j
      rw [show gPlus⁻¹ = elmPlusMatrix 0 * ((liftGLC A)⁻¹ * E.cocycle⁻¹) by
        dsimp only [gPlus]; group, Units.val_mul, Units.val_mul, elmPlusMatrix_val, liftGLC_inv_val]
      fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          isRegularOnOverlap_mul isRegularOnOverlap_X (hAEi 0 j)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hAEi 1 j
    let EPlus : Rank2BundleP1 := ⟨gPlus, hg_mem, hgi_mem⟩
    have hc : (1 : GL (Fin 2) (RatFunc ℂ)) * E.cocycle =
        EPlus.cocycle * (elmPlusMatrix 0 * (liftGLC A)⁻¹) := by dsimp only [EPlus, gPlus]; group
    have hdd := prop_1_8_elmPlus_det_deg
      ⟨A, 1, hA0, hA1, hc, isRegularAtInfty_one_gl, by simpa using isRegularAtInfty_one_gl⟩
    exact ⟨EPlus, A, 1, hA0, hA1, hc, fun i j ↦ ⟨isRegularAtInfty_one_gl i j,
      by simpa using isRegularAtInfty_one_gl i j⟩, isRegAt_psiInf_of_elm hc hDreg hDireg,
      hdd.1, hdd.2⟩
  · obtain ⟨A, B, hA0, hA1, hM10, hMi10⟩ := exists_aligned_frames E hx₀ v hv
    let M : GL (Fin 2) (RatFunc ℂ) := (liftGLC B)⁻¹ * E.cocycle * liftGLC A
    let gPlus : GL (Fin 2) (RatFunc ℂ) := diagRatioPlus x₀ * M * (elmPlusMatrix x₀)⁻¹
    obtain ⟨hM_ov, hMi_ov⟩ := isRegularOnOverlap_conj_gl (E := E) A B
    have hxa := ratFunc_X_sub_C_ne_zero x₀
    have hg_mem : ∀ i j, IsRegularOnOverlap ((gPlus : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      intro i j; dsimp only [gPlus]
      rw [Units.val_mul, Units.val_mul, diagRatioPlus_val, elmPlusMatrix_inv_val]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
          zero_add, mul_one, one_mul]
      · rw [show ∀ r : RatFunc ℂ, (RatFunc.X - RatFunc.C x₀) / RatFunc.X * r *
            (RatFunc.X - RatFunc.C x₀)⁻¹ = (RatFunc.X : RatFunc ℂ)⁻¹ * r by
            intro r; field_simp [x_ne_zero, hxa]]
        exact isRegularOnOverlap_mul isRegularOnOverlap_X_inv (hM_ov 0 0)
      · exact isRegularOnOverlap_mul (isRegularOnOverlap_X_sub_div_X x₀) (hM_ov 0 1)
      · rw [← div_eq_mul_inv]
        exact isRegularOnOverlap_div_X_sub_of_eval_eq_zero hx₀ (hM_ov 1 0) hM10
      · exact hM_ov 1 1
    have hgi_mem : ∀ i j, IsRegularOnOverlap
        (((gPlus⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      intro i j
      rw [show gPlus⁻¹ = elmPlusMatrix x₀ * M⁻¹ * (diagRatioPlus x₀)⁻¹ by dsimp only [gPlus]; group,
        Units.val_mul, Units.val_mul, elmPlusMatrix_val, diagRatioPlus_inv_val]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
          zero_add, mul_one, one_mul]
      · rw [show ∀ r : RatFunc ℂ, (RatFunc.X - RatFunc.C x₀) * r *
            (RatFunc.X / (RatFunc.X - RatFunc.C x₀)) = RatFunc.X * r by
            intro r; field_simp [x_ne_zero, hxa]]
        exact isRegularOnOverlap_mul isRegularOnOverlap_X (hMi_ov 0 0)
      · exact isRegularOnOverlap_mul (isRegularOnOverlap_sub isRegularOnOverlap_X
          (isRegularOnOverlap_const _)) (hMi_ov 0 1)
      · rw [show ∀ r : RatFunc ℂ, r * (RatFunc.X / (RatFunc.X - RatFunc.C x₀)) =
            RatFunc.X * (r / (RatFunc.X - RatFunc.C x₀)) by intro r; ring]
        exact isRegularOnOverlap_mul isRegularOnOverlap_X
          (isRegularOnOverlap_div_X_sub_of_eval_eq_zero hx₀ (hMi_ov 1 0) hMi10)
      · exact hMi_ov 1 1
    let EPlus : Rank2BundleP1 := ⟨gPlus, hg_mem, hgi_mem⟩
    let ΨInf : GL (Fin 2) (RatFunc ℂ) := diagRatioPlus x₀ * (liftGLC B)⁻¹
    have hc : ΨInf * E.cocycle = EPlus.cocycle * (elmPlusMatrix x₀ * (liftGLC A)⁻¹) := by
      dsimp only [EPlus, gPlus, M, ΨInf]; group
    have hInf : ∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      refine isRegularAtInfty_matMul (fun i j ↦ ?_) (fun _ _ ↦ isRegularAtInfty_const _)
      rw [diagRatioPlus_val]; fin_cases i <;> fin_cases j <;>
        simp [isRegularAtInfty_X_sub_div_X, isRegularAtInfty_one, isRegularAtInfty_zero]
    have hInfi : ∀ i j, IsRegularAtInfty
        (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      rw [show ΨInf⁻¹ = liftGLC B * (diagRatioPlus x₀)⁻¹ by dsimp only [ΨInf]; group]
      refine isRegularAtInfty_matMul (fun _ _ ↦ isRegularAtInfty_const _) (fun i j ↦ ?_)
      rw [diagRatioPlus_inv_val]; fin_cases i <;> fin_cases j <;>
        simp [isRegularAtInfty_X_div_X_sub, isRegularAtInfty_one, isRegularAtInfty_zero]
    have hdd := prop_1_8_elmPlus_det_deg ⟨A, ΨInf, hA0, hA1, hc, hInf, hInfi⟩
    exact ⟨EPlus, A, ΨInf, hA0, hA1, hc, fun i j ↦ ⟨hInf i j, hInfi i j⟩,
      isRegAt_psiInf_of_elm hc hDreg hDireg, hdd.1, hdd.2⟩

/-- **Proposition 1.8 (`\label{propelmdeg}`, lines 476–486, negative elementary transformation):**
for any rank-2 bundle `E` on `ℙ¹_ℂ`, point `x₀ ∈ ℂ`, and parabolic line `l = ℂ · v ⊆ E_{x₀}`
(`v ≠ 0`), there exists a genuine negative elementary transformation `(Ψ⁻₀, Ψ⁻_∞) : E ⇢ E⁻` with
`Ψ⁻₀ = elmMinusMatrix x₀ * (liftGLC A)⁻¹` (`A` sending `e₀ ↦ v`), `Ψ⁻_∞` regular and invertible at
`∞` and on `U_∞ \ {x₀}`, `det(E⁻) ≅ det(E) ⊗ O(-1)`, and `deg E⁻ = deg E - 1`. -/
theorem prop_1_8_elmMinus (E : Rank2BundleP1) (x₀ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ (EMinus : Rank2BundleP1) (A : GL (Fin 2) ℂ) (ΨInf : GL (Fin 2) (RatFunc ℂ)),
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = v 1 ∧
      ΨInf * E.cocycle = EMinus.cocycle * (elmMinusMatrix x₀ * (liftGLC A)⁻¹) ∧
      (∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) ∧
        IsRegularAtInfty
          (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      (∀ z : ℂ, z ≠ 0 → z ≠ x₀ → ∀ i j,
        IsRegAt z ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) ∧
        IsRegAt z
          (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      EMinus.detBundle.IsIso (E.detBundle.tensor (LineBundleP1.O (-1))) ∧
      EMinus.degree = E.degree - 1 := by
  have hDreg : ∀ z : ℂ, z ≠ x₀ → ∀ i j,
      IsRegAt z ((elmMinusMatrix x₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun z hzx i j ↦ by
    rw [elmMinusMatrix_val]; fin_cases i <;> fin_cases j <;>
      simp [isRegAt_inv_X_sub hzx, isRegAt_one, isRegAt_zero]
  have hDireg : ∀ z : ℂ, z ≠ x₀ → ∀ i j, IsRegAt z
      ((((elmMinusMatrix x₀)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun z _ i j ↦ by
    rw [elmMinusMatrix_inv_val]; fin_cases i <;> fin_cases j <;>
      simp [isRegAt_sub, isRegAt_X, isRegAt_const, isRegAt_one, isRegAt_zero]
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    obtain ⟨A, hA0, hA1⟩ := exists_gl2_col0 v hv
    let gMinus : GL (Fin 2) (RatFunc ℂ) := E.cocycle * liftGLC A * (elmMinusMatrix 0)⁻¹
    have hg_mem : ∀ i j,
        IsRegularOnOverlap ((gMinus : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      have hEA := isRegularOnOverlap_of_mul_const_right (A := (A : Matrix (Fin 2) (Fin 2) ℂ))
        E.cocycle_mem
      intro i j; dsimp only [gMinus]
      rw [Units.val_mul, Units.val_mul, liftGLC_val, elmMinusMatrix_inv_val]
      fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hEA i 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          isRegularOnOverlap_mul (hEA i 1) isRegularOnOverlap_X
    have hgi_mem : ∀ i j, IsRegularOnOverlap
        (((gMinus⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      have hAEi := isRegularOnOverlap_of_mul_const_left
        (A := ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) E.inv_mem
      intro i j
      rw [show gMinus⁻¹ = elmMinusMatrix 0 * ((liftGLC A)⁻¹ * E.cocycle⁻¹) by
        dsimp only [gMinus]; group, Units.val_mul, Units.val_mul, elmMinusMatrix_val,
        liftGLC_inv_val]
      fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hAEi 0 j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          isRegularOnOverlap_mul isRegularOnOverlap_X_inv (hAEi 1 j)
    let EMinus : Rank2BundleP1 := ⟨gMinus, hg_mem, hgi_mem⟩
    have hc : (1 : GL (Fin 2) (RatFunc ℂ)) * E.cocycle =
        EMinus.cocycle * (elmMinusMatrix 0 * (liftGLC A)⁻¹) := by dsimp only [EMinus, gMinus]; group
    have hdd := prop_1_8_elmMinus_det_deg
      ⟨A, 1, hA0, hA1, hc, isRegularAtInfty_one_gl, by simpa using isRegularAtInfty_one_gl⟩
    exact ⟨EMinus, A, 1, hA0, hA1, hc, fun i j ↦ ⟨isRegularAtInfty_one_gl i j,
      by simpa using isRegularAtInfty_one_gl i j⟩, isRegAt_psiInf_of_elm hc hDreg hDireg,
      hdd.1, hdd.2⟩
  · obtain ⟨A, B, hA0, hA1, hM10, hMi10⟩ := exists_aligned_frames E hx₀ v hv
    let M : GL (Fin 2) (RatFunc ℂ) := (liftGLC B)⁻¹ * E.cocycle * liftGLC A
    let gMinus : GL (Fin 2) (RatFunc ℂ) := diagRatioMinus x₀ * M * (elmMinusMatrix x₀)⁻¹
    obtain ⟨hM_ov, hMi_ov⟩ := isRegularOnOverlap_conj_gl (E := E) A B
    have hxa := ratFunc_X_sub_C_ne_zero x₀
    have hdm_val : ((diagRatioMinus x₀ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
        !![1, 0; 0, RatFunc.X / (RatFunc.X - RatFunc.C x₀)] := rfl
    have hdm_inv : (((diagRatioMinus x₀)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
        !![1, 0; 0, (RatFunc.X - RatFunc.C x₀) / RatFunc.X] := by
      change !![1⁻¹, 0; 0, (RatFunc.X / (RatFunc.X - RatFunc.C x₀))⁻¹] = _; simp [inv_div]
    have hg_mem : ∀ i j,
        IsRegularOnOverlap ((gMinus : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      intro i j; dsimp only [gMinus]
      rw [Units.val_mul, Units.val_mul, hdm_val, elmMinusMatrix_inv_val]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
          zero_add, mul_one, one_mul]
      · exact hM_ov 0 0
      · exact isRegularOnOverlap_mul (hM_ov 0 1)
          (isRegularOnOverlap_sub isRegularOnOverlap_X (isRegularOnOverlap_const _))
      · rw [show ∀ r : RatFunc ℂ, RatFunc.X / (RatFunc.X - RatFunc.C x₀) * r =
            RatFunc.X * (r / (RatFunc.X - RatFunc.C x₀)) by intro r; ring]
        exact isRegularOnOverlap_mul isRegularOnOverlap_X
          (isRegularOnOverlap_div_X_sub_of_eval_eq_zero hx₀ (hM_ov 1 0) hM10)
      · rw [show ∀ r : RatFunc ℂ, RatFunc.X / (RatFunc.X - RatFunc.C x₀) * r *
            (RatFunc.X - RatFunc.C x₀) = RatFunc.X * r by intro r; field_simp [hxa]]
        exact isRegularOnOverlap_mul isRegularOnOverlap_X (hM_ov 1 1)
    have hgi_mem : ∀ i j, IsRegularOnOverlap
        (((gMinus⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      intro i j
      rw [show gMinus⁻¹ = elmMinusMatrix x₀ * M⁻¹ * (diagRatioMinus x₀)⁻¹ by
        dsimp only [gMinus]; group, Units.val_mul, Units.val_mul, elmMinusMatrix_val, hdm_inv]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
          zero_add, mul_one, one_mul]
      · exact hMi_ov 0 0
      · exact isRegularOnOverlap_mul (hMi_ov 0 1) (isRegularOnOverlap_X_sub_div_X x₀)
      · rw [show ∀ r : RatFunc ℂ, (RatFunc.X - RatFunc.C x₀)⁻¹ * r =
            r / (RatFunc.X - RatFunc.C x₀) by intro r; rw [div_eq_inv_mul]]
        exact isRegularOnOverlap_div_X_sub_of_eval_eq_zero hx₀ (hMi_ov 1 0) hMi10
      · rw [show ∀ r : RatFunc ℂ, (RatFunc.X - RatFunc.C x₀)⁻¹ * r *
            ((RatFunc.X - RatFunc.C x₀) / RatFunc.X) = (RatFunc.X : RatFunc ℂ)⁻¹ * r by
            intro r; field_simp [x_ne_zero, hxa]]
        exact isRegularOnOverlap_mul isRegularOnOverlap_X_inv (hMi_ov 1 1)
    let EMinus : Rank2BundleP1 := ⟨gMinus, hg_mem, hgi_mem⟩
    let ΨInf : GL (Fin 2) (RatFunc ℂ) := diagRatioMinus x₀ * (liftGLC B)⁻¹
    have hc : ΨInf * E.cocycle = EMinus.cocycle * (elmMinusMatrix x₀ * (liftGLC A)⁻¹) := by
      dsimp only [EMinus, gMinus, M, ΨInf]; group
    have hInf : ∀ i j, IsRegularAtInfty ((ΨInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      refine isRegularAtInfty_matMul (fun i j ↦ ?_) (fun _ _ ↦ isRegularAtInfty_const _)
      rw [hdm_val]; fin_cases i <;> fin_cases j <;>
        simp [isRegularAtInfty_X_div_X_sub, isRegularAtInfty_one, isRegularAtInfty_zero]
    have hInfi : ∀ i j, IsRegularAtInfty
        (((ΨInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
      rw [show ΨInf⁻¹ = liftGLC B * (diagRatioMinus x₀)⁻¹ by dsimp only [ΨInf]; group]
      refine isRegularAtInfty_matMul (fun _ _ ↦ isRegularAtInfty_const _) (fun i j ↦ ?_)
      rw [hdm_inv]; fin_cases i <;> fin_cases j <;>
        simp [isRegularAtInfty_X_sub_div_X, isRegularAtInfty_one, isRegularAtInfty_zero]
    have hdd := prop_1_8_elmMinus_det_deg ⟨A, ΨInf, hA0, hA1, hc, hInf, hInfi⟩
    exact ⟨EMinus, A, ΨInf, hA0, hA1, hc, fun i j ↦ ⟨hInf i j, hInfi i j⟩,
      isRegAt_psiInf_of_elm hc hDreg hDireg, hdd.1, hdd.2⟩

end MeromorphicGaugeAndElm

end Papers.arxiv_2511_04561
