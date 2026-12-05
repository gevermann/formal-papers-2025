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

public import PaperLib.FieldTheory.RatFunc.BirkhoffGrothendieck
public import Papers.arxiv_2511_04561.ResidueCalculus
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
public import TauCeti.Analysis.Contour.Residue.PrincipalPart

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.LinearCombination

/-!
# Linear Meromorphic Connections on `ℙ¹_ℂ` (`Section 1.1`)

Formalization of Section 1.1 (`\label{intro1}`, lines 360–401) of Mattia Morbello's paper
`arXiv:2511.04561` in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Rank-2 bundles on `ℙ¹_ℂ` & Birkhoff–Grothendieck**: `LineBundleP1`, `Rank2BundleP1`,
  `trivialBundle`, `splitBundle`, `Rank2BundleIso`, `Rank2BundleP1.exists_splitBundle_iso`.
- **Linear meromorphic connections (`Section 1.1`)**: `Rank2MeromorphicConnection`,
  `covariantDeriv`, Leibniz rule, Remark 1.1 (`covariantDeriv_cocycle_compat`),
  Proposition 1.1 (`trivialBundleConnectionEquiv`), singularities (`IsSingularity`,
  `IsLogarithmicPole`, `IsRegularSingularity`, `IsIrregularSingularity`), and principal part
  (`connLaurentCoeffAt`, `connPrincipalPartAt`, `conn_sub_connPrincipalPartAt_order_nonneg`).

See `HorizontalSections.lean` for Section 1.2 (Theorem 1.2, Facts 1–2, Stokes sectors) and
`ConnectionGauge.lean` for Section 1.3 (gauge equivalence, elementary transformations, Fuchs'
relation, and Proposition 1.13).
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### 1. Rank-2 Bundles on `ℙ¹_ℂ` and Birkhoff–Grothendieck Splitting -/

section BundlesP1

private theorem x_ne_zero : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero (K := ℂ)

private theorem intDegree_X_zpow (k : ℤ) : ((RatFunc.X : RatFunc ℂ) ^ k).intDegree = k := by
  classical
  have h := RatFunc.inftyValuation.X_zpow ℂ k
  rw [RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero ℂ (zpow_ne_zero k x_ne_zero)] at h
  exact WithZero.exp_injective h

private theorem gl_mul_inv (G : GL (Fin 2) (RatFunc ℂ)) :
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) = 1 :=
  congrArg Units.val (mul_inv_cancel G)

private theorem gl_inv_mul (G : GL (Fin 2) (RatFunc ℂ)) :
    ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * G = 1 :=
  congrArg Units.val (inv_mul_cancel G)

private theorem gl_det_ne_zero (G : GL (Fin 2) (RatFunc ℂ)) :
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det ≠ 0 := fun h0 ↦ by
  have hm := congrArg Matrix.det (gl_mul_inv G)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm; exact zero_ne_one hm

private theorem gl_det_inv (G : GL (Fin 2) (RatFunc ℂ)) :
    (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) =
      ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)⁻¹ := by
  have hm := congrArg Matrix.det (gl_mul_inv G)
  rw [Matrix.det_mul, Matrix.det_one] at hm; exact eq_inv_of_mul_eq_one_right hm

private theorem intDegree_add_le_of_le {r s : RatFunc ℂ} {n : ℤ}
    (hr : r.intDegree ≤ n) (hs : s.intDegree ≤ n) (hn : 0 ≤ n) : (r + s).intDegree ≤ n := by
  rcases eq_or_ne r 0 with rfl | _; · simpa using hs
  rcases eq_or_ne s 0 with rfl | _; · simpa using hr
  rcases eq_or_ne (r + s) 0 with h0 | h0; · simp [h0, hn]
  exact (RatFunc.intDegree_add_le h0).trans (max_le hr hs)

/-- Rational functions regular on `U₀ = ℂ` (polynomials `ℂ[X]`). -/
def IsRegularOnU0 (r : RatFunc ℂ) : Prop := ∃ p : ℂ[X], r = algebraMap ℂ[X] (RatFunc ℂ) p

/-- Rational functions regular on `U₀ ∩ U_∞ = ℂˣ` (Laurent polynomials `ℂ[X, X⁻¹]`). -/
def IsRegularOnOverlap (r : RatFunc ℂ) : Prop :=
  ∃ (p : ℂ[X]) (k : ℕ), r = algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ k

/-- Rational functions regular on `U_∞ = ℙ¹ \ {0}` (polynomials in `X⁻¹`). -/
def IsRegularOnUInf (r : RatFunc ℂ) : Prop := IsRegularOnOverlap r ∧ r.intDegree ≤ 0

theorem isRegularOnU0_def (r : RatFunc ℂ) :
    IsRegularOnU0 r ↔ ∃ p : ℂ[X], r = algebraMap ℂ[X] (RatFunc ℂ) p := by rfl

theorem isRegularOnOverlap_def (r : RatFunc ℂ) :
    IsRegularOnOverlap r ↔
      ∃ (p : ℂ[X]) (k : ℕ), r = algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ k := by rfl

theorem isRegularOnUInf_def (r : RatFunc ℂ) :
    IsRegularOnUInf r ↔ IsRegularOnOverlap r ∧ r.intDegree ≤ 0 := by rfl

private theorem isRegularOnOverlap_zero : IsRegularOnOverlap 0 := ⟨0, 0, by simp⟩
private theorem isRegularOnOverlap_one : IsRegularOnOverlap 1 := ⟨1, 0, by simp⟩
private theorem isRegularOnOverlap_of_u0 {r : RatFunc ℂ} (h : IsRegularOnU0 r) :
    IsRegularOnOverlap r := let ⟨p, hp⟩ := h; ⟨p, 0, by simp [hp]⟩

private theorem isRegularOnOverlap_X_zpow (k : ℤ) :
    IsRegularOnOverlap ((RatFunc.X : RatFunc ℂ) ^ k) := by
  rcases k with n | n
  · exact ⟨Polynomial.X ^ n, 0, by simp⟩
  · exact ⟨1, n + 1, by simp [zpow_negSucc, one_div]⟩

private theorem isRegularOnOverlap_add {r s : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (hs : IsRegularOnOverlap s) : IsRegularOnOverlap (r + s) := by
  rcases hr with ⟨p, k, rfl⟩; rcases hs with ⟨q, m, rfl⟩
  refine ⟨p * Polynomial.X ^ m + q * Polynomial.X ^ k, k + m, ?_⟩
  have h1 : (RatFunc.X : RatFunc ℂ) ^ k ≠ 0 := pow_ne_zero k x_ne_zero
  have h2 : (RatFunc.X : RatFunc ℂ) ^ m ≠ 0 := pow_ne_zero m x_ne_zero
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, pow_add]; field_simp

private theorem isRegularOnOverlap_sub {r s : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (hs : IsRegularOnOverlap s) : IsRegularOnOverlap (r - s) := by
  rcases hs with ⟨q, m, rfl⟩; rw [sub_eq_add_neg]
  exact isRegularOnOverlap_add hr ⟨-q, m, by simp [neg_div]⟩

private theorem isRegularOnOverlap_mul {r s : RatFunc ℂ}
    (hr : IsRegularOnOverlap r) (hs : IsRegularOnOverlap s) : IsRegularOnOverlap (r * s) := by
  rcases hr with ⟨p, k, rfl⟩; rcases hs with ⟨q, m, rfl⟩
  exact ⟨p * q, k + m, by simp only [map_mul, pow_add]; ring⟩

private theorem isRegularOnUInf_add {r s : RatFunc ℂ}
    (hr : IsRegularOnUInf r) (hs : IsRegularOnUInf s) : IsRegularOnUInf (r + s) :=
  ⟨isRegularOnOverlap_add hr.1 hs.1, intDegree_add_le_of_le hr.2 hs.2 le_rfl⟩

private theorem isRegularOnUInf_mul {r s : RatFunc ℂ}
    (hr : IsRegularOnUInf r) (hs : IsRegularOnUInf s) : IsRegularOnUInf (r * s) := by
  refine ⟨isRegularOnOverlap_mul hr.1 hs.1, ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  rw [RatFunc.intDegree_mul hr0 hs0]; linarith [hr.2, hs.2]

private theorem mul_isRegularOnOverlap {A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hA : ∀ i j, IsRegularOnOverlap (A i j)) (hB : ∀ i j, IsRegularOnOverlap (B i j)) :
    ∀ i j, IsRegularOnOverlap ((A * B) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact isRegularOnOverlap_add (isRegularOnOverlap_mul (hA i 0) (hB 0 j))
    (isRegularOnOverlap_mul (hA i 1) (hB 1 j))

private theorem mul_isRegularOnU0 {A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hA : ∀ i j, IsRegularOnU0 (A i j)) (hB : ∀ i j, IsRegularOnU0 (B i j)) :
    ∀ i j, IsRegularOnU0 ((A * B) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hA i 0 with ⟨a₀, ha₀⟩; rcases hB 0 j with ⟨b₀, hb₀⟩
  rcases hA i 1 with ⟨a₁, ha₁⟩; rcases hB 1 j with ⟨b₁, hb₁⟩
  exact ⟨a₀ * b₀ + a₁ * b₁, by rw [ha₀, hb₀, ha₁, hb₁]; simp⟩

private theorem mul_isRegularOnUInf {A B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hA : ∀ i j, IsRegularOnUInf (A i j)) (hB : ∀ i j, IsRegularOnUInf (B i j)) :
    ∀ i j, IsRegularOnUInf ((A * B) i j) := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact isRegularOnUInf_add (isRegularOnUInf_mul (hA i 0) (hB 0 j))
    (isRegularOnUInf_mul (hA i 1) (hB 1 j))

private theorem poly_mul_eq_X_pow {p q : ℂ[X]} :
    ∀ {n : ℕ}, p * q = Polynomial.X ^ n →
      ∃ (c : ℂ) (j : ℕ), c ≠ 0 ∧ p = Polynomial.C c * Polynomial.X ^ j := by
  intro n; induction n generalizing p q with
  | zero =>
    intro h; rw [pow_zero] at h
    have hp0 : p ≠ 0 := fun hp ↦ by simp [hp] at h
    have hd : p.natDegree + q.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hp0 (fun hq ↦ by simp [hq] at h), h, Polynomial.natDegree_one]
    have hdp : p.natDegree = 0 := by omega
    refine ⟨p.coeff 0, 0, fun hc ↦ hp0 ?_, by simp [← Polynomial.eq_C_of_natDegree_eq_zero hdp]⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdp, hc, map_zero]
  | succ n ih =>
    intro h
    rcases Polynomial.prime_X.dvd_or_dvd ⟨Polynomial.X ^ n, by rw [h, pow_succ']⟩ with
      ⟨p', rfl⟩ | ⟨q', rfl⟩
    · obtain ⟨c, j, hc, rfl⟩ := ih (mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
        (by rw [← mul_assoc, h, pow_succ']))
      exact ⟨c, j + 1, hc, by rw [pow_succ']; ring⟩
    · have hq : Polynomial.X * (p * q') = Polynomial.X * Polynomial.X ^ n := by
        rw [← pow_succ', ← h]; ring
      exact ih (mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ)) hq)

/-- Every invertible Laurent polynomial in `ℂ[X, X⁻¹]ˣ` equals `c X^{intDegree r}` (`c ≠ 0`). -/
theorem unit_isRegularOnOverlap_eq_C_mul_X_zpow {r : RatFunc ℂ} (hr0 : r ≠ 0)
    (hr : IsRegularOnOverlap r) (hinv : IsRegularOnOverlap r⁻¹) :
    ∃ c : ℂ, c ≠ 0 ∧ r = RatFunc.C c * RatFunc.X ^ r.intDegree := by
  rcases hr with ⟨p, k, rfl⟩; rcases hinv with ⟨q, m, hq⟩
  have h1 : (algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ k) *
      (algebraMap ℂ[X] (RatFunc ℂ) q / RatFunc.X ^ m) = 1 := by rw [← hq, mul_inv_cancel₀ hr0]
  have hpoly : p * q = Polynomial.X ^ (k + m) := by
    apply RatFunc.algebraMap_injective (K := ℂ)
    have hxk : (RatFunc.X : RatFunc ℂ) ^ k ≠ 0 := pow_ne_zero k x_ne_zero
    have hxm : (RatFunc.X : RatFunc ℂ) ^ m ≠ 0 := pow_ne_zero m x_ne_zero
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]; field_simp at h1; simpa [pow_add] using h1
  obtain ⟨c, j, hc, rfl⟩ := poly_mul_eq_X_pow hpoly
  have hreq : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c * Polynomial.X ^ j) / RatFunc.X ^ k =
      RatFunc.C c * RatFunc.X ^ ((j : ℤ) - k) := by
    simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [zpow_sub₀ x_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  refine ⟨c, hc, ?_⟩
  rw [hreq, RatFunc.intDegree_mul (ratFunc_C_ne_zero hc) (zpow_ne_zero _ x_ne_zero),
    RatFunc.intDegree_C, zero_add, intDegree_X_zpow]

/-- A line bundle on `ℙ¹_ℂ` represented by a transition cocycle `f_{0,∞} ∈ ℂ[X, X⁻¹]ˣ`. -/
@[ext] structure LineBundleP1 where
  /-- Transition function `f_{0,∞} ∈ ℂ[X, X⁻¹]ˣ` on `U₀ ∩ U_∞`. -/
  cocycle : (RatFunc ℂ)ˣ
  cocycle_mem : IsRegularOnOverlap (cocycle : RatFunc ℂ)
  inv_mem : IsRegularOnOverlap ((cocycle⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ)

/-- The canonical line bundle `O(n)` on `ℙ¹_ℂ` with cocycle `X⁻ⁿ` (degree `n`). -/
noncomputable def LineBundleP1.O (n : ℤ) : LineBundleP1 where
  cocycle := Units.mk0 ((RatFunc.X : RatFunc ℂ) ^ (-n)) (zpow_ne_zero _ x_ne_zero)
  cocycle_mem := isRegularOnOverlap_X_zpow (-n)
  inv_mem := by
    change IsRegularOnOverlap (((RatFunc.X : RatFunc ℂ) ^ (-n))⁻¹)
    rw [← _root_.zpow_neg, neg_neg]; exact isRegularOnOverlap_X_zpow n

/-- Tensor product `L₁ ⊗ L₂` of line bundles on `ℙ¹_ℂ`. -/
noncomputable def LineBundleP1.tensor (L₁ L₂ : LineBundleP1) : LineBundleP1 where
  cocycle := L₁.cocycle * L₂.cocycle
  cocycle_mem := isRegularOnOverlap_mul L₁.cocycle_mem L₂.cocycle_mem
  inv_mem := by
    rw [show (((L₁.cocycle * L₂.cocycle)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      ((L₂.cocycle⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) * ((L₁.cocycle⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) by
        simp [_root_.mul_inv_rev]]
    exact isRegularOnOverlap_mul L₂.inv_mem L₁.inv_mem

/-- Degree `deg L = -intDegree(f_{0,∞})` of a line bundle `L` on `ℙ¹_ℂ`. -/
noncomputable def LineBundleP1.degree (L : LineBundleP1) : ℤ := -(L.cocycle : RatFunc ℂ).intDegree

@[simp] theorem LineBundleP1.degree_O (n : ℤ) : (LineBundleP1.O n).degree = n := by
  change -((RatFunc.X : RatFunc ℂ) ^ (-n)).intDegree = n; rw [intDegree_X_zpow]; omega

@[simp] theorem LineBundleP1.degree_tensor (L₁ L₂ : LineBundleP1) :
    (L₁.tensor L₂).degree = L₁.degree + L₂.degree := by
  simp only [LineBundleP1.degree, LineBundleP1.tensor, Units.val_mul]
  rw [RatFunc.intDegree_mul L₁.cocycle.ne_zero L₂.cocycle.ne_zero]; omega

/-- Holomorphic isomorphism of line bundles on `ℙ¹_ℂ`. -/
def LineBundleP1.IsIso (L₁ L₂ : LineBundleP1) : Prop :=
  ∃ (u₀ uInf : (RatFunc ℂ)ˣ),
    IsRegularOnU0 (u₀ : RatFunc ℂ) ∧ IsRegularOnU0 ((u₀⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∧
    IsRegularOnUInf (uInf : RatFunc ℂ) ∧ IsRegularOnUInf ((uInf⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∧
    uInf * L₁.cocycle = L₂.cocycle * u₀

/-- Every line bundle `L` on `ℙ¹_ℂ` is isomorphic to `O(deg L)`. -/
theorem LineBundleP1.isIso_O_degree (L : LineBundleP1) : L.IsIso (LineBundleP1.O L.degree) := by
  obtain ⟨c, hc, hce⟩ := unit_isRegularOnOverlap_eq_C_mul_X_zpow L.cocycle.ne_zero L.cocycle_mem
    (by simpa [Units.val_inv_eq_inv_val] using L.inv_mem)
  refine ⟨Units.mk0 (RatFunc.C c) (ratFunc_C_ne_zero hc), 1, ⟨Polynomial.C c, by simp⟩,
    ⟨Polynomial.C c⁻¹, by change (RatFunc.C c)⁻¹ = _; rw [← map_inv₀, RatFunc.algebraMap_C]⟩,
    ⟨isRegularOnOverlap_one, by simp⟩, ⟨isRegularOnOverlap_one, by simp⟩, Units.ext ?_⟩
  change 1 * (L.cocycle : RatFunc ℂ) = (RatFunc.X : RatFunc ℂ) ^ (-L.degree) * RatFunc.C c
  rw [one_mul, LineBundleP1.degree, neg_neg, mul_comm]; exact hce

/-- Two line bundles on `ℙ¹_ℂ` of equal degree are holomorphically isomorphic. -/
theorem LineBundleP1.isIso_of_degree_eq {L₁ L₂ : LineBundleP1} (h : L₁.degree = L₂.degree) :
    L₁.IsIso L₂ := by
  obtain ⟨u₀, uInf, hu0, hu0i, huI, huIi, hc1⟩ := L₁.isIso_O_degree
  obtain ⟨v₀, vInf, hv0, hv0i, hvI, hvIi, hc2⟩ := L₂.isIso_O_degree
  rw [h] at hc1
  refine ⟨v₀⁻¹ * u₀, vInf⁻¹ * uInf, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hv0i with ⟨p, hp⟩; rcases hu0 with ⟨q, hq⟩; exact ⟨p * q, by simp [hp, hq]⟩
  · rw [show (((v₀⁻¹ * u₀)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      ((u₀⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) * (v₀ : RatFunc ℂ) by simp [_root_.mul_inv_rev]]
    rcases hu0i with ⟨p, hp⟩; rcases hv0 with ⟨q, hq⟩; exact ⟨p * q, by simp [hp, hq]⟩
  · refine ⟨isRegularOnOverlap_mul hvIi.1 huI.1, ?_⟩
    rw [Units.val_mul, RatFunc.intDegree_mul (Units.ne_zero _) (Units.ne_zero _)]
    linarith [hvIi.2, huI.2]
  · rw [show (((vInf⁻¹ * uInf)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      ((uInf⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) * (vInf : RatFunc ℂ) by simp [_root_.mul_inv_rev]]
    refine ⟨isRegularOnOverlap_mul huIi.1 hvI.1, ?_⟩
    rw [RatFunc.intDegree_mul (Units.ne_zero _) (Units.ne_zero _)]; linarith [huIi.2, hvI.2]
  · have hc2' : (LineBundleP1.O L₂.degree).cocycle = vInf * L₂.cocycle * v₀⁻¹ := by
      rw [hc2]; group
    calc (vInf⁻¹ * uInf) * L₁.cocycle = vInf⁻¹ * (uInf * L₁.cocycle) := by group
      _ = vInf⁻¹ * ((LineBundleP1.O L₂.degree).cocycle * u₀) := by rw [hc1]
      _ = vInf⁻¹ * ((vInf * L₂.cocycle * v₀⁻¹) * u₀) := by rw [hc2']
      _ = L₂.cocycle * (v₀⁻¹ * u₀) := by group

/-- Rank-2 holomorphic vector bundle `E → ℙ¹_ℂ` via cocycle `g_{0,∞} ∈ GL₂(ℂ[X, X⁻¹])`. -/
@[ext] structure Rank2BundleP1 where
  /-- Transition matrix `g_{0,∞} ∈ GL₂(ℂ[X, X⁻¹])` on `U₀ ∩ U_∞`. -/
  cocycle : GL (Fin 2) (RatFunc ℂ)
  cocycle_mem : ∀ i j, IsRegularOnOverlap ((cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)
  inv_mem : ∀ i j, IsRegularOnOverlap
    (((cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)

/-- The trivial rank-2 bundle `O ⊕ O` on `ℙ¹_ℂ`. -/
noncomputable def trivialBundle : Rank2BundleP1 where
  cocycle := 1
  cocycle_mem i j := by
    fin_cases i <;> fin_cases j <;> simp [isRegularOnOverlap_one, isRegularOnOverlap_zero]
  inv_mem i j := by
    fin_cases i <;> fin_cases j <;> simp [isRegularOnOverlap_one, isRegularOnOverlap_zero]

private noncomputable def diagXZPowGL (k₁ k₂ : ℤ) : GL (Fin 2) (RatFunc ℂ) where
  val := !![(RatFunc.X : RatFunc ℂ) ^ k₁, 0; 0, (RatFunc.X : RatFunc ℂ) ^ k₂]
  inv := !![(RatFunc.X : RatFunc ℂ) ^ (-k₁), 0; 0, (RatFunc.X : RatFunc ℂ) ^ (-k₂)]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, _root_.zpow_neg,
        mul_inv_cancel₀ (zpow_ne_zero _ x_ne_zero)]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, _root_.zpow_neg,
        inv_mul_cancel₀ (zpow_ne_zero _ x_ne_zero)]

/-- The split rank-2 bundle `O(k₁) ⊕ O(k₂)` on `ℙ¹_ℂ` with cocycle `diag(X⁻ᵏ¹, X⁻ᵏ²)`. -/
noncomputable def splitBundle (k₁ k₂ : ℤ) : Rank2BundleP1 where
  cocycle := diagXZPowGL (-k₁) (-k₂)
  cocycle_mem i j := by
    fin_cases i <;> fin_cases j
    · exact isRegularOnOverlap_X_zpow (-k₁)
    · exact isRegularOnOverlap_zero
    · exact isRegularOnOverlap_zero
    · exact isRegularOnOverlap_X_zpow (-k₂)
  inv_mem i j := by
    fin_cases i <;> fin_cases j
    · exact isRegularOnOverlap_X_zpow (- -k₁)
    · exact isRegularOnOverlap_zero
    · exact isRegularOnOverlap_zero
    · exact isRegularOnOverlap_X_zpow (- -k₂)

@[simp] theorem splitBundle_zero_zero : splitBundle 0 0 = trivialBundle := by
  apply Rank2BundleP1.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [splitBundle, diagXZPowGL, trivialBundle]

/-- Determinant line bundle `det(E)` of a rank-2 bundle `E` on `ℙ¹_ℂ`. -/
noncomputable def Rank2BundleP1.detBundle (E : Rank2BundleP1) : LineBundleP1 where
  cocycle := Matrix.GeneralLinearGroup.det E.cocycle
  cocycle_mem := by
    change IsRegularOnOverlap (E.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det
    rw [Matrix.det_fin_two]
    exact isRegularOnOverlap_sub (isRegularOnOverlap_mul (E.cocycle_mem 0 0) (E.cocycle_mem 1 1))
      (isRegularOnOverlap_mul (E.cocycle_mem 0 1) (E.cocycle_mem 1 0))
  inv_mem := by
    rw [show ((Matrix.GeneralLinearGroup.det E.cocycle)⁻¹ : (RatFunc ℂ)ˣ) =
        Matrix.GeneralLinearGroup.det E.cocycle⁻¹ from (map_inv _ _).symm]
    change IsRegularOnOverlap ((E.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det
    rw [Matrix.det_fin_two]
    exact isRegularOnOverlap_sub (isRegularOnOverlap_mul (E.inv_mem 0 0) (E.inv_mem 1 1))
      (isRegularOnOverlap_mul (E.inv_mem 0 1) (E.inv_mem 1 0))

/-- Degree `deg E = deg(det E)` of a rank-2 bundle `E` on `ℙ¹_ℂ`. -/
noncomputable def Rank2BundleP1.degree (E : Rank2BundleP1) : ℤ := E.detBundle.degree

theorem Rank2BundleP1.degree_def (E : Rank2BundleP1) :
    E.degree = -((E.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree := by rfl

@[simp] theorem trivialBundle_degree : trivialBundle.degree = 0 := by
  simp [Rank2BundleP1.degree_def, trivialBundle]

@[simp] theorem splitBundle_degree (k₁ k₂ : ℤ) : (splitBundle k₁ k₂).degree = k₁ + k₂ := by
  rw [Rank2BundleP1.degree_def]
  change -(!![(RatFunc.X : RatFunc ℂ) ^ (-k₁), 0; 0, (RatFunc.X : RatFunc ℂ) ^ (-k₂)]).det.intDegree
    = k₁ + k₂
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero, ← zpow_add₀ x_ne_zero, intDegree_X_zpow]; omega

/-- Holomorphic isomorphism of rank-2 bundles on `ℙ¹_ℂ` (`P_∞ · g = g' · P₀`). -/
structure Rank2BundleIso (E E' : Rank2BundleP1) where
  /-- Holomorphic change-of-frame matrix `P₀ ∈ GL₂(ℂ[X])` on `U₀`. -/
  mat0 : GL (Fin 2) (RatFunc ℂ)
  /-- Holomorphic change-of-frame matrix `P_∞ ∈ GL₂(ℂ[X⁻¹])` on `U_∞`. -/
  matInf : GL (Fin 2) (RatFunc ℂ)
  mat0_mem : ∀ i j, IsRegularOnU0 ((mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)
  mat0_inv_mem : ∀ i j, IsRegularOnU0
    (((mat0⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)
  matInf_mem : ∀ i j, IsRegularOnUInf ((matInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)
  matInf_inv_mem : ∀ i j, IsRegularOnUInf
    (((matInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)
  compat : matInf * E.cocycle = E'.cocycle * mat0

/-- Identity isomorphism of a rank-2 bundle on `ℙ¹_ℂ`. -/
noncomputable def Rank2BundleIso.refl (E : Rank2BundleP1) : Rank2BundleIso E E where
  mat0 := 1; matInf := 1
  mat0_mem i j := by by_cases h : i = j <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  mat0_inv_mem i j := by by_cases h : i = j <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  matInf_mem i j := by
    fin_cases i <;> fin_cases j <;>
      exact ⟨by simp [isRegularOnOverlap_one, isRegularOnOverlap_zero], by simp⟩
  matInf_inv_mem i j := by
    fin_cases i <;> fin_cases j <;>
      exact ⟨by simp [isRegularOnOverlap_one, isRegularOnOverlap_zero], by simp⟩
  compat := by simp

/-- Inverse of a rank-2 bundle isomorphism. -/
noncomputable def Rank2BundleIso.symm {E E' : Rank2BundleP1} (Φ : Rank2BundleIso E E') :
    Rank2BundleIso E' E where
  mat0 := Φ.mat0⁻¹; matInf := Φ.matInf⁻¹
  mat0_mem := Φ.mat0_inv_mem; mat0_inv_mem := by simpa using Φ.mat0_mem
  matInf_mem := Φ.matInf_inv_mem; matInf_inv_mem := by simpa using Φ.matInf_mem
  compat := by
    calc Φ.matInf⁻¹ * E'.cocycle = Φ.matInf⁻¹ * (E'.cocycle * Φ.mat0) * Φ.mat0⁻¹ := by group
      _ = Φ.matInf⁻¹ * (Φ.matInf * E.cocycle) * Φ.mat0⁻¹ := by rw [Φ.compat]
      _ = E.cocycle * Φ.mat0⁻¹ := by group

/-- Composition of rank-2 bundle isomorphisms. -/
noncomputable def Rank2BundleIso.trans {E₁ E₂ E₃ : Rank2BundleP1}
    (Φ : Rank2BundleIso E₁ E₂) (Ψ : Rank2BundleIso E₂ E₃) : Rank2BundleIso E₁ E₃ where
  mat0 := Ψ.mat0 * Φ.mat0; matInf := Ψ.matInf * Φ.matInf
  mat0_mem := mul_isRegularOnU0 Ψ.mat0_mem Φ.mat0_mem
  mat0_inv_mem i j := by
    rw [show (((Ψ.mat0 * Φ.mat0)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      (Φ.mat0⁻¹ : GL (Fin 2) (RatFunc ℂ)) * (Ψ.mat0⁻¹ : GL (Fin 2) (RatFunc ℂ)) by
        simp [_root_.mul_inv_rev]]
    exact mul_isRegularOnU0 Φ.mat0_inv_mem Ψ.mat0_inv_mem i j
  matInf_mem := mul_isRegularOnUInf Ψ.matInf_mem Φ.matInf_mem
  matInf_inv_mem i j := by
    rw [show (((Ψ.matInf * Φ.matInf)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      (Φ.matInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) * (Ψ.matInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) by
        simp [_root_.mul_inv_rev]]
    exact mul_isRegularOnUInf Φ.matInf_inv_mem Ψ.matInf_inv_mem i j
  compat := by rw [mul_assoc, Φ.compat, ← mul_assoc, Ψ.compat, mul_assoc]

theorem LineBundleP1.O_cocycle (n : ℤ) :
    ((LineBundleP1.O n).cocycle : RatFunc ℂ) = (RatFunc.X : RatFunc ℂ) ^ (-n) := by rfl

theorem LineBundleP1.tensor_cocycle (L₁ L₂ : LineBundleP1) :
    (L₁.tensor L₂).cocycle = L₁.cocycle * L₂.cocycle := by rfl

theorem LineBundleP1.degree_def (L : LineBundleP1) :
    L.degree = -(L.cocycle : RatFunc ℂ).intDegree := by rfl

theorem splitBundle_cocycle_val (k₁ k₂ : ℤ) :
    ((splitBundle k₁ k₂).cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![(RatFunc.X : RatFunc ℂ) ^ (-k₁), 0; 0, (RatFunc.X : RatFunc ℂ) ^ (-k₂)] := by rfl

theorem splitBundle_cocycle_inv_val (k₁ k₂ : ℤ) :
    (((splitBundle k₁ k₂).cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![(RatFunc.X : RatFunc ℂ) ^ k₁, 0; 0, (RatFunc.X : RatFunc ℂ) ^ k₂] := by
  change !![(RatFunc.X : RatFunc ℂ) ^ (- -k₁), 0; 0, (RatFunc.X : RatFunc ℂ) ^ (- -k₂)] = _
  simp

theorem Rank2BundleP1.detBundle_cocycle (E : Rank2BundleP1) :
    E.detBundle.cocycle = Matrix.GeneralLinearGroup.det E.cocycle := by rfl

theorem Rank2BundleP1.detBundle_degree (E : Rank2BundleP1) :
    E.detBundle.degree = E.degree := by rfl

theorem Rank2BundleIso.refl_mat0 (E : Rank2BundleP1) : (Rank2BundleIso.refl E).mat0 = 1 := by rfl

theorem Rank2BundleIso.refl_matInf (E : Rank2BundleP1) :
    (Rank2BundleIso.refl E).matInf = 1 := by rfl

theorem Rank2BundleIso.symm_mat0 {E E' : Rank2BundleP1} (Φ : Rank2BundleIso E E') :
    Φ.symm.mat0 = Φ.mat0⁻¹ := by rfl

theorem Rank2BundleIso.symm_matInf {E E' : Rank2BundleP1} (Φ : Rank2BundleIso E E') :
    Φ.symm.matInf = Φ.matInf⁻¹ := by rfl

theorem Rank2BundleIso.trans_mat0 {E₁ E₂ E₃ : Rank2BundleP1}
    (Φ : Rank2BundleIso E₁ E₂) (Ψ : Rank2BundleIso E₂ E₃) :
    (Φ.trans Ψ).mat0 = Ψ.mat0 * Φ.mat0 := by rfl

theorem Rank2BundleIso.trans_matInf {E₁ E₂ E₃ : Rank2BundleP1}
    (Φ : Rank2BundleIso E₁ E₂) (Ψ : Rank2BundleIso E₂ E₃) :
    (Φ.trans Ψ).matInf = Ψ.matInf * Φ.matInf := by rfl

private theorem poly_det_intDegree_eq_zero {P : GL (Fin 2) (RatFunc ℂ)}
    (hP : ∀ i j, IsRegularOnU0 ((P : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j))
    (hPi : ∀ i j, IsRegularOnU0
      (((P⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) :
    ((P : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree = 0 := by
  have hd : ∀ M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ),
      (∀ i j, IsRegularOnU0 (M i j)) → IsRegularOnU0 M.det := fun M hM ↦ by
    rw [Matrix.det_fin_two]
    rcases hM 0 0 with ⟨a, ha⟩; rcases hM 1 1 with ⟨d, hd⟩
    rcases hM 0 1 with ⟨b, hb⟩; rcases hM 1 0 with ⟨c, hc⟩
    exact ⟨a * d - b * c, by rw [ha, hb, hc, hd]; simp⟩
  rcases hd _ hP with ⟨p, hp⟩; rcases hd _ hPi with ⟨q, hq⟩
  have h1 := congrArg Matrix.det (gl_mul_inv P)
  rw [Matrix.det_mul, Matrix.det_one, hp, hq, ← map_mul] at h1
  have hpq : p * q = 1 := RatFunc.algebraMap_injective (K := ℂ) (by simpa using h1)
  have hdeg : p.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul (fun h ↦ by simp [h] at hpq) (fun h ↦ by simp [h] at hpq),
      hpq, Polynomial.natDegree_one]
  rw [hp, RatFunc.intDegree_polynomial]; omega

private theorem infty_det_intDegree_eq_zero {Q : GL (Fin 2) (RatFunc ℂ)}
    (hQ : ∀ i j, ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).intDegree ≤ 0)
    (hQi : ∀ i j, (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).intDegree ≤ 0) :
    ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree = 0 := by
  have hle : ∀ M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ),
      (∀ i j, (M i j).intDegree ≤ 0) → M.det.intDegree ≤ 0 := fun M hM ↦ by
    rw [Matrix.det_fin_two, sub_eq_add_neg]; refine intDegree_add_le_of_le ?_ ?_ le_rfl
    · rcases eq_or_ne (M 0 0) 0 with h0 | h0; · simp [h0]
      rcases eq_or_ne (M 1 1) 0 with h1 | h1; · simp [h1]
      rw [RatFunc.intDegree_mul h0 h1]; linarith [hM 0 0, hM 1 1]
    · rw [RatFunc.intDegree_neg]
      rcases eq_or_ne (M 0 1) 0 with h0 | h0; · simp [h0]
      rcases eq_or_ne (M 1 0) 0 with h1 | h1; · simp [h1]
      rw [RatFunc.intDegree_mul h0 h1]; linarith [hM 0 1, hM 1 0]
  have h1 := hle _ hQ; have h2 := hle _ hQi
  rw [gl_det_inv, RatFunc.intDegree_inv] at h2; omega

private theorem mem_inftyValuationSubring_iff [DecidableEq (RatFunc ℂ)] (r : RatFunc ℂ) :
    r ∈ (RatFunc.inftyValuation ℂ).valuationSubring ↔ r.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [RatFunc.inftyValuationDef]
  · rw [RatFunc.inftyValuation_of_ne_zero ℂ hr, ← WithZero.exp_zero, WithZero.exp_le_exp]

private theorem mulVec_basisFun_apply (A : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (i j : Fin 2) :
    (A.mulVec (Pi.basisFun (RatFunc ℂ) (Fin 2) j)) i = A i j := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Birkhoff–Grothendieck matrix factorization: any `M ∈ GL₂(ℂ(X))` splits as
`M * Q = P₀ * (splitBundle k₁ k₂).cocycle⁻¹` with `k₂ ≤ k₁`, `P₀ ∈ GL₂(ℂ[X])`, `Q ∈ GL₂(O_∞)`,
and `k₁ + k₂ = intDegree(det M)`. -/
theorem matrix_birkhoffGrothendieck (M : GL (Fin 2) (RatFunc ℂ)) :
    ∃ (P₀ Q : GL (Fin 2) (RatFunc ℂ)) (k₁ k₂ : ℤ),
      k₂ ≤ k₁ ∧
      (∀ i j, IsRegularOnU0 ((P₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      (∀ i j, IsRegularOnU0
        (((P₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      (∀ i j, ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).intDegree ≤ 0) ∧
      (∀ i j, (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).intDegree ≤ 0) ∧
      M * Q = P₀ * (splitBundle k₁ k₂).cocycle⁻¹ ∧
      k₁ + k₂ = ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree := by
  classical
  let stdB := Pi.basisFun (RatFunc ℂ) (Fin 2)
  let L : RatFunc.ProjectiveLatticePair ℂ (Fin 2 → RatFunc ℂ) :=
    ⟨Submodule.span ℂ[X] (Set.range stdB),
     Submodule.span (RatFunc.inftyValuation ℂ).valuationSubring
       (Set.range fun j : Fin 2 ↦ (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j))⟩
  have hL_full : L.IsFullLattice := by
    refine ⟨Submodule.fg_span (Set.finite_range _),
      by rw [Submodule.span_span_of_tower, stdB.span_eq],
      Submodule.fg_span (Set.finite_range _), ?_⟩
    rw [Submodule.span_span_of_tower, eq_top_iff, ← stdB.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hvec : stdB j = ∑ l : Fin 2,
        (((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) l j) •
          (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB l) := by
      ext r; have h1 := congrFun (congrFun (gl_mul_inv M) r) j
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, stdB, Pi.basisFun_apply]
      fin_cases r <;> fin_cases j <;> simp at h1 ⊢ <;> linear_combination -h1
    rw [hvec]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨b, k, hk_anti, hL_eq⟩ := hL_full.exists_splitting_basis
  let eFin : Fin (Module.finrank (RatFunc ℂ) (Fin 2 → RatFunc ℂ)) ≃ Fin 2 := finCongr (by simp)
  let b₂ := b.reindex eFin; let k₂fun : Fin 2 → ℤ := fun j ↦ k (eFin.symm j)
  have hk_le : k₂fun 1 ≤ k₂fun 0 :=
    hk_anti (by change (eFin.symm 0).1 ≤ (eFin.symm 1).1; simp [eFin])
  have hL_eq₂ : L = RatFunc.ProjectiveLatticePair.ofBasis (F := ℂ) b₂ k₂fun := by
    rw [hL_eq]; apply RatFunc.ProjectiveLatticePair.ext <;>
    · simp only [RatFunc.ProjectiveLatticePair.ofBasis_pos,
        RatFunc.ProjectiveLatticePair.ofBasis_neg]; congr 1; ext w
      simp only [Set.mem_range, b₂, k₂fun, Module.Basis.coe_reindex, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eFin i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨eFin.symm j, hj⟩⟩
  let P₀ : GL (Fin 2) (RatFunc ℂ) :=
    ⟨stdB.toMatrix b₂, b₂.toMatrix stdB,
      stdB.toMatrix_mul_toMatrix_flip b₂, b₂.toMatrix_mul_toMatrix_flip stdB⟩
  have hP0_mem : ∀ i j, IsRegularOnU0 ((P₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    intro i j
    have hmem : b₂ j ∈ (RatFunc.ProjectiveLatticePair.ofBasis (F := ℂ) stdB 0).pos := by
      change b₂ j ∈ L.pos; rw [hL_eq₂, RatFunc.ProjectiveLatticePair.ofBasis_pos]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [RatFunc.ProjectiveLatticePair.mem_ofBasis_pos_iff] at hmem
    simpa [IsRegularOnU0, P₀, Module.Basis.toMatrix_apply, stdB] using hmem i
  have hP0i_mem : ∀ i j, IsRegularOnU0
      (((P₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := fun i j ↦ by
    have hmem : stdB j ∈ (RatFunc.ProjectiveLatticePair.ofBasis (F := ℂ) b₂ k₂fun).pos := by
      rw [← hL_eq₂]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [RatFunc.ProjectiveLatticePair.mem_ofBasis_pos_iff] at hmem
    simpa [IsRegularOnU0, P₀, Module.Basis.toMatrix_apply] using hmem i
  let D := diagXZPowGL (k₂fun 0) (k₂fun 1)
  have hD_eq : D = (splitBundle (k₂fun 0) (k₂fun 1)).cocycle⁻¹ := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [D, diagXZPowGL, splitBundle]
  let Q : GL (Fin 2) (RatFunc ℂ) := M⁻¹ * P₀ * D
  have hQ_mem : ∀ i j, ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).intDegree ≤ 0 := fun i j ↦ by
    have hcol : ((RatFunc.X : RatFunc ℂ) ^ (k₂fun j)) • b₂ j ∈ L.neg := by
      rw [hL_eq₂, RatFunc.ProjectiveLatticePair.ofBasis_neg]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hcol; rcases hcol with ⟨c, hc⟩
    have hc_eq : (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (fun l ↦ (c l : RatFunc ℂ)) =
        ((P₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          (D : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))).mulVec (stdB j) := by
      ext r; have hr := congrFun hc r
      have hl : (∑ l : Fin 2, c l • (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB l)) r =
          (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (fun l ↦ (c l : RatFunc ℂ)) r := by
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, stdB,
          mulVec_basisFun_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change (c 0 : RatFunc ℂ) * _ + (c 1 : RatFunc ℂ) * _ =
          _ * (c 0 : RatFunc ℂ) + _ * (c 1 : RatFunc ℂ)
        ring
      have hr2 : (((RatFunc.X : RatFunc ℂ) ^ (k₂fun j)) • b₂ j) r =
          ((P₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            (D : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))).mulVec (stdB j) r := by
        rw [mulVec_basisFun_apply]
        fin_cases j <;> simp [P₀, D, diagXZPowGL, stdB, Module.Basis.toMatrix_apply,
          Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      rw [← hl, hr, hr2]
    have hv := congrArg (Matrix.mulVec
      ((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) hc_eq
    rw [Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      show ((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
        ((P₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          (D : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) =
        (Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) by simp [Q, Matrix.mul_assoc]] at hv
    rw [← mulVec_basisFun_apply (Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j, ← congrFun hv i]
    exact (mem_inftyValuationSubring_iff _).mp (c i).2
  have hQi_mem : ∀ i j, (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).intDegree ≤ 0 := fun i j ↦ by
    have hcol : (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j) ∈
        (RatFunc.ProjectiveLatticePair.ofBasis (F := ℂ) b₂ k₂fun).neg := by
      rw [← hL_eq₂]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [RatFunc.ProjectiveLatticePair.mem_ofBasis_neg_iff] at hcol
    have hmem_i := (mem_inftyValuationSubring_iff _).mp (hcol i)
    have hqinv : (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) =
        (RatFunc.X : RatFunc ℂ) ^ (-k₂fun i) *
          b₂.repr ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j)) i := by
      have h2 : ((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          ((D⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            (((P₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
              (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) := by
        simpa only [Units.val_mul, Matrix.mul_assoc] using
          congrArg Units.val (show Q⁻¹ = D⁻¹ * P₀⁻¹ * M by dsimp only [Q]; group)
      have hrepr : b₂.repr ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j)) i =
          (((P₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) i j := by
        have htm := congrFun (stdB.toMatrix_mulVec_repr b₂
          ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j))) i
        rw [show (stdB.repr ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j)) :
            Fin 2 → RatFunc ℂ) = (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).mulVec (stdB j) from
          funext fun r ↦ by simp [stdB], Matrix.mulVec_mulVec, mulVec_basisFun_apply] at htm
        exact htm.symm
      rw [h2, hrepr]
      have hDi : ((D⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          !![(RatFunc.X : RatFunc ℂ) ^ (-k₂fun 0), 0; 0, (RatFunc.X : RatFunc ℂ) ^ (-k₂fun 1)] :=
        rfl
      rw [hDi]; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hqinv]; exact hmem_i
  have hMQ : M * Q = P₀ * (splitBundle (k₂fun 0) (k₂fun 1)).cocycle⁻¹ := by
    rw [← hD_eq]; dsimp only [Q]; group
  have hd := congrArg (fun u : GL (Fin 2) (RatFunc ℂ) ↦
    ((u : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree) hMQ
  simp only [Units.val_mul, Matrix.det_mul] at hd
  rw [RatFunc.intDegree_mul (gl_det_ne_zero M) (gl_det_ne_zero Q),
    RatFunc.intDegree_mul (gl_det_ne_zero P₀) (gl_det_ne_zero _),
    poly_det_intDegree_eq_zero hP0_mem hP0i_mem, infty_det_intDegree_eq_zero hQ_mem hQi_mem,
    add_zero, zero_add, gl_det_inv, RatFunc.intDegree_inv] at hd
  have hdegD : (((splitBundle (k₂fun 0) (k₂fun 1)).cocycle :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree = -(k₂fun 0 + k₂fun 1) := by
    have := splitBundle_degree (k₂fun 0) (k₂fun 1); rw [Rank2BundleP1.degree_def] at this; omega
  exact ⟨P₀, Q, k₂fun 0, k₂fun 1, hk_le, hP0_mem, hP0i_mem, hQ_mem, hQi_mem, hMQ, by omega⟩

/-- **Birkhoff–Grothendieck Splitting Theorem for Rank-2 Bundles on `ℙ¹_ℂ`:** every rank-2
holomorphic vector bundle `E` on `ℙ¹_ℂ` is holomorphically isomorphic to `O(k₁) ⊕ O(k₂)` with
`k₂ ≤ k₁` and `deg E = k₁ + k₂`. -/
theorem Rank2BundleP1.exists_splitBundle_iso (E : Rank2BundleP1) :
    ∃ (k₁ k₂ : ℤ), k₂ ≤ k₁ ∧ Nonempty (Rank2BundleIso E (splitBundle k₁ k₂)) ∧
      E.degree = k₁ + k₂ := by
  obtain ⟨P₀, Q, k₁, k₂, hkle, hP0, hP0i, hQ, hQi, hMQ, hdeg⟩ :=
    matrix_birkhoffGrothendieck E.cocycle⁻¹
  have hQ_eq : Q = E.cocycle * P₀ * (splitBundle k₁ k₂).cocycle⁻¹ := by
    calc Q = E.cocycle * (E.cocycle⁻¹ * Q) := by group
      _ = E.cocycle * P₀ * (splitBundle k₁ k₂).cocycle⁻¹ := by rw [hMQ, mul_assoc]
  have hQi_eq : Q⁻¹ = (splitBundle k₁ k₂).cocycle * P₀⁻¹ * E.cocycle⁻¹ := by
    rw [hQ_eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]
  have hQ_ov : ∀ i j, IsRegularOnOverlap ((Q : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    rw [hQ_eq]; simp only [Units.val_mul]
    exact mul_isRegularOnOverlap (mul_isRegularOnOverlap E.cocycle_mem
      (fun a b ↦ isRegularOnOverlap_of_u0 (hP0 a b))) (splitBundle k₁ k₂).inv_mem
  have hQi_ov : ∀ i j, IsRegularOnOverlap
      (((Q⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    rw [hQi_eq]; simp only [Units.val_mul]
    exact mul_isRegularOnOverlap (mul_isRegularOnOverlap (splitBundle k₁ k₂).cocycle_mem
      (fun a b ↦ isRegularOnOverlap_of_u0 (hP0i a b))) E.inv_mem
  refine ⟨k₁, k₂, hkle, ⟨⟨P₀⁻¹, Q⁻¹, hP0i, by simpa using hP0,
    fun i j ↦ ⟨hQi_ov i j, hQi i j⟩, fun i j ↦ ⟨by simpa using hQ_ov i j, by simpa using hQ i j⟩,
    by rw [hQi_eq]; group⟩⟩, ?_⟩
  rw [Rank2BundleP1.degree_def, hdeg, gl_det_inv, RatFunc.intDegree_inv]

/-- Isomorphic rank-2 bundles on `ℙ¹_ℂ` have equal degree. -/
theorem Rank2BundleIso.degree_eq {E E' : Rank2BundleP1} (Φ : Rank2BundleIso E E') :
    E.degree = E'.degree := by
  have hd := congrArg (fun u : GL (Fin 2) (RatFunc ℂ) ↦
    ((u : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree) Φ.compat
  simp only [Units.val_mul, Matrix.det_mul] at hd
  rw [RatFunc.intDegree_mul (gl_det_ne_zero Φ.matInf) (gl_det_ne_zero E.cocycle),
    RatFunc.intDegree_mul (gl_det_ne_zero E'.cocycle) (gl_det_ne_zero Φ.mat0),
    poly_det_intDegree_eq_zero Φ.mat0_mem Φ.mat0_inv_mem,
    infty_det_intDegree_eq_zero (fun i j ↦ (Φ.matInf_mem i j).2)
      (fun i j ↦ (Φ.matInf_inv_mem i j).2), zero_add, add_zero] at hd
  simp only [Rank2BundleP1.degree_def, hd]

end BundlesP1

/-! ### 2. Linear Meromorphic Connections, Proposition 1.1, Remark 1.1 & Principal Parts -/

section MeromorphicConnections

/-- Predicate asserting that `ω(x) dx ∈ Ω¹_{ℙ¹}(D)`. -/
def IsOneFormWithPolarDivisor (D : OnePoint ℂ →₀ ℕ) (ω : RatFunc ℂ) : Prop :=
  ∀ x : OnePoint ℂ, (-(D x : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm ω).order x

/-- Space `gl₂(Ω¹(D))` of `2 × 2` matrices of meromorphic `1`-forms with poles bounded by `D`. -/
abbrev Gl2OneForm (D : OnePoint ℂ →₀ ℕ) : Type :=
  {Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) // ∀ i j, IsOneFormWithPolarDivisor D (Ω i j)}

/-- **Definition 1.1 (`Section 1.1`):** a rank-2 linear meromorphic connection `(E, D, ∇)` on
`ℙ¹_ℂ` over `{U₀, U_∞}` obeying `Ω₀ = g_{0,∞}⁻¹ Ω_∞ g_{0,∞} + g_{0,∞}⁻¹ dg_{0,∞}` and polar
divisor bound `D`. -/
@[ext] structure Rank2MeromorphicConnection where
  /-- Underlying rank-2 holomorphic vector bundle `E → ℙ¹_ℂ`. -/
  bundle : Rank2BundleP1
  /-- Effective polar divisor `D` on `ℙ¹_ℂ`. -/
  divisor : OnePoint ℂ →₀ ℕ
  /-- Connection 1-form matrix `Ω₀` on the affine chart `U₀ = ℂ` (in the basis `dx`). -/
  omega0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)
  /-- Connection 1-form matrix `Ω_∞` on the chart `U_∞` (expressed in the `dx` coordinate). -/
  omegaInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)
  compat : omega0 = gaugeTransform bundle.cocycle omegaInf
  pole_bound_finite : ∀ (z : ℂ) (i j : Fin 2),
    (-(divisor (z : OnePoint ℂ) : ℤ) : WithTop ℤ) ≤
      (ratFuncOneForm (omega0 i j)).order (z : OnePoint ℂ)
  pole_bound_infty : ∀ (i j : Fin 2),
    (-(divisor ∞ : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (omegaInf i j)).order ∞

/-- Covariant derivative `(d + Ω)(Y) = dY + Ω Y` on rational vector sections. -/
noncomputable def covariantDeriv (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (Y : Fin 2 → RatFunc ℂ) : Fin 2 → RatFunc ℂ :=
  fun i ↦ ratFuncDeriv (Y i) + (Ω *ᵥ Y) i

theorem covariantDeriv_add (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (Y₁ Y₂ : Fin 2 → RatFunc ℂ) :
    covariantDeriv Ω (Y₁ + Y₂) = covariantDeriv Ω Y₁ + covariantDeriv Ω Y₂ := by
  ext i; simp only [covariantDeriv, Pi.add_apply, ratFuncDeriv_add, Matrix.mulVec_add]; ring

theorem covariantDeriv_smul_C (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (c : ℂ) (Y : Fin 2 → RatFunc ℂ) :
    covariantDeriv Ω (RatFunc.C c • Y) = RatFunc.C c • covariantDeriv Ω Y := by
  ext i; simp only [covariantDeriv, Pi.smul_apply, smul_eq_mul, ratFuncDeriv_mul, ratFuncDeriv_C,
    zero_mul, zero_add, Matrix.mulVec_smul]; ring

/-- Leibniz rule `∇(f · σ) = df · σ + f · ∇σ`. -/
theorem covariantDeriv_leibniz (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (f : RatFunc ℂ) (Y : Fin 2 → RatFunc ℂ) :
    covariantDeriv Ω (f • Y) = ratFuncDeriv f • Y + f • covariantDeriv Ω Y := by
  ext i; simp only [covariantDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ratFuncDeriv_mul,
    Matrix.mulVec_smul]; ring

/-- **Remark 1.1 (`Section 1.1`):** under `Y_∞ = g Y₀`, `∇_∞(g Y₀) = g (∇₀ Y₀)` when
`Ω₀ = g⁻¹ Ω_∞ g + g⁻¹ dg`. -/
theorem covariantDeriv_cocycle_compat (g : GL (Fin 2) (RatFunc ℂ))
    (ΩInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (Y₀ : Fin 2 → RatFunc ℂ) :
    covariantDeriv ΩInf ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ Y₀) =
      (g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ covariantDeriv (gaugeTransform g ΩInf) Y₀ := by
  have hmul : (g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * gaugeTransform g ΩInf =
      ΩInf * (g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) + ratFuncMatrixDeriv g := by
    rw [gaugeTransform_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gl_mul_inv,
      Matrix.one_mul, ← Matrix.mul_assoc, gl_mul_inv, Matrix.one_mul]
  ext i; have h0 := congrFun (congrFun hmul i) 0; have h1 := congrFun (congrFun hmul i) 1
  simp only [covariantDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratFuncDeriv_add,
    ratFuncDeriv_mul, Matrix.mul_apply, Matrix.add_apply, ratFuncMatrixDeriv_apply] at h0 h1 ⊢
  linear_combination -(Y₀ 0 * h0 + Y₀ 1 * h1)

theorem covariantDeriv_cocycle_horizontal_iff (g : GL (Fin 2) (RatFunc ℂ))
    (ΩInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (Y₀ : Fin 2 → RatFunc ℂ) :
    covariantDeriv ΩInf ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ Y₀) = 0 ↔
      covariantDeriv (gaugeTransform g ΩInf) Y₀ = 0 := by
  rw [covariantDeriv_cocycle_compat]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa [Matrix.mulVec_mulVec, gl_inv_mul] using congrArg
    (Matrix.mulVec ((g⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) h

theorem gaugeTransform_eq_of_covariantDeriv_compat (g : GL (Fin 2) (RatFunc ℂ))
    (Ω₀ ΩInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (h : ∀ Y₀ : Fin 2 → RatFunc ℂ,
      covariantDeriv ΩInf ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ Y₀) =
        (g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ covariantDeriv Ω₀ Y₀) :
    Ω₀ = gaugeTransform g ΩInf := by
  ext i j
  have h1 := (h (Pi.single j 1)).symm.trans (covariantDeriv_cocycle_compat g ΩInf (Pi.single j 1))
  have h2 := congrArg (Matrix.mulVec
    ((g⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h2
  simpa [covariantDeriv, Matrix.mulVec_single] using congrFun h2 i

/-- **Proposition 1.1 (`Section 1.1`):** meromorphic connections on the trivial bundle `O ⊕ O`
with polar divisor `D` correspond bijectively to `Ω ∈ gl₂(Ω¹(D))` via `∇ = d + Ω`. -/
noncomputable def trivialBundleConnectionEquiv (D : OnePoint ℂ →₀ ℕ) :
    {C : Rank2MeromorphicConnection // C.bundle = trivialBundle ∧ C.divisor = D} ≃
      Gl2OneForm D where
  toFun c := ⟨c.1.omega0, fun i j x ↦ by
    rcases c with ⟨C, hE, hD⟩; dsimp only; cases x with
    | infty =>
      have h0 : C.omega0 = C.omegaInf := by simpa [hE, trivialBundle] using C.compat
      rw [h0, ← hD]; exact C.pole_bound_infty i j
    | coe z => rw [← hD]; exact C.pole_bound_finite z i j⟩
  invFun Ω := ⟨⟨trivialBundle, D, Ω.1, Ω.1, by simp [trivialBundle],
    fun z i j ↦ Ω.2 i j (z : OnePoint ℂ), fun i j ↦ Ω.2 i j ∞⟩, rfl, rfl⟩
  left_inv c := by
    apply Subtype.ext; rcases c with ⟨⟨E, D', Ω₀, ΩInf, hcompat, hpf, hpi⟩, hE, hD⟩
    dsimp only at hE hD; subst hE; subst hD
    have h0 : Ω₀ = ΩInf := by simpa [trivialBundle] using hcompat
    subst h0; rfl
  right_inv _ := rfl

/-- A point `a ∈ ℙ¹_ℂ` is a singularity (pole) of `C` if `a ∈ |D|`. -/
def Rank2MeromorphicConnection.IsSingularity (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) : Prop := a ∈ C.divisor.support

/-- A singularity `a ∈ ℙ¹_ℂ` is logarithmic if it is a simple pole (`D(a) = 1`). -/
def Rank2MeromorphicConnection.IsLogarithmicPole (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) : Prop := C.divisor a = 1

/-- **Definition 1.2 (`Section 1.1`, lines 375–377):** a singularity `a ∈ ℙ¹_ℂ` of `C` is
*regular* if there exists a rational meromorphic gauge matrix `G ∈ GL₂(ℂ(x))` reducing the local
connection matrix at `a` to at most a simple pole. -/
def Rank2MeromorphicConnection.IsRegularSingularity (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) : Prop :=
  C.IsSingularity a ∧
    ∃ G : GL (Fin 2) (RatFunc ℂ),
      match a with
      | OnePoint.some z =>
        ∀ i j, (-1 : WithTop ℤ) ≤
          (ratFuncOneForm (gaugeTransform G C.omega0 i j)).order (z : OnePoint ℂ)
      | ∞ =>
        ∀ i j, (-1 : WithTop ℤ) ≤
          (ratFuncOneForm (gaugeTransform G C.omegaInf i j)).order ∞

/-- **Definition 1.2 (`Section 1.1`, lines 375–377):** a singularity `a ∈ ℙ¹_ℂ` of `C` is
*irregular* if it is a singularity that is not regular. -/
def Rank2MeromorphicConnection.IsIrregularSingularity (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) : Prop :=
  C.IsSingularity a ∧ ¬ C.IsRegularSingularity a

theorem Rank2MeromorphicConnection.isSingularity_def (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) : C.IsSingularity a ↔ a ∈ C.divisor.support := by rfl

theorem Rank2MeromorphicConnection.isLogarithmicPole_def (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) : C.IsLogarithmicPole a ↔ C.divisor a = 1 := by rfl

theorem Rank2MeromorphicConnection.isRegularSingularity_def (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) :
    C.IsRegularSingularity a ↔
      C.IsSingularity a ∧
        ∃ G : GL (Fin 2) (RatFunc ℂ),
          match a with
          | OnePoint.some z =>
            ∀ i j, (-1 : WithTop ℤ) ≤
              (ratFuncOneForm (gaugeTransform G C.omega0 i j)).order (z : OnePoint ℂ)
          | ∞ =>
            ∀ i j, (-1 : WithTop ℤ) ≤
              (ratFuncOneForm (gaugeTransform G C.omegaInf i j)).order ∞ := by rfl

theorem Rank2MeromorphicConnection.isIrregularSingularity_def (C : Rank2MeromorphicConnection)
    (a : OnePoint ℂ) :
    C.IsIrregularSingularity a ↔ C.IsSingularity a ∧ ¬ C.IsRegularSingularity a := by rfl

theorem Rank2MeromorphicConnection.IsLogarithmicPole.isSingularity
    {C : Rank2MeromorphicConnection} {a : OnePoint ℂ} (h : C.IsLogarithmicPole a) :
    C.IsSingularity a :=
  Finsupp.mem_support_iff.mpr (by rw [C.isLogarithmicPole_def a] at h; omega)

theorem Rank2MeromorphicConnection.IsLogarithmicPole.isRegularSingularity
    {C : Rank2MeromorphicConnection} {a : OnePoint ℂ} (h : C.IsLogarithmicPole a) :
    C.IsRegularSingularity a := by
  refine ⟨h.isSingularity, 1, ?_⟩
  cases a with
  | coe z =>
    intro i j
    have hb := C.pole_bound_finite z i j
    rw [C.isLogarithmicPole_def (z : OnePoint ℂ)] at h
    simpa [gaugeTransform_one, h] using hb
  | infty =>
    intro i j
    have hb := C.pole_bound_infty i j
    rw [C.isLogarithmicPole_def ∞] at h
    simpa [gaugeTransform_one, h] using hb

theorem Rank2MeromorphicConnection.IsRegularSingularity.isSingularity
    {C : Rank2MeromorphicConnection} {a : OnePoint ℂ} (h : C.IsRegularSingularity a) :
    C.IsSingularity a := h.1

theorem Rank2MeromorphicConnection.IsIrregularSingularity.isSingularity
    {C : Rank2MeromorphicConnection} {a : OnePoint ℂ} (h : C.IsIrregularSingularity a) :
    C.IsSingularity a := h.1

theorem Rank2MeromorphicConnection.IsIrregularSingularity.not_isLogarithmicPole
    {C : Rank2MeromorphicConnection} {a : OnePoint ℂ} (h : C.IsIrregularSingularity a) :
    ¬ C.IsLogarithmicPole a :=
  fun hlog ↦ h.2 hlog.isRegularSingularity

/-- Meromorphic-gauge invariance of regular singularities at any shared singularity `a ∈ ℙ¹_ℂ`. -/
theorem Rank2MeromorphicConnection.isRegularSingularity_iff_of_gaugeTransform
    {C C' : Rank2MeromorphicConnection} {G₀ GInf : GL (Fin 2) (RatFunc ℂ)}
    (h0 : C.omega0 = gaugeTransform G₀ C'.omega0)
    (hInf : C.omegaInf = gaugeTransform GInf C'.omegaInf)
    {a : OnePoint ℂ} (hsing : C.IsSingularity a ↔ C'.IsSingularity a) :
    C.IsRegularSingularity a ↔ C'.IsRegularSingularity a := by
  have h0' : C'.omega0 = gaugeTransform G₀⁻¹ C.omega0 := by
    rw [h0, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
  have hInf' : C'.omegaInf = gaugeTransform GInf⁻¹ C.omegaInf := by
    rw [hInf, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
  constructor
  · rintro ⟨hs, G, hG⟩
    refine ⟨hsing.mp hs, ?_⟩
    cases a with
    | coe z =>
      refine ⟨G₀ * G, fun i j ↦ ?_⟩
      simpa only [h0, ← gaugeTransform_mul] using hG i j
    | infty =>
      refine ⟨GInf * G, fun i j ↦ ?_⟩
      simpa only [hInf, ← gaugeTransform_mul] using hG i j
  · rintro ⟨hs, G, hG⟩
    refine ⟨hsing.mpr hs, ?_⟩
    cases a with
    | coe z =>
      refine ⟨G₀⁻¹ * G, fun i j ↦ ?_⟩
      simpa only [h0', ← gaugeTransform_mul] using hG i j
    | infty =>
      refine ⟨GInf⁻¹ * G, fun i j ↦ ?_⟩
      simpa only [hInf', ← gaugeTransform_mul] using hG i j

/-- Meromorphic-gauge invariance of irregular singularities at any shared singularity `a`. -/
theorem Rank2MeromorphicConnection.isIrregularSingularity_iff_of_gaugeTransform
    {C C' : Rank2MeromorphicConnection} {G₀ GInf : GL (Fin 2) (RatFunc ℂ)}
    (h0 : C.omega0 = gaugeTransform G₀ C'.omega0)
    (hInf : C.omegaInf = gaugeTransform GInf C'.omegaInf)
    {a : OnePoint ℂ} (hsing : C.IsSingularity a ↔ C'.IsSingularity a) :
    C.IsIrregularSingularity a ↔ C'.IsIrregularSingularity a := by
  rw [C.isIrregularSingularity_def, C'.isIrregularSingularity_def, hsing,
    Rank2MeromorphicConnection.isRegularSingularity_iff_of_gaugeTransform h0 hInf hsing]

/-- Order-`(-k)` Laurent coefficient matrix `A_k^{(a)} = Res_{x=a}((x - a)^{k-1} Ω)` (`k ≥ 1`). -/
noncomputable def connLaurentCoeffAt (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (a : ℂ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  connResAt ((RatFunc.X - RatFunc.C a) ^ (k - 1) • Ω) (a : OnePoint ℂ)

theorem connLaurentCoeffAt_one (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) :
    connLaurentCoeffAt Ω a 1 = connResAt Ω (a : OnePoint ℂ) := by simp [connLaurentCoeffAt]

theorem connLaurentCoeffAt_two (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) :
    connLaurentCoeffAt Ω a 2 = connDoublePoleAt Ω a := by
  simp [connLaurentCoeffAt, connDoublePoleAt_def]

/-- **Principal part (`Section 1.1`):** `Ω_{U,a}^{<0} = ∑_{k=1}^n A_k^{(a)} (x - a)⁻ᵏ`. -/
noncomputable def connPrincipalPartAt (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (a : ℂ) (n : ℕ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  ∑ k ∈ Finset.Icc 1 n,
    ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ • (connLaurentCoeffAt Ω a k).map RatFunc.C

theorem covariantDeriv_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (Y : Fin 2 → RatFunc ℂ) :
    covariantDeriv Ω Y = fun i ↦ ratFuncDeriv (Y i) + (Ω *ᵥ Y) i := by rfl

theorem connLaurentCoeffAt_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) (k : ℕ) :
    connLaurentCoeffAt Ω a k =
      connResAt ((RatFunc.X - RatFunc.C a) ^ (k - 1) • Ω) (a : OnePoint ℂ) := by rfl

theorem connPrincipalPartAt_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) (n : ℕ) :
    connPrincipalPartAt Ω a n =
      ∑ k ∈ Finset.Icc 1 n,
        ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ • (connLaurentCoeffAt Ω a k).map RatFunc.C := by rfl

theorem eventually_denom_ne_zero (r : RatFunc ℂ) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, r.denom.eval z ≠ 0 := by
  have hfin : ({z : ℂ | r.denom.eval z = 0} \ {a}).Finite :=
    Set.Finite.sdiff
      (r.denom.roots.toFinset.finite_toSet.subset fun z (hz : r.denom.eval z = 0) ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hz))
  exact mem_nhdsWithin.mpr ⟨({z : ℂ | r.denom.eval z = 0} \ {a})ᶜ, hfin.isClosed.isOpen_compl,
    fun h ↦ h.2 rfl, fun z hz hpe ↦ hz.1 ⟨hpe, hz.2⟩⟩

theorem ratFuncOneForm_coeff_affine_eventuallyEq (r : RatFunc ℂ) (a : ℂ) :
    (ratFuncOneForm r).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a]
      fun z : ℂ ↦ r.eval (RingHom.id ℂ) z := by
  filter_upwards [eventually_denom_ne_zero r a] with z hrz
  rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul,
    TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, Pi.mul_apply, mul_one,
    Function.comp_apply, OnePoint.affineChart_symm_apply,
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hrz)]

private theorem ratFuncOneForm_coeff_sub_eventuallyEq (r s : RatFunc ℂ) (a : ℂ) :
    (ratFuncOneForm (r - s)).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a]
      fun z ↦ (ratFuncOneForm r).coeff OnePoint.affineChart z -
        (ratFuncOneForm s).coeff OnePoint.affineChart z := by
  filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq (r - s) a,
    ratFuncOneForm_coeff_affine_eventuallyEq r a, ratFuncOneForm_coeff_affine_eventuallyEq s a,
    eventually_denom_ne_zero r a, eventually_denom_ne_zero s a] with z hrs hr hs hdr hds
  rw [hrs, hr, hs]
  have hsub : r - s = algebraMap ℂ[X] (RatFunc ℂ) (r.num * s.denom - s.num * r.denom) /
      algebraMap ℂ[X] (RatFunc ℂ) (r.denom * s.denom) := by
    have h1 : (algebraMap ℂ[X] (RatFunc ℂ) r.denom : RatFunc ℂ) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
    have h2 : (algebraMap ℂ[X] (RatFunc ℂ) s.denom : RatFunc ℂ) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s)
    conv_lhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
    simp only [map_sub, map_mul]; field_simp
  rw [(ratFunc_eval_eq_div_of_ne_zero hsub (by simp [hdr, hds])).2,
    (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom r).symm hdr).2,
    (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom s).symm hds).2]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]; field_simp

private theorem ratFuncOneForm_coeff_mul_eventuallyEq (r s : RatFunc ℂ) (a : ℂ) :
    (ratFuncOneForm (r * s)).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a]
      fun z ↦ (ratFuncOneForm r).coeff OnePoint.affineChart z *
        (ratFuncOneForm s).coeff OnePoint.affineChart z := by
  filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq (r * s) a,
    ratFuncOneForm_coeff_affine_eventuallyEq r a, ratFuncOneForm_coeff_affine_eventuallyEq s a,
    eventually_denom_ne_zero r a, eventually_denom_ne_zero s a] with z hrs hr hs hdr hds
  rw [hrs, hr, hs, RatFunc.eval_mul (RingHom.id ℂ) z hdr hds]

/-- Subtracting `connPrincipalPartAt Ω a n` leaves a connection matrix holomorphic at `a`
whenever `Ω` has pole order at most `n` at `a`. -/
theorem conn_sub_connPrincipalPartAt_order_nonneg
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) (n : ℕ)
    (hpole : ∀ i j, (-(n : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (Ω i j)).order (a : OnePoint ℂ)) :
    ∀ i j, (0 : WithTop ℤ) ≤
      (ratFuncOneForm ((Ω - connPrincipalPartAt Ω a n) i j)).order (a : OnePoint ℂ) := by
  intro i j; set r := Ω i j; set f : ℂ → ℂ := (ratFuncOneForm r).coeff OnePoint.affineChart
  have hf_mer : MeromorphicAt f a := by
    simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using
      (TauCeti.RiemannSurface.OneForm.meromorphicAt_def (ratFuncOneForm r) (a : OnePoint ℂ)).mp
        (ratFuncOneForm_meromorphicAt r (a : OnePoint ℂ))
  let φ : TauCeti.meromorphicGerms ℂ a := ⟨(f : Germ (𝓝[≠] a) ℂ),
    TauCeti.coe_mem_meromorphicGerms.mpr hf_mer⟩
  set P := TauCeti.meromorphicGerms.principalPart φ
  have hPdeg : P.natDegree ≤ n := by
    have hord : (-(n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f a := by
      simpa [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe] using hpole i j
    have hφ_eq : φ = TauCeti.meromorphicGerms.mk f hf_mer :=
      Subtype.ext (TauCeti.meromorphicGerms.coe_mk f hf_mer).symm
    dsimp only [P]; rw [hφ_eq]
    exact TauCeti.meromorphicGerms.natDegree_principalPart_mk_le hf_mer hord
  have hcoeff : ∀ k ∈ Finset.Icc 1 n, P.coeff k = connLaurentCoeffAt Ω a k i j := fun k hk ↦ by
    conv_lhs => rw [(Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1).symm]
    rw [TauCeti.meromorphicGerms.coeff_principalPart_succ_eq_residue (f := f) rfl (k - 1)]
    simp only [connLaurentCoeffAt, connResAt_apply, Matrix.smul_apply, smul_eq_mul,
      TauCeti.RiemannSurface.OneForm.residue_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    refine TauCeti.Contour.residue_congr_nhdsNE ?_
    filter_upwards [ratFuncOneForm_coeff_mul_eventuallyEq ((RatFunc.X - RatFunc.C a) ^ (k - 1)) r a,
      ratFuncOneForm_coeff_affine_eventuallyEq ((RatFunc.X - RatFunc.C a) ^ (k - 1)) a] with z hm hp
    rw [hm, hp]; congr 1
    rw [show (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ (k - 1) =
      algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ (k - 1)) by simp,
      RatFunc.eval_algebraMap]; simp
  obtain ⟨g, hg_an, hg_eq⟩ :=
    TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart φ
  have hP_rat : (ratFuncOneForm ((connPrincipalPartAt Ω a n) i j)).coeff OnePoint.affineChart =ᶠ[
      𝓝[≠] a] fun z ↦ P.eval (z - a)⁻¹ := by
    have hsum_coeff : ∀ (s : Finset ℕ) (u : ℕ → RatFunc ℂ) (v : ℕ → ℂ → ℂ),
        (∀ k ∈ s, (ratFuncOneForm (u k)).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a] v k) →
        (ratFuncOneForm (∑ k ∈ s, u k)).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a]
          fun z ↦ ∑ k ∈ s, v k z := by
      intro s u v huv; classical
      induction s using Finset.induction_on with
      | empty => filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 0 a] with z hz; simp [hz]
      | insert k s hks ih =>
        have hadd := TauCeti.RiemannSurface.OneForm.coeff_chartAt_eventuallyEq
          (ratFuncOneForm_add_eventuallyEq (u k) (∑ m ∈ s, u m) (a : OnePoint ℂ))
        rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe] at hadd
        filter_upwards [hadd, huv k (Finset.mem_insert_self k s),
          ih (fun m hm ↦ huv m (Finset.mem_insert_of_mem hm))] with z hz hk hiz
        rw [Finset.sum_insert hks, Finset.sum_insert hks]; exact hz.trans (by simp [hk, hiz])
    rw [show (connPrincipalPartAt Ω a n) i j = ∑ k ∈ Finset.Icc 1 n,
      ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ * RatFunc.C (connLaurentCoeffAt Ω a k i j) by
        simp [connPrincipalPartAt, Matrix.sum_apply]]
    have hsum_ev := hsum_coeff (Finset.Icc 1 n)
      (fun k ↦ ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ * RatFunc.C (connLaurentCoeffAt Ω a k i j))
      (fun k z ↦ P.coeff k * ((z - a)⁻¹) ^ k) fun k hk ↦ by
        filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq _ a, self_mem_nhdsWithin] with
          z hz hza
        have hdiv : ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ * RatFunc.C (connLaurentCoeffAt Ω a k i j) =
            algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (connLaurentCoeffAt Ω a k i j)) /
              algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ k) := by
          simp [div_eq_inv_mul]
        rw [hz, (ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [sub_ne_zero.mpr hza])).2,
          hcoeff k hk]; simp [div_eq_mul_inv, inv_pow]
    filter_upwards [hsum_ev] with z hsz
    rw [hsz, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), Finset.sum_range_succ',
      TauCeti.meromorphicGerms.coeff_zero_principalPart φ, zero_mul, add_zero,
      show Finset.Icc 1 n = (Finset.range n).image (· + 1) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, _, _⟩ ↦ by omega⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have hsub : (ratFuncOneForm ((Ω - connPrincipalPartAt Ω a n) i j)).coeff OnePoint.affineChart =ᶠ[
      𝓝[≠] a] g := by
    have hgerm : (f - fun z ↦ P.eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] g := by
      rw [AddSubgroupClass.coe_sub, Polynomial.coe_evalInvSub] at hg_eq
      exact Filter.Germ.coe_eq.mp (by simpa [φ, P, ← Filter.Germ.coe_sub] using hg_eq)
    filter_upwards [ratFuncOneForm_coeff_sub_eventuallyEq r ((connPrincipalPartAt Ω a n) i j) a,
      hP_rat, hgerm] with z hz hp hg
    change (ratFuncOneForm (r - (connPrincipalPartAt Ω a n) i j)).coeff OnePoint.affineChart z = _
    rw [hz, hp]; exact hg
  rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    meromorphicOrderAt_congr hsub]
  exact hg_an.meromorphicOrderAt_nonneg

end MeromorphicConnections

end Papers.arxiv_2511_04561
