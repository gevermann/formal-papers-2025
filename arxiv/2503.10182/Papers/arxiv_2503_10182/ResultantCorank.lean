module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Resultant and Discriminant Corank Toolkit

This module develops a self-contained algebraic toolkit for homogeneous binary forms,
resultants, homogeneous discriminants via Euler partial derivatives, and corank-2
determinant divisibility criteria over fields of characteristic zero.

All results are proved under standard Lean axioms.

## Main definitions

* `eulerDeriv0`, `eulerDeriv1`, `homogDisc`: Euler partial derivatives and the homogeneous
  discriminant `Res(P', d·P - X·P'; d - 1, d - 1)` of a formal-degree-`d` polynomial.
* `binFormEval`, `toPoly`, `polyToBinForm`, `binFormRes`, `binFormDisc`, `binFormRev`,
  `binFormRoots`: evaluation, dehomogenization, resultant, discriminant, variable reversal,
  and projective root locus of a homogeneous binary form.

## Main results

* `sq_sub_dvd_det_of_corank_ge_two`: if a polynomial matrix has corank at least `2` at `a`,
  then `(X - C a) ^ 2` divides its determinant.
* `sylvester_corank_ge_two_of_common_factor`, `sylvester_corank_ge_two_of_dvd_gcd`, and
  `sq_sub_dvd_resultant_of_common_factor`: Sylvester corank-2 criteria from common factors.
* `homogDisc_ne_zero_iff`: exact characterization of nonvanishing homogeneous discriminant
  over fields of characteristic zero.
* `binFormRes_ne_zero_implies_no_common_root`: nonvanishing binary-form resultant rules out
  common projective roots.
-/

open Polynomial Matrix

namespace Papers.arxiv_2503_10182

public section

/-! ### Part 1: Corank-2 Determinant Divisibility & Sylvester Corank -/

/-- If a square matrix over `K[X]` has corank at least `2` after evaluating entries at `a`,
then `(X - C a) ^ 2` divides its determinant. -/
theorem sq_sub_dvd_det_of_corank_ge_two {K : Type*} [Field K] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) K[X]) (a : K)
    (hker : ∃ v w : Fin N → K, LinearIndependent K ![v, w] ∧
      (M.map (evalRingHom a)) *ᵥ v = 0 ∧ (M.map (evalRingHom a)) *ᵥ w = 0) :
    (X - C a) ^ 2 ∣ M.det := by
  classical
  rcases hker with ⟨v, w, hli, hv, hw⟩
  have hvw : v ≠ w := fun h ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (hli.injective (by simp [h]))
  let s : Set (Fin N → K) := Set.range ![v, w]
  have hsli : LinearIndepOn K id s := (linearIndepOn_range_iff hli.injective id).mpr hli
  let b := Module.Basis.extend hsli
  let t := hsli.extend (Set.subset_univ s)
  have htcard : Fintype.card t = N := by
    have hfin := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hfin
    exact hfin.symm
  let e : t ≃ Fin N := Fintype.equivFinOfCardEq htcard
  let b' : Module.Basis (Fin N) K (Fin N → K) := b.reindex e
  have hv_mem : v ∈ t := hsli.subset_extend (Set.subset_univ s) ⟨0, rfl⟩
  have hw_mem : w ∈ t := hsli.subset_extend (Set.subset_univ s) ⟨1, rfl⟩
  let i₀ : Fin N := e ⟨v, hv_mem⟩
  let i₁ : Fin N := e ⟨w, hw_mem⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hvw (by simpa [i₀, i₁] using e.injective h)
  have hb'₀ : b' i₀ = v := by simp [b', i₀, b]
  have hb'₁ : b' i₁ = w := by simp [b', i₁, b]
  let Q : Matrix (Fin N) (Fin N) K := (Pi.basisFun K (Fin N)).toMatrix b'
  have hQ_apply : ∀ r c, Q r c = b' c r := fun r c ↦ by
    dsimp only [Q]
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hQ_det_ne : Q.det ≠ 0 := by
    have hinv : Q * b'.toMatrix (Pi.basisFun K (Fin N)) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin N)) b'
    intro h0
    have := congr_arg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let B : Matrix (Fin N) (Fin N) K[X] := M * Q.map C
  have hB_eval : ∀ r c, (B r c).eval a = ((M.map (evalRingHom a)) *ᵥ b' c) r := by
    intro r c
    rw [← coe_evalRingHom]
    simp only [B, Matrix.mul_apply, Matrix.map_apply, hQ_apply, map_sum, map_mul,
      coe_evalRingHom, eval_C, Matrix.mulVec, dotProduct]
  have hdiv₀ : ∀ r, (X - C a) ∣ B r i₀ := fun r ↦ by
    rw [dvd_iff_isRoot, IsRoot, hB_eval, hb'₀]
    exact congr_fun hv r
  have hdiv₁ : ∀ r, (X - C a) ∣ B r i₁ := fun r ↦ by
    rw [dvd_iff_isRoot, IsRoot, hB_eval, hb'₁]
    exact congr_fun hw r
  choose q₀ hq₀ using hdiv₀
  choose q₁ hq₁ using hdiv₁
  let A : Matrix (Fin N) (Fin N) K[X] := (B.updateCol i₀ q₀).updateCol i₁ q₁
  have hB_eq : B = (A.updateCol i₀ ((X - C a) • fun r ↦ A r i₀)).updateCol i₁
      ((X - C a) • fun r ↦ A r i₁) := by
    ext r c
    by_cases hc₁ : c = i₁
    · subst hc₁
      simp [A, Matrix.updateCol_apply, hq₁ r]
    · by_cases hc₀ : c = i₀
      · subst hc₀
        simp [A, hi₀₁, hq₀ r]
      · simp [A, Matrix.updateCol_apply, hc₁, hc₀]
  have hB_det : B.det = (X - C a) ^ 2 * A.det := by
    conv_lhs => rw [hB_eq]
    rw [Matrix.det_updateCol_smul]
    have hupd : (A.updateCol i₀ ((X - C a) • fun r ↦ A r i₀)).updateCol i₁ (fun r ↦ A r i₁) =
        A.updateCol i₀ ((X - C a) • fun r ↦ A r i₀) := by
      ext r c
      by_cases hc₁ : c = i₁
      · subst hc₁
        simp [hi₀₁.symm]
      · simp [Matrix.updateCol_apply, hc₁]
    rw [hupd, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    ring
  have hMQ : B.det = M.det * C Q.det := by
    simp only [B, Matrix.det_mul, ← RingHom.mapMatrix_apply, RingHom.map_det]
  refine ⟨A.det * C Q.det⁻¹, ?_⟩
  have h1 : M.det * C Q.det = (X - C a) ^ 2 * A.det := hMQ.symm.trans hB_det
  calc
    M.det = M.det * (C Q.det * C Q.det⁻¹) := by
      rw [← map_mul, mul_inv_cancel₀ hQ_det_ne, map_one, mul_one]
    _ = (M.det * C Q.det) * C Q.det⁻¹ := by ring
    _ = (X - C a) ^ 2 * (A.det * C Q.det⁻¹) := by rw [h1]; ring

private lemma exists_linIndep_two_of_two_le_finrank_ker {K : Type*} [Field K] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) K) (h : 2 ≤ Module.finrank K (LinearMap.ker M.mulVecLin)) :
    ∃ v w : Fin N → K, LinearIndependent K ![v, w] ∧ M *ᵥ v = 0 ∧ M *ᵥ w = 0 := by
  let b := Module.finBasis K (LinearMap.ker M.mulVecLin)
  have hcard : 2 ≤ Module.finrank K (LinearMap.ker M.mulVecLin) := h
  let i₀ : Fin (Module.finrank K (LinearMap.ker M.mulVecLin)) := ⟨0, by lia⟩
  let i₁ : Fin (Module.finrank K (LinearMap.ker M.mulVecLin)) := ⟨1, by lia⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨(b i₀ : Fin N → K), (b i₁ : Fin N → K), ?_, (b i₀).2, (b i₁).2⟩
  have hcomp : LinearIndependent K (fun j : Fin 2 ↦ b (![i₀, i₁] j)) :=
    b.linearIndependent.comp ![i₀, i₁] (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [hi₀₁.symm])
  have hmap := hcomp.map' (LinearMap.ker M.mulVecLin).subtype (Submodule.ker_subtype _)
  convert hmap using 1
  ext j
  fin_cases j <;> rfl

private lemma sylvester_corank_ge_two_of_sylvesterMap_ker {K : Type*} [Field K] {m n : ℕ}
    {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (h : ∃ x y : K[X]_m × K[X]_n, LinearIndependent K ![x, y] ∧
      sylvesterMap f g hf hg x = 0 ∧ sylvesterMap f g hf hg y = 0) :
    ∃ v w : Fin (m + n) → K, LinearIndependent K ![v, w] ∧
      sylvester f g m n *ᵥ v = 0 ∧ sylvester f g m n *ᵥ w = 0 := by
  rcases h with ⟨x, y, hli, hx, hy⟩
  let b₁ := ((degreeLT.basis K m).prod (degreeLT.basis K n)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis K (m + n)
  have hmat : (sylvesterMap f g hf hg).toMatrix b₁ b₂ = sylvester f g m n :=
    toMatrix_sylvesterMap' f g hf hg
  have hmul : ∀ z, sylvester f g m n *ᵥ b₁.repr z = b₂.repr (sylvesterMap f g hf hg z) := by
    intro z
    rw [← hmat, LinearMap.toMatrix_mulVec_repr]
  refine ⟨b₁.equivFun x, b₁.equivFun y, ?_, ?_, ?_⟩
  · have hEq : ![b₁.equivFun x, b₁.equivFun y] = (b₁.equivFun.toLinearMap ∘ ![x, y]) := by
      ext j
      fin_cases j <;> rfl
    rw [hEq]
    exact hli.map' b₁.equivFun.toLinearMap b₁.equivFun.ker
  · rw [show b₁.equivFun x = ⇑(b₁.repr x) from rfl, hmul, hx, map_zero]; rfl
  · rw [show b₁.equivFun y = ⇑(b₁.repr y) from rfl, hmul, hy, map_zero]; rfl

private lemma degree_lt_of_natDegree_add_two_le {K : Type*} [Field K] {p : K[X]} {m : ℕ}
    (h : p ≠ 0 → p.natDegree + 2 ≤ m) :
    p.degree < (m : WithBot ℕ) ∧ (X * p).degree < (m : WithBot ℕ) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hm := h hp
    constructor
    · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by lia))
    · have hXp : (X * p).natDegree ≤ p.natDegree + 1 :=
        natDegree_mul_le.trans (by simp [add_comm])
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by lia))

/-- Unified Sylvester corank-2 criterion: if `p = g * p₁` and `q = g * q₁` with
`deg p₁ + 2 ≤ m` (when `p₁ ≠ 0`) and `deg q₁ + 2 ≤ n` (when `q₁ ≠ 0`), and `2 ≤ m + n`,
then `sylvester p q m n` has corank at least `2`. -/
theorem sylvester_corank_ge_two_of_common_factor {K : Type*} [Field K] {m n : ℕ}
    {p q g p₁ q₁ : K[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hmn : 2 ≤ m + n) (hpg : p = g * p₁) (hqg : q = g * q₁)
    (hp₁ : p₁ ≠ 0 → p₁.natDegree + 2 ≤ m) (hq₁ : q₁ ≠ 0 → q₁.natDegree + 2 ≤ n) :
    ∃ v w : Fin (m + n) → K, LinearIndependent K ![v, w] ∧
      sylvester p q m n *ᵥ v = 0 ∧ sylvester p q m n *ᵥ w = 0 := by
  by_cases h0 : p₁ = 0 ∧ q₁ = 0
  · have hp0 : p = 0 := by simp [hpg, h0.1]
    have hq0 : q = 0 := by simp [hqg, h0.2]
    have hM0 : sylvester p q m n = 0 := by
      ext i j
      induction j using Fin.addCases <;> simp [sylvester, hp0, hq0]
    apply exists_linIndep_two_of_two_le_finrank_ker
    have hker : LinearMap.ker (sylvester p q m n).mulVecLin = ⊤ := by
      ext v
      simp [hM0]
    rw [hker, finrank_top, Module.finrank_fin_fun]
    exact hmn
  · push Not at h0
    have hne : p₁ ≠ 0 ∨ q₁ ≠ 0 := by
      by_cases h1 : p₁ = 0
      · exact Or.inr (h0 h1)
      · exact Or.inl h1
    have ⟨hp₁_lt, hXp₁_lt⟩ := degree_lt_of_natDegree_add_two_le hp₁
    have ⟨hq₁_lt, hXq₁_lt⟩ := degree_lt_of_natDegree_add_two_le hq₁
    let x : K[X]_m × K[X]_n :=
      (⟨p₁, mem_degreeLT.mpr hp₁_lt⟩, ⟨-q₁, mem_degreeLT.mpr (by rwa [degree_neg])⟩)
    let y : K[X]_m × K[X]_n :=
      (⟨X * p₁, mem_degreeLT.mpr hXp₁_lt⟩,
       ⟨-(X * q₁), mem_degreeLT.mpr (by rwa [degree_neg])⟩)
    apply sylvester_corank_ge_two_of_sylvesterMap_ker hp hq
    refine ⟨x, y, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : C (c 0) * p₁ + C (c 1) * (X * p₁) = 0 := by
        have := congr_arg (fun z : K[X]_m × K[X]_n ↦ (z.1 : K[X])) hc
        simpa [Fin.sum_univ_two, x, y, Algebra.smul_def] using this
      have h2 : C (c 0) * (-q₁) + C (c 1) * (-(X * q₁)) = 0 := by
        have := congr_arg (fun z : K[X]_m × K[X]_n ↦ (z.2 : K[X])) hc
        simpa [Fin.sum_univ_two, x, y, Algebra.smul_def] using this
      have hlin : C (c 0) + C (c 1) * X = 0 := by
        rcases hne with hp₁' | hq₁'
        · have hfac : (C (c 0) + C (c 1) * X) * p₁ = 0 := by linear_combination h1
          exact (mul_eq_zero.mp hfac).resolve_right hp₁'
        · have hfac : (C (c 0) + C (c 1) * X) * q₁ = 0 := by linear_combination -h2
          exact (mul_eq_zero.mp hfac).resolve_right hq₁'
      intro i
      fin_cases i
      · simpa using congr_arg (fun r : K[X] ↦ r.coeff 0) hlin
      · simpa using congr_arg (fun r : K[X] ↦ r.coeff 1) hlin
    · ext1
      simp only [sylvesterMap_apply_coe, x, ZeroMemClass.coe_zero, hpg, hqg]
      ring
    · ext1
      simp only [sylvesterMap_apply_coe, y, ZeroMemClass.coe_zero, hpg, hqg]
      ring

/-- If `g` of degree at least `2` divides both `p` and `q` (with `2 ≤ m + n`), then
`sylvester p q m n` has corank at least `2`. -/
theorem sylvester_corank_ge_two_of_dvd_gcd {K : Type*} [Field K] {m n : ℕ}
    {p q g : K[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hmn : 2 ≤ m + n) (hg : 2 ≤ g.natDegree) (hgp : g ∣ p) (hgq : g ∣ q) :
    ∃ v w : Fin (m + n) → K, LinearIndependent K ![v, w] ∧
      sylvester p q m n *ᵥ v = 0 ∧ sylvester p q m n *ᵥ w = 0 := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  rcases hgp with ⟨p₁, rfl⟩
  rcases hgq with ⟨q₁, rfl⟩
  refine sylvester_corank_ge_two_of_common_factor hp hq hmn rfl rfl ?_ ?_
  · intro hp₁
    rw [natDegree_mul hg0 hp₁] at hp
    lia
  · intro hq₁
    rw [natDegree_mul hg0 hq₁] at hq
    lia

/-- If `P, Q ∈ (K[X])[X]` evaluated at `a` share a common factor of degree at least `2`,
then `(X - C a) ^ 2` divides `resultant P Q m n`. -/
theorem sq_sub_dvd_resultant_of_common_factor {K : Type*} [Field K] {m n : ℕ}
    (P Q : (K[X])[X]) (a : K) (hmn : 2 ≤ m + n)
    (hP : (P.map (evalRingHom a)).natDegree ≤ m)
    (hQ : (Q.map (evalRingHom a)).natDegree ≤ n)
    {g : K[X]} (hg : 2 ≤ g.natDegree)
    (hgp : g ∣ P.map (evalRingHom a)) (hgq : g ∣ Q.map (evalRingHom a)) :
    (X - C a) ^ 2 ∣ resultant P Q m n := by
  rw [resultant]
  apply sq_sub_dvd_det_of_corank_ge_two (sylvester P Q m n) a
  have hmap : (sylvester P Q m n).map (evalRingHom a) =
      sylvester (P.map (evalRingHom a)) (Q.map (evalRingHom a)) m n := by
    rw [sylvester_map_map]
    rfl
  rw [hmap]
  exact sylvester_corank_ge_two_of_dvd_gcd hP hQ hmn hg hgp hgq

/-! ### Euler Partial Derivatives and Homogeneous Discriminant -/

/-- First Euler partial derivative `∂H/∂v₀` of a dehomogenized polynomial, equal to `P'`. -/
noncomputable def eulerDeriv0 {R : Type*} [CommRing R] (P : R[X]) : R[X] :=
  P.derivative

/-- Second Euler partial derivative `∂H/∂v₁` evaluated at `v₁ = 1`, equal to `d·P - X·P'`. -/
noncomputable def eulerDeriv1 {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) : R[X] :=
  C (d : R) * P - X * P.derivative

/-- Homogeneous discriminant of a formal-degree-`d` polynomial:
`Res(∂H/∂v₀, ∂H/∂v₁; d - 1, d - 1)`. -/
noncomputable def homogDisc {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) : R :=
  resultant (eulerDeriv0 P) (eulerDeriv1 d P) (d - 1) (d - 1)

theorem eulerDeriv0_def {R : Type*} [CommRing R] (P : R[X]) :
    eulerDeriv0 P = P.derivative := by
  unfold eulerDeriv0; rfl

theorem eulerDeriv1_def {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) :
    eulerDeriv1 d P = C (d : R) * P - X * P.derivative := by
  unfold eulerDeriv1; rfl

theorem homogDisc_def {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) :
    homogDisc d P = resultant (eulerDeriv0 P) (eulerDeriv1 d P) (d - 1) (d - 1) := by
  unfold homogDisc; rfl

@[simp]
theorem eulerDeriv0_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : R[X]) :
    eulerDeriv0 (P.map φ) = (eulerDeriv0 P).map φ := by
  simp [eulerDeriv0_def, derivative_map]

@[simp]
theorem eulerDeriv1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ)
    (P : R[X]) :
    eulerDeriv1 d (P.map φ) = (eulerDeriv1 d P).map φ := by
  simp [eulerDeriv1_def, derivative_map]

@[simp]
theorem homogDisc_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ)
    (P : R[X]) :
    homogDisc d (P.map φ) = φ (homogDisc d P) := by
  rw [homogDisc_def, homogDisc_def, eulerDeriv0_map, eulerDeriv1_map, resultant_map_map]

@[simp]
theorem coeff_eulerDeriv0 {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (eulerDeriv0 P).coeff k = P.coeff (k + 1) * (k + 1 : R) := by
  simp [eulerDeriv0_def, coeff_derivative]

@[simp]
theorem coeff_eulerDeriv1 {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) (k : ℕ) :
    (eulerDeriv1 d P).coeff k = ((d : R) - (k : R)) * P.coeff k := by
  rw [eulerDeriv1_def, coeff_sub, coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem natDegree_eulerDeriv0_le {R : Type*} [CommRing R] {d : ℕ} {P : R[X]}
    (hP : P.natDegree ≤ d) : (eulerDeriv0 P).natDegree ≤ d - 1 := by
  rw [eulerDeriv0_def]
  exact (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)

theorem natDegree_eulerDeriv1_le {R : Type*} [CommRing R] {d : ℕ} {P : R[X]}
    (hP : P.natDegree ≤ d) : (eulerDeriv1 d P).natDegree ≤ d - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_eulerDeriv1]
  by_cases hkd : k = d
  · subst hkd; simp
  · have : d < k := by lia
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt this), mul_zero]

theorem natDegree_eulerDeriv1_le_natDegree {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) :
    (eulerDeriv1 d P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_eulerDeriv1, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

private lemma isCoprime_eulerDerivs_iff {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 0 < d)
    (P : K[X]) : IsCoprime (eulerDeriv0 P) (eulerDeriv1 d P) ↔ IsCoprime P P.derivative := by
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨b * C (d : K), a - b * X, ?_⟩
    have : b * C (d : K) * P + (a - b * X) * P.derivative =
        a * eulerDeriv0 P + b * eulerDeriv1 d P := by
      simp only [eulerDeriv0_def, eulerDeriv1_def]
      ring
    rw [this, hab]
  · rintro ⟨a, b, hab⟩
    have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    refine ⟨b + C (d : K)⁻¹ * a * X, C (d : K)⁻¹ * a, ?_⟩
    have : (b + C (d : K)⁻¹ * a * X) * eulerDeriv0 P +
        (C (d : K)⁻¹ * a) * eulerDeriv1 d P = a * P + b * P.derivative := by
      simp only [eulerDeriv0_def, eulerDeriv1_def]
      have hcd : C (d : K)⁻¹ * C (d : K) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
      calc
        (b + C (d : K)⁻¹ * a * X) * P.derivative +
            C (d : K)⁻¹ * a * (C (d : K) * P - X * P.derivative)
            = (C (d : K)⁻¹ * C (d : K)) * (a * P) + b * P.derivative := by ring
        _ = a * P + b * P.derivative := by rw [hcd, one_mul]
    rw [this, hab]

/-- Over a field of characteristic zero, for `2 ≤ d` and `P.natDegree ≤ d`, the homogeneous
discriminant `homogDisc d P` is nonzero if and only if `P` is squarefree and has degree `d`
or `d - 1` (equivalently, no finite multiple root and at most a simple root at `∞`). -/
theorem homogDisc_ne_zero_iff {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 2 ≤ d)
    {P : K[X]} (hP : P.natDegree ≤ d) :
    homogDisc d P ≠ 0 ↔ (P.natDegree = d ∨ P.natDegree = d - 1) ∧ Squarefree P := by
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hd1_nat : d - 1 + 1 = d := by lia
  have hd1_K : ((d - 1 : ℕ) : K) + 1 = (d : K) := by exact_mod_cast hd1_nat
  set f₀ := eulerDeriv0 P
  set f₁ := eulerDeriv1 d P
  have hf₀_le : f₀.natDegree ≤ d - 1 := natDegree_eulerDeriv0_le hP
  have hf₁_le : f₁.natDegree ≤ d - 1 := natDegree_eulerDeriv1_le hP
  have hc₀ : f₀.coeff (d - 1) = P.coeff d * (d : K) := by
    rw [show f₀ = eulerDeriv0 P from rfl, coeff_eulerDeriv0, hd1_nat, hd1_K]
  have hc₁ : f₁.coeff (d - 1) = P.coeff (d - 1) := by
    rw [show f₁ = eulerDeriv1 d P from rfl, coeff_eulerDeriv1]
    have hsub : (d : K) - ((d - 1 : ℕ) : K) = 1 := by rw [← hd1_K]; ring
    rw [hsub, one_mul]
  have hsep : IsCoprime f₀ f₁ ↔ Squarefree P := by
    rw [isCoprime_eulerDerivs_iff (by lia), ← Polynomial.Separable,
      PerfectField.separable_iff_squarefree]
  by_cases hPd : P.coeff d ≠ 0
  · have hdegP : P.natDegree = d := le_antisymm hP (le_natDegree_of_ne_zero hPd)
    have hf₀_c : f₀.coeff (d - 1) ≠ 0 := by rw [hc₀]; exact mul_ne_zero hPd hd0
    have hf₀_deg : f₀.natDegree = d - 1 := le_antisymm hf₀_le (le_natDegree_of_ne_zero hf₀_c)
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf₀_c (by simp [h])
    have hres : homogDisc d P =
        f₀.coeff (d - 1) ^ (d - 1 - f₁.natDegree) * resultant f₀ f₁ f₀.natDegree f₁.natDegree := by
      rw [homogDisc_def]
      have h := resultant_add_right_deg f₀ f₁ (d - 1) f₁.natDegree (d - 1 - f₁.natDegree) le_rfl
      rw [Nat.add_sub_of_le hf₁_le] at h
      rw [h]
      congr 1
      rw [hf₀_deg]
    rw [hres, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hf₀_c), ne_eq,
      resultant_eq_zero_iff, not_and_or, not_not, or_iff_right (not_not.mpr (Or.inl hf₀_ne)),
      hsep]
    simp [hdegP]
  · push Not at hPd
    have hP_le' : P.natDegree ≤ d - 1 := by
      by_cases hEq : P.natDegree = d
      · exfalso
        have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hEq; lia
        exact leadingCoeff_ne_zero.mpr hP0 (by rwa [leadingCoeff, hEq])
      · lia
    by_cases hPd1 : P.coeff (d - 1) ≠ 0
    · have hdegP : P.natDegree = d - 1 := le_antisymm hP_le' (le_natDegree_of_ne_zero hPd1)
      have hf₁_c : f₁.coeff (d - 1) ≠ 0 := by rw [hc₁]; exact hPd1
      have hf₁_deg : f₁.natDegree = d - 1 := le_antisymm hf₁_le (le_natDegree_of_ne_zero hf₁_c)
      have hf₁_ne : f₁ ≠ 0 := fun h ↦ hf₁_c (by simp [h])
      have hres : homogDisc d P =
          (-1) ^ ((d - 1) * (d - 1 - f₀.natDegree)) *
            f₁.coeff (d - 1) ^ (d - 1 - f₀.natDegree) *
            resultant f₀ f₁ f₀.natDegree f₁.natDegree := by
        rw [homogDisc_def]
        have h := resultant_add_left_deg f₀ f₁ f₀.natDegree (d - 1) (d - 1 - f₀.natDegree) le_rfl
        rw [Nat.add_sub_of_le hf₀_le] at h
        rw [h]
        congr 1
        rw [hf₁_deg]
      have hunit : (-1 : K) ^ ((d - 1) * (d - 1 - f₀.natDegree)) *
          f₁.coeff (d - 1) ^ (d - 1 - f₀.natDegree) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hf₁_c)
      rw [hres, mul_ne_zero_iff, and_iff_right hunit, ne_eq, resultant_eq_zero_iff,
        not_and_or, not_not, or_iff_right (not_not.mpr (Or.inr hf₁_ne)), hsep]
      simp [hdegP]
    · push Not at hPd1
      have hf₀_lt : f₀.natDegree < d - 1 := by
        by_cases h0 : f₀ = 0
        · simp [h0]; lia
        · refine lt_of_le_of_ne hf₀_le fun h ↦ ?_
          have := leadingCoeff_ne_zero.mpr h0
          rw [leadingCoeff, h, hc₀, hPd, zero_mul] at this
          exact this rfl
      have hf₁_lt : f₁.natDegree < d - 1 := by
        by_cases h0 : f₁ = 0
        · simp [h0]; lia
        · refine lt_of_le_of_ne hf₁_le fun h ↦ ?_
          have := leadingCoeff_ne_zero.mpr h0
          rw [leadingCoeff, h, hc₁, hPd1] at this
          exact this rfl
      have hdisc0 : homogDisc d P = 0 :=
        resultant_eq_zero_of_lt_lt f₀ f₁ (d - 1) (d - 1) hf₀_lt hf₁_lt
      have hdeg_lt : P.natDegree < d - 1 := by
        by_cases h0 : P = 0
        · simp [h0]; lia
        · refine lt_of_le_of_ne hP_le' fun h ↦ ?_
          have := leadingCoeff_ne_zero.mpr h0
          rw [leadingCoeff, h] at this
          exact this hPd1
      simp only [hdisc0, ne_eq, not_true_eq_false, false_iff, not_and]
      intro hdeg
      exfalso
      lia

/-! ### Part 2: Homogeneous Binary Form Resultant & Discriminant API -/

/-- Evaluation of a homogeneous binary form `H : Fin (d + 1) → R` at `(v₀, v₁)`. -/
def binFormEval {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) (v₀ v₁ : R) : R :=
  ∑ k : Fin (d + 1), H k * v₀ ^ k.1 * v₁ ^ (d - k.1)

/-- Dehomogenization `H(X, 1) ∈ R[X]` of a binary form `H : Fin (d + 1) → R`. -/
noncomputable def toPoly {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) : R[X] :=
  ∑ k : Fin (d + 1), C (H k) * X ^ k.1

/-- Extracting a degree-`D` binary form from a polynomial `f ∈ R[X]`. -/
def polyToBinForm {R : Type*} [CommRing R] (D : ℕ) (f : R[X]) : Fin (D + 1) → R :=
  fun k ↦ f.coeff k.1

/-- Resultant of two homogeneous binary forms `H₁` and `H₂`. -/
noncomputable def binFormRes {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (H₁ : Fin (d₁ + 1) → R) (H₂ : Fin (d₂ + 1) → R) : R :=
  resultant (toPoly H₁) (toPoly H₂) d₁ d₂

/-- Homogeneous discriminant of a degree-`d` binary form `H`. -/
noncomputable def binFormDisc {R : Type*} [CommRing R] (d : ℕ) (H : Fin (d + 1) → R) : R :=
  homogDisc d (toPoly H)

/-- Reversing the variable order `(v₀, v₁) ↦ (v₁, v₀)` in a binary form. -/
def binFormRev {R : Type*} {d : ℕ} (H : Fin (d + 1) → R) : Fin (d + 1) → R :=
  fun k ↦ H k.rev

/-- Projective zero locus of a binary form `H` in `Projectivization K (Fin 2 → K)`. -/
def binFormRoots {K : Type*} [Field K] {d : ℕ} (H : Fin (d + 1) → K) :
    Set (Projectivization K (Fin 2 → K)) :=
  {p | binFormEval H (p.rep 0) (p.rep 1) = 0}

theorem binFormEval_def {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) (v₀ v₁ : R) :
    binFormEval H v₀ v₁ = ∑ k : Fin (d + 1), H k * v₀ ^ k.1 * v₁ ^ (d - k.1) := by
  unfold binFormEval; rfl

theorem toPoly_def {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) :
    toPoly H = ∑ k : Fin (d + 1), C (H k) * X ^ k.1 := by
  unfold toPoly; rfl

@[simp]
theorem polyToBinForm_apply {R : Type*} [CommRing R] (D : ℕ) (f : R[X]) (k : Fin (D + 1)) :
    polyToBinForm D f k = f.coeff k.1 := by
  unfold polyToBinForm; rfl

theorem binFormRes_def {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (H₁ : Fin (d₁ + 1) → R) (H₂ : Fin (d₂ + 1) → R) :
    binFormRes H₁ H₂ = resultant (toPoly H₁) (toPoly H₂) d₁ d₂ := by
  unfold binFormRes; rfl

theorem binFormDisc_def {R : Type*} [CommRing R] (d : ℕ) (H : Fin (d + 1) → R) :
    binFormDisc d H = homogDisc d (toPoly H) := by
  unfold binFormDisc; rfl

@[simp]
theorem binFormRev_apply {R : Type*} {d : ℕ} (H : Fin (d + 1) → R)
    (k : Fin (d + 1)) : binFormRev H k = H k.rev := by
  unfold binFormRev; rfl

@[simp]
theorem mem_binFormRoots {K : Type*} [Field K] {d : ℕ} (H : Fin (d + 1) → K)
    (p : Projectivization K (Fin 2 → K)) :
    p ∈ binFormRoots H ↔ binFormEval H (p.rep 0) (p.rep 1) = 0 := by
  unfold binFormRoots; rfl

@[simp]
theorem coeff_toPoly {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) (k : ℕ) :
    (toPoly H).coeff k = if hk : k < d + 1 then H ⟨k, hk⟩ else 0 := by
  rw [toPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hne
      have hne' : k ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hne']
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : k ≠ b.1 := fun h ↦ hk (h ▸ b.2)
    simp [this]

theorem coeff_toPoly_fin {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R)
    (k : Fin (d + 1)) : (toPoly H).coeff k.1 = H k := by
  simp [k.2]

theorem natDegree_toPoly_le {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) :
    (toPoly H).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_toPoly, dite_eq_right_iff.mpr (fun h ↦ by lia)]

@[simp]
theorem toPoly_polyToBinForm {R : Type*} [CommRing R] {D : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ D) : toPoly (polyToBinForm D f) = f := by
  ext k
  rw [coeff_toPoly]
  split_ifs with hk
  · exact polyToBinForm_apply D f ⟨k, hk⟩
  · exact (coeff_eq_zero_of_natDegree_lt (by lia)).symm

@[simp]
theorem polyToBinForm_toPoly {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) :
    polyToBinForm d (toPoly H) = H := by
  ext k
  rw [polyToBinForm_apply, coeff_toPoly_fin]

theorem toPoly_eq_zero_iff {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) :
    toPoly H = 0 ↔ H = 0 := by
  constructor
  · intro h
    ext k
    have hcoeff := congr_arg (fun f : R[X] ↦ f.coeff k.1) h
    rw [coeff_toPoly_fin, coeff_zero] at hcoeff
    exact hcoeff
  · intro h
    subst h
    simp [toPoly_def]

@[simp]
theorem toPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (H : Fin (d + 1) → R) : (toPoly H).map φ = toPoly (φ ∘ H) := by
  simp [toPoly_def, Polynomial.map_sum]

@[simp]
theorem binFormEval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (H : Fin (d + 1) → R) (v₀ v₁ : R) :
    φ (binFormEval H v₀ v₁) = binFormEval (φ ∘ H) (φ v₀) (φ v₁) := by
  simp [binFormEval_def, map_sum, map_mul, map_pow]

@[simp]
theorem binFormRes_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d₁ d₂ : ℕ}
    (H₁ : Fin (d₁ + 1) → R) (H₂ : Fin (d₂ + 1) → R) :
    φ (binFormRes H₁ H₂) = binFormRes (φ ∘ H₁) (φ ∘ H₂) := by
  rw [binFormRes_def, binFormRes_def, ← toPoly_map, ← toPoly_map, resultant_map_map]

@[simp]
theorem binFormDisc_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (H : Fin (d + 1) → R) :
    φ (binFormDisc d H) = binFormDisc d (φ ∘ H) := by
  rw [binFormDisc_def, binFormDisc_def, ← toPoly_map, homogDisc_map]

theorem binFormEval_smul {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R)
    (c v₀ v₁ : R) : binFormEval H (c * v₀) (c * v₁) = c ^ d * binFormEval H v₀ v₁ := by
  simp only [binFormEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_pow]
  have hpow : c ^ k.1 * c ^ (d - k.1) = c ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)]
  calc
    H k * (c ^ k.1 * v₀ ^ k.1) * (c ^ (d - k.1) * v₁ ^ (d - k.1))
        = (c ^ k.1 * c ^ (d - k.1)) * (H k * v₀ ^ k.1 * v₁ ^ (d - k.1)) := by ring
    _ = c ^ d * (H k * v₀ ^ k.1 * v₁ ^ (d - k.1)) := by rw [hpow]

@[simp]
theorem binFormEval_one {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) (v : R) :
    binFormEval H v 1 = (toPoly H).eval v := by
  rw [binFormEval_def, toPoly_def, ← coe_evalRingHom, map_sum]
  simp [coe_evalRingHom]

@[simp]
theorem binFormEval_one_zero {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) :
    binFormEval H 1 0 = H (Fin.last d) := by
  rw [binFormEval_def, Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro b _ hb
    have hlt : b.1 < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.2) (by
      intro h; exact hb (Fin.ext h))
    have hsub : d - b.1 ≠ 0 := by lia
    simp [zero_pow hsub]
  · simp

theorem binFormEval_rev {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) (v₀ v₁ : R) :
    binFormEval (binFormRev H) v₀ v₁ = binFormEval H v₁ v₀ := by
  rw [binFormEval_def, binFormEval_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  have h1 : k.rev.1 = d - k.1 := by simp [Fin.val_rev]
  have h2 : d - k.rev.1 = k.1 := by rw [h1]; have := k.2; lia
  simp only [binFormRev_apply, Fin.revPerm_apply]
  rw [h2, h1]
  ring

theorem binFormEval_mk_eq_zero_iff {K : Type*} [Field K] {d : ℕ} (H : Fin (d + 1) → K)
    {v : Fin 2 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ binFormRoots H ↔ binFormEval H (v 0) (v 1) = 0 := by
  rw [mem_binFormRoots]
  have hrep : Projectivization.mk K (Projectivization.mk K v hv).rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk K v hv :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ v
    (Projectivization.rep_ne_zero _) hv).mp hrep
  have h0 : (Projectivization.mk K v hv).rep 0 = c.1 * v 0 := by
    have := congr_fun hc 0
    simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using this.symm
  have h1 : (Projectivization.mk K v hv).rep 1 = c.1 * v 1 := by
    have := congr_fun hc 1
    simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using this.symm
  rw [h0, h1, binFormEval_smul, mul_eq_zero, or_iff_right (pow_ne_zero d c.ne_zero)]

/-- If `binFormRes H₁ H₂ ≠ 0` (with at least one positive degree), then `H₁` and `H₂` have no
common nonzero root. -/
theorem binFormRes_ne_zero_implies_no_common_root {K : Type*} [Field K] {d₁ d₂ : ℕ}
    (hdeg : d₁ ≠ 0 ∨ d₂ ≠ 0) (H₁ : Fin (d₁ + 1) → K) (H₂ : Fin (d₂ + 1) → K)
    (hres : binFormRes H₁ H₂ ≠ 0) :
    ∀ v₀ v₁ : K, (v₀ ≠ 0 ∨ v₁ ≠ 0) → ¬ (binFormEval H₁ v₀ v₁ = 0 ∧ binFormEval H₂ v₀ v₁ = 0) := by
  intro v₀ v₁ hne ⟨h1, h2⟩
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    have hv₀ : v₀ ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    have h1' : binFormEval H₁ 1 0 = 0 := by
      have := binFormEval_smul H₁ v₀ 1 0
      rw [mul_one, mul_zero, h1] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero d₁ hv₀)
    have h2' : binFormEval H₂ 1 0 = 0 := by
      have := binFormEval_smul H₂ v₀ 1 0
      rw [mul_one, mul_zero, h2] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero d₂ hv₀)
    rw [binFormEval_one_zero] at h1' h2'
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      have hd₂ : d₂ ≠ 0 := hdeg.resolve_left (not_not.mpr rfl)
      have hH₁0 : toPoly H₁ = 0 := by
        rw [toPoly_eq_zero_iff]; ext k; fin_cases k; exact h1'
      simp [binFormRes_def, hH₁0, zero_pow hd₂] at hres
    · by_cases hd₂ : d₂ = 0
      · subst hd₂
        have hH₂0 : toPoly H₂ = 0 := by
          rw [toPoly_eq_zero_iff]; ext k; fin_cases k; exact h2'
        simp [binFormRes_def, hH₂0, zero_pow hd₁] at hres
      · have hlt₁ : (toPoly H₁).natDegree < d₁ := by
          by_cases h0 : toPoly H₁ = 0
          · simp [h0]; lia
          · refine lt_of_le_of_ne (natDegree_toPoly_le H₁) fun h ↦ ?_
            have := leadingCoeff_ne_zero.mpr h0
            have hcoeff : (toPoly H₁).coeff d₁ = H₁ (Fin.last d₁) :=
              coeff_toPoly_fin H₁ (Fin.last d₁)
            rw [leadingCoeff, h, hcoeff] at this
            exact this h1'
        have hlt₂ : (toPoly H₂).natDegree < d₂ := by
          by_cases h0 : toPoly H₂ = 0
          · simp [h0]; lia
          · refine lt_of_le_of_ne (natDegree_toPoly_le H₂) fun h ↦ ?_
            have := leadingCoeff_ne_zero.mpr h0
            have hcoeff : (toPoly H₂).coeff d₂ = H₂ (Fin.last d₂) :=
              coeff_toPoly_fin H₂ (Fin.last d₂)
            rw [leadingCoeff, h, hcoeff] at this
            exact this h2'
        exact hres (resultant_eq_zero_of_lt_lt _ _ _ _ hlt₁ hlt₂)
  · let r := v₀ / v₁
    have h1' : (toPoly H₁).eval r = 0 := by
      have := binFormEval_smul H₁ v₁ r 1
      rw [mul_div_cancel₀ _ hv₁, mul_one, h1, binFormEval_one] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero d₁ hv₁)
    have h2' : (toPoly H₂).eval r = 0 := by
      have := binFormEval_smul H₂ v₁ r 1
      rw [mul_div_cancel₀ _ hv₁, mul_one, h2, binFormEval_one] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero d₂ hv₁)
    obtain ⟨p, q, _, _, hpq⟩ := exists_mul_add_mul_eq_C_resultant
      (toPoly H₁) (toPoly H₂) (natDegree_toPoly_le H₁) (natDegree_toPoly_le H₂) hdeg
    have heval := congr_arg (eval r) hpq
    simp only [eval_add, eval_mul, h1', h2', zero_mul, add_zero, eval_C] at heval
    exact hres heval.symm

end

end Papers.arxiv_2503_10182
