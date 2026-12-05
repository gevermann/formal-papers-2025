module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.MooreDegrees

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Separability, Squarefreeness, Coprimality, and Non-Zero-Sum Extension

This module formalizes Bullets 5–6 of Section 3 (eq. `\eqref{3.3}`) and Lemma 3.2
from Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary
Multiplicative Inverse Function"* (`arXiv:2504.21805`):

1. **Formal derivative in $X_0$ (`derivative_finSuccEquiv_deltaSkipSpec`)**:
   $\frac{\partial}{\partial X_0} \Delta_1(X_0, \dots, X_m, u_0, \dots, u_{l-1}) =
   \Delta(X_1, \dots, X_m, u_0, \dots, u_{l-1})^4$.
2. **Squarefreeness and coprimality (Section 3, Bullets 5–6, eq. `\eqref{3.3}`)**:
   `squarefree_deltaSkipSpec`, `squarefree_fklPoly`, and `isRelPrime_fklPoly_deltaSpec` over
   arbitrary field extensions $K / \mathbb{F}_2$.
3. **Non-zero-sum basis extension (Lemma 3.2, `lemma_3_2`)**:
   extending $u_0, \dots, u_{l-1} \in K$ ($l \le \dim_{\mathbb{F}_2} K - 2$) to a basis
   $u_0, \dots, u_l$ of an $(l + 1)$-dimensional non zero-sum subspace of $K$.

## Main declarations

* `Papers.arxiv_2504_21805.derivative_finSuccEquiv_deltaSkipSpec`
* `Papers.arxiv_2504_21805.squarefree_deltaSkipSpec`
* `Papers.arxiv_2504_21805.squarefree_fklPoly`
* `Papers.arxiv_2504_21805.isRelPrime_fklPoly_deltaSpec`
* `Papers.arxiv_2504_21805.lemma_3_2`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 3, Bullets 5–6, eq. `\eqref{3.3}`, and Lemma 3.2:
    `derivative_finSuccEquiv_deltaSkipSpec`, `squarefree_deltaSkipSpec`, `squarefree_fklPoly`,
    `isRelPrime_fklPoly_deltaSpec`, `lemma_3_2`.

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2504_21805

private lemma val_succAbove_one {n : ℕ} (hn : 1 ≤ n) (q : Fin n) :
    ((⟨1, Nat.succ_le_succ hn⟩ : Fin (n + 1)).succAbove q : ℕ) =
      if (q : ℕ) = 0 then 0 else (q : ℕ) + 1 := by
  let p : Fin (n + 1) := ⟨1, Nat.succ_le_succ hn⟩
  by_cases hq : (q : ℕ) = 0
  · rw [ite_eq_left hq]
    have hlt : q.castSucc < p := by
      change (q : ℕ) < 1
      omega
    rw [Fin.succAbove_of_castSucc_lt p q hlt]
    exact hq
  · rw [ite_eq_right hq]
    have hle : p ≤ q.castSucc := by
      change 1 ≤ (q : ℕ)
      omega
    rw [Fin.succAbove_of_le_castSucc p q hle]
    rfl

private noncomputable def charTwoPowFourRingHom (R : Type*) [CommRing R] [CharP R 2] :
    R →+* R where
  toFun := fun x ↦ x ^ 4
  map_one' := one_pow 4
  map_mul' := fun x y ↦ mul_pow x y 4
  map_zero' := zero_pow (by decide)
  map_add' := fun x y ↦ by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    calc
      (x + y) ^ 4 = x ^ 4 + 2 * (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) + y ^ 4 := by
        ring
      _ = x ^ 4 + y ^ 4 := by rw [h2, zero_mul, add_zero]

/-- Formal derivative in $X_0$ of $\Delta_1(X_0, \dots, X_m, u_0, \dots, u_{l-1})$:
$\partial_{X_0} \Delta_1(X_0, \dots, X_m, u) = \Delta(X_1, \dots, X_m, u)^4$. -/
theorem derivative_finSuccEquiv_deltaSkipSpec {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (m l : ℕ) (u : Fin l → K) :
    let idx₁ : Fin (m + 1 + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
    (finSuccEquiv K m (deltaSkipSpec (m + 1) l idx₁ u)).derivative =
      Polynomial.C ((deltaSpec m l u) ^ 4) := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  intro idx₁
  set R₀ := MvPolynomial (Fin m) K
  set e := finSuccEquiv K m
  let eRe : Fin (m + 1 + l) ≃ Fin ((m + l) + 1) := finCongr (Nat.add_right_comm m 1 l)
  let M : Matrix (Fin ((m + l) + 1)) (Fin ((m + l) + 1)) (Polynomial R₀) :=
    Matrix.of fun (r c : Fin ((m + l) + 1)) ↦
      e (specAlgHom (m + 1) l u (X (eRe.symm c) ^ (2 ^ (idx₁.succAbove (eRe.symm r) : ℕ))))
  have hdet_eq : e (deltaSkipSpec (m + 1) l idx₁ u) = M.det := by
    have hM :
        M =
          (e.toRingEquiv.toRingHom.comp (specAlgHom (m + 1) l u).toRingHom).mapMatrix
            ((Matrix.of fun (r j : Fin (m + 1 + l)) ↦
              (X j : MvPolynomial (Fin (m + 1 + l)) (ZMod 2)) ^
                (2 ^ (idx₁.succAbove r : ℕ))).reindex eRe eRe) := by
      refine Matrix.ext fun r c ↦ ?_
      rfl
    rw [hM, ← RingHom.map_det, Matrix.det_reindex_self, RingHom.comp_apply,
      deltaSkipSpec_def, mooreDeltaSkip_def]
    rfl
  have hcol0 : ∀ r : Fin ((m + l) + 1),
      M r 0 = Polynomial.X ^ (2 ^ (idx₁.succAbove (eRe.symm r) : ℕ)) := fun r ↦ by
    have h0 : eRe.symm (0 : Fin ((m + l) + 1)) = Fin.castAdd l (0 : Fin (m + 1)) := Fin.ext rfl
    dsimp only [M]
    rw [Matrix.of_apply, h0, map_pow, map_pow, specAlgHom_X_castAdd]
    dsimp only [e]
    rw [finSuccEquiv_X_zero]
  have hcol_succ : ∀ (r : Fin ((m + l) + 1)) (c' : Fin (m + l)),
      M r c'.succ =
        Polynomial.C (specAlgHom m l u (X c' ^ (2 ^ (idx₁.succAbove (eRe.symm r) : ℕ)))) :=
    fun r c' ↦ by
      dsimp only [M]
      rw [Matrix.of_apply, map_pow, map_pow]
      rw [map_pow (specAlgHom m l u), Polynomial.C_pow]
      congr 1
      rcases lt_or_ge (c' : ℕ) m with hcm | hcm
      · have hc1 : eRe.symm c'.succ = Fin.castAdd l (⟨(c' : ℕ), hcm⟩ : Fin m).succ :=
          Fin.ext rfl
        have hc2 : c' = Fin.castAdd l ⟨(c' : ℕ), hcm⟩ := Fin.ext rfl
        rw [hc1, specAlgHom_X_castAdd, finSuccEquiv_X_succ]
        conv_rhs => rw [hc2, specAlgHom_X_castAdd]
      · obtain ⟨s, hs⟩ : ∃ s : Fin l, (c' : ℕ) = m + (s : ℕ) :=
          ⟨⟨(c' : ℕ) - m, by omega⟩, by simp; omega⟩
        have hc1 : eRe.symm c'.succ = Fin.natAdd (m + 1) s :=
          Fin.ext (by simp [eRe, hs]; omega)
        have hc2 : c' = Fin.natAdd m s := Fin.ext (by simp [hs])
        rw [hc1, specAlgHom_X_natAdd]
        conv_rhs => rw [hc2, specAlgHom_X_natAdd]
        rw [← MvPolynomial.algebraMap_eq, e.commutes,
          IsScalarTower.algebraMap_apply K R₀ (Polynomial R₀),
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  rw [hdet_eq, Matrix.det_succ_column M 0, Fin.sum_univ_succ]
  have h0_term :
      ((-1 : Polynomial R₀) ^ ((0 : Fin ((m + l) + 1)) + (0 : Fin ((m + l) + 1)) : ℕ) * M 0 0 *
          (M.submatrix (0 : Fin ((m + l) + 1)).succAbove
            (0 : Fin ((m + l) + 1)).succAbove).det) =
        Polynomial.C ((deltaSpec m l u) ^ 4) * Polynomial.X := by
    have hsign0 :
        (-1 : Polynomial R₀) ^ ((0 : Fin ((m + l) + 1)) + (0 : Fin ((m + l) + 1)) : ℕ) = 1 := by
      simp
    have hidx0 : (idx₁.succAbove (eRe.symm (0 : Fin ((m + l) + 1))) : ℕ) = 0 := by
      rw [val_succAbove_one (by omega)]
      simp [eRe]
    have hM00 : M 0 0 = Polynomial.X := by
      rw [hcol0, hidx0, pow_zero, pow_one]
    have hsub0 :
        (M.submatrix (0 : Fin ((m + l) + 1)).succAbove
            (0 : Fin ((m + l) + 1)).succAbove).det =
          Polynomial.C ((deltaSpec m l u) ^ 4) := by
      let f4 := charTwoPowFourRingHom R₀
      have hmat :
          M.submatrix (0 : Fin ((m + l) + 1)).succAbove (0 : Fin ((m + l) + 1)).succAbove =
            (Polynomial.C.comp f4).mapMatrix
              (Matrix.of fun r' c' : Fin (m + l) ↦ specAlgHom m l u (X c' ^ (2 ^ (r' : ℕ)))) := by
        refine Matrix.ext fun r' c' ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hcol_succ, RingHom.mapMatrix_apply,
          Matrix.map_apply, RingHom.comp_apply, Matrix.of_apply, f4, charTwoPowFourRingHom]
        congr 1
        have hne0 : (eRe.symm r'.succ : ℕ) ≠ 0 := by
          simp [eRe]
        have hidx_succ : (idx₁.succAbove (eRe.symm r'.succ) : ℕ) = (r' : ℕ) + 2 := by
          rw [val_succAbove_one (by omega), ite_eq_right hne0]
          simp [eRe]
        rw [hidx_succ, pow_add, pow_mul, map_pow]
        norm_num
      rw [hmat, ← RingHom.map_det (Polynomial.C.comp f4), RingHom.comp_apply]
      change Polynomial.C
        ((Matrix.of fun r' c' : Fin (m + l) ↦
          specAlgHom m l u (X c' ^ (2 ^ (r' : ℕ)))).det ^ 4) = _
      congr 2
      rw [deltaSpec_def, mooreDelta_def, MvPolynomial.mooreDetPoly_def,
        Matrix.frobeniusMooreDet_def, ← AlgHom.coe_toRingHom (specAlgHom m l u),
        RingHom.map_det]
      congr 1
    rw [hsign0, one_mul, hM00, hsub0, mul_comm]
  have hsucc_deriv : ∀ r' : Fin (m + l),
      ((-1 : Polynomial R₀) ^ ((r'.succ : Fin ((m + l) + 1)) + (0 : Fin ((m + l) + 1)) : ℕ) *
          M r'.succ 0 *
          (M.submatrix r'.succ.succAbove (0 : Fin ((m + l) + 1)).succAbove).det).derivative = 0 :=
    fun r' ↦ by
      have hsign :
          (-1 : Polynomial R₀) ^ ((r'.succ : Fin ((m + l) + 1)) + (0 : Fin ((m + l) + 1)) : ℕ) =
            1 := by
        rw [CharTwo.neg_eq, one_pow]
      have hsubC : ∃ d : R₀,
          (M.submatrix r'.succ.succAbove (0 : Fin ((m + l) + 1)).succAbove).det =
            Polynomial.C d := by
        refine ⟨(Matrix.of fun a b : Fin (m + l) ↦
          specAlgHom m l u
            (X b ^ (2 ^ (idx₁.succAbove (eRe.symm (r'.succ.succAbove a)) : ℕ)))).det, ?_⟩
        rw [RingHom.map_det Polynomial.C]
        congr 1
        refine Matrix.ext fun a b ↦ ?_
        simp [hcol_succ]
      obtain ⟨d, hd⟩ := hsubC
      have hne0 : (eRe.symm r'.succ : ℕ) ≠ 0 := by
        simp [eRe]
      have hidx : (idx₁.succAbove (eRe.symm r'.succ) : ℕ) = (r' : ℕ) + 2 := by
        rw [val_succAbove_one (by omega), ite_eq_right hne0]
        simp [eRe]
      rw [hsign, one_mul, hcol0, hidx, hd, mul_comm, Polynomial.derivative_C_mul_X_pow]
      have : CharP R₀ 2 := charP_of_injective_ringHom (RingHom.injective C) 2
      have h2 : (2 : R₀) = 0 := by simpa using CharP.cast_eq_zero R₀ 2
      have hchar : ((2 ^ ((r' : ℕ) + 2) : ℕ) : R₀) = 0 := by
        simp [h2]
      rw [hchar, mul_zero, map_zero, zero_mul]
  rw [h0_term, Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_sum,
    Finset.sum_eq_zero (fun r' _ ↦ hsucc_deriv r'), add_zero]

/-- **Section 3, Bullet 5 ($\Delta_1$ squarefreeness)**: over any field $K$ of characteristic $2$
(finite or infinite), if $u_0, \dots, u_{l-1} \in K$ are linearly independent over $\mathbb{F}_2$
and $k \ge 1$, then $\Delta_1(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$ is square-free in
$K[X_0, \dots, X_{k-1}]$. -/
theorem squarefree_deltaSkipSpec {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (l : ℕ) {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u) :
    Squarefree (deltaSkipSpec k l ⟨1, Nat.succ_le_succ (by omega)⟩ u) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  let idx₁ : Fin (m + 1 + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
  set P := deltaSkipSpec (m + 1) l idx₁ u
  have hΔ_ne : deltaSpec m l u ≠ 0 := (totalDegree_deltaSpec m l hu).1
  have hderiv : (finSuccEquiv K m P).derivative = Polynomial.C ((deltaSpec m l u) ^ 4) :=
    derivative_finSuccEquiv_deltaSkipSpec m l u
  have hderiv_ne : (finSuccEquiv K m P).derivative ≠ 0 := by
    rw [hderiv]
    exact Polynomial.C_ne_zero.mpr (pow_ne_zero 4 hΔ_ne)
  have hP_ne : P ≠ 0 := fun h0 ↦ hderiv_ne (by rw [h0, map_zero, Polynomial.derivative_zero])
  intro g hg
  have hg_ne : g ≠ 0 := fun h0 ↦ hP_ne (zero_dvd_iff.mp (by simpa [h0] using hg))
  suffices hdeg0 : g.totalDegree = 0 by
    rw [totalDegree_eq_zero_iff_eq_C] at hdeg0
    have hc_ne : g.coeff 0 ≠ 0 := fun hc0 ↦ hg_ne (by rw [hdeg0, hc0, map_zero])
    rw [hdeg0]
    exact IsUnit.map C hc_ne.isUnit
  by_contra hpos
  have hdeg_pos : 0 < g.totalDegree := Nat.pos_of_ne_zero hpos
  have hex_j : ∃ j : Fin (m + 1), 0 < g.degreeOf j := by
    by_contra! hall
    have hsum0 : ∀ d ∈ g.support, ∑ j : Fin (m + 1), d j = 0 := fun d hd ↦
      Finset.sum_eq_zero fun j _ ↦
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf j hd).trans (hall j))
    have hle0 : g.totalDegree ≤ 0 := by
      rw [totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact le_of_eq (hsum0 d hd)
    omega
  obtain ⟨j, hj⟩ := hex_j
  let σ := Equiv.swap (0 : Fin (m + 1)) j
  have hP_sym : rename σ P = P := rename_deltaSkipSpec (m + 1) l idx₁ u σ
  obtain ⟨h, hP_eq⟩ := hg
  have hP_eq' : P = (rename σ g) * (rename σ g) * (rename σ h) := by
    rw [← hP_sym, hP_eq, map_mul, map_mul]
  let e := finSuccEquiv K m
  let G := e (rename σ g)
  let H := e (rename σ h)
  have heP : e P = G ^ 2 * H := by
    rw [hP_eq', map_mul, map_mul, sq]
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  have hderiv_dvd : G ^ 2 ∣ (e P).derivative := by
    rw [heP, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have h2R : (2 : MvPolynomial (Fin m) K) = 0 := by
      have : CharP (MvPolynomial (Fin m) K) 2 :=
        charP_of_injective_ringHom (RingHom.injective C) 2
      exact CharP.cast_eq_zero _ 2
    rw [Nat.cast_ofNat, h2R, map_zero, zero_mul, zero_mul, zero_mul, zero_add]
    exact dvd_mul_right _ _
  rw [hderiv] at hderiv_dvd
  have hG_ne : G ≠ 0 := fun h0 ↦ hderiv_ne (by
    rw [hderiv]
    exact zero_dvd_iff.mp (by simpa [h0] using hderiv_dvd))
  have hdeg_le : (G ^ 2).natDegree ≤ 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hderiv_dvd
      (Polynomial.C_ne_zero.mpr (pow_ne_zero 4 hΔ_ne))
    simpa using hle
  rw [Polynomial.natDegree_pow] at hdeg_le
  have hG_deg : G.natDegree = 0 := by omega
  have hdeg0' : (rename σ g).degreeOf 0 = 0 := by
    rw [← natDegree_finSuccEquiv]
    exact hG_deg
  have hdeg_eq : (rename σ g).degreeOf 0 = g.degreeOf j := by
    have h0 : (0 : Fin (m + 1)) = σ j := (Equiv.swap_apply_right 0 j).symm
    rw [h0, degreeOf_rename_of_injective (Equiv.injective σ)]
  omega

/-- **Section 3, Bullet 5 ($F_{k, l}$ squarefreeness)**: over any field $K$ of characteristic $2$
(finite or infinite), if $u_0, \dots, u_{l-1} \in K$ are linearly independent over $\mathbb{F}_2$
and $k \ge 1$, then $F_{k, l}(X_0, \dots, X_{k-1})$ is square-free in $K[X_0, \dots, X_{k-1}]$. -/
theorem squarefree_fklPoly {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (l : ℕ) {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u) :
    Squarefree (fklPoly k l hk u) := by
  have hsq := squarefree_deltaSkipSpec hk l hu
  rw [deltaSkipSpec_one_eq k l hk u] at hsq
  exact hsq.of_mul_right

/-- **Section 3, Bullet 6 (eq. `\eqref{3.3}`)**: over any field $K$ of characteristic $2$ (finite
or infinite), if $u_0, \dots, u_{l-1} \in K$ are linearly independent over $\mathbb{F}_2$ and
$k \ge 1$, then $F_{k, l}$ and $\Delta(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$ are relatively
prime in $K[X_0, \dots, X_{k-1}]$. -/
theorem isRelPrime_fklPoly_deltaSpec {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (l : ℕ) {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u) :
    _root_.IsRelPrime (fklPoly k l hk u) (deltaSpec k l u) := by
  have hsq := squarefree_deltaSkipSpec hk l hu
  rw [deltaSkipSpec_one_eq k l hk u] at hsq
  intro d hdF hdΔ
  exact hsq d (mul_dvd_mul hdΔ hdF)

/-- **Lemma 3.2**: if $u_0, \dots, u_{l-1} \in K$ are linearly independent over
$\mathbb{F}_2$ and $l \le \dim_{\mathbb{F}_2} K - 2$, then there exists $u_l \in K$ such that
$u_0, \dots, u_l$ is a basis of an $(l + 1)$-dimensional non zero-sum subspace of $K$. -/
theorem lemma_3_2 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {l : ℕ} (hl : l ≤ Module.finrank (ZMod 2) K - 2)
    {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u) :
    ∃ x : K,
      LinearIndependent (ZMod 2) (Fin.cons x u) ∧
        ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range (Fin.cons x u))) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let idx₁ : Fin (1 + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
  let Q : MvPolynomial (Fin 1) K := deltaSkipSpec 1 l idx₁ u
  let P : Polynomial K := (uniqueAlgEquiv K (Fin 1)) Q
  have hP_ne : P ≠ 0 := by
    have hΔ_ne : deltaSpec 0 l u ≠ 0 := (totalDegree_deltaSpec 0 l hu).1
    have hderiv := derivative_finSuccEquiv_deltaSkipSpec 0 l u
    have hderiv_ne : (finSuccEquiv K 0 Q).derivative ≠ 0 := by
      rw [hderiv]
      exact Polynomial.C_ne_zero.mpr (pow_ne_zero 4 hΔ_ne)
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hderiv_ne (by rw [h0, map_zero, Polynomial.derivative_zero])
    exact (uniqueAlgEquiv K (Fin 1)).map_ne_zero_iff.mpr hQ_ne
  have hP_deg_le : P.natDegree ≤ Q.degreeOf 0 := by
    rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    rw [Nat.cast_lt] at hm
    rw [coeff_uniqueAlgEquiv]
    exact notMem_support_iff.mp (notMem_support_of_degreeOf_lt 0 (by simpa using hm))
  have hQ_deg_le : Q.degreeOf 0 ≤ 2 ^ (1 + l) := degreeOf_deltaSkipSpec_le 1 l idx₁ u 0
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K),
      Nat.card_zmod]
  have hlt_card : P.natDegree < Fintype.card K := by
    rcases le_or_gt (Module.finrank (ZMod 2) K) 1 with hdim1 | hdim2
    · have hl0 : l = 0 := by omega
      subst hl0
      have hQ0 : Q = X 0 := by
        rw [show Q = deltaSkipSpec 1 0 idx₁ u from rfl, deltaSkipSpec_eq_det, Matrix.det_fin_one]
        have hidx_val : (idx₁.succAbove (0 : Fin 1) : ℕ) = 0 := by
          rw [val_succAbove_one (by decide)]
          rfl
        rw [deltaSkipMatrix_apply, hidx_val, pow_zero]
        change Fin.addCases (fun j : Fin 1 ↦ (X j : MvPolynomial (Fin 1) K) ^ 1)
          (fun s : Fin 0 ↦ C (u s ^ 1)) (Fin.castAdd 0 (0 : Fin 1)) = X 0
        rw [Fin.addCases_left, pow_one]
      have hP_deg1 : P.natDegree ≤ 1 := by
        simp [P, hQ0]
      have hdim_pos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
      have hdim_eq1 : Module.finrank (ZMod 2) K = 1 := by omega
      rw [hcardK, hdim_eq1, pow_one]
      omega
    · have hlt_exp : 1 + l < Module.finrank (ZMod 2) K := by omega
      have hpow_lt : 2 ^ (1 + l) < 2 ^ Module.finrank (ZMod 2) K :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_exp
      omega
  have hroots_lt : P.roots.toFinset.card < (Finset.univ : Finset K).card := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ < Fintype.card K := hlt_card
      _ = (Finset.univ : Finset K).card := (Finset.card_univ).symm
  have hdiff_ne : (Finset.univ \ P.roots.toFinset).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega)
  obtain ⟨x, hx⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Multiset.mem_toFinset,
    Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def] at hx
  refine ⟨x, ?_⟩
  let v : Fin (1 + l) → K := Fin.append (fun _ : Fin 1 ↦ x) u
  have hv_nz :
      LinearIndependent (ZMod 2) v ∧
        ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range v)) := by
    rw [nonZeroSumBasis_iff_aeval_mooreDeltaSkip_ne_zero (by omega) v, ← eval_specAlgHom 1 l u,
      ← deltaSkipSpec_def 1 l idx₁ u]
    have heval : eval (fun _ : Fin 1 ↦ x) Q = P.eval x := by
      change eval₂ (RingHom.id K) (fun _ : Fin 1 ↦ x) Q =
        Polynomial.eval₂ (RingHom.id K) x ((uniqueAlgEquiv K (Fin 1)) Q)
      exact (eval₂_uniqueAlgEquiv (R := K) (S := K) (σ := Fin 1) (f := Q) (φ := RingHom.id K)
        (a := fun _ : Fin 1 ↦ x)).symm
    change eval (fun _ : Fin 1 ↦ x) Q ≠ 0
    rw [heval]
    exact hx.2
  let eAdd : Fin (1 + l) ≃ Fin (l + 1) := finCongr (Nat.add_comm 1 l)
  have hcomp : Fin.cons x u ∘ eAdd = v := funext fun i ↦ by
    have hi_lt := i.is_lt
    by_cases h : (i : ℕ) = 0
    · have hi0 : i = Fin.castAdd l (0 : Fin 1) := Fin.ext h
      have hei0 : eAdd i = 0 := Fin.ext h
      rw [Function.comp_apply, hei0, Fin.cons_zero, hi0]
      simp [v]
    · obtain ⟨j, hj⟩ : ∃ j : Fin l, (i : ℕ) = (j : ℕ) + 1 := by
        refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_⟩
        dsimp
        omega
      have hi1 : i = Fin.natAdd 1 j := Fin.ext (by simp [hj, Nat.add_comm])
      have hei1 : eAdd i = j.succ := Fin.ext (by simp [eAdd, hj])
      rw [Function.comp_apply, hei1, Fin.cons_succ, hi1]
      simp [v]
  exact ⟨(linearIndependent_equiv eAdd).mp (by simpa [hcomp] using hv_nz.1),
    by rw [← eAdd.surjective.range_comp (Fin.cons x u), hcomp]; exact hv_nz.2⟩

end Papers.arxiv_2504_21805
