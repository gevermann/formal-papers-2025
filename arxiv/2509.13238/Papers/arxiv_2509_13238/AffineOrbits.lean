module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.ROABP
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Affine `GL_n` Orbits and Monomial-Matrix Invariance of ROABP Width

This module formalizes invertible affine variable substitutions `f(Ax + b)`, the affine
`GL_n` orbit of width-`w` ROABPs (`intro.tex:55, 69-72`), the characterization of monomial
matrices in `GL_n(F)` (`hardness.tex:78, 158`), and invariance of optimal ROABP width under
monomial-affine transformations (`hardness.tex:80-81`).

## Main definitions

* `Papers.arxiv_2509_13238.affineSubst`: the `F`-algebra endomorphism `f ↦ f(Ax + b)`.
* `Papers.arxiv_2509_13238.InROABPOrbit`: membership in the affine `GL_n` orbit of width-`w`
  ROABPs.
* `Papers.arxiv_2509_13238.IsMonomialMatrix`: matrices factoring as a nonzero diagonal matrix
  times a permutation matrix.

## Main results

* `Papers.arxiv_2509_13238.affineSubst_injective`, `affineSubst_ne_zero`: invertibility of
  affine substitutions for `A ∈ GL_n(F)`.
* `Papers.arxiv_2509_13238.isMonomialMatrix_iff_forall_row_le_one`,
  `exists_row_two_ne_zero_of_not_isMonomialMatrix`: non-monomial matrices in `GL_n(F)` have a
  row with at least two nonzero entries.
* `Papers.arxiv_2509_13238.ROABP.comp_monomial_affine`, `roWidth_affineSubst_monomial`:
  monomial-affine transformations preserve ROABP width (shifting the variable order by `π`).
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2509_13238

open Finset MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The affine variable substitution `f(A x + b)` sending each variable `X i` to
`∑ j, A i j * X j + b i` (`intro.tex:55`). -/
noncomputable def affineSubst (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun i => (∑ j : Fin n, C (A i j) * X j) + C (b i)

@[simp]
theorem affineSubst_X (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (i : Fin n) :
    affineSubst A b (X i) = (∑ j : Fin n, C (A i j) * X j) + C (b i) := by
  simp [affineSubst]

theorem affineSubst_C (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (c : F) :
    affineSubst A b (C c) = C c := by
  simp [affineSubst]

theorem affineSubst_one_zero :
    affineSubst (1 : Matrix (Fin n) (Fin n) F) (0 : Fin n → F) = AlgHom.id F _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [affineSubst, Matrix.one_apply]

theorem affineSubst_comp (A B : Matrix (Fin n) (Fin n) F) (a b : Fin n → F) :
    (affineSubst B b).comp (affineSubst A a) =
      affineSubst (A * B) (A *ᵥ b + a) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, affineSubst_X, affineSubst_C, map_add, map_sum, map_mul]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Pi.add_apply, map_add, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 :
      (∑ x : Fin n, ∑ j : Fin n, C (A i j) * (C (B j x) * X x)) =
        ∑ x : Fin n, ∑ j : Fin n, C (A i j) * C (B j x) * X x :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, add_assoc]

/-- Invertible affine substitutions are injective algebra endomorphisms. -/
theorem affineSubst_injective (A : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n → F) :
    Function.Injective (affineSubst (A : Matrix (Fin n) (Fin n) F) b) := by
  let invA : Matrix (Fin n) (Fin n) F := (A⁻¹ : Matrix.GeneralLinearGroup (Fin n) F)
  have hcomp : (affineSubst invA (-(invA *ᵥ b))).comp (affineSubst (A : Matrix _ _ F) b) =
      AlgHom.id F _ := by
    rw [affineSubst_comp]
    have hmul : (A : Matrix (Fin n) (Fin n) F) * invA = 1 := by
      change (A * A⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).val = 1
      simp
    have hvec : (A : Matrix (Fin n) (Fin n) F) *ᵥ (-(invA *ᵥ b)) + b = 0 := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, neg_add_cancel]
    rw [hmul, hvec, affineSubst_one_zero]
  exact Function.LeftInverse.injective fun f => by
    simpa [AlgHom.comp_apply] using AlgHom.congr_fun hcomp f

theorem affineSubst_ne_zero (A : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n → F)
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    affineSubst (A : Matrix (Fin n) (Fin n) F) b f ≠ 0 := by
  intro h
  exact hf (affineSubst_injective A b (by simpa using h))

/-- A polynomial `f` is in the **affine `GL_n` orbit** of width-`w` ROABPs if there exist
`A ∈ GL_n(F)` and `b ∈ F^n` such that `f(Ax + b)` has an ROABP of width at most `w`
(`intro.tex:55, 69-72`). -/
def InROABPOrbit (w : ℕ) (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ (A : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n → F) (R : ROABP F n),
    R.evalPoly = affineSubst (A : Matrix (Fin n) (Fin n) F) b f ∧ R.width ≤ w

theorem inROABPOrbit_iff {w : ℕ} {f : MvPolynomial (Fin n) F} :
    InROABPOrbit w f ↔
      ∃ (A : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n → F) (R : ROABP F n),
        R.evalPoly = affineSubst (A : Matrix (Fin n) (Fin n) F) b f ∧ R.width ≤ w := by
  rfl

/-- A matrix `A` is a **monomial matrix** (a product of a diagonal matrix with nonzero diagonal
entries and a permutation matrix). -/
def IsMonomialMatrix (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (d : Fin n → F), (∀ i, d i ≠ 0) ∧
    A = Matrix.diagonal d * π.permMatrix F

private theorem permMatrix_apply_eq (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (π.permMatrix F) i j = if π i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- A matrix `A ∈ GL_n(F)` is a monomial matrix if and only if every row has at most one
nonzero entry. -/
theorem isMonomialMatrix_iff_forall_row_le_one (A : Matrix.GeneralLinearGroup (Fin n) F) :
    IsMonomialMatrix (A : Matrix (Fin n) (Fin n) F) ↔
      ∀ i : Fin n, ∀ j₁ j₂ : Fin n, A.val i j₁ ≠ 0 → A.val i j₂ ≠ 0 → j₁ = j₂ := by
  constructor
  · rintro ⟨π, d, -, hA⟩ i j₁ j₂ h1 h2
    rw [hA] at h1 h2
    simp only [Matrix.diagonal_mul, permMatrix_apply_eq] at h1 h2
    have e1 : π i = j₁ := by
      by_contra hne; exact h1 (by simp [hne])
    have e2 : π i = j₂ := by
      by_contra hne; exact h2 (by simp [hne])
    exact e1.symm.trans e2
  · intro huniq
    have hex : ∀ i : Fin n, ∃ j : Fin n, A.val i j ≠ 0 := by
      intro i
      by_contra hall
      push Not at hall
      have hdet0 : A.val.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hall
      exact A.det.ne_zero hdet0
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      let c₁ := A.val i₂ (f i₂)
      let c₂ := -(A.val i₁ (f i₁))
      let v : Fin n → F := fun i => if i = i₁ then c₁ else if i = i₂ then c₂ else 0
      have hv0 : v ≠ 0 := by
        intro h0
        have := congrFun h0 i₁
        simp only [v, ite_eq_left rfl, Pi.zero_apply, c₁] at this
        exact hf i₂ this
      have hvm : v ᵥ* A.val = 0 := by
        funext j
        simp only [Matrix.vecMul, dotProduct, v, Pi.zero_apply]
        rw [Finset.sum_eq_add i₁ i₂ hne (fun i _ ⟨hi₁, hi₂⟩ => by simp [hi₁, hi₂])
          (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, Ne.symm hne]
        by_cases hj : j = f i₁
        · subst hj
          simp only [c₁, c₂, heq]
          ring
        · have h1 : A.val i₁ j = 0 := by
            by_contra hnz; exact hj (huniq i₁ j (f i₁) hnz (hf i₁))
          have h2 : A.val i₂ j = 0 := by
            by_contra hnz; exact hj (heq ▸ huniq i₂ j (f i₂) hnz (hf i₂))
          simp [h1, h2]
      have hinv := congrArg (· ᵥ* (A⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).val) hvm
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul] at hinv
      have hmul : A.val * (A⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).val = 1 := by
        change (A * A⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).val = 1; simp
      rw [hmul, Matrix.vecMul_one] at hinv
      exact hv0 hinv
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨π, fun i => A.val i (f i), hf, ?_⟩
    ext i j
    simp only [Matrix.diagonal_mul, permMatrix_apply_eq]
    have hπ : π i = f i := rfl
    rw [hπ]
    split_ifs with hfj
    · rw [hfj, mul_one]
    · rw [mul_zero]
      by_contra hnz
      exact hfj (huniq i (f i) j (hf i) hnz)

/-- If `A ∈ GL_n(F)` is not a monomial matrix, then some row of `A` has at least two nonzero
entries (`hardness.tex:78, 158`). -/
theorem exists_row_two_ne_zero_of_not_isMonomialMatrix (A : Matrix.GeneralLinearGroup (Fin n) F)
    (hnot : ¬ IsMonomialMatrix (A : Matrix (Fin n) (Fin n) F)) :
    ∃ (i j₁ j₂ : Fin n), j₁ ≠ j₂ ∧ A.val i j₁ ≠ 0 ∧ A.val i j₂ ≠ 0 := by
  rw [isMonomialMatrix_iff_forall_row_le_one] at hnot
  push Not at hnot
  obtain ⟨i, j₁, j₂, h1, h2, hne⟩ := hnot
  exact ⟨i, j₁, j₂, hne, h1, h2⟩

/-- Replacing each variable `x_i` by `d i * x_{π i} + b i` (`d i ≠ 0`) transforms any ROABP in
order `σ` into an ROABP of the exact same layer widths in order `R.order.trans π` (sending
layer `k` from `R.order k` to `π (R.order k)`, `hardness.tex:80-81`). -/
theorem ROABP.comp_monomial_affine (R : ROABP F n) (π : Equiv.Perm (Fin n)) (d b : Fin n → F) :
    ∃ R' : ROABP F n, R'.order = R.order.trans π ∧ R'.layerWidth = R.layerWidth ∧
      R'.evalPoly = affineSubst (Matrix.diagonal d * π.permMatrix F) b R.evalPoly := by
  let A : Matrix (Fin n) (Fin n) F := Matrix.diagonal d * π.permMatrix F
  let linPoly (i : Fin n) : F[X] := Polynomial.C (d i) * Polynomial.X + Polynomial.C (b i)
  have hsub : ∀ i : Fin n, affineSubst A b (X i) =
      Polynomial.aeval (X (π i) : MvPolynomial (Fin n) F) (linPoly i) := by
    intro i
    rw [affineSubst_X]
    have hsum : (∑ j : Fin n, C (A i j) * X j) = C (d i) * X (π i) := by
      rw [Finset.sum_eq_single (π i)]
      · simp [A, Matrix.diagonal_mul]
      · intro j _ hj
        simp [A, Matrix.diagonal_mul, Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    simp [linPoly]
  let R' : ROABP F n :=
    { order := R.order.trans π
      layerWidth := R.layerWidth
      source_eq := R.source_eq
      sink_eq := R.sink_eq
      edge := fun k => (R.edge k).map fun p => p.comp (linPoly (R.order k)) }
  have hcomp_eval : ∀ (i : Fin n) (p : F[X]),
      affineSubst A b (Polynomial.aeval (X i : MvPolynomial (Fin n) F) p) =
        Polynomial.aeval (X (π i) : MvPolynomial (Fin n) F) (p.comp (linPoly i)) := by
    intro i p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
    | monomial e a =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow, hsub i,
        Polynomial.monomial_comp, Polynomial.aeval_C]
      congr 1
      exact AlgHom.commutes (affineSubst A b) a
  have hpref : ∀ (k : ℕ) (hk : k ≤ n) (j : Fin (R.layerWidth ⟨k, Nat.lt_succ_of_le hk⟩)),
      R'.prefixPoly k hk j = affineSubst A b (R.prefixPoly k hk j) := by
    intro k hk
    induction k with
    | zero =>
      intro j
      have h0 : R'.prefixPoly 0 (Nat.zero_le n) j = 1 := R'.prefixPoly_zero j
      have h1 : R.prefixPoly 0 (Nat.zero_le n) j = 1 := R.prefixPoly_zero j
      rw [h0, h1, map_one]
    | succ k ih =>
      intro j
      rw [ROABP.prefixPoly_succ, ROABP.prefixPoly_succ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ih (by omega) i, hcomp_eval (R.order ⟨k, hk⟩)]
      rfl
  refine ⟨R', rfl, rfl, ?_⟩
  rw [R'.evalPoly_eq_sum_prefix_mul_suffix n 0 (add_zero n),
    R.evalPoly_eq_sum_prefix_mul_suffix n 0 (add_zero n), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ROABP.suffixPoly_zero, ROABP.suffixPoly_zero, mul_one, mul_one]
  exact hpref n le_rfl j

private theorem diag_perm_apply (d : Fin n → F) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (Matrix.diagonal d * π.permMatrix F) i j = if π i = j then d i else 0 := by
  simp [Matrix.diagonal_mul]

private theorem affineSubst_monomial_left_inv (π : Equiv.Perm (Fin n)) {d : Fin n → F}
    (hd : ∀ i, d i ≠ 0) (b : Fin n → F) (f : MvPolynomial (Fin n) F) :
    affineSubst (Matrix.diagonal (fun j => (d (π.symm j))⁻¹) *
        Equiv.Perm.permMatrix F (π.symm : Equiv.Perm (Fin n)))
      (fun j => -(d (π.symm j))⁻¹ * b (π.symm j))
      (affineSubst (Matrix.diagonal d * π.permMatrix F) b f) = f := by
  let πInv : Equiv.Perm (Fin n) := π.symm
  let dInv : Fin n → F := fun j => (d (π.symm j))⁻¹
  let bInv : Fin n → F := fun j => -(d (π.symm j))⁻¹ * b (π.symm j)
  have hcomp := affineSubst_comp (Matrix.diagonal d * π.permMatrix F)
    (Matrix.diagonal dInv * πInv.permMatrix F) b bInv
  have hmul : (Matrix.diagonal d * π.permMatrix F) *
      (Matrix.diagonal dInv * πInv.permMatrix F) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [diag_perm_apply]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp [πInv, dInv, mul_inv_cancel₀ (hd i)]
      · simp [πInv, hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hvec : (Matrix.diagonal d * π.permMatrix F) *ᵥ bInv + b = 0 := by
    funext i
    rw [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct]
    simp only [diag_perm_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp only [↓reduceIte, bInv, Equiv.symm_apply_apply]
      rw [neg_mul, mul_neg, mul_inv_cancel_left₀ (hd i), neg_add_cancel]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have happ := AlgHom.congr_fun hcomp f
  rw [hmul, hvec, affineSubst_one_zero] at happ
  rw [AlgHom.comp_apply, AlgHom.id_apply] at happ
  exact happ

/-- Monomial-affine transformations preserve the optimal ROABP width `roWidth`
(`hardness.tex:80-81`). -/
theorem roWidth_affineSubst_monomial (hn : 0 < n) {A : Matrix (Fin n) (Fin n) F}
    (hA : IsMonomialMatrix A) (b : Fin n → F) (f : MvPolynomial (Fin n) F) :
    roWidth (affineSubst A b f) = roWidth f := by
  obtain ⟨π, d, hd, rfl⟩ := hA
  have hle : ∀ (π' : Equiv.Perm (Fin n)) (d' b' : Fin n → F) (hd' : ∀ i, d' i ≠ 0)
      (g : MvPolynomial (Fin n) F),
      roWidth (affineSubst (Matrix.diagonal d' * π'.permMatrix F) b' g) ≤ roWidth g := by
    intro π' d' b' hd' g
    by_cases hg : g = 0
    · subst hg; simp
    · have hg' : affineSubst (Matrix.diagonal d' * π'.permMatrix F) b' g ≠ 0 := by
        intro h0
        have := affineSubst_monomial_left_inv π' hd' b' g
        rw [h0, map_zero] at this
        exact hg this.symm
      obtain ⟨σ, hσ⟩ := (roWidth_le_iff hn hg).mp le_rfl
      obtain ⟨R, _, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank hn hg σ
      obtain ⟨R', _, hlw', heval'⟩ := R.comp_monomial_affine π' d' b'
      rw [roWidth_le_iff hn hg']
      refine ⟨R'.order, fun k => ?_⟩
      rw [heval] at heval'
      rw [← heval']
      refine (R'.nisanRank_le_layerWidth k).trans ?_
      rw [hlw', hlw k]
      exact hσ k
  apply le_antisymm (hle π d b hd f)
  let πInv : Equiv.Perm (Fin n) := π.symm
  let dInv : Fin n → F := fun j => (d (π.symm j))⁻¹
  let bInv : Fin n → F := fun j => -(d (π.symm j))⁻¹ * b (π.symm j)
  have hdInv : ∀ j, dInv j ≠ 0 := fun j => inv_ne_zero (hd (π.symm j))
  have hinv_eq := affineSubst_monomial_left_inv π hd b f
  have hback := hle πInv dInv bInv hdInv
    (affineSubst (Matrix.diagonal d * π.permMatrix F) b f)
  change roWidth (affineSubst
    (Matrix.diagonal (fun j => (d (π.symm j))⁻¹) *
      Equiv.Perm.permMatrix F (π.symm : Equiv.Perm (Fin n)))
    (fun j => -(d (π.symm j))⁻¹ * b (π.symm j))
    (affineSubst (Matrix.diagonal d * π.permMatrix F) b f)) ≤ _ at hback
  rw [hinv_eq] at hback
  exact hback

end Papers.arxiv_2509_13238
