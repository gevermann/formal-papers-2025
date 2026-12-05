module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateResultantExt
public import PaperLib.Algebra.Polynomial.HenselLift
public import Papers.arxiv_2511_05176.BivarProg
public import Papers.arxiv_2511_05176.LinearAlgebraAlg
public import Papers.arxiv_2511_05176.LocalSplit

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resultants, Gauss's Lemma, Swell-Free Bivariate GCD, Base-Case Split, and Hensel Lifting

Formalizes resultant and Gauss-lemma preliminaries on `F[X][Y]`, deterministic polynomial-time
primitive bivariate GCD via syzygy linear algebra (`bivarPrimGcdProg`), deterministic base-case
splitting (`baseCaseSplitProg`), and single-step, seeded, and iterated quadratic Hensel lifting.

## Main declarations

* `Papers.arxiv_2511_05176.bivar_resultant_properties`,
  `Papers.arxiv_2511_05176.bivar_gauss_lemma`: resultant properties and Gauss's lemma bridge.
* `Papers.arxiv_2511_05176.bivarPrimGcdProg`, `Papers.arxiv_2511_05176.bivarPrimGcdProg_spec`,
  `Papers.arxiv_2511_05176.cost_bivarPrimGcdProg`: swell-free primitive bivariate GCD.
* `Papers.arxiv_2511_05176.baseCaseSplitProg`, `Papers.arxiv_2511_05176.baseCaseSplitProg_spec`,
  `Papers.arxiv_2511_05176.cost_baseCaseSplitProg`,
  `Papers.arxiv_2511_05176.bitCost_baseCaseSplitProg`: deterministic base-case splitting.
* `Papers.arxiv_2511_05176.henselQuadStepProg`, `Papers.arxiv_2511_05176.hensel_lifting_lemma`,
  `Papers.arxiv_2511_05176.henselSeedProg`, `Papers.arxiv_2511_05176.henselQuadIterProg`,
  `Papers.arxiv_2511_05176.hensel_degree_bounds_and_uniqueness`: algorithmic Hensel lifting.

## Source correspondence

* Chatterjee–Harsha–Kumar, `arXiv:2511.05176v2` (`deterministicGS.tex`): §3.1, §3.3, §6.1, and
  §6.2.

## Formalization notes

* In Lemma `\label{lem:res}` (1) (line 348), `2 e₁ e₂` fails when `e₁ < d₁` or `e₂ < d₂`
  (e.g. `e₂ = 0 < d₂`); we prove the sharp bound `d₂ * e₁ + d₁ * e₂`.
-/

public section
namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate
universe u

/-! ### 1. Resultant Properties and Gauss's Lemma -/

private lemma one_le_natDegree_gcd_field_iff {K : Type*} [Field K] {u v : K[X]}
    (huv : u ≠ 0 ∨ v ≠ 0) : 1 ≤ (gcd u v).natDegree ↔ ¬ IsCoprime u v := by
  classical
  have hG0 : gcd u v ≠ 0 := fun h0 ↦ huv.elim
    (fun hu ↦ hu (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left u v)))
    (fun hv ↦ hv (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right u v)))
  have hunit_iff : IsUnit (gcd u v) ↔ IsCoprime u v := by
    refine ⟨fun hu ↦ ?_, fun ⟨a, b, hab⟩ ↦ isUnit_of_dvd_one (hab ▸ dvd_add
      (dvd_mul_of_dvd_right (gcd_dvd_left u v) a) (dvd_mul_of_dvd_right (gcd_dvd_right u v) b))⟩
    obtain ⟨w, hw⟩ := (isUnit_of_dvd_unit (dvd_gcd (EuclideanDomain.gcd_dvd_left u v)
      (EuclideanDomain.gcd_dvd_right u v)) hu).exists_right_inv
    exact ⟨EuclideanDomain.gcdA u v * w, EuclideanDomain.gcdB u v * w, by
      linear_combination (EuclideanDomain.gcd_eq_gcd_ab u v).symm * w + hw⟩
  rw [← hunit_iff]; refine ⟨fun hdeg hunit ↦ ?_, fun hnu ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega
  · by_contra hlt
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : (gcd u v).natDegree = 0)] at hG0 hnu
    exact hnu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦ hG0 (by simp [hc])))

/-- Paper-facing resultant properties (`\label{lem:res}` with sharp Sylvester degree bound
`d₂ * e₁ + d₁ * e₂`): bidegree bound, vanishing iff non-coprime / positive-degree GCD in
`(RatFunc F)[Y]`, and Bézout identity in `F[X][Y]`. -/
theorem bivar_resultant_properties {F : Type*} [Field F] {d₁ d₂ e₁ e₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (hd₂ : 1 ≤ d₂) {g h : F[X][Y]} (hg : g.natDegree = d₁) (hh : h.natDegree = d₂) :
    (degX g ≤ e₁ → degX h ≤ e₂ → (Polynomial.resultant g h).natDegree ≤ d₂ * e₁ + d₁ * e₂) ∧
      (Polynomial.resultant g h = 0 ↔ ¬ IsCoprime (g.map (algebraMap F[X] (RatFunc F)))
        (h.map (algebraMap F[X] (RatFunc F)))) ∧
      (Polynomial.resultant g h = 0 ↔ 1 ≤ (gcd (g.map (algebraMap F[X] (RatFunc F)))
        (h.map (algebraMap F[X] (RatFunc F)))).natDegree) ∧
      (∃ a b : F[X][Y], a * g + b * h = Polynomial.C (Polynomial.resultant g h)) := by
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg; omega
  have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hh; omega
  have hcop := resultant_eq_zero_iff_not_isCoprime_ratFunc (Or.inl hg0 : g ≠ 0 ∨ h ≠ 0)
  refine ⟨fun hge hhe ↦ natDegree_resultant_le_of_natDegree_le hg.le hh.le hge hhe, hcop,
    hcop.trans (one_le_natDegree_gcd_field_iff (Or.inr ((Polynomial.map_ne_zero_iff
      (IsFractionRing.injective F[X] (RatFunc F))).mpr hh0))).symm, ?_⟩
  obtain ⟨p, q, _, _, heq, _⟩ := exists_mul_add_mul_eq_C_resultant_bivar g h le_rfl le_rfl
    (Or.inl (by omega : g.natDegree ≠ 0))
  exact ⟨p, q, by linear_combination heq⟩

/-- Paper-facing Gauss's lemma: for `A, B : F[X][Y]` of `Y`-degree `≥ 1`,
their GCD in `(RatFunc F)[Y]` has `Y`-degree `≥ 1` iff their GCD in `F[X][Y]` has `Y`-degree `≥ 1`.
-/
theorem bivar_gauss_lemma {F : Type*} [Field F] {A B : F[X][Y]}
    (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) :
    1 ≤ (gcd (A.map (algebraMap F[X] (RatFunc F)))
      (B.map (algebraMap F[X] (RatFunc F)))).natDegree ↔ 1 ≤ (gcd A B).natDegree := by
  have hA0 : A ≠ 0 := fun h0 ↦ by simp [h0] at hA
  have hB0 : B ≠ 0 := fun h0 ↦ by simp [h0] at hB
  have hgcd0 : gcd A B ≠ 0 := fun h0 ↦ hB0 (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right A B))
  rw [one_le_natDegree_gcd_field_iff (Or.inl ((Polynomial.map_ne_zero_iff
      (IsFractionRing.injective F[X] (RatFunc F))).mpr hA0)),
    not_isCoprime_ratFunc_iff_exists_common_dvd_pos_natDegree]
  exact ⟨fun ⟨D, hD, hDA, hDB⟩ ↦ hD.trans (Polynomial.natDegree_le_of_dvd (dvd_gcd hDA hDB) hgcd0),
    fun hdeg ↦ ⟨gcd A B, hdeg, gcd_dvd_left A B, gcd_dvd_right A B⟩⟩

/-! ### 2. Deterministic Polynomial-Time Primitive Bivariate GCD (`bivarPrimGcdProg`) -/

private lemma coeff_sum_fin_monomial {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) (m : ℕ) :
    (∑ i : Fin n, Polynomial.monomial i.1 (f i)).coeff m =
      if hm : m < n then f ⟨m, hm⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial_apply]
  by_cases hm : m < n <;> simp only [hm, ↓reduceDIte]
  · simp [Finset.sum_eq_single ⟨m, hm⟩ (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦
      (h (Fin.ext e)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ a.isLt) hm
private noncomputable def gridToBivar {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) : F[X][Y] :=
  ∑ j : Fin ny, Polynomial.monomial j.1 (∑ i : Fin nx, Polynomial.monomial i.1 (c i j))
private lemma coeff_coeff_gridToBivar {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) (j i : ℕ) : ((gridToBivar c).coeff j).coeff i =
      if hj : j < ny then if hi : i < nx then c ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rw [gridToBivar, coeff_sum_fin_monomial]
  by_cases hj : j < ny
  · simp only [hj, ↓reduceDIte]; exact coeff_sum_fin_monomial _ i
  · simp [hj]
private lemma natDegree_gridToBivar_le {F : Type u} [Field F] {dX dA : ℕ}
    (c : Fin (dX + 1) → Fin (dA + 1) → F) : (gridToBivar c).natDegree ≤ dA :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
    AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ by
      rw [coeff_coeff_gridToBivar]; split_ifs with hj' <;> first | omega | rfl)
private lemma degX_gridToBivar_le {F : Type u} [Field F] {dX dA : ℕ}
    (c : Fin (dX + 1) → Fin (dA + 1) → F) : degX (gridToBivar c) ≤ dX :=
  degX_le_iff.mpr fun j ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_coeff_gridToBivar]; split_ifs with hj hi' <;> first | omega | rfl
private lemma gridToBivar_coeff {F : Type u} [Field F] {dX dA : ℕ} (A : F[X][Y])
    (hdX : degX A ≤ dX) (hdA : A.natDegree ≤ dA) :
    gridToBivar (nx := dX + 1) (ny := dA + 1) (fun i j ↦ (A.coeff j.1).coeff i.1) = A := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))
  rw [coeff_coeff_gridToBivar]
  by_cases hj : j < dA + 1
  · by_cases hi : i < dX + 1 <;> simp only [hj, hi, ↓reduceDIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (((coeff_natDegree_le_degX A j).trans hdX).trans_lt (by omega))).symm
  · simp [hj, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j)]
private lemma gridToBivar_eq_zero_iff {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) : gridToBivar c = 0 ↔ ∀ i j, c i j = 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
    AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ by simp [coeff_coeff_gridToBivar, h]))⟩
  simpa [coeff_coeff_gridToBivar, i.isLt, j.isLt] using
    congrArg (fun p : F[X] ↦ p.coeff i.1) (congrArg (fun P : F[X][Y] ↦ P.coeff j.1) h)
private lemma coeff_monomial_mul_ite {R : Type*} [Semiring R] (k : ℕ) (r : R) (p : R[X]) (n : ℕ) :
    (Polynomial.monomial k r * p).coeff n = if k ≤ n then r * p.coeff (n - k) else 0 := by
  by_cases hkn : k ≤ n
  · conv_lhs => rw [show n = (n - k) + k by omega]
    rw [Polynomial.coeff_monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn, Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun ab hab ↦ by
      have ha : ab.1 ≠ k := by have := Finset.mem_antidiagonal.mp hab; omega
      simp [Polynomial.coeff_monomial, ha.symm]
private noncomputable def shiftCoeff {F : Type u} [Field F] (Q : F[X][Y]) (i j i₀ j₀ : ℕ) : F :=
  if i₀ ≤ i ∧ j₀ ≤ j then (Q.coeff (j - j₀)).coeff (i - i₀) else 0
private lemma coeff_gridToBivar_mul {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) (Q : F[X][Y]) (i j : ℕ) : ((gridToBivar c * Q).coeff j).coeff i =
      ∑ p : Fin (nx * ny), shiftCoeff Q i j (finProdFinEquiv.symm p).1.1
        (finProdFinEquiv.symm p).2.1 * c (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  simp_rw [gridToBivar, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
  trans ∑ j₀ : Fin ny, ∑ i₀ : Fin nx, shiftCoeff Q i j i₀.1 j₀.1 * c i₀ j₀
  · refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [coeff_monomial_mul_ite]; by_cases hj₀ : j₀.1 ≤ j
    · simp only [hj₀, ↓reduceIte, coeff_monomial_mul_ite, shiftCoeff, and_true]
      split_ifs <;> simp [mul_comm]
    · simp [hj₀, shiftCoeff]
  · rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact (Equiv.sum_comp finProdFinEquiv.symm
      fun ij : Fin nx × Fin ny ↦ shiftCoeff Q i j ij.1.1 ij.2.1 * c ij.1 ij.2).symm
private abbrev SyzygyVec (F : Type u) (dX dV kB : ℕ) :=
  Fin ((dX + 1) * (dV + 1) + (dX + 1) * (kB + 1)) → F
private noncomputable def syzygyMatrix {F : Type u} [Field F] (P negV : F[X][Y]) (dX dY dV kB : ℕ) :
    Matrix (Fin ((2 * dX + 1) * (2 * dY + 1)))
      (Fin ((dX + 1) * (dV + 1) + (dX + 1) * (kB + 1))) F :=
  Matrix.of fun row col ↦ let ij := finProdFinEquiv.symm row
    match finSumFinEquiv.symm col with
    | Sum.inl a =>
        shiftCoeff P ij.1.1 ij.2.1 (finProdFinEquiv.symm a).1.1 (finProdFinEquiv.symm a).2.1
    | Sum.inr b =>
        shiftCoeff negV ij.1.1 ij.2.1 (finProdFinEquiv.symm b).1.1 (finProdFinEquiv.symm b).2.1
private noncomputable def decodeSyzygyPair {F : Type u} [Field F] {dX dV kB : ℕ}
    (x : SyzygyVec F dX dV kB) : F[X][Y] × F[X][Y] :=
  (gridToBivar fun i j ↦ x (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))),
   gridToBivar fun i j ↦ x (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j)))))
private lemma syzygyMatrix_mulVec_eq_zero_iff {F : Type u} [Field F] {P negV : F[X][Y]}
    {dX dY dV kB : ℕ} (hdXP : degX P ≤ dX) (hdYP : P.natDegree ≤ dY) (hdXV : degX negV ≤ dX)
    (hdYV : negV.natDegree ≤ dY) (hdV : dV ≤ dY) (hkB : kB ≤ dY) (x : SyzygyVec F dX dV kB) :
    Matrix.mulVec (syzygyMatrix P negV dX dY dV kB) x = 0 ↔
      (decodeSyzygyPair x).1 * P + (decodeSyzygyPair x).2 * negV = 0 := by
  set cA : Fin (dX + 1) → Fin (dV + 1) → F :=
    fun i j ↦ x (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))
  set cB : Fin (dX + 1) → Fin (kB + 1) → F :=
    fun i j ↦ x (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j))))
  change _ ↔ gridToBivar cA * P + gridToBivar cB * negV = 0
  have hrow_eq : ∀ row : Fin ((2 * dX + 1) * (2 * dY + 1)),
      Matrix.mulVec (syzygyMatrix P negV dX dY dV kB) x row =
        ((gridToBivar cA * P + gridToBivar cB * negV).coeff
          (finProdFinEquiv.symm row).2.1).coeff (finProdFinEquiv.symm row).1.1 := fun row ↦ by
    rw [coeff_add, coeff_add, coeff_gridToBivar_mul, coeff_gridToBivar_mul]
    simp only [Matrix.mulVec, dotProduct, syzygyMatrix, Matrix.of_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, cA, cB, Prod.mk.eta, Equiv.apply_symm_apply]
  refine ⟨fun h0 ↦ AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
      AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)),
    fun h0 ↦ funext fun row ↦ by rw [hrow_eq row, h0]; simp⟩
  have hdegY : (gridToBivar cA * P + gridToBivar cB * negV).natDegree ≤ 2 * dY :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by have := natDegree_gridToBivar_le cA; omega))
      (Polynomial.natDegree_mul_le.trans (by have := natDegree_gridToBivar_le cB; omega)))
  have hdegX : degX (gridToBivar cA * P + gridToBivar cB * negV) ≤ 2 * dX :=
    (degX_add_le _ _).trans (max_le
      ((degX_mul_le _ _).trans (by have := degX_gridToBivar_le cA; omega))
      ((degX_mul_le _ _).trans (by have := degX_gridToBivar_le cB; omega)))
  by_cases hj : j < 2 * dY + 1
  · by_cases hi : i < 2 * dX + 1
    · have hr := congrFun h0 (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩))
      rw [hrow_eq] at hr; simpa using hr
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (((coeff_natDegree_le_degX _ j).trans hdegX).trans_lt (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
      (gridToBivar cA * P + gridToBivar cB * negV).natDegree < j)]
    simp
private lemma decodeSyzygyPair_ne_zero_iff {F : Type u} [Field F] {dX dV kB : ℕ}
    (x : SyzygyVec F dX dV kB) :
    x ≠ 0 ↔ (decodeSyzygyPair x).1 ≠ 0 ∨ (decodeSyzygyPair x).2 ≠ 0 := by
  rw [not_iff_comm, not_or, not_not, not_not, decodeSyzygyPair, gridToBivar_eq_zero_iff,
    gridToBivar_eq_zero_iff]
  refine ⟨fun ⟨hA, hB⟩ ↦ funext fun col ↦ ?_, fun hx ↦ ⟨fun _ _ ↦ by simp [hx],
    fun _ _ ↦ by simp [hx]⟩⟩
  rcases hcol : finSumFinEquiv.symm col with idxA | idxB
  · have := hA (finProdFinEquiv.symm idxA).1 (finProdFinEquiv.symm idxA).2
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, ← hcol, finSumFinEquiv.apply_symm_apply]
      at this
  · have := hB (finProdFinEquiv.symm idxB).1 (finProdFinEquiv.symm idxB).2
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, ← hcol, finSumFinEquiv.apply_symm_apply]
      at this
private noncomputable def syzygySearchLoop {F : Type u} [Field F] (P negV : F[X][Y])
    (dX dY dV : ℕ) : ℕ → ℕ → FieldProg F (Option (ℕ × F[X][Y] × F[X][Y]))
  | 0, _ => .pure none
  | fuel + 1, kB => if kB ≤ dY then (solveHomogProg (syzygyMatrix P negV dX dY dV kB)).bind fun
      | some x => .pure (some (kB, decodeSyzygyPair x))
      | none => syzygySearchLoop P negV dX dY dV fuel (kB + 1)
    else .pure none
private theorem syzygySearchLoop_cost {F : Type u} [Field F] [DecidableEq F] (P negV : F[X][Y])
    (dX dY dV : ℕ) (hdV : dV ≤ dY) :
    ∀ fuel kB, (syzygySearchLoop P negV dX dY dV fuel kB).cost ≤ fuel * (1715 * (dX + dY + 1) ^ 6)
  | 0, _ => by simp [syzygySearchLoop]
  | fuel + 1, kB => by
    rw [syzygySearchLoop]; split_ifs with hkB
    · rw [FieldProg.cost_bind]
      have hmn : (2 * dX + 1) * (2 * dY + 1) +
          ((dX + 1) * (dV + 1) + (dX + 1) * (kB + 1)) + 1 ≤ 7 * (dX + dY + 1) ^ 2 := by nlinarith
      have hsol : (solveHomogProg (syzygyMatrix P negV dX dY dV kB)).cost ≤
          1715 * (dX + dY + 1) ^ 6 := (cost_solveHomogProg _).trans
        ((Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hmn 3)).trans_eq (by ring))
      cases (solveHomogProg (syzygyMatrix P negV dX dY dV kB)).eval with
      | some _ => simpa using hsol.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel))
      | none =>
        have := syzygySearchLoop_cost P negV dX dY dV hdV fuel (kB + 1)
        linarith [show (fuel + 1) * (1715 * (dX + dY + 1) ^ 6) =
          1715 * (dX + dY + 1) ^ 6 + fuel * (1715 * (dX + dY + 1) ^ 6) by ring]
    · simp
private theorem syzygySearchLoop_some_bounds {F : Type u} [Field F] [DecidableEq F]
    (P negV : F[X][Y]) (dX dY dV : ℕ) :
    ∀ fuel kB kOut A B, (syzygySearchLoop P negV dX dY dV fuel kB).eval = some (kOut, A, B) →
      kOut ≤ dY ∧ degX B ≤ dX ∧ B.natDegree ≤ kOut
  | 0, _, _, _, _, h => by simp [syzygySearchLoop] at h
  | fuel + 1, kB, kOut, A, B, h => by
    rw [syzygySearchLoop] at h; split_ifs at h with hkB
    · rw [FieldProg.eval_bind] at h
      cases hsol : (solveHomogProg (syzygyMatrix P negV dX dY dV kB)).eval with
      | some x =>
        rw [hsol, FieldProg.eval_pure, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hkB, degX_gridToBivar_le _, natDegree_gridToBivar_le _⟩
      | none => rw [hsol] at h; exact syzygySearchLoop_some_bounds P negV dX dY dV fuel _ _ _ _ h
    · simp at h

/-- Deterministic polynomial-time primitive GCD of `P, V ∈ F[X][Y]` (with `P` primitive and
`V ≠ 0`) via minimum-degree syzygy linear algebra over `F`, avoiding Euclidean coefficient swell. -/
noncomputable def bivarPrimGcdProg {F : Type u} [Field F] (P V : F[X][Y]) (dX dY : ℕ) :
    FieldProg F F[X][Y] :=
  (bivarPrimPartProg V dX dY).bind fun cV' ↦ let V' := cV'.2
    (bivarFindDegYProg P dX dY).bind fun optDP ↦ (bivarFindDegYProg V' dX dY).bind fun optDV ↦
      match optDP, optDV with
      | some dP, some dV => if dP ≤ dY ∧ dV ≤ dY then (bivarSubProg 0 V' dX dY).bind fun negV ↦
          (syzygySearchLoop P negV dX dY dV (dP + 1) 0).bind fun
            | some (kB, _, B) => if kB ≤ dY then
                (bivarPrimPartProg B dX kB).bind fun cB' ↦ bivarExactDivProg P cB'.2 dX dY
              else .pure 1
            | none => .pure 1
        else .pure 1
      | _, _ => .pure 1
private lemma dvd_of_isPrimitive_of_dvd_C_mul {F : Type u} [Field F] {D V' : F[X][Y]} {c : F[X]}
    (hD : D.IsPrimitive) (hc : c ≠ 0) (hdvd : D ∣ C c * V') : D ∣ V' := by
  let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hφc : φ c ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective F[X] (RatFunc F))).mpr hc
  rw [hD.dvd_iff_fraction_map_dvd_fraction_map (RatFunc F)]
  obtain ⟨Q, hQ⟩ := Polynomial.map_dvd φ hdvd; rw [Polynomial.map_mul, Polynomial.map_C] at hQ
  refine ⟨C (φ c)⁻¹ * Q, ?_⟩
  calc V'.map φ = C (φ c)⁻¹ * (C (φ c) * V'.map φ) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hφc, Polynomial.C_1, one_mul]
    _ = D.map φ * (C (φ c)⁻¹ * Q) := by rw [hQ]; ring
private lemma ne_zero_of_isPrimitive_bivar {F : Type u} [Field F] {P : F[X][Y]}
    (hP : P.IsPrimitive) : P ≠ 0 :=
  fun h0 ↦ Polynomial.not_isUnit_X (hP Polynomial.X (h0 ▸ dvd_zero (C Polynomial.X)))

/-- Full correctness specification of `bivarPrimGcdProg`: when `P` is primitive, `V ≠ 0`,
`degX P, degX V ≤ dX`, and `P.natDegree, V.natDegree ≤ dY`, `(bivarPrimGcdProg P V dX dY).eval`
is a primitive greatest common divisor of `P` and `V` associated to `gcd P V`. -/
theorem bivarPrimGcdProg_spec {F : Type u} [Field F] [DecidableEq F] (P V : F[X][Y]) (dX dY : ℕ)
    (hP_prim : P.IsPrimitive) (hV0 : V ≠ 0) (hdXP : degX P ≤ dX) (hdYP : P.natDegree ≤ dY)
    (hdXV : degX V ≤ dX) (hdYV : V.natDegree ≤ dY) :
    let G := (bivarPrimGcdProg P V dX dY).eval
    G.IsPrimitive ∧ G ∣ P ∧ G ∣ V ∧ Associated G (gcd P V) ∧
      (∀ D : F[X][Y], D ∣ P → D ∣ V → D ∣ G) ∧
      G.natDegree = (gcd P V).natDegree ∧ degX G ≤ degX P := by
  have hP0 : P ≠ 0 := ne_zero_of_isPrimitive_bivar hP_prim
  have hVp := bivarPrimPartProg_spec V dX dY hdXV hdYV
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hV0] at hVp
  obtain ⟨hcV_monic, hV_eq, hV'_prim, _, hV'_degY, hV'_degX⟩ := hVp
  set cV := (bivarPrimPartProg V dX dY).eval.1; set V' := (bivarPrimPartProg V dX dY).eval.2
  have hcV0 : cV ≠ 0 := hcV_monic.ne_zero
  have hV'0 : V' ≠ 0 := ne_zero_of_isPrimitive_bivar hV'_prim
  have hdXV' := hV'_degX.trans hdXV; have hdYV' := hV'_degY.trans_le hdYV
  set G₀ := gcd P V'
  have hG0_prim : G₀.IsPrimitive := isPrimitive_of_dvd hP_prim (gcd_dvd_left P V')
  have hG0_ne : G₀ ≠ 0 := ne_zero_of_isPrimitive_bivar hG0_prim
  have hassoc_G0 : Associated G₀ (gcd P V) := associated_of_dvd_dvd
    (dvd_gcd (gcd_dvd_left P V') (hV_eq ▸ dvd_mul_of_dvd_right (gcd_dvd_right P V') _))
    (dvd_gcd (gcd_dvd_left P V) (dvd_of_isPrimitive_of_dvd_C_mul
      (isPrimitive_of_dvd hP_prim (gcd_dvd_left P V)) hcV0 (hV_eq.symm ▸ gcd_dvd_right P V)))
  obtain ⟨P_star, hP_fac⟩ : G₀ ∣ P := gcd_dvd_left P V'
  obtain ⟨V_star, hV'_fac⟩ : G₀ ∣ V' := gcd_dvd_right P V'
  have hrel : IsRelPrime P_star V_star := fun U hUP hUV ↦ isUnit_of_dvd_one <|
    (mul_dvd_mul_iff_left hG0_ne).mp <| by
      simpa only [mul_one] using dvd_gcd (hP_fac ▸ mul_dvd_mul_left G₀ hUP)
        (hV'_fac ▸ mul_dvd_mul_left G₀ hUV)
  have hPs0 : P_star ≠ 0 := fun h0 ↦ hP0 (by rw [hP_fac, h0, mul_zero])
  have hVs0 : V_star ≠ 0 := fun h0 ↦ hV'0 (by rw [hV'_fac, h0, mul_zero])
  have hPs_prim : P_star.IsPrimitive :=
    isPrimitive_of_dvd hP_prim ⟨G₀, by rw [mul_comm]; exact hP_fac⟩
  have hdX_Ps : degX P_star ≤ dX :=
    (degX_of_dvd ⟨G₀, by rw [mul_comm]; exact hP_fac⟩ hP0).trans hdXP
  have hdX_Vs : degX V_star ≤ dX :=
    (degX_of_dvd ⟨G₀, by rw [mul_comm]; exact hV'_fac⟩ hV'0).trans hdXV'
  have hdY_Ps : P_star.natDegree ≤ P.natDegree := by
    have := Polynomial.natDegree_mul hG0_ne hPs0; rw [← hP_fac] at this; omega
  have hdY_Vs : V_star.natDegree ≤ V'.natDegree := by
    have := Polynomial.natDegree_mul hG0_ne hVs0; rw [← hV'_fac] at this; omega
  have hsyz_dvd : ∀ {A B : F[X][Y]}, (A ≠ 0 ∨ B ≠ 0) → A * P = B * V' → B ≠ 0 ∧ P_star ∣ B := by
    intro A B hnz heq
    have heq' : A * P_star = B * V_star :=
      mul_left_cancel₀ hG0_ne (by linear_combination heq - A * hP_fac + B * hV'_fac)
    have hB0 : B ≠ 0 := fun hB0 ↦ by
      rw [hB0, zero_mul] at heq'
      exact hnz.elim (fun hA0 ↦ hA0 ((mul_eq_zero.mp heq').resolve_right hPs0)) (· hB0)
    exact ⟨hB0, hrel.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_left P_star A)⟩
  set k₀ := P_star.natDegree; let M := fun k ↦ syzygyMatrix P (-V') dX dY V'.natDegree k
  have hno_lt : ∀ kB < k₀, (solveHomogProg (M kB)).eval = none := fun kB hklt ↦ by
    have hsp := solveHomogProg_spec (M kB)
    cases hev : (solveHomogProg (M kB)).eval with
    | none => rfl
    | some x =>
      rw [hev] at hsp
      have hmul0 := (syzygyMatrix_mulVec_eq_zero_iff hdXP hdYP (by simpa using hdXV')
        (by simpa using hdYV') hdYV' ((Nat.le_of_lt hklt).trans (hdY_Ps.trans hdYP)) x).mp hsp.2
      obtain ⟨hB0, hdvdB⟩ := hsyz_dvd ((decodeSyzygyPair_ne_zero_iff x).mp hsp.1)
        (by linear_combination hmul0)
      exact absurd (hklt.trans_le ((Polynomial.natDegree_le_of_dvd hdvdB hB0).trans
        (natDegree_gridToBivar_le _))) (lt_irrefl _)
  have hex_k0 : ∃ x₀, (solveHomogProg (M k₀)).eval = some x₀ ∧ x₀ ≠ 0 ∧ (M k₀).mulVec x₀ = 0 := by
    let x_wit : SyzygyVec F dX V'.natDegree k₀ := fun col ↦ match finSumFinEquiv.symm col with
      | Sum.inl a => (V_star.coeff (finProdFinEquiv.symm a).2.1).coeff (finProdFinEquiv.symm a).1.1
      | Sum.inr b => (P_star.coeff (finProdFinEquiv.symm b).2.1).coeff (finProdFinEquiv.symm b).1.1
    have hdec_wit : decodeSyzygyPair x_wit = (V_star, P_star) := by
      simp only [decodeSyzygyPair, x_wit, Equiv.symm_apply_apply]
      exact Prod.ext (gridToBivar_coeff V_star hdX_Vs hdY_Vs)
        (gridToBivar_coeff P_star hdX_Ps le_rfl)
    have hxw_ker : (M k₀).mulVec x_wit = 0 :=
      (syzygyMatrix_mulVec_eq_zero_iff hdXP hdYP (by simpa using hdXV') (by simpa using hdYV')
        hdYV' (hdY_Ps.trans hdYP) x_wit).mpr (by
          rw [hdec_wit]; dsimp only; linear_combination V_star * hP_fac - P_star * hV'_fac)
    have hsp := solveHomogProg_spec (M k₀)
    cases hev : (solveHomogProg (M k₀)).eval with
    | some x₀ => rw [hev] at hsp; exact ⟨x₀, rfl, hsp.1, hsp.2⟩
    | none => rw [hev] at hsp
              exact absurd (hsp x_wit hxw_ker)
                ((decodeSyzygyPair_ne_zero_iff x_wit).mpr (by rw [hdec_wit]; exact Or.inl hVs0))
  obtain ⟨x₀, hx0_ev, hx0_nz, hx0_ker⟩ := hex_k0
  have hloop_reach : ∀ r ≤ k₀, (syzygySearchLoop P (-V') dX dY V'.natDegree
      (P.natDegree + 1 - (k₀ - r)) (k₀ - r)).eval = some (k₀, decodeSyzygyPair x₀) := by
    intro r hr; induction r with
    | zero =>
      obtain ⟨f, hf⟩ : ∃ f, P.natDegree + 1 - k₀ = f + 1 := ⟨P.natDegree - k₀, by omega⟩
      rw [Nat.sub_zero, hf, syzygySearchLoop, ite_eq_left_iff.mpr fun h ↦ absurd (hdY_Ps.trans hdYP)
        h, FieldProg.eval_bind]; simp [M] at hx0_ev; simp [hx0_ev]
    | succ s ih =>
      obtain ⟨f, hf⟩ : ∃ f, P.natDegree + 1 - (k₀ - (s + 1)) = f + 1 :=
        ⟨P.natDegree - (k₀ - (s + 1)), by omega⟩
      rw [hf, syzygySearchLoop, ite_eq_left_iff.mpr fun h ↦ absurd ((Nat.sub_le _ _).trans
          (hdY_Ps.trans hdYP)) h, FieldProg.eval_bind,
        hno_lt _ (Nat.sub_lt_of_pos_le (Nat.succ_pos s) hr)]
      dsimp only
      rw [show k₀ - (s + 1) + 1 = k₀ - s by omega, show f = P.natDegree + 1 - (k₀ - s) by omega]
      exact ih (Nat.le_of_succ_le hr)
  have hloop_ev : (syzygySearchLoop P (-V') dX dY V'.natDegree (P.natDegree + 1) 0).eval =
      some (k₀, decodeSyzygyPair x₀) := by simpa using hloop_reach k₀ le_rfl
  set A₀ := (decodeSyzygyPair x₀).1; set B₀ := (decodeSyzygyPair x₀).2
  have hB0_degX : degX B₀ ≤ dX := degX_gridToBivar_le _
  have hB0_degY : B₀.natDegree ≤ k₀ := natDegree_gridToBivar_le _
  obtain ⟨hB0_nz, Q_B, hB0_fac⟩ := @hsyz_dvd A₀ B₀ ((decodeSyzygyPair_ne_zero_iff x₀).mp hx0_nz)
    (by linear_combination (syzygyMatrix_mulVec_eq_zero_iff hdXP hdYP (by simpa using hdXV')
      (by simpa using hdYV') hdYV' (hdY_Ps.trans hdYP) x₀).mp hx0_ker)
  have hQB_nz : Q_B ≠ 0 := fun h0 ↦ hB0_nz (by rw [hB0_fac, h0, mul_zero])
  have hQB_deg0 : Q_B.natDegree = 0 := by
    have := Polynomial.natDegree_mul hPs0 hQB_nz; rw [← hB0_fac] at this; omega
  set qB := Q_B.coeff 0; have hqB_eq : Q_B = C qB := Polynomial.eq_C_of_natDegree_eq_zero hQB_deg0
  have hqB0 : qB ≠ 0 := fun h0 ↦ hQB_nz (by simp [hqB_eq, h0])
  have hBp := bivarPrimPartProg_spec B₀ dX k₀ hB0_degX hB0_degY
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB0_nz] at hBp
  obtain ⟨hcB_monic, hB_eq, hBp_prim, _, hBp_degY, hBp_degX⟩ := hBp
  set cB := (bivarPrimPartProg B₀ dX k₀).eval.1; set B_prim := (bivarPrimPartProg B₀ dX k₀).eval.2
  have hBp_nz : B_prim ≠ 0 := ne_zero_of_isPrimitive_bivar hBp_prim
  have hBp_assoc_Ps : Associated B_prim P_star := associated_of_dvd_dvd
    (dvd_of_isPrimitive_of_dvd_C_mul hBp_prim hqB0
      ⟨C cB, by rw [mul_comm B_prim, hB_eq, hB0_fac, hqB_eq, mul_comm]⟩)
    (dvd_of_isPrimitive_of_dvd_C_mul hPs_prim hcB_monic.ne_zero
      ⟨C qB, by rw [hB_eq, hB0_fac, hqB_eq, mul_comm]⟩)
  obtain ⟨u, hu_eq⟩ := associated_bivar_iff.mp hBp_assoc_Ps
  have hdiv_spec := eval_bivarExactDivProg P B_prim dX dY hdXP hdYP
    (hBp_degX.trans hB0_degX) (hBp_degY.trans_le (hB0_degY.trans (hdY_Ps.trans hdYP)))
    hBp_nz ⟨C (C u.1) * G₀, by linear_combination hP_fac + G₀ * hu_eq⟩
  set G_out := (bivarExactDivProg P B_prim dX dY).eval
  have hassoc_G0_out : Associated G₀ G_out := associated_bivar_iff.mpr
    ⟨u, mul_left_cancel₀ hBp_nz (by linear_combination hdiv_spec.1 + hP_fac + G₀ * hu_eq)⟩
  have hev_prog : (bivarPrimGcdProg P V dX dY).eval = G_out := by
    rw [bivarPrimGcdProg, FieldProg.eval_bind, FieldProg.eval_bind,
      eval_bivarFindDegYProg P dX dY hdXP hdYP, ite_eq_right_iff.mpr fun h ↦ (hP0 h).elim,
      FieldProg.eval_bind, eval_bivarFindDegYProg V' dX dY hdXV' hdYV',
      ite_eq_right_iff.mpr fun h ↦ (hV'0 h).elim]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hdYP, hdYV'⟩ h, FieldProg.eval_bind,
      eval_bivarSubProg 0 V' dX dY (by simp) (by simp) hdXV' hdYV', zero_sub, FieldProg.eval_bind,
      hloop_ev]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hdY_Ps.trans hdYP) h, FieldProg.eval_bind]
  rw [hev_prog]
  have hassoc_final : Associated G_out (gcd P V) := hassoc_G0_out.symm.trans hassoc_G0
  exact ⟨(isPrimitive_iff_of_associated hassoc_G0_out).mp hG0_prim,
    hassoc_G0_out.symm.dvd.trans (gcd_dvd_left P V'), hassoc_final.dvd.trans (gcd_dvd_right P V),
    hassoc_final, fun D hDP hDV ↦ (dvd_gcd hDP hDV).trans hassoc_final.symm.dvd,
    natDegree_eq_of_associated hassoc_final, hdiv_spec.2.2.2⟩

/-- Primitive bivariate GCD `bivarPrimGcdProg P V dX dY` executes at most
`2800 * (dX + dY + 1) ^ 8` elementary field operations whenever `degX V ≤ dX`. -/
theorem cost_bivarPrimGcdProg {F : Type u} [Field F] [DecidableEq F] (P V : F[X][Y]) (dX dY : ℕ)
    (hdXV : degX V ≤ dX) : (bivarPrimGcdProg P V dX dY).cost ≤ 2800 * (dX + dY + 1) ^ 8 := by
  set S := dX + dY + 1; have hS1 : 1 ≤ S := by omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → S ^ a ≤ S ^ b := fun h ↦ Nat.pow_le_pow_right hS1 h
  have hxy_S2 : (dX + 1) * (dY + 1) ≤ S ^ 2 := by dsimp [S]; nlinarith
  have hS28 := hxy_S2.trans (hpow (by decide : 2 ≤ 8))
  have hprim_le : ∀ (Q : F[X][Y]) (k : ℕ), degX Q ≤ dX → k ≤ dY →
      (bivarPrimPartProg Q dX k).cost ≤ 490 * S ^ 8 := fun Q k hdXQ hk ↦
    (cost_bivarPrimPartProg Q dX k hdXQ).trans (by
      have hkS : k + 1 ≤ S := by dsimp [S]; omega
      have hxS : dX + 1 ≤ S := by dsimp [S]; omega
      linarith [((Nat.mul_le_mul hkS (Nat.pow_le_pow_left hxS 3)).trans_eq (by ring)).trans
        (hpow (by decide : 4 ≤ 8))])
  have hc1 := hprim_le V dY hdXV le_rfl; set V' := (bivarPrimPartProg V dX dY).eval.2
  have hc2 := (cost_bivarFindDegYProg P dX dY).trans hS28
  have hc3 := (cost_bivarFindDegYProg V' dX dY).trans hS28
  rw [bivarPrimGcdProg, FieldProg.cost_bind, FieldProg.cost_bind, FieldProg.cost_bind]
  cases (bivarFindDegYProg P dX dY).eval with
  | none => simp only [FieldProg.cost_pure, add_zero]; linarith
  | some dP => cases (bivarFindDegYProg V' dX dY).eval with
    | none => simp only [FieldProg.cost_pure, add_zero]; linarith
    | some dV =>
      dsimp only; split_ifs with hdPV
      · rw [FieldProg.cost_bind, FieldProg.cost_bind]
        have hc4 := (cost_bivarSubProg 0 V' dX dY).trans hS28
        set negV := (bivarSubProg 0 V' dX dY).eval
        have hc5 : (syzygySearchLoop P negV dX dY dV (dP + 1) 0).cost ≤ 1715 * S ^ 8 :=
          (syzygySearchLoop_cost P negV dX dY dV hdPV.2 (dP + 1) 0).trans
            ((Nat.mul_le_mul_right _ (show dP + 1 ≤ S by dsimp [S]; omega)).trans (by
              rw [show S * (1715 * S ^ 6) = 1715 * S ^ 7 by ring]
              linarith [hpow (by decide : 7 ≤ 8)]))
        cases hsol : (syzygySearchLoop P negV dX dY dV (dP + 1) 0).eval with
        | none => simp only [FieldProg.cost_pure, add_zero]; linarith
        | some tup =>
          rcases tup with ⟨kB, A, B⟩; dsimp only; split_ifs with hkB
          · obtain ⟨_, hB_degX, hB_degY⟩ :=
              syzygySearchLoop_some_bounds P negV dX dY dV (dP + 1) 0 kB A B hsol
            have hc6 := hprim_le B kB hB_degX hkB
            have hBp_bounds : degX (bivarPrimPartProg B dX kB).eval.2 ≤ dX ∧
                (bivarPrimPartProg B dX kB).eval.2.natDegree ≤ dY := by
              have hsp := bivarPrimPartProg_spec B dX kB hB_degX hB_degY
              by_cases hB0 : B = 0
              · subst hB0; simp only [↓reduceIte] at hsp; rw [hsp]; simp
              · simp only [hB0, ↓reduceIte] at hsp
                exact ⟨hsp.2.2.2.2.2.trans hB_degX, hsp.2.2.2.2.1.trans_le (hB_degY.trans hkB)⟩
            have hsq4 : 10 * (dX + 1) ^ 2 * (dY + 1) ^ 2 ≤ 10 * S ^ 4 := by
              rw [mul_assoc, ← mul_pow]
              exact (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hxy_S2 2)).trans_eq (by ring)
            have hc7 := (cost_bivarExactDivProg P (bivarPrimPartProg B dX kB).eval.2 dX dY
                hBp_bounds.1 hBp_bounds.2).trans
              (hsq4.trans (Nat.mul_le_mul_left 10 (hpow (by decide : 4 ≤ 8))))
            rw [FieldProg.cost_bind]; linarith
          · simp only [FieldProg.cost_pure, add_zero]; linarith
      · simp only [FieldProg.cost_pure, add_zero]; linarith

/-! ### 3. Deterministic Base-Case Split (`\label{lem:base-case-split}`, `baseCaseSplitProg`) -/

/-- Deterministic base-case root-power splitting: specializes
`P(α, Y) ∈ F[X]` and extracts `(m, p̂)` with `P(α, Y) = (Y - β) ^ m · p̂(Y)` and `p̂(β) ≠ 0`. -/
noncomputable def baseCaseSplitProg {F : Type u} [Field F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) : FieldProg F (ℕ × F[X]) :=
  (bivarEvalXProg P α dX dY).bind fun p ↦ polySplitRootPowerProg p β dY

/-- Correctness of `baseCaseSplitProg` when `degX P ≤ dX`,
`P.natDegree ≤ dY`, and `evalBivarXRingHom α P ≠ 0`. -/
theorem baseCaseSplitProg_spec {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) (hPα : evalBivarXRingHom α P ≠ 0) :
    let res := (baseCaseSplitProg P α β dX dY).eval
    res = (localRootMult P α β, localRootCofactor P α β) ∧
      evalBivarXRingHom α P = (Polynomial.X - Polynomial.C β) ^ res.1 * res.2 ∧
      res.2.eval β ≠ 0 := by
  rw [baseCaseSplitProg, FieldProg.eval_bind, eval_bivarEvalXProg P α dX dY hdX hdY]
  obtain ⟨hfac, hne, _⟩ := polySplitRootPowerProg_spec (evalBivarXRingHom α P) β dY hPα
    (by rw [evalBivarXRingHom_apply]; exact Polynomial.natDegree_map_le.trans hdY)
  obtain ⟨hm, hcof⟩ := eq_localRootMult_and_cofactor hfac hne; exact ⟨Prod.ext hm hcof, hfac, hne⟩

/-- Base-case splitting uses at most `18 * (dX + dY + 1) ^ 4` elementary field operations. -/
theorem cost_baseCaseSplitProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) : (baseCaseSplitProg P α β dX dY).cost ≤ 18 * (dX + dY + 1) ^ 4 := by
  rw [baseCaseSplitProg, FieldProg.cost_bind]
  have := cost_bivarEvalXProg P α dX dY
  have := cost_polySplitRootPowerProg (bivarEvalXProg P α dX dY).eval β dY
  have : (dX + dY + 1) ^ 2 ≤ (dX + dY + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)
  nlinarith [show 2 * (dX + 1) * (dY + 1) + 16 * (dY + 1) ^ 2 ≤ 18 * (dX + dY + 1) ^ 2 by nlinarith]

/-- Finite-field bit-complexity corollary for `baseCaseSplitProg`. -/
theorem bitCost_baseCaseSplitProg {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (P : F[X][Y]) (α β : F) (dX dY : ℕ) :
    (baseCaseSplitProg P α β dX dY).bitCost ≤
      (18 * (dX + dY + 1) ^ 4 + 1) * (fieldBitLen F) ^ 2 :=
  FieldProg.bitCost_le_of_cost_le _ (cost_baseCaseSplitProg P α β dX dY)

/-! ### 4. Quadratic Hensel Lifting (`\label{lem:HL}` & `\label{lem:hensel-degree-bounds}`) -/

/-- Single deterministic quadratic Hensel lifting step in `FieldProg F` matching
`Polynomial.Bivariate.henselQuadStep P g h a b` when all five inputs have `totDeg ≤ d`. -/
noncomputable def henselQuadStepProg {F : Type u} [Field F] (P g h a b : F[X][Y]) (d : ℕ) :
    FieldProg F (F[X][Y] × F[X][Y] × F[X][Y] × F[X][Y]) :=
  (bivarMulProg g h d d d d).bind fun gh ↦ (bivarSubProg P gh (2 * d) (2 * d)).bind fun e ↦
    (bivarMulProg b e d d (2 * d) (2 * d)).bind fun be ↦
      (bivarAddProg g be (3 * d) (3 * d)).bind fun g' ↦
        (bivarMulProg a e d d (2 * d) (2 * d)).bind fun ae ↦
          (bivarAddProg h ae (3 * d) (3 * d)).bind fun h' ↦
            (bivarMulProg a g' d d (3 * d) (3 * d)).bind fun ag' ↦
              (bivarMulProg b h' d d (3 * d) (3 * d)).bind fun bh' ↦
                (bivarAddProg ag' bh' (4 * d) (4 * d)).bind fun s ↦
                  (bivarSubProg s 1 (4 * d) (4 * d)).bind fun q ↦
                    (bivarMulProg a q d d (4 * d) (4 * d)).bind fun aq ↦
                      (bivarSubProg a aq (5 * d) (5 * d)).bind fun a' ↦
                        (bivarMulProg b q d d (4 * d) (4 * d)).bind fun bq ↦
                          (bivarSubProg b bq (5 * d) (5 * d)).map fun b' ↦ (g', h', a', b')
private lemma eval_bivarAdd_totDeg {F : Type u} [Field F] [DecidableEq F] {P Q : F[X][Y]} {d : ℕ}
    (hP : totDeg P ≤ d) (hQ : totDeg Q ≤ d) : (bivarAddProg P Q d d).eval = P + Q :=
  eval_bivarAddProg P Q d d ((degX_le_totDeg P).trans hP) ((natDegree_le_totDeg P).trans hP)
    ((degX_le_totDeg Q).trans hQ) ((natDegree_le_totDeg Q).trans hQ)
private lemma eval_bivarSub_totDeg {F : Type u} [Field F] [DecidableEq F] {P Q : F[X][Y]} {d : ℕ}
    (hP : totDeg P ≤ d) (hQ : totDeg Q ≤ d) : (bivarSubProg P Q d d).eval = P - Q :=
  eval_bivarSubProg P Q d d ((degX_le_totDeg P).trans hP) ((natDegree_le_totDeg P).trans hP)
    ((degX_le_totDeg Q).trans hQ) ((natDegree_le_totDeg Q).trans hQ)
private lemma eval_bivarMul_totDeg {F : Type u} [Field F] [DecidableEq F] {P Q : F[X][Y]}
    {d₁ d₂ : ℕ} (hP : totDeg P ≤ d₁) (hQ : totDeg Q ≤ d₂) :
    (bivarMulProg P Q d₁ d₁ d₂ d₂).eval = P * Q :=
  eval_bivarMulProg P Q d₁ d₁ d₂ d₂ ((degX_le_totDeg P).trans hP)
    ((natDegree_le_totDeg P).trans hP) ((degX_le_totDeg Q).trans hQ)
    ((natDegree_le_totDeg Q).trans hQ)

/-- When `totDeg P, totDeg g, totDeg h, totDeg a, totDeg b ≤ d`, `henselQuadStepProg` evaluates
to `Polynomial.Bivariate.henselQuadStep P g h a b`. -/
theorem eval_henselQuadStepProg {F : Type u} [Field F] [DecidableEq F]
    (P g h a b : F[X][Y]) (d : ℕ) (hdP : totDeg P ≤ d) (hdg : totDeg g ≤ d)
    (hdh : totDeg h ≤ d) (hda : totDeg a ≤ d) (hdb : totDeg b ≤ d) :
    (henselQuadStepProg P g h a b d).eval = henselQuadStep P g h a b := by
  let e := P - g * h; let g' := g + b * e; let h' := h + a * e; let q := a * g' + b * h' - 1
  have hgh : totDeg (g * h) ≤ 2 * d := (totDeg_mul_le g h).trans (by omega)
  have he : totDeg e ≤ 2 * d := (totDeg_sub_le P _).trans (max_le (by omega) hgh)
  have hbe : totDeg (b * e) ≤ 3 * d := (totDeg_mul_le b e).trans (by omega)
  have hg' : totDeg g' ≤ 3 * d := (totDeg_add_le g _).trans (max_le (by omega) hbe)
  have hae : totDeg (a * e) ≤ 3 * d := (totDeg_mul_le a e).trans (by omega)
  have hh' : totDeg h' ≤ 3 * d := (totDeg_add_le h _).trans (max_le (by omega) hae)
  have hag' : totDeg (a * g') ≤ 4 * d := (totDeg_mul_le a g').trans (by omega)
  have hbh' : totDeg (b * h') ≤ 4 * d := (totDeg_mul_le b h').trans (by omega)
  have hs : totDeg (a * g' + b * h') ≤ 4 * d := (totDeg_add_le _ _).trans (max_le hag' hbh')
  have h1 : totDeg (1 : F[X][Y]) ≤ 4 * d := by simp
  have hq : totDeg q ≤ 4 * d := (totDeg_sub_le _ 1).trans (max_le hs h1)
  have haq : totDeg (a * q) ≤ 5 * d := (totDeg_mul_le a q).trans (by omega)
  have hbq : totDeg (b * q) ≤ 5 * d := (totDeg_mul_le b q).trans (by omega)
  simp only [henselQuadStepProg, FieldProg.eval_bind, FieldProg.eval_map,
    eval_bivarMul_totDeg hdg hdh, eval_bivarSub_totDeg (hdP.trans (by omega)) hgh,
    eval_bivarMul_totDeg hdb he, eval_bivarAdd_totDeg (hdg.trans (by omega)) hbe,
    eval_bivarMul_totDeg hda he, eval_bivarAdd_totDeg (hdh.trans (by omega)) hae,
    eval_bivarMul_totDeg hda hg', eval_bivarMul_totDeg hdb hh',
    eval_bivarAdd_totDeg hag' hbh', eval_bivarSub_totDeg hs h1,
    eval_bivarMul_totDeg hda hq, eval_bivarSub_totDeg (hda.trans (by omega)) haq,
    eval_bivarMul_totDeg hdb hq, eval_bivarSub_totDeg (hdb.trans (by omega)) hbq,
    henselQuadStep_def, e, g', h', q]

/-- Single quadratic Hensel step `henselQuadStepProg P g h a b d` executes at most
`14000 * (d + 1) ^ 4` elementary field operations. -/
theorem cost_henselQuadStepProg {F : Type u} [Field F] [DecidableEq F]
    (P g h a b : F[X][Y]) (d : ℕ) :
    (henselQuadStepProg P g h a b d).cost ≤ 14000 * (d + 1) ^ 4 := by
  have h24 : (d + 1) ^ 2 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos d) (by decide)
  have hm : ∀ (Q₁ Q₂ : F[X][Y]) (k : ℕ), k ≤ 4 →
      (bivarMulProg Q₁ Q₂ d d (k * d) (k * d)).cost ≤ 1875 * (d + 1) ^ 4 := fun Q₁ Q₂ k hk ↦ by
    have hle : d + k * d + 1 ≤ 5 * (d + 1) := by have := Nat.mul_le_mul_right d hk; omega
    exact (cost_bivarMulProg Q₁ Q₂ d d (k * d) (k * d)).trans ((Nat.mul_le_mul
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hle 2)) (Nat.pow_le_pow_left hle 2)).trans_eq
      (by ring))
  have hgrid : ∀ k ≤ 5, (k * d + 1) * (k * d + 1) ≤ 25 * (d + 1) ^ 4 := fun k hk ↦ by
    have hle : k * d + 1 ≤ 5 * (d + 1) := by have := Nat.mul_le_mul_right d hk; omega
    exact (Nat.mul_le_mul hle hle).trans (by nlinarith)
  have ha_le : ∀ (Q₁ Q₂ : F[X][Y]) (k : ℕ), k ≤ 5 →
      (bivarAddProg Q₁ Q₂ (k * d) (k * d)).cost ≤ 25 * (d + 1) ^ 4 :=
    fun Q₁ Q₂ k hk ↦ (cost_bivarAddProg Q₁ Q₂ _ _).trans (hgrid k hk)
  have hs_le : ∀ (Q₁ Q₂ : F[X][Y]) (k : ℕ), k ≤ 5 →
      (bivarSubProg Q₁ Q₂ (k * d) (k * d)).cost ≤ 25 * (d + 1) ^ 4 :=
    fun Q₁ Q₂ k hk ↦ (cost_bivarSubProg Q₁ Q₂ _ _).trans (hgrid k hk)
  simp only [henselQuadStepProg, FieldProg.cost_bind, FieldProg.cost_map]
  refine (Nat.add_le_add (by simpa using hm g h 1 (by decide)) (Nat.add_le_add
    (hs_le _ _ 2 (by decide)) (Nat.add_le_add (hm _ _ 2 (by decide)) (Nat.add_le_add
    (ha_le _ _ 3 (by decide)) (Nat.add_le_add (hm _ _ 2 (by decide)) (Nat.add_le_add
    (ha_le _ _ 3 (by decide)) (Nat.add_le_add (hm _ _ 3 (by decide)) (Nat.add_le_add
    (hm _ _ 3 (by decide)) (Nat.add_le_add (ha_le _ _ 4 (by decide)) (Nat.add_le_add
    (hs_le _ _ 4 (by decide)) (Nat.add_le_add (hm _ _ 4 (by decide)) (Nat.add_le_add
    (hs_le _ _ 5 (by decide)) (Nat.add_le_add (hm _ _ 4 (by decide))
    (hs_le _ _ 5 (by decide))))))))))))))).trans (by omega)

/-- Complete paper-facing Hensel lifting lemma (`\label{lem:HL}` parts (1), (2), and (3)):
`henselQuadStepProg` deterministically computes lifted factors and Bézout multipliers modulo
`bivarXIdeal α (2 * m)`, satisfies uniqueness up to `1 ± u` (`u ∈ bivarXIdeal α m`), and runs in
polynomial bit-complexity over any finite field `F`. -/
theorem hensel_lifting_lemma {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (P g h a b : F[X][Y]) (α : F) (m d : ℕ)
    (he : P - g * h ∈ bivarXIdeal α m) (hbez : a * g + b * h - 1 ∈ bivarXIdeal α m)
    (hdP : totDeg P ≤ d) (hdg : totDeg g ≤ d) (hdh : totDeg h ≤ d)
    (hda : totDeg a ≤ d) (hdb : totDeg b ≤ d) :
    let out := (henselQuadStepProg P g h a b d).eval
    P - out.1 * out.2.1 ∈ bivarXIdeal α (2 * m) ∧ out.1 - g ∈ bivarXIdeal α m ∧
      out.2.1 - h ∈ bivarXIdeal α m ∧
      out.2.2.1 * out.1 + out.2.2.2 * out.2.1 - 1 ∈ bivarXIdeal α (2 * m) ∧
      (∀ g_star h_star : F[X][Y], P - g_star * h_star ∈ bivarXIdeal α (2 * m) →
        g_star - g ∈ bivarXIdeal α m → h_star - h ∈ bivarXIdeal α m →
        ∃ u ∈ bivarXIdeal α m, g_star - out.1 * (1 + u) ∈ bivarXIdeal α (2 * m) ∧
          h_star - out.2.1 * (1 - u) ∈ bivarXIdeal α (2 * m)) ∧
      (henselQuadStepProg P g h a b d).bitCost ≤
        (14000 * (d + 1) ^ 4 + 1) * (fieldBitLen F) ^ 2 := by
  rw [eval_henselQuadStepProg P g h a b d hdP hdg hdh hda hdb]
  rw [← bivarXIdeal_one_pow] at he hbez
  obtain ⟨hP', hg', hh', hbez'⟩ := henselQuadStep_mem_pow he hbez
  rw [bivarXIdeal_one_pow] at hP' hg' hh' hbez'
  refine ⟨hP', hg', hh', hbez', fun g_star h_star hPs hgs hhs ↦ ?_,
    FieldProg.bitCost_le_of_cost_le _ (cost_henselQuadStepProg P g h a b d)⟩
  rw [← bivarXIdeal_one_pow] at hPs hgs hhs
  obtain ⟨hu, hgu, hhu⟩ := henselQuadStep_unique he hbez hPs hgs hhs
  rw [bivarXIdeal_one_pow] at hu hgu hhu; exact ⟨_, hu, hgu, hhu⟩

/-- Deterministic Bézout seeding for Hensel lifting: given coprime `g₀, h₀ ∈ F[X]` of degree `≤ d`,
computes `a₀, b₀ ∈ F[X]` via `polyExtGcdProg` and embeds `(g₀, h₀, a₀, b₀)` into `F[X][Y]`. -/
noncomputable def henselSeedProg {F : Type u} [Field F] (g₀ h₀ : F[X]) (d : ℕ) :
    FieldProg F (F[X][Y] × F[X][Y] × F[X][Y] × F[X][Y]) :=
  (polyExtGcdProg g₀ h₀ d d).map fun ruv ↦ (embedY g₀, embedY h₀, embedY ruv.2.1, embedY ruv.2.2)

/-- Specification of `henselSeedProg` for coprime univariate factors `g₀, h₀` with
`evalBivarXRingHom α P = g₀ * h₀`. -/
theorem henselSeedProg_spec {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α : F)
    (g₀ h₀ : F[X]) (d : ℕ) (hg₀ : g₀.natDegree ≤ d) (hh₀ : h₀.natDegree ≤ d)
    (hcop : IsCoprime g₀ h₀) (hnz : g₀ ≠ 0 ∨ h₀ ≠ 0) (hspecP : evalBivarXRingHom α P = g₀ * h₀) :
    let s := (henselSeedProg g₀ h₀ d).eval
    s.1 = embedY g₀ ∧ s.2.1 = embedY h₀ ∧ P - s.1 * s.2.1 ∈ bivarXIdeal α 1 ∧
      s.2.2.1 * s.1 + s.2.2.2 * s.2.1 - 1 ∈ bivarXIdeal α 1 ∧
      totDeg s.1 ≤ d ∧ totDeg s.2.1 ≤ d ∧ totDeg s.2.2.1 ≤ d ∧ totDeg s.2.2.2 ≤ d := by
  obtain ⟨hbez, hgg, hgh, _, _, hmon, hu_deg, hv_deg, _, _⟩ := polyExtGcdProg_spec g₀ h₀ d d hg₀ hh₀
  set ruv := (polyExtGcdProg g₀ h₀ d d).eval
  have hg_unit : IsUnit ruv.1 := let ⟨s, t, hst⟩ := hcop
    isUnit_of_dvd_one (hst ▸ dvd_add (dvd_mul_of_dvd_right hgg s) (dvd_mul_of_dvd_right hgh t))
  have hg_one : ruv.1 = 1 := by
    have hm := hmon hnz
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hg_unit)]
      at hm ⊢
    exact congrArg C (by simpa using hm.leadingCoeff : ruv.1.coeff 0 = 1)
  have hP_mem : P - embedY g₀ * embedY h₀ ∈ bivarXIdeal α 1 := by
    rw [mem_bivarXIdeal_iff, pow_one, Polynomial.C_dvd_iff_dvd_coeff]; intro j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← coeff_evalBivarXRingHom, map_sub,
      map_mul, evalBivarXRingHom_embedY, evalBivarXRingHom_embedY, hspecP, sub_self, coeff_zero]
  have hbez_bivar : embedY ruv.2.1 * embedY g₀ + embedY ruv.2.2 * embedY h₀ - 1 = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, hbez, hg_one, map_one, sub_self]
  dsimp only [henselSeedProg]; rw [FieldProg.eval_map]
  exact ⟨rfl, rfl, hP_mem, hbez_bivar ▸ zero_mem _, (totDeg_embedY g₀).trans_le hg₀,
    (totDeg_embedY h₀).trans_le hh₀, (totDeg_embedY ruv.2.1).trans_le hu_deg,
    (totDeg_embedY ruv.2.2).trans_le hv_deg⟩

/-- Seeding program `henselSeedProg g₀ h₀ d` executes at most `60 * (2 * d + 1) ^ 3` field ops. -/
theorem cost_henselSeedProg {F : Type u} [Field F] [DecidableEq F] (g₀ h₀ : F[X]) (d : ℕ)
    (hg₀ : g₀.natDegree ≤ d) (hh₀ : h₀.natDegree ≤ d) :
    (henselSeedProg g₀ h₀ d).cost ≤ 60 * (2 * d + 1) ^ 3 := by
  simpa [henselSeedProg, two_mul] using cost_polyExtGcdProg g₀ h₀ d d hg₀ hh₀

/-- Iterated `t`-round quadratic Hensel lifting in `FieldProg F` matching
`Polynomial.Bivariate.henselQuadIter P g₀ h₀ a₀ b₀ t`. -/
noncomputable def henselQuadIterProg {F : Type u} [Field F] (P g₀ h₀ a₀ b₀ : F[X][Y]) (d : ℕ) :
    ℕ → FieldProg F (F[X][Y] × F[X][Y] × F[X][Y] × F[X][Y])
  | 0 => .pure (g₀, h₀, a₀, b₀)
  | i + 1 => (henselQuadIterProg P g₀ h₀ a₀ b₀ d i).bind fun st ↦
      henselQuadStepProg P st.1 st.2.1 st.2.2.1 st.2.2.2 (d * 5 ^ i)

/-- Correctness of `henselQuadIterProg` when `totDeg P, totDeg g₀, totDeg h₀, totDeg a₀, totDeg b₀`
are bounded by `d`. -/
theorem eval_henselQuadIterProg {F : Type u} [Field F] [DecidableEq F]
    (P g₀ h₀ a₀ b₀ : F[X][Y]) (d t : ℕ) (hdP : totDeg P ≤ d) (hdg₀ : totDeg g₀ ≤ d)
    (hdh₀ : totDeg h₀ ≤ d) (hda₀ : totDeg a₀ ≤ d) (hdb₀ : totDeg b₀ ≤ d) :
    (henselQuadIterProg P g₀ h₀ a₀ b₀ d t).eval = henselQuadIter P g₀ h₀ a₀ b₀ t := by
  induction t with
  | zero => simp [henselQuadIterProg]
  | succ i ih =>
    obtain ⟨hgi, hhi, hai, hbi⟩ := totDeg_henselQuadIter_le hdP hdg₀ hdh₀ hda₀ hdb₀ i
    rw [henselQuadIterProg, FieldProg.eval_bind, ih, eval_henselQuadStepProg P _ _ _ _ (d * 5 ^ i)
      (hdP.trans (Nat.le_mul_of_pos_right d (Nat.one_le_pow i 5 (by decide)))) hgi hhi hai hbi,
      henselQuadIter_succ]

/-- Iterated `t`-round Hensel lifting `henselQuadIterProg P g₀ h₀ a₀ b₀ d t` executes at most
`14000 * (t + 1) * (d * 5 ^ t + 1) ^ 4` elementary field operations. -/
theorem cost_henselQuadIterProg {F : Type u} [Field F] [DecidableEq F]
    (P g₀ h₀ a₀ b₀ : F[X][Y]) (d t : ℕ) :
    (henselQuadIterProg P g₀ h₀ a₀ b₀ d t).cost ≤ 14000 * (t + 1) * (d * 5 ^ t + 1) ^ 4 := by
  suffices ∀ k ≤ t, (henselQuadIterProg P g₀ h₀ a₀ b₀ d k).cost ≤
      k * (14000 * (d * 5 ^ t + 1) ^ 4) from
    (this t le_rfl).trans ((Nat.mul_le_mul_right _ (Nat.le_add_right t 1)).trans_eq (by ring))
  intro k hk; induction k with
  | zero => simp [henselQuadIterProg]
  | succ i ih =>
    rw [henselQuadIterProg, FieldProg.cost_bind]
    have hpow : d * 5 ^ i + 1 ≤ d * 5 ^ t + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))) 1
    exact (Nat.add_le_add (ih (by omega)) ((cost_henselQuadStepProg P _ _ _ _ (d * 5 ^ i)).trans
      (Nat.mul_le_mul_left 14000 (Nat.pow_le_pow_left hpow 4)))).trans_eq (by ring)

/-- Paper-facing degree bounds and bounded-degree unit uniqueness for iterative Hensel lifting. -/
theorem hensel_degree_bounds_and_uniqueness {F : Type u} [Field F] {α : F}
    {P g₀ h₀ a₀ b₀ : F[X][Y]} {d : ℕ}
    (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1) (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1)
    (hdP : totDeg P ≤ d) (hdg₀ : totDeg g₀ ≤ d) (hdh₀ : totDeg h₀ ≤ d)
    (hda₀ : totDeg a₀ ≤ d) (hdb₀ : totDeg b₀ ≤ d) :
    (∀ i : ℕ, let t := henselQuadIter P g₀ h₀ a₀ b₀ i
      P - t.1 * t.2.1 ∈ bivarXIdeal α (2 ^ i) ∧
        t.2.2.1 * t.1 + t.2.2.2 * t.2.1 - 1 ∈ bivarXIdeal α (2 ^ i) ∧
        totDeg t.1 ≤ d * 5 ^ i ∧ totDeg t.2.1 ≤ d * 5 ^ i ∧
        totDeg t.2.2.1 ≤ d * 5 ^ i ∧ totDeg t.2.2.2 ≤ d * 5 ^ i) ∧
    (∀ {D : ℕ} {g' h' : ℕ → F[X][Y]},
      (∀ i, totDeg (g' i) ≤ D) → (∀ i, totDeg (h' i) ≤ D) →
      (∀ i, P - g' i * h' i ∈ bivarXIdeal α (2 ^ i)) →
      (∀ i, g' (i + 1) - g' i ∈ bivarXIdeal α (2 ^ i)) →
      (∀ i, h' (i + 1) - h' i ∈ bivarXIdeal α (2 ^ i)) →
      g' 0 - g₀ ∈ bivarXIdeal α 1 → h' 0 - h₀ ∈ bivarXIdeal α 1 →
      ∃ u M : ℕ → F[X][Y], ∀ i : ℕ,
        let t := henselQuadIter P g₀ h₀ a₀ b₀ i
        let W := ∏ j ∈ Finset.range i, (1 + u j)
        u i ∈ bivarXIdeal α (2 ^ i) ∧ totDeg (u i) ≤ (d + D) * 10 ^ (i + 1) ∧
          totDeg W ≤ 2 * (d + D) * 10 ^ i ∧ totDeg (M i) ≤ 2 * (d + D) * 10 ^ i ∧
          W * M i - 1 ∈ bivarXIdeal α (2 ^ i) ∧ g' i - t.1 * W ∈ bivarXIdeal α (2 ^ i) ∧
          h' i - t.2.1 * M i ∈ bivarXIdeal α (2 ^ i) ∧
          h' i * W - t.2.1 ∈ bivarXIdeal α (2 ^ i)) :=
  ⟨fun i ↦ let ⟨hP, hb⟩ := henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ i
    let ⟨h1, h2, h3, h4⟩ := totDeg_henselQuadIter_le hdP hdg₀ hdh₀ hda₀ hdb₀ i
    ⟨hP, hb, h1, h2, h3, h4⟩,
    fun hdg' hdh' hP' hsg' hsh' hbg' hbh' ↦ exists_henselQuadIter_unit_factors hP₀ hbez₀ hdP hdg₀
      hdh₀ hda₀ hdb₀ hdg' hdh' hP' hsg' hsh' hbg' hbh'⟩

end Papers.arxiv_2511_05176
