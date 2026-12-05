module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.MvPolynomial.CommutingEval
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2509_14359.Basic

import PaperLib.Algebra.MvPolynomial.HasseDeriv
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Linear Projection Lifting and Dimensional Reduction for Hermite Interpolation

This module develops the lifting and dimensional-reduction machinery used throughout Hakopian and
Khachatryan (*On the extension of a class of Hermite multivariate interpolation problems*,
`arXiv:2509.14359`):

1. Linear-projection lifting (`\label{rem:XX'}`(ii)): if a problem $(\mathcal{N}, \mathcal{X})^k$
   is $n$-solvable and $\mathcal{X}$ is the image of $\tilde{\mathcal{X}}$ under a linear
   projection onto a subspace `L`, then $(\mathcal{N}, \tilde{\mathcal{X}})^k$ is also
   $n$-solvable.
2. Monotonicity of per-point parameter counts and degree-lowering via partial differentiation
   (`Papers.arxiv_2509_14359.isNSolvable_sub_one_of_isNSolvable`).
3. Coordinate insertion/lifting (`Papers.arxiv_2509_14359.isNSolvable_insertNth_zero`) and lifting
   along arbitrary surjective affine maps (`Papers.arxiv_2509_14359.isNSolvable_of_affineSurj`).
4. Coordinate restriction (`Papers.arxiv_2509_14359.isNSolvable_of_insertNth_zero`) and
   restriction along arbitrary injective affine maps
   (`Papers.arxiv_2509_14359.isNSolvable_of_affineInj`).

## Main declarations

* `Papers.arxiv_2509_14359.isNSolvable_of_linearProj`: `Remark \ref{rem:XX'}(ii)` lifting along
  any linear projection over a characteristic-zero field.
* `Papers.arxiv_2509_14359.pointParamCount_mono_right`,
  `Papers.arxiv_2509_14359.le_pointParamCount`: monotonicity and linear lower bound on
  $(d - 1)^{(k)}$.
* `Papers.arxiv_2509_14359.isNSolvable_sub_one_of_isNSolvable`: lowering degree and
  multiplicities by `1` preserves $n$-solvability.
* `Papers.arxiv_2509_14359.isNSolvable_insertNth_zero`,
  `Papers.arxiv_2509_14359.isNSolvable_of_affineSurj`: lifting $n$-solvability along coordinate
  embeddings and surjective affine maps.
* `Papers.arxiv_2509_14359.isNSolvable_of_insertNth_zero`,
  `Papers.arxiv_2509_14359.isNSolvable_of_affineInj`: restricting $n$-solvability along
  coordinate hyperplanes and injective affine maps.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{rem:XX'}` (ii) — `Papers.arxiv_2509_14359.isNSolvable_of_linearProj`

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial
open scoped Papers.arxiv_2509_14359

section Lifting

private lemma eval_map_poly_eval {k : ℕ} {K : Type*} [CommRing K]
    (a b : Fin k → K) (p : MvPolynomial (Fin k) K) (t : K) :
    (eval (fun j ↦ Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j))
      (map Polynomial.C p)).eval t =
      eval (fun j ↦ a j + t * b j) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, map_X, eval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hp, mul_comm t (b j)]

/-- **Remark 1.10(ii)**: if $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable and
each $x^{(i)}$ is the image of $\tilde{x}^{(i)}$ under a linear projection onto a subspace `L`, then
$(\mathcal{N}, \tilde{\mathcal{X}})^k$ is also $n$-solvable. -/
theorem isNSolvable_of_linearProj {k n : ℕ} {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    (m : ι → ℕ) (x xtilde : ι → (Fin k → K))
    (L : Submodule K (Fin k → K)) (P : (Fin k → K) →ₗ[K] (Fin k → K))
    (hP : LinearMap.IsProj L P) (hx : ∀ i, P (xtilde i) = x i) (hsol : IsNSolvable k n m x) :
    IsNSolvable k n m xtilde := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective (hermiteEvalMap k n m x)
    (LinearMap.range_eq_top.mpr hsol)
  let M_poly : Matrix (Param k m) (Param k m) (Polynomial K) :=
    Matrix.of fun u v ↦
      eval (fun j ↦ Polynomial.C (P (xtilde u.1) j) +
          Polynomial.X * Polynomial.C (xtilde u.1 j - P (xtilde u.1) j))
        (map Polynomial.C (multiPDeriv u.2.1 (r (Pi.basisFun K (Param k m) v)).1))
  let A (t : K) : Matrix (Param k m) (Param k m) K :=
    LinearMap.toMatrix (Pi.basisFun K (Param k m)) (Pi.basisFun K (Param k m))
      ((hermiteEvalMap k n m (fun i ↦ P (xtilde i) + t • (xtilde i - P (xtilde i)))).comp r)
  have hA_eq (t : K) : A t = M_poly.map (Polynomial.evalRingHom t) := by
    ext u v
    dsimp only [A, M_poly]
    rw [Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.of_apply, LinearMap.toMatrix_apply,
      LinearMap.comp_apply, Pi.basisFun_repr, hermiteEvalMap_apply]
    have hpt : (P (xtilde u.1) + t • (xtilde u.1 - P (xtilde u.1))) =
        fun j ↦ P (xtilde u.1) j + t * (xtilde u.1 j - P (xtilde u.1) j) := rfl
    rw [hpt, ← eval_map_poly_eval (P (xtilde u.1)) (fun j ↦ xtilde u.1 j - P (xtilde u.1) j) _ t]
  have hA0 : A 0 = 1 := by
    have hpts : (fun i ↦ P (xtilde i) + (0 : K) • (xtilde i - P (xtilde i))) = x := by
      ext i j
      simp [hx i]
    simp only [A, hpts]
    rw [hr, LinearMap.toMatrix_id]
  have hdet0 : M_poly.det.eval 0 = 1 := by
    have hmap : M_poly.det.eval 0 = (M_poly.map (Polynomial.evalRingHom 0)).det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      rfl
    rw [hmap, ← hA_eq 0, hA0, Matrix.det_one]
  have hdet_ne0 : M_poly.det ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero] at hdet0
    exact zero_ne_one hdet0
  let bad : Finset K := insert 0 M_poly.det.roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have ht0 : t ≠ 0 := fun h ↦ ht (Finset.mem_insert.mpr (Or.inl h))
  have hdet_t : (A t).det ≠ 0 := by
    rw [hA_eq t]
    have hmap : (M_poly.map (Polynomial.evalRingHom t)).det = M_poly.det.eval t := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      rfl
    rw [hmap]
    intro hrt
    apply ht
    exact Finset.mem_insert_of_mem
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdet_ne0).mpr hrt))
  have hsol_t : IsNSolvable k n m (fun i ↦ P (xtilde i) + t • (xtilde i - P (xtilde i))) := by
    set e := LinearMap.toMatrix (Pi.basisFun K (Param k m)) (Pi.basisFun K (Param k m))
    have hcomp_eq :
        ((hermiteEvalMap k n m (fun i ↦ P (xtilde i) + t • (xtilde i - P (xtilde i)))).comp r).comp
          (e.symm (A t)⁻¹) = LinearMap.id := by
      apply e.injective
      rw [LinearMap.toMatrix_comp (Pi.basisFun K (Param k m)) (Pi.basisFun K (Param k m))
        (Pi.basisFun K (Param k m)), e.apply_symm_apply, LinearMap.toMatrix_id]
      exact Matrix.mul_nonsing_inv (A t) hdet_t.isUnit
    intro Λ
    exact ⟨r (e.symm (A t)⁻¹ Λ), congrArg (· Λ) hcomp_eq⟩
  have hidem := hP.isIdempotentElem
  have hPP (z : Fin k → K) : P (P z) = P z := LinearMap.congr_fun hidem.eq z
  let et : (Fin k → K) ≃ₗ[K] (Fin k → K) :=
    { toFun := fun z ↦ P z + t • (z - P z)
      invFun := fun w ↦ P w + t⁻¹ • (w - P w)
      left_inv := fun z ↦ by
        dsimp only
        have hPtz : P (P z + t • (z - P z)) = P z := by
          simp [map_add, map_smul, map_sub, hPP]
        rw [hPtz, show P z + t • (z - P z) - P z = t • (z - P z) by abel,
          smul_smul, inv_mul_cancel₀ ht0, one_smul]
        abel
      right_inv := fun w ↦ by
        dsimp only
        have hPtw : P (P w + t⁻¹ • (w - P w)) = P w := by
          simp [map_add, map_smul, map_sub, hPP]
        rw [hPtw, show P w + t⁻¹ • (w - P w) - P w = t⁻¹ • (w - P w) by abel,
          smul_smul, mul_inv_cancel₀ ht0, one_smul]
        abel
      map_add' := fun a b ↦ by
        rw [map_add]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      map_smul' := fun c a ↦ by
        simp only [map_smul, RingHom.id_apply]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring }
  have hcomp : et.toAffineEquiv ∘ xtilde =
      fun i ↦ P (xtilde i) + t • (xtilde i - P (xtilde i)) := rfl
  rw [← hcomp] at hsol_t
  exact (isNSolvable_affineEquiv et.toAffineEquiv m xtilde).mp hsol_t

theorem pointParamCount_mono_right (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    pointParamCount k a ≤ pointParamCount k b := by
  rcases a with _ | a
  · simp
  · rcases b with _ | b
    · omega
    · rw [pointParamCount_def]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact Nat.choose_le_choose k (by omega)

theorem le_pointParamCount {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    d ≤ pointParamCount k d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · simp
    · have h1 := pointParamCount_succ_sub_self k (d + 1) hk
      rw [show d + 1 + 1 = d + 2 by omega] at h1
      have hpos : 1 ≤ pointParamCount (k - 1) (d + 2) := by
        rw [pointParamCount_def]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        exact Nat.choose_pos (Nat.le_add_left _ _)
      rw [show d + 1 + 1 = d + 2 by omega]
      omega

/-- Decreasing all multiplicities and the degree by `1` preserves solvability in dimension
`k ≥ 1`. -/
theorem isNSolvable_sub_one_of_isNSolvable {k n : ℕ} (hk : 1 ≤ k) {ι K : Type*} [Finite ι]
    [Field K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hsol : IsNSolvable k n m x) :
    IsNSolvable k (n - 1) (fun i ↦ m i - 1) x := by
  classical
  have := Fintype.ofFinite ι
  rcases n with _ | n
  · have hm_le1 : ∀ i, m i ≤ 1 := by
      intro i
      by_contra h2
      have hge2 : 2 ≤ m i := by omega
      have hcard := schemeCard_le_of_isNSolvable m x hsol
      have h2k : 2 ≤ pointParamCount k (m i) := by
        have hle := pointParamCount_mono_right k hge2
        have hpc2 : pointParamCount k 2 = k + 1 := by
          rw [pointParamCount_def]
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
          rw [add_comm 1 k, Nat.choose_succ_self_right]
        omega
      have hi_le : pointParamCount k (m i) ≤ schemeCard k m := by
        rw [schemeCard_def]
        exact Finset.single_le_sum (f := fun j ↦ pointParamCount k (m j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hchoose0 : (0 + k).choose k = 1 := by simp
      omega
    rw [isNSolvable_iff]
    intro Λ
    refine ⟨0, zero_mem _, fun i α hα ↦ ?_⟩
    have : m i - 1 = 0 := by have := hm_le1 i; omega
    omega
  · let j0 : Fin k := ⟨0, hk⟩
    rw [isNSolvable_iff] at hsol ⊢
    intro Λ
    let Λ' : (i : ι) → (γ : Fin k →₀ ℕ) → γ.degree < m i → K := fun i γ hγ ↦
      if h0 : 0 < γ j0 then
        have hdeg : (γ - Finsupp.single j0 1).degree < m i - 1 := by
          have hsub : γ = (γ - Finsupp.single j0 1) + Finsupp.single j0 1 := by
            ext u
            by_cases hu : u = j0
            · subst hu; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
              omega
            · simp [Ne.symm hu]
          have h1 : γ.degree = (γ - Finsupp.single j0 1).degree + 1 := by
            conv_lhs => rw [hsub]
            simp
          omega
        Λ i (γ - Finsupp.single j0 1) hdeg
      else 0
    obtain ⟨p, hp_deg, hp⟩ := hsol Λ'
    refine ⟨pderiv j0 p, ?_, fun i α hα ↦ ?_⟩
    · have hmem := multiPDeriv_mem_restrictTotalDegree (Finsupp.single j0 1) hp_deg
      rw [multiPDeriv_single, Function.iterate_one] at hmem
      simpa using hmem
    · rw [← congrFun (Function.iterate_one ⇑(pderiv j0)) p, ← multiPDeriv_single j0 1 p,
        ← multiPDeriv_add]
      have hdeg' : (α + Finsupp.single j0 (1 : ℕ)).degree < m i := by
        simp only [map_add, Finsupp.degree_single]
        omega
      have hval := hp i (α + Finsupp.single j0 (1 : ℕ)) hdeg'
      have hpos : 0 < (α + Finsupp.single j0 (1 : ℕ)) j0 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      dsimp only [Λ'] at hval
      simp only [hpos, ↓reduceDIte] at hval
      simpa using hval

private lemma pderiv_self_coordLift {k : ℕ} {K : Type*} [CommSemiring K]
    (j : Fin (k + 1)) (q : MvPolynomial (Fin k) K) :
    pderiv j (coordLift j q) = 0 := by
  change pderiv j (rename j.succAbove q) = 0
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a u ha =>
    rw [map_mul, rename_X, pderiv_mul, ha, zero_mul, zero_add, pderiv_X_of_ne]
    · simp
    · exact Fin.succAbove_ne j u

private lemma iterate_pderiv_self_mul_coordLift {k : ℕ} {K : Type*} [CommSemiring K]
    (j : Fin (k + 1)) (r₀ : ℕ) (a : MvPolynomial (Fin (k + 1)) K)
    (q : MvPolynomial (Fin k) K) :
    (pderiv j)^[r₀] (a * coordLift j q) = ((pderiv j)^[r₀] a) * coordLift j q := by
  induction r₀ generalizing a with
  | zero => rfl
  | succ r₀ ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_mul, pderiv_self_coordLift, mul_zero, add_zero,
      Function.iterate_succ_apply']

private lemma iterate_pderiv_C_mul {k : ℕ} {K : Type*} [CommSemiring K]
    (j : Fin (k + 1)) (r₀ : ℕ) (c : K) (a : MvPolynomial (Fin (k + 1)) K) :
    (pderiv j)^[r₀] (C c * a) = C c * (pderiv j)^[r₀] a := by
  induction r₀ generalizing a with
  | zero => rfl
  | succ r₀ ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_C_mul, Function.iterate_succ_apply']

private lemma iterate_pderiv_X_pow {k : ℕ} {K : Type*} [CommRing K]
    (j : Fin (k + 1)) (r₀ r : ℕ) :
    (r₀ ≤ r → (pderiv j)^[r₀] (X j ^ r : MvPolynomial (Fin (k + 1)) K) =
      C ((Nat.descFactorial r r₀ : ℕ) : K) * X j ^ (r - r₀)) ∧
      (r < r₀ → (pderiv j)^[r₀] (X j ^ r : MvPolynomial (Fin (k + 1)) K) = 0) := by
  have heq (a b : ℕ) :
      ((pderiv j)^[a] (X j ^ b : MvPolynomial (Fin (k + 1)) K)) =
        C ((Nat.descFactorial b a : ℕ) : K) * X j ^ (b - a) := by
    induction a generalizing b with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases le_or_gt a b with hab | hlt
      · rcases eq_or_lt_of_le hab with rfl | hlt'
        · simp [Nat.descFactorial_succ]
        · have hsub : b - a = (b - (a + 1)) + 1 := by omega
          have hpow : b - a - 1 = b - (a + 1) := by omega
          rw [pderiv_C_mul, hsub, pderiv_pow, pderiv_X_self, mul_one,
            Nat.descFactorial_succ, Nat.cast_mul, ← hsub, hpow]
          simp only [map_natCast, map_mul]
          ring
      · have h0 : Nat.descFactorial b a = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
        simp [h0]
  refine ⟨fun _ ↦ heq r₀ r, fun hlt ↦ ?_⟩
  rw [heq, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  simp

private lemma multiPDeriv_lift_X_pow_mul_coordLift {k : ℕ} {K : Type*} [CommSemiring K]
    (j : Fin (k + 1)) (β : Fin k →₀ ℕ) (r : ℕ) (c : K) (q : MvPolynomial (Fin k) K) :
    multiPDeriv (β.mapDomain j.succAbove) (C c * X j ^ r * coordLift j q) =
      C c * X j ^ r * coordLift j (multiPDeriv β q) := by
  rw [multiPDeriv_eq_smul_hasseDeriv, multiPDeriv_eq_smul_hasseDeriv]
  have hprod : (∏ i : Fin (k + 1), (β.mapDomain j.succAbove i).factorial) =
      ∏ u : Fin k, (β u).factorial := by
    rw [Fin.prod_univ_succAbove _ j]
    have hj0 : β.mapDomain j.succAbove j = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rw [Fin.range_succAbove]; simp)
    simp only [hj0, Nat.factorial_zero, one_mul]
    exact Finset.prod_congr rfl fun u _ ↦ by
      rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
  rw [hprod]
  have hhd (d : Fin k →₀ ℕ) (a : MvPolynomial (Fin k) K) :
      hasseDeriv (d.mapDomain j.succAbove) (C c * X j ^ r * coordLift j a) =
        C c * X j ^ r * coordLift j (hasseDeriv d a) := by
    change hasseDeriv (d.mapDomain j.succAbove) (C c * X j ^ r * rename j.succAbove a) =
      C c * X j ^ r * rename j.succAbove (hasseDeriv d a)
    induction d using Finsupp.induction with
    | zero => simp
    | single_add u m d hdu hm ih =>
      have hdisj1 : Disjoint (Finsupp.single u m).support d.support :=
        Finset.disjoint_of_subset_left Finsupp.support_single_subset
          (Finset.disjoint_singleton_left.mpr hdu)
      have hdisj2 : Disjoint (Finsupp.single (j.succAbove u) m).support
          (d.mapDomain j.succAbove).support := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        have hs1' : s = j.succAbove u := Finset.mem_singleton.mp (Finsupp.support_single_subset hs1)
        subst hs1'
        rw [Finsupp.mem_support_iff,
          Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective] at hs2
        exact hdu (Finsupp.mem_support_iff.mpr hs2)
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        ← hasseDeriv_apply_of_disjoint hdisj2, ← hasseDeriv_apply_of_disjoint hdisj1, ih]
      clear ih hdisj1 hdisj2
      set R₀ := hasseDeriv d a
      induction R₀ using MvPolynomial.induction_on' with
      | monomial e v =>
        simp only [rename_monomial, hasseDeriv_monomial]
        rw [X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial,
          monomial_mul_monomial, hasseDeriv_monomial]
        have hp1 :
            ((Finsupp.single (j.succAbove u) m).prod fun j_1 k_1 ↦
                ((Finsupp.single j r + e.mapDomain j.succAbove) j_1).choose k_1) =
              ((Finsupp.single j r + e.mapDomain j.succAbove) (j.succAbove u)).choose m :=
          Finsupp.prod_single_index (Nat.choose_zero_right _)
        have hp2 : ((Finsupp.single u m).prod fun j_1 k_1 ↦ (e j_1).choose k_1) =
            (e u).choose m :=
          Finsupp.prod_single_index (Nat.choose_zero_right _)
        rw [hp1, hp2]
        simp only [Finsupp.add_apply, Finsupp.single_apply, (Fin.succAbove_ne j u).symm, ↓reduceIte,
          zero_add, Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
        by_cases hle : m ≤ e u
        · have hexp_eq :
              Finsupp.single j r + e.mapDomain j.succAbove - Finsupp.single (j.succAbove u) m =
                Finsupp.single j r + (e - Finsupp.single u m).mapDomain j.succAbove := by
            ext s
            refine Fin.succAboveCases j ?_ (fun w ↦ ?_) s
            · have hj0 : e.mapDomain j.succAbove j = 0 :=
                Finsupp.mapDomain_of_notMem_range _ _ (by rw [Fin.range_succAbove]; simp)
              have hj1 : (e - Finsupp.single u m).mapDomain j.succAbove j = 0 :=
                Finsupp.mapDomain_of_notMem_range _ _ (by rw [Fin.range_succAbove]; simp)
              simp [hj0, hj1, (Fin.succAbove_ne j u).symm]
            · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                (Fin.succAbove_ne j w).symm, ↓reduceIte, zero_add,
                Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
              by_cases hwu : u = w
              · subst hwu; simp
              · have hne : j.succAbove u ≠ j.succAbove w := fun h ↦
                  hwu (Fin.succAbove_right_injective h)
                simp [hwu, hne]
          rw [hexp_eq]
          congr 1
          ring
        · have h0 : (e u).choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hle)
          simp [h0]
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, mul_add] at hp₁ hp₂ ⊢
        rw [hp₁, hp₂]
  rw [nsmul_eq_mul, nsmul_eq_mul, hhd]
  simp only [map_mul, map_natCast]
  ring

/-- If a scheme is `n`-solvable in dimension `k ≥ 1`, embedding its points in `Fin (k + 1) → K`
by inserting `0` at coordinate `j` preserves `n`-solvability. -/
theorem isNSolvable_insertNth_zero {k n : ℕ} (hk : 1 ≤ k) {ι K : Type*} [Finite ι] [Field K]
    [CharZero K] (j : Fin (k + 1)) (m : ι → ℕ) (y : ι → (Fin k → K))
    (hsol : IsNSolvable k n m y) :
    IsNSolvable (k + 1) n m (fun i ↦ j.insertNth 0 (y i)) := by
  classical
  have := Fintype.ofFinite ι
  have hsub : ∀ r : ℕ, IsNSolvable k (n - r) (fun i ↦ m i - r) y := by
    intro r
    induction r with
    | zero => simpa using hsol
    | succ r ih =>
      simpa [Nat.sub_sub] using isNSolvable_sub_one_of_isNSolvable hk _ y ih
  have hm_le_succ : ∀ i, m i ≤ n + 1 := by
    intro i
    by_contra hlt
    have hge : n + 2 ≤ m i := by omega
    have hcard := schemeCard_le_of_isNSolvable m y hsol
    have hi_le : pointParamCount k (m i) ≤ schemeCard k m := by
      rw [schemeCard_def]
      exact Finset.single_le_sum (f := fun s ↦ pointParamCount k (m s))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hmono : pointParamCount k (n + 2) ≤ pointParamCount k (m i) :=
      pointParamCount_mono_right k hge
    have hstrict : (n + k).choose k < pointParamCount k (n + 2) := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk
      rw [hk', add_comm 1 k']
      rw [pointParamCount_def]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      have hsub_le : n + 2 - 1 + (k' + 1) = (n + k' + 1) + 1 := by omega
      rw [hsub_le, Nat.choose_succ_succ (n + k' + 1) k', add_assoc n k' 1]
      exact lt_add_of_pos_left _ (Nat.choose_pos (by omega))
    omega
  rw [isNSolvable_iff]
  intro Λ
  let lift (β : Fin k →₀ ℕ) : Fin (k + 1) →₀ ℕ := β.mapDomain j.succAbove
  let restrict (α : Fin (k + 1) →₀ ℕ) : Fin k →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun u ↦ α (j.succAbove u)) (fun _ _ ↦ Finset.mem_univ _)
  have hsplit_alpha (α : Fin (k + 1) →₀ ℕ) :
      α = lift (restrict α) + Finsupp.single j (α j) := by
    ext u
    refine Fin.succAboveCases j ?_ (fun v ↦ ?_) u
    · have h0 : lift (restrict α) j = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rw [Fin.range_succAbove]; simp)
      simp [h0]
    · simp [lift, restrict, Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
        Finsupp.single_eq_of_ne (Fin.succAbove_ne j v)]
  have hdeg_split (α : Fin (k + 1) →₀ ℕ) : α.degree = (restrict α).degree + α j := by
    conv_lhs => rw [hsplit_alpha α]
    simp [lift, Finsupp.degree_mapDomain]
  have hq_exists (r : ℕ) :
      ∃ q : MvPolynomial (Fin k) K, q ∈ restrictTotalDegree (Fin k) K (n - r) ∧
        ∀ i (β : Fin k →₀ ℕ) (hβ : β.degree < m i - r),
          eval (y i) (multiPDeriv β q) =
            Λ i (lift β + Finsupp.single j r) (by
              have hr_deg : (lift β + Finsupp.single j r).degree = β.degree + r := by
                simp [lift, Finsupp.degree_mapDomain]
              omega) := by
    have hsr := hsub r
    rw [isNSolvable_iff] at hsr
    refine hsr fun i β hβ ↦ Λ i (lift β + Finsupp.single j r) (by
      have hr_deg : (lift β + Finsupp.single j r).degree = β.degree + r := by
        simp [lift, Finsupp.degree_mapDomain]
      omega)
  choose q hq_deg hq_eval using hq_exists
  let p : MvPolynomial (Fin (k + 1)) K :=
    ∑ r ∈ Finset.range (n + 1), C ((r.factorial : K)⁻¹) * X j ^ r * coordLift j (q r)
  refine ⟨p, ?_, fun i α hα ↦ ?_⟩
  · refine Submodule.sum_mem _ fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [mem_restrictTotalDegree]
    refine (totalDegree_mul _ _).trans ?_
    have hleft : (C ((r.factorial : K)⁻¹) * X j ^ r : MvPolynomial (Fin (k + 1)) K).totalDegree ≤
        r := by
      rw [← smul_eq_C_mul]
      exact (totalDegree_smul_le _ _).trans
        ((totalDegree_pow _ _).trans (by simp [totalDegree_X]))
    have hright : (coordLift (R := K) j (q r)).totalDegree ≤ n - r := by
      change (rename j.succAbove (q r)).totalDegree ≤ n - r
      exact (totalDegree_rename_le _ _).trans ((mem_restrictTotalDegree _ _ _).mp (hq_deg r))
    exact (add_le_add hleft hright).trans (by omega)
  · set r₀ := α j
    set β := restrict α
    have hr₀_lt_mi : r₀ < m i := by
      have := hdeg_split α
      omega
    have hr₀_le_n : r₀ ≤ n := by
      have := hm_le_succ i
      omega
    rw [map_sum]
    have hterm (r : ℕ) :
        eval (j.insertNth 0 (y i))
            (multiPDeriv α (C ((r.factorial : K)⁻¹) * X j ^ r * coordLift j (q r))) =
          if r = r₀ then Λ i α hα else 0 := by
      have hα_eq : α = lift β + Finsupp.single j r₀ := hsplit_alpha α
      have hmd :
          multiPDeriv α (C ((r.factorial : K)⁻¹) * X j ^ r * coordLift j (q r)) =
            multiPDeriv (lift β)
              (multiPDeriv (Finsupp.single j r₀)
                (C ((r.factorial : K)⁻¹) * X j ^ r * coordLift j (q r))) := by
        conv_lhs => rw [hα_eq]
        exact multiPDeriv_add _ _ _
      rw [hmd, multiPDeriv_single, iterate_pderiv_self_mul_coordLift,
        iterate_pderiv_C_mul]
      rcases lt_trichotomy r r₀ with hlt | rfl | hgt
      · simp [hlt.ne, (iterate_pderiv_X_pow j r₀ r).2 hlt]
      · simp only [↓reduceIte]
        rw [(iterate_pderiv_X_pow j r₀ r₀).1 le_rfl, Nat.descFactorial_self,
          Nat.sub_self, pow_zero, mul_one, ← C_mul]
        have heq_fac : (r₀.factorial : K)⁻¹ * (r₀.factorial : K) = 1 :=
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r₀))
        rw [heq_fac, map_one, one_mul]
        have hcl : multiPDeriv (lift β) (coordLift j (q r₀)) =
            coordLift j (multiPDeriv β (q r₀)) := by
          simpa using multiPDeriv_lift_X_pow_mul_coordLift j β 0 1 (q r₀)
        rw [hcl, eval_coordLift]
        have hcomp : j.insertNth 0 (y i) ∘ j.succAbove = y i := by
          ext u
          simp
        have hβ_deg : β.degree < m i - r₀ := by
          have hs := hdeg_split α
          change α.degree = β.degree + r₀ at hs
          omega
        rw [hcomp, hq_eval r₀ i β hβ_deg]
        congr 1
        exact hα_eq.symm
      · simp only [hgt.ne', ↓reduceIte]
        rw [(iterate_pderiv_X_pow j r₀ r).1 hgt.le, ← mul_assoc, ← C_mul,
          multiPDeriv_lift_X_pow_mul_coordLift]
        simp only [map_mul, map_pow, eval_X, Fin.insertNth_apply_same]
        rw [zero_pow (by omega), mul_zero, zero_mul]
    simp only [map_sum, hterm]
    simp [Finset.mem_range, Nat.lt_succ_of_le hr₀_le_n]

/-- Lifting $n$-solvability along any surjective affine map $\pi : \mathbb{K}^k \to \mathbb{K}^d$
with $1 \le d \le k$. -/
theorem isNSolvable_of_affineSurj {d k n : ℕ} (hd : 1 ≤ d) {ι K : Type*} [Finite ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (π : (Fin k → K) →ᵃ[K] (Fin d → K))
    (hπ : Function.Surjective π) (hsol : IsNSolvable d n m (π ∘ x)) :
    IsNSolvable k n m x := by
  have hk : d ≤ k := by
    have hfin := LinearMap.finrank_le_finrank_of_surjective
      (show Function.Surjective π.linear from fun w ↦ by
        obtain ⟨z, hz⟩ := hπ (w + π 0)
        refine ⟨z, ?_⟩
        have h := π.map_vadd 0 z
        rw [vadd_eq_add, add_zero, vadd_eq_add] at h
        have : π.linear z = π z - π 0 := eq_sub_of_add_eq h.symm
        rw [this, hz, add_sub_cancel_right])
    simpa using hfin
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  induction t generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    have hsurj_lin : Function.Surjective π.linear := fun w ↦ by
      obtain ⟨z, hz⟩ := hπ (w + π 0)
      refine ⟨z, ?_⟩
      have h := π.map_vadd 0 z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      have : π.linear z = π z - π 0 := eq_sub_of_add_eq h.symm
      rw [this, hz, add_sub_cancel_right]
    have hbij := LinearMap.injective_iff_surjective.mpr hsurj_lin
    let e_lin : (Fin k → K) ≃ₗ[K] (Fin k → K) :=
      LinearEquiv.ofBijective π.linear ⟨hbij, hsurj_lin⟩
    let e : (Fin k → K) ≃ᵃ[K] (Fin k → K) :=
      e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K (π 0))
    have he_eq : e ∘ x = π ∘ x := by
      ext i j
      have h := π.map_vadd 0 (x i)
      simp only [vadd_eq_add, add_zero] at h
      have he_lin : e_lin (x i) = π.linear (x i) := rfl
      change (e_lin (x i) +ᵥ π 0) j = π (x i) j
      rw [he_lin, vadd_eq_add, ← congrFun h j]
    rw [← he_eq] at hsol
    exact (isNSolvable_affineEquiv e m x).mp hsol
  | succ t ih =>
    have hkd : k = (d + t) + 1 := by omega
    subst hkd
    let k' := d + t
    let π_lin : (Fin (k' + 1) → K) →ₗ[K] (Fin d → K) := π.linear
    have hsurj_lin : Function.Surjective π_lin := fun w ↦ by
      obtain ⟨z, hz⟩ := hπ (w + π 0)
      refine ⟨z, ?_⟩
      have h := π.map_vadd 0 z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      have : π.linear z = π z - π 0 := eq_sub_of_add_eq h.symm
      rw [this, hz, add_sub_cancel_right]
    have hker_pos : 0 < Module.finrank K (LinearMap.ker π_lin) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker π_lin
      rw [LinearMap.range_eq_top.mpr hsurj_lin, finrank_top] at hrk
      simp only [Module.finrank_fin_fun] at hrk
      omega
    have hnt : Nontrivial (LinearMap.ker π_lin) := Module.finrank_pos_iff.mp hker_pos
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker π_lin)
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    have hex_j : ∃ j : Fin (k' + 1), v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨j, hvj⟩ := hex_j
    let ψ : (Fin (k' + 1) → K) →ₗ[K] (Fin k' → K) :=
      { toFun := fun z u ↦ z (j.succAbove u) - (z j / v j) * v (j.succAbove u)
        map_add' := fun a b ↦ by
          ext u; simp only [Pi.add_apply]; ring
        map_smul' := fun c a ↦ by
          ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let P_ins : (Fin k' → K) →ₗ[K] (Fin (k' + 1) → K) :=
      { toFun := fun u ↦ j.insertNth 0 u
        map_add' := fun a b ↦ by
          ext i; refine Fin.succAboveCases j ?_ (fun u ↦ ?_) i <;> simp
        map_smul' := fun c a ↦ by
          ext i; refine Fin.succAboveCases j ?_ (fun u ↦ ?_) i <;> simp }
    let π' : (Fin k' → K) →ᵃ[K] (Fin d → K) := π.comp P_ins.toAffineMap
    have hP_proj (z : Fin (k' + 1) → K) :
        P_ins (ψ z) = z - (z j / v j) • v := by
      ext i
      refine Fin.succAboveCases j ?_ (fun u ↦ ?_) i
      · simp [P_ins, div_mul_cancel₀ _ hvj]
      · simp [P_ins, ψ]
    have hπ'_eq (z : Fin (k' + 1) → K) : π' (ψ z) = π z := by
      dsimp only [π', AffineMap.comp_apply, LinearMap.coe_toAffineMap]
      rw [hP_proj z]
      have hsub := π.map_vadd z (-(z j / v j) • v)
      simp only [vadd_eq_add] at hsub
      have hv0' : π.linear v = 0 := LinearMap.mem_ker.mp hv_ker
      calc
        π (z - (z j / v j) • v) = π ((-(z j / v j)) • v + z) := by
          rw [sub_eq_add_neg, add_comm z, neg_smul]
        _ = π.linear ((-(z j / v j)) • v) + π z := hsub
        _ = π z := by rw [map_smul, hv0', smul_zero, zero_add]
    have hsurj_π' : Function.Surjective π' := fun w ↦ by
      obtain ⟨z, hz⟩ := hπ w
      exact ⟨ψ z, (hπ'_eq z).trans hz⟩
    have hsol_ψ : IsNSolvable k' n m (ψ ∘ x) := by
      refine ih (ψ ∘ x) π' hsurj_π' ?_ (by omega) rfl
      have hcomp : π' ∘ (ψ ∘ x) = π ∘ x := by
        ext i u
        exact congrFun (hπ'_eq (x i)) u
      rwa [hcomp]
    have hsol_ins : IsNSolvable (k' + 1) n m (fun i ↦ P_ins (ψ (x i))) :=
      isNSolvable_insertNth_zero (by omega) j m (ψ ∘ x) hsol_ψ
    let P : (Fin (k' + 1) → K) →ₗ[K] (Fin (k' + 1) → K) := P_ins.comp ψ
    have hP_idem : IsIdempotentElem P := by
      apply LinearMap.ext
      intro z
      have hψ_ins (u : Fin k' → K) : ψ (P_ins u) = u := by
        ext v'
        simp [ψ, P_ins]
      change P (P z) = P z
      simp [P, hψ_ins]
    exact isNSolvable_of_linearProj m (fun i ↦ P_ins (ψ (x i))) x
      (LinearMap.range P) P ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP_idem)
      (fun i ↦ rfl) hsol_ins

private lemma coordSubst_pderiv_succAbove {k : ℕ} {K : Type*} [CommRing K]
    (j : Fin (k + 1)) (a : K) (u : Fin k) (P : MvPolynomial (Fin (k + 1)) K) :
    coordSubst j a (pderiv (j.succAbove u) P) = pderiv u (coordSubst j a P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [pderiv_mul, map_add, map_mul, hp]
    congr 1
    obtain h | ⟨w, rfl⟩ := Fin.eq_self_or_eq_succAbove j v
    · simp [h, pderiv_X_of_ne (Fin.succAbove_ne j u).symm]
    · simp only [coordSubst_X_succAbove, pderiv_X]
      by_cases huw : u = w
      · subst huw; simp
      · have hne : j.succAbove u ≠ j.succAbove w := fun h ↦ huw (Fin.succAbove_right_injective h)
        simp [huw, hne]

private lemma coordSubst_iterate_pderiv_succAbove {k : ℕ} {K : Type*} [CommRing K]
    (j : Fin (k + 1)) (a : K) (u : Fin k) (m : ℕ) (P : MvPolynomial (Fin (k + 1)) K) :
    coordSubst j a ((pderiv (j.succAbove u))^[m] P) = (pderiv u)^[m] (coordSubst j a P) := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      coordSubst_pderiv_succAbove]

private lemma coordSubst_multiPDeriv_lift {k : ℕ} {K : Type*} [CommRing K]
    (j : Fin (k + 1)) (a : K) (β : Fin k →₀ ℕ) (P : MvPolynomial (Fin (k + 1)) K) :
    multiPDeriv β (coordSubst j a P) =
      coordSubst j a (multiPDeriv (β.mapDomain j.succAbove) P) := by
  induction β using Finsupp.induction generalizing P with
  | zero => simp
  | single_add u m β hβ hm ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm, multiPDeriv_add,
      add_comm (Finsupp.single (j.succAbove u) m), multiPDeriv_add, multiPDeriv_single,
      multiPDeriv_single, ← coordSubst_iterate_pderiv_succAbove, ih]

/-- Restricting $n$-solvability from `Fin (k + 1) → K` to `Fin k → K` when a coordinate is zero. -/
theorem isNSolvable_of_insertNth_zero {k n : ℕ} {ι K : Type*} [Field K]
    (j : Fin (k + 1)) (m : ι → ℕ) (y : ι → (Fin k → K))
    (hsol : IsNSolvable (k + 1) n m (fun i ↦ j.insertNth 0 (y i))) :
    IsNSolvable k n m y := by
  classical
  rw [isNSolvable_iff] at hsol ⊢
  intro Λ
  let lift (β : Fin k →₀ ℕ) : Fin (k + 1) →₀ ℕ := β.mapDomain j.succAbove
  let restrict (α : Fin (k + 1) →₀ ℕ) : Fin k →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun u ↦ α (j.succAbove u)) (fun _ _ ↦ Finset.mem_univ _)
  let Λ' : (i : ι) → (α : Fin (k + 1) →₀ ℕ) → α.degree < m i → K := fun i α hα ↦
    if h0 : α j = 0 then
      have hdeg : (restrict α).degree < m i := by
        have hle : (restrict α).degree ≤ α.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          change ∑ u : Fin k, α (j.succAbove u) ≤ ∑ v : Fin (k + 1), α v
          rw [Fin.sum_univ_succAbove _ j]
          omega
        omega
      Λ i (restrict α) hdeg
    else 0
  obtain ⟨P, hP_deg, hP⟩ := hsol Λ'
  refine ⟨coordSubst j 0 P, ?_, fun i β hβ ↦ ?_⟩
  · change aeval (j.insertNth (C (0 : K)) X) P ∈ restrictTotalDegree (Fin k) K n
    refine aeval_mem_restrictTotalDegree (fun r ↦ ?_) hP_deg
    refine Fin.succAboveCases j ?_ (fun u ↦ ?_) r
    · simp
    · simp [totalDegree_X]
  · rw [coordSubst_multiPDeriv_lift, eval_coordSubst]
    have hdeg' : (lift β).degree < m i := by simpa [lift, Finsupp.degree_mapDomain] using hβ
    have hval := hP i (lift β) hdeg'
    have hj0 : lift β j = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rw [Fin.range_succAbove]; simp)
    dsimp only [Λ'] at hval
    simp only [hj0, ↓reduceDIte] at hval
    have hres : restrict (lift β) = β := by
      ext u
      simp [restrict, lift, Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
    convert hval using 2
    exact hres.symm

/-- Restricting $n$-solvability along any injective affine map
$\varphi : \mathbb{K}^d \hookrightarrow \mathbb{K}^k$. -/
theorem isNSolvable_of_affineInj {d k n : ℕ} {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    (m : ι → ℕ) (y : ι → (Fin d → K)) (φ : (Fin d → K) →ᵃ[K] (Fin k → K))
    (hφ : Function.Injective φ) (hsol : IsNSolvable k n m (φ ∘ y)) :
    IsNSolvable d n m y := by
  have hk : d ≤ k := by
    have hinj : Function.Injective φ.linear := fun u v huv ↦ hφ (by
      have h1 := φ.map_vadd 0 u
      have h2 := φ.map_vadd 0 v
      simp only [vadd_eq_add, add_zero] at h1 h2
      rw [h1, h2, huv])
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  induction t generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    have hinj_lin : Function.Injective φ.linear := fun u v huv ↦ hφ (by
      have h1 := φ.map_vadd 0 u
      have h2 := φ.map_vadd 0 v
      simp only [vadd_eq_add, add_zero] at h1 h2
      rw [h1, h2, huv])
    have hsurj_lin := LinearMap.injective_iff_surjective.mp hinj_lin
    let e_lin : (Fin k → K) ≃ₗ[K] (Fin k → K) :=
      LinearEquiv.ofBijective φ.linear ⟨hinj_lin, hsurj_lin⟩
    let e : (Fin k → K) ≃ᵃ[K] (Fin k → K) :=
      e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K (φ 0))
    have he_eq : e ∘ y = φ ∘ y := by
      ext i j
      have h := φ.map_vadd 0 (y i)
      simp only [vadd_eq_add, add_zero] at h
      have he_lin : e_lin (y i) = φ.linear (y i) := rfl
      change (e_lin (y i) +ᵥ φ 0) j = φ (y i) j
      rw [he_lin, vadd_eq_add, ← congrFun h j]
    rw [← he_eq] at hsol
    exact (isNSolvable_affineEquiv e m y).mp hsol
  | succ t ih =>
    have hkd : k = (d + t) + 1 := by omega
    subst hkd
    let k' := d + t
    let W : Submodule K (Fin (k' + 1) → K) := LinearMap.range φ.linear
    have hW_fin : Module.finrank K W < k' + 1 := by
      calc
        Module.finrank K W ≤ Module.finrank K (Fin d → K) :=
          LinearMap.finrank_range_le φ.linear
        _ = d := Module.finrank_fin_fun K
        _ < k' + 1 := by omega
    have hW_ne : W ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hW_fin
      omega
    obtain ⟨v, hv_not⟩ := SetLike.exists_notMem_of_ne_top W hW_ne
    have hmk_ne : W.mkQ v ≠ 0 := fun h ↦ hv_not ((Submodule.Quotient.mk_eq_zero W).mp h)
    let b := Module.Free.chooseBasis K ((Fin (k' + 1) → K) ⧸ W)
    have hex_idx : ∃ idx, b.repr (W.mkQ v) idx ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hmk_ne
      exact b.repr.injective (Finsupp.ext fun idx ↦ by simpa using hall idx)
    obtain ⟨idx, hidx⟩ := hex_idx
    let f : (Fin (k' + 1) → K) →ₗ[K] K := (b.coord idx).comp W.mkQ
    have hfW : ∀ u, f (φ.linear u) = 0 := fun u ↦ by
      change b.repr (W.mkQ (φ.linear u)) idx = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (LinearMap.mem_range_self _ u),
        map_zero, Finsupp.zero_apply]
    have hfv : f v ≠ 0 := hidx
    have hex_j : ∃ j : Fin (k' + 1), f (Pi.single j 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hfv
      have hv_sum : v = ∑ j : Fin (k' + 1), v j • Pi.single (M := fun _ ↦ K) j 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_sum]
      simp [map_sum, map_smul, hall]
    obtain ⟨j, hfj⟩ := hex_j
    let a : K := f (Pi.single j 1)
    let c : K := f (φ 0)
    have hupd_add (z : Fin (k' + 1) → K) (t₀ : K) :
        Function.update z j t₀ = z + (t₀ - z j) • Pi.single j 1 := by
      ext s
      by_cases hs : s = j
      · subst hs; simp
      · simp [hs]
    let E_lin : (Fin (k' + 1) → K) ≃ₗ[K] (Fin (k' + 1) → K) :=
      { toFun := fun z ↦ Function.update z j (f z)
        invFun := fun w ↦ Function.update w j (w j + (w j - f w) / a)
        left_inv := fun z ↦ by
          have hw : Function.update z j (f z) = z + (f z - z j) • Pi.single j 1 := hupd_add z _
          have hfw : f (Function.update z j (f z)) = f z + (f z - z j) * a := by
            rw [hw, map_add, map_smul, smul_eq_mul]
          have hval : Function.update z j (f z) j +
              (Function.update z j (f z) j - f (Function.update z j (f z))) / a = z j := by
            rw [Function.update_self, hfw, show f z - (f z + (f z - z j) * a) = -(f z - z j) * a
              by ring, mul_div_cancel_right₀ _ hfj]
            ring
          dsimp only
          rw [hval]
          ext s
          by_cases hs : s = j
          · subst hs; simp
          · simp [hs]
        right_inv := fun w ↦ by
          have hz : Function.update w j (w j + (w j - f w) / a) =
              w + ((w j - f w) / a) • Pi.single j 1 := by
            simpa using hupd_add w (w j + (w j - f w) / a)
          have hfz : f (Function.update w j (w j + (w j - f w) / a)) = w j := by
            rw [hz, map_add, map_smul, smul_eq_mul]
            change f w + (w j - f w) / a * a = w j
            rw [div_mul_cancel₀ _ hfj]
            ring
          dsimp only
          rw [hfz]
          ext s
          by_cases hs : s = j
          · subst hs; simp
          · simp [hs]
        map_add' := fun x y ↦ by
          ext r
          by_cases hr : r = j <;> simp [hr, map_add]
        map_smul' := fun s x ↦ by
          ext r
          by_cases hr : r = j <;> simp [hr, map_smul] }
    let E : (Fin (k' + 1) → K) ≃ᵃ[K] (Fin (k' + 1) → K) :=
      E_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K (Pi.single j (-c)))
    let π₀ : (Fin (k' + 1) → K) →ₗ[K] (Fin k' → K) :=
      { toFun := fun z u ↦ z (j.succAbove u)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hE_eq (u : Fin d → K) : E (φ u) = j.insertNth 0 (π₀ (φ u)) := by
      have hfφ : f (φ u) = c := by
        have h := φ.map_vadd 0 u
        simp only [vadd_eq_add, add_zero] at h
        rw [h, map_add, hfW u, zero_add]
      ext r
      refine Fin.succAboveCases j ?_ (fun w ↦ ?_) r
      · simp [E, E_lin, Pi.single_eq_same, hfφ]
      · simp [E, E_lin, π₀, Fin.succAbove_ne j w]
    have hsol_E : IsNSolvable (k' + 1) n m (fun i ↦ j.insertNth 0 (π₀ (φ (y i)))) := by
      have hfun : (fun i ↦ j.insertNth 0 (π₀ (φ (y i)))) = E ∘ (φ ∘ y) := by
        ext i r; exact (congrFun (hE_eq (y i)) r).symm
      rw [hfun]
      exact (isNSolvable_affineEquiv E m (φ ∘ y)).mpr hsol
    have hsol_π₀ : IsNSolvable k' n m ((π₀.toAffineMap.comp φ) ∘ y) :=
      isNSolvable_of_insertNth_zero j m (fun i ↦ π₀ (φ (y i))) hsol_E
    have hinj_π₀ : Function.Injective (π₀.toAffineMap.comp φ) := by
      intro u₁ u₂ hu
      apply hφ
      apply E.injective
      rw [hE_eq u₁, hE_eq u₂]
      exact congrArg (j.insertNth 0) hu
    exact ih (π₀.toAffineMap.comp φ) hinj_π₀ hsol_π₀ (by omega) rfl

end Lifting

end Papers.arxiv_2509_14359
