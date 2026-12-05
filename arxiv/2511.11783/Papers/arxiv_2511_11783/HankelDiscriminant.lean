module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa Cortadellas Benitez, Carlos
   D'Andrea, Ana Belen de Felipe, Joel Hurtado Moreno, M. Eulalia Montoro, "On the effective
   Pourchet's Theorem", arXiv:2511.11783, https://arxiv.org/abs/2511.11783. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RealClosure.HermiteTraceForm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature

import PaperLib.RingTheory.AdjoinRoot.Localization
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Newton–Hankel Matrices, Root Counting, Perturbation Positivity, and Parametric Discriminants

This module formalizes the polynomial root-counting and perturbation results from Section 2
(`\label{back}`) of *On the effective Pourchet's Theorem* (`arXiv:2511.11783`):

1. **Newton root power sums and Hankel matrices** (`newtonPowerSum`, `newtonHankelMatrix`,
   `newtonHankelMatrix_eq_hermiteMatrix`, `algebraMap_newtonPowerSum_eq_sum_aroots`):
   the `k`-th root power sum `s_k` defined via the algebra trace on `AdjoinRoot f` and the
   `(deg f) × (deg f)` Hankel matrix `S_f = (s_{i+j})`, which coincides with
   `Polynomial.hermiteMatrix f 1` and agrees over any algebraically closed extension with the
   power sums of the roots counted with multiplicity.
2. **Jacobi–Hermite root-counting theorem** (`Theorem \ref{hankel}`,
   `rank_newtonHankelMatrix_eq_card_rootSet`, `signature_newtonHankelMatrix_eq_card_real_roots`,
   `squarefree_no_real_roots_iff_newtonHankel`): over `ℂ` the rank of `S_f` equals the number of
   distinct roots of `f`, over `ℝ` the signature of `S_f` equals the number of distinct real
   roots of `f`, and for `deg f > 0`, `f` is square-free with no real roots iff `det S_f ≠ 0` and
   `signature S_f = 0`.
3. **Positivity under small perturbations** (`Proposition \ref{kont}` & `Remark \ref{susi}`,
   `pos_add_smul_of_squarefree_pos`, `exists_dyadic_bound_pos_sub`): if `f ∈ ℝ[X]` is square-free
   and strictly positive on `ℝ` and `deg g ≤ deg f`, then `f + ε g > 0` on `ℝ` for all sufficiently
   small `ε > 0`; for `f, g ∈ ℚ[X]`, there exists `l₀` such that `f - 2^{-2l} g > 0` on `ℝ` for
   all `l ≥ l₀`.
4. **Discriminant of a linear pencil** (`Proposition \ref{dis}`, `paramDiscrPoly`,
   `eval_paramDiscrPoly`, `paramDiscrPoly_coeff_top`, `paramDiscrPoly_ne_zero`,
   `exists_bound_paramDiscrPoly_pow_two_ne_zero`): the `(2d - 1) × (2d - 1)` Sylvester determinant
   of `λ f(x) + g(x)` and its `x`-derivative is a nonzero polynomial in `λ` of degree `2d - 1`
   with top coefficient `(-1)^{d(d-1)/2} lc(f) disc(f)` whenever `f` is square-free of degree
   `d > 0` and `deg g ≤ d`, hence is nonzero at `λ = 2^{2l}` for all sufficiently large `l`.

## Source correspondence

- `\label{back}` (lines 305–328): `newtonPowerSum`, `newtonHankelMatrix`,
  `newtonHankelMatrix_eq_hermiteMatrix`, `algebraMap_newtonPowerSum_eq_sum_aroots`.
- `Theorem \ref{hankel}`: `rank_newtonHankelMatrix_eq_card_rootSet`,
  `signature_newtonHankelMatrix_eq_card_real_roots`, `squarefree_no_real_roots_iff_newtonHankel`.
- `Proposition \ref{kont}`: `pos_add_smul_of_squarefree_pos`,
  `pos_add_smul_of_squarefree_pos_nonneg`.
- `Remark \ref{susi}`: `exists_dyadic_bound_pos_sub`.
- `Proposition \ref{dis}`: `paramDiscrPoly`, `eval_paramDiscrPoly`,
  `paramDiscrPoly_coeff_top`, `paramDiscrPoly_ne_zero`,
  `exists_bound_paramDiscrPoly_pow_two_ne_zero`.
-/

@[expose] public section

open Polynomial Matrix
open scoped TensorProduct

namespace Papers.arxiv_2511_11783

/-! ### Newton Root Power Sums and Hankel Matrix -/

section NewtonHankel

/-- The `k`-th Newton root power sum `s_k = ∑_{j=1}^d λ_j^k` of a polynomial `f : K[X]`,
defined canonically as the algebra trace of `(AdjoinRoot.root f) ^ k` on `AdjoinRoot f`. -/
noncomputable def newtonPowerSum {K : Type*} [Field K] (f : K[X]) (k : ℕ) : K :=
  Algebra.trace K (AdjoinRoot f) (AdjoinRoot.root f ^ k)

/-- Definitional unfolding of `newtonPowerSum`. -/
theorem newtonPowerSum_def {K : Type*} [Field K] (f : K[X]) (k : ℕ) :
    newtonPowerSum f k = Algebra.trace K (AdjoinRoot f) (AdjoinRoot.root f ^ k) := rfl

/-- The `deg(f) × deg(f)` Newton–Hankel matrix `S_f` whose `(i, j)`-th entry is `s_{i+j}`. -/
noncomputable def newtonHankelMatrix {K : Type*} [Field K] (f : K[X]) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  Matrix.of fun i j ↦ newtonPowerSum f (i.val + j.val)

/-- Definitional unfolding of `newtonHankelMatrix`. -/
theorem newtonHankelMatrix_def {K : Type*} [Field K] (f : K[X]) :
    newtonHankelMatrix f = Matrix.of fun i j ↦ newtonPowerSum f (i.val + j.val) := rfl

/-- Entry formula for `newtonHankelMatrix`. -/
@[simp, grind =] theorem newtonHankelMatrix_apply {K : Type*} [Field K] (f : K[X])
    (i j : Fin f.natDegree) :
    newtonHankelMatrix f i j = newtonPowerSum f (i.val + j.val) := rfl

/-- The Newton–Hankel matrix `S_f` is symmetric. -/
theorem newtonHankelMatrix_isSymm {K : Type*} [Field K] (f : K[X]) :
    (newtonHankelMatrix f).IsSymm := by
  ext i j
  simp [add_comm]

/-- `newtonHankelMatrix f` coincides with `Polynomial.hermiteMatrix f 1`. -/
theorem newtonHankelMatrix_eq_hermiteMatrix {K : Type*} [Field K] (f : K[X]) :
    newtonHankelMatrix f = Polynomial.hermiteMatrix f 1 := by
  ext i j
  simp [newtonHankelMatrix_apply, newtonPowerSum_def, Polynomial.hermiteMatrix_apply,
    AdjoinRoot.mk_X]

private lemma newtonPowerSum_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f : K[X]} (hf : f ≠ 0) (k : ℕ) :
    algebraMap K L (newtonPowerSum f k) = newtonPowerSum (f.map (algebraMap K L)) k := by
  have : Module.Free K (AdjoinRoot f) := .of_basis (AdjoinRoot.powerBasisAux hf)
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  let pT := f.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := K)).toRingHom
  let e : L ⊗[K] AdjoinRoot f ≃ₐ[L] AdjoinRoot (f.map (algebraMap K L)) :=
    (AdjoinRoot.tensorAlgEquiv f pT rfl).trans
      (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid K L L) pT (f.map (algebraMap K L))
        (Associated.of_eq (by rw [Polynomial.map_map]; congr 1; ext x; simp [Algebra.smul_def])))
  have hroot : e (1 ⊗ₜ[K] AdjoinRoot.root f) = AdjoinRoot.root (f.map (algebraMap K L)) := by
    rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root,
      AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  rw [newtonPowerSum_def, newtonPowerSum_def, ← TauCeti.Algebra.trace_baseChange_tmul,
    ← Algebra.trace_eq_of_algEquiv e, ← one_pow k, ← Algebra.TensorProduct.tmul_pow,
    map_pow, hroot]

private lemma newtonPowerSum_eq_sum_roots_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {p : L[X]} (hp : p ≠ 0) (k : ℕ) :
    newtonPowerSum p k = (p.roots.map (· ^ k)).sum := by
  induction p using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hp
  | @h1 u hu =>
    obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
    have : Subsingleton (AdjoinRoot (C c)) := Ideal.Quotient.subsingleton_iff.mpr
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hu)
    simp [newtonPowerSum_def, Subsingleton.elim (AdjoinRoot.root (C c) ^ k) 0]
  | @hpr g m hprime =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have : Subsingleton (AdjoinRoot (1 : L[X])) := Ideal.Quotient.subsingleton_iff.mpr
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) isUnit_one)
      simp [newtonPowerSum_def, Subsingleton.elim (AdjoinRoot.root (1 : L[X]) ^ k) 0]
    · have hg0 : g ≠ 0 := hprime.ne_zero
      have hd1 : g.natDegree = 1 :=
        (IsAlgClosed.splits g).natDegree_eq_one_of_irreducible hprime.irreducible
      set α : L := -g.coeff 0 / g.leadingCoeff
      have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      have hg_eq : g = C g.leadingCoeff * (X - C α) := by
        have h1 : g = C g.leadingCoeff * X + C (g.coeff 0) := by
          calc g = C (g.coeff 1) * X + C (g.coeff 0) := eq_X_add_C_of_natDegree_le_one hd1.le
            _ = C g.leadingCoeff * X + C (g.coeff 0) := by rw [leadingCoeff, hd1]
        conv_lhs => rw [h1]
        rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hlc, C_neg, sub_neg_eq_add]
      obtain ⟨u, hu⟩ := isUnit_C.mpr hlc.isUnit
      have hassoc : Associated (X - C α) g := ⟨u, by rw [hu, mul_comm, ← hg_eq]⟩
      let eA : AdjoinRoot g ≃ₐ[L] AdjoinRoot (X - C α) :=
        AdjoinRoot.algEquivOfAssociated L g (X - C α) hassoc.symm
      have he_root : eA (AdjoinRoot.root g) = AdjoinRoot.root (X - C α) := by
        change AdjoinRoot.algEquivOfAssociated L g (X - C α) hassoc.symm (AdjoinRoot.mk g X) =
          AdjoinRoot.mk (X - C α) X
        exact AdjoinRoot.algHomOfDvd_mk hassoc.dvd X
      let eL : AdjoinRoot (X - C α) ≃ₐ[L] L := quotientSpanXSubCAlgEquiv α
      have heL_root : eL (AdjoinRoot.root (X - C α)) = α :=
        (quotientSpanXSubCAlgEquiv_mk α X).trans eval_X
      have htr_g : Algebra.trace L (AdjoinRoot g) (AdjoinRoot.root g ^ k) = α ^ k := by
        rw [← Algebra.trace_eq_of_algEquiv (eA.trans eL), map_pow, AlgEquiv.trans_apply,
          he_root, heL_root, Algebra.trace_self, LinearMap.id_apply]
      rw [newtonPowerSum_def, ← AdjoinRoot.mk_X (f := g ^ m), ← map_pow,
        Algebra.trace_adjoinRoot_pow_mk hg0 m (X ^ k), map_pow, AdjoinRoot.mk_X, htr_g,
        roots_pow, hg_eq, roots_C_mul _ hlc, roots_X_sub_C, Multiset.nsmul_singleton,
        Multiset.map_replicate, Multiset.sum_replicate]
  | @hcp g₁ g₂ hrel ih₁ ih₂ =>
    have hg₁ : g₁ ≠ 0 := left_ne_zero_of_mul hp
    have hg₂ : g₂ ≠ 0 := right_ne_zero_of_mul hp
    have : Module.Free L (AdjoinRoot g₁) := .of_basis (AdjoinRoot.powerBasisAux hg₁)
    have : Module.Finite L (AdjoinRoot g₁) := (AdjoinRoot.powerBasis hg₁).finite
    have : Module.Free L (AdjoinRoot g₂) := .of_basis (AdjoinRoot.powerBasisAux hg₂)
    have : Module.Finite L (AdjoinRoot g₂) := (AdjoinRoot.powerBasis hg₂).finite
    let e := AdjoinRoot.mulCoprimeAlgEquiv hrel.isCoprime
    have he_mk : e (AdjoinRoot.mk (g₁ * g₂) (X ^ k)) =
        (AdjoinRoot.mk g₁ (X ^ k), AdjoinRoot.mk g₂ (X ^ k)) :=
      AdjoinRoot.mulCoprimeAlgEquiv_mk hrel.isCoprime (X ^ k)
    have htr1 : Algebra.trace L (AdjoinRoot g₁) (AdjoinRoot.mk g₁ (X ^ k)) =
        newtonPowerSum g₁ k := by simp [newtonPowerSum_def, AdjoinRoot.mk_X]
    have htr2 : Algebra.trace L (AdjoinRoot g₂) (AdjoinRoot.mk g₂ (X ^ k)) =
        newtonPowerSum g₂ k := by simp [newtonPowerSum_def, AdjoinRoot.mk_X]
    rw [newtonPowerSum_def, ← AdjoinRoot.mk_X (f := g₁ * g₂), ← map_pow,
      ← Algebra.trace_eq_of_algEquiv e, he_mk, Algebra.trace_prod_apply, htr1, htr2,
      ih₁ hg₁, ih₂ hg₂, roots_mul hp, Multiset.map_add, Multiset.sum_add]

/-- Over any algebraically closed extension `L` of `K`, the image of `newtonPowerSum f k` equals
the sum of the `k`-th powers of the roots of `f` in `L` counted with multiplicity. -/
theorem algebraMap_newtonPowerSum_eq_sum_aroots {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {f : K[X]} (hf : f ≠ 0) (k : ℕ) :
    algebraMap K L (newtonPowerSum f k) = ((f.aroots L).map (· ^ k)).sum := by
  rw [newtonPowerSum_map hf k,
    newtonPowerSum_eq_sum_roots_of_isAlgClosed (Polynomial.map_ne_zero hf) k, aroots_def]

/-- Over an algebraically closed field `K`, `newtonPowerSum f k` equals the sum of the `k`-th
powers of the roots of `f` counted with multiplicity. -/
theorem newtonPowerSum_eq_sum_aroots {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hf : f ≠ 0) (k : ℕ) :
    newtonPowerSum f k = ((f.aroots K).map (· ^ k)).sum := by
  simpa using algebraMap_newtonPowerSum_eq_sum_aroots (K := K) (L := K) hf k

end NewtonHankel

/-! ### Jacobi–Hermite Root-Counting Theorem (`Theorem \ref{hankel}`) -/

section JacobiHermite

/-- **Theorem `\ref{hankel}` (complex rank)**: for a nonzero polynomial `f ∈ ℂ[X]`, the rank of
its Newton–Hankel matrix `S_f` equals the number of distinct complex roots of `f`. -/
theorem rank_newtonHankelMatrix_eq_card_rootSet {f : ℂ[X]} (hf : f ≠ 0) :
    (newtonHankelMatrix f).rank = (f.rootSet ℂ).ncard := by
  classical
  let s : Finset ℂ := f.roots.toFinset
  have hncard : (f.rootSet ℂ).ncard = s.card := by
    rw [rootSet_def, Set.ncard_coe_finset]
    simp [s, aroots_def]
  rw [hncard]
  let e : Fin s.card ≃ s := s.equivFin.symm
  let r : Fin s.card → ℂ := fun j ↦ (e j).1
  let m : Fin s.card → ℂ := fun j ↦ (f.roots.count (r j) : ℂ)
  let V : Matrix (Fin s.card) (Fin f.natDegree) ℂ := Matrix.of fun j i ↦ (r j) ^ i.val
  have hfact : newtonHankelMatrix f = Vᵀ * Matrix.diagonal m * V := by
    have har : f.aroots ℂ = f.roots := by
      rw [aroots_def]; exact congrArg Polynomial.roots Polynomial.map_id
    ext i₁ i₂
    have hmat_entry : (Vᵀ * Matrix.diagonal m * V) i₁ i₂ =
        ∑ j : Fin s.card, m j * (r j) ^ (i₁.val + i₂.val) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, V,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    have hsum_s : (f.roots.map (· ^ (i₁.val + i₂.val))).sum =
        ∑ z ∈ s, (f.roots.count z : ℂ) * z ^ (i₁.val + i₂.val) := by
      rw [Finset.sum_multiset_map_count f.roots]
      simp only [s, nsmul_eq_mul]
    rw [newtonHankelMatrix_apply, newtonPowerSum_eq_sum_aroots hf, har, hsum_s, hmat_entry,
      ← Finset.sum_coe_sort s, ← e.sum_comp]
  have hs_le : s.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)
  have hupper : (newtonHankelMatrix f).rank ≤ s.card := by
    rw [hfact, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width Vᵀ).trans (by simp))
  have hlower : s.card ≤ (newtonHankelMatrix f).rank := by
    let ι : Fin s.card → Fin f.natDegree := Fin.castLE hs_le
    let W : Matrix (Fin s.card) (Fin s.card) ℂ := Matrix.vandermonde r
    have hsub : (newtonHankelMatrix f).submatrix ι ι = Wᵀ * Matrix.diagonal m * W := by
      ext a b
      rw [hfact]
      simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, V, W, ι, Function.swap]
    have hr_inj : Function.Injective r := Subtype.val_injective.comp e.injective
    have hW_det : W.det ≠ 0 := by
      rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (hr_inj.ne (Finset.mem_Ioi.mp hj).ne')
    have hm_det : (Matrix.diagonal m).det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro j _
      have hj_mem : r j ∈ f.roots := Multiset.mem_toFinset.mp (e j).2
      exact Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr hj_mem)
    have hdet_sub : ((newtonHankelMatrix f).submatrix ι ι).det ≠ 0 := by
      rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hW_det hm_det) hW_det
    have hsub_eq : (newtonHankelMatrix f).submatrix ι ι =
        ((1 : Matrix (Fin f.natDegree) (Fin f.natDegree) ℂ).submatrix ι id) *
          newtonHankelMatrix f *
          ((1 : Matrix (Fin f.natDegree) (Fin f.natDegree) ℂ).submatrix id ι) := by
      ext a b
      simp [Matrix.mul_apply, Matrix.one_apply]
    have hrank_sub :
        ((newtonHankelMatrix f).submatrix ι ι).rank ≤ (newtonHankelMatrix f).rank := by
      rw [hsub_eq]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hrank_eq : ((newtonHankelMatrix f).submatrix ι ι).rank = s.card := by
      simpa using Matrix.rank_of_det_ne_zero hdet_sub
    omega
  exact le_antisymm hupper hlower

/-- **Theorem `\ref{hankel}` (real signature)**: for a nonzero polynomial `f ∈ ℝ[X]`, the
signature of its Newton–Hankel matrix `S_f` equals the number of distinct real roots of `f`. -/
theorem signature_newtonHankelMatrix_eq_card_real_roots {f : ℝ[X]} (hf : f ≠ 0) :
    (newtonHankelMatrix f).signature = ((f.roots.toFinset).card : ℤ) := by
  rw [newtonHankelMatrix_eq_hermiteMatrix,
    Polynomial.signature_hermiteMatrix_eq_tarskiQuery (R := ℝ) hf 1,
    Polynomial.map_one, Polynomial.tarskiQuery_one_right]
  simp

private lemma det_newtonHankelMatrix_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f : K[X]} (hf : f ≠ 0) :
    (newtonHankelMatrix (f.map (algebraMap K L))).det =
      algebraMap K L (newtonHankelMatrix f).det := by
  have hdeg : (f.map (algebraMap K L)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap K L)) f
  let e : Fin (f.map (algebraMap K L)).natDegree ≃ Fin f.natDegree := finCongr hdeg
  have hmat : (newtonHankelMatrix (f.map (algebraMap K L))).reindex e e =
      (algebraMap K L).mapMatrix (newtonHankelMatrix f) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      newtonHankelMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact (newtonPowerSum_map hf (i.val + j.val)).symm
  rw [← Matrix.det_reindex_self e, hmat, ← RingHom.map_det]

private lemma squarefree_iff_separable_of_charZero {K : Type*} [Field K] [CharZero K]
    {f : K[X]} (hf0 : f ≠ 0) : Squarefree f ↔ f.Separable := by
  refine ⟨fun hsf ↦ ?_, Polynomial.Separable.squarefree⟩
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hf0
  | @h1 u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact (Polynomial.separable_C c).mpr hc
  | @hpr g m hprime =>
    rcases m with _ | _ | m
    · simp [Polynomial.separable_one]
    · simpa using hprime.irreducible.separable
    · exact absurd (hsf g ⟨g ^ m, by ring⟩) hprime.not_isUnit
  | @hcp g₁ g₂ hrel ih₁ ih₂ =>
    exact (ih₁ (left_ne_zero_of_mul hf0) (hsf.squarefree_of_dvd (dvd_mul_right _ _))).mul
      (ih₂ (right_ne_zero_of_mul hf0) (hsf.squarefree_of_dvd (dvd_mul_left _ _))) hrel.isCoprime

private lemma det_newtonHankelMatrix_ne_zero_iff_squarefree {f : ℝ[X]} (hf : f ≠ 0) :
    (newtonHankelMatrix f).det ≠ 0 ↔ Squarefree f := by
  let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hfC : fC ≠ 0 := Polynomial.map_ne_zero hf
  have hdet_iff : (newtonHankelMatrix f).det ≠ 0 ↔ (newtonHankelMatrix fC).det ≠ 0 := by
    rw [det_newtonHankelMatrix_map hf, _root_.map_ne_zero]
  have hrank_iff :
      (newtonHankelMatrix fC).det ≠ 0 ↔ (newtonHankelMatrix fC).rank = fC.natDegree := by
    refine ⟨fun h ↦ by simpa using Matrix.rank_of_det_ne_zero h, fun h ↦ ?_⟩
    have hrange : LinearMap.range (newtonHankelMatrix fC).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using h)
    have hinj : Function.Injective (newtonHankelMatrix fC).mulVecLin :=
      LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hrange)
    by_contra h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hv_mul))
  have har : fC.aroots ℂ = fC.roots := by
    rw [aroots_def]; exact congrArg Polynomial.roots Polynomial.map_id
  rw [hdet_iff, hrank_iff, rank_newtonHankelMatrix_eq_card_rootSet hfC, rootSet_def,
    Set.ncard_coe_finset, har]
  have hsplit : fC.Splits := IsAlgClosed.splits fC
  rw [hsplit.natDegree_eq_card_roots, Multiset.toFinset_card_eq_card_iff_nodup,
    Polynomial.nodup_roots_iff_of_splits hfC hsplit, Polynomial.separable_map,
    ← squarefree_iff_separable_of_charZero hf]

/-- **Theorem `\ref{hankel}` (square-free positivity criterion)**: a polynomial `f ∈ ℝ[X]` of
positive degree is square-free with no real roots if and only if its Newton–Hankel matrix has
nonzero determinant and zero signature. -/
theorem squarefree_no_real_roots_iff_newtonHankel {f : ℝ[X]} (hd : 0 < f.natDegree) :
    Squarefree f ∧ (∀ t : ℝ, f.eval t ≠ 0) ↔
      (newtonHankelMatrix f).det ≠ 0 ∧ (newtonHankelMatrix f).signature = 0 := by
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt hd
  rw [det_newtonHankelMatrix_ne_zero_iff_squarefree hf,
    signature_newtonHankelMatrix_eq_card_real_roots hf, Nat.cast_eq_zero,
    Finset.card_eq_zero, Multiset.toFinset_eq_empty, Polynomial.roots_eq_zero_iff_not_isRoot hf]
  simp [IsRoot.def]

end JacobiHermite

/-! ### Positivity under Small Perturbations (`Proposition \ref{kont}` & `Remark \ref{susi}`) -/

section PerturbationPositivity

private noncomputable def companionMatrix {K : Type*} [Field K] (p : K[X]) (d : ℕ) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦
    if j.val + 1 = d then -p.coeff i.val / p.leadingCoeff
    else if i.val = j.val + 1 then 1 else 0

private lemma toMatrix_pow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K M)
    (φ : M →ₗ[K] M) (k : ℕ) :
    (φ ^ k).toMatrix b b = (φ.toMatrix b b) ^ k := by
  induction k with
  | zero => simp [LinearMap.toMatrix_one]
  | succ k ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]

private lemma newtonPowerSum_eq_trace_companionMatrix_pow {K : Type*} [Field K]
    {p : K[X]} {d : ℕ} (hd : 0 < d) (hdeg : p.natDegree = d) (k : ℕ) :
    newtonPowerSum p k = Matrix.trace (companionMatrix p d ^ k) := by
  subst hdeg
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hd
  let pb := AdjoinRoot.powerBasisAux hp
  have hpb (j : Fin p.natDegree) : pb j = AdjoinRoot.root p ^ j.val :=
    (AdjoinRoot.powerBasis hp).basis_eq_pow j
  have hmul_mat : (Algebra.lmul K (AdjoinRoot p) (AdjoinRoot.root p)).toMatrix pb pb =
      companionMatrix p p.natDegree := by
    ext i j
    rw [LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hpb j,
      ← pow_succ']
    by_cases hj : j.val + 1 = p.natDegree
    · have haeval : Polynomial.aeval (AdjoinRoot.root p) p = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ p.coeff m • AdjoinRoot.root p ^ m)] at haeval
      have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
      have hpow_d : AdjoinRoot.root p ^ (j.val + 1) =
          ∑ m : Fin p.natDegree, (-p.coeff m.val / p.leadingCoeff) • pb m := by
        have hsum_pb : ∑ m : Fin p.natDegree, p.coeff m.val • AdjoinRoot.root p ^ m.val =
            ∑ m : Fin p.natDegree, p.coeff m.val • pb m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hpb m]
        rw [hsum_pb] at haeval
        conv_lhs at haeval => arg 2; rw [← leadingCoeff, ← hj]
        have heq1 : algebraMap K (AdjoinRoot p) p.leadingCoeff *
            AdjoinRoot.root p ^ (j.val + 1) =
            - ∑ m : Fin p.natDegree, p.coeff m.val • pb m := by
          rw [← Algebra.smul_def]
          exact eq_neg_of_add_eq_zero_right haeval
        calc AdjoinRoot.root p ^ (j.val + 1)
            = algebraMap K (AdjoinRoot p) p.leadingCoeff⁻¹ *
                (algebraMap K (AdjoinRoot p) p.leadingCoeff *
                  AdjoinRoot.root p ^ (j.val + 1)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]
          _ = ∑ m : Fin p.natDegree, (-p.coeff m.val / p.leadingCoeff) • pb m := by
              rw [heq1, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [div_eq_mul_inv, neg_mul, neg_smul, mul_comm (p.coeff m.val), mul_smul,
                Algebra.smul_def, Algebra.smul_def]
      rw [hpow_d, map_sum]
      simp [pb.repr_self, Finsupp.single_apply, companionMatrix, hj, eq_comm]
    · have hlt : j.val + 1 < p.natDegree := by omega
      have hbasis : AdjoinRoot.root p ^ (j.val + 1) = pb ⟨j.val + 1, hlt⟩ :=
        (hpb ⟨j.val + 1, hlt⟩).symm
      rw [hbasis, pb.repr_self, Finsupp.single_apply]
      simp [companionMatrix, hj, Fin.ext_iff, eq_comm]
  rw [newtonPowerSum_def, Algebra.trace_apply, map_pow,
    LinearMap.trace_eq_matrix_trace K pb, toMatrix_pow, hmul_mat]

private lemma continuousAt_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (a : α) (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (a : α) (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_newtonPowerSum_add_smul {f g : ℝ[X]}
    (hd : 0 < f.natDegree) (hdeg : g.natDegree ≤ f.natDegree) (k : ℕ) :
    ContinuousAt (fun s : ℝ ↦ newtonPowerSum (f + C s * g) k) 0 := by
  let d := f.natDegree
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  let M (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦
      if j.val + 1 = d then -(f.coeff i.val + s * g.coeff i.val) / (f.coeff d + s * g.coeff d)
      else if i.val = j.val + 1 then 1 else 0
  have hM_cont : ContinuousAt M 0 := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    dsimp [M]
    split_ifs
    · refine ContinuousAt.div ?_ ?_ (by simpa [d] using hlc)
      · exact (continuous_const.add (continuous_id.mul continuous_const)).neg.continuousAt
      · exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    · exact continuousAt_const
    · exact continuousAt_const
  have hev : ∀ᶠ s : ℝ in nhds 0,
      newtonPowerSum (f + C s * g) k = Matrix.trace (M s ^ k) := by
    have hopen : IsOpen {s : ℝ | f.coeff d + s * g.coeff d ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_id.mul continuous_const))
    filter_upwards [hopen.mem_nhds (by simpa [d] using hlc)] with s hs_coeff
    have hdeg_s : (f + C s * g).natDegree = d := by
      refine le_antisymm ((natDegree_add_le _ _).trans
        (max_le le_rfl ((natDegree_C_mul_le _ _).trans hdeg))) ?_
      refine le_natDegree_of_ne_zero ?_
      simpa using hs_coeff
    have hcomp_eq : companionMatrix (f + C s * g) d = M s := by
      ext i j
      simp only [companionMatrix, M, Matrix.of_apply, coeff_add, coeff_C_mul]
      split_ifs with h1
      · congr 2
        rw [leadingCoeff, hdeg_s, coeff_add, coeff_C_mul]
      · rfl
      · rfl
    rw [newtonPowerSum_eq_trace_companionMatrix_pow (by omega) hdeg_s k, hcomp_eq]
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
  exact continuousAt_finset_sum Finset.univ _ 0 fun m _ ↦
    continuousAt_pi.mp (continuousAt_pi.mp (hM_cont.pow k) m) m

private abbrev leadingPrincipalSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k ≤ n) : Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

private noncomputable def schurComplement {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ A i.succ j.succ - (A 0 0)⁻¹ * (A i.succ 0 * A 0 j.succ)

private lemma schurComplement_isSymm {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsSymm) :
    (schurComplement A).IsSymm := by
  ext i j
  simp only [schurComplement, Matrix.transpose_apply, Matrix.of_apply]
  rw [Matrix.IsSymm.apply hA i.succ j.succ, Matrix.IsSymm.apply hA i.succ 0,
    Matrix.IsSymm.apply hA 0 j.succ]
  ring

private lemma schurComplement_congr {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsSymm) (hA00 : A 0 0 ≠ 0) :
    let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
    let P : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun i _ ↦ -(A 0 0)⁻¹ * A i.succ 0) 1
    P.det = 1 ∧ P * A.submatrix e e * Pᵀ = Matrix.fromBlocks !![A 0 0] 0 0 (schurComplement A) := by
  intro e P
  have he_inl : e (Sum.inl 0) = 0 := Fin.ext rfl
  have he_inr (i : Fin m) : e (Sum.inr i) = i.succ := Fin.ext (by simp [e])
  refine ⟨by simp [P], ?_⟩
  ext (i | i) (j | j)
  · fin_cases i; fin_cases j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type, he_inl]
  · fin_cases i
    suffices -(A 0 0 * ((A 0 0)⁻¹ * A 0 j.succ)) + A 0 j.succ = 0 by
      simpa [P, Matrix.mul_apply, Fintype.sum_sum_type, Fin.zero_eta, Matrix.one_apply,
        he_inl, he_inr, Matrix.IsSymm.apply hA 0 j.succ]
    rw [← mul_assoc, mul_inv_cancel₀ hA00, one_mul, neg_add_cancel]
  · fin_cases j
    suffices -((A 0 0)⁻¹ * A i.succ 0 * A 0 0) + A i.succ 0 = 0 by
      simpa [P, Matrix.mul_apply, Fintype.sum_sum_type, Fin.zero_eta, Matrix.one_apply,
        he_inl, he_inr]
    rw [mul_right_comm, inv_mul_cancel₀ hA00, one_mul, neg_add_cancel]
  · simp only [P, schurComplement, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.of_apply,
      he_inl, he_inr, ↓reduceIte, zero_mul, one_mul, ite_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ]
    have hzero : -(A 0 0)⁻¹ * A i.succ 0 * A 0 0 + A i.succ 0 = 0 := by
      rw [mul_right_comm, neg_mul, inv_mul_cancel₀ hA00, neg_one_mul, neg_add_cancel]
    rw [hzero, zero_mul, zero_add]
    ring

private lemma signature_eq_add_schurComplement {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsSymm) (hA00 : A 0 0 ≠ 0) :
    A.signature =
      (if 0 < A 0 0 then (1 : ℤ) else if A 0 0 < 0 then -1 else 0) +
        (schurComplement A).signature := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  let P : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun i _ ↦ -(A 0 0)⁻¹ * A i.succ 0) 1
  obtain ⟨hP_det, hP_mul⟩ := schurComplement_congr hA hA00
  have heq1 : (A.submatrix e e).signature = A.signature := by
    simpa using Matrix.signature_submatrix_equiv_self e.symm A
  have h1_diag : (!![A 0 0] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ A 0 0 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [← heq1, ← Matrix.signature_congr (by rw [hP_det]; exact isUnit_one) (A.submatrix e e),
    hP_mul, Matrix.signature_fromBlocks_zero, h1_diag, Matrix.signature_diagonal,
    Finset.univ_unique, Finset.sum_singleton]

private lemma det_leadingPrincipalSubmatrix_succ {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsSymm) (hA00 : A 0 0 ≠ 0)
    {k : ℕ} (hk : k ≤ m) :
    (leadingPrincipalSubmatrix A (Nat.add_le_add_right hk 1)).det =
      A 0 0 * (leadingPrincipalSubmatrix (schurComplement A) hk).det := by
  let Ak : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    leadingPrincipalSubmatrix A (Nat.add_le_add_right hk 1)
  have hAk_sym : Ak.IsSymm := by
    ext i j; exact Matrix.IsSymm.apply hA _ _
  have hAk00 : Ak 0 0 = A 0 0 := rfl
  have hSchur_eq : schurComplement Ak = leadingPrincipalSubmatrix (schurComplement A) hk := by
    ext i j; rfl
  let ek : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  let Pk : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun i _ ↦ -(Ak 0 0)⁻¹ * Ak i.succ 0) 1
  obtain ⟨hPk_det, hPk_mul⟩ := schurComplement_congr hAk_sym (hAk00 ▸ hA00)
  have hdet := congrArg Matrix.det hPk_mul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPk_det, one_mul, mul_one,
    Matrix.det_submatrix_equiv_self ek Ak, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_one, hAk00, hSchur_eq] at hdet
  exact hdet

private lemma signature_eq_of_leadingPrincipalMinors_same_sign :
    ∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ},
      A.IsSymm → B.IsSymm →
      (∀ (k : ℕ) (hk : k ≤ n),
        0 < (leadingPrincipalSubmatrix A hk).det * (leadingPrincipalSubmatrix B hk).det) →
      A.signature = B.signature ∧ A.det ≠ 0
  | 0, A, B, _, _, _ => by
    simp [Matrix.signature_of_isEmpty, Matrix.det_isEmpty]
  | m + 1, A, B, hAsym, hBsym, hmin => by
    have h1 := hmin 1 (Nat.le_add_left 1 m)
    have hdet1_A : (leadingPrincipalSubmatrix A (Nat.le_add_left 1 m)).det = A 0 0 := by
      rw [Matrix.det_fin_one]; rfl
    have hdet1_B : (leadingPrincipalSubmatrix B (Nat.le_add_left 1 m)).det = B 0 0 := by
      rw [Matrix.det_fin_one]; rfl
    have h00_pos : 0 < A 0 0 * B 0 0 := by rwa [hdet1_A, hdet1_B] at h1
    have hA00 : A 0 0 ≠ 0 := left_ne_zero_of_mul h00_pos.ne'
    have hB00 : B 0 0 ≠ 0 := right_ne_zero_of_mul h00_pos.ne'
    have hmin_S (k : ℕ) (hk : k ≤ m) :
        0 < (leadingPrincipalSubmatrix (schurComplement A) hk).det *
          (leadingPrincipalSubmatrix (schurComplement B) hk).det := by
      have hk1 := hmin (k + 1) (Nat.add_le_add_right hk 1)
      rw [det_leadingPrincipalSubmatrix_succ hAsym hA00 hk,
        det_leadingPrincipalSubmatrix_succ hBsym hB00 hk] at hk1
      have hprod : (A 0 0 * (leadingPrincipalSubmatrix (schurComplement A) hk).det) *
          (B 0 0 * (leadingPrincipalSubmatrix (schurComplement B) hk).det) =
          (A 0 0 * B 0 0) * ((leadingPrincipalSubmatrix (schurComplement A) hk).det *
            (leadingPrincipalSubmatrix (schurComplement B) hk).det) := by ring
      rw [hprod] at hk1
      exact pos_of_mul_pos_right hk1 h00_pos.le
    obtain ⟨ih_sig, ih_det⟩ := signature_eq_of_leadingPrincipalMinors_same_sign
      (schurComplement_isSymm hAsym) (schurComplement_isSymm hBsym) hmin_S
    have h1_sign :
        (if 0 < A 0 0 then (1 : ℤ) else if A 0 0 < 0 then -1 else 0) =
          (if 0 < B 0 0 then (1 : ℤ) else if B 0 0 < 0 then -1 else 0) := by
      rcases lt_trichotomy (A 0 0) 0 with hA | hA | hA
      · have hB : B 0 0 < 0 := neg_of_mul_pos_right h00_pos hA.le
        simp [hA, asymm hA, hB, asymm hB]
      · exact absurd hA hA00
      · have hB : 0 < B 0 0 := pos_of_mul_pos_right h00_pos hA.le
        simp [hA, hB]
    have hdetA : A.det ≠ 0 := by
      have hfull := det_leadingPrincipalSubmatrix_succ hAsym hA00 le_rfl
      have hsub_full : leadingPrincipalSubmatrix A (Nat.add_le_add_right le_rfl 1) = A := by
        ext i j; simp [leadingPrincipalSubmatrix]
      rw [hsub_full] at hfull
      rw [hfull]
      exact mul_ne_zero hA00 ih_det
    rw [signature_eq_add_schurComplement hAsym hA00,
      signature_eq_add_schurComplement hBsym hB00, h1_sign, ih_sig]
    exact ⟨rfl, hdetA⟩

/-- **Proposition `\ref{kont}` (nonnegative perturbation)**: if `f ∈ ℝ[X]` is square-free and
strictly positive everywhere on `ℝ`, and `g ∈ ℝ[X]` satisfies `deg g ≤ deg f`, then there exists
`ε₀ > 0` such that `(f + ε g)(t) > 0` for all `0 ≤ ε ≤ ε₀` and all `t ∈ ℝ`. -/
theorem pos_add_smul_of_squarefree_pos_nonneg {f g : ℝ[X]} (hf : Squarefree f)
    (hpos : ∀ t : ℝ, 0 < f.eval t) (hdeg : g.natDegree ≤ f.natDegree) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε ∧ ε ≤ ε₀ → ∀ t : ℝ, 0 < (f + C ε * g).eval t := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd
  · have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hc0 : 0 < f.coeff 0 := by
      have h0 := hpos 0
      conv_rhs at h0 => rw [hfC]
      simpa using h0
    refine ⟨f.coeff 0 / (|g.coeff 0| + 1), div_pos hc0 (by positivity), fun ε ⟨hε0, hε1⟩ t ↦ ?_⟩
    conv_rhs => rw [hfC, hgC]
    simp only [eval_add, eval_mul, eval_C]
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · simpa using hc0
    have hmul_le : ε * |g.coeff 0| + ε ≤ f.coeff 0 := by
      have h1 := (le_div_iff₀ (by positivity)).mp hε1
      linarith
    have hmul_neg : -(ε * |g.coeff 0|) ≤ ε * g.coeff 0 := by
      calc -(ε * |g.coeff 0|) = ε * (-|g.coeff 0|) := by ring
        _ ≤ ε * g.coeff 0 := mul_le_mul_of_nonneg_left (neg_abs_le _) hε0
    calc (0 : ℝ) < ε := hε_pos
      _ = (ε * |g.coeff 0| + ε) + -(ε * |g.coeff 0|) := by ring
      _ ≤ f.coeff 0 + ε * g.coeff 0 := add_le_add hmul_le hmul_neg
  have hno_root : ∀ t : ℝ, f.eval t ≠ 0 := fun t ↦ (hpos t).ne'
  obtain ⟨hS_det, hS_sig⟩ := (squarefree_no_real_roots_iff_newtonHankel hd).mp ⟨hf, hno_root⟩
  let S_f := newtonHankelMatrix f
  have hS_herm : S_f.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact newtonHankelMatrix_isSymm f
  let U : Matrix (Fin f.natDegree) (Fin f.natDegree) ℝ := hS_herm.eigenvectorUnitary
  let w : Fin f.natDegree → ℝ := hS_herm.eigenvalues
  have hdiag : Uᵀ * S_f * U = Matrix.diagonal w := by
    have hsp := hS_herm.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, w, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hsp
  have hU_unit : IsUnit U.det := by
    have hmul : Uᵀ * U = 1 := by
      have hst := Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hst
    have hd1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd1
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [hd1]; exact one_ne_zero))
  have hw_ne (i : Fin f.natDegree) : w i ≠ 0 := by
    have hd1 := congrArg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd1
    have hprod_ne : ∏ j : Fin f.natDegree, w j ≠ 0 := by
      rw [← hd1]
      exact mul_ne_zero (mul_ne_zero hU_unit.ne_zero hS_det) hU_unit.ne_zero
    exact Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  let H_fixed (s : ℝ) : Matrix (Fin f.natDegree) (Fin f.natDegree) ℝ :=
    Matrix.of fun i j ↦ newtonPowerSum (f + C s * g) (i.val + j.val)
  let M (s : ℝ) : Matrix (Fin f.natDegree) (Fin f.natDegree) ℝ := Uᵀ * H_fixed s * U
  have hH_cont : ContinuousAt H_fixed 0 :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      continuousAt_newtonPowerSum_add_smul hd hdeg (i.val + j.val)
  have hM_cont : ContinuousAt M 0 :=
    (continuousAt_const.mul hH_cont).mul continuousAt_const
  have hM0 : M 0 = Matrix.diagonal w := by
    have hH0 : H_fixed 0 = S_f := by
      ext i j; simp [H_fixed, S_f, newtonHankelMatrix_apply]
    rw [show M 0 = Uᵀ * H_fixed 0 * U from rfl, hH0, hdiag]
  have hmin_nhds : ∀ᶠ s : ℝ in nhds 0,
      ∀ k : {k : ℕ // k ≤ f.natDegree},
        0 < (leadingPrincipalSubmatrix (M s) k.2).det *
          (leadingPrincipalSubmatrix (M 0) k.2).det := by
    refine Filter.eventually_all.mpr fun k ↦ ?_
    have hdet0 : (leadingPrincipalSubmatrix (M 0) k.2).det ≠ 0 := by
      have hsub0 : leadingPrincipalSubmatrix (M 0) k.2 =
          Matrix.diagonal (fun i : Fin k.1 ↦ w (Fin.castLE k.2 i)) := by
        ext i j; simp [hM0, leadingPrincipalSubmatrix, Matrix.diagonal_apply]
      rw [hsub0, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw_ne _
    have hdet_cont : ContinuousAt
        (fun s : ℝ ↦ (leadingPrincipalSubmatrix (M s) k.2).det *
          (leadingPrincipalSubmatrix (M 0) k.2).det) 0 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      simp only [Matrix.det_apply]
      refine continuousAt_finset_sum Finset.univ _ 0 fun σ _ ↦ ContinuousAt.const_smul ?_ _
      exact continuousAt_finset_prod Finset.univ _ 0 fun i _ ↦
        continuousAt_pi.mp (continuousAt_pi.mp hM_cont _) _
    exact ContinuousAt.preimage_mem_nhds hdet_cont (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hdet0))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hmin_nhds
  let c0 : ℝ := f.eval 0
  have hc0 : 0 < c0 := hpos 0
  let δ₂ : ℝ := c0 / (|g.eval 0| + 1)
  have hδ₂_pos : 0 < δ₂ := div_pos hc0 (by positivity)
  let δ₃ : ℝ := |f.leadingCoeff| / (|g.coeff f.natDegree| + 1)
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  have hδ₃_pos : 0 < δ₃ := div_pos (abs_pos.mpr (leadingCoeff_ne_zero.mpr hf0)) (by positivity)
  let ε₀ : ℝ := min (min (δ₁ / 2) δ₂) (δ₃ / 2)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (half_pos hδ₁_pos) hδ₂_pos) (half_pos hδ₃_pos)
  refine ⟨ε₀, hε₀_pos, fun ε ⟨hε_nonneg, hε_le⟩ ↦ ?_⟩
  have hε_lt_δ₁ : dist ε 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε_nonneg]
    exact lt_of_le_of_lt (hε_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (half_lt_self hδ₁_pos)
  have hHsym : (H_fixed ε).IsSymm := by ext i j; simp [H_fixed, add_comm]
  have hMsym : (M ε).IsSymm := by
    simp [M, Matrix.IsSymm, Matrix.transpose_mul, hHsym.eq, Matrix.mul_assoc]
  have hM0sym : (M 0).IsSymm := by
    rw [hM0]; exact Matrix.isSymm_diagonal w
  obtain ⟨hMsig, hMdet⟩ := signature_eq_of_leadingPrincipalMinors_same_sign
    hMsym hM0sym fun k hk ↦ hδ₁ hε_lt_δ₁ ⟨k, hk⟩
  have hdeg_ε : (f + C ε * g).natDegree = f.natDegree := by
    refine le_antisymm ((natDegree_add_le _ _).trans
      (max_le le_rfl ((natDegree_C_mul_le _ _).trans hdeg))) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, coeff_C_mul]
    intro hzero
    have h1 : |f.leadingCoeff| = ε * |g.coeff f.natDegree| := by
      have h2 : f.coeff f.natDegree = -(ε * g.coeff f.natDegree) := eq_neg_of_add_eq_zero_left hzero
      rw [leadingCoeff, h2, abs_neg, abs_mul, abs_of_nonneg hε_nonneg]
    have hε_lt_δ₃ : ε < δ₃ :=
      lt_of_le_of_lt (hε_le.trans (min_le_right _ _)) (half_lt_self hδ₃_pos)
    have hmul_lt : ε * (|g.coeff f.natDegree| + 1) < |f.leadingCoeff| :=
      (lt_div_iff₀ (by positivity)).mp hε_lt_δ₃
    nlinarith [abs_nonneg (g.coeff f.natDegree)]
  let e_deg : Fin (f + C ε * g).natDegree ≃ Fin f.natDegree := finCongr hdeg_ε
  have hH_eq : (newtonHankelMatrix (f + C ε * g)).reindex e_deg e_deg = H_fixed ε := by
    ext i j
    simp [H_fixed, newtonHankelMatrix_apply, Matrix.reindex_apply, e_deg]
  have hSε_det : (newtonHankelMatrix (f + C ε * g)).det ≠ 0 := by
    rw [← Matrix.det_reindex_self e_deg, hH_eq]
    intro h0; apply hMdet; simp [M, Matrix.det_mul, h0]
  have hSε_sig : (newtonHankelMatrix (f + C ε * g)).signature = 0 := by
    have hU_det_T : IsUnit Uᵀ.det := by simpa using hU_unit
    have hM0_sig : (M 0).signature = 0 := by
      have hH0 : H_fixed 0 = S_f := by ext i j; simp [H_fixed, S_f]
      have hcongr0 : (Uᵀ * S_f * U).signature = S_f.signature := by
        simpa using Matrix.signature_congr hU_det_T S_f
      rw [show M 0 = Uᵀ * H_fixed 0 * U from rfl, hH0, hcongr0, hS_sig]
    have hH_sig : (H_fixed ε).signature = 0 := by
      have hcongr := Matrix.signature_congr hU_det_T (H_fixed ε)
      change (M ε).signature = (H_fixed ε).signature at hcongr
      omega
    rw [← hH_eq, Matrix.reindex_apply, Matrix.signature_submatrix_equiv_self] at hH_sig
    exact hH_sig
  obtain ⟨_, hno_root_ε⟩ :=
    (squarefree_no_real_roots_iff_newtonHankel (by omega : 0 < (f + C ε * g).natDegree)).mpr
      ⟨hSε_det, hSε_sig⟩
  have heval0_pos : 0 < (f + C ε * g).eval 0 := by
    rw [eval_add, eval_mul, eval_C]
    rcases eq_or_lt_of_le hε_nonneg with rfl | hε_pos
    · simpa [c0] using hc0
    have hε_le_δ₂ : ε ≤ δ₂ := hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hmul_le : ε * |g.eval 0| + ε ≤ f.eval 0 := by
      have h1 := (le_div_iff₀ (by positivity)).mp hε_le_δ₂
      dsimp [c0] at h1; linarith
    have hmul_neg : -(ε * |g.eval 0|) ≤ ε * g.eval 0 := by
      calc -(ε * |g.eval 0|) = ε * (-|g.eval 0|) := by ring
        _ ≤ ε * g.eval 0 := mul_le_mul_of_nonneg_left (neg_abs_le _) hε_nonneg
    calc (0 : ℝ) < ε := hε_pos
      _ = (ε * |g.eval 0| + ε) + -(ε * |g.eval 0|) := by ring
      _ ≤ f.eval 0 + ε * g.eval 0 := add_le_add hmul_le hmul_neg
  intro t
  by_contra hle
  push Not at hle
  rcases le_total 0 t with ht | ht
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' ht (f + C ε * g).continuous.continuousOn
      ⟨hle, heval0_pos.le⟩
    exact hno_root_ε x hx
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc ht (f + C ε * g).continuous.continuousOn
      ⟨hle, heval0_pos.le⟩
    exact hno_root_ε x hx

/-- **Proposition `\ref{kont}`**: if `f ∈ ℝ[X]` is square-free and strictly positive everywhere
on `ℝ`, and `g ∈ ℝ[X]` satisfies `deg g ≤ deg f`, then there exists `ε₀ > 0` such that
`(f + ε g)(t) > 0` for all `0 < ε ≤ ε₀` and all `t ∈ ℝ`. -/
theorem pos_add_smul_of_squarefree_pos {f g : ℝ[X]} (hf : Squarefree f)
    (hpos : ∀ t : ℝ, 0 < f.eval t) (hdeg : g.natDegree ≤ f.natDegree) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ → ∀ t : ℝ, 0 < (f + C ε * g).eval t := by
  obtain ⟨ε₀, hε₀, h⟩ := pos_add_smul_of_squarefree_pos_nonneg hf hpos hdeg
  exact ⟨ε₀, hε₀, fun ε ⟨h1, h2⟩ ↦ h ε ⟨h1.le, h2⟩⟩

/-- **Remark `\ref{susi}`**: if `f, g ∈ ℚ[X]` with `f` square-free and strictly positive on `ℝ`
and `deg g ≤ deg f`, then there exists `l₀ ∈ ℕ` such that `(f - 2^{-2l} g)(t) > 0` for all
`l ≥ l₀` and all `t ∈ ℝ`. -/
theorem exists_dyadic_bound_pos_sub {f g : ℚ[X]} (hf : Squarefree f)
    (hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℚ ℝ)).eval t) (hdeg : g.natDegree ≤ f.natDegree) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ t : ℝ,
      0 < ((f - C (1 / 2 ^ (2 * l) : ℚ) * g).map (algebraMap ℚ ℝ)).eval t := by
  let fR : ℝ[X] := f.map (algebraMap ℚ ℝ)
  let gR : ℝ[X] := g.map (algebraMap ℚ ℝ)
  have hf0 : f ≠ 0 := by
    intro h0; subst h0; simpa using hpos 0
  have hfR : Squarefree fR := by
    rw [squarefree_iff_separable_of_charZero hf0] at hf
    rw [squarefree_iff_separable_of_charZero (Polynomial.map_ne_zero hf0)]
    exact hf.map
  have hdegR : (-gR).natDegree ≤ fR.natDegree := by
    rw [natDegree_neg]
    exact natDegree_map_le.trans (hdeg.trans_eq
      (natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective f).symm)
  obtain ⟨ε₀, hε₀, hpert⟩ := pos_add_smul_of_squarefree_pos hfR hpos hdegR
  obtain ⟨l₀, hl₀⟩ := exists_pow_lt_of_lt_one hε₀ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨l₀, fun l hl t ↦ ?_⟩
  have hpow_le : (1 / 2 : ℝ) ^ (2 * l) ≤ (1 / 2 : ℝ) ^ l₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hε_pos : 0 < (1 / 2 : ℝ) ^ (2 * l) := by positivity
  have hε_le : (1 / 2 : ℝ) ^ (2 * l) ≤ ε₀ := hpow_le.trans hl₀.le
  have hpoly : ((f - C (1 / 2 ^ (2 * l) : ℚ) * g).map (algebraMap ℚ ℝ)) =
      fR + C ((1 / 2 : ℝ) ^ (2 * l)) * (-gR) := by
    simp [fR, gR, Polynomial.map_mul, Polynomial.map_C, sub_eq_add_neg, one_div, inv_pow]
  rw [hpoly]
  exact hpert ((1 / 2 : ℝ) ^ (2 * l)) ⟨hε_pos, hε_le⟩ t

end PerturbationPositivity

/-! ### Discriminant of a Linear Pencil (`Proposition \ref{dis}`) -/

section PencilDiscriminant

/-- The parametric discriminant polynomial `disc_x(λ f(x) + g(x))` (up to the standard Sylvester
sign and leading coefficient factor), defined as the determinant of the `(2d - 1) × (2d - 1)`
Sylvester matrix of `λ f(x) + g(x)` and its `x`-derivative over `R[X]`. -/
noncomputable def paramDiscrPoly {R : Type*} [CommRing R] (f g : R[X]) : R[X] :=
  (Polynomial.sylvester (C X * f.map C + g.map C)
    (C X * f.map C + g.map C).derivative f.natDegree (f.natDegree - 1)).det

/-- Definitional unfolding of `paramDiscrPoly`. -/
theorem paramDiscrPoly_def {R : Type*} [CommRing R] (f g : R[X]) :
    paramDiscrPoly f g =
      (Polynomial.sylvester (C X * f.map C + g.map C)
        (C X * f.map C + g.map C).derivative f.natDegree (f.natDegree - 1)).det := rfl

/-- Evaluation of `paramDiscrPoly f g` at `r : R` when `(C r * f + g).natDegree = f.natDegree`. -/
theorem eval_paramDiscrPoly {R : Type*} [CommRing R] (f g : R[X]) (r : R)
    (hd : 0 < f.natDegree) (hdeg : (C r * f + g).natDegree = f.natDegree) :
    (paramDiscrPoly f g).eval r =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        (C r * f + g).leadingCoeff * (C r * f + g).discr := by
  let ev : R[X] →+* R := Polynomial.evalRingHom r
  have hcomp : ev.comp C = RingHom.id R := by
    ext x; simp [ev]
  have hP_map : (C X * f.map C + g.map C).map ev = C r * f + g := by
    simp [ev, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcomp]
  have hP_deriv_map : ((C X * f.map C + g.map C).derivative).map ev = (C r * f + g).derivative := by
    rw [← Polynomial.derivative_map, hP_map]
  change ev (paramDiscrPoly f g) = _
  rw [paramDiscrPoly_def, RingHom.map_det, ← Polynomial.sylvester_map_map, hP_map, hP_deriv_map]
  have hres : (Polynomial.sylvester (C r * f + g) (C r * f + g).derivative
      f.natDegree (f.natDegree - 1)).det =
      Polynomial.resultant (C r * f + g) (C r * f + g).derivative
        (C r * f + g).natDegree ((C r * f + g).natDegree - 1) := by
    rw [← hdeg]; rfl
  rw [hres, Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp (by omega)), hdeg]

private lemma prod_coeff_card_of_natDegree_le_one {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (p : ι → R[X]) (hp : ∀ i ∈ s, (p i).natDegree ≤ 1) :
    (∏ i ∈ s, p i).natDegree ≤ s.card ∧
      (∏ i ∈ s, p i).coeff s.card = ∏ i ∈ s, (p i).coeff 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hdeg_s, hcoeff_s⟩ := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hpa : (p a).natDegree ≤ 1 := hp a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
    · rw [hcoeff_s]
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy ij.1 1 with hlt | heq1 | hgt
      · have hij0 : ij.1 = 0 := by omega
        have hq0 : (∏ i ∈ s, p i).coeff ij.2 = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hq0]
      · exfalso; apply hne; ext <;> omega
      · have hp0 : (p a).coeff ij.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hp0]
    · intro hnotMem
      exfalso; apply hnotMem; rw [Finset.mem_antidiagonal]; omega

/-- **Proposition `\ref{dis}` (top coefficient formula)**: for `f, g : R[X]` with `0 < f.natDegree`
and `g.natDegree ≤ f.natDegree`, the coefficient of `X ^ (2 * f.natDegree - 1)` in
`paramDiscrPoly f g` is
`(-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr`. -/
theorem paramDiscrPoly_coeff_top {R : Type*} [CommRing R] {f g : R[X]}
    (hd : 0 < f.natDegree) (_hdeg : g.natDegree ≤ f.natDegree) :
    (paramDiscrPoly f g).coeff (2 * f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr := by
  let d := f.natDegree
  let N := d + (d - 1)
  have hN : N = 2 * d - 1 := by omega
  let P : R[X][X] := C X * f.map C + g.map C
  let M : Matrix (Fin N) (Fin N) R[X] := Polynomial.sylvester P P.derivative d (d - 1)
  have hP_coeff (k : ℕ) : (P.coeff k).natDegree ≤ 1 ∧ (P.coeff k).coeff 1 = f.coeff k := by
    have hck : P.coeff k = X * C (f.coeff k) + C (g.coeff k) := by
      simp [P, coeff_C_mul, coeff_map]
    rw [hck]
    refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans
      (by simp [natDegree_X_le])) (by simp)), ?_⟩
    simp
  have hPd_coeff (k : ℕ) :
      (P.derivative.coeff k).natDegree ≤ 1 ∧
        (P.derivative.coeff k).coeff 1 = f.derivative.coeff k := by
    rw [coeff_derivative, coeff_derivative]
    obtain ⟨hdeg1, hc1⟩ := hP_coeff (k + 1)
    refine ⟨(natDegree_mul_le).trans (by simp [hdeg1]), ?_⟩
    rw [← Nat.cast_add_one, coeff_mul_natCast, hc1]
    push_cast
    rfl
  have hM_deg (i j : Fin N) : (M i j).natDegree ≤ 1 := by
    dsimp [M, Polynomial.sylvester]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact (hPd_coeff _).1
      · simp
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact (hP_coeff _).1
      · simp
  have hM_coeff1 : Matrix.of (fun i j : Fin N ↦ (M i j).coeff 1) =
      Polynomial.sylvester f f.derivative d (d - 1) := by
    ext i j
    simp only [M, Polynomial.sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact (hPd_coeff _).2
      · simp
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact (hP_coeff _).2
      · simp
  rw [← hN, paramDiscrPoly_def]
  change M.det.coeff N = _
  have hdet_coeff : M.det.coeff N =
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).coeff N := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  rw [hdet_coeff]
  have hsum_eq : ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).coeff N =
      ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, (M (σ i) i).coeff 1 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod := (prod_coeff_card_of_natDegree_le_one Finset.univ (fun i ↦ M (σ i) i)
      (fun i _ ↦ hM_deg (σ i) i)).2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simpa [h] using hprod
  have hdet1 : (Matrix.of fun i j : Fin N ↦ (M i j).coeff 1).det =
      ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, (M (σ i) i).coeff 1 := by
    rw [Matrix.det_apply]
    rfl
  rw [hsum_eq, ← hdet1, hM_coeff1]
  exact Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)

/-- **Proposition `\ref{dis}` (non-vanishing)**: over a field `K` of characteristic zero, if
`f ∈ K[X]` is square-free of positive degree and `deg g ≤ deg f`, then `paramDiscrPoly f g ≠ 0`. -/
theorem paramDiscrPoly_ne_zero {K : Type*} [Field K] [CharZero K] {f g : K[X]}
    (hf : Squarefree f) (hd : 0 < f.natDegree) (_hdeg : g.natDegree ≤ f.natDegree) :
    paramDiscrPoly f g ≠ 0 := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  have hsep : f.Separable := (squarefree_iff_separable_of_charZero hf0).mp hf
  have hdiscr : f.discr ≠ 0 := (Polynomial.discr_ne_zero_iff hf0).mpr hsep
  have htop : (paramDiscrPoly f g).coeff (2 * f.natDegree - 1) ≠ 0 := by
    rw [paramDiscrPoly_coeff_top hd _hdeg]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : K) ≠ 0))
      (leadingCoeff_ne_zero.mpr hf0)) hdiscr
  intro h0
  rw [h0, coeff_zero] at htop
  exact htop rfl

private lemma paramDiscrPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f g : R[X]} (hdeg : (f.map φ).natDegree = f.natDegree) :
    (paramDiscrPoly f g).map φ = paramDiscrPoly (f.map φ) (g.map φ) := by
  let ψ : R[X] →+* S[X] := Polynomial.mapRingHom φ
  have hP : (C X * f.map C + g.map C).map ψ =
      C X * (f.map φ).map C + (g.map φ).map C := by
    ext k n
    simp [ψ, coeff_C_mul, coeff_map]
  have hPd : ((C X * f.map C + g.map C).derivative).map ψ =
      (C X * (f.map φ).map C + (g.map φ).map C).derivative := by
    rw [← Polynomial.derivative_map, hP]
  change ψ (paramDiscrPoly f g) = _
  rw [paramDiscrPoly_def, RingHom.map_det, ← Polynomial.sylvester_map_map, hP, hPd,
    paramDiscrPoly_def, hdeg]

/-- **Dyadic non-vanishing of `paramDiscrPoly` (`Proposition \ref{dis}`)**: for `f, g ∈ ℤ[X]` with
`f` square-free over `ℚ`, `0 < deg f`, and `deg g ≤ deg f`, there exists `l₀ ∈ ℕ` such that
`(paramDiscrPoly f g)(2^{2l}) ≠ 0` for all `l ≥ l₀`. -/
theorem exists_bound_paramDiscrPoly_pow_two_ne_zero {f g : ℤ[X]}
    (hf : Squarefree (f.map (algebraMap ℤ ℚ))) (hd : 0 < f.natDegree)
    (hdeg : g.natDegree ≤ f.natDegree) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, (paramDiscrPoly f g).eval ((2 : ℤ) ^ (2 * l)) ≠ 0 := by
  let fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  let gQ : ℚ[X] := g.map (algebraMap ℤ ℚ)
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  have hdeg_fQ : fQ.natDegree = f.natDegree :=
    le_antisymm natDegree_map_le
      (le_natDegree_of_ne_zero (by simp [fQ, leadingCoeff_ne_zero.mpr hf0]))
  have hdeg_gQ : gQ.natDegree ≤ fQ.natDegree :=
    natDegree_map_le.trans (hdeg.trans_eq hdeg_fQ.symm)
  have hPQ_ne : paramDiscrPoly fQ gQ ≠ 0 :=
    paramDiscrPoly_ne_zero hf (by omega) hdeg_gQ
  have hP_ne : paramDiscrPoly f g ≠ 0 := by
    intro h0
    apply hPQ_ne
    rw [← paramDiscrPoly_map (algebraMap ℤ ℚ) hdeg_fQ, h0, Polynomial.map_zero]
  let roots_Z : Finset ℤ := (paramDiscrPoly f g).roots.toFinset
  let φ : ℕ → ℤ := fun l ↦ (2 : ℤ) ^ (2 * l)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hlt : StrictMono φ := fun m n hmn ↦
      pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) (by omega)
    exact hlt.injective hab
  let bad : Finset ℕ := roots_Z.preimage φ hφ_inj.injOn
  refine ⟨bad.sup id + 1, fun l hl heval ↦ ?_⟩
  have hmem_roots : φ l ∈ (paramDiscrPoly f g).roots :=
    (Polynomial.mem_roots hP_ne).mpr heval
  have hmem_bad : l ∈ bad := by
    rw [Finset.mem_preimage, Multiset.mem_toFinset]
    exact hmem_roots
  have hle : l ≤ bad.sup id := Finset.le_sup (f := id) hmem_bad
  omega

end PencilDiscriminant

end Papers.arxiv_2511_11783
