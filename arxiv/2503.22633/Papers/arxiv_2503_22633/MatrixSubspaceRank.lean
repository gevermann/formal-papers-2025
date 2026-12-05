module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Papers.arxiv_2503_22633.PolytopeProps

/-!
# Low-Rank Matrices in Linear Subspaces (`lemma_smallest_rank_in_matrix_subspace`)

This module proves Lemma 3.10 of `arXiv:2503.22633`: every `d`-dimensional subspace of
`n × n` complex matrices (`d ≥ 1`) contains a nonzero matrix of rank at most `n - ⌊√(d - 1)⌋`.

We give an algebraic proof via Hilbert's Nullstellensatz, homogeneous degree extraction on the
resulting radical membership, and transcendence degree bounds on the coordinate ring of rank `≤ r`
matrices (`r = n - ⌊√(d - 1)⌋`), avoiding projective variety dimension theory.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Cardinal

private theorem isHomogeneous_det_submatrix_X {n r : ℕ} (f g : Fin (r + 1) → Fin n) :
    (Matrix.of fun j k : Fin (r + 1) =>
      (MvPolynomial.X (f j, g k) : MvPolynomial (Fin n × Fin n) ℂ)).det.IsHomogeneous (r + 1) := by
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ (r + 1) fun σ _ => ?_
  have h1 : (∏ j : Fin (r + 1),
      (MvPolynomial.X (f (σ j), g j) : MvPolynomial (Fin n × Fin n) ℂ)).IsHomogeneous
      (∑ _ : Fin (r + 1), 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ => MvPolynomial.isHomogeneous_X _ _
  have hsum : (∑ _ : Fin (r + 1), (1 : ℕ)) = r + 1 := by simp
  rw [hsum] at h1
  have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) ℂ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
  change (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) ℂ) *
    ∏ j : Fin (r + 1), MvPolynomial.X (f (σ j), g j)).IsHomogeneous (r + 1)
  rw [hsign]
  simpa using (MvPolynomial.isHomogeneous_C (Fin n × Fin n) ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul h1

private theorem submatrix_det_mul_eq_zero {n r : ℕ} {R : Type*} [CommRing R]
    (C_mat : Matrix (Fin n) (Fin r) R) (D_mat : Matrix (Fin r) (Fin n) R)
    (f g : Fin (r + 1) → Fin n) :
    ((C_mat * D_mat).submatrix f g).det = 0 := by
  let C₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun j l =>
    if hl : (l : ℕ) < r then C_mat (f j) ⟨l, hl⟩ else 0
  let D₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun l k =>
    if hl : (l : ℕ) < r then D_mat ⟨l, hl⟩ (g k) else 0
  have hmul : (C_mat * D_mat).submatrix f g = C₀ * D₀ := by
    ext j k
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, C₀, D₀, Matrix.of_apply]
    symm
    rw [Fin.sum_univ_castSucc]
    have hlast : (if h : (Fin.last r : ℕ) < r then
        C_mat (f j) ⟨Fin.last r, h⟩ else 0) *
        (if h : (Fin.last r : ℕ) < r then D_mat ⟨Fin.last r, h⟩ (g k) else 0) = 0 := by
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [l.isLt]
  have hC₀ : C₀.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun j => by simp [C₀]
  rw [hmul, Matrix.det_mul, hC₀, zero_mul]

private theorem eval_minor_submatrix {n r : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (A : Matrix (Fin n) (Fin n) R) (f g : Fin (r + 1) → Fin n) :
    MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2)
      (Matrix.of fun j k : Fin (r + 1) =>
        (MvPolynomial.X (f j, g k) : MvPolynomial (Fin n × Fin n) ℂ)).det =
      (A.submatrix f g).det := by
  let gmap : MvPolynomial (Fin n × Fin n) ℂ →+* R :=
    (MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2)).toRingHom
  change gmap (Matrix.of fun j k : Fin (r + 1) =>
    (MvPolynomial.X (f j, g k) : MvPolynomial (Fin n × Fin n) ℂ)).det = (A.submatrix f g).det
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp [gmap]

private theorem homogeneousComponent_mul_isHomogeneous_eq {σ : Type*}
    (N k : ℕ) (p q : MvPolynomial σ ℂ) (hq : q.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent N (p * q) =
      if k ≤ N then MvPolynomial.homogeneousComponent (N - k) p * q else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, map_add, hp₁, hp₂]
    split_ifs <;> simp [map_add, add_mul]
  | monomial d c =>
    have hmul : (MvPolynomial.monomial d c * q).IsHomogeneous (d.degree + k) :=
      (MvPolynomial.isHomogeneous_monomial c rfl).mul hq
    rw [MvPolynomial.homogeneousComponent_of_mem hmul]
    by_cases hkN : k ≤ N
    · simp only [hkN, ↓reduceIte]
      have hsub : MvPolynomial.homogeneousComponent (N - k) (MvPolynomial.monomial d c) =
          if N = d.degree + k then MvPolynomial.monomial d c else 0 := by
        rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      rw [hsub]
      split_ifs <;> simp
    · simp only [hkN, ↓reduceIte]
      have hne : N ≠ d.degree + k := fun he => hkN (by omega)
      simp [hne]

private theorem isAlgebraic_inv_of_algebra {R K : Type*} [CommRing R] [Nontrivial R] [Field K]
    [Algebra R K] {x : K} (hx : IsAlgebraic R x) :
    IsAlgebraic R x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact isAlgebraic_zero
  rcases hx with ⟨p, hp0, hpx⟩
  let d := p.natDegree
  let q : Polynomial R := ∑ i ∈ Finset.range (d + 1),
    Polynomial.monomial (d - i) (p.coeff i)
  have hq0 : q ≠ 0 := by
    let k := p.natTrailingDegree
    have hk_le : k ≤ d := p.natTrailingDegree_le_natDegree
    have hcoeff_k : p.coeff k ≠ 0 := p.trailingCoeff_ne_zero.mpr hp0
    intro hq
    have hc := congrArg (fun f : Polynomial R => (Polynomial.lcoeff R (d - k)) f) hq
    simp only [q, map_sum, map_zero, Polynomial.lcoeff_apply] at hc
    rw [Finset.sum_eq_single k] at hc
    · change (Finsupp.single (d - k) (p.coeff k)) (d - k) = 0 at hc
      rw [Finsupp.single_eq_same] at hc
      exact hcoeff_k hc
    · intro i hi hik
      rw [Finset.mem_range] at hi
      change (Finsupp.single (d - i) (p.coeff i)) (d - k) = 0
      exact Finsupp.single_eq_of_ne (by omega)
    · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk
  refine ⟨q, hq0, ?_⟩
  have hxd : x ^ d ≠ 0 := pow_ne_zero d hx0
  suffices hmul : x ^ d * Polynomial.aeval x⁻¹ q = 0 from (mul_eq_zero.mp hmul).resolve_left hxd
  simp only [q, map_sum, Polynomial.aeval_monomial, Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range (d + 1), x ^ d * (algebraMap R K (p.coeff i) * (x⁻¹) ^ (d - i))
        = ∑ i ∈ Finset.range (d + 1), algebraMap R K (p.coeff i) * x ^ i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : x ^ d * (x⁻¹) ^ (d - i) = x ^ i := by
            have hadd : x ^ d = x ^ i * x ^ (d - i) := by rw [← pow_add]; congr 1; omega
            rw [hadd, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
          calc
            x ^ d * (algebraMap R K (p.coeff i) * (x⁻¹) ^ (d - i))
                = algebraMap R K (p.coeff i) * (x ^ d * (x⁻¹) ^ (d - i)) := by ring
            _ = algebraMap R K (p.coeff i) * x ^ i := by rw [hpow]
    _ = Polynomial.aeval x p := by
          rw [Polynomial.aeval_eq_sum_range]
          simp only [Algebra.smul_def]
          rfl
    _ = 0 := hpx

private theorem isAlgebraic_finset_sum {R K ι : Type*} [Field R] [Field K] [Algebra R K]
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, IsAlgebraic R (f i)) :
    IsAlgebraic R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_zero (R := R) (A := K))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isAlgebraic_finset_prod {R K ι : Type*} [Field R] [Field K] [Algebra R K]
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, IsAlgebraic R (f i)) :
    IsAlgebraic R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_one (R := R) (A := K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isAlgebraic_det {R K : Type*} [Field R] [Field K] [Algebra R K]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (hM : ∀ i j, IsAlgebraic R (M i j)) :
    IsAlgebraic R M.det := by
  rw [Matrix.det_apply']
  refine isAlgebraic_finset_sum Finset.univ _ fun σ _ => ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : K) = algebraMap R K ((Equiv.Perm.sign σ : ℤ) : R) := by
    simp
  change IsAlgebraic R (((Equiv.Perm.sign σ : ℤ) : K) * ∏ j : Fin r, M (σ j) j)
  rw [hsign]
  have halg : IsAlgebraic R (algebraMap R K ((Equiv.Perm.sign σ : ℤ) : R)) :=
    ⟨Polynomial.X - Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R),
      Polynomial.X_sub_C_ne_zero _, by simp⟩
  exact halg.mul (isAlgebraic_finset_prod Finset.univ _ fun j _ => hM (σ j) j)

private theorem isAlgebraic_adjugate_entry {R K : Type*} [Field R] [Field K] [Algebra R K]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (hM : ∀ i j, IsAlgebraic R (M i j)) (i j : Fin r) :
    IsAlgebraic R (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine isAlgebraic_det _ fun a b => ?_
  by_cases ha : a = j
  · simp only [ha, Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · simp [ha, Matrix.updateRow_apply, hM]

private theorem isAlgebraic_intermediateField_adjoin {F K : Type*} [Field F] [Field K]
    [Algebra F K] (s : Set K) :
    let S : Subalgebra F K := Algebra.adjoin F s
    let E : IntermediateField F K := IntermediateField.adjoin F s
    let _ : Algebra S E :=
      (Subalgebra.inclusion (Algebra.adjoin_le fun _ hx =>
        IntermediateField.subset_adjoin _ _ hx)).toRingHom.toAlgebra
    Algebra.IsAlgebraic S E := by
  intro S E _
  have _ : FaithfulSMul S E :=
    (faithfulSMul_iff_algebraMap_injective S E).mpr (Subalgebra.inclusion_injective _)
  have hrec : ∀ x (hx : x ∈ E), IsAlgebraic S (⟨x, hx⟩ : E) := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      have hsub : (⟨y, IntermediateField.subset_adjoin _ _ hy⟩ : E) =
          algebraMap S E ⟨y, Algebra.subset_adjoin hy⟩ := rfl
      refine ⟨Polynomial.X - Polynomial.C (⟨y, Algebra.subset_adjoin hy⟩ : S),
        Polynomial.X_sub_C_ne_zero _, ?_⟩
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hsub, sub_self]
    | algebraMap z =>
      have hsub : (⟨algebraMap F K z, E.algebraMap_mem z⟩ : E) =
          algebraMap S E (algebraMap F S z) := rfl
      refine ⟨Polynomial.X - Polynomial.C (algebraMap F S z), Polynomial.X_sub_C_ne_zero _, ?_⟩
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hsub, sub_self]
    | add _ _ _ _ iha ihb => exact iha.add ihb
    | inv _ _ iha => exact isAlgebraic_inv_of_algebra iha
    | mul _ _ _ _ iha ihb => exact iha.mul ihb
  rw [Algebra.isAlgebraic_def]
  rintro ⟨x, hx⟩
  exact hrec x hx

/-- Smallest rank in a matrix subspace (Lemma 3.10 of `arXiv:2503.22633`):
every `d`-dimensional subspace of `n × n` complex matrices (`d ≥ 1`) contains a nonzero matrix
of rank at most `n - ⌊√(d - 1)⌋`. -/
theorem lemma_smallest_rank_in_matrix_subspace {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hd : 1 ≤ Module.finrank ℂ V) :
    ∃ M ∈ V, M ≠ 0 ∧ M.rank ≤ n - Nat.sqrt (Module.finrank ℂ V - 1) := by
  classical
  set d := Module.finrank ℂ V
  set k := Nat.sqrt (d - 1)
  set r := n - k
  by_cases hk0 : k = 0
  · have hrn : r = n := by omega
    have hbot : V ≠ ⊥ := fun h => by simp [d, h] at hd
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨M, hMV, hMne⟩
    refine ⟨M, hMV, hMne, ?_⟩
    rw [hrn]
    simpa [Matrix.rank] using Matrix.rank_le_card_height M
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hd_le : d ≤ n * n := by
    have h := Submodule.finrank_le V
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at h
    exact h
  have hk_lt_n : k < n := Nat.sqrt_lt'.mpr (by rw [sq]; omega)
  have hr_pos : 0 < r := by omega
  have hr_lt_n : r < n := by omega
  have hnr_eq_k : n - r = k := by omega
  have hk_sq_le : k * k ≤ d - 1 := Nat.sqrt_le (d - 1)
  by_contra hcontra
  push Not at hcontra
  have hV_only0 : ∀ M ∈ V, M.rank ≤ r → M = 0 := by
    intro M hMV hMr
    by_contra hMne
    exact absurd (hcontra M hMV hMne) (not_lt_of_ge hMr)
  let Q := Matrix (Fin n) (Fin n) ℂ ⧸ V
  let m := Module.finrank ℂ Q
  have hm_add_d : m + d = n * n := by
    have h := Submodule.finrank_quotient_add_finrank V
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at h
    exact h
  let bQ : Module.Basis (Fin m) ℂ Q := Module.finBasis ℂ Q
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j =>
    Matrix.of fun i' j' => if i' = i ∧ j' = j then 1 else 0
  let pL : Fin m → MvPolynomial (Fin n × Fin n) ℂ := fun t =>
    ∑ ij : Fin n × Fin n, MvPolynomial.C (bQ.coord t (V.mkQ (E ij.1 ij.2))) * MvPolynomial.X ij
  have hpL_hom : ∀ t, (pL t).IsHomogeneous 1 := fun t =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun ij _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  have hpL_eval : ∀ (x : Fin n × Fin n → ℂ) (t : Fin m),
      MvPolynomial.aeval x (pL t) =
        bQ.coord t (V.mkQ (Matrix.of fun i j => x (i, j))) := by
    intro x t
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
    have hM_eq : M = ∑ ij : Fin n × Fin n, x ij • E ij.1 ij.2 := by
      ext a b
      simp only [M, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, E, smul_eq_mul]
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro ij _ hij
        have hne : ¬ (a = ij.1 ∧ b = ij.2) := fun ⟨h1, h2⟩ => hij (Prod.ext h1.symm h2.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    change MvPolynomial.aeval x (pL t) = bQ.coord t (V.mkQ M)
    rw [hM_eq, map_sum]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun ij _ => mul_comm _ _
  let MinorIdx := (Fin (r + 1) → Fin n) × (Fin (r + 1) → Fin n)
  let pMinor : MinorIdx → MvPolynomial (Fin n × Fin n) ℂ := fun fg =>
    (Matrix.of fun j k : Fin (r + 1) =>
      (MvPolynomial.X (fg.1 j, fg.2 k) : MvPolynomial (Fin n × Fin n) ℂ)).det
  have hpMinor_hom : ∀ fg, (pMinor fg).IsHomogeneous (r + 1) := fun fg =>
    isHomogeneous_det_submatrix_X fg.1 fg.2
  let I : Ideal (MvPolynomial (Fin n × Fin n) ℂ) :=
    Ideal.span (Set.range (Sum.elim pL pMinor))
  have hzero_locus : (0 : Fin n × Fin n → ℂ) ∈ MvPolynomial.zeroLocus ℂ I := by
    intro p hp
    change p ∈ I at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      rcases hp with ⟨u, rfl⟩
      rcases u with t | fg
      · have hev := hpL_eval 0 t
        have hmat0 : (Matrix.of fun i j => (0 : Fin n × Fin n → ℂ) (i, j)) = 0 := by ext; rfl
        rw [hmat0, map_zero, map_zero] at hev
        exact hev
      · have hev := eval_minor_submatrix (0 : Matrix (Fin n) (Fin n) ℂ) fg.1 fg.2
        dsimp only [Sum.elim_inr]
        change MvPolynomial.aeval (0 : Fin n × Fin n → ℂ) (pMinor fg) =
          ((0 : Matrix (Fin n) (Fin n) ℂ).submatrix fg.1 fg.2).det at hev
        change MvPolynomial.aeval (0 : Fin n × Fin n → ℂ) (pMinor fg) = 0
        rw [hev]
        simp
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]
  have h1_not_mem : (1 : MvPolynomial (Fin n × Fin n) ℂ) ∉ I := by
    intro h1
    have h0 := hzero_locus (1 : MvPolynomial (Fin n × Fin n) ℂ) h1
    simp at h0
  have hzero_only0 : ∀ x : Fin n × Fin n → ℂ,
      x ∈ MvPolynomial.zeroLocus ℂ I → x = 0 := by
    intro x hx
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
    have hM_V : M ∈ V := by
      rw [← Submodule.Quotient.mk_eq_zero V]
      apply bQ.ext_elem
      intro t
      rw [map_zero, Finsupp.zero_apply]
      change bQ.coord t (V.mkQ M) = 0
      rw [← hpL_eval x t]
      exact hx (pL t) (Ideal.subset_span ⟨Sum.inl t, rfl⟩)
    have hM_rank : M.rank ≤ r := by
      rw [rank_le_iff_all_submatrix_det_eq_zero]
      intro ρ κ
      have hmin := hx (pMinor (ρ, κ)) (Ideal.subset_span ⟨Sum.inr (ρ, κ), rfl⟩)
      have hdet := eval_minor_submatrix M ρ κ
      change MvPolynomial.aeval x (pMinor (ρ, κ)) = (M.submatrix ρ κ).det at hdet
      rw [MvPolynomial.aeval_eq_eval] at hdet
      exact hdet.symm.trans hmin
    have hM0 : M = 0 := hV_only0 M hM_V hM_rank
    ext ij
    have hij := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N ij.1 ij.2) hM0
    simpa [M] using hij
  have hX_rad : ∀ ij : Fin n × Fin n,
      (MvPolynomial.X ij : MvPolynomial (Fin n × Fin n) ℂ) ∈ I.radical := by
    intro ij
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
    intro x hx
    simp [hzero_only0 x hx]
  have hN_ex : ∀ ij : Fin n × Fin n,
      ∃ N : ℕ, 1 ≤ N ∧ (MvPolynomial.X ij : MvPolynomial (Fin n × Fin n) ℂ) ^ N ∈ I := by
    intro ij
    rcases hX_rad ij with ⟨N, hN⟩
    refine ⟨N, ?_, hN⟩
    by_contra hN0
    have h0 : N = 0 := by omega
    rw [h0, pow_zero] at hN
    exact h1_not_mem hN
  choose N hN_pos hN_mem using hN_ex
  have hrep : ∀ ij : Fin n × Fin n,
      ∃ (hL : Fin m → MvPolynomial (Fin n × Fin n) ℂ)
        (hM : MinorIdx → MvPolynomial (Fin n × Fin n) ℂ),
        (∀ t, (hL t).IsHomogeneous (N ij - 1)) ∧
        (MvPolynomial.X ij : MvPolynomial (Fin n × Fin n) ℂ) ^ N ij =
          (∑ t : Fin m, hL t * pL t) + ∑ fg : MinorIdx, hM fg * pMinor fg := by
    intro ij
    have hmem := hN_mem ij
    change (MvPolynomial.X ij) ^ N ij ∈ Submodule.span (MvPolynomial (Fin n × Fin n) ℂ)
      (Set.range (Sum.elim pL pMinor)) at hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc' : (MvPolynomial.X ij : MvPolynomial (Fin n × Fin n) ℂ) ^ N ij =
        (∑ t : Fin m, c (Sum.inl t) * pL t) +
          ∑ fg : MinorIdx, c (Sum.inr fg) * pMinor fg := by
      rw [← hc, Fintype.sum_sum_type]
      simp [smul_eq_mul]
    have hhom := congrArg (MvPolynomial.homogeneousComponent (N ij)) hc'
    have hXhom : ((MvPolynomial.X ij : MvPolynomial (Fin n × Fin n) ℂ) ^ N ij).IsHomogeneous
        (N ij) := by
      have h := MvPolynomial.IsHomogeneous.pow (MvPolynomial.isHomogeneous_X ℂ ij) (N ij)
      simpa using h
    rw [MvPolynomial.homogeneousComponent_eq_self hXhom, map_add, map_sum, map_sum] at hhom
    let hL : Fin m → MvPolynomial (Fin n × Fin n) ℂ := fun t =>
      MvPolynomial.homogeneousComponent (N ij - 1) (c (Sum.inl t))
    let hM : MinorIdx → MvPolynomial (Fin n × Fin n) ℂ := fun fg =>
      if r + 1 ≤ N ij then MvPolynomial.homogeneousComponent (N ij - (r + 1)) (c (Sum.inr fg))
      else 0
    refine ⟨hL, hM, fun t => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [hhom]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [homogeneousComponent_mul_isHomogeneous_eq (N ij) 1 _ _ (hpL_hom t)]
      simp [hN_pos ij, hL]
    · refine Finset.sum_congr rfl fun fg _ => ?_
      rw [homogeneousComponent_mul_isHomogeneous_eq (N ij) (r + 1) _ _ (hpMinor_hom fg)]
      by_cases hr : r + 1 ≤ N ij <;> simp [hr, hM]
  choose hL hM hhL_hom hhL_eq using hrep
  -- Parametric rank-≤-r polynomial ring
  let ι := (Fin k × Fin r) ⊕ (Fin r × Fin r) ⊕ (Fin r × Fin k)
  let Ppoly := MvPolynomial ι ℂ
  let C_mat : Matrix (Fin n) (Fin r) Ppoly := Matrix.of fun i l =>
    if hi : (i : ℕ) < r then (if (i : ℕ) = (l : ℕ) then 1 else 0)
    else MvPolynomial.X (Sum.inl (⟨(i : ℕ) - r, by omega⟩, l))
  let D_mat : Matrix (Fin r) (Fin n) Ppoly := Matrix.of fun l j =>
    if hj : (j : ℕ) < r then MvPolynomial.X (Sum.inr (Sum.inl (l, ⟨j, hj⟩)))
    else MvPolynomial.X (Sum.inr (Sum.inr (l, ⟨(j : ℕ) - r, by omega⟩)))
  let A_mat : Matrix (Fin n) (Fin n) Ppoly := C_mat * D_mat
  let φ : MvPolynomial (Fin n × Fin n) ℂ →ₐ[ℂ] Ppoly :=
    MvPolynomial.aeval (fun ij : Fin n × Fin n => A_mat ij.1 ij.2)
  have hφ_minor : ∀ fg : MinorIdx, φ (pMinor fg) = 0 := by
    intro fg
    rw [show φ (pMinor fg) = (A_mat.submatrix fg.1 fg.2).det from
      eval_minor_submatrix A_mat fg.1 fg.2]
    exact submatrix_det_mul_eq_zero C_mat D_mat fg.1 fg.2
  have hφ_pow : ∀ ij : Fin n × Fin n,
      φ (MvPolynomial.X ij) ^ N ij = ∑ t : Fin m, φ (hL ij t) * φ (pL t) := by
    intro ij
    have h := congrArg φ (hhL_eq ij)
    rw [map_pow, map_add, map_sum, map_sum] at h
    simpa [map_mul, hφ_minor] using h
  -- Integral extension from S = adjoin (φ (pL t)) to B = φ.range
  let B := φ.range
  let ψ : MvPolynomial (Fin n × Fin n) ℂ →ₐ[ℂ] B := φ.codRestrict B fun p => ⟨p, rfl⟩
  let S : Subalgebra ℂ B := Algebra.adjoin ℂ (Set.range fun t : Fin m => ψ (pL t))
  let Fset : Finset (Fin n × Fin n →₀ ℕ) :=
    (Fintype.piFinset fun ij : Fin n × Fin n => Finset.range (N ij)).image
      Finsupp.equivFunOnFinite.symm
  let Msub : Submodule S B :=
    Submodule.span S ((fun μ => ψ (MvPolynomial.monomial μ 1)) '' (Fset : Set _))
  have hMsub_fg : Msub.FG := ⟨Finset.image (fun μ => ψ (MvPolynomial.monomial μ 1)) Fset, by
    rw [Finset.coe_image]⟩
  have hmon_mem : ∀ (deg : ℕ) (μ : Fin n × Fin n →₀ ℕ), μ.degree = deg →
      ψ (MvPolynomial.monomial μ 1) ∈ Msub := by
    intro deg
    induction deg using Nat.strong_induction_on with
    | ind deg ih =>
      intro μ hμ_deg
      by_cases hlt : ∀ ij : Fin n × Fin n, μ ij < N ij
      · refine Submodule.subset_span ⟨μ, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨fun ij => μ ij, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro ij
          exact Finset.mem_range.mpr (hlt ij)
        · ext ij; simp [Finsupp.equivFunOnFinite]
      · push Not at hlt
        rcases hlt with ⟨ij₀, hij₀⟩
        let μ' : Fin n × Fin n →₀ ℕ := μ - Finsupp.single ij₀ (N ij₀)
        have hμ_split : μ = μ' + Finsupp.single ij₀ (N ij₀) := by
          ext ij
          simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : ij₀ = ij
          · subst h; simp only [↓reduceIte]; omega
          · simp [h]
        have hmon_mul : (MvPolynomial.monomial μ 1 : MvPolynomial (Fin n × Fin n) ℂ) =
            MvPolynomial.monomial μ' 1 * (MvPolynomial.X ij₀) ^ N ij₀ := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
            hμ_split]
        have hdeg_μ' : μ'.degree + N ij₀ = deg := by
          rw [← hμ_deg, hμ_split, map_add, Finsupp.degree_single]
        have hsum_eq : ψ (MvPolynomial.monomial μ 1) =
            ∑ t : Fin m, (⟨ψ (pL t), Algebra.subset_adjoin ⟨t, rfl⟩⟩ : S) •
              ψ (MvPolynomial.monomial μ' 1 * hL ij₀ t) := by
          apply Subtype.ext
          change B.val (ψ (MvPolynomial.monomial μ 1)) =
            B.val (∑ t : Fin m, (⟨ψ (pL t), Algebra.subset_adjoin ⟨t, rfl⟩⟩ : S) •
              ψ (MvPolynomial.monomial μ' 1 * hL ij₀ t))
          rw [map_sum]
          have hval_ψ : ∀ q, B.val (ψ q) = φ q := fun _ => rfl
          have hval_S : ∀ t : Fin m,
              B.val (algebraMap S B ⟨ψ (pL t), Algebra.subset_adjoin ⟨t, rfl⟩⟩) = φ (pL t) :=
            fun _ => rfl
          simp_rw [Algebra.smul_def, map_mul, hval_S, hval_ψ]
          rw [hmon_mul, map_mul, map_pow, hφ_pow ij₀, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
        rw [hsum_eq]
        refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
        let prodPoly := MvPolynomial.monomial μ' 1 * hL ij₀ t
        have hprod_eq : prodPoly = ∑ ν ∈ prodPoly.support,
            (prodPoly.coeff ν) • MvPolynomial.monomial ν 1 := by
          conv_lhs => rw [prodPoly.as_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [show MvPolynomial.monomial μ' 1 * hL ij₀ t = prodPoly from rfl, hprod_eq, map_sum]
        refine Submodule.sum_mem _ fun ν hν => ?_
        rw [map_smul, ← IsScalarTower.algebraMap_smul S]
        refine Submodule.smul_mem _ _ (ih ν.degree ?_ ν rfl)
        have hsupp_deg : ν.degree = μ'.degree + (N ij₀ - 1) := by
          have hhom_prod : prodPoly.IsHomogeneous (μ'.degree + (N ij₀ - 1)) :=
            (MvPolynomial.isHomogeneous_monomial 1 rfl).mul (hhL_hom ij₀ t)
          have hw := hhom_prod (MvPolynomial.mem_support_iff.mp hν)
          simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe,
            Finsupp.linearCombination_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul,
            mul_one] at hw
          exact hw
        have hN_ge1 := hN_pos ij₀
        omega
  have hMsub_top : Msub = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, ⟨p, rfl⟩⟩ _
    have hp_eq : p = ∑ μ ∈ p.support, p.coeff μ • MvPolynomial.monomial μ 1 := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    change ψ p ∈ Msub
    rw [hp_eq, map_sum]
    refine Submodule.sum_mem _ fun μ _ => ?_
    rw [map_smul, ← IsScalarTower.algebraMap_smul S]
    exact Submodule.smul_mem _ _ (hmon_mem μ.degree μ rfl)
  have hB_finite : Module.Finite S B := Module.finite_def.mpr (hMsub_top ▸ hMsub_fg)
  have hB_integral : Algebra.IsIntegral S B := Algebra.IsIntegral.of_finite S B
  -- Pass to FractionRing K
  let K := FractionRing Ppoly
  let ιK : Ppoly →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ Ppoly K
  let sK : Set K := Set.range fun t : Fin m => ιK (φ (pL t))
  let SK : Subalgebra ℂ K := Algebra.adjoin ℂ sK
  let EK : IntermediateField ℂ K := IntermediateField.adjoin ℂ sK
  have hA_alg_EK : ∀ i j : Fin n, IsAlgebraic EK (ιK (A_mat i j)) := by
    intro i j
    have hint : IsIntegral S (ψ (MvPolynomial.X (i, j))) :=
      Algebra.IsIntegral.isIntegral (R := S) (ψ (MvPolynomial.X (i, j)))
    rcases hint with ⟨q, hq_monic, hq_eval⟩
    let fSE : S →+* EK :=
      { toFun := fun x => ⟨ιK (x.1.1), by
          have hx : x.1 ∈ (S : Set B) := x.2
          have hsub : Algebra.adjoin ℂ (Set.range fun t : Fin m => ψ (pL t)) ≤
              (Subalgebra.comap (ιK.comp B.val) EK.toSubalgebra) := by
            refine Algebra.adjoin_le ?_
            rintro _ ⟨t, rfl⟩
            exact IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩
          exact hsub hx⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    refine IsIntegral.isAlgebraic ⟨q.map fSE, hq_monic.map fSE, ?_⟩
    have hmap : ιK (A_mat i j) =
        (ιK.comp B.val) (ψ (MvPolynomial.X (i, j))) := by
      change ιK (A_mat i j) = ιK (φ (MvPolynomial.X (i, j)))
      rw [show φ (MvPolynomial.X (i, j)) = A_mat i j from MvPolynomial.aeval_X _ _]
    rw [hmap]
    change Polynomial.eval₂ (algebraMap EK K) ((ιK.comp B.val) (ψ (MvPolynomial.X (i, j))))
      (q.map fSE) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap EK K).comp fSE =
        (ιK.comp B.val).toRingHom.comp (algebraMap S B) := RingHom.ext fun x => rfl
    rw [hcomp]
    erw [← Polynomial.hom_eval₂ q (algebraMap S B) (ιK.comp B.val).toRingHom
      (ψ (MvPolynomial.X (i, j)))]
    change (ιK.comp B.val) (Polynomial.aeval (ψ (MvPolynomial.X (i, j))) q) = 0
    rw [Polynomial.aeval_def, hq_eval, map_zero]
  -- Entries of C_mat and D_mat (hence all variables X v) are algebraic over EK
  let Q_K : Matrix (Fin r) (Fin r) K := Matrix.of fun i j =>
    ιK (MvPolynomial.X (Sum.inr (Sum.inl (i, j))))
  have hQ_alg : ∀ i j : Fin r, IsAlgebraic EK (Q_K i j) := by
    intro i j
    have hij : A_mat ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        MvPolynomial.X (Sum.inr (Sum.inl (i, j))) := by
      simp only [A_mat, Matrix.mul_apply, C_mat, D_mat, Matrix.of_apply, Fin.isLt, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        have hne : (i : ℕ) ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    change IsAlgebraic EK (ιK (MvPolynomial.X (Sum.inr (Sum.inl (i, j)))))
    rw [← hij]
    exact hA_alg_EK ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hQ_det_ne : Q_K.det ≠ 0 := by
    let Q_poly : Matrix (Fin r) (Fin r) Ppoly := Matrix.of fun i j =>
      MvPolynomial.X (Sum.inr (Sum.inl (i, j)))
    have hdet_eq : Q_K.det = ιK Q_poly.det := by
      change (ιK.toRingHom.mapMatrix Q_poly).det = ιK.toRingHom Q_poly.det
      rw [RingHom.map_det]
    rw [hdet_eq]
    intro h0
    have hpoly0 : Q_poly.det = 0 :=
      (IsFractionRing.injective Ppoly K) (by change ιK Q_poly.det = ιK 0; rw [h0, map_zero])
    let x₀ : ι → ℂ := fun v => match v with
      | Sum.inr (Sum.inl (i, j)) => if i = j then 1 else 0
      | _ => 0
    have hev := congrArg (MvPolynomial.eval x₀) hpoly0
    rw [map_zero] at hev
    change (MvPolynomial.eval x₀ Q_poly.det) = 0 at hev
    rw [RingHom.map_det] at hev
    have hId : ((MvPolynomial.eval x₀).mapMatrix Q_poly) = 1 := by
      ext i j
      simp [Q_poly, x₀, Matrix.one_apply]
    rw [hId, Matrix.det_one] at hev
    exact one_ne_zero hev
  let PQ_K : Matrix (Fin k) (Fin r) K := Matrix.of fun a j =>
    ιK (A_mat ⟨r + a.1, by omega⟩ ⟨j.1, by omega⟩)
  have hPQ_alg : ∀ a j, IsAlgebraic EK (PQ_K a j) := fun a j => hA_alg_EK _ _
  have hPQ_eq : ∀ (a : Fin k) (l : Fin r),
      PQ_K a l = ∑ m' : Fin r, ιK (MvPolynomial.X (Sum.inl (a, m'))) * Q_K m' l := by
    intro a l
    simp only [PQ_K, Matrix.of_apply, A_mat, Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    have ha_ge : ¬ (r + a.1 < r) := by omega
    simp only [C_mat, D_mat, Matrix.of_apply, ha_ge, ↓reduceDIte, l.isLt]
    congr 2
    ext
    simp
  have hX_alg_EK : ∀ v : ι, IsAlgebraic EK (ιK (MvPolynomial.X v)) := by
    rintro (⟨a, l⟩ | ⟨i, j⟩ | ⟨l, b⟩)
    · have hformula : ιK (MvPolynomial.X (Sum.inl (a, l))) =
          (∑ j : Fin r, PQ_K a j * Q_K.adjugate j l) / Q_K.det := by
        have hadj : ∀ m' : Fin r,
            ∑ j : Fin r, Q_K m' j * Q_K.adjugate j l = if m' = l then Q_K.det else 0 := by
          intro m'
          have h := congrFun (congrFun (Matrix.mul_adjugate Q_K) m') l
          simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
        have hnum : (∑ j : Fin r, PQ_K a j * Q_K.adjugate j l) =
            ιK (MvPolynomial.X (Sum.inl (a, l))) * Q_K.det := by
          simp_rw [hPQ_eq, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc, ← Finset.mul_sum, hadj]
          simp
        rw [hnum, mul_div_cancel_right₀ _ hQ_det_ne]
      rw [hformula, div_eq_mul_inv]
      refine (isAlgebraic_finset_sum Finset.univ _ fun j _ =>
        (hPQ_alg a j).mul (isAlgebraic_adjugate_entry Q_K hQ_alg j l)).mul ?_
      exact isAlgebraic_inv_of_algebra (isAlgebraic_det Q_K hQ_alg)
    · exact hQ_alg i j
    · have hij : A_mat ⟨l.1, by omega⟩ ⟨r + b.1, by omega⟩ =
          MvPolynomial.X (Sum.inr (Sum.inr (l, b))) := by
        simp only [A_mat, Matrix.mul_apply, C_mat, D_mat, Matrix.of_apply, l.isLt, ↓reduceDIte]
        rw [Finset.sum_eq_single l]
        · have hb_ge : ¬ (r + b.1 < r) := by omega
          simp [hb_ge]
        · intro m' _ hm'
          have hne : (l : ℕ) ≠ (m' : ℕ) := fun h => hm' (Fin.ext h.symm)
          simp [hne]
        · intro hl; exact absurd (Finset.mem_univ _) hl
      rw [← hij]
      exact hA_alg_EK ⟨l.1, by omega⟩ ⟨r + b.1, by omega⟩
  -- Transcendence basis X_K for K / ℂ
  let XK : ι → K := fun v => ιK (MvPolynomial.X v)
  have hXK_indep : AlgebraicIndependent ℂ XK :=
    (MvPolynomial.algebraicIndependent_X ι ℂ).map' (IsFractionRing.injective Ppoly K)
  have hXK_alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range XK)) K := by
    have hp_mem : ∀ p : Ppoly, ιK p ∈ Algebra.adjoin ℂ (Set.range XK) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ z
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add]
        exact add_mem hp₁ hp₂
      | mul_X p v hp =>
        rw [map_mul]
        exact mul_mem hp (Algebra.subset_adjoin ⟨v, rfl⟩)
    rw [Algebra.isAlgebraic_def]
    intro z
    rcases IsFractionRing.div_surjective (A := Ppoly) z with ⟨num, den, hden0, hdiv⟩
    have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden0
    have hdenK0 : ιK den ≠ 0 := fun h =>
      hden_ne ((IsFractionRing.injective Ppoly K) (by change ιK den = ιK 0; rw [h, map_zero]))
    let q : Polynomial (Algebra.adjoin ℂ (Set.range XK)) :=
      Polynomial.C ⟨ιK den, hp_mem den⟩ * Polynomial.X -
        Polynomial.C ⟨ιK num, hp_mem num⟩
    have hq0 : q ≠ 0 := by
      intro hq
      have h1 := congrArg (fun f : Polynomial _ => f.coeff 1) hq
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
      exact hdenK0 (congrArg Subtype.val h1)
    refine ⟨q, hq0, ?_⟩
    rw [Polynomial.aeval_def]
    simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    change ιK den * z - ιK num = 0
    have hzd : z = (ιK num) / (ιK den) := hdiv.symm
    rw [hzd, mul_div_cancel₀ _ hdenK0, sub_self]
  have hXK_tb : IsTranscendenceBasis ℂ XK :=
    (hXK_indep.isTranscendenceBasis_iff_isAlgebraic).mpr hXK_alg
  have hEK_K : Algebra.IsAlgebraic EK K :=
    (hXK_tb.isAlgebraic_iff (S := EK.toSubalgebra)).mpr hX_alg_EK
  -- EK is algebraic over SK, hence K is algebraic over SK
  have hSK_le_EK : SK ≤ EK.toSubalgebra :=
    Algebra.adjoin_le fun _ hx => IntermediateField.subset_adjoin _ _ hx
  let _ : Algebra SK EK := (Subalgebra.inclusion hSK_le_EK).toRingHom.toAlgebra
  have _ : IsScalarTower SK EK K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hSK_EK : Algebra.IsAlgebraic SK EK := isAlgebraic_intermediateField_adjoin sK
  have hSK_K : Algebra.IsAlgebraic SK K := Algebra.IsAlgebraic.trans SK EK K
  have htr_le : Algebra.trdeg ℂ K ≤ #sK := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ sK
  have hle_tr : #ι ≤ Algebra.trdeg ℂ K := hXK_indep.cardinalMk_le_trdeg
  have hsK_le : #sK ≤ (m : Cardinal) := by
    have h := Cardinal.mk_range_le_lift (f := fun t : Fin m => ιK (φ (pL t)))
    simpa using h
  have hι_le_m : #ι ≤ (m : Cardinal) := hle_tr.trans (htr_le.trans hsK_le)
  have hcard_ι : #ι = ((k * r + r * r + r * k : ℕ) : Cardinal) := by
    rw [Cardinal.mk_fintype]
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  rw [hcard_ι, Nat.cast_le] at hι_le_m
  have hsum_eq : k * r + r * r + r * k + k * k = n * n := by
    have hkr : k + r = n := by omega
    calc
      k * r + r * r + r * k + k * k = (k + r) * (k + r) := by ring
      _ = n * n := by rw [hkr]
  omega

end Papers.arxiv_2503_22633
