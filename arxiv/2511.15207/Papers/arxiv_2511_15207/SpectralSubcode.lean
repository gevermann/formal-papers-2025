module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.PowerBasis

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IrreducibleRing

/-!
# Span-to-Griesmer Subcode Bounds and Irreducible Characteristic Polynomials

Coding-theoretic subcode support bounds and matrix-spectral infrastructure for Type-I and Type-II
generalized repetition codes over finite fields (`arXiv:2511.15207v1`):

* **Span-to-Griesmer subcode bounds**:
  `griesmerBound_le_card_supportUnion_of_forall_le_hammingNorm`,
  `griesmerBound_le_card_supportUnion_finset`, `griesmerBound_le_card_supportUnion`, and
  `griesmerBound_le_card_supportUnion_fintype`.
* **Irreducible characteristic polynomial spectral units & independence**:
  `isUnit_sum_smul_pow_of_irreducible_charpoly`, `linearIndependent_pow_of_irreducible_charpoly`,
  `linearIndependent_vecMul_pow_of_irreducible_charpoly`,
  `linearIndependent_mulVec_pow_of_irreducible_charpoly`, and `isUnit_of_irreducible_charpoly`.
* **Characteristic polynomial realization and finite-field irreducibles**:
  `exists_charpoly_eq`, `exists_isUnit_charpoly_eq`, `not_exists_isUnit_charpoly_X_pow`,
  `exists_monic_irreducible_natDegree`, `exists_isUnit_irreducible_charpoly`, and
  `witness_irreducible_charpoly_fin_two_zmod_two`.

## Source correspondence

* Section IV.B and Section V.A of `arXiv:2511.15207v1`: Griesmer bound on linear subcodes spanned
  by linearly independent codewords, characteristic-polynomial matrix realization (unlabelled
  Characteristic polynomial lemma at lines 1495–1497), and spectral unit / orbit independence
  properties used in `\label{nonCyclic_mound}`.

## Formalization Notes

* In Section V.A (lines 1495–1497 of `arXiv:2511.15207v1`), the characteristic-polynomial lemma
  states that for every monic polynomial $f(x)$ of degree $k$ over $\mathbb{F}_q$ there exists
  $B \in GL_k(\mathbb{F}_q)$ with characteristic polynomial $f(x)$. Since $\det(B) = (-1)^k f(0)$,
  invertibility holds if and only if $f(0) \neq 0$ (`exists_isUnit_charpoly_eq`), while $f(x) = x^k$
  ($k \ge 1$) admits no invertible realization (`not_exists_isUnit_charpoly_X_pow`).
-/

public section

namespace Papers.arxiv_2511_15207

open Finset Matrix Polynomial

/-! ### 1. Span-to-Griesmer Subcode Bounds -/

section SpanToGriesmer

/-- **Span-to-Griesmer subcode lower bound (subcode minimum-weight form)**: if
`v : Fin r → Fin n → F` is `F`-linearly independent over a finite field `F` and every nonzero word
in `Submodule.span F (Set.range v)` has Hamming weight at least `d`, then
`griesmerBound (Fintype.card F) r d` is at most the size of the union of supports
`{j : Fin n | ∃ i : Fin r, v i j ≠ 0}`. -/
theorem griesmerBound_le_card_supportUnion_of_forall_le_hammingNorm
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r d : ℕ}
    (v : Fin r → Fin n → F) (hv_li : LinearIndependent F v)
    (hd : ∀ w ∈ Submodule.span F (Set.range v), w ≠ 0 → d ≤ hammingNorm w) :
    TauCeti.griesmerBound (Fintype.card F) r d ≤
      (Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin r, v i j ≠ 0).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [TauCeti.griesmerBound_zero_middle]
    exact Nat.zero_le _
  · classical
    let C₁ : Submodule F (Fin n → F) := Submodule.span F (Set.range v)
    have hdim₁ : Module.finrank F C₁ = r := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    let S : Set (Fin n) := {j : Fin n | ∃ i : Fin r, v i j ≠ 0}
    let _ : Fintype S := Subtype.fintype fun j : Fin n ↦ ∃ i : Fin r, v i j ≠ 0
    let C₂ : TauCeti.LinearCode F S := TauCeti.puncture C₁ S
    have hC₁_le : C₁ ≤ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F F) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩ j hj
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not] at hj
      exact hj i
    have hvanish : ∀ w ∈ C₁, ∀ j : Fin n, j ∉ S → w j = 0 :=
      fun w hw j hj ↦ Submodule.mem_pi.mp (hC₁_le hw) j hj
    have hdim₂ : Module.finrank F C₂ = r := by
      rw [← hdim₁]
      refine TauCeti.finrank_puncture_eq C₁ S fun w hw hwS ↦ ?_
      ext j
      by_cases hj : j ∈ S
      · exact hwS ⟨j, hj⟩
      · exact hvanish w hw j hj
    have hC₂_ne : C₂ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim₂
      omega
    have hd_le : d ≤ (C₂ : Set (S → F)).hammingMinDist := by
      have hC₂_add : C₂.toAddSubgroup ≠ ⊥ :=
        fun h ↦ hC₂_ne (Submodule.toAddSubgroup_injective h)
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC₂_add]
      intro y hy hy0
      rw [Submodule.mem_toAddSubgroup, TauCeti.mem_puncture] at hy
      obtain ⟨w, hwC₁, hwy⟩ := hy
      have hw0 : w ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hwy j, h0]; rfl)
      have hnorm_eq : hammingNorm y = hammingNorm w := by
        rw [hammingNorm, hammingNorm]
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hwy j]; exact (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
        have hjS : j ∈ S := by
          by_contra hj_not
          exact (Finset.mem_filter.mp hj).2 (hvanish w hwC₁ j hj_not)
        exact ⟨⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hwy ⟨j, hjS⟩]; exact (Finset.mem_filter.mp hj).2⟩, rfl⟩
      exact (hd w hwC₁ hw0).trans_eq hnorm_eq.symm
    have hg := TauCeti.griesmerBound_le_card hC₂_ne
    rw [hdim₂, Fintype.card_subtype] at hg
    exact (TauCeti.griesmerBound_mono_right hd_le (Fintype.card F) r).trans hg

/-- **Span-to-Griesmer subcode lower bound (`Finset` support-union form)**: if
`v : Fin r → Fin n → F` is `F`-linearly independent inside a linear code
`C : TauCeti.LinearCode F (Fin n)`, then
`griesmerBound (Fintype.card F) r (C : Set (Fin n → F)).hammingMinDist` is at most
`(Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin r, v i j ≠ 0).card`. -/
theorem griesmerBound_le_card_supportUnion_finset
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (v : Fin r → Fin n → F)
    (hv_mem : ∀ i, v i ∈ C) (hv_li : LinearIndependent F v) :
    TauCeti.griesmerBound (Fintype.card F) r (C : Set (Fin n → F)).hammingMinDist ≤
      (Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin r, v i j ≠ 0).card := by
  refine griesmerBound_le_card_supportUnion_of_forall_le_hammingNorm v hv_li fun w hw hw0 ↦ ?_
  have hwC : w ∈ C := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_mem) hw
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hwC hw0

/-- **Span-to-Griesmer subcode lower bound (`Set.ncard` form)**: if `v : Fin r → Fin n → F` is
`F`-linearly independent inside `C : TauCeti.LinearCode F (Fin n)`, then
`griesmerBound (Fintype.card F) r (C : Set (Fin n → F)).hammingMinDist ≤ S.ncard`, where
`S := {j : Fin n | ∃ i : Fin r, v i j ≠ 0}`. -/
theorem griesmerBound_le_card_supportUnion
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (v : Fin r → Fin n → F)
    (hv_mem : ∀ i, v i ∈ C) (hv_li : LinearIndependent F v) :
    TauCeti.griesmerBound (Fintype.card F) r (C : Set (Fin n → F)).hammingMinDist ≤
      ({j : Fin n | ∃ i : Fin r, v i j ≠ 0} : Set (Fin n)).ncard := by
  have hS : ({j : Fin n | ∃ i : Fin r, v i j ≠ 0} : Set (Fin n)) =
      ↑(Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin r, v i j ≠ 0) := by
    ext j; simp
  rw [hS, Set.ncard_coe_finset]
  exact griesmerBound_le_card_supportUnion_finset C v hv_mem hv_li

/-- **Span-to-Griesmer subcode lower bound (`Fintype` index form)**: for any finite index type
`ι` and `F`-linearly independent family `v : ι → Fin n → F` in `C`,
`griesmerBound (Fintype.card F) (Fintype.card ι) (C : Set (Fin n → F)).hammingMinDist` is at
most `(Finset.univ.filter fun j : Fin n ↦ ∃ i : ι, v i j ≠ 0).card`. -/
theorem griesmerBound_le_card_supportUnion_fintype
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (v : ι → Fin n → F)
    (hv_mem : ∀ i, v i ∈ C) (hv_li : LinearIndependent F v) :
    TauCeti.griesmerBound (Fintype.card F) (Fintype.card ι)
        (C : Set (Fin n → F)).hammingMinDist ≤
      (Finset.univ.filter fun j : Fin n ↦ ∃ i : ι, v i j ≠ 0).card := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hle := griesmerBound_le_card_supportUnion_finset C (fun i ↦ v (e i))
    (fun i ↦ hv_mem (e i)) (hv_li.comp e e.injective)
  have hfilter :
      (Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin (Fintype.card ι), (fun x ↦ v (e x)) i j ≠ 0) =
      Finset.univ.filter fun j : Fin n ↦ ∃ i : ι, v i j ≠ 0 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa [e] using hi⟩⟩
  rwa [hfilter] at hle

end SpanToGriesmer

/-! ### 2. Irreducible Characteristic Polynomial Spectral Units and Independence -/

section IrreducibleCharpoly

private lemma isCoprime_of_irreducible_not_dvd {F : Type*} [Field F] {p q : F[X]}
    (hp : Irreducible p) (hndvd : ¬ (p ∣ q)) : IsCoprime p q :=
  (EuclideanDomain.dvd_or_coprime p q hp).resolve_left hndvd

/-- **Irreducible characteristic polynomial matrix unit theorem**: if
`B : Matrix (Fin k) (Fin k) F` has irreducible characteristic polynomial `B.charpoly` over a field
`F`, then every nonzero `F`-linear combination `∑ i : Fin k, α i • B ^ i.1` is a unit in
`Matrix (Fin k) (Fin k) F`. -/
theorem isUnit_sum_smul_pow_of_irreducible_charpoly
    {F : Type*} [Field F] {k : ℕ} {B : Matrix (Fin k) (Fin k) F}
    (hB : Irreducible B.charpoly) {α : Fin k → F} (hα : α ≠ 0) :
    IsUnit (∑ i : Fin k, α i • B ^ i.1) := by
  let P : F[X] := ∑ i : Fin k, Polynomial.monomial i.1 (α i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hP_coeff : ∀ m : ℕ, P.coeff m = if h : m < k then α ⟨m, h⟩ else 0 := by
    intro m
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro j _ hj
        have hjval : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
        simp [hjval]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjval : j.1 ≠ m := fun h ↦ hm (h ▸ j.2)
      simp [hjval]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff i₀.1 = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hP_coeff i₀.1] at hc
    simp only [i₀.2, ↓reduceDIte] at hc
    exact hi₀ hc
  have hP_deg : P.natDegree < B.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_lt_iff_degree_lt hP_ne, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [hP_coeff m, dite_eq_right_iff]
    intro hlt
    exact absurd hlt (by omega)
  have hndvd : ¬ (B.charpoly ∣ P) := fun hdvd ↦
    (Polynomial.natDegree_le_of_dvd hdvd hP_ne).not_gt hP_deg
  obtain ⟨u, v, huv⟩ := (isCoprime_of_irreducible_not_dvd hB hndvd).symm
  have haeval_left : Polynomial.aeval B u * Polynomial.aeval B P = 1 := by
    have h := congrArg (Polynomial.aeval B) huv
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, add_zero] at h
    exact h
  have haeval_right : Polynomial.aeval B P * Polynomial.aeval B u = 1 := by
    have huv' : P * u + v * B.charpoly = 1 := by rw [mul_comm P u]; exact huv
    have h := congrArg (Polynomial.aeval B) huv'
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, add_zero] at h
    exact h
  have hP_eval : Polynomial.aeval B P = ∑ i : Fin k, α i • B ^ i.1 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.smul_def]
  rw [← hP_eval]
  exact ⟨⟨Polynomial.aeval B P, Polynomial.aeval B u, haeval_right, haeval_left⟩, rfl⟩

/-- If `B : Matrix (Fin k) (Fin k) F` has irreducible characteristic polynomial, then the powers
`B ^ 0, B ^ 1, ..., B ^ (k - 1)` are `F`-linearly independent in `Matrix (Fin k) (Fin k) F`. -/
theorem linearIndependent_pow_of_irreducible_charpoly
    {F : Type*} [Field F] {k : ℕ} {B : Matrix (Fin k) (Fin k) F}
    (hB : Irreducible B.charpoly) :
    LinearIndependent F (fun i : Fin k ↦ B ^ i.1) := by
  refine Fintype.linearIndependent_iff.mpr fun α hsum i ↦ by_contra fun hi ↦ ?_
  have hα : α ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
  have : Nonempty (Fin k) := ⟨i⟩
  have hunit := isUnit_sum_smul_pow_of_irreducible_charpoly hB hα
  rw [hsum] at hunit
  exact not_isUnit_zero hunit

/-- If `B : Matrix (Fin k) (Fin k) F` has irreducible characteristic polynomial and `u : Fin k → F`
is nonzero, then the row orbit vectors `u ᵥ* B ^ i.1` (`i : Fin k`) are `F`-linearly
independent. -/
theorem linearIndependent_vecMul_pow_of_irreducible_charpoly
    {F : Type*} [Field F] {k : ℕ} {B : Matrix (Fin k) (Fin k) F}
    (hB : Irreducible B.charpoly) {u : Fin k → F} (hu : u ≠ 0) :
    LinearIndependent F (fun i : Fin k ↦ u ᵥ* B ^ i.1) := by
  refine Fintype.linearIndependent_iff.mpr fun α hsum j ↦ by_contra fun hj ↦ ?_
  have hα : α ≠ 0 := fun h ↦ hj (by rw [h]; rfl)
  obtain ⟨M, hM⟩ := isUnit_sum_smul_pow_of_irreducible_charpoly hB hα
  have huM : u ᵥ* (M : Matrix (Fin k) (Fin k) F) = 0 := by
    rw [hM, Matrix.vecMul_sum]
    simpa only [Matrix.vecMul_smul] using hsum
  have hu0 : u = 0 := by
    calc
      u = u ᵥ* (1 : Matrix (Fin k) (Fin k) F) := (Matrix.vecMul_one u).symm
      _ = u ᵥ* ((M : Matrix (Fin k) (Fin k) F) * ↑M⁻¹) := by rw [Units.mul_inv]
      _ = (u ᵥ* (M : Matrix (Fin k) (Fin k) F)) ᵥ* ↑M⁻¹ := (Matrix.vecMul_vecMul u _ _).symm
      _ = 0 := by rw [huM, Matrix.zero_vecMul]
  exact hu hu0

/-- If `B : Matrix (Fin k) (Fin k) F` has irreducible characteristic polynomial and `u : Fin k → F`
is nonzero, then the column orbit vectors `B ^ i.1 *ᵥ u` (`i : Fin k`) are `F`-linearly
independent. -/
theorem linearIndependent_mulVec_pow_of_irreducible_charpoly
    {F : Type*} [Field F] {k : ℕ} {B : Matrix (Fin k) (Fin k) F}
    (hB : Irreducible B.charpoly) {u : Fin k → F} (hu : u ≠ 0) :
    LinearIndependent F (fun i : Fin k ↦ B ^ i.1 *ᵥ u) := by
  have hBt : Irreducible (Bᵀ).charpoly := by simpa using hB
  have hli := linearIndependent_vecMul_pow_of_irreducible_charpoly hBt hu
  simpa [Matrix.vecMul_transpose, ← Matrix.transpose_pow] using hli

/-- Any matrix `B : Matrix (Fin k) (Fin k) F` of size `2 ≤ k` whose characteristic polynomial is
irreducible over `F` is invertible (`IsUnit B`). -/
theorem isUnit_of_irreducible_charpoly
    {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) {B : Matrix (Fin k) (Fin k) F}
    (hB : Irreducible B.charpoly) : IsUnit B := by
  have hc0 : B.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : (Polynomial.X : F[X]) ∣ B.charpoly := Polynomial.X_dvd_iff.mpr h0
    have hdeg_le : B.charpoly.natDegree ≤ (Polynomial.X : F[X]).natDegree := by
      rcases hB.dvd_iff.mp hdvd with hu | hassoc
      · exact absurd hu Polynomial.not_isUnit_X
      · exact Polynomial.natDegree_le_of_dvd hassoc.dvd Polynomial.X_ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_X] at hdeg_le
    omega
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc0

end IrreducibleCharpoly

/-! ### 3. Characteristic Polynomial Matrix Realization and Finite-Field Irreducibles -/

section CharpolyRealization

/-- Every monic polynomial `f : F[X]` of degree `k` over a field `F` is the characteristic
polynomial of some `k × k` matrix over `F`. -/
theorem exists_charpoly_eq
    {F : Type*} [Field F] {k : ℕ} (f : F[X]) (hf_monic : f.Monic) (hf_deg : f.natDegree = k) :
    ∃ B : Matrix (Fin k) (Fin k) F, B.charpoly = f := by
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  let e : Fin pb.dim ≃ Fin k := finCongr hf_deg
  refine ⟨Matrix.reindex e e (Algebra.leftMulMatrix pb.basis pb.gen), ?_⟩
  rw [Matrix.charpoly_reindex, charpoly_leftMulMatrix pb,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf_monic]

/-- Every monic polynomial `f : F[X]` of degree `k` over a field `F` with nonzero constant term
`f.eval 0 ≠ 0` is the characteristic polynomial of an invertible matrix
`B : Matrix (Fin k) (Fin k) F`. -/
theorem exists_isUnit_charpoly_eq
    {F : Type*} [Field F] {k : ℕ} (f : F[X])
    (hf_monic : f.Monic) (hf_deg : f.natDegree = k) (hf0 : f.eval 0 ≠ 0) :
    ∃ B : Matrix (Fin k) (Fin k) F, IsUnit B ∧ B.charpoly = f := by
  obtain ⟨B, hB⟩ := exists_charpoly_eq f hf_monic hf_deg
  refine ⟨B, ?_, hB⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff, hB,
    Polynomial.coeff_zero_eq_eval_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hf0

/-- Sharpness of `f.eval 0 ≠ 0` in `exists_isUnit_charpoly_eq`: for `1 ≤ k`, no invertible
`k × k` matrix over `F` has characteristic polynomial `X ^ k`. -/
theorem not_exists_isUnit_charpoly_X_pow
    {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ B : Matrix (Fin k) (Fin k) F, IsUnit B ∧ B.charpoly = Polynomial.X ^ k := by
  rintro ⟨B, hunit, hchar⟩
  have hdet_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hunit
  have hdet_zero : B.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hchar, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero]
  rw [hdet_zero] at hdet_unit
  exact not_isUnit_zero hdet_unit

/-- Over any finite field `F` and for any positive degree `1 ≤ d`, there exists a monic
irreducible polynomial `f : F[X]` of degree `d`. -/
theorem exists_monic_irreducible_natDegree
    (F : Type*) [Field F] [Finite F] {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero d := ⟨by omega⟩
  let E := FiniteField.Extension F p d
  have : Fintype E := Fintype.ofFinite E
  let pb := Field.powerBasisOfFiniteOfSeparable F E
  have hfin : Module.finrank F E = d := FiniteField.finrank_extension F p d
  have hdeg : (minpoly F pb.gen).natDegree = d := by
    rw [pb.natDegree_minpoly, ← pb.finrank, hfin]
  exact ⟨minpoly F pb.gen, minpoly.monic pb.isIntegral_gen,
    minpoly.irreducible pb.isIntegral_gen, hdeg⟩

/-- Over any finite field `F` and for any dimension `2 ≤ k`, there exists an invertible matrix
`B : Matrix (Fin k) (Fin k) F` whose characteristic polynomial is irreducible over `F`. -/
theorem exists_isUnit_irreducible_charpoly
    (F : Type*) [Field F] [Finite F] {k : ℕ} (hk : 2 ≤ k) :
    ∃ B : Matrix (Fin k) (Fin k) F, IsUnit B ∧ Irreducible B.charpoly := by
  obtain ⟨f, hf_monic, hf_irr, hf_deg⟩ := exists_monic_irreducible_natDegree F (by omega : 1 ≤ k)
  obtain ⟨B, hB⟩ := exists_charpoly_eq f hf_monic hf_deg
  have hBirr : Irreducible B.charpoly := hB ▸ hf_irr
  exact ⟨B, isUnit_of_irreducible_charpoly hk hBirr, hBirr⟩

/-- Concrete witness on `Fin 2 → ZMod 2`: there exists an invertible `2 × 2` matrix `B` over
`ZMod 2` with irreducible characteristic polynomial, and its row orbit on `fun i ↦ if i = 0 ...`
is linearly independent inside `⊤`, attaining `griesmerBound 2 2 1 = 2`. -/
theorem witness_irreducible_charpoly_fin_two_zmod_two :
    ∃ B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      IsUnit B ∧ Irreducible B.charpoly ∧
      LinearIndependent (ZMod 2)
        (fun i : Fin 2 ↦ (fun j : Fin 2 ↦ if j = 0 then (1 : ZMod 2) else 0) ᵥ* B ^ i.1) ∧
      TauCeti.griesmerBound (Fintype.card (ZMod 2)) 2
        ((⊤ : TauCeti.LinearCode (ZMod 2) (Fin 2)) : Set (Fin 2 → ZMod 2)).hammingMinDist ≤
        (Finset.univ.filter fun j : Fin 2 ↦
          ∃ i : Fin 2,
            ((fun l : Fin 2 ↦ if l = 0 then (1 : ZMod 2) else 0) ᵥ* B ^ i.1) j ≠ 0).card := by
  obtain ⟨B, hB_unit, hB_irr⟩ := exists_isUnit_irreducible_charpoly (ZMod 2) (by decide : 2 ≤ 2)
  have hu : (fun j : Fin 2 ↦ if j = 0 then (1 : ZMod 2) else 0) ≠ 0 := by decide
  have hli := linearIndependent_vecMul_pow_of_irreducible_charpoly hB_irr hu
  exact ⟨B, hB_unit, hB_irr, hli,
    griesmerBound_le_card_supportUnion_finset ⊤ _ (fun _ ↦ Submodule.mem_top) hli⟩

end CharpolyRealization

end Papers.arxiv_2511_15207
