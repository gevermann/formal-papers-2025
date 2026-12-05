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

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.Finite.SumFree

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries, Dimension Symmetry, and Subfield Lifting for Binary Reciprocal Sum-Freedom

This module formalizes the foundational definitions and structural results from Sections 1 and 2 of
Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary
Multiplicative Inverse Function"* (`arXiv:2504.21805`):

1. **Binary multiplicative inverse, sum-free dimension sets, and Carlet's Conjecture**:
   defines `Papers.arxiv_2504_21805.binInv` ($f_{\mathrm{inv}}(x) = x^{-1}$ for $x \ne 0$,
   $f_{\mathrm{inv}}(0) = 0$), `Papers.arxiv_2504_21805.sumFreeSet` ($\mathrm{SF}_n$), and
   `Papers.arxiv_2504_21805.zeroSumDimSet` ($\mathcal{K}_n$), proving the zero-sum
   subspace characterization of $\mathcal{K}_n$ and its equivalence with
   `FiniteField.CarletSumFreeConjecture`.
2. **Dimension complement symmetry (Theorem 2.1)**: using the $2$-linearized nodal subspace
   polynomial $P_E(X) = \prod_{u \in E} (X - u)$ and affine coset reciprocity, proves that for any
   $n \ge 2$, $\mathbb{F}_{2^n}$ contains a $k$-dimensional zero-sum subspace if and only if it
   contains an $(n - k)$-dimensional zero-sum subspace, i.e.,
   `k ∈ zeroSumDimSet n ↔ n - k ∈ zeroSumDimSet n`.
3. **Subfield lifting (Theorem 2.3)**: for $l \ge 2$ with $l \mid n$ and an $r$-dimensional
   zero-sum $\mathbb{F}_2$-subspace $F \le \mathbb{F}_{2^n}$ whose $\mathbb{F}_{2^l}$-span has
   dimension $s$, proves via $2^l$-linearized subspace polynomials and orthogonal complementation
   that for every $0 \le t \le n / l - s$, $\mathbb{F}_{2^n}$ contains a $(t l + r)$-dimensional
   zero-sum subspace $F_t$ with $\dim_{\mathbb{F}_{2^l}}(\mathbb{F}_{2^l} F_t) = t + s$, together
   with the corresponding membership in $\mathcal{K}_n$ and the sharp upper-endpoint counterexample
   at $t = n / l - s$ when $F = \mathbb{F}_{2^l}$.

## Main declarations

* `Papers.arxiv_2504_21805.binInv`, `Papers.arxiv_2504_21805.sumFreeSet`,
  `Papers.arxiv_2504_21805.zeroSumDimSet`,
  `Papers.arxiv_2504_21805.mem_zeroSumDimSet_iff_exists_isZeroSumSubspace`,
  `Papers.arxiv_2504_21805.carletConjecture_iff_Icc_subset_zeroSumDimSet`.
* `Papers.arxiv_2504_21805.exists_isZeroSumSubspace_sub_of_exists`,
  `Papers.arxiv_2504_21805.theorem_2_1`: dimension complement symmetry $k \in \mathcal{K}_n \iff
  n - k \in \mathcal{K}_n$.
* `Papers.arxiv_2504_21805.galoisFieldAlgHomOfDvd`,
  `Papers.arxiv_2504_21805.theorem_2_3_frobeniusPow`,
  `Papers.arxiv_2504_21805.theorem_2_3`,
  `Papers.arxiv_2504_21805.theorem_2_3_mem_zeroSumDimSet`,
  `Papers.arxiv_2504_21805.theorem_2_3_mem_zeroSumDimSet_of_lt`,
  `Papers.arxiv_2504_21805.theorem_2_3_endpoint_counterexample`: subfield lifting theorem,
  $\mathcal{K}_n$ membership bounds, and endpoint counterexample.

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 1: `binInv`, `carletConjecture_iff_binInv`,
    `carletConjecture_iff_exists_zeroSum`.
  * Section 2, eqs. `\eqref{2.1}`–`\eqref{2.2}`: `sumFreeSet`, `zeroSumDimSet`,
    `mem_sumFreeSet`, `zeroSumDimSet_eq_sdiff`, `mem_zeroSumDimSet`,
    `mem_zeroSumDimSet_iff_exists_isZeroSumSubspace`,
    `carletConjecture_iff_Icc_subset_zeroSumDimSet`.
  * Section 2, Theorem 2.1: `exists_isZeroSumSubspace_sub_of_exists`,
    `theorem_2_1`.
  * Section 2, Theorem 2.3: `galoisFieldAlgHomOfDvd`,
    `theorem_2_3_frobeniusPow`, `theorem_2_3`, `theorem_2_3_mem_zeroSumDimSet`,
    `theorem_2_3_mem_zeroSumDimSet_of_lt`, `theorem_2_3_endpoint_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for the upper-endpoint boundary note on eq. `\eqref{2.3}` of
Theorem 2.3 when $F = \mathbb{F}_{2^l} F$ (`t = n / l - s`, `theorem_2_3_endpoint_counterexample`).
-/

public section

open Polynomial

namespace Papers.arxiv_2504_21805

/-! ### 1. Binary Multiplicative Inverse and Dimension Sets -/

section Definitions

/-- The binary multiplicative inverse function $f_{\mathrm{inv}}(x) = x^{-1}$ for $x \ne 0$ and
$f_{\mathrm{inv}}(0) = 0$ on a division ring `K`. -/
def binInv (K : Type*) [DivisionRing K] (x : K) : K :=
  x⁻¹

@[simp]
theorem binInv_apply (K : Type*) [DivisionRing K] (x : K) :
    binInv K x = x⁻¹ := by
  rfl

/-- Characterization of `FiniteField.CarletSumFreeConjecture` in terms of `binInv`. -/
theorem carletConjecture_iff_binInv :
    FiniteField.CarletSumFreeConjecture ↔
      ∀ n k : ℕ, 3 ≤ k → k ≤ n - 3 →
        ¬ FiniteField.IsSumFreeOrder (binInv (GaloisField 2 n)) k := by
  rw [FiniteField.carletSumFreeConjecture_iff]
  rfl

/-- Equivalence between `FiniteField.CarletSumFreeConjecture` and existence of $k$-dimensional
zero-sum $\mathbb{F}_2$-subspaces of `GaloisField 2 n` for all $3 \le k \le n - 3$. -/
theorem carletConjecture_iff_exists_zeroSum :
    FiniteField.CarletSumFreeConjecture ↔
      ∀ n k : ℕ, 3 ≤ k → k ≤ n - 3 →
        ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
          Module.finrank (ZMod 2) E = k ∧ FiniteField.IsZeroSumSubspace E :=
  FiniteField.carletSumFreeConjecture_iff_exists_isZeroSumSubspace

/-- The set $\mathrm{SF}_n = \{1 \le k \le n - 1 : f_{\mathrm{inv}} \text{ is } k\text{-th order
sum-free on } \mathbb{F}_{2^n}\}$. -/
noncomputable def sumFreeSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n - 1)).filter fun k ↦
    FiniteField.IsSumFreeOrder (binInv (GaloisField 2 n)) k

/-- Membership characterization for `sumFreeSet`. -/
@[simp]
theorem mem_sumFreeSet (n k : ℕ) :
    k ∈ sumFreeSet n ↔
      1 ≤ k ∧ k ≤ n - 1 ∧ FiniteField.IsSumFreeOrder (binInv (GaloisField 2 n)) k := by
  classical
  simp [sumFreeSet, Finset.mem_Icc, and_assoc]

/-- The set $\mathcal{K}_n = \{1, \dots, n - 1\} \setminus \mathrm{SF}_n$ of dimensions of
nontrivial proper zero-sum $\mathbb{F}_2$-subspaces of $\mathbb{F}_{2^n}$. -/
noncomputable def zeroSumDimSet (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (n - 1) \ sumFreeSet n

/-- Definitional complement identity $\mathcal{K}_n = \{1, \dots, n - 1\} \setminus \mathrm{SF}_n$.
-/
theorem zeroSumDimSet_eq_sdiff (n : ℕ) :
    zeroSumDimSet n = Finset.Icc 1 (n - 1) \ sumFreeSet n := by
  rfl

/-- Membership characterization for `zeroSumDimSet` via failure of $k$-th order sum-freedom. -/
theorem mem_zeroSumDimSet (n k : ℕ) :
    k ∈ zeroSumDimSet n ↔
      1 ≤ k ∧ k ≤ n - 1 ∧ ¬ FiniteField.IsSumFreeOrder (binInv (GaloisField 2 n)) k := by
  rw [zeroSumDimSet_eq_sdiff, Finset.mem_sdiff, Finset.mem_Icc, mem_sumFreeSet]
  tauto

/-- Membership characterization of $\mathcal{K}_n$ via $k$-dimensional zero-sum subspaces of
$\mathbb{F}_{2^n}$. -/
theorem mem_zeroSumDimSet_iff_exists_isZeroSumSubspace (n k : ℕ) :
    k ∈ zeroSumDimSet n ↔
      1 ≤ k ∧ k ≤ n - 1 ∧
        ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
          Module.finrank (ZMod 2) E = k ∧ FiniteField.IsZeroSumSubspace E := by
  rw [mem_zeroSumDimSet]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simpa [binInv] using FiniteField.not_isSumFreeOrder_inv_iff_exists_isZeroSumSubspace
    (K := GaloisField 2 n) k

/-- Carlet's Conjecture holds if and only if $\{3, \dots, n - 3\} \subseteq \mathcal{K}_n$ for all
$n \ge 6$. -/
theorem carletConjecture_iff_Icc_subset_zeroSumDimSet :
    FiniteField.CarletSumFreeConjecture ↔
      ∀ n : ℕ, 6 ≤ n → Finset.Icc 3 (n - 3) ⊆ zeroSumDimSet n := by
  rw [carletConjecture_iff_binInv]
  constructor
  · intro h n hn k hk
    rw [Finset.mem_Icc] at hk
    rw [mem_zeroSumDimSet]
    exact ⟨by omega, by omega, h n k hk.1 hk.2⟩
  · intro h n k hk3 hkn
    have hn6 : 6 ≤ n := by omega
    exact ((mem_zeroSumDimSet n k).mp (h n hn6 (Finset.mem_Icc.mpr ⟨hk3, hkn⟩))).2.2

end Definitions

/-! ### 2. Dimension Complement Symmetry (Theorem 2.1) -/

section DimensionSymmetry

/-- Over any finite characteristic-$2$ field `K` of $\mathbb{F}_2$-dimension $n \ge 2$, if `E` is a
$k$-dimensional zero-sum $\mathbb{F}_2$-subspace, then `K` contains an $(n - k)$-dimensional
zero-sum $\mathbb{F}_2$-subspace. -/
theorem exists_isZeroSumSubspace_sub_of_exists
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {E : Submodule (ZMod 2) K}
    (hK : 2 ≤ Module.finrank (ZMod 2) K)
    (hzero : FiniteField.IsZeroSumSubspace E) :
    ∃ W : Submodule (ZMod 2) K,
      Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) K - Module.finrank (ZMod 2) E ∧
        FiniteField.IsZeroSumSubspace W := by
  classical
  have _ : Module.Finite (ZMod 2) E := inferInstance
  have hlin : E.subspacePolynomial.IsQLinearized (Nat.card (ZMod 2)) :=
    Submodule.isQLinearized_subspacePolynomial E
  let L : K →ₗ[ZMod 2] K := hlin.evalLinearMap
  let W : Submodule (ZMod 2) K := LinearMap.range L
  have hker : LinearMap.ker L = E := by
    ext x
    rw [LinearMap.mem_ker, IsQLinearized.evalLinearMap_apply,
      Submodule.eval_subspacePolynomial_eq_zero_iff]
  have hdim : Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) K - Module.finrank (ZMod 2) E := by
    have hrank := LinearMap.finrank_range_add_finrank_ker L
    rw [hker] at hrank
    have hW_eq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (LinearMap.range L) := rfl
    omega
  refine ⟨W, hdim, ?_⟩
  rw [FiniteField.isZeroSumSubspace_iff]
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Finset K := Finset.univ
  let S_E : Finset K := (Set.toFinite (E : Set K)).toFinset
  let S_W : Finset K := (Set.toFinite (W : Set K)).toFinset
  let c₀ : K := ∏ v ∈ (Set.toFinite {v : K | v ∈ E ∧ v ≠ 0}).toFinset, v
  have hc₀_ne : c₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ ((Set.Finite.mem_toFinset _).mp hv).2
  have hmaps : ∀ x ∈ S_K, L x ∈ S_W := fun x _ ↦
    (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩
  have hfib_zero :
      ∑ x ∈ S_K with L x = 0, x⁻¹ = 0 := by
    have hfilt : (S_K.filter fun x ↦ L x = 0) = S_E := by
      ext x
      simp only [S_K, S_E, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.Finite.mem_toFinset, SetLike.mem_coe, ← hker, LinearMap.mem_ker]
    rw [hfilt]
    exact (FiniteField.isZeroSumSubspace_iff E).mp hzero
  have hfib_nz :
      ∀ w ∈ S_W, w ≠ 0 → ∑ x ∈ S_K with L x = w, x⁻¹ = c₀ * w⁻¹ := by
    intro w hw hw0
    obtain ⟨a, haL⟩ := (Set.Finite.mem_toFinset _).mp hw
    have ha_not : a ∉ E := fun haE ↦ by
      rw [← hker, LinearMap.mem_ker] at haE
      exact hw0 (haL.symm.trans haE)
    have hbij : (S_K.filter fun x ↦ L x = w) = S_E.image (fun u : K ↦ a + u) := by
      ext x
      simp only [S_K, S_E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Set.Finite.mem_toFinset, SetLike.mem_coe]
      constructor
      · intro hxL
        have hxma : x - a ∈ E := by
          rw [← hker, LinearMap.mem_ker, map_sub, hxL, haL, sub_self]
        exact ⟨x - a, hxma, add_sub_cancel a x⟩
      · rintro ⟨u, huE, rfl⟩
        rw [← hker, LinearMap.mem_ker] at huE
        rw [map_add, haL, huE, add_zero]
    rw [hbij, Finset.sum_image (fun u₁ _ u₂ _ h ↦ add_left_cancel h)]
    have hcoset := FiniteField.sum_inv_add_eq_div_eval_subspacePolynomial E ha_not
    have hPa : E.subspacePolynomial.eval a = w := by
      simpa [L, IsQLinearized.evalLinearMap_apply] using haL
    rw [hcoset, hPa, div_eq_mul_inv]
  have hsum_top : ∑ x ∈ S_K, x⁻¹ = 0 := by
    have htop := (FiniteField.isZeroSumSubspace_iff (⊤ : Submodule (ZMod 2) K)).mp
      (FiniteField.isZeroSumSubspace_top_of_finrank_ge_two hK)
    have hS_top : (Set.toFinite ((⊤ : Submodule (ZMod 2) K) : Set K)).toFinset = S_K := by
      ext x
      simp [S_K]
    rwa [hS_top] at htop
  have hpart : ∑ x ∈ S_K, x⁻¹ = c₀ * ∑ w ∈ S_W, w⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h0_mem : (0 : K) ∈ S_W := (Set.Finite.mem_toFinset _).mpr W.zero_mem
    have hsum_W_split : ∑ w ∈ S_W, w⁻¹ = ∑ w ∈ S_W.erase 0, w⁻¹ := by
      conv_lhs =>
        rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 S_W),
          inv_zero, zero_add]
    conv_lhs =>
      rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 S_W)]
    rw [hfib_zero, zero_add, hsum_W_split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    exact hfib_nz w (Finset.erase_subset 0 S_W hw) (Finset.ne_of_mem_erase hw)
  have hmul0 : c₀ * ∑ w ∈ S_W, w⁻¹ = 0 := hpart.symm.trans hsum_top
  exact (mul_eq_zero.mp hmul0).resolve_left hc₀_ne

/-- **Theorem 2.1** (Carlet 2024, Theorem 3): for all $n, k \in \mathbb{N}$,
$k \in \mathcal{K}_n$ if and only if $n - k \in \mathcal{K}_n$. -/
theorem theorem_2_1 (n k : ℕ) :
    k ∈ zeroSumDimSet n ↔ n - k ∈ zeroSumDimSet n := by
  by_cases hn2 : n < 2
  · have hsub : n - 1 = 0 := by omega
    have hIcc : Finset.Icc 1 (n - 1) = ∅ := by
      rw [hsub]
      decide
    simp [zeroSumDimSet, hIcc]
  · have hn2' : 2 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hfinK : Module.finrank (ZMod 2) (GaloisField 2 n) = n :=
      GaloisField.finrank 2 hn0
    have hdir : ∀ m : ℕ, m ∈ zeroSumDimSet n → n - m ∈ zeroSumDimSet n := by
      intro m hm
      rw [mem_zeroSumDimSet_iff_exists_isZeroSumSubspace] at hm ⊢
      rcases hm with ⟨hm1, hmn, E, hE, hzero⟩
      refine ⟨by omega, by omega, ?_⟩
      obtain ⟨W, hW, hWzero⟩ :=
        exists_isZeroSumSubspace_sub_of_exists (K := GaloisField 2 n)
          (by rw [hfinK]; exact hn2') hzero
      exact ⟨W, by rw [hW, hfinK, hE], hWzero⟩
    constructor
    · exact hdir k
    · intro hnk
      have hk1 : 1 ≤ k := by
        rw [mem_zeroSumDimSet] at hnk
        omega
      have hkn : k ≤ n := by
        rw [mem_zeroSumDimSet] at hnk
        omega
      have hsub : n - (n - k) = k := by omega
      have hk_mem := hdir (n - k) hnk
      rwa [hsub] at hk_mem

end DimensionSymmetry

/-! ### 3. Subfield Lifting (Theorem 2.3) -/

section SubfieldLifting

private lemma isZeroSumSubspace_of_submodule
    {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K]
    [Algebra (ZMod 2) Fq] [Algebra (ZMod 2) K] [Algebra Fq K] [IsScalarTower (ZMod 2) Fq K]
    (hFq : 2 < Nat.card Fq) (W : Submodule Fq K) :
    FiniteField.IsZeroSumSubspace (W.restrictScalars (ZMod 2)) := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fintype K := Fintype.ofFinite K
  have hcard_gt : 2 < Fintype.card Fq := by simpa [Nat.card_eq_fintype_card] using hFq
  obtain ⟨c, hc0, hc1⟩ : ∃ c : Fq, c ≠ 0 ∧ c ≠ 1 := by
    by_contra! h01
    have hsub : (Finset.univ : Finset Fq) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [h01 x hx0]
    have hle : Fintype.card Fq ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  rw [FiniteField.isZeroSumSubspace_iff]
  let S_W : Finset K := (Set.toFinite ((W.restrictScalars (ZMod 2) : Submodule (ZMod 2) K) :
    Set K)).toFinset
  have himg : S_W.image (fun x : K ↦ algebraMap Fq K c * x) = S_W := by
    ext y
    simp only [S_W, Finset.mem_image, Set.Finite.mem_toFinset, SetLike.mem_coe,
      Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← Algebra.smul_def]
      exact W.smul_mem c hx
    · intro hy
      refine ⟨algebraMap Fq K c⁻¹ * y, ?_, ?_⟩
      · rw [← Algebra.smul_def]
        exact W.smul_mem c⁻¹ hy
      · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have hinj : ∀ x₁ ∈ S_W, ∀ x₂ ∈ S_W, algebraMap Fq K c * x₁ = algebraMap Fq K c * x₂ → x₁ = x₂ :=
    fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ (map_ne_zero_iff (algebraMap Fq K)
      (RingHom.injective (algebraMap Fq K)) |>.mpr hc0) h
  have hsum_mul : (algebraMap Fq K c)⁻¹ * ∑ x ∈ S_W, x⁻¹ = ∑ x ∈ S_W, x⁻¹ := by
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_inv, mul_comm]
  have hsub0 : ((algebraMap Fq K c)⁻¹ - 1) * ∑ x ∈ S_W, x⁻¹ = 0 := by
    rw [sub_mul, one_mul, hsum_mul, sub_self]
  have hne1 : (algebraMap Fq K c)⁻¹ - 1 ≠ 0 := by
    intro h0
    have hinv : (algebraMap Fq K c)⁻¹ = 1 := sub_eq_zero.mp h0
    have hmap : algebraMap Fq K c = 1 := inv_inj.mp (hinv.trans inv_one.symm)
    exact hc1 ((map_eq_one_iff (algebraMap Fq K) (RingHom.injective (algebraMap Fq K))).mp hmap)
  exact (mul_eq_zero.mp hsub0).resolve_left hne1

private lemma sub_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a b : R) (k : ℕ) :
    (a - b) ^ (2 ^ k) = a ^ (2 ^ k) - b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sub_sq]
    have h2 : (2 : R) * a ^ (2 ^ k) * b ^ (2 ^ k) = 0 := by
      rw [CharTwo.two_eq_zero, zero_mul, zero_mul]
    rw [h2, sub_zero, ← CharTwo.sub_eq_add]

private lemma subspacePolynomial_comp_sub_eq_zero
    {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K]
    [Algebra (ZMod 2) K] [Algebra Fq K]
    (hFq_card : ∃ l : ℕ, Nat.card Fq = 2 ^ l)
    {W₁ W₂ U : Submodule Fq K}
    (hcomp : U.subspacePolynomial.comp W₁.subspacePolynomial =
      U.subspacePolynomial.comp W₂.subspacePolynomial) :
    W₁ = W₂ := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  have _ : Module.Finite Fq U := inferInstance
  have _ : Module.Finite Fq W₁ := inferInstance
  have _ : Module.Finite Fq W₂ := inferInstance
  have hlinU : U.subspacePolynomial.IsQLinearized (Nat.card Fq) :=
    Submodule.isQLinearized_subspacePolynomial U
  rcases hFq_card with ⟨l, hl⟩
  let D : Polynomial K := W₁.subspacePolynomial - W₂.subspacePolynomial
  have hcomp_D : U.subspacePolynomial.comp D = 0 := by
    rw [comp_eq_sum_left, comp_eq_sum_left, Polynomial.sum_def, Polynomial.sum_def] at hcomp
    rw [comp_eq_sum_left, Polynomial.sum_def]
    have hterm : ∀ m ∈ U.subspacePolynomial.support,
        C (U.subspacePolynomial.coeff m) * D ^ m =
          C (U.subspacePolynomial.coeff m) * W₁.subspacePolynomial ^ m -
            C (U.subspacePolynomial.coeff m) * W₂.subspacePolynomial ^ m := fun m hm ↦ by
      have hm_nz : U.subspacePolynomial.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
      obtain ⟨r, hr⟩ := hlinU m hm_nz
      rw [hr, hl, ← pow_mul, sub_pow_two_pow, mul_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hcomp, sub_self]
  let _ : Fintype U := Fintype.ofFinite U
  have hprod_D : ∏ u : U, (D - C (u : K)) = 0 := by
    have hprodU := Submodule.subspacePolynomial_eq_prod U
    have hcomp_prod := congrArg (fun P ↦ P.comp D) hprodU
    rw [prod_comp] at hcomp_prod
    have hterm : ∀ u : U, (X - C (u : K)).comp D = D - C (u : K) := fun u ↦ by
      rw [sub_comp, X_comp, C_comp]
    simp_rw [hterm] at hcomp_prod
    exact hcomp_prod.symm.trans hcomp_D
  obtain ⟨u, _, hu⟩ := Finset.prod_eq_zero_iff.mp hprod_D
  have hD_eq : D = C (u : K) := sub_eq_zero.mp hu
  have hu0 : (u : K) = 0 := by
    have hev0 := congrArg (fun P : Polynomial K ↦ P.eval 0) hD_eq
    have hW1_0 : W₁.subspacePolynomial.eval 0 = 0 :=
      (Submodule.eval_subspacePolynomial_eq_zero_iff W₁).mpr W₁.zero_mem
    have hW2_0 : W₂.subspacePolynomial.eval 0 = 0 :=
      (Submodule.eval_subspacePolynomial_eq_zero_iff W₂).mpr W₂.zero_mem
    simpa [D, hW1_0, hW2_0] using hev0.symm
  have hPW_eq : W₁.subspacePolynomial = W₂.subspacePolynomial := by
    rw [hu0, map_zero] at hD_eq
    exact sub_eq_zero.mp hD_eq
  ext x
  rw [← Submodule.eval_subspacePolynomial_eq_zero_iff W₁,
    ← Submodule.eval_subspacePolynomial_eq_zero_iff W₂, hPW_eq]

private lemma subspacePolynomial_comp_eq_of_range_eq
    {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K] [Algebra Fq K]
    {m t : ℕ} (hm : Module.finrank Fq K = m)
    {W₁ W₂ U : Submodule Fq K}
    (hW₁ : Module.finrank Fq W₁ = t) (hW₂ : Module.finrank Fq W₂ = t)
    (hU : Module.finrank Fq U = m - t)
    (himg₁ : ∀ x : K, W₁.subspacePolynomial.eval x ∈ U)
    (himg₂ : ∀ x : K, W₂.subspacePolynomial.eval x ∈ U) :
    U.subspacePolynomial.comp W₁.subspacePolynomial =
      U.subspacePolynomial.comp W₂.subspacePolynomial := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Module.Finite Fq U := inferInstance
  have _ : Module.Finite Fq W₁ := inferInstance
  have _ : Module.Finite Fq W₂ := inferInstance
  have htm : t ≤ m := by
    calc
      t = Module.finrank Fq W₁ := hW₁.symm
      _ ≤ Module.finrank Fq K := Submodule.finrank_le W₁
      _ = m := hm
  let P₁ : Polynomial K := U.subspacePolynomial.comp W₁.subspacePolynomial
  let P₂ : Polynomial K := U.subspacePolynomial.comp W₂.subspacePolynomial
  have hmonU : U.subspacePolynomial.Monic := Submodule.monic_subspacePolynomial U
  have hmonW₁ : W₁.subspacePolynomial.Monic := Submodule.monic_subspacePolynomial W₁
  have hmonW₂ : W₂.subspacePolynomial.Monic := Submodule.monic_subspacePolynomial W₂
  have hdegU : U.subspacePolynomial.natDegree = Fintype.card Fq ^ (m - t) := by
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hU]
  have hdegW₁ : W₁.subspacePolynomial.natDegree = Fintype.card Fq ^ t := by
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hW₁]
  have hdegW₂ : W₂.subspacePolynomial.natDegree = Fintype.card Fq ^ t := by
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hW₂]
  have hmon₁ : P₁.Monic := by
    change (U.subspacePolynomial.comp W₁.subspacePolynomial).Monic
    exact hmonU.comp hmonW₁ (by rw [hdegW₁]; exact (pow_pos Fintype.card_pos t).ne')
  have hmon₂ : P₂.Monic := by
    change (U.subspacePolynomial.comp W₂.subspacePolynomial).Monic
    exact hmonU.comp hmonW₂ (by rw [hdegW₂]; exact (pow_pos Fintype.card_pos t).ne')
  have hdeg₁ : P₁.natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_comp, hdegU, hdegW₁, ← pow_add, Nat.sub_add_cancel htm,
      Module.card_eq_pow_finrank (K := Fq) (V := K), hm]
  have hdeg₂ : P₂.natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_comp, hdegU, hdegW₂, ← pow_add, Nat.sub_add_cancel htm,
      Module.card_eq_pow_finrank (K := Fq) (V := K), hm]
  refine eq_of_degree_sub_lt_of_eval_finset_eq Finset.univ ?_ fun x _ ↦ ?_
  · rw [Finset.card_univ]
    by_cases hsub0 : P₁ - P₂ = 0
    · rw [hsub0, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hsub0, Nat.cast_lt]
      have hle_max : (P₁ - P₂).natDegree ≤ max P₁.natDegree P₂.natDegree := natDegree_sub_le P₁ P₂
      have hle_card : (P₁ - P₂).natDegree ≤ Fintype.card K := by
        rw [hdeg₁, hdeg₂, max_self] at hle_max
        exact hle_max
      refine lt_of_le_of_ne hle_card fun heq ↦ ?_
      have hlead : (P₁ - P₂).coeff (Fintype.card K) = 0 := by
        rw [coeff_sub, ← hdeg₁, coeff_natDegree, hmon₁.leadingCoeff,
          hdeg₁, ← hdeg₂, coeff_natDegree, hmon₂.leadingCoeff, sub_self]
      have hlead_ne : (P₁ - P₂).coeff (Fintype.card K) ≠ 0 := by
        rw [← heq]
        exact leadingCoeff_ne_zero.mpr hsub0
      exact hlead_ne hlead
  · change (U.subspacePolynomial.comp W₁.subspacePolynomial).eval x =
      (U.subspacePolynomial.comp W₂.subspacePolynomial).eval x
    rw [eval_comp, eval_comp,
      (Submodule.eval_subspacePolynomial_eq_zero_iff U).mpr (himg₁ x),
      (Submodule.eval_subspacePolynomial_eq_zero_iff U).mpr (himg₂ x)]

private noncomputable def orthoSubmodule {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    {m : ℕ} (b : Module.Basis (Fin m) Fq K) (W : Submodule Fq K) : Submodule Fq K where
  carrier := {y : K | ∀ w ∈ W, ∑ i : Fin m, b.repr w i * b.repr y i = 0}
  add_mem' {y₁ y₂} hy₁ hy₂ w hw := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hy₁ w hw, hy₂ w hw, add_zero]
  zero_mem' w _ := by simp
  smul_mem' c y hy w hw := by
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm, ← Finset.mul_sum]
    rw [hy w hw, mul_zero]

private lemma mem_orthoSubmodule_iff {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] {m : ℕ}
    (b : Module.Basis (Fin m) Fq K) (W : Submodule Fq K) (y : K) :
    y ∈ orthoSubmodule b W ↔ ∀ w ∈ W, ∑ i : Fin m, b.repr w i * b.repr y i = 0 :=
  Iff.rfl

private lemma finrank_orthoSubmodule {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] {m : ℕ}
    (b : Module.Basis (Fin m) Fq K) (W : Submodule Fq K) :
    Module.finrank Fq (orthoSubmodule b W) = m - Module.finrank Fq W := by
  classical
  have _ : Module.Finite Fq K := Module.Finite.of_basis b
  have _ : Module.Finite Fq W := inferInstance
  set t := Module.finrank Fq W
  let wB : Module.Basis (Fin t) Fq W := Module.finBasisOfFinrankEq Fq W rfl
  let M : Matrix (Fin t) (Fin m) Fq := Matrix.of fun j i ↦ b.repr (wB j : K) i
  let φ : K →ₗ[Fq] (Fin t → Fq) := M.mulVecLin.comp b.equivFun.toLinearMap
  have hφ_apply : ∀ (y : K) (j : Fin t), φ y j = ∑ i : Fin m, b.repr (wB j : K) i * b.repr y i :=
    fun y j ↦ by simp [φ, Matrix.mulVec, dotProduct, M]
  have hker : LinearMap.ker φ = orthoSubmodule b W := by
    ext y
    rw [LinearMap.mem_ker, mem_orthoSubmodule_iff, funext_iff]
    simp_rw [Pi.zero_apply, hφ_apply]
    constructor
    · intro h w hw
      have hw_eq : w = ∑ j : Fin t, wB.repr ⟨w, hw⟩ j • (wB j : K) := by
        have hrepr := congrArg Subtype.val (wB.sum_repr ⟨w, hw⟩)
        exact hrepr.symm.trans (Submodule.coe_sum W (fun j ↦ wB.repr ⟨w, hw⟩ j • wB j) Finset.univ)
      have hsum_finsupp : ∀ (i : Fin m) (s : Finset (Fin t)) (g : Fin t → Fin m →₀ Fq),
          (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := fun i s g ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha _ => simp [ha]
      have hterm_zero : ∀ j : Fin t,
          ∑ i : Fin m, b.repr (wB j : K) i * b.repr y i = 0 := h
      rw [hw_eq, map_sum]
      simp_rw [map_smul, hsum_finsupp _ Finset.univ _, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, hterm_zero j, mul_zero]
    · intro h j
      exact h (wB j : K) (wB j).2
  have hli_rows : LinearIndependent Fq (fun j : Fin t ↦ fun i : Fin m ↦ M j i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum0 : ∑ j' : Fin t, c j' • (wB j' : K) = 0 := by
      apply b.repr.injective
      ext i
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.of_apply,
        Pi.zero_apply] at hci
      simpa [map_sum, map_smul, smul_eq_mul] using hci
    have hsub0 : (∑ j' : Fin t, c j' • wB j' : W) = 0 :=
      Subtype.ext ((Submodule.coe_sum W (fun j' ↦ c j' • wB j') Finset.univ).trans hsum0)
    exact Fintype.linearIndependent_iff.mp wB.linearIndependent c hsub0 j
  have hrank_M : M.rank = t := by
    have hcols : M.transpose.col = fun j : Fin t ↦ fun i : Fin m ↦ M j i := rfl
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, hcols,
      finrank_span_eq_card hli_rows, Fintype.card_fin]
  have hrange_φ : LinearMap.range φ = Submodule.span Fq (Set.range M.col) := by
    refine le_antisymm ?_ ?_
    · rintro v ⟨y, rfl⟩
      have hv_eq : φ y = ∑ i : Fin m, b.repr y i • M.col i := by
        ext j
        rw [hφ_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, mul_comm]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨b i, ?_⟩
      ext j
      rw [hφ_apply]
      simp [M, Finsupp.single_apply]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_φ, ← Matrix.rank_eq_finrank_span_cols M, hrank_M, hker,
    Module.finrank_eq_card_basis b, Fintype.card_fin] at hrank_null
  have hW_eq : Module.finrank Fq (orthoSubmodule b W) =
      Module.finrank Fq (orthoSubmodule b W) := rfl
  omega

private lemma orthoSubmodule_orthoSubmodule {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    {m : ℕ} (b : Module.Basis (Fin m) Fq K) (W : Submodule Fq K) :
    orthoSubmodule b (orthoSubmodule b W) = W := by
  have _ : Module.Finite Fq K := Module.Finite.of_basis b
  have hle : W ≤ orthoSubmodule b (orthoSubmodule b W) := fun w hw y hy ↦ by
    have hy' := (mem_orthoSubmodule_iff b W y).mp hy w hw
    simpa [mul_comm] using hy'
  have hdim_le : Module.finrank Fq W ≤ m :=
    (Submodule.finrank_le W).trans_eq (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
  have hdim_eq : Module.finrank Fq (orthoSubmodule b (orthoSubmodule b W)) =
      Module.finrank Fq W := by
    rw [finrank_orthoSubmodule, finrank_orthoSubmodule]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq.symm).symm

private lemma card_finrank_submodules_eq {Fq K : Type*} [Field Fq] [Field K] [Finite K]
    [Algebra Fq K] {m : ℕ} (hm : Module.finrank Fq K = m) {t : ℕ} (ht : t ≤ m) :
    Nat.card {W : Submodule Fq K // Module.finrank Fq W = t} =
      Nat.card {U : Submodule Fq K // Module.finrank Fq U = m - t} := by
  classical
  let b : Module.Basis (Fin m) Fq K := Module.finBasisOfFinrankEq Fq K hm
  refine Nat.card_congr
    { toFun := fun W ↦ ⟨orthoSubmodule b W.1, by rw [finrank_orthoSubmodule b W.1, W.2]⟩
      invFun := fun U ↦ ⟨orthoSubmodule b U.1, by
        rw [finrank_orthoSubmodule b U.1, U.2]
        omega⟩
      left_inv := fun W ↦ Subtype.ext (orthoSubmodule_orthoSubmodule b W.1)
      right_inv := fun U ↦ Subtype.ext (orthoSubmodule_orthoSubmodule b U.1) }

private lemma exists_submodule_le_finrank_eq {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [Module.Finite Fq K] (U : Submodule Fq K) {d : ℕ}
    (hd_lo : Module.finrank Fq U ≤ d) (hd_hi : d ≤ Module.finrank Fq K) :
    ∃ V : Submodule Fq K, U ≤ V ∧ Module.finrank Fq V = d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd_lo
  subst hk
  induction k generalizing U with
  | zero => exact ⟨U, le_rfl, by simp⟩
  | succ k ih =>
    have hlt : Module.finrank Fq U < Module.finrank Fq K := by omega
    obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl U
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hC_pos : 0 < Module.finrank Fq C := by omega
    have hC_ne : C ≠ ⊥ := fun h ↦ by
      subst h
      rw [finrank_bot] at hC_pos
      exact Nat.lt_irrefl 0 hC_pos
    obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    have hvU : v ∉ U := fun hv ↦ hv0 ((Submodule.mem_bot Fq).mp (hcompl.disjoint.le_bot ⟨hv, hvC⟩))
    let U' : Submodule Fq K := U ⊔ Fq ∙ v
    have hU_le : U ≤ U' := le_sup_left
    have hdisj : Disjoint U (Fq ∙ v) := by
      rw [disjoint_iff_inf_le]
      rintro x ⟨hxU, hxV⟩
      have hxV' : x ∈ Fq ∙ v := hxV
      rw [Submodule.mem_span_singleton] at hxV'
      rcases hxV' with ⟨c, rfl⟩
      by_cases hc0 : c = 0
      · simp [hc0]
      · exact False.elim (hvU ((U.smul_mem_iff hc0).mp hxU))
    have hdim_U' : Module.finrank Fq U' = Module.finrank Fq U + 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Fq ∙ v)
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
      exact hmod
    have hd_hi' : Module.finrank Fq U' + k ≤ Module.finrank Fq K := by omega
    obtain ⟨V, hU'V, hV⟩ := ih U' (Nat.le_add_right _ k) hd_hi'
    exact ⟨V, hU_le.trans hU'V, by rw [hV, hdim_U']; omega⟩

private theorem exists_subspacePolynomial_range_eq
    {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K]
    [Algebra (ZMod 2) K] [Algebra Fq K]
    (hFq_card : ∃ l : ℕ, Nat.card Fq = 2 ^ l)
    {m : ℕ} (hm : Module.finrank Fq K = m)
    (V : Submodule Fq K) (t : ℕ) (ht : t ≤ m) (hV : Module.finrank Fq V = m - t) :
    ∃ W : Submodule Fq K,
      Module.finrank Fq W = t ∧
        LinearMap.range ((Submodule.isQLinearized_subspacePolynomial W).evalLinearMap :
          K →ₗ[Fq] K) = V := by
  classical
  have _ : Module.Finite Fq K := Module.Finite.of_basis (Module.finBasisOfFinrankEq Fq K hm)
  let A := {W : Submodule Fq K // Module.finrank Fq W = t}
  let B := {U : Submodule Fq K // Module.finrank Fq U = m - t}
  let _ : Fintype (Submodule Fq K) := Fintype.ofFinite (Submodule Fq K)
  let _ : Fintype A := Subtype.fintype _
  let _ : Fintype B := Subtype.fintype _
  let f : A → B := fun W ↦
    ⟨LinearMap.range ((Submodule.isQLinearized_subspacePolynomial W.1).evalLinearMap : K →ₗ[Fq] K),
      by
        have hker : LinearMap.ker
            ((Submodule.isQLinearized_subspacePolynomial W.1).evalLinearMap : K →ₗ[Fq] K) =
              W.1 := by
          ext x
          rw [LinearMap.mem_ker, IsQLinearized.evalLinearMap_apply,
            Submodule.eval_subspacePolynomial_eq_zero_iff]
        have hrank := LinearMap.finrank_range_add_finrank_ker
          ((Submodule.isQLinearized_subspacePolynomial W.1).evalLinearMap : K →ₗ[Fq] K)
        rw [hker, W.2, hm] at hrank
        omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ hf
    have hrange :
        LinearMap.range
            ((Submodule.isQLinearized_subspacePolynomial W₁).evalLinearMap : K →ₗ[Fq] K) =
          LinearMap.range
            ((Submodule.isQLinearized_subspacePolynomial W₂).evalLinearMap : K →ₗ[Fq] K) :=
      congrArg Subtype.val hf
    let U := LinearMap.range
      ((Submodule.isQLinearized_subspacePolynomial W₁).evalLinearMap : K →ₗ[Fq] K)
    have hU : Module.finrank Fq U = m - t := (f ⟨W₁, hW₁⟩).2
    have himg₁ : ∀ x : K, W₁.subspacePolynomial.eval x ∈ U := fun x ↦ ⟨x, rfl⟩
    have himg₂ : ∀ x : K, W₂.subspacePolynomial.eval x ∈ U := fun x ↦ by
      rw [← IsQLinearized.evalLinearMap_apply (Submodule.isQLinearized_subspacePolynomial W₂) x]
      have hx : (Submodule.isQLinearized_subspacePolynomial W₂).evalLinearMap x ∈
          LinearMap.range
            ((Submodule.isQLinearized_subspacePolynomial W₂).evalLinearMap : K →ₗ[Fq] K) :=
        ⟨x, rfl⟩
      rwa [← hrange] at hx
    exact Subtype.ext (subspacePolynomial_comp_sub_eq_zero hFq_card
      (subspacePolynomial_comp_eq_of_range_eq hm hW₁ hW₂ hU himg₁ himg₂))
  have hcard : Fintype.card A = Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact card_finrank_submodules_eq hm ht
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  obtain ⟨⟨W, hW⟩, hWf⟩ := hsurj ⟨V, hV⟩
  exact ⟨W, hW, congrArg Subtype.val hWf⟩

private theorem theorem_2_3_of_algebra
    {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K]
    [Algebra (ZMod 2) Fq] [Algebra (ZMod 2) K] [Algebra Fq K] [IsScalarTower (ZMod 2) Fq K]
    {n l r t : ℕ} (hl : 2 ≤ l) (hln : l ∣ n)
    (hFq_dim : Module.finrank (ZMod 2) Fq = l)
    (hK_dim : Module.finrank (ZMod 2) K = n)
    (F : Submodule (ZMod 2) K)
    (hF : Module.finrank (ZMod 2) F = r)
    (hFzero : FiniteField.IsZeroSumSubspace F)
    (ht : t ≤ n / l - Module.finrank Fq (Submodule.span Fq (F : Set K))) :
    ∃ F_t : Submodule (ZMod 2) K,
      Module.finrank (ZMod 2) F_t = t * l + r ∧
        FiniteField.IsZeroSumSubspace F_t ∧
        Module.finrank Fq (Submodule.span Fq (F_t : Set K)) =
          t + Module.finrank Fq (Submodule.span Fq (F : Set K)) := by
  classical
  have _ : Module.Finite (ZMod 2) K := inferInstance
  have _ : Module.Finite Fq K := inferInstance
  have hl_pos : 0 < l := by omega
  set m := n / l
  have hnl : l * m = n := Nat.mul_div_cancel' hln
  have hm : Module.finrank Fq K = m := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) Fq K
    rw [hFq_dim, hK_dim] at hmul
    exact Nat.eq_of_mul_eq_mul_left hl_pos (hmul.trans hnl.symm)
  let VF : Submodule Fq K := Submodule.span Fq (F : Set K)
  set s := Module.finrank Fq VF
  have hsm : s ≤ m := (Submodule.finrank_le VF).trans_eq hm
  have htm : t ≤ m := by omega
  obtain ⟨V, hVF_le, hV_dim⟩ := exists_submodule_le_finrank_eq VF (d := m - t)
    (by omega) (by rw [hm]; exact Nat.sub_le m t)
  have hFq_card : ∃ l' : ℕ, Nat.card Fq = 2 ^ l' :=
    ⟨l, by rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Fq), Nat.card_zmod, hFq_dim]⟩
  obtain ⟨W, hW_dim, hW_range⟩ := exists_subspacePolynomial_range_eq hFq_card hm V t htm hV_dim
  let LFq : K →ₗ[Fq] K := (Submodule.isQLinearized_subspacePolynomial W).evalLinearMap
  let L2 : K →ₗ[ZMod 2] K := LFq.restrictScalars (ZMod 2)
  let F_t : Submodule (ZMod 2) K := F.comap L2
  have hker2 : LinearMap.ker L2 = W.restrictScalars (ZMod 2) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    exact Submodule.eval_subspacePolynomial_eq_zero_iff W
  have hker_le : LinearMap.ker L2 ≤ F_t := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact F.zero_mem
  have hF_le_range : F ≤ LinearMap.range L2 := fun x hx ↦ by
    have hxV : x ∈ V := hVF_le (Submodule.subset_span hx)
    rw [← hW_range, LinearMap.mem_range] at hxV
    exact hxV
  have hdim_Ft : Module.finrank (ZMod 2) F_t = t * l + r := by
    have hmap_Ft : F_t.map L2 = F := Submodule.map_comap_eq_of_le hF_le_range
    have hrank := LinearMap.finrank_range_add_finrank_ker (L2.domRestrict F_t)
    have hrange_eq : LinearMap.range (L2.domRestrict F_t) = F_t.map L2 := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
        Subtype.exists, exists_prop]
    have hker_eq : LinearMap.ker (L2.domRestrict F_t) =
        (LinearMap.ker L2).comap F_t.subtype := by
      ext ⟨x, hx⟩
      rfl
    have hdim_range : Module.finrank (ZMod 2) (LinearMap.range (L2.domRestrict F_t)) = r := by
      rw [hrange_eq, hmap_Ft, hF]
    have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker (L2.domRestrict F_t)) = t * l := by
      rw [hker_eq]
      let eKer : ((LinearMap.ker L2).comap F_t.subtype) ≃ₗ[ZMod 2] LinearMap.ker L2 :=
        LinearEquiv.ofBijective
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          ⟨by rintro ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩ h; obtain rfl : x = y := congrArg Subtype.val h; rfl,
            fun y ↦ ⟨⟨⟨y.1, hker_le y.2⟩, y.2⟩, rfl⟩⟩
      rw [LinearEquiv.finrank_eq eKer, hker2]
      have hmul := Module.finrank_mul_finrank (ZMod 2) Fq W
      rw [hFq_dim, hW_dim, mul_comm] at hmul
      exact hmul.symm
    omega
  have hdim_span_Ft : Module.finrank Fq (Submodule.span Fq (F_t : Set K)) = t + s := by
    let VFt : Submodule Fq K := Submodule.span Fq (F_t : Set K)
    have hW_le_VFt : W ≤ VFt := fun w hw ↦
      Submodule.subset_span (hker_le (hker2.symm ▸ (Submodule.restrictScalars_mem Fq W w).mpr hw))
    have hker_VFt : LinearMap.ker (LFq.domRestrict VFt) = W.comap VFt.subtype := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.domRestrict_apply]
      exact Submodule.eval_subspacePolynomial_eq_zero_iff W
    have hrange_VFt : LinearMap.range (LFq.domRestrict VFt) = VF := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Submodule.span_induction
          (p := fun z _ ↦ LFq z ∈ VF)
          (fun z hz ↦ Submodule.subset_span hz)
          (by rw [map_zero]; exact VF.zero_mem)
          (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact VF.add_mem h₁ h₂)
          (fun c z _ hz ↦ by rw [map_smul]; exact VF.smul_mem c hz)
          hx
      · intro hy
        have hin : ∀ z ∈ Submodule.span Fq (F : Set K),
            ∃ x : K, ∃ (_ : x ∈ VFt), LFq x = z := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨x, hx⟩ := hF_le_range hz
            have hxFt : x ∈ F_t := by
              rw [Submodule.mem_comap, hx]
              exact hz
            exact ⟨x, Submodule.subset_span hxFt, hx⟩
          | zero => exact ⟨0, VFt.zero_mem, map_zero LFq⟩
          | add z₁ z₂ _ _ h₁ h₂ =>
            rcases h₁ with ⟨x₁, hx₁, h₁⟩
            rcases h₂ with ⟨x₂, hx₂, h₂⟩
            exact ⟨x₁ + x₂, VFt.add_mem hx₁ hx₂, by rw [map_add, h₁, h₂]⟩
          | smul c z _ h =>
            rcases h with ⟨x, hx, h⟩
            exact ⟨c • x, VFt.smul_mem c hx, by rw [map_smul, h]⟩
        exact hin y hy
    have hrank := LinearMap.finrank_range_add_finrank_ker (LFq.domRestrict VFt)
    rw [hrange_VFt, hker_VFt] at hrank
    have hdim_ker : Module.finrank Fq (W.comap VFt.subtype) = t := by
      let eW : (W.comap VFt.subtype) ≃ₗ[Fq] W :=
        LinearEquiv.ofBijective
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          ⟨by rintro ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩ h; obtain rfl : x = y := congrArg Subtype.val h; rfl,
            fun w ↦ ⟨⟨⟨w.1, hW_le_VFt w.2⟩, w.2⟩, rfl⟩⟩
      exact (LinearEquiv.finrank_eq eW).trans hW_dim
    have hs_eq : Module.finrank Fq VF = s := rfl
    have hVFt_eq : Module.finrank Fq (Submodule.span Fq (F_t : Set K)) = Module.finrank Fq VFt :=
      rfl
    omega
  refine ⟨F_t, hdim_Ft, ?_, hdim_span_Ft⟩
  rw [FiniteField.isZeroSumSubspace_iff]
  let S_Ft : Finset K := (Set.toFinite (F_t : Set K)).toFinset
  let S_F : Finset K := (Set.toFinite (F : Set K)).toFinset
  let W2 : Submodule (ZMod 2) K := W.restrictScalars (ZMod 2)
  let S_W : Finset K := (Set.toFinite (W2 : Set K)).toFinset
  let b₀ : K := ∏ v ∈ (Set.toFinite {v : K | v ∈ W2 ∧ v ≠ 0}).toFinset, v
  have hmem_W2 : ∀ y : K, y ∈ W2 ↔ L2 y = 0 := fun y ↦ by
    rw [← LinearMap.mem_ker, hker2, Submodule.restrictScalars_mem]
  have hmaps : ∀ y ∈ S_Ft, L2 y ∈ S_F := fun y hy ↦ by
    have hyFt : y ∈ F_t := (Set.Finite.mem_toFinset _).mp hy
    have hyF : L2 y ∈ F := hyFt
    exact (Set.Finite.mem_toFinset _).mpr hyF
  have hW_zero : ∑ w ∈ S_W, w⁻¹ = 0 := by
    have hFq_gt : 2 < Nat.card Fq := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Fq), Nat.card_zmod, hFq_dim]
      calc
        2 < 2 ^ 2 := by decide
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
    exact (FiniteField.isZeroSumSubspace_iff W2).mp (isZeroSumSubspace_of_submodule hFq_gt W)
  have hfib_zero : ∑ y ∈ S_Ft with L2 y = 0, y⁻¹ = 0 := by
    have hfilt : (S_Ft.filter fun y ↦ L2 y = 0) = S_W := by
      ext y
      simp only [S_Ft, S_W, Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
      rw [← hmem_W2 y]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hker_le ((hmem_W2 y).mp h), h⟩⟩
    rw [hfilt, hW_zero]
  have hfib_nz : ∀ u ∈ S_F, u ≠ 0 → ∑ y ∈ S_Ft with L2 y = u, y⁻¹ = b₀ * u⁻¹ := by
    intro u hu hu0
    obtain ⟨a, haL⟩ := hF_le_range ((Set.Finite.mem_toFinset _).mp hu)
    have ha_not : a ∉ W2 := fun haW ↦ hu0 (haL.symm.trans ((hmem_W2 a).mp haW))
    have hbij : (S_Ft.filter fun y ↦ L2 y = u) = S_W.image (fun w : K ↦ a + w) := by
      ext y
      simp only [S_Ft, S_W, Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset,
        SetLike.mem_coe]
      constructor
      · rintro ⟨_, hyL⟩
        have hyma : y - a ∈ W2 := (hmem_W2 (y - a)).mpr (by rw [map_sub, hyL, haL, sub_self])
        exact ⟨y - a, hyma, add_sub_cancel a y⟩
      · rintro ⟨w, hwW, rfl⟩
        have hw0 : L2 w = 0 := (hmem_W2 w).mp hwW
        have haFt : a ∈ F_t := by
          rw [Submodule.mem_comap, haL]
          exact (Set.Finite.mem_toFinset _).mp hu
        exact ⟨F_t.add_mem haFt (hker_le hw0), by rw [map_add, haL, hw0, add_zero]⟩
    rw [hbij, Finset.sum_image (fun w₁ _ w₂ _ h ↦ add_left_cancel h)]
    have hcoset := FiniteField.sum_inv_add_eq_div_eval_subspacePolynomial W2 ha_not
    have hPa : W2.subspacePolynomial.eval a = u := by
      have hsub_eq : W2.subspacePolynomial = W.subspacePolynomial := by
        let _ : Fintype K := Fintype.ofFinite K
        let _ : Fintype W2 := Fintype.ofFinite W2
        let _ : Fintype W := Fintype.ofFinite W
        rw [Submodule.subspacePolynomial_eq_prod, Submodule.subspacePolynomial_eq_prod]
        exact Fintype.prod_equiv (ι := W2) (κ := W)
          { toFun := fun x ↦ ⟨x.1, (Submodule.restrictScalars_mem Fq W x.1).mp x.2⟩
            invFun := fun x ↦ ⟨x.1, (Submodule.restrictScalars_mem Fq W x.1).mpr x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } (fun x ↦ X - C (x : K)) (fun x ↦ X - C (x : K))
          fun _ ↦ rfl
      rw [hsub_eq]
      exact haL
    rw [hcoset, hPa, div_eq_mul_inv]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h0_mem : (0 : K) ∈ S_F := (Set.Finite.mem_toFinset _).mpr F.zero_mem
  have hF_zero_sum : ∑ u ∈ S_F, u⁻¹ = 0 := (FiniteField.isZeroSumSubspace_iff F).mp hFzero
  have hF_split : ∑ u ∈ S_F, u⁻¹ = ∑ u ∈ S_F.erase 0, u⁻¹ := by
    conv_lhs =>
      rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 S_F),
        inv_zero, zero_add]
  conv_lhs =>
    rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 S_F)]
  rw [hfib_zero, zero_add]
  have hsum_eq : ∑ u ∈ S_F.erase 0, ∑ y ∈ S_Ft with L2 y = u, y⁻¹ =
      b₀ * ∑ u ∈ S_F.erase 0, u⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦
      hfib_nz u (Finset.erase_subset 0 S_F hu) (Finset.ne_of_mem_erase hu)
  rw [hsum_eq, ← hF_split, hF_zero_sum, mul_zero]

/-- Canonical $\mathbb{F}_2$-algebra embedding
$\mathbb{F}_{2^l} \to_{\mathbb{F}_2} \mathbb{F}_{2^n}$ whenever $l \mid n$ and $n \ge 1$. -/
noncomputable def galoisFieldAlgHomOfDvd {l n : ℕ} (hn : 1 ≤ n) (hln : l ∣ n) :
    GaloisField 2 l →ₐ[ZMod 2] GaloisField 2 n :=
  let El := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l
  let _ : Fintype (GaloisField 2 l) := Fintype.ofFinite (GaloisField 2 l)
  let _ : Fintype El := Fintype.ofFinite El
  have hn0 : n ≠ 0 := by omega
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hln
  have hcard : Fintype.card (GaloisField 2 l) = Fintype.card El := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 l),
      GaloisField.finrank 2 hl0,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 n)
        (by rw [GaloisField.finrank 2 hn0]; exact hln),
      Nat.card_zmod]
  let e : GaloisField 2 l ≃+* El := FiniteField.ringEquivOfCardEq hcard
  { toFun := fun x ↦ El.val (e x)
    map_one' := by rw [map_one, map_one]
    map_mul' := fun x y ↦ by rw [map_mul, map_mul]
    map_zero' := by rw [map_zero, map_zero]
    map_add' := fun x y ↦ by rw [map_add, map_add]
    commutes' := fun c ↦ by
      fin_cases c
      · change El.val (e ((algebraMap (ZMod 2) (GaloisField 2 l)) 0)) =
          (algebraMap (ZMod 2) (GaloisField 2 n)) 0
        rw [map_zero, map_zero, map_zero, map_zero]
      · change El.val (e ((algebraMap (ZMod 2) (GaloisField 2 l)) 1)) =
          (algebraMap (ZMod 2) (GaloisField 2 n)) 1
        rw [map_one, map_one, map_one, map_one] }

/-- **Theorem 2.3 (Frobenius-power subfield formulation)**: for $n \ge 1$, $l \ge 2$ with
$l \mid n$, letting $E_l = \mathbb{F}_{2^l} \le \mathbb{F}_{2^n}$ be the $l$-th Frobenius-power
intermediate field, if $F \le_{\mathbb{F}_2} \mathbb{F}_{2^n}$ is an $r$-dimensional zero-sum
subspace with $s = \dim_{E_l}(E_l F)$, then for each $0 \le t \le n / l - s$, $\mathbb{F}_{2^n}$
contains a $(t l + r)$-dimensional zero-sum subspace $F_t$ with $\dim_{E_l}(E_l F_t) = t + s$. -/
theorem theorem_2_3_frobeniusPow {n l r t : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) (hln : l ∣ n)
    (F : Submodule (ZMod 2) (GaloisField 2 n))
    (hF : Module.finrank (ZMod 2) F = r)
    (hFzero : FiniteField.IsZeroSumSubspace F)
    (ht : t ≤ n / l - Module.finrank
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
      (Submodule.span (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
        (F : Set (GaloisField 2 n)))) :
    ∃ F_t : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) F_t = t * l + r ∧
        FiniteField.IsZeroSumSubspace F_t ∧
        Module.finrank (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
          (Submodule.span (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
            (F_t : Set (GaloisField 2 n))) =
          t + Module.finrank (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
            (Submodule.span (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
              (F : Set (GaloisField 2 n))) := by
  have hn0 : n ≠ 0 := by omega
  have hK_dim : Module.finrank (ZMod 2) (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  have hFq_dim : Module.finrank (ZMod 2)
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l) = l :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 n)
      (by rw [hK_dim]; exact hln)
  exact theorem_2_3_of_algebra hl hln hFq_dim hK_dim F hF hFzero ht

/-- **Theorem 2.3** (Ebeling–Hou–Rydell–Zhao, Theorem 3.3): assume $l \ge 2$, $l \mid n$
($n \ge 1$), and that $\mathbb{F}_{2^n}$ contains an $r$-dimensional zero-sum subspace $F$, with
$s = \dim_{\mathbb{F}_{2^l}} \mathbb{F}_{2^l} F$. Then for each $0 \le t \le n / l - s$,
$\mathbb{F}_{2^n}$ contains a $(t l + r)$-dimensional zero-sum subspace $F_t$ with
$\dim_{\mathbb{F}_{2^l}} \mathbb{F}_{2^l} F_t = t + s$. -/
theorem theorem_2_3 {n l r t : ℕ}
    [Algebra (GaloisField 2 l) (GaloisField 2 n)]
    [IsScalarTower (ZMod 2) (GaloisField 2 l) (GaloisField 2 n)]
    (hn : 1 ≤ n) (hl : 2 ≤ l) (hln : l ∣ n)
    (F : Submodule (ZMod 2) (GaloisField 2 n))
    (hF : Module.finrank (ZMod 2) F = r)
    (hFzero : FiniteField.IsZeroSumSubspace F)
    (ht : t ≤ n / l - Module.finrank (GaloisField 2 l)
      (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n)))) :
    ∃ F_t : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) F_t = t * l + r ∧
        FiniteField.IsZeroSumSubspace F_t ∧
        Module.finrank (GaloisField 2 l)
          (Submodule.span (GaloisField 2 l) (F_t : Set (GaloisField 2 n))) =
          t + Module.finrank (GaloisField 2 l)
            (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n))) := by
  have hn0 : n ≠ 0 := by omega
  have hl0 : l ≠ 0 := by omega
  exact theorem_2_3_of_algebra hl hln (GaloisField.finrank 2 hl0) (GaloisField.finrank 2 hn0)
    F hF hFzero ht

/-- Membership in $\mathcal{K}_n$ deduced from Theorem 2.3 whenever $1 \le t l + r \le n - 1$. -/
theorem theorem_2_3_mem_zeroSumDimSet {n l r t : ℕ}
    [Algebra (GaloisField 2 l) (GaloisField 2 n)]
    [IsScalarTower (ZMod 2) (GaloisField 2 l) (GaloisField 2 n)]
    (hn : 1 ≤ n) (hl : 2 ≤ l) (hln : l ∣ n)
    (F : Submodule (ZMod 2) (GaloisField 2 n))
    (hF : Module.finrank (ZMod 2) F = r)
    (hFzero : FiniteField.IsZeroSumSubspace F)
    (ht : t ≤ n / l - Module.finrank (GaloisField 2 l)
      (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n))))
    (hlo : 1 ≤ t * l + r) (hhi : t * l + r ≤ n - 1) :
    t * l + r ∈ zeroSumDimSet n := by
  obtain ⟨F_t, hFt_dim, hFt_zero, _⟩ := theorem_2_3 hn hl hln F hF hFzero ht
  exact (mem_zeroSumDimSet_iff_exists_isZeroSumSubspace n (t * l + r)).mpr
    ⟨hlo, hhi, F_t, hFt_dim, hFt_zero⟩

/-- Unclipped $\mathcal{K}_n$ inclusion for Theorem 2.3 when $F$ is not an
$\mathbb{F}_{2^l}$-subspace ($r < s l$): in this case $1 \le t l + r \le n - 1$ holds for all
$0 \le t \le n / l - s$. -/
theorem theorem_2_3_mem_zeroSumDimSet_of_lt {n l r : ℕ}
    [Algebra (GaloisField 2 l) (GaloisField 2 n)]
    [IsScalarTower (ZMod 2) (GaloisField 2 l) (GaloisField 2 n)]
    (hn : 1 ≤ n) (hl : 2 ≤ l) (hln : l ∣ n)
    (F : Submodule (ZMod 2) (GaloisField 2 n))
    (hF : Module.finrank (ZMod 2) F = r)
    (hFzero : FiniteField.IsZeroSumSubspace F)
    (hr_lt : r < Module.finrank (GaloisField 2 l)
      (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n))) * l) :
    ∀ t ≤ n / l - Module.finrank (GaloisField 2 l)
      (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n))),
      t * l + r ∈ zeroSumDimSet n := by
  intro t ht
  set s := Module.finrank (GaloisField 2 l)
    (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n)))
  change r < s * l at hr_lt
  have hr1 : 1 ≤ r := by
    by_contra! hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq] at hF
    have hFbot : F = ⊥ := Submodule.finrank_eq_zero.mp hF
    have hsp_bot :
        Submodule.span (GaloisField 2 l)
          ((⊥ : Submodule (ZMod 2) (GaloisField 2 n)) : Set (GaloisField 2 n)) = ⊥ := by
      ext x
      simp
    have hs0 : s = 0 := by
      change Module.finrank (GaloisField 2 l)
        (Submodule.span (GaloisField 2 l) (F : Set (GaloisField 2 n))) = 0
      rw [hFbot, hsp_bot, finrank_bot]
    rw [hs0, zero_mul] at hr_lt
    omega
  have hsm : s ≤ n / l := by
    have hn0 : n ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    have hmul := Module.finrank_mul_finrank (ZMod 2) (GaloisField 2 l) (GaloisField 2 n)
    rw [GaloisField.finrank 2 hl0, GaloisField.finrank 2 hn0] at hmul
    have hm : Module.finrank (GaloisField 2 l) (GaloisField 2 n) = n / l :=
      Nat.eq_of_mul_eq_mul_left (by omega)
        (hmul.trans (Nat.mul_comm (n / l) l ▸ (Nat.div_mul_cancel hln).symm))
    exact (Submodule.finrank_le _).trans_eq hm
  have hhi_lt : t * l + r < n := by
    have hle1 : t * l ≤ (n / l - s) * l := Nat.mul_le_mul_right l ht
    have hle2 : (n / l - s) * l + s * l = n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hsm, Nat.div_mul_cancel hln]
    calc
      t * l + r ≤ (n / l - s) * l + r := Nat.add_le_add_right hle1 r
      _ < (n / l - s) * l + s * l := Nat.add_lt_add_left hr_lt _
      _ = n := hle2
  exact theorem_2_3_mem_zeroSumDimSet hn hl hln F hF hFzero ht (by omega)
    (Nat.le_sub_one_of_lt hhi_lt)

/-- Upper-endpoint counterexample to the unguarded inclusion
`{t * l + r | 0 ≤ t ≤ n / l - s} ⊆ zeroSumDimSet n` of Theorem 2.3: for `n = 6`, `l = 2`,
and `F` the $2$-dimensional subfield $\mathbb{F}_4 \le \mathbb{F}_{64}$, all hypotheses of
Theorem 2.3 hold with `r = 2`, `s = 1`, and `t = 2 = 6 / 2 - 1`, yet `2 * 2 + 2 = 6` does not
belong to `zeroSumDimSet 6` because $\mathcal{K}_6 \subseteq \{1, \dots, 5\}$. -/
theorem theorem_2_3_endpoint_counterexample :
    let Fq := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 2
    let F : Submodule (ZMod 2) (GaloisField 2 6) := Fq.toSubmodule
    Module.finrank (ZMod 2) F = 2 ∧
      FiniteField.IsZeroSumSubspace F ∧
      Module.finrank Fq (Submodule.span Fq (F : Set (GaloisField 2 6))) = 1 ∧
      2 ≤ 6 / 2 - Module.finrank Fq (Submodule.span Fq (F : Set (GaloisField 2 6))) ∧
      2 * 2 + 2 ∉ zeroSumDimSet 6 := by
  intro Fq F
  have hF_dim : Module.finrank (ZMod 2) F = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 6)
      (by rw [GaloisField.finrank 2 (by decide)]; decide)
  have hF_zero : FiniteField.IsZeroSumSubspace F := by
    have hFq_gt : 2 < Nat.card Fq := by
      rw [IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 6)
        (by rw [GaloisField.finrank 2 (by decide)]; decide), Nat.card_zmod]
      decide
    let WFq : Submodule Fq (GaloisField 2 6) := Submodule.span Fq {(1 : GaloisField 2 6)}
    convert isZeroSumSubspace_of_submodule hFq_gt WFq
    ext x
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩
    · rintro ⟨c, rfl⟩
      rw [Algebra.smul_def, mul_one]
      exact c.2
  have hs : Module.finrank Fq (Submodule.span Fq (F : Set (GaloisField 2 6))) = 1 := by
    have hsp :
        Submodule.span Fq (F : Set (GaloisField 2 6)) =
          Submodule.span Fq {(1 : GaloisField 2 6)} := by
      refine le_antisymm ?_
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span Fq.one_mem)))
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      have hyFq : y ∈ Fq := hy
      exact Submodule.mem_span_singleton.mpr ⟨⟨y, hyFq⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩
    rw [hsp, finrank_span_singleton one_ne_zero]
  refine ⟨hF_dim, hF_zero, hs, ?_, ?_⟩
  · rw [hs]
  · intro hmem
    have hle := ((mem_zeroSumDimSet 6 (2 * 2 + 2)).mp hmem).2.1
    omega

end SubfieldLifting

end Papers.arxiv_2504_21805
