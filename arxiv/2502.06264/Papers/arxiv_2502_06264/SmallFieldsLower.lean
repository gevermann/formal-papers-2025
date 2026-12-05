module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Manuel Kauers, "Flip Graphs
   for Polynomial Multiplication", arXiv:2502.06264, https://arxiv.org/abs/2502.06264. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2502_06264.SmallFieldsUpper

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Tensor-Rank Lower Bounds and Theorem 4

Algebraic tensor-rank lower bounds over `ZMod 2` (the binary Griesmer bound together with
pairwise-coprime polynomial divisibility obstructions for `(2, 3)` and `(3, 3)`) and the complete
proof of Theorem 4 (`main.tex:839-851`) of Shaoshi Chen and Manuel Kauers,
*Flip Graphs for Polynomial Multiplication* (`arXiv:2502.06264`).

## Main definitions

- `Papers.arxiv_2502_06264.griesmerSum`: recursive Griesmer length sum
  `griesmerSum k d = ∑_{i=0}^{k-1} ⌈d / 2^i⌉`.

## Main results

- `Papers.arxiv_2502_06264.exists_polyMul_decomp_of_rep`: bilinear evaluation decomposition
  extracted from any `TensorRep` of `polyMulTensor K n m`.
- `Papers.arxiv_2502_06264.griesmer_bound`,
  `Papers.arxiv_2502_06264.griesmer_le_tensorRank_polyMul`: the binary Griesmer bound and its
  application to `tensorRank (ZMod 2) (polyMulTensor (ZMod 2) n m)`.
- `Papers.arxiv_2502_06264.eight_le_tensorRank_polyMul_2_3`,
  `Papers.arxiv_2502_06264.nine_le_tensorRank_polyMul_3_3`: exact lower bounds `8` for `(2, 3)`
  and `9` for `(3, 3)` over `ZMod 2`.
- `Papers.arxiv_2502_06264.tensorRank_zmod2_1_1` through `tensorRank_zmod2_3_3`: exact tensor
  ranks over `ZMod 2` for all nine pairs in Theorem 4.
- `Papers.arxiv_2502_06264.theorem_minimal_rank_zmod2`: Theorem 4 (`main.tex:839-846`).
-/

public section

namespace Papers.arxiv_2502_06264

open scoped TensorProduct
open Polynomial

local instance instFactPrimeTwoLower : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreeLower : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### 1. Bilinear Evaluation Bridge and Exact-Weight Divisibility -/

section BilinearBridge

variable (K : Type*) [Field K]

/-- Dual coordinate pairing on `PolySpace K d` with respect to the monomial basis. -/
private noncomputable def dualCoeff (d : ℕ) :
    PolySpace K d →ₗ[K] (PolySpace K d →ₗ[K] K) where
  toFun u := ∑ i : Fin (d + 1),
    ((monomialBasis K d).coord i u) • (monomialBasis K d).coord i
  map_add' u₁ u₂ := by
    ext a
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c u := by
    ext a
    simp [Finset.mul_sum, mul_assoc]

private theorem dualCoeff_mono (d : ℕ) (i : Fin (d + 1)) (a : PolySpace K d) :
    dualCoeff K d (mono K d i) a = (a : K[X]).coeff i := by
  classical
  dsimp only [dualCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [mono_eq_basis, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_mul, Module.Basis.coord_apply, monomialBasis_repr_apply]
  · intro k _ hki
    rw [mono_eq_basis, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hki, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def evalAtPolyUV (n m : ℕ) (a : PolySpace K n) (b : PolySpace K m) :
    PolySpace K n ⊗[K] PolySpace K m →ₗ[K] K :=
  TensorProduct.lift
    (LinearMap.mk₂ K (fun u v ↦ dualCoeff K n u a * dualCoeff K m v b)
      (fun u₁ u₂ v ↦ by simp [add_mul])
      (fun c u v ↦ by simp [mul_assoc])
      (fun u v₁ v₂ ↦ by simp [mul_add])
      (fun c u v ↦ by simp [mul_left_comm]))

private noncomputable def evalAtPoly (n m : ℕ) (a : PolySpace K n) (b : PolySpace K m) :
    PolyMulSpace K n m →ₗ[K] PolySpace K (n + m) :=
  TensorProduct.lift
    (LinearMap.mk₂ K (fun uv w ↦ evalAtPolyUV K n m a b uv • w)
      (fun x y w ↦ by simp [add_smul])
      (fun c x w ↦ by simp [mul_smul])
      (fun x w₁ w₂ ↦ by simp [smul_add])
      (fun c x w ↦ by rw [smul_comm]))

private theorem evalAtPoly_tmul (n m : ℕ) (a : PolySpace K n) (b : PolySpace K m)
    (u : PolySpace K n) (v : PolySpace K m) (w : PolySpace K (n + m)) :
    evalAtPoly K n m a b (u ⊗ₜ[K] v ⊗ₜ[K] w) =
      (dualCoeff K n u a * dualCoeff K m v b) • w := by
  simp [evalAtPoly, evalAtPolyUV]

private theorem coe_polySpace_eq_sum (d : ℕ) (p : PolySpace K d) :
    (p : K[X]) = ∑ i : Fin (d + 1), ((p : K[X]).coeff i) • (X ^ (i : ℕ) : K[X]) := by
  have h := (monomialBasis K d).sum_repr p
  have hcoe := congrArg (fun q : PolySpace K d ↦ (q : K[X])) h
  simpa only [Submodule.coe_sum, Submodule.coe_smul, monomialBasis_repr_apply,
    ← mono_eq_basis, coe_mono] using hcoe.symm

private theorem coe_evalAtPoly_polyMulTensor (n m : ℕ) (a : PolySpace K n) (b : PolySpace K m) :
    ((evalAtPoly K n m a b (polyMulTensor K n m) : PolySpace K (n + m)) : K[X]) =
      (a : K[X]) * (b : K[X]) := by
  rw [polyMulTensor_eq_sum]
  simp only [map_sum, evalAtPoly_tmul, dualCoeff_mono, Submodule.coe_sum, Submodule.coe_smul,
    coe_mono, addFin_val]
  conv_rhs => rw [coe_polySpace_eq_sum K n a, coe_polySpace_eq_sum K m b]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, pow_add]

/-- Any `TensorRep` of `polyMulTensor K n m` of length `r` induces an `r`-term bilinear
polynomial multiplication decomposition. -/
theorem exists_polyMul_decomp_of_rep {n m : ℕ} (R : TensorRep K (polyMulTensor K n m)) :
    ∃ (p : Fin R.terms.card → (PolySpace K n →ₗ[K] K))
      (q : Fin R.terms.card → (PolySpace K m →ₗ[K] K))
      (w : Fin R.terms.card → PolySpace K (n + m)),
      ∀ (a : PolySpace K n) (b : PolySpace K m),
        (a : K[X]) * (b : K[X]) =
          ∑ l : Fin R.terms.card, (p l a * q l b) • (w l : K[X]) := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep R.terms
  change (L : Multiset (PolyMulSpace K n m)) = R.terms at hL
  have hlen : L.length = R.terms.card := by
    rw [← hL, Multiset.coe_card]
  have hpure : ∀ l : Fin R.terms.card,
      ∃ u v w, L.get (l.cast hlen.symm) = u ⊗ₜ[K] v ⊗ₜ[K] w := fun l ↦ by
    have hmem : L.get (l.cast hlen.symm) ∈ R.terms :=
      Eq.mp (congrArg (fun s ↦ L.get (l.cast hlen.symm) ∈ s) hL)
        (Multiset.mem_coe.mpr (List.get_mem L _))
    exact (R.all_pure _ hmem).exists_tmul
  choose u v w huvw using hpure
  refine ⟨fun l ↦ dualCoeff K n (u l), fun l ↦ dualCoeff K m (v l), w, fun a b ↦ ?_⟩
  have hT : polyMulTensor K n m = L.sum := by
    rw [← R.sum_eq, ← hL, Multiset.sum_coe]
  have heval : evalAtPoly K n m a b (polyMulTensor K n m) = evalAtPoly K n m a b L.sum :=
    congrArg _ hT
  rw [← coe_evalAtPoly_polyMulTensor K n m a b, heval]
  have hLsum_get : ∀ (M : List (PolyMulSpace K n m)), M.sum = ∑ i : Fin M.length, M.get i := by
    intro M
    induction M with
    | nil => simp
    | cons hd tl ih =>
      rw [List.sum_cons, ih]
      exact (Fin.sum_univ_succ (fun i : Fin (tl.length + 1) ↦ (hd :: tl).get i)).symm
  have hLsum : L.sum = ∑ l : Fin R.terms.card, u l ⊗ₜ[K] v l ⊗ₜ[K] w l := by
    rw [hLsum_get L]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun idx ↦ ?_
    simpa using huvw (finCongr hlen idx)
  rw [hLsum]
  simp only [map_sum, evalAtPoly_tmul, Submodule.coe_sum, Submodule.coe_smul]

/-- Multiplication by a fixed polynomial `a ∈ PolySpace K n` as a `K`-linear map
`PolySpace K m →ₗ[K] PolySpace K (n + m)`. -/
private noncomputable def mulPolyMap {n m : ℕ} (a : PolySpace K n) :
    PolySpace K m →ₗ[K] PolySpace K (n + m) where
  toFun b := ⟨(a : K[X]) * (b : K[X]), by
    rw [Polynomial.mem_degreeLE]
    calc ((a : K[X]) * (b : K[X])).degree
      _ ≤ (a : K[X]).degree + (b : K[X]).degree := Polynomial.degree_mul_le _ _
      _ ≤ (n : WithBot ℕ) + (m : WithBot ℕ) :=
        add_le_add (Polynomial.mem_degreeLE.mp a.2) (Polynomial.mem_degreeLE.mp b.2)
      _ = ((n + m : ℕ) : WithBot ℕ) := by norm_cast⟩
  map_add' b₁ b₂ := by ext; simp [mul_add]
  map_smul' c b := by ext; simp [smul_eq_mul]

private theorem mulPolyMap_injective {n m : ℕ} {a : PolySpace K n} (ha : a ≠ 0) :
    Function.Injective (mulPolyMap K (m := m) a) := by
  intro b₁ b₂ h
  have hcoe : (a : K[X]) * (b₁ : K[X]) = (a : K[X]) * (b₂ : K[X]) := congrArg Subtype.val h
  have ha0 : (a : K[X]) ≠ 0 := fun h0 ↦ ha (Subtype.ext h0)
  exact Subtype.ext (mul_left_cancel₀ ha0 hcoe)

/-- Every nonzero `a ∈ PolySpace K n` has Hamming weight at least `m + 1` under the first-mode
functionals `p` of any polynomial multiplication decomposition. -/
theorem weight_ge_of_polyMul_decomp [DecidableEq K] {n m r : ℕ}
    (p : Fin r → (PolySpace K n →ₗ[K] K))
    (q : Fin r → (PolySpace K m →ₗ[K] K))
    (w : Fin r → PolySpace K (n + m))
    (hdecomp : ∀ (a : PolySpace K n) (b : PolySpace K m),
      (a : K[X]) * (b : K[X]) = ∑ l : Fin r, (p l a * q l b) • (w l : K[X]))
    {a : PolySpace K n} (ha : a ≠ 0) :
    m + 1 ≤ (Finset.univ.filter fun l : Fin r ↦ p l a ≠ 0).card := by
  let S := Finset.univ.filter fun l : Fin r ↦ p l a ≠ 0
  have : Module.Finite K (PolySpace K m) := Module.Finite.of_basis (monomialBasis K m)
  have : Module.Finite K (PolySpace K (n + m)) := Module.Finite.of_basis (monomialBasis K (n + m))
  have hrange_le : LinearMap.range (mulPolyMap K (m := m) a) ≤
      Submodule.span K (w '' (S : Set (Fin r))) := by
    rintro _ ⟨b, rfl⟩
    have heq : mulPolyMap K (m := m) a b = ∑ l ∈ S, (p l a * q l b) • w l := by
      apply Subtype.ext
      change (a : K[X]) * (b : K[X]) = ((∑ l ∈ S, (p l a * q l b) • w l : PolySpace K (n + m)) : _)
      rw [hdecomp a b, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro l _ hl
      have h0 : p l a = 0 := by
        by_contra hne
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [heq]
    refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨l, hl, rfl⟩
  have hfin_range : Module.finrank K (LinearMap.range (mulPolyMap K (m := m) a)) = m + 1 := by
    rw [LinearMap.finrank_range_of_inj (mulPolyMap_injective K ha),
      Module.finrank_eq_card_basis (monomialBasis K m), Fintype.card_fin]
  have hspan_le : Module.finrank K (Submodule.span K (w '' (S : Set (Fin r)))) ≤ S.card := by
    classical
    have h1 := finrank_span_le_card (R := K) (w '' (S : Set (Fin r)))
    have h2 : (w '' (S : Set (Fin r))).toFinset = S.image w := by ext x; simp
    rw [h2] at h1
    exact h1.trans Finset.card_image_le
  calc m + 1
    _ = Module.finrank K (LinearMap.range (mulPolyMap K (m := m) a)) := hfin_range.symm
    _ ≤ Module.finrank K (Submodule.span K (w '' (S : Set (Fin r)))) :=
      Submodule.finrank_mono hrange_le
    _ ≤ S.card := hspan_le

/-- If a nonzero polynomial `a` attains the minimum possible weight `m + 1` in a decomposition,
then for every active index `l` (with `p l a ≠ 0`), `w l` is nonzero and divisible by `a`. -/
theorem dvd_and_ne_zero_of_weight_eq [DecidableEq K] {n m r : ℕ}
    (p : Fin r → (PolySpace K n →ₗ[K] K))
    (q : Fin r → (PolySpace K m →ₗ[K] K))
    (w : Fin r → PolySpace K (n + m))
    (hdecomp : ∀ (a : PolySpace K n) (b : PolySpace K m),
      (a : K[X]) * (b : K[X]) = ∑ l : Fin r, (p l a * q l b) • (w l : K[X]))
    {a : PolySpace K n} (ha : a ≠ 0)
    (hwt : (Finset.univ.filter fun l : Fin r ↦ p l a ≠ 0).card = m + 1)
    {l : Fin r} (hl : p l a ≠ 0) :
    (a : K[X]) ∣ (w l : K[X]) ∧ (w l : K[X]) ≠ 0 := by
  let S := Finset.univ.filter fun i : Fin r ↦ p i a ≠ 0
  have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
  have : Module.Finite K (PolySpace K m) := Module.Finite.of_basis (monomialBasis K m)
  have : Module.Finite K (PolySpace K (n + m)) := Module.Finite.of_basis (monomialBasis K (n + m))
  have hrange_le : LinearMap.range (mulPolyMap K (m := m) a) ≤
      Submodule.span K (w '' (S : Set (Fin r))) := by
    rintro _ ⟨b, rfl⟩
    have heq : mulPolyMap K (m := m) a b = ∑ i ∈ S, (p i a * q i b) • w i := by
      apply Subtype.ext
      change (a : K[X]) * (b : K[X]) = ((∑ i ∈ S, (p i a * q i b) • w i : PolySpace K (n + m)) : _)
      rw [hdecomp a b, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hi
      have h0 : p i a = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [heq]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hfin_range : Module.finrank K (LinearMap.range (mulPolyMap K (m := m) a)) = m + 1 := by
    rw [LinearMap.finrank_range_of_inj (mulPolyMap_injective K ha),
      Module.finrank_eq_card_basis (monomialBasis K m), Fintype.card_fin]
  have hspan_le : Module.finrank K (Submodule.span K (w '' (S : Set (Fin r)))) ≤ m + 1 := by
    classical
    have h1 := finrank_span_le_card (R := K) (w '' (S : Set (Fin r)))
    have h2 : (w '' (S : Set (Fin r))).toFinset = S.image w := by ext x; simp
    rw [h2] at h1
    exact h1.trans (Finset.card_image_le.trans (le_of_eq hwt))
  have hfin_eq : Module.finrank K (LinearMap.range (mulPolyMap K (m := m) a)) =
      Module.finrank K (Submodule.span K (w '' (S : Set (Fin r)))) :=
    le_antisymm (Submodule.finrank_mono hrange_le) (hfin_range ▸ hspan_le)
  have heq_sub : LinearMap.range (mulPolyMap K (m := m) a) =
      Submodule.span K (w '' (S : Set (Fin r))) :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hfin_eq
  constructor
  · have hmem : w l ∈ LinearMap.range (mulPolyMap K (m := m) a) := by
      rw [heq_sub]
      exact Submodule.subset_span ⟨l, hlS, rfl⟩
    rcases hmem with ⟨b, hb⟩
    exact ⟨(b : K[X]), (congrArg Subtype.val hb).symm⟩
  · intro hw0
    classical
    have hw_zero : w l = 0 := Subtype.ext hw0
    have hsub : Submodule.span K (w '' (S : Set (Fin r))) ≤
        Submodule.span K (w '' ((S.erase l : Finset (Fin r)) : Set (Fin r))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      by_cases hil : i = l
      · subst hil; rw [hw_zero]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨hil, hi⟩, rfl⟩
    have hle1 := Submodule.finrank_mono hsub
    have hle2 := finrank_span_le_card (R := K) (w '' ((S.erase l : Finset (Fin r)) : Set (Fin r)))
    have hto : (w '' ((S.erase l : Finset (Fin r)) : Set (Fin r))).toFinset =
        (S.erase l).image w := by
      ext x; simp [and_comm]
    rw [hto] at hle2
    have hcard_erase : ((S.erase l).image w).card ≤ m := by
      have h1 : ((S.erase l).image w).card ≤ (S.erase l).card := Finset.card_image_le
      have h2 : (S.erase l).card = m := by
        rw [Finset.card_erase_of_mem hlS, hwt]; omega
      omega
    have hfin_span : Module.finrank K (Submodule.span K (w '' (S : Set (Fin r)))) = m + 1 := by
      rw [← hfin_eq, hfin_range]
    omega

end BilinearBridge

/-! ### 2. Binary Griesmer Bound and Puncturing Lemma -/

section Griesmer

/-- Recursive Griesmer length sum `griesmerSum k d = ∑_{i=0}^{k-1} ⌈d / 2^i⌉`. -/
def griesmerSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => d + griesmerSum k ((d + 1) / 2)

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private theorem zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 :=
  (zmod2_eq_zero_or_one x).resolve_right h

private theorem zmod2_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  match x with
  | 0 => decide
  | 1 => decide

private theorem zmod2_add_one_ne_zero_iff (x : ZMod 2) : x + 1 ≠ 0 ↔ x = 0 := by
  match x with
  | 0 => decide
  | 1 => decide

/-- Weight identity on a binary linear code when puncturing along a codeword `v₀`:
`wt(v) + wt(v + v₀) = wt(v₀) + 2 * wt_{v₀ = 0}(v)`. -/
private theorem zmod2_weight_puncture_eq
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ι : Type*} [Fintype ι]
    (f : ι → (V →ₗ[ZMod 2] ZMod 2)) (v₀ v : V) :
    (Finset.univ.filter fun l ↦ f l v ≠ 0).card +
      (Finset.univ.filter fun l ↦ f l (v + v₀) ≠ 0).card =
    (Finset.univ.filter fun l ↦ f l v₀ ≠ 0).card +
      2 * (Finset.univ.filter fun l : {l : ι // f l v₀ = 0} ↦ f l.1 v ≠ 0).card := by
  have hsplit : ∀ (P : ι → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun l ↦ P l ∧ f l v₀ ≠ 0).card +
        (Finset.univ.filter fun l ↦ P l ∧ f l v₀ = 0).card := fun P _ ↦ by
    classical
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]; intro l _ h1 h2; exact h1.2 h2.2
  rw [hsplit (fun l ↦ f l v ≠ 0), hsplit (fun l ↦ f l (v + v₀) ≠ 0)]
  have hpart1 : (Finset.univ.filter fun l ↦ f l v ≠ 0 ∧ f l v₀ ≠ 0).card +
      (Finset.univ.filter fun l ↦ f l (v + v₀) ≠ 0 ∧ f l v₀ ≠ 0).card =
      (Finset.univ.filter fun l ↦ f l v₀ ≠ 0).card := by
    classical
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, map_add]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h0
        have h1 : f l v₀ = 1 := (zmod2_ne_zero_iff_eq_one _).mp h0
        rw [h1, zmod2_add_one_ne_zero_iff]
        tauto
    · rw [Finset.disjoint_filter]
      intro l _ ⟨hv, hv0⟩ ⟨hvv0, _⟩
      rw [map_add, (zmod2_ne_zero_iff_eq_one _).mp hv0, zmod2_add_one_ne_zero_iff] at hvv0
      exact hv hvv0
  have hpart2a : (Finset.univ.filter fun l ↦ f l (v + v₀) ≠ 0 ∧ f l v₀ = 0).card =
      (Finset.univ.filter fun l ↦ f l v ≠ 0 ∧ f l v₀ = 0).card := by
    congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2, add_zero] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [h2, add_zero], h2⟩
  have hpart2b : (Finset.univ.filter fun l ↦ f l v ≠ 0 ∧ f l v₀ = 0).card =
      (Finset.univ.filter fun l : {l : ι // f l v₀ = 0} ↦ f l.1 v ≠ 0).card := by
    refine Finset.card_bij (fun l hl ↦ ⟨l, (Finset.mem_filter.mp hl).2.2⟩) ?_ ?_ ?_
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨l, hl0⟩ hl
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2, hl0⟩, rfl⟩
  omega

/-- **Binary Griesmer bound**: if a `k`-dimensional `ZMod 2`-vector space admits linear functionals
`f : ι → (V →ₗ[ZMod 2] ZMod 2)` giving every nonzero vector Hamming weight at least `d`, then
`griesmerSum k d ≤ Fintype.card ι`. -/
theorem griesmer_bound :
    ∀ (k d : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
      {ι : Type*} [Fintype ι]
      (f : ι → (V →ₗ[ZMod 2] ZMod 2)),
      Module.finrank (ZMod 2) V = k →
      (∀ v : V, v ≠ 0 → d ≤ (Finset.univ.filter fun l ↦ f l v ≠ 0).card) →
      griesmerSum k d ≤ Fintype.card ι := by
  intro k
  induction k with
  | zero =>
    intro d V _ _ _ ι _ f _ _
    simp [griesmerSum]
  | succ k ih =>
    intro d V _ _ _ ι _ f hfin hd
    have hpos : 0 < Module.finrank (ZMod 2) V := by omega
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v_any, hv_any⟩ := exists_ne (0 : V)
    let wt : V → ℕ := fun v ↦ (Finset.univ.filter fun l : ι ↦ f l v ≠ 0).card
    let Wset : Set ℕ := {n : ℕ | ∃ v : V, v ≠ 0 ∧ wt v = n}
    have hWne : Wset.Nonempty := ⟨wt v_any, v_any, hv_any, rfl⟩
    obtain ⟨v₀, hv₀, hw₀_eq⟩ := Nat.sInf_mem hWne
    let w₀ := wt v₀
    have hw₀_min : ∀ v : V, v ≠ 0 → w₀ ≤ wt v := fun v hv ↦ by
      have : sInf Wset ≤ wt v := Nat.sInf_le ⟨v, hv, rfl⟩
      dsimp only [w₀]; omega
    have hd_le_w₀ : d ≤ w₀ := hd v₀ hv₀
    let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {v₀}
    have hfinL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv₀
    have hfinQ : Module.finrank (ZMod 2) (V ⧸ L) = k := by
      have h := LinearMap.finrank_range_add_finrank_ker L.mkQ
      rw [Submodule.range_mkQ, finrank_top, Submodule.ker_mkQ] at h
      omega
    let ι' := {l : ι // f l v₀ = 0}
    let f' : ι' → ((V ⧸ L) →ₗ[ZMod 2] ZMod 2) := fun l ↦
      L.liftQ (f l.1) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr l.2))
    have hcard_split : w₀ + Fintype.card ι' = Fintype.card ι := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun l ↦ f l v₀ ≠ 0)
      have h2 : (Finset.univ.filter fun l : ι ↦ ¬ f l v₀ ≠ 0).card = Fintype.card ι' := by
        rw [Fintype.card_subtype]
        congr 1; ext l; simp
      rw [Finset.card_univ] at h1
      dsimp only [w₀, wt]
      omega
    have hd' : ∀ q : V ⧸ L, q ≠ 0 →
        (d + 1) / 2 ≤ (Finset.univ.filter fun l : ι' ↦ f' l q ≠ 0).card := by
      intro q hq
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
      have hv_not_mem : v ∉ L := fun hmem ↦ hq ((Submodule.Quotient.mk_eq_zero L).mpr hmem)
      have hv0 : v ≠ 0 := fun h0 ↦ hv_not_mem (h0 ▸ Submodule.zero_mem L)
      have hvv0 : v + v₀ ≠ 0 := by
        intro h0
        have heq : v = (-1 : ZMod 2) • v₀ := by
          rw [neg_smul, one_smul]
          exact eq_neg_of_add_eq_zero_left h0
        rw [heq] at hv_not_mem
        exact hv_not_mem (Submodule.smul_mem L (-1) (Submodule.subset_span rfl))
      have hpunc := zmod2_weight_puncture_eq f v₀ v
      have h1 : w₀ ≤ wt v := hw₀_min v hv0
      have h2 : w₀ ≤ wt (v + v₀) := hw₀_min (v + v₀) hvv0
      have hfeq : (Finset.univ.filter fun l : ι' ↦ f' l (Submodule.Quotient.mk v) ≠ 0).card =
          (Finset.univ.filter fun l : {l : ι // f l v₀ = 0} ↦ f l.1 v ≠ 0).card := rfl
      rw [hfeq]
      dsimp only [w₀, wt] at h1 h2 hd_le_w₀
      omega
    have hih := ih ((d + 1) / 2) f' hfinQ hd'
    simp only [griesmerSum]
    omega

/-- Puncturing lower bound at any single nonzero vector `v₀` of weight `w₀`:
`w₀ + griesmerSum (k - 1) ((2 * d - w₀ + 1) / 2) ≤ Fintype.card ι`. -/
private theorem puncture_griesmer_bound
    {k d : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    {ι : Type*} [Fintype ι]
    (f : ι → (V →ₗ[ZMod 2] ZMod 2))
    (hfin : Module.finrank (ZMod 2) V = k + 1)
    (hd : ∀ v : V, v ≠ 0 → d ≤ (Finset.univ.filter fun l ↦ f l v ≠ 0).card)
    {v₀ : V} (hv₀ : v₀ ≠ 0) :
    (Finset.univ.filter fun l ↦ f l v₀ ≠ 0).card +
      griesmerSum k ((2 * d - (Finset.univ.filter fun l ↦ f l v₀ ≠ 0).card + 1) / 2) ≤
      Fintype.card ι := by
  let w₀ := (Finset.univ.filter fun l ↦ f l v₀ ≠ 0).card
  let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {v₀}
  have hfinL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv₀
  have hfinQ : Module.finrank (ZMod 2) (V ⧸ L) = k := by
    have h := LinearMap.finrank_range_add_finrank_ker L.mkQ
    rw [Submodule.range_mkQ, finrank_top, Submodule.ker_mkQ] at h
    omega
  let ι' := {l : ι // f l v₀ = 0}
  let f' : ι' → ((V ⧸ L) →ₗ[ZMod 2] ZMod 2) := fun l ↦
    L.liftQ (f l.1) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr l.2))
  have hcard_split : w₀ + Fintype.card ι' = Fintype.card ι := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun l ↦ f l v₀ ≠ 0)
    have h2 : (Finset.univ.filter fun l : ι ↦ ¬ f l v₀ ≠ 0).card = Fintype.card ι' := by
      rw [Fintype.card_subtype]
      congr 1; ext l; simp
    rw [Finset.card_univ] at h1
    dsimp only [w₀]
    omega
  have hd' : ∀ q : V ⧸ L, q ≠ 0 →
      (2 * d - w₀ + 1) / 2 ≤ (Finset.univ.filter fun l : ι' ↦ f' l q ≠ 0).card := by
    intro q hq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
    have hv_not_mem : v ∉ L := fun hmem ↦ hq ((Submodule.Quotient.mk_eq_zero L).mpr hmem)
    have hv0 : v ≠ 0 := fun h0 ↦ hv_not_mem (h0 ▸ Submodule.zero_mem L)
    have hvv0 : v + v₀ ≠ 0 := by
      intro h0
      have heq : v = (-1 : ZMod 2) • v₀ := by
        rw [neg_smul, one_smul]
        exact eq_neg_of_add_eq_zero_left h0
      rw [heq] at hv_not_mem
      exact hv_not_mem (Submodule.smul_mem L (-1) (Submodule.subset_span rfl))
    have hpunc := zmod2_weight_puncture_eq f v₀ v
    have h1 := hd v hv0
    have h2 := hd (v + v₀) hvv0
    have hfeq : (Finset.univ.filter fun l : ι' ↦ f' l (Submodule.Quotient.mk v) ≠ 0).card =
        (Finset.univ.filter fun l : {l : ι // f l v₀ = 0} ↦ f l.1 v ≠ 0).card := rfl
    rw [hfeq]
    dsimp only [w₀]
    omega
  have hgr := griesmer_bound k ((2 * d - w₀ + 1) / 2) f' hfinQ hd'
  dsimp only [w₀] at hgr hcard_split
  omega

/-- Griesmer lower bound on the tensor rank of `polyMulTensor (ZMod 2) n m`. -/
theorem griesmer_le_tensorRank_polyMul (n m : ℕ) :
    griesmerSum (n + 1) (m + 1) ≤ tensorRank (ZMod 2) (polyMulTensor (ZMod 2) n m) := by
  rw [le_tensorRank_iff]
  intro R
  obtain ⟨p, q, w, hdecomp⟩ := exists_polyMul_decomp_of_rep (ZMod 2) R
  have : Module.Finite (ZMod 2) (PolySpace (ZMod 2) n) :=
    Module.Finite.of_basis (monomialBasis (ZMod 2) n)
  have hfin : Module.finrank (ZMod 2) (PolySpace (ZMod 2) n) = n + 1 := by
    rw [Module.finrank_eq_card_basis (monomialBasis (ZMod 2) n), Fintype.card_fin]
  have hd : ∀ a : PolySpace (ZMod 2) n, a ≠ 0 →
      m + 1 ≤ (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card :=
    fun a ha ↦ weight_ge_of_polyMul_decomp (ZMod 2) p q w hdecomp ha
  have hgr := griesmer_bound (n + 1) (m + 1) p hfin hd
  simpa using hgr

end Griesmer

/-! ### 3. Counting Linear Functionals Over `ZMod 2` and Coprime Obstructions -/

section BinaryObstructions

/-- For any nonzero vector `x : Fin (d + 1) → ZMod 2`, exactly `2 ^ d` vectors `v` have
dot product `∑ i, v i * x i = 1`. -/
private theorem card_dot_eq_one (d : ℕ) {x : Fin (d + 1) → ZMod 2} (hx : x ≠ 0) :
    (Finset.univ.filter fun v : Fin (d + 1) → ZMod 2 ↦ (∑ i, v i * x i) = 1).card = 2 ^ d := by
  have hex : ∃ k : Fin (d + 1), x k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hk1 : x k = 1 := (zmod2_ne_zero_iff_eq_one _).mp hk
  let ek : Fin (d + 1) → ZMod 2 := Pi.single k (1 : ZMod 2)
  let S₁ := Finset.univ.filter fun v : Fin (d + 1) → ZMod 2 ↦ (∑ i, v i * x i) = 1
  let S₀ := Finset.univ.filter fun v : Fin (d + 1) → ZMod 2 ↦ (∑ i, v i * x i) = 0
  have hadd_sum : ∀ v : Fin (d + 1) → ZMod 2,
      (∑ i, (v + ek) i * x i) = (∑ i, v i * x i) + 1 := fun v ↦ by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [ek, hk1]
    · intro i _ hik; simp [ek, Pi.single_eq_of_ne hik]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun v _ ↦ v + ek) ?_ ?_ ?_
    · intro v hv
      have h0 := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd_sum, h0, zero_add]⟩
    · intro u _ v _ h
      have := congrArg (fun z ↦ z - ek) h
      simpa using this
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).2
      refine ⟨v + ek, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hadd_sum, h1]
        decide
      · ext i
        simp only [Pi.add_apply]
        have h2 : ek i + ek i = 0 := by
          by_cases hik : i = k
          · subst hik; rw [show ek i = 1 by simp [ek]]; decide
          · simp [ek, Pi.single_eq_of_ne hik]
        rw [add_assoc, h2, add_zero]
  have htot : S₁.card + S₀.card = 2 ^ (d + 1) := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : S₁ ∪ S₀ = Finset.univ := by
        ext v
        simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases zmod2_eq_zero_or_one (∑ i, v i * x i) with h0 | h1
        · exact Or.inr h0
        · exact Or.inl h1
      rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    · rw [Finset.disjoint_filter]
      intro v _ h1 h0; rw [h0] at h1; exact zero_ne_one h1
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  dsimp only [S₁] at htot hbij
  omega

/-- Coordinate vector of a linear functional `f : PolySpace (ZMod 2) d →ₗ[ZMod 2] ZMod 2`. -/
private noncomputable def dualVec (d : ℕ) (f : PolySpace (ZMod 2) d →ₗ[ZMod 2] ZMod 2) :
    Fin (d + 1) → ZMod 2 :=
  fun i ↦ f (mono (ZMod 2) d i)

private theorem eval_eq_dot_dualVec (d : ℕ) (f : PolySpace (ZMod 2) d →ₗ[ZMod 2] ZMod 2)
    (v : Fin (d + 1) → ZMod 2) :
    f ((monomialBasis (ZMod 2) d).equivFun.symm v) = ∑ i, v i * dualVec d f i := by
  have heq : (monomialBasis (ZMod 2) d).equivFun.symm v =
      ∑ i : Fin (d + 1), v i • mono (ZMod 2) d i := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [mono_eq_basis]
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, dualVec]

private theorem dualVec_injective (d : ℕ) : Function.Injective (dualVec d) := by
  intro f g h
  apply (monomialBasis (ZMod 2) d).ext
  intro i
  rw [← mono_eq_basis]
  exact congrFun h i

private theorem dualVec_eq_zero_iff (d : ℕ) (f : PolySpace (ZMod 2) d →ₗ[ZMod 2] ZMod 2) :
    dualVec d f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply dualVec_injective d
    ext i
    rw [congrFun h i]
    simp [dualVec]
  · intro h; subst h; ext i; simp [dualVec]

private theorem coord_apply_eq {d : ℕ} (k : Fin (d + 1)) (a : PolySpace (ZMod 2) d) :
    (monomialBasis (ZMod 2) d).coord k a = (a : (ZMod 2)[X]).coeff k := by
  rw [Module.Basis.coord_apply, monomialBasis_repr_apply]

/-- Every nonzero linear functional on `PolySpace (ZMod 2) d` evaluates to `1` on exactly `2 ^ d`
vectors (parameterized by `Fin (d + 1) → ZMod 2`). -/
private theorem card_eval_ne_zero_of_ne_zero (d : ℕ)
    {f : PolySpace (ZMod 2) d →ₗ[ZMod 2] ZMod 2} (hf : f ≠ 0) :
    (Finset.univ.filter fun v : Fin (d + 1) → ZMod 2 ↦
      f ((monomialBasis (ZMod 2) d).equivFun.symm v) ≠ 0).card = 2 ^ d := by
  have hne : dualVec d f ≠ 0 := mt (dualVec_eq_zero_iff d f).mp hf
  have hfilt : (Finset.univ.filter fun v : Fin (d + 1) → ZMod 2 ↦
      f ((monomialBasis (ZMod 2) d).equivFun.symm v) ≠ 0) =
      Finset.univ.filter fun v : Fin (d + 1) → ZMod 2 ↦ (∑ i, v i * dualVec d f i) = 1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_eq_dot_dualVec,
      zmod2_ne_zero_iff_eq_one]
  rw [hfilt]
  exact card_dot_eq_one d hne

/-- If `r` nonzero functionals on `PolySpace (ZMod 2) n` achieve minimum weight `d` and
`r < griesmerSum n d + 2`, then all `r` functionals are pairwise distinct. -/
private theorem injective_of_griesmer_ker {n d r : ℕ}
    (p : Fin r → (PolySpace (ZMod 2) n →ₗ[ZMod 2] ZMod 2))
    (hall_ne : ∀ l : Fin r, p l ≠ 0)
    (hwt : ∀ a : PolySpace (ZMod 2) n, a ≠ 0 →
      d ≤ (Finset.univ.filter fun l : Fin r ↦ p l a ≠ 0).card)
    (hr : r < griesmerSum n d + 2) :
    Function.Injective p := by
  intro l₁ l₂ hEq
  by_contra hne
  let Kker := LinearMap.ker (p l₁)
  have : Module.Finite (ZMod 2) (PolySpace (ZMod 2) n) :=
    Module.Finite.of_basis (monomialBasis (ZMod 2) n)
  have hfinP : Module.finrank (ZMod 2) (PolySpace (ZMod 2) n) = n + 1 := by
    rw [Module.finrank_eq_card_basis (monomialBasis (ZMod 2) n), Fintype.card_fin]
  have hfinK : Module.finrank (ZMod 2) Kker = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (p l₁)
    have hrg : Module.finrank (ZMod 2) (LinearMap.range (p l₁)) = 1 := by
      have hsurj : LinearMap.range (p l₁) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        rcases zmod2_eq_zero_or_one y with rfl | rfl
        · exact ⟨0, map_zero _⟩
        · have : ∃ a, p l₁ a ≠ 0 := by
            by_contra ha; push Not at ha; exact hall_ne l₁ (LinearMap.ext ha)
          rcases this with ⟨a, ha⟩
          exact ⟨a, (zmod2_ne_zero_iff_eq_one _).mp ha⟩
      rw [hsurj, finrank_top, Module.finrank_self]
    dsimp only [Kker]
    omega
  let ι' := {l : Fin r // l ≠ l₁ ∧ l ≠ l₂}
  have hcard_ι' : Fintype.card ι' = r - 2 := by
    have : Fintype.card ι' = ((Finset.univ.erase l₁).erase l₂).card := by
      rw [Fintype.card_subtype]
      congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let f' : ι' → (Kker →ₗ[ZMod 2] ZMod 2) := fun l ↦ (p l.1).comp Kker.subtype
  have hdK : ∀ v : Kker, v ≠ 0 → d ≤ (Finset.univ.filter fun l : ι' ↦ f' l v ≠ 0).card := by
    intro v hv
    have hv0 : (v : PolySpace (ZMod 2) n) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
    have hd0 := hwt v.1 hv0
    have hcard_eq : (Finset.univ.filter fun l : Fin r ↦ p l v.1 ≠ 0).card =
        (Finset.univ.filter fun l : ι' ↦ f' l v ≠ 0).card := by
      refine Finset.card_bij (fun l hl ↦ ⟨l, ?_, ?_⟩) ?_ ?_ ?_
      · intro h1; subst h1; exact (Finset.mem_filter.mp hl).2 v.2
      · intro h2; subst h2; exact (Finset.mem_filter.mp hl).2 (hEq ▸ v.2)
      · intro l hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨l, _⟩ hl
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩
    omega
  have hgr := griesmer_bound n d f' hfinK hdK
  omega

/-- Helper for Bezout identities over `(ZMod 2)[X]`: if `p = 1 + 2 * q`, then `p = 1`. -/
private theorem zmod2_poly_eq_one_of_sub {p : (ZMod 2)[X]}
    (q : (ZMod 2)[X]) (h : p = 1 + 2 * q) : p = 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2]
    exact (congrArg Polynomial.C (by decide : (2 : ZMod 2) = 0)).trans Polynomial.C_0
  rw [h, h2, zero_mul, add_zero]

/-- Three pairwise-coprime polynomials in `(ZMod 2)[X]` dividing a nonzero polynomial in
`PolySpace (ZMod 2) D` must have sum of degrees at most `D`. -/
private theorem sum_natDegree_le_of_three_coprime_dvd {D : ℕ} {w : PolySpace (ZMod 2) D}
    (hw : (w : (ZMod 2)[X]) ≠ 0) {a₁ a₂ a₃ : (ZMod 2)[X]}
    (h12 : IsCoprime a₁ a₂) (h13 : IsCoprime a₁ a₃) (h23 : IsCoprime a₂ a₃)
    (hd1 : a₁ ∣ (w : (ZMod 2)[X])) (hd2 : a₂ ∣ (w : (ZMod 2)[X]))
    (hd3 : a₃ ∣ (w : (ZMod 2)[X])) :
    a₁.natDegree + a₂.natDegree + a₃.natDegree ≤ D := by
  have hd12 : a₁ * a₂ ∣ (w : (ZMod 2)[X]) := h12.mul_dvd hd1 hd2
  have hd123 : a₁ * a₂ * a₃ ∣ (w : (ZMod 2)[X]) := (h13.mul_left h23).mul_dvd hd12 hd3
  have ha1 : a₁ ≠ 0 := fun h0 ↦ hw (zero_dvd_iff.mp (h0 ▸ hd1))
  have ha2 : a₂ ≠ 0 := fun h0 ↦ hw (zero_dvd_iff.mp (h0 ▸ hd2))
  have ha3 : a₃ ≠ 0 := fun h0 ↦ hw (zero_dvd_iff.mp (h0 ▸ hd3))
  have h12ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha1 ha2
  have hdeg_le : (a₁ * a₂ * a₃).natDegree ≤ (w : (ZMod 2)[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hd123 hw
  have hw_le : (w : (ZMod 2)[X]).natDegree ≤ D :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp w.2)
  rw [Polynomial.natDegree_mul h12ne ha3, Polynomial.natDegree_mul ha1 ha2] at hdeg_le
  omega

-- The 7 test polynomials over `(ZMod 2)[X]`
private noncomputable def pX2 : (ZMod 2)[X] := X ^ 2
private noncomputable def pX2_1 : (ZMod 2)[X] := X ^ 2 + 1
private noncomputable def pX2_X_1 : (ZMod 2)[X] := X ^ 2 + X + 1
private noncomputable def pX3 : (ZMod 2)[X] := X ^ 3
private noncomputable def pX3_1 : (ZMod 2)[X] := X ^ 3 + 1
private noncomputable def pX3_X_1 : (ZMod 2)[X] := X ^ 3 + X + 1
private noncomputable def pX3_X2_1 : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1

private theorem deg_pX2 : 2 ≤ pX2.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX2])

private theorem deg_pX2_1 : 2 ≤ pX2_1.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX2_1, Polynomial.coeff_one])

private theorem deg_pX2_X_1 : 2 ≤ pX2_X_1.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX2_X_1, Polynomial.coeff_one, Polynomial.coeff_X])

private theorem deg_pX3 : 3 ≤ pX3.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX3])

private theorem deg_pX3_1 : 3 ≤ pX3_1.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX3_1, Polynomial.coeff_one])

private theorem deg_pX3_X_1 : 3 ≤ pX3_X_1.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX3_X_1, Polynomial.coeff_one, Polynomial.coeff_X])

private theorem deg_pX3_X2_1 : 3 ≤ pX3_X2_1.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by simp [pX3_X2_1, Polynomial.coeff_one])

-- 14 verified Bezout coprimality certificates over `(ZMod 2)[X]`
private theorem coprime_X2_X21 : IsCoprime pX2 pX2_1 :=
  ⟨1, 1, zmod2_poly_eq_one_of_sub (X ^ 2) (by dsimp [pX2, pX2_1]; ring)⟩

private theorem coprime_X2_X2X1 : IsCoprime pX2 pX2_X_1 :=
  ⟨X, 1 + X, zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3) (by dsimp [pX2, pX2_X_1]; ring)⟩

private theorem coprime_X21_X2X1 : IsCoprime pX2_1 pX2_X_1 :=
  ⟨1 + X, X, zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3) (by dsimp [pX2_1, pX2_X_1]; ring)⟩

private theorem coprime_X3_X31 : IsCoprime pX3 pX3_1 :=
  ⟨1, 1, zmod2_poly_eq_one_of_sub (X ^ 3) (by dsimp [pX3, pX3_1]; ring)⟩

private theorem coprime_X3_X3X1 : IsCoprime pX3 pX3_X_1 :=
  ⟨X + X ^ 2, 1 + X + X ^ 2,
    zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) (by dsimp [pX3, pX3_X_1]; ring)⟩

private theorem coprime_X3_X3X21 : IsCoprime pX3 pX3_X2_1 :=
  ⟨1 + X + X ^ 2, 1 + X ^ 2,
    zmod2_poly_eq_one_of_sub (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) (by dsimp [pX3, pX3_X2_1]; ring)⟩

private theorem coprime_X31_X3X1 : IsCoprime pX3_1 pX3_X_1 :=
  ⟨1 + X ^ 2, X ^ 2,
    zmod2_poly_eq_one_of_sub (X ^ 2 + X ^ 3 + X ^ 5) (by dsimp [pX3_1, pX3_X_1]; ring)⟩

private theorem coprime_X31_X3X21 : IsCoprime pX3_1 pX3_X2_1 :=
  ⟨1 + X, X,
    zmod2_poly_eq_one_of_sub (X + X ^ 3 + X ^ 4) (by dsimp [pX3_1, pX3_X2_1]; ring)⟩

private theorem coprime_X3X1_X3X21 : IsCoprime pX3_X_1 pX3_X2_1 :=
  ⟨X, 1 + X,
    zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3 + X ^ 4) (by dsimp [pX3_X_1, pX3_X2_1]; ring)⟩

private theorem coprime_X2_X3X21 : IsCoprime pX2 pX3_X2_1 :=
  ⟨1 + X, 1, zmod2_poly_eq_one_of_sub (X ^ 2 + X ^ 3) (by dsimp [pX2, pX3_X2_1]; ring)⟩

private theorem coprime_X21_X3X21 : IsCoprime pX2_1 pX3_X2_1 :=
  ⟨1 + X + X ^ 2, X,
    zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3 + X ^ 4) (by dsimp [pX2_1, pX3_X2_1]; ring)⟩

private theorem coprime_X2X1_X3X21 : IsCoprime pX2_X_1 pX3_X2_1 :=
  ⟨1 + X ^ 2, X,
    zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3 + X ^ 4) (by dsimp [pX2_X_1, pX3_X2_1]; ring)⟩

private theorem coprime_X2X1_X3X1 : IsCoprime pX2_X_1 pX3_X_1 :=
  ⟨X ^ 2, 1 + X,
    zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3 + X ^ 4) (by dsimp [pX2_X_1, pX3_X_1]; ring)⟩

private theorem coprime_X2_X3X1 : IsCoprime pX2 pX3_X_1 :=
  ⟨1 + X + X ^ 2, 1 + X,
    zmod2_poly_eq_one_of_sub (X + X ^ 2 + X ^ 3 + X ^ 4) (by dsimp [pX2, pX3_X_1]; ring)⟩

/-- Helper lifting a polynomial of degree `≤ d` into `PolySpace (ZMod 2) d`. -/
private noncomputable def mkPoly {d : ℕ} (p : (ZMod 2)[X]) (hp : p.degree ≤ (d : WithBot ℕ)) :
    PolySpace (ZMod 2) d :=
  ⟨p, Polynomial.mem_degreeLE.mpr hp⟩

private theorem deg_add_le_of {p q : (ZMod 2)[X]} {d : WithBot ℕ}
    (hp : p.degree ≤ d) (hq : q.degree ≤ d) : (p + q).degree ≤ d :=
  (Polynomial.degree_add_le _ _).trans (max_le hp hq)

private theorem deg_le_2_of_X2 : pX2.degree ≤ (2 : WithBot ℕ) := Polynomial.degree_X_pow_le 2
private theorem deg_le_2_of_X21 : pX2_1.degree ≤ (2 : WithBot ℕ) :=
  deg_add_le_of (Polynomial.degree_X_pow_le 2) (Polynomial.degree_one_le.trans (by decide))
private theorem deg_le_2_of_X2X1 : pX2_X_1.degree ≤ (2 : WithBot ℕ) :=
  deg_add_le_of
    (deg_add_le_of (Polynomial.degree_X_pow_le 2) (Polynomial.degree_X_le.trans (by decide)))
    (Polynomial.degree_one_le.trans (by decide))
private theorem deg_le_3_of_X2 : pX2.degree ≤ (3 : WithBot ℕ) := deg_le_2_of_X2.trans (by decide)
private theorem deg_le_3_of_X21 : pX2_1.degree ≤ (3 : WithBot ℕ) :=
  deg_le_2_of_X21.trans (by decide)
private theorem deg_le_3_of_X2X1 : pX2_X_1.degree ≤ (3 : WithBot ℕ) :=
  deg_le_2_of_X2X1.trans (by decide)
private theorem deg_le_3_of_X3 : pX3.degree ≤ (3 : WithBot ℕ) := Polynomial.degree_X_pow_le 3
private theorem deg_le_3_of_X31 : pX3_1.degree ≤ (3 : WithBot ℕ) :=
  deg_add_le_of (Polynomial.degree_X_pow_le 3) (Polynomial.degree_one_le.trans (by decide))
private theorem deg_le_3_of_X3X1 : pX3_X_1.degree ≤ (3 : WithBot ℕ) :=
  deg_add_le_of
    (deg_add_le_of (Polynomial.degree_X_pow_le 3) (Polynomial.degree_X_le.trans (by decide)))
    (Polynomial.degree_one_le.trans (by decide))
private theorem deg_le_3_of_X3X21 : pX3_X2_1.degree ≤ (3 : WithBot ℕ) :=
  deg_add_le_of
    (deg_add_le_of (Polynomial.degree_X_pow_le 3)
      ((Polynomial.degree_X_pow_le 2).trans (by decide)))
    (Polynomial.degree_one_le.trans (by decide))

/-- **Exact lower bound `(2, 3) ≥ 8` over `ZMod 2`**. -/
theorem eight_le_tensorRank_polyMul_2_3 :
    8 ≤ tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 2 3) := by
  rw [le_tensorRank_iff]
  intro R
  by_contra hlt
  have hle7 : R.terms.card ≤ 7 := by omega
  obtain ⟨p, q, w, hdecomp⟩ := exists_polyMul_decomp_of_rep (ZMod 2) R
  let e := (monomialBasis (ZMod 2) 2).equivFun.symm
  let Vnz := (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0
  have hVnz_card : Vnz.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hwt_all : ∀ a : PolySpace (ZMod 2) 2, a ≠ 0 →
      4 ≤ (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card :=
    fun a ha ↦ weight_ge_of_polyMul_decomp (ZMod 2) p q w hdecomp ha
  have hwt_ge : ∀ v ∈ Vnz,
      4 ≤ (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card := by
    intro v hv
    exact hwt_all (e v) (fun h0 ↦ (Finset.mem_erase.mp hv).1 (e.injective (by simpa using h0)))
  have hdouble :
      (∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card) =
      ∑ l : Fin R.terms.card, (Vnz.filter fun v ↦ p l (e v) ≠ 0).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs_ge :
      28 ≤ ∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card := by
    calc 28 = ∑ _v ∈ Vnz, 4 := by rw [Finset.sum_const, hVnz_card]; rfl
      _ ≤ ∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card :=
        Finset.sum_le_sum hwt_ge
  have hcol_le : ∀ l : Fin R.terms.card, (Vnz.filter fun v ↦ p l (e v) ≠ 0).card ≤ 4 := fun l ↦ by
    by_cases h0 : p l = 0
    · simp [h0]
    · have hsub : (Vnz.filter fun v ↦ p l (e v) ≠ 0) =
          (Finset.univ.filter fun v : Fin 3 → ZMod 2 ↦ p l (e v) ≠ 0) := by
        ext v
        simp only [Vnz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hv0 ↦ by subst hv0; simp at h, h⟩⟩
      rw [hsub]
      exact le_of_eq (card_eval_ne_zero_of_ne_zero 2 h0)
  have hrhs_le : (∑ l : Fin R.terms.card, (Vnz.filter fun v ↦ p l (e v) ≠ 0).card) ≤
      4 * R.terms.card := by
    calc (∑ l : Fin R.terms.card, (Vnz.filter fun v ↦ p l (e v) ≠ 0).card)
      _ ≤ ∑ _l : Fin R.terms.card, 4 := Finset.sum_le_sum fun l _ ↦ hcol_le l
      _ = 4 * R.terms.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hcard7 : R.terms.card = 7 := by omega
  have hall_wt4 : ∀ v ∈ Vnz,
      (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card = 4 := by
    have hsum_eq : ∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card =
        ∑ _v ∈ Vnz, 4 := by
      have h28 : ∑ _v ∈ Vnz, 4 = 28 := by rw [Finset.sum_const, hVnz_card]; rfl
      omega
    intro v hv
    refine le_antisymm ?_ (hwt_ge v hv)
    by_contra hgt
    have hstrict : ∑ _u ∈ Vnz, 4 <
        ∑ u ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e u) ≠ 0).card :=
      Finset.sum_lt_sum hwt_ge ⟨v, hv, by omega⟩
    omega
  have hall_ne : ∀ l : Fin R.terms.card, p l ≠ 0 := by
    intro l h0
    have hcol0 : (Vnz.filter fun v ↦ p l (e v) ≠ 0).card = 0 := by simp [h0]
    have hlt' : (∑ i : Fin R.terms.card, (Vnz.filter fun v ↦ p i (e v) ≠ 0).card) <
        ∑ _i : Fin R.terms.card, 4 :=
      Finset.sum_lt_sum (fun i _ ↦ hcol_le i) ⟨l, Finset.mem_univ _, by omega⟩
    have h4r : ∑ _i : Fin R.terms.card, 4 = 28 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard7]; rfl
    omega
  have hp_inj : Function.Injective p :=
    injective_of_griesmer_ker p hall_ne hwt_all (by have : griesmerSum 2 4 = 6 := rfl; omega)
  have hsurj : ∀ f : PolySpace (ZMod 2) 2 →ₗ[ZMod 2] ZMod 2, f ≠ 0 →
      ∃ l : Fin R.terms.card, p l = f := by
    intro f hf
    let img := Finset.univ.image (fun l : Fin R.terms.card ↦ dualVec 2 (p l))
    have hsub : img ⊆ Vnz := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      exact Finset.mem_erase.mpr
        ⟨mt (dualVec_eq_zero_iff 2 (p l)).mp (hall_ne l), Finset.mem_univ _⟩
    have himg_card : img.card = 7 := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hp_inj (dualVec_injective 2 h)),
        Finset.card_univ, Fintype.card_fin, hcard7]
    have heq_img : img = Vnz := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hfmem : dualVec 2 f ∈ img := by
      rw [heq_img]
      exact Finset.mem_erase.mpr ⟨mt (dualVec_eq_zero_iff 2 f).mp hf, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hfmem with ⟨l, _, hl⟩
    exact ⟨l, dualVec_injective 2 hl⟩
  let coord2 : PolySpace (ZMod 2) 2 →ₗ[ZMod 2] ZMod 2 := (monomialBasis (ZMod 2) 2).coord 2
  have hcoord2_ne : coord2 ≠ 0 := by
    intro h0
    have := congrArg (fun f : PolySpace (ZMod 2) 2 →ₗ[ZMod 2] ZMod 2 ↦ f (mono (ZMod 2) 2 2)) h0
    simp [coord2, mono_eq_basis] at this
  obtain ⟨l, hl⟩ := hsurj coord2 hcoord2_ne
  let a₁ := mkPoly pX2 deg_le_2_of_X2
  let a₂ := mkPoly pX2_1 deg_le_2_of_X21
  let a₃ := mkPoly pX2_X_1 deg_le_2_of_X2X1
  have hdvd : ∀ a : PolySpace (ZMod 2) 2, coord2 a = 1 →
      (a : (ZMod 2)[X]) ∣ (w l : (ZMod 2)[X]) ∧ (w l : (ZMod 2)[X]) ≠ 0 := by
    intro a ha
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at ha; exact zero_ne_one ha
    have hvmem : (monomialBasis (ZMod 2) 2).equivFun a ∈ Vnz := by
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ ha0 ?_, Finset.mem_univ _⟩
      exact (monomialBasis (ZMod 2) 2).equivFun.injective (by simpa using h0)
    have hwt4 : (Finset.univ.filter fun i : Fin R.terms.card ↦ p i a ≠ 0).card = 4 := by
      have h4 := hall_wt4 _ hvmem
      dsimp only [e] at h4
      rwa [LinearEquiv.symm_apply_apply] at h4
    exact dvd_and_ne_zero_of_weight_eq (ZMod 2) p q w hdecomp ha0 hwt4 (by rw [hl, ha]; decide)
  have h1 : coord2 a₁ = 1 := by
    dsimp only [coord2]; rw [coord_apply_eq]; simp [a₁, mkPoly, pX2]
  have h2 : coord2 a₂ = 1 := by
    dsimp only [coord2]; rw [coord_apply_eq]; simp [a₂, mkPoly, pX2_1, Polynomial.coeff_one]
  have h3 : coord2 a₃ = 1 := by
    dsimp only [coord2]; rw [coord_apply_eq]
    simp [a₃, mkPoly, pX2_X_1, Polynomial.coeff_one, Polynomial.coeff_X]
  obtain ⟨hd1, hw0⟩ := hdvd a₁ h1
  obtain ⟨hd2, _⟩ := hdvd a₂ h2
  obtain ⟨hd3, _⟩ := hdvd a₃ h3
  have hdeg := sum_natDegree_le_of_three_coprime_dvd hw0
    coprime_X2_X21 coprime_X2_X2X1 coprime_X21_X2X1 hd1 hd2 hd3
  have := deg_pX2; have := deg_pX2_1; have := deg_pX2_X_1
  omega

/-- **Exact lower bound `(3, 3) ≥ 9` over `ZMod 2`**. -/
theorem nine_le_tensorRank_polyMul_3_3 :
    9 ≤ tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 3 3) := by
  have hge8 : 8 ≤ tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 3 3) := by
    have hgr := griesmer_le_tensorRank_polyMul 3 3
    have hg44 : griesmerSum (3 + 1) (3 + 1) = 8 := by decide
    omega
  rw [le_tensorRank_iff]
  intro R
  by_contra hlt
  have hge8R : 8 ≤ R.terms.card := hge8.trans (tensorRank_le_card (ZMod 2) R)
  have hcard8 : R.terms.card = 8 := by omega
  obtain ⟨p, q, w, hdecomp⟩ := exists_polyMul_decomp_of_rep (ZMod 2) R
  have : Module.Finite (ZMod 2) (PolySpace (ZMod 2) 3) :=
    Module.Finite.of_basis (monomialBasis (ZMod 2) 3)
  have hfinP : Module.finrank (ZMod 2) (PolySpace (ZMod 2) 3) = 4 := by
    rw [Module.finrank_eq_card_basis (monomialBasis (ZMod 2) 3), Fintype.card_fin]
  have hwt_ge : ∀ a : PolySpace (ZMod 2) 3, a ≠ 0 →
      4 ≤ (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card :=
    fun a ha ↦ weight_ge_of_polyMul_decomp (ZMod 2) p q w hdecomp ha
  -- Step 1: Every `p l` is nonzero (else 7 coordinates contradict `griesmerSum 4 4 = 8`)
  have hall_ne : ∀ l : Fin R.terms.card, p l ≠ 0 := by
    intro l0 h0
    let ι' := {l : Fin R.terms.card // l ≠ l0}
    let f' : ι' → (PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2) := fun l ↦ p l.1
    have hd' : ∀ a : PolySpace (ZMod 2) 3, a ≠ 0 →
        4 ≤ (Finset.univ.filter fun l : ι' ↦ f' l a ≠ 0).card := by
      intro a ha
      have h4 := hwt_ge a ha
      have heq : (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card =
          (Finset.univ.filter fun l : ι' ↦ f' l a ≠ 0).card := by
        refine Finset.card_bij (fun l hl ↦ ⟨l, fun h ↦ by
          subst h; exact (Finset.mem_filter.mp hl).2 (by simp [h0])⟩) ?_ ?_ ?_
        · intro l hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro ⟨l, _⟩ hl
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩
      omega
    have hgr := griesmer_bound 4 4 f' hfinP hd'
    have hcard_ι' : Fintype.card ι' = 7 := by
      have : Fintype.card ι' = (Finset.univ.erase l0).card := by
        rw [Fintype.card_subtype]; congr 1; ext l; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, hcard8]
    have hg44 : griesmerSum 4 4 = 8 := by decide
    omega
  -- Step 2: All 8 functionals `p l` are pairwise distinct
  have hp_inj : Function.Injective p :=
    injective_of_griesmer_ker p hall_ne hwt_ge (by have : griesmerSum 3 4 = 7 := rfl; omega)
  -- Step 3: Puncturing rules out weights 5, 6, 7, so every nonzero vector has weight 4 or 8
  have hwt_4_or_8 : ∀ a : PolySpace (ZMod 2) 3, a ≠ 0 →
      (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card = 4 ∨
      (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card = 8 := by
    intro a ha
    have h4 := hwt_ge a ha
    have hle8 : (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card ≤ 8 := by
      calc (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card
        _ ≤ (Finset.univ : Finset (Fin R.terms.card)).card := Finset.card_filter_le _ _
        _ = 8 := by rw [Finset.card_univ, Fintype.card_fin, hcard8]
    have hpunc0 := puncture_griesmer_bound (k := 3) (d := 4) p hfinP hwt_ge ha
    have hpunc : (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card +
        griesmerSum 3 ((2 * 4 - (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card +
          1) / 2) ≤ 8 := by
      have hcardF : Fintype.card (Fin R.terms.card) = 8 := by rw [Fintype.card_fin, hcard8]
      exact hpunc0.trans (le_of_eq hcardF)
    set w0 := (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card
    have hg32 : griesmerSum 3 2 = 4 := by decide
    have hg31 : griesmerSum 3 1 = 3 := by decide
    have hne5 : w0 ≠ 5 := fun h5 ↦ by rw [h5] at hpunc; norm_num [hg32] at hpunc
    have hne6 : w0 ≠ 6 := fun h6 ↦ by rw [h6] at hpunc; norm_num [hg31] at hpunc
    have hne7 : w0 ≠ 7 := fun h7 ↦ by rw [h7] at hpunc; norm_num [hg31] at hpunc
    omega
  -- Step 4: Double counting shows there is a UNIQUE nonzero vector `aStar` of weight 8
  let e := (monomialBasis (ZMod 2) 3).equivFun.symm
  let Vnz := (Finset.univ : Finset (Fin 4 → ZMod 2)).erase 0
  have hVnz_card : Vnz.card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  let W8 := Vnz.filter fun v ↦
    (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card = 8
  have hdouble :
      (∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card) = 64 := by
    have hswap : (∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card) =
        ∑ l : Fin R.terms.card, (Vnz.filter fun v ↦ p l (e v) ≠ 0).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    have hcol : ∀ l : Fin R.terms.card, (Vnz.filter fun v ↦ p l (e v) ≠ 0).card = 8 := fun l ↦ by
      have hsub : (Vnz.filter fun v ↦ p l (e v) ≠ 0) =
          (Finset.univ.filter fun v : Fin 4 → ZMod 2 ↦ p l (e v) ≠ 0) := by
        ext v
        simp only [Vnz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hv0 ↦ by subst hv0; simp at h, h⟩⟩
      rw [hsub, card_eval_ne_zero_of_ne_zero 3 (hall_ne l)]
      rfl
    simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard8]
    rfl
  have hsum_W8 : (∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card) =
      4 * Vnz.card + 4 * W8.card := by
    let W4 := Vnz.filter fun v ↦
      ¬ (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card = 8
    have hsplit : (∑ v ∈ W8, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card) +
        (∑ v ∈ W4, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card) =
        ∑ v ∈ Vnz, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card :=
      Finset.sum_filter_add_sum_filter_not Vnz _ _
    have hs1 : ∑ v ∈ W8, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card =
        8 * W8.card := by
      calc ∑ v ∈ W8, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card
        _ = ∑ _v ∈ W8, 8 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 8 * W8.card := by rw [Finset.sum_const]; ring
    have hcard_not : W8.card + W4.card = Vnz.card :=
      Finset.card_filter_add_card_filter_not (s := Vnz)
        (p := fun v ↦ (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card = 8)
    have hs2 : ∑ v ∈ W4, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card =
        4 * W4.card := by
      calc ∑ v ∈ W4, (Finset.univ.filter fun l : Fin R.terms.card ↦ p l (e v) ≠ 0).card
        _ = ∑ _v ∈ W4, 4 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hv1 := (Finset.mem_filter.mp hv).1
          have hv2 := (Finset.mem_filter.mp hv).2
          have hv0 : e v ≠ 0 := fun h0 ↦
            (Finset.mem_erase.mp hv1).1 (e.injective (by simpa using h0))
          rcases hwt_4_or_8 (e v) hv0 with h4 | h8
          · exact h4
          · exact absurd h8 hv2
        _ = 4 * W4.card := by rw [Finset.sum_const]; ring
    omega
  have hW8_card : W8.card = 1 := by omega
  obtain ⟨vStar, hvStar_mem⟩ := Finset.card_eq_one.mp hW8_card
  have hvStar_in : vStar ∈ W8 := by rw [hvStar_mem]; exact Finset.mem_singleton_self _
  let aStar : PolySpace (ZMod 2) 3 := e vStar
  have hvStar_ne : vStar ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hvStar_in).1).1
  have haStar_ne : aStar ≠ 0 := fun h0 ↦ hvStar_ne (e.injective (by simpa [aStar] using h0))
  have haStar_wt8 : (Finset.univ.filter fun l : Fin R.terms.card ↦ p l aStar ≠ 0).card = 8 :=
    (Finset.mem_filter.mp hvStar_in).2
  have hall_p_aStar : ∀ l : Fin R.terms.card, p l aStar = 1 := by
    intro l
    have heq_univ : (Finset.univ.filter fun i : Fin R.terms.card ↦ p i aStar ≠ 0) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact le_of_eq (hcard8.trans haStar_wt8.symm))
    have hmem : l ∈ Finset.univ.filter fun i : Fin R.terms.card ↦ p i aStar ≠ 0 := by
      rw [heq_univ]; exact Finset.mem_univ _
    exact (zmod2_ne_zero_iff_eq_one _).mp (Finset.mem_filter.mp hmem).2
  have hwt4_of_ne_aStar : ∀ a : PolySpace (ZMod 2) 3, a ≠ 0 → a ≠ aStar →
      (Finset.univ.filter fun l : Fin R.terms.card ↦ p l a ≠ 0).card = 4 := by
    intro a ha hne
    rcases hwt_4_or_8 a ha with h4 | h8
    · exact h4
    · exfalso
      let v := (monomialBasis (ZMod 2) 3).equivFun a
      have hv_nz : v ∈ Vnz := Finset.mem_erase.mpr
        ⟨fun h0 ↦ ha ((monomialBasis (ZMod 2) 3).equivFun.injective (by simpa [v] using h0)),
          Finset.mem_univ _⟩
      have hev : e v = a := (monomialBasis (ZMod 2) 3).equivFun.symm_apply_apply a
      have hv_W8 : v ∈ W8 := Finset.mem_filter.mpr ⟨hv_nz, by rw [hev]; exact h8⟩
      rw [hvStar_mem, Finset.mem_singleton] at hv_W8
      exact hne (by rw [← hev, hv_W8])
  -- Step 5: `{p_0, ..., p_7}` exhausts ALL 8 functionals satisfying `f aStar = 1`
  have hsurj_eval1 : ∀ f : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2, f aStar = 1 →
      ∃ l : Fin R.terms.card, p l = f := by
    intro f hf
    let H1 := Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ (∑ i, u i * vStar i) = 1
    have hH1_card : H1.card = 8 := card_dot_eq_one 3 hvStar_ne
    let img := Finset.univ.image (fun l : Fin R.terms.card ↦ dualVec 3 (p l))
    have hsub : img ⊆ H1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨l, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := hall_p_aStar l
      rw [show aStar = e vStar from rfl, eval_eq_dot_dualVec] at h1
      simpa only [mul_comm] using h1
    have himg_card : img.card = 8 := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hp_inj (dualVec_injective 3 h)),
        Finset.card_univ, Fintype.card_fin, hcard8]
    have heq_img : img = H1 := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hfmem : dualVec 3 f ∈ img := by
      rw [heq_img]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [show aStar = e vStar from rfl, eval_eq_dot_dualVec] at hf
      simpa only [mul_comm] using hf
    rcases Finset.mem_image.mp hfmem with ⟨l, _, hl⟩
    exact ⟨l, dualVec_injective 3 hl⟩
  have hkill : ∀ (f : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2) (_ : f aStar = 1)
      (a₁ a₂ a₃ : PolySpace (ZMod 2) 3),
      a₁ ≠ aStar → a₂ ≠ aStar → a₃ ≠ aStar →
      f a₁ = 1 → f a₂ = 1 → f a₃ = 1 →
      IsCoprime (a₁ : (ZMod 2)[X]) (a₂ : (ZMod 2)[X]) →
      IsCoprime (a₁ : (ZMod 2)[X]) (a₃ : (ZMod 2)[X]) →
      IsCoprime (a₂ : (ZMod 2)[X]) (a₃ : (ZMod 2)[X]) →
      7 ≤ (a₁ : (ZMod 2)[X]).natDegree + (a₂ : (ZMod 2)[X]).natDegree +
        (a₃ : (ZMod 2)[X]).natDegree → False := by
    intro f hf a₁ a₂ a₃ hne1 hne2 hne3 hf1 hf2 hf3 hc12 hc13 hc23 hdeg7
    obtain ⟨l, hl⟩ := hsurj_eval1 f hf
    have hdvd : ∀ a : PolySpace (ZMod 2) 3, a ≠ aStar → f a = 1 →
        (a : (ZMod 2)[X]) ∣ (w l : (ZMod 2)[X]) ∧ (w l : (ZMod 2)[X]) ≠ 0 := by
      intro a hne hfa
      have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hfa; exact zero_ne_one hfa
      exact dvd_and_ne_zero_of_weight_eq (ZMod 2) p q w hdecomp ha0
        (hwt4_of_ne_aStar a ha0 hne) (by rw [hl, hfa]; decide)
    obtain ⟨hd1, hw0⟩ := hdvd a₁ hne1 hf1
    obtain ⟨hd2, _⟩ := hdvd a₂ hne2 hf2
    obtain ⟨hd3, _⟩ := hdvd a₃ hne3 hf3
    have hle6 := sum_natDegree_le_of_three_coprime_dvd hw0 hc12 hc13 hc23 hd1 hd2 hd3
    omega
  -- Instantiate the 7 test polynomials inside `PolySpace (ZMod 2) 3`
  let r₁ := mkPoly pX2 deg_le_3_of_X2
  let r₂ := mkPoly pX2_1 deg_le_3_of_X21
  let r₃ := mkPoly pX2_X_1 deg_le_3_of_X2X1
  let q₁ := mkPoly pX3 deg_le_3_of_X3
  let q₂ := mkPoly pX3_1 deg_le_3_of_X31
  let q₃ := mkPoly pX3_X_1 deg_le_3_of_X3X1
  let q₄ := mkPoly pX3_X2_1 deg_le_3_of_X3X21
  let coord0 : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 := (monomialBasis (ZMod 2) 3).coord 0
  let coord1 : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 := (monomialBasis (ZMod 2) 3).coord 1
  let coord2 : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 := (monomialBasis (ZMod 2) 3).coord 2
  let coord3 : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 := (monomialBasis (ZMod 2) 3).coord 3
  -- Step 6: 4-case split on the coefficients of `aStar`
  have hne_coeff : ∀ {a b : PolySpace (ZMod 2) 3} (k : ℕ),
      (a : (ZMod 2)[X]).coeff k ≠ (b : (ZMod 2)[X]).coeff k → a ≠ b :=
    fun _ hne h ↦ hne (congrArg (fun x : PolySpace (ZMod 2) 3 ↦ (x : (ZMod 2)[X]).coeff _) h)
  by_cases hc3 : coord3 aStar = 1
  · have hq1_c3 : coord3 q₁ = 1 := by
      dsimp only [coord3]; rw [coord_apply_eq]; simp [q₁, mkPoly, pX3]
    have hq2_c3 : coord3 q₂ = 1 := by
      dsimp only [coord3]; rw [coord_apply_eq]; simp [q₂, mkPoly, pX3_1, Polynomial.coeff_one]
    have hq3_c3 : coord3 q₃ = 1 := by
      dsimp only [coord3]; rw [coord_apply_eq]
      simp [q₃, mkPoly, pX3_X_1, Polynomial.coeff_one, Polynomial.coeff_X]
    have hq4_c3 : coord3 q₄ = 1 := by
      dsimp only [coord3]; rw [coord_apply_eq]; simp [q₄, mkPoly, pX3_X2_1, Polynomial.coeff_one]
    have hq12 : q₁ ≠ q₂ := hne_coeff 0 (by simp [q₁, q₂, mkPoly, pX3, pX3_1])
    have hq13 : q₁ ≠ q₃ := hne_coeff 0 (by simp [q₁, q₃, mkPoly, pX3, pX3_X_1, Polynomial.coeff_X])
    have hq14 : q₁ ≠ q₄ := hne_coeff 0 (by simp [q₁, q₄, mkPoly, pX3, pX3_X2_1])
    have hq23 : q₂ ≠ q₃ := hne_coeff 1
      (by simp [q₂, q₃, mkPoly, pX3_1, pX3_X_1, Polynomial.coeff_one, Polynomial.coeff_X])
    have hq24 : q₂ ≠ q₄ := hne_coeff 2
      (by simp [q₂, q₄, mkPoly, pX3_1, pX3_X2_1, Polynomial.coeff_one])
    have hq34 : q₃ ≠ q₄ := hne_coeff 1
      (by simp [q₃, q₄, mkPoly, pX3_X_1, pX3_X2_1, Polynomial.coeff_one, Polynomial.coeff_X])
    by_cases h1 : aStar = q₁
    · exact hkill coord3 hc3 q₂ q₃ q₄ (h1 ▸ hq12.symm) (h1 ▸ hq13.symm) (h1 ▸ hq14.symm)
        hq2_c3 hq3_c3 hq4_c3 coprime_X31_X3X1 coprime_X31_X3X21 coprime_X3X1_X3X21
        (by have := deg_pX3_1; have := deg_pX3_X_1; have := deg_pX3_X2_1
            dsimp [q₂, q₃, q₄, mkPoly]; omega)
    · by_cases h2 : aStar = q₂
      · exact hkill coord3 hc3 q₁ q₃ q₄ (h2 ▸ hq12) (h2 ▸ hq23.symm) (h2 ▸ hq24.symm)
          hq1_c3 hq3_c3 hq4_c3 coprime_X3_X3X1 coprime_X3_X3X21 coprime_X3X1_X3X21
          (by have := deg_pX3; have := deg_pX3_X_1; have := deg_pX3_X2_1
              dsimp [q₁, q₃, q₄, mkPoly]; omega)
      · by_cases h3 : aStar = q₃
        · exact hkill coord3 hc3 q₁ q₂ q₄ (h3 ▸ hq13) (h3 ▸ hq23) (h3 ▸ hq34.symm)
            hq1_c3 hq2_c3 hq4_c3 coprime_X3_X31 coprime_X3_X3X21 coprime_X31_X3X21
            (by have := deg_pX3; have := deg_pX3_1; have := deg_pX3_X2_1
                dsimp [q₁, q₂, q₄, mkPoly]; omega)
        · exact hkill coord3 hc3 q₁ q₂ q₃ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)
            hq1_c3 hq2_c3 hq3_c3 coprime_X3_X31 coprime_X3_X3X1 coprime_X31_X3X1
            (by have := deg_pX3; have := deg_pX3_1; have := deg_pX3_X_1
                dsimp [q₁, q₂, q₃, mkPoly]; omega)
  · have hc3_0 : coord3 aStar = 0 := zmod2_eq_zero_of_ne_one hc3
    have hq4_ne : q₄ ≠ aStar := fun h ↦ by
      have h1 : coord3 q₄ = 1 := by
        dsimp only [coord3]; rw [coord_apply_eq]; simp [q₄, mkPoly, pX3_X2_1, Polynomial.coeff_one]
      rw [h, hc3_0] at h1; exact zero_ne_one h1
    by_cases hc2 : coord2 aStar = 1
    · have hr1_c2 : coord2 r₁ = 1 := by
        dsimp only [coord2]; rw [coord_apply_eq]; simp [r₁, mkPoly, pX2]
      have hr2_c2 : coord2 r₂ = 1 := by
        dsimp only [coord2]; rw [coord_apply_eq]; simp [r₂, mkPoly, pX2_1, Polynomial.coeff_one]
      have hr3_c2 : coord2 r₃ = 1 := by
        dsimp only [coord2]; rw [coord_apply_eq]
        simp [r₃, mkPoly, pX2_X_1, Polynomial.coeff_one, Polynomial.coeff_X]
      have hq4_c2 : coord2 q₄ = 1 := by
        dsimp only [coord2]; rw [coord_apply_eq]; simp [q₄, mkPoly, pX3_X2_1, Polynomial.coeff_one]
      have hr12 : r₁ ≠ r₂ := hne_coeff 0 (by simp [r₁, r₂, mkPoly, pX2, pX2_1])
      have hr13 : r₁ ≠ r₃ :=
        hne_coeff 0 (by simp [r₁, r₃, mkPoly, pX2, pX2_X_1, Polynomial.coeff_X])
      have hr23 : r₂ ≠ r₃ := hne_coeff 1
        (by simp [r₂, r₃, mkPoly, pX2_1, pX2_X_1, Polynomial.coeff_one, Polynomial.coeff_X])
      by_cases h1 : aStar = r₁
      · exact hkill coord2 hc2 r₂ r₃ q₄ (h1 ▸ hr12.symm) (h1 ▸ hr13.symm) hq4_ne
          hr2_c2 hr3_c2 hq4_c2 coprime_X21_X2X1 coprime_X21_X3X21 coprime_X2X1_X3X21
          (by have := deg_pX2_1; have := deg_pX2_X_1; have := deg_pX3_X2_1
              dsimp [r₂, r₃, q₄, mkPoly]; omega)
      · by_cases h2 : aStar = r₂
        · exact hkill coord2 hc2 r₁ r₃ q₄ (h2 ▸ hr12) (h2 ▸ hr23.symm) hq4_ne
            hr1_c2 hr3_c2 hq4_c2 coprime_X2_X2X1 coprime_X2_X3X21 coprime_X2X1_X3X21
            (by have := deg_pX2; have := deg_pX2_X_1; have := deg_pX3_X2_1
                dsimp [r₁, r₃, q₄, mkPoly]; omega)
        · exact hkill coord2 hc2 r₁ r₂ q₄ (Ne.symm h1) (Ne.symm h2) hq4_ne
            hr1_c2 hr2_c2 hq4_c2 coprime_X2_X21 coprime_X2_X3X21 coprime_X21_X3X21
            (by have := deg_pX2; have := deg_pX2_1; have := deg_pX3_X2_1
                dsimp [r₁, r₂, q₄, mkPoly]; omega)
    · have hc2_0 : coord2 aStar = 0 := zmod2_eq_zero_of_ne_one hc2
      have hq3_ne : q₃ ≠ aStar := fun h ↦ by
        have h1 : coord3 q₃ = 1 := by
          dsimp only [coord3]; rw [coord_apply_eq]
          simp [q₃, mkPoly, pX3_X_1, Polynomial.coeff_one, Polynomial.coeff_X]
        rw [h, hc3_0] at h1; exact zero_ne_one h1
      have hr3_ne : r₃ ≠ aStar := fun h ↦ by
        have h1 : coord2 r₃ = 1 := by
          dsimp only [coord2]; rw [coord_apply_eq]
          simp [r₃, mkPoly, pX2_X_1, Polynomial.coeff_one, Polynomial.coeff_X]
        rw [h, hc2_0] at h1; exact zero_ne_one h1
      have hr1_ne : r₁ ≠ aStar := fun h ↦ by
        have h1 : coord2 r₁ = 1 := by
          dsimp only [coord2]; rw [coord_apply_eq]; simp [r₁, mkPoly, pX2]
        rw [h, hc2_0] at h1; exact zero_ne_one h1
      by_cases hc0 : coord0 aStar = 1
      · have hq3_c0 : coord0 q₃ = 1 := by
          dsimp only [coord0]; rw [coord_apply_eq]; simp [q₃, mkPoly, pX3_X_1, Polynomial.coeff_X]
        have hq4_c0 : coord0 q₄ = 1 := by
          dsimp only [coord0]; rw [coord_apply_eq]; simp [q₄, mkPoly, pX3_X2_1]
        have hr3_c0 : coord0 r₃ = 1 := by
          dsimp only [coord0]; rw [coord_apply_eq]; simp [r₃, mkPoly, pX2_X_1, Polynomial.coeff_X]
        exact hkill coord0 hc0 q₃ q₄ r₃ hq3_ne hq4_ne hr3_ne hq3_c0 hq4_c0 hr3_c0
          coprime_X3X1_X3X21 coprime_X2X1_X3X1.symm coprime_X2X1_X3X21.symm
          (by have := deg_pX3_X_1; have := deg_pX3_X2_1; have := deg_pX2_X_1
              dsimp [q₃, q₄, r₃, mkPoly]; omega)
      · have hc0_0 : coord0 aStar = 0 := zmod2_eq_zero_of_ne_one hc0
        have hc1 : coord1 aStar = 1 := by
          rcases zmod2_eq_zero_or_one (coord1 aStar) with h0 | h1
          · exfalso
            apply haStar_ne
            apply (monomialBasis (ZMod 2) 3).repr.injective
            ext i
            fin_cases i
            · simpa [coord0] using hc0_0
            · simpa [coord1] using h0
            · simpa [coord2] using hc2_0
            · simpa [coord3] using hc3_0
          · exact h1
        let f12 : PolySpace (ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 := coord1 + coord2
        have hf12_star : f12 aStar = 1 := by simp [f12, hc1, hc2_0]
        have hq3_f12 : f12 q₃ = 1 := by
          simp only [f12, LinearMap.add_apply, coord1, coord2, coord_apply_eq]
          simp [q₃, mkPoly, pX3_X_1, Polynomial.coeff_one, Polynomial.coeff_X]
        have hq4_f12 : f12 q₄ = 1 := by
          simp only [f12, LinearMap.add_apply, coord1, coord2, coord_apply_eq]
          simp [q₄, mkPoly, pX3_X2_1, Polynomial.coeff_one]
        have hr1_f12 : f12 r₁ = 1 := by
          simp only [f12, LinearMap.add_apply, coord1, coord2, coord_apply_eq]
          simp [r₁, mkPoly, pX2]
        exact hkill f12 hf12_star q₃ q₄ r₁ hq3_ne hq4_ne hr1_ne hq3_f12 hq4_f12 hr1_f12
          coprime_X3X1_X3X21 coprime_X2_X3X1.symm coprime_X2_X3X21.symm
          (by have := deg_pX3_X_1; have := deg_pX3_X2_1; have := deg_pX2
              dsimp [q₃, q₄, r₁, mkPoly]; omega)

end BinaryObstructions

/-! ### 4. Exact Ranks Over `ZMod 2` and Theorem 4 -/

section Theorem4

private theorem rank_eq_of_path_and_lower {n m f r k : ℕ}
    {R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) n m)}
    (_hp : FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) n m) R f r)
    (hcard : R.terms.card = k)
    (hlow : k ≤ tensorRank (ZMod 2) (polyMulTensor (ZMod 2) n m)) :
    tensorRank (ZMod 2) (polyMulTensor (ZMod 2) n m) = k :=
  le_antisymm (hcard ▸ tensorRank_le_card (ZMod 2) R) hlow

private theorem deg_one_swapped_path (m : ℕ) :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 1 m)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) 1 m) R f r ∧
      R.terms.card = (3 * (m + 1) + 1) / 2 := by
  obtain ⟨R0, f, r, hp0, hc0⟩ := theorem_small_fields_deg_one (ZMod 2) m
  rw [ceil_three_halves_eq] at hc0
  obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_swap_exists (ZMod 2) hp0
  exact ⟨R, f, r, hp, hc.trans hc0⟩

/-- Exact tensor rank over `ZMod 2` for `(1, 1)` is `3`. -/
theorem tensorRank_zmod2_1_1 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 1 1) = 3 := by
  obtain ⟨R, hp, hc⟩ := karatsuba_11_path (ZMod 2)
  exact rank_eq_of_path_and_lower hp hc
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 1 1)

/-- Exact tensor rank over `ZMod 2` for `(1, 2)` is `5`. -/
theorem tensorRank_zmod2_1_2 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 1 2) = 5 := by
  obtain ⟨R, _, _, hp, hc⟩ := deg_one_swapped_path 2
  exact rank_eq_of_path_and_lower hp (by simpa using hc)
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 1 2)

/-- Exact tensor rank over `ZMod 2` for `(1, 3)` is `6`. -/
theorem tensorRank_zmod2_1_3 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 1 3) = 6 := by
  obtain ⟨R, _, _, hp, hc⟩ := deg_one_swapped_path 3
  exact rank_eq_of_path_and_lower hp (by simpa using hc)
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 1 3)

/-- Exact tensor rank over `ZMod 2` for `(1, 4)` is `8`. -/
theorem tensorRank_zmod2_1_4 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 1 4) = 8 := by
  obtain ⟨R, _, _, hp, hc⟩ := deg_one_swapped_path 4
  exact rank_eq_of_path_and_lower hp (by simpa using hc)
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 1 4)

/-- Exact tensor rank over `ZMod 2` for `(1, 5)` is `9`. -/
theorem tensorRank_zmod2_1_5 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 1 5) = 9 := by
  obtain ⟨R, _, _, hp, hc⟩ := deg_one_swapped_path 5
  exact rank_eq_of_path_and_lower hp (by simpa using hc)
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 1 5)

/-- Exact tensor rank over `ZMod 2` for `(2, 2)` is `6`. -/
theorem tensorRank_zmod2_2_2 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 2 2) = 6 := by
  obtain ⟨R, hp, hc⟩ := karatsuba_22_path (ZMod 2)
  exact rank_eq_of_path_and_lower hp hc
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 2 2)

/-- Exact tensor rank over `ZMod 2` for `(2, 3)` is `8`. -/
theorem tensorRank_zmod2_2_3 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 2 3) = 8 := by
  obtain ⟨R0, _, _, hp0, hc0⟩ := zmod2_path_32
  obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_swap_exists (ZMod 2) hp0
  exact rank_eq_of_path_and_lower hp (hc.trans hc0) eight_le_tensorRank_polyMul_2_3

/-- Exact tensor rank over `ZMod 2` for `(2, 4)` is `10`. -/
theorem tensorRank_zmod2_2_4 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 2 4) = 10 := by
  obtain ⟨R0, _, _, hp0, hc0⟩ := zmod2_path_42
  obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_swap_exists (ZMod 2) hp0
  exact rank_eq_of_path_and_lower hp (hc.trans hc0)
    (by simpa [griesmerSum] using griesmer_le_tensorRank_polyMul 2 4)

/-- Exact tensor rank over `ZMod 2` for `(3, 3)` is `9`. -/
theorem tensorRank_zmod2_3_3 : tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 3 3) = 9 := by
  obtain ⟨R, hp, hc⟩ := karatsuba_33_path (ZMod 2)
  exact rank_eq_of_path_and_lower hp hc nine_le_tensorRank_polyMul_3_3

/-- **Theorem 4** (`main.tex:839-846`): for `K = ZMod 2`, the flip graph for the polynomial
multiplication tensor has a path from the standard representation to a representation of minimal
rank for every `(n, m) ∈ {(1,1), (1,2), (1,3), (1,4), (1,5), (2,2), (2,3), (2,4), (3,3)}`. -/
theorem theorem_minimal_rank_zmod2 :
    ∀ p ∈ ({(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 3)} :
        Finset (ℕ × ℕ)),
      ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) p.1 p.2)) (f r : ℕ),
        FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) p.1 p.2) R f r ∧
        R.terms.card = tensorRank (ZMod 2) (polyMulTensor (ZMod 2) p.1 p.2) := by
  intro ⟨n, m⟩ hp
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨R, hp, hc⟩ := karatsuba_11_path (ZMod 2)
    exact ⟨R, 2, 1, hp, hc.trans tensorRank_zmod2_1_1.symm⟩
  · obtain ⟨R, f, r, hp, hc⟩ := deg_one_swapped_path 2
    exact ⟨R, f, r, hp, by rw [tensorRank_zmod2_1_2]; simpa using hc⟩
  · obtain ⟨R, f, r, hp, hc⟩ := deg_one_swapped_path 3
    exact ⟨R, f, r, hp, by rw [tensorRank_zmod2_1_3]; simpa using hc⟩
  · obtain ⟨R, f, r, hp, hc⟩ := deg_one_swapped_path 4
    exact ⟨R, f, r, hp, by rw [tensorRank_zmod2_1_4]; simpa using hc⟩
  · obtain ⟨R, f, r, hp, hc⟩ := deg_one_swapped_path 5
    exact ⟨R, f, r, hp, by rw [tensorRank_zmod2_1_5]; simpa using hc⟩
  · obtain ⟨R, hp, hc⟩ := karatsuba_22_path (ZMod 2)
    exact ⟨R, 6, 3, hp, hc.trans tensorRank_zmod2_2_2.symm⟩
  · obtain ⟨R0, f, r, hp0, hc0⟩ := zmod2_path_32
    obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_swap_exists (ZMod 2) hp0
    exact ⟨R, f, r, hp, (hc.trans hc0).trans tensorRank_zmod2_2_3.symm⟩
  · obtain ⟨R0, f, r, hp0, hc0⟩ := zmod2_path_42
    obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_swap_exists (ZMod 2) hp0
    exact ⟨R, f, r, hp, (hc.trans hc0).trans tensorRank_zmod2_2_4.symm⟩
  · obtain ⟨R, hp, hc⟩ := karatsuba_33_path (ZMod 2)
    exact ⟨R, 14, 7, hp, hc.trans tensorRank_zmod2_3_3.symm⟩

end Theorem4

/-! ### 5. Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-degenerate instantiation confirming joint satisfiability of the hypotheses of
Theorem 2 (over `ℚ`, `(n, m) = (2, 2)`), Theorem 3 (over `ZMod 2`, `ZMod 3`, and `ℚ`), and
Theorem 4 (over `ZMod 2`, `(2, 3)` and `(3, 3)`). -/
theorem nonvacuity_main_theorems :
    (∃ (x : Fin 5 → ℚ) (hx : Function.Injective x) (f : ℕ),
      f ≤ 2 * 2 * (2 * 2 + 2 * 2 + 1) + 2 * 3 + 2 * 3 ∧
      FlipPath ℚ (stdPolyMulRep ℚ 2 2) (toomCookPolyMulRep ℚ 2 2 x hx) f 4 ∧
      tensorRank ℚ (polyMulTensor ℚ 2 2) = 5) ∧
    (∃ (R : TensorRep (ZMod 3) (polyMulTensor (ZMod 3) 5 2)) (f r : ℕ),
      FlipPath (ZMod 3) (stdPolyMulRep (ZMod 3) 5 2) R f r ∧ R.terms.card = 11) ∧
    (tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 2 3) = 8 ∧
      tensorRank (ZMod 2) (polyMulTensor (ZMod 2) 3 3) = 9) := by
  refine ⟨?_, ?_, tensorRank_zmod2_2_3, tensorRank_zmod2_3_3⟩
  · let x : Fin 5 → ℚ := fun i ↦ (i.val : ℚ)
    have hx : Function.Injective x := fun a b hab ↦
      Fin.ext (by exact_mod_cast (show (a.val : ℚ) = (b.val : ℚ) from hab))
    obtain ⟨f, hf, hp⟩ := theorem_main_repaired ℚ 2 2 x hx
    exact ⟨x, hx, f, hf, hp, tensorRank_polyMulTensor_eq ℚ 2 2 x hx⟩
  · exact theorem_small_fields_deg_two (ZMod 3) (n := 5) le_rfl

end NonVacuity

end Papers.arxiv_2502_06264

end
