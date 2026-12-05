module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor Rank, Asymptotic Rank, Tensor Exponents, and Limit Exponent

This module builds the foundational rank, asymptotic rank, and tensor exponent theory over
coordinate tensors `Cslib.Tensor`, and proves Lemma 19 (existence of the limit exponent
`lim_{d → ∞} σ(d) = sup_{d ≥ 1} σ(d)`).
-/

public section

namespace Papers.lipics_itcs_2025_64

open Cslib Cslib.Tensor Filter Finset Matrix
open scoped Topology

/-! ### Coordinate tensor rank -/

section TensorRank

variable {R X Y Z X' Y' Z' : Type*}

/-- The tensor rank `R(T)` of an order-three coordinate tensor `T`: the least `r : ℕ` such that
`T` is a restriction of `unit r` (equivalently, a sum of `r` rank-one tensors). -/
noncomputable def tensorRank [CommSemiring R] (T : Tensor R X Y Z) : ℕ :=
  sInf {r : ℕ | Tensor.Rank r T}

/-- Every finite coordinate tensor has finite rank bounded by `|X| * |Y|`. -/
private theorem rank_card_mul [CommSemiring R] [Fintype X] [Fintype Y] (T : Tensor R X Y Z) :
    Tensor.Rank (Fintype.card X * Fintype.card Y) T :=
  Tensor.rank_of_factors_left_mid id id T

/-- The set of rank bounds of a finite tensor is nonempty. -/
theorem nonempty_rank_set [CommSemiring R] [Finite X] [Finite Y] (T : Tensor R X Y Z) :
    {r : ℕ | Tensor.Rank r T}.Nonempty := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact ⟨Fintype.card X * Fintype.card Y, rank_card_mul T⟩

/-- `T` has rank at most `tensorRank T`. -/
theorem rank_tensorRank [CommSemiring R] [Finite X] [Finite Y] (T : Tensor R X Y Z) :
    Tensor.Rank (tensorRank T) T :=
  Nat.sInf_mem (nonempty_rank_set T)

/-- `tensorRank T ≤ r` if and only if `Tensor.Rank r T`. -/
theorem tensorRank_le_iff [CommSemiring R] [Finite X] [Finite Y] {T : Tensor R X Y Z} {r : ℕ} :
    tensorRank T ≤ r ↔ Tensor.Rank r T :=
  ⟨fun h => (rank_tensorRank T).mono h, fun h => Nat.sInf_le h⟩

/-- Any rank witness gives an upper bound on `tensorRank`. -/
theorem tensorRank_le_of_rank [CommSemiring R] {T : Tensor R X Y Z} {r : ℕ}
    (h : Tensor.Rank r T) : tensorRank T ≤ r :=
  Nat.sInf_le h

/-- Trivial upper bound `R(T) ≤ |X| * |Y|`. -/
theorem tensorRank_le_mul_card [CommSemiring R] [Fintype X] [Fintype Y] (T : Tensor R X Y Z) :
    tensorRank T ≤ Fintype.card X * Fintype.card Y :=
  tensorRank_le_of_rank (rank_card_mul T)

/-- Trivial quadratic upper bound `R(T) ≤ d ^ 2` for `T ∈ F^{d × d × d}`. -/
theorem tensorRank_le_sq [CommSemiring R] {d : ℕ} (T : Tensor R (Fin d) (Fin d) (Fin d)) :
    tensorRank T ≤ d ^ 2 := by
  simpa [sq] using tensorRank_le_mul_card T

/-- The zero tensor has rank `0`. -/
@[simp]
theorem tensorRank_zero [CommSemiring R] : tensorRank (0 : Tensor R X Y Z) = 0 := by
  refine Nat.eq_zero_of_le_zero (tensorRank_le_of_rank ?_)
  refine ⟨0, 0, 0, ?_⟩
  funext x y z
  simp [Tensor.restrict_unit]

/-- A tensor of rank `0` is identically zero. -/
theorem eq_zero_of_rank_zero [CommSemiring R] {T : Tensor R X Y Z} (h : Tensor.Rank 0 T) :
    T = 0 := by
  obtain ⟨α, β, γ, rfl⟩ := h
  funext x y z
  simp [Tensor.restrict_unit]

/-- Every nonzero tensor has rank at least `1`. -/
theorem one_le_tensorRank_of_ne_zero [CommSemiring R] [Finite X] [Finite Y]
    {T : Tensor R X Y Z} (hT : T ≠ 0) : 1 ≤ tensorRank T := by
  by_contra h
  have h0 : tensorRank T = 0 := by omega
  have hr : Tensor.Rank 0 T := h0 ▸ rank_tensorRank T
  exact hT (eq_zero_of_rank_zero hr)

/-- Tensor rank is monotone under restrictions. -/
theorem tensorRank_le_of_isRestriction [CommSemiring R] [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'} (h : Tensor.IsRestriction T S) :
    tensorRank T ≤ tensorRank S :=
  tensorRank_le_of_rank ((rank_tensorRank S).of_isRestriction h)

/-- Tensor rank is invariant under reindexing by equivalences. -/
theorem tensorRank_reindex [CommSemiring R] [Finite X] [Finite Y] [Finite Z]
    [Finite X'] [Finite Y'] [Finite Z'] (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z')
    (T : Tensor R X Y Z) : tensorRank (Tensor.reindex e₁ e₂ e₃ T) = tensorRank T := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  have := Fintype.ofFinite X'; have := Fintype.ofFinite Y'; have := Fintype.ofFinite Z'
  apply le_antisymm
  · exact tensorRank_le_of_isRestriction (Tensor.isRestriction_reindex e₁ e₂ e₃ T)
  · have h := Tensor.isRestriction_reindex e₁.symm e₂.symm e₃.symm (Tensor.reindex e₁ e₂ e₃ T)
    rw [Tensor.reindex_symm_reindex] at h
    exact tensorRank_le_of_isRestriction h

/-- Scaling a tensor does not increase its rank. -/
theorem tensorRank_smul_le [CommSemiring R] [Finite X] [Finite Y]
    (c : R) (T : Tensor R X Y Z) : tensorRank (c • T) ≤ tensorRank T := by
  obtain ⟨α, β, γ, h⟩ := rank_tensorRank T
  refine tensorRank_le_of_rank ⟨α, β, c • γ, ?_⟩
  funext x y z
  have hxyz := congrFun (congrFun (congrFun h x) y) z
  simp only [Tensor.restrict_unit, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] at hxyz ⊢
  rw [← hxyz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Scaling by a nonzero field element preserves tensor rank. -/
theorem tensorRank_smul [Field R] [Finite X] [Finite Y]
    {c : R} (hc : c ≠ 0) (T : Tensor R X Y Z) : tensorRank (c • T) = tensorRank T := by
  apply le_antisymm (tensorRank_smul_le c T)
  have h := tensorRank_smul_le c⁻¹ (c • T)
  rwa [inv_smul_smul₀ hc] at h

/-- Rank of a sum is at most the sum of ranks. -/
theorem rank_add [CommSemiring R] {r₁ r₂ : ℕ} {S T : Tensor R X Y Z}
    (hS : Tensor.Rank r₁ S) (hT : Tensor.Rank r₂ T) :
    Tensor.Rank (r₁ + r₂) (S + T) := by
  obtain ⟨α₁, β₁, γ₁, h₁⟩ := hS
  obtain ⟨α₂, β₂, γ₂, h₂⟩ := hT
  refine ⟨Matrix.of fun k x => Fin.addCases (fun i => α₁ i x) (fun j => α₂ j x) k,
    Matrix.of fun k y => Fin.addCases (fun i => β₁ i y) (fun j => β₂ j y) k,
    Matrix.of fun z k => Fin.addCases (fun i => γ₁ z i) (fun j => γ₂ z j) k, ?_⟩
  funext x y z
  rw [Tensor.restrict_unit, Fin.sum_univ_add]
  simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Pi.add_apply, ← h₁, ← h₂,
    Tensor.restrict_unit]

/-- Tensor rank is subadditive. -/
theorem tensorRank_add_le [CommSemiring R] [Finite X] [Finite Y]
    (S T : Tensor R X Y Z) : tensorRank (S + T) ≤ tensorRank S + tensorRank T :=
  tensorRank_le_of_rank (rank_add (rank_tensorRank S) (rank_tensorRank T))

/-- Tensor rank of a finite sum is at most the sum of ranks. -/
theorem tensorRank_sum_le [CommSemiring R] [Finite X] [Finite Y] {ι : Type*} (s : Finset ι)
    (T : ι → Tensor R X Y Z) : tensorRank (∑ i ∈ s, T i) ≤ ∑ i ∈ s, tensorRank (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tensorRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Tensor rank is submultiplicative under tensor products. -/
theorem tensorRank_tprod_le [CommSemiring R] [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (S : Tensor R X Y Z) (T : Tensor R X' Y' Z') :
    tensorRank (Tensor.tprod S T) ≤ tensorRank S * tensorRank T :=
  tensorRank_le_of_rank ((rank_tensorRank S).tprod (rank_tensorRank T))

/-- Tensor rank of a finite tensor product is at most the product of ranks. -/
theorem tensorRank_tprodPi_le [CommSemiring R] [Finite X] [Finite Y] {ι : Type*} [Fintype ι]
    (T : ι → Tensor R X Y Z) :
    tensorRank (Tensor.tprodPi T) ≤ ∏ i, tensorRank (T i) :=
  tensorRank_le_of_rank (Tensor.Rank.tprodPi fun i => rank_tensorRank (T i))

/-- Tensor rank of a tensor power is at most the power of the rank. -/
theorem tensorRank_tpow_le [CommSemiring R] [Finite X] [Finite Y]
    (d : ℕ) (T : Tensor R X Y Z) :
    tensorRank (Tensor.tpow d T) ≤ tensorRank T ^ d :=
  tensorRank_le_of_rank ((rank_tensorRank T).tpow d)

/-- Rank of a direct sum is at most the sum of ranks of the summands. -/
theorem rank_dsum [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Tensor R X Y Z} {r : ι → ℕ} (h : ∀ i, Tensor.Rank (r i) (G i)) :
    Tensor.Rank (∑ i, r i) (Tensor.dsum G) := by
  classical
  choose α β γ hαβγ using h
  let e : (Σ i : ι, Fin (r i)) ≃ Fin (∑ i, r i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  refine ⟨Matrix.of fun k p =>
      if h1 : (e.symm k).1 = p.1 then α p.1 (h1 ▸ (e.symm k).2) p.2 else 0,
    Matrix.of fun k p =>
      if h1 : (e.symm k).1 = p.1 then β p.1 (h1 ▸ (e.symm k).2) p.2 else 0,
    Matrix.of fun p k =>
      if h1 : (e.symm k).1 = p.1 then γ p.1 p.2 (h1 ▸ (e.symm k).2) else 0,
    ?_⟩
  funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩
  rw [Tensor.restrict_unit]
  refine (Fintype.sum_equiv e.symm _ (fun s : Σ i : ι, Fin (r i) =>
    (if h1 : s.1 = i₁ then α i₁ (h1 ▸ s.2) x else 0) *
    (if h2 : s.1 = i₂ then β i₂ (h2 ▸ s.2) y else 0) *
    (if h3 : s.1 = i₃ then γ i₃ z (h3 ▸ s.2) else 0)) fun _ => rfl).trans ?_
  rw [Fintype.sum_sigma, Tensor.dsum_apply]
  split_ifs with h123
  · obtain ⟨rfl, rfl⟩ := h123
    rw [Fintype.sum_eq_single i₁ (fun j hj => Finset.sum_eq_zero fun _ _ => by simp [hj])]
    simp only [↓reduceDIte, ← hαβγ i₁, Tensor.restrict_unit]
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : j = i₁
    · subst h1
      by_cases h2 : j = i₂
      · subst h2
        have h3 : j ≠ i₃ := fun h => h123 ⟨rfl, h⟩
        simp [h3]
      · simp [h2]
    · simp [h1]

/-- Tensor rank of a direct sum is at most the sum of ranks of the summands. -/
theorem tensorRank_dsum_le [CommSemiring R] [Finite X] [Finite Y] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (G : ι → Tensor R X Y Z) :
    tensorRank (Tensor.dsum G) ≤ ∑ i, tensorRank (G i) :=
  tensorRank_le_of_rank (rank_dsum fun i => rank_tensorRank (G i))

/-- Each summand of a direct sum is a restriction of the direct sum. -/
theorem isRestriction_of_dsum [CommSemiring R] [Fintype X] [Fintype Y] [Fintype Z]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → Tensor R X Y Z) (i : ι) :
    Tensor.IsRestriction (G i) (Tensor.dsum G) := by
  classical
  refine ⟨Tensor.incl (i, ·), Tensor.incl (i, ·), (Tensor.incl (i, ·))ᵀ, ?_⟩
  funext x y z
  simp [Tensor.restrict_incl]

/-- Tensor rank of each summand is at most the tensor rank of the direct sum. -/
theorem tensorRank_le_dsum [CommSemiring R] [Finite X] [Finite Y] [Finite Z]
    {ι : Type*} [Finite ι] [DecidableEq ι] (G : ι → Tensor R X Y Z) (i : ι) :
    tensorRank (G i) ≤ tensorRank (Tensor.dsum G) := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  have := Fintype.ofFinite ι
  exact tensorRank_le_of_isRestriction (isRestriction_of_dsum G i)

/-- Tensor rank of the unit tensor `⟨n⟩` over a field is `n`. -/
theorem tensorRank_unit {F : Type*} [Field F] (n : ℕ) :
    tensorRank (Tensor.unit n : Tensor F (Fin n) (Fin n) (Fin n)) = n := by
  apply le_antisymm (tensorRank_le_of_rank (Tensor.IsRestriction.refl _))
  set r := tensorRank (Tensor.unit n : Tensor F (Fin n) (Fin n) (Fin n))
  obtain ⟨α, β, γ, h⟩ := rank_tensorRank (Tensor.unit n : Tensor F (Fin n) (Fin n) (Fin n))
  let A : Matrix (Fin n) (Fin r) F := Matrix.of fun i t => α t i
  let B : Matrix (Fin r) (Fin n) F := Matrix.of fun t j => β t j * γ j t
  have hAB : A * B = 1 := by
    ext i j
    have hij := congrFun (congrFun (congrFun h i) j) j
    simp only [Tensor.restrict_unit, Tensor.unit_apply, and_true] at hij
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, mul_assoc] using hij
  have hsurj : Function.Surjective (Matrix.mulVecLin A) := by
    intro v
    refine ⟨B.mulVec v, ?_⟩
    simp [Matrix.mulVec_mulVec, hAB]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

/-- Tensor rank of the matrix multiplication tensor `mm n n n` over a field is at least `n ^ 2`. -/
theorem sq_le_tensorRank_mm {F : Type*} [Field F] (n : ℕ) :
    n ^ 2 ≤ tensorRank (Tensor.mm n n n : Tensor F _ _ _) := by
  set r := tensorRank (Tensor.mm n n n : Tensor F _ _ _)
  obtain ⟨α, β, γ, h⟩ := rank_tensorRank (Tensor.mm n n n : Tensor F _ _ _)
  let A : Matrix (Fin n × Fin n) (Fin r) F := Matrix.of fun p t => α t p
  let B : Matrix (Fin r) (Fin n × Fin n) F :=
    Matrix.of fun t q => (∑ m : Fin n, β t (m, m)) * γ q t
  have hAB : A * B = 1 := by
    ext ⟨i, j⟩ ⟨i', k'⟩
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ t : Fin r, α t (i, j) * ((∑ m : Fin n, β t (m, m)) * γ (i', k') t) =
        ∑ m : Fin n, ∑ t : Fin r, α t (i, j) * β t (m, m) * γ (i', k') t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]
    have hterm : ∀ m : Fin n,
        ∑ t : Fin r, α t (i, j) * β t (m, m) * γ (i', k') t =
          (if i = i' ∧ j = m ∧ m = k' then (1 : F) else 0) := fun m => by
      have hm := congrFun (congrFun (congrFun h (i, j)) (m, m)) (i', k')
      simpa only [Tensor.restrict_unit, Tensor.mm_apply] using hm
    simp_rw [hterm]
    by_cases hEq : (i, j) = (i', k')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [ite_eq_left rfl, Fintype.sum_eq_single j (fun m hm => by simp [hm.symm])]
      simp
    · rw [ite_eq_right hEq]
      refine Finset.sum_eq_zero fun m _ => ?_
      refine ite_eq_right ?_
      rintro ⟨rfl, rfl, rfl⟩
      exact hEq rfl
  have hsurj : Function.Surjective (Matrix.mulVecLin A) := by
    intro v
    refine ⟨B.mulVec v, ?_⟩
    simp [Matrix.mulVec_mulVec, hAB]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_fintype_fun_eq_card, sq] using hle

/-- Zero-padding a tensor on `Fin m` into `Fin n` (for `m ≤ n`). -/
def padTensor [Zero R] {m n : ℕ} (_h : m ≤ n) (T : Tensor R (Fin m) (Fin m) (Fin m)) :
    Tensor R (Fin n) (Fin n) (Fin n) :=
  fun i j k => if hi : i.val < m then
    if hj : j.val < m then
      if hk : k.val < m then T ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ else 0
    else 0
  else 0

/-- `T` is a restriction of `padTensor h T`. -/
theorem isRestriction_self_padTensor [CommSemiring R] {m n : ℕ} (h : m ≤ n)
    (T : Tensor R (Fin m) (Fin m) (Fin m)) :
    Tensor.IsRestriction T (padTensor h T) := by
  refine ⟨Tensor.incl (Fin.castLE h), Tensor.incl (Fin.castLE h),
    (Tensor.incl (Fin.castLE h))ᵀ, ?_⟩
  funext i j k
  simp [Tensor.restrict_incl, padTensor, i.isLt, j.isLt, k.isLt]

/-- `padTensor h T` is a restriction of `T`. -/
theorem isRestriction_padTensor_self [CommSemiring R] {m n : ℕ} (h : m ≤ n)
    (T : Tensor R (Fin m) (Fin m) (Fin m)) :
    Tensor.IsRestriction (padTensor h T) T := by
  let P : Matrix (Fin m) (Fin n) R := Matrix.of fun a b => if a.val = b.val then 1 else 0
  refine ⟨P, P, Pᵀ, ?_⟩
  funext i j k
  simp only [Tensor.restrict, P, Matrix.of_apply, Matrix.transpose_apply, padTensor]
  split_ifs with hi hj hk
  · rw [Fintype.sum_eq_single ⟨i.val, hi⟩ (fun a ha => by
      simp [show a.val ≠ i.val from fun h' => ha (Fin.ext h')])]
    rw [Fintype.sum_eq_single ⟨j.val, hj⟩ (fun b hb => by
      simp [show b.val ≠ j.val from fun h' => hb (Fin.ext h')])]
    rw [Fintype.sum_eq_single ⟨k.val, hk⟩ (fun c hc => by
      simp [show c.val ≠ k.val from fun h' => hc (Fin.ext h')])]
    simp
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    have hc : c.val ≠ k.val := fun h' => hk (h' ▸ c.isLt)
    simp [hc]
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    have hb : b.val ≠ j.val := fun h' => hj (h' ▸ b.isLt)
    simp [hb]
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    have ha : a.val ≠ i.val := fun h' => hi (h' ▸ a.isLt)
    simp [ha]

/-- Zero-padding preserves tensor rank. -/
theorem tensorRank_padTensor [CommSemiring R] {m n : ℕ} (h : m ≤ n)
    (T : Tensor R (Fin m) (Fin m) (Fin m)) :
    tensorRank (padTensor h T) = tensorRank T :=
  le_antisymm (tensorRank_le_of_isRestriction (isRestriction_padTensor_self h T))
    (tensorRank_le_of_isRestriction (isRestriction_self_padTensor h T))

end TensorRank

/-! ### Reindexing lemmas for tensor powers -/

section TpowReindex

variable {R X Y Z : Type*}

/-- `tpow (m + n) T` is a reindexing of `tprod (tpow m T) (tpow n T)`. -/
theorem tpow_add_eq_reindex [CommMonoid R] (m n : ℕ) (T : Tensor R X Y Z) :
    Tensor.tpow (m + n) T =
      Tensor.reindex
        ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) X).symm.trans
          (Equiv.arrowCongr finSumFinEquiv (Equiv.refl X)))
        ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Y).symm.trans
          (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Y)))
        ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Z).symm.trans
          (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Z)))
        (Tensor.tprod (Tensor.tpow m T) (Tensor.tpow n T)) := by
  funext x y z
  simp only [Tensor.tpow_apply, Tensor.reindex_apply, Tensor.tprod_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply,
    Equiv.coe_refl, Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
    Function.comp_apply, id_eq]
  rw [← Fintype.prod_equiv finSumFinEquiv _ (fun i : Fin (m + n) => T (x i) (y i) (z i))
    (fun _ => rfl)]
  exact Fintype.prod_sum_type _

/-- `tpow n (tpow q T)` is a reindexing of `tpow (n * q) T`. -/
theorem tpow_tpow_eq_reindex [CommMonoid R] (n q : ℕ) (T : Tensor R X Y Z) :
    Tensor.tpow n (Tensor.tpow q T) =
      Tensor.reindex
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl X)).trans (Equiv.curry _ _ _))
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _))
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Z)).trans (Equiv.curry _ _ _))
        (Tensor.tpow (n * q) T) := by
  funext x y z
  simp only [Tensor.tpow_apply, Tensor.reindex_apply, Equiv.symm_trans_apply,
    Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Equiv.arrowCongr_apply,
    Equiv.coe_refl, Equiv.curry_symm_apply, Function.comp_apply, id_eq]
  rw [← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin n × Fin q => T (x p.1 p.2) (y p.1 p.2) (z p.1 p.2))
    (fun k : Fin (n * q) =>
      T (Function.uncurry x (finProdFinEquiv.symm k))
        (Function.uncurry y (finProdFinEquiv.symm k))
        (Function.uncurry z (finProdFinEquiv.symm k)))
    (fun p => by simp [Function.uncurry]))

/-- `tpow n (tprod S T)` is a reindexing of `tprod (tpow n S) (tpow n T)`. -/
theorem tpow_tprod_eq_reindex [CommMonoid R] {X' Y' Z' : Type*} (n : ℕ)
    (S : Tensor R X Y Z) (T : Tensor R X' Y' Z') :
    Tensor.tpow n (Tensor.tprod S T) =
      Tensor.reindex (Equiv.arrowProdEquivProdArrow _ _ _).symm
        (Equiv.arrowProdEquivProdArrow _ _ _).symm
        (Equiv.arrowProdEquivProdArrow _ _ _).symm
        (Tensor.tprod (Tensor.tpow n S) (Tensor.tpow n T)) := by
  funext x y z
  simp [Tensor.tpow_apply, Tensor.tprod_apply, Finset.prod_mul_distrib]

/-- `tpow n T` is a reindexing of `tpow n (reindex e₁ e₂ e₃ T)`. -/
theorem tpow_reindex_eq_reindex [CommMonoid R] {X' Y' Z' : Type*} (n : ℕ)
    (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Tensor R X Y Z) :
    Tensor.tpow n (Tensor.reindex e₁ e₂ e₃ T) =
      Tensor.reindex (Equiv.arrowCongr (Equiv.refl _) e₁)
        (Equiv.arrowCongr (Equiv.refl _) e₂)
        (Equiv.arrowCongr (Equiv.refl _) e₃)
        (Tensor.tpow n T) := by
  funext x y z
  simp [Tensor.tpow_apply, Tensor.reindex_apply]

/-- `tpow n (c • T) = c ^ n • tpow n T`. -/
theorem tpow_smul [CommMonoid R] (n : ℕ) (c : R)
    (T : Tensor R X Y Z) :
    Tensor.tpow n (c • T) = c ^ n • Tensor.tpow n T := by
  funext x y z
  simp [Tensor.tpow_apply, Finset.prod_mul_distrib]

/-- `tpow n (unit m)` is a reindexing of `unit (m ^ n)`. -/
theorem tpow_unit_eq_reindex [CommSemiring R] (n m : ℕ) :
    Tensor.tpow n (Tensor.unit m : Tensor R _ _ _) =
      Tensor.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm finFunctionFinEquiv.symm
        (Tensor.unit (m ^ n)) := by
  funext x y z
  simp only [Tensor.tpow_apply, Tensor.unit_apply, Tensor.reindex_apply, Equiv.symm_symm,
    Fintype.prod_ite_zero, Finset.prod_const_one, Equiv.apply_eq_iff_eq]
  exact if_congr (by simp [funext_iff, forall_and]) rfl rfl

/-- Tensor rank of `(S + T) ^ ⊠ n` is bounded by the binomial sum of products of ranks. -/
theorem tensorRank_tpow_add_le [CommSemiring R] [Finite X] [Finite Y] [Finite Z]
    (n : ℕ) (S T : Tensor R X Y Z) :
    tensorRank (Tensor.tpow n (S + T)) ≤
      ∑ s : Finset (Fin n), tensorRank (Tensor.tpow s.card S) *
        tensorRank (Tensor.tpow (n - s.card) T) := by
  classical
  have hexp : Tensor.tpow n (S + T) =
      ∑ s : Finset (Fin n),
        Tensor.tprodPi (fun i : Fin n => if i ∈ s then S else T) := by
    funext x y z
    simp only [Tensor.tpow_apply, Pi.add_apply, Finset.sum_apply, Tensor.tprodPi_apply]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := (· ∈ s))]
    congr 1
    · refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
      simp [Finset.mem_filter.mp hi]
    · refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
      simp [(Finset.mem_filter.mp hi).2]
  rw [hexp]
  refine (tensorRank_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun s _ => ?_
  have hcard_compl : Fintype.card {i : Fin n // i ∉ s} = n - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e₁ : {i : Fin n // i ∈ s} ≃ Fin s.card :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
  let e₂ : {i : Fin n // i ∉ s} ≃ Fin (n - s.card) :=
    Fintype.equivFinOfCardEq hcard_compl
  let e : Fin n ≃ Fin s.card ⊕ Fin (n - s.card) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans (Equiv.sumCongr e₁ e₂)
  let eX : (Fin s.card → X) × (Fin (n - s.card) → X) ≃ (Fin n → X) :=
    (Equiv.sumArrowEquivProdArrow _ _ X).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl X))
  let eY : (Fin s.card → Y) × (Fin (n - s.card) → Y) ≃ (Fin n → Y) :=
    (Equiv.sumArrowEquivProdArrow _ _ Y).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl Y))
  let eZ : (Fin s.card → Z) × (Fin (n - s.card) → Z) ≃ (Fin n → Z) :=
    (Equiv.sumArrowEquivProdArrow _ _ Z).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl Z))
  have hre : Tensor.tprodPi (fun i : Fin n => if i ∈ s then S else T) =
      Tensor.reindex eX eY eZ
        (Tensor.tprod (Tensor.tpow s.card S) (Tensor.tpow (n - s.card) T)) := by
    funext x y z
    simp only [Tensor.tprodPi_apply, Tensor.reindex_apply, Tensor.tprod_apply, Tensor.tpow_apply,
      eX, eY, eZ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.arrowCongr_symm, Equiv.refl_symm,
      Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.sumArrowEquivProdArrow_apply_snd, Function.comp_apply, id_eq]
    rw [← Fintype.prod_equiv e.symm
      (fun w : Fin s.card ⊕ Fin (n - s.card) =>
        (if e.symm w ∈ s then S else T) (x (e.symm w)) (y (e.symm w)) (z (e.symm w)))
      (fun i : Fin n => (if i ∈ s then S else T) (x i) (y i) (z i))
      (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      have hmem : e.symm (Sum.inl a) ∈ s := by simp [e]
      simp [hmem]
    · refine Finset.prod_congr rfl fun b _ => ?_
      have hmem : e.symm (Sum.inr b) ∉ s := by simpa [e] using (e₂.symm b).2
      simp [hmem]
  rw [hre, tensorRank_reindex]
  exact tensorRank_tprod_le _ _

end TpowReindex

/-! ### Asymptotic rank -/

section AsymptoticRank

variable {F X Y Z X' Y' Z' : Type*} [Field F]

/-- The sequence `n ↦ R(T ^ ⊠ n)` is submultiplicative. -/
theorem submultiplicative_tensorRank_tpow [Finite X] [Finite Y] [Finite Z]
    (T : Tensor F X Y Z) :
    Submultiplicative (fun n : ℕ => (tensorRank (Tensor.tpow n T) : ℝ)) := by
  intro m n
  dsimp only
  rw [tpow_add_eq_reindex, tensorRank_reindex]
  exact_mod_cast tensorRank_tprod_le (Tensor.tpow m T) (Tensor.tpow n T)

/-- The asymptotic rank `R̃(T) = lim_{n → ∞} R(T ^ ⊠ n) ^ (1 / n)` of a coordinate tensor. -/
noncomputable def asympRank [Finite X] [Finite Y] [Finite Z] (T : Tensor F X Y Z) : ℝ :=
  (submultiplicative_tensorRank_tpow T).lim

/-- Fekete convergence: `R(T ^ ⊠ n) ^ (1 / n) → R̃(T)` as `n → ∞`. -/
theorem tendsto_asympRank [Finite X] [Finite Y] [Finite Z] (T : Tensor F X Y Z) :
    Tendsto (fun n : ℕ => (tensorRank (Tensor.tpow n T) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (asympRank T)) :=
  (submultiplicative_tensorRank_tpow T).tendsto_lim (fun _ => Nat.cast_nonneg _)

/-- Asymptotic rank is nonnegative. -/
theorem asympRank_nonneg [Finite X] [Finite Y] [Finite Z] (T : Tensor F X Y Z) :
    0 ≤ asympRank T :=
  ge_of_tendsto' (tendsto_asympRank T) fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `R̃(T) ≤ R(T ^ ⊠ n) ^ (1 / n)` for all `n ≥ 1`. -/
theorem asympRank_le_rpow_tpow [Finite X] [Finite Y] [Finite Z]
    (T : Tensor F X Y Z) {n : ℕ} (hn : n ≠ 0) :
    asympRank T ≤ (tensorRank (Tensor.tpow n T) : ℝ) ^ (n : ℝ)⁻¹ :=
  (submultiplicative_tensorRank_tpow T).lim_le_rpow (fun _ => Nat.cast_nonneg _) hn

/-- `R̃(T) ≤ R(T)`. -/
theorem asympRank_le_tensorRank [Finite X] [Finite Y] [Finite Z] (T : Tensor F X Y Z) :
    asympRank T ≤ (tensorRank T : ℝ) := by
  have h1 := asympRank_le_rpow_tpow T (n := 1) one_ne_zero
  have hre : Tensor.tpow 1 T =
      Tensor.reindex (Equiv.funUnique (Fin 1) X).symm (Equiv.funUnique (Fin 1) Y).symm
        (Equiv.funUnique (Fin 1) Z).symm T := by
    funext x y z
    simp [Tensor.tpow_apply]
  rw [hre, tensorRank_reindex] at h1
  simpa using h1

/-- Asymptotic rank of the zero tensor is `0`. -/
@[simp]
theorem asympRank_zero [Finite X] [Finite Y] [Finite Z] :
    asympRank (0 : Tensor F X Y Z) = 0 :=
  le_antisymm (by simpa using asympRank_le_tensorRank (0 : Tensor F X Y Z)) (asympRank_nonneg 0)

/-- If `T ≠ 0`, then `T ^ ⊠ n ≠ 0` over a field. -/
theorem tpow_ne_zero_of_ne_zero {T : Tensor F X Y Z} (hT : T ≠ 0) (n : ℕ) :
    Tensor.tpow n T ≠ 0 := by
  have ⟨x, y, z, hxyz⟩ : ∃ x y z, T x y z ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext fun x => funext fun y => funext fun z => h x y z)
  intro h0
  have hev := congrFun (congrFun (congrFun h0 (fun _ => x)) (fun _ => y)) (fun _ => z)
  simp only [Tensor.tpow_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Pi.zero_apply] at hev
  exact pow_ne_zero n hxyz hev

/-- Every nonzero tensor over a field has asymptotic rank at least `1`. -/
theorem one_le_asympRank_of_ne_zero [Finite X] [Finite Y] [Finite Z]
    {T : Tensor F X Y Z} (hT : T ≠ 0) : 1 ≤ asympRank T := by
  refine ge_of_tendsto (tendsto_asympRank T) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hr : (1 : ℝ) ≤ (tensorRank (Tensor.tpow n T) : ℝ) := by
    exact_mod_cast one_le_tensorRank_of_ne_zero (tpow_ne_zero_of_ne_zero hT n)
  exact Real.one_le_rpow hr (by positivity)

/-- Asymptotic rank is monotone under restrictions. -/
theorem asympRank_le_of_isRestriction [Finite X] [Finite Y] [Finite Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor F X Y Z} {S : Tensor F X' Y' Z'}
    (h : Tensor.IsRestriction T S) : asympRank T ≤ asympRank S := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank T) (tendsto_asympRank S) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hr : (tensorRank (Tensor.tpow n T) : ℝ) ≤ (tensorRank (Tensor.tpow n S) : ℝ) := by
    exact_mod_cast tensorRank_le_of_isRestriction (Tensor.IsRestriction.tprodPi fun _ => h)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)

/-- Asymptotic rank is invariant under reindexing. -/
theorem asympRank_reindex [Finite X] [Finite Y] [Finite Z]
    [Finite X'] [Finite Y'] [Finite Z'] (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z')
    (T : Tensor F X Y Z) : asympRank (Tensor.reindex e₁ e₂ e₃ T) = asympRank T := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  have := Fintype.ofFinite X'; have := Fintype.ofFinite Y'; have := Fintype.ofFinite Z'
  apply le_antisymm
  · exact asympRank_le_of_isRestriction (Tensor.isRestriction_reindex e₁ e₂ e₃ T)
  · have h := Tensor.isRestriction_reindex e₁.symm e₂.symm e₃.symm (Tensor.reindex e₁ e₂ e₃ T)
    rw [Tensor.reindex_symm_reindex] at h
    exact asympRank_le_of_isRestriction h

/-- Scaling does not increase asymptotic rank. -/
theorem asympRank_smul_le [Finite X] [Finite Y] [Finite Z]
    (c : F) (T : Tensor F X Y Z) : asympRank (c • T) ≤ asympRank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank (c • T)) (tendsto_asympRank T) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hr : (tensorRank (Tensor.tpow n (c • T)) : ℝ) ≤ (tensorRank (Tensor.tpow n T) : ℝ) := by
    rw [tpow_smul]
    exact_mod_cast tensorRank_smul_le (c ^ n) (Tensor.tpow n T)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)

/-- Scaling by a nonzero scalar preserves asymptotic rank. -/
theorem asympRank_smul [Finite X] [Finite Y] [Finite Z]
    {c : F} (hc : c ≠ 0) (T : Tensor F X Y Z) : asympRank (c • T) = asympRank T := by
  apply le_antisymm (asympRank_smul_le c T)
  have h := asympRank_smul_le c⁻¹ (c • T)
  rwa [inv_smul_smul₀ hc] at h

/-- Asymptotic rank is submultiplicative under tensor products. -/
theorem asympRank_tprod_le [Finite X] [Finite Y] [Finite Z]
    [Finite X'] [Finite Y'] [Finite Z']
    (S : Tensor F X Y Z) (T : Tensor F X' Y' Z') :
    asympRank (Tensor.tprod S T) ≤ asympRank S * asympRank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank (Tensor.tprod S T))
    ((tendsto_asympRank S).mul (tendsto_asympRank T)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [tpow_tprod_eq_reindex, tensorRank_reindex]
  have hr : (tensorRank (Tensor.tprod (Tensor.tpow n S) (Tensor.tpow n T)) : ℝ) ≤
      (tensorRank (Tensor.tpow n S) : ℝ) * (tensorRank (Tensor.tpow n T) : ℝ) := by
    exact_mod_cast tensorRank_tprod_le (Tensor.tpow n S) (Tensor.tpow n T)
  calc (tensorRank (Tensor.tprod (Tensor.tpow n S) (Tensor.tpow n T)) : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((tensorRank (Tensor.tpow n S) : ℝ) * (tensorRank (Tensor.tpow n T) : ℝ)) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
    _ = _ := Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Asymptotic rank of a tensor power satisfies `R̃(T ^ ⊠ q) = R̃(T) ^ q`. -/
theorem asympRank_tpow [Finite X] [Finite Y] [Finite Z]
    (q : ℕ) (T : Tensor F X Y Z) :
    asympRank (Tensor.tpow q T) = asympRank T ^ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [pow_zero]
    have hre : Tensor.tpow 0 T =
        Tensor.reindex (Equiv.ofUnique (Fin 1) (Fin 0 → X))
          (Equiv.ofUnique (Fin 1) (Fin 0 → Y))
          (Equiv.ofUnique (Fin 1) (Fin 0 → Z)) (Tensor.unit 1) := by
      funext x y z
      simp [Tensor.tpow_apply, Tensor.unit_apply]
    rw [hre, asympRank_reindex]
    apply le_antisymm
    · exact (asympRank_le_tensorRank _).trans_eq (by simp [tensorRank_unit])
    · refine one_le_asympRank_of_ne_zero ?_
      intro h0
      have := congrFun (congrFun (congrFun h0 0) 0) 0
      simp [Tensor.unit_apply] at this
  · have hmul : Tendsto (fun n : ℕ => n * q) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun n hn => hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hq))⟩
    have hsub : Tendsto (fun n : ℕ =>
        ((tensorRank (Tensor.tpow (n * q) T) : ℝ) ^ ((n * q : ℕ) : ℝ)⁻¹) ^ q)
        atTop (𝓝 (asympRank T ^ q)) :=
      ((tendsto_asympRank T).comp hmul).pow q
    have hcongr : (fun n : ℕ => (tensorRank (Tensor.tpow n (Tensor.tpow q T)) : ℝ) ^ (n : ℝ)⁻¹)
        =ᶠ[atTop] (fun n : ℕ =>
          ((tensorRank (Tensor.tpow (n * q) T) : ℝ) ^ ((n * q : ℕ) : ℝ)⁻¹) ^ q) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [tpow_tpow_eq_reindex, tensorRank_reindex]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      rw [Nat.cast_mul]
      field_simp [hn', hq']
    exact tendsto_nhds_unique (tendsto_asympRank (Tensor.tpow q T)) (hsub.congr' hcongr.symm)

/-- For any `ε > 0`, there is a constant `C ≥ 1` such that `R(T ^ ⊠ n) ≤ C * (R̃(T) + ε) ^ n`
for all `n : ℕ`. -/
theorem exists_const_tensorRank_tpow_le [Finite X] [Finite Y] [Finite Z]
    (T : Tensor F X Y Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (tensorRank (Tensor.tpow n T) : ℝ) ≤ C * (asympRank T + ε) ^ n := by
  have hpos : 0 < asympRank T + ε := by linarith [asympRank_nonneg T]
  have hev : ∀ᶠ n in atTop,
      (tensorRank (Tensor.tpow n T) : ℝ) ^ (n : ℝ)⁻¹ < asympRank T + ε :=
    (tendsto_asympRank T).eventually (gt_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let S : Finset ℕ := Finset.range (N + 1)
  let f : ℕ → ℝ := fun n => (tensorRank (Tensor.tpow n T) : ℝ) / (asympRank T + ε) ^ n
  let C : ℝ := max 1 (S.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f)
  refine ⟨C, le_max_left _ _, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hmem : n ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : f n ≤ C := (Finset.le_sup' f hmem).trans (le_max_right _ _)
    rw [div_le_iff₀ (pow_pos hpos n)] at hle
    exact hle
  · have hnN : N ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hlt := hN n hnN
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt.le
      (Nat.cast_nonneg n)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0),
      Real.rpow_one, Real.rpow_natCast] at hpow
    calc (tensorRank (Tensor.tpow n T) : ℝ)
        ≤ 1 * (asympRank T + ε) ^ n := by simpa using hpow
      _ ≤ C * (asympRank T + ε) ^ n := by gcongr; exact le_max_left _ _

/-- Asymptotic rank is subadditive: `R̃(S + T) ≤ R̃(S) + R̃(T)`. -/
theorem asympRank_add_le [Finite X] [Finite Y] [Finite Z]
    (S T : Tensor F X Y Z) : asympRank (S + T) ≤ asympRank S + asympRank T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C₁, hC₁, hS⟩ := exists_const_tensorRank_tpow_le S hε2
  obtain ⟨C₂, hC₂, hT⟩ := exists_const_tensorRank_tpow_le T hε2
  have hSpos : 0 ≤ asympRank S + ε / 2 := by linarith [asympRank_nonneg S]
  have hTpos : 0 ≤ asympRank T + ε / 2 := by linarith [asympRank_nonneg T]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (tensorRank (Tensor.tpow n (S + T)) : ℝ) ^ (n : ℝ)⁻¹ ≤
        (C₁ * C₂) ^ (n : ℝ)⁻¹ * (asympRank S + asympRank T + ε) := by
    intro n hn
    have hsum : (tensorRank (Tensor.tpow n (S + T)) : ℝ) ≤
        C₁ * C₂ * (asympRank S + asympRank T + ε) ^ n := by
      have h1 : (tensorRank (Tensor.tpow n (S + T)) : ℝ) ≤
          ∑ s : Finset (Fin n),
            (tensorRank (Tensor.tpow s.card S) : ℝ) *
              (tensorRank (Tensor.tpow (n - s.card) T) : ℝ) := by
        exact_mod_cast tensorRank_tpow_add_le n S T
      calc (tensorRank (Tensor.tpow n (S + T)) : ℝ)
          ≤ ∑ s : Finset (Fin n),
              (C₁ * (asympRank S + ε / 2) ^ s.card) *
                (C₂ * (asympRank T + ε / 2) ^ (n - s.card)) := by
            refine h1.trans (Finset.sum_le_sum fun s _ => ?_)
            exact mul_le_mul (hS s.card) (hT (n - s.card)) (Nat.cast_nonneg _) (by positivity)
        _ = C₁ * C₂ * ∑ s : Finset (Fin n),
              (asympRank S + ε / 2) ^ s.card * (asympRank T + ε / 2) ^ (n - s.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = C₁ * C₂ * ((asympRank S + ε / 2) + (asympRank T + ε / 2)) ^ n := by
            congr 1
            have hpow := Finset.sum_pow_mul_eq_add_pow (asympRank S + ε / 2)
              (asympRank T + ε / 2) (Finset.univ : Finset (Fin n))
            rw [Finset.card_univ, Fintype.card_fin] at hpow
            rw [← hpow]
            exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
        _ = C₁ * C₂ * (asympRank S + asympRank T + ε) ^ n := by ring
    have hpos_sum : 0 ≤ asympRank S + asympRank T + ε := by
      linarith [asympRank_nonneg S, asympRank_nonneg T]
    calc (tensorRank (Tensor.tpow n (S + T)) : ℝ) ^ (n : ℝ)⁻¹
        ≤ (C₁ * C₂ * (asympRank S + asympRank T + ε) ^ n) ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hsum (by positivity)
      _ = (C₁ * C₂) ^ (n : ℝ)⁻¹ * ((asympRank S + asympRank T + ε) ^ n) ^ (n : ℝ)⁻¹ :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (C₁ * C₂) ^ (n : ℝ)⁻¹ * (asympRank S + asympRank T + ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_sum,
            mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
  have hlim : Tendsto (fun n : ℕ => (C₁ * C₂) ^ (n : ℝ)⁻¹ * (asympRank S + asympRank T + ε))
      atTop (𝓝 (1 * (asympRank S + asympRank T + ε))) := by
    have hCpos : 0 < C₁ * C₂ := by positivity
    have h1 : Tendsto (fun n : ℕ => (C₁ * C₂) ^ (n : ℝ)⁻¹) atTop (𝓝 ((C₁ * C₂) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hCpos.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [Real.rpow_zero] at h1
    exact h1.mul_const _
  rw [one_mul] at hlim
  exact le_of_tendsto_of_tendsto (tendsto_asympRank (S + T)) hlim
    ((eventually_ge_atTop 1).mono hbound)

/-- Asymptotic rank of a finite sum is at most the sum of asymptotic ranks. -/
theorem asympRank_sum_le [Finite X] [Finite Y] [Finite Z] {ι : Type*} (s : Finset ι)
    (T : ι → Tensor F X Y Z) : asympRank (∑ i ∈ s, T i) ≤ ∑ i ∈ s, asympRank (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (asympRank_add_le _ _).trans (by gcongr)

/-- Asymptotic rank of a summand is at most the asymptotic rank of a direct sum. -/
theorem asympRank_le_dsum [Finite X] [Finite Y] [Finite Z] {ι : Type*} [Finite ι]
    [DecidableEq ι] (G : ι → Tensor F X Y Z) (i : ι) :
    asympRank (G i) ≤ asympRank (Tensor.dsum G) := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  have := Fintype.ofFinite ι
  exact asympRank_le_of_isRestriction (isRestriction_of_dsum G i)

/-- Asymptotic rank of the unit tensor `⟨n⟩` is `n`. -/
theorem asympRank_unit (n : ℕ) :
    asympRank (Tensor.unit n : Tensor F (Fin n) (Fin n) (Fin n)) = (n : ℝ) := by
  have heq : (fun k : ℕ => (tensorRank (Tensor.tpow k (Tensor.unit n : Tensor F _ _ _)) : ℝ) ^
      (k : ℝ)⁻¹) =ᶠ[atTop] (fun _ => (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [tpow_unit_eq_reindex, tensorRank_reindex, tensorRank_unit]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
      mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
  exact tendsto_nhds_unique (tendsto_asympRank _) (tendsto_const_nhds.congr' heq.symm)

/-- Asymptotic rank of any tensor in `F^{d × d × d}` is at most `d ^ 2`. -/
theorem asympRank_le_sq {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    asympRank T ≤ (d : ℝ) ^ 2 :=
  (asympRank_le_tensorRank T).trans (by exact_mod_cast tensorRank_le_sq T)

/-- Zero-padding preserves asymptotic rank. -/
theorem asympRank_padTensor {m n : ℕ} (h : m ≤ n) (T : Tensor F (Fin m) (Fin m) (Fin m)) :
    asympRank (padTensor h T) = asympRank T :=
  le_antisymm (asympRank_le_of_isRestriction (isRestriction_padTensor_self h T))
    (asympRank_le_of_isRestriction (isRestriction_self_padTensor h T))

end AsymptoticRank

/-! ### Tensor exponents, sequence exponents, and Lemma 19 -/

section Exponents

variable {F : Type*} [Field F]

/-- The exponent `σ(T)` of a tensor `T ∈ F^{d × d × d}`: the infimum of nonnegative reals `σ`
such that `R(T ^ ⊠ p) ≤ d ^ (σ * p + o(p))`. -/
noncomputable def tensorExponent {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) : ℝ :=
  sInf {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p T) : ℝ) ≤ (d : ℝ) ^ ((σ + e p) * p)}

/-- Helper: `σ` is in the defining set of `tensorExponent T` (for `d ≥ 2`, `T ≠ 0`) iff
`log_d (R̃(T)) ≤ σ`. -/
private theorem mem_tensorExponent_set_iff {d : ℕ} (hd : 2 ≤ d)
    {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : T ≠ 0) {σ : ℝ} :
    (0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p T) : ℝ) ≤ (d : ℝ) ^ ((σ + e p) * p)) ↔
      Real.logb (d : ℝ) (asympRank T) ≤ σ := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hR1 : 1 ≤ asympRank T := one_le_asympRank_of_ne_zero hT
  have hlog0 : 0 ≤ Real.logb (d : ℝ) (asympRank T) := Real.logb_nonneg hd1 hR1
  constructor
  · rintro ⟨_, e, he, hbound⟩
    have hpow : ∀ᶠ p in atTop,
        (tensorRank (Tensor.tpow p T) : ℝ) ^ (p : ℝ)⁻¹ ≤ (d : ℝ) ^ (σ + e p) := by
      filter_upwards [hbound, eventually_ge_atTop 1] with p hp hp1
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      calc (tensorRank (Tensor.tpow p T) : ℝ) ^ (p : ℝ)⁻¹
          ≤ ((d : ℝ) ^ ((σ + e p) * p)) ^ (p : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hp (by positivity)
        _ = (d : ℝ) ^ (σ + e p) := by
            rw [← Real.rpow_mul hd0.le, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
    have hlim : Tendsto (fun p => (d : ℝ) ^ (σ + e p)) atTop (𝓝 ((d : ℝ) ^ σ)) := by
      have h1 : Tendsto (fun p => σ + e p) atTop (𝓝 (σ + 0)) := tendsto_const_nhds.add he
      rw [add_zero] at h1
      exact (Real.continuousAt_const_rpow hd0.ne').tendsto.comp h1
    have hle : asympRank T ≤ (d : ℝ) ^ σ :=
      le_of_tendsto_of_tendsto (tendsto_asympRank T) hlim hpow
    rw [← Real.rpow_logb hd0 hd1.ne' (by linarith : 0 < asympRank T)] at hle
    exact (Real.rpow_le_rpow_left_iff hd1).mp hle
  · intro hσ
    refine ⟨hlog0.trans hσ, ?_⟩
    let e : ℕ → ℝ := fun p =>
      Real.logb (d : ℝ) ((tensorRank (Tensor.tpow p T) : ℝ) ^ (p : ℝ)⁻¹) -
        Real.logb (d : ℝ) (asympRank T)
    refine ⟨e, ?_, ?_⟩
    · have hcont : ContinuousAt (fun x => Real.logb (d : ℝ) x) (asympRank T) :=
        (Real.continuousAt_log (by linarith : asympRank T ≠ 0)).div_const _
      have h1 := (hcont.tendsto.comp (tendsto_asympRank T)).sub_const
        (Real.logb (d : ℝ) (asympRank T))
      simpa [e] using h1
    · filter_upwards [eventually_ge_atTop 1] with p hp
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hrpos : (0 : ℝ) < (tensorRank (Tensor.tpow p T) : ℝ) := by
        exact_mod_cast one_le_tensorRank_of_ne_zero (tpow_ne_zero_of_ne_zero hT p)
      have hrppos : 0 < (tensorRank (Tensor.tpow p T) : ℝ) ^ (p : ℝ)⁻¹ :=
        Real.rpow_pos_of_pos hrpos _
      have heq : (tensorRank (Tensor.tpow p T) : ℝ) =
          (d : ℝ) ^ ((Real.logb (d : ℝ) (asympRank T) + e p) * p) := by
        simp only [e, add_sub_cancel]
        rw [Real.rpow_mul hd0.le, Real.rpow_logb hd0 hd1.ne' hrppos,
          ← Real.rpow_mul hrpos.le, inv_mul_cancel₀ hp0, Real.rpow_one]
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hd1.le (by nlinarith)

/-- For `d ≥ 2` and `T ≠ 0`, `σ(T) = log_d(R̃(T))`. -/
theorem tensorExponent_eq_logb {d : ℕ} (hd : 2 ≤ d)
    {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : T ≠ 0) :
    tensorExponent T = Real.logb (d : ℝ) (asympRank T) := by
  unfold tensorExponent
  have hset : {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p T) : ℝ) ≤ (d : ℝ) ^ ((σ + e p) * p)} =
      Set.Ici (Real.logb (d : ℝ) (asympRank T)) := by
    ext σ
    exact mem_tensorExponent_set_iff hd hT
  rw [hset, csInf_Ici]

/-- For `d = 1`, `σ(T) = 0` under the literal exponent definition. -/
theorem tensorExponent_one (T : Tensor F (Fin 1) (Fin 1) (Fin 1)) :
    tensorExponent T = 0 := by
  unfold tensorExponent
  have hset : {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p T) : ℝ) ≤ ((1 : ℕ) : ℝ) ^ ((σ + e p) * p)} =
      Set.Ici 0 := by
    ext σ
    simp only [Set.mem_ofPred_eq, Nat.cast_one, Real.one_rpow, Set.mem_Ici, and_iff_left_iff_imp]
    intro _
    refine ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun p => ?_⟩
    have hle := tensorRank_le_mul_card (Tensor.tpow p T)
    simpa using (Nat.cast_le (α := ℝ)).mpr hle
  rw [hset, csInf_Ici]

/-- `tensorExponent T` is nonnegative. -/
theorem tensorExponent_nonneg {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    0 ≤ tensorExponent T := by
  unfold tensorExponent
  by_cases hne : {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p T) : ℝ) ≤ (d : ℝ) ^ ((σ + e p) * p)}.Nonempty
  · exact le_csInf hne fun _ h => h.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- For `d ≥ 2` and `T ≠ 0`, `R̃(T) = d ^ σ(T)`. -/
theorem asympRank_eq_rpow_tensorExponent {d : ℕ} (hd : 2 ≤ d)
    {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : T ≠ 0) :
    asympRank T = (d : ℝ) ^ tensorExponent T := by
  have hdne : (d : ℝ) ≠ 1 := by exact_mod_cast (by omega : d ≠ 1)
  rw [tensorExponent_eq_logb hd hT, Real.rpow_logb (by positivity) hdne
    (by linarith [one_le_asympRank_of_ne_zero hT])]

/-- For all `d ≥ 1` and any tensor `T ∈ F^{d × d × d}`, `R̃(T) ≤ d ^ σ(T)`. -/
theorem asympRank_le_rpow_tensorExponent {d : ℕ} (hd : 1 ≤ d)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    asympRank T ≤ (d : ℝ) ^ tensorExponent T := by
  by_cases hT : T = 0
  · subst hT
    rw [asympRank_zero]
    positivity
  by_cases hd2 : 2 ≤ d
  · exact (asympRank_eq_rpow_tensorExponent hd2 hT).le
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [tensorExponent_one, Nat.cast_one, Real.rpow_zero]
    simpa using asympRank_le_sq T

/-- For all `d ≥ 1`, `σ(T) ≤ 2`. -/
theorem tensorExponent_le_two {d : ℕ} (hd : 1 ≤ d) (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    tensorExponent T ≤ 2 := by
  by_cases hT : T = 0
  · subst hT
    unfold tensorExponent
    have h0 : (0 : ℝ) ∈ {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p (0 : Tensor F (Fin d) (Fin d) (Fin d))) : ℝ) ≤
          (d : ℝ) ^ ((σ + e p) * p)} := by
      refine ⟨le_rfl, fun _ => 0, tendsto_const_nhds, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with p hp
      have h0p : Tensor.tpow p (0 : Tensor F (Fin d) (Fin d) (Fin d)) = 0 := by
        funext x y z
        simp only [Tensor.tpow_apply, Pi.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
      rw [h0p, tensorRank_zero, Nat.cast_zero]
      positivity
    have hbdd : BddBelow {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ p in atTop, (tensorRank (Tensor.tpow p (0 : Tensor F (Fin d) (Fin d) (Fin d))) : ℝ) ≤
          (d : ℝ) ^ ((σ + e p) * p)} := ⟨0, fun _ h => h.1⟩
    exact (csInf_le hbdd h0).trans (by norm_num)
  by_cases hd2 : 2 ≤ d
  · rw [tensorExponent_eq_logb hd2 hT]
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hsq := asympRank_le_sq T
    calc Real.logb (d : ℝ) (asympRank T)
        ≤ Real.logb (d : ℝ) ((d : ℝ) ^ (2 : ℝ)) := by
          refine Real.logb_le_logb_of_le hd1 (by linarith [one_le_asympRank_of_ne_zero hT]) ?_
          simpa using hsq
      _ = 2 := by rw [Real.logb_rpow (by linarith) hd1.ne']
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [tensorExponent_one]
    norm_num

/-- The unit tensor `⟨d⟩` has exponent `1` for `d ≥ 2`. -/
theorem tensorExponent_unit {d : ℕ} (hd : 2 ≤ d) :
    tensorExponent (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) = 1 := by
  have hne : (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) ≠ 0 := by
    intro h0
    have := congrFun (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Tensor.unit_apply] at this
  rw [tensorExponent_eq_logb hd hne, asympRank_unit]
  exact Real.logb_self_eq_one (by exact_mod_cast (by omega : 1 < d))

/-- A sequence of tensors `𝒯 = (T_j ∈ F^{s_j × s_j × s_j} : j = 0, 1, ...)`. -/
structure TensorSeq (F : Type*) where
  /-- The side length `s_j` of the `j`-th tensor. -/
  size : ℕ → ℕ
  /-- The `j`-th tensor `T_j ∈ F^{s_j × s_j × s_j}`. -/
  tensor : ∀ j, Tensor F (Fin (size j)) (Fin (size j)) (Fin (size j))

/-- The exponent `σ(𝒯)` of a sequence of tensors: the least nonnegative real `σ` such that
`R(T_j) ≤ s_j ^ (σ + o_j(1))`. -/
noncomputable def seqExponent (S : TensorSeq F) : ℝ :=
  sInf {σ : ℝ | 0 ≤ σ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (tensorRank (S.tensor j) : ℝ) ≤ (S.size j : ℝ) ^ (σ + e j)}

/-- Characterization of `seqExponent S ≤ σ` via uniform `ε`-bounds. -/
theorem seqExponent_le_iff {S : TensorSeq F} (hs : ∀ᶠ j in atTop, 1 ≤ S.size j)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    seqExponent S ≤ σ ↔
      ∀ ε > 0, ∀ᶠ j in atTop, (tensorRank (S.tensor j) : ℝ) ≤ (S.size j : ℝ) ^ (σ + ε) := by
  constructor
  · intro hle ε hε
    have hlt : seqExponent S < σ + ε / 2 := by linarith
    have hne : {τ : ℝ | 0 ≤ τ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, (tensorRank (S.tensor j) : ℝ) ≤ (S.size j : ℝ) ^ (τ + e j)}.Nonempty := by
      refine ⟨2, by norm_num, fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun j => ?_⟩
      simpa using (Nat.cast_le (α := ℝ)).mpr (tensorRank_le_sq (S.tensor j))
    obtain ⟨τ, ⟨_, e, he, hbound⟩, hτ⟩ := exists_lt_of_csInf_lt hne hlt
    filter_upwards [hbound, hs, he.eventually (gt_mem_nhds (half_pos hε))] with j hj h1 hej
    have hs1 : (1 : ℝ) ≤ (S.size j : ℝ) := by exact_mod_cast h1
    exact hj.trans (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith))
  · intro hall
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmem : σ + ε ∈ {τ : ℝ | 0 ≤ τ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, (tensorRank (S.tensor j) : ℝ) ≤ (S.size j : ℝ) ^ (τ + e j)} := by
      refine ⟨by linarith, fun _ => 0, tendsto_const_nhds, ?_⟩
      filter_upwards [hall ε hε] with j hj
      simpa using hj
    exact csInf_le ⟨0, fun _ h => h.1⟩ hmem

/-- `seqExponent S` is nonnegative. -/
theorem seqExponent_nonneg (S : TensorSeq F) : 0 ≤ seqExponent S := by
  unfold seqExponent
  have hne : {τ : ℝ | 0 ≤ τ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, (tensorRank (S.tensor j) : ℝ) ≤ (S.size j : ℝ) ^ (τ + e j)}.Nonempty := by
    refine ⟨2, by norm_num, fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun j => ?_⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr (tensorRank_le_sq (S.tensor j))
  exact le_csInf hne fun _ h => h.1

/-- `seqExponent S ≤ 2` for every sequence of tensors. -/
theorem seqExponent_le_two (S : TensorSeq F) : seqExponent S ≤ 2 := by
  unfold seqExponent
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by norm_num, fun _ => 0, tendsto_const_nhds,
    Eventually.of_forall fun j => ?_⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr (tensorRank_le_sq (S.tensor j))

/-- The Kronecker power sequence `T ^ ⊠ ℕ` of a tensor `T ∈ F^{d × d × d}`. -/
noncomputable def tpowSeq {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) : TensorSeq F where
  size p := d ^ p
  tensor p := Tensor.reindex finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv
    (Tensor.tpow p T)

/-- Equation (1)–(2): `σ(T ^ ⊠ ℕ) = σ(T)` for all `d ≥ 1` and `T ∈ F^{d × d × d}`. -/
theorem seqExponent_tpowSeq {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    seqExponent (tpowSeq T) = tensorExponent T := by
  unfold seqExponent tensorExponent
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, tpowSeq, tensorRank_reindex]
  refine and_congr_right fun _ => exists_congr fun e => and_congr_right fun _ => ?_
  refine Filter.eventually_congr (Eventually.of_forall fun p => ?_)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hd0, mul_comm]

end Exponents

/-- The worst-case exponent `σ(d) = sup_{T ∈ F^{d × d × d}, T ≠ 0} σ(T)`. -/
noncomputable def supExponent (F : Type*) [Field F] (d : ℕ) : ℝ :=
  sSup {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d), T ≠ 0 ∧ σ = tensorExponent T}

section ExponentsSup

variable {F : Type*} [Field F]

/-- The set of exponents of nonzero tensors in `F^{d × d × d}` is nonempty for `d ≥ 1`. -/
theorem nonempty_exponent_set {d : ℕ} (hd : 1 ≤ d) :
    {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d), T ≠ 0 ∧ σ = tensorExponent T}.Nonempty := by
  refine ⟨tensorExponent (Tensor.unit d : Tensor F _ _ _), Tensor.unit d, ?_, rfl⟩
  intro h0
  have := congrFun (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [Tensor.unit_apply] at this

/-- The set of exponents of nonzero tensors in `F^{d × d × d}` is bounded above by `2`. -/
theorem bddAbove_exponent_set {d : ℕ} (hd : 1 ≤ d) :
    BddAbove {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d), T ≠ 0 ∧ σ = tensorExponent T} :=
  ⟨2, by rintro σ ⟨T, _, rfl⟩; exact tensorExponent_le_two hd T⟩

/-- `σ(T) ≤ σ(d)` for every nonzero `T ∈ F^{d × d × d}`. -/
theorem tensorExponent_le_supExponent {d : ℕ} (hd : 1 ≤ d)
    {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : T ≠ 0) :
    tensorExponent T ≤ supExponent F d :=
  le_csSup (bddAbove_exponent_set hd) ⟨T, hT, rfl⟩

/-- `σ(1) = 0` under the literal exponent definition. -/
theorem supExponent_one : supExponent F 1 = 0 := by
  unfold supExponent
  have hset : {σ : ℝ | ∃ T : Tensor F (Fin 1) (Fin 1) (Fin 1), T ≠ 0 ∧ σ = tensorExponent T} =
      {0} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, _, rfl⟩; exact tensorExponent_one T
    · rintro rfl
      obtain ⟨_, T, hT, _⟩ := nonempty_exponent_set (F := F) (d := 1) le_rfl
      exact ⟨T, hT, (tensorExponent_one T).symm⟩
  rw [hset, csSup_singleton]

/-- `1 ≤ σ(d)` for all `d ≥ 2`. -/
theorem one_le_supExponent {d : ℕ} (hd : 2 ≤ d) : 1 ≤ supExponent F d := by
  have hne : (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) ≠ 0 := by
    intro h0
    have := congrFun (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Tensor.unit_apply] at this
  calc (1 : ℝ) = tensorExponent (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) :=
        (tensorExponent_unit hd).symm
    _ ≤ supExponent F d := tensorExponent_le_supExponent (by omega) hne

/-- `0 ≤ σ(d)` for all `d ≥ 1`. -/
theorem supExponent_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ supExponent F d := by
  obtain ⟨σ, T, hT, rfl⟩ := nonempty_exponent_set (F := F) hd
  exact (tensorExponent_nonneg T).trans (tensorExponent_le_supExponent hd hT)

/-- `σ(d) ≤ 2` for all `d ≥ 1`. -/
theorem supExponent_le_two {d : ℕ} (hd : 1 ≤ d) : supExponent F d ≤ 2 :=
  csSup_le (nonempty_exponent_set (F := F) hd)
    (by rintro _ ⟨T, _, rfl⟩; exact tensorExponent_le_two hd T)

/-- For every `d ≥ 1` and every `T ∈ F^{d × d × d}`, `R̃(T) ≤ d ^ σ(d)`. -/
theorem asympRank_le_rpow_supExponent {d : ℕ} (hd : 1 ≤ d)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    asympRank T ≤ (d : ℝ) ^ supExponent F d := by
  by_cases hT : T = 0
  · subst hT
    rw [asympRank_zero]
    positivity
  · exact (asympRank_le_rpow_tensorExponent hd T).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd)
        (tensorExponent_le_supExponent hd hT))

/-- Key inequality for Lemma 19: if `d₀ ≥ 2` and `d₀ ^ k ≤ d < d₀ ^ (k + 1)` with `k ≥ 1`, then
`k * σ(d₀) ≤ (k + 1) * σ(d)`. -/
theorem mul_supExponent_le_of_pow_le_lt {d₀ d k : ℕ} (hd₀ : 2 ≤ d₀) (hk : 1 ≤ k)
    (hle : d₀ ^ k ≤ d) (hlt : d < d₀ ^ (k + 1)) :
    (k : ℝ) * supExponent F d₀ ≤ ((k : ℝ) + 1) * supExponent F d := by
  have hd2 : 2 ≤ d := by
    have : 2 ≤ d₀ ^ k := le_trans hd₀ (Nat.le_self_pow (by omega) d₀)
    omega
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt_sup : supExponent F d₀ - ε / k < supExponent F d₀ := by
    have : 0 < ε / k := div_pos hε (by positivity)
    linarith
  obtain ⟨σ, ⟨T, hT, rfl⟩, hσ⟩ :=
    exists_lt_of_lt_csSup (nonempty_exponent_set (F := F) (by omega)) hlt_sup
  let Tk : Tensor F (Fin (d₀ ^ k)) (Fin (d₀ ^ k)) (Fin (d₀ ^ k)) :=
    Tensor.reindex finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv (Tensor.tpow k T)
  let Td : Tensor F (Fin d) (Fin d) (Fin d) := padTensor hle Tk
  have hR_Td : asympRank Td = asympRank T ^ k := by
    rw [asympRank_padTensor, asympRank_reindex, asympRank_tpow]
  have hTd_le : asympRank Td ≤ (d : ℝ) ^ supExponent F d :=
    asympRank_le_rpow_supExponent (by omega) Td
  have hT_eq : asympRank T = (d₀ : ℝ) ^ tensorExponent T :=
    asympRank_eq_rpow_tensorExponent hd₀ hT
  have hd₀_gt1 : (1 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 1 < d₀)
  have hpow_le : (d₀ : ℝ) ^ ((k : ℝ) * tensorExponent T) ≤
      (d₀ : ℝ) ^ (((k : ℝ) + 1) * supExponent F d) := by
    have hlhs : (d₀ : ℝ) ^ ((k : ℝ) * tensorExponent T) = asympRank Td := by
      rw [hR_Td, hT_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    have hrhs : (d : ℝ) ^ supExponent F d ≤ (d₀ : ℝ) ^ (((k : ℝ) + 1) * supExponent F d) := by
      have hd_lt : (d : ℝ) ≤ (d₀ : ℝ) ^ ((k : ℝ) + 1) := by
        have h1 : (d : ℝ) ≤ (d₀ : ℝ) ^ (k + 1) := by exact_mod_cast hlt.le
        rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at h1
      calc (d : ℝ) ^ supExponent F d
          ≤ ((d₀ : ℝ) ^ ((k : ℝ) + 1)) ^ supExponent F d :=
            Real.rpow_le_rpow (Nat.cast_nonneg d) hd_lt (supExponent_nonneg (by omega))
        _ = (d₀ : ℝ) ^ (((k : ℝ) + 1) * supExponent F d) := by
            rw [← Real.rpow_mul (by positivity)]
    exact hlhs ▸ hTd_le.trans hrhs
  have hexp_le : (k : ℝ) * tensorExponent T ≤ ((k : ℝ) + 1) * supExponent F d :=
    (Real.rpow_le_rpow_left_iff hd₀_gt1).mp hpow_le
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hmul : (k : ℝ) * (supExponent F d₀ - ε / k) = (k : ℝ) * supExponent F d₀ - ε := by
    field_simp [hk_ne]
  have hmul_lt : (k : ℝ) * supExponent F d₀ - ε < (k : ℝ) * tensorExponent T := by
    rw [← hmul]
    exact mul_lt_mul_of_pos_left hσ (by positivity)
  linarith

end ExponentsSup

/-- **Lemma 19 (Existence of the limit exponent).** The limit `lim_{d → ∞} σ(d)` exists and
equals `sup_{d ≥ 1} σ(d)`. -/
theorem lemma19_tendsto_supExponent (F : Type*) [Field F] :
    Tendsto (supExponent F) atTop (𝓝 (⨆ d : ℕ, supExponent F (d + 1))) := by
  set L := ⨆ d : ℕ, supExponent F (d + 1)
  have hbdd : BddAbove (Set.range fun d : ℕ => supExponent F (d + 1)) :=
    ⟨2, by rintro _ ⟨d, rfl⟩; exact supExponent_le_two (Nat.succ_pos d)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L - ε / 2 < L := by linarith
  obtain ⟨_, ⟨d₀_pred, rfl⟩, hd₀_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  change L - ε / 2 < supExponent F (d₀_pred + 1) at hd₀_gt
  set d₀ := d₀_pred + 1
  by_cases hd₀2 : 2 ≤ d₀
  · obtain ⟨K, hK⟩ := exists_nat_gt (2 * supExponent F d₀ / ε)
    refine ⟨d₀ ^ (K + 1), fun d hd => ?_⟩
    have hd1 : 1 ≤ d := by
      have : 1 ≤ d₀ ^ (K + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hupper : supExponent F d ≤ L := by
      have hmem : supExponent F d = supExponent F ((d - 1) + 1) := by congr 1; omega
      rw [hmem]
      exact le_ciSup hbdd (d - 1)
    let k := Nat.log d₀ d
    have hk_ge : K + 1 ≤ k := by
      have := Nat.log_mono_right (b := d₀) hd
      rwa [Nat.log_pow (by omega : 1 < d₀)] at this
    have hk1 : 1 ≤ k := by omega
    have hle_pow : d₀ ^ k ≤ d := Nat.pow_log_le_self d₀ (by omega)
    have hlt_pow : d < d₀ ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) d
    have hkey := mul_supExponent_le_of_pow_le_lt (F := F) hd₀2 hk1 hle_pow hlt_pow
    have hK_lt : 2 * supExponent F d₀ / ε < (k : ℝ) :=
      hK.trans (by exact_mod_cast (by omega : K < k))
    have hgap : supExponent F d₀ / ((k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have h1 : 2 * supExponent F d₀ < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hK_lt
      nlinarith [supExponent_nonneg (F := F) (by omega : 1 ≤ d₀)]
    have hlower : supExponent F d₀ - ε / 2 < supExponent F d := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv : (k : ℝ) / ((k : ℝ) + 1) * supExponent F d₀ ≤ supExponent F d := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
        linarith
      have hdiff : supExponent F d₀ - (k : ℝ) / ((k : ℝ) + 1) * supExponent F d₀ =
          supExponent F d₀ / ((k : ℝ) + 1) := by
        field_simp [hkpos.ne']
        ring
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hd₀1 : d₀ = 1 := by omega
    have h1L : 1 ≤ L := (one_le_supExponent (F := F) (d := 2) le_rfl).trans (le_ciSup hbdd 1)
    rw [hd₀1, supExponent_one] at hd₀_gt
    refine ⟨2, fun d hd => ?_⟩
    have hupper : supExponent F d ≤ L := by
      have hmem : supExponent F d = supExponent F ((d - 1) + 1) := by congr 1; omega
      rw [hmem]
      exact le_ciSup hbdd (d - 1)
    have hlower : 1 ≤ supExponent F d := one_le_supExponent hd
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ### Matrix multiplication exponent `ω` -/

/-- The `2 × 2` matrix multiplication tensor in `F^{4 × 4 × 4}`. -/
def mm2Tensor (F : Type*) [Zero F] [One F] : Tensor F (Fin 4) (Fin 4) (Fin 4) :=
  Tensor.reindex finProdFinEquiv finProdFinEquiv finProdFinEquiv (Tensor.mm 2 2 2)

/-- `mm2Tensor F` is nonzero. -/
theorem mm2Tensor_ne_zero (F : Type*) [Field F] : mm2Tensor F ≠ 0 := by
  intro h0
  let p0 : Fin 4 := finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))
  have hev := congrFun (congrFun (congrFun h0 p0) p0) p0
  simp [mm2Tensor, p0, Tensor.mm_apply] at hev

/-- The exponent `ω` of square matrix multiplication: `ω = 2 σ(MM_2)`. -/
noncomputable def omega (F : Type*) [Field F] : ℝ :=
  2 * tensorExponent (mm2Tensor F)

/-- `ω = log_2(R̃(MM_2))`. -/
theorem omega_eq_logb_two (F : Type*) [Field F] :
    omega F = Real.logb 2 (asympRank (Tensor.mm 2 2 2 : Tensor F _ _ _)) := by
  rw [omega, tensorExponent_eq_logb (by norm_num) (mm2Tensor_ne_zero F)]
  rw [mm2Tensor, asympRank_reindex]
  simp only [Real.logb, Nat.cast_ofNat]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]

/-- `R̃(MM_2) = 2 ^ ω`. -/
theorem asympRank_mm2_eq_rpow_omega (F : Type*) [Field F] :
    asympRank (Tensor.mm 2 2 2 : Tensor F _ _ _) = (2 : ℝ) ^ omega F := by
  rw [omega_eq_logb_two]
  have hne : (Tensor.mm 2 2 2 : Tensor F _ _ _) ≠ 0 := by
    intro h0
    have := congrFun (congrFun (congrFun h0 (0, 0)) (0, 0)) (0, 0)
    simp [Tensor.mm_apply] at this
  exact (Real.rpow_logb (by norm_num) (by norm_num)
    (by linarith [one_le_asympRank_of_ne_zero hne])).symm

/-- `2 ≤ ω` over every field. -/
theorem two_le_omega (F : Type*) [Field F] : 2 ≤ omega F := by
  rw [omega_eq_logb_two]
  have h4 : (4 : ℝ) ≤ asympRank (Tensor.mm 2 2 2 : Tensor F _ _ _) := by
    refine ge_of_tendsto (tendsto_asympRank (Tensor.mm 2 2 2 : Tensor F _ _ _)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hres : Tensor.IsRestriction (Tensor.mm (2 ^ k) (2 ^ k) (2 ^ k) : Tensor F _ _ _)
        (Tensor.tpow k (Tensor.mm 2 2 2)) :=
      Tensor.isRestriction_mm_pow_tpow 2 k
    have hlb : ((2 ^ k) ^ 2 : ℕ) ≤ tensorRank (Tensor.tpow k (Tensor.mm 2 2 2 : Tensor F _ _ _)) :=
      (sq_le_tensorRank_mm (F := F) (2 ^ k)).trans (tensorRank_le_of_isRestriction hres)
    have hlb' : ((4 : ℝ) ^ k) ≤
        (tensorRank (Tensor.tpow k (Tensor.mm 2 2 2 : Tensor F _ _ _)) : ℝ) := by
      have : ((2 ^ k) ^ 2 : ℕ) = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this] at hlb
      exact_mod_cast hlb
    calc (4 : ℝ) = ((4 : ℝ) ^ k) ^ (k : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
      _ ≤ (tensorRank (Tensor.tpow k (Tensor.mm 2 2 2 : Tensor F _ _ _)) : ℝ) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) hlb' (by positivity)
  calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := by
        rw [Real.logb_rpow (by norm_num) (by norm_num)]
    _ ≤ Real.logb 2 (asympRank (Tensor.mm 2 2 2 : Tensor F _ _ _)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact h4)

/-- Upper bound on the rank of `MM_n` in terms of `ω`: for every `ε > 0`, there is `C ≥ 1` such
that `R(MM_n) ≤ C * n ^ (ω + ε)` for all `n ≥ 1`. -/
theorem exists_const_tensorRank_mm_le (F : Type*) [Field F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (tensorRank (Tensor.mm n n n : Tensor F _ _ _) : ℝ) ≤ C * (n : ℝ) ^ (omega F + ε) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (omega F + ε) - (2 : ℝ) ^ omega F := by
    have : (2 : ℝ) ^ omega F < (2 : ℝ) ^ (omega F + ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_const_tensorRank_tpow_le (Tensor.mm 2 2 2 : Tensor F _ _ _) h2pos
  rw [asympRank_mm2_eq_rpow_omega, add_sub_cancel] at hbound
  refine ⟨C₀ * (2 : ℝ) ^ (omega F + ε), ?_, fun n hn => ?_⟩
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (omega F + ε) :=
      Real.one_le_rpow (by norm_num) (by linarith [two_le_omega F])
    nlinarith
  · let m := Nat.log 2 n + 1
    have hnm : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have hres : Tensor.IsRestriction (Tensor.mm n n n : Tensor F _ _ _)
        (Tensor.tpow m (Tensor.mm 2 2 2)) :=
      (Tensor.isRestriction_mm_of_le hnm).trans (Tensor.isRestriction_mm_pow_tpow 2 m)
    have h1 : (tensorRank (Tensor.mm n n n : Tensor F _ _ _) : ℝ) ≤
        C₀ * ((2 : ℝ) ^ (omega F + ε)) ^ m :=
      (Nat.cast_le.mpr (tensorRank_le_of_isRestriction hres)).trans (hbound m)
    have h2 : ((2 : ℝ) ^ (omega F + ε)) ^ m =
        (2 : ℝ) ^ (omega F + ε) * ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) ^ (omega F + ε) := by
      simp only [m, pow_succ', Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have h3 : ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h4 : ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) ^ (omega F + ε) ≤ (n : ℝ) ^ (omega F + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by linarith [two_le_omega F])
    calc (tensorRank (Tensor.mm n n n : Tensor F _ _ _) : ℝ)
        ≤ C₀ * ((2 : ℝ) ^ (omega F + ε) * ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) ^ (omega F + ε)) := by
          rwa [h2] at h1
      _ = C₀ * (2 : ℝ) ^ (omega F + ε) * ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) ^ (omega F + ε) := by ring
      _ ≤ C₀ * (2 : ℝ) ^ (omega F + ε) * (n : ℝ) ^ (omega F + ε) := by gcongr

/-- For every `d ≥ 1`, `tensorExponent 0 = 0`. -/
theorem tensorExponent_zero {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) :
    tensorExponent (0 : Tensor F (Fin d) (Fin d) (Fin d)) = 0 := by
  apply le_antisymm _ (tensorExponent_nonneg _)
  unfold tensorExponent
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with p hp
  have h0p : Tensor.tpow p (0 : Tensor F (Fin d) (Fin d) (Fin d)) = 0 := by
    funext x y z
    simp only [Tensor.tpow_apply, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [h0p, tensorRank_zero, Nat.cast_zero]
  positivity

/-- Two tensors with identical Kronecker-power ranks have equal exponents. -/
theorem tensorExponent_eq_of_forall_rank_eq {F : Type*} [Field F] {d : ℕ}
    {T₁ T₂ : Tensor F (Fin d) (Fin d) (Fin d)}
    (h : ∀ p : ℕ, tensorRank (Tensor.tpow p T₁) = tensorRank (Tensor.tpow p T₂)) :
    tensorExponent T₁ = tensorExponent T₂ := by
  unfold tensorExponent
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => exists_congr fun e => and_congr_right fun _ => ?_
  exact Filter.eventually_congr (Eventually.of_forall fun p => by rw [h p])

/-- Any sequence of `1 × 1 × 1` tensors has exponent `0`. -/
theorem seqExponent_eq_zero_of_size_eq_one {F : Type*} [Field F] {S : TensorSeq F}
    (hs : ∀ q : ℕ, S.size q = 1) : seqExponent S = 0 := by
  apply le_antisymm _ (seqExponent_nonneg S)
  unfold seqExponent
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, fun _ => 0, tendsto_const_nhds,
    Eventually.of_forall fun q => ?_⟩
  have hle : tensorRank (S.tensor q) ≤ 1 :=
    (tensorRank_le_sq (S.tensor q)).trans_eq (by rw [hs q]; norm_num)
  exact ((Nat.cast_le (α := ℝ)).mpr hle).trans_eq (by simp [hs q])

/-- Exposed equation for `supExponent F d`. -/
theorem supExponent_eq_sSup (F : Type*) [Field F] (d : ℕ) :
    supExponent F d =
      sSup {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d), T ≠ 0 ∧ σ = tensorExponent T} := by
  unfold supExponent; rfl

/-- Upper bound criterion for `supExponent F d`. -/
theorem supExponent_le_of_forall {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    (hb : ∀ T : Tensor F (Fin d) (Fin d) (Fin d), T ≠ 0 → tensorExponent T ≤ b) :
    supExponent F d ≤ b := by
  rw [supExponent_eq_sSup]
  refine csSup_le (nonempty_exponent_set (F := F) hd) ?_
  rintro _ ⟨T, hT, rfl⟩
  exact hb T hT

/-- Exposed equation for `omega F`. -/
theorem omega_eq_two_mul_tensorExponent (F : Type*) [Field F] :
    omega F = 2 * tensorExponent (mm2Tensor F) := by
  unfold omega; rfl

end Papers.lipics_itcs_2025_64
