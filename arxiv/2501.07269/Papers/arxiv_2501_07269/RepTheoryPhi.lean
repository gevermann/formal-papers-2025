module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.RepTheoryGen
public import Papers.arxiv_2501_07269.CountingBase
public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.Tactic.Ring

/-!
# The Module Homomorphism `Φ : V_k → V`, and `\label{le:modhom}`

This module constructs the complex permutation representation `V = ℂ[Wreath n k]` of `S_n`,
the `S_n`-module homomorphism `Φ : V_k → V` sending `v_T ↦ w_T` (`main.tex:285`), and proves:

* `phiMap_inclMap_genT_ne_zero` (`\label{le:nonzero}`, `main.tex:287-335`): for `0 ≤ l ≤ k`,
  `l ≠ 1`, `2 * k < n`, `Φ(t_l) ≠ 0` (constructed explicitly via `\label{fig:contribution}`).
* `card_wreath_val_filter_mem`: every element `x : ZMod n` lies in exactly `k / gcd n k` blocks
  of every `(n, k)`-wreath (`1 ≤ k ≤ n`).
* `range_phiMap`, `ker_phiMap` (`\label{le:modhom}`, `main.tex:339-350`): `range Φ = W` and
  `ker Φ = U_1^{(k)}` for `1 ≤ k`, `2 * k < n`.
* `wreathPermQuotEquiv`, `slicePermStabQuotEquiv`, `mem_wreathId_doubleCoset_one_iff`
  (`main.tex:354-356`): algebraic double-coset interpretation `V ≅ ℂ ↑_K^G`, `V_k ≅ ℂ ↑_H^G`,
  and identification of `w_{[k]_n}` with the trivial double coset `t = 1` in `H \ G / K`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 3 (lines
285–356), including `\label{le:nonzero}`, and `\label{le:modhom}`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

private lemma natCast_factorial_neZero (d : ℕ) : NeZero (d.factorial : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩

private lemma natCast_inj_of_one_le {n x y : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) (hEq : (x : ZMod n) = (y : ZMod n)) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : ((y - x : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub hlt.le, hEq, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp hz)
  · have hz : ((x - y : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub hgt.le, hEq, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp hz)

/-! ### 1. The Wreath Module `V` and Homomorphism `Φ : V_k → V` -/

/-- Complex permutation representation `V = ℂ[Wreath n k]` of `Equiv.Perm (ZMod n)`. -/
noncomputable def wreathRepZMod (n k : ℕ) [NeZero n] :
    Representation ℂ (Equiv.Perm (ZMod n)) (MonoidAlgebra ℂ (Wreath n k)) where
  toFun π := MonoidAlgebra.mapDomainLinearMap ℂ ℂ (fun ℱ : Wreath n k ↦ π • ℱ)
  map_one' := (MonoidAlgebra.basis (Wreath n k) ℂ).ext fun ℱ ↦ by simp
  map_mul' τ π := (MonoidAlgebra.basis (Wreath n k) ℂ).ext fun ℱ ↦ by simp [mul_smul]

@[simp]
theorem wreathRepZMod_apply_single (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (ℱ : Wreath n k) (c : ℂ) :
    wreathRepZMod n k π (MonoidAlgebra.single ℱ c) = MonoidAlgebra.single (π • ℱ) c := by
  simp [wreathRepZMod]

/-- Complex permutation representation `V = ℂ[Wreath n k]` of `Equiv.Perm (Fin n)`. -/
noncomputable def wreathRep (n k : ℕ) [NeZero n] :
    Representation ℂ (Equiv.Perm (Fin n)) (MonoidAlgebra ℂ (Wreath n k)) :=
  (wreathRepZMod n k).comp (permFinEquivZMod n).toMonoidHom

@[simp]
theorem wreathRep_apply_single (n k : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (ℱ : Wreath n k) (c : ℂ) :
    wreathRep n k σ (MonoidAlgebra.single ℱ c) =
      MonoidAlgebra.single (permFinEquivZMod n σ • ℱ) c :=
  wreathRepZMod_apply_single n k (permFinEquivZMod n σ) ℱ c

private lemma sliceRep_apply_eq (n l : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :
    sliceRep n l σ v = sliceRepZMod n l (permFinEquivZMod n σ) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single A c => simp

private lemma wreathRep_apply_eq (n k : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Wreath n k)) :
    wreathRep n k σ v = wreathRepZMod n k (permFinEquivZMod n σ) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single ℱ c => simp

/-- The complex wreath indicator vector `w_T = ∑_{T ∈ ℱ} e_ℱ ∈ ℂ[Wreath n k]`. -/
noncomputable def wVecComplex (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    MonoidAlgebra ℂ (Wreath n k) :=
  ∑ ℱ : Wreath n k, if T.1 ∈ ℱ.val then MonoidAlgebra.single ℱ 1 else 0

theorem wVecComplex_coeff (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) (ℱ : Wreath n k) :
    (wVecComplex n k T).coeff ℱ = if T.1 ∈ ℱ.val then 1 else 0 := by
  rw [wVecComplex, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ℱ]
  · by_cases hT : T.1 ∈ ℱ.val <;> simp [hT]
  · intro 𝒢 _ h𝒢
    split_ifs <;> simp [h𝒢]
  · simp

/-- The `S_n`-module homomorphism `Φ : V_k → V` sending `v_T ↦ w_T` (`main.tex:285`). -/
noncomputable def phiMap (n k : ℕ) [NeZero n] :
    MonoidAlgebra ℂ (Johnson.Slice (ZMod n) k) →ₗ[ℂ] MonoidAlgebra ℂ (Wreath n k) :=
  (sliceBasis n k).constr ℂ (wVecComplex n k)

@[simp]
theorem phiMap_apply_single (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    phiMap n k (sliceBasisVec n k T) = wVecComplex n k T := by
  rw [phiMap, ← sliceBasis_apply, Module.Basis.constr_basis]

theorem phiMap_equivariant_zmod (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) k)) :
    phiMap n k (sliceRepZMod n k π v) = wreathRepZMod n k π (phiMap n k v) := by
  have hcomp : phiMap n k ∘ₗ sliceRepZMod n k π = wreathRepZMod n k π ∘ₗ phiMap n k := by
    apply (sliceBasis n k).ext
    intro T
    simp only [LinearMap.comp_apply, sliceBasis_apply, sliceBasisVec_def,
      sliceRepZMod_apply_single]
    rw [← sliceBasisVec_def n k (permSlice π T), ← sliceBasisVec_def n k T,
      phiMap_apply_single, phiMap_apply_single, wVecComplex, wVecComplex, map_sum]
    simp_rw [apply_ite (wreathRepZMod n k π), map_zero, wreathRepZMod_apply_single]
    refine (Fintype.sum_equiv (MulAction.toPerm π)
      (fun ℱ : Wreath n k ↦ if T.1 ∈ ℱ.val then MonoidAlgebra.single (π • ℱ) 1 else 0)
      (fun ℱ : Wreath n k ↦ if (permSlice π T).1 ∈ ℱ.val then MonoidAlgebra.single ℱ 1 else 0)
      fun ℱ ↦ ?_).symm
    change (if T.1 ∈ ℱ.val then _ else _) =
      if (permSlice π T).1 ∈ (π • ℱ).val then _ else _
    simp only [permSlice_mem_smul_wreath_iff, MulAction.toPerm_apply]
  exact congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v) hcomp

theorem phiMap_equivariant (n k : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) k)) :
    phiMap n k (sliceRep n k σ v) = wreathRep n k σ (phiMap n k v) := by
  rw [sliceRep_apply_eq, wreathRep_apply_eq]
  exact phiMap_equivariant_zmod n k (permFinEquivZMod n σ) v

/-- `phiMap n k` bundled as a `Representation.IntertwiningMap`. -/
noncomputable def phiIntertwining (n k : ℕ) [NeZero n] :
    Representation.IntertwiningMap (sliceRep n k) (wreathRep n k) where
  toLinearMap := phiMap n k
  isIntertwining' σ := LinearMap.ext fun v ↦ phiMap_equivariant n k σ v

/-! ### 2. Nonvanishing of `Φ(t_l)` -/

private def contribNum (l k j : ℕ) : ℕ :=
  if j = 0 then 1
  else if j ≤ k then l + j
  else if j < k + l then 2 + (j - (k + 1))
  else l + k + 1 + (j - (k + l))

private lemma contribNum_bounds {n l k j : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) (h2k : 2 * k < n)
    (hj : j < n) :
    1 ≤ contribNum l k j ∧ contribNum l k j ≤ n := by
  dsimp only [contribNum]
  split_ifs <;> omega

private lemma contribNum_inj {l k j₁ j₂ : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (hEq : contribNum l k j₁ = contribNum l k j₂) :
    j₁ = j₂ := by
  dsimp only [contribNum] at hEq
  split_ifs at hEq <;> omega

private noncomputable def contribPerm (n l k : ℕ) [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) : Equiv.Perm (ZMod n) :=
  Equiv.ofBijective (fun z : ZMod n ↦ (contribNum l k z.val : ZMod n)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun z₁ z₂ hEq ↦ ?_, rfl⟩
    have hb₁ := contribNum_bounds hl2 hlk h2k (ZMod.val_lt z₁)
    have hb₂ := contribNum_bounds hl2 hlk h2k (ZMod.val_lt z₂)
    have hnum := natCast_inj_of_one_le hb₁.1 hb₁.2 hb₂.1 hb₂.2 hEq
    exact ZMod.val_injective n (contribNum_inj hl2 hlk hnum)

private lemma contribPerm_apply_lt {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) {j : ℕ} (hj : j < n) :
    contribPerm n l k hl2 hlk h2k (j : ZMod n) = (contribNum l k j : ZMod n) := by
  change ((contribNum l k (j : ZMod n).val : ℕ) : ZMod n) = _
  rw [ZMod.val_natCast_of_lt hj]

private def permSliceEquiv {α : Type*} {l : ℕ} (π : Equiv.Perm α) :
    Johnson.Slice α l ≃ Johnson.Slice α l where
  toFun := permSlice π
  invFun := permSlice π⁻¹
  left_inv A := by simp [← permSlice_mul]
  right_inv A := by simp [← permSlice_mul]

private lemma c2Perm_singleton_apply {n l : ℕ} (hl : 2 * l ≤ n) (i : Fin l) (z : ZMod n) :
    c2Perm n l {i} z = Equiv.swap ((i.1 + 1 : ℕ) : ZMod n) ((l + i.1 + 1 : ℕ) : ZMod n) z := by
  by_cases h1 : ∃ j : Fin l, z = ((j.1 + 1 : ℕ) : ZMod n)
  · obtain ⟨j, rfl⟩ := h1
    rw [c2Perm_apply_lo hl {i} j]
    by_cases hij : j = i
    · subst hij; simp [Equiv.swap_apply_left]
    · have hne1 : ((j.1 + 1 : ℕ) : ZMod n) ≠ ((i.1 + 1 : ℕ) : ZMod n) := fun h ↦
        hij (Fin.ext (by
          have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) h
          omega))
      have hne2 : ((j.1 + 1 : ℕ) : ZMod n) ≠ ((l + i.1 + 1 : ℕ) : ZMod n) := fun h ↦ by
        have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) h
        omega
      rw [ite_eq_right (Finset.mem_singleton.not.mpr hij),
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · by_cases h2 : ∃ j : Fin l, z = ((l + j.1 + 1 : ℕ) : ZMod n)
    · obtain ⟨j, rfl⟩ := h2
      rw [c2Perm_apply_hi hl {i} j]
      by_cases hij : j = i
      · subst hij; simp [Equiv.swap_apply_right]
      · have hne1 : ((l + j.1 + 1 : ℕ) : ZMod n) ≠ ((i.1 + 1 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) h
          omega
        have hne2 : ((l + j.1 + 1 : ℕ) : ZMod n) ≠ ((l + i.1 + 1 : ℕ) : ZMod n) := fun h ↦
          hij (Fin.ext (by
            have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) h
            omega))
        rw [ite_eq_right (Finset.mem_singleton.not.mpr hij),
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · push Not at h1 h2
      rw [c2Perm_apply_other {i} h1 h2]
      exact (Equiv.swap_apply_of_ne_of_ne (h1 i) (h2 i)).symm

/-- **Lemma `le:nonzero`** (`main.tex:287-335`): for `0 ≤ l ≤ k` with `1 ≤ k`, `l ≠ 1`, and
`2 * k < n`, `Φ(inclMap n l k (genT n l _)) ≠ 0`. -/
theorem phiMap_inclMap_genT_ne_zero {n l k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hlk : l ≤ k)
    (hl1 : l ≠ 1) (h2k : 2 * k < n) :
    phiMap n k (inclMap n l k (genT n l (by omega))) ≠ 0 := by
  by_cases hl0 : l = 0
  · subst hl0
    intro h0
    have hc := congrArg (fun v : MonoidAlgebra ℂ (Wreath n k) ↦ v.coeff (wreathId n k)) h0
    have hgt : genT n 0 (by omega) = sliceBasisVec n 0 ⟨∅, rfl⟩ := by
      rw [genT_eq_sum_finset]
      have huniq : ∀ s : Finset (Fin 0), s = ∅ := fun s ↦ by
        ext i; exact Fin.elim0 i
      rw [Finset.sum_eq_single ∅ (fun s _ hs ↦ absurd (huniq s) hs)
        (fun h ↦ absurd (Finset.mem_univ ∅) h)]
      simp only [Finset.card_empty, pow_zero, one_smul]
      congr 1
      exact Subtype.ext (Finset.card_eq_zero.mp (permSlice _ _).2)
    have hcoeff : (phiMap n k (inclMap n 0 k (genT n 0 (by omega)))).coeff (wreathId n k) =
        ((n.choose k : ℂ)⁻¹) * ((n / Nat.gcd n k : ℕ) : ℂ) := by
      rw [hgt, inclMap_apply_single, Nat.sub_zero, Nat.sub_zero, map_smul, map_sum]
      simp_rw [apply_ite (phiMap n k), map_zero, phiMap_apply_single,
        MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        smul_eq_mul]
      congr 1
      have hall : ∀ B : Johnson.Slice (ZMod n) k,
          (if (∅ : Finset (ZMod n)) ⊆ B.1 then wVecComplex n k B else 0).coeff (wreathId n k) =
            if B.1 ∈ (wreathId n k).val then (1 : ℂ) else 0 := fun B ↦ by
        rw [ite_eq_left (Finset.empty_subset _), wVecComplex_coeff]
      simp_rw [hall]
      have hcard : #(Finset.univ.filter fun B : Johnson.Slice (ZMod n) k ↦
          B.1 ∈ (wreathId n k).val) = n / Nat.gcd n k := by
        rw [← card_wreath_val hk1 (by omega : k ≤ n) (wreathId n k)]
        refine Finset.card_bij (fun B _ ↦ B.1) (fun B hB ↦ (Finset.mem_filter.mp hB).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun S hS ↦
          ⟨⟨S, card_mem_wreath_val (by omega) hS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
      rw [Finset.sum_boole, hcard]
    rw [hcoeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rcases mul_eq_zero.mp hc with h1 | h2
    · rw [inv_eq_zero, Nat.cast_eq_zero] at h1
      exact (Nat.choose_pos (by omega : k ≤ n)).ne' h1
    · rw [Nat.cast_eq_zero] at h2
      exact (div_pos_of_dvd (Nat.gcd_dvd_left n k)).ne' h2
  · have hl2 : 2 ≤ l := by omega
    let π' := contribPerm n l k hl2 hlk h2k
    let ℱ' := wreathObj n k π'
    let A₀ := baseInterval n l (by omega)
    have hc_ne : ((n - l).choose (k - l) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    intro h0
    have h0' : (((n - l).choose (k - l) : ℂ) •
        phiMap n k (inclMap n l k (genT n l (by omega)))).coeff ℱ' = 0 := by
      rw [h0, smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hexp : (((n - l).choose (k - l) : ℂ) •
        phiMap n k (inclMap n l k (genT n l (by omega)))).coeff ℱ' =
        ∑ s : Finset (Fin l), (-1 : ℂ) ^ s.card *
          ∑ B : Johnson.Slice (ZMod n) k,
            if A₀.1 ⊆ B.1 ∧ (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0 := by
      rw [genT_eq_sum_finset, inclMap_def, LinearMap.smul_apply, map_smul, smul_smul,
        mul_inv_cancel₀ hc_ne, one_smul, map_sum, map_sum, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      congr 1
      rw [upSumMap_apply_single, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine (Fintype.sum_equiv (permSliceEquiv (c2Perm n l s))
        (fun B ↦ if A₀.1 ⊆ B.1 ∧ (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0)
        (fun C ↦ (phiMap n k (if (permSlice (c2Perm n l s) A₀).1 ⊆ C.1
          then sliceBasisVec n k C else 0)).coeff ℱ') fun B ↦ ?_).symm
      change (if A₀.1 ⊆ B.1 ∧ (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0) =
        (phiMap n k (if (permSlice (c2Perm n l s) A₀).1 ⊆
          (permSlice (c2Perm n l s) B).1 then sliceBasisVec n k (permSlice (c2Perm n l s) B)
          else 0)).coeff ℱ'
      have hsub : (permSlice (c2Perm n l s) A₀).1 ⊆ (permSlice (c2Perm n l s) B).1 ↔
          A₀.1 ⊆ B.1 := by
        simp [permSlice_val, Finset.map_subset_map]
      simp only [hsub]
      by_cases hAB : A₀.1 ⊆ B.1
      · simp only [hAB, ↓reduceIte, true_and, phiMap_apply_single, wVecComplex_coeff]
      · simp [hAB]
    rw [hexp] at h0'
    simp_rw [Finset.mul_sum] at h0'
    rw [Finset.sum_comm] at h0'
    let i0 : Fin l := ⟨0, by omega⟩
    let B_has : Finset (Johnson.Slice (ZMod n) k) :=
      Finset.univ.filter fun B ↦ A₀.1 ⊆ B.1 ∧ ((l + 1 : ℕ) : ZMod n) ∈ B.1
    let B_no : Finset (Johnson.Slice (ZMod n) k) :=
      Finset.univ.filter fun B ↦ A₀.1 ⊆ B.1 ∧ ((l + 1 : ℕ) : ZMod n) ∉ B.1
    have hsplit : ∀ B : Johnson.Slice (ZMod n) k,
        (∑ s : Finset (Fin l), (-1 : ℂ) ^ s.card *
          if A₀.1 ⊆ B.1 ∧ (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0) =
        if A₀.1 ⊆ B.1 then
          ∑ s : Finset (Fin l), (-1 : ℂ) ^ s.card *
            if (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0
        else 0 := fun B ↦ by
      by_cases hAB : A₀.1 ⊆ B.1
      · rw [ite_eq_left hAB]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [hAB]
      · rw [ite_eq_right hAB]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hAB]
    simp_rw [hsplit] at h0'
    have hsum_has : ∀ B ∈ B_has,
        (∑ s : Finset (Fin l), (-1 : ℂ) ^ s.card *
          if (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0) = 0 := by
      intro B hB
      obtain ⟨hAB, hl1B⟩ := (Finset.mem_filter.mp hB).2
      have h1B : (1 : ZMod n) ∈ B.1 := hAB ((mem_baseInterval_iff (by omega) 1).mpr
        ⟨1, le_rfl, by omega, by simp⟩)
      let A0 : Finset (Finset (Fin l)) := Finset.univ.filter fun s ↦ i0 ∈ s
      let B0 : Finset (Finset (Fin l)) := Finset.univ.filter fun s ↦ i0 ∉ s
      have hpart0 : A0 ∪ B0 = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A0, B0]
        tauto
      have hdisj0 : Disjoint A0 B0 := by
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_filter, A0, B0] at h1 h2; exact h2.2 h1.2
      have hBij : ∑ s ∈ A0, (-1 : ℂ) ^ s.card *
            (if (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0) =
          ∑ s ∈ B0, (-1 : ℂ) ^ (insert i0 s).card *
            (if (permSlice (c2Perm n l (insert i0 s)) B).1 ∈ ℱ'.val then 1 else 0) := by
        refine Finset.sum_bij (fun s _ ↦ s.erase i0)
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i0 _⟩)
          (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
            rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, hEq])
          (fun s hs ↦ ⟨insert i0 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_insert_self _ _⟩, Finset.erase_insert (Finset.mem_filter.mp hs).2⟩)
          (fun s hs ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp hs).2])
      rw [← hpart0, Finset.sum_union hdisj0, hBij, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_not : i0 ∉ s := (Finset.mem_filter.mp hs).2
      have hsym : insert i0 s = symmDiff {i0} s := by
        ext j; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases hj : j = i0
        · subst hj; simp [hs_not]
        · simp [hj]
      have hmul : c2Perm n l (insert i0 s) = genTransp n l i0 * c2Perm n l s := by
        rw [hsym, ← c2Perm_mul_symmDiff (by omega : 2 * l ≤ n) {i0} s,
          ← genTransp_eq_c2Perm_singleton (by omega : 2 * l ≤ n) i0]
      have hfixB : (permSlice (genTransp n l i0) B).1 = B.1 := by
        ext z
        rw [permSlice_val, Finset.mem_map_equiv,
          genTransp_eq_c2Perm_singleton (by omega : 2 * l ≤ n) i0]
        change (c2Perm n l {i0})⁻¹ z ∈ B.1 ↔ z ∈ B.1
        rw [c2Perm_inv (by omega : 2 * l ≤ n),
          c2Perm_singleton_apply (by omega : 2 * l ≤ n) i0 z]
        simp only [i0, zero_add, add_zero, Nat.cast_one]
        by_cases hz1 : z = (1 : ZMod n)
        · subst hz1; rw [Equiv.swap_apply_left]; exact iff_of_true hl1B h1B
        · by_cases hz2 : z = ((l + 1 : ℕ) : ZMod n)
          · subst hz2; rw [Equiv.swap_apply_right]; exact iff_of_true h1B hl1B
          · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
      have hslice_eq : permSlice (c2Perm n l (insert i0 s)) B = permSlice (c2Perm n l s) B := by
        have hcomm : genTransp n l i0 * c2Perm n l s = c2Perm n l s * genTransp n l i0 := by
          rw [← hmul, hsym, symmDiff_comm,
            ← c2Perm_mul_symmDiff (by omega : 2 * l ≤ n) s {i0},
            ← genTransp_eq_c2Perm_singleton (by omega : 2 * l ≤ n) i0]
        rw [hmul, hcomm, permSlice_mul]
        exact congrArg (permSlice (c2Perm n l s)) (Subtype.ext hfixB)
      rw [hslice_eq, Finset.card_insert_of_notMem hs_not, pow_succ]
      ring
    let allB := Finset.univ.filter fun B : Johnson.Slice (ZMod n) k ↦ A₀.1 ⊆ B.1
    have hallB : allB = B_has ∪ B_no := by
      ext B
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, allB, B_has, B_no]
      tauto
    have hdisjB : Disjoint B_has B_no := by
      rw [Finset.disjoint_left]; intro B h1 h2
      simp only [Finset.mem_filter, B_has, B_no] at h1 h2; exact h2.2.2 h1.2.2
    have hsum_filt : (∑ B : Johnson.Slice (ZMod n) k,
          if A₀.1 ⊆ B.1 then ∑ s : Finset (Fin l), (-1 : ℂ) ^ s.card *
            (if (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0) else 0) =
        ∑ B ∈ B_no, ∑ s : Finset (Fin l), (-1 : ℂ) ^ s.card *
          (if (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val then 1 else 0) := by
      rw [← Finset.sum_filter, show (Finset.univ.filter fun B : Johnson.Slice (ZMod n) k ↦
          A₀.1 ⊆ B.1) = allB from rfl, hallB, Finset.sum_union hdisjB,
        Finset.sum_eq_zero hsum_has, zero_add]
    rw [hsum_filt] at h0'
    let B0_fin : Finset (ZMod n) :=
      A₀.1 ∪ (Finset.Icc (2 * l + 1) (l + k)).image (fun i : ℕ ↦ (i : ZMod n))
    have hB0_card : B0_fin.card = k := by
      have hdisj_i : Disjoint A₀.1
          ((Finset.Icc (2 * l + 1) (l + k)).image (fun i : ℕ ↦ (i : ZMod n))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [mem_baseInterval_iff] at hz1
        simp only [Finset.mem_image, Finset.mem_Icc] at hz2
        obtain ⟨x, hx1, hxl, rfl⟩ := hz1
        obtain ⟨y, hy, hEq⟩ := hz2
        have := natCast_inj_of_one_le hx1 (by omega) (by omega) (by omega) hEq.symm
        omega
      rw [Finset.card_union_of_disjoint hdisj_i, A₀.2, Finset.card_image_of_injOn]
      · simp only [Nat.card_Icc]; omega
      · intro x hx y hy hEq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
        exact natCast_inj_of_one_le (by omega) (by omega) (by omega) (by omega) hEq
    let B0 : Johnson.Slice (ZMod n) k := ⟨B0_fin, hB0_card⟩
    have hB0_mem : B0 ∈ B_no := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left, ?_⟩
      change ((l + 1 : ℕ) : ZMod n) ∉ B0_fin
      rw [Finset.mem_union, mem_baseInterval_iff]
      simp only [Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      refine ⟨fun x hx1 hxl hEq ↦ ?_, fun y hy hEq ↦ ?_⟩
      · have := natCast_inj_of_one_le (n := n) (by omega) (by omega) hx1 (by omega) hEq
        omega
      · have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) hEq
        omega
    have hpi0 : π' (0 : ZMod n) = (1 : ZMod n) := by
      have h0' := contribPerm_apply_lt hl2 hlk h2k (Nat.pos_of_ne_zero (NeZero.ne n)) (j := 0)
      simpa [π', contribNum] using h0'
    have hpi1 : π' (1 : ZMod n) = ((l + 1 : ℕ) : ZMod n) := by
      have h1' := contribPerm_apply_lt hl2 hlk h2k (by omega : 1 < n) (j := 1)
      simpa [π', contribNum, show 1 ≤ k by omega] using h1'
    have hpi2 : π' (2 : ZMod n) = ((l + 2 : ℕ) : ZMod n) := by
      have h2' := contribPerm_apply_lt hl2 hlk h2k (by omega : 2 < n) (j := 2)
      simpa [π', contribNum, show 2 ≤ k by omega] using h2'
    have hpik1 : π' ((k + 1 : ℕ) : ZMod n) = (2 : ZMod n) := by
      have hk1' := contribPerm_apply_lt hl2 hlk h2k (by omega : k + 1 < n) (j := k + 1)
      simpa [π', contribNum, show ¬ k + 1 ≤ k by omega, show k + 1 < k + l by omega] using hk1'
    have hpi_blk : ∀ t : ℕ, 1 ≤ t → t ≤ k → π' (t : ZMod n) = ((l + t : ℕ) : ZMod n) :=
      fun t ht1 htk ↦ by
        have ht' := contribPerm_apply_lt hl2 hlk h2k (by omega : t < n) (j := t)
        simpa [π', contribNum, show t ≠ 0 by omega, htk] using ht'
    have huniq : ∀ B ∈ B_no, ∀ s : Finset (Fin l),
        (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val → B = B0 ∧ s = Finset.univ := by
      intro B hB s hsℱ
      obtain ⟨hAB, hl1B⟩ := (Finset.mem_filter.mp hB).2
      have h1B : (1 : ZMod n) ∈ B.1 := hAB ((mem_baseInterval_iff (by omega) 1).mpr
        ⟨1, le_rfl, by omega, by simp⟩)
      have h2B : (2 : ZMod n) ∈ B.1 := hAB ((mem_baseInterval_iff (by omega) 2).mpr
        ⟨2, by omega, hl2, by simp⟩)
      let D := (permSlice (c2Perm n l s) B).1
      have h1_xor_l1 : ((1 : ZMod n) ∈ D ∧ ((l + 1 : ℕ) : ZMod n) ∉ D) ∨
          (((l + 1 : ℕ) : ZMod n) ∈ D ∧ (1 : ZMod n) ∉ D) := by
        have hiff1 : (1 : ZMod n) ∈ D ↔ i0 ∉ s := by
          dsimp only [D]
          rw [permSlice_val, Finset.mem_map_equiv]
          change (c2Perm n l s)⁻¹ (1 : ZMod n) ∈ B.1 ↔ _
          rw [c2Perm_inv (by omega)]
          have hlo : c2Perm n l s (1 : ZMod n) =
              if i0 ∈ s then ((l + 1 : ℕ) : ZMod n) else (1 : ZMod n) := by
            have h := c2Perm_apply_lo (by omega : 2 * l ≤ n) s i0
            simpa only [show i0.1 = 0 from rfl, zero_add, add_zero, Nat.cast_one] using h
          rw [hlo]
          by_cases his : i0 ∈ s
          · rw [ite_eq_left his]; exact iff_of_false hl1B (not_not.mpr his)
          · rw [ite_eq_right his]; exact iff_of_true h1B his
        have hiffl1 : ((l + 1 : ℕ) : ZMod n) ∈ D ↔ i0 ∈ s := by
          dsimp only [D]
          rw [permSlice_val, Finset.mem_map_equiv]
          change (c2Perm n l s)⁻¹ ((l + 1 : ℕ) : ZMod n) ∈ B.1 ↔ _
          rw [c2Perm_inv (by omega)]
          have hhi : c2Perm n l s ((l + 1 : ℕ) : ZMod n) =
              if i0 ∈ s then (1 : ZMod n) else ((l + 1 : ℕ) : ZMod n) := by
            have h := c2Perm_apply_hi (by omega : 2 * l ≤ n) s i0
            simpa only [show i0.1 = 0 from rfl, zero_add, add_zero, Nat.cast_one] using h
          rw [hhi]
          by_cases his : i0 ∈ s
          · rw [ite_eq_left his]; exact iff_of_true h1B his
          · rw [ite_eq_right his]; exact iff_of_false hl1B his
        by_cases his : i0 ∈ s
        · right; exact ⟨hiffl1.mpr his, fun h ↦ absurd (hiff1.mp h) (not_not.mpr his)⟩
        · left; exact ⟨hiff1.mpr his, fun h ↦ absurd (hiffl1.mp h) his⟩
      have h2_or_l2 : (2 : ZMod n) ∈ D ∨ ((l + 2 : ℕ) : ZMod n) ∈ D := by
        let i1 : Fin l := ⟨1, by omega⟩
        dsimp only [D]
        rw [permSlice_val, Finset.mem_map_equiv, Finset.mem_map_equiv]
        change (c2Perm n l s)⁻¹ (2 : ZMod n) ∈ B.1 ∨
          (c2Perm n l s)⁻¹ ((l + 2 : ℕ) : ZMod n) ∈ B.1
        rw [c2Perm_inv (by omega)]
        by_cases his1 : i1 ∈ s
        · right
          have hhi := c2Perm_apply_hi (by omega : 2 * l ≤ n) s i1
          simp only [i1, Nat.add_assoc, show 1 + 1 = 2 by rfl] at hhi
          rw [hhi, ite_eq_left his1]
          exact h2B
        · left
          have hlo := c2Perm_apply_lo (by omega : 2 * l ≤ n) s i1
          simp only [i1, show 1 + 1 = 2 by rfl, Nat.cast_ofNat] at hlo
          rw [hlo, ite_eq_right his1]
          exact h2B
      rw [wreathObj_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock] at hsℱ
      obtain ⟨j, hjD⟩ := hsℱ
      let c : ZMod n := j * (k : ZMod n)
      have h0_mem : (0 : ZMod n) ∈ Finset.cyclicShiftBlock n k c ↔ (1 : ZMod n) ∈ D := by
        dsimp only [D]
        rw [← hpi0, ← hjD, Finset.mem_map_equiv]
        change _ ↔ π'.symm (π' 0) ∈ Finset.cyclicShiftBlock n k c
        rw [Equiv.symm_apply_apply]
      have h1_mem : (1 : ZMod n) ∈ Finset.cyclicShiftBlock n k c ↔
          ((l + 1 : ℕ) : ZMod n) ∈ D := by
        dsimp only [D]
        rw [← hpi1, ← hjD, Finset.mem_map_equiv]
        change _ ↔ π'.symm (π' 1) ∈ Finset.cyclicShiftBlock n k c
        rw [Equiv.symm_apply_apply]
      have h2_mem : (2 : ZMod n) ∈ Finset.cyclicShiftBlock n k c ↔
          ((l + 2 : ℕ) : ZMod n) ∈ D := by
        dsimp only [D]
        rw [← hpi2, ← hjD, Finset.mem_map_equiv]
        change _ ↔ π'.symm (π' 2) ∈ Finset.cyclicShiftBlock n k c
        rw [Equiv.symm_apply_apply]
      have hk1_mem : ((k + 1 : ℕ) : ZMod n) ∈ Finset.cyclicShiftBlock n k c ↔
          (2 : ZMod n) ∈ D := by
        dsimp only [D]
        rw [← hpik1, ← hjD, Finset.mem_map_equiv]
        change _ ↔ π'.symm (π' ((k + 1 : ℕ) : ZMod n)) ∈ Finset.cyclicShiftBlock n k c
        rw [Equiv.symm_apply_apply]
      have hc0 : c = 0 := by
        rcases h1_xor_l1 with ⟨h1D, hl1D⟩ | ⟨hl1D, h1D⟩
        · have h0_in : (0 : ZMod n) ∈ Finset.cyclicShiftBlock n k c := h0_mem.mpr h1D
          have h1_out : (1 : ZMod n) ∉ Finset.cyclicShiftBlock n k c := fun h ↦ hl1D (h1_mem.mp h)
          rw [Finset.mem_cyclicShiftBlock] at h0_in
          obtain ⟨t, ⟨ht1, htk⟩, ht_eq⟩ := h0_in
          have htk_eq : t = k := by
            by_contra htne
            apply h1_out
            rw [Finset.mem_cyclicShiftBlock]
            refine ⟨t + 1, ⟨by omega, by omega⟩, ?_⟩
            rw [Nat.cast_add_one, ← add_assoc, ht_eq, zero_add]
          have hck : c + (k : ZMod n) = 0 := htk_eq ▸ ht_eq
          exfalso
          rcases h2_or_l2 with h2D | hl2D
          · have hk1_in := hk1_mem.mpr h2D
            rw [Finset.mem_cyclicShiftBlock] at hk1_in
            obtain ⟨b, ⟨hb1, hbk⟩, hb_eq⟩ := hk1_in
            have hdiff : (b : ZMod n) = ((2 * k + 1 : ℕ) : ZMod n) := by
              calc
                (b : ZMod n) = (c + (k : ZMod n)) + (b : ZMod n) := by rw [hck, zero_add]
                _ = (c + (b : ZMod n)) + (k : ZMod n) := by ring
                _ = ((k + 1 : ℕ) : ZMod n) + (k : ZMod n) := by rw [hb_eq]
                _ = ((2 * k + 1 : ℕ) : ZMod n) := by push_cast; ring
            have := natCast_inj_of_one_le (n := n) hb1 (by omega) (by omega) (by omega) hdiff
            omega
          · have h2_in := h2_mem.mpr hl2D
            rw [Finset.mem_cyclicShiftBlock] at h2_in
            obtain ⟨b, ⟨hb1, hbk⟩, hb_eq⟩ := h2_in
            have hdiff : (b : ZMod n) = ((k + 2 : ℕ) : ZMod n) := by
              calc
                (b : ZMod n) = (c + (k : ZMod n)) + (b : ZMod n) := by rw [hck, zero_add]
                _ = (c + (b : ZMod n)) + (k : ZMod n) := by ring
                _ = (2 : ZMod n) + (k : ZMod n) := by rw [hb_eq]
                _ = ((k + 2 : ℕ) : ZMod n) := by push_cast; ring
            have := natCast_inj_of_one_le (n := n) hb1 (by omega) (by omega) (by omega) hdiff
            omega
        · have h1_in : (1 : ZMod n) ∈ Finset.cyclicShiftBlock n k c := h1_mem.mpr hl1D
          have h0_out : (0 : ZMod n) ∉ Finset.cyclicShiftBlock n k c := fun h ↦ h1D (h0_mem.mp h)
          rw [Finset.mem_cyclicShiftBlock] at h1_in
          obtain ⟨t, ⟨ht1, htk⟩, ht_eq⟩ := h1_in
          have ht1_eq : t = 1 := by
            by_contra htne
            apply h0_out
            rw [Finset.mem_cyclicShiftBlock]
            refine ⟨t - 1, ⟨by omega, by omega⟩, ?_⟩
            have hcsub : c + ((t - 1 : ℕ) : ZMod n) + 1 = c + (t : ZMod n) := by
              rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel ht1]
            exact add_right_cancel (hcsub.trans (ht_eq.trans (zero_add 1).symm))
          subst ht1_eq
          exact add_right_cancel (b := (1 : ZMod n)) (by simpa using ht_eq)
      have hjc : j * (k : ZMod n) = 0 := hc0
      have hD_eq : D = (Finset.Icc (l + 1) (l + k)).image (fun i : ℕ ↦ (i : ZMod n)) := by
        ext z
        dsimp only [D]
        rw [← hjD, Finset.mem_map, Equiv.coe_toEmbedding]
        simp only [Finset.mem_cyclicShiftBlock, hjc, zero_add, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨x, ⟨t, ⟨ht1, htk⟩, rfl⟩, rfl⟩
          exact ⟨l + t, ⟨by omega, by omega⟩, (hpi_blk t ht1 htk).symm⟩
        · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
          refine ⟨((i - l : ℕ) : ZMod n), ⟨i - l, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
          rw [hpi_blk (i - l) (by omega) (by omega)]
          congr 1; omega
      have hs_univ : s = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro i
        by_contra hi_not
        have hii : ((i.1 + 1 : ℕ) : ZMod n) ∈ D := by
          dsimp only [D]
          rw [permSlice_val, Finset.mem_map_equiv]
          change (c2Perm n l s)⁻¹ ((i.1 + 1 : ℕ) : ZMod n) ∈ B.1
          rw [c2Perm_inv (by omega), c2Perm_apply_lo (by omega : 2 * l ≤ n) s i,
            ite_eq_right hi_not]
          exact hAB ((mem_baseInterval_iff (by omega) _).mpr ⟨i.1 + 1, by omega, by omega, rfl⟩)
        rw [hD_eq, Finset.mem_image] at hii
        obtain ⟨x, hx, hx_eq⟩ := hii
        rw [Finset.mem_Icc] at hx
        have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) hx_eq
        omega
      have hB_sub_nohi : ∀ i : Fin l, ((l + i.1 + 1 : ℕ) : ZMod n) ∉ B.1 := by
        intro i hmem
        have hii : ((i.1 + 1 : ℕ) : ZMod n) ∈ D := by
          dsimp only [D]
          rw [permSlice_val, Finset.mem_map_equiv]
          change (c2Perm n l s)⁻¹ ((i.1 + 1 : ℕ) : ZMod n) ∈ B.1
          rw [c2Perm_inv (by omega), c2Perm_apply_lo (by omega : 2 * l ≤ n) s i,
            ite_eq_left (hs_univ ▸ Finset.mem_univ i)]
          exact hmem
        rw [hD_eq, Finset.mem_image] at hii
        obtain ⟨x, hx, hx_eq⟩ := hii
        rw [Finset.mem_Icc] at hx
        have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) hx_eq
        omega
      have hB_eq : B = B0 := by
        apply Subtype.ext
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [B.2, B0.2])
        rw [Finset.mem_union, mem_baseInterval_iff, Finset.mem_image]
        by_cases hz_in : ∃ i : Fin l, z = ((i.1 + 1 : ℕ) : ZMod n)
        · obtain ⟨i, rfl⟩ := hz_in
          left; exact ⟨i.1 + 1, by omega, by omega, rfl⟩
        · by_cases hz_hi : ∃ i : Fin l, z = ((l + i.1 + 1 : ℕ) : ZMod n)
          · obtain ⟨i, rfl⟩ := hz_hi; exact absurd hz (hB_sub_nohi i)
          · push Not at hz_in hz_hi
            have hzD : z ∈ D := by
              dsimp only [D]
              rw [permSlice_val, Finset.mem_map_equiv]
              change (c2Perm n l s)⁻¹ z ∈ B.1
              rw [c2Perm_inv (by omega), c2Perm_apply_other s hz_in hz_hi]
              exact hz
            rw [hD_eq, Finset.mem_image] at hzD
            obtain ⟨x, hx, rfl⟩ := hzD
            rw [Finset.mem_Icc] at hx
            have hx_gt : 2 * l + 1 ≤ x := by
              by_contra hle
              have hx_lt : x - (l + 1) < l := by omega
              exact hz_hi ⟨x - (l + 1), hx_lt⟩ (by congr 1; dsimp only; omega)
            right
            exact ⟨x, Finset.mem_Icc.mpr ⟨hx_gt, hx.2⟩, rfl⟩
      exact ⟨hB_eq, hs_univ⟩
    have hB0_valid : (permSlice (c2Perm n l Finset.univ) B0).1 ∈ ℱ'.val := by
      have hD_eq : (permSlice (c2Perm n l Finset.univ) B0).1 =
          (Finset.cyclicShiftBlock n k 0).map π'.toEmbedding := by
        ext z
        rw [permSlice_val, Finset.mem_map_equiv, Finset.mem_map, Equiv.coe_toEmbedding]
        change (c2Perm n l Finset.univ)⁻¹ z ∈ B0.1 ↔
          ∃ x ∈ Finset.cyclicShiftBlock n k 0, π' x = z
        rw [c2Perm_inv (by omega)]
        have hrhs : (∃ x ∈ Finset.cyclicShiftBlock n k 0, π' x = z) ↔
            ∃ i : ℕ, l + 1 ≤ i ∧ i ≤ l + k ∧ z = (i : ZMod n) := by
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [Finset.mem_cyclicShiftBlock] at hx
            obtain ⟨t, ⟨ht1, htk⟩, rfl⟩ := hx
            rw [zero_add, hpi_blk t ht1 htk]
            exact ⟨l + t, by omega, by omega, rfl⟩
          · rintro ⟨i, hi1, hi2, rfl⟩
            refine ⟨((i - l : ℕ) : ZMod n),
              Finset.mem_cyclicShiftBlock.mpr ⟨i - l, ⟨by omega, by omega⟩, by rw [zero_add]⟩, ?_⟩
            rw [hpi_blk (i - l) (by omega) (by omega)]
            congr 1; omega
        rw [hrhs]
        constructor
        · intro hz
          dsimp only [B0, B0_fin] at hz
          rw [Finset.mem_union, mem_baseInterval_iff] at hz
          simp only [Finset.mem_image, Finset.mem_Icc] at hz
          rcases hz with ⟨i, hi1, hil, hEq⟩ | ⟨i, hi, hEq⟩
          · have hz_eq : z = c2Perm n l Finset.univ (i : ZMod n) := by
              calc
                z = (1 : Equiv.Perm (ZMod n)) z := rfl
                _ = ((c2Perm n l Finset.univ)⁻¹ * c2Perm n l Finset.univ) z := by
                    rw [inv_mul_cancel]
                _ = c2Perm n l Finset.univ (c2Perm n l Finset.univ z) := by
                    rw [Equiv.Perm.mul_apply, c2Perm_inv (by omega)]
                _ = c2Perm n l Finset.univ (i : ZMod n) := by rw [hEq]
            rw [hz_eq, show (i : ZMod n) = (((i - 1 : ℕ) + 1 : ℕ) : ZMod n) by
                congr 1; omega,
              c2Perm_apply_lo (by omega : 2 * l ≤ n) Finset.univ ⟨i - 1, by omega⟩,
              ite_eq_left (Finset.mem_univ _)]
            exact ⟨l + (i - 1) + 1, by omega, by omega, rfl⟩
          · have hz1 : ∀ j : Fin l, z ≠ ((j.1 + 1 : ℕ) : ZMod n) := fun j h ↦ by
              have hj := j.isLt
              have hinv : (c2Perm n l Finset.univ) z = ((l + j.1 + 1 : ℕ) : ZMod n) := by
                rw [h, c2Perm_apply_lo (by omega : 2 * l ≤ n) Finset.univ j,
                  ite_eq_left (Finset.mem_univ _)]
              have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega)
                (hEq.trans hinv)
              omega
            have hz2 : ∀ j : Fin l, z ≠ ((l + j.1 + 1 : ℕ) : ZMod n) := fun j h ↦ by
              have hj := j.isLt
              have hinv : (c2Perm n l Finset.univ) z = ((j.1 + 1 : ℕ) : ZMod n) := by
                rw [h, c2Perm_apply_hi (by omega : 2 * l ≤ n) Finset.univ j,
                  ite_eq_left (Finset.mem_univ _)]
              have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega)
                (hEq.trans hinv)
              omega
            rw [c2Perm_apply_other Finset.univ hz1 hz2] at hEq
            exact ⟨i, by omega, hi.2, hEq.symm⟩
        · rintro ⟨i, hi1, hi2, rfl⟩
          by_cases hile : i ≤ 2 * l
          · have hmem_lo : c2Perm n l Finset.univ (i : ZMod n) =
                ((i - l : ℕ) : ZMod n) := by
              rw [show (i : ZMod n) = ((l + (i - (l + 1)) + 1 : ℕ) : ZMod n) by
                  congr 1; omega,
                c2Perm_apply_hi (by omega : 2 * l ≤ n) Finset.univ ⟨i - (l + 1), by omega⟩,
                ite_eq_left (Finset.mem_univ _)]
              congr 1; dsimp only; omega
            rw [hmem_lo]
            exact Finset.mem_union_left _ ((mem_baseInterval_iff (by omega) _).mpr
              ⟨i - l, by omega, by omega, rfl⟩)
          · have hz1 : ∀ j : Fin l, (i : ZMod n) ≠ ((j.1 + 1 : ℕ) : ZMod n) := fun j h ↦ by
              have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) h
              omega
            have hz2 : ∀ j : Fin l, (i : ZMod n) ≠ ((l + j.1 + 1 : ℕ) : ZMod n) := fun j h ↦ by
              have := natCast_inj_of_one_le (n := n) (by omega) (by omega) (by omega) (by omega) h
              omega
            rw [c2Perm_apply_other Finset.univ hz1 hz2]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi2⟩, rfl⟩)
      rw [hD_eq, wreathObj_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock]
      exact ⟨0, by simp⟩
    rw [Finset.sum_eq_single B0] at h0'
    · rw [Finset.sum_eq_single Finset.univ] at h0'
      · rw [ite_eq_left hB0_valid, mul_one] at h0'
        exact pow_ne_zero _ (by norm_num) h0'
      · intro s _ hs
        by_cases hm : (permSlice (c2Perm n l s) B0).1 ∈ ℱ'.val
        · exact absurd (huniq B0 hB0_mem s hm).2 hs
        · rw [ite_eq_right hm, mul_zero]
      · simp
    · intro B hB hBne
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hm : (permSlice (c2Perm n l s) B).1 ∈ ℱ'.val
      · exact absurd (huniq B hB s hm).1 hBne
      · rw [ite_eq_right hm, mul_zero]
    · simp [hB0_mem]

/-! ### 3. Incidence Count, Image/Kernel, and Double-Coset Remark -/

/-- Every point `x : ZMod n` lies in exactly `k / Nat.gcd n k` blocks of any `(n, k)`-wreath
when `1 ≤ k ≤ n`. -/
theorem card_wreath_val_filter_mem {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ℱ : Wreath n k) (x : ZMod n) :
    #(ℱ.val.filter (x ∈ ·)) = k / Nat.gcd n k := by
  obtain ⟨π, rfl⟩ := wreathObj_surjective n k ℱ
  rw [← mul_one π, ← smul_wreathObj π 1, ← wreathId_def]
  have hbij : #(Finset.filter (fun B : Finset (ZMod n) ↦ x ∈ B) (π • wreathId n k).val) =
      #(Finset.filter (fun B : Finset (ZMod n) ↦ π⁻¹ x ∈ B) (wreathId n k).val) := by
    refine Finset.card_bij (fun B _ ↦ B.map π⁻¹.toEmbedding)
      (fun B hB ↦ ?_) (fun B₁ _ B₂ _ hEq ↦ Finset.map_injective π⁻¹.toEmbedding hEq)
      fun B hB ↦ ?_
    · rw [Finset.mem_filter, mem_smul_wreath_iff] at hB
      refine Finset.mem_filter.mpr ⟨hB.1, ?_⟩
      exact Finset.mem_map.mpr ⟨x, hB.2, rfl⟩
    · rw [Finset.mem_filter] at hB
      refine ⟨B.map π.toEmbedding, Finset.mem_filter.mpr
        ⟨(map_mem_smul_wreath_iff π (wreathId n k) B).mpr hB.1,
          Finset.mem_map.mpr ⟨π⁻¹ x, hB.2, by simp⟩⟩, ?_⟩
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨w, ⟨u, hu, hwu⟩, hwz⟩ ↦ by subst hwu hwz; simpa using hu,
        fun hz ↦ ⟨π z, ⟨z, hz, rfl⟩, by simp⟩⟩
  rw [hbij]
  let g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  let y : ZMod n := π⁻¹ x
  let u : ZMod (n / g) := (blockEquiv n g hg y).1
  let f : ZMod (n / g) → Finset (ZMod n) := fun j ↦
    Finset.cyclicShiftBlock n k ((j.val : ZMod n) * (g : ZMod n))
  have himg_eq : (wreathId n k).val = Finset.univ.image f := by
    ext B
    simp only [mem_wreathId_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  have hfinj : Function.Injective f := by
    intro a b hEq
    have hcard_img : #(Finset.univ.image f) = #(Finset.univ : Finset (ZMod (n / g))) := by
      rw [← himg_eq, card_wreath_val hk1 hkn (wreathId n k), Finset.card_univ, ZMod.card (n / g)]
    exact Finset.card_image_iff.mp hcard_img (Finset.mem_univ a) (Finset.mem_univ b) hEq
  have hfilter_bij : #(Finset.filter (fun B : Finset (ZMod n) ↦ y ∈ B) (wreathId n k).val) =
      #(Finset.univ.filter fun j : ZMod (n / g) ↦ y ∈ f j) := by
    refine Finset.card_bij (fun B hB ↦ Classical.choose ((mem_wreathId_iff B).mp
        (Finset.mem_filter.mp hB).1))
      (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hB ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [← Classical.choose_spec ((mem_wreathId_iff B).mp hB.1)]
      exact hB.2
    · have hc₁ := Classical.choose_spec ((mem_wreathId_iff B₁).mp (Finset.mem_filter.mp hB₁).1)
      have hc₂ := Classical.choose_spec ((mem_wreathId_iff B₂).mp (Finset.mem_filter.mp hB₂).1)
      change B₁ = f _ at hc₁
      change B₂ = f _ at hc₂
      rw [hc₁, hc₂, hEq]
    · rw [Finset.mem_filter] at hj
      refine ⟨f j, Finset.mem_filter.mpr ⟨(mem_wreathId_iff (f j)).mpr ⟨j, rfl⟩, hj.2⟩, ?_⟩
      apply hfinj
      have hc := Classical.choose_spec ((mem_wreathId_iff (f j)).mp
        ((mem_wreathId_iff (f j)).mpr ⟨j, rfl⟩))
      exact hc.symm
  have hmem_f : ∀ j : ZMod (n / g),
      y ∈ f j ↔ ∃ q < k / g, j = u - (q : ZMod (n / g)) := fun j ↦ by
    dsimp only [f]
    rw [cyclicShiftBlock_k_eq_biUnion_gBlock j]
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    rw [← blockEquiv_fst_eq_iff hg y (j + (q : ZMod (n / g)))]
    change u = j + (q : ZMod (n / g)) ↔ j = u - (q : ZMod (n / g))
    exact ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  have hfilt_img : (Finset.univ.filter fun j : ZMod (n / g) ↦ y ∈ f j) =
      (Finset.range (k / g)).image (fun q : ℕ ↦ u - (q : ZMod (n / g))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_f, Finset.mem_image,
      Finset.mem_range]
    exact ⟨fun ⟨q, hq, hj⟩ ↦ ⟨q, hq, hj.symm⟩, fun ⟨q, hq, hj⟩ ↦ ⟨q, hq, hj.symm⟩⟩
  rw [hfilter_bij, hfilt_img, Finset.card_image_of_injOn]
  · simp [g]
  · intro q₁ hq₁ q₂ hq₂ hEq
    rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
    have hq_le : k / g ≤ n / g := Nat.div_le_div_right hkn
    have hcast : (q₁ : ZMod (n / g)) = (q₂ : ZMod (n / g)) := by
      dsimp only at hEq
      calc
        (q₁ : ZMod (n / g)) = u - (u - (q₁ : ZMod (n / g))) := (sub_sub_cancel _ _).symm
        _ = u - (u - (q₂ : ZMod (n / g))) := by rw [hEq]
        _ = (q₂ : ZMod (n / g)) := sub_sub_cancel _ _
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (hq₁.trans_le hq_le),
      ZMod.val_natCast_of_lt (hq₂.trans_le hq_le)] at hval

/-- The wreath submodule `W = range Φ = span_ℂ {w_T : |T| = k}` inside `V = ℂ[Wreath n k]`. -/
noncomputable def wreathSubmoduleW (n k : ℕ) [NeZero n] :
    Submodule ℂ (MonoidAlgebra ℂ (Wreath n k)) :=
  Submodule.span ℂ (Set.range (wVecComplex n k))

/-- First part of **Lemma `le:modhom`** (`main.tex:339-341`): `range Φ = W`. -/
theorem range_phiMap (n k : ℕ) [NeZero n] :
    LinearMap.range (phiMap n k) = wreathSubmoduleW n k := by
  rw [wreathSubmoduleW]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single T c =>
      have hsm : MonoidAlgebra.single T c = c • sliceBasisVec n k T := by simp [sliceBasisVec_def]
      rw [hsm, map_smul, phiMap_apply_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    exact ⟨sliceBasisVec n k T, phiMap_apply_single n k T⟩

private lemma phiMap_inclMap_one_eq_zero {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A : Johnson.Slice (ZMod n) 1) :
    phiMap n k (inclMap n 1 k (sliceBasisVec n 1 A)) =
      phiMap n k (inclMap n 0 k (sliceBasisVec n 0 ⟨∅, rfl⟩)) := by
  have hA_card : ∃ x : ZMod n, A.1 = {x} := Finset.card_eq_one.mp A.2
  obtain ⟨x, hxA⟩ := hA_card
  ext ℱ
  rw [inclMap_apply_single, inclMap_apply_single, Nat.sub_zero, Nat.sub_zero, map_smul, map_smul,
    map_sum, map_sum, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply, smul_eq_mul, smul_eq_mul]
  have hsum0 : (∑ T : Johnson.Slice (ZMod n) k,
      (phiMap n k (if (∅ : Finset (ZMod n)) ⊆ T.1 then sliceBasisVec n k T else 0)).coeff ℱ) =
      ((n / Nat.gcd n k : ℕ) : ℂ) := by
    have hterm : ∀ T : Johnson.Slice (ZMod n) k,
        (phiMap n k (if (∅ : Finset (ZMod n)) ⊆ T.1 then sliceBasisVec n k T else 0)).coeff ℱ =
          if T.1 ∈ ℱ.val then (1 : ℂ) else 0 := fun T ↦ by
      rw [ite_eq_left (Finset.empty_subset _), phiMap_apply_single, wVecComplex_coeff]
    simp_rw [hterm, Finset.sum_boole]
    congr 1
    rw [← card_wreath_val hk1 hkn ℱ]
    refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ (Finset.mem_filter.mp hT).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun S hS ↦
      ⟨⟨S, card_mem_wreath_val hkn hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
  have hsum1 : (∑ T : Johnson.Slice (ZMod n) k,
      (phiMap n k (if A.1 ⊆ T.1 then sliceBasisVec n k T else 0)).coeff ℱ) =
      ((k / Nat.gcd n k : ℕ) : ℂ) := by
    have hterm : ∀ T : Johnson.Slice (ZMod n) k,
        (phiMap n k (if A.1 ⊆ T.1 then sliceBasisVec n k T else 0)).coeff ℱ =
          if x ∈ T.1 ∧ T.1 ∈ ℱ.val then (1 : ℂ) else 0 := fun T ↦ by
      by_cases hxT : x ∈ T.1
      · have hAT : A.1 ⊆ T.1 := by rw [hxA]; exact Finset.singleton_subset_iff.mpr hxT
        rw [ite_eq_left hAT, phiMap_apply_single, wVecComplex_coeff]
        by_cases hTF : T.1 ∈ ℱ.val
        · rw [ite_eq_left hTF, ite_eq_left ⟨hxT, hTF⟩]
        · rw [ite_eq_right hTF, ite_eq_right (fun h ↦ hTF h.2)]
      · have hAT : ¬ A.1 ⊆ T.1 := by rw [hxA, Finset.singleton_subset_iff]; exact hxT
        rw [ite_eq_right hAT, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          ite_eq_right (fun h ↦ hxT h.1)]
    simp_rw [hterm, Finset.sum_boole]
    congr 1
    rw [← card_wreath_val_filter_mem hk1 hkn ℱ x]
    refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun S hS ↦ ?_
    · have hT' := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr ⟨hT'.2, hT'.1⟩
    · have hS' := Finset.mem_filter.mp hS
      exact ⟨⟨S, card_mem_wreath_val hkn hS'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'.2, hS'.1⟩, rfl⟩
  rw [hsum0, hsum1]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmul_nat : (k / Nat.gcd n k) * n.choose k =
      (n / Nat.gcd n k) * (n - 1).choose (k - 1) := by
    have hnk : k * n.choose k = n * (n - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hk1, mul_comm _ k] at h
      exact h.symm
    have hgcd_eq : (k / Nat.gcd n k) * n = k * (n / Nat.gcd n k) := by
      calc
        (k / Nat.gcd n k) * n = (k / Nat.gcd n k) * (Nat.gcd n k * (n / Nat.gcd n k)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
        _ = ((k / Nat.gcd n k) * Nat.gcd n k) * (n / Nat.gcd n k) := by ring
        _ = k * (n / Nat.gcd n k) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n k)]
    have hmul_k : ((k / Nat.gcd n k) * n.choose k) * k =
        ((n / Nat.gcd n k) * (n - 1).choose (k - 1)) * k := by
      calc
        ((k / Nat.gcd n k) * n.choose k) * k = (k / Nat.gcd n k) * (k * n.choose k) := by ring
        _ = (k / Nat.gcd n k) * (n * (n - 1).choose (k - 1)) := by rw [hnk]
        _ = ((k / Nat.gcd n k) * n) * (n - 1).choose (k - 1) := by ring
        _ = (k * (n / Nat.gcd n k)) * (n - 1).choose (k - 1) := by rw [hgcd_eq]
        _ = ((n / Nat.gcd n k) * (n - 1).choose (k - 1)) * k := by ring
    exact Nat.eq_of_mul_eq_mul_right hk1 hmul_k
  have hc0 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hc1 : ((n - 1).choose (k - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k - 1 ≤ n - 1)).ne'
  have hmul_c : ((k / Nat.gcd n k : ℕ) : ℂ) * (n.choose k : ℂ) =
      ((n / Nat.gcd n k : ℕ) : ℂ) * ((n - 1).choose (k - 1) : ℂ) := by
    exact_mod_cast hmul_nat
  field_simp
  simpa [mul_comm] using hmul_c

/-- Second part of **Lemma `le:modhom`** (`main.tex:339-350`): for `1 ≤ k` and `2 * k < n`,
`ker Φ = U_1^{(k)}`. -/
theorem ker_phiMap {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    LinearMap.ker (phiMap n k) =
      (sliceIsotypic n k (Nat.Partition.twoRow n 1 (by omega))).toSubmodule := by
  have _ := natCast_factorial_neZero n
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ μ : n.Partition,
        (sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v = v := by
      rw [← LinearMap.sum_apply, ← map_sum, TauCeti.sum_spechtBlockIdempotent_eq_one, map_one]
      rfl
    have hcomp_zero : ∀ μ : n.Partition,
        μ ≠ Nat.Partition.twoRow n 1 (by omega) →
        (sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v = 0 := by
      intro μ hμ_ne1
      let w := (sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v
      have hw_iso : w ∈ (sliceIsotypic n k μ).toSubmodule := by
        rw [sliceIsotypic_def, TauCeti.spechtIsotypicComponent_toSubmodule]
        exact ⟨v, rfl⟩
      have hw_ker : w ∈ (phiIntertwining n k).ker.toSubmodule := by
        change (phiIntertwining n k) w = 0
        change (phiIntertwining n k)
            ((sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v) = 0
        rw [(phiIntertwining n k).apply_asAlgebraHom,
          show (phiIntertwining n k) v = phiMap n k v from rfl, hv, map_zero]
      by_cases htwo : ∃ (l : ℕ) (hl : l ≤ k), μ = Nat.Partition.twoRow n l (by omega)
      · obtain ⟨l, hlk, rfl⟩ := htwo
        have hl1 : l ≠ 1 := fun h ↦ hμ_ne1 (by subst h; rfl)
        let U := sliceIsotypic n k (Nat.Partition.twoRow n l (by omega))
        have hIrr : Representation.IsIrreducible U.toRepresentation :=
          (isIrreducible_sliceIsotypic_twoRow (by omega : 2 * k ≤ n) hlk).1
        let KInU : Subrepresentation U.toRepresentation :=
          { toSubmodule := (phiIntertwining n k).ker.toSubmodule.comap U.toSubmodule.subtype
            apply_mem_toSubmodule := fun σ ⟨x, hxU⟩ hx ↦
              (phiIntertwining n k).ker.apply_mem_toSubmodule σ hx }
        by_contra hw_nz
        have hK_ne : KInU ≠ ⊥ := by
          intro hbot
          have hmem : (⟨w, hw_iso⟩ : U.toSubmodule) ∈ KInU := hw_ker
          rw [hbot] at hmem
          exact hw_nz (Subtype.ext_iff.mp ((Submodule.mem_bot ℂ).mp hmem))
        have hK_top := (hIrr.eq_bot_or_eq_top KInU).resolve_left hK_ne
        have hgt_U : inclMap n l k (genT n l (by omega)) ∈ U.toSubmodule := by
          rw [← map_inclMap_sliceIsotypic_twoRow le_rfl hlk (by omega : 2 * k ≤ n)]
          exact ⟨genT n l (by omega), genT_mem_sliceIsotypic (by omega), rfl⟩
        have hgt_ker : (⟨inclMap n l k (genT n l (by omega)), hgt_U⟩ : U.toSubmodule) ∈
            KInU.toSubmodule := by
          rw [hK_top]; trivial
        change phiMap n k (inclMap n l k (genT n l (by omega))) = 0 at hgt_ker
        exact phiMap_inclMap_genT_ne_zero hk1 hlk hl1 h2k hgt_ker
      · have hbot := sliceIsotypic_eq_bot_of_not_twoRow (by omega : 2 * k ≤ n) htwo
        rw [hbot, Submodule.mem_bot] at hw_iso
        exact hw_iso
    rw [← hsum]
    rw [Finset.sum_eq_single (Nat.Partition.twoRow n 1 (by omega))]
    · rw [sliceIsotypic_def, TauCeti.spechtIsotypicComponent_toSubmodule]
      exact ⟨v, rfl⟩
    · intro μ _ hμ; exact hcomp_zero μ hμ
    · simp
  · intro v hv
    rw [LinearMap.mem_ker]
    have hmap := map_inclMap_sliceIsotypic_twoRow (n := n) (i := 1) (l := 1) (k := k)
      le_rfl hk1 (by omega)
    rw [← hmap] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hker := ker_downSumMap_eq_sliceIsotypic (n := n) (l := 1) le_rfl (by omega)
    rw [← hker, SetLike.mem_coe, LinearMap.mem_ker] at hw
    have hsum_coeff : ∑ A : Johnson.Slice (ZMod n) 1, w.coeff A = 0 := by
      have h0 := congrArg (fun f : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) 0) ↦
        f.coeff ⟨∅, rfl⟩) hw
      rw [downSumMap_coeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
      simp only [Finset.empty_subset, ↓reduceIte] at h0
      exact h0
    have hw_rep : w = ∑ A : Johnson.Slice (ZMod n) 1, w.coeff A • sliceBasisVec n 1 A := by
      ext T
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single T]
      · simp [sliceBasisVec_def]
      · intro A _ hA
        simp [sliceBasisVec_def, hA]
      · simp
    rw [hw_rep, map_sum, map_sum]
    simp_rw [map_smul, phiMap_inclMap_one_eq_zero (n := n) (k := k) hk1 (by omega)]
    rw [← Finset.sum_smul, hsum_coeff, zero_smul]

/-! ### 4. Algebraic Double-Coset Interpretation (`main.tex:354-356`) -/

private lemma permSlice_wreath_baseInterval_equivariant_aux {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    (baseInterval n k hk).1 ∈ (wreathId n k).val := by
  rw [mem_wreathId_iff]
  refine ⟨0, ?_⟩
  ext z
  simp only [mem_baseInterval_iff, Finset.mem_cyclicShiftBlock, ZMod.val_zero, Nat.cast_zero,
    zero_mul, zero_add]
  exact ⟨fun ⟨i, hi1, hik, hz⟩ ↦ ⟨i, ⟨hi1, hik⟩, hz.symm⟩,
    fun ⟨t, ht, hz⟩ ↦ ⟨t, ht.1, ht.2, hz.symm⟩⟩

/-- Stabilizer subgroup `H = Stab([k]_n) ≤ Equiv.Perm (ZMod n)` of the base `k`-interval. -/
def sliceStab (n k : ℕ) (hk : k ≤ n) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {π | permSlice π (baseInterval n k hk) = baseInterval n k hk}
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, permSlice_mul, hb, ha]
  one_mem' := permSlice_one _
  inv_mem' {a} ha := by
    have h := congrArg (permSlice a⁻¹) ha
    simpa [← permSlice_mul] using h.symm

/-- Canonical `S_n`-equivariant bijection between `(Equiv.Perm (ZMod n)) ⧸ Stab(ℱ_{id})` and
`Wreath n k` (`V ≅ ℂ ↑_K^G`, `main.tex:355`). -/
noncomputable def wreathPermQuotEquiv (n k : ℕ) [NeZero n] :
    (Equiv.Perm (ZMod n) ⧸ MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) ≃
      Wreath n k :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q (fun π ↦ π • wreathId n k) fun π₁ π₂ hrel ↦ by
      have hmem := MulAction.mem_stabilizer_iff.mp (QuotientGroup.leftRel_apply.mp hrel)
      have h1 := congrArg (π₁ • ·) hmem
      simpa [← mul_smul, mul_inv_cancel_left] using h1.symm)
    ⟨fun q₁ q₂ hEq ↦ by
      induction q₁ using QuotientGroup.induction_on with
      | H π₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H π₂ =>
          rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff]
          have h1 : π₁ • wreathId n k = π₂ • wreathId n k := hEq
          have h2 := congrArg (π₁⁻¹ • ·) h1.symm
          simpa [← mul_smul] using h2,
      fun ℱ ↦ by
        obtain ⟨π, rfl⟩ := wreathObj_surjective n k ℱ
        exact ⟨QuotientGroup.mk π, by
          change π • wreathId n k = wreathObj n k π
          rw [wreathId_def, smul_wreathObj, mul_one]⟩⟩

/-- Canonical `S_n`-equivariant bijection between `(Equiv.Perm (ZMod n)) ⧸ sliceStab n k hk` and
`Johnson.Slice (ZMod n) k` (`V_k ≅ ℂ ↑_H^G`, `main.tex:355`). -/
noncomputable def slicePermStabQuotEquiv (n k : ℕ) [NeZero n] (hk : k ≤ n) :
    (Equiv.Perm (ZMod n) ⧸ sliceStab n k hk) ≃ Johnson.Slice (ZMod n) k :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q (fun π ↦ permSlice π (baseInterval n k hk)) fun π₁ π₂ hrel ↦ by
      have hmem : permSlice (π₁⁻¹ * π₂) (baseInterval n k hk) = baseInterval n k hk :=
        QuotientGroup.leftRel_apply.mp hrel
      have h1 := congrArg (permSlice π₁) hmem
      simpa [← permSlice_mul, mul_inv_cancel_left] using h1.symm)
    ⟨fun q₁ q₂ hEq ↦ by
      induction q₁ using QuotientGroup.induction_on with
      | H π₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H π₂ =>
          rw [QuotientGroup.eq]
          change permSlice (π₁⁻¹ * π₂) (baseInterval n k hk) = baseInterval n k hk
          have h1 : permSlice π₁ (baseInterval n k hk) = permSlice π₂ (baseInterval n k hk) := hEq
          have h2 := congrArg (permSlice π₁⁻¹) h1.symm
          simpa [← permSlice_mul] using h2,
      fun T ↦ by
        obtain ⟨π, hπ⟩ := permSlice_transitive (baseInterval n k hk) T
        exact ⟨QuotientGroup.mk π, hπ⟩⟩

/-- Support characterization for `Φ(v_{[k]_n}) = w_{[k]_n}` (`main.tex:355-356`): for `k ≤ n`,
a wreath `π • ℱ_{id}` contains `[k]_n` iff `π` lies in the trivial double coset `H · 1 · K`, where
`H = sliceStab n k hkn` and `K = Stab(ℱ_{id})`. -/
theorem mem_wreathId_doubleCoset_one_iff {n k : ℕ} [NeZero n] (hkn : k ≤ n)
    (π : Equiv.Perm (ZMod n)) :
    (baseInterval n k hkn).1 ∈ (π • wreathId n k).val ↔
      π ∈ DoubleCoset.doubleCoset (1 : Equiv.Perm (ZMod n))
        (sliceStab n k hkn : Set (Equiv.Perm (ZMod n)))
        (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k) :
          Set (Equiv.Perm (ZMod n))) := by
  let H := sliceStab n k hkn
  let K := MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)
  constructor
  · intro hmem
    rw [mem_smul_wreath_iff] at hmem
    have hmem_id := (mem_wreathId_iff _).mp hmem
    obtain ⟨j, hj⟩ := hmem_id
    let g := Nat.gcd n k
    have hg : g ∣ n := Nat.gcd_dvd_left n k
    let c : ZMod n := (j.val : ZMod n) * (g : ZMod n)
    let κ : Equiv.Perm (ZMod n) := Equiv.addLeft c
    have hκ_K : κ ∈ K := by
      rw [MulAction.mem_stabilizer_iff]
      apply Wreath.ext
      ext B
      simp only [smul_wreath_val, Finset.mem_image]
      have hκ_blk : ∀ u : ZMod (n / g),
          (Finset.cyclicShiftBlock n k ((u.val : ZMod n) * (g : ZMod n))).map κ.toEmbedding =
            Finset.cyclicShiftBlock n k (((u + j).val : ZMod n) * (g : ZMod n)) := by
        intro u
        let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
        have hadd : c + (u.val : ZMod n) * (g : ZMod n) =
            ((u + j).val : ZMod n) * (g : ZMod n) := by
          have huj : u + j = ((u.val + j.val : ℕ) : ZMod (n / g)) := by
            push_cast; simp
          have hdiv : ∀ a : ℕ, (((a : ZMod (n / g)).val : ZMod n) * (g : ZMod n)) =
              ((a * g : ℕ) : ZMod n) := fun a ↦ by
            rw [ZMod.val_natCast]
            have hm := Nat.mod_add_div a (n / g)
            have hmul : (a % (n / g)) * g + n * (a / (n / g)) = a * g := by
              calc
                (a % (n / g)) * g + n * (a / (n / g))
                    = (a % (n / g)) * g + (n / g * g) * (a / (n / g)) := by
                        rw [Nat.div_mul_cancel hg]
                _ = (a % (n / g) + (n / g) * (a / (n / g))) * g := by ring
                _ = a * g := by rw [hm]
            have hcast := congrArg (fun z : ℕ ↦ (z : ZMod n)) hmul
            push_cast at hcast ⊢
            simpa [ZMod.natCast_self] using hcast
          rw [huj, hdiv]
          dsimp only [c]
          push_cast; ring
        ext z
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_cyclicShiftBlock, κ,
          Equiv.coe_addLeft]
        constructor
        · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
          refine ⟨t, ht, ?_⟩
          rw [← hadd]; ring
        · rintro ⟨t, ht, rfl⟩
          refine ⟨(u.val : ZMod n) * (g : ZMod n) + (t : ZMod n), ⟨t, ht, rfl⟩, ?_⟩
          rw [← hadd]; ring
      constructor
      · rintro ⟨A, hA, rfl⟩
        obtain ⟨u, rfl⟩ := (mem_wreathId_iff A).mp hA
        rw [hκ_blk u]
        exact (mem_wreathId_iff _).mpr ⟨u + j, rfl⟩
      · intro hB
        obtain ⟨u, rfl⟩ := (mem_wreathId_iff B).mp hB
        refine ⟨Finset.cyclicShiftBlock n k (((u - j).val : ZMod n) * (g : ZMod n)),
          (mem_wreathId_iff _).mpr ⟨u - j, rfl⟩, ?_⟩
        rw [hκ_blk (u - j), sub_add_cancel]
    have hκ_base : (permSlice κ (baseInterval n k hkn)).1 =
        (baseInterval n k hkn).1.map π⁻¹.toEmbedding := by
      rw [permSlice_val, hj]
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_baseInterval_iff,
        Finset.mem_cyclicShiftBlock, κ, Equiv.coe_addLeft]
      constructor
      · rintro ⟨w, ⟨i, hi1, hik, rfl⟩, rfl⟩
        exact ⟨i, ⟨hi1, hik⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
        exact ⟨(t : ZMod n), ⟨t, ht1, htk, rfl⟩, rfl⟩
    have hpiκ_H : π * κ ∈ H := by
      change permSlice (π * κ) (baseInterval n k hkn) = baseInterval n k hkn
      apply Subtype.ext
      rw [permSlice_mul, permSlice_val, hκ_base, Finset.map_map]
      ext z
      simp only [Finset.mem_map]
      exact ⟨fun ⟨w, hw, hEq⟩ ↦ by subst hEq; simpa using hw,
        fun hz ↦ ⟨z, hz, by simp⟩⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨π * κ, hpiκ_H, κ⁻¹, Subgroup.inv_mem _ hκ_K, by
      simp⟩
  · intro hmem
    obtain ⟨h, hh, κ, hκ, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    have hκ_stab : κ • wreathId n k = wreathId n k := MulAction.mem_stabilizer_iff.mp hκ
    have hh_stab : permSlice h (baseInterval n k hkn) = baseInterval n k hkn := hh
    rw [mul_one, mul_smul, hκ_stab, ← hh_stab]
    exact (permSlice_mem_smul_wreath_iff h (wreathId n k) (baseInterval n k hkn)).mpr
      (permSlice_wreath_baseInterval_equivariant_aux hkn)

end Papers.arxiv_2501_07269
