module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import TauCeti.RepresentationTheory.Symmetric.SignCharacter

/-!
# Explicit Kernel Vectors of the Wreath Matrix

This module formalizes Section 5 ("Kernel of `M`") of Jan Petr and Pavel Turek, *The wreath
matrix* (`arXiv:2501.07269`), constructing explicit vectors in the kernel of `wreathMatrix n k`
together with the character-orthogonality criterion and its Frobenius reciprocity reformulation.

## Main declarations

* `tauPerm`: adjacent transposition `(i, i + 1)` in `Equiv.Perm (ZMod n)`.
* `kernelXVec`, `transposeTwoSubgroup`, `wreathMatrix_mulVec_kernelXVec`: the four-term vector
  `x_a` and Lemma `le:transpose two`, proving `wreathMatrix n k *ᵥ kernelXVec n k a = 0` for
  `1 ≤ k`, `2 * k < n`, `2 ≤ a ≤ n / 2`, and `a ≠ k`.
* `subsetStabilizer`, `charOrbitVec`, `wreathMatrix_mulVec_charOrbitVec`: the subset stabilizer
  `S_{n,T}`, orbit sum `∑_{h ∈ H} ρ(h) e_{h • ℱ}`, and Lemma `le:vectors in kernel`.
* `restriction_ne_one_iff_finrank_hom_indFDRep_eq_zero`,
  `restriction_ne_one_iff_characterPairing_indFDRep_eq_zero`,
  `restriction_ne_one_iff_characterPairing_perm_eq_zero`: Frobenius reciprocity reformulations
  from Remark `re:Frobenius`.
* `symSubgroup`, `kernelYVec`, `wreathMatrix_mulVec_kernelYVec`: the symmetric subgroup `S_a` on
  `{1, …, a} ⊆ ZMod n`, the alternating orbit sum `y_{a, ℱ}`, and Corollary `cor:permute set`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 5
(`\label{se:kernel}`, lines 641–686): `\label{le:transpose two}`, and `\label{cor:permute set}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_07269

open scoped BigOperators Finset Matrix

/-! ### 1. Adjacent Transpositions and the Kernel Vector `x_a` -/

/-- The adjacent transposition `(i, i + 1)` in `Equiv.Perm (ZMod n)`. -/
def tauPerm (n : ℕ) (i : ℕ) : Equiv.Perm (ZMod n) :=
  Equiv.swap (i : ZMod n) ((i + 1 : ℕ) : ZMod n)

/-- Definitional unfolding of `tauPerm`. -/
theorem tauPerm_def (n : ℕ) (i : ℕ) :
    tauPerm n i = Equiv.swap (i : ZMod n) ((i + 1 : ℕ) : ZMod n) := (rfl)

/-- Pointwise evaluation of `tauPerm`. -/
@[simp]
theorem tauPerm_apply (n : ℕ) (i : ℕ) (x : ZMod n) :
    tauPerm n i x = Equiv.swap (i : ZMod n) ((i + 1 : ℕ) : ZMod n) x := (rfl)

/-- `tauPerm` is self-inverse. -/
@[simp]
theorem tauPerm_inv (n : ℕ) (i : ℕ) : (tauPerm n i)⁻¹ = tauPerm n i :=
  Equiv.swap_inv _ _

/-- Squaring `tauPerm` yields the identity permutation. -/
@[simp]
theorem tauPerm_mul_self (n : ℕ) (i : ℕ) : tauPerm n i * tauPerm n i = 1 :=
  Equiv.swap_mul_self _ _

private lemma natCast_ne_of_one_le_lt_le {n x y : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ n) : (x : ZMod n) ≠ (y : ZMod n) := by
  intro hEq
  have hsub : ((y - x : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub (le_of_lt hxy), hEq, sub_self]
  have hdvd : n ∣ (y - x) := (ZMod.natCast_eq_zero_iff (y - x) n).mp hsub
  have hpos : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hlt : y - x < n := by omega
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd

/-- For `2 ≤ n`, `tauPerm n i` is a genuine transposition of sign `-1`. -/
theorem sign_tauPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : ℕ) :
    Equiv.Perm.sign (tauPerm n i) = -1 := by
  have hne : (i : ZMod n) ≠ ((i + 1 : ℕ) : ZMod n) := by
    intro hEq
    have h1 : (1 : ZMod n) = 0 := by
      have h' : (i : ZMod n) + 1 = (i : ZMod n) + 0 := by
        simpa [Nat.cast_add_one] using hEq.symm
      exact add_left_cancel h'
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h1)
    exact absurd (Nat.le_of_dvd zero_lt_one hdvd) (by omega)
  exact Equiv.Perm.sign_swap hne

/-- The subgroup `H = ⟨τ₁, τ_{a+1}⟩ ≤ Equiv.Perm (ZMod n)` used in Lemma `le:transpose two`
(`main.tex:652`). -/
def transposeTwoSubgroup (n a : ℕ) : Subgroup (Equiv.Perm (ZMod n)) :=
  Subgroup.closure {tauPerm n 1, tauPerm n (a + 1)}

/-- Definitional unfolding of `transposeTwoSubgroup`. -/
theorem transposeTwoSubgroup_def (n a : ℕ) :
    transposeTwoSubgroup n a = Subgroup.closure {tauPerm n 1, tauPerm n (a + 1)} := (rfl)

private lemma tauPerm_comm {n a : ℕ} (ha2 : 2 ≤ a) (han : 2 * a ≤ n) :
    tauPerm n 1 * tauPerm n (a + 1) = tauPerm n (a + 1) * tauPerm n 1 := by
  have h1a1 : (1 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 1) (y := a + 1)
      (by omega) (by omega) (by omega)
  have h1a2 : (1 : ZMod n) ≠ ((a + 2 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 1) (y := a + 2)
      (by omega) (by omega) (by omega)
  have h2a1 : (2 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 2) (y := a + 1)
      (by omega) (by omega) (by omega)
  have h2a2 : (2 : ZMod n) ≠ ((a + 2 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 2) (y := a + 2)
      (by omega) (by omega) (by omega)
  have h2_eq : ((1 + 1 : ℕ) : ZMod n) = (2 : ZMod n) := by norm_num
  have ha2_eq : ((a + 1 + 1 : ℕ) : ZMod n) = ((a + 2 : ℕ) : ZMod n) := by
    push_cast; ring
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, tauPerm_apply, Nat.cast_one, h2_eq,
    ha2_eq]
  by_cases hx1 : x = (1 : ZMod n)
  · subst hx1
    rw [Equiv.swap_apply_of_ne_of_ne h1a1 h1a2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h2a1 h2a2]
  · by_cases hx2 : x = (2 : ZMod n)
    · subst hx2
      rw [Equiv.swap_apply_of_ne_of_ne h2a1 h2a2, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h1a1 h1a2]
    · by_cases hx3 : x = ((a + 1 : ℕ) : ZMod n)
      · subst hx3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1a1.symm h2a1.symm,
          Equiv.swap_apply_of_ne_of_ne h1a2.symm h2a2.symm, Equiv.swap_apply_left]
      · by_cases hx4 : x = ((a + 2 : ℕ) : ZMod n)
        · subst hx4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1a2.symm h2a2.symm,
            Equiv.swap_apply_of_ne_of_ne h1a1.symm h2a1.symm, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx4, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
            Equiv.swap_apply_of_ne_of_ne hx3 hx4]

/-- When `2 ≤ a` and `2 * a ≤ n`, `transposeTwoSubgroup n a` consists precisely of
`1`, `τ₁`, `τ_{a+1}`, and `τ₁ * τ_{a+1}`. -/
theorem mem_transposeTwoSubgroup_iff {n a : ℕ} (ha2 : 2 ≤ a) (han : 2 * a ≤ n)
    {h : Equiv.Perm (ZMod n)} :
    h ∈ transposeTwoSubgroup n a ↔
      h = 1 ∨ h = tauPerm n 1 ∨ h = tauPerm n (a + 1) ∨
        h = tauPerm n 1 * tauPerm n (a + 1) := by
  have hcomm := tauPerm_comm ha2 han
  let S : Set (Equiv.Perm (ZMod n)) :=
    {1, tauPerm n 1, tauPerm n (a + 1), tauPerm n 1 * tauPerm n (a + 1)}
  let H' : Subgroup (Equiv.Perm (ZMod n)) :=
    { carrier := S
      one_mem' := by simp [S]
      mul_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · simp [S]
        · simp [S]
        · simp [S]
        · simp [S]
        · simp [S]
        · simp [S, ← mul_assoc]
        · simp [S]
        · simp [S, ← hcomm]
        · simp [S]
        · rw [← mul_assoc, ← hcomm, mul_assoc, tauPerm_mul_self, mul_one]; simp [S]
        · simp [S]
        · rw [hcomm, mul_assoc, tauPerm_mul_self, mul_one]; simp [S]
        · simp [S, mul_assoc]
        · have hsq : (tauPerm n 1 * tauPerm n (a + 1)) *
              (tauPerm n 1 * tauPerm n (a + 1)) = 1 := by
            calc
              (tauPerm n 1 * tauPerm n (a + 1)) * (tauPerm n 1 * tauPerm n (a + 1))
                  = tauPerm n 1 * (tauPerm n (a + 1) * tauPerm n 1) *
                      tauPerm n (a + 1) := by simp [mul_assoc]
              _ = (tauPerm n 1 * tauPerm n 1) *
                      (tauPerm n (a + 1) * tauPerm n (a + 1)) := by
                    rw [← hcomm]; simp [mul_assoc]
              _ = 1 := by simp
          simp [S, hsq]
      inv_mem' := by
        intro x hx
        rcases hx with rfl | rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · simp [S]
        · simp [S, mul_inv_rev, hcomm] }
  have hle : transposeTwoSubgroup n a ≤ H' := by
    rw [transposeTwoSubgroup_def, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · simp [H', S]
    · simp [H', S]
  constructor
  · intro hg
    have hmem : h ∈ S := hle hg
    simpa [S] using hmem
  · intro hg
    rw [transposeTwoSubgroup_def]
    rcases hg with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))

/-- The kernel vector `x_a = e_{ℱ₁} - e_{ℱ_{τ₁}} - e_{ℱ_{τ_{a+1}}} + e_{ℱ_{τ₁ τ_{a+1}}}`
from Section 5 (`main.tex:645`). -/
def kernelXVec (n k a : ℕ) [NeZero n] : Wreath n k → ℝ :=
  Pi.single (wreathObj n k 1) 1 - Pi.single (wreathObj n k (tauPerm n 1)) 1 -
    Pi.single (wreathObj n k (tauPerm n (a + 1))) 1 +
    Pi.single (wreathObj n k (tauPerm n 1 * tauPerm n (a + 1))) 1

/-- Definitional unfolding of `kernelXVec`. -/
theorem kernelXVec_def (n k a : ℕ) [NeZero n] :
    kernelXVec n k a =
      Pi.single (wreathObj n k 1) 1 - Pi.single (wreathObj n k (tauPerm n 1)) 1 -
        Pi.single (wreathObj n k (tauPerm n (a + 1))) 1 +
        Pi.single (wreathObj n k (tauPerm n 1 * tauPerm n (a + 1))) 1 := (rfl)

/-- Pointwise evaluation of `kernelXVec`. -/
@[simp]
theorem kernelXVec_apply (n k a : ℕ) [NeZero n] (ℱ : Wreath n k) :
    kernelXVec n k a ℱ =
      (if ℱ = wreathObj n k 1 then (1 : ℝ) else 0) -
        (if ℱ = wreathObj n k (tauPerm n 1) then 1 else 0) -
        (if ℱ = wreathObj n k (tauPerm n (a + 1)) then 1 else 0) +
        (if ℱ = wreathObj n k (tauPerm n 1 * tauPerm n (a + 1)) then 1 else 0) := by
  simp [kernelXVec_def, Pi.single_apply]

/-- Dot product against `kernelXVec n k a`. -/
theorem dotProduct_kernelXVec {n k a : ℕ} [NeZero n] (v : Wreath n k → ℝ) :
    v ⬝ᵥ kernelXVec n k a =
      v (wreathObj n k 1) - v (wreathObj n k (tauPerm n 1)) -
        v (wreathObj n k (tauPerm n (a + 1))) +
        v (wreathObj n k (tauPerm n 1 * tauPerm n (a + 1))) := by
  simp only [dotProduct, kernelXVec_apply, mul_add, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma map_tauPerm_eq_self_of_iff {n : ℕ} {T : Finset (ZMod n)} {i : ℕ}
    (hiff : (i : ZMod n) ∈ T ↔ ((i + 1 : ℕ) : ZMod n) ∈ T) :
    T.map (tauPerm n i).toEmbedding = T := by
  ext x
  rw [Finset.mem_map_equiv]
  have hx : (tauPerm n i).symm x = tauPerm n i x := by rw [tauPerm_def, Equiv.symm_swap]
  rw [hx, tauPerm_apply]
  by_cases h1 : x = (i : ZMod n)
  · subst h1; simp [hiff]
  · by_cases h2 : x = ((i + 1 : ℕ) : ZMod n)
    · subst h2; simp [hiff]
    · have h2' : x ≠ (i : ZMod n) + 1 := by simpa [Nat.cast_add_one] using h2
      rw [Nat.cast_add_one, Equiv.swap_apply_of_ne_of_ne h1 h2']

private lemma mem_cyclicShiftBlock_and_add_one_iff {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (c x : ZMod n) :
    (x ∉ Finset.cyclicShiftBlock n k c ∧ x + 1 ∈ Finset.cyclicShiftBlock n k c) ↔ x = c := by
  constructor
  · rintro ⟨hx0, hx1⟩
    obtain ⟨t, ⟨ht1, htk⟩, htEq⟩ := Finset.mem_cyclicShiftBlock.mp hx1
    by_cases ht_one : t = 1
    · subst ht_one
      apply add_right_cancel (b := (1 : ZMod n))
      simpa using htEq.symm
    · exfalso
      apply hx0
      rw [Finset.mem_cyclicShiftBlock]
      refine ⟨t - 1, ⟨by omega, by omega⟩, ?_⟩
      apply add_right_cancel (b := (1 : ZMod n))
      have hcast : ((t - 1 : ℕ) : ZMod n) + 1 = (t : ZMod n) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel ht1]
      calc
        c + ((t - 1 : ℕ) : ZMod n) + 1 = c + (((t - 1 : ℕ) : ZMod n) + 1) := by ring
        _ = c + (t : ZMod n) := by rw [hcast]
        _ = x + 1 := htEq
  · rintro rfl
    refine ⟨?_, Finset.mem_cyclicShiftBlock.mpr ⟨1, ⟨le_rfl, hk1⟩, by simp⟩⟩
    rw [Finset.mem_cyclicShiftBlock]
    rintro ⟨t, ⟨ht1, htk⟩, hEq⟩
    have htz : (t : ZMod n) = 0 := by
      apply add_left_cancel (a := x)
      simpa using hEq
    have hdvd : n ∣ t := (ZMod.natCast_eq_zero_iff t n).mp htz
    exact Nat.not_dvd_of_pos_of_lt ht1 (lt_of_le_of_lt htk hkn) hdvd

private lemma cyclicShiftBlock_not_both_odd_cuts {n k a : ℕ}
    (hk1 : 1 ≤ k) (hkn : 2 * k < n) (ha2 : 2 ≤ a) (han : 2 * a ≤ n) (hak : a ≠ k)
    (c : ZMod n)
    (h12 : ¬ ((1 : ZMod n) ∈ Finset.cyclicShiftBlock n k c ↔
      (2 : ZMod n) ∈ Finset.cyclicShiftBlock n k c))
    (ha12 : ¬ (((a + 1 : ℕ) : ZMod n) ∈ Finset.cyclicShiftBlock n k c ↔
      ((a + 2 : ℕ) : ZMod n) ∈ Finset.cyclicShiftBlock n k c)) :
    False := by
  have hk_lt : k < n := by omega
  have h1a1 : (1 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 1) (y := a + 1)
      (by omega) (by omega) (by omega)
  have h2_cast : (2 : ZMod n) = (1 : ZMod n) + 1 := by norm_num
  have ha2_cast : ((a + 2 : ℕ) : ZMod n) = ((a + 1 : ℕ) : ZMod n) + 1 := by
    push_cast; ring
  have h1_cases : (1 : ZMod n) = c + (k : ZMod n) ∨ (1 : ZMod n) = c := by
    by_cases h1in : (1 : ZMod n) ∈ Finset.cyclicShiftBlock n k c
    · left
      have h2out : (1 : ZMod n) + 1 ∉ Finset.cyclicShiftBlock n k c := by
        rw [← h2_cast]
        exact fun h2 ↦ h12 ⟨fun _ ↦ h2, fun _ ↦ h1in⟩
      exact (Finset.mem_cyclicShiftBlock_and_add_one_notMem_iff hk1 hk_lt c 1).mp
        ⟨h1in, h2out⟩
    · right
      have h2in : (1 : ZMod n) + 1 ∈ Finset.cyclicShiftBlock n k c := by
        rw [← h2_cast]
        by_contra h2out
        exact h12 ⟨fun h ↦ False.elim (h1in h), fun h ↦ False.elim (h2out h)⟩
      exact (mem_cyclicShiftBlock_and_add_one_iff hk1 hk_lt c 1).mp ⟨h1in, h2in⟩
  have ha_cases : ((a + 1 : ℕ) : ZMod n) = c + (k : ZMod n) ∨
      ((a + 1 : ℕ) : ZMod n) = c := by
    by_cases hain : ((a + 1 : ℕ) : ZMod n) ∈ Finset.cyclicShiftBlock n k c
    · left
      have ha2out : ((a + 1 : ℕ) : ZMod n) + 1 ∉ Finset.cyclicShiftBlock n k c := by
        rw [← ha2_cast]
        exact fun h2 ↦ ha12 ⟨fun _ ↦ h2, fun _ ↦ hain⟩
      exact (Finset.mem_cyclicShiftBlock_and_add_one_notMem_iff hk1 hk_lt c
        ((a + 1 : ℕ) : ZMod n)).mp ⟨hain, ha2out⟩
    · right
      have ha2in : ((a + 1 : ℕ) : ZMod n) + 1 ∈ Finset.cyclicShiftBlock n k c := by
        rw [← ha2_cast]
        by_contra h2out
        exact ha12 ⟨fun h ↦ False.elim (hain h), fun h ↦ False.elim (h2out h)⟩
      exact (mem_cyclicShiftBlock_and_add_one_iff hk1 hk_lt c
        ((a + 1 : ℕ) : ZMod n)).mp ⟨hain, ha2in⟩
  rcases h1_cases with h1r | h1l <;> rcases ha_cases with har | hal
  · exact h1a1 (h1r.trans har.symm)
  · have hsum : ((a + k : ℕ) : ZMod n) = 0 := by
      have hEq : (1 : ZMod n) = ((a + 1 : ℕ) : ZMod n) + (k : ZMod n) := h1r.trans (by rw [hal])
      have hEq' : (1 : ZMod n) + 0 = (1 : ZMod n) + ((a + k : ℕ) : ZMod n) := by
        calc
          (1 : ZMod n) + 0 = (1 : ZMod n) := add_zero _
          _ = ((a + 1 : ℕ) : ZMod n) + (k : ZMod n) := hEq
          _ = (1 : ZMod n) + ((a + k : ℕ) : ZMod n) := by push_cast; ring
      exact (add_left_cancel hEq').symm
    have hdvd : n ∣ (a + k) := (ZMod.natCast_eq_zero_iff (a + k) n).mp hsum
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  · have hEq : (k : ZMod n) = (a : ZMod n) := by
      have h' : (1 : ZMod n) + (k : ZMod n) = (1 : ZMod n) + (a : ZMod n) := by
        calc
          (1 : ZMod n) + (k : ZMod n) = c + (k : ZMod n) := by rw [← h1l]
          _ = ((a + 1 : ℕ) : ZMod n) := har.symm
          _ = (1 : ZMod n) + (a : ZMod n) := by push_cast; ring
      exact add_left_cancel h'
    by_cases hlt : a < k
    · exact natCast_ne_of_one_le_lt_le (by omega) hlt (by omega) hEq.symm
    · have hgt : k < a := lt_of_le_of_ne (le_of_not_gt hlt) hak.symm
      exact natCast_ne_of_one_le_lt_le hk1 hgt (by omega) hEq
  · exact h1a1 (h1l.trans hal.symm)

private lemma mem_map_iff_of_swap_or_fix {α : Type*} (T : Finset α)
    (π : Equiv.Perm α) {x y : α}
    (h : (π x = x ∧ π y = y) ∨ (π x = y ∧ π y = x)) :
    (x ∈ T.map π.toEmbedding ↔ y ∈ T.map π.toEmbedding) ↔ (x ∈ T ↔ y ∈ T) := by
  classical
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx' : π.symm x = x := (Equiv.symm_apply_eq π).mpr hx.symm
    have hy' : π.symm y = y := (Equiv.symm_apply_eq π).mpr hy.symm
    simp [Finset.mem_map_equiv, hx', hy']
  · have hx' : π.symm y = x := (Equiv.symm_apply_eq π).mpr hx.symm
    have hy' : π.symm x = y := (Equiv.symm_apply_eq π).mpr hy.symm
    simp [Finset.mem_map_equiv, hx', hy', iff_comm]

private lemma iff_mem_map_tauPerm_self {n a : ℕ} (ha2 : 2 ≤ a) (han : 2 * a ≤ n)
    (T : Finset (ZMod n)) {h : Equiv.Perm (ZMod n)} (hh : h ∈ transposeTwoSubgroup n a) :
    (((1 : ZMod n) ∈ T.map h⁻¹.toEmbedding ↔ (2 : ZMod n) ∈ T.map h⁻¹.toEmbedding) ↔
      ((1 : ZMod n) ∈ T ↔ (2 : ZMod n) ∈ T)) ∧
    ((((a + 1 : ℕ) : ZMod n) ∈ T.map h⁻¹.toEmbedding ↔
        ((a + 2 : ℕ) : ZMod n) ∈ T.map h⁻¹.toEmbedding) ↔
      (((a + 1 : ℕ) : ZMod n) ∈ T ↔ ((a + 2 : ℕ) : ZMod n) ∈ T)) := by
  have h1a1 : (1 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 1) (y := a + 1)
      (by omega) (by omega) (by omega)
  have h1a2 : (1 : ZMod n) ≠ ((a + 2 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 1) (y := a + 2)
      (by omega) (by omega) (by omega)
  have h2a1 : (2 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 2) (y := a + 1)
      (by omega) (by omega) (by omega)
  have h2a2 : (2 : ZMod n) ≠ ((a + 2 : ℕ) : ZMod n) := by
    simpa using natCast_ne_of_one_le_lt_le (n := n) (x := 2) (y := a + 2)
      (by omega) (by omega) (by omega)
  have ht1_1 : tauPerm n 1 (1 : ZMod n) = (2 : ZMod n) := by
    rw [tauPerm_apply]; norm_num
  have ht1_2 : tauPerm n 1 (2 : ZMod n) = (1 : ZMod n) := by
    rw [tauPerm_apply]; norm_num
  have ht1_a1 : tauPerm n 1 ((a + 1 : ℕ) : ZMod n) = ((a + 1 : ℕ) : ZMod n) := by
    rw [tauPerm_apply]
    have h1 : ((a + 1 : ℕ) : ZMod n) ≠ ((1 : ℕ) : ZMod n) := by simpa using h1a1.symm
    have h2 : ((a + 1 : ℕ) : ZMod n) ≠ ((1 + 1 : ℕ) : ZMod n) := by simpa using h2a1.symm
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have ht1_a2 : tauPerm n 1 ((a + 2 : ℕ) : ZMod n) = ((a + 2 : ℕ) : ZMod n) := by
    rw [tauPerm_apply]
    have h1 : ((a + 2 : ℕ) : ZMod n) ≠ ((1 : ℕ) : ZMod n) := by simpa using h1a2.symm
    have h2 : ((a + 2 : ℕ) : ZMod n) ≠ ((1 + 1 : ℕ) : ZMod n) := by simpa using h2a2.symm
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hta_1 : tauPerm n (a + 1) (1 : ZMod n) = (1 : ZMod n) := by
    rw [tauPerm_apply]
    have h2 : (1 : ZMod n) ≠ ((a + 1 + 1 : ℕ) : ZMod n) := by simpa [Nat.add_assoc] using h1a2
    exact Equiv.swap_apply_of_ne_of_ne h1a1 h2
  have hta_2 : tauPerm n (a + 1) (2 : ZMod n) = (2 : ZMod n) := by
    rw [tauPerm_apply]
    have h2 : (2 : ZMod n) ≠ ((a + 1 + 1 : ℕ) : ZMod n) := by simpa [Nat.add_assoc] using h2a2
    exact Equiv.swap_apply_of_ne_of_ne h2a1 h2
  have hta_a1 : tauPerm n (a + 1) ((a + 1 : ℕ) : ZMod n) = ((a + 2 : ℕ) : ZMod n) := by
    rw [tauPerm_apply, Nat.add_assoc]; exact Equiv.swap_apply_left _ _
  have hta_a2 : tauPerm n (a + 1) ((a + 2 : ℕ) : ZMod n) = ((a + 1 : ℕ) : ZMod n) := by
    rw [tauPerm_apply, Nat.add_assoc]; exact Equiv.swap_apply_right _ _
  rcases (mem_transposeTwoSubgroup_iff ha2 han).mp hh with rfl | rfl | rfl | rfl
  · have h1m : T.map (1 : Equiv.Perm (ZMod n))⁻¹.toEmbedding = T := by
      ext x
      simp only [inv_one, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
        exists_eq_right]
    rw [h1m]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [tauPerm_inv]
    exact ⟨mem_map_iff_of_swap_or_fix T (tauPerm n 1) (Or.inr ⟨ht1_1, ht1_2⟩),
      mem_map_iff_of_swap_or_fix T (tauPerm n 1) (Or.inl ⟨ht1_a1, ht1_a2⟩)⟩
  · rw [tauPerm_inv]
    exact ⟨mem_map_iff_of_swap_or_fix T (tauPerm n (a + 1)) (Or.inl ⟨hta_1, hta_2⟩),
      mem_map_iff_of_swap_or_fix T (tauPerm n (a + 1)) (Or.inr ⟨hta_a1, hta_a2⟩)⟩
  · have hinv : (tauPerm n 1 * tauPerm n (a + 1))⁻¹ = tauPerm n 1 * tauPerm n (a + 1) := by
      rw [mul_inv_rev, tauPerm_inv, tauPerm_inv, tauPerm_comm ha2 han]
    rw [hinv]
    refine ⟨mem_map_iff_of_swap_or_fix T _ (Or.inr ⟨?_, ?_⟩),
      mem_map_iff_of_swap_or_fix T _ (Or.inr ⟨?_, ?_⟩)⟩
    · simp [Equiv.Perm.mul_apply, hta_1, ht1_1]
    · simp [Equiv.Perm.mul_apply, hta_2, ht1_2]
    · rw [Equiv.Perm.mul_apply, hta_a1, ht1_a2]
    · rw [Equiv.Perm.mul_apply, hta_a2, ht1_a1]

/-- **Lemma `le:transpose two`** (`main.tex:647-649`): for `1 ≤ k`, `2 * k < n`, `2 ≤ a ≤ n / 2`,
and `a ≠ k`, the vector `x_a` lies in the kernel of `M(n, k)`. -/
theorem wreathMatrix_mulVec_kernelXVec {n k a : ℕ} [NeZero n]
    (hk1 : 1 ≤ k) (hkn : 2 * k < n) (ha2 : 2 ≤ a) (han : a ≤ n / 2) (hak : a ≠ k) :
    wreathMatrix n k *ᵥ kernelXVec n k a = 0 := by
  have han2 : 2 * a ≤ n := by
    have := (Nat.le_div_iff_mul_le zero_lt_two).mp han
    omega
  rw [wreathMatrix_mulVec_eq_zero_iff (by omega)]
  intro T
  rw [dotProduct_kernelXVec]
  by_cases h12 : (1 : ZMod n) ∈ T.1 ↔ (2 : ZMod n) ∈ T.1
  · have h12' : ((1 : ℕ) : ZMod n) ∈ T.1 ↔ ((1 + 1 : ℕ) : ZMod n) ∈ T.1 := by
      simpa using h12
    have hmap : T.1.map (tauPerm n 1).toEmbedding = T.1 := map_tauPerm_eq_self_of_iff h12'
    have hmem_mul : ∀ h : Equiv.Perm (ZMod n),
        T.1 ∈ (wreathObj n k (tauPerm n 1 * h)).val ↔ T.1 ∈ (wreathObj n k h).val := by
      intro h
      rw [← smul_wreathObj, mem_smul_wreath_iff, tauPerm_inv, hmap]
    have hw1 := hmem_mul 1
    rw [mul_one] at hw1
    have hw2 := hmem_mul (tauPerm n (a + 1))
    simp only [wVec_apply, hw1, hw2]
    ring
  · by_cases ha12 : ((a + 1 : ℕ) : ZMod n) ∈ T.1 ↔ ((a + 2 : ℕ) : ZMod n) ∈ T.1
    · have ha12' : ((a + 1 : ℕ) : ZMod n) ∈ T.1 ↔ ((a + 1 + 1 : ℕ) : ZMod n) ∈ T.1 := by
        simpa [Nat.add_assoc] using ha12
      have hmap : T.1.map (tauPerm n (a + 1)).toEmbedding = T.1 :=
        map_tauPerm_eq_self_of_iff ha12'
      have hmem_mul : ∀ h : Equiv.Perm (ZMod n),
          T.1 ∈ (wreathObj n k (tauPerm n (a + 1) * h)).val ↔ T.1 ∈ (wreathObj n k h).val := by
        intro h
        rw [← smul_wreathObj, mem_smul_wreath_iff, tauPerm_inv, hmap]
      have hw1 := hmem_mul 1
      rw [mul_one] at hw1
      have hw2 := hmem_mul (tauPerm n 1)
      rw [← tauPerm_comm ha2 han2] at hw2
      simp only [wVec_apply, hw1, hw2]
      ring
    · have hnot : ∀ h ∈ transposeTwoSubgroup n a, T.1 ∉ (wreathObj n k h).val := by
        intro h hh hmem
        rw [← mul_one h, ← smul_wreathObj, mem_smul_wreath_iff, wreathObj_val,
          Finset.mem_wreath_iff_exists_cyclicShiftBlock] at hmem
        obtain ⟨i, hi⟩ := hmem
        have hmap1 : ∀ S : Finset (ZMod n), S.map (1 : Equiv.Perm (ZMod n)).toEmbedding = S :=
          fun S ↦ by
            ext x
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
              exists_eq_right]
        rw [hmap1] at hi
        have hiff := iff_mem_map_tauPerm_self ha2 han2 T.1 hh
        rw [← hi] at hiff
        exact cyclicShiftBlock_not_both_odd_cuts hk1 hkn ha2 han2 hak (i * (k : ZMod n))
          (fun h' ↦ h12 (hiff.1.mp h')) (fun h' ↦ ha12 (hiff.2.mp h'))
      have h1 : T.1 ∉ (wreathObj n k 1).val :=
        hnot 1 ((mem_transposeTwoSubgroup_iff ha2 han2).mpr (Or.inl rfl))
      have h2 : T.1 ∉ (wreathObj n k (tauPerm n 1)).val :=
        hnot _ ((mem_transposeTwoSubgroup_iff ha2 han2).mpr (Or.inr (Or.inl rfl)))
      have h3 : T.1 ∉ (wreathObj n k (tauPerm n (a + 1))).val :=
        hnot _ ((mem_transposeTwoSubgroup_iff ha2 han2).mpr (Or.inr (Or.inr (Or.inl rfl))))
      have h4 : T.1 ∉ (wreathObj n k (tauPerm n 1 * tauPerm n (a + 1))).val :=
        hnot _ ((mem_transposeTwoSubgroup_iff ha2 han2).mpr (Or.inr (Or.inr (Or.inr rfl))))
      simp only [wVec_apply, h1, h2, h3, h4, ↓reduceIte]
      ring

/-- Concrete non-vacuity witness for Lemma `le:transpose two`: `x₃ ≠ 0` when `n = 7`, `k = 2`. -/
theorem kernelXVec_seven_two_three_ne_zero : kernelXVec 7 2 3 ≠ 0 := by
  intro hzero
  have hval := congrFun hzero (wreathObj 7 2 1)
  have hmem23 : ({2, 3} : Finset (ZMod 7)) ∈ (wreathObj 7 2 1).val := by
    rw [wreathObj_val]
    decide
  have hmem34 : ({3, 4} : Finset (ZMod 7)) ∈ (wreathObj 7 2 1).val := by
    rw [wreathObj_val]
    decide
  have hne1 : wreathObj 7 2 1 ≠ wreathObj 7 2 (tauPerm 7 1) := by
    intro hEq
    have hmem : ({2, 3} : Finset (ZMod 7)) ∈ (wreathObj 7 2 (tauPerm 7 1)).val := hEq ▸ hmem23
    rw [wreathObj_val, tauPerm_def] at hmem
    exact absurd hmem (by decide)
  have hne2 : wreathObj 7 2 1 ≠ wreathObj 7 2 (tauPerm 7 4) := by
    intro hEq
    have hmem : ({3, 4} : Finset (ZMod 7)) ∈ (wreathObj 7 2 (tauPerm 7 4)).val := hEq ▸ hmem34
    rw [wreathObj_val, tauPerm_def] at hmem
    exact absurd hmem (by decide)
  have hne3 : wreathObj 7 2 1 ≠ wreathObj 7 2 (tauPerm 7 1 * tauPerm 7 4) := by
    intro hEq
    have hmem : ({3, 4} : Finset (ZMod 7)) ∈
        (wreathObj 7 2 (tauPerm 7 1 * tauPerm 7 4)).val := hEq ▸ hmem34
    rw [wreathObj_val, tauPerm_def, tauPerm_def] at hmem
    exact absurd hmem (by decide)
  simp only [kernelXVec_apply, Pi.zero_apply, ↓reduceIte, hne1, hne2, hne3] at hval
  norm_num at hval

/-! ### 2. Linear-Character Orbit Vectors -/

open scoped Pointwise in
/-- The stabilizer `S_{n, T}` of the `k`-subset `T` in `Equiv.Perm (ZMod n)` (`main.tex:658`). -/
def subsetStabilizer (n k : ℕ) (T : Johnson.Slice (ZMod n) k) :
    Subgroup (Equiv.Perm (ZMod n)) :=
  MulAction.stabilizer (Equiv.Perm (ZMod n)) T.1

open scoped Pointwise in
/-- Definitional unfolding of `subsetStabilizer`. -/
theorem subsetStabilizer_def (n k : ℕ) (T : Johnson.Slice (ZMod n) k) :
    subsetStabilizer n k T = MulAction.stabilizer (Equiv.Perm (ZMod n)) T.1 := (rfl)

/-- Membership in `subsetStabilizer n k T` via `Finset.map`. -/
@[simp]
theorem mem_subsetStabilizer_iff {n k : ℕ} (T : Johnson.Slice (ZMod n) k)
    (π : Equiv.Perm (ZMod n)) :
    π ∈ subsetStabilizer n k T ↔ T.1.map π.toEmbedding = T.1 := by
  classical
  open scoped Pointwise in
  rw [subsetStabilizer_def, MulAction.mem_stabilizer_iff]
  have hsmul : π • T.1 = T.1.map π.toEmbedding := by
    rw [Finset.smul_finset_def, Finset.map_eq_image]
    rfl
  rw [hsmul]

/-- Membership in `subsetStabilizer n k T` via `permSlice`. -/
theorem mem_subsetStabilizer_iff_permSlice {n k : ℕ} (T : Johnson.Slice (ZMod n) k)
    (π : Equiv.Perm (ZMod n)) :
    π ∈ subsetStabilizer n k T ↔ permSlice π T = T := by
  rw [mem_subsetStabilizer_iff, Subtype.ext_iff, permSlice_val]

/-- **Character orthogonality against the trivial character**: a nontrivial linear character
`χ : K →* ℂˣ` on a finite group `K` sums to `0`. -/
theorem sum_linearCharacter_eq_zero_of_ne_one {K : Type*} [Group K] [Fintype K]
    (χ : K →* ℂˣ) (hχ : χ ≠ 1) :
    ∑ g : K, (χ g : ℂ) = 0 := by
  have hex : ∃ k₀ : K, χ k₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MonoidHom.ext h)
  obtain ⟨k₀, hk₀⟩ := hex
  have hshift : (χ k₀ : ℂ) * ∑ g : K, (χ g : ℂ) = ∑ g : K, (χ g : ℂ) := by
    rw [Finset.mul_sum]
    calc
      ∑ g : K, (χ k₀ : ℂ) * (χ g : ℂ) = ∑ g : K, (χ (k₀ * g) : ℂ) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [map_mul]
      _ = ∑ g : K, (χ g : ℂ) := Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun _ ↦ rfl
  have hzero : ((χ k₀ : ℂ) - 1) * ∑ g : K, (χ g : ℂ) = 0 := by
    calc
      ((χ k₀ : ℂ) - 1) * ∑ g : K, (χ g : ℂ)
          = (χ k₀ : ℂ) * ∑ g : K, (χ g : ℂ) - ∑ g : K, (χ g : ℂ) := by ring
      _ = 0 := sub_eq_zero.mpr hshift
  have hne : (χ k₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hk₀ (Units.ext h))
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- **Orthogonality of distinct linear characters** (`main.tex:655`): if `ρ ≠ η` are linear
characters of a finite group `H`, then `∑ h : H, ρ h * star (η h) = 0`. -/
theorem sum_linearCharacter_mul_conj_eq_zero_of_ne {H : Type*} [Group H] [Fintype H]
    {ρ η : H →* ℂˣ} (h : ρ ≠ η) :
    ∑ g : H, (ρ g : ℂ) * star (η g : ℂ) = 0 := by
  have hpow : ∀ g : H, (η g : ℂ) ^ Fintype.card H = 1 := fun g ↦ by
    have hg : (η g) ^ Fintype.card H = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    simpa using congrArg Units.val hg
  have hstar : ∀ g : H, star (η g : ℂ) = (η g⁻¹ : ℂ) := fun g ↦ by
    have hnorm : ‖(η g : ℂ)‖ = 1 := by
      have hn : ‖(η g : ℂ)‖ ^ Fintype.card H = 1 := by
        rw [← norm_pow, hpow g, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn
    have hmul : (η g : ℂ) * star (η g : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hinv : (η g : ℂ) * (η g⁻¹ : ℂ) = 1 := by simp
    exact mul_left_cancel₀ (Units.ne_zero (η g)) (hmul.trans hinv.symm)
  have hne : ρ * η⁻¹ ≠ 1 := fun heq ↦ h (eq_of_mul_inv_eq_one heq)
  calc
    ∑ g : H, (ρ g : ℂ) * star (η g : ℂ)
        = ∑ g : H, ((ρ * η⁻¹) g : ℂ) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hstar g]
          simp [MonoidHom.mul_apply, map_inv]
    _ = 0 := sum_linearCharacter_eq_zero_of_ne_one (ρ * η⁻¹) hne

/-- Equivalence between `H →* ℂˣ` and `H →* ℂ` for any group `H` (`main.tex:656`). -/
def linearCharacterEquivMonoidHom (H : Type*) [Group H] : (H →* ℂˣ) ≃ (H →* ℂ) where
  toFun ρ := (Units.coeHom ℂ).comp ρ
  invFun ρ := ρ.toHomUnits
  left_inv _ := MonoidHom.ext fun _ ↦ Units.ext rfl
  right_inv _ := MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem linearCharacterEquivMonoidHom_apply {H : Type*} [Group H] (ρ : H →* ℂˣ) (h : H) :
    linearCharacterEquivMonoidHom H ρ h = (ρ h : ℂ) := (rfl)

@[simp]
theorem linearCharacterEquivMonoidHom_symm_apply {H : Type*} [Group H] (ρ : H →* ℂ) (h : H) :
    ((linearCharacterEquivMonoidHom H).symm ρ h : ℂ) = ρ h := (rfl)

/-- The orbit-sum vector `∑_{h ∈ H} ρ(h) e_{h • ℱ}` from Lemma `le:vectors in kernel`
(`main.tex:660`). -/
noncomputable def charOrbitVec (n k : ℕ) [NeZero n] (H : Subgroup (Equiv.Perm (ZMod n)))
    (ρ : H →* ℂˣ) (ℱ : Wreath n k) : Wreath n k → ℂ :=
  let _ : Fintype H := Fintype.ofFinite H
  fun ℱ' ↦ ∑ h : H, if (h : Equiv.Perm (ZMod n)) • ℱ = ℱ' then (ρ h : ℂ) else 0

/-- Definitional unfolding of `charOrbitVec`. -/
theorem charOrbitVec_def (n k : ℕ) [NeZero n] (H : Subgroup (Equiv.Perm (ZMod n)))
    (ρ : H →* ℂˣ) (ℱ : Wreath n k) :
    charOrbitVec n k H ρ ℱ =
      let _ : Fintype H := Fintype.ofFinite H
      fun ℱ' ↦ ∑ h : H, if (h : Equiv.Perm (ZMod n)) • ℱ = ℱ' then (ρ h : ℂ) else 0 := (rfl)

/-- Pointwise evaluation of `charOrbitVec` with an arbitrary `Fintype H` instance. -/
theorem charOrbitVec_apply (n k : ℕ) [NeZero n] (H : Subgroup (Equiv.Perm (ZMod n)))
    (instF : Fintype H) (ρ : H →* ℂˣ) (ℱ ℱ' : Wreath n k) :
    charOrbitVec n k H ρ ℱ ℱ' =
      @Finset.sum H ℂ _ (@Finset.univ H instF)
        (fun h ↦ if (h : Equiv.Perm (ZMod n)) • ℱ = ℱ' then (ρ h : ℂ) else 0) := by
  rw [charOrbitVec_def]
  cases Subsingleton.elim (Fintype.ofFinite H) instF
  rfl

/-- Expression of `charOrbitVec` as `∑ h : H, (ρ h : ℂ) • Pi.single (h • ℱ) 1`. -/
theorem charOrbitVec_eq_sum_single (n k : ℕ) [NeZero n] (H : Subgroup (Equiv.Perm (ZMod n)))
    [Fintype H] (ρ : H →* ℂˣ) (ℱ : Wreath n k) :
    charOrbitVec n k H ρ ℱ =
      ∑ h : H, (ρ h : ℂ) • Pi.single ((h : Equiv.Perm (ZMod n)) • ℱ) (1 : ℂ) := by
  ext ℱ'
  rw [charOrbitVec_apply n k H ‹Fintype H›, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases heq : (h : Equiv.Perm (ZMod n)) • ℱ = ℱ'
  · simp [heq]
  · simp [heq]

/-- Complex kernel characterization: `(M(n, k).map ↑) *ᵥ v = 0` iff `v` is orthogonal to every
complexified indicator vector `w_T` when `k ≤ n`. -/
theorem wreathMatrix_complex_mulVec_eq_zero_iff {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (v : Wreath n k → ℂ) :
    (wreathMatrix n k).map (algebraMap ℝ ℂ) *ᵥ v = 0 ↔
      ∀ T : Johnson.Slice (ZMod n) k, (fun ℱ ↦ (wVec n k T ℱ : ℂ)) ⬝ᵥ v = 0 := by
  have hmul_re : ∀ ℱ,
      (((wreathMatrix n k).map (algebraMap ℝ ℂ) *ᵥ v) ℱ).re =
        (wreathMatrix n k *ᵥ (Complex.re ∘ v)) ℱ := fun ℱ ↦ by
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have hmul_im : ∀ ℱ,
      (((wreathMatrix n k).map (algebraMap ℝ ℂ) *ᵥ v) ℱ).im =
        (wreathMatrix n k *ᵥ (Complex.im ∘ v)) ℱ := fun ℱ ↦ by
    simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  have hdot_re : ∀ T : Johnson.Slice (ZMod n) k,
      ((fun ℱ ↦ (wVec n k T ℱ : ℂ)) ⬝ᵥ v).re = wVec n k T ⬝ᵥ (Complex.re ∘ v) := fun T ↦ by
    simp [dotProduct, Complex.re_sum]
  have hdot_im : ∀ T : Johnson.Slice (ZMod n) k,
      ((fun ℱ ↦ (wVec n k T ℱ : ℂ)) ⬝ᵥ v).im = wVec n k T ⬝ᵥ (Complex.im ∘ v) := fun T ↦ by
    simp [dotProduct, Complex.im_sum]
  constructor
  · intro hv T
    have hre : wreathMatrix n k *ᵥ (Complex.re ∘ v) = 0 := by
      ext ℱ
      rw [← hmul_re ℱ, hv]
      rfl
    have him : wreathMatrix n k *ᵥ (Complex.im ∘ v) = 0 := by
      ext ℱ
      rw [← hmul_im ℱ, hv]
      rfl
    apply Complex.ext
    · rw [hdot_re, (wreathMatrix_mulVec_eq_zero_iff hk _).mp hre T]; rfl
    · rw [hdot_im, (wreathMatrix_mulVec_eq_zero_iff hk _).mp him T]; rfl
  · intro hv
    have hre : wreathMatrix n k *ᵥ (Complex.re ∘ v) = 0 :=
      (wreathMatrix_mulVec_eq_zero_iff hk _).mpr fun T ↦ by
        rw [← hdot_re, hv T]; rfl
    have him : wreathMatrix n k *ᵥ (Complex.im ∘ v) = 0 :=
      (wreathMatrix_mulVec_eq_zero_iff hk _).mpr fun T ↦ by
        rw [← hdot_im, hv T]; rfl
    ext ℱ
    apply Complex.ext
    · rw [hmul_re, hre]; rfl
    · rw [hmul_im, him]; rfl

/-- **Lemma `le:vectors in kernel`** (`main.tex:659-661`): if `ρ` is a linear character of a
subgroup `H ≤ Equiv.Perm (ZMod n)` whose restriction to `H ⊓ subsetStabilizer n k T` is
nontrivial for every `k`-subset `T`, then `charOrbitVec n k H ρ ℱ` lies in the complex kernel of
`M(n, k)` (assuming `k ≤ n`). -/
theorem wreathMatrix_mulVec_charOrbitVec {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (H : Subgroup (Equiv.Perm (ZMod n))) (ρ : H →* ℂˣ)
    (hρ : ∀ T : Johnson.Slice (ZMod n) k,
      ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ subsetStabilizer n k T ≤ H)) ≠ 1)
    (ℱ : Wreath n k) :
    (wreathMatrix n k).map (algebraMap ℝ ℂ) *ᵥ charOrbitVec n k H ρ ℱ = 0 := by
  classical
  rw [wreathMatrix_complex_mulVec_eq_zero_iff hk]
  intro T
  have hinner : (fun ℱ' ↦ (wVec n k T ℱ' : ℂ)) ⬝ᵥ charOrbitVec n k H ρ ℱ =
      ∑ h : H, if T.1 ∈ ((h : Equiv.Perm (ZMod n)) • ℱ).val then (ρ h : ℂ) else 0 := by
    simp only [dotProduct, charOrbitVec_apply n k H inferInstance]
    calc
      ∑ ℱ' : Wreath n k, (wVec n k T ℱ' : ℂ) *
          ∑ h : H, (if (h : Equiv.Perm (ZMod n)) • ℱ = ℱ' then (ρ h : ℂ) else 0)
          = ∑ ℱ' : Wreath n k, ∑ h : H,
              if (h : Equiv.Perm (ZMod n)) • ℱ = ℱ'
              then (wVec n k T ℱ' : ℂ) * (ρ h : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun ℱ' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ h : H, ∑ ℱ' : Wreath n k,
              if (h : Equiv.Perm (ZMod n)) • ℱ = ℱ'
              then (wVec n k T ℱ' : ℂ) * (ρ h : ℂ) else 0 := Finset.sum_comm
      _ = ∑ h : H, (wVec n k T ((h : Equiv.Perm (ZMod n)) • ℱ) : ℂ) * (ρ h : ℂ) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp
      _ = ∑ h : H, if T.1 ∈ ((h : Equiv.Perm (ZMod n)) • ℱ).val then (ρ h : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp only [wVec_apply]
            split_ifs <;> simp
  have hpart : ∀ h : H,
      (if T.1 ∈ ((h : Equiv.Perm (ZMod n)) • ℱ).val then (ρ h : ℂ) else 0) =
        ∑ S ∈ ℱ.val,
          if S.map (h : Equiv.Perm (ZMod n)).toEmbedding = T.1 then (ρ h : ℂ) else 0 := by
    intro h
    simp_rw [smul_wreath_val, Finset.mem_image]
    by_cases hex : ∃ S ∈ ℱ.val, S.map (h : Equiv.Perm (ZMod n)).toEmbedding = T.1
    · obtain ⟨S₀, hS₀, hEq₀⟩ := hex
      rw [ite_eq_left_iff.mpr (fun hneg ↦ absurd ⟨S₀, hS₀, hEq₀⟩ hneg)]
      symm
      refine (Finset.sum_eq_single S₀ (fun S _ hne ↦ ?_)
        (fun hnot ↦ absurd hS₀ hnot)).trans (by simp [hEq₀])
      exact ite_eq_right_iff.mpr fun hEq ↦
        absurd (Finset.map_injective (h : Equiv.Perm (ZMod n)).toEmbedding
          (hEq.trans hEq₀.symm)) hne
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hex)]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ite_eq_right_iff.mpr fun hEq ↦
        absurd ⟨S, hS, hEq⟩ hex
  rw [hinner]
  calc
    ∑ h : H, (if T.1 ∈ ((h : Equiv.Perm (ZMod n)) • ℱ).val then (ρ h : ℂ) else 0)
        = ∑ h : H, ∑ S ∈ ℱ.val,
            if S.map (h : Equiv.Perm (ZMod n)).toEmbedding = T.1 then (ρ h : ℂ) else 0 :=
          Finset.sum_congr rfl fun h _ ↦ hpart h
    _ = ∑ S ∈ ℱ.val, ∑ h : H,
            if S.map (h : Equiv.Perm (ZMod n)).toEmbedding = T.1 then (ρ h : ℂ) else 0 :=
          Finset.sum_comm
    _ = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          by_cases hreach : ∃ h' : H, S.map (h' : Equiv.Perm (ZMod n)).toEmbedding = T.1
          · obtain ⟨h', hh'⟩ := hreach
            have hshift :
                ∑ h : H, (if S.map (h : Equiv.Perm (ZMod n)).toEmbedding = T.1
                  then (ρ h : ℂ) else 0) =
                  (∑ g : H, if (g : Equiv.Perm (ZMod n)) ∈ subsetStabilizer n k T
                    then (ρ g : ℂ) else 0) * (ρ h' : ℂ) := by
              rw [Finset.sum_mul]
              refine (Fintype.sum_equiv (Equiv.mulRight h') _ _ fun g ↦ ?_).symm
              have hcomp :
                  S.map ((g : Equiv.Perm (ZMod n)) * (h' : Equiv.Perm (ZMod n))).toEmbedding =
                    T.1.map (g : Equiv.Perm (ZMod n)).toEmbedding := by
                rw [← hh', Finset.map_map]
                rfl
              have hmem_iff :
                  S.map ((g : Equiv.Perm (ZMod n)) * (h' : Equiv.Perm (ZMod n))).toEmbedding =
                    T.1 ↔ (g : Equiv.Perm (ZMod n)) ∈ subsetStabilizer n k T := by
                rw [hcomp, mem_subsetStabilizer_iff]
              have hmul_eq : ((Equiv.mulRight h' g : H) : Equiv.Perm (ZMod n)) =
                  (g : Equiv.Perm (ZMod n)) * (h' : Equiv.Perm (ZMod n)) := rfl
              rw [hmul_eq]
              by_cases hg : (g : Equiv.Perm (ZMod n)) ∈ subsetStabilizer n k T
              · simp [hg, hmem_iff.mpr hg, map_mul]
              · have hneg :
                    S.map ((g : Equiv.Perm (ZMod n)) * (h' : Equiv.Perm (ZMod n))).toEmbedding ≠
                      T.1 := fun hc ↦ hg (hmem_iff.mp hc)
                simp [hg, hneg]
            have hstab_sum :
                (∑ g : H, if (g : Equiv.Perm (ZMod n)) ∈ subsetStabilizer n k T
                  then (ρ g : ℂ) else 0) =
                  ∑ x : ↥(H ⊓ subsetStabilizer n k T),
                    ((ρ.comp (Subgroup.inclusion
                      (inf_le_left : H ⊓ subsetStabilizer n k T ≤ H))) x : ℂ) := by
              let K : Subgroup H := (subsetStabilizer n k T).subgroupOf H
              let e : K ≃ ↥(H ⊓ subsetStabilizer n k T) :=
                { toFun := fun x ↦ ⟨(x.1 : Equiv.Perm (ZMod n)), x.1.2, x.2⟩
                  invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
                  left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                  right_inv := fun _ ↦ Subtype.ext rfl }
              have h1 : (∑ g : H, if (g : Equiv.Perm (ZMod n)) ∈ subsetStabilizer n k T
                  then (ρ g : ℂ) else 0) = ∑ x : K, (ρ x.1 : ℂ) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                  (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
                  (fun _ _ ↦ rfl)
              rw [h1]
              exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
            rw [hshift, hstab_sum,
              sum_linearCharacter_eq_zero_of_ne_one
                (ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ subsetStabilizer n k T ≤ H)))
                (hρ T),
              zero_mul]
          · refine Finset.sum_eq_zero fun h _ ↦ ite_eq_right_iff.mpr fun hEq ↦
              absurd ⟨h, hEq⟩ hreach

/-! ### 3. Frobenius Reciprocity Reformulation -/

/-- Equivalence between restriction along `H ⊓ L ≤ H` and along `(L.subgroupOf H) ≤ H`. -/
theorem restriction_inf_ne_one_iff_subgroupOf {G : Type*} [Group G] (H L : Subgroup G)
    (ρ : H →* ℂˣ) :
    ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ L ≤ H)) ≠ 1 ↔
      ρ.comp (L.subgroupOf H).subtype ≠ 1 := by
  let e : ↥(L.subgroupOf H) ≃* ↥(H ⊓ L) :=
    { toFun := fun x ↦ ⟨(x.1 : G), x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  constructor <;> intro h heq <;> apply h <;> ext x
  · have h1 := congrArg (fun f : ↥(L.subgroupOf H) →* ℂˣ ↦ f (e.symm x)) heq
    exact congrArg Units.val h1
  · have h1 := congrArg (fun f : ↥(H ⊓ L) →* ℂˣ ↦ f (e x)) heq
    exact congrArg Units.val h1

open CategoryTheory in
/-- **Remark `re:Frobenius`** (`main.tex:673-675`, intertwiner-dimension form): for subgroups
`K ≤ H ≤ G` with `[K.FiniteIndex]` and a linear character `ρ : H →* ℂˣ`, `ρ|_K ≠ 1` iff
`Hom_H(ρ, 1_K ↑_K^H)` is zero-dimensional. -/
theorem restriction_ne_one_iff_finrank_hom_indFDRep_eq_zero {G : Type*} [Group G]
    (H : Subgroup G) (K : Subgroup H) [K.FiniteIndex] (ρ : H →* ℂˣ) :
    ρ.comp K.subtype ≠ 1 ↔
      Module.finrank ℂ
        (FDRep.ofLinearCharacter (k := ℂ) ρ ⟶
          TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ K ℂ))) = 0 := by
  rw [← FDRep.finrank_hom_resFDRep]
  change _ ↔ Module.finrank ℂ
    ((Action.res (FGModuleCat ℂ) K.subtype).obj
      (FDRep.ofLinearCharacter (k := ℂ) ρ) ⟶
      FDRep.of (Representation.trivial ℂ K ℂ)) = 0
  rw [FDRep.actionRes_obj_ofLinearCharacter]
  have htriv : FDRep.of (Representation.trivial ℂ K ℂ) =
      FDRep.ofLinearCharacter (k := ℂ) (1 : K →* ℂˣ) := by
    rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one]
  rw [htriv]
  have hfin : Module.finrank ℂ
      (FDRep.ofLinearCharacter (k := ℂ) (ρ.comp K.subtype) ⟶
        FDRep.ofLinearCharacter (k := ℂ) (1 : K →* ℂˣ)) = 0 ↔
      IsEmpty (FDRep.ofLinearCharacter (k := ℂ) (ρ.comp K.subtype) ≅
        FDRep.ofLinearCharacter (k := ℂ) (1 : K →* ℂˣ)) := by
    constructor
    · intro hdim
      refine ⟨fun e ↦ ?_⟩
      let A := FDRep.ofLinearCharacter (k := ℂ) (ρ.comp K.subtype)
      have hnt : Nontrivial A := Module.finrank_pos_iff.mp
        (by rw [FDRep.finrank_ofLinearCharacter]; exact Nat.zero_lt_one)
      obtain ⟨v, hv⟩ := @exists_ne A hnt 0
      have hne : e.hom ≠ 0 := by
        intro hz
        have hcomp : (0 : A ⟶ A) = 𝟙 A := by
          simpa [hz] using e.hom_inv_id
        have h1 : (0 : A ⟶ A).hom.hom v = (𝟙 A : A ⟶ A).hom.hom v := by rw [hcomp]
        have h0v : (0 : A) = v := by simpa using h1
        exact hv h0v.symm
      have _ : Nontrivial (A ⟶ FDRep.ofLinearCharacter (k := ℂ) (1 : K →* ℂˣ)) :=
        ⟨⟨e.hom, 0, hne⟩⟩
      exact absurd hdim Module.finrank_pos.ne'
    · intro hempty
      exact CategoryTheory.finrank_hom_simple_simple_eq_zero_of_not_iso ℂ
        (fun e ↦ hempty.false e)
  rw [hfin, ← not_nonempty_iff, FDRep.nonempty_iso_ofLinearCharacter_iff]

/-- **Remark `re:Frobenius`** (`main.tex:673-675`, character-pairing form): for a finite subgroup
`H ≤ G`, `K ≤ H`, and `ρ : H →* ℂˣ`, `ρ|_K ≠ 1` iff `⟨χ_ρ, χ_{1_K ↑_K^H}⟩_H = 0`. -/
theorem restriction_ne_one_iff_characterPairing_indFDRep_eq_zero {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (K : Subgroup H) (ρ : H →* ℂˣ) :
    ρ.comp K.subtype ≠ 1 ↔
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (FDRep.ofLinearCharacter (k := ℂ) ρ))
        (TauCeti.ClassFunction.ofFDRep
          (TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ K ℂ)))) = 0 := by
  have hH : IsUnit (Nat.card H : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    exact Ne.isUnit (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let : Invertible (Nat.card H : ℂ) := hH.invertible
  rw [TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank, Nat.cast_eq_zero,
    ← restriction_ne_one_iff_finrank_hom_indFDRep_eq_zero H K ρ]

/-- **Remark `re:Frobenius`** (`main.tex:673-675`, permutation-character form): `ρ|_K ≠ 1` iff
`ρ` has zero pairing with the permutation character of `H` acting on `H ⧸ K`. -/
theorem restriction_ne_one_iff_characterPairing_perm_eq_zero {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (K : Subgroup H) (ρ : H →* ℂˣ) :
    ρ.comp K.subtype ≠ 1 ↔
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofCharacter (FDRep.ofLinearCharacter (k := ℂ) ρ).ρ)
        (TauCeti.ClassFunction.ofCharacter (Representation.ofMulAction ℂ H (H ⧸ K))) = 0 := by
  rw [restriction_ne_one_iff_characterPairing_indFDRep_eq_zero H K ρ]
  have heq :
      TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ K ℂ))) =
        TauCeti.ClassFunction.ofCharacter (Representation.ofMulAction ℂ H (H ⧸ K)) := by
    ext g
    rw [TauCeti.ClassFunction.ofFDRep_apply, TauCeti.ClassFunction.ofCharacter_apply]
    have e1 := TauCeti.indFDRepForgetEquiv (FDRep.of (Representation.trivial ℂ K ℂ))
    have e2 : (Rep.ind K.subtype ((CategoryTheory.forget₂ (FDRep ℂ K) (Rep ℂ K)).obj
        (FDRep.of (Representation.trivial ℂ K ℂ)))).ρ.Equiv
        (Representation.ofMulAction ℂ H (H ⧸ K)) := TauCeti.indTrivialEquiv ℂ K
    have hch := Representation.char_iso (e1.trans e2)
    simpa [FDRep.character_forget₂_obj] using congrFun hch g
  rw [TauCeti.ClassFunction.ofFDRep_eq_ofCharacter, heq]

/-! ### 4. Symmetric Subgroup Vectors `y_{a, ℱ}` -/

/-- The subgroup `S_a ≤ S_n` of permutations of `ZMod n` fixing every element outside
`[a]_n = Finset.cyclicShiftBlock n a 0`. -/
def symSubgroup (n a : ℕ) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {σ | ∀ x ∉ Finset.cyclicShiftBlock n a 0, σ x = x}
  mul_mem' {σ τ} hσ hτ x hx := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hτ x hx, hσ x hx]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ x hx := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (hσ x hx).symm

/-- Definitional unfolding of `symSubgroup`. -/
theorem symSubgroup_def (n a : ℕ) :
    (symSubgroup n a : Set (Equiv.Perm (ZMod n))) =
      {σ | ∀ x ∉ Finset.cyclicShiftBlock n a 0, σ x = x} := (rfl)

/-- Membership characterization for `symSubgroup`. -/
@[simp]
theorem mem_symSubgroup_iff {n a : ℕ} (σ : Equiv.Perm (ZMod n)) :
    σ ∈ symSubgroup n a ↔ ∀ x ∉ Finset.cyclicShiftBlock n a 0, σ x = x := Iff.rfl

/-- The alternating orbit vector `y_{a, ℱ} = ∑_{σ ∈ S_a} sgn(σ) e_{σ • ℱ}` from Section 5
(`main.tex:645`). -/
noncomputable def kernelYVec (n k a : ℕ) [NeZero n] (ℱ : Wreath n k) : Wreath n k → ℝ :=
  let _ : Fintype (symSubgroup n a) := Fintype.ofFinite (symSubgroup n a)
  fun ℱ' ↦ ∑ σ : symSubgroup n a,
    if (σ : Equiv.Perm (ZMod n)) • ℱ = ℱ'
    then ((Equiv.Perm.sign (σ : Equiv.Perm (ZMod n)) : ℤ) : ℝ)
    else 0

/-- Definitional unfolding of `kernelYVec`. -/
theorem kernelYVec_def (n k a : ℕ) [NeZero n] (ℱ : Wreath n k) :
    kernelYVec n k a ℱ =
      let _ : Fintype (symSubgroup n a) := Fintype.ofFinite (symSubgroup n a)
      fun ℱ' ↦ ∑ σ : symSubgroup n a,
        if (σ : Equiv.Perm (ZMod n)) • ℱ = ℱ'
        then ((Equiv.Perm.sign (σ : Equiv.Perm (ZMod n)) : ℤ) : ℝ)
        else 0 := (rfl)

/-- Pointwise evaluation of `kernelYVec` with an arbitrary `Fintype (symSubgroup n a)`
instance. -/
theorem kernelYVec_apply (n k a : ℕ) [NeZero n] (instF : Fintype (symSubgroup n a))
    (ℱ ℱ' : Wreath n k) :
    kernelYVec n k a ℱ ℱ' =
      @Finset.sum (symSubgroup n a) ℝ _ (@Finset.univ (symSubgroup n a) instF)
        (fun σ ↦ if (σ : Equiv.Perm (ZMod n)) • ℱ = ℱ'
          then ((Equiv.Perm.sign (σ : Equiv.Perm (ZMod n)) : ℤ) : ℝ)
          else 0) := by
  rw [kernelYVec_def]
  cases Subsingleton.elim (Fintype.ofFinite (symSubgroup n a)) instF
  rfl

private lemma exists_swap_mem_symSubgroup_inf_subsetStabilizer {n k a : ℕ}
    (ha3 : 3 ≤ a) (han : a ≤ n) (T : Johnson.Slice (ZMod n) k) :
    ∃ x y : ZMod n, x ≠ y ∧
      Equiv.swap x y ∈ symSubgroup n a ⊓ subsetStabilizer n k T := by
  let A : Finset (ZMod n) := Finset.cyclicShiftBlock n a 0
  have hcardA : #A = a := Finset.card_cyclicShiftBlock han 0
  have hsplit : #(A ∩ T.1) + #(A \ T.1) = a := by
    rw [Finset.card_inter_add_card_sdiff, hcardA]
  have hswap_sym : ∀ {x y : ZMod n}, x ∈ A → y ∈ A → Equiv.swap x y ∈ symSubgroup n a := by
    intro x y hx hy z hz
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hz (h ▸ hx)) (fun h ↦ hz (h ▸ hy))
  have hswap_stab : ∀ {x y : ZMod n}, (x ∈ T.1 ↔ y ∈ T.1) →
      Equiv.swap x y ∈ subsetStabilizer n k T := by
    intro x y hiff
    rw [mem_subsetStabilizer_iff]
    ext z
    rw [Finset.mem_map_equiv]
    have hsymm : (Equiv.swap x y).symm z = Equiv.swap x y z := Equiv.swap_inv x y ▸ rfl
    rw [hsymm]
    by_cases hzx : z = x
    · subst hzx; simp [hiff]
    · by_cases hzy : z = y
      · subst hzy; simp [hiff]
      · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  by_cases h1 : 1 < #(A ∩ T.1)
  · obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h1
    rw [Finset.mem_inter] at hx hy
    exact ⟨x, y, hne, hswap_sym hx.1 hy.1, hswap_stab ⟨fun _ ↦ hy.2, fun _ ↦ hx.2⟩⟩
  · have h2 : 1 < #(A \ T.1) := by omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_sdiff] at hx hy
    exact ⟨x, y, hne, hswap_sym hx.1 hy.1,
      hswap_stab ⟨fun h ↦ absurd h hx.2, fun h ↦ absurd h hy.2⟩⟩

/-- **Corollary `cor:permute set`** (`main.tex:679-681`): for `3 ≤ a ≤ n` and `k ≤ n`,
the alternating orbit vector `y_{a, ℱ}` lies in the kernel of `M(n, k)`. -/
theorem wreathMatrix_mulVec_kernelYVec {n k a : ℕ} [NeZero n]
    (hk : k ≤ n) (ha3 : 3 ≤ a) (han : a ≤ n) (ℱ : Wreath n k) :
    wreathMatrix n k *ᵥ kernelYVec n k a ℱ = 0 := by
  classical
  let H : Subgroup (Equiv.Perm (ZMod n)) := symSubgroup n a
  let ρ : H →* ℂˣ := (TauCeti.signLinearCharacter ℂ (ZMod n)).comp H.subtype
  have hρ : ∀ T : Johnson.Slice (ZMod n) k,
      ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ subsetStabilizer n k T ≤ H)) ≠ 1 := by
    intro T heq
    obtain ⟨x, y, hne, hmem⟩ := exists_swap_mem_symSubgroup_inf_subsetStabilizer ha3 han T
    have heval := congrArg (fun f : ↥(H ⊓ subsetStabilizer n k T) →* ℂˣ ↦
      f ⟨Equiv.swap x y, hmem⟩) heq
    have hval : (ρ ⟨Equiv.swap x y, hmem.1⟩ : ℂ) = 1 := by
      have h1 : Subgroup.inclusion (inf_le_left : H ⊓ subsetStabilizer n k T ≤ H)
          ⟨Equiv.swap x y, hmem⟩ = ⟨Equiv.swap x y, hmem.1⟩ := rfl
      simpa [h1] using congrArg Units.val heval
    have hsgn : (ρ ⟨Equiv.swap x y, hmem.1⟩ : ℂ) = -1 := by
      simp [ρ, TauCeti.coe_signLinearCharacter_apply, Equiv.Perm.sign_swap hne]
    rw [hsgn] at hval
    norm_num at hval
  have hC := wreathMatrix_mulVec_charOrbitVec hk H ρ hρ ℱ
  have hcast : (fun ℱ' ↦ (kernelYVec n k a ℱ ℱ' : ℂ)) = charOrbitVec n k H ρ ℱ := by
    ext ℱ'
    rw [kernelYVec_apply n k a inferInstance, charOrbitVec_apply n k H inferInstance]
    push_cast
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with heq
    · simp [ρ, TauCeti.coe_signLinearCharacter_apply]
    · simp
  ext ℱ₁
  apply Complex.ofReal_injective
  simp only [Pi.zero_apply, Complex.ofReal_zero]
  have hℱ₁ := congrFun hC ℱ₁
  rw [← hcast] at hℱ₁
  calc
    ((wreathMatrix n k *ᵥ kernelYVec n k a ℱ) ℱ₁ : ℂ)
        = ((wreathMatrix n k).map (algebraMap ℝ ℂ) *ᵥ
            (fun ℱ' ↦ (kernelYVec n k a ℱ ℱ' : ℂ))) ℱ₁ := by
          simp [Matrix.mulVec, dotProduct]
    _ = 0 := hℱ₁

/-- Concrete non-vacuity witness for Corollary `cor:permute set`:
`y_{3, ℱ₁} ≠ 0` when `n = 5`, `k = 2`. -/
theorem kernelYVec_five_two_three_ne_zero :
    kernelYVec 5 2 3 (wreathObj 5 2 1) ≠ 0 := by
  intro hzero
  have hval := congrFun hzero (wreathObj 5 2 1)
  have h34 : ({3, 4} : Finset (ZMod 5)) ∈ (wreathObj 5 2 1).val := by
    rw [wreathObj_val]
    decide
  have h01 : ({0, 1} : Finset (ZMod 5)) ∈ (wreathObj 5 2 1).val := by
    rw [wreathObj_val]
    decide
  have hfix : ∀ σ : symSubgroup 5 3,
      (σ : Equiv.Perm (ZMod 5)) • wreathObj 5 2 1 = wreathObj 5 2 1 → σ = 1 := by
    intro σ hsmul
    have h4not : (4 : ZMod 5) ∉ Finset.cyclicShiftBlock 5 3 0 := by decide
    have h0not : (0 : ZMod 5) ∉ Finset.cyclicShiftBlock 5 3 0 := by decide
    have hs4 : (σ : Equiv.Perm (ZMod 5)) 4 = 4 := σ.2 4 h4not
    have hs0 : (σ : Equiv.Perm (ZMod 5)) 0 = 0 := σ.2 0 h0not
    have h34_mem : ({3, 4} : Finset (ZMod 5)).map (σ : Equiv.Perm (ZMod 5)).toEmbedding ∈
        (wreathObj 5 2 1).val := by
      rw [← hsmul, map_mem_smul_wreath_iff]
      exact h34
    have h01_mem : ({0, 1} : Finset (ZMod 5)).map (σ : Equiv.Perm (ZMod 5)).toEmbedding ∈
        (wreathObj 5 2 1).val := by
      rw [← hsmul, map_mem_smul_wreath_iff]
      exact h01
    rw [wreathObj_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock] at h34_mem h01_mem
    obtain ⟨i₁, hi₁⟩ := h34_mem
    obtain ⟨i₂, hi₂⟩ := h01_mem
    have hmap1 : ∀ S : Finset (ZMod 5), S.map (1 : Equiv.Perm (ZMod 5)).toEmbedding = S :=
      fun S ↦ by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
          exists_eq_right]
    rw [hmap1] at hi₁ hi₂
    have hcases : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := fun y ↦ by
      fin_cases y
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; rfl
    have hs3 : (σ : Equiv.Perm (ZMod 5)) 3 = 3 := by
      have h4in : (4 : ZMod 5) ∈ Finset.cyclicShiftBlock 5 2 (i₁ * ((2 : ℕ) : ZMod 5)) := by
        rw [hi₁, Finset.mem_map]
        exact ⟨4, by simp, hs4⟩
      have hs3in : (σ : Equiv.Perm (ZMod 5)) 3 ∈
          Finset.cyclicShiftBlock 5 2 (i₁ * ((2 : ℕ) : ZMod 5)) := by
        rw [hi₁, Finset.mem_map]
        exact ⟨3, by simp, rfl⟩
      have hne0 : (σ : Equiv.Perm (ZMod 5)) 3 ≠ 0 := fun h ↦
        absurd ((σ : Equiv.Perm (ZMod 5)).injective (h.trans hs0.symm)) (by decide)
      have hne4 : (σ : Equiv.Perm (ZMod 5)) 3 ≠ 4 := fun h ↦
        absurd ((σ : Equiv.Perm (ZMod 5)).injective (h.trans hs4.symm)) (by decide)
      rcases hcases ((σ : Equiv.Perm (ZMod 5)) 3) with h | h | h | h | h
      · exact absurd h hne0
      · rw [h] at hs3in; fin_cases i₁ <;> exact absurd (And.intro h4in hs3in) (by decide)
      · rw [h] at hs3in; fin_cases i₁ <;> exact absurd (And.intro h4in hs3in) (by decide)
      · exact h
      · exact absurd h hne4
    have hs1 : (σ : Equiv.Perm (ZMod 5)) 1 = 1 := by
      have h0in : (0 : ZMod 5) ∈ Finset.cyclicShiftBlock 5 2 (i₂ * ((2 : ℕ) : ZMod 5)) := by
        rw [hi₂, Finset.mem_map]
        exact ⟨0, by simp, hs0⟩
      have hs1in : (σ : Equiv.Perm (ZMod 5)) 1 ∈
          Finset.cyclicShiftBlock 5 2 (i₂ * ((2 : ℕ) : ZMod 5)) := by
        rw [hi₂, Finset.mem_map]
        exact ⟨1, by simp, rfl⟩
      have hne0 : (σ : Equiv.Perm (ZMod 5)) 1 ≠ 0 := fun h ↦
        absurd ((σ : Equiv.Perm (ZMod 5)).injective (h.trans hs0.symm)) (by decide)
      have hne4 : (σ : Equiv.Perm (ZMod 5)) 1 ≠ 4 := fun h ↦
        absurd ((σ : Equiv.Perm (ZMod 5)).injective (h.trans hs4.symm)) (by decide)
      rcases hcases ((σ : Equiv.Perm (ZMod 5)) 1) with h | h | h | h | h
      · exact absurd h hne0
      · exact h
      · rw [h] at hs1in; fin_cases i₂ <;> exact absurd (And.intro h0in hs1in) (by decide)
      · rw [h] at hs1in; fin_cases i₂ <;> exact absurd (And.intro h0in hs1in) (by decide)
      · exact absurd h hne4
    have hs2 : (σ : Equiv.Perm (ZMod 5)) 2 = 2 := by
      have hinj := (σ : Equiv.Perm (ZMod 5)).injective
      have hne0 : (σ : Equiv.Perm (ZMod 5)) 2 ≠ 0 := fun h ↦
        absurd (hinj (h.trans hs0.symm)) (by decide)
      have hne1 : (σ : Equiv.Perm (ZMod 5)) 2 ≠ 1 := fun h ↦
        absurd (hinj (h.trans hs1.symm)) (by decide)
      have hne3 : (σ : Equiv.Perm (ZMod 5)) 2 ≠ 3 := fun h ↦
        absurd (hinj (h.trans hs3.symm)) (by decide)
      have hne4 : (σ : Equiv.Perm (ZMod 5)) 2 ≠ 4 := fun h ↦
        absurd (hinj (h.trans hs4.symm)) (by decide)
      rcases hcases ((σ : Equiv.Perm (ZMod 5)) 2) with h | h | h | h | h
      · exact absurd h hne0
      · exact absurd h hne1
      · exact h
      · exact absurd h hne3
      · exact absurd h hne4
    apply Subtype.ext
    ext x
    fin_cases x
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs3
    · exact hs4
  classical
  rw [kernelYVec_apply 5 2 3 inferInstance, Pi.zero_apply] at hval
  have hsum_eq :
      (∑ σ : symSubgroup 5 3,
        if (σ : Equiv.Perm (ZMod 5)) • wreathObj 5 2 1 = wreathObj 5 2 1
        then ((Equiv.Perm.sign (σ : Equiv.Perm (ZMod 5)) : ℤ) : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (1 : symSubgroup 5 3)]
    · simp
    · intro σ _ hne
      exact ite_eq_right_iff.mpr fun hsmul ↦ absurd (hfix σ hsmul) hne
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum_eq] at hval
  norm_num at hval

end Papers.arxiv_2501_07269
