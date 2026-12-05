module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11786.LocalGlobalCones

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Local-Global Principles for Positive Normal Symmetric Monoids

Formalizes Section 4 (monoid case) of Dinh Van Le (`arXiv:2505.11786v1`, lines 1102–1199):
Hilbert basis helpers, `truncIntVec`, `mergeLastTwoInt`, Lemma 4.6 (`l:between-monoid`),
`chainHilbertBasisVec`/`chainHilbertBasisNorm`, Corollary 4.5 (`c:finte-generation-monoid`), and
the explicit `max p ‖H_p‖` bound for Section 6.

## Formalization Notes
`l:between-monoid` (lines 1155–1158) states `M_n ⊆ ℝ^n` and omits `n ≥ 2` and `v_{n-1}, v_n ∈ ℤ`:
for `M_2 = ℤ_{≥ 0}^2 ⊆ ℝ^2`, `u = (0, 1)` and `v_1 = v_2 = 1/2` satisfy the literal hypotheses but
`(1/2, 1/2) ∉ M_2` (`between_mem_real_counterexample`). `between_mem_of_localSymInvariantInt_normal`
restores `n ≥ 2`, `M_n ⊆ ℤ^n`, and `v_{n-1}, v_n ∈ ℤ`.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators

/-! ### Hilbert basis vector and integer support helpers -/

section HilbertBasisHelpers

/-- The Hilbert basis vectors of a pointed finitely generated integer submonoid `M_n` generate
`M_n`. -/
lemma closure_hilbertBasisVec {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M_n)] [AddMonoid.FG M_n] :
    AddSubmonoid.closure (hilbertBasisVec M_n : Set (Fin n → ℤ)) = M_n := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr (hilbertBasisVec_subset M_n)) fun x hx ↦ ?_
  exact AddSubmonoid.closure_induction (motive := fun (y : M_n) _ ↦
      (y : Fin n → ℤ) ∈ AddSubmonoid.closure (hilbertBasisVec M_n : Set (Fin n → ℤ)))
    (fun y hy ↦ AddSubmonoid.subset_closure ((mem_hilbertBasisVec_iff M_n).mpr
      ⟨y.2, AffineAddMonoid.mem_hilbertBasis_iff.mp hy⟩))
    (zero_mem _) (fun _ _ _ _ iha ihb ↦ add_mem iha ihb)
    ((AffineAddMonoid.closure_hilbertBasis M_n).symm ▸ AddSubmonoid.mem_top (⟨x, hx⟩ : M_n))

/-- Any generating set `S ⊆ M_n` of a pointed finitely generated integer submonoid `M_n` contains
`hilbertBasisVec M_n`. -/
lemma hilbertBasisVec_subset_of_closure_eq {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M_n)] [AddMonoid.FG M_n] {S : Set (Fin n → ℤ)}
    (hS_sub : S ⊆ M_n) (hS_gen : AddSubmonoid.closure S = M_n) :
    (hilbertBasisVec M_n : Set (Fin n → ℤ)) ⊆ S := by
  let S' : Set M_n := {y : M_n | y.1 ∈ S}
  have hS'_gen : AddSubmonoid.closure S' = ⊤ := eq_top_iff.mpr fun y _ ↦
    AddSubmonoid.closure_induction
      (motive := fun z hz ↦ (⟨z, hS_gen ▸ hz⟩ : M_n) ∈ AddSubmonoid.closure S')
      (fun a ha ↦ AddSubmonoid.subset_closure (show (⟨a, hS_sub ha⟩ : M_n) ∈ S' from ha))
      (zero_mem _) (fun _ _ _ _ iha ihb ↦ add_mem iha ihb) (hS_gen.symm ▸ y.2)
  intro x hx; obtain ⟨hxM, hirr⟩ := (mem_hilbertBasisVec_iff M_n).mp hx
  exact AffineAddMonoid.hilbertBasis_subset_of_closure_eq_top hS'_gen
    (AffineAddMonoid.mem_hilbertBasis_iff.mpr hirr : (⟨x, hxM⟩ : M_n) ∈ _)

/-- The Hilbert basis of a `Sym(n)`-invariant positive affine monoid is `Sym(n)`-invariant. -/
lemma localSymActInt_mem_hilbertBasisVec {n : ℕ} {M_n : AddSubmonoid (Fin n → ℤ)}
    [Subsingleton (AddUnits M_n)] [AddMonoid.FG M_n]
    (hM : IsLocalSymInvariantInt (M_n : Set (Fin n → ℤ))) (σ : Equiv.Perm (Fin n))
    {x : Fin n → ℤ} (hx : x ∈ hilbertBasisVec M_n) :
    localSymActInt n σ x ∈ hilbertBasisVec M_n := by
  let e : M_n ≃+ M_n :=
    { toFun := fun y ↦ ⟨localSymActInt n σ y.1, hM.localSymActInt_mem σ y.2⟩
      invFun := fun y ↦ ⟨localSymActInt n σ⁻¹ y.1, hM.localSymActInt_mem σ⁻¹ y.2⟩
      left_inv := fun y ↦ Subtype.ext (by simp [← localSymActInt_mul, localSymActInt_one])
      right_inv := fun y ↦ Subtype.ext (by simp [← localSymActInt_mul, localSymActInt_one])
      map_add' := fun y z ↦ Subtype.ext (map_add (localSymActInt n σ) y.1 z.1) }
  obtain ⟨hxM, hirr⟩ := (mem_hilbertBasisVec_iff M_n).mp hx
  exact (mem_hilbertBasisVec_iff M_n).mpr
    ⟨hM.localSymActInt_mem σ hxM, (AddEquiv.addIrreducible_iff e).mpr hirr⟩

/-- The maximum Hilbert basis norm of `M_n` vanishes if and only if `M_n = ⊥`. -/
lemma hilbertBasisNorm_eq_zero_iff {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M_n)] [AddMonoid.FG M_n] :
    hilbertBasisNorm M_n = 0 ↔ M_n = ⊥ := by
  rw [hilbertBasisNorm_def]; refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hempty : hilbertBasisVec M_n = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have hle : localIntNorm x ≤ 0 := h0 ▸ Finset.le_sup hx
      obtain ⟨i, hi⟩ := Function.ne_iff.mp
        fun h ↦ ((mem_hilbertBasisVec_iff M_n).mp hx).2.ne_zero (Subtype.ext h)
      have hpos : 0 < localIntNorm x := by
        rw [localIntNorm_def]; exact (Int.natAbs_pos.mpr hi).trans_le
          (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j).natAbs) (Finset.mem_univ i))
      omega
    rw [← closure_hilbertBasisVec M_n, hempty, Finset.coe_empty, AddSubmonoid.closure_empty]
  · rintro rfl; rw [Finset.eq_empty_of_forall_notMem (s := hilbertBasisVec ⊥) fun x hx ↦
      ((mem_hilbertBasisVec_iff _).mp hx).2.ne_zero (Subtype.ext
        (AddSubmonoid.mem_bot.mp ((mem_hilbertBasisVec_iff _).mp hx).1)), Finset.sup_empty]; rfl

/-- For a nontrivial pointed finitely generated integer submonoid, `hilbertBasisNorm M_n ≥ 1`. -/
lemma hilbertBasisNorm_pos_of_ne_bot {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M_n)] [AddMonoid.FG M_n] (hne : M_n ≠ ⊥) : 1 ≤ hilbertBasisNorm M_n :=
  Nat.pos_of_ne_zero fun h0 ↦ hne ((hilbertBasisNorm_eq_zero_iff M_n).mp h0)

@[simp] lemma localSupportSizeInt_zero (n : ℕ) : localSupportSizeInt (0 : Fin n → ℤ) = 0 :=
  by rw [← localSupportSize_intCast, map_zero, localSupportSize_zero]

@[simp] lemma localSupportSizeInt_eq_zero_iff {n : ℕ} (u : Fin n → ℤ) :
    localSupportSizeInt u = 0 ↔ u = 0 := by
  rw [← localSupportSize_intCast, localSupportSize_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ Int.cast_injective (α := ℝ) (by simpa using congr_fun h i),
    fun h ↦ by rw [h, map_zero]⟩

/-- The integer support size of `u : Fin n → ℤ` is at most `n`. -/
lemma localSupportSizeInt_le {n : ℕ} (u : Fin n → ℤ) : localSupportSizeInt u ≤ n :=
  by rw [← localSupportSize_intCast]; exact localSupportSize_le _

@[simp] lemma localSupportSizeInt_localSymActInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℤ) :
    localSupportSizeInt (localSymActInt n σ u) = localSupportSizeInt u := by
  rw [← localSupportSize_intCast, piIntCast_localSymActInt, localSupportSize_localSymAct,
    localSupportSize_intCast]

end HilbertBasisHelpers

/-! ### Integer coordinate truncation and merging helpers -/

section IntCoordHelpers

/-- Truncation of `u : Fin n → ℤ` to its first `m` coordinates (`m ≤ n`). -/
def truncIntVec {m n : ℕ} (hmn : m ≤ n) (u : Fin n → ℤ) : Fin m → ℤ :=
  fun i ↦ u ⟨i, lt_of_lt_of_le i.isLt hmn⟩

@[simp] lemma truncIntVec_apply {m n : ℕ} (hmn : m ≤ n) (u : Fin n → ℤ) (i : Fin m) :
    truncIntVec hmn u i = u ⟨i, lt_of_lt_of_le i.isLt hmn⟩ := by rfl

@[simp] lemma piIntCast_truncIntVec {m n : ℕ} (hmn : m ≤ n) (u : Fin n → ℤ) :
    Pi.intCastAddMonoidHom (Fin m) (truncIntVec hmn u) =
      truncVec hmn (Pi.intCastAddMonoidHom (Fin n) u) := by ext i; simp

@[simp] lemma truncIntVec_padIntHom {m n : ℕ} (hmn : m ≤ n) (u : Fin m → ℤ) :
    truncIntVec hmn (padIntHom hmn u) = u :=
  by ext i; rw [truncIntVec_apply, padIntHom_apply_lt hmn u i.isLt]

/-- If `u : Fin n → ℤ` vanishes on all coordinates `≥ m`, then zero-padding `truncIntVec hmn u`
recovers `u`. -/
lemma padIntHom_truncIntVec_of_vanish {m n : ℕ} (hmn : m ≤ n) {u : Fin n → ℤ}
    (hu : ∀ i : Fin n, m ≤ (i : ℕ) → u i = 0) : padIntHom hmn (truncIntVec hmn u) = u := by
  ext i; by_cases hi : (i : ℕ) < m
  · rw [padIntHom_apply_lt hmn _ hi, truncIntVec_apply]
  · rw [padIntHom_apply_ge hmn _ (not_lt.mp hi), hu i (not_lt.mp hi)]

/-- Every `u : Fin n → ℤ` with `localSupportSizeInt u ≤ m` (`m ≤ n`) can be permuted into the
image of `padIntHom hmn`. -/
lemma exists_localSymActInt_padIntHom_trunc_of_localSupportSizeInt_le {m n : ℕ} {u : Fin n → ℤ}
    (hu : localSupportSizeInt u ≤ m) (hmn : m ≤ n) :
    ∃ (σ : Equiv.Perm (Fin n)) (w : Fin m → ℤ), localSymActInt n σ u = padIntHom hmn w := by
  obtain ⟨σ, wR, hwR⟩ := exists_localSymAct_padVecLinear_trunc_of_localSupportSize_le
    (by rw [localSupportSize_intCast]; exact hu) hmn
  refine ⟨σ, truncIntVec hmn (localSymActInt n σ u), (padIntHom_truncIntVec_of_vanish hmn ?_).symm⟩
  intro i hi; apply Int.cast_injective (α := ℝ); have heq := congr_fun hwR i
  rw [← piIntCast_localSymActInt, Pi.intCastAddMonoidHom_apply,
    padVecLinear_apply_ge hmn wR hi] at heq; simpa using heq

/-- Merging the last two coordinates of `u : Fin n → ℤ` (`n ≥ 2`) by summing them. -/
def mergeLastTwoInt {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) : Fin (n - 1) → ℤ :=
  fun i ↦ if (i : ℕ) < n - 2 then u ⟨i, by omega⟩ else u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩

@[simp] lemma mergeLastTwoInt_apply_lt {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) {i : Fin (n - 1)}
    (hi : (i : ℕ) < n - 2) : mergeLastTwoInt hn u i = u ⟨i, by omega⟩ :=
  by dsimp only [mergeLastTwoInt]; exact ite_eq_left hi

@[simp] lemma mergeLastTwoInt_apply_last {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) :
    mergeLastTwoInt hn u ⟨n - 2, by omega⟩ = u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩ :=
  by dsimp only [mergeLastTwoInt]; exact ite_eq_right (by omega)

@[simp] lemma piIntCast_mergeLastTwoInt {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) :
    Pi.intCastAddMonoidHom (Fin (n - 1)) (mergeLastTwoInt hn u) =
      mergeLastTwo hn (Pi.intCastAddMonoidHom (Fin n) u) := by
  ext i; rw [Pi.intCastAddMonoidHom_apply]; by_cases hi : (i : ℕ) < n - 2
  · simp [hi]
  · rw [show i = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; have := i.isLt; omega)]; simp

/-- Coordinate evaluation of `padIntHom (Nat.sub_le n 1) (mergeLastTwoInt hn u)`. -/
lemma padIntHom_mergeLastTwoInt_apply {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) (i : Fin n) :
    padIntHom (Nat.sub_le n 1) (mergeLastTwoInt hn u) i =
      if hi : (i : ℕ) < n - 2 then u ⟨i, by omega⟩
      else if (i : ℕ) = n - 2 then u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩ else 0 := by
  by_cases hi1 : (i : ℕ) < n - 2
  · simp [padIntHom_apply_lt (Nat.sub_le n 1) _ (by omega : (i : ℕ) < n - 1), hi1]
  · by_cases hi2 : (i : ℕ) = n - 2
    · rw [padIntHom_apply_lt (Nat.sub_le n 1) _ (by omega : (i : ℕ) < n - 1),
        show (⟨i, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from Fin.ext hi2]; simp [hi2]
    · rw [padIntHom_apply_ge (Nat.sub_le n 1) _ (by have := i.isLt; omega)]; simp [hi1, hi2]

/-- Merging the last two coordinates produces a vector of support size at most `n - 1`. -/
lemma localSupportSizeInt_mergeLastTwoInt_le {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) :
    localSupportSizeInt (mergeLastTwoInt hn u) ≤ n - 1 :=
  localSupportSizeInt_le (mergeLastTwoInt hn u)

private lemma natAbs_add_eq_of_mul_nonneg {a b : ℤ} (hab : 0 ≤ a * b) :
    (a + b).natAbs = a.natAbs + b.natAbs := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb <;>
    [omega; (rw [show a = 0 by nlinarith]; simp); (rw [show b = 0 by nlinarith]; simp); omega]

/-- If the last two coordinates of `u : Fin n → ℤ` (`n ≥ 2`) have nonnegative product, merging
them preserves `localIntNorm`. -/
lemma localIntNorm_mergeLastTwoInt_eq {n : ℕ} (hn : 2 ≤ n) {u : Fin n → ℤ}
    (hprod : 0 ≤ u ⟨n - 2, by omega⟩ * u ⟨n - 1, by omega⟩) :
    localIntNorm (mergeLastTwoInt hn u) = localIntNorm u := by
  let m := n - 2; let e1 : Fin (m + 1) ≃ Fin (n - 1) := finCongr (by omega)
  let e2 : Fin ((m + 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [localIntNorm_def, localIntNorm_def,
    ← Equiv.sum_comp e1 fun i ↦ (mergeLastTwoInt hn u i).natAbs,
    ← Equiv.sum_comp e2 fun i ↦ (u i).natAbs, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  have hpref : ∑ i : Fin m, (mergeLastTwoInt hn u (e1 i.castSucc)).natAbs =
      ∑ i : Fin m, (u (e2 i.castSucc.castSucc)).natAbs := Finset.sum_congr rfl fun i _ ↦ by
    rw [mergeLastTwoInt_apply_lt hn u (by simp [e1, m] : ((e1 i.castSucc : Fin (n - 1)) : ℕ) < _)]
    exact congrArg (fun j ↦ (u j).natAbs) (Fin.ext (by simp [e1, e2]))
  rw [hpref, show e1 (Fin.last m) = ⟨n - 2, by omega⟩ from Fin.ext (by simp [e1, m]),
    show e2 (Fin.last m).castSucc = ⟨n - 2, by omega⟩ from Fin.ext (by simp [e2, m]),
    show e2 (Fin.last (m + 1)) = ⟨n - 1, by omega⟩ from Fin.ext (by simp [e2, m]; omega),
    mergeLastTwoInt_apply_last, natAbs_add_eq_of_mul_nonneg hprod]; omega

end IntCoordHelpers

/-! ### Interval interpolation lemma (`l:between-monoid`) and erratum counterexample -/

section BetweenMonoid

private lemma between_mem_aux {n : ℕ} (hn : 2 ≤ n) {M_n : AddSubmonoid (Fin n → ℤ)}
    (hM : IsLocalSymInvariantInt (M_n : Set (Fin n → ℤ))) (hnorm : M_n.NSMulSaturated)
    {u : Fin n → ℤ} (hu : u ∈ M_n) (hlt : u ⟨n - 2, by omega⟩ < u ⟨n - 1, by omega⟩)
    {a b : ℤ} (ha_lo : u ⟨n - 2, by omega⟩ ≤ a) (ha_hi : a ≤ u ⟨n - 1, by omega⟩)
    (hab : a + b = u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩) :
    Function.update (Function.update u ⟨n - 2, by omega⟩ a) ⟨n - 1, by omega⟩ b ∈ M_n := by
  let i1 : Fin n := ⟨n - 2, by omega⟩; let i2 : Fin n := ⟨n - 1, by omega⟩
  let u_swap := localSymActInt n (Equiv.swap i1 i2) u
  let u' := Function.update (Function.update u i1 a) i2 b
  let d := (u i2 - u i1).toNat; let s := (u i2 - a).toNat; let t := (a - u i1).toNat
  have hd_pos : 0 < d := by dsimp only [d, i1, i2]; omega
  have hd_int : (d : ℤ) = u i2 - u i1 := Int.toNat_of_nonneg (by dsimp [i1, i2]; omega)
  have hs_int : (s : ℤ) = u i2 - a := Int.toNat_of_nonneg (by dsimp [i2]; omega)
  have ht_int : (t : ℤ) = a - u i1 := Int.toNat_of_nonneg (by dsimp [i1]; omega)
  have hcomb : d • u' = s • u + t • u_swap := by
    ext k; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]; dsimp only [u', u_swap]
    rcases eq_or_ne k i2 with rfl | hk2
    · rw [Function.update_self]; simp only [localSymActInt_apply, Equiv.symm_swap,
        Equiv.swap_apply_right, hd_int, hs_int, ht_int]
      have hab' : a + b = u i1 + u i2 := hab; nlinarith
    rcases eq_or_ne k i1 with rfl | hk1
    · rw [Function.update_of_ne hk2, Function.update_self]; simp only [localSymActInt_apply,
        Equiv.symm_swap, Equiv.swap_apply_left, hd_int, hs_int, ht_int]; ring
    rw [Function.update_of_ne hk2, Function.update_of_ne hk1, localSymActInt_apply,
      Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2, hd_int, hs_int, ht_int]; ring
  exact (hnorm (hcomb ▸ M_n.add_mem (M_n.nsmul_mem hu s)
    (M_n.nsmul_mem (hM.localSymActInt_mem (Equiv.swap i1 i2) hu) t))).resolve_left hd_pos.ne'

/-- **Lemma 4.6 (`l:between-monoid`)**: if `M_n ⊆ Fin n → ℤ` (`n ≥ 2`) is a `Sym(n)`-invariant
normal monoid, `u ∈ M_n`, and `a, b ∈ ℤ` lie between `u_{n-2}` and `u_{n-1}` with
`a + b = u_{n-2} + u_{n-1}`, then replacing `(u_{n-2}, u_{n-1})` by `(a, b)` remains in `M_n`. -/
theorem between_mem_of_localSymInvariantInt_normal {n : ℕ} (hn : 2 ≤ n)
    {M_n : AddSubmonoid (Fin n → ℤ)} (hM : IsLocalSymInvariantInt (M_n : Set (Fin n → ℤ)))
    (hnorm : M_n.NSMulSaturated) {u : Fin n → ℤ} (hu : u ∈ M_n) {a b : ℤ}
    (ha_lo : min (u ⟨n - 2, by omega⟩) (u ⟨n - 1, by omega⟩) ≤ a)
    (ha_hi : a ≤ max (u ⟨n - 2, by omega⟩) (u ⟨n - 1, by omega⟩))
    (hb_lo : min (u ⟨n - 2, by omega⟩) (u ⟨n - 1, by omega⟩) ≤ b)
    (hb_hi : b ≤ max (u ⟨n - 2, by omega⟩) (u ⟨n - 1, by omega⟩))
    (hab : a + b = u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩) :
    Function.update (Function.update u ⟨n - 2, by omega⟩ a) ⟨n - 1, by omega⟩ b ∈ M_n := by
  let i1 : Fin n := ⟨n - 2, by omega⟩; let i2 : Fin n := ⟨n - 1, by omega⟩
  change Function.update (Function.update u i1 a) i2 b ∈ M_n
  change min (u i1) (u i2) ≤ a at ha_lo; change a ≤ max (u i1) (u i2) at ha_hi
  change min (u i1) (u i2) ≤ b at hb_lo; change b ≤ max (u i1) (u i2) at hb_hi
  rcases lt_trichotomy (u i1) (u i2) with hlt | heq | hgt
  · rw [min_eq_left hlt.le] at ha_lo; rw [max_eq_right hlt.le] at ha_hi
    exact between_mem_aux hn hM hnorm hu hlt ha_lo ha_hi hab
  · simp only [heq, min_self, max_self] at ha_lo ha_hi hb_lo hb_hi
    rwa [show a = u i1 by omega, show b = u i2 by omega, Function.update_eq_self,
      Function.update_eq_self]
  · let u_swap := localSymActInt n (Equiv.swap i1 i2) u
    have hus1 : u_swap i1 = u i2 := by dsimp only [u_swap]; simp
    have hus2 : u_swap i2 = u i1 := by dsimp only [u_swap]; simp
    rw [show Function.update (Function.update u i1 a) i2 b =
        Function.update (Function.update u_swap i1 a) i2 b from by
      ext k; rcases eq_or_ne k i2 with rfl | hk2; · simp
      rcases eq_or_ne k i1 with rfl | hk1; · simp [hk2]
      rw [Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk2,
        Function.update_of_ne hk1]; dsimp only [u_swap]
      rw [localSymActInt_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]]
    rw [min_eq_right hgt.le] at ha_lo; rw [max_eq_left hgt.le] at ha_hi
    refine between_mem_aux hn hM hnorm (hM.localSymActInt_mem (Equiv.swap i1 i2) hu)
      (by change u_swap i1 < u_swap i2; linarith) (by change u_swap i1 ≤ a; linarith)
      (by change a ≤ u_swap i2; linarith) (by change a + b = u_swap i1 + u_swap i2; linarith)

/-- The nonnegative integer orthant `ℤ_{≥ 0}^2` embedded in `Fin 2 → ℝ`. -/
def nonnegMonoid2Real : AddSubmonoid (Fin 2 → ℝ) where
  carrier := {x | ∀ i : Fin 2, ∃ k : ℕ, x i = (k : ℝ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' hx hy i := by
    obtain ⟨k, hk⟩ := hx i; obtain ⟨m, hm⟩ := hy i
    exact ⟨k + m, by rw [Pi.add_apply, hk, hm, Nat.cast_add]⟩

@[simp] lemma mem_nonnegMonoid2Real_iff {x : Fin 2 → ℝ} :
    x ∈ nonnegMonoid2Real ↔ ∀ i : Fin 2, ∃ k : ℕ, x i = (k : ℝ) := by exact Iff.rfl

/-- Counterexample for the literal statement of `l:between-monoid` over `ℝ^n`:
`M_2 = ℤ_{≥ 0}^2 ⊆ ℝ^2` is `Sym(2)`-invariant, finitely generated, positive, and normal in its
Grothendieck group `ℤ^2`, contains `u = (0, 1)`, and `v_1 = v_2 = 1/2` lie in `[0, 1]` with
`v_1 + v_2 = 0 + 1`, yet `(1/2, 1/2) ∉ M_2`. -/
theorem between_mem_real_counterexample :
    IsLocalSymInvariant (nonnegMonoid2Real : Set (Fin 2 → ℝ)) ∧
      (nonnegMonoid2Real.comap
        (AddSubgroup.closure (nonnegMonoid2Real : Set (Fin 2 → ℝ))).subtype).NSMulSaturated ∧
      nonnegMonoid2Real.FG ∧ Subsingleton (AddUnits nonnegMonoid2Real) ∧
      (![0, 1] : Fin 2 → ℝ) ∈ nonnegMonoid2Real ∧
      min ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) 1) ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ max ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) 1) ∧
      (1 / 2 : ℝ) + (1 / 2 : ℝ) = (![0, 1] : Fin 2 → ℝ) 0 + (![0, 1] : Fin 2 → ℝ) 1 ∧
      Function.update (Function.update (![0, 1] : Fin 2 → ℝ) 0 (1 / 2)) 1 (1 / 2) ∉
        nonnegMonoid2Real := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [isLocalSymInvariant_def]; intro σ x hx i; rw [localSymAct_apply]; exact hx (σ.symm i)
  · intro m x hmx; rcases eq_or_ne m 0 with rfl | hm; · exact Or.inl rfl
    right; have hgp : ∀ y ∈ AddSubgroup.closure (nonnegMonoid2Real : Set (Fin 2 → ℝ)),
        ∀ i : Fin 2, ∃ z : ℤ, y i = (z : ℝ) := fun y hy ↦ by
      induction hy using AddSubgroup.closure_induction with
      | mem _ ha => exact fun i ↦ let ⟨k, hk⟩ := ha i; ⟨k, by simpa using hk⟩
      | zero => exact fun _ ↦ ⟨0, by simp⟩
      | add _ _ _ _ iha ihb => exact fun i ↦
        let ⟨z1, hz1⟩ := iha i; let ⟨z2, hz2⟩ := ihb i; ⟨z1 + z2, by simp [hz1, hz2]⟩
      | neg _ _ iha => exact fun i ↦ let ⟨z, hz⟩ := iha i; ⟨-z, by simp [hz]⟩
    intro i; obtain ⟨z, hz⟩ := hgp x.1 x.2 i; obtain ⟨k, hk⟩ := hmx i
    have hmul : ((m : ℤ) * z : ℤ) = k := Int.cast_injective (α := ℝ) <| by
      simpa [Pi.smul_apply, nsmul_eq_mul, hz] using (hk : (m • (x : Fin 2 → ℝ)) i = k)
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact ⟨z.toNat, by change (x : Fin 2 → ℝ) i = _; rw [hz]; exact_mod_cast
      (Int.toNat_of_nonneg (by nlinarith : 0 ≤ z)).symm⟩
  · let e0 : Fin 2 → ℝ := Pi.single 0 1; let e1 : Fin 2 → ℝ := Pi.single 1 1
    refine (AddSubmonoid.fg_iff nonnegMonoid2Real).mpr ⟨{e0, e1}, le_antisymm
      (AddSubmonoid.closure_le.mpr ?_) fun x hx ↦ ?_, Set.toFinite _⟩
    · rintro y (rfl | rfl) i <;> fin_cases i <;>
        [exact ⟨1, by simp [e0]⟩; exact ⟨0, by simp [e0]⟩;
          exact ⟨0, by simp [e1]⟩; exact ⟨1, by simp [e1]⟩]
    · obtain ⟨k0, hk0⟩ := hx 0; obtain ⟨k1, hk1⟩ := hx 1
      rw [show x = k0 • e0 + k1 • e1 by ext i; fin_cases i <;> simp [e0, e1, hk0, hk1]]
      exact add_mem (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) k0)
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) k1)
  · rw [AddCommMonoid.subsingleton_addUnits_iff]; intro x y hxy; ext i
    obtain ⟨kx, hkx⟩ := x.2 i; obtain ⟨ky, hky⟩ := y.2 i
    have hnat : kx + ky = 0 := by exact_mod_cast
      (by rw [← hkx, ← hky]; exact congr_fun (congrArg Subtype.val hxy) i : (kx : ℝ) + ky = 0)
    simp [hkx, show kx = 0 by omega]
  · intro i; fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
  · intro hmem; obtain ⟨k, hk⟩ := hmem 1; rw [Function.update_self] at hk
    have : 1 = 2 * k := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    omega

end BetweenMonoid

/-! ### Chain Hilbert bases and norms -/

section ChainHilbertBasis

variable (M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ))
  (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n))) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG)

/-- The Hilbert basis of `M n` for `1 ≤ n` along a chain of positive affine monoids
(empty for `n = 0`). -/
noncomputable def chainHilbertBasisVec (n : ℕ) : Finset (Fin n → ℤ) :=
  if hn : 1 ≤ n then
    @hilbertBasisVec n (M n) (hpos n hn) ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn))
  else ∅

/-- Evaluation of `chainHilbertBasisVec` at `1 ≤ n`. -/
lemma chainHilbertBasisVec_of_pos {n : ℕ} (hn : 1 ≤ n) :
    chainHilbertBasisVec M hpos hfg n = @hilbertBasisVec n (M n) (hpos n hn)
      ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn)) :=
  by dsimp only [chainHilbertBasisVec]; exact dite_eq_left hn

/-- Membership characterization for `chainHilbertBasisVec` at `1 ≤ n`. -/
lemma mem_chainHilbertBasisVec_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ} :
    x ∈ chainHilbertBasisVec M hpos hfg n ↔ ∃ hx : x ∈ M n, AddIrreducible (⟨x, hx⟩ : M n) :=
  (chainHilbertBasisVec_of_pos M hpos hfg hn).symm ▸ @mem_hilbertBasisVec_iff n (M n) (hpos n hn)
    ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn)) x

/-- Every element of `chainHilbertBasisVec M hpos hfg n` belongs to `M n` for `1 ≤ n`. -/
lemma chainHilbertBasisVec_subset {n : ℕ} (hn : 1 ≤ n) :
    (chainHilbertBasisVec M hpos hfg n : Set (Fin n → ℤ)) ⊆ M n :=
  (chainHilbertBasisVec_of_pos M hpos hfg hn).symm ▸ @hilbertBasisVec_subset n (M n) (hpos n hn)
    ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn))

/-- `chainHilbertBasisVec M hpos hfg n` generates `M n` for `1 ≤ n`. -/
lemma closure_chainHilbertBasisVec {n : ℕ} (hn : 1 ≤ n) :
    AddSubmonoid.closure (chainHilbertBasisVec M hpos hfg n : Set (Fin n → ℤ)) = M n :=
  (chainHilbertBasisVec_of_pos M hpos hfg hn).symm ▸ @closure_hilbertBasisVec n (M n) (hpos n hn)
    ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn))

/-- `chainHilbertBasisVec M hpos hfg n` is contained in any generating set `S ⊆ M n` (`1 ≤ n`). -/
lemma chainHilbertBasisVec_subset_of_closure_eq {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n → ℤ)}
    (hS_sub : S ⊆ M n) (hS_gen : AddSubmonoid.closure S = M n) :
    (chainHilbertBasisVec M hpos hfg n : Set (Fin n → ℤ)) ⊆ S :=
  (chainHilbertBasisVec_of_pos M hpos hfg hn).symm ▸ @hilbertBasisVec_subset_of_closure_eq n (M n)
    (hpos n hn) ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn)) S hS_sub hS_gen

/-- For `Sym(n)`-invariant `M n` (`1 ≤ n`), `chainHilbertBasisVec` is `Sym(n)`-invariant. -/
lemma localSymActInt_mem_chainHilbertBasisVec {n : ℕ} (hn : 1 ≤ n)
    (hM : IsLocalSymInvariantInt (M n : Set (Fin n → ℤ))) (σ : Equiv.Perm (Fin n))
    {x : Fin n → ℤ} (hx : x ∈ chainHilbertBasisVec M hpos hfg n) :
    localSymActInt n σ x ∈ chainHilbertBasisVec M hpos hfg n := by
  rw [chainHilbertBasisVec_of_pos M hpos hfg hn] at hx ⊢
  exact @localSymActInt_mem_hilbertBasisVec n (M n) (hpos n hn)
    ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn)) hM σ x hx

/-- Maximum `ℓ¹`-norm of the Hilbert basis of `M n` for `1 ≤ n` (`0` for `n = 0`). -/
noncomputable def chainHilbertBasisNorm (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then
    @hilbertBasisNorm n (M n) (hpos n hn) ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn))
  else 0

/-- Evaluation of `chainHilbertBasisNorm` at `1 ≤ n`. -/
lemma chainHilbertBasisNorm_of_pos {n : ℕ} (hn : 1 ≤ n) :
    chainHilbertBasisNorm M hpos hfg n = @hilbertBasisNorm n (M n) (hpos n hn)
      ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn)) :=
  by dsimp only [chainHilbertBasisNorm]; exact dite_eq_left hn

/-- `chainHilbertBasisNorm` equals the `sup` of `localIntNorm` on `chainHilbertBasisVec`. -/
lemma chainHilbertBasisNorm_eq_sup (n : ℕ) :
    chainHilbertBasisNorm M hpos hfg n = (chainHilbertBasisVec M hpos hfg n).sup localIntNorm := by
  by_cases hn : 1 ≤ n
  · rw [chainHilbertBasisNorm_of_pos M hpos hfg hn, chainHilbertBasisVec_of_pos M hpos hfg hn]
    exact @hilbertBasisNorm_def n (M n) (hpos n hn)
      ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn))
  · dsimp only [chainHilbertBasisNorm, chainHilbertBasisVec]; simp [hn]

/-- Any `x ∈ chainHilbertBasisVec M hpos hfg n` has `localIntNorm x` ≤ `chainHilbertBasisNorm`. -/
lemma localIntNorm_le_chainHilbertBasisNorm {n : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ chainHilbertBasisVec M hpos hfg n) :
    localIntNorm x ≤ chainHilbertBasisNorm M hpos hfg n :=
  by rw [chainHilbertBasisNorm_eq_sup]; exact Finset.le_sup hx

/-- For `1 ≤ n`, if `M n ≠ ⊥` then `1 ≤ chainHilbertBasisNorm M hpos hfg n`. -/
lemma chainHilbertBasisNorm_pos_of_ne_bot {n : ℕ} (hn : 1 ≤ n) (hne : M n ≠ ⊥) :
    1 ≤ chainHilbertBasisNorm M hpos hfg n :=
  (chainHilbertBasisNorm_of_pos M hpos hfg hn).symm ▸ @hilbertBasisNorm_pos_of_ne_bot n (M n)
    (hpos n hn) ((AddMonoid.fg_iff_addSubmonoid_fg (M n)).mpr (hfg n hn)) hne

end ChainHilbertBasis

/-! ### Local-global finite generation for positive normal monoids (`c:finte-generation-monoid`) -/

section LocalGlobalMonoidTheorems

private noncomputable def coneOfMonoidChain (M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ))
    (n : ℕ) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (M n : Set (Fin n → ℤ)))

private lemma isSymConeChain_coneOfMonoidChain {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) : IsSymConeChain (coneOfMonoidChain M) := by
  rw [isSymConeChain_def]; refine ⟨fun n hn ↦ ?_, fun m n hmn hm _ hx ↦ ?_⟩
  · rw [isLocalSymInvariant_def]; intro σ x hx; induction hx using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨g, hg, rfl⟩; rw [← piIntCast_localSymActInt]; exact
      PointedCone.subset_hull ⟨_, (hM.localSymInvariantInt hn).localSymActInt_mem σ hg, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      change localSymAct n σ ((c : ℝ) • a) ∈ _; rw [map_smul]; exact PointedCone.smul_mem _ c.2 ha
  · rcases hx with ⟨u, hu, rfl⟩; induction hu using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨g, hg, rfl⟩; exact piIntCast_padIntHom hmn g ▸
      PointedCone.subset_hull ⟨_, hM.pad_mem hmn hm hg, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => change padVecLinear hmn (_ + _) ∈ _; rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      change padVecLinear hmn ((c : ℝ) • a) ∈ _; rw [map_smul]; exact PointedCone.smul_mem _ c.2 ha

private lemma chainConeLimit_coneOfMonoidChain {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) :
    chainConeLimit (coneOfMonoidChain M) =
      PointedCone.hull ℝ (intFinsuppHom '' (chainMonoidLimit M : Set (ℕ →₀ ℤ))) := by
  have hC := isSymConeChain_coneOfMonoidChain hM
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun x hx ↦ ?_)
  · rw [mem_chainConeLimit_iff hC] at hx; rcases hx with ⟨n, hn, u, hu, rfl⟩
    induction hu using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨g, hg, rfl⟩; rw [← intFinsuppHom_embedFinInt]; exact
      PointedCone.subset_hull ⟨_, (mem_chainMonoidLimit_iff hM).mpr ⟨_, hn, g, hg, rfl⟩, rfl⟩
    | zero => simp
    | add _ _ _ _ iha ihb => rw [map_add]; exact add_mem iha ihb
    | smul c a _ iha =>
      change embedFinLinear n ((c : ℝ) • a) ∈ _; rw [map_smul]; exact PointedCone.smul_mem _ c.2 iha
  · rcases hx with ⟨y, hy, rfl⟩
    rcases (mem_chainMonoidLimit_iff hM).mp hy with ⟨n, hn, g, hg, rfl⟩
    rw [intFinsuppHom_embedFinInt, SetLike.mem_coe, mem_chainConeLimit_iff hC]
    exact ⟨n, hn, Pi.intCastAddMonoidHom (Fin n) g, PointedCone.subset_hull ⟨g, hg, rfl⟩, rfl⟩

private lemma mem_coneOfMonoidChain_intCast_iff {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℤ) :
    Pi.intCastAddMonoidHom (Fin n) u ∈ coneOfMonoidChain M n ↔ u ∈ M n := by
  have hlat := nsmulSaturation_eq_latticePoints_local (M n)
  rw [AddSubmonoid.nsmulSaturation_eq_self (hnorm n hn)] at hlat
  conv_rhs => rw [hlat]
  rw [PointedCone.mem_latticePoints]; rfl

private lemma mem_chainConeLimit_coneOfMonoidChain_intFinsupp_iff
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)} (hM : IsSymMonoidChain M)
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) (x : ℕ →₀ ℤ) :
    intFinsuppHom x ∈ chainConeLimit (coneOfMonoidChain M) ↔ x ∈ chainMonoidLimit M := by
  have hsat_self : (chainMonoidLimit M).NSMulSaturated := fun k y hky ↦ by
    rcases eq_or_ne k 0 with rfl | hk; · exact Or.inl rfl
    right; rcases (mem_chainMonoidLimit_iff hM).mp hky with ⟨n, hn, w, hw, hwn⟩
    let N := max n (y.support.sup Nat.succ); let yN : Fin N → ℤ := fun i ↦ y i
    have hnN : n ≤ N := le_max_left _ _; have hN1 : 1 ≤ N := hn.trans hnN
    have hyN : embedFinInt N yN = y := by
      ext j; by_cases hj : j < N; · rw [embedFinInt_apply_lt _ hj]
      rw [embedFinInt_apply_ge _ (not_lt.mp hj)]; by_contra hnz
      have hle : j + 1 ≤ N := (Finset.le_sup (f := Nat.succ)
        (Finsupp.mem_support_iff.mpr fun h ↦ hnz h.symm)).trans (le_max_right _ _); omega
    have hkyN : k • yN ∈ M N := (embedFinInt_injective N (show embedFinInt N (k • yN) =
      embedFinInt N (padIntHom hnN w) by rw [map_nsmul, hyN, embedFinInt_padIntHom, hwn])) ▸
        hM.pad_mem hnN hn hw
    exact (mem_chainMonoidLimit_iff hM).mpr ⟨N, hN1, yN, (hnorm N hN1 hkyN).resolve_left hk, hyN⟩
  have hlat := nsmulSaturation_eq_latticePoints_global (chainMonoidLimit M)
  rw [AddSubmonoid.nsmulSaturation_eq_self hsat_self, ← chainConeLimit_coneOfMonoidChain hM] at hlat
  conv_rhs => rw [hlat]
  rw [PointedCone.mem_latticePoints]

private lemma isSymEquivFG_coneOfMonoidChain_of_monoid {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) (hlim : IsSymMonoidEquivFG (chainMonoidLimit M)) :
    IsSymEquivFG (chainConeLimit (coneOfMonoidChain M)) := by
  classical
  rw [isSymMonoidEquivFG_def] at hlim; rcases hlim with ⟨G, hG⟩
  rw [isSymEquivFG_def, chainConeLimit_coneOfMonoidChain hM]
  refine ⟨G.image intFinsuppHom, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩; exact AddSubmonoid.closure_induction (motive := fun z _ ↦
        intFinsuppHom z ∈ PointedCone.hull ℝ (symOrbit (G.image intFinsuppHom : Set (ℕ →₀ ℝ))))
      (fun _ hy ↦ by
        rcases mem_symOrbitInt_iff.mp hy with ⟨σ, g, hg, rfl⟩
        rw [intFinsuppHom_symActInt]; exact PointedCone.subset_hull (mem_symOrbit_iff.mpr
          ⟨σ, _, Finset.mem_coe.mpr (Finset.mem_image_of_mem intFinsuppHom hg), rfl⟩))
      (by simp) (fun _ _ _ _ iha ihb ↦ by rw [map_add]; exact add_mem iha ihb) (hG ▸ hx)
  · intro _ hy; rcases mem_symOrbit_iff.mp hy with ⟨σ, _, hg, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨z, hz, rfl⟩
    rw [← intFinsuppHom_symActInt]; exact PointedCone.subset_hull ⟨symActInt σ z,
      hG ▸ AddSubmonoid.subset_closure (mem_symOrbitInt_iff.mpr ⟨σ, z, hz, rfl⟩), rfl⟩

private lemma hilbertBasis_split_ineq {u1 u2 vn wn : ℤ} (hprod : 0 ≤ u1 * u2)
    (hsum : u1 + u2 = vn + wn) (hu_le : u1.natAbs ≤ u2.natAbs) (hvw_le : wn.natAbs ≤ vn.natAbs) :
    min 0 vn ≤ u1 ∧ u1 ≤ max 0 vn ∧ min 0 vn ≤ vn - u1 ∧ vn - u1 ≤ max 0 vn := by
  have hnorm_sum : u1.natAbs + u2.natAbs ≤ vn.natAbs + wn.natAbs :=
    natAbs_add_eq_of_mul_nonneg hprod ▸ hsum ▸ Int.natAbs_add_le vn wn
  have h1_le : u1.natAbs ≤ vn.natAbs := by omega
  rcases lt_trichotomy u1 0 with hu1 | rfl | hu1
  · have : u2 ≤ 0 := (by nlinarith); have hvn : vn ≤ 0 := by by_contra hgt; push Not at hgt; omega
    rw [min_eq_right hvn, max_eq_left hvn]; omega
  · simp
  · have : 0 ≤ u2 := (by nlinarith); have hvn : 0 ≤ vn := by by_contra hlt; push Not at hlt; omega
    rw [min_eq_left hvn, max_eq_right hvn]; omega

private lemma isAddUnit_iff_val_eq_zero {n : ℕ} {M_n : AddSubmonoid (Fin n → ℤ)}
    (hpos : Subsingleton (AddUnits M_n)) (x : M_n) : IsAddUnit x ↔ x.1 = 0 :=
  (@AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton M_n _ hpos x).trans Subtype.ext_iff

private lemma merge_irreducible_step {n : ℕ} (hn : 1 ≤ n)
    {M : ∀ k : ℕ, AddSubmonoid (Fin k → ℤ)} (hM : IsSymMonoidChain M)
    (hpos : ∀ k : ℕ, 1 ≤ k → Subsingleton (AddUnits (M k)))
    (hnorm : ∀ k : ℕ, 1 ≤ k → (M k).NSMulSaturated) (hfg : ∀ k : ℕ, 1 ≤ k → (M k).FG)
    {u : Fin (n + 1) → ℤ} (hu_hb : u ∈ chainHilbertBasisVec M hpos hfg (n + 1))
    (hprod : 0 ≤ u ⟨n - 1, by omega⟩ * u (Fin.last n))
    (hu_le : (u ⟨n - 1, by omega⟩).natAbs ≤ (u (Fin.last n)).natAbs)
    (hmerge : mergeLastTwoInt (by omega : 2 ≤ n + 1) u ∈ M n) :
    mergeLastTwoInt (by omega : 2 ≤ n + 1) u ∈ chainHilbertBasisVec M hpos hfg n := by
  have hn1 : 1 ≤ n + 1 := by omega
  let i1 : Fin (n + 1) := ⟨n - 1, by omega⟩; let i2 : Fin (n + 1) := Fin.last n
  have hi_ne : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]; omega
  let u' := mergeLastTwoInt (by omega : 2 ≤ n + 1) u
  have hu_irr := ((mem_chainHilbertBasisVec_iff M hpos hfg hn1).mp hu_hb).2
  have hu'_ne : u' ≠ 0 := fun h0 ↦ by
    have hnorm0 : localIntNorm u' = 0 := by rw [h0, localIntNorm_def]; simp
    rw [localIntNorm_mergeLastTwoInt_eq (by omega : 2 ≤ n + 1)
      (by simpa [i1, i2, Fin.last] using hprod)] at hnorm0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h ↦ hu_irr.ne_zero (Subtype.ext h)
    have hpos_j : 0 < localIntNorm u := by
      rw [localIntNorm_def]; exact (Int.natAbs_pos.mpr hj).trans_le
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (u k).natAbs) (Finset.mem_univ j))
    omega
  refine (mem_chainHilbertBasisVec_iff M hpos hfg hn).mpr
    ⟨hmerge, ⟨fun h0 ↦ hu'_ne ((isAddUnit_iff_val_eq_zero (hpos n hn) ⟨u', hmerge⟩).mp h0), ?_⟩⟩
  intro a b hab
  suffices haux : ∀ (v' w' : M n), u' = v'.1 + w'.1 → (w'.1 ⟨n - 1, by omega⟩).natAbs ≤
      (v'.1 ⟨n - 1, by omega⟩).natAbs → IsAddUnit v' ∨ IsAddUnit w' by
    rcases le_total (b.1 ⟨n - 1, by omega⟩).natAbs (a.1 ⟨n - 1, by omega⟩).natAbs with hba | habs
    · exact haux a b (congrArg Subtype.val hab) hba
    · exact (haux b a ((congrArg Subtype.val hab).trans (add_comm a.1 b.1)) habs).symm
  intro v' w' huv' hvw_le; let j_last : Fin n := ⟨n - 1, by omega⟩
  have hlast_eq : u i1 + u i2 = v'.1 j_last + w'.1 j_last := by
    have hu'j : u' j_last = u i1 + u i2 := mergeLastTwoInt_apply_last (by omega) u
    simpa [u', hu'j] using congr_fun huv' j_last
  obtain ⟨hlo1, hhi1, hlo2, hhi2⟩ := hilbertBasis_split_ineq hprod hlast_eq hu_le hvw_le
  let v_pad := padIntHom (Nat.le_succ n) v'.1; let w_pad := padIntHom (Nat.le_succ n) w'.1
  have hv_pad : v_pad ∈ M (n + 1) := hM.pad_mem (Nat.le_succ n) hn v'.2
  have hv1 : v_pad ⟨(n + 1) - 2, by omega⟩ = v'.1 j_last :=
    padIntHom_apply_lt _ v'.1 (by dsimp; omega)
  have hv2 : v_pad ⟨(n + 1) - 1, by omega⟩ = 0 := padIntHom_apply_ge _ v'.1 (by dsimp; omega)
  let v := Function.update (Function.update v_pad i1 (u i1)) i2 (v'.1 j_last - u i1)
  have hv_mem : v ∈ M (n + 1) := by
    have h := between_mem_of_localSymInvariantInt_normal (by omega : 2 ≤ n + 1)
      (hM.localSymInvariantInt hn1) (hnorm (n + 1) hn1) hv_pad
      (a := u i1) (b := v'.1 j_last - u i1) (by rw [hv1, hv2, min_comm]; exact hlo1)
      (by rw [hv1, hv2, max_comm]; exact hhi1) (by rw [hv1, hv2, min_comm]; exact hlo2)
      (by rw [hv1, hv2, max_comm]; exact hhi2) (by rw [hv1, hv2, add_zero]; ring)
    rwa [show (⟨(n + 1) - 2, by omega⟩ : Fin (n + 1)) = i1 from Fin.ext rfl,
      show (⟨(n + 1) - 1, by omega⟩ : Fin (n + 1)) = i2 from Fin.ext (by simp [i2])] at h
  let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap i1 i2; let w := localSymActInt (n + 1) π w_pad
  have hw_mem : w ∈ M (n + 1) :=
    (hM.localSymInvariantInt hn1).localSymActInt_mem π (hM.pad_mem (Nat.le_succ n) hn w'.2)
  have huvw : u = v + w := by
    ext k; rw [Pi.add_apply]; dsimp only [v, w, v_pad, w_pad]
    rcases eq_or_ne k i2 with rfl | hk2
    · rw [Function.update_self, localSymActInt_apply, show π.symm i2 = i1 by simp [π],
        padIntHom_apply_lt _ w'.1 (by dsimp [i1]; omega)]; linarith
    rcases eq_or_ne k i1 with rfl | hk1
    · rw [Function.update_of_ne hk2, Function.update_self, localSymActInt_apply,
        show π.symm i1 = i2 by simp [π], padIntHom_apply_ge _ w'.1 (by dsimp [i2]; simp), add_zero]
    have hkn : (k : ℕ) < n - 1 := by
      have := k.isLt; have h1 : (k : ℕ) ≠ n - 1 := fun h ↦ hk1 (Fin.ext h)
      have h2 : (k : ℕ) ≠ n := fun h ↦ hk2 (Fin.ext h); omega
    rw [Function.update_of_ne hk2, Function.update_of_ne hk1, padIntHom_apply_lt _ v'.1 (by omega),
      localSymActInt_apply, show π.symm k = k from by
        simp [π, Equiv.swap_apply_of_ne_of_ne, hk1, hk2], padIntHom_apply_lt _ w'.1 (by omega)]
    have hk' := congr_fun huv' ⟨k, by omega⟩
    rw [Pi.add_apply, show u' ⟨k, by omega⟩ = u k from
      mergeLastTwoInt_apply_lt _ u (by dsimp; omega)] at hk'; exact hk'
  rcases hu_irr.isAddUnit_or_isAddUnit (Subtype.ext huvw : (⟨u, ((mem_chainHilbertBasisVec_iff M
      hpos hfg hn1).mp hu_hb).1⟩ : M (n + 1)) = ⟨v, hv_mem⟩ + ⟨w, hw_mem⟩) with hv_u | hw_u
  · have hv0 : v = 0 := (isAddUnit_iff_val_eq_zero (hpos _ hn1) ⟨v, hv_mem⟩).mp hv_u
    have hu1_0 : u i1 = 0 := by simpa [v, Function.update_of_ne hi_ne] using congr_fun hv0 i1
    have hvj_0 : v'.1 j_last = 0 := by simpa [v, hu1_0] using congr_fun hv0 i2
    refine Or.inl ((isAddUnit_iff_val_eq_zero (hpos n hn) v').mpr (funext fun j ↦ ?_))
    by_cases hj : (j : ℕ) < n - 1
    · have h0 := congr_fun hv0 (Fin.castLE (Nat.le_succ n) j); dsimp only [v, v_pad] at h0
      have hj' : (Fin.castLE (Nat.le_succ n) j : Fin (n + 1)).1 < n := j.isLt
      rwa [Function.update_of_ne (by simp [i2, Fin.ext_iff]; omega),
        Function.update_of_ne (by simp [i1, Fin.ext_iff]; omega),
        padIntHom_apply_lt (Nat.le_succ n) v'.1 hj'] at h0
    · rw [show j = j_last from Fin.ext (by have := j.isLt; simp [j_last]; omega), hvj_0]; rfl
  · have hw0 : w = 0 := (isAddUnit_iff_val_eq_zero (hpos _ hn1) ⟨w, hw_mem⟩).mp hw_u
    have hw_pad0 : w_pad = 0 := funext fun k ↦ by
      have h0 := congr_fun hw0 (π k); dsimp only [w] at h0
      rwa [localSymActInt_apply, Equiv.symm_apply_apply] at h0
    exact Or.inr ((isAddUnit_iff_val_eq_zero (hpos n hn) w').mpr
      (padIntHom_injective _ (hw_pad0.trans (map_zero _).symm)))

/-- **Boundedness of Hilbert basis norms (`(4) ⇒ (3)`)**: if coordinate merging holds from
dimension `p ≥ 1`, then `chainHilbertBasisNorm M hpos hfg m ≤ chainHilbertBasisNorm M hpos hfg n`
for all `p ≤ n ≤ m`. -/
theorem hilbertBasisNorm_antitone_of_merge_bound {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n)))
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG)
    {p : ℕ} (hp : 1 ≤ p)
    (hmerge : ∀ (n : ℕ) (hn : p ≤ n), ∀ u ∈ M (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
      0 ≤ localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
        localSymActInt (n + 1) σ u (Fin.last n) ∧
      mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn)) (localSymActInt (n + 1) σ u) ∈ M n)
    {n m : ℕ} (hpn : p ≤ n) (hnm : n ≤ m) :
    chainHilbertBasisNorm M hpos hfg m ≤ chainHilbertBasisNorm M hpos hfg n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hnk ih =>
    refine le_trans ?_ ih
    have hpk : p ≤ k := hpn.trans hnk; have hk1 : 1 ≤ k := hp.trans hpk
    have hk1' : 1 ≤ k + 1 := by omega
    rw [chainHilbertBasisNorm_eq_sup]; refine Finset.sup_le fun u₀ hu₀ ↦ ?_
    obtain ⟨σ, hprod, hmg⟩ := hmerge k hpk u₀ (chainHilbertBasisVec_subset M hpos hfg hk1' hu₀)
    let u₁ := localSymActInt (k + 1) σ u₀
    have hu₁_hb := localSymActInt_mem_chainHilbertBasisVec M hpos hfg hk1'
      (hM.localSymInvariantInt hk1') σ hu₀
    have hfin (u : Fin (k + 1) → ℤ) (hu_hb : u ∈ chainHilbertBasisVec M hpos hfg (k + 1))
        (hu_norm : localIntNorm u = localIntNorm u₀)
        (hu_prod : 0 ≤ u ⟨k - 1, by omega⟩ * u (Fin.last k))
        (hu_le : (u ⟨k - 1, by omega⟩).natAbs ≤ (u (Fin.last k)).natAbs)
        (hu_mg : mergeLastTwoInt (by omega : 2 ≤ k + 1) u ∈ M k) :
        localIntNorm u₀ ≤ chainHilbertBasisNorm M hpos hfg k := by
      have hu'_hb := merge_irreducible_step hk1 hM hpos hnorm hfg hu_hb hu_prod hu_le hu_mg
      rw [← hu_norm, ← localIntNorm_mergeLastTwoInt_eq (by omega : 2 ≤ k + 1)
        (by simpa [Fin.last] using hu_prod)]
      exact localIntNorm_le_chainHilbertBasisNorm M hpos hfg hu'_hb
    rcases le_total (u₁ ⟨k - 1, by omega⟩).natAbs (u₁ (Fin.last k)).natAbs with hle | hge
    · exact hfin u₁ hu₁_hb (localIntNorm_localSymActInt σ u₀) hprod hle hmg
    · let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap ⟨k - 1, by omega⟩ (Fin.last k)
      have hτ1 : τ.symm ⟨k - 1, by omega⟩ = Fin.last k := by simp [τ]
      have hτ2 : τ.symm (Fin.last k) = ⟨k - 1, by omega⟩ := by simp [τ]
      refine hfin (localSymActInt (k + 1) τ u₁) (localSymActInt_mem_chainHilbertBasisVec M hpos hfg
          hk1' (hM.localSymInvariantInt hk1') τ hu₁_hb)
        (by simp [u₁, localIntNorm_localSymActInt])
        (by rw [localSymActInt_apply, localSymActInt_apply, hτ1, hτ2, mul_comm]; exact hprod)
        (by rw [localSymActInt_apply, localSymActInt_apply, hτ1, hτ2]; exact hge) ?_
      convert hmg using 1; ext i; by_cases hi : (i : ℕ) < (k + 1) - 2
      · rw [mergeLastTwoInt_apply_lt _ _ hi, mergeLastTwoInt_apply_lt _ _ hi, localSymActInt_apply]
        congr 1; dsimp only [τ]; rw [Equiv.symm_swap]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
      · rw [show i = ⟨(k + 1) - 2, by omega⟩ from Fin.ext (by dsimp; have := i.isLt; omega),
          mergeLastTwoInt_apply_last, mergeLastTwoInt_apply_last, localSymActInt_apply,
          localSymActInt_apply, show (⟨(k + 1) - 2, by omega⟩ : Fin _) = ⟨k - 1, by omega⟩ from
            Fin.ext rfl, show (⟨(k + 1) - 1, by omega⟩ : Fin _) = Fin.last k from Fin.ext (by simp),
          hτ1, hτ2, add_comm]

private lemma exists_perm_pad_mem_of_supp {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) {q n : ℕ} (hqn : q ≤ n) (hn1 : 1 ≤ n)
    (hcomap : M q = (chainMonoidLimit M).comap (embedFinInt q)) {u : Fin n → ℤ}
    (hu_mem : u ∈ M n) (hu_supp : localSupportSizeInt u ≤ q) :
    ∃ (σ : Equiv.Perm (Fin n)) (w : Fin q → ℤ),
      localSymActInt n σ u = padIntHom hqn w ∧ w ∈ M q := by
  obtain ⟨σ, w, hσw⟩ := exists_localSymActInt_padIntHom_trunc_of_localSupportSizeInt_le hu_supp hqn
  refine ⟨σ, w, hσw, hcomap.symm ▸ AddSubmonoid.mem_comap.mpr ((mem_chainMonoidLimit_iff hM).mpr
    ⟨n, hn1, _, hσw ▸ (hM.localSymInvariantInt hn1).localSymActInt_mem σ hu_mem,
      embedFinInt_padIntHom hqn w⟩)⟩

/-- **Hilbert basis orbit containment at `q = max p ‖H_p‖`**: under condition (4) at `p ≥ 1`,
every element of `H_n` (`n ≥ q`) lies in the `Sym(n)`-orbit of `H_q`. -/
theorem chainHilbertBasisVec_subset_localSymOrbitInt_of_merge_bound
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)} (hM : IsSymMonoidChain M)
    (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n)))
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG)
    {p : ℕ} (hp : 1 ≤ p)
    (h4 : ∀ (n : ℕ) (hn : p ≤ n), (M n = (chainMonoidLimit M).comap (embedFinInt n) ∧
      ∀ u ∈ M (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
        0 ≤ localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
          localSymActInt (n + 1) σ u (Fin.last n) ∧
        mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn)) (localSymActInt (n + 1) σ u) ∈ M n))
    {n : ℕ} (hqn : max p (chainHilbertBasisNorm M hpos hfg p) ≤ n) :
    (chainHilbertBasisVec M hpos hfg n : Set (Fin n → ℤ)) ⊆
      localSymOrbitInt (padIntHom hqn ''
        (chainHilbertBasisVec M hpos hfg (max p (chainHilbertBasisNorm M hpos hfg p)) :
          Set (Fin (max p (chainHilbertBasisNorm M hpos hfg p)) → ℤ))) := by
  let q := max p (chainHilbertBasisNorm M hpos hfg p)
  have hpq : p ≤ q := le_max_left _ _; have hq1 : 1 ≤ q := hp.trans hpq
  have hpn : p ≤ n := hpq.trans hqn; have hn1 : 1 ≤ n := hp.trans hpn
  intro u hu
  have hu_supp : localSupportSizeInt u ≤ q :=
    (localSupportSizeInt_le_localIntNorm u).trans <| (localIntNorm_le_chainHilbertBasisNorm M hpos
      hfg hu).trans <| (hilbertBasisNorm_antitone_of_merge_bound hM hpos hnorm hfg hp
        (fun k hk ↦ (h4 k hk).2) le_rfl hpn).trans (le_max_right _ _)
  obtain ⟨σ, w, hσw, hw_Mq⟩ := exists_perm_pad_mem_of_supp hM hqn hn1 (h4 q hpq).1
    (chainHilbertBasisVec_subset M hpos hfg hn1 hu) hu_supp
  have hσu_hb := localSymActInt_mem_chainHilbertBasisVec M hpos hfg hn1
    (hM.localSymInvariantInt hn1) σ hu
  have hσu_irr := ((mem_chainHilbertBasisVec_iff M hpos hfg hn1).mp hσu_hb).2
  have hunit_pad (a : M q) (ha : IsAddUnit (⟨padIntHom hqn a.1, hM.pad_mem hqn hq1 a.2⟩ : M n)) :
      IsAddUnit a := (isAddUnit_iff_val_eq_zero (hpos q hq1) a).mpr (padIntHom_injective hqn
    (((isAddUnit_iff_val_eq_zero (hpos n hn1) _).mp ha).trans (map_zero _).symm))
  have hw_irr : AddIrreducible (⟨w, hw_Mq⟩ : M q) := by
    refine ⟨fun h0 ↦ hσu_irr.ne_zero (Subtype.ext (show localSymActInt n σ u = 0 by
      rw [hσw, show w = 0 from (isAddUnit_iff_val_eq_zero (hpos q hq1) ⟨w, hw_Mq⟩).mp h0,
        map_zero])), fun a b hab ↦ ?_⟩
    have hsum_n : (⟨localSymActInt n σ u, ((mem_chainHilbertBasisVec_iff M hpos hfg hn1).mp
        hσu_hb).1⟩ : M n) = ⟨padIntHom hqn a.1, hM.pad_mem hqn hq1 a.2⟩ +
          ⟨padIntHom hqn b.1, hM.pad_mem hqn hq1 b.2⟩ := Subtype.ext <| by
      change localSymActInt n σ u = padIntHom hqn a.1 + padIntHom hqn b.1
      rw [hσw, ← map_add, ← AddSubmonoid.coe_add, ← congrArg Subtype.val hab]
    exact (hσu_irr.isAddUnit_or_isAddUnit hsum_n).imp (hunit_pad a) (hunit_pad b)
  exact mem_localSymOrbitInt_iff.mpr ⟨σ⁻¹, padIntHom hqn w,
    ⟨w, (mem_chainHilbertBasisVec_iff M hpos hfg hq1).mpr ⟨hw_Mq, hw_irr⟩, rfl⟩,
    by rw [← hσw, ← localSymActInt_mul, inv_mul_cancel, localSymActInt_one]⟩

/-- **Explicit `max p ‖H_p‖` bound (`(4) ⇒ (2)`)**: if condition (4) holds from `p ≥ 1`, then
`H_q` at `q = max p (chainHilbertBasisNorm M hpos hfg p)` is a `Sym(n)`-equivariant Hilbert basis
for `M n` for all `n ≥ q`. -/
theorem equiv_hilbertBasis_of_merge_bound {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n)))
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG)
    {p : ℕ} (hp : 1 ≤ p)
    (h4 : ∀ (n : ℕ) (hn : p ≤ n), (M n = (chainMonoidLimit M).comap (embedFinInt n) ∧
      ∀ u ∈ M (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
        0 ≤ localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
          localSymActInt (n + 1) σ u (Fin.last n) ∧
        mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn)) (localSymActInt (n + 1) σ u) ∈ M n))
    {n : ℕ} (hqn : max p (chainHilbertBasisNorm M hpos hfg p) ≤ n) :
    M n = AddSubmonoid.closure (localSymOrbitInt (padIntHom hqn ''
      (chainHilbertBasisVec M hpos hfg (max p (chainHilbertBasisNorm M hpos hfg p)) :
        Set (Fin (max p (chainHilbertBasisNorm M hpos hfg p)) → ℤ)))) := by
  have hq1 : 1 ≤ max p (chainHilbertBasisNorm M hpos hfg p) := hp.trans (le_max_left _ _)
  have hn1 : 1 ≤ n := hq1.trans hqn
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr fun y hy ↦ ?_)
  · rw [← closure_chainHilbertBasisVec M hpos hfg hn1]; exact AddSubmonoid.closure_mono
      (chainHilbertBasisVec_subset_localSymOrbitInt_of_merge_bound hM hpos hnorm hfg hp h4 hqn)
  · rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    exact (hM.localSymInvariantInt hn1).localSymActInt_mem σ
      (hM.pad_mem hqn hq1 (chainHilbertBasisVec_subset M hpos hfg hq1 hg))

private lemma closure_localSymOrbitInt_pad_eq_hilbertBasis
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n))) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG)
    {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    AddSubmonoid.closure (localSymOrbitInt (padIntHom hrn '' (M r : Set (Fin r → ℤ)))) =
      AddSubmonoid.closure (localSymOrbitInt (padIntHom hrn ''
        (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ)))) := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ hy ↦ ?_)
    (AddSubmonoid.closure_mono fun _ hy ↦ ?_)
  · rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, _, ⟨x, hx, rfl⟩, rfl⟩
    refine AddSubmonoid.closure_induction (motive := fun z _ ↦ localSymActInt n σ (padIntHom hrn z)
        ∈ AddSubmonoid.closure (localSymOrbitInt (padIntHom hrn ''
          (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ)))))
      (fun g hg ↦ AddSubmonoid.subset_closure (mem_localSymOrbitInt_iff.mpr
        ⟨σ, padIntHom hrn g, ⟨g, hg, rfl⟩, rfl⟩))
      (by simp) (fun _ _ _ _ iha ihb ↦ by rw [map_add, map_add]; exact add_mem iha ihb)
      (closure_chainHilbertBasisVec M hpos hfg hr ▸ hx)
  · rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_localSymOrbitInt_iff.mpr
      ⟨σ, _, ⟨g, chainHilbertBasisVec_subset M hpos hfg hr hg, rfl⟩, rfl⟩

/-- Equivariant generation by `H_r` from dimension `r ≥ 1` implies `StabilizesAtMonoidChain M r`
(and hence `monoidStabilityIndex M ≤ r`). -/
theorem stabilizesAt_of_equiv_hilbertBasis {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM : IsSymMonoidChain M) (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n)))
    (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG) {r : ℕ} (hr : 1 ≤ r)
    (hgen : ∀ n : ℕ, (hrn : r ≤ n) → M n = AddSubmonoid.closure (localSymOrbitInt
      (padIntHom hrn '' (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ))))) :
    StabilizesAtMonoidChain M r := by
  rw [stabilizesAtMonoidChain_iff_eq_closure_base hM]
  exact ⟨hr, fun n hrn ↦ (hgen n hrn).trans
    (closure_localSymOrbitInt_pad_eq_hilbertBasis hpos hfg hr hrn).symm⟩

/-- Equivariant generation by `H_r` from dimension `r ≥ 1` implies global `Sym`-equivariant
generation of `chainMonoidLimit M` by `embedFinInt r '' H_r`. -/
theorem chainMonoidLimit_eq_closure_symOrbitInt_of_equiv_hilbertBasis
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)} (hM : IsSymMonoidChain M)
    (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n))) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG)
    {r : ℕ} (hr : 1 ≤ r)
    (hgen : ∀ n : ℕ, (hrn : r ≤ n) → M n = AddSubmonoid.closure (localSymOrbitInt
      (padIntHom hrn '' (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ))))) :
    chainMonoidLimit M = AddSubmonoid.closure (symOrbitInt (embedFinInt r ''
      (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ)))) := by
  refine le_antisymm (fun x hx ↦ ?_) (AddSubmonoid.closure_le.mpr fun x hx ↦ ?_)
  · rcases (mem_chainMonoidLimit_iff hM).mp hx with ⟨n, hn, u, hu, rfl⟩
    let m := max n r; have hnm : n ≤ m := le_max_left _ _; have hrm : r ≤ m := le_max_right _ _
    rw [← embedFinInt_padIntHom hnm u]
    refine AddSubmonoid.closure_induction (motive := fun z _ ↦ embedFinInt m z ∈
        AddSubmonoid.closure (symOrbitInt (embedFinInt r ''
          (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ)))))
      (fun y hy ↦ by
        rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
        rw [← symActInt_embedPerm_embedFinInt, embedFinInt_padIntHom]
        exact AddSubmonoid.subset_closure
          (mem_symOrbitInt_iff.mpr ⟨embedPerm m σ, _, ⟨g, hg, rfl⟩, rfl⟩))
      (by simp) (fun _ _ _ _ iha ihb ↦ by rw [map_add]; exact add_mem iha ihb)
      (hgen m hrm ▸ hM.pad_mem hnm hn hu)
  · rcases mem_symOrbitInt_iff.mp hx with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    exact (isSymInvariantInt_chainMonoidLimit hM).symActInt_mem σ ((mem_chainMonoidLimit_iff
      hM).mpr ⟨r, hr, g, chainHilbertBasisVec_subset M hpos hfg hr hg, rfl⟩)

/-- **Corollary 4.5 (`c:finte-generation-monoid`)**: six-way local-global equivalence for
`Sym`-invariant chains of positive normal affine monoids. -/
theorem local_global_fg_positive_normal_monoid_tfae
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)} (hM : IsSymMonoidChain M)
    (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n)))
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG) :
    [IsStabilizingMonoidChain M,
     ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, (hrn : r ≤ n) →
       M n = AddSubmonoid.closure (localSymOrbitInt (padIntHom hrn ''
         (chainHilbertBasisVec M hpos hfg r : Set (Fin r → ℤ)))),
     ∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, p ≤ n →
       (M n = (chainMonoidLimit M).comap (embedFinInt n) ∧
         ∀ m : ℕ, n ≤ m →
           chainHilbertBasisNorm M hpos hfg m ≤ chainHilbertBasisNorm M hpos hfg n),
     ∃ (p : ℕ) (hp : 1 ≤ p), ∀ (n : ℕ) (hn : p ≤ n),
       (M n = (chainMonoidLimit M).comap (embedFinInt n) ∧
         ∀ u ∈ M (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
           0 ≤ localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
             localSymActInt (n + 1) σ u (Fin.last n) ∧
           mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn))
             (localSymActInt (n + 1) σ u) ∈ M n),
     ∃ q : ℕ, 1 ≤ q ∧ ∀ n : ℕ, q ≤ n →
       (M n = (chainMonoidLimit M).comap (embedFinInt n) ∧
         ∃ G_n : Finset (Fin n → ℤ), (∀ u ∈ G_n, localSupportSizeInt u ≤ q) ∧
           M n = AddSubmonoid.closure (G_n : Set (Fin n → ℤ))),
     IsSymMonoidEquivFG (chainMonoidLimit M)].TFAE := by
  tfae_have 6 → 4 := by
    intro h6; let C := coneOfMonoidChain M; have hC := isSymConeChain_coneOfMonoidChain hM
    obtain ⟨p, hp, hC3⟩ := (stabilizing_cone_chain_tfae hC).out 1 3 |>.mp
      ((isSymEquivFG_chainConeLimit_iff hC).mp (isSymEquivFG_coneOfMonoidChain_of_monoid hM h6)).1
    refine ⟨p, hp, fun n hn ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
    · ext w; rw [AddSubmonoid.mem_comap, ← mem_coneOfMonoidChain_intCast_iff hnorm (hp.trans hn),
        ← mem_chainConeLimit_coneOfMonoidChain_intFinsupp_iff hM hnorm,
        (hC3 n hn).1, PointedCone.mem_comap, intFinsuppHom_embedFinInt]
    · obtain ⟨σ, hprod, hmg⟩ := (hC3 n hn).2 _
        ((mem_coneOfMonoidChain_intCast_iff hnorm (by omega) u).mpr hu)
      refine ⟨σ, by exact_mod_cast (by simpa [piIntCast_localSymActInt] using hprod : 0 ≤
          ((localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
            localSymActInt (n + 1) σ u (Fin.last n) : ℤ) : ℝ)), ?_⟩
      rw [← mem_coneOfMonoidChain_intCast_iff hnorm (hp.trans hn)]
      change Pi.intCastAddMonoidHom (Fin ((n + 1) - 1)) (mergeLastTwoInt
        (Nat.succ_le_succ (hp.trans hn)) (localSymActInt (n + 1) σ u)) ∈ C ((n + 1) - 1)
      rw [piIntCast_mergeLastTwoInt, piIntCast_localSymActInt]; exact hmg
  tfae_have 4 → 3 := fun ⟨p, hp, h4⟩ ↦ ⟨p, hp, fun n hn ↦ ⟨(h4 n hn).1, fun m hnm ↦
    hilbertBasisNorm_antitone_of_merge_bound hM hpos hnorm hfg hp (fun k hk ↦ (h4 k hk).2) hn hnm⟩⟩
  tfae_have 3 → 5 := fun ⟨p, hp, h3⟩ ↦ ⟨max p (chainHilbertBasisNorm M hpos hfg p),
    hp.trans (le_max_left _ _), fun n hqn ↦
    have hpn : p ≤ n := (le_max_left _ _).trans hqn;
    ⟨(h3 n hpn).1, chainHilbertBasisVec M hpos hfg n, fun u hu ↦
      (localSupportSizeInt_le_localIntNorm u).trans <| (localIntNorm_le_chainHilbertBasisNorm
        M hpos hfg hu).trans <| ((h3 p le_rfl).2 n hpn).trans (le_max_right _ _),
      (closure_chainHilbertBasisVec M hpos hfg (hp.trans hpn)).symm⟩⟩
  tfae_have 5 → 1 := by
    rintro ⟨q, hq, h5⟩; rw [isStabilizingMonoidChain_def]
    refine ⟨q, (stabilizesAtMonoidChain_iff_eq_closure_base hM).mpr ⟨hq, fun n hqn ↦ le_antisymm
      ?_ (AddSubmonoid.closure_le.mpr fun y hy ↦ ?_)⟩⟩
    · obtain ⟨_, G_n, hG_supp, hG_gen⟩ := h5 n hqn; rw [hG_gen, AddSubmonoid.closure_le]
      intro u hu
      obtain ⟨σ, w, hσw, hw_Mq⟩ := exists_perm_pad_mem_of_supp hM hqn (hq.trans hqn) (h5 q le_rfl).1
        (hG_gen ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hu)) (hG_supp u hu)
      exact AddSubmonoid.subset_closure (mem_localSymOrbitInt_iff.mpr ⟨σ⁻¹, padIntHom hqn w,
        ⟨w, hw_Mq, rfl⟩, by rw [← hσw, ← localSymActInt_mul, inv_mul_cancel, localSymActInt_one]⟩)
    · rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, _, ⟨u, hu, rfl⟩, rfl⟩
      exact (hM.localSymInvariantInt (hq.trans hqn)).localSymActInt_mem σ (hM.pad_mem hqn hq hu)
  tfae_have 1 → 2 := fun hStab ↦ ⟨monoidStabilityIndex M, one_le_monoidStabilityIndex hStab,
    fun n hrn ↦ ((stabilizesAtMonoidChain_iff_eq_closure_base hM).mp
      (stabilizesAt_monoidStabilityIndex hStab)).2 hrn |>.trans
      (closure_localSymOrbitInt_pad_eq_hilbertBasis hpos hfg
        (one_le_monoidStabilityIndex hStab) hrn)⟩
  tfae_have 2 → 6 := fun ⟨r, hr, h2⟩ ↦ (isSymMonoidEquivFG_def (chainMonoidLimit M)).mpr
    ⟨(chainHilbertBasisVec M hpos hfg r).image (embedFinInt r), by rw [Finset.coe_image]; exact
      chainMonoidLimit_eq_closure_symOrbitInt_of_equiv_hilbertBasis hM hpos hfg hr h2⟩
  tfae_finish

/-- `chainMonoidLimit M` is `Sym`-equivariantly finitely generated if and only if `M` stabilizes
(for a `Sym`-invariant chain of positive normal affine monoids). -/
theorem isSymMonoidEquivFG_chainMonoidLimit_iff
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)} (hM : IsSymMonoidChain M)
    (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M n)))
    (hnorm : ∀ n : ℕ, 1 ≤ n → (M n).NSMulSaturated) (hfg : ∀ n : ℕ, 1 ≤ n → (M n).FG) :
    IsSymMonoidEquivFG (chainMonoidLimit M) ↔ IsStabilizingMonoidChain M :=
  (local_global_fg_positive_normal_monoid_tfae hM hpos hnorm hfg).out 6 1

end LocalGlobalMonoidTheorems

end Papers.arxiv_2505_11786
