module

public import PaperLib.Combinatorics.Derangements.Excedance
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import PaperLib.Combinatorics.Derangements.CyclicDescent
import PaperLib.Combinatorics.Derangements.MajorIndex

/-!
# Conjugating Powers of `finRotate` by Adjacent Transpositions

This module formalizes Section 3.3 (`\ref{wt}`) of Yisca Kares, *The Range of The Des Statistic
for Conjugacy Classes in $S_n$*, `arXiv:2505.22828` (`main.tex`,
lines 529–543):

1. Explicit counterexamples refuting the literal `1 ≤ t ≤ n` statement for `n = 2` (`t = 1`),
   `n = 3` (`t = 1, 2`), and at the boundary `t = n` (`Fin 4`).
2. The repaired proposition showing that for every `4 ≤ n` and `t : Fin (n - 1)`, conjugating
   `(finRotate n) ^ ((t : ℕ) + 1)` by `transposition t` raises `descentCount` from `1` to `2`.

## Main declarations

* `Papers.arxiv_2505_22828.exists_finRotate_pow_conj_descentCount_ne_add_one_fin2_fin3`,
  `Papers.arxiv_2505_22828.finRotate_pow_self_descentCount_fin4`: explicit counterexamples on
  `Fin 2`, `Fin 3`, and at `t = n` on `Fin 4` refuting the literal `1 ≤ t ≤ n` conjugation-step
  claim for powers of `finRotate n`.
* `Papers.arxiv_2505_22828.descentCount_conj_transposition_finRotate_pow_eq_two`,
  `Papers.arxiv_2505_22828.descentCount_conj_transposition_finRotate_pow`: repaired step theorem
  for `4 ≤ n` and `t : Fin (n - 1)`, proving that conjugating `(finRotate n) ^ ((t : ℕ) + 1)` by
  `transposition t` raises `descentCount` from `1` to `2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.22828`), Section 3.3:

- :
  `Papers.arxiv_2505_22828.exists_finRotate_pow_conj_descentCount_ne_add_one_fin2_fin3`,
  `Papers.arxiv_2505_22828.finRotate_pow_self_descentCount_fin4`,
  `Papers.arxiv_2505_22828.descentCount_conj_transposition_finRotate_pow_eq_two`, and
  `Papers.arxiv_2505_22828.descentCount_conj_transposition_finRotate_pow`.

## Formalization Notes

- **Index and degree bounds in  (lines 529–543)**: the literal statement asserts
  $\mathrm{des}(s_t^{-1}\sigma s_t) = \mathrm{des}(\sigma) + 1$ for
  $\sigma = [t+1,\dots,n,1,\dots,t-1,t]$ and $1 \le t \le n$.
  - For $n = 2$ ($t = 1$) and $n = 3$ ($t = 1, 2$), conjugating $w^t$ by $s_t$ preserves
    $\mathrm{des} = 1$ rather than increasing it to $2$
    (`Papers.arxiv_2505_22828.exists_finRotate_pow_conj_descentCount_ne_add_one_fin2_fin3`).
  - At $t = n$, $s_n$ is not a Coxeter generator of $S_n$ and $w^n = e$ has $\mathrm{des}(e) = 0$
    rather than $1$ (`Papers.arxiv_2505_22828.finRotate_pow_self_descentCount_fin4`).
  - The statement holds for $n \ge 4$ and $1 \le t \le n - 1$
    (`Papers.arxiv_2505_22828.descentCount_conj_transposition_finRotate_pow`), which suffices for
    the main theorem because a conjugation step increasing $\mathrm{des}$ by $2$ from
    $\sigma_0 = w^t$ forces $3 = \mathrm{des}(\sigma_2) \le n - 1$ and hence $n \ge 4$.
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm TauCeti.BraidGroup

section FinRotateConjugation

open Fin.NatCast

@[local simp]
private lemma transposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (transposition i)⁻¹ = transposition i :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self i)

private lemma finRotate_pow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ k) x = x + (k : Fin (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma val_natCast_fin_of_lt {m k : ℕ} (hk : k < m + 1) :
    ((k : Fin (m + 1)) : ℕ) = k := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]

/-- Counterexamples for `n = 2` (`t = 0`) and `n = 3` (`t = 0, 1`) refuting the literal
`1 ≤ t ≤ n` statement that conjugating `(finRotate n) ^ ((t : ℕ) + 1)` by `transposition t`
increases `descentCount` by `1`: in all three cases the conjugate still has `descentCount = 1`. -/
theorem exists_finRotate_pow_conj_descentCount_ne_add_one_fin2_fin3 :
    (let σ₂ : Perm (Fin 2) := finRotate 2
     let t₂ : Fin (2 - 1) := 0
     ((transposition t₂)⁻¹ * σ₂ * transposition t₂).descentCount = σ₂.descentCount ∧
       ((transposition t₂)⁻¹ * σ₂ * transposition t₂).descentCount ≠ σ₂.descentCount + 1) ∧
    (let σ₃₁ : Perm (Fin 3) := finRotate 3
     let t₃₁ : Fin (3 - 1) := 0
     ((transposition t₃₁)⁻¹ * σ₃₁ * transposition t₃₁).descentCount = σ₃₁.descentCount ∧
       ((transposition t₃₁)⁻¹ * σ₃₁ * transposition t₃₁).descentCount ≠ σ₃₁.descentCount + 1) ∧
    (let σ₃₂ : Perm (Fin 3) := (finRotate 3) ^ 2
     let t₃₂ : Fin (3 - 1) := 1
     ((transposition t₃₂)⁻¹ * σ₃₂ * transposition t₃₂).descentCount = σ₃₂.descentCount ∧
       ((transposition t₃₂)⁻¹ * σ₃₂ * transposition t₃₂).descentCount ≠ σ₃₂.descentCount + 1) := by
  simp only [transposition_eq_swap_castSucc_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
    decide
  · rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
    decide
  · rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
    decide

/-- Boundary witness at `t = n` on `Fin 4`: `(finRotate 4) ^ 4 = 1`, which has `descentCount = 0`
(not `1`), and conjugating it by any adjacent transposition leaves `descentCount = 0 ≠ 1`. -/
theorem finRotate_pow_self_descentCount_fin4 :
    (finRotate 4) ^ 4 = 1 ∧
      ((finRotate 4) ^ 4).descentCount = 0 ∧
      ((finRotate 4) ^ 4).descentCount ≠ 1 ∧
      ∀ t : Fin 3,
        ((transposition t)⁻¹ * ((finRotate 4) ^ 4) * transposition t).descentCount = 0 := by
  have h4 : (finRotate 4) ^ 4 = 1 := by
    ext x
    rw [finRotate_pow_apply]
    fin_cases x <;> decide
  have hdes : ((finRotate 4) ^ 4).descentCount = 0 := by
    rw [h4, descentCount_perm_one]
  refine ⟨h4, hdes, by omega, fun t ↦ ?_⟩
  rw [h4, mul_one, inv_mul_cancel, descentCount_perm_one]

private lemma val_conj_transposition_finRotate_pow_of_two_mul_le {m : ℕ}
    {t : Fin m} (ht : 2 * ((t : ℕ) + 1) ≤ m) (x : Fin (m + 1)) :
    (((transposition (n := m + 1) t)⁻¹ * ((finRotate (m + 1)) ^ ((t : ℕ) + 1)) *
        transposition (n := m + 1) t) x : ℕ) =
      let k := (t : ℕ) + 1
      if (x : ℕ) = k - 1 then 2 * k
      else if (x : ℕ) = k then (if k = 1 then 0 else 2 * k - 1)
      else if (x : ℕ) = 0 then k - 1
      else if (x : ℕ) = m then k
      else if (x : ℕ) + k < m + 1 then (x : ℕ) + k
      else (x : ℕ) + k - (m + 1) := by
  let k : ℕ := (t : ℕ) + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hk_lt : k < m + 1 := by dsimp [k]; omega
  let f : ℕ → ℕ := fun y ↦ if y = k - 1 then k else if y = k then k - 1 else y
  have hf_tr (y : Fin (m + 1)) : (transposition (n := m + 1) t y : ℕ) = f (y : ℕ) := by
    rw [val_transposition_apply]
    rfl
  rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, hf_tr]
  have hrot : (((finRotate (m + 1)) ^ k) (transposition (n := m + 1) t x) : ℕ) =
      (f (x : ℕ) + k) % (m + 1) := by
    rw [finRotate_pow_apply, Fin.val_add, val_natCast_fin_of_lt hk_lt, hf_tr]
  change f (((finRotate (m + 1)) ^ ((t : ℕ) + 1)) (transposition (n := m + 1) t x) : ℕ) = _
  rw [show (t : ℕ) + 1 = k from rfl, hrot]
  by_cases hxk1 : (x : ℕ) = k - 1
  · have hfx : f (x : ℕ) = k := by dsimp [f]; rw [ite_eq_left hxk1]
    have hlt1 : k + k < m + 1 := by omega
    have hmod : (f (x : ℕ) + k) % (m + 1) = 2 * k := by
      rw [hfx, Nat.mod_eq_of_lt hlt1]; omega
    rw [hmod]
    have hf2 : f (2 * k) = 2 * k := by dsimp [f]; split_ifs <;> omega
    rw [hf2, ite_eq_left hxk1]
  · by_cases hxk : (x : ℕ) = k
    · have hfx : f (x : ℕ) = k - 1 := by
        dsimp [f]; rw [ite_eq_right hxk1, ite_eq_left hxk]
      have hlt1 : k - 1 + k < m + 1 := by omega
      have hmod : (f (x : ℕ) + k) % (m + 1) = 2 * k - 1 := by
        rw [hfx, Nat.mod_eq_of_lt hlt1]; omega
      rw [hmod]
      have hf2 : f (2 * k - 1) = if k = 1 then 0 else 2 * k - 1 := by
        dsimp [f]; split_ifs <;> omega
      rw [hf2, ite_eq_right hxk1, ite_eq_left hxk]
    · have hfx : f (x : ℕ) = (x : ℕ) := by
        dsimp [f]; rw [ite_eq_right hxk1, ite_eq_right hxk]
      by_cases hx0 : (x : ℕ) = 0
      · have hk2 : 2 ≤ k := by omega
        have hlt1 : (0 + k) < m + 1 := by omega
        have hmod : (f (x : ℕ) + k) % (m + 1) = k := by
          rw [hfx, hx0, Nat.mod_eq_of_lt hlt1]; omega
        rw [hmod]
        have hf2 : f k = k - 1 := by dsimp [f]; split_ifs <;> omega
        rw [hf2, ite_eq_right hxk1, ite_eq_right hxk, ite_eq_left hx0]
      · by_cases hxm : (x : ℕ) = m
        · have hlt1 : k - 1 < m + 1 := by omega
          have hmod : (f (x : ℕ) + k) % (m + 1) = k - 1 := by
            rw [hfx, hxm, show m + k = (m + 1) + (k - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt hlt1]
          rw [hmod]
          have hf2 : f (k - 1) = k := by dsimp [f]; rw [ite_eq_left rfl]
          rw [hf2, ite_eq_right hxk1, ite_eq_right hxk, ite_eq_right hx0, ite_eq_left hxm]
        · have hx_lt : (x : ℕ) < m := by omega
          rw [ite_eq_right hxk1, ite_eq_right hxk, ite_eq_right hx0, ite_eq_right hxm]
          by_cases hsum : (x : ℕ) + k < m + 1
          · have hmod : (f (x : ℕ) + k) % (m + 1) = (x : ℕ) + k := by
              rw [hfx, Nat.mod_eq_of_lt hsum]
            rw [hmod]
            have hf2 : f ((x : ℕ) + k) = (x : ℕ) + k := by
              dsimp [f]; split_ifs <;> omega
            rw [hf2, ite_eq_left hsum]
          · have hlt1 : (x : ℕ) + k - (m + 1) < m + 1 := by omega
            have hmod : (f (x : ℕ) + k) % (m + 1) = (x : ℕ) + k - (m + 1) := by
              rw [hfx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1]
            rw [hmod]
            have hf2 : f ((x : ℕ) + k - (m + 1)) = (x : ℕ) + k - (m + 1) := by
              dsimp [f]; split_ifs <;> omega
            rw [hf2, ite_eq_right hsum]

private lemma val_conj_transposition_finRotate_pow_of_two_mul_eq {m : ℕ} (hm : 3 ≤ m)
    {t : Fin m} (ht : 2 * ((t : ℕ) + 1) = m + 1) (x : Fin (m + 1)) :
    (((transposition (n := m + 1) t)⁻¹ * ((finRotate (m + 1)) ^ ((t : ℕ) + 1)) *
        transposition (n := m + 1) t) x : ℕ) =
      let k := (t : ℕ) + 1
      if (x : ℕ) = 0 then k - 1
      else if (x : ℕ) < k - 1 then (x : ℕ) + k
      else if (x : ℕ) = k - 1 then 0
      else if (x : ℕ) = k then m
      else if (x : ℕ) < m then (x : ℕ) - k
      else k := by
  let k : ℕ := (t : ℕ) + 1
  have hk2 : 2 ≤ k := by omega
  have hk_lt : k < m + 1 := by dsimp [k]; omega
  let f : ℕ → ℕ := fun y ↦ if y = k - 1 then k else if y = k then k - 1 else y
  have hf_tr (y : Fin (m + 1)) : (transposition (n := m + 1) t y : ℕ) = f (y : ℕ) := by
    rw [val_transposition_apply]
    rfl
  rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, hf_tr]
  have hrot : (((finRotate (m + 1)) ^ k) (transposition (n := m + 1) t x) : ℕ) =
      (f (x : ℕ) + k) % (m + 1) := by
    rw [finRotate_pow_apply, Fin.val_add, val_natCast_fin_of_lt hk_lt, hf_tr]
  change f (((finRotate (m + 1)) ^ ((t : ℕ) + 1)) (transposition (n := m + 1) t x) : ℕ) = _
  rw [show (t : ℕ) + 1 = k from rfl, hrot]
  by_cases hx0 : (x : ℕ) = 0
  · have hfx : f (x : ℕ) = 0 := by dsimp [f]; split_ifs <;> omega
    have hlt1 : 0 + k < m + 1 := by omega
    have hmod : (f (x : ℕ) + k) % (m + 1) = k := by
      rw [hfx, Nat.mod_eq_of_lt hlt1]; omega
    rw [hmod]
    have hf2 : f k = k - 1 := by dsimp [f]; split_ifs <;> omega
    rw [hf2, ite_eq_left hx0]
  · by_cases hxk1_lt : (x : ℕ) < k - 1
    · have hfx : f (x : ℕ) = (x : ℕ) := by dsimp [f]; split_ifs <;> omega
      have hlt1 : (x : ℕ) + k < m + 1 := by omega
      have hmod : (f (x : ℕ) + k) % (m + 1) = (x : ℕ) + k := by
        rw [hfx, Nat.mod_eq_of_lt hlt1]
      rw [hmod]
      have hf2 : f ((x : ℕ) + k) = (x : ℕ) + k := by dsimp [f]; split_ifs <;> omega
      rw [hf2, ite_eq_right hx0, ite_eq_left hxk1_lt]
    · by_cases hxk1 : (x : ℕ) = k - 1
      · have hfx : f (x : ℕ) = k := by dsimp [f]; rw [ite_eq_left hxk1]
        have hmod : (f (x : ℕ) + k) % (m + 1) = 0 := by
          rw [hfx, show k + k = m + 1 by omega, Nat.mod_self]
        rw [hmod]
        have hf2 : f 0 = 0 := by dsimp [f]; split_ifs <;> omega
        rw [hf2, ite_eq_right hx0, ite_eq_right hxk1_lt, ite_eq_left hxk1]
      · by_cases hxk : (x : ℕ) = k
        · have hfx : f (x : ℕ) = k - 1 := by
            dsimp [f]; rw [ite_eq_right hxk1, ite_eq_left hxk]
          have hlt1 : k - 1 + k < m + 1 := by omega
          have hmod : (f (x : ℕ) + k) % (m + 1) = m := by
            rw [hfx, Nat.mod_eq_of_lt hlt1]; omega
          rw [hmod]
          have hf2 : f m = m := by dsimp [f]; split_ifs <;> omega
          rw [hf2, ite_eq_right hx0, ite_eq_right hxk1_lt, ite_eq_right hxk1, ite_eq_left hxk]
        · by_cases hxm : (x : ℕ) < m
          · have hfx : f (x : ℕ) = (x : ℕ) := by dsimp [f]; split_ifs; omega
            have hlt1 : (x : ℕ) - k < m + 1 := by omega
            have hmod : (f (x : ℕ) + k) % (m + 1) = (x : ℕ) - k := by
              rw [hfx, show (x : ℕ) + k = (m + 1) + ((x : ℕ) - k) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt hlt1]
            rw [hmod]
            have hf2 : f ((x : ℕ) - k) = (x : ℕ) - k := by dsimp [f]; split_ifs <;> omega
            rw [hf2, ite_eq_right hx0, ite_eq_right hxk1_lt, ite_eq_right hxk1,
              ite_eq_right hxk, ite_eq_left hxm]
          · have hxeq : (x : ℕ) = m := by omega
            have hfx : f (x : ℕ) = m := by dsimp [f]; split_ifs; omega
            have hlt1 : k - 1 < m + 1 := by omega
            have hmod : (f (x : ℕ) + k) % (m + 1) = k - 1 := by
              rw [hfx, show m + k = (m + 1) + (k - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt hlt1]
            rw [hmod]
            have hf2 : f (k - 1) = k := by dsimp [f]; rw [ite_eq_left rfl]
            rw [hf2, ite_eq_right hx0, ite_eq_right hxk1_lt, ite_eq_right hxk1,
              ite_eq_right hxk, ite_eq_right hxm]

private lemma revPerm_conj_finRotate {m : ℕ} :
    Fin.revPerm * finRotate (m + 1) * Fin.revPerm = (finRotate (m + 1))⁻¹ := by
  ext x
  rw [Perm.mul_apply, Perm.mul_apply, Fin.revPerm_apply, Fin.revPerm_apply, finRotate_apply]
  change (Fin.rev (x.rev + 1) : ℕ) = ((finRotate (m + 1)).symm x : ℕ)
  rw [finRotate_symm_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · have hlast : Fin.last m + (1 : Fin (m + 1)) = 0 := by
      rw [← finRotate_apply (Fin.last m), finRotate_last]
    have hneg1 : (0 : Fin (m + 1)) - 1 = Fin.last m := by
      rw [zero_sub, ← Fin.neg_last, neg_neg]
    rw [Fin.rev_zero, hlast, Fin.rev_zero, hneg1]
  · have hlt_m : (x.rev : ℕ) < m := by
      rw [Fin.val_rev]
      have hxpos : 0 < (x : ℕ) := Fin.pos_iff_ne_zero.mpr hx
      omega
    rw [Fin.val_rev, Fin.val_add_one_of_lt hlt_m, Fin.val_rev, Fin.val_sub_one_of_ne_zero hx]
    omega

private lemma revPerm_conj_transposition_self {m : ℕ} (t : Fin m) :
    Fin.revPerm * transposition (n := m + 1) t * Fin.revPerm =
      transposition (n := m + 1) (Fin.revPerm t) := by
  rw [transposition_eq_swap_castSucc_succ, transposition_eq_swap_castSucc_succ]
  have hrev_inv : (Fin.revPerm : Perm (Fin (m + 1)))⁻¹ = Fin.revPerm := by
    ext x
    simp [Fin.revPerm_apply]
  have hconj := Equiv.swap_apply_apply (Fin.revPerm : Perm (Fin (m + 1))) t.castSucc t.succ
  rw [hrev_inv] at hconj
  rw [← hconj, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ,
    Fin.revPerm_apply, Equiv.swap_comm]

private lemma revPerm_conj_finRotate_pow {m : ℕ} (t : Fin m) :
    Fin.revPerm * (finRotate (m + 1)) ^ ((t : ℕ) + 1) * Fin.revPerm =
      (finRotate (m + 1)) ^ ((Fin.revPerm t : ℕ) + 1) := by
  have hrev_sq : (Fin.revPerm : Perm (Fin (m + 1))) * Fin.revPerm = 1 := by
    ext x
    simp [Fin.revPerm_apply]
  have hpow_inv : ∀ k : ℕ,
      Fin.revPerm * (finRotate (m + 1)) ^ k * Fin.revPerm = ((finRotate (m + 1))⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp [hrev_sq]
    | succ k ih =>
      calc Fin.revPerm * (finRotate (m + 1)) ^ (k + 1) * Fin.revPerm
          = (Fin.revPerm * (finRotate (m + 1)) ^ k * Fin.revPerm) *
              (Fin.revPerm * finRotate (m + 1) * Fin.revPerm) := by
            rw [pow_succ]
            simp only [mul_assoc]
            rw [← mul_assoc Fin.revPerm Fin.revPerm, hrev_sq, one_mul]
        _ = ((finRotate (m + 1))⁻¹) ^ k * (finRotate (m + 1))⁻¹ := by
            rw [ih, revPerm_conj_finRotate]
        _ = ((finRotate (m + 1))⁻¹) ^ (k + 1) := (pow_succ _ _).symm
  have horder : (finRotate (m + 1)) ^ (m + 1) = 1 := by
    ext x
    rw [finRotate_pow_apply, Fin.natCast_self, add_zero, Perm.one_apply]
  have hrev_val : (Fin.revPerm t : ℕ) + 1 = (m + 1) - ((t : ℕ) + 1) := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hpow_inv ((t : ℕ) + 1), hrev_val, inv_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, Nat.add_sub_cancel' (by omega), horder]

private lemma descentCount_conj_transposition_finRotate_pow_of_two_mul_le {m : ℕ} (hm : 3 ≤ m)
    {t : Fin m} (ht : 2 * ((t : ℕ) + 1) ≤ m) :
    ((transposition (n := m + 1) t)⁻¹ * ((finRotate (m + 1)) ^ ((t : ℕ) + 1)) *
        transposition (n := m + 1) t).descentCount = 2 := by
  let σ' := (transposition (n := m + 1) t)⁻¹ * ((finRotate (m + 1)) ^ ((t : ℕ) + 1)) *
    transposition (n := m + 1) t
  have hset : (Finset.univ.filter fun j : Fin m ↦ σ' j.succ < σ' j.castSucc) =
      {⟨(t : ℕ), by omega⟩, ⟨m - ((t : ℕ) + 1), by omega⟩} := by
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    change (σ' j.succ : ℕ) < (σ' j.castSucc : ℕ) ↔
      (j : ℕ) = (t : ℕ) ∨ (j : ℕ) = m - ((t : ℕ) + 1)
    have hj : (j : ℕ) < m := j.isLt
    rcases lt_trichotomy (j : ℕ) (t : ℕ) with hlt | heq | hgt
    · have hj_cast : (σ' j.castSucc : ℕ) =
          if (j : ℕ) = 0 then (t : ℕ) else (j : ℕ) + ((t : ℕ) + 1) := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.castSucc, Fin.val_castSucc]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hj0 : (j : ℕ) = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0]
          omega
        · rw [ite_eq_right hj0, ite_eq_right hj0, ite_eq_right (by omega), ite_eq_left (by omega)]
      have hj_succ : (σ' j.succ : ℕ) =
          if (j : ℕ) + 1 = (t : ℕ) then 2 * ((t : ℕ) + 1) else (j : ℕ) + 1 + ((t : ℕ) + 1) := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.succ, Fin.val_succ]
        dsimp only
        by_cases hj1 : (j : ℕ) + 1 = (t : ℕ)
        · rw [ite_eq_left (by omega), ite_eq_left hj1]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hj1]
      rw [hj_cast, hj_succ]
      split_ifs <;> omega
    · have hj_cast : (σ' j.castSucc : ℕ) = 2 * ((t : ℕ) + 1) := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.castSucc, Fin.val_castSucc]
        dsimp only
        rw [ite_eq_left (by omega)]
      have hj_succ : (σ' j.succ : ℕ) = if (t : ℕ) = 0 then 0 else 2 * (t : ℕ) + 1 := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.succ, Fin.val_succ]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        by_cases ht0 : (t : ℕ) = 0
        · rw [ite_eq_left (by omega), ite_eq_left ht0]
        · rw [ite_eq_right (by omega), ite_eq_right ht0]
          omega
      rw [hj_cast, hj_succ]
      split_ifs <;> omega
    · rcases lt_trichotomy (j : ℕ) (m - ((t : ℕ) + 1)) with hlt2 | heq2 | hgt2
      · have hj_cast : (σ' j.castSucc : ℕ) =
            if (j : ℕ) = (t : ℕ) + 1 then (if (t : ℕ) = 0 then 0 else 2 * (t : ℕ) + 1)
            else (j : ℕ) + ((t : ℕ) + 1) := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.castSucc, Fin.val_castSucc]
          dsimp only
          by_cases hjk : (j : ℕ) = (t : ℕ) + 1
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hjk]
            by_cases ht0 : (t : ℕ) = 0
            · rw [ite_eq_left (by omega), ite_eq_left ht0]
            · rw [ite_eq_right (by omega), ite_eq_right ht0]
              omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hjk]
        have hj_succ : (σ' j.succ : ℕ) = (j : ℕ) + 1 + ((t : ℕ) + 1) := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.succ, Fin.val_succ]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hj_cast, hj_succ]
        split_ifs <;> omega
      · have hj_cast : (σ' j.castSucc : ℕ) =
            if 2 * ((t : ℕ) + 1) = m then (if (t : ℕ) = 0 then 0 else 2 * (t : ℕ) + 1) else m := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.castSucc, Fin.val_castSucc]
          dsimp only
          by_cases htm : 2 * ((t : ℕ) + 1) = m
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left htm]
            by_cases ht0 : (t : ℕ) = 0
            · rw [ite_eq_left (by omega), ite_eq_left ht0]
            · rw [ite_eq_right (by omega), ite_eq_right ht0]
              omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right htm]
            omega
        have hj_succ : (σ' j.succ : ℕ) = if (t : ℕ) = 0 then 1 else 0 := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.succ, Fin.val_succ]
          dsimp only
          by_cases ht0 : (t : ℕ) = 0
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega), ite_eq_left ht0]
            omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right ht0]
            omega
        rw [hj_cast, hj_succ]
        split_ifs <;> omega
      · have hj_cast : (σ' j.castSucc : ℕ) = (j : ℕ) + ((t : ℕ) + 1) - (m + 1) := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.castSucc, Fin.val_castSucc]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        have hj_succ : (σ' j.succ : ℕ) =
            if (j : ℕ) + 1 = m then (t : ℕ) + 1 else (j : ℕ) + 1 + ((t : ℕ) + 1) - (m + 1) := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_le ht j.succ, Fin.val_succ]
          dsimp only
          by_cases hjm : (j : ℕ) + 1 = m
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left hjm, ite_eq_left hjm]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right hjm, ite_eq_right (by omega), ite_eq_right hjm]
        rw [hj_cast, hj_succ]
        split_ifs <;> omega
  have hne : (⟨(t : ℕ), by omega⟩ : Fin m) ≠ ⟨m - ((t : ℕ) + 1), by omega⟩ := by
    rw [ne_eq, Fin.ext_iff]
    dsimp only
    omega
  rw [descentCount_succ_eq_card_filter]
  change (Finset.univ.filter fun j : Fin m ↦ σ' j.succ < σ' j.castSucc).card = 2
  rw [hset, Finset.card_pair hne]

private lemma descentCount_conj_transposition_finRotate_pow_of_two_mul_eq {m : ℕ} (hm : 3 ≤ m)
    {t : Fin m} (ht : 2 * ((t : ℕ) + 1) = m + 1) :
    ((transposition (n := m + 1) t)⁻¹ * ((finRotate (m + 1)) ^ ((t : ℕ) + 1)) *
        transposition (n := m + 1) t).descentCount = 2 := by
  let σ' := (transposition (n := m + 1) t)⁻¹ * ((finRotate (m + 1)) ^ ((t : ℕ) + 1)) *
    transposition (n := m + 1) t
  have hset : (Finset.univ.filter fun j : Fin m ↦ σ' j.succ < σ' j.castSucc) =
      {⟨(t : ℕ) - 1, by omega⟩, ⟨(t : ℕ) + 1, by omega⟩} := by
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    change (σ' j.succ : ℕ) < (σ' j.castSucc : ℕ) ↔
      (j : ℕ) = (t : ℕ) - 1 ∨ (j : ℕ) = (t : ℕ) + 1
    have hj : (j : ℕ) < m := j.isLt
    rcases lt_trichotomy (j : ℕ) ((t : ℕ) - 1) with hlt | heq | hgt
    · have hj_cast : (σ' j.castSucc : ℕ) =
          if (j : ℕ) = 0 then (t : ℕ) else (j : ℕ) + ((t : ℕ) + 1) := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.castSucc, Fin.val_castSucc]
        dsimp only
        by_cases hj0 : (j : ℕ) = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0]
          omega
        · rw [ite_eq_right hj0, ite_eq_left (by omega), ite_eq_right hj0]
      have hj_succ : (σ' j.succ : ℕ) = (j : ℕ) + 1 + ((t : ℕ) + 1) := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.succ, Fin.val_succ]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hj_cast, hj_succ]
      split_ifs <;> omega
    · have hj_cast : (σ' j.castSucc : ℕ) =
          if (j : ℕ) = 0 then (t : ℕ) else (j : ℕ) + ((t : ℕ) + 1) := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.castSucc, Fin.val_castSucc]
        dsimp only
        by_cases hj0 : (j : ℕ) = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0]
          omega
        · rw [ite_eq_right hj0, ite_eq_left (by omega), ite_eq_right hj0]
      have hj_succ : (σ' j.succ : ℕ) = 0 := by
        rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.succ, Fin.val_succ]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hj_cast, hj_succ]
      split_ifs <;> omega
    · rcases lt_trichotomy (j : ℕ) ((t : ℕ) + 1) with hlt2 | heq2 | hgt2
      · have hj_cast : (σ' j.castSucc : ℕ) = 0 := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.castSucc, Fin.val_castSucc]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hj_succ : (σ' j.succ : ℕ) = m := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.succ, Fin.val_succ]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
        rw [hj_cast, hj_succ]
        omega
      · have hj_cast : (σ' j.castSucc : ℕ) = m := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.castSucc, Fin.val_castSucc]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
        have hj_succ : (σ' j.succ : ℕ) =
            if (j : ℕ) + 1 = m then (t : ℕ) + 1 else 1 := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.succ, Fin.val_succ]
          dsimp only
          by_cases hjm : (j : ℕ) + 1 = m
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hjm]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hjm]
            omega
        rw [hj_cast, hj_succ]
        split_ifs <;> omega
      · have hj_cast : (σ' j.castSucc : ℕ) = (j : ℕ) - ((t : ℕ) + 1) := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.castSucc, Fin.val_castSucc]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        have hj_succ : (σ' j.succ : ℕ) =
            if (j : ℕ) + 1 = m then (t : ℕ) + 1 else (j : ℕ) + 1 - ((t : ℕ) + 1) := by
          rw [val_conj_transposition_finRotate_pow_of_two_mul_eq hm ht j.succ, Fin.val_succ]
          dsimp only
          by_cases hjm : (j : ℕ) + 1 = m
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hjm]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hjm]
        rw [hj_cast, hj_succ]
        split_ifs <;> omega
  have hne : (⟨(t : ℕ) - 1, by omega⟩ : Fin m) ≠ ⟨(t : ℕ) + 1, by omega⟩ := by
    rw [ne_eq, Fin.ext_iff]
    dsimp only
    omega
  rw [descentCount_succ_eq_card_filter]
  change (Finset.univ.filter fun j : Fin m ↦ σ' j.succ < σ' j.castSucc).card = 2
  rw [hset, Finset.card_pair hne]

/-- For `4 ≤ n` and `t : Fin (n - 1)`, conjugating `(finRotate n) ^ ((t : ℕ) + 1)` by
`transposition t` yields descent count `2`. -/
theorem descentCount_conj_transposition_finRotate_pow_eq_two {n : ℕ} (hn : 4 ≤ n)
    (t : Fin (n - 1)) :
    ((transposition t)⁻¹ * ((finRotate n) ^ ((t : ℕ) + 1)) * transposition t).descentCount = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let t' : Fin m := t
  have hm : 3 ≤ m := by omega
  rcases lt_trichotomy (2 * ((t' : ℕ) + 1)) (m + 1) with hlt | heq | hgt
  · exact descentCount_conj_transposition_finRotate_pow_of_two_mul_le hm (by omega)
  · exact descentCount_conj_transposition_finRotate_pow_of_two_mul_eq hm heq
  · have hrev_sq : (Fin.revPerm : Perm (Fin (m + 1))) * Fin.revPerm = 1 := by
      ext x
      simp [Fin.revPerm_apply]
    have hconj :
        Fin.revPerm * ((transposition (n := m + 1) t')⁻¹ * ((finRotate (m + 1)) ^ ((t' : ℕ) + 1)) *
            transposition (n := m + 1) t') * Fin.revPerm =
          (transposition (n := m + 1) (Fin.revPerm t'))⁻¹ *
              ((finRotate (m + 1)) ^ ((Fin.revPerm t' : ℕ) + 1)) *
            transposition (n := m + 1) (Fin.revPerm t') := by
      rw [transposition_inv, transposition_inv, ← revPerm_conj_transposition_self t',
        ← revPerm_conj_finRotate_pow t']
      simp only [mul_assoc]
      rw [← mul_assoc Fin.revPerm Fin.revPerm, hrev_sq, one_mul,
        ← mul_assoc Fin.revPerm Fin.revPerm, hrev_sq, one_mul]
    have ht' : 2 * ((Fin.revPerm t' : ℕ) + 1) ≤ m := by
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [← descentCount_revPerm_mul_revPerm]
    change (Fin.revPerm * ((transposition (n := m + 1) t')⁻¹ *
        ((finRotate (m + 1)) ^ ((t' : ℕ) + 1)) * transposition (n := m + 1) t') *
      Fin.revPerm).descentCount = 2
    rw [hconj]
    exact descentCount_conj_transposition_finRotate_pow_of_two_mul_le hm ht'

/-- For `4 ≤ n` and `t : Fin (n - 1)`, conjugating `(finRotate n) ^ ((t : ℕ) + 1)` by
`transposition t` increases `descentCount` by `1`. -/
theorem descentCount_conj_transposition_finRotate_pow {n : ℕ} (hn : 4 ≤ n) (t : Fin (n - 1)) :
    ((transposition t)⁻¹ * ((finRotate n) ^ ((t : ℕ) + 1)) * transposition t).descentCount =
      ((finRotate n) ^ ((t : ℕ) + 1)).descentCount + 1 := by
  rw [descentCount_conj_transposition_finRotate_pow_eq_two hn t,
    descentCount_finRotate_pow (by omega) (by omega) (by have := t.isLt; omega)]

end FinRotateConjugation

end Papers.arxiv_2505_22828
