module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.FourierSquareIdentity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# One-Dimensional Floquet Shift Identity and Continuation (`arXiv:2511.03940`)

This module provides the exact 1D Floquet determinant shift identity, the nonzero-multiplier
extension of generalized Fermi isospectrality, and coordinate-by-coordinate polynomial continuation
from sequentially large Floquet multipliers to `(ℂˣ)^m`, used by `OneDimComplement.lean` for the
`d - b m = 1` branch of `Theorem \ref{theoliucpam}` (II) (`cly-Fermi-final.tex:119-120`).
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix Polynomial

variable {d : ℕ} {q : Fin d → ℕ}

/-! ### 1. Exact 1D Floquet Determinant Shift Formula -/

/-- Determinant of a 1-dimensional shifted Floquet matrix at nonzero multiplier `t` in terms of
its value at `t = 1`. -/
theorem det_floquetMatrix_dim_one_add_scalar_shift
    {q1 : Fin 1 → ℕ} (hq1 : ∀ j, 0 < q1 j) (W : (Fin 1 → ℤ) → ℂ) (x t : ℂ) (ht : t ≠ 0) :
    (floquetMatrix hq1 W ![t] + x • (1 : Matrix (FundDom q1) (FundDom q1) ℂ)).det =
      (floquetMatrix hq1 W ![1] + x • (1 : Matrix (FundDom q1) (FundDom q1) ℂ)).det +
        (-1 : ℂ) ^ (q1 0 - 1) * (t + t⁻¹ - 2) := by
  classical
  let e : FundDom q1 ≃ Fin (q1 0) :=
    { toFun := fun n ↦ n 0
      invFun := fun k j ↦ Fin.cast (congrArg q1 (Fin.fin_one_eq_zero j).symm) k
      left_inv := fun n ↦ funext fun j ↦ by
        rw [Fin.fin_one_eq_zero j]; exact Fin.ext rfl
      right_inv := fun k ↦ Fin.ext rfl }
  let M (u : ℂ) : Matrix (Fin (q1 0)) (Fin (q1 0)) ℂ :=
    Matrix.reindex e e
      (floquetMatrix hq1 W ![u] + x • (1 : Matrix (FundDom q1) (FundDom q1) ℂ))
  rw [← Matrix.det_reindex_self e
        (floquetMatrix hq1 W ![t] + x • (1 : Matrix (FundDom q1) (FundDom q1) ℂ)),
    ← Matrix.det_reindex_self e
        (floquetMatrix hq1 W ![1] + x • (1 : Matrix (FundDom q1) (FundDom q1) ℂ))]
  change (M t).det = (M 1).det + (-1 : ℂ) ^ (q1 0 - 1) * (t + t⁻¹ - 2)
  have hM_entry : ∀ (u : ℂ) (i j : Fin (q1 0)),
      M u i j =
        (if i = j then W (fundDomToInt (e.symm i)) + x else 0) +
        (if (j : ℕ) = ((i : ℕ) + 1) % q1 0 then
          if (i : ℕ) + 1 = q1 0 then u else 1 else 0) +
        (if (j : ℕ) = ((i : ℕ) + q1 0 - 1) % q1 0 then
          if (i : ℕ) = 0 then u⁻¹ else 1 else 0) := by
    intro u i j
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, floquetMatrix_apply, Fin.sum_univ_one]
    have hshift : ∀ a b : FundDom q1, a = b ↔ (a 0 : ℕ) = (b 0 : ℕ) := fun a b ↦
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun k ↦ by
        rw [Fin.fin_one_eq_zero k]; exact Fin.ext h⟩
    have hsymm_eq : (e.symm i = e.symm j) ↔ i = j := e.symm.injective.eq_iff
    have he_i : (e.symm i 0 : ℕ) = (i : ℕ) := rfl
    have he_j : (e.symm j 0 : ℕ) = (j : ℕ) := rfl
    simp only [hsymm_eq, smul_eq_mul, mul_ite, mul_one, mul_zero,
      hshift (e.symm j) (fundDomShiftFwd hq1 0 (e.symm i)),
      hshift (e.symm j) (fundDomShiftBwd hq1 0 (e.symm i)),
      fundDomShiftFwd_apply_self, fundDomShiftBwd_apply_self, he_i, he_j]
    simp only [Matrix.cons_val_fin_one]
    split_ifs <;> ring
  rcases Nat.lt_trichotomy (q1 0) 2 with hq1_lt | hq2 | hq3
  · have hq_eq1 : q1 0 = 1 := by have := hq1 0; omega
    let _ : Unique (Fin (q1 0)) :=
      ⟨⟨⟨0, hq1 0⟩⟩, fun i ↦ Fin.ext (by have := i.isLt; omega)⟩
    rw [Matrix.det_unique, Matrix.det_unique]
    have h0 : (default : Fin (q1 0)) = ⟨0, hq1 0⟩ := Subsingleton.elim _ _
    have hM0 : ∀ u : ℂ, M u ⟨0, hq1 0⟩ ⟨0, hq1 0⟩ =
        W (fundDomToInt (e.symm ⟨0, hq1 0⟩)) + x + u + u⁻¹ := by
      intro u
      rw [hM_entry u]
      have hmod1 : (0 + 1) % q1 0 = 0 := by rw [hq_eq1]
      have hmod2 : (0 + q1 0 - 1) % q1 0 = 0 := by rw [hq_eq1]
      have h1q : (0 : ℕ) + 1 = q1 0 := by omega
      change ((if (⟨0, hq1 0⟩ : Fin (q1 0)) = ⟨0, hq1 0⟩ then
            W (fundDomToInt (e.symm ⟨0, hq1 0⟩)) + x else 0) +
          (if (0 : ℕ) = (0 + 1) % q1 0 then if 0 + 1 = q1 0 then u else 1 else 0)) +
          (if (0 : ℕ) = (0 + q1 0 - 1) % q1 0 then if (0 : ℕ) = 0 then u⁻¹ else 1 else 0) = _
      rw [hmod1, hmod2, h1q]
      simp only [↓reduceIte]
    rw [h0, hM0 t, hM0 1, show q1 0 - 1 = 0 by omega]
    simp; ring
  · let e2 : Fin (q1 0) ≃ Fin 2 := finCongr hq2
    rw [← Matrix.det_reindex_self e2 (M t), ← Matrix.det_reindex_self e2 (M 1),
      Matrix.det_fin_two, Matrix.det_fin_two]
    have h00 : ∀ u, (M u).reindex e2 e2 0 0 = W (fundDomToInt (e.symm (e2.symm 0))) + x := by
      intro u; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hM_entry u]
      have hs0 : (e2.symm 0 : ℕ) = 0 := rfl
      simp [hs0, hq2]
    have h11 : ∀ u, (M u).reindex e2 e2 1 1 = W (fundDomToInt (e.symm (e2.symm 1))) + x := by
      intro u; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hM_entry u]
      have hs1 : (e2.symm 1 : ℕ) = 1 := rfl
      simp [hs1, hq2]
    have h01 : ∀ u, (M u).reindex e2 e2 0 1 = 1 + u⁻¹ := by
      intro u; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hM_entry u]
      have hs0 : (e2.symm 0 : ℕ) = 0 := rfl
      have hs1 : (e2.symm 1 : ℕ) = 1 := rfl
      have hne : e2.symm (0 : Fin 2) ≠ e2.symm 1 := by simp
      simp [hs0, hs1, hq2, hne]
    have h10 : ∀ u, (M u).reindex e2 e2 1 0 = u + 1 := by
      intro u; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hM_entry u]
      have hs0 : (e2.symm 0 : ℕ) = 0 := rfl
      have hs1 : (e2.symm 1 : ℕ) = 1 := rfl
      have hne : e2.symm (1 : Fin 2) ≠ e2.symm 0 := by simp
      simp [hs0, hs1, hq2, hne]
    rw [h00 t, h00 1, h11 t, h11 1, h01 t, h01 1, h10 t, h10 1, show q1 0 - 1 = 1 by omega]
    simp only [pow_one, inv_one]
    have hcancel : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    linear_combination -hcancel
  · let q0 := q1 0
    have hne_zero_q0 : NeZero q0 := ⟨by omega⟩
    let ρ : Equiv.Perm (Fin q0) := (finRotate q0).symm
    have hρ_apply : ∀ i : Fin q0, ρ i = i - 1 := fun i ↦ finRotate_symm_apply i
    have hρ_symm_apply : ∀ i : Fin q0, ρ.symm i = i + 1 := fun i ↦ by simp [ρ]
    have h1_val : ((1 : Fin q0) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hρ_ne_self : ∀ i : Fin q0, ρ i ≠ i := by
      intro i hi; rw [hρ_apply] at hi
      have h1 : (1 : Fin q0) = 0 := by
        calc (1 : Fin q0) = i - (i - 1) := (sub_sub_cancel i 1).symm
          _ = i - i := by rw [hi]
          _ = 0 := sub_self i
      have hval := congrArg Fin.val h1
      rw [h1_val, Fin.val_zero] at hval; omega
    have hρ_symm_ne_self : ∀ i : Fin q0, ρ.symm i ≠ i := by
      intro i hi; apply hρ_ne_self (ρ.symm i)
      rw [Equiv.apply_symm_apply]; exact hi.symm
    have hρ_ne_symm : ∀ i : Fin q0, ρ i ≠ ρ.symm i := by
      intro i hi; rw [hρ_apply, hρ_symm_apply] at hi
      have h01 : i + (0 : Fin q0) = i + ((1 : Fin q0) + 1) := by
        rw [add_zero, ← add_assoc, ← hi, sub_add_cancel]
      have h02 : (0 : Fin q0) = 1 + 1 := add_left_cancel h01
      have hval := congrArg Fin.val h02
      rw [Fin.val_zero, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hval_add1 : ∀ i : Fin q0, ((i + 1 : Fin q0) : ℕ) = ((i : ℕ) + 1) % q0 := fun i ↦ by
      rw [Fin.val_add, h1_val]
    have hval_sub1 : ∀ i : Fin q0, ((i - 1 : Fin q0) : ℕ) = ((i : ℕ) + q0 - 1) % q0 := fun i ↦ by
      rw [Fin.val_sub, h1_val]
      congr 1; omega
    have hM_eq : ∀ (u : ℂ) (i j : Fin q0),
        M u i j =
          if i = j then W (fundDomToInt (e.symm i)) + x
          else if i = ρ j then if (j : ℕ) = 0 then u else 1
          else if i = ρ.symm j then if (j : ℕ) = q0 - 1 then u⁻¹ else 1
          else 0 := by
      intro u i j
      rw [hM_entry u i j]
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hij_fwd : i = ρ j ↔ (j : ℕ) = ((i : ℕ) + 1) % q0 := by
        rw [hρ_apply]
        constructor
        · intro h
          have h1 : j = i + 1 := eq_add_of_sub_eq h.symm
          rw [h1, hval_add1]
        · intro h
          have h1 : j = i + 1 := Fin.ext (by rw [h, hval_add1])
          rw [h1, add_sub_cancel_right]
      have hij_bwd : i = ρ.symm j ↔ (j : ℕ) = ((i : ℕ) + q0 - 1) % q0 := by
        rw [hρ_symm_apply]
        constructor
        · intro h
          have h1 : j = i - 1 := eq_sub_of_add_eq h.symm
          rw [h1, hval_sub1]
        · intro h
          have h1 : j = i - 1 := Fin.ext (by rw [h, hval_sub1])
          rw [h1, sub_add_cancel]
      have hne1 : ∀ j : Fin q0, j ≠ ρ j := fun j h ↦ hρ_ne_self j h.symm
      have hne2 : ∀ j : Fin q0, j ≠ ρ.symm j := fun j h ↦ hρ_symm_ne_self j h.symm
      have hne3 : ∀ j : Fin q0, ρ j ≠ ρ.symm j := fun j ↦ hρ_ne_symm j
      by_cases h1 : i = j
      · subst h1
        have hf : ¬ ((i : ℕ) = ((i : ℕ) + 1) % q0) := fun h ↦ hne1 i (hij_fwd.mpr h)
        have hb : ¬ ((i : ℕ) = ((i : ℕ) + q0 - 1) % q0) := fun h ↦ hne2 i (hij_bwd.mpr h)
        dsimp [q0] at hf hb ⊢
        rw [ite_eq_left rfl, ite_eq_right hf, ite_eq_right hb, ite_eq_left rfl]
        ring
      · by_cases h2 : i = ρ j
        · have hj0 : ((j : ℕ) = 0) ↔ ((i : ℕ) + 1 = q0) := by
            have hji : (j : ℕ) = ((i : ℕ) + 1) % q0 := hij_fwd.mp h2
            rcases eq_or_ne ((i : ℕ) + 1) q0 with hL | hL
            · rw [hL, Nat.mod_self] at hji; simp [hL, hji]
            · have hm : ((i : ℕ) + 1) % q0 = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm] at hji; simp [hL, hji]
          have hb : ¬ i = ρ.symm j := by rw [h2]; exact hne3 j
          have hf' : (j : ℕ) = ((i : ℕ) + 1) % q0 := hij_fwd.mp h2
          have hb' : ¬ ((j : ℕ) = ((i : ℕ) + q0 - 1) % q0) := fun h ↦ hb (hij_bwd.mpr h)
          dsimp [q0] at hf' hb' hj0 ⊢
          rw [ite_eq_right h1, ite_eq_left hf', ite_eq_right hb', ite_eq_right h1, ite_eq_left h2]
          simp only [hj0, zero_add, add_zero]
        · by_cases h3 : i = ρ.symm j
          · have hjL : ((j : ℕ) = q0 - 1) ↔ ((i : ℕ) = 0) := by
              have hji : (j : ℕ) = ((i : ℕ) + q0 - 1) % q0 := hij_bwd.mp h3
              rcases eq_or_ne (i : ℕ) 0 with hZ | hZ
              · rw [hZ, zero_add, Nat.mod_eq_of_lt (by omega)] at hji; simp [hZ, hji]
              · have hm : ((i : ℕ) + q0 - 1) % q0 = (i : ℕ) - 1 := by
                  rw [show (i : ℕ) + q0 - 1 = ((i : ℕ) - 1) + q0 by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm] at hji; constructor <;> intro h <;> omega
            have hf' : ¬ ((j : ℕ) = ((i : ℕ) + 1) % q0) := fun h ↦ h2 (hij_fwd.mpr h)
            have hb' : (j : ℕ) = ((i : ℕ) + q0 - 1) % q0 := hij_bwd.mp h3
            dsimp [q0] at hf' hb' hjL ⊢
            rw [ite_eq_right h1, ite_eq_right hf', ite_eq_left hb', ite_eq_right h1,
              ite_eq_right h2, ite_eq_left h3]
            simp only [hjL, zero_add, add_zero]
          · have hf' : ¬ ((j : ℕ) = ((i : ℕ) + 1) % q0) := fun h ↦ h2 (hij_fwd.mpr h)
            have hb' : ¬ ((j : ℕ) = ((i : ℕ) + q0 - 1) % q0) := fun h ↦ h3 (hij_bwd.mpr h)
            dsimp [q0] at hf' hb' ⊢
            rw [ite_eq_right h1, ite_eq_right hf', ite_eq_right hb', ite_eq_right h1,
              ite_eq_right h2, ite_eq_right h3]
            ring
    have hterm_eq : ∀ σ : Equiv.Perm (Fin q0), σ ≠ ρ → σ ≠ ρ.symm →
        (∏ j : Fin q0, M t (σ j) j) = ∏ j : Fin q0, M 1 (σ j) j := by
      intro σ hσ1 hσ2
      by_cases hvalid : ∀ j : Fin q0, σ j = j ∨ σ j = ρ j ∨ σ j = ρ.symm j
      · have h0_imp_L : σ (0 : Fin q0) = ρ (0 : Fin q0) →
            σ ⟨q0 - 1, by omega⟩ = ρ.symm ⟨q0 - 1, by omega⟩ := by
          intro h0
          by_contra hL
          have hind : ∀ (n : ℕ) (hn : n < q0) (k : ℕ) (hk : k ≤ n),
              σ ⟨k, Nat.lt_of_le_of_lt hk hn⟩ = ρ ⟨k, Nat.lt_of_le_of_lt hk hn⟩ := by
            intro n hn
            induction n with
            | zero =>
                intro k hk; have hk0 : k = 0 := by omega
                subst hk0; exact h0
            | succ n ih =>
                intro k hk
                by_cases hkn : k ≤ n
                · exact ih (by omega) k hkn
                · have hkeq : k = n + 1 := by omega
                  subst hkeq
                  have hn1 : n < q0 := by omega
                  obtain ⟨a, ha⟩ := σ.surjective ⟨n, hn1⟩
                  have ha_ne_n : a ≠ ⟨n, hn1⟩ := by
                    intro heq; rw [heq, ih hn1 n le_rfl] at ha
                    exact hρ_ne_self ⟨n, hn1⟩ ha
                  have ha_ne_prev : ∀ m : ℕ, (hm : m ≤ n) → a ≠ ⟨m, by omega⟩ := by
                    intro m hm heq; rw [heq, ih hn1 m hm] at ha
                    have h_inj : ⟨m, by omega⟩ = ρ.symm ⟨n, hn1⟩ := by
                      apply ρ.injective; rw [ha, Equiv.apply_symm_apply]
                    have h1 := congrArg Fin.val h_inj
                    rw [hρ_symm_apply, hval_add1] at h1
                    have hmod : (n + 1) % q0 = n + 1 := Nat.mod_eq_of_lt (by omega)
                    change m = ((n : ℕ) + 1) % q0 at h1
                    rw [hmod] at h1; omega
                  rcases hvalid a with h | h | h
                  · rw [h] at ha; exact (ha_ne_n ha).elim
                  · rw [h] at ha
                    have ha_eq : a = ⟨n + 1, by omega⟩ := by
                      apply ρ.injective; rw [ha]
                      ext; rw [hρ_apply, hval_sub1]
                      rw [show n + 1 + q0 - 1 = n + q0 by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt hn1]
                    simpa [← ha_eq] using h
                  · rw [h] at ha
                    have ha_eq : a = ρ ⟨n, hn1⟩ := by
                      apply ρ.symm.injective; rw [ha, Equiv.symm_apply_apply]
                    by_cases hn0 : n = 0
                    · subst hn0
                      have haL : a = ⟨q0 - 1, by omega⟩ := by
                        rw [ha_eq]; ext; rw [hρ_apply, hval_sub1]; simp
                      rw [haL] at h ha
                      have h0_eq : ρ.symm ⟨q0 - 1, by omega⟩ = (0 : Fin q0) := by
                        ext; rw [hρ_symm_apply, hval_add1]
                        simp [show q0 - 1 + 1 = q0 by omega]
                      exact (hL (h.trans (ha.trans h0_eq.symm))).elim
                    · have hnm1 := ha_ne_prev (n - 1) (by omega)
                      exfalso; apply hnm1
                      rw [ha_eq]; ext; rw [hρ_apply, hval_sub1]
                      rw [show n + q0 - 1 = (n - 1) + q0 by omega, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
          apply hσ1; refine Equiv.ext fun j ↦ ?_
          exact hind (q0 - 1) (by omega) j.1 (by have := j.isLt; omega)
        have hL_imp_0 : σ ⟨q0 - 1, by omega⟩ = ρ.symm ⟨q0 - 1, by omega⟩ →
            σ (0 : Fin q0) = ρ (0 : Fin q0) := by
          intro hL
          by_contra h0
          have hind : ∀ (m : ℕ) (hm : m < q0) (k : ℕ) (hk1 : q0 - 1 - m ≤ k) (hk2 : k < q0),
              σ ⟨k, hk2⟩ = ρ.symm ⟨k, hk2⟩ := by
            intro m hm
            induction m with
            | zero =>
                intro k hk1 hk2
                have hkeq : k = q0 - 1 := by omega
                subst hkeq; exact hL
            | succ m ih =>
                intro k hk1 hk2
                by_cases hkn : q0 - 1 - m ≤ k
                · exact ih (by omega) k hkn hk2
                · have hkeq : k = q0 - 1 - (m + 1) := by omega
                  subst hkeq
                  have hk_next : q0 - 1 - m < q0 := by omega
                  obtain ⟨a, ha⟩ := σ.surjective ⟨q0 - 1 - m, hk_next⟩
                  have ha_ne_next : ∀ u : ℕ, q0 - 1 - m ≤ u → (hu : u < q0) →
                      a ≠ ⟨u, hu⟩ := by
                    intro u hu1 hu2 heq
                    rw [heq, ih (by omega) u hu1 hu2] at ha
                    have h_inj : ⟨u, hu2⟩ = ρ ⟨q0 - 1 - m, hk_next⟩ := by
                      apply ρ.symm.injective; rw [ha, Equiv.symm_apply_apply]
                    have h1 := congrArg Fin.val h_inj
                    rw [hρ_apply, hval_sub1] at h1
                    have heq_sub : q0 - 1 - m + q0 - 1 = (q0 - 1 - (m + 1)) + q0 := by omega
                    change u = (q0 - 1 - m + q0 - 1) % q0 at h1
                    rw [heq_sub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
                    omega
                  rcases hvalid a with h | h | h
                  · rw [h] at ha; exact (ha_ne_next (q0 - 1 - m) le_rfl hk_next ha).elim
                  · rw [h] at ha
                    have ha_eq : a = ρ.symm ⟨q0 - 1 - m, hk_next⟩ := by
                      apply ρ.injective; rw [ha, Equiv.apply_symm_apply]
                    by_cases hm0 : m = 0
                    · subst hm0
                      have ha0 : a = (0 : Fin q0) := by
                        rw [ha_eq]; ext; rw [hρ_symm_apply, hval_add1]
                        simp [show q0 - 1 + 1 = q0 by omega]
                      rw [ha0] at h ha
                      have hL_eq : ρ (0 : Fin q0) = ⟨q0 - 1, by omega⟩ := by
                        ext; rw [hρ_apply, hval_sub1]; simp
                      exact (h0 (h.trans (ha.trans hL_eq.symm))).elim
                    · have hm_lt : q0 - 1 - (m - 1) < q0 := by omega
                      exfalso
                      apply ha_ne_next (q0 - 1 - (m - 1)) (by omega) hm_lt
                      rw [ha_eq]; ext; rw [hρ_symm_apply, hval_add1]
                      rw [show q0 - 1 - m + 1 = q0 - 1 - (m - 1) by omega,
                        Nat.mod_eq_of_lt (by omega)]
                  · rw [h] at ha
                    have ha_eq : a = ⟨q0 - 1 - (m + 1), by omega⟩ := by
                      apply ρ.symm.injective; rw [ha]
                      ext; rw [hρ_symm_apply, hval_add1]
                      rw [show q0 - 1 - (m + 1) + 1 = q0 - 1 - m by omega,
                        Nat.mod_eq_of_lt hk_next]
                    simpa [← ha_eq] using h
          apply hσ2; refine Equiv.ext fun j ↦ ?_
          exact hind (q0 - 1) (by omega) j.1 (by omega) j.isLt
        have h_iff : σ (0 : Fin q0) = ρ (0 : Fin q0) ↔
            σ ⟨q0 - 1, by omega⟩ = ρ.symm ⟨q0 - 1, by omega⟩ :=
          ⟨h0_imp_L, hL_imp_0⟩
        have hterm_other : ∀ j : Fin q0, j ≠ 0 → j ≠ ⟨q0 - 1, by omega⟩ →
            M t (σ j) j = M 1 (σ j) j := by
          intro j hj0 hjL
          rw [hM_eq t, hM_eq 1]
          have hj0' : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hjL' : (j : ℕ) ≠ q0 - 1 := fun h ↦ hjL (Fin.ext h)
          simp [hj0', hjL']
        by_cases h0 : σ (0 : Fin q0) = ρ (0 : Fin q0)
        · have hL : σ ⟨q0 - 1, by omega⟩ = ρ.symm ⟨q0 - 1, by omega⟩ := h_iff.mp h0
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin q0)),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin q0))]
          have hLmem : (⟨q0 - 1, by omega⟩ : Fin q0) ∈ Finset.univ.erase (0 : Fin q0) :=
            Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase 0) _ hLmem,
            ← Finset.mul_prod_erase (Finset.univ.erase 0) _ hLmem]
          have hrest :
              (∏ j ∈ (Finset.univ.erase (0 : Fin q0)).erase ⟨q0 - 1, by omega⟩, M t (σ j) j) =
              ∏ j ∈ (Finset.univ.erase (0 : Fin q0)).erase ⟨q0 - 1, by omega⟩, M 1 (σ j) j :=
            Finset.prod_congr rfl fun j hj ↦
              hterm_other j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                (Finset.mem_erase.mp hj).1
          have hm0_t : M t (σ 0) 0 = t := by
            rw [hM_eq t, h0]; simp [hρ_ne_self 0]
          have hm0_1 : M 1 (σ 0) 0 = 1 := by
            rw [hM_eq 1, h0]; simp [hρ_ne_self 0]
          have hmL_t : M t (σ ⟨q0 - 1, by omega⟩) ⟨q0 - 1, by omega⟩ = t⁻¹ := by
            rw [hM_eq t, hL]
            simp [hρ_symm_ne_self, (hρ_ne_symm _).symm]
          have hmL_1 : M 1 (σ ⟨q0 - 1, by omega⟩) ⟨q0 - 1, by omega⟩ = 1 := by
            rw [hM_eq 1, hL]
            simp [hρ_symm_ne_self, (hρ_ne_symm _).symm]
          rw [hrest, hm0_t, hm0_1, hmL_t, hmL_1, ← mul_assoc, ← mul_assoc,
            mul_inv_cancel₀ ht, one_mul, one_mul, one_mul]
        · have hL : σ ⟨q0 - 1, by omega⟩ ≠ ρ.symm ⟨q0 - 1, by omega⟩ := by
            intro h; exact h0 (h_iff.mpr h)
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = 0
          · subst hj0; rw [hM_eq t, hM_eq 1]
            rcases hvalid 0 with h | h | h
            · simp [h]
            · exact (h0 h).elim
            · have hne : ρ.symm (0 : Fin q0) ≠ ρ (0 : Fin q0) := (hρ_ne_symm 0).symm
              simp [h, hρ_symm_ne_self 0, hne, show (0 : ℕ) ≠ q0 - 1 by omega]
          · by_cases hjL : j = ⟨q0 - 1, by omega⟩
            · subst hjL; rw [hM_eq t, hM_eq 1]
              rcases hvalid ⟨q0 - 1, by omega⟩ with h | h | h
              · simp [h]
              · simp [h, hρ_ne_self, show q0 - 1 ≠ 0 by omega]
              · exact (hL h).elim
            · exact hterm_other j hj0 hjL
      · push Not at hvalid
        obtain ⟨j₀, hj₀⟩ := hvalid
        have h0_t : M t (σ j₀) j₀ = 0 := by
          rw [hM_eq t]; simp [hj₀.1, hj₀.2.1, hj₀.2.2]
        have h0_1 : M 1 (σ j₀) j₀ = 0 := by
          rw [hM_eq 1]; simp [hj₀.1, hj₀.2.1, hj₀.2.2]
        have hpt : (∏ j : Fin q0, M t (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) h0_t
        have hp1 : (∏ j : Fin q0, M 1 (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) h0_1
        rw [hpt, hp1]
    have hρ_ne_symm_perm : ρ ≠ ρ.symm := fun h ↦ hρ_ne_symm 0 (congrArg (· (0 : Fin q0)) h)
    have hprod_ρ : ∀ u, (∏ j : Fin q0, M u (ρ j) j) = u := fun u ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin q0))]
      have h0 : M u (ρ 0) 0 = u := by
        rw [hM_eq u]; simp [hρ_ne_self 0]
      have hrest : (∏ j ∈ Finset.univ.erase (0 : Fin q0), M u (ρ j) j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hj0 : (j : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          rw [hM_eq u]; simp [hρ_ne_self j, hj0]
      rw [h0, hrest, mul_one]
    have hprod_ρs : ∀ u, (∏ j : Fin q0, M u (ρ.symm j) j) = u⁻¹ := fun u ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨q0 - 1, by omega⟩ : Fin q0))]
      have hL : M u (ρ.symm ⟨q0 - 1, by omega⟩) ⟨q0 - 1, by omega⟩ = u⁻¹ := by
        rw [hM_eq u]; simp [hρ_symm_ne_self, (hρ_ne_symm _).symm]
      have hrest : (∏ j ∈ Finset.univ.erase (⟨q0 - 1, by omega⟩ : Fin q0), M u (ρ.symm j) j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hjL : (j : ℕ) ≠ q0 - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          rw [hM_eq u]
          simp [hρ_symm_ne_self j, (hρ_ne_symm j).symm, hjL]
      rw [hL, hrest, mul_one]
    have hsign_ρ : Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ (q0 - 1) := by
      have hinv : ρ = (finRotate q0)⁻¹ := rfl
      rw [hinv, Equiv.Perm.sign_inv, sign_finRotate]
    have hsign_ρs : Equiv.Perm.sign ρ.symm = (-1 : ℤˣ) ^ (q0 - 1) := by
      have hsymm : ρ.symm = finRotate q0 := by ext i; simp [ρ]
      rw [hsymm, sign_finRotate]
    have hdet_decomp : ∀ u : ℂ, (M u).det =
        (∑ σ ∈ (Finset.univ \ {ρ, ρ.symm}), Equiv.Perm.sign σ • ∏ j : Fin q0, M u (σ j) j) +
        (Equiv.Perm.sign ρ • ∏ j : Fin q0, M u (ρ j) j +
          Equiv.Perm.sign ρ.symm • ∏ j : Fin q0, M u (ρ.symm j) j) := by
      intro u
      rw [Matrix.det_apply, ← Finset.sum_sdiff (Finset.subset_univ ({ρ, ρ.symm} : Finset _)),
        Finset.sum_pair hρ_ne_symm_perm, add_comm]
    have hsum_rest :
        (∑ σ ∈ (Finset.univ \ {ρ, ρ.symm}), Equiv.Perm.sign σ • ∏ j : Fin q0, M t (σ j) j) =
        ∑ σ ∈ (Finset.univ \ {ρ, ρ.symm}), Equiv.Perm.sign σ • ∏ j : Fin q0, M 1 (σ j) j := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hσ
      rw [hterm_eq σ hσ.1 hσ.2]
    rw [hdet_decomp t, hdet_decomp 1, hsum_rest]
    simp only [hprod_ρ, hprod_ρs, hsign_ρ, hsign_ρs, Units.smul_def, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      inv_one]
    dsimp [q0]
    ring

/-! ### 2. Nonzero-Multiplier Extension and Coordinate Continuation -/

/-- Extend `IsGenFermiIsospectral` from real quasi-momenta to `floquetMatrix` at all nonzero
complex Floquet multipliers `z : Fin d → ℂ`. -/
theorem det_floquetMatrix_sub_eq_of_isGenFermiIsospectral
    (hq : ∀ j, 0 < q j) {V Y : (Fin d → ℤ) → ℂ} {lam1 lam2 : ℂ}
    (hfermi : IsGenFermiIsospectral hq V Y lam1 lam2) (hd : 0 < d) :
    ∀ z : Fin d → ℂ, (∀ j, z j ≠ 0) →
      (floquetMatrix hq V z - lam1 • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det =
      (floquetMatrix hq Y z - lam2 • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  intro z hz
  obtain ⟨_, _, hdet⟩ := det_diagLaplacian_add_fourierPotential_eq_of_isGenPartialFermiIsospectral
    (hfermi.isGenPartialFermiIsospectral ⟨⟨0, hd⟩, Finset.mem_univ _⟩)
  let z' : Fin d → ℂ := fun j ↦ Complex.exp (Complex.log (z j) / (q j : ℂ))
  have hz' : ∀ j, z' j ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hz_pow : (fun j : Fin d ↦ z' j ^ q j) = z := by
    ext j
    have hq0 : (q j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq j).ne'
    dsimp [z']
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hq0, Complex.exp_log (hz j)]
  have hres := hdet z' (fun _ hj ↦ False.elim (hj (Finset.mem_univ _))) (fun j _ ↦ hz' j)
  rw [← rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hq V hz' lam1,
    ← rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hq Y hz' lam2,
    rescaledBlochCharPoly_def, rescaledBlochCharPoly_def,
    rescaledFloquetMatrix_def, rescaledFloquetMatrix_def, hz_pow] at hres
  exact hres

/-- Row-scaled polynomial matrix clearing `z s` denominators in row `n` via `ρ^s_{n_s} z_s`. -/
private noncomputable def rowScaledMat {m : ℕ} (qm : Fin m → ℕ) (W : (Fin m → ℤ) → ℂ)
    (z : Fin m → ℂ) (lam : ℂ) (s : Fin m) : Matrix (FundDom qm) (FundDom qm) (Polynomial ℂ) :=
  Matrix.of fun n n' ↦
    let a : ℂ := rho qm s (n s : ℕ)
    if n = n' then
      let b : ℂ := dftCoeff qm W 0 - lam +
        ∑ j ∈ Finset.univ.erase s, (rho qm j (n j : ℕ) * z j + (rho qm j (n j : ℕ) * z j)⁻¹)
      C (a ^ 2) * X ^ 2 + C (a * b) * X + C (a * (rho qm s (n s : ℕ))⁻¹)
    else
      C (a * dftCoeff qm W (fundDomToInt n - fundDomToInt n')) * X

private lemma eval_rowScaledMat_det {m : ℕ} (qm : Fin m → ℕ) (W : (Fin m → ℤ) → ℂ)
    (z : Fin m → ℂ) (lam : ℂ) (s : Fin m) {w : ℂ} (hw : w ≠ 0) :
    (rowScaledMat qm W z lam s).det.eval w =
      (∏ n : FundDom qm, rho qm s (n s : ℕ) * w) *
        (diagLaplacianMatrix qm (Function.update z s w) + fourierPotentialMatrix qm W -
          lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det := by
  have hmap : (rowScaledMat qm W z lam s).map (evalRingHom w) =
      Matrix.diagonal (fun n : FundDom qm ↦ rho qm s (n s : ℕ) * w) *
        (diagLaplacianMatrix qm (Function.update z s w) + fourierPotentialMatrix qm W -
          lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)) := by
    ext n n'
    simp only [Matrix.map_apply, coe_evalRingHom, rowScaledMat, Matrix.of_apply,
      Matrix.diagonal_mul, Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hnn
    · subst hnn
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, sub_self, mul_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hne : ∀ j ∈ Finset.univ.erase s, Function.update z s w j = z j := fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase s,
            (rho qm j (n j : ℕ) * Function.update z s w j +
              (rho qm j (n j : ℕ) * Function.update z s w j)⁻¹)) =
          ∑ j ∈ Finset.univ.erase s,
            (rho qm j (n j : ℕ) * z j + (rho qm j (n j : ℕ) * z j)⁻¹) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hne j hj]
      rw [Function.update_self, hsum_eq, mul_inv]
      have hmul : (rho qm s (n s : ℕ) * w) * ((rho qm s (n s : ℕ))⁻¹ * w⁻¹) =
          rho qm s (n s : ℕ) * (rho qm s (n s : ℕ))⁻¹ := by
        calc
          _ = rho qm s (n s : ℕ) * (rho qm s (n s : ℕ))⁻¹ * (w * w⁻¹) := by ring
          _ = rho qm s (n s : ℕ) * (rho qm s (n s : ℕ))⁻¹ := by rw [mul_inv_cancel₀ hw, mul_one]
      calc
        _ = (rho qm s (n s : ℕ) * w) * (rho qm s (n s : ℕ) * w) +
            (rho qm s (n s : ℕ) * w) * (dftCoeff qm W 0 - lam +
              ∑ j ∈ Finset.univ.erase s,
                (rho qm j (n j : ℕ) * z j + (rho qm j (n j : ℕ) * z j)⁻¹)) +
            rho qm s (n s : ℕ) * (rho qm s (n s : ℕ))⁻¹ := by ring
        _ = _ := by rw [← hmul]; ring
    · simp only [eval_mul, eval_C, eval_X, zero_add, mul_zero, sub_zero]; ring
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hmap,
    Matrix.det_mul, Matrix.det_diagonal]

/-- Downward coordinate-by-coordinate polynomial continuation from sequentially large Floquet
multipliers (`prevBound j z ≤ ‖z j‖`) to all nonzero `z : Fin m → ℂ`. -/
theorem det_diagLaplacian_add_fourierPotential_eq_forall_ne_zero_of_lowerBound
    {m : ℕ} {qm : Fin m → ℕ} (Vm Ym : (Fin m → ℤ) → ℂ) (lam : ℂ)
    (prevBound : Fin m → (Fin m → ℂ) → ℝ)
    (hbound_one : ∀ j z, 1 ≤ prevBound j z)
    (hbound_indep : ∀ (k : Fin m) (z : Fin m → ℂ) (w : ℂ) (j : Fin m),
      (j : ℕ) ≤ (k : ℕ) → prevBound j (Function.update z k w) = prevBound j z)
    (hdet_large : ∀ z : Fin m → ℂ, (∀ j : Fin m, prevBound j z ≤ ‖z j‖) →
      (diagLaplacianMatrix qm z + fourierPotentialMatrix qm Vm -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det =
      (diagLaplacianMatrix qm z + fourierPotentialMatrix qm Ym -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det)
    (z : Fin m → ℂ) (hz : ∀ j : Fin m, z j ≠ 0) :
    (diagLaplacianMatrix qm z + fourierPotentialMatrix qm Vm -
      lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det =
    (diagLaplacianMatrix qm z + fourierPotentialMatrix qm Ym -
      lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det := by
  have hind : ∀ (r : ℕ), r ≤ m → ∀ (z' : Fin m → ℂ),
      (∀ j : Fin m, (j : ℕ) < m - r → prevBound j z' ≤ ‖z' j‖) →
      (∀ j : Fin m, m - r ≤ (j : ℕ) → z' j ≠ 0) →
      (diagLaplacianMatrix qm z' + fourierPotentialMatrix qm Vm -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det =
      (diagLaplacianMatrix qm z' + fourierPotentialMatrix qm Ym -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det := by
    intro r
    induction r with
    | zero =>
        intro _ z' hz_big _
        exact hdet_large z' fun j ↦ hz_big j (by have := j.isLt; omega)
    | succ r ih =>
        intro hr z' hz_big hz_ne
        let k : ℕ := m - (r + 1)
        have hk_lt : k < m := by omega
        let s : Fin m := ⟨k, hk_lt⟩
        have hs_ne : z' s ≠ 0 := hz_ne s (by dsimp [s, k]; omega)
        let B : ℝ := prevBound s z'
        have hB1 : 1 ≤ B := hbound_one s z'
        have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
        let PV := (rowScaledMat qm Vm z' lam s).det
        let PY := (rowScaledMat qm Ym z' lam s).det
        let expR : ℝ → ℂ := fun t ↦ ((Real.exp t : ℝ) : ℂ)
        have hexpR_inj : Function.Injective expR :=
          Complex.ofReal_injective.comp Real.exp_injective
        have hinf : (expR '' Set.Ici (Real.log B)).Infinite :=
          (Set.Ici_infinite (Real.log B)).image (fun _ _ _ _ h ↦ hexpR_inj h)
        have hagree : ∀ w ∈ expR '' Set.Ici (Real.log B), PV.eval w = PY.eval w := by
          rintro _ ⟨t, ht, rfl⟩
          have hw0 : expR t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)
          rw [eval_rowScaledMat_det qm Vm z' lam s hw0,
            eval_rowScaledMat_det qm Ym z' lam s hw0]
          congr 1
          refine ih (by omega) (Function.update z' s (expR t)) ?_ ?_
          · intro j hj
            have hjk_le : (j : ℕ) ≤ k := by dsimp [k] at hj ⊢; omega
            rw [hbound_indep s z' (expR t) j hjk_le]
            by_cases hjs : j = s
            · subst hjs
              rw [Function.update_self]
              have hle : B ≤ Real.exp t := by
                simpa [Real.exp_log hB_pos] using Real.exp_le_exp.mpr ht
              simpa [expR, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le] using hle
            · have hj_lt : (j : ℕ) < k := by
                have hne : (j : ℕ) ≠ k := fun h ↦ hjs (Fin.ext h)
                omega
              rw [Function.update_of_ne hjs]
              exact hz_big j hj_lt
          · intro j hj
            have hjs : j ≠ s := fun h ↦ by
              have : (j : ℕ) = k := congrArg Fin.val h
              dsimp [k] at this; omega
            rw [Function.update_of_ne hjs]
            exact hz_ne j (by omega)
        have hpoly : PV = PY :=
          Polynomial.eq_of_infinite_eval_eq PV PY (hinf.mono fun _ hw ↦ hagree _ hw)
        have heval := congrArg (eval (z' s)) hpoly
        dsimp [PV, PY] at heval
        rw [eval_rowScaledMat_det qm Vm z' lam s hs_ne,
          eval_rowScaledMat_det qm Ym z' lam s hs_ne, Function.update_eq_self] at heval
        have hscale0 : (∏ n : FundDom qm, rho qm s (n s : ℕ) * z' s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun n _ ↦ mul_ne_zero (rho_ne_zero qm s _) hs_ne
        exact mul_left_cancel₀ hscale0 heval
  exact hind m le_rfl z (fun j hj ↦ False.elim (by omega)) (fun j _ ↦ hz j)

end Papers.arxiv_2511_03940
