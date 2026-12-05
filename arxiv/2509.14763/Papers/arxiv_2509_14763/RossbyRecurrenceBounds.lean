module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.FactorialBounds

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Subleading Recurrence Majorant Bounds for Simplified Rossby Waves

Coupled double-sum majorization of the odd and even perturbation recurrence right-hand sides for
Section 4.5 (`\eqref{ex4:rec1}`, `\eqref{ex4:rec2}`, `\eqref{ex4omegan}`) of `arXiv:2509.14763`.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2509_14763

/-- Coupled right-hand side of the odd Rossby perturbation recurrence (`\eqref{ex4:rec1}`). -/
@[expose]
def rwOddRhsGen (oddCoeff evenCoeff : ℕ → ℕ → ℝ) (eig : ℕ → ℝ) (n j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 n, if m ≤ j then oddCoeff (n - m) (j - m + 1) else 0) -
    (∑ m ∈ Finset.Icc 1 n, if m ≤ j then evenCoeff (n - m) (j - m) else 0) -
    ∑ m ∈ Finset.Icc 0 (n - 1), eig m * oddCoeff (n - m) j

/-- Coupled right-hand side of the even Rossby perturbation recurrence (`\eqref{ex4:rec2}`). -/
@[expose]
def rwEvenRhsGen (oddCoeff evenCoeff : ℕ → ℕ → ℝ) (eig : ℕ → ℝ) (n j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 n, if m ≤ j + 1 then evenCoeff (n - m) (j + 1 - m) else 0) -
    (∑ m ∈ Finset.Icc 1 (n - 1), if m ≤ j then oddCoeff (n - m - 1) (j - m + 1) else 0) -
    ∑ m ∈ Finset.Icc 0 (n - 1), eig m * evenCoeff (n - m) j

/-- Subleading step majorization for the coupled Rossby odd/even recurrences at order `n ≥ 3`. -/
theorem rwStep_bounds_gen {oddCoeff evenCoeff : ℕ → ℕ → ℝ} {eig : ℕ → ℝ}
    (hodd_lt : ∀ {r k : ℕ}, r < k → oddCoeff r k = 0)
    (heven_z : ∀ {r : ℕ}, r ≠ 0 → evenCoeff r 0 = 0)
    (heven_le : ∀ {r k : ℕ}, 1 ≤ r → r ≤ k → evenCoeff r k = 0)
    (heig_0 : eig 0 = 0)
    (heig_1 : eig 1 = 1)
    (heig_2 : ∀ {m : ℕ}, 2 ≤ m → eig m = 2 * evenCoeff m 1)
    {n : ℕ} (hn3 : 3 ≤ n)
    (hodd : ∀ r, 1 ≤ r → r < n → ∀ k ∈ Finset.Icc 1 r,
      2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) * |oddCoeff r k| ≤
        rwCoCap r * ((r - 1).factorial : ℝ))
    (heven : ∀ r, 1 ≤ r → r < n → ∀ k ∈ Finset.Icc 1 (r - 1),
      4 * (k : ℝ) * rwRho k * |evenCoeff r k| ≤ rwCeCap r * rwRho (r - 1)) :
    (∑ j ∈ Finset.Icc 1 (n - 1),
        |((j - 1).factorial : ℝ) * rwOddRhsGen oddCoeff evenCoeff eig n j| ≤
        ((n - 1).factorial : ℝ) * (rwOddMajorant rwCoCap rwCeCap n - 1)) ∧
      (∑ j ∈ Finset.Icc 1 (n - 2),
        |rwRho j * rwEvenRhsGen oddCoeff evenCoeff eig n j| ≤
        rwRho (n - 1) * rwEvenRemMajorant rwCoCap rwCeCap n) := by
  have heig : ∀ m ∈ Finset.Icc 2 (n - 1),
      |eig m| ≤ (rwCeCap m / 2) * ((m - 1).factorial : ℝ) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    rw [heig_2 hm.1, abs_mul, abs_of_pos zero_lt_two]
    have he := heven m (by omega) (by omega) 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [Nat.cast_one, mul_one, rwRho_one, mul_one] at he
    have hr := rwRho_le_factorial (by omega : 1 ≤ m - 1)
    have hce0 := rwCeCap_nonneg m
    nlinarith
  have hodd_div : ∀ r k, 1 ≤ r → r < n → 1 ≤ k → k ≤ r →
      |oddCoeff r k| ≤
        (rwCoCap r * ((r - 1).factorial : ℝ)) /
          (2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ)) := by
    intro r k hr1 hrn hk1 hkr
    have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hden : 0 < 2 * (2 * (k : ℝ) - 1) * ((k - 1).factorial : ℝ) :=
      mul_pos (by linarith) (by positivity)
    rw [le_div_iff₀ hden, mul_comm]
    exact hodd r hr1 hrn k (Finset.mem_Icc.mpr ⟨hk1, hkr⟩)
  have heven_div : ∀ r k, 1 ≤ r → r < n → 1 ≤ k → k ≤ r - 1 →
      |evenCoeff r k| ≤ (rwCeCap r * rwRho (r - 1)) / (4 * (k : ℝ) * rwRho k) := by
    intro r k hr1 hrn hk1 hkr
    have hden : 0 < 4 * (k : ℝ) * rwRho k :=
      mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hk1)) (rwRho_pos k)
    rw [le_div_iff₀ hden, mul_comm]
    exact heven r hr1 hrn k (Finset.mem_Icc.mpr ⟨hk1, hkr⟩)
  have hNf_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  have hrho_pos : 0 < rwRho (n - 1) := rwRho_pos _
  refine ⟨?_, ?_⟩
  · have htri :
        ∑ j ∈ Finset.Icc 1 (n - 1),
          |((j - 1).factorial : ℝ) * rwOddRhsGen oddCoeff evenCoeff eig n j| ≤
        (∑ j ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 1 n,
          ((j - 1).factorial : ℝ) * (if m ≤ j then |oddCoeff (n - m) (j - m + 1)| else 0)) +
        (∑ j ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 1 n,
          ((j - 1).factorial : ℝ) * (if m ≤ j then |evenCoeff (n - m) (j - m)| else 0)) +
        ∑ j ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 0 (n - 1),
          ((j - 1).factorial : ℝ) * (|eig m| * |oddCoeff (n - m) j|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j - 1).factorial : ℝ))]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold rwOddRhsGen
      have h1 : |∑ m ∈ Finset.Icc 1 n, (if m ≤ j then oddCoeff (n - m) (j - m + 1) else 0)| ≤
          ∑ m ∈ Finset.Icc 1 n, (if m ≤ j then |oddCoeff (n - m) (j - m + 1)| else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp)
      have h2 : |∑ m ∈ Finset.Icc 1 n, (if m ≤ j then evenCoeff (n - m) (j - m) else 0)| ≤
          ∑ m ∈ Finset.Icc 1 n, (if m ≤ j then |evenCoeff (n - m) (j - m)| else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp)
      have h3 : |∑ m ∈ Finset.Icc 0 (n - 1), eig m * oddCoeff (n - m) j| ≤
          ∑ m ∈ Finset.Icc 0 (n - 1), |eig m| * |oddCoeff (n - m) j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ abs_mul _ _)
      linarith [abs_sub
        (∑ m ∈ Finset.Icc 1 n, if m ≤ j then oddCoeff (n - m) (j - m + 1) else 0)
        (∑ m ∈ Finset.Icc 1 n, if m ≤ j then evenCoeff (n - m) (j - m) else 0),
        abs_sub ((∑ m ∈ Finset.Icc 1 n, if m ≤ j then oddCoeff (n - m) (j - m + 1) else 0) -
          ∑ m ∈ Finset.Icc 1 n, if m ≤ j then evenCoeff (n - m) (j - m) else 0)
        (∑ m ∈ Finset.Icc 0 (n - 1), eig m * oddCoeff (n - m) j)]
    have ho1 :
        ∑ j ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 1 n,
          ((j - 1).factorial : ℝ) * (if m ≤ j then |oddCoeff (n - m) (j - m + 1)| else 0) ≤
        ((n - 1).factorial : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 1), ∑ s ∈ Finset.Icc 0 (n - 1 - m),
          rwCoCap (n - m) * (((m + s - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * ((n - 1).factorial : ℝ)) := by
      rw [Finset.sum_comm, show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega)]
      have hmn : ∑ j ∈ Finset.Icc 1 (n - 1),
          ((j - 1).factorial : ℝ) * (if n ≤ j then |oddCoeff (n - n) (j - n + 1)| else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show ¬ n ≤ j by omega]
      rw [hmn, zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
      have hsub : ∑ j ∈ Finset.Icc 1 (n - 1),
          ((j - 1).factorial : ℝ) * (if m ≤ j then |oddCoeff (n - m) (j - m + 1)| else 0) =
        ∑ s ∈ Finset.Icc 0 (n - 1 - m),
          (((m + s - 1).factorial : ℝ) * |oddCoeff (n - m) (s + 1)|) := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc m (n - 1))
          (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
          (fun j hj hjm ↦ by rw [Finset.mem_Icc] at hj hjm; simp [show ¬ m ≤ j by omega])]
        refine Finset.sum_bij (fun j _ ↦ j - m) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro s hs; rw [Finset.mem_Icc] at hs
          exact ⟨m + s, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          simp [hj.1, show j - 1 = m + (j - m) - 1 by omega]
      rw [hsub]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      have hb := hodd_div (n - m) (s + 1) (by omega) (by omega) (by omega) (by omega)
      have hs_cast : 2 * ((s + 1 : ℕ) : ℝ) - 1 = 2 * (s : ℝ) + 1 := by push_cast; ring
      rw [Nat.add_sub_cancel, hs_cast] at hb
      have hs_ne : 2 * (s : ℝ) + 1 ≠ 0 := by positivity
      have hsf_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc
        ((m + s - 1).factorial : ℝ) * |oddCoeff (n - m) (s + 1)|
          ≤ ((m + s - 1).factorial : ℝ) *
              ((rwCoCap (n - m) * ((n - m - 1).factorial : ℝ)) /
                (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((n - 1).factorial : ℝ) *
              (rwCoCap (n - m) * (((m + s - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
                (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * ((n - 1).factorial : ℝ))) := by
            field_simp [hNf_pos.ne', hs_ne, hsf_ne]
    have ho2 :
        ∑ j ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 1 n,
          ((j - 1).factorial : ℝ) * (if m ≤ j then |evenCoeff (n - m) (j - m)| else 0) ≤
        ((n - 1).factorial : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          rwCeCap (n - m) * (((m + idx - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 1).factorial : ℝ)) := by
      rw [Finset.sum_comm, show Finset.Icc 1 n = insert n (insert (n - 1) (Finset.Icc 1 (n - 2))) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
      have hmn : ∑ j ∈ Finset.Icc 1 (n - 1),
          ((j - 1).factorial : ℝ) * (if n ≤ j then |evenCoeff (n - n) (j - n)| else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show ¬ n ≤ j by omega]
      have hmn1 : ∑ j ∈ Finset.Icc 1 (n - 1),
          ((j - 1).factorial : ℝ) *
            (if n - 1 ≤ j then |evenCoeff (n - (n - 1)) (j - (n - 1))| else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        split_ifs with hle
        · have hj_eq : j = n - 1 := by omega
          subst hj_eq
          simp [show n - (n - 1) = 1 by omega, heven_z one_ne_zero]
        · ring
      rw [hmn, hmn1, zero_add, zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
      have hsub : ∑ j ∈ Finset.Icc 1 (n - 1),
          ((j - 1).factorial : ℝ) * (if m ≤ j then |evenCoeff (n - m) (j - m)| else 0) =
        ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          (((m + idx - 1).factorial : ℝ) * |evenCoeff (n - m) idx|) := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc (m + 1) (n - 1))
          (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega) ?_]
        · refine Finset.sum_bij (fun j _ ↦ j - m) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro idx hidx; rw [Finset.mem_Icc] at hidx
            exact ⟨m + idx, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro j hj; rw [Finset.mem_Icc] at hj
            simp [show m ≤ j by omega, show j - 1 = m + (j - m) - 1 by omega]
        · intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          rcases lt_or_eq_of_le (show j ≤ m by omega) with hlt | rfl
          · simp [show ¬ m ≤ j by omega]
          · simp [heven_z (by omega : n - j ≠ 0)]
      rw [hsub]
      refine Finset.sum_le_sum fun idx hidx ↦ ?_
      rw [Finset.mem_Icc] at hidx
      have hb := heven_div (n - m) idx (by omega) (by omega) hidx.1 (by omega)
      have hrat := rwRho_div_le_factorial_div (by omega : idx ≤ n - m - 1)
      have hidx_ne : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hif_ne : (idx.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hb' : |evenCoeff (n - m) idx| ≤
          (rwCeCap (n - m) * ((n - m - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ)) := by
        refine hb.trans ?_
        calc
          (rwCeCap (n - m) * rwRho (n - m - 1)) / (4 * (idx : ℝ) * rwRho idx)
            = (rwCeCap (n - m) / (4 * (idx : ℝ))) * (rwRho (n - m - 1) / rwRho idx) := by ring
          _ ≤ (rwCeCap (n - m) / (4 * (idx : ℝ))) *
                (((n - m - 1).factorial : ℝ) / (idx.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hrat (div_nonneg (rwCeCap_nonneg _) (by positivity))
          _ = (rwCeCap (n - m) * ((n - m - 1).factorial : ℝ)) /
                (4 * (idx : ℝ) * (idx.factorial : ℝ)) := by ring
      calc
        ((m + idx - 1).factorial : ℝ) * |evenCoeff (n - m) idx|
          ≤ ((m + idx - 1).factorial : ℝ) *
              ((rwCeCap (n - m) * ((n - m - 1).factorial : ℝ)) /
                (4 * (idx : ℝ) * (idx.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = ((n - 1).factorial : ℝ) *
              (rwCeCap (n - m) * (((m + idx - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
                (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 1).factorial : ℝ))) := by
            field_simp [hNf_pos.ne', hidx_ne, hif_ne]
    have ho3 :
        ∑ j ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 0 (n - 1),
          ((j - 1).factorial : ℝ) * (|eig m| * |oddCoeff (n - m) j|) ≤
        ((n - 1).factorial : ℝ) *
          ((∑ j ∈ Finset.Icc 1 (n - 1),
              rwCoCap (n - 1) / (2 * (2 * (j : ℝ) - 1) * ((n : ℝ) - 1))) +
            ∑ m ∈ Finset.Icc 2 (n - 1), ∑ j ∈ Finset.Icc 1 (n - m),
              (rwCeCap m * rwCoCap (n - m) *
                (((m - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ))) /
                (4 * (2 * (j : ℝ) - 1) * ((n - 1).factorial : ℝ))) := by
      rw [Finset.sum_comm, show Finset.Icc 0 (n - 1) = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hm0 : ∑ j ∈ Finset.Icc 1 (n - 1),
          ((j - 1).factorial : ℝ) * (|eig 0| * |oddCoeff (n - 0) j|) = 0 := by simp [heig_0]
      rw [hm0, zero_add, mul_add]
      refine add_le_add ?_ ?_
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        simp only [heig_1, abs_one, one_mul]
        have hb := hodd (n - 1) (by omega) (by omega) j (Finset.mem_Icc.mpr hj)
        have hfac : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
          push_cast; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
        have hj_pos : 0 < 2 * (2 * (j : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1; linarith
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3; linarith
        rw [show n - 1 - 1 = n - 2 by omega] at hb
        calc
          ((j - 1).factorial : ℝ) * |oddCoeff (n - 1) j|
            ≤ (rwCoCap (n - 1) * ((n - 2).factorial : ℝ)) / (2 * (2 * (j : ℝ) - 1)) := by
              rw [le_div_iff₀ hj_pos]; linarith
          _ = ((n - 1).factorial : ℝ) *
                (rwCoCap (n - 1) / (2 * (2 * (j : ℝ) - 1) * ((n : ℝ) - 1))) := by
              rw [hfac]; field_simp [hj_pos.ne', hn1_pos.ne']
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_mem := hm; rw [Finset.mem_Icc] at hm
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (n - m))
          (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
          (fun j hj hnot ↦ by
            rw [Finset.mem_Icc] at hj hnot
            simp [hodd_lt (by omega : n - m < j)])]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_pos : 0 < 2 * (2 * (j : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1; linarith
        have hb : ((j - 1).factorial : ℝ) * |oddCoeff (n - m) j| ≤
            (rwCoCap (n - m) * ((n - m - 1).factorial : ℝ)) / (2 * (2 * (j : ℝ) - 1)) := by
          rw [le_div_iff₀ hj_pos]
          have := hodd (n - m) (by omega) (by omega) j (Finset.mem_Icc.mpr hj)
          linarith
        have hmul := mul_le_mul (heig m hm_mem) hb (by positivity)
          (mul_nonneg (div_nonneg (rwCeCap_nonneg _) zero_le_two) (by positivity))
        calc
          ((j - 1).factorial : ℝ) * (|eig m| * |oddCoeff (n - m) j|)
            = |eig m| * (((j - 1).factorial : ℝ) * |oddCoeff (n - m) j|) := by ring
          _ ≤ ((rwCeCap m / 2) * ((m - 1).factorial : ℝ)) *
                ((rwCoCap (n - m) * ((n - m - 1).factorial : ℝ)) / (2 * (2 * (j : ℝ) - 1))) := hmul
          _ = ((n - 1).factorial : ℝ) *
                ((rwCeCap m * rwCoCap (n - m) *
                  (((m - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ))) /
                  (4 * (2 * (j : ℝ) - 1) * ((n - 1).factorial : ℝ))) := by
              field_simp [hNf_pos.ne', hj_pos.ne']; ring
    change _ ≤ ((n - 1).factorial : ℝ) *
      ((1 +
        (∑ m ∈ Finset.Icc 1 (n - 1), ∑ s ∈ Finset.Icc 0 (n - 1 - m),
          rwCoCap (n - m) * (((m + s - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * ((n - 1).factorial : ℝ))) +
        (∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          rwCeCap (n - m) * (((m + idx - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 1).factorial : ℝ))) +
        (∑ j ∈ Finset.Icc 1 (n - 1),
          rwCoCap (n - 1) / (2 * (2 * (j : ℝ) - 1) * ((n : ℝ) - 1))) +
        ∑ m ∈ Finset.Icc 2 (n - 1), ∑ j ∈ Finset.Icc 1 (n - m),
          (rwCeCap m * rwCoCap (n - m) * (((m - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ))) /
            (4 * (2 * (j : ℝ) - 1) * ((n - 1).factorial : ℝ))) - 1)
    linarith
  · have htri :
        ∑ j ∈ Finset.Icc 1 (n - 2), |rwRho j * rwEvenRhsGen oddCoeff evenCoeff eig n j| ≤
        (∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 1 n,
          rwRho j * (if m ≤ j + 1 then |evenCoeff (n - m) (j + 1 - m)| else 0)) +
        (∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 1 (n - 1),
          rwRho j * (if m ≤ j then |oddCoeff (n - m - 1) (j - m + 1)| else 0)) +
        ∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 0 (n - 1),
          rwRho j * (|eig m| * |evenCoeff (n - m) j|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_pos (rwRho_pos j)]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (rwRho_pos j).le
      unfold rwEvenRhsGen
      have h1 :
          |∑ m ∈ Finset.Icc 1 n, (if m ≤ j + 1 then evenCoeff (n - m) (j + 1 - m) else 0)| ≤
          ∑ m ∈ Finset.Icc 1 n, (if m ≤ j + 1 then |evenCoeff (n - m) (j + 1 - m)| else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp)
      have h2 : |∑ m ∈ Finset.Icc 1 (n - 1),
          (if m ≤ j then oddCoeff (n - m - 1) (j - m + 1) else 0)| ≤
          ∑ m ∈ Finset.Icc 1 (n - 1),
            (if m ≤ j then |oddCoeff (n - m - 1) (j - m + 1)| else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp)
      have h3 : |∑ m ∈ Finset.Icc 0 (n - 1), eig m * evenCoeff (n - m) j| ≤
          ∑ m ∈ Finset.Icc 0 (n - 1), |eig m| * |evenCoeff (n - m) j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ abs_mul _ _)
      linarith [abs_sub
        (∑ m ∈ Finset.Icc 1 n, if m ≤ j + 1 then evenCoeff (n - m) (j + 1 - m) else 0)
        (∑ m ∈ Finset.Icc 1 (n - 1), if m ≤ j then oddCoeff (n - m - 1) (j - m + 1) else 0),
        abs_sub ((∑ m ∈ Finset.Icc 1 n, if m ≤ j + 1 then evenCoeff (n - m) (j + 1 - m) else 0) -
          ∑ m ∈ Finset.Icc 1 (n - 1), if m ≤ j then oddCoeff (n - m - 1) (j - m + 1) else 0)
        (∑ m ∈ Finset.Icc 0 (n - 1), eig m * evenCoeff (n - m) j)]
    have he1 :
        ∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 1 n,
          rwRho j * (if m ≤ j + 1 then |evenCoeff (n - m) (j + 1 - m)| else 0) ≤
        rwRho (n - 1) *
          ((∑ idx ∈ Finset.Icc 1 (n - 2),
              (rwCeCap (n - 1) * 2) / (4 * (idx : ℝ) * (2 * (n : ℝ) - 3))) +
            ∑ m ∈ Finset.Icc 2 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
              rwCeCap (n - m) * (((m + idx - 2).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
                (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 2).factorial : ℝ))) := by
      rw [Finset.sum_comm, show Finset.Icc 1 n =
          insert n (insert (n - 1) (insert 1 (Finset.Icc 2 (n - 2)))) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp)]
      have hmn : ∑ j ∈ Finset.Icc 1 (n - 2),
          rwRho j * (if n ≤ j + 1 then |evenCoeff (n - n) (j + 1 - n)| else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show ¬ n ≤ j + 1 by omega]
      have hmn1 : ∑ j ∈ Finset.Icc 1 (n - 2),
          rwRho j *
            (if n - 1 ≤ j + 1 then |evenCoeff (n - (n - 1)) (j + 1 - (n - 1))| else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        split_ifs with hle
        · have hj_eq : j = n - 2 := by omega
          subst hj_eq
          simp [show n - (n - 1) = 1 by omega, show n - 2 + 1 - (n - 1) = 0 by omega,
            heven_z one_ne_zero]
        · ring
      rw [hmn, hmn1, zero_add, zero_add, mul_add]
      refine add_le_add ?_ ?_
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_Icc] at hidx
        simp only [show 1 ≤ idx + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hb := heven_div (n - 1) idx (by omega) (by omega) hidx.1 (by omega)
        rw [show n - 1 - 1 = n - 2 by omega] at hb
        have hr := rwRho_pred_div_rwRho (by omega : 2 ≤ n)
        have hidx_ne : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr_ne : rwRho idx ≠ 0 := (rwRho_pos idx).ne'
        calc
          rwRho idx * |evenCoeff (n - 1) idx|
            ≤ rwRho idx * ((rwCeCap (n - 1) * rwRho (n - 2)) / (4 * (idx : ℝ) * rwRho idx)) :=
              mul_le_mul_of_nonneg_left hb (rwRho_pos idx).le
          _ = rwRho (n - 1) *
                ((rwCeCap (n - 1) / (4 * (idx : ℝ))) * (rwRho (n - 2) / rwRho (n - 1))) := by
              field_simp [hidx_ne, hr_ne, hrho_pos.ne']
          _ = rwRho (n - 1) * ((rwCeCap (n - 1) * 2) / (4 * (idx : ℝ) * (2 * (n : ℝ) - 3))) := by
              have h2n3_ne : 2 * (n : ℝ) - 3 ≠ 0 := by
                have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3; linarith
              rw [hr]; field_simp [hidx_ne, h2n3_ne]
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
        have hsub : ∑ j ∈ Finset.Icc 1 (n - 2),
            rwRho j * (if m ≤ j + 1 then |evenCoeff (n - m) (j + 1 - m)| else 0) =
          ∑ idx ∈ Finset.Icc 1 (n - 1 - m), rwRho (m + idx - 1) * |evenCoeff (n - m) idx| := by
          rw [← Finset.sum_subset (s₁ := Finset.Icc m (n - 2))
            (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega) ?_]
          · refine Finset.sum_bij (fun j _ ↦ j + 1 - m) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro idx hidx; rw [Finset.mem_Icc] at hidx
              exact ⟨m + idx - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro j hj; rw [Finset.mem_Icc] at hj
              simp [show m ≤ j + 1 by omega]
          · intro j hj hnot
            rw [Finset.mem_Icc] at hj hnot
            rcases lt_or_eq_of_le (show j + 1 ≤ m by omega) with hlt | heq
            · simp [show ¬ m ≤ j + 1 by omega]
            · subst heq; simp [heven_z (by omega : n - (j + 1) ≠ 0)]
        rw [hsub]
        refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_Icc] at hidx
        have hb := heven_div (n - m) idx (by omega) (by omega) hidx.1 (by omega)
        have hrat1 := rwRho_div_le_pred_factorial_div (by omega : 1 ≤ m + idx - 1)
          (by omega : m + idx - 1 ≤ n - 1)
        have hrat2 := rwRho_div_le_factorial_div (by omega : idx ≤ n - m - 1)
        rw [show m + idx - 1 - 1 = m + idx - 2 by omega, show n - 1 - 1 = n - 2 by omega] at hrat1
        have hprod := mul_le_mul hrat1 hrat2 (div_nonneg (rwRho_pos _).le (rwRho_pos _).le)
          (by positivity)
        have hidx_ne : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hri_ne : rwRho idx ≠ 0 := (rwRho_pos idx).ne'
        calc
          rwRho (m + idx - 1) * |evenCoeff (n - m) idx|
            ≤ rwRho (m + idx - 1) *
                ((rwCeCap (n - m) * rwRho (n - m - 1)) / (4 * (idx : ℝ) * rwRho idx)) :=
              mul_le_mul_of_nonneg_left hb (rwRho_pos _).le
          _ = rwRho (n - 1) * (rwCeCap (n - m) / (4 * (idx : ℝ))) *
                ((rwRho (m + idx - 1) / rwRho (n - 1)) * (rwRho (n - m - 1) / rwRho idx)) := by
              field_simp [hrho_pos.ne', hidx_ne, hri_ne]
          _ ≤ rwRho (n - 1) * (rwCeCap (n - m) / (4 * (idx : ℝ))) *
                ((((m + idx - 2).factorial : ℝ) / ((n - 2).factorial : ℝ)) *
                  (((n - m - 1).factorial : ℝ) / (idx.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod
                (mul_nonneg hrho_pos.le (div_nonneg (rwCeCap_nonneg _) (by positivity)))
          _ = rwRho (n - 1) *
                (rwCeCap (n - m) *
                  (((m + idx - 2).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
                  (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 2).factorial : ℝ))) := by ring
    have he2 :
        ∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 1 (n - 1),
          rwRho j * (if m ≤ j then |oddCoeff (n - m - 1) (j - m + 1)| else 0) ≤
        rwRho (n - 1) * ∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          rwCoCap (n - m - 1) * (((m + idx - 2).factorial : ℝ) * ((n - m - 2).factorial : ℝ)) /
            (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) * ((n - 2).factorial : ℝ)) := by
      rw [Finset.sum_comm, show Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega)]
      have hmn1 : ∑ j ∈ Finset.Icc 1 (n - 2),
          rwRho j *
            (if n - 1 ≤ j then |oddCoeff (n - (n - 1) - 1) (j - (n - 1) + 1)| else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show ¬ n - 1 ≤ j by omega]
      rw [hmn1, zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
      have hsub : ∑ j ∈ Finset.Icc 1 (n - 2),
          rwRho j * (if m ≤ j then |oddCoeff (n - m - 1) (j - m + 1)| else 0) =
        ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          rwRho (m + idx - 1) * |oddCoeff (n - m - 1) idx| := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc m (n - 2))
          (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
          (fun j hj hnot ↦ by rw [Finset.mem_Icc] at hj hnot; simp [show ¬ m ≤ j by omega])]
        refine Finset.sum_bij (fun j _ ↦ j - m + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro idx hidx; rw [Finset.mem_Icc] at hidx
          exact ⟨m + idx - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          simp [hj.1, show m + (j - m + 1) - 1 = j by omega]
      rw [hsub]
      refine Finset.sum_le_sum fun idx hidx ↦ ?_
      rw [Finset.mem_Icc] at hidx
      have hb := hodd_div (n - m - 1) idx (by omega) (by omega) hidx.1 (by omega)
      rw [show n - m - 1 - 1 = n - m - 2 by omega] at hb
      have hrat := rwRho_div_le_pred_factorial_div (by omega : 1 ≤ m + idx - 1)
        (by omega : m + idx - 1 ≤ n - 1)
      rw [show m + idx - 1 - 1 = m + idx - 2 by omega, show n - 1 - 1 = n - 2 by omega] at hrat
      have hidx_pos : 0 < 2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) := by
        have : (1 : ℝ) ≤ (idx : ℝ) := Nat.one_le_cast.mpr hidx.1
        exact mul_pos (by linarith) (by positivity)
      calc
        rwRho (m + idx - 1) * |oddCoeff (n - m - 1) idx|
          ≤ rwRho (m + idx - 1) *
              ((rwCoCap (n - m - 1) * ((n - m - 2).factorial : ℝ)) /
                (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hb (rwRho_pos _).le
        _ = rwRho (n - 1) *
              ((rwCoCap (n - m - 1) * ((n - m - 2).factorial : ℝ)) /
                (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ))) *
              (rwRho (m + idx - 1) / rwRho (n - 1)) := by
            field_simp [hrho_pos.ne', hidx_pos.ne']
        _ ≤ rwRho (n - 1) *
              ((rwCoCap (n - m - 1) * ((n - m - 2).factorial : ℝ)) /
                (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ))) *
              (((m + idx - 2).factorial : ℝ) / ((n - 2).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hrat
              (mul_nonneg hrho_pos.le
                (div_nonneg (mul_nonneg (rwCoCap_nonneg _) (by positivity)) hidx_pos.le))
        _ = rwRho (n - 1) *
              (rwCoCap (n - m - 1) *
                (((m + idx - 2).factorial : ℝ) * ((n - m - 2).factorial : ℝ)) /
                (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) *
                  ((n - 2).factorial : ℝ))) := by
            have hN2f_ne : ((n - 2).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hidx_pos.ne', hN2f_ne]
    have he3 :
        ∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 0 (n - 1),
          rwRho j * (|eig m| * |evenCoeff (n - m) j|) ≤
        rwRho (n - 1) *
          ((∑ j ∈ Finset.Icc 1 (n - 2),
              (rwCeCap (n - 1) * 2) / (4 * (j : ℝ) * (2 * (n : ℝ) - 3))) +
            ∑ m ∈ Finset.Icc 2 (n - 2), ∑ j ∈ Finset.Icc 1 (n - 1 - m),
              (rwCeCap m * rwCeCap (n - m) *
                (((m - 1).factorial : ℝ) * ((n - m - 2).factorial : ℝ))) /
                (8 * (j : ℝ) * ((n - 2).factorial : ℝ))) := by
      rw [Finset.sum_comm, show Finset.Icc 0 (n - 1) =
          insert 0 (insert (n - 1) (insert 1 (Finset.Icc 2 (n - 2)))) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp)]
      have hm0 : ∑ j ∈ Finset.Icc 1 (n - 2),
          rwRho j * (|eig 0| * |evenCoeff (n - 0) j|) = 0 := by simp [heig_0]
      have hmn1 : ∑ j ∈ Finset.Icc 1 (n - 2),
          rwRho j * (|eig (n - 1)| * |evenCoeff (n - (n - 1)) j|) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        simp [show n - (n - 1) = 1 by omega, heven_le le_rfl hj.1]
      rw [hm0, hmn1, zero_add, zero_add, mul_add]
      refine add_le_add ?_ ?_
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        simp only [heig_1, abs_one, one_mul]
        have hb := heven_div (n - 1) j (by omega) (by omega) hj.1 (by omega)
        rw [show n - 1 - 1 = n - 2 by omega] at hb
        have hr := rwRho_pred_div_rwRho (by omega : 2 ≤ n)
        have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrj_ne : rwRho j ≠ 0 := (rwRho_pos j).ne'
        calc
          rwRho j * |evenCoeff (n - 1) j|
            ≤ rwRho j * ((rwCeCap (n - 1) * rwRho (n - 2)) / (4 * (j : ℝ) * rwRho j)) :=
              mul_le_mul_of_nonneg_left hb (rwRho_pos j).le
          _ = rwRho (n - 1) *
                ((rwCeCap (n - 1) / (4 * (j : ℝ))) * (rwRho (n - 2) / rwRho (n - 1))) := by
              field_simp [hj_ne, hrj_ne, hrho_pos.ne']
          _ = rwRho (n - 1) * ((rwCeCap (n - 1) * 2) / (4 * (j : ℝ) * (2 * (n : ℝ) - 3))) := by
              have h2n3_ne : 2 * (n : ℝ) - 3 ≠ 0 := by
                have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3; linarith
              rw [hr]; field_simp [hj_ne, h2n3_ne]
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
        rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (n - 1 - m))
          (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
          (fun j hj hnot ↦ by
            rw [Finset.mem_Icc] at hj hnot
            simp [heven_le (by omega : 1 ≤ n - m) (by omega : n - m ≤ j)])]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hb := heven_div (n - m) j (by omega) (by omega) hj.1 (by omega)
        have heig_m := heig m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
        have hrat := rwRho_div_le_pred_factorial_div (by omega : 1 ≤ n - m - 1)
          (by omega : n - m - 1 ≤ n - 1)
        rw [show n - m - 1 - 1 = n - m - 2 by omega, show n - 1 - 1 = n - 2 by omega] at hrat
        have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrj_ne : rwRho j ≠ 0 := (rwRho_pos j).ne'
        have hmul1 : rwRho j * |evenCoeff (n - m) j| ≤
            (rwCeCap (n - m) * rwRho (n - m - 1)) / (4 * (j : ℝ)) := by
          calc
            rwRho j * |evenCoeff (n - m) j|
              ≤ rwRho j * ((rwCeCap (n - m) * rwRho (n - m - 1)) / (4 * (j : ℝ) * rwRho j)) :=
                mul_le_mul_of_nonneg_left hb (rwRho_pos j).le
            _ = (rwCeCap (n - m) * rwRho (n - m - 1)) / (4 * (j : ℝ)) := by
                field_simp [hj_ne, hrj_ne]
        have hmul2 := mul_le_mul heig_m hmul1 (mul_nonneg (rwRho_pos j).le (abs_nonneg _))
          (mul_nonneg (div_nonneg (rwCeCap_nonneg _) zero_le_two) (by positivity))
        have hN2f_ne : ((n - 2).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        calc
          rwRho j * (|eig m| * |evenCoeff (n - m) j|)
            = |eig m| * (rwRho j * |evenCoeff (n - m) j|) := by ring
          _ ≤ ((rwCeCap m / 2) * ((m - 1).factorial : ℝ)) *
                ((rwCeCap (n - m) * rwRho (n - m - 1)) / (4 * (j : ℝ))) := hmul2
          _ = rwRho (n - 1) *
                ((rwCeCap m * rwCeCap (n - m) * ((m - 1).factorial : ℝ)) / (8 * (j : ℝ))) *
                (rwRho (n - m - 1) / rwRho (n - 1)) := by
              field_simp [hrho_pos.ne', hj_ne]; ring
          _ ≤ rwRho (n - 1) *
                ((rwCeCap m * rwCeCap (n - m) * ((m - 1).factorial : ℝ)) / (8 * (j : ℝ))) *
                (((n - m - 2).factorial : ℝ) / ((n - 2).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hrat
                (mul_nonneg hrho_pos.le
                  (div_nonneg (mul_nonneg (mul_nonneg (rwCeCap_nonneg _) (rwCeCap_nonneg _))
                    (by positivity)) (by positivity)))
          _ = rwRho (n - 1) *
                ((rwCeCap m * rwCeCap (n - m) *
                  (((m - 1).factorial : ℝ) * ((n - m - 2).factorial : ℝ))) /
                  (8 * (j : ℝ) * ((n - 2).factorial : ℝ))) := by
              field_simp [hj_ne, hN2f_ne]
    change _ ≤ rwRho (n - 1) *
      ((∑ idx ∈ Finset.Icc 1 (n - 2),
          (rwCeCap (n - 1) * 2) / (4 * (idx : ℝ) * (2 * (n : ℝ) - 3))) +
        (∑ m ∈ Finset.Icc 2 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          rwCeCap (n - m) * (((m + idx - 2).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 2).factorial : ℝ))) +
        (∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          rwCoCap (n - m - 1) * (((m + idx - 2).factorial : ℝ) * ((n - m - 2).factorial : ℝ)) /
            (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) * ((n - 2).factorial : ℝ))) +
        (∑ j ∈ Finset.Icc 1 (n - 2),
          (rwCeCap (n - 1) * 2) / (4 * (j : ℝ) * (2 * (n : ℝ) - 3))) +
        ∑ m ∈ Finset.Icc 2 (n - 2), ∑ j ∈ Finset.Icc 1 (n - 1 - m),
          (rwCeCap m * rwCeCap (n - m) * (((m - 1).factorial : ℝ) * ((n - m - 2).factorial : ℝ))) /
            (8 * (j : ℝ) * ((n - 2).factorial : ℝ)))
    linarith

end Papers.arxiv_2509_14763
