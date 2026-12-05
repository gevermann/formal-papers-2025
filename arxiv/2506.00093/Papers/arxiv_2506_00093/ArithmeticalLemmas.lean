module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a Family of Nested
   Recurrences and Their Arithmetical Solutions", arXiv:2506.00093 (2025-05-30),
   https://arxiv.org/abs/2506.00093. Original paper copyright (c) 2025 Benoit Cloitre, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2506_00093.Solution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetical Lemmas and Key Identity for $h$ and $a_{\mathrm{sol}}$

This module formalizes Sections 4 and 5 of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`):

- Monotonicity of $a_{\mathrm{sol}}(n)$ and its iterates $a_{\mathrm{sol}}^{(j)}(n)$ for
  $n \ge 1$ (`aSol_mono`, `iterate_aSol_mono`).
- Boundary behavior at right block endpoints $T_{k+1}^{\star} - 1$ (Property $P1_{\star}$) and
  left block endpoints $T_k^{\star}$ (Property $P2_{\star}$).
- The Key Identity $h(n + 1) - 1 = h(a_{\mathrm{sol}}^{(m)}(n))$ for $m \ge 1$ and $n \ge 1$
  (`key_identity`), proved without circularity on interior indices $T_k^{\star} \le n <
  T_{k+1}^{\star} - 1$ by tracking whether any intermediate iterate drops below $T_k^{\star}$.

## Main declarations

- `Arxiv250600093.aSol_le_succ`, `Arxiv250600093.aSol_le_of_le`, `Arxiv250600093.aSol_mono`,
  `Arxiv250600093.iterate_aSol_le_of_le`, `Arxiv250600093.iterate_aSol_mono`
- `Arxiv250600093.hSeq_iterate_aSol_tStar_succ_sub_one`,
  `Arxiv250600093.iterate_aSol_tStar_succ_sub_one`
- `Arxiv250600093.hSeq_iterate_aSol_tStar`, `Arxiv250600093.iterate_aSol_tStar`
- `Arxiv250600093.key_identity`, `Arxiv250600093.hSeq_succ_eq_hSeq_iterate_add_one`

## Source correspondence

- `nested_V4.tex`:
  - Section 4:
    - `\label{lem:mono_shifted}`: `aSol_le_of_le`, `aSol_mono`, `iterate_aSol_le_of_le`,
      `iterate_aSol_mono`.
    - `\label{lem:P_shifted}` (Property $P1_{\star}$):
      `hSeq_iterate_aSol_tStar_succ_sub_one`, `iterate_aSol_tStar_succ_sub_one`.
    - `\label{lem:P_shifted}` (Property $P2_{\star}$):
      `hSeq_iterate_aSol_tStar`, `iterate_aSol_tStar`.
  - Section 5:
    - `\label{eq:key_identity_shifted}`,
      `\label{case:key_identity_internal}`: `key_identity`, `hSeq_succ_eq_hSeq_iterate_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv250600093

section Monotonicity

/-- Single-step monotonicity: $a_{\mathrm{sol}}(n) \le a_{\mathrm{sol}}(n + 1)$ for $n \ge 1$. -/
theorem aSol_le_succ {m n : ℕ} (hn : 1 ≤ n) : aSol m n ≤ aSol m (n + 1) := by
  rw [aSol_def, aSol_def]
  have hlt := hSeq_lt (m := m) hn
  have hstep := hSeq_succ_le (m := m) hn
  omega

/-- Monotonicity of $a_{\mathrm{sol}}$ on $\{n \mid 1 \le n\}$. -/
theorem aSol_le_of_le {m n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    aSol m n₁ ≤ aSol m n₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ n₁ + d := by omega
    exact le_trans (ih (by omega)) (aSol_le_succ h1)

/-- `MonotoneOn` form of `aSol_le_of_le`. -/
theorem aSol_mono (m : ℕ) : MonotoneOn (aSol m) {n : ℕ | 1 ≤ n} :=
  fun _ hn₁ _ _ hle ↦ aSol_le_of_le hn₁ hle

/-- Iterated monotonicity: $a_{\mathrm{sol}}^{(j)}(n_1) \le a_{\mathrm{sol}}^{(j)}(n_2)$
for $1 \le n_1 \le n_2$. -/
theorem iterate_aSol_le_of_le (m j : ℕ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    (aSol m)^[j] n₁ ≤ (aSol m)^[j] n₂ := by
  induction j with
  | zero => simpa using hle
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact aSol_le_of_le (one_le_iterate_aSol m j hn₁) ih

/-- `MonotoneOn` form of `iterate_aSol_le_of_le`. -/
theorem iterate_aSol_mono (m j : ℕ) : MonotoneOn (aSol m)^[j] {n : ℕ | 1 ≤ n} :=
  fun _ hn₁ _ _ hle ↦ iterate_aSol_le_of_le m j hn₁ hle

end Monotonicity

section BoundaryBehavior

private lemma iterate_aSol_tStar_succ_sub_one_aux {m k j : ℕ} (hj : j ≤ m) :
    (aSol m)^[j] (tStar m (k + 1) - 1) = tStar m k + (m - j) * k ∧
      hSeq m ((aSol m)^[j] (tStar m (k + 1) - 1)) = k := by
  induction j with
  | zero =>
    have h2 := hSeq_tStar_succ_sub_one m k
    rw [Function.iterate_zero, id_eq, Nat.sub_zero]
    refine ⟨?_, h2⟩
    rw [tStar_succ]
    omega
  | succ j ih =>
    obtain ⟨ih_eq, ih_h⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', aSol_def, ih_h, ih_eq]
    have hstep : tStar m k + (m - j) * k - k = tStar m k + (m - (j + 1)) * k := by
      have hmj : 1 ≤ m - j := by omega
      have hmul : (m - j) * k = (m - (j + 1) + 1) * k := by
        congr 1
        omega
      rw [hmul, add_mul, one_mul]
      omega
    rw [hstep]
    have h1 : 1 ≤ tStar m k + (m - (j + 1)) * k :=
      le_trans (one_le_tStar m k) (Nat.le_add_right _ _)
    have hlt : tStar m k + (m - (j + 1)) * k < tStar m (k + 1) := by
      rw [tStar_succ]
      have hle_mul : (m - (j + 1)) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
      omega
    exact ⟨rfl, (hSeq_eq_iff h1).2 ⟨Nat.le_add_right _ _, hlt⟩⟩

/-- Property $P1_{\star}$ (part 1): for $m \ge 0$, $k \ge 0$, and $0 \le j \le m$,
$h(a_{\mathrm{sol}}^{(j)}(T_{k+1}^{\star} - 1)) = k$. -/
theorem hSeq_iterate_aSol_tStar_succ_sub_one {m k j : ℕ} (hj : j ≤ m) :
    hSeq m ((aSol m)^[j] (tStar m (k + 1) - 1)) = k :=
  (iterate_aSol_tStar_succ_sub_one_aux hj).2

/-- Property $P1_{\star}$ (part 2): for $m \ge 0$ and $k \ge 0$,
$a_{\mathrm{sol}}^{(m)}(T_{k+1}^{\star} - 1) = T_k^{\star}$. -/
theorem iterate_aSol_tStar_succ_sub_one (m k : ℕ) :
    (aSol m)^[m] (tStar m (k + 1) - 1) = tStar m k := by
  have h := (iterate_aSol_tStar_succ_sub_one_aux (m := m) (k := k) le_rfl).1
  rw [Nat.sub_self, zero_mul, add_zero] at h
  exact h

private lemma iterate_aSol_tStar_aux {m k j : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hj : j ≤ m) :
    (aSol m)^[j] (tStar m k) = tStar m (k - 1) + (m - j) * (k - 1) ∧
      hSeq m ((aSol m)^[j] (tStar m k)) = k - 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with hj_eq | hj_gt
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [Function.iterate_one, aSol_def, hSeq_tStar]
      have heq : tStar m (k' + 1) - (k' + 1) = tStar m k' + (m - 1) * k' := by
        rw [tStar_succ]
        have hmul : m * k' = ((m - 1) + 1) * k' := by
          congr 1
          omega
        rw [hmul, add_mul, one_mul]
        omega
      rw [heq]
      have h1 : 1 ≤ tStar m k' + (m - 1) * k' :=
        le_trans (one_le_tStar m k') (Nat.le_add_right _ _)
      have hlt : tStar m k' + (m - 1) * k' < tStar m (k' + 1) := by
        rw [tStar_succ]
        have hle_mul : (m - 1) * k' ≤ m * k' := Nat.mul_le_mul_right k' (by omega)
        omega
      exact ⟨rfl, (hSeq_eq_iff h1).2 ⟨Nat.le_add_right _ _, hlt⟩⟩
    · obtain ⟨ih_eq, ih_h⟩ := ih (by omega) (by omega)
      rw [Function.iterate_succ_apply', aSol_def, ih_h, ih_eq]
      have hstep : tStar m k' + (m - j) * k' - k' = tStar m k' + (m - (j + 1)) * k' := by
        have hmj : 1 ≤ m - j := by omega
        have hmul : (m - j) * k' = (m - (j + 1) + 1) * k' := by
          congr 1
          omega
        rw [hmul, add_mul, one_mul]
        omega
      rw [hstep]
      have h1 : 1 ≤ tStar m k' + (m - (j + 1)) * k' :=
        le_trans (one_le_tStar m k') (Nat.le_add_right _ _)
      have hlt : tStar m k' + (m - (j + 1)) * k' < tStar m (k' + 1) := by
        rw [tStar_succ]
        have hle_mul : (m - (j + 1)) * k' ≤ m * k' := Nat.mul_le_mul_right k' (by omega)
        omega
      exact ⟨rfl, (hSeq_eq_iff h1).2 ⟨Nat.le_add_right _ _, hlt⟩⟩

/-- Property $P2_{\star}$ (part 1): for $m \ge 1$, $k \ge 1$, and $1 \le j \le m$,
$h(a_{\mathrm{sol}}^{(j)}(T_k^{\star})) = k - 1$. -/
theorem hSeq_iterate_aSol_tStar {m k j : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hj : j ≤ m) :
    hSeq m ((aSol m)^[j] (tStar m k)) = k - 1 :=
  (iterate_aSol_tStar_aux hm hk hj1 hj).2

/-- Property $P2_{\star}$ (part 2): for $m \ge 1$ and $k \ge 1$,
$a_{\mathrm{sol}}^{(m)}(T_k^{\star}) = T_{k-1}^{\star}$. -/
theorem iterate_aSol_tStar {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (aSol m)^[m] (tStar m k) = tStar m (k - 1) := by
  have h := (iterate_aSol_tStar_aux (m := m) (k := k) hm hk hm le_rfl).1
  rw [Nat.sub_self, zero_mul, add_zero] at h
  exact h

end BoundaryBehavior

section KeyIdentity

private lemma iterate_aSol_lt_tStar_of_lt {m n k : ℕ}
    (hlo : tStar m k ≤ n) (hhi : n < tStar m (k + 1) - 1) :
    (aSol m)^[m] n < tStar m k := by
  have hn1 : 1 ≤ n := le_trans (one_le_tStar m k) hlo
  by_cases hdrop : ∃ j < m, (aSol m)^[j] n < tStar m k
  · obtain ⟨j, hj, hlt⟩ := hdrop
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hj)
    have hm_eq : d + j = m := by omega
    have hit : (aSol m)^[m] n = (aSol m)^[d] ((aSol m)^[j] n) := by
      rw [← Function.iterate_add_apply, hm_eq]
    rw [hit]
    exact lt_of_le_of_lt (iterate_aSol_le m d _) hlt
  · push Not at hdrop
    have hall : ∀ j ≤ m, (aSol m)^[j] n + j * k = n := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < m := by omega
        have hge : tStar m k ≤ (aSol m)^[j] n := hdrop j hj_lt
        have hle_right : (aSol m)^[j] n ≤ (aSol m)^[j] (tStar m (k + 1) - 1) :=
          iterate_aSol_le_of_le m j hn1 (by omega)
        have hlt_right : (aSol m)^[j] n < tStar m (k + 1) := by
          have hj1 : 1 ≤ (aSol m)^[j] (tStar m (k + 1) - 1) :=
            one_le_iterate_aSol m j (by have := one_le_tStar m k; omega)
          have hh := hSeq_iterate_aSol_tStar_succ_sub_one (m := m) (k := k) (j := j) (by omega)
          have hup := lt_tStar_hSeq_succ (m := m) hj1
          rw [hh] at hup
          exact lt_of_le_of_lt hle_right hup
        have hh_j : hSeq m ((aSol m)^[j] n) = k :=
          (hSeq_eq_iff (le_trans (one_le_tStar m k) hge)).2 ⟨hge, hlt_right⟩
        rw [Function.iterate_succ_apply', aSol_def, hh_j]
        have hih := ih (by omega)
        have hk_le : k ≤ (aSol m)^[j] n := le_trans (le_trans (by omega) (succ_le_tStar m k)) hge
        calc (aSol m)^[j] n - k + (j + 1) * k
            = (aSol m)^[j] n - k + (j * k + k) := by ring_nf
          _ = (aSol m)^[j] n + j * k := by omega
          _ = n := hih
    have hm_eq := hall m le_rfl
    have hstar_eq : tStar m (k + 1) - 1 = tStar m k + m * k := by
      rw [tStar_succ]
      omega
    omega

/-- The Key Identity: for $m \ge 1$ and $n \ge 1$, $h(n + 1) - 1 = h(a_{\mathrm{sol}}^{(m)}(n))$. -/
theorem key_identity {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    hSeq m (n + 1) - 1 = hSeq m ((aSol m)^[m] n) := by
  set k : ℕ := hSeq m n
  have hlo : tStar m k ≤ n := tStar_hSeq_le hn
  have hhi : n < tStar m (k + 1) := lt_tStar_hSeq_succ hn
  have hhi_le : n ≤ tStar m (k + 1) - 1 := by omega
  rcases eq_or_lt_of_le hhi_le with hboundary | hinterior
  · have hsucc : n + 1 = tStar m (k + 1) := by
      have := one_le_tStar m (k + 1)
      omega
    rw [hsucc, hSeq_tStar, hboundary, iterate_aSol_tStar_succ_sub_one m k, hSeq_tStar]
    omega
  · have hk1 : 1 ≤ k := by
      by_contra hk0
      have hz : k = 0 := by omega
      rw [hz, zero_add, tStar_one] at hinterior
      omega
    have hsucc : hSeq m (n + 1) = k :=
      (hSeq_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    have hlow : tStar m (k - 1) ≤ (aSol m)^[m] n := by
      rw [← iterate_aSol_tStar hm hk1]
      exact iterate_aSol_le_of_le m m (one_le_tStar m k) hlo
    have hup : (aSol m)^[m] n < tStar m k :=
      iterate_aSol_lt_tStar_of_lt hlo hinterior
    have hit1 : 1 ≤ (aSol m)^[m] n := one_le_iterate_aSol m m hn
    have hkm1 : k - 1 + 1 = k := by omega
    have hrhs : hSeq m ((aSol m)^[m] n) = k - 1 :=
      (hSeq_eq_iff hit1).2 ⟨hlow, by rw [hkm1]; exact hup⟩
    rw [hsucc, hrhs]

/-- Additive form of the Key Identity: $h(n + 1) = h(a_{\mathrm{sol}}^{(m)}(n)) + 1$ for
$m \ge 1$ and $n \ge 1$. -/
theorem hSeq_succ_eq_hSeq_iterate_add_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    hSeq m (n + 1) = hSeq m ((aSol m)^[m] n) + 1 := by
  have h1 := one_le_hSeq_succ (m := m) hn
  have hkey := key_identity hm hn
  omega

end KeyIdentity

end Arxiv250600093
