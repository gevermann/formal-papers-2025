/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Gao, "Some results related to
   Macaulay's Theorem about Hilbert functions and applications", arXiv:2512.21590,
   https://arxiv.org/abs/2512.21590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_21590/README.md.
-/

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayLower

/-!
# Macaulay Shift Operators and Complementary Binomial Identities

This module develops the two-parameter integer-shifted Macaulay binomial operators $A_{(n)}|_s^t$
and their combinatorial identities from Yun Gao, *Some results related to Macaulay's Theorem about
Hilbert functions and applications* (`arXiv:2512.21590`, CC0 1.0):

1. **Integer-indexed binomial coefficients (`intBinom`)**:
   binomial coefficient $\binom{u}{v}$ extended to integer indices $(u, v) \in \mathbb{Z}^2$ by
   vanishing when $v < 0$ or $u < v$, together with Pascal's identity and left monotonicity.
2. **Macaulay shift operator (`macaulayShift`)**:
   the operator $A_{(n)}|_s^t = \sum_{j = \delta}^n \binom{a_j + t}{j + s}$ summing shifted
   binomial coefficients over the active entries $a_i \ge i + 1$ of the $n$-cascade of $A$ (with
   $0_{(n)}|_s^t = 0$), unifying `Nat.macaulayUpper`, `Nat.macaulayLowerGreen`, and
   `Nat.macaulayShadow`, with top-term Pascal decompositions.
3. **Active $n$-th Macaulay representation (`existsUnique_macaulayActiveRep`)**:
   partition of any strictly increasing `Fin n → ℕ` tuple into an inactive identity prefix and an
   active upper interval, unique representation $A = \sum_{j = \delta}^n \binom{a_j}{j}$ for
   $n \ge 1$ and $A \ge 1$, and evaluation of $A_{(n)}|_s^t$ on any active representation.
4. **Shift composition, diagonal compatibility, and complementary binomial identity**:
   composition identities $A_{(m)}|_0^t |_0^1 = A_{(m)}|_0^{t + 1}$ and
   $(A_{(m)}|_0^1)_{(m)}|_0^{-1} = A$, diagonal upper-operator shift
   $(B_{(d)}|_s^s)^{\langle d + s \rangle} = B_{(d)}|_{s + 1}^{s + 1}$, and the Gao--Ng
   complementary binomial identity $A_{(m)}|_0^s + B_{(d)}|_s^s = \binom{m + d + s}{d + s}$
   whenever $A + B = \binom{m + d}{d}$.
5. **Monotonicity, small-rank evaluation, and lower-shift inequalities**:
   monotonicity of $A \mapsto A_{(m)}|_0^t$ ($t \in \mathbb{N}$), explicit quadratic formula for
   $r_{(m)}|_0^1$ when $r \le m$, the difference inequality
   $m_{(n)}|_{-1}^{l - 1} \le m_{(n)}|_0^l - m$, and monotonicity of $m \mapsto m_{(n)}|_{-1}^k$
   for arbitrary $k \in \mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2512_21590.intBinom`, `intBinom_def`, `intBinom_natCast`,
  `intBinom_eq_zero_of_neg_right`, `intBinom_eq_zero_of_lt`, `intBinom_zero_right`,
  `intBinom_self`, `intBinom_add_one_add_one`, `intBinom_mono_left`
* `Papers.arxiv_2512_21590.macaulayShift`, `macaulayShift_def`, `macaulayShift_zero_left`,
  `macaulayShift_zero_right`, `macaulayShift_self`, `macaulayShift_one_one`,
  `macaulayShift_zero_neg_one`, `macaulayShift_neg_one_zero`, `macaulayShift_mono_top`,
  `macaulayShift_choose_add`, `macaulayShift_choose`
* `Papers.arxiv_2512_21590.strictMono_eq_val_of_lt_succ`, `strictMono_lt_succ_of_le`,
  `strictMono_exists_active_interval`, `existsUnique_macaulayActiveRep`,
  `macaulayShift_eq_sum_activeRep`
* `Papers.arxiv_2512_21590.macaulayShift_zero_one_comp`,
  `macaulayShift_zero_neg_one_comp_one`, `macaulayUpper_macaulayShift_diag`,
  `macaulayShift_zero_add_macaulayShift_diag`
* `Papers.arxiv_2512_21590.macaulayShift_zero_natCast_mono`,
  `self_le_macaulayShift_zero_natCast`, `macaulayShift_zero_one_of_le`,
  `two_mul_macaulayShift_zero_one_sub_of_le`
* `Papers.arxiv_2512_21590.macaulayShift_neg_one_pred_le_sub`,
  `macaulayShift_neg_one_mono`, `macaulayShift_neg_one_sub_one_le`

## Source correspondence

* Yun Gao, *Some results related to Macaulay's Theorem about Hilbert functions and applications*,
  `arXiv:2512.21590` (`https://arxiv.org/abs/2512.21590`, CC0 1.0):
  * Section 1 (Macaulay representation and shift operator $A_{(n)}|_s^t$):
    `intBinom`, `macaulayShift`, `strictMono_eq_val_of_lt_succ`,
    `strictMono_lt_succ_of_le`, `strictMono_exists_active_interval`,
    `existsUnique_macaulayActiveRep`, `macaulayShift_eq_sum_activeRep`.
  * Section 2, Lemma 2.1 and Section 5 Appendix (`\label{App}`, Lemma 5.1):
    `macaulayShift_zero_one_comp`, `macaulayUpper_macaulayShift_diag`,
    `macaulayShift_zero_add_macaulayShift_diag`, `macaulayShift_zero_neg_one_comp_one`.
  * Section 3, proof of Corollary 3.2:
    `macaulayShift_zero_natCast_mono`, `self_le_macaulayShift_zero_natCast`,
    `macaulayShift_zero_one_of_le`, `two_mul_macaulayShift_zero_one_sub_of_le`.
  * Section 4, Propositions 4.3 and 4.4:
    `macaulayShift_neg_one_pred_le_sub`, `macaulayShift_neg_one_mono`,
    `macaulayShift_neg_one_sub_one_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_21590

open Nat

/-! ### 1. Integer-indexed binomial coefficients -/

/-- Binomial coefficient $\binom{u}{v}$ extended to integer arguments `(u, v) : ℤ × ℤ`, equal to
`u.toNat.choose v.toNat` when `0 ≤ v ≤ u` and `0` otherwise. -/
@[expose] def intBinom (u v : ℤ) : ℕ :=
  if 0 ≤ v ∧ v ≤ u then u.toNat.choose v.toNat else 0

/-- Definitional expansion of `intBinom`. -/
theorem intBinom_def (u v : ℤ) :
    intBinom u v = if 0 ≤ v ∧ v ≤ u then u.toNat.choose v.toNat else 0 := by rfl

/-- On natural-number casts, `intBinom` agrees with `Nat.choose`. -/
@[simp, grind =] theorem intBinom_natCast (a b : ℕ) : intBinom a b = a.choose b := by
  rw [intBinom_def]
  by_cases h : b ≤ a
  · simp [h]
  · have hlt : a < b := by omega
    have hneg : ¬ ((b : ℤ) ≤ (a : ℤ)) := by omega
    simp [hneg, Nat.choose_eq_zero_of_lt hlt]

/-- `intBinom u v` vanishes whenever `v < 0`. -/
theorem intBinom_eq_zero_of_neg_right {u v : ℤ} (hv : v < 0) : intBinom u v = 0 := by
  have hnv : ¬ (0 ≤ v) := not_le.mpr hv
  simp [intBinom_def, hnv]

/-- `intBinom u v` vanishes whenever `u < v`. -/
theorem intBinom_eq_zero_of_lt {u v : ℤ} (h : u < v) : intBinom u v = 0 := by
  have hnu : ¬ (v ≤ u) := not_le.mpr h
  simp [intBinom_def, hnu]

/-- For `0 ≤ u`, `intBinom u 0 = 1`. -/
@[simp, grind =] theorem intBinom_zero_right {u : ℤ} (hu : 0 ≤ u) : intBinom u 0 = 1 := by
  simp [intBinom_def, hu]

/-- For `0 ≤ u`, `intBinom u u = 1`. -/
theorem intBinom_self {u : ℤ} (hu : 0 ≤ u) : intBinom u u = 1 := by
  simp [intBinom_def, hu]

/-- Pascal's identity for `intBinom` when `0 ≤ v` and `0 ≤ u`. -/
theorem intBinom_add_one_add_one {u v : ℤ} (hv : 0 ≤ v) (hu : 0 ≤ u) :
    intBinom (u + 1) (v + 1) = intBinom u v + intBinom u (v + 1) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hu
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hv
  rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by omega,
    show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by omega,
    intBinom_natCast, intBinom_natCast, intBinom_natCast, Nat.choose_succ_succ]

/-- For every fixed `v : ℤ`, `u ↦ intBinom u v` is monotone on `ℤ`. -/
theorem intBinom_mono_left (v : ℤ) : Monotone (fun u ↦ intBinom u v) := by
  intro u₁ u₂ hu
  dsimp only
  by_cases hv : v < 0
  · simp [intBinom_eq_zero_of_neg_right hv]
  · push Not at hv
    by_cases hu₁ : u₁ < v
    · rw [intBinom_eq_zero_of_lt hu₁]
      exact Nat.zero_le _
    · push Not at hu₁
      have hu₂ : v ≤ u₂ := hu₁.trans hu
      simp only [intBinom_def, hv, hu₁, hu₂, and_self, ↓reduceIte]
      exact Nat.choose_le_choose _ (Int.toNat_le_toNat hu)

/-! ### 2. Macaulay shift operator $A_{(n)}|_s^t$ -/

/-- The **Macaulay shift operator** $A_{(n)}|_s^t$, summing $\binom{a_i + t}{(i + 1) + s}$ over all
active indices `i : Fin n` (`i.val + 1 ≤ a i`) of `a = macaulayCascade n A`, with $0_{(n)}|_s^t = 0$
and $A_{(0)}|_s^t = 0$. -/
def macaulayShift (n : ℕ) (s t : ℤ) (A : ℕ) : ℕ :=
  ∑ i : Fin n,
    if i.val + 1 ≤ macaulayCascade n A i then
      intBinom ((macaulayCascade n A i : ℤ) + t) ((i.val + 1 : ℤ) + s)
    else 0

/-- Definitional expansion of `macaulayShift`. -/
theorem macaulayShift_def (n : ℕ) (s t : ℤ) (A : ℕ) :
    macaulayShift n s t A =
      ∑ i : Fin n,
        if i.val + 1 ≤ macaulayCascade n A i then
          intBinom ((macaulayCascade n A i : ℤ) + t) ((i.val + 1 : ℤ) + s)
        else 0 := by rfl

/-- At `n = 0`, `macaulayShift 0 s t A = 0`. -/
@[simp, grind =] theorem macaulayShift_zero_left (s t : ℤ) (A : ℕ) :
    macaulayShift 0 s t A = 0 := by
  simp [macaulayShift]

/-- At `A = 0`, `macaulayShift n s t 0 = 0`. -/
@[simp, grind =] theorem macaulayShift_zero_right (n : ℕ) (s t : ℤ) :
    macaulayShift n s t 0 = 0 := by
  simp [macaulayShift]

/-- For `1 ≤ n`, the unshifted operator `macaulayShift n 0 0` is the identity on `ℕ`. -/
@[simp, grind =] theorem macaulayShift_self {n : ℕ} (hn : 1 ≤ n) (A : ℕ) :
    macaulayShift n 0 0 A = A := by
  rw [macaulayShift_def]
  have hsum : (∑ i : Fin n,
      if i.val + 1 ≤ macaulayCascade n A i then
        intBinom ((macaulayCascade n A i : ℤ) + 0) ((i.val + 1 : ℤ) + 0)
      else 0) = macaulayBinomVal n (macaulayCascade n A) := by
    rw [macaulayBinomVal_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [add_zero, add_zero, show (i.val : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) by omega,
        intBinom_natCast]
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  rw [hsum, macaulayBinomVal_macaulayCascade hn A]

/-- `macaulayShift d 1 1` coincides with the Macaulay upper growth operator `macaulayUpper d`. -/
@[simp, grind =] theorem macaulayShift_one_one (d A : ℕ) :
    macaulayShift d 1 1 A = macaulayUpper d A := by
  rw [macaulayShift_def, macaulayUpper_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [show (macaulayCascade d A i : ℤ) + 1 = ((macaulayCascade d A i + 1 : ℕ) : ℤ) by omega,
      show (i.val : ℤ) + 1 + 1 = ((i.val + 2 : ℕ) : ℤ) by omega, intBinom_natCast]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- `macaulayShift n 0 (-1)` coincides with Green's lower operator `macaulayLowerGreen n`. -/
@[simp, grind =] theorem macaulayShift_zero_neg_one (n A : ℕ) :
    macaulayShift n 0 (-1) A = macaulayLowerGreen n A := by
  rw [macaulayShift_def, macaulayLowerGreen_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [add_zero,
      show (macaulayCascade n A i : ℤ) + (-1) = ((macaulayCascade n A i - 1 : ℕ) : ℤ) by omega,
      show (i.val : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) by omega, intBinom_natCast]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- `macaulayShift n (-1) 0` coincides with the Kruskal--Katona shadow operator
`macaulayShadow n`. -/
@[simp, grind =] theorem macaulayShift_neg_one_zero (n A : ℕ) :
    macaulayShift n (-1) 0 A = macaulayShadow n A := by
  rw [macaulayShift_def, macaulayShadow_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [add_zero, show (i.val : ℤ) + 1 + (-1) = (i.val : ℤ) by omega, intBinom_natCast]
  · rfl

/-- `macaulayShift n s t A` is monotone in the upper shift parameter `t : ℤ`. -/
theorem macaulayShift_mono_top (n : ℕ) (s : ℤ) {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂) (A : ℕ) :
    macaulayShift n s t₁ A ≤ macaulayShift n s t₂ A := by
  rw [macaulayShift_def, macaulayShift_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact intBinom_mono_left _ (by omega)
  · exact le_rfl

/-- Top-term Pascal decomposition for `macaulayShift`: when `1 ≤ n`, `n + 1 ≤ m`, and
`r < m.choose n`, `(m.choose (n + 1) + r)_{(n + 1)}|_s^t = intBinom (m + t) (n + 1 + s) +
r_{(n)}|_s^t`. -/
theorem macaulayShift_choose_add {n m r : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m)
    (hr : r < m.choose n) (s t : ℤ) :
    macaulayShift (n + 1) s t (m.choose (n + 1) + r) =
      intBinom ((m : ℤ) + t) ((n + 1 : ℤ) + s) + macaulayShift n s t r := by
  rw [macaulayShift_def, macaulayCascade_choose_add hn hm hr, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last, hm, ↓reduceIte]
  rw [← macaulayShift_def, add_comm]

/-- Evaluation of `macaulayShift n s t` on a single binomial coefficient `m.choose n` when `1 ≤ n`
and `n ≤ m`. -/
theorem macaulayShift_choose {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (s t : ℤ) :
    macaulayShift n s t (m.choose n) = intBinom ((m : ℤ) + t) ((n : ℤ) + s) := by
  rcases n with _ | _ | n'
  · omega
  · rw [Nat.choose_one_right, macaulayShift_def, Fin.sum_univ_one]
    simp [hm]
  · have h := macaulayShift_choose_add (n := n' + 1) (m := m) (r := 0) (by omega) hm
      (Nat.choose_pos (by omega)) s t
    rw [add_zero, macaulayShift_zero_right, add_zero] at h
    exact h

/-! ### 3. Structure and uniqueness of the active $n$-th Macaulay representation -/

private lemma strictMono_le_sub_index {n : ℕ} {b : Fin n → ℕ} (hb : StrictMono b)
    {i j : Fin n} (hij : i ≤ j) : b i + (j.val - i.val) ≤ b j := by
  induction h : j.val - i.val generalizing i with
  | zero =>
    have heq : i = j := by ext; omega
    simp [heq]
  | succ k ih =>
    let i' : Fin n := ⟨i.val + 1, by omega⟩
    have hi' : b i + 1 ≤ b i' := hb (show i < i' by simp [Fin.lt_def, i'])
    have hstep := ih (show i' ≤ j by simp [Fin.le_def, i']; omega) (by simp [i']; omega)
    omega

private lemma strictMono_val_le {n : ℕ} {b : Fin n → ℕ} (hb : StrictMono b) (i : Fin n) :
    i.val ≤ b i := by
  let z : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have h := strictMono_le_sub_index hb (show z ≤ i by simp [Fin.le_def, z])
  simp only [z] at h
  omega

/-- On any strictly increasing tuple `b : Fin n → ℕ`, every inactive index `b i < i.val + 1`
satisfies `b i = i.val`. -/
theorem strictMono_eq_val_of_lt_succ {n : ℕ} {b : Fin n → ℕ} (hb : StrictMono b)
    {i : Fin n} (hi : b i < i.val + 1) : b i = i.val := by
  have hle := strictMono_val_le hb i
  omega

/-- For any strictly increasing tuple `b : Fin n → ℕ`, the set of inactive indices
`{i : Fin n | b i < i.val + 1}` is downward closed. -/
theorem strictMono_lt_succ_of_le {n : ℕ} {b : Fin n → ℕ} (hb : StrictMono b)
    {i j : Fin n} (hij : i ≤ j) (hj : b j < j.val + 1) : b i < i.val + 1 := by
  have hsub := strictMono_le_sub_index hb hij
  have hij_val : i.val ≤ j.val := hij
  omega

/-- For any strictly increasing tuple `b : Fin n → ℕ` with at least one active index, the active
locus `{i : Fin n | i.val + 1 ≤ b i}` is an upper interval `{i : Fin n | δ - 1 ≤ i.val}` for some
`1 ≤ δ ≤ n`. -/
theorem strictMono_exists_active_interval {n : ℕ} {b : Fin n → ℕ} (hb : StrictMono b)
    (hne : ∃ i : Fin n, i.val + 1 ≤ b i) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ n ∧
      ({i : Fin n | i.val + 1 ≤ b i} : Set (Fin n)) = {i : Fin n | δ - 1 ≤ i.val} := by
  let S : Finset (Fin n) := {i : Fin n | i.val + 1 ≤ b i}
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin n := S.min' hS_ne
  have hi₀_act : i₀.val + 1 ≤ b i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  refine ⟨i₀.val + 1, by omega, by omega, ?_⟩
  ext i
  simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel]
  constructor
  · intro hi
    exact Fin.le_def.mp (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  · intro hi
    have hsub := strictMono_le_sub_index hb (Fin.le_def.mpr hi)
    omega

private def extendActiveRep {n δ : ℕ} (hδ₁ : 1 ≤ δ)
    (a : Finset.Icc δ n → ℕ) (i : Fin n) : ℕ :=
  if h : δ - 1 ≤ i.val then
    a ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  else i.val

private lemma strictMono_extendActiveRep {n δ : ℕ} (hδ₁ : 1 ≤ δ)
    {a : Finset.Icc δ n → ℕ} (ha_mono : StrictMono a) (ha_ge : ∀ j, j.1 ≤ a j) :
    StrictMono (extendActiveRep hδ₁ a) := by
  intro i₁ i₂ hi
  have hiv : i₁.val < i₂.val := hi
  dsimp only [extendActiveRep]
  split_ifs with h₁ h₂ h₂
  · exact ha_mono (Subtype.mk_lt_mk.mpr (by omega))
  · omega
  · have hge := ha_ge ⟨i₂.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    dsimp only at hge
    omega
  · exact hiv

private lemma sum_active_eq_sum_Icc {n δ : ℕ} (hδ₁ : 1 ≤ δ)
    (f : (i : Fin n) → δ - 1 ≤ i.val → ℕ) (g : Finset.Icc δ n → ℕ)
    (hfg : ∀ (i : Fin n) (hi : δ - 1 ≤ i.val),
      f i hi = g ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) :
    (∑ i : Fin n, if hi : δ - 1 ≤ i.val then f i hi else 0) =
      ∑ j : Finset.Icc δ n, g j := by
  let G : ℕ → ℕ := fun k ↦ if hk : k ∈ Finset.Icc δ n then g ⟨k, hk⟩ else 0
  have hstep : (∑ i : Fin n, if hi : δ - 1 ≤ i.val then f i hi else 0) =
      ∑ i : Fin n, if δ - 1 ≤ i.val then G (i.val + 1) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · have hmem : i.val + 1 ∈ Finset.Icc δ n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [G]
      simp only [hmem, ↓reduceDIte]
      exact hfg i hi
    · rfl
  rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij
    (fun i hi ↦ (⟨i.val + 1,
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hi).2; omega,
        by omega⟩⟩ : Finset.Icc δ n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ by
      have hv := congrArg Subtype.val h
      dsimp only at hv
      ext; omega)
    (fun j _ ↦ by
      have hj := Finset.mem_Icc.mp j.2
      let idx : Fin n := ⟨j.1 - 1, by omega⟩
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, by dsimp [idx]; omega⟩, ?_⟩
      ext; dsimp only [idx]; omega)
    (fun i hi ↦ by
      have hmem : i.val + 1 ∈ Finset.Icc δ n :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hi).2; omega, by omega⟩
      dsimp only [G]
      simp only [hmem, ↓reduceDIte])

private lemma macaulayBinomVal_extendActiveRep {n δ : ℕ} (hδ₁ : 1 ≤ δ)
    (a : Finset.Icc δ n → ℕ) :
    macaulayBinomVal n (extendActiveRep hδ₁ a) =
      ∑ j : Finset.Icc δ n, (a j).choose j.1 := by
  rw [macaulayBinomVal_def]
  have hcongr : (∑ i : Fin n, (extendActiveRep hδ₁ a i).choose (i.val + 1)) =
      ∑ i : Fin n, if hi : δ - 1 ≤ i.val then
        (a ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).choose (i.val + 1) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [extendActiveRep]
    split_ifs with hi
    · rfl
    · exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hcongr]
  exact sum_active_eq_sum_Icc hδ₁ _ _ (fun _ _ ↦ rfl)

/-- Evaluation of `macaulayShift n s t A` on any active $n$-th Macaulay representation
$A = \sum_{j = \delta}^n \binom{a_j}{j}$ (`1 ≤ δ ≤ n`, `StrictMono a`, `∀ j, j.1 ≤ a j`). -/
theorem macaulayShift_eq_sum_activeRep {n δ A : ℕ} (hδ₁ : 1 ≤ δ) (hδn : δ ≤ n)
    {a : Finset.Icc δ n → ℕ} (ha_mono : StrictMono a) (ha_ge : ∀ j, j.1 ≤ a j)
    (hval : ∑ j : Finset.Icc δ n, (a j).choose j.1 = A) (s t : ℤ) :
    macaulayShift n s t A =
      ∑ j : Finset.Icc δ n, intBinom ((a j : ℤ) + t) ((j.1 : ℤ) + s) := by
  have hn : 1 ≤ n := hδ₁.trans hδn
  have hb_mono := strictMono_extendActiveRep hδ₁ ha_mono ha_ge
  have hb_val : macaulayBinomVal n (extendActiveRep hδ₁ a) = A :=
    (macaulayBinomVal_extendActiveRep hδ₁ a).trans hval
  have hcas : macaulayCascade n A = extendActiveRep hδ₁ a :=
    (existsUnique_macaulayCascade hn A).unique
      ⟨strictMono_macaulayCascade n A, macaulayBinomVal_macaulayCascade hn A⟩
      ⟨hb_mono, hb_val⟩
  rw [macaulayShift_def, hcas]
  have hcongr : (∑ i : Fin n,
      if i.val + 1 ≤ extendActiveRep hδ₁ a i then
        intBinom ((extendActiveRep hδ₁ a i : ℤ) + t) ((i.val + 1 : ℤ) + s)
      else 0) =
      ∑ i : Fin n, if hi : δ - 1 ≤ i.val then
        intBinom ((a ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : ℤ) + t)
          (((i.val + 1 : ℕ) : ℤ) + s)
      else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [extendActiveRep]
    split_ifs with h₁ h₂ h₂
    · rw [Nat.cast_add, Nat.cast_one]
    · have hge := ha_ge ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      dsimp only at hge
      omega
    · omega
    · rfl
  rw [hcongr]
  exact sum_active_eq_sum_Icc hδ₁ _ _ (fun _ _ ↦ rfl)

/-- **Existence and uniqueness of the active $n$-th Macaulay representation**: for every `1 ≤ n`
and `1 ≤ A`, there exist a unique threshold `1 ≤ δ ≤ n` and a unique strictly increasing family
`a : Finset.Icc δ n → ℕ` satisfying `∀ j, j.1 ≤ a j` and
$\sum_{j = \delta}^n \binom{a_j}{j} = A$. -/
theorem existsUnique_macaulayActiveRep {n A : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A) :
    ∃! p : Σ δ : {δ : ℕ // 1 ≤ δ ∧ δ ≤ n},
      {a : Finset.Icc δ.1 n → ℕ // StrictMono a ∧ ∀ j, j.1 ≤ a j},
      ∑ j : Finset.Icc p.1.1 n, (p.2.1 j).choose j.1 = A := by
  let b := macaulayCascade n A
  have hb_mono : StrictMono b := strictMono_macaulayCascade n A
  have hb_val : macaulayBinomVal n b = A := macaulayBinomVal_macaulayCascade hn A
  have hne : ∃ i : Fin n, i.val + 1 ≤ b i := by
    by_contra! hall
    have hzero : macaulayBinomVal n b = 0 := by
      rw [macaulayBinomVal_def]
      exact Finset.sum_eq_zero fun i _ ↦ Nat.choose_eq_zero_of_lt (hall i)
    omega
  obtain ⟨δ, hδ₁, hδn, hset⟩ := strictMono_exists_active_interval hb_mono hne
  have hact_iff : ∀ i : Fin n, i.val + 1 ≤ b i ↔ δ - 1 ≤ i.val := fun i ↦ by
    have := Set.ext_iff.mp hset i
    simpa using this
  let a₀ : Finset.Icc δ n → ℕ := fun j ↦
    b ⟨j.1 - 1, by have := Finset.mem_Icc.mp j.2; omega⟩
  have ha₀_mono : StrictMono a₀ := fun j₁ j₂ hj ↦ by
    have hj₁ := Finset.mem_Icc.mp j₁.2
    have hjlt : j₁.1 < j₂.1 := hj
    exact hb_mono (Fin.lt_def.mpr (by dsimp only; omega))
  have ha₀_ge : ∀ j : Finset.Icc δ n, j.1 ≤ a₀ j := fun j ↦ by
    have hj := Finset.mem_Icc.mp j.2
    let idx : Fin n := ⟨j.1 - 1, by omega⟩
    have hact : idx.val + 1 ≤ b idx := (hact_iff idx).mpr (by dsimp [idx]; omega)
    dsimp [a₀, idx] at hact ⊢
    omega
  have hext_eq : extendActiveRep hδ₁ a₀ = b := by
    ext i
    dsimp only [extendActiveRep, a₀]
    split_ifs with hi
    · rfl
    · have hlt : b i < i.val + 1 := by
        have := (hact_iff i).mp
        omega
      exact (strictMono_eq_val_of_lt_succ hb_mono hlt).symm
  have hval₀ : ∑ j : Finset.Icc δ n, (a₀ j).choose j.1 = A := by
    rw [← macaulayBinomVal_extendActiveRep hδ₁ a₀, hext_eq, hb_val]
  refine ⟨⟨⟨δ, hδ₁, hδn⟩, ⟨a₀, ha₀_mono, ha₀_ge⟩⟩, hval₀, ?_⟩
  rintro ⟨⟨δ', hδ'₁, hδ'n⟩, ⟨a', ha'_mono, ha'_ge⟩⟩ hval'
  dsimp only at a' ha'_mono ha'_ge hval'
  have hb'_mono := strictMono_extendActiveRep hδ'₁ ha'_mono ha'_ge
  have hb'_val : macaulayBinomVal n (extendActiveRep hδ'₁ a') = A :=
    (macaulayBinomVal_extendActiveRep hδ'₁ a').trans hval'
  have hb'_eq_b : extendActiveRep hδ'₁ a' = b := by
    have h1 := eq_macaulayCascade_of_strictMono hb'_mono
    rw [hb'_val] at h1
    exact h1.symm
  have hact'_iff : ∀ i : Fin n, δ' - 1 ≤ i.val ↔ δ - 1 ≤ i.val := fun i ↦ by
    have hlhs : i.val + 1 ≤ extendActiveRep hδ'₁ a' i ↔ δ' - 1 ≤ i.val := by
      dsimp only [extendActiveRep]
      split_ifs with hi'
      · refine ⟨fun _ ↦ hi', fun _ ↦ ?_⟩
        have hge := ha'_ge ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        dsimp only at hge
        exact hge
      · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ False.elim (hi' h)⟩
    rw [← hlhs, hb'_eq_b]
    exact hact_iff i
  have hδ_eq : δ' = δ := by
    have h1 := (hact'_iff ⟨δ' - 1, by omega⟩).mp (by dsimp only; exact le_rfl)
    have h2 := (hact'_iff ⟨δ - 1, by omega⟩).mpr (by dsimp only; exact le_rfl)
    dsimp only at h1 h2
    omega
  subst hδ_eq
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ ?_)))
  have hj : δ' ≤ j.1 ∧ j.1 ≤ n := Finset.mem_Icc.mp j.2
  let idx : Fin n := ⟨j.1 - 1, by omega⟩
  have hidx_val : idx.val = j.1 - 1 := rfl
  have heval := congrFun hb'_eq_b idx
  have hpos : δ' - 1 ≤ idx.val := by omega
  dsimp only [extendActiveRep] at heval
  simp only [hpos, ↓reduceDIte] at heval
  have hsub : (⟨idx.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : Finset.Icc δ' n) = j :=
    Subtype.ext (show idx.val + 1 = j.1 by omega)
  rw [hsub] at heval
  exact heval

/-! ### 4. Shift composition, inverse, and diagonal upper-growth identities -/

private lemma macaulayShift_comp_zero_natCast (m t : ℕ) (s' t' : ℤ) (A : ℕ) :
    macaulayShift m s' t' (macaulayShift m 0 t A) =
      macaulayShift m s' ((t : ℤ) + t') A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  obtain ⟨⟨⟨δ, hδ₁, hδm⟩, ⟨a, ha_mono, ha_ge⟩⟩, hval, -⟩ := existsUnique_macaulayActiveRep hm hA
  have hshiftA := macaulayShift_eq_sum_activeRep hδ₁ hδm ha_mono ha_ge hval 0 t
  have hshiftA_choose : ∑ j : Finset.Icc δ m, (a j + t).choose j.1 = macaulayShift m 0 t A := by
    rw [hshiftA]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_zero, show (a j : ℤ) + t = ((a j + t : ℕ) : ℤ) by omega, intBinom_natCast]
  have ha'_mono : StrictMono (fun j : Finset.Icc δ m ↦ a j + t) :=
    fun _ _ h ↦ Nat.add_lt_add_right (ha_mono h) t
  have ha'_ge : ∀ j : Finset.Icc δ m, j.1 ≤ a j + t :=
    fun j ↦ (ha_ge j).trans (Nat.le_add_right _ _)
  rw [macaulayShift_eq_sum_activeRep hδ₁ hδm ha'_mono ha'_ge hshiftA_choose s' t',
    macaulayShift_eq_sum_activeRep hδ₁ hδm ha_mono ha_ge hval s' ((t : ℤ) + t')]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

/-- **Composition identity for upper-only Macaulay shifts**:
`macaulayShift m 0 1 (macaulayShift m 0 t A) = macaulayShift m 0 (t + 1 : ℕ) A`. -/
theorem macaulayShift_zero_one_comp (m : ℕ) (t : ℕ) (A : ℕ) :
    macaulayShift m 0 1 (macaulayShift m 0 t A) = macaulayShift m 0 (t + 1 : ℕ) A := by
  rw [macaulayShift_comp_zero_natCast, Nat.cast_add, Nat.cast_one]

/-- **Left-inverse identity for `macaulayShift m 0 1`**: when `1 ≤ m`, applying
`macaulayShift m 0 (-1)` (`macaulayLowerGreen m`) to `macaulayShift m 0 1 A` recovers `A`. -/
theorem macaulayShift_zero_neg_one_comp_one {m : ℕ} (hm : 1 ≤ m) (A : ℕ) :
    macaulayShift m 0 (-1) (macaulayShift m 0 1 A) = A := by
  have h := macaulayShift_comp_zero_natCast m 1 0 (-1) A
  simp only [Nat.cast_one, add_neg_cancel, macaulayShift_self hm] at h
  exact h

private def iccSubShift {δ d s : ℕ} (k : Finset.Icc (δ + s) (d + s)) : Finset.Icc δ d :=
  ⟨k.1 - s, Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp k.2).1; omega,
     by have := (Finset.mem_Icc.mp k.2).2; omega⟩⟩

private lemma sum_iccSubShift {δ d s : ℕ} (g : Finset.Icc δ d → ℕ) :
    (∑ k : Finset.Icc (δ + s) (d + s), g (iccSubShift k)) = ∑ j : Finset.Icc δ d, g j :=
  Finset.sum_bij
    (fun k _ ↦ iccSubShift k)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ _ k₂ _ h ↦ by
      have hk₁ := Finset.mem_Icc.mp k₁.2
      have hk₂ := Finset.mem_Icc.mp k₂.2
      have hv := congrArg Subtype.val h
      dsimp only [iccSubShift] at hv
      ext; omega)
    (fun j _ ↦ by
      have hj := Finset.mem_Icc.mp j.2
      refine ⟨⟨j.1 + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp only [iccSubShift]; omega)
    (fun _ _ ↦ rfl)

/-- **Diagonal upper-growth shift identity**: for `1 ≤ d`, applying `macaulayUpper (d + s)` to
`macaulayShift d s s B` yields `macaulayShift d (s + 1 : ℕ) (s + 1 : ℕ) B`. -/
theorem macaulayUpper_macaulayShift_diag {d : ℕ} (hd : 1 ≤ d) (s : ℕ) (B : ℕ) :
    macaulayUpper (d + s) (macaulayShift d s s B) =
      macaulayShift d (s + 1 : ℕ) (s + 1 : ℕ) B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  obtain ⟨⟨⟨δ, hδ₁, hδd⟩, ⟨b, hb_mono, hb_ge⟩⟩, hval, -⟩ := existsUnique_macaulayActiveRep hd hB
  dsimp only at b hb_mono hb_ge hval
  have hdiagB := macaulayShift_eq_sum_activeRep hδ₁ hδd hb_mono hb_ge hval s s
  let b' : Finset.Icc (δ + s) (d + s) → ℕ := fun k ↦ b (iccSubShift k) + s
  have hb'_mono : StrictMono b' := fun k₁ k₂ hk ↦ by
    have hk₁ := Finset.mem_Icc.mp k₁.2
    have hklt : k₁.1 < k₂.1 := hk
    have hlt_sub : iccSubShift k₁ < iccSubShift k₂ := by
      change (iccSubShift k₁).1 < (iccSubShift k₂).1
      dsimp only [iccSubShift]
      omega
    exact Nat.add_lt_add_right (hb_mono hlt_sub) s
  have hb'_ge : ∀ k : Finset.Icc (δ + s) (d + s), k.1 ≤ b' k := fun k ↦ by
    have hk := Finset.mem_Icc.mp k.2
    have hge := hb_ge (iccSubShift k)
    dsimp only [b', iccSubShift] at hge ⊢
    omega
  have hb'_val : ∑ k : Finset.Icc (δ + s) (d + s), (b' k).choose k.1 = macaulayShift d s s B := by
    have hrew : (∑ k : Finset.Icc (δ + s) (d + s), (b' k).choose k.1) =
        ∑ k : Finset.Icc (δ + s) (d + s),
          (b (iccSubShift k) + s).choose ((iccSubShift k).1 + s) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := Finset.mem_Icc.mp k.2
      dsimp only [b', iccSubShift]
      congr 1
      omega
    rw [hrew, sum_iccSubShift (fun j ↦ (b j + s).choose (j.1 + s)), hdiagB]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (b j : ℤ) + s = ((b j + s : ℕ) : ℤ) by omega,
      show (j.1 : ℤ) + s = ((j.1 + s : ℕ) : ℤ) by omega, intBinom_natCast]
  rw [← macaulayShift_one_one,
    macaulayShift_eq_sum_activeRep (by omega) (by omega) hb'_mono hb'_ge hb'_val 1 1,
    macaulayShift_eq_sum_activeRep hδ₁ hδd hb_mono hb_ge hval (s + 1 : ℕ) (s + 1 : ℕ)]
  have hrew2 : (∑ k : Finset.Icc (δ + s) (d + s), intBinom ((b' k : ℤ) + 1) ((k.1 : ℤ) + 1)) =
      ∑ k : Finset.Icc (δ + s) (d + s),
        intBinom ((b (iccSubShift k) : ℤ) + (s + 1 : ℕ))
          (((iccSubShift k).1 : ℤ) + (s + 1 : ℕ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := Finset.mem_Icc.mp k.2
    have hsub_val : (iccSubShift k).1 = k.1 - s := rfl
    dsimp only [b']
    have hu : ((b (iccSubShift k) + s : ℕ) : ℤ) + 1 =
        (b (iccSubShift k) : ℤ) + (s + 1 : ℕ) := by omega
    have hv : (k.1 : ℤ) + 1 = ((iccSubShift k).1 : ℤ) + (s + 1 : ℕ) := by omega
    rw [hu, hv]
  rw [hrew2]
  exact sum_iccSubShift fun j ↦ intBinom ((b j : ℤ) + (s + 1 : ℕ)) ((j.1 : ℤ) + (s + 1 : ℕ))

/-! ### 5. Complementary binomial identity -/

private lemma macaulayShift_const_id_sum {m r : ℕ} (hr₁ : 1 ≤ r) (hrm : r ≤ m) (s t : ℤ) :
    macaulayShift m s t r =
      ∑ j : Finset.Icc (m + 1 - r) m, intBinom ((j.1 : ℤ) + t) ((j.1 : ℤ) + s) := by
  let a : Finset.Icc (m + 1 - r) m → ℕ := fun j ↦ j.1
  have ha_mono : StrictMono a := fun _ _ h ↦ h
  have ha_ge : ∀ j, j.1 ≤ a j := fun _ ↦ le_rfl
  have hval : ∑ j : Finset.Icc (m + 1 - r) m, (a j).choose j.1 = r := by
    have h1 : (∑ j : Finset.Icc (m + 1 - r) m, (a j).choose j.1) =
        ∑ _ : Finset.Icc (m + 1 - r) m, 1 :=
      Finset.sum_congr rfl fun j _ ↦ Nat.choose_self j.1
    rw [h1, Finset.sum_const, Finset.univ_eq_attach, Finset.card_attach, Nat.card_Icc, smul_eq_mul,
      mul_one]
    omega
  exact macaulayShift_eq_sum_activeRep (by omega) (by omega) ha_mono ha_ge hval s t

private lemma sum_Icc_succ_add_choose_two {m A : ℕ} (hA₁ : 1 ≤ A) (hAm : A ≤ m) :
    (∑ j ∈ Finset.Icc (m + 1 - A) m, (j + 1)) + (m + 2 - A).choose 2 = (m + 2).choose 2 := by
  induction A with
  | zero => omega
  | succ A' ih =>
    rcases Nat.eq_zero_or_pos A' with rfl | hA'
    · rw [Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
        show m + 2 - 1 = m + 1 by omega, show m + 2 = (m + 1) + 1 by omega,
        Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    · have hih := ih hA' (by omega)
      have hins : Finset.Icc (m + 1 - (A' + 1)) m =
          insert (m - A') (Finset.Icc (m + 1 - A') m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m - A' ∉ Finset.Icc (m + 1 - A') m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert hnotmem]
      have hpas : (m + 1 - A') + (m + 2 - (A' + 1)).choose 2 = (m + 2 - A').choose 2 := by
        rw [show m + 2 - (A' + 1) = m + 1 - A' by omega,
          show m + 2 - A' = (m + 1 - A') + 1 by omega,
          Nat.choose_succ_succ (m + 1 - A') 1, Nat.choose_one_right]
      rw [show m - A' + 1 = m + 1 - A' by omega]
      omega

private lemma macaulayShift_zero_one_add_macaulayUpper {m d A B : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hAB : A + B = (m + d).choose d) :
    macaulayShift m 0 1 A + macaulayUpper d B = (m + d + 1).choose (d + 1) := by
  induction hN : m + d using Nat.strong_induction_on generalizing m d A B with
  | ind N ih =>
    subst hN
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · rw [zero_add] at hAB
      subst hAB
      rw [macaulayShift_zero_right, zero_add, macaulayUpper_choose hd (by omega)]
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · rw [add_zero] at hAB
      have hAsym : A = (m + d).choose m := hAB.trans (Nat.choose_symm_of_eq_add (by omega))
      rw [hAsym, macaulayUpper_zero_right, add_zero, macaulayShift_choose hm (by omega),
        add_zero, show ((m + d : ℕ) : ℤ) + 1 = ((m + d + 1 : ℕ) : ℤ) by omega, intBinom_natCast]
      exact Nat.choose_symm_of_eq_add (by omega)
    rcases eq_or_lt_of_le hd with rfl | hd2
    · rw [Nat.choose_one_right] at hAB
      have hAm : A ≤ m := by omega
      rw [macaulayShift_const_id_sum hA hAm 0 1, macaulayUpper_one,
        show B + 1 = m + 2 - A by omega]
      have hsum : (∑ j : Finset.Icc (m + 1 - A) m, intBinom ((j.1 : ℤ) + 1) ((j.1 : ℤ) + 0)) =
          ∑ j ∈ Finset.Icc (m + 1 - A) m, (j + 1) := by
        rw [← Finset.sum_coe_sort (Finset.Icc (m + 1 - A) m)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_zero, show (j.1 : ℤ) + 1 = ((j.1 + 1 : ℕ) : ℤ) by omega, intBinom_natCast,
          Nat.choose_succ_self_right]
      rw [hsum]
      exact sum_Icc_succ_add_choose_two hA hAm
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hch : (1 + d).choose d = d + 1 := by
        rw [add_comm 1 d, Nat.choose_succ_self_right]
      rw [hch] at hAB
      have hBd : B ≤ d := by omega
      have hA1 : macaulayShift 1 0 1 A = A + 1 := by
        have h := macaulayShift_choose (n := 1) (m := A) le_rfl hA 0 1
        rw [Nat.choose_one_right, add_zero, show (A : ℤ) + 1 = ((A + 1 : ℕ) : ℤ) by omega,
          show ((1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) from rfl, intBinom_natCast,
          Nat.choose_one_right] at h
        exact h
      have hBu : macaulayUpper d B = B := by
        rw [← macaulayShift_one_one, macaulayShift_const_id_sum hB hBd 1 1]
        have h1 : (∑ j : Finset.Icc (d + 1 - B) d, intBinom ((j.1 : ℤ) + 1) ((j.1 : ℤ) + 1)) =
            ∑ _ : Finset.Icc (d + 1 - B) d, 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intBinom_self (by omega)]
        rw [h1, Finset.sum_const, Finset.univ_eq_attach, Finset.card_attach, Nat.card_Icc,
          smul_eq_mul, mul_one]
        omega
      rw [hA1, hBu, show 1 + d + 1 = (d + 1) + 1 by omega, Nat.choose_succ_self_right]
      omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hm' : 1 ≤ m' := by omega
    have hd' : 1 ≤ d' := by omega
    have hpas_top : (m' + 1 + (d' + 1)).choose (d' + 1) =
        (m' + d' + 1).choose d' + (m' + d' + 1).choose (d' + 1) := by
      rw [show m' + 1 + (d' + 1) = (m' + d' + 1) + 1 by omega, Nat.choose_succ_succ]
    have hsym1 : (m' + d' + 1).choose d' = (m' + d' + 1).choose (m' + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hsym2 : (m' + d' + 1).choose (d' + 1) = (m' + d' + 1).choose m' :=
      Nat.choose_symm_of_eq_add (by omega)
    have hpas_goal : (m' + 1 + (d' + 1) + 1).choose (d' + 1 + 1) =
        (m' + d' + 2).choose (d' + 1) + (m' + d' + 2).choose (d' + 2) := by
      rw [show m' + 1 + (d' + 1) + 1 = (m' + d' + 2) + 1 by omega,
        show d' + 1 + 1 = d' + 2 by omega, Nat.choose_succ_succ]
    by_cases hA_ge : (m' + d' + 1).choose (m' + 1) ≤ A
    · let r := A - (m' + d' + 1).choose (m' + 1)
      have hr_lt : r < (m' + d' + 1).choose m' := by omega
      have hA_eq : A = (m' + d' + 1).choose (m' + 1) + r := by omega
      rw [hA_eq, macaulayShift_choose_add hm' (by omega) hr_lt 0 1, add_zero,
        show ((m' + d' + 1 : ℕ) : ℤ) + 1 = ((m' + d' + 2 : ℕ) : ℤ) by omega,
        show (m' : ℤ) + 1 = ((m' + 1 : ℕ) : ℤ) by omega, intBinom_natCast]
      have hsym3 : (m' + d' + 2).choose (m' + 1) = (m' + d' + 2).choose (d' + 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have hih := ih (m' + (d' + 1)) (by omega) hm' hd
        (show r + B = (m' + (d' + 1)).choose (d' + 1) by
          rw [show m' + (d' + 1) = m' + d' + 1 by omega]; omega) rfl
      rw [show m' + (d' + 1) + 1 = m' + d' + 2 by omega,
        show d' + 1 + 1 = d' + 2 by omega] at hih
      omega
    · push Not at hA_ge
      let r := B - (m' + d' + 1).choose (d' + 1)
      have hr_lt : r < (m' + d' + 1).choose d' := by omega
      have hB_eq : B = (m' + d' + 1).choose (d' + 1) + r := by omega
      rw [hB_eq, macaulayUpper_choose_add hd' (by omega) hr_lt,
        show m' + d' + 1 + 1 = m' + d' + 2 by omega]
      have hih := ih ((m' + 1) + d') (by omega) hm hd'
        (show A + r = ((m' + 1) + d').choose d' by
          rw [show (m' + 1) + d' = m' + d' + 1 by omega]; omega) rfl
      rw [show (m' + 1) + d' + 1 = m' + d' + 2 by omega] at hih
      omega

/-- **Complementary binomial identity for Macaulay shift operators**: for `1 ≤ m`, `1 ≤ d`, `s : ℕ`,
and `A + B = (m + d).choose d`, one has
`macaulayShift m 0 s A + macaulayShift d s s B = (m + d + s).choose (d + s)`. -/
theorem macaulayShift_zero_add_macaulayShift_diag {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (s : ℕ)
    {A B : ℕ} (hAB : A + B = (m + d).choose d) :
    macaulayShift m 0 s A + macaulayShift d s s B = (m + d + s).choose (d + s) := by
  induction s with
  | zero =>
    simp [hm, hd, hAB]
  | succ s ih =>
    have ih' : macaulayShift m 0 s A + macaulayShift d s s B = (m + (d + s)).choose (d + s) := by
      rw [show m + (d + s) = m + d + s by omega]
      exact ih
    have hstep := macaulayShift_zero_one_add_macaulayUpper hm (by omega : 1 ≤ d + s) ih'
    rw [macaulayShift_zero_one_comp, macaulayUpper_macaulayShift_diag hd s B,
      show m + (d + s) + 1 = m + d + (s + 1) by omega,
      show d + s + 1 = d + (s + 1) by omega] at hstep
    exact hstep

/-! ### 6. Monotonicity of `macaulayShift m 0 (t : ℕ)` and small-rank formula -/

/-- **Monotonicity of `macaulayShift m 0 t`** for every natural upper shift `t : ℕ`. -/
theorem macaulayShift_zero_natCast_mono (m t : ℕ) : Monotone (macaulayShift m 0 t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro _ _ _; simp
  have h1 : Monotone (macaulayShift m 0 (1 : ℕ)) := by
    intro A₁ A₂ hA
    let d := A₂ + 1
    have hd_le : A₂ ≤ (m + d).choose d := by
      have hch1 : d + 1 ≤ (1 + d).choose d := by
        rw [add_comm 1 d, Nat.choose_succ_self_right]
      have hch2 : (1 + d).choose d ≤ (m + d).choose d :=
        Nat.choose_le_choose d (by omega)
      omega
    let B₁ := (m + d).choose d - A₁
    let B₂ := (m + d).choose d - A₂
    have hid₁ := macaulayShift_zero_add_macaulayShift_diag hm (by omega : 1 ≤ d) 1
      (show A₁ + B₁ = (m + d).choose d by omega)
    have hid₂ := macaulayShift_zero_add_macaulayShift_diag hm (by omega : 1 ≤ d) 1
      (show A₂ + B₂ = (m + d).choose d by omega)
    simp only [Nat.cast_one, macaulayShift_one_one] at hid₁ hid₂ ⊢
    have hub : macaulayUpper d B₂ ≤ macaulayUpper d B₁ :=
      macaulayUpper_mono d (by omega : B₂ ≤ B₁)
    omega
  induction t with
  | zero =>
    intro A₁ A₂ hA
    rw [Nat.cast_zero, macaulayShift_self hm, macaulayShift_self hm]
    exact hA
  | succ t ih =>
    intro A₁ A₂ hA
    rw [← macaulayShift_zero_one_comp, ← macaulayShift_zero_one_comp]
    exact h1 (ih hA)

/-- For `1 ≤ m` and `t : ℕ`, every `A : ℕ` satisfies `A ≤ macaulayShift m 0 t A`. -/
theorem self_le_macaulayShift_zero_natCast {m : ℕ} (hm : 1 ≤ m) (t A : ℕ) :
    A ≤ macaulayShift m 0 t A := by
  calc
    A = macaulayShift m 0 0 A := (macaulayShift_self hm A).symm
    _ ≤ macaulayShift m 0 t A := macaulayShift_mono_top m 0 (Nat.cast_nonneg t) A

private lemma two_mul_div_two_mul_pred (r : ℕ) : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have hmul : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  · rw [Nat.add_sub_cancel]
    have hmul : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]

private lemma two_mul_sum_Icc_succ {m r : ℕ} (hr₁ : 1 ≤ r) (hr : r ≤ m) :
    2 * (∑ j ∈ Finset.Icc (m + 1 - r) m, (j + 1)) + r * (r - 1) = 2 * (r * (m + 1)) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    rcases Nat.eq_zero_or_pos r' with rfl | hr'
    · rw [Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton]
      ring
    · have hih := ih hr' (by omega)
      have hins : Finset.Icc (m + 1 - (r' + 1)) m =
          insert (m - r') (Finset.Icc (m + 1 - r') m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m - r' ∉ Finset.Icc (m + 1 - r') m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert hnotmem, show m - r' + 1 = m + 1 - r' by omega,
        Nat.add_sub_cancel]
      have hquad : r' * (r' - 1) + 2 * r' = (r' + 1) * r' := by
        rcases r' with _ | r''
        · omega
        · rw [Nat.add_sub_cancel]
          ring
      have hlin : (r' + 1) * (m + 1) = r' * (m + 1) + (m + 1) := by ring
      omega

/-- **Small-rank formula for `macaulayShift m 0 1`**: when `r ≤ m`,
`macaulayShift m 0 1 r = r * (m + 1) - r * (r - 1) / 2`. -/
theorem macaulayShift_zero_one_of_le {m r : ℕ} (hr : r ≤ m) :
    macaulayShift m 0 1 r = r * (m + 1) - r * (r - 1) / 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr₁
  · simp
  rw [macaulayShift_const_id_sum hr₁ hr 0 1]
  have hsum : (∑ j : Finset.Icc (m + 1 - r) m, intBinom ((j.1 : ℤ) + 1) ((j.1 : ℤ) + 0)) =
      ∑ j ∈ Finset.Icc (m + 1 - r) m, (j + 1) := by
    rw [← Finset.sum_coe_sort (Finset.Icc (m + 1 - r) m)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_zero, show (j.1 : ℤ) + 1 = ((j.1 + 1 : ℕ) : ℤ) by omega, intBinom_natCast,
      Nat.choose_succ_self_right]
  rw [hsum]
  have hdiv := two_mul_div_two_mul_pred r
  have htot := two_mul_sum_Icc_succ hr₁ hr
  omega

/-- Integer-linear form of the small-rank evaluation for `r ≤ m`:
`2 * (macaulayShift m 0 1 r : ℤ) - r * (m + 1) = r * (m + 1) - r * (r - 1)`. -/
theorem two_mul_macaulayShift_zero_one_sub_of_le {m r : ℕ} (hr : r ≤ m) :
    2 * (macaulayShift m 0 1 r : ℤ) - (r : ℤ) * (m + 1) =
      (r : ℤ) * (m + 1) - (r : ℤ) * ((r : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr₁
  · simp
  rw [macaulayShift_zero_one_of_le hr]
  have hdiv := two_mul_div_two_mul_pred r
  have hle : r * (r - 1) / 2 ≤ r * (m + 1) := by
    have hmul : r * (r - 1) ≤ r * (m + 1) := Nat.mul_le_mul_left r (by omega)
    omega
  have hnat : 2 * (r * (m + 1) - r * (r - 1) / 2) + r * (r - 1) = 2 * (r * (m + 1)) := by omega
  have hint : (2 * (r * (m + 1) - r * (r - 1) / 2) + r * (r - 1) : ℕ) =
      ((2 * (r * (m + 1)) : ℕ) : ℤ) := congrArg Nat.cast hnat
  push_cast at hint
  rw [Nat.cast_sub hr₁, Nat.cast_one] at hint
  linarith

/-! ### 7. Lower-shift difference bound and monotonicity -/

/-- **Lower-shift difference inequality**: for `1 ≤ n`, `1 ≤ l`, and every `m : ℕ`,
$(m_{(n)}|_{-1}^{l - 1} : \mathbb{Z}) \le (m_{(n)}|_0^l : \mathbb{Z}) - m$. -/
theorem macaulayShift_neg_one_pred_le_sub {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (m : ℕ) :
    (macaulayShift n (-1) ((l : ℤ) - 1) m : ℤ) ≤ (macaulayShift n 0 l m : ℤ) - m := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  suffices hnat : macaulayShift n (-1) ((l' + 1 : ℕ) - 1) m + macaulayShift n 0 0 m ≤
      macaulayShift n 0 (l' + 1 : ℕ) m by
    rw [macaulayShift_self hn m] at hnat
    have hint : ((macaulayShift n (-1) ((l' + 1 : ℕ) - 1) m + m : ℕ) : ℤ) ≤
        (macaulayShift n 0 (l' + 1 : ℕ) m : ℤ) := Nat.cast_le.mpr hnat
    push_cast at hint ⊢
    linarith
  rw [macaulayShift_def, macaulayShift_def, macaulayShift_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · rw [show ((l' + 1 : ℕ) : ℤ) - 1 = (l' : ℤ) by omega,
      show (macaulayCascade n m i : ℤ) + (l' : ℤ) =
        ((macaulayCascade n m i + l' : ℕ) : ℤ) by omega,
      show (i.val : ℤ) + 1 + (-1) = (i.val : ℤ) by omega,
      add_zero, add_zero,
      show (i.val : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) by omega,
      show (macaulayCascade n m i : ℤ) + ((l' + 1 : ℕ) : ℤ) =
        ((macaulayCascade n m i + l' + 1 : ℕ) : ℤ) by omega,
      intBinom_natCast, intBinom_natCast, intBinom_natCast,
      Nat.choose_succ_succ (macaulayCascade n m i + l') i.val]
    exact Nat.add_le_add_left (Nat.choose_le_choose _ (Nat.le_add_right _ _)) _
  · exact le_rfl

private lemma sum_range_choose_add_eq (u r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (u + j).choose j = (u + r + 1).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show u + (r + 1) + 1 = (u + r + 1) + 1 by omega,
      show u + (r + 1) = u + r + 1 by omega, Nat.choose_succ_succ (u + r + 1) r]

private lemma sum_Iic_fin_eq_range {n : ℕ} (r : Fin n) (f : ℕ → ℕ) :
    ∑ i ∈ ({i : Fin n | i ≤ r} : Finset (Fin n)), f i.val =
      ∑ j ∈ Finset.range (r.val + 1), f j :=
  Finset.sum_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      rw [Finset.mem_range]; omega)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (show j ≤ r.val by rw [Finset.mem_range] at hj; omega)⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Monotonicity of `macaulayShift n (-1) k`** for all `n : ℕ` and `k : ℤ`. -/
theorem macaulayShift_neg_one_mono (n : ℕ) (k : ℤ) : Monotone (macaulayShift n (-1) k) := by
  intro A₁ A₂ hA
  rcases eq_or_lt_of_le hA with rfl | hlt
  · exact le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a := macaulayCascade n A₁
  set b := macaulayCascade n A₂
  have ha : StrictMono a := strictMono_macaulayCascade n A₁
  rcases (macaulayCascadeOrderIso hn).symm.strictMono hlt with ⟨r, hgt, hrlt⟩
  change a r < b r at hrlt
  let S_le : Finset (Fin n) := {i | i ≤ r}
  let S_gt : Finset (Fin n) := {i | r < i}
  have hunion : S_le ∪ S_gt = Finset.univ := by ext i; simp [S_le, S_gt, le_or_gt]
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [S_le, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.not_ge h1
  rw [macaulayShift_def, ← hunion, Finset.sum_union hdisj,
    macaulayShift_def, ← hunion, Finset.sum_union hdisj]
  have htail :
      (∑ i ∈ S_gt,
        if i.val + 1 ≤ a i then intBinom ((a i : ℤ) + k) ((i.val + 1 : ℤ) + (-1)) else 0) =
      ∑ i ∈ S_gt,
        if i.val + 1 ≤ b i then intBinom ((b i : ℤ) + k) ((i.val + 1 : ℤ) + (-1)) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : a i = b i := hgt i (by simpa [S_gt] using hi)
      rw [hij]
  rw [htail, add_le_add_iff_right]
  have har_ge : r.val ≤ a r := strictMono_val_le ha r
  have hbr_act : r.val + 1 ≤ b r := by omega
  let U : ℤ := (b r : ℤ) - 1 - (r.val : ℤ) + k
  have hstep1 :
      (∑ i ∈ S_le,
        if i.val + 1 ≤ a i then intBinom ((a i : ℤ) + k) ((i.val + 1 : ℤ) + (-1)) else 0) ≤
      ∑ j ∈ Finset.range (r.val + 1), intBinom (U + (j : ℤ)) (j : ℤ) := by
    rw [← sum_Iic_fin_eq_range r (fun j ↦ intBinom (U + (j : ℤ)) (j : ℤ))]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    split_ifs with hact
    · rw [show (i.val : ℤ) + 1 + (-1) = (i.val : ℤ) by omega]
      refine intBinom_mono_left (i.val : ℤ) ?_
      have hir : i ≤ r := by simpa [S_le] using hi
      have hsub := strictMono_le_sub_index ha hir
      have hir_val : i.val ≤ r.val := hir
      dsimp only [U]
      omega
    · exact Nat.zero_le _
  have hstep3 : intBinom ((b r : ℤ) + k) (r.val : ℤ) ≤
      ∑ i ∈ S_le,
        if i.val + 1 ≤ b i then intBinom ((b i : ℤ) + k) ((i.val + 1 : ℤ) + (-1)) else 0 := by
    have hmem : r ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩
    have hle := Finset.single_le_sum
      (f := fun i : Fin n ↦
        if i.val + 1 ≤ b i then intBinom ((b i : ℤ) + k) ((i.val + 1 : ℤ) + (-1)) else 0)
      (fun _ _ ↦ Nat.zero_le _) hmem
    simpa [hbr_act] using hle
  refine hstep1.trans (le_trans ?_ hstep3)
  by_cases hU : U < 0
  · rw [Finset.sum_eq_zero fun j _ ↦ intBinom_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  · push Not at hU
    obtain ⟨u, hU_eq⟩ := Int.eq_ofNat_of_zero_le hU
    have hsum_u : (∑ j ∈ Finset.range (r.val + 1), intBinom (U + (j : ℤ)) (j : ℤ)) =
        (u + r.val + 1).choose r.val := by
      rw [← sum_range_choose_add_eq u r.val]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hU_eq, show (u : ℤ) + (j : ℤ) = ((u + j : ℕ) : ℤ) by omega, intBinom_natCast]
    have hbr_u : intBinom ((b r : ℤ) + k) (r.val : ℤ) = (u + r.val + 1).choose r.val := by
      have heq : (b r : ℤ) + k = ((u + r.val + 1 : ℕ) : ℤ) := by
        dsimp only [U] at hU_eq
        omega
      rw [heq, intBinom_natCast]
    rw [hsum_u, hbr_u]

/-- Unit-step monotonicity of `macaulayShift n (-1) k`:
`macaulayShift n (-1) k (m - 1) ≤ macaulayShift n (-1) k m`. -/
theorem macaulayShift_neg_one_sub_one_le (n : ℕ) (k : ℤ) (m : ℕ) :
    macaulayShift n (-1) k (m - 1) ≤ macaulayShift n (-1) k m :=
  macaulayShift_neg_one_mono n k (Nat.sub_le m 1)

end Papers.arxiv_2512_21590
