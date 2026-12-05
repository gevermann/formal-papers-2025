module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Explicit sumset sizes
   in additive number theory", arXiv:2505.05329, https://arxiv.org/abs/2505.05329, DOI:
   https://doi.org/10.4153/S0008439525101549. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2505_05329.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Progressions of Intervals (`arXiv:2505.05329`, Section 2)

Formalization of Section 2 (L450–629) of Melvyn B. Nathanson's *Explicit sumset sizes in additive
number theory* (`arXiv:2505.05329`), proved under standard Lean axioms.

## Main declarations

* Index sum set identity: `lemma_indexSumSet`,
  `lemma_indexSumSet_pnat`.
* Arithmetic progressions of intervals and their sumsets: `intervalProgression`,
  `intervalProgression_def`, `mem_intervalProgression_iff`, `intervalProgression_eq_biUnion`,
  `intervalProgression_eq_biUnion_one_le`, `card_intervalProgression`,
  `pnatSumset_intervalProgression`, `card_pnatSumset_intervalProgression_le`,
  `card_pnatSumset_intervalProgression_ge`, `theorem_intervals`.
* Consequences for `Finset.sumsetSizeSet ℤ` (`\label{explicit:corollary:intervals}`, and the $k
  = a^2$ corollary): `corollary_intervals`,
  `corollary_Rh4`, `card_corollary_Rh4_progression`, `corollary_square`.

## Source correspondence

Corresponds to
`Explicit_sumset_sizes_in_additive_number_theory.tex`
(`arXiv:2505.05329`, Section 2, L450–629): L450–508, L511–606,
L610–617, L620–624,
and L627–629 ($k = a^2$ square sumset size).

## Formalization Notes

None for Section 2.
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2505_05329

/-! ### 1. The index sum set $\mathcal{I}_{h, k}$ -/

/-- Union of consecutive integer intervals $[u(j), v(j)]$ over $j \in [0, n]$ with nondecreasing
endpoints and no gaps between consecutive intervals equals $[u(0), v(n)]$. -/
private lemma biUnion_Icc_int_eq_Icc (n : ℕ) (u v : ℕ → ℤ)
    (hu_mono : ∀ j < n, u j ≤ u (j + 1))
    (hv_mono : ∀ j < n, v j ≤ v (j + 1))
    (hng : ∀ j < n, HasNoGap (v j) (u (j + 1))) :
    (Finset.Icc (0 : ℤ) (n : ℤ)).biUnion
        (fun z ↦ Finset.Icc (u z.toNat) (v z.toNat)) =
      Finset.Icc (u 0) (v n) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ) =
        Finset.Icc (0 : ℤ) (m : ℤ) ∪ {((m + 1 : ℕ) : ℤ)} := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hsplit, Finset.union_biUnion, Finset.singleton_biUnion,
      ih (fun j hj ↦ hu_mono j (by omega)) (fun j hj ↦ hv_mono j (by omega))
        (fun j hj ↦ hng j (by omega))]
    simp only [Int.toNat_natCast]
    have hu0m : u 0 ≤ u (m + 1) := by
      clear ih hsplit hv_mono hng
      induction m with
      | zero => exact hu_mono 0 (by omega)
      | succ r ihr =>
        exact le_trans (ihr (fun j hj ↦ hu_mono j (by omega))) (hu_mono (r + 1) (by omega))
    rw [Icc_union_Icc_of_hasNoGap hu0m (hng m (by omega)), max_eq_right (hv_mono m (by omega))]

/-- Natural-number interval version of `biUnion_Icc_int_eq_Icc`, derived via
`Icc_union_Icc_of_hasNoGap`. -/
private lemma biUnion_Icc_nat_eq_Icc (n : ℕ) (u v : ℕ → ℕ)
    (hu_mono : ∀ j < n, u j ≤ u (j + 1))
    (hv_mono : ∀ j < n, v j ≤ v (j + 1))
    (hng : ∀ j < n, HasNoGap (v j : ℤ) (u (j + 1) : ℤ)) :
    (Finset.Icc 0 n).biUnion (fun j ↦ Finset.Icc (u j) (v j)) =
      Finset.Icc (u 0) (v n) := by
  have hint := biUnion_Icc_int_eq_Icc n (fun j ↦ (u j : ℤ)) (fun j ↦ (v j : ℤ))
    (fun j hj ↦ by exact_mod_cast hu_mono j hj)
    (fun j hj ↦ by exact_mod_cast hv_mono j hj) hng
  ext m
  have hm := congrArg ((m : ℤ) ∈ ·) hint
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and] at hm ⊢
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hmem : (u 0 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (v n : ℤ) := by
      refine hm.mp ⟨(j : ℤ), ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩, ?_⟩
      rw [Int.toNat_natCast]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  · intro ⟨h1, h2⟩
    obtain ⟨z, ⟨hz0, hzn⟩, hz1, hz2⟩ := hm.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact ⟨z.toNat, by omega, by exact_mod_cast hz1, by exact_mod_cast hz2⟩

/-- For every `h : ℕ` and `k ≥ 1`, the index sum set $\mathcal{I}_{h, k}$ equals $[0, (k - 1) h]$.
Proved for all `h : ℕ` by induction on `k`, handling $h - x_k = 0$ directly at $x_k = h$. -/
theorem lemma_indexSumSet (h : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    indexSumSet h k = Finset.Icc 0 ((k - 1) * h) := by
  induction k, hk using Nat.le_induction generalizing h with
  | base =>
    ext m
    simp only [mem_indexSumSet_iff, mem_simplex_iff, Fin.sum_univ_one, Fin.val_zero, zero_mul,
      Nat.sub_self, Finset.Icc_self, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨fun _ ↦ h, rfl, rfl⟩
  | succ m hm ih =>
    have hdecomp : indexSumSet h (m + 1) =
        (Finset.Icc 0 h).biUnion
          (fun xk ↦ Finset.Icc (m * xk) ((m - 1) * h + xk)) := by
      ext s
      simp only [mem_indexSumSet_iff, simplex_succ_eq_biUnion, Finset.mem_biUnion, Finset.mem_Icc,
        Nat.zero_le, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨xk, hxk, y, hy, rfl⟩, rfl⟩
        refine ⟨xk, hxk, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        have hmem : ∑ i : Fin m, (i : ℕ) * y i ∈ indexSumSet (h - xk) m :=
          mem_indexSumSet_iff.mpr ⟨y, hy, rfl⟩
        rw [ih (h - xk), Finset.mem_Icc] at hmem
        have hsub : (m - 1) * (h - xk) + m * xk = (m - 1) * h + xk := by
          rw [Nat.mul_sub_left_distrib]
          have hle : (m - 1) * xk ≤ (m - 1) * h := Nat.mul_le_mul_left _ hxk
          have hm1 : (m - 1) * xk + xk = m * xk := by
            calc (m - 1) * xk + xk = (m - 1 + 1) * xk := by ring
            _ = m * xk := by rw [Nat.sub_add_cancel hm]
          omega
        omega
      · rintro ⟨xk, hxk, hs1, hs2⟩
        have hsub : (m - 1) * (h - xk) + m * xk = (m - 1) * h + xk := by
          rw [Nat.mul_sub_left_distrib]
          have hle : (m - 1) * xk ≤ (m - 1) * h := Nat.mul_le_mul_left _ hxk
          have hm1 : (m - 1) * xk + xk = m * xk := by
            calc (m - 1) * xk + xk = (m - 1 + 1) * xk := by ring
            _ = m * xk := by rw [Nat.sub_add_cancel hm]
          omega
        have hdiff_mem : s - m * xk ∈ indexSumSet (h - xk) m := by
          rw [ih (h - xk), Finset.mem_Icc]
          omega
        obtain ⟨y, hy, hysum⟩ := mem_indexSumSet_iff.mp hdiff_mem
        refine ⟨Fin.snoc y xk, ⟨xk, hxk, y, hy, rfl⟩, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        omega
    rw [hdecomp]
    have hbi := biUnion_Icc_nat_eq_Icc h (fun xk ↦ m * xk) (fun xk ↦ (m - 1) * h + xk)
      (fun xk _ ↦ Nat.mul_le_mul_left m (Nat.le_succ xk))
      (fun xk _ ↦ by omega)
      (fun xk hxk ↦ by
        rw [hasNoGap_iff]
        have hnat : m * (xk + 1) ≤ (m - 1) * h + xk + 1 := by
          have hle : (m - 1) * (xk + 1) ≤ (m - 1) * h := Nat.mul_le_mul_left _ (by omega)
          have hsplit : m * (xk + 1) = (m - 1) * (xk + 1) + (xk + 1) := by
            calc m * (xk + 1) = (m - 1 + 1) * (xk + 1) := by rw [Nat.sub_add_cancel hm]
            _ = (m - 1) * (xk + 1) + (xk + 1) := by ring
          omega
        exact_mod_cast hnat)
    rw [hbi]
    have htop : (m - 1) * h + h = (m + 1 - 1) * h := by
      calc (m - 1) * h + h = (m - 1 + 1) * h := by ring
      _ = m * h := by rw [Nat.sub_add_cancel hm]
      _ = (m + 1 - 1) * h := by simp
    rw [mul_zero, htop]

/-- Positive-integer specialization of `lemma_indexSumSet`. -/
theorem lemma_indexSumSet_pnat (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    indexSumSet h k = Finset.Icc 0 ((k - 1) * (h : ℕ)) :=
  lemma_indexSumSet (h : ℕ) hk

/-! ### 2. Arithmetic progressions of intervals and their $h$-fold sumsets -/

/-- The $\ell$-term arithmetic progression of translates of $[0, a - 1]$ with difference $b$:
$A = b * [0, \ell - 1] + [0, a - 1]$. -/
def intervalProgression (a b ℓ : ℕ) : Finset ℤ :=
  dilate (b : ℤ) (Finset.Icc 0 ((ℓ - 1 : ℕ) : ℤ)) + Finset.Icc 0 ((a - 1 : ℕ) : ℤ)

theorem intervalProgression_def (a b ℓ : ℕ) :
    intervalProgression a b ℓ =
      dilate (b : ℤ) (Finset.Icc 0 ((ℓ - 1 : ℕ) : ℤ)) + Finset.Icc 0 ((a - 1 : ℕ) : ℤ) := by
  rfl

@[simp] theorem mem_intervalProgression_iff {a b ℓ : ℕ} {x : ℤ} :
    x ∈ intervalProgression a b ℓ ↔
      ∃ j ∈ Finset.Icc (0 : ℤ) ((ℓ - 1 : ℕ) : ℤ),
        ∃ u ∈ Finset.Icc (0 : ℤ) ((a - 1 : ℕ) : ℤ), (b : ℤ) * j + u = x := by
  simp only [intervalProgression_def, Finset.mem_add, mem_dilate]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, u, hu, rfl⟩
    exact ⟨j, hj, u, hu, rfl⟩
  · rintro ⟨j, hj, u, hu, rfl⟩
    exact ⟨(b : ℤ) * j, ⟨j, hj, rfl⟩, u, hu, rfl⟩

/-- Decomposition `dilate b [0, N] + [0, M] = ⋃_{j ∈ [0, N]} [j * b, j * b + M]`. -/
private lemma dilate_Icc_add_Icc_eq_biUnion (b N M : ℕ) :
    dilate (b : ℤ) (Finset.Icc 0 (N : ℤ)) + Finset.Icc 0 (M : ℤ) =
      (Finset.Icc 0 (N : ℤ)).biUnion fun j ↦ Finset.Icc (j * (b : ℤ)) (j * (b : ℤ) + (M : ℤ)) := by
  ext x
  simp only [Finset.mem_add, mem_dilate, Finset.mem_Icc, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, u, ⟨hu0, huM⟩, rfl⟩
    exact ⟨j, hj, by linarith, by linarith⟩
  · rintro ⟨j, hj, hx1, hx2⟩
    exact ⟨(b : ℤ) * j, ⟨j, hj, rfl⟩, x - j * (b : ℤ), ⟨by linarith, by linarith⟩, by ring⟩

/-- Representation of `intervalProgression a b ℓ` as the union of translated intervals
$\bigcup_{j = 0}^{\ell - 1} [j b, j b + (a - 1)]$. -/
theorem intervalProgression_eq_biUnion (a b ℓ : ℕ) :
    intervalProgression a b ℓ =
      (Finset.Icc 0 ((ℓ - 1 : ℕ) : ℤ)).biUnion
        fun j ↦ Finset.Icc (j * (b : ℤ)) (j * (b : ℤ) + ((a - 1 : ℕ) : ℤ)) := by
  rw [intervalProgression_def, dilate_Icc_add_Icc_eq_biUnion]

/-- Indexed $1 \le j \le \ell$ form of `intervalProgression_eq_biUnion` matching
$\bigcup_{j = 1}^{\ell} ((j - 1) b + [0, a - 1])$ for $\ell \ge 1$. -/
theorem intervalProgression_eq_biUnion_one_le {a b ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    intervalProgression a b ℓ =
      (Finset.Icc 1 ℓ).biUnion
        fun j ↦ Finset.Icc (((j - 1 : ℕ) : ℤ) * (b : ℤ))
          (((j - 1 : ℕ) : ℤ) * (b : ℤ) + ((a - 1 : ℕ) : ℤ)) := by
  rw [intervalProgression_eq_biUnion]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj0, hj1⟩, hx⟩
    refine ⟨j.toNat + 1, ⟨by omega, by omega⟩, ?_⟩
    have hj_eq : (((j.toNat + 1 - 1 : ℕ) : ℤ)) = j := by omega
    rwa [hj_eq]
  · rintro ⟨j, ⟨hj1, hjℓ⟩, hx⟩
    exact ⟨((j - 1 : ℕ) : ℤ),
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le_sub_right hjℓ 1⟩, hx⟩

/-- Cardinality of `intervalProgression a b ℓ` when $1 \le a$, $1 \le \ell$, $k = a \ell$, and
$a \le b$. -/
theorem card_intervalProgression {k a b ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) (hk : k = a * ℓ)
    (hab : a ≤ b) :
    #(intervalProgression a b ℓ) = k := by
  rw [intervalProgression_eq_biUnion, Finset.card_biUnion]
  · have hterm : ∀ j ∈ Finset.Icc (0 : ℤ) ((ℓ - 1 : ℕ) : ℤ),
        #(Finset.Icc (j * (b : ℤ)) (j * (b : ℤ) + ((a - 1 : ℕ) : ℤ))) = a := by
      intro j _
      rw [Int.card_Icc]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc, smul_eq_mul]
    have hℓ_card : (((ℓ - 1 : ℕ) : ℤ) + 1 - 0).toNat = ℓ := by omega
    rw [hℓ_card, mul_comm, hk]
  · intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hstep : j₁ * (b : ℤ) + (b : ℤ) ≤ j₂ * (b : ℤ) := by
        have h1 : j₁ + 1 ≤ j₂ := by omega
        calc j₁ * (b : ℤ) + (b : ℤ) = (j₁ + 1) * (b : ℤ) := by ring
        _ ≤ j₂ * (b : ℤ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)
      have hab_int : ((a - 1 : ℕ) : ℤ) < (b : ℤ) := by omega
      linarith
    · exact hne rfl
    · have hstep : j₂ * (b : ℤ) + (b : ℤ) ≤ j₁ * (b : ℤ) := by
        have h1 : j₂ + 1 ≤ j₁ := by omega
        calc j₂ * (b : ℤ) + (b : ℤ) = (j₂ + 1) * (b : ℤ) := by ring
        _ ≤ j₁ * (b : ℤ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)
      have hab_int : ((a - 1 : ℕ) : ℤ) < (b : ℤ) := by omega
      linarith

/-- Multinomial union expansion for the $n$-fold sumset of a finite union:
$n \bullet (\bigcup_{j : \mathrm{Fin}\,\ell} F(j)) = \bigcup_{x \in \mathcal{X}_{n, \ell}}
\sum_{j : \mathrm{Fin}\,\ell} x_j \bullet F(j)$. -/
private lemma nsmul_biUnion_univ_eq_biUnion_simplex {ℓ : ℕ} (n : ℕ) (F : Fin ℓ → Finset ℤ) :
    n • (Finset.univ.biUnion F) =
      (simplex n ℓ).biUnion (fun x ↦ ∑ j : Fin ℓ, x j • F j) := by
  induction n with
  | zero =>
    ext z
    simp only [zero_nsmul, Finset.mem_zero, Finset.mem_biUnion, mem_simplex_iff]
    constructor
    · rintro rfl
      refine ⟨0, by simp, ?_⟩
      simp
    · rintro ⟨x, hx, hz⟩
      have hx0 : ∀ j, x j = 0 := fun j ↦ by
        have := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      simp only [hx0, zero_nsmul, Finset.sum_const_zero, Finset.mem_zero] at hz
      exact hz
  | succ m ih =>
    rw [succ_nsmul, ih]
    ext z
    simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_simplex_iff]
    constructor
    · rintro ⟨u, ⟨x, hx, hu⟩, v, ⟨j₀, hv⟩, rfl⟩
      set x' : Fin ℓ → ℕ := fun j ↦ x j + if j = j₀ then 1 else 0
      have hx'_sum : ∑ j : Fin ℓ, x' j = m + 1 := by
        simp only [x']
        rw [Finset.sum_add_distrib, hx, Finset.sum_ite_eq' Finset.univ j₀ (fun _ ↦ 1)]
        simp
      refine ⟨x', hx'_sum, ?_⟩
      have hsum_eq : (∑ j : Fin ℓ, x' j • F j) = (∑ j : Fin ℓ, x j • F j) + F j₀ := by
        have hterm : ∀ j : Fin ℓ,
            x' j • F j = x j • F j + (if j = j₀ then F j else 0) := by
          intro j
          dsimp [x']
          split_ifs with hjj
          · rw [succ_nsmul]
          · simp
        rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ j₀ F]
        simp
      rw [hsum_eq]
      exact Finset.add_mem_add hu hv
    · rintro ⟨x, hx, hz⟩
      have hex : ∃ j₀ : Fin ℓ, 0 < x j₀ := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ j : Fin ℓ, x j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
        omega
      obtain ⟨j₀, hj₀⟩ := hex
      set y : Fin ℓ → ℕ := fun j ↦ if j = j₀ then x j - 1 else x j
      have hy_sum : ∑ j : Fin ℓ, y j = m := by
        have hstep : ∑ j : Fin ℓ, (y j + if j = j₀ then 1 else 0) = ∑ j : Fin ℓ, x j := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [y]
          split_ifs with hjj
          · subst hjj; omega
          · omega
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀ (fun _ ↦ 1), hx] at hstep
        simp only [Finset.mem_univ, ↓reduceIte] at hstep
        omega
      have hsum_eq : (∑ j : Fin ℓ, x j • F j) = (∑ j : Fin ℓ, y j • F j) + F j₀ := by
        have hterm : ∀ j : Fin ℓ,
            x j • F j = y j • F j + (if j = j₀ then F j else 0) := by
          intro j
          dsimp [y]
          split_ifs with hjj
          · subst hjj
            have hx_eq : x j = (x j - 1) + 1 := by omega
            conv_lhs => rw [hx_eq, succ_nsmul]
          · simp
        rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ j₀ F]
        simp
      rw [hsum_eq] at hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      exact ⟨u, ⟨y, hy_sum, hu⟩, v, ⟨j₀, hv⟩, rfl⟩

/-- Finite sum of integer intervals $\sum_{j : \mathrm{Fin}\,\ell} [u_j, v_j] =
[\sum_j u_j, \sum_j v_j]$ when $u_j \le v_j$ for every $j$. -/
private lemma sum_Icc_int_fin {ℓ : ℕ} (u v : Fin ℓ → ℤ) (huv : ∀ j, u j ≤ v j) :
    (∑ j : Fin ℓ, Finset.Icc (u j) (v j)) = Finset.Icc (∑ j, u j) (∑ j, v j) := by
  induction ℓ with
  | zero =>
    simp; rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ih (fun i ↦ u i.castSucc) (fun i ↦ v i.castSucc) (fun i ↦ huv i.castSucc),
      PaperLib.Finset.Icc_add_Icc_int
        (Finset.sum_le_sum fun i _ ↦ huv i.castSucc) (huv (Fin.last m))]

/-- For $\ell \ge 1$ and $h \ge 1$, the $h$-fold sumset of
$A = b * [0, \ell - 1] + [0, a - 1]$ is $b * [0, h(\ell - 1)] + [0, h(a - 1)]$. -/
theorem pnatSumset_intervalProgression {a b ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : ℕ+) :
    Finset.pnatSumset h (intervalProgression a b ℓ) =
      dilate (b : ℤ) (Finset.Icc 0 (((h : ℕ) * (ℓ - 1) : ℕ) : ℤ)) +
        Finset.Icc 0 (((h : ℕ) * (a - 1) : ℕ) : ℤ) := by
  set L : Fin ℓ → Finset ℤ := fun j ↦
    Finset.Icc ((j : ℤ) * (b : ℤ)) ((j : ℤ) * (b : ℤ) + ((a - 1 : ℕ) : ℤ))
  have hA_eq : intervalProgression a b ℓ = Finset.univ.biUnion L := by
    rw [intervalProgression_eq_biUnion]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and, L]
    constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, hx⟩
      refine ⟨⟨z.toNat, by omega⟩, ?_⟩
      simp only [Int.toNat_of_nonneg hz0]
      exact hx
    · rintro ⟨j, hx⟩
      exact ⟨(j : ℤ), ⟨Nat.cast_nonneg _, by have := j.isLt; omega⟩, hx⟩
  rw [Finset.pnatSumset_eq_nsmul, hA_eq, nsmul_biUnion_univ_eq_biUnion_simplex (h : ℕ) L]
  have hsum_L : ∀ x ∈ simplex (h : ℕ) ℓ,
      (∑ j : Fin ℓ, x j • L j) =
        Finset.Icc ((b : ℤ) * ((∑ j : Fin ℓ, (j : ℕ) * x j : ℕ) : ℤ))
          ((b : ℤ) * ((∑ j : Fin ℓ, (j : ℕ) * x j : ℕ) : ℤ) +
            (((h : ℕ) * (a - 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [mem_simplex_iff] at hx
    have hterm : ∀ j : Fin ℓ,
        x j • L j =
          Finset.Icc ((x j : ℤ) * ((j : ℤ) * (b : ℤ)))
            ((x j : ℤ) * ((j : ℤ) * (b : ℤ) + ((a - 1 : ℕ) : ℤ))) := fun j ↦ by
      dsimp [L]
      exact PaperLib.Finset.nsmul_Icc_int (by linarith [Nat.cast_nonneg (α := ℤ) (a - 1)]) (x j)
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
      sum_Icc_int_fin _ _ (fun j ↦ by
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℤ) (a - 1)])
          (Nat.cast_nonneg _))]
    have hleft : (∑ j : Fin ℓ, (x j : ℤ) * ((j : ℤ) * (b : ℤ))) =
        (b : ℤ) * ((∑ j : Fin ℓ, (j : ℕ) * x j : ℕ) : ℤ) := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    have hright : (∑ j : Fin ℓ, (x j : ℤ) * ((j : ℤ) * (b : ℤ) + ((a - 1 : ℕ) : ℤ))) =
        (b : ℤ) * ((∑ j : Fin ℓ, (j : ℕ) * x j : ℕ) : ℤ) +
          (((h : ℕ) * (a - 1) : ℕ) : ℤ) := by
      have hsplit : (∑ j : Fin ℓ, (x j : ℤ) * ((j : ℤ) * (b : ℤ) + ((a - 1 : ℕ) : ℤ))) =
          (∑ j : Fin ℓ, (x j : ℤ) * ((j : ℤ) * (b : ℤ))) +
            (∑ j : Fin ℓ, (x j : ℤ) * ((a - 1 : ℕ) : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [hsplit, hleft, ← Finset.sum_mul]
      have hx_int : (∑ j : Fin ℓ, (x j : ℤ)) = ((h : ℕ) : ℤ) := by exact_mod_cast hx
      rw [hx_int]
      push_cast; ring
    rw [hleft, hright]
  have hbi_eq : (simplex (h : ℕ) ℓ).biUnion (fun x ↦ ∑ j : Fin ℓ, x j • L j) =
      (indexSumSet (h : ℕ) ℓ).biUnion (fun m ↦
        Finset.Icc ((b : ℤ) * (m : ℤ))
          ((b : ℤ) * (m : ℤ) + (((h : ℕ) * (a - 1) : ℕ) : ℤ))) := by
    ext z
    simp only [Finset.mem_biUnion, mem_indexSumSet_iff]
    constructor
    · rintro ⟨x, hx, hz⟩
      rw [hsum_L x hx] at hz
      exact ⟨∑ j : Fin ℓ, (j : ℕ) * x j, ⟨x, hx, rfl⟩, hz⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      refine ⟨x, hx, ?_⟩
      rwa [hsum_L x hx]
  rw [hbi_eq, lemma_indexSumSet (h : ℕ) hℓ, mul_comm (ℓ - 1) (h : ℕ),
    dilate_Icc_add_Icc_eq_biUnion]
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨m, hm, hz1, hz2⟩
    refine ⟨(m : ℤ), ⟨Nat.cast_nonneg m, by exact_mod_cast hm⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨j, ⟨hj0, hj1⟩, hz1, hz2⟩
    have hj_eq : ((j.toNat : ℤ)) = j := Int.toNat_of_nonneg hj0
    refine ⟨j.toNat, by omega, ?_, ?_⟩ <;> rw [hj_eq] <;> linarith

/-- Sumset cardinality of an interval progression in the contiguous regime $b \le (a - 1)h + 1$:
$hA = [0, b(\ell - 1)h + (a - 1)h]$ and $|hA| = (a + b(\ell - 1) - 1)h + 1$. -/
theorem card_pnatSumset_intervalProgression_le {a b ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) (h : ℕ+)
    (hb : b ≤ (a - 1) * (h : ℕ) + 1) :
    #(Finset.pnatSumset h (intervalProgression a b ℓ)) =
      (a + b * (ℓ - 1) - 1) * (h : ℕ) + 1 := by
  rw [pnatSumset_intervalProgression hℓ h, dilate_Icc_add_Icc_eq_biUnion]
  set N : ℕ := (h : ℕ) * (ℓ - 1)
  set M : ℕ := (h : ℕ) * (a - 1)
  have hbi : (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion
        (fun j ↦ Finset.Icc (j * (b : ℤ)) (j * (b : ℤ) + (M : ℤ))) =
      Finset.Icc 0 ((N : ℤ) * (b : ℤ) + (M : ℤ)) := by
    have h1 := biUnion_Icc_int_eq_Icc N (fun k ↦ (k : ℤ) * (b : ℤ))
      (fun k ↦ (k : ℤ) * (b : ℤ) + (M : ℤ))
      (fun k _ ↦ by
        have hk1 : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg b))
      (fun k _ ↦ by
        have hk1 : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_succ k
        exact add_le_add_left (mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg b)) _)
      (fun k _ ↦ by
        rw [hasNoGap_iff]
        have hbM : b ≤ M + 1 := by
          dsimp [M]; rw [mul_comm]; exact hb
        have hbM_int : (b : ℤ) ≤ (M : ℤ) + 1 := by exact_mod_cast hbM
        push_cast; linarith)
    have hcongr : (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion
          (fun j ↦ Finset.Icc (j * (b : ℤ)) (j * (b : ℤ) + (M : ℤ))) =
        (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion
          (fun j ↦
            Finset.Icc ((j.toNat : ℤ) * (b : ℤ)) ((j.toNat : ℤ) * (b : ℤ) + (M : ℤ))) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Int.toNat_of_nonneg hj.1]
    rw [hcongr, h1]
    simp
  rw [hbi, Int.card_Icc]
  have halg : N * b + M = (a + b * (ℓ - 1) - 1) * (h : ℕ) := by
    dsimp [N, M]
    have hsub : a + b * (ℓ - 1) - 1 = (a - 1) + b * (ℓ - 1) := by omega
    rw [hsub]
    ring
  have hpos : (0 : ℤ) ≤ (N : ℤ) * (b : ℤ) + (M : ℤ) + 1 := by positivity
  omega

/-- Sumset cardinality of an interval progression in the disjoint regime $b \ge h(a - 1) + 1$:
$|hA| = (a - 1)(\ell - 1) h^2 + (a + \ell - 2) h + 1$. -/
theorem card_pnatSumset_intervalProgression_ge {a b ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) (h : ℕ+)
    (hb : (h : ℕ) * (a - 1) + 1 ≤ b) :
    #(Finset.pnatSumset h (intervalProgression a b ℓ)) =
      (a - 1) * (ℓ - 1) * (h : ℕ) ^ 2 + (a + ℓ - 2) * (h : ℕ) + 1 := by
  rw [pnatSumset_intervalProgression hℓ h, dilate_Icc_add_Icc_eq_biUnion, Finset.card_biUnion]
  · set N : ℕ := (h : ℕ) * (ℓ - 1)
    set M : ℕ := (h : ℕ) * (a - 1)
    have hterm : ∀ j ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        #(Finset.Icc (j * (b : ℤ)) (j * (b : ℤ) + (M : ℤ))) = M + 1 := by
      intro j _
      rw [Int.card_Icc]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc, smul_eq_mul]
    have hN : ((N : ℤ) + 1 - 0).toNat = N + 1 := by omega
    rw [hN]
    dsimp [N, M]
    have hsub : a + ℓ - 2 = (a - 1) + (ℓ - 1) := by omega
    rw [hsub]
    ring
  · intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    have hb_int : (((h : ℕ) * (a - 1) : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast hb
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hstep : j₁ * (b : ℤ) + (b : ℤ) ≤ j₂ * (b : ℤ) := by
        have h1 : j₁ + 1 ≤ j₂ := by omega
        calc j₁ * (b : ℤ) + (b : ℤ) = (j₁ + 1) * (b : ℤ) := by ring
        _ ≤ j₂ * (b : ℤ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)
      linarith
    · exact hne rfl
    · have hstep : j₂ * (b : ℤ) + (b : ℤ) ≤ j₁ * (b : ℤ) := by
        have h1 : j₂ + 1 ≤ j₁ := by omega
        calc j₂ * (b : ℤ) + (b : ℤ) = (j₂ + 1) * (b : ℤ) := by ring
        _ ≤ j₁ * (b : ℤ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)
      linarith

/-- For positive integers $k, a, b, \ell$ with $k = a \ell$ and $a \le b$, and every
$h : \mathbb{N}_+$, setting $P = b * [0, \ell - 1]$, $A = P + [0, a - 1]$, and
$Q = b * [0, h(\ell - 1)]$, one has $|A| = k$, $hA = Q + [0, h(a - 1)]$, and the explicit
piecewise cardinality formula for $|hA|$. -/
theorem theorem_intervals {k a b ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) (hk : k = a * ℓ) (hab : a ≤ b)
    (h : ℕ+) :
    let P := dilate (b : ℤ) (Finset.Icc 0 ((ℓ - 1 : ℕ) : ℤ))
    let A := P + Finset.Icc 0 ((a - 1 : ℕ) : ℤ)
    let Q := dilate (b : ℤ) (Finset.Icc 0 (((h : ℕ) * (ℓ - 1) : ℕ) : ℤ))
    #A = k ∧
      Finset.pnatSumset h A = Q + Finset.Icc 0 (((h : ℕ) * (a - 1) : ℕ) : ℤ) ∧
      (b ≤ (a - 1) * (h : ℕ) + 1 →
        #(Finset.pnatSumset h A) = (a + b * (ℓ - 1) - 1) * (h : ℕ) + 1) ∧
      ((h : ℕ) * (a - 1) + 1 ≤ b →
        #(Finset.pnatSumset h A) =
          (a - 1) * (ℓ - 1) * (h : ℕ) ^ 2 + (a + ℓ - 2) * (h : ℕ) + 1) := by
  dsimp only
  rw [← intervalProgression_def]
  exact ⟨card_intervalProgression ha hℓ hk hab,
    pnatSumset_intervalProgression hℓ h,
    card_pnatSumset_intervalProgression_le ha hℓ h,
    card_pnatSumset_intervalProgression_ge ha hℓ h⟩

/-! ### 3. Corollaries on sumset size progressions and squares -/

/-- If $a, \ell \ge 1$ and $k = a \ell$, then $\mathcal{R}_{\mathbb{Z}}(h, k)$ contains the
arithmetic progression $\{(\ell - 1) h b + (a - 1) h + 1 : b \in [a, (a - 1) h + 1]\}$. -/
theorem corollary_intervals (h : ℕ+) {k a ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) (hk : k = a * ℓ) :
    {t : ℕ | ∃ b ∈ Set.Icc a ((a - 1) * (h : ℕ) + 1),
      t = (ℓ - 1) * (h : ℕ) * b + (a - 1) * (h : ℕ) + 1} ⊆ Finset.sumsetSizeSet ℤ h k := by
  rintro t ⟨b, ⟨hab, hb⟩, rfl⟩
  rw [Finset.mem_sumsetSizeSet_iff]
  refine ⟨intervalProgression a b ℓ, card_intervalProgression ha hℓ hk hab, ?_⟩
  rw [card_pnatSumset_intervalProgression_le ha hℓ h hb]
  have hsub : a + b * (ℓ - 1) - 1 = (a - 1) + b * (ℓ - 1) := by omega
  rw [hsub]
  ring

/-- For every `h : ℕ+`, $\mathcal{R}_{\mathbb{Z}}(h, 4)$ contains the $h$-term arithmetic
progression $\{b h + 1 : b \in [3, h + 2]\}$. -/
theorem corollary_Rh4 (h : ℕ+) :
    {t : ℕ | ∃ b ∈ Set.Icc 3 ((h : ℕ) + 2), t = b * (h : ℕ) + 1} ⊆
      Finset.sumsetSizeSet ℤ h 4 := by
  rintro _ ⟨b, ⟨hb3, hbh⟩, rfl⟩
  have hmem : b * (h : ℕ) + 1 ∈ {t : ℕ | ∃ b' ∈ Set.Icc 2 ((2 - 1) * (h : ℕ) + 1),
      t = (2 - 1) * (h : ℕ) * b' + (2 - 1) * (h : ℕ) + 1} := by
    refine ⟨b - 1, ⟨by omega, by omega⟩, ?_⟩
    have hb_eq : (b - 1) + 1 = b := by omega
    calc b * (h : ℕ) + 1 = ((b - 1) + 1) * (h : ℕ) + 1 := by rw [hb_eq]
    _ = (2 - 1) * (h : ℕ) * (b - 1) + (2 - 1) * (h : ℕ) + 1 := by ring
  exact corollary_intervals h (a := 2) (ℓ := 2) (by decide) (by decide) rfl hmem

/-- The arithmetic progression $\{b h + 1 : b \in [3, h + 2]\}$ in `corollary_Rh4` has exactly $h$
distinct terms. -/
theorem card_corollary_Rh4_progression (h : ℕ+) :
    #((Finset.Icc 3 ((h : ℕ) + 2)).image (fun b ↦ b * (h : ℕ) + 1)) = (h : ℕ) := by
  rw [Finset.card_image_of_injective _ (fun b₁ b₂ hEq ↦ by
    have hmul : b₁ * (h : ℕ) = b₂ * (h : ℕ) := Nat.add_right_cancel hEq
    exact Nat.eq_of_mul_eq_mul_right h.pos hmul), Nat.card_Icc]
  have hh : 1 ≤ (h : ℕ) := h.pos
  omega

/-- If $k = a^2$ with $a \ge 1$, then $((a - 1) h + 1)^2 \in \mathcal{R}_{\mathbb{Z}}(h, k)$. -/
theorem corollary_square (h : ℕ+) {k a : ℕ} (ha : 1 ≤ a) (hk : k = a ^ 2) :
    ((a - 1) * (h : ℕ) + 1) ^ 2 ∈ Finset.sumsetSizeSet ℤ h k := by
  set b : ℕ := (h : ℕ) * (a - 1) + 1
  have hab : a ≤ b := by
    dsimp [b]
    have hh : 1 ≤ (h : ℕ) := h.pos
    have hle : a - 1 ≤ (h : ℕ) * (a - 1) := Nat.le_mul_of_pos_left (a - 1) hh
    omega
  rw [Finset.mem_sumsetSizeSet_iff]
  refine ⟨intervalProgression a b a,
    card_intervalProgression ha ha (by rw [hk, sq]) hab, ?_⟩
  rw [card_pnatSumset_intervalProgression_ge ha ha h (le_refl b)]
  have hsub : a + a - 2 = 2 * (a - 1) := by omega
  rw [hsub]
  ring

end Papers.arxiv_2505_05329
