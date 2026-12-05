module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08213.ThresholdCompression

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antitone Degree-Sequence Inequalities for the Total Sigma Index

Algebraic and combinatorial inequalities for antitone threshold degree sequences used in
the proof of **Theorem 2.6 (`\label{paa}`, `\cite{m1}`)** in Section 2 of Hamoud and Kornosov
(`arXiv:2506.08213`):

1. **Antitone Young-diagram inequality (`antitone_young_ineq`)**: Double-counting weighted step
   differences $\lvert i - j \rvert (a_i - a_j)^2$ establishes
   $b \sum_{i < k} (2i + 1)a_i + k \sum_{i < k} a_i^2 \le k b c + c^2$.
2. **Threshold Zagreb bounds**: Upper bounds on $(n - k) M_1(G)$ and $k M_1(G)$ in terms of
   the cut-edge sum $c = \sum_{i < k} a_i$, complement sum $u = k(n - k) - c$, and tail deficit
   $m = (n - k) - a_{k - 1}$ (`threshold_zagreb_bound_le`, `threshold_zagreb_bound_ge`,
   `threshold_zagreb_bound_near_top_end`, `threshold_zagreb_bound_near_top_cheb`,
   `threshold_zagreb_bound_near_top_sq`, `threshold_zagreb_bound_antitone_le`).
3. **Small-order verification (`threshold_small_order_le`)**: Exact verification of Theorem 2.6
   for all threshold graphs on $3 \le n \le 14$ vertices.
-/

namespace Papers.arxiv_2506_08213

public section

open Finset SimpleGraph

/-! ### 1. Antitone Young-Diagram Inequality -/

section AntitoneYoung

private lemma sum_ico_step_eq {a d : ℕ} (δ : ℕ → ℤ) :
    (∑ r ∈ Finset.Ico a (a + (d + 1)), δ r) =
      (∑ r ∈ Finset.Ico a (a + d), δ r) + δ (a + d) := by
  have hico : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hico, Finset.sum_insert (by simp), add_comm]

private lemma sum_ico_odd_eq {a b : ℕ} (hab : a ≤ b) :
    (∑ r ∈ Finset.Ico a b, (2 * r + 1)) = b ^ 2 - a ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := sum_ico_step_eq (a := a) (d := d) (fun r ↦ ((2 * r + 1 : ℕ) : ℤ))
    have hnat : (∑ r ∈ Finset.Ico a (a + (d + 1)), (2 * r + 1)) =
        (∑ r ∈ Finset.Ico a (a + d), (2 * r + 1)) + (2 * (a + d) + 1) := by
      exact_mod_cast hstep
    rw [hnat, ih (Nat.le_add_right a d)]
    have ha2 : a ^ 2 ≤ (a + d) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right a d) 2
    have ha2' : a ^ 2 ≤ (a + (d + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right a (d + 1)) 2
    zify [ha2, ha2']
    ring

private lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β]
    (s1 : Finset γ) (s2 : Finset δ) (f : α → β → γ → δ → ℤ) :
    (∑ a : α, ∑ b : β, ∑ c ∈ s1, ∑ d ∈ s2, f a b c d) =
      ∑ c ∈ s1, ∑ d ∈ s2, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 : ∀ a : α, (∑ b : β, ∑ c ∈ s1, ∑ d ∈ s2, f a b c d) =
      ∑ c ∈ s1, ∑ d ∈ s2, ∑ b : β, f a b c d := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]

private lemma sum_two_mul_add_one_int (k : ℕ) :
    (∑ i : Fin k, (2 * (i.val : ℤ) + 1)) = (k : ℤ) ^ 2 := by
  have hnat : (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
    simpa using sum_ite_lt_two_mul_add_one k k le_rfl
  have hz : ((∑ i : Fin k, (2 * i.val + 1) : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  push_cast at hz
  exact hz

theorem antitone_young_ineq (k b : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ)
    (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ b) :
    b * (∑ i : Fin k, (2 * i.val + 1) * a i) + k * (∑ i : Fin k, a i ^ 2) ≤
      k * b * (∑ i : Fin k, a i) + (∑ i : Fin k, a i) ^ 2 := by
  zify
  let x : Fin k → ℤ := fun i ↦ (a i : ℤ)
  let C : ℤ := ∑ i : Fin k, x i
  let K : ℤ := (k : ℤ)
  let B : ℤ := (b : ℤ)
  have hx_nonneg : ∀ i : Fin k, 0 ≤ x i := fun i ↦ Nat.cast_nonneg _
  have hx_le_B : ∀ i : Fin k, x i ≤ B := fun i ↦ Nat.cast_le.mpr (ha_le i)
  have hx_anti : ∀ {i j : Fin k}, i ≤ j → x j ≤ x i := fun hij ↦ Nat.cast_le.mpr (ha_anti hij)
  let w : Fin k → ℤ := fun i ↦ 2 * (i.val : ℤ) + 1
  have hw_sum : (∑ i : Fin k, w i) = K ^ 2 := sum_two_mul_add_one_int k
  let absDiff : Fin k → Fin k → ℤ := fun i j ↦
    if i ≤ j then (j.val : ℤ) - (i.val : ℤ) else (i.val : ℤ) - (j.val : ℤ)
  let SW : ℤ := ∑ i : Fin k, ∑ j : Fin k, absDiff i j * (x i - x j) ^ 2
  have hupper_pair : ∀ i j : Fin k,
      2 * (absDiff i j * (x i - x j) ^ 2) ≤ B * (w j - w i) * (x i - x j) := by
    intro i j
    dsimp only [absDiff, w]
    split_ifs with hij
    · have hji : (0 : ℤ) ≤ (j.val : ℤ) - (i.val : ℤ) := by
        have : i.val ≤ j.val := hij; omega
      have hxd1 : 0 ≤ x i - x j := sub_nonneg.mpr (hx_anti hij)
      have hxd2 : x i - x j ≤ B := by linarith [hx_nonneg j, hx_le_B i]
      have hstep : 2 * ((j.val : ℤ) - (i.val : ℤ)) =
          (2 * (j.val : ℤ) + 1) - (2 * (i.val : ℤ) + 1) := by ring
      calc 2 * (((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2)
          = (2 * ((j.val : ℤ) - (i.val : ℤ))) * ((x i - x j) * (x i - x j)) := by ring
        _ ≤ (2 * ((j.val : ℤ) - (i.val : ℤ))) * (B * (x i - x j)) := by gcongr
        _ = B * ((2 * (j.val : ℤ) + 1) - (2 * (i.val : ℤ) + 1)) * (x i - x j) := by
            rw [hstep]; ring
    · have hij' : j ≤ i := le_of_not_ge hij
      have hji : (0 : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) := by
        have : j.val ≤ i.val := hij'; omega
      have hxd1 : 0 ≤ x j - x i := sub_nonneg.mpr (hx_anti hij')
      have hxd2 : x j - x i ≤ B := by linarith [hx_nonneg i, hx_le_B j]
      have hstep : 2 * ((i.val : ℤ) - (j.val : ℤ)) =
          (2 * (i.val : ℤ) + 1) - (2 * (j.val : ℤ) + 1) := by ring
      calc 2 * (((i.val : ℤ) - (j.val : ℤ)) * (x i - x j) ^ 2)
          = (2 * ((i.val : ℤ) - (j.val : ℤ))) * ((x j - x i) * (x j - x i)) := by ring
        _ ≤ (2 * ((i.val : ℤ) - (j.val : ℤ))) * (B * (x j - x i)) := by gcongr
        _ = B * ((2 * (j.val : ℤ) + 1) - (2 * (i.val : ℤ) + 1)) * (x i - x j) := by
            rw [hstep]; ring
  have hupper_sum : 2 * SW ≤ 2 * (B * K ^ 2 * C - K * B * ∑ i : Fin k, w i * x i) := by
    have hsum_le : 2 * SW ≤ ∑ i : Fin k, ∑ j : Fin k, B * (w j - w i) * (x i - x j) := by
      dsimp only [SW]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hupper_pair i j
    have hident : (∑ i : Fin k, ∑ j : Fin k, B * (w j - w i) * (x i - x j)) =
        2 * (B * K ^ 2 * C - K * B * ∑ i : Fin k, w i * x i) := by
      have hexp : ∀ i j : Fin k,
          B * (w j - w i) * (x i - x j) =
            B * (x i * w j) + B * (w i * x j) - B * (w i * x i) - B * (w j * x j) :=
        fun i j ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hw_sum]
      have hterm2 : (∑ i : Fin k, w i * (K * x i)) = K * ∑ i : Fin k, w i * x i := by
        have hcomm : ∀ i : Fin k, w i * (K * x i) = K * (w i * x i) := fun _ ↦ by ring
        simp_rw [hcomm, ← Finset.mul_sum]
      rw [hterm2]
      dsimp only [C, K]
      ring
    linarith
  let δ : ℕ → ℤ := fun r ↦ if hr : r + 1 < k then x ⟨r, by omega⟩ - x ⟨r + 1, hr⟩ else 0
  have hδ_nonneg : ∀ r : ℕ, 0 ≤ δ r := by
    intro r
    dsimp only [δ]
    split_ifs with hr
    · exact sub_nonneg.mpr (hx_anti (Fin.le_def.mpr (Nat.le_succ r)))
    · exact le_rfl
  have htele : ∀ {i j : Fin k}, i ≤ j →
      x i - x j = ∑ r ∈ Finset.Ico i.val j.val, δ r := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from hij)
    induction d generalizing j with
    | zero =>
      have heq : i = j := Fin.ext (by omega)
      subst heq
      simp
    | succ d ih =>
      have hj' : i.val + d < k := by omega
      let j' : Fin k := ⟨i.val + d, hj'⟩
      have hij' : i ≤ j' := Fin.le_def.mpr (Nat.le_add_right i.val d)
      have hj_val : j.val = i.val + (d + 1) := by omega
      rw [hj_val, sum_ico_step_eq δ, ← ih hij' rfl]
      have hδeq : δ (i.val + d) = x j' - x j := by
        dsimp only [δ]
        rw [dite_eq_left (by omega)]
        have hstep : (⟨i.val + d + 1, by omega⟩ : Fin k) = j :=
          Fin.ext (show i.val + d + 1 = j.val by omega)
        rw [hstep]
      rw [hδeq]
      dsimp [j']
      ring
  have hSW_symm : SW = 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
      ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2 := by
    have hsplit_inner : ∀ i : Fin k,
        (∑ j : Fin k, absDiff i j * (x i - x j) ^ 2) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
            ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ i ≤ j),
            ((i.val : ℤ) - (j.val : ℤ)) * (x i - x j) ^ 2) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun j ↦ i ≤ j)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [absDiff]
        rw [ite_eq_left (Finset.mem_filter.mp hj).2]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [absDiff]
        rw [ite_eq_right (Finset.mem_filter.mp hj).2]
    dsimp only [SW]
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ i ≤ j),
        ((i.val : ℤ) - (j.val : ℤ)) * (x i - x j) ^ 2) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
          ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i ≤ j
      · rcases eq_or_lt_of_le hij with rfl | hlt
        · simp
        · rw [ite_eq_left (not_le.mpr hlt), ite_eq_left hij]
          ring
      · rw [ite_eq_right (not_not.mpr (le_of_not_ge hij)), ite_eq_right hij]
    rw [hswap]
    ring
  have hsq_symm : (∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2) =
      2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (x i - x j) ^ 2 := by
    have hsplit_inner : ∀ i : Fin k,
        (∑ j : Fin k, (x i - x j) ^ 2) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (x i - x j) ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ i ≤ j), (x i - x j) ^ 2) :=
      fun i ↦ (Finset.sum_filter_add_sum_filter_not _ (fun j ↦ i ≤ j) _).symm
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ i ≤ j),
        (x i - x j) ^ 2) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (x i - x j) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i ≤ j
      · rcases eq_or_lt_of_le hij with rfl | hlt
        · simp
        · rw [ite_eq_left (not_le.mpr hlt), ite_eq_left hij]
          ring
      · rw [ite_eq_right (not_not.mpr (le_of_not_ge hij)), ite_eq_right hij]
    rw [hswap]
    ring
  let R := Finset.range (k - 1)
  have hico_sub : ∀ {i j : Fin k}, i ≤ j → Finset.Ico i.val j.val ⊆ R := by
    intro i j _ r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_range]
    have := j.isLt
    omega
  have hcomb_ge : K * (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
      (x i - x j) ^ 2) ≤
      2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
        ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2 := by
    have hexp_lhs : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
        (x i - x j) ^ 2) =
        ∑ r ∈ R, ∑ s ∈ R, δ r * δ s *
          ((Finset.univ.filter (fun p : Fin k × Fin k ↦
            p.1 ≤ p.2 ∧ r ∈ Finset.Ico p.1.val p.2.val ∧
              s ∈ Finset.Ico p.1.val p.2.val)).card : ℤ) := by
      have h1 : ∀ i j : Fin k, i ≤ j →
          (x i - x j) ^ 2 = ∑ r ∈ R, ∑ s ∈ R,
            if r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val then δ r * δ s else 0 := by
        intro i j hij
        rw [htele hij, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_subset (hico_sub hij) (fun r _ hr ↦ by simp [hr])]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← Finset.sum_subset (hico_sub hij) (fun s _ hs ↦ by simp [hs])]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ite_eq_left ⟨hr, hs⟩]
      have hstep1 : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
          (x i - x j) ^ 2) =
          ∑ i : Fin k, ∑ j : Fin k, ∑ r ∈ R, ∑ s ∈ R,
            if i ≤ j ∧ r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val
            then δ r * δ s else 0 := by
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i ≤ j
        · rw [ite_eq_left hij, h1 i j hij]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hrs : r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val
          · rw [ite_eq_left hrs, ite_eq_left ⟨hij, hrs⟩]
          · rw [ite_eq_right hrs, ite_eq_right (fun h ↦ hrs h.2)]
        · rw [ite_eq_right hij]
          symm
          refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
          rw [ite_eq_right (fun h ↦ hij h.1)]
      rw [hstep1, sum_comm4 R R]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have hcard_sum : ((Finset.univ.filter (fun p : Fin k × Fin k ↦
          p.1 ≤ p.2 ∧ r ∈ Finset.Ico p.1.val p.2.val ∧
            s ∈ Finset.Ico p.1.val p.2.val)).card : ℤ) =
          ∑ i : Fin k, ∑ j : Fin k,
            if i ≤ j ∧ r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val
            then (1 : ℤ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hcard_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hexp_rhs : (2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
        ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2) =
        ∑ r ∈ R, ∑ s ∈ R, δ r * δ s *
          (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦
            p.1 ≤ p.2 ∧ r ∈ Finset.Ico p.1.val p.2.val ∧ s ∈ Finset.Ico p.1.val p.2.val),
            2 * ((p.2.val : ℤ) - (p.1.val : ℤ))) := by
      have h1 : ∀ i j : Fin k, i ≤ j →
          2 * ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2 = ∑ r ∈ R, ∑ s ∈ R,
            if r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val
            then δ r * δ s * (2 * ((j.val : ℤ) - (i.val : ℤ))) else 0 := by
        intro i j hij
        rw [htele hij, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_subset (hico_sub hij) (fun r _ hr ↦ by simp [hr])]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← Finset.sum_subset (hico_sub hij) (fun s _ hs ↦ by simp [hs])]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ite_eq_left ⟨hr, hs⟩]
        ring
      have hstep1 : (2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
          ((j.val : ℤ) - (i.val : ℤ)) * (x i - x j) ^ 2) =
          ∑ i : Fin k, ∑ j : Fin k, ∑ r ∈ R, ∑ s ∈ R,
            if i ≤ j ∧ r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val
            then δ r * δ s * (2 * ((j.val : ℤ) - (i.val : ℤ))) else 0 := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i ≤ j
        · rw [ite_eq_left hij, ← mul_assoc, h1 i j hij]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hrs : r ∈ Finset.Ico i.val j.val ∧ s ∈ Finset.Ico i.val j.val
          · rw [ite_eq_left hrs, ite_eq_left ⟨hij, hrs⟩]
          · rw [ite_eq_right hrs, ite_eq_right (fun h ↦ hrs h.2)]
        · rw [ite_eq_right hij]
          symm
          refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
          rw [ite_eq_right (fun h ↦ hij h.1)]
      rw [hstep1, sum_comm4 R R]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hexp_lhs, hexp_rhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hrk : r < k - 1 := Finset.mem_range.mp hr
    have hsk : s < k - 1 := Finset.mem_range.mp hs
    let lo := min r s
    let hi := max r s
    have hlohi : lo ≤ hi := by dsimp [lo, hi]; omega
    have hhi_lt : hi < k - 1 := by dsimp [hi]; omega
    let P := Finset.univ.filter (fun p : Fin k × Fin k ↦
      p.1 ≤ p.2 ∧ r ∈ Finset.Ico p.1.val p.2.val ∧ s ∈ Finset.Ico p.1.val p.2.val)
    let Q := Finset.Iic lo ×ˢ Finset.Ico (hi + 1) k
    have hPQ : P.card = Q.card := by
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val))
        (fun p hp ↦ ?_)
        (fun p1 _ p2 _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
        (fun q hq ↦ ?_)
      · obtain ⟨_, hr_ico, hs_ico⟩ := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_Ico] at hr_ico hs_ico
        refine Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ?_, Finset.mem_Ico.mpr ⟨?_, p.2.isLt⟩⟩
        · dsimp [lo]; omega
        · dsimp [hi]; omega
      · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        rw [Finset.mem_Iic] at hq1
        rw [Finset.mem_Ico] at hq2
        refine ⟨(⟨q.1, by omega⟩, ⟨q.2, hq2.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩,
            Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩⟩, rfl⟩
        · change q.1 ≤ q.2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
    have hPQ_sum : (∑ p ∈ P, 2 * ((p.2.val : ℤ) - (p.1.val : ℤ))) =
        ∑ q ∈ Q, 2 * ((q.2 : ℤ) - (q.1 : ℤ)) := by
      refine Finset.sum_bij (fun p _ ↦ (p.1.val, p.2.val))
        (fun p hp ↦ ?_)
        (fun p1 _ p2 _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
        (fun q hq ↦ ?_)
        (fun _ _ ↦ rfl)
      · obtain ⟨_, hr_ico, hs_ico⟩ := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_Ico] at hr_ico hs_ico
        refine Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ?_, Finset.mem_Ico.mpr ⟨?_, p.2.isLt⟩⟩
        · dsimp [lo]; omega
        · dsimp [hi]; omega
      · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        rw [Finset.mem_Iic] at hq1
        rw [Finset.mem_Ico] at hq2
        refine ⟨(⟨q.1, by omega⟩, ⟨q.2, hq2.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩,
            Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩⟩, rfl⟩
        · change q.1 ≤ q.2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
        · dsimp only; dsimp only [lo, hi] at hq1 hq2; omega
    have hQ_card : (Q.card : ℤ) = ((lo : ℤ) + 1) * ((k : ℤ) - 1 - (hi : ℤ)) := by
      dsimp only [Q]
      rw [Finset.card_product, Nat.card_Iic, Nat.card_Ico, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    have hQ_sum : (∑ q ∈ Q, 2 * ((q.2 : ℤ) - (q.1 : ℤ))) =
        ((lo : ℤ) + 1) * ((k : ℤ) - 1 - (hi : ℤ)) * ((k : ℤ) + ((hi : ℤ) - (lo : ℤ))) := by
      dsimp only [Q]
      rw [Finset.sum_product]
      have hinner : ∀ a ∈ Finset.Iic lo,
          (∑ b ∈ Finset.Ico (hi + 1) k, 2 * ((b : ℤ) - (a : ℤ))) =
            ((k : ℤ) - 1 - (hi : ℤ)) * ((hi : ℤ) + (k : ℤ) - 2 * (a : ℤ)) := by
        intro a _
        have hnat_sum := sum_ico_odd_eq (show hi + 1 ≤ k by omega)
        have hstep : ∀ b : ℕ, 2 * ((b : ℤ) - (a : ℤ)) =
            ((2 * b + 1 : ℕ) : ℤ) - (2 * (a : ℤ) + 1) := fun b ↦ by push_cast; ring
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hnat_cast : (∑ b ∈ Finset.Ico (hi + 1) k, ((2 * b + 1 : ℕ) : ℤ)) =
            (k : ℤ) ^ 2 - ((hi : ℤ) + 1) ^ 2 := by
          have hle_sq : (hi + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
          exact_mod_cast hnat_sum
        rw [hnat_cast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have houter : (∑ a ∈ Finset.Iic lo, ((hi : ℤ) + (k : ℤ) - 2 * (a : ℤ))) =
          ((lo : ℤ) + 1) * ((k : ℤ) + ((hi : ℤ) - (lo : ℤ))) := by
        have hnat_sum : ∑ a ∈ Finset.Iic lo, (2 * a + 1) = (lo + 1) ^ 2 := by
          have hiic_eq : Finset.Iic lo = Finset.Ico 0 (lo + 1) := by
            ext x; simp only [Finset.mem_Iic, Finset.mem_Ico]; omega
          rw [hiic_eq, sum_ico_odd_eq (Nat.zero_le (lo + 1))]
          simp
        have hstep : ∀ a : ℕ, ((hi : ℤ) + (k : ℤ) - 2 * (a : ℤ)) =
            ((hi : ℤ) + (k : ℤ) + 1) - ((2 * a + 1 : ℕ) : ℤ) := fun a ↦ by push_cast; ring
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
        have hnat_cast : (∑ a ∈ Finset.Iic lo, ((2 * a + 1 : ℕ) : ℤ)) = ((lo : ℤ) + 1) ^ 2 := by
          exact_mod_cast hnat_sum
        rw [hnat_cast, Nat.cast_add, Nat.cast_one]
        ring
      rw [houter]
      ring
    rw [hPQ, hPQ_sum, hQ_card, hQ_sum]
    have hδrs : 0 ≤ δ r * δ s := mul_nonneg (hδ_nonneg r) (hδ_nonneg s)
    have hlo_nonneg : (0 : ℤ) ≤ (lo : ℤ) + 1 := by positivity
    have hhi_nonneg : (0 : ℤ) ≤ (k : ℤ) - 1 - (hi : ℤ) := by omega
    have hdiff_nonneg : (0 : ℤ) ≤ (hi : ℤ) - (lo : ℤ) := by omega
    have hA_nonneg : (0 : ℤ) ≤ ((lo : ℤ) + 1) * ((k : ℤ) - 1 - (hi : ℤ)) :=
      mul_nonneg hlo_nonneg hhi_nonneg
    have hstep_le : (k : ℤ) * (((lo : ℤ) + 1) * ((k : ℤ) - 1 - (hi : ℤ))) ≤
        ((lo : ℤ) + 1) * ((k : ℤ) - 1 - (hi : ℤ)) * ((k : ℤ) + ((hi : ℤ) - (lo : ℤ))) := by
      nlinarith
    dsimp only [K]
    have hmul_rs := mul_le_mul_of_nonneg_left hstep_le hδrs
    linarith
  have hlower_sum : K ^ 2 * (∑ i : Fin k, x i ^ 2) - K * C ^ 2 ≤ SW := by
    have hsq_alg : (∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2) =
        2 * K * (∑ i : Fin k, x i ^ 2) - 2 * C ^ 2 := by
      have hexp : ∀ i j : Fin k, (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * x i * x j :=
        fun i j ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hkx : (∑ j : Fin k, (k : ℤ) * x j ^ 2) = (k : ℤ) * ∑ j : Fin k, x j ^ 2 :=
        (Finset.mul_sum ..).symm
      have h2x : (∑ i : Fin k, 2 * x i) = 2 * C := (Finset.mul_sum ..).symm
      rw [hkx, h2x]
      dsimp only [C, K]
      ring
    have hKsq : K ^ 2 = K * K := sq K
    rw [hKsq]
    nlinarith [hSW_symm, hsq_symm, hcomb_ge, hsq_alg]
  have hK_pos : (0 : ℤ) < K := by dsimp [K]; omega
  have hcancel : K * (B * (∑ i : Fin k, w i * x i) + K * (∑ i : Fin k, x i ^ 2)) ≤
      K * (K * B * C + C ^ 2) := by
    nlinarith [hupper_sum, hlower_sum]
  exact le_of_mul_le_mul_left hcancel hK_pos

theorem threshold_zagreb_bound_le (n k : ℕ) (hk1 : 1 ≤ k) (hkb : k ≤ n - k)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    (n - k) * M1 ≤ (n - k) * (k * (k - 1) ^ 2 + (n + k - 2) * (∑ i : Fin k, a i)) +
      (∑ i : Fin k, a i) ^ 2 := by
  let b := n - k
  let c := ∑ i : Fin k, a i
  have hy := antitone_young_ineq k b hk1 a ha_anti ha_le
  have hsq_le : ∑ i : Fin k, a i ^ 2 ≤ b * c := by
    calc ∑ i : Fin k, a i ^ 2
        ≤ ∑ i : Fin k, b * a i := Finset.sum_le_sum fun i _ ↦ by
            rw [sq]; exact Nat.mul_le_mul_right (a i) (ha_le i)
      _ = b * c := by rw [← Finset.mul_sum]
  have hdiff_mul : (b - k) * (∑ i : Fin k, a i ^ 2) ≤ (b - k) * (b * c) :=
    Nat.mul_le_mul_left (b - k) hsq_le
  have hsub_add : b * (∑ i : Fin k, a i ^ 2) =
      k * (∑ i : Fin k, a i ^ 2) + (b - k) * (∑ i : Fin k, a i ^ 2) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hkb]
  have hcoeff : b * (2 * (k - 1) * c + k * c + (b - k) * c) =
      b * ((n + k - 2) * c) := by
    congr 1
    zify [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ n + k by omega),
      Nat.cast_sub (show k ≤ b by exact hkb), Nat.cast_sub (show k ≤ n by omega)]
    dsimp [b]
    rw [Nat.cast_sub (show k ≤ n by omega)]
    ring
  calc b * M1
      = b * (k * (k - 1) ^ 2 + 2 * (k - 1) * c) +
          (k * (∑ i : Fin k, a i ^ 2) + (b - k) * (∑ i : Fin k, a i ^ 2)) +
          b * (∑ i : Fin k, (2 * i.val + 1) * a i) := by
        rw [hM1, ← hsub_add]; ring
    _ = b * (k * (k - 1) ^ 2 + 2 * (k - 1) * c) +
          (b * (∑ i : Fin k, (2 * i.val + 1) * a i) + k * (∑ i : Fin k, a i ^ 2)) +
          (b - k) * (∑ i : Fin k, a i ^ 2) := by ring
    _ ≤ b * (k * (k - 1) ^ 2 + 2 * (k - 1) * c) + (k * b * c + c ^ 2) + (b - k) * (b * c) := by
        gcongr
    _ = b * (k * (k - 1) ^ 2) + b * (2 * (k - 1) * c + k * c + (b - k) * c) + c ^ 2 := by ring
    _ = b * (k * (k - 1) ^ 2 + (n + k - 2) * c) + c ^ 2 := by
        rw [hcoeff]; ring

private lemma sum_sub_eq_sub_sum {k b : ℕ} (a d : Fin k → ℕ)
    (had : ∀ i : Fin k, a i + d i = b) :
    ∑ i : Fin k, d i = k * b - ∑ i : Fin k, a i := by
  have hsum_ad : (∑ i : Fin k, a i) + (∑ i : Fin k, d i) = k * b := by
    rw [← Finset.sum_add_distrib]
    simp_rw [had]
    simp
  omega

private lemma sum_sq_le_mul_of_le {k m u : ℕ} (d : Fin k → ℕ)
    (hd_le : ∀ i : Fin k, d i ≤ m) (hu_eq : ∑ i : Fin k, d i = u) :
    ∑ i : Fin k, d i ^ 2 ≤ m * u := by
  calc ∑ i : Fin k, d i ^ 2
      ≤ ∑ i : Fin k, m * d i := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]; exact Nat.mul_le_mul_right (d i) (hd_le i)
    _ = m * (∑ i : Fin k, d i) := (Finset.mul_sum ..).symm
    _ = m * u := by rw [hu_eq]

private lemma sum_sq_add_two_mul_eq {k b u : ℕ} (a d : Fin k → ℕ)
    (had : ∀ i : Fin k, a i + d i = b) (hu_eq : ∑ i : Fin k, d i = u) :
    (∑ i : Fin k, a i ^ 2) + 2 * b * u = k * b ^ 2 + ∑ i : Fin k, d i ^ 2 := by
  have hterm : ∀ i : Fin k, a i ^ 2 + 2 * b * d i = b ^ 2 + d i ^ 2 := by
    intro i
    have h1 := had i
    zify at h1 ⊢
    have hsq : ((a i : ℤ) + (d i : ℤ)) ^ 2 = (b : ℤ) ^ 2 := by rw [h1]
    linarith [show ((a i : ℤ) + (d i : ℤ)) ^ 2 =
      (a i : ℤ) ^ 2 + 2 * (a i : ℤ) * (d i : ℤ) + (d i : ℤ) ^ 2 by ring,
      show 2 * (b : ℤ) * (d i : ℤ) =
        2 * (a i : ℤ) * (d i : ℤ) + 2 * (d i : ℤ) ^ 2 by rw [← h1]; ring]
  calc (∑ i : Fin k, a i ^ 2) + 2 * b * u
      = ∑ i : Fin k, (a i ^ 2 + 2 * b * d i) := by
          rw [← hu_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin k, (b ^ 2 + d i ^ 2) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = k * b ^ 2 + ∑ i : Fin k, d i ^ 2 := by simp [Finset.sum_add_distrib]

private lemma sum_odd_mul_add_eq {k b : ℕ} (a d : Fin k → ℕ)
    (had : ∀ i : Fin k, a i + d i = b) :
    (∑ i : Fin k, (2 * i.val + 1) * a i) + (∑ i : Fin k, (2 * i.val + 1) * d i) = k ^ 2 * b := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin k,
      (2 * i.val + 1) * a i + (2 * i.val + 1) * d i = (2 * i.val + 1) * b := by
    intro i; rw [← Nat.mul_add, had i]
  simp_rw [hterm, ← Finset.sum_mul]
  have hnat : (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
    simpa using sum_ite_lt_two_mul_add_one k k le_rfl
  rw [hnat]

theorem threshold_zagreb_bound_le_with_m (n k : ℕ) (hk1 : 1 ≤ k) (hkb : k ≤ n - k)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    let c := ∑ i : Fin k, a i
    let u := k * (n - k) - c
    let m := (n - k) - a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
    ((n - k : ℕ) : ℤ) * (M1 : ℤ) ≤
      ((n - k : ℕ) : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + ((n : ℤ) + (k : ℤ) - 2) * (c : ℤ)) +
        (c : ℤ) ^ 2 -
        (((n - k : ℕ) : ℤ) - (k : ℤ)) * (((n - k : ℕ) : ℤ) - (m : ℤ)) * (u : ℤ) := by
  intro c u m
  let b := n - k
  let d : Fin k → ℕ := fun i ↦ b - a i
  have had : ∀ i : Fin k, a i + d i = b := fun i ↦ Nat.add_sub_of_le (ha_le i)
  have hd_mono : Monotone d := fun i j hij ↦ Nat.sub_le_sub_left (ha_anti hij) b
  have hd_le_m : ∀ i : Fin k, d i ≤ m := fun i ↦
    hd_mono (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.isLt))
  have hca_le : c ≤ k * b := by
    calc c ≤ ∑ _ : Fin k, b := Finset.sum_le_sum fun i _ ↦ ha_le i
      _ = k * b := by simp
  have hu_eq : ∑ i : Fin k, d i = u := sum_sub_eq_sub_sum a d had
  have hdsq_le := sum_sq_le_mul_of_le d hd_le_m hu_eq
  have hsq_id := sum_sq_add_two_mul_eq a d had hu_eq
  have hcu_z : (c : ℤ) + (u : ℤ) = (k : ℤ) * (b : ℤ) := by
    have hnat : c + u = k * b := by dsimp only [c, u, b] at hca_le ⊢; omega
    exact_mod_cast hnat
  have hsq_le : (∑ i : Fin k, (a i : ℤ) ^ 2) ≤
      (b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ) := by
    zify at hdsq_le hsq_id
    have hkb_eq : (k : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ) * (u : ℤ) + (m : ℤ) * (u : ℤ) =
        (b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ) := by
      have hcb : (c : ℤ) = (k : ℤ) * (b : ℤ) - (u : ℤ) := by linarith
      rw [hcb]
      ring
    linarith
  have hy := antitone_young_ineq k b hk1 a ha_anti ha_le
  have hy_z : ((b : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
      (k : ℤ) * (∑ i : Fin k, (a i : ℤ) ^ 2)) ≤ (k : ℤ) * (b : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
    exact_mod_cast hy
  have hc_cast : (c : ℤ) = ∑ i : Fin k, (a i : ℤ) := by
    dsimp only [c]; push_cast; rfl
  have hM1_z : (M1 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * (c : ℤ) +
      (∑ i : Fin k, (a i : ℤ) ^ 2) + (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) := by
    zify [hk1] at hM1
    rw [← hc_cast] at hM1
    exact hM1
  have hbk_z : (0 : ℤ) ≤ (b : ℤ) - (k : ℤ) := by
    dsimp only [b]; zify [show k ≤ n by omega]; omega
  have hstep : ((b : ℤ) - (k : ℤ)) * (∑ i : Fin k, (a i : ℤ) ^ 2) ≤
      ((b : ℤ) - (k : ℤ)) * ((b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ)) :=
    mul_le_mul_of_nonneg_left hsq_le hbk_z
  have hbnk : (b : ℤ) + 2 * (k : ℤ) - 2 = (n : ℤ) + (k : ℤ) - 2 := by
    dsimp only [b]; zify [show k ≤ n by omega]; ring
  have hb_cast : ((n - k : ℕ) : ℤ) = (b : ℤ) := rfl
  rw [hb_cast, ← hbnk]
  have hdecomp : (b : ℤ) * (M1 : ℤ) =
      (b : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * (c : ℤ)) +
      ((b : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
        (k : ℤ) * (∑ i : Fin k, (a i : ℤ) ^ 2)) +
      ((b : ℤ) - (k : ℤ)) * (∑ i : Fin k, (a i : ℤ) ^ 2) := by
    rw [hM1_z]; ring
  have hrhs_id : (b : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * (c : ℤ)) +
      ((k : ℤ) * (b : ℤ) * (c : ℤ) + (c : ℤ) ^ 2) +
      ((b : ℤ) - (k : ℤ)) * ((b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ)) =
      (b : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + ((b : ℤ) + 2 * (k : ℤ) - 2) * (c : ℤ)) +
        (c : ℤ) ^ 2 - ((b : ℤ) - (k : ℤ)) * ((b : ℤ) - (m : ℤ)) * (u : ℤ) := by
    ring
  linarith

theorem threshold_zagreb_bound_ge (n k : ℕ) (hk1 : 1 ≤ k) (hbk : n - k ≤ k)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    k * M1 ≤ k * (k * (k - 1) ^ 2 + (3 * k - 2) * (∑ i : Fin k, a i)) +
      (∑ i : Fin k, a i) ^ 2 := by
  let b := n - k
  let c := ∑ i : Fin k, a i
  have hy := antitone_young_ineq k b hk1 a ha_anti ha_le
  have hcheb : (∑ i : Fin k, (2 * i.val + 1) * a i) ≤ k * c := by
    zify
    let x : Fin k → ℤ := fun i ↦ (a i : ℤ)
    let w : Fin k → ℤ := fun i ↦ 2 * (i.val : ℤ) + 1
    have hw_sum : (∑ i : Fin k, w i) = (k : ℤ) ^ 2 := sum_two_mul_add_one_int k
    have hnonpos : (∑ i : Fin k, ∑ j : Fin k, (w i - w j) * (x i - x j)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      by_cases hij : i ≤ j
      · have hw_le : w i ≤ w j := by dsimp [w]; have : i.val ≤ j.val := hij; omega
        have hx_le : x j ≤ x i := Nat.cast_le.mpr (ha_anti hij)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw_le) (sub_nonneg.mpr hx_le)
      · have hij' : j ≤ i := le_of_not_ge hij
        have hw_le : w j ≤ w i := by dsimp [w]; have : j.val ≤ i.val := hij'; omega
        have hx_le : x i ≤ x j := Nat.cast_le.mpr (ha_anti hij')
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw_le) (sub_nonpos.mpr hx_le)
    have hexp : ∀ i j : Fin k, (w i - w j) * (x i - x j) =
        w i * x i + w j * x j - w i * x j - w j * x i := fun i j ↦ by ring
    have hsum_id : (∑ i : Fin k, ∑ j : Fin k, (w i - w j) * (x i - x j)) =
        2 * (k : ℤ) * (∑ i : Fin k, w i * x i) - 2 * (k : ℤ) ^ 2 * ((c : ℕ) : ℤ) := by
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hw_sum]
      have hkx : (∑ j : Fin k, w j * ((k : ℤ) * x j)) = (k : ℤ) * ∑ j : Fin k, w j * x j := by
        have hcomm : ∀ j : Fin k, w j * ((k : ℤ) * x j) = (k : ℤ) * (w j * x j) := fun _ ↦ by ring
        simp_rw [hcomm, ← Finset.mul_sum]
      have hkc : ((c : ℕ) : ℤ) = ∑ i : Fin k, x i := by dsimp only [c, x]; push_cast; rfl
      rw [hkx, ← Finset.mul_sum, ← hkc]
      ring
    have hk_pos : (0 : ℤ) < 2 * (k : ℤ) := by omega
    have hmul_le : (2 * (k : ℤ)) * (∑ i : Fin k, w i * x i) ≤
        (2 * (k : ℤ)) * ((k : ℤ) * ((c : ℕ) : ℤ)) := by
      linarith
    exact le_of_mul_le_mul_left hmul_le hk_pos
  have hy_z : ((b * (∑ i : Fin k, (2 * i.val + 1) * a i) + k * (∑ i : Fin k, a i ^ 2) : ℕ) : ℤ) ≤
      ((k * b * c + c ^ 2 : ℕ) : ℤ) := Nat.cast_le.mpr hy
  have hcheb_z : ((∑ i : Fin k, (2 * i.val + 1) * a i : ℕ) : ℤ) ≤ ((k * c : ℕ) : ℤ) :=
    Nat.cast_le.mpr hcheb
  have hM1_z : (M1 : ℤ) =
      ((k * (k - 1) ^ 2 + 2 * (k - 1) * c + (∑ i : Fin k, a i ^ 2) +
        (∑ i : Fin k, (2 * i.val + 1) * a i) : ℕ) : ℤ) := congrArg Nat.cast hM1
  have hc_cast : (c : ℤ) = ∑ i : Fin k, (a i : ℤ) := by
    dsimp only [c]; push_cast; rfl
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hy_z hcheb_z hM1_z
  have hbk_z : (b : ℤ) ≤ (k : ℤ) := Nat.cast_le.mpr hbk
  have hstep_cheb : ((k : ℤ) - (b : ℤ)) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) ≤
      ((k : ℤ) - (b : ℤ)) * ((k : ℤ) * (c : ℤ)) :=
    mul_le_mul_of_nonneg_left hcheb_z (sub_nonneg.mpr hbk_z)
  zify [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ 3 * k by omega)]
  rw [← hc_cast]
  nlinarith

theorem threshold_zagreb_bound_ge_refined (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hbk : n - k ≤ k) (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    let b := n - k
    let c := ∑ i : Fin k, a i
    let extra := if c ≤ k then c ^ 2 else if c ≤ 2 * k then k ^ 2 + (c - k) ^ 2 else k * c
    k * M1 ≤ k * (k * (k - 1) ^ 2 + (n + k - 2) * c) + c ^ 2 + (k - b) * extra := by
  intro b c extra
  have hb1 : 1 ≤ b := by dsimp [b]; omega
  have hy := antitone_young_ineq k b hk1 a ha_anti ha_le
  let s : ℕ → ℕ := fun r ↦ (Finset.univ.filter fun i : Fin k ↦ r < a i).card
  have hs_anti : Antitone s := fun r₁ r₂ hr ↦
    Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt hr hi
  have hs_le : ∀ r : ℕ, s r ≤ k := fun r ↦
    (Finset.card_filter_le _ _).trans (by simp)
  have hiff : ∀ (r : ℕ) (i : Fin k), r < a i ↔ i.val < s r := by
    intro r i
    constructor
    · intro hr
      have hsub : Finset.univ.filter (fun i' : Fin k ↦ i'.val ≤ i.val) ⊆
          Finset.univ.filter (fun i' : Fin k ↦ r < a i') := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        exact lt_of_lt_of_le hr (ha_anti hi')
      have hcard : (Finset.univ.filter (fun i' : Fin k ↦ i'.val ≤ i.val)).card =
          (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij
          (fun i' _ ↦ i'.val)
          (fun i' hi' ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            exact Finset.mem_range.mpr (by omega))
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun x hx ↦ ?_)
        have hx' := Finset.mem_range.mp hx
        have hi_lt := i.isLt
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [Finset.card_range] at hcard
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      dsimp only [s]
      omega
    · intro hi
      by_contra hnot
      have hle_r : a i ≤ r := Nat.not_lt.mp hnot
      have hsub : Finset.univ.filter (fun i' : Fin k ↦ r < a i') ⊆
          Finset.univ.filter (fun i' : Fin k ↦ i'.val < i.val) := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        by_contra hi'_ge
        have hii' : i ≤ i' := Fin.le_iff_val_le_val.mpr (Nat.not_lt.mp hi'_ge)
        have := ha_anti hii'
        omega
      have hcard : (Finset.univ.filter (fun i' : Fin k ↦ i'.val < i.val)).card =
          (Finset.range i.val).card := by
        refine Finset.card_bij
          (fun i' _ ↦ i'.val)
          (fun i' hi' ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            exact Finset.mem_range.mpr hi')
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun x hx ↦ ?_)
        have hx' := Finset.mem_range.mp hx
        have hi_lt := i.isLt
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx'
      rw [Finset.card_range] at hcard
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      dsimp only [s] at hi
      omega
  have hfilter_a : ∀ i : Fin k,
      (Finset.range b).filter (fun r ↦ r < a i) = Finset.range (a i) := by
    intro i
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    have hai := ha_le i
    dsimp only [b]
    omega
  have hs_sum : (∑ r ∈ Finset.range b, s r) = c := by
    have h1 : (∑ r ∈ Finset.range b, s r) =
        ∑ r ∈ Finset.range b, ∑ i : Fin k, if r < a i then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [s]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    dsimp only [c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, hfilter_a i]
    simp
  have hs_odd : (∑ i : Fin k, (2 * i.val + 1) * a i) = ∑ r ∈ Finset.range b, s r ^ 2 := by
    have hsq : ∀ r : ℕ,
        (∑ i : Fin k, if r < a i then 2 * i.val + 1 else 0) = s r ^ 2 := by
      intro r
      rw [← Finset.sum_filter]
      have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r < a i), (2 * i.val + 1)) =
          ∑ x ∈ Finset.Ico 0 (s r), (2 * x + 1) := by
        refine Finset.sum_bij (fun i _ ↦ i.val)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (hiff r i).mp hi⟩)
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun x hx ↦ ?_)
          (fun _ _ ↦ rfl)
        rw [Finset.mem_Ico] at hx
        have hxk : x < k := lt_of_lt_of_le hx.2 (hs_le r)
        refine ⟨⟨x, hxk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hiff r ⟨x, hxk⟩).mpr hx.2
      rw [hbij, sum_ico_odd_eq (Nat.zero_le (s r))]
      simp
    calc (∑ i : Fin k, (2 * i.val + 1) * a i)
        = ∑ i : Fin k, ∑ r ∈ Finset.range b, if r < a i then 2 * i.val + 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, hfilter_a i]
            simp [mul_comm]
      _ = ∑ r ∈ Finset.range b, ∑ i : Fin k, if r < a i then 2 * i.val + 1 else 0 :=
            Finset.sum_comm
      _ = ∑ r ∈ Finset.range b, s r ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ hsq r
  have hodd_le : (∑ i : Fin k, (2 * i.val + 1) * a i) ≤ extra := by
    rw [hs_odd]
    dsimp only [extra]
    split_ifs with hc1 hc2
    · calc ∑ r ∈ Finset.range b, s r ^ 2
          ≤ (∑ r ∈ Finset.range b, s r) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _
        _ = c ^ 2 := by rw [hs_sum]
    · have h0mem : 0 ∈ Finset.range b := Finset.mem_range.mpr hb1
      have hsplit_s : s 0 + ∑ r ∈ (Finset.range b).erase 0, s r = c := by
        rw [Finset.add_sum_erase _ _ h0mem, hs_sum]
      have hsplit_sq : (∑ r ∈ Finset.range b, s r ^ 2) ≤ s 0 ^ 2 + (c - s 0) ^ 2 := by
        rw [← Finset.add_sum_erase _ (fun r ↦ s r ^ 2) h0mem]
        have hrem_sq : ∑ r ∈ (Finset.range b).erase 0, s r ^ 2 ≤
            (∑ r ∈ (Finset.range b).erase 0, s r) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _
        have hrem_eq : ∑ r ∈ (Finset.range b).erase 0, s r = c - s 0 := by omega
        rw [hrem_eq] at hrem_sq
        omega
      by_cases hs0_ge : c - k ≤ s 0
      · have hs0_k := hs_le 0
        have hk_le_c : k ≤ c := by omega
        have hs0_le_c : s 0 ≤ c := by omega
        zify [Nat.cast_sub hk_le_c, Nat.cast_sub hs0_le_c] at hsplit_sq ⊢
        set s0z : ℤ := (s 0 : ℤ)
        set kz : ℤ := (k : ℤ)
        set cz : ℤ := (c : ℤ)
        have h1 : 0 ≤ kz - s0z := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
        have h2 : 0 ≤ s0z + kz - cz := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
        have hprod : 0 ≤ 2 * (kz - s0z) * (s0z + kz - cz) :=
          mul_nonneg (mul_nonneg (by norm_num) h1) h2
        linarith [show kz ^ 2 + (cz - kz) ^ 2 - (s0z ^ 2 + (cz - s0z) ^ 2) =
          2 * (kz - s0z) * (s0z + kz - cz) by ring]
      · have hs0_lt : s 0 ≤ c - k := by omega
        have hsum_ck : (∑ r ∈ Finset.range b, s r ^ 2) ≤ (c - k) * c := by
          calc ∑ r ∈ Finset.range b, s r ^ 2
              ≤ ∑ r ∈ Finset.range b, (c - k) * s r := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  have hsr : s r ≤ c - k := (hs_anti (Nat.zero_le r)).trans hs0_lt
                  rw [sq]
                  exact Nat.mul_le_mul_right (s r) hsr
            _ = (c - k) * (∑ r ∈ Finset.range b, s r) := (Finset.mul_sum ..).symm
            _ = (c - k) * c := by rw [hs_sum]
        have hk_le_c : k ≤ c := by omega
        zify [Nat.cast_sub hk_le_c] at hsum_ck ⊢
        set kz : ℤ := (k : ℤ)
        set cz : ℤ := (c : ℤ)
        have h1 : 0 ≤ kz := Nat.cast_nonneg k
        have h2 : 0 ≤ 2 * kz - cz := by
          have hle : (cz : ℤ) ≤ 2 * (kz : ℤ) := by
            dsimp [kz, cz]
            exact_mod_cast (by omega : c ≤ 2 * k)
          omega
        have hprod : 0 ≤ kz * (2 * kz - cz) := mul_nonneg h1 h2
        linarith [show kz ^ 2 + (cz - kz) ^ 2 - (cz - kz) * cz = kz * (2 * kz - cz) by ring]
    · calc ∑ r ∈ Finset.range b, s r ^ 2
          ≤ ∑ r ∈ Finset.range b, k * s r := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [sq]
              exact Nat.mul_le_mul_right (s r) (hs_le r)
        _ = k * (∑ r ∈ Finset.range b, s r) := (Finset.mul_sum ..).symm
        _ = k * c := by rw [hs_sum]
  have hbk_add : b + (k - b) = k := Nat.add_sub_of_le hbk
  have hcoeff : 2 * (k - 1) + b = n + k - 2 := by
    dsimp only [b]; omega
  calc k * M1
      = k * (k * (k - 1) ^ 2 + 2 * (k - 1) * c +
          (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) := by rw [hM1]
    _ = k * (k * (k - 1) ^ 2 + 2 * (k - 1) * c) +
          (b * (∑ i : Fin k, (2 * i.val + 1) * a i) + k * (∑ i : Fin k, a i ^ 2)) +
          (k - b) * (∑ i : Fin k, (2 * i.val + 1) * a i) := by
        have : (b + (k - b)) * (∑ i : Fin k, (2 * i.val + 1) * a i) =
            k * (∑ i : Fin k, (2 * i.val + 1) * a i) := by rw [hbk_add]
        linarith
    _ ≤ k * (k * (k - 1) ^ 2 + 2 * (k - 1) * c) + (k * b * c + c ^ 2) + (k - b) * extra := by
        gcongr
    _ = k * (k * (k - 1) ^ 2 + (2 * (k - 1) + b) * c) + c ^ 2 + (k - b) * extra := by ring
    _ = k * (k * (k - 1) ^ 2 + (n + k - 2) * c) + c ^ 2 + (k - b) * extra := by rw [hcoeff]

theorem threshold_zagreb_bound_near_top_end (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    let u := k * (n - k) - ∑ i : Fin k, a i
    let m := (n - k) - a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
    (M1 : ℤ) + (2 * (n : ℤ) - 1) * (u : ℤ) ≤
      (k : ℤ) * ((n : ℤ) - 1) ^ 2 + ((n - k : ℕ) : ℤ) * (k : ℤ) ^ 2 +
        (m : ℤ) * ((u : ℤ) - 2 * ((k : ℤ) - 1)) := by
  intro u m
  let b := n - k
  let d : Fin k → ℕ := fun i ↦ b - a i
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
  have had : ∀ i : Fin k, a i + d i = b := fun i ↦ Nat.add_sub_of_le (ha_le i)
  have hd_le_m : ∀ i : Fin k, d i ≤ m := fun i ↦
    Nat.sub_le_sub_left
      (ha_anti (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.isLt))) b
  have hu_eq : ∑ i : Fin k, d i = u := sum_sub_eq_sub_sum a d had
  have hdsq_le := sum_sq_le_mul_of_le d hd_le_m hu_eq
  have hsq_id := sum_sq_add_two_mul_eq a d had hu_eq
  have hodd_d_ge : u + 2 * (k - 1) * m ≤ ∑ i : Fin k, (2 * i.val + 1) * d i := by
    have hsplit : ∑ i : Fin k, (2 * i.val + 1) * d i =
        (∑ i : Fin k, d i) + ∑ i : Fin k, 2 * i.val * d i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hlast : 2 * (k - 1) * m ≤ ∑ i : Fin k, 2 * i.val * d i := by
      have h1 := Finset.single_le_sum (f := fun i : Fin k ↦ 2 * i.val * d i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ last)
      simpa [last, m, d, b] using h1
    rw [hsplit, hu_eq]
    omega
  have hodd_le : (∑ i : Fin k, (2 * i.val + 1) * a i) + u + 2 * (k - 1) * m ≤ k ^ 2 * b := by
    have hsum_ad := sum_odd_mul_add_eq a d had
    omega
  have hsum_a_add : (∑ i : Fin k, a i) + u = k * b := by
    have hca : (∑ i : Fin k, a i) ≤ k * b := by
      calc (∑ i : Fin k, a i) ≤ ∑ _ : Fin k, b := Finset.sum_le_sum fun i _ ↦ ha_le i
        _ = k * b := by simp
    dsimp only [u, b] at hca ⊢
    omega
  zify [Nat.cast_sub hk1, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ 2 * n by omega)] at hM1 hsq_id hodd_le hsum_a_add hdsq_le ⊢
  have hkb_eq : (k : ℤ) + (b : ℤ) = (n : ℤ) := by
    dsimp only [b]; zify [hkn]; ring
  have hb_cast : ((n - k : ℕ) : ℤ) = (b : ℤ) := rfl
  have ha_sub : (∑ i : Fin k, (a i : ℤ)) = (k : ℤ) * (b : ℤ) - (u : ℤ) := by linarith
  rw [hb_cast, ← hkb_eq]
  rw [ha_sub] at hM1
  have hpoly : (k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * ((k : ℤ) * (b : ℤ) - (u : ℤ)) +
      ((k : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ) * (u : ℤ) + (m : ℤ) * (u : ℤ)) +
      ((k : ℤ) ^ 2 * (b : ℤ) - (u : ℤ) - 2 * ((k : ℤ) - 1) * (m : ℤ)) +
      (2 * ((k : ℤ) + (b : ℤ)) - 1) * (u : ℤ) =
      (k : ℤ) * ((k : ℤ) + (b : ℤ) - 1) ^ 2 + (b : ℤ) * (k : ℤ) ^ 2 +
        (m : ℤ) * ((u : ℤ) - 2 * ((k : ℤ) - 1)) := by
    ring
  linarith

theorem threshold_zagreb_bound_near_top_cheb (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    let u := k * (n - k) - ∑ i : Fin k, a i
    let m := (n - k) - a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
    (M1 : ℤ) + (2 * (n : ℤ) + (k : ℤ) - 2) * (u : ℤ) ≤
      (k : ℤ) * ((n : ℤ) - 1) ^ 2 + ((n - k : ℕ) : ℤ) * (k : ℤ) ^ 2 +
        (m : ℤ) * (u : ℤ) := by
  intro u m
  let b := n - k
  let d : Fin k → ℕ := fun i ↦ b - a i
  have had : ∀ i : Fin k, a i + d i = b := fun i ↦ Nat.add_sub_of_le (ha_le i)
  have hd_mono : Monotone d := fun i j hij ↦ Nat.sub_le_sub_left (ha_anti hij) b
  have hd_le_m : ∀ i : Fin k, d i ≤ m := fun i ↦
    hd_mono (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.isLt))
  have hu_eq : ∑ i : Fin k, d i = u := sum_sub_eq_sub_sum a d had
  have hdsq_le := sum_sq_le_mul_of_le d hd_le_m hu_eq
  have hsq_id := sum_sq_add_two_mul_eq a d had hu_eq
  have hcheb_d : k * u ≤ ∑ i : Fin k, (2 * i.val + 1) * d i := by
    zify
    let x : Fin k → ℤ := fun i ↦ (d i : ℤ)
    let w : Fin k → ℤ := fun i ↦ 2 * (i.val : ℤ) + 1
    have hw_sum : (∑ i : Fin k, w i) = (k : ℤ) ^ 2 := sum_two_mul_add_one_int k
    have hnonneg : (0 : ℤ) ≤ ∑ i : Fin k, ∑ j : Fin k, (w i - w j) * (x i - x j) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hij : i ≤ j
      · have hw_le : w i ≤ w j := by dsimp [w]; have : i.val ≤ j.val := hij; omega
        have hx_le : x i ≤ x j := Nat.cast_le.mpr (hd_mono hij)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw_le) (sub_nonpos.mpr hx_le)
      · have hij' : j ≤ i := le_of_not_ge hij
        have hw_le : w j ≤ w i := by dsimp [w]; have : j.val ≤ i.val := hij'; omega
        have hx_le : x j ≤ x i := Nat.cast_le.mpr (hd_mono hij')
        exact mul_nonneg (sub_nonneg.mpr hw_le) (sub_nonneg.mpr hx_le)
    have hexp : ∀ i j : Fin k, (w i - w j) * (x i - x j) =
        w i * x i + w j * x j - w i * x j - w j * x i := fun i j ↦ by ring
    have hsum_id : (∑ i : Fin k, ∑ j : Fin k, (w i - w j) * (x i - x j)) =
        2 * (k : ℤ) * (∑ i : Fin k, w i * x i) - 2 * (k : ℤ) ^ 2 * ((u : ℕ) : ℤ) := by
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hw_sum]
      have hkx : (∑ j : Fin k, w j * ((k : ℤ) * x j)) = (k : ℤ) * ∑ j : Fin k, w j * x j := by
        have hcomm : ∀ j : Fin k, w j * ((k : ℤ) * x j) = (k : ℤ) * (w j * x j) := fun _ ↦ by ring
        simp_rw [hcomm, ← Finset.mul_sum]
      have hku : ((u : ℕ) : ℤ) = ∑ i : Fin k, x i := by
        rw [← hu_eq]; dsimp only [x]; push_cast; rfl
      rw [hkx, ← Finset.mul_sum, ← hku]
      ring
    have hk_pos : (0 : ℤ) < 2 * (k : ℤ) := by omega
    have hmul_le : (2 * (k : ℤ)) * ((k : ℤ) * ((u : ℕ) : ℤ)) ≤
        (2 * (k : ℤ)) * (∑ i : Fin k, w i * x i) := by
      linarith
    exact le_of_mul_le_mul_left hmul_le hk_pos
  have hodd_le : (∑ i : Fin k, (2 * i.val + 1) * a i) + k * u ≤ k ^ 2 * b := by
    have hsum_ad := sum_odd_mul_add_eq a d had
    omega
  have hsum_a_add : (∑ i : Fin k, a i) + u = k * b := by
    have hca : (∑ i : Fin k, a i) ≤ k * b := by
      calc (∑ i : Fin k, a i) ≤ ∑ _ : Fin k, b := Finset.sum_le_sum fun i _ ↦ ha_le i
        _ = k * b := by simp
    dsimp only [u, b] at hca ⊢
    omega
  zify [Nat.cast_sub hk1, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ 2 * n + k by omega)] at hM1 hsq_id hodd_le hsum_a_add hdsq_le ⊢
  have hkb_eq : (k : ℤ) + (b : ℤ) = (n : ℤ) := by
    dsimp only [b]; zify [hkn]; ring
  have hb_cast : ((n - k : ℕ) : ℤ) = (b : ℤ) := rfl
  have ha_sub : (∑ i : Fin k, (a i : ℤ)) = (k : ℤ) * (b : ℤ) - (u : ℤ) := by linarith
  rw [hb_cast, ← hkb_eq]
  rw [ha_sub] at hM1
  have hpoly : (k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * ((k : ℤ) * (b : ℤ) - (u : ℤ)) +
      ((k : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ) * (u : ℤ) + (m : ℤ) * (u : ℤ)) +
      ((k : ℤ) ^ 2 * (b : ℤ) - (k : ℤ) * (u : ℤ)) +
      (2 * ((k : ℤ) + (b : ℤ)) + (k : ℤ) - 2) * (u : ℤ) =
      (k : ℤ) * ((k : ℤ) + (b : ℤ) - 1) ^ 2 + (b : ℤ) * (k : ℤ) ^ 2 +
        (m : ℤ) * (u : ℤ) := by
    ring
  linarith

theorem threshold_zagreb_bound_antitone_le (n k : ℕ) (hk1 : 1 ≤ k) (hkb : k ≤ n - k)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    let c := ∑ i : Fin k, a i
    let u := k * (n - k) - c
    let m := (n - k) - a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
    (4 : ℤ) * (k : ℤ) * ((n - k : ℕ) : ℤ) * (M1 : ℤ) ≤
      (4 : ℤ) * (k : ℤ) * ((n - k : ℕ) : ℤ) *
        ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + ((n : ℤ) + (k : ℤ) - 2) * (c : ℤ)) +
      (3 : ℤ) * (k : ℤ) * (c : ℤ) ^ 2 +
      (k : ℤ) ^ 2 * ((n - k : ℕ) : ℤ) * (c : ℤ) -
      ((n - k : ℕ) : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) * (m : ℤ) - ((k : ℤ) - 1) * (u : ℤ)) -
      ((k : ℤ) ^ 2 + 4 * (k : ℤ) * (((n - k : ℕ) : ℤ) - (k : ℤ))) *
        (((n - k : ℕ) : ℤ) - (m : ℤ)) * (u : ℤ) := by
  intro c u m
  let b := n - k
  let d : Fin k → ℕ := fun i ↦ b - a i
  let i0 : Fin k := ⟨0, by omega⟩
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
  have had : ∀ i : Fin k, a i + d i = b := fun i ↦ Nat.add_sub_of_le (ha_le i)
  have hd_mono : Monotone d := fun i j hij ↦ Nat.sub_le_sub_left (ha_anti hij) b
  have hd_le_m : ∀ i : Fin k, d i ≤ m := fun i ↦
    hd_mono (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.isLt))
  have hca_le : c ≤ k * b := by
    calc c ≤ ∑ _ : Fin k, b := Finset.sum_le_sum fun i _ ↦ ha_le i
      _ = k * b := by simp
  have hu_eq : ∑ i : Fin k, d i = u := sum_sub_eq_sub_sum a d had
  have hd0_mul : k * d i0 ≤ u := by
    rw [← hu_eq]
    calc k * d i0 = ∑ _ : Fin k, d i0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin k, d i := Finset.sum_le_sum fun i _ ↦
          hd_mono (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))
  have hrev_bound : ((k : ℤ) - 1) * ((m : ℤ) - (d i0 : ℤ)) ≤
      ∑ i : Fin k, (2 * (i.val : ℤ) + 1 - (k : ℤ)) * (d i : ℤ) := by
    let revIdx : Fin k → Fin k := fun i ↦ ⟨k - 1 - i.val, by omega⟩
    let f : Fin k → ℤ := fun i ↦ (2 * (i.val : ℤ) + 1 - (k : ℤ)) * (d i : ℤ)
    have hrev_inv : ∀ i : Fin k, revIdx (revIdx i) = i := fun i ↦ by
      ext
      dsimp [revIdx]
      omega
    have hrev_sum : (∑ i : Fin k, f i) = ∑ i : Fin k, f (revIdx i) := by
      refine Finset.sum_bij (fun i _ ↦ revIdx i)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i j _ _ h ↦ ?_)
        (fun j _ ↦ ⟨revIdx j, Finset.mem_univ _, hrev_inv j⟩)
        (fun i _ ↦ by rw [hrev_inv i])
      have hval := congrArg Fin.val h
      dsimp [revIdx] at hval
      exact Fin.ext (by omega)
    have h2S : 2 * (∑ i : Fin k, f i) =
        ∑ i : Fin k, (2 * (i.val : ℤ) + 1 - (k : ℤ)) * ((d i : ℤ) - (d (revIdx i) : ℤ)) := by
      have hadd : (∑ i : Fin k, f i) + (∑ i : Fin k, f (revIdx i)) =
          ∑ i : Fin k, (f i + f (revIdx i)) := (Finset.sum_add_distrib).symm
      have hterm : ∀ i : Fin k,
          f i + f (revIdx i) =
            (2 * (i.val : ℤ) + 1 - (k : ℤ)) * ((d i : ℤ) - (d (revIdx i) : ℤ)) := by
        intro i
        dsimp only [f]
        dsimp [revIdx]
        zify [show 1 ≤ k by omega, show i.val ≤ k - 1 by omega]
        ring
      simp_rw [hterm] at hadd
      linarith
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (0 : ℤ) ≤ (2 * (i.val : ℤ) + 1 - (k : ℤ)) * ((d i : ℤ) - (d (revIdx i) : ℤ)) := by
      intro i _
      by_cases hi : 2 * i.val + 1 ≤ k
      · have h1 : 2 * (i.val : ℤ) + 1 - (k : ℤ) ≤ 0 := by omega
        have h2 : i ≤ revIdx i := Fin.le_iff_val_le_val.mpr (by dsimp [revIdx]; omega)
        have h3 : (d i : ℤ) - (d (revIdx i) : ℤ) ≤ 0 :=
          sub_nonpos.mpr (Nat.cast_le.mpr (hd_mono h2))
        exact mul_nonneg_of_nonpos_of_nonpos h1 h3
      · have h1 : 0 ≤ 2 * (i.val : ℤ) + 1 - (k : ℤ) := by omega
        have h2 : revIdx i ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp [revIdx]; omega)
        have h3 : 0 ≤ (d i : ℤ) - (d (revIdx i) : ℤ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr (hd_mono h2))
        exact mul_nonneg h1 h3
    by_cases hk2 : 2 ≤ k
    · have hne : i0 ≠ last := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [i0, last] at this
        omega
      have hsub : ({i0, last} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun i _ _ ↦ hnonneg i (Finset.mem_univ i)
      rw [Finset.sum_pair hne] at hpair
      have hrev0 : revIdx i0 = last := Fin.ext rfl
      have hrevlast : revIdx last = i0 := Fin.ext (by dsimp [i0, last, revIdx]; omega)
      rw [hrev0, hrevlast] at hpair
      have hm_eq : (d last : ℤ) = (m : ℤ) := rfl
      rw [hm_eq] at hpair
      have hpair_id : (2 * (i0.val : ℤ) + 1 - (k : ℤ)) * ((d i0 : ℤ) - (m : ℤ)) +
          (2 * (last.val : ℤ) + 1 - (k : ℤ)) * ((m : ℤ) - (d i0 : ℤ)) =
          2 * (((k : ℤ) - 1) * ((m : ℤ) - (d i0 : ℤ))) := by
        have hlast_val : (last.val : ℤ) = (k : ℤ) - 1 := by
          dsimp [last]; omega
        dsimp [i0]
        rw [hlast_val]
        ring
      linarith
    · have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      simp
  have hodd_a_bound : (k : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) ≤
      (k : ℤ) ^ 2 * (c : ℤ) - ((k : ℤ) * ((k : ℤ) - 1) * (m : ℤ) - ((k : ℤ) - 1) * (u : ℤ)) := by
    have hsum_ad : (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
        (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (d i : ℤ)) = (k : ℤ) ^ 2 * (b : ℤ) := by
      exact_mod_cast sum_odd_mul_add_eq a d had
    have hksum_ad : (k : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
        (k : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (d i : ℤ)) =
        (k : ℤ) ^ 3 * (b : ℤ) := by
      have h := congrArg (fun x : ℤ ↦ (k : ℤ) * x) hsum_ad
      linarith [show (k : ℤ) * ((k : ℤ) ^ 2 * (b : ℤ)) = (k : ℤ) ^ 3 * (b : ℤ) by ring]
    have hdecomp : (k : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (d i : ℤ)) =
        (k : ℤ) ^ 2 * (u : ℤ) +
          (k : ℤ) * ∑ i : Fin k, (2 * (i.val : ℤ) + 1 - (k : ℤ)) * (d i : ℤ) := by
      have hu_z : (u : ℤ) = ∑ i : Fin k, (d i : ℤ) := by
        rw [← hu_eq]; push_cast; rfl
      have h1 : (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (d i : ℤ)) =
          (k : ℤ) * (u : ℤ) + ∑ i : Fin k, (2 * (i.val : ℤ) + 1 - (k : ℤ)) * (d i : ℤ) := by
        rw [hu_z, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h1]
      ring
    have hcu : (c : ℤ) + (u : ℤ) = (k : ℤ) * (b : ℤ) := by
      have hnat : c + u = k * b := by dsimp only [c, u, b] at hca_le ⊢; omega
      exact_mod_cast hnat
    have hkb_cu : (k : ℤ) ^ 3 * (b : ℤ) = (k : ℤ) ^ 2 * (c : ℤ) + (k : ℤ) ^ 2 * (u : ℤ) := by
      calc (k : ℤ) ^ 3 * (b : ℤ) = (k : ℤ) ^ 2 * ((k : ℤ) * (b : ℤ)) := by ring
        _ = (k : ℤ) ^ 2 * ((c : ℤ) + (u : ℤ)) := by rw [hcu]
        _ = (k : ℤ) ^ 2 * (c : ℤ) + (k : ℤ) ^ 2 * (u : ℤ) := by ring
    have hd0_z : (k : ℤ) * (d i0 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hd0_mul
    have hkmul := mul_le_mul_of_nonneg_left hrev_bound (Nat.cast_nonneg k)
    have hk_sub_nonneg : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hd0_step : ((k : ℤ) - 1) * ((k : ℤ) * (d i0 : ℤ)) ≤ ((k : ℤ) - 1) * (u : ℤ) :=
      mul_le_mul_of_nonneg_left hd0_z hk_sub_nonneg
    have hring : (k : ℤ) * (((k : ℤ) - 1) * ((m : ℤ) - (d i0 : ℤ))) =
        (k : ℤ) * ((k : ℤ) - 1) * (m : ℤ) - ((k : ℤ) - 1) * ((k : ℤ) * (d i0 : ℤ)) := by ring
    linarith
  have hy := antitone_young_ineq k b hk1 a ha_anti ha_le
  have hy_z : ((b : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
      (k : ℤ) * (∑ i : Fin k, (a i : ℤ) ^ 2)) ≤ (k : ℤ) * (b : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
    exact_mod_cast hy
  have hdsq_le := sum_sq_le_mul_of_le d hd_le_m hu_eq
  have hsq_id := sum_sq_add_two_mul_eq a d had hu_eq
  have hcu_z : (c : ℤ) + (u : ℤ) = (k : ℤ) * (b : ℤ) := by
    have hnat : c + u = k * b := by dsimp only [c, u, b] at hca_le ⊢; omega
    exact_mod_cast hnat
  have hsq_le : (∑ i : Fin k, (a i : ℤ) ^ 2) ≤
      (b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ) := by
    zify at hdsq_le hsq_id
    have hkb_eq : (k : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ) * (u : ℤ) + (m : ℤ) * (u : ℤ) =
        (b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ) := by
      have hcb : (c : ℤ) = (k : ℤ) * (b : ℤ) - (u : ℤ) := by linarith
      rw [hcb]
      ring
    linarith
  have hc_cast : (c : ℤ) = ∑ i : Fin k, (a i : ℤ) := by
    dsimp only [c]; push_cast; rfl
  have hM1_z : (M1 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * (c : ℤ) +
      (∑ i : Fin k, (a i : ℤ) ^ 2) + (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) := by
    zify [hk1] at hM1
    rw [← hc_cast] at hM1
    exact hM1
  have hbk_z : (0 : ℤ) ≤ (b : ℤ) - (k : ℤ) := by
    dsimp only [b]; zify [show k ≤ n by omega]; omega
  have hb_nonneg : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
  have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have h1 : (3 * (k : ℤ)) * ((b : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
      (k : ℤ) * (∑ i : Fin k, (a i : ℤ) ^ 2)) ≤
      (3 * (k : ℤ)) * ((k : ℤ) * (b : ℤ) * (c : ℤ) + (c : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_left hy_z (by positivity)
  have h2 : (b : ℤ) * ((k : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ))) ≤
      (b : ℤ) * ((k : ℤ) ^ 2 * (c : ℤ) -
        ((k : ℤ) * ((k : ℤ) - 1) * (m : ℤ) - ((k : ℤ) - 1) * (u : ℤ))) :=
    mul_le_mul_of_nonneg_left hodd_a_bound hb_nonneg
  have h3 : ((k : ℤ) ^ 2 + 4 * (k : ℤ) * ((b : ℤ) - (k : ℤ))) * (∑ i : Fin k, (a i : ℤ) ^ 2) ≤
      ((k : ℤ) ^ 2 + 4 * (k : ℤ) * ((b : ℤ) - (k : ℤ))) *
        ((b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ)) :=
    mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have hbnk : (b : ℤ) + 2 * (k : ℤ) - 2 = (n : ℤ) + (k : ℤ) - 2 := by
    dsimp only [b]; zify [show k ≤ n by omega]; ring
  have hb_cast : ((n - k : ℕ) : ℤ) = (b : ℤ) := rfl
  rw [hb_cast, ← hbnk]
  have hdecomp : 4 * (k : ℤ) * (b : ℤ) * (M1 : ℤ) =
      4 * (k : ℤ) * (b : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * (c : ℤ)) +
      (3 * (k : ℤ)) * ((b : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ)) +
        (k : ℤ) * (∑ i : Fin k, (a i : ℤ) ^ 2)) +
      (b : ℤ) * ((k : ℤ) * (∑ i : Fin k, (2 * (i.val : ℤ) + 1) * (a i : ℤ))) +
      ((k : ℤ) ^ 2 + 4 * (k : ℤ) * ((b : ℤ) - (k : ℤ))) * (∑ i : Fin k, (a i : ℤ) ^ 2) := by
    rw [hM1_z]; ring
  have hrhs_id :
      4 * (k : ℤ) * (b : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + 2 * ((k : ℤ) - 1) * (c : ℤ)) +
      (3 * (k : ℤ)) * ((k : ℤ) * (b : ℤ) * (c : ℤ) + (c : ℤ) ^ 2) +
      (b : ℤ) * ((k : ℤ) ^ 2 * (c : ℤ) -
        ((k : ℤ) * ((k : ℤ) - 1) * (m : ℤ) - ((k : ℤ) - 1) * (u : ℤ))) +
      ((k : ℤ) ^ 2 + 4 * (k : ℤ) * ((b : ℤ) - (k : ℤ))) *
        ((b : ℤ) * (c : ℤ) - ((b : ℤ) - (m : ℤ)) * (u : ℤ)) =
      4 * (k : ℤ) * (b : ℤ) *
        ((k : ℤ) * ((k : ℤ) - 1) ^ 2 + ((b : ℤ) + 2 * (k : ℤ) - 2) * (c : ℤ)) +
      3 * (k : ℤ) * (c : ℤ) ^ 2 +
      (k : ℤ) ^ 2 * (b : ℤ) * (c : ℤ) -
      (b : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) * (m : ℤ) - ((k : ℤ) - 1) * (u : ℤ)) -
      ((k : ℤ) ^ 2 + 4 * (k : ℤ) * ((b : ℤ) - (k : ℤ))) * ((b : ℤ) - (m : ℤ)) * (u : ℤ) := by
    ring
  linarith

end AntitoneYoung

/-! ### 2. Small-Order Verification ($3 \le n \le 14$) -/

section SmallOrders

private def checkAntiSeqs (m j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, c, sqSum, oddSum =>
    let m1 := j * (j - 1) ^ 2 + 2 * (j - 1) * c + sqSum + oddSum
    Nat.ble (m * m1) (paperTotalSigmaBound m + (j * (j - 1) + 2 * c) ^ 2)
  | rem + 1, b, idx, c, sqSum, oddSum =>
    (List.range (b + 1)).all fun x ↦
      checkAntiSeqs m j rem x (idx + 1) (c + x) (sqSum + x ^ 2) (oddSum + (2 * idx + 1) * x)

private lemma checkAntiSeqs_ofFn (m j : ℕ) :
    ∀ {rem b idx c sqSum oddSum : ℕ} (a : Fin rem → ℕ),
      Antitone a → (∀ i : Fin rem, a i ≤ b) →
      checkAntiSeqs m j rem b idx c sqSum oddSum = true →
      checkAntiSeqs m j 0 0 (idx + rem)
        (c + ∑ i : Fin rem, a i)
        (sqSum + ∑ i : Fin rem, a i ^ 2)
        (oddSum + ∑ i : Fin rem, (2 * (idx + i.val) + 1) * a i) = true
  | 0, _, _, _, _, _, _, _, _, h => by
    dsimp only [checkAntiSeqs] at h ⊢
    simpa using h
  | rem + 1, b, idx, c, sqSum, oddSum, a, ha_anti, ha_le, h => by
    dsimp only [checkAntiSeqs] at h
    have hx := List.all_eq_true.mp h (a 0) (List.mem_range.mpr (Nat.lt_succ_of_le (ha_le 0)))
    have ih := checkAntiSeqs_ofFn m j (fun i : Fin rem ↦ a i.succ)
      (fun i j hij ↦ ha_anti (Fin.succ_le_succ_iff.mpr hij))
      (fun i ↦ ha_anti (Fin.zero_le i.succ))
      hx
    have hidx : idx + 1 + rem = idx + (rem + 1) := by omega
    have hc : c + a 0 + ∑ i : Fin rem, a i.succ = c + ∑ i : Fin (rem + 1), a i := by
      rw [Fin.sum_univ_succ]; ring
    have hsq : sqSum + a 0 ^ 2 + ∑ i : Fin rem, a i.succ ^ 2 =
        sqSum + ∑ i : Fin (rem + 1), a i ^ 2 := by
      rw [Fin.sum_univ_succ]; ring
    have hodd : oddSum + (2 * idx + 1) * a 0 +
        ∑ i : Fin rem, (2 * (idx + 1 + i.val) + 1) * a i.succ =
        oddSum + ∑ i : Fin (rem + 1), (2 * (idx + i.val) + 1) * a i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ]
      have hshift : ∀ i : Fin rem,
          (2 * (idx + 1 + i.val) + 1) * a i.succ =
          (2 * (idx + (i.val + 1)) + 1) * a i.succ := fun i ↦ by ring_nf
      simp_rw [hshift]
      ring
    rwa [hidx, hc, hsq, hodd] at ih

private def smallOrderCheck (m : ℕ) : Bool :=
  (List.range (m - 1)).all fun k₀ ↦
    let j := k₀ + 1
    checkAntiSeqs m j j (m - j) 0 0 0 0

private lemma smallOrderCheck_le_14 :
    (List.range 12).all (fun d ↦ smallOrderCheck (d + 3)) = true := by
  decide

theorem threshold_small_order_le (n k : ℕ) (hn3 : 3 ≤ n) (hn14 : n ≤ 14)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (a : Fin k → ℕ)
    (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    (n : ℤ) * (M1 : ℤ) -
      ((k : ℤ) * ((k : ℤ) - 1) + 2 * ((∑ i : Fin k, a i : ℕ) : ℤ)) ^ 2 ≤
      (paperTotalSigmaBound n : ℤ) := by
  have hall := List.all_eq_true.mp smallOrderCheck_le_14 (n - 3)
    (List.mem_range.mpr (by omega))
  have hn_eq : n - 3 + 3 = n := by omega
  rw [hn_eq] at hall
  dsimp only [smallOrderCheck] at hall
  have hk_all := List.all_eq_true.mp hall (k - 1) (List.mem_range.mpr (by omega))
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hk_all
  have h0 := checkAntiSeqs_ofFn n k a ha_anti ha_le hk_all
  dsimp only [checkAntiSeqs] at h0
  simp only [zero_add] at h0
  have hnat_le : n * M1 ≤ paperTotalSigmaBound n + (k * (k - 1) + 2 * ∑ i : Fin k, a i) ^ 2 := by
    rw [hM1]
    exact Nat.le_of_ble_eq_true h0
  have hz_le : ((n * M1 : ℕ) : ℤ) ≤
      ((paperTotalSigmaBound n + (k * (k - 1) + 2 * ∑ i : Fin k, a i) ^ 2 : ℕ) : ℤ) :=
    Nat.cast_le.mpr hnat_le
  have hc_cast : ((∑ i : Fin k, a i : ℕ) : ℤ) = ∑ i : Fin k, (a i : ℤ) := by
    push_cast; rfl
  push_cast [Nat.cast_sub hk1] at hz_le
  rw [hc_cast]
  linarith

end SmallOrders

end

end Papers.arxiv_2506_08213
