module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21175.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Helpers: 3-Cap Abel Summation and One-Negative Prefix-Sum Decomposition

Reusable analytic inequalities underlying **Theorem 3.10** (`main.tex:704-731`):
the 3-cap Abel-summation rearrangement inequality with exact equality characterization, and the
exact weighted-sum decomposition of `minPrefixSumCost` when a positive-sum multiset contains
exactly one negative element.

## Main results

* `Papers.arxiv_2506_21175.weighted_sum_ge_three`: 3-cap Abel-summation rearrangement inequality
  and equality characterization.
* `Papers.arxiv_2506_21175.prefixSum_oneNeg_general_decomp`: weighted-sum lower bound (Case A)
  and exact split identity (Case B) for one negative element.
* `Papers.arxiv_2506_21175.sum_range_succ`: triangular-number sum identity.
-/

public section

namespace Papers.arxiv_2506_21175

/-! ### 3-cap Abel-summation rearrangement inequality with equality characterization -/

private lemma suffix_weight_sum_ge_three {m : ℕ} (w : Fin (3 * m) → ℕ)
    (hcap : ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c).card ≤ 3 * c)
    (s : ℕ) (hs : s ≤ 3 * m) :
    ∑ t : Fin (3 * m) with s ≤ t.val, (m - t.val / 3) ≤
      ∑ t : Fin (3 * m) with s ≤ t.val, w t := by
  let A : Finset (Fin (3 * m)) := Finset.univ.filter fun t : Fin (3 * m) => s ≤ t.val
  have hAcard : A.card = 3 * m - s := by
    refine (Finset.card_bij
      (fun (t : Fin (3 * m)) ht =>
        (⟨t.val - s, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (3 * m - s)))
      ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.val - s = b.val - s := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨s + r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  let M := (∑ t ∈ A, w t) + m + 1
  have hlayer : ∀ (u : Fin (3 * m) → ℕ), (∀ t ∈ A, u t ≤ M) →
      ∑ t ∈ A, u t = ∑ c ∈ Finset.range M, (A.filter fun t => c < u t).card := by
    intro u hu
    have hu_eq : ∀ t ∈ A, u t = ∑ c ∈ Finset.range M, if c < u t then 1 else 0 := by
      intro t ht
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.range M).filter (fun c => c < u t) = Finset.range (u t) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range]; have := hu t ht; omega
      rw [hfilt, Finset.card_range]
    calc
      ∑ t ∈ A, u t = ∑ t ∈ A, ∑ c ∈ Finset.range M, if c < u t then 1 else 0 :=
        Finset.sum_congr rfl hu_eq
      _ = ∑ c ∈ Finset.range M, ∑ t ∈ A, if c < u t then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ Finset.range M, (A.filter fun t => c < u t).card := by
        refine Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_filter]; simp
  have hw_le : ∀ t ∈ A, w t ≤ M := fun t ht => by
    have : w t ≤ ∑ r ∈ A, w r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
    omega
  have hopt_le : ∀ t ∈ A, m - t.val / 3 ≤ M := fun t _ => by omega
  change ∑ t ∈ A, (m - t.val / 3) ≤ ∑ t ∈ A, w t
  rw [hlayer _ hopt_le, hlayer w hw_le]
  refine Finset.sum_le_sum fun c _ => ?_
  have hopt_card : (A.filter fun t => c < m - t.val / 3).card = 3 * m - s - 3 * c := by
    have hfilt : (A.filter fun t => c < m - t.val / 3) =
        Finset.univ.filter fun t : Fin (3 * m) => s ≤ t.val ∧ t.val + 3 * c < 3 * m := by
      ext t; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    refine (Finset.card_bij
      (fun (t : Fin (3 * m)) ht =>
        (⟨t.val - s, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (3 * m - s - 3 * c)))
      ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.val - s = b.val - s := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨s + r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  have hw_part := Finset.card_filter_add_card_filter_not (s := A) (p := fun t => c < w t)
  have hcompl : (A.filter fun t => ¬ c < w t).card ≤ 3 * c := by
    have hsub : (A.filter fun t => ¬ c < w t) ⊆
        Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    exact (Finset.card_le_card hsub).trans (hcap c)
  rw [hopt_card]; omega

/-- 3-cap Abel-summation rearrangement inequality with exact equality characterization:
for any non-decreasing strictly positive vector `b : Fin (3 * m) → ℝ` with strict jumps between
consecutive triples (`b (3 * i - 1) < b (3 * i)`) and any weight vector `w` obeying
`#{w ≤ c} ≤ 3 * c`, we have `∑ (m - t/3) b_t ≤ ∑ w_t b_t`, with equality forcing:
(1) `#{w ≤ c} = 3 * c` for all `c ≤ m`, and
(2) `w t = m - t / 3` for every `t : Fin (3 * m)`. -/
theorem weighted_sum_ge_three {m : ℕ} (hm : 1 ≤ m) (b : Fin (3 * m) → ℝ)
    (hb_pos : ∀ t : Fin (3 * m), 0 < b t)
    (hmono : ∀ t₁ t₂ : Fin (3 * m), t₁.val ≤ t₂.val → b t₁ ≤ b t₂)
    (hjump : ∀ i : ℕ, ∀ (_ : 1 ≤ i) (_ : i < m),
      b ⟨3 * i - 1, by omega⟩ < b ⟨3 * i, by omega⟩)
    (w : Fin (3 * m) → ℕ)
    (hcap : ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c).card ≤ 3 * c) :
    (∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t ≤
      ∑ t : Fin (3 * m), (w t : ℝ) * b t) ∧
    (∑ t : Fin (3 * m), (w t : ℝ) * b t ≤
      ∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t →
      (∀ c ≤ m, (Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c).card = 3 * c) ∧
      ∀ t : Fin (3 * m), w t = m - t.val / 3) := by
  let Δ : Fin (3 * m) → ℝ := fun s =>
    if h : s.val = 0 then b ⟨0, by omega⟩
    else b s - b ⟨s.val - 1, by omega⟩
  have hΔ_nn : ∀ s : Fin (3 * m), 0 ≤ Δ s := by
    intro s; dsimp only [Δ]
    split_ifs with h0
    · exact (hb_pos _).le
    · have := hmono ⟨s.val - 1, by omega⟩ s (by dsimp; omega); linarith
  have hb_eq : ∀ t : Fin (3 * m), b t = ∑ s : Fin (3 * m) with s.val ≤ t.val, Δ s := by
    intro ⟨v, hv⟩
    induction v with
    | zero =>
      have hsing : (Finset.univ.filter fun s : Fin (3 * m) => s.val ≤ 0) = {⟨0, by omega⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hsing, Finset.sum_singleton]; simp [Δ]
    | succ v ih =>
      have hsplit : (Finset.univ.filter fun s : Fin (3 * m) => s.val ≤ v + 1) =
          insert ⟨v + 1, hv⟩ (Finset.univ.filter fun s : Fin (3 * m) => s.val ≤ v) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨v + 1, hv⟩ : Fin (3 * m)) ∉
          Finset.univ.filter fun s : Fin (3 * m) => s.val ≤ v := by simp
      rw [hsplit, Finset.sum_insert hnotmem, ← ih (by omega)]
      simp only [Δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      ring
  have habel : ∀ (u : Fin (3 * m) → ℕ),
      ∑ t : Fin (3 * m), (u t : ℝ) * b t =
        ∑ s : Fin (3 * m), Δ s * ∑ t : Fin (3 * m) with s.val ≤ t.val, (u t : ℝ) := by
    intro u
    calc
      ∑ t : Fin (3 * m), (u t : ℝ) * b t
          = ∑ t : Fin (3 * m), ∑ s : Fin (3 * m),
              if s.val ≤ t.val then (u t : ℝ) * Δ s else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hb_eq t, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ s : Fin (3 * m), ∑ t : Fin (3 * m),
            if s.val ≤ t.val then (u t : ℝ) * Δ s else 0 := Finset.sum_comm
      _ = ∑ s : Fin (3 * m), Δ s * ∑ t : Fin (3 * m) with s.val ≤ t.val, (u t : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  have hterm_le : ∀ s : Fin (3 * m),
      Δ s * (∑ t : Fin (3 * m) with s.val ≤ t.val, ((m - t.val / 3 : ℕ) : ℝ)) ≤
      Δ s * (∑ t : Fin (3 * m) with s.val ≤ t.val, (w t : ℝ)) := fun s =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast suffix_weight_sum_ge_three w hcap s.val s.isLt.le)
      (hΔ_nn s)
  have hmain : ∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t ≤
      ∑ t : Fin (3 * m), (w t : ℝ) * b t := by
    rw [habel (fun t => m - t.val / 3), habel w]
    exact Finset.sum_le_sum fun s _ => hterm_le s
  refine ⟨hmain, fun hle => ?_⟩
  have hsum_eq :
      ∑ s : Fin (3 * m),
        (Δ s * (∑ t : Fin (3 * m) with s.val ≤ t.val, (w t : ℝ)) -
         Δ s * (∑ t : Fin (3 * m) with s.val ≤ t.val, ((m - t.val / 3 : ℕ) : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← habel w, ← habel (fun t => m - t.val / 3)]
    linarith
  have hzero : ∀ s : Fin (3 * m),
      Δ s * (∑ t : Fin (3 * m) with s.val ≤ t.val, (w t : ℝ)) =
      Δ s * (∑ t : Fin (3 * m) with s.val ≤ t.val, ((m - t.val / 3 : ℕ) : ℝ)) := by
    intro s
    have hnn : ∀ r ∈ (Finset.univ : Finset (Fin (3 * m))),
        0 ≤ Δ r * (∑ t : Fin (3 * m) with r.val ≤ t.val, (w t : ℝ)) -
            Δ r * (∑ t : Fin (3 * m) with r.val ≤ t.val, ((m - t.val / 3 : ℕ) : ℝ)) :=
      fun r _ => sub_nonneg.mpr (hterm_le r)
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq s (Finset.mem_univ s)
    linarith
  have hsuf_eq : ∀ s : Fin (3 * m), 0 < Δ s →
      ∑ t : Fin (3 * m) with s.val ≤ t.val, w t =
      ∑ t : Fin (3 * m) with s.val ≤ t.val, (m - t.val / 3) := by
    intro s hΔpos
    have hmul := hzero s
    have hreal : (∑ t : Fin (3 * m) with s.val ≤ t.val, (w t : ℝ)) =
        ∑ t : Fin (3 * m) with s.val ≤ t.val, ((m - t.val / 3 : ℕ) : ℝ) :=
      mul_left_cancel₀ (ne_of_gt hΔpos) hmul
    exact_mod_cast hreal
  -- At `s = 0`, `Δ 0 = b 0 > 0`, giving total weight equality and forcing `#{w ≤ c} = 3c`.
  have htot_w : ∑ t : Fin (3 * m), w t = ∑ t : Fin (3 * m), (m - t.val / 3) := by
    have h0 := hsuf_eq ⟨0, by omega⟩ (by simp [Δ, hb_pos])
    simpa only [Nat.zero_le, Finset.filter_true] using h0
  have hcap_eq : ∀ c ≤ m, (Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c).card = 3 * c := by
    let M := (∑ t : Fin (3 * m), w t) + m + 1
    have hlayer : ∀ (u : Fin (3 * m) → ℕ), (∀ t, u t ≤ M) →
        ∑ t : Fin (3 * m), u t =
          ∑ c ∈ Finset.range M, (Finset.univ.filter fun t : Fin (3 * m) => c < u t).card := by
      intro u hu
      have hu_eq : ∀ t : Fin (3 * m), u t = ∑ c ∈ Finset.range M, if c < u t then 1 else 0 := by
        intro t
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : (Finset.range M).filter (fun c => c < u t) = Finset.range (u t) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_range]; have := hu t; omega
        rw [hfilt, Finset.card_range]
      calc
        ∑ t : Fin (3 * m), u t = ∑ t : Fin (3 * m), ∑ c ∈ Finset.range M,
            if c < u t then 1 else 0 := Finset.sum_congr rfl fun t _ => hu_eq t
        _ = ∑ c ∈ Finset.range M, ∑ t : Fin (3 * m),
            if c < u t then 1 else 0 := Finset.sum_comm
        _ = ∑ c ∈ Finset.range M, (Finset.univ.filter fun t : Fin (3 * m) => c < u t).card := by
          refine Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_filter]; simp
    have hw_le : ∀ t : Fin (3 * m), w t ≤ M := fun t => by
      have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t); omega
    have hopt_card : ∀ c, (Finset.univ.filter fun t : Fin (3 * m) => c < m - t.val / 3).card =
        3 * m - 3 * c := by
      intro c
      have hfilt : (Finset.univ.filter fun t : Fin (3 * m) => c < m - t.val / 3) =
          Finset.univ.filter fun t : Fin (3 * m) => t.val < 3 * m - 3 * c := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]
      refine (Finset.card_bij
        (fun (t : Fin (3 * m)) ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (3 * m - 3 * c)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩,
          by ext; rfl⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hge_layer : ∀ c, 3 * m - 3 * c ≤
        (Finset.univ.filter fun t : Fin (3 * m) => c < w t).card := by
      intro c
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3 * m))))
        (p := fun t => c < w t)
      have hcompl : (Finset.univ.filter fun t : Fin (3 * m) => ¬ c < w t).card ≤ 3 * c := by
        have hsub : (Finset.univ.filter fun t : Fin (3 * m) => ¬ c < w t) =
            Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsub]; exact hcap c
      rw [Finset.card_univ, Fintype.card_fin] at hp
      omega
    have hsum_layers :
        ∑ c ∈ Finset.range M, (Finset.univ.filter fun t : Fin (3 * m) => c < w t).card =
        ∑ c ∈ Finset.range M, (3 * m - 3 * c) := by
      rw [← hlayer w hw_le, htot_w, hlayer (fun t => m - t.val / 3) (fun _ => by omega)]
      exact Finset.sum_congr rfl fun c _ => hopt_card c
    intro c hc
    have hmem : c ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hdiff : ∑ r ∈ Finset.range M,
        ((Finset.univ.filter fun t : Fin (3 * m) => r < w t).card - (3 * m - 3 * r)) = 0 := by
      have hadd : (∑ r ∈ Finset.range M,
            ((Finset.univ.filter fun t : Fin (3 * m) => r < w t).card - (3 * m - 3 * r))) +
          ∑ r ∈ Finset.range M, (3 * m - 3 * r) =
          ∑ r ∈ Finset.range M, (Finset.univ.filter fun t : Fin (3 * m) => r < w t).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hge_layer r)
      omega
    have hc_eq : (Finset.univ.filter fun t : Fin (3 * m) => c < w t).card = 3 * m - 3 * c := by
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff) c hmem
      have := hge_layer c
      omega
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3 * m))))
      (p := fun t => c < w t)
    have hcompl : (Finset.univ.filter fun t : Fin (3 * m) => ¬ c < w t) =
        Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcompl, Finset.card_univ, Fintype.card_fin] at hp
    omega
  -- Now at every jump `s = 3 * i` (`1 ≤ i < m`), `Δ (3 * i) > 0`, forcing `w t ≤ m - i` for all
  -- `t ≥ 3 * i`.
  have hle_block : ∀ i : ℕ, i < m → ∀ t : Fin (3 * m), 3 * i ≤ t.val → w t ≤ m - i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      intro t _
      have hm_eq := hcap_eq m le_rfl
      have hall : (Finset.univ.filter fun t : Fin (3 * m) => w t ≤ m) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hm_eq, Fintype.card_fin])
      have ht : t ∈ Finset.univ.filter fun t : Fin (3 * m) => w t ≤ m := by
        rw [hall]; exact Finset.mem_univ t
      exact (Finset.mem_filter.mp ht).2
    · have hΔpos : 0 < Δ ⟨3 * i, by omega⟩ := by
        simp only [Δ, show 3 * i ≠ 0 by omega, ↓reduceDIte]
        have := hjump i (by omega) hi; linarith
      have hsuf := hsuf_eq ⟨3 * i, by omega⟩ hΔpos
      let A : Finset (Fin (3 * m)) := Finset.univ.filter fun t : Fin (3 * m) => 3 * i ≤ t.val
      have hAcard : A.card = 3 * m - 3 * i := by
        refine (Finset.card_bij
          (fun (t : Fin (3 * m)) ht =>
            (⟨t.val - 3 * i, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (3 * m - 3 * i)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - 3 * i = b.val - 3 * i := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun r _ => ⟨⟨3 * i + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
      let M := (∑ t ∈ A, w t) + m + 1
      have hlayer : ∀ (u : Fin (3 * m) → ℕ), (∀ t ∈ A, u t ≤ M) →
          ∑ t ∈ A, u t = ∑ c ∈ Finset.range M, (A.filter fun t => c < u t).card := by
        intro u hu
        have hu_eq : ∀ t ∈ A, u t = ∑ c ∈ Finset.range M, if c < u t then 1 else 0 := by
          intro t ht
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfilt : (Finset.range M).filter (fun c => c < u t) = Finset.range (u t) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_range]; have := hu t ht; omega
          rw [hfilt, Finset.card_range]
        calc
          ∑ t ∈ A, u t = ∑ t ∈ A, ∑ c ∈ Finset.range M, if c < u t then 1 else 0 :=
            Finset.sum_congr rfl hu_eq
          _ = ∑ c ∈ Finset.range M, ∑ t ∈ A, if c < u t then 1 else 0 := Finset.sum_comm
          _ = ∑ c ∈ Finset.range M, (A.filter fun t => c < u t).card := by
            refine Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_filter]; simp
      have hw_le : ∀ t ∈ A, w t ≤ M := fun t ht => by
        have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) ht; omega
      have hge_c : ∀ c, 3 * m - 3 * i - 3 * c ≤ (A.filter fun t => c < w t).card := by
        intro c
        have hp := Finset.card_filter_add_card_filter_not (s := A) (p := fun t => c < w t)
        have hcompl : (A.filter fun t => ¬ c < w t).card ≤ 3 * c := by
          have hsub : (A.filter fun t => ¬ c < w t) ⊆
              Finset.univ.filter fun t : Fin (3 * m) => w t ≤ c := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
          exact (Finset.card_le_card hsub).trans (hcap c)
        omega
      have hopt_c : ∀ c, (A.filter fun t => c < m - t.val / 3).card = 3 * m - 3 * i - 3 * c := by
        intro c
        have hfilt : (A.filter fun t => c < m - t.val / 3) =
            Finset.univ.filter fun t : Fin (3 * m) => 3 * i ≤ t.val ∧ t.val + 3 * c < 3 * m := by
          ext t; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt]
        refine (Finset.card_bij
          (fun (t : Fin (3 * m)) ht =>
            (⟨t.val - 3 * i, by have := (Finset.mem_filter.mp ht).2; omega⟩ :
              Fin (3 * m - 3 * i - 3 * c)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - 3 * i = b.val - 3 * i := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun r _ => ⟨⟨3 * i + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
      have hsum_layers :
          ∑ c ∈ Finset.range M, (A.filter fun t => c < w t).card =
          ∑ c ∈ Finset.range M, (3 * m - 3 * i - 3 * c) := by
        change ∑ t ∈ A, w t = ∑ t ∈ A, (m - t.val / 3) at hsuf
        rw [← hlayer w hw_le, hsuf, hlayer (fun t => m - t.val / 3) (fun _ _ => by omega)]
        exact Finset.sum_congr rfl fun c _ => hopt_c c
      have hdiff : ∑ r ∈ Finset.range M,
          ((A.filter fun t => r < w t).card - (3 * m - 3 * i - 3 * r)) = 0 := by
        have hadd : (∑ r ∈ Finset.range M,
              ((A.filter fun t => r < w t).card - (3 * m - 3 * i - 3 * r))) +
            ∑ r ∈ Finset.range M, (3 * m - 3 * i - 3 * r) =
            ∑ r ∈ Finset.range M, (A.filter fun t => r < w t).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hge_c r)
        omega
      have hc0 : (A.filter fun t => m - i < w t).card = 0 := by
        have hmem : m - i ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        have h0 := (Finset.sum_eq_zero_iff.mp hdiff) (m - i) hmem
        have hsub0 : 3 * m - 3 * i - 3 * (m - i) = 0 := by omega
        omega
      intro t ht
      by_contra hgt
      have hmemA : t ∈ A.filter fun t => m - i < w t :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, by omega⟩
      have hpos := Finset.card_pos.mpr ⟨t, hmemA⟩
      omega
  refine ⟨hcap_eq, fun t => ?_⟩
  have hle_t : w t ≤ m - t.val / 3 := hle_block (t.val / 3) (by omega) t (by omega)
  have hge_t : m - t.val / 3 ≤ w t := by
    by_cases hlast : t.val / 3 + 1 = m
    · have hc0 := hcap_eq 0 (by omega)
      have hne0 : w t ≠ 0 := by
        intro hw0
        have hm : t ∈ Finset.univ.filter fun r : Fin (3 * m) => w r ≤ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have := Finset.card_pos.mpr ⟨t, hm⟩
        omega
      omega
    · set j := t.val / 3 + 1
      have hj : j < m := by omega
      let Bset : Finset (Fin (3 * m)) := Finset.univ.filter fun r : Fin (3 * m) => 3 * j ≤ r.val
      let Wset : Finset (Fin (3 * m)) := Finset.univ.filter fun r : Fin (3 * m) => w r ≤ m - j
      have hsub : Bset ⊆ Wset := fun r hr =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_block j hj r (Finset.mem_filter.mp hr).2⟩
      have hBcard : Bset.card = 3 * (m - j) := by
        refine (Finset.card_bij
          (fun (r : Fin (3 * m)) hr =>
            (⟨r.val - 3 * j, by have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (3 * (m - j))))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - 3 * j = b.val - 3 * j := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun r _ => ⟨⟨3 * j + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
      have hWcard : Wset.card = 3 * (m - j) := hcap_eq (m - j) (by omega)
      have heqBW : Bset = Wset := Finset.eq_of_subset_of_card_le hsub (by omega)
      by_contra hlt
      have htW : t ∈ Wset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [← heqBW] at htW
      have htB := (Finset.mem_filter.mp htW).2
      omega
  omega

/-! ### Exact weighted-sum decomposition for `Min-Σ|Prefixsum|` with one negative element -/

/-- Exact weighted-sum decomposition for `Min-Σ|Prefixsum|` when exactly one element `π k` is
negative and the total sum is strictly positive (`main.tex:706-718`). -/
theorem prefixSum_oneNeg_general_decomp {n : ℕ} {S : Fin n → ℝ}
    (π : Equiv.Perm (Fin n)) (k : Fin n)
    (hpos_other : ∀ j : Fin n, j ≠ k → 0 < S (π j))
    (hsum_pos : 0 < ∑ i : Fin n, S i) :
    (0 ≤ prefixSum S π (k.val + 1) ∧
      ∑ j : Fin n, ((if j.val < k.val then k.val - j.val
          else if j.val = k.val then 0 else n - j.val : ℕ) : ℝ) * S (π j) ≤
        minPrefixSumCost S π) ∨
    (∃ ℓ : Fin n, k.val ≤ ℓ.val ∧ ℓ.val + 1 < n ∧
      prefixSum S π (ℓ.val + 1) < 0 ∧ 0 ≤ prefixSum S π (ℓ.val + 2) ∧
      minPrefixSumCost S π =
        (∑ j : Fin n, ((if j.val < k.val then k.val - j.val
            else if j.val = k.val then 0
            else if j.val ≤ ℓ.val then j.val - k.val
            else if j.val = ℓ.val + 1 then 0
            else n - j.val : ℕ) : ℝ) * S (π j)) +
        ((ℓ.val + 1 - k.val : ℕ) : ℝ) * (-prefixSum S π (ℓ.val + 1)) +
        ((n - (ℓ.val + 1) : ℕ) : ℝ) * prefixSum S π (ℓ.val + 2)) := by
  have hP_pos_before : ∀ r : Fin n, r.val < k.val → 0 ≤ prefixSum S π (r.val + 1) := by
    intro r hr
    rw [prefixSum_eq_sum]
    exact Finset.sum_nonneg fun j hj => by
      have hjlt : j.val < r.val + 1 := (Finset.mem_filter.mp hj).2
      exact (hpos_other j (fun h => by rw [h] at hjlt; omega)).le
  have hP_step : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ n →
      prefixSum S π m₂ = prefixSum S π m₁ +
        ∑ j : Fin n with m₁ ≤ j.val ∧ j.val < m₂, S (π j) := by
    intro m₁ m₂ h12 h2n
    rw [prefixSum_eq_sum, prefixSum_eq_sum]
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < m₁)
        (Finset.univ.filter fun j : Fin n => m₁ ≤ j.val ∧ j.val < m₂) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hPn : prefixSum S π n = ∑ i : Fin n, S i := by
    rw [prefixSum_eq_sum]
    have hall : (Finset.univ.filter fun j : Fin n => j.val < n) = Finset.univ := by
      ext j; simp
    rw [hall, Equiv.sum_comp π S]
  have hsum_before :
      ∑ r : Fin n with r.val < k.val, |prefixSum S π (r.val + 1)| =
        ∑ j : Fin n with j.val < k.val, ((k.val - j.val : ℕ) : ℝ) * S (π j) := by
    have h1 :
        ∑ r : Fin n with r.val < k.val, |prefixSum S π (r.val + 1)| =
        ∑ r : Fin n with r.val < k.val, ∑ j : Fin n, if j.val ≤ r.val then S (π j) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r.val < k.val := (Finset.mem_filter.mp hr).2
      rw [abs_of_nonneg (hP_pos_before r hrk), prefixSum_eq_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> first | rfl | omega
    rw [h1, Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ r : Fin n with r.val < k.val, if j.val ≤ r.val then S (π j) else 0) =
        if j.val < k.val then ((k.val - j.val : ℕ) : ℝ) * S (π j) else 0 := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hjk : j.val < k.val
      · simp only [hjk, ↓reduceIte]
        congr 1
        have hcard :
            ((Finset.univ.filter fun r : Fin n => r.val < k.val).filter
              fun r : Fin n => j.val ≤ r.val).card = k.val - j.val := by
          refine (Finset.card_bij
            (fun (r : Fin n) hr =>
              (⟨r.val - j.val, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
                have h2 := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (k.val - j.val)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              have ha2 := (Finset.mem_filter.mp ha).2
              have hb2 := (Finset.mem_filter.mp hb).2
              have hv : a.val - j.val = b.val - j.val := by simpa using congrArg Fin.val h
              exact Fin.ext (by omega))
            (fun r _ => ⟨⟨j.val + r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                by dsimp; omega⟩, by ext; dsimp; omega⟩)).trans
            (by rw [Finset.card_univ, Fintype.card_fin])
        rw [hcard]
      · simp only [hjk, ↓reduceIte]
        have hemp : ((Finset.univ.filter fun r : Fin n => r.val < k.val).filter
            fun r : Fin n => j.val ≤ r.val) = ∅ := by ext r; simp; omega
        rw [hemp]; simp
    simp_rw [hinner, ← Finset.sum_filter]
  by_cases hPk : 0 ≤ prefixSum S π (k.val + 1)
  · left
    refine ⟨hPk, ?_⟩
    rw [minPrefixSumCost_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun r : Fin n => r.val < k.val) (f := fun r : Fin n => |prefixSum S π (r.val + 1)|)]
    rw [hsum_before]
    have hafter :
        ∑ j : Fin n with k.val < j.val, ((n - j.val : ℕ) : ℝ) * S (π j) ≤
          ∑ r : Fin n with ¬ r.val < k.val, |prefixSum S π (r.val + 1)| := by
      have hge_term : ∀ r : Fin n, ¬ r.val < k.val →
          ∑ j : Fin n with k.val < j.val ∧
            j.val ≤ r.val, S (π j) ≤ |prefixSum S π (r.val + 1)| := by
        intro r hr
        have hstep := hP_step (k.val + 1) (r.val + 1) (by omega) (by omega)
        have hnn : 0 ≤ ∑ j : Fin n with k.val + 1 ≤ j.val ∧ j.val < r.val + 1, S (π j) :=
          Finset.sum_nonneg fun j hj =>
            (hpos_other j (fun h => by have :=
              (Finset.mem_filter.mp hj).2; rw [h] at this; omega)).le
        have hPnn : 0 ≤ prefixSum S π (r.val + 1) := by linarith
        rw [abs_of_nonneg hPnn, hstep]
        have hcongr : ∑ j : Fin n with k.val < j.val ∧ j.val ≤ r.val, S (π j) =
            ∑ j : Fin n with k.val + 1 ≤ j.val ∧ j.val < r.val + 1, S (π j) :=
          Finset.sum_congr (by ext j; simp; omega) fun _ _ => rfl
        linarith
      have hle_sum :
          ∑ r : Fin n with ¬ r.val < k.val,
            (∑ j : Fin n with k.val < j.val ∧ j.val ≤ r.val, S (π j)) ≤
          ∑ r : Fin n with ¬ r.val < k.val, |prefixSum S π (r.val + 1)| :=
        Finset.sum_le_sum fun r hr => hge_term r (Finset.mem_filter.mp hr).2
      have hlhs :
          ∑ r : Fin n with ¬ r.val < k.val,
            (∑ j : Fin n with k.val < j.val ∧ j.val ≤ r.val, S (π j)) =
          ∑ j : Fin n with k.val < j.val, ((n - j.val : ℕ) : ℝ) * S (π j) := by
        have h1 :
            ∑ r : Fin n with ¬ r.val < k.val,
              (∑ j : Fin n with k.val < j.val ∧ j.val ≤ r.val, S (π j)) =
            ∑ r : Fin n with ¬ r.val < k.val,
              ∑ j : Fin n, if k.val < j.val ∧ j.val ≤ r.val then S (π j) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        rw [h1, Finset.sum_comm]
        have hinner : ∀ j : Fin n,
            (∑ r : Fin n with ¬ r.val < k.val,
              if k.val < j.val ∧ j.val ≤ r.val then S (π j) else 0) =
            if k.val < j.val then ((n - j.val : ℕ) : ℝ) * S (π j) else 0 := by
          intro j
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases hkj : k.val < j.val
          · conv_rhs => simp only [hkj, ↓reduceIte]
            congr 1
            have hcard :
                ((Finset.univ.filter fun r : Fin n => ¬ r.val < k.val).filter
                  fun r : Fin n => k.val < j.val ∧ j.val ≤ r.val).card = n - j.val := by
              refine (Finset.card_bij
                (fun (r : Fin n) hr => (⟨r.val - j.val, by
                  have h2 := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (n - j.val)))
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb h => by
                  have ha2 := (Finset.mem_filter.mp ha).2
                  have hb2 := (Finset.mem_filter.mp hb).2
                  have hv : a.val - j.val = b.val - j.val := by simpa using congrArg Fin.val h
                  exact Fin.ext (by omega))
                (fun r _ => ⟨⟨j.val + r.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                    by dsimp; omega⟩, by ext; dsimp; omega⟩)).trans
                (by rw [Finset.card_univ, Fintype.card_fin])
            rw [hcard]
          · conv_rhs => simp only [hkj, ↓reduceIte]
            have hemp : ((Finset.univ.filter fun r : Fin n => ¬ r.val < k.val).filter
                fun r : Fin n => k.val < j.val ∧ j.val ≤ r.val) = ∅ := by ext r; simp [hkj]
            rw [hemp]; simp
        simp_rw [hinner, ← Finset.sum_filter]
      linarith
    have hsplit_lhs :
        ∑ j : Fin n, ((if j.val < k.val then k.val - j.val
            else if j.val = k.val then 0 else n - j.val : ℕ) : ℝ) * S (π j) =
        (∑ j : Fin n with j.val < k.val, ((k.val - j.val : ℕ) : ℝ) * S (π j)) +
        (∑ j : Fin n with k.val < j.val, ((n - j.val : ℕ) : ℝ) * S (π j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun j : Fin n => j.val < k.val)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => by
          have := (Finset.mem_filter.mp hj).2; simp [this]
      · rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun j : Fin n => ¬ j.val < k.val) (fun j : Fin n => j.val = k.val)]
        have h0 : ∑ j ∈ (Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
            (fun j : Fin n => j.val = k.val),
            ((if j.val < k.val then k.val - j.val
              else if j.val = k.val then 0 else n - j.val : ℕ) : ℝ) * S (π j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have h2 := (Finset.mem_filter.mp hj).2
          simp [h2]
        rw [h0, zero_add]
        have hfilt : ((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
            fun j : Fin n => ¬ j.val = k.val) =
              Finset.univ.filter fun j : Fin n => k.val < j.val := by
          ext j; simp; omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun j hj => by
          have := (Finset.mem_filter.mp hj).2
          have h1 : ¬ j.val < k.val := by omega
          have h2 : j.val ≠ k.val := by omega
          simp [h1, h2]
    linarith
  · right
    push Not at hPk
    -- Let `ℓ` be the largest index `r` with `prefixSum S π (r.val + 1) < 0`.
    let negSet : Finset (Fin n) := Finset.univ.filter fun r : Fin n => prefixSum S π (r.val + 1) < 0
    have hne_neg : negSet.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk⟩⟩
    let ℓ : Fin n := negSet.max' hne_neg
    have hℓ_neg : prefixSum S π (ℓ.val + 1) < 0 :=
      (Finset.mem_filter.mp (Finset.max'_mem negSet hne_neg)).2
    have hk_le_ℓ : k.val ≤ ℓ.val :=
      Finset.le_max' negSet k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk⟩)
    have hℓ_lt : ℓ.val + 1 < n := by
      by_contra hge
      have heq : ℓ.val + 1 = n := by omega
      rw [heq, hPn] at hℓ_neg
      linarith
    have hℓ_next_nn : 0 ≤ prefixSum S π (ℓ.val + 2) := by
      by_contra hlt
      push Not at hlt
      let ℓ1 : Fin n := ⟨ℓ.val + 1, hℓ_lt⟩
      have hmem : ℓ1 ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := Finset.le_max' negSet ℓ1 hmem
      have : ℓ1.val ≤ ℓ.val := hle
      dsimp [ℓ1] at this; omega
    have hneg_mid : ∀ r : Fin n, k.val ≤ r.val → r.val ≤ ℓ.val →
        prefixSum S π (r.val + 1) < 0 := by
      intro r hkr hrℓ
      have hstep := hP_step (r.val + 1) (ℓ.val + 1) (by omega) (by omega)
      have hnn : 0 ≤ ∑ j : Fin n with r.val + 1 ≤ j.val ∧ j.val < ℓ.val + 1, S (π j) :=
        Finset.sum_nonneg fun j hj =>
          (hpos_other j (fun h => by have := (Finset.mem_filter.mp hj).2; rw [h] at this; omega)).le
      linarith
    have hnn_after : ∀ r : Fin n, ℓ.val + 1 ≤ r.val → 0 ≤ prefixSum S π (r.val + 1) := by
      intro r hr
      have hstep := hP_step (ℓ.val + 2) (r.val + 1) (by omega) (by omega)
      have hnn : 0 ≤ ∑ j : Fin n with ℓ.val + 2 ≤ j.val ∧ j.val < r.val + 1, S (π j) :=
        Finset.sum_nonneg fun j hj =>
          (hpos_other j (fun h => by have := (Finset.mem_filter.mp hj).2; rw [h] at this; omega)).le
      linarith
    refine ⟨ℓ, hk_le_ℓ, hℓ_lt, hℓ_neg, hℓ_next_nn, ?_⟩
    rw [minPrefixSumCost_eq_sum]
    -- Partition `Fin n` into `r < k`, `k ≤ r ≤ ℓ`, and `ℓ + 1 ≤ r`.
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun r : Fin n => r.val < k.val)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun r : Fin n => ¬ r.val < k.val) (fun r : Fin n => r.val ≤ ℓ.val)]
    have hmid_filt : ((Finset.univ.filter fun r : Fin n => ¬ r.val < k.val).filter
        fun r : Fin n => r.val ≤ ℓ.val) =
        Finset.univ.filter fun r : Fin n => k.val ≤ r.val ∧ r.val ≤ ℓ.val := by
      ext r; simp
    have htail_filt : ((Finset.univ.filter fun r : Fin n => ¬ r.val < k.val).filter
        fun r : Fin n => ¬ r.val ≤ ℓ.val) =
        Finset.univ.filter fun r : Fin n => ℓ.val + 1 ≤ r.val := by
      ext r; simp; omega
    rw [hmid_filt, htail_filt, hsum_before]
    have hsum_mid :
        ∑ r : Fin n with k.val ≤ r.val ∧ r.val ≤ ℓ.val, |prefixSum S π (r.val + 1)| =
          ((ℓ.val + 1 - k.val : ℕ) : ℝ) * (-prefixSum S π (ℓ.val + 1)) +
            ∑ j : Fin n with k.val < j.val ∧
              j.val ≤ ℓ.val, ((j.val - k.val : ℕ) : ℝ) * S (π j) := by
      have hterm : ∀ r ∈ (Finset.univ.filter fun r : Fin n => k.val ≤ r.val ∧ r.val ≤ ℓ.val),
          |prefixSum S π (r.val + 1)| =
            (-prefixSum S π (ℓ.val + 1)) +
              ∑ j : Fin n, if r.val < j.val ∧ j.val ≤ ℓ.val then S (π j) else 0 := by
        intro r hr
        obtain ⟨hkr, hrℓ⟩ := (Finset.mem_filter.mp hr).2
        rw [abs_of_neg (hneg_mid r hkr hrℓ), ← Finset.sum_filter]
        have hstep := hP_step (r.val + 1) (ℓ.val + 1) (by omega) (by omega)
        have hcongr : ∑ j : Fin n with r.val + 1 ≤ j.val ∧ j.val < ℓ.val + 1, S (π j) =
            ∑ j : Fin n with r.val < j.val ∧ j.val ≤ ℓ.val, S (π j) :=
          Finset.sum_congr (by ext j; simp; omega) fun _ _ => rfl
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_comm]
      have hcard_mid : (Finset.univ.filter fun r : Fin n => k.val ≤ r.val ∧ r.val ≤ ℓ.val).card =
          ℓ.val + 1 - k.val := by
        refine (Finset.card_bij
          (fun (r : Fin n) hr => (⟨r.val - k.val, by
            have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (ℓ.val + 1 - k.val)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - k.val = b.val - k.val := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun r _ => ⟨⟨k.val + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
      rw [hcard_mid]
      congr 1
      have hinner : ∀ j : Fin n,
          (∑ r : Fin n with k.val ≤ r.val ∧ r.val ≤ ℓ.val,
            if r.val < j.val ∧ j.val ≤ ℓ.val then S (π j) else 0) =
          if k.val < j.val ∧ j.val ≤ ℓ.val then ((j.val - k.val : ℕ) : ℝ) * S (π j) else 0 := by
        intro j
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hj : k.val < j.val ∧ j.val ≤ ℓ.val
        · conv_rhs => simp only [hj, ↓reduceIte]
          congr 1
          have hcard :
              ((Finset.univ.filter fun r : Fin n => k.val ≤ r.val ∧ r.val ≤ ℓ.val).filter
                fun r : Fin n => r.val < j.val ∧ j.val ≤ ℓ.val).card = j.val - k.val := by
            refine (Finset.card_bij
              (fun (r : Fin n) hr => (⟨r.val - k.val, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
                have h2 := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (j.val - k.val)))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
                have hv : a.val - k.val = b.val - k.val := by simpa using congrArg Fin.val h
                exact Fin.ext (by omega))
              (fun r _ => ⟨⟨k.val + r.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  by dsimp; omega⟩, by ext; dsimp; omega⟩)).trans
              (by rw [Finset.card_univ, Fintype.card_fin])
          rw [hcard]
        · conv_rhs => simp only [hj, ↓reduceIte]
          have hemp : ((Finset.univ.filter fun r : Fin n => k.val ≤ r.val ∧ r.val ≤ ℓ.val).filter
              fun r : Fin n => r.val < j.val ∧ j.val ≤ ℓ.val) = ∅ := by ext r; simp; omega
          rw [hemp]; simp
      simp_rw [hinner, ← Finset.sum_filter]
    have hsum_tail :
        ∑ r : Fin n with ℓ.val + 1 ≤ r.val, |prefixSum S π (r.val + 1)| =
          ((n - (ℓ.val + 1) : ℕ) : ℝ) * prefixSum S π (ℓ.val + 2) +
            ∑ j : Fin n with ℓ.val + 1 < j.val, ((n - j.val : ℕ) : ℝ) * S (π j) := by
      have hterm : ∀ r ∈ (Finset.univ.filter fun r : Fin n => ℓ.val + 1 ≤ r.val),
          |prefixSum S π (r.val + 1)| =
            prefixSum S π (ℓ.val + 2) +
              ∑ j : Fin n, if ℓ.val + 1 < j.val ∧ j.val ≤ r.val then S (π j) else 0 := by
        intro r hr
        have hrℓ := (Finset.mem_filter.mp hr).2
        rw [abs_of_nonneg (hnn_after r hrℓ), ← Finset.sum_filter]
        have hstep := hP_step (ℓ.val + 2) (r.val + 1) (by omega) (by omega)
        have hcongr : ∑ j : Fin n with ℓ.val + 2 ≤ j.val ∧ j.val < r.val + 1, S (π j) =
            ∑ j : Fin n with ℓ.val + 1 < j.val ∧ j.val ≤ r.val, S (π j) :=
          Finset.sum_congr (by ext j; simp; omega) fun _ _ => rfl
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_comm]
      have hcard_tail : (Finset.univ.filter fun r : Fin n => ℓ.val + 1 ≤ r.val).card =
          n - (ℓ.val + 1) := by
        refine (Finset.card_bij
          (fun (r : Fin n) hr => (⟨r.val - (ℓ.val + 1), by
            have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (n - (ℓ.val + 1))))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - (ℓ.val + 1) = b.val - (ℓ.val + 1) := by
              simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun r _ => ⟨⟨ℓ.val + 1 + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
      rw [hcard_tail]
      congr 1
      have hinner : ∀ j : Fin n,
          (∑ r : Fin n with ℓ.val + 1 ≤ r.val,
            if ℓ.val + 1 < j.val ∧ j.val ≤ r.val then S (π j) else 0) =
          if ℓ.val + 1 < j.val then ((n - j.val : ℕ) : ℝ) * S (π j) else 0 := by
        intro j
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hj : ℓ.val + 1 < j.val
        · conv_rhs => simp only [hj, ↓reduceIte]
          congr 1
          have hcard :
              ((Finset.univ.filter fun r : Fin n => ℓ.val + 1 ≤ r.val).filter
                fun r : Fin n => ℓ.val + 1 < j.val ∧ j.val ≤ r.val).card = n - j.val := by
            refine (Finset.card_bij
              (fun (r : Fin n) hr => (⟨r.val - j.val, by
                have h2 := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (n - j.val)))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have ha2 := (Finset.mem_filter.mp ha).2
                have hb2 := (Finset.mem_filter.mp hb).2
                have hv : a.val - j.val = b.val - j.val := by simpa using congrArg Fin.val h
                exact Fin.ext (by omega))
              (fun r _ => ⟨⟨j.val + r.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  by dsimp; omega⟩, by ext; dsimp; omega⟩)).trans
              (by rw [Finset.card_univ, Fintype.card_fin])
          rw [hcard]
        · conv_rhs => simp only [hj, ↓reduceIte]
          have hemp : ((Finset.univ.filter fun r : Fin n => ℓ.val + 1 ≤ r.val).filter
              fun r : Fin n => ℓ.val + 1 < j.val ∧ j.val ≤ r.val) = ∅ := by ext r; simp [hj]
          rw [hemp]; simp
      simp_rw [hinner, ← Finset.sum_filter]
    rw [hsum_mid, hsum_tail]
    have hsplit_all :
        ∑ j : Fin n, ((if j.val < k.val then k.val - j.val
            else if j.val = k.val then 0
            else if j.val ≤ ℓ.val then j.val - k.val
            else if j.val = ℓ.val + 1 then 0
            else n - j.val : ℕ) : ℝ) * S (π j) =
        (∑ j : Fin n with j.val < k.val, ((k.val - j.val : ℕ) : ℝ) * S (π j)) +
        (∑ j : Fin n with k.val < j.val ∧ j.val ≤ ℓ.val, ((j.val - k.val : ℕ) : ℝ) * S (π j)) +
        (∑ j : Fin n with ℓ.val + 1 < j.val, ((n - j.val : ℕ) : ℝ) * S (π j)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun j : Fin n => j.val < k.val)
        (fun j => ((if j.val < k.val then k.val - j.val
          else if j.val = k.val then 0
          else if j.val ≤ ℓ.val then j.val - k.val
          else if j.val = ℓ.val + 1 then 0
          else n - j.val : ℕ) : ℝ) * S (π j))
      rw [← h1]
      have h2 := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun j : Fin n => ¬ j.val < k.val)
        (fun j : Fin n => j.val ≤ ℓ.val)
        (fun j => ((if j.val < k.val then k.val - j.val
          else if j.val = k.val then 0
          else if j.val ≤ ℓ.val then j.val - k.val
          else if j.val = ℓ.val + 1 then 0
          else n - j.val : ℕ) : ℝ) * S (π j))
      rw [← h2, add_assoc]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => by
          have := (Finset.mem_filter.mp hj).2; simp [this]
      · congr 1
        · rw [← Finset.sum_filter_add_sum_filter_not
            ((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
              fun j : Fin n => j.val ≤ ℓ.val)
            (fun j : Fin n => j.val = k.val)]
          have hz : ∑ j ∈ ((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
              fun j : Fin n => j.val ≤ ℓ.val).filter (fun j : Fin n => j.val = k.val),
              ((if j.val < k.val then k.val - j.val
                else if j.val = k.val then 0
                else if j.val ≤ ℓ.val then j.val - k.val
                else if j.val = ℓ.val + 1 then 0
                else n - j.val : ℕ) : ℝ) * S (π j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjk := (Finset.mem_filter.mp hj).2
            simp [hjk]
          rw [hz, zero_add]
          have hf : (((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
              fun j : Fin n => j.val ≤ ℓ.val).filter fun j : Fin n => ¬ j.val = k.val) =
              Finset.univ.filter fun j : Fin n => k.val < j.val ∧ j.val ≤ ℓ.val := by
            ext j; simp; omega
          rw [hf]
          refine Finset.sum_congr rfl fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            have h1' : ¬ j.val < k.val := by omega
            have h2' : j.val ≠ k.val := by omega
            simp [h1', h2', this.2]
        · rw [← Finset.sum_filter_add_sum_filter_not
            ((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
              fun j : Fin n => ¬ j.val ≤ ℓ.val)
            (fun j : Fin n => j.val = ℓ.val + 1)]
          have hz : ∑ j ∈ ((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
              fun j : Fin n => ¬ j.val ≤ ℓ.val).filter (fun j : Fin n => j.val = ℓ.val + 1),
              ((if j.val < k.val then k.val - j.val
                else if j.val = k.val then 0
                else if j.val ≤ ℓ.val then j.val - k.val
                else if j.val = ℓ.val + 1 then 0
                else n - j.val : ℕ) : ℝ) * S (π j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjl := (Finset.mem_filter.mp hj).2
            have h1' : ¬ j.val < k.val := by omega
            have h2' : j.val ≠ k.val := by omega
            have h3' : ¬ j.val ≤ ℓ.val := by omega
            simp only [h1', h2', h3', ↓reduceIte]
            simp [hjl]
          rw [hz, zero_add]
          have hf : (((Finset.univ.filter fun j : Fin n => ¬ j.val < k.val).filter
              fun j : Fin n => ¬ j.val ≤ ℓ.val).filter fun j : Fin n => ¬ j.val = ℓ.val + 1) =
              Finset.univ.filter fun j : Fin n => ℓ.val + 1 < j.val := by
            ext j; simp; omega
          rw [hf]
          refine Finset.sum_congr rfl fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            have h1' : ¬ j.val < k.val := by omega
            have h2' : j.val ≠ k.val := by omega
            have h3' : ¬ j.val ≤ ℓ.val := by omega
            have h4' : j.val ≠ ℓ.val + 1 := by omega
            simp [h1', h2', h3', h4']
    linarith

/-! ### Correctness of `oneInTwoPartitionToOneNeg` and Theorem 3.10 -/

/-- Sum of the first `m` positive integers `∑_{i=0}^{m-1} (i + 1) = m * (m + 1) / 2`. -/
theorem sum_range_succ (m : ℕ) :
    ∑ i : Fin m, (i.val + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hmul : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    have heven : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    obtain ⟨t, ht⟩ := heven
    rw [hmul, ht]; omega


end Papers.arxiv_2506_21175
