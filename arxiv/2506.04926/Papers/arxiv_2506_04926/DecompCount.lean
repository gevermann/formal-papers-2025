module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Anaïs Denis, Bastien
   Cazaux, "Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the
   Extended Burrows-Wheeler Transform", arXiv:2506.04926, https://arxiv.org/abs/2506.04926.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2506_04926.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Counting $k$-Restricted Decompositions and Exponential Asymptotics

Formalizes Section 3 (`sec:cardinal`, `main.tex:268-302`) and Theorem 1 (`thm:cardinal`,
`main.tex:237-239`) of *Decomposing Words for Enhanced Compression: Exploring the Number of Runs
in the Extended Burrows-Wheeler Transform* (`arXiv:2506.04926`).

## Main definitions

- `genFib`: the generalized Fibonacci numbers $G_n^c$ (`main.tex:278`).
- `charPolyGenFib`: the characteristic polynomial $X^c - X^{c-1} - 1 \in \mathbb{C}[X]$
  (`main.tex:288`).
- `dominantRoot`, `dominantCoeff`: the unique real root $r > 1$ of $X^c - X^{c-1} - 1$ and its
  positive Lagrange-interpolation coefficient in the closed form for $G_n^c$.

## Main results

- `harris_styles_sum`: $\sum_{j=0}^{\lfloor n/c \rfloor} \binom{n - cj + j}{j} = G_n^c$
  (`main.tex:277`).
- `prop_compositions_cardinal`: Proposition 2 (`prop:compositions_cardinal`, `main.tex:284-286`),
  $|\mathcal{D}_k(w)| = G_{n - (k+1)}^{k+1}$ for $k \ge 1$, $n \ge k+1$, $w \in \Sigma^n$.
- `unordered_kRestrictedDecomps_counterexample`: concrete counterexample showing that unordered
  multisets of factors fail Proposition 2 at $w = ababab$, $k = 1$.
- `exists_complex_root_norm_gt_one`: unnumbered Lemma (`main.tex:293-295`), showing
  $X^c - X^{c-1} - 1$ has a complex root $r$ with $|r| > 1$.
- `genFib_eq_sum_roots`: exact root-sum closed form for $G_n^c$ via Lagrange interpolation.
- `thm_cardinal`: Theorem 1 (`thm:cardinal`, `main.tex:237-239`), establishing exponential
  asymptotics $|\mathcal{D}_k(w)| \sim |P(n)| \cdot r^n$ with $r > 1$ and $P \in \mathbb{C}[X]$.
-/

public section

namespace Papers.arxiv_2506_04926

open Polynomial Filter
open scoped Asymptotics Topology

/-! ### Generalized Fibonacci Numbers and Proposition 2 (`main.tex:274-286`) -/

/-- The generalized Fibonacci numbers $G_n^c$ (`main.tex:278`): for $c \ge 1$,
$G_0^c = \dots = G_{c-1}^c = 1$ and $G_n^c = G_{n-1}^c + G_{n-c}^c$ for $n \ge c$. -/
def genFib (c : ℕ) : ℕ → ℕ
  | n =>
    if c = 0 then 0
    else if n < c then 1
    else genFib c (n - 1) + genFib c (n - c)
termination_by n => n
decreasing_by all_goals omega

theorem genFib_of_lt {c n : ℕ} (hc : 1 ≤ c) (hn : n < c) : genFib c n = 1 := by
  rw [genFib]
  have h0 : c ≠ 0 := by omega
  simp [h0, hn]

theorem genFib_of_le {c n : ℕ} (hc : 1 ≤ c) (hn : c ≤ n) :
    genFib c n = genFib c (n - 1) + genFib c (n - c) := by
  rw [genFib]
  have h0 : c ≠ 0 := by omega
  have hlt : ¬ n < c := by omega
  simp [h0, hlt]

/-- Harris & Styles binomial-sum identity (`main.tex:277`):
$\sum_{j=0}^{\lfloor n/c \rfloor} \binom{n - cj + j}{j} = G_n^c$. -/
theorem harris_styles_sum {c : ℕ} (hc : 1 ≤ c) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (n / c + 1), Nat.choose (n - c * j + j) j = genFib c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < c
    · rw [genFib_of_lt hc hlt, Nat.div_eq_of_lt hlt]
      simp
    · have hle : c ≤ n := Nat.le_of_not_lt hlt
      rw [genFib_of_le hc hle, ← ih (n - 1) (by omega), ← ih (n - c) (by omega)]
      have hdiv_pos : 0 < n / c := Nat.div_pos hle hc
      have hdiv_sub : (n - c) / c = n / c - 1 := by
        have h1 : n / c = (n - c + c) / c := by rw [Nat.sub_add_cancel hle]
        rw [h1, Nat.add_div_right _ (by omega : 0 < c), Nat.add_sub_cancel]
      have hpascal : ∀ j : ℕ, c * (j + 1) ≤ n - 1 →
          Nat.choose (n - c * (j + 1) + (j + 1)) (j + 1) =
            Nat.choose (n - 1 - c * (j + 1) + (j + 1)) (j + 1) +
            Nat.choose ((n - c) - c * j + j) j := by
        intro j hj
        have hmul : c * (j + 1) = c + c * j := by ring
        have h1 : n - c * (j + 1) + (j + 1) = ((n - c) - c * j + j) + 1 := by omega
        have h2 : n - 1 - c * (j + 1) + (j + 1) = (n - c) - c * j + j := by omega
        rw [h1, h2, Nat.choose_succ_succ, Nat.add_comm]
      by_cases hdvd : c ∣ n
      · obtain ⟨m, hm⟩ := hdvd
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · omega
          · exact hpos
        have hnc : n / c = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
        have hn1c : (n - 1) / c = m - 1 := by
          have hcm : (m - 1) * c + c = c * m := by
            calc (m - 1) * c + c = (m - 1 + 1) * c := by ring
              _ = m * c := by rw [Nat.sub_add_cancel hm_pos]
              _ = c * m := Nat.mul_comm _ _
          have hlt1 : (m - 1) * c ≤ n - 1 := by omega
          have hlt2 : n - 1 < (m - 1 + 1) * c := by
            rw [Nat.sub_add_cancel hm_pos, Nat.mul_comm]; omega
          exact Nat.div_eq_of_lt_le hlt1 hlt2
        rw [hdiv_sub, hnc, hn1c, Nat.sub_add_cancel hm_pos]
        have hstep : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        have hlhs : ∑ j ∈ Finset.range (m + 1), Nat.choose (n - c * j + j) j =
            (∑ j ∈ Finset.range (m - 1), Nat.choose (n - c * (j + 1) + (j + 1)) (j + 1)) +
              1 + 1 := by
          rw [Finset.sum_range_succ]
          have hlast : Nat.choose (n - c * m + m) m = 1 := by
            rw [← hm, Nat.sub_self, Nat.zero_add, Nat.choose_self]
          rw [hlast]
          conv_lhs => arg 1; rw [hstep, Finset.sum_range_succ']
          simp
        have hsum_split :
            ∑ j ∈ Finset.range (m - 1), Nat.choose (n - c * (j + 1) + (j + 1)) (j + 1) =
            (∑ j ∈ Finset.range (m - 1),
              Nat.choose (n - 1 - c * (j + 1) + (j + 1)) (j + 1)) +
            (∑ j ∈ Finset.range (m - 1), Nat.choose ((n - c) - c * j + j) j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => hpascal j ?_
          have hjlt : j < m - 1 := Finset.mem_range.mp hj
          have : c * (j + 1) + c ≤ c * m := by
            have hle' : j + 2 ≤ m := by omega
            calc c * (j + 1) + c = c * (j + 2) := by ring
              _ ≤ c * m := Nat.mul_le_mul_left c hle'
          omega
        have hrhs1 : ∑ j ∈ Finset.range m, Nat.choose (n - 1 - c * j + j) j =
            (∑ j ∈ Finset.range (m - 1),
              Nat.choose (n - 1 - c * (j + 1) + (j + 1)) (j + 1)) + 1 := by
          conv_lhs => rw [hstep, Finset.sum_range_succ']
          simp
        have hrhs2 : ∑ j ∈ Finset.range m, Nat.choose ((n - c) - c * j + j) j =
            (∑ j ∈ Finset.range (m - 1), Nat.choose ((n - c) - c * j + j) j) + 1 := by
          conv_lhs => rw [hstep, Finset.sum_range_succ]
          have hlast2 : Nat.choose ((n - c) - c * (m - 1) + (m - 1)) (m - 1) = 1 := by
            have : c * (m - 1) + c = c * m := by
              calc c * (m - 1) + c = c * (m - 1 + 1) := by ring
                _ = c * m := by rw [Nat.sub_add_cancel hm_pos]
            have h0 : n - c - c * (m - 1) = 0 := by omega
            rw [h0, Nat.zero_add, Nat.choose_self]
          rw [hlast2]
        rw [hlhs, hsum_split, hrhs1, hrhs2]
        omega
      · have hmod_pos : 0 < n % c := Nat.pos_of_ne_zero fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hmul_lt : c * (n / c) ≤ n - 1 := by
          have := Nat.div_add_mod n c
          omega
        have hn1c : (n - 1) / c = n / c := by
          have hlt2 : n - 1 < (n / c + 1) * c := by
            have h1 := Nat.lt_div_mul_add (a := n) (b := c) (by omega)
            have h2 : (n / c + 1) * c = n / c * c + c := by ring
            omega
          exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hmul_lt) hlt2
        rw [hdiv_sub, hn1c, Nat.sub_add_cancel hdiv_pos]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.choose_zero_right]
        have hsum_split :
            ∑ j ∈ Finset.range (n / c), Nat.choose (n - c * (j + 1) + (j + 1)) (j + 1) =
            (∑ j ∈ Finset.range (n / c),
              Nat.choose (n - 1 - c * (j + 1) + (j + 1)) (j + 1)) +
            (∑ j ∈ Finset.range (n / c), Nat.choose ((n - c) - c * j + j) j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => hpascal j ?_
          have hjlt : j < n / c := Finset.mem_range.mp hj
          have : c * (j + 1) ≤ c * (n / c) := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hjlt)
          omega
        omega

private theorem length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hpx : p x <;> simp [hpx] <;> omega

/-- Number of $(k+1)$-restricted compositions of `n` equals $G_{n - (k+1)}^{k+1}$ for
$n \ge k + 1$. -/
theorem length_compositionsGe_eq_genFib {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, k + 1 ≤ n → (compositionsGe k n).length = genFib (k + 1) (n - (k + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hc : 1 ≤ k + 1 := by omega
    by_cases hsmall : n < 2 * (k + 1)
    · rw [genFib_of_lt hc (by omega)]
      have hset : compositionsGe k n = [[n]] := by
        have hmem : ∀ ts, ts ∈ compositionsGe k n ↔ ts = [n] := by
          intro ts
          rw [mem_compositionsGe]
          constructor
          · rintro ⟨hsum, hpos⟩
            cases ts with
            | nil => simp at hsum; omega
            | cons a rest =>
              cases rest with
              | nil => simp at hsum; simp [hsum]
              | cons b rest' =>
                have ha : k < a := hpos a List.mem_cons_self
                have hb : k < b := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
                simp only [List.sum_cons] at hsum
                omega
          · rintro rfl; simp; omega
        have hnodup := nodup_compositionsGe k n
        have hperm : List.Perm (compositionsGe k n) [[n]] :=
          (List.perm_ext_iff_of_nodup hnodup (List.nodup_singleton _)).mpr fun ts => by
            simp [hmem]
        exact List.Perm.eq_singleton hperm
      rw [hset]; rfl
    · have hbig : 2 * (k + 1) ≤ n := Nat.le_of_not_lt hsmall
      rw [genFib_of_le hc (by omega)]
      have hsub1 : n - (k + 1) - 1 = (n - 1) - (k + 1) := by omega
      have hsub2 : n - (k + 1) - (k + 1) = (n - (k + 1)) - (k + 1) := by omega
      rw [hsub1, hsub2, ← ih (n - 1) (by omega) (by omega),
        ← ih (n - (k + 1)) (by omega) (by omega)]
      let L := compositionsGe k n
      let L₁ := L.filter (fun ts => decide (ts.head? = some (k + 1)))
      let L₂ := L.filter (fun ts => !decide (ts.head? = some (k + 1)))
      have hlen_part : L.length = L₂.length + L₁.length := by
        rw [Nat.add_comm]
        exact (length_filter_add_not (fun ts : List ℕ => decide (ts.head? = some (k + 1))) L).symm
      have hL₁_len : L₁.length = (compositionsGe k (n - (k + 1))).length := by
        have hperm : List.Perm L₁ ((compositionsGe k (n - (k + 1))).map ((k + 1) :: ·)) := by
          refine (List.perm_ext_iff_of_nodup ((nodup_compositionsGe k n).filter _)
            ((nodup_compositionsGe k (n - (k + 1))).map List.cons_injective)).mpr fun ts => ?_
          simp only [List.mem_filter, mem_compositionsGe, decide_eq_true_eq, List.mem_map]
          constructor
          · rintro ⟨⟨hsum, hpos⟩, hhead⟩
            cases ts with
            | nil => simp at hhead
            | cons a rest =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              refine ⟨rest, ⟨?_, fun t ht => hpos t (List.mem_cons_of_mem _ ht)⟩, rfl⟩
              simp only [List.sum_cons] at hsum; omega
          · rintro ⟨rest, ⟨hsum, hpos⟩, rfl⟩
            refine ⟨⟨by simp [hsum]; omega, fun t ht => ?_⟩, rfl⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · omega
            · exact hpos t ht'
        rw [hperm.length_eq, List.length_map]
      have hL₂_len : L₂.length = (compositionsGe k (n - 1)).length := by
        let incHead : List ℕ → List ℕ
          | [] => []
          | a :: rest => (a + 1) :: rest
        have hinc_inj : Function.Injective incHead := by
          intro x y hxy
          cases x with
          | nil => cases y <;> simp [incHead] at hxy ⊢
          | cons a xs =>
            cases y with
            | nil => simp [incHead] at hxy
            | cons b ys =>
              simp only [incHead, List.cons.injEq] at hxy
              exact congrArg₂ List.cons (Nat.succ.inj hxy.1) hxy.2
        have hperm : List.Perm L₂ ((compositionsGe k (n - 1)).map incHead) := by
          refine (List.perm_ext_iff_of_nodup ((nodup_compositionsGe k n).filter _)
            ((nodup_compositionsGe k (n - 1)).map hinc_inj)).mpr fun ts => ?_
          simp only [List.mem_filter, mem_compositionsGe, Bool.not_eq_true',
            decide_eq_false_iff_not, List.mem_map]
          constructor
          · rintro ⟨⟨hsum, hpos⟩, hhead⟩
            cases ts with
            | nil => simp at hsum; omega
            | cons a rest =>
              have ha : k < a := hpos a List.mem_cons_self
              have hne : a ≠ k + 1 := by
                intro heq; exact hhead (by simp [heq])
              refine ⟨(a - 1) :: rest, ⟨?_, fun t ht => ?_⟩, ?_⟩
              · simp only [List.sum_cons] at hsum ⊢; omega
              · rcases List.mem_cons.mp ht with rfl | ht'
                · omega
                · exact hpos t (List.mem_cons_of_mem _ ht')
              · simp [incHead, Nat.sub_add_cancel (by omega : 1 ≤ a)]
          · rintro ⟨ts', ⟨hsum, hpos⟩, rfl⟩
            cases ts' with
            | nil => simp at hsum; omega
            | cons a rest =>
              have ha : k < a := hpos a List.mem_cons_self
              refine ⟨⟨?_, fun t ht => ?_⟩, ?_⟩
              · simp only [incHead, List.sum_cons] at hsum ⊢; omega
              · simp only [incHead] at ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · omega
                · exact hpos t (List.mem_cons_of_mem _ ht')
              · simp only [incHead, List.head?_cons, Option.some.injEq]
                omega
        rw [hperm.length_eq, List.length_map]
      rw [hlen_part, hL₁_len, hL₂_len]

/-- **Proposition 2** (`prop:compositions_cardinal`, `main.tex:284-286`): for $k \ge 1$,
$n \ge k + 1$, and any word $w \in \Sigma^n$, $|\mathcal{D}_k(w)| = G_{n - (k+1)}^{k+1}$. -/
theorem prop_compositions_cardinal {α : Type*} [DecidableEq α] {k n : ℕ}
    (hk : 1 ≤ k) (hn : k + 1 ≤ n) {w : List α} (hw : w.length = n) :
    (kRestrictedDecomps k w).card = genFib (k + 1) (n - (k + 1)) := by
  rw [card_kRestrictedDecomps, hw, length_compositionsGe_eq_genFib hk n hn]

/-- Counterexample illustrating the ordered vs. unordered distinction between `main.tex:218` and
`main.tex:272-286`: for the binary word $w = ababab$ ($n = 6$) and $k = 1$, there are $G_4^2 = 5$
ordered $1$-restricted decompositions, but only $4$ distinct unordered multisets of factors
(since $[ab, abab]$ and $[abab, ab]$ induce the same multiset $\{\!\{ab, abab\}\!\}$). -/
theorem unordered_kRestrictedDecomps_counterexample :
    let w : List Bool := [false, true, false, true, false, true]
    ((kRestrictedDecomps 1 w).image
      (fun W : List (List Bool) => (W : Multiset (List Bool)))).card <
      genFib 2 (w.length - 2) := by
  dsimp only
  set w : List Bool := [false, true, false, true, false, true]
  have h1 : [[false, true], [false, true, false, true]] ∈ kRestrictedDecomps 1 w :=
    mem_kRestrictedDecomps.mpr ⟨rfl, by decide⟩
  have h2 : [[false, true, false, true], [false, true]] ∈ kRestrictedDecomps 1 w :=
    mem_kRestrictedDecomps.mpr ⟨rfl, by decide⟩
  have hne : ([[false, true], [false, true, false, true]] : List (List Bool)) ≠
      [[false, true, false, true], [false, true]] := by decide
  have hsame : (([[false, true], [false, true, false, true]] : List (List Bool)) :
      Multiset (List Bool)) =
      (([[false, true, false, true], [false, true]] : List (List Bool)) :
        Multiset (List Bool)) :=
    Multiset.cons_swap _ _ 0
  have hlt : ((kRestrictedDecomps 1 w).image
      (fun W : List (List Bool) => (W : Multiset (List Bool)))).card <
      (kRestrictedDecomps 1 w).card := by
    let f : List (List Bool) → Multiset (List Bool) := fun W => (W : Multiset (List Bool))
    have heq_img : (kRestrictedDecomps 1 w).image f =
        ((kRestrictedDecomps 1 w).erase [[false, true], [false, true, false, true]]).image f := by
      ext M
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨W, hW, rfl⟩
        by_cases hWeq : W = [[false, true], [false, true, false, true]]
        · subst hWeq
          exact ⟨[[false, true, false, true], [false, true]], ⟨hne.symm, h2⟩, hsame.symm⟩
        · exact ⟨W, ⟨hWeq, hW⟩, rfl⟩
      · rintro ⟨W, ⟨_, hW⟩, rfl⟩
        exact ⟨W, hW, rfl⟩
    calc ((kRestrictedDecomps 1 w).image f).card
        = (((kRestrictedDecomps 1 w).erase
            [[false, true], [false, true, false, true]]).image f).card := by rw [heq_img]
      _ ≤ ((kRestrictedDecomps 1 w).erase [[false, true], [false, true, false, true]]).card :=
          Finset.card_image_le
      _ < (kRestrictedDecomps 1 w).card := Finset.card_erase_lt_of_mem h1
  have hcard : (kRestrictedDecomps 1 w).card = genFib 2 (w.length - 2) :=
    prop_compositions_cardinal le_rfl (by decide) rfl
  omega

/-! ### Characteristic Polynomial, Dominant Root, and Theorem 1 (`main.tex:288-302, 237-239`) -/

/-- The characteristic polynomial $X^c - X^{c-1} - 1 \in \mathbb{C}[X]$ of the recurrence
$G_n^c = G_{n-1}^c + G_{n-c}^c$ (`main.tex:288`). -/
noncomputable def charPolyGenFib (c : ℕ) : Polynomial ℂ :=
  X ^ c - X ^ (c - 1) - 1

theorem charPolyGenFib_eval (c : ℕ) (z : ℂ) :
    (charPolyGenFib c).eval z = z ^ c - z ^ (c - 1) - 1 := by
  simp [charPolyGenFib]

theorem charPolyGenFib_monic {c : ℕ} (hc : 1 ≤ c) : (charPolyGenFib c).Monic := by
  rw [charPolyGenFib, sub_sub]
  refine (monic_X_pow c).sub_of_left ?_
  have hdeg1 : ((X : Polynomial ℂ) ^ (c - 1)).degree < ((X : Polynomial ℂ) ^ c).degree := by
    rw [degree_X_pow, degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  have hdeg2 : (1 : Polynomial ℂ).degree < ((X : Polynomial ℂ) ^ c).degree := by
    rw [degree_one, degree_X_pow]
    change ((0 : ℕ) : WithBot ℕ) < (c : WithBot ℕ)
    exact WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hdeg1 hdeg2)

theorem charPolyGenFib_natDegree {c : ℕ} (hc : 1 ≤ c) : (charPolyGenFib c).natDegree = c := by
  rw [charPolyGenFib, sub_sub]
  have hlt : ((X : Polynomial ℂ) ^ (c - 1) + 1).natDegree < ((X : Polynomial ℂ) ^ c).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [natDegree_X_pow]; omega
    · rw [natDegree_one]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

theorem charPolyGenFib_ne_zero {c : ℕ} (hc : 1 ≤ c) : charPolyGenFib c ≠ 0 :=
  (charPolyGenFib_monic hc).ne_zero

/-- Real version $x \mapsto x^c - x^{c-1} - 1$ has a unique real root in $(1, 2]$. -/
private theorem exists_real_root_gt_one {c : ℕ} (hc : 1 ≤ c) :
    ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧ r ^ c - r ^ (c - 1) - 1 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ c - x ^ (c - 1) - 1
  have hcont : ContinuousOn f (Set.Icc 1 2) :=
    (((continuous_pow c).sub (continuous_pow (c - 1))).sub continuous_const).continuousOn
  have hf1 : f 1 = -1 := by simp [f]
  have hf2 : 0 ≤ f 2 := by
    simp only [f]
    have hpow : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ (c - 1) := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := ⟨by linarith, hf2⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  have hr_gt : 1 < r := by
    rcases eq_or_lt_of_le hr1 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨r, hr_gt, hr2, hfr⟩

/-- The unique real root $r > 1$ of $X^c - X^{c-1} - 1$. -/
noncomputable def dominantRoot (c : ℕ) (hc : 1 ≤ c) : ℝ :=
  (exists_real_root_gt_one hc).choose

theorem one_lt_dominantRoot {c : ℕ} (hc : 1 ≤ c) : 1 < dominantRoot c hc :=
  (exists_real_root_gt_one hc).choose_spec.1

theorem dominantRoot_le_two {c : ℕ} (hc : 1 ≤ c) : dominantRoot c hc ≤ 2 :=
  (exists_real_root_gt_one hc).choose_spec.2.1

theorem dominantRoot_spec {c : ℕ} (hc : 1 ≤ c) :
    (dominantRoot c hc) ^ c - (dominantRoot c hc) ^ (c - 1) - 1 = 0 :=
  (exists_real_root_gt_one hc).choose_spec.2.2

theorem isRoot_dominantRoot {c : ℕ} (hc : 1 ≤ c) :
    (charPolyGenFib c).IsRoot (dominantRoot c hc : ℂ) := by
  rw [IsRoot.def, charPolyGenFib_eval]
  have h := dominantRoot_spec hc
  exact_mod_cast h

/-- **Unnumbered Lemma** (`main.tex:293-295`): for every $c \ge 1$, there exists a complex root $r$
of $X^c - X^{c-1} - 1$ satisfying $|r| > 1$. -/
theorem exists_complex_root_norm_gt_one {c : ℕ} (hc : 1 ≤ c) :
    ∃ r : ℂ, (charPolyGenFib c).IsRoot r ∧ 1 < ‖r‖ := by
  refine ⟨(dominantRoot c hc : ℂ), isRoot_dominantRoot hc, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [one_lt_dominantRoot hc])]
  exact one_lt_dominantRoot hc

/-- Strict dominance: every complex root $z \neq r$ of $X^c - X^{c-1} - 1$ satisfies
$\|z\| < r$. -/
theorem norm_lt_dominantRoot_of_ne {c : ℕ} (hc : 1 ≤ c) {z : ℂ}
    (hz : (charPolyGenFib c).IsRoot z) (hne : z ≠ (dominantRoot c hc : ℂ)) :
    ‖z‖ < dominantRoot c hc := by
  set r := dominantRoot c hc
  have hr1 : 1 < r := one_lt_dominantRoot hc
  have hr_eq : r ^ c = r ^ (c - 1) + 1 := by linarith [dominantRoot_spec hc]
  have hz_eq : z ^ c = z ^ (c - 1) + 1 := by
    rw [IsRoot.def, charPolyGenFib_eval] at hz
    exact sub_eq_zero.mp (by linear_combination hz)
  have hnorm_le : ‖z‖ ^ c ≤ ‖z‖ ^ (c - 1) + 1 := by
    calc ‖z‖ ^ c = ‖z ^ c‖ := (norm_pow z c).symm
      _ = ‖z ^ (c - 1) + 1‖ := by rw [hz_eq]
      _ ≤ ‖z ^ (c - 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ ^ (c - 1) + 1 := by rw [norm_pow, norm_one]
  have hpow_fac : ∀ x : ℝ, x ^ c - x ^ (c - 1) = x ^ (c - 1) * (x - 1) := by
    intro x
    have hx : x ^ c = x ^ (c - 1) * x := by
      have h1 : c = (c - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
    rw [hx]; ring
  have hr_fac : r ^ (c - 1) * (r - 1) = 1 := by rw [← hpow_fac, hr_eq]; ring
  by_contra hge
  push Not at hge
  have hnz_le : ‖z‖ ^ (c - 1) * (‖z‖ - 1) ≤ 1 := by rw [← hpow_fac]; linarith
  have hnorm_eq : ‖z‖ = r := by
    rcases eq_or_lt_of_le hge with h | hgt
    · exact h.symm
    · have hpow_le : r ^ (c - 1) ≤ ‖z‖ ^ (c - 1) :=
        pow_le_pow_left₀ (by linarith) (le_of_lt hgt) (c - 1)
      have hpos : 0 < r ^ (c - 1) := pow_pos (by linarith) (c - 1)
      have hgt1 : 1 < ‖z‖ ^ (c - 1) * (‖z‖ - 1) := by
        calc (1 : ℝ) = r ^ (c - 1) * (r - 1) := hr_fac.symm
          _ < r ^ (c - 1) * (‖z‖ - 1) := mul_lt_mul_of_pos_left (by linarith) hpos
          _ ≤ ‖z‖ ^ (c - 1) * (‖z‖ - 1) := mul_le_mul_of_nonneg_right hpow_le (by linarith)
      linarith
  set w : ℂ := z ^ (c - 1)
  have hw_norm : ‖w‖ = r ^ (c - 1) := by rw [norm_pow, hnorm_eq]
  have hw_add : ‖w + 1‖ = ‖w‖ + 1 := by
    calc ‖w + 1‖ = ‖z ^ c‖ := by rw [hz_eq]
      _ = ‖z‖ ^ c := norm_pow z c
      _ = r ^ c := by rw [hnorm_eq]
      _ = r ^ (c - 1) + 1 := hr_eq
      _ = ‖w‖ + 1 := by rw [hw_norm]
  have hsq : Complex.normSq (w + 1) = (‖w‖ + 1) ^ 2 := by
    rw [← Complex.sq_norm, hw_add]
  have hre : w.re = ‖w‖ := by
    have hns1 : Complex.normSq (w + 1) = Complex.normSq w + 2 * w.re + 1 := by
      simp [Complex.normSq_apply]; ring
    have hns2 : Complex.normSq w = ‖w‖ ^ 2 := (Complex.sq_norm w).symm
    nlinarith
  have him : w.im = 0 := by
    have hns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm]
    rw [hre] at hns
    nlinarith
  have hw_eq : w = ((r ^ (c - 1) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; exact hre.trans hw_norm
    · rw [Complex.ofReal_im]; exact him
  have hzc_eq : z ^ c = ((r ^ c : ℝ) : ℂ) := by
    rw [hz_eq, hw_eq]
    exact_mod_cast hr_eq.symm
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    exact Complex.ofReal_ne_zero.mpr (pow_pos (by linarith) (c - 1)).ne'
  have hz_eq_r : z = (r : ℂ) := by
    have h1 : c = (c - 1) + 1 := by omega
    have hpow_r : ((r ^ c : ℝ) : ℂ) = ((r ^ (c - 1) : ℝ) : ℂ) * (r : ℂ) := by
      have : r ^ c = r ^ (c - 1) * r := by conv_lhs => rw [h1, pow_succ]
      rw [this]; push_cast; rfl
    have hmul : w * z = w * (r : ℂ) := by
      calc w * z = z ^ (c - 1) * z := rfl
        _ = z ^ c := by conv_rhs => rw [h1, pow_succ]
        _ = ((r ^ c : ℝ) : ℂ) := hzc_eq
        _ = ((r ^ (c - 1) : ℝ) : ℂ) * (r : ℂ) := hpow_r
        _ = w * (r : ℂ) := by rw [hw_eq]
    exact mul_left_cancel₀ hw_ne hmul
  exact hne hz_eq_r

private theorem derivative_charPolyGenFib (c : ℕ) :
    (charPolyGenFib c).derivative =
      C (c : ℂ) * X ^ (c - 1) - C ((c - 1 : ℕ) : ℂ) * X ^ (c - 2) := by
  simp only [charPolyGenFib, derivative_sub, derivative_pow, derivative_X, mul_one,
    derivative_one, sub_zero, C_eq_natCast, Nat.sub_sub]

/-- Every root of $X^c - X^{c-1} - 1$ is simple: the derivative never vanishes at a root. -/
theorem derivative_eval_ne_zero_of_isRoot {c : ℕ} (hc : 1 ≤ c) {z : ℂ}
    (hz : (charPolyGenFib c).IsRoot z) : (charPolyGenFib c).derivative.eval z ≠ 0 := by
  have hderiv := derivative_charPolyGenFib c
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp [hderiv]
  · intro hdz
    rw [hderiv, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X] at hdz
    rw [IsRoot.def, charPolyGenFib_eval] at hz
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), zero_pow (by omega)] at hz
      norm_num at hz
    have hfac : z ^ (c - 1) = z ^ (c - 2) * z := by
      have : c - 1 = (c - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hfac] at hdz
    have hlin : (c : ℂ) * z - ((c - 1 : ℕ) : ℂ) = 0 := by
      have hmul : z ^ (c - 2) * ((c : ℂ) * z - ((c - 1 : ℕ) : ℂ)) = 0 := by
        linear_combination hdz
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hz_ne)
    have hz_val : z = (((c - 1 : ℕ) : ℝ) / (c : ℝ) : ℂ) := by
      have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcz : (c : ℂ) * z = ((c - 1 : ℕ) : ℂ) := sub_eq_zero.mp hlin
      push_cast
      rw [eq_div_iff hc0, mul_comm]
      exact hcz
    have hz_real : (((c - 1 : ℕ) : ℝ) / (c : ℝ)) ^ c -
        (((c - 1 : ℕ) : ℝ) / (c : ℝ)) ^ (c - 1) - 1 = 0 := by
      rw [hz_val] at hz
      exact_mod_cast hz
    set x : ℝ := ((c - 1 : ℕ) : ℝ) / (c : ℝ)
    have hx_nonneg : 0 ≤ x := by positivity
    have hx_lt1 : x < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
      exact Nat.cast_lt.mpr (by omega)
    have hpow_le : x ^ c ≤ x ^ (c - 1) := by
      have h1 : c = (c - 1) + 1 := by omega
      have hxc : x ^ c = x ^ (c - 1) * x := by conv_lhs => rw [h1, pow_succ]
      rw [hxc]
      nlinarith [pow_nonneg hx_nonneg (c - 1)]
    linarith

/-- The finite set of complex roots of `charPolyGenFib c` has cardinality `c` and generates
`charPolyGenFib c` as its nodal polynomial. -/
private theorem roots_charPolyGenFib_spec {c : ℕ} (hc : 1 ≤ c) :
    let s := (charPolyGenFib c).roots.toFinset
    (charPolyGenFib c).roots.Nodup ∧ s.card = c ∧
      Lagrange.nodal s id = charPolyGenFib c := by
  have hne : charPolyGenFib c ≠ 0 := charPolyGenFib_ne_zero hc
  have hmonic : (charPolyGenFib c).Monic := charPolyGenFib_monic hc
  have hdeg : (charPolyGenFib c).natDegree = c := charPolyGenFib_natDegree hc
  have hsplits : (charPolyGenFib c).Splits := IsAlgClosed.splits (charPolyGenFib c)
  have hnodup : (charPolyGenFib c).roots.Nodup := by
    refine Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero fun z hz => ?_
    exact derivative_eval_ne_zero_of_isRoot hc ((mem_roots hne).mp hz)
  have hcard_ms : (charPolyGenFib c).roots.card = c := by
    rw [hsplits.natDegree_eq_card_roots.symm, hdeg]
  have hcard : (charPolyGenFib c).roots.toFinset.card = c := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_ms]
  have hnodal : Lagrange.nodal (charPolyGenFib c).roots.toFinset id = charPolyGenFib c := by
    have hval : (charPolyGenFib c).roots.toFinset.val = (charPolyGenFib c).roots :=
      Multiset.dedup_eq_self.mpr hnodup
    calc Lagrange.nodal (charPolyGenFib c).roots.toFinset id
        = ∏ z ∈ (charPolyGenFib c).roots.toFinset, (X - C z) := rfl
      _ = ((charPolyGenFib c).roots.toFinset.val.map fun z => X - C z).prod := rfl
      _ = ((charPolyGenFib c).roots.map fun z => X - C z).prod := by rw [hval]
      _ = charPolyGenFib c := (hsplits.eq_prod_roots_of_monic hmonic).symm
  exact ⟨hnodup, hcard, hnodal⟩

/-- Exact Lagrange-interpolation closed form for $G_n^c$ in terms of the complex roots of
$X^c - X^{c-1} - 1$:
$$(G_n^c : \mathbb{C}) = \sum_{z \in \mathrm{roots}(f_c)} \frac{z^{n + c - 1}}{f_c'(z)}.$$ -/
theorem genFib_eq_sum_roots {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    (genFib c n : ℂ) =
      ∑ z ∈ (charPolyGenFib c).roots.toFinset,
        z ^ (n + c - 1) / (charPolyGenFib c).derivative.eval z := by
  set s := (charPolyGenFib c).roots.toFinset
  obtain ⟨_, hcard, hnodal⟩ := roots_charPolyGenFib_spec hc
  have hlagrange : ∀ m < c,
      (∑ z ∈ s, z ^ m / (charPolyGenFib c).derivative.eval z) =
        if m = c - 1 then 1 else 0 := by
    intro m hm
    let Q : Polynomial ℂ := X ^ m
    have hdegQ : Q.degree < s.card := by
      rw [hcard, degree_X_pow]
      exact Nat.cast_lt.mpr hm
    have hdegInterp : (Lagrange.interpolate s id (fun z => z ^ m)).degree < s.card :=
      Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    have hQ_eq : Q = Lagrange.interpolate s id (fun z => z ^ m) := by
      refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq s hdegQ hdegInterp fun z hz => ?_
      change eval (id z) Q = eval (id z) (Lagrange.interpolate s id (fun z => z ^ m))
      rw [Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hz]
      simp [Q]
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (c - 1)) hQ_eq
    rw [coeff_X_pow] at hcoeff
    rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C, finsetSum_coeff] at hcoeff
    have hterm : ∀ z ∈ s,
        (C (Lagrange.nodalWeight s id z) * (Lagrange.nodal s id / (X - C (id z))) *
          C (z ^ m)).coeff (c - 1) = z ^ m / (charPolyGenFib c).derivative.eval z := by
      intro z hz
      rw [← Lagrange.nodal_erase_eq_nodal_div hz, mul_assoc,
        mul_comm (Lagrange.nodal (s.erase z) id), ← mul_assoc, ← map_mul, coeff_C_mul]
      have hdeg_er : (Lagrange.nodal (s.erase z) id).natDegree = c - 1 := by
        rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hz, hcard]
      have hlc : (Lagrange.nodal (s.erase z) id).coeff (c - 1) = 1 := by
        rw [← hdeg_er]
        exact Lagrange.nodal_monic.leadingCoeff
      rw [hlc, mul_one, Lagrange.nodalWeight_eq_eval_derivative_nodal hz, hnodal, id_eq,
        div_eq_inv_mul]
    rw [Finset.sum_congr rfl hterm] at hcoeff
    simpa [eq_comm] using hcoeff.symm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < c
    · rw [genFib_of_lt hc hlt, Nat.cast_one]
      clear ih
      induction n with
      | zero =>
        simpa using (hlagrange (c - 1) (by omega)).symm
      | succ m ihm =>
        have hstep : ∑ z ∈ s, z ^ (m + 1 + c - 1) / (charPolyGenFib c).derivative.eval z =
            (∑ z ∈ s, z ^ (m + c - 1) / (charPolyGenFib c).derivative.eval z) +
            (∑ z ∈ s, z ^ m / (charPolyGenFib c).derivative.eval z) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzr : (charPolyGenFib c).IsRoot z :=
            (mem_roots (charPolyGenFib_ne_zero hc)).mp (Multiset.mem_toFinset.mp hz)
          rw [IsRoot.def, charPolyGenFib_eval] at hzr
          have hzpow : z ^ (m + 1 + c - 1) = z ^ (m + c - 1) + z ^ m := by
            have h1 : m + 1 + c - 1 = m + c := by omega
            have h2 : m + c - 1 = m + (c - 1) := by omega
            rw [h1, h2, pow_add, pow_add]
            linear_combination z ^ m * hzr
          rw [hzpow, add_div]
        have hne_m : m ≠ c - 1 := by omega
        rw [hstep, ihm (by omega), hlagrange m (by omega)]
        simp [hne_m]
    · have hle : c ≤ n := Nat.le_of_not_lt hlt
      rw [genFib_of_le hc hle, Nat.cast_add, ih (n - 1) (by omega), ih (n - c) (by omega),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzr : (charPolyGenFib c).IsRoot z :=
        (mem_roots (charPolyGenFib_ne_zero hc)).mp (Multiset.mem_toFinset.mp hz)
      rw [IsRoot.def, charPolyGenFib_eval] at hzr
      have hzpow : z ^ (n + c - 1) = z ^ (n - 1 + c - 1) + z ^ (n - c + c - 1) := by
        have h1 : n + c - 1 = (n - 1) + c := by omega
        have h2 : n - 1 + c - 1 = (n - 1) + (c - 1) := by omega
        have h3 : n - c + c - 1 = n - 1 := by omega
        rw [h1, h2, h3, pow_add, pow_add]
        linear_combination z ^ (n - 1) * hzr
      rw [hzpow, add_div]

/-- The positive real coefficient of `(dominantRoot c hc) ^ n` in the root-sum expansion of
$G_n^c$. -/
noncomputable def dominantCoeff (c : ℕ) (hc : 1 ≤ c) : ℝ :=
  (dominantRoot c hc) ^ (c - 1) /
    ((c : ℝ) * (dominantRoot c hc) ^ (c - 1) - ((c - 1 : ℕ) : ℝ) * (dominantRoot c hc) ^ (c - 2))

theorem dominantCoeff_pos {c : ℕ} (hc : 1 ≤ c) : 0 < dominantCoeff c hc := by
  rw [dominantCoeff]
  set r := dominantRoot c hc
  have hr1 : 1 < r := one_lt_dominantRoot hc
  have hnum : 0 < r ^ (c - 1) := pow_pos (by linarith) (c - 1)
  have hden : 0 < (c : ℝ) * r ^ (c - 1) - ((c - 1 : ℕ) : ℝ) * r ^ (c - 2) := by
    rcases eq_or_lt_of_le hc with rfl | hc2
    · simp
    · have hpow : r ^ (c - 1) = r ^ (c - 2) * r := by
        have : c - 1 = (c - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [hpow]
      have hpos : 0 < r ^ (c - 2) := pow_pos (by linarith) (c - 2)
      have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
      have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
      rw [hcast]
      have hfac : (c : ℝ) * (r ^ (c - 2) * r) - ((c : ℝ) - 1) * r ^ (c - 2) =
          r ^ (c - 2) * ((c : ℝ) * (r - 1) + 1) := by ring
      rw [hfac]
      exact mul_pos hpos (by nlinarith)
  exact div_pos hnum hden

private theorem dominantCoeff_eq_complex {c : ℕ} (hc : 1 ≤ c) :
    (dominantCoeff c hc : ℂ) =
      (dominantRoot c hc : ℂ) ^ (c - 1) /
        (charPolyGenFib c).derivative.eval (dominantRoot c hc : ℂ) := by
  rw [dominantCoeff, derivative_charPolyGenFib c]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  rfl

/-- Asymptotic equivalence $G_n^c \sim \alpha_1 r^n$ as $n \to \infty$. -/
theorem genFib_isEquivalent {c : ℕ} (hc : 1 ≤ c) :
    (fun n : ℕ => (genFib c n : ℝ)) ~[atTop]
      (fun n : ℕ => dominantCoeff c hc * (dominantRoot c hc) ^ n) := by
  set r := dominantRoot c hc
  set α₁ := dominantCoeff c hc
  set s := (charPolyGenFib c).roots.toFinset
  have hr1 : 1 < r := one_lt_dominantRoot hc
  have hα_pos : 0 < α₁ := dominantCoeff_pos hc
  have hr_mem : (r : ℂ) ∈ s :=
    Multiset.mem_toFinset.mpr ((mem_roots (charPolyGenFib_ne_zero hc)).mpr (isRoot_dominantRoot hc))
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have htendC : Tendsto (fun n : ℕ => ((genFib c n : ℝ) / (α₁ * r ^ n) : ℂ)) atTop (𝓝 1) := by
      have hrewrite : ∀ n : ℕ, ((genFib c n : ℝ) / (α₁ * r ^ n) : ℂ) =
          1 + ∑ z ∈ s.erase (r : ℂ),
            ((z ^ (c - 1) / (charPolyGenFib c).derivative.eval z) / (α₁ : ℂ)) *
              (z / (r : ℂ)) ^ n := by
        intro n
        have hcast : ((genFib c n : ℝ) / (α₁ * r ^ n) : ℂ) =
            (genFib c n : ℂ) / ((α₁ : ℂ) * (r : ℂ) ^ n) := by push_cast; rfl
        rw [hcast, genFib_eq_sum_roots hc n,
          ← Finset.add_sum_erase s
            (fun z => z ^ (n + c - 1) / (charPolyGenFib c).derivative.eval z) hr_mem,
          add_div]
        have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
        have hα0 : (α₁ : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
        have hpow_split : ∀ z : ℂ, z ^ (n + c - 1) = z ^ (c - 1) * z ^ n := by
          intro z
          have : n + c - 1 = (c - 1) + n := by omega
          rw [this, pow_add]
        have hfirst : ((r : ℂ) ^ (n + c - 1) / (charPolyGenFib c).derivative.eval (r : ℂ)) /
            ((α₁ : ℂ) * (r : ℂ) ^ n) = 1 := by
          rw [hpow_split, mul_div_right_comm, ← dominantCoeff_eq_complex hc, mul_comm (α₁ : ℂ)]
          exact div_self (mul_ne_zero (pow_ne_zero n hr0) hα0)
        rw [hfirst, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hpow_split, div_pow]
        field_simp [hr0, hα0]
      simp_rw [hrewrite]
      have hsum_zero : Tendsto (fun n : ℕ => ∑ z ∈ s.erase (r : ℂ),
          ((z ^ (c - 1) / (charPolyGenFib c).derivative.eval z) / (α₁ : ℂ)) *
            (z / (r : ℂ)) ^ n) atTop (𝓝 0) := by
        have hterm_zero : ∀ z ∈ s.erase (r : ℂ), Tendsto (fun n : ℕ =>
            ((z ^ (c - 1) / (charPolyGenFib c).derivative.eval z) / (α₁ : ℂ)) *
              (z / (r : ℂ)) ^ n) atTop (𝓝 0) := by
          intro z hz
          have hzne : z ≠ (r : ℂ) := (Finset.mem_erase.mp hz).1
          have hzroot : (charPolyGenFib c).IsRoot z :=
            (mem_roots (charPolyGenFib_ne_zero hc)).mp
              (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz))
          have hlt : ‖z / (r : ℂ)‖ < 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              div_lt_one (by linarith)]
            exact norm_lt_dominantRoot_of_ne hc hzroot hzne
          have hpow_zero : Tendsto (fun n : ℕ => (z / (r : ℂ)) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
          simpa using hpow_zero.const_mul
            ((z ^ (c - 1) / (charPolyGenFib c).derivative.eval z) / (α₁ : ℂ))
        have hfin : ∀ t : Finset ℂ,
            (∀ z ∈ t, Tendsto (fun n : ℕ =>
              ((z ^ (c - 1) / (charPolyGenFib c).derivative.eval z) / (α₁ : ℂ)) *
                (z / (r : ℂ)) ^ n) atTop (𝓝 0)) →
            Tendsto (fun n : ℕ => ∑ z ∈ t,
              ((z ^ (c - 1) / (charPolyGenFib c).derivative.eval z) / (α₁ : ℂ)) *
                (z / (r : ℂ)) ^ n) atTop (𝓝 0) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | insert a u ha ih =>
            intro hmem
            have h1 := hmem a (Finset.mem_insert_self a u)
            have h2 := ih (fun z hz => hmem z (Finset.mem_insert_of_mem hz))
            simpa [Finset.sum_insert ha] using h1.add h2
        exact hfin _ hterm_zero
      simpa using tendsto_const_nhds.add hsum_zero
    have hre : Tendsto (fun n : ℕ => Complex.re ((genFib c n : ℝ) / (α₁ * r ^ n) : ℂ))
        atTop (𝓝 (Complex.re 1)) :=
      (Complex.continuous_re.tendsto 1).comp htendC
    rw [Complex.one_re] at hre
    refine hre.congr fun n => ?_
    change (((genFib c n : ℝ) : ℂ) / ((α₁ : ℂ) * (r : ℂ) ^ n)).re =
      (genFib c n : ℝ) / (α₁ * r ^ n)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  · filter_upwards with n
    exact (mul_pos hα_pos (pow_pos (by linarith) n)).ne'

/-- **Theorem 1** (`thm:cardinal`, `main.tex:237-239`): for any $k \ge 1$, there exist a constant
$r > 1$ and a (nonzero) complex polynomial $P \in \mathbb{C}[X]$ such that
$|\mathcal{D}_k(w)| \sim |P(n)| \cdot r^n$ as $n \to \infty$ for any family of words
$w_n \in \Sigma^n$. -/
theorem thm_cardinal {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (r : ℝ) (P : Polynomial ℂ), 1 < r ∧ P ≠ 0 ∧
      ∀ (w : ℕ → List α), (∀ n, (w n).length = n) →
        (fun n : ℕ => ((kRestrictedDecomps k (w n)).card : ℝ)) ~[atTop]
          (fun n : ℕ => ‖P.eval (n : ℂ)‖ * r ^ n) := by
  have hc : 1 ≤ k + 1 := by omega
  let r := dominantRoot (k + 1) hc
  let coeff : ℝ := dominantCoeff (k + 1) hc / r ^ (k + 1)
  have hr1 : 1 < r := one_lt_dominantRoot hc
  have hcoeff_pos : 0 < coeff := div_pos (dominantCoeff_pos hc) (pow_pos (by linarith) (k + 1))
  let P : Polynomial ℂ := C (coeff : ℂ)
  refine ⟨r, P, hr1, ?_, fun w hw => ?_⟩
  · exact C_ne_zero.mpr (by exact_mod_cast hcoeff_pos.ne')
  · have hev : (fun n : ℕ => ((kRestrictedDecomps k (w n)).card : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (genFib (k + 1) (n - (k + 1)) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      exact_mod_cast prop_compositions_cardinal hk hn (hw n)
    have hshift :
        (fun n : ℕ => (genFib (k + 1) (n - (k + 1)) : ℝ)) ~[atTop]
          (fun n : ℕ => dominantCoeff (k + 1) hc * r ^ (n - (k + 1))) :=
      (genFib_isEquivalent hc).comp_tendsto (tendsto_sub_atTop_nat (k + 1))
    have hev_rhs : (fun n : ℕ => dominantCoeff (k + 1) hc * r ^ (n - (k + 1))) =ᶠ[atTop]
        (fun n : ℕ => ‖P.eval (n : ℂ)‖ * r ^ n) := by
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      simp only [P, eval_C, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le, coeff]
      have hpow : r ^ n = r ^ (n - (k + 1)) * r ^ (k + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      have hrpow0 : r ^ (k + 1) ≠ 0 := (pow_pos (by linarith) (k + 1)).ne'
      rw [hpow]
      field_simp [hrpow0]
    exact (hev.isEquivalent.trans hshift).trans hev_rhs.isEquivalent

end Papers.arxiv_2506_04926
