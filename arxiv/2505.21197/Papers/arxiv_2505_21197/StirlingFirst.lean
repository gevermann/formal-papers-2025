module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Frixione, "Some identities which
   involve Stirling numbers", arXiv:2505.21197 (v1), https://arxiv.org/abs/2505.21197v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21197.Notation
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Section 2: Stirling Numbers of the First Kind

This file formalizes Section 2 of Stefano Frixione,
*Some identities which involve Stirling numbers* (`arXiv:2505.21197v1`).

## Main declarations

- Ordered-partition identity `(\ref{S1id1})` (`strid.tex:433`--`strid.tex:442`):
  `compPrefixProd`, `compPrefixProd_def`, `compPrefixProd_eq_prod_sum`,
  `stirlingFirst_succ_eq_sum_choose_mul_factorial`, `stirlingFirst_add_eq_sum_composition`,
  and `stirlingFirst_add_eq_sum_composition_gamma`.
- Multiplicity-representation identity `(\ref{WKs1})` (`strid.tex:448`--`strid.tex:453`):
  `signedStirlingFirst_sub_eq_sum_multiplicitySet`.
- Comparison identities and numerical `(7, 3)` decompositions (`strid.tex:462`--`strid.tex:482`):
  `signedStirlingFirst_eq_double_sum`, `stirlingFirst_eq_esymm`,
  `stirlingFirst_eq_sum_powersetCard`, `stirlingFirst_seven_three_eq`,
  `stirlingFirst_seven_three_s1id1_terms`, `stirlingFirst_seven_three_wks1_terms`,
  `stirlingFirst_seven_three_double_sum_terms`, and `stirlingFirst_seven_three_vieta_terms`.

## Source correspondence

- `strid.tex:433`--`strid.tex:442`: `compPrefixProd`,
  `compPrefixProd_eq_prod_sum`, `stirlingFirst_add_eq_sum_composition`,
  `stirlingFirst_add_eq_sum_composition_gamma`.
- `strid.tex:448`--`strid.tex:453`:
  `signedStirlingFirst_sub_eq_sum_multiplicitySet`.
- `strid.tex:462`--`strid.tex:482`: `stirlingFirst_seven_three_eq`,
  `stirlingFirst_seven_three_s1id1_terms`, `stirlingFirst_seven_three_wks1_terms`,
  `signedStirlingFirst_eq_double_sum`, `stirlingFirst_seven_three_double_sum_terms`,
  `stirlingFirst_eq_esymm`, `stirlingFirst_seven_three_vieta_terms`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21197

open Finset
open scoped PowerSeries

/-! ### Ordered-partition identity for unsigned Stirling numbers (`\ref{S1id1}`) -/

section S1id1

/-- Prefix-sum product
$\prod_{m=1}^{m_a} \left(\sum_{k=1}^m (l_k + 1)\right) =
  \prod_{m=0}^{c.\mathrm{length}-1} (m + 1 + c.\mathrm{sizeUpTo}(m + 1))$
for an ordered integer partition `c : Composition p`. -/
@[expose] def compPrefixProd {p : ℕ} (c : Composition p) : ℕ :=
  ∏ m : Fin c.length, (m.1 + 1 + c.sizeUpTo (m.1 + 1))

/-- Definitional unfolding of `compPrefixProd`. -/
theorem compPrefixProd_def {p : ℕ} (c : Composition p) :
    compPrefixProd c = ∏ m : Fin c.length, (m.1 + 1 + c.sizeUpTo (m.1 + 1)) :=
  rfl

/-- Positivity of `compPrefixProd`. -/
@[simp]
theorem compPrefixProd_pos {p : ℕ} (c : Composition p) : 0 < compPrefixProd c := by
  rw [compPrefixProd_def]
  exact Finset.prod_pos fun m _ ↦ by omega

/-- Nonvanishing of `compPrefixProd`. -/
@[simp]
theorem compPrefixProd_ne_zero {p : ℕ} (c : Composition p) : compPrefixProd c ≠ 0 :=
  (compPrefixProd_pos c).ne'

private lemma sizeUpTo_eq_sum_blocksFun {p : ℕ} (c : Composition p) {i : ℕ} (hi : i ≤ c.length) :
    c.sizeUpTo i = ∑ k : Fin i, c.blocksFun ⟨k.1, lt_of_lt_of_le k.2 hi⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [c.sizeUpTo_succ (Nat.lt_of_succ_le hi), Fin.sum_univ_castSucc, ih (Nat.le_of_succ_le hi)]
    rfl

/-- Rewrites `compPrefixProd c` in the explicit double product-sum form
$\prod_{m=0}^{c.\mathrm{length}-1} \sum_{k=0}^m (c.\mathrm{blocksFun}(k) + 1)$. -/
theorem compPrefixProd_eq_prod_sum {p : ℕ} (c : Composition p) :
    compPrefixProd c =
      ∏ m : Fin c.length,
        ∑ k : Fin (m.1 + 1), (c.blocksFun ⟨k.1, lt_of_lt_of_le k.2 m.2⟩ + 1) := by
  rw [compPrefixProd_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, ← sizeUpTo_eq_sum_blocksFun c m.2, add_comm]

private def listPrefixProd (L : List ℕ) : ℕ :=
  ∏ m : Fin L.length, (m.1 + 1 + (L.take (m.1 + 1)).sum)

private lemma listPrefixProd_pos (L : List ℕ) : 0 < listPrefixProd L := by
  rw [listPrefixProd]
  exact Finset.prod_pos fun m _ ↦ by omega

private lemma compPrefixProd_eq_listPrefixProd {p : ℕ} (c : Composition p) :
    compPrefixProd c = listPrefixProd c.blocks :=
  rfl

private lemma listPrefixProd_concat (L : List ℕ) (b : ℕ) :
    listPrefixProd (L.concat b) = listPrefixProd L * (L.length + 1 + L.sum + b) := by
  rw [listPrefixProd, listPrefixProd]
  let e : Fin (L.length + 1) ≃ Fin (L.concat b).length :=
    (Fin.castOrderIso List.length_concat.symm).toEquiv
  rw [← Fintype.prod_equiv e
    (fun m : Fin (L.length + 1) ↦ m.1 + 1 + ((L.concat b).take (m.1 + 1)).sum)
    (fun m : Fin (L.concat b).length ↦ m.1 + 1 + ((L.concat b).take (m.1 + 1)).sum)
    (fun _ ↦ rfl)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Fin.val_castSucc, List.concat_eq_append, List.take_append_of_le_length m.2]
  · simp [List.concat_eq_append, add_assoc]

private def compWeightSum (p m : ℕ) : ℚ :=
  ∑ c : Composition p with c.length = m, ((p + m).factorial : ℚ) / (compPrefixProd c : ℚ)

private lemma compWeightSum_eq_sum_posCompositionsOfLength (p m : ℕ) :
    compWeightSum p m =
      ∑ L ∈ Combinatorics.posCompositionsOfLength m p,
        ((p + m).factorial : ℚ) / (listPrefixProd L : ℚ) := by
  rw [compWeightSum]
  refine Finset.sum_bij (fun c _ ↦ c.blocks) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact Combinatorics.mem_posCompositionsOfLength_iff.mpr
      ⟨hc, fun _ hk ↦ c.one_le_blocks hk, c.blocks_sum⟩
  · intro c₁ _ c₂ _ h
    exact Composition.ext h
  · intro L hL
    rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hL with ⟨hlen, hpos, hsum⟩
    exact ⟨⟨L, fun hk ↦ hpos _ hk, hsum⟩, by simp [hlen], rfl⟩
  · intro c _
    rw [compPrefixProd_eq_listPrefixProd]

private lemma posCompositionsOfLength_succ_eq_biUnion_concat {p m : ℕ} (hp : 1 ≤ p) :
    Combinatorics.posCompositionsOfLength (m + 1) p =
      (Finset.Icc 1 p).biUnion fun s ↦
        (Combinatorics.posCompositionsOfLength m (p - s)).image fun L ↦ L.concat s := by
  ext K
  simp only [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image]
  constructor
  · rintro ⟨hlen, hpos, hsum⟩
    have hmem : K ∈ Combinatorics.posCompositions p :=
      Combinatorics.mem_posCompositions_iff.mpr ⟨hpos, hsum⟩
    rw [Combinatorics.posCompositions_eq_biUnion_concat hp] at hmem
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hmem
    rcases hmem with ⟨s, hs, L, hL, rfl⟩
    rcases Combinatorics.mem_posCompositions_iff.mp hL with ⟨hLpos, hLsum⟩
    simp only [List.length_concat, Nat.succ.injEq] at hlen
    exact ⟨s, hs, L, ⟨hlen, hLpos, hLsum⟩, rfl⟩
  · rintro ⟨s, hs, L, ⟨hlen, hLpos, hLsum⟩, rfl⟩
    refine ⟨by simp [hlen], fun k hk ↦ ?_, by simp [List.concat_eq_append, hLsum]; omega⟩
    simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hk
    exact hk.elim (hLpos k) (fun h ↦ h ▸ hs.1)

private lemma compWeightSum_succ (p m : ℕ) :
    compWeightSum p (m + 1) =
      ∑ s ∈ Finset.Icc 1 p,
        (((p + m).factorial : ℚ) / (((p - s + m).factorial : ℚ))) * compWeightSum (p - s) m := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [compWeightSum_eq_sum_posCompositionsOfLength,
      Combinatorics.posCompositionsOfLength_zero_right]
  · rw [compWeightSum_eq_sum_posCompositionsOfLength,
      posCompositionsOfLength_succ_eq_biUnion_concat hp, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by
        simp only [List.concat_eq_append] at h
        exact (List.append_cancel_right_eq _ _ _).mp h)]
      rw [compWeightSum_eq_sum_posCompositionsOfLength, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hL with ⟨hlen, _, hsum⟩
      rw [listPrefixProd_concat, hlen, hsum, show m + 1 + (p - s) + s = p + m + 1 by omega]
      have hne1 : (p + m + 1 : ℚ) ≠ 0 := by positivity
      have hne2 : (listPrefixProd L : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (listPrefixProd_pos L).ne'
      have hne3 : ((p - s + m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show p + (m + 1) = p + m + 1 by omega, Nat.factorial_succ (p + m)]
      push_cast
      field_simp [hne1, hne2, hne3]
    · intro s₁ _ s₂ _ hne
      refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
      simp only [List.concat_eq_append] at h
      have hlast := congrArg List.getLast? h
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        Option.some.injEq] at hlast
      exact hne hlast.symm

private lemma compWeightSum_add_succ (p m : ℕ) :
    compWeightSum p m + compWeightSum p (m + 1) =
      ∑ s ∈ Finset.range (p + 1),
        (((p + m).factorial : ℚ) / (((p - s + m).factorial : ℚ))) *
          compWeightSum (p - s) m := by
  rw [compWeightSum_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have hne : ((p + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_self hne, one_mul, add_comm (compWeightSum p m), add_left_inj]
  symm
  rw [Finset.range_eq_Ico]
  refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_Ico] at hs
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    exact ⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s _
    rfl

private lemma compWeightSum_zero_right (p : ℕ) :
    compWeightSum p 0 = if p = 0 then 1 else 0 := by
  rw [compWeightSum_eq_sum_posCompositionsOfLength,
    Combinatorics.posCompositionsOfLength_zero_left]
  split_ifs with hp
  · subst hp
    simp [listPrefixProd]
  · simp

/-- Cycle-length recurrence for unsigned Stirling numbers of the first kind:
$\genfrac{[}{]}{0pt}{}{n + 1}{k + 1} =
  \sum_{s=0}^{n - k} \binom{n}{s} s!\, \genfrac{[}{]}{0pt}{}{n - s}{k}$. -/
theorem stirlingFirst_succ_eq_sum_choose_mul_factorial (n k : ℕ) :
    Nat.stirlingFirst (n + 1) (k + 1) =
      ∑ s ∈ Finset.range (n - k + 1),
        n.choose s * s.factorial * Nat.stirlingFirst (n - s) k := by
  induction n with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    rcases lt_or_ge (n + 1) k with hlt | hle
    · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : n + 2 < k + 1),
        show n + 1 - k = 0 by omega, Finset.sum_range_one, Nat.choose_zero_right,
        Nat.factorial_zero, one_mul, one_mul, Nat.sub_zero,
        Nat.stirlingFirst_eq_zero_of_lt hlt]
    · rcases eq_or_lt_of_le hle with rfl | hkn
      · rw [Nat.stirlingFirst_succ_succ,
          Nat.stirlingFirst_eq_zero_of_lt (by omega : n + 1 < n + 2), mul_zero, zero_add,
          Nat.sub_self, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
          Nat.factorial_zero, one_mul, one_mul, Nat.sub_zero]
      · have hlen : n + 1 - k + 1 = (n - k + 1) + 1 := by omega
        rw [Nat.stirlingFirst_succ_succ, ih]
        conv_rhs => rw [hlen, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.factorial_zero, one_mul, Nat.sub_zero]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [show n + 1 - (s + 1) = n - s by omega]
        have hch : (n + 1) * n.choose s = (s + 1) * (n + 1).choose (s + 1) := by
          rw [Nat.add_one_mul_choose_eq n s, mul_comm]
        calc
          (n + 1) * (n.choose s * s.factorial * Nat.stirlingFirst (n - s) k)
              = ((n + 1) * n.choose s) * s.factorial * Nat.stirlingFirst (n - s) k := by ring
          _ = ((s + 1) * (n + 1).choose (s + 1)) * s.factorial *
                Nat.stirlingFirst (n - s) k := by rw [hch]
          _ = (n + 1).choose (s + 1) * (s + 1).factorial * Nat.stirlingFirst (n - s) k := by
                rw [Nat.factorial_succ s]; ring

private lemma stirlingFirst_add_eq_sum_compWeightSum (p q : ℕ) :
    (Nat.stirlingFirst (q + p) q : ℚ) =
      ∑ m ∈ Finset.range (q + 1), ((q + p).choose (p + m) : ℚ) * compWeightSum p m := by
  induction q generalizing p with
  | zero =>
    rw [Finset.sum_range_one, zero_add, add_zero, Nat.choose_self, Nat.cast_one, one_mul,
      compWeightSum_zero_right]
    cases p <;> simp
  | succ q ih =>
    have hrec := congrArg (Nat.cast (R := ℚ))
      (stirlingFirst_succ_eq_sum_choose_mul_factorial (q + p) q)
    rw [show q + p + 1 = q + 1 + p by omega, show q + p - q = p by omega] at hrec
    rw [hrec]
    push_cast
    have hsub : ∑ s ∈ Finset.range (p + 1),
        ((q + p).choose s : ℚ) * (s.factorial : ℚ) * (Nat.stirlingFirst (q + p - s) q : ℚ) =
        ∑ s ∈ Finset.range (p + 1),
          ((q + p).choose s : ℚ) * (s.factorial : ℚ) *
            ∑ m ∈ Finset.range (q + 1),
              ((q + (p - s)).choose (p - s + m) : ℚ) * compWeightSum (p - s) m := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [show q + p - s = q + (p - s) by omega, ih (p - s)]
    rw [hsub]
    have hcoeff : ∀ s ∈ Finset.range (p + 1), ∀ m ∈ Finset.range (q + 1),
        ((q + p).choose s : ℚ) * (s.factorial : ℚ) * ((q + (p - s)).choose (p - s + m) : ℚ) =
          ((q + p).choose (p + m) : ℚ) *
            (((p + m).factorial : ℚ) / ((p - s + m).factorial : ℚ)) := by
      intro s hs m hm
      rw [Finset.mem_range] at hs hm
      have h1 : ((q + p).choose s : ℚ) * (s.factorial : ℚ) * ((q + p - s).factorial : ℚ) =
          ((q + p).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ q + p)
      have h2 : ((q + (p - s)).choose (p - s + m) : ℚ) * ((p - s + m).factorial : ℚ) *
          ((q - m).factorial : ℚ) = ((q + (p - s)).factorial : ℚ) := by
        have h' := Nat.choose_mul_factorial_mul_factorial (by omega : p - s + m ≤ q + (p - s))
        rw [show q + (p - s) - (p - s + m) = q - m by omega] at h'
        exact_mod_cast h'
      have h3 : ((q + p).choose (p + m) : ℚ) * ((p + m).factorial : ℚ) * ((q - m).factorial : ℚ) =
          ((q + p).factorial : ℚ) := by
        have h' := Nat.choose_mul_factorial_mul_factorial (by omega : p + m ≤ q + p)
        rw [show q + p - (p + m) = q - m by omega] at h'
        exact_mod_cast h'
      have hne2 : ((q - m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((p - s + m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show q + (p - s) = q + p - s by omega] at h2 ⊢
      have hmul_eq : ((q + p).choose s : ℚ) * (s.factorial : ℚ) *
          ((q + p - s).choose (p - s + m) : ℚ) * ((p - s + m).factorial : ℚ) *
          ((q - m).factorial : ℚ) =
          ((q + p).choose (p + m) : ℚ) * ((p + m).factorial : ℚ) *
            ((q - m).factorial : ℚ) := by
        calc
          _ = ((q + p).choose s : ℚ) * (s.factorial : ℚ) *
                (((q + p - s).choose (p - s + m) : ℚ) * ((p - s + m).factorial : ℚ) *
                  ((q - m).factorial : ℚ)) := by ring
          _ = ((q + p).choose s : ℚ) * (s.factorial : ℚ) * ((q + p - s).factorial : ℚ) := by
                rw [h2]
          _ = ((q + p).factorial : ℚ) := h1
          _ = _ := h3.symm
      field_simp [hne3]
      exact mul_right_cancel₀ hne2 (by linear_combination hmul_eq)
    calc
      ∑ s ∈ Finset.range (p + 1),
          ((q + p).choose s : ℚ) * (s.factorial : ℚ) *
            ∑ m ∈ Finset.range (q + 1),
              ((q + (p - s)).choose (p - s + m) : ℚ) * compWeightSum (p - s) m
          = ∑ s ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (q + 1),
              ((q + p).choose (p + m) : ℚ) *
                (((p + m).factorial : ℚ) / ((p - s + m).factorial : ℚ)) *
                  compWeightSum (p - s) m := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m hm ↦ by rw [← mul_assoc, hcoeff s hs m hm]
      _ = ∑ m ∈ Finset.range (q + 1), ((q + p).choose (p + m) : ℚ) *
            ∑ s ∈ Finset.range (p + 1),
              (((p + m).factorial : ℚ) / ((p - s + m).factorial : ℚ)) *
                compWeightSum (p - s) m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = (∑ m ∈ Finset.range (q + 1), ((q + p).choose (p + m) : ℚ) * compWeightSum p m) +
            ∑ m ∈ Finset.range (q + 1),
              ((q + p).choose (p + m) : ℚ) * compWeightSum p (m + 1) := by
            simp_rw [← compWeightSum_add_succ, mul_add, Finset.sum_add_distrib]
      _ = ∑ m ∈ Finset.range (q + 1 + 1),
            ((q + 1 + p).choose (p + m) : ℚ) * compWeightSum p m := by
            rw [Finset.sum_range_succ'
              (fun m ↦ ((q + p).choose (p + m) : ℚ) * compWeightSum p m) q,
              Finset.sum_range_succ'
                (fun m ↦ ((q + 1 + p).choose (p + m) : ℚ) * compWeightSum p m) (q + 1)]
            have h0 : ((q + 1 + p).choose (p + 0) : ℚ) * compWeightSum p 0 =
                ((q + p).choose (p + 0) : ℚ) * compWeightSum p 0 := by
              rw [compWeightSum_zero_right]
              split_ifs with hp
              · subst hp; simp
              · simp
            have htail :
                ∑ m ∈ Finset.range q,
                    ((q + p).choose (p + (m + 1)) : ℚ) * compWeightSum p (m + 1) =
                  ∑ m ∈ Finset.range (q + 1),
                    ((q + p).choose (p + (m + 1)) : ℚ) * compWeightSum p (m + 1) := by
              rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
              simp
            rw [h0, htail, add_assoc,
              add_comm (((q + p).choose (p + 0) : ℚ) * compWeightSum p 0), ← add_assoc,
              ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show q + 1 + p = (q + p) + 1 by omega, show p + (m + 1) = (p + m) + 1 by omega,
              Nat.choose_succ_succ (q + p) (p + m)]
            push_cast
            ring

/-- Ordered-partition identity for unsigned Stirling numbers of the first kind in `ℚ`:
$\genfrac{[}{]}{0pt}{}{q + p}{q} = \sum_{c \in \overline{\Pi}^{(p)}, |c| \le q}
\frac{(q + p)!}{(q - |c|)!\, \mathrm{compPrefixProd}(c)}$. -/
theorem stirlingFirst_add_eq_sum_composition (p q : ℕ) :
    (Nat.stirlingFirst (q + p) q : ℚ) =
      ∑ c : Composition p,
        if c.length ≤ q then
          ((q + p).factorial : ℚ) /
            (((q - c.length).factorial : ℚ) * (compPrefixProd c : ℚ))
        else 0 := by
  rw [stirlingFirst_add_eq_sum_compWeightSum]
  have hmaps : ∀ c ∈ (Finset.univ.filter fun c : Composition p ↦ c.length ≤ q),
      c.length ∈ Finset.range (q + 1) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc.2)
  have hfilter :
      (∑ c : Composition p,
        if c.length ≤ q then
          ((q + p).factorial : ℚ) / (((q - c.length).factorial : ℚ) * (compPrefixProd c : ℚ))
        else 0) =
        ∑ c ∈ Finset.univ.filter (fun c : Composition p ↦ c.length ≤ q),
          ((q + p).factorial : ℚ) /
            (((q - c.length).factorial : ℚ) * (compPrefixProd c : ℚ)) := by
    rw [Finset.sum_filter]
  rw [hfilter, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hm
  have hsub : (Finset.univ.filter fun c : Composition p ↦ c.length ≤ q).filter
      (fun c ↦ c.length = m) = Finset.univ.filter (fun c : Composition p ↦ c.length = m) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hm, h⟩⟩
  rw [hsub, compWeightSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcm : c.length = m := (Finset.mem_filter.mp hc).2
  rw [hcm]
  by_cases hmp : m ≤ p
  · have hchoose : ((q + p).choose (p + m) : ℚ) * ((p + m).factorial : ℚ) *
        ((q - m).factorial : ℚ) = ((q + p).factorial : ℚ) := by
      have h' := Nat.choose_mul_factorial_mul_factorial (by omega : p + m ≤ q + p)
      rw [show q + p - (p + m) = q - m by omega] at h'
      exact_mod_cast h'
    have hne1 : ((q - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (compPrefixProd c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (compPrefixProd_ne_zero c)
    field_simp [hne1, hne2]
    linarith
  · exfalso
    exact hmp (hcm ▸ c.length_le)

/-- Gamma-function form of `stirlingFirst_add_eq_sum_composition` in `ℝ`:
$\genfrac{[}{]}{0pt}{}{q + p}{q} = \sum_{c \in \overline{\Pi}^{(p)}}
\frac{\Gamma(1 + q + p)}{\Gamma(q - |c| + 1)\, \mathrm{compPrefixProd}(c)}$,
with `q < c.length` terms vanishing via `Real.Gamma_neg_nat_eq_zero`. -/
theorem stirlingFirst_add_eq_sum_composition_gamma (p q : ℕ) :
    (Nat.stirlingFirst (q + p) q : ℝ) =
      ∑ c : Composition p,
        Real.Gamma (1 + (q : ℝ) + (p : ℝ)) /
          (Real.Gamma ((q : ℝ) - (c.length : ℝ) + 1) * (compPrefixProd c : ℝ)) := by
  have hq := congrArg (Rat.cast (K := ℝ)) (stirlingFirst_add_eq_sum_composition p q)
  simp only [Rat.cast_natCast, Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)), Rat.cast_div,
    Rat.cast_mul, Rat.cast_zero] at hq
  rw [hq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with h
  · have hnum : Real.Gamma (1 + (q : ℝ) + (p : ℝ)) = ((q + p).factorial : ℝ) := by
      rw [show 1 + (q : ℝ) + (p : ℝ) = ((q + p : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have hden : Real.Gamma ((q : ℝ) - (c.length : ℝ) + 1) = ((q - c.length).factorial : ℝ) := by
      rw [← Nat.cast_sub h, Real.Gamma_nat_eq_factorial]
    rw [hnum, hden]
  · have hlt : q < c.length := Nat.lt_of_not_ge h
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
    have hneg : (q : ℝ) - (c.length : ℝ) + 1 = -(r : ℝ) := by
      rw [hr]
      push_cast
      ring
    rw [hneg, Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]

end S1id1

/-! ### Multiplicity-vector identity for signed Stirling numbers (`\ref{WKs1}`) -/

section WKs1

private noncomputable def expShiftSeries : PowerSeries ℚ :=
  PowerSeries.mk fun j ↦ 1 / ((j + 1).factorial : ℚ)

private lemma coeff_expShiftSeries (j : ℕ) :
    PowerSeries.coeff j expShiftSeries = 1 / ((j + 1).factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_expShiftSeries :
    PowerSeries.constantCoeff expShiftSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expShiftSeries]
  simp

private lemma X_mul_expShiftSeries :
    (PowerSeries.X : PowerSeries ℚ) * expShiftSeries = PowerSeries.exp ℚ - 1 := by
  ext j
  cases j with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one, sub_self]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_expShiftSeries, map_sub, PowerSeries.coeff_exp,
      PowerSeries.coeff_one]
    simp

private lemma exp_eq_expShiftSeries_add_X_mul_derivative :
    PowerSeries.exp ℚ = expShiftSeries + PowerSeries.X * d⁄dX expShiftSeries := by
  have hd := congrArg (PowerSeries.derivative (R := ℚ)) X_mul_expShiftSeries
  rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
    map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero, add_comm] at hd
  exact hd.symm

private lemma coeff_X_mul_derivative_sub_smul (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * d⁄dX f - (k : ℚ) • f) = 0 := by
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_smul, smul_eq_mul]
    push_cast
    ring

private lemma coeff_lagrange_expShiftSeries {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    PowerSeries.coeff (n - 1)
        ((PowerSeries.exp ℚ - 1) ^ (m - 1) * PowerSeries.exp ℚ * expShiftSeries⁻¹ ^ n) =
      if m = n then 1 else 0 := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← X_mul_expShiftSeries, mul_pow]
  have hinv : expShiftSeries * expShiftSeries⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel expShiftSeries (by simp [constantCoeff_expShiftSeries])
  rcases lt_trichotomy m₀ n₀ with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    set d := k + 1 with hd_def
    have hterm :
        (expShiftSeries + PowerSeries.X * d⁄dX expShiftSeries) * expShiftSeries⁻¹ ^ (d + 1) =
          expShiftSeries⁻¹ ^ d + PowerSeries.X * (expShiftSeries⁻¹ ^ (d + 1) *
            d⁄dX expShiftSeries) := by
      rw [add_mul]
      congr 1
      · rw [pow_succ', ← mul_assoc, hinv, one_mul]
      · ring
    have hexp :
        (PowerSeries.X : ℚ⟦X⟧) ^ m₀ * expShiftSeries ^ m₀ * PowerSeries.exp ℚ *
            expShiftSeries⁻¹ ^ (m₀ + k + 1 + 1) =
          PowerSeries.X ^ m₀ *
            (expShiftSeries⁻¹ ^ d + PowerSeries.X * (expShiftSeries⁻¹ ^ (d + 1) *
              d⁄dX expShiftSeries)) := by
      rw [exp_eq_expShiftSeries_add_X_mul_derivative,
        show expShiftSeries⁻¹ ^ (m₀ + k + 1 + 1) = expShiftSeries⁻¹ ^ m₀ *
          expShiftSeries⁻¹ ^ (d + 1) by rw [← pow_add, hd_def]; congr 1]
      calc
        PowerSeries.X ^ m₀ * expShiftSeries ^ m₀ *
            (expShiftSeries + PowerSeries.X * d⁄dX expShiftSeries) *
            (expShiftSeries⁻¹ ^ m₀ * expShiftSeries⁻¹ ^ (d + 1))
            = PowerSeries.X ^ m₀ * ((expShiftSeries * expShiftSeries⁻¹) ^ m₀ *
                ((expShiftSeries + PowerSeries.X * d⁄dX expShiftSeries) *
                  expShiftSeries⁻¹ ^ (d + 1))) := by
              rw [mul_pow]; ring
        _ = _ := by rw [hinv, one_pow, one_mul, hterm]
    rw [hexp, show m₀ + k + 1 = m₀ + d by omega, add_comm m₀ d, PowerSeries.coeff_X_pow_mul]
    have hderiv :
        d⁄dX (expShiftSeries⁻¹ ^ d) =
          -((d : ℚ) • (expShiftSeries⁻¹ ^ (d + 1) * d⁄dX expShiftSeries)) := by
      rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv', PowerSeries.smul_eq_C_mul]
      have hp :
          expShiftSeries⁻¹ ^ (d - 1) * expShiftSeries⁻¹ ^ 2 = expShiftSeries⁻¹ ^ (d + 1) := by
        rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
      calc
        (d : ℚ⟦X⟧) * expShiftSeries⁻¹ ^ (d - 1) *
            (-(expShiftSeries⁻¹ ^ 2) * d⁄dX expShiftSeries)
            = -((d : ℚ⟦X⟧) * ((expShiftSeries⁻¹ ^ (d - 1) * expShiftSeries⁻¹ ^ 2) *
                d⁄dX expShiftSeries)) := by ring
        _ = -(PowerSeries.C (d : ℚ) * (expShiftSeries⁻¹ ^ (d + 1) * d⁄dX expShiftSeries)) := by
              rw [hp, map_natCast]
    have hkey :
        (d : ℚ) • (expShiftSeries⁻¹ ^ d +
            PowerSeries.X * (expShiftSeries⁻¹ ^ (d + 1) * d⁄dX expShiftSeries)) =
          -(PowerSeries.X * d⁄dX (expShiftSeries⁻¹ ^ d) - (d : ℚ) • expShiftSeries⁻¹ ^ d) := by
      rw [hderiv, mul_neg]
      simp only [PowerSeries.smul_eq_C_mul]
      ring
    have h0 := congrArg (PowerSeries.coeff d) hkey
    rw [map_neg, coeff_X_mul_derivative_sub_smul, neg_zero, PowerSeries.coeff_smul,
      smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · simp only [↓reduceIte]
    have hexp :
        (PowerSeries.X : ℚ⟦X⟧) ^ m₀ * expShiftSeries ^ m₀ * PowerSeries.exp ℚ *
            expShiftSeries⁻¹ ^ (m₀ + 1) =
          PowerSeries.X ^ m₀ *
            (1 + PowerSeries.X * (expShiftSeries⁻¹ * d⁄dX expShiftSeries)) := by
      calc
        (PowerSeries.X : ℚ⟦X⟧) ^ m₀ * expShiftSeries ^ m₀ * PowerSeries.exp ℚ *
            expShiftSeries⁻¹ ^ (m₀ + 1)
            = PowerSeries.X ^ m₀ *
                ((expShiftSeries * expShiftSeries⁻¹) ^ m₀ *
                  ((expShiftSeries + PowerSeries.X * d⁄dX expShiftSeries) *
                    expShiftSeries⁻¹)) := by
              rw [exp_eq_expShiftSeries_add_X_mul_derivative, mul_pow, pow_succ]
              ring
        _ = _ := by rw [hinv, one_pow, one_mul, add_mul, hinv]; ring
    rw [hexp, PowerSeries.coeff_X_pow_mul']
    simp
  · rw [ite_eq_right_iff.mpr (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hexp :
        (PowerSeries.X : ℚ⟦X⟧) ^ (n₀ + k + 1) * expShiftSeries ^ (n₀ + k + 1) *
            PowerSeries.exp ℚ * expShiftSeries⁻¹ ^ (n₀ + 1) =
          PowerSeries.X ^ (n₀ + 1) *
            (PowerSeries.X ^ k * expShiftSeries ^ (n₀ + k + 1) * PowerSeries.exp ℚ *
              expShiftSeries⁻¹ ^ (n₀ + 1)) := by
      rw [show n₀ + k + 1 = (n₀ + 1) + k by omega, pow_add]
      ring
    rw [hexp, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]

private lemma signedStirlingFirst_div_factorial_eq_coeff_inv_pow {n p : ℕ} (hp : p < n) :
    (Nat.signedStirlingFirst n (n - p) : ℚ) / ((n - 1).factorial : ℚ) =
      (1 / ((n - p - 1).factorial : ℚ)) * PowerSeries.coeff p (expShiftSeries⁻¹ ^ n) := by
  set q := n - p
  have hq : 1 ≤ q := by omega
  have hn : 1 ≤ n := by omega
  have hsub_id := PowerSeries.subst_stirlingFirstPow_exp_sub_one (R := ℚ) q
  have hderiv :
      (d⁄dX (PowerSeries.stirlingFirstPow ℚ q)).subst (PowerSeries.exp ℚ - 1) *
          PowerSeries.exp ℚ =
        (1 / ((q - 1).factorial : ℚ)) • (PowerSeries.X : ℚ⟦X⟧) ^ (q - 1) := by
    have h0 := congrArg (PowerSeries.derivative (R := ℚ)) hsub_id
    rw [PowerSeries.derivative_subst PowerSeries.HasSubst.exp_sub_one, map_sub,
      PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero,
      Derivation.map_smul, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
      PowerSeries.smul_eq_C_mul, ← map_natCast PowerSeries.C, ← mul_assoc, ← map_mul] at h0
    rw [h0, PowerSeries.smul_eq_C_mul]
    congr 2
    change (1 / (q.factorial : ℚ)) * (q : ℚ) = 1 / ((q - 1).factorial : ℚ)
    obtain ⟨q₀, hq0_eq⟩ := Nat.exists_eq_add_of_le' hq
    rw [hq0_eq, Nat.add_sub_cancel, Nat.factorial_succ q₀]
    push_cast
    have hq0 : (q₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq1 : ((q₀ : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hq0, hq1]
  have hmul := congrArg (· * expShiftSeries⁻¹ ^ n) hderiv
  have hcoeff := congrArg (PowerSeries.coeff (n - 1)) hmul
  have hrhs : PowerSeries.coeff (n - 1)
      (((1 / ((q - 1).factorial : ℚ)) • (PowerSeries.X : ℚ⟦X⟧) ^ (q - 1)) *
        expShiftSeries⁻¹ ^ n) =
      (1 / ((n - p - 1).factorial : ℚ)) * PowerSeries.coeff p (expShiftSeries⁻¹ ^ n) := by
    rw [PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : q - 1 ≤ n - 1) h),
      show n - 1 - (q - 1) = p by omega]
  rw [hrhs] at hcoeff
  clear hrhs hmul hderiv hsub_id
  set F : ℚ⟦X⟧ := d⁄dX (PowerSeries.stirlingFirstPow ℚ q)
  have hF_split : F = ((F.trunc n : Polynomial ℚ) : ℚ⟦X⟧) +
      PowerSeries.X ^ n * PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) F :=
    (PowerSeries.eq_X_pow_mul_shift_add_trunc n F).trans (add_comm _ _)
  have hsubst_split : F.subst (PowerSeries.exp ℚ - 1) =
      ((F.trunc n : Polynomial ℚ) : ℚ⟦X⟧).subst (PowerSeries.exp ℚ - 1) +
        (PowerSeries.exp ℚ - 1) ^ n *
          (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) F).subst (PowerSeries.exp ℚ - 1) := by
    conv_lhs => rw [hF_split]
    rw [PowerSeries.subst_add PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_pow PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one]
  have htrunc_subst : ((F.trunc n : Polynomial ℚ) : ℚ⟦X⟧).subst (PowerSeries.exp ℚ - 1) =
      ∑ m ∈ Finset.range n, PowerSeries.coeff m F • (PowerSeries.exp ℚ - 1) ^ m := by
    rw [PowerSeries.subst_coe PowerSeries.HasSubst.exp_sub_one]
    change Polynomial.eval₂ (algebraMap ℚ ℚ⟦X⟧) (PowerSeries.exp ℚ - 1) (F.trunc n) = _
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.C_eq_algebraMap]
  have hrem : PowerSeries.coeff (n - 1)
      ((PowerSeries.exp ℚ - 1) ^ n *
        (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) F).subst (PowerSeries.exp ℚ - 1) *
        PowerSeries.exp ℚ * expShiftSeries⁻¹ ^ n) = 0 := by
    have hpow : (PowerSeries.exp ℚ - 1) ^ n = PowerSeries.X ^ n * expShiftSeries ^ n := by
      rw [← X_mul_expShiftSeries, mul_pow]
    have hassoc :
        (PowerSeries.X : ℚ⟦X⟧) ^ n * expShiftSeries ^ n *
            (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) F).subst (PowerSeries.exp ℚ - 1) *
            PowerSeries.exp ℚ * expShiftSeries⁻¹ ^ n =
          PowerSeries.X ^ n * (expShiftSeries ^ n *
            (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) F).subst (PowerSeries.exp ℚ - 1) *
            PowerSeries.exp ℚ * expShiftSeries⁻¹ ^ n) := by
      ring
    rw [hpow, hassoc, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hlhs : PowerSeries.coeff (n - 1)
      (F.subst (PowerSeries.exp ℚ - 1) * PowerSeries.exp ℚ * expShiftSeries⁻¹ ^ n) =
      (Nat.signedStirlingFirst n q : ℚ) / ((n - 1).factorial : ℚ) := by
    rw [hsubst_split, htrunc_subst, add_mul, add_mul, map_add, hrem, add_zero, Finset.sum_mul,
      Finset.sum_mul, map_sum]
    have hsum :
        ∑ m ∈ Finset.range n, PowerSeries.coeff (n - 1)
            (PowerSeries.coeff m F • (PowerSeries.exp ℚ - 1) ^ m * PowerSeries.exp ℚ *
              expShiftSeries⁻¹ ^ n) =
          PowerSeries.coeff (n - 1) F := by
      have hterm : ∀ m ∈ Finset.range n,
          PowerSeries.coeff (n - 1)
              (PowerSeries.coeff m F • (PowerSeries.exp ℚ - 1) ^ m * PowerSeries.exp ℚ *
                expShiftSeries⁻¹ ^ n) =
            if m = n - 1 then PowerSeries.coeff (n - 1) F else 0 := by
        intro m _
        rw [smul_mul_assoc, smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul]
        have hlag := coeff_lagrange_expShiftSeries (m := m + 1) (n := n) (Nat.succ_pos m) hn
        rw [Nat.add_sub_cancel] at hlag
        rw [hlag]
        split_ifs with h1 h2 h2
        · rw [h2, mul_one]
        · exfalso; omega
        · exfalso; omega
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    rw [hsum]
    dsimp [F]
    rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hn, PowerSeries.coeff_stirlingFirstPow]
    change ((Nat.signedStirlingFirst n q : ℚ) / (n.factorial : ℚ)) * (((n - 1 : ℕ) : ℚ) + 1) = _
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, Nat.factorial_succ n₀]
    push_cast
    have hn0 : (n₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1 : ((n₀ : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hn0, hn1]
  rw [← hlhs, hcoeff]

private lemma subst_binomialSeries_neg_natCast_expShiftSeries_sub_one (n : ℕ) :
    (PowerSeries.binomialSeries ℚ (-(n : ℚ))).subst (expShiftSeries - 1) =
      expShiftSeries⁻¹ ^ n := by
  have hsub : PowerSeries.HasSubst (expShiftSeries - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_expShiftSeries])
  have hinv : expShiftSeries * expShiftSeries⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel expShiftSeries (by simp [constantCoeff_expShiftSeries])
  have hadd : (PowerSeries.binomialSeries ℚ (n : ℚ)) *
      (PowerSeries.binomialSeries ℚ (-(n : ℚ))) = 1 := by
    rw [← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]
  have hprod := congrArg (PowerSeries.subst (expShiftSeries - 1)) hadd
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_one, PowerSeries.binomialSeries_nat,
    PowerSeries.subst_pow hsub, PowerSeries.subst_add hsub, PowerSeries.subst_one,
    PowerSeries.subst_X hsub, add_sub_cancel] at hprod
  calc
    (PowerSeries.binomialSeries ℚ (-(n : ℚ))).subst (expShiftSeries - 1)
        = (expShiftSeries⁻¹ ^ n * expShiftSeries ^ n) *
            (PowerSeries.binomialSeries ℚ (-(n : ℚ))).subst (expShiftSeries - 1) := by
          rw [← mul_pow, mul_comm expShiftSeries⁻¹, hinv, one_pow, one_mul]
    _ = expShiftSeries⁻¹ ^ n := by
          rw [mul_assoc, hprod, mul_one]

private lemma coeff_binomialSeries_neg_natCast {n r : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff r (PowerSeries.binomialSeries ℚ (-(n : ℚ))) =
      ((-1 : ℚ) ^ r * ((n + r - 1).factorial : ℚ)) /
        ((r.factorial : ℚ) * ((n - 1).factorial : ℚ)) := by
  cases n with
  | zero => omega
  | succ n₀ =>
    rw [PowerSeries.binomialSeries_neg_natCast (R := ℚ) n₀.succ, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow.eq_def]
    dsimp only
    simp only [PowerSeries.coeff_mk, Nat.add_sub_cancel]
    rw [Nat.choose_symm_add (a := n₀) (b := r)]
    have hmul : ((n₀ + r).choose r : ℚ) * (r.factorial : ℚ) * (n₀.factorial : ℚ) =
        ((n₀ + 1 + r - 1).factorial : ℚ) := by
      have h' := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n₀ + r)
      rw [show n₀ + r - r = n₀ by omega, show n₀ + 1 + r - 1 = n₀ + r by omega] at *
      exact_mod_cast h'
    have hne1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (n₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2]
    linarith

private lemma coeff_expShiftSeries_sub_one_pow (p r : ℕ) :
    PowerSeries.coeff p ((expShiftSeries - 1) ^ r) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin p)) r with
        ∑ m : Fin p, (m.1 + 1) * k m = p,
        (r.factorial : ℚ) /
          ((∏ m : Fin p, ((k m).factorial : ℚ)) *
            ∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m)) := by
  let hpPoly : PowerSeries ℚ :=
    ∑ m : Fin p, PowerSeries.C (1 / ((m.1 + 2).factorial : ℚ)) * PowerSeries.X ^ (m.1 + 1)
  have hdvd : PowerSeries.X ^ (p + 1) ∣ (expShiftSeries - 1) - hpPoly := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, map_sub, map_sum]
    cases j with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expShiftSeries]
    | succ j =>
      have hj_lt : j < p := by omega
      simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, sub_zero, coeff_expShiftSeries]
      have hterm : ∑ m : Fin p, PowerSeries.coeff (j + 1)
          (PowerSeries.C (1 / ((m.1 + 2).factorial : ℚ)) * PowerSeries.X ^ (m.1 + 1)) =
          1 / ((j + 2).factorial : ℚ) := by
        rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
        · simp
        · intro m _ hm
          rw [PowerSeries.coeff_C_mul_X_pow]
          split_ifs with heq
          · exact absurd (Fin.ext (Nat.succ.inj heq).symm) hm
          · rfl
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hterm, sub_self]
  have hpow_dvd : PowerSeries.X ^ (p + 1) ∣ (expShiftSeries - 1) ^ r - hpPoly ^ r :=
    dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ r)
  have hcoeff_eq :
      PowerSeries.coeff p ((expShiftSeries - 1) ^ r) = PowerSeries.coeff p (hpPoly ^ r) := by
    have h0 := PowerSeries.X_pow_dvd_iff.mp hpow_dvd p (Nat.lt_succ_self p)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hcoeff_eq]
  dsimp [hpPoly]
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  have hexpand : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin p)) r,
      PowerSeries.coeff p
        ((Nat.multinomial Finset.univ k : ℚ⟦X⟧) *
          ∏ m : Fin p,
            (PowerSeries.C (1 / ((m.1 + 2).factorial : ℚ)) * PowerSeries.X ^ (m.1 + 1)) ^ k m) =
        if ∑ m : Fin p, (m.1 + 1) * k m = p then
          (r.factorial : ℚ) /
            ((∏ m : Fin p, ((k m).factorial : ℚ)) *
              ∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m))
        else 0 := by
    intro k hk
    rw [Finset.mem_piAntidiag] at hk
    have hprod_eq :
        ∏ m : Fin p,
            (PowerSeries.C (1 / ((m.1 + 2).factorial : ℚ)) * PowerSeries.X ^ (m.1 + 1)) ^ k m =
          PowerSeries.C (1 / ∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m)) *
            PowerSeries.X ^ (∑ m : Fin p, (m.1 + 1) * k m) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      simp [one_div, Finset.prod_inv_distrib]
    rw [hprod_eq, ← map_natCast (PowerSeries.C (R := ℚ)), ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul_X_pow]
    by_cases hsum : ∑ m : Fin p, (m.1 + 1) * k m = p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum.symm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
      have hspec :
          (∏ m : Fin p, (k m).factorial) * Nat.multinomial Finset.univ k = r.factorial := by
        simpa [hk.1] using Nat.multinomial_spec Finset.univ k
      have hspecq :
          (∏ m : Fin p, ((k m).factorial : ℚ)) * (Nat.multinomial Finset.univ k : ℚ) =
            (r.factorial : ℚ) := by
        exact_mod_cast hspec
      have hne1 : (∏ m : Fin p, ((k m).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      field_simp [hne1, hne2]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hsum),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_filter]

/-- Multiplicity-representation identity for signed Stirling numbers of the first kind: for
`p < n`, $s(n, n - p) = \frac{1}{(n - p - 1)!} \sum_{k \in K^{(p)}}
\frac{(-1)^{\sum k_m} (n + \sum k_m - 1)!}{\prod k_m!\, \prod (m + 1)!^{k_m}}$. -/
theorem signedStirlingFirst_sub_eq_sum_multiplicitySet {n p : ℕ} (hp : p < n) :
    (Nat.signedStirlingFirst n (n - p) : ℚ) =
      (1 / ((n - p - 1).factorial : ℚ)) *
        ∑ k ∈ multiplicitySet p,
          ((-1 : ℚ) ^ (∑ m : Fin p, k m) * ((n + ∑ m : Fin p, k m - 1).factorial : ℚ)) /
            ((∏ m : Fin p, ((k m).factorial : ℚ)) *
              ∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m)) := by
  have hn : 1 ≤ n := by omega
  have hrel := signedStirlingFirst_div_factorial_eq_coeff_inv_pow hp
  rw [← subst_binomialSeries_neg_natCast_expShiftSeries_sub_one n] at hrel
  have hconst0 : PowerSeries.constantCoeff (expShiftSeries - 1) = 0 := by
    simp [constantCoeff_expShiftSeries]
  rw [PowerSeries.coeff_subst_eq_sum_range _ hconst0 p] at hrel
  simp only [smul_eq_mul, coeff_binomialSeries_neg_natCast hn, coeff_expShiftSeries_sub_one_pow]
    at hrel
  have hclear : (Nat.signedStirlingFirst n (n - p) : ℚ) =
      (1 / ((n - p - 1).factorial : ℚ)) *
        ∑ r ∈ Finset.range (p + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin p)) r with
              ∑ m : Fin p, (m.1 + 1) * k m = p,
            ((-1 : ℚ) ^ r * ((n + r - 1).factorial : ℚ)) /
              ((∏ m : Fin p, ((k m).factorial : ℚ)) *
                ∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m)) := by
    have hne : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul := congrArg (· * ((n - 1).factorial : ℚ)) hrel
    rw [div_mul_cancel₀ _ hne] at hmul
    rw [hmul, mul_assoc (1 / ((n - p - 1).factorial : ℚ)), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne_r : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_k : (∏ m : Fin p, ((k m).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_d : (∏ m : Fin p, (((m.1 + 2).factorial : ℚ) ^ k m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    field_simp [hne, hne_r, hne_k, hne_d]
  rw [hclear]
  congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun sk _ ↦ sk.2) ?_ ?_ ?_ ?_
  · rintro ⟨r, k⟩ hsk
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag] at hsk
    dsimp only at hsk ⊢
    rcases hsk with ⟨_, ⟨_, _⟩, hpsum⟩
    refine mem_multiplicitySet_iff.mpr ⟨fun m ↦ ?_, hpsum⟩
    have hle1 : k m ≤ (m.1 + 1) * k m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hle2 : (m.1 + 1) * k m ≤ ∑ j : Fin p, (j.1 + 1) * k j :=
      Finset.single_le_sum (f := fun j : Fin p ↦ (j.1 + 1) * k j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
    omega
  · rintro ⟨r₁, k₁⟩ h₁ ⟨r₂, k₂⟩ h₂ heq
    dsimp only at heq
    subst heq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag] at h₁ h₂
    have hr : r₁ = r₂ := h₁.2.1.1.symm.trans h₂.2.1.1
    subst hr
    rfl
  · intro k hk
    rw [mem_multiplicitySet_iff] at hk
    have hsum_le : ∑ m : Fin p, k m ≤ p := by
      calc
        ∑ m : Fin p, k m ≤ ∑ m : Fin p, (m.1 + 1) * k m :=
          Finset.sum_le_sum fun m _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        _ = p := hk.2
    refine ⟨⟨∑ m : Fin p, k m, k⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag]
    exact ⟨Nat.lt_succ_of_le hsum_le, ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩, hk.2⟩
  · rintro ⟨r, k⟩ hsk
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag] at hsk
    rw [hsk.2.1.1]

end WKs1

/-! ### Comparison identities (double-sum and Vieta) and `(7, 3)` examples -/

section ComparisonAndExamples

private lemma sum_Icc_choose_mul_choose {n₀ i p : ℕ} :
    ∑ r ∈ Finset.Icc i p, (n₀ + r).choose r * r.choose i =
      (n₀ + i).choose i * (n₀ + p + 1).choose (n₀ + i + 1) := by
  have hterm : ∀ r ∈ Finset.Icc i p,
      (n₀ + r).choose r * r.choose i = (n₀ + i).choose i * (n₀ + r).choose (n₀ + i) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have h1 := Nat.choose_mul (n := n₀ + r) (k := n₀ + i) (s := n₀) (by omega)
    rw [show n₀ + r - n₀ = r by omega, show n₀ + i - n₀ = i by omega,
      Nat.choose_symm_add (a := n₀) (b := r), Nat.choose_symm_add (a := n₀) (b := i)] at h1
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hshift :
      ∑ r ∈ Finset.Icc i p, (n₀ + r).choose (n₀ + i) =
        ∑ m ∈ Finset.Icc (n₀ + i) (n₀ + p), m.choose (n₀ + i) := by
    refine Finset.sum_bij (fun r _ ↦ n₀ + r)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - n₀, by rw [Finset.mem_Icc] at hm ⊢; omega,
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, Nat.sum_Icc_choose (n₀ + p) (n₀ + i)]

/-- Standard double-sum formula for signed Stirling numbers of the first kind (`k ≤ n`). -/
theorem signedStirlingFirst_eq_double_sum {n k : ℕ} (hk : k ≤ n) :
    (Nat.signedStirlingFirst n k : ℚ) =
      ∑ i ∈ Finset.range (n - k + 1),
        ∑ j ∈ Finset.range (i + 1),
          ((-1 : ℚ) ^ j * ((n - 1 + i).choose (n - k + i) : ℚ) *
              ((2 * n - k).choose (n - k - i) : ℚ) *
              ((i.choose j : ℚ) * (j : ℚ) ^ (n - k + i))) /
            (i.factorial : ℚ) := by
  have hinner : ∀ i ∈ Finset.range (n - k + 1),
      ∑ j ∈ Finset.range (i + 1),
          ((-1 : ℚ) ^ j * ((n - 1 + i).choose (n - k + i) : ℚ) *
              ((2 * n - k).choose (n - k - i) : ℚ) *
              ((i.choose j : ℚ) * (j : ℚ) ^ (n - k + i))) /
            (i.factorial : ℚ) =
        (-1 : ℚ) ^ i * ((n - 1 + i).choose (n - k + i) : ℚ) *
          ((2 * n - k).choose (n - k - i) : ℚ) * (Nat.stirlingSecond (n - k + i) i : ℚ) := by
    intro i _
    have halt := congrArg (Int.cast (R := ℚ))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum (n - k + i) i)
    push_cast at halt
    have hsign : (-1 : ℚ) ^ i * (i.factorial : ℚ) * (Nat.stirlingSecond (n - k + i) i : ℚ) =
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℚ) ^ j * (i.choose j : ℚ) * (j : ℚ) ^ (n - k + i) := by
      rw [mul_assoc, halt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow : (-1 : ℚ) ^ i * (-1 : ℚ) ^ (i - j) = (-1 : ℚ) ^ j := by
        rw [← pow_add, show i + (i - j) = j + 2 * (i - j) by omega, pow_add, pow_mul]
        norm_num
      calc
        (-1 : ℚ) ^ i * ((-1 : ℚ) ^ (i - j) * (i.choose j : ℚ) * (j : ℚ) ^ (n - k + i))
            = ((-1 : ℚ) ^ i * (-1 : ℚ) ^ (i - j)) * (i.choose j : ℚ) *
                (j : ℚ) ^ (n - k + i) := by ring
        _ = (-1 : ℚ) ^ j * (i.choose j : ℚ) * (j : ℚ) ^ (n - k + i) := by rw [hpow]
    have hne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul :
        ∑ j ∈ Finset.range (i + 1),
            ((-1 : ℚ) ^ j * ((n - 1 + i).choose (n - k + i) : ℚ) *
                ((2 * n - k).choose (n - k - i) : ℚ) *
                ((i.choose j : ℚ) * (j : ℚ) ^ (n - k + i))) / (i.factorial : ℚ) =
          (((n - 1 + i).choose (n - k + i) : ℚ) * ((2 * n - k).choose (n - k - i) : ℚ) /
              (i.factorial : ℚ)) *
            ∑ j ∈ Finset.range (i + 1),
              (-1 : ℚ) ^ j * (i.choose j : ℚ) * (j : ℚ) ^ (n - k + i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← hsign]
    field_simp [hne]
  rw [Finset.sum_congr rfl hinner]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · cases n with
    | zero => simp
    | succ n =>
      rw [Nat.signedStirlingFirst_succ_zero]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - 1 + i < n + 1 - 0 + i)]
      simp
  · set p := n - k with hp_def
    have hpn : p < n := by omega
    have hn : 1 ≤ n := by omega
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hrel := signedStirlingFirst_div_factorial_eq_coeff_inv_pow hpn
    rw [show n₀ + 1 - p = k by omega, show n₀ + 1 - 1 = n₀ by omega,
      show k - 1 = n₀ - p by omega] at hrel
    rw [← subst_binomialSeries_neg_natCast_expShiftSeries_sub_one (n₀ + 1)] at hrel
    have hconst0 : PowerSeries.constantCoeff (expShiftSeries - 1) = 0 := by
      simp [constantCoeff_expShiftSeries]
    rw [PowerSeries.coeff_subst_eq_sum_range _ hconst0 p] at hrel
    simp only [smul_eq_mul, coeff_binomialSeries_neg_natCast hn, Nat.add_sub_cancel] at hrel
    have hbinom_exp : ∀ r : ℕ,
        PowerSeries.coeff p ((expShiftSeries - 1) ^ r) =
          ∑ i ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - i) * (r.choose i : ℚ) *
              PowerSeries.coeff p (expShiftSeries ^ i) := by
      intro r
      rw [sub_eq_add_neg, add_pow, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_pow, one_pow, mul_one, ← map_natCast (PowerSeries.C (R := ℚ)),
        ← map_one (PowerSeries.C (R := ℚ)), ← map_neg (PowerSeries.C (R := ℚ)), ← map_pow,
        mul_assoc, ← map_mul, mul_comm (expShiftSeries ^ i), PowerSeries.coeff_C_mul]
    have hg_coeff : ∀ i : ℕ,
        PowerSeries.coeff p (expShiftSeries ^ i) =
          ((i.factorial : ℚ) / ((p + i).factorial : ℚ)) *
            (Nat.stirlingSecond (p + i) i : ℚ) := by
      intro i
      have hX : PowerSeries.X ^ i * expShiftSeries ^ i = (PowerSeries.exp ℚ - 1) ^ i := by
        rw [← mul_pow, X_mul_expShiftSeries]
      have h1 : PowerSeries.coeff p (expShiftSeries ^ i) =
          PowerSeries.coeff (p + i) ((PowerSeries.exp ℚ - 1) ^ i) := by
        rw [← hX, PowerSeries.coeff_X_pow_mul]
      rw [h1, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
        PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]
      change (i.factorial : ℚ) * ((Nat.stirlingSecond (p + i) i : ℚ) / ((p + i).factorial : ℚ)) =
        _
      have hne : ((p + i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne]
    have hsum_swap :
        ∑ r ∈ Finset.range (p + 1),
            ((-1 : ℚ) ^ r * ((n₀ + r).factorial : ℚ) /
                ((r.factorial : ℚ) * (n₀.factorial : ℚ))) *
              PowerSeries.coeff p ((expShiftSeries - 1) ^ r) =
          ∑ i ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ i * ((n₀ + i).choose i : ℚ) * ((n₀ + p + 1).choose (n₀ + i + 1) : ℚ) *
              PowerSeries.coeff p (expShiftSeries ^ i) := by
      simp_rw [hbinom_exp, Finset.mul_sum]
      let f : ℕ → ℕ → ℚ := fun r i ↦
        ((-1 : ℚ) ^ r * ((n₀ + r).factorial : ℚ) /
            ((r.factorial : ℚ) * (n₀.factorial : ℚ))) *
          ((-1 : ℚ) ^ (r - i) * (r.choose i : ℚ) * PowerSeries.coeff p (expShiftSeries ^ i))
      have hswap :
          (∑ r ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (r + 1), f r i) =
            ∑ i ∈ Finset.range (p + 1), ∑ r ∈ Finset.Icc i p, f r i := by
        have h1 : ∀ r ∈ Finset.range (p + 1),
            ∑ i ∈ Finset.range (r + 1), f r i =
              ∑ i ∈ Finset.range (p + 1), if i ≤ r then f r i else 0 := by
          intro r hr
          rw [Finset.mem_range] at hr
          rw [← Finset.sum_filter]
          congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
        have h2 : ∀ i ∈ Finset.range (p + 1),
            ∑ r ∈ Finset.Icc i p, f r i =
              ∑ r ∈ Finset.range (p + 1), if i ≤ r then f r i else 0 := by
          intro i _
          rw [← Finset.sum_filter]
          congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i hi ↦ (h2 i hi).symm
      rw [hswap]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      have hterm : ∀ r ∈ Finset.Icc i p,
          f r i =
            (-1 : ℚ) ^ i * PowerSeries.coeff p (expShiftSeries ^ i) *
              (((n₀ + r).choose r : ℚ) * (r.choose i : ℚ)) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hpow : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (r - i) = (-1 : ℚ) ^ i := by
          rw [← pow_add, show r + (r - i) = i + 2 * (r - i) by omega, pow_add, pow_mul]
          norm_num
        have hch : ((n₀ + r).choose r : ℚ) * (r.factorial : ℚ) * (n₀.factorial : ℚ) =
            ((n₀ + r).factorial : ℚ) := by
          have h' := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n₀ + r)
          rw [show n₀ + r - r = n₀ by omega] at h'
          exact_mod_cast h'
        have hne_r : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne_n : (n₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmul :
            ((-1 : ℚ) ^ r * ((n₀ + r).factorial : ℚ) /
                ((r.factorial : ℚ) * (n₀.factorial : ℚ))) =
              (-1 : ℚ) ^ r * ((n₀ + r).choose r : ℚ) := by
          rw [← hch]; field_simp [hne_r, hne_n]
        dsimp only [f]
        rw [hmul]
        calc
          (-1 : ℚ) ^ r * ((n₀ + r).choose r : ℚ) *
              ((-1 : ℚ) ^ (r - i) * (r.choose i : ℚ) * PowerSeries.coeff p (expShiftSeries ^ i))
              = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (r - i)) *
                  PowerSeries.coeff p (expShiftSeries ^ i) *
                  (((n₀ + r).choose r : ℚ) * (r.choose i : ℚ)) := by ring
          _ = _ := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hhs := congrArg (Nat.cast (R := ℚ))
        (sum_Icc_choose_mul_choose (n₀ := n₀) (i := i) (p := p))
      push_cast at hhs
      rw [hhs]
      ring
    have hne_n0 : (n₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_k : ((n₀ - p).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfinal := congrArg (· * (n₀.factorial : ℚ)) hrel
    have hfix : ∀ x : ℕ, n₀ + 1 + x - 1 = n₀ + x := fun x ↦ by omega
    simp_rw [hfix] at hfinal
    rw [div_mul_cancel₀ _ hne_n0, hsum_swap] at hfinal
    rw [hfinal, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [hg_coeff i]
    have h1 : ((n₀ + i).choose i : ℚ) * (i.factorial : ℚ) * (n₀.factorial : ℚ) =
        ((n₀ + i).factorial : ℚ) := by
      have h' := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n₀ + i)
      rw [show n₀ + i - i = n₀ by omega] at h'
      exact_mod_cast h'
    have h2 : ((n₀ + i).choose (p + i) : ℚ) * ((p + i).factorial : ℚ) *
        ((n₀ - p).factorial : ℚ) = ((n₀ + i).factorial : ℚ) := by
      have h' := Nat.choose_mul_factorial_mul_factorial (by omega : p + i ≤ n₀ + i)
      rw [show n₀ + i - (p + i) = n₀ - p by omega] at h'
      exact_mod_cast h'
    have h3 : (n₀ + p + 1).choose (n₀ + i + 1) = (2 * (n₀ + 1) - k).choose (p - i) := by
      have hsymm := Nat.choose_symm (by omega : n₀ + i + 1 ≤ n₀ + p + 1)
      rw [show n₀ + p + 1 - (n₀ + i + 1) = p - i by omega] at hsymm
      rw [← hsymm, show n₀ + p + 1 = 2 * (n₀ + 1) - k by omega]
    have hne_pi : ((p + i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n₀ + 1 - 1 + i = n₀ + i by omega, h3]
    field_simp [hne_k, hne_pi]
    have hswap_ch : ((n₀ + i).choose i : ℚ) * (i.factorial : ℚ) * (n₀.factorial : ℚ) =
        ((n₀ + i).choose (p + i) : ℚ) * ((p + i).factorial : ℚ) * ((n₀ - p).factorial : ℚ) :=
      h1.trans h2.symm
    calc
      _ = ((2 * (n₀ + 1) - k).choose (p - i) : ℚ) * (Nat.stirlingSecond (p + i) i : ℚ) *
            (((n₀ + i).choose i : ℚ) * (i.factorial : ℚ) * (n₀.factorial : ℚ)) := by ring
      _ = _ := by rw [hswap_ch]; ring

private lemma ascPochhammer_eq_prod_X_add_C (n : ℕ) :
    ascPochhammer ℕ n = ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ]
    simp

/-- Vieta's formula for unsigned Stirling numbers of the first kind (`k ≤ n`):
$\genfrac{[}{]}{0pt}{}{n}{k} = e_{n - k}(1, 2, \dots, n - 1)$. -/
theorem stirlingFirst_eq_esymm {n k : ℕ} (hk : k ≤ n) :
    Nat.stirlingFirst n k = ((Finset.Ico 1 n).val).esymm (n - k) := by
  cases k with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.stirlingFirst_succ_zero, Multiset.esymm_of_card_lt]
      simp
  | succ k =>
    have hn : 1 ≤ n := by omega
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hprod : ascPochhammer ℕ n =
        Polynomial.X * ∏ i ∈ Finset.Ico 1 n, (Polynomial.X + Polynomial.C i) := by
      rw [ascPochhammer_eq_prod_X_add_C, hsplit, Finset.prod_insert (by simp), map_zero, add_zero]
    have hcoeff : Nat.stirlingFirst n (k + 1) =
        (∏ i ∈ Finset.Ico 1 n, (Polynomial.X + Polynomial.C i)).coeff k := by
      have h2 : (ascPochhammer ℕ n).coeff (k + 1) = Nat.stirlingFirst n (k + 1) := by
        simp [coeff_ascPochhammer]
      rw [← h2, hprod, Polynomial.coeff_X_mul]
    have hvieta := Finset.prod_X_add_C_coeff (Finset.Ico 1 n) id (k := k) (by simp; omega)
    simp only [id_eq, Nat.card_Ico] at hvieta
    rw [hcoeff, hvieta, show n - 1 - k = n - (k + 1) by omega]
    simpa using (Finset.esymm_map_val id (Finset.Ico 1 n) (n - (k + 1))).symm

/-- Subset-product form of Vieta's formula for unsigned Stirling numbers of the first kind
(`k ≤ n`): $\genfrac{[}{]}{0pt}{}{n}{k} = \sum_{|S| = n - k,\, S \subseteq \{1, \dots, n - 1\}}
\prod_{i \in S} i$. -/
theorem stirlingFirst_eq_sum_powersetCard {n k : ℕ} (hk : k ≤ n) :
    Nat.stirlingFirst n k = ∑ t ∈ (Finset.Ico 1 n).powersetCard (n - k), ∏ i ∈ t, i := by
  rw [stirlingFirst_eq_esymm hk]
  simpa using Finset.esymm_map_val id (Finset.Ico 1 n) (n - k)

/-- Numerical evaluation $\genfrac{[}{]}{0pt}{}{7}{3} = 1624$. -/
theorem stirlingFirst_seven_three_eq : Nat.stirlingFirst 7 3 = 1624 := by
  decide

private lemma posCompositions_four :
    Combinatorics.posCompositions 4 =
      {[4], [1, 3], [2, 2], [3, 1], [1, 1, 2], [1, 2, 1], [2, 1, 1], [1, 1, 1, 1]} := by
  rw [Combinatorics.posCompositions_eq_biUnion_cons (by decide : 1 ≤ 4)]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
    Finset.singleton_biUnion]
  simp only [Nat.reduceSub, Combinatorics.posCompositions_three,
    Combinatorics.posCompositions_two, Combinatorics.posCompositions_one,
    Combinatorics.posCompositions_zero, Finset.image_insert, Finset.image_singleton]
  ext K
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Term-by-term verification of the ordered-partition expansion of
$\genfrac{[}{]}{0pt}{}{7}{3} = 1624$, exhibiting all `7` compositions of `4` of length `≤ 3`
and their contributions `[504, 420, 280, 210, 90, 72, 48]`. -/
theorem stirlingFirst_seven_three_s1id1_terms :
    let cs : List (Composition 4) :=
      [⟨[4], by decide, by decide⟩, ⟨[1, 3], by decide, by decide⟩,
       ⟨[2, 2], by decide, by decide⟩, ⟨[3, 1], by decide, by decide⟩,
       ⟨[1, 1, 2], by decide, by decide⟩, ⟨[1, 2, 1], by decide, by decide⟩,
       ⟨[2, 1, 1], by decide, by decide⟩]
    let term : Composition 4 → ℚ := fun c ↦
      if c.length ≤ 3 then
        ((3 + 4).factorial : ℚ) / (((3 - c.length).factorial : ℚ) * (compPrefixProd c : ℚ))
      else 0
    cs.Nodup ∧
      (∀ c : Composition 4, c ∈ cs ↔ c.length ≤ 3) ∧
      cs.map term = ([504, 420, 280, 210, 90, 72, 48] : List ℚ) ∧
      ([504, 420, 280, 210, 90, 72, 48] : List ℚ).sum = (Nat.stirlingFirst 7 3 : ℚ) ∧
      ([504, 420, 280, 210, 90, 72, 48] : List ℚ).sum = 1624 := by
  let cs : List (Composition 4) :=
    [⟨[4], by decide, by decide⟩, ⟨[1, 3], by decide, by decide⟩,
     ⟨[2, 2], by decide, by decide⟩, ⟨[3, 1], by decide, by decide⟩,
     ⟨[1, 1, 2], by decide, by decide⟩, ⟨[1, 2, 1], by decide, by decide⟩,
     ⟨[2, 1, 1], by decide, by decide⟩]
  have hnodup : cs.Nodup := (by decide : (cs.map Composition.blocks).Nodup).of_map _
  have hmem : ∀ c : Composition 4, c ∈ cs ↔ c.length ≤ 3 := by
    intro c
    have hc : c.blocks ∈ Combinatorics.posCompositions 4 :=
      Combinatorics.mem_posCompositions_iff.mpr ⟨fun _ hk ↦ c.one_le_blocks hk, c.blocks_sum⟩
    rw [posCompositions_four] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h | h | h | h | h | h | h
    · have : c = ⟨[4], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[1, 3], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[2, 2], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[3, 1], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[1, 1, 2], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[1, 2, 1], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[2, 1, 1], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.length]
    · have : c = ⟨[1, 1, 1, 1], by decide, by decide⟩ := Composition.ext h
      subst this; simp [cs, Composition.ext_iff, Composition.length]
  have hmap : cs.map (fun c ↦
      if c.length ≤ 3 then
        ((3 + 4).factorial : ℚ) / (((3 - c.length).factorial : ℚ) * (compPrefixProd c : ℚ))
      else 0) = ([504, 420, 280, 210, 90, 72, 48] : List ℚ) := by
    have h1 : compPrefixProd (p := 4) ⟨[4], by decide, by decide⟩ = 5 := by decide
    have h2 : compPrefixProd (p := 4) ⟨[1, 3], by decide, by decide⟩ = 12 := by decide
    have h3 : compPrefixProd (p := 4) ⟨[2, 2], by decide, by decide⟩ = 18 := by decide
    have h4 : compPrefixProd (p := 4) ⟨[3, 1], by decide, by decide⟩ = 24 := by decide
    have h5 : compPrefixProd (p := 4) ⟨[1, 1, 2], by decide, by decide⟩ = 56 := by decide
    have h6 : compPrefixProd (p := 4) ⟨[1, 2, 1], by decide, by decide⟩ = 70 := by decide
    have h7 : compPrefixProd (p := 4) ⟨[2, 1, 1], by decide, by decide⟩ = 105 := by decide
    simp only [cs, List.map_cons, List.map_nil, Composition.length, List.length_cons,
      List.length_nil] at *
    rw [h1, h2, h3, h4, h5, h6, h7]
    norm_num [Nat.factorial]
  refine ⟨hnodup, hmem, hmap, ?_, by norm_num⟩
  rw [stirlingFirst_seven_three_eq]
  norm_num

/-- Term-by-term verification of the multiplicity-vector expansion of
$\genfrac{[}{]}{0pt}{}{7}{3} = 1624$, exhibiting all `5` vectors in `multiplicitySet 4` and their
contributions `[-21, 280, 420, -3780, 4725]`. -/
theorem stirlingFirst_seven_three_wks1_terms :
    let ks : List (Fin 4 → ℕ) :=
      [![0, 0, 0, 1], ![0, 2, 0, 0], ![1, 0, 1, 0], ![2, 1, 0, 0], ![4, 0, 0, 0]]
    let term : (Fin 4 → ℕ) → ℚ := fun k ↦
      (1 / ((7 - 4 - 1).factorial : ℚ)) *
        (((-1 : ℚ) ^ (∑ m : Fin 4, k m) * ((7 + ∑ m : Fin 4, k m - 1).factorial : ℚ)) /
          ((∏ m : Fin 4, ((k m).factorial : ℚ)) *
            ∏ m : Fin 4, (((m.1 + 2).factorial : ℚ) ^ k m)))
    ks.Nodup ∧
      (∀ k : Fin 4 → ℕ, k ∈ ks ↔ k ∈ multiplicitySet 4) ∧
      ks.map term = ([-21, 280, 420, -3780, 4725] : List ℚ) ∧
      ([-21, 280, 420, -3780, 4725] : List ℚ).sum = (Nat.stirlingFirst 7 3 : ℚ) ∧
      ([-21, 280, 420, -3780, 4725] : List ℚ).sum = 1624 := by
  let ks : List (Fin 4 → ℕ) :=
    [![0, 0, 0, 1], ![0, 2, 0, 0], ![1, 0, 1, 0], ![2, 1, 0, 0], ![4, 0, 0, 0]]
  have hnodup : ks.Nodup := by decide
  have hmem : ∀ k : Fin 4 → ℕ, k ∈ ks ↔ k ∈ multiplicitySet 4 := by
    intro k
    rw [mem_multiplicitySet_iff]
    constructor
    · intro hk
      simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨fun m ↦ by fin_cases m <;> decide, by decide⟩
    · rintro ⟨_, hsum⟩
      rw [Fin.sum_univ_four] at hsum
      have h0 : k 0 + 2 * k 1 + 3 * k 2 + 4 * k 3 = 4 := by simpa using hsum
      have hk3 : k 3 ≤ 1 := by omega
      interval_cases h3 : k 3
      · have hk2 : k 2 ≤ 1 := by omega
        interval_cases h2 : k 2
        · have hk1 : k 1 ≤ 2 := by omega
          interval_cases h1 : k 1
          · have : k = ![4, 0, 0, 0] := by ext m; fin_cases m <;> dsimp <;> omega
            simp [ks, this]
          · have : k = ![2, 1, 0, 0] := by ext m; fin_cases m <;> dsimp <;> omega
            simp [ks, this]
          · have : k = ![0, 2, 0, 0] := by ext m; fin_cases m <;> dsimp <;> omega
            simp [ks, this]
        · have : k = ![1, 0, 1, 0] := by ext m; fin_cases m <;> dsimp <;> omega
          simp [ks, this]
      · have : k = ![0, 0, 0, 1] := by ext m; fin_cases m <;> dsimp <;> omega
        simp [ks, this]
  have hmap : ks.map (fun k ↦
      (1 / ((7 - 4 - 1).factorial : ℚ)) *
        (((-1 : ℚ) ^ (∑ m : Fin 4, k m) * ((7 + ∑ m : Fin 4, k m - 1).factorial : ℚ)) /
          ((∏ m : Fin 4, ((k m).factorial : ℚ)) *
            ∏ m : Fin 4, (((m.1 + 2).factorial : ℚ) ^ k m)))) =
      ([-21, 280, 420, -3780, 4725] : List ℚ) := by
    simp only [ks, List.map_cons, List.map_nil, Fin.sum_univ_four, Fin.prod_univ_four]
    norm_num [Nat.factorial]
  refine ⟨hnodup, hmem, hmap, ?_, by norm_num⟩
  rw [stirlingFirst_seven_three_eq]
  norm_num

/-- Term-by-term verification of the double-sum formula for $\genfrac{[}{]}{0pt}{}{7}{3} = 1624$,
exhibiting the `10` nonzero terms
`[-3465, -1540, 49280, -198, 25344, -144342, -15/2, 2880, -98415/2, 122880]`. -/
theorem stirlingFirst_seven_three_double_sum_terms :
    let pairs : List (ℕ × ℕ) :=
      [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)]
    let term : ℕ × ℕ → ℚ := fun ij ↦
      ((-1 : ℚ) ^ ij.2 * ((7 - 1 + ij.1).choose (7 - 3 + ij.1) : ℚ) *
          ((2 * 7 - 3).choose (7 - 3 - ij.1) : ℚ) *
          ((ij.1.choose ij.2 : ℚ) * (ij.2 : ℚ) ^ (7 - 3 + ij.1))) /
        (ij.1.factorial : ℚ)
    pairs.Nodup ∧
      (∀ ij : ℕ × ℕ, ij ∈ pairs ↔ 1 ≤ ij.1 ∧ ij.1 ≤ 4 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ ij.1) ∧
      (∑ i ∈ Finset.range (7 - 3 + 1), ∑ j ∈ Finset.range (i + 1), term (i, j)) =
        (pairs.map term).sum ∧
      pairs.map term =
        ([-3465, -1540, 49280, -198, 25344, -144342, -15 / 2, 2880, -98415 / 2, 122880] :
          List ℚ) ∧
      ([-3465, -1540, 49280, -198, 25344, -144342, -15 / 2, 2880, -98415 / 2, 122880] :
        List ℚ).sum = (Nat.stirlingFirst 7 3 : ℚ) ∧
      ([-3465, -1540, 49280, -198, 25344, -144342, -15 / 2, 2880, -98415 / 2, 122880] :
        List ℚ).sum = 1624 := by
  let pairs : List (ℕ × ℕ) :=
    [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)]
  let term : ℕ × ℕ → ℚ := fun ij ↦
    ((-1 : ℚ) ^ ij.2 * ((7 - 1 + ij.1).choose (7 - 3 + ij.1) : ℚ) *
        ((2 * 7 - 3).choose (7 - 3 - ij.1) : ℚ) *
        ((ij.1.choose ij.2 : ℚ) * (ij.2 : ℚ) ^ (7 - 3 + ij.1))) /
      (ij.1.factorial : ℚ)
  have hnodup : pairs.Nodup := by decide
  have hmem : ∀ ij : ℕ × ℕ, ij ∈ pairs ↔ 1 ≤ ij.1 ∧ ij.1 ≤ 4 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ ij.1 := by
    intro ⟨i, j⟩
    constructor
    · intro h
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h <;> omega
    · rintro ⟨hi1, hi4, hj1, hjle⟩
      interval_cases i <;> interval_cases j <;> simp [pairs]
  have hsum_eq :
      (∑ i ∈ Finset.range (7 - 3 + 1), ∑ j ∈ Finset.range (i + 1), term (i, j)) =
        (pairs.map term).sum := by
    simp only [pairs, term]
    norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]
  have hmap : pairs.map term =
      ([-3465, -1540, 49280, -198, 25344, -144342, -15 / 2, 2880, -98415 / 2, 122880] :
        List ℚ) := by
    simp only [pairs, term, List.map_cons, List.map_nil]
    norm_num [Nat.factorial, Nat.choose]
  refine ⟨hnodup, hmem, hsum_eq, hmap, ?_, by norm_num⟩
  rw [stirlingFirst_seven_three_eq]
  norm_num

/-- Term-by-term verification of Vieta's formula for $\genfrac{[}{]}{0pt}{}{7}{3} = 1624$,
exhibiting the `15` products of `4`-element subsets of `{1, 2, 3, 4, 5, 6}` as
`[24, 30, 36, 40, 48, 60, 60, 72, 90, 120, 120, 144, 180, 240, 360]`. -/
theorem stirlingFirst_seven_three_vieta_terms :
    let subsets : List (Finset ℕ) :=
      [{1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 2, 4, 6},
       {1, 2, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 5, 6}, {1, 4, 5, 6},
       {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}]
    subsets.Nodup ∧
      subsets.toFinset = (Finset.Ico 1 7).powersetCard (7 - 3) ∧
      subsets.map (fun t ↦ ∏ i ∈ t, i) =
        [24, 30, 36, 40, 48, 60, 60, 72, 90, 120, 120, 144, 180, 240, 360] ∧
      [24, 30, 36, 40, 48, 60, 60, 72, 90, 120, 120, 144, 180, 240, 360].sum =
        Nat.stirlingFirst 7 3 ∧
      [24, 30, 36, 40, 48, 60, 60, 72, 90, 120, 120, 144, 180, 240, 360].sum = 1624 := by
  let subsets : List (Finset ℕ) :=
    [{1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 2, 4, 6},
     {1, 2, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 5, 6}, {1, 4, 5, 6},
     {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}]
  have hnodup : subsets.Nodup := by decide
  have hto : subsets.toFinset = (Finset.Ico 1 7).powersetCard (7 - 3) := by decide
  have hmap : subsets.map (fun t ↦ ∏ i ∈ t, i) =
      [24, 30, 36, 40, 48, 60, 60, 72, 90, 120, 120, 144, 180, 240, 360] := by
    decide
  refine ⟨hnodup, hto, hmap, ?_, by decide⟩
  rw [stirlingFirst_seven_three_eq]
  decide

end ComparisonAndExamples

end Papers.arxiv_2505_21197
