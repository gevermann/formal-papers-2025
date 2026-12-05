module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cindy Li, David Offner, Iris Ye, "Minimum
   packing density for sets of four integers", arXiv:2501.01571,
   https://arxiv.org/abs/2501.01571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01571.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Upper Bounds on Integer Packing Density (`arXiv:2501.01571`)

This module formalizes the difference-set cardinality bound, the difference-set characterization
of $S$-packing sets, the general upper bound on packing density from an initial interval inside
$\mathrm{diff}(S)$, and the upper bound $d_p(\{0, 1, 4, 6\}) \le 1 / 7$, using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ncard_diffSet_le_choose_add_one`: $|\mathrm{diff}(S)| \le \binom{|S|}{2} + 1$ for finite
  $S \subseteq \mathbb{Z}$.
- `ncard_diffSet_le_seven_of_ncard_eq_four`: $|\mathrm{diff}(S)| \le 7$ when $|S| = 4$.
- `diffSet_zero_one_three`, `diffSet_zero_two_seven`, `diffSet_zero_one_four_six`: explicit
  difference-set computations for $\{0, 1, 3\}$, $\{0, 2, 7\}$, and $\{0, 1, 4, 6\}$.
- `isPacking_iff_diffSet`: $A$ is $S$-packing if and only if $b - a \notin \mathrm{diff}(S)$ for
  all $a, b \in A$ with $a < b$.
- `isPacking_zero_one_four_six_seven_multiples`: $7\mathbb{Z}$ is $\{0, 1, 4, 6\}$-packing.
- `packingDensity_le_of_Icc_subset_diffSet`: if $0 \le n$ and $\{0, \dots, n\} \subseteq
  \mathrm{diff}(S)$, then $d_p(S) \le 1 / (n + 1)$.
- `not_basis_of_neg_two`, `not_basis_of_le_neg_two`: counterexamples showing `0 ≤ n` cannot be
  omitted when $n \le -2$ (including for non-degenerate subsets $S \subseteq \mathbb{Z}$).
- `packingDensity_zero_one_four_six_le`: $d_p(\{0, 1, 4, 6\}) \le 1 / 7$.

## Source correspondence

- `main.tex`, Section 1 (Introduction): difference set examples
  and $|\mathrm{diff}(S)| \le \binom{|S|}{2} + 1$, Proposition `\label{diff}`, and the
  $\{0, 1, 4, 6\}$-packing example $7\mathbb{Z}$.
- `main.tex`, Section 2: Proposition
  `\label{basis}` and Corollary `\label{upperbound}`.

## Formalization Notes

Proposition `\label{basis}` in `main.tex` states
"for some $n \in \mathbb{Z}$" without assuming $n \ge 0$; for $n = -2$ (and any $n < 0$),
$\{0, \dots, n\}$ is empty and vacuously contained in $\mathrm{diff}(\{0\}) = \{0\}$, whereas
$d_p(\{0\}) = 1 \not\le 1 / (-2 + 1) = -1$ (`not_basis_of_neg_two`).
-/

public section

namespace Papers.arxiv_2501_01571

open Filter Set
open scoped Pointwise

/-! ### Difference set cardinality and examples -/

section DiffSetExamples

/-- For any finite subset $S \subseteq \mathbb{Z}$, the nonnegative difference set satisfies
$|\mathrm{diff}(S)| \le \binom{|S|}{2} + 1$. -/
theorem ncard_diffSet_le_choose_add_one {S : Set ℤ} (hS : S.Finite) :
    (diffSet S).ncard ≤ S.ncard.choose 2 + 1 := by
  classical
  let F : Finset ℤ := hS.toFinset
  let g : Finset ℤ → ℤ := fun P ↦ if hP : P.Nonempty then P.max' hP - P.min' hP else 0
  let U : Finset ℤ := insert 0 ((F.powersetCard 2).image g)
  have hsub : diffSet S ⊆ (U : Set ℤ) := by
    intro d hd
    obtain ⟨s, hs, t, ht, hts, rfl⟩ := mem_diffSet.mp hd
    rw [Finset.mem_coe, Finset.mem_insert]
    by_cases hst : s = t
    · left; omega
    · right
      rw [Finset.mem_image]
      refine ⟨{s, t}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hS.mem_toFinset.mpr ‹_›
      · exact Finset.card_pair hst
      · have hne : ({s, t} : Finset ℤ).Nonempty := ⟨s, Finset.mem_insert_self s {t}⟩
        have hmax : ({s, t} : Finset ℤ).max' hne = s := by
          apply le_antisymm
          · exact Finset.max'_le _ _ _ fun x hx ↦ by
              rw [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> omega
          · exact Finset.le_max' _ _ (Finset.mem_insert_self s {t})
        have hmin : ({s, t} : Finset ℤ).min' hne = t := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
          · exact Finset.le_min' _ _ _ fun x hx ↦ by
              rw [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> omega
        simp [g, hne, hmax, hmin]
  calc (diffSet S).ncard
      ≤ (U : Set ℤ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ ((F.powersetCard 2).image g).card + 1 := Finset.card_insert_le 0 _
    _ ≤ (F.powersetCard 2).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = F.card.choose 2 + 1 := by rw [Finset.card_powersetCard]
    _ = S.ncard.choose 2 + 1 := by
      have hcard : F.card = S.ncard := by
        rw [← Set.ncard_coe_finset F, hS.coe_toFinset]
      rw [hcard]

/-- Any $4$-element subset $S \subseteq \mathbb{Z}$ has at most $7$ nonnegative differences. -/
theorem ncard_diffSet_le_seven_of_ncard_eq_four {S : Set ℤ} (hS : S.ncard = 4) :
    (diffSet S).ncard ≤ 7 := by
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hle := ncard_diffSet_le_choose_add_one hfin
  rw [hS] at hle
  have hval : Nat.choose 4 2 + 1 = 7 := by decide
  omega

/-- Computation of $\mathrm{diff}(\{0, 1, 3\}) = \{0, 1, 2, 3\}$. -/
theorem diffSet_zero_one_three : diffSet ({0, 1, 3} : Set ℤ) = {0, 1, 2, 3} := by
  ext d
  simp only [mem_diffSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hts, rfl⟩
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨1, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨3, by simp, 1, by simp, by omega, by omega⟩
    · exact ⟨3, by simp, 0, by simp, by omega, by omega⟩

/-- Computation of $\mathrm{diff}(\{0, 2, 7\}) = \{0, 2, 5, 7\}$. -/
theorem diffSet_zero_two_seven : diffSet ({0, 2, 7} : Set ℤ) = {0, 2, 5, 7} := by
  ext d
  simp only [mem_diffSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hts, rfl⟩
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨2, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨7, by simp, 2, by simp, by omega, by omega⟩
    · exact ⟨7, by simp, 0, by simp, by omega, by omega⟩

/-- Computation of $\mathrm{diff}(\{0, 1, 4, 6\}) = \{0, 1, 2, 3, 4, 5, 6\}$. -/
theorem diffSet_zero_one_four_six :
    diffSet ({0, 1, 4, 6} : Set ℤ) = {0, 1, 2, 3, 4, 5, 6} := by
  ext d
  simp only [mem_diffSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hts, rfl⟩
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨1, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨6, by simp, 4, by simp, by omega, by omega⟩
    · exact ⟨4, by simp, 1, by simp, by omega, by omega⟩
    · exact ⟨4, by simp, 0, by simp, by omega, by omega⟩
    · exact ⟨6, by simp, 1, by simp, by omega, by omega⟩
    · exact ⟨6, by simp, 0, by simp, by omega, by omega⟩

end DiffSetExamples

/-! ### Difference-set characterization of packings (Proposition `\label{diff}`) -/

section PackingCharacterization

/-- A subset $A \subseteq \mathbb{Z}$ is $S$-packing if and only if
$b - a \notin \mathrm{diff}(S)$ for all $a, b \in A$ with $a < b$. -/
theorem isPacking_iff_diffSet (S A : Set ℤ) :
    IsPacking S A ↔ ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∉ diffSet S := by
  constructor
  · intro hA a ha b hb hab hdiff
    obtain ⟨s, hs, t, ht, _, hst⟩ := mem_diffSet.mp hdiff
    have hdisj := hA.disjoint ha hb (by omega)
    have hmem1 : s + a ∈ S + {a} := Set.add_mem_add hs (Set.mem_singleton a)
    have hmem2 : t + b ∈ S + {b} := Set.add_mem_add ht (Set.mem_singleton b)
    have heq : s + a = t + b := by omega
    rw [heq] at hmem1
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  · intro h
    rw [isPacking_iff]
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_add] at hx₁ hx₂
    obtain ⟨s₁, hs₁, y₁, hy₁, rfl⟩ := hx₁
    obtain ⟨s₂, hs₂, y₂, hy₂, heq⟩ := hx₂
    rw [Set.mem_singleton_iff] at hy₁ hy₂
    rw [hy₁, hy₂] at *
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : a₂ - a₁ ∈ diffSet S :=
        mem_diffSet.mpr ⟨s₁, hs₁, s₂, hs₂, by omega, by omega⟩
      exact h a₁ ha₁ a₂ ha₂ hlt hmem
    · have hmem : a₁ - a₂ ∈ diffSet S :=
        mem_diffSet.mpr ⟨s₂, hs₂, s₁, hs₁, by omega, by omega⟩
      exact h a₂ ha₂ a₁ ha₁ hlt hmem

/-- The set $7\mathbb{Z}$ is $\{0, 1, 4, 6\}$-packing. -/
theorem isPacking_zero_one_four_six_seven_multiples :
    IsPacking ({0, 1, 4, 6} : Set ℤ) {x : ℤ | ∃ n : ℤ, 7 * n = x} := by
  rw [isPacking_iff_diffSet]
  rintro a ⟨n, rfl⟩ b ⟨m, rfl⟩ hab hdiff
  rw [diffSet_zero_one_four_six] at hdiff
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff
  rcases hdiff with h | h | h | h | h | h | h <;> omega

end PackingCharacterization

/-! ### General upper bound and Corollary `\label{upperbound}` -/

section GeneralUpperBound

/-- If $\{0, \dots, n\} \subseteq \mathrm{diff}(S)$ for an integer $n \ge 0$, then
$d_p(S) \le 1 / (n + 1)$. -/
theorem packingDensity_le_of_Icc_subset_diffSet {S : Set ℤ} {n : ℤ} (hn : 0 ≤ n)
    (hsub : Set.Icc (0 : ℤ) n ⊆ diffSet S) :
    packingDensity S ≤ 1 / ((n : ℝ) + 1) := by
  classical
  refine packingDensity_le_iff.mpr fun A hA ↦ ?_
  let d : ℕ := n.toNat + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have hd_int : (d : ℤ) = n + 1 := by
    dsimp [d]
    omega
  have hd_real : (d : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hd_int
  have hpack := (isPacking_iff_diffSet S A).mp hA
  let I : ℤ → Set ℤ := fun t ↦ Set.Ico (t * (n + 1)) ((t + 1) * (n + 1))
  have hblock : ∀ t : ℤ, (A ∩ I t).ncard ≤ 1 := by
    intro t
    have hfin : (A ∩ I t).Finite := (Set.finite_Ico _ _).subset Set.inter_subset_right
    refine (Set.ncard_le_one_iff hfin).mpr ?_
    intro a b ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exfalso
      have hdiff : b - a ∈ diffSet S := hsub ⟨by omega, by
        have ha' : t * (n + 1) ≤ a := ha.2.1
        have hb' : b < (t + 1) * (n + 1) := hb.2.2
        nlinarith⟩
      exact hpack a ha.1 b hb.1 hab hdiff
    · rfl
    · exfalso
      have hdiff : a - b ∈ diffSet S := hsub ⟨by omega, by
        have hb' : t * (n + 1) ≤ b := hb.2.1
        have ha' : a < (t + 1) * (n + 1) := ha.2.2
        nlinarith⟩
      exact hpack b hb.1 a ha.1 hba hdiff
  have hratio_le : ∀ m : ℕ,
      symmIntervalRatio A m ≤ (1 : ℝ) / (d : ℝ) + 2 / (2 * (m : ℝ) + 1) := by
    intro m
    let k : ℕ := m / d + 1
    have hm_lt : m < k * d := by
      have hmod := Nat.mod_lt m hd_pos
      have hdiv := Nat.div_add_mod m d
      dsimp [k]
      nlinarith
    let B : Finset ℤ := (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (· ∈ A)
    let Bt : ℤ → Finset ℤ := fun t ↦
      (Finset.Ico (t * (n + 1)) ((t + 1) * (n + 1))).filter (· ∈ A)
    have hB_sub : B ⊆ (Finset.Ico (-(k : ℤ)) (k : ℤ)).biUnion Bt := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hxm1, hxm2⟩, hxA⟩
      let t : ℤ := x / (n + 1)
      have hn1_pos : (0 : ℤ) < n + 1 := by omega
      have hrem_nn : 0 ≤ x % (n + 1) := Int.emod_nonneg x hn1_pos.ne'
      have hrem_lt : x % (n + 1) < n + 1 := Int.emod_lt_of_pos x hn1_pos
      have hdiv_eq : (n + 1) * t + x % (n + 1) = x := Int.mul_ediv_add_emod x (n + 1)
      have hxI : t * (n + 1) ≤ x ∧ x < (t + 1) * (n + 1) := by
        constructor <;> nlinarith
      have hmk : (m : ℤ) < (k : ℤ) * (n + 1) := by
        rw [← hd_int]
        exact_mod_cast hm_lt
      have ht_lo : -(k : ℤ) ≤ t := by nlinarith
      have ht_hi : t < (k : ℤ) := by nlinarith
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_Ico.mpr ⟨ht_lo, ht_hi⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hxI, hxA⟩
    have hBt_card : ∀ t : ℤ, (Bt t).card ≤ 1 := by
      intro t
      have hcoe : ((Bt t : Finset ℤ) : Set ℤ) = A ∩ I t := by
        ext x
        dsimp only [Bt, I]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Set.mem_inter_iff,
          Set.mem_Ico]
        tauto
      rw [← Set.ncard_coe_finset (Bt t), hcoe]
      exact hblock t
    have hB_card : B.card ≤ 2 * (m / d) + 2 := by
      calc B.card
          ≤ ((Finset.Ico (-(k : ℤ)) (k : ℤ)).biUnion Bt).card := Finset.card_le_card hB_sub
        _ ≤ ∑ t ∈ Finset.Ico (-(k : ℤ)) (k : ℤ), (Bt t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Ico (-(k : ℤ)) (k : ℤ), 1 :=
            Finset.sum_le_sum fun t _ ↦ hBt_card t
        _ = (Finset.Ico (-(k : ℤ)) (k : ℤ)).card := by simp
        _ = 2 * k := by
            rw [Int.card_Ico]
            omega
        _ = 2 * (m / d) + 2 := by dsimp [k]; omega
    have hB_coe : (B : Set ℤ) = A ∩ Set.Icc (-(m : ℤ)) (m : ℤ) := by
      ext x
      dsimp only [B]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
        Set.mem_Icc]
      tauto
    have hncard_le : (A ∩ Set.Icc (-(m : ℤ)) (m : ℤ)).ncard ≤ 2 * (m / d) + 2 := by
      rw [← hB_coe, Set.ncard_coe_finset]
      exact hB_card
    have hm_div : (d : ℝ) * ((m / d : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.mul_div_le m d
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hm_den_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hnum_le : ((A ∩ Set.Icc (-(m : ℤ)) (m : ℤ)).ncard : ℝ) ≤
        (2 * (m : ℝ) + 1) / (d : ℝ) + 2 := by
      have h1 : ((A ∩ Set.Icc (-(m : ℤ)) (m : ℤ)).ncard : ℝ) ≤
          2 * ((m / d : ℕ) : ℝ) + 2 := by exact_mod_cast hncard_le
      have h2 : 2 * ((m / d : ℕ) : ℝ) ≤ (2 * (m : ℝ) + 1) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos_real]
        linarith
      linarith
    rw [symmIntervalRatio_def]
    calc ((A ∩ Set.Icc (-(m : ℤ)) (m : ℤ)).ncard : ℝ) / (2 * (m : ℝ) + 1)
        ≤ ((2 * (m : ℝ) + 1) / (d : ℝ) + 2) / (2 * (m : ℝ) + 1) :=
          div_le_div_of_nonneg_right hnum_le hm_den_pos.le
      _ = (1 : ℝ) / (d : ℝ) + 2 / (2 * (m : ℝ) + 1) := by
          field_simp
  let u : ℕ → ℝ := fun m ↦ (1 : ℝ) / (d : ℝ) + 2 / (2 * (m : ℝ) + 1)
  have htend0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (2 * (m : ℝ) + 1)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)) ?_ ?_
    · exact Filter.Eventually.of_forall fun m ↦ by positivity
    · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      exact div_le_div_of_nonneg_left (by norm_num) hm_pos (by linarith)
  have htend : Tendsto u atTop (nhds ((1 : ℝ) / (d : ℝ))) := by
    simpa [u] using tendsto_const_nhds.add htend0
  rw [← hd_real]
  exact upperDensity_le_of_eventually_le (Filter.Eventually.of_forall hratio_le)
    htend.limsup_eq.le htend.isBoundedUnder_le

/-- Counterexample showing that the nonnegativity hypothesis $0 \le n$ in the interval
upper bound cannot be omitted: for $n = -2$ and $S = \{0\}$, $\{0, \dots, -2\} = \emptyset
\subseteq \mathrm{diff}(\{0\})$ while $d_p(\{0\}) = 1 \not\le 1 / (-2 + 1) = -1$. -/
theorem not_basis_of_neg_two :
    Set.Icc (0 : ℤ) (-2) ⊆ diffSet ({0} : Set ℤ) ∧
      ¬ (packingDensity ({0} : Set ℤ) ≤ 1 / ((-2 : ℝ) + 1)) := by
  refine ⟨fun x hx ↦ False.elim (by rw [Set.mem_Icc] at hx; omega), ?_⟩
  rw [packingDensity_singleton_zero]
  norm_num

/-- General counterexample showing that $0 \le n$ cannot be omitted for any subset
$S \subseteq \mathbb{Z}$ and any $n \le -2$: $\{0, \dots, n\} = \emptyset \subseteq
\mathrm{diff}(S)$ while $1 / (n + 1) < 0 \le d_p(S)$. -/
theorem not_basis_of_le_neg_two (S : Set ℤ) {n : ℤ} (hn : n ≤ -2) :
    Set.Icc (0 : ℤ) n ⊆ diffSet S ∧ ¬ (packingDensity S ≤ 1 / ((n : ℝ) + 1)) := by
  refine ⟨fun x hx ↦ False.elim (by rw [Set.mem_Icc] at hx; omega), ?_⟩
  have hneg : (n : ℝ) + 1 < 0 := by exact_mod_cast show n + 1 < 0 by omega
  have hdiv : 1 / ((n : ℝ) + 1) < 0 := div_neg_of_pos_of_neg one_pos hneg
  have hnn : 0 ≤ packingDensity S := packingDensity_nonneg S
  linarith

/-- Upper bound $d_p(\{0, 1, 4, 6\}) \le 1 / 7$. -/
theorem packingDensity_zero_one_four_six_le :
    packingDensity ({0, 1, 4, 6} : Set ℤ) ≤ 1 / 7 := by
  have hsub : Set.Icc (0 : ℤ) 6 ⊆ diffSet ({0, 1, 4, 6} : Set ℤ) := by
    intro d hd
    rw [Set.mem_Icc] at hd
    rw [diffSet_zero_one_four_six]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hle := packingDensity_le_of_Icc_subset_diffSet (S := {0, 1, 4, 6}) (n := 6)
    (by omega) hsub
  norm_num at hle
  exact hle

end GeneralUpperBound

end Papers.arxiv_2501_01571
