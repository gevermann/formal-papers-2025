module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Dobrynin, Aleksey N. Glebov, and
   H. Golmohammadi, "On restrained coalitions in graphs: bounds and exact values",
   arXiv:2512.11440 (v1), https://arxiv.org/abs/2512.11440v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_11440/README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Papers.arxiv_2512_11440.CyclesSmall
import Papers.arxiv_2512_11440.UpperBounds
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Restrained Coalition Numbers of Cycles (`arXiv:2512.11440v1`, Section 4)

Lean 4 formalization of Section 4 of Andrey A. Dobrynin, Aleksey N. Glebov, and H. Golmohammadi,
*On restrained coalitions in graphs: bounds and exact values* (`arXiv:2512.11440v1`), establishing
the general upper bound $RC(C_n) \le 6$ for $n \ge 3$, explicit 6-part RD-partition constructions
for $n = 3q$ ($q \ge 3$), $n = 3q + 1$ ($q \ge 4$), and $n = 3q + 2$ ($q \ge 4$), the exact value
$RC(C_n) = 6$ for $n \in \{9, 10\}$ and $n \ge 12$, and the complete classification of
$RC(C_n)$ for all cycles $C_n$ ($n \ge 3$).

## Main declarations

- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_le_six`
- `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_three_mul`
- `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_one`
- `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_two`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_eq_six`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_eq`

## Source correspondence

Corresponds to Section 4 of `Restrained_coalition.tex`
(`arXiv:2512.11440v1`):
- Upper bound $RC(C_n) \le 6$ (lines 456–457):
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_le_six`.
- `\label{Fig8}` (lines 512–517) and `\label{Fig9}` (lines 521–526):
  `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_three_mul`,
  `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_one`,
  `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_two`.
- `\label{HE}` (lines 461–490):
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_eq_six`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

section Helpers

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : Fin n) :
    (v + 1).val = if v.val + 1 < n then v.val + 1 else 0 := by
  have hv : v.val < n := v.isLt
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlast : v.val + 1 = n := by omega
    rw [hlast, Nat.mod_self]

private lemma fin_val_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : Fin n) :
    (v - 1).val = if 0 < v.val then v.val - 1 else n - 1 := by
  have heq : ∀ w : Fin n, w + 1 = v → w.val = if 0 < v.val then v.val - 1 else n - 1 := by
    intro w hw
    have hval := congrArg Fin.val hw
    rw [fin_val_add_one hn w] at hval
    have hw_lt : w.val < n := w.isLt
    have hv_lt : v.val < n := v.isLt
    split_ifs at hval ⊢ <;> omega
  exact heq (v - 1) (sub_add_cancel v 1)

private lemma fin_val_add_one_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n}
    (hv : v.val + 1 < n) : (v + 1).val = v.val + 1 := by
  rw [fin_val_add_one hn v, ite_eq_left_iff]; intro h; exact absurd hv h

private lemma fin_val_add_one_last {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n}
    (hv : v.val + 1 = n) : (v + 1).val = 0 := by
  rw [fin_val_add_one hn v, ite_eq_right_iff]; intro h; omega

private lemma fin_val_sub_one_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n}
    (hv : 0 < v.val) : (v - 1).val = v.val - 1 := by
  rw [fin_val_sub_one hn v, ite_eq_left_iff]; intro h; exact absurd hv h

private lemma fin_val_sub_one_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n}
    (hv : v.val = 0) : (v - 1).val = n - 1 := by
  rw [fin_val_sub_one hn v, ite_eq_right_iff]; intro h; omega

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj v (v - 1) := by
  have hadj := TauCeti.cycleGraph_adj_add_one hn (v - 1)
  rw [sub_add_cancel] at hadj
  exact hadj.symm

private lemma cycleGraph_adj_iff_sub_or_add {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v w : Fin n) :
    (cycleGraph n).Adj v w ↔ w = v - 1 ∨ w = v + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (eq_sub_iff_add_eq.mpr rfl)
  · rcases h with rfl | rfl
    · exact cycleGraph_adj_sub_one hn v
    · exact TauCeti.cycleGraph_adj_add_one hn v

private def colorPart {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ c v = j

private lemma mem_coe_colorPart {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) (v : Fin n) :
    v ∈ ((colorPart c j : Finset (Fin n)) : Set (Fin n)) ↔ c v = j := by
  simp [colorPart]

private lemma le_restrainedCoalitionNumber_of_coloring {n k : ℕ} (c : Fin n → Fin k)
    (p : Fin k → Fin k)
    (hsurj : ∀ j : Fin k, ∃ v : Fin n, c v = j)
    (hcoal : ∀ j : Fin k, (cycleGraph n).IsRDCoalition
      ((colorPart c j : Finset (Fin n)) : Set (Fin n))
      ((colorPart c (p j) : Finset (Fin n)) : Set (Fin n))) :
    k ≤ (cycleGraph n).restrainedCoalitionNumber := by
  let parts : Finset (Finset (Fin n)) := Finset.univ.image (colorPart c)
  have hinj : Function.Injective (colorPart c) := by
    intro j₁ j₂ heq
    obtain ⟨v, hv⟩ := hsurj j₁
    have hv1 : v ∈ colorPart c j₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hv2 : v ∈ colorPart c j₂ := heq ▸ hv1
    exact hv.symm.trans (Finset.mem_filter.mp hv2).2
  let π : Finpartition (Finset.univ : Finset (Fin n)) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
      (fun v _ ↦ ⟨colorPart c (c v),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩,
        by
          rintro t ⟨ht, hvt⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
          have hcj : c v = j := (Finset.mem_filter.mp hvt).2
          rw [hcj]⟩)
      (by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        obtain ⟨v, hv⟩ := hsurj j
        exact Finset.notMem_empty v (hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
  have hpart : (cycleGraph n).IsRDPartition π := by
    rw [isRDPartition_iff]
    refine ⟨fun A hA _ ↦ ?_, fun A hA hArd ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨colorPart c (p j), Finset.mem_image_of_mem _ (Finset.mem_univ _), hcoal j⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      exact absurd hArd (hcoal j).not_isRestrainedDominatingSet_left
  have hcard : π.parts.card = k := by
    change parts.card = k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_restrainedCoalitionNumber_of_isRDPartition hpart

private lemma not_isRestrainedDominatingSet_colorPart_of_witness {n k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (c : Fin n → Fin k) (j : Fin k) (u : Fin n)
    (hu : c u ≠ j) (hum : c (u - 1) ≠ j) (hup : c (u + 1) ≠ j) :
    ¬ (cycleGraph n).IsRestrainedDominatingSet
      ((colorPart c j : Finset (Fin n)) : Set (Fin n)) := by
  intro hrd
  have hdom := hrd.isDominatingSet
  rw [isDominatingSet_iff] at hdom
  obtain ⟨w, hw, hadj⟩ := hdom u (fun h ↦ hu ((mem_coe_colorPart c j u).mp h))
  rw [mem_coe_colorPart] at hw
  rcases (cycleGraph_adj_iff_sub_or_add hn u w).mp hadj with rfl | rfl
  · exact hum hw
  · exact hup hw

private lemma isRestrainedDominatingSet_colorPart_union_of_pred {n k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (c : Fin n → Fin k) (j j' : Fin k) (P : ℕ → Prop)
    (hequiv : ∀ v : Fin n, (c v = j ∨ c v = j') ↔ P v.val)
    (hP : ∀ v : Fin n, ¬ P v.val →
      (P (v - 1).val ∧ ¬ P (v + 1).val) ∨ (P (v + 1).val ∧ ¬ P (v - 1).val)) :
    (cycleGraph n).IsRestrainedDominatingSet
      (((colorPart c j : Finset (Fin n)) : Set (Fin n)) ∪
        ((colorPart c j' : Finset (Fin n)) : Set (Fin n))) := by
  rw [isRestrainedDominatingSet_iff, isDominatingSet_iff]
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [Set.mem_union, mem_coe_colorPart, not_or] at hv
    have hnv : ¬ P v.val := fun h ↦ ((hequiv v).mpr h).elim hv.1 hv.2
    rcases hP v hnv with ⟨hm, _⟩ | ⟨hp, _⟩
    · refine ⟨v - 1, ?_, cycleGraph_adj_sub_one hn v⟩
      exact ((hequiv (v - 1)).mpr hm).imp
        (fun h ↦ (mem_coe_colorPart c j _).mpr h) (fun h ↦ (mem_coe_colorPart c j' _).mpr h)
    · refine ⟨v + 1, ?_, TauCeti.cycleGraph_adj_add_one hn v⟩
      exact ((hequiv (v + 1)).mpr hp).imp
        (fun h ↦ (mem_coe_colorPart c j _).mpr h) (fun h ↦ (mem_coe_colorPart c j' _).mpr h)
  · simp only [Set.mem_union, mem_coe_colorPart, not_or] at hv
    have hnv : ¬ P v.val := fun h ↦ ((hequiv v).mpr h).elim hv.1 hv.2
    rcases hP v hnv with ⟨_, hp⟩ | ⟨_, hm⟩
    · refine ⟨v + 1, ?_, TauCeti.cycleGraph_adj_add_one hn v⟩
      simp only [Set.mem_union, mem_coe_colorPart, not_or]
      exact ⟨fun h ↦ hp ((hequiv (v + 1)).mp (Or.inl h)),
        fun h ↦ hp ((hequiv (v + 1)).mp (Or.inr h))⟩
    · refine ⟨v - 1, ?_, cycleGraph_adj_sub_one hn v⟩
      simp only [Set.mem_union, mem_coe_colorPart, not_or]
      exact ⟨fun h ↦ hm ((hequiv (v - 1)).mp (Or.inl h)),
        fun h ↦ hm ((hequiv (v - 1)).mp (Or.inr h))⟩

private lemma isRDCoalition_colorPart_of_pred {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (c : Fin n → Fin k) (j j' : Fin k) (hne : j ≠ j')
    (hndom : ∀ i : Fin k, ¬ (cycleGraph n).IsRestrainedDominatingSet
      ((colorPart c i : Finset (Fin n)) : Set (Fin n)))
    (P : ℕ → Prop)
    (hequiv : ∀ v : Fin n, (c v = j ∨ c v = j') ↔ P v.val)
    (hP : ∀ v : Fin n, ¬ P v.val →
      (P (v - 1).val ∧ ¬ P (v + 1).val) ∨ (P (v + 1).val ∧ ¬ P (v - 1).val)) :
    (cycleGraph n).IsRDCoalition
      ((colorPart c j : Finset (Fin n)) : Set (Fin n))
      ((colorPart c j' : Finset (Fin n)) : Set (Fin n)) := by
  rw [isRDCoalition_iff]
  have hdisj : Disjoint ((colorPart c j : Finset (Fin n)) : Set (Fin n))
      ((colorPart c j' : Finset (Fin n)) : Set (Fin n)) :=
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne (((mem_coe_colorPart c j v).mp hv₁).symm.trans ((mem_coe_colorPart c j' v).mp hv₂))
  exact ⟨hdisj, hndom j, hndom j',
    isRestrainedDominatingSet_colorPart_union_of_pred hn c j j' P hequiv hP⟩

private lemma not_rd_of_color_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) (c : Fin n → Fin 6)
    (k : ℕ) (hk : k < n) (j₀ : Fin 6)
    (hw : ∀ w : Fin n, w.val = k ∨ w.val = (if 0 < k then k - 1 else n - 1) ∨
      w.val = (if k + 1 < n then k + 1 else 0) → c w ≠ j₀) :
    ¬ (cycleGraph n).IsRestrainedDominatingSet
      ((colorPart c j₀ : Finset (Fin n)) : Set (Fin n)) := by
  refine not_isRestrainedDominatingSet_colorPart_of_witness hn c j₀ ⟨k, hk⟩
    (hw _ (Or.inl rfl)) ?_ ?_
  · refine hw _ (Or.inr (Or.inl ?_))
    rw [fin_val_sub_one (by omega) ⟨k, hk⟩]
  · refine hw _ (Or.inr (Or.inr ?_))
    rw [fin_val_add_one (by omega) ⟨k, hk⟩]

end Helpers

/-! ### 1. General Upper Bound for Cycles -/

/-- Every cycle $C_n$ ($n \ge 3$) has restrained coalition number at most `6`. -/
theorem restrainedCoalitionNumber_cycleGraph_le_six {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).restrainedCoalitionNumber ≤ 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hcard : 2 ≤ Fintype.card (Fin (m + 3)) := by simp
  have hΔ : (cycleGraph (m + 3)).maxDegree ≤ 2 :=
    (cycleGraph (m + 3)).maxDegree_le_of_forall_degree_le 2 fun v ↦
      (cycleGraph_degree_three_le (n := m) (v := v)).le
  exact (restrainedCoalitionNumber_le_coalitionNumber (cycleGraph (m + 3)) hcard).trans
    (coalitionNumber_le_six_of_maxDegree_le_two hΔ)

/-! ### 2. General 6-Part RD-Partition Constructions -/

section GeneralConstructions

private def colorThreeMul (q : ℕ) (v : Fin (3 * q)) : Fin 6 :=
  if h : 3 ≤ v.val ∧ v.val ≤ 5 then ⟨v.val, by omega⟩
  else ⟨v.val % 3, by omega⟩

private lemma colorThreeMul_pair_iff (q : ℕ) (i : Fin 3) (v : Fin (3 * q)) :
    (colorThreeMul q v = ⟨i.val, by omega⟩ ∨ colorThreeMul q v = ⟨i.val + 3, by omega⟩) ↔
      v.val % 3 = i.val := by
  dsimp only [colorThreeMul]
  split_ifs with h <;> simp only [Fin.ext_iff] <;> omega

private lemma colorThreeMul_not_rd {q : ℕ} (hq : 3 ≤ q) (j : Fin 6) :
    ¬ (cycleGraph (3 * q)).IsRestrainedDominatingSet
      ((colorPart (colorThreeMul q) j : Finset (Fin (3 * q))) : Set (Fin (3 * q))) := by
  have hn : 3 ≤ 3 * q := by omega
  have : NeZero (3 * q) := ⟨by omega⟩
  have hstep : ∀ (k : ℕ) (hk : k < 3 * q) (j₀ : Fin 6),
      (∀ m : ℕ, m = k ∨ m = (if 0 < k then k - 1 else 3 * q - 1) ∨
        m = (if k + 1 < 3 * q then k + 1 else 0) →
        (if 3 ≤ m ∧ m ≤ 5 then m else m % 3) ≠ j₀.val) →
      ¬ (cycleGraph (3 * q)).IsRestrainedDominatingSet
        ((colorPart (colorThreeMul q) j₀ : Finset (Fin (3 * q))) : Set (Fin (3 * q))) := by
    intro k hk j₀ hm
    refine not_rd_of_color_step hn (colorThreeMul q) k hk j₀ fun w hw heq ↦ ?_
    apply hm w.val hw
    have hval := congrArg Fin.val heq
    dsimp only [colorThreeMul] at hval
    split_ifs at hval <;> simpa [*] using hval
  fin_cases j
  · exact hstep 3 (by omega) 0 fun m hm ↦ by split_ifs at hm ⊢ <;> omega
  · exact hstep 4 (by omega) 1 fun m hm ↦ by split_ifs at hm ⊢ <;> omega
  · exact hstep 5 (by omega) 2 fun m hm ↦ by split_ifs at hm ⊢ <;> omega
  · exact hstep 0 (by omega) 3 fun m hm ↦ by split_ifs at hm ⊢ <;> omega
  · exact hstep 1 (by omega) 4 fun m hm ↦ by split_ifs at hm ⊢ <;> omega
  · exact hstep 2 (by omega) 5 fun m hm ↦ by split_ifs at hm ⊢ <;> omega

/-- For `3 ≤ q`, the cycle $C_{3q}$ admits a 6-part RD-partition consisting of the singletons
`{3}`, `{4}`, `{5}` and the residue-class complements `{v | v % 3 = i ∧ v ≠ i + 3}`, paired
via `0 ↔ 3`, `1 ↔ 4`, `2 ↔ 5`. -/
theorem six_le_restrainedCoalitionNumber_cycleGraph_three_mul {q : ℕ} (hq : 3 ≤ q) :
    6 ≤ (cycleGraph (3 * q)).restrainedCoalitionNumber := by
  have hn : 3 ≤ 3 * q := by omega
  have : NeZero (3 * q) := ⟨by omega⟩
  let p : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
  refine le_restrainedCoalitionNumber_of_coloring (colorThreeMul q) p ?_ ?_
  · intro j
    fin_cases j
    · exact ⟨⟨0, by omega⟩, by simp [colorThreeMul]⟩
    · exact ⟨⟨1, by omega⟩, by simp [colorThreeMul]⟩
    · exact ⟨⟨2, by omega⟩, by simp [colorThreeMul]⟩
    · exact ⟨⟨3, by omega⟩, by simp [colorThreeMul]⟩
    · exact ⟨⟨4, by omega⟩, by simp [colorThreeMul]⟩
    · exact ⟨⟨5, by omega⟩, by simp [colorThreeMul]⟩
  · have hpair : ∀ i : Fin 3, (cycleGraph (3 * q)).IsRDCoalition
        ((colorPart (colorThreeMul q) ⟨i.val, by omega⟩ : Finset (Fin (3 * q))) :
          Set (Fin (3 * q)))
        ((colorPart (colorThreeMul q) ⟨i.val + 3, by omega⟩ : Finset (Fin (3 * q))) :
          Set (Fin (3 * q))) := by
      intro i
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMul q) ⟨i.val, by omega⟩
        ⟨i.val + 3, by omega⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
        (colorThreeMul_not_rd hq) (fun m ↦ m % 3 = i.val)
        (colorThreeMul_pair_iff q i) fun v hv ↦ ?_
      have hv_lt : v.val < 3 * q := v.isLt
      have hi : i.val < 3 := i.isLt
      rw [fin_val_add_one (by omega) v, fin_val_sub_one (by omega) v]
      split_ifs <;> omega
    intro j
    fin_cases j
    · exact hpair 0
    · exact hpair 1
    · exact hpair 2
    · exact (hpair 0).symm
    · exact (hpair 1).symm
    · exact (hpair 2).symm

private def colorThreeMulAddOne (q : ℕ) (v : Fin (3 * q + 1)) : Fin 6 :=
  if v.val = 0 then 0
  else if v.val = 2 then 1
  else if v.val = 1 ∨ v.val = 4 ∨ v.val = 3 * q - 1 then 2
  else if v.val % 3 = 0 then 3
  else if v.val % 3 = 2 then 4
  else 5

private lemma colorThreeMulAddOne_not_rd {q : ℕ} (hq : 4 ≤ q) (j : Fin 6) :
    ¬ (cycleGraph (3 * q + 1)).IsRestrainedDominatingSet
      ((colorPart (colorThreeMulAddOne q) j : Finset (Fin (3 * q + 1))) :
        Set (Fin (3 * q + 1))) := by
  have hn : 3 ≤ 3 * q + 1 := by omega
  have : NeZero (3 * q + 1) := ⟨by omega⟩
  fin_cases j
  · refine not_rd_of_color_step hn (colorThreeMulAddOne q) 2 (by omega) 0 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddOne]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddOne q) 0 (by omega) 1 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddOne]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddOne q) 6 (by omega) 2 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddOne]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddOne q) 1 (by omega) 3 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddOne]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddOne q) 1 (by omega) 4 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddOne]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddOne q) 1 (by omega) 5 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddOne]; split_ifs at * <;> (first | decide | (exfalso; omega))

/-- For `4 ≤ q`, the cycle $C_{3q+1}$ admits a 6-part RD-partition with parts
`P₀ = {0}`, `P₁ = {2}`, `P₂ = {1, 4, 3q - 1}`, `P₃ = {v | 3 ≤ v ∧ v % 3 = 0}`,
`P₄ = {v | 5 ≤ v ∧ v ≤ 3q - 4 ∧ v % 3 = 2}`, `P₅ = {v | 7 ≤ v ∧ v ≤ 3q - 2 ∧ v % 3 = 1}`,
paired via `![3, 3, 4, 0, 2, 2]`. -/
theorem six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_one {q : ℕ} (hq : 4 ≤ q) :
    6 ≤ (cycleGraph (3 * q + 1)).restrainedCoalitionNumber := by
  have hn : 3 ≤ 3 * q + 1 := by omega
  have : NeZero (3 * q + 1) := ⟨by omega⟩
  let p : Fin 6 → Fin 6 := ![3, 3, 4, 0, 2, 2]
  refine le_restrainedCoalitionNumber_of_coloring (colorThreeMulAddOne q) p ?_ ?_
  · intro j
    fin_cases j
    · exact ⟨⟨0, by omega⟩, by simp [colorThreeMulAddOne]⟩
    · exact ⟨⟨2, by omega⟩, by simp [colorThreeMulAddOne]⟩
    · exact ⟨⟨1, by omega⟩, by simp [colorThreeMulAddOne]⟩
    · exact ⟨⟨3, by omega⟩, by simp [colorThreeMulAddOne]; omega⟩
    · exact ⟨⟨5, by omega⟩, by simp [colorThreeMulAddOne]; omega⟩
    · exact ⟨⟨7, by omega⟩, by simp [colorThreeMulAddOne]; omega⟩
  · have h03 : (cycleGraph (3 * q + 1)).IsRDCoalition
        ((colorPart (colorThreeMulAddOne q) 0 : Finset (Fin (3 * q + 1))) : Set (Fin (3 * q + 1)))
        ((colorPart (colorThreeMulAddOne q) 3 : Finset (Fin (3 * q + 1))) :
          Set (Fin (3 * q + 1))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddOne q) 0 3 (by decide)
        (colorThreeMulAddOne_not_rd hq) (fun m ↦ m % 3 = 0) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        dsimp only [colorThreeMulAddOne]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        rw [fin_val_add_one (by omega) v, fin_val_sub_one (by omega) v]
        split_ifs <;> omega
    have h13 : (cycleGraph (3 * q + 1)).IsRDCoalition
        ((colorPart (colorThreeMulAddOne q) 1 : Finset (Fin (3 * q + 1))) : Set (Fin (3 * q + 1)))
        ((colorPart (colorThreeMulAddOne q) 3 : Finset (Fin (3 * q + 1))) :
          Set (Fin (3 * q + 1))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddOne q) 1 3 (by decide)
        (colorThreeMulAddOne_not_rd hq) (fun m ↦ m = 2 ∨ (3 ≤ m ∧ m % 3 = 0)) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        dsimp only [colorThreeMulAddOne]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        rw [fin_val_add_one (by omega) v, fin_val_sub_one (by omega) v]
        split_ifs <;> omega
    have h24 : (cycleGraph (3 * q + 1)).IsRDCoalition
        ((colorPart (colorThreeMulAddOne q) 2 : Finset (Fin (3 * q + 1))) : Set (Fin (3 * q + 1)))
        ((colorPart (colorThreeMulAddOne q) 4 : Finset (Fin (3 * q + 1))) :
          Set (Fin (3 * q + 1))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddOne q) 2 4 (by decide)
        (colorThreeMulAddOne_not_rd hq)
        (fun m ↦ m = 1 ∨ m = 4 ∨ (5 ≤ m ∧ m ≤ 3 * q - 1 ∧ m % 3 = 2)) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        dsimp only [colorThreeMulAddOne]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        rcases (by omega :
            v.val = 0 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 3 * q ∨
            (6 ≤ v.val ∧ v.val ≤ 3 * q - 3 ∧ v.val % 3 = 0) ∨
            (7 ≤ v.val ∧ v.val ≤ 3 * q - 2 ∧ v.val % 3 = 1)) with
            h0 | h2 | h3 | h3q | hmod0 | hmod1
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_zero (by omega) h0]
          exact ⟨Or.inl (by omega), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inl (by omega), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_last (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), by omega⟩
    have h25 : (cycleGraph (3 * q + 1)).IsRDCoalition
        ((colorPart (colorThreeMulAddOne q) 2 : Finset (Fin (3 * q + 1))) : Set (Fin (3 * q + 1)))
        ((colorPart (colorThreeMulAddOne q) 5 : Finset (Fin (3 * q + 1))) :
          Set (Fin (3 * q + 1))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddOne q) 2 5 (by decide)
        (colorThreeMulAddOne_not_rd hq)
        (fun m ↦ m = 1 ∨ m = 3 * q - 1 ∨ (4 ≤ m ∧ m ≤ 3 * q - 2 ∧ m % 3 = 1)) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        dsimp only [colorThreeMulAddOne]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 1 := v.isLt
        rcases (by omega :
            v.val = 0 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 3 * q ∨
            (6 ≤ v.val ∧ v.val ≤ 3 * q - 3 ∧ v.val % 3 = 0) ∨
            (5 ≤ v.val ∧ v.val ≤ 3 * q - 4 ∧ v.val % 3 = 2)) with
            h0 | h2 | h3 | h3q | hmod0 | hmod2
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_zero (by omega) h0]
          exact ⟨Or.inl (by omega), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inl (by omega), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_last (by omega) (by omega)]
          exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), by omega⟩
    intro j
    fin_cases j
    · exact h03
    · exact h13
    · exact h24
    · exact h03.symm
    · exact h24.symm
    · exact h25.symm

private def colorThreeMulAddTwo (q : ℕ) (v : Fin (3 * q + 2)) : Fin 6 :=
  if v.val = 0 then 0
  else if v.val = 2 then 1
  else if v.val = 1 ∨ v.val = 4 ∨ v.val = 3 * q - 4 ∨ v.val = 3 * q - 1 ∨ v.val = 3 * q then 2
  else if (v.val ≤ 3 * q - 3 ∧ v.val % 3 = 0) ∨ v.val = 3 * q - 2 ∨ v.val = 3 * q + 1 then 3
  else if v.val % 3 = 2 then 4
  else 5

private lemma colorThreeMulAddTwo_not_rd {q : ℕ} (hq : 4 ≤ q) (j : Fin 6) :
    ¬ (cycleGraph (3 * q + 2)).IsRestrainedDominatingSet
      ((colorPart (colorThreeMulAddTwo q) j : Finset (Fin (3 * q + 2))) :
        Set (Fin (3 * q + 2))) := by
  have hn : 3 ≤ 3 * q + 2 := by omega
  have : NeZero (3 * q + 2) := ⟨by omega⟩
  fin_cases j
  · refine not_rd_of_color_step hn (colorThreeMulAddTwo q) 2 (by omega) 0 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddTwo]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddTwo q) 0 (by omega) 1 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddTwo]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddTwo q) 6 (by omega) 2 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddTwo]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddTwo q) 1 (by omega) 3 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddTwo]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddTwo q) 1 (by omega) 4 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddTwo]; split_ifs at * <;> (first | decide | (exfalso; omega))
  · refine not_rd_of_color_step hn (colorThreeMulAddTwo q) 1 (by omega) 5 fun w hw ↦ ?_
    dsimp only [colorThreeMulAddTwo]; split_ifs at * <;> (first | decide | (exfalso; omega))

/-- For `4 ≤ q`, the cycle $C_{3q+2}$ admits a 6-part RD-partition with parts
`Q₀ = {0}`, `Q₁ = {2}`, `Q₂ = {1, 4, 3q - 4, 3q - 1, 3q}`,
`Q₃ = {v | (3 ≤ v ∧ v ≤ 3q - 3 ∧ v % 3 = 0) ∨ v = 3q - 2 ∨ v = 3q + 1}`,
`Q₄ = {v | 5 ≤ v ∧ v ≤ 3q - 7 ∧ v % 3 = 2}`, `Q₅ = {v | 7 ≤ v ∧ v ≤ 3q - 5 ∧ v % 3 = 1}`,
paired via `![3, 3, 4, 0, 2, 2]`. -/
theorem six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_two {q : ℕ} (hq : 4 ≤ q) :
    6 ≤ (cycleGraph (3 * q + 2)).restrainedCoalitionNumber := by
  have hn : 3 ≤ 3 * q + 2 := by omega
  have : NeZero (3 * q + 2) := ⟨by omega⟩
  let p : Fin 6 → Fin 6 := ![3, 3, 4, 0, 2, 2]
  refine le_restrainedCoalitionNumber_of_coloring (colorThreeMulAddTwo q) p ?_ ?_
  · intro j
    fin_cases j
    · exact ⟨⟨0, by omega⟩, by simp [colorThreeMulAddTwo]⟩
    · exact ⟨⟨2, by omega⟩, by simp [colorThreeMulAddTwo]⟩
    · exact ⟨⟨1, by omega⟩, by simp [colorThreeMulAddTwo]⟩
    · exact ⟨⟨3, by omega⟩, by simp [colorThreeMulAddTwo]; split_ifs <;> omega⟩
    · exact ⟨⟨5, by omega⟩, by simp [colorThreeMulAddTwo]; split_ifs <;> omega⟩
    · exact ⟨⟨7, by omega⟩, by simp [colorThreeMulAddTwo]; split_ifs <;> omega⟩
  · have h03 : (cycleGraph (3 * q + 2)).IsRDCoalition
        ((colorPart (colorThreeMulAddTwo q) 0 : Finset (Fin (3 * q + 2))) : Set (Fin (3 * q + 2)))
        ((colorPart (colorThreeMulAddTwo q) 3 : Finset (Fin (3 * q + 2))) :
          Set (Fin (3 * q + 2))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddTwo q) 0 3 (by decide)
        (colorThreeMulAddTwo_not_rd hq)
        (fun m ↦ (m ≤ 3 * q - 3 ∧ m % 3 = 0) ∨ m = 3 * q - 2 ∨ m = 3 * q + 1) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        dsimp only [colorThreeMulAddTwo]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        rw [fin_val_add_one (by omega) v, fin_val_sub_one (by omega) v]
        split_ifs <;> omega
    have h13 : (cycleGraph (3 * q + 2)).IsRDCoalition
        ((colorPart (colorThreeMulAddTwo q) 1 : Finset (Fin (3 * q + 2))) : Set (Fin (3 * q + 2)))
        ((colorPart (colorThreeMulAddTwo q) 3 : Finset (Fin (3 * q + 2))) :
          Set (Fin (3 * q + 2))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddTwo q) 1 3 (by decide)
        (colorThreeMulAddTwo_not_rd hq)
        (fun m ↦ m = 2 ∨ (3 ≤ m ∧ m ≤ 3 * q - 3 ∧ m % 3 = 0) ∨
          m = 3 * q - 2 ∨ m = 3 * q + 1) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        dsimp only [colorThreeMulAddTwo]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        rw [fin_val_add_one (by omega) v, fin_val_sub_one (by omega) v]
        split_ifs <;> omega
    have h24 : (cycleGraph (3 * q + 2)).IsRDCoalition
        ((colorPart (colorThreeMulAddTwo q) 2 : Finset (Fin (3 * q + 2))) : Set (Fin (3 * q + 2)))
        ((colorPart (colorThreeMulAddTwo q) 4 : Finset (Fin (3 * q + 2))) :
          Set (Fin (3 * q + 2))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddTwo q) 2 4 (by decide)
        (colorThreeMulAddTwo_not_rd hq)
        (fun m ↦ m = 1 ∨ m = 4 ∨ m = 3 * q ∨ (5 ≤ m ∧ m ≤ 3 * q - 1 ∧ m % 3 = 2)) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        dsimp only [colorThreeMulAddTwo]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        rcases (by omega :
            v.val = 0 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 3 * q + 1 ∨
            (6 ≤ v.val ∧ v.val ≤ 3 * q - 3 ∧ v.val % 3 = 0) ∨
            (7 ≤ v.val ∧ v.val ≤ 3 * q - 2 ∧ v.val % 3 = 1)) with
            h0 | h2 | h3 | h3q1 | hmod0 | hmod1
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_zero (by omega) h0]
          exact ⟨Or.inl (by omega), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inl (by omega), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_last (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inl (by omega))), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), by omega⟩
    have h25 : (cycleGraph (3 * q + 2)).IsRDCoalition
        ((colorPart (colorThreeMulAddTwo q) 2 : Finset (Fin (3 * q + 2))) : Set (Fin (3 * q + 2)))
        ((colorPart (colorThreeMulAddTwo q) 5 : Finset (Fin (3 * q + 2))) :
          Set (Fin (3 * q + 2))) := by
      refine isRDCoalition_colorPart_of_pred hn (colorThreeMulAddTwo q) 2 5 (by decide)
        (colorThreeMulAddTwo_not_rd hq)
        (fun m ↦ m = 1 ∨ m = 3 * q - 4 ∨ m = 3 * q - 1 ∨ m = 3 * q ∨
          (4 ≤ m ∧ m ≤ 3 * q - 5 ∧ m % 3 = 1)) ?_ ?_
      · intro v
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        dsimp only [colorThreeMulAddTwo]
        split_ifs <;> (first | exact iff_of_true (by decide) (by omega) |
          exact iff_of_false (by decide) (by omega))
      · intro v hv
        have hv_lt : v.val < 3 * q + 2 := v.isLt
        rcases (by omega :
            v.val = 0 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 3 * q - 3 ∨ v.val = 3 * q - 2 ∨
            v.val = 3 * q + 1 ∨ (6 ≤ v.val ∧ v.val ≤ 3 * q - 6 ∧ v.val % 3 = 0) ∨
            (5 ≤ v.val ∧ v.val ≤ 3 * q - 7 ∧ v.val % 3 = 2)) with
            h0 | h2 | h3 | h3q3 | h3q2 | h3q1 | hmod0 | hmod2
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_zero (by omega) h0]
          exact ⟨Or.inl (by omega), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inl (by omega), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inl (by omega))), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_last (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), by omega⟩
        · right
          rw [fin_val_add_one_lt (by omega) (by omega), fin_val_sub_one_pos (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))), by omega⟩
        · left
          rw [fin_val_sub_one_pos (by omega) (by omega), fin_val_add_one_lt (by omega) (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))), by omega⟩
    intro j
    fin_cases j
    · exact h03
    · exact h13
    · exact h24
    · exact h03.symm
    · exact h24.symm
    · exact h25.symm

end GeneralConstructions

/-! ### 3. Complete Classification of the Restrained Coalition Number of Cycles -/

/-- Every cycle $C_n$ with $n \in \{9, 10\}$ or $n \ge 12$ has restrained coalition number `6`. -/
theorem restrainedCoalitionNumber_cycleGraph_eq_six {n : ℕ} (hn : n = 9 ∨ n = 10 ∨ 12 ≤ n) :
    (cycleGraph n).restrainedCoalitionNumber = 6 := by
  have hle : (cycleGraph n).restrainedCoalitionNumber ≤ 6 :=
    restrainedCoalitionNumber_cycleGraph_le_six (by omega)
  have hge : 6 ≤ (cycleGraph n).restrainedCoalitionNumber := by
    rcases hn with rfl | rfl | h12
    · exact six_le_restrainedCoalitionNumber_cycleGraph_nine
    · exact six_le_restrainedCoalitionNumber_cycleGraph_ten
    · have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have heq : n = 3 * (n / 3) := by omega
        rw [heq]
        exact six_le_restrainedCoalitionNumber_cycleGraph_three_mul (by omega)
      · have heq : n = 3 * (n / 3) + 1 := by omega
        rw [heq]
        exact six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_one (by omega)
      · have heq : n = 3 * (n / 3) + 2 := by omega
        rw [heq]
        exact six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_two (by omega)
  omega

/-- Complete classification of the restrained coalition number $RC(C_n)$ for every cycle $C_n$
of order $n \ge 3$. -/
theorem restrainedCoalitionNumber_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).restrainedCoalitionNumber =
      if n = 3 ∨ n = 5 then 3
      else if n = 4 ∨ n = 8 then 4
      else if n = 7 ∨ n = 11 then 5
      else 6 := by
  rcases (by omega :
      n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ 12 ≤ n) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h12
  · simp [restrainedCoalitionNumber_cycleGraph_three]
  · simp [restrainedCoalitionNumber_cycleGraph_four]
  · simp [restrainedCoalitionNumber_cycleGraph_five]
  · simp [restrainedCoalitionNumber_cycleGraph_six]
  · simp [restrainedCoalitionNumber_cycleGraph_seven]
  · simp [restrainedCoalitionNumber_cycleGraph_eight]
  · simp [restrainedCoalitionNumber_cycleGraph_eq_six]
  · simp [restrainedCoalitionNumber_cycleGraph_eq_six]
  · simp [restrainedCoalitionNumber_cycleGraph_eleven]
  · have heq := restrainedCoalitionNumber_cycleGraph_eq_six (Or.inr (Or.inr h12))
    split_ifs <;> omega

end Papers.arxiv_2512_11440
