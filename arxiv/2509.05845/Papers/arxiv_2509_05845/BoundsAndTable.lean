module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rogelio N. Lopez-Bonilla, Julian Allagan,
   Shawn M. Langley, Angel J. Clinton, "Golden Ratio Growth and Phase Transitions in Chromatic
   Counts of Circular Chord Graphs", arXiv:2509.05845, https://arxiv.org/abs/2509.05845.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.ChromaticCycles
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2509_05845.Defs

import Mathlib.Tactic.NormNum

/-!
# Backtracking Enumeration, Chromatic Lower Bounds, OEIS A383733 Table, and Gate Scheduling

Formalization of the recursive backtracking coloring counter, the independence-number chromatic
lower bound $\chi(G) \ge \lceil |V(G)| / \alpha(G) \rceil$ together with small-graph evaluations
and counterexamples for $\mathcal{C}_n^{(3)}$ (`6 ≤ n ≤ 9`), fast sparse transfer-matrix trace
evaluation verifying the complete `30`-entry OEIS A383733 table (`6 ≤ n ≤ 35`), and the `20`-slot
airline gate-assignment `3`-coloring alongside classical graph-family comparisons.

## Main declarations

- **Recursive backtracking**: `backtrackColoringsFrom`,
  `backtrackColorings`, `backtrackColorings_def`, `backtrackColorings_eq_chromaticCount`,
  `backtrackThreeColorings_eq_threeColorCount`.
- **Chromatic lower bound and small graphs**:
  `card_le_chromaticNumber_toNat_mul_indepNum`, `indepNum_pos`,
  `ceil_card_div_indepNum_le_chromaticNumber`,
  `ceil_div_indepNum_le_chromaticNumber_circularChordGraph`,
  `not_isIndepSet_circularChordGraph_seven_three`, `isNIndepSet_circularChordGraph_seven_three`,
  `indepNum_circularChordGraph_seven_three`, `not_colorable_circularChordGraph_seven_three`,
  `chromaticNumber_circularChordGraph_seven_three`,
  `not_colorable_circularChordGraph_eight_three`,
  `chromaticNumber_circularChordGraph_eight_three`,
  `chromaticNumber_circularChordGraph_nine_three`, `chromaticNumber_circularChordGraph_six_three`,
  `chromaticNumber_circularChordGraph_six_three_ne_three`.
- **Sparse transfer-matrix DP and OEIS A383733 table**:
  `oeisA383733Table`, `oeisA383733Table_def`, `pairedTraceSeq`, `pairedTraceSeq_def`,
  `pairedTraceDP`, `pairedTraceDP_eq_pairedTraceSeq`, `pairedTracePrefix`,
  `getElem?_pairedTracePrefix`, `singleWindowTrace_odd_table`, `pairedWindowTrace_even_table`.
- **Airline gate assignment and comparison families**: `airlineGateAssignment`,
  `airlineGateAssignment_apply`, `colorable_circularChordGraph_twenty_three`,
  `chromaticNumber_circularChordGraph_twenty_three`, `chromaticNumber_cycleGraph`,
  `chromaticNumber_top_fin`, `eval_chromaticPolynomial_top_fin_self`,
  `petersenGraphThreeColoring`, `colorable_petersenGraph_three`,
  `not_colorable_two_petersenGraph`, `chromaticNumber_petersenGraph`,
  `mobiusLadderGraph`, `mobiusLadderGraph_adj`, `mobiusLadderGraph_eq_circulantGraph`,
  `chromaticNumber_mobiusLadderGraph_two`, `chromaticNumber_mobiusLadderGraph_of_odd`,
  `chromaticNumber_mobiusLadderGraph_of_even`.

## Source correspondence

Corresponds to `arXiv:2509.05845v1`, proved under standard Lean
axioms:
- Section 2 (Algorithm 1, lines 94–118): `backtrackColoringsFrom`, `backtrackColorings`,
  `backtrackColorings_eq_chromaticCount`, `backtrackThreeColorings_eq_threeColorCount`.
- Section 4 (Theorem 4.1, lines 248–262): `ceil_card_div_indepNum_le_chromaticNumber`,
  `ceil_div_indepNum_le_chromaticNumber_circularChordGraph`, and exact values of $\alpha$ and
  $\chi$ for $\mathcal{C}_n^{(3)}$ on `6 ≤ n ≤ 9`.
- Section 5 (Table 1, lines 314–336): `oeisA383733Table`, `pairedTraceSeq`,
  `pairedTraceDP`, `pairedTraceDP_eq_pairedTraceSeq`, `pairedTracePrefix`,
  `getElem?_pairedTracePrefix`, `singleWindowTrace_odd_table`, `pairedWindowTrace_even_table`.
- Section 6 (Tables 2–3,
  lines 470–620): `airlineGateAssignment`, `colorable_circularChordGraph_twenty_three`,
  `chromaticNumber_cycleGraph`, `chromaticNumber_top_fin`, `eval_chromaticPolynomial_top_fin_self`,
  `chromaticNumber_petersenGraph`, `mobiusLadderGraph`, and exact chromatic numbers of $M_n$.

## Formalization Notes

- Section 4, line 260 (`arXiv:2509.05845`) states $\alpha(\mathcal{C}_7^{(3)}) = 3$ with example
  $\{0, 2, 4\}$; however, `4 + 3 = 0` in `ZMod 7`, so $\{0, 2, 4\}$ is not independent
  (`not_isIndepSet_circularChordGraph_seven_three`) and $\alpha(\mathcal{C}_7^{(3)}) = 2$
  (`indepNum_circularChordGraph_seven_three`), directly yielding
  $\chi(\mathcal{C}_7^{(3)}) \ge \lceil 7 / 2 \rceil = 4$.
- Section 4, line 262 (`arXiv:2509.05845`) states $\chi(\mathcal{C}_6^{(3)}) = 3$; however,
  $\mathcal{C}_6^{(3)} \cong K_{3,3}$ is bipartite (`6 ≡ 2 [MOD 4]`), so
  $\chi(\mathcal{C}_6^{(3)}) = 2 \ne 3$ (`chromaticNumber_circularChordGraph_six_three`,
  `chromaticNumber_circularChordGraph_six_three_ne_three`).
-/

public section

namespace Papers.arxiv_2509_05845

open SimpleGraph Polynomial

/-! ### Recursive Backtracking Coloring Counter -/

section Backtracking

/-- Recursive backtracking extension from vertex index `v` with `rem` vertices remaining,
summing over all colors `c : Fin q` distinct from `part u` for every already-colored neighbor
`u : Fin v` of `(v : ZMod n)` in `circularChordGraph n k`. -/
def backtrackColoringsFrom (n k q : ℕ) : ∀ (_ v : ℕ), (Fin v → Fin q) → ℕ
  | 0, _, _ => 1
  | rem + 1, v, part =>
    ∑ c : Fin q,
      if ∀ u : Fin v, (circularChordGraph n k).Adj (u.val : ZMod n) (v : ZMod n) → c ≠ part u then
        backtrackColoringsFrom n k q rem (v + 1) (Fin.snoc part c)
      else 0

@[simp]
theorem backtrackColoringsFrom_zero (n k q v : ℕ) (part : Fin v → Fin q) :
    backtrackColoringsFrom n k q 0 v part = 1 := by rfl

@[simp]
theorem backtrackColoringsFrom_succ (n k q rem v : ℕ) (part : Fin v → Fin q) :
    backtrackColoringsFrom n k q (rem + 1) v part =
      ∑ c : Fin q,
        if ∀ u : Fin v,
            (circularChordGraph n k).Adj (u.val : ZMod n) (v : ZMod n) → c ≠ part u then
          backtrackColoringsFrom n k q rem (v + 1) (Fin.snoc part c)
        else 0 := by rfl

/-- Recursive backtracking counter for proper `q`-colorings of `circularChordGraph n k`, starting
from the empty partial assignment `Fin.elim0 : Fin 0 → Fin q`. -/
def backtrackColorings (n k q : ℕ) : ℕ :=
  backtrackColoringsFrom n k q n 0 Fin.elim0

/-- Unfolding lemma for `backtrackColorings`. -/
theorem backtrackColorings_def (n k q : ℕ) :
    backtrackColorings n k q = backtrackColoringsFrom n k q n 0 Fin.elim0 := by rfl

private def IsValidPrefix (n k : ℕ) {q v : ℕ} (f : Fin v → Fin q) : Prop :=
  ∀ i j : Fin v, (circularChordGraph n k).Adj (i.val : ZMod n) (j.val : ZMod n) → f i ≠ f j

private abbrev PrefixExt (n k q rem v : ℕ) (part : Fin v → Fin q) : Type :=
  {full : Fin (v + rem) → Fin q //
    IsValidPrefix n k full ∧ ∀ i : Fin v, full ⟨i.val, by omega⟩ = part i}

private lemma isValidPrefix_snoc {n k q v : ℕ} {part : Fin v → Fin q}
    (hpart : IsValidPrefix n k part) {c : Fin q}
    (hc : ∀ u : Fin v, (circularChordGraph n k).Adj (u.val : ZMod n) (v : ZMod n) → c ≠ part u) :
    IsValidPrefix n k (Fin.snoc part c) := by
  intro i j
  refine Fin.lastCases (Fin.lastCases ?_ (fun u₂ ↦ ?_) j)
    (fun u₁ ↦ Fin.lastCases ?_ (fun u₂ ↦ ?_) j) i <;> intro hadj
  · exact False.elim (hadj.ne rfl)
  · simp only [Fin.val_last, Fin.val_castSucc] at hadj; simpa using hc u₂ hadj.symm
  · simp only [Fin.val_castSucc, Fin.val_last] at hadj; simpa using (hc u₁ hadj).symm
  · simp only [Fin.val_castSucc] at hadj; simpa using hpart u₁ u₂ hadj

private lemma backtrackColoringsFrom_eq_card (n k q : ℕ) :
    ∀ (rem v : ℕ) (part : Fin v → Fin q), IsValidPrefix n k part →
      backtrackColoringsFrom n k q rem v part = Nat.card (PrefixExt n k q rem v part)
  | 0, v, part, hpart => by
    have : Unique (PrefixExt n k q 0 v part) :=
      { default := ⟨part, hpart, fun _ ↦ rfl⟩
        uniq := fun f ↦ Subtype.ext (funext fun i ↦ f.2.2 i) }
    rw [backtrackColoringsFrom_zero, Nat.card_unique]
  | rem + 1, v, part, hpart => by
    classical
    let Compat : Fin q → Prop := fun c ↦
      ∀ u : Fin v, (circularChordGraph n k).Adj (u.val : ZMod n) (v : ZMod n) → c ≠ part u
    let toS : PrefixExt n k q (rem + 1) v part →
        Σ c : {c : Fin q // Compat c}, PrefixExt n k q rem (v + 1) (Fin.snoc part c.1) := fun f ↦
      ⟨⟨f.1 ⟨v, by omega⟩, fun u hadj ↦ by
          rw [← f.2.2 u]; exact f.2.1 ⟨v, by omega⟩ ⟨u.val, by omega⟩ hadj.symm⟩,
        ⟨fun idx ↦ f.1 ⟨idx.val, by omega⟩,
          fun i j hadj ↦ f.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hadj,
          fun i ↦ Fin.lastCases (by simp [Fin.snoc_last])
            (fun u ↦ by simp [Fin.snoc_castSucc, f.2.2 u]) i⟩⟩
    let fromS : (Σ c : {c : Fin q // Compat c},
          PrefixExt n k q rem (v + 1) (Fin.snoc part c.1)) →
        PrefixExt n k q (rem + 1) v part := fun ⟨c, g⟩ ↦
      ⟨fun idx ↦ g.1 ⟨idx.val, by omega⟩,
        fun i j hadj ↦ g.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hadj,
        fun u ↦ by simpa [Fin.snoc_castSucc] using g.2.2 u.castSucc⟩
    have hlinv : Function.LeftInverse fromS toS := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
    have hrinv : Function.RightInverse fromS toS := fun ⟨c, g⟩ ↦ by
      have hc : (toS (fromS ⟨c, g⟩)).1 = c :=
        Subtype.ext (by simpa [fromS, toS, Fin.snoc_last] using g.2.2 (Fin.last v))
      refine Sigma.ext hc (heq_of_eqRec_eq
        (congrArg (fun d : {c : Fin q // Compat c} ↦
          PrefixExt n k q rem (v + 1) (Fin.snoc part d.1)) hc) (Subtype.ext ?_))
      have hcast : ∀ (a b : {c : Fin q // Compat c}) (hab : a = b)
          (x : PrefixExt n k q rem (v + 1) (Fin.snoc part a.1)),
          (congrArg (fun d : {c : Fin q // Compat c} ↦
            PrefixExt n k q rem (v + 1) (Fin.snoc part d.1)) hab ▸ x).1 = x.1 := by
        rintro a _ rfl x; rfl
      rw [hcast _ _ hc]
    rw [backtrackColoringsFrom_succ, Nat.card_congr ⟨toS, fromS, hlinv, hrinv⟩,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    have hsub : (∑ c : {c : Fin q // Compat c},
          Nat.card (PrefixExt n k q rem (v + 1) (Fin.snoc part c.1))) =
        ∑ c ∈ Finset.univ.filter Compat,
          Nat.card (PrefixExt n k q rem (v + 1) (Fin.snoc part c)) := by
      rw [← Finset.sum_coe_sort (s := Finset.univ.filter Compat)]
      exact Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun c ↦ by simp [Finset.mem_filter]) _ _ fun _ ↦ rfl
    rw [hsub, Finset.sum_filter]
    change (∑ c : Fin q, if Compat c then
        backtrackColoringsFrom n k q rem (v + 1) (Fin.snoc part c) else 0) = _
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hc
    · exact backtrackColoringsFrom_eq_card n k q rem (v + 1) (Fin.snoc part c)
        (isValidPrefix_snoc hpart hc)
    · rfl

/-- For every `n > 0`, `backtrackColorings n k q` equals the chromatic count
`chromaticCount n k q` of proper `q`-colorings of `circularChordGraph n k`. -/
theorem backtrackColorings_eq_chromaticCount (n k q : ℕ) [NeZero n] :
    (backtrackColorings n k q : ℤ) = chromaticCount n k q := by
  rw [backtrackColorings_def, chromaticCount_eq_natCard,
    backtrackColoringsFrom_eq_card n k q n 0 Fin.elim0 (fun i ↦ Fin.elim0 i)]
  congr 1
  refine Nat.card_congr
    { toFun := fun f ↦ Coloring.mk (fun x ↦ f.1 ⟨x.val, by have := ZMod.val_lt x; omega⟩)
        fun {x y} hxy ↦ f.2.1 ⟨x.val, by have := ZMod.val_lt x; omega⟩
          ⟨y.val, by have := ZMod.val_lt y; omega⟩ (by simpa [ZMod.natCast_zmod_val] using hxy)
      invFun := fun C ↦ ⟨fun i ↦ C (i.val : ZMod n), fun i j hij ↦ C.valid hij, fun i ↦ Fin.elim0 i⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun i ↦
        congrArg f.1 (Fin.ext (ZMod.val_natCast_of_lt (by omega)))
      right_inv := fun C ↦ RelHom.ext fun x ↦ by
        change C ((x.val : ℕ) : ZMod n) = C x; rw [ZMod.natCast_zmod_val] }

/-- Specializing `backtrackColorings` to `k = 3` and `q = 3` recovers `threeColorCount n` for all
`n > 0`. -/
theorem backtrackThreeColorings_eq_threeColorCount (n : ℕ) [NeZero n] :
    (backtrackColorings n 3 3 : ℤ) = threeColorCount n := by
  rw [threeColorCount_eq_chromaticCount, backtrackColorings_eq_chromaticCount]

end Backtracking

/-! ### Independence-Number Chromatic Lower Bound and Small-Graph Evaluations -/

section BoundsAndSmallGraphs

/-- For any finite simple graph `G` on `V`, `Nat.card V ≤ G.chromaticNumber.toNat * G.indepNum`. -/
theorem card_le_chromaticNumber_toNat_mul_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hpart : (Finset.univ : Finset V).card =
      ∑ c : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v ↦ C v = c)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := C) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hle : ∀ c : Fin G.chromaticNumber.toNat,
      (Finset.univ.filter (fun v ↦ C v = c)).card ≤ G.indepNum := fun c ↦
    IsIndepSet.card_le_indepNum fun u hu v hv _ hadj ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact C.valid hadj (hu.trans hv.symm)
  calc
    Nat.card V = (Finset.univ : Finset V).card := Nat.card_eq_fintype_card
    _ = ∑ c : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v ↦ C v = c)).card := hpart
    _ ≤ ∑ _c : Fin G.chromaticNumber.toNat, G.indepNum := Finset.sum_le_sum fun c _ ↦ hle c
    _ = G.chromaticNumber.toNat * G.indepNum := by simp

/-- Every nonempty finite simple graph has strictly positive independence number. -/
theorem indepNum_pos {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.indepNum := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet ({v₀} : Finset V) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  exact Nat.lt_of_lt_of_le zero_lt_one (by simpa using hind.card_le_indepNum)

/-- Independence-number chromatic lower bound: for every finite simple graph `G`,
$\lceil |V(G)| / \alpha(G) \rceil \le \chi(G)$. -/
theorem ceil_card_div_indepNum_le_chromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    (⌈(Nat.card V : ℝ) / (G.indepNum : ℝ)⌉₊ : ℕ∞) ≤ G.chromaticNumber := by
  by_cases hne : Nonempty V
  · classical
    have := Fintype.ofFinite V
    have hfin : G.chromaticNumber ≠ ⊤ :=
      (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
    have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := Nat.cast_pos.mpr (indepNum_pos G)
    have hmul : (Nat.card V : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (G.indepNum : ℝ) := by
      exact_mod_cast card_le_chromaticNumber_toNat_mul_indepNum G
    exact (Nat.cast_le.mpr (Nat.ceil_le.mpr ((div_le_iff₀ hα_pos).mpr hmul))).trans_eq
      (ENat.natCast_toNat_eq_self.mpr hfin)
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp

/-- Specialization of the independence-number chromatic lower bound to `circularChordGraph n k`
for `n > 0`: $\lceil n / \alpha(\mathcal{C}_n^{(k)}) \rceil \le \chi(\mathcal{C}_n^{(k)})$. -/
theorem ceil_div_indepNum_le_chromaticNumber_circularChordGraph (n k : ℕ) [NeZero n] :
    (⌈(n : ℝ) / ((circularChordGraph n k).indepNum : ℝ)⌉₊ : ℕ∞) ≤
      (circularChordGraph n k).chromaticNumber := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    ceil_card_div_indepNum_le_chromaticNumber (circularChordGraph n k)

/-- `{0, 2, 4}` is not an independent set in `circularChordGraph 7 3` (`0` and `4` are joined by
a `3`-chord since `4 + 3 = 0` in `ZMod 7`). -/
theorem not_isIndepSet_circularChordGraph_seven_three :
    ¬ (circularChordGraph 7 3).IsIndepSet ({0, 2, 4} : Finset (ZMod 7)) := by decide

/-- `{0, 2}` is a `2`-independent set in `circularChordGraph 7 3`. -/
theorem isNIndepSet_circularChordGraph_seven_three :
    (circularChordGraph 7 3).IsNIndepSet 2 ({0, 2} : Finset (ZMod 7)) := by decide

/-- The independence number of `circularChordGraph 7 3` is `2`. -/
theorem indepNum_circularChordGraph_seven_three :
    (circularChordGraph 7 3).indepNum = 2 := by
  refine le_antisymm ?_ isNIndepSet_circularChordGraph_seven_three.isIndepSet.card_le_indepNum
  obtain ⟨s, hs⟩ := (circularChordGraph 7 3).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hnon : ∀ x y : ZMod 7, x ≠ y → ¬ (circularChordGraph 7 3).Adj x y →
        y = x + 2 ∨ y = x + 5 := by decide
    have hadj25 : ∀ x : ZMod 7, (circularChordGraph 7 3).Adj (x + 2) (x + 5) := by decide
    have h25ne : ∀ x : ZMod 7, x + 2 ≠ x + 5 := by decide
    have hsub : s ⊆ {a, a + 2} ∨ s ⊆ {a, a + 5} := by
      by_cases h2 : a + 2 ∈ s
      · refine Or.inl fun b hb ↦ ?_
        by_cases hba : b = a
        · simp [hba]
        · rcases hnon a b (Ne.symm hba) (hs.isIndepSet ha hb (Ne.symm hba)) with rfl | rfl
          · simp
          · exact absurd (hadj25 a) (hs.isIndepSet h2 hb (h25ne a))
      · refine Or.inr fun b hb ↦ ?_
        by_cases hba : b = a
        · simp [hba]
        · rcases hnon a b (Ne.symm hba) (hs.isIndepSet ha hb (Ne.symm hba)) with rfl | rfl
          · exact absurd hb h2
          · simp
    rcases hsub with h | h <;> exact (Finset.card_le_card h).trans Finset.card_le_two

/-- `circularChordGraph 7 3` is not `3`-colorable. -/
theorem not_colorable_circularChordGraph_seven_three :
    ¬ (circularChordGraph 7 3).Colorable 3 := by
  intro hc
  have hle := ceil_div_indepNum_le_chromaticNumber_circularChordGraph 7 3
  rw [indepNum_circularChordGraph_seven_three] at hle
  have hceil : 4 ≤ ⌈(7 : ℝ) / (2 : ℝ)⌉₊ := by
    rw [show 4 = 3 + 1 from rfl, Nat.add_one_le_ceil_iff]; norm_num
  have h4 : (4 : ℕ∞) ≤ (circularChordGraph 7 3).chromaticNumber :=
    (Nat.cast_le.mpr hceil).trans (by simpa using hle)
  exact absurd (h4.trans hc.chromaticNumber_le) (by decide)

/-- The chromatic number of `circularChordGraph 7 3` is `4`. -/
theorem chromaticNumber_circularChordGraph_seven_three :
    (circularChordGraph 7 3).chromaticNumber = 4 := by
  rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨circularChordGraph_three_colorable_four (by omega),
    not_colorable_circularChordGraph_seven_three⟩

/-- `circularChordGraph 8 3` is not `3`-colorable (it contains the `4`-clique `{0, 1, 4, 5}`). -/
theorem not_colorable_circularChordGraph_eight_three :
    ¬ (circularChordGraph 8 3).Colorable 3 := fun hc ↦
  (hc.cliqueFree (by omega : 3 < 4)) {0, 1, 4, 5} (by decide)

/-- The chromatic number of `circularChordGraph 8 3` is `4`. -/
theorem chromaticNumber_circularChordGraph_eight_three :
    (circularChordGraph 8 3).chromaticNumber = 4 := by
  rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨circularChordGraph_three_colorable_four (by omega),
    not_colorable_circularChordGraph_eight_three⟩

/-- The chromatic number of `circularChordGraph 9 3` is `3`. -/
theorem chromaticNumber_circularChordGraph_nine_three :
    (circularChordGraph 9 3).chromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨⟨Coloring.mk (fun v : ZMod 9 ↦
      ![0, 1, 2, 1, 2, 0, 2, 0, 1] ⟨v.val, ZMod.val_lt v⟩) (by decide)⟩, fun hc ↦
    (hc.cliqueFree (by omega : 2 < 3)) {0, 3, 6} (by decide)⟩

/-- The chromatic number of `circularChordGraph 6 3` is `2` ($\mathcal{C}_6^{(3)} \cong K_{3,3}$
is bipartite with edges). -/
theorem chromaticNumber_circularChordGraph_six_three :
    (circularChordGraph 6 3).chromaticNumber = 2 :=
  chromaticNumber_circularChordGraph_eq_two_of_mod_four (by decide) (by decide)

/-- Counterexample witness showing $\chi(\mathcal{C}_6^{(3)}) \ne 3$. -/
theorem chromaticNumber_circularChordGraph_six_three_ne_three :
    (circularChordGraph 6 3).chromaticNumber ≠ 3 := by
  rw [chromaticNumber_circularChordGraph_six_three]; decide

end BoundsAndSmallGraphs

/-! ### Sparse Transfer-Matrix DP and OEIS A383733 Table (`6 ≤ n ≤ 35`) -/

section SparseTraceTable

/-- Exact `3`-coloring counts $P(\mathcal{C}_n^{(3)}, 3)$ for `6 ≤ n ≤ 35` (OEIS A383733),
indexed by `i : Fin 30` corresponding to `n = 6 + i.val`. -/
def oeisA383733Table : Fin 30 → ℤ :=
  ![42, 0, 0, 18, 186, 66, 0, 234, 930, 750, 0, 2244, 4578, 6498, 120,
    18354, 22314, 50922, 2496, 139500, 111390, 378504, 22008, 1019466,
    559302, 2730294, 169536, 7279668, 2825406, 19341210]

/-- Unfolding lemma for `oeisA383733Table`. -/
theorem oeisA383733Table_def :
    oeisA383733Table =
      ![42, 0, 0, 18, 186, 66, 0, 234, 930, 750, 0, 2244, 4578, 6498, 120,
        18354, 22314, 50922, 2496, 139500, 111390, 378504, 22008, 1019466,
        559302, 2730294, 169536, 7279668, 2825406, 19341210] := by rfl

/-- The paired-window twisted trace sequence $\mathrm{tr}(J M^m)$ for `(k, q) = (3, 3)`. -/
def pairedTraceSeq (m : ℕ) : ℤ :=
  (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace

/-- Unfolding lemma for `pairedTraceSeq`. -/
theorem pairedTraceSeq_def (m : ℕ) :
    pairedTraceSeq m = (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace := by rfl

private def nextColor (a : Fin 3) (b : Fin 2) : Fin 3 :=
  match a.val, b.val with
  | 0, 0 => ⟨1, by decide⟩ | 0, _ => ⟨2, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩ | _, _ => ⟨1, by decide⟩

private def diffBit (a c : Fin 3) : Fin 2 :=
  match a.val, c.val with
  | 0, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | _, _ => ⟨1, by decide⟩

private lemma nextColor_ne (a : Fin 3) (b : Fin 2) : nextColor a b ≠ a := by revert a b; decide
private lemma diffBit_nextColor (a : Fin 3) (b : Fin 2) : diffBit a (nextColor a b) = b := by
  revert a b; decide
private lemma nextColor_diffBit {a c : Fin 3} (h : c ≠ a) : nextColor a (diffBit a c) = c := by
  revert a c; decide

private def thirdColor (a d : Fin 3) : Fin 3 :=
  match a.val, d.val with
  | 0, 1 => ⟨2, by decide⟩ | 1, 0 => ⟨2, by decide⟩
  | 0, 2 => ⟨1, by decide⟩ | 2, 0 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

private def stepPair (a d t : Fin 3) : Fin 3 × Fin 3 :=
  match t.val with | 0 => (d, a) | 1 => (d, thirdColor a d) | _ => (thirdColor a d, a)

private def unstepPair (a d a' d' : Fin 3) : Fin 3 :=
  if a' = d then (if d' = a then 0 else 1) else 2

private lemma stepPair_valid {a d : Fin 3} (had : a ≠ d) (t : Fin 3) :
    (stepPair a d t).1 ≠ a ∧ (stepPair a d t).2 ≠ d ∧
      (stepPair a d t).1 ≠ (stepPair a d t).2 := by revert a d t; decide
private lemma unstepPair_stepPair {a d : Fin 3} (had : a ≠ d) (t : Fin 3) :
    unstepPair a d (stepPair a d t).1 (stepPair a d t).2 = t := by revert a d t; decide
private lemma stepPair_unstepPair {a d a' d' : Fin 3} (had : a ≠ d) (ha : a' ≠ a) (hd : d' ≠ d)
    (had' : a' ≠ d') : stepPair a d (unstepPair a d a' d') = (a', d') := by
  revert a d a' d'; decide

private def forceNat {β : Type} (x : ℕ) (k : ℕ → β) : β :=
  Nat.casesOn x (k 0) fun n ↦ k (Nat.add n 1)
private lemma forceNat_eq {β : Type} (x : ℕ) (k : ℕ → β) : forceNat x k = k x := by cases x <;> rfl

private def seqProd {α₁ α₂ β : Type} (p : α₁ × α₂) (k : α₁ × α₂ → β) : β :=
  Prod.casesOn p fun x y ↦ k (x, y)
private lemma seqProd_eq {α₁ α₂ β : Type} (p : α₁ × α₂) (k : α₁ × α₂ → β) :
    seqProd p k = k p := by cases p; rfl

private def strictNat2 (a b : ℕ) : ℕ × ℕ := forceNat a fun x ↦ forceNat b fun y ↦ (x, y)
private lemma strictNat2_eq (a b : ℕ) : strictNat2 a b = (a, b) := by simp [strictNat2, forceNat_eq]

private def strictNat3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  forceNat a fun x ↦ forceNat b fun y ↦ forceNat c fun z ↦ (x, y, z)
private lemma strictNat3_eq (a b c : ℕ) : strictNat3 a b c = (a, b, c) := by
  simp [strictNat3, forceNat_eq]

private lemma add2_ite (p₀ p₁ : Prop) [Decidable p₀] [Decidable p₁] (v₀ v₁ : ℕ) :
    (if p₀ then v₀ else 0) + (if p₁ then v₁ else 0) =
      match decide p₀, decide p₁ with
      | true, true => Nat.add v₀ v₁ | true, false => v₀
      | false, true => v₁ | false, false => 0 := by
  by_cases h0 : p₀ <;> by_cases h1 : p₁ <;> simp [h0, h1, Nat.add_eq]

private lemma add3_ite (p₀ p₁ p₂ : Prop) [Decidable p₀] [Decidable p₁] [Decidable p₂]
    (v₀ v₁ v₂ : ℕ) :
    (if p₀ then v₀ else 0) + (if p₁ then v₁ else 0) + (if p₂ then v₂ else 0) =
      match decide p₀, decide p₁, decide p₂ with
      | true, true, true => Nat.add (Nat.add v₀ v₁) v₂ | true, true, false => Nat.add v₀ v₁
      | true, false, true => Nat.add v₀ v₂ | false, true, true => Nat.add v₁ v₂
      | true, false, false => v₀ | false, true, false => v₁
      | false, false, true => v₂ | false, false, false => 0 := by
  by_cases h0 : p₀ <;> by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> simp [h0, h1, h2, Nat.add_eq]

private def getP2 {α : Type} (p : α × α) (b : Fin 2) : α :=
  if b.val = 0 then p.1 else p.2
private def getP3 {α : Type} (p : α × α × α) (t : Fin 3) : α :=
  if t.val = 0 then p.1 else if t.val = 1 then p.2.1 else p.2.2

private abbrev Idx12 := Fin 3 × Fin 2 × Fin 2
private abbrev Grid4 := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Grid12 := Grid4 × Grid4 × Grid4

private def mkLegal12 (x : Idx12) : LegalWindow 3 3 where
  toFun := ![x.1, nextColor x.1 x.2.1, nextColor (nextColor x.1 x.2.1) x.2.2]
  adj_ne i := by
    fin_cases i
    · exact fun _ ↦ nextColor_ne x.1 x.2.1
    · exact fun _ ↦ nextColor_ne (nextColor x.1 x.2.1) x.2.2
    · exact fun hi ↦ by simp at hi

private def equivLegal12 : Idx12 ≃ LegalWindow 3 3 where
  toFun := mkLegal12
  invFun w := (w 0, diffBit (w 0) (w 1), diffBit (w 1) (w 2))
  left_inv := fun ⟨_, _, _⟩ ↦ by simp [mkLegal12, diffBit_nextColor]
  right_inv w := by
    have h01 : w 1 ≠ w 0 := w.adj_ne ⟨0, by decide⟩ (by decide)
    have h12 : w 2 ≠ w 1 := w.adj_ne ⟨1, by decide⟩ (by decide)
    ext i; fin_cases i
    · simp [mkLegal12]
    · simp [mkLegal12, nextColor_diffBit, h01]
    · simp [mkLegal12, nextColor_diffBit, h01, h12]

private lemma singleWindowStep_equivLegal12 (x y : Idx12) :
    singleWindowStep (equivLegal12 x) (equivLegal12 y) ↔
      y.1 = nextColor x.1 x.2.1 ∧ y.2.1 = x.2.2 ∧
        nextColor (nextColor (nextColor x.1 x.2.1) x.2.2) y.2.2 ≠ x.1 := by
  rw [singleWindowStep_iff (by decide : 2 ≤ 3), Fin.forall_fin_two]
  change (y.1 = nextColor x.1 x.2.1 ∧
      nextColor y.1 y.2.1 = nextColor (nextColor x.1 x.2.1) x.2.2) ∧
      nextColor (nextColor y.1 y.2.1) y.2.2 ≠ x.1 ↔ _
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, by rw [h0, h1]⟩, by rwa [h0, h1]⟩⟩
  have hb : y.2.1 = x.2.2 := by
    rw [h0] at h1; simpa [diffBit_nextColor] using congrArg (diffBit (nextColor x.1 x.2.1)) h1
  exact ⟨h0, hb, by rwa [h0, hb] at h2⟩

private def get12 (v : Grid12) (x : Idx12) : ℕ := getP2 (getP2 (getP3 v x.1) x.2.1) x.2.2

private def stepBlock4 (n p : Grid4) : Grid4 :=
  seqProd (strictNat2 n.1.2 (Nat.add n.2.1 n.2.2)) fun r0 ↦
  seqProd (strictNat2 (Nat.add p.1.1 p.1.2) p.2.1) fun r1 ↦ (r0, r1)

private def stepGrid12 (v : Grid12) : Grid12 :=
  seqProd (stepBlock4 v.2.1 v.2.2) fun b0 ↦
  seqProd (stepBlock4 v.2.2 v.1) fun b1 ↦
  seqProd (stepBlock4 v.1 v.2.1) fun b2 ↦ (b0, b1, b2)

private lemma get12_stepGrid12 (v : Grid12) (x : Idx12) :
    get12 (stepGrid12 v) x =
      let c₁ := nextColor x.1 x.2.1; let c₂ := nextColor c₁ x.2.2
      (if nextColor c₂ 0 ≠ x.1 then get12 v (c₁, x.2.2, 0) else 0) +
        (if nextColor c₂ 1 ≠ x.1 then get12 v (c₁, x.2.2, 1) else 0) := by
  dsimp only; rw [add2_ite]; rcases x with ⟨c₀, b₁, b₂⟩
  fin_cases c₀ <;>
    simp only [get12, getP3, stepGrid12, stepBlock4, seqProd_eq, strictNat2_eq] <;>
    fin_cases b₁ <;> fin_cases b₂ <;> rfl

private def iterGrid12 (n : ℕ) (v : Grid12) : Grid12 :=
  Nat.rec v (fun _ w ↦ seqProd w stepGrid12) n

private def unitGrid12 (z : Idx12) : Grid12 :=
  let u : Grid4 := match z.2.1.val, z.2.2.val with
    | 0, 0 => ((1, 0), (0, 0)) | 0, _ => ((0, 1), (0, 0))
    | _, 0 => ((0, 0), (1, 0)) | _, _ => ((0, 0), (0, 1))
  let z4 : Grid4 := ((0, 0), (0, 0))
  if z.1.val = 0 then (u, z4, z4) else if z.1.val = 1 then (z4, u, z4) else (z4, z4, u)

private lemma get12_unitGrid12 (x z : Idx12) :
    get12 (unitGrid12 z) x = if x = z then 1 else 0 := by revert x z; decide

private lemma singleWindowMatrix_pow_eq_iterGrid12 (n : ℕ) (x z : Idx12) :
    ((singleWindowMatrix 3 3) ^ n) (equivLegal12 x) (equivLegal12 z) =
      (get12 (iterGrid12 n (unitGrid12 z)) x : ℤ) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, show iterGrid12 0 (unitGrid12 z) = unitGrid12 z from rfl,
      get12_unitGrid12, Matrix.one_apply]
    by_cases h : x = z <;> simp [h]
  | succ n ih =>
    have hsucc : iterGrid12 (n + 1) (unitGrid12 z) = stepGrid12 (iterGrid12 n (unitGrid12 z)) :=
      seqProd_eq _ _
    rw [pow_succ', Matrix.mul_apply, hsucc, get12_stepGrid12, ← equivLegal12.sum_comp]
    simp_rw [singleWindowMatrix_apply, ih, singleWindowStep_equivLegal12, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (nextColor x.1 x.2.1), Finset.sum_eq_single x.2.2, Fin.sum_univ_two]
    · simp only [true_and, one_mul, zero_mul, ite_mul, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    · intro b₁ _ hb₁; simp [hb₁]
    · simp
    · intro c₀ _ hc₀; simp [hc₀]
    · simp

private def singleTraceDP (n : ℕ) : ℤ :=
  let run (c₀ : Fin 3) (b₁ b₂ : Fin 2) : ℕ :=
    get12 (iterGrid12 n (unitGrid12 (c₀, b₁, b₂))) (c₀, b₁, b₂)
  (((run 0 0 0 + run 0 0 1 + run 0 1 0 + run 0 1 1) +
    (run 1 0 0 + run 1 0 1 + run 1 1 0 + run 1 1 1) +
    (run 2 0 0 + run 2 0 1 + run 2 1 0 + run 2 1 1) : ℕ) : ℤ)

private lemma singleTraceDP_eq_trace (n : ℕ) :
    singleTraceDP n = ((singleWindowMatrix 3 3) ^ n).trace := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [← equivLegal12.sum_comp]
  simp_rw [singleWindowMatrix_pow_eq_iterGrid12, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp only [singleTraceDP]; push_cast; ring

/-- Exact trace table for `singleWindowMatrix 3 3` at all odd orders `n = 7, 9, ..., 35`
(`i : Fin 15` indexing `n = 2 * i.val + 7`), matching OEIS A383733. -/
theorem singleWindowTrace_odd_table (i : Fin 15) :
    ((singleWindowMatrix 3 3) ^ (2 * i.val + 7)).trace =
      oeisA383733Table ⟨2 * i.val + 1, by omega⟩ := by
  rw [← singleTraceDP_eq_trace]; revert i; decide

private abbrev Idx54 := Fin 3 × Fin 2 × Fin 3 × Fin 3
private abbrev Grid9 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
private abbrev Grid18 := Grid9 × Grid9
private abbrev Grid54 := Grid18 × Grid18 × Grid18

private def mkPaired54 (x : Idx54) : PairedWindow 3 3 :=
  let d₀ := nextColor x.1 x.2.1
  let p₁ := stepPair x.1 d₀ x.2.2.1
  let p₂ := stepPair p₁.1 p₁.2 x.2.2.2
  have had₀ : x.1 ≠ d₀ := (nextColor_ne x.1 x.2.1).symm
  have hp₁ := stepPair_valid had₀ x.2.2.1
  have hp₂ := stepPair_valid hp₁.2.2 x.2.2.2
  { fst := ⟨![x.1, p₁.1, p₂.1], fun i ↦ by
      fin_cases i
      · exact fun _ ↦ hp₁.1
      · exact fun _ ↦ hp₂.1
      · exact fun hi ↦ by simp at hi⟩
    snd := ⟨![d₀, p₁.2, p₂.2], fun i ↦ by
      fin_cases i
      · exact fun _ ↦ hp₁.2.1
      · exact fun _ ↦ hp₂.2.1
      · exact fun hi ↦ by simp at hi⟩
    compat := fun j ↦ by
      fin_cases j
      · exact had₀
      · exact hp₁.2.2
      · exact hp₂.2.2 }

private def equivPaired54 : Idx54 ≃ PairedWindow 3 3 where
  toFun := mkPaired54
  invFun p := (p.fst 0, diffBit (p.fst 0) (p.snd 0),
    unstepPair (p.fst 0) (p.snd 0) (p.fst 1) (p.snd 1),
    unstepPair (p.fst 1) (p.snd 1) (p.fst 2) (p.snd 2))
  left_inv := fun ⟨a₀, s₀, t₁, t₂⟩ ↦ by
    have had₀ : a₀ ≠ nextColor a₀ s₀ := (nextColor_ne a₀ s₀).symm
    simp [mkPaired54, diffBit_nextColor, unstepPair_stepPair, had₀, (stepPair_valid had₀ t₁).2.2]
  right_inv p := by
    have hd0 := nextColor_diffBit (p.compat 0).symm
    have hf01 : p.fst 1 ≠ p.fst 0 := p.fst.adj_ne ⟨0, by decide⟩ (by decide)
    have hf12 : p.fst 2 ≠ p.fst 1 := p.fst.adj_ne ⟨1, by decide⟩ (by decide)
    have hs01 : p.snd 1 ≠ p.snd 0 := p.snd.adj_ne ⟨0, by decide⟩ (by decide)
    have hs12 : p.snd 2 ≠ p.snd 1 := p.snd.adj_ne ⟨1, by decide⟩ (by decide)
    have hs1 := stepPair_unstepPair (p.compat 0) hf01 hs01 (p.compat 1)
    have hs2 := stepPair_unstepPair (p.compat 1) hf12 hs12 (p.compat 2)
    ext j
    · fin_cases j
      · simp [mkPaired54]
      · simp [mkPaired54, hd0, hs1]
      · simp [mkPaired54, hd0, hs1, hs2]
    · fin_cases j
      · simp [mkPaired54, hd0]
      · simp [mkPaired54, hd0, hs1]
      · simp [mkPaired54, hd0, hs1, hs2]

private lemma pairedWindowStep_equivPaired54 (x y : Idx54) :
    pairedWindowStep (equivPaired54 x) (equivPaired54 y) ↔
      let d₀ := nextColor x.1 x.2.1; let p₁ := stepPair x.1 d₀ x.2.2.1
      let p₂ := stepPair p₁.1 p₁.2 x.2.2.2; let p₃ := stepPair p₂.1 p₂.2 y.2.2.2
      y.1 = p₁.1 ∧ y.2.1 = diffBit p₁.1 p₁.2 ∧ y.2.2.1 = x.2.2.2 ∧
        p₃.1 ≠ x.1 ∧ p₃.2 ≠ d₀ := by
  dsimp only
  set d₀ := nextColor x.1 x.2.1; set p₁ := stepPair x.1 d₀ x.2.2.1
  set p₂ := stepPair p₁.1 p₁.2 x.2.2.2; set dy₀ := nextColor y.1 y.2.1
  set py₁ := stepPair y.1 dy₀ y.2.2.1; set py₂ := stepPair py₁.1 py₁.2 y.2.2.2
  have hp₁ : p₁.1 ≠ p₁.2 := (stepPair_valid (nextColor_ne x.1 x.2.1).symm x.2.2.1).2.2
  rw [pairedWindowStep_iff, singleWindowStep_iff (by decide : 2 ≤ 3),
    singleWindowStep_iff (by decide : 2 ≤ 3), Fin.forall_fin_two, Fin.forall_fin_two]
  change ((y.1 = p₁.1 ∧ py₁.1 = p₂.1) ∧ py₂.1 ≠ x.1) ∧
      ((dy₀ = p₁.2 ∧ py₁.2 = p₂.2) ∧ py₂.2 ≠ d₀) ↔ _
  refine ⟨fun ⟨⟨⟨hf0, hf1⟩, hfn⟩, ⟨⟨hs0, hs1⟩, hsn⟩⟩ ↦ ?_,
    fun ⟨hy1, hy2, hy3, hfn, hsn⟩ ↦ ?_⟩
  · have hy2 : y.2.1 = diffBit p₁.1 p₁.2 := by
      have h : nextColor p₁.1 y.2.1 = p₁.2 := by simpa [dy₀, hf0] using hs0
      simpa [diffBit_nextColor] using congrArg (diffBit p₁.1) h
    have hpy₁ : py₁ = p₂ := Prod.ext hf1 hs1
    have hy3 : y.2.2.1 = x.2.2.2 := by
      have hstep : stepPair p₁.1 p₁.2 y.2.2.1 = stepPair p₁.1 p₁.2 x.2.2.2 := by
        simpa [py₁, hf0, hs0, p₂] using hpy₁
      simpa [unstepPair_stepPair hp₁] using congrArg (fun q ↦ unstepPair p₁.1 p₁.2 q.1 q.2) hstep
    have hpy₂ : py₂ = stepPair p₂.1 p₂.2 y.2.2.2 := by simp [py₂, hpy₁]
    exact ⟨hf0, hy2, hy3, hpy₂ ▸ hfn, hpy₂ ▸ hsn⟩
  · have hdy₀ : dy₀ = p₁.2 := by simp [dy₀, hy1, hy2, nextColor_diffBit hp₁.symm]
    have hpy₁ : py₁ = p₂ := by simp [py₁, hy1, hdy₀, hy3, p₂]
    have hpy₂ : py₂ = stepPair p₂.1 p₂.2 y.2.2.2 := by simp [py₂, hpy₁]
    exact ⟨⟨⟨hy1, congrArg Prod.fst hpy₁⟩, hpy₂.symm ▸ hfn⟩,
      ⟨⟨hdy₀, congrArg Prod.snd hpy₁⟩, hpy₂.symm ▸ hsn⟩⟩

private def get54 (v : Grid54) (x : Idx54) : ℕ :=
  getP3 (getP3 (getP2 (getP3 v x.1) x.2.1) x.2.2.1) x.2.2.2

private def stepHalf9 (u v w : Grid9) : Grid9 :=
  seqProd (strictNat3 (Nat.add (Nat.add u.1.1 u.1.2.1) u.1.2.2)
    (Nat.add u.2.1.1 u.2.1.2.2) (Nat.add u.2.2.1 u.2.2.2.1)) fun r0 ↦
  seqProd (strictNat3 (Nat.add v.1.1 v.1.2.1) v.2.1.2.2
    (Nat.add (Nat.add v.2.2.1 v.2.2.2.1) v.2.2.2.2)) fun r1 ↦
  seqProd (strictNat3 (Nat.add w.1.1 w.1.2.2)
    (Nat.add (Nat.add w.2.1.1 w.2.1.2.1) w.2.1.2.2) w.2.2.2.1) fun r2 ↦ (r0, r1, r2)

private def stepBlock18 (n p : Grid18) : Grid18 :=
  seqProd (stepHalf9 n.2 n.1 p.1) fun h0 ↦ seqProd (stepHalf9 p.1 p.2 n.2) fun h1 ↦ (h0, h1)

private def stepGrid54 (v : Grid54) : Grid54 :=
  seqProd (stepBlock18 v.2.1 v.2.2) fun b0 ↦
  seqProd (stepBlock18 v.2.2 v.1) fun b1 ↦
  seqProd (stepBlock18 v.1 v.2.1) fun b2 ↦ (b0, b1, b2)

private lemma get54_stepGrid54 (v : Grid54) (x : Idx54) :
    get54 (stepGrid54 v) x =
      let d₀ := nextColor x.1 x.2.1; let p₁ := stepPair x.1 d₀ x.2.2.1
      let p₂ := stepPair p₁.1 p₁.2 x.2.2.2; let sb := diffBit p₁.1 p₁.2
      ∑ t₃ : Fin 3, let p₃ := stepPair p₂.1 p₂.2 t₃
        if p₃.1 ≠ x.1 ∧ p₃.2 ≠ d₀ then get54 v (p₁.1, sb, x.2.2.2, t₃) else 0 := by
  dsimp only; rw [Fin.sum_univ_three, add3_ite]; rcases x with ⟨a₀, s₀, t₁, t₂⟩
  fin_cases a₀ <;> fin_cases s₀ <;>
    simp only [get54, getP3, getP2, stepGrid54, stepBlock18, stepHalf9, seqProd_eq,
      strictNat3_eq] <;>
    fin_cases t₁ <;> fin_cases t₂ <;> rfl

private def iterGrid54 (m : ℕ) (v : Grid54) : Grid54 :=
  Nat.rec v (fun _ w ↦ seqProd w stepGrid54) m

private def unitGrid9 (t₁ t₂ : Fin 3) : Grid9 :=
  let r := if t₂.val = 0 then (1, 0, 0) else if t₂.val = 1 then (0, 1, 0) else (0, 0, 1)
  let z := (0, 0, 0)
  if t₁.val = 0 then (r, z, z) else if t₁.val = 1 then (z, r, z) else (z, z, r)

private def unitGrid54 (z : Idx54) : Grid54 :=
  let g := unitGrid9 z.2.2.1 z.2.2.2
  let z9 : Grid9 := ((0, 0, 0), (0, 0, 0), (0, 0, 0))
  let b : Grid18 := if z.2.1.val = 0 then (g, z9) else (z9, g)
  let z18 : Grid18 := (z9, z9)
  if z.1.val = 0 then (b, z18, z18) else if z.1.val = 1 then (z18, b, z18) else (z18, z18, b)

private lemma get54_unitGrid54 (x : Idx54) (t₁ t₂ : Fin 3) :
    get54 (unitGrid54 (0, 0, t₁, t₂)) x = if x = (0, 0, t₁, t₂) then 1 else 0 := by
  rcases x with ⟨a₀, s₀, x₁, x₂⟩
  fin_cases a₀ <;> fin_cases s₀ <;> (revert x₁ x₂ t₁ t₂; decide)

private lemma pairedShiftMatrix_pow_eq_iterGrid54 (m : ℕ) (x : Idx54) (t₁ t₂ : Fin 3) :
    ((pairedShiftMatrix 3 3) ^ m) (equivPaired54 x) (equivPaired54 (0, 0, t₁, t₂)) =
      (get54 (iterGrid54 m (unitGrid54 (0, 0, t₁, t₂))) x : ℤ) := by
  induction m generalizing x with
  | zero =>
    have h0 : iterGrid54 0 (unitGrid54 (0, 0, t₁, t₂)) = unitGrid54 (0, 0, t₁, t₂) := rfl
    rw [pow_zero, h0, get54_unitGrid54, Matrix.one_apply]
    by_cases h : x = (0, 0, t₁, t₂) <;> simp [h]
  | succ m ih =>
    have hsucc : iterGrid54 (m + 1) (unitGrid54 (0, 0, t₁, t₂)) =
        stepGrid54 (iterGrid54 m (unitGrid54 (0, 0, t₁, t₂))) := seqProd_eq _ _
    rw [pow_succ', Matrix.mul_apply, hsucc, get54_stepGrid54, ← equivPaired54.sum_comp]
    simp_rw [pairedShiftMatrix_apply, ih, pairedWindowStep_equivPaired54, Fintype.sum_prod_type]
    set d₀ := nextColor x.1 x.2.1; set p₁ := stepPair x.1 d₀ x.2.2.1
    rw [Finset.sum_eq_single p₁.1, Finset.sum_eq_single (diffBit p₁.1 p₁.2),
      Finset.sum_eq_single x.2.2.2]
    · simp only [true_and, one_mul, zero_mul, ite_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    · intro r₁ _ hr₁; simp [hr₁]
    · simp
    · intro s₀ _ hs₀; simp [hs₀]
    · simp
    · intro a₀ _ ha₀; simp [ha₀]
    · simp

private def colorPerm (a₀ : Fin 3) (s₀ : Fin 2) : Fin 3 → Fin 3 :=
  ![a₀, nextColor a₀ s₀, thirdColor a₀ (nextColor a₀ s₀)]

private def colorPermEquiv (a₀ : Fin 3) (s₀ : Fin 2) : Fin 3 ≃ Fin 3 :=
  ⟨colorPerm a₀ s₀, fun c ↦ if c = a₀ then 0 else if c = nextColor a₀ s₀ then 1 else 2,
    fun c ↦ by revert a₀ s₀ c; decide, fun c ↦ by revert a₀ s₀ c; decide⟩

private def mapLegal (e : Fin 3 ≃ Fin 3) (w : LegalWindow 3 3) : LegalWindow 3 3 :=
  ⟨fun j ↦ e (w j), fun i hi h ↦ w.adj_ne i hi (e.injective h)⟩

private def mapPairedEquiv (e : Fin 3 ≃ Fin 3) : PairedWindow 3 3 ≃ PairedWindow 3 3 where
  toFun p := ⟨mapLegal e p.fst, mapLegal e p.snd, fun j h ↦ p.compat j (e.injective h)⟩
  invFun p := ⟨mapLegal e.symm p.fst, mapLegal e.symm p.snd,
    fun j h ↦ p.compat j (e.symm.injective h)⟩
  left_inv p := by ext j <;> simp [mapLegal]
  right_inv p := by ext j <;> simp [mapLegal]

private lemma pairedShiftMatrix_pow_mapPairedEquiv (e : Fin 3 ≃ Fin 3) (m : ℕ)
    (p p' : PairedWindow 3 3) :
    ((pairedShiftMatrix 3 3) ^ m) (mapPairedEquiv e p) (mapPairedEquiv e p') =
      ((pairedShiftMatrix 3 3) ^ m) p p' := by
  have hstep : ∀ q q', pairedWindowStep (mapPairedEquiv e q) (mapPairedEquiv e q') ↔
      pairedWindowStep q q' := fun q q' ↦ by
    have h23 : (2 : ℕ) ≤ 3 := by decide
    simp [h23, mapPairedEquiv, mapLegal, e.injective.eq_iff]
  induction m generalizing p with
  | zero => simp only [pow_zero, Matrix.one_apply, (mapPairedEquiv e).injective.eq_iff]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, ← (mapPairedEquiv e).sum_comp]
    simp_rw [pairedShiftMatrix_apply, hstep, ih]

private lemma pairedSwap_mapPairedEquiv (e : Fin 3 ≃ Fin 3) (p : PairedWindow 3 3) :
    pairedSwap (mapPairedEquiv e p) = mapPairedEquiv e (pairedSwap p) := by
  ext j <;> simp [mapPairedEquiv, mapLegal]

private lemma colorPerm_stepPair (a₀ : Fin 3) (s₀ : Fin 2) {a d : Fin 3} (had : a ≠ d)
    (t : Fin 3) :
    stepPair (colorPerm a₀ s₀ a) (colorPerm a₀ s₀ d) t =
      (colorPerm a₀ s₀ (stepPair a d t).1, colorPerm a₀ s₀ (stepPair a d t).2) := by
  revert a₀ s₀ a d t; decide

private lemma mapPairedEquiv_canon (a₀ : Fin 3) (s₀ : Fin 2) (t₁ t₂ : Fin 3) :
    mapPairedEquiv (colorPermEquiv a₀ s₀) (equivPaired54 (0, 0, t₁, t₂)) =
      equivPaired54 (a₀, s₀, t₁, t₂) := by
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hc0 : colorPerm a₀ s₀ 0 = a₀ := rfl
  have hc1_0 : colorPerm a₀ s₀ 1 = nextColor a₀ s₀ := rfl
  have hn00 : nextColor 0 0 = 1 := rfl
  have hstep1 : stepPair a₀ (nextColor a₀ s₀) t₁ =
      (colorPerm a₀ s₀ (stepPair 0 1 t₁).1, colorPerm a₀ s₀ (stepPair 0 1 t₁).2) := by
    simpa only [hc0, hc1_0] using colorPerm_stepPair a₀ s₀ hne01 t₁
  have hstep2 := colorPerm_stepPair a₀ s₀ (stepPair_valid hne01 t₁).2.2 t₂
  ext j <;> (fin_cases j <;>
    simp [mapPairedEquiv, mapLegal, colorPermEquiv, equivPaired54, mkPaired54,
      hn00, hc0, hc1_0, hstep1, hstep2])

private def swapStepBit (t : Fin 3) : Fin 3 :=
  match t.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨1, by decide⟩

private lemma stepPair_swapStepBit {a d : Fin 3} (had : a ≠ d) (t : Fin 3) :
    stepPair d a (swapStepBit t) = ((stepPair a d t).2, (stepPair a d t).1) := by
  revert a d t; decide

private lemma equivPaired54_swap_canon (t₁ t₂ : Fin 3) :
    equivPaired54 (1, 1, swapStepBit t₁, swapStepBit t₂) =
      pairedSwap (equivPaired54 (0, 0, t₁, t₂)) := by
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hs1 := stepPair_swapStepBit hne01 t₁
  have hs2 := stepPair_swapStepBit (stepPair_valid hne01 t₁).2.2 t₂
  have hnext : nextColor 1 1 = 0 := rfl
  have hnext0 : nextColor 0 0 = 1 := rfl
  ext j <;> (fin_cases j <;> simp [equivPaired54, mkPaired54, hnext, hnext0, hs1, hs2])

/-- Fast computable sparse dynamic-programming evaluator for
`pairedTraceSeq m = (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace`, running the
`54`-state `≤ 3`-successor shift operator from the `9` canonical $S_3$-orbit representatives. -/
@[expose]
def pairedTraceDP (m : ℕ) : ℤ :=
  let G9 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  let G18 := G9 × G9
  let G54 := G18 × G18 × G18
  let fn {β : Type} (x : ℕ) (k : ℕ → β) : β := Nat.casesOn x (k 0) fun n ↦ k (Nat.add n 1)
  let sp {α₁ α₂ β : Type} (p : α₁ × α₂) (k : α₁ × α₂ → β) : β :=
    Prod.casesOn p fun x y ↦ k (x, y)
  let s3 (a b c : ℕ) : ℕ × ℕ × ℕ := fn a fun x ↦ fn b fun y ↦ fn c fun z ↦ (x, y, z)
  let sh (u v w : G9) : G9 :=
    sp (s3 (Nat.add (Nat.add u.1.1 u.1.2.1) u.1.2.2)
      (Nat.add u.2.1.1 u.2.1.2.2) (Nat.add u.2.2.1 u.2.2.2.1)) fun r0 ↦
    sp (s3 (Nat.add v.1.1 v.1.2.1) v.2.1.2.2
      (Nat.add (Nat.add v.2.2.1 v.2.2.2.1) v.2.2.2.2)) fun r1 ↦
    sp (s3 (Nat.add w.1.1 w.1.2.2)
      (Nat.add (Nat.add w.2.1.1 w.2.1.2.1) w.2.1.2.2) w.2.2.2.1) fun r2 ↦ (r0, r1, r2)
  let sb (n p : G18) : G18 := sp (sh n.2 n.1 p.1) fun h0 ↦ sp (sh p.1 p.2 n.2) fun h1 ↦ (h0, h1)
  let sg (v : G54) : G54 := sp (sb v.2.1 v.2.2) fun b0 ↦
    sp (sb v.2.2 v.1) fun b1 ↦ sp (sb v.1 v.2.1) fun b2 ↦ (b0, b1, b2)
  let z3 : ℕ × ℕ × ℕ := (0, 0, 0); let z9 : G9 := (z3, z3, z3); let z18 : G18 := (z9, z9)
  let p3 {α : Type} (p : α × α × α) (i : ℕ) : α :=
    if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  let run (t₁ t₂ s₁ s₂ : ℕ) : ℕ :=
    let r : ℕ × ℕ × ℕ := if t₂ = 0 then (1, 0, 0) else if t₂ = 1 then (0, 1, 0) else (0, 0, 1)
    let g : G9 := if t₁ = 0 then (r, z3, z3) else if t₁ = 1 then (z3, r, z3) else (z3, z3, r)
    let st : G54 := @Nat.rec (fun _ ↦ G54) ((g, z9), z18, z18) (fun _ w ↦ sp w sg) m
    p3 (p3 st.2.1.2 s₁) s₂
  6 * (((run 0 0 0 0 + run 0 1 0 2 + run 0 2 0 1) +
    (run 1 0 2 0 + run 1 1 2 2 + run 1 2 2 1) +
    (run 2 0 1 0 + run 2 1 1 2 + run 2 2 1 1) : ℕ) : ℤ)

/-- For every `m : ℕ`, `pairedTraceDP m` equals the matrix trace `pairedTraceSeq m`. -/
theorem pairedTraceDP_eq_pairedTraceSeq (m : ℕ) :
    pairedTraceDP m = pairedTraceSeq m := by
  rw [pairedTraceSeq_def, Matrix.trace]
  have hmul : ∀ p : PairedWindow 3 3,
      (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).diag p =
        ((pairedShiftMatrix 3 3) ^ m) (pairedSwap p) p := fun p ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (pairedSwap p)]
    · simp
    · intro q _ hq; simp [hq.symm]
    · simp
  simp_rw [hmul]; rw [← equivPaired54.sum_comp]
  have horbit : ∀ x : Idx54,
      ((pairedShiftMatrix 3 3) ^ m) (pairedSwap (equivPaired54 x)) (equivPaired54 x) =
        (get54 (iterGrid54 m (unitGrid54 (0, 0, x.2.2.1, x.2.2.2)))
          (1, 1, swapStepBit x.2.2.1, swapStepBit x.2.2.2) : ℤ) := fun ⟨a₀, s₀, t₁, t₂⟩ ↦ by
    calc ((pairedShiftMatrix 3 3) ^ m) (pairedSwap (equivPaired54 (a₀, s₀, t₁, t₂)))
            (equivPaired54 (a₀, s₀, t₁, t₂))
        = ((pairedShiftMatrix 3 3) ^ m)
            (mapPairedEquiv (colorPermEquiv a₀ s₀) (pairedSwap (equivPaired54 (0, 0, t₁, t₂))))
            (mapPairedEquiv (colorPermEquiv a₀ s₀) (equivPaired54 (0, 0, t₁, t₂))) := by
          rw [← mapPairedEquiv_canon, pairedSwap_mapPairedEquiv]
      _ = ((pairedShiftMatrix 3 3) ^ m) (pairedSwap (equivPaired54 (0, 0, t₁, t₂)))
            (equivPaired54 (0, 0, t₁, t₂)) := pairedShiftMatrix_pow_mapPairedEquiv _ _ _ _
      _ = ((pairedShiftMatrix 3 3) ^ m) (equivPaired54 (1, 1, swapStepBit t₁, swapStepBit t₂))
            (equivPaired54 (0, 0, t₁, t₂)) := by rw [equivPaired54_swap_canon]
      _ = _ := pairedShiftMatrix_pow_eq_iterGrid54 _ _ _ _
  simp_rw [horbit, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  have hdp : pairedTraceDP m =
      (let run (t₁ t₂ : Fin 3) : ℕ :=
        get54 (iterGrid54 m (unitGrid54 (0, 0, t₁, t₂))) (1, 1, swapStepBit t₁, swapStepBit t₂)
      6 * (((run 0 0 + run 0 1 + run 0 2) + (run 1 0 + run 1 1 + run 1 2) +
        (run 2 0 + run 2 1 + run 2 2) : ℕ) : ℤ)) := rfl
  rw [hdp]; push_cast; ring

/-- Exact trace table for `pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m` at
`m = 3, 4, ..., 17` (`i : Fin 15` indexing `n = 2 * i.val + 6`), matching OEIS A383733. -/
theorem pairedWindowTrace_even_table (i : Fin 15) :
    (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ (i.val + 3)).trace =
      oeisA383733Table ⟨2 * i.val, by omega⟩ := by
  rw [← pairedTraceSeq_def, ← pairedTraceDP_eq_pairedTraceSeq]; revert i; decide

private def collectGrid54 (t₁ t₂ : Fin 3) (k : ℕ) : Grid54 × List ℕ :=
  let g0 := unitGrid54 (0, 0, t₁, t₂)
  let rd (st : Grid54) : ℕ := get54 st (1, 1, swapStepBit t₁, swapStepBit t₂)
  @Nat.rec (fun _ ↦ Grid54 × List ℕ) (g0, [rd g0])
    (fun _ p ↦ let g' := seqProd p.1 stepGrid54; (g', rd g' :: p.2)) k

private lemma collectGrid54_fst (t₁ t₂ : Fin 3) (k : ℕ) :
    (collectGrid54 t₁ t₂ k).1 = iterGrid54 k (unitGrid54 (0, 0, t₁, t₂)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change seqProd (collectGrid54 t₁ t₂ k).1 stepGrid54 =
      seqProd (iterGrid54 k (unitGrid54 (0, 0, t₁, t₂))) stepGrid54
    rw [ih]

private lemma collectGrid54_length (t₁ t₂ : Fin 3) (k : ℕ) :
    (collectGrid54 t₁ t₂ k).2.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (collectGrid54 t₁ t₂ k).2.length + 1 = k + 1 + 1
    rw [ih]

private lemma getElem?_reverse_collectGrid54 (t₁ t₂ : Fin 3) :
    ∀ k j : ℕ, j ≤ k →
      (collectGrid54 t₁ t₂ k).2.reverse[j]? =
        some (get54 (iterGrid54 j (unitGrid54 (0, 0, t₁, t₂)))
          (1, 1, swapStepBit t₁, swapStepBit t₂))
  | 0, j, hj => by
    obtain rfl : j = 0 := by omega
    rfl
  | k + 1, j, hj => by
    have hrev : (collectGrid54 t₁ t₂ (k + 1)).2.reverse =
        (collectGrid54 t₁ t₂ k).2.reverse ++
          [get54 (seqProd (collectGrid54 t₁ t₂ k).1 stepGrid54)
            (1, 1, swapStepBit t₁, swapStepBit t₂)] := by
      change (get54 (seqProd (collectGrid54 t₁ t₂ k).1 stepGrid54)
        (1, 1, swapStepBit t₁, swapStepBit t₂) :: (collectGrid54 t₁ t₂ k).2).reverse = _
      rw [List.reverse_cons]
    have hlen : (collectGrid54 t₁ t₂ k).2.reverse.length = k + 1 := by
      rw [List.length_reverse, collectGrid54_length]
    rw [hrev]
    by_cases hjk : j ≤ k
    · rw [List.getElem?_append_left (by omega)]
      exact getElem?_reverse_collectGrid54 t₁ t₂ k j hjk
    · obtain rfl : j = k + 1 := by omega
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, collectGrid54_fst]
      rfl

private lemma getElem?_zipWith_add {xs ys : List ℕ} {j a b : ℕ}
    (hx : xs[j]? = some a) (hy : ys[j]? = some b) :
    (List.zipWith Nat.add xs ys)[j]? = some (a + b) := by
  simp [List.getElem?_zipWith, hx, hy, Nat.add_eq]

/-- Single-pass `54`-state sparse orbit evaluator returning the exact prefix list
`[pairedTraceSeq 0, pairedTraceSeq 1, ..., pairedTraceSeq k]`. -/
@[expose]
def pairedTracePrefix (k : ℕ) : List ℤ :=
  let G9 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  let G18 := G9 × G9
  let G54 := G18 × G18 × G18
  let fn {β : Type} (x : ℕ) (f : ℕ → β) : β := Nat.casesOn x (f 0) fun n ↦ f (Nat.add n 1)
  let sp {α₁ α₂ β : Type} (p : α₁ × α₂) (f : α₁ × α₂ → β) : β :=
    Prod.casesOn p fun x y ↦ f (x, y)
  let s3 (a b c : ℕ) : ℕ × ℕ × ℕ := fn a fun x ↦ fn b fun y ↦ fn c fun z ↦ (x, y, z)
  let sh (u v w : G9) : G9 :=
    sp (s3 (Nat.add (Nat.add u.1.1 u.1.2.1) u.1.2.2)
      (Nat.add u.2.1.1 u.2.1.2.2) (Nat.add u.2.2.1 u.2.2.2.1)) fun r0 ↦
    sp (s3 (Nat.add v.1.1 v.1.2.1) v.2.1.2.2
      (Nat.add (Nat.add v.2.2.1 v.2.2.2.1) v.2.2.2.2)) fun r1 ↦
    sp (s3 (Nat.add w.1.1 w.1.2.2)
      (Nat.add (Nat.add w.2.1.1 w.2.1.2.1) w.2.1.2.2) w.2.2.2.1) fun r2 ↦ (r0, r1, r2)
  let sb (n p : G18) : G18 := sp (sh n.2 n.1 p.1) fun h0 ↦ sp (sh p.1 p.2 n.2) fun h1 ↦ (h0, h1)
  let sg (v : G54) : G54 := sp (sb v.2.1 v.2.2) fun b0 ↦
    sp (sb v.2.2 v.1) fun b1 ↦ sp (sb v.1 v.2.1) fun b2 ↦ (b0, b1, b2)
  let z3 : ℕ × ℕ × ℕ := (0, 0, 0); let z9 : G9 := (z3, z3, z3); let z18 : G18 := (z9, z9)
  let p3 {α : Type} (p : α × α × α) (i : ℕ) : α :=
    if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  let col (t₁ t₂ s₁ s₂ : ℕ) : List ℕ :=
    let r : ℕ × ℕ × ℕ := if t₂ = 0 then (1, 0, 0) else if t₂ = 1 then (0, 1, 0) else (0, 0, 1)
    let g : G9 := if t₁ = 0 then (r, z3, z3) else if t₁ = 1 then (z3, r, z3) else (z3, z3, r)
    let g0 : G54 := ((g, z9), z18, z18)
    let rd (st : G54) : ℕ := p3 (p3 st.2.1.2 s₁) s₂
    let out : G54 × List ℕ := @Nat.rec (fun _ ↦ G54 × List ℕ) (g0, [rd g0])
      (fun _ p ↦ let g' := sp p.1 sg; (g', rd g' :: p.2)) k
    out.2.reverse
  let z := List.zipWith Nat.add
  let l0 := z (z (col 0 0 0 0) (col 0 1 0 2)) (col 0 2 0 1)
  let l1 := z (z (col 1 0 2 0) (col 1 1 2 2)) (col 1 2 2 1)
  let l2 := z (z (col 2 0 1 0) (col 2 1 1 2)) (col 2 2 1 1)
  (z (z l0 l1) l2).map (fun v : ℕ ↦ (6 : ℤ) * (v : ℤ))

/-- Every entry `j ≤ k` of `pairedTracePrefix k` equals `pairedTraceSeq j`. -/
theorem getElem?_pairedTracePrefix {k j : ℕ} (hj : j ≤ k) :
    (pairedTracePrefix k)[j]? = some (pairedTraceSeq j) := by
  let run (t₁ t₂ : Fin 3) : ℕ :=
    get54 (iterGrid54 j (unitGrid54 (0, 0, t₁, t₂))) (1, 1, swapStepBit t₁, swapStepBit t₂)
  have hdef : pairedTracePrefix k =
      let r (t₁ t₂ : Fin 3) := (collectGrid54 t₁ t₂ k).2.reverse
      let z := List.zipWith Nat.add
      let l0 := z (z (r 0 0) (r 0 1)) (r 0 2)
      let l1 := z (z (r 1 0) (r 1 1)) (r 1 2)
      let l2 := z (z (r 2 0) (r 2 1)) (r 2 2)
      (z (z l0 l1) l2).map (fun v : ℕ ↦ (6 : ℤ) * (v : ℤ)) := rfl
  rw [hdef, List.getElem?_map]
  have h00 := getElem?_reverse_collectGrid54 0 0 k j hj
  have h01 := getElem?_reverse_collectGrid54 0 1 k j hj
  have h02 := getElem?_reverse_collectGrid54 0 2 k j hj
  have h10 := getElem?_reverse_collectGrid54 1 0 k j hj
  have h11 := getElem?_reverse_collectGrid54 1 1 k j hj
  have h12 := getElem?_reverse_collectGrid54 1 2 k j hj
  have h20 := getElem?_reverse_collectGrid54 2 0 k j hj
  have h21 := getElem?_reverse_collectGrid54 2 1 k j hj
  have h22 := getElem?_reverse_collectGrid54 2 2 k j hj
  have hsum := getElem?_zipWith_add (getElem?_zipWith_add
    (getElem?_zipWith_add (getElem?_zipWith_add h00 h01) h02)
    (getElem?_zipWith_add (getElem?_zipWith_add h10 h11) h12))
    (getElem?_zipWith_add (getElem?_zipWith_add h20 h21) h22)
  rw [hsum]
  simp only [Option.map_some, Option.some.injEq]
  have hdp : pairedTraceDP j =
      6 * (((run 0 0 + run 0 1 + run 0 2) + (run 1 0 + run 1 1 + run 1 2) +
        (run 2 0 + run 2 1 + run 2 2) : ℕ) : ℤ) := rfl
  rw [← pairedTraceDP_eq_pairedTraceSeq, hdp]

end SparseTraceTable

/-! ### Airline Hub Gate Assignment and Graph-Family Comparisons -/

section SchedulingAndComparisons

/-- Explicit conflict-free `3`-gate assignment for `n = 20` time slots and `3`-hour spacing
(`A = 0, B = 1, C = 2`). -/
def airlineGateAssignment : (circularChordGraph 20 3).Coloring (Fin 3) :=
  Coloring.mk (fun v ↦
      (![0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2] : Fin 20 → Fin 3)
        ⟨v.val, ZMod.val_lt v⟩) (by
    let g : ZMod 20 → Fin 3 := fun v ↦
      (![0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2] : Fin 20 → Fin 3)
        ⟨v.val, ZMod.val_lt v⟩
    have hlocal : ∀ u : ZMod 20, g u ≠ g (u + 1) ∧ g u ≠ g (u + 3) ∧ g u ≠ g (u + 10) := by
      decide
    intro u v huv
    rcases (circularChordGraph_adj 20 3 u v).mp huv with ⟨_, h | h | h | h | ⟨_, h | h⟩⟩
    · exact h ▸ (hlocal u).1
    · exact (h ▸ (hlocal v).1).symm
    · exact h ▸ (hlocal u).2.1
    · exact (h ▸ (hlocal v).2.1).symm
    · exact h ▸ (hlocal u).2.2
    · exact (h ▸ (hlocal v).2.2).symm)

@[simp]
theorem airlineGateAssignment_apply (v : ZMod 20) :
    airlineGateAssignment v =
      (![0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2] : Fin 20 → Fin 3)
        ⟨v.val, ZMod.val_lt v⟩ := by rfl

/-- `circularChordGraph 20 3` is `3`-colorable, witnessed by `airlineGateAssignment`. -/
theorem colorable_circularChordGraph_twenty_three : (circularChordGraph 20 3).Colorable 3 :=
  ⟨airlineGateAssignment⟩

/-- The chromatic number of `circularChordGraph 20 3` is `3`. -/
theorem chromaticNumber_circularChordGraph_twenty_three :
    (circularChordGraph 20 3).chromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_circularChordGraph_twenty_three,
    not_colorable_two_circularChordGraph_of_four_dvd (by omega) (by omega)⟩

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` has chromatic number `2` if `n` is even and
`3` if `n` is odd. -/
theorem chromaticNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).chromaticNumber = if Even n then 2 else 3 := by
  have heval1 : ((cycleGraph n).chromaticPolynomial).eval ((1 : ℕ) : ℤ) = 0 := by
    rw [PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph hn]
    simp [zero_pow (by omega : n ≠ 0)]
  have hge2 : (2 : ℕ∞) ≤ (cycleGraph n).chromaticNumber :=
    Order.add_one_le_of_lt
      (PaperLib.SimpleGraph.lt_chromaticNumber_iff_eval_chromaticPolynomial_eq_zero.mpr heval1)
  split_ifs with heven
  · refine le_antisymm ?_ hge2
    change (cycleGraph n).chromaticNumber ≤ (2 : ℕ)
    rw [PaperLib.SimpleGraph.chromaticNumber_le_iff_eval_chromaticPolynomial_pos,
      PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph hn]
    simp [Even.neg_one_pow heven]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have heval2 : ((cycleGraph n).chromaticPolynomial).eval ((2 : ℕ) : ℤ) = 0 := by
      rw [PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph hn]
      simp [Odd.neg_one_pow hodd]
    have hge3 : (3 : ℕ∞) ≤ (cycleGraph n).chromaticNumber := show ((2 : ℕ∞) + 1) ≤ _ from
      Order.add_one_le_of_lt
        (PaperLib.SimpleGraph.lt_chromaticNumber_iff_eval_chromaticPolynomial_eq_zero.mpr heval2)
    refine le_antisymm ?_ hge3
    change (cycleGraph n).chromaticNumber ≤ (3 : ℕ)
    rw [PaperLib.SimpleGraph.chromaticNumber_le_iff_eval_chromaticPolynomial_pos,
      PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph hn]
    simp only [Nat.cast_ofNat, eval_add, eval_pow, eval_sub, eval_X, eval_one, eval_mul,
      Odd.neg_one_pow hodd]
    have hpow : (8 : ℤ) ≤ (2 : ℤ) ^ n :=
      (show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hn)
    norm_num at hpow ⊢; omega

/-- The complete graph `⊤ : SimpleGraph (Fin n)` on `n` vertices has chromatic number `n`. -/
theorem chromaticNumber_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).chromaticNumber = n := by
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]

/-- Evaluating the chromatic polynomial of the complete graph `⊤ : SimpleGraph (Fin n)` at `n`
yields `n!`. -/
theorem eval_chromaticPolynomial_top_fin_self (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).chromaticPolynomial).eval (n : ℤ) = (Nat.factorial n : ℤ) := by
  rw [chromaticPolynomial_top, Fintype.card_fin, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_self]

/-- Explicit proper `3`-coloring of the Petersen graph `SimpleGraph.petersenGraph`. -/
def petersenGraphThreeColoring : SimpleGraph.petersenGraph.Coloring (Fin 3) :=
  Coloring.mk
    (fun x ↦ if x.2 then ![1, 2, 2, 0, 0] x.1 else ![0, 1, 0, 1, 2] x.1)
    (by
      intro x y hxy
      rcases x with ⟨i, b₁⟩
      rcases y with ⟨j, b₂⟩
      fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> revert hxy <;> decide)

@[simp]
theorem petersenGraphThreeColoring_apply (x : Fin 5 × Bool) :
    petersenGraphThreeColoring x =
      if x.2 then ![1, 2, 2, 0, 0] x.1 else ![0, 1, 0, 1, 2] x.1 := by rfl

/-- `SimpleGraph.petersenGraph` is `3`-colorable. -/
theorem colorable_petersenGraph_three : SimpleGraph.petersenGraph.Colorable 3 :=
  ⟨petersenGraphThreeColoring⟩

/-- `SimpleGraph.petersenGraph` is not `2`-colorable because its outer `5`-cycle embeds
`cycleGraph 5`. -/
theorem not_colorable_two_petersenGraph : ¬ SimpleGraph.petersenGraph.Colorable 2 := by
  rintro ⟨c⟩
  have hom : cycleGraph 5 →g SimpleGraph.petersenGraph :=
    ⟨fun i ↦ (i, false), fun {i j} hij ↦ by revert i j hij; decide⟩
  exact PaperLib.SimpleGraph.cycleGraph_five_not_colorable_two ⟨c.comp hom⟩

/-- The Petersen graph has chromatic number `3` (Table 3, line 615). -/
theorem chromaticNumber_petersenGraph : SimpleGraph.petersenGraph.chromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_petersenGraph_three, not_colorable_two_petersenGraph⟩

/-- The Möbius ladder $M_n$ on `ZMod (2 * n)`, consisting of the `2n`-cycle steps `±1` together
with the opposite rungs `u ↔ u + n` (Table 3, line 616). -/
def mobiusLadderGraph (n : ℕ) : SimpleGraph (ZMod (2 * n)) where
  Adj u v := u ≠ v ∧
    (v = u + 1 ∨ u = v + 1 ∨ v = u + (n : ZMod (2 * n)) ∨ u = v + (n : ZMod (2 * n)))
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem mobiusLadderGraph_adj (n : ℕ) (u v : ZMod (2 * n)) :
    (mobiusLadderGraph n).Adj u v ↔
      u ≠ v ∧
        (v = u + 1 ∨ u = v + 1 ∨ v = u + (n : ZMod (2 * n)) ∨ u = v + (n : ZMod (2 * n))) := by
  rfl

/-- Computable decidability of adjacency in `mobiusLadderGraph n`. -/
instance instDecidableRelMobiusLadderGraphAdj (n : ℕ) :
    DecidableRel (mobiusLadderGraph n).Adj := fun u v ↦
  decidable_of_iff _ (mobiusLadderGraph_adj n u v).symm

/-- `mobiusLadderGraph n` is the circulant graph on `ZMod (2 * n)` with jump set `{1, n}`. -/
theorem mobiusLadderGraph_eq_circulantGraph (n : ℕ) :
    mobiusLadderGraph n = circulantGraph {(1 : ZMod (2 * n)), (n : ZMod (2 * n))} := by
  ext u v
  simp only [mobiusLadderGraph_adj, circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  grind

/-- `mobiusLadderGraph 2` equals the complete graph `K_4` on `ZMod 4`, so `χ(M_2) = 4`. -/
theorem chromaticNumber_mobiusLadderGraph_two :
    (mobiusLadderGraph 2).chromaticNumber = 4 := by
  have htop : mobiusLadderGraph 2 = ⊤ := by ext u v; revert u v; decide
  rw [htop, SimpleGraph.chromaticNumber_top, ZMod.card]; norm_num

private lemma zmod_two_mul_add_val {n : ℕ} [NeZero (2 * n)] (u : ZMod (2 * n)) (a : ℕ) :
    (u + (a : ZMod (2 * n))).val = (u.val + a) % (2 * n) := by
  calc (u + (a : ZMod (2 * n))).val = ((u.val + a : ℕ) : ZMod (2 * n)).val := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
    _ = (u.val + a) % (2 * n) := ZMod.val_natCast (2 * n) (u.val + a)

/-- For odd `n ≥ 3`, `mobiusLadderGraph n` is bipartite with `χ(M_n) = 2`. -/
theorem chromaticNumber_mobiusLadderGraph_of_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    (mobiusLadderGraph n).chromaticNumber = 2 := by
  have hne : NeZero (2 * n) := ⟨by omega⟩
  have hcol2 : (mobiusLadderGraph n).Colorable 2 := by
    refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} huv hcol ↦ ?_⟩
    have hmod_eq : u.val % 2 = v.val % 2 := congrArg Fin.val hcol
    have h2 : 2 ∣ 2 * n := ⟨n, rfl⟩
    have hstep : ∀ (x y : ZMod (2 * n)) (a : ℕ), Odd a → y = x + (a : ZMod (2 * n)) →
        x.val % 2 ≠ y.val % 2 := fun x y a ha hy ↦ by
      rw [hy, zmod_two_mul_add_val, Nat.mod_mod_of_dvd _ h2]
      have := Nat.odd_iff.mp ha; omega
    rcases (mobiusLadderGraph_adj n u v).mp huv with ⟨_, h | h | h | h⟩
    · exact hstep u v 1 odd_one (by simpa using h) hmod_eq
    · exact hstep v u 1 odd_one (by simpa using h) hmod_eq.symm
    · exact hstep u v n hn h hmod_eq
    · exact hstep v u n hn h hmod_eq.symm
  refine le_antisymm hcol2.chromaticNumber_le ?_
  refine two_le_chromaticNumber_of_adj (u := (0 : ZMod (2 * n))) (v := (1 : ZMod (2 * n))) ?_
  rw [mobiusLadderGraph_adj]
  refine ⟨?_, Or.inl (by ring)⟩
  intro h01
  have : Fact (1 < 2 * n) := ⟨by omega⟩
  have hval := congrArg ZMod.val h01
  rw [ZMod.val_zero, ZMod.val_one] at hval
  omega

/-- For even `n ≥ 4`, `mobiusLadderGraph n` has chromatic number `3`
(Table 3, line 616). -/
theorem chromaticNumber_mobiusLadderGraph_of_even {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    (mobiusLadderGraph n).chromaticNumber = 3 := by
  have hne : NeZero (2 * n) := ⟨by omega⟩
  have hcol3 : (mobiusLadderGraph n).Colorable 3 := by
    let colNat : ℕ → ℕ := fun x ↦
      if x = n then 2 else if x = 2 * n - 1 then 2 else if x < n then x % 2 else 1 - x % 2
    have hn2 := Nat.even_iff.mp hn
    have hstep : ∀ (u v : ZMod (2 * n)) (d : ℕ), (d = 1 ∨ d = n) →
        v = u + (d : ZMod (2 * n)) → colNat u.val ≠ colNat v.val := by
      intro u v d hd hv hcol
      have hu_lt : u.val < 2 * n := ZMod.val_lt u
      have hv_val : v.val = if u.val + d < 2 * n then u.val + d else u.val + d - 2 * n := by
        rw [hv, zmod_two_mul_add_val]; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by rcases hd with rfl | rfl <;> omega)]
      dsimp only [colNat] at hcol
      rw [hv_val] at hcol
      split_ifs at hcol <;> rcases hd with rfl | rfl <;> omega
    refine ⟨Coloring.mk (fun v ↦ ⟨colNat v.val, by dsimp only [colNat]; split_ifs <;> omega⟩)
      fun {u v} huv hcol ↦ ?_⟩
    have hval : colNat u.val = colNat v.val := congrArg Fin.val hcol
    rcases (mobiusLadderGraph_adj n u v).mp huv with ⟨_, h | h | h | h⟩
    · exact hstep u v 1 (Or.inl rfl) (by simpa using h) hval
    · exact hstep v u 1 (Or.inl rfl) (by simpa using h) hval.symm
    · exact hstep u v n (Or.inr rfl) h hval
    · exact hstep v u n (Or.inr rfl) h hval.symm
  have hnot2 : ¬ (mobiusLadderGraph n).Colorable 2 := by
    rintro ⟨C⟩
    have h10 : (1 : ZMod (2 * n)) ≠ 0 := by
      intro h
      have : Fact (1 < 2 * n) := ⟨by omega⟩
      have hv := congrArg ZMod.val h
      rw [ZMod.val_one, ZMod.val_zero] at hv
      omega
    have hpar : ∀ m : ℕ, (C (m : ZMod (2 * n))).val = ((C 0).val + m) % 2 := by
      intro m
      induction m with
      | zero => simp [Nat.mod_eq_of_lt (C 0).isLt]
      | succ m ih =>
        have hadj : (mobiusLadderGraph n).Adj (m : ZMod (2 * n)) ((m + 1 : ℕ) : ZMod (2 * n)) := by
          rw [mobiusLadderGraph_adj]
          refine ⟨fun h ↦ h10 ?_, Or.inl (by push_cast; ring)⟩
          have h' : (m : ZMod (2 * n)) + 0 = (m : ZMod (2 * n)) + 1 := by
            rw [add_zero]; simpa [Nat.cast_add, Nat.cast_one] using h
          exact (add_left_cancel h').symm
        have hne_col : (C (m : ZMod (2 * n))).val ≠ (C ((m + 1 : ℕ) : ZMod (2 * n))).val :=
          fun hEq ↦ C.valid hadj (Fin.ext hEq)
        have hlt0 := (C (m : ZMod (2 * n))).isLt
        have hlt1 := (C ((m + 1 : ℕ) : ZMod (2 * n))).isLt
        omega
    have hadjn : (mobiusLadderGraph n).Adj 0 (n : ZMod (2 * n)) := by
      rw [mobiusLadderGraph_adj]
      refine ⟨fun h ↦ ?_, Or.inr (Or.inr (Or.inl (by ring)))⟩
      have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hne_col : (C 0).val ≠ (C (n : ZMod (2 * n))).val := fun hEq ↦ C.valid hadjn (Fin.ext hEq)
    have hcn := hpar n
    have hn2 := Nat.even_iff.mp hn
    have hlt0 := (C 0).isLt
    omega
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨hcol3, hnot2⟩

end SchedulingAndComparisons

end Papers.arxiv_2509_05845

end
