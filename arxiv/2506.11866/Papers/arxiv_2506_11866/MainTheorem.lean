module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.MainProof
public import Papers.arxiv_2506_11866.EdgePeeling
public import Papers.arxiv_2506_11866.ChromaticReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems, Corollaries, and Concluding Remarks (`arXiv:2506.11866`)

This module collects all top-level results of `arXiv:2506.11866` ("Antidirected paths in oriented
graphs") under standard Lean axioms:

1. **Theorem 3 & minimum-semidegree specialization**:
   - `forall_isAntipathOfLength_containsCopy_of_lt_minPseudoSemidegree` (`IsAntipathOfLength`
     form of `containsEachAntipathOfLength_of_lt_minPseudoSemidegree`);
   - `containsEachAntipathOfLength_of_lt_minSemidegree` (Abstract bound via `G.minSemidegree`).
2. **Corollary 5**:
   - `containsEachAntipathOfLength_of_arcCount_gt` and
     `forall_isAntipathOfLength_containsCopy_of_arcCount_gt`: every finite oriented graph on `n`
     vertices with strictly more than `(k - 1 + √(k - 3)) * n` arcs (`k ≥ 4`) contains each
     antipath of length `k`.
3. **Corollary 7 (Section 1 `(2k + 2√(k - 3))`-chromatic corollary)**:
   - `containsEachAntipathOfLength_of_le_chromaticNumber`,
     `containsEachAntipathOfLength_of_isChromaticOriented`,
     `containsEachAntipathOfLength_of_ceil_le_chromaticNumber`, and
     `forall_isAntipathOfLength_containsCopy_of_le_chromaticNumber`: on arbitrary (possibly
     infinite) vertex types `V`, every oriented graph whose underlying simple graph has chromatic
     number at least `2k + 2√(k - 3)` (`k ≥ 4`) contains each antipath of length `k`.
4. **Conjecture 1 / Conjecture 2 equivalence & tightness**:
   - `steinAntipathConjecture_iff_steinPseudoSemidegreeAntipathConjecture`: full equivalence between
     `Digraph.SteinAntipathConjecture` and `Digraph.SteinPseudoSemidegreeAntipathConjecture` via
     `doubleCover`;
   - `directedCycleBlowup_tight_for_pseudoSemidegree`: tightness of the `k / 2` threshold for even
     `k = 2b` (`b ≥ 1`) via `Digraph.directedCycleBlowup ℓ b` (`ℓ ≥ 3`).
5. **Concluding Remarks (`k ≤ 11`)**:
   - `containsEachAntipathOfLength_of_le_eleven`: proof of
     `Digraph.SteinPseudoSemidegreeAntipathConjecture` for all `1 ≤ k ≤ 11`.
6. **Non-degenerate intended-domain witnesses**:
   - `witness_mainTheorem_k4`, `witness_corAddario_k4`, `witness_corBurr_k4`.

## Main declarations

- `Papers.arxiv_2506_11866.forall_isAntipathOfLength_containsCopy_of_lt_minPseudoSemidegree`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_of_lt_minSemidegree`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_of_arcCount_gt`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_of_le_chromaticNumber`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_of_isChromaticOriented`
- `Papers.arxiv_2506_11866.steinAntipathConjecture_iff_steinPseudoSemidegreeAntipathConjecture`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_of_le_eleven`
- `Papers.arxiv_2506_11866.witness_mainTheorem_k4`
- `Papers.arxiv_2506_11866.witness_corAddario_k4`
- `Papers.arxiv_2506_11866.witness_corBurr_k4`

## Source correspondence

- `new_main.tex`:
  - Abstract & Section 1, Theorem 3 (`\label{maintheorem}`, lines 50, 86–88):
    `forall_isAntipathOfLength_containsCopy_of_lt_minPseudoSemidegree`,
    `containsEachAntipathOfLength_of_lt_minSemidegree`.
  - Section 1, equivalence between `\label{stein}` and `\label{pseudostein}` (lines 76–80):
    `steinAntipathConjecture_iff_steinPseudoSemidegreeAntipathConjecture`,
    `directedCycleBlowup_tight_for_pseudoSemidegree`.
  - Section 1, Corollary 5 (`\label{cor:addario}`, lines 100–102):
    `containsEachAntipathOfLength_of_arcCount_gt`,
    `forall_isAntipathOfLength_containsCopy_of_arcCount_gt`.
  - Section 1, unlabelled `(2k + 2√(k - 3))`-chromatic corollary (lines 112–114):
    `containsEachAntipathOfLength_of_le_chromaticNumber`,
    `containsEachAntipathOfLength_of_isChromaticOriented`,
    `containsEachAntipathOfLength_of_ceil_le_chromaticNumber`,
    `forall_isAntipathOfLength_containsCopy_of_le_chromaticNumber`.
  - Section 4, Concluding remarks (`k ≤ 11`, line 363):
    `containsEachAntipathOfLength_of_le_eleven`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

/-! ### Section 1: Theorem 3 Forms and Corollaries 5 & 7 -/

section MainResults

/-- `IsAntipathOfLength` formulation of **Theorem 3**: for any integer
`k ≥ 4`, every finite oriented graph `G` with
`((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < minPseudoSemidegree G` contains a copy of every
antipath `P` of length `k`. -/
theorem forall_isAntipathOfLength_containsCopy_of_lt_minPseudoSemidegree.{u, v} {V : Type u}
    [Fintype V] {G : Digraph V} {k : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hpd : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < (minPseudoSemidegree G : ℝ)) :
    ∀ (U : Type v) [Fintype U] (P : Digraph U), IsAntipathOfLength P k → P.ContainsCopy G :=
  containsEachAntipathOfLength_iff_forall_isAntipathOfLength.{u, v}.mp
    (containsEachAntipathOfLength_of_lt_minPseudoSemidegree hk hG hpd)

/-- Abstract specialization of **Theorem 3**: every finite oriented graph
`G` with minimum semidegree strictly exceeding `((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2`
(`k ≥ 4`) contains each antipath of length `k`. -/
theorem containsEachAntipathOfLength_of_lt_minSemidegree {V : Type*} [Fintype V]
    {G : Digraph V} {k : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hdeg : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < (G.minSemidegree : ℝ)) :
    ContainsEachAntipathOfLength G k :=
  containsEachAntipathOfLength_of_lt_minPseudoSemidegree hk hG
    (lt_of_lt_of_le hdeg (Nat.cast_le.mpr G.minSemidegree_le_minPseudoSemidegree))

/-- **Corollary 5**: for any integer `k ≥ 4`, every finite oriented graph
`G` on `n` vertices with strictly more than `(k - 1 + √(k - 3)) * n` arcs contains each antipath
of length `k`. -/
theorem containsEachAntipathOfLength_of_arcCount_gt {V : Type*} [Fintype V] {G : Digraph V}
    {k : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (harc : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) * (Fintype.card V : ℝ) <
      (G.arcCount : ℝ)) :
    ContainsEachAntipathOfLength G k := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : 0 ≤ Real.sqrt ((k : ℝ) - 3) := Real.sqrt_nonneg _
  have hc : 0 ≤ (k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3) := by linarith
  obtain ⟨H, hHle, _, hHpd⟩ := exists_le_minPseudoSemidegree_gt_of_arcCount_gt hc harc
  exact (containsEachAntipathOfLength_of_lt_minPseudoSemidegree hk
    (Digraph.IsOriented.anti hHle hG) hHpd).mono hHle

/-- `IsAntipathOfLength` formulation of **Corollary 5**: every finite
oriented graph `G` with strictly more than `(k - 1 + √(k - 3)) * |V|` arcs (`k ≥ 4`) contains a
copy of every antipath of length `k`. -/
theorem forall_isAntipathOfLength_containsCopy_of_arcCount_gt.{u, v} {V : Type u} [Fintype V]
    {G : Digraph V} {k : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (harc : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) * (Fintype.card V : ℝ) <
      (G.arcCount : ℝ)) :
    ∀ (U : Type v) [Fintype U] (P : Digraph U), IsAntipathOfLength P k → P.ContainsCopy G :=
  containsEachAntipathOfLength_iff_forall_isAntipathOfLength.{u, v}.mp
    (containsEachAntipathOfLength_of_arcCount_gt hk hG harc)

/-- **Corollary 7 (chromatic-number corollary, Section 1)**: on an arbitrary (possibly infinite)
vertex type `V`, if `k ≥ 4`, `G` is oriented, `2 * k + 2 * √(k - 3) ≤ m`, and
`(m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber`, then `G` contains each antipath of length
`k`. -/
theorem containsEachAntipathOfLength_of_le_chromaticNumber {V : Type*} {G : Digraph V}
    {k m : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hm : 2 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 3) ≤ (m : ℝ))
    (hchi : (m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber) :
    ContainsEachAntipathOfLength G k := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : 0 ≤ Real.sqrt ((k : ℝ) - 3) := Real.sqrt_nonneg _
  have hm_pos : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    have : 0 < m := by exact_mod_cast this
    omega
  have hc_lt : 2 * ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) + 1 < (m : ℝ) := by linarith
  obtain ⟨S, _, _, harc⟩ := exists_finset_induce_arcCount_gt_of_chromaticNumber hG hm_pos hc_lt hchi
  exact (containsEachAntipathOfLength_of_arcCount_gt hk (hG.induce (S : Set V)) harc).of_copy
    (Digraph.Copy.induce G (S : Set V))

/-- Exact `IsChromaticOriented` specialization of **Corollary 7**. -/
theorem containsEachAntipathOfLength_of_isChromaticOriented {V : Type*} {G : Digraph V}
    {k m : ℕ} (hk : 4 ≤ k) (hm : 2 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 3) ≤ (m : ℝ))
    (hG : IsChromaticOriented G m) :
    ContainsEachAntipathOfLength G k :=
  containsEachAntipathOfLength_of_le_chromaticNumber hk hG.1 hm hG.2.ge

/-- Ceiling formulation of **Corollary 7**: any oriented graph `G` with chromatic number at least
`⌈2k + 2√(k - 3)⌉₊` (`k ≥ 4`) contains each antipath of length `k`. -/
theorem containsEachAntipathOfLength_of_ceil_le_chromaticNumber {V : Type*} {G : Digraph V}
    {k : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hchi : ((Nat.ceil (2 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 3)) : ℕ) : ℕ∞) ≤
      G.toSimpleGraphInclusive.chromaticNumber) :
    ContainsEachAntipathOfLength G k :=
  containsEachAntipathOfLength_of_le_chromaticNumber hk hG (Nat.le_ceil _) hchi

/-- `IsAntipathOfLength` formulation of **Corollary 7**: every oriented graph `G` with chromatic
number `m ≥ 2k + 2√(k - 3)` (`k ≥ 4`) contains a copy of every antipath of length `k`. -/
theorem forall_isAntipathOfLength_containsCopy_of_le_chromaticNumber.{u, v} {V : Type u}
    {G : Digraph V} {k m : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hm : 2 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 3) ≤ (m : ℝ))
    (hchi : (m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber) :
    ∀ (U : Type v) [Fintype U] (P : Digraph U), IsAntipathOfLength P k → P.ContainsCopy G :=
  containsEachAntipathOfLength_iff_forall_isAntipathOfLength.{u, v}.mp
    (containsEachAntipathOfLength_of_le_chromaticNumber hk hG hm hchi)

end MainResults

/-! ### Section 2: Conjecture 1 / Conjecture 2 Equivalence and Tightness -/

section ConjectureEquivalence

private lemma containsEachAntipathOfLength_of_containsSome_of_odd {V : Type*} {G : Digraph V}
    {k : ℕ} (hk : Odd k) (h : ContainsSomeAntipathOfLength G k) :
    ContainsEachAntipathOfLength G k := by
  rw [containsEachAntipathOfLength_iff_of_odd hk]
  obtain ⟨b, hb⟩ := h
  cases b
  · obtain ⟨φ⟩ := antipath_true_iso_antipath_false_of_odd hk
    exact φ.containsCopy_iff_left.mpr hb
  · exact hb

/-- **Section 1 equivalence between Conjecture 1 (`\label{stein}`, restricted to antipaths) and
Conjecture 2**: `SteinAntipathConjecture ↔
SteinPseudoSemidegreeAntipathConjecture`, proved via the six-copy cyclic double cover
`doubleCover G` satisfying `(doubleCover G).minSemidegree = minPseudoSemidegree G`. -/
theorem steinAntipathConjecture_iff_steinPseudoSemidegreeAntipathConjecture :
    SteinAntipathConjecture ↔ SteinPseudoSemidegreeAntipathConjecture := by
  refine ⟨fun hSA k hk n G hG hpd ↦ ?_,
    SteinPseudoSemidegreeAntipathConjecture.steinAntipathConjecture⟩
  rw [← containsEachAntipathOfLength_iff]
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | hk_odd
  · have hk_eq : k = 2 * t := by omega
    have htk : (t : ℝ) < (minPseudoSemidegree G : ℝ) := by
      have hk2 : (k : ℝ) / 2 = (t : ℝ) := by rw [hk_eq]; push_cast; ring
      linarith
    have htn : t < minPseudoSemidegree G := by exact_mod_cast htk
    have hpd_succ : ((k + 1 : ℕ) : ℝ) / 2 < ((doubleCover G).minSemidegree : ℝ) := by
      rw [minSemidegree_doubleCover]
      have ht1 : (t : ℝ) + 1 ≤ (minPseudoSemidegree G : ℝ) := by exact_mod_cast htn
      have hhalf : ((k + 1 : ℕ) : ℝ) / 2 = (t : ℝ) + 1 / 2 := by rw [hk_eq]; push_cast; ring
      linarith
    have hdc : ContainsEachAntipathOfLength (doubleCover G) (k + 1) := fun b ↦
      steinAntipathConjecture_iff_fintype.{0}.mp hSA (k + 1) (by omega)
        (DoubleCoverVertex G) (doubleCover G) (isOriented_doubleCover hG) hpd_succ b
    exact containsEachAntipathOfLength_of_containsSomeAntipathOfLength_succ
      ((containsEachAntipathOfLength_doubleCover_iff (by omega)).mp hdc)
  · have hpd_dc : (k : ℝ) / 2 < ((doubleCover G).minSemidegree : ℝ) := by
      rwa [minSemidegree_doubleCover]
    have hdc : ContainsSomeAntipathOfLength (doubleCover G) k :=
      ⟨true, steinAntipathConjecture_iff_fintype.{0}.mp hSA k hk
        (DoubleCoverVertex G) (doubleCover G) (isOriented_doubleCover hG) hpd_dc true⟩
    exact containsEachAntipathOfLength_of_containsSome_of_odd hk_odd
      ((containsSomeAntipathOfLength_doubleCover_iff hk).mp hdc)

/-- **Tightness of the `k / 2` pseudo-semidegree threshold**: for every `ℓ ≥ 3` and `b ≥ 1`, the
directed cycle blowup `directedCycleBlowup ℓ b` is oriented and satisfies `minPseudoSemidegree = b`,
yet fails to contain antipaths of length `2 * b`. -/
theorem directedCycleBlowup_tight_for_pseudoSemidegree {ℓ b : ℕ} (hℓ : 3 ≤ ℓ) (hb : 1 ≤ b) :
    (directedCycleBlowup ℓ b).IsOriented ∧
      minPseudoSemidegree (directedCycleBlowup ℓ b) = b ∧
      ¬ ContainsEachAntipathOfLength (directedCycleBlowup ℓ b) (2 * b) := by
  have hOri := isOriented_directedCycleBlowup (ℓ := ℓ) (b := b) hℓ
  have hSemi := minSemidegree_directedCycleBlowup (ℓ := ℓ) (b := b) (by omega)
  have hPsd : minPseudoSemidegree (directedCycleBlowup ℓ b) = b := by
    apply le_antisymm
    · have hadj : (directedCycleBlowup ℓ b).Adj (⟨0, by omega⟩, ⟨0, hb⟩)
          (⟨1, by omega⟩, ⟨0, hb⟩) := by
        rw [directedCycleBlowup_adj]
        simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      have hle := minPseudoSemidegree_le_outDegree_of_adj hadj
      rwa [outDegree_directedCycleBlowup (by omega : 1 ≤ ℓ)] at hle
    · exact hSemi.ge.trans (directedCycleBlowup ℓ b).minSemidegree_le_minPseudoSemidegree
  refine ⟨hOri, hPsd, fun h ↦ ?_⟩
  exact not_containsCopy_antipath_directedCycleBlowup hb true (h true)

end ConjectureEquivalence

/-! ### Section 3: Concluding Remarks (`k ≤ 11`) -/

section SmallLengths

private lemma ne_bot_of_minPseudoSemidegree_pos {V : Type*} [Fintype V] {G : Digraph V}
    (hpos : 0 < minPseudoSemidegree G) : G ≠ ⊥ := by
  rintro rfl
  simp at hpos

private lemma nonempty_of_ne_bot {V : Type*} {G : Digraph V} (hne : G ≠ ⊥) : Nonempty V := by
  by_contra hE
  have : IsEmpty V := not_nonempty_iff.mp hE
  apply hne
  ext u v
  exact (IsEmpty.false u).elim

private lemma containsSomeAntipathOfLength_three_of_two_le_minPseudoSemidegree {V : Type*}
    [Fintype V] {G : Digraph V} (hG : G.IsOriented) (hd2 : 2 ≤ minPseudoSemidegree G) :
    ContainsSomeAntipathOfLength G 3 := by
  classical
  have hne := ne_bot_of_minPseudoSemidegree_pos (by omega : 0 < minPseudoSemidegree G)
  have hneV := nonempty_of_ne_bot hne
  obtain ⟨m, hlong, -⟩ := exists_hasLongestAntipathOfLength G
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    exact hlong.2 1 (by decide) (containsSome_one_of_isOriented_ne_bot hG hne)
  have hm3 : 3 ≤ m := by
    by_contra hm_lt
    have hpd3 : (3 : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ) := by
      have : (2 : ℝ) ≤ (minPseudoSemidegree G : ℝ) := by exact_mod_cast hd2
      linarith
    have hm_odd := odd_length_of_hasLongestAntipathOfLength (k := 3) hG hpd3 hlong
      (Nat.lt_of_not_ge hm_lt)
    obtain ⟨s, hs⟩ := hm_odd
    have hm_eq : m = 1 := by omega
    subst hm_eq
    obtain ⟨A⟩ := exists_antipathSeq_of_containsSome_odd ⟨0, rfl⟩ hlong.1
    have hadj01 : G.Adj (A 0) (A ⟨1, by decide⟩) := A.adj_step ⟨0, by decide⟩
    have hout_ge : 2 ≤ G.outDegree (A 0) :=
      le_trans hd2 (minPseudoSemidegree_le_outDegree_of_adj hadj01)
    rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at hout_ge
    have hnot : ¬ (G.outNeighborSet (A 0)).toFinset ⊆ {A ⟨1, by decide⟩} := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    rw [Finset.not_subset] at hnot
    obtain ⟨w, hw_out, hw_not⟩ := hnot
    have hw_adj : G.Adj (A 0) w := by simpa using hw_out
    have hw_range : w ∉ Set.range A := by
      rintro ⟨r, rfl⟩
      fin_cases r
      · exact hG.isLoopless (A 0) hw_adj
      · exact hw_not (Finset.mem_singleton.mpr rfl)
    exact hlong.2 2 (by decide) (A.containsSome_succ_of_adj_zero hw_range hw_adj)
  exact hlong.1.mono_length hm3

private lemma containsEachAntipathOfLength_succ_of_even_pred {V : Type*} [Fintype V]
    {G : Digraph V} {k : ℕ} (hk : 1 ≤ k) (heven : Even (k - 1)) (hG : G.IsOriented)
    (hpd : (k : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ))
    (hprev : ContainsEachAntipathOfLength G (k - 1)) :
    ContainsEachAntipathOfLength G k := by
  have hne : G ≠ ⊥ := by
    rintro rfl
    simp only [minPseudoSemidegree_bot, Nat.cast_zero] at hpd
    have : (0 : ℝ) < (k : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  have hneV := nonempty_of_ne_bot hne
  obtain ⟨m, hlong, -⟩ := exists_hasLongestAntipathOfLength G
  have hkm : k - 1 ≤ m := by
    by_contra hlt
    exact hlong.2 (k - 1) (by omega) ⟨true, hprev true⟩
  have hmk : k ≤ m := by
    by_contra hlt
    have hm_eq : m = k - 1 := by omega
    have hm_odd := odd_length_of_hasLongestAntipathOfLength hG hpd hlong (by omega)
    rw [hm_eq] at hm_odd
    exact Nat.not_even_iff_odd.mpr hm_odd heven
  have hk_odd : Odd k := by
    obtain ⟨t, ht⟩ := heven
    refine ⟨t, by omega⟩
  exact containsEachAntipathOfLength_of_containsSome_of_odd hk_odd (hlong.1.mono_length hmk)

private lemma lt_half_add_sqrt_sub_three_of_le {k d b : ℕ} (hdb : d ≤ b)
    (hsqrt : Real.sqrt ((k : ℝ) - 3) < 2 * (d : ℝ) - ((k : ℝ) - 1)) :
    ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < (b : ℝ) := by
  have hlt : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < (d : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  exact lt_of_lt_of_le hlt (Nat.cast_le.mpr hdb)

/-- **Section 4 Concluding Remarks (`k ≤ 11`)**: `Digraph.SteinPseudoSemidegreeAntipathConjecture`
holds for every integer `1 ≤ k ≤ 11`. For `k ∈ {1, 2, 3}` this uses `Lemma 8` and degree
extension; for `k ∈ {4, 5, 6, 8, 10}` it follows directly from `Theorem 3` after integer
rounding; and for `k ∈ {7, 9, 11}` it follows from `Theorem 3` at `k - 1` combined with `Lemma 8`.
-/
theorem containsEachAntipathOfLength_of_le_eleven {V : Type*} [Fintype V] {G : Digraph V} {k : ℕ}
    (hk1 : 1 ≤ k) (hk11 : k ≤ 11) (hG : G.IsOriented)
    (hpd : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ)) :
    ContainsEachAntipathOfLength G k := by
  interval_cases k
  · have hd1 : 1 ≤ minPseudoSemidegree G := by
      have : (0 : ℝ) < (minPseudoSemidegree G : ℝ) := by push_cast at hpd; linarith
      have : 0 < minPseudoSemidegree G := by exact_mod_cast this
      omega
    have hne := ne_bot_of_minPseudoSemidegree_pos (by omega : 0 < minPseudoSemidegree G)
    exact containsEachAntipathOfLength_of_containsSome_of_odd (by decide)
      (containsSome_one_of_isOriented_ne_bot hG hne)
  · have hd2 : 2 ≤ minPseudoSemidegree G := by
      have : (1 : ℝ) < (minPseudoSemidegree G : ℝ) := by push_cast at hpd; linarith
      have : 1 < minPseudoSemidegree G := by exact_mod_cast this
      omega
    exact containsEachAntipathOfLength_of_containsSomeAntipathOfLength_succ
      (containsSomeAntipathOfLength_three_of_two_le_minPseudoSemidegree hG hd2)
  · have hd2 : 2 ≤ minPseudoSemidegree G := by
      have : (1 : ℝ) < (minPseudoSemidegree G : ℝ) := by push_cast at hpd; linarith
      have : 1 < minPseudoSemidegree G := by exact_mod_cast this
      omega
    exact containsEachAntipathOfLength_of_containsSome_of_odd (by decide)
      (containsSomeAntipathOfLength_three_of_two_le_minPseudoSemidegree hG hd2)
  · have hd3 : 3 ≤ minPseudoSemidegree G := by
      have : 2 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (2 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    exact containsEachAntipathOfLength_of_lt_minPseudoSemidegree (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd3 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  · have hd3 : 3 ≤ minPseudoSemidegree G := by
      have : 2 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (2 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    exact containsEachAntipathOfLength_of_lt_minPseudoSemidegree (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd3 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  · have hd4 : 4 ≤ minPseudoSemidegree G := by
      have : 3 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (3 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    exact containsEachAntipathOfLength_of_lt_minPseudoSemidegree (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd4 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  · have hd4 : 4 ≤ minPseudoSemidegree G := by
      have : 3 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (3 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    have h6 := containsEachAntipathOfLength_of_lt_minPseudoSemidegree (k := 6) (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd4 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
    exact containsEachAntipathOfLength_succ_of_even_pred (by decide) (by decide) hG hpd.le h6
  · have hd5 : 5 ≤ minPseudoSemidegree G := by
      have : 4 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (4 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    exact containsEachAntipathOfLength_of_lt_minPseudoSemidegree (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd5 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  · have hd5 : 5 ≤ minPseudoSemidegree G := by
      have : 4 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (4 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    have h8 := containsEachAntipathOfLength_of_lt_minPseudoSemidegree (k := 8) (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd5 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
    exact containsEachAntipathOfLength_succ_of_even_pred (by decide) (by decide) hG hpd.le h8
  · have hd6 : 6 ≤ minPseudoSemidegree G := by
      have : 5 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (5 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    exact containsEachAntipathOfLength_of_lt_minPseudoSemidegree (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd6 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  · have hd6 : 6 ≤ minPseudoSemidegree G := by
      have : 5 < minPseudoSemidegree G := by
        exact_mod_cast (by push_cast at hpd; linarith : (5 : ℝ) < (minPseudoSemidegree G : ℝ))
      omega
    have h10 := containsEachAntipathOfLength_of_lt_minPseudoSemidegree (k := 10) (by decide) hG
      (lt_half_add_sqrt_sub_three_of_le hd6 ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
    exact containsEachAntipathOfLength_succ_of_even_pred (by decide) (by decide) hG hpd.le h10

end SmallLengths

/-! ### Section 4: Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Non-vacuity witness for **Theorem 3** at `k = 4`: `directedCycleBlowup 3 3` is a `9`-vertex
oriented graph with `minPseudoSemidegree = 3 > (4 - 1 + √1) / 2 = 2`, hence contains each
antipath of length `4`. -/
theorem witness_mainTheorem_k4 :
    (directedCycleBlowup 3 3).IsOriented ∧
      ((4 : ℝ) - 1 + Real.sqrt ((4 : ℝ) - 3)) / 2 <
        (minPseudoSemidegree (directedCycleBlowup 3 3) : ℝ) ∧
      ContainsEachAntipathOfLength (directedCycleBlowup 3 3) 4 := by
  have hOri := isOriented_directedCycleBlowup (ℓ := 3) (b := 3) (by decide)
  have h3 : (3 : ℕ) ≤ minPseudoSemidegree (directedCycleBlowup 3 3) := by
    have hSemi := minSemidegree_directedCycleBlowup (ℓ := 3) (b := 3) (by decide)
    exact hSemi.ge.trans (directedCycleBlowup 3 3).minSemidegree_le_minPseudoSemidegree
  have hpd : ((4 : ℝ) - 1 + Real.sqrt ((4 : ℝ) - 3)) / 2 <
      (minPseudoSemidegree (directedCycleBlowup 3 3) : ℝ) := by
    have hbound := lt_half_add_sqrt_sub_three_of_le (k := 4) h3
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
    simpa using hbound
  exact ⟨hOri, hpd, containsEachAntipathOfLength_of_lt_minPseudoSemidegree (by decide) hOri hpd⟩

/-- Non-vacuity witness for **Corollary 5** at `k = 4`: `directedCycleBlowup 3 5` is a `15`-vertex
oriented graph with `75` arcs (`75 > (4 - 1 + √1) * 15 = 60`), hence contains each antipath of
length `4`. -/
theorem witness_corAddario_k4 :
    (directedCycleBlowup 3 5).IsOriented ∧
      ((4 : ℝ) - 1 + Real.sqrt ((4 : ℝ) - 3)) *
        (Fintype.card (Fin 3 × Fin 5) : ℝ) <
        ((directedCycleBlowup 3 5).arcCount : ℝ) ∧
      ContainsEachAntipathOfLength (directedCycleBlowup 3 5) 4 := by
  have hOri := isOriented_directedCycleBlowup (ℓ := 3) (b := 5) (by decide)
  have harc_eq : (directedCycleBlowup 3 5).arcCount = 75 := by
    rw [← Digraph.sum_outDegree_eq_arcCount]
    simp_rw [Digraph.outDegree_directedCycleBlowup (by decide : 1 ≤ 3)]
    simp
  have hcard : Fintype.card (Fin 3 × Fin 5) = 15 := by decide
  have harc : ((4 : ℝ) - 1 + Real.sqrt ((4 : ℝ) - 3)) *
      (Fintype.card (Fin 3 × Fin 5) : ℝ) <
      ((directedCycleBlowup 3 5).arcCount : ℝ) := by
    rw [hcard, harc_eq]
    have hsq : Real.sqrt ((4 : ℝ) - 3) = 1 := by norm_num
    norm_num [hsq]
  exact ⟨hOri, harc, containsEachAntipathOfLength_of_arcCount_gt (by decide) hOri harc⟩

/-- Non-vacuity witness for **Corollary 7** at `k = 4, m = 10`: the transitive tournament on
`Fin 10` is a `10`-chromatic oriented graph (`10 ≥ 2 * 4 + 2 * √(4 - 3)`), hence contains each
antipath of length `4`. -/
theorem witness_corBurr_k4 :
    IsChromaticOriented (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 10))) 10 ∧
      2 * (4 : ℝ) + 2 * Real.sqrt ((4 : ℝ) - 3) ≤ (10 : ℝ) ∧
      ContainsEachAntipathOfLength
        (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 10))) 4 := by
  have hChi := isChromaticOriented_ofLinearOrder_fin 10
  have hbd : 2 * (4 : ℝ) + 2 * Real.sqrt ((4 : ℝ) - 3) ≤ (10 : ℝ) := by
    have hsq : Real.sqrt ((4 : ℝ) - 3) = 1 := by norm_num
    norm_num [hsq]
  exact ⟨hChi, hbd, containsEachAntipathOfLength_of_isChromaticOriented (by decide) hbd hChi⟩

end Witnesses

end Papers.arxiv_2506_11866
