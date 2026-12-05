module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.Constructions
public import Papers.arxiv_2502_15982.StrictThreePartition

import all Papers.arxiv_2502_15982.Constructions
import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Restricted Hunting Number (`arXiv:2502.15982`, Section 4.1)

Formalizes Proposition 4.1 (`P:hard`) via a polynomial-time Karp reduction from
`Computability.threePartitionLanguage` through `strictThreePartitionLanguage` to
`restrictedHuntingLanguage` following Figure 2 (`ReductionRestricted.pdf`), together with the
counterexample showing that the literal prose description at `mainTCS.tex:306` (`X'_i` adjacent to
`U` with `Y` omitted) fails on `[2, 2, 2]`.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

/-! ### Section 1: Graph Construction and Block Classification -/

private def rhM (ws : StrictThreePartitionInstance) : ℕ := ws.length / 3
private def rhBeta (ws : StrictThreePartitionInstance) : ℕ := ws.sum / rhM ws
private def rhNumVerts (ws : StrictThreePartitionInstance) : ℕ := (4 * rhM ws + 8) * rhBeta ws + 2

private def rhPref (ws : StrictThreePartitionInstance) (k : ℕ) : ℕ :=
  ((List.range k).flatMap fun r ↦ List.replicate (ws.getD r 0) true).length

private def rhXIdx (ws : StrictThreePartitionInstance) (d : ℕ) : ℕ :=
  ((List.range ws.length).filter fun k ↦ decide (rhPref ws (k + 1) ≤ d)).length

private def rhKind (ws : StrictThreePartitionInstance) (u : ℕ) : ℕ :=
  if u < (2 * rhM ws + 3) * rhBeta ws then 0
  else if u < (2 * rhM ws + 4) * rhBeta ws then 1
  else if u < (2 * rhM ws + 5) * rhBeta ws then 2
  else if u < (2 * rhM ws + 6) * rhBeta ws then 3
  else if u < (2 * rhM ws + 7) * rhBeta ws then 4
  else if u < (2 * rhM ws + 8) * rhBeta ws + 2 then 5
  else if u < (3 * rhM ws + 8) * rhBeta ws + 2 then 6
  else 7

private def rhSub (ws : StrictThreePartitionInstance) (u : ℕ) : ℕ :=
  if u < (2 * rhM ws + 3) * rhBeta ws then u / rhBeta ws
  else if u < (2 * rhM ws + 8) * rhBeta ws + 2 then 0
  else if u < (3 * rhM ws + 8) * rhBeta ws + 2 then
    rhXIdx ws (u - ((2 * rhM ws + 8) * rhBeta ws + 2))
  else rhXIdx ws (u - ((3 * rhM ws + 8) * rhBeta ws + 2))

private def rhAdjDir (m k₁ s₁ k₂ s₂ : ℕ) : Bool :=
  (k₁ == 5 && k₂ == 5) || (k₁ == 0 && k₂ == 0 && s₁ + 1 == s₂) ||
  (k₁ == 0 && s₁ == 2 * m + 2 && k₂ == 5) || (k₁ == 6 && k₂ == 7 && s₁ == s₂) ||
  (k₁ == 7 && k₂ == 1) || (k₁ == 1 && k₂ == 5) || (k₁ == 2 && k₂ == 5) ||
  (k₁ == 4 && k₂ == 5) || (k₁ == 3 && k₂ == 4)

private def rhStartPair (k s : ℕ) : Bool :=
  (k == 2) || (k == 3) || (k == 6) || (k == 0 && s == 0)

private def rhGraphOf (adjDir : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (ws : StrictThreePartitionInstance) : SimpleGraph (Fin (rhNumVerts ws)) where
  Adj u v := u ≠ v ∧
    (adjDir (rhM ws) (rhKind ws u.1) (rhSub ws u.1) (rhKind ws v.1) (rhSub ws v.1) ||
     adjDir (rhM ws) (rhKind ws v.1) (rhSub ws v.1) (rhKind ws u.1) (rhSub ws u.1)) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Bool.or_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private def rhGraph (ws : StrictThreePartitionInstance) : SimpleGraph (Fin (rhNumVerts ws)) :=
  rhGraphOf rhAdjDir ws

private def rhStartBits (ws : StrictThreePartitionInstance) : List Bool :=
  (List.range (rhNumVerts ws)).map fun u ↦ rhStartPair (rhKind ws u) (rhSub ws u)

private def strictToRestrictedHunting (ws : StrictThreePartitionInstance) :
    RestrictedHuntingInstance :=
  ((⟨rhNumVerts ws, rhGraph ws⟩, rhStartBits ws), rhBeta ws)

private lemma encodeRestrictedHunting_eq (I : RestrictedHuntingInstance) :
    encodeRestrictedHunting I =
      encodeProdList (encodeProdList SimpleGraph.encodeFinGraph id) unaryUnit I := rfl

private lemma restrictedHuntingNumber_congr {I₁ I₂ : RestrictedHuntingInstance} (h : I₁ = I₂) :
    restrictedHuntingNumber I₁.1.1.2.toDigraph (restrictedStartSet I₁.1.1 I₁.1.2) =
      restrictedHuntingNumber I₂.1.1.2.toDigraph (restrictedStartSet I₂.1.1 I₂.1.2) := by
  subst h; rfl

/-- Polynomial-time Karp reduction from strict 3-Partition to the restricted hunting-number
decision problem (`mainTCS.tex`, Section 4.1, Proposition 4.1 / Figure 2). -/
def threePartitionToRestrictedHunting (ws : StrictThreePartitionInstance) :
    RestrictedHuntingInstance :=
  if IsStrictThreePartitionInstance ws then strictToRestrictedHunting ws
  else ((⟨2, ⊤⟩, [true, true]), 0)

private lemma threePartitionToRestrictedHunting_strict {ws : StrictThreePartitionInstance}
    (h : IsStrictThreePartitionInstance ws) :
    threePartitionToRestrictedHunting ws = strictToRestrictedHunting ws := by
  simp only [threePartitionToRestrictedHunting, h, ↓reduceIte]

/-- On non-strict inputs, `threePartitionToRestrictedHunting` emits a fixed no-instance. -/
lemma threePartitionToRestrictedHunting_not_strict {ws : StrictThreePartitionInstance}
    (h : ¬ IsStrictThreePartitionInstance ws) :
    threePartitionToRestrictedHunting ws = ((⟨2, ⊤⟩, [true, true]), 0) := by
  simp only [threePartitionToRestrictedHunting, h, ↓reduceIte]

/-! ### Section 2: Prefix Sums, Block Partitions, and Adjacency Characterization -/

private lemma rhStrict_params {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) :
    1 ≤ rhM ws ∧ 3 ≤ rhBeta ws ∧ 3 * rhM ws = ws.length ∧
      rhM ws * rhBeta ws = ws.sum ∧ ∀ i < ws.length, 1 ≤ ws.getD i 0 := by
  obtain ⟨ha1, m', β', _, hβ', _, hsum'⟩ := isStrictThreePartitionInstance_pos_bounds hstrict
  rcases isStrictThreePartitionInstance_iff.mp hstrict with ⟨m, β, hm, hlen, hsum, _⟩
  have hmEq : rhM ws = m := by dsimp [rhM]; omega
  have hβEq : rhBeta ws = β := by
    dsimp [rhBeta]; rw [hmEq, hsum, Nat.mul_div_cancel_left _ hm]
  have hm'Eq : m' = m := by omega
  have hβ'Eq : β' = β := Nat.mul_left_cancel hm
    (calc m * β' = m' * β' := by rw [hm'Eq]
      _ = ws.sum := hsum'.symm
      _ = m * β := hsum)
  refine ⟨hmEq ▸ hm, by omega, by omega, by rw [hmEq, hβEq, hsum], fun i hi ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact ha1 ws[i] (List.getElem_mem hi)

private lemma rhPref_succ (ws : StrictThreePartitionInstance) (k : ℕ) :
    rhPref ws (k + 1) = rhPref ws k + ws.getD k 0 := by
  simp [rhPref, List.range_succ, List.flatMap_append]

private lemma rhPref_mono (ws : StrictThreePartitionInstance) {a b : ℕ} (hab : a ≤ b) :
    rhPref ws a ≤ rhPref ws b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [rhPref_succ]; exact ih.trans (Nat.le_add_right _ _)

private lemma rhPref_length (ws : StrictThreePartitionInstance) : rhPref ws ws.length = ws.sum := by
  suffices ∀ k, rhPref ws k = (ws.take k).sum from (this ws.length).trans (by simp)
  intro k; induction k with
  | zero => simp [rhPref]
  | succ k ih =>
    rw [rhPref_succ, ih, List.getD_eq_getElem?_getD]
    by_cases hk : k < ws.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some,
        List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none,
        List.take_of_length_le (by omega), List.take_of_length_le (by omega), add_zero]

private lemma sum_fin_getElem_eq_sum (ws : List ℕ) :
    (∑ i : Fin ws.length, ws[i]) = ws.sum := by simp

private lemma rhXIdx_aux (ws : StrictThreePartitionInstance) (d : ℕ) : ∀ n, d < rhPref ws n →
    let c := ((List.range n).filter fun k ↦ decide (rhPref ws (k + 1) ≤ d)).length
    c < n ∧ rhPref ws c ≤ d ∧ d < rhPref ws (c + 1)
  | 0, hd => by
    simp only [rhPref, List.range_zero, List.flatMap_nil, List.length_nil] at hd; omega
  | n + 1, hd => by
    have hp : decide (rhPref ws (n + 1) ≤ d) = false :=
      Bool.eq_false_iff.mpr fun h ↦ Nat.not_le.mpr hd (of_decide_eq_true h)
    have hflt : (List.range (n + 1)).filter (fun k ↦ decide (rhPref ws (k + 1) ≤ d)) =
        (List.range n).filter (fun k ↦ decide (rhPref ws (k + 1) ≤ d)) := by
      simp [List.range_succ, hp]
    rw [hflt]
    by_cases hn : d < rhPref ws n
    · obtain ⟨h1, h2, h3⟩ := rhXIdx_aux ws d n hn; exact ⟨by omega, h2, h3⟩
    · have hall : (List.range n).filter (fun k ↦ decide (rhPref ws (k + 1) ≤ d)) =
          List.range n := List.filter_eq_self.mpr fun k hk ↦ decide_eq_true
        ((rhPref_mono ws (List.mem_range.mp hk)).trans (Nat.not_lt.mp hn))
      rw [hall, List.length_range]; exact ⟨lt_add_one n, Nat.not_lt.mp hn, hd⟩

private lemma rhXIdx_spec {ws : StrictThreePartitionInstance} {d : ℕ} (hd : d < ws.sum) :
    rhXIdx ws d < ws.length ∧ rhPref ws (rhXIdx ws d) ≤ d ∧ d < rhPref ws (rhXIdx ws d + 1) :=
  rhXIdx_aux ws d ws.length (rhPref_length ws ▸ hd)

private lemma rhXIdx_eq_iff {ws : StrictThreePartitionInstance} {d i : ℕ} (hd : d < ws.sum) :
    rhXIdx ws d = i ↔ rhPref ws i ≤ d ∧ d < rhPref ws (i + 1) := by
  obtain ⟨_, hle, hgt⟩ := rhXIdx_spec hd
  refine ⟨by rintro rfl; exact ⟨hle, hgt⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rcases Nat.lt_trichotomy (rhXIdx ws d) i with hlt' | heq | hgt'
  · have := rhPref_mono ws (by omega : rhXIdx ws d + 1 ≤ i); omega
  · exact heq
  · have := rhPref_mono ws (by omega : i + 1 ≤ rhXIdx ws d); omega

private lemma nat_div_eq_of_interval {u b j : ℕ} (hb : 0 < b)
    (h1 : j * b ≤ u) (h2 : u < (j + 1) * b) : u / b = j := by
  have hmc : u / b * b + u % b = u := by simpa [mul_comm] using Nat.div_add_mod u b
  have hm := Nat.mod_lt u hb
  rcases Nat.lt_trichotomy (u / b) j with hlt | rfl | hgt
  · have := Nat.mul_le_mul_right b hlt; rw [Nat.add_one_mul] at this; omega
  · rfl
  · have : (j + 1) * b ≤ u / b * b := Nat.mul_le_mul_right b hgt; omega

private lemma ncard_fin_interval {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ({u : Fin N | a ≤ u.1 ∧ u.1 < b} : Set (Fin N)).ncard = b - a := by
  have hcard : Nat.card {u : Fin N // a ≤ u.1 ∧ u.1 < b} = b - a := by
    rw [← Nat.card_fin (b - a)]
    exact Nat.card_congr
      ⟨fun u ↦ ⟨u.1.1 - a, by have := u.2; omega⟩,
       fun k ↦ ⟨⟨a + k.1, by have := k.2; omega⟩, ⟨by dsimp; omega, by have := k.2; dsimp; omega⟩⟩,
       fun u ↦ Subtype.ext (Fin.ext (by have := u.2; dsimp; omega)),
       fun k ↦ Fin.ext (by dsimp; omega)⟩
  rw [Set.ncard_def]; exact hcard

private lemma rhThresholds (ws : StrictThreePartitionInstance) :
    let m := rhM ws; let b := rhBeta ws
    (2 * m + 4) * b = (2 * m + 3) * b + b ∧ (2 * m + 5) * b = (2 * m + 4) * b + b ∧
    (2 * m + 6) * b = (2 * m + 5) * b + b ∧ (2 * m + 7) * b = (2 * m + 6) * b + b ∧
    (2 * m + 8) * b = (2 * m + 7) * b + b ∧ (3 * m + 8) * b = (2 * m + 8) * b + m * b ∧
    (4 * m + 8) * b = (3 * m + 8) * b + m * b := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private def vSet (ws : StrictThreePartitionInstance) (j : ℕ) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 0 ∧ rhSub ws u.1 = j}
private def ySet (ws : StrictThreePartitionInstance) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 1}
private def z1Set (ws : StrictThreePartitionInstance) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 2}
private def z2Set (ws : StrictThreePartitionInstance) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 3}
private def z3Set (ws : StrictThreePartitionInstance) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 4}
private def uSet (ws : StrictThreePartitionInstance) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 5}
private def xSet (ws : StrictThreePartitionInstance) (i : ℕ) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 6 ∧ rhSub ws u.1 = i}
private def x'Set (ws : StrictThreePartitionInstance) (i : ℕ) : Set (Fin (rhNumVerts ws)) :=
  {u | rhKind ws u.1 = 7 ∧ rhSub ws u.1 = i}

private lemma mem_vSet_iff {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {j : ℕ} {u : Fin (rhNumVerts ws)} :
    u ∈ vSet ws j ↔ j < 2 * rhM ws + 3 ∧ j * rhBeta ws ≤ u.1 ∧ u.1 < (j + 1) * rhBeta ws := by
  have hβ0 : 0 < rhBeta ws := by have := (rhStrict_params hstrict).2.1; omega
  simp only [vSet, Set.mem_ofPred_eq, rhKind, rhSub]; constructor
  · rintro ⟨hk, hs⟩
    by_cases h0 : u.1 < (2 * rhM ws + 3) * rhBeta ws
    · simp only [h0, ↓reduceIte] at hs
      have h1 : j * rhBeta ws ≤ u.1 := hs ▸ Nat.div_mul_le_self u.1 _
      have h2 : u.1 < (j + 1) * rhBeta ws := by
        rw [← hs, Nat.add_one_mul]; exact Nat.lt_div_mul_add hβ0
      exact ⟨by nlinarith, h1, h2⟩
    · simp only [h0, ↓reduceIte] at hk; split_ifs at hk
  · rintro ⟨hj, h1, h2⟩
    have h0 : u.1 < (2 * rhM ws + 3) * rhBeta ws := h2.trans_le (Nat.mul_le_mul_right _ hj)
    simp only [h0, ↓reduceIte, true_and]; exact nat_div_eq_of_interval hβ0 h1 h2

private lemma mem_kindSet_bounds (ws : StrictThreePartitionInstance) (u : Fin (rhNumVerts ws)) :
    (u ∈ ySet ws ↔ (2*rhM ws+3)*rhBeta ws ≤ u.1 ∧ u.1 < (2*rhM ws+4)*rhBeta ws) ∧
    (u ∈ z1Set ws ↔ (2*rhM ws+4)*rhBeta ws ≤ u.1 ∧ u.1 < (2*rhM ws+5)*rhBeta ws) ∧
    (u ∈ z2Set ws ↔ (2*rhM ws+5)*rhBeta ws ≤ u.1 ∧ u.1 < (2*rhM ws+6)*rhBeta ws) ∧
    (u ∈ z3Set ws ↔ (2*rhM ws+6)*rhBeta ws ≤ u.1 ∧ u.1 < (2*rhM ws+7)*rhBeta ws) ∧
    (u ∈ uSet ws ↔ (2*rhM ws+7)*rhBeta ws ≤ u.1 ∧ u.1 < (2*rhM ws+8)*rhBeta ws + 2) := by
  obtain ⟨t34, t45, t56, t67, t78, t8x, _⟩ := rhThresholds ws
  simp only [ySet, z1Set, z2Set, z3Set, uSet, Set.mem_ofPred_eq, rhKind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨fun h ↦ by split_ifs at h <;> omega,
    fun ⟨_, _⟩ ↦ by split_ifs <;> omega⟩

private lemma mem_xBlock_iff {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {off k i : ℕ} {u : Fin (rhNumVerts ws)}
    (hk : rhKind ws u.1 = k ↔ off ≤ u.1 ∧ u.1 < off + ws.sum)
    (hs : off ≤ u.1 → u.1 < off + ws.sum → rhSub ws u.1 = rhXIdx ws (u.1 - off)) :
    (rhKind ws u.1 = k ∧ rhSub ws u.1 = i) ↔
      i < 3 * rhM ws ∧ off + rhPref ws i ≤ u.1 ∧ u.1 < off + rhPref ws (i + 1) := by
  have ⟨_, _, hlen, _, _⟩ := rhStrict_params hstrict; simp only [hk]; constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    obtain ⟨hlt', hle', hgt'⟩ := rhXIdx_spec (show u.1 - off < ws.sum by omega)
    rw [hs h1 h2]; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hi, h1, h2⟩
    have hm : rhPref ws (i + 1) ≤ ws.sum :=
      (rhPref_mono ws (by omega)).trans_eq (rhPref_length ws)
    have hlt : u.1 < off + ws.sum := by omega
    have hge : off ≤ u.1 := by omega
    refine ⟨⟨hge, hlt⟩, ?_⟩
    rw [hs hge hlt, rhXIdx_eq_iff (by omega)]; omega

private lemma ncard_eq_of_bounds {ws : StrictThreePartitionInstance} (S : Set (Fin (rhNumVerts ws)))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ rhNumVerts ws) (h : ∀ u, u ∈ S ↔ a ≤ u.1 ∧ u.1 < b) :
    S.ncard = b - a := by
  rw [show S = {u | a ≤ u.1 ∧ u.1 < b} from Set.ext h, ncard_fin_interval hab hb]

private lemma ncard_vSet {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {j : ℕ} (hj : j < 2 * rhM ws + 3) :
    (vSet ws j).ncard = rhBeta ws := by
  obtain ⟨_, _, _, _, _, t8x, tx4⟩ := rhThresholds ws
  have hle : (j + 1) * rhBeta ws ≤ (2 * rhM ws + 3) * rhBeta ws := Nat.mul_le_mul_right _ hj
  rw [ncard_eq_of_bounds (vSet ws j) (j * rhBeta ws) ((j + 1) * rhBeta ws)
    (Nat.mul_le_mul_right _ (by omega)) (by dsimp [rhNumVerts]; omega)
    (fun u ↦ by simp [mem_vSet_iff hstrict, hj]), Nat.add_one_mul, Nat.add_sub_cancel_left]

private lemma ncard_kindSets {ws : StrictThreePartitionInstance} :
    (ySet ws).ncard = rhBeta ws ∧ (z1Set ws).ncard = rhBeta ws ∧
    (z2Set ws).ncard = rhBeta ws ∧ (z3Set ws).ncard = rhBeta ws ∧
    (uSet ws).ncard = rhBeta ws + 2 := by
  obtain ⟨t34, t45, t56, t67, t78, t8x, tx4⟩ := rhThresholds ws
  have hb := mem_kindSet_bounds ws
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [
    rw [ncard_eq_of_bounds (ySet ws) _ _ (by omega) (by dsimp [rhNumVerts]; omega)
      (fun u ↦ (hb u).1)];
    rw [ncard_eq_of_bounds (z1Set ws) _ _ (by omega) (by dsimp [rhNumVerts]; omega)
      (fun u ↦ (hb u).2.1)];
    rw [ncard_eq_of_bounds (z2Set ws) _ _ (by omega) (by dsimp [rhNumVerts]; omega)
      (fun u ↦ (hb u).2.2.1)];
    rw [ncard_eq_of_bounds (z3Set ws) _ _ (by omega) (by dsimp [rhNumVerts]; omega)
      (fun u ↦ (hb u).2.2.2.1)];
    rw [ncard_eq_of_bounds (uSet ws) _ _ (by omega) (by dsimp [rhNumVerts]; omega)
      (fun u ↦ (hb u).2.2.2.2)]] <;> omega

private lemma ncard_xBlock {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) (off k : ℕ) {i : ℕ}
    (hi : i < 3 * rhM ws) (hbound : off + ws.sum ≤ rhNumVerts ws)
    (hk : ∀ u : Fin (rhNumVerts ws), rhKind ws u.1 = k ↔ off ≤ u.1 ∧ u.1 < off + ws.sum)
    (hs : ∀ u : Fin (rhNumVerts ws),
      off ≤ u.1 → u.1 < off + ws.sum → rhSub ws u.1 = rhXIdx ws (u.1 - off)) :
    {u : Fin (rhNumVerts ws) | rhKind ws u.1 = k ∧ rhSub ws u.1 = i}.ncard = ws.getD i 0 := by
  have ⟨_, _, hlen, _, _⟩ := rhStrict_params hstrict
  have hm : rhPref ws (i + 1) ≤ ws.sum := (rhPref_mono ws (by omega)).trans_eq (rhPref_length ws)
  rw [ncard_eq_of_bounds _ (off + rhPref ws i) (off + rhPref ws (i + 1))
    (by rw [rhPref_succ]; omega) (by omega)
    (fun u ↦ by simpa [hi] using mem_xBlock_iff (i := i) hstrict (hk u) (hs u)), rhPref_succ]
  omega

private lemma ncard_xSet {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {i : ℕ} (hi : i < 3 * rhM ws) :
    (xSet ws i).ncard = ws.getD i 0 := by
  have ⟨_, _, _, hsum, _⟩ := rhStrict_params hstrict
  obtain ⟨_, _, _, _, _, t8x, tx4⟩ := rhThresholds ws
  exact ncard_xBlock hstrict ((2 * rhM ws + 8) * rhBeta ws + 2) 6 hi
    (by dsimp [rhNumVerts]; omega)
    (fun u ↦ by simp only [rhKind]; exact ⟨fun h ↦ by split_ifs at h <;> omega,
      fun ⟨_, _⟩ ↦ by split_ifs <;> omega⟩)
    (fun u _ _ ↦ by dsimp only [rhSub]; split_ifs <;> first | rfl | omega)

private lemma ncard_x'Set {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {i : ℕ} (hi : i < 3 * rhM ws) :
    (x'Set ws i).ncard = ws.getD i 0 := by
  have ⟨_, _, _, hsum, _⟩ := rhStrict_params hstrict
  obtain ⟨_, _, _, _, _, t8x, tx4⟩ := rhThresholds ws
  exact ncard_xBlock hstrict ((3 * rhM ws + 8) * rhBeta ws + 2) 7 hi
    (by dsimp [rhNumVerts]; omega)
    (fun u ↦ by simp only [rhKind]; exact ⟨fun h ↦ by
        have hu := u.2; dsimp [rhNumVerts] at hu; split_ifs at h <;> omega,
      fun ⟨_, _⟩ ↦ by split_ifs <;> omega⟩)
    (fun u _ _ ↦ by dsimp only [rhSub]; split_ifs <;> first | rfl | omega)

private lemma ncard_x'Set_fin {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) (i : Fin ws.length) :
    (x'Set ws i.1).ncard = ws[i] := by
  have ⟨_, _, hlen, _, _⟩ := rhStrict_params hstrict
  rw [ncard_x'Set hstrict (by have := i.2; omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]; rfl

private lemma sum_x'Set_filter_le {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {P : Fin ws.length → Prop} [DecidablePred P]
    {A : Set (Fin (rhNumVerts ws))} (hAf : A.Finite) (hsub : ∀ i, P i → x'Set ws i.1 ⊆ A) :
    (∑ i ∈ Finset.univ.filter P, ws[i]) ≤ A.ncard := by
  classical
  let fset : Fin ws.length → Finset (Fin (rhNumVerts ws)) :=
    fun i ↦ Finset.univ.filter fun u ↦ u ∈ x'Set ws i.1
  have hdisj : (↑(Finset.univ.filter P) : Set (Fin ws.length)).PairwiseDisjoint fset :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun u hua hub ↦ by
      simp only [fset, Finset.mem_filter] at hua hub
      exact hab (Fin.ext (hua.2.2.symm.trans hub.2.2))
  have hsubA : (Finset.univ.filter P).biUnion fset ⊆ hAf.toFinset := fun u hu ↦ by
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hAf.mem_toFinset.mpr (hsub i hi (Finset.mem_filter.mp hui).2)
  calc (∑ i ∈ Finset.univ.filter P, ws[i])
      = ∑ i ∈ Finset.univ.filter P, (fset i).card := Finset.sum_congr rfl fun i _ ↦ by
          rw [← Set.ncard_coe_finset, show (fset i : Set _) = x'Set ws i.1 by ext; simp [fset],
            ncard_x'Set_fin hstrict i]
    _ = ((Finset.univ.filter P).biUnion fset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ hAf.toFinset.card := Finset.card_le_card hsubA
    _ = A.ncard := by rw [← Set.ncard_coe_finset, hAf.coe_toFinset]

private lemma rhStartSet_eq {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) :
    restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws) =
      z1Set ws ∪ z2Set ws ∪ vSet ws 0 ∪ ⋃ i : Fin (3 * rhM ws), xSet ws i.1 := by
  have ⟨_, _, hlen, hsum, _⟩ := rhStrict_params hstrict
  obtain ⟨t34, t45, t56, t67, t78, t8x, tx4⟩ := rhThresholds ws
  ext u; rw [mem_restrictedStartSet_iff]
  simp only [rhStartBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    u.2, Option.map_some, Option.getD_some, rhStartPair, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Set.mem_union, Set.mem_iUnion, z1Set, z2Set, vSet, xSet, Set.mem_ofPred_eq]
  constructor
  · rintro (((h2 | h3) | h6) | ⟨h0, hs⟩)
    · exact Or.inl (Or.inl (Or.inl h2))
    · exact Or.inl (Or.inl (Or.inr h3))
    · have hb : (2 * rhM ws + 8) * rhBeta ws + 2 ≤ u.1 ∧
          u.1 < (3 * rhM ws + 8) * rhBeta ws + 2 := by
        dsimp [rhKind] at h6; split_ifs at h6 <;> omega
      have hlt := (rhXIdx_spec (show u.1 - ((2 * rhM ws + 8) * rhBeta ws + 2) <
        ws.sum by rw [← hsum]; omega)).1
      refine Or.inr ⟨⟨rhSub ws u.1, ?_⟩, h6, rfl⟩; dsimp only [rhSub]; split_ifs <;> omega
    · exact Or.inl (Or.inr ⟨h0, hs⟩)
  · rintro (((h2 | h3) | ⟨h0, hs⟩) | ⟨_, h6, _⟩)
    · exact Or.inl (Or.inl (Or.inl h2))
    · exact Or.inl (Or.inl (Or.inr h3))
    · exact Or.inr ⟨h0, hs⟩
    · exact Or.inl (Or.inr h6)

private lemma ne_of_kind_ne {ws : StrictThreePartitionInstance} {u v : Fin (rhNumVerts ws)}
    (h : rhKind ws u.1 ≠ rhKind ws v.1) : u ≠ v :=
  fun heq ↦ h (congrArg (fun x : Fin _ ↦ rhKind ws x.1) heq)

private lemma rhGraphOf_adj {adjDir : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {ws : StrictThreePartitionInstance}
    {u v : Fin (rhNumVerts ws)} {k₁ k₂ : ℕ} (hk₁ : rhKind ws u.1 = k₁)
    (hk₂ : rhKind ws v.1 = k₂) (hne : k₁ ≠ k₂)
    (hadj : adjDir (rhM ws) k₁ (rhSub ws u.1) k₂ (rhSub ws v.1) = true) :
    (rhGraphOf adjDir ws).Adj u v :=
  ⟨ne_of_kind_ne (by rw [hk₁, hk₂]; exact hne), by simp [hk₁, hk₂, hadj]⟩

private lemma rhGraphOf_adj_u (adjDir : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (h55 : ∀ m s₁ s₂, adjDir m 5 s₁ 5 s₂ = true) (ws : StrictThreePartitionInstance)
    (u : Fin (rhNumVerts ws)) (hu : u ∈ uSet ws) (v : Fin (rhNumVerts ws))
    (hv : v ∈ uSet ws) (hne : u ≠ v) :
    (rhGraphOf adjDir ws).Adj u v :=
  ⟨hne, by simp [show rhKind ws u.1 = 5 from hu, show rhKind ws v.1 = 5 from hv, h55]⟩

private lemma rhGraph_adj_v_v {ws : StrictThreePartitionInstance} {j₁ j₂ : ℕ}
    {u v : Fin (rhNumVerts ws)} (hu : u ∈ vSet ws j₁) (hv : v ∈ vSet ws j₂)
    (hstep : j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) : (rhGraph ws).Adj u v :=
  ⟨fun h ↦ (by have := hu.2; have := hv.2; rw [h] at *; omega),
    by rcases hstep with h | h <;> simp [rhAdjDir, hu.1, hu.2, hv.1, hv.2, h]⟩

private lemma rhGraph_adj_x_x' {ws : StrictThreePartitionInstance} {i : ℕ}
    {u v : Fin (rhNumVerts ws)} (hu : u ∈ xSet ws i) (hv : v ∈ x'Set ws i) :
    (rhGraph ws).Adj u v :=
  rhGraphOf_adj hu.1 hv.1 (by decide) (by simp [rhAdjDir, hu.2, hv.2])

private lemma z2Set_adj_subset {ws : StrictThreePartitionInstance} {u v : Fin (rhNumVerts ws)}
    (hu : u ∈ z2Set ws) (hadj : (rhGraph ws).Adj u v) : v ∈ z3Set ws := by
  simpa [rhGraph, rhGraphOf, rhAdjDir, show rhKind ws u.1 = 3 from hu, z3Set] using hadj.2

private lemma xSet_adj_subset {ws : StrictThreePartitionInstance} {i : ℕ}
    {u v : Fin (rhNumVerts ws)}
    (hu : u ∈ xSet ws i) (hadj : (rhGraph ws).Adj u v) : v ∈ x'Set ws i := by
  have h : rhKind ws v.1 = 7 ∧ i = rhSub ws v.1 := by
    simpa [rhGraph, rhGraphOf, rhAdjDir, hu.1, hu.2] using hadj.2
  exact ⟨h.1, h.2.symm⟩

private lemma x'Set_adj_subset {ws : StrictThreePartitionInstance} {i : ℕ}
    {u v : Fin (rhNumVerts ws)}
    (hu : u ∈ x'Set ws i) (hadj : (rhGraph ws).Adj u v) : v ∈ xSet ws i ∨ v ∈ ySet ws := by
  have h : rhKind ws v.1 = 1 ∨ rhKind ws v.1 = 6 ∧ rhSub ws v.1 = i := by
    simpa [rhGraph, rhGraphOf, rhAdjDir, hu.1, hu.2] using hadj.2
  exact h.symm

private lemma vSet_adj_subset {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {j : ℕ} {u v : Fin (rhNumVerts ws)}
    (hu : u ∈ vSet ws j) (hadj : (rhGraph ws).Adj u v) :
    (∃ j' < 2 * rhM ws + 3, v ∈ vSet ws j' ∧ (j' + 1 = j ∨ j + 1 = j')) ∨
      (j = 2 * rhM ws + 2 ∧ v ∈ uSet ws) := by
  have h : ((rhKind ws v.1 = 0 ∧ j + 1 = rhSub ws v.1) ∨
      (j = 2 * rhM ws + 2 ∧ rhKind ws v.1 = 5)) ∨
      (rhKind ws v.1 = 0 ∧ rhSub ws v.1 + 1 = j) := by
    simpa [rhGraph, rhGraphOf, rhAdjDir, hu.1, hu.2] using hadj.2
  rcases h with (⟨hk2, hstep⟩ | ⟨hj, hk2⟩) | ⟨hk2, hstep⟩
  · exact Or.inl ⟨rhSub ws v.1, ((mem_vSet_iff hstrict).mp ⟨hk2, rfl⟩).1, ⟨hk2, rfl⟩,
      Or.inr hstep⟩
  · exact Or.inr ⟨hj, hk2⟩
  · exact Or.inl ⟨rhSub ws v.1, ((mem_vSet_iff hstrict).mp ⟨hk2, rfl⟩).1, ⟨hk2, rfl⟩,
      Or.inl hstep⟩

/-! ### Section 3: Proposition 4.1 (Exact Equivalence with Strict 3-Partition) -/

private lemma mem_rt_succ {V : Type*} {G : SimpleGraph V} {S : Set V} {W : ℕ → Set V}
    {t : ℕ} {u v : V} (hu : u ∈ rabbitTerritory G.toDigraph S W t) (hadj : G.Adj u v)
    (hv : v ∉ W (t + 1)) : v ∈ rabbitTerritory G.toDigraph S W (t + 1) := by
  rw [rabbitTerritory_succ]; exact ⟨⟨u, hu, (SimpleGraph.toDigraph_adj _ _ _).mpr hadj⟩, hv⟩

private lemma pred_of_mem_rt_succ {V : Type*} {G : SimpleGraph V} {S : Set V} {W : ℕ → Set V}
    {t : ℕ} {v : V} (hv : v ∈ rabbitTerritory G.toDigraph S W (t + 1)) :
    ∃ u ∈ rabbitTerritory G.toDigraph S W t, G.Adj v u := by
  rw [rabbitTerritory_succ] at hv; obtain ⟨u, hu, hadj⟩ := hv.1
  exact ⟨u, hu, ((SimpleGraph.toDigraph_adj _ _ _).mp hadj).symm⟩

private lemma forced_W_eq {ws : StrictThreePartitionInstance} {A W : Set (Fin (rhNumVerts ws))}
    (hA : A.ncard = rhBeta ws) (hWf : W.Finite) (hWc : W.ncard ≤ rhBeta ws)
    (hsub : A ⊆ W) : W = A :=
  (Set.eq_of_subset_of_ncard_le hsub (hA ▸ hWc) hWf).symm

private lemma uSet_inescapable {ws : StrictThreePartitionInstance}
    {G : SimpleGraph (Fin (rhNumVerts ws))}
    (hU : ∀ u ∈ uSet ws, ∀ v ∈ uSet ws, u ≠ v → G.Adj u v)
    {S : Set (Fin (rhNumVerts ws))} {W : ℕ → Set (Fin (rhNumVerts ws))}
    (hW : StrategyUses W (rhBeta ws)) (hwin : IsWinningStrategy G.toDigraph S W) :
    ∀ t : ℕ, Disjoint (rabbitTerritory G.toDigraph S W t) (uSet ws) := by
  classical
  rw [strategyUses_iff] at hW; intro t; rw [Set.disjoint_left]; intro u₀ hu₀R hu₀U
  obtain ⟨v, hv, rfl⟩ :=
    (mem_rabbitTerritory_iff_exists_finiteEscapeWalk G.toDigraph S W t u₀).mp hu₀R
  rw [isFiniteEscapeWalk_iff] at hv; rcases hv with ⟨hv0, hvW, hvA⟩
  have hex : ∀ (s : ℕ) (prev : Fin (rhNumVerts ws)),
      ∃ u' ∈ uSet ws, u' ≠ prev ∧ u' ∉ W s := fun s prev ↦ by
    by_contra hnone; push Not at hnone
    have hsub : uSet ws ⊆ insert prev (W s) := fun x hx ↦
      by_cases (fun hxp : x = prev ↦ Or.inl hxp) fun hxp ↦ Or.inr (hnone x hx hxp)
    have hle := (Set.ncard_le_ncard hsub ((hW s).1.insert prev)).trans (Set.ncard_insert_le _ _)
    rw [ncard_kindSets.2.2.2.2] at hle; have := (hW s).2; omega
  let w : ℕ → Fin (rhNumVerts ws) := Nat.rec (v 0) fun s prev ↦
    if s < t then v (s + 1) else Classical.choose (hex (s + 1) prev)
  have hw_le : ∀ s ≤ t, w s = v s := fun s hs ↦ by
    induction s with
    | zero => rfl
    | succ s _ => exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hw_gt (d : ℕ) : w (t + d + 1) = Classical.choose (hex (t + d + 1) (w (t + d))) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hw_uSet : ∀ d : ℕ, w (t + d) ∈ uSet ws := fun d ↦ by
    induction d with
    | zero => rw [add_zero, hw_le t le_rfl]; exact hu₀U
    | succ d _ => rw [← add_assoc, hw_gt d]; exact (Classical.choose_spec (hex _ _)).1
  have hw_esc : IsEscapeWalk G.toDigraph S W w := by
    rw [isEscapeWalk_iff]
    refine ⟨by rw [hw_le 0 (Nat.zero_le t)]; exact hv0, fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hs : s ≤ t
      · rw [hw_le s hs]; exact hvW s hs
      · obtain ⟨d, rfl⟩ : ∃ d, s = t + d + 1 := ⟨s - t - 1, by omega⟩
        rw [hw_gt d]; exact (Classical.choose_spec (hex (t + d + 1) (w (t + d)))).2.2
    · by_cases hs : s < t
      · rw [hw_le s hs.le, hw_le (s + 1) hs]; exact hvA s hs
      · obtain ⟨d, rfl⟩ : ∃ d, s = t + d := ⟨s - t, by omega⟩
        rw [hw_gt d]
        have hspec := Classical.choose_spec (hex (t + d + 1) (w (t + d)))
        exact (SimpleGraph.toDigraph_adj _ _ _).mpr (hU _ (hw_uSet d) _ hspec.1 hspec.2.1.symm)
  exact (not_isWinningStrategy_iff_exists_escapeWalk G.toDigraph S W).mpr ⟨w, hw_esc⟩ hwin

private lemma no_exit_to_uSet {ws : StrictThreePartitionInstance}
    {G : SimpleGraph (Fin (rhNumVerts ws))}
    (hU : ∀ u ∈ uSet ws, ∀ v ∈ uSet ws, u ≠ v → G.Adj u v)
    {S : Set (Fin (rhNumVerts ws))} {W : ℕ → Set (Fin (rhNumVerts ws))}
    (hW : StrategyUses W (rhBeta ws)) (hwin : IsWinningStrategy G.toDigraph S W)
    {a : Fin (rhNumVerts ws)} (ha : ∀ u ∈ uSet ws, G.Adj a u) (t : ℕ) :
    a ∉ rabbitTerritory G.toDigraph S W t := by
  intro haR; have hW' := strategyUses_iff.mp hW
  have hex : ∃ u ∈ uSet ws, u ∉ W (t + 1) := by
    by_contra hnone; push Not at hnone
    have hle := (Set.ncard_le_ncard hnone (hW' (t + 1)).1).trans (hW' (t + 1)).2
    rw [ncard_kindSets.2.2.2.2] at hle; omega
  obtain ⟨u, huU, huW⟩ := hex
  exact (Set.disjoint_left.mp (uSet_inescapable hU hW hwin (t + 1))
    (mem_rt_succ haR (ha u huU) huW)) huU

private lemma rh_init_step0 {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) {G : SimpleGraph (Fin (rhNumVerts ws))}
    (hU : ∀ u ∈ uSet ws, ∀ v ∈ uSet ws, u ≠ v → G.Adj u v)
    (hZ1U : ∀ z ∈ z1Set ws, ∀ u ∈ uSet ws, G.Adj z u) {S : Set (Fin (rhNumVerts ws))}
    (hStartEq : S = z1Set ws ∪ z2Set ws ∪ vSet ws 0 ∪ ⋃ i : Fin (3 * rhM ws), xSet ws i.1)
    {W : ℕ → Set (Fin (rhNumVerts ws))}
    (hW : StrategyUses W (rhBeta ws)) (hwin : IsWinningStrategy G.toDigraph S W) :
    W 0 = z1Set ws ∧ z2Set ws ⊆ rabbitTerritory G.toDigraph S W 0 ∧
      vSet ws 0 ⊆ rabbitTerritory G.toDigraph S W 0 ∧
      ∀ i : Fin ws.length, xSet ws i.1 ⊆ rabbitTerritory G.toDigraph S W 0 := by
  have ⟨_, _, hlen, _, _⟩ := rhStrict_params hstrict
  have hW' := strategyUses_iff.mp hW
  have hW0 : W 0 = z1Set ws := forced_W_eq ncard_kindSets.2.1 (hW' 0).1 (hW' 0).2 fun u hu ↦
    by_contra fun huW ↦ no_exit_to_uSet hU hW hwin (hZ1U u hu) 0
      (by rw [rabbitTerritory_zero, hStartEq]; exact ⟨Or.inl (Or.inl (Or.inl hu)), huW⟩)
  refine ⟨hW0, fun u hu ↦ ?_, fun u hu ↦ ?_, fun i u hu ↦ ?_⟩
  · rw [rabbitTerritory_zero, hStartEq]
    exact ⟨Or.inl (Or.inl (Or.inr hu)),
      fun h1 ↦ by rw [hW0] at h1; have : rhKind ws u.1 = 3 := hu; have : _ = 2 := h1; omega⟩
  · rw [rabbitTerritory_zero, hStartEq]
    exact ⟨Or.inl (Or.inr hu),
      fun h1 ↦ by rw [hW0] at h1; have := hu.1; have : rhKind ws u.1 = 2 := h1; omega⟩
  · rw [rabbitTerritory_zero, hStartEq]
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨⟨i.1, by have := i.2; omega⟩, hu⟩),
      fun h1 ↦ by rw [hW0] at h1; have := hu.1; have : rhKind ws u.1 = 2 := h1; omega⟩

/-- When `ws` is a strict 3-Partition instance, at least `β` hunters are always needed in the
Figure 2 graph. -/
theorem le_restrictedHuntingNumber_of_strict {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) :
    ws.sum / (ws.length / 3) ≤
      restrictedHuntingNumber (threePartitionToRestrictedHunting ws).1.1.2.toDigraph
        (restrictedStartSet (threePartitionToRestrictedHunting ws).1.1
          (threePartitionToRestrictedHunting ws).1.2) := by
  rw [restrictedHuntingNumber_congr (threePartitionToRestrictedHunting_strict hstrict)]
  change rhBeta ws ≤ restrictedHuntingNumber (rhGraph ws).toDigraph
    (restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws))
  rw [le_restrictedHuntingNumber_iff]; rintro k hk ⟨W, hW, hwin⟩
  have hW' := strategyUses_iff.mp hW
  have hex : ∃ z ∈ z1Set ws, z ∉ W 0 := by
    by_contra hnone; push Not at hnone
    have hle := (Set.ncard_le_ncard hnone (hW' 0).1).trans (hW' 0).2
    rw [ncard_kindSets.2.1] at hle; omega
  obtain ⟨z, hz1, hzW⟩ := hex
  have hzR0 : z ∈ rabbitTerritory (rhGraph ws).toDigraph
      (restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws)) W 0 := by
    rw [rabbitTerritory_zero, rhStartSet_eq hstrict]; exact ⟨Or.inl (Or.inl (Or.inl hz1)), hzW⟩
  exact no_exit_to_uSet (rhGraphOf_adj_u rhAdjDir (fun _ _ _ ↦ by simp [rhAdjDir]) ws)
    (hW.mono hk.le) hwin (fun _ hu ↦ rhGraphOf_adj hz1 hu (by decide) (by simp [rhAdjDir])) 0 hzR0

private lemma rh_forward {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) (hpart : HasListThreePartition ws) :
    restrictedHuntingNumber (rhGraph ws).toDigraph
      (restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws)) ≤ rhBeta ws := by
  classical
  have ⟨hmPos, _, hlen, hsum, _⟩ := rhStrict_params hstrict
  rcases hasListThreePartition_iff.mp hpart with ⟨m', β', p, _, hlen', hsum', hbins⟩
  have hmEq : rhM ws = m' := by omega
  have hβEq : rhBeta ws = β' := Nat.mul_left_cancel (by omega : 0 < m')
    (calc m' * rhBeta ws = rhM ws * rhBeta ws := by rw [hmEq]
      _ = ws.sum := hsum
      _ = m' * β' := hsum')
  let W : ℕ → Set (Fin (rhNumVerts ws)) := fun t ↦
    if t = 0 then z1Set ws else if t = 1 then z3Set ws
    else if t ≤ 2 * rhM ws + 1 then
      if t % 2 = 0 then ySet ws
      else ⋃ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ (p i).1 = (t - 3) / 2),
        x'Set ws i.1
    else if t ≤ 4 * rhM ws + 3 then vSet ws (4 * rhM ws + 4 - t) else ∅
  have hWy : ∀ {t}, 2 ≤ t → t ≤ 2 * rhM ws + 1 → t % 2 = 0 → W t = ySet ws :=
    fun {t} _ _ _ ↦ by dsimp only [W]; split_ifs <;> first | rfl | omega
  have hWv : ∀ {t}, 2 * rhM ws + 2 ≤ t → t ≤ 4 * rhM ws + 3 →
      W t = vSet ws (4 * rhM ws + 4 - t) :=
    fun {t} _ _ ↦ by dsimp only [W]; split_ifs <;> first | rfl | omega
  rw [restrictedHuntingNumber_le_iff]; simp_rw [strategyUses_iff, isWinningStrategy_iff]
  refine ⟨W, fun t ↦ ⟨Set.toFinite _, ?_⟩, 4 * rhM ws + 3, ?_⟩
  · dsimp only [W]; split_ifs with h0 h1 h23 hpe h43
    · rw [ncard_kindSets.2.1]
    · rw [ncard_kindSets.2.2.2.1]
    · rw [ncard_kindSets.1]
    · let j : Fin m' := ⟨(t - 3) / 2, by omega⟩
      let Ij := Finset.univ.filter fun i : Fin ws.length ↦ p i = j
      let fset : Fin ws.length → Finset (Fin (rhNumVerts ws)) :=
        fun i ↦ Finset.univ.filter fun u ↦ u ∈ x'Set ws i.1
      have hflt : (Finset.univ.filter fun i : Fin ws.length ↦ (p i).1 = (t - 3) / 2) = Ij := by
        ext i; simp [Ij, j, Fin.ext_iff]
      have hcoe : (⋃ i ∈ Ij, x'Set ws i.1) = ((Ij.biUnion fset : Finset _) : Set _) := by
        ext u; simp [fset]
      rw [hflt, hcoe, Set.ncard_coe_finset]
      calc (Ij.biUnion fset).card ≤ ∑ i ∈ Ij, (fset i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ Ij, ws[i] := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Set.ncard_coe_finset, show (fset i : Set _) = x'Set ws i.1 by ext; simp [fset],
              ncard_x'Set_fin hstrict i]
        _ = β' := (hbins j).2
        _ = rhBeta ws := hβEq.symm
    · rw [ncard_vSet hstrict (by omega)]
    · simp
  · rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨v, hv, _⟩ := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk _ _ _ _ x).mp hx
    rw [isFiniteEscapeWalk_iff] at hv; obtain ⟨hv0, hvW, hvA⟩ := hv
    have hvA' : ∀ t < 4 * rhM ws + 3, (rhGraph ws).Adj (v t) (v (t + 1)) :=
      fun t ht ↦ (SimpleGraph.toDigraph_adj _ _ _).mp (hvA t ht)
    rw [rhStartSet_eq hstrict] at hv0; simp only [Set.mem_union, Set.mem_iUnion] at hv0
    rcases hv0 with ((hz1 | hz2) | hv0) | ⟨i, hxi⟩
    · exact hvW 0 (Nat.zero_le _) (by simp [W, hz1])
    · exact hvW 1 (by omega) (by simp [W, z2Set_adj_subset hz2 (hvA' 0 (by omega))])
    · have hup : ∀ t ≤ 2 * rhM ws + 2,
          ∃ j < 2 * rhM ws + 3, j ≤ t ∧ j % 2 = t % 2 ∧ v t ∈ vSet ws j := fun t ht ↦ by
        induction t with
        | zero => exact ⟨0, by omega, le_rfl, rfl, hv0⟩
        | succ t ih =>
          obtain ⟨j, _, _, _, hvj⟩ := ih (by omega)
          rcases vSet_adj_subset hstrict hvj (hvA' t (by omega)) with ⟨j', hj', hvj', _⟩ | _
          · exact ⟨j', hj', by omega, by omega, hvj'⟩
          · omega
      obtain ⟨j0, _, _, _, hv2m2⟩ := hup (2 * rhM ws + 2) le_rfl
      have hne2m2 : j0 ≠ 2 * rhM ws + 2 := fun heq ↦ hvW (2 * rhM ws + 2) (by omega) (by
        rw [hWv le_rfl (by omega), show 4 * rhM ws + 4 - (2 * rhM ws + 2) =
          2 * rhM ws + 2 by omega]; exact heq ▸ hv2m2)
      have hdown : ∀ r ≤ 2 * rhM ws + 1, ∃ j ≤ 2 * rhM ws + 1 - r, j % 2 = r % 2 ∧
            v (2 * rhM ws + 2 + r) ∈ vSet ws j := fun r hr ↦ by
        induction r with
        | zero => exact ⟨j0, by omega, by omega, by simpa using hv2m2⟩
        | succ r ih =>
          obtain ⟨j, _, _, hvj⟩ := ih (by omega)
          rcases vSet_adj_subset hstrict hvj (hvA' (2 * rhM ws + 2 + r) (by omega)) with
            ⟨j', _, hvj', _⟩ | _
          · have hne_tgt : j' ≠ 2 * rhM ws + 1 - r := fun heq ↦
              hvW (2 * rhM ws + 2 + (r + 1)) (by omega) (by
                rw [hWv (by omega) (by omega), show 4 * rhM ws + 4 -
                  (2 * rhM ws + 2 + (r + 1)) = 2 * rhM ws + 1 - r by omega]; exact heq ▸ hvj')
            exact ⟨j', by omega, by omega, by simpa [Nat.add_assoc] using hvj'⟩
          · omega
      obtain ⟨jf, _, _, _⟩ := hdown (2 * rhM ws + 1) le_rfl; omega
    · have hkeep : ∀ t ≤ 2 * rhM ws + 1,
          (t % 2 = 0 → v t ∈ xSet ws i.1) ∧ (t % 2 = 1 → v t ∈ x'Set ws i.1) := fun t ht ↦ by
        induction t with
        | zero => exact ⟨fun _ ↦ hxi, fun h ↦ by omega⟩
        | succ t ih =>
          obtain ⟨ih0, ih1⟩ := ih (by omega)
          refine ⟨fun hpar ↦ ?_, fun _ ↦ xSet_adj_subset (ih0 (by omega)) (hvA' t (by omega))⟩
          rcases x'Set_adj_subset (ih1 (by omega)) (hvA' t (by omega)) with hx | hy
          · exact hx
          · exact (hvW (t + 1) (by omega) (hWy (by omega) ht hpar ▸ hy)).elim
      let i' : Fin ws.length := ⟨i.1, by omega⟩
      let t₀ : ℕ := 2 * (p i').1 + 3
      have ht₀_le : t₀ ≤ 2 * rhM ws + 1 := by have := (p i').2; omega
      apply hvW t₀ (by omega)
      have hWt₀ : W t₀ =
          ⋃ q ∈ Finset.univ.filter (fun q : Fin ws.length ↦ (p q).1 = (t₀ - 3) / 2),
            x'Set ws q.1 := by
        dsimp only [W]
        rw [ite_eq_right_iff.mpr (fun h ↦ by simp [t₀] at h),
          ite_eq_right_iff.mpr (fun h ↦ by simp [t₀] at h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ht₀_le h),
          ite_eq_right_iff.mpr (fun h ↦ by simp [t₀] at h)]
      rw [hWt₀, Set.mem_iUnion]; refine ⟨i', ?_⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by dsimp [t₀]; omega, (hkeep t₀ ht₀_le).2 (by omega)⟩

private lemma rh_backward {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws)
    (hle : restrictedHuntingNumber (rhGraph ws).toDigraph
      (restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws)) ≤ rhBeta ws) :
    HasListThreePartition ws := by
  classical
  rw [← hasSumPartition_iff_hasListThreePartition hstrict]; by_contra hnot
  have ⟨hmPos, hβ3, hlen, hsum, haPos⟩ := rhStrict_params hstrict
  let S := restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws)
  have hStartEq := rhStartSet_eq hstrict
  rw [restrictedHuntingNumber_le_iff] at hle; rcases hle with ⟨W, hW, hwin⟩
  have hW' := strategyUses_iff.mp hW
  have hneK : ∀ {u : Fin (rhNumVerts ws)} {a b},
      rhKind ws u.1 = a → rhKind ws u.1 = b → a ≠ b → False :=
    fun h1 h2 hne ↦ hne (h1.symm.trans h2)
  have hU := rhGraphOf_adj_u rhAdjDir (fun _ _ _ ↦ by simp [rhAdjDir]) ws
  have hnoU : ∀ a, (∀ u ∈ uSet ws, (rhGraph ws).Adj a u) →
      ∀ t, a ∉ rabbitTerritory (rhGraph ws).toDigraph S W t :=
    fun a ha t ↦ no_exit_to_uSet hU hW hwin ha t
  have hv_ne : ∀ j < 2 * rhM ws + 3, (vSet ws j).Nonempty := fun j hj ↦
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_vSet hstrict hj]; omega)
  have hx_ne : ∀ i : Fin ws.length, (xSet ws i.1).Nonempty := fun i ↦
    Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_xSet hstrict (by have := i.2; omega)]; have := haPos i.1 i.2; omega)
  have hx'_ne : ∀ i : Fin ws.length, (x'Set ws i.1).Nonempty := fun i ↦
    Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_x'Set hstrict (by have := i.2; omega)]; have := haPos i.1 i.2; omega)
  obtain ⟨_, hR0_z2, hR0_v0, hR0_x⟩ := rh_init_step0 hstrict hU
    (fun _ hz _ hu ↦ rhGraphOf_adj hz hu (by decide) (by simp [rhAdjDir])) hStartEq hW hwin
  have hW1 : W 1 = z3Set ws := forced_W_eq ncard_kindSets.2.2.2.1 (hW' 1).1 (hW' 1).2 fun u hu ↦
    by_contra fun huW ↦ by
      obtain ⟨z2, hz2⟩ :=
        Set.nonempty_of_ncard_ne_zero (s := z2Set ws) (by rw [ncard_kindSets.2.2.1]; omega)
      exact hnoU u (fun _ hv ↦ rhGraphOf_adj hu hv (by decide) (by simp [rhAdjDir])) 1
        (mem_rt_succ (hR0_z2 hz2) (rhGraphOf_adj hz2 hu (by decide) (by simp [rhAdjDir])) huW)
  have hR1_v1 : vSet ws 1 ⊆ rabbitTerritory (rhGraph ws).toDigraph S W 1 := fun u hu ↦ by
    obtain ⟨v0, hv0⟩ := hv_ne 0 (by omega)
    exact mem_rt_succ (hR0_v0 hv0) (rhGraph_adj_v_v hv0 hu (Or.inl rfl))
      fun h1 ↦ hneK hu.1 (hW1 ▸ h1) (by decide)
  have hR1_x' : ∀ i : Fin ws.length, x'Set ws i.1 ⊆ rabbitTerritory (rhGraph ws).toDigraph S W 1 :=
    fun i u hu ↦ by
      obtain ⟨xi, hxi⟩ := hx_ne i
      exact mem_rt_succ (hR0_x i hxi) (rhGraph_adj_x_x' hxi hu)
        fun h1 ↦ hneK hu.1 (hW1 ▸ h1) (by decide)
  have hparX : ∀ t i,
      (t % 2 = 0 → ∀ u ∈ x'Set ws i, u ∉ rabbitTerritory (rhGraph ws).toDigraph S W t) ∧
      (t % 2 = 1 → ∀ u ∈ xSet ws i, u ∉ rabbitTerritory (rhGraph ws).toDigraph S W t) := by
    intro t; induction t with
    | zero =>
      refine fun i ↦ ⟨fun _ u hu huR ↦ ?_, fun h ↦ by omega⟩
      dsimp only [S] at huR
      rw [rabbitTerritory_zero, hStartEq] at huR
      have huS := huR.1; simp only [Set.mem_union, Set.mem_iUnion] at huS
      rcases huS with ((h2 | h3) | h0) | ⟨_, h6⟩
      · exact hneK hu.1 h2 (by decide)
      · exact hneK hu.1 h3 (by decide)
      · exact hneK hu.1 h0.1 (by decide)
      · exact hneK hu.1 h6.1 (by decide)
    | succ t ih =>
      refine fun i ↦ ⟨fun _ u hu huR ↦ ?_, fun _ u hu huR ↦ ?_⟩
      · obtain ⟨w, hwR, huw⟩ := pred_of_mem_rt_succ huR
        rcases x'Set_adj_subset hu huw with hx | hy
        · exact (ih i).2 (by omega) w hx hwR
        · exact hnoU w (fun _ hv ↦ rhGraphOf_adj hy hv (by decide) (by simp [rhAdjDir])) t hwR
      · obtain ⟨w, hwR, huw⟩ := pred_of_mem_rt_succ huR
        exact (ih i).1 (by omega) w (xSet_adj_subset hu huw) hwR
  let Xall : Set (Fin (rhNumVerts ws)) := ⋃ i : Fin ws.length, (xSet ws i.1 ∪ x'Set ws i.1)
  have hexT : ∃ T : ℕ, Disjoint (rabbitTerritory (rhGraph ws).toDigraph S W T) Xall := by
    rw [isWinningStrategy_iff] at hwin; obtain ⟨T, hT⟩ := hwin; exact ⟨T, by simp [S, hT]⟩
  let T₀ := Nat.find hexT
  have hT₀_disj : Disjoint (rabbitTerritory (rhGraph ws).toDigraph S W T₀) Xall :=
    Nat.find_spec hexT
  have hT₀_ge2 : 2 ≤ T₀ := by
    let i0 : Fin ws.length := ⟨0, by omega⟩
    obtain ⟨x0, hx0⟩ := hx_ne i0; obtain ⟨x0', hx0'⟩ := hx'_ne i0
    have h0 : ¬ Disjoint (rabbitTerritory (rhGraph ws).toDigraph S W 0) Xall :=
      Set.not_disjoint_iff.mpr ⟨x0, hR0_x i0 hx0, Set.mem_iUnion.mpr ⟨i0, Or.inl hx0⟩⟩
    have h1 : ¬ Disjoint (rabbitTerritory (rhGraph ws).toDigraph S W 1) Xall :=
      Set.not_disjoint_iff.mpr ⟨x0', hR1_x' i0 hx0', Set.mem_iUnion.mpr ⟨i0, Or.inr hx0'⟩⟩
    by_contra hlt; rcases (by omega : T₀ = 0 ∨ T₀ = 1) with h | h <;> rw [h] at hT₀_disj <;>
      contradiction
  have hstep_odd : ∀ t < T₀, t % 2 = 1 → W (t + 1) = ySet ws ∧
      ∃ i : Fin ws.length, xSet ws i.1 ⊆ rabbitTerritory (rhGraph ws).toDigraph S W (t + 1) := by
    intro t ht hpar
    obtain ⟨w, hwR, hwX⟩ := Set.not_disjoint_iff.mp (Nat.find_min hexT ht)
    obtain ⟨i, hxi | hx'i⟩ := Set.mem_iUnion.mp hwX
    · exact ((hparX t i.1).2 hpar w hxi hwR).elim
    · have hWy : W (t + 1) = ySet ws := forced_W_eq ncard_kindSets.1 (hW' _).1 (hW' _).2
        fun y hy ↦ by_contra fun hyW ↦ hnoU y
          (fun _ hv ↦ rhGraphOf_adj hy hv (by decide) (by simp [rhAdjDir])) (t + 1)
          (mem_rt_succ hwR (rhGraphOf_adj hx'i.1 hy (by decide) (by simp [rhAdjDir])) hyW)
      refine ⟨hWy, i, fun x hx ↦ mem_rt_succ hwR (rhGraph_adj_x_x' hx hx'i).symm
        (fun h1 ↦ hneK hx.1 (hWy ▸ h1) (by decide))⟩
  have hT₀_odd : T₀ % 2 = 1 := by
    by_contra heven; obtain ⟨_, i, hi⟩ := hstep_odd (T₀ - 1) (by omega) (by omega)
    rw [show T₀ - 1 + 1 = T₀ by omega] at hi; obtain ⟨x0, hx0⟩ := hx_ne i
    exact (Set.disjoint_left.mp hT₀_disj (hi hx0)) (Set.mem_iUnion.mpr ⟨i, Or.inl hx0⟩)
  let K := T₀ / 2
  have hKpos : 1 ≤ K := by omega
  have hT₀_eq : T₀ = 2 * K + 1 := by omega
  have hWy_even : ∀ r < K, W (2 * r + 2) = ySet ws :=
    fun r hr ↦ (hstep_odd (2 * r + 1) (by omega) (by omega)).1
  have hX'_cov : ∀ i : Fin ws.length, ∃ r : Fin K, x'Set ws i.1 ⊆ W (2 * r.1 + 3) := fun i ↦ by
    by_contra hnone; push Not at hnone
    have hkeep : ∀ r ≤ K,
        (rabbitTerritory (rhGraph ws).toDigraph S W (2 * r + 1) ∩ x'Set ws i.1).Nonempty := by
      intro r hr; induction r with
      | zero => obtain ⟨x', hx'⟩ := hx'_ne i; exact ⟨x', hR1_x' i hx', hx'⟩
      | succ r ih =>
        obtain ⟨x'0, hx'0R, _⟩ := ih (by omega)
        have hxR : xSet ws i.1 ⊆ rabbitTerritory (rhGraph ws).toDigraph S W (2 * r + 2) :=
          fun x hx ↦ mem_rt_succ hx'0R (rhGraph_adj_x_x' hx ‹_›).symm
            (fun h1 ↦ hneK hx.1 (hWy_even r (by omega) ▸ h1) (by decide))
        obtain ⟨x'1, hx'1, hx'1W⟩ := Set.not_subset.mp (hnone ⟨r, by omega⟩)
        obtain ⟨x0, hx0⟩ := hx_ne i
        exact ⟨x'1, mem_rt_succ (hxR hx0) (rhGraph_adj_x_x' hx0 hx'1) hx'1W, hx'1⟩
    obtain ⟨x', hx'R, hx'⟩ := hkeep K le_rfl; rw [← hT₀_eq] at hx'R
    exact (Set.disjoint_left.mp hT₀_disj hx'R) (Set.mem_iUnion.mpr ⟨i, Or.inr hx'⟩)
  let H : Finset (Fin K) :=
    Finset.univ.filter fun r ↦ (W (2 * r.1 + 3) ∩ ⋃ i : Fin ws.length, x'Set ws i.1).Nonempty
  let f : Fin ws.length → Fin K := fun i ↦ Classical.choose (hX'_cov i)
  have hf_sub : ∀ i, x'Set ws i.1 ⊆ W (2 * (f i).1 + 3) := fun i ↦ Classical.choose_spec (hX'_cov i)
  have hf_mem : ∀ i, f i ∈ H := fun i ↦ by
    obtain ⟨x', hx'⟩ := hx'_ne i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hf_sub i hx', Set.mem_iUnion.mpr ⟨i, hx'⟩⟩
  have hH_ge : rhM ws < H.card := by
    by_contra hleM; push Not at hleM
    have hbin_le : ∀ r : Fin K,
        (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ f i = r), ws[i]) ≤ rhBeta ws :=
      fun r ↦ (sum_x'Set_filter_le hstrict (hW' _).1 fun i hi ↦ hi ▸ hf_sub i).trans (hW' _).2
    have hsum_all :
        (∑ r ∈ H, ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ f i = r), ws[i]) =
        rhM ws * rhBeta ws := by
      rw [Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hf_mem i), sum_fin_getElem_eq_sum, hsum]
    have hsum_le : rhM ws * rhBeta ws ≤ H.card * rhBeta ws := by
      rw [← hsum_all]; exact (Finset.sum_le_sum fun r _ ↦ hbin_le r).trans_eq (by simp)
    have hH_eq : H.card = rhM ws := by nlinarith
    have hbin_eq : ∀ r ∈ H,
        (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ f i = r), ws[i]) = rhBeta ws :=
      (Finset.sum_eq_sum_iff_of_le fun r _ ↦ hbin_le r).mp
        (by rw [hsum_all, Finset.sum_const, smul_eq_mul, hH_eq])
    let e := H.equivFinOfCardEq hH_eq; rw [hasSumPartition_iff] at hnot
    refine hnot ⟨rhM ws, rhBeta ws, fun i ↦ e ⟨f i, hf_mem i⟩, hmPos, hlen.symm, hsum.symm,
      fun j ↦ ?_⟩
    let r := e.symm j
    have hflt : (Finset.univ.filter fun i : Fin ws.length ↦ e ⟨f i, hf_mem i⟩ = j) =
        Finset.univ.filter fun i : Fin ws.length ↦ f i = r.1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ congrArg Subtype.val ((e.symm_apply_apply _).symm.trans (congrArg e.symm h)),
        fun h ↦ (Subtype.ext h : (⟨f i, hf_mem i⟩ : H) = r) ▸ e.apply_symm_apply j⟩
    rw [hflt]; exact hbin_eq r.1 r.2
  have hK_ge : rhM ws + 1 ≤ K := Nat.lt_of_lt_of_le hH_ge (by simpa using Finset.card_le_univ H)
  let H' : Finset (Fin K) := H.filter fun r ↦ r.1 < K - 1
  have hH'_ge : rhM ws ≤ H'.card := by
    have hsub : H ⊆ insert ⟨K - 1, by omega⟩ H' := fun r hr ↦ by
      by_cases hlt : r.1 < K - 1
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, hlt⟩)
      · simp [(Fin.ext (by dsimp; omega) : r = ⟨K - 1, by omega⟩)]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  have hno_vLast :
      ∀ t, ∀ u ∈ vSet ws (2 * rhM ws + 2), u ∉ rabbitTerritory (rhGraph ws).toDigraph S W t :=
    fun t u hu ↦ hnoU u
      (fun _ hv ↦ rhGraphOf_adj hu.1 hv (by decide) (by simp [rhAdjDir, hu.2])) t
  have hR2_v2 : vSet ws 2 ⊆ rabbitTerritory (rhGraph ws).toDigraph S W 2 := fun u hu ↦ by
    obtain ⟨v1, hv1⟩ := hv_ne 1 (by omega)
    exact mem_rt_succ (hR1_v1 hv1) (rhGraph_adj_v_v hv1 hu (Or.inl rfl))
      fun h1 ↦ hneK hu.1 (hWy_even 0 hKpos ▸ h1) (by decide)
  have hV_walk : ∀ r ≤ K - 1, ∃ j : ℕ, 2 + 2 * (H.filter fun s : Fin K ↦ s.1 < r).card ≤ j ∧
      j ≤ 2 * rhM ws + 2 ∧
      (rabbitTerritory (rhGraph ws).toDigraph S W (2 * r + 2) ∩ vSet ws j).Nonempty := by
    intro r hr; induction r with
    | zero =>
      obtain ⟨v2, hv2⟩ := hv_ne 2 (by omega); exact ⟨2, by simp, by omega, v2, hR2_v2 hv2, hv2⟩
    | succ r ih =>
      obtain ⟨j, hjge, hjle, v_cur, hvR, hv_cur⟩ := ih (by omega)
      have hj_lt : j < 2 * rhM ws + 2 :=
        (eq_or_lt_of_le hjle).elim (fun h ↦ (hno_vLast _ v_cur (h ▸ hv_cur) hvR).elim) id
      let rF : Fin K := ⟨r, by omega⟩
      have adv : ¬ (vSet ws (j + 1) ⊆ W (2 * r + 3)) → j + 2 ≤ 2 * rhM ws + 2 ∧
          (rabbitTerritory (rhGraph ws).toDigraph S W (2 * (r + 1) + 2) ∩
            vSet ws (j + 2)).Nonempty := fun hnotSub ↦ by
        obtain ⟨v_nxt, hv_nxt, hv_nxtW⟩ := Set.not_subset.mp hnotSub
        have hv_nxtR := mem_rt_succ hvR (rhGraph_adj_v_v hv_cur hv_nxt (Or.inl rfl)) hv_nxtW
        have hj1_lt : j + 1 < 2 * rhM ws + 2 :=
          (eq_or_lt_of_le (by omega : j + 1 ≤ 2 * rhM ws + 2)).elim
            (fun h ↦ (hno_vLast _ v_nxt (h ▸ hv_nxt) hv_nxtR).elim) id
        obtain ⟨v_2, hv_2⟩ := hv_ne (j + 2) (by omega)
        refine ⟨by omega, v_2,
          mem_rt_succ hv_nxtR (rhGraph_adj_v_v hv_nxt hv_2 (Or.inl rfl)) ?_, hv_2⟩
        rw [show 2 * (r + 1) + 1 + 1 = 2 * (r + 1) + 2 by omega]
        exact fun h1 ↦ hneK hv_2.1 (hWy_even (r + 1) (by omega) ▸ h1) (by decide)
      by_cases hrH : rF ∈ H
      · have hnotSub : ¬ (vSet ws (j + 1) ⊆ W (2 * r + 3)) := fun hsub ↦ by
          have hWeq := forced_W_eq (ncard_vSet hstrict (by omega)) (hW' _).1 (hW' _).2 hsub
          obtain ⟨x', hx'W, hx'U⟩ := (Finset.mem_filter.mp hrH).2
          rw [hWeq] at hx'W; obtain ⟨i, hx'i⟩ := Set.mem_iUnion.mp hx'U
          exact hneK hx'W.1 hx'i.1 (by decide)
        have hfilt : H.filter (fun s : Fin K ↦ s.1 < r + 1) =
            insert rF (H.filter fun s : Fin K ↦ s.1 < r) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, rF]
          exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp h2)).imp
              (fun h ↦ Fin.ext h) (⟨h1, ·⟩),
            fun h ↦ h.elim (fun h ↦ h ▸ ⟨hrH, lt_add_one _⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
        have hcardEq : (H.filter fun s : Fin K ↦ s.1 < r + 1).card =
            (H.filter fun s : Fin K ↦ s.1 < r).card + 1 := by
          rw [hfilt, Finset.card_insert_of_notMem (by simp [rF])]
        obtain ⟨hle2, hne2⟩ := adv hnotSub; exact ⟨j + 2, by omega, hle2, hne2⟩
      · have hfilt : H.filter (fun s : Fin K ↦ s.1 < r + 1) =
            H.filter (fun s : Fin K ↦ s.1 < r) := by
          ext s; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by
            have hne : s.1 ≠ r := fun heq ↦ hrH ((Fin.ext heq : s = rF) ▸ h1); omega⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
        rw [hfilt]
        by_cases hsub : vSet ws (j + 1) ⊆ W (2 * r + 3)
        · have hWeq := forced_W_eq (ncard_vSet hstrict (by omega)) (hW' _).1 (hW' _).2 hsub
          obtain ⟨v_prev, hv_prev⟩ := hv_ne (j - 1) (by omega)
          obtain ⟨v_back, hv_back⟩ := hv_ne j (by omega)
          have hv_prevR := mem_rt_succ hvR (rhGraph_adj_v_v hv_cur hv_prev (Or.inr (by omega)))
            (by rw [hWeq]; intro hmem; have := hv_prev.2; have := hmem.2; omega)
          refine ⟨j, hjge, hjle, v_back, mem_rt_succ hv_prevR
            (rhGraph_adj_v_v hv_prev hv_back (Or.inl (by omega))) ?_, hv_back⟩
          rw [show 2 * (r + 1) + 1 + 1 = 2 * (r + 1) + 2 by omega]
          exact fun h1 ↦ hneK hv_back.1 (hWy_even (r + 1) (by omega) ▸ h1) (by decide)
        · obtain ⟨hle2, hne2⟩ := adv hsub; exact ⟨j + 2, by omega, hle2, hne2⟩
  obtain ⟨j, hjge, hjle, v_end, hv_endR, hv_end⟩ := hV_walk (K - 1) le_rfl
  change 2 + 2 * H'.card ≤ j at hjge
  exact hno_vLast _ v_end ((by omega : j = 2 * rhM ws + 2) ▸ hv_end) hv_endR

/-- Under `IsStrictThreePartitionInstance ws`, the restricted hunting number of the Figure 2
instance equals `β = ws.sum / (ws.length / 3)` if and only if `HasListThreePartition ws`. -/
theorem restrictedHuntingNumber_eq_beta_iff {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) :
    restrictedHuntingNumber (threePartitionToRestrictedHunting ws).1.1.2.toDigraph
        (restrictedStartSet (threePartitionToRestrictedHunting ws).1.1
          (threePartitionToRestrictedHunting ws).1.2) =
      ws.sum / (ws.length / 3) ↔ HasListThreePartition ws := by
  have hle := le_restrictedHuntingNumber_of_strict hstrict
  rw [restrictedHuntingNumber_congr (threePartitionToRestrictedHunting_strict hstrict)] at hle ⊢
  exact ⟨fun heq ↦ rh_backward hstrict heq.le, fun hp ↦ le_antisymm (rh_forward hstrict hp) hle⟩

/-- Exact correctness of the Karp reduction (`mainTCS.tex`, Proposition 4.1 / Figure 2):
`threePartitionToRestrictedHunting ws ∈ restrictedHuntingLanguage ↔
ws ∈ strictThreePartitionLanguage`. -/
theorem threePartitionToRestrictedHunting_mem_iff (ws : StrictThreePartitionInstance) :
    threePartitionToRestrictedHunting ws ∈ restrictedHuntingLanguage ↔
      ws ∈ strictThreePartitionLanguage := by
  rw [mem_strictThreePartitionLanguage_iff, mem_restrictedHuntingLanguage_iff]
  by_cases hstrict : IsStrictThreePartitionInstance ws
  · rw [restrictedHuntingNumber_congr (threePartitionToRestrictedHunting_strict hstrict),
      threePartitionToRestrictedHunting_strict hstrict]
    simp only [hstrict, true_and]; exact ⟨rh_backward hstrict, rh_forward hstrict⟩
  · rw [restrictedHuntingNumber_congr (threePartitionToRestrictedHunting_not_strict hstrict),
      threePartitionToRestrictedHunting_not_strict hstrict]
    simp only [hstrict, false_and, iff_false]
    have hS : restrictedStartSet ⟨2, ⊤⟩ [true, true] = Set.univ := by
      ext u; rw [mem_restrictedStartSet_iff]; fin_cases u <;> decide
    rw [hS, ← huntingNumber_eq_restrictedHuntingNumber, huntingNumber_completeGraph (by decide)]
    decide

/-! ### Section 4: Polynomial-Time Computability and NP-Hardness -/

private abbrev PolyN {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) :=
  ComputableInPolyTime ea unaryUnit f
private abbrev PolyB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) :=
  ComputableInPolyTime ea encodeBool f

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma rhAdjDir_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {m k₁ s₁ k₂ s₂ : α → ℕ}
    (hm : PolyN ea m) (hk₁ : PolyN ea k₁) (hs₁ : PolyN ea s₁)
    (hk₂ : PolyN ea k₂) (hs₂ : PolyN ea s₂) :
    PolyB ea (fun q ↦ rhAdjDir (m q) (k₁ q) (s₁ q) (k₂ q) (s₂ q)) :=
  ((((peq hk₁ (pconst 5)).and (peq hk₂ (pconst 5))) |>.or
    (((peq hk₁ (pconst 0)).and (peq hk₂ (pconst 0))).and (peq (padd hs₁ (pconst 1)) hs₂)) |>.or
    (((peq hk₁ (pconst 0)).and (peq hs₁ (padd (pmul (pconst 2) hm) (pconst 2)))).and
      (peq hk₂ (pconst 5))) |>.or
    (((peq hk₁ (pconst 6)).and (peq hk₂ (pconst 7))).and (peq hs₁ hs₂)) |>.or
    ((peq hk₁ (pconst 7)).and (peq hk₂ (pconst 1))) |>.or
    ((peq hk₁ (pconst 1)).and (peq hk₂ (pconst 5))) |>.or
    ((peq hk₁ (pconst 2)).and (peq hk₂ (pconst 5))) |>.or
    ((peq hk₁ (pconst 4)).and (peq hk₂ (pconst 5))) |>.or
    ((peq hk₁ (pconst 3)).and (peq hk₂ (pconst 4)))).of_eq fun _ ↦
      Bool.eq_iff_iff.mpr (by simp [rhAdjDir]))

/-- `threePartitionToRestrictedHunting` is computable in polynomial time from
`encodeUnaryNatList` to `encodeRestrictedHunting`. -/
theorem computableInPolyTime_threePartitionToRestrictedHunting :
    ComputableInPolyTime encodeUnaryNatList encodeRestrictedHunting
      threePartitionToRestrictedHunting := by
  let enc1 := encodeProdList encodeUnaryNatList unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let hm0 : PolyN encodeUnaryNatList rhM :=
    pdiv computableInPolyTime_length_unaryNatList (pconst 3)
  let hβ0 : PolyN encodeUnaryNatList rhBeta := pdiv computableInPolyTime_sum_unaryNatList hm0
  let hN0 : PolyN encodeUnaryNatList rhNumVerts :=
    padd (pmul (padd (pmul (pconst 4) hm0) (pconst 8)) hβ0) (pconst 2)
  have hpref : PolyN enc1 (fun p ↦ rhPref p.1 p.2) := by
    let hwr : PolyN enc2 (fun q ↦ q.1.1.getD q.2 0) :=
      ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_getD_unaryNatList
    exact ((psnd.build_flatMap_bool
      ((hwr.prodMk (pconst true)).comp computableInPolyTime_list_replicate)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun _ ↦ rfl
  have hxidx : PolyN enc1 (fun p ↦ rhXIdx p.1 p.2) :=
    (pfst.comp computableInPolyTime_length_unaryNatList).count_lt
      (ple (((pfst.comp pfst).prodMk (psnd.comp computableInPolyTime_succ_unary)).comp hpref)
        (pfst.comp psnd))
  let hm1 := (pfst (eb := unaryUnit)).comp hm0
  let hβ1 := (pfst (eb := unaryUnit)).comp hβ0
  let hu1 : PolyN enc1 (fun p ↦ p.2) := psnd (ea := encodeUnaryNatList) (eb := unaryUnit)
  let th (c : ℕ) := pmul (padd (pmul (pconst 2) hm1) (pconst c)) hβ1
  let th8 := padd (th 8) (pconst 2)
  let th38 := padd (pmul (padd (pmul (pconst 3) hm1) (pconst 8)) hβ1) (pconst 2)
  let hkind : PolyN enc1 (fun p ↦ rhKind p.1 p.2) :=
    (ComputableInPolyTime.ite (plt hu1 (th 3)) (pconst 0)
    (ComputableInPolyTime.ite (plt hu1 (th 4)) (pconst 1)
    (ComputableInPolyTime.ite (plt hu1 (th 5)) (pconst 2)
    (ComputableInPolyTime.ite (plt hu1 (th 6)) (pconst 3)
    (ComputableInPolyTime.ite (plt hu1 (th 7)) (pconst 4)
    (ComputableInPolyTime.ite (plt hu1 th8) (pconst 5)
    (ComputableInPolyTime.ite (plt hu1 th38) (pconst 6) (pconst 7)))))))).of_eq fun _ ↦ by
      simp only [rhKind, decide_eq_true_eq, Function.comp_apply]
  let hsub : PolyN enc1 (fun p ↦ rhSub p.1 p.2) :=
    (ComputableInPolyTime.ite (plt hu1 (th 3)) (pdiv hu1 hβ1)
    (ComputableInPolyTime.ite (plt hu1 th8) (pconst 0)
    (ComputableInPolyTime.ite (plt hu1 th38) ((pfst.prodMk (psub hu1 th8)).comp hxidx)
      ((pfst.prodMk (psub hu1 th38)).comp hxidx)))).of_eq fun _ ↦ by
        simp only [rhSub, decide_eq_true_eq, Function.comp_apply]
  let hstart_pred : PolyB enc1 (fun p ↦ rhStartPair (rhKind p.1 p.2) (rhSub p.1 p.2)) :=
    ((((peq hkind (pconst 2)).or (peq hkind (pconst 3))).or (peq hkind (pconst 6))).or
      ((peq hkind (pconst 0)).and (peq hsub (pconst 0)))).of_eq fun _ ↦
        Bool.eq_iff_iff.mpr (by simp [rhStartPair])
  let hstart := hN0.build_bool_list hstart_pred
  let hws2 : ComputableInPolyTime enc2 encodeUnaryNatList (fun q ↦ q.1.1) := pfst.comp pfst
  let hu2 : PolyN enc2 (fun q ↦ q.1.2) := pfst.comp psnd
  let hk1 := (hws2.prodMk hu2).comp hkind; let hs1 := (hws2.prodMk hu2).comp hsub
  let hk2 := (hws2.prodMk psnd).comp hkind; let hs2 := (hws2.prodMk psnd).comp hsub
  let hm2 := hws2.comp hm0
  let hedge := (peq hu2 psnd).not.and
    ((rhAdjDir_poly hm2 hk1 hs1 hk2 hs2).or (rhAdjDir_poly hm2 hk2 hs2 hk1 hs1))
  let hgraphBits := hN0.build_flatMap_bool ((pfst.comp hN0).build_bool_list hedge)
  have hstrictEnc : ComputableInPolyTime encodeUnaryNatList encodeRestrictedHunting
      strictToRestrictedHunting := by
    rcases computableInPolyTime_iff.mp ((hgraphBits.prodMk hstart).prodMk hβ0) with ⟨M⟩
    refine computableInPolyTime_iff.mpr ⟨{
      tm := M.tm, inputAlphabet := M.inputAlphabet,
      outputAlphabet := M.outputAlphabet, time := M.time, outputsFun := fun ws ↦ ?_ }⟩
    have heq : encodeRestrictedHunting (strictToRestrictedHunting ws) =
        encodeProdList (encodeProdList (id : List Bool → List Bool) id) unaryUnit
          (((List.range (rhNumVerts ws)).flatMap fun u ↦
            (List.range (rhNumVerts ws)).map fun v ↦ !(decide (u = v)) &&
              (rhAdjDir (rhM ws) (rhKind ws u) (rhSub ws u) (rhKind ws v) (rhSub ws v) ||
               rhAdjDir (rhM ws) (rhKind ws v) (rhSub ws v) (rhKind ws u) (rhSub ws u)),
           rhStartBits ws), rhBeta ws) := by
      rw [encodeRestrictedHunting_eq, encodeProdList_apply, encodeProdList_apply,
        encodeProdList_apply, encodeProdList_apply]
      congr 4; dsimp only [strictToRestrictedHunting, id_eq]
      rw [SimpleGraph.encodeFinGraph_def, ← finRange_map_val (rhNumVerts ws), List.flatMap_map]
      refine List.flatMap_congr fun u _ ↦ ?_
      rw [List.map_map]
      refine List.map_congr_left fun v _ ↦ ?_
      classical
      apply Bool.eq_iff_iff.mpr
      simp only [rhGraph, rhGraphOf, Bool.or_eq_true, ne_eq,
        Fin.ext_iff, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Function.comp_apply]
    simpa [heq, rhStartBits] using M.outputsFun ws
  exact (ComputableInPolyTime.ite computableInPolyTime_isStrictThreePartitionInstance
    hstrictEnc (pconst ((⟨2, ⊤⟩, [true, true]), 0))).of_eq fun ws ↦ by
      rw [threePartitionToRestrictedHunting]
      by_cases h : IsStrictThreePartitionInstance ws <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Polynomial-time many-one reduction from `strictThreePartitionLanguage` to
`restrictedHuntingLanguage`. -/
theorem polyTimeManyOneReducible_strictThreePartition_restrictedHunting :
    PolyTimeManyOneReducible encodeUnaryNatList encodeRestrictedHunting
      strictThreePartitionLanguage restrictedHuntingLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threePartitionToRestrictedHunting,
    computableInPolyTime_threePartitionToRestrictedHunting,
    fun ws ↦ (threePartitionToRestrictedHunting_mem_iff ws).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`restrictedHuntingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_restrictedHunting :
    PolyTimeManyOneReducible encodeThreeSAT encodeRestrictedHunting
      threeSATLanguage restrictedHuntingLanguage :=
  polyTimeManyOneReducible_threeSAT_strictThreePartition.trans
    polyTimeManyOneReducible_strictThreePartition_restrictedHunting

/-- Proposition 4.1 (`mainTCS.tex`, `P:hard`): `restrictedHuntingLanguage` is unconditionally
$\mathrm{NP}$-hard under `encodeRestrictedHunting`. -/
theorem restrictedHuntingLanguage_isNPHard :
    IsNPHard encodeRestrictedHunting restrictedHuntingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_restrictedHunting

/-! ### Section 5: Erratum Counterexample for `mainTCS.tex:306` -/

private def rhProseAdjDir (m k₁ s₁ k₂ s₂ : ℕ) : Bool :=
  (k₁ == 5 && k₂ == 5) || (k₁ == 0 && k₂ == 0 && s₁ + 1 == s₂) ||
  (k₁ == 0 && s₁ == 2 * m + 2 && k₂ == 5) || (k₁ == 6 && k₂ == 7 && s₁ == s₂) ||
  (k₁ == 7 && k₂ == 5) || (k₁ == 2 && k₂ == 5) || (k₁ == 4 && k₂ == 5) ||
  (k₁ == 3 && k₂ == 4)

private def rhProseGraphInner (ws : StrictThreePartitionInstance) :
    SimpleGraph (Fin (rhNumVerts ws)) := rhGraphOf rhProseAdjDir ws

/-- Literal graph described by the prose at `mainTCS.tex:306`, where each `X'_i` is directly
fully connected to `U` and `Y` has no edges to `X'_i`. -/
def restrictedHardnessProseGraph (ws : StrictThreePartitionInstance) :
    SimpleGraph (Fin ((4 * (ws.length / 3) + 8) * (ws.sum / (ws.length / 3)) + 2)) :=
  rhProseGraphInner ws

/-- Start bitmask `S = Z_1 ∪ Z_2 ∪ V_0 ∪ ⋃ X_i` for the literal prose graph `mainTCS.tex:306`. -/
def restrictedHardnessProseStartBits (ws : StrictThreePartitionInstance) : List Bool :=
  rhStartBits ws

private lemma rhProseGraph_counterexample_aux :
    let ws : StrictThreePartitionInstance := [2, 2, 2]
    6 < restrictedHuntingNumber (rhProseGraphInner ws).toDigraph
      (restrictedStartSet ⟨rhNumVerts ws, rhProseGraphInner ws⟩ (rhStartBits ws)) := by
  let ws : StrictThreePartitionInstance := [2, 2, 2]
  have hstrict : IsStrictThreePartitionInstance ws := isStrictThreePartitionInstance_222
  have hB6 : rhBeta ws = 6 := by decide
  have hM1 : rhM ws = 1 := by decide
  have hlen3 : ws.length = 3 := rfl
  rw [Nat.lt_iff_add_one_le, le_restrictedHuntingNumber_iff]; rintro k hk ⟨W, hW, hwin⟩
  have hW6 : StrategyUses W (rhBeta ws) := hW.mono (by rw [hB6]; omega)
  have hW' := strategyUses_iff.mp hW6
  let G := rhProseGraphInner ws; let S := restrictedStartSet ⟨rhNumVerts ws, G⟩ (rhStartBits ws)
  have hStartEq : S = z1Set ws ∪ z2Set ws ∪ vSet ws 0 ∪ ⋃ i : Fin (3 * rhM ws), xSet ws i.1 :=
    (show S = restrictedStartSet ⟨rhNumVerts ws, rhGraph ws⟩ (rhStartBits ws) by ext; rfl) ▸
      rhStartSet_eq hstrict
  have hU := rhGraphOf_adj_u rhProseAdjDir (fun _ _ _ ↦ by simp [rhProseAdjDir]) ws
  have hadj : ∀ {u v : Fin (rhNumVerts ws)} {k₁ k₂}, rhKind ws u.1 = k₁ → rhKind ws v.1 = k₂ →
      k₁ ≠ k₂ → rhProseAdjDir (rhM ws) k₁ (rhSub ws u.1) k₂ (rhSub ws v.1) = true →
      G.Adj u v := fun hk₁ hk₂ hne hp ↦ rhGraphOf_adj hk₁ hk₂ hne hp
  have hnoU : ∀ a, (∀ u ∈ uSet ws, G.Adj a u) → ∀ t, a ∉ rabbitTerritory G.toDigraph S W t :=
    fun a ha t ↦ no_exit_to_uSet hU hW6 hwin ha t
  obtain ⟨_, hR0_z2, _, hR0_x⟩ := rh_init_step0 hstrict hU
    (fun _ hz _ hu ↦ hadj hz hu (by decide) (by simp [rhProseAdjDir])) hStartEq hW6 hwin
  have hz3_W1 : z3Set ws ⊆ W 1 := fun u hu ↦ by_contra fun huW ↦ by
    obtain ⟨z2, hz2⟩ := Set.nonempty_of_ncard_ne_zero (by rw [ncard_kindSets.2.2.1, hB6]; omega)
    exact hnoU u (fun _ hv ↦ hadj hu hv (by decide) (by simp [rhProseAdjDir])) 1
      (mem_rt_succ (hR0_z2 hz2) (hadj hz2 hu (by decide) (by simp [rhProseAdjDir])) huW)
  have hx'_W1 : ∀ i : Fin ws.length, x'Set ws i.1 ⊆ W 1 := fun i u hu ↦ by_contra fun huW ↦ by
    have hne : (xSet ws i.1).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      rw [ncard_xSet hstrict (by have := i.2; omega)]
      have := (rhStrict_params hstrict).2.2.2.2 i.1 i.2; omega)
    obtain ⟨xi, hxi⟩ := hne
    exact hnoU u (fun _ hv ↦ hadj hu.1 hv (by decide) (by simp [rhProseAdjDir])) 1
      (mem_rt_succ (hR0_x i hxi)
        (hadj hxi.1 hu.1 (by decide) (by simp [rhProseAdjDir, hxi.2, hu.2])) huW)
  let X'all : Set (Fin (rhNumVerts ws)) := ⋃ i : Fin ws.length, x'Set ws i.1
  have h6_X' : 6 ≤ X'all.ncard := by
    have hleSum : (∑ i : Fin ws.length, ws[i]) ≤ X'all.ncard := by
      simpa using sum_x'Set_filter_le hstrict (Set.toFinite X'all) (P := fun _ ↦ True)
        fun i _ ↦ Set.subset_iUnion (fun q : Fin ws.length ↦ x'Set ws q.1) i
    rw [sum_fin_getElem_eq_sum] at hleSum; have hsum6 : ws.sum = 6 := rfl; omega
  have hdisj : Disjoint (z3Set ws) X'all := Set.disjoint_left.mpr fun u hu hx ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; have : rhKind ws u.1 = 4 := hu; have := hi.1; omega
  have hle := (Set.ncard_le_ncard (Set.union_subset hz3_W1 (Set.iUnion_subset hx'_W1))
    (hW' 1).1).trans (hW' 1).2
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_kindSets.2.2.2.1, hB6] at hle; omega

/-- Erratum counterexample (`mainTCS.tex:306`): on the valid positive strict 3-Partition instance
`[2, 2, 2]` (`m = 1`, `β = 6`), the literal prose graph connecting `X'_i` directly to `U` (and
omitting `X'_i`–`Y` edges) requires strictly more than `6` hunters, falsifying `h_S(G) = β`. -/
theorem restrictedHardnessProseGraph_counterexample :
    [2, 2, 2] ∈ strictThreePartitionLanguage ∧
      6 < restrictedHuntingNumber (restrictedHardnessProseGraph [2, 2, 2]).toDigraph
        (restrictedStartSet ⟨_, restrictedHardnessProseGraph [2, 2, 2]⟩
          (restrictedHardnessProseStartBits [2, 2, 2])) := by
  rw [mem_strictThreePartitionLanguage_iff, hasListThreePartition_iff]
  refine ⟨⟨isStrictThreePartitionInstance_222,
    ⟨1, 6, fun _ ↦ 0, by decide, rfl, rfl, fun j ↦ ?_⟩⟩, rhProseGraph_counterexample_aux⟩
  fin_cases j; decide

end Papers.arxiv_2502_15982

