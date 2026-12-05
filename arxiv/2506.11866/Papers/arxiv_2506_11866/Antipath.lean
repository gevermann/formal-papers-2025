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

public import Papers.arxiv_2506_11866.Anticycle
public import Papers.arxiv_2506_11866.PseudoSemidegree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Antipaths, Containment, Longest Antipaths, and Oriented Trees

This module builds the paper-level antipath classification and containment API for
`arXiv:2506.11866` ("Antidirected paths in oriented graphs") under standard Lean axioms,
directly on top of `Digraph.antipath`, `Digraph.antipathDirs`, `Digraph.IsInclusiveOrientedTree`,
and `Digraph.IsInclusiveAntidirectedTree` (`PathTreeConjectures`):

1. **Canonical antipath classification**: reversal `antipath_reverse`, orientation/acyclicity,
   odd-length uniqueness `antipath_true_iso_antipath_false_of_odd`, even-length non-isomorphism
   `not_nonempty_iso_antipath_of_even`, `IsAntipathOfLength`, and full classification
   `exists_iso_antipath_of_isOrientedPath_isAntiDirected`.
2. **Containment predicates and longest antipaths**: `ContainsEachAntipathOfLength`,
   `ContainsSomeAntipathOfLength`, prefix/suffix reduction
   `containsEachAntipathOfLength_of_containsSomeAntipathOfLength_succ`, and
   `HasLongestAntipathOfLength` (existence and uniqueness on nonempty finite digraphs).
3. **Tree bridge lemmas & bipartite witnesses**: vertex/arc counts for
   `Digraph.IsInclusiveOrientedTree`, `IsAntipathOfLength.isInclusiveAntidirectedTree`, and
   the `K_{2,2}` antipath/pseudo-semidegree separation witness.

## Main declarations

- `Papers.arxiv_2506_11866.IsAntipathOfLength`
- `Papers.arxiv_2506_11866.exists_iso_antipath_of_isOrientedPath_isAntiDirected`
- `Papers.arxiv_2506_11866.antipath_true_iso_antipath_false_of_odd`
- `Papers.arxiv_2506_11866.not_nonempty_iso_antipath_of_even`
- `Papers.arxiv_2506_11866.ContainsEachAntipathOfLength`
- `Papers.arxiv_2506_11866.ContainsSomeAntipathOfLength`
- `Papers.arxiv_2506_11866.HasLongestAntipathOfLength`
- `Papers.arxiv_2506_11866.witness_bipartite_minPseudoSemidegree_and_antipath`

## Source correspondence

- `new_main.tex`:
  - Section 1 (lines 63–64): `antipath_true_iso_antipath_false_of_odd`,
    `not_nonempty_iso_antipath_of_even`, `IsAntipathOfLength`.
  - Section 1 (lines 94–99): `card_eq_arcCount_add_one_of_isInclusiveOrientedTree`,
    `isInclusiveAntidirectedTree_antipath`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

/-! ### Section 1: Antipath Symmetry and Classification -/

section Antipaths

/-- Negating the Boolean orientation tuple `antipathDirs b k` yields `antipathDirs (!b) k`. -/
theorem not_antipathDirs (b : Bool) (k : ℕ) :
    (fun i ↦ !antipathDirs b k i) = antipathDirs (!b) k := by
  funext i
  dsimp only [antipathDirs_apply]
  split_ifs <;> simp

/-- Reversing all arcs of `Digraph.antipath b k` yields `Digraph.antipath (!b) k`. -/
theorem antipath_reverse (b : Bool) (k : ℕ) :
    (antipath b k).reverse = antipath (!b) k := by
  rw [antipath_def, antipath_def, Digraph.orientedPath_reverse, not_antipathDirs]

/-- Every `Digraph.antipath b k` is an oriented (asymmetric) digraph. -/
theorem isOriented_antipath (b : Bool) (k : ℕ) : (antipath b k).IsOriented :=
  (isAntiDirected_antipath b k).isOriented

/-- Every `Digraph.antipath b k` is acyclic. -/
theorem isAcyclic_antipath (b : Bool) (k : ℕ) : (antipath b k).IsAcyclic :=
  (isOrientedPath_antipath b k).isAcyclic

/-- For `Odd k`, `antipath true k` and `antipath false k` are isomorphic (via `Fin.rev`). -/
theorem antipath_true_iso_antipath_false_of_odd {k : ℕ} (hk : Odd k) :
    Nonempty ((antipath true k).Iso (antipath false k)) := by
  have hrev_dirs : ∀ i : Fin k, antipathDirs false k i = !antipathDirs true k i.rev := by
    intro i
    simp only [antipathDirs_apply, Fin.val_rev]
    obtain ⟨m, hm⟩ := hk
    have hi : i.val < 2 * m + 1 := by omega
    have hmod : (k - (i.val + 1)) % 2 = i.val % 2 := by omega
    by_cases hpar : i.val % 2 = 0
    · have hpar' : (k - (i.val + 1)) % 2 = 0 := by omega
      simp [hpar, hpar']
    · have hpar' : (k - (i.val + 1)) % 2 ≠ 0 := by omega
      simp [hpar, hpar']
  have hrev_gen : ∀ (b : Bool) (i : Fin k), antipathDirs (!b) k i = !antipathDirs b k i.rev := by
    intro b i
    cases b
    · simp only [Bool.not_false]
      have h := hrev_dirs i.rev
      rw [Fin.rev_rev] at h
      cases h1' : antipathDirs true k i <;> cases h2' : antipathDirs false k i.rev <;> simp_all
    · exact hrev_dirs i
  have hmap : ∀ (b : Bool) (u v : Fin (k + 1)),
      (antipath b k).Adj u v → (antipath (!b) k).Adj u.rev v.rev := by
    intro b u v huv
    rw [antipath_def, Digraph.orientedPath_adj] at huv ⊢
    rcases huv with ⟨hu, h1, hd⟩ | ⟨hv, h1, hd⟩
    · have hvr : v.rev.val < k := by rw [Fin.val_rev]; have := v.isLt; omega
      have hu1 : u.rev.val = v.rev.val + 1 := by
        rw [Fin.val_rev, Fin.val_rev]; have := v.isLt; omega
      refine .inr ⟨hvr, hu1, ?_⟩
      have hidx : (⟨v.rev.val, hvr⟩ : Fin k).rev = ⟨u.val, hu⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hrev_gen b ⟨v.rev.val, hvr⟩, hidx, hd]
      cases b <;> rfl
    · have hur : u.rev.val < k := by rw [Fin.val_rev]; have := u.isLt; omega
      have hv1 : v.rev.val = u.rev.val + 1 := by
        rw [Fin.val_rev, Fin.val_rev]; have := u.isLt; omega
      refine .inl ⟨hur, hv1, ?_⟩
      have hidx : (⟨u.rev.val, hur⟩ : Fin k).rev = ⟨v.val, hv⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hrev_gen b ⟨u.rev.val, hur⟩, hidx, hd]
      cases b <;> rfl
  refine ⟨⟨Fin.revPerm, fun {u v} ↦ ?_⟩⟩
  simp only [Fin.revPerm_apply]
  constructor
  · intro h
    have h' := hmap false u.rev v.rev h
    simpa [Fin.rev_rev] using h'
  · exact fun h ↦ hmap true u v h

/-- In `antipath b k`, when `1 ≤ k`, vertex `0` has total degree `1`. -/
theorem antipath_totalDegree_zero {b : Bool} {k : ℕ} (hk : 1 ≤ k) :
    (antipath b k).totalDegree 0 = 1 := by
  classical
  have hout_set : (antipath b k).outNeighborSet 0 = if b then {⟨1, by omega⟩} else ∅ := by
    ext j
    simp only [Digraph.mem_outNeighborSet_iff, antipath_def, Digraph.orientedPath_adj]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
      rintro (⟨_, _, hd⟩ | ⟨_, h1, _⟩)
      · simp [antipathDirs_apply] at hd
      · simp at h1
    · simp only [↓reduceIte, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
      constructor
      · rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩)
        · exact h1
        · simp at h1
      · intro hj1
        exact .inl ⟨hk, hj1, by simp [antipathDirs_apply]⟩
  have hin_set : (antipath b k).inNeighborSet 0 = if b then ∅ else {⟨1, by omega⟩} := by
    ext j
    simp only [Digraph.mem_inNeighborSet_iff, antipath_def, Digraph.orientedPath_adj]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
      constructor
      · rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩)
        · simp at h1
        · exact h1
      · intro hj1
        exact .inr ⟨hk, hj1, by simp [antipathDirs_apply]⟩
    · simp only [↓reduceIte, Set.mem_empty_iff_false, iff_false]
      rintro (⟨_, h1, _⟩ | ⟨_, _, hd⟩)
      · simp at h1
      · simp [antipathDirs_apply] at hd
  rw [Digraph.totalDegree_def, Digraph.outDegree_def, Digraph.inDegree_def, hout_set, hin_set]
  cases b <;> simp

/-- For `k ≥ 2` and `Even k`, `antipath true k` and `antipath false k` are non-isomorphic
(in `antipath false k` vertex `0` is a sink of in-degree `1`, whereas every sink in
`antipath true k` has odd interior index and thus in-degree at least `2`). -/
theorem not_nonempty_iso_antipath_of_even {k : ℕ} (hk2 : 2 ≤ k) (heven : Even k) :
    ¬ Nonempty ((antipath true k).Iso (antipath false k)) := by
  rintro ⟨φ⟩
  have hout0 : (antipath false k).outDegree 0 = 0 := by
    rw [Digraph.outDegree_eq_zero_iff]
    intro w hw
    rw [antipath_def, Digraph.orientedPath_adj] at hw
    rcases hw with ⟨_, _, hd⟩ | ⟨_, h0, _⟩
    · simp [antipathDirs_apply] at hd
    · simp at h0
  have hin0 : (antipath false k).inDegree 0 = 1 := by
    classical
    have hinset : (antipath false k).inNeighborSet 0 = {⟨1, by omega⟩} := by
      ext w
      simp only [Digraph.mem_inNeighborSet_iff, antipath_def, Digraph.orientedPath_adj,
        Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
      constructor
      · rintro (⟨_, h0, _⟩ | ⟨_, h1, _⟩)
        · omega
        · simp [h1]
      · intro hw
        refine .inr ⟨by omega, by simp [hw], ?_⟩
        simp [antipathDirs_apply]
    rw [Digraph.inDegree_def, hinset, Set.ncard_singleton]
  let u : Fin (k + 1) := φ.symm 0
  have hu_out : (antipath true k).outDegree u = 0 := by
    rw [← Digraph.Iso.outDegree_eq φ.symm 0] at hout0
    exact hout0
  have hu_in : (antipath true k).inDegree u = 1 := by
    rw [← Digraph.Iso.inDegree_eq φ.symm 0] at hin0
    exact hin0
  have hu_ne_zero : u.val ≠ 0 := by
    intro h0
    have hu0 : u = 0 := Fin.ext h0
    have hadj : (antipath true k).Adj u ⟨1, by omega⟩ := by
      rw [hu0, antipath_def, Digraph.orientedPath_adj]
      exact .inl ⟨by omega, rfl, by simp [antipathDirs_apply]⟩
    have hpos : 0 < (antipath true k).outDegree u :=
      Digraph.outDegree_pos_iff.mpr ⟨⟨1, by omega⟩, hadj⟩
    omega
  have hu_lt : u.val < k := by
    by_contra! hge
    have huk : u.val = k := by have := u.isLt; omega
    obtain ⟨m, rfl⟩ := heven
    have hodd : (m + m - 1) % 2 ≠ 0 := by omega
    have hadj : (antipath true (m + m)).Adj u ⟨m + m - 1, by omega⟩ := by
      rw [antipath_def, Digraph.orientedPath_adj]
      refine .inr ⟨?_, ?_, ?_⟩
      · change m + m - 1 < m + m; omega
      · change u.val = (m + m - 1) + 1; omega
      · simp only [antipathDirs_apply]
        simp [hodd]
    have hpos : 0 < (antipath true (m + m)).outDegree u :=
      Digraph.outDegree_pos_iff.mpr ⟨⟨m + m - 1, by omega⟩, hadj⟩
    omega
  by_cases hev : u.val % 2 = 0
  · have hadj : (antipath true k).Adj u ⟨u.val + 1, by omega⟩ := by
      rw [antipath_def, Digraph.orientedPath_adj]
      exact .inl ⟨hu_lt, rfl, by simp [antipathDirs_apply, hev]⟩
    have hpos : 0 < (antipath true k).outDegree u :=
      Digraph.outDegree_pos_iff.mpr ⟨⟨u.val + 1, by omega⟩, hadj⟩
    omega
  · have hpred_val : (u.val - 1) % 2 = 0 := by omega
    have hadj1 : (antipath true k).Adj ⟨u.val - 1, by omega⟩ u := by
      rw [antipath_def, Digraph.orientedPath_adj]
      have hlt_pred : u.val - 1 < k := by omega
      refine .inl ⟨hlt_pred, ?_, ?_⟩
      · change u.val = (u.val - 1) + 1; omega
      · simp only [antipathDirs_apply]
        simp [hpred_val]
    have hadj2 : (antipath true k).Adj ⟨u.val + 1, by omega⟩ u := by
      rw [antipath_def, Digraph.orientedPath_adj]
      exact .inr ⟨hu_lt, rfl, by simp [antipathDirs_apply, hev]⟩
    have hne : (⟨u.val - 1, by omega⟩ : Fin (k + 1)) ≠ ⟨u.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hsub : ({⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} : Set (Fin (k + 1))) ⊆
        (antipath true k).inNeighborSet u := by
      rintro w (rfl | rfl)
      exacts [hadj1, hadj2]
    have h2 : 2 ≤ (antipath true k).inDegree u := by
      rw [Digraph.inDegree_def, ← Set.ncard_pair hne]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- Predicate characterizing an antipath of length `k` on a finite vertex type `U`:
`Fintype.card U = k + 1`, `P.IsOrientedPath`, and `P.IsAntiDirected`. -/
@[expose] def IsAntipathOfLength {U : Type*} [Fintype U] (P : Digraph U) (k : ℕ) : Prop :=
  Fintype.card U = k + 1 ∧ P.IsOrientedPath ∧ P.IsAntiDirected

/-- Definitional unfolding of `IsAntipathOfLength`. -/
lemma isAntipathOfLength_def {U : Type*} [Fintype U] (P : Digraph U) (k : ℕ) :
    IsAntipathOfLength P k = (Fintype.card U = k + 1 ∧ P.IsOrientedPath ∧ P.IsAntiDirected) :=
  rfl

/-- Logical characterization of `IsAntipathOfLength`. -/
@[grind =] theorem isAntipathOfLength_iff {U : Type*} [Fintype U] {P : Digraph U} {k : ℕ} :
    IsAntipathOfLength P k ↔ Fintype.card U = k + 1 ∧ P.IsOrientedPath ∧ P.IsAntiDirected :=
  .rfl

/-- Every `antipath b k` is an antipath of length `k`. -/
theorem isAntipathOfLength_antipath (b : Bool) (k : ℕ) :
    IsAntipathOfLength (antipath b k) k :=
  ⟨Fintype.card_fin (k + 1), isOrientedPath_antipath b k, isAntiDirected_antipath b k⟩

/-- **Classification of antipaths**: a finite digraph `P` on `k + 1` vertices is an anti-directed
oriented path if and only if `P` is isomorphic to `antipath b k` for some `b : Bool`. -/
theorem exists_iso_antipath_of_isOrientedPath_isAntiDirected {U : Type*} [Fintype U]
    {P : Digraph U} {k : ℕ} (hcard : Fintype.card U = k + 1) :
    (P.IsOrientedPath ∧ P.IsAntiDirected) ↔ ∃ b : Bool, Nonempty (P.Iso (antipath b k)) := by
  constructor
  · rintro ⟨hpath, hanti⟩
    obtain ⟨dirs, ⟨φ⟩⟩ := hpath.exists_iso_orientedPath (by omega)
    have hcard_pred : Fintype.card U - 1 = k := by omega
    let φ' : P.Iso (Digraph.orientedPath k (fun i ↦ dirs ⟨i.val, by omega⟩)) :=
      φ.trans ⟨finCongr (by omega), fun {i j} ↦ by
        simp only [finCongr_apply, Digraph.orientedPath_adj]
        constructor
        · rintro (⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩)
          · exact .inl ⟨hcard_pred ▸ hi, h1, hd⟩
          · exact .inr ⟨hcard_pred ▸ hj, h1, hd⟩
        · rintro (⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩)
          · exact .inl ⟨hcard_pred.symm ▸ hi, h1, by simpa using hd⟩
          · exact .inr ⟨hcard_pred.symm ▸ hj, h1, by simpa using hd⟩⟩
    let d : Fin k → Bool := fun i ↦ dirs ⟨i.val, by omega⟩
    have hd_anti : (Digraph.orientedPath k d).IsAntiDirected := by
      intro u v w ⟨huv, hvw⟩
      exact hanti (φ'.symm u) (φ'.symm v) (φ'.symm w)
        ⟨φ'.symm.map_rel_iff.mpr huv, φ'.symm.map_rel_iff.mpr hvw⟩
    have halt : ∀ (i : ℕ) (hi : i + 1 < k),
        d ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ d ⟨i + 1, hi⟩ :=
      Digraph.isAntiDirected_orientedPath_iff.mp hd_anti
    cases k with
    | zero =>
      refine ⟨true, ⟨φ'.trans ⟨Equiv.refl (Fin 1), fun {i j} ↦ ?_⟩⟩⟩
      simp [antipath_def]
    | succ m =>
      let b0 : Bool := d ⟨0, Nat.zero_lt_succ m⟩
      have hd_eq : d = antipathDirs b0 (m + 1) := by
        funext ⟨i, hi⟩
        have hind : ∀ j : ℕ, ∀ hj : j < m + 1,
            d ⟨j, hj⟩ = if j % 2 = 0 then b0 else !b0 := by
          intro j hj
          induction j with
          | zero => simp [b0]
          | succ r ih =>
            have hr : r < m + 1 := Nat.lt_of_succ_lt hj
            have hne := halt r (by omega)
            have hih := ih hr
            by_cases hrev : r % 2 = 0
            · have hrodd : (r + 1) % 2 ≠ 0 := by omega
              simp only [hrev, ↓reduceIte] at hih
              simp only [hrodd, ↓reduceIte]
              cases hb : b0 <;> cases h1 : d ⟨r + 1, hj⟩ <;> simp_all
            · have hrev' : (r + 1) % 2 = 0 := by omega
              simp only [hrev, ↓reduceIte] at hih
              simp only [hrev', ↓reduceIte]
              cases hb : b0 <;> cases h1 : d ⟨r + 1, hj⟩ <;> simp_all
        exact hind i hi
      refine ⟨b0, ⟨?_⟩⟩
      rwa [antipath_def, ← hd_eq]
  · rintro ⟨b, ⟨φ⟩⟩
    refine ⟨φ.isOrientedPath_iff.mpr (isOrientedPath_antipath b k), ?_⟩
    intro u v w ⟨huv, hvw⟩
    exact isAntiDirected_antipath b k (φ u) (φ v) (φ w)
      ⟨φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw⟩

end Antipaths

/-! ### Section 2: Antipath Containment and Longest Antipaths -/

section Containment

/-- `G` **contains each antipath of length `k`** if it contains copies of both `antipath true k`
and `antipath false k`. -/
@[expose] def ContainsEachAntipathOfLength {V : Type*} (G : Digraph V) (k : ℕ) : Prop :=
  ∀ b : Bool, (antipath b k).ContainsCopy G

/-- Definitional unfolding of `ContainsEachAntipathOfLength`. -/
lemma containsEachAntipathOfLength_def {V : Type*} (G : Digraph V) (k : ℕ) :
    ContainsEachAntipathOfLength G k = ∀ b : Bool, (antipath b k).ContainsCopy G := rfl

/-- Logical characterization of `ContainsEachAntipathOfLength`. -/
@[simp, grind =] theorem containsEachAntipathOfLength_iff {V : Type*} {G : Digraph V} {k : ℕ} :
    ContainsEachAntipathOfLength G k ↔ ∀ b : Bool, (antipath b k).ContainsCopy G := .rfl

private lemma iso_isAntipathOfLength_iff {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {P₁ : Digraph U₁} {P₂ : Digraph U₂} (φ : P₁.Iso P₂) {k : ℕ} :
    IsAntipathOfLength P₁ k ↔ IsAntipathOfLength P₂ k := by
  refine ⟨fun ⟨hcard, hpath, hanti⟩ ↦ ⟨?_, φ.isOrientedPath_iff.mp hpath, fun x y z ⟨h1, h2⟩ ↦ ?_⟩,
    fun ⟨hcard, hpath, hanti⟩ ↦ ⟨?_, φ.isOrientedPath_iff.mpr hpath, fun u v w ⟨h1, h2⟩ ↦ ?_⟩⟩
  · exact (Fintype.card_congr φ.toEquiv).symm.trans hcard
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z
    exact hanti u v w ⟨φ.map_rel_iff.mp h1, φ.map_rel_iff.mp h2⟩
  · exact (Fintype.card_congr φ.toEquiv).trans hcard
  · exact hanti (φ u) (φ v) (φ w) ⟨φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2⟩

/-- `ContainsEachAntipathOfLength G k` holds if and only if `G` contains a copy of every
antipath `P` of length `k` on any finite vertex type `U : Type v`. -/
theorem containsEachAntipathOfLength_iff_forall_isAntipathOfLength.{u, v} {V : Type u}
    {G : Digraph V} {k : ℕ} :
    ContainsEachAntipathOfLength G k ↔
      ∀ (U : Type v) [Fintype U] (P : Digraph U), IsAntipathOfLength P k → P.ContainsCopy G := by
  constructor
  · intro h U _ P ⟨hcard, hpath, hanti⟩
    obtain ⟨b, ⟨φ⟩⟩ :=
      (exists_iso_antipath_of_isOrientedPath_isAntiDirected hcard).mp ⟨hpath, hanti⟩
    exact φ.containsCopy_iff_left.mpr (h b)
  · intro h b
    let e : Fin (k + 1) ≃ ULift.{v} (Fin (k + 1)) := Equiv.ulift.symm
    let P' : Digraph (ULift.{v} (Fin (k + 1))) := (antipath b k).mapEquiv e
    let φ : (antipath b k).Iso P' := (antipath b k).isoMapEquiv e
    have hP' : IsAntipathOfLength P' k :=
      (iso_isAntipathOfLength_iff φ).mp (isAntipathOfLength_antipath b k)
    exact φ.containsCopy_iff_left.mpr (h (ULift.{v} (Fin (k + 1))) P' hP')

/-- Arc reversal preserves and reflects `ContainsEachAntipathOfLength`. -/
theorem containsEachAntipathOfLength_reverse_iff {V : Type*} {G : Digraph V} {k : ℕ} :
    ContainsEachAntipathOfLength G.reverse k ↔ ContainsEachAntipathOfLength G k := by
  simp only [containsEachAntipathOfLength_iff]
  constructor
  · intro h b
    rw [← Digraph.containsCopy_reverse_iff, antipath_reverse]
    exact h (!b)
  · intro h b
    rw [← Digraph.containsCopy_reverse_iff, Digraph.reverse_reverse, antipath_reverse]
    exact h (!b)

/-- Spanning subdigraph monotonicity for `ContainsEachAntipathOfLength`. -/
theorem ContainsEachAntipathOfLength.mono {V : Type*} {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂)
    {k : ℕ} (h : ContainsEachAntipathOfLength G₁ k) : ContainsEachAntipathOfLength G₂ k :=
  fun b ↦ (h b).trans (Digraph.ContainsCopy.of_le hle)

/-- Transferring `ContainsEachAntipathOfLength` along a digraph copy `G₁.Copy G₂`. -/
theorem ContainsEachAntipathOfLength.of_copy {U V : Type*} {G₁ : Digraph U} {G₂ : Digraph V}
    (f : G₁.Copy G₂) {k : ℕ} (h : ContainsEachAntipathOfLength G₁ k) :
    ContainsEachAntipathOfLength G₂ k :=
  fun b ↦ (h b).trans ⟨f⟩

/-- For odd `k`, containing `antipath true k` is equivalent to `ContainsEachAntipathOfLength`. -/
theorem containsEachAntipathOfLength_iff_of_odd {V : Type*} {G : Digraph V} {k : ℕ}
    (hk : Odd k) :
    ContainsEachAntipathOfLength G k ↔ (antipath true k).ContainsCopy G := by
  refine ⟨fun h ↦ h true, fun h b ↦ ?_⟩
  cases b
  · obtain ⟨φ⟩ := antipath_true_iso_antipath_false_of_odd hk
    exact φ.containsCopy_iff_left.mp h
  · exact h

/-- `G` **contains some antipath of length `m`** if `G` contains a copy of `antipath b m` for some
`b : Bool`. -/
@[expose] def ContainsSomeAntipathOfLength {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ b : Bool, (antipath b m).ContainsCopy G

/-- Definitional unfolding of `ContainsSomeAntipathOfLength`. -/
lemma containsSomeAntipathOfLength_def {V : Type*} (G : Digraph V) (m : ℕ) :
    ContainsSomeAntipathOfLength G m = ∃ b : Bool, (antipath b m).ContainsCopy G := rfl

/-- Logical characterization of `ContainsSomeAntipathOfLength`. -/
@[simp, grind =] theorem containsSomeAntipathOfLength_iff {V : Type*} {G : Digraph V} {m : ℕ} :
    ContainsSomeAntipathOfLength G m ↔ ∃ b : Bool, (antipath b m).ContainsCopy G := .rfl

/-- Prefix and suffix projections: any antipath of length `k + 1` in `G` contains both
`antipath true k` and `antipath false k`. -/
theorem containsEachAntipathOfLength_of_containsSomeAntipathOfLength_succ {V : Type*}
    {G : Digraph V} {k : ℕ} (h : ContainsSomeAntipathOfLength G (k + 1)) :
    ContainsEachAntipathOfLength G k := by
  obtain ⟨b, ⟨f⟩⟩ := h
  have hprefix : (antipath b k).ContainsCopy (antipath b (k + 1)) := by
    refine ⟨⟨⟨Fin.castSucc, fun {i j} hij ↦ ?_⟩, Fin.castSucc_injective (k + 1)⟩⟩
    rw [antipath_def, Digraph.orientedPath_adj] at hij ⊢
    rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
    · refine .inl ⟨by simp; omega, by simp [h1], ?_⟩
      simpa [antipathDirs_apply] using hd
    · refine .inr ⟨by simp; omega, by simp [h1], ?_⟩
      simpa [antipathDirs_apply] using hd
  have hsuffix : (antipath (!b) k).ContainsCopy (antipath b (k + 1)) := by
    refine ⟨⟨⟨Fin.succ, fun {i j} hij ↦ ?_⟩, Fin.succ_injective (k + 1)⟩⟩
    rw [antipath_def, Digraph.orientedPath_adj] at hij ⊢
    rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
    · refine .inl ⟨by simp; omega, by simp [h1], ?_⟩
      simp only [Fin.val_succ, antipathDirs_apply] at hd ⊢
      by_cases hmod : i.val % 2 = 0
      · have hmod1 : (i.val + 1) % 2 ≠ 0 := by omega
        simpa [hmod, hmod1] using hd
      · have hmod1 : (i.val + 1) % 2 = 0 := by omega
        simpa [hmod, hmod1] using hd
    · refine .inr ⟨by simp; omega, by simp [h1], ?_⟩
      simp only [Fin.val_succ, antipathDirs_apply] at hd ⊢
      by_cases hmod : j.val % 2 = 0
      · have hmod1 : (j.val + 1) % 2 ≠ 0 := by omega
        simpa [hmod, hmod1] using hd
      · have hmod1 : (j.val + 1) % 2 = 0 := by omega
        simpa [hmod, hmod1] using hd
  intro c
  cases cb : c == b
  · have hne : c = !b := by cases c <;> cases b <;> simp_all
    exact hne ▸ hsuffix.trans ⟨f⟩
  · have heq : c = b := by cases c <;> cases b <;> simp_all
    exact heq ▸ hprefix.trans ⟨f⟩

/-- Monotonicity downwards in length for `ContainsSomeAntipathOfLength`. -/
theorem ContainsSomeAntipathOfLength.mono_length {V : Type*} {G : Digraph V} {m₁ m₂ : ℕ}
    (h : ContainsSomeAntipathOfLength G m₂) (hle : m₁ ≤ m₂) :
    ContainsSomeAntipathOfLength G m₁ := by
  induction m₂, hle using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    apply ih
    exact ⟨true, containsEachAntipathOfLength_of_containsSomeAntipathOfLength_succ h true⟩

/-- Arc reversal preserves `ContainsSomeAntipathOfLength`. -/
theorem containsSomeAntipathOfLength_reverse_iff {V : Type*} {G : Digraph V} {m : ℕ} :
    ContainsSomeAntipathOfLength G.reverse m ↔ ContainsSomeAntipathOfLength G m := by
  simp only [containsSomeAntipathOfLength_iff]
  constructor
  · rintro ⟨b, hb⟩
    rw [← Digraph.containsCopy_reverse_iff, antipath_reverse] at hb
    exact ⟨!b, hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨!b, ?_⟩
    rw [← Digraph.containsCopy_reverse_iff, Digraph.reverse_reverse]
    simpa [antipath_reverse] using hb

/-- Every nonempty digraph contains an antipath of length `0`. -/
theorem containsSomeAntipathOfLength_zero {V : Type*} [Nonempty V] (G : Digraph V) :
    ContainsSomeAntipathOfLength G 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨true, ⟨⟨⟨fun _ ↦ v₀, fun {i j} hij ↦ ?_⟩, fun i j _ ↦ ?_⟩⟩⟩
  · rw [antipath_def, Digraph.orientedPath_adj] at hij
    rcases hij with ⟨hi, _⟩ | ⟨hj, _⟩ <;> omega
  · fin_cases i; fin_cases j; rfl

/-- Containing an antipath of length `m` in a finite digraph implies `m + 1 ≤ Fintype.card V`. -/
theorem ContainsSomeAntipathOfLength.succ_le_card {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (h : ContainsSomeAntipathOfLength G m) : m + 1 ≤ Fintype.card V := by
  obtain ⟨b, ⟨f⟩⟩ := h
  simpa using f.card_le

/-- `G` **has a longest antipath of length `m`** if `G` contains an antipath of length `m` and no
antipath of length strictly greater than `m`. -/
@[expose] def HasLongestAntipathOfLength {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  ContainsSomeAntipathOfLength G m ∧ ∀ m' : ℕ, m < m' → ¬ ContainsSomeAntipathOfLength G m'

/-- Definitional unfolding of `HasLongestAntipathOfLength`. -/
lemma hasLongestAntipathOfLength_def {V : Type*} (G : Digraph V) (m : ℕ) :
    HasLongestAntipathOfLength G m =
      (ContainsSomeAntipathOfLength G m ∧
        ∀ m' : ℕ, m < m' → ¬ ContainsSomeAntipathOfLength G m') := rfl

/-- Logical characterization of `HasLongestAntipathOfLength`. -/
@[grind =] theorem hasLongestAntipathOfLength_iff {V : Type*} {G : Digraph V} {m : ℕ} :
    HasLongestAntipathOfLength G m ↔
      ContainsSomeAntipathOfLength G m ∧
        ∀ m' : ℕ, m < m' → ¬ ContainsSomeAntipathOfLength G m' := .rfl

/-- Arc reversal preserves `HasLongestAntipathOfLength`. -/
@[simp] theorem hasLongestAntipathOfLength_reverse_iff {V : Type*} {G : Digraph V} {m : ℕ} :
    HasLongestAntipathOfLength G.reverse m ↔ HasLongestAntipathOfLength G m := by
  constructor <;> intro ⟨h1, h2⟩
  · exact ⟨containsSomeAntipathOfLength_reverse_iff.mp h1,
      fun m' hm' hc ↦ h2 m' hm' (containsSomeAntipathOfLength_reverse_iff.mpr hc)⟩
  · exact ⟨containsSomeAntipathOfLength_reverse_iff.mpr h1,
      fun m' hm' hc ↦ h2 m' hm' (containsSomeAntipathOfLength_reverse_iff.mp hc)⟩

/-- Every nonempty finite digraph has a unique longest antipath length `m < Nat.card V`. -/
theorem exists_hasLongestAntipathOfLength {V : Type*} [Finite V] [Nonempty V] (G : Digraph V) :
    ∃! m : ℕ, HasLongestAntipathOfLength G m := by
  classical
  have := Fintype.ofFinite V
  let S : Set ℕ := {m : ℕ | ContainsSomeAntipathOfLength G m}
  have hne : S.Nonempty := ⟨0, containsSomeAntipathOfLength_zero G⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, fun m hm ↦ le_trans (Nat.le_succ m) hm.succ_le_card⟩
  let m := sSup S
  have hm_mem : ContainsSomeAntipathOfLength G m := Nat.sSup_mem hne hbdd
  have hm_max : ∀ m' : ℕ, m < m' → ¬ ContainsSomeAntipathOfLength G m' := fun m' hlt hm' ↦
    (not_lt_of_ge (le_csSup hbdd hm')) hlt
  refine ⟨m, ⟨hm_mem, hm_max⟩, fun m' ⟨hm', hm'_max⟩ ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · exact absurd hm_mem (hm'_max m hlt)
  · rfl
  · exact absurd hm' (hm_max m' hgt)

end Containment

/-! ### Section 3: Tree Bridge Lemmas and Bipartite Witnesses -/

section TreesAndWitnesses

/-- Every finite inclusive oriented tree `T` has `Fintype.card U = T.arcCount + 1`. -/
theorem card_eq_arcCount_add_one_of_isInclusiveOrientedTree {U : Type*} [Fintype U]
    {T : Digraph U} (hT : IsInclusiveOrientedTree T) : Fintype.card U = T.arcCount + 1 := by
  classical
  have horient : T.IsOrientationOf T.toSimpleGraphInclusive := ⟨hT.1, rfl⟩
  rw [horient.arcCount_eq_card_edgeFinset, hT.2.card_edgeFinset]

/-- Every canonical oriented path `Digraph.orientedPath k dirs` is an inclusive oriented tree. -/
theorem isInclusiveOrientedTree_orientedPath (k : ℕ) (dirs : Fin k → Bool) :
    IsInclusiveOrientedTree (Digraph.orientedPath k dirs) := by
  have hor := Digraph.orientedPath_isOrientationOf_pathGraph k dirs
  refine ⟨hor.isOriented, ?_⟩
  rw [hor.toSimpleGraphInclusive_eq]
  exact SimpleGraph.isTree_pathGraph_add_one k

/-- The arc count of `Digraph.orientedPath k dirs` is `k`. -/
theorem arcCount_orientedPath (k : ℕ) (dirs : Fin k → Bool) :
    (Digraph.orientedPath k dirs).arcCount = k := by
  have h := card_eq_arcCount_add_one_of_isInclusiveOrientedTree
    (isInclusiveOrientedTree_orientedPath k dirs)
  simp only [Fintype.card_fin] at h
  omega

/-- Every canonical antipath `antipath b k` is an inclusive antidirected tree with `k` arcs. -/
theorem isInclusiveAntidirectedTree_antipath (b : Bool) (k : ℕ) :
    IsInclusiveAntidirectedTree (antipath b k) :=
  ⟨isInclusiveOrientedTree_orientedPath k (antipathDirs b k), isAntiDirected_antipath b k⟩

/-- Every antipath of length `k` is an inclusive antidirected tree. -/
theorem IsAntipathOfLength.isInclusiveAntidirectedTree {U : Type*} [Fintype U] {P : Digraph U}
    {k : ℕ} (hP : IsAntipathOfLength P k) : IsInclusiveAntidirectedTree P := by
  obtain ⟨b, ⟨φ⟩⟩ := (exists_iso_antipath_of_isOrientedPath_isAntiDirected hP.1).mp ⟨hP.2.1, hP.2.2⟩
  refine ⟨⟨hP.2.1.isOriented, ?_⟩, hP.2.2⟩
  let φsg : P.toSimpleGraphInclusive ≃g (antipath b k).toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv]
        constructor
        · rintro ⟨hne, h⟩
          refine ⟨fun heq ↦ hne (congrArg φ heq), ?_⟩
          rcases h with huv | hvu
          · exact .inl (φ.map_rel_iff.mp huv)
          · exact .inr (φ.map_rel_iff.mp hvu)
        · rintro ⟨hne, h⟩
          refine ⟨fun heq ↦ hne (φ.injective heq), ?_⟩
          rcases h with huv | hvu
          · exact .inl (φ.map_rel_iff.mpr huv)
          · exact .inr (φ.map_rel_iff.mpr hvu) }
  exact φsg.symm.isTree_iff.mp (isInclusiveOrientedTree_orientedPath k (antipathDirs b k)).2

/-- Complete bipartite orientation `K_{2,2}` (`Bool × Fin 2`) illustrates containment of both
antipaths of length `2`. -/
theorem witness_bipartite_containsEachAntipath :
    let K : Digraph (Bool × Fin 2) := ⟨fun p q ↦ p.1 = false ∧ q.1 = true⟩
    K.IsOriented ∧ ContainsEachAntipathOfLength K 2 := by
  intro K
  have hK : K.IsOriented := by
    rintro p q ⟨hp, hq⟩ ⟨hq', hp'⟩
    simp [hp] at hp'
  have hanti : ContainsEachAntipathOfLength K 2 := by
    intro b
    cases b
    · refine ⟨⟨⟨fun i ↦ match i with | 0 => (true, 0) | 1 => (false, 0) | 2 => (true, 1),
        fun {i j} hij ↦ ?_⟩, fun i j h ↦ ?_⟩⟩
      · fin_cases i <;> fin_cases j <;> simp only [antipath_def, Digraph.orientedPath_adj] at hij
        all_goals
          first
          | exact ⟨rfl, rfl⟩
          | (rcases hij with ⟨_, h1, hd⟩ | ⟨_, h1, hd⟩ <;> simp_all [antipathDirs_apply])
      · fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨⟨⟨fun i ↦ match i with | 0 => (false, 0) | 1 => (true, 0) | 2 => (false, 1),
        fun {i j} hij ↦ ?_⟩, fun i j h ↦ ?_⟩⟩
      · fin_cases i <;> fin_cases j <;> simp only [antipath_def, Digraph.orientedPath_adj] at hij
        all_goals
          first
          | exact ⟨rfl, rfl⟩
          | (rcases hij with ⟨_, h1, hd⟩ | ⟨_, h1, hd⟩ <;> simp_all [antipathDirs_apply])
      · fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨hK, hanti⟩

/-- Separating witness on `K_{2,2}`: `minPseudoSemidegree K = 2`, `K.minSemidegree = 0`, and
`ContainsEachAntipathOfLength K 2`. -/
theorem witness_bipartite_minPseudoSemidegree_and_antipath :
    let K : Digraph (Bool × Fin 2) := ⟨fun p q ↦ p.1 = false ∧ q.1 = true⟩
    K.IsOriented ∧ minPseudoSemidegree K = 2 ∧ K.minSemidegree = 0 ∧
      ContainsEachAntipathOfLength K 2 := by
  intro K
  have hbase := witness_bipartite_containsEachAntipath
  have hout : ∀ p : Bool × Fin 2, K.outDegree p = if p.1 = false then 2 else 0 := by
    intro ⟨b, i⟩
    classical
    rw [Digraph.outDegree_def]
    cases b
    · have hs : K.outNeighborSet (false, i) = {(true, 0), (true, 1)} := by
        ext ⟨c, j⟩
        fin_cases j <;> cases c <;> simp [K, Digraph.mem_outNeighborSet_iff]
      rw [hs, Set.ncard_pair (by decide)]
      rfl
    · have hs : K.outNeighborSet (true, i) = ∅ := by
        ext ⟨c, j⟩
        simp [K, Digraph.mem_outNeighborSet_iff]
      rw [hs, Set.ncard_empty]
      rfl
  have hin : ∀ p : Bool × Fin 2, K.inDegree p = if p.1 = true then 2 else 0 := by
    intro ⟨b, i⟩
    classical
    rw [Digraph.inDegree_def]
    cases b
    · have hs : K.inNeighborSet (false, i) = ∅ := by
        ext ⟨c, j⟩
        simp [K, Digraph.mem_inNeighborSet_iff]
      rw [hs, Set.ncard_empty]
      rfl
    · have hs : K.inNeighborSet (true, i) = {(false, 0), (false, 1)} := by
        ext ⟨c, j⟩
        fin_cases j <;> cases c <;> simp [K, Digraph.mem_inNeighborSet_iff]
      rw [hs, Set.ncard_pair (by decide)]
      rfl
  have hK_ne : K ≠ ⊥ := by
    intro h
    have hadj : K.Adj (false, 0) (true, 0) := ⟨rfl, rfl⟩
    rw [h] at hadj
    exact hadj
  have hpsd : minPseudoSemidegree K = 2 := by
    apply le_antisymm
    · have hpos : 0 < K.outDegree (false, 0) := by rw [hout]; decide
      have hle := minPseudoSemidegree_le_outDegree_of_pos hpos
      rw [hout] at hle
      simpa using hle
    · rw [le_minPseudoSemidegree_iff hK_ne]
      intro ⟨b, i⟩
      cases b <;> simp [hout, hin]
  have hsemi : K.minSemidegree = 0 := by
    have h0 := K.minSemidegree_le_outDegree (true, 0)
    rw [hout] at h0
    simpa using h0
  exact ⟨hbase.1, hpsd, hsemi, hbase.2⟩

end TreesAndWitnesses

end Papers.arxiv_2506_11866
