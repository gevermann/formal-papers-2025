module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.BalancedMatrices
public import Papers.arxiv_2501_17098.CycleTuples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cofinal Amalgamation Characterization for Cycle Subcategories

Formalizes Proposition 5.1 (`\label{prop:cofinalcharacterization}`) of Section 5
(`\label{sec:amalgam-2}`, lines 800–810) of Doucha, Kwietniak, Malicki, and Niemiec
(`arXiv:2501.17098`):

- `castCycleTupleSum`, `replaceCycleTupleEntry`, `replaceCycleTupleEntryHom`
- `hasCofinalAmalgamation_cycleTuple_one_iff`
- `hasCofinalAmalgamation_cyclePartMatrix_iff`: $\mathcal{C}_V$ has cofinal amalgamation iff
  every positive $v \in V$ is a finite sum $v = w_1 + \cdots + w_n$ of positive $w_i \in V$ for
  which $\mathcal{C}_V^{w_i}$ is directed.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology

section Prop51

/-- Re-indexes the total sum of a `CycleTuple` along a propositional equality `w = v` while
preserving `len`, `val`, and `mult` definitionally. -/
def castCycleTupleSum {V : Set ℝ} {w v : ℝ} (h : w = v) (c : CycleTuple V w) :
    CycleTuple V v :=
  { len := c.len, val := c.val, mult := c.mult, val_mem := c.val_mem,
    val_pos := c.val_pos, mult_pos := c.mult_pos, sum_eq := c.sum_eq.trans h }

@[simp]
lemma castCycleTupleSum_len {V : Set ℝ} {w v : ℝ} (h : w = v) (c : CycleTuple V w) :
    (castCycleTupleSum h c).len = c.len := rfl

@[simp]
lemma castCycleTupleSum_val {V : Set ℝ} {w v : ℝ} (h : w = v) (c : CycleTuple V w) :
    (castCycleTupleSum h c).val = c.val := rfl

@[simp]
lemma castCycleTupleSum_mult {V : Set ℝ} {w v : ℝ} (h : w = v) (c : CycleTuple V w) :
    (castCycleTupleSum h c).mult = c.mult := rfl

/-- Replaces the `k₀`-th entry of `c : CycleTuple V v` with `t : CycleTuple V (c.val k₀)` scaled in
multiplicity by `c.mult k₀`. -/
noncomputable def replaceCycleTupleEntry {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) : CycleTuple V v :=
  let rest := c.ofFinset (Finset.univ.erase k₀)
  let repl := t.mulMult (c.mult k₀) (Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀))
  have hsum : ((c.mult k₀ : ℝ) * c.val k₀) +
      (∑ i ∈ Finset.univ.erase k₀, (c.mult i : ℝ) * c.val i) = v := by
    let f : Fin c.len → ℝ := fun i ↦ (c.mult i : ℝ) * c.val i
    exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)).trans c.sum_eq
  castCycleTupleSum hsum (repl.add rest)

/-- Canonical refinement morphism `replaceCycleTupleEntry c k₀ t ⟶ c`. -/
noncomputable def replaceCycleTupleEntryHom {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) : replaceCycleTupleEntry c k₀ t ⟶ c := by
  let E := Finset.univ.erase k₀; let rest := c.ofFinset E
  let repl := t.mulMult (c.mult k₀) (Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀))
  let toF : Fin (repl.len + rest.len) → Fin c.len :=
    Fin.addCases (fun _ ↦ k₀) (fun j ↦ (E.equivFin.symm j).1)
  refine { toFun := toF, surjective := ?_, sum_fiber_eq := ?_, dvd_mult := ?_ }
  · intro i; by_cases hi : i = k₀
    · subst hi
      refine ⟨Fin.castAdd rest.len ⟨0, cycleTuple_len_pos (c.val_pos i) t⟩, ?_⟩
      change Fin.addCases (fun _ ↦ i) (fun j ↦ (E.equivFin.symm j).1)
        (Fin.castAdd E.card ⟨0, cycleTuple_len_pos (c.val_pos i) t⟩) = i
      exact Fin.addCases_left ⟨0, cycleTuple_len_pos (c.val_pos i) t⟩
    · refine ⟨Fin.natAdd repl.len
          (E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩), ?_⟩
      change Fin.addCases (fun _ ↦ k₀) (fun j ↦ (E.equivFin.symm j).1)
        (Fin.natAdd t.len (E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)) = i
      rw [Fin.addCases_right]; simp
  · intro i
    change (∑ k ∈ Finset.univ.filter (fun k : Fin (repl.len + rest.len) ↦ toF k = i),
        ((Fin.append repl.mult rest.mult k : ℕ) : ℝ) * Fin.append repl.val rest.val k) =
      (c.mult i : ℝ) * c.val i
    rw [Finset.sum_filter, Fin.sum_univ_add]
    have hl : ∀ j : Fin repl.len,
        (if toF (Fin.castAdd rest.len j) = i then
          ((Fin.append repl.mult rest.mult (Fin.castAdd rest.len j) : ℕ) : ℝ) *
            Fin.append repl.val rest.val (Fin.castAdd rest.len j) else 0) =
        if k₀ = i then (repl.mult j : ℝ) * repl.val j else 0 := fun j ↦ by
      have hto : toF (Fin.castAdd rest.len j) = k₀ := by
        dsimp only [toF]; exact Fin.addCases_left j
      rw [hto, Fin.append_left, Fin.append_left]
    have hr : ∀ j : Fin rest.len,
        (if toF (Fin.natAdd repl.len j) = i then
          ((Fin.append repl.mult rest.mult (Fin.natAdd repl.len j) : ℕ) : ℝ) *
            Fin.append repl.val rest.val (Fin.natAdd repl.len j) else 0) =
        if (E.equivFin.symm j).1 = i then (rest.mult j : ℝ) * rest.val j else 0 := fun j ↦ by
      have hto : toF (Fin.natAdd repl.len j) = (E.equivFin.symm j).1 := by
        dsimp only [toF]; exact Fin.addCases_right j
      rw [hto, Fin.append_right, Fin.append_right]
    simp_rw [hl, hr]
    by_cases hi : i = k₀
    · subst hi
      have hzero : (∑ j : Fin rest.len,
          if (E.equivFin.symm j).1 = i then (rest.mult j : ℝ) * rest.val j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Finset.ne_of_mem_erase (E.equivFin.symm j).2]
      rw [hzero, add_zero]
      have hpos : (∑ j : Fin repl.len, if i = i then (repl.mult j : ℝ) * repl.val j else 0) =
          ∑ j : Fin repl.len, (repl.mult j : ℝ) * repl.val j :=
        Finset.sum_congr rfl fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hpos]; exact repl.sum_eq
    · have hzero : (∑ j : Fin repl.len,
          if k₀ = i then (repl.mult j : ℝ) * repl.val j else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi]
      rw [hzero, zero_add]
      let j₀ : Fin rest.len := E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      rw [Finset.sum_eq_single j₀]
      · dsimp only [j₀]
        rw [Equiv.symm_apply_apply]
        simp only [↓reduceIte]
        have hm : rest.mult (E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩) =
            c.mult i := by
          change c.mult (E.equivFin.symm
            (E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)).1 = c.mult i
          rw [Equiv.symm_apply_apply]
        have hv : rest.val (E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩) =
            c.val i := by
          change c.val (E.equivFin.symm
            (E.equivFin ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)).1 = c.val i
          rw [Equiv.symm_apply_apply]
        rw [hm, hv]
      · intro j _ hne
        have hne' : (E.equivFin.symm j).1 ≠ i := fun h ↦
          hne (E.equivFin.symm.injective (Subtype.ext (by simpa [j₀] using h)))
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne'
      · intro hmem'; exact absurd (Finset.mem_univ _) hmem'
  · intro k
    change c.mult (toF k) ∣ Fin.append repl.mult rest.mult k
    rcases (Fin.addCases (fun j ↦ Or.inl ⟨j, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) :
        ∀ x : Fin (repl.len + rest.len),
          (∃ j, x = Fin.castAdd rest.len j) ∨ ∃ j, x = Fin.natAdd repl.len j) k with
      ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hto : toF (Fin.castAdd rest.len j) = k₀ := by
        dsimp only [toF]; exact Fin.addCases_left j
      rw [hto, Fin.append_left]
      dsimp only [repl]; rw [CycleTuple.mulMult_mult]; exact dvd_mul_right _ _
    · have hto : toF (Fin.natAdd repl.len j) = (E.equivFin.symm j).1 := by
        dsimp only [toF]; exact Fin.addCases_right j
      rw [hto, Fin.append_right]
      dsimp only [rest]; rw [CycleTuple.ofFinset_mult]

private lemma replaceCycleTupleEntry_len_eq {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) :
    (replaceCycleTupleEntry c k₀ t).len = t.len + (Finset.univ.erase k₀).card :=
  congrArg (· + (Finset.univ.erase k₀).card)
    (CycleTuple.mulMult_len (c.mult k₀) (Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀)) t)

private lemma replaceCycleTupleEntry_val_castAdd {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) (j : Fin t.len) :
    (replaceCycleTupleEntry c k₀ t).val
      (Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm
        (Fin.castAdd (Finset.univ.erase k₀).card j)) = t.val j := by
  let hn := Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀)
  let rest := c.ofFinset (Finset.univ.erase k₀)
  let j' : Fin (t.mulMult (c.mult k₀) hn).len :=
    j.cast (CycleTuple.mulMult_len (c.mult k₀) hn t).symm
  have hcast : Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm
      (Fin.castAdd (Finset.univ.erase k₀).card j) =
      Fin.castAdd rest.len j' := Fin.ext rfl
  change ((t.mulMult (c.mult k₀) hn).add rest).val _ = t.val j
  rw [CycleTuple.add_val, hcast, Fin.append_left, CycleTuple.mulMult_val]; rfl

private lemma replaceCycleTupleEntry_mult_castAdd {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) (j : Fin t.len) :
    (replaceCycleTupleEntry c k₀ t).mult
      (Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm
        (Fin.castAdd (Finset.univ.erase k₀).card j)) = c.mult k₀ * t.mult j := by
  let hn := Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀)
  let rest := c.ofFinset (Finset.univ.erase k₀)
  let j' : Fin (t.mulMult (c.mult k₀) hn).len :=
    j.cast (CycleTuple.mulMult_len (c.mult k₀) hn t).symm
  have hcast : Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm
      (Fin.castAdd (Finset.univ.erase k₀).card j) =
      Fin.castAdd rest.len j' := Fin.ext rfl
  change ((t.mulMult (c.mult k₀) hn).add rest).mult _ = c.mult k₀ * t.mult j
  rw [CycleTuple.add_mult, hcast, Fin.append_left]
  exact congrFun (CycleTuple.mulMult_mult _ _ _) _

private lemma replaceCycleTupleEntryHom_toFun_castAdd {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) (j : Fin t.len) :
    (replaceCycleTupleEntryHom c k₀ t).toFun
      (Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm
        (Fin.castAdd (Finset.univ.erase k₀).card j)) = k₀ := by
  let hn := Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀)
  let j' : Fin (t.mulMult (c.mult k₀) hn).len :=
    j.cast (CycleTuple.mulMult_len (c.mult k₀) hn t).symm
  have hcast : Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm
      (Fin.castAdd (Finset.univ.erase k₀).card j) =
      Fin.castAdd (Finset.univ.erase k₀).card j' := Fin.ext rfl
  dsimp only [replaceCycleTupleEntryHom]; rw [hcast]; exact Fin.addCases_left _

private lemma replaceCycleTupleEntryHom_toFun_natAdd {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (k₀ : Fin c.len) (t : CycleTuple V (c.val k₀)) (j : Fin (Finset.univ.erase k₀).card) :
    (replaceCycleTupleEntryHom c k₀ t).toFun
      (Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm (Fin.natAdd t.len j)) =
      ((Finset.univ.erase k₀).equivFin.symm j).1 := by
  let hn := Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos k₀)
  have hcast : Fin.cast (replaceCycleTupleEntry_len_eq c k₀ t).symm (Fin.natAdd t.len j) =
      Fin.natAdd (t.mulMult (c.mult k₀) hn).len j :=
    Fin.ext (by simp [CycleTuple.mulMult_len])
  dsimp only [replaceCycleTupleEntryHom]; rw [hcast]; exact Fin.addCases_right j

/-- **Proposition 5.1 (`\label{prop:cofinalcharacterization}`) — Tuple form**:
For a group-like set `V`, `CycleTuple V 1` has cofinal amalgamation if and only if every positive
`v ∈ V` can be written as a finite sum `v = w_1 + ⋯ + w_n` with `w_i ∈ V`, `0 < w_i`, and
`CycleTuple V (w_i)` directed. -/
theorem hasCofinalAmalgamation_cycleTuple_one_iff {V : Set ℝ} (hV : IsGroupLike V) :
    HasCofinalAmalgamation (CycleTuple V 1) ↔
      ∀ v ∈ V, 0 < v →
        ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ),
          (∀ i : Fin n, w i ∈ V ∧ 0 < w i ∧ IsDirectedCat (CycleTuple V (w i))) ∧
          (∑ i : Fin n, w i) = v := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hcof, hamalg⟩ v hvV hv_pos
    have hdir_entry : ∀ (cw : CycleTuple V 1), cw ∈ S → ∀ k₀ : Fin cw.len,
        IsDirectedCat (CycleTuple V (cw.val k₀)) := by
      intro cw hcwS k₀ t u
      let n₀ := cw.mult k₀
      have hn₀ : 0 < n₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (cw.mult_pos k₀)
      obtain ⟨ct', hct'S, ⟨qt⟩⟩ := hcof (replaceCycleTupleEntry cw k₀ t)
      obtain ⟨cu', hcu'S, ⟨qu⟩⟩ := hcof (replaceCycleTupleEntry cw k₀ u)
      obtain ⟨z, _, rt, ru, hcomm⟩ := hamalg hcwS hct'S hcu'S
        (qt ≫ replaceCycleTupleEntryHom cw k₀ t) (qu ≫ replaceCycleTupleEntryHom cw k₀ u)
      let β := (rt ≫ qt) ≫ replaceCycleTupleEntryHom cw k₀ t
      let F := Finset.univ.filter (fun l : Fin z.len ↦ β.toFun l = k₀)
      have hn₀_dvd : ∀ l ∈ F, n₀ ∣ z.mult l := fun l hl ↦ by
        dsimp only [n₀]; rw [← (Finset.mem_filter.mp hl).2]; exact β.dvd_mult l
      have hs_eq : (∑ l ∈ F, (z.mult l : ℝ) * z.val l) / (n₀ : ℝ) = cw.val k₀ := by
        rw [β.sum_fiber_eq k₀, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn₀.ne')]
      let s₀ : CycleTuple V (cw.val k₀) := castCycleTupleSum hs_eq
        ((z.ofFinset F).divMult n₀ hn₀ (fun idx ↦ hn₀_dvd _ (F.equivFin.symm idx).2))
      have hmap_dir : ∀ (r : CycleTuple V (cw.val k₀)) (α : z ⟶ replaceCycleTupleEntry cw k₀ r),
          α ≫ replaceCycleTupleEntryHom cw k₀ r = β → Nonempty (s₀ ⟶ r) := by
        intro r α hα_eq
        have hα_toFun : ∀ l : Fin z.len,
            (replaceCycleTupleEntryHom cw k₀ r).toFun (α.toFun l) = β.toFun l :=
          fun l ↦ congrArg (fun f : z ⟶ cw ↦ f.toFun l) hα_eq
        let E := Finset.univ.erase k₀
        let castIdx : Fin (r.len + E.card) ≃ Fin (replaceCycleTupleEntry cw k₀ r).len :=
          finCongr (replaceCycleTupleEntry_len_eq cw k₀ r).symm
        have hidx_left : ∀ l ∈ F, ∃ j : Fin r.len,
            α.toFun l = castIdx (Fin.castAdd E.card j) := by
          intro l hl; have hβl := (hα_toFun l).trans (Finset.mem_filter.mp hl).2
          rcases (Fin.addCases (fun j ↦ Or.inl ⟨j, rfl⟩) (fun j' ↦ Or.inr ⟨j', rfl⟩) :
              ∀ k : Fin (r.len + E.card), (∃ j, k = Fin.castAdd _ j) ∨ ∃ j', k = Fin.natAdd _ j')
              (castIdx.symm (α.toFun l)) with ⟨j, hj⟩ | ⟨j', hj'⟩
          · exact ⟨j, (castIdx.symm_apply_apply _).symm.trans (congrArg castIdx hj)⟩
          · have hαl : α.toFun l = castIdx (Fin.natAdd r.len j') :=
              (castIdx.symm_apply_apply _).symm.trans (congrArg castIdx hj')
            rw [hαl] at hβl
            change (replaceCycleTupleEntryHom cw k₀ r).toFun
              (Fin.cast (replaceCycleTupleEntry_len_eq cw k₀ r).symm
                (Fin.natAdd r.len j')) = k₀ at hβl
            rw [replaceCycleTupleEntryHom_toFun_natAdd] at hβl
            exact absurd hβl (Finset.ne_of_mem_erase (E.equivFin.symm j').2)
        let g : Fin F.card → Fin r.len := fun idx ↦ (hidx_left _ (F.equivFin.symm idx).2).choose
        have hg_spec : ∀ idx : Fin F.card,
            α.toFun (F.equivFin.symm idx).1 = castIdx (Fin.castAdd E.card (g idx)) :=
          fun idx ↦ (hidx_left _ (F.equivFin.symm idx).2).choose_spec
        have hlF_of_cast : ∀ {l : Fin z.len} {j : Fin r.len},
            α.toFun l = castIdx (Fin.castAdd E.card j) → l ∈ F := fun {l j} hl ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := hα_toFun l
            rw [hl] at h1
            change (replaceCycleTupleEntryHom cw k₀ r).toFun
              (Fin.cast (replaceCycleTupleEntry_len_eq cw k₀ r).symm
                (Fin.castAdd E.card j)) = β.toFun l at h1
            rw [replaceCycleTupleEntryHom_toFun_castAdd] at h1
            exact h1.symm⟩
        refine ⟨{ toFun := g
                  surjective j := by
                    obtain ⟨l, hl⟩ := α.surjective (castIdx (Fin.castAdd E.card j))
                    refine ⟨F.equivFin ⟨l, hlF_of_cast hl⟩,
                      @Fin.castAdd_injective r.len E.card _ _ ?_⟩
                    exact castIdx.injective ((hg_spec (F.equivFin ⟨l, hlF_of_cast hl⟩)).symm.trans
                      (by rw [Equiv.symm_apply_apply]; exact hl))
                  sum_fiber_eq j := by
                    have hn₀_ne : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
                    change (∑ idx ∈ Finset.univ.filter (fun idx : Fin F.card ↦ g idx = j),
                        ((z.mult (F.equivFin.symm idx).1 / n₀ : ℕ) : ℝ) *
                          z.val (F.equivFin.symm idx).1) = (r.mult j : ℝ) * r.val j
                    rw [Finset.sum_congr rfl (fun idx _ ↦ by
                      rw [Nat.cast_div (hn₀_dvd _ (F.equivFin.symm idx).2) hn₀_ne,
                        div_mul_eq_mul_div]), ← Finset.sum_div]
                    let targetFin : Fin (replaceCycleTupleEntry cw k₀ r).len :=
                      castIdx (Fin.castAdd E.card j)
                    have hbij : (∑ idx ∈ Finset.univ.filter (fun idx : Fin F.card ↦ g idx = j),
                        (z.mult (F.equivFin.symm idx).1 : ℝ) * z.val (F.equivFin.symm idx).1) =
                        ∑ l ∈ Finset.univ.filter (fun l : Fin z.len ↦
                          α.toFun l = targetFin), (z.mult l : ℝ) * z.val l :=
                      Finset.sum_bij (fun idx _ ↦ (F.equivFin.symm idx).1)
                        (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                          (hg_spec idx).trans
                            (congrArg (fun x ↦ castIdx (Fin.castAdd E.card x))
                              (Finset.mem_filter.mp hidx).2)⟩)
                        (fun _ _ _ _ h ↦ F.equivFin.symm.injective (Subtype.ext h))
                        (fun l hl ↦ ⟨F.equivFin ⟨l, hlF_of_cast (Finset.mem_filter.mp hl).2⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                            @Fin.castAdd_injective r.len E.card _ _
                              (castIdx.injective ((hg_spec _).symm.trans
                                (by
                                  rw [Equiv.symm_apply_apply]
                                  exact (Finset.mem_filter.mp hl).2)))⟩,
                          by simp⟩)
                        (fun _ _ ↦ rfl)
                    rw [hbij, α.sum_fiber_eq targetFin]
                    change ((replaceCycleTupleEntry cw k₀ r).mult
                        (Fin.cast (replaceCycleTupleEntry_len_eq cw k₀ r).symm
                          (Fin.castAdd E.card j)) : ℝ) *
                      (replaceCycleTupleEntry cw k₀ r).val
                        (Fin.cast (replaceCycleTupleEntry_len_eq cw k₀ r).symm
                          (Fin.castAdd E.card j)) / (n₀ : ℝ) = (r.mult j : ℝ) * r.val j
                    rw [replaceCycleTupleEntry_mult_castAdd, replaceCycleTupleEntry_val_castAdd]
                    push_cast; rw [mul_assoc, mul_div_cancel_left₀ _ hn₀_ne]
                  dvd_mult idx := by
                    let idxF : Fin F.card := idx
                    change r.mult (g idxF) ∣ z.mult (F.equivFin.symm idxF).1 / n₀
                    apply Nat.dvd_div_of_mul_dvd
                    have hdv : (replaceCycleTupleEntry cw k₀ r).mult
                        (Fin.cast (replaceCycleTupleEntry_len_eq cw k₀ r).symm
                          (Fin.castAdd E.card (g idxF))) ∣ z.mult (F.equivFin.symm idxF).1 := by
                      have hdv0 := α.dvd_mult (F.equivFin.symm idxF).1
                      rw [show α.toFun (F.equivFin.symm idxF).1 =
                        Fin.cast (replaceCycleTupleEntry_len_eq cw k₀ r).symm
                          (Fin.castAdd E.card (g idxF)) from hg_spec idxF] at hdv0
                      exact hdv0
                    rwa [replaceCycleTupleEntry_mult_castAdd] at hdv }⟩
      obtain ⟨φt⟩ := hmap_dir t (rt ≫ qt) rfl
      obtain ⟨φu⟩ := hmap_dir u (ru ≫ qu) (by simpa [β, Category.assoc] using hcomm.symm)
      exact ⟨s₀, ⟨φt⟩, ⟨φu⟩⟩
    have hfrom_pair : ∀ (c₀ : CycleTuple V 1) (j₀ : Fin c₀.len),
        c₀.val j₀ = v → c₀.mult j₀ = 1 →
        ∃ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
          (∀ i : Fin n, w i ∈ V ∧ 0 < w i ∧ IsDirectedCat (CycleTuple V (w i))) ∧
          (∑ i : Fin n, w i) = v := by
      intro c₀ j₀ hj_val hj_mult; obtain ⟨cw, hcwS, ⟨π⟩⟩ := hcof c₀
      let F := Finset.univ.filter (fun k : Fin cw.len ↦ π.toFun k = j₀)
      have hF_sum : (∑ k ∈ F, (cw.mult k : ℝ) * cw.val k) = v := by
        have h1 := π.sum_fiber_eq j₀; rw [hj_mult, hj_val, Nat.cast_one, one_mul] at h1; exact h1
      let Idx := Σ k : F, Fin (cw.mult k.1)
      have hF_ne : F.Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
        rw [hemp, Finset.sum_empty] at hF_sum; linarith
      obtain ⟨k₀, hk₀⟩ := hF_ne; let eIdx := (Fintype.equivFin Idx).symm
      refine ⟨Fintype.card Idx, Fintype.card_pos_iff.mpr ⟨⟨⟨k₀, hk₀⟩,
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cw.mult_pos k₀)⟩⟩⟩,
        fun r ↦ cw.val (eIdx r).1.1,
        fun r ↦ ⟨cw.val_mem _, cw.val_pos _, hdir_entry cw hcwS (eIdx r).1.1⟩, ?_⟩
      rw [eIdx.sum_comp (fun p : Idx ↦ cw.val p.1.1), Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_coe_sort F (fun k ↦ (cw.mult k : ℝ) * cw.val k), hF_sum]
    rcases eq_or_lt_of_le (hV.le_one hvV) with rfl | hv_lt1
    · exact hfrom_pair (CycleTuple.singleOne hvV hv_pos) ⟨0, Nat.zero_lt_one⟩ rfl rfl
    · exact hfrom_pair (castCycleTupleSum (add_sub_cancel v 1)
        (CycleTuple.two hvV hv_pos (hV.one_sub_mem hvV) (sub_pos.mpr hv_lt1)))
        ⟨0, Nat.zero_lt_two⟩ rfl rfl
  · intro hdecomp
    let S : Set (CycleTuple V 1) := { c | ∀ i : Fin c.len, IsDirectedCat (CycleTuple V (c.val i)) }
    have hcofS : IsCofinalSubcat S := by
      intro c
      choose m hm w hw hsum using fun i : Fin c.len ↦ hdecomp (c.val i) (c.val_mem i) (c.val_pos i)
      let Idx := Σ i : Fin c.len, Fin (m i); have hlen_pos := cycleTuple_len_pos zero_lt_one c
      let eIdx := (Fintype.equivFin Idx).symm; let u : CycleTuple V 1 :=
        { len := Fintype.card Idx, val r := w (eIdx r).1 (eIdx r).2, mult r := c.mult (eIdx r).1
          val_mem r := (hw (eIdx r).1 (eIdx r).2).1, val_pos r := (hw (eIdx r).1 (eIdx r).2).2.1
          mult_pos r := c.mult_pos _
          sum_eq := by
            rw [eIdx.sum_comp (fun p : Idx ↦ (c.mult p.1 : ℝ) * w p.1 p.2), Fintype.sum_sigma]
            simp_rw [← Finset.mul_sum, hsum]; exact c.sum_eq }
      refine ⟨u, fun r ↦ (hw (eIdx r).1 (eIdx r).2).2.2, ⟨{
        toFun r := (eIdx r).1
        dvd_mult _ := dvd_rfl
        surjective i := ⟨eIdx.symm ⟨i, ⟨0, hm i⟩⟩,
          congrArg Sigma.fst (eIdx.apply_symm_apply ⟨i, ⟨0, hm i⟩⟩)⟩
        sum_fiber_eq i := (Finset.sum_bij (fun j _ ↦ eIdx.symm ⟨i, j⟩)
          (fun j _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, congrArg Sigma.fst (eIdx.apply_symm_apply ⟨i, j⟩)⟩)
          (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eIdx.symm.injective h)).2)
          (fun r hr ↦ by
            have hi : (eIdx r).1 = i := (Finset.mem_filter.mp hr).2
            refine ⟨⟨(eIdx r).2.1, hi ▸ (eIdx r).2.2⟩, Finset.mem_univ _, eIdx.injective ?_⟩
            rw [eIdx.apply_symm_apply]
            exact Sigma.ext hi.symm ((Fin.heq_ext_iff (congrArg m hi.symm)).mpr rfl))
          (fun j _ ↦ by dsimp only [u])).symm.trans
            (by
              have h1 : (∑ j : Fin (m i),
                  ((c.mult (eIdx (eIdx.symm ⟨i, j⟩)).1 : ℕ) : ℝ) *
                    w (eIdx (eIdx.symm ⟨i, j⟩)).1 (eIdx (eIdx.symm ⟨i, j⟩)).2) =
                  ∑ j : Fin (m i), (c.mult i : ℝ) * w i j :=
                Finset.sum_congr rfl fun j _ ↦ by rw [eIdx.apply_symm_apply]
              rw [h1, ← Finset.mul_sum, hsum i]) }⟩⟩
    refine ⟨S, hcofS, ?_⟩; intro A B₀ B₁ hAS _ _ r₀ r₁
    have hstep : ∀ j : Fin A.len, ∃ (uj : CycleTuple V ((A.mult j : ℝ) * A.val j))
        (g₀ : Fin uj.len → Fin B₀.len) (g₁ : Fin uj.len → Fin B₁.len),
        (∀ l, r₀.toFun (g₀ l) = j ∧ B₀.mult (g₀ l) ∣ uj.mult l) ∧
        (∀ l, r₁.toFun (g₁ l) = j ∧ B₁.mult (g₁ l) ∣ uj.mult l) ∧
        (∀ i ∈ Finset.univ.filter (fun i : Fin B₀.len ↦ r₀.toFun i = j),
          (∑ l ∈ Finset.univ.filter (fun l : Fin uj.len ↦ g₀ l = i), (uj.mult l : ℝ) * uj.val l) =
            (B₀.mult i : ℝ) * B₀.val i) ∧
        (∀ i ∈ Finset.univ.filter (fun i : Fin B₁.len ↦ r₁.toFun i = j),
          (∑ l ∈ Finset.univ.filter (fun l : Fin uj.len ↦ g₁ l = i), (uj.mult l : ℝ) * uj.val l) =
            (B₁.mult i : ℝ) * B₁.val i) := by
      intro j; let nj := A.mult j
      have hnj : 0 < nj := Nat.lt_of_lt_of_le Nat.zero_lt_one (A.mult_pos j)
      have hnj_ne : (nj : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnj.ne'
      let Fb {B : CycleTuple V 1} (r : B ⟶ A) :=
        Finset.univ.filter (fun i : Fin B.len ↦ r.toFun i = j)
      have htb : ∀ {B : CycleTuple V 1} (r : B ⟶ A),
          (∑ i ∈ Fb r, (B.mult i : ℝ) * B.val i) / (nj : ℝ) = A.val j := fun r ↦ by
        rw [r.sum_fiber_eq j, mul_div_cancel_left₀ _ hnj_ne]
      have hdvdb : ∀ {B : CycleTuple V 1} (r : B ⟶ A) (idx : Fin (Fb r).card),
          nj ∣ (B.ofFinset (Fb r)).mult idx := fun r idx ↦ by
        have h := r.dvd_mult ((Fb r).equivFin.symm idx).1
        rwa [(Finset.mem_filter.mp ((Fb r).equivFin.symm idx).2).2] at h
      let sb {B : CycleTuple V 1} (r : B ⟶ A) : CycleTuple V (A.val j) :=
        castCycleTupleSum (htb r) ((B.ofFinset (Fb r)).divMult nj hnj (hdvdb r))
      obtain ⟨sj, ⟨φ₀⟩, ⟨φ₁⟩⟩ := hAS j (sb r₀) (sb r₁); let uj := sj.mulMult nj hnj
      have hlift : ∀ {B : CycleTuple V 1} (r : B ⟶ A) (φ : sj ⟶ sb r),
          ∃ g : Fin uj.len → Fin B.len,
            (∀ l, r.toFun (g l) = j ∧ B.mult (g l) ∣ uj.mult l) ∧
            (∀ i ∈ Fb r, (∑ l ∈ Finset.univ.filter (fun l : Fin uj.len ↦ g l = i),
              (uj.mult l : ℝ) * uj.val l) = (B.mult i : ℝ) * B.val i) := by
        intro B r φ; let F := Fb r
        let castL : Fin uj.len ≃ Fin sj.len := finCongr (CycleTuple.mulMult_len nj hnj sj)
        let gFn : Fin uj.len → Fin B.len := fun l ↦ (F.equivFin.symm (φ.toFun (castL l))).1
        refine ⟨gFn, fun l ↦ ?_, fun i hi ↦ ?_⟩
        · refine ⟨(Finset.mem_filter.mp (F.equivFin.symm (φ.toFun (castL l))).2).2, ?_⟩
          obtain ⟨q, hq⟩ := φ.dvd_mult (castL l); refine ⟨q, ?_⟩
          have hq' : sj.mult (castL l) = ((B.ofFinset F).mult (φ.toFun (castL l)) / nj) * q := hq
          dsimp only [uj]; rw [CycleTuple.mulMult_mult]
          change nj * sj.mult (castL l) = B.mult (gFn l) * q
          rw [hq', ← mul_assoc, Nat.mul_div_cancel' (hdvdb r (φ.toFun (castL l)))]
          rfl
        · let idx₀ : Fin (sb r).len := F.equivFin ⟨i, hi⟩
          have hfilt : Finset.univ.filter (fun l : Fin uj.len ↦ gFn l = i) =
              (Finset.univ.filter (fun l : Fin sj.len ↦ φ.toFun l = idx₀)).map
                castL.symm.toEmbedding := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.coe_toEmbedding, gFn]
            refine ⟨fun h ↦ ⟨castL l, ?_, castL.symm_apply_apply l⟩, ?_⟩
            · exact (F.equivFin.apply_symm_apply (φ.toFun (castL l))).symm.trans
                (congrArg F.equivFin (Subtype.ext h))
            · rintro ⟨l', hl', rfl⟩
              rw [castL.apply_symm_apply, hl']
              exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨i, hi⟩)
          rw [hfilt, Finset.sum_map]
          simp only [Equiv.coe_toEmbedding]
          have hsum_term : ∀ l : Fin sj.len,
              ((uj.mult (castL.symm l) : ℕ) : ℝ) * uj.val (castL.symm l) =
                (nj : ℝ) * ((sj.mult l : ℝ) * sj.val l) := fun l ↦ by
            have hcc : castL (castL.symm l) = l := castL.apply_symm_apply l
            dsimp only [uj]; rw [CycleTuple.mulMult_mult, CycleTuple.mulMult_val]
            change ((nj * sj.mult (castL (castL.symm l)) : ℕ) : ℝ) *
              sj.val (castL (castL.symm l)) = (nj : ℝ) * ((sj.mult l : ℝ) * sj.val l)
            rw [hcc]; push_cast; ring
          simp_rw [hsum_term]
          rw [← Finset.mul_sum, φ.sum_fiber_eq idx₀]
          have hsb_eq : ((sb r).mult idx₀ : ℝ) * (sb r).val idx₀ =
              ((B.ofFinset F).mult idx₀ / nj : ℕ) * (B.ofFinset F).val idx₀ := rfl
          have hm0 : (B.ofFinset F).mult idx₀ = B.mult i := by
            change B.mult (F.equivFin.symm (F.equivFin ⟨i, hi⟩)).1 = B.mult i
            rw [Equiv.symm_apply_apply]
          have hv0 : (B.ofFinset F).val idx₀ = B.val i := by
            change B.val (F.equivFin.symm (F.equivFin ⟨i, hi⟩)).1 = B.val i
            rw [Equiv.symm_apply_apply]
          rw [hsb_eq, Nat.cast_div (hdvdb r idx₀) hnj_ne, hm0, hv0]
          field_simp [hnj_ne]
      obtain ⟨g₀, hg₀_p, hg₀_s⟩ := hlift r₀ φ₀; obtain ⟨g₁, hg₁_p, hg₁_s⟩ := hlift r₁ φ₁
      exact ⟨uj, g₀, g₁, hg₀_p, hg₁_p, hg₀_s, hg₁_s⟩
    choose uj g₀ g₁ hg₀_p hg₁_p hg₀_s hg₁_s using hstep
    let Idx := Σ j : Fin A.len, Fin (uj j).len; let eIdx := (Fintype.equivFin Idx).symm
    let D₀ : CycleTuple V 1 :=
      { len := Fintype.card Idx, val k := (uj (eIdx k).1).val (eIdx k).2
        mult k := (uj (eIdx k).1).mult (eIdx k).2
        val_mem k := (uj (eIdx k).1).val_mem _, val_pos k := (uj (eIdx k).1).val_pos _
        mult_pos k := (uj (eIdx k).1).mult_pos _
        sum_eq := by
          rw [eIdx.sum_comp (fun p : Idx ↦ ((uj p.1).mult p.2 : ℝ) * (uj p.1).val p.2),
            Fintype.sum_sigma]; simp_rw [(uj _).sum_eq]; exact A.sum_eq }
    let mkBranch {B : CycleTuple V 1} (r : B ⟶ A) (g : ∀ j : Fin A.len, Fin (uj j).len → Fin B.len)
        (hgp : ∀ j l, r.toFun (g j l) = j ∧ B.mult (g j l) ∣ (uj j).mult l)
        (hgs : ∀ j, ∀ i ∈ Finset.univ.filter (fun i : Fin B.len ↦ r.toFun i = j),
          (∑ l ∈ Finset.univ.filter (fun l : Fin (uj j).len ↦ g j l = i),
            ((uj j).mult l : ℝ) * (uj j).val l) = (B.mult i : ℝ) * B.val i) : D₀ ⟶ B :=
      { toFun k := g (eIdx k).1 (eIdx k).2
        dvd_mult k := (hgp (eIdx k).1 (eIdx k).2).2
        surjective i := by
          let j := r.toFun i
          have hi : i ∈ Finset.univ.filter (fun i' ↦ r.toFun i' = j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          let F_i := Finset.univ.filter (fun l : Fin (uj j).len ↦ g j l = i)
          have hpos : 0 < ∑ l ∈ F_i, ((uj j).mult l : ℝ) * (uj j).val l := by
            rw [hgs j i hi]; exact mul_pos (Nat.cast_pos.mpr (B.mult_pos i)) (B.val_pos i)
          have hne : F_i.Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
            have h0 : (∑ l ∈ F_i, ((uj j).mult l : ℝ) * (uj j).val l) = 0 := by
              rw [hemp, Finset.sum_empty]
            linarith
          obtain ⟨l, hl⟩ := hne
          refine ⟨eIdx.symm ⟨j, l⟩, ?_⟩
          change g (eIdx (eIdx.symm ⟨j, l⟩)).1 (eIdx (eIdx.symm ⟨j, l⟩)).2 = i
          rw [eIdx.apply_symm_apply]; exact (Finset.mem_filter.mp hl).2
        sum_fiber_eq i := by
          let j := r.toFun i
          have hi : i ∈ Finset.univ.filter (fun i' ↦ r.toFun i' = j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          refine (Finset.sum_bij (fun l _ ↦ eIdx.symm ⟨j, l⟩)
            (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [eIdx.apply_symm_apply]; exact (Finset.mem_filter.mp hl).2⟩)
            (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eIdx.symm.injective h)).2)
            (fun k hk ↦ by
              have hgk : g (eIdx k).1 (eIdx k).2 = i := (Finset.mem_filter.mp hk).2
              have hj_eq : (eIdx k).1 = j :=
                ((hgp (eIdx k).1 (eIdx k).2).1).symm.trans (congrArg r.toFun hgk)
              refine ⟨⟨(eIdx k).2.1, hj_eq ▸ (eIdx k).2.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIdx.injective ?_⟩
              · have hcast : ∀ (j' : Fin A.len) (hjj : j' = j) (l : Fin (uj j').len),
                    g j' l = i → g j ⟨l.1, hjj ▸ l.2⟩ = i := by rintro _ rfl ⟨_, _⟩ h; exact h
                exact hcast _ hj_eq _ hgk
              · rw [eIdx.apply_symm_apply]
                exact Sigma.ext hj_eq.symm
                  ((Fin.heq_ext_iff (congrArg (fun x ↦ (uj x).len) hj_eq.symm)).mpr rfl))
            (fun l _ ↦ by
              have hm1 : D₀.mult (eIdx.symm ⟨j, l⟩) =
                  (uj (eIdx (eIdx.symm ⟨j, l⟩)).1).mult (eIdx (eIdx.symm ⟨j, l⟩)).2 := rfl
              have hv1 : D₀.val (eIdx.symm ⟨j, l⟩) =
                  (uj (eIdx (eIdx.symm ⟨j, l⟩)).1).val (eIdx (eIdx.symm ⟨j, l⟩)).2 := rfl
              rw [hm1, hv1, eIdx.apply_symm_apply])).symm.trans (hgs j i hi) }
    obtain ⟨D, hDS, ⟨p⟩⟩ := hcofS D₀
    refine ⟨D, hDS, p ≫ mkBranch r₀ g₀ hg₀_p hg₀_s, p ≫ mkBranch r₁ g₁ hg₁_p hg₁_s, ?_⟩
    apply CycleTupleHom.ext; intro idx
    change r₀.toFun (g₀ (eIdx (p.toFun idx)).1 (eIdx (p.toFun idx)).2) =
      r₁.toFun (g₁ (eIdx (p.toFun idx)).1 (eIdx (p.toFun idx)).2)
    exact ((hg₀_p _ _).1).trans ((hg₁_p _ _).1).symm

/-- **Proposition 5.1 (`\label{prop:cofinalcharacterization}`)**:
For a group-like set `V` and a full maximal Borel probability measure `μ` on `2^ℕ` with
`clopenValuesSet μ = V`, the cycle subcategory `\mathcal{C}_V` has cofinal amalgamation if and
only if every positive `v ∈ V` is a finite sum `v = w_1 + ⋯ + w_n` of positive elements `w_i ∈ V`
for which `CycleTuple V (w_i)` is directed. -/
theorem hasCofinalAmalgamation_cyclePartMatrix_iff {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    HasCofinalAmalgamation
        (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) ↔
      ∀ v ∈ V, 0 < v →
        ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ),
          (∀ i : Fin n, w i ∈ V ∧ 0 < w i ∧ IsDirectedCat (CycleTuple V (w i))) ∧
          (∑ i : Fin n, w i) = v :=
  (hasCofinalAmalgamation_cyclePartMatrix_iff_cycleTuple_one hV hmax hVμ).trans
    (hasCofinalAmalgamation_cycleTuple_one_iff hV)

end Prop51

end Papers.arxiv_2501_17098
