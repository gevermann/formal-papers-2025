module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.ETRQuadratic
public import Papers.arxiv_2507_11509.ETRQuadratic
public import Papers.arxiv_2507_11509.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Topology 3-Player Checker EFG Gadget for Bilinear Systems

Defines the 3-player perfect-recall extensive-form game `bilinGame eqs` and instance
`bilinGameInst eqs` encoding a bilinear system `eqs : List BilinEq` (with at most 6 terms per
equation), proves exact parent/rootPath/playerHistory formulas, and establishes `bilinGame_valid`
and `bilinGameInst_valid`.
-/

public section

namespace Papers.arxiv_2507_11509

open Finset

/-! ### 1. Fixed-Topology 3-Player Checker EFG Construction -/

/-- Base node index of the 5-node block for equation `r`, sign `s ∈ {0, 1}`, term `t < 6`. -/
@[expose] def termBase (R r s t : ℕ) : ℕ :=
  4 * R + 1 + (12 * r + 6 * s + t) * 5

/-- Node specification at index `v` of the 3-player bilinear-checker EFG for `eqs`. -/
@[expose] def bilinNode (eqs : List BilinEq) (v : ℕ) : NodeSpec :=
  let R := eqs.length
  if v = 0 then
    .chance ((List.range R).map fun r => ((1 : ℚ) / (R : ℚ), 1 + r))
  else if v < R + 1 then
    let r := v - 1
    .decision 2 r [R + 1 + 3 * r, R + 1 + 3 * r + 1, R + 1 + 3 * r + 2]
  else if v < 4 * R + 1 then
    let off := v - (R + 1)
    let r := off / 3
    let a := off % 3
    if a = 0 then
      .chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase R r 0 t))
    else if a = 1 then
      .chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase R r 1 t))
    else
      .leaf [0, 0, 0]
  else
    let off := v - (4 * R + 1)
    let blk := off / 5
    let j := off % 5
    let r := blk / 12
    let rem := blk % 12
    let s := rem / 6
    let t := rem % 6
    let b := 4 * R + 1 + blk * 5
    let term := (eqs.getD r []).getD t (0, (none, none))
    if j = 0 then
      match term.2.1 with
      | some α => .decision 0 α [b + 4, b + 1]
      | none => .chance [(0, b + 4), (1, b + 1)]
    else if j = 1 then
      match term.2.2 with
      | some β => .decision 1 β [b + 3, b + 2]
      | none => .chance [(0, b + 3), (1, b + 2)]
    else if j = 2 then
      .leaf [0, 0, if s = 0 then (term.1 : ℚ) else -(term.1 : ℚ)]
    else
      .leaf [0, 0, 0]
/-- 3-player extensive-form game checking the bilinear system `eqs`. -/
@[expose] def bilinGame (eqs : List BilinEq) : EFG :=
  ⟨3, (List.range (64 * eqs.length + 1)).map (bilinNode eqs)⟩

/-- `NashThreshold` instance checking `eqs`: minimize Checker's payoff (`-U_2 ≥ 0`). -/
@[expose] def bilinGameInst (eqs : List BilinEq) : EFGInstance :=
  ⟨bilinGame eqs, [0, 0, -1], 0⟩
/-- End-to-end reduction mapping an ETR bit word to a 3-player `NashThreshold` instance. -/
@[expose] def etrToNashInst (word : List Bool) : EFGInstance :=
  bilinGameInst (etrToBilinEqs word)

/-! ### 2. Structural Properties, Validity, and Exact Path Formulas -/

/-- Number of nodes in `bilinGame eqs`. -/
theorem bilinGame_nodes_length (eqs : List BilinEq) :
    (bilinGame eqs).nodes.length = 64 * eqs.length + 1 := by
  simp [bilinGame]
/-- Indexing into `(bilinGame eqs).nodes`. -/
theorem bilinGame_nodes_getElem (eqs : List BilinEq) {v : ℕ}
    (hv : v < 64 * eqs.length + 1) :
    (bilinGame eqs).nodes[v]'(by simpa [bilinGame_nodes_length] using hv) = bilinNode eqs v := by
  simp [bilinGame]
/-- `Fin`-indexed lookup into `(bilinGame eqs).nodes`. -/
theorem bilinGame_nodes_getElem_fin (eqs : List BilinEq)
    (v : Fin (bilinGame eqs).nodes.length) :
    (bilinGame eqs).nodes[v] = bilinNode eqs v.1 :=
  bilinGame_nodes_getElem eqs (by simpa [bilinGame_nodes_length] using v.2)
/-- Optional indexing into `(bilinGame eqs).nodes`. -/
theorem bilinGame_nodes_getElem? (eqs : List BilinEq) {v : ℕ}
    (hv : v < 64 * eqs.length + 1) :
    (bilinGame eqs).nodes[v]? = some (bilinNode eqs v) := by
  rw [List.getElem?_eq_getElem (by simpa [bilinGame_nodes_length] using hv)]
  exact congrArg some (bilinGame_nodes_getElem eqs hv)

/-- Specification of the root chance node `0`. -/
theorem bilinNode_root (eqs : List BilinEq) :
    bilinNode eqs 0 =
      .chance ((List.range eqs.length).map fun r => ((1 : ℚ) / (eqs.length : ℚ), 1 + r)) := by
  simp [bilinNode]
/-- Specification of Checker decision node `1 + r`. -/
theorem bilinNode_checker (eqs : List BilinEq) {r : ℕ} (hr : r < eqs.length) :
    bilinNode eqs (1 + r) =
      .decision 2 r [eqs.length + 1 + 3 * r, eqs.length + 1 + 3 * r + 1,
        eqs.length + 1 + 3 * r + 2] := by
  unfold bilinNode
  have h2 : 1 + r < eqs.length + 1 := by omega
  simp [h2]
/-- Specification of sign/opt-out branch node `R + 1 + 3 * r + a`. -/
theorem bilinNode_branch (eqs : List BilinEq) {r a : ℕ} (hr : r < eqs.length) (ha : a < 3) :
    bilinNode eqs (eqs.length + 1 + 3 * r + a) =
      if a = 0 then
        .chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase eqs.length r 0 t))
      else if a = 1 then
        .chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase eqs.length r 1 t))
      else .leaf [0, 0, 0] := by
  unfold bilinNode
  set R := eqs.length
  have h1 : R + 1 + 3 * r + a ≠ 0 := by omega
  have h2 : ¬ (R + 1 + 3 * r + a < R + 1) := by omega
  have h3 : R + 1 + 3 * r + a < 4 * R + 1 := by omega
  have hsub : R + 1 + 3 * r + a - (R + 1) = a + r * 3 := by omega
  have hdiv : (R + 1 + 3 * r + a - (R + 1)) / 3 = r := by
    rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  have hmod : (R + 1 + 3 * r + a - (R + 1)) % 3 = a := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  simp only [h1, h2, h3, ↓reduceIte, hdiv, hmod]
/-- Specification of block node `termBase R r s t + j`. -/
theorem bilinNode_block (eqs : List BilinEq) {r s t j : ℕ}
    (_hr : r < eqs.length) (hs : s < 2) (ht : t < 6) (hj : j < 5) :
    let R := eqs.length
    let b := termBase R r s t
    let term := (eqs.getD r []).getD t (0, (none, none))
    bilinNode eqs (b + j) =
      if j = 0 then
        match term.2.1 with
        | some α => .decision 0 α [b + 4, b + 1]
        | none => .chance [(0, b + 4), (1, b + 1)]
      else if j = 1 then
        match term.2.2 with
        | some β => .decision 1 β [b + 3, b + 2]
        | none => .chance [(0, b + 3), (1, b + 2)]
      else if j = 2 then
        .leaf [0, 0, if s = 0 then (term.1 : ℚ) else -(term.1 : ℚ)]
      else .leaf [0, 0, 0] := by
  dsimp only
  unfold bilinNode termBase
  set R := eqs.length
  set blk := 12 * r + 6 * s + t
  have h1 : 4 * R + 1 + blk * 5 + j ≠ 0 := by omega
  have h2 : ¬ (4 * R + 1 + blk * 5 + j < R + 1) := by omega
  have h3 : ¬ (4 * R + 1 + blk * 5 + j < 4 * R + 1) := by omega
  have hsub : 4 * R + 1 + blk * 5 + j - (4 * R + 1) = j + blk * 5 := by omega
  have hdiv5 : (4 * R + 1 + blk * 5 + j - (4 * R + 1)) / 5 = blk := by
    rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod5 : (4 * R + 1 + blk * 5 + j - (4 * R + 1)) % 5 = j := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hblk_r : blk / 12 = r := by
    have : blk = (6 * s + t) + r * 12 := by dsimp only [blk]; omega
    rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hblk_rem : blk % 12 = 6 * s + t := by
    have : blk = (6 * s + t) + r * 12 := by dsimp only [blk]; omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hrem_s : (6 * s + t) / 6 = s := by
    have : 6 * s + t = t + s * 6 := by omega
    rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hrem_t : (6 * s + t) % 6 = t := by
    have : 6 * s + t = t + s * 6 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [h1, h2, h3, ↓reduceIte, hdiv5, hmod5, hblk_r, hblk_rem, hrem_s, hrem_t]
private theorem bilinNode_children (eqs : List BilinEq) {v : ℕ} (_hv : v < 64 * eqs.length + 1) :
    let R := eqs.length
    (bilinNode eqs v).children =
      if v = 0 then (List.range R).map (fun r => 1 + r)
      else if v < R + 1 then
        let r := v - 1
        [R + 1 + 3 * r, R + 1 + 3 * r + 1, R + 1 + 3 * r + 2]
      else if v < 4 * R + 1 then
        let off := v - (R + 1)
        let r := off / 3
        let a := off % 3
        if a = 0 then (List.range 6).map (fun t => termBase R r 0 t)
        else if a = 1 then (List.range 6).map (fun t => termBase R r 1 t)
        else []
      else
        let off := v - (4 * R + 1)
        let blk := off / 5
        let j := off % 5
        let b := 4 * R + 1 + blk * 5
        if j = 0 then [b + 4, b + 1]
        else if j = 1 then [b + 3, b + 2]
        else [] := by
  dsimp only
  unfold bilinNode
  by_cases h0 : v = 0
  · simp [h0, NodeSpec.children_chance,
    List.map_map]
  · by_cases h1 : v < eqs.length + 1
    · simp [h0, h1, NodeSpec.children_decision]
    · by_cases h2 : v < 4 * eqs.length + 1
      · simp only [h0, h1, h2, ↓reduceIte]
        by_cases ha0 : (v - (eqs.length + 1)) % 3 = 0
        · simp [ha0, NodeSpec.children_chance,
          List.map_map]
        · by_cases ha1 : (v - (eqs.length + 1)) % 3 = 1
          · simp [ha1, NodeSpec.children_chance,
            List.map_map]
          · simp [ha0, ha1, NodeSpec.children_leaf]
      · simp only [h0, h1, h2, ↓reduceIte]
        by_cases hj0 : (v - (4 * eqs.length + 1)) % 5 = 0
        · simp only [hj0, ↓reduceIte]
          cases ((eqs.getD ((v - (4 * eqs.length + 1)) / 5 / 12) []).getD
              ((v - (4 * eqs.length + 1)) / 5 % 12 % 6) (0, (none, none))).2.1 <;>
            rfl
        · by_cases hj1 : (v - (4 * eqs.length + 1)) % 5 = 1
          · simp only [hj1, ↓reduceIte]
            cases ((eqs.getD ((v - (4 * eqs.length + 1)) / 5 / 12) []).getD
                ((v - (4 * eqs.length + 1)) / 5 % 12 % 6) (0, (none, none))).2.2 <;>
              rfl
          · by_cases hj2 : (v - (4 * eqs.length + 1)) % 5 = 2
            · simp [hj2, NodeSpec.children_leaf]
            · simp [hj0, hj1, hj2, NodeSpec.children_leaf]
private theorem list_count_map_inj {α : Type*} [DecidableEq α] {f : ℕ → α}
    (hinj : Function.Injective f) (n : ℕ) (x : α) :
    ((List.range n).map f).count x = if ∃ k < n, f k = x then 1 else 0 := by
  classical
  have hnd : ((List.range n).map f).Nodup := List.nodup_range.map hinj
  by_cases hx : ∃ k < n, f k = x
  · obtain ⟨k, hk, rfl⟩ := hx
    have hmem : f k ∈ (List.range n).map f := List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    simp only [List.Nodup.count hnd, hmem, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd ⟨k, hk, rfl⟩ h
  · have hnot : x ∉ (List.range n).map f := by
      intro hm; obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm; exact hx ⟨k, List.mem_range.mp hk, heq⟩
    simp [List.count_eq_zero.mpr hnot, hx]
private theorem bilinNode_unique_parent (eqs : List BilinEq) {u : ℕ}
    (hu0 : 0 < u) (hu : u < 64 * eqs.length + 1) :
    ∃ v₀ < 64 * eqs.length + 1,
      ∀ v < 64 * eqs.length + 1,
        (bilinNode eqs v).children.count u = if v = v₀ then 1 else 0 := by
  set R := eqs.length with hR
  have hchild_eq : ∀ v < 64 * R + 1, ∀ c ∈ (bilinNode eqs v).children,
      (v = 0 → 1 ≤ c ∧ c < R + 1) ∧
      (1 ≤ v ∧ v < R + 1 → R + 1 ≤ c ∧ c < 4 * R + 1) ∧
      (R + 1 ≤ v ∧ v < 4 * R + 1 → 4 * R + 1 ≤ c ∧ c < 64 * R + 1 ∧ (c - (4 * R + 1)) % 5 = 0) ∧
      (4 * R + 1 ≤ v → 4 * R + 1 ≤ c ∧ (c - (4 * R + 1)) % 5 ≠ 0) := by
    intro v hv c hc
    rw [bilinNode_children eqs hv] at hc
    dsimp only at hc
    rw [← hR] at hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hv0; subst hv0; simp only [↓reduceIte, List.mem_map, List.mem_range] at hc
      obtain ⟨r, hr, rfl⟩ := hc; omega
    · rintro ⟨hv1, hv2⟩
      have hne0 : v ≠ 0 := by omega
      simp only [hne0, hv2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> omega
    · rintro ⟨hv1, hv2⟩
      have hne0 : v ≠ 0 := by omega
      have hnot1 : ¬ (v < R + 1) := by omega
      simp only [hne0, hnot1, hv2, ↓reduceIte] at hc
      split_ifs at hc
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        have ht' := List.mem_range.mp ht
        have hr' : (v - (R + 1)) / 3 < R := by omega
        unfold termBase; refine ⟨by omega, by omega, by omega⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        have ht' := List.mem_range.mp ht
        have hr' : (v - (R + 1)) / 3 < R := by omega
        unfold termBase; refine ⟨by omega, by omega, by omega⟩
      · cases hc
    · intro hv1
      have hne0 : v ≠ 0 := by omega
      have hnot1 : ¬ (v < R + 1) := by omega
      have hnot2 : ¬ (v < 4 * R + 1) := by omega
      simp only [hne0, hnot1, hnot2, ↓reduceIte] at hc
      split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc' | hc' <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc' | hc' <;> omega
      · cases hc
  by_cases h1 : u < R + 1
  · refine ⟨0, by omega, fun v hv => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0
      rw [bilinNode_children eqs hv]; dsimp only; rw [← hR]; simp only [↓reduceIte]
      rw [list_count_map_inj (fun _ _ h => by omega)]
      have hex : ∃ k < R, 1 + k = u := ⟨u - 1, by omega, by omega⟩
      simp [hex]
    · simp only [hv0, ↓reduceIte]
      refine List.count_eq_zero.mpr fun hmem => ?_
      have h := hchild_eq v hv u hmem
      omega
  · by_cases h2 : u < 4 * R + 1
    · set r := (u - (R + 1)) / 3
      refine ⟨1 + r, by omega, fun v hv => ?_⟩
      by_cases hvr : v = 1 + r
      · subst hvr
        rw [bilinNode_children eqs hv]; dsimp only; rw [← hR]
        have ha : ¬ (1 + r = 0) := by omega
        have hb : 1 + r < R + 1 := by omega
        simp only [ha, hb, ↓reduceIte, Nat.add_sub_cancel_left]
        have hrem : u = R + 1 + 3 * r ∨ u = R + 1 + 3 * r + 1 ∨ u = R + 1 + 3 * r + 2 := by omega
        rcases hrem with hu_eq | hu_eq | hu_eq <;> (rw [hu_eq]; simp)
      · simp only [hvr, ↓reduceIte]
        refine List.count_eq_zero.mpr fun hmem => ?_
        have h := hchild_eq v hv u hmem
        by_cases hv1 : 1 ≤ v ∧ v < R + 1
        · rw [bilinNode_children eqs hv] at hmem; dsimp only at hmem; rw [← hR] at hmem
          have hv0 : v ≠ 0 := by omega
          simp only [hv0, hv1.2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hm | hm | hm <;> omega
        · omega
    · set off := u - (4 * R + 1)
      set blk := off / 5
      set j := off % 5
      set b := 4 * R + 1 + blk * 5
      by_cases hj0 : j = 0
      · set r := blk / 12
        set s := (blk % 12) / 6
        set t := blk % 6
        have hblk_lt : blk < 12 * R := by omega
        have hr : r < R := by omega
        have hs : s < 2 := by omega
        have ht : t < 6 := by omega
        have hu_eq : u = termBase R r s t := by unfold termBase; omega
        refine ⟨R + 1 + 3 * r + s, by omega, fun v hv => ?_⟩
        by_cases hveq : v = R + 1 + 3 * r + s
        · subst hveq
          rw [bilinNode_children eqs hv]; dsimp only; rw [← hR]
          have hc1 : ¬ (R + 1 + 3 * r + s = 0) := by omega
          have hc2 : ¬ (R + 1 + 3 * r + s < R + 1) := by omega
          have hc3 : R + 1 + 3 * r + s < 4 * R + 1 := by omega
          have hsub : R + 1 + 3 * r + s - (R + 1) = s + r * 3 := by omega
          have hdiv3 : (R + 1 + 3 * r + s - (R + 1)) / 3 = r := by
            rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
          have hmod3 : (R + 1 + 3 * r + s - (R + 1)) % 3 = s := by
            rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hc1, hc2, hc3, ↓reduceIte, hdiv3, hmod3]
          have hs01 : s = 0 ∨ s = 1 := by omega
          rcases hs01 with hs0 | hs1
          · rw [hs0]; simp only [↓reduceIte]
            rw [list_count_map_inj (fun _ _ h => by unfold termBase at h; omega)]
            have hex : ∃ k < 6, termBase R r 0 k = u := ⟨t, ht, by rw [hu_eq, hs0]⟩
            simp [hex]
          · rw [hs1]; simp only [Nat.one_ne_zero, ↓reduceIte]
            rw [list_count_map_inj (fun _ _ h => by unfold termBase at h; omega)]
            have hex : ∃ k < 6, termBase R r 1 k = u := ⟨t, ht, by rw [hu_eq, hs1]⟩
            simp [hex]
        · simp only [hveq, ↓reduceIte]
          refine List.count_eq_zero.mpr fun hmem => ?_
          have h := hchild_eq v hv u hmem
          by_cases hv2 : R + 1 ≤ v ∧ v < 4 * R + 1
          · rw [bilinNode_children eqs hv] at hmem; dsimp only at hmem; rw [← hR] at hmem
            have hc1 : v ≠ 0 := by omega
            have hc2 : ¬ (v < R + 1) := by omega
            simp only [hc1, hc2, hv2.2, ↓reduceIte] at hmem
            split_ifs at hmem with ha0 ha1
            · obtain ⟨t', ht', heq⟩ := List.mem_map.mp hmem
              have ht'' := List.mem_range.mp ht'
              unfold termBase at heq hu_eq; omega
            · obtain ⟨t', ht', heq⟩ := List.mem_map.mp hmem
              have ht'' := List.mem_range.mp ht'
              unfold termBase at heq hu_eq; omega
            · cases hmem
          · omega
      · by_cases hj14 : j = 1 ∨ j = 4
        · refine ⟨b, by omega, fun v hv => ?_⟩
          by_cases hveq : v = b
          · subst hveq
            rw [bilinNode_children eqs hv]; dsimp only; rw [← hR]
            have hc1 : b ≠ 0 := by omega
            have hc2 : ¬ (b < R + 1) := by omega
            have hc3 : ¬ (b < 4 * R + 1) := by omega
            have hdiv5 : (b - (4 * R + 1)) / 5 = blk := by
              dsimp only [b]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega)]
            have hmod5 : (b - (4 * R + 1)) % 5 = 0 := by
              dsimp only [b]; rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
            simp only [hc1, hc2, hc3, ↓reduceIte, hdiv5, hmod5]
            rcases hj14 with hj1 | hj4
            · have hu1 : u = b + 1 := by omega
              rw [hu1]; simp [b]
            · have hu4 : u = b + 4 := by omega
              rw [hu4]; simp [b]
          · simp only [hveq, ↓reduceIte]
            refine List.count_eq_zero.mpr fun hmem => ?_
            have h := hchild_eq v hv u hmem
            by_cases hv3 : 4 * R + 1 ≤ v
            · rw [bilinNode_children eqs hv] at hmem; dsimp only at hmem; rw [← hR] at hmem
              have hc1 : v ≠ 0 := by omega
              have hc2 : ¬ (v < R + 1) := by omega
              have hc3 : ¬ (v < 4 * R + 1) := by omega
              simp only [hc1, hc2, hc3, ↓reduceIte] at hmem
              split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              · rcases hmem with h' | h' <;> omega
              · rcases hmem with h' | h' <;> omega
            · omega
        · have hj23 : j = 2 ∨ j = 3 := by omega
          refine ⟨b + 1, by omega, fun v hv => ?_⟩
          by_cases hveq : v = b + 1
          · subst hveq
            rw [bilinNode_children eqs hv]; dsimp only; rw [← hR]
            have hc1 : b + 1 ≠ 0 := by omega
            have hc2 : ¬ (b + 1 < R + 1) := by omega
            have hc3 : ¬ (b + 1 < 4 * R + 1) := by omega
            have hsub : b + 1 - (4 * R + 1) = 1 + blk * 5 := by dsimp only [b]; omega
            have hdiv5 : (b + 1 - (4 * R + 1)) / 5 = blk := by
              rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
                Nat.zero_add]
            have hmod5 : (b + 1 - (4 * R + 1)) % 5 = 1 := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hc1, hc2, hc3, ↓reduceIte, hdiv5, hmod5, Nat.one_ne_zero]
            rcases hj23 with hj2 | hj3
            · have hu2 : u = b + 2 := by omega
              rw [hu2]; simp [b]
            · have hu3 : u = b + 3 := by omega
              rw [hu3]; simp [b]
          · simp only [hveq, ↓reduceIte]
            refine List.count_eq_zero.mpr fun hmem => ?_
            have h := hchild_eq v hv u hmem
            by_cases hv3 : 4 * R + 1 ≤ v
            · rw [bilinNode_children eqs hv] at hmem; dsimp only at hmem; rw [← hR] at hmem
              have hc1 : v ≠ 0 := by omega
              have hc2 : ¬ (v < R + 1) := by omega
              have hc3 : ¬ (v < 4 * R + 1) := by omega
              simp only [hc1, hc2, hc3, ↓reduceIte] at hmem
              split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              · rcases hmem with h' | h' <;> omega
              · rcases hmem with h' | h' <;> omega
            · omega

private theorem bilinGame_treeValid {eqs : List BilinEq} (hR : eqs ≠ []) :
    (bilinGame eqs).TreeValid := by
  set R := eqs.length
  have hRpos : 0 < R := List.length_pos_of_ne_nil hR
  refine ⟨by simp [bilinGame], ?_, ?_⟩
  · intro ⟨v, hv⟩ c hc
    rw [bilinGame_nodes_getElem_fin eqs ⟨v, hv⟩] at hc
    dsimp only at hc ⊢
    rw [bilinGame_nodes_length] at hv ⊢
    rw [bilinNode_children eqs hv] at hc
    dsimp only at hc
    split_ifs at hc
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      have hr' := List.mem_range.mp hr; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      have ht' := List.mem_range.mp ht; unfold termBase; omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      have ht' := List.mem_range.mp ht; unfold termBase; omega
    · cases hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
    · cases hc
  · intro ⟨u, hu⟩ hu0
    dsimp only at hu0 ⊢
    rw [bilinGame_nodes_length] at hu ⊢
    obtain ⟨v₀, hv₀, hcnt⟩ := bilinNode_unique_parent eqs hu0 hu
    have hmap : ((List.range (64 * eqs.length + 1)).map fun v =>
        match (bilinGame eqs).nodes[v]? with
        | some ns => ns.children.count u
        | none => 0) =
        (List.range (64 * eqs.length + 1)).map fun v => if v = v₀ then 1 else 0 := by
      refine List.map_congr_left fun v hv => ?_
      have hv' := List.mem_range.mp hv
      rw [bilinGame_nodes_getElem? eqs hv']
      exact hcnt v hv'
    have hsum : ∀ n k, k < n → ((List.range n).map fun v => if v = k then 1 else 0).sum = 1 := by
      intro n
      induction n with
      | zero => intro _ hk; omega
      | succ n ih =>
        intro k hk
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases heq : k = n
        · subst heq
          have h0 : ((List.range k).map fun v => if v = k then 1 else 0).sum = 0 := by
            have : ∀ x ∈ (List.range k).map (fun v => if v = k then 1 else 0), x = 0 := by
              intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
              have := List.mem_range.mp hv; simp [show v ≠ k by omega]
            exact List.sum_eq_zero this
          simp [h0]
        · rw [ih k (by omega)]; simp [show n ≠ k by omega]
    exact (congrArg List.sum hmap).trans (hsum (64 * eqs.length + 1) v₀ hv₀)

/-! #### Exact `rootPath`, `chanceReach`, and `playerHistory` formulas -/

private theorem bilinGame_parent_checker {eqs : List BilinEq} (hR : eqs ≠ [])
    {r : ℕ} (hr : r < eqs.length) :
    (bilinGame eqs).parent? (1 + r) = some (0, r) := by
  have hT := bilinGame_treeValid hR
  have h0 : (0 : ℕ) < (bilinGame eqs).nodes.length := by rw [bilinGame_nodes_length]; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨0, h0⟩
  have ha : r < (bilinGame eqs).nodes[u].children.length := by
    rw [bilinGame_nodes_getElem_fin eqs u, bilinNode_root]; simp [
      NodeSpec.children_chance, hr]
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := r) ha
  have heq : (bilinGame eqs).nodes[u].children[r]'ha = 1 + r := by
    simp only [bilinGame_nodes_getElem_fin eqs u, u, bilinNode_root,
      NodeSpec.children_chance]
    simp
  rwa [heq] at hch
private theorem bilinGame_parent_branch {eqs : List BilinEq} (hR : eqs ≠ [])
    {r a : ℕ} (hr : r < eqs.length) (ha : a < 3) :
    (bilinGame eqs).parent? (eqs.length + 1 + 3 * r + a) = some (1 + r, a) := by
  have hT := bilinGame_treeValid hR
  have hu : 1 + r < (bilinGame eqs).nodes.length := by rw [bilinGame_nodes_length]; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨1 + r, hu⟩
  have ha' : a < (bilinGame eqs).nodes[u].children.length := by
    rw [bilinGame_nodes_getElem_fin eqs u, bilinNode_checker eqs hr]
    simp [NodeSpec.children_decision]; omega
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := a) ha'
  have heq : (bilinGame eqs).nodes[u].children[a]'ha' =
      eqs.length + 1 + 3 * r + a := by
    simp only [bilinGame_nodes_getElem_fin eqs u, u, bilinNode_checker eqs hr,
      NodeSpec.children_decision]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> rfl
  rwa [heq] at hch
private theorem bilinGame_parent_block0 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).parent? (termBase eqs.length r s t) =
      some (eqs.length + 1 + 3 * r + s, t) := by
  have hT := bilinGame_treeValid hR
  have hu : eqs.length + 1 + 3 * r + s < (bilinGame eqs).nodes.length := by
    rw [bilinGame_nodes_length]; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨eqs.length + 1 + 3 * r + s, hu⟩
  have hbr := bilinNode_branch eqs hr (a := s) (by omega)
  have ha : t < (bilinGame eqs).nodes[u].children.length := by
    rw [bilinGame_nodes_getElem_fin eqs u]; dsimp only [u]; rw [hbr]
    rcases (by omega : s = 0 ∨
      s = 1) with rfl | rfl <;> simp [NodeSpec.children_chance,
        ht]
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := t) ha
  have heq : (bilinGame eqs).nodes[u].children[t]'ha =
      termBase eqs.length r s t := by
    simp only [bilinGame_nodes_getElem_fin eqs u, u, hbr]
    rcases (by omega : s = 0 ∨
      s = 1) with rfl | rfl <;> simp [NodeSpec.children_chance]
  rwa [heq] at hch
private theorem bilinGame_parent_block1 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).parent? (termBase eqs.length r s t + 1) =
      some (termBase eqs.length r s t, 1) := by
  have hT := bilinGame_treeValid hR
  set b := termBase eqs.length r s t with hb_def
  have hu : b < (bilinGame eqs).nodes.length := by
    rw [bilinGame_nodes_length]; unfold b termBase; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨b, hu⟩
  have hnode := bilinNode_block eqs hr hs ht (j := 0) (by omega)
  dsimp only at hnode
  simp only [Nat.add_zero, ↓reduceIte, ← hb_def] at hnode
  have hch_eq : (bilinGame eqs).nodes[u].children = [b + 4, b + 1] := by
    rw [bilinGame_nodes_getElem_fin eqs u]; dsimp only [u]; rw [hnode]
    cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;> rfl
  have ha : 1 < (bilinGame eqs).nodes[u].children.length := by rw [hch_eq]; simp
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := 1) ha
  have heq : (bilinGame eqs).nodes[u].children[1]'ha = b + 1 := by simp only [hch_eq]; rfl
  rwa [heq] at hch
private theorem bilinGame_parent_block2 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).parent? (termBase eqs.length r s t + 2) =
      some (termBase eqs.length r s t + 1, 1) := by
  have hT := bilinGame_treeValid hR
  set b := termBase eqs.length r s t with hb_def
  have hu : b + 1 < (bilinGame eqs).nodes.length := by
    rw [bilinGame_nodes_length]; unfold b termBase; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨b + 1, hu⟩
  have hnode := bilinNode_block eqs hr hs ht (j := 1) (by omega)
  dsimp only at hnode
  simp only [Nat.one_ne_zero, ↓reduceIte, ← hb_def] at hnode
  have hch_eq : (bilinGame eqs).nodes[u].children = [b + 3, b + 2] := by
    rw [bilinGame_nodes_getElem_fin eqs u]; dsimp only [u]; rw [hnode]
    cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> rfl
  have ha : 1 < (bilinGame eqs).nodes[u].children.length := by rw [hch_eq]; simp
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := 1) ha
  have heq : (bilinGame eqs).nodes[u].children[1]'ha = b + 2 := by simp only [hch_eq]; rfl
  rwa [heq] at hch
private theorem bilinGame_parent_block3 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).parent? (termBase eqs.length r s t + 3) =
      some (termBase eqs.length r s t + 1, 0) := by
  have hT := bilinGame_treeValid hR
  set b := termBase eqs.length r s t with hb_def
  have hu : b + 1 < (bilinGame eqs).nodes.length := by
    rw [bilinGame_nodes_length]; unfold b termBase; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨b + 1, hu⟩
  have hnode := bilinNode_block eqs hr hs ht (j := 1) (by omega)
  dsimp only at hnode
  simp only [Nat.one_ne_zero, ↓reduceIte, ← hb_def] at hnode
  have hch_eq : (bilinGame eqs).nodes[u].children = [b + 3, b + 2] := by
    rw [bilinGame_nodes_getElem_fin eqs u]; dsimp only [u]; rw [hnode]
    cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> rfl
  have ha : 0 < (bilinGame eqs).nodes[u].children.length := by rw [hch_eq]; simp
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := 0) ha
  have heq : (bilinGame eqs).nodes[u].children[0]'ha = b + 3 := by simp only [hch_eq]; rfl
  rwa [heq] at hch
private theorem bilinGame_parent_block4 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).parent? (termBase eqs.length r s t + 4) =
      some (termBase eqs.length r s t, 0) := by
  have hT := bilinGame_treeValid hR
  set b := termBase eqs.length r s t with hb_def
  have hu : b < (bilinGame eqs).nodes.length := by
    rw [bilinGame_nodes_length]; unfold b termBase; omega
  let u : Fin (bilinGame eqs).nodes.length := ⟨b, hu⟩
  have hnode := bilinNode_block eqs hr hs ht (j := 0) (by omega)
  dsimp only at hnode
  simp only [Nat.add_zero, ↓reduceIte, ← hb_def] at hnode
  have hch_eq : (bilinGame eqs).nodes[u].children = [b + 4, b + 1] := by
    rw [bilinGame_nodes_getElem_fin eqs u]; dsimp only [u]; rw [hnode]
    cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;> rfl
  have ha : 0 < (bilinGame eqs).nodes[u].children.length := by rw [hch_eq]; simp
  have hch := (bilinGame eqs).parent?_eq_of_child hT (u := u) (a := 0) ha
  have heq : (bilinGame eqs).nodes[u].children[0]'ha = b + 4 := by simp only [hch_eq]; rfl
  rwa [heq] at hch
private theorem bilinGame_rootPath_checker {eqs : List BilinEq} (hR : eqs ≠ [])
    {r : ℕ} (hr : r < eqs.length) :
    (bilinGame eqs).rootPath (1 + r) = [(0, r)] := by
  rw [EFG.rootPath_eq_of_parent (bilinGame_parent_checker hR hr), EFG.rootPath_zero,
    List.nil_append]

private theorem bilinGame_rootPath_branch {eqs : List BilinEq} (hR : eqs ≠ [])
    {r a : ℕ} (hr : r < eqs.length) (ha : a < 3) :
    (bilinGame eqs).rootPath (eqs.length + 1 + 3 * r + a) = [(0, r), (1 + r, a)] := by
  rw [EFG.rootPath_eq_of_parent (bilinGame_parent_branch hR hr ha),
    bilinGame_rootPath_checker hR hr]; rfl

private theorem bilinGame_rootPath_block0 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).rootPath (termBase eqs.length r s t) =
      [(0, r), (1 + r, s), (eqs.length + 1 + 3 * r + s, t)] := by
  rw [EFG.rootPath_eq_of_parent (bilinGame_parent_block0 hR hr hs ht),
    bilinGame_rootPath_branch hR hr (by omega)]; rfl

private theorem bilinGame_rootPath_block1 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).rootPath (termBase eqs.length r s t + 1) =
      [(0, r), (1 + r, s), (eqs.length + 1 + 3 * r + s, t), (termBase eqs.length r s t, 1)] := by
  rw [EFG.rootPath_eq_of_parent (bilinGame_parent_block1 hR hr hs ht),
    bilinGame_rootPath_block0 hR hr hs ht]; rfl

/-- Exact root path to payoff leaf `termBase R r s t + 2`. -/
theorem bilinGame_rootPath_block2 {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    (bilinGame eqs).rootPath (termBase eqs.length r s t + 2) =
      [(0, r), (1 + r, s), (eqs.length + 1 + 3 * r + s, t), (termBase eqs.length r s t, 1),
        (termBase eqs.length r s t + 1, 1)] := by
  rw [EFG.rootPath_eq_of_parent (bilinGame_parent_block2 hR hr hs ht),
    bilinGame_rootPath_block1 hR hr hs ht]; rfl

/-- Every decision node has empty player history and fixed arity (`3` for Player 2, `2` for
Players 0–1). -/
theorem bilinGame_playerHistory_decision_nil {eqs : List BilinEq} (hR : eqs ≠ [])
    {v : Fin (bilinGame eqs).nodes.length} {p I : ℕ} {e : List ℕ}
    (hv : (bilinGame eqs).nodes[v] = .decision p I e) :
    (bilinGame eqs).playerHistory p v.1 = [] ∧
      ((p = 0 ∧ e.length = 2) ∨ (p = 1 ∧ e.length = 2) ∨ (p = 2 ∧ e.length = 3)) := by
  set R := eqs.length
  have hvlt : v.1 < 64 * R + 1 := by simpa [bilinGame_nodes_length] using v.2
  rw [bilinGame_nodes_getElem_fin eqs v] at hv
  by_cases h0 : v.1 = 0
  · rw [h0, bilinNode_root] at hv; cases hv
  · by_cases h1 : v.1 < R + 1
    · set r := v.1 - 1
      have hveq : v.1 = 1 + r := by omega
      rw [hveq, bilinNode_checker eqs (by omega)] at hv
      injection hv with hp _ he; subst hp he
      refine ⟨?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      rw [EFG.playerHistory_eq, hveq, bilinGame_rootPath_checker hR (by omega)]
      simp [bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * R + 1), bilinNode_root]
    · by_cases h2 : v.1 < 4 * R + 1
      · set off := v.1 - (R + 1); set r := off / 3; set a := off % 3
        have hveq : v.1 = R + 1 + 3 * r + a := by omega
        rw [hveq, bilinNode_branch eqs (by omega) (by omega)] at hv
        split_ifs at hv
      · set off := v.1 - (4 * R + 1); set blk := off / 5; set j := off % 5
        set r := blk / 12; set s := (blk % 12) / 6; set t := blk % 6
        have hveq : v.1 = termBase R r s t + j := by unfold termBase; omega
        have hr : r < R := by omega
        have hs : s < 2 := by omega
        have ht : t < 6 := by omega
        have hj : j < 5 := by omega
        have hblk := bilinNode_block eqs hr hs ht hj
        dsimp only at hblk
        rw [hveq, hblk] at hv
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte] at hv
          cases hopt : ((eqs.getD r []).getD t (0, (none, none))).2.1 with
          | none => rw [hopt] at hv; cases hv
          | some α =>
            simp only [hopt] at hv
            injection hv with hp _ he; subst hp he
            refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
            rw [EFG.playerHistory_eq, hveq, hj0, Nat.add_zero,
              bilinGame_rootPath_block0 hR hr hs ht]
            have hbr := bilinNode_branch eqs hr (a := s) (by omega)
            simp only [List.filterMap_cons, List.filterMap_nil,
              bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * eqs.length + 1),
              bilinGame_nodes_getElem? eqs (by omega : 1 + r < 64 * eqs.length + 1),
              bilinGame_nodes_getElem? eqs
                (by omega : eqs.length + 1 + 3 * r + s < 64 * eqs.length + 1),
              bilinNode_root, bilinNode_checker eqs hr, hbr]
            rcases (by omega : s = 0 ∨ s = 1) with hs | hs <;> simp [hs]
        · by_cases hj1 : j = 1
          · simp only [hj1, ↓reduceIte] at hv
            cases hopt : ((eqs.getD r []).getD t (0, (none, none))).2.2 with
            | none => rw [hopt] at hv; cases hv
            | some β =>
              simp only [hopt] at hv
              injection hv with hp _ he; subst hp he
              refine ⟨?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              rw [EFG.playerHistory_eq, hveq, hj1, bilinGame_rootPath_block1 hR hr hs ht]
              have h0blk := bilinNode_block eqs hr hs ht (j := 0) (by omega)
              dsimp only at h0blk; simp only [Nat.add_zero, ↓reduceIte] at h0blk
              have hbr := bilinNode_branch eqs hr (a := s) (by omega)
              simp only [List.filterMap_cons, List.filterMap_nil,
                bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * eqs.length + 1),
                bilinGame_nodes_getElem? eqs (by omega : 1 + r < 64 * eqs.length + 1),
                bilinGame_nodes_getElem? eqs
                  (by omega : eqs.length + 1 + 3 * r + s < 64 * eqs.length + 1),
                bilinGame_nodes_getElem? eqs
                  (by unfold termBase; omega : termBase eqs.length r s t < 64 * eqs.length + 1),
                bilinNode_root, bilinNode_checker eqs hr, hbr, h0blk]
              rcases (by omega : s = 0 ∨ s = 1) with hs | hs <;>
                cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;> simp [hs]
          · by_cases hj2 : j = 2
            · simp only [hj2, ↓reduceIte] at hv; cases hv
            · simp only [hj0, hj1, hj2, ↓reduceIte] at hv; cases hv
/-- `bilinGame eqs` is a valid perfect-recall EFG whenever `eqs ≠ []`. -/
theorem bilinGame_valid {eqs : List BilinEq} (hR : eqs ≠ []) : (bilinGame eqs).Valid := by
  set R := eqs.length
  have hRpos : 0 < R := List.length_pos_of_ne_nil hR
  refine ⟨bilinGame_treeValid hR, ?_, ?_, ?_⟩
  · intro ⟨v, hv⟩
    rw [bilinGame_nodes_getElem_fin eqs ⟨v, hv⟩]
    dsimp only
    rw [bilinGame_nodes_length] at hv
    by_cases h0 : v = 0
    · subst h0; rw [bilinNode_root]
      refine ⟨by simp [hR], ?_, ?_⟩
      · intro e he; obtain ⟨r, _, rfl⟩ := List.mem_map.mp he; positivity
      · rw [List.map_map]; simp only [Function.comp_def, List.map_const', List.sum_replicate,
          List.length_range, nsmul_eq_mul]
        have hRq : (eqs.length : ℚ) ≠ 0 := by exact_mod_cast hRpos.ne'
        field_simp [hRq]
    · by_cases h1 : v < R + 1
      · have hv1 : v = 1 + (v - 1) := by omega
        rw [hv1, bilinNode_checker eqs (by omega)]
        exact ⟨by simp [bilinGame], by simp⟩
      · by_cases h2 : v < 4 * R + 1
        · set off := v - (R + 1); set r := off / 3; set a := off % 3
          have hveq : v = R + 1 + 3 * r + a := by omega
          rw [hveq, bilinNode_branch eqs (by omega) (by omega)]
          split_ifs
          · refine ⟨by simp, ?_, ?_⟩
            · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; norm_num
            · simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
                List.length_range, nsmul_eq_mul]; norm_num
          · refine ⟨by simp, ?_, ?_⟩
            · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; norm_num
            · simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
                List.length_range, nsmul_eq_mul]; norm_num
          · rfl
        · set off := v - (4 * R + 1); set blk := off / 5; set j := off % 5
          set r := blk / 12; set s := (blk % 12) / 6; set t := blk % 6
          have hveq : v = termBase R r s t + j := by unfold termBase; omega
          have hblk := bilinNode_block eqs (r := r) (s := s) (t := t) (j := j)
            (by omega) (by omega) (by omega) (by omega)
          dsimp only at hblk
          rw [hveq, hblk]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
            cases ((eqs.getD r []).getD t (0, (none, none))).2.1
            · refine ⟨by simp, ?_, by norm_num⟩
              intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> norm_num
            · exact ⟨by simp [bilinGame], by simp⟩
          · by_cases hj1 : j = 1
            · simp only [hj1, ↓reduceIte]
              cases ((eqs.getD r []).getD t (0, (none, none))).2.2
              · refine ⟨by simp, ?_, by norm_num⟩
                intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> norm_num
              · exact ⟨by simp [bilinGame], by simp⟩
            · by_cases hj2 : j = 2
              · simp only [hj2, ↓reduceIte]; rfl
              · simp only [hj0, hj1, hj2, ↓reduceIte]; rfl
  · intro u v p I e₁ e₂ hu hv
    have h1 := (bilinGame_playerHistory_decision_nil hR hu).2
    have h2 := (bilinGame_playerHistory_decision_nil hR hv).2
    rcases h1 with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
      rcases h2 with ⟨h, he2⟩ | ⟨h, he2⟩ | ⟨h, he2⟩ <;> omega
  · intro u v p I e₁ e₂ hu hv
    rw [(bilinGame_playerHistory_decision_nil hR hu).1,
      (bilinGame_playerHistory_decision_nil hR hv).1]

/-- `bilinGameInst eqs` is valid whenever `eqs ≠ []`. -/
theorem bilinGameInst_valid {eqs : List BilinEq} (hR : eqs ≠ []) :
    (bilinGameInst eqs).Valid :=
  ⟨bilinGame_valid hR, rfl⟩

/-! ### Semantic Characterization Lemmas -/

/-- Characterization of `termBase`. -/
theorem termBase_eq (R r s t : ℕ) :
    termBase R r s t = 4 * R + 1 + (12 * r + 6 * s + t) * 5 := rfl

/-- Characterization of `bilinGameInst`. -/
theorem bilinGameInst_eq (eqs : List BilinEq) :
    bilinGameInst eqs = ⟨bilinGame eqs, [0, 0, -1], 0⟩ := rfl
/-- Characterization of `etrToNashInst`. -/
theorem etrToNashInst_eq (word : List Bool) :
    etrToNashInst word = bilinGameInst (etrToBilinEqs word) := rfl

end Papers.arxiv_2507_11509
