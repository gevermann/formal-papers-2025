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

public import Papers.arxiv_2507_11509.NFCEGame
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Validity and Reachability for the PSPACE-Hardness Game `G_Φ`

Formalization of the game-theoretic core of `sec_lower_bound_PSPACE.tex`:

* `nfceHardGame_valid`, `nfceHardInstance_valid`: `G_Φ` is a valid perfect-recall extensive-form
  game for every well-formed `PrenexDNF` formula `Φ`.
* `r_allreachable` (`r:allreachable`): every node of `G_Φ` has chance reach probability at least
  `1 / (2 * n * (n + 1))`.
* `GoodProfile`, `rem_getGoodProfile` (`rem:getGoodProfile`), `prop_invalidprofile`
  (`prop:invalidprofile`), `cor_value1plan` (`cor:value1plan`).
* `lem_trueimplieseq1` (`lem:trueimplieseq1`) and `lem_eq1impliestrue` (`lem:eq1impliestrue`):
  `Φ.IsTrue` if and only if `G_Φ` admits an NFCE with social welfare `≥ 3` (equivalently `= 3`).
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset

/-! ### Auxiliary Payoff and Indexing Lemmas for `nfceHardGame` -/

/-- Structural helper `nfcePaySingle_length` for `nfceHardGame`. -/
theorem nfcePaySingle_length (n p : ℕ) (v : ℚ) : (nfcePaySingle n p v).length = n + 2 := by
  simp [nfcePaySingle_eq]
/-- Structural helper `nfcePayCheck_length` for `nfceHardGame`. -/
theorem nfcePayCheck_length (n j : ℕ) : (nfcePayCheck n j).length = n + 2 := by
  simp [nfcePayCheck_eq]
/-- Structural helper `nfcePayZero_length` for `nfceHardGame`. -/
theorem nfcePayZero_length (n : ℕ) : (nfcePayZero n).length = n + 2 := by
  simp [nfcePayZero_eq]
/-- Structural helper `nfcePaySingle_getD` for `nfceHardGame`. -/
theorem nfcePaySingle_getD (n p q : ℕ) (v : ℚ) (hq : q < n + 2) :
    (nfcePaySingle n p v).getD q 0 = if q = p then v else 0 := by
  simp only [nfcePaySingle_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hq]), Option.getD_some,
    List.getElem_map, List.getElem_range]

/-- Structural helper `nfcePayCheck_getD` for `nfceHardGame`. -/
theorem nfcePayCheck_getD (n j q : ℕ) (hq : q < n + 2) :
    (nfcePayCheck n j).getD q 0 = if q = 1 then 2 else if q = j + 2 then 1 else 0 := by
  simp only [nfcePayCheck_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hq]), Option.getD_some,
    List.getElem_map, List.getElem_range]

/-- Structural helper `nfcePayZero_getD` for `nfceHardGame`. -/
theorem nfcePayZero_getD (n q : ℕ) : (nfcePayZero n).getD q 0 = 0 := by
  simp only [nfcePayZero_eq]
  by_cases h : q < n + 2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h]), Option.getD_some,
      List.getElem_replicate]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
/-- Structural helper `nfcePaySingle_sum` for `nfceHardGame`. -/
theorem nfcePaySingle_sum (n p : ℕ) (hp : p < n + 2) (v : ℚ) :
    (nfcePaySingle n p v).sum = v := by
  simp only [nfcePaySingle_eq]
  have hgo : ∀ m, p < m → ((List.range m).map fun q => if q = p then v else (0 : ℚ)).sum = v := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hpm : p < m
      · rw [ih hpm, ite_eq_right_iff.mpr (by omega), add_zero]
      · have hpeq : m = p := by omega
        subst hpeq
        have hzero : ((List.range m).map fun q => if q = m then v else (0 : ℚ)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          have hqm := List.mem_range.mp hq
          simp [show q ≠ m by omega]
        rw [hzero, ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add]
  exact hgo (n + 2) hp

/-- Structural helper `nfcePayCheck_sum` for `nfceHardGame`. -/
theorem nfcePayCheck_sum (n j : ℕ) (hj : j < n) : (nfcePayCheck n j).sum = 3 := by
  simp only [nfcePayCheck_eq]
  have hsplit : ((List.range (n + 2)).map fun q =>
      if q = 1 then (2 : ℚ) else if q = j + 2 then 1 else 0) =
      (List.range (n + 2)).map (fun q => (if q = 1 then (2 : ℚ) else 0) +
        (if q = j + 2 then (1 : ℚ) else 0)) := by
    apply List.map_congr_left
    intro q _
    by_cases h1 : q = 1
    · subst h1; simp
    · simp [h1]
  rw [hsplit]
  have hadd : ∀ l : List ℕ, ∀ f g : ℕ → ℚ,
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]; ring
  rw [hadd]
  have h1 : ((List.range (n + 2)).map fun q => if q = 1 then (2 : ℚ) else 0).sum = 2 :=
    nfcePaySingle_sum n 1 (by omega) 2
  have h2 : ((List.range (n + 2)).map fun q => if q = j + 2 then (1 : ℚ) else 0).sum = 1 :=
    nfcePaySingle_sum n (j + 2) (by omega) 1
  rw [h1, h2]; norm_num
/-- Structural helper `nfcePayZero_sum` for `nfceHardGame`. -/
theorem nfcePayZero_sum (n : ℕ) : (nfcePayZero n).sum = 0 := by
  simp [nfcePayZero_eq]
/-- Structural helper `nfceNode_bounds` for `nfceHardGame`. -/
theorem nfceNode_bounds (Φ : PrenexDNF) :
    let n := Φ.numRounds
    let m := Φ.terms.length
    (∀ z < 2 * n, nfceANode z < nfceTotalNodes n m) ∧
    (∀ z < 2 * n, ∀ b : Bool, nfceCNode n z b < nfceTotalNodes n m) ∧
    (∀ z < 2 * n, ∀ b : Bool, nfceFNode n z b < nfceTotalNodes n m) ∧
    (∀ j < n, ∀ z ≤ 2 * j + 1, ∀ b : Bool, nfceUNode n j z b < nfceTotalNodes n m) ∧
    (∀ z < 2 * n, ∀ b : Bool, ∀ k < m, nfceFLeaf n m z b k < nfceTotalNodes n m) ∧
    (∀ j < n, ∀ z < 2 * j + 1, ∀ b : Bool, ∀ c < 2, nfceKLeaf n m j z b c < nfceTotalNodes n m) ∧
    (∀ j < n, ∀ b : Bool, ∀ c < 3, nfceUncLeaf n m j b c < nfceTotalNodes n m) := by
  dsimp only
  set n := Φ.numRounds
  set m := Φ.terms.length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; simp only [nfceANode_eq, nfceTotalNodes_eq, nfceULeafBase_eq,
    nfceFLeafBase_eq]; omega
  · intro z hz b; simp only [nfceCNode_eq, nfceTotalNodes_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
    cases b <;> dsimp [Bool.toNat] <;> omega
  · intro z hz b; simp only [nfceFNode_eq, nfceTotalNodes_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
    cases b <;> dsimp [Bool.toNat] <;> omega
  · intro j hj z hz b
    simp only [nfceUNode_eq, nfceUBase_eq, nfceTotalNodes_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
    have h1 : 2 * j * (j + 1) + (4 * j + 4) = 2 * (j + 1) * (j + 2) := by ring
    have h2 : 2 * (j + 1) * (j + 2) ≤ 2 * n * (n + 1) := by nlinarith
    cases b <;> dsimp [Bool.toNat] <;> omega
  · intro z hz b k hk
    simp only [nfceFLeaf_eq, nfceTotalNodes_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
    have hidx : 2 * z + b.toNat < 4 * n := by cases b <;> dsimp [Bool.toNat] <;> omega
    have hle : (2 * z + b.toNat + 1) * m ≤ 4 * n * m := Nat.mul_le_mul_right m (by omega)
    have hmul : (2 * z + b.toNat + 1) * m = (2 * z + b.toNat) * m + m := by ring
    omega
  · intro j hj z hz b c hc
    simp only [nfceKLeaf_eq, nfceTotalNodes_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
    have h1 : (4 * j * j + 6 * j) + (8 * j + 10) = 4 * (j + 1) * (j + 1) + 6 * (j + 1) := by ring
    have h2 : 4 * (j + 1) * (j + 1) + 6 * (j + 1) ≤ 4 * n * n + 6 * n := by nlinarith
    cases b <;> dsimp [Bool.toNat] <;> omega
  · intro j hj b c hc
    simp only [nfceUncLeaf_eq, nfceTotalNodes_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
    have h1 : (4 * j * j + 6 * j) + (8 * j + 10) = 4 * (j + 1) * (j + 1) + 6 * (j + 1) := by ring
    have h2 : 4 * (j + 1) * (j + 1) + 6 * (j + 1) ≤ 4 * n * n + 6 * n := by nlinarith
    cases b <;> dsimp [Bool.toNat] <;> omega
private theorem nfce_children_count_eq (Φ : PrenexDNF) {v : ℕ}
    (hv : v < (nfceHardGame Φ).nodes.length) (hv0 : 0 < v) :
    ∃ p < (nfceHardGame Φ).nodes.length,
      (match (nfceHardGame Φ).nodes[p]? with | some ns => ns.children.count v | none => 0) = 1 ∧
      ∀ w < (nfceHardGame Φ).nodes.length, w ≠ p →
        (match (nfceHardGame Φ).nodes[w]? with
          | some ns => ns.children.count v | none => 0) = 0 := by
  set G := nfceHardGame Φ
  set n := Φ.numRounds
  set m := Φ.terms.length
  have hlen : G.nodes.length = nfceTotalNodes n m := nfceHardGame_nodes_length Φ
  have hbounds := nfceNode_bounds Φ
  have hcnt_zero : ∀ w < G.nodes.length,
      (∀ c ∈ (match G.nodes[w]? with | some ns => ns.children | none => []), c ≠ v) →
      (match G.nodes[w]? with | some ns => ns.children.count v | none => 0) = 0 := by
    intro w _ hall
    cases hgw : G.nodes[w]? with
    | none => rfl
    | some ns =>
      rw [hgw] at hall
      exact List.count_eq_zero.mpr fun hmem => hall v hmem rfl
  -- Helper: children of any node w classified by layer
  have hmem_child : ∀ w (hw : w < G.nodes.length) c,
      c ∈ (match G.nodes[w]? with | some ns => ns.children | none => []) →
      (w = 0 ∧ ∃ z < 2 * n, c = nfceANode z) ∨
      (∃ z < 2 * n, w = nfceANode z ∧ ∃ b : Bool, c = nfceCNode n z b) ∨
      (∃ z < 2 * n, ∃ b : Bool, w = nfceCNode n z b ∧
        (c = nfceFNode n z b ∨ ∃ j < n, z / 2 ≤ j ∧ c = nfceUNode n j z b)) ∨
      (∃ z < 2 * n, ∃ b : Bool, w = nfceFNode n z b ∧ ∃ k < m, c = nfceFLeaf n m z b k) ∨
      (∃ j < n, ∃ z < 2 * j + 1, ∃ b : Bool, w = nfceUNode n j z b ∧
        ∃ d < 2, c = nfceKLeaf n m j z b d) ∨
      (∃ j < n, ∃ b : Bool, w = nfceUNode n j (2 * j + 1) b ∧
        ∃ d < 3, c = nfceUncLeaf n m j b d) := by
    intro w hw c hc
    rcases nfceHardGame_node_cases Φ ⟨w, hw⟩ with h0 | ⟨z, hz, hw_eq⟩ |
        ⟨z, hz, b, hw_eq⟩ | ⟨z, hz, b, hw_eq⟩ | ⟨j, hj, z, hz, b, hw_eq⟩ |
        ⟨z, hz, b, k, hk, hw_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hw_eq⟩ |
        ⟨j, hj, b, d, hd, hw_eq⟩
    · dsimp only at h0; rw [h0, nfceHardGame_getElem?_zero] at hc
      simp only [nfceRootNode_eq, NodeSpec.children_chance,
        List.map_map, Function.comp_def, List.mem_map,
        List.mem_range] at hc
      obtain ⟨z, hz, rfl⟩ := hc
      exact Or.inl ⟨h0, z, hz, rfl⟩
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_A Φ hz] at hc
      simp only [NodeSpec.children_decision,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl ⟨z, hz, hw_eq, false, rfl⟩)
      · exact Or.inr (Or.inl ⟨z, hz, hw_eq, true, rfl⟩)
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_C Φ hz b] at hc
      simp only [NodeSpec.children_chance,
        List.map_cons, List.map_map, Function.comp_def,
        List.mem_cons, List.mem_map, List.mem_range] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨z, hz, b, hw_eq, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨z, hz, b, hw_eq,
          Or.inr ⟨z / 2 + d, by omega, by omega, rfl⟩⟩))
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_F Φ hz b] at hc
      simp only [NodeSpec.children_decision,
        List.mem_map, List.mem_range] at hc
      obtain ⟨k, hk, rfl⟩ := hc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z, hz, b, hw_eq, k, hk, rfl⟩)))
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_U Φ hj hz b] at hc
      split_ifs at hc with hzeq
      · subst hzeq
        simp only [NodeSpec.children_decision,
          List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, b, hw_eq, 0, by omega, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, b, hw_eq, 1, by omega, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, b, hw_eq, 2, by omega, rfl⟩))))
      · simp only [NodeSpec.children_decision,
        List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨j, hj, z, by omega, b, hw_eq, 0, by omega, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨j, hj, z, by omega, b, hw_eq, 1, by omega, rfl⟩))))
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hc
      simp [NodeSpec.children_leaf] at hc
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at hc
      simp [NodeSpec.children_leaf] at hc
    · dsimp only at hw_eq; rw [hw_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at hc
      simp [NodeSpec.children_leaf] at hc
  -- Helper: layer range bounds for disambiguating node classes
  have hA_rng : ∀ z < 2 * n, 1 ≤ nfceANode z ∧ nfceANode z < 2 * n + 1 := by
    intro z hz; simp only [nfceANode_eq]; omega
  have hC_rng : ∀ z < 2 * n, ∀ b : Bool,
      2 * n + 1 ≤ nfceCNode n z b ∧ nfceCNode n z b < 6 * n + 1 := by
    intro z hz b; simp only [nfceCNode_eq]; cases b <;> dsimp [Bool.toNat] <;> omega
  have hF_rng : ∀ z < 2 * n, ∀ b : Bool,
      6 * n + 1 ≤ nfceFNode n z b ∧ nfceFNode n z b < 10 * n + 1 := by
    intro z hz b; simp only [nfceFNode_eq]; cases b <;> dsimp [Bool.toNat] <;> omega
  have hU_rng : ∀ j < n, ∀ z ≤ 2 * j + 1, ∀ b : Bool,
      10 * n + 1 ≤ nfceUNode n j z b ∧ nfceUNode n j z b < nfceFLeafBase n := by
    intro j hj z hz b
    simp only [nfceUNode_eq, nfceUBase_eq, nfceFLeafBase_eq]
    have h1 : 2 * j * (j + 1) + (4 * j + 4) = 2 * (j + 1) * (j + 2) := by ring
    have h2 : 2 * (j + 1) * (j + 2) ≤ 2 * n * (n + 1) := by nlinarith
    cases b <;> dsimp [Bool.toNat] <;> omega
  have hFL_rng : ∀ z < 2 * n, ∀ b : Bool, ∀ k < m,
      nfceFLeafBase n ≤ nfceFLeaf n m z b k ∧ nfceFLeaf n m z b k < nfceULeafBase n m := by
    intro z hz b k hk
    simp only [nfceFLeaf_eq, nfceULeafBase_eq]
    have hidx : 2 * z + b.toNat < 4 * n := by cases b <;> dsimp [Bool.toNat] <;> omega
    have hle : (2 * z + b.toNat + 1) * m ≤ 4 * n * m := Nat.mul_le_mul_right m (by omega)
    have hmul : (2 * z + b.toNat + 1) * m = (2 * z + b.toNat) * m + m := by ring
    omega
  have hKL_rng : ∀ j < n, ∀ z < 2 * j + 1, ∀ b : Bool, ∀ c < 2,
      nfceULeafBase n m + (4 * j * j + 6 * j) ≤ nfceKLeaf n m j z b c ∧
      nfceKLeaf n m j z b c < nfceULeafBase n m + (4 * j * j + 6 * j) + (4 * j + 2) * 2 := by
    intro j _ z hz b c hc; simp only [nfceKLeaf_eq]; cases b <;> dsimp [Bool.toNat] <;> omega
  have hUL_rng : ∀ j < n, ∀ b : Bool, ∀ c < 3,
      nfceULeafBase n m + (4 * j * j + 6 * j) + (4 * j + 2) * 2 ≤ nfceUncLeaf n m j b c ∧
      nfceUncLeaf n m j b c < nfceULeafBase n m + (4 * (j + 1) * (j + 1) + 6 * (j + 1)) := by
    intro j _ b c hc
    simp only [nfceUncLeaf_eq]
    have h1 : (4 * j * j + 6 * j) + (8 * j + 10) = 4 * (j + 1) * (j + 1) + 6 * (j + 1) := by ring
    cases b <;> dsimp [Bool.toNat] <;> omega
  -- Helper: injectivity of U-node, KLeaf, UncLeaf across rounds j
  have hU_inj : ∀ j₁ < n, ∀ z₁ ≤ 2 * j₁ + 1, ∀ b₁ : Bool,
      ∀ j₂ < n, ∀ z₂ ≤ 2 * j₂ + 1, ∀ b₂ : Bool,
      nfceUNode n j₁ z₁ b₁ = nfceUNode n j₂ z₂ b₂ → j₁ = j₂ ∧ z₁ = z₂ ∧ b₁ = b₂ := by
    intro j₁ _ z₁ hz₁ b₁ j₂ _ z₂ hz₂ b₂ heq
    simp only [nfceUNode_eq, nfceUBase_eq] at heq
    have hj : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 * j₁ * (j₁ + 1) + (4 * j₁ + 4) = 2 * (j₁ + 1) * (j₁ + 2) := by ring
        have h2 : 2 * (j₁ + 1) * (j₁ + 2) ≤ 2 * j₂ * (j₂ + 1) := by nlinarith
        cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;> omega
      · have h1 : 2 * j₂ * (j₂ + 1) + (4 * j₂ + 4) = 2 * (j₂ + 1) * (j₂ + 2) := by ring
        have h2 : 2 * (j₂ + 1) * (j₂ + 2) ≤ 2 * j₁ * (j₁ + 1) := by nlinarith
        cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;> omega
    subst hj
    cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;>
      first | exact ⟨rfl, by omega, rfl⟩ | omega
  have hKL_inj : ∀ j₁ < n, ∀ z₁ < 2 * j₁ + 1, ∀ b₁ : Bool, ∀ c₁ < 2,
      ∀ j₂ < n, ∀ z₂ < 2 * j₂ + 1, ∀ b₂ : Bool, ∀ c₂ < 2,
      nfceKLeaf n m j₁ z₁ b₁ c₁ = nfceKLeaf n m j₂ z₂ b₂ c₂ →
      j₁ = j₂ ∧ z₁ = z₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    intro j₁ _ z₁ hz₁ b₁ c₁ hc₁ j₂ _ z₂ hz₂ b₂ c₂ hc₂ heq
    simp only [nfceKLeaf_eq] at heq
    have hj : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (4 * j₁ * j₁ + 6 * j₁) + (8 * j₁ + 10) =
            4 * (j₁ + 1) * (j₁ + 1) + 6 * (j₁ + 1) := by ring
        have h2 : 4 * (j₁ + 1) * (j₁ + 1) + 6 * (j₁ + 1) ≤ 4 * j₂ * j₂ + 6 * j₂ := by nlinarith
        cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;> omega
      · have h1 : (4 * j₂ * j₂ + 6 * j₂) + (8 * j₂ + 10) =
            4 * (j₂ + 1) * (j₂ + 1) + 6 * (j₂ + 1) := by ring
        have h2 : 4 * (j₂ + 1) * (j₂ + 1) + 6 * (j₂ + 1) ≤ 4 * j₁ * j₁ + 6 * j₁ := by nlinarith
        cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;> omega
    subst hj
    cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;>
      first | exact ⟨rfl, by omega, rfl, by omega⟩ | omega
  have hUL_inj : ∀ j₁ < n, ∀ b₁ : Bool, ∀ c₁ < 3,
      ∀ j₂ < n, ∀ b₂ : Bool, ∀ c₂ < 3,
      nfceUncLeaf n m j₁ b₁ c₁ = nfceUncLeaf n m j₂ b₂ c₂ →
      j₁ = j₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    intro j₁ _ b₁ c₁ hc₁ j₂ _ b₂ c₂ hc₂ heq
    simp only [nfceUncLeaf_eq] at heq
    have hj : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (4 * j₁ * j₁ + 6 * j₁) + (8 * j₁ + 10) =
            4 * (j₁ + 1) * (j₁ + 1) + 6 * (j₁ + 1) := by ring
        have h2 : 4 * (j₁ + 1) * (j₁ + 1) + 6 * (j₁ + 1) ≤ 4 * j₂ * j₂ + 6 * j₂ := by nlinarith
        cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;> omega
      · have h1 : (4 * j₂ * j₂ + 6 * j₂) + (8 * j₂ + 10) =
            4 * (j₂ + 1) * (j₂ + 1) + 6 * (j₂ + 1) := by ring
        have h2 : 4 * (j₂ + 1) * (j₂ + 1) + 6 * (j₂ + 1) ≤ 4 * j₁ * j₁ + 6 * j₁ := by nlinarith
        cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;> omega
    subst hj
    cases b₁ <;> cases b₂ <;> dsimp [Bool.toNat] at heq <;>
      first | exact ⟨rfl, rfl, by omega⟩ | omega
  -- Also KLeaf ≠ UncLeaf
  have hKL_ne_UL : ∀ j₁ < n, ∀ z₁ < 2 * j₁ + 1, ∀ b₁ : Bool, ∀ c₁ < 2,
      ∀ j₂ < n, ∀ b₂ : Bool, ∀ c₂ < 3,
      nfceKLeaf n m j₁ z₁ b₁ c₁ ≠ nfceUncLeaf n m j₂ b₂ c₂ := by
    intro j₁ hj₁ z₁ hz₁ b₁ c₁ hc₁ j₂ hj₂ b₂ c₂ hc₂ heq
    have hK := hKL_rng j₁ hj₁ z₁ hz₁ b₁ c₁ hc₁
    have hU := hUL_rng j₂ hj₂ b₂ c₂ hc₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h1 : (4 * j₁ * j₁ + 6 * j₁) + (8 * j₁ + 10) =
          4 * (j₁ + 1) * (j₁ + 1) + 6 * (j₁ + 1) := by ring
      have h2 : 4 * (j₁ + 1) * (j₁ + 1) + 6 * (j₁ + 1) ≤ 4 * j₂ * j₂ + 6 * j₂ := by nlinarith
      omega
    · omega
    · have h2 : 4 * (j₂ + 1) * (j₂ + 1) + 6 * (j₂ + 1) ≤ 4 * j₁ * j₁ + 6 * j₁ := by nlinarith
      omega
  -- Now dispatch on the layer of v
  rcases nfceHardGame_node_cases Φ ⟨v, hv⟩ with h0 | ⟨z, hz, hv_eq⟩ |
      ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
      ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc, hv_eq⟩ |
      ⟨j, hj, b, c, hc, hv_eq⟩
  · dsimp only at h0; omega
  · -- v = A_z: unique parent is 0
    dsimp only at hv_eq
    refine ⟨0, by omega, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_zero, hv_eq]
      simp only [nfceRootNode_eq, NodeSpec.children_chance,
        List.map_map, Function.comp_def]
      have hnd : ((List.range (2 * n)).map nfceANode).Nodup :=
        List.nodup_range.map fun a b hab => by simp only [nfceANode_eq] at hab; omega
      exact List.count_eq_one_of_mem hnd (List.mem_map_of_mem (List.mem_range.mpr hz))
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hA := hA_rng z hz
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceANode z) hc' with ⟨hw0, _⟩ | ⟨z', hz', _, b', hE⟩ |
        ⟨z', hz', b', _, hE | ⟨j', hj', _, hE⟩⟩ | ⟨z', hz', b', _, k', hk', hE⟩ |
        ⟨j', hj', z', hz', b', _, d', hd', hE⟩ | ⟨j', hj', b', _, d', hd', hE⟩
      · exact hne hw0
      · have := hC_rng z' hz' b'; omega
      · have := hF_rng z' hz' b'; omega
      · have := hU_rng j' hj' z' (by omega) b'; omega
      · have := hFL_rng z' hz' b' k' hk'; simp only [nfceFLeafBase_eq] at *; omega
      · have := hKL_rng j' hj' z' hz' b' d' hd'; simp only [nfceULeafBase_eq,
        nfceFLeafBase_eq] at *; omega
      · have := hUL_rng j' hj' b' d' hd'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
  · -- v = C_{z, b}: unique parent is A_z
    dsimp only at hv_eq
    refine ⟨nfceANode z, hlen ▸ hbounds.1 z hz, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_A Φ hz, hv_eq]
      simp only [NodeSpec.children_decision]
      cases b <;> simp [nfceCNode_eq]
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hC := hC_rng z hz b
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceCNode n z b) hc' with ⟨_, z', hz', hE⟩ |
        ⟨z', hz', hw', b', hE⟩ | ⟨z', hz', b', _, hE | ⟨j', hj', _, hE⟩⟩ |
        ⟨z', hz', b', _, k', hk', hE⟩ | ⟨j', hj', z', hz', b', _, d', hd', hE⟩ |
        ⟨j', hj', b', _, d', hd', hE⟩
      · have := hA_rng z' hz'; omega
      · simp only [nfceCNode_eq] at hE
        have hz_eq : z' = z := by cases b <;> cases b' <;> dsimp [Bool.toNat] at hE <;> omega
        subst hz_eq; exact hne hw'
      · have := hF_rng z' hz' b'; omega
      · have := hU_rng j' hj' z' (by omega) b'; omega
      · have := hFL_rng z' hz' b' k' hk'; simp only [nfceFLeafBase_eq] at *; omega
      · have := hKL_rng j' hj' z' hz' b' d' hd'; simp only [nfceULeafBase_eq,
        nfceFLeafBase_eq] at *; omega
      · have := hUL_rng j' hj' b' d' hd'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
  · -- v = F_{z, b}: unique parent is C_{z, b}
    dsimp only at hv_eq
    refine ⟨nfceCNode n z b, hlen ▸ hbounds.2.1 z hz b, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_C Φ hz b, hv_eq]
      simp only [NodeSpec.children_chance,
        List.map_cons, List.map_map, Function.comp_def,
        List.count_cons, beq_self_eq_true, ↓reduceIte]
      have h0 : ((List.range (n - z / 2)).map fun d => nfceUNode n (z / 2 + d) z b).count
          (nfceFNode n z b) = 0 := by
        rw [List.count_eq_zero, List.mem_map]
        rintro ⟨d, hd, hE⟩
        have hdlt := List.mem_range.mp hd
        have hF := hF_rng z hz b
        have hU := hU_rng (z / 2 + d) (by omega) z (by omega) b
        omega
      rw [h0]
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hF := hF_rng z hz b
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceFNode n z b) hc' with ⟨_, z', hz', hE⟩ |
        ⟨z', hz', _, b', hE⟩ | ⟨z', hz', b', hw', hE | ⟨j', hj', _, hE⟩⟩ |
        ⟨z', hz', b', _, k', hk', hE⟩ | ⟨j', hj', z', hz', b', _, d', hd', hE⟩ |
        ⟨j', hj', b', _, d', hd', hE⟩
      · have := hA_rng z' hz'; omega
      · have := hC_rng z' hz' b'; omega
      · simp only [nfceFNode_eq] at hE
        have hzb : z' = z ∧ b' = b := by
          cases b <;> cases b' <;> dsimp [Bool.toNat] at hE <;>
            first | exact ⟨by omega, rfl⟩ | omega
        rcases hzb with ⟨rfl, rfl⟩; exact hne hw'
      · have := hU_rng j' hj' z' (by omega) b'; omega
      · have := hFL_rng z' hz' b' k' hk'; simp only [nfceFLeafBase_eq] at *; omega
      · have := hKL_rng j' hj' z' hz' b' d' hd'; simp only [nfceULeafBase_eq,
        nfceFLeafBase_eq] at *; omega
      · have := hUL_rng j' hj' b' d' hd'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
  · -- v = U_{j, z, b}: unique parent is C_{z, b}
    dsimp only at hv_eq
    have hz2n : z < 2 * n := by omega
    refine ⟨nfceCNode n z b, hlen ▸ hbounds.2.1 z hz2n b, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_C Φ hz2n b, hv_eq]
      simp only [NodeSpec.children_chance,
        List.map_cons, List.map_map, Function.comp_def,
        List.count_cons]
      have hFne : (nfceFNode n z b == nfceUNode n j z b) = false := by
        rw [beq_eq_false_iff_ne]
        have hF := hF_rng z hz2n b
        have hU := hU_rng j hj z hz b
        omega
      rw [hFne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hnd : ((List.range (n - z / 2)).map fun d => nfceUNode n (z / 2 + d) z b).Nodup := by
        apply List.nodup_range.map
        intro d₁ d₂ hE
        dsimp only at hE
        simp only [nfceUNode_eq, nfceUBase_eq] at hE
        have h1 : 2 * (z / 2 + d₁) * (z / 2 + d₁ + 1) = 2 * (z / 2 + d₂) * (z / 2 + d₂ + 1) := by
          omega
        rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
        · exfalso
          have hlt' : 2 * (z / 2 + d₁) < 2 * (z / 2 + d₂) := by omega
          have hle' : z / 2 + d₁ + 1 ≤ z / 2 + d₂ + 1 := by omega
          have := Nat.mul_lt_mul_of_lt_of_le' hlt' hle' (by omega)
          omega
        · rfl
        · exfalso
          have hlt' : 2 * (z / 2 + d₂) < 2 * (z / 2 + d₁) := by omega
          have hle' : z / 2 + d₂ + 1 ≤ z / 2 + d₁ + 1 := by omega
          have := Nat.mul_lt_mul_of_lt_of_le' hlt' hle' (by omega)
          omega
      have hmem : nfceUNode n j z b ∈
          (List.range (n - z / 2)).map fun d => nfceUNode n (z / 2 + d) z b := by
        rw [List.mem_map]
        exact ⟨j - z / 2, List.mem_range.mpr (by omega), by
          rw [show z / 2 + (j - z / 2) = j by omega]⟩
      exact List.count_eq_one_of_mem hnd hmem
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hU := hU_rng j hj z hz b
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceUNode n j z b) hc' with ⟨_, z', hz', hE⟩ |
        ⟨z', hz', _, b', hE⟩ | ⟨z', hz', b', hw', hE | ⟨j', hj', hzj', hE⟩⟩ |
        ⟨z', hz', b', _, k', hk', hE⟩ | ⟨j', hj', z', hz', b', _, d', hd', hE⟩ |
        ⟨j', hj', b', _, d', hd', hE⟩
      · have := hA_rng z' hz'; omega
      · have := hC_rng z' hz' b'; omega
      · have := hF_rng z' hz' b'; omega
      · obtain ⟨rfl, rfl, rfl⟩ := hU_inj j hj z hz b j' hj' z' (by omega) b' hE
        exact hne hw'
      · have := hFL_rng z' hz' b' k' hk'; omega
      · have := hKL_rng j' hj' z' hz' b' d' hd'; simp only [nfceULeafBase_eq] at *; omega
      · have := hUL_rng j' hj' b' d' hd'; simp only [nfceULeafBase_eq] at *; omega
  · -- v = FLeaf(z, b, k): unique parent is F_{z, b}
    dsimp only at hv_eq
    refine ⟨nfceFNode n z b, hlen ▸ hbounds.2.2.1 z hz b, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_F Φ hz b, hv_eq]
      simp only [NodeSpec.children_decision]
      have hnd : ((List.range m).map fun k' => nfceFLeaf n m z b k').Nodup :=
        List.nodup_range.map fun a b' hab => by simp only [nfceFLeaf_eq] at hab; omega
      exact List.count_eq_one_of_mem hnd (List.mem_map_of_mem (List.mem_range.mpr hk))
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hFL := hFL_rng z hz b k hk
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceFLeaf n m z b k) hc' with ⟨_, z', hz', hE⟩ |
        ⟨z', hz', _, b', hE⟩ | ⟨z', hz', b', _, hE | ⟨j', hj', _, hE⟩⟩ |
        ⟨z', hz', b', hw', k', hk', hE⟩ | ⟨j', hj', z', hz', b', _, d', hd', hE⟩ |
        ⟨j', hj', b', _, d', hd', hE⟩
      · have := hA_rng z' hz'; simp only [nfceFLeafBase_eq] at *; omega
      · have := hC_rng z' hz' b'; simp only [nfceFLeafBase_eq] at *; omega
      · have := hF_rng z' hz' b'; simp only [nfceFLeafBase_eq] at *; omega
      · have := hU_rng j' hj' z' (by omega) b'; omega
      · simp only [nfceFLeaf_eq] at hE
        have hidx_eq : 2 * z + b.toNat = 2 * z' + b'.toNat := by
          have h1 : (2 * z + b.toNat) * m + k = (2 * z' + b'.toNat) * m + k' := by omega
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · have : (2 * z + b.toNat + 1) * m ≤ (2 * z' + b'.toNat) * m :=
              Nat.mul_le_mul_right m (by omega)
            have : (2 * z + b.toNat + 1) * m = (2 * z + b.toNat) * m + m := by ring
            omega
          · have : (2 * z' + b'.toNat + 1) * m ≤ (2 * z + b.toNat) * m :=
              Nat.mul_le_mul_right m (by omega)
            have : (2 * z' + b'.toNat + 1) * m = (2 * z' + b'.toNat) * m + m := by ring
            omega
        have hzb : z' = z ∧ b' = b := by
          cases b <;> cases b' <;> dsimp [Bool.toNat] at hidx_eq <;>
            first | exact ⟨by omega, rfl⟩ | omega
        rcases hzb with ⟨rfl, rfl⟩; exact hne hw'
      · have := hKL_rng j' hj' z' hz' b' d' hd'; omega
      · have := hUL_rng j' hj' b' d' hd'; omega
  · -- v = KLeaf(j, z, b, c): unique parent is U_{j, z, b}
    dsimp only at hv_eq
    refine ⟨nfceUNode n j z b, hlen ▸ hbounds.2.2.2.1 j hj z (by omega) b, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_U Φ hj (by omega) b, hv_eq]
      dsimp only
      rw [ite_eq_right_iff.mpr (by omega)]
      simp only [NodeSpec.children_decision]
      interval_cases c <;> simp [nfceKLeaf_eq]
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hKL := hKL_rng j hj z hz b c hc
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceKLeaf n m j z b c) hc' with ⟨_, z', hz', hE⟩ |
        ⟨z', hz', _, b', hE⟩ | ⟨z', hz', b', _, hE | ⟨j', hj', _, hE⟩⟩ |
        ⟨z', hz', b', _, k', hk', hE⟩ | ⟨j', hj', z', hz', b', hw', d', hd', hE⟩ |
        ⟨j', hj', b', _, d', hd', hE⟩
      · have := hA_rng z' hz'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
      · have := hC_rng z' hz' b'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
      · have := hF_rng z' hz' b'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
      · have := hU_rng j' hj' z' (by omega) b'; simp only [nfceULeafBase_eq] at *; omega
      · have := hFL_rng z' hz' b' k' hk'; omega
      · obtain ⟨rfl, rfl, rfl, _⟩ := hKL_inj j hj z hz b c hc j' hj' z' hz' b' d' hd' hE
        exact hne hw'
      · exact absurd hE (hKL_ne_UL j hj z hz b c hc j' hj' b' d' hd')
  · -- v = UncLeaf(j, b, c): unique parent is U_{j, 2*j+1, b}
    dsimp only at hv_eq
    refine ⟨nfceUNode n j (2 * j + 1) b, hlen ▸ hbounds.2.2.2.1 j hj (2 * j + 1) le_rfl b, ?_, ?_⟩
    · rw [nfceHardGame_getElem?_U Φ hj le_rfl b, hv_eq]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [NodeSpec.children_decision]
      interval_cases c <;> simp [nfceUncLeaf_eq]
    · intro w hw hne
      apply hcnt_zero w hw
      intro c' hc' heq
      have hUL := hUL_rng j hj b c hc
      rw [heq, hv_eq] at hc'
      rcases hmem_child w hw (nfceUncLeaf n m j b c) hc' with ⟨_, z', hz', hE⟩ |
        ⟨z', hz', _, b', hE⟩ | ⟨z', hz', b', _, hE | ⟨j', hj', _, hE⟩⟩ |
        ⟨z', hz', b', _, k', hk', hE⟩ | ⟨j', hj', z', hz', b', _, d', hd', hE⟩ |
        ⟨j', hj', b', hw', d', hd', hE⟩
      · have := hA_rng z' hz'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
      · have := hC_rng z' hz' b'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
      · have := hF_rng z' hz' b'; simp only [nfceULeafBase_eq, nfceFLeafBase_eq] at *; omega
      · have := hU_rng j' hj' z' (by omega) b'; simp only [nfceULeafBase_eq] at *; omega
      · have := hFL_rng z' hz' b' k' hk'; omega
      · exact absurd hE.symm (hKL_ne_UL j' hj' z' hz' b' d' hd' j hj b c hc)
      · obtain ⟨rfl, rfl, _⟩ := hUL_inj j hj b c hc j' hj' b' d' hd' hE
        exact hne hw'

/-! ### Validity of `nfceHardGame` and `nfceHardInstance` -/

/-- For every well-formed `PrenexDNF` formula `Φ`, `nfceHardGame Φ` is a valid perfect-recall
extensive-form game. -/
theorem nfceHardGame_valid {Φ : PrenexDNF} (hwf : Φ.WellFormed) :
    (nfceHardGame Φ).Valid := by
  set G := nfceHardGame Φ
  set n := Φ.numRounds
  set m := Φ.terms.length
  have hn_pos : 0 < n := hwf.1
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hwf.2.1
  have hlen : G.nodes.length = nfceTotalNodes n m := nfceHardGame_nodes_length Φ
  have hbounds := nfceNode_bounds Φ
  have hT : G.TreeValid := by
    refine ⟨by unfold G; simp only [nfceHardGame_nodes]; simp, ?_, ?_⟩
    · intro v c hc
      set ns := G.nodes[v] with hns_def
      have hvget : G.nodes[v.1]? = some ns := by rw [hns_def]; exact List.getElem?_eq_getElem v.2
      change c ∈ ns.children at hc
      rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
          ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
          ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hv_eq⟩ |
          ⟨j, hj, b, d, hd, hv_eq⟩
      · rw [h0, nfceHardGame_getElem?_zero] at hvget
        rw [← Option.some.inj hvget] at hc
        simp only [nfceRootNode_eq, NodeSpec.children_chance,
          List.map_map, Function.comp_def, List.mem_map,
          List.mem_range] at hc
        obtain ⟨z, hz, rfl⟩ := hc
        exact ⟨by rw [h0]; simp only [nfceANode_eq]; omega, hlen ▸ hbounds.1 z hz⟩
      · rw [hv_eq, nfceHardGame_getElem?_A Φ hz] at hvget
        rw [← Option.some.inj hvget] at hc
        simp only [NodeSpec.children_decision,
          List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨by rw [hv_eq]; simp only [nfceANode_eq, nfceCNode_eq]; omega,
          hlen ▸ hbounds.2.1 z hz false⟩
        · exact ⟨by rw [hv_eq]; simp only [nfceANode_eq, nfceCNode_eq]; dsimp [Bool.toNat]; omega,
            hlen ▸ hbounds.2.1 z hz true⟩
      · rw [hv_eq, nfceHardGame_getElem?_C Φ hz b] at hvget
        rw [← Option.some.inj hvget] at hc
        simp only [NodeSpec.children_chance,
          List.map_cons, List.map_map, Function.comp_def,
          List.mem_cons, List.mem_map, List.mem_range] at hc
        rcases hc with rfl | ⟨d, hd, rfl⟩
        · exact ⟨by rw [hv_eq]; simp only [nfceCNode_eq, nfceFNode_eq]
                    cases b <;> dsimp [Bool.toNat] <;> omega,
            hlen ▸ hbounds.2.2.1 z hz b⟩
        · exact ⟨by rw [hv_eq]; simp only [nfceCNode_eq, nfceUNode_eq, nfceUBase_eq]
                    cases b <;> dsimp [Bool.toNat] <;> omega,
            hlen ▸ hbounds.2.2.2.1 (z / 2 + d) (by omega) z (by omega) b⟩
      · rw [hv_eq, nfceHardGame_getElem?_F Φ hz b] at hvget
        rw [← Option.some.inj hvget] at hc
        simp only [NodeSpec.children_decision,
          List.mem_map, List.mem_range] at hc
        obtain ⟨k, hk, rfl⟩ := hc
        exact ⟨by rw [hv_eq]; simp only [nfceFNode_eq, nfceFLeaf_eq, nfceFLeafBase_eq]
                  cases b <;> dsimp [Bool.toNat] <;> omega,
          hlen ▸ hbounds.2.2.2.2.1 z hz b k hk⟩
      · rw [hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hvget
        rw [← Option.some.inj hvget] at hc
        split_ifs at hc with hzeq
        · subst hzeq
          simp only [NodeSpec.children_decision,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          have hltU : nfceUNode Φ.numRounds j (2 * j + 1) b <
              nfceULeafBase Φ.numRounds Φ.terms.length := by
            simp only [nfceUNode_eq, nfceUBase_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
            have h1 : 2 * j * (j + 1) + (4 * j + 4) = 2 * (j + 1) * (j + 2) := by ring
            have h2 : 2 * (j + 1) * (j + 2) ≤ 2 * Φ.numRounds * (Φ.numRounds + 1) := by nlinarith
            cases b <;> dsimp [Bool.toNat] <;> omega
          rcases hc with rfl | rfl | rfl
          · exact ⟨by rw [hv_eq]; simp only [nfceUncLeaf_eq]; omega,
              hlen ▸ hbounds.2.2.2.2.2.2 j hj b 0 (by omega)⟩
          · exact ⟨by rw [hv_eq]; simp only [nfceUncLeaf_eq]; omega,
              hlen ▸ hbounds.2.2.2.2.2.2 j hj b 1 (by omega)⟩
          · exact ⟨by rw [hv_eq]; simp only [nfceUncLeaf_eq]; omega,
              hlen ▸ hbounds.2.2.2.2.2.2 j hj b 2 (by omega)⟩
        · simp only [NodeSpec.children_decision,
          List.mem_cons, List.not_mem_nil, or_false] at hc
          have hltU : nfceUNode Φ.numRounds j z b <
              nfceULeafBase Φ.numRounds Φ.terms.length := by
            simp only [nfceUNode_eq, nfceUBase_eq, nfceULeafBase_eq, nfceFLeafBase_eq]
            have h1 : 2 * j * (j + 1) + (4 * j + 4) = 2 * (j + 1) * (j + 2) := by ring
            have h2 : 2 * (j + 1) * (j + 2) ≤ 2 * Φ.numRounds * (Φ.numRounds + 1) := by nlinarith
            cases b <;> dsimp [Bool.toNat] <;> omega
          rcases hc with rfl | rfl
          · exact ⟨by rw [hv_eq]; simp only [nfceKLeaf_eq]; omega,
              hlen ▸ hbounds.2.2.2.2.2.1 j hj z (by omega) b 0 (by omega)⟩
          · exact ⟨by rw [hv_eq]; simp only [nfceKLeaf_eq]; omega,
              hlen ▸ hbounds.2.2.2.2.2.1 j hj z (by omega) b 1 (by omega)⟩
      · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hvget
        rw [← Option.some.inj hvget] at hc; simp [NodeSpec.children_leaf
          ] at hc
      · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at hvget
        rw [← Option.some.inj hvget] at hc; simp [NodeSpec.children_leaf
          ] at hc
      · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at hvget
        rw [← Option.some.inj hvget] at hc; simp [NodeSpec.children_leaf
          ] at hc
    · intro u hu0
      obtain ⟨p, hp, h1, h0⟩ := nfce_children_count_eq Φ u.2 hu0
      have hsum : ∀ (l : List ℕ) (f : ℕ → ℕ), l.Nodup → p ∈ l → f p = 1 →
          (∀ w ∈ l, w ≠ p → f w = 0) → (l.map f).sum = 1 := by
        intro l f hnd hmem hfp hfw
        induction l with
        | nil => cases hmem
        | cons a as ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [hfp]
            have hz' : (as.map f).sum = 0 := List.sum_eq_zero fun x hx => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
              exact hfw w (List.mem_cons_of_mem _ hw) fun heq => hnd.1 (heq ▸ hw)
            omega
          · have hap : a ≠ p := fun heq => hnd.1 (heq ▸ hmem')
            rw [hfw a (List.mem_cons_self ..) hap,
              ih hnd.2 hmem' (fun w hw => hfw w (List.mem_cons_of_mem _ hw))]
      exact hsum (List.range G.nodes.length) _ List.nodup_range (List.mem_range.mpr hp) h1
        fun w hw => h0 w (List.mem_range.mp hw)
  -- Helper: compute exact playerHistory at every decision node (always []!)
  have hhist_nil : ∀ (v : Fin G.nodes.length) (p I : ℕ) (e : List ℕ),
      G.nodes[v] = .decision p I e → G.playerHistory p v.1 = [] := by
    intro v p I e hv
    have hvget : G.nodes[v.1]? = some (.decision p I e) := by
      rw [List.getElem?_eq_getElem v.2]; exact congrArg some hv
    -- Helper: parent of any decision node is a chance node whose parent (if any) is player 0
    have hpar_A : ∀ z (hz : z < 2 * n), G.parent? (nfceANode z) = some (0, z) := by
      intro z hz
      have h0 : 0 < G.nodes.length := by unfold G; simp only [nfceHardGame_nodes]; simp
      have hr := nfceHardGame_getElem?_zero Φ
      rw [List.getElem?_eq_getElem h0] at hr
      have hr' := Option.some.inj hr
      have hz' : z < G.nodes[0].children.length := by
        simpa [hr', nfceRootNode_eq, NodeSpec.children_leaf, NodeSpec.children_chance,
          NodeSpec.children_decision] using hz
      have h := G.parent?_eq_of_child hT (u := ⟨0, h0⟩) (a := z) hz'
      have hch : G.nodes[0].children[z]'hz' = nfceANode z := by
        simp [hr', nfceRootNode_eq, NodeSpec.children_chance]
      simp only [Fin.getElem_fin, hch] at h; exact h
    have hpar_C : ∀ z (hz : z < 2 * n) (b : Bool),
        G.parent? (nfceCNode n z b) = some (nfceANode z, b.toNat) := by
      intro z hz b
      have hu : nfceANode z < G.nodes.length := hlen ▸ hbounds.1 z hz
      have hA := nfceHardGame_getElem?_A Φ hz
      rw [List.getElem?_eq_getElem hu] at hA
      have hA' : G.nodes[nfceANode z] =
          .decision 0 z [nfceCNode n z false, nfceCNode n z true] := Option.some.inj hA
      have hb_lt : b.toNat < G.nodes[nfceANode z].children.length := by
        rw [hA']; cases b <;> simp [
          NodeSpec.children_decision]
      have h := G.parent?_eq_of_child hT (u := ⟨nfceANode z, hu⟩) (a := b.toNat) hb_lt
      have hch : G.nodes[nfceANode z].children[b.toNat]'hb_lt = nfceCNode n z b := by
        cases b <;> simp [hA',
          NodeSpec.children_decision]
      simp only [Fin.getElem_fin, hch] at h; exact h
    have hpar_F : ∀ z (hz : z < 2 * n) (b : Bool),
        G.parent? (nfceFNode n z b) = some (nfceCNode n z b, 0) := by
      intro z hz b
      have hu : nfceCNode n z b < G.nodes.length := hlen ▸ hbounds.2.1 z hz b
      have hC := nfceHardGame_getElem?_C Φ hz b
      rw [List.getElem?_eq_getElem hu] at hC
      have hC' := Option.some.inj hC
      have h0_lt : 0 < G.nodes[nfceCNode n z b].children.length := by
        rw [hC']; simp [NodeSpec.children_chance]
      have h := G.parent?_eq_of_child hT (u := ⟨nfceCNode n z b, hu⟩) (a := 0) h0_lt
      have hch : G.nodes[nfceCNode n z b].children[0]'h0_lt = nfceFNode n z b := by
        simp [hC', NodeSpec.children_chance
          ]; rfl
      simp only [Fin.getElem_fin, hch] at h; exact h
    have hpar_U : ∀ j (hj : j < n) z (hz : z ≤ 2 * j + 1) (b : Bool),
        G.parent? (nfceUNode n j z b) = some (nfceCNode n z b, j - z / 2 + 1) := by
      intro j hj z hz b
      have hz2n : z < 2 * n := by omega
      have hu : nfceCNode n z b < G.nodes.length := hlen ▸ hbounds.2.1 z hz2n b
      have hC := nfceHardGame_getElem?_C Φ hz2n b
      rw [List.getElem?_eq_getElem hu] at hC
      have hC' := Option.some.inj hC
      have hidx_lt : j - z / 2 + 1 < G.nodes[nfceCNode n z b].children.length := by
        rw [hC']; simp [NodeSpec.children_chance
          ]; omega
      have h := G.parent?_eq_of_child hT (u := ⟨nfceCNode n z b, hu⟩) (a := j - z / 2 + 1) hidx_lt
      have hch : G.nodes[nfceCNode n z b].children[j - z / 2 + 1]'hidx_lt = nfceUNode n j z b := by
        simp [hC', NodeSpec.children_chance,
          show z / 2 + (j - z / 2) = j by omega]; rfl
      simp only [Fin.getElem_fin, hch] at h; exact h
    rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
        ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
        ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hv_eq⟩ |
        ⟨j, hj, b, d, hd, hv_eq⟩
    · rw [h0, nfceHardGame_getElem?_zero] at hvget
      simp only [nfceRootNode_eq] at hvget; cases hvget
    · rw [hv_eq, nfceHardGame_getElem?_A Φ hz] at hvget
      obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj (Option.some.inj hvget)
      rw [hv_eq]
      simp only [EFG.playerHistory_eq]
      rw [G.rootPath_eq_of_parent (hpar_A z hz), G.rootPath_zero, List.nil_append]
      simp [G, nfceHardGame_getElem?_zero, nfceRootNode_eq]
    · rw [hv_eq, nfceHardGame_getElem?_C Φ hz b] at hvget; cases hvget
    · rw [hv_eq, nfceHardGame_getElem?_F Φ hz b] at hvget
      obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj (Option.some.inj hvget)
      rw [hv_eq]
      simp only [EFG.playerHistory_eq]
      rw [G.rootPath_eq_of_parent (hpar_F z hz b), G.rootPath_eq_of_parent (hpar_C z hz b),
        G.rootPath_eq_of_parent (hpar_A z hz), G.rootPath_zero]
      simp [G, n, nfceHardGame_getElem?_zero, nfceRootNode_eq, nfceHardGame_getElem?_A Φ hz,
        nfceHardGame_getElem?_C Φ hz b]
    · rw [hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hvget
      have hp_eq : p = j + 2 := by
        split_ifs at hvget <;> exact (NodeSpec.decision.inj (Option.some.inj hvget)).1.symm
      subst hp_eq
      rw [hv_eq]
      simp only [EFG.playerHistory_eq]
      have hz2n : z < 2 * n := by omega
      rw [G.rootPath_eq_of_parent (hpar_U j hj z hz b), G.rootPath_eq_of_parent (hpar_C z hz2n b),
        G.rootPath_eq_of_parent (hpar_A z hz2n), G.rootPath_zero]
      simp [G, n, nfceHardGame_getElem?_zero, nfceRootNode_eq, nfceHardGame_getElem?_A Φ hz2n,
        nfceHardGame_getElem?_C Φ hz2n b]
    · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hvget; cases hvget
    · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at hvget; cases hvget
    · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at hvget; cases hvget
  -- Assemble all 4 fields of EFG.Valid
  refine ⟨hT, ?_, ?_, ?_⟩
  · -- Node-level validity
    intro v
    set ns := G.nodes[v] with hns_def
    have hvget : G.nodes[v.1]? = some ns := by rw [hns_def]; exact List.getElem?_eq_getElem v.2
    rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
        ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
        ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hv_eq⟩ |
        ⟨j, hj, b, d, hd, hv_eq⟩
    · rw [h0, nfceHardGame_getElem?_zero] at hvget
      rw [← Option.some.inj hvget]
      simp only [nfceRootNode_eq]
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro e he
        simp only [List.mem_map, List.mem_range] at he
        obtain ⟨_, _, rfl⟩ := he
        positivity
      · simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
          List.length_range, nsmul_eq_mul]
        have hpos : ((2 * Φ.numRounds : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
    · rw [hv_eq, nfceHardGame_getElem?_A Φ hz] at hvget
      rw [← Option.some.inj hvget]
      exact ⟨by change 0 < Φ.numRounds + 2; omega, by simp⟩
    · rw [hv_eq, nfceHardGame_getElem?_C Φ hz b] at hvget
      rw [← Option.some.inj hvget]
      refine ⟨by simp, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.mem_map, List.mem_range] at he
        rcases he with rfl | ⟨_, _, rfl⟩ <;> positivity
      · simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
          List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
        have hpos : ((Φ.numRounds - z / 2 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp
        ring
    · rw [hv_eq, nfceHardGame_getElem?_F Φ hz b] at hvget
      rw [← Option.some.inj hvget]
      exact ⟨by change 1 < Φ.numRounds + 2; omega, by simp [hwf.2.1]⟩
    · rw [hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hvget
      rw [← Option.some.inj hvget]
      split_ifs <;> exact ⟨by change j + 2 < Φ.numRounds + 2; omega, by simp⟩
    · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hvget
      rw [← Option.some.inj hvget]
      split_ifs <;> simp [nfcePayZero_length, nfcePaySingle_length, G, nfceHardGame_numPlayers]
    · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at hvget
      rw [← Option.some.inj hvget]
      split_ifs <;> simp [nfcePayZero_length, nfcePaySingle_length, G, nfceHardGame_numPlayers]
    · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at hvget
      rw [← Option.some.inj hvget]
      interval_cases d
      · split_ifs <;> simp [nfcePayZero_length, nfcePaySingle_length, G, nfceHardGame_numPlayers]
      · split_ifs <;> simp [nfcePayZero_length, nfcePaySingle_length, G, nfceHardGame_numPlayers]
      · simp [nfcePayCheck_length, G, nfceHardGame_numPlayers]
  · -- Uniform arity within each information set (p, I)
    have har : ∀ (u : Fin G.nodes.length) (p I : ℕ) (e : List ℕ),
        G.nodes[u] = .decision p I e →
        e.length =
          if p = 0 then 2 else if p = 1 then m else if I = 2 * (p - 2) + 1 then 3 else 2 := by
      intro u p I e hu
      have huget : G.nodes[u.1]? = some (.decision p I e) := by
        rw [List.getElem?_eq_getElem u.2]; exact congrArg some hu
      rcases nfceHardGame_node_cases Φ u with h0 | ⟨z, hz, hu_eq⟩ |
          ⟨z, hz, b, hu_eq⟩ | ⟨z, hz, b, hu_eq⟩ | ⟨j, hj, z, hz, b, hu_eq⟩ |
          ⟨z, hz, b, k, hk, hu_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hu_eq⟩ |
          ⟨j, hj, b, d, hd, hu_eq⟩
      · rw [h0, nfceHardGame_getElem?_zero] at huget
        simp only [nfceRootNode_eq] at huget; cases huget
      · rw [hu_eq, nfceHardGame_getElem?_A Φ hz] at huget
        obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj (Option.some.inj huget)
        simp
      · rw [hu_eq, nfceHardGame_getElem?_C Φ hz b] at huget; cases huget
      · rw [hu_eq, nfceHardGame_getElem?_F Φ hz b] at huget
        obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj (Option.some.inj huget)
        simp; rfl
      · rw [hu_eq, nfceHardGame_getElem?_U Φ hj hz b] at huget
        split_ifs at huget with hzeq
        · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj (Option.some.inj huget)
          simp [hzeq]
        · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj (Option.some.inj huget)
          simp [hzeq]
      · rw [hu_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at huget; cases huget
      · rw [hu_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at huget; cases huget
      · rw [hu_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at huget; cases huget
    intro u v p I e₁ e₂ hu hv
    rw [har u p I e₁ hu, har v p I e₂ hv]
  · -- Perfect recall: every decision node has empty playerHistory
    intro u v p I e₁ e₂ hu hv
    rw [hhist_nil u p I e₁ hu, hhist_nil v p I e₂ hv]
/-- For every well-formed `PrenexDNF` formula `Φ`, `nfceHardInstance Φ` is valid. -/
theorem nfceHardInstance_valid {Φ : PrenexDNF} (hwf : Φ.WellFormed) :
    (nfceHardInstance Φ).Valid :=
  ⟨nfceHardGame_valid hwf, by simp [nfceHardInstance_eq, nfceHardGame_numPlayers]⟩
/-! ### Exact Parent, Root-Path, and Chance-Reach Formulas (`r:allreachable`) -/

/-- Structural helper `nfce_parent?_A` for `nfceHardGame`. -/
theorem nfce_parent?_A {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) :
    (nfceHardGame Φ).parent? (nfceANode z) = some (0, z) := by
  have hT := (nfceHardGame_valid hwf).1
  have h0 : 0 < (nfceHardGame Φ).nodes.length := by simp only [nfceHardGame_nodes]; simp
  have hr := nfceHardGame_getElem?_zero Φ
  rw [List.getElem?_eq_getElem h0] at hr
  have hr' := Option.some.inj hr
  have hz' : z < (nfceHardGame Φ).nodes[0].children.length := by
    simp [hr', nfceRootNode_eq, NodeSpec.children_chance,
      hz]
  have h := (nfceHardGame Φ).parent?_eq_of_child hT (u := ⟨0, h0⟩) (a := z) hz'
  have hch : (nfceHardGame Φ).nodes[0].children[z]'hz' = nfceANode z := by
    simp [hr', nfceRootNode_eq, NodeSpec.children_chance]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_parent?_C` for `nfceHardGame`. -/
theorem nfce_parent?_C {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) (b : Bool) :
    (nfceHardGame Φ).parent? (nfceCNode Φ.numRounds z b) = some (nfceANode z, b.toNat) := by
  have hT := (nfceHardGame_valid hwf).1
  have hu : nfceANode z < (nfceHardGame Φ).nodes.length :=
    nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).1 z hz
  have hA := nfceHardGame_getElem?_A Φ hz
  rw [List.getElem?_eq_getElem hu] at hA
  have hA' := Option.some.inj hA
  have hb : b.toNat < (nfceHardGame Φ).nodes[nfceANode z].children.length := by
    rw [hA']; cases b <;> simp [
      NodeSpec.children_decision]
  have h := (nfceHardGame Φ).parent?_eq_of_child hT (u := ⟨nfceANode z, hu⟩) (a := b.toNat) hb
  have hch : (nfceHardGame Φ).nodes[nfceANode z].children[b.toNat]'hb =
      nfceCNode Φ.numRounds z b := by
    cases b <;> simp [hA',
      NodeSpec.children_decision]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_parent?_F` for `nfceHardGame`. -/
theorem nfce_parent?_F {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) (b : Bool) :
    (nfceHardGame Φ).parent? (nfceFNode Φ.numRounds z b) =
      some (nfceCNode Φ.numRounds z b, 0) := by
  have hT := (nfceHardGame_valid hwf).1
  have hu : nfceCNode Φ.numRounds z b < (nfceHardGame Φ).nodes.length :=
    nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.1 z hz b
  have hC := nfceHardGame_getElem?_C Φ hz b
  rw [List.getElem?_eq_getElem hu] at hC
  have hC' := Option.some.inj hC
  have h0 : 0 < (nfceHardGame Φ).nodes[nfceCNode Φ.numRounds z b].children.length := by
    rw [hC']; simp [NodeSpec.children_chance]
  have h := (nfceHardGame Φ).parent?_eq_of_child hT
    (u := ⟨nfceCNode Φ.numRounds z b, hu⟩) (a := 0) h0
  have hch : (nfceHardGame Φ).nodes[nfceCNode Φ.numRounds z b].children[0]'h0 =
      nfceFNode Φ.numRounds z b := by
    simp [hC', NodeSpec.children_chance]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_parent?_U` for `nfceHardGame`. -/
theorem nfce_parent?_U {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j z : ℕ}
    (hj : j < Φ.numRounds) (hz : z ≤ 2 * j + 1) (b : Bool) :
    (nfceHardGame Φ).parent? (nfceUNode Φ.numRounds j z b) =
      some (nfceCNode Φ.numRounds z b, j - z / 2 + 1) := by
  have hT := (nfceHardGame_valid hwf).1
  have hz2n : z < 2 * Φ.numRounds := by omega
  have hu : nfceCNode Φ.numRounds z b < (nfceHardGame Φ).nodes.length :=
    nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.1 z hz2n b
  have hC := nfceHardGame_getElem?_C Φ hz2n b
  rw [List.getElem?_eq_getElem hu] at hC
  have hC' := Option.some.inj hC
  have ha : j - z / 2 + 1 < (nfceHardGame Φ).nodes[nfceCNode Φ.numRounds z b].children.length := by
    rw [hC']; simp [NodeSpec.children_chance
      ]; omega
  have h := (nfceHardGame Φ).parent?_eq_of_child hT
    (u := ⟨nfceCNode Φ.numRounds z b, hu⟩) (a := j - z / 2 + 1) ha
  have hch : (nfceHardGame Φ).nodes[nfceCNode Φ.numRounds z b].children[j - z / 2 + 1]'ha =
      nfceUNode Φ.numRounds j z b := by
    simp [hC', NodeSpec.children_chance,
      show z / 2 + (j - z / 2) = j by omega]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_parent?_FLeaf` for `nfceHardGame`. -/
theorem nfce_parent?_FLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z k : ℕ}
    (hz : z < 2 * Φ.numRounds) (b : Bool) (hk : k < Φ.terms.length) :
    (nfceHardGame Φ).parent? (nfceFLeaf Φ.numRounds Φ.terms.length z b k) =
      some (nfceFNode Φ.numRounds z b, k) := by
  have hT := (nfceHardGame_valid hwf).1
  have hu : nfceFNode Φ.numRounds z b < (nfceHardGame Φ).nodes.length :=
    nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.1 z hz b
  have hF := nfceHardGame_getElem?_F Φ hz b
  rw [List.getElem?_eq_getElem hu] at hF
  have hF' := Option.some.inj hF
  have hk' : k < (nfceHardGame Φ).nodes[nfceFNode Φ.numRounds z b].children.length := by
    rw [hF']; simp [NodeSpec.children_decision,
      hk]
  have h := (nfceHardGame Φ).parent?_eq_of_child hT
    (u := ⟨nfceFNode Φ.numRounds z b, hu⟩) (a := k) hk'
  have hch : (nfceHardGame Φ).nodes[nfceFNode Φ.numRounds z b].children[k]'hk' =
      nfceFLeaf Φ.numRounds Φ.terms.length z b k := by
    simp [hF', NodeSpec.children_decision]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_parent?_KLeaf` for `nfceHardGame`. -/
theorem nfce_parent?_KLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j z c : ℕ}
    (hj : j < Φ.numRounds) (hz : z < 2 * j + 1) (b : Bool) (hc : c < 2) :
    (nfceHardGame Φ).parent? (nfceKLeaf Φ.numRounds Φ.terms.length j z b c) =
      some (nfceUNode Φ.numRounds j z b, c) := by
  have hT := (nfceHardGame_valid hwf).1
  have hu : nfceUNode Φ.numRounds j z b < (nfceHardGame Φ).nodes.length :=
    nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.1 j hj z (by omega) b
  have hU := nfceHardGame_getElem?_U Φ hj (z := z) (by omega) b
  rw [List.getElem?_eq_getElem hu] at hU
  dsimp only at hU
  rw [ite_eq_right_iff.mpr (fun h => by omega)] at hU
  have hU' := Option.some.inj hU
  have hc' : c < (nfceHardGame Φ).nodes[nfceUNode Φ.numRounds j z b].children.length := by
    rw [hU']; simp [NodeSpec.children_decision,
      hc]
  have h := (nfceHardGame Φ).parent?_eq_of_child hT
    (u := ⟨nfceUNode Φ.numRounds j z b, hu⟩) (a := c) hc'
  have hch : (nfceHardGame Φ).nodes[nfceUNode Φ.numRounds j z b].children[c]'hc' =
      nfceKLeaf Φ.numRounds Φ.terms.length j z b c := by
    interval_cases c <;> simp [hU',
      NodeSpec.children_decision]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_parent?_UncLeaf` for `nfceHardGame`. -/
theorem nfce_parent?_UncLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j c : ℕ}
    (hj : j < Φ.numRounds) (b : Bool) (hc : c < 3) :
    (nfceHardGame Φ).parent? (nfceUncLeaf Φ.numRounds Φ.terms.length j b c) =
      some (nfceUNode Φ.numRounds j (2 * j + 1) b, c) := by
  have hT := (nfceHardGame_valid hwf).1
  have hu : nfceUNode Φ.numRounds j (2 * j + 1) b < (nfceHardGame Φ).nodes.length :=
    nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.1 j hj (2 * j + 1) le_rfl b
  have hU := nfceHardGame_getElem?_U Φ hj le_rfl b
  rw [List.getElem?_eq_getElem hu] at hU
  dsimp only at hU
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hU
  have hU' := Option.some.inj hU
  have hc' : c < (nfceHardGame Φ).nodes[nfceUNode Φ.numRounds j (2 * j + 1) b].children.length := by
    rw [hU']; simp [NodeSpec.children_decision,
      hc]
  have h := (nfceHardGame Φ).parent?_eq_of_child hT
    (u := ⟨nfceUNode Φ.numRounds j (2 * j + 1) b, hu⟩) (a := c) hc'
  have hch : (nfceHardGame Φ).nodes[nfceUNode Φ.numRounds j (2 * j + 1) b].children[c]'hc' =
      nfceUncLeaf Φ.numRounds Φ.terms.length j b c := by
    interval_cases c <;> simp [hU',
      NodeSpec.children_decision]
  simp only [Fin.getElem_fin, hch] at h; exact h
/-- Structural helper `nfce_chanceReach_A` for `nfceHardGame`. -/
theorem nfce_chanceReach_A {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) :
    (nfceHardGame Φ).chanceReach (nfceANode z) = 1 / ((2 * Φ.numRounds : ℕ) : ℚ) := by
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_A hwf hz),
    (nfceHardGame Φ).chanceReach_zero, nfceHardGame_getElem?_zero]
  simp only [nfceRootNode_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hz]), Option.getD_some,
    List.getElem_map, List.getElem_range]
  ring

/-- Structural helper `nfce_chanceReach_C` for `nfceHardGame`. -/
theorem nfce_chanceReach_C {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) (b : Bool) :
    (nfceHardGame Φ).chanceReach (nfceCNode Φ.numRounds z b) =
      1 / ((2 * Φ.numRounds : ℕ) : ℚ) := by
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_C hwf hz b),
    nfce_chanceReach_A hwf hz, nfceHardGame_getElem?_A Φ hz]
  ring

/-- Structural helper `nfce_chanceReach_F` for `nfceHardGame`. -/
theorem nfce_chanceReach_F {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) (b : Bool) :
    (nfceHardGame Φ).chanceReach (nfceFNode Φ.numRounds z b) =
      1 / (((2 * Φ.numRounds : ℕ) : ℚ) * ((Φ.numRounds - z / 2 + 1 : ℕ) : ℚ)) := by
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_F hwf hz b),
    nfce_chanceReach_C hwf hz b, nfceHardGame_getElem?_C Φ hz b]
  simp only [List.getD_cons_zero]
  ring

/-- Structural helper `nfce_chanceReach_U` for `nfceHardGame`. -/
theorem nfce_chanceReach_U {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j z : ℕ}
    (hj : j < Φ.numRounds) (hz : z ≤ 2 * j + 1) (b : Bool) :
    (nfceHardGame Φ).chanceReach (nfceUNode Φ.numRounds j z b) =
      1 / (((2 * Φ.numRounds : ℕ) : ℚ) * ((Φ.numRounds - z / 2 + 1 : ℕ) : ℚ)) := by
  have hz2n : z < 2 * Φ.numRounds := by omega
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_U hwf hj hz b),
    nfce_chanceReach_C hwf hz2n b, nfceHardGame_getElem?_C Φ hz2n b]
  dsimp only
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map,
    List.getElem_range]
  ring

/-- Structural helper `nfce_chanceReach_FLeaf` for `nfceHardGame`. -/
theorem nfce_chanceReach_FLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z k : ℕ}
    (hz : z < 2 * Φ.numRounds) (b : Bool) (hk : k < Φ.terms.length) :
    (nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z b k) =
      1 / (((2 * Φ.numRounds : ℕ) : ℚ) * ((Φ.numRounds - z / 2 + 1 : ℕ) : ℚ)) := by
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_FLeaf hwf hz b hk),
    nfce_chanceReach_F hwf hz b, nfceHardGame_getElem?_F Φ hz b]
  ring

/-- Structural helper `nfce_chanceReach_KLeaf` for `nfceHardGame`. -/
theorem nfce_chanceReach_KLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j z c : ℕ}
    (hj : j < Φ.numRounds) (hz : z < 2 * j + 1) (b : Bool) (hc : c < 2) :
    (nfceHardGame Φ).chanceReach (nfceKLeaf Φ.numRounds Φ.terms.length j z b c) =
      1 / (((2 * Φ.numRounds : ℕ) : ℚ) * ((Φ.numRounds - z / 2 + 1 : ℕ) : ℚ)) := by
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_KLeaf hwf hj hz b hc),
    nfce_chanceReach_U hwf hj (by omega) b, nfceHardGame_getElem?_U Φ hj (by omega) b]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega)]
  ring

/-- Structural helper `nfce_chanceReach_UncLeaf` for `nfceHardGame`. -/
theorem nfce_chanceReach_UncLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j c : ℕ}
    (hj : j < Φ.numRounds) (b : Bool) (hc : c < 3) :
    (nfceHardGame Φ).chanceReach (nfceUncLeaf Φ.numRounds Φ.terms.length j b c) =
      1 / (((2 * Φ.numRounds : ℕ) : ℚ) * ((Φ.numRounds - j + 1 : ℕ) : ℚ)) := by
  rw [(nfceHardGame Φ).chanceReach_of_parent (nfce_parent?_UncLeaf hwf hj b hc),
    nfce_chanceReach_U hwf hj le_rfl b, nfceHardGame_getElem?_U Φ hj le_rfl b]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), show (2 * j + 1) / 2 = j by omega]
  ring

/-- **Remark (`r:allreachable`)**: Every vertex `v` of `G_Φ` has chance reach probability at least
`1 / (2 * n * (n + 1))`. -/
theorem r_allreachable {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (v : Fin (nfceHardGame Φ).nodes.length) :
    (1 : ℚ) / (2 * (Φ.numRounds : ℚ) * ((Φ.numRounds : ℚ) + 1)) ≤
      (nfceHardGame Φ).chanceReach v.1 := by
  set n := Φ.numRounds
  have hn : 0 < n := hwf.1
  have h1 : (0 : ℚ) < 2 * (n : ℚ) * ((n : ℚ) + 1) := by positivity
  have hle_prod : ∀ k ≤ n + 1, 0 < k →
      (1 : ℚ) / (2 * (n : ℚ) * ((n : ℚ) + 1)) ≤ 1 / (((2 * n : ℕ) : ℚ) * (k : ℚ)) := by
    intro k hk hkpos
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    have hkn : (k : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast hk
    nlinarith [show (0 : ℚ) < (n : ℚ) by exact_mod_cast hn]
  have hle_one : (1 : ℚ) / (2 * (n : ℚ) * ((n : ℚ) + 1)) ≤ 1 := by
    rw [div_le_one h1]
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  have hle_2n : (1 : ℚ) / (2 * (n : ℚ) * ((n : ℚ) + 1)) ≤ 1 / ((2 * n : ℕ) : ℚ) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
      ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
      ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc, hv_eq⟩ |
      ⟨j, hj, b, c, hc, hv_eq⟩
  · rw [h0, (nfceHardGame Φ).chanceReach_zero]; exact hle_one
  · rw [hv_eq, nfce_chanceReach_A hwf hz]; exact hle_2n
  · rw [hv_eq, nfce_chanceReach_C hwf hz b]; exact hle_2n
  · rw [hv_eq, nfce_chanceReach_F hwf hz b]
    exact hle_prod (n - z / 2 + 1) (by omega) (by omega)
  · rw [hv_eq, nfce_chanceReach_U hwf hj hz b]
    exact hle_prod (n - z / 2 + 1) (by omega) (by omega)
  · rw [hv_eq, nfce_chanceReach_FLeaf hwf hz b hk]
    exact hle_prod (n - z / 2 + 1) (by omega) (by omega)
  · rw [hv_eq, nfce_chanceReach_KLeaf hwf hj hz b hc]
    exact hle_prod (n - z / 2 + 1) (by omega) (by omega)
  · rw [hv_eq, nfce_chanceReach_UncLeaf hwf hj b hc]
    exact hle_prod (n - j + 1) (by omega) (by omega)

/-! ### Good Strategy Profiles, `rem:getGoodProfile`, `prop:invalidprofile`, `cor:value1plan` -/

/-- The Boolean assignment `θ_σ : Fin (2 * n) → Bool` extracted from player `0`'s strategy in a
pure profile `s` of `nfceHardGame Φ`. -/
@[expose] def profileAssign (Φ : PrenexDNF) (s : (nfceHardGame Φ).PureProfile) :
    Fin (2 * Φ.numRounds) → Bool :=
  fun z => decide ((s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z.1, by
    rw [(nfceHardGame Φ).mem_infoSetsList_iff]
    have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).1 z.1 z.2
    exact ⟨⟨nfceANode z.1, hv⟩,
      [nfceCNode Φ.numRounds z.1 false, nfceCNode Φ.numRounds z.1 true], by
        have h := nfceHardGame_getElem?_A Φ z.2
        rw [List.getElem?_eq_getElem hv] at h
        exact Option.some.inj h⟩⟩).1 = 1)

/-- Structural helper `mem_infoSetsList_A` for `nfceHardGame`. -/
theorem mem_infoSetsList_A (Φ : PrenexDNF) {z : ℕ} (hz : z < 2 * Φ.numRounds) :
    z ∈ (nfceHardGame Φ).infoSetsList 0 := by
  rw [(nfceHardGame Φ).mem_infoSetsList_iff]
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).1 z hz
  exact ⟨⟨nfceANode z, hv⟩, [nfceCNode Φ.numRounds z false, nfceCNode Φ.numRounds z true], by
    have h := nfceHardGame_getElem?_A Φ hz
    rw [List.getElem?_eq_getElem hv] at h
    exact Option.some.inj h⟩

/-- Structural helper `mem_infoSetsList_F` for `nfceHardGame`. -/
theorem mem_infoSetsList_F {Φ : PrenexDNF} (hwf : Φ.WellFormed) :
    0 ∈ (nfceHardGame Φ).infoSetsList 1 := by
  rw [(nfceHardGame Φ).mem_infoSetsList_iff]
  have hz : 0 < 2 * Φ.numRounds := by have := hwf.1; omega
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.1 0 hz false
  exact ⟨⟨nfceFNode Φ.numRounds 0 false, hv⟩,
    (List.range Φ.terms.length).map fun k => nfceFLeaf Φ.numRounds Φ.terms.length 0 false k, by
      have h := nfceHardGame_getElem?_F Φ hz false
      rw [List.getElem?_eq_getElem hv] at h
      exact Option.some.inj h⟩

/-- Structural helper `mem_infoSetsList_U` for `nfceHardGame`. -/
theorem mem_infoSetsList_U (Φ : PrenexDNF) {j z : ℕ} (hj : j < Φ.numRounds)
    (hz : z ≤ 2 * j + 1) :
    z ∈ (nfceHardGame Φ).infoSetsList (j + 2) := by
  rw [(nfceHardGame Φ).mem_infoSetsList_iff]
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.1 j hj z hz false
  have h := nfceHardGame_getElem?_U Φ hj hz false
  rw [List.getElem?_eq_getElem hv] at h
  split_ifs at h with hzeq
  · exact ⟨⟨nfceUNode Φ.numRounds j z false, hv⟩, _, Option.some.inj h⟩
  · exact ⟨⟨nfceUNode Φ.numRounds j z false, hv⟩, _, Option.some.inj h⟩

/-- Structural helper `infoSetsList_A_lt` for `nfceHardGame`. -/
theorem infoSetsList_A_lt {Φ : PrenexDNF} {I : ℕ}
    (hI : I ∈ (nfceHardGame Φ).infoSetsList 0) : I < 2 * Φ.numRounds := by
  rw [(nfceHardGame Φ).mem_infoSetsList_iff] at hI
  obtain ⟨v, e, hv⟩ := hI
  have hvget : (nfceHardGame Φ).nodes[v.1]? = some (.decision 0 I e) := by
    rw [List.getElem?_eq_getElem v.2]; exact congrArg some hv
  rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
      ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
      ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hv_eq⟩ |
      ⟨j, hj, b, d, hd, hv_eq⟩
  · rw [h0, nfceHardGame_getElem?_zero] at hvget; simp only [nfceRootNode_eq] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_A Φ hz] at hvget
    obtain ⟨_, rfl, _⟩ := NodeSpec.decision.inj (Option.some.inj hvget); exact hz
  · rw [hv_eq, nfceHardGame_getElem?_C Φ hz b] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_F Φ hz b] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hvget
    split_ifs at hvget <;> cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at hvget; cases hvget
/-- Structural helper `infoSetsList_F_eq` for `nfceHardGame`. -/
theorem infoSetsList_F_eq {Φ : PrenexDNF} {I : ℕ}
    (hI : I ∈ (nfceHardGame Φ).infoSetsList 1) : I = 0 := by
  rw [(nfceHardGame Φ).mem_infoSetsList_iff] at hI
  obtain ⟨v, e, hv⟩ := hI
  have hvget : (nfceHardGame Φ).nodes[v.1]? = some (.decision 1 I e) := by
    rw [List.getElem?_eq_getElem v.2]; exact congrArg some hv
  rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
      ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
      ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, d, hd, hv_eq⟩ |
      ⟨j, hj, b, d, hd, hv_eq⟩
  · rw [h0, nfceHardGame_getElem?_zero] at hvget; simp only [nfceRootNode_eq] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_A Φ hz] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_C Φ hz b] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_F Φ hz b] at hvget
    exact (NodeSpec.decision.inj (Option.some.inj hvget)).2.1.symm
  · rw [hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hvget
    split_ifs at hvget <;> cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hd] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hd] at hvget; cases hvget
/-- Structural helper `infoSetsList_U_le` for `nfceHardGame`. -/
theorem infoSetsList_U_le {Φ : PrenexDNF} {j I : ℕ} (hj : j < Φ.numRounds)
    (hI : I ∈ (nfceHardGame Φ).infoSetsList (j + 2)) : I ≤ 2 * j + 1 := by
  rw [(nfceHardGame Φ).mem_infoSetsList_iff] at hI
  obtain ⟨v, e, hv⟩ := hI
  have hvget : (nfceHardGame Φ).nodes[v.1]? = some (.decision (j + 2) I e) := by
    rw [List.getElem?_eq_getElem v.2]; exact congrArg some hv
  rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
      ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j', hj', z, hz, b, hv_eq⟩ |
      ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j', hj', z, hz, b, d, hd, hv_eq⟩ |
      ⟨j', hj', b, d, hd, hv_eq⟩
  · rw [h0, nfceHardGame_getElem?_zero] at hvget; simp only [nfceRootNode_eq] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_A Φ hz] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_C Φ hz b] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_F Φ hz b] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_U Φ hj' hz b] at hvget
    split_ifs at hvget with hzeq
    · obtain ⟨hjEq, rfl, _⟩ := NodeSpec.decision.inj (Option.some.inj hvget)
      have : j' = j := by omega
      subst this; exact hz
    · obtain ⟨hjEq, rfl, _⟩ := NodeSpec.decision.inj (Option.some.inj hvget)
      have : j' = j := by omega
      subst this; exact hz
  · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj' hz b hd] at hvget; cases hvget
  · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj' b hd] at hvget; cases hvget
/-- Structural helper `nfce_arity_A` for `nfceHardGame`. -/
theorem nfce_arity_A {Φ : PrenexDNF} (hwf : Φ.WellFormed) {z : ℕ}
    (hz : z < 2 * Φ.numRounds) : (nfceHardGame Φ).arity 0 z = 2 := by
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).1 z hz
  have hA := nfceHardGame_getElem?_A Φ hz
  rw [List.getElem?_eq_getElem hv] at hA
  exact (nfceHardGame Φ).arity_eq_of_decision (nfceHardGame_valid hwf) (v := ⟨nfceANode z, hv⟩)
    (Option.some.inj hA)

/-- Structural helper `nfce_arity_F` for `nfceHardGame`. -/
theorem nfce_arity_F {Φ : PrenexDNF} (hwf : Φ.WellFormed) :
    (nfceHardGame Φ).arity 1 0 = Φ.terms.length := by
  have hz : 0 < 2 * Φ.numRounds := by have := hwf.1; omega
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.1 0 hz false
  have hF := nfceHardGame_getElem?_F Φ hz false
  rw [List.getElem?_eq_getElem hv] at hF
  rw [(nfceHardGame Φ).arity_eq_of_decision (nfceHardGame_valid hwf)
    (v := ⟨nfceFNode Φ.numRounds 0 false, hv⟩) (Option.some.inj hF)]
  simp

/-- Structural helper `nfce_arity_U_know` for `nfceHardGame`. -/
theorem nfce_arity_U_know {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j z : ℕ}
    (hj : j < Φ.numRounds) (hz : z < 2 * j + 1) : (nfceHardGame Φ).arity (j + 2) z = 2 := by
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.1 j hj z (by omega) false
  have hU := nfceHardGame_getElem?_U Φ hj (z := z) (by omega) false
  rw [List.getElem?_eq_getElem hv] at hU
  dsimp only at hU
  rw [ite_eq_right_iff.mpr (fun h => by omega)] at hU
  exact (nfceHardGame Φ).arity_eq_of_decision (nfceHardGame_valid hwf)
    (v := ⟨nfceUNode Φ.numRounds j z false, hv⟩) (Option.some.inj hU)

/-- Structural helper `nfce_arity_U_unc` for `nfceHardGame`. -/
theorem nfce_arity_U_unc {Φ : PrenexDNF} (hwf : Φ.WellFormed) {j : ℕ}
    (hj : j < Φ.numRounds) : (nfceHardGame Φ).arity (j + 2) (2 * j + 1) = 3 := by
  have hv := nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.1 j hj (2 * j + 1) le_rfl false
  have hU := nfceHardGame_getElem?_U Φ hj le_rfl false
  rw [List.getElem?_eq_getElem hv] at hU
  dsimp only at hU
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hU
  exact (nfceHardGame Φ).arity_eq_of_decision (nfceHardGame_valid hwf)
    (v := ⟨nfceUNode Φ.numRounds j (2 * j + 1) false, hv⟩) (Option.some.inj hU)

/-- Characterization of `profileAssign`. -/
theorem profileAssign_apply (Φ : PrenexDNF) (s : (nfceHardGame Φ).PureProfile)
    (z : Fin (2 * Φ.numRounds)) :
    profileAssign Φ s z =
      decide ((s ⟨0, by rw [nfceHardGame_numPlayers]; omega⟩
        ⟨z.1, mem_infoSetsList_A Φ z.2⟩).1 = 1) := rfl

end Papers.arxiv_2507_11509
