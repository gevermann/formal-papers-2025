module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_00434.AdversarialGame
public import Papers.arxiv_2502_00434.CliqueSystems

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SDNNF and d-SDNNF Lower Bounds on `F_{K_n, k}`

Formalization of the balanced vtree cut lemma, the rectangle-model characterization and size upper
bound on `F_{G, k}`, the `(n/k)^{\Omega(k)}` SDNNF / d-SDNNF size lower bound on `F_{K_n, k}`, and
the explicit complete d-SDNNF counterexample refuting the `2^{R_a(f)}` bound on `F_{K_{150}, 3}`
from Section 4.2 (`\label{section:lower_bounds}`) of Alexis de Colnet, Stefan Szeider, and
Tianwei Zhang, *Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`, lines 945–947, 1040–1101):

1. **Balanced vtree cuts (`\label{lemma:goodCut}`)**: `Vtree.exists_goodCut` and the sharpness
   theorem `Vtree.not_exists_goodCut_card_one` at `|Y| = 1`.
2. **Rectangle-model characterization and upper bound**: `cliqueSystemEval`, `cycNext`, `cycVar`,
   `orderedClique_range_eq_of_mem_rectangle` (`\label{lemma:models_of_rectanlge}`), and
   `card_filter_rectangle_le` (`\label{equation:upper_bound_rectangle}`).
3. **Calculus bound and main d-SDNNF lower bound**: `calculus_rectangle_ratio`
   (`\label{lemma:calculus}`), `adversarialCoverNum_cliqueSystem_ge`, and
   `cliqueSystem_dsdnnf_lower_bound` (`\label{theorem:lowerBound}`).
4. **Complete d-SDNNF model-DNF construction and `2^{R_a(f)}` counterexample**:
   `exists_completeDSDNNF_size_le_of_models` and `exists_completeDSDNNF_lt_two_pow_adversarial`.

## Main declarations

* `Papers.«arxiv-2502.00434».Vtree.exists_goodCut`,
  `Papers.«arxiv-2502.00434».Vtree.not_exists_goodCut_card_one`
* `Papers.«arxiv-2502.00434».cliqueSystemEval`, `Papers.«arxiv-2502.00434».cycNext`,
  `Papers.«arxiv-2502.00434».cycVar`
* `Papers.«arxiv-2502.00434».orderedClique_range_eq_of_mem_rectangle`,
  `Papers.«arxiv-2502.00434».card_filter_rectangle_le`
* `Papers.«arxiv-2502.00434».calculus_rectangle_ratio`,
  `Papers.«arxiv-2502.00434».adversarialCoverNum_cliqueSystem_ge`,
  `Papers.«arxiv-2502.00434».cliqueSystem_dsdnnf_lower_bound`
* `Papers.«arxiv-2502.00434».exists_completeDSDNNF_size_le_of_models`,
  `Papers.«arxiv-2502.00434».exists_completeDSDNNF_lt_two_pow_adversarial`

## Source correspondence

* `\label{lemma:goodCut}` — `Vtree.exists_goodCut`, `Vtree.not_exists_goodCut_card_one`.
* `\label{lemma:models_of_rectanlge}` — `orderedClique_range_eq_of_mem_rectangle`.
* `\label{equation:upper_bound_rectangle}` — `card_filter_rectangle_le`.
* `\label{lemma:calculus}` — `calculus_rectangle_ratio`.
* `\label{theorem:lowerBound}` — `cliqueSystem_dsdnnf_lower_bound`.
* `\label{theorem:adversarialLowerBound}` (counterexample) —
  `exists_completeDSDNNF_lt_two_pow_adversarial`.

## Formalization notes

* In `\label{theorem:adversarialLowerBound}` (`arXiv:2502.00434`, line 1041), the size lower
  bound for complete DNNFs is printed as `2^{R_a(f)}` rather than linear in `R_a(f)`. On
  `F_{K_{150}, 3}`, `R_a \ge 50` (`adversarialCoverNum_cliqueSystem_ge`), whereas compiling its
  `150 \cdot 149 \cdot 148` models over a right-linear vtree yields a complete d-SDNNF (hence
  complete DNNF) of size `< 2^{50} \le 2^{R_a}` (`exists_completeDSDNNF_lt_two_pow_adversarial`).
  Combining `adversarialCoverNum_cliqueSystem_ge` with the repaired bound
  `R_a(f) \le 3 |D| + 1` (`adversarialCoverNum_le_three_mul_numGates_add_one`) proves
  `\label{theorem:lowerBound}` unconditionally in Lean with standard axioms.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Balanced Vtree Cuts (`lemma:goodCut`) -/

section BalancedCut

private lemma posVars_subset_varSet_lb {V : Type*} (τ : Vtree V) (p : List Bool) :
    τ.posVars p ⊆ τ.varSet := by
  simpa [Vtree.posVars_nil] using τ.posVars_subset_of_prefix (List.nil_prefix : [] <+: p)

private lemma exists_goodCut_aux {V : Type*} (K : ℝ) (hK : 2 ≤ K) :
    ∀ (σ : Vtree V) (Y : Set V), σ.IsValid → Y.Finite → Y ⊆ σ.varSet →
      (2 : ℝ) * K / 3 < (Y.ncard : ℝ) →
      ∃ q ∈ σ.ValidPos,
        K / 3 ≤ ((σ.posVars q ∩ Y).ncard : ℝ) ∧
        ((σ.posVars q ∩ Y).ncard : ℝ) ≤ 2 * K / 3 := by
  intro σ
  induction σ with
  | leaf v =>
    intro Y _ _ hsub hgt
    have hle : Y ⊆ {v} := fun x hx ↦ by simpa [Vtree.varSet_def] using hsub hx
    have hcard : Y.ncard ≤ 1 :=
      (Set.ncard_le_ncard hle (Set.finite_singleton v)).trans_eq (Set.ncard_singleton v)
    have hle1 : (Y.ncard : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  | node l r ihl ihr =>
    intro Y hvalid hfin hsub hgt
    rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append] at hvalid
    have hlvalid : l.IsValid := by rw [Vtree.isValid_iff]; exact hvalid.1
    have hrvalid : r.IsValid := by rw [Vtree.isValid_iff]; exact hvalid.2.1
    have hdisj : Disjoint l.varSet r.varSet := Set.disjoint_left.mpr fun x hxl hxr ↦
      hvalid.2.2 x (Vtree.mem_varSet_iff.mp hxl) x (Vtree.mem_varSet_iff.mp hxr) rfl
    let Yl := l.varSet ∩ Y
    let Yr := r.varSet ∩ Y
    have hYl_fin : Yl.Finite := hfin.subset Set.inter_subset_right
    have hYr_fin : Yr.Finite := hfin.subset Set.inter_subset_right
    have hunion : Yl ∪ Yr = Y := by
      ext x; simp only [Set.mem_union, Yl, Yr, Set.mem_inter_iff, Vtree.mem_varSet_iff]
      refine ⟨by rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx, fun hx ↦ ?_⟩
      have hmem := hsub hx
      rw [Vtree.mem_varSet_iff, Vtree.vars_node, List.mem_append] at hmem
      exact hmem.elim (fun h ↦ .inl ⟨h, hx⟩) (fun h ↦ .inr ⟨h, hx⟩)
    have hsum : Y.ncard = Yl.ncard + Yr.ncard := by
      have h1 := Set.ncard_union_eq (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
        hYl_fin hYr_fin
      rwa [hunion] at h1
    have hsumR : (Y.ncard : ℝ) = (Yl.ncard : ℝ) + (Yr.ncard : ℝ) := by exact_mod_cast hsum
    have hbranch : K / 3 < (Yl.ncard : ℝ) ∨ K / 3 < (Yr.ncard : ℝ) := by
      by_contra hcon; push Not at hcon; linarith
    rcases hbranch with hlt | hlt
    · by_cases hle : (Yl.ncard : ℝ) ≤ 2 * K / 3
      · have hpos : (Vtree.node l r).posVars [false] = l.varSet := by
          rw [Vtree.posVars_def, Vtree.subtreeAt_node_false, Vtree.subtreeAt_nil]
        exact ⟨[false], by rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_node_false,
          Vtree.subtreeAt_nil]; rfl, by rw [hpos]; exact le_of_lt hlt, by rw [hpos]; exact hle⟩
      · push Not at hle
        obtain ⟨q, hqv, hlo, hhi⟩ := ihl Yl hlvalid hYl_fin Set.inter_subset_left hle
        have hpos : (Vtree.node l r).posVars (false :: q) ∩ Y = l.posVars q ∩ Yl := by
          rw [Vtree.posVars_def, Vtree.subtreeAt_node_false, ← Vtree.posVars_def]
          ext x
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, posVars_subset_varSet_lb l q h1, h2⟩,
            fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        exact ⟨false :: q, by rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_node_false]; exact
          (Vtree.mem_validPos_iff).mp hqv, hpos ▸ hlo, hpos ▸ hhi⟩
    · by_cases hle : (Yr.ncard : ℝ) ≤ 2 * K / 3
      · have hpos : (Vtree.node l r).posVars [true] = r.varSet := by
          rw [Vtree.posVars_def, Vtree.subtreeAt_node_true, Vtree.subtreeAt_nil]
        exact ⟨[true], by rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_node_true,
          Vtree.subtreeAt_nil]; rfl, by rw [hpos]; exact le_of_lt hlt, by rw [hpos]; exact hle⟩
      · push Not at hle
        obtain ⟨q, hqv, hlo, hhi⟩ := ihr Yr hrvalid hYr_fin Set.inter_subset_left hle
        have hpos : (Vtree.node l r).posVars (true :: q) ∩ Y = r.posVars q ∩ Yr := by
          rw [Vtree.posVars_def, Vtree.subtreeAt_node_true, ← Vtree.posVars_def]
          ext x
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, posVars_subset_varSet_lb r q h1, h2⟩,
            fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        exact ⟨true :: q, by rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_node_true]; exact
          (Vtree.mem_validPos_iff).mp hqv, hpos ▸ hlo, hpos ▸ hhi⟩

/-- For any valid vtree `τ` and finite subset `Y ⊆ τ.varSet` with `2 ≤ Y.ncard`, there exists a
valid vtree position `p` whose induced bipartition `(τ.posVars p, τ.varSet \ τ.posVars p)` splits
`Y` so that both parts have cardinality in `[Y.ncard / 3, 2 * Y.ncard / 3]`. -/
theorem Vtree.exists_goodCut {V : Type*} {τ : Vtree V} (hτ : τ.IsValid) {Y : Set V}
    (hYfin : Y.Finite) (hY : Y ⊆ τ.varSet) (hk : 2 ≤ Y.ncard) :
    ∃ p ∈ τ.ValidPos,
      let X₁ := τ.posVars p
      let X₂ := τ.varSet \ τ.posVars p
      (Y.ncard : ℝ) / 3 ≤ ((X₁ ∩ Y).ncard : ℝ) ∧
      ((X₁ ∩ Y).ncard : ℝ) ≤ 2 * (Y.ncard : ℝ) / 3 ∧
      (Y.ncard : ℝ) / 3 ≤ ((X₂ ∩ Y).ncard : ℝ) ∧
      ((X₂ ∩ Y).ncard : ℝ) ≤ 2 * (Y.ncard : ℝ) / 3 := by
  have hkR : (2 : ℝ) ≤ (Y.ncard : ℝ) := by exact_mod_cast hk
  obtain ⟨p, hp, hlo, hhi⟩ :=
    exists_goodCut_aux (Y.ncard : ℝ) hkR τ Y hτ hYfin hY (by linarith)
  have hdisj : Disjoint (τ.posVars p ∩ Y) ((τ.varSet \ τ.posVars p) ∩ Y) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1
  have hunion : (τ.posVars p ∩ Y) ∪ ((τ.varSet \ τ.posVars p) ∩ Y) = Y := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    refine ⟨by rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx, fun hx ↦ ?_⟩
    by_cases hpv : x ∈ τ.posVars p
    · exact .inl ⟨hpv, hx⟩
    · exact .inr ⟨⟨hY hx, hpv⟩, hx⟩
  have hsum : Y.ncard = (τ.posVars p ∩ Y).ncard + ((τ.varSet \ τ.posVars p) ∩ Y).ncard := by
    have h1 := Set.ncard_union_eq hdisj (hYfin.subset Set.inter_subset_right)
      (hYfin.subset Set.inter_subset_right)
    rwa [hunion] at h1
  have hsumR : (Y.ncard : ℝ) =
      ((τ.posVars p ∩ Y).ncard : ℝ) + (((τ.varSet \ τ.posVars p) ∩ Y).ncard : ℝ) := by
    exact_mod_cast hsum
  exact ⟨p, hp, hlo, hhi, by linarith, by linarith⟩

/-- Sharpness of `2 ≤ Y.ncard` in `Vtree.exists_goodCut`: when `Y.ncard = 1`, no vtree position `p`
can satisfy `(Y.ncard : ℝ) / 3 ≤ ((τ.posVars p ∩ Y).ncard : ℝ) ≤ 2 * (Y.ncard : ℝ) / 3`. -/
theorem Vtree.not_exists_goodCut_card_one {V : Type*} (τ : Vtree V) {Y : Set V}
    (hcard : Y.ncard = 1) :
    ¬ ∃ p ∈ τ.ValidPos,
      (Y.ncard : ℝ) / 3 ≤ ((τ.posVars p ∩ Y).ncard : ℝ) ∧
      ((τ.posVars p ∩ Y).ncard : ℝ) ≤ 2 * (Y.ncard : ℝ) / 3 := by
  rintro ⟨p, _, hlo, hhi⟩
  have hYfin : Y.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hle : (τ.posVars p ∩ Y).ncard ≤ 1 :=
    (Set.ncard_le_ncard Set.inter_subset_right hYfin).trans_eq hcard
  have hcases : (τ.posVars p ∩ Y).ncard = 0 ∨ (τ.posVars p ∩ Y).ncard = 1 := by omega
  rw [hcard] at hlo hhi
  rcases hcases with h0 | h1
  · rw [h0] at hlo; norm_num at hlo
  · rw [h1] at hhi; norm_num at hhi

end BalancedCut

/-! ### 2. Rectangle-Model Characterization and Upper Bound on `F_{G, k}` -/

section CliqueRectangles

/-- Boolean evaluation function of the clique constraint system `F_{G, k}`. -/
def cliqueSystemEval {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (α : CliqueVar G k → Bool) : Bool :=
  decide (∀ c : CliqueCon G k, (cliqueSystem G k).eval c α = true)

lemma cliqueSystemEval_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (α : CliqueVar G k → Bool) :
    cliqueSystemEval G k α =
      decide (∀ c : CliqueCon G k, (cliqueSystem G k).eval c α = true) := by rfl

@[simp, grind =]
lemma cliqueSystemEval_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {α : CliqueVar G k → Bool} :
    cliqueSystemEval G k α = true ↔ (cliqueSystem G k).satisfies α := by
  simp [cliqueSystemEval_def, ConstraintSystem.satisfies_iff]

/-- Cyclic successor `(i + 1) mod k` on `Fin k`. -/
def cycNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩

lemma cycNext_def {k : ℕ} (i : Fin k) :
    cycNext i = ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

/-- For `2 ≤ k`, `cycNext i` has no fixed points on `Fin k`. -/
theorem cycNext_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : i ≠ cycNext i := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [cycNext] at hval
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have : i.val + 1 = k := by have := i.isLt; omega
    rw [this, Nat.mod_self] at hval; omega

/-- Cyclic directed edge variable `x_i[S i, S ((i + 1) mod k)]` associated to slot `i` of an
ordered `k`-clique `S` (`2 ≤ k`). -/
def cycVar {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (S : OrderedClique G k) (i : Fin k) : CliqueVar G k :=
  ⟨i, S i, S (cycNext i), S.adj_of_ne (cycNext_ne hk i)⟩

lemma cycVar_def {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (S : OrderedClique G k) (i : Fin k) :
    cycVar hk S i = ⟨i, S i, S (cycNext i), S.adj_of_ne (cycNext_ne hk i)⟩ := by rfl

@[simp, grind =]
lemma cycVar_idx {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (S : OrderedClique G k) (i : Fin k) : (cycVar hk S i).idx = i := by rfl

@[simp, grind =]
lemma cycVar_fst {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (S : OrderedClique G k) (i : Fin k) : (cycVar hk S i).fst = S i := by rfl

@[simp, grind =]
lemma cycVar_snd {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (S : OrderedClique G k) (i : Fin k) : (cycVar hk S i).snd = S (cycNext i) := by rfl

/-- The map `i ↦ cycVar hk S i` is injective since its slot projection is the identity. -/
theorem cycVar_injective {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (S : OrderedClique G k) : Function.Injective (cycVar hk S) :=
  fun _ _ h ↦ congrArg CliqueVar.idx h

/-- If `r` is a sound rectangle for `F_{G, k}` (`2 ≤ k`) with respect to `(X₁, X₁ᶜ)` accepting both
`S.toAssignment` and `U.toAssignment`, and if `U` differs from `S` at some slot `i` with
`cycVar hk S i ∈ X₁` and also at some slot `j` with `cycVar hk S j ∉ X₁`, then `U` and `S` visit
the same set of vertices (`Set.range U = Set.range S`). -/
theorem orderedClique_range_eq_of_mem_rectangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    {X₁ : Set (CliqueVar G k)} {r : (CliqueVar G k → Bool) → Bool}
    (hr : IsRectangle X₁ X₁ᶜ r)
    (hsound : ∀ α, r α = true → (cliqueSystem G k).satisfies α)
    {S U : OrderedClique G k}
    (hrS : r S.toAssignment = true) (hrU : r U.toAssignment = true)
    {i j : Fin k}
    (hiX : cycVar hk S i ∈ X₁) (hjX : cycVar hk S j ∉ X₁)
    (hi_ne : U i ≠ S i) (hj_ne : U j ≠ S j) :
    Set.range U = Set.range S := by
  classical
  let β : CliqueVar G k → Bool := fun x ↦ if x ∈ X₁ then S.toAssignment x else U.toAssignment x
  let β' : CliqueVar G k → Bool := fun x ↦ if x ∈ X₁ then U.toAssignment x else S.toAssignment x
  obtain ⟨W, hW⟩ := (satisfies_cliqueSystem_iff β).mp (hsound β (hr.paste X₁ hrS hrU))
  obtain ⟨W', hW'⟩ := (satisfies_cliqueSystem_iff β').mp (hsound β' (hr.paste X₁ hrU hrS))
  have h1 : ∀ (h : Fin k) (hjh : j ≠ h),
      (⟨j, U j, U h, U.adj_of_ne hjh⟩ : CliqueVar G k) ∉ X₁ := by
    intro h hjh hmem
    have hu_true : β' ⟨j, U j, U h, U.adj_of_ne hjh⟩ = true := by
      simp only [β', hmem, ↓reduceIte]; exact U.toAssignment_edge_self hjh
    rw [hW', OrderedClique.toAssignment_eq_true_iff] at hu_true
    have hs_true : β' (cycVar hk S j) = true := by
      dsimp only [β']; split_ifs; exact S.toAssignment_edge_self (cycNext_ne hk j)
    rw [hW', OrderedClique.toAssignment_eq_true_iff] at hs_true
    exact hj_ne (hu_true.1.symm.trans hs_true.1)
  have h2 : ∀ (h : Fin k) (hih : i ≠ h),
      (⟨i, U i, U h, U.adj_of_ne hih⟩ : CliqueVar G k) ∈ X₁ := by
    intro h hih; by_contra hnot
    have hu_true : β ⟨i, U i, U h, U.adj_of_ne hih⟩ = true := by
      simp only [β, hnot, ↓reduceIte]; exact U.toAssignment_edge_self hih
    rw [hW, OrderedClique.toAssignment_eq_true_iff] at hu_true
    have hs_true : β (cycVar hk S i) = true := by
      dsimp only [β]; split_ifs; exact S.toAssignment_edge_self (cycNext_ne hk i)
    rw [hW, OrderedClique.toAssignment_eq_true_iff] at hs_true
    exact hi_ne (hu_true.1.symm.trans hs_true.1)
  have h3 : ∀ (h : Fin k) (hih : i ≠ h),
      (⟨i, S i, S h, S.adj_of_ne hih⟩ : CliqueVar G k) ∈ X₁ := by
    intro h hih; by_contra hnot
    have hs_true : β' ⟨i, S i, S h, S.adj_of_ne hih⟩ = true := by
      simp only [β', hnot, ↓reduceIte]; exact S.toAssignment_edge_self hih
    rw [hW', OrderedClique.toAssignment_eq_true_iff] at hs_true
    have hip : i ≠ cycNext i := cycNext_ne hk i
    have hu_true : β' ⟨i, U i, U (cycNext i), U.adj_of_ne hip⟩ = true := by
      simp only [β', h2 (cycNext i) hip, ↓reduceIte]; exact U.toAssignment_edge_self hip
    rw [hW', OrderedClique.toAssignment_eq_true_iff] at hu_true
    exact hi_ne (hu_true.1.symm.trans hs_true.1)
  have hU_sub_W : Set.range U ⊆ Set.range W := by
    rintro v ⟨h, rfl⟩
    by_cases hjh : j = h
    · subst hjh; have hjn : j ≠ cycNext j := cycNext_ne hk j
      have hmem : β ⟨j, U j, U (cycNext j), U.adj_of_ne hjn⟩ = true := by
        simp only [β, h1 (cycNext j) hjn, ↓reduceIte]; exact U.toAssignment_edge_self hjn
      rw [hW, OrderedClique.toAssignment_eq_true_iff] at hmem; exact ⟨j, hmem.1⟩
    · have hmem : β ⟨j, U j, U h, U.adj_of_ne hjh⟩ = true := by
        simp only [β, h1 h hjh, ↓reduceIte]; exact U.toAssignment_edge_self hjh
      rw [hW, OrderedClique.toAssignment_eq_true_iff] at hmem; exact hmem.2
  have hS_sub_W : Set.range S ⊆ Set.range W := by
    rintro v ⟨h, rfl⟩
    by_cases hih : i = h
    · subst hih; have hin : i ≠ cycNext i := cycNext_ne hk i
      have hmem : β ⟨i, S i, S (cycNext i), S.adj_of_ne hin⟩ = true := by
        simp only [β, h3 (cycNext i) hin, ↓reduceIte]; exact S.toAssignment_edge_self hin
      rw [hW, OrderedClique.toAssignment_eq_true_iff] at hmem; exact ⟨i, hmem.1⟩
    · have hmem : β ⟨i, S i, S h, S.adj_of_ne hih⟩ = true := by
        simp only [β, h3 h hih, ↓reduceIte]; exact S.toAssignment_edge_self hih
      rw [hW, OrderedClique.toAssignment_eq_true_iff] at hmem; exact hmem.2
  have hcard_range : ∀ T : OrderedClique G k, (Set.range T).ncard = k := fun T ↦ by
    rw [show Set.range T = ↑(Finset.univ.image T) by ext v; simp, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ T.injective, Finset.card_univ, Fintype.card_fin]
  have hU_eq_W : Set.range U = Set.range W :=
    Set.eq_of_subset_of_ncard_le hU_sub_W (by rw [hcard_range U, hcard_range W]) (Set.toFinite _)
  have hS_eq_W : Set.range S = Set.range W :=
    Set.eq_of_subset_of_ncard_le hS_sub_W (by rw [hcard_range S, hcard_range W]) (Set.toFinite _)
  exact hU_eq_W.trans hS_eq_W.symm

private lemma card_injective_fixing {n k : ℕ} (A : Finset (Fin k)) (S : Fin k ↪ Fin n) :
    (Finset.univ.filter fun U : Fin k ↪ Fin n ↦ ∀ i ∈ A, U i = S i).card =
      (n - A.card).descFactorial (k - A.card) := by
  classical
  let Ac : Finset (Fin k) := Finset.univ \ A
  let B : Finset (Fin n) := Finset.univ \ A.image S
  have hAc_card : Ac.card = k - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = n - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ S.injective]
  have hbij :
      (Finset.univ.filter fun U : Fin k ↪ Fin n ↦ ∀ i ∈ A, U i = S i).card =
        Fintype.card ({i : Fin k // i ∈ Ac} ↪ {v : Fin n // v ∈ B}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun U hU ↦ ⟨fun x ↦ ⟨U x.1, by
        have hfix := (Finset.mem_filter.mp hU).2
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
          not_and]
        intro i hi hSi
        have heq : i = x.1 := U.injective ((hfix i hi).trans hSi)
        exact (Finset.mem_sdiff.mp x.2).2 (heq ▸ hi)⟩,
        fun x y hxy ↦ Subtype.ext (U.injective (congrArg Subtype.val hxy))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun U₁ hU₁ U₂ hU₂ heq ↦ DFunLike.ext U₁ U₂ fun i ↦ by
        by_cases hi : i ∈ A
        · exact ((Finset.mem_filter.mp hU₁).2 i hi).trans ((Finset.mem_filter.mp hU₂).2 i hi).symm
        · have hiAc : i ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          exact congrArg (fun f : {i : Fin k // i ∈ Ac} ↪ {v : Fin n // v ∈ B} ↦
            (f ⟨i, hiAc⟩).1) heq)
      (fun g _ ↦ by
        let f : Fin k → Fin n := fun i ↦
          if hi : i ∈ A then S i else (g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ heq; dsimp only [f] at heq
          split_ifs at heq with h1 h2 h2
          · exact S.injective heq
          · exfalso
            have hgB := (g ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).2
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
              not_exists, not_and] at hgB
            exact hgB i₁ h1 heq
          · exfalso
            have hgB := (g ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).2
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
              not_exists, not_and] at hgB
            exact hgB i₂ h2 heq.symm
          · exact congrArg Subtype.val (g.injective (Subtype.ext heq))
        refine ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩, ?_⟩
        · simp [f, hi]
        · exact DFunLike.ext _ _ fun ⟨i, hi⟩ ↦ Subtype.ext (by
            have hnot : i ∉ A := (Finset.mem_sdiff.mp hi).2
            simp [f, hnot]))
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hB_card, hAc_card]

private lemma card_injective_same_range {n k : ℕ} (S : Fin k ↪ Fin n) :
    (Finset.univ.filter fun U : Fin k ↪ Fin n ↦ Set.range U = Set.range S).card = k.factorial := by
  classical
  have hmem_S : ∀ {U : Fin k ↪ Fin n}, Set.range U = Set.range S → ∀ i, ∃ j, S j = U i := by
    intro U hrange i
    have h : U i ∈ Set.range S := by rw [← hrange]; exact Set.mem_range_self i
    exact h
  have hbij :
      (Finset.univ.filter fun U : Fin k ↪ Fin n ↦ Set.range U = Set.range S).card =
        Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun U hU ↦
        let hrange := (Finset.mem_filter.mp hU).2
        let σfun : Fin k → Fin k := fun i ↦ Classical.choose (hmem_S hrange i)
        have hσ_spec : ∀ i, S (σfun i) = U i := fun i ↦ Classical.choose_spec (hmem_S hrange i)
        have hσ_inj : Function.Injective σfun := fun i₁ i₂ h ↦
          U.injective ((hσ_spec i₁).symm.trans ((congrArg S h).trans (hσ_spec i₂)))
        Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun U₁ hU₁ U₂ hU₂ heq ↦ DFunLike.ext U₁ U₂ fun i ↦ by
        have h1 : S (Classical.choose (hmem_S (Finset.mem_filter.mp hU₁).2 i)) = U₁ i :=
          Classical.choose_spec (hmem_S (Finset.mem_filter.mp hU₁).2 i)
        have h2 : S (Classical.choose (hmem_S (Finset.mem_filter.mp hU₂).2 i)) = U₂ i :=
          Classical.choose_spec (hmem_S (Finset.mem_filter.mp hU₂).2 i)
        have hval := congrArg (fun σ : Equiv.Perm (Fin k) ↦ σ i) heq
        exact h1.symm.trans ((congrArg S hval).trans h2))
      (fun σ _ ↦ by
        let U : Fin k ↪ Fin n := σ.toEmbedding.trans S
        have hrange : Set.range U = Set.range S := by
          ext v; exact ⟨fun ⟨i, hv⟩ ↦ ⟨σ i, hv⟩, fun ⟨j, hv⟩ ↦ ⟨σ.symm j, by simp [U, hv]⟩⟩
        refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange⟩,
          Equiv.ext fun i ↦ S.injective (Classical.choose_spec (hmem_S hrange i))⟩)
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

/-- For `G = K_n` and `2 ≤ k`, if `r` is a sound rectangle for `F_{K_n, k}` with respect to
`(X₁, X₁ᶜ)` accepting `S.toAssignment`, and `ℓ = (X₁ ∩ Set.range (cycVar hk S)).ncard`, then
`r` accepts at most `(n - ℓ).descFactorial (k - ℓ) + (n - (k - ℓ)).descFactorial ℓ + k!`
assignments. -/
theorem card_filter_rectangle_le {n k : ℕ} (hk : 2 ≤ k)
    {X₁ : Set (CliqueVar (SimpleGraph.completeGraph (Fin n)) k)}
    {r : (CliqueVar (SimpleGraph.completeGraph (Fin n)) k → Bool) → Bool}
    (hr : IsRectangle X₁ X₁ᶜ r)
    (hsound : ∀ α, r α = true →
      (cliqueSystem (SimpleGraph.completeGraph (Fin n)) k).satisfies α)
    (S : OrderedClique (SimpleGraph.completeGraph (Fin n)) k)
    (hrS : r S.toAssignment = true) :
    let ℓ := (X₁ ∩ Set.range (cycVar hk S)).ncard
    (Finset.univ.filter fun α ↦ r α = true).card ≤
      (n - ℓ).descFactorial (k - ℓ) + (n - (k - ℓ)).descFactorial ℓ + k.factorial := by
  classical
  let G := SimpleGraph.completeGraph (Fin n)
  let I₁ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ cycVar hk S i ∈ X₁
  let I₂ : Finset (Fin k) := Finset.univ \ I₁
  have hℓ_eq : (X₁ ∩ Set.range (cycVar hk S)).ncard = I₁.card := by
    have himg : X₁ ∩ Set.range (cycVar hk S) = ↑(I₁.image (cycVar hk S)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_range, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, I₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx, i, hi⟩ ↦ ⟨i, hi ▸ hx, hi⟩, fun ⟨i, hx, hi⟩ ↦ ⟨hi ▸ hx, i, hi⟩⟩
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ (cycVar_injective hk S)]
  have hI₂_card : I₂.card = k - I₁.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let S_emb : Fin k ↪ Fin n := ⟨S.toFun, S.injective⟩
  let toClique : (Fin k ↪ Fin n) → OrderedClique G k :=
    fun U ↦ ⟨U, U.injective, fun _ _ h ↦ U.injective.ne h⟩
  let R_emb : Finset (Fin k ↪ Fin n) :=
    Finset.univ.filter fun U : Fin k ↪ Fin n ↦ r (toClique U).toAssignment = true
  have hcard_R : (Finset.univ.filter fun α ↦ r α = true).card = R_emb.card := by
    refine (Finset.card_bij (fun U _ ↦ (toClique U).toAssignment)
      (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2⟩)
      (fun U₁ _ U₂ _ heq ↦ DFunLike.ext U₁ U₂ fun i ↦
        congrArg (fun C : OrderedClique G k ↦ C i) (OrderedClique.toAssignment_injective hk heq))
      fun α hα ↦ ?_).symm
    have hrα : r α = true := (Finset.mem_filter.mp hα).2
    obtain ⟨U, rfl⟩ := (satisfies_cliqueSystem_iff α).mp (hsound α hrα)
    exact ⟨⟨U.toFun, U.injective⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrα⟩, rfl⟩
  let A₁ := Finset.univ.filter fun U : Fin k ↪ Fin n ↦ ∀ i ∈ I₁, U i = S_emb i
  let A₂ := Finset.univ.filter fun U : Fin k ↪ Fin n ↦ ∀ i ∈ I₂, U i = S_emb i
  let A₃ := Finset.univ.filter fun U : Fin k ↪ Fin n ↦ Set.range U = Set.range S_emb
  have hsub : R_emb ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro U hU
    have hrU : r (toClique U).toAssignment = true := (Finset.mem_filter.mp hU).2
    by_cases h1 : ∀ i ∈ I₁, U i = S_emb i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · by_cases h2 : ∀ j ∈ I₂, U j = S_emb j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      · push Not at h1 h2
        obtain ⟨i, hiI₁, hi_ne⟩ := h1
        obtain ⟨j, hjI₂, hj_ne⟩ := h2
        have hiX : cycVar hk S i ∈ X₁ := (Finset.mem_filter.mp hiI₁).2
        have hjX : cycVar hk S j ∉ X₁ := fun hm ↦
          (Finset.mem_sdiff.mp hjI₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        have hrange := orderedClique_range_eq_of_mem_rectangle hk hr hsound hrS hrU hiX hjX
          hi_ne hj_ne
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange⟩)
  have h1 := card_injective_fixing I₁ S_emb
  have h2 := card_injective_fixing I₂ S_emb
  have h3 := card_injective_same_range S_emb
  have hk_sub : k - I₂.card = I₁.card := by
    have hle : I₁.card ≤ k := (Finset.card_le_univ _).trans (by simp)
    omega
  rw [hk_sub, hI₂_card] at h2
  dsimp only
  rw [hℓ_eq]
  calc
    (Finset.univ.filter fun α ↦ r α = true).card = R_emb.card := hcard_R
    _ ≤ (A₁ ∪ A₂ ∪ A₃).card := Finset.card_le_card hsub
    _ ≤ (A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
    _ ≤ A₁.card + A₂.card + A₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (n - I₁.card).descFactorial (k - I₁.card) +
        (n - (k - I₁.card)).descFactorial I₁.card + k.factorial := by rw [h1, h2, h3]

end CliqueRectangles

/-! ### 3. Calculus Ratio, Adversarial Lower Bound, and Main Theorem -/

section MainLowerBound

private lemma descFactorial_eq_mul_descFactorial {n a b : ℕ} (h : a ≤ b) :
    n.descFactorial b = n.descFactorial a * (n - a).descFactorial (b - a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_sub_cancel_left]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : n - (a + c) = n - a - c := by omega
    rw [hsub]
    exact Nat.mul_left_comm _ _ _

private lemma descFactorial_tail_mono {n k a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) (hkn : k ≤ n) :
    (n - b).descFactorial (k - b) ≤ (n - a).descFactorial (k - a) := by
  have h1 := descFactorial_eq_mul_descFactorial (n := n) (a := a) (b := k) (ha.trans hb)
  have h2 := descFactorial_eq_mul_descFactorial (n := n) (a := b) (b := k) hb
  have h3 := descFactorial_eq_mul_descFactorial (n := n) (a := a) (b := b) ha
  have hpos : 0 < n.descFactorial a := Nat.descFactorial_pos.mpr (by omega)
  have hba_pos : 1 ≤ (n - a).descFactorial (b - a) := Nat.descFactorial_pos.mpr (by omega)
  have hmul : n.descFactorial a * ((n - a).descFactorial (b - a) * (n - b).descFactorial (k - b)) =
      n.descFactorial a * (n - a).descFactorial (k - a) := by
    rw [← mul_assoc, ← h3, ← h2, h1]
  have heq : (n - a).descFactorial (b - a) * (n - b).descFactorial (k - b) =
      (n - a).descFactorial (k - a) := Nat.eq_of_mul_eq_mul_left hpos hmul
  rw [← heq]
  exact Nat.le_mul_of_pos_left _ hba_pos

private lemma choose_mono_of_two_mul_le {n m k : ℕ} (hmk : m ≤ k) (h2k : 2 * k ≤ n) :
    n.choose m ≤ n.choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc] at h2k ⊢
    refine (ih (by omega)).trans ?_
    have hstep := Nat.choose_succ_right_eq n (m + d)
    have hmul : n.choose (m + d) * (m + d + 1) ≤ n.choose (m + d + 1) * (m + d + 1) := by
      rw [hstep]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma pow_le_choose_mul_pow {n m : ℕ} (hm : m ≤ n) :
    n ^ m ≤ n.choose m * m ^ m := by
  have hdesc : ∀ j, n ^ j * m.descFactorial j ≤ n.descFactorial j * m ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have hfac : n * (m - j) ≤ (n - j) * m := by
        by_cases hmj : m ≤ j
        · have h0 : m - j = 0 := by omega
          simp [h0]
        · rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm j m]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hm) (n * m)
      calc (n ^ j * n) * ((m - j) * m.descFactorial j)
          = (n ^ j * m.descFactorial j) * (n * (m - j)) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ (n.descFactorial j * m ^ j) * ((n - j) * m) := Nat.mul_le_mul ih hfac
        _ = ((n - j) * n.descFactorial j) * (m ^ j * m) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hspec := hdesc m
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hspec
  have hmul : m.factorial * n ^ m ≤ m.factorial * (n.choose m * m ^ m) := by
    calc m.factorial * n ^ m = n ^ m * m.factorial := Nat.mul_comm _ _
      _ ≤ (m.factorial * n.choose m) * m ^ m := hspec
      _ = m.factorial * (n.choose m * m ^ m) := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos m)

private def balancedRectBound (n k : ℕ) : ℕ :=
  2 * (n - k / 3).descFactorial (k - k / 3) + k.factorial

private lemma rect_bound_le_balancedRectBound {n k ℓ : ℕ} (h2k : 2 * k ≤ n) (hℓk : ℓ ≤ k)
    (hlo : k / 3 ≤ ℓ) (hhi : k / 3 ≤ k - ℓ) :
    (n - ℓ).descFactorial (k - ℓ) + (n - (k - ℓ)).descFactorial ℓ + k.factorial ≤
      balancedRectBound n k := by
  have hkn : k ≤ n := by omega
  have h1 := descFactorial_tail_mono hlo hℓk hkn
  have h2 := descFactorial_tail_mono hhi (by omega : k - ℓ ≤ k) hkn
  have hsub : k - (k - ℓ) = ℓ := by omega
  rw [hsub] at h2
  dsimp only [balancedRectBound]
  omega

private lemma pow_mul_balancedRectBound_le {n k : ℕ} (h2k : 2 * k ≤ n) :
    (3 * n) ^ (k / 3) * balancedRectBound n k ≤ 3 * n.descFactorial k * k ^ (k / 3) := by
  let m := k / 3
  have hm_le_k : m ≤ k := Nat.div_le_self k 3
  have hkn : k ≤ n := by omega
  have h_term1 : n.choose m * (n - m).descFactorial (k - m) ≤ n.descFactorial k := by
    have hcm : n.choose m ≤ n.descFactorial m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
    exact (Nat.mul_le_mul_right _ hcm).trans_eq (descFactorial_eq_mul_descFactorial hm_le_k).symm
  have h_term2 : n.choose m * k.factorial ≤ n.descFactorial k := by
    have hck : n.choose m ≤ n.choose k := choose_mono_of_two_mul_le hm_le_k h2k
    calc n.choose m * k.factorial ≤ n.choose k * k.factorial := Nat.mul_le_mul_right _ hck
      _ = k.factorial * n.choose k := Nat.mul_comm _ _
      _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h_choose_B : n.choose m * balancedRectBound n k ≤ 3 * n.descFactorial k := by
    dsimp only [balancedRectBound]
    change n.choose m * (2 * (n - m).descFactorial (k - m) + k.factorial) ≤ 3 * n.descFactorial k
    rw [Nat.mul_add, Nat.mul_left_comm]
    omega
  have hpow1 : (3 * n) ^ m ≤ n.choose m * k ^ m := by
    calc (3 * n) ^ m = 3 ^ m * n ^ m := Nat.mul_pow 3 n m
      _ ≤ 3 ^ m * (n.choose m * m ^ m) :=
          Nat.mul_le_mul_left _ (pow_le_choose_mul_pow (hm_le_k.trans hkn))
      _ = n.choose m * (3 ^ m * m ^ m) := Nat.mul_left_comm _ _ _
      _ = n.choose m * (3 * m) ^ m := by rw [← Nat.mul_pow]
      _ ≤ n.choose m * k ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
  calc (3 * n) ^ m * balancedRectBound n k
      ≤ (n.choose m * k ^ m) * balancedRectBound n k := Nat.mul_le_mul_right _ hpow1
    _ = (n.choose m * balancedRectBound n k) * k ^ m := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ (3 * n.descFactorial k) * k ^ m := Nat.mul_le_mul_right _ h_choose_B

private lemma real_ratio_of_nat_mul_le {n k A B : ℕ} (hk : 3 ≤ k) (hB : 0 < B)
    (hnat : (3 * n) ^ (k / 3) * B ≤ 3 * A * k ^ (k / 3)) :
    (1 / 3 : ℝ) * (3 * (n : ℝ) / (k : ℝ)) ^ (k / 3) ≤ (A : ℝ) / (B : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ (k / 3) := pow_pos hk_pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hR : ((3 : ℝ) * (n : ℝ)) ^ (k / 3) * (B : ℝ) ≤
      3 * (A : ℝ) * (k : ℝ) ^ (k / 3) := by exact_mod_cast hnat
  rw [div_pow, le_div_iff₀ hB_pos]
  have hdiv : ((3 : ℝ) * (n : ℝ)) ^ (k / 3) / (k : ℝ) ^ (k / 3) * (B : ℝ) =
      (((3 : ℝ) * (n : ℝ)) ^ (k / 3) * (B : ℝ)) / (k : ℝ) ^ (k / 3) := div_mul_eq_mul_div _ _ _
  have h1 : (1 / 3 : ℝ) * (((3 : ℝ) * (n : ℝ)) ^ (k / 3) / (k : ℝ) ^ (k / 3)) * (B : ℝ) =
      (((3 : ℝ) * (n : ℝ)) ^ (k / 3) * (B : ℝ)) / (3 * (k : ℝ) ^ (k / 3)) := by
    rw [mul_assoc, hdiv, one_div, inv_mul_eq_div, div_div, mul_comm _ 3]
  rw [h1, div_le_iff₀ (mul_pos (by norm_num) hkpow_pos)]
  linarith

/-- **Rectangle-ratio calculus bound (`\label{lemma:calculus}`)**: for `3 ≤ k` and `2 * k ≤ n`, if
`r` is a sound rectangle for `F_{K_n, k}` with respect to `(X₁, X₁ᶜ)` accepting `S.toAssignment`
and the cut `(X₁, X₁ᶜ)` splits `Set.range (cycVar _ S)` within `[k / 3, 2 * k / 3]`, then
`(1 / 3) * (3 * n / k) ^ (k / 3) ≤ (n.descFactorial k : ℝ) / |r⁻¹(1)|`. -/
theorem calculus_rectangle_ratio {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {X₁ : Set (CliqueVar (SimpleGraph.completeGraph (Fin n)) k)}
    {r : (CliqueVar (SimpleGraph.completeGraph (Fin n)) k → Bool) → Bool}
    (hr : IsRectangle X₁ X₁ᶜ r)
    (hsound : ∀ α, r α = true →
      (cliqueSystem (SimpleGraph.completeGraph (Fin n)) k).satisfies α)
    (S : OrderedClique (SimpleGraph.completeGraph (Fin n)) k)
    (hrS : r S.toAssignment = true)
    (hlo : (k : ℝ) / 3 ≤ ((X₁ ∩ Set.range (cycVar (by omega : 2 ≤ k) S)).ncard : ℝ))
    (hhi : ((X₁ ∩ Set.range (cycVar (by omega : 2 ≤ k) S)).ncard : ℝ) ≤ 2 * (k : ℝ) / 3) :
    let rCard := (Finset.univ.filter fun α ↦ r α = true).card
    (1 / 3 : ℝ) * (3 * (n : ℝ) / (k : ℝ)) ^ (k / 3) ≤
      (n.descFactorial k : ℝ) / (rCard : ℝ) := by
  have hk2 : 2 ≤ k := by omega
  set ℓ := (X₁ ∩ Set.range (cycVar hk2 S)).ncard
  have hY_card : (Set.range (cycVar hk2 S)).ncard = k := by
    rw [show Set.range (cycVar hk2 S) = ↑(Finset.univ.image (cycVar hk2 S)) by ext x; simp,
      Set.ncard_coe_finset, Finset.card_image_of_injective _ (cycVar_injective hk2 S),
      Finset.card_univ, Fintype.card_fin]
  have hℓ_le_k : ℓ ≤ k :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq hY_card
  have h3ℓ : k ≤ 3 * ℓ := by
    have : (k : ℝ) ≤ 3 * (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have h3h : 3 * ℓ ≤ 2 * k := by
    have : 3 * (ℓ : ℝ) ≤ 2 * (k : ℝ) := by linarith
    exact_mod_cast this
  have hrCard_pos : 0 < (Finset.univ.filter fun α ↦ r α = true).card :=
    Finset.card_pos.mpr ⟨S.toAssignment, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrS⟩⟩
  have hrCard_le : (Finset.univ.filter fun α ↦ r α = true).card ≤ balancedRectBound n k :=
    (card_filter_rectangle_le hk2 hr hsound S hrS).trans
      (rect_bound_le_balancedRectBound h2k hℓ_le_k (by omega) (by omega))
  have hnat : (3 * n) ^ (k / 3) * (Finset.univ.filter fun α ↦ r α = true).card ≤
      3 * n.descFactorial k * k ^ (k / 3) :=
    (Nat.mul_le_mul_left _ hrCard_le).trans (pow_mul_balancedRectBound_le h2k)
  exact real_ratio_of_nat_mul_le hk hrCard_pos hnat

private lemma adversarialCoverNum_cliqueSystem_nat_ge {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n) :
    (3 * n) ^ (k / 3) ≤
      3 * adversarialCoverNum (cliqueSystemEval (SimpleGraph.completeGraph (Fin n)) k) *
        k ^ (k / 3) := by
  let G := SimpleGraph.completeGraph (Fin n)
  have hk2 : 2 ≤ k := by omega
  let _ : Nonempty (CliqueVar G k) :=
    ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [G]⟩⟩
  have hmod_le := card_models_le_adversarialCoverNum_mul (cliqueSystemEval G k)
    (balancedRectBound n k) fun α τ hα hτ ↦ by
      obtain ⟨S, rfl⟩ := (satisfies_cliqueSystem_iff α).mp (cliqueSystemEval_eq_true_iff.mp hα)
      let Y : Set (CliqueVar G k) := Set.range (cycVar hk2 S)
      have hY_card : Y.ncard = k := by
        rw [show Y = ↑(Finset.univ.image (cycVar hk2 S)) by ext x; simp [Y],
          Set.ncard_coe_finset, Finset.card_image_of_injective _ (cycVar_injective hk2 S),
          Finset.card_univ, Fintype.card_fin]
      have hY_sub : Y ⊆ τ.varSet := by
        rw [hτ.isOver_univ.2]; exact Set.subset_univ _
      obtain ⟨p, hp, hlo, hhi, _, _⟩ :=
        Vtree.exists_goodCut hτ.1 (Set.toFinite Y) hY_sub (by omega : 2 ≤ Y.ncard)
      rw [hY_card] at hlo hhi
      refine ⟨p, hp, fun r hrect hrS hrf ↦ ?_⟩
      have hsound : ∀ β, r β = true → (cliqueSystem G k).satisfies β :=
        fun β hβ ↦ cliqueSystemEval_eq_true_iff.mp (hrf β hβ)
      dsimp only [Y] at hlo hhi hY_card
      set ℓ := (τ.posVars p ∩ Set.range (cycVar hk2 S)).ncard
      have hℓ_le_k : ℓ ≤ k :=
        (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq hY_card
      have h3ℓ : k ≤ 3 * ℓ := by
        have : (k : ℝ) ≤ 3 * (ℓ : ℝ) := by linarith
        exact_mod_cast this
      have h3h : 3 * ℓ ≤ 2 * k := by
        have : 3 * (ℓ : ℝ) ≤ 2 * (k : ℝ) := by linarith
        exact_mod_cast this
      exact (card_filter_rectangle_le hk2 hrect hsound S hrS).trans
        (rect_bound_le_balancedRectBound h2k hℓ_le_k (by omega) (by omega))
  have hmodels_eq : (Finset.univ.filter fun α ↦ cliqueSystemEval G k α = true).card =
      n.descFactorial k := by
    have h1 := (cliqueSystem G k).modelCount_eq_card_filter
    have h2 := cliqueSystem_completeGraph_modelCount n hk2
    have hfilt : (Finset.univ.filter fun α ↦ cliqueSystemEval G k α = true) =
        Finset.univ.filter (fun α ↦ ∀ c : CliqueCon G k, (cliqueSystem G k).eval c α = true) :=
      Finset.filter_congr fun α _ ↦ by simp [cliqueSystemEval_def]
    rw [hfilt, ← h1, h2]
  rw [hmodels_eq] at hmod_le
  have hB_pos : 0 < balancedRectBound n k := by
    dsimp only [balancedRectBound]; have := Nat.factorial_pos k; omega
  have hmul : (3 * n) ^ (k / 3) * balancedRectBound n k ≤
      (3 * adversarialCoverNum (cliqueSystemEval G k) * k ^ (k / 3)) * balancedRectBound n k := by
    calc (3 * n) ^ (k / 3) * balancedRectBound n k
        ≤ 3 * n.descFactorial k * k ^ (k / 3) := pow_mul_balancedRectBound_le h2k
      _ ≤ 3 * (adversarialCoverNum (cliqueSystemEval G k) * balancedRectBound n k) * k ^ (k / 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hmod_le)
      _ = (3 * adversarialCoverNum (cliqueSystemEval G k) * k ^ (k / 3)) * balancedRectBound n k :=
          by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right hmul hB_pos

/-- Adversarial cover number lower bound on `F_{K_n, k}`: for `3 ≤ k` and `2 * k ≤ n`,
`(1 / 3) * (3 * n / k) ^ (k / 3) ≤ R_a(F_{K_n, k})`. -/
theorem adversarialCoverNum_cliqueSystem_ge {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n) :
    (1 / 3 : ℝ) * (3 * (n : ℝ) / (k : ℝ)) ^ (k / 3) ≤
      (adversarialCoverNum (cliqueSystemEval (SimpleGraph.completeGraph (Fin n)) k) : ℝ) := by
  have h := real_ratio_of_nat_mul_le hk Nat.zero_lt_one (by
    simpa only [Nat.mul_one] using adversarialCoverNum_cliqueSystem_nat_ge hk h2k)
  simpa using h

/-- **Main SDNNF and d-SDNNF lower bound (`\label{theorem:lowerBound}`)**: for every `3 ≤ k` and
`2 * k ≤ n`, the constraint system `F_{K_n, k}` has incidence treewidth at most `k`, every
constraint of `F_{K_n, k}` admits a complete OBDD of width at most `n * k + 2` under every variable
ordering, and every SDNNF (and in particular every d-SDNNF) circuit `D` computing `F_{K_n, k}` has
size satisfying `(1 / 3) * (3 * n / k) ^ (k / 3) ≤ 3 * |D| + 1`. -/
theorem cliqueSystem_dsdnnf_lower_bound {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n) :
    let G := SimpleGraph.completeGraph (Fin n)
    let F := cliqueSystem G k
    F.incidenceTreewidth ≤ k ∧
    (∀ (c : CliqueCon G k) {N : ℕ} (π : Fin N ≃ CliqueVar G k),
      HasCompleteOBDDWidthLe (F.eval c) π (n * k + 2)) ∧
    (∀ (D : NNFCircuit (CliqueVar G k)) (τ : Vtree (CliqueVar G k)),
      τ.IsValid → ∀ (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      D.IsStructuredBy τ lam → (∀ α, D.eval α = true ↔ F.satisfies α) →
      (1 / 3 : ℝ) * (3 * (n : ℝ) / (k : ℝ)) ^ (k / 3) ≤ 3 * (D.numGates : ℝ) + 1) := by
  refine ⟨incidenceTreewidth_cliqueSystem_le _ (by omega), ?_, ?_⟩
  · rintro (i | e) N π
    · simpa [Fintype.card_fin] using
        hasCompleteOBDDWidthLe_chiVertex (SimpleGraph.completeGraph (Fin n)) k i π
    · have hnk : 8 ≤ n * k := Nat.le_trans (by decide : 8 ≤ 6 * 3) (Nat.mul_le_mul (by omega) hk)
      exact (hasCompleteOBDDWidthLe_chiEdge (SimpleGraph.completeGraph (Fin n)) k e π).mono
        (by omega)
  · intro D τ hτ lam hstr heval_iff
    have heval : ∀ α, D.eval α = cliqueSystemEval (SimpleGraph.completeGraph (Fin n)) k α :=
      fun α ↦ Bool.eq_iff_iff.mpr ((heval_iff α).trans cliqueSystemEval_eq_true_iff.symm)
    have hub : adversarialCoverNum (cliqueSystemEval (SimpleGraph.completeGraph (Fin n)) k) ≤
        3 * D.numGates + 1 :=
      adversarialCoverNum_le_three_mul_numGates_add_one D τ hτ lam hstr heval
    have hubR : (adversarialCoverNum (cliqueSystemEval (SimpleGraph.completeGraph (Fin n)) k) : ℝ) ≤
        3 * (D.numGates : ℝ) + 1 := by exact_mod_cast hub
    exact (adversarialCoverNum_cliqueSystem_ge hk h2k).trans hubR

end MainLowerBound

/-! ### 4. Complete d-SDNNF Model-DNF Construction and `2^{R_a(f)}` Counterexample -/

section Counterexample

private def mapGateChild {V G₁ G₂ : Type*} (f : G₁ → G₂) : NNFGate V G₁ → NNFGate V G₂
  | .const b => .const b
  | .lit v pos => .lit v pos
  | .and g₁ g₂ => .and (f g₁) (f g₂)
  | .or g₁ g₂ => .or (f g₁) (f g₂)

private def prependLeftLit {V : Type*} (v : V) (b : Bool) (D : NNFCircuit V) : NNFCircuit V where
  numGates := D.numGates + 2
  gates i :=
    if hi : i.val < D.numGates then D.gates ⟨i.val, hi⟩
    else if hi2 : i.val = D.numGates then .lit v b
    else .and ⟨D.numGates, by omega⟩ ⟨D.output.val, by have := D.output.isLt; omega⟩
  output := ⟨D.numGates + 1, by omega⟩

private lemma prependLeftLit_evalGate_lt {V : Type*} (v : V) (b : Bool) (D : NNFCircuit V)
    (α : V → Bool) :
    ∀ (k : ℕ) (hk : k < D.numGates),
      (prependLeftLit v b D).evalGate α ⟨k, by dsimp [prependLeftLit]; omega⟩ =
        D.evalGate α ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hgate : (prependLeftLit v b D).gates ⟨k, by dsimp [prependLeftLit]; omega⟩ =
        D.gates ⟨k, hk⟩ := by simp [prependLeftLit, hk]
    cases hg : D.gates ⟨k, hk⟩ with
    | const c => rw [NNFCircuit.evalGate_const (hgate.trans hg), D.evalGate_const hg]
    | lit w p => rw [NNFCircuit.evalGate_lit (hgate.trans hg), D.evalGate_lit hg]
    | and g₁ g₂ =>
      rw [NNFCircuit.evalGate_and (hgate.trans hg), D.evalGate_and hg,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
    | or g₁ g₂ =>
      rw [NNFCircuit.evalGate_or (hgate.trans hg), D.evalGate_or hg,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]

private lemma exists_termCircuit :
    ∀ {V : Type*} (l : List V) (hl : l ≠ []) (μ : V → Bool),
      ∃ (D : NNFCircuit V)
        (lam : Fin D.numGates → {p : List Bool // p ∈ (Vtree.ofList l hl).ValidPos}),
        D.numGates = 2 * l.length - 1 ∧
        (lam D.output).1 = [] ∧
        D.IsCompleteStructuredBy (Vtree.ofList l hl) lam ∧
        D.IsDeterministic ∧
        (∀ α, D.eval α = decide (∀ w ∈ l, α w = μ w))
  | _, [], hl, _ => False.elim (hl rfl)
  | V, [v], _, μ => by
    let D : NNFCircuit V :=
      { numGates := 1, gates := fun _ ↦ .lit v (μ v), output := ⟨0, Nat.zero_lt_one⟩ }
    let lam : Fin D.numGates → {p : List Bool // p ∈ (Vtree.leaf v).ValidPos} :=
      fun _ ↦ ⟨[], (Vtree.leaf v).nil_mem_validPos⟩
    refine ⟨D, lam, rfl, rfl, ⟨fun g w b hg ↦ ?_, fun g _ _ hg ↦ (by cases hg),
      fun g _ _ hg ↦ (by cases hg)⟩, fun g _ _ hg ↦ (by cases hg), fun α ↦ ?_⟩
    · cases hg; rfl
    · rw [NNFCircuit.eval_def, D.evalGate_lit (v := v) (pos := μ v) rfl]
      simp only [List.mem_singleton, forall_eq]
      cases α v <;> cases μ v <;> rfl
  | V, v :: a :: rest, hl, μ => by
    have hcons : Vtree.ofList (v :: a :: rest) hl =
        .node (.leaf v) (Vtree.ofList (a :: rest) (List.cons_ne_nil a rest)) :=
      Vtree.ofList_cons_cons v a rest
    rw [hcons]
    obtain ⟨D₀, lam₀, hnum₀, hout₀, hcomp₀, hdet₀, hev₀⟩ :=
      exists_termCircuit (a :: rest) (List.cons_ne_nil a rest) μ
    let rTree := Vtree.ofList (a :: rest) (List.cons_ne_nil a rest)
    let τ : Vtree V := .node (.leaf v) rTree
    let D := prependLeftLit v (μ v) D₀
    let shiftR : {p : List Bool // p ∈ rTree.ValidPos} → {p : List Bool // p ∈ τ.ValidPos} :=
      fun p ↦ ⟨true :: p.1, by simpa [τ, Vtree.validPos_def] using p.2⟩
    let lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos} := fun i ↦
      if hi : i.val < D₀.numGates then shiftR (lam₀ ⟨i.val, hi⟩)
      else if _ : i.val = D₀.numGates then ⟨[false], by simp [τ, Vtree.validPos_def]⟩
      else ⟨[], τ.nil_mem_validPos⟩
    refine ⟨D, lam, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, fun α ↦ ?_⟩
    · dsimp [D, prependLeftLit]; rw [hnum₀]; simp only [List.length_cons]; omega
    · simp [D, prependLeftLit, lam]
    · intro g w b hg
      dsimp only [D, prependLeftLit] at hg
      by_cases h1 : g.val < D₀.numGates
      · simp only [h1, ↓reduceDIte] at hg
        simp only [lam, h1, ↓reduceDIte, shiftR]; exact hcomp₀.1 ⟨g.val, h1⟩ w b hg
      · simp only [h1, ↓reduceDIte] at hg
        by_cases h2 : g.val = D₀.numGates
        · simp only [h2, ↓reduceDIte] at hg; cases hg
          simp [lam, h2]
        · simp only [h2, ↓reduceDIte] at hg; cases hg
    · intro g g₁ g₂ hg
      dsimp only [D, prependLeftLit] at hg
      by_cases h1 : g.val < D₀.numGates
      · simp only [h1, ↓reduceDIte] at hg
        obtain ⟨e1, e2⟩ := hcomp₀.2.1 ⟨g.val, h1⟩ g₁ g₂ hg
        have hg1 : g₁.1 < D₀.numGates := Nat.lt_trans g₁.2 h1
        have hg2 : g₂.1 < D₀.numGates := Nat.lt_trans g₂.2 h1
        simp only [lam, h1, hg1, hg2, ↓reduceDIte]
        exact ⟨congrArg shiftR e1, congrArg shiftR e2⟩
      · simp only [h1, ↓reduceDIte] at hg
        by_cases h2 : g.val = D₀.numGates <;> simp only [h2, ↓reduceDIte] at hg <;> cases hg
    · intro g g₁ g₂ hg
      dsimp only [D, prependLeftLit] at hg
      by_cases h1 : g.val < D₀.numGates
      · simp only [h1, ↓reduceDIte] at hg
        obtain ⟨⟨l', r', hsub⟩, hdir⟩ := hcomp₀.2.2 ⟨g.val, h1⟩ g₁ g₂ hg
        have hg1 : g₁.1 < D₀.numGates := Nat.lt_trans g₁.2 h1
        have hg2 : g₂.1 < D₀.numGates := Nat.lt_trans g₂.2 h1
        simp only [lam, h1, hg1, hg2, ↓reduceDIte, shiftR]
        refine ⟨⟨l', r', hsub⟩, hdir.imp ?_ ?_⟩ <;>
          exact fun ⟨e1, e2⟩ ↦ ⟨by simp [e1], by simp [e2]⟩
      · simp only [h1, ↓reduceDIte] at hg
        by_cases h2 : g.val = D₀.numGates
        · simp only [h2, ↓reduceDIte] at hg; cases hg
        · simp only [h2, ↓reduceDIte] at hg; cases hg
          have hout_lt : D₀.output.val < D₀.numGates := D₀.output.isLt
          have hlam_g : (lam g).1 = [] := by simp [lam, h1, h2]
          have hlam_l : (lam ⟨D₀.numGates, by dsimp [D, prependLeftLit]; omega⟩).1 = [false] := by
            simp [lam]
          have hlam_r : (lam ⟨D₀.output.val, by dsimp [D, prependLeftLit]; omega⟩).1 = [true] := by
            simp [lam, hout_lt, shiftR, hout₀]
          rw [hlam_g]
          exact ⟨⟨.leaf v, rTree, rfl⟩, .inl ⟨hlam_l, hlam_r⟩⟩
    · intro g g₁ g₂ hg α ⟨e1, e2⟩
      dsimp only [D, prependLeftLit] at hg
      by_cases h1 : g.val < D₀.numGates
      · simp only [h1, ↓reduceDIte] at hg
        rw [prependLeftLit_evalGate_lt v (μ v) D₀ α g₁.1 (Nat.lt_trans g₁.2 h1)] at e1
        rw [prependLeftLit_evalGate_lt v (μ v) D₀ α g₂.1 (Nat.lt_trans g₂.2 h1)] at e2
        exact hdet₀ ⟨g.val, h1⟩ g₁ g₂ hg α ⟨e1, e2⟩
      · simp only [h1, ↓reduceDIte] at hg
        by_cases h2 : g.val = D₀.numGates <;> simp only [h2, ↓reduceDIte] at hg <;> cases hg
    · rw [NNFCircuit.eval_def]
      have hg_out : D.gates D.output =
          .and ⟨D₀.numGates, by dsimp [D, prependLeftLit]; omega⟩
            ⟨D₀.output.val, by dsimp [D, prependLeftLit]; have := D₀.output.isLt; omega⟩ := by
        simp [D, prependLeftLit]
      have hg_lit : D.gates ⟨D₀.numGates, by dsimp [D, prependLeftLit]; omega⟩ =
          .lit v (μ v) := by simp [D, prependLeftLit]
      rw [D.evalGate_and hg_out, D.evalGate_lit hg_lit,
        prependLeftLit_evalGate_lt v (μ v) D₀ α D₀.output.val D₀.output.isLt,
        ← D₀.eval_def, hev₀ α]
      simp only [List.mem_cons, forall_eq_or_imp]
      cases α v <;> cases μ v <;> simp

private def shiftGateRight {V : Type*} (K₁ : ℕ) {n : ℕ} (D₂ : NNFCircuit V)
    (j : Fin D₂.numGates) (hj : K₁ + j.val ≤ n) : NNFGate V (Fin n) :=
  mapGateChild (fun c ↦ ⟨K₁ + c.val, by have := c.isLt; omega⟩) (D₂.gates j)

private lemma shiftGateRight_congr {V : Type*} (K₁ : ℕ) {n : ℕ} (D₂ : NNFCircuit V)
    {j₁ j₂ : Fin D₂.numGates} (heq : j₁ = j₂)
    (hj₁ : K₁ + j₁.val ≤ n) (hj₂ : K₁ + j₂.val ≤ n) :
    shiftGateRight K₁ D₂ j₁ hj₁ = shiftGateRight K₁ D₂ j₂ hj₂ := by
  subst heq; rfl

private def orRootCircuit {V : Type*} (D₁ D₂ : NNFCircuit V) : NNFCircuit V where
  numGates := D₁.numGates + D₂.numGates + 1
  gates i :=
    if h1 : i.val < D₁.numGates then D₁.gates ⟨i.val, h1⟩
    else if h2 : i.val < D₁.numGates + D₂.numGates then
      shiftGateRight D₁.numGates D₂ ⟨i.val - D₁.numGates, by omega⟩ (by dsimp only; omega)
    else .or ⟨D₁.output.val, by have := D₁.output.isLt; omega⟩
      ⟨D₁.numGates + D₂.output.val, by have := D₂.output.isLt; omega⟩
  output := ⟨D₁.numGates + D₂.numGates, by omega⟩

private lemma orRootCircuit_evalGate_left {V : Type*} (D₁ D₂ : NNFCircuit V) (α : V → Bool) :
    ∀ (k : ℕ) (hk : k < D₁.numGates),
      (orRootCircuit D₁ D₂).evalGate α ⟨k, by dsimp [orRootCircuit]; omega⟩ =
        D₁.evalGate α ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hgate : (orRootCircuit D₁ D₂).gates ⟨k, by dsimp [orRootCircuit]; omega⟩ =
        D₁.gates ⟨k, hk⟩ := by simp [orRootCircuit, hk]
    cases hg : D₁.gates ⟨k, hk⟩ with
    | const c => rw [NNFCircuit.evalGate_const (hgate.trans hg), D₁.evalGate_const hg]
    | lit w p => rw [NNFCircuit.evalGate_lit (hgate.trans hg), D₁.evalGate_lit hg]
    | and g₁ g₂ =>
      rw [NNFCircuit.evalGate_and (hgate.trans hg), D₁.evalGate_and hg,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
    | or g₁ g₂ =>
      rw [NNFCircuit.evalGate_or (hgate.trans hg), D₁.evalGate_or hg,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]

private lemma orRootCircuit_evalGate_right {V : Type*} (D₁ D₂ : NNFCircuit V) (α : V → Bool) :
    ∀ (k : ℕ) (hk : k < D₂.numGates),
      (orRootCircuit D₁ D₂).evalGate α ⟨D₁.numGates + k, by dsimp [orRootCircuit]; omega⟩ =
        D₂.evalGate α ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hn1 : ¬ D₁.numGates + k < D₁.numGates := by omega
    have hlt2 : D₁.numGates + k < D₁.numGates + D₂.numGates := by omega
    have hgate : (orRootCircuit D₁ D₂).gates ⟨D₁.numGates + k, by dsimp [orRootCircuit]; omega⟩ =
        shiftGateRight D₁.numGates D₂ ⟨k, hk⟩ le_rfl := by
      dsimp only [orRootCircuit]
      simp only [hn1, hlt2, ↓reduceDIte]
      exact shiftGateRight_congr D₁.numGates D₂ (Fin.ext (Nat.add_sub_cancel_left _ _)) _ _
    rw [shiftGateRight] at hgate
    cases hg : D₂.gates ⟨k, hk⟩ with
    | const c =>
      rw [hg] at hgate; rw [NNFCircuit.evalGate_const hgate, D₂.evalGate_const hg]
    | lit w p =>
      rw [hg] at hgate; rw [NNFCircuit.evalGate_lit hgate, D₂.evalGate_lit hg]
    | and g₁ g₂ =>
      rw [hg] at hgate
      rw [NNFCircuit.evalGate_and hgate, D₂.evalGate_and hg,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
    | or g₁ g₂ =>
      rw [hg] at hgate
      rw [NNFCircuit.evalGate_or hgate, D₂.evalGate_or hg,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]

private lemma orRootCircuit_spec {V : Type*} {τ : Vtree V}
    {D₁ D₂ : NNFCircuit V}
    {lam₁ : Fin D₁.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    {lam₂ : Fin D₂.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hout₁ : (lam₁ D₁.output).1 = []) (hout₂ : (lam₂ D₂.output).1 = [])
    (hcomp₁ : D₁.IsCompleteStructuredBy τ lam₁) (hcomp₂ : D₂.IsCompleteStructuredBy τ lam₂)
    (hdet₁ : D₁.IsDeterministic) (hdet₂ : D₂.IsDeterministic)
    (hdisj_ev : ∀ α, ¬ (D₁.eval α = true ∧ D₂.eval α = true)) :
    ∃ lam : Fin (orRootCircuit D₁ D₂).numGates → {p : List Bool // p ∈ τ.ValidPos},
      (lam (orRootCircuit D₁ D₂).output).1 = [] ∧
      (orRootCircuit D₁ D₂).IsCompleteStructuredBy τ lam ∧
      (orRootCircuit D₁ D₂).IsDeterministic ∧
      (∀ α, (orRootCircuit D₁ D₂).eval α = (D₁.eval α || D₂.eval α)) := by
  let D := orRootCircuit D₁ D₂
  let lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos} := fun i ↦
    if h1 : i.val < D₁.numGates then lam₁ ⟨i.val, h1⟩
    else if h2 : i.val < D₁.numGates + D₂.numGates then lam₂ ⟨i.val - D₁.numGates, by omega⟩
    else ⟨[], τ.nil_mem_validPos⟩
  have hlam_r : ∀ (j : ℕ) (hj : j < D₂.numGates),
      lam ⟨D₁.numGates + j, by dsimp [D, orRootCircuit]; omega⟩ = lam₂ ⟨j, hj⟩ := fun j hj ↦ by
    have hn1 : ¬ D₁.numGates + j < D₁.numGates := by omega
    have hlt2 : D₁.numGates + j < D₁.numGates + D₂.numGates := by omega
    simp [lam, hn1, hlt2]
  refine ⟨lam, by simp [D, orRootCircuit, lam], ⟨?_, ?_, ?_⟩, ?_, fun α ↦ ?_⟩
  · intro g w b hg
    dsimp only [D, orRootCircuit] at hg
    by_cases h1 : g.val < D₁.numGates
    · simp only [h1, ↓reduceDIte] at hg
      simp only [lam, h1, ↓reduceDIte]; exact hcomp₁.1 ⟨g.val, h1⟩ w b hg
    · by_cases h2 : g.val < D₁.numGates + D₂.numGates
      · simp only [h1, h2, ↓reduceDIte, shiftGateRight] at hg
        simp only [lam, h1, h2, ↓reduceDIte]
        cases h2g : D₂.gates ⟨g.val - D₁.numGates, by omega⟩ <;> rw [h2g] at hg <;> cases hg
        exact hcomp₂.1 ⟨g.val - D₁.numGates, by omega⟩ w b h2g
      · simp only [h1, h2, ↓reduceDIte] at hg; cases hg
  · intro g g₁ g₂ hg
    dsimp only [D, orRootCircuit] at hg
    by_cases h1 : g.val < D₁.numGates
    · simp only [h1, ↓reduceDIte] at hg
      obtain ⟨e1, e2⟩ := hcomp₁.2.1 ⟨g.val, h1⟩ g₁ g₂ hg
      have hg1 : g₁.1 < D₁.numGates := Nat.lt_trans g₁.2 h1
      have hg2 : g₂.1 < D₁.numGates := Nat.lt_trans g₂.2 h1
      simp only [lam, h1, hg1, hg2, ↓reduceDIte]; exact ⟨e1, e2⟩
    · by_cases h2 : g.val < D₁.numGates + D₂.numGates
      · simp only [h1, h2, ↓reduceDIte, shiftGateRight] at hg
        cases h2g : D₂.gates ⟨g.val - D₁.numGates, by omega⟩ with
        | const _ => rw [h2g] at hg; cases hg
        | lit _ _ => rw [h2g] at hg; cases hg
        | and _ _ => rw [h2g] at hg; cases hg
        | or c₁ c₂ =>
          rw [h2g] at hg; cases hg
          obtain ⟨e1, e2⟩ := hcomp₂.2.1 ⟨g.val - D₁.numGates, by omega⟩ c₁ c₂ h2g
          have hc1 : c₁.1 < D₂.numGates := by have := c₁.isLt; omega
          have hc2 : c₂.1 < D₂.numGates := by have := c₂.isLt; omega
          simp only [lam, h1, h2, ↓reduceDIte]
          exact ⟨e1.trans (hlam_r c₁.1 hc1).symm, e2.trans (hlam_r c₂.1 hc2).symm⟩
      · simp only [h1, h2, ↓reduceDIte] at hg; cases hg
        have ho1 : D₁.output.val < D₁.numGates := D₁.output.isLt
        have ho2 : D₁.numGates + D₂.output.val < D₁.numGates + D₂.numGates := by
          have := D₂.output.isLt; omega
        have hn1 : ¬ D₁.numGates + D₂.output.val < D₁.numGates := by omega
        simp only [lam, h1, h2, ho1, hn1, ho2, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact ⟨Subtype.ext hout₁.symm, Subtype.ext hout₂.symm⟩
  · intro g g₁ g₂ hg
    dsimp only [D, orRootCircuit] at hg
    by_cases h1 : g.val < D₁.numGates
    · simp only [h1, ↓reduceDIte] at hg
      obtain ⟨hint, hdir⟩ := hcomp₁.2.2 ⟨g.val, h1⟩ g₁ g₂ hg
      have hg1 : g₁.1 < D₁.numGates := Nat.lt_trans g₁.2 h1
      have hg2 : g₂.1 < D₁.numGates := Nat.lt_trans g₂.2 h1
      simp only [lam, h1, hg1, hg2, ↓reduceDIte]; exact ⟨hint, hdir⟩
    · by_cases h2 : g.val < D₁.numGates + D₂.numGates
      · simp only [h1, h2, ↓reduceDIte, shiftGateRight] at hg
        cases h2g : D₂.gates ⟨g.val - D₁.numGates, by omega⟩ with
        | const _ => rw [h2g] at hg; cases hg
        | lit _ _ => rw [h2g] at hg; cases hg
        | or _ _ => rw [h2g] at hg; cases hg
        | and c₁ c₂ =>
          rw [h2g] at hg; cases hg
          obtain ⟨hint, hdir⟩ := hcomp₂.2.2 ⟨g.val - D₁.numGates, by omega⟩ c₁ c₂ h2g
          have hc1 : c₁.1 < D₂.numGates := by have := c₁.isLt; omega
          have hc2 : c₂.1 < D₂.numGates := by have := c₂.isLt; omega
          have hlam_g : lam g = lam₂ ⟨g.val - D₁.numGates, by omega⟩ := by simp [lam, h1, h2]
          rw [hlam_g]
          refine ⟨hint, hdir.imp ?_ ?_⟩ <;>
            exact fun ⟨e1, e2⟩ ↦ ⟨(congrArg Subtype.val (hlam_r c₁.1 hc1)).trans e1,
              (congrArg Subtype.val (hlam_r c₂.1 hc2)).trans e2⟩
      · simp only [h1, h2, ↓reduceDIte] at hg; cases hg
  · intro g g₁ g₂ hg α ⟨e1, e2⟩
    dsimp only [D, orRootCircuit] at hg
    by_cases h1 : g.val < D₁.numGates
    · simp only [h1, ↓reduceDIte] at hg
      rw [orRootCircuit_evalGate_left D₁ D₂ α g₁.1 (Nat.lt_trans g₁.2 h1)] at e1
      rw [orRootCircuit_evalGate_left D₁ D₂ α g₂.1 (Nat.lt_trans g₂.2 h1)] at e2
      exact hdet₁ ⟨g.val, h1⟩ g₁ g₂ hg α ⟨e1, e2⟩
    · by_cases h2 : g.val < D₁.numGates + D₂.numGates
      · simp only [h1, h2, ↓reduceDIte, shiftGateRight] at hg
        cases h2g : D₂.gates ⟨g.val - D₁.numGates, by omega⟩ with
        | const _ => rw [h2g] at hg; cases hg
        | lit _ _ => rw [h2g] at hg; cases hg
        | and _ _ => rw [h2g] at hg; cases hg
        | or c₁ c₂ =>
          rw [h2g] at hg; cases hg
          have hc1 : c₁.1 < D₂.numGates := by have := c₁.isLt; omega
          have hc2 : c₂.1 < D₂.numGates := by have := c₂.isLt; omega
          rw [orRootCircuit_evalGate_right D₁ D₂ α c₁.1 hc1] at e1
          rw [orRootCircuit_evalGate_right D₁ D₂ α c₂.1 hc2] at e2
          exact hdet₂ ⟨g.val - D₁.numGates, by omega⟩ c₁ c₂ h2g α ⟨e1, e2⟩
      · simp only [h1, h2, ↓reduceDIte] at hg; cases hg
        rw [orRootCircuit_evalGate_left D₁ D₂ α D₁.output.val D₁.output.isLt,
          ← D₁.eval_def] at e1
        rw [orRootCircuit_evalGate_right D₁ D₂ α D₂.output.val D₂.output.isLt,
          ← D₂.eval_def] at e2
        exact hdisj_ev α ⟨e1, e2⟩
  · rw [NNFCircuit.eval_def]
    have hg_out : D.gates D.output =
        .or ⟨D₁.output.val, by dsimp [D, orRootCircuit]; have := D₁.output.isLt; omega⟩
          ⟨D₁.numGates + D₂.output.val,
            by dsimp [D, orRootCircuit]; have := D₂.output.isLt; omega⟩ := by
      simp [D, orRootCircuit]
    rw [D.evalGate_or hg_out,
      orRootCircuit_evalGate_left D₁ D₂ α D₁.output.val D₁.output.isLt,
      orRootCircuit_evalGate_right D₁ D₂ α D₂.output.val D₂.output.isLt,
      ← D₁.eval_def, ← D₂.eval_def]

private lemma exists_modelsList_circuit {V : Type*} [Fintype V]
    (l : List V) (hl : l ≠ []) (hl_all : ∀ v : V, v ∈ l) :
    ∀ (ms : List (V → Bool)), ms.Nodup →
      ∃ (D : NNFCircuit V)
        (lam : Fin D.numGates → {p : List Bool // p ∈ (Vtree.ofList l hl).ValidPos}),
        D.numGates ≤ 2 * l.length * ms.length + 1 ∧
        (lam D.output).1 = [] ∧
        D.IsCompleteStructuredBy (Vtree.ofList l hl) lam ∧
        D.IsDeterministic ∧
        (∀ α, D.eval α = decide (α ∈ ms))
  | [], _ => by
    let τ := Vtree.ofList l hl
    let D : NNFCircuit V :=
      { numGates := 1, gates := fun _ ↦ .const false, output := ⟨0, Nat.zero_lt_one⟩ }
    refine ⟨D, fun _ ↦ ⟨[], τ.nil_mem_validPos⟩, by simp [D], rfl,
      ⟨fun _ _ _ hg ↦ (by cases hg), fun _ _ _ hg ↦ (by cases hg),
        fun _ _ _ hg ↦ (by cases hg)⟩, fun _ _ _ hg ↦ (by cases hg), fun α ↦ ?_⟩
    rw [NNFCircuit.eval_def, D.evalGate_const (b := false) rfl]; simp
  | [μ], _ => by
    obtain ⟨D, lam, hnum, hout, hcomp, hdet, hev⟩ := exists_termCircuit l hl μ
    refine ⟨D, lam, by rw [hnum]; simp; omega, hout, hcomp, hdet, fun α ↦ ?_⟩
    rw [hev α]; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun h ↦ funext fun v ↦ h v (hl_all v), fun h w _ ↦ congrFun h w⟩
  | μ :: b :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨D₁, lam₁, hnum₁, hout₁, hcomp₁, hdet₁, hev₁⟩ := exists_termCircuit l hl μ
    obtain ⟨D₂, lam₂, hnum₂, hout₂, hcomp₂, hdet₂, hev₂⟩ :=
      exists_modelsList_circuit l hl hl_all (b :: rest) hnd.2
    have hev₁' : ∀ α, D₁.eval α = decide (α = μ) := fun α ↦ by
      rw [hev₁ α]; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h ↦ funext fun v ↦ h v (hl_all v), fun h w _ ↦ congrFun h w⟩
    have hdisj : ∀ α, ¬ (D₁.eval α = true ∧ D₂.eval α = true) := fun α ⟨e1, e2⟩ ↦ by
      rw [hev₁' α, decide_eq_true_eq] at e1
      rw [hev₂ α, decide_eq_true_eq] at e2
      exact hnd.1 (e1 ▸ e2)
    obtain ⟨lam, hout, hcomp, hdet, hev⟩ :=
      orRootCircuit_spec hout₁ hout₂ hcomp₁ hcomp₂ hdet₁ hdet₂ hdisj
    have hlen_pos : 1 ≤ l.length := List.length_pos_of_ne_nil hl
    have hsize : (orRootCircuit D₁ D₂).numGates ≤
        2 * l.length * (μ :: b :: rest).length + 1 := by
      dsimp only [orRootCircuit]
      rw [hnum₁]
      simp only [List.length_cons] at hnum₂ ⊢
      have : 2 * l.length * (rest.length + 1 + 1) =
          2 * l.length * (rest.length + 1) + 2 * l.length := by ring
      omega
    refine ⟨orRootCircuit D₁ D₂, lam, hsize, hout, hcomp, hdet, fun α ↦ ?_⟩
    rw [hev α, hev₁' α, hev₂ α]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]

/-- Every Boolean function `f : (V → Bool) → Bool` on a nonempty finite variable set `V` of
cardinality `N = Fintype.card V` with `M` models admits a complete d-SDNNF (hence complete d-DNNF
and complete DNNF) circuit over a full right-linear vtree with at most `2 * N * M + 1` gates. -/
theorem exists_completeDSDNNF_size_le_of_models {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (f : (V → Bool) → Bool) :
    let M := (Finset.univ.filter fun α : V → Bool ↦ f α = true).card
    ∃ (D : NNFCircuit V) (τ : Vtree V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      τ.IsFullOver ∧ τ.IsRightLinear ∧
      D.IsCompleteStructuredBy τ lam ∧ D.IsDSDNNF τ lam ∧ D.IsDDNNF ∧ D.IsDNNF ∧
      D.numGates ≤ 2 * Fintype.card V * M + 1 ∧
      (∀ α, D.eval α = f α) := by
  let l : List V := (Finset.univ : Finset V).toList
  have hl_len : l.length = Fintype.card V := by simp [l]
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (hl_len ▸ Fintype.card_pos)
  have hl_all : ∀ v : V, v ∈ l := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  let ms : List (V → Bool) := (Finset.univ.filter fun α : V → Bool ↦ f α = true).toList
  obtain ⟨D, lam, hsize, _, hcomp, hdet, hev⟩ :=
    exists_modelsList_circuit l hl_ne hl_all ms (Finset.nodup_toList _)
  let τ := Vtree.ofList l hl_ne
  have hfull : τ.IsFullOver :=
    ⟨Vtree.isValid_ofList hl_ne (Finset.nodup_toList _),
      fun v ↦ by rw [Vtree.vars_ofList]; exact hl_all v⟩
  have hds : D.IsDSDNNF τ lam := ⟨hcomp.isStructuredBy, hdet⟩
  refine ⟨D, τ, lam, hfull, Vtree.isRightLinear_ofList l hl_ne, hcomp, hds,
    hds.isDDNNF hfull.1, hcomp.isStructuredBy.isDNNF hfull.1, ?_, fun α ↦ ?_⟩
  · have hms_len : ms.length = (Finset.univ.filter fun α : V → Bool ↦ f α = true).card :=
      Finset.length_toList _
    rwa [hl_len, hms_len] at hsize
  · rw [hev α]
    apply Bool.eq_iff_iff.mpr
    simp [ms]

/-- **Counterexample refuting `2^{R_a(f)}` in `\label{theorem:adversarialLowerBound}`**: on the
genuine clique system `F_{K_{150}, 3}`, there exists a complete d-SDNNF (hence complete DNNF)
circuit `D` over a full vtree `τ` computing `F_{K_{150}, 3}` whose gate count is strictly smaller
than `2 ^ R_a(F_{K_{150}, 3})`. -/
theorem exists_completeDSDNNF_lt_two_pow_adversarial :
    let G := SimpleGraph.completeGraph (Fin 150)
    let f := cliqueSystemEval G 3
    ∃ (D : NNFCircuit (CliqueVar G 3)) (τ : Vtree (CliqueVar G 3))
      (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      τ.IsFullOver ∧ D.IsCompleteStructuredBy τ lam ∧ D.IsDSDNNF τ lam ∧ D.IsDNNF ∧
      (∀ α, D.eval α = f α) ∧
      D.numGates < 2 ^ adversarialCoverNum f := by
  let G := SimpleGraph.completeGraph (Fin 150)
  let f := cliqueSystemEval G 3
  let _ : Nonempty (CliqueVar G 3) := ⟨⟨0, 0, 1, by decide⟩⟩
  obtain ⟨D, τ, lam, hfull, _, hcomp, hds, _, hdnnf, hsize, hev⟩ :=
    exists_completeDSDNNF_size_le_of_models f
  have hN : Fintype.card (CliqueVar G 3) = 3 * (150 * 149) := CliqueVar.card_completeGraph 150 3
  have hM : (Finset.univ.filter fun α ↦ f α = true).card = (150 : ℕ).descFactorial 3 := by
    have h1 := (cliqueSystem G 3).modelCount_eq_card_filter
    have h2 := cliqueSystem_completeGraph_modelCount 150 (by decide : 2 ≤ 3)
    have hfilt : (Finset.univ.filter fun α ↦ f α = true) =
        Finset.univ.filter (fun α ↦ ∀ c : CliqueCon G 3, (cliqueSystem G 3).eval c α = true) :=
      Finset.filter_congr fun α _ ↦ by simp [f, cliqueSystemEval_def]
    rw [hfilt, ← h1, h2]
  have hdesc : (150 : ℕ).descFactorial 3 = 150 * 149 * 148 := by decide
  rw [hN, hM, hdesc] at hsize
  have hRa_nat :=
    adversarialCoverNum_cliqueSystem_nat_ge (n := 150) (k := 3) (by decide) (by decide)
  have hRa_50 : 50 ≤ adversarialCoverNum f := by
    change (3 * 150) ^ (3 / 3) ≤ 3 * adversarialCoverNum f * 3 ^ (3 / 3) at hRa_nat
    norm_num at hRa_nat; omega
  have hlt_50 : D.numGates < 2 ^ 50 := by
    have hnum : 2 * (3 * (150 * 149)) * (150 * 149 * 148) + 1 < 2 ^ 50 := by norm_num
    omega
  exact ⟨D, τ, lam, hfull, hcomp, hds, hdnnf, hev,
    hlt_50.trans_le (Nat.pow_le_pow_right (by decide) hRa_50)⟩

end Counterexample

end Papers.arxiv_2502_00434
