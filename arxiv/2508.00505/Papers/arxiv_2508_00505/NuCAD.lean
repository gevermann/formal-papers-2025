/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Erika Ábrahám, "A Variant
   of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination",
   arXiv:2508.00505, https://arxiv.org/abs/2508.00505. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00505.Splitting
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complete Non-uniform CAD Construction (Algorithm 5, Versions A and B)

This module formalizes Algorithm 5 (`nucad_full`, `main.tex:799-856`) in both variants:

- **Version B (`nucadFullOver`)**: parametric complete NuCAD construction over a base cell
  `B ⊆ C(P, s)` (`main.tex:801-856`, highlighted lines), returning `(P, T)` where `P` collects the
  single-cell projection and recursive base polynomials and `T : NuCADTree base top` represents a
  truth-invariant `IsNuCADAboveOver base h (box.boxSet B)` (upgrading to Definition 4.1
  `IsNuCADOver` whenever `IsLocallyCylindrical B`). Termination is proved unconditionally by
  well-founded recursion on `fiberCellCount T h s box`.
- **Version A (`nucadFullQF`)**: quantifier-free NuCAD of `ℝⁿ` (`main.tex:801-856`, underlined
  lines), obtained by specializing `nucadFullOver` at `base = 0` with `evalCell :=
  chooseEnclosingCell (.qf m)`, proving full Definition 3.1 `IsNuCAD Set.univ`, `RepresentsTruth`,
  and `trueSet = m.solutionSet`.
- **Formalization Note #3 (`not_isLocallyCylindrical_maxSignInvariantCell_exterior`)**: proves
  that `C({x₁² + x₂² - 1}, (0, 2))` is not locally cylindrical, justifying the `IsNuCADAboveOver`
  / `IsLocallyCylindrical B → IsNuCADOver` distinction for Algorithm 5 Version B (`main.tex:809`)
  and Definition 4.1 (`main.tex:971`).
-/

public section

namespace Papers.arxiv_2508_00505

open Set

/-! ### Helper lemmas on `SymbolicBox` and `NuCADTree` assembly -/

private theorem preimage_projPrefix_self {n : ℕ} (S : Set (Fin n → ℝ)) :
    projPrefix n le_rfl ⁻¹' S = S := by
  ext x
  simp

/-- Membership in `box.boxSet` depends on the base set only through `projPrefix base h r`. -/
theorem mem_boxSet_of_mem_base {base : ℕ} :
    ∀ {top : ℕ} (box : SymbolicBox base top) {B₁ B₂ : Set (Fin base → ℝ)}
      {r : Fin top → ℝ},
      r ∈ box.boxSet B₁ → projPrefix base box.le_top r ∈ B₂ → r ∈ box.boxSet B₂
  | _, .nil, _, _, _, _, hrB₂ => by simpa using hrB₂
  | _, .snoc init last, _, _, r, hr, hrB₂ => by
      rw [SymbolicBox.boxSet_snoc, mem_extSet_iff] at hr ⊢
      refine ⟨mem_boxSet_of_mem_base init hr.1 ?_, hr.2⟩
      simpa only [← projPrefix_eq_init, projPrefix_comp] using hrB₂

/-- Every point in `box.boxSet B` projects into `B`. -/
theorem boxSet_subset_preimage_projPrefix {base : ℕ} :
    ∀ {top : ℕ} (box : SymbolicBox base top) (B : Set (Fin base → ℝ)),
      box.boxSet B ⊆ projPrefix base box.le_top ⁻¹' B
  | _, .nil, B => by
      intro x hx
      simpa using hx
  | _, .snoc init last, B => by
      intro y hy
      rw [SymbolicBox.boxSet_snoc, mem_extSet_iff] at hy
      have h1 := boxSet_subset_preimage_projPrefix init B hy.1
      simpa only [mem_preimage, ← projPrefix_eq_init, projPrefix_comp] using h1

/-- Any `SymbolicBox base base` has `boxSet B = B`. -/
theorem boxSet_eq_of_eq {base m : ℕ} (h : base = m) (box : SymbolicBox base m)
    (B : Set (Fin base → ℝ)) :
    box.boxSet B = h ▸ B := by
  cases box with
  | nil => rw [SymbolicBox.boxSet_nil]
  | snoc init _ => exact (Nat.not_succ_le_self _ (h ▸ init.le_top)).elim

/-- The unbounded symbolic box `SymbolicBox.univ base top h` denotes `projPrefix base h ⁻¹' B`. -/
theorem boxSet_univ_eq_preimage {base : ℕ} (B : Set (Fin base → ℝ)) :
    ∀ (top : ℕ) (h : base ≤ top),
      (SymbolicBox.univ base top h).boxSet B = projPrefix base h ⁻¹' B
  | top, h => by
      by_cases hlt : base < top
      · cases top with
        | zero => omega
        | succ k =>
          have hle : base ≤ k := Nat.lt_succ_iff.mp hlt
          rw [SymbolicBox.univ_succ hle, SymbolicBox.boxSet_snoc,
            boxSet_univ_eq_preimage B k hle]
          ext y
          rw [mem_extSet_iff, mem_fiber_iff]
          simp [← projPrefix_eq_init, projPrefix_comp]
      · have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
        subst heq
        rw [SymbolicBox.univ_self, SymbolicBox.boxSet_nil]
        ext y
        simp

/-- Concatenation of two `NuCADBranches` lists at the same level. -/
def NuCADBranches.append {base top lvl : ℕ} :
    NuCADBranches base top lvl → NuCADBranches base top lvl → NuCADBranches base top lvl
  | .nil, b₂ => b₂
  | .cons I child rest, b₂ => .cons I child (rest.append b₂)

/-- Denotation of `b₁.append b₂` is the list concatenation of their denotations. -/
theorem NuCADBranches.denoteLabeledCells_append {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (hlt : lvl < top) (S : Set (Fin lvl → ℝ)) :
    ∀ (b₁ b₂ : NuCADBranches base top lvl),
      (b₁.append b₂).denoteLabeledCells B hlt S =
        b₁.denoteLabeledCells B hlt S ++ b₂.denoteLabeledCells B hlt S
  | .nil, _ => by simp [NuCADBranches.append]
  | .cons I child rest, b₂ => by
      simp only [NuCADBranches.append, NuCADBranches.denoteLabeledCells_cons,
        NuCADBranches.denoteLabeledCells_append B hlt S rest b₂, List.append_assoc]

/-- Auxiliary embedding of a `NuCADNode base top lvl` with `lvl = base < top` as a top-level
`NuCADNode base top top` (using `.refine` for `.branch`). -/
private def embedAtTopAux {base top : ℕ} :
    {lvl : ℕ} → lvl = base → base < top → NuCADNode base top lvl → NuCADNode base top top
  | _, _, _, .leaf b => .leaf b
  | _, heq, _, .branch hlt' ch => .refine (heq ▸ hlt') (heq ▸ ch)
  | _, heq, hlt, .refine _ _ => (Nat.ne_of_lt hlt heq.symm).elim

/-- Embed a `NuCADTree base top` (`base < top`) as a top-level refinement node attached at the end
of a symbolic-box path (Algorithm 5, line 852, `main.tex:852`). -/
def NuCADNode.embedAtTop {base top : ℕ} (hlt : base < top) (t : NuCADTree base top) :
    NuCADNode base top top :=
  embedAtTopAux rfl hlt t

private theorem embedAtTopAux_denoteLabeledCells {base top : ℕ} (B : Set (Fin base → ℝ))
    {S : Set (Fin top → ℝ)} (hlt : base < top) (hS : S ⊆ projPrefix base hlt.le ⁻¹' B) :
    ∀ {lvl : ℕ} (heq : lvl = base) (t : NuCADNode base top lvl),
      (embedAtTopAux heq hlt t).denoteLabeledCells B le_rfl S =
        (t.denoteLabeledCells B (heq ▸ hlt.le) (heq ▸ B)).map fun q ↦ (q.1 ∩ S, q.2)
  | _, heq, .leaf b => by
      subst heq
      simp only [embedAtTopAux, NuCADNode.denoteLabeledCells_leaf, List.map_cons, List.map_nil,
        preimage_projPrefix_self, inter_eq_right.2 hS]
  | _, heq, .branch hlt' ch => by
      subst heq
      simp only [embedAtTopAux, NuCADNode.denoteLabeledCells_branch,
        NuCADNode.denoteLabeledCells_refine]
  | _, heq, .refine _ _ => (Nat.ne_of_lt hlt heq.symm).elim

/-- Denotation of `t.embedAtTop hlt` over any `S ⊆ projPrefix base hlt.le ⁻¹' B` intersects every
labeled cell of `t` with `S`. -/
theorem NuCADNode.embedAtTop_denoteLabeledCells {base top : ℕ} (hlt : base < top)
    (B : Set (Fin base → ℝ)) {S : Set (Fin top → ℝ)}
    (hS : S ⊆ projPrefix base hlt.le ⁻¹' B) (t : NuCADTree base top) :
    (t.embedAtTop hlt).denoteLabeledCells B le_rfl S =
      (t.denoteLabeledCells B hlt.le B).map fun q ↦ (q.1 ∩ S, q.2) :=
  embedAtTopAux_denoteLabeledCells B hlt hS rfl t

/-- Wrap a node at level `m` (`base < m ≤ top`) along the path of symbolic intervals `box` to form
a single-path `NuCADBranches base top base` (Algorithm 5, lines 830 and 852). -/
def wrapPrefixBranches {base top : ℕ} :
    {m : ℕ} → (hm : m ≤ top) → (hlt : base < m) → SymbolicBox base m →
    NuCADNode base top m → NuCADBranches base top base
  | _, _, hlt, .nil, _ => (Nat.lt_irrefl _ hlt).elim
  | k + 1, hm, _, .snoc init last, node =>
      if hbk : base < k then
        wrapPrefixBranches (Nat.le_of_succ_le hm) hbk init
          (.branch hm (.cons last node .nil))
      else
        have heq : k = base := le_antisymm (Nat.le_of_not_lt hbk) init.le_top
        heq ▸ (NuCADBranches.cons (base := base) last node .nil)

/-- Evaluating `wrapPrefixBranches hm hlt box node` over `B` evaluates `node` over `box.boxSet B`.
-/
theorem wrapPrefixBranches_denoteLabeledCells {base top : ℕ} (B : Set (Fin base → ℝ)) :
    ∀ {m : ℕ} (hm : m ≤ top) (hlt : base < m) (box : SymbolicBox base m)
      (node : NuCADNode base top m),
      (wrapPrefixBranches hm hlt box node).denoteLabeledCells B (hlt.trans_le hm) B =
        node.denoteLabeledCells B hm (box.boxSet B)
  | _, _, hlt, .nil, _ => (Nat.lt_irrefl _ hlt).elim
  | k + 1, hm, _, .snoc init last, node => by
      unfold wrapPrefixBranches
      split_ifs with hbk
      · rw [wrapPrefixBranches_denoteLabeledCells B (Nat.le_of_succ_le hm) hbk init
          (.branch hm (.cons last node .nil))]
        simp only [NuCADNode.denoteLabeledCells_branch, NuCADBranches.denoteLabeledCells_cons,
          NuCADBranches.denoteLabeledCells_nil, List.append_nil, SymbolicBox.boxSet_snoc]
      · have heq : base = k := le_antisymm init.le_top (Nat.le_of_not_lt hbk)
        subst heq
        rw [SymbolicBox.boxSet_snoc, boxSet_eq_of_eq rfl init B]
        simp only [NuCADBranches.denoteLabeledCells_cons, NuCADBranches.denoteLabeledCells_nil,
          List.append_nil]

/-- Combine recursive Algorithm 5 calls across a list `L` of split subboxes, unioning their base
polynomial sets and inserting each path `q ↦ subTree_q` into a `NuCADBranches base top base`. -/
private noncomputable def foldSplitCalls {base top : ℕ} (hlt : base < top) :
    (L : List (SymbolicBox base top)) →
    ((q : SymbolicBox base top) → q ∈ L →
      Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base top) →
    Finset (MvPolynomial (Fin base) ℚ) × NuCADBranches base top base
  | [], _ => (∅, .nil)
  | q :: rest, f =>
      let res_q := f q List.mem_cons_self
      let res_r := foldSplitCalls hlt rest (fun q' hq' ↦ f q' (List.mem_cons_of_mem q hq'))
      (res_q.1 ∪ res_r.1,
       (wrapPrefixBranches le_rfl hlt q (res_q.2.embedAtTop hlt)).append res_r.2)

private theorem foldSplitCalls_polys_subset {base top : ℕ} (hlt : base < top) :
    ∀ (L : List (SymbolicBox base top))
      (f : (q : SymbolicBox base top) → q ∈ L →
        Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base top)
      (S : Finset (MvPolynomial (Fin base) ℚ)),
      (∀ q hq, (f q hq).1 ⊆ S) → (foldSplitCalls hlt L f).1 ⊆ S
  | [], _, _, _ => Finset.empty_subset _
  | q :: rest, f, S, hS => by
      unfold foldSplitCalls
      dsimp only
      exact Finset.union_subset (hS q List.mem_cons_self)
        (foldSplitCalls_polys_subset hlt rest _ S fun q' hq' ↦
          hS q' (List.mem_cons_of_mem q hq'))

private theorem subset_foldSplitCalls_polys {base top : ℕ} (hlt : base < top) :
    ∀ (L : List (SymbolicBox base top))
      (f : (q : SymbolicBox base top) → q ∈ L →
        Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base top)
      (q : SymbolicBox base top) (hq : q ∈ L),
      (f q hq).1 ⊆ (foldSplitCalls hlt L f).1
  | [], _, _, hq => by cases hq
  | q₀ :: rest, f, q, hq => by
      unfold foldSplitCalls
      dsimp only
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact Finset.subset_union_left
      · exact (subset_foldSplitCalls_polys hlt rest
          (fun q' h ↦ f q' (List.mem_cons_of_mem q₀ h)) q hq').trans Finset.subset_union_right

private theorem mem_foldSplitCalls_denoteLabeledCells_iff {base top : ℕ} (hlt : base < top)
    (B : Set (Fin base → ℝ)) :
    ∀ (L : List (SymbolicBox base top))
      (f : (q : SymbolicBox base top) → q ∈ L →
        Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base top),
      (∀ q hq C b, (C, b) ∈ (f q hq).2.denoteLabeledCells B hlt.le B → C ⊆ q.boxSet B) →
      ∀ C b,
        (C, b) ∈ (foldSplitCalls hlt L f).2.denoteLabeledCells B hlt B ↔
          ∃ q, ∃ hq : q ∈ L, (C, b) ∈ (f q hq).2.denoteLabeledCells B hlt.le B
  | [], _, _, C, b => by
      simp [foldSplitCalls]
  | q₀ :: rest, f, hsub, C, b => by
      unfold foldSplitCalls
      dsimp only
      rw [NuCADBranches.denoteLabeledCells_append,
        wrapPrefixBranches_denoteLabeledCells B le_rfl hlt q₀,
        NuCADNode.embedAtTop_denoteLabeledCells hlt B (boxSet_subset_preimage_projPrefix q₀ B),
        List.mem_append, List.mem_map]
      have hhead : (∃ a ∈ (f q₀ List.mem_cons_self).2.denoteLabeledCells B hlt.le B,
            (a.1 ∩ q₀.boxSet B, a.2) = (C, b)) ↔
          (C, b) ∈ (f q₀ List.mem_cons_self).2.denoteLabeledCells B hlt.le B := by
        constructor
        · rintro ⟨⟨C', b'⟩, hmem, hEq⟩
          have hC' : C' ⊆ q₀.boxSet B := hsub q₀ List.mem_cons_self C' b' hmem
          rw [inter_eq_left.2 hC'] at hEq
          exact hEq ▸ hmem
        · intro hmem
          have hC : C ⊆ q₀.boxSet B := hsub q₀ List.mem_cons_self C b hmem
          exact ⟨(C, b), hmem, by rw [inter_eq_left.2 hC]⟩
      rw [hhead, mem_foldSplitCalls_denoteLabeledCells_iff hlt B rest
        (fun q' h ↦ f q' (List.mem_cons_of_mem q₀ h))
        (fun q' h ↦ hsub q' (List.mem_cons_of_mem q₀ h)) C b]
      constructor
      · rintro (h1 | ⟨q, hq, h2⟩)
        · exact ⟨q₀, List.mem_cons_self, h1⟩
        · exact ⟨q, List.mem_cons_of_mem q₀ hq, h2⟩
      · rintro ⟨q, hq, hmem⟩
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact Or.inl hmem
        · exact Or.inr ⟨q, hq', hmem⟩

/-! ### Algorithm 5 Version B (`nucad_full` over a base cell) -/

/-- **Algorithm 5 Version B (`nucad_full`, `main.tex:799-856`)**: given a Collins-closed polynomial
tower `T : PolyTower top`, a sound cell-evaluation oracle `evalCell` producing polynomials inside
`T.polys top`, a base level `base ≤ top`, a base sample `s ∈ ℝ^{base}`, and a valid tower-adapted
symbolic box `box : SymbolicBox base top`, returns `(P_out, tree)` where `P_out ⊆ T.polys base`
characterizes the base cell around `s` and `tree : NuCADTree base top` represents a truth-invariant
NuCAD of `B × I_{base+1} × ⋯ × I_{top}` over any connected rational-semialgebraic
`B ⊆ C(P_out, s)` containing `s`. Terminates unconditionally by well-founded recursion on
`fiberCellCount T h s box`. -/
noncomputable def nucadFullOver {base top : ℕ} (T : PolyTower top)
    (evalCell : (Fin top → ℝ) → Finset (MvPolynomial (Fin top) ℚ) × Bool)
    (hEval_sub : ∀ r, (evalCell r).1 ⊆ T.polys top le_rfl)
    (h : base ≤ top) (s : Fin base → ℝ) (box : SymbolicBox base top)
    (hbox_adapt : box.AdaptedTo T le_rfl)
    (hbox_valid : box.ValidOver (towerCADCell T base h s)) :
    Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base top :=
  if hlt : base < top then
    let Es := towerCADCell T base h s
    have hEs_mem : Es ∈ towerCAD T base h := (towerCADCell_spec T base h s).1
    have hs_Es : s ∈ Es := (towerCADCell_spec T base h s).2
    have hEs_cell : IsCell Es := ((towerCAD_spec T base h).1 Es hEs_mem).1
    let r : Fin top → ℝ := Classical.choose (hbox_valid.exists_sample hs_Es)
    have hr_spec : r ∈ box.boxSet Es ∧ projPrefix base box.le_top r = s :=
      Classical.choose_spec (hbox_valid.exists_sample hs_Es)
    let evalRes := evalCell r
    let P_eval := evalRes.1
    let t := evalRes.2
    let cellRes := constructCellInBox box P_eval r
    let box' := cellRes.1
    let P_base := cellRes.2
    have hcell_adapt := constructCellInBox_adaptedTo T le_rfl box P_eval r hbox_adapt (hEval_sub r)
    have hEs_sub_base : Es ⊆ maxSignInvariantCell P_base (projPrefix base box.le_top r) :=
      hr_spec.2.symm ▸ towerCAD_subset_maxSignInvariantCell T base h hcell_adapt.2 hEs_mem hs_Es
    let Q := splitBox r box box'
    have hsplit := splitBox_spec box P_eval r hEs_cell
      (hr_spec.2.symm ▸ hs_Es) hbox_valid hr_spec.1 hEs_sub_base
    let recRes := foldSplitCalls hlt Q fun q hq ↦
      have hq_adapt : q.AdaptedTo T le_rfl :=
        splitBox_adaptedTo T le_rfl r box box' hbox_adapt hcell_adapt.1 q hq
      have hq_valid : q.ValidOver Es := (hsplit.1 q hq).1
      nucadFullOver T evalCell hEval_sub h s q hq_adapt hq_valid
    (P_base ∪ recRes.1,
     NuCADNode.branch hlt ((wrapPrefixBranches le_rfl hlt box' (.leaf t)).append recRes.2))
  else
    have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
    let evalRes := evalCell (heq ▸ s)
    (heq.symm ▸ evalRes.1, NuCADNode.leaf evalRes.2)
termination_by fiberCellCount T h s box
decreasing_by
  have hcell_spec := constructCellInBox_spec box P_eval r hEs_cell
    (hr_spec.2.symm ▸ hs_Es) hr_spec.1 hEs_sub_base
  exact fiberCellCount_lt_of_disjoint_sub T h s hcell_adapt.1 hcell_spec.1
    hcell_spec.2.1 (hsplit.1 q hq).2 ((List.pairwise_cons.1 hsplit.2.1).1 q hq).symm

/-- **Soundness and Completeness of Algorithm 5 Version B (`nucadFullOver_spec`)**:
for any `φ : PrenexFormula top` and any sound cell-evaluation oracle `evalCell` on `T`,
`(P_out, tree) := nucadFullOver T evalCell ...` satisfies:
1. `P_out ⊆ T.polys base h`;
2. For EVERY connected rational-semialgebraic base cell `B ⊆ maxSignInvariantCell P_out s`
   containing `s` with `box.ValidOver B`:
   - `IsNuCADAboveOver base h (box.boxSet B) (tree.denoteCells B h B)`, and
   - `tree.RepresentsTruth B h B φ`. -/
theorem nucadFullOver_spec {base top : ℕ} (T : PolyTower top) (φ : PrenexFormula top)
    (evalCell : (Fin top → ℝ) → Finset (MvPolynomial (Fin top) ℚ) × Bool)
    (hEval_sub : ∀ r, (evalCell r).1 ⊆ T.polys top le_rfl)
    (hEval_sound : ∀ r, ∀ y ∈ maxSignInvariantCell (evalCell r).1 r,
      (φ.eval y ↔ (evalCell r).2 = true))
    (h : base ≤ top) (s : Fin base → ℝ) (box : SymbolicBox base top)
    (hbox_adapt : box.AdaptedTo T le_rfl)
    (hbox_valid : box.ValidOver (towerCADCell T base h s)) :
    let res := nucadFullOver T evalCell hEval_sub h s box hbox_adapt hbox_valid
    res.1 ⊆ T.polys base h ∧
    ∀ (B : Set (Fin base → ℝ)),
      IsCell B → IsQSemialgebraic B → s ∈ B →
      B ⊆ maxSignInvariantCell res.1 s → box.ValidOver B →
      IsNuCADAboveOver base h (box.boxSet B) (res.2.denoteCells B h B) ∧
      res.2.RepresentsTruth B h B φ := by
  by_cases hlt : base < top
  · -- Recursive case `base < top`:
    dsimp only
    rw [nucadFullOver]
    simp only [hlt, ↓reduceDIte]
    set Es := towerCADCell T base h s
    have hEs_mem : Es ∈ towerCAD T base h := (towerCADCell_spec T base h s).1
    have hs_Es : s ∈ Es := (towerCADCell_spec T base h s).2
    have hEs_cell : IsCell Es := ((towerCAD_spec T base h).1 Es hEs_mem).1
    set r : Fin top → ℝ := Classical.choose (hbox_valid.exists_sample hs_Es)
    have hr_spec : r ∈ box.boxSet Es ∧ projPrefix base box.le_top r = s :=
      Classical.choose_spec (hbox_valid.exists_sample hs_Es)
    set evalRes := evalCell r
    set P_eval := evalRes.1
    set t := evalRes.2
    set cellRes := constructCellInBox box P_eval r
    set box' := cellRes.1
    set P_base := cellRes.2
    have hcell_adapt := constructCellInBox_adaptedTo T le_rfl box P_eval r hbox_adapt (hEval_sub r)
    have hEs_sub_base : Es ⊆ maxSignInvariantCell P_base (projPrefix base box.le_top r) :=
      hr_spec.2.symm ▸ towerCAD_subset_maxSignInvariantCell T base h hcell_adapt.2 hEs_mem hs_Es
    set Q := splitBox r box box'
    have hsplit_Es := splitBox_spec box P_eval r hEs_cell
      (hr_spec.2.symm ▸ hs_Es) hbox_valid hr_spec.1 hEs_sub_base
    let f : (q : SymbolicBox base top) → q ∈ Q →
        Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base top := fun q hq ↦
      have hq_adapt : q.AdaptedTo T le_rfl :=
        splitBox_adaptedTo T le_rfl r box box' hbox_adapt hcell_adapt.1 q hq
      have hq_valid : q.ValidOver Es := (hsplit_Es.1 q hq).1
      nucadFullOver T evalCell hEval_sub h s q hq_adapt hq_valid
    have hIH (q : SymbolicBox base top) (hq : q ∈ Q) :
        (f q hq).1 ⊆ T.polys base h ∧
        ∀ (B : Set (Fin base → ℝ)),
          IsCell B → IsQSemialgebraic B → s ∈ B →
          B ⊆ maxSignInvariantCell (f q hq).1 s → q.ValidOver B →
          IsNuCADAboveOver base h (q.boxSet B) ((f q hq).2.denoteCells B h B) ∧
          (f q hq).2.RepresentsTruth B h B φ := by
      have hq_adapt : q.AdaptedTo T le_rfl :=
        splitBox_adaptedTo T le_rfl r box box' hbox_adapt hcell_adapt.1 q hq
      have hq_valid : q.ValidOver Es := (hsplit_Es.1 q hq).1
      exact nucadFullOver_spec T φ evalCell hEval_sub hEval_sound h s q hq_adapt hq_valid
    set recRes := foldSplitCalls hlt Q f
    set tree : NuCADTree base top :=
      NuCADNode.branch hlt ((wrapPrefixBranches le_rfl hlt box' (.leaf t)).append recRes.2)
    have hP_out_sub : P_base ∪ recRes.1 ⊆ T.polys base h :=
      Finset.union_subset hcell_adapt.2
        (foldSplitCalls_polys_subset hlt Q f (T.polys base h) fun q hq ↦ (hIH q hq).1)
    refine ⟨hP_out_sub, fun B hBcell hBsemi hsB hBsub hbox_B ↦ ?_⟩
    have hBsub_base : B ⊆ maxSignInvariantCell P_base (projPrefix base box.le_top r) :=
      hr_spec.2.symm ▸ hBsub.trans (maxSignInvariantCell_mono Finset.subset_union_left s)
    have hr_box_B : r ∈ box.boxSet B :=
      mem_boxSet_of_mem_base box hr_spec.1 (hr_spec.2.symm ▸ hsB)
    have hcell_B := constructCellInBox_spec box P_eval r hBcell
      (hr_spec.2.symm ▸ hsB) hr_box_B hBsub_base
    have hsplit_B := splitBox_spec box P_eval r hBcell
      (hr_spec.2.symm ▸ hsB) hbox_B hr_box_B hBsub_base
    -- Apply IH to every `q ∈ Q` over `B`:
    have hq_IH (q : SymbolicBox base top) (hq : q ∈ Q) :
        IsNuCADAboveOver base h (q.boxSet B) ((f q hq).2.denoteCells B h B) ∧
        (f q hq).2.RepresentsTruth B h B φ := by
      have hBq : B ⊆ maxSignInvariantCell (f q hq).1 s :=
        hBsub.trans (maxSignInvariantCell_mono
          ((subset_foldSplitCalls_polys hlt Q f q hq).trans Finset.subset_union_right) s)
      exact (hIH q hq).2 B hBcell hBsemi hsB hBq (hsplit_B.1 q hq).1
    -- Every cell denoted by `(f q hq).2` is contained in `q.boxSet B`:
    have hq_sub (q : SymbolicBox base top) (hq : q ∈ Q) (C : Set (Fin top → ℝ)) (b : Bool)
        (hmem : (C, b) ∈ (f q hq).2.denoteLabeledCells B h B) : C ⊆ q.boxSet B := by
      have hdec := isDecompositionOf_iff.1
        (isNuCADAboveOver_iff.1 (hq_IH q hq).1).1.isDecompositionOf
      have hCmem : C ∈ (f q hq).2.denoteCells B h B :=
        (NuCADNode.mem_denoteCells_iff B h B _ C).2 ⟨b, hmem⟩
      exact hdec.2.2.2 ▸ subset_sUnion_of_mem hCmem
    -- Exact characterization of `tree.denoteLabeledCells B h B`:
    have htree_mem (C : Set (Fin top → ℝ)) (b : Bool) :
        (C, b) ∈ tree.denoteLabeledCells B h B ↔
          (C = box'.boxSet B ∧ b = t) ∨
          ∃ q, ∃ hq : q ∈ Q, (C, b) ∈ (f q hq).2.denoteLabeledCells B h B := by
      simp only [tree, recRes, NuCADNode.denoteLabeledCells_branch,
        NuCADBranches.denoteLabeledCells_append,
        wrapPrefixBranches_denoteLabeledCells B le_rfl hlt box' (.leaf t),
        NuCADNode.denoteLabeledCells_leaf, preimage_projPrefix_self, List.mem_append,
        List.mem_singleton, Prod.mk.injEq,
        mem_foldSplitCalls_denoteLabeledCells_iff hlt B Q f hq_sub C b]
    -- Part 2a: `IsNuCADAboveOver`:
    set M : Set (Set (Fin top → ℝ)) := {C | ∃ q ∈ box' :: Q, q.boxSet B = C}
    let sub : Set (Fin top → ℝ) → Set (Set (Fin top → ℝ)) := fun C ↦
      if C = box'.boxSet B then {box'.boxSet B}
      else ⋃ q ∈ {q | ∃ hq : q ∈ Q, q.boxSet B = C},
        ⋃ hq : q ∈ Q, (f q hq).2.denoteCells B h B
    -- Pairwise disjointness + nonemptiness implies `q ↦ q.boxSet B` is injective on `box' :: Q`:
    have hne_box' : (box'.boxSet B).Nonempty := hcell_B.2.2.2.2.1.nonempty
    have hbox'_ne_q (q : SymbolicBox base top) (hq : q ∈ Q) : q.boxSet B ≠ box'.boxSet B := by
      intro hEq
      have hdisj := (List.pairwise_cons.1 hsplit_B.2.1).1 q hq
      obtain ⟨y, hy⟩ := hne_box'
      exact disjoint_left.1 hdisj hy (hEq.symm ▸ hy)
    have hq_inj {q₁ q₂ : SymbolicBox base top} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q)
        (hEq : q₁.boxSet B = q₂.boxSet B) : q₁ = q₂ := by
      by_contra hne
      have hPwQ := (List.pairwise_cons.1 hsplit_B.2.1).2
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hq₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hq₂
      have hdisj : Disjoint (Q[i₁].boxSet B) (Q[i₂].boxSet B) := by
        rcases lt_or_gt_of_ne (fun h : i₁ = i₂ ↦ hne (by subst h; rfl)) with hlt' | hlt'
        · exact (List.pairwise_iff_getElem.1 hPwQ) i₁ i₂ hi₁ hi₂ hlt'
        · exact ((List.pairwise_iff_getElem.1 hPwQ) i₂ i₁ hi₂ hi₁ hlt').symm
      obtain ⟨y, hy⟩ := (hsplit_B.1 _ hq₁).1.props.1.nonempty
      exact disjoint_left.1 hdisj hy (hEq ▸ hy)
    have hsub_q (q : SymbolicBox base top) (hq : q ∈ Q) :
        sub (q.boxSet B) = (f q hq).2.denoteCells B h B := by
      simp only [sub, hbox'_ne_q q hq, ↓reduceIte]
      ext E
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨q', ⟨hq', hEq⟩, _, hE⟩
        have hqq' : q' = q := hq_inj hq' hq hEq
        subst hqq'
        exact hE
      · intro hE
        exact ⟨q, ⟨hq, rfl⟩, hq, hE⟩
    have hNuCAD : IsNuCADAbove base h (box.boxSet B) (tree.denoteCells B h B) := by
      refine IsNuCADAbove.refine M sub hsplit_B.2.2 ?_ ?_ ?_
      · rintro C ⟨q, hq, rfl⟩
        rcases List.mem_cons.1 hq with rfl | hqQ
        · exact ⟨isQSemialgebraic_boxSet hBsemi box', hcell_B.2.2.2.2.2.1⟩
        · exact ⟨isQSemialgebraic_boxSet hBsemi q, (hsplit_B.1 q hqQ).1.props.2.1⟩
      · rintro C ⟨q, hq, rfl⟩
        rcases List.mem_cons.1 hq with rfl | hqQ
        · simp only [sub, ↓reduceIte]
          exact IsNuCADAbove.single hcell_B.2.2.2.2.1 (isQSemialgebraic_boxSet hBsemi box')
            hcell_B.2.2.2.2.2.1
        · rw [hsub_q q hqQ]
          exact (isNuCADAboveOver_iff.1 (hq_IH q hqQ).1).1
      · ext E
        rw [NuCADNode.mem_denoteCells_iff]
        simp only [htree_mem, mem_iUnion₂]
        constructor
        · rintro ⟨b, ⟨rfl, rfl⟩ | ⟨q, hq, hmem⟩⟩
          · refine ⟨box'.boxSet B, ⟨box', List.mem_cons_self, rfl⟩, ?_⟩
            simp [sub]
          · refine ⟨q.boxSet B, ⟨q, List.mem_cons_of_mem box' hq, rfl⟩, ?_⟩
            rw [hsub_q q hq]
            exact (NuCADNode.mem_denoteCells_iff B h B _ E).2 ⟨b, hmem⟩
        · rintro ⟨C, ⟨q, hq, rfl⟩, hE⟩
          rcases List.mem_cons.1 hq with rfl | hqQ
          · simp only [sub, ↓reduceIte, mem_singleton_iff] at hE
            exact ⟨t, Or.inl ⟨hE, rfl⟩⟩
          · rw [hsub_q q hqQ, NuCADNode.mem_denoteCells_iff] at hE
            obtain ⟨b, hb⟩ := hE
            exact ⟨b, Or.inr ⟨q, hqQ, hb⟩⟩
    have hproj_box : projSet base h (box.boxSet B) = B := hbox_B.props.2.2
    refine ⟨isNuCADAboveOver_iff.2 ⟨hNuCAD, fun E hE ↦ ?_⟩, ?_⟩
    · rw [NuCADNode.mem_denoteCells_iff] at hE
      obtain ⟨b, hb⟩ := hE
      rcases (htree_mem E b).1 hb with ⟨rfl, _⟩ | ⟨q, hq, hmem⟩
      · rw [hcell_B.2.2.2.1, hproj_box]
      · have hE_in : E ∈ (f q hq).2.denoteCells B h B :=
          (NuCADNode.mem_denoteCells_iff B h B _ E).2 ⟨b, hmem⟩
        rw [(isNuCADAboveOver_iff.1 (hq_IH q hq).1).2 E hE_in,
          (hsplit_B.1 q hq).1.props.2.2, hproj_box]
    · refine (NuCADNode.representsTruth_iff B h B tree φ).2 fun E b hmem y hy ↦ ?_
      rcases (htree_mem E b).1 hmem with ⟨rfl, rfl⟩ | ⟨q, hq, hqmem⟩
      · exact hEval_sound r y (hcell_B.2.2.1 hy)
      · exact (NuCADNode.representsTruth_iff B h B (f q hq).2 φ).1 (hq_IH q hq).2 E b hqmem y hy
  · -- Base case `base = top`:
    have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
    subst heq
    dsimp only
    rw [nucadFullOver]
    simp only [hlt, ↓reduceDIte]
    refine ⟨hEval_sub s, fun B hBcell hBsemi hsB hBsub _ ↦ ?_⟩
    have hbox_eq : box.boxSet B = B := boxSet_eq_of_eq rfl box B
    rw [hbox_eq]
    have hcells : (NuCADNode.leaf (evalCell s).2 : NuCADTree base base).denoteCells B le_rfl B =
        {B} := by
      ext C
      rw [NuCADNode.mem_denoteCells_iff, NuCADNode.denoteLabeledCells_leaf,
        preimage_projPrefix_self]
      simp [eq_comm]
    refine ⟨isNuCADAboveOver_iff.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hcells]
      exact IsNuCADAbove.single hBcell hBsemi ((isLocallyCylindricalAbove_self B).2 trivial)
    · intro E hE
      rw [hcells, mem_singleton_iff] at hE
      rw [hE]
    · refine (NuCADNode.representsTruth_iff B le_rfl B _ φ).2 fun C b hmem y hy ↦ ?_
      simp only [NuCADNode.denoteLabeledCells_leaf, preimage_projPrefix_self,
        List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact hEval_sound s y (hBsub hy)
termination_by fiberCellCount T h s box
decreasing_by
  have hcell_spec_Es := constructCellInBox_spec box P_eval r hEs_cell
    (hr_spec.2.symm ▸ hs_Es) hr_spec.1 hEs_sub_base
  exact fiberCellCount_lt_of_disjoint_sub T h s hcell_adapt.1 hcell_spec_Es.1
    hcell_spec_Es.2.1 (hsplit_Es.1 q hq).2 ((List.pairwise_cons.1 hsplit_Es.2.1).1 q hq).symm

/-- **Upgrade of Algorithm 5 Version B to full Definition 4.1 `IsNuCADOver`**: whenever the chosen
base subcell `B ⊆ maxSignInvariantCell res.1 s` is also `IsLocallyCylindrical` (for instance, any
cell of `towerCAD`, or `B = Set.univ` when `base = 0` or `base = 1`), the output tree represents an
honest Definition 4.1 `IsNuCADOver base h (box.boxSet B)`. -/
theorem nucadFullOver_isNuCADOver {base top : ℕ} (T : PolyTower top) (φ : PrenexFormula top)
    (evalCell : (Fin top → ℝ) → Finset (MvPolynomial (Fin top) ℚ) × Bool)
    (hEval_sub : ∀ r, (evalCell r).1 ⊆ T.polys top le_rfl)
    (hEval_sound : ∀ r, ∀ y ∈ maxSignInvariantCell (evalCell r).1 r,
      (φ.eval y ↔ (evalCell r).2 = true))
    (h : base ≤ top) (s : Fin base → ℝ) (box : SymbolicBox base top)
    (hbox_adapt : box.AdaptedTo T le_rfl)
    (hbox_valid : box.ValidOver (towerCADCell T base h s))
    {B : Set (Fin base → ℝ)} (hBcell : IsCell B) (hBsemi : IsQSemialgebraic B)
    (hBloc : IsLocallyCylindrical B) (hsB : s ∈ B)
    (hBsub : B ⊆ maxSignInvariantCell
      (nucadFullOver T evalCell hEval_sub h s box hbox_adapt hbox_valid).1 s)
    (hbox_B : box.ValidOver B) :
    let tree := (nucadFullOver T evalCell hEval_sub h s box hbox_adapt hbox_valid).2
    IsNuCADOver base h (box.boxSet B) (tree.denoteCells B h B) ∧
    tree.RepresentsTruth B h B φ := by
  have hspec := (nucadFullOver_spec T φ evalCell hEval_sub hEval_sound h s box hbox_adapt
    hbox_valid).2 B hBcell hBsemi hsB hBsub hbox_B
  exact ⟨hspec.1.to_isNuCADOver (hbox_B.props.2.2.symm ▸ hBloc), hspec.2⟩

/-! ### Algorithm 5 Version A (`nucad_full` for quantifier-free formulas on `ℝⁿ`) -/

/-- Truth-invariant NuCAD trees whose cells cover `R` realize `{x ∈ R | φ.eval x}` as their
`trueSet`. -/
theorem NuCADNode.trueSet_eq_of_cover {base top lvl : ℕ} {B : Set (Fin base → ℝ)}
    {h : lvl ≤ top} {S : Set (Fin lvl → ℝ)} {t : NuCADNode base top lvl}
    {φ : PrenexFormula top} {R : Set (Fin top → ℝ)}
    (hcov : ⋃₀ t.denoteCells B h S = R) (hrep : t.RepresentsTruth B h S φ) :
    t.trueSet B h S = {x ∈ R | φ.eval x} := by
  ext x
  rw [NuCADNode.mem_trueSet_iff]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨C, hmem, hxC⟩
    have hCR : C ⊆ R := hcov ▸ subset_sUnion_of_mem
      ((NuCADNode.mem_denoteCells_iff B h S t C).2 ⟨true, hmem⟩)
    exact ⟨hCR hxC, ((NuCADNode.representsTruth_iff B h S t φ).1 hrep C true hmem x hxC).2 rfl⟩
  · rintro ⟨hxR, hφ⟩
    obtain ⟨C, hCmem, hxC⟩ := mem_sUnion.1 (hcov.symm ▸ hxR)
    obtain ⟨b, hb⟩ := (NuCADNode.mem_denoteCells_iff B h S t C).1 hCmem
    have hbt : b = true :=
      ((NuCADNode.representsTruth_iff B h S t φ).1 hrep C b hb x hxC).1 hφ
    subst hbt
    exact ⟨C, hb, hxC⟩

/-- **Algorithm 5 Version A (`nucad_full`, `main.tex:799-856`, underlined lines)**:
given any quantifier-free formula `m : QFFormula n`, constructs a complete `NuCADTree 0 n`
representing a truth-invariant Definition 3.1 NuCAD of `ℝⁿ` for `m` using Algorithm 4
(`chooseEnclosingCell`) and single-cell construction (`constructCellInBox`). -/
noncomputable def nucadFullQF {n : ℕ} (m : QFFormula n) : NuCADTree 0 n :=
  let φ : PrenexFormula n := .qf m
  let T : PolyTower n := formulaTower φ
  let box : SymbolicBox 0 n := SymbolicBox.univ 0 n (Nat.zero_le n)
  let hE_cell : IsCell (towerCADCell T 0 (Nat.zero_le n) Fin.elim0) :=
    ((towerCAD_spec T 0 (Nat.zero_le n)).1 _ (towerCADCell_spec T 0 (Nat.zero_le n) Fin.elim0).1).1
  (nucadFullOver T (chooseEnclosingCell φ)
    (fun r ↦ subset_formulaTower_of_embed φ le_rfl
      (chooseEnclosingCell_spec φ r (qf_partialEval_valid_or_unsat m r)).2)
    (Nat.zero_le n) Fin.elim0 box
    (SymbolicBox.adaptedTo_univ T n (Nat.zero_le n) le_rfl)
    (SymbolicBox.validOver_univ hE_cell n (Nat.zero_le n))).2

/-- **Soundness and Completeness of Algorithm 5 Version A (`nucadFullQF_spec`)**:
for every quantifier-free formula `m : QFFormula n`, `T := nucadFullQF m` satisfies:
1. `IsNuCAD Set.univ (T.denoteCells Set.univ (Nat.zero_le n) Set.univ)` (Definition 3.1);
2. `T.RepresentsTruth Set.univ (Nat.zero_le n) Set.univ (.qf m)`;
3. `T.trueSet Set.univ (Nat.zero_le n) Set.univ = m.solutionSet`. -/
theorem nucadFullQF_spec {n : ℕ} (m : QFFormula n) :
    let tree := nucadFullQF m
    IsNuCAD Set.univ (tree.denoteCells Set.univ (Nat.zero_le n) Set.univ) ∧
    tree.RepresentsTruth Set.univ (Nat.zero_le n) Set.univ (.qf m) ∧
    tree.trueSet Set.univ (Nat.zero_le n) Set.univ = m.solutionSet := by
  dsimp only [nucadFullQF]
  set φ : PrenexFormula n := .qf m
  set T : PolyTower n := formulaTower φ
  set box : SymbolicBox 0 n := SymbolicBox.univ 0 n (Nat.zero_le n)
  have hE_cell : IsCell (towerCADCell T 0 (Nat.zero_le n) Fin.elim0) :=
    ((towerCAD_spec T 0 (Nat.zero_le n)).1 _ (towerCADCell_spec T 0 (Nat.zero_le n) Fin.elim0).1).1
  have hspec := (nucadFullOver_spec T φ (chooseEnclosingCell φ)
    (fun r ↦ subset_formulaTower_of_embed φ le_rfl
      (chooseEnclosingCell_spec φ r (qf_partialEval_valid_or_unsat m r)).2)
    (fun r ↦ (chooseEnclosingCell_spec φ r (qf_partialEval_valid_or_unsat m r)).1)
    (Nat.zero_le n) Fin.elim0 box
    (SymbolicBox.adaptedTo_univ T n (Nat.zero_le n) le_rfl)
    (SymbolicBox.validOver_univ hE_cell n (Nat.zero_le n))).2
  have huniv_cell : IsCell (Set.univ : Set (Fin 0 → ℝ)) :=
    ⟨⟨Fin.elim0, mem_univ _⟩, isPreconnected_univ⟩
  have huniv_semi : IsQSemialgebraic (Set.univ : Set (Fin 0 → ℝ)) :=
    isQSemialgebraic_iff.2 ⟨.tt, by ext; simp⟩
  obtain ⟨hNu, hRep⟩ := hspec Set.univ huniv_cell huniv_semi (mem_univ _)
    (fun x _ ↦ by
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      rw [hx]
      exact mem_maxSignInvariantCell_self _ Fin.elim0)
    (SymbolicBox.validOver_univ huniv_cell n (Nat.zero_le n))
  have hbox_univ : box.boxSet Set.univ = Set.univ := by
    rw [boxSet_univ_eq_preimage, preimage_univ]
  rw [hbox_univ] at hNu
  have hNuCAD : IsNuCAD Set.univ _ := (isNuCADAboveOver_iff.1 hNu).1.to_isNuCAD
  refine ⟨hNuCAD, hRep, ?_⟩
  have hcov : ⋃₀ _ = (Set.univ : Set (Fin n → ℝ)) :=
    (isDecompositionOf_iff.1 hNuCAD.isDecompositionOf).2.2.2
  rw [NuCADNode.trueSet_eq_of_cover hcov hRep]
  ext x
  simp [φ]

/-! ### Formalization Note #3: `C(P, s)` need not be locally cylindrical in `ℝ²` -/

/-- Every section or open sector `R ⊆ ℝ^{k+1}` has order-connected vertical fibers. -/
theorem ordConnected_fiber_of_isSectionOrSector {k : ℕ} {R : Set (Fin (k + 1) → ℝ)}
    (hR : IsSectionOrSector R) (x : Fin k → ℝ) :
    ({r : ℝ | Fin.snoc (α := fun _ ↦ ℝ) x r ∈ R}).OrdConnected := by
  rcases isSectionOrSector_iff.1 hR with ⟨f, _, hEq⟩ | ⟨lo, hi, _, _, _, hEq⟩
  · rw [hEq]
    refine ⟨fun r₁ hr₁ r₂ hr₂ r hr ↦ ?_⟩
    simp only [mem_ofPred_eq, mem_sectionOver_iff, Fin.init_snoc, Fin.snoc_last] at hr₁ hr₂ ⊢
    have heq₁ : r₁ = f ⟨x, hr₁.1⟩ := hr₁.2
    have heq₂ : r₂ = f ⟨x, hr₁.1⟩ := hr₂.2
    exact ⟨hr₁.1, le_antisymm (hr.2.trans heq₂.le) (heq₁.ge.trans hr.1)⟩
  · rw [hEq]
    refine ⟨fun r₁ hr₁ r₂ hr₂ r hr ↦ ?_⟩
    simp only [mem_ofPred_eq, mem_sectorOver_iff, Fin.init_snoc, Fin.snoc_last] at hr₁ hr₂ ⊢
    exact ⟨hr₁.1,
      fun f hf ↦ lt_of_lt_of_le (hr₁.2.1 f hf) hr.1,
      fun g hg ↦ lt_of_le_of_lt hr.2 (hr₂.2.2 g hg)⟩

/-- **Formalization Note #3 (disproof of literal local cylindricity of `C(P, s)`,
`main.tex:807-809, 970-972`)**: for `P = {x₁² + x₂² - 1} ⊆ ℚ[x₁, x₂]` and `s = (0, 2)`, the
maximal sign-invariant cell `C(P, s)` is the exterior of the unit circle `{x₁² + x₂² > 1}`, which
is NOT locally cylindrical (its vertical fiber over `x₁ = 0` is `(-∞, -1) ∪ (1, ∞)`, failing
order-connectedness). Consequently, `C(P, s) × I_{i+1} × ⋯ × I_{i'}` in Algorithm 5 Version B
admits an `IsNuCADAboveOver i` (`nucadFullOver_spec`), and upgrades to full Definition 4.1
`IsNuCADOver i` once restricted to any locally cylindrical subcell `B ⊆ C(P, s)`
(`nucadFullOver_isNuCADOver`). -/
theorem not_isLocallyCylindrical_maxSignInvariantCell_exterior :
    let p : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    ¬ IsLocallyCylindrical (maxSignInvariantCell {p} (![0, 2] : Fin 2 → ℝ)) := by
  classical
  dsimp only
  set p : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  set s : Fin 2 → ℝ := ![0, 2]
  set C : Set (Fin 2 → ℝ) := maxSignInvariantCell {p} s
  intro hloc
  have hss : IsSectionOrSector C := ((isLocallyCylindrical_succ_succ C).1 hloc).1
  have hord : ({r : ℝ | Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) r ∈ C}).OrdConnected :=
    ordConnected_fiber_of_isSectionOrSector hss ![0]
  have hp_eval (x : Fin 2 → ℝ) : evalQ x p = (x 0) ^ 2 + (x 1) ^ 2 - 1 := by
    change MvPolynomial.eval₂Hom (Rat.castHom ℝ) x p = _
    dsimp only [p]
    rw [map_sub, map_add, map_pow, map_pow, map_one]
    simp
  have hsnoc (r : ℝ) : Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) r = ![0, r] := by
    ext i; fin_cases i <;> simp
  have hpos_mem : ∀ x : Fin 2 → ℝ, 0 < (x 0) ^ 2 + (x 1) ^ 2 - 1 → x ∈ signEqSet {p} s := by
    intro x hx q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    rw [hp_eval x, hp_eval s]
    have hs3 : (s 0) ^ 2 + (s 1) ^ 2 - 1 = 3 := by simp [s]; norm_num
    rw [hs3, sign_pos hx, sign_pos (by norm_num : (0 : ℝ) < 3)]
  have hseg (a b : Fin 2 → ℝ)
      (hpath : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ((1 - t) * a 0 + t * b 0) ^ 2 +
        ((1 - t) * a 1 + t * b 1) ^ 2 - 1) :
      JoinedIn (signEqSet {p} s) a b := by
    refine ⟨{
      toFun := fun t i ↦ (1 - (t : ℝ)) * a i + (t : ℝ) * b i
      continuous_toFun := continuous_pi fun i ↦ by fun_prop
      source' := by ext i; simp
      target' := by ext i; simp }, fun t ↦ hpos_mem _ (hpath t t.2)⟩
  have hjoin : JoinedIn (signEqSet {p} s) s (![0, -2] : Fin 2 → ℝ) := by
    have h1 : JoinedIn (signEqSet {p} s) s ![2, 2] := hseg s ![2, 2] fun t ht ↦ by
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [ht.1, ht.2]
    have h2 : JoinedIn (signEqSet {p} s) ![2, 2] ![2, -2] := hseg ![2, 2] ![2, -2] fun t ht ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [ht.1, ht.2]
    have h3 : JoinedIn (signEqSet {p} s) ![2, -2] ![0, -2] := hseg ![2, -2] ![0, -2] fun t ht ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [ht.1, ht.2]
    exact (h1.trans h2).trans h3
  have h_top : (2 : ℝ) ∈ {r : ℝ | Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) r ∈ C} := by
    change Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) 2 ∈ C
    rw [hsnoc 2]
    exact mem_maxSignInvariantCell_self {p} s
  have h_bot : (-2 : ℝ) ∈ {r : ℝ | Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) r ∈ C} := by
    change Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) (-2) ∈ C
    rw [hsnoc (-2)]
    obtain ⟨γ, hγ⟩ := hjoin
    exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
      ⟨0, γ.source⟩ (by rintro _ ⟨t, rfl⟩; exact hγ t) ⟨1, γ.target⟩
  have h_mid : (0 : ℝ) ∈ {r : ℝ | Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) r ∈ C} :=
    hord.out h_bot h_top ⟨by norm_num, by norm_num⟩
  simp only [mem_ofPred_eq, hsnoc 0] at h_mid
  have hsign := maxSignInvariantCell_subset_signEqSet {p} s h_mid p (Finset.mem_singleton_self p)
  rw [hp_eval ![0, 0], hp_eval s] at hsign
  have h0 : ((![0, 0] : Fin 2 → ℝ) 0) ^ 2 + ((![0, 0] : Fin 2 → ℝ) 1) ^ 2 - 1 = -1 := by
    simp
  have h3 : (s 0) ^ 2 + (s 1) ^ 2 - 1 = 3 := by simp [s]; norm_num
  rw [h0, h3, sign_neg (by norm_num : (-1 : ℝ) < 0),
    sign_pos (by norm_num : (0 : ℝ) < 3)] at hsign
  cases hsign

end Papers.arxiv_2508_00505
