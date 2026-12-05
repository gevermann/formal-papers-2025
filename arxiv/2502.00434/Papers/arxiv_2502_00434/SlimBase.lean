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
public import Papers.arxiv_2502_00434.Circuits

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Vtree Cuts, OBDD Helpers, and Ranked-DAG Compilation

Foundational vtree combinatorics (`lemma:goodCut`), OBDD node/slice helpers, generic ranked-DAG to
complete d-SDNNF compilation, and right-linear vtree characterization supporting Section 3.1 and
Section 4.2 of Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF* (`arXiv:2502.00434`):

1. **Vtree combinatorics and balanced cuts (`lemma:goodCut`)**: `Vtree.vars_nonempty`,
   `Vtree.one_le_vars_length`, `Vtree.validPosList_length`, `Vtree.card_validPos`,
   `Vtree.IsFullOver.vars_length`, `Vtree.IsFullOver.varsEquiv`, and `Vtree.exists_balanced_cut`.
2. **OBDD node and slice-reachability helpers**: `OBDDNode.equivFin`, `OBDDNode.equivBool`,
   `OBDDNode.cast`, `OBDDNode.nodeCount`, `OBDDNode.equivFinCount`, `CompleteOBDD.levelWidth_pos`,
   `CompleteOBDD.width_pos`, `CompleteOBDD.nodeCount_le_two_mul_width`, and
   `CompleteOBDD.sliceReach`.
3. **Generic ranked-DAG to complete d-SDNNF compiler**: `DagSpec`, `DagSpec.eval`, and
   `DagSpec.toNNFCircuit`.
4. **Right-linear vtree position characterization**: `Vtree.spinePos` and
   `Vtree.rightLinear_pos_spec`.

## Source correspondence

Corresponds to `main.tex` §3.1 and §4.2 (`\label{lemma:goodCut}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Vtree Cardinality, Ranges, and Balanced Cuts -/

section VtreeHelpers

namespace Vtree

variable {V : Type*}

/-- Every vtree has a nonempty variable list. -/
theorem vars_nonempty (τ : Vtree V) : τ.vars ≠ [] := by
  induction τ with | leaf v => simp | node l r ihl _ => simp [ihl]

/-- Every vtree has at least one leaf variable. -/
theorem one_le_vars_length (τ : Vtree V) : 1 ≤ τ.vars.length :=
  List.length_pos_of_ne_nil τ.vars_nonempty

/-- A full binary tree with `m` leaves has `2 * m - 1` valid positions. -/
theorem validPosList_length (τ : Vtree V) : τ.validPosList.length = 2 * τ.vars.length - 1 := by
  induction τ with
  | leaf v => simp
  | node l r ihl ihr =>
    have hl := l.one_le_vars_length; have hr := r.one_le_vars_length
    rw [validPosList_node, List.length_cons, List.length_append, List.length_map,
      List.length_map, ihl, ihr, vars_node, List.length_append]; omega

/-- The number of valid positions of `τ` equals `2 * τ.vars.length - 1`. -/
theorem card_validPos (τ : Vtree V) :
    Fintype.card {p : List Bool // p ∈ τ.ValidPos} = 2 * τ.vars.length - 1 := by
  classical
  have hcard : Fintype.card {p : List Bool // p ∈ τ.ValidPos} = τ.validPosList.toFinset.card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p _ ↦ List.mem_toFinset.mpr ((τ.mem_validPosList_iff).mpr p.2))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦
        ⟨⟨q, (τ.mem_validPosList_iff).mp (List.mem_toFinset.mp hq)⟩, Finset.mem_univ _, rfl⟩)
  rw [hcard, List.toFinset_card_of_nodup τ.nodup_validPosList, τ.validPosList_length]

/-- A full vtree over a finite type `V` has `τ.vars.length = Fintype.card V`. -/
theorem IsFullOver.vars_length [Fintype V] {τ : Vtree V} (hτ : τ.IsFullOver) :
    τ.vars.length = Fintype.card V := by
  classical
  rw [isFullOver_iff] at hτ
  have hset : τ.vars.toFinset = Finset.univ := by ext v; simp [hτ.2 v]
  rw [← List.toFinset_card_of_nodup hτ.1, hset, Finset.card_univ]

/-- Left-to-right leaf variable enumeration equivalence of a full vtree over `V`. -/
noncomputable def IsFullOver.varsEquiv [Fintype V] {τ : Vtree V} (hτ : τ.IsFullOver) :
    Fin (Fintype.card V) ≃ V :=
  let f : Fin (Fintype.card V) → V :=
    fun i ↦ τ.vars[i.val]'(by rw [hτ.vars_length]; exact i.isLt)
  Equiv.ofBijective f <| by
    have hnodup := (isFullOver_iff.mp hτ).1; have hmem := (isFullOver_iff.mp hτ).2
    refine ⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩
    · have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.val, by rw [hτ.vars_length]; exact i.isLt⟩)
        (a₂ := ⟨j.val, by rw [hτ.vars_length]; exact j.isLt⟩) hij
      exact Fin.ext (congrArg (Fin.val : Fin τ.vars.length → ℕ) hinj)
    · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hmem v)
      exact ⟨⟨k, by rw [← hτ.vars_length]; exact hk⟩, hkv⟩

@[simp]
theorem IsFullOver.varsEquiv_apply [Fintype V] {τ : Vtree V} (hτ : τ.IsFullOver)
    (i : Fin (Fintype.card V)) :
    hτ.varsEquiv i = τ.vars[i.val]'(by rw [hτ.vars_length]; exact i.isLt) := by rfl

lemma vars_eq_list_ofFn_varsEquiv [Fintype V] {τ : Vtree V} (hτ : τ.IsFullOver) :
    τ.vars = List.ofFn hτ.varsEquiv :=
  List.ext_getElem (by simp [hτ.vars_length]) fun i _ _ ↦ by simp [hτ.varsEquiv_apply]

private lemma posVars_subset_varSet (τ : Vtree V) (p : List Bool) : τ.posVars p ⊆ τ.varSet := by
  simpa [posVars_nil] using τ.posVars_subset_of_prefix (List.nil_prefix : [] <+: p)

private lemma exists_balanced_cut_aux (K : ℝ) (hK : 2 ≤ K) :
    ∀ (σ : Vtree V) (Y : Set V), σ.IsValid → Y.Finite → Y ⊆ σ.varSet →
      (2 : ℝ) * K / 3 < (Y.ncard : ℝ) →
      ∃ q ∈ σ.ValidPos, K / 3 ≤ ((σ.posVars q ∩ Y).ncard : ℝ) ∧
        ((σ.posVars q ∩ Y).ncard : ℝ) ≤ 2 * K / 3 := by
  intro σ; induction σ with
  | leaf v =>
    intro Y _ _ hsub hgt
    have hcard : Y.ncard ≤ 1 := (Set.ncard_le_ncard (fun x hx ↦ by
      simpa [varSet_def] using hsub hx) (Set.finite_singleton v)).trans_eq (Set.ncard_singleton v)
    have hle1 : (Y.ncard : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  | node l r ihl ihr =>
    intro Y hvalid hfin hsub hgt
    rw [isValid_iff, vars_node, List.nodup_append] at hvalid
    have hlvalid : l.IsValid := by rw [isValid_iff]; exact hvalid.1
    have hrvalid : r.IsValid := by rw [isValid_iff]; exact hvalid.2.1
    have hdisj : Disjoint l.varSet r.varSet := Set.disjoint_left.mpr fun x hxl hxr ↦
      hvalid.2.2 x (mem_varSet_iff.mp hxl) x (mem_varSet_iff.mp hxr) rfl
    let Yl := l.varSet ∩ Y; let Yr := r.varSet ∩ Y
    have hYl_fin : Yl.Finite := hfin.subset Set.inter_subset_right
    have hYr_fin : Yr.Finite := hfin.subset Set.inter_subset_right
    have hunion : Yl ∪ Yr = Y := by
      ext x; simp only [Set.mem_union, Yl, Yr, Set.mem_inter_iff, mem_varSet_iff]
      refine ⟨by rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx, fun hx ↦ ?_⟩
      have hmem := hsub hx; rw [mem_varSet_iff, vars_node, List.mem_append] at hmem
      exact hmem.elim (fun h ↦ .inl ⟨h, hx⟩) (fun h ↦ .inr ⟨h, hx⟩)
    have hsumR : (Y.ncard : ℝ) = (Yl.ncard : ℝ) + (Yr.ncard : ℝ) := by
      exact_mod_cast (show Y.ncard = Yl.ncard + Yr.ncard by
        rw [← hunion]; exact Set.ncard_union_eq (hdisj.mono Set.inter_subset_left
          Set.inter_subset_left) hYl_fin hYr_fin)
    have hbranch : K / 3 < (Yl.ncard : ℝ) ∨ K / 3 < (Yr.ncard : ℝ) := by
      by_contra hcon; push Not at hcon; linarith
    rcases hbranch with hlt | hlt
    · by_cases hle : (Yl.ncard : ℝ) ≤ 2 * K / 3
      · have hpos : (node l r).posVars [false] = l.varSet := by
          rw [posVars_def, subtreeAt_node_false, subtreeAt_nil]
        exact ⟨[false], by rw [mem_validPos_iff, subtreeAt_node_false, subtreeAt_nil]; rfl,
          by rw [hpos]; exact le_of_lt hlt, by rw [hpos]; exact hle⟩
      · obtain ⟨q, hqv, hlo, hhi⟩ := ihl Yl hlvalid hYl_fin Set.inter_subset_left (by linarith)
        have hpos : (node l r).posVars (false :: q) ∩ Y = l.posVars q ∩ Yl := by
          rw [posVars_def, subtreeAt_node_false, ← posVars_def]; ext x
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, l.posVars_subset_varSet q h1, h2⟩,
            fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        exact ⟨false :: q, by rw [mem_validPos_iff, subtreeAt_node_false]; exact
          (mem_validPos_iff).mp hqv, hpos ▸ hlo, hpos ▸ hhi⟩
    · by_cases hle : (Yr.ncard : ℝ) ≤ 2 * K / 3
      · have hpos : (node l r).posVars [true] = r.varSet := by
          rw [posVars_def, subtreeAt_node_true, subtreeAt_nil]
        exact ⟨[true], by rw [mem_validPos_iff, subtreeAt_node_true, subtreeAt_nil]; rfl,
          by rw [hpos]; exact le_of_lt hlt, by rw [hpos]; exact hle⟩
      · obtain ⟨q, hqv, hlo, hhi⟩ := ihr Yr hrvalid hYr_fin Set.inter_subset_left (by linarith)
        have hpos : (node l r).posVars (true :: q) ∩ Y = r.posVars q ∩ Yr := by
          rw [posVars_def, subtreeAt_node_true, ← posVars_def]; ext x
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, r.posVars_subset_varSet q h1, h2⟩,
            fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        exact ⟨true :: q, by rw [mem_validPos_iff, subtreeAt_node_true]; exact
          (mem_validPos_iff).mp hqv, hpos ▸ hlo, hpos ▸ hhi⟩

/-- **Balanced vtree cut (`goodCut`)**: for any valid vtree `τ` and finite subset `Y ⊆ τ.varSet`
with `2 ≤ Y.ncard`, there is a valid vtree position `p` whose induced bipartition
`(τ.posVars p, τ.varSet \ τ.posVars p)` splits `Y` with both parts between `1/3` and `2/3` of
`Y.ncard`. -/
theorem exists_balanced_cut {τ : Vtree V} (hτ : τ.IsValid) {Y : Set V}
    (hYfin : Y.Finite) (hY : Y ⊆ τ.varSet) (hk : 2 ≤ Y.ncard) :
    ∃ p ∈ τ.ValidPos,
      let X₁ := τ.posVars p; let X₂ := τ.varSet \ τ.posVars p
      (Y.ncard : ℝ) / 3 ≤ ((X₁ ∩ Y).ncard : ℝ) ∧ ((X₁ ∩ Y).ncard : ℝ) ≤ 2 * (Y.ncard : ℝ) / 3 ∧
      (Y.ncard : ℝ) / 3 ≤ ((X₂ ∩ Y).ncard : ℝ) ∧
      ((X₂ ∩ Y).ncard : ℝ) ≤ 2 * (Y.ncard : ℝ) / 3 := by
  have hkR : (2 : ℝ) ≤ (Y.ncard : ℝ) := by exact_mod_cast hk
  obtain ⟨p, hp, hlo, hhi⟩ :=
    exists_balanced_cut_aux (Y.ncard : ℝ) hkR τ Y hτ hYfin hY (by linarith)
  have hdisj : Disjoint (τ.posVars p ∩ Y) ((τ.varSet \ τ.posVars p) ∩ Y) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1
  have hunion : (τ.posVars p ∩ Y) ∪ ((τ.varSet \ τ.posVars p) ∩ Y) = Y := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    refine ⟨by rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx, fun hx ↦ ?_⟩
    by_cases hpv : x ∈ τ.posVars p
    · exact .inl ⟨hpv, hx⟩
    · exact .inr ⟨⟨hY hx, hpv⟩, hx⟩
  have hsumR : (Y.ncard : ℝ) = ((τ.posVars p ∩ Y).ncard : ℝ) +
      (((τ.varSet \ τ.posVars p) ∩ Y).ncard : ℝ) := by
    exact_mod_cast (show Y.ncard = (τ.posVars p ∩ Y).ncard +
        ((τ.varSet \ τ.posVars p) ∩ Y).ncard by
      nth_rw 1 [← hunion]; exact Set.ncard_union_eq hdisj (hYfin.subset Set.inter_subset_right)
        (hYfin.subset Set.inter_subset_right))
  exact ⟨p, hp, hlo, hhi, by linarith, by linarith⟩

/-- Left-to-right 0-indexed leaf interval `(start, stop)` covered by subtree at position `p`. -/
def posRange : Vtree V → List Bool → ℕ × ℕ
  | τ, [] => (0, τ.vars.length)
  | .leaf _, _ :: _ => (0, 0)
  | .node l _, false :: p => posRange l p
  | .node l r, true :: p => let q := posRange r p; (l.vars.length + q.1, l.vars.length + q.2)

lemma posRange_nil (τ : Vtree V) : posRange τ [] = (0, τ.vars.length) := by
  cases τ <;> rfl

lemma posRange_bounds : ∀ (τ : Vtree V) (p : List Bool) (σ : Vtree V),
    τ.subtreeAt p = some σ →
    (posRange τ p).2 = (posRange τ p).1 + σ.vars.length ∧ (posRange τ p).2 ≤ τ.vars.length := by
  intro τ p; induction p generalizing τ with
  | nil => intro σ h; simp only [subtreeAt_nil, Option.some.injEq] at h; subst h; simp [posRange]
  | cons b p ih =>
    intro σ h; cases τ with
    | leaf _ => simp at h
    | node l r => cases b with
      | false =>
        obtain ⟨h1, _⟩ := ih l σ (by simpa using h)
        exact ⟨h1, by simp [posRange, vars_node]; omega⟩
      | true =>
        obtain ⟨h1, _⟩ := ih r σ (by simpa using h)
        exact ⟨by simp [posRange]; omega, by simp [posRange, vars_node]; omega⟩

lemma posRange_spec : ∀ (τ : Vtree V) (p : List Bool) (σ : Vtree V)
    (_hp : τ.subtreeAt p = some σ),
    (posRange τ p).2 = (posRange τ p).1 + σ.vars.length ∧ (posRange τ p).2 ≤ τ.vars.length ∧
    (∀ (t : ℕ) (ht : t < σ.vars.length),
      τ.vars[(posRange τ p).1 + t]'(by
        have := posRange_bounds τ p σ ‹_›; omega) = σ.vars[t]'ht) := by
  intro τ p; induction p generalizing τ with
  | nil =>
    intro σ h; simp only [subtreeAt_nil, Option.some.injEq] at h; subst h
    exact ⟨by simp [posRange], by simp [posRange], fun _ _ ↦ by simp [posRange]⟩
  | cons b p ih =>
    intro σ h; cases τ with
    | leaf _ => simp at h
    | node l r => cases b with
      | false =>
        obtain ⟨h1, h2, h3⟩ := ih l σ (by simpa using h)
        refine ⟨h1, by simp [posRange, vars_node]; omega, fun t ht ↦ ?_⟩
        simp only [posRange, vars_node]; rw [List.getElem_append_left (by omega)]; exact h3 t ht
      | true =>
        obtain ⟨h1, h2, h3⟩ := ih r σ (by simpa using h)
        refine ⟨by simp [posRange]; omega, by simp [posRange, vars_node]; omega, fun t ht ↦ ?_⟩
        simp only [posRange, vars_node]; rw [List.getElem_append_right (by omega)]
        simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h3 t ht

lemma posRange_append_children : ∀ (τ : Vtree V) (p : List Bool) (l r : Vtree V),
    τ.subtreeAt p = some (.node l r) →
    (posRange τ (p ++ [false])).1 = (posRange τ p).1 ∧
    (posRange τ (p ++ [false])).2 = (posRange τ p).1 + l.vars.length ∧
    (posRange τ (p ++ [true])).1 = (posRange τ p).1 + l.vars.length ∧
    (posRange τ (p ++ [true])).2 = (posRange τ p).2 := by
  intro τ p; induction p generalizing τ with
  | nil =>
    intro l r h; simp only [subtreeAt_nil, Option.some.injEq] at h; subst h
    simp [posRange, vars_node]
  | cons b p ih =>
    intro l r h; cases τ with
    | leaf _ => simp at h
    | node tl tr => cases b with
      | false => simpa [posRange] using ih tl l r (by simpa using h)
      | true =>
        obtain ⟨h1, h2, h3, h4⟩ := ih tr l r (by simpa using h)
        simp only [List.cons_append, posRange]; omega

/-- Right-spine position `true^k` in a right-linear vtree. -/
def spinePos (k : ℕ) : List Bool := List.replicate k true

lemma spinePos_def (k : ℕ) : spinePos k = List.replicate k true := by rfl

@[simp] lemma spinePos_zero : spinePos 0 = [] := by rfl

lemma spinePos_succ (k : ℕ) : spinePos k ++ [true] = spinePos (k + 1) := by
  simp [spinePos_def, List.replicate_succ']

@[simp] lemma length_spinePos (k : ℕ) : (spinePos k).length = k := List.length_replicate

@[simp] lemma getLast?_spinePos_succ (k : ℕ) :
    (spinePos (k + 1)).getLast? = some true := by
  simp [spinePos_def, List.replicate_succ']

@[simp] lemma spinePos_ne_append_false {k₁ k₂ : ℕ} :
    spinePos k₁ ≠ spinePos k₂ ++ [false] := by
  intro h; cases k₁ with
  | zero => have := congrArg List.length h; simp at this
  | succ _ => have := congrArg List.getLast? h; simp at this

/-- Structural characterization of valid positions in a right-linear vtree `τ` whose leaf order is
`List.ofFn π`: every variable `π i` sits at `spinePos i ++ [false]` (or `spinePos i` at the last
variable), and every valid position has one of these two forms. -/
theorem rightLinear_pos_spec :
    ∀ (τ : Vtree V) (n : ℕ) (π : Fin n → V),
      τ.IsRightLinear → τ.vars = List.ofFn π →
      (∀ i : Fin n, spinePos i.val ∈ τ.ValidPos ∧
        (i.val + 1 < n → τ.isInternalPos (spinePos i.val) ∧
          τ.subtreeAt (spinePos i.val ++ [false]) = some (.leaf (π i))) ∧
        (¬ i.val + 1 < n → τ.subtreeAt (spinePos i.val) = some (.leaf (π i)))) ∧
      (∀ p ∈ τ.ValidPos, (∃ i : Fin n, p = spinePos i.val) ∨
        (∃ i : Fin n, i.val + 1 < n ∧ p = spinePos i.val ++ [false])) := by
  intro τ; induction τ with
  | leaf v =>
    intro n π _ hvars
    have hn : n = 1 := by simpa [List.length_ofFn] using congrArg List.length hvars.symm
    subst hn
    have hv : π 0 = v := by
      have h0 := congrArg (fun l ↦ l[0]?) hvars; simp at h0; exact h0.symm
    refine ⟨fun i ↦ ?_, fun p hp ↦ ?_⟩
    · rcases i with ⟨iv, hiv⟩; obtain rfl : iv = 0 := by omega
      have hi0 : (⟨0, hiv⟩ : Fin 1) = 0 := by rfl
      exact ⟨nil_mem_validPos _, fun _hi ↦ by simp at _hi, fun _ ↦ by rw [hi0, hv]; rfl⟩
    · cases p with | nil => exact .inl ⟨0, rfl⟩ | cons _ _ => simp [mem_validPos_iff] at hp
  | node l r _ ihr =>
    intro n π hlin hvars; cases l with
    | node l₁ l₂ => exact (not_isRightLinear_node_node l₁ l₂ r hlin).elim
    | leaf v =>
      have hrlin := (isRightLinear_node_leaf v r).mp hlin; let m := r.vars.length
      have hn : n = m + 1 := by
        simpa [vars_node, List.length_ofFn, m] using congrArg List.length hvars.symm
      have hm1 : 1 ≤ m := r.one_le_vars_length
      have hv : π ⟨0, by omega⟩ = v := by
        have hlen_l : 0 < (node (.leaf v) r).vars.length := by simp
        have hlen_r : 0 < (List.ofFn π).length := by simp; omega
        have h0 : (node (.leaf v) r).vars[0]'hlen_l = (List.ofFn π)[0]'hlen_r := by
          simp only [hvars]
        simp only [vars_node, vars_leaf, List.singleton_append, List.getElem_cons_zero,
          List.getElem_ofFn] at h0; exact h0.symm
      let πR : Fin m → V := fun j ↦ π ⟨j.val + 1, by omega⟩
      have hvarsR : r.vars = List.ofFn πR := by
        refine List.ext_getElem (by simp [m]) fun i hi₁ _ ↦ ?_
        have hget := congrArg (fun l ↦ l[i + 1]?) hvars
        simp only [vars_node, vars_leaf, List.singleton_append, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem (by simp; omega :
            i + 1 < (List.ofFn π).length), List.getElem_ofFn, Option.some.injEq] at hget
        simpa [πR] using hget
      obtain ⟨ih1, ih2⟩ := ihr m πR hrlin hvarsR; refine ⟨fun i ↦ ?_, fun p hp ↦ ?_⟩
      · by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, show spinePos 0 = [] from rfl]
          exact ⟨nil_mem_validPos _, fun _ ↦ ⟨⟨.leaf v, r, rfl⟩, by simp [hv]⟩,
            fun h ↦ by simp at h; omega⟩
        · let j : Fin m := ⟨i.val - 1, by omega⟩
          have hj_eq : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp [j]; omega)
          obtain ⟨hvalR, hintR, hleafR⟩ := ih1 j
          have hsp : spinePos i.val = true :: spinePos j.val := by
            change List.replicate i.val true = true :: List.replicate j.val true
            rw [← List.replicate_succ, show j.val + 1 = i.val by simp [j]; omega]
          have hsub : (node (.leaf v) r).subtreeAt (spinePos i.val) =
              r.subtreeAt (spinePos j.val) := by rw [hsp, subtreeAt_node_true]
          refine ⟨by rw [mem_validPos_iff, hsub]; exact (mem_validPos_iff).mp hvalR,
            fun hi ↦ ?_, fun hnot ↦ ?_⟩
          · obtain ⟨⟨al, ar, halr⟩, hfl⟩ := hintR (by simp [j]; omega)
            refine ⟨⟨al, ar, by rw [hsub]; exact halr⟩, ?_⟩
            rw [subtreeAt_append, hsub, ← subtreeAt_append]
            simpa [πR, hj_eq] using hfl
          · rw [hsub]; simpa [πR, hj_eq] using hleafR (by simp [j]; omega)
      · cases p with
        | nil => exact .inl ⟨⟨0, by omega⟩, rfl⟩
        | cons b q => cases b with
          | false =>
            rw [mem_validPos_iff, subtreeAt_node_false] at hp
            have hq : q = [] := by cases q with | nil => rfl | cons _ _ => simp at hp
            subst hq; exact .inr ⟨⟨0, by omega⟩, by simp; omega, rfl⟩
          | true =>
            rw [mem_validPos_iff, subtreeAt_node_true] at hp
            rcases ih2 q ((mem_validPos_iff).mpr hp) with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
            · exact .inl ⟨⟨j.val + 1, by omega⟩, by simp [spinePos_def, List.replicate_succ]⟩
            · exact .inr ⟨⟨j.val + 1, by omega⟩, by simp; omega,
                by simp [spinePos_def, List.replicate_succ]⟩

end Vtree

end VtreeHelpers

/-! ### 2. OBDD Node Equivalences and Slice Reachability -/

section OBDDHelpers

namespace OBDDNode

/-- Equivalence between decision-level OBDD nodes and `Fin (w ⟨i.val, hi⟩)` when `i.val < n`. -/
def equivFin {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (hi : i.val < n) :
    OBDDNode w i ≃ Fin (w ⟨i.val, hi⟩) where
  toFun := OBDDNode.toFin hi; invFun := OBDDNode.ofFin hi
  left_inv := OBDDNode.ofFin_toFin hi; right_inv := OBDDNode.toFin_ofFin hi

/-- Equivalence between sink-level OBDD nodes and `Bool` when `¬ i.val < n`. -/
def equivBool {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (hi : ¬ i.val < n) :
    OBDDNode w i ≃ Bool where
  toFun := OBDDNode.toBool hi; invFun := OBDDNode.ofBool hi
  left_inv := OBDDNode.ofBool_toBool hi; right_inv := OBDDNode.toBool_ofBool hi

/-- Transport an `OBDDNode` across an equality of level indices. -/
@[expose] def cast {n : ℕ} {w : Fin n → ℕ} {i j : Fin (n + 1)} (h : i = j) (u : OBDDNode w i) :
    OBDDNode w j := _root_.cast (congrArg (OBDDNode w) h) u

@[simp] lemma cast_rfl {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (u : OBDDNode w i) :
    OBDDNode.cast rfl u = u := by rfl

@[simp] lemma cast_cast {n : ℕ} {w : Fin n → ℕ} {i j k : Fin (n + 1)} (hij : i = j)
    (hjk : j = k) (u : OBDDNode w i) :
    OBDDNode.cast hjk (OBDDNode.cast hij u) = OBDDNode.cast (hij.trans hjk) u := by
  subst hij; subst hjk; rfl

@[simp] lemma toFin_cast {n : ℕ} {w : Fin n → ℕ} {i j : Fin (n + 1)} (h : i = j)
    (hi : i.val < n) (hj : j.val < n) (u : OBDDNode w i) :
    (OBDDNode.cast h u).toFin hj = _root_.cast (congrArg (fun x : Fin n ↦ Fin (w x))
      (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))) (u.toFin hi) := by subst h; rfl

@[simp] lemma toBool_cast {n : ℕ} {w : Fin n → ℕ} {i j : Fin (n + 1)} (h : i = j)
    (hj : ¬ j.val < n) (u : OBDDNode w i) :
    (OBDDNode.cast h u).toBool hj = u.toBool (h ▸ hj) := by subst h; rfl

/-- Number of nodes at level `i : Fin (n + 1)` of an OBDD with level widths `w`. -/
def nodeCount {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  if hi : i.val < n then w ⟨i.val, hi⟩ else 2

/-- Computable equivalence between `OBDDNode w i` and `Fin (OBDDNode.nodeCount w i)`. -/
def equivFinCount {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) :
    OBDDNode w i ≃ Fin (nodeCount w i) :=
  if hi : i.val < n then (equivFin hi).trans (finCongr (by simp [nodeCount, hi]))
  else
    let bEquiv : Bool ≃ Fin 2 :=
      { toFun := fun b ↦ if b then 1 else 0, invFun := fun k ↦ k.val == 1
        left_inv := fun b ↦ by cases b <;> rfl, right_inv := fun k ↦ by fin_cases k <;> rfl }
    (equivBool hi).trans (bEquiv.trans (finCongr (by simp [nodeCount, hi])))

instance instDecidableEq {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) :
    DecidableEq (OBDDNode w i) := (equivFinCount w i).decidableEq

instance instFintype {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) :
    Fintype (OBDDNode w i) := Fintype.ofEquiv (Fin (nodeCount w i)) (equivFinCount w i).symm

end OBDDNode

namespace CompleteOBDD

variable {V : Type*} {n : ℕ} {π : Fin n ≃ V}

/-- Every decision level of a complete OBDD has at least `1` node. -/
theorem levelWidth_pos (B : CompleteOBDD V π) (i : Fin n) : 1 ≤ B.levelWidth i := by
  have step : ∀ k : ℕ, (hk : k < n) → 1 ≤ B.levelWidth ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro h0; exact Nat.pos_of_ne_zero (Fin.pos (B.root.toFin h0)).ne'
    | succ k ih =>
      intro hk; have hk' := Nat.lt_of_succ_lt hk
      exact Nat.pos_of_ne_zero (Fin.pos ((B.low ⟨k, hk'⟩ ⟨0, ih hk'⟩).toFin hk)).ne'
  exact step i.val i.isLt

/-- Any complete OBDD over `n ≥ 1` variables has width at least `1`. -/
theorem width_pos (B : CompleteOBDD V π) (hn : 1 ≤ n) : 1 ≤ B.width :=
  (B.levelWidth_pos ⟨0, hn⟩).trans (B.levelWidth_le_width ⟨0, hn⟩)

lemma nodeCount_le_two_mul_width (B : CompleteOBDD V π) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    OBDDNode.nodeCount B.levelWidth i ≤ 2 * B.width := by
  have hw := B.width_pos hn; by_cases hi : i.val < n
  · simp only [OBDDNode.nodeCount, hi, ↓reduceDIte]
    exact (B.levelWidth_le_width ⟨i.val, hi⟩).trans (by omega)
  · simp only [OBDDNode.nodeCount, hi, ↓reduceDIte]; omega

/-- Transition function of `B` along assignment `α` from level `i` to level `j` (`i ≤ j ≤ n`). -/
def sliceReach (B : CompleteOBDD V π) (α : V → Bool) (i : ℕ) :
    ∀ (j : ℕ) (hij : i ≤ j) (hj : j ≤ n),
      OBDDNode B.levelWidth ⟨i, by omega⟩ → OBDDNode B.levelWidth ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, hij, _, u => OBDDNode.cast (Fin.ext (show i = 0 by omega)) u
  | j + 1, hij, hj, u =>
    if hlt : i ≤ j then
      let prev := B.sliceReach α i j hlt (Nat.le_of_succ_le hj) u; let idx : Fin n := ⟨j, by omega⟩
      if α (π idx) then B.high idx (prev.toFin idx.isLt) else B.low idx (prev.toFin idx.isLt)
    else OBDDNode.cast (Fin.ext (show i = j + 1 by omega)) u

lemma sliceReach_self (B : CompleteOBDD V π) (α : V → Bool) (i : ℕ) (hi : i ≤ n)
    (u : OBDDNode B.levelWidth ⟨i, Nat.lt_succ_of_le hi⟩) :
    B.sliceReach α i i le_rfl hi u = u := by
  cases i with | zero => rfl | succ i => simp [sliceReach, show ¬ (i + 1 ≤ i) by omega]

lemma sliceReach_succ (B : CompleteOBDD V π) (α : V → Bool) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 ≤ n) (u : OBDDNode B.levelWidth ⟨i, by omega⟩) :
    B.sliceReach α i (j + 1) (Nat.le_succ_of_le hij) hj u =
      let prev := B.sliceReach α i j hij (Nat.le_of_succ_le hj) u; let idx : Fin n := ⟨j, by omega⟩
      if α (π idx) then B.high idx (prev.toFin idx.isLt) else B.low idx (prev.toFin idx.isLt) := by
  simp [sliceReach, hij]

theorem sliceReach_trans (B : CompleteOBDD V π) (α : V → Bool) {i m j : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) (hj : j ≤ n) (u : OBDDNode B.levelWidth ⟨i, by omega⟩) :
    B.sliceReach α i j (him.trans hmj) hj u =
      B.sliceReach α m j hmj hj (B.sliceReach α i m him (hmj.trans hj) u) := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := by omega
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    by_cases hmj' : m ≤ j
    · rw [sliceReach_succ B α (him.trans hmj') hj u,
        sliceReach_succ B α hmj' hj _, ih hmj' (Nat.le_of_succ_le hj)]
    · obtain rfl : m = j + 1 := by omega
      rw [sliceReach_self]

theorem sliceReach_zero_eq_reachNode (B : CompleteOBDD V π) (α : V → Bool) (j : ℕ) (hj : j ≤ n) :
    B.sliceReach α 0 j (Nat.zero_le j) hj B.root = B.reachNode α ⟨j, Nat.lt_succ_of_le hj⟩ := by
  induction j with
  | zero => change OBDDNode.cast (Fin.ext rfl) B.root = B.reachNode α 0; rw [reachNode_zero]; rfl
  | succ j ih =>
    rw [sliceReach_succ B α (Nat.zero_le j) hj B.root, ih (Nat.le_of_succ_le hj)]
    change (if α (π ⟨j, by omega⟩) then B.high ⟨j, by omega⟩ _ else B.low ⟨j, by omega⟩ _) =
      B.reachNode α (⟨j, by omega⟩ : Fin n).succ
    rw [reachNode_succ]; rfl

theorem eval_eq_toBool_sliceReach (B : CompleteOBDD V π) (α : V → Bool) :
    B.eval α = (B.sliceReach α 0 n (Nat.zero_le n) le_rfl B.root).toBool (Nat.lt_irrefl n) := by
  rw [B.eval_eq_toBool_reachNode_last α, B.sliceReach_zero_eq_reachNode α n le_rfl]; rfl

end CompleteOBDD

end OBDDHelpers

/-! ### 3. Generic Ranked-DAG to `NNFCircuit` Compilation -/

section RankedDAG

/-- Specification of a finite ranked Boolean DAG structured by `τ`. -/
structure DagSpec (V : Type*) (τ : Vtree V) where
  /-- Type of gate identifiers in the ranked DAG. -/
  Gate : Type
  /-- Fintype instance for gate identifiers. -/
  [fintype : Fintype Gate]
  /-- Decidable equality for gate identifiers. -/
  [decEq : DecidableEq Gate]
  /-- Strictly increasing topological rank of each gate. -/
  rank : Gate → ℕ
  /-- Local NNF gate operation at each gate identifier. -/
  gate : Gate → NNFGate V Gate
  /-- Vtree node position assigned to each gate. -/
  pos : Gate → {p : List Bool // p ∈ τ.ValidPos}
  and_lt : ∀ g g₁ g₂, gate g = .and g₁ g₂ → rank g₁ < rank g ∧ rank g₂ < rank g
  or_lt : ∀ g g₁ g₂, gate g = .or g₁ g₂ → rank g₁ < rank g ∧ rank g₂ < rank g

namespace DagSpec

variable {V : Type*} {τ : Vtree V}

instance instFintypeGate (S : DagSpec V τ) : Fintype S.Gate := S.fintype

instance instDecEqGate (S : DagSpec V τ) : DecidableEq S.Gate := S.decEq

/-- Evaluate gate `g` in a ranked DAG specification `S` under assignment `α`. -/
def eval (S : DagSpec V τ) (α : V → Bool) (g : S.Gate) : Bool :=
  match h : S.gate g with
  | .const b => b
  | .lit v pos => if pos then α v else !(α v)
  | .and g₁ g₂ =>
    have _hlt := S.and_lt g g₁ g₂ h
    S.eval α g₁ && S.eval α g₂
  | .or g₁ g₂ =>
    have _hlt := S.or_lt g g₁ g₂ h
    S.eval α g₁ || S.eval α g₂
termination_by S.rank g

lemma eval_const {S : DagSpec V τ} {α : V → Bool} {g : S.Gate} {b : Bool}
    (hg : S.gate g = .const b) : S.eval α g = b := by
  conv_lhs => rw [eval]
  split <;> simp_all

lemma eval_lit {S : DagSpec V τ} {α : V → Bool} {g : S.Gate} {v : V} {pos : Bool}
    (hg : S.gate g = .lit v pos) : S.eval α g = if pos then α v else !(α v) := by
  conv_lhs => rw [eval]
  split <;> simp_all

lemma eval_and {S : DagSpec V τ} {α : V → Bool} {g g₁ g₂ : S.Gate}
    (hg : S.gate g = .and g₁ g₂) : S.eval α g = (S.eval α g₁ && S.eval α g₂) := by
  conv_lhs => rw [eval]
  split <;> simp_all

lemma eval_or {S : DagSpec V τ} {α : V → Bool} {g g₁ g₂ : S.Gate}
    (hg : S.gate g = .or g₁ g₂) : S.eval α g = (S.eval α g₁ || S.eval α g₂) := by
  conv_lhs => rw [eval]
  split <;> simp_all

/-- Topologically sort and compile a ranked DAG specification `S` into a complete d-SDNNF
`NNFCircuit V` structured by `τ` of width at most `w`. -/
theorem toNNFCircuit (S : DagSpec V τ) (out : S.Gate) (w : ℕ)
    (hstr_lit : ∀ g v pos, S.gate g = .lit v pos → τ.subtreeAt (S.pos g).1 = some (.leaf v))
    (hstr_or : ∀ g g₁ g₂, S.gate g = .or g₁ g₂ → S.pos g = S.pos g₁ ∧ S.pos g = S.pos g₂)
    (hstr_and : ∀ g g₁ g₂, S.gate g = .and g₁ g₂ → τ.isInternalPos (S.pos g).1 ∧
      (((S.pos g₁).1 = (S.pos g).1 ++ [false] ∧ (S.pos g₂).1 = (S.pos g).1 ++ [true]) ∨
       ((S.pos g₁).1 = (S.pos g).1 ++ [true] ∧ (S.pos g₂).1 = (S.pos g).1 ++ [false])))
    (hdet : ∀ g g₁ g₂, S.gate g = .or g₁ g₂ → ∀ α, ¬ (S.eval α g₁ = true ∧ S.eval α g₂ = true))
    (hw : ∀ p : {p : List Bool // p ∈ τ.ValidPos},
      (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p).card ≤ w) :
    ∃ (D : NNFCircuit V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      D.IsCompleteStructuredBy τ lam ∧ D.IsDSDNNF τ lam ∧
      D.sdnnfWidth τ lam ≤ w ∧ ∀ α, D.eval α = S.eval α out := by
  let e : S.Gate ≃ Fin (Fintype.card S.Gate) := Fintype.equivFin S.Gate
  let C := Fintype.card S.Gate
  let key : S.Gate → ℕ := fun g ↦ S.rank g * C + (e g).val
  have hkey_inj : Function.Injective key := fun a b h ↦ by
    have ha : (e a).val < C := (e a).isLt; have hb : (e b).val < C := (e b).isLt
    have hmod : key a % C = key b % C := congrArg (· % C) h
    dsimp only [key] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact e.injective (Fin.ext hmod)
  have hkey_lt : ∀ {a b : S.Gate}, S.rank a < S.rank b → key a < key b := fun {a b} h ↦ by
    have ha : (e a).val < C := (e a).isLt
    have h1 : (S.rank a + 1) * C ≤ S.rank b * C := Nat.mul_le_mul_right C h
    simp only [key, Nat.succ_mul] at h1 ⊢; omega
  let r : S.Gate → S.Gate → Prop := fun a b ↦ key a ≤ key b
  have _ : IsTrans S.Gate r := ⟨fun _ _ _ ↦ le_trans⟩
  have _ : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ hkey_inj (le_antisymm h1 h2)⟩
  have _ : Std.Total r := ⟨fun a b ↦ le_total (key a) (key b)⟩
  let L : List S.Gate := (Finset.univ : Finset S.Gate).sort r
  have hL_nodup : L.Nodup := Finset.sort_nodup (Finset.univ : Finset S.Gate) r
  have hL_mem : ∀ g : S.Gate, g ∈ L := fun g ↦ (Finset.mem_sort r).mpr (Finset.mem_univ g)
  have hL_pair : L.Pairwise r := Finset.pairwise_sort Finset.univ r
  let toGate : Fin L.length ≃ S.Gate :=
    Equiv.ofBijective (fun i : Fin L.length ↦ L[i.val]'i.isLt)
      ⟨fun i j h ↦ Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup) h)),
        fun g ↦ let ⟨k, hk, hkg⟩ := List.mem_iff_getElem.mp (hL_mem g); ⟨⟨k, hk⟩, hkg⟩⟩
  have hidx_lt : ∀ {a b : S.Gate}, S.rank a < S.rank b →
      (toGate.symm a).val < (toGate.symm b).val := fun {a b} h ↦ by
    by_contra hle; push Not at hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hp := List.pairwise_iff_getElem.mp hL_pair (toGate.symm b).val (toGate.symm a).val
        (toGate.symm b).isLt (toGate.symm a).isLt hlt
      have hb : L[(toGate.symm b).val] = b := toGate.apply_symm_apply b
      have ha : L[(toGate.symm a).val] = a := toGate.apply_symm_apply a
      rw [hb, ha] at hp
      exact absurd (hkey_lt h) (Nat.not_lt.mpr hp)
    · have : a = b := toGate.symm.injective (Fin.ext heq.symm)
      subst this; exact Nat.lt_irrefl _ h
  let D : NNFCircuit V :=
    { numGates := L.length
      gates := fun i ↦ match hg : S.gate (toGate i) with
        | .const b => .const b | .lit v b => .lit v b
        | .and g₁ g₂ =>
          have hlt := S.and_lt (toGate i) g₁ g₂ hg
          .and ⟨(toGate.symm g₁).val, by simpa using hidx_lt hlt.1⟩
               ⟨(toGate.symm g₂).val, by simpa using hidx_lt hlt.2⟩
        | .or g₁ g₂ =>
          have hlt := S.or_lt (toGate i) g₁ g₂ hg
          .or ⟨(toGate.symm g₁).val, by simpa using hidx_lt hlt.1⟩
              ⟨(toGate.symm g₂).val, by simpa using hidx_lt hlt.2⟩
      output := toGate.symm out }
  let lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos} := fun i ↦ S.pos (toGate i)
  let hgate_const : ∀ i b, S.gate (toGate i) = .const b → D.gates i = .const b := fun i b hb ↦ by
    dsimp only [D]; split <;> simp_all
  let hgate_lit : ∀ i v b, S.gate (toGate i) = .lit v b → D.gates i = .lit v b :=
    fun i v b hb ↦ by dsimp only [D]; split <;> simp_all
  let hgate_and : ∀ i g₁ g₂, S.gate (toGate i) = .and g₁ g₂ → ∃ h1 h2,
      D.gates i = .and ⟨(toGate.symm g₁).val, h1⟩ ⟨(toGate.symm g₂).val, h2⟩ := fun i g₁ g₂ hg ↦ by
    have hlt := S.and_lt (toGate i) g₁ g₂ hg
    refine ⟨by simpa using hidx_lt hlt.1, by simpa using hidx_lt hlt.2, ?_⟩
    dsimp only [D]; split <;> simp_all
  let hgate_or : ∀ i g₁ g₂, S.gate (toGate i) = .or g₁ g₂ → ∃ h1 h2,
      D.gates i = .or ⟨(toGate.symm g₁).val, h1⟩ ⟨(toGate.symm g₂).val, h2⟩ := fun i g₁ g₂ hg ↦ by
    have hlt := S.or_lt (toGate i) g₁ g₂ hg
    refine ⟨by simpa using hidx_lt hlt.1, by simpa using hidx_lt hlt.2, ?_⟩
    dsimp only [D]; split <;> simp_all
  have heval : ∀ (α : V → Bool) (i : Fin D.numGates), D.evalGate α i = S.eval α (toGate i) := by
    intro α
    have step : ∀ k : ℕ, ∀ i : Fin D.numGates,
        i.val = k → D.evalGate α i = S.eval α (toGate i) := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        rintro i rfl; match hg : S.gate (toGate i) with
        | .const b => rw [NNFCircuit.evalGate_const (hgate_const i b hg), eval_const hg]
        | .lit v b => rw [NNFCircuit.evalGate_lit (hgate_lit i v b hg), eval_lit hg]
        | .and g₁ g₂ =>
          obtain ⟨h1, h2, hge'⟩ := hgate_and i g₁ g₂ hg
          rw [NNFCircuit.evalGate_and hge', eval_and hg]
          have e1 := ih (toGate.symm g₁).val h1 (toGate.symm g₁) rfl
          have e2 := ih (toGate.symm g₂).val h2 (toGate.symm g₂) rfl
          simp only [Equiv.apply_symm_apply] at e1 e2; exact congrArg₂ (· && ·) e1 e2
        | .or g₁ g₂ =>
          obtain ⟨h1, h2, hge'⟩ := hgate_or i g₁ g₂ hg
          rw [NNFCircuit.evalGate_or hge', eval_or hg]
          have e1 := ih (toGate.symm g₁).val h1 (toGate.symm g₁) rfl
          have e2 := ih (toGate.symm g₂).val h2 (toGate.symm g₂) rfl
          simp only [Equiv.apply_symm_apply] at e1 e2; exact congrArg₂ (· || ·) e1 e2
    exact fun i ↦ step i.val i rfl
  have hcomp : D.IsCompleteStructuredBy τ lam := by
    rw [NNFCircuit.isCompleteStructuredBy_iff]
    refine ⟨fun i v b hg ↦ ?_, fun i g₁ g₂ hg ↦ ?_, fun i g₁ g₂ hg ↦ ?_⟩
    · dsimp only [D] at hg; split at hg <;> cases hg; exact hstr_lit (toGate i) v b ‹_›
    · dsimp only [D] at hg; split at hg <;> cases hg; simpa [lam] using hstr_or (toGate i) _ _ ‹_›
    · dsimp only [D] at hg; split at hg <;> cases hg; simpa [lam] using hstr_and (toGate i) _ _ ‹_›
  have hdet' : D.IsDeterministic := by
    rw [NNFCircuit.isDeterministic_iff]; intro i g₁ g₂ hg α
    dsimp only [D] at hg; split at hg <;> cases hg
    rw [heval, heval]; simpa using hdet (toGate i) _ _ ‹_› α
  have hwidth : D.sdnnfWidth τ lam ≤ w := by
    rw [NNFCircuit.sdnnfWidth_def]; refine Finset.sup_le fun p _ ↦ ?_
    have hcard : (Finset.univ.filter fun i : Fin D.numGates ↦ lam i = p).card =
        (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p).card :=
      Finset.card_bij (fun i _ ↦ toGate i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ toGate.injective h)
        (fun g hg ↦ ⟨toGate.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [lam] using (Finset.mem_filter.mp hg).2⟩, toGate.apply_symm_apply g⟩)
    rw [hcard]; exact hw p
  exact ⟨D, lam, hcomp, ⟨hcomp.isStructuredBy, hdet'⟩, hwidth, fun α ↦ by
    rw [NNFCircuit.eval_def, heval α D.output]; simp [D]⟩

end DagSpec

end RankedDAG

end Papers.arxiv_2502_00434
