module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2510_22302.Grafting
public import Papers.arxiv_2510_22302.ConditionsAndFig1
public import Papers.arxiv_2510_22302.SubproblemBounds

/-!
# Combinations with Repetition and Master C1-Branch Decomposition

Formalizes (using standard Lean axioms) Section 3.3 combinations with repetition
$w(f, g, h; z)$, the valid multiplicity range `validYRange`, C1/residual root-branch
classification, bridges to `SatisfiesC1` and `c1Count`, and the master C1-branch decomposition
recurrence `countEqEqEqEq_eq_sum_validYRange` of Azam and Hayat (`arXiv:2510.22302v1`), inside
`namespace Papers.arxiv_2510_22302`.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Combinations with Repetition $w(f, g, h; z)$ and Summation Range `validYRange` -/

section CombinationsWithRep

/-- The number of combinations with repetition
$w(f, g, h; z) = \binom{p(f, g, h, (f - 1)_{\le}, g_{\le}, h_{\le}, h_{\le}) + z - 1}{z}$ of `z`
descendant subgraphs chosen from
$\mathcal{P}(f, g, h, (f - 1)_{\le}, g_{\le}, h_{\le}, h_{\le})$. -/
noncomputable def combinationsWithRep (f g h z : ℕ) : ℕ :=
  (countLeLeLeLe f g h (f - 1) g h h + z - 1).choose z

theorem combinationsWithRep_def (f g h z : ℕ) :
    combinationsWithRep f g h z = (countLeLeLeLe f g h (f - 1) g h h + z - 1).choose z := by
  unfold combinationsWithRep; rfl

@[simp] theorem combinationsWithRep_zero (f g h : ℕ) : combinationsWithRep f g h 0 = 1 := by
  unfold combinationsWithRep; exact Nat.choose_zero_right _

@[simp] theorem combinationsWithRep_one (f g h : ℕ) :
    combinationsWithRep f g h 1 = countLeLeLeLe f g h (f - 1) g h h := by
  rw [combinationsWithRep_def, Nat.add_sub_cancel, Nat.choose_one_right]

/-- `combinationsWithRep f g h z` equals $\binom{p(f, g, h) + z - 1}{z}$. -/
theorem combinationsWithRep_eq_choose_count (f g h z : ℕ) :
    combinationsWithRep f g h z = (count f g h + z - 1).choose z := by
  rw [combinationsWithRep_def, count_eq_countLeLeLeLe]

/-- For any finite set `s : Finset α` and `y : ℕ`, the symmetric power `s.sym y` has cardinality
`(s.card + y - 1).choose y`. -/
theorem card_finset_sym {α : Type*} [DecidableEq α] (s : Finset α) (y : ℕ) :
    (s.sym y).card = (s.card + y - 1).choose y := by
  conv_lhs => rw [← @Finset.attach_map_val _ s]
  rw [Finset.sym_map, Finset.card_map, ← Finset.univ_eq_attach, Finset.sym_univ,
    Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- Combinatorial interpretation of $w(f, g, h; y)$: the number of multisets of cardinality `y`
drawn from $\mathcal{P}(f, g, h, (f - 1)_{\le}, g_{\le}, h_{\le}, h_{\le})$ equals
`combinationsWithRep f g h y`. -/
theorem card_sym_subproblem (f g h y : ℕ) :
    ∀ [DecidableEq IsoClass],
      ((subproblemLeLeLeLe f g h (f - 1) g h h).sym y).card = combinationsWithRep f g h y := by
  intro _; rw [card_finset_sym, combinationsWithRep_def, countLeLeLeLe_def]

/-- Binomial absorption identity for $w(f, g, h; y)$ when $y \ge 1$. -/
theorem mul_combinationsWithRep_of_pos (f g h : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    y * combinationsWithRep f g h y =
      combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := Nat.exists_eq_add_of_le' hy
  rw [combinationsWithRep_def, combinationsWithRep_def, Nat.add_sub_cancel]
  generalize countLeLeLeLe f g h (f - 1) g h h = p
  by_cases hp : p = 0
  · subst hp; rcases k with _ | k <;> simp
  have hpk : p + (k + 1) - 1 = (p + k - 1) + 1 := by omega
  rw [hpk, mul_comm (k + 1), ← Nat.add_one_mul_choose_eq (p + k - 1) k, mul_comm]

/-- Unconditional binomial absorption identity for $w(f, g, h; y)$ for all $y \in \mathbb{N}$. -/
theorem mul_combinationsWithRep (f g h y : ℕ) :
    y * combinationsWithRep f g h y =
      combinationsWithRep f g h (y - 1) *
        (if y = 0 then 0 else countLeLeLeLe f g h (f - 1) g h h + y - 1) := by
  split_ifs with hy
  · subst hy; simp
  · exact mul_combinationsWithRep_of_pos f g h (Nat.pos_of_ne_zero hy)

/-- Exact integer-division recurrence for $w(f, g, h; y)$ when $y \ge 1$. -/
theorem combinationsWithRep_eq_mul_div (f g h : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    combinationsWithRep f g h y =
      (combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y := by
  rw [← mul_combinationsWithRep_of_pos f g h hy, Nat.mul_div_cancel_left _ (by omega)]

/-- The finite summation range of valid C1-branch multiplicities $y$. -/
def validYRange (n s m f g h k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((n - 1) / f)).filter fun y ↦
    (1 ≤ g → y ≤ s / g) ∧ (1 ≤ h + k → y ≤ m / (h + k))

theorem validYRange_def (n s m f g h k : ℕ) :
    validYRange n s m f g h k =
      (Finset.Icc 1 ((n - 1) / f)).filter fun y ↦
        (1 ≤ g → y ≤ s / g) ∧ (1 ≤ h + k → y ≤ m / (h + k)) := by
  unfold validYRange; rfl

@[simp, grind =] theorem mem_validYRange_iff {n s m f g h k y : ℕ} :
    y ∈ validYRange n s m f g h k ↔
      (1 ≤ y ∧ y ≤ (n - 1) / f) ∧ (1 ≤ g → y ≤ s / g) ∧ (1 ≤ h + k → y ≤ m / (h + k)) := by
  rw [validYRange_def, Finset.mem_filter, Finset.mem_Icc]

/-- Multiplicative characterization of `y ∈ validYRange n s m f g h k` when `1 ≤ f`. -/
theorem mem_validYRange_iff_mul_le {n s m f g h k y : ℕ} (hf : 1 ≤ f) :
    y ∈ validYRange n s m f g h k ↔ 1 ≤ y ∧ y * f ≤ n - 1 ∧ y * g ≤ s ∧ y * (h + k) ≤ m := by
  rw [mem_validYRange_iff, Nat.le_div_iff_mul_le (by omega)]
  have hg_iff : (1 ≤ g → y ≤ s / g) ↔ y * g ≤ s := by
    by_cases hg : 1 ≤ g
    · rw [imp_iff_right hg, Nat.le_div_iff_mul_le (by omega)]
    · have hg0 : g = 0 := by omega
      subst hg0; simp
  have hhk_iff : (1 ≤ h + k → y ≤ m / (h + k)) ↔ y * (h + k) ≤ m := by
    by_cases hhk : 1 ≤ h + k
    · rw [imp_iff_right hhk, Nat.le_div_iff_mul_le (by omega)]
    · have hhk0 : h + k = 0 := by omega
      simp [hhk0]
  rw [hg_iff, hhk_iff, and_assoc]

end CombinationsWithRep

/-! ### 2. Master C1-Decomposition Recurrence for `countEqEqEqEq` -/

section MasterRecurrence

/-- Predicate identifying a root branch `b = (e(r_P v), [P_v])` satisfying Condition (C1). -/
def isC1Branch (f g h k : ℕ) (b : ℕ × IsoClass) : Prop :=
  b.1 = k ∧ b.2 ∈ subproblemLeLeLeLe f g h (f - 1) g h h

theorem isC1Branch_iff {f g h k : ℕ} {b : ℕ × IsoClass} :
    isC1Branch f g h k b ↔
      b.1 = k ∧ b.2.vertexCount = f ∧ b.2.totalSelfLoops = g ∧ b.2.totalMultEdges = h := by
  rw [isC1Branch, ← isoClassFinset_eq_subproblemLeLeLeLe, mem_isoClassFinset_iff]

/-- Bridge between `isC1Branch` on `P.branchPair v` and Condition (C1) (`P.SatisfiesC1`). -/
theorem isC1Branch_branchPair_iff {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    {f g h k : ℕ} {v : V} :
    isC1Branch f g h k (P.branchPair v) ↔ P.SatisfiesC1 f g h k v := by
  classical
  let _ : Fintype (P.isTree.sector P.root v) := Fintype.ofFinite _
  rw [isC1Branch_iff, satisfiesC1_def, branchPair_fst, branchPair_snd,
    IsoClass.vertexCount_toIsoClass, IsoClass.totalSelfLoops_toIsoClass,
    IsoClass.totalMultEdges_toIsoClass, P.descendantSubgraph_vertexCount,
    P.descendantSubgraph_totalSelfLoops, P.descendantSubgraph_totalMultEdges]
  exact ⟨fun ⟨hk, hv, hs, hm⟩ ↦ ⟨hv, hs, hm, hk⟩, fun ⟨hv, hs, hm, hk⟩ ↦ ⟨hk, hv, hs, hm⟩⟩

/-- Predicate identifying a root branch `b = (e(r_P v), [P_v])` satisfying one of the residual
Conditions (C2)–(C5). -/
def isResidualBranch (f g h k : ℕ) (b : ℕ × IsoClass) : Prop :=
  b.2.vertexCount ≤ f ∧
    (b.2.vertexCount = f → b.2.totalSelfLoops ≤ g) ∧
    (b.2.vertexCount = f ∧ b.2.totalSelfLoops = g → b.2.totalMultEdges ≤ h) ∧
    (b.2.vertexCount = f ∧ b.2.totalSelfLoops = g ∧ b.2.totalMultEdges = h → b.1 < k)

theorem not_isC1Branch_of_isResidualBranch {f g h k : ℕ} {b : ℕ × IsoClass}
    (hr : isResidualBranch f g h k b) : ¬isC1Branch f g h k b := by
  rw [isC1Branch_iff]
  rintro ⟨hk, hv, hs, hm⟩
  have := hr.2.2.2 ⟨hv, hs, hm⟩
  omega

theorem isC1Branch_or_isResidualBranch_iff {f g h k : ℕ} {b : ℕ × IsoClass} :
    isC1Branch f g h k b ∨ isResidualBranch f g h k b ↔
      b.2.vertexCount ≤ f ∧
        (b.2.vertexCount = f → b.2.totalSelfLoops ≤ g) ∧
        (b.2.vertexCount = f ∧ b.2.totalSelfLoops = g → b.2.totalMultEdges ≤ h) ∧
        (b.2.vertexCount = f ∧ b.2.totalSelfLoops = g ∧ b.2.totalMultEdges = h → b.1 ≤ k) := by
  rw [isC1Branch_iff, isResidualBranch]
  omega

/-- For $f \ge 1$, `c ∈ subproblemEqEqEqEq n s m f g h k` iff `c ∈ isoClassFinset n s m`, at
least one root branch of `c` satisfies `isC1Branch f g h k`, and every root branch of `c`
satisfies `isC1Branch f g h k` or `isResidualBranch f g h k`. -/
theorem mem_subproblemEqEqEqEq_iff_rootBranches {n s m f g h k : ℕ} (hf : 1 ≤ f) {c : IsoClass} :
    c ∈ subproblemEqEqEqEq n s m f g h k ↔
      c ∈ isoClassFinset n s m ∧
        (∃ b ∈ c.rootBranches, isC1Branch f g h k b) ∧
        (∀ b ∈ c.rootBranches, isC1Branch f g h k b ∨ isResidualBranch f g h k b) := by
  classical
  rw [mem_subproblemEqEqEqEq_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨⟨b₀, hb₀, hb₀_c1⟩, hall⟩ ↦ ?_⟩
  · have hc2 : 2 ≤ c.vertexCount := by
      have hpos := c.vertexCount_pos
      by_contra hlt
      have h0 := c.maxVertices_eq_zero_of_vertexCount_eq_one (by omega)
      omega
    obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ :=
      c.exists_mem_rootBranches_eq_max_of_two_le_vertexCount hc2
    refine ⟨⟨b, hb, isC1Branch_iff.mpr ⟨hb4.trans h4, hb1.trans h1, hb2.trans h2, hb3.trans h3⟩⟩,
      fun b' hb' ↦ isC1Branch_or_isResidualBranch_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · exact h1 ▸ c.le_maxVertices_of_mem_rootBranches hb'
    · intro hv'; exact h2 ▸ c.le_maxSelfLoops_of_mem_rootBranches hb' (hv'.trans h1.symm)
    · rintro ⟨hv', hs'⟩
      exact h3 ▸ c.le_maxMultEdges_of_mem_rootBranches hb' (hv'.trans h1.symm) (hs'.trans h2.symm)
    · rintro ⟨hv', hs', hm'⟩
      exact h4 ▸ c.le_maxRootMultEdges_of_mem_rootBranches hb'
        (hv'.trans h1.symm) (hs'.trans h2.symm) (hm'.trans h3.symm)
  · obtain ⟨hb₀_k, hb₀_v, hb₀_s, hb₀_m⟩ := isC1Branch_iff.mp hb₀_c1
    have h1 : c.maxVertices = f := by
      refine le_antisymm ?_ (hb₀_v ▸ c.le_maxVertices_of_mem_rootBranches hb₀)
      rw [c.maxVertices_eq_rootBranches, Multiset.sup_le]; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact (isC1Branch_or_isResidualBranch_iff.mp (hall b hb)).1
    have h2 : c.maxSelfLoops = g := by
      refine le_antisymm ?_
        (hb₀_s ▸ c.le_maxSelfLoops_of_mem_rootBranches hb₀ (hb₀_v.trans h1.symm))
      rw [c.maxSelfLoops_eq_rootBranches, Multiset.sup_le]; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      rw [Multiset.mem_filter] at hb
      exact (isC1Branch_or_isResidualBranch_iff.mp (hall b hb.1)).2.1 (hb.2.trans h1)
    have h3 : c.maxMultEdges = h := by
      refine le_antisymm ?_ (hb₀_m ▸
        c.le_maxMultEdges_of_mem_rootBranches hb₀ (hb₀_v.trans h1.symm) (hb₀_s.trans h2.symm))
      rw [c.maxMultEdges_eq_rootBranches, Multiset.sup_le]; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      rw [Multiset.mem_filter] at hb
      exact (isC1Branch_or_isResidualBranch_iff.mp (hall b hb.1)).2.2.1
        ⟨hb.2.1.trans h1, hb.2.2.trans h2⟩
    have h4 : c.maxRootMultEdges = k := by
      refine le_antisymm ?_ (hb₀_k ▸ c.le_maxRootMultEdges_of_mem_rootBranches hb₀
        (hb₀_v.trans h1.symm) (hb₀_s.trans h2.symm) (hb₀_m.trans h3.symm))
      rw [c.maxRootMultEdges_eq_rootBranches, Multiset.sup_le]; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      rw [Multiset.mem_filter] at hb
      exact (isC1Branch_or_isResidualBranch_iff.mp (hall b hb.1)).2.2.2
        ⟨hb.2.1.trans h1, hb.2.2.1.trans h2, hb.2.2.2.trans h3⟩
    exact ⟨h1, h2, h3, h4⟩

/-- The number $y$ of root branches of `c : IsoClass` satisfying `isC1Branch f g h k`. -/
noncomputable def c1BranchCount (f g h k : ℕ) (c : IsoClass) : ℕ := by
  classical exact (c.rootBranches.filter (isC1Branch f g h k)).card

theorem c1BranchCount_def {f g h k : ℕ} (c : IsoClass) :
    ∀ [DecidablePred (isC1Branch f g h k)],
      c1BranchCount f g h k c = (c.rootBranches.filter (isC1Branch f g h k)).card := by
  intro _; unfold c1BranchCount; congr

/-- Bridge between `c1BranchCount` on `P.toIsoClass` and `P.c1Count`. -/
theorem c1BranchCount_toIsoClass {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (f g h k : ℕ) :
    c1BranchCount f g h k P.toIsoClass = P.c1Count f g h k := by
  classical
  rw [c1BranchCount_def, IsoClass.rootBranches_toIsoClass, rootBranches_def,
    Multiset.filter_map, Multiset.card_map, c1Count_def]
  have hfilt :
      P.rootNeighbors.filter (fun v ↦ isC1Branch f g h k (P.branchPair v)) =
        P.c1Neighbors f g h k := by
    ext v
    rw [Finset.mem_filter, P.mem_rootNeighbors_iff, P.mem_c1Neighbors_iff,
      isC1Branch_branchPair_iff]
  rw [← hfilt, Finset.card_def, Finset.filter_val]
  congr

/-- The finite set of residual isomorphism classes $F \in \mathcal{P}(n', s', m')$ all of whose
root branches satisfy `isResidualBranch f g h k`. -/
noncomputable def residualFinset (n' s' m' f g h k : ℕ) : Finset IsoClass := by
  classical exact (isoClassFinset n' s' m').filter fun cF ↦
    ∀ b ∈ cF.rootBranches, isResidualBranch f g h k b

@[simp, grind =] theorem mem_residualFinset_iff {n' s' m' f g h k : ℕ} {cF : IsoClass} :
    cF ∈ residualFinset n' s' m' f g h k ↔
      cF ∈ isoClassFinset n' s' m' ∧ ∀ b ∈ cF.rootBranches, isResidualBranch f g h k b := by
  classical unfold residualFinset; exact Finset.mem_filter

/-- When $f \ge 1$, membership of `cF` in `residualFinset n' s' m' f g h k` is equivalent to the
hierarchical subproblem-maxima conditions on `cF`. -/
theorem mem_residualFinset_iff_max {n' s' m' f g h k : ℕ} (hf : 1 ≤ f) {cF : IsoClass} :
    cF ∈ residualFinset n' s' m' f g h k ↔
      cF ∈ isoClassFinset n' s' m' ∧
        cF.maxVertices ≤ f ∧
        (cF.maxVertices = f → cF.maxSelfLoops ≤ g) ∧
        (cF.maxVertices = f ∧ cF.maxSelfLoops = g → cF.maxMultEdges ≤ h) ∧
        (cF.maxVertices = f ∧ cF.maxSelfLoops = g ∧ cF.maxMultEdges = h →
          cF.maxRootMultEdges < k) := by
  classical
  rw [mem_residualFinset_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, fun ⟨h1, h2, h3, h4⟩ b hb ↦ ?_⟩
  · have hmaxV : cF.maxVertices ≤ f := by
      rw [cF.maxVertices_eq_rootBranches, Multiset.sup_le]
      intro x hx; rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩; exact (hall b hb).1
    have hex (hV : cF.maxVertices = f) : ∃ b ∈ cF.rootBranches, b.2.vertexCount = cF.maxVertices ∧
        b.2.totalSelfLoops = cF.maxSelfLoops ∧ b.2.totalMultEdges = cF.maxMultEdges ∧
        b.1 = cF.maxRootMultEdges := by
      refine cF.exists_mem_rootBranches_eq_max_of_two_le_vertexCount ?_
      have hpos := cF.vertexCount_pos; by_contra hlt
      have h0 := cF.maxVertices_eq_zero_of_vertexCount_eq_one (by omega); omega
    refine ⟨hmaxV, fun hV ↦ ?_, fun ⟨hV, hS⟩ ↦ ?_, fun ⟨hV, hS, hM⟩ ↦ ?_⟩
    · obtain ⟨b, hb, hb1, hb2, _, _⟩ := hex hV; rw [← hb2]; exact (hall b hb).2.1 (hb1.trans hV)
    · obtain ⟨b, hb, hb1, hb2, hb3, _⟩ := hex hV
      rw [← hb3]; exact (hall b hb).2.2.1 ⟨hb1.trans hV, hb2.trans hS⟩
    · obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ := hex hV
      rw [← hb4]; exact (hall b hb).2.2.2 ⟨hb1.trans hV, hb2.trans hS, hb3.trans hM⟩
  · have hbv : b.2.vertexCount ≤ cF.maxVertices := cF.le_maxVertices_of_mem_rootBranches hb
    have hV (hbf : b.2.vertexCount = f) : cF.maxVertices = f := by omega
    have hS (hbf : b.2.vertexCount = f) (hbs : b.2.totalSelfLoops = g) : cF.maxSelfLoops = g := by
      have := cF.le_maxSelfLoops_of_mem_rootBranches hb (hbf.trans (hV hbf).symm)
      have := h2 (hV hbf); omega
    refine ⟨hbv.trans h1, fun hbf ↦ ?_, fun ⟨hbf, hbs⟩ ↦ ?_, fun ⟨hbf, hbs, hbm⟩ ↦ ?_⟩
    · exact (cF.le_maxSelfLoops_of_mem_rootBranches hb (hbf.trans (hV hbf).symm)).trans
        (h2 (hV hbf))
    · exact (cF.le_maxMultEdges_of_mem_rootBranches hb (hbf.trans (hV hbf).symm)
        (hbs.trans (hS hbf hbs).symm)).trans (h3 ⟨hV hbf, hS hbf hbs⟩)
    · have hbml := cF.le_maxMultEdges_of_mem_rootBranches hb (hbf.trans (hV hbf).symm)
        (hbs.trans (hS hbf hbs).symm)
      have hMl := h3 ⟨hV hbf, hS hbf hbs⟩; have hM : cF.maxMultEdges = h := by omega
      exact lt_of_le_of_lt
        (cF.le_maxRootMultEdges_of_mem_rootBranches hb (hbf.trans (hV hbf).symm)
          (hbs.trans (hS hbf hbs).symm) (hbm.trans hM.symm))
        (h4 ⟨hV hbf, hS hbf hbs, hM⟩)

/-- **Residual family decomposition**: for $f \ge 1$, `residualFinset n' s' m' f g h k` is the
union of the four residual subproblem families. -/
theorem residualFinset_eq_union {n' s' m' f g h k : ℕ} (hf : 1 ≤ f) :
    ∀ [DecidableEq IsoClass],
      residualFinset n' s' m' f g h k =
        (if 1 ≤ k then subproblemEqEqEqLe n' s' m' f g h (min m' (k - 1)) else ∅) ∪
          (if 1 ≤ h then subproblemEqEqLeLe n' s' m' f g (min m' (h - 1)) m' else ∅) ∪
          (if 1 ≤ g then subproblemEqLeLeLe n' s' m' f (min s' (g - 1)) m' m' else ∅) ∪
          subproblemLeLeLeLe n' s' m' (min (n' - 1) (f - 1)) s' m' m' := by
  intro _
  ext cF; simp only [Finset.mem_union, mem_residualFinset_iff_max hf]
  have hbound (hc : cF ∈ isoClassFinset n' s' m') :
      cF.maxVertices ≤ n' - 1 ∧ cF.maxSelfLoops ≤ s' ∧
        cF.maxMultEdges ≤ m' ∧ cF.maxRootMultEdges ≤ m' := by
    obtain ⟨hn', hs', hm'⟩ := mem_isoClassFinset_iff.mp hc
    exact ⟨hn' ▸ cF.maxVertices_le_vertexCount_sub_one, hs' ▸ cF.maxSelfLoops_le_totalSelfLoops,
      hm' ▸ cF.maxMultEdges_le_totalMultEdges, hm' ▸ cF.maxRootMultEdges_le_totalMultEdges⟩
  have h1 :
      cF ∈ (if 1 ≤ k then subproblemEqEqEqLe n' s' m' f g h (min m' (k - 1)) else ∅) ↔
        cF ∈ isoClassFinset n' s' m' ∧ cF.maxVertices = f ∧ cF.maxSelfLoops = g ∧
          cF.maxMultEdges = h ∧ cF.maxRootMultEdges < k := by
    split_ifs with hk
    · rw [mem_subproblemEqEqEqLe_iff]; refine and_congr_right fun hc ↦ ?_
      have := hbound hc; omega
    · simp only [Finset.notMem_empty, false_iff]; omega
  have h2 :
      cF ∈ (if 1 ≤ h then subproblemEqEqLeLe n' s' m' f g (min m' (h - 1)) m' else ∅) ↔
        cF ∈ isoClassFinset n' s' m' ∧ cF.maxVertices = f ∧ cF.maxSelfLoops = g ∧
          cF.maxMultEdges < h := by
    split_ifs with hh
    · rw [mem_subproblemEqEqLeLe_iff]; refine and_congr_right fun hc ↦ ?_
      have := hbound hc; omega
    · simp only [Finset.notMem_empty, false_iff]; omega
  have h3 :
      cF ∈ (if 1 ≤ g then subproblemEqLeLeLe n' s' m' f (min s' (g - 1)) m' m' else ∅) ↔
        cF ∈ isoClassFinset n' s' m' ∧ cF.maxVertices = f ∧ cF.maxSelfLoops < g := by
    split_ifs with hg
    · rw [mem_subproblemEqLeLeLe_iff]; refine and_congr_right fun hc ↦ ?_
      have := hbound hc; omega
    · simp only [Finset.notMem_empty, false_iff]; omega
  have h4 :
      cF ∈ subproblemLeLeLeLe n' s' m' (min (n' - 1) (f - 1)) s' m' m' ↔
        cF ∈ isoClassFinset n' s' m' ∧ cF.maxVertices < f := by
    rw [mem_subproblemLeLeLeLe_iff]; refine and_congr_right fun hc ↦ ?_; have := hbound hc; omega
  rw [h1, h2, h3, h4]
  by_cases hc : cF ∈ isoClassFinset n' s' m'
  · simp only [hc, true_and]; omega
  · simp [hc]

/-- Bridge between `residualFinset` and the residual families `residualFamily1`–`residualFamily4`
of Lemma 1(ii). -/
theorem residualFinset_eq_union_residualFamilies {n s m f g h k y : ℕ} (hf : 1 ≤ f) :
    ∀ [DecidableEq IsoClass],
      residualFinset (n - y * f) (s - y * g) (m - y * (h + k)) f g h k =
        (if 1 ≤ k then residualFamily1 n s m f g h k y else ∅) ∪
          (if 1 ≤ h then residualFamily2 n s m f g h k y else ∅) ∪
          (if 1 ≤ g then residualFamily3 n s m f g h k y else ∅) ∪
          residualFamily4 n s m f g h k y := by
  intro _; rw [residualFinset_eq_union hf, residualFamily1_def, residualFamily2_def,
    residualFamily3_def, residualFamily4_def]

/-- Cardinality of `residualFinset n' s' m' f g h k` for $f \ge 1$ as the sum of the four
mutually disjoint residual subproblem counts. -/
theorem card_residualFinset {n' s' m' f g h k : ℕ} (hf : 1 ≤ f) :
    (residualFinset n' s' m' f g h k).card =
      (if 1 ≤ k then countEqEqEqLe n' s' m' f g h (min m' (k - 1)) else 0) +
        (if 1 ≤ h then countEqEqLeLe n' s' m' f g (min m' (h - 1)) m' else 0) +
        (if 1 ≤ g then countEqLeLeLe n' s' m' f (min s' (g - 1)) m' m' else 0) +
        countLeLeLeLe n' s' m' (min (n' - 1) (f - 1)) s' m' m' := by
  classical
  let A₁ := if 1 ≤ k then subproblemEqEqEqLe n' s' m' f g h (min m' (k - 1)) else ∅
  let A₂ := if 1 ≤ h then subproblemEqEqLeLe n' s' m' f g (min m' (h - 1)) m' else ∅
  let A₃ := if 1 ≤ g then subproblemEqLeLeLe n' s' m' f (min s' (g - 1)) m' m' else ∅
  let A₄ := subproblemLeLeLeLe n' s' m' (min (n' - 1) (f - 1)) s' m' m'
  have hmem₁ {c : IsoClass} (hc : c ∈ A₁) :
      c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges = h := by
    dsimp [A₁] at hc; split_ifs at hc; swap; · exact (Finset.notMem_empty c hc).elim
    obtain ⟨_, h1, h2, h3, _⟩ := mem_subproblemEqEqEqLe_iff.mp hc; exact ⟨h1, h2, h3⟩
  have hmem₂ {c : IsoClass} (hc : c ∈ A₂) :
      c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges < h := by
    dsimp [A₂] at hc; split_ifs at hc; swap; · exact (Finset.notMem_empty c hc).elim
    obtain ⟨_, h1, h2, h3, _⟩ := mem_subproblemEqEqLeLe_iff.mp hc; exact ⟨h1, h2, by omega⟩
  have hmem₃ {c : IsoClass} (hc : c ∈ A₃) : c.maxVertices = f ∧ c.maxSelfLoops < g := by
    dsimp [A₃] at hc; split_ifs at hc; swap; · exact (Finset.notMem_empty c hc).elim
    obtain ⟨_, h1, h2, _, _⟩ := mem_subproblemEqLeLeLe_iff.mp hc; exact ⟨h1, by omega⟩
  have hmem₄ {c : IsoClass} (hc : c ∈ A₄) : c.maxVertices < f := by
    obtain ⟨_, h1, _, _, _⟩ := mem_subproblemLeLeLeLe_iff.mp hc; omega
  have hd12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    have := hmem₁ hc1; have := hmem₂ hc2; omega
  have hd123 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr fun c hc12 hc3 ↦ by
    have := hmem₃ hc3
    rcases Finset.mem_union.mp hc12 with h | h <;> [have := hmem₁ h; have := hmem₂ h] <;> omega
  have hd1234 : Disjoint (A₁ ∪ A₂ ∪ A₃) A₄ := Finset.disjoint_left.mpr fun c hc123 hc4 ↦ by
    have := hmem₄ hc4
    rcases Finset.mem_union.mp hc123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h | h <;> [have := hmem₁ h; have := hmem₂ h] <;> omega
    · have := hmem₃ h3; omega
  rw [residualFinset_eq_union hf]; change (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card = _
  rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, countLeLeLeLe_def,
    show A₁.card = if 1 ≤ k then countEqEqEqLe n' s' m' f g h (min m' (k - 1)) else 0 by
      dsimp [A₁]; split_ifs <;> [exact (countEqEqEqLe_def ..).symm; rfl],
    show A₂.card = if 1 ≤ h then countEqEqLeLe n' s' m' f g (min m' (h - 1)) m' else 0 by
      dsimp [A₂]; split_ifs <;> [exact (countEqEqLeLe_def ..).symm; rfl],
    show A₃.card = if 1 ≤ g then countEqLeLeLe n' s' m' f (min s' (g - 1)) m' m' else 0 by
      dsimp [A₃]; split_ifs <;> [exact (countEqLeLeLe_def ..).symm; rfl]]

/-- The slice of `subproblemEqEqEqEq n s m f g h k` having `c1BranchCount f g h k c = y`. -/
noncomputable def sliceFinset (n s m f g h k y : ℕ) : Finset IsoClass := by
  classical exact (subproblemEqEqEqEq n s m f g h k).filter fun c ↦ c1BranchCount f g h k c = y

@[simp, grind =] theorem mem_sliceFinset_iff {n s m f g h k y : ℕ} {c : IsoClass} :
    c ∈ sliceFinset n s m f g h k y ↔
      c ∈ subproblemEqEqEqEq n s m f g h k ∧ c1BranchCount f g h k c = y := by
  classical unfold sliceFinset; exact Finset.mem_filter

/-- Explicit synthesis map gluing a `y`-element multiset `D : Sym IsoClass y` of C1 descendant
subgraphs onto a residual isomorphism class `cF : IsoClass`. -/
noncomputable def glueC1AndResidual (k : ℕ) {y : ℕ} (p : Sym IsoClass y × IsoClass) : IsoClass :=
  IsoClass.rootDecompEquiv.symm
    (p.2.rootSelfLoops, (p.1 : Multiset IsoClass).map (fun d ↦ (k, d)) + p.2.rootBranches)

@[simp] theorem glueC1AndResidual_rootSelfLoops (k : ℕ) {y : ℕ} (p : Sym IsoClass y × IsoClass) :
    (glueC1AndResidual k p).rootSelfLoops = p.2.rootSelfLoops := by
  unfold glueC1AndResidual; exact IsoClass.rootSelfLoops_rootDecompEquiv_symm _

@[simp] theorem glueC1AndResidual_rootBranches (k : ℕ) {y : ℕ} (p : Sym IsoClass y × IsoClass) :
    (glueC1AndResidual k p).rootBranches =
      (p.1 : Multiset IsoClass).map (fun d ↦ (k, d)) + p.2.rootBranches := by
  unfold glueC1AndResidual; exact IsoClass.rootBranches_rootDecompEquiv_symm _

private theorem sum_map_const_of_forall_eq {α : Type*} (M : Multiset α) (f : α → ℕ) (v : ℕ)
    (h : ∀ x ∈ M, f x = v) : (M.map f).sum = M.card * v := by
  rw [Multiset.map_congr rfl fun x hx ↦ h x hx, Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul]

private theorem rootBranches_split_counts {f g h k : ℕ} {c cF : IsoClass}
    {B₁ : Multiset (ℕ × IsoClass)} (hs0 : c.rootSelfLoops = cF.rootSelfLoops)
    (hbr : c.rootBranches = B₁ + cF.rootBranches) (hB₁ : ∀ b ∈ B₁, isC1Branch f g h k b) :
    c.vertexCount = B₁.card * f + cF.vertexCount ∧
      c.totalSelfLoops = B₁.card * g + cF.totalSelfLoops ∧
      c.totalMultEdges = B₁.card * (h + k) + cF.totalMultEdges := by
  have hB₁_v := sum_map_const_of_forall_eq B₁ (fun b ↦ b.2.vertexCount) f fun b hb ↦
    (isC1Branch_iff.mp (hB₁ b hb)).2.1
  have hB₁_s := sum_map_const_of_forall_eq B₁ (fun b ↦ b.2.totalSelfLoops) g fun b hb ↦
    (isC1Branch_iff.mp (hB₁ b hb)).2.2.1
  have hB₁_m := sum_map_const_of_forall_eq B₁ (fun b ↦ b.2.totalMultEdges + b.1) (h + k)
    fun b hb ↦ by obtain ⟨_, _, _, hm'⟩ := isC1Branch_iff.mp (hB₁ b hb); omega
  have hv := c.vertexCount_eq_rootBranches; have hvF := cF.vertexCount_eq_rootBranches
  have hs := c.totalSelfLoops_eq_rootBranches; have hsF := cF.totalSelfLoops_eq_rootBranches
  have hm := c.totalMultEdges_eq_rootBranches; have hmF := cF.totalMultEdges_eq_rootBranches
  rw [hbr, Multiset.map_add, Multiset.sum_add, hB₁_v] at hv
  rw [hs0, hbr, Multiset.map_add, Multiset.sum_add, hB₁_s] at hs
  rw [hbr, Multiset.map_add, Multiset.sum_add, hB₁_m] at hm
  exact ⟨by omega, by omega, by omega⟩

private theorem filter_isC1Branch_map_pair {f g h : ℕ} (k : ℕ)
    [DecidablePred (isC1Branch f g h k)] (M : Multiset IsoClass)
    (hM : ∀ d ∈ M, d ∈ subproblemLeLeLeLe f g h (f - 1) g h h) :
    (M.map fun d ↦ (k, d)).filter (isC1Branch f g h k) = M.map fun d ↦ (k, d) := by
  rw [Multiset.filter_eq_self]
  intro b hb; rcases Multiset.mem_map.mp hb with ⟨d, hd, rfl⟩; exact ⟨rfl, hM d hd⟩

private theorem filter_isC1Branch_eq_zero_of_isResidualBranch {f g h k : ℕ}
    [DecidablePred (isC1Branch f g h k)] {B : Multiset (ℕ × IsoClass)}
    (hB : ∀ b ∈ B, isResidualBranch f g h k b) :
    B.filter (isC1Branch f g h k) = 0 := by
  rw [Multiset.filter_eq_nil]; intro b hb; exact not_isC1Branch_of_isResidualBranch (hB b hb)

/-- Every `c ∈ subproblemEqEqEqEq n s m f g h k` (with $f \ge 1$) has C1-branch count
`c1BranchCount f g h k c ∈ validYRange n s m f g h k`. -/
theorem c1BranchCount_mem_validYRange {n s m f g h k : ℕ} (hf : 1 ≤ f) {c : IsoClass}
    (hc : c ∈ subproblemEqEqEqEq n s m f g h k) :
    c1BranchCount f g h k c ∈ validYRange n s m f g h k := by
  classical
  obtain ⟨hc_iso, ⟨b₀, hb₀, hb₀_c1⟩, _⟩ := (mem_subproblemEqEqEqEq_iff_rootBranches hf).mp hc
  obtain ⟨hn, hs, hm⟩ := mem_isoClassFinset_iff.mp hc_iso
  let B₁ := c.rootBranches.filter (isC1Branch f g h k)
  let B₂ := c.rootBranches.filter fun b ↦ ¬isC1Branch f g h k b
  let cF : IsoClass := IsoClass.rootDecompEquiv.symm (c.rootSelfLoops, B₂)
  have hsplit : c.rootBranches = B₁ + cF.rootBranches := by
    rw [IsoClass.rootBranches_rootDecompEquiv_symm]; exact (Multiset.filter_add_not _ _).symm
  have hy_def : c1BranchCount f g h k c = B₁.card := c1BranchCount_def c
  have hy_pos : 1 ≤ B₁.card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨b₀, Multiset.mem_filter.mpr ⟨hb₀, hb₀_c1⟩⟩
  obtain ⟨hv, hs', hm'⟩ := rootBranches_split_counts (by simp [cF]) hsplit fun _ hb ↦
    (Multiset.mem_filter.mp hb).2
  have := cF.vertexCount_pos; rw [mem_validYRange_iff_mul_le hf, hy_def]
  exact ⟨hy_pos, by omega, by omega, by omega⟩

/-- For each $y \in \text{validYRange } n\ s\ m\ f\ g\ h\ k$ (with $f \ge 1$), the slice
`sliceFinset n s m f g h k y` has cardinality equal to `combinationsWithRep f g h y` times the
cardinality of `residualFinset (n - y * f) (s - y * g) (m - y * (h + k)) f g h k`. -/
theorem card_sliceFinset {n s m f g h k y : ℕ} (hf : 1 ≤ f) (hy : y ∈ validYRange n s m f g h k) :
    (sliceFinset n s m f g h k y).card =
      combinationsWithRep f g h y *
        (residualFinset (n - y * f) (s - y * g) (m - y * (h + k)) f g h k).card := by
  classical
  obtain ⟨hy1, hyf, hyg, hyhk⟩ := (mem_validYRange_iff_mul_le hf).mp hy
  let S₁ := (subproblemLeLeLeLe f g h (f - 1) g h h).sym y
  let S₂ := residualFinset (n - y * f) (s - y * g) (m - y * (h + k)) f g h k
  rw [← card_sym_subproblem f g h y, ← Finset.card_product S₁ S₂]; symm
  refine Finset.card_bij (fun p _ ↦ glueC1AndResidual k p) (fun ⟨D, cF⟩ hp ↦ ?_)
    (fun ⟨D₁, cF₁⟩ hp₁ ⟨D₂, cF₂⟩ hp₂ heq ↦ ?_) (fun c hc ↦ ?_)
  · obtain ⟨hD, hcF⟩ := Finset.mem_product.mp hp; dsimp only at hD hcF
    rw [Finset.mem_sym_iff] at hD; obtain ⟨hcF_iso, hcF_res⟩ := mem_residualFinset_iff.mp hcF
    obtain ⟨hcF_n, hcF_s, hcF_m⟩ := mem_isoClassFinset_iff.mp hcF_iso
    let c := glueC1AndResidual k (D, cF)
    let B₁ : Multiset (ℕ × IsoClass) := (D : Multiset IsoClass).map fun d ↦ (k, d)
    have hB₁_card : B₁.card = y := by dsimp [B₁]; rw [Multiset.card_map, Sym.card_coe]
    have hB₁_c1 : ∀ b ∈ B₁, isC1Branch f g h k b := by
      intro b hb; rcases Multiset.mem_map.mp hb with ⟨d, hd, rfl⟩; exact ⟨rfl, hD d hd⟩
    obtain ⟨hv, hs', hm'⟩ := rootBranches_split_counts
      (glueC1AndResidual_rootSelfLoops k (D, cF)) (glueC1AndResidual_rootBranches k (D, cF))
      hB₁_c1
    rw [hB₁_card, hcF_n] at hv; rw [hB₁_card, hcF_s] at hs'; rw [hB₁_card, hcF_m] at hm'
    have hc_c1 : c1BranchCount f g h k c = y := by
      rw [c1BranchCount_def, glueC1AndResidual_rootBranches]; dsimp only
      rw [Multiset.filter_add, filter_isC1Branch_map_pair k (D : Multiset IsoClass) hD,
        filter_isC1Branch_eq_zero_of_isResidualBranch hcF_res, add_zero, hB₁_card]
    rw [mem_sliceFinset_iff, mem_subproblemEqEqEqEq_iff_rootBranches hf, mem_isoClassFinset_iff]
    refine ⟨⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩, hc_c1⟩
    · obtain ⟨b, hb⟩ := (Multiset.card_pos_iff_exists_mem (s := B₁)).mp (hB₁_card.symm ▸ hy1)
      refine ⟨b, ?_, hB₁_c1 b hb⟩
      rw [glueC1AndResidual_rootBranches]; exact Multiset.mem_add.mpr (Or.inl hb)
    · intro b hb; rw [glueC1AndResidual_rootBranches, Multiset.mem_add] at hb
      exact hb.elim (fun hb₁ ↦ Or.inl (hB₁_c1 b hb₁)) (fun hb₂ ↦ Or.inr (hcF_res b hb₂))
  · obtain ⟨hD₁, hcF₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hD₂, hcF₂⟩ := Finset.mem_product.mp hp₂
    dsimp only at hD₁ hcF₁ hD₂ hcF₂; rw [Finset.mem_sym_iff] at hD₁ hD₂
    obtain ⟨_, hcF₁_res⟩ := mem_residualFinset_iff.mp hcF₁
    obtain ⟨_, hcF₂_res⟩ := mem_residualFinset_iff.mp hcF₂
    have hs_eq : cF₁.rootSelfLoops = cF₂.rootSelfLoops := by
      simpa using congrArg IsoClass.rootSelfLoops heq
    have hb_eq : ((D₁ : Multiset IsoClass).map fun d ↦ (k, d)) + cF₁.rootBranches =
        ((D₂ : Multiset IsoClass).map fun d ↦ (k, d)) + cF₂.rootBranches := by
      simpa using congrArg IsoClass.rootBranches heq
    have hflt_c1 : ((D₁ : Multiset IsoClass).map fun d ↦ (k, d)) =
        ((D₂ : Multiset IsoClass).map fun d ↦ (k, d)) := by
      have h := congrArg (Multiset.filter (isC1Branch f g h k)) hb_eq
      rw [Multiset.filter_add, Multiset.filter_add,
        filter_isC1Branch_map_pair k (D₁ : Multiset IsoClass) hD₁,
        filter_isC1Branch_map_pair k (D₂ : Multiset IsoClass) hD₂,
        filter_isC1Branch_eq_zero_of_isResidualBranch hcF₁_res,
        filter_isC1Branch_eq_zero_of_isResidualBranch hcF₂_res, add_zero, add_zero] at h
      exact h
    have hcF_eq : cF₁ = cF₂ := IsoClass.ext_rootBranches hs_eq (add_left_cancel (hflt_c1 ▸ hb_eq))
    have hD_val : (D₁ : Multiset IsoClass) = (D₂ : Multiset IsoClass) := by
      simpa [Multiset.map_map] using congrArg (Multiset.map Prod.snd) hflt_c1
    exact Prod.ext (Sym.ext hD_val) hcF_eq
  · obtain ⟨hc_sub, hc_card⟩ := mem_sliceFinset_iff.mp hc
    obtain ⟨hc_iso, _, hall⟩ := (mem_subproblemEqEqEqEq_iff_rootBranches hf).mp hc_sub
    obtain ⟨hc_n, hc_s, hc_m⟩ := mem_isoClassFinset_iff.mp hc_iso
    let B₁ := c.rootBranches.filter (isC1Branch f g h k)
    let B₂ := c.rootBranches.filter fun b ↦ ¬isC1Branch f g h k b
    have hsplit : c.rootBranches = B₁ + B₂ := (Multiset.filter_add_not _ _).symm
    have hB₁_card : B₁.card = y := by rw [← hc_card, c1BranchCount_def]
    let D : Sym IsoClass y := ⟨B₁.map Prod.snd, by rw [Multiset.card_map, hB₁_card]⟩
    let cF : IsoClass := IsoClass.rootDecompEquiv.symm (c.rootSelfLoops, B₂)
    have hD_map : ((D : Multiset IsoClass).map fun d ↦ (k, d)) = B₁ := by
      change ((B₁.map Prod.snd).map fun d ↦ (k, d)) = B₁; rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun b hb ↦ ?_).trans (Multiset.map_id' B₁)
      exact Prod.ext (Multiset.mem_filter.mp hb).2.1.symm rfl
    have hglue : glueC1AndResidual k (D, cF) = c :=
      IsoClass.ext_rootBranches (by simp [cF]) (by simp [cF, hD_map, hsplit])
    have hD_mem : D ∈ S₁ := by
      rw [Finset.mem_sym_iff]; intro d hd
      rcases Multiset.mem_map.mp hd with ⟨b, hb, rfl⟩; exact (Multiset.mem_filter.mp hb).2.2
    obtain ⟨hv, hs', hm'⟩ := rootBranches_split_counts (c := c) (cF := cF) (B₁ := B₁)
      (by simp [cF]) (by simp [cF, hsplit]) fun _ hb ↦ (Multiset.mem_filter.mp hb).2
    rw [hB₁_card, hc_n] at hv; rw [hB₁_card, hc_s] at hs'; rw [hB₁_card, hc_m] at hm'
    have hcF_mem : cF ∈ S₂ := by
      rw [mem_residualFinset_iff, mem_isoClassFinset_iff]
      refine ⟨⟨by omega, by omega, by omega⟩, fun b hb ↦ ?_⟩
      rw [IsoClass.rootBranches_rootDecompEquiv_symm] at hb; dsimp only at hb
      rw [Multiset.mem_filter] at hb; exact (hall b hb.1).resolve_left hb.2
    exact ⟨(D, cF), Finset.mem_product.mpr ⟨hD_mem, hcF_mem⟩, hglue⟩

/-- **Master C1-Decomposition Recurrence for $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{=})$**: for all
$f \ge 1$, `countEqEqEqEq n s m f g h k` equals the sum over `y ∈ validYRange n s m f g h k` of
`combinationsWithRep f g h y` times the sum of the four residual subproblem counts. -/
theorem countEqEqEqEq_eq_sum_validYRange {n s m f g h k : ℕ} (hf : 1 ≤ f) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      combinationsWithRep f g h y *
        ((if 1 ≤ k then countEqEqEqLe (n - y * f) (s - y * g) (m - y * (h + k)) f g h
            (min (m - y * (h + k)) (k - 1)) else 0) +
          (if 1 ≤ h then countEqEqLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f g
            (min (m - y * (h + k)) (h - 1)) (m - y * (h + k)) else 0) +
          (if 1 ≤ g then countEqLeLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f
            (min (s - y * g) (g - 1)) (m - y * (h + k)) (m - y * (h + k)) else 0) +
          countLeLeLeLe (n - y * f) (s - y * g) (m - y * (h + k))
            (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * (h + k)) (m - y * (h + k))) := by
  classical
  have hunion : subproblemEqEqEqEq n s m f g h k =
      (validYRange n s m f g h k).biUnion (sliceFinset n s m f g h k) := by
    ext c; rw [Finset.mem_biUnion]
    refine ⟨fun hc ↦ ⟨c1BranchCount f g h k c, c1BranchCount_mem_validYRange hf hc,
      mem_sliceFinset_iff.mpr ⟨hc, rfl⟩⟩, fun ⟨_, _, hc⟩ ↦ (mem_sliceFinset_iff.mp hc).1⟩
  have hdisj :
      (validYRange n s m f g h k : Set ℕ).PairwiseDisjoint (sliceFinset n s m f g h k) := by
    intro y₁ _ y₂ _ hne
    change Disjoint (sliceFinset n s m f g h k y₁) (sliceFinset n s m f g h k y₂)
    rw [Finset.disjoint_left]; intro c hc₁ hc₂
    exact hne ((mem_sliceFinset_iff.mp hc₁).2.symm.trans (mem_sliceFinset_iff.mp hc₂).2)
  rw [countEqEqEqEq_def, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [card_sliceFinset hf hy, card_residualFinset hf]

end MasterRecurrence

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
