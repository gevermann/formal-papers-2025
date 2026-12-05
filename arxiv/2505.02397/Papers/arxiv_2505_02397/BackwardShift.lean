module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.LipschitzBasis

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Backward Shift Operator on Rooted-Tree Lipschitz Spaces

Formalized under standard Lean axioms for `arXiv:2505.02397` (§2.3, ll. 452–548): Remark 2.7,
`[MarRi2020, Theorem 4.10]`,
conjugations on `ℓ^∞(V)` and `C₀(V, ℂ)`, and Corollary 2.8.
-/

public noncomputable section
namespace Papers.arxiv_2505_02397
open Filter LittleLipschitzSpace SimpleGraph Topology
open LipschitzSpace (lipschitzEquivLp lipschitzEquivLp_apply)
open scoped ENNReal ZeroAtInfty

section BackwardShiftDefs
variable {V : Type*} {G : SimpleGraph V}

/-- Number `γ(v) := |Chi(v)|` of children of `v` in a locally finite rooted tree `(G, o)`. -/
def childCard [G.LocallyFinite] (hG : G.IsTree) (o v : V) : ℕ := (hG.childrenFinset o v).card
theorem childCard_def [G.LocallyFinite] (hG : G.IsTree) (o v : V) :
    childCard hG o v = (hG.childrenFinset o v).card := (rfl)
private lemma one_le_childCard_treeParent [G.LocallyFinite] (hG : G.IsTree) {o v : V}
    (hv : v ≠ o) : 1 ≤ childCard hG o (hG.treeParent o v) :=
  Finset.card_pos.mpr ⟨v, (hG.mem_childrenFinset_iff).mpr (hG.isChild_treeParent hv)⟩
private lemma card_childrenFinset_treeParent_sdiff [G.LocallyFinite] [DecidableEq V]
    (hG : G.IsTree) {o v : V} (hv : v ≠ o) : ((hG.childrenFinset o (hG.treeParent o v)) \
      {v}).card = childCard hG o (hG.treeParent o v) - 1 := by
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem
    ((hG.mem_childrenFinset_iff).mpr (hG.isChild_treeParent hv)), childCard_def]

/-- Backward shift operator `B(f)(v) := ∑ w ∈ Chi(v), f(w)` on `V → ℂ`. -/
def backwardShiftFun [G.LocallyFinite] (hG : G.IsTree) (o : V) (f : V → ℂ) (v : V) : ℂ :=
  ∑ w ∈ hG.childrenFinset o v, f w
theorem backwardShiftFun_def [G.LocallyFinite] (hG : G.IsTree) (o : V) (f : V → ℂ) (v : V) :
    backwardShiftFun hG o f v = ∑ w ∈ hG.childrenFinset o v, f w := (rfl)
@[simp] theorem backwardShiftFun_add [G.LocallyFinite] (hG : G.IsTree) (o : V) (f g : V → ℂ) :
    backwardShiftFun hG o (f + g) = backwardShiftFun hG o f + backwardShiftFun hG o g := by
  ext v; simp [backwardShiftFun_def, Finset.sum_add_distrib]
@[simp] theorem backwardShiftFun_smul [G.LocallyFinite] (hG : G.IsTree) (o : V) (c : ℂ)
    (f : V → ℂ) : backwardShiftFun hG o (c • f) = c • backwardShiftFun hG o f := by
  ext v; simp [backwardShiftFun_def, Finset.mul_sum]

/-- Sector homogeneity of a locally finite rooted tree `(G, o)` at some depth `N`. -/
def IsHomogeneousBySectors [G.LocallyFinite] (hG : G.IsTree) (o : V) : Prop :=
  ∃ N : ℕ, ∀ v : V, G.vertexLength o v = N →
    ∀ w ∈ hG.sector o v, childCard hG o v = childCard hG o w
@[simp, grind =] theorem isHomogeneousBySectors_iff [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    IsHomogeneousBySectors hG o ↔ ∃ N : ℕ, ∀ v : V, G.vertexLength o v = N →
      ∀ w ∈ hG.sector o v, childCard hG o v = childCard hG o w := Iff.rfl

/-- Condition `(iv)` of `[MarRi2020, Theorem 4.10]`: boundedness of `|v| · |γ(v) - γ(v⁻)|`. -/
def HasBoundedChildDiffWeighted [G.LocallyFinite] (hG : G.IsTree) (o : V) : Prop :=
  BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ (G.vertexLength o v.1 : ℝ) *
    |(childCard hG o v.1 : ℝ) - (childCard hG o (hG.treeParent o v.1) : ℝ)|)
@[simp, grind =] theorem hasBoundedChildDiffWeighted_iff [G.LocallyFinite]
    (hG : G.IsTree) (o : V) : HasBoundedChildDiffWeighted hG o ↔ BddAbove (Set.range fun v :
      {v : V // v ≠ o} ↦ (G.vertexLength o v.1 : ℝ) *
        |(childCard hG o v.1 : ℝ) - (childCard hG o (hG.treeParent o v.1) : ℝ)|) := Iff.rfl

private def shiftGrowthTerm [G.LocallyFinite] (hG : G.IsTree) (o v : V) : ℝ :=
  (childCard hG o v : ℝ) + (childCard hG o (hG.treeParent o v) : ℝ) - 1 +
    |(childCard hG o v : ℝ) - 1| + (G.vertexLength o v : ℝ) *
      |(childCard hG o v : ℝ) - (childCard hG o (hG.treeParent o v) : ℝ)|
private lemma shiftGrowthTerm_nonneg [G.LocallyFinite] (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    0 ≤ shiftGrowthTerm hG o v := by
  have hp : (1 : ℝ) ≤ childCard hG o (hG.treeParent o v) := by
    exact_mod_cast one_le_childCard_treeParent hG hv
  have hterm : 0 ≤ (G.vertexLength o v : ℝ) *
      |(childCard hG o v : ℝ) - (childCard hG o (hG.treeParent o v) : ℝ)| := by positivity
  unfold shiftGrowthTerm; linarith [neg_le_abs ((childCard hG o v : ℝ) - 1)]

/-- Growth quantity `Λ(T)`. -/
def shiftGrowthLambda [G.LocallyFinite] (hG : G.IsTree) (o : V) : ℝ :=
  ⨆ v : {v : V // v ≠ o}, ((childCard hG o v.1 : ℝ) + (childCard hG o (hG.treeParent o v.1) : ℝ) -
    1 + |(childCard hG o v.1 : ℝ) - 1| + (G.vertexLength o v.1 : ℝ) *
      |(childCard hG o v.1 : ℝ) - (childCard hG o (hG.treeParent o v.1) : ℝ)|)
theorem shiftGrowthLambda_nonneg [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    0 ≤ shiftGrowthLambda hG o := Real.iSup_nonneg fun v ↦ shiftGrowthTerm_nonneg hG v.2

/-- Explicit formula for `(B ∘ D⁻¹)(x)` at `v`. -/
theorem backwardShiftFun_antidiffMap_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (x : V → ℂ) (v : V) : backwardShiftFun hG o (antidiffMap hG o x) v =
      (childCard hG o v : ℂ) * antidiffMap hG o x v + ∑ w ∈ hG.childrenFinset o v, x w := by
  rw [backwardShiftFun_def, childCard_def, Finset.sum_congr rfl fun w hw ↦ by
    have hc := (hG.mem_childrenFinset_iff).mp hw
    rw [antidiffMap_eq_add_treeParent hG o x hc.ne_root, hG.isAncestor_treeParent_of_isChild hc,
      add_comm], Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_comm]

/-- Root coordinate formula for `D(B(D⁻¹ x))` at `o`. -/
theorem diffMap_backwardShiftFun_antidiffMap_root [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (x : V → ℂ) : diffMap hG o (backwardShiftFun hG o (antidiffMap hG o x)) o =
      (childCard hG o o : ℂ) * x o + ∑ w ∈ hG.childrenFinset o o, x w := by
  rw [diffMap_root, backwardShiftFun_antidiffMap_apply, antidiffMap_root]

/-- Non-root coordinate formula for `D(B(D⁻¹ x))` at `v ≠ o`. -/
theorem diffMap_backwardShiftFun_antidiffMap_ne [G.LocallyFinite] [DecidableEq V] (hG : G.IsTree)
    (o : V) (x : V → ℂ) {v : V} (hv : v ≠ o) :
    diffMap hG o (backwardShiftFun hG o (antidiffMap hG o x)) v =
      (∑ w ∈ hG.childrenFinset o v, x w) - (∑ w ∈ (hG.childrenFinset o (hG.treeParent o v)) \
        {v}, x w) + ((childCard hG o v : ℂ) - 1) * x v + ((childCard hG o v : ℂ) -
        (childCard hG o (hG.treeParent o v) : ℂ)) * (antidiffMap hG o x (hG.treeParent o v)) := by
  rw [diffMap_ne_root hG o _ hv, backwardShiftFun_antidiffMap_apply,
    backwardShiftFun_antidiffMap_apply, antidiffMap_eq_add_treeParent hG o x hv,
    ← Finset.add_sum_erase _ x ((hG.mem_childrenFinset_iff).mpr (hG.isChild_treeParent hv)),
    ← Finset.sdiff_singleton_eq_erase]; ring
end BackwardShiftDefs

section SectorHomogeneity
variable {V : Type*} {G : SimpleGraph V}

private lemma exists_ancestor_vertexLength_eq (hG : G.IsTree) (o : V) (N : ℕ) :
    ∀ k w, G.vertexLength o w = N + k → ∃ v, G.vertexLength o v = N ∧ w ∈ hG.sector o v
  | 0, w, hw => ⟨w, hw, hG.self_mem_sector o w⟩
  | k + 1, w, hw => have hwo : w ≠ o := by rintro rfl; simp at hw
    have := hG.vertexLength_treeParent_add_one hwo
    let ⟨v, hl, hm⟩ := exists_ancestor_vertexLength_eq hG o N k (hG.treeParent o w) (by omega)
    ⟨v, hl, hG.isAncestor_trans hm (hG.treeParent_isAncestor hwo)⟩

/-- Condition `(iv)` implies `(iii)` in `[MarRi2020, Theorem 4.10]`. -/
theorem isHomogeneousBySectors_of_hasBoundedChildDiffWeighted [G.LocallyFinite] {hG : G.IsTree}
    {o : V} (hB : HasBoundedChildDiffWeighted hG o) : IsHomogeneousBySectors hG o := by
  classical
  obtain ⟨M, hM⟩ := hB; obtain ⟨N, hN⟩ := exists_nat_gt (max M 0)
  have hstep : ∀ v : V, N < G.vertexLength o v → childCard hG o v =
      childCard hG o (hG.treeParent o v) := fun v hv ↦ by_contra fun hne ↦ by
    have hvo : v ≠ o := by rintro rfl; simp at hv
    have hd : (1 : ℝ) ≤ |(childCard hG o v : ℝ) - (childCard hG o (hG.treeParent o v) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hne))
    linarith [le_max_left M 0, ((Nat.cast_le.mpr hv.le).trans_eq (mul_one _).symm).trans
      ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (hM ⟨⟨v, hvo⟩, rfl⟩))]
  refine ⟨N, fun v hv w hw ↦ ?_⟩
  let rec hrec : ∀ k u, u ∈ hG.sector o v → G.vertexLength o u = N + k →
      childCard hG o v = childCard hG o u
    | 0, u, hu, _ => if huv : v = u then huv ▸ rfl else
        absurd (hG.vertexLength_lt_of_isAncestor_ne hu huv) (by omega)
    | k + 1, u, hu, hlen => by
        have huo : u ≠ o := by rintro rfl; simp at hlen
        have := hG.vertexLength_treeParent_add_one huo
        exact (hrec k _ (((hG.isAncestor_iff_eq_or_isAncestor_treeParent huo).mp
          hu).resolve_left (by rintro rfl; omega)) (by omega)).trans (hstep u (by omega)).symm
  exact hrec (G.vertexLength o w - N) w hw (by have := hG.vertexLength_le_of_isAncestor hw; omega)

/-- Under sector homogeneity at level `N`, `γ(w)` is constant along all deeper vertices. -/
theorem IsHomogeneousBySectors.exists_eq_treeParent [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (hH : IsHomogeneousBySectors hG o) : ∃ N : ℕ, ∀ v : V, N < G.vertexLength o v →
      childCard hG o v = childCard hG o (hG.treeParent o v) := by
  obtain ⟨N, hN⟩ := hH; refine ⟨N, fun v hv ↦ ?_⟩
  have hvo : v ≠ o := by rintro rfl; simp at hv
  have := hG.vertexLength_treeParent_add_one hvo
  obtain ⟨u, hl, hm⟩ := exists_ancestor_vertexLength_eq hG o N
    (G.vertexLength o (hG.treeParent o v) - N) (hG.treeParent o v) (by omega)
  exact (hN u hl v (hG.isAncestor_trans hm (hG.treeParent_isAncestor hvo))).symm.trans
    (hN u hl (hG.treeParent o v) hm)

/-- Under sector homogeneity, the children cardinalities `γ(w)` are uniformly bounded. -/
theorem IsHomogeneousBySectors.exists_childCard_le [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (hH : IsHomogeneousBySectors hG o) : ∃ C : ℕ, ∀ w : V, childCard hG o w ≤ C := by
  obtain ⟨N, hN⟩ := hH; refine ⟨(hG.ballFinset o N).sup (childCard hG o), fun w ↦ ?_⟩
  by_cases hle : G.vertexLength o w ≤ N
  · exact Finset.le_sup ((hG.mem_ballFinset_iff).mpr hle)
  · obtain ⟨v, hl, hm⟩ :=
      exists_ancestor_vertexLength_eq hG o N (G.vertexLength o w - N) w (by omega)
    rw [← hN v hl w hm]; exact Finset.le_sup ((hG.mem_ballFinset_iff).mpr hl.le)

/-- Condition `(iii)` implies `(iv)` in `[MarRi2020, Theorem 4.10]`. -/
theorem hasBoundedChildDiffWeighted_of_isHomogeneousBySectors [G.LocallyFinite] {hG : G.IsTree}
    {o : V} (hH : IsHomogeneousBySectors hG o) : HasBoundedChildDiffWeighted hG o := by
  obtain ⟨N, hstep⟩ := hH.exists_eq_treeParent; obtain ⟨C, hC⟩ := hH.exists_childCard_le
  refine ⟨(N : ℝ) * (C : ℝ), ?_⟩; rintro _ ⟨⟨v, _⟩, rfl⟩; dsimp only
  by_cases hle : G.vertexLength o v ≤ N
  · have hc : ∀ z, (childCard hG o z : ℝ) ≤ C := fun z ↦ by exact_mod_cast hC z
    have hcv := hc v
    have hcp := hc (hG.treeParent o v)
    exact mul_le_mul (by exact_mod_cast hle)
      (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (Nat.cast_nonneg N)
  · rw [hstep v (Nat.lt_of_not_ge hle), sub_self, abs_zero, mul_zero]; positivity

private lemma bddAbove_shiftGrowthTerm [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (hB : HasBoundedChildDiffWeighted hG o) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ shiftGrowthTerm hG o v.1) := by
  obtain ⟨C, hC⟩ :=
    (isHomogeneousBySectors_of_hasBoundedChildDiffWeighted hB).exists_childCard_le
  obtain ⟨M, hM⟩ := hB; refine ⟨3 * (C : ℝ) + 1 + M, ?_⟩; rintro _ ⟨⟨v, hv⟩, rfl⟩
  have hc : ∀ z, (childCard hG o z : ℝ) ≤ C := fun z ↦ by exact_mod_cast hC z
  have h3 : |(childCard hG o v : ℝ) - 1| ≤ C + 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hc v], by linarith [hc v]⟩
  have := hM ⟨⟨v, hv⟩, rfl⟩; dsimp only at *; unfold shiftGrowthTerm
  linarith [hc v, hc (hG.treeParent o v)]
end SectorHomogeneity

section ShiftOperatorsAndBounds
variable {V : Type*} {G : SimpleGraph V}

private lemma complex_nat_sub_eq (a b : ℕ) :
    ((a : ℂ) - (b : ℂ)) = (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) := by push_cast; ring
private lemma norm_nat_sub_nat (a b : ℕ) : ‖(a : ℂ) - (b : ℂ)‖ = |(a : ℝ) - (b : ℝ)| := by
  rw [complex_nat_sub_eq, Complex.norm_real, Real.norm_eq_abs]
private lemma norm_diffMap_le (hG : G.IsTree) (o : V) (f : LipschitzSpace hG o) (w : V) :
    ‖diffMap hG o f w‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f.toDiffLp w
private lemma norm_sum_diffMap_le (hG : G.IsTree) (o : V) (f : LipschitzSpace hG o) (s : Finset V) :
    ‖∑ w ∈ s, diffMap hG o f w‖ ≤ (s.card : ℝ) * ‖f‖ :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun w _ ↦ norm_diffMap_le hG o f w).trans_eq
    (by simp)

private lemma norm_diffMap_backwardShiftFun_le [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (hB : HasBoundedChildDiffWeighted hG o) (f : LipschitzSpace hG o) (v : V) :
    ‖diffMap hG o (backwardShiftFun hG o f) v‖ ≤
      max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) * ‖f‖ := by
  classical
  let x : V → ℂ := diffMap hG o f; have hfx : antidiffMap hG o x = ⇑f := antidiffMap_diffMap hG o f
  by_cases hv : v = o
  · rw [hv, ← hfx, diffMap_backwardShiftFun_antidiffMap_root]
    refine (norm_add_le _ _).trans <| (add_le_add (b := (childCard hG o o : ℝ) * ‖f‖)
      (by rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_diffMap_le hG o f o) (Nat.cast_nonneg _))
      (norm_sum_diffMap_le hG o f _)).trans ?_
    rw [← childCard_def]
    nlinarith [le_max_left (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o), norm_nonneg f]
  · rw [← hfx, diffMap_backwardShiftFun_antidiffMap_ne hG o x hv, hfx]
    let p := hG.treeParent o v
    have hs2 : ‖∑ w ∈ (hG.childrenFinset o p) \ {v}, x w‖ ≤ ((childCard hG o p : ℝ) - 1) * ‖f‖ :=
      (norm_sum_diffMap_le hG o f _).trans_eq (by rw [card_childrenFinset_treeParent_sdiff hG hv,
        Nat.cast_sub (one_le_childCard_treeParent hG hv), Nat.cast_one])
    have hself : ‖((childCard hG o v : ℂ) - 1) * x v‖ ≤ |(childCard hG o v : ℝ) - 1| * ‖f‖ := by
      rw [norm_mul, ← Nat.cast_one, norm_nat_sub_nat, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (norm_diffMap_le hG o f v) (abs_nonneg _)
    have hpar : ‖((childCard hG o v : ℂ) - (childCard hG o p : ℂ)) * f p‖ ≤
        ((G.vertexLength o v : ℝ) * |(childCard hG o v : ℝ) - (childCard hG o p : ℝ)|) * ‖f‖ := by
      have hp := f.norm_apply_le_vertexLength_add_one_mul p
      rw [show (G.vertexLength o p : ℝ) + 1 = G.vertexLength o v by
        exact_mod_cast hG.vertexLength_treeParent_add_one hv] at hp
      rw [norm_mul, norm_nat_sub_nat]
      exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (by ring)
    refine (norm_add_le _ _).trans <| (add_le_add ((norm_add_le _ _).trans <|
      add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sum_diffMap_le hG o f _) hs2)) hself)
      hpar).trans ?_
    have hm := (le_ciSup (bddAbove_shiftGrowthTerm hB) ⟨v, hv⟩).trans
      (le_max_right (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o))
    rw [← childCard_def]; unfold shiftGrowthTerm at hm; nlinarith [norm_nonneg f]

/-- Condition `(iv)` implies `(i)` in `[MarRi2020, Theorem 4.10]`. -/
theorem bddAbove_diff_backwardShiftFun_of_hasBoundedChildDiffWeighted [G.LocallyFinite]
    {hG : G.IsTree} {o : V} (hB : HasBoundedChildDiffWeighted hG o) (f : LipschitzSpace hG o) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖backwardShiftFun hG o f v.1 - backwardShiftFun hG o f (hG.treeParent o v.1)‖) :=
  ⟨max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) * ‖f‖, fun _ ⟨⟨v, hv⟩, h⟩ ↦ by
    subst h; dsimp only; rw [← diffMap_ne_root hG o _ hv]
    exact norm_diffMap_backwardShiftFun_le hB f v⟩

/-- Condition `(iii)` implies `(ii)` in `[MarRi2020, Theorem 4.10]`. -/
theorem tendsto_diff_backwardShiftFun_of_isHomogeneousBySectors [G.LocallyFinite] {hG : G.IsTree}
    {o : V} (hH : IsHomogeneousBySectors hG o) (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖backwardShiftFun hG o f v - backwardShiftFun hG o f (hG.treeParent o v)‖)
      (comap (G.vertexLength o) atTop) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hstep⟩ := hH.exists_eq_treeParent; obtain ⟨C, hC⟩ := hH.exists_childCard_le
  let x : V → ℂ := diffMap hG o f; let δ : ℝ := ε / (3 * (C : ℝ) + 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨R, hR⟩ := mem_atTop_sets.mp (eventually_comap.mp (f.tendsto_diff.eventually
    (Iio_mem_nhds hδ)))
  have hsm : ∀ w : V, R < G.vertexLength o w → ‖x w‖ < δ := fun w hw ↦ by
    have hwo : w ≠ o := by rintro rfl; simp at hw
    simpa [x, diffMap_ne_root hG o _ hwo] using hR _ hw.le w rfl
  have hsum : ∀ s : Finset V, s.card ≤ C → (∀ w ∈ s, R < G.vertexLength o w) →
      ‖∑ w ∈ s, x w‖ ≤ (C : ℝ) * δ := fun s hs hl ↦ (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun w hw ↦ (hsm w (hl w hw)).le).trans <| by
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hδ.le
  refine eventually_comap.mpr (mem_atTop_sets.mpr ⟨max (N + 1) (R + 1), fun m hm v hmv ↦ ?_⟩)
  rw [max_le_iff] at hm; have hvo : v ≠ o := by rintro rfl; simp at hmv; omega
  have := hG.vertexLength_treeParent_add_one hvo
  have h1 := hsum _ (hC v) fun w hw ↦ by
    have := ((hG.mem_childrenFinset_iff).mp hw).vertexLength_eq; omega
  have h2 := hsum ((hG.childrenFinset o (hG.treeParent o v)) \ {v})
    ((Finset.card_le_card Finset.sdiff_subset).trans (hC (hG.treeParent o v))) fun w hw ↦ by
      have hwc := ((hG.mem_childrenFinset_iff).mp (Finset.sdiff_subset hw)).vertexLength_eq
      omega
  have h3 : ‖((childCard hG o v : ℂ) - 1) * x v‖ ≤ ((C : ℝ) + 1) * δ := by
    rw [norm_mul, ← Nat.cast_one, norm_nat_sub_nat, Nat.cast_one]
    exact mul_le_mul ((abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_one (α := ℝ)]
      gcongr; exact_mod_cast hC v)) (hsm v (by omega)).le (norm_nonneg _) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← diffMap_ne_root hG o _ hvo,
    ← antidiffMap_diffMap hG o f, diffMap_backwardShiftFun_antidiffMap_ne hG o x hvo,
    show (childCard hG o v : ℂ) - (childCard hG o (hG.treeParent o v) : ℂ) = 0 from by
      rw [hstep v (by omega), sub_self], zero_mul, add_zero]
  have hmul : (3 * (C : ℝ) + 2) * δ = ε := mul_div_cancel₀ ε (by positivity)
  exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add h1 h2)) h3)) (by nlinarith)

private lemma norm_backwardShiftFun_lip_le [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (hB : HasBoundedChildDiffWeighted hG o) (f : LipschitzSpace hG o) :
    ‖LipschitzSpace.ofBddAbove (backwardShiftFun hG o f)
        (bddAbove_diff_backwardShiftFun_of_hasBoundedChildDiffWeighted hB f)‖ ≤
      max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) * ‖f‖ :=
  (LipschitzSpace.norm_le_iff (mul_nonneg (le_max_of_le_right (shiftGrowthLambda_nonneg hG o))
    (norm_nonneg f))).mpr ⟨by simpa [diffMap_root] using norm_diffMap_backwardShiftFun_le hB f o,
      fun v hv ↦ by simpa [diffMap_ne_root hG o _ hv] using norm_diffMap_backwardShiftFun_le hB f v⟩

private lemma tendsto_eval_of_tendsto_lip (hG : G.IsTree) (o : V) {u : ℕ → LipschitzSpace hG o}
    {f : LipschitzSpace hG o} (hu : Tendsto u atTop (𝓝 f)) (w : V) :
    Tendsto (fun n ↦ u n w) atTop (𝓝 (f w)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (u n - f).norm_apply_le_vertexLength_add_one_mul w) <| by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (G.vertexLength o w : ℝ) + 1)).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hu)

private lemma tendsto_backwardShiftFun [G.LocallyFinite] (hG : G.IsTree) (o : V) {u : ℕ → V → ℂ}
    {f : V → ℂ} (hu : ∀ w, Tendsto (fun n ↦ u n w) atTop (𝓝 (f w))) (v : V) :
    Tendsto (fun n ↦ backwardShiftFun hG o (u n) v) atTop (𝓝 (backwardShiftFun hG o f v)) := by
  classical
  suffices ∀ s : Finset V, Tendsto (fun n ↦ ∑ w ∈ s, u n w) atTop (𝓝 (∑ w ∈ s, f w)) from this _
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hu a).add ih

/-- Closed Graph Theorem on `LipschitzSpace hG o` (`[MarRi2020, Theorem 4.10]`). -/
def backwardShiftLipCLMOfMapsTo [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hf : ∀ f : LipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖backwardShiftFun hG o f v.1 - backwardShiftFun hG o f (hG.treeParent o v.1)‖)) :
    LipschitzSpace hG o →L[ℂ] LipschitzSpace hG o :=
  ContinuousLinearMap.ofSeqClosedGraph (g := ⟨⟨fun f ↦
    LipschitzSpace.ofBddAbove (backwardShiftFun hG o f) (hf f), fun _ _ ↦
      LipschitzSpace.ext fun _ ↦ by simp [backwardShiftFun_add]⟩, fun _ _ ↦
    LipschitzSpace.ext fun _ ↦ by simp [backwardShiftFun_smul]⟩) fun _ _ _ hu hTu ↦
    LipschitzSpace.ext fun v ↦ tendsto_nhds_unique (tendsto_eval_of_tendsto_lip hG o hTu v)
      (tendsto_backwardShiftFun hG o (tendsto_eval_of_tendsto_lip hG o hu) v)
@[simp] theorem backwardShiftLipCLMOfMapsTo_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hf : ∀ f : LipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖backwardShiftFun hG o f v.1 - backwardShiftFun hG o f (hG.treeParent o v.1)‖))
    (f : LipschitzSpace hG o) (v : V) :
    backwardShiftLipCLMOfMapsTo hG o hf f v = backwardShiftFun hG o f v := (rfl)

/-- Closed Graph Theorem on `LittleLipschitzSpace hG o` (`[MarRi2020, Theorem 4.10]`). -/
def backwardShiftLittleCLMOfMapsTo [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hf : ∀ f : LittleLipschitzSpace hG o, Tendsto (fun v : V ↦ ‖backwardShiftFun hG o f v -
      backwardShiftFun hG o f (hG.treeParent o v)‖) (comap (G.vertexLength o) atTop) (𝓝 0)) :
    LittleLipschitzSpace hG o →L[ℂ] LittleLipschitzSpace hG o :=
  ContinuousLinearMap.ofSeqClosedGraph (g := ⟨⟨fun f ↦ ofTendsto (backwardShiftFun hG o f) (hf f),
    fun _ _ ↦ ext fun _ ↦ by simp [backwardShiftFun_add]⟩, fun _ _ ↦ ext fun _ ↦ by
    simp [backwardShiftFun_smul]⟩) fun _ f g hu hTu ↦ ext fun v ↦ tendsto_nhds_unique
    (tendsto_eval_of_tendsto_lip hG o (((toLip hG o).continuous.tendsto g).comp hTu) v)
    (tendsto_backwardShiftFun hG o
      (tendsto_eval_of_tendsto_lip hG o (((toLip hG o).continuous.tendsto f).comp hu)) v)
@[simp] theorem backwardShiftLittleCLMOfMapsTo_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hf : ∀ f : LittleLipschitzSpace hG o, Tendsto (fun v : V ↦ ‖backwardShiftFun hG o f v -
      backwardShiftFun hG o f (hG.treeParent o v)‖) (comap (G.vertexLength o) atTop) (𝓝 0))
    (f : LittleLipschitzSpace hG o) (v : V) :
    backwardShiftLittleCLMOfMapsTo hG o hf f v = backwardShiftFun hG o f v := (rfl)

/-- Backward shift as a continuous linear operator on `LipschitzSpace hG o` under `(iv)`. -/
def backwardShiftLipCLM [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) : LipschitzSpace hG o →L[ℂ] LipschitzSpace hG o :=
  backwardShiftLipCLMOfMapsTo hG o
    (bddAbove_diff_backwardShiftFun_of_hasBoundedChildDiffWeighted hB)
@[simp] theorem backwardShiftLipCLM_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) (f : LipschitzSpace hG o) (v : V) :
    backwardShiftLipCLM hG o hB f v = backwardShiftFun hG o f v := (rfl)

/-- Backward shift as a continuous linear operator on `LittleLipschitzSpace hG o` under `(iv)`. -/
def backwardShiftLittleCLM [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) :
    LittleLipschitzSpace hG o →L[ℂ] LittleLipschitzSpace hG o :=
  backwardShiftLittleCLMOfMapsTo hG o (tendsto_diff_backwardShiftFun_of_isHomogeneousBySectors
    (isHomogeneousBySectors_of_hasBoundedChildDiffWeighted hB))
@[simp] theorem backwardShiftLittleCLM_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) (f : LittleLipschitzSpace hG o) (v : V) :
    backwardShiftLittleCLM hG o hB f v = backwardShiftFun hG o f v := (rfl)

/-- Upper norm bounds on both `L(T)` and `L₀(T)` (`[MarRi2020, Theorem 4.10]`). -/
theorem opNorm_backwardShift_le [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) :
    ‖backwardShiftLipCLM hG o hB‖ ≤ max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) ∧
      ‖backwardShiftLittleCLM hG o hB‖ ≤
        max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) :=
  let h0 : 0 ≤ max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) :=
    le_max_of_le_right (shiftGrowthLambda_nonneg hG o)
  ⟨ContinuousLinearMap.opNorm_le_bound _ h0 (norm_backwardShiftFun_lip_le hB),
   ContinuousLinearMap.opNorm_le_bound _ h0 fun f ↦ norm_backwardShiftFun_lip_le hB f.toLipFun⟩

private def conjCLM {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : F →L[ℂ] F :=
  e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
private lemma opNorm_conjCLM {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : ‖conjCLM e T‖ = ‖T‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      simpa only [conjCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, e.norm_map, e.symm.norm_map] using T.le_opNorm (e.symm y))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa only [conjCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, e.norm_map, e.symm_apply_apply] using
        (conjCLM e T).le_opNorm (e x))

/-- Conjugate operator `B̂ = D ∘ B ∘ D⁻¹` on `ℓ^∞(V)`. -/
def backwardShiftConjLp [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) : lp (fun _ : V ↦ ℂ) ∞ →L[ℂ] lp (fun _ : V ↦ ℂ) ∞ :=
  conjCLM (lipschitzEquivLp hG o) (backwardShiftLipCLM hG o hB)
theorem backwardShiftConjLp_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) (x : lp (fun _ : V ↦ ℂ) ∞) (v : V) :
    backwardShiftConjLp hG o hB x v =
      diffMap hG o (backwardShiftFun hG o (antidiffMap hG o x)) v := by
  simp [backwardShiftConjLp, conjCLM, LipschitzSpace.lipschitzEquivLp_apply]; rfl
/-- Commutative conjugacy diagram `D ∘ B = B̂ ∘ D` on `LipschitzSpace hG o`. -/
theorem lipschitzEquivLp_comp_backwardShiftLipCLM [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) :
    (lipschitzEquivLp hG o).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (backwardShiftLipCLM hG o hB) = (backwardShiftConjLp hG o hB).comp
      (lipschitzEquivLp hG o).toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ ↦ by simp [backwardShiftConjLp, conjCLM]

/-- Conjugate operator `B̂ = D ∘ B ∘ D⁻¹` on `C₀(V, ℂ)`. -/
def backwardShiftConjC0 [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (hB : HasBoundedChildDiffWeighted hG o) : C₀(V, ℂ) →L[ℂ] C₀(V, ℂ) :=
  conjCLM (littleLipschitzEquivC0 hG o) (backwardShiftLittleCLM hG o hB)
theorem backwardShiftConjC0_apply [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (hB : HasBoundedChildDiffWeighted hG o) (x : C₀(V, ℂ)) (v : V) :
    backwardShiftConjC0 hG o hB x v =
      diffMap hG o (backwardShiftFun hG o (antidiffMap hG o x)) v := by
  change (littleLipschitzEquivC0 hG o _) v = _; rw [littleLipschitzEquivC0_apply]; rfl
/-- Commutative conjugacy diagram `D ∘ B = B̂ ∘ D` on `LittleLipschitzSpace hG o`. -/
theorem littleLipschitzEquivC0_comp_backwardShiftLittleCLM [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o : V) (hB : HasBoundedChildDiffWeighted hG o) :
    (littleLipschitzEquivC0 hG o).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (backwardShiftLittleCLM hG o hB) = (backwardShiftConjC0 hG o hB).comp
      (littleLipschitzEquivC0 hG o).toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ ↦ by simp [backwardShiftConjC0, conjCLM]
end ShiftOperatorsAndBounds

section NormLowerBoundsAndTFAE
variable {V : Type*} {G : SimpleGraph V}

private lemma real_mul_sgn_eq_abs (r : ℝ) :
    (r : ℂ) * (if r ≥ 0 then (1 : ℂ) else -1) = ((|r| : ℝ) : ℂ) := by
  by_cases hr : r ≥ 0
  · rw [ite_eq_left hr, mul_one, abs_of_nonneg hr]
  · rw [ite_eq_right hr, abs_of_neg (lt_of_not_ge hr)]; push_cast; ring

private def shiftTestVertexFun [G.LocallyFinite] (hG : G.IsTree) (o u w : V) : ℂ := by
  classical exact if w ∈ hG.ancestorFinset o (hG.treeParent o u) then
      if (childCard hG o u : ℝ) - (childCard hG o (hG.treeParent o u) : ℝ) ≥ 0 then 1 else -1
    else if w = u then if (childCard hG o u : ℝ) - 1 ≥ 0 then 1 else -1
    else if w ∈ (hG.childrenFinset o (hG.treeParent o u)) \ {u} then -1
    else if w ∈ hG.childrenFinset o u then 1 else 0

private lemma finite_support_shiftTestVertexFun [G.LocallyFinite] (hG : G.IsTree) (o u : V) :
    (Function.support (shiftTestVertexFun hG o u)).Finite := by
  classical
  refine (insert u (hG.ancestorFinset o (hG.treeParent o u)) ∪ hG.childrenFinset o
    (hG.treeParent o u) ∪ hG.childrenFinset o u).finite_toSet.subset fun w hw ↦
      by_contra fun hn ↦ ?_
  simp only [Finset.coe_union, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
    Finset.mem_coe, not_or] at hn
  exact hw (by
    dsimp only [shiftTestVertexFun]
    rw [ite_eq_right hn.1.1.2, ite_eq_right hn.1.1.1,
      ite_eq_right fun h ↦ hn.1.2 (Finset.sdiff_subset h), ite_eq_right hn.2])

private lemma diffMap_backwardShiftFun_shiftTestVertex [G.LocallyFinite] (hG : G.IsTree)
    {o u : V} (hu : u ≠ o) :
    diffMap hG o (backwardShiftFun hG o (antidiffMap hG o (shiftTestVertexFun hG o u))) u =
      (shiftGrowthTerm hG o u : ℂ) := by
  classical
  let p := hG.treeParent o u
  have hlen : G.vertexLength o p + 1 = G.vertexLength o u := hG.vertexLength_treeParent_add_one hu
  have hnotA : ∀ {w}, G.vertexLength o p < G.vertexLength o w → w ∉ hG.ancestorFinset o p :=
    fun hw h ↦ by have := hG.vertexLength_le_of_isAncestor ((hG.mem_ancestorFinset_iff).mp h); omega
  have hC : ∀ w ∈ (hG.childrenFinset o p) \ {u}, shiftTestVertexFun hG o u w = -1 := fun w hw ↦ by
    have hwc := ((hG.mem_childrenFinset_iff).mp (Finset.sdiff_subset hw)).vertexLength_eq
    dsimp only [shiftTestVertexFun]; rw [ite_eq_right (hnotA (by omega)),
      ite_eq_right (by simpa using (Finset.mem_sdiff.mp hw).2), ite_eq_left hw]
  have hD : ∀ w ∈ hG.childrenFinset o u, shiftTestVertexFun hG o u w = 1 := fun w hw ↦ by
    have hwu := ((hG.mem_childrenFinset_iff).mp hw).vertexLength_eq
    have hnotC : w ∉ (hG.childrenFinset o p) \ {u} := fun h ↦ by
      have hwp := ((hG.mem_childrenFinset_iff).mp (Finset.sdiff_subset h)).vertexLength_eq
      omega
    dsimp only [shiftTestVertexFun]; rw [ite_eq_right (hnotA (by omega)),
      ite_eq_right (by rintro rfl; omega), ite_eq_right hnotC, ite_eq_left hw]
  have hself : ((childCard hG o u : ℂ) - 1) * shiftTestVertexFun hG o u u =
      ((|(childCard hG o u : ℝ) - 1| : ℝ) : ℂ) := by
    dsimp only [shiftTestVertexFun]; rw [ite_eq_right (not_mem_ancestorFinset_treeParent hG hu),
      ite_eq_left rfl, ← Nat.cast_one, complex_nat_sub_eq]
    simpa [Nat.cast_one] using real_mul_sgn_eq_abs ((childCard hG o u : ℝ) - 1)
  have hpar : ((childCard hG o u : ℂ) - (childCard hG o p : ℂ)) * antidiffMap hG o
      (shiftTestVertexFun hG o u) p = (((G.vertexLength o u : ℝ) * |(childCard hG o u : ℝ) -
        (childCard hG o p : ℝ)| : ℝ) : ℂ) := by
    rw [antidiffMap_eq_sum,
      Finset.sum_eq_card_nsmul (fun _ hw ↦ by
        dsimp only [shiftTestVertexFun]; exact ite_eq_left hw),
      nsmul_eq_mul, hG.card_ancestorFinset o p, hlen, complex_nat_sub_eq, mul_left_comm,
      real_mul_sgn_eq_abs]
    push_cast; ring
  rw [diffMap_backwardShiftFun_antidiffMap_ne hG o _ hu, Finset.sum_eq_card_nsmul hD,
    Finset.sum_eq_card_nsmul hC, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← childCard_def,
    card_childrenFinset_treeParent_sdiff hG hu, Nat.cast_sub (one_le_childCard_treeParent hG hu),
    Nat.cast_one, hself, hpar]; unfold shiftGrowthTerm; push_cast; ring

section BoundHelpers
variable [G.LocallyFinite] {hG : G.IsTree} {o : V}
  (F : LittleLipschitzSpace hG o → LipschitzSpace hG o) {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ g, ‖F g‖ ≤ C * ‖g‖) (hF : ∀ g v, F g v = backwardShiftFun hG o g v)
include F hC0 hC hF

private lemma diffMap_backwardShift_le_of_bound {x : V → ℂ} (hx : (Function.support x).Finite)
    (hle : ∀ w, ‖x w‖ ≤ 1) (v : V) :
    ‖diffMap hG o (backwardShiftFun hG o (antidiffMap hG o x)) v‖ ≤ C := by
  have hdiff : ∀ w ≠ o, antidiffMap hG o x w - antidiffMap hG o x (hG.treeParent o w) = x w :=
    fun w hw ↦ by rw [antidiffMap_eq_add_treeParent hG o x hw, add_sub_cancel_right]
  let g := ofTendstoCofinite (antidiffMap hG o x) <|
    (tendsto_zero_iff_norm_tendsto_zero.mp ((tendsto_const_nhds (x := (0 : ℂ))).congr'
      ((eventually_cofinite.mpr hx).mono fun _ (hw : x _ = 0) ↦ hw.symm))).congr'
      ((eventually_cofinite_ne o).mono fun w hw ↦ (congrArg norm (hdiff w hw)).symm)
  have hg : ‖g‖ ≤ 1 := (LipschitzSpace.norm_le_iff zero_le_one).mpr
    ⟨show ‖antidiffMap hG o x o‖ ≤ 1 from by rw [antidiffMap_root]; exact hle o,
      fun w hw ↦ show ‖antidiffMap hG o x w - antidiffMap hG o x (hG.treeParent o w)‖ ≤ 1 from by
        rw [hdiff w hw]; exact hle w⟩
  rw [show backwardShiftFun hG o (antidiffMap hG o x) = F g from funext fun u ↦ (hF g u).symm]
  exact (norm_diffMap_le hG o (F g) v).trans
    ((hC g).trans ((mul_le_mul_of_nonneg_left hg hC0).trans_eq (mul_one C)))

private lemma shiftGrowthTerm_le_of_bound {u : V} (hu : u ≠ o) : shiftGrowthTerm hG o u ≤ C := by
  have hbd := diffMap_backwardShift_le_of_bound F hC0 hC hF (finite_support_shiftTestVertexFun hG
    o u) (fun w ↦ by classical dsimp [shiftTestVertexFun]; split_ifs <;> simp) u
  rwa [diffMap_backwardShiftFun_shiftTestVertex hG hu, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (shiftGrowthTerm_nonneg hG hu)] at hbd

private lemma hasBoundedChildDiffWeighted_of_bound : HasBoundedChildDiffWeighted hG o := ⟨C, by
  rintro _ ⟨⟨u, hu⟩, rfl⟩; have : 0 ≤ (childCard hG o (hG.treeParent o u) : ℝ) := Nat.cast_nonneg _
  have := neg_le_abs ((childCard hG o u : ℝ) - 1)
  have := shiftGrowthTerm_le_of_bound F hC0 hC hF hu; unfold shiftGrowthTerm at *; linarith⟩

private lemma max_le_of_shift_bound :
    max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) ≤ C := by
  classical
  refine max_le ?_ (Real.iSup_le (fun u ↦ shiftGrowthTerm_le_of_bound F hC0 hC hF u.2) hC0)
  let x : V → ℂ := fun w ↦ if w = o ∨ w ∈ hG.childrenFinset o o then 1 else 0
  have hx : (Function.support x).Finite := ((hG.childrenFinset o o).finite_toSet.insert o).subset
    fun w hw ↦ by_contra fun hn ↦ hw (ite_eq_right fun h ↦ by
      simp only [Set.mem_insert_iff, Finset.mem_coe, not_or] at hn; exact h.elim hn.1 hn.2)
  have hbd := diffMap_backwardShift_le_of_bound F hC0 hC hF hx
    (fun w ↦ by dsimp [x]; split_ifs <;> simp) o
  rwa [diffMap_backwardShiftFun_antidiffMap_root, show x o = 1 from ite_eq_left (Or.inl rfl),
    mul_one, Finset.sum_eq_card_nsmul fun _ hw ↦ ite_eq_left (Or.inr hw), nsmul_eq_mul, mul_one,
    ← childCard_def, show ((childCard hG o o : ℂ) + (childCard hG o o : ℂ)) =
      ((2 * (childCard hG o o : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbd
end BoundHelpers

/-- `[MarRi2020, Theorem 4.10]`: all four conditions characterizing boundedness of `B` on
`LipschitzSpace hG o` and `LittleLipschitzSpace hG o` are equivalent. -/
theorem backwardShift_tfae [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    List.TFAE [
      ∀ f : LipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
        ‖backwardShiftFun hG o f v.1 - backwardShiftFun hG o f (hG.treeParent o v.1)‖),
      ∀ f : LittleLipschitzSpace hG o, Tendsto (fun v : V ↦ ‖backwardShiftFun hG o f v -
        backwardShiftFun hG o f (hG.treeParent o v)‖) (comap (G.vertexLength o) atTop) (𝓝 0),
      IsHomogeneousBySectors hG o,
      HasBoundedChildDiffWeighted hG o] := by
  tfae_have 1 ↔ 4 := ⟨fun hf ↦ let T := backwardShiftLipCLMOfMapsTo hG o hf
    hasBoundedChildDiffWeighted_of_bound (fun g ↦ T (toLip hG o g)) (norm_nonneg T)
      (fun g ↦ (T.le_opNorm _).trans_eq (by rw [(toLip hG o).norm_map g])) fun _ _ ↦ rfl,
    bddAbove_diff_backwardShiftFun_of_hasBoundedChildDiffWeighted⟩
  tfae_have 2 ↔ 4 := ⟨fun hf ↦ let T₀ := backwardShiftLittleCLMOfMapsTo hG o hf
    hasBoundedChildDiffWeighted_of_bound (fun g ↦ toLip hG o (T₀ g)) (norm_nonneg T₀)
      T₀.le_opNorm fun _ _ ↦ rfl, fun hB ↦ tendsto_diff_backwardShiftFun_of_isHomogeneousBySectors
      (isHomogeneousBySectors_of_hasBoundedChildDiffWeighted hB)⟩
  tfae_have 3 ↔ 4 := ⟨hasBoundedChildDiffWeighted_of_isHomogeneousBySectors,
    isHomogeneousBySectors_of_hasBoundedChildDiffWeighted⟩
  tfae_finish

/-- Exact operator norm of `B` on `LipschitzSpace hG o` (`\label{Cor:norm_shift}`, valid with
leaves). -/
theorem opNorm_backwardShiftLipCLM [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) : ‖backwardShiftLipCLM hG o hB‖ =
      max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) :=
  let T := backwardShiftLipCLM hG o hB
  le_antisymm (opNorm_backwardShift_le hG o hB).1 <| max_le_of_shift_bound (fun g ↦
    T (toLip hG o g)) (norm_nonneg T)
    (fun g ↦ (T.le_opNorm _).trans_eq (by rw [(toLip hG o).norm_map g])) fun _ _ ↦ rfl

/-- Exact operator norm of `B` on `LittleLipschitzSpace hG o` (`\label{Cor:norm_shift}`, valid
with leaves). -/
theorem opNorm_backwardShiftLittleCLM [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) : ‖backwardShiftLittleCLM hG o hB‖ =
      max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) :=
  let T₀ := backwardShiftLittleCLM hG o hB
  le_antisymm (opNorm_backwardShift_le hG o hB).2 <|
    max_le_of_shift_bound (fun g ↦ toLip hG o (T₀ g)) (norm_nonneg T₀) T₀.le_opNorm fun _ _ ↦ rfl

theorem opNorm_backwardShiftConjLp [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (hB : HasBoundedChildDiffWeighted hG o) :
    ‖backwardShiftConjLp hG o hB‖ = max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) :=
  (opNorm_conjCLM _ _).trans (opNorm_backwardShiftLipCLM hG o hB)

theorem opNorm_backwardShiftConjC0 [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (hB : HasBoundedChildDiffWeighted hG o) :
    ‖backwardShiftConjC0 hG o hB‖ = max (2 * (childCard hG o o : ℝ)) (shiftGrowthLambda hG o) :=
  (opNorm_conjCLM _ _).trans (opNorm_backwardShiftLittleCLM hG o hB)
end NormLowerBoundsAndTFAE

section NonVacuityWitness

/-- Joint non-vacuity witness for the backward shift on `(SimpleGraph.hasse ℕ, 0)`: every vertex
has `childCard = 1`, `IsPaperRootedTree`, `IsHomogeneousBySectors`, and
`HasBoundedChildDiffWeighted` hold, `shiftGrowthLambda = 1`, and
`‖backwardShiftLipCLM‖ = ‖backwardShiftLittleCLM‖ = 2`. -/
theorem exists_nontrivial_backwardShift_hasse_nat :
    ∃ hB : HasBoundedChildDiffWeighted isTree_hasse_nat 0,
      IsPaperRootedTree (hasse ℕ) isTree_hasse_nat 0 ∧
      IsHomogeneousBySectors isTree_hasse_nat 0 ∧
      childCard isTree_hasse_nat 0 0 = 1 ∧
      shiftGrowthLambda isTree_hasse_nat 0 = 1 ∧
      ‖backwardShiftLipCLM isTree_hasse_nat 0 hB‖ = 2 ∧
      ‖backwardShiftLittleCLM isTree_hasse_nat 0 hB‖ = 2 := by
  have hcard : ∀ v : ℕ, childCard isTree_hasse_nat 0 v = 1 := fun v ↦ by
    rw [childCard_def, childrenFinset_hasse_nat, Finset.card_singleton]
  have hH : IsHomogeneousBySectors isTree_hasse_nat 0 := ⟨0, fun v _ w _ ↦ by simp [hcard]⟩
  have hB : HasBoundedChildDiffWeighted isTree_hasse_nat 0 :=
    hasBoundedChildDiffWeighted_of_isHomogeneousBySectors hH
  have hlam : shiftGrowthLambda isTree_hasse_nat 0 = 1 := by
    have : Nonempty {v : ℕ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    rw [shiftGrowthLambda]
    exact (iSup_congr fun ⟨v, hv⟩ ↦ by simp [hcard]).trans ciSup_const
  refine ⟨hB, isPaperRootedTree_hasse_nat, hH, hcard 0, hlam, ?_, ?_⟩
  · rw [opNorm_backwardShiftLipCLM, hcard 0, hlam]; norm_num
  · rw [opNorm_backwardShiftLittleCLM, hcard 0, hlam]; norm_num

end NonVacuityWitness
end Papers.arxiv_2505_02397
