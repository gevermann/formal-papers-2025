module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.CoordinateMatching
public import Papers.arxiv_2509_03464.Defs
public import Papers.arxiv_2509_03464.Density
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.FinCases

/-!
# Topological Pyramid Boundaries, $\ell_1$-Cone Boundaries, and Origin Capture

This module characterizes the topological pyramid boundaries $V_{m,l}^\pm$ (`pyramidBoundaryPos`,
`pyramidBoundaryNeg`) and $\ell_1$-cone boundaries $W_{m,l}^\pm$ (`l1ConeBoundaryPos`,
`l1ConeBoundaryNeg`) in $\mathbb{Z}^n$, proves their emptiness in dimension $n = 1$ and equality in
dimension $n = 2$, and establishes the origin capture theorems (`originCatch_l1Cone_indexed`,
`originCatch_l1Cone`, `originCatch_two`) from Fontenot, Nguyen, and Olsen (`arXiv:2509.03464`).
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid

/-! ### Pyramid Boundaries $V_{m,l}^\pm$ and $\ell_1$-Cone Boundaries $W_{m,l}^\pm$ -/

section Boundaries

private lemma preimage_neg_pyramidSetPos (n : ℕ) (m : Fin n) (l : ℤ) :
    Homeomorph.neg (Fin n → ℝ) ⁻¹' pyramidSetPos n m l = pyramidSetNeg n m l := by
  ext x
  simp only [Set.mem_preimage, Homeomorph.coe_neg, mem_pyramidSetPos, mem_pyramidSetNeg,
    Pi.neg_apply, abs_neg]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Symmetry between `pyramidBoundaryPos` and `pyramidBoundaryNeg` under negation. -/
lemma neg_mem_pyramidBoundaryPos_iff {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ} :
    -x ∈ pyramidBoundaryPos n m l ↔ x ∈ pyramidBoundaryNeg n m l := by
  have hfn : (fun i ↦ ((-x) i : ℝ)) = (Homeomorph.neg (Fin n → ℝ)) (fun i ↦ (x i : ℝ)) := by
    ext i; simp
  change (fun i ↦ ((-x) i : ℝ)) ∈ frontier (pyramidSetPos n m l) ↔
    (fun i ↦ (x i : ℝ)) ∈ frontier (pyramidSetNeg n m l)
  rw [hfn, ← Set.mem_preimage, (Homeomorph.neg (Fin n → ℝ)).preimage_frontier,
    preimage_neg_pyramidSetPos]

/-- In dimension $n = 1$, the positive pyramid boundary $V_{0,l}^+$ is empty because the defining
condition over `i ≠ 0` is vacuous. -/
theorem pyramidBoundaryPos_dimOne_eq_empty (l : ℕ) :
    pyramidBoundaryPos 1 0 l = ∅ := by
  have huniv : pyramidSetPos 1 0 (l : ℤ) = Set.univ := by
    ext x
    simp only [mem_pyramidSetPos, Set.mem_univ, iff_true]
    intro i hi
    exact absurd (Fin.eq_zero i) hi
  ext x
  simp only [pyramidBoundaryPos_def, Set.mem_ofPred_eq, huniv, frontier_univ,
    Set.mem_empty_iff_false]

/-- In dimension $n = 1$, the negative pyramid boundary $V_{0,l}^-$ is empty. -/
theorem pyramidBoundaryNeg_dimOne_eq_empty (l : ℕ) :
    pyramidBoundaryNeg 1 0 l = ∅ := by
  ext x
  rw [← neg_mem_pyramidBoundaryPos_iff, pyramidBoundaryPos_dimOne_eq_empty]
  simp

private lemma isClosed_pyramidSetPos (n : ℕ) (m : Fin n) (l : ℤ) :
    IsClosed (pyramidSetPos n m l) := by
  have hset : pyramidSetPos n m l =
      ⋂ (i : Fin n) (_ : i ≠ m), {x : Fin n → ℝ | |x i| + (l : ℝ) ≤ x m} := by
    ext x; simp [mem_pyramidSetPos]
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le ((continuous_apply i).abs.add continuous_const) (continuous_apply m)

private lemma not_mem_interior_of_coord_eq {n : ℕ} (m : Fin n) {S : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ interior S)
    (hdrop : ∀ δ > 0, Function.update x m (x m - δ) ∉ S) : False := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update x m (x m - t)) :=
    continuous_pi fun j ↦ by
      by_cases hjm : j = m
      · subst hjm
        simp only [Function.update_self]
        exact continuous_const.sub continuous_id
      · simp only [Function.update_of_ne hjm]
        exact continuous_const
  have hupd_mem : ∀ᶠ t in nhds (0 : ℝ), Function.update x m (x m - t) ∈ interior S :=
    (hcont.tendsto' 0 x (by simp)).eventually (isOpen_interior.mem_nhds hx)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hupd_mem
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
    exact half_lt_self hδpos
  exact hdrop (δ / 2) (half_pos hδpos) (interior_subset (hδ hdist))

private lemma interior_pyramidSetPos (n : ℕ) (m : Fin n) (l : ℤ) :
    interior (pyramidSetPos n m l) =
      {x : Fin n → ℝ | ∀ i : Fin n, i ≠ m → |x i| + (l : ℝ) < x m} := by
  let U : Set (Fin n → ℝ) := {x | ∀ i : Fin n, i ≠ m → |x i| + (l : ℝ) < x m}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ (i : Fin n) (_ : i ≠ m), {x : Fin n → ℝ | |x i| + (l : ℝ) < x m} := by
      ext x; simp [U]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases him : i = m
    · simp [him]
    · simp only [him, ne_eq, not_false_eq_true, Set.iInter_true]
      exact isOpen_lt ((continuous_apply i).abs.add continuous_const) (continuous_apply m)
  refine Set.Subset.antisymm ?_ (interior_maximal (fun x hx i him ↦ le_of_lt (hx i him)) hU_open)
  intro x hx i him
  rcases lt_or_eq_of_le (interior_subset hx i him) with hlt | heq
  · exact hlt
  · exact absurd (not_mem_interior_of_coord_eq m hx fun δ hδ hmem ↦ by
      have hcontra := hmem i him
      simp only [Function.update_of_ne him, Function.update_self] at hcontra
      linarith) False.elim

private lemma mem_frontier_pyramidSetPos_iff {n : ℕ} (m : Fin n) (l : ℤ) (x : Fin n → ℝ) :
    x ∈ frontier (pyramidSetPos n m l) ↔
      (∀ i : Fin n, i ≠ m → |x i| + (l : ℝ) ≤ x m) ∧
      ∃ i : Fin n, i ≠ m ∧ |x i| + (l : ℝ) = x m := by
  rw [(isClosed_pyramidSetPos n m l).frontier_eq, Set.mem_sdiff, interior_pyramidSetPos]
  simp only [mem_pyramidSetPos, Set.mem_ofPred_eq, not_forall, not_lt, and_congr_right_iff]
  intro hall
  exact ⟨fun ⟨i, him, hle⟩ ↦ ⟨i, him, le_antisymm (hall i him) hle⟩,
    fun ⟨i, him, heq⟩ ↦ ⟨i, him, heq.ge⟩⟩

/-- Characterization of membership in `pyramidBoundaryPos`: `x ∈ V_{m,l}^+` if and only if
`|x i| + l ≤ x m` for all `i ≠ m`, with equality at some `i ≠ m`. -/
theorem mem_pyramidBoundaryPos_iff {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ} :
    x ∈ pyramidBoundaryPos n m l ↔
      (∀ i : Fin n, i ≠ m → ((x i).natAbs : ℤ) + (l : ℤ) ≤ x m) ∧
      ∃ i : Fin n, i ≠ m ∧ ((x i).natAbs : ℤ) + (l : ℤ) = x m := by
  rw [pyramidBoundaryPos_def, Set.mem_ofPred_eq, mem_frontier_pyramidSetPos_iff]
  have hcast_le : ∀ i : Fin n,
      (|(x i : ℝ)| + ((l : ℤ) : ℝ) ≤ (x m : ℝ)) ↔ ((x i).natAbs : ℤ) + (l : ℤ) ≤ x m := by
    intro i; rw [← Int.cast_abs, ← Int.cast_add, Int.cast_le, Int.natCast_natAbs]
  have hcast_eq : ∀ i : Fin n,
      (|(x i : ℝ)| + ((l : ℤ) : ℝ) = (x m : ℝ)) ↔ ((x i).natAbs : ℤ) + (l : ℤ) = x m := by
    intro i; rw [← Int.cast_abs, ← Int.cast_add, Int.cast_inj, Int.natCast_natAbs]
  exact ⟨fun ⟨h1, i, him, h2⟩ ↦ ⟨fun j hjm ↦ (hcast_le j).mp (h1 j hjm), i, him,
      (hcast_eq i).mp h2⟩,
    fun ⟨h1, i, him, h2⟩ ↦ ⟨fun j hjm ↦ (hcast_le j).mpr (h1 j hjm), i, him,
      (hcast_eq i).mpr h2⟩⟩

/-- Characterization of membership in `pyramidBoundaryNeg`: `x ∈ V_{m,l}^-` if and only if
`x m ≤ -|x i| - l` for all `i ≠ m`, with equality at some `i ≠ m`. -/
theorem mem_pyramidBoundaryNeg_iff {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ} :
    x ∈ pyramidBoundaryNeg n m l ↔
      (∀ i : Fin n, i ≠ m → x m ≤ -((x i).natAbs : ℤ) - (l : ℤ)) ∧
      ∃ i : Fin n, i ≠ m ∧ x m = -((x i).natAbs : ℤ) - (l : ℤ) := by
  rw [← neg_mem_pyramidBoundaryPos_iff, mem_pyramidBoundaryPos_iff]
  simp only [Pi.neg_apply, Int.natAbs_neg]
  exact ⟨fun ⟨h1, i, him, h2⟩ ↦ ⟨fun j hjm ↦ by have := h1 j hjm; omega, i, him, by omega⟩,
    fun ⟨h1, i, him, h2⟩ ↦ ⟨fun j hjm ↦ by have := h1 j hjm; omega, i, him, by omega⟩⟩

private lemma preimage_neg_l1ConeSetPos (n : ℕ) (m : Fin n) (l : ℤ) :
    Homeomorph.neg (Fin n → ℝ) ⁻¹' l1ConeSetPos n m l = l1ConeSetNeg n m l := by
  ext x
  simp only [Set.mem_preimage, Homeomorph.coe_neg, mem_l1ConeSetPos, mem_l1ConeSetNeg,
    Pi.neg_apply, abs_neg]
  constructor <;> intro h <;> linarith

/-- Symmetry between `l1ConeBoundaryPos` and `l1ConeBoundaryNeg` under negation. -/
lemma neg_mem_l1ConeBoundaryPos_iff {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ} :
    -x ∈ l1ConeBoundaryPos n m l ↔ x ∈ l1ConeBoundaryNeg n m l := by
  have hfn : (fun i ↦ ((-x) i : ℝ)) = (Homeomorph.neg (Fin n → ℝ)) (fun i ↦ (x i : ℝ)) := by
    ext i; simp
  change (fun i ↦ ((-x) i : ℝ)) ∈ frontier (l1ConeSetPos n m l) ↔
    (fun i ↦ (x i : ℝ)) ∈ frontier (l1ConeSetNeg n m l)
  rw [hfn, ← Set.mem_preimage, (Homeomorph.neg (Fin n → ℝ)).preimage_frontier,
    preimage_neg_l1ConeSetPos]

private lemma continuous_l1Cone_lhs (n : ℕ) (m : Fin n) (l : ℤ) :
    Continuous (fun x : Fin n → ℝ ↦ (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ)) := by
  refine Continuous.add ?_ continuous_const
  exact continuous_finsetSum (Finset.univ.erase m) fun i _ ↦ (continuous_apply i).abs

private lemma isClosed_l1ConeSetPos (n : ℕ) (m : Fin n) (l : ℤ) :
    IsClosed (l1ConeSetPos n m l) :=
  isClosed_le (continuous_l1Cone_lhs n m l) (continuous_apply m)

private lemma interior_l1ConeSetPos (n : ℕ) (m : Fin n) (l : ℤ) :
    interior (l1ConeSetPos n m l) =
      {x : Fin n → ℝ | (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ) < x m} := by
  let U : Set (Fin n → ℝ) := {x | (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ) < x m}
  have hU_open : IsOpen U := isOpen_lt (continuous_l1Cone_lhs n m l) (continuous_apply m)
  refine Set.Subset.antisymm ?_
    (interior_maximal (fun x hx ↦ le_of_lt (show (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ) <
      x m from hx)) hU_open)
  intro x hx
  have hle : (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ) ≤ x m :=
    mem_l1ConeSetPos.mp (interior_subset hx)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact absurd (not_mem_interior_of_coord_eq m hx fun δ hδ hmem ↦ by
      have hsum_eq : ∑ i ∈ Finset.univ.erase m, |Function.update x m (x m - δ) i| =
          ∑ i ∈ Finset.univ.erase m, |x i| :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [mem_l1ConeSetPos, hsum_eq, Function.update_self] at hmem
      linarith) False.elim

/-- Characterization of membership in `l1ConeBoundaryPos`: `x ∈ W_{m,l}^+` if and only if
`x m = ∑ i ≠ m, |x i| + l`. -/
theorem mem_l1ConeBoundaryPos_iff {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ} :
    x ∈ l1ConeBoundaryPos n m l ↔
      x m = (∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) + (l : ℤ) := by
  rw [l1ConeBoundaryPos_def, Set.mem_ofPred_eq, (isClosed_l1ConeSetPos n m l).frontier_eq,
    Set.mem_sdiff, interior_l1ConeSetPos, mem_l1ConeSetPos, Set.mem_ofPred_eq, not_lt]
  have hcast : ((∑ i ∈ Finset.univ.erase m, |(x i : ℝ)|) + ((l : ℤ) : ℝ)) =
      (((∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) + (l : ℤ) : ℤ) : ℝ) := by
    push_cast
    simp
  rw [hcast, Int.cast_le, Int.cast_le]
  omega

/-- Characterization of membership in `l1ConeBoundaryNeg`: `x ∈ W_{m,l}^-` if and only if
`x m = -(∑ i ≠ m, |x i|) - l`. -/
theorem mem_l1ConeBoundaryNeg_iff {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ} :
    x ∈ l1ConeBoundaryNeg n m l ↔
      x m = -(∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) - (l : ℤ) := by
  rw [← neg_mem_l1ConeBoundaryPos_iff, mem_l1ConeBoundaryPos_iff]
  simp only [Pi.neg_apply, Int.natAbs_neg]
  omega

private lemma erase_fin2 (m : Fin 2) :
    Finset.univ.erase m = {if m = 0 then (1 : Fin 2) else 0} := by
  fin_cases m <;> decide

/-- In dimension $n = 2$, the positive $\ell_1$-cone boundary $W_{m,l}^+$ equals the positive
pyramid boundary $V_{m,l}^+$. -/
theorem l1ConeBoundaryPos_two_eq_pyramidBoundaryPos (m : Fin 2) (l : ℕ) :
    l1ConeBoundaryPos 2 m l = pyramidBoundaryPos 2 m l := by
  have hset : l1ConeSetPos 2 m l = pyramidSetPos 2 m l := by
    ext x
    simp only [mem_l1ConeSetPos, mem_pyramidSetPos, erase_fin2, Finset.sum_singleton]
    constructor
    · intro h i him
      have hi : i = if m = 0 then (1 : Fin 2) else 0 := by
        fin_cases m <;> fin_cases i <;> simp_all
      simpa [hi] using h
    · intro h; refine h _ ?_; fin_cases m <;> decide
  ext x
  simp only [l1ConeBoundaryPos_def, pyramidBoundaryPos_def, Set.mem_ofPred_eq, hset]

/-- In dimension $n = 2$, the negative $\ell_1$-cone boundary $W_{m,l}^-$ equals the negative
pyramid boundary $V_{m,l}^-$. -/
theorem l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg (m : Fin 2) (l : ℕ) :
    l1ConeBoundaryNeg 2 m l = pyramidBoundaryNeg 2 m l := by
  ext x
  rw [← neg_mem_l1ConeBoundaryPos_iff, ← neg_mem_pyramidBoundaryPos_iff,
    l1ConeBoundaryPos_two_eq_pyramidBoundaryPos]

end Boundaries

/-! ### Origin Capture Lemmas -/

section OriginCatch

/-- Any point in the positive $\ell_1$-cone boundary $W_{m,l}^+$ has $\ell_1$-norm at least `l`. -/
lemma l1ConeBoundaryPos_intL1Norm_ge {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ l1ConeBoundaryPos n m l) :
    l ≤ intL1Norm x := by
  have hm : x m = (∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) + (l : ℤ) :=
    mem_l1ConeBoundaryPos_iff.mp hx
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcast : (intL1Norm x : ℤ) =
      ((x m).natAbs : ℤ) + ∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ) := by
    rw [natCast_intL1Norm, ← Finset.add_sum_erase Finset.univ (fun i ↦ |x i|) (Finset.mem_univ m)]
    simp
  omega

/-- Any point in the negative $\ell_1$-cone boundary $W_{m,l}^-$ has $\ell_1$-norm at least `l`. -/
lemma l1ConeBoundaryNeg_intL1Norm_ge {n : ℕ} {m : Fin n} {l : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ l1ConeBoundaryNeg n m l) :
    l ≤ intL1Norm x := by
  have hx' := neg_mem_l1ConeBoundaryPos_iff.mpr hx
  simpa only [intL1Norm_neg] using l1ConeBoundaryPos_intL1Norm_ge hx'

/-- A cop on $W_{m,l}^+$ lies in the positive $\ell_1$-cone around every `r` with
`intL1Norm r ≤ l`. -/
lemma inL1Cone_true_of_l1ConeBoundaryPos {n : ℕ} {m : Fin n} {l : ℕ} {x r : Fin n → ℤ}
    (hx : x ∈ l1ConeBoundaryPos n m l) (hr : intL1Norm r ≤ l) :
    InL1Cone m true x r := by
  rw [inL1Cone_true_iff]
  have hm : x m = (∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) + (l : ℤ) :=
    mem_l1ConeBoundaryPos_iff.mp hx
  have hsum_tri : (∑ i ∈ Finset.univ.erase m, ((x i - r i).natAbs : ℤ)) ≤
      (∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) +
        ∑ i ∈ Finset.univ.erase m, ((r i).natAbs : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Int.natCast_natAbs]
    exact abs_sub (x i) (r i)
  have hnorm_r : (intL1Norm r : ℤ) =
      ((r m).natAbs : ℤ) + ∑ i ∈ Finset.univ.erase m, ((r i).natAbs : ℤ) := by
    rw [natCast_intL1Norm, ← Finset.add_sum_erase Finset.univ (fun i ↦ |r i|) (Finset.mem_univ m)]
    simp
  have hr_cast : (intL1Norm r : ℤ) ≤ (l : ℤ) := Int.ofNat_le.mpr hr
  omega

/-- A cop on $W_{m,l}^-$ lies in the negative $\ell_1$-cone around every `r` with
`intL1Norm r ≤ l`. -/
lemma inL1Cone_false_of_l1ConeBoundaryNeg {n : ℕ} {m : Fin n} {l : ℕ} {x r : Fin n → ℤ}
    (hx : x ∈ l1ConeBoundaryNeg n m l) (hr : intL1Norm r ≤ l) :
    InL1Cone m false x r := by
  rw [← Bool.not_true, ← inL1Cone_neg_iff]
  exact inL1Cone_true_of_l1ConeBoundaryPos (neg_mem_l1ConeBoundaryPos_iff.mpr hx)
    (by simpa [intL1Norm_neg] using hr)

private lemma eq_zero_of_l1ConeBoundaryPos_and_neg {n : ℕ} {m : Fin n} {a b : ℕ} {x : Fin n → ℤ}
    (hpos : x ∈ l1ConeBoundaryPos n m a) (hneg : x ∈ l1ConeBoundaryNeg n m b) :
    x = 0 := by
  have hp := mem_l1ConeBoundaryPos_iff.mp hpos
  have hn := mem_l1ConeBoundaryNeg_iff.mp hneg
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsum0 : (∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)) = 0 := by omega
  have hxm0 : x m = 0 := by omega
  have hall : ∀ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp hsum0
  ext i
  by_cases him : i = m
  · exact him ▸ hxm0
  · exact Int.natAbs_eq_zero.mp
      (Int.ofNat.inj (hall i (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩)))

/-- **Indexed origin capture for $\ell_1$-cone boundaries** $W_{i,l}^\pm$: if for every
coordinate `i : Fin n` (`1 ≤ n`) an indexed cop family `c₀ : ι → Fin n → ℤ` has cops
`iPos i` on $W_{i, kPos i}^+$ and `iNeg i` on $W_{i, kNeg i}^-$ with distinct cross-axis indices,
then `c₀` captures a robber starting at `0`. -/
theorem originCatch_l1Cone_indexed {n : ℕ} {ι : Type*} (hn : 1 ≤ n)
    (c₀ : ι → Fin n → ℤ) (kPos kNeg : Fin n → ℕ) (iPos iNeg : Fin n → ι)
    (hcPos : ∀ i, c₀ (iPos i) ∈ l1ConeBoundaryPos n i (kPos i))
    (hcNeg : ∀ i, c₀ (iNeg i) ∈ l1ConeBoundaryNeg n i (kNeg i))
    (hdistinct : ∀ i j, i ≠ j →
      iPos i ≠ iPos j ∧ iPos i ≠ iNeg j ∧ iNeg i ≠ iPos j ∧ iNeg i ≠ iNeg j) :
    (SimpleGraph.intLatticeGraph n).RobberFirstCaptures c₀ 0 := by
  by_cases hsame : ∃ i : Fin n, iPos i = iNeg i
  · obtain ⟨i, heq⟩ := hsame
    have hz : c₀ (iPos i) = 0 :=
      eq_zero_of_l1ConeBoundaryPos_and_neg (hcPos i) (heq ▸ hcNeg i)
    exact .caught ⟨iPos i, hz⟩
  · push Not at hsame
    let f : Fin n × Bool → ι := fun p ↦ if p.2 then iPos p.1 else iNeg p.1
    have hinj : Function.Injective f := by
      rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hEq
      by_cases hij : i = j
      · subst hij
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd hEq.symm (hsame i)
        · exact absurd hEq (hsame i)
        · rfl
      · exfalso
        have hd := hdistinct i j hij
        cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hEq
        · exact hd.2.2.2 hEq
        · exact hd.2.2.1 hEq
        · exact hd.2.1 hEq
        · exact hd.1 hEq
    have hcone : ∀ p : Fin n × Bool, InL1Cone p.1 p.2 ((c₀ ∘ f) p) 0 := by
      rintro ⟨i, b⟩
      cases b
      · exact inL1Cone_false_of_l1ConeBoundaryNeg (hcNeg i) (by simp)
      · exact inL1Cone_true_of_l1ConeBoundaryPos (hcPos i) (by simp)
    exact (robberFirstCaptures_of_forall_inL1Cone hn (c₀ ∘ f) 0 hcone).comp hinj

/-- **Origin capture for $\ell_1$-cone boundaries** $W_{i,l}^\pm$: if for every coordinate
`i : Fin n` (`1 ≤ n`) there are cops `cPos i ∈ C ∩ W_{i, kPos i}^+` and
`cNeg i ∈ C ∩ W_{i, kNeg i}^-` whose cross-axis positions are pairwise distinct, then the cop set
`C` captures a robber starting at `0` in `SimpleGraph.intLatticeGraph n`. -/
theorem originCatch_l1Cone {n : ℕ} (hn : 1 ≤ n) (C : Set (Fin n → ℤ))
    (kPos kNeg : Fin n → ℕ) (cPos cNeg : Fin n → Fin n → ℤ)
    (hcPos : ∀ i, cPos i ∈ C ∩ l1ConeBoundaryPos n i (kPos i))
    (hcNeg : ∀ i, cNeg i ∈ C ∩ l1ConeBoundaryNeg n i (kNeg i))
    (hdistinct : ∀ i j, i ≠ j →
      cPos i ≠ cPos j ∧ cPos i ≠ cNeg j ∧ cNeg i ≠ cPos j ∧ cNeg i ≠ cNeg j) :
    (SimpleGraph.intLatticeGraph n).RobberFirstCaptures (Subtype.val : C → Fin n → ℤ) 0 := by
  refine originCatch_l1Cone_indexed hn (Subtype.val : C → Fin n → ℤ) kPos kNeg
    (fun i ↦ ⟨cPos i, (hcPos i).1⟩) (fun i ↦ ⟨cNeg i, (hcNeg i).1⟩)
    (fun i ↦ (hcPos i).2) (fun i ↦ (hcNeg i).2) fun i j hij ↦ ?_
  have hd := hdistinct i j hij
  exact ⟨fun h ↦ hd.1 (congrArg Subtype.val h), fun h ↦ hd.2.1 (congrArg Subtype.val h),
    fun h ↦ hd.2.2.1 (congrArg Subtype.val h), fun h ↦ hd.2.2.2 (congrArg Subtype.val h)⟩

/-- **Origin capture in $\mathbb{Z}^2$** using the pyramid boundaries $V_{i,k}^\pm$
(`pyramidBoundaryPos` and `pyramidBoundaryNeg`). -/
theorem originCatch_two (C : Set (Fin 2 → ℤ))
    (kPos kNeg : Fin 2 → ℕ) (cPos cNeg : Fin 2 → Fin 2 → ℤ)
    (hcPos : ∀ i, cPos i ∈ C ∩ pyramidBoundaryPos 2 i (kPos i))
    (hcNeg : ∀ i, cNeg i ∈ C ∩ pyramidBoundaryNeg 2 i (kNeg i))
    (hdistinct : ∀ i j, i ≠ j →
      cPos i ≠ cPos j ∧ cPos i ≠ cNeg j ∧ cNeg i ≠ cPos j ∧ cNeg i ≠ cNeg j) :
    (SimpleGraph.intLatticeGraph 2).RobberFirstCaptures (Subtype.val : C → Fin 2 → ℤ) 0 := by
  simp only [← l1ConeBoundaryPos_two_eq_pyramidBoundaryPos] at hcPos
  simp only [← l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg] at hcNeg
  exact originCatch_l1Cone (by decide) C kPos kNeg cPos cNeg hcPos hcNeg hdistinct

private lemma intAxisPoint_two_mem_l1ConeBoundaryPos {n : ℕ} (i : Fin n) :
    intAxisPoint n i (2 ^ 1 : ℤ) ∈ l1ConeBoundaryPos n i 2 := by
  rw [mem_l1ConeBoundaryPos_iff]
  have hsum : (∑ j ∈ Finset.univ.erase i, (((intAxisPoint n i (2 ^ 1 : ℤ)) j).natAbs : ℤ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hsum, intAxisPoint_apply_self]
  norm_num

private lemma neg_intAxisPoint_two_mem_l1ConeBoundaryNeg {n : ℕ} (i : Fin n) :
    -intAxisPoint n i (2 ^ 1 : ℤ) ∈ l1ConeBoundaryNeg n i 2 :=
  neg_mem_l1ConeBoundaryPos_iff.mp (by simpa using intAxisPoint_two_mem_l1ConeBoundaryPos i)

private lemma intAxisPoint_two_distinct {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    intAxisPoint n i (2 ^ 1 : ℤ) ≠ intAxisPoint n j (2 ^ 1 : ℤ) ∧
    intAxisPoint n i (2 ^ 1 : ℤ) ≠ -intAxisPoint n j (2 ^ 1 : ℤ) ∧
    -intAxisPoint n i (2 ^ 1 : ℤ) ≠ intAxisPoint n j (2 ^ 1 : ℤ) ∧
    -intAxisPoint n i (2 ^ 1 : ℤ) ≠ -intAxisPoint n j (2 ^ 1 : ℤ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrFun h i; simp [hij] at hi
  · have hi := congrFun h i; simp [hij] at hi
  · have hi := congrFun h i; simp [hij] at hi
  · have hi := congrFun h i; simp [hij] at hi

/-- Non-vacuity witness for `originCatch_l1Cone` on `expAxisCopSet 3` with `kPos = kNeg = 2`. -/
theorem originCatch_l1Cone_witness :
    (SimpleGraph.intLatticeGraph 3).RobberFirstCaptures
      (Subtype.val : expAxisCopSet 3 → Fin 3 → ℤ) 0 :=
  originCatch_l1Cone (by decide) (expAxisCopSet 3) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun i ↦ intAxisPoint 3 i (2 ^ 1 : ℤ)) (fun i ↦ -intAxisPoint 3 i (2 ^ 1 : ℤ))
    (fun i ↦ ⟨intAxisPoint_two_pow_mem_expAxisCopSet i le_rfl,
      intAxisPoint_two_mem_l1ConeBoundaryPos i⟩)
    (fun i ↦ ⟨neg_intAxisPoint_two_pow_mem_expAxisCopSet i le_rfl,
      neg_intAxisPoint_two_mem_l1ConeBoundaryNeg i⟩)
    (fun _ _ hij ↦ intAxisPoint_two_distinct hij)

/-- Non-vacuity witness for `originCatch_two` on `expAxisCopSet 2` with `kPos = kNeg = 2`. -/
theorem originCatch_two_witness :
    (SimpleGraph.intLatticeGraph 2).RobberFirstCaptures
      (Subtype.val : expAxisCopSet 2 → Fin 2 → ℤ) 0 :=
  originCatch_two (expAxisCopSet 2) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun i ↦ intAxisPoint 2 i (2 ^ 1 : ℤ)) (fun i ↦ -intAxisPoint 2 i (2 ^ 1 : ℤ))
    (fun i ↦ ⟨intAxisPoint_two_pow_mem_expAxisCopSet i le_rfl,
      l1ConeBoundaryPos_two_eq_pyramidBoundaryPos i 2 ▸
        intAxisPoint_two_mem_l1ConeBoundaryPos i⟩)
    (fun i ↦ ⟨neg_intAxisPoint_two_pow_mem_expAxisCopSet i le_rfl,
      l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg i 2 ▸
        neg_intAxisPoint_two_mem_l1ConeBoundaryNeg i⟩)
    (fun _ _ hij ↦ intAxisPoint_two_distinct hij)

end OriginCatch

end Papers.arxiv_2509_03464
