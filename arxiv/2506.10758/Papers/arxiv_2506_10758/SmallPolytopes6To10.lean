module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10758.SmallAndStructuredPolytopes
public import Papers.arxiv_2506_10758.SmallPolytopesCycleTools
public import Papers.arxiv_2506_10758.SmallPolytopesFacetCount
public import Papers.arxiv_2506_10758.SmallPolytopesFacets
public import Papers.arxiv_2506_10758.SmallPolytopesPolyhedral
public import Papers.arxiv_2506_10758.SmallPolytopesViolators

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.NormalCone

/-!
# Small `STSP(n)` and `EL(n)` Polytopes for `n ∈ {6, 7, 8, 9, 10}`

This module formalizes the exact vertex counts of `STSP(6..14)` (`Table 1`) and the complete
vertex sets, vertex counts, and facet counts of `EL(6)` through `EL(10)` (`Table 1`, Figures
`fig:EL67` and `fig:EL89`, and Appendix `sec:app`) from Samuel C. Gutekunst, *"Circulant TSP:
Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`),
proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2506.10758v1`):
* Section 3.1 Table 1 (`\label{tab:PolyCounts}`, lines 478–496): `table1_stsp_vertex_counts`,
  `edgeLengthPolytope_6_counts`, `edgeLengthPolytope_7_counts`, `edgeLengthPolytope_8_counts`,
  `edgeLengthPolytope_9_counts`, `edgeLengthPolytope_10_counts`.
* Figures `\label{fig:EL67}` and `\label{fig:EL89}` (lines 503–532) and
  Appendix `\label{sec:app}` (lines 951–980): `extremePoints_edgeLengthPolytope_6` through
  `appendixA_vertices_10`.
-/

public section

open Finset Convexity SimpleGraph

namespace Papers.arxiv_2506_10758

section Table1STSP

/-- **Table 1 (`STSP` column)** (`\label{tab:PolyCounts}`, `main.tex` lines 485–493):
Vertex counts `((stspPolytope n).extremePoints ℝ).ncard` for `6 ≤ n ≤ 14`. -/
theorem table1_stsp_vertex_counts :
    ((stspPolytope 6).extremePoints ℝ).ncard = 60 ∧
    ((stspPolytope 7).extremePoints ℝ).ncard = 360 ∧
    ((stspPolytope 8).extremePoints ℝ).ncard = 2520 ∧
    ((stspPolytope 9).extremePoints ℝ).ncard = 20160 ∧
    ((stspPolytope 10).extremePoints ℝ).ncard = 181440 ∧
    ((stspPolytope 11).extremePoints ℝ).ncard = 1814400 ∧
    ((stspPolytope 12).extremePoints ℝ).ncard = 19958400 ∧
    ((stspPolytope 13).extremePoints ℝ).ncard = 239500800 ∧
    ((stspPolytope 14).extremePoints ℝ).ncard = 3113510400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide
  · rw [ncard_extremePoints_stspPolytope (by decide)]; decide

end Table1STSP

section SharedSmallPolytopeHelpers

private lemma edgeLengthPolytope_subset_polyOf {n : ℕ} {ineqs : List DDHalfspace}
    (hineq : ∀ h ∈ ineqs, ∀ x ∈ edgeLengthPolytope n,
      (h.b : ℝ) ≤ ∑ i : Fin (n / 2), (h.w.getD i.val 0 : ℝ) * x i) :
    edgeLengthPolytope n ⊆ polyOf (n / 2) n ineqs := by
  intro x hx
  obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_edgeLengthPolytope hx
  rw [mem_polyOf_iff]
  refine ⟨hnn, hsum, fun h hh ↦ ?_⟩
  rw [ddHalfspaceAffine_apply, sub_nonpos]
  exact hineq h hh x hx

private lemma polyOf_subset_edgeLengthPolytope_of_verts {n : ℕ} {ineqs : List DDHalfspace}
    (hn : 1 ≤ n)
    (hden : (ddRun (n / 2) n ineqs).all (fun v ↦ v.den == 1) = true)
    (hgen : ∀ v ∈ ddRun (n / 2) n ineqs,
      natListToRealVec (n / 2) v.nums ∈ elCycleGenerators n) :
    polyOf (n / 2) n ineqs ⊆ edgeLengthPolytope n := by
  intro x hx
  have hinv := ddRun_sound (d := n / 2) hn ineqs
  rw [polyOf_convexHull_extremePoints] at hx
  rw [edgeLengthPolytope_eq_convexHull]
  refine convexHull_min ?_ (convex_convexHull ℝ _) hx
  intro y hy
  obtain ⟨v, hv, rfl⟩ := hinv.2.1 hy
  rw [List.all_eq_true] at hden
  have hdv : v.den = 1 := beq_iff_eq.mp (hden v hv)
  rw [ddVertToReal_eq_natListToRealVec hdv]
  exact subset_convexHull ℝ (elCycleGenerators n) (hgen v hv)

private lemma dvd_ineq_valid {n q : ℕ} (hn : 3 ≤ n) (hq2 : 2 ≤ q) (hqn : q ∣ n) :
    ∀ x ∈ edgeLengthPolytope n,
      (q : ℝ) ≤ ∑ i : Fin (n / 2),
        ((((List.range (n / 2)).map fun j ↦
          if (j + 1) % q == 0 then 0 else 1).getD i.val 0 : ℕ) : ℝ) * x i := by
  intro x hx
  obtain ⟨_, hsum⟩ := nonneg_and_sum_eq_of_mem_edgeLengthPolytope hx
  have hdvd := sum_dvd_le_of_mem_edgeLengthPolytope hq2 hqn hx
  have hsplit : (∑ i : Fin (n / 2) with q ∣ i.val + 1, x i) +
      (∑ i : Fin (n / 2) with ¬ q ∣ i.val + 1, x i) = (n : ℝ) := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have hmatch : (∑ i : Fin (n / 2),
      ((((List.range (n / 2)).map fun j ↦
        if (j + 1) % q == 0 then 0 else 1).getD i.val 0 : ℕ) : ℝ) * x i) =
      ∑ i : Fin (n / 2) with ¬ q ∣ i.val + 1, x i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      Option.map_some, Option.getD_some]
    by_cases hmod : (i.val + 1) % q = 0
    · have hd : q ∣ i.val + 1 := Nat.dvd_of_mod_eq_zero hmod
      simp [hmod, hd]
    · have hd : ¬ q ∣ i.val + 1 := fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h)
      simp [hmod, hd]
  have hqn_le : q ≤ n := Nat.le_of_dvd (by omega) hqn
  have hcast : ((n - q : ℕ) : ℝ) = (n : ℝ) - (q : ℝ) := Nat.cast_sub hqn_le
  rw [hmatch]; linarith

private lemma dvd_ineq_match {n q : ℕ} (hn : 3 ≤ n) (hq2 : 2 ≤ q) (hqn : q ∣ n) (w : List ℕ)
    (hw : ((List.range (n / 2)).map fun j ↦ if (j + 1) % q == 0 then 0 else 1) = w) :
    ∀ x ∈ edgeLengthPolytope n,
      (q : ℝ) ≤ ∑ i : Fin (n / 2), ((w.getD i.val 0 : ℕ) : ℝ) * x i := by
  subst hw
  exact dvd_ineq_valid hn hq2 hqn

private lemma natList_mem_of_unit {n k : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    {v : List ℕ} (hv : natListToRealVec (n / 2) v ∈ elCycleGenerators n) :
    natListToRealVec (n / 2) (unitLengthAction n k v) ∈ elCycleGenerators n := by
  rw [natListToRealVec_unitLengthAction (by omega) hk]
  exact mem_elCycleGenerators_unit hn hk hv

private lemma fin_val_nsmul'' {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (k • x).val = (k * x.val) % n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod]; congr 1; ring

private lemma unitLengthEquiv_symm_eq_inv {n k kInv : ℕ} (hn : 2 ≤ n)
    (hk : Nat.Coprime k n) (hkInv : Nat.Coprime kInv n)
    (hkmul : (k * kInv) % n = 1 ∨ (k * kInv) % n = n - 1) :
    (unitLengthEquiv n kInv hkInv).symm = unitLengthEquiv n k hk := by
  let _ : NeZero n := ⟨by omega⟩
  have hcomp : ∀ i : Fin (n / 2), unitLengthEquiv n k hk (unitLengthEquiv n kInv hkInv i) = i := by
    intro i
    apply Fin.ext
    have hstep1 := unitLengthEquiv_apply hn hkInv i
    have hstep2 := unitLengthEquiv_apply hn hk (unitLengthEquiv n kInv hkInv i)
    dsimp only at hstep1 hstep2
    let x : Fin n := kInv • (⟨i.val + 1, by omega⟩ : Fin n)
    have hxdef : cycleDist n 0 x = min x.val (-x).val := by
      rw [cycleDist_def, sub_zero, zero_sub]
    have helem : (⟨(unitLengthEquiv n kInv hkInv i).val + 1, by omega⟩ : Fin n) = x ∨
        (⟨(unitLengthEquiv n kInv hkInv i).val + 1, by omega⟩ : Fin n) = -x := by
      rcases min_cases x.val (-x).val with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; exact Fin.ext (by dsimp; rw [hstep1, hxdef, hm])
      · right; exact Fin.ext (by dsimp; rw [hstep1, hxdef, hm])
    have hneg_one_smul (y : Fin n) : (n - 1) • y = -y := by
      have h := add_nsmul y (n - 1) 1
      rw [show n - 1 + 1 = n by omega, one_nsmul,
        show n • y = 0 from Fin.ext (by simp [fin_val_nsmul''])] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hkm : (k * kInv) • (⟨i.val + 1, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ ∨
        (k * kInv) • (⟨i.val + 1, by omega⟩ : Fin n) = -(⟨i.val + 1, by omega⟩ : Fin n) := by
      have hmod_smul : (k * kInv) • (⟨i.val + 1, by omega⟩ : Fin n) =
          ((k * kInv) % n) • (⟨i.val + 1, by omega⟩ : Fin n) :=
        Fin.ext (by simp [fin_val_nsmul'', Nat.mul_mod])
      rw [hmod_smul]
      rcases hkmul with h1 | hm1
      · left; rw [h1, one_nsmul]
      · right; rw [hm1, hneg_one_smul]
    have hcd_neg (y : Fin n) : cycleDist n 0 (-y) = cycleDist n 0 y := by
      rw [cycleDist_def, sub_zero, zero_sub, cycleDist_def, sub_zero, zero_sub]
      rw [neg_neg, Nat.min_comm]
    have hcd_eq : cycleDist n 0 (k • ⟨(unitLengthEquiv n kInv hkInv i).val + 1, by omega⟩) =
        cycleDist n 0 ⟨i.val + 1, by omega⟩ := by
      rcases helem with h1 | h2
      · rw [h1]; dsimp [x]; rw [← mul_nsmul, Nat.mul_comm kInv k]
        rcases hkm with hk1 | hkm1
        · rw [hk1]
        · rw [hkm1, hcd_neg]
      · rw [h2]; dsimp [x]; rw [smul_neg, ← mul_nsmul, Nat.mul_comm kInv k]
        rcases hkm with hk1 | hkm1
        · rw [hk1, hcd_neg]
        · rw [hkm1, neg_neg]
    have hcd_i : cycleDist n 0 ⟨i.val + 1, by omega⟩ = i.val + 1 := by
      rw [cycleDist_def, sub_zero, zero_sub, Fin.val_neg]
      have hne0 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h))]
      dsimp; omega
    omega
  refine Equiv.ext fun i ↦ ?_
  rw [Equiv.symm_apply_eq]
  exact (unitLengthEquiv n k hk).injective (hcomp (unitLengthEquiv n k hk i)).symm

private lemma unit_ineq_valid {n k kInv : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    (hkInv : Nat.Coprime kInv n) (hkmul : (k * kInv) % n = 1 ∨ (k * kInv) % n = n - 1)
    (w w' : List ℕ) (hw : unitLengthAction n kInv w = w') (b : ℕ)
    (hfor : ∀ x ∈ edgeLengthPolytope n,
      (b : ℝ) ≤ ∑ i : Fin (n / 2), (w.getD i.val 0 : ℝ) * x i) :
    ∀ x ∈ edgeLengthPolytope n,
      (b : ℝ) ≤ ∑ i : Fin (n / 2), (w'.getD i.val 0 : ℝ) * x i := by
  subst hw
  intro x hx
  have hperm := sum_unitLengthEquiv_ge_of_forall hn hk (fun i ↦ (w.getD i.val 0 : ℝ)) b hfor x hx
  have hsym := unitLengthEquiv_symm_eq_inv (by omega) hk hkInv hkmul
  have hact := natListToRealVec_unitLengthAction (by omega) hkInv w
  have heq : ∑ i : Fin (n / 2), (w.getD (unitLengthEquiv n k hk i).val 0 : ℝ) * x i =
      ∑ i : Fin (n / 2), (((unitLengthAction n kInv w).getD i.val 0) : ℝ) * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun hact i
    simp only [natListToRealVec_apply, hsym] at hi
    rw [hi]
  linarith

private lemma extremePoints_eq_image_of_dd {n : ℕ} (ineqs : List DDHalfspace)
    (verts : List (List ℕ))
    (hext : (edgeLengthPolytope n).extremePoints ℝ =
      natListToRealVec (n / 2) '' {x | ∃ v ∈ ddRun (n / 2) n ineqs, x = v.nums})
    (hsub1 : (ddRun (n / 2) n ineqs).all (fun v ↦ verts.contains v.nums) = true)
    (hsub2 : verts.all (fun x ↦ ((ddRun (n / 2) n ineqs).map DDVert.nums).contains x) = true) :
    (edgeLengthPolytope n).extremePoints ℝ = natListToRealVec (n / 2) '' {x | x ∈ verts} := by
  rw [hext]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  rw [List.all_eq_true] at hsub1 hsub2
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact List.contains_iff_mem.mp (hsub1 v hv)
  · intro hx
    have hm := List.contains_iff_mem.mp (hsub2 x hx)
    rw [List.mem_map] at hm
    obtain ⟨v, hv, rfl⟩ := hm
    exact ⟨v, hv, rfl⟩

end SharedSmallPolytopeHelpers

section EL6

private def ineqs6 : List DDHalfspace :=
  [⟨[1, 0, 1], 2⟩, ⟨[1, 1, 0], 3⟩, ⟨[2, 1, 0], 4⟩]

private def verts6 : List (List ℕ) :=
  [[6, 0, 0], [2, 4, 0], [0, 4, 2], [3, 0, 3], [1, 2, 3]]

private lemma verts6_el : ∀ v ∈ verts6, natListToRealVec 3 v ∈ elCycleGenerators 6 := by
  intro v hv
  simp only [verts6, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 2, 3, 4, 5] _ (by decide)
  · exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 3, 5, 4, 2] _ (by decide)
  · exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 2, 4, 1, 5, 3] _ (by decide)
  · exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 4, 5, 2, 3] _ (by decide)
  · exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 4, 2, 5, 3] _ (by decide)

private lemma el6_ineq0 :
    ∀ x ∈ edgeLengthPolytope 6,
      ((2 : ℕ) : ℝ) ≤ ∑ i : Fin (6 / 2), (([1, 0, 1] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 6) (q := 2) (by decide) (by decide) (by decide) [1, 0, 1] (by decide)

private lemma el6_ineq1 :
    ∀ x ∈ edgeLengthPolytope 6,
      ((3 : ℕ) : ℝ) ≤ ∑ i : Fin (6 / 2), (([1, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 6) (q := 3) (by decide) (by decide) (by decide) [1, 1, 0] (by decide)

private lemma el6_ineq2 :
    ∀ x ∈ edgeLengthPolytope 6,
      ((4 : ℕ) : ℝ) ≤ ∑ i : Fin (6 / 2), (([2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 6) (by decide) [2, 3] [2, 1, 0] 4 (by decide)
    (by decide) (by decide) ?_
  have hcol : collectViolators 6 [2, 3] [2, 1, 0] 4 = [] := by decide
  rw [hcol]
  intro _ h; cases h

private lemma edgeLengthPolytope_6_eq : edgeLengthPolytope 6 = polyOf 3 6 ineqs6 := by
  refine Set.Subset.antisymm (edgeLengthPolytope_subset_polyOf ?_)
    (polyOf_subset_edgeLengthPolytope_of_verts (by decide) (by decide) ?_)
  · intro h hh
    simp only [ineqs6, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact el6_ineq0
    · exact el6_ineq1
    · exact el6_ineq2
  · intro v hv
    have hnums : v.nums ∈ verts6 := by
      have hall : (ddRun 3 6 ineqs6).all (fun v ↦ verts6.contains v.nums) = true := by decide
      rw [List.all_eq_true] at hall
      exact List.contains_iff_mem.mp (hall v hv)
    exact verts6_el v.nums hnums

/-- Exact extreme points of `EL(6)` (`Figure 4` left, `\label{fig:EL67}`, `main.tex` line 507):
the `5` vectors `(6,0,0), (2,4,0), (0,4,2), (3,0,3), (1,2,3)`. -/
theorem extremePoints_edgeLengthPolytope_6 :
    (edgeLengthPolytope 6).extremePoints ℝ =
      natListToRealVec 3 '' {x | x ∈
      [[6, 0, 0], [2, 4, 0], [0, 4, 2], [3, 0, 3], [1, 2, 3]]} := by
  have h := ncard_facets_of_doubleDesc_filtered (n := 6) (by decide) ineqs6
    edgeLengthPolytope_6_eq (by decide) (by decide) (by decide) (by decide)
  exact extremePoints_eq_image_of_dd ineqs6 verts6 h.1 (by decide) (by decide)

/-- **Table 1 (`n = 6`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 485):
`EL(6)` has `5` vertices and `5` facets (`2t_1 + t_2 ≥ 4`, `t_1 + t_2 ≥ 3`, `t_1 + t_3 ≥ 2`,
`t_2 ≥ 0`, `t_3 ≥ 0`; `t_1 ≥ 0` touches only the single vertex `(0,4,2)`). -/
theorem edgeLengthPolytope_6_counts :
    ((edgeLengthPolytope 6).extremePoints ℝ).ncard = 5 ∧
      {F : Set (Fin (6 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 6) F}.ncard = 5 := by
  have h := ncard_facets_of_doubleDesc_filtered (n := 6) (by decide) ineqs6
    edgeLengthPolytope_6_eq (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.2.1.trans (by decide), h.2.2.trans (by decide)⟩

end EL6

section EL7

/-- **Appendix A (`n = 7`)** (`main.tex` line 952), **Table 1 (`n = 7`)** (line 486), and
`Figure 4` right (`\label{fig:EL67}`, line 512): `EL(7)` has `3` vertices
`(7, 0, 0), (0, 7, 0), (0, 0, 7)` and `3` facets. -/
theorem appendixA_vertices_7 :
    (edgeLengthPolytope 7).extremePoints ℝ =
      natListToRealVec 3 '' {x | x ∈ [[7, 0, 0], [0, 7, 0], [0, 0, 7]]} := by
  rw [extremePoints_edgeLengthPolytope_of_prime Nat.prime_seven (by decide)]
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨[7, 0, 0], Or.inl rfl, ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 7, 0], Or.inr (Or.inl rfl), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 7], Or.inr (Or.inr rfl), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]

/-- **Table 1 (`n = 7`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 486):
`EL(7)` has `3` vertices and `3` facets. -/
theorem edgeLengthPolytope_7_counts :
    ((edgeLengthPolytope 7).extremePoints ℝ).ncard = 3 ∧
      {F : Set (Fin (7 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 7) F}.ncard = 3 :=
  ⟨ncard_extremePoints_edgeLengthPolytope_of_prime Nat.prime_seven (by decide),
    ncard_facets_edgeLengthPolytope_of_prime Nat.prime_seven (by decide)⟩

end EL7

section EL8

private def ineqs8 : List DDHalfspace :=
  [⟨[1, 0, 1, 0], 2⟩, ⟨[1, 1, 1, 0], 4⟩, ⟨[1, 2, 3, 0], 6⟩, ⟨[3, 2, 1, 0], 6⟩]

private def verts8 : List (List ℕ) :=
  [[8, 0, 0, 0], [0, 0, 8, 0], [6, 0, 0, 2], [2, 6, 0, 0], [0, 6, 2, 0],
   [0, 0, 6, 2], [1, 0, 3, 4], [3, 0, 1, 4], [2, 2, 0, 4], [0, 2, 2, 4]]

private lemma verts8_el : ∀ v ∈ verts8, natListToRealVec 4 v ∈ elCycleGenerators 8 := by
  have hr0 : natListToRealVec 4 [8, 0, 0, 0] ∈ elCycleGenerators 8 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 2, 3, 4, 5, 6, 7] _ (by decide)
  have hr1 : natListToRealVec 4 [6, 0, 0, 2] ∈ elCycleGenerators 8 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 2, 3, 7, 6, 5, 4] _ (by decide)
  have hr2 : natListToRealVec 4 [2, 6, 0, 0] ∈ elCycleGenerators 8 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 3, 5, 7, 6, 4, 2] _ (by decide)
  have hr3 : natListToRealVec 4 [1, 0, 3, 4] ∈ elCycleGenerators 8 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 5, 2, 6, 3, 7, 4] _ (by decide)
  have hr4 : natListToRealVec 4 [2, 2, 0, 4] ∈ elCycleGenerators 8 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 5, 7, 3, 2, 6, 4] _ (by decide)
  have hc3 : Nat.Coprime 3 8 := by decide
  intro v hv
  simp only [verts8, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr0
  · exact (by decide : unitLengthAction 8 3 [8, 0, 0, 0] = [0, 0, 8, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr0
  · exact hr1
  · exact hr2
  · exact (by decide : unitLengthAction 8 3 [2, 6, 0, 0] = [0, 6, 2, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr2
  · exact (by decide : unitLengthAction 8 3 [6, 0, 0, 2] = [0, 0, 6, 2]) ▸
      natList_mem_of_unit (by decide) hc3 hr1
  · exact hr3
  · exact (by decide : unitLengthAction 8 3 [1, 0, 3, 4] = [3, 0, 1, 4]) ▸
      natList_mem_of_unit (by decide) hc3 hr3
  · exact hr4
  · exact (by decide : unitLengthAction 8 3 [2, 2, 0, 4] = [0, 2, 2, 4]) ▸
      natList_mem_of_unit (by decide) hc3 hr4

private lemma el8_ineq0 :
    ∀ x ∈ edgeLengthPolytope 8,
      ((2 : ℕ) : ℝ) ≤ ∑ i : Fin (8 / 2), (([1, 0, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 8) (q := 2) (by decide) (by decide) (by decide) [1, 0, 1, 0] (by decide)

private lemma el8_ineq1 :
    ∀ x ∈ edgeLengthPolytope 8,
      ((4 : ℕ) : ℝ) ≤ ∑ i : Fin (8 / 2), (([1, 1, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 8) (by decide) [2, 4] [1, 1, 1, 0] 4 (by decide)
    (by decide) (by decide) ?_
  have hcol : collectViolators 8 [2, 4] [1, 1, 1, 0] 4 = [] := by decide
  rw [hcol]; intro _ h; cases h

private lemma el8_ineq2 :
    ∀ x ∈ edgeLengthPolytope 8,
      ((6 : ℕ) : ℝ) ≤ ∑ i : Fin (8 / 2), (([1, 2, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 8) (by decide) [2, 4] [1, 2, 3, 0] 6 (by decide)
    (by decide) (by decide) ?_
  have hcol : collectViolators 8 [2, 4] [1, 2, 3, 0] 6 = [[4, 0, 0, 4]] := by decide
  have hno : hasHamCycleShifted 8 [4, 0, 0, 4] = false := by decide
  rw [hcol]; intro v hv
  rw [List.mem_singleton.mp hv]
  exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false (by decide) _ (by decide) hno

private lemma el8_ineq3 :
    ∀ x ∈ edgeLengthPolytope 8,
      ((6 : ℕ) : ℝ) ≤ ∑ i : Fin (8 / 2), (([3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 8) (k := 3) (kInv := 3) (by decide) (by decide) (by decide) (by decide)
    [1, 2, 3, 0] [3, 2, 1, 0] (by decide) 6 el8_ineq2

private lemma edgeLengthPolytope_8_eq : edgeLengthPolytope 8 = polyOf 4 8 ineqs8 := by
  refine Set.Subset.antisymm (edgeLengthPolytope_subset_polyOf ?_)
    (polyOf_subset_edgeLengthPolytope_of_verts (by decide) (by decide) ?_)
  · intro h hh
    simp only [ineqs8, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact el8_ineq0
    · exact el8_ineq1
    · exact el8_ineq2
    · exact el8_ineq3
  · intro v hv
    have hnums : v.nums ∈ verts8 := by
      have hall : (ddRun 4 8 ineqs8).all (fun v ↦ verts8.contains v.nums) = true := by decide
      rw [List.all_eq_true] at hall
      exact List.contains_iff_mem.mp (hall v hv)
    exact verts8_el v.nums hnums

/-- **Appendix A (`n = 8`)** (`main.tex` lines 954–956) and `Figure 5` left (`\label{fig:EL89}`,
`main.tex` line 523): the extreme points of `EL(8)` are the exact `10` vectors listed in Appendix A.
-/
theorem appendixA_vertices_8 :
    (edgeLengthPolytope 8).extremePoints ℝ =
      natListToRealVec 4 '' {x | x ∈
      [[8, 0, 0, 0], [0, 0, 8, 0], [6, 0, 0, 2],
       [2, 6, 0, 0], [0, 6, 2, 0], [0, 0, 6, 2], [1, 0, 3, 4], [3, 0, 1, 4], [2, 2, 0, 4],
       [0, 2, 2, 4]]} := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 8) (by decide) (by decide) ineqs8
    edgeLengthPolytope_8_eq (by decide) (by decide) (by decide) (by decide)
  exact extremePoints_eq_image_of_dd ineqs8 verts8 h.1 (by decide) (by decide)

/-- **Table 1 (`n = 8`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 487):
`EL(8)` has `10` vertices and `8` facets. -/
theorem edgeLengthPolytope_8_counts :
    ((edgeLengthPolytope 8).extremePoints ℝ).ncard = 10 ∧
      {F : Set (Fin (8 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 8) F}.ncard = 8 := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 8) (by decide) (by decide) ineqs8
    edgeLengthPolytope_8_eq (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.2.1.trans (by decide), h.2.2.trans (by decide)⟩

end EL8

section EL9

private def ineqs9 : List DDHalfspace :=
  [⟨[1, 1, 0, 1], 3⟩]

private def verts9 : List (List ℕ) :=
  [[9, 0, 0, 0], [0, 9, 0, 0], [0, 0, 0, 9], [3, 0, 6, 0], [0, 3, 6, 0], [0, 0, 6, 3]]

private lemma verts9_el : ∀ v ∈ verts9, natListToRealVec 4 v ∈ elCycleGenerators 9 := by
  have hr0 : natListToRealVec 4 [9, 0, 0, 0] ∈ elCycleGenerators 9 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8] _ (by decide)
  have hr1 : natListToRealVec 4 [3, 0, 6, 0] ∈ elCycleGenerators 9 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 4, 7, 8, 2, 5, 6, 3] _ (by decide)
  have hc2 : Nat.Coprime 2 9 := by decide
  have hc4 : Nat.Coprime 4 9 := by decide
  intro v hv
  simp only [verts9, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr0
  · exact (by decide : unitLengthAction 9 2 [9, 0, 0, 0] = [0, 9, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc2 hr0
  · exact (by decide : unitLengthAction 9 4 [9, 0, 0, 0] = [0, 0, 0, 9]) ▸
      natList_mem_of_unit (by decide) hc4 hr0
  · exact hr1
  · exact (by decide : unitLengthAction 9 2 [3, 0, 6, 0] = [0, 3, 6, 0]) ▸
      natList_mem_of_unit (by decide) hc2 hr1
  · exact (by decide : unitLengthAction 9 4 [3, 0, 6, 0] = [0, 0, 6, 3]) ▸
      natList_mem_of_unit (by decide) hc4 hr1

private lemma edgeLengthPolytope_9_eq : edgeLengthPolytope 9 = polyOf 4 9 ineqs9 := by
  refine Set.Subset.antisymm (edgeLengthPolytope_subset_polyOf ?_)
    (polyOf_subset_edgeLengthPolytope_of_verts (by decide) (by decide) ?_)
  · intro h hh
    rw [ineqs9, List.mem_singleton] at hh
    subst hh
    exact dvd_ineq_match (n := 9) (q := 3) (by decide) (by decide) (by decide)
      [1, 1, 0, 1] (by decide)
  · intro v hv
    have hnums : v.nums ∈ verts9 := by
      have hall : (ddRun 4 9 ineqs9).all (fun v ↦ verts9.contains v.nums) = true := by decide
      rw [List.all_eq_true] at hall
      exact List.contains_iff_mem.mp (hall v hv)
    exact verts9_el v.nums hnums

/-- **Appendix A (`n = 9`)** (`main.tex` lines 958–959) and `Figure 5` right (`\label{fig:EL89}`,
`main.tex` line 528): the extreme points of `EL(9)` are the exact `6` vectors listed in Appendix A.
-/
theorem appendixA_vertices_9 :
    (edgeLengthPolytope 9).extremePoints ℝ =
      natListToRealVec 4 '' {x | x ∈
      [[9, 0, 0, 0], [0, 9, 0, 0], [0, 0, 0, 9],
       [3, 0, 6, 0], [0, 3, 6, 0], [0, 0, 6, 3]]} := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 9) (by decide) (by decide) ineqs9
    edgeLengthPolytope_9_eq (by decide) (by decide) (by decide) (by decide)
  exact extremePoints_eq_image_of_dd ineqs9 verts9 h.1 (by decide) (by decide)

/-- **Table 1 (`n = 9`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 488):
`EL(9)` has `6` vertices and `5` facets. -/
theorem edgeLengthPolytope_9_counts :
    ((edgeLengthPolytope 9).extremePoints ℝ).ncard = 6 ∧
      {F : Set (Fin (9 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 9) F}.ncard = 5 := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 9) (by decide) (by decide) ineqs9
    edgeLengthPolytope_9_eq (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.2.1.trans (by decide), h.2.2.trans (by decide)⟩

end EL9

section EL10

private def ineqs10 : List DDHalfspace :=
  [⟨[1, 0, 1, 0, 1], 2⟩, ⟨[1, 1, 1, 1, 0], 5⟩, ⟨[2, 1, 2, 1, 0], 6⟩,
   ⟨[2, 1, 4, 3, 0], 8⟩, ⟨[4, 3, 2, 1, 0], 8⟩]

private def verts10 : List (List ℕ) :=
  [[10, 0, 0, 0, 0], [0, 0, 10, 0, 0], [5, 0, 0, 0, 5], [0, 0, 5, 0, 5],
   [2, 8, 0, 0, 0], [0, 8, 2, 0, 0], [0, 8, 0, 0, 2], [2, 0, 0, 8, 0],
   [0, 0, 0, 8, 2], [0, 0, 2, 8, 0], [1, 0, 0, 4, 5], [0, 4, 1, 0, 5],
   [0, 5, 0, 1, 4], [0, 1, 0, 5, 4], [3, 2, 0, 0, 5], [0, 0, 3, 2, 5],
   [1, 3, 0, 1, 5], [0, 1, 1, 3, 5]]

private lemma verts10_el : ∀ v ∈ verts10, natListToRealVec 5 v ∈ elCycleGenerators 10 := by
  have hr0 : natListToRealVec 5 [10, 0, 0, 0, 0] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] _ (by decide)
  have hr1 : natListToRealVec 5 [5, 0, 0, 0, 5] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 6, 7, 2, 3, 8, 9, 4, 5] _ (by decide)
  have hr2 : natListToRealVec 5 [2, 8, 0, 0, 0] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 3, 5, 7, 9, 8, 6, 4, 2] _ (by decide)
  have hr3 : natListToRealVec 5 [0, 8, 2, 0, 0] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 2, 4, 6, 8, 1, 9, 7, 5, 3] _ (by decide)
  have hr4 : natListToRealVec 5 [0, 8, 0, 0, 2] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 2, 4, 6, 8, 3, 1, 9, 7, 5] _ (by decide)
  have hr5 : natListToRealVec 5 [1, 0, 0, 4, 5] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 6, 2, 7, 3, 8, 4, 9, 5] _ (by decide)
  have hr6 : natListToRealVec 5 [0, 5, 0, 1, 4] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 2, 4, 9, 1, 6, 8, 3, 7, 5] _ (by decide)
  have hr7 : natListToRealVec 5 [3, 2, 0, 0, 5] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 6, 7, 2, 4, 9, 8, 3, 5] _ (by decide)
  have hr8 : natListToRealVec 5 [1, 3, 0, 1, 5] ∈ elCycleGenerators 10 :=
    mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 6, 8, 3, 9, 4, 2, 7, 5] _ (by decide)
  have hc3 : Nat.Coprime 3 10 := by decide
  intro v hv
  simp only [verts10, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr0
  · exact (by decide : unitLengthAction 10 3 [10, 0, 0, 0, 0] = [0, 0, 10, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr0
  · exact hr1
  · exact (by decide : unitLengthAction 10 3 [5, 0, 0, 0, 5] = [0, 0, 5, 0, 5]) ▸
      natList_mem_of_unit (by decide) hc3 hr1
  · exact hr2
  · exact hr3
  · exact hr4
  · exact (by decide : unitLengthAction 10 3 [0, 8, 2, 0, 0] = [2, 0, 0, 8, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr3
  · exact (by decide : unitLengthAction 10 3 [0, 8, 0, 0, 2] = [0, 0, 0, 8, 2]) ▸
      natList_mem_of_unit (by decide) hc3 hr4
  · exact (by decide : unitLengthAction 10 3 [2, 8, 0, 0, 0] = [0, 0, 2, 8, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr2
  · exact hr5
  · exact (by decide : unitLengthAction 10 3 [1, 0, 0, 4, 5] = [0, 4, 1, 0, 5]) ▸
      natList_mem_of_unit (by decide) hc3 hr5
  · exact hr6
  · exact (by decide : unitLengthAction 10 3 [0, 5, 0, 1, 4] = [0, 1, 0, 5, 4]) ▸
      natList_mem_of_unit (by decide) hc3 hr6
  · exact hr7
  · exact (by decide : unitLengthAction 10 3 [3, 2, 0, 0, 5] = [0, 0, 3, 2, 5]) ▸
      natList_mem_of_unit (by decide) hc3 hr7
  · exact hr8
  · exact (by decide : unitLengthAction 10 3 [1, 3, 0, 1, 5] = [0, 1, 1, 3, 5]) ▸
      natList_mem_of_unit (by decide) hc3 hr8

private lemma el10_ineq0 :
    ∀ x ∈ edgeLengthPolytope 10,
      ((2 : ℕ) : ℝ) ≤ ∑ i : Fin (10 / 2), (([1, 0, 1, 0, 1] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 10) (q := 2) (by decide) (by decide) (by decide) [1, 0, 1, 0, 1] (by decide)

private lemma el10_ineq1 :
    ∀ x ∈ edgeLengthPolytope 10,
      ((5 : ℕ) : ℝ) ≤ ∑ i : Fin (10 / 2), (([1, 1, 1, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 10) (by decide) [2, 5] [1, 1, 1, 1, 0] 5
    (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 10 [2, 5] [1, 1, 1, 1, 0] 5 = [] := by decide
  rw [hcol]; intro _ h; cases h

private lemma el10_ineq2 :
    ∀ x ∈ edgeLengthPolytope 10,
      ((6 : ℕ) : ℝ) ≤ ∑ i : Fin (10 / 2), (([2, 1, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 10) (by decide) [2, 5] [2, 1, 2, 1, 0] 6
    (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 10 [2, 5] [2, 1, 2, 1, 0] 6 = [] := by decide
  rw [hcol]; intro _ h; cases h

private lemma el10_ineq3 :
    ∀ x ∈ edgeLengthPolytope 10,
      ((8 : ℕ) : ℝ) ≤ ∑ i : Fin (10 / 2), (([2, 1, 4, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 10) (by decide) [2, 5] [2, 1, 4, 3, 0] 8
    (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 10 [2, 5] [2, 1, 4, 3, 0] 8 =
      [[0, 6, 0, 0, 4], [1, 4, 0, 0, 5]] := by decide
  have h0 : hasHamCycleShifted 10 [0, 6, 0, 0, 4] = false := by decide
  have h1 : hasHamCycleShifted 10 [1, 4, 0, 0, 5] = false := by decide
  rw [hcol]; intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false (by decide) _ (by decide) h0
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false (by decide) _ (by decide) h1

private lemma el10_ineq4 :
    ∀ x ∈ edgeLengthPolytope 10,
      ((8 : ℕ) : ℝ) ≤ ∑ i : Fin (10 / 2), (([4, 3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 10) (k := 3) (kInv := 3) (by decide) (by decide) (by decide) (by decide)
    [2, 1, 4, 3, 0] [4, 3, 2, 1, 0] (by decide) 8 el10_ineq3

private lemma edgeLengthPolytope_10_eq : edgeLengthPolytope 10 = polyOf 5 10 ineqs10 := by
  refine Set.Subset.antisymm (edgeLengthPolytope_subset_polyOf ?_)
    (polyOf_subset_edgeLengthPolytope_of_verts (by decide) (by decide) ?_)
  · intro h hh
    simp only [ineqs10, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact el10_ineq0
    · exact el10_ineq1
    · exact el10_ineq2
    · exact el10_ineq3
    · exact el10_ineq4
  · intro v hv
    have hnums : v.nums ∈ verts10 := by
      have hall : (ddRun 5 10 ineqs10).all (fun v ↦ verts10.contains v.nums) = true := by decide
      rw [List.all_eq_true] at hall
      exact List.contains_iff_mem.mp (hall v hv)
    exact verts10_el v.nums hnums

/-- **Appendix A (`n = 10`)** (`main.tex` lines 961–979):
The extreme points of `EL(10)` are the exact `18` vectors listed in Appendix A. -/
theorem appendixA_vertices_10 :
    (edgeLengthPolytope 10).extremePoints ℝ =
      natListToRealVec 5 '' {x | x ∈
      [[10, 0, 0, 0, 0], [0, 0, 10, 0, 0], [5, 0, 0, 0, 5],
       [0, 0, 5, 0, 5], [2, 8, 0, 0, 0], [0, 8, 2, 0, 0], [0, 8, 0, 0, 2], [2, 0, 0, 8, 0],
       [0, 0, 0, 8, 2], [0, 0, 2, 8, 0], [1, 0, 0, 4, 5], [0, 4, 1, 0, 5], [0, 5, 0, 1, 4],
       [0, 1, 0, 5, 4], [3, 2, 0, 0, 5], [0, 0, 3, 2, 5], [1, 3, 0, 1, 5], [0, 1, 1, 3, 5]]} := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 10) (by decide) (by decide) ineqs10
    edgeLengthPolytope_10_eq (by decide) (by decide) (by decide) (by decide)
  exact extremePoints_eq_image_of_dd ineqs10 verts10 h.1 (by decide) (by decide)

/-- **Table 1 (`n = 10`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 489):
`EL(10)` has `18` vertices and `10` facets. -/
theorem edgeLengthPolytope_10_counts :
    ((edgeLengthPolytope 10).extremePoints ℝ).ncard = 18 ∧
      {F : Set (Fin (10 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 10) F}.ncard = 10 := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 10) (by decide) (by decide) ineqs10
    edgeLengthPolytope_10_eq (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.2.1.trans (by decide), h.2.2.trans (by decide)⟩

end EL10

end Papers.arxiv_2506_10758
