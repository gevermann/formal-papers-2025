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
# Small `EL(n)` Polytopes for `n ∈ {11, 12}`

This module formalizes the complete vertex sets, vertex counts, and facet counts of `EL(11)`
and `EL(12)` (`Table 1` and Appendix `sec:app`) from Samuel C. Gutekunst, *"Circulant TSP:
Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`),
proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2506.10758v1`):
* Section 3.1 Table 1 (`\label{tab:PolyCounts}`, lines 490–491): `edgeLengthPolytope_11_counts`,
  `edgeLengthPolytope_12_counts`.
* Appendix `\label{sec:app}` (lines 982–1038): `appendixA_vertices_11`, `appendixA_vertices_12`.
-/

public section

open Finset Convexity SimpleGraph

namespace Papers.arxiv_2506_10758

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

section EL11

/-- **Appendix A (`n = 11`)** (`main.tex` lines 982–987):
`EL(11)` has the `5` extreme points `(11,0,0,0,0), ..., (0,0,0,0,11)`. -/
theorem appendixA_vertices_11 :
    (edgeLengthPolytope 11).extremePoints ℝ =
      natListToRealVec 5 '' {x | x ∈ [[11, 0, 0, 0, 0], [0, 11, 0, 0, 0], [0, 0, 11, 0, 0],
      [0, 0, 0, 11, 0], [0, 0, 0, 0, 11]]} := by
  rw [extremePoints_edgeLengthPolytope_of_prime (by decide) (by decide)]
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨[11, 0, 0, 0, 0], Or.inl rfl, ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 11, 0, 0, 0], Or.inr (Or.inl rfl), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 11, 0, 0], Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 0, 11, 0], Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 0, 0, 11], Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]

/-- **Table 1 (`n = 11`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 490):
`EL(11)` has `5` vertices and `5` facets. -/
theorem edgeLengthPolytope_11_counts :
    ((edgeLengthPolytope 11).extremePoints ℝ).ncard = 5 ∧
      {F : Set (Fin (11 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 11) F}.ncard = 5 :=
  ⟨ncard_extremePoints_edgeLengthPolytope_of_prime (by decide) (by decide),
    ncard_facets_edgeLengthPolytope_of_prime (by decide) (by decide)⟩

end EL11

section EL12

private def ineqs12 : List DDHalfspace :=
  [⟨[1, 0, 1, 0, 1, 0], 2⟩, ⟨[1, 1, 0, 1, 1, 0], 3⟩, ⟨[1, 1, 1, 0, 1, 1], 4⟩,
   ⟨[1, 1, 1, 1, 1, 0], 6⟩, ⟨[2, 1, 0, 1, 2, 1], 4⟩, ⟨[3, 2, 1, 2, 3, 0], 10⟩,
   ⟨[1, 4, 3, 2, 5, 0], 10⟩, ⟨[5, 4, 3, 2, 1, 0], 10⟩, ⟨[3, 4, 5, 6, 7, 0], 22⟩,
   ⟨[7, 4, 5, 6, 3, 0], 22⟩]

private def verts12 : List (List ℕ) :=
  [[12, 0, 0, 0, 0, 0], [0, 0, 0, 0, 12, 0],
   [10, 0, 0, 0, 0, 2], [0, 0, 0, 0, 10, 2], [2, 10, 0, 0, 0, 0], [0, 10, 2, 0, 0, 0],
   [0, 10, 0, 0, 2, 0], [3, 0, 9, 0, 0, 0], [0, 0, 9, 0, 3, 0], [4, 0, 0, 8, 0, 0],
   [0, 0, 4, 8, 0, 0], [0, 0, 0, 8, 4, 0], [0, 4, 8, 0, 0, 0], [0, 0, 8, 4, 0, 0],
   [3, 0, 3, 0, 0, 6], [0, 0, 3, 0, 3, 6], [0, 3, 8, 0, 0, 1], [0, 0, 8, 3, 0, 1],
   [0, 3, 4, 0, 0, 5], [0, 0, 4, 3, 0, 5], [2, 0, 0, 4, 0, 6], [0, 0, 2, 4, 0, 6],
   [0, 0, 0, 4, 2, 6], [2, 4, 0, 0, 0, 6], [0, 4, 0, 0, 2, 6], [0, 4, 2, 0, 0, 6],
   [4, 0, 2, 0, 0, 6], [0, 0, 2, 0, 4, 6], [2, 0, 0, 8, 0, 2], [0, 0, 2, 8, 0, 2],
   [0, 0, 0, 8, 2, 2], [2, 2, 0, 8, 0, 0], [0, 2, 2, 8, 0, 0], [0, 2, 0, 8, 2, 0],
   [4, 1, 0, 1, 0, 6], [0, 1, 0, 1, 4, 6], [6, 1, 0, 0, 0, 5], [1, 0, 0, 0, 5, 6],
   [5, 0, 0, 0, 1, 6], [0, 1, 0, 0, 6, 5], [1, 2, 9, 0, 0, 0], [0, 2, 9, 0, 1, 0],
   [1, 0, 9, 2, 0, 0], [0, 0, 9, 2, 1, 0], [1, 0, 3, 2, 0, 6], [1, 2, 3, 0, 0, 6],
   [0, 2, 3, 0, 1, 6], [0, 0, 3, 2, 1, 6]]

private def verts12_s3 : List DDVert :=
  [⟨[12, 0, 0, 0, 0, 0], 1, [1, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 12, 0], 1, [0, 1, 2, 3, 5]⟩,
   ⟨[2, 10, 0, 0, 0, 0], 1, [6, 2, 3, 4, 5]⟩,
   ⟨[0, 10, 2, 0, 0, 0], 1, [6, 0, 3, 4, 5]⟩,
   ⟨[0, 10, 0, 0, 2, 0], 1, [6, 0, 2, 3, 5]⟩,
   ⟨[3, 0, 9, 0, 0, 0], 1, [7, 1, 3, 4, 5]⟩,
   ⟨[3, 0, 0, 0, 0, 9], 1, [7, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 9, 0, 3, 0], 1, [7, 0, 1, 3, 5]⟩,
   ⟨[0, 0, 0, 0, 3, 9], 1, [7, 0, 1, 2, 3]⟩,
   ⟨[2, 1, 0, 0, 0, 9], 1, [7, 6, 2, 3, 4]⟩,
   ⟨[2, 0, 0, 1, 0, 9], 1, [7, 6, 1, 2, 4]⟩,
   ⟨[0, 3, 9, 0, 0, 0], 1, [7, 0, 3, 4, 5]⟩,
   ⟨[0, 3, 2, 0, 0, 7], 1, [7, 6, 0, 3, 4]⟩,
   ⟨[0, 0, 9, 3, 0, 0], 1, [7, 0, 1, 4, 5]⟩,
   ⟨[0, 0, 2, 3, 0, 7], 1, [7, 6, 0, 1, 4]⟩,
   ⟨[0, 1, 0, 0, 2, 9], 1, [7, 6, 0, 2, 3]⟩,
   ⟨[0, 0, 0, 1, 2, 9], 1, [7, 6, 0, 1, 2]⟩,
   ⟨[4, 0, 0, 8, 0, 0], 1, [8, 1, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 8, 4, 0], 1, [8, 0, 1, 2, 5]⟩,
   ⟨[2, 2, 0, 8, 0, 0], 1, [8, 6, 2, 4, 5]⟩,
   ⟨[0, 2, 2, 8, 0, 0], 1, [8, 6, 0, 4, 5]⟩,
   ⟨[0, 2, 0, 8, 2, 0], 1, [8, 6, 0, 2, 5]⟩,
   ⟨[2, 0, 0, 8, 0, 2], 1, [8, 6, 1, 2, 4]⟩,
   ⟨[0, 0, 4, 8, 0, 0], 1, [8, 0, 1, 4, 5]⟩,
   ⟨[0, 0, 2, 8, 0, 2], 1, [8, 6, 0, 1, 4]⟩,
   ⟨[0, 0, 0, 8, 2, 2], 1, [8, 6, 0, 1, 2]⟩]

private def verts12_s6 : List DDVert :=
  [⟨[12, 0, 0, 0, 0, 0], 1, [1, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 12, 0], 1, [0, 1, 2, 3, 5]⟩,
   ⟨[2, 10, 0, 0, 0, 0], 1, [6, 2, 3, 4, 5]⟩,
   ⟨[0, 10, 2, 0, 0, 0], 1, [6, 0, 3, 4, 5]⟩,
   ⟨[0, 10, 0, 0, 2, 0], 1, [6, 0, 2, 3, 5]⟩,
   ⟨[3, 0, 9, 0, 0, 0], 1, [7, 1, 3, 4, 5]⟩,
   ⟨[0, 0, 9, 0, 3, 0], 1, [7, 0, 1, 3, 5]⟩,
   ⟨[4, 0, 0, 8, 0, 0], 1, [8, 1, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 8, 4, 0], 1, [8, 0, 1, 2, 5]⟩,
   ⟨[2, 2, 0, 8, 0, 0], 1, [8, 6, 2, 4, 5]⟩,
   ⟨[0, 2, 2, 8, 0, 0], 1, [8, 6, 0, 4, 5]⟩,
   ⟨[0, 2, 0, 8, 2, 0], 1, [8, 6, 0, 2, 5]⟩,
   ⟨[2, 0, 0, 8, 0, 2], 1, [8, 6, 1, 2, 4]⟩,
   ⟨[0, 0, 4, 8, 0, 0], 1, [8, 0, 1, 4, 5]⟩,
   ⟨[0, 0, 2, 8, 0, 2], 1, [8, 6, 0, 1, 4]⟩,
   ⟨[0, 0, 0, 8, 2, 2], 1, [8, 6, 0, 1, 2]⟩,
   ⟨[6, 0, 0, 0, 0, 6], 1, [9, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 0, 0, 6, 6], 1, [9, 0, 1, 2, 3]⟩,
   ⟨[2, 4, 0, 0, 0, 6], 1, [9, 6, 2, 3, 4]⟩,
   ⟨[0, 4, 0, 0, 2, 6], 1, [9, 6, 0, 2, 3]⟩,
   ⟨[3, 0, 3, 0, 0, 6], 1, [9, 7, 1, 3, 4]⟩,
   ⟨[0, 0, 3, 0, 3, 6], 1, [9, 7, 0, 1, 3]⟩,
   ⟨[2, 0, 0, 4, 0, 6], 1, [9, 6, 1, 2, 4]⟩,
   ⟨[0, 0, 0, 4, 2, 6], 1, [9, 6, 0, 1, 2]⟩,
   ⟨[0, 4, 8, 0, 0, 0], 1, [10, 0, 3, 4, 5]⟩,
   ⟨[1, 2, 9, 0, 0, 0], 1, [10, 7, 3, 4, 5]⟩,
   ⟨[1, 0, 9, 2, 0, 0], 1, [10, 7, 1, 4, 5]⟩,
   ⟨[0, 2, 9, 0, 1, 0], 1, [10, 7, 0, 3, 5]⟩,
   ⟨[0, 0, 9, 2, 1, 0], 1, [10, 7, 0, 1, 5]⟩,
   ⟨[0, 0, 8, 4, 0, 0], 1, [10, 0, 1, 4, 5]⟩,
   ⟨[0, 3, 8, 0, 0, 1], 1, [10, 7, 0, 3, 4]⟩,
   ⟨[0, 0, 8, 3, 0, 1], 1, [10, 7, 0, 1, 4]⟩,
   ⟨[0, 4, 2, 0, 0, 6], 1, [11, 9, 6, 0, 3, 4]⟩,
   ⟨[0, 0, 2, 4, 0, 6], 1, [11, 9, 6, 0, 1, 4]⟩,
   ⟨[1, 2, 3, 0, 0, 6], 1, [11, 9, 7, 3, 4]⟩,
   ⟨[1, 0, 3, 2, 0, 6], 1, [11, 9, 7, 1, 4]⟩,
   ⟨[0, 2, 3, 0, 1, 6], 1, [11, 9, 7, 0, 3]⟩,
   ⟨[0, 0, 3, 2, 1, 6], 1, [11, 9, 7, 0, 1]⟩,
   ⟨[0, 3, 4, 0, 0, 5], 1, [11, 7, 0, 3, 4]⟩,
   ⟨[0, 0, 4, 3, 0, 5], 1, [11, 7, 0, 1, 4]⟩]

private def verts12_s10 : List DDVert :=
  [⟨[12, 0, 0, 0, 0, 0], 1, [1, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 12, 0], 1, [0, 1, 2, 3, 5]⟩,
   ⟨[2, 10, 0, 0, 0, 0], 1, [6, 2, 3, 4, 5]⟩,
   ⟨[0, 10, 2, 0, 0, 0], 1, [6, 0, 3, 4, 5]⟩,
   ⟨[0, 10, 0, 0, 2, 0], 1, [6, 0, 2, 3, 5]⟩,
   ⟨[3, 0, 9, 0, 0, 0], 1, [7, 1, 3, 4, 5]⟩,
   ⟨[0, 0, 9, 0, 3, 0], 1, [7, 0, 1, 3, 5]⟩,
   ⟨[4, 0, 0, 8, 0, 0], 1, [8, 1, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 8, 4, 0], 1, [8, 0, 1, 2, 5]⟩,
   ⟨[2, 2, 0, 8, 0, 0], 1, [8, 6, 2, 4, 5]⟩,
   ⟨[0, 2, 2, 8, 0, 0], 1, [8, 6, 0, 4, 5]⟩,
   ⟨[0, 2, 0, 8, 2, 0], 1, [8, 6, 0, 2, 5]⟩,
   ⟨[2, 0, 0, 8, 0, 2], 1, [8, 6, 1, 2, 4]⟩,
   ⟨[0, 0, 4, 8, 0, 0], 1, [8, 0, 1, 4, 5]⟩,
   ⟨[0, 0, 2, 8, 0, 2], 1, [8, 6, 0, 1, 4]⟩,
   ⟨[0, 0, 0, 8, 2, 2], 1, [8, 6, 0, 1, 2]⟩,
   ⟨[3, 0, 3, 0, 0, 6], 1, [9, 7, 1, 3, 4]⟩,
   ⟨[0, 0, 3, 0, 3, 6], 1, [9, 7, 0, 1, 3]⟩,
   ⟨[0, 4, 8, 0, 0, 0], 1, [10, 0, 3, 4, 5]⟩,
   ⟨[1, 2, 9, 0, 0, 0], 1, [10, 7, 3, 4, 5]⟩,
   ⟨[1, 0, 9, 2, 0, 0], 1, [10, 7, 1, 4, 5]⟩,
   ⟨[0, 2, 9, 0, 1, 0], 1, [10, 7, 0, 3, 5]⟩,
   ⟨[0, 0, 9, 2, 1, 0], 1, [10, 7, 0, 1, 5]⟩,
   ⟨[0, 0, 8, 4, 0, 0], 1, [10, 0, 1, 4, 5]⟩,
   ⟨[0, 3, 8, 0, 0, 1], 1, [10, 7, 0, 3, 4]⟩,
   ⟨[0, 0, 8, 3, 0, 1], 1, [10, 7, 0, 1, 4]⟩,
   ⟨[0, 4, 2, 0, 0, 6], 1, [11, 9, 6, 0, 3, 4]⟩,
   ⟨[0, 0, 2, 4, 0, 6], 1, [11, 9, 6, 0, 1, 4]⟩,
   ⟨[1, 2, 3, 0, 0, 6], 1, [11, 9, 7, 3, 4]⟩,
   ⟨[1, 0, 3, 2, 0, 6], 1, [11, 9, 7, 1, 4]⟩,
   ⟨[0, 2, 3, 0, 1, 6], 1, [11, 9, 7, 0, 3]⟩,
   ⟨[0, 0, 3, 2, 1, 6], 1, [11, 9, 7, 0, 1]⟩,
   ⟨[0, 3, 4, 0, 0, 5], 1, [11, 7, 0, 3, 4]⟩,
   ⟨[0, 0, 4, 3, 0, 5], 1, [11, 7, 0, 1, 4]⟩,
   ⟨[2, 0, 0, 4, 0, 6], 1, [12, 9, 6, 1, 2, 4]⟩,
   ⟨[10, 0, 0, 0, 0, 2], 1, [12, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 0, 4, 2, 6], 1, [13, 9, 6, 0, 1, 2]⟩,
   ⟨[0, 0, 0, 0, 10, 2], 1, [13, 0, 1, 2, 3]⟩,
   ⟨[2, 4, 0, 0, 0, 6], 1, [14, 9, 6, 2, 3, 4]⟩,
   ⟨[5, 0, 0, 0, 1, 6], 1, [14, 12, 9, 1, 2, 3]⟩,
   ⟨[4, 0, 2, 0, 0, 6], 1, [14, 12, 9, 1, 3, 4]⟩,
   ⟨[4, 1, 0, 1, 0, 6], 1, [14, 12, 9, 2, 4]⟩,
   ⟨[6, 1, 0, 0, 0, 5], 1, [14, 12, 2, 3, 4]⟩,
   ⟨[0, 4, 0, 0, 2, 6], 1, [15, 9, 6, 0, 2, 3]⟩,
   ⟨[0, 0, 2, 0, 4, 6], 1, [15, 13, 9, 0, 1, 3]⟩,
   ⟨[1, 0, 0, 0, 5, 6], 1, [15, 13, 9, 1, 2, 3]⟩,
   ⟨[0, 1, 0, 1, 4, 6], 1, [15, 13, 9, 0, 2]⟩,
   ⟨[0, 1, 0, 0, 6, 5], 1, [15, 13, 0, 2, 3]⟩]

private lemma ddRun_12_eq : ddRun 6 12 ineqs12 = verts12_s10 := by
  have hs1 : ddRunAux 6 6 (ddInit 6 12) (ineqs12.take 3) = verts12_s3 := by decide
  have hs2 : ddRunAux 6 9 verts12_s3 ((ineqs12.drop 3).take 3) = verts12_s6 := by decide
  have hs3 : ddRunAux 6 12 verts12_s6 (ineqs12.drop 6) = verts12_s10 := by decide
  have hsp1 : ineqs12 = ineqs12.take 3 ++ ineqs12.drop 3 := (List.take_append_drop 3 ineqs12).symm
  have hsp2 : ineqs12.drop 3 = (ineqs12.drop 3).take 3 ++ ineqs12.drop 6 := by
    have h := (List.take_append_drop 3 (ineqs12.drop 3)).symm
    simpa [List.drop_drop, Nat.add_comm] using h
  rw [ddRun_def]
  conv_lhs => rw [hsp1, ddRunAux_append, hs1, hsp2, ddRunAux_append]
  have hidx : 6 + (ineqs12.take 3).length = 9 := by decide
  have hidx2 : 9 + ((ineqs12.drop 3).take 3).length = 12 := by decide
  rw [hidx, hs2, hidx2, hs3]

private lemma verts12_el : ∀ v ∈ verts12, natListToRealVec 6 v ∈ elCycleGenerators 12 := by
  have hr0 : natListToRealVec 6 [12, 0, 0, 0, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] _ (by decide)
  have hr1 : natListToRealVec 6 [10, 0, 0, 0, 0, 2] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 2, 3, 4, 5, 11, 10, 9, 8, 7, 6] _ (by decide)
  have hr2 : natListToRealVec 6 [2, 10, 0, 0, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 3, 5, 7, 9, 11, 10, 8, 6, 4, 2] _ (by decide)
  have hr3 : natListToRealVec 6 [0, 10, 2, 0, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 4, 6, 8, 10, 1, 11, 9, 7, 5, 3] _ (by decide)
  have hr4 : natListToRealVec 6 [3, 0, 9, 0, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 4, 7, 10, 11, 2, 5, 8, 9, 6, 3] _ (by decide)
  have hr5 : natListToRealVec 6 [4, 0, 0, 8, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 5, 9, 10, 2, 6, 7, 11, 3, 4, 8] _ (by decide)
  have hr6 : natListToRealVec 6 [0, 0, 4, 8, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 3, 7, 11, 2, 6, 10, 1, 9, 5, 8, 4] _ (by decide)
  have hr7 : natListToRealVec 6 [0, 4, 8, 0, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 4, 7, 10, 1, 11, 8, 5, 3, 6, 9] _ (by decide)
  have hr8 : natListToRealVec 6 [0, 0, 8, 4, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 3, 6, 9, 1, 10, 7, 11, 2, 5, 8, 4] _ (by decide)
  have hr9 : natListToRealVec 6 [3, 0, 3, 0, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 10, 4, 5, 11, 2, 8, 9, 3, 6] _ (by decide)
  have hr10 : natListToRealVec 6 [0, 3, 8, 0, 0, 1] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 5, 8, 11, 1, 4, 10, 7, 9, 6, 3] _ (by decide)
  have hr11 : natListToRealVec 6 [0, 0, 8, 3, 0, 1] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 11, 8] _ (by decide)
  have hr12 : natListToRealVec 6 [0, 3, 4, 0, 0, 5] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 5, 11, 8, 10, 4, 7, 1, 3, 9, 6] _ (by decide)
  have hr13 : natListToRealVec 6 [0, 0, 4, 3, 0, 5] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 3, 7, 1, 4, 10, 2, 8, 11, 5, 9, 6] _ (by decide)
  have hr14 : natListToRealVec 6 [2, 0, 0, 4, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 11, 5, 9, 3, 2, 8, 4, 10, 6] _ (by decide)
  have hr15 : natListToRealVec 6 [0, 0, 2, 4, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 3, 9, 1, 7, 11, 5, 2, 8, 4, 10, 6] _ (by decide)
  have hr16 : natListToRealVec 6 [2, 4, 0, 0, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 9, 3, 5, 11, 10, 4, 2, 8, 6] _ (by decide)
  have hr17 : natListToRealVec 6 [0, 4, 2, 0, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 8, 10, 4, 7, 1, 11, 5, 3, 9, 6] _ (by decide)
  have hr18 : natListToRealVec 6 [4, 0, 2, 0, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 8, 2, 5, 11, 10, 4, 3, 9, 6] _ (by decide)
  have hr19 : natListToRealVec 6 [2, 0, 0, 8, 0, 2] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 5, 9, 3, 7, 11, 10, 6, 2, 8, 4] _ (by decide)
  have hr20 : natListToRealVec 6 [0, 0, 2, 8, 0, 2] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 3, 7, 11, 5, 9, 1, 10, 6, 2, 8, 4] _ (by decide)
  have hr21 : natListToRealVec 6 [2, 2, 0, 8, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 5, 9, 11, 3, 7, 6, 10, 2, 4, 8] _ (by decide)
  have hr22 : natListToRealVec 6 [0, 2, 2, 8, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 6, 10, 1, 5, 9, 11, 3, 7, 4, 8] _ (by decide)
  have hr23 : natListToRealVec 6 [4, 1, 0, 1, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 8, 2, 3, 9, 11, 5, 4, 10, 6] _ (by decide)
  have hr24 : natListToRealVec 6 [6, 1, 0, 0, 0, 5] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 2, 8, 9, 3, 4, 10, 11, 5, 7, 6] _ (by decide)
  have hr25 : natListToRealVec 6 [1, 0, 0, 0, 5, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11, 6] _ (by decide)
  have hr26 : natListToRealVec 6 [1, 2, 9, 0, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 4, 7, 10, 8, 11, 2, 5, 3, 6, 9] _ (by decide)
  have hr27 : natListToRealVec 6 [1, 0, 9, 2, 0, 0] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 4, 7, 10, 2, 5, 8, 11, 3, 6, 9] _ (by decide)
  have hr28 : natListToRealVec 6 [1, 0, 3, 2, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 10, 4, 8, 2, 5, 11, 3, 9, 6] _ (by decide)
  have hr29 : natListToRealVec 6 [1, 2, 3, 0, 0, 6] ∈ elCycleGenerators 12 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 10, 4, 2, 8, 11, 5, 3, 9, 6] _ (by decide)
  have hc5 : Nat.Coprime 5 12 := by decide
  intro v hv
  simp only [verts12, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr0
  · exact (by decide : unitLengthAction 12 5 [12, 0, 0, 0, 0, 0] = [0, 0, 0, 0, 12, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr0
  · exact hr1
  · exact (by decide : unitLengthAction 12 5 [10, 0, 0, 0, 0, 2] = [0, 0, 0, 0, 10, 2]) ▸
      natList_mem_of_unit (by decide) hc5 hr1
  · exact hr2
  · exact hr3
  · exact (by decide : unitLengthAction 12 5 [2, 10, 0, 0, 0, 0] = [0, 10, 0, 0, 2, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr2
  · exact hr4
  · exact (by decide : unitLengthAction 12 5 [3, 0, 9, 0, 0, 0] = [0, 0, 9, 0, 3, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr4
  · exact hr5
  · exact hr6
  · exact (by decide : unitLengthAction 12 5 [4, 0, 0, 8, 0, 0] = [0, 0, 0, 8, 4, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr5
  · exact hr7
  · exact hr8
  · exact hr9
  · exact (by decide : unitLengthAction 12 5 [3, 0, 3, 0, 0, 6] = [0, 0, 3, 0, 3, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr9
  · exact hr10
  · exact hr11
  · exact hr12
  · exact hr13
  · exact hr14
  · exact hr15
  · exact (by decide : unitLengthAction 12 5 [2, 0, 0, 4, 0, 6] = [0, 0, 0, 4, 2, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr14
  · exact hr16
  · exact (by decide : unitLengthAction 12 5 [2, 4, 0, 0, 0, 6] = [0, 4, 0, 0, 2, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr16
  · exact hr17
  · exact hr18
  · exact (by decide : unitLengthAction 12 5 [4, 0, 2, 0, 0, 6] = [0, 0, 2, 0, 4, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr18
  · exact hr19
  · exact hr20
  · exact (by decide : unitLengthAction 12 5 [2, 0, 0, 8, 0, 2] = [0, 0, 0, 8, 2, 2]) ▸
      natList_mem_of_unit (by decide) hc5 hr19
  · exact hr21
  · exact hr22
  · exact (by decide : unitLengthAction 12 5 [2, 2, 0, 8, 0, 0] = [0, 2, 0, 8, 2, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr21
  · exact hr23
  · exact (by decide : unitLengthAction 12 5 [4, 1, 0, 1, 0, 6] = [0, 1, 0, 1, 4, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr23
  · exact hr24
  · exact hr25
  · exact (by decide : unitLengthAction 12 5 [1, 0, 0, 0, 5, 6] = [5, 0, 0, 0, 1, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr25
  · exact (by decide : unitLengthAction 12 5 [6, 1, 0, 0, 0, 5] = [0, 1, 0, 0, 6, 5]) ▸
      natList_mem_of_unit (by decide) hc5 hr24
  · exact hr26
  · exact (by decide : unitLengthAction 12 5 [1, 2, 9, 0, 0, 0] = [0, 2, 9, 0, 1, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr26
  · exact hr27
  · exact (by decide : unitLengthAction 12 5 [1, 0, 9, 2, 0, 0] = [0, 0, 9, 2, 1, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr27
  · exact hr28
  · exact hr29
  · exact (by decide : unitLengthAction 12 5 [1, 2, 3, 0, 0, 6] = [0, 2, 3, 0, 1, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr29
  · exact (by decide : unitLengthAction 12 5 [1, 0, 3, 2, 0, 6] = [0, 0, 3, 2, 1, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr28

private lemma el12_ineq0 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((2 : ℕ) : ℝ) ≤ ∑ i : Fin (12 / 2), (([1, 0, 1, 0, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 12) (q := 2) (by decide) (by decide) (by decide)
    [1, 0, 1, 0, 1, 0] (by decide)

private lemma el12_ineq1 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((3 : ℕ) : ℝ) ≤ ∑ i : Fin (12 / 2), (([1, 1, 0, 1, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 12) (q := 3) (by decide) (by decide) (by decide)
    [1, 1, 0, 1, 1, 0] (by decide)

private lemma el12_ineq2 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((4 : ℕ) : ℝ) ≤ ∑ i : Fin (12 / 2), (([1, 1, 1, 0, 1, 1] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 12) (q := 4) (by decide) (by decide) (by decide)
    [1, 1, 1, 0, 1, 1] (by decide)

private lemma el12_ineq3 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((6 : ℕ) : ℝ) ≤ ∑ i : Fin (12 / 2), (([1, 1, 1, 1, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 12) (q := 6) (by decide) (by decide) (by decide)
    [1, 1, 1, 1, 1, 0] (by decide)

private lemma el12_ineq4 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((4 : ℕ) : ℝ) ≤
        ∑ i : Fin (12 / 2), (([2, 1, 0, 1, 2, 1] : List ℕ).getD i.val 0 : ℝ) * x i := by
  let L : (Fin (12 / 2) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin (12 / 2), (([2, 1, 0, 1, 2, 1] : List ℕ).getD i.val 0 : ℝ) * x i
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  intro x hx
  rw [edgeLengthPolytope_eq_convexHull] at hx
  have hc := convexHull_min (s := elCycleGenerators 12)
    (t := {z | ((4 : ℕ) : ℝ) ≤ L z}) ?_ (convex_halfSpace_ge L.isLinear _) hx
  · exact hc
  intro y hy
  have hyEL : y ∈ edgeLengthPolytope 12 := elCycleGenerators_subset_edgeLengthPolytope 12 hy
  have hdvd3 := sum_dvd_le_of_mem_edgeLengthPolytope (n := 12) (q := 3) (by decide) (by decide) hyEL
  obtain ⟨m, hm⟩ := even_sum_odd_lengths_of_mem_elCycleGenerators (n := 12) (by decide) hy
  rw [mem_elCycleGenerators_iff] at hy
  obtain ⟨_, p, hp, rfl⟩ := hy
  have hsum : (∑ i : Fin (12 / 2), p.edgeLengthVec i) = 12 := by
    rw [p.sum_edgeLengthVec_eq_length]
    simpa [Fintype.card_fin] using hp.length_eq
  let a0 := p.edgeLengthVec 0
  let a1 := p.edgeLengthVec 1
  let a2 := p.edgeLengthVec 2
  let a3 := p.edgeLengthVec 3
  let a4 := p.edgeLengthVec 4
  let a5 := p.edgeLengthVec 5
  have hsum6 : a0 + a1 + a2 + a3 + a4 + a5 = 12 := by
    dsimp [a0, a1, a2, a3, a4, a5]
    simpa [Fin.sum_univ_six, add_assoc] using hsum
  have hd3_nat : a2 + a5 ≤ 9 := by
    have hflt : (∑ i : Fin (12 / 2) with 3 ∣ i.val + 1, (p.edgeLengthVec i : ℝ)) =
        (a2 : ℝ) + (a5 : ℝ) := by
      have hs : (Finset.univ.filter fun i : Fin 6 ↦ 3 ∣ i.val + 1) = {2, 5} := by decide
      change (∑ i ∈ Finset.univ.filter fun i : Fin 6 ↦ 3 ∣ i.val + 1,
        (p.edgeLengthVec i : ℝ)) = _
      rw [hs, Finset.sum_pair (by decide)]
    rw [hflt] at hdvd3
    exact_mod_cast hdvd3
  have hpar_nat : a0 + a2 + a4 = 2 * m := by
    have hflt : (∑ i : Fin (12 / 2) with (i.val + 1) % 2 = 1, (p.edgeLengthVec i : ℝ)) =
        (a0 : ℝ) + (a2 : ℝ) + (a4 : ℝ) := by
      have hs : (Finset.univ.filter fun i : Fin 6 ↦ (i.val + 1) % 2 = 1) = {0, 2, 4} := by decide
      change (∑ i ∈ Finset.univ.filter fun i : Fin 6 ↦ (i.val + 1) % 2 = 1,
        (p.edgeLengthVec i : ℝ)) = _
      rw [hs, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      ring
    rw [hflt] at hm
    exact_mod_cast hm
  have hgoal_nat : 4 ≤ 2 * a0 + a1 + a3 + 2 * a4 + a5 := by omega
  have hL : L (fun i : Fin (12 / 2) ↦ (p.edgeLengthVec i : ℝ)) =
      ((2 * a0 + a1 + a3 + 2 * a4 + a5 : ℕ) : ℝ) := by
    dsimp [L, a0, a1, a2, a3, a4, a5]
    rw [Fin.sum_univ_six]
    push_cast
    norm_num [List.getD]
  change ((4 : ℕ) : ℝ) ≤ L _
  rw [hL]
  exact_mod_cast hgoal_nat

private lemma el12_ineq5 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((10 : ℕ) : ℝ) ≤
        ∑ i : Fin (12 / 2), (([3, 2, 1, 2, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 12) (by decide) [2, 3, 4, 6]
    [3, 2, 1, 2, 3, 0] 10 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 12 [2, 3, 4, 6] [3, 2, 1, 2, 3, 0] 10 = [] := by decide
  rw [hcol]; intro _ h; cases h

private lemma forb_12_400206 : hasHamCycleShifted 12 [4, 0, 0, 2, 0, 6] = false := by decide
private lemma forb_12_501006 : hasHamCycleShifted 12 [5, 0, 1, 0, 0, 6] = false := by decide
private lemma forb_12_600006 : hasHamCycleShifted 12 [6, 0, 0, 0, 0, 6] = false := by decide
private lemma forb_12_600105 : hasHamCycleShifted 12 [6, 0, 0, 1, 0, 5] = false := by decide
private lemma forb_12_800004 : hasHamCycleShifted 12 [8, 0, 0, 0, 0, 4] = false := by decide
private lemma forb_12_420006 : hasHamCycleShifted 12 [4, 2, 0, 0, 0, 6] = false := by decide

private lemma el12_ineq6 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((10 : ℕ) : ℝ) ≤
        ∑ i : Fin (12 / 2), (([1, 4, 3, 2, 5, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 12) (by decide) [2, 3, 4, 6]
    [1, 4, 3, 2, 5, 0] 10 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 12 [2, 3, 4, 6] [1, 4, 3, 2, 5, 0] 10 =
      [[4, 0, 0, 2, 0, 6], [5, 0, 1, 0, 0, 6], [6, 0, 0, 0, 0, 6],
       [6, 0, 0, 1, 0, 5], [8, 0, 0, 0, 0, 4]] := by decide
  rw [hcol]; intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_400206
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_501006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_600006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_600105
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_800004

private lemma el12_ineq7 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((10 : ℕ) : ℝ) ≤ ∑ i : Fin (12 / 2), (([5, 4, 3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 12) (k := 5) (kInv := 5) (by decide) (by decide) (by decide) (by decide)
    [1, 4, 3, 2, 5, 0] [5, 4, 3, 2, 1, 0] (by decide) 10 el12_ineq6

private lemma el12_ineq8 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((22 : ℕ) : ℝ) ≤
        ∑ i : Fin (12 / 2), (([3, 4, 5, 6, 7, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 12) (by decide) [2, 3, 4, 6]
    [3, 4, 5, 6, 7, 0] 22 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 12 [2, 3, 4, 6] [3, 4, 5, 6, 7, 0] 22 =
      [[4, 2, 0, 0, 0, 6], [5, 0, 1, 0, 0, 6], [6, 0, 0, 0, 0, 6]] := by decide
  rw [hcol]; intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_420006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_501006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_12_600006

private lemma el12_ineq9 :
    ∀ x ∈ edgeLengthPolytope 12,
      ((22 : ℕ) : ℝ) ≤ ∑ i : Fin (12 / 2), (([7, 4, 5, 6, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 12) (k := 5) (kInv := 5) (by decide) (by decide) (by decide) (by decide)
    [3, 4, 5, 6, 7, 0] [7, 4, 5, 6, 3, 0] (by decide) 22 el12_ineq8

private lemma edgeLengthPolytope_12_eq : edgeLengthPolytope 12 = polyOf 6 12 ineqs12 := by
  refine Set.Subset.antisymm (edgeLengthPolytope_subset_polyOf ?_)
    (polyOf_subset_edgeLengthPolytope_of_verts (by decide) (by rw [ddRun_12_eq]; decide) ?_)
  · intro h hh
    simp only [ineqs12, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact el12_ineq0
    · exact el12_ineq1
    · exact el12_ineq2
    · exact el12_ineq3
    · exact el12_ineq4
    · exact el12_ineq5
    · exact el12_ineq6
    · exact el12_ineq7
    · exact el12_ineq8
    · exact el12_ineq9
  · intro v hv
    rw [ddRun_12_eq] at hv
    have hnums : v.nums ∈ verts12 := by
      have hall : verts12_s10.all (fun v ↦ verts12.contains v.nums) = true := by decide
      rw [List.all_eq_true] at hall
      exact List.contains_iff_mem.mp (hall v hv)
    exact verts12_el v.nums hnums

/-- **Appendix A (`n = 12`)** (`main.tex` lines 989–1038):
The extreme points of `EL(12)` are the exact `48` vectors listed in Appendix A. -/
theorem appendixA_vertices_12 :
    (edgeLengthPolytope 12).extremePoints ℝ =
      natListToRealVec 6 '' {x | x ∈
      [[12, 0, 0, 0, 0, 0], [0, 0, 0, 0, 12, 0],
      [10, 0, 0, 0, 0, 2], [0, 0, 0, 0, 10, 2], [2, 10, 0, 0, 0, 0], [0, 10, 2, 0, 0, 0],
      [0, 10, 0, 0, 2, 0], [3, 0, 9, 0, 0, 0], [0, 0, 9, 0, 3, 0], [4, 0, 0, 8, 0, 0],
      [0, 0, 4, 8, 0, 0], [0, 0, 0, 8, 4, 0], [0, 4, 8, 0, 0, 0], [0, 0, 8, 4, 0, 0],
      [3, 0, 3, 0, 0, 6], [0, 0, 3, 0, 3, 6], [0, 3, 8, 0, 0, 1], [0, 0, 8, 3, 0, 1],
      [0, 3, 4, 0, 0, 5], [0, 0, 4, 3, 0, 5], [2, 0, 0, 4, 0, 6], [0, 0, 2, 4, 0, 6],
      [0, 0, 0, 4, 2, 6], [2, 4, 0, 0, 0, 6], [0, 4, 0, 0, 2, 6], [0, 4, 2, 0, 0, 6],
      [4, 0, 2, 0, 0, 6], [0, 0, 2, 0, 4, 6], [2, 0, 0, 8, 0, 2], [0, 0, 2, 8, 0, 2],
      [0, 0, 0, 8, 2, 2], [2, 2, 0, 8, 0, 0], [0, 2, 2, 8, 0, 0], [0, 2, 0, 8, 2, 0],
      [4, 1, 0, 1, 0, 6], [0, 1, 0, 1, 4, 6], [6, 1, 0, 0, 0, 5], [1, 0, 0, 0, 5, 6],
      [5, 0, 0, 0, 1, 6], [0, 1, 0, 0, 6, 5], [1, 2, 9, 0, 0, 0], [0, 2, 9, 0, 1, 0],
      [1, 0, 9, 2, 0, 0], [0, 0, 9, 2, 1, 0], [1, 0, 3, 2, 0, 6], [1, 2, 3, 0, 0, 6],
      [0, 2, 3, 0, 1, 6], [0, 0, 3, 2, 1, 6]]} := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 12) (by decide) (by decide) ineqs12
    edgeLengthPolytope_12_eq (by rw [ddRun_12_eq]; decide) (by rw [ddRun_12_eq]; decide)
    (by rw [ddRun_12_eq]; decide) (by rw [ddRun_12_eq]; decide)
  exact extremePoints_eq_image_of_dd ineqs12 verts12 h.1
    (by rw [ddRun_12_eq]; decide) (by rw [ddRun_12_eq]; decide)

/-- **Table 1 (`n = 12`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 491):
`EL(12)` has `48` vertices and `16` facets. -/
theorem edgeLengthPolytope_12_counts :
    ((edgeLengthPolytope 12).extremePoints ℝ).ncard = 48 ∧
      {F : Set (Fin (12 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 12) F}.ncard = 16 := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 12) (by decide) (by decide) ineqs12
    edgeLengthPolytope_12_eq (by rw [ddRun_12_eq]; decide) (by rw [ddRun_12_eq]; decide)
    (by rw [ddRun_12_eq]; decide) (by rw [ddRun_12_eq]; decide)
  exact ⟨h.2.1.trans (by rw [ddRun_12_eq]; decide), h.2.2.trans (by decide)⟩

end EL12

end Papers.arxiv_2506_10758
