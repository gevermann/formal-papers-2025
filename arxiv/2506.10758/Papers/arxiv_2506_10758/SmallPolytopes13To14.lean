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
# Small `EL(n)` Polytopes for `n ∈ {13, 14}`

This module formalizes the complete vertex sets, vertex counts, and facet counts of `EL(13)`
and `EL(14)` (`Table 1` and Appendix `sec:app`) from Samuel C. Gutekunst, *"Circulant TSP:
Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`),
proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2506.10758v1`):
* Section 3.1 Table 1 (`\label{tab:PolyCounts}`, lines 492–493): `edgeLengthPolytope_13_counts`,
  `edgeLengthPolytope_14_counts`.
* Appendix `\label{sec:app}` (lines 1040–1101): `appendixA_vertices_13`, `appendixA_vertices_14`.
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

private lemma fin_val_nsmul_val {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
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
        show n • y = 0 from Fin.ext (by simp [fin_val_nsmul_val])] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hkm : (k * kInv) • (⟨i.val + 1, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ ∨
        (k * kInv) • (⟨i.val + 1, by omega⟩ : Fin n) = -(⟨i.val + 1, by omega⟩ : Fin n) := by
      have hmod_smul : (k * kInv) • (⟨i.val + 1, by omega⟩ : Fin n) =
          ((k * kInv) % n) • (⟨i.val + 1, by omega⟩ : Fin n) :=
        Fin.ext (by simp [fin_val_nsmul_val, Nat.mul_mod])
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

section EL13

/-- **Appendix A (`n = 13`)** (`main.tex` lines 1040–1046):
`EL(13)` has the `6` extreme points `(13,0,0,0,0,0), ..., (0,0,0,0,0,13)`. -/
theorem appendixA_vertices_13 :
    (edgeLengthPolytope 13).extremePoints ℝ =
      natListToRealVec 6 '' {x | x ∈ [[13, 0, 0, 0, 0, 0], [0, 13, 0, 0, 0, 0],
        [0, 0, 13, 0, 0, 0], [0, 0, 0, 13, 0, 0], [0, 0, 0, 0, 13, 0],
        [0, 0, 0, 0, 0, 13]]} := by
  rw [extremePoints_edgeLengthPolytope_of_prime (by decide) (by decide)]
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨[13, 0, 0, 0, 0, 0], Or.inl rfl, ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 13, 0, 0, 0, 0], Or.inr (Or.inl rfl), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 13, 0, 0, 0], Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 0, 13, 0, 0], Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 0, 0, 13, 0], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨[0, 0, 0, 0, 0, 13], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]
    · refine ⟨5, ?_⟩; ext j; fin_cases j <;> simp [natListToRealVec_apply]

/-- **Table 1 (`n = 13`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 492):
`EL(13)` has `6` vertices and `6` facets. -/
theorem edgeLengthPolytope_13_counts :
    ((edgeLengthPolytope 13).extremePoints ℝ).ncard = 6 ∧
      {F : Set (Fin (13 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 13) F}.ncard = 6 :=
  ⟨ncard_extremePoints_edgeLengthPolytope_of_prime (by decide) (by decide),
    ncard_facets_edgeLengthPolytope_of_prime (by decide) (by decide)⟩

end EL13

section EL14
private def ineqs14 : List DDHalfspace :=
  [⟨[1, 0, 1, 0, 1, 0, 1], 2⟩, ⟨[1, 1, 1, 1, 1, 1, 0], 7⟩, ⟨[2, 1, 2, 1, 2, 1, 0], 8⟩,
   ⟨[2, 1, 2, 3, 4, 3, 0], 10⟩, ⟨[4, 3, 2, 3, 2, 1, 0], 10⟩, ⟨[2, 3, 4, 1, 2, 3, 0], 10⟩,
   ⟨[2, 3, 6, 1, 4, 5, 0], 12⟩, ⟨[4, 1, 2, 5, 6, 3, 0], 12⟩, ⟨[6, 5, 4, 3, 2, 1, 0], 12⟩,
   ⟨[3, 2, 4, 3, 5, 4, 0], 17⟩, ⟨[5, 3, 3, 4, 4, 2, 0], 17⟩, ⟨[4, 4, 5, 2, 3, 3, 0], 17⟩]

private def verts14 : List (List ℕ) :=
  [[14, 0, 0, 0, 0, 0, 0], [2, 12, 0, 0, 0, 0, 0], [1, 8, 0, 0, 0, 0, 5],
   [2, 0, 0, 12, 0, 0, 0], [2, 0, 0, 0, 0, 12, 0], [1, 0, 0, 0, 0, 6, 7],
   [2, 0, 0, 4, 1, 0, 7], [1, 0, 0, 5, 0, 1, 7], [5, 0, 0, 2, 0, 0, 7],
   [1, 2, 0, 4, 0, 0, 7], [1, 4, 2, 0, 0, 0, 7], [1, 5, 0, 0, 0, 1, 7],
   [1, 4, 0, 2, 0, 0, 7], [3, 4, 0, 0, 0, 0, 7], [7, 0, 0, 0, 0, 0, 7],
   [0, 12, 2, 0, 0, 0, 0], [0, 12, 0, 0, 2, 0, 0], [0, 12, 0, 0, 0, 0, 2],
   [0, 2, 0, 6, 0, 0, 6], [0, 6, 0, 0, 0, 2, 6], [0, 7, 0, 1, 0, 0, 6],
   [0, 1, 0, 0, 0, 7, 6], [0, 1, 0, 0, 1, 5, 7], [0, 2, 1, 0, 0, 4, 7],
   [0, 4, 1, 0, 0, 2, 7], [0, 6, 0, 0, 1, 0, 7], [0, 1, 0, 5, 1, 0, 7],
   [0, 5, 1, 1, 0, 0, 7], [0, 2, 5, 0, 0, 0, 7], [0, 0, 14, 0, 0, 0, 0],
   [0, 0, 2, 12, 0, 0, 0], [0, 0, 2, 0, 0, 12, 0], [0, 0, 1, 0, 0, 8, 5],
   [0, 0, 1, 0, 2, 4, 7], [0, 0, 1, 1, 0, 5, 7], [0, 0, 3, 0, 0, 4, 7],
   [0, 0, 1, 6, 0, 0, 7], [0, 0, 7, 0, 0, 0, 7], [0, 0, 0, 8, 1, 0, 5],
   [0, 0, 0, 7, 0, 1, 6], [0, 0, 0, 2, 0, 6, 6], [0, 0, 0, 12, 0, 0, 2],
   [0, 0, 0, 12, 2, 0, 0], [0, 0, 0, 2, 1, 4, 7], [0, 0, 0, 4, 1, 2, 7],
   [0, 0, 0, 4, 3, 0, 7], [0, 0, 0, 0, 14, 0, 0], [0, 0, 0, 0, 2, 12, 0],
   [0, 0, 0, 0, 5, 2, 7], [0, 0, 0, 0, 7, 0, 7], [0, 0, 0, 0, 0, 12, 2]]

private def verts14_s4 : List DDVert :=
  [⟨[14, 0, 0, 0, 0, 0, 0], 1, [1, 2, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 14, 0, 0, 0, 0], 1, [0, 1, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 0, 0, 14, 0, 0], 1, [0, 1, 2, 3, 5, 6]⟩,
   ⟨[2, 12, 0, 0, 0, 0, 0], 1, [7, 2, 3, 4, 5, 6]⟩,
   ⟨[2, 0, 0, 12, 0, 0, 0], 1, [7, 1, 2, 4, 5, 6]⟩,
   ⟨[2, 0, 0, 0, 0, 12, 0], 1, [7, 1, 2, 3, 4, 6]⟩,
   ⟨[0, 12, 2, 0, 0, 0, 0], 1, [7, 0, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 2, 12, 0, 0, 0], 1, [7, 0, 1, 4, 5, 6]⟩,
   ⟨[0, 0, 2, 0, 0, 12, 0], 1, [7, 0, 1, 3, 4, 6]⟩,
   ⟨[0, 12, 0, 0, 2, 0, 0], 1, [7, 0, 2, 3, 5, 6]⟩,
   ⟨[0, 0, 0, 12, 2, 0, 0], 1, [7, 0, 1, 2, 5, 6]⟩,
   ⟨[0, 0, 0, 0, 2, 12, 0], 1, [7, 0, 1, 2, 3, 6]⟩,
   ⟨[0, 12, 0, 0, 0, 0, 2], 1, [7, 0, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 12, 0, 0, 2], 1, [7, 0, 1, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 0, 12, 2], 1, [7, 0, 1, 2, 3, 4]⟩,
   ⟨[7, 0, 0, 0, 0, 0, 7], 1, [8, 1, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 7, 0, 0, 0, 7], 1, [8, 0, 1, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 7, 0, 7], 1, [8, 0, 1, 2, 3, 5]⟩,
   ⟨[0, 0, 0, 8, 0, 0, 6], 1, [9, 0, 1, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 0, 8, 6], 1, [9, 0, 1, 2, 3, 4]⟩,
   ⟨[1, 0, 0, 6, 0, 0, 7], 1, [9, 8, 1, 2, 4, 5]⟩,
   ⟨[1, 0, 0, 0, 0, 6, 7], 1, [9, 8, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 1, 6, 0, 0, 7], 1, [9, 8, 0, 1, 4, 5]⟩,
   ⟨[0, 0, 1, 0, 0, 6, 7], 1, [9, 8, 0, 1, 3, 4]⟩,
   ⟨[0, 0, 0, 6, 1, 0, 7], 1, [9, 8, 0, 1, 2, 5]⟩,
   ⟨[0, 0, 0, 0, 1, 6, 7], 1, [9, 8, 0, 1, 2, 3]⟩,
   ⟨[0, 6, 0, 0, 1, 0, 7], 1, [10, 9, 8, 0, 2, 3, 5]⟩,
   ⟨[0, 10, 0, 0, 0, 0, 4], 1, [10, 0, 2, 3, 4, 5]⟩,
   ⟨[3, 4, 0, 0, 0, 0, 7], 1, [10, 8, 2, 3, 4, 5]⟩,
   ⟨[0, 4, 3, 0, 0, 0, 7], 1, [10, 8, 0, 3, 4, 5]⟩,
   ⟨[0, 7, 0, 1, 0, 0, 6], 1, [10, 9, 0, 2, 4, 5]⟩,
   ⟨[0, 7, 0, 0, 0, 1, 6], 1, [10, 9, 0, 2, 3, 4]⟩,
   ⟨[1, 5, 0, 1, 0, 0, 7], 1, [10, 9, 8, 2, 4, 5]⟩,
   ⟨[1, 5, 0, 0, 0, 1, 7], 1, [10, 9, 8, 2, 3, 4]⟩,
   ⟨[0, 5, 1, 1, 0, 0, 7], 1, [10, 9, 8, 0, 4, 5]⟩,
   ⟨[0, 5, 1, 0, 0, 1, 7], 1, [10, 9, 8, 0, 3, 4]⟩]

private def verts14_s8 : List DDVert :=
  [⟨[14, 0, 0, 0, 0, 0, 0], 1, [1, 2, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 14, 0, 0, 0, 0], 1, [0, 1, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 0, 0, 14, 0, 0], 1, [0, 1, 2, 3, 5, 6]⟩,
   ⟨[2, 12, 0, 0, 0, 0, 0], 1, [7, 2, 3, 4, 5, 6]⟩,
   ⟨[2, 0, 0, 12, 0, 0, 0], 1, [7, 1, 2, 4, 5, 6]⟩,
   ⟨[2, 0, 0, 0, 0, 12, 0], 1, [7, 1, 2, 3, 4, 6]⟩,
   ⟨[0, 12, 2, 0, 0, 0, 0], 1, [7, 0, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 2, 12, 0, 0, 0], 1, [7, 0, 1, 4, 5, 6]⟩,
   ⟨[0, 0, 2, 0, 0, 12, 0], 1, [7, 0, 1, 3, 4, 6]⟩,
   ⟨[0, 12, 0, 0, 2, 0, 0], 1, [7, 0, 2, 3, 5, 6]⟩,
   ⟨[0, 0, 0, 12, 2, 0, 0], 1, [7, 0, 1, 2, 5, 6]⟩,
   ⟨[0, 0, 0, 0, 2, 12, 0], 1, [7, 0, 1, 2, 3, 6]⟩,
   ⟨[0, 0, 0, 0, 0, 12, 2], 1, [7, 0, 1, 2, 3, 4]⟩,
   ⟨[7, 0, 0, 0, 0, 0, 7], 1, [8, 1, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 7, 0, 0, 0, 7], 1, [8, 0, 1, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 7, 0, 7], 1, [8, 0, 1, 2, 3, 5]⟩,
   ⟨[3, 4, 0, 0, 0, 0, 7], 1, [10, 8, 2, 3, 4, 5]⟩,
   ⟨[1, 5, 0, 1, 0, 0, 7], 1, [10, 9, 8, 2, 4, 5]⟩,
   ⟨[1, 0, 0, 0, 0, 6, 7], 1, [11, 9, 8, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 0, 0, 0, 10, 4], 1, [11, 0, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 3, 0, 0, 4, 7], 1, [11, 8, 0, 1, 3, 4]⟩,
   ⟨[0, 0, 0, 0, 3, 4, 7], 1, [11, 8, 0, 1, 2, 3]⟩,
   ⟨[0, 0, 0, 1, 0, 7, 6], 1, [11, 9, 0, 1, 2, 4]⟩,
   ⟨[0, 0, 1, 1, 0, 5, 7], 1, [11, 9, 8, 0, 1, 4]⟩,
   ⟨[0, 0, 0, 1, 1, 5, 7], 1, [11, 9, 8, 0, 1, 2]⟩,
   ⟨[0, 1, 0, 0, 1, 5, 7], 1, [11, 9, 8, 0, 2, 3]⟩,
   ⟨[0, 1, 0, 0, 0, 7, 6], 1, [11, 9, 0, 2, 3, 4]⟩,
   ⟨[0, 1, 1, 0, 0, 5, 7], 1, [11, 9, 8, 0, 3, 4]⟩,
   ⟨[0, 0, 0, 4, 3, 0, 7], 1, [12, 8, 0, 1, 2, 5]⟩,
   ⟨[0, 0, 0, 5, 1, 1, 7], 1, [12, 9, 8, 0, 1, 2]⟩,
   ⟨[0, 0, 0, 12, 0, 0, 2], 1, [13, 7, 0, 1, 2, 4, 5]⟩,
   ⟨[0, 0, 1, 6, 0, 0, 7], 1, [13, 12, 9, 8, 0, 1, 4, 5]⟩,
   ⟨[0, 1, 0, 5, 1, 0, 7], 1, [13, 12, 9, 8, 0, 2, 5]⟩,
   ⟨[1, 0, 0, 5, 0, 1, 7], 1, [13, 12, 9, 8, 1, 2, 4]⟩,
   ⟨[0, 0, 0, 7, 0, 1, 6], 1, [13, 12, 9, 0, 1, 2, 4]⟩,
   ⟨[5, 0, 0, 2, 0, 0, 7], 1, [13, 8, 1, 2, 4, 5]⟩,
   ⟨[0, 2, 0, 6, 0, 0, 6], 1, [13, 9, 0, 2, 4, 5]⟩,
   ⟨[1, 2, 0, 4, 0, 0, 7], 1, [13, 9, 8, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 8, 1, 0, 5], 1, [13, 12, 0, 1, 2, 5]⟩,
   ⟨[2, 0, 0, 4, 1, 0, 7], 1, [13, 12, 8, 1, 2, 5]⟩,
   ⟨[0, 12, 0, 0, 0, 0, 2], 1, [14, 7, 0, 2, 3, 4, 5]⟩,
   ⟨[0, 6, 0, 0, 1, 0, 7], 1, [14, 10, 9, 8, 0, 2, 3, 5]⟩,
   ⟨[0, 7, 0, 1, 0, 0, 6], 1, [14, 10, 9, 0, 2, 4, 5]⟩,
   ⟨[1, 5, 0, 0, 0, 1, 7], 1, [14, 10, 9, 8, 2, 3, 4]⟩,
   ⟨[0, 5, 1, 1, 0, 0, 7], 1, [14, 10, 9, 8, 0, 4, 5]⟩,
   ⟨[0, 2, 5, 0, 0, 0, 7], 1, [14, 8, 0, 3, 4, 5]⟩,
   ⟨[1, 8, 0, 0, 0, 0, 5], 1, [14, 10, 2, 3, 4, 5]⟩,
   ⟨[1, 4, 2, 0, 0, 0, 7], 1, [14, 10, 8, 3, 4, 5]⟩,
   ⟨[0, 6, 0, 0, 0, 2, 6], 1, [14, 9, 0, 2, 3, 4]⟩,
   ⟨[0, 4, 1, 0, 0, 2, 7], 1, [14, 9, 8, 0, 3, 4]⟩]

private def verts14_s12 : List DDVert :=
  [⟨[14, 0, 0, 0, 0, 0, 0], 1, [1, 2, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 14, 0, 0, 0, 0], 1, [0, 1, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 0, 0, 14, 0, 0], 1, [0, 1, 2, 3, 5, 6]⟩,
   ⟨[2, 12, 0, 0, 0, 0, 0], 1, [7, 2, 3, 4, 5, 6]⟩,
   ⟨[2, 0, 0, 12, 0, 0, 0], 1, [7, 1, 2, 4, 5, 6]⟩,
   ⟨[2, 0, 0, 0, 0, 12, 0], 1, [7, 1, 2, 3, 4, 6]⟩,
   ⟨[0, 12, 2, 0, 0, 0, 0], 1, [7, 0, 3, 4, 5, 6]⟩,
   ⟨[0, 0, 2, 12, 0, 0, 0], 1, [7, 0, 1, 4, 5, 6]⟩,
   ⟨[0, 0, 2, 0, 0, 12, 0], 1, [7, 0, 1, 3, 4, 6]⟩,
   ⟨[0, 12, 0, 0, 2, 0, 0], 1, [7, 0, 2, 3, 5, 6]⟩,
   ⟨[0, 0, 0, 12, 2, 0, 0], 1, [7, 0, 1, 2, 5, 6]⟩,
   ⟨[0, 0, 0, 0, 2, 12, 0], 1, [7, 0, 1, 2, 3, 6]⟩,
   ⟨[7, 0, 0, 0, 0, 0, 7], 1, [8, 1, 2, 3, 4, 5]⟩,
   ⟨[0, 0, 7, 0, 0, 0, 7], 1, [8, 0, 1, 3, 4, 5]⟩,
   ⟨[0, 0, 0, 0, 7, 0, 7], 1, [8, 0, 1, 2, 3, 5]⟩,
   ⟨[0, 0, 0, 12, 0, 0, 2], 1, [13, 7, 0, 1, 2, 4, 5]⟩,
   ⟨[5, 0, 0, 2, 0, 0, 7], 1, [13, 8, 1, 2, 4, 5]⟩,
   ⟨[0, 2, 0, 6, 0, 0, 6], 1, [13, 9, 0, 2, 4, 5]⟩,
   ⟨[1, 2, 0, 4, 0, 0, 7], 1, [13, 9, 8, 2, 4, 5]⟩,
   ⟨[0, 0, 0, 8, 1, 0, 5], 1, [13, 12, 0, 1, 2, 5]⟩,
   ⟨[2, 0, 0, 4, 1, 0, 7], 1, [13, 12, 8, 1, 2, 5]⟩,
   ⟨[0, 12, 0, 0, 0, 0, 2], 1, [14, 7, 0, 2, 3, 4, 5]⟩,
   ⟨[0, 2, 5, 0, 0, 0, 7], 1, [14, 8, 0, 3, 4, 5]⟩,
   ⟨[1, 8, 0, 0, 0, 0, 5], 1, [14, 10, 2, 3, 4, 5]⟩,
   ⟨[1, 4, 2, 0, 0, 0, 7], 1, [14, 10, 8, 3, 4, 5]⟩,
   ⟨[0, 6, 0, 0, 0, 2, 6], 1, [14, 9, 0, 2, 3, 4]⟩,
   ⟨[0, 4, 1, 0, 0, 2, 7], 1, [14, 9, 8, 0, 3, 4]⟩,
   ⟨[0, 0, 0, 0, 0, 12, 2], 1, [15, 7, 0, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 0, 0, 5, 2, 7], 1, [15, 8, 0, 1, 2, 3]⟩,
   ⟨[0, 0, 1, 0, 0, 8, 5], 1, [15, 11, 0, 1, 3, 4]⟩,
   ⟨[0, 0, 1, 0, 2, 4, 7], 1, [15, 11, 8, 0, 1, 3]⟩,
   ⟨[0, 0, 0, 2, 1, 4, 7], 1, [15, 9, 8, 0, 1, 2]⟩,
   ⟨[0, 0, 0, 2, 0, 6, 6], 1, [15, 9, 0, 1, 2, 4]⟩,
   ⟨[3, 4, 0, 0, 0, 0, 7], 1, [16, 10, 8, 2, 3, 4, 5]⟩,
   ⟨[0, 6, 0, 0, 1, 0, 7], 1, [16, 14, 10, 9, 8, 0, 2, 3, 5]⟩,
   ⟨[0, 7, 0, 1, 0, 0, 6], 1, [16, 14, 10, 9, 0, 2, 4, 5]⟩,
   ⟨[1, 5, 0, 0, 0, 1, 7], 1, [16, 14, 10, 9, 8, 2, 3, 4]⟩,
   ⟨[0, 5, 1, 1, 0, 0, 7], 1, [16, 14, 10, 9, 8, 0, 4, 5]⟩,
   ⟨[1, 4, 0, 2, 0, 0, 7], 1, [16, 9, 8, 2, 4, 5]⟩,
   ⟨[0, 0, 3, 0, 0, 4, 7], 1, [17, 11, 8, 0, 1, 3, 4]⟩,
   ⟨[1, 0, 0, 0, 0, 6, 7], 1, [17, 15, 11, 9, 8, 1, 2, 3, 4]⟩,
   ⟨[0, 0, 1, 1, 0, 5, 7], 1, [17, 15, 11, 9, 8, 0, 1, 4]⟩,
   ⟨[0, 1, 0, 0, 1, 5, 7], 1, [17, 15, 11, 9, 8, 0, 2, 3]⟩,
   ⟨[0, 1, 0, 0, 0, 7, 6], 1, [17, 15, 11, 9, 0, 2, 3, 4]⟩,
   ⟨[0, 2, 1, 0, 0, 4, 7], 1, [17, 9, 8, 0, 3, 4]⟩,
   ⟨[0, 0, 0, 4, 3, 0, 7], 1, [18, 12, 8, 0, 1, 2, 5]⟩,
   ⟨[0, 0, 1, 6, 0, 0, 7], 1, [18, 13, 12, 9, 8, 0, 1, 4, 5]⟩,
   ⟨[0, 1, 0, 5, 1, 0, 7], 1, [18, 13, 12, 9, 8, 0, 2, 5]⟩,
   ⟨[1, 0, 0, 5, 0, 1, 7], 1, [18, 13, 12, 9, 8, 1, 2, 4]⟩,
   ⟨[0, 0, 0, 7, 0, 1, 6], 1, [18, 13, 12, 9, 0, 1, 2, 4]⟩,
   ⟨[0, 0, 0, 4, 1, 2, 7], 1, [18, 9, 8, 0, 1, 2]⟩]

private lemma ddRun_14_eq : ddRun 7 14 ineqs14 = verts14_s12 := by
  have hs1 : ddRunAux 7 7 (ddInit 7 14) (ineqs14.take 4) = verts14_s4 := by decide
  have hs2 : ddRunAux 7 11 verts14_s4 ((ineqs14.drop 4).take 4) = verts14_s8 := by decide
  have hs3 : ddRunAux 7 15 verts14_s8 (ineqs14.drop 8) = verts14_s12 := by decide
  have hsp1 : ineqs14 = ineqs14.take 4 ++ ineqs14.drop 4 := (List.take_append_drop 4 ineqs14).symm
  have hsp2 : ineqs14.drop 4 = (ineqs14.drop 4).take 4 ++ ineqs14.drop 8 := by
    have h := (List.take_append_drop 4 (ineqs14.drop 4)).symm
    simpa [List.drop_drop] using h
  rw [ddRun_def]
  conv_lhs => rw [hsp1, ddRunAux_append, hs1, hsp2, ddRunAux_append]
  have hidx : 7 + (ineqs14.take 4).length = 11 := by decide
  have hidx2 : 11 + ((ineqs14.drop 4).take 4).length = 15 := by decide
  rw [hidx, hs2, hidx2, hs3]

private lemma verts14_el : ∀ v ∈ verts14, natListToRealVec 7 v ∈ elCycleGenerators 14 := by
  have hr0 : natListToRealVec 7 [14, 0, 0, 0, 0, 0, 0] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] _ (by decide)
  have hr1 : natListToRealVec 7 [2, 12, 0, 0, 0, 0, 0] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 3, 5, 7, 9, 11, 13, 12, 10, 8, 6, 4, 2] _ (by decide)
  have hr2 : natListToRealVec 7 [1, 8, 0, 0, 0, 0, 5] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 3, 5, 12, 10, 8, 6, 13, 11, 4, 2, 9, 7] _ (by decide)
  have hr3 : natListToRealVec 7 [2, 0, 0, 12, 0, 0, 0] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 5, 9, 13, 3, 7, 11, 10, 6, 2, 12, 8, 4] _ (by decide)
  have hr4 : natListToRealVec 7 [2, 0, 0, 0, 0, 12, 0] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 7, 13, 5, 11, 3, 9, 8, 2, 10, 4, 12, 6] _ (by decide)
  have hr5 : natListToRealVec 7 [1, 0, 0, 0, 0, 6, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 2, 9, 3, 10, 4, 11, 5, 12, 6, 13, 7] _ (by decide)
  have hr6 : natListToRealVec 7 [2, 0, 0, 4, 1, 0, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 3, 10, 6, 13, 9, 2, 12, 5, 4, 11, 7] _ (by decide)
  have hr7 : natListToRealVec 7 [1, 0, 0, 5, 0, 1, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 4, 11, 5, 12, 2, 9, 13, 6, 10, 3, 7] _ (by decide)
  have hr8 : natListToRealVec 7 [5, 0, 0, 2, 0, 0, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 4, 11, 10, 3, 2, 9, 5, 12, 13, 6, 7] _ (by decide)
  have hr9 : natListToRealVec 7 [1, 2, 0, 4, 0, 0, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 4, 11, 13, 6, 2, 9, 5, 12, 10, 3, 7] _ (by decide)
  have hr10 : natListToRealVec 7 [1, 5, 0, 0, 0, 1, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 6, 13, 11, 4, 2, 9, 3, 10, 12, 5, 7] _ (by decide)
  have hr11 : natListToRealVec 7 [1, 4, 0, 2, 0, 0, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 6, 13, 11, 4, 2, 9, 5, 12, 10, 3, 7] _ (by decide)
  have hr12 : natListToRealVec 7 [3, 4, 0, 0, 0, 0, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 6, 13, 11, 4, 5, 12, 10, 3, 2, 9, 7] _ (by decide)
  have hr13 : natListToRealVec 7 [7, 0, 0, 0, 0, 0, 7] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7] _ (by decide)
  have hr14 : natListToRealVec 7 [0, 12, 0, 0, 0, 0, 2] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 4, 6, 8, 1, 13, 11, 9, 7, 5, 3, 10, 12] _ (by decide)
  have hr15 : natListToRealVec 7 [0, 2, 0, 6, 0, 0, 6] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 4, 11, 1, 8, 12, 5, 9, 13, 6, 10, 3, 7] _ (by decide)
  have hr16 : natListToRealVec 7 [0, 7, 0, 1, 0, 0, 6] ∈ elCycleGenerators 14 :=
    mem_elCycleGenerators_of_checkTourList (by decide)
      [0, 2, 4, 11, 9, 13, 6, 8, 1, 3, 10, 12, 5, 7] _ (by decide)
  have hc3 : Nat.Coprime 3 14 := by decide
  have hc5 : Nat.Coprime 5 14 := by decide
  intro v hv
  simp only [verts14, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr0
  · exact hr1
  · exact hr2
  · exact hr3
  · exact hr4
  · exact hr5
  · exact hr6
  · exact hr7
  · exact hr8
  · exact hr9
  · exact (by decide : unitLengthAction 14 3 [2, 0, 0, 4, 1, 0, 7] = [1, 4, 2, 0, 0, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr6
  · exact hr10
  · exact hr11
  · exact hr12
  · exact hr13
  · exact (by decide : unitLengthAction 14 3 [2, 0, 0, 12, 0, 0, 0] = [0, 12, 2, 0, 0, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr3
  · exact (by decide : unitLengthAction 14 5 [2, 0, 0, 0, 0, 12, 0] = [0, 12, 0, 0, 2, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr4
  · exact hr14
  · exact hr15
  · exact (by decide : unitLengthAction 14 3 [0, 2, 0, 6, 0, 0, 6] = [0, 6, 0, 0, 0, 2, 6]) ▸
      natList_mem_of_unit (by decide) hc3 hr15
  · exact hr16
  · exact (by decide : unitLengthAction 14 3 [0, 7, 0, 1, 0, 0, 6] = [0, 1, 0, 0, 0, 7, 6]) ▸
      natList_mem_of_unit (by decide) hc3 hr16
  · exact (by decide : unitLengthAction 14 5 [1, 0, 0, 5, 0, 1, 7] = [0, 1, 0, 0, 1, 5, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr7
  · exact (by decide : unitLengthAction 14 3 [1, 4, 0, 2, 0, 0, 7] = [0, 2, 1, 0, 0, 4, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr11
  · exact (by decide : unitLengthAction 14 3 [1, 2, 0, 4, 0, 0, 7] = [0, 4, 1, 0, 0, 2, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr9
  · exact (by decide : unitLengthAction 14 5 [1, 0, 0, 0, 0, 6, 7] = [0, 6, 0, 0, 1, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr5
  · exact (by decide : unitLengthAction 14 5 [1, 5, 0, 0, 0, 1, 7] = [0, 1, 0, 5, 1, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr10
  · exact (by decide : unitLengthAction 14 3 [1, 0, 0, 5, 0, 1, 7] = [0, 5, 1, 1, 0, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr7
  · exact (by decide : unitLengthAction 14 3 [5, 0, 0, 2, 0, 0, 7] = [0, 2, 5, 0, 0, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr8
  · exact (by decide : unitLengthAction 14 3 [14, 0, 0, 0, 0, 0, 0] = [0, 0, 14, 0, 0, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr0
  · exact (by decide : unitLengthAction 14 3 [2, 0, 0, 0, 0, 12, 0] = [0, 0, 2, 12, 0, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr4
  · exact (by decide : unitLengthAction 14 3 [2, 12, 0, 0, 0, 0, 0] = [0, 0, 2, 0, 0, 12, 0]) ▸
      natList_mem_of_unit (by decide) hc3 hr1
  · exact (by decide : unitLengthAction 14 3 [1, 8, 0, 0, 0, 0, 5] = [0, 0, 1, 0, 0, 8, 5]) ▸
      natList_mem_of_unit (by decide) hc3 hr2
  · exact (by decide : unitLengthAction 14 5 [2, 0, 0, 4, 1, 0, 7] = [0, 0, 1, 0, 2, 4, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr6
  · exact (by decide : unitLengthAction 14 3 [1, 5, 0, 0, 0, 1, 7] = [0, 0, 1, 1, 0, 5, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr10
  · exact (by decide : unitLengthAction 14 3 [3, 4, 0, 0, 0, 0, 7] = [0, 0, 3, 0, 0, 4, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr12
  · exact (by decide : unitLengthAction 14 3 [1, 0, 0, 0, 0, 6, 7] = [0, 0, 1, 6, 0, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr5
  · exact (by decide : unitLengthAction 14 3 [7, 0, 0, 0, 0, 0, 7] = [0, 0, 7, 0, 0, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc3 hr13
  · exact (by decide : unitLengthAction 14 5 [1, 8, 0, 0, 0, 0, 5] = [0, 0, 0, 8, 1, 0, 5]) ▸
      natList_mem_of_unit (by decide) hc5 hr2
  · exact (by decide : unitLengthAction 14 5 [0, 7, 0, 1, 0, 0, 6] = [0, 0, 0, 7, 0, 1, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr16
  · exact (by decide : unitLengthAction 14 5 [0, 2, 0, 6, 0, 0, 6] = [0, 0, 0, 2, 0, 6, 6]) ▸
      natList_mem_of_unit (by decide) hc5 hr15
  · exact (by decide : unitLengthAction 14 5 [0, 12, 0, 0, 0, 0, 2] = [0, 0, 0, 12, 0, 0, 2]) ▸
      natList_mem_of_unit (by decide) hc5 hr14
  · exact (by decide : unitLengthAction 14 5 [2, 12, 0, 0, 0, 0, 0] = [0, 0, 0, 12, 2, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr1
  · exact (by decide : unitLengthAction 14 5 [1, 2, 0, 4, 0, 0, 7] = [0, 0, 0, 2, 1, 4, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr9
  · exact (by decide : unitLengthAction 14 5 [1, 4, 0, 2, 0, 0, 7] = [0, 0, 0, 4, 1, 2, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr11
  · exact (by decide : unitLengthAction 14 5 [3, 4, 0, 0, 0, 0, 7] = [0, 0, 0, 4, 3, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr12
  · exact (by decide : unitLengthAction 14 5 [14, 0, 0, 0, 0, 0, 0] = [0, 0, 0, 0, 14, 0, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr0
  · exact (by decide : unitLengthAction 14 5 [2, 0, 0, 12, 0, 0, 0] = [0, 0, 0, 0, 2, 12, 0]) ▸
      natList_mem_of_unit (by decide) hc5 hr3
  · exact (by decide : unitLengthAction 14 5 [5, 0, 0, 2, 0, 0, 7] = [0, 0, 0, 0, 5, 2, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr8
  · exact (by decide : unitLengthAction 14 5 [7, 0, 0, 0, 0, 0, 7] = [0, 0, 0, 0, 7, 0, 7]) ▸
      natList_mem_of_unit (by decide) hc5 hr13
  · exact (by decide : unitLengthAction 14 3 [0, 12, 0, 0, 0, 0, 2] = [0, 0, 0, 0, 0, 12, 2]) ▸
      natList_mem_of_unit (by decide) hc3 hr14

private lemma forb_14_0610007 : hasHamCycleShifted 14 [0, 6, 1, 0, 0, 0, 7] = false := by decide
private lemma forb_14_0800006 : hasHamCycleShifted 14 [0, 8, 0, 0, 0, 0, 6] = false := by decide
private lemma forb_14_1600007 : hasHamCycleShifted 14 [1, 6, 0, 0, 0, 0, 7] = false := by decide
private lemma forb_14_0006107 : hasHamCycleShifted 14 [0, 0, 0, 6, 1, 0, 7] = false := by decide
private lemma forb_14_0008006 : hasHamCycleShifted 14 [0, 0, 0, 8, 0, 0, 6] = false := by decide
private lemma forb_14_000a004 : hasHamCycleShifted 14 [0, 0, 0, 10, 0, 0, 4] = false := by decide
private lemma forb_14_0107006 : hasHamCycleShifted 14 [0, 1, 0, 7, 0, 0, 6] = false := by decide
private lemma forb_14_1006007 : hasHamCycleShifted 14 [1, 0, 0, 6, 0, 0, 7] = false := by decide
private lemma forb_14_1008005 : hasHamCycleShifted 14 [1, 0, 0, 8, 0, 0, 5] = false := by decide
private lemma forb_14_1105007 : hasHamCycleShifted 14 [1, 1, 0, 5, 0, 0, 7] = false := by decide
private lemma forb_14_2006006 : hasHamCycleShifted 14 [2, 0, 0, 6, 0, 0, 6] = false := by decide
private lemma forb_14_3004007 : hasHamCycleShifted 14 [3, 0, 0, 4, 0, 0, 7] = false := by decide
private lemma forb_14_1501007 : hasHamCycleShifted 14 [1, 5, 0, 1, 0, 0, 7] = false := by decide

private lemma el14_ineq0 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((2 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([1, 0, 1, 0, 1, 0, 1] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 14) (q := 2) (by decide) (by decide) (by decide)
    [1, 0, 1, 0, 1, 0, 1] (by decide)

private lemma el14_ineq1 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((7 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([1, 1, 1, 1, 1, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  dvd_ineq_match (n := 14) (q := 7) (by decide) (by decide) (by decide)
    [1, 1, 1, 1, 1, 1, 0] (by decide)

private lemma el14_ineq2 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((8 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([2, 1, 2, 1, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 14) (by decide) [2, 7]
    [2, 1, 2, 1, 2, 1, 0] 8 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 14 [2, 7] [2, 1, 2, 1, 2, 1, 0] 8 = [] := by decide
  rw [hcol]; intro _ h; cases h

private lemma el14_ineq3 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((10 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([2, 1, 2, 3, 4, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 14) (by decide) [2, 7]
    [2, 1, 2, 3, 4, 3, 0] 10 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 14 [2, 7] [2, 1, 2, 3, 4, 3, 0] 10 =
      [[0, 6, 1, 0, 0, 0, 7], [0, 8, 0, 0, 0, 0, 6], [1, 6, 0, 0, 0, 0, 7]] := by decide
  rw [hcol]; intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0610007
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0800006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_1600007

private lemma el14_ineq4 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((10 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([4, 3, 2, 3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 14) (k := 5) (kInv := 3) (by decide) (by decide) (by decide) (by decide)
    [2, 1, 2, 3, 4, 3, 0] [4, 3, 2, 3, 2, 1, 0] (by decide) 10 el14_ineq3

private lemma el14_ineq5 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((10 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([2, 3, 4, 1, 2, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 14) (k := 3) (kInv := 5) (by decide) (by decide) (by decide) (by decide)
    [2, 1, 2, 3, 4, 3, 0] [2, 3, 4, 1, 2, 3, 0] (by decide) 10 el14_ineq3

private lemma el14_ineq6 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((12 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([2, 3, 6, 1, 4, 5, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 14) (by decide) [2, 7]
    [2, 3, 6, 1, 4, 5, 0] 12 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 14 [2, 7] [2, 3, 6, 1, 4, 5, 0] 12 =
      [[0, 0, 0, 6, 1, 0, 7], [0, 0, 0, 8, 0, 0, 6], [0, 0, 0, 10, 0, 0, 4],
       [0, 1, 0, 7, 0, 0, 6], [1, 0, 0, 6, 0, 0, 7], [1, 0, 0, 8, 0, 0, 5],
       [1, 1, 0, 5, 0, 0, 7], [2, 0, 0, 6, 0, 0, 6], [3, 0, 0, 4, 0, 0, 7]] := by decide
  rw [hcol]; intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0006107
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0008006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_000a004
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0107006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_1006007
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_1008005
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_1105007
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_2006006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_3004007

private lemma el14_ineq7 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((12 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([4, 1, 2, 5, 6, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 14) (k := 5) (kInv := 3) (by decide) (by decide) (by decide) (by decide)
    [2, 3, 6, 1, 4, 5, 0] [4, 1, 2, 5, 6, 3, 0] (by decide) 12 el14_ineq6

private lemma el14_ineq8 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((12 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([6, 5, 4, 3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 14) (k := 3) (kInv := 5) (by decide) (by decide) (by decide) (by decide)
    [2, 3, 6, 1, 4, 5, 0] [6, 5, 4, 3, 2, 1, 0] (by decide) 12 el14_ineq6

private lemma el14_ineq9 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((17 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([3, 2, 4, 3, 5, 4, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
  refine forall_sum_mul_ge_of_forbidden (n := 14) (by decide) [2, 7]
    [3, 2, 4, 3, 5, 4, 0] 17 (by decide) (by decide) (by decide) ?_
  have hcol : collectViolators 14 [2, 7] [3, 2, 4, 3, 5, 4, 0] 17 =
      [[0, 6, 1, 0, 0, 0, 7], [0, 8, 0, 0, 0, 0, 6],
       [1, 5, 0, 1, 0, 0, 7], [1, 6, 0, 0, 0, 0, 7]] := by decide
  rw [hcol]; intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0610007
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_0800006
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_1501007
  · exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false
      (by decide) _ (by decide) forb_14_1600007

private lemma el14_ineq10 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((17 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([5, 3, 3, 4, 4, 2, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 14) (k := 5) (kInv := 3) (by decide) (by decide) (by decide) (by decide)
    [3, 2, 4, 3, 5, 4, 0] [5, 3, 3, 4, 4, 2, 0] (by decide) 17 el14_ineq9

private lemma el14_ineq11 :
    ∀ x ∈ edgeLengthPolytope 14,
      ((17 : ℕ) : ℝ) ≤
        ∑ i : Fin (14 / 2), (([4, 4, 5, 2, 3, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i :=
  unit_ineq_valid (n := 14) (k := 3) (kInv := 5) (by decide) (by decide) (by decide) (by decide)
    [3, 2, 4, 3, 5, 4, 0] [4, 4, 5, 2, 3, 3, 0] (by decide) 17 el14_ineq9

private lemma edgeLengthPolytope_14_eq : edgeLengthPolytope 14 = polyOf 7 14 ineqs14 := by
  refine Set.Subset.antisymm (edgeLengthPolytope_subset_polyOf ?_)
    (polyOf_subset_edgeLengthPolytope_of_verts (by decide) (by rw [ddRun_14_eq]; decide) ?_)
  · intro h hh
    simp only [ineqs14, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact el14_ineq0
    · exact el14_ineq1
    · exact el14_ineq2
    · exact el14_ineq3
    · exact el14_ineq4
    · exact el14_ineq5
    · exact el14_ineq6
    · exact el14_ineq7
    · exact el14_ineq8
    · exact el14_ineq9
    · exact el14_ineq10
    · exact el14_ineq11
  · intro v hv
    rw [ddRun_14_eq] at hv
    have hnums : v.nums ∈ verts14 := by
      have hall : verts14_s12.all (fun v ↦ verts14.contains v.nums) = true := by decide
      rw [List.all_eq_true] at hall
      exact List.contains_iff_mem.mp (hall v hv)
    exact verts14_el v.nums hnums

/-- **Appendix A (`n = 14`)** (`main.tex` lines 1049–1101):
The extreme points of `EL(14)` are the exact `51` vectors listed in Appendix A. -/
theorem appendixA_vertices_14 :
    (edgeLengthPolytope 14).extremePoints ℝ =
      natListToRealVec 7 '' {x | x ∈
      [[14, 0, 0, 0, 0, 0, 0], [2, 12, 0, 0, 0, 0, 0], [1, 8, 0, 0, 0, 0, 5],
       [2, 0, 0, 12, 0, 0, 0], [2, 0, 0, 0, 0, 12, 0], [1, 0, 0, 0, 0, 6, 7],
       [2, 0, 0, 4, 1, 0, 7], [1, 0, 0, 5, 0, 1, 7], [5, 0, 0, 2, 0, 0, 7],
       [1, 2, 0, 4, 0, 0, 7], [1, 4, 2, 0, 0, 0, 7], [1, 5, 0, 0, 0, 1, 7],
       [1, 4, 0, 2, 0, 0, 7], [3, 4, 0, 0, 0, 0, 7], [7, 0, 0, 0, 0, 0, 7],
       [0, 12, 2, 0, 0, 0, 0], [0, 12, 0, 0, 2, 0, 0], [0, 12, 0, 0, 0, 0, 2],
       [0, 2, 0, 6, 0, 0, 6], [0, 6, 0, 0, 0, 2, 6], [0, 7, 0, 1, 0, 0, 6],
       [0, 1, 0, 0, 0, 7, 6], [0, 1, 0, 0, 1, 5, 7], [0, 2, 1, 0, 0, 4, 7],
       [0, 4, 1, 0, 0, 2, 7], [0, 6, 0, 0, 1, 0, 7], [0, 1, 0, 5, 1, 0, 7],
       [0, 5, 1, 1, 0, 0, 7], [0, 2, 5, 0, 0, 0, 7], [0, 0, 14, 0, 0, 0, 0],
       [0, 0, 2, 12, 0, 0, 0], [0, 0, 2, 0, 0, 12, 0], [0, 0, 1, 0, 0, 8, 5],
       [0, 0, 1, 0, 2, 4, 7], [0, 0, 1, 1, 0, 5, 7], [0, 0, 3, 0, 0, 4, 7],
       [0, 0, 1, 6, 0, 0, 7], [0, 0, 7, 0, 0, 0, 7], [0, 0, 0, 8, 1, 0, 5],
       [0, 0, 0, 7, 0, 1, 6], [0, 0, 0, 2, 0, 6, 6], [0, 0, 0, 12, 0, 0, 2],
       [0, 0, 0, 12, 2, 0, 0], [0, 0, 0, 2, 1, 4, 7], [0, 0, 0, 4, 1, 2, 7],
       [0, 0, 0, 4, 3, 0, 7], [0, 0, 0, 0, 14, 0, 0], [0, 0, 0, 0, 2, 12, 0],
       [0, 0, 0, 0, 5, 2, 7], [0, 0, 0, 0, 7, 0, 7], [0, 0, 0, 0, 0, 12, 2]]} := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 14) (by decide) (by decide) ineqs14
    edgeLengthPolytope_14_eq (by rw [ddRun_14_eq]; decide) (by rw [ddRun_14_eq]; decide)
    (by rw [ddRun_14_eq]; decide) (by rw [ddRun_14_eq]; decide)
  exact extremePoints_eq_image_of_dd ineqs14 verts14 h.1
    (by rw [ddRun_14_eq]; decide) (by rw [ddRun_14_eq]; decide)

/-- **Table 1 (`n = 14`, `EL` columns)** (`\label{tab:PolyCounts}`, `main.tex` line 493):
`EL(14)` has `51` vertices and `19` facets. -/
theorem edgeLengthPolytope_14_counts :
    ((edgeLengthPolytope 14).extremePoints ℝ).ncard = 51 ∧
      {F : Set (Fin (14 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 14) F}.ncard = 19 := by
  have h := ncard_facets_of_doubleDesc_and_rank (n := 14) (by decide) (by decide) ineqs14
    edgeLengthPolytope_14_eq (by rw [ddRun_14_eq]; decide) (by rw [ddRun_14_eq]; decide)
    (by rw [ddRun_14_eq]; decide) (by rw [ddRun_14_eq]; decide)
  exact ⟨h.2.1.trans (by rw [ddRun_14_eq]; decide), h.2.2.trans (by decide)⟩

end EL14

end Papers.arxiv_2506_10758
