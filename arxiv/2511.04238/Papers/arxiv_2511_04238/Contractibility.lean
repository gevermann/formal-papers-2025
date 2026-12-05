module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04238.StrictBounds
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Contractibility of Vietoris–Rips Complexes of Integer Lattices and Section 5 Conjecture

Formalization of Theorems 1.2 / 3.15 (contractibility of $\mathcal{VR}(\mathbb{Z}^n; r)$ for
$n \le 5$, $r \ge n$), Theorems 1.3 / 3.16 (contractibility of $\mathcal{VR}(\mathbb{Z}^6; r)$
for $r \ge 10$), the counterexample to the literal $n$-unconstrained statement of Theorem 4.13 at
$n = 2, m = 3$, and the Section 5 reduction conjecture, its refutation at
$n = r = 2$, and the conditional derivation of Zaremsky's conjecture from the $r \ge 4$ repair,
for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips Complexes of Integer Lattices*), proved under
standard Lean axioms.

## Main declarations
- Cone-apex and dimension-reduction helpers:
  `contractibleSpace_restrict_stepLinkComplex_of_apex`, `stepLinkComplexLastZeroHomeomorph`.
- Theorems 3.15 and 1.2:
  `contractibleSpace_stepLinkComplex_of_le_five`, `contractibleSpace_boxRipsComplex_of_le_five`,
  `contractibleSpace_intRipsComplex_of_le_five`,
  `zaremskyRipsContractibilityConjectureAt_of_le_five`,
  `contractibleSpace_vietorisRipsComplexLE_of_le_five`.
- Theorems 3.16 and 1.3:
  `contractibleSpace_stepLinkComplex_six`, `contractibleSpace_boxRipsComplex_six`,
  `contractibleSpace_intRipsComplex_six`, `contractibleSpace_vietorisRipsComplexLE_six`.
- Counterexample to literal Theorem 4.13 without `n ≥ 3`:
  `not_homotopyEquiv_boxRipsComplex_two_three_sphereBouquet`.
- Section 5 Conjecture 5.1:
  `futureReducedSet`, `FutureStepLinkReductionConjecture`,
  `FutureStepLinkReductionConjectureGeFour`, `not_futureStepLinkReductionConjecture`,
  `zaremskyRipsContractibilityConjecture_of_futureStepLinkReductionConjectureGeFour`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Theorem 1.2 (`\label{thm:n<=5}`, L195–197), Theorem 1.3 (`\label{thm:n=6}`, L201–203),
  Theorem 3.15 (`\label{maintheorem}`, L963–1039), Theorem 3.16 (`\label{thm:n=6(Inside)}`,
  L1041–1060), Theorem 4.13 (`\label{theorem:finitecase}`, L1593–1596), and Conjecture 5.1 with
  conditional proof of Conjecture 1.1 (`\label{conj:main}`,
  L1655–1723).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Topology Combinatorics.Grid SimpleGraph TauCeti ContinuousMap
open scoped Topology.Homotopy

noncomputable section

/-! ### 1. Cone-Apex Contractibility and Last-Coordinate Dimension Reduction -/

/-- If `v ∈ S` has Manhattan distance at most `r` from every vertex in `S`, then the restricted
step-link complex `((stepLinkComplex n m δ r).restrict S).Realization` is a cone with apex `v`
and hence contractible. -/
theorem contractibleSpace_restrict_stepLinkComplex_of_apex {n m r : ℕ} {δ : Fin n → ℤ}
    {S : Set (stepLinkSet n m δ r)} {v : stepLinkSet n m δ r} (hv : v ∈ S)
    (hadj : ∀ x ∈ S, intL1Dist x.1 v.1 ≤ r) :
    ContractibleSpace ((stepLinkComplex n m δ r).restrict S).Realization := by
  let L := (stepLinkComplex n m δ r).restrict S
  let apex : S := ⟨v, hv⟩
  refine AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := apex)
    ⟨L.singleton_mem apex, fun σ hσ ↦ ?_⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_restrict_stepLinkComplex_iff] at hσ ⊢
  refine ⟨⟨apex, Finset.mem_insert_self apex σ⟩, fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
  · simp
  · rw [intL1Dist_comm]; exact hadj y.1 y.2
  · exact hadj x.1 x.2
  · exact hσ.2 x hx' y hy'

private lemma contractibleSpace_stepLinkComplex_of_apex {n m r : ℕ} {δ : Fin n → ℤ}
    {v : stepLinkSet n m δ r} (hadj : ∀ x : stepLinkSet n m δ r, intL1Dist x.1 v.1 ≤ r) :
    ContractibleSpace (stepLinkComplex n m δ r).Realization := by
  let K := stepLinkComplex n m δ r
  refine AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := v)
    ⟨K.singleton_mem v, fun σ hσ ↦ ?_⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_stepLinkComplex_iff] at hσ ⊢
  refine ⟨⟨v, Finset.mem_insert_self v σ⟩, fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
  · simp
  · rw [intL1Dist_comm]; exact hadj y
  · exact hadj x
  · exact hσ.2 x hx' y hy'

private lemma intL1Norm_init_of_last_zero {n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : x (Fin.last n) = 0) : intL1Norm (Fin.init x) = intL1Norm x := by
  rw [intL1Norm_def, intL1Norm_def, Fin.sum_univ_castSucc]
  simp only [Fin.init_def, hx, Int.natAbs_zero, add_zero]

private lemma intL1Norm_snoc_zero {n : ℕ} (y : Fin n → ℤ) :
    intL1Norm (Fin.snoc y (0 : ℤ)) = intL1Norm y := by
  rw [intL1Norm_def, intL1Norm_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Int.natAbs_zero, add_zero]

private lemma intL1Dist_init_of_last_zero {n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : x (Fin.last n) = 0) (hy : y (Fin.last n) = 0) :
    intL1Dist (Fin.init x) (Fin.init y) = intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, ← intL1Norm_init_of_last_zero (x := x - y)
    (by simp [hx, hy])]
  congr 1

private lemma intL1Dist_snoc_zero {n : ℕ} (x y : Fin n → ℤ) :
    intL1Dist (Fin.snoc x (0 : ℤ)) (Fin.snoc y (0 : ℤ)) = intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, intL1Norm_def, intL1Norm_def, Fin.sum_univ_castSucc]
  simp

private lemma antiLexLt_zero_init {n : ℕ} {x : Fin (n + 1) → ℤ} (hx : antiLexLt 0 x)
    (hlast : x (Fin.last n) = 0) : antiLexLt 0 (Fin.init x) := by
  obtain ⟨i, hi_pos, hi_gt⟩ := antiLexLt_zero_iff.mp hx
  have hi_ne : i ≠ Fin.last n := fun h ↦ by rw [h, hlast] at hi_pos; exact lt_irrefl 0 hi_pos
  refine antiLexLt_zero_iff.mpr ⟨i.castPred hi_ne, ?_, fun j hj ↦ ?_⟩
  · simpa only [Fin.init_def, Fin.castSucc_castPred] using hi_pos
  · simp only [Fin.init_def]
    exact hi_gt j.castSucc
      (by simpa only [Fin.castSucc_castPred] using Fin.castSucc_lt_castSucc_iff.mpr hj)

private lemma antiLexLt_zero_snoc_zero {n : ℕ} {y : Fin n → ℤ} (hy : antiLexLt 0 y) :
    antiLexLt 0 (Fin.snoc y (0 : ℤ)) := by
  obtain ⟨i, hi_pos, hi_gt⟩ := antiLexLt_zero_iff.mp hy
  refine antiLexLt_zero_iff.mpr ⟨i.castSucc, by simpa using hi_pos, fun j hj ↦ ?_⟩
  refine Fin.lastCases (by simp) (fun k hk ↦ ?_) j hj
  simp only [Fin.snoc_castSucc]
  exact hi_gt k (Fin.castSucc_lt_castSucc_iff.mp hk)

private lemma init_mem_stepLinkSet {n m r : ℕ} {δ : Fin (n + 1) → ℤ} {x : Fin (n + 1) → ℤ}
    (hx : x ∈ stepLinkSet (n + 1) m δ r) (hlast : x (Fin.last n) = 0) :
    Fin.init x ∈ stepLinkSet n m (Fin.init δ) r := by
  obtain ⟨hbox, hpos, hnorm⟩ := mem_stepLinkSet_iff.mp hx
  refine mem_stepLinkSet_iff.mpr ⟨mem_gridBoxSet_iff.mpr fun i ↦ ?_,
    antiLexLt_zero_init hpos hlast, by rwa [intL1Norm_init_of_last_zero hlast]⟩
  simpa only [Pi.add_apply, Fin.init_def] using mem_gridBoxSet_iff.mp hbox i.castSucc

private lemma snoc_zero_mem_stepLinkSet {n m r : ℕ} {δ : Fin (n + 1) → ℤ}
    (hδ : δ ∈ gridBoxSet (n + 1) m) {y : Fin n → ℤ} (hy : y ∈ stepLinkSet n m (Fin.init δ) r) :
    Fin.snoc y (0 : ℤ) ∈ stepLinkSet (n + 1) m δ r := by
  obtain ⟨hbox, hpos, hnorm⟩ := mem_stepLinkSet_iff.mp hy
  refine mem_stepLinkSet_iff.mpr ⟨mem_gridBoxSet_iff.mpr fun i ↦ ?_,
    antiLexLt_zero_snoc_zero hpos, by rwa [intL1Norm_snoc_zero]⟩
  refine Fin.lastCases ?_ ?_ i
  · simpa only [Pi.add_apply, Fin.snoc_last, zero_add] using
      mem_gridBoxSet_iff.mp hδ (Fin.last n)
  · intro k; simpa only [Pi.add_apply, Fin.snoc_castSucc, Fin.init_def] using
      mem_gridBoxSet_iff.mp hbox k

private lemma last_eq_zero_of_delta_last_ge {n m r : ℕ} {δ : Fin (n + 1) → ℤ}
    (hδ_last : (m : ℤ) ≤ δ (Fin.last n)) (x : stepLinkSet (n + 1) m δ r) :
    x.1 (Fin.last n) = 0 := by
  have hnn : 0 ≤ x.1 (Fin.last n) := by
    simpa only [Fin.last, Nat.add_sub_cancel] using
      last_coord_nonneg_of_antiLexLt_zero (mem_stepLinkSet_iff.mp x.2).2.1 (Nat.succ_pos n)
  have hle := (mem_gridBoxSet_iff.mp (mem_stepLinkSet_iff.mp x.2).1 (Fin.last n)).2
  simp only [Pi.add_apply] at hle; omega

/-- If `δ ∈ gridBoxSet (n + 1) m` and every vertex of `stepLinkSet (n + 1) m δ r` has last
coordinate `0`, then `stepLinkComplex (n + 1) m δ r` is homeomorphic to
`stepLinkComplex n m (Fin.init δ) r`. -/
def stepLinkComplexLastZeroHomeomorph {n m r : ℕ} {δ : Fin (n + 1) → ℤ}
    (hδ : δ ∈ gridBoxSet (n + 1) m)
    (hlast : ∀ x : stepLinkSet (n + 1) m δ r, x.1 (Fin.last n) = 0) :
    (stepLinkComplex (n + 1) m δ r).Realization ≃ₜ
      (stepLinkComplex n m (Fin.init δ) r).Realization := by
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (stepLinkComplex (n + 1) m δ r).toPreAbstractSimplicialComplex
      (stepLinkComplex n m (Fin.init δ) r).toPreAbstractSimplicialComplex :=
    { toFun := fun x ↦ ⟨Fin.init x.1, init_mem_stepLinkSet x.2 (hlast x)⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_stepLinkComplex_iff] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        rw [intL1Dist_init_of_last_zero (hlast x) (hlast y)]
        exact hσ.2 x hx y hy }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (stepLinkComplex n m (Fin.init δ) r).toPreAbstractSimplicialComplex
      (stepLinkComplex (n + 1) m δ r).toPreAbstractSimplicialComplex :=
    { toFun := fun y ↦ ⟨Fin.snoc y.1 0, snoc_zero_mem_stepLinkSet hδ y.2⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_stepLinkComplex_iff] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        rw [intL1Dist_snoc_zero]
        exact hσ.2 x hx y hy }
  refine f.realizationHomeomorph g ?_ ?_
  · apply DFunLike.ext; intro x
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply]
    refine Subtype.ext (funext fun i ↦ ?_)
    refine Fin.lastCases ?_ ?_ i
    · simpa [f, g] using (hlast x).symm
    · intro k
      change Fin.snoc (Fin.init x.1) (0 : ℤ) k.castSucc = x.1 k.castSucc
      rw [Fin.snoc_castSucc, Fin.init_def]
  · apply DFunLike.ext; intro y
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply]
    exact Subtype.ext (by ext i; simp [f, g])

/-! ### 2. Shared Axis-Point and Cone-Apex Distance Helpers -/

private lemma intAxisPoint_mem_stepLinkSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) {i : Fin n} (hi : δ i < (m : ℤ)) (hr : 1 ≤ r) :
    intAxisPoint n i 1 ∈ stepLinkSet n m δ r := by
  refine mem_stepLinkSet_iff.mpr ⟨mem_gridBoxSet_iff.mpr fun j ↦ ?_,
    antiLexLt_zero_iff.mpr ⟨i, by simp, fun j hj ↦ by simp [hj.ne']⟩,
    by simpa [intL1Norm_intAxisPoint] using hr⟩
  have hδj := mem_gridBoxSet_iff.mp hδ j
  simp only [Pi.add_apply, intAxisPoint_apply]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]; omega
  · simp only [hji, ↓reduceIte]; omega

private lemma intL1Dist_lastAxisPoint_le {n m r : ℕ} {δ : Fin (n + 1) → ℤ}
    {y : stepLinkSet (n + 1) m δ r}
    (hzero : y.1 (Fin.last n) = 0 →
      ∑ i ∈ Finset.univ.erase (Fin.last n), |y.1 i| ≤ (r : ℤ) - 1) :
    intL1Dist y.1 (intAxisPoint (n + 1) (Fin.last n) 1) ≤ r := by
  have hnn : 0 ≤ y.1 (Fin.last n) := by
    simpa only [Fin.last, Nat.add_sub_cancel] using
      last_coord_nonneg_of_antiLexLt_zero (mem_stepLinkSet_iff.mp y.2).2.1 (Nat.succ_pos n)
  have hdist : (intL1Dist y.1 (intAxisPoint (n + 1) (Fin.last n) 1) : ℤ) =
      |y.1 (Fin.last n) - 1| + ∑ i ∈ Finset.univ.erase (Fin.last n), |y.1 i| := by
    rw [natCast_intL1Dist, ← Finset.add_sum_erase Finset.univ
      (fun i ↦ |y.1 i - intAxisPoint (n + 1) (Fin.last n) 1 i|) (Finset.mem_univ (Fin.last n)),
      intAxisPoint_apply_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [intAxisPoint_apply_of_ne (n + 1) 1 (Finset.ne_of_mem_erase hi), sub_zero]
  have hnorm : |y.1 (Fin.last n)| + ∑ i ∈ Finset.univ.erase (Fin.last n), |y.1 i| ≤ (r : ℤ) := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ |y.1 i|) (Finset.mem_univ (Fin.last n)),
      ← natCast_intL1Norm]
    exact_mod_cast (mem_stepLinkSet_iff.mp y.2).2.2
  exact_mod_cast (show (intL1Dist y.1 (intAxisPoint (n + 1) (Fin.last n) 1) : ℤ) ≤ r by
    rw [hdist]
    by_cases h0 : y.1 (Fin.last n) = 0
    · have := hzero h0; rw [h0, zero_sub, abs_neg, abs_one]; omega
    · have : 1 ≤ y.1 (Fin.last n) := by omega
      rw [abs_of_nonneg (by omega : 0 ≤ y.1 (Fin.last n) - 1)]
      rw [abs_of_nonneg (by omega : 0 ≤ y.1 (Fin.last n))] at hnorm
      omega)

private lemma contractibleSpace_restrict_of_two_top_apex {l m r : ℕ} {δ : Fin (l + 2) → ℤ}
    (hδ : δ ∈ gridBoxSet (l + 2) m) (hr : 2 ≤ r) (hlast : δ (Fin.last (l + 1)) < (m : ℤ))
    {S : Set (stepLinkSet (l + 2) m δ r)}
    (hp_mem : ∀ hmem : intAxisPoint (l + 2) (Fin.last (l + 1)) 1 ∈ stepLinkSet (l + 2) m δ r,
      (⟨intAxisPoint (l + 2) (Fin.last (l + 1)) 1, hmem⟩ : stepLinkSet (l + 2) m δ r) ∈ S)
    (hw_mem : ∀ hmem : intAxisPoint (l + 2) (Fin.castSucc (Fin.last l)) 1 +
        intAxisPoint (l + 2) (Fin.last (l + 1)) 1 ∈ stepLinkSet (l + 2) m δ r,
      (⟨intAxisPoint (l + 2) (Fin.castSucc (Fin.last l)) 1 +
        intAxisPoint (l + 2) (Fin.last (l + 1)) 1, hmem⟩ : stepLinkSet (l + 2) m δ r) ∈ S)
    (hsum_zero : ∀ x ∈ S, x.1 (Fin.last (l + 1)) = 0 →
      x.1 (Fin.castSucc (Fin.last l)) = 0 →
      ∑ i ∈ (Finset.univ.erase (Fin.last (l + 1))).erase (Fin.castSucc (Fin.last l)),
        |x.1 i| ≤ (r : ℤ) - 2) :
    ContractibleSpace ((stepLinkComplex (l + 2) m δ r).restrict S).Realization := by
  let iLast : Fin (l + 2) := Fin.last (l + 1)
  let iPen : Fin (l + 2) := Fin.castSucc (Fin.last l)
  have hlast' : δ iLast < (m : ℤ) := hlast
  have hne_pl : iPen ≠ iLast := Fin.castSucc_ne_last (Fin.last l)
  have hgt_pen : ∀ j : Fin (l + 2), iPen < j → j = iLast := fun j hj ↦ by
    apply Fin.ext; change (j : ℕ) = l + 1
    have hjlt := j.isLt; change l < (j : ℕ) at hj; omega
  have hpen_pos_of_last_zero : ∀ x : stepLinkSet (l + 2) m δ r,
      x.1 iLast = 0 → x.1 iPen ≠ 0 → 0 < x.1 iPen := fun x hxL hxP ↦
    pos_of_antiLexLt_zero_of_forall_gt_eq_zero (mem_stepLinkSet_iff.mp x.2).2.1 hxP
      fun j hj ↦ by rw [hgt_pen j hj]; exact hxL
  let T := (Finset.univ.erase iLast).erase iPen
  have hnorm_split : ∀ x : stepLinkSet (l + 2) m δ r,
      |x.1 iLast| + |x.1 iPen| + ∑ i ∈ T, |x.1 i| ≤ (r : ℤ) := fun x ↦ by
    rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase iLast) (fun i ↦ |x.1 i|)
        (Finset.mem_erase.mpr ⟨hne_pl, Finset.mem_univ iPen⟩),
      Finset.add_sum_erase Finset.univ (fun i ↦ |x.1 i|) (Finset.mem_univ iLast),
      ← natCast_intL1Norm]
    exact_mod_cast (mem_stepLinkSet_iff.mp x.2).2.2
  by_cases hpen : δ iPen < (m : ℤ)
  · let w : Fin (l + 2) → ℤ := intAxisPoint (l + 2) iPen 1 + intAxisPoint (l + 2) iLast 1
    have hw_step : w ∈ stepLinkSet (l + 2) m δ r := by
      refine mem_stepLinkSet_iff.mpr ⟨mem_gridBoxSet_iff.mpr fun j ↦ ?_,
        antiLexLt_zero_iff.mpr ⟨iLast, by simp [w, hne_pl.symm], fun j hj ↦
          absurd hj (not_lt.mpr (Fin.le_last j))⟩, ?_⟩
      · have hδj := mem_gridBoxSet_iff.mp hδ j
        simp only [Pi.add_apply, w, intAxisPoint_apply]
        by_cases hj1 : j = iPen
        · subst hj1; simp only [↓reduceIte, hne_pl]; omega
        · by_cases hj2 : j = iLast
          · subst hj2; simp only [hj1, ↓reduceIte]; omega
          · simp only [hj1, hj2, ↓reduceIte]; omega
      · have hcast : (intL1Norm w : ℤ) = 2 := by
          rw [natCast_intL1Norm, ← Finset.add_sum_erase Finset.univ (fun i ↦ |w i|)
              (Finset.mem_univ iLast),
            ← Finset.add_sum_erase (Finset.univ.erase iLast) (fun i ↦ |w i|)
              (Finset.mem_erase.mpr ⟨hne_pl, Finset.mem_univ iPen⟩)]
          have hrest : ∑ i ∈ T, |w i| = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hiP := Finset.ne_of_mem_erase hi
            have hiL := Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2
            simp [w, hiP, hiL]
          rw [hrest]; simp [w, hne_pl, hne_pl.symm]
        omega
    refine contractibleSpace_restrict_stepLinkComplex_of_apex (v := ⟨w, hw_step⟩) (hw_mem hw_step)
      fun x hxS ↦ ?_
    have hnn : 0 ≤ x.1 iLast := by
      simpa only [iLast, Fin.last, show l + 2 - 1 = l + 1 by omega] using
        last_coord_nonneg_of_antiLexLt_zero (mem_stepLinkSet_iff.mp x.2).2.1 (Nat.succ_pos _)
    have hdist : (intL1Dist x.1 w : ℤ) =
        |x.1 iLast - 1| + |x.1 iPen - 1| + ∑ i ∈ T, |x.1 i| := by
      rw [natCast_intL1Dist, ← Finset.add_sum_erase Finset.univ (fun i ↦ |x.1 i - w i|)
          (Finset.mem_univ iLast),
        ← Finset.add_sum_erase (Finset.univ.erase iLast) (fun i ↦ |x.1 i - w i|)
          (Finset.mem_erase.mpr ⟨hne_pl, Finset.mem_univ iPen⟩), ← add_assoc]
      have hrest : ∑ i ∈ T, |x.1 i - w i| = ∑ i ∈ T, |x.1 i| := Finset.sum_congr rfl fun i hi ↦ by
        have hiP := Finset.ne_of_mem_erase hi
        have hiL := Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2
        simp [w, hiP, hiL]
      rw [hrest]; simp [w, hne_pl, hne_pl.symm]
    have hns := hnorm_split x
    exact_mod_cast (show (intL1Dist x.1 w : ℤ) ≤ r by
      rw [hdist]
      by_cases hL : x.1 iLast = 0
      · by_cases hP : x.1 iPen = 0
        · have hT : ∑ i ∈ T, |x.1 i| ≤ (r : ℤ) - 2 := hsum_zero x hxS hL hP
          rw [hL, hP, zero_sub, abs_neg, abs_one]; omega
        · have hPpos := hpen_pos_of_last_zero x hL hP
          rw [hL, abs_zero, zero_add] at hns
          rw [hL, zero_sub, abs_neg, abs_one, abs_of_nonneg (by omega : 0 ≤ x.1 iPen - 1)]
          rw [abs_of_nonneg (by omega : 0 ≤ x.1 iPen)] at hns; omega
      · have hLpos : 1 ≤ x.1 iLast := by omega
        have hPtri : |x.1 iPen - 1| ≤ |x.1 iPen| + 1 := by
          have := abs_sub (x.1 iPen) (1 : ℤ); norm_num at this; exact this
        rw [abs_of_nonneg (by omega : 0 ≤ x.1 iLast - 1)]
        rw [abs_of_nonneg (by omega : 0 ≤ x.1 iLast)] at hns; omega)
  · have hp_step := intAxisPoint_mem_stepLinkSet hδ hlast (by omega : 1 ≤ r)
    refine contractibleSpace_restrict_stepLinkComplex_of_apex
      (v := ⟨intAxisPoint (l + 2) iLast 1, hp_step⟩) (hp_mem hp_step) fun x hxS ↦ ?_
    refine intL1Dist_lastAxisPoint_le fun hL ↦ ?_
    have hP0 : x.1 iPen = 0 := by
      by_contra hPne
      have hPpos := hpen_pos_of_last_zero x hL hPne
      have hle := (mem_gridBoxSet_iff.mp (mem_stepLinkSet_iff.mp x.2).1 iPen).2
      simp only [Pi.add_apply] at hle; omega
    have hT : ∑ i ∈ T, |x.1 i| ≤ (r : ℤ) - 2 := hsum_zero x hxS hL hP0
    rw [← Finset.add_sum_erase (Finset.univ.erase iLast) (fun i ↦ |x.1 i|)
        (Finset.mem_erase.mpr ⟨hne_pl, Finset.mem_univ iPen⟩), hP0, abs_zero, zero_add]
    exact hT.trans (by omega)

/-! ### 3. Contractibility for $n \le 5$ (Theorems 3.15 and 1.2) -/

private lemma contractibleSpace_stepLinkComplex_two {m r : ℕ} {δ : Fin 2 → ℤ}
    (hδ : δ ∈ gridBoxSet 2 m) (hr : 2 ≤ r) (hne : (stepLinkSet 2 m δ r).Nonempty) :
    ContractibleSpace (stepLinkComplex 2 m δ r).Realization := by
  by_cases hlast : δ (Fin.last 1) < (m : ℤ)
  · obtain ⟨e⟩ := homotopyEquiv_stepLinkComplex_leHalfFloorSet hδ hr
    have hp_step := intAxisPoint_mem_stepLinkSet hδ hlast (by omega : 1 ≤ r)
    have hfl : 1 ≤ halfFloor r := by rw [halfFloor_def]; omega
    have hp_mem : (⟨intAxisPoint 2 (Fin.last 1) 1, hp_step⟩ : stepLinkSet 2 m δ r) ∈
        leHalfFloorSet 2 m δ r := mem_leHalfFloorSet_iff.mpr fun i ↦ by
      dsimp only; rw [intAxisPoint_apply]; split_ifs <;> norm_num; omega
    have hc : ContractibleSpace
        ((stepLinkComplex 2 m δ r).restrict (leHalfFloorSet 2 m δ r)).Realization := by
      refine contractibleSpace_restrict_stepLinkComplex_of_apex hp_mem fun y hy ↦
        intL1Dist_lastAxisPoint_le fun _ ↦ ?_
      have her : Finset.univ.erase (Fin.last 1) = ({0} : Finset (Fin 2)) := by decide
      rw [her, Finset.sum_singleton]
      have h0 := (mem_leHalfFloorSet_iff.mp hy) 0
      have hfl_le : halfFloor r ≤ r - 1 := by rw [halfFloor_def]; omega
      omega
    exact e.contractibleSpace
  · have hlast0 := last_eq_zero_of_delta_last_ge (r := r) (not_lt.mp hlast)
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_1 : y₀ 1 = 0 := hlast0 ⟨y₀, hy₀⟩
    have hy₀_0 : 0 < y₀ 0 := pos_of_antiLexLt_zero_of_forall_gt_eq_zero
      (mem_stepLinkSet_iff.mp hy₀).2.1
      (fun h0 ↦ (mem_stepLinkSet_iff.mp hy₀).2.1.ne.symm
        (funext fun i ↦ by fin_cases i <;> [exact h0; exact hy₀_1]))
      fun j hj ↦ by have : j = 1 := Fin.ext (by omega); subst this; exact hy₀_1
    have hδ0 : δ 0 < (m : ℤ) := by
      have hle := (mem_gridBoxSet_iff.mp (mem_stepLinkSet_iff.mp hy₀).1 0).2
      simp only [Pi.add_apply] at hle; omega
    have he0_step := intAxisPoint_mem_stepLinkSet hδ hδ0 (by omega : 1 ≤ r)
    refine contractibleSpace_stepLinkComplex_of_apex
      (v := ⟨intAxisPoint 2 0 1, he0_step⟩) fun y ↦ ?_
    have hy1 : y.1 1 = 0 := hlast0 y
    have hy0 : 0 < y.1 0 := pos_of_antiLexLt_zero_of_forall_gt_eq_zero
      (mem_stepLinkSet_iff.mp y.2).2.1
      (fun h0 ↦ (mem_stepLinkSet_iff.mp y.2).2.1.ne.symm
        (funext fun i ↦ by fin_cases i <;> [exact h0; exact hy1]))
      fun j hj ↦ by have : j = 1 := Fin.ext (by omega); subst this; exact hy1
    have hnorm := (mem_stepLinkSet_iff.mp y.2).2.2
    have hcast : (intL1Dist y.1 (intAxisPoint 2 0 1) : ℤ) ≤ (intL1Norm y.1 : ℤ) := by
      rw [natCast_intL1Dist, natCast_intL1Norm, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [intAxisPoint_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        sub_zero, hy1, abs_zero, add_zero]
      rw [abs_of_nonneg (by omega : 0 ≤ y.1 0 - 1), abs_of_nonneg (by omega : 0 ≤ y.1 0)]
      omega
    dsimp only; omega

private lemma contractibleSpace_stepLinkComplex_three {m r : ℕ} {δ : Fin 3 → ℤ}
    (hδ : δ ∈ gridBoxSet 3 m) (hr : 3 ≤ r) (hne : (stepLinkSet 3 m δ r).Nonempty) :
    ContractibleSpace (stepLinkComplex 3 m δ r).Realization := by
  by_cases hlast : δ (Fin.last 2) < (m : ℤ)
  · obtain ⟨e⟩ := homotopyEquiv_stepLinkComplex_pairHalfCeilSet hδ hr
    have hp_step := intAxisPoint_mem_stepLinkSet hδ hlast (by omega : 1 ≤ r)
    have hfl : 1 ≤ halfFloor r := by rw [halfFloor_def]; omega
    have hcl : 2 ≤ halfCeil r := by rw [halfCeil_def]; omega
    have hp_mem : (⟨intAxisPoint 3 (Fin.last 2) 1, hp_step⟩ : stepLinkSet 3 m δ r) ∈
        pairHalfCeilSet 3 m δ r := mem_pairHalfCeilSet_iff.mpr ⟨fun i ↦ by
      dsimp only; rw [intAxisPoint_apply]; split_ifs <;> norm_num; omega, fun j k _ ↦ by
      dsimp only; rw [intAxisPoint_apply, intAxisPoint_apply]; split_ifs <;> norm_num <;> omega⟩
    have hc : ContractibleSpace
        ((stepLinkComplex 3 m δ r).restrict (pairHalfCeilSet 3 m δ r)).Realization := by
      refine contractibleSpace_restrict_stepLinkComplex_of_apex hp_mem fun y hy ↦
        intL1Dist_lastAxisPoint_le fun _ ↦ ?_
      have her : Finset.univ.erase (Fin.last 2) = ({0, 1} : Finset (Fin 3)) := by decide
      rw [her, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      have hpair := (mem_pairHalfCeilSet_iff.mp hy).2 0 1 (by decide)
      have hcl_le : halfCeil r ≤ r - 1 := by rw [halfCeil_def]; omega
      omega
    exact e.contractibleSpace
  · have hlast0 := last_eq_zero_of_delta_last_ge (r := r) (not_lt.mp hlast)
    obtain ⟨x₀, hx₀⟩ := hne
    have hne' : (stepLinkSet 2 m (Fin.init δ) r).Nonempty :=
      ⟨Fin.init x₀, init_mem_stepLinkSet hx₀ (hlast0 ⟨x₀, hx₀⟩)⟩
    have hδ' : Fin.init δ ∈ gridBoxSet 2 m := mem_gridBoxSet_iff.mpr fun i ↦
      by simpa only [Fin.init_def] using mem_gridBoxSet_iff.mp hδ i.castSucc
    let _ := contractibleSpace_stepLinkComplex_two hδ' (by omega) hne'
    exact (stepLinkComplexLastZeroHomeomorph hδ hlast0).contractibleSpace

private lemma contractibleSpace_stepLinkComplex_four {m r : ℕ} {δ : Fin 4 → ℤ}
    (hδ : δ ∈ gridBoxSet 4 m) (hr : 4 ≤ r) (hne : (stepLinkSet 4 m δ r).Nonempty) :
    ContractibleSpace (stepLinkComplex 4 m δ r).Realization := by
  by_cases hlast : δ (Fin.last 3) < (m : ℤ)
  · obtain ⟨e⟩ := homotopyEquiv_stepLinkComplex_tripleBoundSet (le_refl 4) hr hδ
    have hp_step := intAxisPoint_mem_stepLinkSet hδ hlast (by omega : 1 ≤ r)
    have hfl : 2 ≤ halfFloor r := by rw [halfFloor_def]; omega
    have hcl : 2 ≤ halfCeil r := by rw [halfCeil_def]; omega
    have hp_mem : (⟨intAxisPoint 4 (Fin.last 3) 1, hp_step⟩ : stepLinkSet 4 m δ r) ∈
        tripleBoundSet 4 m δ r := mem_tripleBoundSet_iff.mpr ⟨mem_ltHalfFloorSet_iff.mpr
      ⟨fun i ↦ by dsimp only; rw [intAxisPoint_apply]; split_ifs <;> norm_num <;> omega,
       fun j k _ ↦ by
        dsimp only; rw [intAxisPoint_apply, intAxisPoint_apply]
        split_ifs <;> norm_num <;> omega⟩,
      fun S _ ↦ by
        have hle : ∑ i ∈ S, |intAxisPoint 4 (Fin.last 3) 1 i| ≤ (1 : ℤ) := by
          have h1 : ∑ i ∈ S, |intAxisPoint 4 (Fin.last 3) 1 i| ≤
              (intL1Norm (intAxisPoint 4 (Fin.last 3) 1) : ℤ) := by
            rw [natCast_intL1Norm]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun _ _ _ ↦ abs_nonneg _
          rw [intL1Norm_intAxisPoint] at h1; exact h1.trans (by decide)
        exact hle.trans_lt (by omega)⟩
    have hc : ContractibleSpace
        ((stepLinkComplex 4 m δ r).restrict (tripleBoundSet 4 m δ r)).Realization := by
      refine contractibleSpace_restrict_stepLinkComplex_of_apex hp_mem fun y hy ↦
        intL1Dist_lastAxisPoint_le fun _ ↦ ?_
      have hcard : (Finset.univ.erase (Fin.last 3) : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      exact ((mem_tripleBoundSet_iff.mp hy).2 (Finset.univ.erase (Fin.last 3)) hcard).le
    exact e.contractibleSpace
  · have hlast0 := last_eq_zero_of_delta_last_ge (r := r) (not_lt.mp hlast)
    obtain ⟨x₀, hx₀⟩ := hne
    have hne' : (stepLinkSet 3 m (Fin.init δ) r).Nonempty :=
      ⟨Fin.init x₀, init_mem_stepLinkSet hx₀ (hlast0 ⟨x₀, hx₀⟩)⟩
    have hδ' : Fin.init δ ∈ gridBoxSet 3 m := mem_gridBoxSet_iff.mpr fun i ↦
      by simpa only [Fin.init_def] using mem_gridBoxSet_iff.mp hδ i.castSucc
    let _ := contractibleSpace_stepLinkComplex_three hδ' (by omega) hne'
    exact (stepLinkComplexLastZeroHomeomorph hδ hlast0).contractibleSpace

private lemma contractibleSpace_stepLinkComplex_five {m r : ℕ} {δ : Fin 5 → ℤ}
    (hδ : δ ∈ gridBoxSet 5 m) (hr : 5 ≤ r) (hne : (stepLinkSet 5 m δ r).Nonempty) :
    ContractibleSpace (stepLinkComplex 5 m δ r).Realization := by
  by_cases hlast : δ (Fin.last 4) < (m : ℤ)
  · obtain ⟨e⟩ := homotopyEquiv_stepLinkComplex_quadBoundSet (by omega) hr hδ
    have hp_step := intAxisPoint_mem_stepLinkSet hδ hlast (by omega : 1 ≤ r)
    have hfl : 2 ≤ halfFloor r := by rw [halfFloor_def]; omega
    have hcl : 3 ≤ halfCeil r := by rw [halfCeil_def]; omega
    have hsum_le (S : Finset (Fin 5)) : ∑ i ∈ S, |intAxisPoint 5 (Fin.last 4) 1 i| ≤ (1 : ℤ) := by
      have hle : ∑ i ∈ S, |intAxisPoint 5 (Fin.last 4) 1 i| ≤
          (intL1Norm (intAxisPoint 5 (Fin.last 4) 1) : ℤ) := by
        rw [natCast_intL1Norm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _
      rw [intL1Norm_intAxisPoint] at hle; exact hle.trans (by decide)
    have hp_mem : (⟨intAxisPoint 5 (Fin.last 4) 1, hp_step⟩ : stepLinkSet 5 m δ r) ∈
        quadBoundSet 5 m δ r := mem_quadBoundSet_iff.mpr ⟨mem_tripleBoundSet_iff.mpr
      ⟨mem_ltHalfFloorSet_iff.mpr
        ⟨fun i ↦ by dsimp only; rw [intAxisPoint_apply]; split_ifs <;> norm_num <;> omega,
         fun j k _ ↦ by
          dsimp only; rw [intAxisPoint_apply, intAxisPoint_apply]
          split_ifs <;> norm_num <;> omega⟩,
       fun S _ ↦ (hsum_le S).trans_lt (by omega)⟩,
      fun S _ ↦ (hsum_le S).trans (by omega)⟩
    have hc : ContractibleSpace
        ((stepLinkComplex 5 m δ r).restrict (quadBoundSet 5 m δ r)).Realization := by
      refine contractibleSpace_restrict_stepLinkComplex_of_apex hp_mem fun y hy ↦
        intL1Dist_lastAxisPoint_le fun _ ↦ ?_
      have hcard : (Finset.univ.erase (Fin.last 4) : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      exact (mem_quadBoundSet_iff.mp hy).2 (Finset.univ.erase (Fin.last 4)) hcard
    exact e.contractibleSpace
  · have hlast0 := last_eq_zero_of_delta_last_ge (r := r) (not_lt.mp hlast)
    obtain ⟨x₀, hx₀⟩ := hne
    have hne' : (stepLinkSet 4 m (Fin.init δ) r).Nonempty :=
      ⟨Fin.init x₀, init_mem_stepLinkSet hx₀ (hlast0 ⟨x₀, hx₀⟩)⟩
    have hδ' : Fin.init δ ∈ gridBoxSet 4 m := mem_gridBoxSet_iff.mpr fun i ↦
      by simpa only [Fin.init_def] using mem_gridBoxSet_iff.mp hδ i.castSucc
    let _ := contractibleSpace_stepLinkComplex_four hδ' (by omega) hne'
    exact (stepLinkComplexLastZeroHomeomorph hδ hlast0).contractibleSpace

/-- For `2 ≤ n ≤ 5`, `n ≤ r`, `δ ∈ gridBoxSet n m`, and nonempty `stepLinkSet n m δ r`, the
step-link complex `stepLinkComplex n m δ r` is contractible. -/
theorem contractibleSpace_stepLinkComplex_of_le_five {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (hnr : n ≤ r)
    (hne : (stepLinkSet n m δ r).Nonempty) :
    ContractibleSpace (stepLinkComplex n m δ r).Realization := by
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact contractibleSpace_stepLinkComplex_two hδ hnr hne
  · exact contractibleSpace_stepLinkComplex_three hδ hnr hne
  · exact contractibleSpace_stepLinkComplex_four hδ hnr hne
  · exact contractibleSpace_stepLinkComplex_five hδ hnr hne

/-- For `2 ≤ n ≤ 5` and `n ≤ r`, the finite box Vietoris–Rips complex `boxRipsComplex n m r` is
contractible. -/
theorem contractibleSpace_boxRipsComplex_of_le_five {n m r : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (hnr : n ≤ r) : ContractibleSpace (boxRipsComplex n m r).Realization :=
  contractibleSpace_boxRipsComplex_of_forall_stepLinkComplex fun _ hδ hne ↦
    contractibleSpace_stepLinkComplex_of_le_five hδ hn2 hn5 hnr
      (nonempty_stepLinkSet hδ hne (by omega))

/-- For `n ≤ 5` and `n ≤ r`, the integer-lattice Vietoris–Rips complex `intRipsComplex n r` is
contractible. -/
theorem contractibleSpace_intRipsComplex_of_le_five {n r : ℕ} (hn5 : n ≤ 5) (hnr : n ≤ r) :
    ContractibleSpace (intRipsComplex n r).Realization := by
  by_cases hn0 : n = 0
  · subst hn0
    exact zaremskyRipsContractibilityConjectureAt_iff_intRipsComplex.mp
      zaremskyRipsContractibilityConjectureAt_zero r hnr
  · by_cases hn1 : n = 1
    · subst hn1
      exact zaremskyRipsContractibilityConjectureAt_iff_intRipsComplex.mp
        zaremskyRipsContractibilityConjectureAt_one r hnr
    · exact contractibleSpace_intRipsComplex_of_forall_boxRipsComplex fun _ _ ↦
        contractibleSpace_boxRipsComplex_of_le_five (by omega) hn5 hnr

/-- Zaremsky's contractibility conjecture holds in all dimensions `n ≤ 5`. -/
theorem zaremskyRipsContractibilityConjectureAt_of_le_five {n : ℕ} (hn5 : n ≤ 5) :
    ZaremskyRipsContractibilityConjectureAt n :=
  zaremskyRipsContractibilityConjectureAt_iff_intRipsComplex.mpr fun _ hnr ↦
    contractibleSpace_intRipsComplex_of_le_five hn5 hnr

/-- Metric Vietoris–Rips form of contractibility on `PiLp 1 (fun _ : Fin n ↦ ℤ)` for `n ≤ 5`
and `n ≤ r`. -/
theorem contractibleSpace_vietorisRipsComplexLE_of_le_five {n r : ℕ} (hn5 : n ≤ 5) (hnr : n ≤ r) :
    ContractibleSpace (AbstractSimplicialComplex.vietorisRipsComplexLE
      (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization := by
  let _ := contractibleSpace_intRipsComplex_of_le_five hn5 hnr
  exact (intRipsRealizationHomeomorphVietorisRipsLE n r).symm.contractibleSpace

/-! ### 4. Contractibility for $n = 6$, $r \ge 10$ (Theorems 3.16 and 1.3) -/

/-- For `r ≥ 10`, `δ ∈ gridBoxSet 6 m`, and nonempty `stepLinkSet 6 m δ r`, the step-link
complex `stepLinkComplex 6 m δ r` is contractible. -/
theorem contractibleSpace_stepLinkComplex_six {m r : ℕ} {δ : Fin 6 → ℤ} (hδ : δ ∈ gridBoxSet 6 m)
    (hr : 10 ≤ r) (hne : (stepLinkSet 6 m δ r).Nonempty) :
    ContractibleSpace (stepLinkComplex 6 m δ r).Realization := by
  by_cases hlast : δ (Fin.last 5) < (m : ℤ)
  · obtain ⟨e⟩ := homotopyEquiv_stepLinkComplex_strictQuadSupportSet (by omega) (by omega) hr hδ
    have hfl : 5 ≤ halfFloor r := by rw [halfFloor_def]; omega
    have hcl : 5 ≤ halfCeil r := by rw [halfCeil_def]; omega
    have hmem_of_norm : ∀ (x : stepLinkSet 6 m δ r), intL1Norm x.1 ≤ 2 →
        x ∈ strictQuadSupportSet 6 m δ r := fun x hnorm ↦ by
      refine mem_strictQuadSupportSet_iff.mpr ⟨mem_ltHalfFloorSet_iff.mpr ⟨fun i ↦ ?_,
        fun j k _ ↦ ?_⟩, ?_⟩
      · have := natAbs_le_intLInfNorm x.1 i
        have := intLInfNorm_le_intL1Norm x.1
        rw [← Int.natCast_natAbs]; omega
      · have hj := natAbs_le_intLInfNorm x.1 j
        have hk := natAbs_le_intLInfNorm x.1 k
        have := intLInfNorm_le_intL1Norm x.1
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; omega
      · rintro ⟨S, _, hSsum, _⟩
        have hle : ∑ i ∈ S, |x.1 i| ≤ (intL1Norm x.1 : ℤ) := by
          rw [natCast_intL1Norm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ abs_nonneg _
        omega
    have hc : ContractibleSpace
        ((stepLinkComplex 6 m δ r).restrict (strictQuadSupportSet 6 m δ r)).Realization := by
      refine contractibleSpace_restrict_of_two_top_apex (l := 4) hδ (by omega) hlast
        (fun hmem ↦ hmem_of_norm ⟨_, hmem⟩ (by simp [intL1Norm_intAxisPoint]))
        (fun hmem ↦ hmem_of_norm ⟨_, hmem⟩ (by
          dsimp only
          exact (intL1Norm_add_le _ _).trans (by simp [intL1Norm_intAxisPoint])))
        fun x hxS h5 h4 ↦ ?_
      let T : Finset (Fin 6) :=
        (Finset.univ.erase (Fin.last 5)).erase (Fin.castSucc (Fin.last 4))
      have hTcard : T.card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
            ⟨Fin.castSucc_ne_last (Fin.last 4), Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hTout : ∀ s : Fin 6, s ∉ T → x.1 s = 0 := fun s hs ↦ by
        by_cases hs5 : s = Fin.last 5
        · exact hs5 ▸ h5
        · by_cases hs4 : s = Fin.castSucc (Fin.last 4)
          · exact hs4 ▸ h4
          · exact absurd (Finset.mem_erase.mpr ⟨hs4, Finset.mem_erase.mpr ⟨hs5, Finset.mem_univ s⟩⟩)
              hs
      by_contra hgt; push Not at hgt
      change (r : ℤ) - 2 < ∑ i ∈ T, |x.1 i| at hgt
      exact (mem_strictQuadSupportSet_iff.mp hxS).2 ⟨T, hTcard, by omega, hTout⟩
    exact e.contractibleSpace
  · have hlast0 := last_eq_zero_of_delta_last_ge (r := r) (not_lt.mp hlast)
    obtain ⟨x₀, hx₀⟩ := hne
    have hne' : (stepLinkSet 5 m (Fin.init δ) r).Nonempty :=
      ⟨Fin.init x₀, init_mem_stepLinkSet hx₀ (hlast0 ⟨x₀, hx₀⟩)⟩
    have hδ' : Fin.init δ ∈ gridBoxSet 5 m := mem_gridBoxSet_iff.mpr fun i ↦
      by simpa only [Fin.init_def] using mem_gridBoxSet_iff.mp hδ i.castSucc
    let _ := contractibleSpace_stepLinkComplex_five hδ' (by omega) hne'
    exact (stepLinkComplexLastZeroHomeomorph hδ hlast0).contractibleSpace

/-- For `r ≥ 10`, `boxRipsComplex 6 m r` is contractible. -/
theorem contractibleSpace_boxRipsComplex_six {m r : ℕ} (hr : 10 ≤ r) :
    ContractibleSpace (boxRipsComplex 6 m r).Realization :=
  contractibleSpace_boxRipsComplex_of_forall_stepLinkComplex fun _ hδ hne ↦
    contractibleSpace_stepLinkComplex_six hδ hr (nonempty_stepLinkSet hδ hne (by omega))

/-- For `r ≥ 10`, `intRipsComplex 6 r` is contractible. -/
theorem contractibleSpace_intRipsComplex_six {r : ℕ} (hr : 10 ≤ r) :
    ContractibleSpace (intRipsComplex 6 r).Realization :=
  contractibleSpace_intRipsComplex_of_forall_boxRipsComplex fun _ _ ↦
    contractibleSpace_boxRipsComplex_six hr

/-- Metric Vietoris–Rips form of contractibility on `PiLp 1 (fun _ : Fin 6 ↦ ℤ)` for `r ≥ 10`. -/
theorem contractibleSpace_vietorisRipsComplexLE_six {r : ℕ} (hr : 10 ≤ r) :
    ContractibleSpace (AbstractSimplicialComplex.vietorisRipsComplexLE
      (PiLp 1 (fun _ : Fin 6 ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization := by
  let _ := contractibleSpace_intRipsComplex_six hr
  exact (intRipsRealizationHomeomorphVietorisRipsLE 6 r).symm.contractibleSpace

/-! ### 5. Counterexample to Literal Theorem 4.13 Without $n \ge 3$ -/

/-- At `n = 2` and `m = 3`, `boxRipsComplex 2 3 2` is contractible, so it cannot be homotopy
equivalent to `TopCat.sphereBouquet ν 3` for any `ν ≥ (3 - 2) ^ 3 = 1`. -/
theorem not_homotopyEquiv_boxRipsComplex_two_three_sphereBouquet :
    ∀ ν : ℕ, (3 - 2) ^ 3 ≤ ν →
      ¬ Nonempty ((boxRipsComplex 2 3 2).Realization ≃ₕ TopCat.sphereBouquet ν 3) := by
  intro ν hν ⟨e⟩
  let _ := contractibleSpace_boxRipsComplex_of_le_five (n := 2) (m := 3) (r := 2)
    (by omega) (by omega) (by omega)
  exact TopCat.not_contractibleSpace_sphereBouquet_of_pos (by omega : 1 ≤ ν) (by omega : 1 ≤ 3)
    e.symm.contractibleSpace

/-! ### 6. Section 5 Reduction Conjecture (`conj:future`) and Conditional Proof -/

/-- Vertex subset in the Section 5 reduction conjecture: `|x i| < ⌊r / 2⌋` for all `i`, and
`∑ i ∈ S, |x i| ≤ r - 2` for every `(n - 2)`-element subset `S ⊆ Fin n`. -/
def futureReducedSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | (∀ i : Fin n, |x.1 i| < (halfFloor r : ℤ)) ∧
    ∀ S : Finset (Fin n), S.card = n - 2 → ∑ i ∈ S, |x.1 i| ≤ (r : ℤ) - 2}

theorem futureReducedSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    futureReducedSet n m δ r = {x | (∀ i : Fin n, |x.1 i| < (halfFloor r : ℤ)) ∧
      ∀ S : Finset (Fin n), S.card = n - 2 → ∑ i ∈ S, |x.1 i| ≤ (r : ℤ) - 2} := by rfl

@[simp, grind =] theorem mem_futureReducedSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} : x ∈ futureReducedSet n m δ r ↔
      (∀ i : Fin n, |x.1 i| < (halfFloor r : ℤ)) ∧
        ∀ S : Finset (Fin n), S.card = n - 2 → ∑ i ∈ S, |x.1 i| ≤ (r : ℤ) - 2 := by rfl

/-- Literal step-link reduction conjecture for all `r ≥ n ≥ 2`, `m > 0`, and
`α + 1 < (m + 1) ^ n`. -/
def FutureStepLinkReductionConjecture : Prop :=
  ∀ (n m r α : ℕ), 2 ≤ n → n ≤ r → 0 < m → ∀ (hα : α + 1 < (m + 1) ^ n),
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).restrict
        (futureReducedSet n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r)).Realization)

lemma futureStepLinkReductionConjecture_def :
    FutureStepLinkReductionConjecture =
      (∀ (n m r α : ℕ), 2 ≤ n → n ≤ r → 0 < m → ∀ (hα : α + 1 < (m + 1) ^ n),
        Nonempty ((stepLinkComplex n m
            (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).Realization ≃ₕ
          ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).restrict
            (futureReducedSet n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r)).Realization)) := by
  rfl

@[simp] theorem futureStepLinkReductionConjecture_iff :
    FutureStepLinkReductionConjecture ↔
      ∀ (n m r α : ℕ), 2 ≤ n → n ≤ r → 0 < m → ∀ (hα : α + 1 < (m + 1) ^ n),
        Nonempty ((stepLinkComplex n m
            (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).Realization ≃ₕ
          ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).restrict
            (futureReducedSet n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r)).Realization) := by
  rfl

/-- Repaired step-link reduction conjecture with the scale restriction `4 ≤ r` so `⌊r / 2⌋ ≥ 2`. -/
def FutureStepLinkReductionConjectureGeFour : Prop :=
  ∀ (n m r α : ℕ), 2 ≤ n → n ≤ r → 4 ≤ r → 0 < m → ∀ (hα : α + 1 < (m + 1) ^ n),
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).restrict
        (futureReducedSet n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r)).Realization)

lemma futureStepLinkReductionConjectureGeFour_def :
    FutureStepLinkReductionConjectureGeFour =
      (∀ (n m r α : ℕ), 2 ≤ n → n ≤ r → 4 ≤ r → 0 < m → ∀ (hα : α + 1 < (m + 1) ^ n),
        Nonempty ((stepLinkComplex n m
            (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).Realization ≃ₕ
          ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).restrict
            (futureReducedSet n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r)).Realization)) := by
  rfl

@[simp] theorem futureStepLinkReductionConjectureGeFour_iff :
    FutureStepLinkReductionConjectureGeFour ↔
      ∀ (n m r α : ℕ), 2 ≤ n → n ≤ r → 4 ≤ r → 0 < m → ∀ (hα : α + 1 < (m + 1) ^ n),
        Nonempty ((stepLinkComplex n m
            (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).Realization ≃ₕ
          ((stepLinkComplex n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r).restrict
            (futureReducedSet n m (boxVertexAt n m α (Nat.lt_of_succ_lt hα)) r)).Realization) := by
  rfl

/-- Disproof of the literal `r ≥ n ≥ 2` step-link reduction conjecture at `n = 2, r = 2, m = 1,
α = 0`: `stepLinkComplex` is nonempty (in fact contractible), whereas `⌊2 / 2⌋ = 1` forces every
point in `futureReducedSet` to be `0`, contradicting `0 ≺ x`. -/
theorem not_futureStepLinkReductionConjecture : ¬ FutureStepLinkReductionConjecture := by
  intro hconj
  have hα : 0 + 1 < (1 + 1) ^ 2 := by decide
  obtain ⟨e⟩ := hconj 2 1 2 0 (by omega) (by omega) (by omega) hα
  let δ := boxVertexAt 2 1 0 (Nat.lt_of_succ_lt hα)
  have hδ_ne : δ ≠ (fun _ : Fin 2 ↦ ((1 : ℕ) : ℤ)) := by
    rw [← boxVertexAt_last 2 1]
    intro hEq
    have := (boxVertexAt_inj (Nat.lt_of_succ_lt hα) _).mp hEq
    omega
  have hc : ContractibleSpace (stepLinkComplex 2 1 δ 2).Realization :=
    contractibleSpace_stepLinkComplex_two (boxVertexAt_mem_gridBoxSet _) (le_refl 2)
      (nonempty_stepLinkSet (boxVertexAt_mem_gridBoxSet _) hδ_ne (by omega))
  let pt : (stepLinkComplex 2 1 δ 2).Realization := hc.hequiv_unit.some.symm ()
  let z := e pt
  have hsupp : z.1.support ∈ (stepLinkComplex 2 1 δ 2).restrict (futureReducedSet 2 1 δ 2) :=
    AbstractSimplicialComplex.support_mem _ z
  obtain ⟨u, _⟩ := (mem_restrict_stepLinkComplex_iff.mp hsupp).1
  have hu_lt := (mem_futureReducedSet_iff.mp u.2).1
  have hfl2 : halfFloor 2 = 1 := by rw [halfFloor_def]
  have hu0 : u.1.1 = 0 := funext fun i ↦ by
    have hi := hu_lt i; rw [hfl2] at hi
    exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  exact antiLexLt_irrefl 0 (hu0 ▸ (mem_stepLinkSet_iff.mp u.1.2).2.1)

/-- Assuming the repaired Section 5 reduction conjecture (`r ≥ 4`), Zaremsky's contractibility
conjecture holds in all dimensions `n`. -/
theorem zaremskyRipsContractibilityConjecture_of_futureStepLinkReductionConjectureGeFour
    (h : FutureStepLinkReductionConjectureGeFour) : ZaremskyRipsContractibilityConjecture := by
  have hstep : ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ, n ≤ r → ∀ m : ℕ, 0 < m →
      ∀ δ : Fin n → ℤ, δ ∈ gridBoxSet n m → δ ≠ (fun _ ↦ (m : ℤ)) →
        ContractibleSpace (stepLinkComplex n m δ r).Realization := by
    intro n
    induction n with
    | zero => intro hn2; omega
    | succ k ih =>
      intro hn2 r hnr m hm δ hδ hδ_ne
      by_cases hk5 : k + 1 ≤ 5
      · exact contractibleSpace_stepLinkComplex_of_le_five hδ hn2 hk5 hnr
          (nonempty_stepLinkSet hδ hδ_ne (by omega))
      · obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 1 := ⟨k - 1, by omega⟩
        by_cases hlast : δ (Fin.last (l + 1)) < (m : ℤ)
        · obtain ⟨α, hα, hδ_eq⟩ := exists_boxVertexAt_of_mem_gridBoxSet hδ
          have hα' : α < (m + 1) ^ (l + 2) := hα
          have hα_succ : α + 1 < (m + 1) ^ (l + 2) := by
            have hne_last : α ≠ (m + 1) ^ (l + 2) - 1 := by
              intro hEq; apply hδ_ne; rw [← hδ_eq, ← boxVertexAt_last (l + 2) m]
              exact (boxVertexAt_inj hα' _).mpr hEq
            omega
          obtain ⟨e⟩ := h (l + 2) m r α (by omega) hnr (by omega) hm hα_succ
          have hδ_eq' : boxVertexAt (l + 2) m α (Nat.lt_of_succ_lt hα_succ) = δ := hδ_eq
          rw [hδ_eq'] at e
          have hfl : 3 ≤ halfFloor r := by rw [halfFloor_def]; omega
          have hmem_of_norm : ∀ (x : stepLinkSet (l + 2) m δ r), intL1Norm x.1 ≤ 2 →
              x ∈ futureReducedSet (l + 2) m δ r := fun x hnorm ↦
            mem_futureReducedSet_iff.mpr ⟨fun i ↦ by
              have := natAbs_le_intLInfNorm x.1 i
              have := intLInfNorm_le_intL1Norm x.1
              rw [← Int.natCast_natAbs]; omega,
            fun S _ ↦ by
              have hle : ∑ i ∈ S, |x.1 i| ≤ (intL1Norm x.1 : ℤ) := by
                rw [natCast_intL1Norm]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  fun _ _ _ ↦ abs_nonneg _
              omega⟩
          have hc : ContractibleSpace
              ((stepLinkComplex (l + 2) m δ r).restrict
                (futureReducedSet (l + 2) m δ r)).Realization := by
            refine contractibleSpace_restrict_of_two_top_apex (l := l) hδ (by omega) hlast
              (fun hmem ↦ hmem_of_norm ⟨_, hmem⟩ (by simp [intL1Norm_intAxisPoint]))
              (fun hmem ↦ hmem_of_norm ⟨_, hmem⟩ (by
                dsimp only
                exact (intL1Norm_add_le _ _).trans (by simp [intL1Norm_intAxisPoint])))
              fun x hxS _ _ ↦ ?_
            let T := (Finset.univ.erase (Fin.last (l + 1))).erase (Fin.castSucc (Fin.last l))
            have hTcard : T.card = l + 2 - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
                  ⟨Fin.castSucc_ne_last (Fin.last l), Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
              omega
            exact (mem_futureReducedSet_iff.mp hxS).2 T hTcard
          exact e.contractibleSpace
        · have hlast0 := last_eq_zero_of_delta_last_ge (r := r) (not_lt.mp hlast)
          have hδ' : Fin.init δ ∈ gridBoxSet (l + 1) m := mem_gridBoxSet_iff.mpr fun i ↦
            by simpa only [Fin.init_def] using mem_gridBoxSet_iff.mp hδ i.castSucc
          have hδ'_ne : Fin.init δ ≠ (fun _ ↦ (m : ℤ)) := by
            intro hEq; apply hδ_ne; ext i
            refine Fin.lastCases ?_ ?_ i
            · exact le_antisymm (mem_gridBoxSet_iff.mp hδ (Fin.last (l + 1))).2 (not_lt.mp hlast)
            · intro j; simpa only [Fin.init_def] using congrFun hEq j
          let _ := ih (by omega) r (by omega) m hm (Fin.init δ) hδ' hδ'_ne
          exact (stepLinkComplexLastZeroHomeomorph hδ hlast0).contractibleSpace
  refine zaremskyRipsContractibilityConjecture_iff.mpr fun n ↦ ?_
  by_cases hn5 : n ≤ 5
  · exact zaremskyRipsContractibilityConjectureAt_of_le_five hn5
  · refine zaremskyRipsContractibilityConjectureAt_iff_intRipsComplex.mpr fun r hnr ↦ ?_
    exact contractibleSpace_intRipsComplex_of_forall_boxRipsComplex fun m hm ↦
      contractibleSpace_boxRipsComplex_of_forall_stepLinkComplex fun δ hδ hne ↦
        hstep n (by omega) r hnr m hm δ hδ hne

end

end Papers.arxiv_2511_04238
