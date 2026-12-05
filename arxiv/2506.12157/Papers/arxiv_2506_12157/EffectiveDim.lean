module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.SymmDiff

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetSemiring

/-!
# Effective Dimensionality of Quantities-of-Interest Maps

This module formalizes the measure-theoretic dimension-reduction theory for quantities-of-interest
(QoI) maps under standard Lean axioms:

* Coordinate open-closed boxes (`boxIoc`), generalized rectangles (`IsGenRect`), and
  piecewise-affine maps (`IsPiecewiseAffine`, `IsPiecewiseAffineRankOn`) on `Fin n → ℝ`.
* Finite disjoint box approximation in symmetric-difference measure for products of locally finite
  measures on `Fin n → ℝ` (`exists_finset_boxIoc_measure_symmDiff_lt`).
* Exact linear rank reduction (`linear_local_inverse_exact`) for any `m × n` real matrix `J`.
* Local inverse event approximation (`thm_local_inverse`), the `r = 0` preconnected open-domain
  variant (`thm_local_inverse_zero_of_isPreconnected`), and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory Set
open scoped Matrix symmDiff ENNReal Topology

/-! ## 1. Generalized rectangles and piecewise-affine maps -/

/-- Open-closed coordinate box `∏ i, (a i, b i]` in `Fin d → ℝ`. (Unlike `Set.Ioc a b` under the
pointwise order on functions, `boxIoc` enforces strict lower bounds on every coordinate.) -/
def boxIoc {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioc (a i) (b i)

theorem boxIoc_def {d : ℕ} :
    (boxIoc : (Fin d → ℝ) → (Fin d → ℝ) → Set (Fin d → ℝ)) =
      fun a b ↦ Set.univ.pi fun i ↦ Set.Ioc (a i) (b i) := by
  ext a b x; simp [boxIoc]

@[simp]
theorem mem_boxIoc_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ boxIoc a b ↔ ∀ i, a i < x i ∧ x i ≤ b i := by
  simp [boxIoc]

@[simp]
theorem boxIoc_nonempty_iff {d : ℕ} {a b : Fin d → ℝ} :
    (boxIoc a b).Nonempty ↔ ∀ i, a i < b i := by
  simp [boxIoc, Set.univ_pi_nonempty_iff]

@[simp]
theorem boxIoc_eq_empty_iff {d : ℕ} {a b : Fin d → ℝ} :
    boxIoc a b = ∅ ↔ ∃ i, b i ≤ a i := by
  rw [← Set.not_nonempty_iff_eq_empty, boxIoc_nonempty_iff]; simp

theorem boxIoc_inter {d : ℕ} (a₁ b₁ a₂ b₂ : Fin d → ℝ) :
    boxIoc a₁ b₁ ∩ boxIoc a₂ b₂ =
      boxIoc (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) := by
  ext x; simp only [Set.mem_inter_iff, mem_boxIoc_iff, max_lt_iff, le_min_iff]; aesop

theorem measurableSet_boxIoc {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (boxIoc a b) := by
  rw [boxIoc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- A generalized rectangle in `Fin d → ℝ` is a Cartesian product of real intervals
(`Ioc`, `Icc`, `Ioo`, or `Ico`). -/
def IsGenRect {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∃ I : Fin d → Set ℝ,
    (∀ i, ∃ a b : ℝ,
      I i = Set.Ioc a b ∨ I i = Set.Icc a b ∨ I i = Set.Ioo a b ∨ I i = Set.Ico a b) ∧
    S = Set.univ.pi I

theorem isGenRect_iff {d : ℕ} (S : Set (Fin d → ℝ)) :
    IsGenRect S ↔
      ∃ I : Fin d → Set ℝ,
        (∀ i, ∃ a b : ℝ,
          I i = Set.Ioc a b ∨ I i = Set.Icc a b ∨ I i = Set.Ioo a b ∨ I i = Set.Ico a b) ∧
        S = Set.univ.pi I :=
  Iff.rfl

@[simp]
theorem boxIoc_isGenRect {d : ℕ} (a b : Fin d → ℝ) : IsGenRect (boxIoc a b) :=
  ⟨fun i ↦ Set.Ioc (a i) (b i), fun i ↦ ⟨a i, b i, Or.inl rfl⟩, rfl⟩

theorem measurableSet_of_isGenRect {d : ℕ} {S : Set (Fin d → ℝ)} (hS : IsGenRect S) :
    MeasurableSet S := by
  rcases hS with ⟨I, hI, rfl⟩
  refine MeasurableSet.univ_pi fun i ↦ ?_
  rcases hI i with ⟨a, b, h | h | h | h⟩ <;> rw [h]
  exacts [measurableSet_Ioc, measurableSet_Icc, measurableSet_Ioo, measurableSet_Ico]

/-- A map `f : (Fin n → ℝ) → (Fin r → ℝ)` is piecewise affine if there exists a finite measurable
partition `P` of `Fin n → ℝ` on each piece of which `f` agrees with `A k *ᵥ x + c k`. -/
def IsPiecewiseAffine {n r : ℕ} (f : (Fin n → ℝ) → (Fin r → ℝ)) : Prop :=
  ∃ (K : ℕ) (P : Fin K → Set (Fin n → ℝ)) (A : Fin K → Matrix (Fin r) (Fin n) ℝ)
    (c : Fin K → (Fin r → ℝ)),
    (∀ k, MeasurableSet (P k)) ∧ (∀ x, ∃! k, x ∈ P k) ∧
      (∀ k, ∀ x ∈ P k, f x = A k *ᵥ x + c k)

theorem isPiecewiseAffine_iff {n r : ℕ} (f : (Fin n → ℝ) → (Fin r → ℝ)) :
    IsPiecewiseAffine f ↔
      ∃ (K : ℕ) (P : Fin K → Set (Fin n → ℝ)) (A : Fin K → Matrix (Fin r) (Fin n) ℝ)
        (c : Fin K → (Fin r → ℝ)),
        (∀ k, MeasurableSet (P k)) ∧ (∀ x, ∃! k, x ∈ P k) ∧
          (∀ k, ∀ x ∈ P k, f x = A k *ᵥ x + c k) :=
  Iff.rfl

/-- A map `f : (Fin n → ℝ) → (Fin r → ℝ)` is piecewise affine of rank `r` on active pieces
`A : Fin K → Set (Fin n → ℝ)` if the `A k` are pairwise disjoint measurable sets on each of which
`f` agrees with a rank-`r` affine map, and `f` vanishes outside `⋃ k, A k`. -/
def IsPiecewiseAffineRankOn {n r K : ℕ} (A : Fin K → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin r → ℝ)) : Prop :=
  (∀ k, MeasurableSet (A k)) ∧ Pairwise (fun j k ↦ Disjoint (A j) (A k)) ∧
  (∀ k, ∃ (M : Matrix (Fin r) (Fin n) ℝ) (v : Fin r → ℝ),
    M.rank = r ∧ ∀ x ∈ A k, f x = M *ᵥ x + v) ∧
  (∀ x ∉ ⋃ k, A k, f x = 0)

theorem isPiecewiseAffineRankOn_iff {n r K : ℕ} (A : Fin K → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin r → ℝ)) :
    IsPiecewiseAffineRankOn A f ↔
      (∀ k, MeasurableSet (A k)) ∧ Pairwise (fun j k ↦ Disjoint (A j) (A k)) ∧
      (∀ k, ∃ (M : Matrix (Fin r) (Fin n) ℝ) (v : Fin r → ℝ),
        M.rank = r ∧ ∀ x ∈ A k, f x = M *ᵥ x + v) ∧
      (∀ x ∉ ⋃ k, A k, f x = 0) :=
  Iff.rfl

theorem IsPiecewiseAffineRankOn.isPiecewiseAffine {n r K : ℕ} {A : Fin K → Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin r → ℝ)} (hf : IsPiecewiseAffineRankOn A f) :
    IsPiecewiseAffine f := by
  classical
  rcases hf with ⟨hA_meas, hA_disj, hA_aff, hA_zero⟩
  choose M v _ hMv using hA_aff
  let P : Fin (K + 1) → Set (Fin n → ℝ) := Fin.lastCases (⋃ k, A k)ᶜ A
  refine ⟨K + 1, P, Fin.lastCases 0 M, Fin.lastCases 0 v, ?_, fun x ↦ ?_, ?_⟩
  · intro k; dsimp only [P]; induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact (MeasurableSet.iUnion hA_meas).compl
    | cast i => rw [Fin.lastCases_castSucc]; exact hA_meas i
  · by_cases hx : x ∈ ⋃ k, A k
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      refine ⟨Fin.castSucc k, by simpa [P] using hk, fun j hj ↦ ?_⟩
      induction j using Fin.lastCases with
      | last => simp only [P, Fin.lastCases_last] at hj; exact False.elim (hj hx)
      | cast k' =>
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj fun h ↦ hne (congrArg Fin.castSucc h))
          (by simpa [P] using hj) hk
    · refine ⟨Fin.last K, by simpa [P] using hx, fun j hj ↦ ?_⟩
      induction j using Fin.lastCases with
      | last => rfl
      | cast k => exact False.elim (hx (Set.mem_iUnion_of_mem k (by simpa [P] using hj)))
  · intro k x hx; induction k using Fin.lastCases with
    | last => simp [hA_zero x (by simpa [P] using hx)]
    | cast k => simpa using hMv k x (by simpa [P] using hx)

theorem IsPiecewiseAffine.measurable {n r : ℕ} {f : (Fin n → ℝ) → (Fin r → ℝ)}
    (hf : IsPiecewiseAffine f) : Measurable f := by
  rcases hf with ⟨K, P, A, c, hP_meas, hP_part, hP_eq⟩
  refine fun s hs ↦ ?_
  have hpre : f ⁻¹' s = ⋃ k : Fin K, P k ∩ (fun x ↦ A k *ᵥ x + c k) ⁻¹' s := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨k, hk, _⟩ := hP_part x
      exact Set.mem_iUnion.mpr ⟨k, hk, by simpa [hP_eq k x hk] using hx⟩
    · obtain ⟨k, hk, hxs⟩ := Set.mem_iUnion.mp hx
      simpa [Set.mem_preimage, hP_eq k x hk] using hxs
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hP_meas k).inter (hs.preimage
    ((A k).mulVecLin.continuous_of_finiteDimensional.add continuous_const).measurable)

/-! ## 2. Product-measure approximation by disjoint boxes -/

private def boxFamily (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  insert ∅ {S : Set (Fin n → ℝ) | ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ S = boxIoc a b}

private lemma boxIoc_mem_boxFamily {n : ℕ} (a b : Fin n → ℝ) : boxIoc a b ∈ boxFamily n := by
  by_cases h : ∀ i, a i < b i
  · exact Set.mem_insert_of_mem _ ⟨a, b, h, rfl⟩
  · push Not at h; rw [boxIoc_eq_empty_iff.mpr h]; exact Set.mem_insert _ _

private def diffPieceBox {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → ℝ) (i : Fin n) (side : Bool) :
    Set (Fin n → ℝ) :=
  boxIoc
    (fun j ↦ if j < i then max (a₁ j) (a₂ j)
      else if j = i then (if side then max (a₁ i) (b₂ i) else a₁ i) else a₁ j)
    (fun j ↦ if j < i then min (b₁ j) (b₂ j)
      else if j = i then (if side then b₁ i else min (b₁ i) (a₂ i)) else b₁ j)

private lemma mem_diffPieceBox_iff {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n → ℝ}
    {i : Fin n} {side : Bool} {x : Fin n → ℝ} :
    x ∈ diffPieceBox a₁ b₁ a₂ b₂ i side ↔
      (∀ j, a₁ j < x j ∧ x j ≤ b₁ j) ∧ (∀ j < i, a₂ j < x j ∧ x j ≤ b₂ j) ∧
      (if side then b₂ i < x i else x i ≤ a₂ i) := by
  simp only [diffPieceBox, mem_boxIoc_iff]
  refine ⟨fun hx ↦ ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩, fun ⟨hx1, hx2, hx3⟩ j ↦ ?_⟩
  · have h := hx j; rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, max_lt_iff, le_min_iff] at h; exact ⟨h.1.1, h.2.1⟩
    · cases side <;> simp only [lt_self_iff_false, ↓reduceIte, Bool.false_eq_true,
        max_lt_iff, le_min_iff] at h
      exacts [⟨h.1, h.2.1⟩, ⟨h.1.1, h.2⟩]
    · simp only [not_lt_of_gt hgt, ↓reduceIte, ne_of_gt hgt] at h; exact h
  · have h := hx j; simp only [hj, ↓reduceIte, max_lt_iff, le_min_iff] at h; exact ⟨h.1.2, h.2.2⟩
  · have h := hx i; cases side <;> simp only [lt_self_iff_false, ↓reduceIte,
      Bool.false_eq_true, max_lt_iff, le_min_iff] at h
    exacts [h.2.2, h.1.2]
  · rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, max_lt_iff, le_min_iff]
      exact ⟨⟨(hx1 j).1, (hx2 j hlt).1⟩, ⟨(hx1 j).2, (hx2 j hlt).2⟩⟩
    · cases side <;> simp only [lt_self_iff_false, ↓reduceIte, Bool.false_eq_true,
        max_lt_iff, le_min_iff]
      exacts [⟨(hx1 j).1, ⟨(hx1 j).2, hx3⟩⟩, ⟨⟨(hx1 j).1, hx3⟩, (hx1 j).2⟩]
    · simp only [not_lt_of_gt hgt, ↓reduceIte, ne_of_gt hgt]; exact hx1 j

private lemma diffPieceBox_disjoint {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n → ℝ}
    (ha₂ : ∀ i, a₂ i < b₂ i) {p₁ p₂ : Fin n × Bool} (hne : p₁ ≠ p₂) :
    Disjoint (diffPieceBox a₁ b₁ a₂ b₂ p₁.1 p₁.2) (diffPieceBox a₁ b₁ a₂ b₂ p₂.1 p₂.2) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_diffPieceBox_iff] at hx₁ hx₂
  rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
  · have hm := hx₂.2.1 p₁.1 hlt
    cases hs : p₁.2 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx₁ <;>
      linarith [hm.1, hm.2]
  · have hside : p₁.2 ≠ p₂.2 := fun hs ↦ hne (Prod.ext heq hs)
    cases hs₁ : p₁.2 <;> cases hs₂ : p₂.2
    · exact absurd (hs₁.trans hs₂.symm) hside
    · simp only [hs₁, Bool.false_eq_true, ↓reduceIte] at hx₁
      simp only [hs₂, ← heq, ↓reduceIte] at hx₂; linarith [hx₁.2.2, hx₂.2.2, ha₂ p₁.1]
    · simp only [hs₁, ↓reduceIte] at hx₁
      simp only [hs₂, Bool.false_eq_true, ← heq, ↓reduceIte] at hx₂
      linarith [hx₁.2.2, hx₂.2.2, ha₂ p₁.1]
    · exact absurd (hs₁.trans hs₂.symm) hside
  · have hm := hx₁.2.1 p₂.1 hgt
    cases hs : p₂.2 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx₂ <;>
      linarith [hm.1, hm.2]

private lemma boxIoc_sdiff_eq_sUnion {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → ℝ) :
    boxIoc a₁ b₁ \ boxIoc a₂ b₂ =
      ⋃₀ ((Finset.univ.image (fun p : Fin n × Bool ↦
        diffPieceBox a₁ b₁ a₂ b₂ p.1 p.2) : Finset (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ))) := by
  classical
  ext x
  simp only [Set.mem_sdiff, mem_boxIoc_iff, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.sUnion_range, Set.mem_iUnion, Prod.exists]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun ⟨i, side, hx⟩ ↦ ?_⟩
  · let bad : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ (a₂ j < x j ∧ x j ≤ b₂ j)
    have hbad : bad.Nonempty := by
      obtain ⟨j, hj⟩ := not_forall.mp hx2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let i := bad.min' hbad
    have hi_bad : ¬ (a₂ i < x i ∧ x i ≤ b₂ i) := (Finset.mem_filter.mp (Finset.min'_mem bad hbad)).2
    have hj_good : ∀ j < i, a₂ j < x j ∧ x j ≤ b₂ j := fun j hji ↦ by
      by_contra hnb
      exact (not_le_of_gt hji)
        (Finset.min'_le bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnb⟩))
    rcases le_or_gt (x i) (a₂ i) with hle | hgt
    · exact ⟨i, false, mem_diffPieceBox_iff.mpr ⟨hx1, hj_good, by simpa using hle⟩⟩
    · exact ⟨i, true, mem_diffPieceBox_iff.mpr ⟨hx1, hj_good, by
        simpa using lt_of_not_ge fun hle' ↦ hi_bad ⟨hgt, hle'⟩⟩⟩
  · rw [mem_diffPieceBox_iff] at hx; refine ⟨hx.1, fun h2 ↦ ?_⟩
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
      linarith [(h2 i).1, (h2 i).2, hx.2.2]

private lemma isSetSemiring_boxFamily (n : ℕ) : IsSetSemiring (boxFamily n) where
  empty_mem := Set.mem_insert _ _
  inter_mem := by
    rintro s (rfl | ⟨a₁, b₁, -, rfl⟩) t (rfl | ⟨a₂, b₂, -, rfl⟩)
    · simp [boxFamily]
    · simp [boxFamily]
    · simp [boxFamily]
    · rw [boxIoc_inter]; exact boxIoc_mem_boxFamily _ _
  sdiff_eq_sUnion' := by
    rintro s (rfl | ⟨a₁, b₁, _, rfl⟩) t (rfl | ⟨a₂, b₂, ha₂, rfl⟩)
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{boxIoc a₁ b₁}, by simpa using boxIoc_mem_boxFamily a₁ b₁, by simp, by simp⟩
    · classical
      let I : Finset (Set (Fin n → ℝ)) :=
        Finset.univ.image fun p : Fin n × Bool ↦ diffPieceBox a₁ b₁ a₂ b₂ p.1 p.2
      refine ⟨I, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_, boxIoc_sdiff_eq_sUnion a₁ b₁ a₂ b₂⟩
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨p, -, rfl⟩
        exact boxIoc_mem_boxFamily _ _
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨p₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨p₂, -, rfl⟩
        exact diffPieceBox_disjoint ha₂ (fun h ↦ huv (by rw [h]))

private lemma measurableSpace_pi_eq_generateFrom_boxFamily (n : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (Fin n → ℝ)) =
      MeasurableSpace.generateFrom (boxFamily n) := by
  let C0 : Set (Set ℝ) := {s : Set ℝ | ∃ u v : ℝ, u ≤ v ∧ Set.Ioc u v = s}
  have hC0_gen : MeasurableSpace.generateFrom C0 = (inferInstance : MeasurableSpace ℝ) := by
    rw [BorelSpace.measurable_eq (α := ℝ)]; exact (borel_eq_generateFrom_Ioc_le ℝ).symm
  have hC0_span : IsCountablySpanning C0 := by
    refine ⟨fun k : ℕ ↦ Set.Ioc (-(k : ℝ)) (k : ℝ),
      fun k ↦ ⟨-(k : ℝ), (k : ℝ), by linarith, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact ⟨k, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  rw [← generateFrom_eq_pi (fun _ : Fin n ↦ hC0_gen) (fun _ : Fin n ↦ hC0_span)]
  refine le_antisymm (MeasurableSpace.generateFrom_mono ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨f, hf, rfl⟩
    choose u v _ hfv using fun i ↦ hf i (Set.mem_univ i)
    rw [show Set.univ.pi f = boxIoc u v by ext x; simp [boxIoc, ← hfv]]
    exact boxIoc_mem_boxFamily u v
  · rintro s (rfl | ⟨a, b, hab, rfl⟩)
    · exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨fun i ↦ Set.Ioc (a i) (b i), fun i _ ↦ ⟨a i, b i, (hab i).le, rfl⟩, rfl⟩

private lemma exists_small_boxIoc {n : ℕ} (hn : 0 < n) (μi : Fin n → Measure ℝ)
    [∀ i, IsLocallyFiniteMeasure (μi i)] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ Measure.pi μi (boxIoc a b) < ε := by
  have (i : Fin n) : SigmaFinite (μi i) := (μi i).finiteSpanningSetsInCompact.sigmaFinite
  let i₀ : Fin n := ⟨0, hn⟩
  let f : ℕ → Set ℝ := fun m ↦ Set.Ioc (0 : ℝ) (1 / ((m : ℝ) + 1))
  have hf_inter : (⋂ m, f m) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall,
      not_and, not_le, f]
    exact (le_or_gt x 0).elim (fun hx ↦ ⟨0, fun h ↦ by linarith⟩) fun hx ↦
      let ⟨m, hm⟩ := exists_nat_one_div_lt hx; ⟨m, fun _ ↦ hm⟩
  have htend : Filter.Tendsto (fun m ↦ μi i₀ (f m)) Filter.atTop (𝓝 0) := by
    have hf_anti : Antitone f := fun m k hmk ↦
      Set.Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have ht := tendsto_measure_iInter_atTop (fun m ↦ measurableSet_Ioc.nullMeasurableSet) hf_anti
      ⟨0, (measure_Ioc_lt_top (μ := μi i₀)).ne⟩
    rw [hf_inter, measure_empty] at ht; exact ht
  let C : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase i₀, μi i (Set.Ioc 0 1)
  have htendC : Filter.Tendsto (fun m ↦ μi i₀ (f m) * C) Filter.atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const htend
      (Or.inr (ENNReal.prod_lt_top fun i _ ↦ measure_Ioc_lt_top (μ := μi i)).ne)
  obtain ⟨m, hm⟩ := ((tendsto_order.1 htendC).2 ε hε).exists
  refine ⟨0, fun i ↦ if i = i₀ then 1 / ((m : ℝ) + 1) else 1,
    fun i ↦ by simp only [Pi.zero_apply]; split_ifs <;> positivity, ?_⟩
  rw [boxIoc_def, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hprod : μi i₀ (Set.Ioc ((0 : Fin n → ℝ) i₀) (if i₀ = i₀ then 1 / ((m : ℝ) + 1) else 1)) *
      (∏ i ∈ Finset.univ.erase i₀, μi i (Set.Ioc ((0 : Fin n → ℝ) i)
        (if i = i₀ then 1 / ((m : ℝ) + 1) else 1))) = μi i₀ (f m) * C :=
    congrArg₂ (· * ·) (by simp [f])
      (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1])
  rwa [hprod]

/-- **Folland's approximation theorem for finite product measures on `Fin n → ℝ`:** any
measurable set of finite `Measure.pi μi`-measure is approximated arbitrarily closely in
symmetric-difference measure by a finite union of pairwise disjoint nonempty coordinate boxes
`boxIoc (a k) (b k)`. -/
theorem exists_finset_boxIoc_measure_symmDiff_lt {n : ℕ} (μi : Fin n → Measure ℝ)
    [∀ i, IsLocallyFiniteMeasure (μi i)] {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hfin : Measure.pi μi S < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (K : ℕ) (a b : Fin K → Fin n → ℝ),
      (∀ k i, a k i < b k i) ∧
      Pairwise (fun j k ↦ Disjoint (boxIoc (a j) (b j)) (boxIoc (a k) (b k))) ∧
      Measure.pi μi (symmDiff S (⋃ k, boxIoc (a k) (b k))) < ε := by
  classical
  have (i : Fin n) : SigmaFinite (μi i) := (μi i).finiteSpanningSetsInCompact.sigmaFinite
  let μΛ : Measure (Fin n → ℝ) := Measure.pi μi
  let B : ℕ → Set (Fin n → ℝ) := fun M ↦
    boxIoc (fun _ : Fin n ↦ -(M : ℝ)) (fun _ : Fin n ↦ (M : ℝ))
  have hB_mono : Monotone B := fun M N hMN x hx ↦ mem_boxIoc_iff.mpr fun i ↦
    ⟨lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hMN)) ((mem_boxIoc_iff.mp hx) i).1,
      ((mem_boxIoc_iff.mp hx) i).2.trans (Nat.cast_le.mpr hMN)⟩
  have hB_univ : (⋃ M : ℕ, B M) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin n, |x i|)
    refine ⟨M, mem_boxIoc_iff.mpr fun i ↦ ?_⟩
    have hlt : |x i| < M :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)).trans_lt hM
    exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩
  have htend : Filter.Tendsto (fun M ↦ μΛ (S ∩ B M)) Filter.atTop (𝓝 (μΛ S)) := by
    simpa [Function.comp_def, show (⋃ M : ℕ, S ∩ B M) = S by
      rw [← Set.inter_iUnion, hB_univ, Set.inter_univ]] using tendsto_measure_iUnion_atTop
        fun M N hMN ↦ Set.inter_subset_inter_right S (hB_mono hMN)
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨M, hM_err⟩ := ((tendsto_order.1 (by
    simpa [μΛ, tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds htend
      (Or.inl hfin.ne))).2 (ε / 2) hhalf).exists
  have hSB_meas : MeasurableSet (S ∩ B M) := hS.inter (measurableSet_boxIoc _ _)
  have hSB_err : μΛ (symmDiff S (S ∩ B M)) < ε / 2 := by
    have hsym : symmDiff S (S ∩ B M) = S \ (S ∩ B M) := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rwa [hsym, measure_sdiff Set.inter_subset_left hSB_meas.nullMeasurableSet
      ((measure_mono Set.inter_subset_left).trans_lt hfin).ne]
  let ν : Measure (Fin n → ℝ) := μΛ.restrict (B M)
  have : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, μΛ, B, boxIoc_def,
      Measure.pi_pi]
    exact ENNReal.prod_lt_top fun i _ ↦ measure_Ioc_lt_top (μ := μi i)⟩
  have hcov : ∃ D : Set (Set (Fin n → ℝ)), D.Countable ∧ D ⊆ boxFamily n ∧ ν (⋃₀ D)ᶜ = 0 := by
    refine ⟨Set.range fun k : ℕ ↦ B (k + 1), Set.countable_range _,
      fun _ ⟨k, hk⟩ ↦ hk ▸ boxIoc_mem_boxFamily _ _, ?_⟩
    have huniv : (⋃₀ Set.range fun k : ℕ ↦ B (k + 1)) = Set.univ := by
      rw [Set.sUnion_range]; ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hB_univ ▸ Set.mem_univ x)
      exact ⟨k, hB_mono (Nat.le_succ k) hk⟩
    simp [huniv]
  obtain ⟨t, ht_sup, ht_err⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (isSetSemiring_boxFamily n) hcov (measurableSpace_pi_eq_generateFrom_boxFamily n) hSB_meas hhalf
  have ht_meas : MeasurableSet t := by
    rw [measurableSpace_pi_eq_generateFrom_boxFamily n]
    exact measurableSet_generateFrom_of_mem_supClosure ht_sup
  have htB_sup : t ∩ B M ∈ supClosure (boxFamily n) :=
    (isSetSemiring_boxFamily n).isSetRing_supClosure.inter_mem ht_sup
      (subset_supClosure (boxIoc_mem_boxFamily _ _))
  have htB_sym : symmDiff (S ∩ B M) (t ∩ B M) = symmDiff t (S ∩ B M) ∩ B M := by
    ext x; simp only [Set.mem_symmDiff, Set.mem_inter_iff]; tauto
  have htB_err : μΛ (symmDiff (S ∩ B M) (t ∩ B M)) < ε / 2 := by
    rwa [htB_sym, ← Measure.restrict_apply (ht_meas.symmDiff hSB_meas)]
  obtain ⟨P, hP⟩ := (isSetSemiring_boxFamily n).mem_supClosure_iff.mp htB_sup
  let e : Fin P.parts.card ≃ P.parts := P.parts.equivFin.symm
  have hbox_of : ∀ k : Fin P.parts.card, ∃ a b : Fin n → ℝ,
      (∀ i, a i < b i) ∧ (e k : Set (Fin n → ℝ)) = boxIoc a b := fun k ↦ by
    rcases hP (e k).2 with hbot | ⟨a, b, hab, heq⟩
    · exact False.elim (P.ne_bot (e k).2 hbot)
    · exact ⟨a, b, hab, heq⟩
  choose a b hab heq using hbox_of
  have hunion : (⋃ k : Fin P.parts.card, boxIoc (a k) (b k)) = t ∩ B M := by
    have hP_sup : ⋃₀ (P.parts : Set (Set (Fin n → ℝ))) = t ∩ B M := by
      rw [← Finset.sup_id_set_eq_sUnion]; exact P.sup_parts
    refine Eq.trans ?_ hP_sup
    ext x; simp only [Set.mem_iUnion, Set.mem_sUnion, Finset.mem_coe, ← heq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, (e k).2, hk⟩,
      fun ⟨p, hp, hx⟩ ↦ ⟨e.symm ⟨p, hp⟩, by simpa using hx⟩⟩
  refine ⟨P.parts.card, a, b, hab, fun j k hjk ↦ ?_, ?_⟩
  · dsimp only; rw [← heq j, ← heq k]
    exact P.disjoint (e j).2 (e k).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hjk))
  · rw [hunion]
    exact (measure_symmDiff_le S (S ∩ B M) (t ∩ B M)).trans_lt
      ((ENNReal.add_lt_add hSB_err htB_err).trans_eq (ENNReal.add_halves ε))

/-! ## 3. Exact linear projection theorem -/

/-- **Exact linear rank reduction:** for any `J : Matrix (Fin m) (Fin n) ℝ`, there exists a row
embedding `rows : Fin J.rank ↪ Fin m` such that `Jhat := J.submatrix rows id` has rank `J.rank`,
the coordinate projection `P := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix rows id` satisfies
`P * J = Jhat`, and for every `E ⊆ (fun x ↦ J *ᵥ x) '' Λ`,
`Λ ∩ (fun x ↦ J *ᵥ x) ⁻¹' E = Λ ∩ (fun x ↦ Jhat *ᵥ x) ⁻¹' ((fun y ↦ P *ᵥ y) '' E)`.
This linear identity holds unconditionally for all ranks `J.rank ≥ 0`, including `0`. -/
theorem linear_local_inverse_exact {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Set (Fin n → ℝ)) :
    ∃ rows : Fin J.rank ↪ Fin m,
      (J.submatrix rows id).rank = J.rank ∧
      (1 : Matrix (Fin m) (Fin m) ℝ).submatrix rows id * J = J.submatrix rows id ∧
      ∀ E ⊆ (fun x ↦ J *ᵥ x) '' Λ,
        Λ ∩ (fun x ↦ J *ᵥ x) ⁻¹' E =
          Λ ∩ (fun x ↦ J.submatrix rows id *ᵥ x) ⁻¹'
            ((fun y ↦ (1 : Matrix (Fin m) (Fin m) ℝ).submatrix rows id *ᵥ y) '' E) := by
  obtain ⟨rows, cols, hdet⟩ := Matrix.exists_row_col_basis_submatrix J
  have hrow_rank : (J.submatrix rows id).rank = J.rank :=
    Matrix.rank_submatrix_row_eq_of_isUnit_det (Fintype.card_fin J.rank) hdet
  let P : Matrix (Fin J.rank) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix rows id
  have hPJ : P * J = J.submatrix rows id := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hLJ : (J.submatrix id cols * (J.submatrix rows cols)⁻¹) * J.submatrix rows id = J := by
    rw [Matrix.mul_assoc]
    exact Matrix.submatrix_col_mul_inv_mul_submatrix_eq (Fintype.card_fin J.rank) hdet
  refine ⟨rows, hrow_rank, hPJ, fun E hE ↦ ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨hxΛ, hxE⟩ ↦ ⟨hxΛ, J *ᵥ x, hxE, by rw [Matrix.mulVec_mulVec, hPJ]⟩, ?_⟩
  rintro ⟨hxΛ, y, hyE, hyx⟩
  refine ⟨hxΛ, ?_⟩
  obtain ⟨x', -, rfl⟩ := hE hyE
  have hhat : J.submatrix rows id *ᵥ x' = J.submatrix rows id *ᵥ x := by
    conv_lhs => rw [← hPJ, ← Matrix.mulVec_mulVec]
    exact hyx
  have hfull : J *ᵥ x = J *ᵥ x' := by
    calc J *ᵥ x
        = (J.submatrix id cols * (J.submatrix rows cols)⁻¹) *ᵥ (J.submatrix rows id *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, hLJ]
      _ = (J.submatrix id cols * (J.submatrix rows cols)⁻¹) *ᵥ (J.submatrix rows id *ᵥ x') := by
          rw [hhat]
      _ = J *ᵥ x' := by rw [Matrix.mulVec_mulVec, hLJ]
  rwa [hfull]

/-! ## 4. Main local-inverse approximation theorem and rank-0 preconnected case -/

/-- The rank of the Fréchet derivative of `Q : (Fin n → ℝ) → (Fin m → ℝ)` within `Λ` at any point
is bounded above by `min m n`. -/
theorem finrank_fderivWithin_le {m n : ℕ} {Λ : Set (Fin n → ℝ)}
    {Q : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ} :
    Module.finrank ℝ (LinearMap.range (fderivWithin ℝ Q Λ x).toLinearMap) ≤ min m n :=
  le_min ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
    ((LinearMap.finrank_range_le (fderivWithin ℝ Q Λ x).toLinearMap).trans_eq
      (Module.finrank_fin_fun ℝ))

private lemma exists_piecewiseAffine_of_boxes {n r K : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (a b : Fin K → Fin n → ℝ) (hab : ∀ k i, a k i < b k i)
    (hdisj : Pairwise fun j k ↦ Disjoint (boxIoc (a j) (b j)) (boxIoc (a k) (b k))) :
    ∃ (Qhat : (Fin n → ℝ) → (Fin r → ℝ)) (Ehat : Fin K → Set (Fin r → ℝ)),
      IsPiecewiseAffineRankOn (fun k ↦ boxIoc (a k) (b k)) Qhat ∧
      (∀ k, IsGenRect (Ehat k)) ∧
      (∀ k, Qhat '' boxIoc (a k) (b k) = Ehat k) ∧
      Qhat ⁻¹' (⋃ k, Ehat k) = ⋃ k, boxIoc (a k) (b k) := by
  classical
  let M : Fin K → Matrix (Fin r) (Fin n) ℝ := fun k i j ↦
    if i.1 = j.1 then (b k j - a k j)⁻¹ else 0
  let c : Fin K → Fin r → ℝ := fun k i ↦ if i.1 = 0 then 2 * ((k : ℝ) + 1) else 0
  let d : Fin K → Fin r → ℝ := fun k i ↦ if i.1 = 0 then 2 * ((k : ℝ) + 1) + 1 else 1
  let v : Fin K → Fin r → ℝ := fun k i ↦
    let j := Fin.castLE hr_le i; c k i - a k j / (b k j - a k j)
  let Qhat : (Fin n → ℝ) → (Fin r → ℝ) := fun x ↦
    if h : ∃ k, x ∈ boxIoc (a k) (b k) then M h.choose *ᵥ x + v h.choose else 0
  let Ehat : Fin K → Set (Fin r → ℝ) := fun k ↦ boxIoc (c k) (d k)
  have hQ_eq : ∀ k, ∀ x ∈ boxIoc (a k) (b k), Qhat x = M k *ᵥ x + v k := fun k x hx ↦ by
    dsimp only [Qhat]; split_ifs with hex
    · have hch : hex.choose = k := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
      rw [hch]
    · exact False.elim (hex ⟨k, hx⟩)
  have hM_mulVec : ∀ k (x : Fin n → ℝ) (i : Fin r),
      (M k *ᵥ x + v k) i =
        c k i + (x (Fin.castLE hr_le i) - a k (Fin.castLE hr_le i)) /
          (b k (Fin.castLE hr_le i) - a k (Fin.castLE hr_le i)) := by
    intro k x i; let j₀ := Fin.castLE hr_le i
    have hmul : (M k *ᵥ x) i = (b k j₀ - a k j₀)⁻¹ * x j₀ := by
      simp only [Matrix.mulVec, dotProduct, M]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j₀)))]
      simp [j₀]
    simp only [Pi.add_apply, hmul, v, j₀]; ring
  have hM_rank : ∀ k, (M k).rank = r := fun k ↦ by
    let S := (M k).submatrix id (Fin.castLE hr_le)
    have hS_diag : S = Matrix.diagonal (fun i : Fin r ↦
        (b k (Fin.castLE hr_le i) - a k (Fin.castLE hr_le i))⁻¹) := by
      ext i j; dsimp only [S]; rw [Matrix.submatrix_apply, id_eq]
      by_cases hij : i = j
      · subst hij; simp [M]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [M, hij, hne]
    have hS_det : IsUnit S.det := by
      rw [hS_diag, Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        inv_ne_zero (sub_ne_zero.mpr (hab k (Fin.castLE hr_le i)).ne'))
    have hS_rank : S.rank = r := by
      simpa using Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).mpr hS_det)
    exact le_antisymm ((M k).rank_le_card_height.trans_eq (Fintype.card_fin r))
      (hS_rank.symm.trans_le (Matrix.rank_submatrix_le (M k) id (Fin.castLE hr_le)))
  have hdc : ∀ k i, d k i = c k i + 1 := fun k i ↦ by by_cases h : i.1 = 0 <;> simp [c, d, h]
  have hImg : ∀ k, Qhat '' boxIoc (a k) (b k) = Ehat k := fun k ↦ by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hQ_eq k x hx]; refine mem_boxIoc_iff.mpr fun i ↦ ?_; rw [hM_mulVec]
      let j₀ := Fin.castLE hr_le i
      have hxj := (mem_boxIoc_iff.mp hx) j₀
      have hpos : 0 < b k j₀ - a k j₀ := sub_pos.mpr (hab k j₀)
      exact ⟨by linarith [div_pos (sub_pos.mpr hxj.1) hpos],
        by linarith [(div_le_one hpos).mpr (sub_le_sub_right hxj.2 (a k j₀)), hdc k i]⟩
    · rw [mem_boxIoc_iff] at hy
      let x : Fin n → ℝ := fun j ↦
        if h : j.1 < r then a k j + (y ⟨j.1, h⟩ - c k ⟨j.1, h⟩) * (b k j - a k j) else b k j
      have hx_mem : x ∈ boxIoc (a k) (b k) := mem_boxIoc_iff.mpr fun j ↦ by
        dsimp only [x]; split_ifs with hj
        · have hyj := hy ⟨j.1, hj⟩
          have hpos : 0 < b k j - a k j := sub_pos.mpr (hab k j)
          exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hyj.1) hpos), by
            linarith [mul_le_of_le_one_left hpos.le
              (show y ⟨j.1, hj⟩ - c k ⟨j.1, hj⟩ ≤ 1 by linarith [hdc k ⟨j.1, hj⟩])]⟩
        · exact ⟨hab k j, le_rfl⟩
      refine ⟨x, hx_mem, ?_⟩
      rw [hQ_eq k x hx_mem]; ext i; rw [hM_mulVec]
      let j₀ := Fin.castLE hr_le i
      rw [show x j₀ = a k j₀ + (y i - c k i) * (b k j₀ - a k j₀) by
        dsimp only [x]; split_ifs with h <;> first | rfl | exact absurd i.2 h,
        add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr (hab k j₀)).ne', add_sub_cancel]
  have hzero_notMem : ∀ k, (0 : Fin r → ℝ) ∉ Ehat k := fun k h0 ↦ by
    have h0' := (mem_boxIoc_iff.mp h0) ⟨0, hr_pos⟩
    simp only [Pi.zero_apply, show c k ⟨0, hr_pos⟩ = 2 * ((k : ℝ) + 1) by simp [c]] at h0'
    linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  refine ⟨Qhat, Ehat, ⟨fun k ↦ measurableSet_boxIoc _ _, hdisj,
    fun k ↦ ⟨M k, v k, hM_rank k, hQ_eq k⟩, fun x hx ↦ ?_⟩,
    fun k ↦ boxIoc_isGenRect _ _, hImg, ?_⟩
  · have hne : ¬ ∃ k, x ∈ boxIoc (a k) (b k) := by simpa using hx
    dsimp only [Qhat]; split_ifs; rfl
  · ext x; simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨fun ⟨k, hkx⟩ ↦ ?_, fun ⟨k, hkx⟩ ↦ ⟨k, hImg k ▸ Set.mem_image_of_mem Qhat hkx⟩⟩
    by_cases hxA : ∃ j, x ∈ boxIoc (a j) (b j)
    · exact hxA
    · have hQ0 : Qhat x = 0 := by dsimp only [Qhat]; split_ifs; rfl
      exact False.elim (hzero_notMem k (hQ0 ▸ hkx))

/-- **Continuous-domain local-inverse approximation:** given `1 ≤ r ≤ n`, a measurable set `Λ`, a
map `Q` continuous on `Λ`, and a measurable target `E` with `Measure.pi μi (Λ ∩ Q ⁻¹' E) < ⊤`,
any `ε > 0` admits a nonempty finite family of active boxes on which a piecewise-affine map
`Qhat` has rank `r` and maps onto generalized rectangles `Ehat k` approximating `Λ ∩ Q ⁻¹' E`
within `ε`. -/
theorem thm_local_inverse_of_continuousOn {m n r : ℕ}
    (μi : Fin n → Measure ℝ) [∀ i, IsLocallyFiniteMeasure (μi i)]
    {Λ : Set (Fin n → ℝ)} (hΛ_meas : MeasurableSet Λ)
    {Q : (Fin n → ℝ) → (Fin m → ℝ)} (hQ_cont : ContinuousOn Q Λ)
    (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    {E : Set (Fin m → ℝ)} (hE : MeasurableSet E)
    (hfin : Measure.pi μi (Λ ∩ Q ⁻¹' E) < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Qhat : (Fin n → ℝ) → (Fin r → ℝ)) (K : ℕ) (Ehat : Fin K → Set (Fin r → ℝ)),
      1 ≤ K ∧ IsPiecewiseAffine Qhat ∧
      (∃ A : Fin K → Set (Fin n → ℝ),
        IsPiecewiseAffineRankOn A Qhat ∧ ∀ k, Qhat '' A k = Ehat k) ∧
      (∀ k, IsGenRect (Ehat k)) ∧
      Measure.pi μi (symmDiff (Λ ∩ Q ⁻¹' E) (Λ ∩ Qhat ⁻¹' (⋃ k, Ehat k))) < ε := by
  classical
  have hS_meas : MeasurableSet (Λ ∩ Q ⁻¹' E) := by
    rw [show Λ ∩ Q ⁻¹' E = Λ ∩ (Λ.piecewise Q fun _ ↦ 0) ⁻¹' E from by
      ext x; by_cases hx : x ∈ Λ <;> simp [hx]]
    exact hΛ_meas.inter (hE.preimage (hQ_cont.measurable_piecewise continuousOn_const hΛ_meas))
  obtain ⟨K₀, a₀, b₀, hab₀, hdisj₀, herr₀⟩ :=
    exists_finset_boxIoc_measure_symmDiff_lt μi hS_meas hfin hε
  obtain ⟨K, a, b, hK_pos, hab, hdisj, herr⟩ :
      ∃ (K : ℕ) (a b : Fin K → Fin n → ℝ), 1 ≤ K ∧ (∀ k i, a k i < b k i) ∧
        Pairwise (fun j k ↦ Disjoint (boxIoc (a j) (b j)) (boxIoc (a k) (b k))) ∧
        Measure.pi μi (symmDiff (Λ ∩ Q ⁻¹' E) (⋃ k, boxIoc (a k) (b k))) < ε := by
    cases K₀ with
    | zero =>
      have hS_lt : Measure.pi μi (Λ ∩ Q ⁻¹' E) < ε := by
        rwa [Set.iUnion_of_empty, ← Set.bot_eq_empty, symmDiff_bot] at herr₀
      obtain ⟨a₁, b₁, hab₁, hbox_lt⟩ := exists_small_boxIoc
        (lt_of_lt_of_le hr_pos hr_le) μi (tsub_pos_of_lt hS_lt)
      refine ⟨1, fun _ ↦ a₁, fun _ ↦ b₁, le_rfl, fun _ ↦ hab₁,
        fun j k hjk ↦ False.elim (hjk (Fin.eq_zero j ▸ (Fin.eq_zero k).symm)), ?_⟩
      rw [Set.iUnion_const]
      exact (measure_mono Set.symmDiff_subset_union).trans_lt ((measure_union_le _ _).trans_lt
        ((ENNReal.add_lt_add_left hfin.ne hbox_lt).trans_eq (add_tsub_cancel_of_le hS_lt.le)))
    | succ k₀ => exact ⟨k₀ + 1, a₀, b₀, Nat.succ_pos k₀, hab₀, hdisj₀, herr₀⟩
  obtain ⟨Qhat, Ehat, hPA_rank, hEhat_rect, hImg, hPre⟩ :=
    exists_piecewiseAffine_of_boxes hr_pos hr_le a b hab hdisj
  refine ⟨Qhat, K, Ehat, hK_pos, hPA_rank.isPiecewiseAffine,
    ⟨fun k ↦ boxIoc (a k) (b k), hPA_rank, hImg⟩, hEhat_rect, ?_⟩
  rw [hPre]
  exact (measure_mono (fun x hx ↦ by
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢; tauto)).trans_lt herr

/-- **Effective dimensionality of QoI maps:** if `Λ ⊆ ℝ^n` is nonempty and measurable,
`Q : ℝ^n → ℝ^m` is differentiable on `Λ` with constant Jacobian rank `r ≥ 1`, and `E ⊆ ℝ^m` is
measurable with finite `Measure.pi μi (Λ ∩ Q ⁻¹' E)`, then for every `ε > 0` there exists a
piecewise-affine rank-`r` map `Qhat : ℝ^n → ℝ^r` and generalized rectangles `Ehat k` in `ℝ^r`
such that `Λ ∩ Qhat ⁻¹' (⋃ k, Ehat k)` approximates `Λ ∩ Q ⁻¹' E` within `ε` in
`Measure.pi μi`-measure. -/
theorem thm_local_inverse {m n r : ℕ}
    (μi : Fin n → Measure ℝ) [∀ i, IsLocallyFiniteMeasure (μi i)]
    {Λ : Set (Fin n → ℝ)} (hΛ_meas : MeasurableSet Λ) (hΛ_ne : Λ.Nonempty)
    {Q : (Fin n → ℝ) → (Fin m → ℝ)} (hQ_diff : DifferentiableOn ℝ Q Λ)
    (hrank : ∀ x ∈ Λ, Module.finrank ℝ (LinearMap.range (fderivWithin ℝ Q Λ x).toLinearMap) = r)
    (hr_pos : 1 ≤ r)
    {E : Set (Fin m → ℝ)} (hE : MeasurableSet E)
    (hfin : Measure.pi μi (Λ ∩ Q ⁻¹' E) < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Qhat : (Fin n → ℝ) → (Fin r → ℝ)) (K : ℕ) (Ehat : Fin K → Set (Fin r → ℝ)),
      1 ≤ K ∧ IsPiecewiseAffine Qhat ∧
      (∃ A : Fin K → Set (Fin n → ℝ),
        IsPiecewiseAffineRankOn A Qhat ∧ ∀ k, Qhat '' A k = Ehat k) ∧
      (∀ k, IsGenRect (Ehat k)) ∧
      Measure.pi μi (symmDiff (Λ ∩ Q ⁻¹' E) (Λ ∩ Qhat ⁻¹' (⋃ k, Ehat k))) < ε := by
  obtain ⟨x₀, hx₀⟩ := hΛ_ne
  have hr_le : r ≤ n := (hrank x₀ hx₀).symm.trans_le
    (finrank_fderivWithin_le.trans (min_le_right m n))
  exact thm_local_inverse_of_continuousOn μi hΛ_meas hQ_diff.continuousOn hr_pos hr_le hE hfin hε

/- For `r = 0`, `Fin 0 → ℝ` is a singleton, so `Λ ∩ Qhat ⁻¹' S` can only be `∅` or `Λ`; on
disconnected `Λ = (0, 1) ∪ (2, 3)` with `Q = 1_{(2,3)}`, `r = 0` fails for `E = {0}`. When `Λ` is
open and preconnected, zero derivative makes `Q` constant, giving exact `r = 0` approximation. -/

/-- **Rank-0 preconnected open-domain case:** when `Λ` is open and preconnected and `Q` has
derivative rank `0` everywhere on `Λ`, `Q` is constant on `Λ`, yielding an exact (`0`-error)
approximation into `Fin 0 → ℝ`. -/
theorem thm_local_inverse_zero_of_isPreconnected {m n : ℕ}
    (μi : Fin n → Measure ℝ)
    {Λ : Set (Fin n → ℝ)} (hΛ_open : IsOpen Λ) (hΛ_conn : IsPreconnected Λ)
    {Q : (Fin n → ℝ) → (Fin m → ℝ)} (hQ_diff : DifferentiableOn ℝ Q Λ)
    (hrank : ∀ x ∈ Λ, Module.finrank ℝ (LinearMap.range (fderivWithin ℝ Q Λ x).toLinearMap) = 0)
    (E : Set (Fin m → ℝ)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Qhat : (Fin n → ℝ) → (Fin 0 → ℝ)) (K : ℕ) (Ehat : Fin K → Set (Fin 0 → ℝ)),
      IsPiecewiseAffine Qhat ∧
      (∃ A : Fin K → Set (Fin n → ℝ),
        IsPiecewiseAffineRankOn A Qhat ∧ ∀ k, Qhat '' A k = Ehat k) ∧
      (∀ k, IsGenRect (Ehat k)) ∧
      Measure.pi μi (symmDiff (Λ ∩ Q ⁻¹' E) (Λ ∩ Qhat ⁻¹' (⋃ k, Ehat k))) < ε := by
  classical
  obtain ⟨c, hc⟩ := hΛ_open.exists_is_const_of_fderiv_eq_zero hΛ_conn hQ_diff fun x hx ↦ by
    have hrange := Submodule.finrank_eq_zero.mp (hrank x hx)
    rw [← fderivWithin_of_isOpen hΛ_open hx]
    exact ContinuousLinearMap.ext fun v ↦ by
      have hv := LinearMap.mem_range_self (fderivWithin ℝ Q Λ x).toLinearMap v
      rw [hrange] at hv; simpa using hv
  let Qhat : (Fin n → ℝ) → (Fin 0 → ℝ) := fun _ ↦ 0
  have hQhat_pa : IsPiecewiseAffine Qhat :=
    ⟨1, fun _ ↦ Set.univ, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ MeasurableSet.univ,
      fun _ ↦ ⟨0, trivial, fun k _ ↦ Fin.eq_zero k⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  by_cases hEmpty : Λ ∩ Q ⁻¹' E = ∅
  · exact ⟨Qhat, 0, Fin.elim0, hQhat_pa, ⟨Fin.elim0, ⟨fun k ↦ Fin.elim0 k,
      fun j ↦ Fin.elim0 j, fun k ↦ Fin.elim0 k, fun _ _ ↦ rfl⟩, fun k ↦ Fin.elim0 k⟩,
      fun k ↦ Fin.elim0 k, by rw [hEmpty]; simpa using hε⟩
  · obtain ⟨x₀, hx₀, hQx₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hcE : c ∈ E := hc x₀ hx₀ ▸ hQx₀
    have hpre : Λ ∩ Q ⁻¹' E = Λ := by
      ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by simpa [Set.mem_preimage, hc x hx] using hcE⟩⟩
    refine ⟨Qhat, 1, fun _ ↦ boxIoc 0 0, hQhat_pa, ⟨fun _ ↦ Λ, ?_, fun _ ↦ ?_⟩,
      fun _ ↦ boxIoc_isGenRect 0 0, ?_⟩
    · exact ⟨fun _ ↦ hΛ_open.measurableSet, fun j k hjk ↦
        False.elim (hjk (Fin.eq_zero j ▸ (Fin.eq_zero k).symm)),
        fun _ ↦ ⟨0, 0, by simp, fun _ _ ↦ Subsingleton.elim _ _⟩, fun _ _ ↦ rfl⟩
    · ext y; exact ⟨fun _ ↦ mem_boxIoc_iff.mpr fun i ↦ Fin.elim0 i,
        fun _ ↦ ⟨x₀, hx₀, Subsingleton.elim _ _⟩⟩
    · rw [hpre, show (⋃ _ : Fin 1, boxIoc (0 : Fin 0 → ℝ) 0) = Set.univ from by
        ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr
          ⟨0, mem_boxIoc_iff.mpr fun i ↦ Fin.elim0 i⟩⟩]
      simpa using hε

/-! ## 5. Non-vacuity witnesses -/

private lemma fin2_outer_rank_one (J : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ)
    (hJ : J = Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v)
    (h00 : J 0 0 ≠ 0) : J.rank = 1 := by
  have hle : J.rank ≤ 1 := hJ ▸ (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  let r0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Fin.eq_zero a ▸ (Fin.eq_zero b).symm⟩
  have hsub : (J.submatrix r0 r0).rank = 1 :=
    (Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr h00))).trans Fintype.card_unique
  exact le_antisymm hle (hsub ▸ Matrix.rank_submatrix_le J r0 r0)

/-- Non-vacuity witness for `linear_local_inverse_exact` on `Fin 2 → Fin 2` with rank `1`. -/
theorem linear_local_inverse_witness_fin2 :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]
    let Λ : Set (Fin 2 → ℝ) := Set.univ
    let E : Set (Fin 2 → ℝ) := (fun x ↦ J *ᵥ x) '' boxIoc 0 (fun _ ↦ 1)
    J.rank = 1 ∧
      ∃ rows : Fin J.rank ↪ Fin 2,
        (J.submatrix rows id).rank = 1 ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix rows id * J = J.submatrix rows id ∧
        Λ ∩ (fun x ↦ J *ᵥ x) ⁻¹' E =
          Λ ∩ (fun x ↦ J.submatrix rows id *ᵥ x) ⁻¹'
            ((fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix rows id *ᵥ y) '' E) := by
  intro J Λ E
  have hJ_rank : J.rank = 1 := fin2_outer_rank_one J ![1, 2] ![1, 2]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]; norm_num)
    (by simp [J])
  obtain ⟨rows, hrow_rank, hPJ, hEq⟩ := linear_local_inverse_exact J Λ
  exact ⟨hJ_rank, rows, hrow_rank.trans hJ_rank, hPJ, hEq E (Set.image_mono (Set.subset_univ _))⟩

/-- Non-vacuity witness for `thm_local_inverse` on the compact unit square `[0, 1]^2` with
constant Jacobian rank `1`. -/
theorem thm_local_inverse_witness_unitSquare :
    let μi : Fin 2 → Measure ℝ := fun _ ↦ volume
    let Λ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 + x 1, 2 * (x 0 + x 1)]
    let E : Set (Fin 2 → ℝ) := boxIoc 0 (fun _ ↦ 1)
    ∃ (Qhat : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (K : ℕ) (Ehat : Fin K → Set (Fin 1 → ℝ)),
      1 ≤ K ∧ IsPiecewiseAffine Qhat ∧
      (∃ A : Fin K → Set (Fin 2 → ℝ),
        IsPiecewiseAffineRankOn A Qhat ∧ ∀ k, Qhat '' A k = Ehat k) ∧
      (∀ k, IsGenRect (Ehat k)) ∧
      Measure.pi μi (symmDiff (Λ ∩ Q ⁻¹' E) (Λ ∩ Qhat ⁻¹' (⋃ k, Ehat k))) < (1 / 2 : ℝ≥0∞) := by
  intro μi Λ Q E
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 2]
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := J.mulVecLin.toContinuousLinearMap
  have hQL : Q = L := by
    ext x i; fin_cases i <;> simp [Q, L, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hΛ_udiff : UniqueDiffOn ℝ Λ := uniqueDiffOn_convex (convex_pi fun _ _ ↦ convex_Icc 0 1)
    ⟨fun _ ↦ (1 / 2 : ℝ), interior_maximal (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo) fun _ _ ↦ by norm_num⟩
  have hJ_rank : J.rank = 1 := fin2_outer_rank_one J ![1, 2] ![1, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]) (by simp [J])
  have hrank :
      ∀ x ∈ Λ, Module.finrank ℝ (LinearMap.range (fderivWithin ℝ Q Λ x).toLinearMap) = 1 := by
    intro x hx
    have hf : fderivWithin ℝ Q Λ x = L :=
      hQL ▸ L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hΛ_udiff x hx)
    rw [hf, show (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) J from rfl,
      ← Matrix.rank_eq_finrank_range_toLin J (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))]
    exact hJ_rank
  exact thm_local_inverse μi (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (hQL ▸ L.differentiable.differentiableOn) hrank le_rfl
    (measurableSet_boxIoc _ _) ((measure_mono Set.inter_subset_left).trans_lt (by
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top)) (by norm_num)

end Papers.arxiv_2506_12157
