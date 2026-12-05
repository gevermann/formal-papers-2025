module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demerson N. Gonçalves, Tharso D. Fernandes,
   Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias, "Certified Lower Bounds and
   Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods", arXiv:2512.20588,
   https://arxiv.org/abs/2512.20588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20588.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Minimum Accuracy as a Certified Lower Bound on Linear Classifiers

Formalization of Section 3 (`thm:lower_bound`, `main.tex:184-219`) of
*Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods*
(`arXiv:2512.20588`).

Every axis-aligned classifier `f_{i,τ}` equals the linear classifier with standard-basis weight
`e_i` and bias `-τ`. For the sign-flipped classifier `-f_{i,τ}`, the open/closed half-space
boundary at `a_i(x) = τ` is resolved on any finite dataset `D` by shifting the threshold to the
maximum projected value strictly below `τ`, yielding a linear classifier `f_{w,b} ∈ ℱ` that agrees
with `-f_{i,τ}` on every sample in `D`. Consequently, `R_min ≤ R*` holds unconditionally for any
feature map `Φ : X → ℝ^d` and binary labeled dataset `D`.

## Main results

* `Papers.arxiv_2512_20588.axisClassifier_eq_linearClassifier`: `f_{i,τ} = f_{e_i, -τ}`.
* `Papers.arxiv_2512_20588.exists_linearClassifier_agreeOn_dataset`: every `f ∈ ℱ_axis` is
  realized on the dataset `D` by some `g ∈ ℱ`.
* `Papers.arxiv_2512_20588.minAccuracy_le_optimalLinearAccuracy`: Theorem 1 (`thm:lower_bound`),
  `R_min ≤ R*`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_20588

/-- Every unflipped axis-aligned classifier `f_{i,τ}` is literally the linear classifier with
weight `e_i = EuclideanSpace.single i 1` and bias `-τ` (`main.tex:200`). -/
theorem axisClassifier_eq_linearClassifier {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) :
    axisClassifier Φ i τ = linearClassifier Φ (EuclideanSpace.single i 1) (-τ) := by
  ext x
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), Φ x⟫ = Φ x i := by
    rw [EuclideanSpace.inner_single_left]
    simp
  by_cases h : τ ≤ Φ x i
  · have h1 : axisClassifier Φ i τ x = 1 := (axisClassifier_eq_one_iff Φ i τ x).mpr h
    have h2 : linearClassifier Φ (EuclideanSpace.single i 1) (-τ) x = 1 := by
      rw [linearClassifier_eq_one_iff, hinner]
      linarith
    rw [h1, h2]
  · have hlt : Φ x i < τ := not_le.mp h
    have h1 : axisClassifier Φ i τ x = -1 := (axisClassifier_eq_neg_one_iff Φ i τ x).mpr hlt
    have h2 : linearClassifier Φ (EuclideanSpace.single i 1) (-τ) x = -1 := by
      rw [linearClassifier_eq_neg_one_iff, hinner]
      linarith
    rw [h1, h2]

/-- On any finite dataset `D`, the sign-flipped axis classifier `-f_{i,τ}` agrees at every sample
with a linear classifier `f_{w,b}` (taking `w = 0, b = -1` when no sample lies below `τ`, or
`w = -e_i` and `b = max {a_i(x_k) : a_i(x_k) < τ}` otherwise). -/
theorem exists_linearClassifier_eq_neg_axisClassifier_on_dataset {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (i : Fin d) (τ : ℝ) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ∀ k : Fin N, linearClassifier Φ w b (D k).1 = -axisClassifier Φ i τ (D k).1 := by
  classical
  let below := Finset.univ.filter fun k : Fin N ↦ Φ (D k).1 i < τ
  by_cases hbelow : below.Nonempty
  · let m : ℝ := below.sup' hbelow (fun k ↦ Φ (D k).1 i)
    have hm_lt : m < τ := by
      obtain ⟨k₀, hk₀, hk₀eq⟩ := Finset.exists_mem_eq_sup' hbelow (fun k ↦ Φ (D k).1 i)
      simpa only [m, hk₀eq] using (Finset.mem_filter.mp hk₀).2
    refine ⟨EuclideanSpace.single i (-1), m, fun k ↦ ?_⟩
    have hinner : ⟪EuclideanSpace.single i (-1 : ℝ), Φ (D k).1⟫ = -Φ (D k).1 i := by
      rw [EuclideanSpace.inner_single_left]
      simp
    by_cases hk : Φ (D k).1 i < τ
    · have hk_le_m : Φ (D k).1 i ≤ m :=
        Finset.le_sup' (f := fun j ↦ Φ (D j).1 i) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hlin : linearClassifier Φ (EuclideanSpace.single i (-1)) m (D k).1 = 1 := by
        rw [linearClassifier_eq_one_iff, hinner]
        linarith
      have hax : -axisClassifier Φ i τ (D k).1 = 1 := by
        rw [neg_eq_iff_eq_neg, axisClassifier_eq_neg_one_iff]
        exact hk
      rw [hlin, hax]
    · have hge : τ ≤ Φ (D k).1 i := not_lt.mp hk
      have hlin : linearClassifier Φ (EuclideanSpace.single i (-1)) m (D k).1 = -1 := by
        rw [linearClassifier_eq_neg_one_iff, hinner]
        linarith
      have hax : -axisClassifier Φ i τ (D k).1 = -1 := by
        rw [neg_inj, axisClassifier_eq_one_iff]
        exact hge
      rw [hlin, hax]
  · refine ⟨0, -1, fun k ↦ ?_⟩
    have hge : τ ≤ Φ (D k).1 i := by
      by_contra hlt
      exact hbelow ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_le.mp hlt⟩⟩
    have hlin : linearClassifier Φ 0 (-1) (D k).1 = -1 := by
      rw [linearClassifier_eq_neg_one_iff]
      simp
    have hax : -axisClassifier Φ i τ (D k).1 = -1 := by
      rw [neg_inj, axisClassifier_eq_one_iff]
      exact hge
    rw [hlin, hax]

/-- Every axis-aligned classifier `f ∈ ℱ_axis` agrees on the dataset `D` with some linear
classifier `g ∈ ℱ`. -/
theorem exists_linearClassifier_agreeOn_dataset {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {f : X → ℤˣ} (hf : f ∈ axisClassifierClass Φ) :
    ∃ g ∈ linearClassifierClass Φ, ∀ k : Fin N, g (D k).1 = f (D k).1 := by
  obtain ⟨i, τ, rfl | rfl⟩ := mem_axisClassifierClass_iff.mp hf
  · refine ⟨linearClassifier Φ (EuclideanSpace.single i 1) (-τ),
      linearClassifier_mem_linearClassifierClass Φ _ _, fun k ↦ ?_⟩
    exact (congrFun (axisClassifier_eq_linearClassifier Φ i τ) (D k).1).symm
  · obtain ⟨w, b, hwb⟩ := exists_linearClassifier_eq_neg_axisClassifier_on_dataset Φ D i τ
    exact ⟨linearClassifier Φ w b, linearClassifier_mem_linearClassifierClass Φ w b, hwb⟩

/-- **Theorem 1 (Minimum accuracy lower bound)** (`thm:lower_bound`, `main.tex:202-208`).

For any feature map `Φ : X → ℝ^d` and binary labeled dataset `D = {(x_k, y_k)}_{k=1}^N`, the
generalized minimum accuracy `R_min` is a certified lower bound on the optimal empirical accuracy
`R*` achievable by any linear classifier in the same feature space: `R_min ≤ R*`. -/
theorem minAccuracy_le_optimalLinearAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    minAccuracy Φ D ≤ optimalLinearAccuracy Φ D := by
  rw [minAccuracy_eq_sSup_axisClassifierClass]
  by_cases hne : (empiricalAccuracy D '' axisClassifierClass Φ).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := exists_linearClassifier_agreeOn_dataset Φ D hf
    rw [empiricalAccuracy_congr_on_dataset (fun k ↦ (hfg k).symm)]
    exact empiricalAccuracy_le_optimalLinearAccuracy Φ D hg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact optimalLinearAccuracy_nonneg Φ D

end Papers.arxiv_2512_20588
