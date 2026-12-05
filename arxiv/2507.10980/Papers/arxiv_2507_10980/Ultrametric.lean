module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Ong, Dexter Kozen, "A Decision
   Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism", arXiv:2507.10980,
   https://arxiv.org/abs/2507.10980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2507_10980.MonoidActionAlgebra

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Ultrametric Structure and Completeness on Multiset Measures

Formalizes the ultrametric foundation of Section 4 (`\ref{sec:behaveq}`, `main.tex:471-480, 523,
551`) of `arXiv:2507.10980`:
- Depth-`n` nullity `agreeDepth` (`μ ≡_n 0`), its ideal structure `agreeDepthIdeal`, and the
  shifted cylinder evaluation identity (`eq:blah3`, `main.tex:523`).
- The ultrametric norm `‖μ‖ = 2^{-n}` (correcting the typographical `2^n` at `main.tex:474`) and
  ultrametric `MetricSpace` instances on `SignedMultisetMeasure Γ` and `ProbMultisetMeasure Γ`.
- Completeness `CompleteSpace (ProbMultisetMeasure Γ)` proved via Mathlib's Kolmogorov extension
  theorem (`MeasureTheory.projectiveLimit`).
- A Case-1 disproof `signedMultisetMeasure_not_completeSpace` showing that the full signed-measure
  space `SignedMultisetMeasure Γ` is not complete under `d` (`main.tex:551`).
- The `CommMonoid` instance on `ProbMultisetMeasure Γ` induced by `toSigned`.
-/

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2507_10980

/-! ## Depth-`n` Congruence and Ideal Structure -/

/-- Depth-`n` nullity predicate `μ ≡_n 0` (`main.tex:508`): `μ([α]_n) = 0` for all `α : Σ* → ℕ`. -/
def agreeDepth {Γ : Type*} (μ : SignedMultisetMeasure Γ) (n : ℕ) : Prop :=
  ∀ α : FreeMonoid Γ → ℕ, μ.toSignedMeasure (depthCylinder n α) = 0

/-- At depth `0`, `depthCylinder 0 α = Set.univ`, so `agreeDepth μ 0` is total-mass zero. -/
theorem agreeDepth_zero_iff {Γ : Type*} (μ : SignedMultisetMeasure Γ) :
    agreeDepth μ 0 ↔ μ.toSignedMeasure Set.univ = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rwa [depthCylinder_zero] at h0
  · intro h α
    rw [depthCylinder_zero]
    exact h

/-- `agreeDepth μ n` implies `agreeDepth μ m` for all `m ≤ n`. -/
theorem agreeDepth_anti {Γ : Type*} [Finite Γ] {μ : SignedMultisetMeasure Γ} {m n : ℕ}
    (hmn : m ≤ n) (h : agreeDepth μ n) : agreeDepth μ m := by
  cases nonempty_fintype Γ
  classical
  have hstep : ∀ k : ℕ, agreeDepth μ (k + 1) → agreeDepth μ k := by
    intro k hk α
    let L : Finset (FreeMonoid Γ) :=
      (FiniteTree.ltLen (k + 1)).carrier \ (FiniteTree.ltLen k).carrier
    let extFun (g : L → ℕ) : FreeMonoid Γ → ℕ := fun w ↦
      if hw : w ∈ L then g ⟨w, hw⟩ else α w
    have hunion : depthCylinder k α = ⋃ g : L → ℕ, depthCylinder (k + 1) (extFun g) := by
      ext β
      simp only [Set.mem_iUnion, mem_depthCylinder_iff]
      constructor
      · intro hβ
        refine ⟨fun ⟨w, _⟩ ↦ β w, fun w hw ↦ ?_⟩
        by_cases hwL : w ∈ L
        · simp [extFun, hwL]
        · have hwk : w.toList.length < k := by
            by_contra hnot
            exact hwL (Finset.mem_sdiff.mpr
              ⟨FiniteTree.mem_ltLen_iff.mpr hw,
               fun hc ↦ hnot (FiniteTree.mem_ltLen_iff.mp hc)⟩)
          simp [extFun, hwL, hβ w hwk]
      · rintro ⟨g, hg⟩ w hwk
        have hnotL : w ∉ L := fun hL ↦
          (Finset.mem_sdiff.mp hL).2 (FiniteTree.mem_ltLen_iff.mpr hwk)
        have h' := hg w (Nat.lt_succ_of_lt hwk)
        simpa [extFun, hnotL] using h'
    have hdisj : Pairwise (Disjoint on fun g : L → ℕ ↦ depthCylinder (k + 1) (extFun g)) := by
      intro g₁ g₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro β hβ₁ hβ₂
      apply hne
      funext ⟨w, hw⟩
      have hwlen : w.toList.length < k + 1 :=
        FiniteTree.mem_ltLen_iff.mp (Finset.mem_sdiff.mp hw).1
      have h1 := mem_depthCylinder_iff.mp hβ₁ w hwlen
      have h2 := mem_depthCylinder_iff.mp hβ₂ w hwlen
      simp only [extFun, hw, ↓reduceDIte] at h1 h2
      exact h1.symm.trans h2
    have hmeas : ∀ g : L → ℕ, MeasurableSet (depthCylinder (k + 1) (extFun g)) :=
      fun g ↦ measurableSet_depthCylinder (k + 1) (extFun g)
    have : Countable (L → ℕ) := inferInstance
    rw [hunion, VectorMeasure.of_disjoint_iUnion hmeas hdisj]
    have h0 : ∀ g : L → ℕ, μ.toSignedMeasure (depthCylinder (k + 1) (extFun g)) = 0 :=
      fun g ↦ hk (extFun g)
    simp only [h0, tsum_zero]
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (hstep _ h)

/-- `agreeDepth` holds for `0`. -/
theorem agreeDepth_zero_measure {Γ : Type*} (n : ℕ) :
    agreeDepth (0 : SignedMultisetMeasure Γ) n := by
  intro α
  simp [SignedMultisetMeasure.toSignedMeasure_zero]

/-- `agreeDepth` is preserved under addition. -/
theorem agreeDepth_add {Γ : Type*} {μ ν : SignedMultisetMeasure Γ} {n : ℕ}
    (hμ : agreeDepth μ n) (hν : agreeDepth ν n) : agreeDepth (μ + ν) n := by
  intro α
  rw [SignedMultisetMeasure.toSignedMeasure_add, add_apply, hμ α, hν α, add_zero]

/-- `agreeDepth` is preserved under negation. -/
theorem agreeDepth_neg {Γ : Type*} {μ : SignedMultisetMeasure Γ} {n : ℕ}
    (hμ : agreeDepth μ n) : agreeDepth (-μ) n := by
  intro α
  rw [SignedMultisetMeasure.toSignedMeasure_neg, neg_apply, hμ α, neg_zero]

/-- `agreeDepth` is preserved under negation in both directions. -/
theorem agreeDepth_neg_iff {Γ : Type*} (μ : SignedMultisetMeasure Γ) (n : ℕ) :
    agreeDepth (-μ) n ↔ agreeDepth μ n :=
  ⟨fun h ↦ by simpa using agreeDepth_neg h, agreeDepth_neg⟩

/-- `agreeDepth` is preserved under convolution multiplication (`eq:blah1`, `main.tex:542`). -/
theorem agreeDepth_mul_right {Γ : Type*} [Finite Γ] {μ : SignedMultisetMeasure Γ}
    (ν : SignedMultisetMeasure Γ) {n : ℕ} (hμ : agreeDepth μ n) :
    agreeDepth (μ * ν) n := by
  cases nonempty_fintype Γ
  intro α
  rw [SignedMultisetMeasure.mul_apply_depthCylinder]
  exact Finset.sum_eq_zero fun β _ ↦ by rw [hμ, zero_mul]

/-- The ideal `I_n = { μ | μ ≡_n 0 }` of `SignedMultisetMeasure Γ`. -/
def agreeDepthIdeal {Γ : Type*} [Finite Γ] (n : ℕ) : Ideal (SignedMultisetMeasure Γ) where
  carrier := { μ | agreeDepth μ n }
  add_mem' := agreeDepth_add
  zero_mem' := agreeDepth_zero_measure n
  smul_mem' ν μ hμ := by
    change agreeDepth (ν * μ) n
    rw [mul_comm]
    exact agreeDepth_mul_right ν hμ

/-- Membership characterization for `agreeDepthIdeal n`. -/
@[simp]
theorem mem_agreeDepthIdeal_iff {Γ : Type*} [Finite Γ] (n : ℕ) (μ : SignedMultisetMeasure Γ) :
    μ ∈ agreeDepthIdeal n ↔ agreeDepth μ n := by rfl

/-- **Shifted cylinder evaluation (`eq:blah3`, `main.tex:523`)**:
if `β` vanishes on all words of length `< n + |x|` not starting with `x`, then
`(x • μ)([β]_{n + |x|}) = μ([γ]_n)` where `γ(u) = β(x * u)`. -/
theorem act_apply_depthCylinder_of_prefix {Γ : Type*} [Finite Γ]
    (μ : SignedMultisetMeasure Γ) (x : FreeMonoid Γ) (n : ℕ) (β : FreeMonoid Γ → ℕ)
    (hβ : ∀ w : FreeMonoid Γ, w.toList.length < n + x.toList.length →
      ¬ IsWordPrefix x w → β w = 0) :
    (MRAlgebra.act (R := ℝ) x μ).toSignedMeasure (depthCylinder (n + x.toList.length) β) =
      μ.toSignedMeasure (depthCylinder n (fun u ↦ β (x * u))) := by
  rw [SignedMultisetMeasure.act_apply x μ (measurableSet_depthCylinder (n + x.toList.length) β)]
  congr 1
  ext α
  simp only [Set.mem_preimage, mem_depthCylinder_iff]
  constructor
  · intro h u hu
    have hlen : (x * u).toList.length < n + x.toList.length := by
      rw [FreeMonoid.toList_mul, List.length_append]
      omega
    have hx := h (x * u) hlen
    rwa [wordShift_apply_mul] at hx
  · intro h w hw
    by_cases hxw : IsWordPrefix x w
    · obtain ⟨u, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxw
      rw [FreeMonoid.toList_mul, List.length_append] at hw
      rw [wordShift_apply_mul]
      exact h u (by omega)
    · rw [wordShift_apply_of_not_prefix hxw, hβ w hw hxw]

/-- **Shifted cylinder evaluation (`eq:blah3`, `main.tex:523`, zero branch)**:
if `β w ≠ 0` for some `w` of length `< n + |x|` not starting with `x`, then
`(x • μ)([β]_{n + |x|}) = 0`. -/
theorem act_apply_depthCylinder_of_not_prefix {Γ : Type*} [Finite Γ]
    (μ : SignedMultisetMeasure Γ) (x : FreeMonoid Γ) (n : ℕ) (β : FreeMonoid Γ → ℕ)
    (hβ : ∃ w : FreeMonoid Γ, w.toList.length < n + x.toList.length ∧
      ¬ IsWordPrefix x w ∧ β w ≠ 0) :
    (MRAlgebra.act (R := ℝ) x μ).toSignedMeasure (depthCylinder (n + x.toList.length) β) = 0 := by
  rw [SignedMultisetMeasure.act_apply x μ (measurableSet_depthCylinder (n + x.toList.length) β)]
  have hempty : wordShift x ⁻¹' depthCylinder (n + x.toList.length) β = ∅ := by
    ext α
    simp only [Set.mem_preimage, mem_depthCylinder_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    rcases hβ with ⟨w, hwlen, hxw, hne⟩
    refine ⟨w, hwlen, ?_⟩
    rw [wordShift_apply_of_not_prefix hxw]
    exact Ne.symm hne
  rw [hempty, VectorMeasure.empty]

/-- Shifting a measure `μ ≡_n 0` by `x ∈ Σ*` gives `x • μ ≡_{n + |x|} 0`. -/
theorem agreeDepth_act {Γ : Type*} [Finite Γ] {μ : SignedMultisetMeasure Γ}
    (x : FreeMonoid Γ) {n : ℕ} (hμ : agreeDepth μ n) :
    agreeDepth (MRAlgebra.act (R := ℝ) x μ) (n + x.toList.length) := by
  intro β
  by_cases h : ∀ w : FreeMonoid Γ, w.toList.length < n + x.toList.length →
      ¬ IsWordPrefix x w → β w = 0
  · rw [act_apply_depthCylinder_of_prefix μ x n β h]
    exact hμ _
  · push Not at h
    exact act_apply_depthCylinder_of_not_prefix μ x n β h

/-! ## Ultrametric Norm and Metric Space Instances -/

/-- The ultrametric norm `‖μ‖` on `𝒮(ℕ^(Σ*))` (`main.tex:473-480`, with intended `2^{-n}`):
`‖μ‖ = (1 / 2) ^ n` where `n` is the least depth such that `¬ agreeDepth μ n`, or `0` if `μ = 0`. -/
noncomputable def ultrametricNorm {Γ : Type*} (μ : SignedMultisetMeasure Γ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, ¬ agreeDepth μ n then (1 / 2 : ℝ) ^ (Nat.find h) else 0

/-- Explicit formula for `ultrametricNorm μ` when `k` is the least depth violating `agreeDepth`. -/
theorem ultrametricNorm_eq_pow_of_min {Γ : Type*} {μ : SignedMultisetMeasure Γ} {k : ℕ}
    (hk : ¬ agreeDepth μ k) (hmin : ∀ m < k, agreeDepth μ m) :
    ultrametricNorm μ = (1 / 2 : ℝ) ^ k := by
  classical
  have hex : ∃ n : ℕ, ¬ agreeDepth μ n := ⟨k, hk⟩
  unfold ultrametricNorm
  simp only [hex, ↓reduceDIte]
  congr 1
  exact le_antisymm (Nat.find_min' hex hk) (by
    by_contra hlt
    exact Nat.find_spec hex (hmin _ (not_le.mp hlt)))

/-- `ultrametricNorm μ = 0` when `agreeDepth μ n` holds for all `n`. -/
theorem ultrametricNorm_eq_zero_of_forall {Γ : Type*} {μ : SignedMultisetMeasure Γ}
    (h : ∀ n : ℕ, agreeDepth μ n) :
    ultrametricNorm μ = 0 := by
  classical
  unfold ultrametricNorm
  have hnot : ¬ ∃ n : ℕ, ¬ agreeDepth μ n := by
    push Not
    exact h
  simp only [hnot, ↓reduceDIte]

/-- `ultrametricNorm μ` is nonnegative. -/
theorem ultrametricNorm_nonneg {Γ : Type*} (μ : SignedMultisetMeasure Γ) :
    0 ≤ ultrametricNorm μ := by
  classical
  unfold ultrametricNorm
  split_ifs
  · positivity
  · exact le_rfl

/-- `ultrametricNorm μ ≤ 1`. -/
theorem ultrametricNorm_le_one {Γ : Type*} (μ : SignedMultisetMeasure Γ) :
    ultrametricNorm μ ≤ 1 := by
  classical
  unfold ultrametricNorm
  split_ifs with h
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

/-- `ultrametricNorm 0 = 0`. -/
@[simp]
theorem ultrametricNorm_zero {Γ : Type*} :
    ultrametricNorm (0 : SignedMultisetMeasure Γ) = 0 := by
  classical
  unfold ultrametricNorm
  have h : ¬ ∃ n : ℕ, ¬ agreeDepth (0 : SignedMultisetMeasure Γ) n := by
    push Not
    exact agreeDepth_zero_measure
  simp [h]

/-- `ultrametricNorm μ = 0 ↔ μ = 0`. -/
theorem ultrametricNorm_eq_zero_iff {Γ : Type*} [Finite Γ] (μ : SignedMultisetMeasure Γ) :
    ultrametricNorm μ = 0 ↔ μ = 0 := by
  cases nonempty_fintype Γ
  classical
  constructor
  · intro h0
    unfold ultrametricNorm at h0
    split_ifs at h0 with h
    · exfalso
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (Nat.find h) := by positivity
      linarith
    · push Not at h
      apply SignedMultisetMeasure.ext
      apply signedMeasure_ext_depthCylinder
      intro n α
      rw [SignedMultisetMeasure.toSignedMeasure_zero]
      exact h n α
  · rintro rfl
    exact ultrametricNorm_zero

/-- `ultrametricNorm (-μ) = ultrametricNorm μ`. -/
@[simp]
theorem ultrametricNorm_neg {Γ : Type*} (μ : SignedMultisetMeasure Γ) :
    ultrametricNorm (-μ) = ultrametricNorm μ := by
  classical
  unfold ultrametricNorm
  have heq : (∃ n : ℕ, ¬ agreeDepth (-μ) n) ↔ (∃ n : ℕ, ¬ agreeDepth μ n) := by
    simp [agreeDepth_neg_iff]
  by_cases h₁ : ∃ n : ℕ, ¬ agreeDepth (-μ) n
  · have h₂ : ∃ n : ℕ, ¬ agreeDepth μ n := heq.mp h₁
    simp only [h₁, h₂, ↓reduceDIte]
    congr 1
    refine Nat.find_congr' ?_
    intro n
    simp [agreeDepth_neg_iff]
  · have h₂ : ¬ ∃ n : ℕ, ¬ agreeDepth μ n := mt heq.mpr h₁
    simp only [h₁, h₂, ↓reduceDIte]

/-- Exact threshold characterization: `‖μ‖ < (1 / 2) ^ n ↔ agreeDepth μ n`. -/
theorem ultrametricNorm_lt_pow_iff {Γ : Type*} [Finite Γ] (μ : SignedMultisetMeasure Γ) (n : ℕ) :
    ultrametricNorm μ < (1 / 2 : ℝ) ^ n ↔ agreeDepth μ n := by
  classical
  unfold ultrametricNorm
  split_ifs with h
  · constructor
    · intro hlt
      have hgt : n < Nat.find h := by
        by_contra hle
        push Not at hle
        have hge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (Nat.find h) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        linarith
      exact not_not.mp (Nat.find_min h hgt)
    · intro hagree
      have hgt : n < Nat.find h := by
        by_contra hle
        push Not at hle
        exact Nat.find_spec h (agreeDepth_anti hle hagree)
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt
  · push Not at h
    exact ⟨fun _ ↦ h n, fun _ ↦ by positivity⟩

/-- Exact closed-ball characterization: `‖μ‖ ≤ (1 / 2) ^ (n + 1) ↔ agreeDepth μ n`. -/
theorem ultrametricNorm_le_pow_succ_iff {Γ : Type*} [Finite Γ]
    (μ : SignedMultisetMeasure Γ) (n : ℕ) :
    ultrametricNorm μ ≤ (1 / 2 : ℝ) ^ (n + 1) ↔ agreeDepth μ n := by
  classical
  rw [← ultrametricNorm_lt_pow_iff]
  unfold ultrametricNorm
  split_ifs with h
  · constructor
    · intro hle
      have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
      linarith
    · intro hlt
      have hgt : n < Nat.find h := by
        by_contra hle
        push Not at hle
        have hge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (Nat.find h) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        linarith
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
  · constructor <;> intro _ <;> positivity

/-- Strong ultrametric triangle inequality: `‖μ + ν‖ ≤ max ‖μ‖ ‖ν‖`. -/
theorem ultrametricNorm_add_le_max {Γ : Type*} [Finite Γ]
    (μ ν : SignedMultisetMeasure Γ) :
    ultrametricNorm (μ + ν) ≤ max (ultrametricNorm μ) (ultrametricNorm ν) := by
  classical
  by_cases h : ∃ n : ℕ, ¬ agreeDepth (μ + ν) n
  · have hval : ultrametricNorm (μ + ν) = (1 / 2 : ℝ) ^ (Nat.find h) := by
      simp [ultrametricNorm, h]
    rw [hval]
    by_contra hlt
    push Not at hlt
    have hμ : agreeDepth μ (Nat.find h) :=
      (ultrametricNorm_lt_pow_iff μ (Nat.find h)).mp (lt_of_le_of_lt (le_max_left _ _) hlt)
    have hν : agreeDepth ν (Nat.find h) :=
      (ultrametricNorm_lt_pow_iff ν (Nat.find h)).mp (lt_of_le_of_lt (le_max_right _ _) hlt)
    exact Nat.find_spec h (agreeDepth_add hμ hν)
  · have hval : ultrametricNorm (μ + ν) = 0 := by simp [ultrametricNorm, h]
    rw [hval]
    exact le_trans (ultrametricNorm_nonneg μ) (le_max_left _ _)

/-- Ultrametric `MetricSpace` on `SignedMultisetMeasure Γ` (`main.tex:478`). -/
noncomputable instance instMetricSpaceSignedMultisetMeasure {Γ : Type*} [Fintype Γ] :
    MetricSpace (SignedMultisetMeasure Γ) where
  dist μ ν := ultrametricNorm (μ - ν)
  dist_self μ := by simp
  dist_comm μ ν := by
    show ultrametricNorm (μ - ν) = ultrametricNorm (ν - μ)
    rw [← neg_sub ν μ, ultrametricNorm_neg]
  dist_triangle μ ν ξ := by
    show ultrametricNorm (μ - ξ) ≤ ultrametricNorm (μ - ν) + ultrametricNorm (ν - ξ)
    have hsub : μ - ξ = (μ - ν) + (ν - ξ) := by abel
    rw [hsub]
    calc ultrametricNorm ((μ - ν) + (ν - ξ))
        ≤ max (ultrametricNorm (μ - ν)) (ultrametricNorm (ν - ξ)) :=
          ultrametricNorm_add_le_max _ _
      _ ≤ ultrametricNorm (μ - ν) + ultrametricNorm (ν - ξ) :=
          max_le (le_add_of_nonneg_right (ultrametricNorm_nonneg _))
            (le_add_of_nonneg_left (ultrametricNorm_nonneg _))
  eq_of_dist_eq_zero {μ ν} h := by
    have h' : ultrametricNorm (μ - ν) = 0 := h
    exact sub_eq_zero.mp ((ultrametricNorm_eq_zero_iff (μ - ν)).mp h')

/-- Explicit formula for `dist` on `SignedMultisetMeasure Γ`. -/
theorem dist_signed_eq {Γ : Type*} [Fintype Γ] (μ ν : SignedMultisetMeasure Γ) :
    dist μ ν = ultrametricNorm (μ - ν) := by rfl

/-- Strong ultrametric inequality for `dist` on `SignedMultisetMeasure Γ`. -/
theorem dist_signed_ultrametric {Γ : Type*} [Fintype Γ] (μ ν ξ : SignedMultisetMeasure Γ) :
    dist μ ξ ≤ max (dist μ ν) (dist ν ξ) := by
  simp only [dist_signed_eq]
  have hsub : μ - ξ = (μ - ν) + (ν - ξ) := by abel
  rw [hsub]
  exact ultrametricNorm_add_le_max _ _

/-- Induced ultrametric `MetricSpace` on `ProbMultisetMeasure Γ` (`main.tex:480`). -/
noncomputable instance instMetricSpaceProbMultisetMeasure {Γ : Type*} [Fintype Γ] :
    MetricSpace (ProbMultisetMeasure Γ) :=
  MetricSpace.induced ProbMultisetMeasure.toSigned ProbMultisetMeasure.toSigned_injective
    inferInstance

/-- Explicit formula for `dist` on `ProbMultisetMeasure Γ`. -/
theorem dist_prob_eq {Γ : Type*} [Fintype Γ] (μ ν : ProbMultisetMeasure Γ) :
    dist μ ν = ultrametricNorm (μ.toSigned - ν.toSigned) := by rfl

/-- Strong ultrametric inequality for `dist` on `ProbMultisetMeasure Γ`. -/
theorem dist_prob_ultrametric {Γ : Type*} [Fintype Γ] (μ ν ξ : ProbMultisetMeasure Γ) :
    dist μ ξ ≤ max (dist μ ν) (dist ν ξ) :=
  dist_signed_ultrametric μ.toSigned ν.toSigned ξ.toSigned

/-! ## Completeness of `𝒟(ℕ^(Σ*))` via Kolmogorov Extension and Incompleteness of `𝒮(ℕ^(Σ*))` -/

private lemma measure_eq_map_restrict_of_agreeDepth {Γ : Type*} [Fintype Γ]
    (μ ν : ProbMultisetMeasure Γ) {n : ℕ}
    (h : agreeDepth (μ.toSigned - ν.toSigned) n) (J : Finset (FreeMonoid Γ))
    (hJ : J ⊆ (FiniteTree.ltLen n).carrier) :
    μ.toMeasure.map J.restrict = ν.toMeasure.map J.restrict := by
  classical
  have hAgreeM : ∀ α : FreeMonoid Γ → ℕ,
      μ.toMeasure (depthCylinder n α) = ν.toMeasure (depthCylinder n α) := by
    intro α
    have h0 := h α
    rw [SignedMultisetMeasure.toSignedMeasure_sub, sub_apply, sub_eq_zero,
      ProbMultisetMeasure.toSigned_apply_measurable _ (measurableSet_depthCylinder n α),
      ProbMultisetMeasure.toSigned_apply_measurable _ (measurableSet_depthCylinder n α),
      measureReal_def, measureReal_def] at h0
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0
  let A : Finset (FreeMonoid Γ) := (FiniteTree.ltLen n).carrier
  have hA : μ.toMeasure.map A.restrict = ν.toMeasure.map A.restrict := by
    have : Countable (Π _ : A, ℕ) := inferInstance
    apply Measure.ext_of_singleton
    intro f
    have hmeas_f : MeasurableSet ({f} : Set (Π _ : A, ℕ)) := measurableSet_singleton f
    rw [Measure.map_apply A.measurable_restrict hmeas_f,
      Measure.map_apply A.measurable_restrict hmeas_f]
    let α : FreeMonoid Γ → ℕ := fun w ↦ if hw : w ∈ A then f ⟨w, hw⟩ else 0
    have hpre : A.restrict ⁻¹' ({f} : Set (Π _ : A, ℕ)) = depthCylinder n α := by
      ext β
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_depthCylinder_iff]
      constructor
      · intro hβ w hw
        have hwA : w ∈ A := FiniteTree.mem_ltLen_iff.mpr hw
        have hpt := congrFun hβ ⟨w, hwA⟩
        simpa [Finset.restrict, α, hwA] using hpt
      · intro hβ
        funext ⟨w, hwA⟩
        have hw : w.toList.length < n := FiniteTree.mem_ltLen_iff.mp hwA
        simpa [Finset.restrict, α, hwA] using hβ w hw
    rw [hpre]
    exact hAgreeM α
  have hcomp : J.restrict (π := fun _ : FreeMonoid Γ ↦ ℕ) =
      (Finset.restrict₂ (π := fun _ : FreeMonoid Γ ↦ ℕ) hJ) ∘ A.restrict :=
    rfl
  have hmeasR : Measurable (Finset.restrict₂ (π := fun _ : FreeMonoid Γ ↦ ℕ) hJ) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [hcomp, ← Measure.map_map hmeasR A.measurable_restrict,
    ← Measure.map_map hmeasR A.measurable_restrict, hA]

/-- **`ProbMultisetMeasure Γ` is a complete metric space** under the ultrametric `d`, proved via
Mathlib's Kolmogorov extension theorem (`MeasureTheory.projectiveLimit`). -/
noncomputable instance instCompleteSpaceProbMultisetMeasure {Γ : Type*} [Fintype Γ] :
    CompleteSpace (ProbMultisetMeasure Γ) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hstab : ∀ n : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      agreeDepth ((u j).toSigned - (u k).toSigned) n := by
    intro n
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ n) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    exact (ultrametricNorm_lt_pow_iff ((u j).toSigned - (u k).toSigned) n).mp (hN j hj k hk)
  let N : ℕ → ℕ := fun n ↦ Classical.choose (hstab n)
  have hN : ∀ n j k, N n ≤ j → N n ≤ k → agreeDepth ((u j).toSigned - (u k).toSigned) n :=
    fun n j k hj hk ↦ Classical.choose_spec (hstab n) j hj k hk
  let depthOf (J : Finset (FreeMonoid Γ)) : ℕ := J.sup fun w ↦ w.toList.length + 1
  have hsub_depth : ∀ J : Finset (FreeMonoid Γ), J ⊆ (FiniteTree.ltLen (depthOf J)).carrier := by
    intro J w hw
    rw [FiniteTree.mem_ltLen_iff]
    have hle : w.toList.length + 1 ≤ depthOf J :=
      Finset.le_sup (f := fun w : FreeMonoid Γ ↦ w.toList.length + 1) hw
    omega
  let P : ∀ J : Finset (FreeMonoid Γ), Measure (Π _ : J, ℕ) :=
    fun J ↦ (u (N (depthOf J))).toMeasure.map J.restrict
  have hP_prob : ∀ J : Finset (FreeMonoid Γ), IsProbabilityMeasure (P J) := fun J ↦
    (Measure.isProbabilityMeasure_map_iff J.measurable_restrict.aemeasurable).mpr inferInstance
  have hP_stab : ∀ (J : Finset (FreeMonoid Γ)) (k : ℕ), N (depthOf J) ≤ k →
      (u k).toMeasure.map J.restrict = P J := by
    intro J k hk
    exact measure_eq_map_restrict_of_agreeDepth (u k) (u (N (depthOf J)))
      (hN (depthOf J) k (N (depthOf J)) hk le_rfl) J (hsub_depth J)
  have hP_proj : IsProjectiveMeasureFamily (α := fun _ : FreeMonoid Γ ↦ ℕ) P := by
    intro I J hJI
    let M := max (N (depthOf I)) (N (depthOf J))
    have hI := hP_stab I M (le_max_left _ _)
    have hJ := hP_stab J M (le_max_right _ _)
    have hmeasR : Measurable (Finset.restrict₂ (π := fun _ : FreeMonoid Γ ↦ ℕ) hJI) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [← hI, ← hJ, Measure.map_map hmeasR I.measurable_restrict]
    rfl
  let μlim : ProbMultisetMeasure Γ :=
    { toMeasure := MeasureTheory.projectiveLimit (α := fun _ : FreeMonoid Γ ↦ ℕ) P hP_proj
      isProbabilityMeasure :=
        MeasureTheory.isProbabilityMeasure_projectiveLimit (α := fun _ : FreeMonoid Γ ↦ ℕ)
          hP_proj }
  refine ⟨μlim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let A : Finset (FreeMonoid Γ) := (FiniteTree.ltLen n).carrier
  refine ⟨max (N n) (N (depthOf A)), fun k hk ↦ ?_⟩
  have hAgree : agreeDepth ((u k).toSigned - μlim.toSigned) n := by
    intro α
    rw [SignedMultisetMeasure.toSignedMeasure_sub, sub_apply,
      ProbMultisetMeasure.toSigned_apply_measurable _ (measurableSet_depthCylinder n α),
      ProbMultisetMeasure.toSigned_apply_measurable _ (measurableSet_depthCylinder n α),
      sub_eq_zero, measureReal_def, measureReal_def]
    congr 1
    let f : Π _ : A, ℕ := A.restrict α
    have hcyl : depthCylinder n α = A.restrict ⁻¹' ({f} : Set (Π _ : A, ℕ)) := by
      ext β
      simp only [mem_depthCylinder_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hβ
        funext ⟨w, hwA⟩
        exact hβ w (FiniteTree.mem_ltLen_iff.mp hwA)
      · intro hβ w hw
        have hwA : w ∈ A := FiniteTree.mem_ltLen_iff.mpr hw
        exact congrFun hβ ⟨w, hwA⟩
    have hmeas_f : MeasurableSet ({f} : Set (Π _ : A, ℕ)) := measurableSet_singleton f
    have hlim_map : μlim.toMeasure.map A.restrict = P A :=
      (MeasureTheory.isProjectiveLimit_projectiveLimit (α := fun _ : FreeMonoid Γ ↦ ℕ) hP_proj) A
    have huk_map : (u k).toMeasure.map A.restrict = P A :=
      hP_stab A k (le_trans (le_max_right _ _) hk)
    rw [hcyl, ← Measure.map_apply A.measurable_restrict hmeas_f,
      ← Measure.map_apply A.measurable_restrict hmeas_f, hlim_map, huk_map]
  have hlt : dist (u k) μlim < (1 / 2 : ℝ) ^ n :=
    (ultrametricNorm_lt_pow_iff _ n).mpr hAgree
  exact lt_trans hlt hn

/-- **Case-1 Disproof (`main.tex:551`)**: for any nonempty finite alphabet `Γ`, the full signed
measure space `𝒮(ℕ^(Σ*))` is NOT complete under the ultrametric `d`.
Witness: `μ_k = ∑_{j=0}^{k-1} (δ_{{a^{j+1}}} - δ_∅)` is Cauchy with `μ_k([0]_{n+1}) = -n` for
all `k ≥ n`, violating finiteness of the negative Jordan variation of any limit signed measure. -/
theorem signedMultisetMeasure_not_completeSpace {Γ : Type*} [Fintype Γ] [Nonempty Γ] :
    ¬ CompleteSpace (SignedMultisetMeasure Γ) := by
  classical
  intro hcomp
  let a : FreeMonoid Γ := FreeMonoid.of (Classical.arbitrary Γ)
  let term (j : ℕ) : SignedMultisetMeasure Γ :=
    SignedMultisetMeasure.dirac (Pi.single (a ^ (j + 1)) 1) - SignedMultisetMeasure.dirac 0
  let u (k : ℕ) : SignedMultisetMeasure Γ := ∑ j ∈ Finset.range k, term j
  have hlen_pow : ∀ m : ℕ, (a ^ m).toList.length = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ih]
      simp [a]
  have hterm_agree : ∀ j : ℕ, agreeDepth (term j) (j + 1) := by
    intro j α
    simp only [term, SignedMultisetMeasure.toSignedMeasure_sub, sub_apply,
      SignedMultisetMeasure.toSignedMeasure_dirac]
    have hmem : (Pi.single (a ^ (j + 1)) 1 : FreeMonoid Γ → ℕ) ∈ depthCylinder (j + 1) α ↔
        (0 : FreeMonoid Γ → ℕ) ∈ depthCylinder (j + 1) α := by
      simp only [mem_depthCylinder_iff]
      refine forall₂_congr fun w hw ↦ ?_
      have hne : w ≠ a ^ (j + 1) := by
        intro heq
        rw [heq, hlen_pow] at hw
        exact lt_irrefl _ hw
      simp [hne]
    by_cases h0 : (0 : FreeMonoid Γ → ℕ) ∈ depthCylinder (j + 1) α
    · rw [VectorMeasure.dirac_apply_of_mem (measurableSet_depthCylinder _ _) (hmem.mpr h0),
        VectorMeasure.dirac_apply_of_mem (measurableSet_depthCylinder _ _) h0, sub_self]
    · rw [VectorMeasure.dirac_apply_of_notMem (mt hmem.mp h0),
        VectorMeasure.dirac_apply_of_notMem h0, sub_self]
  have hterm_eval_lt : ∀ {j n : ℕ}, j < n →
      (term j).toSignedMeasure (depthCylinder (n + 1) 0) = -1 := by
    intro j n hjn
    simp only [term, SignedMultisetMeasure.toSignedMeasure_sub, sub_apply,
      SignedMultisetMeasure.toSignedMeasure_dirac]
    have h0 : (0 : FreeMonoid Γ → ℕ) ∈ depthCylinder (n + 1) 0 := by
      simp [mem_depthCylinder_iff]
    have h1 : (Pi.single (a ^ (j + 1)) 1 : FreeMonoid Γ → ℕ) ∉ depthCylinder (n + 1) 0 := by
      intro hm
      have hpt := mem_depthCylinder_iff.mp hm (a ^ (j + 1)) (by rw [hlen_pow]; omega)
      simp at hpt
    rw [VectorMeasure.dirac_apply_of_notMem h1,
      VectorMeasure.dirac_apply_of_mem (measurableSet_depthCylinder _ _) h0]
    norm_num
  have hterm_eval_ge : ∀ {j n : ℕ}, n ≤ j →
      (term j).toSignedMeasure (depthCylinder (n + 1) 0) = 0 := by
    intro j n hnj
    exact agreeDepth_anti (Nat.succ_le_succ hnj) (hterm_agree j) 0
  have hsum_apply : ∀ (F : Finset ℕ) (f : ℕ → SignedMultisetMeasure Γ) (E : Set (FreeMonoid Γ → ℕ)),
      (∑ j ∈ F, (f j).toSignedMeasure) E = ∑ j ∈ F, (f j).toSignedMeasure E := by
    intro F f E
    induction F using Finset.induction_on with
    | empty => simp
    | insert x F hx ih => simp [Finset.sum_insert hx, ih]
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hagree_diff : ∀ p q, N ≤ p → p ≤ q → agreeDepth (u q - u p) N := by
      intro p q hNp hpq
      have hdiff : u q - u p = ∑ j ∈ Finset.Ico p q, term j := by
        simp only [u]
        rw [← Finset.sum_range_add_sum_Ico term hpq, add_sub_cancel_left]
      rw [hdiff]
      intro α
      rw [SignedMultisetMeasure.toSignedMeasure_sum, hsum_apply]
      exact Finset.sum_eq_zero fun j hj ↦
        agreeDepth_anti (by have := (Finset.mem_Ico.mp hj).1; omega) (hterm_agree j) α
    have hlt : dist (u m) (u k) < (1 / 2 : ℝ) ^ N := by
      rcases le_total m k with hmk | hkm
      · rw [dist_comm]
        exact (ultrametricNorm_lt_pow_iff _ N).mpr (hagree_diff m k hm hmk)
      · exact (ultrametricNorm_lt_pow_iff _ N).mpr (hagree_diff k m hk hkm)
    exact lt_trans hlt hN
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hμ_val : ∀ n : ℕ, μ.toSignedMeasure (depthCylinder (n + 1) 0) = -(n : ℝ) := by
    intro n
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hμ) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
    let k := max K n
    have hagree : agreeDepth (u k - μ) (n + 1) :=
      (ultrametricNorm_lt_pow_iff _ (n + 1)).mp (hK k (le_max_left K n))
    have heq : (u k).toSignedMeasure (depthCylinder (n + 1) 0) =
        μ.toSignedMeasure (depthCylinder (n + 1) 0) := by
      have h0 := hagree 0
      rw [SignedMultisetMeasure.toSignedMeasure_sub, sub_apply, sub_eq_zero] at h0
      exact h0
    rw [← heq, SignedMultisetMeasure.toSignedMeasure_sum, hsum_apply,
      ← Finset.sum_range_add_sum_Ico (fun j ↦ (term j).toSignedMeasure (depthCylinder (n + 1) 0))
        (le_max_right K n)]
    have h1 : ∑ j ∈ Finset.range n, (term j).toSignedMeasure (depthCylinder (n + 1) 0) =
        -(n : ℝ) := by
      have hcongr : ∑ j ∈ Finset.range n, (term j).toSignedMeasure (depthCylinder (n + 1) 0) =
          ∑ _j ∈ Finset.range n, (-1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hterm_eval_lt (Finset.mem_range.mp hj)
      rw [hcongr]
      simp
    have h2 : ∑ j ∈ Finset.Ico n k, (term j).toSignedMeasure (depthCylinder (n + 1) 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hterm_eval_ge (Finset.mem_Ico.mp hj).1
    rw [h1, h2, add_zero]
  let ν := μ.toSignedMeasure
  let posM := ν.toJordanDecomposition.posPart
  let negM := ν.toJordanDecomposition.negPart
  obtain ⟨n, hn⟩ := exists_nat_gt (negM Set.univ).toReal
  have hge : -(negM Set.univ).toReal ≤ ν (depthCylinder (n + 1) 0) := by
    have hmeas := measurableSet_depthCylinder (Γ := Γ) (n + 1) 0
    have hjd := congrArg (fun m : SignedMeasure (FreeMonoid Γ → ℕ) ↦ m (depthCylinder (n + 1) 0))
      (SignedMeasure.toSignedMeasure_toJordanDecomposition ν).symm
    rw [hjd, JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hmeas,
      Measure.toSignedMeasure_apply_measurable hmeas, measureReal_def, measureReal_def]
    have hpos : 0 ≤ (posM (depthCylinder (n + 1) 0)).toReal := ENNReal.toReal_nonneg
    have hneg : (negM (depthCylinder (n + 1) 0)).toReal ≤ (negM Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top negM Set.univ) (measure_mono (Set.subset_univ _))
    linarith
  have hval := hμ_val n
  linarith

/-! ## `CommMonoid` Instance on `𝒟(ℕ^(Σ*))` -/

/-- Canonical `One` (`δ_∅`) on `ProbMultisetMeasure Γ`. -/
noncomputable instance instOneProbMultisetMeasure {Γ : Type*} : One (ProbMultisetMeasure Γ) where
  one := ProbMultisetMeasure.dirac 0

/-- Canonical `Mul` (convolution) on `ProbMultisetMeasure Γ`. -/
noncomputable instance instMulProbMultisetMeasure {Γ : Type*} : Mul (ProbMultisetMeasure Γ) where
  mul := ProbMultisetMeasure.conv

/-- `toSigned` sends `1` to `1`. -/
theorem ProbMultisetMeasure.toSigned_one {Γ : Type*} :
    ((1 : ProbMultisetMeasure Γ)).toSigned = 1 := by
  change (ProbMultisetMeasure.dirac 0).toSigned = 1
  rw [ProbMultisetMeasure.toSigned_dirac]
  apply SignedMultisetMeasure.ext
  rw [SignedMultisetMeasure.toSignedMeasure_dirac, SignedMultisetMeasure.toSignedMeasure_one]

/-- `toSigned` is multiplicative on `ProbMultisetMeasure Γ`. -/
theorem ProbMultisetMeasure.toSigned_mul {Γ : Type*}
    (μ ν : ProbMultisetMeasure Γ) :
    (μ * ν).toSigned = μ.toSigned * ν.toSigned :=
  ProbMultisetMeasure.toSigned_conv μ ν

/-- `CommMonoid` instance on `ProbMultisetMeasure Γ` induced from `SignedMultisetMeasure Γ`. -/
noncomputable instance instCommMonoidProb {Γ : Type*} :
    CommMonoid (ProbMultisetMeasure Γ) where
  mul_assoc μ ν ξ := ProbMultisetMeasure.toSigned_injective (by
    simp only [ProbMultisetMeasure.toSigned_mul, mul_assoc])
  one_mul μ := ProbMultisetMeasure.toSigned_injective (by
    simp only [ProbMultisetMeasure.toSigned_mul, ProbMultisetMeasure.toSigned_one, one_mul])
  mul_one μ := ProbMultisetMeasure.toSigned_injective (by
    simp only [ProbMultisetMeasure.toSigned_mul, ProbMultisetMeasure.toSigned_one, mul_one])
  mul_comm μ ν := ProbMultisetMeasure.toSigned_injective (by
    simp only [ProbMultisetMeasure.toSigned_mul, mul_comm])

/-- `toSigned` as a `MonoidHom`. -/
noncomputable def ProbMultisetMeasure.toSignedMonoidHom (Γ : Type*) :
    ProbMultisetMeasure Γ →* SignedMultisetMeasure Γ where
  toFun := ProbMultisetMeasure.toSigned
  map_one' := ProbMultisetMeasure.toSigned_one
  map_mul' := ProbMultisetMeasure.toSigned_mul

/-- Application lemma for `ProbMultisetMeasure.toSignedMonoidHom`. -/
@[simp]
theorem ProbMultisetMeasure.toSignedMonoidHom_apply {Γ : Type*}
    (μ : ProbMultisetMeasure Γ) :
    ProbMultisetMeasure.toSignedMonoidHom Γ μ = μ.toSigned := by rfl

end Papers.arxiv_2507_10980
