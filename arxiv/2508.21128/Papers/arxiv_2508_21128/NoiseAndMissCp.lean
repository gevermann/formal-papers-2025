module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.Algebra.Polynomial.Degree.Defs

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Statistics.LinearModel.GaussianProjection
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import Mathlib.Tactic.Positivity

/-!
# Uniform Noise Bounds, Cost Differences, and Missing-Changepoint Lower Bounds

Formalizes Lemmas 10–15 of Zhang, Pein, and Eckley (`arXiv:2508.21128v1`) under standard Lean
axioms: local polynomial projections (`segSet`, `colSpan`, `localPolyFit`, `noiseProjQuad`),
uniform Gaussian quadratic-form bounds (`lemma_noiseLin_*`), mixed-term Cauchy–Schwarz bound
(`lemma_mixedtermNoisePolynomial`), cost reduction and extra-changepoint bounds
(`lemma_costReductionEst`, `lemma_costExtraCp`), step-vs-polynomial lower bounds
(`lemma_meanMissCp*`), and missing-changepoint penalty lower bounds (`lemma_costMissingCp`).
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory Polynomial ProbabilityTheory Real
open scoped Matrix NNReal RealInnerProductSpace Topology

/-! ### Canonical Interval Subsets and Changepoint Geometry -/

section IntervalAndChangepoints

/-- Canonical half-open index subset `(a, b]` on `Fin m` (`a ≤ l.1 ∧ l.1 < b`). -/
def segSet (m a b : ℕ) : Finset (Fin m) := Finset.univ.filter fun l : Fin m ↦ a ≤ l.1 ∧ l.1 < b

lemma segSet_def (m a b : ℕ) :
    segSet m a b = Finset.univ.filter fun l : Fin m ↦ a ≤ l.1 ∧ l.1 < b := by rfl
@[simp, grind =]
lemma mem_segSet (m a b : ℕ) (l : Fin m) : l ∈ segSet m a b ↔ a ≤ l.1 ∧ l.1 < b := by
  simp [segSet_def]
lemma segSet_empty_of_le (m : ℕ) {a b : ℕ} (hab : b ≤ a) : segSet m a b = ∅ := by
  ext l; simp only [mem_segSet, Finset.notMem_empty, iff_false]; omega
lemma segSet_eq_univ (m : ℕ) : segSet m 0 m = Finset.univ := by ext l; simp [l.2]
lemma segSet_subset_segSet {m a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    segSet m a b ⊆ segSet m a' b' := fun l hl ↦ by
  rw [mem_segSet] at hl ⊢; exact ⟨ha.trans hl.1, lt_of_lt_of_le hl.2 hb⟩
lemma disjoint_segSet (m a b c : ℕ) : Disjoint (segSet m a b) (segSet m b c) := by
  rw [Finset.disjoint_left]; intro l h₁ h₂; rw [mem_segSet] at h₁ h₂; omega
lemma segSet_union_segSet (m : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segSet m a c = segSet m a b ∪ segSet m b c := by
  ext l; simp only [mem_segSet, Finset.mem_union]; omega
lemma intervalCost_eq_sum_segSet {m : ℕ} (z : Fin m → ℝ) (a b : ℕ) :
    intervalCost z a b = ∑ l ∈ segSet m a b, z l ^ 2 := by
  rw [intervalCost_def, segSet_def, Finset.sum_filter]
lemma intervalCost_add_of_le {m : ℕ} (z : Fin m → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalCost z a b + intervalCost z b c = intervalCost z a c := by
  rw [intervalCost_eq_sum_segSet, intervalCost_eq_sum_segSet, intervalCost_eq_sum_segSet,
    segSet_union_segSet m hab hbc, Finset.sum_union (disjoint_segSet m a b c)]
lemma intervalCost_congr_segSet {m : ℕ} {z₁ z₂ : Fin m → ℝ} {a b : ℕ}
    (h : ∀ l ∈ segSet m a b, z₁ l = z₂ l) : intervalCost z₁ a b = intervalCost z₂ a b := by
  rw [intervalCost_eq_sum_segSet, intervalCost_eq_sum_segSet]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [h l hl]
@[simp, grind =]
lemma AnomalyPartition.cpBoundary_zero {m : ℕ} (A : AnomalyPartition m) : A.cpBoundary 0 = 0 := by
  simp [AnomalyPartition.cpBoundary_def]
@[simp, grind =]
lemma AnomalyPartition.cpBoundary_last {m : ℕ} (A : AnomalyPartition m) :
    A.cpBoundary (2 * A.K + 1) = m := by
  simp [AnomalyPartition.cpBoundary_def, show (2 * A.K + 1) % 2 = 1 by omega,
    show (2 * A.K + 1) / 2 = A.K by omega]
lemma AnomalyPartition.cpBoundary_even {m : ℕ} (A : AnomalyPartition m) (j : ℕ) :
    A.cpBoundary (2 * j) = A.gapStart j := by
  simp [AnomalyPartition.cpBoundary_def, show (2 * j) % 2 = 0 by omega,
    show (2 * j) / 2 = j by omega]
lemma AnomalyPartition.cpBoundary_odd {m : ℕ} (A : AnomalyPartition m) (j : ℕ) :
    A.cpBoundary (2 * j + 1) = A.gapStop j := by
  simp [AnomalyPartition.cpBoundary_def, show (2 * j + 1) % 2 = 1 by omega,
    show (2 * j + 1) / 2 = j by omega]

lemma AnomalyPartition.cpBoundary_le_succ {m : ℕ} (A : AnomalyPartition m) {k : ℕ}
    (hk : k ≤ 2 * A.K) : A.cpBoundary k ≤ A.cpBoundary (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [A.cpBoundary_even, A.cpBoundary_odd]; exact A.gapStart_le_gapStop (by omega)
  · have hj : j < A.K := by omega
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, A.cpBoundary_odd, A.cpBoundary_even,
      A.gapStop_lt hj, A.gapStart_succ hj]; exact (A.lt_of ⟨j, hj⟩).le

lemma AnomalyPartition.cpBoundary_le_m {m : ℕ} (A : AnomalyPartition m) {k : ℕ}
    (hk : k ≤ 2 * A.K + 1) : A.cpBoundary k ≤ m := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [A.cpBoundary_even, A.gapStart_def]; split_ifs with h
    · exact A.stop_le ⟨j - 1, by omega⟩
    · exact Nat.zero_le m
  · rw [A.cpBoundary_odd, A.gapStop_def]; split_ifs with h
    · exact (A.lt_of ⟨j, h⟩).le.trans (A.stop_le ⟨j, h⟩)
    · exact le_rfl

lemma AnomalyPartition.signal_eq_cpValue {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    {k : ℕ} (hk : k ≤ 2 * A.K) {l : Fin m}
    (hl : l ∈ segSet m (A.cpBoundary k) (A.cpBoundary (k + 1))) :
    A.signal μ l = A.cpValue μ k := by
  rw [mem_segSet] at hl; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj : j ≤ A.K := by omega
    rw [A.cpBoundary_even, A.cpBoundary_odd] at hl
    have hnot : ¬ A.mem l := fun hmem ↦ by
      obtain ⟨r, hrl, hru⟩ := (A.mem_def l).mp hmem
      rcases lt_or_ge r.1 j with hrj | hrj
      · have hgs : A.gapStart j = A.stop ⟨j - 1, by omega⟩ := by
          simp [AnomalyPartition.gapStart_def, show 0 < j by omega, hj]
        rw [hgs] at hl
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hrj) with hreq | hrlt
        · rw [show r = ⟨j - 1, by omega⟩ from Fin.ext hreq] at hru; omega
        · have := A.start_lt_stop_of_lt (show r < ⟨j - 1, by omega⟩ from hrlt)
          have := A.lt_of ⟨j - 1, by omega⟩; omega
      · have hjK : j < A.K := lt_of_le_of_lt hrj r.2; rw [A.gapStop_lt hjK] at hl
        rcases eq_or_lt_of_le hrj with hreq | hrlt
        · rw [show r = ⟨j, hjK⟩ from Fin.ext hreq.symm] at hrl; omega
        · have := A.start_lt_stop_of_lt (show ⟨j, hjK⟩ < r from hrlt)
          have := A.lt_of ⟨j, hjK⟩; omega
    rw [A.signal_of_not_mem μ hnot, AnomalyPartition.cpValue_def]; split_ifs <;> first | omega | rfl
  · have hj : j < A.K := by omega
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, A.cpBoundary_odd, A.cpBoundary_even,
      A.gapStop_lt hj, A.gapStart_succ hj] at hl
    rw [A.signal_of_mem μ hl, AnomalyPartition.cpValue_def]
    split_ifs <;> [exact congrArg μ (Fin.ext (by dsimp; omega)); omega]

lemma AnomalyPartition.abs_cpValue_sub_eq_cpJump {m : ℕ} (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2 * A.K) :
    |A.cpValue μ k - A.cpValue μ (k - 1)| = A.cpJump μ k := by
  rw [AnomalyPartition.cpJump_def, AnomalyPartition.cpValue_def, AnomalyPartition.cpValue_def]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩ <;> split_ifs <;> try omega
  · rw [zero_sub, abs_neg]
  · rw [sub_zero]; congr 2; exact Fin.ext (show (2 * j + 1) / 2 = (2 * j + 1 - 1) / 2 by omega)

lemma AnomalyPartition.cpBoundary_gaps_ge_of_assump {m n : ℕ} {A : AnomalyPartition m}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2 * A.K) :
    let jk : Fin A.K := ⟨(k - 1) / 2, by omega⟩
    (σ₀ ^ 2 / μ jk ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤
        ((A.cpBoundary k - A.cpBoundary (k - 1) : ℕ) : ℝ) ∧
      (σ₀ ^ 2 / μ jk ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤
        ((A.cpBoundary (k + 1) - A.cpBoundary k : ℕ) : ℝ) := by
  intro jk; dsimp only [jk]; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj1 : 1 ≤ j := by omega
    have hjK : j - 1 < A.K := by omega
    have hgs : A.gapStart j = A.stop ⟨j - 1, hjK⟩ := by
      simpa [Nat.sub_add_cancel hj1] using A.gapStart_succ hjK
    rw [show (⟨(2 * j - 1) / 2, by omega⟩ : Fin A.K) = ⟨j - 1, hjK⟩ from Fin.ext (by dsimp; omega),
      show A.cpBoundary (2 * j) - A.cpBoundary (2 * j - 1) =
        A.stop ⟨j - 1, hjK⟩ - A.start ⟨j - 1, hjK⟩ by
          rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, A.cpBoundary_even, A.cpBoundary_odd,
            A.gapStop_lt hjK, hgs],
      show A.cpBoundary (2 * j + 1) - A.cpBoundary (2 * j) =
        A.gapStop (j - 1 + 1) - A.gapStart (j - 1 + 1) by
          rw [A.cpBoundary_odd, A.cpBoundary_even, Nat.sub_add_cancel hj1],
      Nat.cast_sub (A.lt_of ⟨j - 1, hjK⟩).le, Nat.cast_sub (A.gapStart_le_gapStop (by omega))]
    exact ⟨hseg.hlen _, hseg.hgap_right _⟩
  · have hjK : j < A.K := by omega
    rw [show (⟨(2 * j + 1 - 1) / 2, by omega⟩ : Fin A.K) = ⟨j, hjK⟩ from Fin.ext (by dsimp; omega),
      show A.cpBoundary (2 * j + 1) - A.cpBoundary (2 * j + 1 - 1) = A.gapStop j - A.gapStart j by
        rw [show 2 * j + 1 - 1 = 2 * j by omega, A.cpBoundary_odd, A.cpBoundary_even],
      show A.cpBoundary (2 * j + 1 + 1) - A.cpBoundary (2 * j + 1) =
        A.stop ⟨j, hjK⟩ - A.start ⟨j, hjK⟩ by
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, A.cpBoundary_even, A.cpBoundary_odd,
            A.gapStart_succ hjK, A.gapStop_lt hjK],
      Nat.cast_sub (A.gapStart_le_gapStop (by omega)), Nat.cast_sub (A.lt_of ⟨j, hjK⟩).le]
    exact ⟨hseg.hgap_left _, hseg.hlen _⟩

end IntervalAndChangepoints

/-! ### Local Polynomial Column Subspace, Projections, and Mixed Term (Lemma 11) -/

section LocalPolyProjection

/-- Column subspace `col(X_S)` in `EuclideanSpace ℝ S` spanned by columns of `X` on `S`. -/
noncomputable def colSpan {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) : Submodule ℝ (EuclideanSpace ℝ S) :=
  Submodule.span ℝ (Set.range fun j : κ ↦ WithLp.toLp 2 (fun l : S ↦ X l.1 j))

lemma colSpan_def {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m)) :
    colSpan X S = Submodule.span ℝ (Set.range fun j : κ ↦ WithLp.toLp 2 (fun l : S ↦ X l.1 j)) := by
  rfl

private lemma sum_smul_col_eq_mulVec {m : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (β : κ → ℝ) :
    (∑ j : κ, β j • WithLp.toLp 2 (fun l : S ↦ X l.1 j)) =
      WithLp.toLp 2 (fun l : S ↦ (X *ᵥ β) l.1) := by
  ext l; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma mulVec_mem_colSpan {m : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (β : κ → ℝ) :
    WithLp.toLp 2 (fun l : S ↦ (X *ᵥ β) l.1) ∈ colSpan X S := by
  rw [colSpan_def, Submodule.mem_span_range_iff_exists_fun]; exact ⟨β, sum_smul_col_eq_mulVec X S β⟩

lemma mem_colSpan_iff {m : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (v : EuclideanSpace ℝ S) :
    v ∈ colSpan X S ↔ ∃ β : κ → ℝ, v = WithLp.toLp 2 (fun l : S ↦ (X *ᵥ β) l.1) :=
  ⟨fun hv ↦ by obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
               exact ⟨β, sum_smul_col_eq_mulVec X S β⟩,
   fun ⟨β, h⟩ ↦ h ▸ mulVec_mem_colSpan X S β⟩

/-- Orthogonal projection `H_S z_S` of `z` restricted to `S` onto `colSpan X S`. -/
noncomputable def localPolyFit {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) : S → ℝ :=
  ((colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ z l.1))).ofLp

lemma localPolyFit_def {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) :
    localPolyFit X S z =
      ((colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ z l.1))).ofLp := by rfl

@[simp, grind =]
lemma toLp_localPolyFit {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) :
    WithLp.toLp 2 (localPolyFit X S z) =
      (colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ z l.1)) := by
  rw [localPolyFit_def, WithLp.toLp_ofLp]

lemma localPolyFit_mem_colSpan {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) :
    WithLp.toLp 2 (localPolyFit X S z) ∈ colSpan X S := by
  rw [toLp_localPolyFit]; exact Submodule.starProjection_apply_mem _ _

lemma exists_beta_localPolyFit {m : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) :
    ∃ β : κ → ℝ, ∀ l : S, localPolyFit X S z l = (X *ᵥ β) l.1 := by
  obtain ⟨β, hβ⟩ := (mem_colSpan_iff X S _).mp (localPolyFit_mem_colSpan X S z)
  exact ⟨β, fun l ↦ congrArg (fun v : EuclideanSpace ℝ S ↦ v.ofLp l) hβ⟩

lemma localPolyFit_add {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z₁ z₂ : Fin m → ℝ) :
    localPolyFit X S (z₁ + z₂) = localPolyFit X S z₁ + localPolyFit X S z₂ :=
  congrArg WithLp.ofLp ((colSpan X S).starProjection.map_add
    (WithLp.toLp 2 (fun l : S ↦ z₁ l.1)) (WithLp.toLp 2 (fun l : S ↦ z₂ l.1)))

lemma localPolyFit_sub {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z₁ z₂ : Fin m → ℝ) :
    localPolyFit X S (z₁ - z₂) = localPolyFit X S z₁ - localPolyFit X S z₂ :=
  congrArg WithLp.ofLp ((colSpan X S).starProjection.map_sub
    (WithLp.toLp 2 (fun l : S ↦ z₁ l.1)) (WithLp.toLp 2 (fun l : S ↦ z₂ l.1)))

lemma localPolyFit_smul {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (c : ℝ) (z : Fin m → ℝ) :
    localPolyFit X S (c • z) = c • localPolyFit X S z :=
  congrArg WithLp.ofLp ((colSpan X S).starProjection.map_smul c (WithLp.toLp 2 (fun l : S ↦ z l.1)))

lemma localPolyFit_of_mem {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m))
    {u : Fin m → ℝ} (hu : WithLp.toLp 2 (fun l : S ↦ u l.1) ∈ colSpan X S) :
    localPolyFit X S u = fun l : S ↦ u l.1 := by
  rw [localPolyFit_def, Submodule.starProjection_eq_self_iff.mpr hu]

lemma sub_localPolyFit_add_mem {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m))
    {u z : Fin m → ℝ} (hu : WithLp.toLp 2 (fun l : S ↦ u l.1) ∈ colSpan X S) (l : S) :
    (u + z) l.1 - localPolyFit X S (u + z) l = z l.1 - localPolyFit X S z l := by
  rw [localPolyFit_add, Pi.add_apply, localPolyFit_of_mem X S hu, Pi.add_apply]; ring

private lemma norm_sq_toLp {S : Type*} [Fintype S] (u : S → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ l : S, u l ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- Unconditional least-squares optimality of `localPolyFit X S z` over all `β : κ → ℝ`. -/
lemma localPolyFit_sum_sq_le {m : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) (β : κ → ℝ) :
    ∑ l : S, (z l.1 - localPolyFit X S z l) ^ 2 ≤ ∑ l : S, (z l.1 - (X *ᵥ β) l.1) ^ 2 := by
  let y : EuclideanSpace ℝ S := WithLp.toLp 2 (fun l : S ↦ z l.1)
  let p := (colSpan X S).starProjection y
  let u : EuclideanSpace ℝ S := WithLp.toLp 2 (fun l : S ↦ (X *ᵥ β) l.1)
  have hortho : ⟪y - p, p - u⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (colSpan X S) (y - p)).mp
      (Submodule.sub_starProjection_mem_orthogonal y) (p - u)
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (mulVec_mem_colSpan X S β))
  have hsq : ‖y - p‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
    rw [show y - u = (y - p) + (p - u) by abel, norm_add_sq_real, hortho]
    nlinarith [sq_nonneg ‖p - u‖]
  dsimp only [p] at hsq
  rwa [← toLp_localPolyFit,
    show y - WithLp.toLp 2 (localPolyFit X S z) =
      WithLp.toLp 2 (fun l : S ↦ z l.1 - localPolyFit X S z l) from rfl,
    show y - u = WithLp.toLp 2 (fun l : S ↦ z l.1 - (X *ᵥ β) l.1) from rfl,
    norm_sq_toLp, norm_sq_toLp] at hsq

/-- Whenever `gramMatrix (restrictedDesign X S)` has unit determinant, `localPolyFit X S z`
agrees pointwise with `l2TrendEstimate X S z`. -/
lemma localPolyFit_eq_l2TrendEstimate {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m))
    (hunit : IsUnit (gramMatrix (restrictedDesign X S)).det) (z : Fin m → ℝ) :
    (∀ l : S, localPolyFit X S z l = l2TrendEstimate X S z l.1) ∧
      ∑ l : S, (z l.1 - localPolyFit X S z l) ^ 2 =
        ∑ l : S, (z l.1 - l2TrendEstimate X S z l.1) ^ 2 := by
  obtain ⟨β₀, hβ₀⟩ := exists_beta_localPolyFit X S z
  have hmin : IsMinOn (olsObjective (restrictedDesign X S) (fun l : S ↦ z l.1)) Set.univ β₀ := by
    intro β _; change olsObjective _ _ β₀ ≤ olsObjective _ _ β
    rw [olsObjective_apply, olsObjective_apply]
    have hmul : ∀ (γ : κ → ℝ) (l : S), (restrictedDesign X S *ᵥ γ) l = (X *ᵥ γ) l.1 :=
      fun γ l ↦ by simp [Matrix.mulVec, dotProduct]
    simp_rw [hmul, show (∑ l : S, (z l.1 - (X *ᵥ β₀) l.1) ^ 2) =
      ∑ l : S, (z l.1 - localPolyFit X S z l) ^ 2 from
      Finset.sum_congr rfl fun l _ ↦ by rw [hβ₀ l]]
    exact localPolyFit_sum_sq_le X S z β
  have hβeq : β₀ = l2TrendParam X S z := by
    rw [l2TrendParam_def, ← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit]; exact hmin
  have hpt : ∀ l : S, localPolyFit X S z l = l2TrendEstimate X S z l.1 := fun l ↦ by
    rw [hβ₀ l, hβeq, l2TrendEstimate_def]
  exact ⟨hpt, Finset.sum_congr rfl fun l _ ↦ by rw [hpt l]⟩

/-- Quadratic form `e_Sᵀ H_S e_S = ‖H_S e_S‖²` of the orthogonal projection onto `colSpan X S`. -/
noncomputable def noiseProjQuad {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (e : Fin m → ℝ) : ℝ :=
  ‖(colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ e l.1))‖ ^ 2

lemma noiseProjQuad_def {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (e : Fin m → ℝ) :
    noiseProjQuad X S e =
      ‖(colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ e l.1))‖ ^ 2 := by rfl

lemma noiseProjQuad_nonneg {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (e : Fin m → ℝ) : 0 ≤ noiseProjQuad X S e := sq_nonneg _

lemma noiseProjQuad_empty {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ) (e : Fin m → ℝ) :
    noiseProjQuad X ∅ e = 0 := by
  have hz : WithLp.toLp 2 (fun l : (∅ : Finset (Fin m)) ↦ e l.1) = 0 := by ext ⟨_, h⟩; simp at h
  rw [noiseProjQuad_def, hz, map_zero, norm_zero, zero_pow two_ne_zero]

lemma noiseProjQuad_le_sum_sq {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (e : Fin m → ℝ) : noiseProjQuad X S e ≤ ∑ l : S, e l.1 ^ 2 := by
  rw [noiseProjQuad_def, ← norm_sq_toLp (fun l : S ↦ e l.1)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((colSpan X S).norm_starProjection_apply_le _) 2

lemma noiseProjQuad_smul {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (c : ℝ) (e : Fin m → ℝ) :
    noiseProjQuad X S (c • e) = c ^ 2 * noiseProjQuad X S e := by
  rw [noiseProjQuad_def, noiseProjQuad_def,
    show WithLp.toLp 2 (fun l : S ↦ (c • e) l.1) = c • WithLp.toLp 2 (fun l : S ↦ e l.1) from rfl,
    map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

lemma noiseProjQuad_add_le {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (u v : Fin m → ℝ) :
    noiseProjQuad X S (u + v) ≤
      (Real.sqrt (noiseProjQuad X S u) + Real.sqrt (noiseProjQuad X S v)) ^ 2 := by
  rw [noiseProjQuad_def, noiseProjQuad_def, noiseProjQuad_def,
    show WithLp.toLp 2 (fun l : S ↦ (u + v) l.1) =
      WithLp.toLp 2 (fun l : S ↦ u l.1) + WithLp.toLp 2 (fun l : S ↦ v l.1) from rfl,
    map_add, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

lemma noiseProjQuad_sub_le {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (u v : Fin m → ℝ) :
    noiseProjQuad X S (u - v) ≤ 2 * noiseProjQuad X S u + 2 * noiseProjQuad X S v := by
  rw [noiseProjQuad_def, noiseProjQuad_def, noiseProjQuad_def,
    show WithLp.toLp 2 (fun l : S ↦ (u - v) l.1) =
      WithLp.toLp 2 (fun l : S ↦ u l.1) - WithLp.toLp 2 (fun l : S ↦ v l.1) from rfl, map_sub]
  set a := (colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ u l.1))
  set b := (colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ v l.1))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]

/-- Pythagorean residual identity: `∑ (z - H_S z)^2 = ∑ z^2 - ‖H_S z‖^2`. -/
lemma sum_sq_sub_localPolyFit_eq {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) (z : Fin m → ℝ) :
    ∑ l : S, (z l.1 - localPolyFit X S z l) ^ 2 = (∑ l : S, z l.1 ^ 2) - noiseProjQuad X S z := by
  let y : EuclideanSpace ℝ S := WithLp.toLp 2 (fun l : S ↦ z l.1)
  let p := (colSpan X S).starProjection y
  have hortho : ⟪p, y - p⟫ = 0 := (Submodule.mem_orthogonal (colSpan X S) (y - p)).mp
    (Submodule.sub_starProjection_mem_orthogonal y) p (Submodule.starProjection_apply_mem _ _)
  have hpyth : ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖y - p‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel p y).symm]; rw [norm_add_sq_real, hortho, mul_zero, add_zero]
  have hyp2 : ‖y - p‖ ^ 2 = ∑ l : S, (z l.1 - localPolyFit X S z l) ^ 2 := by
    dsimp only [p]; rw [← toLp_localPolyFit]; exact norm_sq_toLp _
  rw [noiseProjQuad_def]; change _ = (∑ l : S, z l.1 ^ 2) - ‖p‖ ^ 2
  linarith only [hpyth, norm_sq_toLp (fun l : S ↦ z l.1), hyp2]

/-- Constant vectors lie in `colSpan (trendDesignMatrix m d) S`. -/
lemma const_mem_colSpan_trend (m d : ℕ) (S : Finset (Fin m)) (c : ℝ) :
    WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan (trendDesignMatrix m d) S := by
  rw [colSpan_def, show WithLp.toLp 2 (fun _ : S ↦ c) =
    c • WithLp.toLp 2 (fun l : S ↦ trendDesignMatrix m d l.1 0) from by ext; simp]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)

/-- Constant vectors lie in `colSpan (diffDesignMatrix n D (d + 1)) S` for `0 < D, 0 < n`. -/
lemma const_mem_colSpan_diff (n D d : ℕ) (hD : 0 < D) (hn : 0 < n)
    (S : Finset (Fin (n - D))) (c : ℝ) :
    WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan (diffDesignMatrix n D (d + 1)) S := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [colSpan_def, show WithLp.toLp 2 (fun _ : S ↦ c) = (c * (n : ℝ) / (D : ℝ)) •
    WithLp.toLp 2 (fun l : S ↦ diffDesignMatrix n D (d + 1) l.1 0) from by
      ext l; simp [diffDesignMatrix_apply]; field_simp [hD0, hn0]; ring]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Degree-`d` polynomials in `(i + 1) / n` lie in `colSpan (trendDesignMatrix n d) S`. -/
lemma poly_mem_colSpan_trend (n d : ℕ) (S : Finset (Fin n)) (β : Fin (d + 1) → ℝ) :
    WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈
      colSpan (trendDesignMatrix n d) S := by
  rw [show (fun l : S ↦ ∑ j : Fin (d + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) =
      fun l : S ↦ (trendDesignMatrix n d *ᵥ β) l.1 from funext fun l ↦ by
    simp only [Matrix.mulVec, dotProduct, trendDesignMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  exact mulVec_mem_colSpan (trendDesignMatrix n d) S β

/-- Degree-`d` polynomials in `(i + 1) / n` lie in `colSpan (diffDesignMatrix n D (d + 1)) S`
for `0 < D` and `0 < n`. -/
lemma poly_mem_colSpan_diff (n D d : ℕ) (hD : 0 < D) (hn : 0 < n)
    (S : Finset (Fin (n - D))) (β : Fin (d + 1) → ℝ) :
    WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈
      colSpan (diffDesignMatrix n D (d + 1)) S := by
  let h : ℝ := (D : ℝ) / n
  have hh : h ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hD.ne') (Nat.cast_ne_zero.mpr hn.ne')
  let Qp : ℕ → ℝ[X] := fun q ↦ (Polynomial.X + Polynomial.C h) ^ (q + 1) - Polynomial.X ^ (q + 1)
  let ev : ℝ[X] →ₗ[ℝ] EuclideanSpace ℝ S :=
    { toFun := fun P ↦ WithLp.toLp 2 (fun l : S ↦ P.eval ((l.1.1 + 1 : ℝ) / n))
      map_add' := fun _ _ ↦ by ext l; simp, map_smul' := fun _ _ ↦ by ext l; simp }
  let spanP : Submodule ℝ ℝ[X] := Submodule.span ℝ (Set.range fun q : Fin (d + 1) ↦ Qp q.1)
  have hXpow : ∀ k : ℕ, k ≤ d → Polynomial.X ^ k ∈ spanP := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hexp : Qp k = Polynomial.C (((k + 1 : ℕ) : ℝ) * h) * Polynomial.X ^ k +
          ∑ j ∈ Finset.range k,
            Polynomial.C ((Nat.choose (k + 1) j : ℝ) * h ^ (k + 1 - j)) * Polynomial.X ^ j := by
        dsimp [Qp]; rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
        rw [Finset.sum_congr rfl fun j _ ↦ show Polynomial.X ^ j * Polynomial.C h ^ (k + 1 - j) *
            ((Nat.choose (k + 1) j : ℕ) : ℝ[X]) = Polynomial.C ((Nat.choose (k + 1) j : ℝ) *
            h ^ (k + 1 - j)) * Polynomial.X ^ j by
            rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring,
          ← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
      have hsub : (∑ j ∈ Finset.range k, Polynomial.C ((Nat.choose (k + 1) j : ℝ) *
          h ^ (k + 1 - j)) * Polynomial.X ^ j) ∈ spanP := Submodule.sum_mem _ fun j hj ↦ by
        rw [← Polynomial.smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (ih j (Finset.mem_range.mp hj)
          (le_trans (Finset.mem_range.mp hj).le hk))
      have hlead := Submodule.sub_mem spanP
        (Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩ : Qp k ∈ spanP) hsub
      rw [hexp, add_sub_cancel_right] at hlead
      have hc0 : (((k + 1 : ℕ) : ℝ) * h) ≠ 0 := by positivity
      have hsm := Submodule.smul_mem spanP ((((k + 1 : ℕ) : ℝ) * h)⁻¹) hlead
      rwa [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0,
        Polynomial.C_1, one_mul] at hsm
  have himg : Submodule.map ev spanP ≤ colSpan (diffDesignMatrix n D (d + 1)) S := by
    rw [Submodule.map_span_le]; rintro _ ⟨q, rfl⟩
    rw [colSpan_def]; refine Submodule.subset_span ⟨q, ?_⟩; ext l
    simp [ev, Qp, diffDesignMatrix_apply, h, add_div]
  rw [show WithLp.toLp 2 (fun l : S ↦
      ∑ j : Fin (d + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) =
      ev (∑ j : Fin (d + 1), Polynomial.C (β j) * Polynomial.X ^ j.1) by ext l; simp [ev]]
  exact himg (Submodule.mem_map_of_mem (Submodule.sum_mem _ fun j _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hXpow j.1 (by omega))))

/-- Unconditional Cauchy–Schwarz bound for `∑ l ∈ S, e l * t l` when `t_S ∈ colSpan X S`. -/
lemma abs_sum_mul_le_sqrt_noiseProjQuad {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) {t : Fin m → ℝ}
    (ht : WithLp.toLp 2 (fun l : S ↦ t l.1) ∈ colSpan X S) (e : Fin m → ℝ) :
    |∑ l ∈ S, e l * t l| ≤ Real.sqrt (noiseProjQuad X S e) * Real.sqrt (∑ l ∈ S, t l ^ 2) := by
  let ev : EuclideanSpace ℝ S := WithLp.toLp 2 (fun l : S ↦ e l.1)
  let tv : EuclideanSpace ℝ S := WithLp.toLp 2 (fun l : S ↦ t l.1)
  have htv : (colSpan X S).starProjection tv = tv := (colSpan X S).starProjection_eq_self_iff.mpr ht
  have hsum : ∑ l ∈ S, e l * t l = ⟪ev, tv⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [ev, tv, mul_comm]
  have hproj : ⟪ev, tv⟫ = ⟪(colSpan X S).starProjection ev, tv⟫ := by
    conv_lhs => rw [← htv]; exact ((colSpan X S).inner_starProjection_left_eq_right ev tv).symm
  have hn1 : ‖(colSpan X S).starProjection ev‖ = Real.sqrt (noiseProjQuad X S e) := by
    rw [noiseProjQuad_def, Real.sqrt_sq (norm_nonneg _)]
  have hn2 : ‖tv‖ = Real.sqrt (∑ l ∈ S, t l ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg tv), norm_sq_toLp, Finset.sum_coe_sort S (fun l ↦ t l ^ 2)]
  rw [hsum, hproj, ← hn1, ← hn2]; exact abs_real_inner_le_norm _ _

/-- **Lemma 11** (`lemma:mixedtermNoisePolynomial`): For any design matrix `X`, index subset `S`,
coefficient vector `βtilde : κ → ℝ`, and noise vector `e`,
`|∑ l ∈ S, e l * (X *ᵥ βtilde) l| ≤ √(e_Sᵀ H_S e_S) * √(∑ l ∈ S, (X *ᵥ βtilde) l ^ 2)`. -/
theorem lemma_mixedtermNoisePolynomial {m : ℕ} {κ : Type*} [Fintype κ]
    (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m)) (βtilde : κ → ℝ) (e : Fin m → ℝ) :
    |∑ l ∈ S, e l * (X *ᵥ βtilde) l| ≤
      Real.sqrt (noiseProjQuad X S e) * Real.sqrt (∑ l ∈ S, (X *ᵥ βtilde) l ^ 2) :=
  abs_sum_mul_le_sqrt_noiseProjQuad X S (mulVec_mem_colSpan X S βtilde) e

end LocalPolyProjection

/-! ### Uniform Gaussian Quadratic-Form Noise Bound (Lemma 10) -/

section UniformNoiseBound

private lemma isProbabilityMeasure_of_noiseModel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) (model : STADNoiseModel P n) : IsProbabilityMeasure P :=
  @HasLaw.isProbabilityMeasure _ _ _ _ _ _ _
    (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨model.σ₀ ^ 2, sq_nonneg _⟩)
    (model.hlaw ⟨0, hn⟩)

private lemma noiseProjQuad_eq_inner_starProjectionMatrix {m : ℕ} {κ : Type*}
    (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m)) (e : Fin m → ℝ) :
    noiseProjQuad X S e = ⟪WithLp.toLp 2 (fun l : S ↦ e l.1),
      (colSpan X S).starProjectionMatrix.toEuclideanLin (WithLp.toLp 2 (fun l : S ↦ e l.1))⟫ := by
  rw [noiseProjQuad_def, Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe]
  have h := (colSpan X S).re_inner_starProjection_eq_normSq (WithLp.toLp 2 (fun l : S ↦ e l.1))
  simp only [RCLike.re_to_real, Submodule.starProjection_apply] at h
  rw [real_inner_comm]; exact h.symm

private lemma starProjectionMatrix_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) : W.starProjectionMatrix.PosSemidef := by
  simpa only [(Submodule.isHermitian_starProjectionMatrix W).eq,
    (Submodule.isIdempotentElem_starProjectionMatrix W).eq] using
    Matrix.posSemidef_conjTranspose_mul_self W.starProjectionMatrix

private lemma trace_starProjectionMatrix_le_card {m : ℕ} {κ : Type*} [Fintype κ]
    (X : Matrix (Fin m) κ ℝ) (S : Finset (Fin m)) :
    (colSpan X S).starProjectionMatrix.trace ≤ (Fintype.card κ : ℝ) := by
  classical
  let W := colSpan X S; let M := W.starProjectionMatrix
  have hidem : IsIdempotentElem M.toEuclideanLin := by
    rw [Submodule.toEuclideanLin_starProjectionMatrix, IsIdempotentElem]
    exact LinearMap.ext fun v ↦ by
      rw [mul_apply_eq_comp]; exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem v)
  have hrange : LinearMap.range M.toEuclideanLin = W := by
    rw [Submodule.toEuclideanLin_starProjectionMatrix]; ext v
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ W.starProjection_apply_mem w,
      fun hv ↦ ⟨v, W.starProjection_eq_self_iff.mpr hv⟩⟩
  have hfin : Module.finrank ℝ W ≤ Fintype.card κ :=
    (finrank_span_le_card (Set.range fun j : κ ↦ WithLp.toLp 2 (fun l : S ↦ X l.1 j))).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  rw [← Matrix.trace_toLin_eq (b := (EuclideanSpace.basisFun S ℝ).toBasis) M,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidem, hrange]
  exact_mod_cast hfin

private lemma hasLaw_stdGaussian_scale_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (model : STADNoiseModel P n) {S : Type*} [Fintype S] {f : S → Fin n}
    (hf : Function.Injective f) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun l : S ↦ model.σ₀⁻¹ * model.ε ω (f l)))
      (stdGaussian (EuclideanSpace ℝ S)) P := by
  have hindep := (model.hindep.precomp hf).comp (fun _ x ↦ model.σ₀⁻¹ * x)
    (fun _ ↦ measurable_const_mul _)
  have hlaw_coord : ∀ l : S, HasLaw (fun ω ↦ model.σ₀⁻¹ * model.ε ω (f l)) (gaussianReal 0 1) P :=
    fun l ↦ by
      have hmul : (gaussianReal 0 (NNReal.mk (model.σ₀ ^ 2) (sq_nonneg model.σ₀))).map
          (fun x ↦ model.σ₀⁻¹ * x) = gaussianReal 0 1 := by
        rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
        rw [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk, NNReal.coe_mk]
        field_simp [model.hσ₀.ne']
      exact (HasLaw.mk (by fun_prop) hmul).fun_comp (model.hlaw (f l))
  exact (HasLaw.mk (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    ProbabilityTheory.map_pi_eq_stdGaussian).fun_comp (hindep.hasLaw_pi hlaw_coord)

private noncomputable def badNoiseSet {Ω : Type*} {n m : ℕ} (ε : Ω → Fin n → ℝ)
    {κ : Type*} (X : Matrix (Fin m) κ ℝ) (f : Fin m → Fin n) (C : ℝ) : Set Ω :=
  ⋃ p : Fin m × Fin m, {ω | C < noiseProjQuad X (segSet m p.1.1 (p.2.1 + 1)) (fun l ↦ ε ω (f l))}

private lemma badNoiseSet_eq_exists {Ω : Type*} {n m : ℕ} (ε : Ω → Fin n → ℝ)
    {κ : Type*} (X : Matrix (Fin m) κ ℝ) (f : Fin m → Fin n) {C : ℝ} (hC : 0 ≤ C) :
    badNoiseSet ε X f C = {ω | ∃ S : Finset (Fin m), (∃ a b, S = segSet m a b) ∧
      C < noiseProjQuad X S (fun l ↦ ε ω (f l))} := by
  ext ω; constructor
  · intro hω; obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hω; exact ⟨_, ⟨p.1.1, p.2.1 + 1, rfl⟩, hp⟩
  · rintro ⟨_, ⟨a, b, rfl⟩, hgt⟩
    by_cases hne : (segSet m a b).Nonempty
    · obtain ⟨l₀, hl₀⟩ := hne; rw [mem_segSet] at hl₀
      have hp : segSet m a b = segSet m a (min b m - 1 + 1) := by ext l; simp [mem_segSet]; omega
      rw [hp] at hgt
      exact Set.mem_iUnion.mpr ⟨(⟨a, lt_of_le_of_lt hl₀.1 l₀.2⟩, ⟨min b m - 1, by omega⟩), hgt⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, noiseProjQuad_empty] at hgt
      linarith only [hC, hgt]

private lemma measurableSet_badNoiseSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (model : STADNoiseModel P n) {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (f : Fin m → Fin n) (C : ℝ) : MeasurableSet (badNoiseSet model.ε X f C) :=
  MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const (((continuous_norm.comp
    (colSpan X (segSet m p.1.1 (p.2.1 + 1))).starProjection.continuous).pow 2).measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun l ↦ model.hmeas (f l.1))))

private lemma zero_le_noiseThresh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) (model : STADNoiseModel P n) {κ : Type*} [Fintype κ] :
    0 ≤ 18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n := by
  have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have := model.hσ₀.le; positivity

private lemma measureReal_badNoiseSet_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hn : 3 ≤ n) (model : STADNoiseModel P n)
    {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    P.real (badNoiseSet model.ε X f
        (18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n)) ≤
      (m : ℝ) ^ 2 / (n : ℝ) ^ 4 := by
  have hn0 : 0 < n := by omega
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_noiseModel hn0 model
  have hlog1 : 1 < Real.log (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let C : ℝ := 18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n
  have hsingle : ∀ p : Fin m × Fin m,
      P.real {ω | C < noiseProjQuad X (segSet m p.1.1 (p.2.1 + 1)) (fun l ↦ model.ε ω (f l))} ≤
        ((n : ℝ) ^ 4)⁻¹ := fun p ↦ by
    let S := segSet m p.1.1 (p.2.1 + 1)
    let g : Ω → EuclideanSpace ℝ S :=
      fun ω ↦ WithLp.toLp 2 (fun l : S ↦ model.σ₀⁻¹ * model.ε ω (f l.1))
    let B := (colSpan X S).starProjectionMatrix
    have htail := (hasLaw_stdGaussian_scale_comp (S := S) model
      (hf.comp Subtype.val_injective)).measureReal_inner_toEuclideanLin_gt_trace_mul_stdGaussian_le
      (starProjectionMatrix_posSemidef (colSpan X S)) (by linarith : 0 ≤ 4 * Real.log (n : ℝ))
    have hsqrt_le : Real.sqrt (4 * Real.log n) ≤ 2 * Real.log n := by
      rw [show 4 * Real.log n = 2 ^ 2 * Real.log n by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
      linarith only [(Real.sqrt_le_iff).mpr ⟨by linarith, le_self_pow₀ hlog1.le two_ne_zero⟩]
    have hmul1 := mul_le_mul ((trace_starProjectionMatrix_le_card X S).trans (by linarith) :
        B.trace ≤ (Fintype.card κ : ℝ) + 1) (by linarith only [hlog1, hsqrt_le] :
        1 + 2 * Real.sqrt (4 * Real.log n) + 2 * (4 * Real.log n) ≤ 18 * Real.log n)
      (by positivity) (by positivity)
    have hthresh : B.trace * (1 + 2 * Real.sqrt (4 * Real.log n) + 2 * (4 * Real.log n)) *
        model.σ₀ ^ 2 ≤ C := by linarith only [mul_le_mul_of_nonneg_right hmul1 (sq_nonneg model.σ₀)]
    have hE_sub : {ω | C < noiseProjQuad X S (fun l ↦ model.ε ω (f l))} ⊆
        {ω | B.trace * (1 + 2 * Real.sqrt (4 * Real.log n) + 2 * (4 * Real.log n)) <
          ⟪g ω, B.toEuclideanLin (g ω)⟫} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [show (fun l : Fin m ↦ model.ε ω (f l)) =
          model.σ₀ • (fun l : Fin m ↦ model.σ₀⁻¹ * model.ε ω (f l)) from
          funext fun l ↦ by simp [mul_inv_cancel_left₀ model.hσ₀.ne'],
        noiseProjQuad_smul, noiseProjQuad_eq_inner_starProjectionMatrix] at hω
      have hlt := lt_of_le_of_lt hthresh hω; rw [mul_comm _ (model.σ₀ ^ 2)] at hlt
      exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos model.hσ₀)).mp hlt
    refine (measureReal_mono hE_sub (measure_ne_top P _)).trans (htail.trans_eq ?_)
    rw [Real.exp_neg, mul_comm 4 _, Real.exp_mul, Real.exp_log (Nat.cast_pos.mpr hn0),
      Real.rpow_ofNat]
  exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun p _ ↦ hsingle p).trans_eq
    (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, div_eq_mul_inv, sq]))

/-- General finite-sample uniform bound for local projections of an injectively reindexed
subvector of `model.ε`. -/
lemma lemma_noiseLin_bound_of_inj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hn : 3 ≤ n) (model : STADNoiseModel P n)
    {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    P.real {ω | ∃ S : Finset (Fin m), (∃ a b, S = segSet m a b) ∧
        18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n <
          noiseProjQuad X S (fun l ↦ model.ε ω (f l))} ≤
      (m : ℝ) ^ 2 / (n : ℝ) ^ 4 := by
  rw [← badNoiseSet_eq_exists model.ε X f (zero_le_noiseThresh (by omega) model)]
  exact measureReal_badNoiseSet_le hn model X hf

private lemma two_mul_sq_div_pow4_le_inv {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    2 * ((m : ℝ) ^ 2 / (n : ℝ) ^ 4) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 2
  rw [mul_div_assoc', div_le_iff₀ (pow_pos hn_pos 4)]
  calc 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul (by exact_mod_cast hn) hsq (sq_nonneg _) (by positivity)
    _ = (n : ℝ)⁻¹ * (n : ℝ) ^ 4 := by field_simp [hn_pos.ne']

/-- **Lemma 10 (Setting 1(a), finite-sample)**: For `n ≥ 3`, with probability `≥ 1 - n⁻¹`, every
interval projection `noiseProjQuad X S (model.ε ω)` is bounded by
`18 * (card κ + 1) * σ₀² * log n`. -/
theorem lemma_noiseLin_bound_direct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 3 ≤ n) (model : STADNoiseModel P n)
    {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ) :
    1 - (n : ℝ)⁻¹ ≤ P.real {ω | ∀ S : Finset (Fin n), (∃ a b, S = segSet n a b) →
        noiseProjQuad X S (model.ε ω) ≤
          18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_noiseModel (by omega) model
  let C : ℝ := 18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n
  have hbad_le : (n : ℝ) ^ 2 / (n : ℝ) ^ 4 ≤ (n : ℝ)⁻¹ := by
    linarith only [two_mul_sq_div_pow4_le_inv (m := n) (n := n) (by omega) le_rfl,
      show (0 : ℝ) ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ 4 by positivity]
  have hceq : (badNoiseSet model.ε X id C)ᶜ = {ω | ∀ S : Finset (Fin n),
      (∃ a b, S = segSet n a b) → noiseProjQuad X S (model.ε ω) ≤ C} := by
    rw [badNoiseSet_eq_exists model.ε X id (zero_le_noiseThresh (by omega) model)]; ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt]; rfl
  rw [← hceq, probReal_compl_eq_one_sub (μ := P) (measurableSet_badNoiseSet model X id C)]
  linarith only [(measureReal_badNoiseSet_le hn model X Function.injective_id).trans hbad_le]

/-- **Lemma 10 (Setting 1(b), finite-sample)**: For `n ≥ 3`, with probability `≥ 1 - n⁻¹`, every
interval projection `noiseProjQuad X S (diffVec n D (model.ε ω))` is bounded by
`72 * (card κ + 1) * σ₀² * log n`. -/
theorem lemma_noiseLin_bound_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n D : ℕ} (hn : 3 ≤ n) (model : STADNoiseModel P n)
    {κ : Type*} [Fintype κ] (X : Matrix (Fin (n - D)) κ ℝ) :
    1 - (n : ℝ)⁻¹ ≤ P.real {ω | ∀ S : Finset (Fin (n - D)),
        (∃ a b, S = segSet (n - D) a b) →
          noiseProjQuad X S (diffVec n D (model.ε ω)) ≤
            72 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_noiseModel (by omega) model
  let C₁ : ℝ := 18 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n
  have hC₁ := zero_le_noiseThresh (κ := κ) (by omega) model
  let f₁ : Fin (n - D) → Fin n := fun l ↦ ⟨l.1 + D, by omega⟩
  let f₂ : Fin (n - D) → Fin n := fun l ↦ ⟨l.1, by omega⟩
  have hf₁ : Function.Injective f₁ := fun _ _ h ↦
    Fin.ext (by simp only [f₁, Fin.mk.injEq] at h; omega)
  have hf₂ : Function.Injective f₂ := fun _ _ h ↦
    Fin.ext (by simp only [f₂, Fin.mk.injEq] at h; exact h)
  let bad := badNoiseSet model.ε X f₁ C₁ ∪ badNoiseSet model.ε X f₂ C₁
  have hcompl_sub : badᶜ ⊆ {ω | ∀ S : Finset (Fin (n - D)), (∃ a b, S = segSet (n - D) a b) →
      noiseProjQuad X S (diffVec n D (model.ε ω)) ≤
        72 * ((Fintype.card κ : ℝ) + 1) * model.σ₀ ^ 2 * Real.log n} := by
    rintro ω hω _ ⟨a, b, rfl⟩
    have hmem : ∀ {f : Fin (n - D) → Fin n}, ω ∉ badNoiseSet model.ε X f C₁ →
        noiseProjQuad X (segSet (n - D) a b) (fun l ↦ model.ε ω (f l)) ≤ C₁ := fun {f} hf ↦ by
      rw [badNoiseSet_eq_exists model.ε X f hC₁] at hf
      by_contra hlt; push Not at hlt; exact hf ⟨_, ⟨a, b, rfl⟩, hlt⟩
    rw [show diffVec n D (model.ε ω) = (fun l ↦ model.ε ω (f₁ l)) - (fun l ↦ model.ε ω (f₂ l))
      from funext fun l ↦ by rw [diffVec_apply]; rfl]
    linarith only [hmem (fun hm ↦ hω (Set.mem_union_left _ hm)),
      hmem (fun hm ↦ hω (Set.mem_union_right _ hm)), noiseProjQuad_sub_le X (segSet (n - D) a b)
        (fun l ↦ model.ε ω (f₁ l)) (fun l ↦ model.ε ω (f₂ l))]
  have hunion : P.real bad ≤ (n : ℝ)⁻¹ := by
    linarith only [measureReal_union_le (μ := P) (badNoiseSet model.ε X f₁ C₁)
        (badNoiseSet model.ε X f₂ C₁), measureReal_badNoiseSet_le hn model X hf₁,
      measureReal_badNoiseSet_le hn model X hf₂,
      two_mul_sq_div_pow4_le_inv (m := n - D) (n := n) (by omega) (Nat.sub_le n D)]
  have hcompl := probReal_compl_eq_one_sub (μ := P)
    ((measurableSet_badNoiseSet model X f₁ C₁).union (measurableSet_badNoiseSet model X f₂ C₁))
  linarith only [hcompl, measureReal_mono hcompl_sub (measure_ne_top P _), hunion]

private lemma tendsto_prob_one_of_ge_one_sub_inv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (model : ∀ n, STADNoiseModel (P n) n) (E : ∀ n, Set (Ω n))
    (hlo : ∀ᶠ n : ℕ in atTop, 1 - (n : ℝ)⁻¹ ≤ (P n).real (E n)) :
    Tendsto (fun n : ℕ ↦ (P n).real (E n)) atTop (𝓝 1) := by
  have hhi : ∀ᶠ n : ℕ in atTop, (P n).real (E n) ≤ 1 := Filter.eventually_atTop.mpr
    ⟨1, fun n hn ↦ by
      have : IsProbabilityMeasure (P n) := isProbabilityMeasure_of_noiseModel (by omega) (model n)
      exact measureReal_le_one⟩
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds hlo hhi

/-- **Lemma 10 (Setting 1(a), asymptotic)**: As `n → ∞`, the uniform noise projection bound
for `model.ε` holds with probability tending to `1`. -/
theorem lemma_noiseLin_direct {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (model : ∀ n, STADNoiseModel (P n) n)
    {κ : Type*} [Fintype κ] (X : ∀ n, Matrix (Fin n) κ ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ∀ S : Finset (Fin n), (∃ a b, S = segSet n a b) →
        noiseProjQuad (X n) S ((model n).ε ω) ≤
          18 * ((Fintype.card κ : ℝ) + 1) * (model n).σ₀ ^ 2 * Real.log n}) atTop (𝓝 1) :=
  tendsto_prob_one_of_ge_one_sub_inv model _
    (Filter.eventually_atTop.mpr ⟨3, fun _ hn ↦ lemma_noiseLin_bound_direct hn (model _) (X _)⟩)

/-- **Lemma 10 (Setting 1(b), asymptotic)**: As `n → ∞`, the uniform noise projection bound
for `diffVec n (D n) ((model n).ε ω)` holds with probability tending to `1`. -/
theorem lemma_noiseLin_diff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (model : ∀ n, STADNoiseModel (P n) n)
    (D : ℕ → ℕ) {κ : Type*} [Fintype κ] (X : ∀ n, Matrix (Fin (n - D n)) κ ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ∀ S : Finset (Fin (n - D n)),
        (∃ a b, S = segSet (n - D n) a b) →
          noiseProjQuad (X n) S (diffVec n (D n) ((model n).ε ω)) ≤
            72 * ((Fintype.card κ : ℝ) + 1) * (model n).σ₀ ^ 2 * Real.log n}) atTop (𝓝 1) :=
  tendsto_prob_one_of_ge_one_sub_inv model _
    (Filter.eventually_atTop.mpr ⟨3, fun _ hn ↦ lemma_noiseLin_bound_diff hn (model _) (X _)⟩)

end UniformNoiseBound

/-! ### Cost Reduction and Extra-Changepoint Cost Bounds (Lemmas 12–13) -/

section CostDifferences

private lemma residual_sum_sq_eq_intervalCost_sub {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {i j : ℕ} {A_sig T W e Y : Fin m → ℝ} {θ : ℝ}
    (hY : ∀ l ∈ segSet m i j, Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m i j, A_sig l = θ)
    (hconst : WithLp.toLp 2 (fun _ : segSet m i j ↦ θ) ∈ colSpan X (segSet m i j))
    (hT : WithLp.toLp 2 (fun l : segSet m i j ↦ T l.1) ∈ colSpan X (segSet m i j)) :
    ∑ l : segSet m i j, (Y l.1 - localPolyFit X (segSet m i j) Y l) ^ 2 =
      intervalCost (e + W) i j - noiseProjQuad X (segSet m i j) (e + W) := by
  let S := segSet m i j
  have hAT : WithLp.toLp 2 (fun l : S ↦ (A_sig + T) l.1) ∈ colSpan X S := by
    rw [show WithLp.toLp 2 (fun l : S ↦ (A_sig + T) l.1) =
      WithLp.toLp 2 (fun _ : S ↦ θ) + WithLp.toLp 2 (fun l : S ↦ T l.1) by ext l; simp [hA l.1 l.2]]
    exact Submodule.add_mem _ hconst hT
  have hproj : (colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ Y l.1)) =
      WithLp.toLp 2 (fun l : S ↦ (A_sig + T) l.1) +
        (colSpan X S).starProjection (WithLp.toLp 2 (fun l : S ↦ (e + W) l.1)) := by
    rw [show WithLp.toLp 2 (fun l : S ↦ Y l.1) =
        WithLp.toLp 2 (fun l : S ↦ (A_sig + T) l.1) + WithLp.toLp 2 (fun l : S ↦ (e + W) l.1)
        from by ext l; simp only [WithLp.ofLp_add, Pi.add_apply, hY l.1 l.2]; ring,
      map_add, (colSpan X S).starProjection_eq_self_iff.mpr hAT]
  have hsum : ∑ l : S, (Y l.1 - localPolyFit X S Y l) ^ 2 =
      ∑ l : S, ((e + W) l.1 - localPolyFit X S (e + W) l) ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
    have hd := congrArg (fun v : EuclideanSpace ℝ S ↦ v.ofLp l) hproj
    simp only [WithLp.ofLp_add, localPolyFit_def] at hd ⊢; rw [hd, hY l.1 l.2]; congr 1
    simp only [Pi.add_apply]; ring
  rw [hsum, sum_sq_sub_localPolyFit_eq, intervalCost_eq_sum_segSet, ← Finset.sum_coe_sort S]

private lemma sqrt_noiseProjQuad_le {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) {e : Fin m → ℝ} {σ₀ C : ℝ} (hC : 0 ≤ C)
    (he : noiseProjQuad X S e ≤ C * σ₀ ^ 2 * Real.log n) :
    Real.sqrt (noiseProjQuad X S e) ≤ Real.sqrt C * Real.sqrt (σ₀ ^ 2 * Real.log n) := by
  rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt (by linarith only [he])

private lemma noiseProjQuad_add_bound {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) {e W : Fin m → ℝ} {σ₀ C₁₃ C₆ : ℝ}
    (hlog : 0 ≤ Real.log n) (hC₁₃ : 0 ≤ C₁₃) (hC₆ : 0 ≤ C₆)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (he : noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n) :
    noiseProjQuad X S (e + W) ≤ (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 * σ₀ ^ 2 * Real.log n := by
  have hs2 : Real.sqrt (noiseProjQuad X S W) ≤ Real.sqrt C₆ * Real.sqrt (σ₀ ^ 2 * Real.log n) := by
    rw [← Real.sqrt_mul hC₆]; refine Real.sqrt_le_sqrt ((noiseProjQuad_le_sum_sq X S W).trans ?_)
    rw [Finset.sum_coe_sort S (fun l ↦ W l ^ 2)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (W l)).trans
      (by linarith only [hW_sum])
  have hle := add_le_add (sqrt_noiseProjQuad_le X S hC₁₃ he) hs2
  rw [← add_mul] at hle
  refine (noiseProjQuad_add_le X S e W).trans ((pow_le_pow_left₀ (by positivity) hle 2).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg σ₀) hlog)]; ring

private lemma sum_err_triple_sub_pair_le {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (S : Finset (Fin m)) {e R W : Fin m → ℝ} {σ₀ C₁₃ C₁₄ C₆ : ℝ}
    (hlog : 0 ≤ Real.log n) (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆)
    (hR_mem : WithLp.toLp 2 (fun l : S ↦ R l.1) ∈ colSpan X S)
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (he : noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n) :
    (∑ l ∈ S, (e + R + W) l ^ 2) - (∑ l ∈ S, (e + W) l ^ 2) ≤
      (2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄) * σ₀ ^ 2 * Real.log n := by
  have hSL : 0 ≤ σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg σ₀) hlog
  have hR_sub : ∑ l ∈ S, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n :=
    (Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (R l)).trans hR_sum
  have hW_sub : ∑ l ∈ S, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n :=
    (Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (W l)).trans hW_sum
  have heR : ∑ l ∈ S, e l * R l ≤ Real.sqrt (C₁₃ * C₁₄) * σ₀ ^ 2 * Real.log n := by
    have hs2 : Real.sqrt (∑ l ∈ S, R l ^ 2) ≤ Real.sqrt C₁₄ * Real.sqrt (σ₀ ^ 2 * Real.log n) := by
      rw [← Real.sqrt_mul hC₁₄]; exact Real.sqrt_le_sqrt (by linarith only [hR_sub])
    refine (le_abs_self _).trans ((abs_sum_mul_le_sqrt_noiseProjQuad X S hR_mem e).trans
      ((mul_le_mul (sqrt_noiseProjQuad_le X S hC₁₃ he) hs2 (Real.sqrt_nonneg _)
        (by positivity)).trans_eq ?_))
    rw [show (Real.sqrt C₁₃ * Real.sqrt (σ₀ ^ 2 * Real.log n)) *
        (Real.sqrt C₁₄ * Real.sqrt (σ₀ ^ 2 * Real.log n)) =
      (Real.sqrt C₁₃ * Real.sqrt C₁₄) * (Real.sqrt (σ₀ ^ 2 * Real.log n)) ^ 2 by ring,
      Real.sq_sqrt hSL, ← Real.sqrt_mul hC₁₃]; ring
  have hWR : ∑ l ∈ S, W l * R l ≤ Real.sqrt (C₆ * C₁₄) * σ₀ ^ 2 * Real.log n := by
    have hsq : (∑ l ∈ S, W l * R l) ^ 2 ≤ (Real.sqrt (C₆ * C₁₄) * σ₀ ^ 2 * Real.log n) ^ 2 := by
      rw [show (Real.sqrt (C₆ * C₁₄) * σ₀ ^ 2 * Real.log n) ^ 2 =
          (C₆ * σ₀ ^ 2 * Real.log n) * (C₁₄ * σ₀ ^ 2 * Real.log n) by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC₆ hC₁₄)]; ring]
      exact (Finset.sum_mul_sq_le_sq_mul_sq S W R).trans
        (mul_le_mul hW_sub hR_sub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hid : (∑ l ∈ S, (e + R + W) l ^ 2) - (∑ l ∈ S, (e + W) l ^ 2) =
      2 * (∑ l ∈ S, e l * R l) + 2 * (∑ l ∈ S, W l * R l) + ∑ l ∈ S, R l ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.add_apply]; ring
  rw [hid]; linarith only [heR, hWR, hR_sub]

/-- **Lemma 12** (`lemma:costReductionEst`): On any subinterval `segSet m i j` where `A_sig` is
constant `θ` and `θ, T, R ∈ colSpan X (segSet m i j)`, the local cost reduction is at most
`(√C₁₃ + √C₁₄ + √C₆)^2 * σ₀^2 * Real.log n`. -/
theorem lemma_costReductionEst {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {i j : ℕ} {A_sig T W R e Y : Fin m → ℝ} {θ σ₀ C₁₃ C₁₄ C₆ : ℝ}
    (_hσ₀ : 0 ≤ σ₀) (hlog : 0 ≤ Real.log n) (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆)
    (hY : ∀ l ∈ segSet m i j, Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m i j, A_sig l = θ)
    (hconst : WithLp.toLp 2 (fun _ : segSet m i j ↦ θ) ∈ colSpan X (segSet m i j))
    (hT : WithLp.toLp 2 (fun l : segSet m i j ↦ T l.1) ∈ colSpan X (segSet m i j))
    (hR : WithLp.toLp 2 (fun l : segSet m i j ↦ R l.1) ∈ colSpan X (segSet m i j))
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : noiseProjQuad X (segSet m i j) e ≤ C₁₃ * σ₀ ^ 2 * Real.log n) :
    intervalCost (e + R + W) i j -
        ∑ l : segSet m i j, (Y l.1 - localPolyFit X (segSet m i j) Y l) ^ 2 ≤
      (Real.sqrt C₁₃ + Real.sqrt C₁₄ + Real.sqrt C₆) ^ 2 * σ₀ ^ 2 * Real.log n := by
  let S := segSet m i j
  rw [residual_sum_sq_eq_intervalCost_sub X hY hA hconst hT,
    intervalCost_eq_sum_segSet, intervalCost_eq_sum_segSet]
  have hsum_le := add_le_add
    (sum_err_triple_sub_pair_le X S hlog hC₁₃ hC₁₄ hC₆ hR hR_sum hW_sum hnoise)
    (noiseProjQuad_add_bound X S hlog hC₁₃ hC₆ hW_sum hnoise)
  have hcoef : 2 * (Real.sqrt C₁₃ * Real.sqrt C₁₄) + 2 * (Real.sqrt C₆ * Real.sqrt C₁₄) + C₁₄ +
      (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 = (Real.sqrt C₁₃ + Real.sqrt C₁₄ + Real.sqrt C₆) ^ 2 := by
    nlinarith only [Real.sq_sqrt hC₁₃, Real.sq_sqrt hC₁₄, Real.sq_sqrt hC₆]
  rw [← add_mul, ← add_mul, Real.sqrt_mul hC₁₃, Real.sqrt_mul hC₆, hcoef] at hsum_le
  linarith only [hsum_le]

/-- **Lemma 13** (`lemma:costExtraCp`): Adding an extra changepoint at `b` inside `[a, c)`
(`a ≤ b ≤ c`) increases the local penalized CAPA cost by at least
`(1 / 4) * lamColl * C₄^2 * σ₀^2 * (Real.log n)^(1 + δ)`. -/
theorem lemma_costExtraCp {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {A_sig T W e Y : Fin m → ℝ} {θ σ₀ sigmaHat C₄ C₆ C₁₃ lamColl δ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hC₄_pos : 0 < C₄) (hσ_lo : C₄ * σ₀ ≤ sigmaHat)
    (hC₁₃ : 0 ≤ C₁₃) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (_hδ : 0 < δ)
    (hlog1 : 1 ≤ Real.log n)
    (hlogδ : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4) ≤ (Real.log n) ^ δ)
    (hY : ∀ l ∈ segSet m a c, Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m a c, A_sig l = θ)
    (hconst : ∀ S ⊆ segSet m a c, WithLp.toLp 2 (fun _ : S ↦ θ) ∈ colSpan X S)
    (hT : ∀ S ⊆ segSet m a c, WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ i j, S = segSet m i j) →
      noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n) :
    (∑ l : segSet m a b, (Y l.1 - localPolyFit X (segSet m a b) Y l) ^ 2) +
        (∑ l : segSet m b c, (Y l.1 - localPolyFit X (segSet m b c) Y l) ^ 2) +
        (1 / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) -
        (∑ l : segSet m a c, (Y l.1 - localPolyFit X (segSet m a c) Y l) ^ 2) ≥
      ((1 / 4) * lamColl * C₄ ^ 2) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hsub1 := segSet_subset_segSet (m := m) (a' := a) (b' := c) le_rfl hbc
  have hsub2 := segSet_subset_segSet (m := m) (a' := a) (b' := c) hab le_rfl
  have hsig_sq : C₄ ^ 2 * σ₀ ^ 2 ≤ sigmaHat ^ 2 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg hC₄_pos.le hσ₀) hσ_lo 2,
      show (C₄ * σ₀) ^ 2 = C₄ ^ 2 * σ₀ ^ 2 by ring]
  have hpen_le : (1 / 2) * lamColl * (C₄ ^ 2 * σ₀ ^ 2) * (Real.log n) ^ (1 + δ) ≤
      (1 / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsig_sq (by positivity))
      (Real.rpow_nonneg hlog0.le (1 + δ))
  have hlog_dom : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 * σ₀ ^ 2 * Real.log n ≤
      (lamColl * C₄ ^ 2 / 4) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
    have h2' := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity : 0 < lamColl * C₄ ^ 2 / 4)).mp hlogδ)
      (mul_nonneg (sq_nonneg σ₀) hlog0.le)
    rw [Real.rpow_add hlog0, Real.rpow_one]; linarith only [h2']
  rw [residual_sum_sq_eq_intervalCost_sub X (fun l hl ↦ hY l (hsub1 hl))
      (fun l hl ↦ hA l (hsub1 hl)) (hconst _ hsub1) (hT _ hsub1),
    residual_sum_sq_eq_intervalCost_sub X (fun l hl ↦ hY l (hsub2 hl))
      (fun l hl ↦ hA l (hsub2 hl)) (hconst _ hsub2) (hT _ hsub2),
    residual_sum_sq_eq_intervalCost_sub X hY hA (hconst _ Finset.Subset.rfl)
      (hT _ Finset.Subset.rfl)]
  linarith only [intervalCost_add_of_le (e + W) hab hbc,
    noiseProjQuad_add_bound X (segSet m a b) hlog0.le hC₁₃ hC₆ hW_sum (hnoise _ ⟨a, b, rfl⟩),
    noiseProjQuad_add_bound X (segSet m b c) hlog0.le hC₁₃ hC₆ hW_sum (hnoise _ ⟨b, c, rfl⟩),
    noiseProjQuad_nonneg X (segSet m a c) (e + W), hpen_le, hlog_dom,
    show 0 ≤ (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 * σ₀ ^ 2 * Real.log n by positivity]

end CostDifferences

/-! ### Step-Function vs. Polynomial Lower Bound (Lemma 14) -/

section MeanMissCp

private noncomputable def polyDiff (h : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P.comp (Polynomial.X + Polynomial.C h) - P

private lemma natDegree_polyDiff_lt {h : ℝ} {P : ℝ[X]} (hpos : 0 < P.natDegree) :
    (polyDiff h P).natDegree < P.natDegree := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hq : (Polynomial.X + Polynomial.C h).natDegree = 1 := Polynomial.natDegree_X_add_C h
  have hcd : (P.comp (Polynomial.X + Polynomial.C h)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hq, mul_one]
  have hcomp0 : P.comp (Polynomial.X + Polynomial.C h) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hcd; omega
  have hde : (P.comp (Polynomial.X + Polynomial.C h)).degree = P.degree := by
    rw [Polynomial.degree_eq_natDegree hcomp0, Polynomial.degree_eq_natDegree hP0, hcd]
  have hlt := Polynomial.degree_sub_lt_left hde hcomp0 (by
    rw [Polynomial.leadingCoeff_comp (by rw [hq]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one])
  rw [hde] at hlt
  rcases eq_or_ne (polyDiff h P) 0 with h0 | hd0
  · rw [h0, Polynomial.natDegree_zero]; exact hpos
  · exact Polynomial.natDegree_lt_natDegree hd0 hlt

private lemma iterate_polyDiff_eq_zero {h : ℝ} {P : ℝ[X]} {Q : ℕ} (hdeg : P.natDegree ≤ Q) :
    (polyDiff h)^[Q + 1] P = 0 := by
  have hz : ∀ k : ℕ, (polyDiff h)^[k] 0 = 0 := fun k ↦ by
    induction k with | zero => rfl | succ _ ihk => simp [Function.iterate_succ_apply, polyDiff, ihk]
  induction Q generalizing P with
  | zero =>
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : P.natDegree = 0)
    simp [polyDiff]
  | succ Q ih =>
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
      rw [show polyDiff h (Polynomial.C c) = 0 by simp [polyDiff]]; exact hz (Q + 1)
    · exact ih (by have := natDegree_polyDiff_lt (h := h) hpos; omega)

private lemma eval_iterate_polyDiff (h : ℝ) (P : ℝ[X]) (m : ℕ) (x : ℝ) :
    ((polyDiff h)^[m] P).eval x = (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * P.eval (x + (j : ℝ) * h) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    let F : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * P.eval (x + (j : ℝ) * h)
    have hshift : (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) *
        P.eval (x + h + (j : ℝ) * h)) =
        -(∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * F (j + 1)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F]; rw [pow_succ, show x + ((j + 1 : ℕ) : ℝ) * h = x + h + (j : ℝ) * h by
        push_cast; ring]; ring
    have hsplit : (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * F j) =
        F 0 + ∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℝ) * F (j + 1) := by
      rw [Finset.sum_range_succ' _ m, add_comm]; simp [F]
    have hrhs : (∑ j ∈ Finset.range (m + 2), (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) *
        P.eval (x + (j : ℝ) * h)) = F 0 + ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) + (Nat.choose m (j + 1) : ℝ)) * F (j + 1) := by
      rw [Finset.sum_range_succ' _ (m + 1), add_comm]
      exact congrArg₂ (· + ·) (by simp [F]) (Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [F]; rw [Nat.choose_succ_succ, Nat.cast_add]; ring)
    simp_rw [add_mul, Finset.sum_add_distrib] at hrhs
    rw [Finset.sum_range_succ (fun j ↦ (Nat.choose m (j + 1) : ℝ) * F (j + 1)) m,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero] at hrhs
    have hstep1 : (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) *
        P.eval (x + (j : ℝ) * h)) = ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * F j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; ring
    rw [Function.iterate_succ_apply', polyDiff, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ih (x + h), ih x,
      hshift, hstep1, hrhs, hsplit, pow_succ]; ring

private lemma sum_range_neg_one_pow_mul_choose_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) (1 : ℝ) m
  rw [neg_add_cancel, zero_pow (by omega)] at h; simpa using h.symm

/-- Explicit positive constant `C₁₇(Q)` in Lemma 14 depending only on polynomial degree `Q`. -/
noncomputable def missCpConst (Q : ℕ) : ℝ :=
  1 / (2 * ((Q + 1 : ℕ) : ℝ) ^ 2 * ((4 ^ (Q + 1) : ℕ) : ℝ))

lemma missCpConst_def (Q : ℕ) :
    missCpConst Q = 1 / (2 * ((Q + 1 : ℕ) : ℝ) ^ 2 * ((4 ^ (Q + 1) : ℕ) : ℝ)) := by rfl

lemma missCpConst_pos (Q : ℕ) : 0 < missCpConst Q := by rw [missCpConst_def]; positivity

private lemma point_diff_sq_le_of_natDegree {Q n d : ℕ} (hn : 0 < n) {P : ℝ[X]}
    (hdeg : P.natDegree ≤ Q) (θ₀ θ₁ : ℝ) (τ : ℤ) (r : ℕ) :
    (θ₁ - θ₀) ^ 2 ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) *
      ((P.eval (((τ + (r : ℤ) + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2 + ∑ j ∈ Finset.range (Q + 1),
        (P.eval (((τ + (r : ℤ) - ((j + 1 : ℕ) : ℤ) * (d : ℤ) + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) := by
  let h : ℝ := -(d : ℝ) / n; let x : ℝ := ((τ + (r : ℤ) + 1 : ℤ) : ℝ) / n
  have hdiff0 : ((polyDiff h)^[Q + 1] P).eval x = 0 := by
    rw [iterate_polyDiff_eq_zero hdeg, Polynomial.eval_zero]
  rw [eval_iterate_polyDiff] at hdiff0
  have hsum0 : (∑ j ∈ Finset.range (Q + 2),
      (-1 : ℝ) ^ j * (Nat.choose (Q + 1) j : ℝ) * P.eval (x + (j : ℝ) * h)) = 0 :=
    (mul_eq_zero.mp hdiff0).resolve_left (pow_ne_zero _ (by norm_num))
  have hconst0 : (∑ j ∈ Finset.range (Q + 2),
      (-1 : ℝ) ^ j * (Nat.choose (Q + 1) j : ℝ) * θ₀) = 0 := by
    rw [← Finset.sum_mul, sum_range_neg_one_pow_mul_choose_eq_zero (by omega), zero_mul]
  have hs : (∑ j ∈ Finset.range (Q + 2), (-1 : ℝ) ^ j * (Nat.choose (Q + 1) j : ℝ) *
      (P.eval (x + (j : ℝ) * h) - θ₀)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum0, hconst0, sub_zero]
  rw [Finset.sum_range_succ' _ (Q + 1)] at hs
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
    add_zero] at hs
  let a : ℕ → ℝ := fun j ↦ if j = 0 then 1 else (-1 : ℝ) ^ j * (Nat.choose (Q + 1) j : ℝ)
  let b : ℕ → ℝ := fun j ↦ if j = 0 then P.eval x - θ₁ else P.eval (x + (j : ℝ) * h) - θ₀
  have habs_sq : (θ₁ - θ₀) ^ 2 = (∑ j ∈ Finset.range (Q + 2), a j * b j) ^ 2 := by
    rw [Finset.sum_range_succ' _ (Q + 1), add_comm, show a 0 * b 0 +
      ∑ j ∈ Finset.range (Q + 1), a (j + 1) * b (j + 1) = -(θ₁ - θ₀) by
      simp only [a, b, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, one_mul]
      linarith only [hs], neg_sq]
  have ha_sum : (∑ j ∈ Finset.range (Q + 2), a j ^ 2) =
      ∑ j ∈ Finset.range (Q + 2), ((Nat.choose (Q + 1) j : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [a]; split_ifs with hj0
      · subst hj0; simp
      · rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hchoose_le : (∑ j ∈ Finset.range (Q + 2), ((Nat.choose (Q + 1) j : ℝ)) ^ 2) ≤
      ((4 ^ (Q + 1) : ℕ) : ℝ) := by
    have hbin := add_pow (1 : ℝ) (1 : ℝ) (Q + 1); norm_num at hbin
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans ?_
    rw [← hbin, ← pow_mul, mul_comm (Q + 1) 2, pow_mul]; norm_num
  have hb_sum : (∑ j ∈ Finset.range (Q + 2), b j ^ 2) = (P.eval x - θ₁) ^ 2 +
      ∑ j ∈ Finset.range (Q + 1), (P.eval (x + ((j + 1 : ℕ) : ℝ) * h) - θ₀) ^ 2 := by
    rw [Finset.sum_range_succ' _ (Q + 1), add_comm]; simp [b]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (Q + 2)) a b
  rw [← habs_sq, ha_sum, hb_sum] at hcs
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : ∀ j : ℕ, x + ((j + 1 : ℕ) : ℝ) * h =
      ((τ + (r : ℤ) - ((j + 1 : ℕ) : ℤ) * (d : ℤ) + 1 : ℤ) : ℝ) / n := fun j ↦ by
    dsimp [x, h]; push_cast; field_simp [hn0]; ring
  refine (hcs.trans (mul_le_mul_of_nonneg_right hchoose_le (by positivity))).trans_eq ?_
  simp_rw [heq]; rfl

/-- **Lemma 14 (`ℤ`-indexed form)**: For any degree-`Q` polynomial `P : ℝ[X]`, `n > 0`,
changepoint `τ : ℤ`, step values `θ₀ θ₁ : ℝ`, and `max κ₁ (4 ^ (Q + 1)) ≤ κ₀`, the squared error
is at least `missCpConst Q * κ₁ * (θ₁ - θ₀)^2`. -/
theorem lemma_meanMissCp_int (Q : ℕ) {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hdeg : P.natDegree ≤ Q)
    (θ₀ θ₁ : ℝ) (τ : ℤ) {κ₀ κ₁ : ℕ} (hκ : max κ₁ (4 ^ (Q + 1)) ≤ κ₀) :
    missCpConst Q * (κ₁ : ℝ) * (θ₁ - θ₀) ^ 2 ≤
      (∑ l ∈ Finset.Ico (τ - (κ₀ : ℤ)) τ, (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) +
        (∑ l ∈ Finset.Ico τ (τ + (κ₁ : ℤ)), (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2) := by
  by_cases hκ₁ : κ₁ = 0
  · subst hκ₁; simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
  have hκ₁_le : κ₁ ≤ κ₀ := le_trans (le_max_left _ _) hκ
  have h4_le : 4 ^ (Q + 1) ≤ κ₀ := le_trans (le_max_right _ _) hκ
  let d : ℕ := κ₀ / (Q + 1)
  have hd_mul : (Q + 1) * d ≤ κ₀ := Nat.mul_div_le κ₀ (Q + 1)
  have hq_le_4 : ∀ q : ℕ, q + 1 ≤ 4 ^ (q + 1) := fun q ↦ by
    induction q with | zero => norm_num | succ _ ih => rw [pow_succ]; linarith
  have hκ₀_lt : κ₀ < 2 * (Q + 1) * d := by
    have hrem := Nat.div_add_mod κ₀ (Q + 1)
    have hmod_lt : κ₀ % (Q + 1) < Q + 1 := Nat.mod_lt κ₀ (Nat.succ_pos Q)
    have hd_pos : 1 ≤ d := Nat.div_pos ((hq_le_4 Q).trans h4_le) (Nat.succ_pos Q)
    have : (Q + 1) * d + (Q + 1) ≤ 2 * (Q + 1) * d := by nlinarith only [hd_pos]
    dsimp [d] at *; omega
  let R : ℕ := min κ₁ d
  have hR_le_κ₁ : R ≤ κ₁ := min_le_left _ _; have hR_le_d : R ≤ d := min_le_right _ _
  have hκ₁_le_R : κ₁ ≤ 2 * (Q + 1) * R := by
    dsimp only [R]; rcases le_total κ₁ d with h | h
    · rw [min_eq_left h]; exact Nat.le_mul_of_pos_left κ₁ (by positivity)
    · rw [min_eq_right h]; exact hκ₁_le.trans hκ₀_lt.le
  have hsum_R : (R : ℝ) * (θ₁ - θ₀) ^ 2 ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) *
      ((∑ r ∈ Finset.range R, (P.eval (((τ + (r : ℤ) + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2) +
        ∑ j ∈ Finset.range (Q + 1), ∑ r ∈ Finset.range R,
          (P.eval (((τ + (r : ℤ) - ((j + 1 : ℕ) : ℤ) * (d : ℤ) + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) := by
    have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.range R) ↦
      point_diff_sq_le_of_natDegree (d := d) hn hdeg θ₀ θ₁ τ r
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib] at hs
    exact hs.trans_eq (by rw [Finset.sum_comm])
  have hterm1_le : (∑ r ∈ Finset.range R, (P.eval (((τ + (r : ℤ) + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2) ≤
      ∑ l ∈ Finset.Ico τ (τ + (κ₁ : ℤ)), (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2 :=
    Finset.sum_le_sum_of_injOn (fun r ↦ τ + (r : ℤ))
      (fun _ _ _ _ heq ↦ Nat.cast_injective (add_left_cancel heq))
      (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
                     have := Finset.mem_range.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)
  have hterm0_le : ∀ j ∈ Finset.range (Q + 1), (∑ r ∈ Finset.range R,
        (P.eval (((τ + (r : ℤ) - ((j + 1 : ℕ) : ℤ) * (d : ℤ) + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) ≤
        ∑ l ∈ Finset.Ico (τ - (κ₀ : ℤ)) τ,
          (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2 := fun j hj ↦ by
    have hjdn : (j + 1) * d ≤ κ₀ := (Nat.mul_le_mul_right d (Finset.mem_range.mp hj)).trans hd_mul
    refine Finset.sum_le_sum_of_injOn (fun r ↦ τ + (r : ℤ) - ((j + 1 : ℕ) : ℤ) * (d : ℤ))
      (fun _ _ _ _ heq ↦ Nat.cast_injective (add_left_cancel (sub_left_inj.mp heq)))
      (fun x hx ↦ ?_) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hrdn : r < (j + 1) * d :=
      lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hr) hR_le_d)
        (Nat.le_mul_of_pos_left d (Nat.succ_pos j))
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hterm0_sum := (Finset.sum_le_sum hterm0_le).trans_eq (by simp :
    (∑ _ ∈ Finset.range (Q + 1),
      ∑ l ∈ Finset.Ico (τ - (κ₀ : ℤ)) τ, (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) =
      ((Q + 1 : ℕ) : ℝ) *
        ∑ l ∈ Finset.Ico (τ - (κ₀ : ℤ)) τ, (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2)
  have hcomb : (R : ℝ) * (θ₁ - θ₀) ^ 2 ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) *
      ((∑ l ∈ Finset.Ico (τ - (κ₀ : ℤ)) τ, (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) +
        (∑ l ∈ Finset.Ico τ (τ + (κ₁ : ℤ)), (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2)) := by
    have h1 := le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ :
      0 ≤ ∑ l ∈ Finset.Ico τ (τ + (κ₁ : ℤ)), (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2)
      (by exact_mod_cast (by omega : 1 ≤ Q + 1) : (1 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    have h2 := hsum_R.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1_le hterm0_sum)
      (by positivity))
    nlinarith only [h1, h2, show (0 : ℝ) ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) by positivity]
  have hκ₁_real : (κ₁ : ℝ) ≤ 2 * ((Q + 1 : ℕ) : ℝ) * (R : ℝ) := by exact_mod_cast hκ₁_le_R
  rw [missCpConst_def, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hκ₁_real (sq_nonneg (θ₁ - θ₀)), hcomb,
    show (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) by positivity]

/-- **Lemma 14 (reversed `ℤ`-indexed form)**: Same lower bound with `κ₀` and `κ₁` swapped. -/
theorem lemma_meanMissCp_rev_int (Q : ℕ) {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hdeg : P.natDegree ≤ Q)
    (θ₀ θ₁ : ℝ) (τ : ℤ) {κ₀ κ₁ : ℕ} (hκ : max κ₀ (4 ^ (Q + 1)) ≤ κ₁) :
    missCpConst Q * (κ₀ : ℝ) * (θ₁ - θ₀) ^ 2 ≤
      (∑ l ∈ Finset.Ico (τ - (κ₀ : ℤ)) τ, (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₀) ^ 2) +
        (∑ l ∈ Finset.Ico τ (τ + (κ₁ : ℤ)), (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ₁) ^ 2) := by
  let Qrev : ℝ[X] := P.comp (Polynomial.C ((2 * (τ : ℝ) + 1) / (n : ℝ)) - Polynomial.X)
  have hd : (Polynomial.C ((2 * (τ : ℝ) + 1) / (n : ℝ)) - Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hfwd := lemma_meanMissCp_int Q hn
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hd).trans (by simpa using hdeg)))
    θ₁ θ₀ τ hκ
  have heval : ∀ l : ℤ,
      Qrev.eval (((l + 1 : ℤ) : ℝ) / n) = P.eval ((((2 * τ - 1 - l : ℤ) + 1 : ℤ) : ℝ) / n) := by
    intro l; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Qrev, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]; congr 1; push_cast; field_simp [hn0]; ring
  have hbij : ∀ (a b c d : ℤ) (θ : ℝ), a = 2 * τ - d → b = 2 * τ - c →
      (∑ l ∈ Finset.Ico a b, (Qrev.eval (((l + 1 : ℤ) : ℝ) / n) - θ) ^ 2) =
        ∑ l ∈ Finset.Ico c d, (P.eval (((l + 1 : ℤ) : ℝ) / n) - θ) ^ 2 := fun a b c d θ _ _ ↦
    Finset.sum_bij (fun l _ ↦ 2 * τ - 1 - l)
      (fun l hl ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hl; omega))
      (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨2 * τ - 1 - m, Finset.mem_Ico.mpr (by
        have := Finset.mem_Ico.mp hm; omega), by omega⟩) (fun l _ ↦ by rw [heval l])
  rw [hbij (τ - (κ₁ : ℤ)) τ τ (τ + (κ₁ : ℤ)) θ₁ (by omega) (by omega),
    hbij τ (τ + (κ₀ : ℤ)) (τ - (κ₀ : ℤ)) τ θ₀ (by omega) (by omega), add_comm] at hfwd
  rwa [show (θ₀ - θ₁) ^ 2 = (θ₁ - θ₀) ^ 2 by ring] at hfwd

private lemma sum_Ico_nat_eq_sum_Ico_int (f : ℝ → ℝ) (n a b : ℕ) :
    (∑ l ∈ Finset.Ico a b, f (((l + 1 : ℕ) : ℝ) / n)) =
      ∑ l ∈ Finset.Ico (a : ℤ) (b : ℤ), f (((l + 1 : ℤ) : ℝ) / n) :=
  Finset.sum_bij (fun l _ ↦ (l : ℤ))
    (fun l hl ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hl; omega))
    (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨k.toNat, Finset.mem_Ico.mpr (by
      have := Finset.mem_Ico.mp hk; omega), by have := Finset.mem_Ico.mp hk; omega⟩)
    (fun _ _ ↦ by push_cast; rfl)

/-- **Lemma 14 (`ℕ`-indexed form)**: For any degree-`Q` polynomial `P : ℝ[X]`, `n > 0`,
changepoint `τ : ℕ`, `θ₀ θ₁ : ℝ`, and `κ₀ κ₁ : ℕ` with `κ₀ ≤ τ` and `max κ₁ (4 ^ (Q + 1)) ≤ κ₀`. -/
theorem lemma_meanMissCp (Q : ℕ) {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hdeg : P.natDegree ≤ Q)
    (θ₀ θ₁ : ℝ) {τ κ₀ κ₁ : ℕ} (hτ : κ₀ ≤ τ) (hκ : max κ₁ (4 ^ (Q + 1)) ≤ κ₀) :
    missCpConst Q * (κ₁ : ℝ) * (θ₁ - θ₀) ^ 2 ≤
      (∑ l ∈ Finset.Ico (τ - κ₀) τ, (P.eval (((l + 1 : ℕ) : ℝ) / n) - θ₀) ^ 2) +
        (∑ l ∈ Finset.Ico τ (τ + κ₁), (P.eval (((l + 1 : ℕ) : ℝ) / n) - θ₁) ^ 2) := by
  rw [sum_Ico_nat_eq_sum_Ico_int (fun x ↦ (P.eval x - θ₀) ^ 2), Nat.cast_sub hτ,
    sum_Ico_nat_eq_sum_Ico_int (fun x ↦ (P.eval x - θ₁) ^ 2), Nat.cast_add]
  exact lemma_meanMissCp_int Q hn hdeg θ₀ θ₁ (τ : ℤ) hκ

/-- **Lemma 14 (reversed `ℕ`-indexed form)**: Same lower bound with `κ₀` and `κ₁` swapped. -/
theorem lemma_meanMissCp_rev (Q : ℕ) {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hdeg : P.natDegree ≤ Q)
    (θ₀ θ₁ : ℝ) {τ κ₀ κ₁ : ℕ} (hτ : κ₀ ≤ τ) (hκ : max κ₀ (4 ^ (Q + 1)) ≤ κ₁) :
    missCpConst Q * (κ₀ : ℝ) * (θ₁ - θ₀) ^ 2 ≤
      (∑ l ∈ Finset.Ico (τ - κ₀) τ, (P.eval (((l + 1 : ℕ) : ℝ) / n) - θ₀) ^ 2) +
        (∑ l ∈ Finset.Ico τ (τ + κ₁), (P.eval (((l + 1 : ℕ) : ℝ) / n) - θ₁) ^ 2) := by
  rw [sum_Ico_nat_eq_sum_Ico_int (fun x ↦ (P.eval x - θ₀) ^ 2), Nat.cast_sub hτ,
    sum_Ico_nat_eq_sum_Ico_int (fun x ↦ (P.eval x - θ₁) ^ 2), Nat.cast_add]
  exact lemma_meanMissCp_rev_int Q hn hdeg θ₀ θ₁ (τ : ℤ) hκ

end MeanMissCp

/-! ### Missing-Changepoint Penalty Lower Bound (Lemma 15) -/

section CostMissingCp

/-- Natural-number changepoint tolerance `⌈kappaBound C₁ σ₀ μ_k δ n Q⌉₊`. -/
noncomputable def kappaBoundNat (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) : ℕ :=
  Nat.ceil (kappaBound C₁ σ₀ μ_k δ n Q)

lemma kappaBoundNat_def (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) :
    kappaBoundNat C₁ σ₀ μ_k δ n Q = Nat.ceil (kappaBound C₁ σ₀ μ_k δ n Q) := by rfl

lemma four_pow_le_kappaBoundNat (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) :
    4 ^ (Q + 1) ≤ kappaBoundNat C₁ σ₀ μ_k δ n Q := by
  rw [kappaBoundNat_def, ← Nat.cast_le (α := ℝ), kappaBound_def]
  exact (le_max_right _ ((4 ^ (Q + 1) : ℕ) : ℝ)).trans (Nat.le_ceil _)

lemma mul_log_le_kappaBoundNat (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) :
    C₁ * (σ₀ ^ 2 / μ_k ^ 2) * (Real.log n) ^ (1 + δ) ≤ (kappaBoundNat C₁ σ₀ μ_k δ n Q : ℝ) := by
  rw [kappaBoundNat_def, kappaBound_def]
  exact ((Int.le_ceil _).trans (le_max_left _ _)).trans (Nat.le_ceil _)

lemma kappaBoundNat_le_of_le {C₁ σ₀ μ_k δ : ℝ} {n Q N : ℕ}
    (h1 : C₁ * (σ₀ ^ 2 / μ_k ^ 2) * (Real.log n) ^ (1 + δ) ≤ (N : ℝ)) (h2 : 4 ^ (Q + 1) ≤ N) :
    kappaBoundNat C₁ σ₀ μ_k δ n Q ≤ N := by
  rw [kappaBoundNat_def, kappaBound_def]
  exact Nat.ceil_le.mpr (max_le (by exact_mod_cast Int.ceil_le.mpr h1) (Nat.cast_le.mpr h2))

/-- Under `SegmentLengthTrendAssump`, `kappaBoundNat` fits inside both adjacent true-partition
segments around changepoint `τ_k` once `(Real.log n)^deltaTilde ≥ C₁` and
`(σ₀² / μ_j²) (log n)^{1 + δ + deltaTilde} ≥ 4^{rQ + 1}`. -/
lemma kappaBoundNat_le_cpBoundary_gaps {m n rQ : ℕ} {A : AnomalyPartition m}
    {μ : Fin A.K → ℝ} {C₁ σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n)
    (_hC₁ : 0 ≤ C₁) (_hσ₀ : 0 ≤ σ₀) (hlog1 : 1 ≤ Real.log n)
    (hlog_tilde : C₁ ≤ (Real.log n) ^ deltaTilde) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2 * A.K)
    (h4 : (4 ^ (rQ + 1) : ℝ) ≤
      (σ₀ ^ 2 / μ ⟨(k - 1) / 2, by omega⟩ ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)) :
    let κ_k := kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n rQ
    κ_k ≤ A.cpBoundary k - A.cpBoundary (k - 1) ∧ κ_k ≤ A.cpBoundary (k + 1) - A.cpBoundary k := by
  intro κ_k; let jk : Fin A.K := ⟨(k - 1) / 2, by omega⟩
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hgaps := A.cpBoundary_gaps_ge_of_assump hseg hk₁ hk₂
  have hmul : C₁ * (σ₀ ^ 2 / μ jk ^ 2) * (Real.log n) ^ (1 + δ) ≤
      (σ₀ ^ 2 / μ jk ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) := by
    have h1 := mul_le_mul_of_nonneg_right hlog_tilde
      (by positivity : 0 ≤ (σ₀ ^ 2 / μ jk ^ 2) * (Real.log n) ^ (1 + δ))
    conv_rhs => rw [show 1 + δ + deltaTilde = (1 + δ) + deltaTilde by ring, Real.rpow_add hlog0]
    linarith only [h1]
  have h4c : ((4 ^ (rQ + 1) : ℕ) : ℝ) ≤
      (σ₀ ^ 2 / μ jk ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) := by push_cast; exact h4
  exact ⟨kappaBoundNat_le_of_le (hmul.trans hgaps.1) (by exact_mod_cast h4c.trans hgaps.1),
    kappaBoundNat_le_of_le (hmul.trans hgaps.2) (by exact_mod_cast h4c.trans hgaps.2)⟩

private lemma sum_segSet_nat_eq_Ico {m a b : ℕ} (hbm : b ≤ m) (g : ℕ → ℝ) :
    (∑ l ∈ segSet m a b, g l.1) = ∑ l ∈ Finset.Ico a b, g l :=
  Finset.sum_bij (fun l _ ↦ l.1) (fun l hl ↦ Finset.mem_Ico.mpr ((mem_segSet m a b l).mp hl))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hbm⟩,
      (mem_segSet _ _ _ _).mpr (Finset.mem_Ico.mp hx), rfl⟩) (fun _ _ ↦ rfl)

private lemma cross_pair_lower {m : ℕ} (S₁ S₂ : Finset (Fin m)) (u Δ₁ Δ₂ : Fin m → ℝ)
    {C SL Q₁ Q₂ : ℝ} (hq1 : 0 ≤ Q₁) (hq2 : 0 ≤ Q₂)
    (h1 : |∑ l ∈ S₁, u l * Δ₁ l| ≤ Real.sqrt C * Real.sqrt SL * Real.sqrt Q₁)
    (h2 : |∑ l ∈ S₂, u l * Δ₂ l| ≤ Real.sqrt C * Real.sqrt SL * Real.sqrt Q₂) :
    -(2 * Real.sqrt C * Real.sqrt SL * Real.sqrt (2 * (Q₁ + Q₂))) ≤
      2 * (∑ l ∈ S₁, u l * Δ₁ l) + 2 * (∑ l ∈ S₂, u l * Δ₂ l) := by
  have hsq : (Real.sqrt Q₁ + Real.sqrt Q₂) ^ 2 ≤ 2 * (Q₁ + Q₂) := by
    nlinarith only [sq_nonneg (Real.sqrt Q₁ - Real.sqrt Q₂), Real.sq_sqrt hq1, Real.sq_sqrt hq2]
  have hsqrt : Real.sqrt Q₁ + Real.sqrt Q₂ ≤ Real.sqrt (2 * (Q₁ + Q₂)) :=
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg Q₁) (Real.sqrt_nonneg Q₂))).symm.trans_le
      (Real.sqrt_le_sqrt hsq)
  linarith only [neg_le_of_abs_le h1, neg_le_of_abs_le h2,
    mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg SL))]

private lemma abs_sum_mul_le_of_sq_le {m : ℕ} (S : Finset (Fin m)) (u Δ : Fin m → ℝ)
    {C SL Q : ℝ} (hC : 0 ≤ C) (hSL : 0 ≤ SL) (hQ : 0 ≤ Q) (hQeq : Q = ∑ l ∈ S, Δ l ^ 2)
    (hu : ∑ l : Fin m, u l ^ 2 ≤ C * SL) :
    |∑ l ∈ S, u l * Δ l| ≤ Real.sqrt C * Real.sqrt SL * Real.sqrt Q := by
  have hsq : (∑ l ∈ S, u l * Δ l) ^ 2 ≤ (Real.sqrt C * Real.sqrt SL * Real.sqrt Q) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hSL, Real.sq_sqrt hQ, hQeq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq S u Δ).trans (mul_le_mul_of_nonneg_right
      ((Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (u l)).trans hu)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- **Lemma 15** (`lemma:costMissingCp`): Missing changepoint `τ_k = A.cpBoundary k`
(`1 ≤ k ≤ 2K`) across `[τ_k - κ_k, τ_k + κ_k)` for any degree-`rQ` polynomial `T_hat` incurs a
penalized CAPA cost increase of at least `(1 / 2) * σ₀^2 * (Real.log n)^(1 + δ)`. -/
theorem lemma_costMissingCp {m n rQ : ℕ} (hn : 0 < n)
    {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (hX_poly : ∀ (S : Finset (Fin m)) (β : Fin (rQ + 1) → ℝ),
      WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (rQ + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈ colSpan X S)
    {A : AnomalyPartition m} {μ : Fin A.K → ℝ} {T T_hat R W e Y : Fin m → ℝ}
    {σ₀ sigmaHat C₁ C₅ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (_hσ₀ : 0 ≤ σ₀) (_hC₅ : 0 ≤ C₅) (hσ_nonneg : 0 ≤ sigmaHat) (hσ_hi : sigmaHat ≤ C₅ * σ₀)
    (hC₆ : 0 ≤ C₆) (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (_hlam : 0 ≤ lamColl)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst rQ ≤ C₁)
    (hlog1 : 1 ≤ Real.log n)
    (hlogδ : 2 * (4 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 + 2 * Real.sqrt (C₁₃ * C₁₄) +
      2 * Real.sqrt (C₆ * C₁₄) + C₁₄) ≤ (Real.log n) ^ δ)
    (hY : ∀ l : Fin m, Y l = A.signal μ l + T l + W l + e l)
    (hT_poly : ∃ β : Fin (rQ + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (rQ + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hThat_poly : ∃ βhat : Fin (rQ + 1) → ℝ, ∀ l : Fin m,
      T_hat l = ∑ j : Fin (rQ + 1), βhat j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hR_poly : ∃ βR : Fin (rQ + 1) → ℝ, ∀ l : Fin m,
      R l = ∑ j : Fin (rQ + 1), βR j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ a b, S = segSet m a b) →
      noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2 * A.K)
    (hμ_ne : μ ⟨(k - 1) / 2, by omega⟩ ≠ 0)
    (hgap_l : kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n rQ ≤
      A.cpBoundary k - A.cpBoundary (k - 1))
    (hgap_r : kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n rQ ≤
      A.cpBoundary (k + 1) - A.cpBoundary k) :
    let τ_k := A.cpBoundary k
    let κ_k := kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n rQ
    intervalCost (Y - T_hat) (τ_k - κ_k) (τ_k + κ_k) -
        intervalCost (e + R + W) (τ_k - κ_k) τ_k -
        intervalCost (e + R + W) τ_k (τ_k + κ_k) -
        (1 / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) ≥
      (1 / 2) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
  intro τ_k κ_k
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hSL : 0 ≤ σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg σ₀) hlog0.le
  have h4_le : 4 ^ (rQ + 1) ≤ κ_k := four_pow_le_kappaBoundNat _ _ _ _ _ _
  have hκ_le_τ : κ_k ≤ τ_k := hgap_l.trans (Nat.sub_le τ_k _)
  have hτ_add_le_succ : τ_k + κ_k ≤ A.cpBoundary (k + 1) := by
    have h1 := A.cpBoundary_le_succ hk₂; have h2 := hgap_r; dsimp only [τ_k, κ_k] at h1 h2 ⊢; omega
  have hτ_add_le_m : τ_k + κ_k ≤ m := hτ_add_le_succ.trans (A.cpBoundary_le_m (by omega))
  let S₁ := segSet m (τ_k - κ_k) τ_k; let S₂ := segSet m τ_k (τ_k + κ_k)
  let S₁₂ := segSet m (τ_k - κ_k) (τ_k + κ_k)
  let θ₀ := A.cpValue μ (k - 1); let θ₁ := A.cpValue μ k
  have hsig₁ : ∀ l ∈ S₁, A.signal μ l = θ₀ := by
    have hle := A.cpBoundary_le_succ (by omega : k - 1 ≤ 2 * A.K)
    rw [Nat.sub_add_cancel hk₁] at hle
    exact fun l hl ↦ A.signal_eq_cpValue μ (by omega)
      (segSet_subset_segSet (by omega) (by rw [Nat.sub_add_cancel hk₁]) hl)
  have hsig₂ : ∀ l ∈ S₂, A.signal μ l = θ₁ := fun l hl ↦
    A.signal_eq_cpValue μ hk₂ (segSet_subset_segSet le_rfl hτ_add_le_succ hl)
  obtain ⟨β, hβ⟩ := hT_poly; obtain ⟨βhat, hβhat⟩ := hThat_poly; obtain ⟨βR, hβR⟩ := hR_poly
  have hR_mem : WithLp.toLp 2 (fun l : S₁₂ ↦ R l.1) ∈ colSpan X S₁₂ := by
    rw [show (fun l : S₁₂ ↦ R l.1) = _ from funext fun l ↦ hβR l.1]; exact hX_poly S₁₂ βR
  have hcost_err : intervalCost (e + R + W) (τ_k - κ_k) τ_k +
      intervalCost (e + R + W) τ_k (τ_k + κ_k) ≤ (∑ l ∈ S₁₂, (e l + W l) ^ 2) +
        (2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄) * σ₀ ^ 2 * Real.log n := by
    rw [intervalCost_add_of_le (e + R + W) (Nat.sub_le τ_k κ_k) (Nat.le_add_right τ_k κ_k),
      intervalCost_eq_sum_segSet]
    have hsub := sum_err_triple_sub_pair_le X S₁₂ hlog0.le hC₁₃ hC₁₄ hC₆ hR_mem hR_sum hW_sum
      (hnoise S₁₂ ⟨τ_k - κ_k, τ_k + κ_k, rfl⟩)
    change (∑ l ∈ S₁₂, (e + R + W) l ^ 2) - (∑ l ∈ S₁₂, (e + W) l ^ 2) ≤ _ at hsub
    change ∑ l ∈ S₁₂, (e + R + W) l ^ 2 ≤ _
    linarith only [hsub, show (∑ l ∈ S₁₂, (e + W) l ^ 2) = ∑ l ∈ S₁₂, (e l + W l) ^ 2 from rfl]
  let Δ₁ : Fin m → ℝ := fun l ↦ θ₀ + T l - T_hat l; let Δ₂ : Fin m → ℝ := fun l ↦ θ₁ + T l - T_hat l
  let Q₁ : ℝ := ∑ l ∈ S₁, Δ₁ l ^ 2; let Q₂ : ℝ := ∑ l ∈ S₂, Δ₂ l ^ 2; let Q_diff : ℝ := Q₁ + Q₂
  have hY_expand : intervalCost (Y - T_hat) (τ_k - κ_k) (τ_k + κ_k) =
      (∑ l ∈ S₁₂, (e l + W l) ^ 2) + 2 * (∑ l ∈ S₁, e l * Δ₁ l) + 2 * (∑ l ∈ S₂, e l * Δ₂ l) +
        2 * (∑ l ∈ S₁, W l * Δ₁ l) + 2 * (∑ l ∈ S₂, W l * Δ₂ l) + Q_diff := by
    have hpart : ∀ (S : Finset (Fin m)) (θ : ℝ) (Δ : Fin m → ℝ),
        (∀ l ∈ S, A.signal μ l = θ) → (∀ l, Δ l = θ + T l - T_hat l) →
        (∑ l ∈ S, (Y - T_hat) l ^ 2) = (∑ l ∈ S, (e l + W l) ^ 2) +
          2 * (∑ l ∈ S, e l * Δ l) + 2 * (∑ l ∈ S, W l * Δ l) + ∑ l ∈ S, Δ l ^ 2 := by
      intro S θ Δ hs hΔ
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l hl ↦ by simp only [Pi.sub_apply, hY l, hs l hl, hΔ l]; ring
    have hdisj := disjoint_segSet m (τ_k - κ_k) τ_k (τ_k + κ_k)
    rw [intervalCost_eq_sum_segSet]; change ∑ l ∈ S₁₂, (Y - T_hat) l ^ 2 = _
    dsimp [S₁₂, Q_diff, Q₁, Q₂]
    rw [segSet_union_segSet m (Nat.sub_le τ_k κ_k) (Nat.le_add_right τ_k κ_k),
      Finset.sum_union hdisj, Finset.sum_union hdisj]
    change (∑ l ∈ S₁, (Y - T_hat) l ^ 2) + (∑ l ∈ S₂, (Y - T_hat) l ^ 2) = _
    rw [hpart S₁ θ₀ Δ₁ hsig₁ (fun _ ↦ rfl), hpart S₂ θ₁ Δ₂ hsig₂ (fun _ ↦ rfl)]
    dsimp [S₁, S₂]; ring
  have hq1 : 0 ≤ Q₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq2 : 0 ≤ Q₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he_abs : ∀ (S : Finset (Fin m)) (θ : ℝ) (a b : ℕ) (hS : S = segSet m a b)
      (Δ : Fin m → ℝ) (hΔ : Δ = fun l ↦ θ + T l - T_hat l),
      |∑ l ∈ S, e l * Δ l| ≤ Real.sqrt C₁₃ * Real.sqrt (σ₀ ^ 2 * Real.log n) *
        Real.sqrt (∑ l ∈ S, Δ l ^ 2) := fun S θ a b hS Δ hΔ ↦ by
    subst hΔ; let β' : Fin (rQ + 1) → ℝ := fun j ↦ (if j.1 = 0 then θ else 0) + β j - βhat j
    have hmem : WithLp.toLp 2 (fun l : S ↦ θ + T l.1 - T_hat l.1) ∈ colSpan X S := by
      rw [show (fun l : S ↦ θ + T l.1 - T_hat l.1) = fun l : S ↦
          ∑ j : Fin (rQ + 1), β' j * ((l.1.1 + 1 : ℝ) / n) ^ (j.1 : ℕ) from funext fun l ↦ by
        have h0 : (∑ j : Fin (rQ + 1),
            (if j.1 = 0 then θ else 0) * ((l.1.1 + 1 : ℝ) / n) ^ (j.1 : ℕ)) = θ := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0; simp [show j.1 ≠ 0 from fun h ↦ hj0 (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [hβ l.1, hβhat l.1, ← h0, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [β']; ring]
      exact hX_poly S β'
    exact (abs_sum_mul_le_sqrt_noiseProjQuad X S hmem e).trans
      (mul_le_mul_of_nonneg_right (sqrt_noiseProjQuad_le X S hC₁₃ (hnoise S ⟨a, b, hS⟩))
        (Real.sqrt_nonneg _))
  have he_cross := cross_pair_lower S₁ S₂ e Δ₁ Δ₂ hq1 hq2
    (he_abs S₁ θ₀ (τ_k - κ_k) τ_k rfl Δ₁ rfl) (he_abs S₂ θ₁ τ_k (τ_k + κ_k) rfl Δ₂ rfl)
  have hW_sum' : ∑ l : Fin m, W l ^ 2 ≤ C₆ * (σ₀ ^ 2 * Real.log n) := by rwa [← mul_assoc]
  have hW_cross := cross_pair_lower S₁ S₂ W Δ₁ Δ₂ hq1 hq2
    (abs_sum_mul_le_of_sq_le S₁ W Δ₁ hC₆ hSL hq1 rfl hW_sum')
    (abs_sum_mul_le_of_sq_le S₂ W Δ₂ hC₆ hSL hq2 rfl hW_sum')
  have hQ_sq : (1 / 2) * Q_diff - 4 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 * σ₀ ^ 2 * Real.log n ≤
      Q_diff - 2 * (Real.sqrt C₁₃ + Real.sqrt C₆) * Real.sqrt (σ₀ ^ 2 * Real.log n) *
        Real.sqrt (2 * Q_diff) := by
    rw [Real.sqrt_mul zero_le_two]
    nlinarith only [sq_nonneg (Real.sqrt Q_diff - 2 * Real.sqrt 2 *
      ((Real.sqrt C₁₃ + Real.sqrt C₆) * Real.sqrt (σ₀ ^ 2 * Real.log n))),
      show ((Real.sqrt C₁₃ + Real.sqrt C₆) * Real.sqrt (σ₀ ^ 2 * Real.log n)) ^ 2 =
        (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 * (σ₀ ^ 2 * Real.log n) by
          rw [mul_pow, Real.sq_sqrt hSL],
      Real.sq_sqrt (add_nonneg hq1 hq2), Real.sq_sqrt zero_le_two]
  have hQ_miss : missCpConst rQ * (κ_k : ℝ) * (θ₁ - θ₀) ^ 2 ≤ Q_diff := by
    let P_diff : ℝ[X] := ∑ j : Fin (rQ + 1), Polynomial.C (βhat j - β j) * Polynomial.X ^ j.1
    have hP_deg : P_diff.natDegree ≤ rQ := (Polynomial.natDegree_sum_le _ _).trans
      (Finset.sup_le fun j _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2))
    have hdiff_eval : ∀ (θ : ℝ) (l : Fin m),
        (θ + T l - T_hat l) ^ 2 = (P_diff.eval (((l.1 + 1 : ℕ) : ℝ) / n) - θ) ^ 2 := fun θ l ↦ by
      rw [show P_diff.eval (((l.1 + 1 : ℕ) : ℝ) / n) =
        ∑ j : Fin (rQ + 1), (βhat j - β j) * ((l.1 + 1 : ℝ) / n) ^ j.1 by
          dsimp [P_diff]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp,
        hβ l, hβhat l]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    dsimp [Q_diff, Q₁, Q₂, S₁, S₂]
    rw [Finset.sum_congr rfl (fun l _ ↦ hdiff_eval θ₀ l),
      Finset.sum_congr rfl (fun l _ ↦ hdiff_eval θ₁ l),
      sum_segSet_nat_eq_Ico (hτ_add_le_m.trans' (Nat.le_add_right _ _))
        (fun l ↦ (P_diff.eval (((l + 1 : ℕ) : ℝ) / n) - θ₀) ^ 2),
      sum_segSet_nat_eq_Ico hτ_add_le_m (fun l ↦ (P_diff.eval (((l + 1 : ℕ) : ℝ) / n) - θ₁) ^ 2)]
    exact lemma_meanMissCp rQ hn hP_deg θ₀ θ₁ hκ_le_τ (max_le le_rfl h4_le)
  have hjump_sq : (θ₁ - θ₀) ^ 2 = μ ⟨(k - 1) / 2, by omega⟩ ^ 2 := by
    rw [← sq_abs (θ₁ - θ₀)]; dsimp [θ₀, θ₁]
    rw [A.abs_cpValue_sub_eq_cpJump μ hk₁ hk₂, AnomalyPartition.cpJump_def]
    split_ifs <;> [rw [sq_abs]; omega]
  have hmiss_lower : ((1 / 2) * lamColl * C₅ ^ 2 + 1) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) ≤
      (1 / 2) * Q_diff := by
    have hμ2 : 0 < μ ⟨(k - 1) / 2, by omega⟩ ^ 2 := sq_pos_of_ne_zero hμ_ne
    have hκ_mul : C₁ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) ≤
        (κ_k : ℝ) * μ ⟨(k - 1) / 2, by omega⟩ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_log_le_kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n rQ) hμ2.le
      rwa [show C₁ * (σ₀ ^ 2 / μ ⟨(k - 1) / 2, by omega⟩ ^ 2) * (Real.log n) ^ (1 + δ) *
          μ ⟨(k - 1) / 2, by omega⟩ ^ 2 = C₁ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) by
        field_simp [hμ2.ne']] at h1
    have hstep1 := mul_le_mul_of_nonneg_right
      (by linarith only [(div_le_iff₀ (missCpConst_pos rQ)).mp hC₁] :
        (1 / 2) * lamColl * C₅ ^ 2 + 1 ≤ (1 / 2) * missCpConst rQ * C₁)
      (mul_nonneg (sq_nonneg σ₀) (Real.rpow_nonneg hlog0.le (1 + δ)))
    have hstep2 := mul_le_mul_of_nonneg_left hκ_mul
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (missCpConst_pos rQ).le)
    have hstep3 := mul_le_mul_of_nonneg_left hQ_miss (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hjump_sq] at hstep3; linarith only [hstep1, hstep2, hstep3]
  have hsig_pen : (1 / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) ≤
      (1 / 2) * lamColl * C₅ ^ 2 * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_nonneg hσ_hi 2)
        (by positivity : 0 ≤ (1 / 2) * lamColl)) (Real.rpow_nonneg hlog0.le (1 + δ)),
      show (C₅ * σ₀) ^ 2 = C₅ ^ 2 * σ₀ ^ 2 by ring]
  have hlog_abs : (4 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 + 2 * Real.sqrt (C₁₃ * C₁₄) +
        2 * Real.sqrt (C₆ * C₁₄) + C₁₄) * σ₀ ^ 2 * Real.log n ≤
      (1 / 2) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
    have h1 := mul_le_mul_of_nonneg_right hlogδ hSL; rw [Real.rpow_add hlog0, Real.rpow_one]
    linarith only [h1]
  linarith only [hY_expand, hcost_err, he_cross, hW_cross, hQ_sq, hmiss_lower, hsig_pen, hlog_abs]

end CostMissingCp

end Papers.arxiv_2508_21128
