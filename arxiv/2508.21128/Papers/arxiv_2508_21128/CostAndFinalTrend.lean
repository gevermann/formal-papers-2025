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
public import Papers.arxiv_2508_21128.VarianceAndDiff
public import Papers.arxiv_2508_21128.SamplingAndDeterminant
public import Papers.arxiv_2508_21128.NoiseAndMissCp
public import Papers.arxiv_2508_21128.MatrixAndTrendSingle

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Positivity

/-!
# Penalized CAPA Cost Comparisons and Final Trend Estimation Consistency

This module formalizes the global penalized CAPA cost comparison and trend selection theory of
Zhang, Pein, and Eckley (`arXiv:2508.21128v1`, Sections 8.1 and 8.6) under standard Lean axioms,
covering both direct series on `Fin n` (Setting 1(a)) and lag-`D` differenced series on
`Fin (n - D)` (Setting 1(b)) in deterministic, uniform finite-sample high-probability, and
asymptotic forms.

## Main declarations

- `Papers.arxiv_2508_21128.kappaBoundNat_cast_eq`,
  `Papers.arxiv_2508_21128.kappaBound_le_of_le`,
  `Papers.arxiv_2508_21128.goodAnomalySet_mono`,
  `Papers.arxiv_2508_21128.three_mul_kappaBoundNat_le_of_assump`: tolerance and gap bounds.
- `Papers.arxiv_2508_21128.exists_poly_of_le`,
  `Papers.arxiv_2508_21128.trendDesignMatrix_mulVec_exists_poly_le`,
  `Papers.arxiv_2508_21128.diffDesignMatrix_mulVec_exists_poly_le`,
  `Papers.arxiv_2508_21128.exists_mulVec_diffDesignMatrix_of_poly`: degree zero-padding.
- `Papers.arxiv_2508_21128.costEstConst`, `Papers.arxiv_2508_21128.costExtraCpConst`,
  `Papers.arxiv_2508_21128.telescoping_cost_lower`, `Papers.arxiv_2508_21128.T1kTerm`,
  `Papers.arxiv_2508_21128.lemma_T1k`, `Papers.arxiv_2508_21128.T2kTerm`,
  `Papers.arxiv_2508_21128.lemma_T2k`: local CAPA cost bounds (`Lemmas 17–18`).
- `Papers.arxiv_2508_21128.diffCostsLogDeltaThresh`,
  `Papers.arxiv_2508_21128.lemma_differenceCosts`: global CAPA cost gap (`Lemma 16`).
- `Papers.arxiv_2508_21128.formalCp`,
  `Papers.arxiv_2508_21128.signal_const_of_no_formalCp`,
  `Papers.arxiv_2508_21128.sum_univ_eq_sum_range_segSet`: changepoint-interval partitioning
  utilities used by final trend estimation (`FinalTrend.lean`).

Uses repaired `capaCost` (`sigmaHat ^ 2`) and `SegmentLengthTrendAssump` (`μ k ^ 2`) per
`## Formalization Notes` in `README.md`.
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory Polynomial ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Tolerance Cast Identity, Degree Promotion, and Polynomial Column-Space Bridges -/

section DegreePromotionAndKappa

/-- `kappaBoundNat` casts back to `kappaBound` without rounding loss for all parameters. -/
lemma kappaBoundNat_cast_eq (C₁ σ₀ μ_k δ : ℝ) (n d : ℕ) :
    (kappaBoundNat C₁ σ₀ μ_k δ n d : ℝ) = kappaBound C₁ σ₀ μ_k δ n d := by
  let z : ℤ := max ⌈C₁ * (σ₀ ^ 2 / μ_k ^ 2) * (Real.log n) ^ (1 + δ)⌉ (4 ^ (d + 1) : ℕ)
  have hz0 : 0 ≤ z := le_trans (by positivity) (le_max_right _ _)
  have hcast : kappaBound C₁ σ₀ μ_k δ n d = ((z.toNat : ℕ) : ℝ) := by
    rw [kappaBound_def, show max ((⌈C₁ * (σ₀ ^ 2 / μ_k ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ)
        ((4 ^ (d + 1) : ℕ) : ℝ) = (z : ℝ) by
      dsimp only [z]; rw [← Int.cast_natCast (4 ^ (d + 1)), ← Int.cast_max],
      ← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hz0]
  rw [kappaBoundNat_def, hcast, Nat.ceil_natCast]

/-- Monotonicity of `kappaBound` in the polynomial degree parameter `d`. -/
lemma kappaBound_le_of_le (C₁ σ₀ μ_k δ : ℝ) (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    kappaBound C₁ σ₀ μ_k δ n d₁ ≤ kappaBound C₁ σ₀ μ_k δ n d₂ := by
  rw [kappaBound_def, kappaBound_def]
  exact max_le_max le_rfl (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Monotonicity of `goodAnomalySet` with respect to pointwise larger tolerances. -/
lemma goodAnomalySet_mono {m : ℕ} (A : AnomalyPartition m) {κ₁ κ₂ : Fin A.K → ℝ}
    (hκ : ∀ k : Fin A.K, κ₁ k ≤ κ₂ k) : goodAnomalySet A κ₁ ⊆ goodAnomalySet A κ₂ := by
  intro Ahat hmem; rw [mem_goodAnomalySet_iff] at hmem ⊢; obtain ⟨hK, hb⟩ := hmem
  exact ⟨hK, fun k ↦ ⟨(hb k).1.trans_le (hκ k), (hb k).2.trans_le (hκ k)⟩⟩

/-- Under `SegmentLengthTrendAssump`, once `4 * C₁ ≤ (Real.log n) ^ deltaTilde` and
`3 * 4 ^ (d + 1)` is bounded by the segment-length lower bound, `3 * kappaBoundNat` fits inside
each anomaly segment and both adjacent non-anomalous gaps. -/
lemma three_mul_kappaBoundNat_le_of_assump {m n d : ℕ} {A : AnomalyPartition m}
    {μ : Fin A.K → ℝ} {C₁ σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n)
    (hlog1 : 1 ≤ Real.log n) (hlog_tilde : 4 * C₁ ≤ (Real.log n) ^ deltaTilde) (j : Fin A.K)
    (h4 : ((3 * 4 ^ (d + 1) : ℕ) : ℝ) ≤
      (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)) :
    let κ_j := kappaBoundNat C₁ σ₀ (μ j) δ n d
    3 * κ_j ≤ A.stop j - A.start j ∧
      3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) := by
  intro κ_j; have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  let S : ℝ := (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)
  have hS_ge_12 : (12 : ℝ) ≤ S := by
    have : 4 ≤ 4 ^ (d + 1) := by rw [pow_succ']; exact Nat.le_mul_of_pos_right 4 (by positivity)
    have h12 : (12 : ℝ) ≤ ((3 * 4 ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 12 ≤ 3 * 4 ^ (d + 1))
    exact h12.trans h4
  have hx_le : C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ) ≤ S / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hlog_tilde
      (by positivity : 0 ≤ (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ))
    have hS_eq : S = (Real.log n) ^ deltaTilde *
        ((σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)) := by
      dsimp only [S]; rw [show 1 + δ + deltaTilde = (1 + δ) + deltaTilde by ring,
        Real.rpow_add hlog0]; ring
    linarith only [hmul, hS_eq]
  have h3κ_le_S : (3 * κ_j : ℝ) ≤ S := by
    dsimp only [κ_j]; rw [kappaBoundNat_cast_eq, kappaBound_def]
    have hlt := Int.ceil_lt_add_one (C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ))
    rcases max_choice ((⌈C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ)
        ((4 ^ (d + 1) : ℕ) : ℝ) with hmax | hmax
    · rw [hmax]; linarith only [hlt, hx_le, hS_ge_12]
    · rw [hmax]; push_cast at h4 ⊢; exact h4
  have hb : ∀ N : ℕ, S ≤ (N : ℝ) → 3 * κ_j ≤ N := fun N hN ↦
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h3κ_le_S.trans hN)
  exact ⟨hb _ (by rw [Nat.cast_sub (A.lt_of j).le]; exact hseg.hlen j),
    hb _ (by rw [Nat.cast_sub (A.gapStart_le_gapStop j.2.le)]; exact hseg.hgap_left j),
    hb _ (by rw [Nat.cast_sub (A.gapStart_le_gapStop (by omega))]; exact hseg.hgap_right j)⟩

/-- Zero-padding promotion of a degree-`d₁` polynomial on `Fin m` to degree `d₂` (`d₁ ≤ d₂`). -/
lemma exists_poly_of_le {m n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {T : Fin m → ℝ}
    (hT : ∃ β : Fin (d₁ + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (d₁ + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) :
    ∃ β' : Fin (d₂ + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (d₂ + 1), β' j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
  obtain ⟨β, hβ⟩ := hT
  refine ⟨fun j ↦ if h : j.1 < d₁ + 1 then β ⟨j.1, h⟩ else 0, fun l ↦ ?_⟩; rw [hβ l]
  let f : ℕ → ℝ := fun k ↦ (if h : k < d₁ + 1 then β ⟨k, h⟩ else 0) * ((l.1 + 1 : ℝ) / n) ^ k
  have h1 : (∑ j : Fin (d₁ + 1), β j * ((l.1 + 1 : ℝ) / n) ^ (j.1 : ℕ)) =
      ∑ k ∈ Finset.range (d₁ + 1), f k := by
    rw [← Fin.sum_univ_eq_sum_range f (d₁ + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [f]; split_ifs with h <;> [rfl; exact absurd j.2 h]
  rw [h1, Fin.sum_univ_eq_sum_range f (d₂ + 1)]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
    rw [Finset.mem_range] at hk; dsimp only [f]
    have hnot : ¬ k < d₁ + 1 := hk; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

/-- Every `trendDesignMatrix n d *ᵥ β` (`d ≤ d_max`) is a degree-`d_max` polynomial. -/
lemma trendDesignMatrix_mulVec_exists_poly_le {n d d_max : ℕ} (hd : d ≤ d_max)
    (β : Fin (d + 1) → ℝ) :
    ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin n,
      (trendDesignMatrix n d *ᵥ β) l =
        ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) :=
  exists_poly_of_le hd ⟨β, fun l ↦ by
    simp only [Matrix.mulVec, dotProduct, trendDesignMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

/-- Every `diffDesignMatrix n D (d + 1) *ᵥ β` (`d ≤ d_max`) is a degree-`d_max` polynomial. -/
lemma diffDesignMatrix_mulVec_exists_poly_le {n D d d_max : ℕ} (hd : d ≤ d_max)
    (β : Fin (d + 1) → ℝ) :
    ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin (n - D),
      (diffDesignMatrix n D (d + 1) *ᵥ β) l =
        ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) :=
  exists_poly_of_le hd (diffDesignMatrix_mulVec_exists_poly n D (d + 1) β)

/-- When `0 < D` and `0 < n`, any degree-`d` polynomial on `Fin (n - D)` lies in the column space
of `diffDesignMatrix n D (d + 1)`. -/
lemma exists_mulVec_diffDesignMatrix_of_poly {n D d : ℕ} (hD : 0 < D) (hn : 0 < n)
    {T_D : Fin (n - D) → ℝ}
    (hT : ∃ γ : Fin (d + 1) → ℝ, ∀ i : Fin (n - D),
      T_D i = ∑ j : Fin (d + 1), γ j * ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) :
    ∃ β_D : Fin (d + 1) → ℝ, T_D = diffDesignMatrix n D (d + 1) *ᵥ β_D := by
  obtain ⟨γ, hγ⟩ := hT
  have hmem : WithLp.toLp 2 (fun l : (Finset.univ : Finset (Fin (n - D))) ↦ T_D l.1) ∈
      colSpan (diffDesignMatrix n D (d + 1)) Finset.univ := by
    rw [show (fun l : (Finset.univ : Finset (Fin (n - D))) ↦ T_D l.1) = _ from
      funext fun l ↦ hγ l.1]
    exact poly_mem_colSpan_diff n D d hD hn Finset.univ γ
  obtain ⟨β_D, hβ_D⟩ := (mem_colSpan_iff (diffDesignMatrix n D (d + 1)) Finset.univ _).mp hmem
  exact ⟨β_D, funext fun i ↦ congrArg
    (fun v : EuclideanSpace ℝ (Finset.univ : Finset (Fin (n - D))) ↦
      v.ofLp ⟨i, Finset.mem_univ i⟩) hβ_D⟩

private lemma poly_mem_colSpan {m n d_max : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (hX_poly : ∀ (S : Finset (Fin m)) (β : Fin (d_max + 1) → ℝ),
      WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d_max + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈ colSpan X S)
    {f : Fin m → ℝ}
    (hf : ∃ β : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      f l = ∑ j : Fin (d_max + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (S : Finset (Fin m)) : WithLp.toLp 2 (fun l : S ↦ f l.1) ∈ colSpan X S := by
  obtain ⟨β, hβ⟩ := hf
  rw [show (fun l : S ↦ f l.1) = _ from funext fun l ↦ hβ l.1]; exact hX_poly S β

end DegreePromotionAndKappa

/-! ### Telescoping Local Cost Bounds and Local Changepoint Terms -/

section LocalCostTerms

/-- Explicit estimation-cost constant `(√C₁₃ + √C₁₄ + √C₆)²`. -/
noncomputable def costEstConst (C₁₃ C₁₄ C₆ : ℝ) : ℝ :=
  (Real.sqrt C₁₃ + Real.sqrt C₁₄ + Real.sqrt C₆) ^ 2

lemma costEstConst_def (C₁₃ C₁₄ C₆ : ℝ) :
    costEstConst C₁₃ C₁₄ C₆ = (Real.sqrt C₁₃ + Real.sqrt C₁₄ + Real.sqrt C₆) ^ 2 := by rfl

lemma costEstConst_nonneg (C₁₃ C₁₄ C₆ : ℝ) : 0 ≤ costEstConst C₁₃ C₁₄ C₆ := sq_nonneg _

/-- Explicit extra-changepoint cost constant `(1 / 4) * lamColl * C₄²`. -/
noncomputable def costExtraCpConst (lamColl C₄ : ℝ) : ℝ := (1 / 4) * lamColl * C₄ ^ 2

lemma costExtraCpConst_def (lamColl C₄ : ℝ) :
    costExtraCpConst lamColl C₄ = (1 / 4) * lamColl * C₄ ^ 2 := by rfl

lemma costExtraCpConst_pos {lamColl C₄ : ℝ} (hlam : 0 < lamColl) (hC₄ : 0 < C₄) :
    0 < costExtraCpConst lamColl C₄ := by rw [costExtraCpConst_def]; positivity

private lemma localPolyFit_split_le {m : ℕ} {κ : Type*} [Finite κ]
    (X : Matrix (Fin m) κ ℝ) (Y : Fin m → ℝ) {u τ v : ℕ} (huτ : u ≤ τ) (hτv : τ ≤ v) :
    (∑ l : segSet m u τ, (Y l.1 - localPolyFit X (segSet m u τ) Y l) ^ 2) +
      (∑ l : segSet m τ v, (Y l.1 - localPolyFit X (segSet m τ v) Y l) ^ 2) ≤
      ∑ l : segSet m u v, (Y l.1 - localPolyFit X (segSet m u v) Y l) ^ 2 := by
  let _ := Fintype.ofFinite κ; obtain ⟨β, hβ⟩ := exists_beta_localPolyFit X (segSet m u v) Y
  have hsum : (∑ l : segSet m u τ, (Y l.1 - (X *ᵥ β) l.1) ^ 2) +
      (∑ l : segSet m τ v, (Y l.1 - (X *ᵥ β) l.1) ^ 2) =
      ∑ l : segSet m u v, (Y l.1 - localPolyFit X (segSet m u v) Y l) ^ 2 := by
    rw [Finset.sum_coe_sort (segSet m u τ) (fun l ↦ (Y l - (X *ᵥ β) l) ^ 2),
      Finset.sum_coe_sort (segSet m τ v) (fun l ↦ (Y l - (X *ᵥ β) l) ^ 2),
      ← Finset.sum_union (disjoint_segSet m u τ v), ← segSet_union_segSet m huτ hτv,
      ← Finset.sum_coe_sort (segSet m u v) (fun l ↦ (Y l - (X *ᵥ β) l) ^ 2)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hβ l]
  linarith only [localPolyFit_sum_sq_le X (segSet m u τ) Y β,
    localPolyFit_sum_sq_le X (segSet m τ v) Y β, hsum]

private lemma c_mono_of_step {c : ℕ → ℕ} {s : ℕ} (hc : ∀ i ≤ s, c i ≤ c (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s + 1) : c i ≤ c j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hc j (by omega))

private lemma sum_localPolyFit_extra_ge {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {A_sig T W e Y : Fin m → ℝ} {θ σ₀ sigmaHat C₄ C₆ C₁₃ lamColl δ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hC₄_pos : 0 < C₄) (hσ_lo : C₄ * σ₀ ≤ sigmaHat)
    (hC₁₃ : 0 ≤ C₁₃) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ) (hlog1 : 1 ≤ Real.log n)
    (hlogδ : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4) ≤ (Real.log n) ^ δ)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ i j, S = segSet m i j) → noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    (s : ℕ) (c : ℕ → ℕ) (hc : ∀ i ≤ s, c i ≤ c (i + 1))
    (hY : ∀ l ∈ segSet m (c 0) (c (s + 1)), Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m (c 0) (c (s + 1)), A_sig l = θ)
    (hconst : ∀ S ⊆ segSet m (c 0) (c (s + 1)), WithLp.toLp 2 (fun _ : S ↦ θ) ∈ colSpan X S)
    (hT : ∀ S ⊆ segSet m (c 0) (c (s + 1)), WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S) :
    (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
        (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) +
      ((s : ℝ) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) -
      (∑ l : segSet m (c 0) (c (s + 1)),
        (Y l.1 - localPolyFit X (segSet m (c 0) (c (s + 1))) Y l) ^ 2) ≥
      (s : ℝ) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
  induction s with
  | zero => simp [Finset.range_one]
  | succ s ih =>
    have hc_le := hc (s + 1) le_rfl
    have hc0_le := c_mono_of_step hc (Nat.zero_le (s + 1)) (by omega)
    have hsub := segSet_subset_segSet (m := m) (a := c 0) (a' := c 0) le_rfl hc_le
    have h_ih := ih (fun i hi ↦ hc i (by omega)) (fun l hl ↦ hY l (hsub hl))
      (fun l hl ↦ hA l (hsub hl)) (fun S hS ↦ hconst S (hS.trans hsub))
      (fun S hS ↦ hT S (hS.trans hsub))
    have h_step := lemma_costExtraCp X hc0_le hc_le hσ₀ hC₄_pos hσ_lo hC₁₃ hC₆ hlam hδ hlog1 hlogδ
      hY hA hconst hT hW_sum hnoise
    rw [Finset.sum_range_succ _ (s + 1), Nat.cast_succ, costExtraCpConst_def]
    rw [costExtraCpConst_def] at h_ih; linarith only [h_ih, h_step]

/-- Inductive lower bound on local penalized residual sums minus baseline interval cost across
`s` extra changepoints `c 1 ≤ ... ≤ c s` inside `[c 0, c (s + 1))` where `A_sig` is constant. -/
theorem telescoping_cost_lower {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {A_sig T W R e Y : Fin m → ℝ} {θ σ₀ sigmaHat C₄ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hC₄_pos : 0 < C₄) (hσ_lo : C₄ * σ₀ ≤ sigmaHat)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ)
    (hlog1 : 1 ≤ Real.log n)
    (hlogδ : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4) ≤ (Real.log n) ^ δ)
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ i j, S = segSet m i j) → noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    (s : ℕ) (c : ℕ → ℕ) (hc : ∀ i ≤ s, c i ≤ c (i + 1))
    (hY : ∀ l ∈ segSet m (c 0) (c (s + 1)), Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m (c 0) (c (s + 1)), A_sig l = θ)
    (hconst : ∀ S ⊆ segSet m (c 0) (c (s + 1)), WithLp.toLp 2 (fun _ : S ↦ θ) ∈ colSpan X S)
    (hT : ∀ S ⊆ segSet m (c 0) (c (s + 1)), WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S)
    (hR : WithLp.toLp 2 (fun l : segSet m (c 0) (c (s + 1)) ↦ R l.1) ∈
      colSpan X (segSet m (c 0) (c (s + 1)))) :
    (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
        (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) -
      intervalCost (e + R + W) (c 0) (c (s + 1)) +
      ((s : ℝ) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) ≥
      (s : ℝ) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) -
        costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n := by
  have hextra := sum_localPolyFit_extra_ge X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₆ hlam hδ hlog1 hlogδ
    hW_sum hnoise s c hc hY hA hconst hT
  have hred := lemma_costReductionEst X hσ₀ (by linarith only [hlog1]) hC₁₃ hC₁₄ hC₆ hY hA
    (hconst _ Finset.Subset.rfl) (hT _ Finset.Subset.rfl) hR hR_sum hW_sum (hnoise _ ⟨_, _, rfl⟩)
  rw [costEstConst_def]; linarith only [hextra, hred]

private lemma split_once_telescoping_cost_lower {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {A_sig T W R e Y : Fin m → ℝ} {θ σ₀ sigmaHat C₄ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hC₄_pos : 0 < C₄) (hσ_lo : C₄ * σ₀ ≤ sigmaHat)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ)
    (hlog1 : 1 ≤ Real.log n)
    (hlogδ : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4) ≤ (Real.log n) ^ δ)
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ i j, S = segSet m i j) → noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    {r : ℕ} (hr : 1 ≤ r) (d : ℕ → ℕ) (hd : ∀ i ≤ r, d i ≤ d (i + 1))
    (hY : ∀ l ∈ segSet m (d 0) (d (r + 1)), Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m (d 0) (d (r + 1)), A_sig l = θ)
    (hconst : ∀ S ⊆ segSet m (d 0) (d (r + 1)), WithLp.toLp 2 (fun _ : S ↦ θ) ∈ colSpan X S)
    (hT : ∀ S ⊆ segSet m (d 0) (d (r + 1)), WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S)
    (hR : ∀ S ⊆ segSet m (d 0) (d (r + 1)), WithLp.toLp 2 (fun l : S ↦ R l.1) ∈ colSpan X S) :
    (∑ i ∈ Finset.range (r + 1), ∑ l : segSet m (d i) (d (i + 1)),
        (Y l.1 - localPolyFit X (segSet m (d i) (d (i + 1))) Y l) ^ 2) -
      intervalCost (e + R + W) (d 0) (d (r + 1)) +
      (((r : ℝ) - 1) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) ≥
      ((r : ℝ) - 1) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) -
        2 * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n := by
  have hd01 : d 0 ≤ d 1 := hd 0 (by omega)
  have hd1r : d 1 ≤ d (r + 1) := c_mono_of_step hd (by omega) le_rfl
  have hsub0 := segSet_subset_segSet (m := m) (a := d 0) (a' := d 0) le_rfl hd1r
  have hred0 := lemma_costReductionEst X hσ₀ (by linarith only [hlog1]) hC₁₃ hC₁₄ hC₆
    (fun l hl ↦ hY l (hsub0 hl)) (fun l hl ↦ hA l (hsub0 hl))
    (hconst _ hsub0) (hT _ hsub0) (hR _ hsub0) hR_sum hW_sum (hnoise _ ⟨d 0, d 1, rfl⟩)
  let d' : ℕ → ℕ := fun j ↦ d (j + 1)
  have hd'_end : d' (r - 1 + 1) = d (r + 1) := by dsimp [d']; congr 1; omega
  have hsub1 : segSet m (d' 0) (d' (r - 1 + 1)) ⊆ segSet m (d 0) (d (r + 1)) := by
    rw [hd'_end]; exact segSet_subset_segSet hd01 le_rfl
  have htel := telescoping_cost_lower X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ hlog1 hlogδ
    hR_sum hW_sum hnoise (r - 1) d' (fun j hj ↦ hd (j + 1) (by omega))
    (fun l hl ↦ hY l (hsub1 hl)) (fun l hl ↦ hA l (hsub1 hl))
    (fun S hS ↦ hconst S (hS.trans hsub1)) (fun S hS ↦ hT S (hS.trans hsub1)) (hR _ hsub1)
  have hsum_split : (∑ i ∈ Finset.range (r + 1), ∑ l : segSet m (d i) (d (i + 1)),
        (Y l.1 - localPolyFit X (segSet m (d i) (d (i + 1))) Y l) ^ 2) =
      (∑ l : segSet m (d 0) (d 1), (Y l.1 - localPolyFit X (segSet m (d 0) (d 1)) Y l) ^ 2) +
        ∑ j ∈ Finset.range (r - 1 + 1), ∑ l : segSet m (d' j) (d' (j + 1)),
          (Y l.1 - localPolyFit X (segSet m (d' j) (d' (j + 1))) Y l) ^ 2 := by
    rw [show r - 1 + 1 = r by omega, Finset.sum_range_succ' _ r, add_comm]
  rw [hd'_end, show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 by rw [Nat.cast_sub hr, Nat.cast_one]] at htel
  rw [← costEstConst_def] at hred0
  linarith only [hsum_split, hred0, htel, intervalCost_add_of_le (e + R + W) hd01 hd1r]

/-- Local CAPA cost difference term `T_{1,k}` on an interior constant-signal segment
`[c 0, c (s + 1))` containing `s` estimated changepoints. -/
noncomputable def T1kTerm {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (Y e R W : Fin m → ℝ) (s : ℕ) (c : ℕ → ℕ) (lamColl δ sigmaHat : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
      (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) -
    intervalCost (e + R + W) (c 0) (c (s + 1)) +
    ((s : ℝ) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ)

lemma T1kTerm_def {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (Y e R W : Fin m → ℝ) (s : ℕ) (c : ℕ → ℕ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    T1kTerm X Y e R W s c lamColl δ sigmaHat n =
      (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
          (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) -
        intervalCost (e + R + W) (c 0) (c (s + 1)) +
        ((s : ℝ) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) := by rfl

/-- Lemma 17: lower bound for `T1kTerm` on constant-signal segments. -/
theorem lemma_T1k {m n : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    {A_sig T W R e Y : Fin m → ℝ} {θ σ₀ sigmaHat C₄ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hC₄_pos : 0 < C₄) (hσ_lo : C₄ * σ₀ ≤ sigmaHat)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ)
    (hlog1 : 1 ≤ Real.log n)
    (hlogδ₁ : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4) ≤ (Real.log n) ^ δ)
    (hlogδ₂ : 2 * costEstConst C₁₃ C₁₄ C₆ / costExtraCpConst lamColl C₄ ≤ (Real.log n) ^ δ)
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ i j, S = segSet m i j) → noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    (s : ℕ) (c : ℕ → ℕ) (hc : ∀ i ≤ s, c i ≤ c (i + 1))
    (hY : ∀ l ∈ segSet m (c 0) (c (s + 1)), Y l = A_sig l + T l + W l + e l)
    (hA : ∀ l ∈ segSet m (c 0) (c (s + 1)), A_sig l = θ)
    (hconst : ∀ S ⊆ segSet m (c 0) (c (s + 1)), WithLp.toLp 2 (fun _ : S ↦ θ) ∈ colSpan X S)
    (hT : ∀ S ⊆ segSet m (c 0) (c (s + 1)), WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S)
    (hR : WithLp.toLp 2 (fun l : segSet m (c 0) (c (s + 1)) ↦ R l.1) ∈
      colSpan X (segSet m (c 0) (c (s + 1)))) :
    T1kTerm X Y e R W s c lamColl δ sigmaHat n ≥
      if s = 0 then -costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n
      else (1 / 2) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
  have htel := telescoping_cost_lower X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ hlog1 hlogδ₁
    hR_sum hW_sum hnoise s c hc hY hA hconst hT hR
  rw [← T1kTerm_def] at htel; split_ifs with hs0
  · subst hs0; simp at htel; linarith only [htel]
  · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
    have hlog0 : 0 < Real.log n := by linarith only [hlog1]
    have hextra_pos := costExtraCpConst_pos hlam hC₄_pos
    have h1_le : 1 * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) ≤
        (s : ℝ) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by gcongr
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hextra_pos).mp hlogδ₂)
      (mul_nonneg (sq_nonneg σ₀) hlog0.le)
    rw [Real.rpow_add hlog0, Real.rpow_one] at h1_le htel ⊢; linarith only [htel, h1_le, hm]

/-- Local CAPA cost difference term `T_{2,k}` across a changepoint neighborhood
`[c 0, c (s + 1)) = [τ_k - κ_k, τ_k + κ_k)` containing `s` estimated changepoints. -/
noncomputable def T2kTerm {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (Y e R W : Fin m → ℝ) (τ_k s : ℕ) (c : ℕ → ℕ) (lamColl δ sigmaHat : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
      (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) -
    intervalCost (e + R + W) (c 0) τ_k - intervalCost (e + R + W) τ_k (c (s + 1)) +
    (((s : ℝ) - 1) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ)

lemma T2kTerm_def {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (Y e R W : Fin m → ℝ) (τ_k s : ℕ) (c : ℕ → ℕ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    T2kTerm X Y e R W τ_k s c lamColl δ sigmaHat n =
      (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
          (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) -
        intervalCost (e + R + W) (c 0) τ_k - intervalCost (e + R + W) τ_k (c (s + 1)) +
        (((s : ℝ) - 1) / 2) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) := by rfl

/-- Lemma 18: lower bound for `T2kTerm` across a changepoint ball. -/
theorem lemma_T2k {m n d_max : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ] (X : Matrix (Fin m) κ ℝ)
    (hX_const : ∀ (S : Finset (Fin m)) (c : ℝ), WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan X S)
    (hX_poly : ∀ (S : Finset (Fin m)) (β : Fin (d_max + 1) → ℝ),
      WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d_max + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈ colSpan X S)
    (hX_to_poly : ∀ β : κ → ℝ, ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      (X *ᵥ β) l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    {A : AnomalyPartition m} {μ : Fin A.K → ℝ} {T R W e Y : Fin m → ℝ}
    {σ₀ sigmaHat C₁ C₄ C₅ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅)
    (hσ_lo : C₄ * σ₀ ≤ sigmaHat) (hσ_hi : sigmaHat ≤ C₅ * σ₀)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst d_max ≤ C₁) (hlog1 : 1 ≤ Real.log n)
    (hlogδ_extra : 3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4) ≤
      (Real.log n) ^ δ)
    (hlogδ_miss : 2 * (4 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 + 2 * Real.sqrt (C₁₃ * C₁₄) +
      2 * Real.sqrt (C₆ * C₁₄) + C₁₄) ≤ (Real.log n) ^ δ)
    (hlogδ_two : 6 * costEstConst C₁₃ C₁₄ C₆ / costExtraCpConst lamColl C₄ ≤ (Real.log n) ^ δ)
    (hY : ∀ l : Fin m, Y l = A.signal μ l + T l + W l + e l)
    (hT_poly : ∃ β : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (d_max + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hR_poly : ∃ βR : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      R l = ∑ j : Fin (d_max + 1), βR j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ a b, S = segSet m a b) → noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2 * A.K) (hμ_ne : μ ⟨(k - 1) / 2, by omega⟩ ≠ 0)
    (hgap_l : kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n d_max ≤
      A.cpBoundary k - A.cpBoundary (k - 1))
    (hgap_r : kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n d_max ≤
      A.cpBoundary (k + 1) - A.cpBoundary k)
    (s : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = A.cpBoundary k - kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n d_max)
    (hcs : c (s + 1) = A.cpBoundary k + kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n d_max)
    (hc_mono : ∀ i ≤ s, c i ≤ c (i + 1)) :
    T2kTerm X Y e R W (A.cpBoundary k) s c lamColl δ sigmaHat n ≥
      if s = 0 then (1 / 2) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ)
      else if s = 1 then -3 * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n
      else (1 / 2) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
  let τ_k := A.cpBoundary k
  let κ_k := kappaBoundNat C₁ σ₀ (μ ⟨(k - 1) / 2, by omega⟩) δ n d_max
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [↓reduceIte]; rw [T2kTerm_def, Finset.range_one, Finset.sum_singleton, hc0, hcs]
    let S₁₂ := segSet m (τ_k - κ_k) (τ_k + κ_k)
    obtain ⟨β_fit, hβ_fit⟩ := exists_beta_localPolyFit X S₁₂ Y
    have hfit_eq : (∑ l : S₁₂, (Y l.1 - localPolyFit X S₁₂ Y l) ^ 2) =
        intervalCost (Y - X *ᵥ β_fit) (τ_k - κ_k) (τ_k + κ_k) := by
      rw [intervalCost_eq_sum_segSet, ← Finset.sum_coe_sort S₁₂]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Pi.sub_apply, hβ_fit l]
    have hmiss := lemma_costMissingCp hn X hX_poly (T_hat := X *ᵥ β_fit) hσ₀
      (hC₄_pos.le.trans hC₅_ge) ((mul_nonneg hC₄_pos.le hσ₀).trans hσ_lo) hσ_hi hC₆ hC₁₃ hC₁₄
      hlam.le hC₁ hlog1 hlogδ_miss hY hT_poly (hX_to_poly β_fit) hR_poly hR_sum hW_sum hnoise
      hk₁ hk₂ hμ_ne hgap_l hgap_r
    dsimp only at hmiss; rw [hfit_eq, show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num]
    linarith only [hmiss]
  · obtain ⟨βT, hβT⟩ := hT_poly; obtain ⟨βR, hβR⟩ := hR_poly
    have hT_mem : ∀ S : Finset (Fin m), WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S :=
      fun S ↦ by rw [show (fun l : S ↦ T l.1) = _ from funext fun l ↦ hβT l.1]; exact hX_poly S βT
    have hR_mem : ∀ S : Finset (Fin m), WithLp.toLp 2 (fun l : S ↦ R l.1) ∈ colSpan X S :=
      fun S ↦ by rw [show (fun l : S ↦ R l.1) = _ from funext fun l ↦ hβR l.1]; exact hX_poly S βR
    let filt : Finset ℕ := (Finset.range s).filter fun j ↦ c (j + 1) ≤ τ_k
    let s₁ : ℕ := filt.card; let s₂ : ℕ := s - s₁
    have hs₁_le : s₁ ≤ s :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range s)
    have hcs₁_le : c s₁ ≤ τ_k := by
      rcases Nat.eq_zero_or_pos s₁ with hs₁0 | hs₁_pos
      · rw [hs₁0, hc0]; exact Nat.sub_le _ _
      · by_contra hgt; push Not at hgt
        have hsub_f : filt ⊆ Finset.range (s₁ - 1) := fun r hr ↦ by
          obtain ⟨hr_lt, hr_le⟩ := Finset.mem_filter.mp hr; rw [Finset.mem_range] at hr_lt ⊢
          by_contra hge; push Not at hge
          have := c_mono_of_step hc_mono (show s₁ ≤ r + 1 by omega) (by omega); omega
        have := (Finset.card_le_card hsub_f).trans_eq (Finset.card_range (s₁ - 1))
        dsimp only [s₁] at hs₁_pos this; omega
    have hτ_le_cs₁ : τ_k ≤ c (s₁ + 1) := by
      rcases eq_or_lt_of_le hs₁_le with hs_eq | hs_lt
      · rw [hs_eq, hcs]; exact Nat.le_add_right _ _
      · by_contra hlt; push Not at hlt
        have hsub_f : Finset.range (s₁ + 1) ⊆ filt := fun r hr ↦
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega),
            (c_mono_of_step hc_mono (by rw [Finset.mem_range] at hr; omega) (by omega)).trans
              hlt.le⟩
        have := (Finset.card_range (s₁ + 1)).symm.trans_le (Finset.card_le_card hsub_f)
        dsimp only [s₁] at this; omega
    let c₁ : ℕ → ℕ := fun i ↦ if i ≤ s₁ then c i else τ_k
    let c₂ : ℕ → ℕ := fun i ↦ if i = 0 then τ_k else c (s₁ + i)
    have hc₁_0 : c₁ 0 = τ_k - κ_k := hc0
    have hc₁_end : c₁ (s₁ + 1) = τ_k := by simp [c₁]
    have hc₁_mono : ∀ i ≤ s₁, c₁ i ≤ c₁ (i + 1) := fun i hi ↦ by
      dsimp only [c₁]; rcases eq_or_lt_of_le hi with rfl | hlt
      · simp [hcs₁_le]
      · simp [hi, show i + 1 ≤ s₁ by omega, hc_mono i (by omega)]
    have hc₂_0 : c₂ 0 = τ_k := by simp [c₂]
    have hc₂_end : c₂ (s₂ + 1) = τ_k + κ_k := by
      dsimp [c₂, τ_k, κ_k]; rw [show s₁ + (s₂ + 1) = s + 1 by omega, hcs]
    have hc₂_mono : ∀ i ≤ s₂, c₂ i ≤ c₂ (i + 1) := fun i hi ↦ by
      dsimp only [c₂]; rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp [hτ_le_cs₁]
      · simp [hi_pos.ne', show s₁ + (i + 1) = s₁ + i + 1 by omega, hc_mono (s₁ + i) (by omega)]
    have hsum_ge : (∑ i ∈ Finset.range (s + 1), ∑ l : segSet m (c i) (c (i + 1)),
            (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) ≥
        (∑ i ∈ Finset.range (s₁ + 1), ∑ l : segSet m (c₁ i) (c₁ (i + 1)),
            (Y l.1 - localPolyFit X (segSet m (c₁ i) (c₁ (i + 1))) Y l) ^ 2) +
        (∑ i ∈ Finset.range (s₂ + 1), ∑ l : segSet m (c₂ i) (c₂ (i + 1)),
            (Y l.1 - localPolyFit X (segSet m (c₂ i) (c₂ (i + 1))) Y l) ^ 2) := by
      let F (a b : ℕ) : ℝ := ∑ l : segSet m a b, (Y l.1 - localPolyFit X (segSet m a b) Y l) ^ 2
      change (∑ i ∈ Finset.range (s₁ + 1), F (c₁ i) (c₁ (i + 1))) +
          (∑ i ∈ Finset.range (s₂ + 1), F (c₂ i) (c₂ (i + 1))) ≤
        ∑ i ∈ Finset.range (s + 1), F (c i) (c (i + 1))
      have hleft : (∑ i ∈ Finset.range (s₁ + 1), F (c₁ i) (c₁ (i + 1))) =
          (∑ i ∈ Finset.range s₁, F (c i) (c (i + 1))) + F (c s₁) τ_k := by
        rw [Finset.sum_range_succ _ s₁]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi; simp [c₁, show i ≤ s₁ by omega, show i + 1 ≤ s₁ by omega])
          (by simp [c₁])
      have hright : (∑ i ∈ Finset.range (s₂ + 1), F (c₂ i) (c₂ (i + 1))) =
          F τ_k (c (s₁ + 1)) + ∑ j ∈ Finset.range s₂, F (c (s₁ + 1 + j)) (c (s₁ + 1 + j + 1)) := by
        rw [Finset.sum_range_succ' _ s₂, add_comm]
        exact congrArg₂ (· + ·) (by simp [c₂]) (Finset.sum_congr rfl fun j _ ↦ by
          simp [c₂, show s₁ + (j + 1) = s₁ + 1 + j by omega,
            show s₁ + (j + 1 + 1) = s₁ + 1 + j + 1 by omega])
      have hfull : (∑ i ∈ Finset.range (s + 1), F (c i) (c (i + 1))) =
          (∑ i ∈ Finset.range s₁, F (c i) (c (i + 1))) + F (c s₁) (c (s₁ + 1)) +
            ∑ j ∈ Finset.range s₂, F (c (s₁ + 1 + j)) (c (s₁ + 1 + j + 1)) := by
        rw [show s + 1 = (s₁ + 1) + s₂ by omega, Finset.sum_range_add _ (s₁ + 1) s₂,
          Finset.sum_range_succ _ s₁]
      linarith only [hleft, hright, hfull, localPolyFit_split_le X Y hcs₁_le hτ_le_cs₁]
    have hsig₁ : ∀ l ∈ segSet m (τ_k - κ_k) τ_k, A.signal μ l = A.cpValue μ (k - 1) := by
      have hle := A.cpBoundary_le_succ (by omega : k - 1 ≤ 2 * A.K)
      rw [Nat.sub_add_cancel hk₁] at hle
      exact fun l hl ↦ A.signal_eq_cpValue μ (by omega)
        (segSet_subset_segSet (by dsimp [τ_k, κ_k]; omega) (by rw [Nat.sub_add_cancel hk₁]) hl)
    have hsig₂ : ∀ l ∈ segSet m τ_k (τ_k + κ_k), A.signal μ l = A.cpValue μ k := fun l hl ↦
      A.signal_eq_cpValue μ hk₂ (segSet_subset_segSet le_rfl (by
        have h1 := A.cpBoundary_le_succ hk₂; dsimp only [τ_k, κ_k] at h1 ⊢; omega) hl)
    have hs_cast : (s₁ : ℝ) + (s₂ : ℝ) = (s : ℝ) := by exact_mod_cast Nat.add_sub_of_le hs₁_le
    have hbase : T2kTerm X Y e R W τ_k s c lamColl δ sigmaHat n ≥
        ((s : ℝ) - 1) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) -
          3 * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n := by
      rcases (by omega : 1 ≤ s₁ ∨ 1 ≤ s₂) with hs₁_ge | hs₂_ge
      · have hb1 := split_once_telescoping_cost_lower X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ
          hlog1 hlogδ_extra hR_sum hW_sum hnoise hs₁_ge c₁ hc₁_mono (fun l _ ↦ hY l)
          (by rw [hc₁_0, hc₁_end]; exact hsig₁) (fun S _ ↦ hX_const S _) (fun S _ ↦ hT_mem S)
          (fun S _ ↦ hR_mem S)
        have hb2 := telescoping_cost_lower X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ hlog1
          hlogδ_extra hR_sum hW_sum hnoise s₂ c₂ hc₂_mono (fun l _ ↦ hY l)
          (by rw [hc₂_0, hc₂_end]; exact hsig₂) (fun S _ ↦ hX_const S _) (fun S _ ↦ hT_mem S)
          (hR_mem _)
        rw [hc₁_0, hc₁_end] at hb1; rw [hc₂_0, hc₂_end] at hb2
        rw [T2kTerm_def, hc0, hcs, show A.cpBoundary k - κ_k = τ_k - κ_k from rfl,
          show A.cpBoundary k + κ_k = τ_k + κ_k from rfl, ← hs_cast]
        linarith only [hsum_ge, hb1, hb2]
      · have hb1 := telescoping_cost_lower X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ hlog1
          hlogδ_extra hR_sum hW_sum hnoise s₁ c₁ hc₁_mono (fun l _ ↦ hY l)
          (by rw [hc₁_0, hc₁_end]; exact hsig₁) (fun S _ ↦ hX_const S _) (fun S _ ↦ hT_mem S)
          (hR_mem _)
        have hb2 := split_once_telescoping_cost_lower X hσ₀ hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ
          hlog1 hlogδ_extra hR_sum hW_sum hnoise hs₂_ge c₂ hc₂_mono (fun l _ ↦ hY l)
          (by rw [hc₂_0, hc₂_end]; exact hsig₂) (fun S _ ↦ hX_const S _) (fun S _ ↦ hT_mem S)
          (fun S _ ↦ hR_mem S)
        rw [hc₁_0, hc₁_end] at hb1; rw [hc₂_0, hc₂_end] at hb2
        rw [T2kTerm_def, hc0, hcs, show A.cpBoundary k - κ_k = τ_k - κ_k from rfl,
          show A.cpBoundary k + κ_k = τ_k + κ_k from rfl, ← hs_cast]
        linarith only [hsum_ge, hb1, hb2]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hs_pos.ne']; split_ifs with hs1
    · subst hs1; simp at hbase; linarith only [hbase]
    · have hs2 : (1 : ℝ) ≤ (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
        linarith only [this]
      have hlog0 : 0 < Real.log n := by linarith only [hlog1]
      have hextra_pos := costExtraCpConst_pos hlam hC₄_pos
      have h1_le : 1 * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) ≤
          ((s : ℝ) - 1) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
        gcongr
      have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hextra_pos).mp hlogδ_two)
        (mul_nonneg (sq_nonneg σ₀) hlog0.le)
      rw [Real.rpow_add hlog0, Real.rpow_one] at h1_le hbase ⊢; linarith only [hbase, h1_le, hm]

end LocalCostTerms

/-! ### Exact Changepoint Bucketing and Global CAPA Cost Gap -/

section GlobalCostComparison

private lemma sum_segSet_eq_sum_range {m : ℕ} (f : Fin m → ℝ) (N : ℕ) (b : ℕ → ℕ)
    (hb_mono : ∀ r < N, b r ≤ b (r + 1)) :
    ∑ l ∈ segSet m (b 0) (b N), f l =
      ∑ r ∈ Finset.range N, ∑ l ∈ segSet m (b r) (b (r + 1)), f l := by
  induction N with
  | zero => rw [segSet_empty_of_le m le_rfl]; simp
  | succ N ih =>
    have hb0N : b 0 ≤ b N := match N with
      | 0 => le_rfl
      | k + 1 => c_mono_of_step (s := k) (fun i hi ↦ hb_mono i (by omega)) (Nat.zero_le _) le_rfl
    rw [segSet_union_segSet m hb0N (hb_mono N (Nat.lt_succ_self N)),
      Finset.sum_union (disjoint_segSet m (b 0) (b N) (b (N + 1))),
      ih (fun r hr ↦ hb_mono r (by omega)), Finset.sum_range_succ]

/-- Partition of a full `Fin m` sum into contiguous `segSet` blocks induced by breakpoints `b`. -/
lemma sum_univ_eq_sum_range_segSet {m : ℕ} (f : Fin m → ℝ) (N : ℕ) (b : ℕ → ℕ)
    (hb0 : b 0 = 0) (hbN : b N = m) (hb_mono : ∀ r < N, b r ≤ b (r + 1)) :
    ∑ l : Fin m, f l = ∑ r ∈ Finset.range N, ∑ l ∈ segSet m (b r) (b (r + 1)), f l := by
  rw [show (Finset.univ : Finset (Fin m)) = segSet m (b 0) (b N) by rw [hb0, hbN, segSet_eq_univ]]
  exact sum_segSet_eq_sum_range f N b hb_mono

/-- Formal sequence of interior changepoint boundary indices `B.cpBoundary (r + 1)`. -/
def formalCp {m : ℕ} (B : AnomalyPartition m) (r : Fin (2 * B.K)) : ℕ :=
  B.cpBoundary (r.1 + 1)

lemma formalCp_def {m : ℕ} (B : AnomalyPartition m) (r : Fin (2 * B.K)) :
    formalCp B r = B.cpBoundary (r.1 + 1) := by rfl

lemma formalCp_le_m {m : ℕ} (B : AnomalyPartition m) (r : Fin (2 * B.K)) :
    formalCp B r ≤ m :=
  B.cpBoundary_le_m ((Nat.succ_le_of_lt r.2).trans (Nat.le_succ _))

private lemma formalCp_mono {m : ℕ} (B : AnomalyPartition m) : Monotone (formalCp B) :=
  fun _ _ hr ↦ c_mono_of_step (c := B.cpBoundary) (s := 2 * B.K)
    (fun _ hi ↦ B.cpBoundary_le_succ hi) (Nat.add_le_add_right hr 1) (by omega)

/-- On any interval `(u, v]` containing no interior changepoints `formalCp B r`,
`B.signal ν` is constant. -/
lemma signal_const_of_no_formalCp {m : ℕ} (B : AnomalyPartition m) (ν : Fin B.K → ℝ)
    {u v : ℕ} (hv : v ≤ m)
    (hno : ∀ r : Fin (2 * B.K), ¬ (u < formalCp B r ∧ formalCp B r < v)) :
    ∃ θ : ℝ, ∀ l ∈ segSet m u v, B.signal ν l = θ := by
  let low : Finset (Fin (2 * B.K)) := Finset.univ.filter fun r ↦ formalCp B r ≤ u
  let idx : ℕ := low.card
  have hidx_le : idx ≤ 2 * B.K := (Finset.card_le_univ low).trans_eq (Fintype.card_fin _)
  have hlo : B.cpBoundary idx ≤ u := by
    rcases Nat.eq_zero_or_pos idx with h0 | hpos
    · rw [h0, B.cpBoundary_zero]; exact Nat.zero_le u
    · let r₀ : Fin (2 * B.K) := ⟨idx - 1, by omega⟩
      rw [show B.cpBoundary idx = formalCp B r₀ by dsimp [formalCp, r₀]; congr 1; omega]
      by_contra hgt; push Not at hgt
      have hsub : low.image Fin.val ⊆ Finset.range (idx - 1) := fun x hx ↦ by
        obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.mp hx
        have hr_le := (Finset.mem_filter.mp hr_mem).2; rw [Finset.mem_range]
        by_contra hge; push Not at hge; have := formalCp_mono B (show r₀ ≤ r from hge); omega
      have hcard := (Finset.card_image_of_injective low Fin.val_injective).symm.trans_le
        ((Finset.card_le_card hsub).trans_eq (Finset.card_range (idx - 1)))
      dsimp only [idx] at hpos; omega
  have hhi : v ≤ B.cpBoundary (idx + 1) := by
    rcases eq_or_lt_of_le hidx_le with heq | hlt
    · rw [heq, B.cpBoundary_last]; exact hv
    · let r₁ : Fin (2 * B.K) := ⟨idx, hlt⟩
      have hgt : u < formalCp B r₁ := by
        by_contra hle; push Not at hle
        let emb : Fin (idx + 1) ↪ Fin (2 * B.K) :=
          ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub : Finset.univ.map emb ⊆ low := fun r hr ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (formalCp_mono B (show emb j ≤ r₁ from Nat.le_of_lt_succ j.2)).trans hle⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
        dsimp only [idx] at hcard; omega
      by_contra hlt_v; push Not at hlt_v; exact hno r₁ ⟨hgt, hlt_v⟩
  exact ⟨B.cpValue ν idx, fun l hl ↦
    B.signal_eq_cpValue ν hidx_le (segSet_subset_segSet hlo hhi hl)⟩

private noncomputable def bucketSeq {m : ℕ} (u v : ℕ) (B : AnomalyPartition m)
    (R_set : Finset (Fin (2 * B.K))) : ℕ → ℕ
  | 0 => u
  | i + 1 => if h : i < R_set.card then formalCp B (R_set.orderEmbOfFin rfl ⟨i, h⟩) else v

private lemma bucketSeq_props {m : ℕ} {u v : ℕ} (huv : u ≤ v) (B : AnomalyPartition m)
    (R_set : Finset (Fin (2 * B.K)))
    (hR_in : ∀ r ∈ R_set, u ≤ formalCp B r ∧ formalCp B r ≤ v)
    (hR_open : ∀ r : Fin (2 * B.K), u < formalCp B r → formalCp B r < v → r ∈ R_set) :
    let c := bucketSeq u v B R_set
    c 0 = u ∧ c (R_set.card + 1) = v ∧ (∀ i ≤ R_set.card, c i ≤ c (i + 1)) ∧
      (∀ i ≤ R_set.card, ∀ r : Fin (2 * B.K),
        ¬ (c i < formalCp B r ∧ formalCp B r < c (i + 1))) := by
  intro c; have hc0 : c 0 = u := rfl; have hcs : c (R_set.card + 1) = v := by simp [c, bucketSeq]
  have hc_mono : ∀ i ≤ R_set.card, c i ≤ c (i + 1) := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos R_set.card with hs0 | hs_pos
    · obtain rfl : i = 0 := by omega
      simp [c, bucketSeq, hs0, huv]
    · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · dsimp [c, bucketSeq]; simp only [hs_pos, ↓reduceDIte]
        exact (hR_in _ (R_set.orderEmbOfFin_mem rfl ⟨0, hs_pos⟩)).1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
        dsimp [c, bucketSeq]; rcases eq_or_lt_of_le hi with heq | hlt
        · have hk_lt : k < R_set.card := by omega
          simp only [hk_lt, ↓reduceDIte, show ¬ k + 1 < R_set.card by omega]
          exact (hR_in _ (R_set.orderEmbOfFin_mem rfl ⟨k, hk_lt⟩)).2
        · simp only [show k < R_set.card by omega, ↓reduceDIte, hlt]
          exact formalCp_mono B ((R_set.orderEmbOfFin rfl).monotone (Nat.le_succ k))
  refine ⟨hc0, hcs, hc_mono, fun i hi r ⟨hr_lo, hr_hi⟩ ↦ ?_⟩
  have hu_lt := lt_of_le_of_lt (hc0 ▸ c_mono_of_step hc_mono (Nat.zero_le i) (by omega)) hr_lo
  have hlt_v := lt_of_lt_of_le hr_hi (hcs ▸ c_mono_of_step hc_mono (Nat.succ_le_succ hi) le_rfl)
  obtain ⟨j, hj_eq⟩ : r ∈ Set.range (R_set.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hR_open r hu_lt hlt_v
  have hcj : c (j.1 + 1) = formalCp B r := by dsimp [c, bucketSeq]; simp [j.2, hj_eq]
  rcases le_or_gt (j.1 + 1) i with hji | hij
  · have := c_mono_of_step hc_mono hji (by omega); omega
  · have := c_mono_of_step hc_mono (show i + 1 ≤ j.1 + 1 by omega) (by omega); omega

private lemma bucket_residual_lower {m : ℕ} {κ : Type*} [Finite κ] (X : Matrix (Fin m) κ ℝ)
    (hX_const : ∀ (S : Finset (Fin m)) (c : ℝ), WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan X S)
    (Y T_hat : Fin m → ℝ)
    (hThat_mem : ∀ S : Finset (Fin m), WithLp.toLp 2 (fun l : S ↦ T_hat l.1) ∈ colSpan X S)
    (B : AnomalyPartition m) (ν : Fin B.K → ℝ) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ m)
    (R_set : Finset (Fin (2 * B.K)))
    (hR_in : ∀ r ∈ R_set, u ≤ formalCp B r ∧ formalCp B r ≤ v)
    (hR_open : ∀ r : Fin (2 * B.K), u < formalCp B r → formalCp B r < v → r ∈ R_set) :
    let c := bucketSeq u v B R_set
    (∑ i ∈ Finset.range (R_set.card + 1), ∑ l : segSet m (c i) (c (i + 1)),
        (Y l.1 - localPolyFit X (segSet m (c i) (c (i + 1))) Y l) ^ 2) ≤
      ∑ l ∈ segSet m u v, ((Y - T_hat) l - B.signal ν l) ^ 2 := by
  let _ := Fintype.ofFinite κ; intro c
  obtain ⟨hc0, hcs, hc_mono, hc_no⟩ := bucketSeq_props huv B R_set hR_in hR_open
  rw [show segSet m u v = segSet m (c 0) (c (R_set.card + 1)) by dsimp only [c]; rw [hc0, hcs],
    sum_segSet_eq_sum_range _ (R_set.card + 1) c (fun r hr ↦ hc_mono r (by omega))]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ R_set.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hci_v : c (i + 1) ≤ v := hcs ▸ c_mono_of_step hc_mono (Nat.succ_le_succ hi_le) le_rfl
  obtain ⟨θ, hθ⟩ := signal_const_of_no_formalCp B ν (hci_v.trans hv) (hc_no i hi_le)
  let S := segSet m (c i) (c (i + 1))
  obtain ⟨β, hβ⟩ := (mem_colSpan_iff X S _).mp (Submodule.add_mem _ (hThat_mem S) (hX_const S θ))
  refine (localPolyFit_sum_sq_le X S Y β).trans_eq ?_; rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun l _ ↦ by
    have hpt : (X *ᵥ β) l.1 = T_hat l.1 + θ :=
      (congrArg (fun w : EuclideanSpace ℝ S ↦ w.ofLp l) hβ).symm
    rw [hpt, Pi.sub_apply, hθ l.1 l.2]; ring

private def extKappa {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ 2 * A.K then κ_seg ⟨(k - 1) / 2, by omega⟩ else 0

private lemma extKappa_of_mem {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2 * A.K) :
    extKappa A κ_seg k = κ_seg ⟨(k - 1) / 2, by omega⟩ := by simp [extKappa, hk₁, hk₂]

private def farLeft {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ) (k : ℕ) : ℕ :=
  A.cpBoundary k + extKappa A κ_seg k

private def farRight {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ) (k : ℕ) : ℕ :=
  A.cpBoundary (k + 1) - extKappa A κ_seg (k + 1)

private def nearLeft {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ) (k : ℕ) : ℕ :=
  A.cpBoundary k - extKappa A κ_seg k

private def nearRight {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ) (k : ℕ) : ℕ :=
  A.cpBoundary k + extKappa A κ_seg k

private def farBucket {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ)
    (Ahat : AnomalyPartition m) (k : ℕ) : Finset (Fin (2 * Ahat.K)) :=
  Finset.univ.filter fun r ↦
    farLeft A κ_seg k ≤ formalCp Ahat r ∧ formalCp Ahat r ≤ farRight A κ_seg k

private def nearBucket {m : ℕ} (A : AnomalyPartition m) (κ_seg : Fin A.K → ℕ)
    (Ahat : AnomalyPartition m) (k : ℕ) : Finset (Fin (2 * Ahat.K)) :=
  Finset.univ.filter fun r ↦
    nearLeft A κ_seg k < formalCp Ahat r ∧ formalCp Ahat r < nearRight A κ_seg k

private lemma extKappa_add_le_cpBoundary_diff {m : ℕ} (A : AnomalyPartition m)
    {κ_seg : Fin A.K → ℕ}
    (hκ_len : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.stop j - A.start j)
    (hκ_gap_l : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop j.1 - A.gapStart j.1)
    (hκ_gap_r : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    {k : ℕ} (hk : k ≤ 2 * A.K) :
    extKappa A κ_seg k + extKappa A κ_seg (k + 1) ≤ A.cpBoundary (k + 1) - A.cpBoundary k := by
  rcases Nat.eq_zero_or_pos A.K with hK0 | hKpos
  · obtain rfl : k = 0 := by omega
    simp [extKappa, hK0]
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 := hκ_gap_l ⟨0, hKpos⟩; dsimp only at h0
      rw [show A.cpBoundary 1 - A.cpBoundary 0 = A.gapStop 0 - A.gapStart 0 by
        rw [show (1 : ℕ) = 2 * 0 + 1 by omega, show (0 : ℕ) = 2 * 0 by omega,
          A.cpBoundary_odd, A.cpBoundary_even]]
      dsimp [extKappa]; split_ifs <;> omega
    · rcases eq_or_lt_of_le hk with rfl | hk_lt
      · have hlast := hκ_gap_r ⟨A.K - 1, by omega⟩; dsimp only at hlast
        rw [show A.cpBoundary (2 * A.K + 1) - A.cpBoundary (2 * A.K) =
            A.gapStop (A.K - 1 + 1) - A.gapStart (A.K - 1 + 1) by
          rw [A.cpBoundary_odd, A.cpBoundary_even, Nat.sub_add_cancel hKpos],
          extKappa_of_mem A κ_seg (by omega) le_rfl,
          show extKappa A κ_seg (2 * A.K + 1) = 0 by simp [extKappa],
          show (⟨(2 * A.K - 1) / 2, by omega⟩ : Fin A.K) = ⟨A.K - 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        omega
      · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have hj1 : 1 ≤ j := by omega
          have hj_lt : j < A.K := by omega
          have hl : 3 * κ_seg ⟨j - 1, by omega⟩ ≤ A.gapStop j - A.gapStart j := by
            have := hκ_gap_r ⟨j - 1, by omega⟩; dsimp only at this
            rwa [Nat.sub_add_cancel hj1] at this
          have hr := hκ_gap_l ⟨j, hj_lt⟩; dsimp only at hr
          rw [A.cpBoundary_odd, A.cpBoundary_even,
            extKappa_of_mem A κ_seg (by omega) (by omega),
            extKappa_of_mem A κ_seg (by omega) (by omega),
            show (⟨(2 * j - 1) / 2, by omega⟩ : Fin A.K) = ⟨j - 1, by omega⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨(2 * j + 1 - 1) / 2, by omega⟩ : Fin A.K) = ⟨j, hj_lt⟩ from
              Fin.ext (by dsimp; omega)]
          omega
        · have hj_lt : j < A.K := by omega
          have hlen := hκ_len ⟨j, hj_lt⟩
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, A.cpBoundary_even, A.cpBoundary_odd,
            A.gapStart_succ hj_lt, A.gapStop_lt hj_lt,
            extKappa_of_mem A κ_seg (by omega) (by omega),
            extKappa_of_mem A κ_seg (by omega) (by omega),
            show (⟨(2 * j + 1 - 1) / 2, by omega⟩ : Fin A.K) = ⟨j, hj_lt⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨(2 * (j + 1) - 1) / 2, by omega⟩ : Fin A.K) = ⟨j, hj_lt⟩ from
              Fin.ext (by dsimp; omega)]
          omega

private lemma far_near_endpoints_ordered {m : ℕ} (A : AnomalyPartition m)
    {κ_seg : Fin A.K → ℕ} (hκ_pos : ∀ j : Fin A.K, 0 < κ_seg j)
    (hκ_len : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.stop j - A.start j)
    (hκ_gap_l : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop j.1 - A.gapStart j.1)
    (hκ_gap_r : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1)) :
    farLeft A κ_seg 0 = 0 ∧ farRight A κ_seg (2 * A.K) = m ∧
      (∀ k ≤ 2 * A.K, farLeft A κ_seg k ≤ farRight A κ_seg k ∧ farRight A κ_seg k ≤ m) ∧
      (∀ k, 1 ≤ k → k ≤ 2 * A.K →
        extKappa A κ_seg k ≤ A.cpBoundary k - A.cpBoundary (k - 1) ∧
          extKappa A κ_seg k ≤ A.cpBoundary (k + 1) - A.cpBoundary k ∧
          nearLeft A κ_seg k < A.cpBoundary k ∧ A.cpBoundary k < nearRight A κ_seg k ∧
          nearRight A κ_seg k ≤ m) := by
  have hsum := fun {k} hk ↦ extKappa_add_le_cpBoundary_diff A hκ_len hκ_gap_l hκ_gap_r (k := k) hk
  refine ⟨by simp [farLeft, extKappa], by simp [farRight, extKappa], fun k hk ↦ ?_,
    fun k hk₁ hk₂ ↦ ?_⟩
  · have := A.cpBoundary_le_succ hk; have := hsum hk
    have := A.cpBoundary_le_m (by omega : k + 1 ≤ _); dsimp [farLeft, farRight]; omega
  · have hprev := hsum (by omega : k - 1 ≤ 2 * A.K); rw [Nat.sub_add_cancel hk₁] at hprev
    have hnext := hsum hk₂
    have hpos : 0 < extKappa A κ_seg k := by rw [extKappa_of_mem A κ_seg hk₁ hk₂]; exact hκ_pos _
    have hle_prev := A.cpBoundary_le_succ (by omega : k - 1 ≤ 2 * A.K)
    rw [Nat.sub_add_cancel hk₁] at hle_prev
    have := A.cpBoundary_le_succ hk₂; have := A.cpBoundary_le_m (by omega : k + 1 ≤ _)
    dsimp [nearLeft, nearRight]; omega

private lemma far_near_bucket_card_sum {m : ℕ} (A : AnomalyPartition m)
    {κ_seg : Fin A.K → ℕ} (hκ_pos : ∀ j : Fin A.K, 0 < κ_seg j)
    (hκ_len : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.stop j - A.start j)
    (hκ_gap_l : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop j.1 - A.gapStart j.1)
    (hκ_gap_r : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    (Ahat : AnomalyPartition m) :
    (∑ k ∈ Finset.range (2 * A.K + 1), (farBucket A κ_seg Ahat k).card) +
      (∑ k ∈ Finset.Icc 1 (2 * A.K), (nearBucket A κ_seg Ahat k).card) = 2 * Ahat.K := by
  obtain ⟨hf0, hf_last, hf_ord, hn_ord⟩ :=
    far_near_endpoints_ordered A hκ_pos hκ_len hκ_gap_l hκ_gap_r
  have hpt : ∀ (N : ℕ), N ≤ 2 * A.K → ∀ x : ℕ,
      (∑ k ∈ Finset.range (N + 1),
          if farLeft A κ_seg k ≤ x ∧ x ≤ farRight A κ_seg k then (1 : ℕ) else 0) +
        (∑ k ∈ Finset.Icc 1 N,
          if nearLeft A κ_seg k < x ∧ x < nearRight A κ_seg k then (1 : ℕ) else 0) =
        if x ≤ farRight A κ_seg N then 1 else 0 := by
    intro N hN; induction N with
    | zero => intro x; rw [Finset.range_one, Finset.sum_singleton, hf0]; simp
    | succ N ih =>
      intro x; have h_ih := ih (by omega) x
      obtain ⟨_, _, hlt1, hlt2, _⟩ := hn_ord (N + 1) (by omega) hN
      have hlt_near : farRight A κ_seg N < farLeft A κ_seg (N + 1) := hlt1.trans hlt2
      have hle_far := (hf_ord (N + 1) hN).1
      rw [Finset.sum_range_succ _ (N + 1),
        show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      have hcomb : (if x ≤ farRight A κ_seg N then 1 else 0) +
            (if farRight A κ_seg N < x ∧ x < farLeft A κ_seg (N + 1) then 1 else 0) +
            (if farLeft A κ_seg (N + 1) ≤ x ∧ x ≤ farRight A κ_seg (N + 1) then 1 else 0) =
          if x ≤ farRight A κ_seg (N + 1) then 1 else 0 := by split_ifs <;> omega
      change _ + _ + ((if farRight A κ_seg N < x ∧ x < farLeft A κ_seg (N + 1) then 1 else 0) + _)
        = _; omega
  have hsum_r : ∑ r : Fin (2 * Ahat.K),
      ((∑ k ∈ Finset.range (2 * A.K + 1),
          if farLeft A κ_seg k ≤ formalCp Ahat r ∧ formalCp Ahat r ≤ farRight A κ_seg k
          then (1 : ℕ) else 0) +
        (∑ k ∈ Finset.Icc 1 (2 * A.K),
          if nearLeft A κ_seg k < formalCp Ahat r ∧ formalCp Ahat r < nearRight A κ_seg k
          then (1 : ℕ) else 0)) = 2 * Ahat.K := by
    calc _ = ∑ r : Fin (2 * Ahat.K),
          if formalCp Ahat r ≤ farRight A κ_seg (2 * A.K) then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ hpt (2 * A.K) le_rfl (formalCp Ahat r)
      _ = ∑ _r : Fin (2 * Ahat.K), 1 := Finset.sum_congr rfl fun r _ ↦ by
          have hle_m : formalCp Ahat r ≤ m := Ahat.cpBoundary_le_m (by omega)
          rw [hf_last, ite_eq_left_iff.mpr fun h ↦ absurd hle_m h]
      _ = 2 * Ahat.K := by simp
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 (2 * A.K))] at hsum_r
  simp_rw [farBucket, nearBucket, Finset.card_filter]; exact hsum_r

private lemma sum_univ_eq_far_add_near {m : ℕ} (A : AnomalyPartition m)
    {κ_seg : Fin A.K → ℕ} (hκ_pos : ∀ j : Fin A.K, 0 < κ_seg j)
    (hκ_len : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.stop j - A.start j)
    (hκ_gap_l : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop j.1 - A.gapStart j.1)
    (hκ_gap_r : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    (f : Fin m → ℝ) :
    ∑ l : Fin m, f l =
      (∑ k ∈ Finset.range (2 * A.K + 1),
        ∑ l ∈ segSet m (farLeft A κ_seg k) (farRight A κ_seg k), f l) +
      (∑ k ∈ Finset.Icc 1 (2 * A.K),
        ∑ l ∈ segSet m (nearLeft A κ_seg k) (nearRight A κ_seg k), f l) := by
  obtain ⟨hf0, hf_last, hf_ord, hn_ord⟩ :=
    far_near_endpoints_ordered A hκ_pos hκ_len hκ_gap_l hκ_gap_r
  have haux : ∀ N ≤ 2 * A.K,
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ segSet m (farLeft A κ_seg k) (farRight A κ_seg k), f l) +
        (∑ k ∈ Finset.Icc 1 N, ∑ l ∈ segSet m (nearLeft A κ_seg k) (nearRight A κ_seg k), f l) =
        ∑ l ∈ segSet m 0 (farRight A κ_seg N), f l := by
    intro N hN; induction N with
    | zero => simp [Finset.range_one, hf0]
    | succ N ih =>
      obtain ⟨_, _, hlt1, hlt2, _⟩ := hn_ord (N + 1) (by omega) hN
      have hle_near : farRight A κ_seg N ≤ farLeft A κ_seg (N + 1) := (hlt1.trans hlt2).le
      have hle_far := (hf_ord (N + 1) hN).1
      rw [Finset.sum_range_succ _ (N + 1),
        show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      have h1 : ∑ l ∈ segSet m 0 (farRight A κ_seg (N + 1)), f l =
          (∑ l ∈ segSet m 0 (farLeft A κ_seg (N + 1)), f l) +
            ∑ l ∈ segSet m (farLeft A κ_seg (N + 1)) (farRight A κ_seg (N + 1)), f l := by
        rw [segSet_union_segSet m (Nat.zero_le _) hle_far,
          Finset.sum_union (disjoint_segSet m 0 _ _)]
      have h2 : ∑ l ∈ segSet m 0 (farLeft A κ_seg (N + 1)), f l =
          (∑ l ∈ segSet m 0 (farRight A κ_seg N), f l) +
            ∑ l ∈ segSet m (nearLeft A κ_seg (N + 1)) (nearRight A κ_seg (N + 1)), f l := by
        rw [segSet_union_segSet m (Nat.zero_le _) hle_near,
          Finset.sum_union (disjoint_segSet m 0 _ _)]; rfl
      linarith only [ih (by omega), h1, h2]
  rw [show (Finset.univ : Finset (Fin m)) = segSet m 0 (farRight A κ_seg (2 * A.K)) by
    rw [hf_last, segSet_eq_univ]]
  exact (haux (2 * A.K) le_rfl).symm

private lemma mem_goodAnomalySet_of_unit_buckets {m : ℕ} (A : AnomalyPartition m)
    {κ_seg : Fin A.K → ℕ} {κ : Fin A.K → ℝ}
    (hκ_cast : ∀ j : Fin A.K, (κ_seg j : ℝ) = κ j) (hκ_pos : ∀ j : Fin A.K, 0 < κ_seg j)
    (hκ_len : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.stop j - A.start j)
    (hκ_gap_l : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop j.1 - A.gapStart j.1)
    (hκ_gap_r : ∀ j : Fin A.K, 3 * κ_seg j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    (Ahat : AnomalyPartition m)
    (hfar0 : ∀ k ∈ Finset.range (2 * A.K + 1), (farBucket A κ_seg Ahat k).card = 0)
    (hnear1 : ∀ k ∈ Finset.Icc 1 (2 * A.K), (nearBucket A κ_seg Ahat k).card = 1) :
    Ahat ∈ goodAnomalySet A κ := by
  obtain ⟨_, _, hf_ord, hn_ord⟩ := far_near_endpoints_ordered A hκ_pos hκ_len hκ_gap_l hκ_gap_r
  have hsum := far_near_bucket_card_sum A hκ_pos hκ_len hκ_gap_l hκ_gap_r Ahat
  rw [Finset.sum_eq_zero hfar0, zero_add, Finset.sum_congr rfl hnear1, Finset.sum_const,
    Nat.card_Icc, show 2 * A.K + 1 - 1 = 2 * A.K by omega, smul_eq_mul, mul_one] at hsum
  have hK : Ahat.K = A.K := by omega
  have hex : ∀ i : Fin (2 * A.K), ∃ r : Fin (2 * Ahat.K),
      r ∈ nearBucket A κ_seg Ahat (i.1 + 1) := fun i ↦ by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp
      (hnear1 (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact ⟨r, hr ▸ Finset.mem_singleton_self r⟩
  choose g hg using hex
  let g' : Fin (2 * A.K) → Fin (2 * A.K) := fun i ↦ (g i).cast (by rw [hK])
  have hg'_strict : StrictMono g' := fun i₁ i₂ hi ↦ by
    have h1 := (Finset.mem_filter.mp (hg i₁)).2.2; have h2 := (Finset.mem_filter.mp (hg i₂)).2.1
    have hstep : ∀ k ≤ 2 * A.K, farLeft A κ_seg k ≤ farLeft A κ_seg (k + 1) := fun k hk ↦ by
      have := (hf_ord k hk).1; have := A.cpBoundary_le_succ hk
      dsimp [farLeft, farRight] at *; omega
    have hmid : nearRight A κ_seg (i₁.1 + 1) ≤ nearLeft A κ_seg (i₂.1 + 1) :=
      (c_mono_of_step (s := 2 * A.K) hstep (by omega) (by omega)).trans (hf_ord i₂.1 (by omega)).1
    by_contra hnot; push Not at hnot; have := formalCp_mono Ahat (show g i₂ ≤ g i₁ from hnot); omega
  have hg_val : ∀ i : Fin (2 * A.K), (g i).1 = i.1 := by
    have hhi : ∀ (d : ℕ) (i : Fin (2 * A.K)), 2 * A.K - 1 - i.1 = d → (g' i).1 ≤ i.1 := by
      intro d; induction d with
      | zero => intro i _; have := i.2; have := (g' i).2; omega
      | succ d ih =>
        intro i _; have hi1 : i.1 + 1 < 2 * A.K := by have := i.2; omega
        have hlt : (g' i).1 < (g' ⟨i.1 + 1, hi1⟩).1 :=
          hg'_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        have hj_le := ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
        dsimp at hlt hj_le; omega
    exact fun i ↦ le_antisymm (hhi _ i rfl) (hg'_strict.id_le i)
  have habs_lt : ∀ {a b κ_n : ℕ}, κ_n ≤ b → b - κ_n < a → a < b + κ_n →
      |(a : ℝ) - (b : ℝ)| < (κ_n : ℝ) := fun {a b κ_n} hle h1 h2 ↦ by
    have h1r : ((b - κ_n : ℕ) : ℝ) < (a : ℝ) := Nat.cast_lt.mpr h1
    have h2r : (a : ℝ) < ((b + κ_n : ℕ) : ℝ) := Nat.cast_lt.mpr h2
    rw [Nat.cast_sub hle] at h1r; rw [Nat.cast_add] at h2r
    exact abs_lt.mpr ⟨by linarith only [h1r], by linarith only [h2r]⟩
  rw [mem_goodAnomalySet_iff]; refine ⟨hK, fun j ↦ ?_⟩
  let j' : Fin Ahat.K := j.cast hK.symm
  have hmem₁ := (Finset.mem_filter.mp (hg ⟨2 * j.1, by omega⟩)).2
  have hmem₂ := (Finset.mem_filter.mp (hg ⟨2 * j.1 + 1, by omega⟩)).2
  rw [show g ⟨2 * j.1, by omega⟩ = ⟨2 * j.1, by omega⟩ from Fin.ext (hg_val _)] at hmem₁
  rw [show g ⟨2 * j.1 + 1, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (hg_val _)] at hmem₂
  have hcp_hat₁ : formalCp Ahat ⟨2 * j.1, by omega⟩ = Ahat.start j' := by
    dsimp [formalCp]; rw [Ahat.cpBoundary_odd, show j.1 = j'.1 from rfl, Ahat.gapStop_lt j'.2]
  have hcp_true₁ : A.cpBoundary (2 * j.1 + 1) = A.start j := by
    rw [A.cpBoundary_odd, A.gapStop_lt j.2]
  have hκ₁ : extKappa A κ_seg (2 * j.1 + 1) = κ_seg j :=
    (extKappa_of_mem A κ_seg (by omega) (by omega)).trans
      (congrArg κ_seg (Fin.ext (by dsimp; omega)))
  have hle_b₁ : κ_seg j ≤ A.start j :=
    (hκ₁ ▸ hcp_true₁ ▸ (hn_ord (2 * j.1 + 1) (by omega) (by omega)).1).trans (Nat.sub_le _ _)
  have hcp_hat₂ : formalCp Ahat ⟨2 * j.1 + 1, by omega⟩ = Ahat.stop j' := by
    dsimp [formalCp]; rw [show 2 * j.1 + 1 + 1 = 2 * (j'.1 + 1) by dsimp [j']; omega,
      Ahat.cpBoundary_even, Ahat.gapStart_succ j'.2]
  have hcp_true₂ : A.cpBoundary (2 * j.1 + 1 + 1) = A.stop j := by
    rw [show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega, A.cpBoundary_even, A.gapStart_succ j.2]
  have hκ₂ : extKappa A κ_seg (2 * j.1 + 1 + 1) = κ_seg j :=
    (extKappa_of_mem A κ_seg (by omega) (by omega)).trans
      (congrArg κ_seg (Fin.ext (by dsimp; omega)))
  have hle_b₂ : κ_seg j ≤ A.stop j :=
    (hκ₂ ▸ hcp_true₂ ▸ (hn_ord (2 * j.1 + 1 + 1) (by omega) (by omega)).1).trans (Nat.sub_le _ _)
  dsimp [nearLeft, nearRight] at hmem₁ hmem₂
  rw [hcp_hat₁, hcp_true₁, hκ₁] at hmem₁; rw [hcp_hat₂, hcp_true₂, hκ₂] at hmem₂; rw [← hκ_cast j]
  exact ⟨habs_lt hle_b₁ hmem₁.1 hmem₁.2, habs_lt hle_b₂ hmem₂.1 hmem₂.2⟩

/-- Explicit log-power threshold ensuring all local and global CAPA cost inequalities hold for
`A.K ≤ K_bound` and degree penalty up to `q_pen`. -/
noncomputable def diffCostsLogDeltaThresh (K_bound q_pen : ℕ)
    (C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ : ℝ) : ℝ :=
  let c_extra := costExtraCpConst lamColl C₄
  let c_est := costEstConst C₁₃ C₁₄ C₆
  let c_min := min (1 / 2) ((1 / 2) * c_extra)
  max (max (3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4))
        (2 * (4 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 + 2 * Real.sqrt (C₁₃ * C₁₄) +
          2 * Real.sqrt (C₆ * C₁₄) + C₁₄)))
    (max (6 * c_est / c_extra)
      (((8 * (K_bound : ℝ) + 1) * c_est + (q_pen : ℝ) * C₅ / σ₀ + 1) / c_min))

lemma diffCostsLogDeltaThresh_def (K_bound q_pen : ℕ)
    (C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ : ℝ) :
    diffCostsLogDeltaThresh K_bound q_pen C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ =
      let c_extra := costExtraCpConst lamColl C₄
      let c_est := costEstConst C₁₃ C₁₄ C₆
      let c_min := min (1 / 2) ((1 / 2) * c_extra)
      max (max (3 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 / (lamColl * C₄ ^ 2 / 4))
            (2 * (4 * (Real.sqrt C₁₃ + Real.sqrt C₆) ^ 2 + 2 * Real.sqrt (C₁₃ * C₁₄) +
              2 * Real.sqrt (C₆ * C₁₄) + C₁₄)))
        (max (6 * c_est / c_extra)
          (((8 * (K_bound : ℝ) + 1) * c_est + (q_pen : ℝ) * C₅ / σ₀ + 1) / c_min)) := by rfl

lemma diffCostsLogDeltaThresh_mono_K {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (q_pen : ℕ)
    {C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ : ℝ} (hlam : 0 < lamColl) (hC₄ : 0 < C₄) :
    diffCostsLogDeltaThresh K₁ q_pen C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ ≤
      diffCostsLogDeltaThresh K₂ q_pen C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ := by
  rw [diffCostsLogDeltaThresh_def, diffCostsLogDeltaThresh_def]
  have hc_pos : 0 < min (1 / 2 : ℝ) ((1 / 2) * costExtraCpConst lamColl C₄) :=
    lt_min (by norm_num) (mul_pos (by norm_num) (costExtraCpConst_pos hlam hC₄))
  have hK_real : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hK
  have hc_est : 0 ≤ costEstConst C₁₃ C₁₄ C₆ := costEstConst_nonneg _ _ _
  exact max_le_max le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (by nlinarith) hc_pos.le))

/-- Lemma 16: whenever `Ahat ∉ goodAnomalySet A κ`, the
penalized CAPA cost at `(Y - T_hat, Ahat, μhat)` strictly exceeds that at `(Y - T_tilde, A, μ)` by
more than `q_pen * sigmaHat * log n`. -/
theorem lemma_differenceCosts {m n d_max q_pen : ℕ} (hn : 0 < n) {κ_col : Type*} [Fintype κ_col]
    (X : Matrix (Fin m) κ_col ℝ)
    (hX_const : ∀ (S : Finset (Fin m)) (c : ℝ), WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan X S)
    (hX_poly : ∀ (S : Finset (Fin m)) (β : Fin (d_max + 1) → ℝ),
      WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d_max + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈ colSpan X S)
    (hX_to_poly : ∀ β : κ_col → ℝ, ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      (X *ᵥ β) l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    {A : AnomalyPartition m} {μ : Fin A.K → ℝ} {T T_hat T_tilde W e Y : Fin m → ℝ}
    {σ₀ sigmaHat C₁ C₄ C₅ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 < σ₀) (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅)
    (hσ_lo : C₄ * σ₀ ≤ sigmaHat) (hσ_hi : sigmaHat ≤ C₅ * σ₀)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst d_max ≤ C₁) (hlog1 : 1 ≤ Real.log n)
    (hlogδ : diffCostsLogDeltaThresh A.K q_pen C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ ≤ (Real.log n) ^ δ)
    (hY : ∀ l : Fin m, Y l = A.signal μ l + T l + W l + e l)
    (hT_poly : ∃ β : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (d_max + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hThat_poly : ∃ βhat : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T_hat l = ∑ j : Fin (d_max + 1), βhat j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hTtilde_poly : ∃ βtilde : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T_tilde l = ∑ j : Fin (d_max + 1), βtilde j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hTtilde_err : ∑ l : Fin m, (T_tilde l - T l) ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ a b, S = segSet m a b) → noiseProjQuad X S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    (hμ_ne : ∀ j : Fin A.K, μ j ≠ 0)
    (hκ_gaps : ∀ j : Fin A.K,
      let κ_j := kappaBoundNat C₁ σ₀ (μ j) δ n d_max
      3 * κ_j ≤ A.stop j - A.start j ∧
        3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
        3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    {Ahat : AnomalyPartition m} (μhat : Fin Ahat.K → ℝ)
    (hnotB : Ahat ∉ goodAnomalySet A (fun j ↦ kappaBound C₁ σ₀ (μ j) δ n d_max)) :
    (q_pen : ℝ) * sigmaHat * Real.log n <
      capaCost (Y - T_hat) Ahat μhat lamColl δ sigmaHat n -
        capaCost (Y - T_tilde) A μ lamColl δ sigmaHat n := by
  let κ_seg : Fin A.K → ℕ := fun j ↦ kappaBoundNat C₁ σ₀ (μ j) δ n d_max
  have hκ_pos : ∀ j : Fin A.K, 0 < κ_seg j := fun j ↦
    lt_of_lt_of_le (by positivity) (four_pow_le_kappaBoundNat C₁ σ₀ (μ j) δ n d_max)
  have hκ_len : ∀ j, 3 * κ_seg j ≤ A.stop j - A.start j := fun j ↦ (hκ_gaps j).1
  have hκ_gl : ∀ j, 3 * κ_seg j ≤ A.gapStop j.1 - A.gapStart j.1 := fun j ↦ (hκ_gaps j).2.1
  have hκ_gr : ∀ j, 3 * κ_seg j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) :=
    fun j ↦ (hκ_gaps j).2.2
  obtain ⟨_, _, hf_ord, hn_ord⟩ := far_near_endpoints_ordered A hκ_pos hκ_len hκ_gl hκ_gr
  rw [diffCostsLogDeltaThresh_def] at hlogδ
  have hlogδ_extra := ((le_max_left _ _).trans (le_max_left _ _)).trans hlogδ
  have hlogδ_miss := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogδ
  have hlogδ_six := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogδ
  have hlogδ_two : 2 * costEstConst C₁₃ C₁₄ C₆ / costExtraCpConst lamColl C₄ ≤ (Real.log n) ^ δ :=
    (div_le_div_of_nonneg_right (by linarith [costEstConst_nonneg C₁₃ C₁₄ C₆])
      (costExtraCpConst_pos hlam hC₄_pos).le).trans hlogδ_six
  let c_min : ℝ := min (1 / 2) ((1 / 2) * costExtraCpConst lamColl C₄)
  have hc_min_pos : 0 < c_min :=
    lt_min (by norm_num) (mul_pos (by norm_num) (costExtraCpConst_pos hlam hC₄_pos))
  have hlogδ_glob := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogδ
  let R : Fin m → ℝ := T - T_tilde
  have hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n :=
    (Finset.sum_congr rfl fun l _ ↦ by dsimp [R]; ring).trans_le hTtilde_err
  rcases hT_poly with ⟨βT, hβT⟩; rcases hThat_poly with ⟨βhat, hβhat⟩
  rcases hTtilde_poly with ⟨βtilde, hβtilde⟩
  have hR_poly : ∃ βR : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      R l = ∑ j : Fin (d_max + 1), βR j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) :=
    ⟨fun j ↦ βT j - βtilde j, fun l ↦ by
      simp only [R, Pi.sub_apply, hβT l, hβtilde l, ← Finset.sum_sub_distrib, sub_mul]⟩
  have hT_mem : ∀ S : Finset (Fin m), WithLp.toLp 2 (fun l : S ↦ T l.1) ∈ colSpan X S :=
    fun S ↦ by rw [show (fun l : S ↦ T l.1) = _ from funext fun l ↦ hβT l.1]; exact hX_poly S βT
  have hThat_mem : ∀ S : Finset (Fin m), WithLp.toLp 2 (fun l : S ↦ T_hat l.1) ∈ colSpan X S :=
    fun S ↦ by
      rw [show (fun l : S ↦ T_hat l.1) = _ from funext fun l ↦ hβhat l.1]; exact hX_poly S βhat
  have hR_mem : ∀ S : Finset (Fin m), WithLp.toLp 2 (fun l : S ↦ R l.1) ∈ colSpan X S :=
    fun S ↦ by obtain ⟨βR, hβR⟩ := hR_poly; rw [show (fun l : S ↦ R l.1) = _ from
      funext fun l ↦ hβR l.1]; exact hX_poly S βR
  have htrue_data : ∑ l : Fin m, ((Y - T_tilde) l - A.signal μ l) ^ 2 =
      (∑ k ∈ Finset.range (2 * A.K + 1),
        intervalCost (e + R + W) (farLeft A κ_seg k) (farRight A κ_seg k)) +
      (∑ k ∈ Finset.Icc 1 (2 * A.K),
        (intervalCost (e + R + W) (nearLeft A κ_seg k) (A.cpBoundary k) +
          intervalCost (e + R + W) (A.cpBoundary k) (nearRight A κ_seg k))) := by
    rw [sum_univ_eq_far_add_near A hκ_pos hκ_len hκ_gl hκ_gr]
    have hpt : ∀ l : Fin m, ((Y - T_tilde) l - A.signal μ l) ^ 2 = (e + R + W) l ^ 2 := fun l ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, R, hY l]; ring
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [intervalCost_eq_sum_segSet]; exact Finset.sum_congr rfl fun l _ ↦ hpt l
    · obtain ⟨_, _, hnl, hnr, _⟩ := hn_ord k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      rw [segSet_union_segSet m hnl.le hnr.le, Finset.sum_union (disjoint_segSet m _ _ _),
        intervalCost_eq_sum_segSet, intervalCost_eq_sum_segSet]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ hpt l)
        (Finset.sum_congr rfl fun l _ ↦ hpt l)
  let c_far (k : ℕ) := bucketSeq (farLeft A κ_seg k) (farRight A κ_seg k) Ahat
    (farBucket A κ_seg Ahat k)
  let c_near (k : ℕ) := bucketSeq (nearLeft A κ_seg k) (nearRight A κ_seg k) Ahat
    (nearBucket A κ_seg Ahat k)
  let fT1 (k : ℕ) : ℝ :=
    T1kTerm X Y e R W (farBucket A κ_seg Ahat k).card (c_far k) lamColl δ sigmaHat n
  let fT2 (k : ℕ) : ℝ :=
    T2kTerm X Y e R W (A.cpBoundary k) (nearBucket A κ_seg Ahat k).card (c_near k)
      lamColl δ sigmaHat n
  have hcost_ge : capaCost (Y - T_hat) Ahat μhat lamColl δ sigmaHat n -
        capaCost (Y - T_tilde) A μ lamColl δ sigmaHat n ≥
      (∑ k ∈ Finset.range (2 * A.K + 1), fT1 k) + (∑ k ∈ Finset.Icc 1 (2 * A.K), fT2 k) := by
    have hhat_data := sum_univ_eq_far_add_near A hκ_pos hκ_len hκ_gl hκ_gr
      (fun l ↦ ((Y - T_hat) l - Ahat.signal μhat l) ^ 2)
    have hcard_real : (∑ k ∈ Finset.range (2 * A.K + 1), ((farBucket A κ_seg Ahat k).card : ℝ)) +
        (∑ k ∈ Finset.Icc 1 (2 * A.K), ((nearBucket A κ_seg Ahat k).card : ℝ)) =
        2 * (Ahat.K : ℝ) := by
      exact_mod_cast far_near_bucket_card_sum A hκ_pos hκ_len hκ_gl hκ_gr Ahat
    have hIcc_ones : ∑ _k ∈ Finset.Icc 1 (2 * A.K), (1 : ℝ) = 2 * (A.K : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, show 2 * A.K + 1 - 1 = 2 * A.K by omega, nsmul_eq_mul,
        mul_one, Nat.cast_mul, Nat.cast_ofNat]
    have hpen_id : ((Ahat.K : ℝ) - (A.K : ℝ)) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) =
        (∑ k ∈ Finset.range (2 * A.K + 1),
          (((farBucket A κ_seg Ahat k).card : ℝ) / 2) * lamColl * sigmaHat ^ 2 *
            (Real.log n) ^ (1 + δ)) +
        (∑ k ∈ Finset.Icc 1 (2 * A.K),
          ((((nearBucket A κ_seg Ahat k).card : ℝ) - 1) / 2) * lamColl * sigmaHat ^ 2 *
            (Real.log n) ^ (1 + δ)) := by
      simp_rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, hIcc_ones]
      have hhalf : ((∑ k ∈ Finset.range (2 * A.K + 1), ((farBucket A κ_seg Ahat k).card : ℝ)) / 2 +
          ((∑ k ∈ Finset.Icc 1 (2 * A.K), ((nearBucket A κ_seg Ahat k).card : ℝ)) -
            2 * (A.K : ℝ)) / 2) = (Ahat.K : ℝ) - (A.K : ℝ) := by linarith only [hcard_real]
      rw [← add_mul, ← add_mul, ← add_mul, hhalf]
    have hsum_T1 : (∑ k ∈ Finset.range (2 * A.K + 1), fT1 k) ≤
        (∑ k ∈ Finset.range (2 * A.K + 1),
          ∑ l ∈ segSet m (farLeft A κ_seg k) (farRight A κ_seg k),
            ((Y - T_hat) l - Ahat.signal μhat l) ^ 2) -
        (∑ k ∈ Finset.range (2 * A.K + 1),
          intervalCost (e + R + W) (farLeft A κ_seg k) (farRight A κ_seg k)) +
        (∑ k ∈ Finset.range (2 * A.K + 1),
          (((farBucket A κ_seg Ahat k).card : ℝ) / 2) * lamColl * sigmaHat ^ 2 *
            (Real.log n) ^ (1 + δ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hle, hm⟩ := hf_ord k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hres := bucket_residual_lower X hX_const Y T_hat hThat_mem Ahat μhat hle hm
        (farBucket A κ_seg Ahat k) (fun _ hr ↦ (Finset.mem_filter.mp hr).2)
        (fun _ h1 h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le, h2.le⟩)
      obtain ⟨hc0, hcs, _, _⟩ := bucketSeq_props hle Ahat (farBucket A κ_seg Ahat k)
        (fun _ hr ↦ (Finset.mem_filter.mp hr).2)
        (fun _ h1 h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le, h2.le⟩)
      dsimp only [fT1, c_far] at *; rw [T1kTerm_def, hc0, hcs]; linarith only [hres]
    have hsum_T2 : (∑ k ∈ Finset.Icc 1 (2 * A.K), fT2 k) ≤
        (∑ k ∈ Finset.Icc 1 (2 * A.K),
          ∑ l ∈ segSet m (nearLeft A κ_seg k) (nearRight A κ_seg k),
            ((Y - T_hat) l - Ahat.signal μhat l) ^ 2) -
        (∑ k ∈ Finset.Icc 1 (2 * A.K),
          (intervalCost (e + R + W) (nearLeft A κ_seg k) (A.cpBoundary k) +
            intervalCost (e + R + W) (A.cpBoundary k) (nearRight A κ_seg k))) +
        (∑ k ∈ Finset.Icc 1 (2 * A.K),
          ((((nearBucket A κ_seg Ahat k).card : ℝ) - 1) / 2) * lamColl * sigmaHat ^ 2 *
            (Real.log n) ^ (1 + δ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨_, _, h1, h2, hm⟩ := hn_ord k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      have hres := bucket_residual_lower X hX_const Y T_hat hThat_mem Ahat μhat (h1.trans h2).le hm
        (nearBucket A κ_seg Ahat k)
        (fun _ hr ↦ ⟨(Finset.mem_filter.mp hr).2.1.le, (Finset.mem_filter.mp hr).2.2.le⟩)
        (fun _ hlo hhi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩)
      obtain ⟨hc0, hcs, _, _⟩ := bucketSeq_props (h1.trans h2).le Ahat (nearBucket A κ_seg Ahat k)
        (fun _ hr ↦ ⟨(Finset.mem_filter.mp hr).2.1.le, (Finset.mem_filter.mp hr).2.2.le⟩)
        (fun _ hlo hhi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩)
      dsimp only [fT2, c_near] at *; rw [T2kTerm_def, hc0, hcs]; linarith only [hres]
    rw [capaCost_def, capaCost_def, hhat_data, htrue_data]
    linarith only [hsum_T1, hsum_T2, hpen_id]
  have hT1_bound : ∀ k ∈ Finset.range (2 * A.K + 1), fT1 k ≥
      if (farBucket A κ_seg Ahat k).card = 0 then -costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n
      else (1 / 2) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := fun k hk ↦ by
    have hk_le : k ≤ 2 * A.K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨hc0, hcs, hc_mono, _⟩ := bucketSeq_props (hf_ord k hk_le).1 Ahat
      (farBucket A κ_seg Ahat k) (fun _ hr ↦ (Finset.mem_filter.mp hr).2)
      (fun _ h1 h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le, h2.le⟩)
    have hsub : segSet m (c_far k 0) (c_far k ((farBucket A κ_seg Ahat k).card + 1)) ⊆
        segSet m (A.cpBoundary k) (A.cpBoundary (k + 1)) := by
      dsimp only [c_far]; rw [hc0, hcs]
      exact segSet_subset_segSet (Nat.le_add_right _ _) (Nat.sub_le _ _)
    exact lemma_T1k X hσ₀.le hC₄_pos hσ_lo hC₁₃ hC₁₄ hC₆ hlam hδ hlog1 hlogδ_extra hlogδ_two
      hR_sum hW_sum hnoise _ (c_far k) hc_mono (fun l _ ↦ hY l)
      (fun l hl ↦ A.signal_eq_cpValue μ hk_le (hsub hl))
      (fun S _ ↦ hX_const S _) (fun S _ ↦ hT_mem S) (hR_mem _)
  have hT2_bound : ∀ k ∈ Finset.Icc 1 (2 * A.K), fT2 k ≥
      if (nearBucket A κ_seg Ahat k).card = 0 then (1 / 2) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ)
      else if (nearBucket A κ_seg Ahat k).card = 1 then
        -3 * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n
      else (1 / 2) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := fun k hk ↦ by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hgl, hgr, h1, h2, _⟩ := hn_ord k hk₁ hk₂
    obtain ⟨hc0, hcs, hc_mono, _⟩ := bucketSeq_props (h1.trans h2).le Ahat
      (nearBucket A κ_seg Ahat k)
      (fun _ hr ↦ ⟨(Finset.mem_filter.mp hr).2.1.le, (Finset.mem_filter.mp hr).2.2.le⟩)
      (fun _ hlo hhi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩)
    have hκ_eq := extKappa_of_mem A κ_seg hk₁ hk₂; rw [hκ_eq] at hgl hgr
    exact lemma_T2k hn X hX_const hX_poly hX_to_poly hσ₀.le hC₄_pos hC₅_ge hσ_lo hσ_hi
      hC₁₃ hC₁₄ hC₆ hlam hδ hC₁ hlog1 hlogδ_extra hlogδ_miss hlogδ_six hY ⟨βT, hβT⟩ hR_poly
      hR_sum hW_sum hnoise hk₁ hk₂ (hμ_ne _) hgl hgr _ (c_near k)
      (by dsimp only [c_near]; rw [hc0]; dsimp [nearLeft]; rw [hκ_eq])
      (by dsimp only [c_near]; rw [hcs]; dsimp [nearRight]; rw [hκ_eq]) hc_mono
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hSL_pos : 0 < σ₀ ^ 2 * Real.log n := mul_pos (sq_pos_of_pos hσ₀) hlog0
  have hrpow_pos : 0 < (Real.log n) ^ (1 + δ) := Real.rpow_pos_of_pos hlog0 _
  have hc_est_nn : 0 ≤ costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n :=
    mul_nonneg (mul_nonneg (costEstConst_nonneg _ _ _) (sq_nonneg σ₀)) hlog0.le
  have hex_nn : 0 ≤ (1 / 2) * costExtraCpConst lamColl C₄ * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) := by
    have := costExtraCpConst_pos hlam hC₄_pos; positivity
  have hT1_floor : ∀ k ∈ Finset.range (2 * A.K + 1),
      -costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤ fT1 k := fun k hk ↦ by
    have hb := hT1_bound k hk; split_ifs at hb
    · exact hb
    · linarith only [hb, hex_nn, hc_est_nn]
  have hT2_floor : ∀ k ∈ Finset.Icc 1 (2 * A.K),
      -3 * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤ fT2 k := fun k hk ↦ by
    have hb := hT2_bound k hk; split_ifs at hb
    · linarith only [hb, show 0 ≤ (1 / 2) * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) by positivity,
        hc_est_nn]
    · exact hb
    · linarith only [hb, hex_nn, hc_est_nn]
  have hdev : (∃ k ∈ Finset.range (2 * A.K + 1), (farBucket A κ_seg Ahat k).card ≠ 0) ∨
      (∃ k ∈ Finset.Icc 1 (2 * A.K), (nearBucket A κ_seg Ahat k).card ≠ 1) := by
    by_contra h_all; push Not at h_all
    exact hnotB (mem_goodAnomalySet_of_unit_buckets A
      (fun j ↦ kappaBoundNat_cast_eq C₁ σ₀ (μ j) δ n d_max)
      hκ_pos hκ_len hκ_gl hκ_gr Ahat h_all.1 h_all.2)
  have hsum_lower : c_min * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) -
        (8 * (A.K : ℝ) + 1) * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤
      (∑ k ∈ Finset.range (2 * A.K + 1), fT1 k) + ∑ k ∈ Finset.Icc 1 (2 * A.K), fT2 k := by
    have hsum_T1_all : -(2 * (A.K : ℝ) + 1) * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤
        ∑ k ∈ Finset.range (2 * A.K + 1), fT1 k :=
      le_trans (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl)
        (Finset.sum_le_sum hT1_floor)
    have hsum_T2_all : -(6 * (A.K : ℝ)) * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤
        ∑ k ∈ Finset.Icc 1 (2 * A.K), fT2 k :=
      le_trans (by rw [Finset.sum_const, Nat.card_Icc, show 2 * A.K + 1 - 1 = 2 * A.K by omega,
        nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl) (Finset.sum_le_sum hT2_floor)
    rcases hdev with ⟨k₀, hk₀, hne0⟩ | ⟨k₀, hk₀, hne1⟩
    · rw [← Finset.add_sum_erase _ fT1 hk₀]
      have hk₀_ge : c_min * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) ≤ fT1 k₀ := by
        have hb := hT1_bound k₀ hk₀; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0] at hb
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg σ₀)) hrpow_pos.le).trans hb
      have herase : -(2 * (A.K : ℝ)) * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤
          ∑ k ∈ (Finset.range (2 * A.K + 1)).erase k₀, fT1 k :=
        le_trans (by rw [Finset.sum_const, Finset.card_erase_of_mem hk₀, Finset.card_range,
          Nat.add_sub_cancel, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl)
          (Finset.sum_le_sum fun k hk ↦ hT1_floor k (Finset.mem_of_mem_erase hk))
      linarith only [hk₀_ge, herase, hsum_T2_all, hc_est_nn]
    · rw [← Finset.add_sum_erase (s := Finset.Icc 1 (2 * A.K)) fT2 hk₀]
      have hk₀_ge : c_min * σ₀ ^ 2 * (Real.log n) ^ (1 + δ) ≤ fT2 k₀ := by
        have hb := hT2_bound k₀ hk₀
        rcases Nat.eq_zero_or_pos (nearBucket A κ_seg Ahat k₀).card with h0 | hpos
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hb
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg σ₀)) hrpow_pos.le).trans hb
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
            ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at hb
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg σ₀)) hrpow_pos.le).trans hb
      have hK_pos : 1 ≤ 2 * A.K := (Finset.mem_Icc.mp hk₀).1.trans (Finset.mem_Icc.mp hk₀).2
      have herase : -(6 * (A.K : ℝ)) * costEstConst C₁₃ C₁₄ C₆ * σ₀ ^ 2 * Real.log n ≤
          ∑ k ∈ (Finset.Icc 1 (2 * A.K)).erase k₀, fT2 k := by
        refine le_trans ?_ (Finset.sum_le_sum fun k hk ↦ hT2_floor k (Finset.mem_of_mem_erase hk))
        rw [Finset.sum_const, Finset.card_erase_of_mem hk₀, Nat.card_Icc,
          show 2 * A.K + 1 - 1 = 2 * A.K by omega, nsmul_eq_mul]
        have hle_cast : ((2 * A.K - 1 : ℕ) : ℝ) ≤ 2 * (A.K : ℝ) := by
          rw [Nat.cast_sub hK_pos]; push_cast; linarith
        nlinarith only [hle_cast, hc_est_nn]
      linarith only [hk₀_ge, herase, hsum_T1_all]
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc_min_pos).mp hlogδ_glob) hSL_pos.le
  rw [Real.rpow_add hlog0, Real.rpow_one] at hsum_lower
  have hpen_le : (q_pen : ℝ) * sigmaHat * Real.log n ≤
      ((q_pen : ℝ) * C₅ / σ₀) * (σ₀ ^ 2 * Real.log n) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσ_hi (Nat.cast_nonneg q_pen)) hlog0.le
    have h2 : (q_pen : ℝ) * (C₅ * σ₀) * Real.log n =
        ((q_pen : ℝ) * C₅ / σ₀) * (σ₀ ^ 2 * Real.log n) := by field_simp [hσ₀.ne']
    linarith only [h1, h2]
  linarith only [hcost_ge, hsum_lower, hm, hpen_le, hSL_pos]

end GlobalCostComparison

end Papers.arxiv_2508_21128
