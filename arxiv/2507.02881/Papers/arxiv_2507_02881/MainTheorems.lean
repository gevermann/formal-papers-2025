module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02881.QuadraticContraction
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Main Common Fixed Point Theorems for $C_q$-Commuting Maps

This module formalizes Section 2 of Babu, Negash, and Bogale (`arXiv:2507.02881v1`), proving
existence of a common fixed point for four self-mappings $A, B, S, T$ on a $q$-starshaped subset
$E$ under the generalized Gregús-type quadratic inequality `(2.1.1)`, $C_q$-commutativity,
$q$-affineness, and either reciprocal continuity with norm-compactness or weak continuity and
demiclosedness with weak compactness, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_02881.gregusQuad_commonFixedPt_of_reciprocallyContinuous` and
  `Papers.arxiv_2507_02881.gregusQuad_fixedPoints_nonempty_of_reciprocallyContinuous`:
  Theorem 2.1, existence of a common fixed point under reciprocal continuity and compactness of
  $S(E)$ or $T(E)$.
- `Papers.arxiv_2507_02881.gregusMax_commonFixedPt_of_reciprocallyContinuous`: Corollary 2.2,
  specialization of Theorem 2.1 to the maximum-type Gregús inequality `(2.2.1)`.
- `Papers.arxiv_2507_02881.gregusQuad_commonFixedPt_of_weakCompact` and
  `Papers.arxiv_2507_02881.gregusQuad_fixedPoints_nonempty_of_weakCompact`: Theorem 2.3,
  existence of a common fixed point in a Banach space under weak continuity, demiclosedness at
  $0$, and weak compactness of $S(E)$ or $T(E)$.
- `Papers.arxiv_2507_02881.gregusMax_commonFixedPt_of_weakCompact`: Corollary 2.4,
  specialization of Theorem 2.3 to the maximum-type Gregús inequality `(2.4.1)`.
- `Papers.arxiv_2507_02881.nashine_commonFixedPt_of_weakCompact`: Corollary 2.5 (Nashine, 2007),
  common fixed point theorem for commuting families of Jungck-type contractions on a weakly
  compact $q$-starshaped subset of a Banach space.

## Source correspondence

- `Common_Fixed_Points_of_Cq-Commuting_Maps.tex`
  (`arXiv:2507.02881v1`), Section 2 (Theorem 2.1, Corollary 2.2, Theorem 2.3, Corollary 2.4,
  Corollary 2.5).
-/

public section

namespace Papers.arxiv_2507_02881

open Filter Function Set Topology

section DilationHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma satisfiesQuadraticContraction_dilatedMap
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    SatisfiesQuadraticContraction
      (dilatedMap E q hq A k hk0.le hk1.le)
      (dilatedMap E q hq B k hk0.le hk1.le)
      S T (k ^ 2 * c₁) (k ^ 2 * c₂) (k ^ 2 * c₃) := by
  rcases hineq with ⟨hc₁, hc₂, hc₃, h12, h13, hxy⟩
  have hk_sq_nonneg : 0 ≤ k ^ 2 := sq_nonneg k
  have hk_sq_lt_one : k ^ 2 < 1 := by nlinarith
  refine ⟨mul_nonneg hk_sq_nonneg hc₁, mul_nonneg hk_sq_nonneg hc₂,
    mul_nonneg hk_sq_nonneg hc₃, ?_, ?_, fun x y ↦ ?_⟩
  · calc k ^ 2 * c₁ + 2 * (k ^ 2 * c₂)
        = k ^ 2 * (c₁ + 2 * c₂) := by ring
      _ = k ^ 2 * 1 := by rw [h12]
      _ = k ^ 2 := mul_one _
      _ < 1 := hk_sq_lt_one
  · calc k ^ 2 * c₁ + k ^ 2 * c₃
        = k ^ 2 * (c₁ + c₃) := by ring
      _ = k ^ 2 * 1 := by rw [h13]
      _ = k ^ 2 := mul_one _
      _ < 1 := hk_sq_lt_one
  · let Ak := dilatedMap E q hq A k hk0.le hk1.le
    let Bk := dilatedMap E q hq B k hk0.le hk1.le
    have hdiff : (Ak x).1 - (Bk y).1 = k • ((A x).1 - (B y).1) := by
      dsimp only [Ak, Bk]
      rw [coe_dilatedMap, coe_dilatedMap]
      module
    have hdist_sq : dist (Ak x) (Bk y) ^ 2 = k ^ 2 * ‖(A x).1 - (B y).1‖ ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hk0.le, mul_pow]
    have hscaled : k ^ 2 * ‖(A x).1 - (B y).1‖ ^ 2 ≤
        k ^ 2 * (c₁ * max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2)
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2))
            (‖(S x).1 - (T y).1‖ ^ 2) +
          c₂ * max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) *
                Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) *
                Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) +
          c₃ * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
            Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) :=
      mul_le_mul_of_nonneg_left (hxy x y) hk_sq_nonneg
    have hdSA : Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ≤ dist (S x) (Ak x) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact infDist_segment_le_norm_sub_dilatedMap E q hq A k hk0.le hk1.le (S x).1 x
    have hdTB : Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ≤ dist (T y) (Bk y) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact infDist_segment_le_norm_sub_dilatedMap E q hq B k hk0.le hk1.le (T y).1 y
    have hdSB : Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) ≤ dist (S x) (Bk y) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact infDist_segment_le_norm_sub_dilatedMap E q hq B k hk0.le hk1.le (S x).1 y
    have hdTA : Metric.infDist (T y).1 (segment ℝ q.1 (A x).1) ≤ dist (T y) (Ak x) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact infDist_segment_le_norm_sub_dilatedMap E q hq A k hk0.le hk1.le (T y).1 x
    have hdSA_sq : Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2 ≤ dist (S x) (Ak x) ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hdSA 2
    have hdTB_sq : Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2 ≤ dist (T y) (Bk y) ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hdTB 2
    have hST_sq : ‖(S x).1 - (T y).1‖ ^ 2 = dist (S x) (T y) ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
    have hterm1 :
        k ^ 2 * (c₁ * max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2)
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2))
            (‖(S x).1 - (T y).1‖ ^ 2)) ≤
          (k ^ 2 * c₁) * max (max (dist (S x) (Ak x) ^ 2) (dist (T y) (Bk y) ^ 2))
            (dist (S x) (T y) ^ 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hk_sq_nonneg hc₁)
      rw [hST_sq]
      exact max_le_max (max_le_max hdSA_sq hdTB_sq) le_rfl
    have hterm2 :
        k ^ 2 * (c₂ * max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) *
              Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
            (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) *
              Metric.infDist (T y).1 (segment ℝ q.1 (A x).1))) ≤
          (k ^ 2 * c₂) * max (dist (S x) (Ak x) * dist (S x) (Bk y))
            (dist (T y) (Bk y) * dist (T y) (Ak x)) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hk_sq_nonneg hc₂)
      exact max_le_max
        (mul_le_mul hdSA hdSB Metric.infDist_nonneg dist_nonneg)
        (mul_le_mul hdTB hdTA Metric.infDist_nonneg dist_nonneg)
    have hterm3 :
        k ^ 2 * (c₃ * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
            Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) ≤
          (k ^ 2 * c₃) * dist (S x) (Bk y) * dist (T y) (Ak x) := by
      have hprod :
          Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
              Metric.infDist (T y).1 (segment ℝ q.1 (A x).1) ≤
            dist (S x) (Bk y) * dist (T y) (Ak x) :=
        mul_le_mul hdSB hdTA Metric.infDist_nonneg dist_nonneg
      calc k ^ 2 * (c₃ * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
              Metric.infDist (T y).1 (segment ℝ q.1 (A x).1))
          = (k ^ 2 * c₃) * (Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
              Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) := by ring
        _ ≤ (k ^ 2 * c₃) * (dist (S x) (Bk y) * dist (T y) (Ak x)) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg hk_sq_nonneg hc₃)
        _ = (k ^ 2 * c₃) * dist (S x) (Bk y) * dist (T y) (Ak x) := by ring
    rw [hdist_sq]
    calc k ^ 2 * ‖(A x).1 - (B y).1‖ ^ 2
        ≤ k ^ 2 * (c₁ * max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2)
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2))
            (‖(S x).1 - (T y).1‖ ^ 2) +
          c₂ * max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) *
                Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) *
                Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) +
          c₃ * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
            Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) := hscaled
      _ = k ^ 2 * (c₁ * max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2)
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2))
            (‖(S x).1 - (T y).1‖ ^ 2)) +
          k ^ 2 * (c₂ * max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) *
                Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) *
                Metric.infDist (T y).1 (segment ℝ q.1 (A x).1))) +
          k ^ 2 * (c₃ * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
            Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) := by ring
      _ ≤ (k ^ 2 * c₁) * max (max (dist (S x) (Ak x) ^ 2) (dist (T y) (Bk y) ^ 2))
            (dist (S x) (T y) ^ 2) +
          (k ^ 2 * c₂) * max (dist (S x) (Ak x) * dist (S x) (Bk y))
            (dist (T y) (Bk y) * dist (T y) (Ak x)) +
          (k ^ 2 * c₃) * dist (S x) (Bk y) * dist (T y) (Ak x) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3

private lemma range_dilatedMap_subset
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A T : E → E} (hAT : range A ⊆ range T) (hTq : IsQAffineOn E q T)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    range (dilatedMap E q hq A k hk0 hk1) ⊆ range T := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := hAT ⟨x, rfl⟩
  have hmem : k • u.1 + (1 - k) • q.1 ∈ E := starConvex_comb_mem hq u hk0 hk1
  refine ⟨⟨k • u.1 + (1 - k) • q.1, hmem⟩, Subtype.ext ?_⟩
  rw [hTq.apply_comb u hk0 hk1 hmem, hu, coe_dilatedMap]

private noncomputable def dilationCoeff (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / ((n : ℝ) + 2)

private lemma dilationCoeff_pos (n : ℕ) : 0 < dilationCoeff n := by
  dsimp only [dilationCoeff]
  positivity

private lemma dilationCoeff_lt_one (n : ℕ) : dilationCoeff n < 1 := by
  dsimp only [dilationCoeff]
  rw [div_lt_one (by positivity)]
  linarith

private lemma tendsto_dilationCoeff : Tendsto dilationCoeff atTop (𝓝 1) := by
  have heq : dilationCoeff = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
    ext n
    dsimp only [dilationCoeff]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [heq]
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using tendsto_const_nhds.sub hzero

private lemma exists_dilatedCommonFixedPtSeq
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hcomp : IsComplete (range S) ∨ IsComplete (range T)) :
    ∃ x : ℕ → E, ∀ n : ℕ,
      dilatedMap E q hq A (dilationCoeff n) (dilationCoeff_pos n).le
        (dilationCoeff_lt_one n).le (x n) = x n ∧
      dilatedMap E q hq B (dilationCoeff n) (dilationCoeff_pos n).le
        (dilationCoeff_lt_one n).le (x n) = x n ∧
      S (x n) = x n ∧ T (x n) = x n := by
  have : Nonempty E := ⟨q⟩
  choose x hx using fun n : ℕ ↦
    (kameswari_commonFixedPt
      (range_dilatedMap_subset hq hAT hTq (dilationCoeff_pos n).le (dilationCoeff_lt_one n).le)
      (range_dilatedMap_subset hq hBS hSq (dilationCoeff_pos n).le (dilationCoeff_lt_one n).le)
      (satisfiesQuadraticContraction_dilatedMap hq hineq
        (dilationCoeff_pos n) (dilationCoeff_lt_one n))
      (hcqSA.weaklyCompatible_dilatedMap hSq (dilationCoeff n)
        (dilationCoeff_pos n).le (dilationCoeff_lt_one n).le)
      (hcqTB.weaklyCompatible_dilatedMap hTq (dilationCoeff n)
        (dilationCoeff_pos n).le (dilationCoeff_lt_one n).le)
      (Or.inr (Or.inr hcomp))).exists
  exact ⟨x, hx⟩

private lemma tendsto_of_tendsto_dilatedMap
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E) {A : E → E}
    {x : ℕ → E}
    (hfix : ∀ n : ℕ,
      dilatedMap E q hq A (dilationCoeff n) (dilationCoeff_pos n).le
        (dilationCoeff_lt_one n).le (x n) = x n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : E}
    (hx_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 z)) :
    Tendsto (fun j ↦ A (x (φ j))) atTop (𝓝 z) := by
  have hk_lim : Tendsto (fun j ↦ dilationCoeff (φ j)) atTop (𝓝 1) :=
    tendsto_dilationCoeff.comp hφ.tendsto_atTop
  have hx_val : Tendsto (fun j ↦ (x (φ j)).1) atTop (𝓝 z.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx_lim
  have hformula : ∀ j : ℕ,
      (A (x (φ j))).1 =
        (dilationCoeff (φ j))⁻¹ • ((x (φ j)).1 - (1 - dilationCoeff (φ j)) • q.1) := by
    intro j
    have hhj := congrArg Subtype.val (hfix (φ j))
    rw [coe_dilatedMap] at hhj
    have hk_ne : dilationCoeff (φ j) ≠ 0 := (dilationCoeff_pos (φ j)).ne'
    have hsmul : dilationCoeff (φ j) • (A (x (φ j))).1 =
        (x (φ j)).1 - (1 - dilationCoeff (φ j)) • q.1 := by
      rw [← hhj]
      abel
    rw [← hsmul, inv_smul_smul₀ hk_ne]
  have hlim_val :
      Tendsto (fun j ↦ (dilationCoeff (φ j))⁻¹ • ((x (φ j)).1 - (1 - dilationCoeff (φ j)) • q.1))
        atTop (𝓝 ((1 : ℝ)⁻¹ • (z.1 - (1 - (1 : ℝ)) • q.1))) :=
    (hk_lim.inv₀ one_ne_zero).smul (hx_val.sub ((tendsto_const_nhds.sub hk_lim).smul_const q.1))
  have htarget : (1 : ℝ)⁻¹ • (z.1 - (1 - (1 : ℝ)) • q.1) = z.1 := by simp
  rw [htarget] at hlim_val
  refine tendsto_subtype_rng.mpr ?_
  simpa only [hformula] using hlim_val

private lemma commonFixedPt_of_reciprocallyContinuous_subseq
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E) {A B S T : E → E}
    (hrc : (ReciprocallyContinuousOn E A S ∧ ReciprocallyContinuousOn E B T) ∨
      (ReciprocallyContinuousOn E A T ∧ ReciprocallyContinuousOn E B S))
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    {x : ℕ → E}
    (hfix : ∀ n : ℕ,
      dilatedMap E q hq A (dilationCoeff n) (dilationCoeff_pos n).le
        (dilationCoeff_lt_one n).le (x n) = x n ∧
      dilatedMap E q hq B (dilationCoeff n) (dilationCoeff_pos n).le
        (dilationCoeff_lt_one n).le (x n) = x n ∧
      S (x n) = x n ∧ T (x n) = x n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : E}
    (hx_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 z)) :
    A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  have hk_lim : Tendsto (fun j ↦ dilationCoeff (φ j)) atTop (𝓝 1) :=
    tendsto_dilationCoeff.comp hφ.tendsto_atTop
  have hx_val : Tendsto (fun j ↦ (x (φ j)).1) atTop (𝓝 z.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx_lim
  have hAx_lim : Tendsto (fun j ↦ A (x (φ j))) atTop (𝓝 z) :=
    tendsto_of_tendsto_dilatedMap hq (fun n ↦ (hfix n).1) hφ hx_lim
  have hBx_lim : Tendsto (fun j ↦ B (x (φ j))) atTop (𝓝 z) :=
    tendsto_of_tendsto_dilatedMap hq (fun n ↦ (hfix n).2.1) hφ hx_lim
  have hSx_lim : Tendsto (fun j ↦ S (x (φ j))) atTop (𝓝 z) := by
    simpa only [fun n ↦ (hfix n).2.2.1] using hx_lim
  have hTx_lim : Tendsto (fun j ↦ T (x (φ j))) atTop (𝓝 z) := by
    simpa only [fun n ↦ (hfix n).2.2.2] using hx_lim
  have hpair : ∀ (F G : E → E),
      (∀ n : ℕ,
        dilatedMap E q hq F (dilationCoeff n) (dilationCoeff_pos n).le
          (dilationCoeff_lt_one n).le (x n) = x n) →
      (∀ n : ℕ, G (x n) = x n) →
      Tendsto (fun j ↦ F (x (φ j))) atTop (𝓝 z) →
      Tendsto (fun j ↦ G (x (φ j))) atTop (𝓝 z) →
      ReciprocallyContinuousOn E F G →
      IsQAffineOn E q G →
      F z = z ∧ G z = z := by
    intro F G hFfix hGfix hFx hGx hrcFG hGq
    obtain ⟨hFG_lim, hGF_lim⟩ := hrcFG (fun j ↦ x (φ j)) z hFx hGx
    have hFx_Fz : Tendsto (fun j ↦ F (x (φ j))) atTop (𝓝 (F z)) := by
      simpa only [fun n ↦ hGfix n] using hFG_lim
    have hFz : F z = z := tendsto_nhds_unique hFx_Fz hFx
    have hGF_val : Tendsto (fun j ↦ (G (F (x (φ j)))).1) atTop (𝓝 (G z).1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hGF_lim
    have hG_formula : ∀ j : ℕ,
        (x (φ j)).1 = dilationCoeff (φ j) • (G (F (x (φ j)))).1 +
          (1 - dilationCoeff (φ j)) • q.1 := by
      intro j
      have hk0 := (dilationCoeff_pos (φ j)).le
      have hk1 := (dilationCoeff_lt_one (φ j)).le
      have hmem := starConvex_comb_mem hq (F (x (φ j))) hk0 hk1
      have hcomb := hGq.apply_comb (F (x (φ j))) hk0 hk1 hmem
      have harg : (⟨dilationCoeff (φ j) • (F (x (φ j))).1 +
          (1 - dilationCoeff (φ j)) • q.1, hmem⟩ : E) = x (φ j) := hFfix (φ j)
      rw [harg, hGfix (φ j)] at hcomb
      exact hcomb
    have hGz_lim : Tendsto (fun j ↦ (x (φ j)).1) atTop
        (𝓝 ((1 : ℝ) • (G z).1 + (1 - (1 : ℝ)) • q.1)) := by
      have hlim := (hk_lim.smul hGF_val).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hk_lim).smul_const q.1)
      simpa only [← hG_formula] using hlim
    have hGz_val : (G z).1 = z.1 := by
      have heq := tendsto_nhds_unique hGz_lim hx_val
      simpa using heq
    exact ⟨hFz, Subtype.ext hGz_val⟩
  rcases hrc with ⟨hrcAS, hrcBT⟩ | ⟨hrcAT, hrcBS⟩
  · obtain ⟨hAz, hSz⟩ := hpair A S (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2.2.1)
      hAx_lim hSx_lim hrcAS hSq
    obtain ⟨hBz, hTz⟩ := hpair B T (fun n ↦ (hfix n).2.1) (fun n ↦ (hfix n).2.2.2)
      hBx_lim hTx_lim hrcBT hTq
    exact ⟨hAz, hBz, hSz, hTz⟩
  · obtain ⟨hAz, hTz⟩ := hpair A T (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2.2.2)
      hAx_lim hTx_lim hrcAT hTq
    obtain ⟨hBz, hSz⟩ := hpair B S (fun n ↦ (hfix n).2.1) (fun n ↦ (hfix n).2.2.1)
      hBx_lim hSx_lim hrcBS hSq
    exact ⟨hAz, hBz, hSz, hTz⟩

end DilationHelpers

section Theorem21AndCorollary22

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Theorem 2.1 (Babu, Negash, and Bogale, `arXiv:2507.02881v1`)**:
Let $E$ be a $q$-starshaped subset of a normed linear space $X$, and let $A, B, S, T : E \to E$
satisfy $A(E) \subseteq T(E)$, $B(E) \subseteq S(E)$, the generalized Gregús-type quadratic
inequality `(2.1.1)`, reciprocal continuity of either $(A, S)$ and $(B, T)$ or $(A, T)$ and
$(B, S)$, $C_q$-commutativity of $(S, A)$ and $(T, B)$, and $q$-affineness of $S$ and $T$.
If either $S(E)$ or $T(E)$ is compact, then $A, B, S, T$ have a common fixed point in $E$. -/
theorem gregusQuad_commonFixedPt_of_reciprocallyContinuous
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    (hrc : (ReciprocallyContinuousOn E A S ∧ ReciprocallyContinuousOn E B T) ∨
      (ReciprocallyContinuousOn E A T ∧ ReciprocallyContinuousOn E B S))
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hcomp : IsCompact (range S) ∨ IsCompact (range T)) :
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  have hcomplete : IsComplete (range S) ∨ IsComplete (range T) :=
    hcomp.imp IsCompact.isComplete IsCompact.isComplete
  obtain ⟨x, hfix⟩ := exists_dilatedCommonFixedPtSeq hq hAT hBS hineq hcqSA hcqTB hSq hTq hcomplete
  rcases hcomp with hS_comp | hT_comp
  · obtain ⟨z, -, φ, hφ, hlim⟩ :=
      hS_comp.tendsto_subseq (x := fun n ↦ S (x n)) (fun n ↦ mem_range_self (x n))
    have hx_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 z) := by
      simpa only [Function.comp_def, fun n ↦ (hfix n).2.2.1] using hlim
    exact ⟨z, commonFixedPt_of_reciprocallyContinuous_subseq hq hrc hSq hTq hfix hφ hx_lim⟩
  · obtain ⟨z, -, φ, hφ, hlim⟩ :=
      hT_comp.tendsto_subseq (x := fun n ↦ T (x n)) (fun n ↦ mem_range_self (x n))
    have hx_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 z) := by
      simpa only [Function.comp_def, fun n ↦ (hfix n).2.2.2] using hlim
    exact ⟨z, commonFixedPt_of_reciprocallyContinuous_subseq hq hrc hSq hTq hfix hφ hx_lim⟩

/-- Set-nonemptiness form of Theorem 2.1 (`gregusQuad_commonFixedPt_of_reciprocallyContinuous`):
$F(A) \cap F(B) \cap F(S) \cap F(T) \neq \emptyset$. -/
theorem gregusQuad_fixedPoints_nonempty_of_reciprocallyContinuous
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    (hrc : (ReciprocallyContinuousOn E A S ∧ ReciprocallyContinuousOn E B T) ∨
      (ReciprocallyContinuousOn E A T ∧ ReciprocallyContinuousOn E B S))
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hcomp : IsCompact (range S) ∨ IsCompact (range T)) :
    (Function.fixedPoints A ∩ Function.fixedPoints B ∩
      Function.fixedPoints S ∩ Function.fixedPoints T).Nonempty := by
  obtain ⟨z, hAz, hBz, hSz, hTz⟩ :=
    gregusQuad_commonFixedPt_of_reciprocallyContinuous
      hq hAT hBS hineq hrc hcqSA hcqTB hSq hTq hcomp
  exact ⟨z, ⟨⟨⟨hAz, hBz⟩, hSz⟩, hTz⟩⟩

private lemma satisfiesGregusQuadIneq_of_max_ineq
    {E : Set X} {q : E} {A B S T : E → E}
    (hineq : ∀ x y : E,
      ‖(A x).1 - (B y).1‖ ≤
        max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1)))
            ‖(S x).1 - (T y).1‖) :
    SatisfiesGregusQuadIneq E q A B S T 1 0 0 := by
  refine ⟨zero_le_one, le_rfl, le_rfl, by norm_num, by norm_num, fun x y ↦ ?_⟩
  set a := Metric.infDist (S x).1 (segment ℝ q.1 (A x).1)
  set b := Metric.infDist (T y).1 (segment ℝ q.1 (B y).1)
  set c := ‖(S x).1 - (T y).1‖
  have ha : 0 ≤ a := Metric.infDist_nonneg
  have hb : 0 ≤ b := Metric.infDist_nonneg
  have hc : 0 ≤ c := norm_nonneg _
  have hsq : ‖(A x).1 - (B y).1‖ ^ 2 ≤ max (max a b) c ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hineq x y) 2
  have hmax_sq : max (max a b) c ^ 2 ≤ max (max (a ^ 2) (b ^ 2)) (c ^ 2) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      rcases le_total b c with hbc | hcb
      · rw [max_eq_right hbc]
        exact le_max_right _ _
      · rw [max_eq_left hcb]
        exact (le_max_right (a ^ 2) (b ^ 2)).trans (le_max_left _ _)
    · rw [max_eq_left hba]
      rcases le_total a c with hac | hca
      · rw [max_eq_right hac]
        exact le_max_right _ _
      · rw [max_eq_left hca]
        exact (le_max_left (a ^ 2) (b ^ 2)).trans (le_max_left _ _)
  have hcomb :
      1 * max (max (a ^ 2) (b ^ 2)) (c ^ 2) +
        0 * max (a * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
          (b * Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) +
        0 * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
          Metric.infDist (T y).1 (segment ℝ q.1 (A x).1) =
      max (max (a ^ 2) (b ^ 2)) (c ^ 2) := by ring
  rw [hcomb]
  exact hsq.trans hmax_sq

/-- **Corollary 2.2 (Babu, Negash, and Bogale, `arXiv:2507.02881v1`)**:
Under the hypotheses of Theorem 2.1 with the maximum-type inequality `(2.2.1)` in place of
`(2.1.1)`, the mappings $A, B, S, T$ have a common fixed point in $E$. -/
theorem gregusMax_commonFixedPt_of_reciprocallyContinuous
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : ∀ x y : E,
      ‖(A x).1 - (B y).1‖ ≤
        max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1)))
            ‖(S x).1 - (T y).1‖)
    (hrc : (ReciprocallyContinuousOn E A S ∧ ReciprocallyContinuousOn E B T) ∨
      (ReciprocallyContinuousOn E A T ∧ ReciprocallyContinuousOn E B S))
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hcomp : IsCompact (range S) ∨ IsCompact (range T)) :
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z :=
  gregusQuad_commonFixedPt_of_reciprocallyContinuous
    hq hAT hBS (satisfiesGregusQuadIneq_of_max_ineq hineq) hrc hcqSA hcqTB hSq hTq hcomp

end Theorem21AndCorollary22

section WeakCompactnessHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma isComplete_and_isBounded_of_isCompact_toWeakSpace
    {K : Set X} (hK : IsCompact (toWeakSpace ℝ X '' K)) :
    IsComplete K ∧ Bornology.IsBounded K := by
  refine ⟨?_, ?_⟩
  · have hcl_weak : IsClosed (toWeakSpace ℝ X '' K) := hK.isClosed
    have hpre : (toWeakSpaceCLM ℝ X) ⁻¹' (toWeakSpace ℝ X '' K) = K :=
      Set.preimage_image_eq K (toWeakSpace ℝ X).injective
    have hcl : IsClosed K := hpre ▸ hcl_weak.preimage (toWeakSpaceCLM ℝ X).continuous
    exact hcl.isComplete
  · rw [isBounded_iff_forall_norm_le]
    let g : K → StrongDual ℝ X →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.apply ℝ ℝ x.1
    have hpt : ∀ f : StrongDual ℝ X, ∃ C : ℝ, ∀ x : K, ‖(g x) f‖ ≤ C := by
      intro f
      let evalf : WeakSpace ℝ X → ℝ := fun w ↦ topDualPairing ℝ X f w
      have hevalf_cont : Continuous evalf :=
        WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
      obtain ⟨C, hC⟩ :=
        isBounded_iff_forall_norm_le.mp (hK.image hevalf_cont).isBounded
      refine ⟨C, fun x ↦ ?_⟩
      have hmem : evalf (toWeakSpace ℝ X x.1) ∈ evalf '' (toWeakSpace ℝ X '' K) :=
        ⟨toWeakSpace ℝ X x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
      exact hC _ hmem
    obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hpt
    refine ⟨max C 0, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
      have hle : ‖(g ⟨x, hx⟩) f‖ ≤ ‖g ⟨x, hx⟩‖ * ‖f‖ := (g ⟨x, hx⟩).le_opNorm f
      have hgx : ‖(g ⟨x, hx⟩) f‖ = ‖x‖ := by
        change ‖f x‖ = ‖x‖
        simp [hfx]
      rw [hgx, hf_norm, mul_one] at hle
      exact hle.trans ((hC ⟨x, hx⟩).trans (le_max_left C 0))

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma isComplete_range_of_isComplete_image_val
    {E : Set X} {S : E → E} (hcomp : IsComplete (Subtype.val '' range S)) :
    IsComplete (range S) := by
  intro u hu hu_range
  have hu_val : Cauchy (u.map Subtype.val) :=
    hu.map isUniformEmbedding_subtype_val.uniformContinuous
  have hu_range_val : u.map Subtype.val ≤ 𝓟 (Subtype.val '' range S) := by
    rw [← Filter.map_principal]
    exact Filter.map_mono hu_range
  obtain ⟨w, hw_mem, hw_lim⟩ := hcomp (u.map Subtype.val) hu_val hu_range_val
  obtain ⟨z, hz_range, rfl⟩ := hw_mem
  refine ⟨z, hz_range, ?_⟩
  rw [isUniformEmbedding_subtype_val.isInducing.nhds_eq_comap]
  exact Filter.tendsto_iff_comap.mp hw_lim

omit [CompleteSpace X] in
private lemma SatisfiesGregusQuadIneq.symm
    {E : Set X} {q : E} {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (h : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃) :
    SatisfiesGregusQuadIneq E q B A T S c₁ c₂ c₃ := by
  rcases h with ⟨hc₁, hc₂, hc₃, h12, h13, hxy⟩
  refine ⟨hc₁, hc₂, hc₃, h12, h13, fun x y ↦ ?_⟩
  have hyx := hxy y x
  rw [norm_sub_rev (A y).1 (B x).1, norm_sub_rev (S y).1 (T x).1,
    max_comm (Metric.infDist (S y).1 (segment ℝ q.1 (A y).1) ^ 2),
    max_comm (Metric.infDist (S y).1 (segment ℝ q.1 (A y).1) *
      Metric.infDist (S y).1 (segment ℝ q.1 (B x).1)),
    mul_assoc c₃, mul_comm (Metric.infDist (S y).1 (segment ℝ q.1 (B x).1)),
    ← mul_assoc c₃] at hyx
  exact hyx

private lemma gregusQuad_commonFixedPt_of_weakCompact_left
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hSw : IsSeqWeaklyContinuousOn E S) (hTw : IsSeqWeaklyContinuousOn E T)
    (hdSA : IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0)
    (hdTB : IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0)
    (hwS : IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range S))) :
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨hcompS_val, hbddS⟩ := isComplete_and_isBounded_of_isCompact_toWeakSpace hwS
  have hcompS : IsComplete (range S) := isComplete_range_of_isComplete_image_val hcompS_val
  obtain ⟨x, hfix⟩ :=
    exists_dilatedCommonFixedPtSeq hq hAT hBS hineq hcqSA hcqTB hSq hTq (Or.inl hcompS)
  obtain ⟨w, hw_mem, φ, hφ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact hwS)
      (fun n ↦ ⟨(S (x n)).1, ⟨S (x n), mem_range_self (x n), rfl⟩, rfl⟩)
  obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hw_mem
  have hx_weak : Tendsto (fun j ↦ toWeakSpace ℝ X (x (φ j)).1) atTop (𝓝 (toWeakSpace ℝ X z.1)) := by
    simpa only [Function.comp_def, fun n ↦ (hfix n).2.2.1] using hlim
  have hSz : S z = z := by
    have hS_lim : Tendsto (fun j ↦ toWeakSpace ℝ X (x (φ j)).1) atTop
        (𝓝 (toWeakSpace ℝ X (S z).1)) := by
      simpa only [fun n ↦ (hfix n).2.2.1] using hSw (fun j ↦ x (φ j)) z hx_weak
    have heq := tendsto_nhds_unique hS_lim hx_weak
    exact Subtype.ext ((toWeakSpace ℝ X).injective heq)
  have hTz : T z = z := by
    have hT_lim : Tendsto (fun j ↦ toWeakSpace ℝ X (x (φ j)).1) atTop
        (𝓝 (toWeakSpace ℝ X (T z).1)) := by
      simpa only [fun n ↦ (hfix n).2.2.2] using hTw (fun j ↦ x (φ j)) z hx_weak
    have heq := tendsto_nhds_unique hT_lim hx_weak
    exact Subtype.ext ((toWeakSpace ℝ X).injective heq)
  have hAB_eq : ∀ n : ℕ, A (x n) = B (x n) := by
    intro n
    have hk0 := (dilationCoeff_pos n).le
    have hk1 := (dilationCoeff_lt_one n).le
    have hdSA0 : Metric.infDist (S (x n)).1 (segment ℝ q.1 (A (x n)).1) = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hEq : (S (x n)).1 = (dilatedMap E q hq A (dilationCoeff n) hk0 hk1 (x n)).1 :=
        congrArg Subtype.val ((hfix n).2.2.1.trans (hfix n).1.symm)
      have hle := Metric.infDist_le_dist_of_mem
        (x := (dilatedMap E q hq A (dilationCoeff n) hk0 hk1 (x n)).1)
        (dilatedMap_mem_segment E q hq A (dilationCoeff n) hk0 hk1 (x n))
      rw [← hEq, dist_self] at hle
      exact hle
    have hdTB0 : Metric.infDist (T (x n)).1 (segment ℝ q.1 (B (x n)).1) = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hEq : (T (x n)).1 = (dilatedMap E q hq B (dilationCoeff n) hk0 hk1 (x n)).1 :=
        congrArg Subtype.val ((hfix n).2.2.2.trans (hfix n).2.1.symm)
      have hle := Metric.infDist_le_dist_of_mem
        (x := (dilatedMap E q hq B (dilationCoeff n) hk0 hk1 (x n)).1)
        (dilatedMap_mem_segment E q hq B (dilationCoeff n) hk0 hk1 (x n))
      rw [← hEq, dist_self] at hle
      exact hle
    have hdSB0 : Metric.infDist (S (x n)).1 (segment ℝ q.1 (B (x n)).1) = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hEq : (S (x n)).1 = (dilatedMap E q hq B (dilationCoeff n) hk0 hk1 (x n)).1 :=
        congrArg Subtype.val ((hfix n).2.2.1.trans (hfix n).2.1.symm)
      have hle := Metric.infDist_le_dist_of_mem
        (x := (dilatedMap E q hq B (dilationCoeff n) hk0 hk1 (x n)).1)
        (dilatedMap_mem_segment E q hq B (dilationCoeff n) hk0 hk1 (x n))
      rw [← hEq, dist_self] at hle
      exact hle
    have hdTA0 : Metric.infDist (T (x n)).1 (segment ℝ q.1 (A (x n)).1) = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hEq : (T (x n)).1 = (dilatedMap E q hq A (dilationCoeff n) hk0 hk1 (x n)).1 :=
        congrArg Subtype.val ((hfix n).2.2.2.trans (hfix n).1.symm)
      have hle := Metric.infDist_le_dist_of_mem
        (x := (dilatedMap E q hq A (dilationCoeff n) hk0 hk1 (x n)).1)
        (dilatedMap_mem_segment E q hq A (dilationCoeff n) hk0 hk1 (x n))
      rw [← hEq, dist_self] at hle
      exact hle
    have hraw := hineq.2.2.2.2.2 (x n) (x n)
    rw [hdSA0, hdTB0, hdSB0, hdTA0, (hfix n).2.2.1, (hfix n).2.2.2, sub_self, norm_zero] at hraw
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, max_self,
      mul_zero, add_zero] at hraw
    have hnorm0 : ‖(A (x n)).1 - (B (x n)).1‖ = 0 := by
      nlinarith [sq_nonneg ‖(A (x n)).1 - (B (x n)).1‖]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbddS
  have hA_bdd : ∀ n : ℕ, ‖(A (x n)).1‖ ≤ C := by
    intro n
    rw [hAB_eq n]
    exact hC (B (x n)).1 ⟨B (x n), hBS (mem_range_self (x n)), rfl⟩
  have hSA_diff : ∀ n : ℕ,
      (S (x n)).1 - (A (x n)).1 = (1 - dilationCoeff n) • (q.1 - (A (x n)).1) := by
    intro n
    have hhn := congrArg Subtype.val (hfix n).1
    rw [coe_dilatedMap] at hhn
    rw [(hfix n).2.2.1, ← hhn]
    module
  have hSA_norm_zero : Tendsto (fun n ↦ ‖(S (x n)).1 - (A (x n)).1‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ (1 - dilationCoeff n) * (‖q.1‖ + C)) ?_
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    · have h1 : Tendsto (fun n ↦ (1 - dilationCoeff n) * (‖q.1‖ + C)) atTop
          (𝓝 ((1 - 1) * (‖q.1‖ + C))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_dilationCoeff).mul_const (‖q.1‖ + C)
      simpa using h1
    · rw [hSA_diff n, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (dilationCoeff_lt_one n).le)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (dilationCoeff_lt_one n).le)
      exact (norm_sub_le _ _).trans (add_le_add_right (hA_bdd n) _)
  have hSA_lim : Tendsto (fun j ↦ (S (x (φ j))).1 - (A (x (φ j))).1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hSA_norm_zero.comp hφ.tendsto_atTop)
  have hSAz : (S z).1 - (A z).1 = 0 := hdSA (fun j ↦ x (φ j)) z hx_weak hSA_lim
  have hAz : A z = z := by
    have heq : (A z).1 = z.1 := by
      rw [← sub_eq_zero.mp hSAz, hSz]
    exact Subtype.ext heq
  have hTB_lim : Tendsto (fun j ↦ (T (x (φ j))).1 - (B (x (φ j))).1) atTop (𝓝 0) := by
    have heq : ∀ j : ℕ, (T (x (φ j))).1 - (B (x (φ j))).1 = (S (x (φ j))).1 - (A (x (φ j))).1 := by
      intro j
      rw [(hfix (φ j)).2.2.1, (hfix (φ j)).2.2.2, hAB_eq (φ j)]
    simpa only [heq] using hSA_lim
  have hTBz : (T z).1 - (B z).1 = 0 := hdTB (fun j ↦ x (φ j)) z hx_weak hTB_lim
  have hBz : B z = z := by
    have heq : (B z).1 = z.1 := by
      rw [← sub_eq_zero.mp hTBz, hTz]
    exact Subtype.ext heq
  exact ⟨z, hAz, hBz, hSz, hTz⟩

end WeakCompactnessHelpers

section Theorem23AndCorollaries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Theorem 2.3 (Babu, Negash, and Bogale, `arXiv:2507.02881v1`)**:
Let $E$ be a $q$-starshaped subset of a Banach space $X$, and let $A, B, S, T : E \to E$ satisfy
$A(E) \subseteq T(E)$, $B(E) \subseteq S(E)$, the generalized Gregús-type quadratic inequality
`(2.1.1)`, $C_q$-commutativity of $(S, A)$ and $(T, B)$, and $q$-affineness of $S$ and $T$.
Assume further that $S$ and $T$ are sequentially weakly continuous on $E$ and $S - A$ and
$T - B$ are demiclosed at $0$. If either $S(E)$ or $T(E)$ is weakly compact, then $A, B, S, T$
have a common fixed point in $E$. -/
theorem gregusQuad_commonFixedPt_of_weakCompact
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hSw : IsSeqWeaklyContinuousOn E S) (hTw : IsSeqWeaklyContinuousOn E T)
    (hdSA : IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0)
    (hdTB : IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0)
    (hwcomp : IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range S)) ∨
      IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range T))) :
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  rcases hwcomp with hwS | hwT
  · exact gregusQuad_commonFixedPt_of_weakCompact_left
      hq hAT hBS hineq hcqSA hcqTB hSq hTq hSw hTw hdSA hdTB hwS
  · obtain ⟨z, hBz, hAz, hTz, hSz⟩ :=
      gregusQuad_commonFixedPt_of_weakCompact_left
        hq hBS hAT hineq.symm hcqTB hcqSA hTq hSq hTw hSw hdTB hdSA hwT
    exact ⟨z, hAz, hBz, hSz, hTz⟩

/-- Set-nonemptiness form of Theorem 2.3 (`gregusQuad_commonFixedPt_of_weakCompact`):
$F(A) \cap F(B) \cap F(S) \cap F(T) \neq \emptyset$. -/
theorem gregusQuad_fixedPoints_nonempty_of_weakCompact
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : SatisfiesGregusQuadIneq E q A B S T c₁ c₂ c₃)
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hSw : IsSeqWeaklyContinuousOn E S) (hTw : IsSeqWeaklyContinuousOn E T)
    (hdSA : IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0)
    (hdTB : IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0)
    (hwcomp : IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range S)) ∨
      IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range T))) :
    (Function.fixedPoints A ∩ Function.fixedPoints B ∩
      Function.fixedPoints S ∩ Function.fixedPoints T).Nonempty := by
  obtain ⟨z, hAz, hBz, hSz, hTz⟩ :=
    gregusQuad_commonFixedPt_of_weakCompact
      hq hAT hBS hineq hcqSA hcqTB hSq hTq hSw hTw hdSA hdTB hwcomp
  exact ⟨z, ⟨⟨⟨hAz, hBz⟩, hSz⟩, hTz⟩⟩

/-- **Corollary 2.4 (Babu, Negash, and Bogale, `arXiv:2507.02881v1`)**:
Under the hypotheses of Theorem 2.3 with the maximum-type inequality `(2.4.1)` in place of
`(2.1.1)`, the mappings $A, B, S, T$ have a common fixed point in $E$. -/
theorem gregusMax_commonFixedPt_of_weakCompact
    {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A B S T : E → E}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hineq : ∀ x y : E,
      ‖(A x).1 - (B y).1‖ ≤
        max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1)))
            ‖(S x).1 - (T y).1‖)
    (hcqSA : IsCqCommutingOn E q hq S A) (hcqTB : IsCqCommutingOn E q hq T B)
    (hSq : IsQAffineOn E q S) (hTq : IsQAffineOn E q T)
    (hSw : IsSeqWeaklyContinuousOn E S) (hTw : IsSeqWeaklyContinuousOn E T)
    (hdSA : IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0)
    (hdTB : IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0)
    (hwcomp : IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range S)) ∨
      IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range T))) :
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z :=
  gregusQuad_commonFixedPt_of_weakCompact
    hq hAT hBS (satisfiesGregusQuadIneq_of_max_ineq hineq)
    hcqSA hcqTB hSq hTq hSw hTw hdSA hdTB hwcomp

private lemma exists_seq_ne_tendsto_of_starConvex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} {qF : F} (hqF : StarConvex ℝ qF.1 F)
    (hpq : ∃ p : F, p ≠ qF) (x : F) :
    ∃ u : ℕ → F, (∀ n, u n ≠ x) ∧ (∀ n, u n ≠ u (n + 1)) ∧
      Tendsto (fun n ↦ (u n).1) atTop (𝓝 x.1) := by
  have hy_ex : ∃ y : F, y ≠ x ∧ ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x.1 + t • y.1 ∈ F := by
    by_cases hxq : x = qF
    · obtain ⟨p, hpq'⟩ := hpq
      refine ⟨p, fun h ↦ hpq' (h.trans hxq), fun t ht0 ht1 ↦ ?_⟩
      rw [hxq]
      exact hqF p.2 (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    · refine ⟨qF, Ne.symm hxq, fun t ht0 ht1 ↦ ?_⟩
      have h := hqF x.2 ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
      rwa [add_comm] at h
  obtain ⟨y, hyx, hseg⟩ := hy_ex
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht0 : ∀ n, 0 < t n := fun n ↦ by positivity
  have ht1 : ∀ n, t n < 1 := fun n ↦ (div_lt_one (by positivity)).mpr (by linarith)
  have ht_strictAnti : ∀ n, t (n + 1) < t n := fun n ↦ by
    dsimp [t]
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨fun n ↦ ⟨(1 - t n) • x.1 + t n • y.1, hseg (t n) (ht0 n) (ht1 n)⟩, ?_, ?_, ?_⟩
  · intro n heq
    have hval : (1 - t n) • x.1 + t n • y.1 = x.1 := congrArg Subtype.val heq
    have hsmul : t n • (y.1 - x.1) = 0 := by
      calc t n • (y.1 - x.1)
          = ((1 - t n) • x.1 + t n • y.1) - x.1 := by module
        _ = 0 := sub_eq_zero.mpr hval
    have hyx_val : y.1 = x.1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (ht0 n).ne')
    exact hyx (Subtype.ext hyx_val)
  · intro n heq
    have hval : (1 - t n) • x.1 + t n • y.1 = (1 - t (n + 1)) • x.1 + t (n + 1) • y.1 :=
      congrArg Subtype.val heq
    have hsmul : (t n - t (n + 1)) • (y.1 - x.1) = 0 := by
      calc (t n - t (n + 1)) • (y.1 - x.1)
          = ((1 - t n) • x.1 + t n • y.1) -
              ((1 - t (n + 1)) • x.1 + t (n + 1) • y.1) := by module
        _ = 0 := sub_eq_zero.mpr hval
    have hne0 : t n - t (n + 1) ≠ 0 := sub_ne_zero.mpr (ht_strictAnti n).ne'
    have hyx_val : y.1 = x.1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hne0)
    exact hyx (Subtype.ext hyx_val)
  · have hlim : Tendsto (fun n : ℕ ↦ (1 - t n) • x.1 + t n • y.1) atTop
        (𝓝 ((1 - (0 : ℝ)) • x.1 + (0 : ℝ) • y.1)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const x.1).add (ht_lim.smul_const y.1)
    simpa using hlim

private lemma isCompact_toWeakSpace_commonFixed
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Set X} (hwE : IsCompact (toWeakSpace ℝ X '' E))
    {S T : E → E} (hSw : IsWeaklyContinuousOn E S) (hTw : IsWeaklyContinuousOn E T) :
    IsCompact (toWeakSpace ℝ X '' (Subtype.val '' {x : E | S x = x ∧ T x = x})) := by
  have : CompactSpace (toWeakSpace ℝ X '' E) := isCompact_iff_compactSpace.mp hwE
  let gS : toWeakSpace ℝ X '' E → toWeakSpace ℝ X '' E := fun x ↦
    ⟨toWeakSpace ℝ X (S ⟨(toWeakSpace ℝ X).symm x.1, by
      rcases x.2 with ⟨y, hy, hyx⟩
      have hsy : (toWeakSpace ℝ X).symm x.1 = y :=
        (toWeakSpace ℝ X).injective (by simp [← hyx])
      rwa [hsy]⟩).1, ⟨(S _).1, (S _).2, rfl⟩⟩
  let gT : toWeakSpace ℝ X '' E → toWeakSpace ℝ X '' E := fun x ↦
    ⟨toWeakSpace ℝ X (T ⟨(toWeakSpace ℝ X).symm x.1, by
      rcases x.2 with ⟨y, hy, hyx⟩
      have hsy : (toWeakSpace ℝ X).symm x.1 = y :=
        (toWeakSpace ℝ X).injective (by simp [← hyx])
      rwa [hsy]⟩).1, ⟨(T _).1, (T _).2, rfl⟩⟩
  have hgS_cont : Continuous gS := hSw
  have hgT_cont : Continuous gT := hTw
  let K : Set (toWeakSpace ℝ X '' E) := {w | gS w = w ∧ gT w = w}
  have hK_closed : IsClosed K :=
    (isClosed_eq hgS_cont continuous_id).inter (isClosed_eq hgT_cont continuous_id)
  have hK_comp : IsCompact (Subtype.val '' K) :=
    hK_closed.isCompact.image continuous_subtype_val
  have himg_eq :
      Subtype.val '' K =
        toWeakSpace ℝ X '' (Subtype.val '' {x : E | S x = x ∧ T x = x}) := by
    ext w
    constructor
    · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
      let yE : E := ⟨(toWeakSpace ℝ X).symm x.1, by
        rcases x.2 with ⟨y, hy, hyx⟩
        have hsy : (toWeakSpace ℝ X).symm x.1 = y :=
          (toWeakSpace ℝ X).injective (by simp [← hyx])
        rwa [hsy]⟩
      have hSy : S yE = yE := by
        apply Subtype.ext
        have hval : toWeakSpace ℝ X (S yE).1 = x.1 := congrArg Subtype.val hxS
        have hx_eq : x.1 = toWeakSpace ℝ X yE.1 := by simp [yE]
        exact (toWeakSpace ℝ X).injective (hval.trans hx_eq)
      have hTy : T yE = yE := by
        apply Subtype.ext
        have hval : toWeakSpace ℝ X (T yE).1 = x.1 := congrArg Subtype.val hxT
        have hx_eq : x.1 = toWeakSpace ℝ X yE.1 := by simp [yE]
        exact (toWeakSpace ℝ X).injective (hval.trans hx_eq)
      refine ⟨yE.1, ⟨yE, ⟨hSy, hTy⟩, rfl⟩, ?_⟩
      simp [yE]
    · rintro ⟨_, ⟨y, ⟨hSy, hTy⟩, rfl⟩, rfl⟩
      let u : toWeakSpace ℝ X '' E := ⟨toWeakSpace ℝ X y.1, ⟨y.1, y.2, rfl⟩⟩
      have hsub :
          (⟨(toWeakSpace ℝ X).symm u.1, by
            rcases u.2 with ⟨y', hy', hyu⟩
            have hsy : (toWeakSpace ℝ X).symm u.1 = y' :=
              (toWeakSpace ℝ X).injective (by simp [← hyu])
            rwa [hsy]⟩ : E) = y := by
        apply Subtype.ext
        exact (toWeakSpace ℝ X).injective (by simp [u])
      refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        dsimp only [gS]
        rw [hsub, hSy]
      · apply Subtype.ext
        dsimp only [gT]
        rw [hsub, hTy]
  rwa [← himg_eq]

/-- **Corollary 2.5 (Nashine, 2007; Babu, Negash, and Bogale, `arXiv:2507.02881v1`)**:
Let $S, T : E \to E$ be weakly continuous self-mappings of a weakly compact $q$-starshaped subset
$E$ of a Banach space $X$ that fix $q$ and are affine with respect to $q$. If $A, B : E \to E$
satisfy $A(E), B(E) \subseteq S(E) \cap T(E)$, commute with $S$ and $T$, satisfy
$\|A x - B y\| \le \|S x - T y\|$ for all $x \neq y \in E$, and $S - A$ and $T - B$ are
demiclosed at $0$, then $A, B, S, T$ have a common fixed point in $E$. -/
theorem nashine_commonFixedPt_of_weakCompact
    {E : Set X} (hwE : IsCompact (toWeakSpace ℝ X '' E))
    {q : E} (hq : StarConvex ℝ q.1 E)
    {S T : E → E} (hSq_fix : S q = q) (hTq_fix : T q = q)
    (hSaff : IsAffineAtOn E q S) (hTaff : IsAffineAtOn E q T)
    (hSw : IsWeaklyContinuousOn E S) (hTw : IsWeaklyContinuousOn E T)
    {A B : E → E}
    (hA : range A ⊆ range S ∩ range T ∧ Function.Commute A S ∧ Function.Commute A T)
    (hB : range B ⊆ range S ∩ range T ∧ Function.Commute B S ∧ Function.Commute B T)
    (hineq : ∀ x y : E, x ≠ y → ‖(A x).1 - (B y).1‖ ≤ ‖(S x).1 - (T y).1‖)
    (hdSA : IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0)
    (hdTB : IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0) :
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  have hSq : IsQAffineOn E q S :=
    ⟨hq, fun x l hl0 hl1 hxq ↦ by rw [hSaff x l hl0 hl1 hxq, hSq_fix]⟩
  have hTq : IsQAffineOn E q T :=
    ⟨hq, fun x l hl0 hl1 hxq ↦ by rw [hTaff x l hl0 hl1 hxq, hTq_fix]⟩
  let F : Set X := Subtype.val '' {x : E | S x = x ∧ T x = x}
  have hFE : F ⊆ E := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  let qF : F := ⟨q.1, ⟨q, ⟨hSq_fix, hTq_fix⟩, rfl⟩⟩
  have hS_fix_F : ∀ x : F, S ⟨x.1, hFE x.2⟩ = ⟨x.1, hFE x.2⟩ := by
    rintro ⟨x, ⟨y, ⟨hSy, _⟩, rfl⟩⟩
    exact hSy
  have hT_fix_F : ∀ x : F, T ⟨x.1, hFE x.2⟩ = ⟨x.1, hFE x.2⟩ := by
    rintro ⟨x, ⟨y, ⟨_, hTy⟩, rfl⟩⟩
    exact hTy
  have hqF : StarConvex ℝ qF.1 F := by
    intro y hy a b ha hb hab
    rcases hy with ⟨x, ⟨hSx, hTx⟩, rfl⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have hb1 : b ≤ 1 := by linarith
    have hzE : b • x.1 + (1 - b) • q.1 ∈ E := starConvex_comb_mem hq x hb hb1
    let z : E := ⟨b • x.1 + (1 - b) • q.1, hzE⟩
    have hSz : S z = z := by
      apply Subtype.ext
      rw [hSq.apply_comb x hb hb1 hzE, hSx]
    have hTz : T z = z := by
      apply Subtype.ext
      rw [hTq.apply_comb x hb hb1 hzE, hTx]
    have heq : a • qF.1 + b • x.1 = z.1 := by
      dsimp [z, qF]
      rw [ha_eq, add_comm]
    rw [heq]
    exact ⟨z, ⟨hSz, hTz⟩, rfl⟩
  let AF : F → F := fun x ↦ ⟨(A ⟨x.1, hFE x.2⟩).1, by
    refine ⟨A ⟨x.1, hFE x.2⟩, ⟨?_, ?_⟩, rfl⟩
    · rw [← hA.2.1 ⟨x.1, hFE x.2⟩, hS_fix_F x]
    · rw [← hA.2.2 ⟨x.1, hFE x.2⟩, hT_fix_F x]⟩
  let BF : F → F := fun x ↦ ⟨(B ⟨x.1, hFE x.2⟩).1, by
    refine ⟨B ⟨x.1, hFE x.2⟩, ⟨?_, ?_⟩, rfl⟩
    · rw [← hB.2.1 ⟨x.1, hFE x.2⟩, hS_fix_F x]
    · rw [← hB.2.2 ⟨x.1, hFE x.2⟩, hT_fix_F x]⟩
  by_cases hpq : ∃ p : F, p ≠ qF
  · have hAF_eq_BF : ∀ x : F, AF x = BF x := by
      intro x
      obtain ⟨u, hux, hu_succ, hu_lim⟩ := exists_seq_ne_tendsto_of_starConvex hqF hpq x
      let toE : F → E := fun z ↦ ⟨z.1, hFE z.2⟩
      have htoE_inj : Function.Injective toE := fun a b hab ↦
        Subtype.ext (congrArg (Subtype.val : E → X) hab)
      have hbound : ∀ n : ℕ, ‖(AF x).1 - (BF x).1‖ ≤
          ‖x.1 - (u (n + 1)).1‖ + ‖(u n).1 - (u (n + 1)).1‖ + ‖(u n).1 - x.1‖ := by
        intro n
        have h1 : ‖(AF x).1 - (BF (u (n + 1))).1‖ ≤ ‖x.1 - (u (n + 1)).1‖ := by
          have hne : toE x ≠ toE (u (n + 1)) := fun h ↦ (hux (n + 1)) (htoE_inj h).symm
          have hineq1 := hineq (toE x) (toE (u (n + 1))) hne
          have hSx : (S (toE x)).1 = x.1 := congrArg (Subtype.val : E → X) (hS_fix_F x)
          have hTu : (T (toE (u (n + 1)))).1 = (u (n + 1)).1 :=
            congrArg (Subtype.val : E → X) (hT_fix_F (u (n + 1)))
          rw [hSx, hTu] at hineq1
          exact hineq1
        have h2 : ‖(AF (u n)).1 - (BF (u (n + 1))).1‖ ≤ ‖(u n).1 - (u (n + 1)).1‖ := by
          have hne : toE (u n) ≠ toE (u (n + 1)) := fun h ↦ (hu_succ n) (htoE_inj h)
          have hineq2 := hineq (toE (u n)) (toE (u (n + 1))) hne
          have hSu : (S (toE (u n))).1 = (u n).1 := congrArg (Subtype.val : E → X) (hS_fix_F (u n))
          have hTu : (T (toE (u (n + 1)))).1 = (u (n + 1)).1 :=
            congrArg (Subtype.val : E → X) (hT_fix_F (u (n + 1)))
          rw [hSu, hTu] at hineq2
          exact hineq2
        have h3 : ‖(AF (u n)).1 - (BF x).1‖ ≤ ‖(u n).1 - x.1‖ := by
          have hne : toE (u n) ≠ toE x := fun h ↦ (hux n) (htoE_inj h)
          have hineq3 := hineq (toE (u n)) (toE x) hne
          have hSu : (S (toE (u n))).1 = (u n).1 := congrArg (Subtype.val : E → X) (hS_fix_F (u n))
          have hTx : (T (toE x)).1 = x.1 := congrArg (Subtype.val : E → X) (hT_fix_F x)
          rw [hSu, hTx] at hineq3
          exact hineq3
        have hdecomp : (AF x).1 - (BF x).1 =
            ((AF x).1 - (BF (u (n + 1))).1 - ((AF (u n)).1 - (BF (u (n + 1))).1)) +
              ((AF (u n)).1 - (BF x).1) := by
          abel
        have htri : ‖(AF x).1 - (BF x).1‖ ≤
            ‖(AF x).1 - (BF (u (n + 1))).1‖ + ‖(AF (u n)).1 - (BF (u (n + 1))).1‖ +
              ‖(AF (u n)).1 - (BF x).1‖ := by
          calc ‖(AF x).1 - (BF x).1‖
              = ‖((AF x).1 - (BF (u (n + 1))).1 - ((AF (u n)).1 - (BF (u (n + 1))).1)) +
                  ((AF (u n)).1 - (BF x).1)‖ := by rw [hdecomp]
            _ ≤ ‖(AF x).1 - (BF (u (n + 1))).1 - ((AF (u n)).1 - (BF (u (n + 1))).1)‖ +
                  ‖(AF (u n)).1 - (BF x).1‖ := norm_add_le _ _
            _ ≤ (‖(AF x).1 - (BF (u (n + 1))).1‖ + ‖(AF (u n)).1 - (BF (u (n + 1))).1‖) +
                  ‖(AF (u n)).1 - (BF x).1‖ := add_le_add (norm_sub_le _ _) le_rfl
        linarith
      have hu_succ_lim : Tendsto (fun n ↦ (u (n + 1)).1) atTop (𝓝 x.1) :=
        hu_lim.comp (tendsto_add_atTop_nat 1)
      have hterm1 : Tendsto (fun n ↦ ‖x.1 - (u (n + 1)).1‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x.1 ▸ tendsto_const_nhds.sub hu_succ_lim)
      have hterm2 : Tendsto (fun n ↦ ‖(u n).1 - (u (n + 1)).1‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x.1 ▸ hu_lim.sub hu_succ_lim)
      have hterm3 : Tendsto (fun n ↦ ‖(u n).1 - x.1‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x.1 ▸ hu_lim.sub tendsto_const_nhds)
      have hrhs_lim : Tendsto
          (fun n ↦ ‖x.1 - (u (n + 1)).1‖ + ‖(u n).1 - (u (n + 1)).1‖ + ‖(u n).1 - x.1‖)
          atTop (𝓝 0) := by
        simpa using (hterm1.add hterm2).add hterm3
      have hle0 : ‖(AF x).1 - (BF x).1‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Filter.Eventually.of_forall hbound)
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))))
    have hineq_F : ∀ x y : F, ‖(AF x).1 - (BF y).1‖ ≤ ‖(id x).1 - (id y).1‖ := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        rw [hAF_eq_BF x, sub_self, norm_zero]
        exact norm_nonneg _
      · have hne : (⟨x.1, hFE x.2⟩ : E) ≠ ⟨y.1, hFE y.2⟩ :=
          fun h ↦ hxy (Subtype.ext (congrArg (Subtype.val : E → X) h))
        have hineq_xy := hineq ⟨x.1, hFE x.2⟩ ⟨y.1, hFE y.2⟩ hne
        have hSx : (S ⟨x.1, hFE x.2⟩).1 = x.1 := congrArg (Subtype.val : E → X) (hS_fix_F x)
        have hTy : (T ⟨y.1, hFE y.2⟩).1 = y.1 := congrArg (Subtype.val : E → X) (hT_fix_F y)
        rw [hSx, hTy] at hineq_xy
        exact hineq_xy
    have hwF : IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range (id : F → F))) := by
      rw [range_id, Subtype.coe_image_univ]
      exact isCompact_toWeakSpace_commonFixed hwE hSw hTw
    have hdSA_F : IsDemiclosedAtOn F (fun x ↦ (id x).1 - (AF x).1) 0 := by
      intro u z hu_weak hu_lim
      let uE : ℕ → E := fun n ↦ ⟨(u n).1, hFE (u n).2⟩
      let zE : E := ⟨z.1, hFE z.2⟩
      have hu_lim' : Tendsto (fun n ↦ (S (uE n)).1 - (A (uE n)).1) atTop (𝓝 0) := by
        refine hu_lim.congr fun n ↦ ?_
        have hSn : (S (uE n)).1 = (id (u n)).1 := congrArg (Subtype.val : E → X) (hS_fix_F (u n))
        rw [hSn]
      have hz_eq := hdSA uE zE hu_weak hu_lim'
      change (S zE).1 - (A zE).1 = 0 at hz_eq
      have hSz : (S zE).1 = (id z).1 := congrArg (Subtype.val : E → X) (hS_fix_F z)
      rw [hSz] at hz_eq
      exact hz_eq
    have hdTB_F : IsDemiclosedAtOn F (fun x ↦ (id x).1 - (BF x).1) 0 := by
      intro u z hu_weak hu_lim
      let uE : ℕ → E := fun n ↦ ⟨(u n).1, hFE (u n).2⟩
      let zE : E := ⟨z.1, hFE z.2⟩
      have hu_lim' : Tendsto (fun n ↦ (T (uE n)).1 - (B (uE n)).1) atTop (𝓝 0) := by
        refine hu_lim.congr fun n ↦ ?_
        have hTn : (T (uE n)).1 = (id (u n)).1 := congrArg (Subtype.val : E → X) (hT_fix_F (u n))
        rw [hTn]
      have hz_eq := hdTB uE zE hu_weak hu_lim'
      change (T zE).1 - (B zE).1 = 0 at hz_eq
      have hTz : (T zE).1 = (id z).1 := congrArg (Subtype.val : E → X) (hT_fix_F z)
      rw [hTz] at hz_eq
      exact hz_eq
    obtain ⟨z, hAz, hBz, -, -⟩ := gregusMax_commonFixedPt_of_weakCompact
      hqF (by rw [range_id]; exact subset_univ _) (by rw [range_id]; exact subset_univ _)
      (fun x y ↦ (hineq_F x y).trans (le_max_right _ _))
      (Commute.isCqCommutingOn hqF fun _ ↦ rfl) (Commute.isCqCommutingOn hqF fun _ ↦ rfl)
      ⟨hqF, fun _ _ _ _ _ ↦ rfl⟩ ⟨hqF, fun _ _ _ _ _ ↦ rfl⟩
      (fun _ _ h ↦ h) (fun _ _ h ↦ h) hdSA_F hdTB_F (Or.inl hwF)
    let zE : E := ⟨z.1, hFE z.2⟩
    have hAzE : A zE = zE := Subtype.ext (congrArg (Subtype.val : F → X) hAz)
    have hBzE : B zE = zE := Subtype.ext (congrArg (Subtype.val : F → X) hBz)
    exact ⟨zE, hAzE, hBzE, hS_fix_F z, hT_fix_F z⟩
  · have hsub : ∀ p : F, p = qF := fun p ↦ by_contra fun hne ↦ hpq ⟨p, hne⟩
    have hAq : A q = q := Subtype.ext (congrArg (Subtype.val : F → X) (hsub (AF qF)))
    have hBq : B q = q := Subtype.ext (congrArg (Subtype.val : F → X) (hsub (BF qF)))
    exact ⟨q, hAq, hBq, hSq_fix, hTq_fix⟩

end Theorem23AndCorollaries

end Papers.arxiv_2507_02881
