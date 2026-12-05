module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.OptimalFeedback
import Papers.arxiv_2511_11122.OptimizationConnections
import Papers.arxiv_2511_11122.RiccatiBounds
import TauCeti.Analysis.Convex.Midpoint

/-!
# Applications and Benchmark Optimization Examples

Formalization of Section 5.4 (`main.tex:1698-1754, 1773-1778`) of Yuyang Huang, Dante Kalise, and
Hicham Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
Rates* (`arXiv:2511.11122`, standard Lean axioms). Examples 5, 6, 8, 9, and 10 are formalized in
`LandscapeFactorizationExamples.lean`, `ClusteringExamples.lean`, and
`GaussianMixtureExamples.lean`:

0. **Bounded truncation**: `truncObj` preserves `(A1)`, `(A2)`, compactness of minimizers, `(A3)`,
   and local quadratic growth `(D)` (`truncObj_preserves_nice_gap_quadGrowth`).
1. **Example 1 — Strongly convex quadratic**: eigenvalue-controlled `(D)` + erratum witness for the
   missing exponent in `main.tex:1716`.
2. **Example 2 — Flat diagonal quadratic**: exact distance formula + erratum witness for the factor
   `1/2` vs `1` in `main.tex:1730-1732`.
3. **Example 3 — Regularized least squares**: strong convexity, `(G1)`, `(G2)`, and `(D)`.
4. **Example 4 — Double-well potential**: repaired `HasQuadGrowth` at radius `1/5` + erratum witness
   at radius `0.4` (`main.tex:1751`).
5. **Example 7 — Periodic cosine landscape**: `HasQuadGrowth cosObj 1 (1 / 4) 1`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

/-! ### 0. Bounded Truncation Preservation -/
section BoundedTruncation

/-- Bounded-level truncation `x ↦ min (g x) M_cut` of an objective `g`. -/
def truncObj (g : EuclideanSpace ℝ (Fin n) → ℝ) (M_cut : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min (g x) M_cut

lemma truncObj_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (M_cut : ℝ) :
    truncObj g M_cut = fun x ↦ min (g x) M_cut := by rfl

@[simp, grind =] lemma truncObj_apply (g : EuclideanSpace ℝ (Fin n) → ℝ) (M_cut : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    truncObj g M_cut x = min (g x) M_cut := by rfl

/-- Bounded truncation above `globalMinVal g` preserves the global minimum value when `g` attains
its infimum. -/
theorem truncObj_globalMinVal {g : EuclideanSpace ℝ (Fin n) → ℝ} {M_cut : ℝ}
    (hbdd : BddBelow (Set.range g)) (hmin : HasMinimizer g)
    (hcut : globalMinVal g < M_cut) :
    globalMinVal (truncObj g M_cut) = globalMinVal g := by
  obtain ⟨x₀, hx₀⟩ := hasMinimizer_iff.1 hmin
  have hx₀_eq : g x₀ = globalMinVal g := mem_globalMinimizers_iff.1 hx₀
  have hle : ∀ x, globalMinVal g ≤ truncObj g M_cut x := fun x ↦
    le_min (globalMinVal_le hbdd x) hcut.le
  have hbdd_t : BddBelow (Set.range (truncObj g M_cut)) :=
    ⟨globalMinVal g, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  refine le_antisymm ?_ (le_globalMinVal hle)
  calc globalMinVal (truncObj g M_cut)
      ≤ truncObj g M_cut x₀ := globalMinVal_le hbdd_t x₀
    _ = min (g x₀) M_cut := by rw [truncObj_apply]
    _ = globalMinVal g := by rw [min_eq_left (hx₀_eq ▸ hcut.le), hx₀_eq]

/-- Bounded truncation strictly above `globalMinVal g` preserves the global minimizer set. -/
theorem truncObj_globalMinimizers {g : EuclideanSpace ℝ (Fin n) → ℝ} {M_cut : ℝ}
    (hbdd : BddBelow (Set.range g)) (hmin : HasMinimizer g)
    (hcut : globalMinVal g < M_cut) :
    globalMinimizers (truncObj g M_cut) = globalMinimizers g := by
  ext x
  simp only [mem_globalMinimizers_iff, truncObj_apply,
    truncObj_globalMinVal hbdd hmin hcut]
  constructor
  · intro h
    by_cases hgx : g x ≤ M_cut
    · rwa [min_eq_left hgx] at h
    · rw [min_eq_right (not_le.1 hgx).le] at h
      linarith
  · intro h
    rw [h, min_eq_left hcut.le]

/-- Bounded truncation of a coercive continuous objective with bounded minimizer set satisfies
`(A1)` (`IsNiceObj`), `(A2)` (`HasMinimizer`), compactness of minimizers, `(A3)` (`HasEnergyGap`),
and `(D)` (`HasQuadGrowth`) at radius `min r √(2 * (M_cut - globalMinVal g) / c₂)`. -/
theorem truncObj_preserves_nice_gap_quadGrowth {R R' M_cut r c₁ c₂ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hbdd : BddBelow (Set.range g)) (hg_min : HasMinimizer g)
    (hg_sub : globalMinimizers g ⊆ Metric.closedBall 0 R)
    (hcut : globalMinVal g < M_cut) (hfar : ∀ x, R' ≤ ‖x‖ → M_cut ≤ g x)
    (hg_qg : HasQuadGrowth g r c₁ c₂) :
    globalMinVal (truncObj g M_cut) = globalMinVal g ∧
      globalMinimizers (truncObj g M_cut) = globalMinimizers g ∧
      IsNiceObj (truncObj g M_cut) (globalMinVal g) M_cut ∧
      HasMinimizer (truncObj g M_cut) ∧
      IsCompact (globalMinimizers (truncObj g M_cut)) ∧
      (∃ γ, HasEnergyGap (truncObj g M_cut) γ) ∧
      HasQuadGrowth (truncObj g M_cut)
        (min r √(2 * (M_cut - globalMinVal g) / c₂)) c₁ c₂ := by
  have hval := truncObj_globalMinVal hbdd hg_min hcut
  have hset := truncObj_globalMinimizers hbdd hg_min hcut
  have hcont : Continuous (truncObj g M_cut) := by
    rw [truncObj_def]; exact hg_cont.min continuous_const
  have hnice : IsNiceObj (truncObj g M_cut) (globalMinVal g) M_cut :=
    isNiceObj_iff.2 ⟨hcont, fun x ↦
      ⟨le_min (globalMinVal_le hbdd x) hcut.le, min_le_right _ _⟩, hval.symm⟩
  have hmin_t : HasMinimizer (truncObj g M_cut) := by
    rw [hasMinimizer_iff, hset]; exact hasMinimizer_iff.1 hg_min
  have hcomp_t : IsCompact (globalMinimizers (truncObj g M_cut)) :=
    (isCompact_closedBall 0 R).of_isClosed_subset
      (isClosed_globalMinimizers hcont) (hset ▸ hg_sub)
  have hgap : ∃ γ, HasEnergyGap (truncObj g M_cut) γ := by
    refine (exists_hasEnergyGap_iff_exists_norm_ge hnice hmin_t hcomp_t).2 ?_
    refine ⟨M_cut, by linarith, max R' 1, by positivity, fun x hx ↦ ?_⟩
    rw [truncObj_apply, min_eq_right (hfar x ((le_max_left R' 1).trans hx))]
  rcases hasQuadGrowth_iff.1 hg_qg with ⟨hr, hc₁, hc₁₂, hbounds⟩
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set r₀ := min r √(2 * (M_cut - globalMinVal g) / c₂)
  have hr₀ : 0 < r₀ := lt_min hr (Real.sqrt_pos.2 (div_pos (by linarith) hc₂))
  have hqg : HasQuadGrowth (truncObj g M_cut) r₀ c₁ c₂ := by
    refine hasQuadGrowth_iff.2 ⟨hr₀, hc₁, hc₁₂, fun x hx ↦ ?_⟩
    rw [hset] at hx ⊢
    rw [hval]
    have hx_r : Metric.infDist x (globalMinimizers g) ≤ r := hx.trans (min_le_left _ _)
    have hx_rt : Metric.infDist x (globalMinimizers g) ≤
        √(2 * (M_cut - globalMinVal g) / c₂) := hx.trans (min_le_right _ _)
    have hsq : Metric.infDist x (globalMinimizers g) ^ 2 ≤
        2 * (M_cut - globalMinVal g) / c₂ := by
      have h1 := pow_le_pow_left₀ Metric.infDist_nonneg hx_rt 2
      rwa [Real.sq_sqrt (div_nonneg (by linarith) hc₂.le)] at h1
    obtain ⟨hl, hu⟩ := hbounds x hx_r
    have hgx_le : g x ≤ M_cut := by
      have hmul : (c₂ / 2) * Metric.infDist x (globalMinimizers g) ^ 2 ≤
          M_cut - globalMinVal g := by
        have h2 := mul_le_mul_of_nonneg_left hsq (half_pos hc₂).le
        have heq : (c₂ / 2) * (2 * (M_cut - globalMinVal g) / c₂) =
            M_cut - globalMinVal g := by
          field_simp [hc₂.ne']
        linarith
      linarith
    rw [truncObj_apply, min_eq_left hgx_le]
    exact ⟨hl, hu⟩
  exact ⟨hval, hset, hnice, hmin_t, hcomp_t, hgap, hqg⟩

end BoundedTruncation

/-! ### 1. Example 1: Strongly Convex Quadratic Functions -/
section StronglyConvexQuadratic

/-- Spectral expansion `(WithLp.equiv 2 _).symm (A *ᵥ x) = ∑ i, (c i * λ_i) • b i`. -/
private lemma mulVec_eigenbasis_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    (WithLp.equiv 2 (Fin n → ℝ)).symm (A *ᵥ ⇑x) =
      ∑ i, (hA.eigenvectorBasis.repr x i * hA.eigenvalues i) • hA.eigenvectorBasis i := by
  have hx_sum : x = ∑ i, hA.eigenvectorBasis.repr x i • hA.eigenvectorBasis i := by
    simpa only [hA.eigenvectorBasis.repr_apply_apply] using
      (hA.eigenvectorBasis.sum_repr' x).symm
  have hx_coe : (⇑x : Fin n → ℝ) =
      ∑ i, hA.eigenvectorBasis.repr x i • (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) := by
    nth_rw 1 [hx_sum]
    ext k; simp [Finset.sum_apply]
  have hmul : A *ᵥ (⇑x : Fin n → ℝ) =
      ∑ i, (hA.eigenvectorBasis.repr x i * hA.eigenvalues i) •
        (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) := by
    rw [hx_coe, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  ext k; simp [hmul, Finset.sum_apply]

private lemma inner_mulVec_eq_sum_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (A *ᵥ ⇑x)⟫_ℝ =
      ∑ i : Fin n, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 := by
  have hx_sum : x = ∑ i, hA.eigenvectorBasis.repr x i • hA.eigenvectorBasis i := by
    simpa only [hA.eigenvectorBasis.repr_apply_apply] using
      (hA.eigenvectorBasis.sum_repr' x).symm
  rw [mulVec_eigenbasis_eq hA x]
  nth_rw 1 [hx_sum]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [hA.eigenvectorBasis.orthonormal.2 hj, mul_zero])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  have hbb : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hbb]; ring

private lemma norm_mulVec_sq_eq_sum_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (A *ᵥ ⇑x)‖ ^ 2 =
      ∑ i : Fin n, (hA.eigenvalues i) ^ 2 * (hA.eigenvectorBasis.repr x i) ^ 2 := by
  rw [mulVec_eigenbasis_eq hA x, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [hA.eigenvectorBasis.orthonormal.2 hj, mul_zero])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  have hbb : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hbb]; ring

private lemma sum_repr_sq_eq_norm_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (hA.eigenvectorBasis.repr x i) ^ 2 = ‖x‖ ^ 2 := by
  have hn := congrArg (· ^ 2) (hA.eigenvectorBasis.repr.norm_map x)
  conv_lhs at hn => rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using hn

/-- Rayleigh quotient bounds `(⨅ i, λ_i) ‖x‖² ≤ ⟪x, A x⟫ ≤ (⨆ i, λ_i) ‖x‖²` for `n > 0`. -/
private lemma rayleigh_bounds_of_isHermitian (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ i, hA.eigenvalues i) * ‖x‖ ^ 2 ≤
        ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (A *ᵥ ⇑x)⟫_ℝ ∧
      ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (A *ᵥ ⇑x)⟫_ℝ ≤
        (⨆ i, hA.eigenvalues i) * ‖x‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [inner_mulVec_eq_sum_eigenvalues hA x, ← sum_repr_sq_eq_norm_sq hA x,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i) (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i) (sq_nonneg _)

/-- Strongly convex quadratic objective `(1 / 2) ⟪x, Q x⟫ + ⟪b, x⟫ + c`. -/
def quadFormObj (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑x)⟫_ℝ + ⟪b, x⟫_ℝ + c

lemma quadFormObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    quadFormObj Q b c = fun x ↦
      (1 / 2 : ℝ) * ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑x)⟫_ℝ + ⟪b, x⟫_ℝ + c := by
  rfl

@[simp, grind =] lemma quadFormObj_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadFormObj Q b c x =
      (1 / 2 : ℝ) * ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑x)⟫_ℝ + ⟪b, x⟫_ℝ + c := by
  rfl

/-- Completed-the-square identity `f(x) - f(x*) = (1 / 2) ⟪x - x*, Q (x - x*)⟫` at
`x* = -Q⁻¹ b`. -/
theorem quadFormObj_sub_min_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let xStar : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (-(Q⁻¹ *ᵥ ⇑b))
    quadFormObj Q b c x - quadFormObj Q b c xStar =
      (1 / 2 : ℝ) * ⟪x - xStar, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑(x - xStar))⟫_ℝ := by
  intro xStar
  have hdet : IsUnit Q.det := hQ.det_pos.ne'.isUnit
  have hQxStar : (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑xStar) = -b := by
    ext i
    have hmul : Q *ᵥ (-(Q⁻¹ *ᵥ ⇑b)) = -((Q * Q⁻¹) *ᵥ ⇑b) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    change (Q *ᵥ (-(Q⁻¹ *ᵥ ⇑b))) i = -b i
    rw [hmul, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
    simp
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑v)⟫_ℝ =
        ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑u), v⟫_ℝ := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.equiv_symm_apply, Matrix.dotProduct_mulVec]
    have hQT : Qᵀ = Q := hQ.1.eq
    rw [← Matrix.mulVec_transpose, hQT]
  have hsub_mul : (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑(x - xStar)) =
      (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑x) -
        (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑xStar) := by
    ext i; change (Q *ᵥ (⇑x - ⇑xStar)) i = (Q *ᵥ ⇑x) i - (Q *ᵥ ⇑xStar) i
    rw [Matrix.mulVec_sub]; rfl
  rw [hsub_mul, inner_sub_left, inner_sub_right, inner_sub_right]
  have hcross1 : ⟪xStar, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑x)⟫_ℝ = -⟪b, x⟫_ℝ := by
    rw [hsymm, hQxStar, inner_neg_left]
  have hcross2 : ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑xStar)⟫_ℝ = -⟪b, x⟫_ℝ := by
    rw [hQxStar, inner_neg_right, real_inner_comm]
  have hxx : ⟪xStar, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑xStar)⟫_ℝ = -⟪b, xStar⟫_ℝ := by
    rw [hQxStar, inner_neg_right, real_inner_comm]
  simp only [quadFormObj_apply, hcross1, hcross2, hxx]
  ring

/-- Eigenvalue bounds and global quadratic growth `(D)` for `quadFormObj` with `Q.PosDef` and
`n > 0`. -/
theorem quadFormObj_properties (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    let xStar : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (-(Q⁻¹ *ᵥ ⇑b))
    let μ := ⨅ i, hQ.1.eigenvalues i
    let L := ⨆ i, hQ.1.eigenvalues i
    0 < μ ∧ μ ≤ L ∧
      globalMinVal (quadFormObj Q b c) = quadFormObj Q b c xStar ∧
      globalMinimizers (quadFormObj Q b c) = {xStar} ∧
      ∀ r > 0, HasQuadGrowth (quadFormObj Q b c) r μ L := by
  intro xStar μ L
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hμ_pos : 0 < μ := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := hQ.1.eigenvalues)
    change hQ.1.eigenvalues i₀ = μ at hi₀; rw [← hi₀]; exact hQ.eigenvalues_pos i₀
  have hμL : μ ≤ L :=
    (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) (⟨0, hn⟩ : Fin n)).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (⟨0, hn⟩ : Fin n))
  have hnonneg : ∀ x, quadFormObj Q b c xStar ≤ quadFormObj Q b c x := fun x ↦ by
    have hdiff := quadFormObj_sub_min_eq hQ b c x
    have hpsd := hQ.posSemidef.re_dotProduct_nonneg ⇑(x - xStar)
    simp only [RCLike.re_to_real, star_trivial] at hpsd
    have hnn : 0 ≤ ⟪x - xStar, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑(x - xStar))⟫_ℝ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hpsd
    linarith
  have hmin_val : globalMinVal (quadFormObj Q b c) = quadFormObj Q b c xStar :=
    le_antisymm (globalMinVal_le ⟨quadFormObj Q b c xStar, fun _ ⟨x, hx⟩ ↦ hx ▸ hnonneg x⟩ xStar)
      (le_globalMinVal hnonneg)
  have hmin_set : globalMinimizers (quadFormObj Q b c) = {xStar} := by
    ext x
    simp only [mem_globalMinimizers_iff, hmin_val, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, by rintro rfl; rfl⟩
    by_contra hne
    have hdiff : ⇑(x - xStar) ≠ 0 := fun hz ↦
      hne (by ext i; simpa [sub_eq_zero] using congrFun hz i)
    have hpos := hQ.re_dotProduct_pos hdiff
    simp only [RCLike.re_to_real, star_trivial] at hpos
    have hinner_pos :
        0 < ⟪x - xStar, (WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ ⇑(x - xStar))⟫_ℝ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hpos
    linarith [quadFormObj_sub_min_eq hQ b c x]
  refine ⟨hμ_pos, hμL, hmin_val, hmin_set, fun r hr ↦ ?_⟩
  refine hasQuadGrowth_iff.2 ⟨hr, hμ_pos, hμL, fun x _ ↦ ?_⟩
  rw [hmin_set, Metric.infDist_singleton, dist_eq_norm, hmin_val, quadFormObj_sub_min_eq hQ b c x]
  obtain ⟨hl, hu⟩ := rayleigh_bounds_of_isHermitian hn hQ.1 (x - xStar)
  exact ⟨by linarith, by linarith⟩

private lemma one_posDef : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx
  exact lt_of_lt_of_le (mul_self_pos.2 hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀))

/-- Erratum counterexample (`main.tex:1716`): the linear upper bound `(L / 2) ‖x - x*‖` printed
without the square in `main.tex:1716` fails for `Q = 1`, `b = 0`, `c = 0`, `x = 2 • e₀` in
`Fin 1`. -/
theorem exists_quadForm_upper_linear_fails :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (hQ : Q.PosDef) (b : EuclideanSpace ℝ (Fin 1))
      (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      let xStar : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (-(Q⁻¹ *ᵥ ⇑b))
      let L := ⨆ i, hQ.1.eigenvalues i
      (L / 2) * ‖x - xStar‖ < quadFormObj Q b c x - quadFormObj Q b c xStar := by
  refine ⟨1, one_posDef, 0, 0, (2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩
  dsimp only
  have hL : ⨆ i, (one_posDef (n := 1)).1.eigenvalues i = 1 := by
    have heig : ∀ i : Fin 1, (one_posDef (n := 1)).1.eigenvalues i = 1 := fun i ↦ by
      have h := (one_posDef (n := 1)).1.eigenvalues_eq i
      simp only [RCLike.re_to_real, Matrix.one_mulVec, star_trivial] at h
      have hinner : ⟪(one_posDef (n := 1)).1.eigenvectorBasis i,
          (one_posDef (n := 1)).1.eigenvectorBasis i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, (one_posDef (n := 1)).1.eigenvectorBasis.orthonormal.1 i,
          one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
      exact h.trans hinner
    simp [heig]
  have hxStar : (WithLp.equiv 2 (Fin 1 → ℝ)).symm
      (-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ⇑(0 : EuclideanSpace ℝ (Fin 1)))) = 0 := by
    ext i; simp
  rw [hL, hxStar, sub_zero]
  have hnorm : ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; simp
  have hq : quadFormObj (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0
      ((2 : ℝ) • EuclideanSpace.single 0 1) -
      quadFormObj (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0 0 = 2 := by
    simp only [quadFormObj_apply, Matrix.one_mulVec, inner_zero_left, add_zero]
    have hinner : ⟪(2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ⇑((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟫_ℝ = 4 := by
      have hid : (WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ⇑((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
          (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by ext i; rfl
      rw [hid, real_inner_self_eq_norm_sq, hnorm]; norm_num
    rw [hinner]; norm_num
  rw [hnorm, hq]; norm_num

end StronglyConvexQuadratic

/-! ### 2. Example 2: Non-Strictly-Convex Quadratic with Flat Minimizer Set -/
section FlatDiagonalQuadratic

/-- Flat-minimizer quadratic `(1 / 2) (x₀ - x₁)²` on `ℝ²`. -/
def flatDiagObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 - x 1) ^ 2

lemma flatDiagObj_def :
    flatDiagObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0 - x 1) ^ 2 := by rfl

@[simp, grind =] lemma flatDiagObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    flatDiagObj x = (1 / 2 : ℝ) * (x 0 - x 1) ^ 2 := by rfl

/-- `globalMinVal flatDiagObj = 0`. -/
theorem flatDiagObj_globalMinVal : globalMinVal flatDiagObj = 0 := by
  refine le_antisymm ?_ (le_globalMinVal fun x ↦ by rw [flatDiagObj_apply]; positivity)
  exact (globalMinVal_le ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by rw [flatDiagObj_apply]; positivity⟩ 0).trans
    (by simp [flatDiagObj_apply])

/-- `globalMinimizers flatDiagObj` is the diagonal line `{x | x 0 = x 1}`. -/
theorem flatDiagObj_globalMinimizers :
    globalMinimizers flatDiagObj = {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} := by
  ext x
  simp only [mem_globalMinimizers_iff, flatDiagObj_apply, flatDiagObj_globalMinVal,
    Set.mem_ofPred_eq, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    sq_eq_zero_iff, sub_eq_zero]

/-- `flatDiagObj` fails strict convexity along the flat diagonal `{x | x 0 = x 1}`. -/
theorem flatDiagObj_not_strictConvex : ¬ StrictConvexOn ℝ Set.univ flatDiagObj := by
  intro hsc
  let e : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e] at h0
  have h := hsc.2 (mem_univ 0) (mem_univ e) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp [flatDiagObj_apply, e] at h

/-- Exact squared-distance formula `flatDiagObj x = infDist x M ^ 2` (correcting the factor `1/2`
in `main.tex:1730`). -/
theorem flatDiagObj_eq_infDist_sq (x : EuclideanSpace ℝ (Fin 2)) :
    flatDiagObj x = Metric.infDist x (globalMinimizers flatDiagObj) ^ 2 := by
  have hMne : (globalMinimizers flatDiagObj).Nonempty :=
    ⟨0, by rw [flatDiagObj_globalMinimizers]; simp⟩
  let m : ℝ := (x 0 + x 1) / 2
  let z : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![m, m]
  have hzM : z ∈ globalMinimizers flatDiagObj := by
    rw [flatDiagObj_globalMinimizers]; simp [z]
  have hz_sq : ‖x - z‖ ^ 2 = flatDiagObj x := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, flatDiagObj_apply, z,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, m]
    ring
  have hle_inf : √(flatDiagObj x) ≤ Metric.infDist x (globalMinimizers flatDiagObj) := by
    refine (Metric.le_infDist hMne).2 fun y hy ↦ ?_
    rw [flatDiagObj_globalMinimizers, Set.mem_ofPred_eq] at hy
    have hy_sq : flatDiagObj x ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, flatDiagObj_apply]
      rw [hy]; nlinarith [sq_nonneg (y.ofLp 1 - (x 0 + x 1) / 2)]
    rw [dist_eq_norm]
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, by simpa using hy_sq⟩
  have hinf_le : Metric.infDist x (globalMinimizers flatDiagObj) ≤ √(flatDiagObj x) :=
    (Metric.infDist_le_dist_of_mem hzM).trans_eq
      (by rw [dist_eq_norm, ← hz_sq, Real.sqrt_sq (norm_nonneg _)])
  rw [le_antisymm hinf_le hle_inf, Real.sq_sqrt (by rw [flatDiagObj_apply]; positivity)]

/-- Repaired quadratic growth `(D)` for `flatDiagObj` with sharp constants `c₁ = c₂ = 2`. -/
theorem flatDiagObj_hasQuadGrowth {r : ℝ} (hr : 0 < r) :
    HasQuadGrowth flatDiagObj r 2 2 := by
  refine hasQuadGrowth_iff.2 ⟨hr, by norm_num, le_rfl, fun x _ ↦ ?_⟩
  rw [flatDiagObj_globalMinVal, sub_zero, ← flatDiagObj_eq_infDist_sq x]
  norm_num

/-- Erratum counterexample (`main.tex:1730-1732`): `flatDiagObj x = (1/2) infDist x M ^ 2` and
`c₂ = 1` fail at `x = (1, 0)`, where `infDist x M ^ 2 = 1/2 = flatDiagObj x`. -/
theorem exists_flatDiag_half_infDistSq_fails :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * Metric.infDist x (globalMinimizers flatDiagObj) ^ 2 < flatDiagObj x := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  rw [← flatDiagObj_eq_infDist_sq]; simp [flatDiagObj_apply]; norm_num

end FlatDiagonalQuadratic

/-! ### 3. Example 3: Regularized Least Squares -/
section RegularizedLeastSquares

/-- Regularized least squares objective `‖A x - b‖² + λ ‖x‖²`. -/
def ridgeLsObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x) - b‖ ^ 2 + lam * ‖x‖ ^ 2

lemma ridgeLsObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) :
    ridgeLsObj A b lam = fun (x : EuclideanSpace ℝ (Fin n)) ↦
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x) - b‖ ^ 2 + lam * ‖x‖ ^ 2 := by
  rfl

@[simp, grind =] lemma ridgeLsObj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ridgeLsObj A b lam x =
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x) - b‖ ^ 2 + lam * ‖x‖ ^ 2 := by
  rfl

/-- Positive definiteness of the ridge Gramian `Aᵀ * A + lam • 1` when `0 < lam`. -/
theorem ridgeGram_posDef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hATA_herm : (Aᵀ * A).IsHermitian := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  refine ⟨hATA_herm.add (Matrix.isHermitian_one.smul (star_trivial lam)), fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hATA : 0 ≤ x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx
  have hxx : 0 < x ⬝ᵥ x :=
    lt_of_lt_of_le (mul_self_pos.2 hi₀) (Finset.single_le_sum
      (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀))
  nlinarith

private lemma ridgeLsObj_eq_two_mul_quadForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ridgeLsObj A b lam x =
      2 * quadFormObj (Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((WithLp.equiv 2 (Fin n → ℝ)).symm (-(Aᵀ *ᵥ ⇑b))) ((1 / 2 : ℝ) * ‖b‖ ^ 2) x := by
  have hAx_sq : ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x)‖ ^ 2 =
      ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm ((Aᵀ * A) *ᵥ ⇑x)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
    simp only [WithLp.equiv_symm_apply]
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hAb : ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (-(Aᵀ *ᵥ ⇑b)), x⟫_ℝ =
      -⟪(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x), b⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.equiv_symm_apply]
    rw [dotProduct_comm, neg_dotProduct, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have hG_inner :
      ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm
        ((Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ⇑x)⟫_ℝ =
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x)‖ ^ 2 + lam * ‖x‖ ^ 2 := by
    have hsplit : (WithLp.equiv 2 (Fin n → ℝ)).symm
        ((Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ⇑x) =
        (WithLp.equiv 2 (Fin n → ℝ)).symm ((Aᵀ * A) *ᵥ ⇑x) + lam • x := by
      ext i
      change ((Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ⇑x) i =
        ((Aᵀ * A) *ᵥ ⇑x) i + lam * x i
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
    rw [hsplit, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hAx_sq]
  rw [ridgeLsObj_apply, norm_sub_sq_real, quadFormObj_apply, hG_inner, hAb]
  ring

/-- Regularized least squares `‖A x - b‖² + λ ‖x‖²` is `2λ`-strongly convex on `univ`, satisfies
`(G1)` and `(G2)` with `μ = 2λ` and `L = 2 * ⨆ i, λ_i(AᵀA + λI)`, and satisfies `(D)`
globally with unique minimizer `(AᵀA + λI)⁻¹ Aᵀ b`. -/
theorem ridgeLsObj_properties {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    let G := Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    let hG : G.PosDef := ridgeGram_posDef A hlam
    let xStar : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (G⁻¹ *ᵥ (Aᵀ *ᵥ ⇑b))
    let μ := 2 * lam
    let μ_G := 2 * (⨅ i, hG.1.eigenvalues i)
    let L := 2 * (⨆ i, hG.1.eigenvalues i)
    StrongConvexOn Set.univ μ (ridgeLsObj A b lam) ∧
      μ ≤ μ_G ∧ μ_G ≤ L ∧
      globalMinimizers (ridgeLsObj A b lam) = {xStar} ∧
      (∀ r > 0, IsLocallySmoothNearMin (ridgeLsObj A b lam) r L) ∧
      (∀ r > 0, IsStronglyConvexNearMin (ridgeLsObj A b lam) r μ) ∧
      (∀ r > 0, HasQuadGrowth (ridgeLsObj A b lam) r μ_G L) ∧
      (∀ r > 0, HasQuadGrowth (ridgeLsObj A b lam) r μ L) := by
  intro G hG xStar μ μ_G L
  let b' : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (-(Aᵀ *ᵥ ⇑b))
  have hxStar_eq : xStar = (WithLp.equiv 2 (Fin n → ℝ)).symm (-(G⁻¹ *ᵥ ⇑b')) := by
    ext i; simp [xStar, b', Matrix.mulVec_neg, neg_neg]
  rcases quadFormObj_properties hn hG b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) with
    ⟨hμQ_pos, hμL_Q, hvalQ, hsetQ, hqgQ⟩
  have hfn_eq : ridgeLsObj A b lam = fun x ↦ 2 * quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) x :=
    funext (ridgeLsObj_eq_two_mul_quadForm A b lam)
  have hminQ_le : ∀ y, quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) xStar ≤
      quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) y := fun y ↦ by
    have hsub := quadFormObj_sub_min_eq hG b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) y
    have hpsd := hG.posSemidef.re_dotProduct_nonneg ⇑(y - xStar)
    simp only [RCLike.re_to_real, star_trivial] at hpsd
    have hnn : 0 ≤ ⟪y - xStar, (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(y - xStar))⟫_ℝ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hpsd
    rw [← hxStar_eq] at hsub; linarith
  have hval_ridge : globalMinVal (ridgeLsObj A b lam) =
      2 * globalMinVal (quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2)) := by
    have hnonneg : ∀ x, 2 * quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) xStar ≤
        ridgeLsObj A b lam x := fun x ↦ by rw [hfn_eq]; linarith [hminQ_le x]
    rw [hvalQ, ← hxStar_eq]
    refine le_antisymm ?_ (le_globalMinVal hnonneg)
    rw [← ridgeLsObj_eq_two_mul_quadForm A b lam xStar]
    exact globalMinVal_le ⟨_, fun _ ⟨y, hy⟩ ↦ hy ▸ hnonneg y⟩ xStar
  have hset_ridge : globalMinimizers (ridgeLsObj A b lam) = {xStar} := by
    ext x
    simp only [mem_globalMinimizers_iff, hval_ridge, hvalQ, ← hxStar_eq,
      ridgeLsObj_eq_two_mul_quadForm A b lam]
    have hmem : 2 * quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) x =
        2 * quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2) xStar ↔
        x ∈ globalMinimizers (quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2)) := by
      rw [mem_globalMinimizers_iff, hvalQ, ← hxStar_eq]
      constructor <;> intro h <;> linarith
    rw [hmem, hsetQ, ← hxStar_eq]
  have hsc : StrongConvexOn Set.univ μ (ridgeLsObj A b lam) := by
    refine ⟨convex_univ, fun x _ y _ a b_c ha hb hab ↦ ?_⟩
    have hid : ∀ {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)),
        ‖a • u + b_c • v‖ ^ 2 = a * ‖u‖ ^ 2 + b_c * ‖v‖ ^ 2 - a * b_c * ‖u - v‖ ^ 2 := by
      intro k u v
      have h1 := norm_add_sq_real (a • u) (b_c • v)
      have h2 := norm_sub_sq_real u v
      simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
      have ha1 : a ^ 2 + a * b_c = a := by nlinarith
      have hb1 : b_c ^ 2 + a * b_c = b_c := by nlinarith
      nlinarith
    have hlin : (WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑(a • x + b_c • y)) - b =
        a • ((WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x) - b) +
        b_c • ((WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑y) - b) := by
      ext i; change (A *ᵥ (a • ⇑x + b_c • ⇑y)) i - b i =
        a * ((A *ᵥ ⇑x) i - b i) + b_c * ((A *ᵥ ⇑y) i - b i)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (hab.symm) * (-b i)
    rw [ridgeLsObj_apply, ridgeLsObj_apply, ridgeLsObj_apply, hlin, hid _ _, hid x y]
    simp only [smul_eq_mul]
    have hdrop : 0 ≤ a * b_c * ‖((WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑x) - b) -
        ((WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑y) - b)‖ ^ 2 := by positivity
    dsimp only [μ]
    nlinarith
  have hlam_le_eig : ∀ i : Fin n, lam ≤ hG.1.eigenvalues i := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin n) := hG.1.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hG.1.eigenvectorBasis.orthonormal.1 i
    have hv_eig : hG.1.eigenvalues i = ⟪v, (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑v)⟫_ℝ := by
      have h := hG.1.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial] at h
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simpa [v] using h
    have hv_val : ⟪v, (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑v)⟫_ℝ =
        ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑v)‖ ^ 2 + lam * ‖v‖ ^ 2 := by
      have hsub := ridgeLsObj_eq_two_mul_quadForm A 0 lam v
      simp only [ridgeLsObj_apply, sub_zero, quadFormObj_apply, add_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsub
      have hb0 : (WithLp.equiv 2 (Fin n → ℝ)).symm (-(Aᵀ *ᵥ ⇑(0 : EuclideanSpace ℝ (Fin m)))) =
          0 := by ext k; simp
      rw [hb0, inner_zero_left, add_zero] at hsub; linarith
    rw [hv_eig, hv_val, hv_norm, one_pow, mul_one]
    linarith [sq_nonneg ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (A *ᵥ ⇑v)‖]
  have hμ_le_μG : μ ≤ μ_G := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact mul_le_mul_of_nonneg_left (le_ciInf hlam_le_eig) (by positivity)
  have hμG_le_L : μ_G ≤ L := mul_le_mul_of_nonneg_left hμL_Q (by positivity)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt (ridgeLsObj A b lam)
      ((2 : ℝ) • ((WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑x) + b')) x := fun x ↦ by
    rw [hasGradientAt_iff_isLittleO]
    let L_op := ⨆ i, hG.1.eigenvalues i
    have hL_nn : 0 ≤ L_op := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact hlam.le.trans ((hlam_le_eig ⟨0, hn⟩).trans
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (⟨0, hn⟩ : Fin n)))
    have hrem : ∀ y : EuclideanSpace ℝ (Fin n),
        ridgeLsObj A b lam y - ridgeLsObj A b lam x -
          inner ℝ ((2 : ℝ) • ((WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑x) + b')) (y - x) =
        ⟪y - x, (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(y - x))⟫_ℝ := fun y ↦ by
      have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n),
          ⟪u, (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑v)⟫_ℝ =
            ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑u), v⟫_ℝ := fun u v ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          WithLp.equiv_symm_apply, Matrix.dotProduct_mulVec]
        have hGT : Gᵀ = G := hG.1.eq
        rw [← Matrix.mulVec_transpose, hGT]
      have hmul_sub : (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(y - x)) =
          (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑y) -
            (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑x) := by
        ext i; change (G *ᵥ (⇑y - ⇑x)) i = (G *ᵥ ⇑y) i - (G *ᵥ ⇑x) i
        rw [Matrix.mulVec_sub]; rfl
      have hG_eq : Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ) = G := rfl
      have hb'_eq : (WithLp.equiv 2 (Fin n → ℝ)).symm (-(Aᵀ *ᵥ ⇑b)) = b' := rfl
      have hxy : ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑y), x⟫_ℝ =
          ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑x), y⟫_ℝ := by
        rw [← hsymm y x, real_inner_comm]
      rw [ridgeLsObj_eq_two_mul_quadForm, ridgeLsObj_eq_two_mul_quadForm, hG_eq, hb'_eq]
      simp only [quadFormObj_apply, hmul_sub, inner_sub_left, inner_sub_right, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, hsymm]
      rw [hxy]; ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.2 ⟨c / (L_op + 1), by positivity, fun y hy ↦ ?_⟩
    rw [hrem y, Real.norm_of_nonneg]
    · have hbd := (rayleigh_bounds_of_isHermitian hn hG.1 (y - x)).2
      have hdist : ‖y - x‖ < c / (L_op + 1) := by simpa [dist_eq_norm] using hy
      have hmul : L_op * ‖y - x‖ ≤ c := by
        have h1 : L_op * ‖y - x‖ ≤ (L_op + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        linarith [(lt_div_iff₀' (by positivity)).1 hdist]
      calc ⟪y - x, (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(y - x))⟫_ℝ
          ≤ L_op * ‖y - x‖ ^ 2 := hbd
        _ = (L_op * ‖y - x‖) * ‖y - x‖ := by ring
        _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    · have hpsd := hG.posSemidef.re_dotProduct_nonneg ⇑(y - x)
      simp only [RCLike.re_to_real, star_trivial] at hpsd
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hpsd
  have hL_nn : 0 ≤ L := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpos : 0 ≤ ⨆ i, hG.1.eigenvalues i := (hG.eigenvalues_pos ⟨0, hn⟩).le.trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (⟨0, hn⟩ : Fin n))
    dsimp only [L]; positivity
  have hsmooth : ∀ r > 0, IsLocallySmoothNearMin (ridgeLsObj A b lam) r L := fun r hr ↦ by
    refine isLocallySmoothNearMin_iff.2 ⟨hr, hL_nn,
      fun x _ ↦ (hgrad x).differentiableAt, fun x _ y _ ↦ ?_⟩
    rw [(hgrad x).gradient, (hgrad y).gradient, ← smul_sub,
      show ((WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑x) + b') -
          ((WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑y) + b') =
          (WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(x - y)) by
        ext i; change (G *ᵥ ⇑x) i + b' i - ((G *ᵥ ⇑y) i + b' i) = (G *ᵥ (⇑x - ⇑y)) i
        rw [Matrix.mulVec_sub]; simp,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm_sq : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(x - y))‖ ^ 2 ≤
        (⨆ i, hG.1.eigenvalues i) ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_mulVec_sq_eq_sum_eigenvalues hG.1 (x - y), ← sum_repr_sq_eq_norm_sq hG.1 (x - y),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hG.eigenvalues_pos i).le
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i) 2) (sq_nonneg _)
    have hL_op_nn : 0 ≤ ⨆ i, hG.1.eigenvalues i := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact (hG.eigenvalues_pos ⟨0, hn⟩).le.trans
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (⟨0, hn⟩ : Fin n))
    have hnorm_le : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (G *ᵥ ⇑(x - y))‖ ≤
        (⨆ i, hG.1.eigenvalues i) * ‖x - y‖ :=
      (Real.le_sqrt_of_sq_le (by simpa [mul_pow] using hnorm_sq)).trans_eq
        (Real.sqrt_sq (mul_nonneg hL_op_nn (norm_nonneg _)))
    dsimp only [L]; linarith
  have hsc_near : ∀ r > 0, IsStronglyConvexNearMin (ridgeLsObj A b lam) r μ := fun r hr ↦ by
    refine isStronglyConvexNearMin_iff.2 ⟨hr, by positivity, ?_, fun x _ y _ a b_c ha hb hab ↦
      hsc.2 (mem_univ x) (mem_univ y) ha hb hab⟩
    intro x hx y hy a b_c ha hb hab
    simp only [Set.mem_ofPred_eq, hset_ridge, Metric.infDist_singleton, dist_eq_norm] at hx hy ⊢
    calc ‖(a • x + b_c • y) - xStar‖
        = ‖a • (x - xStar) + b_c • (y - xStar)‖ := by
          rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      _ ≤ ‖a • (x - xStar)‖ + ‖b_c • (y - xStar)‖ := norm_add_le _ _
      _ = a * ‖x - xStar‖ + b_c * ‖y - xStar‖ := by
          simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b_c * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]
  have hqg_G : ∀ r > 0, HasQuadGrowth (ridgeLsObj A b lam) r μ_G L := fun r hr ↦ by
    rcases hasQuadGrowth_iff.1 (hqgQ r hr) with ⟨_, _, _, hbounds⟩
    refine hasQuadGrowth_iff.2 ⟨hr, by linarith, hμG_le_L, fun x hx ↦ ?_⟩
    have hxQ : Metric.infDist x (globalMinimizers (quadFormObj G b' ((1 / 2 : ℝ) * ‖b‖ ^ 2))) ≤
        r := by rw [hset_ridge] at hx; rwa [hsetQ, ← hxStar_eq]
    obtain ⟨hl, hu⟩ := hbounds x hxQ
    rw [hset_ridge, Metric.infDist_singleton, dist_eq_norm]
    rw [hsetQ, ← hxStar_eq, Metric.infDist_singleton, dist_eq_norm] at hl hu
    rw [hval_ridge, ridgeLsObj_eq_two_mul_quadForm]
    dsimp only [μ_G, L]; exact ⟨by linarith, by linarith⟩
  have hqg_lam : ∀ r > 0, HasQuadGrowth (ridgeLsObj A b lam) r μ L := fun r hr ↦ by
    rcases hasQuadGrowth_iff.1 (hqg_G r hr) with ⟨_, _, _, hbounds⟩
    refine hasQuadGrowth_iff.2 ⟨hr, by positivity, hμ_le_μG.trans hμG_le_L, fun x hx ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hbounds x hx
    exact ⟨(mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hμ_le_μG two_pos.le) (sq_nonneg _)).trans hl, hu⟩
  exact ⟨hsc, hμ_le_μG, hμG_le_L, hset_ridge, hsmooth, hsc_near, hqg_G, hqg_lam⟩

end RegularizedLeastSquares

/-! ### 4. Example 4: Double-Well Potential -/
section DoubleWellPotential

/-- Double-well potential `((x₀)² - 1)²` on `ℝ¹`. -/
def doubleWellObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ((x 0) ^ 2 - 1) ^ 2

lemma doubleWellObj_def :
    doubleWellObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ ((x 0) ^ 2 - 1) ^ 2 := by rfl

@[simp, grind =] lemma doubleWellObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    doubleWellObj x = ((x 0) ^ 2 - 1) ^ 2 := by rfl

/-- `globalMinVal doubleWellObj = 0`. -/
theorem doubleWellObj_globalMinVal : globalMinVal doubleWellObj = 0 := by
  refine le_antisymm ?_ (le_globalMinVal fun x ↦ by rw [doubleWellObj_apply]; positivity)
  have h1 : doubleWellObj (EuclideanSpace.single 0 1) = 0 := by simp [doubleWellObj_apply]
  exact (globalMinVal_le ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by rw [doubleWellObj_apply]; positivity⟩
    (EuclideanSpace.single 0 1)).trans h1.le

/-- `globalMinimizers doubleWellObj = {-e₀, e₀}`. -/
theorem doubleWellObj_globalMinimizers :
    globalMinimizers doubleWellObj =
      {-EuclideanSpace.single (0 : Fin 1) 1, EuclideanSpace.single (0 : Fin 1) 1} := by
  ext x
  simp only [mem_globalMinimizers_iff, doubleWellObj_apply, doubleWellObj_globalMinVal,
    sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hx | hx)
    · right; ext i; fin_cases i; simp [hx]
    · left; ext i; fin_cases i; simp [hx]
  · rintro (rfl | rfl) <;> simp

private lemma infDist_doubleWell_eq (x : EuclideanSpace ℝ (Fin 1)) :
    Metric.infDist x (globalMinimizers doubleWellObj) = min |x 0 + 1| |x 0 - 1| := by
  rw [doubleWellObj_globalMinimizers]
  have hne : ({-EuclideanSpace.single (0 : Fin 1) 1, EuclideanSpace.single (0 : Fin 1) 1} :
      Set (EuclideanSpace ℝ (Fin 1))).Nonempty := Set.insert_nonempty _ _
  have h1 : ‖x - -EuclideanSpace.single (0 : Fin 1) 1‖ = |x 0 + 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sub_neg_eq_add]
  have h2 : ‖x - EuclideanSpace.single (0 : Fin 1) 1‖ = |x 0 - 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  refine le_antisymm ?_ ((Metric.le_infDist hne).2 fun y hy ↦ ?_)
  · exact le_min
      ((Metric.infDist_le_dist_of_mem (Set.mem_insert _ _)).trans_eq (by rw [dist_eq_norm, h1]))
      ((Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem _ rfl)).trans_eq
        (by rw [dist_eq_norm, h2]))
  · rcases hy with rfl | rfl
    · rw [dist_eq_norm, h1]; exact min_le_left _ _
    · rw [dist_eq_norm, h2]; exact min_le_right _ _

/-- Repaired local quadratic growth `(D)` for `doubleWellObj` on radius `r = 1 / 5` with
`c₁ = 4`, `c₂ = 10` (`2 d² ≤ f(x) ≤ 5 d²`). -/
theorem doubleWellObj_hasQuadGrowth : HasQuadGrowth doubleWellObj (1 / 5 : ℝ) 4 10 := by
  refine hasQuadGrowth_iff.2 ⟨by norm_num, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  rw [doubleWellObj_globalMinVal, sub_zero, doubleWellObj_apply, infDist_doubleWell_eq x]
  rw [infDist_doubleWell_eq x] at hx
  rcases min_le_iff.1 hx with hneg | hpos
  · have hle : |x 0 + 1| ≤ |x 0 - 1| := by
      have h1 : x 0 ≤ -4 / 5 := by linarith [(abs_le.1 hneg).2]
      have h2 : 9 / 5 ≤ |x 0 - 1| := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    rw [min_eq_left hle, sq_abs]
    have habs := abs_le.1 hneg
    have hbox : (81 / 25 : ℝ) ≤ (x 0 - 1) ^ 2 ∧ (x 0 - 1) ^ 2 ≤ 121 / 25 := by
      constructor <;> nlinarith
    rw [show ((x 0) ^ 2 - 1) ^ 2 = (x 0 - 1) ^ 2 * (x 0 + 1) ^ 2 by ring]
    constructor <;> nlinarith [sq_nonneg (x 0 + 1)]
  · have hle : |x 0 - 1| ≤ |x 0 + 1| := by
      have h1 : 4 / 5 ≤ x 0 := by linarith [(abs_le.1 hpos).1]
      have h2 : 9 / 5 ≤ |x 0 + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    rw [min_eq_right hle, sq_abs]
    have habs := abs_le.1 hpos
    have hbox : (81 / 25 : ℝ) ≤ (x 0 + 1) ^ 2 ∧ (x 0 + 1) ^ 2 ≤ 121 / 25 := by
      constructor <;> nlinarith
    rw [show ((x 0) ^ 2 - 1) ^ 2 = (x 0 + 1) ^ 2 * (x 0 - 1) ^ 2 by ring]
    constructor <;> nlinarith [sq_nonneg (x 0 - 1)]

/-- Erratum counterexample (`main.tex:1751`): at `x = 1.4 • e₀` (`|x₀ - 1| = 0.4`),
`doubleWellObj x = 0.9216 > 0.8 = 5 * infDist x M ^ 2`. -/
theorem exists_doubleWell_radius_pointFour_fails :
    ∃ x : EuclideanSpace ℝ (Fin 1),
      |x 0 - 1| ≤ (2 / 5 : ℝ) ∧
      Metric.infDist x (globalMinimizers doubleWellObj) = (2 / 5 : ℝ) ∧
      (5 : ℝ) * Metric.infDist x (globalMinimizers doubleWellObj) ^ 2 < doubleWellObj x := by
  refine ⟨(7 / 5 : ℝ) • EuclideanSpace.single 0 1, ?_⟩
  have hx0 : ((7 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 7 / 5 := by simp
  have hdist : Metric.infDist ((7 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1)
      (globalMinimizers doubleWellObj) = 2 / 5 := by rw [infDist_doubleWell_eq, hx0]; norm_num
  refine ⟨by rw [hx0]; norm_num, hdist, by rw [hdist, doubleWellObj_apply, hx0]; norm_num⟩

end DoubleWellPotential

/-! ### 7. Example 7: Trigonometric / Periodic Cosine Landscape -/
section PeriodicCosine

/-- Periodic cosine objective `1 - cos(x₀)` on `ℝ¹`. -/
def cosObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - Real.cos (x 0)

lemma cosObj_def :
    cosObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (x 0) := by rfl

@[simp, grind =] lemma cosObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cosObj x = 1 - Real.cos (x 0) := by rfl

/-- `globalMinVal cosObj = 0`. -/
theorem cosObj_globalMinVal : globalMinVal cosObj = 0 := by
  refine le_antisymm ?_ (le_globalMinVal fun x ↦ by
    rw [cosObj_apply]; linarith [Real.cos_le_one (x 0)])
  have h0 : cosObj 0 = 0 := by simp [cosObj_apply]
  exact (globalMinVal_le ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by
    rw [cosObj_apply]; linarith [Real.cos_le_one (x 0)]⟩ 0).trans h0.le

/-- `globalMinimizers cosObj = {x | ∃ k : ℤ, x 0 = 2 * k * π}`. -/
theorem cosObj_globalMinimizers :
    globalMinimizers cosObj =
      {x : EuclideanSpace ℝ (Fin 1) | ∃ k : ℤ, x 0 = 2 * (k : ℝ) * Real.pi} := by
  ext x
  simp only [mem_globalMinimizers_iff, cosObj_apply, cosObj_globalMinVal, sub_eq_zero,
    eq_comm (a := (1 : ℝ)), Real.cos_eq_one_iff, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

/-- `cosObj` satisfies `(A1)` globally with `fLow = 0`, `fHigh = 2`. -/
theorem cosObj_isNiceObj : IsNiceObj cosObj 0 2 := by
  refine isNiceObj_iff.2 ⟨?_, fun x ↦ ?_, cosObj_globalMinVal.symm⟩
  · rw [cosObj_def]
    exact continuous_const.sub (Real.continuous_cos.comp
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous))
  · rw [cosObj_apply]
    exact ⟨by linarith [Real.cos_le_one (x 0)], by linarith [Real.neg_one_le_cos (x 0)]⟩

/-- Local two-sided quadratic growth `(D)` for `cosObj` at radius `1` with `c₁ = 1/4`, `c₂ = 1`. -/
theorem cosObj_hasQuadGrowth : HasQuadGrowth cosObj 1 (1 / 4 : ℝ) 1 := by
  refine hasQuadGrowth_iff.2 ⟨one_pos, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  have hMne : (globalMinimizers cosObj).Nonempty :=
    ⟨0, by rw [cosObj_globalMinimizers]; exact ⟨0, by simp⟩⟩
  obtain ⟨z, hzM, hxz⟩ := (Metric.infDist_lt_iff hMne).1 (by linarith :
    Metric.infDist x (globalMinimizers cosObj) < 3 / 2)
  rw [cosObj_globalMinimizers] at hzM
  rcases hzM with ⟨k, hk⟩
  have hzx_abs : |x 0 - 2 * (k : ℝ) * Real.pi| < 3 / 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one] at hxz
    simpa [Real.norm_eq_abs, hk, Real.sqrt_sq_eq_abs] using hxz
  have hinf_eq :
      Metric.infDist x (globalMinimizers cosObj) = |x 0 - 2 * (k : ℝ) * Real.pi| := by
    refine le_antisymm ?_ ((Metric.le_infDist hMne).2 fun y hy ↦ ?_)
    · refine (Metric.infDist_le_dist_of_mem (by
        rw [cosObj_globalMinimizers]; exact ⟨k, hk⟩)).trans_eq ?_
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, hk, Real.sqrt_sq_eq_abs]
    · rw [cosObj_globalMinimizers] at hy
      rcases hy with ⟨m, hm⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, hm]
      by_cases hmk : m = k
      · rw [hmk]
      · have hpi : 3 < Real.pi := Real.pi_gt_three
        have hmk1 : (1 : ℝ) ≤ |(m : ℝ) - k| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmk)
        have hsep : 2 * Real.pi ≤ |2 * (k : ℝ) * Real.pi - 2 * (m : ℝ) * Real.pi| := by
          rw [show 2 * (k : ℝ) * Real.pi - 2 * (m : ℝ) * Real.pi =
              (-(2 * Real.pi)) * ((m : ℝ) - k) by ring, abs_mul, abs_neg,
            abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith
        have htri : |2 * (k : ℝ) * Real.pi - 2 * (m : ℝ) * Real.pi| ≤
            |x 0 - 2 * (k : ℝ) * Real.pi| + |x 0 - 2 * (m : ℝ) * Real.pi| := by
          rw [abs_sub_comm (x 0) (2 * (k : ℝ) * Real.pi)]
          exact abs_sub_le (2 * (k : ℝ) * Real.pi) (x 0) (2 * (m : ℝ) * Real.pi)
        linarith
  rw [cosObj_globalMinVal, sub_zero, cosObj_apply, hinf_eq]
  rw [hinf_eq] at hx
  set u := x 0 - 2 * (k : ℝ) * Real.pi
  have hcos : 1 - Real.cos (x 0) = 2 * Real.sin (u / 2) ^ 2 := by
    have hshift : x 0 = u + (k : ℤ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hshift, Real.cos_add_int_mul_two_pi, show Real.cos u = Real.cos (2 * (u / 2)) by ring_nf,
      Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [hcos]
  have habs_sin : |Real.sin (u / 2)| = Real.sin (|u| / 2) := by
    have hnn : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → 0 ≤ Real.sin t := fun t ht0 htpi ↦
      Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi
    rcases le_total 0 u with hu | hu
    · have hpos : 0 ≤ Real.sin (u / 2) := hnn (u / 2) (by linarith)
        (by linarith [Real.pi_gt_three, (abs_le.1 hx).2])
      rw [abs_of_nonneg hu, abs_of_nonneg hpos]
    · have hneg' : Real.sin (u / 2) ≤ 0 := by
        have hp := hnn (-(u / 2)) (by linarith)
          (by linarith [Real.pi_gt_three, (abs_le.1 hx).1])
        rw [Real.sin_neg] at hp; linarith
      rw [abs_of_nonpos hu, abs_of_nonpos hneg', show -u / 2 = -(u / 2) by ring, Real.sin_neg]
  have hu2_le : |u| / 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_ub : Real.sin (|u| / 2) ≤ |u| / 2 := Real.sin_le (by positivity)
  have hsin_lb : (2 / Real.pi) * (|u| / 2) ≤ Real.sin (|u| / 2) :=
    Real.mul_le_sin (by positivity) hu2_le
  have hsq_ub : Real.sin (u / 2) ^ 2 ≤ (|u| / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), habs_sin]
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos])) hsin_ub 2
  have hsq_lb : ((2 / Real.pi) * (|u| / 2)) ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), habs_sin]
    exact pow_le_pow_left₀ (by positivity) hsin_lb 2
  have hpi4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hpi_inv : (1 / 16 : ℝ) ≤ 1 / Real.pi ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos Real.pi_pos) hpi4.le
  constructor
  · have h1 : 2 * ((1 / 16 : ℝ) * |u| ^ 2) ≤ 2 * ((1 / Real.pi ^ 2) * |u| ^ 2) := by gcongr
    have h2 : 2 * ((2 / Real.pi) * (|u| / 2)) ^ 2 ≤ 2 * Real.sin (u / 2) ^ 2 := by gcongr
    have heq1 : (1 / 4 : ℝ) / 2 * |u| ^ 2 = 2 * ((1 / 16 : ℝ) * |u| ^ 2) := by ring
    have heq2 : 2 * ((1 / Real.pi ^ 2) * |u| ^ 2) = 2 * ((2 / Real.pi) * (|u| / 2)) ^ 2 := by
      ring
    linarith
  · have h3 : 2 * Real.sin (u / 2) ^ 2 ≤ 2 * (|u| / 2) ^ 2 := by gcongr
    linarith

end PeriodicCosine

section SemiconcaveWitness

/-- Unconditional `EuclideanSpace ℝ (Fin 2)` joint witness satisfying `(A1)` (`IsNiceObj`),
`(A2)` (`HasMinimizer`), `(A3)` (`HasEnergyGap`), compact minimizers, `(D)` (`HasQuadGrowth`),
and global `1`-semiconcavity (`TauCeti.IsSemiConcaveOn 1 univ f`), using
`f = truncObj (quadFormObj 1 0 0) 2`. -/
theorem exists_nice_gap_quadGrowth_isSemiConcave_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := truncObj (quadFormObj 1 0 0) 2
    IsNiceObj f 0 2 ∧
      HasMinimizer f ∧
      IsCompact (globalMinimizers f) ∧
      (∃ γ, HasEnergyGap f γ) ∧
      HasQuadGrowth f 1 1 1 ∧
      TauCeti.IsSemiConcaveOn 1 Set.univ f := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := quadFormObj 1 0 0
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := truncObj g 2
  have hg_eq : ∀ z : EuclideanSpace ℝ (Fin 2), g z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := fun z ↦ by
    simp [g, quadFormObj_apply]
  have hg_cont : Continuous g := by
    have : g = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := funext hg_eq
    rw [this]; fun_prop
  have hg_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨z, rfl⟩; rw [hg_eq]; positivity⟩
  have hg_minval : globalMinVal g = 0 := le_antisymm
    ((globalMinVal_le hg_bdd 0).trans_eq (by rw [hg_eq, norm_zero]; ring))
    (le_globalMinVal fun z ↦ by rw [hg_eq]; positivity)
  have hg_minset : globalMinimizers g = {0} := by
    ext z
    simp [mem_globalMinimizers_iff, hg_minval, hg_eq]
  have hg_min : HasMinimizer g := hasMinimizer_iff.2 ⟨0, by simp [hg_minset]⟩
  have hg_sub : globalMinimizers g ⊆ Metric.closedBall 0 1 := by
    rw [hg_minset]; intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz; simp
  have hg_far : ∀ z : EuclideanSpace ℝ (Fin 2), 2 ≤ ‖z‖ → 2 ≤ g z := fun z hz ↦ by
    rw [hg_eq]
    have h4 : (4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    linarith
  have hg_qg : HasQuadGrowth g 1 1 1 := hasQuadGrowth_iff.2 ⟨one_pos, one_pos, le_rfl, fun z _ ↦ by
    rw [hg_minset, hg_minval, Metric.infDist_singleton, dist_zero_right, hg_eq, sub_zero]
    exact ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨_, _, hnice, hmin_f, hcomp_f, hgap_f, hqg_f⟩ :=
    truncObj_preserves_nice_gap_quadGrowth hg_cont hg_bdd hg_min hg_sub
      (by linarith : globalMinVal g < 2) hg_far hg_qg
  rw [hg_minval] at hnice hqg_f
  have hmin_r : min (1 : ℝ) √(2 * (2 - 0) / 1) = 1 := by norm_num
  rw [hmin_r] at hqg_f
  have hg_conv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 -
      g z) := by
    have hzero : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - g z) = 0 := by
      ext z; simp [hg_eq z]
    rw [hzero]; exact convexOn_const 0 convex_univ
  have hg_sc : TauCeti.IsSemiConcaveOn 1 Set.univ g :=
    (TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).2 hg_conv
  have hconst_sc : TauCeti.IsSemiConcaveOn 1 Set.univ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ))
    :=
    (TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).2 (by
      have hconv_quad : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := convex_univ
      refine ⟨hconv_quad, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
        have h1 := norm_add_sq_real (a • x) (b • y)
        have h2 := norm_sub_sq_real x y
        simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
        have ha1 : a ^ 2 + a * b = a := by nlinarith
        have hb1 : b ^ 2 + a * b = b := by nlinarith
        nlinarith
      have hdrop : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
      simp only [smul_eq_mul]
      linarith)
  have hf_sc : TauCeti.IsSemiConcaveOn 1 Set.univ f := by
    have hf_min_eq : f = fun z ↦ min (g z) ((fun _ ↦ (2 : ℝ)) z) := rfl
    rw [hf_min_eq]
    rw [TauCeti.isSemiConcaveOn_iff] at hg_sc hconst_sc ⊢
    intro z hz
    by_cases hle : g z ≤ 2
    · obtain ⟨p, hp⟩ := hg_sc z hz
      refine ⟨p, fun y hy ↦ ?_⟩
      have hpy := hp y hy
      have hz_eq : min (g z) 2 = g z := min_eq_left hle
      have hy_le : min (g y) 2 ≤ g y := min_le_left _ _
      linarith
    · obtain ⟨p, hp⟩ := hconst_sc z hz
      refine ⟨p, fun y hy ↦ ?_⟩
      have hpy := hp y hy
      have hz_eq : min (g z) 2 = 2 := min_eq_right (not_le.1 hle).le
      have hy_le : min (g y) 2 ≤ 2 := min_le_right _ _
      linarith
  exact ⟨hnice, hmin_f, hcomp_f, hgap_f, hqg_f, hf_sc⟩

end SemiconcaveWitness

section VariationalJointWitness

/-- Unconditional `EuclideanSpace ℝ (Fin 2)` joint witness simultaneously inhabiting `IsHolderObj`,
`HasValuePL`, `HasShiftedValuePL`, `IsOptimalCtrl`, `IsQuasiOptCtrl`, and
`IsSampledQuasiOptCtrl` together with inter-sample a.e. quasi-optimality and positive rate `θ`. -/
theorem exists_holder_valuePL_sampled_opt_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ 10000 * (|Real.sin (z 0)| + |Real.sin (z 1)|)
    let x : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi / 2, Real.pi / 2]
    let τ : ℕ → ℝ := fun i ↦ (i : ℝ)
    IsHolderObj f 0 20000 20000 1 ∧
      HasValuePL 1 400 10 f ∧
      HasShiftedValuePL 1 400 10 f ∧
      ∃ α : ℝ → EuclideanSpace ℝ (Fin 2),
        IsOptimalCtrl 1 400 f x α ∧
        IsQuasiOptCtrl 1 400 f x α 0 0 ∧
        IsSampledQuasiOptCtrl 1 400 10 f x α τ 1 1 1 ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          shiftedCostFunctional 1 f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) ≤
            (1 + ((1 : ℝ) / 2) * Real.exp (-10 * 1)) *
              shiftedValueFun 1 400 f (ctrlTrajectory x α t)) ∧
        0 < (10 : ℝ) - 1 - 10 * (((1 : ℝ) / 2) * Real.exp (-10 * 1)) -
          Real.log (1 + ((1 : ℝ) / 2) * Real.exp (-10 * 1)) / 1 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ 10000 * (|Real.sin (z 0)| + |Real.sin (z 1)|)
  let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi / 2, Real.pi / 2]
  let τ : ℕ → ℝ := fun i ↦ (i : ℝ)
  have hcont : Continuous f := by
    change Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      10000 * (|Real.sin (z 0)| + |Real.sin (z 1)|)
    fun_prop
  have hb : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ f z ∧ f z ≤ 20000 := fun z ↦ by
    refine ⟨mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _)), ?_⟩
    have h0 : |Real.sin (z 0)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : |Real.sin (z 1)| ≤ 1 := Real.abs_sin_le_one _
    dsimp only [f]; linarith
  have hf_nice : IsNiceObj f 0 20000 := isNiceObj_iff.2 ⟨hcont, hb, le_antisymm
    (le_globalMinVal fun z ↦ (hb z).1)
    (by
      have h0 : f 0 = 0 := by simp [f]
      exact h0 ▸ globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2), |z j| ≤ ‖z‖ := fun z j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hf_lip : ∀ z y : EuclideanSpace ℝ (Fin 2), |f z - f y| ≤ 20000 * ‖z - y‖ ^ (1 : ℝ) := by
    intro z y
    have hsin (a b : ℝ) : |(|Real.sin a| - |Real.sin b|)| ≤ |a - b| := by
      have h1 : |(|Real.sin a| - |Real.sin b|)| ≤ |Real.sin a - Real.sin b| :=
        abs_abs_sub_abs_le_abs_sub _ _
      have h2 : |Real.sin a - Real.sin b| ≤ |a - b| := by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul a b
      exact h1.trans h2
    have h0 : |(|Real.sin (z 0)| - |Real.sin (y 0)|)| ≤ ‖z - y‖ :=
      (hsin (z 0) (y 0)).trans (by simpa [PiLp.sub_apply] using hcoord (z - y) 0)
    have h1 : |(|Real.sin (z 1)| - |Real.sin (y 1)|)| ≤ ‖z - y‖ :=
      (hsin (z 1) (y 1)).trans (by simpa [PiLp.sub_apply] using hcoord (z - y) 1)
    have htri : |(|Real.sin (z 0)| + |Real.sin (z 1)|) - (|Real.sin (y 0)| + |Real.sin (y 1)|)| ≤
        |(|Real.sin (z 0)| - |Real.sin (y 0)|)| + |(|Real.sin (z 1)| - |Real.sin (y 1)|)| := by
      rw [show (|Real.sin (z 0)| + |Real.sin (z 1)|) - (|Real.sin (y 0)| + |Real.sin (y 1)|) =
        (|Real.sin (z 0)| - |Real.sin (y 0)|) + (|Real.sin (z 1)| - |Real.sin (y 1)|) by ring]
      exact abs_add_le _ _
    rw [Real.rpow_one, show f z - f y = 10000 * ((|Real.sin (z 0)| + |Real.sin (z 1)|) -
      (|Real.sin (y 0)| + |Real.sin (y 1)|)) by dsimp [f]; ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 10000)]
    linarith
  have hf_hol : IsHolderObj f 0 20000 20000 1 :=
    isHolderObj_iff.2 ⟨hf_nice, by norm_num, one_pos, le_rfl, hf_lip⟩
  have hPL : HasValuePL 1 400 10 f := by
    rw [hasValuePL_iff]
    refine ⟨one_pos, by norm_num, fun z ↦ ?_⟩
    let k0 : ℤ := Int.floor (z 0 / Real.pi + 1 / 2)
    let k1 : ℤ := Int.floor (z 1 / Real.pi + 1 / 2)
    let zStar : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(k0 : ℝ) * Real.pi, (k1 : ℝ) * Real.pi]
    let u0 := z 0 - (k0 : ℝ) * Real.pi
    let u1 := z 1 - (k1 : ℝ) * Real.pi
    have hu_le (a : ℝ) : |a / Real.pi - (Int.floor (a / Real.pi + 1 / 2) : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      have hfl1 : (Int.floor (a / Real.pi + 1 / 2) : ℝ) ≤ a / Real.pi + 1 / 2 := Int.floor_le _
      have hfl2 : a / Real.pi + 1 / 2 < (Int.floor (a / Real.pi + 1 / 2) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      exact ⟨by linarith, by linarith⟩
    have hdu_le (a : ℝ) :
        |a - (Int.floor (a / Real.pi + 1 / 2) : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      have heq : a - (Int.floor (a / Real.pi + 1 / 2) : ℝ) * Real.pi =
          (a / Real.pi - (Int.floor (a / Real.pi + 1 / 2) : ℝ)) * Real.pi := by
        field_simp [Real.pi_pos.ne']
      rw [heq, abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_right (hu_le a) Real.pi_pos.le]
    have hd0_pi : |u0| ≤ Real.pi / 2 := hdu_le (z 0)
    have hd1_pi : |u1| ≤ Real.pi / 2 := hdu_le (z 1)
    have hd0_2 : |u0| ≤ 2 := hd0_pi.trans (by linarith [Real.pi_lt_four])
    have hd1_2 : |u1| ≤ 2 := hd1_pi.trans (by linarith [Real.pi_lt_four])
    have hsin_coord (a : ℝ) (k : ℤ) (hpi : |a - (k : ℝ) * Real.pi| ≤ Real.pi / 2) :
        (1 / 2 : ℝ) * |a - (k : ℝ) * Real.pi| ≤ |Real.sin a| := by
      set u := a - (k : ℝ) * Real.pi
      have hs : |Real.sin a| = Real.sin |u| := by
        rw [show a = u + (k : ℝ) * Real.pi by dsimp [u]; ring, Real.sin_add_int_mul_pi, abs_mul,
          show |((-1 : ℝ) ^ k)| = 1 by simp [abs_zpow], one_mul]
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu
            (by linarith [abs_of_nonneg hu, Real.pi_pos]))]
        · have hu_eq : |u| = -u := abs_of_nonpos hu
          have hsin_neg : Real.sin u = -Real.sin (-u) := by rw [Real.sin_neg, neg_neg]
          rw [hu_eq, hsin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (neg_nonneg.2 hu) (by linarith [hu_eq, Real.pi_pos]))]
      rw [hs]
      have hj := Real.mul_le_sin (abs_nonneg u) hpi
      have hhalf : (1 / 2 : ℝ) * |u| ≤ 2 / Real.pi * |u| := mul_le_mul_of_nonneg_right
        ((div_le_div_iff₀ two_pos Real.pi_pos).2 (by linarith [Real.pi_lt_four])) (abs_nonneg u)
      linarith
    have hf_lb : 5000 * (|u0| + |u1|) ≤ f z := by
      have h0 := hsin_coord (z 0) k0 hd0_pi
      have h1 := hsin_coord (z 1) k1 hd1_pi
      dsimp only [f]; linarith
    have hnorm_le : ‖zStar - z‖ ≤ |u0| + |u1| := by
      have hsq : ‖zStar - z‖ ^ 2 = u0 ^ 2 + u1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, zStar, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        dsimp only [u0, u1]; ring
      have hle : ‖zStar - z‖ ^ 2 ≤ (|u0| + |u1|) ^ 2 := by
        nlinarith [abs_nonneg u0, abs_nonneg u1, sq_abs u0, sq_abs u1]
      exact (Real.le_sqrt_of_sq_le hle).trans_eq
        (Real.sqrt_sq (add_nonneg (abs_nonneg u0) (abs_nonneg u1)))
    have hd_le4 : ‖zStar - z‖ ≤ 4 := hnorm_le.trans (by linarith)
    let w : EuclideanSpace ℝ (Fin 2) := (100 : ℝ) • (zStar - z)
    have hw_norm : ‖w‖ ≤ 400 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hw_adm : IsAdmissibleCtrl 400 (fun _ : ℝ ↦ w) := IsAdmissibleCtrl.const hw_norm
    have h0_adm : IsAdmissibleCtrl 400 (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
      IsAdmissibleCtrl.zero (by norm_num)
    have hreach : ctrlTrajectory z (fun _ ↦ w) (1 / 100 : ℝ) = zStar := by
      rw [ctrlTrajectory_const]; dsimp only [w]; rw [smul_smul]; norm_num
    have hpw := costFunctional_piecewise (lam := 1) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 100)
      hf_nice z hw_adm h0_adm
    rw [hreach, costFunctional_zero_ctrl one_pos, div_one] at hpw
    have hfzStar : f zStar = 0 := by
      simp [f, zStar, Real.sin_int_mul_pi]
    rw [hfzStar, mul_zero, add_zero] at hpw
    have hhead_le : ∫ s in (0 : ℝ)..(1 / 100 : ℝ),
        ((1 / 2 : ℝ) * ‖w‖ ^ 2 + f (ctrlTrajectory z (fun _ ↦ w) s)) * Real.exp (-1 * s) ≤
        500 * (|u0| + |u1|) := by
      have hcont_int : Continuous fun s : ℝ ↦
          ((1 / 2 : ℝ) * ‖w‖ ^ 2 + f (ctrlTrajectory z (fun _ ↦ w) s)) * Real.exp (-1 * s) := by
        simp_rw [ctrlTrajectory_const]
        exact (continuous_const.add (hf_nice.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := (1 / 100 : ℝ))
        (50000 * (|u0| + |u1|))
      simp only [sub_zero, smul_eq_mul] at hconst
      have h500 : (1 / 100 : ℝ) * (50000 * (|u0| + |u1|)) = 500 * (|u0| + |u1|) := by ring
      rw [← h500, ← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont_int.intervalIntegrable _ _)
        intervalIntegrable_const fun s hs ↦ ?_
      have hexp1 : Real.exp (-1 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
      have hkin : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ 20000 * (|u0| + |u1|) := by
        have hwn : ‖w‖ ≤ 100 * (|u0| + |u1|) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith
        have hsum_le : |u0| + |u1| ≤ 4 := by linarith
        nlinarith [norm_nonneg w, sq_nonneg ‖w‖, add_nonneg (abs_nonneg u0) (abs_nonneg u1)]
      have hpot : f (ctrlTrajectory z (fun _ ↦ w) s) ≤ 10000 * (|u0| + |u1|) := by
        rw [ctrlTrajectory_const]
        have hcoord0 : (z + s • w) 0 = (1 - 100 * s) * u0 + (k0 : ℝ) * Real.pi := by
          simp only [PiLp.add_apply, PiLp.smul_apply, w, PiLp.sub_apply, zStar,
            WithLp.equiv_symm_apply, Matrix.cons_val_zero, smul_eq_mul]
          dsimp only [u0]; ring
        have hcoord1 : (z + s • w) 1 = (1 - 100 * s) * u1 + (k1 : ℝ) * Real.pi := by
          simp only [PiLp.add_apply, PiLp.smul_apply, w, PiLp.sub_apply, zStar,
            WithLp.equiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
          dsimp only [u1]; ring
        have hsin_step (u : ℝ) (k : ℤ) :
            |Real.sin ((1 - 100 * s) * u + (k : ℝ) * Real.pi)| ≤ |u| := by
          rw [Real.sin_add_int_mul_pi, abs_mul,
            show |((-1 : ℝ) ^ k)| = 1 by simp [abs_zpow], one_mul]
          calc |Real.sin ((1 - 100 * s) * u)| ≤ |(1 - 100 * s) * u| := Real.abs_sin_le_abs
            _ = |1 - 100 * s| * |u| := abs_mul _ _
            _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right
                (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩) (abs_nonneg u)
            _ = |u| := one_mul |u|
        dsimp only [f]
        rw [hcoord0, hcoord1]
        linarith [hsin_step u0 k0, hsin_step u1 k1]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + f (ctrlTrajectory z (fun _ ↦ w) s) :=
        add_nonneg (by positivity) (hf_nice.le_apply _)
      nlinarith [Real.exp_pos (-1 * s)]
    have hval_le : valueFun 1 400 f z ≤ 500 * (|u0| + |u1|) :=
      (valueFun_le_costFunctional one_pos hf_nice
        (hw_adm.piecewise h0_adm (T := (1 / 100 : ℝ)))).trans (hpw.symm ▸ hhead_le)
    linarith [abs_nonneg u0, abs_nonneg u1]
  have hB : HasShiftedValuePL 1 400 10 f := hPL.to_shifted hf_nice le_rfl (by norm_num)
  obtain ⟨α, hopt⟩ := exists_isOptimalCtrl one_pos (by norm_num : (0 : ℝ) ≤ 400) hf_nice x
  have hq : IsQuasiOptCtrl 1 400 f x α 0 0 := hopt.isQuasiOptCtrl one_pos hf_nice
  have hsc : ∀ r ≥ 0, shiftedCostFunctional 1 f (ctrlTrajectory x α r) (fun s ↦ α (s + r)) =
      shiftedValueFun 1 400 f (ctrlTrajectory x α r) := fun r hr ↦ by
    have hcon := (bellmanMonotoneFun_const_iff_isOptimalCtrl one_pos hf_nice x hopt.admissible).2
      hopt 0 le_rfl r hr
    rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hr] at hcon
    have hsp := costFunctional_split one_pos hr hf_nice x hopt.admissible
    have htail_eq : costFunctional 1 f (ctrlTrajectory x α r) (fun s ↦ α (s + r)) =
        valueFun 1 400 f (ctrlTrajectory x α r) :=
      mul_left_cancel₀ (Real.exp_pos (-1 * r)).ne' (by linarith [hopt.cost_eq])
    rw [shiftedCostFunctional_eq_costFunctional_sub one_pos hf_nice _ (hopt.admissible.shift hr),
      shiftedValueFun_eq_valueFun_sub one_pos hopt.admissible.nonneg_bound hf_nice _, htail_eq]
  have hnn : ∀ r : ℝ, 0 ≤ shiftedValueFun 1 400 f (ctrlTrajectory x α r) :=
    fun r ↦ shiftedValueFun_nonneg one_pos (by norm_num) hf_nice _
  have h1le : (1 : ℝ) ≤ 1 + ((1 : ℝ) / 2) * Real.exp (-10 * 1) := by
    have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) * Real.exp (-10 * 1) := by positivity
    linarith
  have hsamp : IsSampledQuasiOptCtrl 1 400 10 f x α τ 1 1 1 := by
    rw [isSampledQuasiOptCtrl_iff]
    refine ⟨hopt.admissible, one_pos, one_pos, by simp [τ],
      fun i ↦ ⟨by dsimp [τ]; push_cast; linarith, by dsimp [τ]; push_cast; linarith⟩,
      fun i ↦ ?_⟩
    rw [hsc (τ i) (Nat.cast_nonneg i)]
    exact le_mul_of_one_le_left (hnn (τ i)) h1le
  have hae : ∀ᵐ t ∂volume.restrict (Ici 0),
      shiftedCostFunctional 1 f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) ≤
        (1 + ((1 : ℝ) / 2) * Real.exp (-10 * 1)) *
          shiftedValueFun 1 400 f (ctrlTrajectory x α t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [hsc t ht]
    exact le_mul_of_one_le_left (hnn t) h1le
  have hθ : 0 < (10 : ℝ) - 1 - 10 * (((1 : ℝ) / 2) * Real.exp (-10 * 1)) -
      Real.log (1 + ((1 : ℝ) / 2) * Real.exp (-10 * 1)) / 1 := by
    have hexp1 : Real.exp (-10 * 1 : ℝ) ≤ 1 / 10 := by
      have h10 : (10 : ℝ) ≤ Real.exp (10 : ℝ) := by linarith [Real.add_one_le_exp (10 : ℝ)]
      rw [show (-10 * 1 : ℝ) = -10 by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 10) (by positivity)).2 (by linarith)
    have hlog : Real.log (1 + ((1 : ℝ) / 2) * Real.exp (-10 * 1)) ≤
        ((1 : ℝ) / 2) * Real.exp (-10 * 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 +
        (1 / 2) * Real.exp (-10 * 1))
      linarith
    linarith
  exact ⟨hf_hol, hPL, hB, α, hopt, hq, hsamp, hae, hθ⟩

end VariationalJointWitness

end Papers.arxiv_2511_11122
end

