module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.AvlTopM
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Section 5.1 (Part 2): Dynamic Partition Approximate Farthest Neighbor (`thm:afn`)

This module completes the unconditional proof of **Theorem 14** (`thm:afn`, `main.tex`
lines 792–841) of `arXiv:2503.13409`, building on the top-`M` AVL query and merge primitives
in `Papers.arxiv_2503_13409.AvlTopM`:

1. **Pagh et al. (2017) parameters and single-copy analysis**: explicit threshold
   `t = √(2 log n) / α`, `L = ⌈log 4 / P(Z ≥ t)⌉₊ = O(√(log n) · n^{1/α²})`, `M = 4 L + 1`, and
   `K = ⌈3 log n / log 2⌉₊ = O(log n)`, with single-copy failure probability `≤ 1 / 2`
   (`afnQueryCopy_fail_le_half`) proved unconditionally via Gaussian tail bounds and Markov's
   inequality.
2. **Dynamic Partition AFN Data Structure (`DynamicAFNState`)**: maintains a dynamic partition
   `part : Partition n` (from `CslibFrontier.DataStructure.DisjointSet.Spec`) together with
   `K * L` top-`M` `AVLTree`s per cluster, supporting:
   - `afnInit` (`Initialize`): `O(K * L * n)` space and valid singleton invariant;
   - `afnQuery` (`Query`): `O(K * (L + M) * log(L + M)) = Õ(n^{1/α²})` AVL visits and
     `≤ 1 / n³` failure probability (`afnQuery_fail_le`) for every fixed cluster `S` and query `q`;
   - `afnMerge` (`Merge`): `O(K * L * min(|S_x|, |S_y|, M) * log M)` AVL visits while preserving
     the representation invariant and `≤ K * L * n` total space.
3. **Theorem 14 (`thm_afn`)**: combines all parameter, space, visit-count, and `≤ 1 / n³`
   error-probability guarantees under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2503_13409.afnThreshold`, `afnNumDirs`, `afnTopM`, `afnNumCopies`: explicit
  Pagh et al. (2017) parameters.
* `Papers.arxiv_2503_13409.DynamicAFNState`, `DynamicAFNState.Valid`,
  `DynamicAFNState.totalNodes`: dynamic partition AFN state, invariant, and space counter.
* `Papers.arxiv_2503_13409.afnInit`, `afnQuery`, `afnMerge`: the three data-structure
  operations of Theorem 14.

## Main results

* `Papers.arxiv_2503_13409.afnNumDirs_le`: quantitative upper bound `L = O(√(log n) n^{1/α²})`.
* `Papers.arxiv_2503_13409.afnQueryCopy_fail_le_half`: single-copy `≤ 1 / 2` failure bound.
* `Papers.arxiv_2503_13409.afnInit_valid`, `afnQuery_spec`, `afnMerge_spec`: operation specs.
* `Papers.arxiv_2503_13409.afnQuery_fail_le`: `K`-copy amplified `≤ 1 / n³` failure bound.
* `Papers.arxiv_2503_13409.thm_afn`: **Theorem 14 (`thm:afn`)**.
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.DataStructure Cslib.DataStructure.AVLTree Cslib.DataStructure.OrderedSet
open Cslib.DataStructure.DisjointSet
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Explicit Pagh et al. (2017) Parameters and Single-Copy Analysis -/

section PaghParams

/-- Projection threshold `t = √(2 log n) / α` in Pagh et al. (2017). -/
noncomputable def afnThreshold (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log n) / α

/-- Number of random Gaussian directions per independent copy:
`L = ⌈log 4 / P(Z ≥ t)⌉₊ = O(√(log n) * n^{1/α²})`. -/
noncomputable def afnNumDirs (n : ℕ) (α : ℝ) : ℕ :=
  ⌈Real.log 4 / (gaussianReal 0 1).real {z : ℝ | afnThreshold n α ≤ z}⌉₊

/-- Top-`M` truncation size per direction (`M = 4 * L + 1 = O(√(log n) * n^{1/α²})`). -/
noncomputable def afnTopM (n : ℕ) (α : ℝ) : ℕ :=
  4 * afnNumDirs n α + 1

/-- Number of independent copies for `≤ 1 / n³` amplification: `K = ⌈3 log n / log 2⌉₊`. -/
noncomputable def afnNumCopies (n : ℕ) : ℕ :=
  ⌈3 * Real.log n / Real.log 2⌉₊

/-- Explicit relation `afnTopM n α = 4 * afnNumDirs n α + 1`. -/
theorem afnTopM_eq (n : ℕ) (α : ℝ) : afnTopM n α = 4 * afnNumDirs n α + 1 := by rfl

/-- `afnTopM n α` is always at least `1`. -/
theorem one_le_afnTopM (n : ℕ) (α : ℝ) : 1 ≤ afnTopM n α := by
  rw [afnTopM_eq]; omega

/-- Upper bound `afnNumCopies n ≤ 3 * log n / log 2 + 1` for all `n ≥ 1`. -/
theorem afnNumCopies_le {n : ℕ} (hn : 1 ≤ n) :
    (afnNumCopies n : ℝ) ≤ 3 * Real.log n / Real.log 2 + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg (by exact_mod_cast hn))) (Real.log_pos one_lt_two).le)).le

/-- Upper bound `afnNumDirs n α ≤ log 4 * √(2π) * (√(2 log n) + α) * n^{1/α²} + 1` for all
`n ≥ 2` and `α > 1`. -/
theorem afnNumDirs_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    (afnNumDirs n α : ℝ) ≤
      Real.log 4 * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.log n) + α) *
        (n : ℝ) ^ (1 / α ^ 2) + 1 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
  have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.log n) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
  set t := afnThreshold n α
  have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
  have htail := gaussianReal_tail_ge t
  have hpdf_eq : gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-(1 / α ^ 2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    congr 1
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n)]
    congr 1
    dsimp only [t, afnThreshold]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    field_simp [(by linarith : α ≠ 0)]
  have hlow_pos : 0 < t / (t ^ 2 + 1) * gaussianPDFReal 0 1 t := by
    rw [hpdf_eq]; positivity
  have hp_pos : 0 < (gaussianReal 0 1).real {z : ℝ | t ≤ z} := hlow_pos.trans_le htail
  have hceil : (afnNumDirs n α : ℝ) ≤ Real.log 4 / (gaussianReal 0 1).real {z : ℝ | t ≤ z} + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hp_pos.le)).le
  have hinv_t : (t ^ 2 + 1) / t ≤ Real.sqrt (2 * Real.log n) + α := by
    have heq : (t ^ 2 + 1) / t = t + t⁻¹ := by field_simp [ht_pos.ne']
    rw [heq]
    have h1 : t ≤ Real.sqrt (2 * Real.log n) := div_le_self (by linarith) hα.le
    have h2 : t⁻¹ ≤ α := by
      dsimp only [t, afnThreshold]
      rw [inv_div]
      exact div_le_self (by linarith) hsqrt_ge1
    linarith
  have hdiv_le : Real.log 4 / (gaussianReal 0 1).real {z : ℝ | t ≤ z} ≤
      Real.log 4 * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.log n) + α) *
        (n : ℝ) ^ (1 / α ^ 2) := by
    calc Real.log 4 / (gaussianReal 0 1).real {z : ℝ | t ≤ z}
        ≤ Real.log 4 / (t / (t ^ 2 + 1) * gaussianPDFReal 0 1 t) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hlow_pos htail
      _ = Real.log 4 * ((t ^ 2 + 1) / t) * Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (1 / α ^ 2) := by
          rw [hpdf_eq, Real.rpow_neg (Nat.cast_nonneg n)]
          field_simp [ht_pos.ne', (by positivity : Real.sqrt (2 * Real.pi) ≠ 0),
            (by positivity : (n : ℝ) ^ (1 / α ^ 2) ≠ 0)]
      _ ≤ Real.log 4 * (Real.sqrt (2 * Real.log n) + α) * Real.sqrt (2 * Real.pi) *
            (n : ℝ) ^ (1 / α ^ 2) := by
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          gcongr
      _ = Real.log 4 * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.log n) + α) *
            (n : ℝ) ^ (1 / α ^ 2) := by ring
  linarith

/-- Single-copy Pagh et al. (2017) failure probability is at most `1 / 2` for every fixed nonempty
cluster `S ⊆ Fin n`, query `q ∈ ℝ^d`, `n ≥ 2`, `α > 1`. -/
theorem afnQueryCopy_fail_le_half {d n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (hS : S.Nonempty)
    (defaultPt : Fin n) (hdef : defaultPt ∈ S) (q : EuclideanSpace ℝ (Fin d))
    (treesOf : (Fin (afnNumDirs n α) → EuclideanSpace ℝ (Fin d)) →
      Fin (afnNumDirs n α) → AVLTree (ScoredPoint n))
    (htrees : ∀ a i,
      IsTopM (afnTopM n α) (S.image fun j ↦ toLex (⟪a i, pts j⟫, j)) (treesOf a i)) :
    let L := afnNumDirs n α
    let M := afnTopM n α
    let μ := Measure.pi fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    μ.real {a | ¬ IsApproxFarthestNeighbor α (S.image pts) q
        (pts (afnQueryCopy pts a M (treesOf a) q defaultPt).1)} ≤ 1 / 2 := by
  classical
  intro L M μ
  -- Pick `pstar ∈ S` maximizing `dist q (pts p)`.
  obtain ⟨pstar, hpstarS, hpstar_eq⟩ := Finset.exists_mem_eq_sup' hS (fun j ↦ Dist.dist q (pts j))
  set D : ℝ := Dist.dist q (pts pstar)
  have hD_max : ∀ j ∈ S, Dist.dist q (pts j) ≤ D := fun j hj ↦ by
    have := Finset.le_sup' (f := fun j ↦ Dist.dist q (pts j)) hj
    linarith [hpstar_eq]
  -- If `D = 0`, every point in `S` is an exact farthest neighbor with probability `1`.
  by_cases hD0 : D = 0
  · have hemp : {a : Fin L → EuclideanSpace ℝ (Fin d) |
        ¬ IsApproxFarthestNeighbor α (S.image pts) q
          (pts (afnQueryCopy pts a M (treesOf a) q defaultPt).1)} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hspec := afnQueryCopy_spec pts a S defaultPt hdef (treesOf a) (htrees a) q
      rw [isApproxFarthestNeighbor_iff]
      refine ⟨Finset.mem_image_of_mem pts hspec.1, fun x hx ↦ ?_⟩
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hx
      calc Dist.dist q (pts j) ≤ D := hD_max j hjS
        _ = 0 := hD0
        _ ≤ α * Dist.dist q (pts _) := mul_nonneg (by linarith) dist_nonneg
    rw [hemp, measureReal_empty]; norm_num
  -- Main case: `D > 0`.
  have hD_pos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set t := afnThreshold n α
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
  set p_hit : ℝ := (gaussianReal 0 1).real {z : ℝ | t ≤ z}
  have hp_hit_pos : 0 < p_hit := by
    have h1 := gaussianReal_tail_ge t
    have h2 : 0 < t / (t ^ 2 + 1) * gaussianPDFReal 0 1 t := by
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      positivity
    exact h2.trans_le h1
  set BadPts : Finset (Fin n) := S.filter fun j ↦ Dist.dist q (pts j) < D / α
  -- Failure event is contained in `Bad1 ∪ Bad2`, where:
  -- `Bad1 = {a | ∀ i, ⟪a i, pts pstar - q⟫ < t * D}`,
  -- `Bad2 = {a | M ≤ #{(i, j) ∈ Fin L × BadPts | t * D ≤ ⟪a i, pts j - q⟫}}`.
  set Bad1 : Set (Fin L → EuclideanSpace ℝ (Fin d)) :=
    Set.pi Set.univ fun _ : Fin L ↦ {v | ⟪v, pts pstar - q⟫ < t * D}
  let badCount : (Fin L → EuclideanSpace ℝ (Fin d)) → ℕ := fun a ↦
    ∑ i : Fin L, (BadPts.filter fun j ↦ t * D ≤ ⟪a i, pts j - q⟫).card
  set Bad2 : Set (Fin L → EuclideanSpace ℝ (Fin d)) := {a | M ≤ badCount a}
  have hsub : {a : Fin L → EuclideanSpace ℝ (Fin d) |
      ¬ IsApproxFarthestNeighbor α (S.image pts) q
        (pts (afnQueryCopy pts a M (treesOf a) q defaultPt).1)} ⊆ Bad1 ∪ Bad2 := by
    intro a hfail
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    simp only [Bad1, Set.mem_univ_pi, Set.mem_ofPred_eq, not_forall, not_lt] at h1
    obtain ⟨i_star, hi_star⟩ := h1
    simp only [Bad2, Set.mem_ofPred_eq, not_le] at h2
    have hspec := afnQueryCopy_spec pts a S defaultPt hdef (treesOf a) (htrees a) q
    set best := (afnQueryCopy pts a M (treesOf a) q defaultPt).1
    set vis := (afnQueryCopy pts a M (treesOf a) q defaultPt).2.1
    apply hfail
    rw [isApproxFarthestNeighbor_iff]
    refine ⟨Finset.mem_image_of_mem pts hspec.1, fun x hx ↦ ?_⟩
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hx
    suffices hgood : D / α ≤ Dist.dist q (pts best) by
      have h1 := (div_le_iff₀ (by linarith : 0 < α)).mp hgood
      calc Dist.dist q (pts j) ≤ D := hD_max j hjS
        _ ≤ Dist.dist q (pts best) * α := h1
        _ = α * Dist.dist q (pts best) := mul_comm _ _
    by_cases hstar_in : (i_star, pstar) ∈ vis
    · have := (hspec.2.2.2.1 (i_star, pstar) hstar_in).2
      exact (div_le_self hD_pos.le hα.le).trans this
    · obtain ⟨hvis_len, hdom_star⟩ := hspec.2.2.2.2.1 i_star pstar hpstarS hstar_in
      -- Every `p ∈ vis` has `t * D ≤ ⟪a p.1, pts p.2 - q⟫`. If all `p ∈ vis` had `p.2 ∈ BadPts`,
      -- then `M = vis.length ≤ badCount a`, contradicting `badCount a < M`.
      have hex_good : ∃ p ∈ vis, p.2 ∉ BadPts := by
        by_contra hall_bad
        push Not at hall_bad
        let badSet : Finset (Fin L × Fin n) :=
          Finset.univ.sigma (fun i : Fin L ↦ BadPts.filter fun j ↦ t * D ≤ ⟪a i, pts j - q⟫)
            |>.map ⟨fun s ↦ (s.1, s.2), fun s₁ s₂ h ↦ by
              rcases s₁ with ⟨a₁, b₁⟩; rcases s₂ with ⟨a₂, b₂⟩
              simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩
        have hcard_bad : badSet.card = badCount a := by
          simp [badSet, badCount, Finset.card_map, Finset.card_sigma]
        have hvis_sub : vis.toFinset ⊆ badSet := by
          intro p hp
          have hp_mem := List.mem_toFinset.mp hp
          rw [Finset.mem_map]
          refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hall_bad p hp_mem,
              hi_star.trans (hdom_star p hp_mem)⟩⟩, rfl⟩
        have hle := Finset.card_le_card hvis_sub
        rw [List.toFinset_card_of_nodup hspec.2.1, hvis_len, hcard_bad] at hle
        omega
      obtain ⟨p, hp_vis, hp_good⟩ := hex_good
      have hpS := (hspec.2.2.2.1 p hp_vis).1
      have hp_dist : D / α ≤ Dist.dist q (pts p.2) := by
        simp only [BadPts, Finset.mem_filter, not_and, not_lt] at hp_good
        exact hp_good hpS
      exact hp_dist.trans (hspec.2.2.2.1 p hp_vis).2
  -- Bound `μ Bad1 ≤ 1 / 4`.
  have hBad1 : μ Bad1 ≤ ENNReal.ofReal (1 / 4) := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hv_ne : pts pstar - q ≠ 0 := by
      intro heq
      have : D = 0 := by
        dsimp only [D]; rw [dist_comm, dist_eq_norm, heq, norm_zero]
      exact hD0 this
    have hv_norm : ‖pts pstar - q‖ = D := by
      dsimp only [D]; rw [dist_comm, dist_eq_norm]
    have hmeas_single :
        MeasurableSet {v : EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪v, pts pstar - q⟫} :=
      measurableSet_le measurable_const
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, pts pstar - q⟫).measurable
    have hcompl_eq : {v : EuclideanSpace ℝ (Fin d) | ⟪v, pts pstar - q⟫ < t * D} =
        {v | t * D ≤ ⟪v, pts pstar - q⟫}ᶜ := by
      ext v; simp [not_le]
    have hsingle : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {v | ⟪v, pts pstar - q⟫ < t * D} = 1 - p_hit := by
      rw [hcompl_eq, probReal_compl_eq_one_sub hmeas_single, ← hv_norm,
        stdGaussian_inner_tail_eq hv_ne t]
    have hp_hit_le1 : p_hit ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hsingle_e : (stdGaussian (EuclideanSpace ℝ (Fin d)))
        {v | ⟪v, pts pstar - q⟫ < t * D} ≤ ENNReal.ofReal (1 - p_hit) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hsingle.le
    have hexp : (1 - p_hit) ^ L ≤ 1 / 4 := by
      have hL_ge : Real.log 4 / p_hit ≤ (L : ℝ) := Nat.le_ceil _
      have hLp : Real.log 4 ≤ (L : ℝ) * p_hit := by
        have := (div_le_iff₀ hp_hit_pos).mp hL_ge; linarith
      calc (1 - p_hit) ^ L
          ≤ (Real.exp (-p_hit)) ^ L :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p_hit)]) L
        _ = Real.exp (-((L : ℝ) * p_hit)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    calc (stdGaussian (EuclideanSpace ℝ (Fin d))) {v | ⟪v, pts pstar - q⟫ < t * D} ^ L
        ≤ (ENNReal.ofReal (1 - p_hit)) ^ L := pow_le_pow_left' hsingle_e L
      _ = ENNReal.ofReal ((1 - p_hit) ^ L) := (ENNReal.ofReal_pow (by linarith) L).symm
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hexp
  -- Bound `μ Bad2 ≤ 1 / 4` via Markov on `badCount` (`E[badCount] ≤ L`, `M = 4 * L + 1`).
  have hBad2 : μ Bad2 ≤ ENNReal.ofReal (1 / 4) := by
    have hbad_eq : ∀ a : Fin L → EuclideanSpace ℝ (Fin d),
        (badCount a : ℝ≥0∞) = ∑ i : Fin L, ∑ j ∈ BadPts,
          {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator 1 a := by
      intro a
      simp only [badCount, Nat.cast_sum, Finset.card_filter, Set.indicator_apply, Pi.one_apply,
        Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hmeas_ind : ∀ (i : Fin L) (j : Fin n),
        Measurable ({a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator
          (1 : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) := fun i j ↦ by
      refine measurable_const.indicator ?_
      have hc : Continuous fun a' : Fin L → EuclideanSpace ℝ (Fin d) ↦ ⟪a' i, pts j - q⟫ :=
        (continuous_apply i).inner continuous_const
      exact measurableSet_le measurable_const hc.measurable
    have hlint_bad : ∫⁻ a, (badCount a : ℝ≥0∞) ∂μ ≤ (L : ℝ≥0∞) := by
      simp_rw [hbad_eq]
      have hsum1 : ∀ (s : Finset (Fin L)),
          ∫⁻ a, (∑ i ∈ s, ∑ j ∈ BadPts,
            {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator 1 a) ∂μ =
          ∑ i ∈ s, ∫⁻ a, (∑ j ∈ BadPts,
            {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator
              1 a) ∂μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s' hi ih =>
          simp_rw [Finset.sum_insert hi]
          rw [lintegral_add_left (Finset.measurable_sum BadPts fun j _ ↦ hmeas_ind i j), ih]
      have hsum2 : ∀ (i : Fin L) (s : Finset (Fin n)),
          ∫⁻ a, (∑ j ∈ s,
            {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator 1 a) ∂μ =
          ∑ j ∈ s, ∫⁻ a,
            {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator
              1 a ∂μ := by
        intro i s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s' hj ih =>
          simp_rw [Finset.sum_insert hj]
          rw [lintegral_add_left (hmeas_ind i j), ih]
      rw [hsum1 Finset.univ]
      have hterm : ∀ (i : Fin L) (j : Fin n), j ∈ BadPts →
          ∫⁻ a, {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator 1 a
            ∂μ ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := fun i j hj ↦ by
        have hm_set : MeasurableSet {a' : Fin L → EuclideanSpace ℝ (Fin d) |
            t * D ≤ ⟪a' i, pts j - q⟫} :=
          measurableSet_le measurable_const
            ((continuous_apply i).inner continuous_const).measurable
        rw [lintegral_indicator_one hm_set]
        have hmp := measurePreserving_eval
          (fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i
        have hm_1 : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪v, pts j - q⟫} :=
          measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable
        have hpre : μ {a' | t * D ≤ ⟪a' i, pts j - q⟫} =
            stdGaussian (EuclideanSpace ℝ (Fin d)) {v | t * D ≤ ⟪v, pts j - q⟫} :=
          hmp.measure_preimage hm_1.nullMeasurableSet
        rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdist_lt : ‖pts j - q‖ ≤ D / α := by
          have := (Finset.mem_filter.mp hj).2
          rw [dist_comm, dist_eq_norm] at this
          exact this.le
        have htail_j := stdGaussian_inner_tail_le (pts j - q) (mul_pos ht_pos hD_pos)
          (div_pos hD_pos (by linarith)) hdist_lt
        refine htail_j.trans_eq ?_
        have hexp_eq : -((t * D / (D / α)) ^ 2) / 2 = -Real.log n := by
          dsimp only [t, afnThreshold]
          have h1 : Real.sqrt (2 * Real.log n) / α * D / (D / α) = Real.sqrt (2 * Real.log n) := by
            field_simp [hD_pos.ne', (by linarith : α ≠ 0)]
          rw [h1, Real.sq_sqrt (by linarith)]; ring
        rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity)]
      calc ∑ i : Fin L, ∫⁻ a, (∑ j ∈ BadPts,
              {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator 1 a) ∂μ
          = ∑ i : Fin L, ∑ j ∈ BadPts, ∫⁻ a,
              {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator
                1 a ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ hsum2 i BadPts
        _ ≤ ∑ _i : Fin L, ∑ _j ∈ BadPts, ENNReal.ofReal ((n : ℝ)⁻¹) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hterm i j hj
        _ = (L : ℝ≥0∞) * ((BadPts.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹)) := by
            have hcard_le : BadPts.card ≤ n := by
              calc BadPts.card ≤ Finset.univ.card := Finset.card_le_univ _
                _ = n := by simp
            gcongr
        _ = (L : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
              mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    have hmeas_bc : Measurable (fun a ↦ (badCount a : ℝ≥0∞)) := by
      have heq : (fun a ↦ (badCount a : ℝ≥0∞)) =
          fun a ↦ ∑ i : Fin L, ∑ j ∈ BadPts,
            {a' : Fin L → EuclideanSpace ℝ (Fin d) | t * D ≤ ⟪a' i, pts j - q⟫}.indicator 1 a :=
        funext hbad_eq
      rw [heq]
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hmeas_ind i j
    have hmarkov : (M : ℝ≥0∞) * μ Bad2 ≤ (L : ℝ≥0∞) := by
      have hset_eq : Bad2 = {a | (M : ℝ≥0∞) ≤ (badCount a : ℝ≥0∞)} := by
        ext a; simp [Bad2]
      rw [hset_eq]
      exact (mul_meas_ge_le_lintegral₀ hmeas_bc.aemeasurable (M : ℝ≥0∞)).trans hlint_bad
    have hM_pos : (0 : ℝ) < M := by dsimp only [M, afnTopM]; positivity
    have htoReal := ENNReal.toReal_mono (by simp : (L : ℝ≥0∞) ≠ ⊤) hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htoReal
    have hdiv : μ.real Bad2 ≤ (L : ℝ) / (M : ℝ) := by
      rw [Measure.real_def]
      exact (le_div_iff₀' hM_pos).mpr htoReal
    have hfrac : (L : ℝ) / (M : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]
      dsimp only [M, afnTopM]
      push_cast; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Bad2)]
    exact ENNReal.ofReal_le_ofReal (hdiv.trans hfrac)
  -- Union bound `μ (Bad1 ∪ Bad2) ≤ 1 / 4 + 1 / 4 = 1 / 2`.
  have hmeas_le : μ {a | ¬ IsApproxFarthestNeighbor α (S.image pts) q
      (pts (afnQueryCopy pts a M (treesOf a) q defaultPt).1)} ≤ ENNReal.ofReal (1 / 2) := by
    calc μ _ ≤ μ (Bad1 ∪ Bad2) := measure_mono hsub
      _ ≤ μ Bad1 + μ Bad2 := measure_union_le Bad1 Bad2
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hBad1 hBad2
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

end PaghParams

/-! ### Dynamic Partition AFN Data Structure and Theorem 14 (`thm:afn`) -/

section DynamicState

/-- **Dynamic Partition AFN Data Structure** (`thm:afn`, `main.tex` lines 792–840): maintains a
dynamic partition `part : Partition n` of `pts : Fin n → EuclideanSpace ℝ (Fin d)` together with,
for each cluster `S ∈ part.components` and each of the `K * L` random Gaussian directions
`dirs k i`, an `AVLTree (ScoredPoint n)` storing the top `min(|S|, M)` projected points of `S`. -/
structure DynamicAFNState (d n K L M : ℕ) where
  /-- Input point coordinates in `ℝ^d`. -/
  pts : Fin n → EuclideanSpace ℝ (Fin d)
  /-- `K` independent copies of `L` Gaussian projection vectors. -/
  dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d)
  /-- Current dynamic partition of `Fin n`. -/
  part : Partition n
  /-- Top-`M` AVL tree for each cluster `S`, copy `k`, and direction `i`. -/
  trees : Finset (Fin n) → Fin K → Fin L → AVLTree (ScoredPoint n)

/-- Representation invariant of `DynamicAFNState`: every active cluster `S ∈ st.part.components`
stores a valid top-`M` AVL tree for every copy `k` and direction `i`. -/
def DynamicAFNState.Valid {d n K L M : ℕ} (st : DynamicAFNState d n K L M) : Prop :=
  ∀ S ∈ st.part.components, ∀ (k : Fin K) (i : Fin L),
    IsTopM M (S.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)) (st.trees S k i)

/-- Component-wise top-`M` AVL invariant extracted from `DynamicAFNState.Valid`. -/
theorem DynamicAFNState.Valid.isTopM {d n K L M : ℕ} {st : DynamicAFNState d n K L M}
    (hv : st.Valid) {S : Finset (Fin n)} (hS : S ∈ st.part.components) (k : Fin K) (i : Fin L) :
    IsTopM M (S.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)) (st.trees S k i) :=
  hv S hS k i

/-- Total number of AVL tree nodes stored across all active clusters and all `K * L` directions. -/
def DynamicAFNState.totalNodes {d n K L M : ℕ} (st : DynamicAFNState d n K L M) : ℕ :=
  ∑ S ∈ st.part.components, ∑ k : Fin K, ∑ i : Fin L, (st.trees S k i).numNodes

/-- **Space invariant**: any valid `DynamicAFNState` stores at most `K * L * n` AVL tree nodes
across all active clusters (since active clusters are pairwise disjoint subsets of `Fin n`). -/
theorem DynamicAFNState.totalNodes_le {d n K L M : ℕ} {st : DynamicAFNState d n K L M}
    (hv : st.Valid) : st.totalNodes ≤ K * L * n := by
  have hsum_card : ∑ S ∈ st.part.components, S.card = n := by
    have hdisj : (st.part.components : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro S₁ h₁ S₂ h₂ hne
      obtain ⟨x₁, rfl⟩ := Partition.mem_components.mp h₁
      obtain ⟨x₂, rfl⟩ := Partition.mem_components.mp h₂
      have hrel : st.part.rel x₁ x₂ = false := by
        cases hr : st.part.rel x₁ x₂
        · rfl
        · exact absurd (Partition.classOf_eq_iff.mpr hr) hne
      exact Partition.disjoint_classOf_of_rel_eq_false hrel
    have hbiUnion : st.part.components.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨st.part.classOf x, Partition.classOf_mem_components st.part x,
        Partition.self_mem_classOf st.part x⟩
    calc ∑ S ∈ st.part.components, S.card
        = (st.part.components.biUnion id).card := (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hbiUnion]
      _ = n := by simp
  calc st.totalNodes
      ≤ ∑ S ∈ st.part.components, ∑ _k : Fin K, ∑ _i : Fin L, S.card := by
        refine Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun i _ ↦ ?_
        have htop := isTopM_iff.mp (hv S hS k i)
        rw [← card_elements htop.1.ordered, htop.2.2.1]
        exact (min_le_left _ _).trans Finset.card_image_le
    _ = ∑ S ∈ st.part.components, K * L * S.card := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp [Finset.sum_const, mul_assoc]
    _ = K * L * ∑ S ∈ st.part.components, S.card := (Finset.mul_sum _ _ _).symm
    _ = K * L * n := by rw [hsum_card]

/-- **`Initialize` (`thm:afn`, `main.tex` line 795)**: builds the singleton partition
`Partition.discrete n` with a 1-node AVL tree for each singleton `{x}` and each of the `K * L`
directions. -/
noncomputable def afnInit {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d)) : DynamicAFNState d n K L M where
  pts := pts
  dirs := dirs
  part := Partition.discrete n
  trees := fun S k i ↦
    match S.toList with
    | [x] => AVLTree.insert (toLex (⟪dirs k i, pts x⟫, x)) .nil
    | _ => .nil

/-- Point coordinates stored by `afnInit`. -/
theorem afnInit_pts {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :
    (afnInit (M := M) pts dirs).pts = pts := by rfl

/-- Projection directions stored by `afnInit`. -/
theorem afnInit_dirs {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :
    (afnInit (M := M) pts dirs).dirs = dirs := by rfl

/-- Initial partition stored by `afnInit` is `Partition.discrete n`. -/
theorem afnInit_part {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :
    (afnInit (M := M) pts dirs).part = Partition.discrete n := by rfl

/-- Copy-locality of `afnInit`: copy `k`'s trees depend only on `dirs k`. -/
theorem afnInit_trees_eq_of_eq {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    {dirs₁ dirs₂ : Fin K → Fin L → EuclideanSpace ℝ (Fin d)}
    {k : Fin K} (hk : dirs₁ k = dirs₂ k) (S : Finset (Fin n)) (i : Fin L) :
    (afnInit (M := M) pts dirs₁).trees S k i = (afnInit (M := M) pts dirs₂).trees S k i := by
  dsimp only [afnInit]
  cases S.toList with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rw [hk]
    | cons _ _ => rfl

/-- `afnInit` produces a valid `DynamicAFNState` (for `M ≥ 1`) with `totalNodes ≤ K * L * n`. -/
theorem afnInit_valid {d n K L M : ℕ} (hM : 1 ≤ M)
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :
    (afnInit (M := M) pts dirs).Valid ∧
    (afnInit (M := M) pts dirs).totalNodes ≤ K * L * n := by
  have hv : (afnInit (M := M) pts dirs).Valid := by
    intro S hS k i
    obtain ⟨x, rfl⟩ := Partition.mem_components.mp hS
    have hclass : (Partition.discrete n).classOf x = {x} := by
      ext y
      rw [Partition.mem_classOf, Partition.rel_discrete_eq_true, Finset.mem_singleton, eq_comm]
    dsimp only [afnInit]
    rw [hclass]
    simp only [Finset.toList_singleton, Finset.image_singleton]
    have hval := valid_insert (valid_nil (α := ScoredPoint n)) (toLex (⟪dirs k i, pts x⟫, x))
    have hel : (AVLTree.insert (toLex (⟪dirs k i, pts x⟫, x)) .nil).elements =
        {toLex (⟪dirs k i, pts x⟫, x)} := by
      simp [elements_insert, elements_nil]
    rw [isTopM_iff]
    refine ⟨hval, by rw [hel], by rw [hel]; simp [min_eq_left hM],
      fun _ _ y hy hyn ↦ absurd (hel.symm ▸ hy) hyn⟩
  exact ⟨hv, DynamicAFNState.totalNodes_le hv⟩

/-- **`Query` (`thm:afn`, `main.tex` line 796)**: runs `afnQueryCopy` across all `K` independent
copies on cluster `S` and returns the farthest candidate from `q` together with total AVL visits. -/
noncomputable def afnQuery {d n K L M : ℕ} (st : DynamicAFNState d n K L M)
    (S : Finset (Fin n)) (defaultPt : Fin n) (q : EuclideanSpace ℝ (Fin d)) : Fin n × ℕ :=
  (List.finRange K).foldl
    (fun acc k ↦
      let r := afnQueryCopy st.pts (st.dirs k) M (fun i ↦ st.trees S k i) q defaultPt
      let best := if Dist.dist q (st.pts acc.1) < Dist.dist q (st.pts r.1) then r.1 else acc.1
      (best, acc.2 + r.2.2))
    (defaultPt, 0)

/-- Deterministic membership, distance maximality across copies, and AVL-visit bound for
`afnQuery`. -/
theorem afnQuery_spec {d n K L M : ℕ} {st : DynamicAFNState d n K L M} (hv : st.Valid)
    {S : Finset (Fin n)} (hS : S ∈ st.part.components)
    (defaultPt : Fin n) (hdef : defaultPt ∈ S) (q : EuclideanSpace ℝ (Fin d)) :
    let r := afnQuery st S defaultPt q
    r.1 ∈ S ∧
    (∀ k : Fin K, Dist.dist q (st.pts (afnQueryCopy st.pts (st.dirs k) M
      (fun i ↦ st.trees S k i) q defaultPt).1) ≤ Dist.dist q (st.pts r.1)) ∧
    r.2 ≤ K * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1))) := by
  have hfold : ∀ (ks : List (Fin K)) (init : Fin n) (v : ℕ), init ∈ S →
      let r := ks.foldl
        (fun acc k ↦
          let s := afnQueryCopy st.pts (st.dirs k) M (fun i ↦ st.trees S k i) q defaultPt
          let best := if Dist.dist q (st.pts acc.1) < Dist.dist q (st.pts s.1) then s.1 else acc.1
          (best, acc.2 + s.2.2))
        (init, v)
      r.1 ∈ S ∧ Dist.dist q (st.pts init) ≤ Dist.dist q (st.pts r.1) ∧
      (∀ k ∈ ks, Dist.dist q (st.pts (afnQueryCopy st.pts (st.dirs k) M
        (fun i ↦ st.trees S k i) q defaultPt).1) ≤ Dist.dist q (st.pts r.1)) ∧
      r.2 ≤ v + ks.length * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1))) := by
    intro ks
    induction ks with
    | nil => intro init v hi; simp [hi]
    | cons k rest ih =>
      intro init v hi
      simp only [List.foldl_cons, List.length_cons]
      have hk := afnQueryCopy_spec st.pts (st.dirs k) S defaultPt hdef
        (fun i ↦ st.trees S k i) (hv S hS k) q
      set ck := afnQueryCopy st.pts (st.dirs k) M (fun i ↦ st.trees S k i) q defaultPt
      have hbest_in : (if Dist.dist q (st.pts init) < Dist.dist q (st.pts ck.1)
          then ck.1 else init) ∈ S := by split_ifs <;> [exact hk.1; exact hi]
      obtain ⟨h1, h2, h3, h4⟩ := ih _ (v + ck.2.2) hbest_in
      refine ⟨h1, ?_, ?_, ?_⟩
      · split_ifs at h2 ⊢ with hlt
        · exact hlt.le.trans h2
        · exact h2
      · intro k' hk'
        rcases List.mem_cons.mp hk' with rfl | hmem
        · split_ifs at h2 ⊢ with hlt
          · exact h2
          · exact (not_lt.mp hlt).trans h2
        · exact h3 k' hmem
      · have h5 := hk.2.2.2.2.2
        dsimp only at h4 ⊢
        have hmul : (rest.length + 1) *
              ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1))) =
            rest.length * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1))) +
              (L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by ring
        omega
  obtain ⟨h1, _, h3, h4⟩ := hfold (List.finRange K) defaultPt 0 hdef
  dsimp only [afnQuery]
  refine ⟨h1, fun k ↦ h3 k (List.mem_finRange k), ?_⟩
  simpa using h4

/-- **`Merge` (`thm:afn`, `main.tex` line 797)**: merges the two disjoint clusters containing `x`
and `y` by inserting elements of the smaller cluster's AVL tree into the larger cluster's AVL tree
across all `K * L` directions. Returns `(newState, totalMergeVisits)`. -/
noncomputable def afnMerge {d n K L M : ℕ} (st : DynamicAFNState d n K L M) (x y : Fin n) :
    DynamicAFNState d n K L M × ℕ :=
  let Sx := st.part.classOf x
  let Sy := st.part.classOf y
  let small := if Sx.card ≤ Sy.card then Sx else Sy
  let large := if Sx.card ≤ Sy.card then Sy else Sx
  let merged : Fin K → Fin L → AVLTree (ScoredPoint n) × ℕ :=
    fun k i ↦ avlMergeTrunc M (st.trees small k i) (st.trees large k i)
  let visits : ℕ := ∑ k : Fin K, ∑ i : Fin L, (merged k i).2
  let st' : DynamicAFNState d n K L M := {
    pts := st.pts
    dirs := st.dirs
    part := st.part.merge x y
    trees := Function.update st.trees (Sx ∪ Sy) (fun k i ↦ (merged k i).1)
  }
  (st', visits)

/-- Copy-locality of `afnMerge`: if two states share the same partition and agree on all trees
for copy `k`, then their merged states also agree on all trees for copy `k`. -/
theorem afnMerge_trees_eq_of_eq {d n K L M : ℕ}
    {st₁ st₂ : DynamicAFNState d n K L M} {k : Fin K}
    (hpart : st₁.part = st₂.part)
    (htrees : ∀ S i, st₁.trees S k i = st₂.trees S k i)
    (x y : Fin n) (S : Finset (Fin n)) (i : Fin L) :
    (afnMerge st₁ x y).1.trees S k i = (afnMerge st₂ x y).1.trees S k i := by
  dsimp only [afnMerge]
  rw [hpart]
  by_cases hS : S = st₂.part.classOf x ∪ st₂.part.classOf y
  · subst hS
    simp only [Function.update_self, htrees]
  · simp only [Function.update_of_ne hS, htrees]

/-- `afnMerge` preserves `Valid`, keeps `totalNodes ≤ K * L * n`, updates `part` to
`st.part.merge x y`, and executes at most
`K * L * min (min |S_x| |S_y|) M * (6 * log₂(M + 2))` AVL node visits. -/
theorem afnMerge_spec {d n K L M : ℕ} (hM : 1 ≤ M)
    {st : DynamicAFNState d n K L M} (hv : st.Valid) {x y : Fin n}
    (hdisj : st.part.rel x y = false) :
    let r := afnMerge st x y
    r.1.pts = st.pts ∧
    r.1.dirs = st.dirs ∧
    r.1.part = st.part.merge x y ∧
    r.1.Valid ∧
    r.1.totalNodes ≤ K * L * n ∧
    r.2 ≤ K * L * min (min (st.part.classOf x).card (st.part.classOf y).card) M *
      (6 * Nat.log 2 (M + 2)) := by
  classical
  set Sx := st.part.classOf x
  set Sy := st.part.classOf y
  have hSx_mem : Sx ∈ st.part.components := Partition.classOf_mem_components st.part x
  have hSy_mem : Sy ∈ st.part.components := Partition.classOf_mem_components st.part y
  have hdisjS : Disjoint Sx Sy := Partition.disjoint_classOf_of_rel_eq_false hdisj
  have hclass_merge : ∀ z : Fin n,
      (st.part.merge x y).classOf z =
        if st.part.rel z x = true ∨ st.part.rel z y = true then Sx ∪ Sy
        else st.part.classOf z := fun z ↦ by
    ext w
    rw [Partition.mem_classOf, Partition.rel_merge_eq_true]
    split_ifs with hxy
    · rw [Finset.mem_union, Partition.mem_classOf, Partition.mem_classOf]
      rcases hxy with hzx | hzy
      · constructor
        · rintro (hzw | ⟨_, hyw⟩ | ⟨_, hxw⟩)
          · exact Or.inl (st.part.trans (st.part.symm hzx) hzw)
          · exact Or.inr hyw
          · exact Or.inl hxw
        · rintro (hxw | hyw)
          · exact Or.inl (st.part.trans hzx hxw)
          · exact Or.inr (Or.inl ⟨hzx, hyw⟩)
      · constructor
        · rintro (hzw | ⟨_, hyw⟩ | ⟨_, hxw⟩)
          · exact Or.inr (st.part.trans (st.part.symm hzy) hzw)
          · exact Or.inr hyw
          · exact Or.inl hxw
        · rintro (hxw | hyw)
          · exact Or.inr (Or.inr ⟨hzy, hxw⟩)
          · exact Or.inl (st.part.trans hzy hyw)
    · push Not at hxy
      rw [Partition.mem_classOf]
      constructor
      · rintro (hzw | ⟨hzx, _⟩ | ⟨hzy, _⟩)
        · exact hzw
        · exact absurd hzx hxy.1
        · exact absurd hzy hxy.2
      · exact Or.inl
  -- Prove `IsTopM` for the merged trees and bound the merge visits.
  set small := if Sx.card ≤ Sy.card then Sx else Sy
  set large := if Sx.card ≤ Sy.card then Sy else Sx
  have hsmall_union : small ∪ large = Sx ∪ Sy := by
    dsimp only [small, large]; split_ifs
    · rfl
    · exact Finset.union_comm Sy Sx
  have hsmall_disj : Disjoint small large := by
    dsimp only [small, large]; split_ifs
    · exact hdisjS
    · exact hdisjS.symm
  have hsmall_card : small.card = min Sx.card Sy.card := by
    dsimp only [small]; split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hsmall_mem : small ∈ st.part.components := by
    dsimp only [small]; split_ifs <;> assumption
  have hlarge_mem : large ∈ st.part.components := by
    dsimp only [large]; split_ifs <;> assumption
  have hmerged : ∀ (k : Fin K) (i : Fin L),
      let m := avlMergeTrunc M (st.trees small k i) (st.trees large k i)
      IsTopM M ((Sx ∪ Sy).image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)) m.1 ∧
      m.2 ≤ min (min Sx.card Sy.card) M * (6 * Nat.log 2 (M + 2)) := fun k i ↦ by
    have hdisj_img : Disjoint
        (small.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j))
        (large.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp ha2
      have hidx : j₁ = j₂ := by
        have := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) heq
        simpa using this.symm
      subst hidx
      exact Finset.disjoint_left.mp hsmall_disj hj₁ hj₂
    have hm := avlMergeTrunc_spec hM hdisj_img (hv small hsmall_mem k i) (hv large hlarge_mem k i)
    have himg_union : (small.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)) ∪
        (large.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)) =
        (Sx ∪ Sy).image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j) := by
      rw [← Finset.image_union, hsmall_union]
    have hcard_img : (small.image fun j ↦ toLex (⟪st.dirs k i, st.pts j⟫, j)).card =
        min Sx.card Sy.card := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) h; simpa using this), hsmall_card]
    rw [himg_union, hcard_img] at hm
    exact hm
  have hval' : (afnMerge st x y).1.Valid := by
    intro C hC k i
    obtain ⟨z, rfl⟩ := Partition.mem_components.mp hC
    dsimp only [afnMerge]
    rw [hclass_merge z]
    by_cases hxy : st.part.rel z x = true ∨ st.part.rel z y = true
    · simp only [hxy, ↓reduceIte]
      rw [show st.part.classOf x ∪ st.part.classOf y = Sx ∪ Sy from rfl, Function.update_self]
      exact (hmerged k i).1
    · simp only [hxy, ↓reduceIte]
      push Not at hxy
      have hne : st.part.classOf z ≠ Sx ∪ Sy := fun heq ↦ by
        have hx_in : x ∈ st.part.classOf z :=
          heq ▸ Finset.mem_union_left Sy (Partition.self_mem_classOf st.part x)
        exact hxy.1 (Partition.mem_classOf.mp hx_in)
      rw [Function.update_of_ne hne]
      exact hv (st.part.classOf z) (Partition.classOf_mem_components st.part z) k i
  have hvis : (afnMerge st x y).2 ≤
      K * L * min (min Sx.card Sy.card) M * (6 * Nat.log 2 (M + 2)) := by
    dsimp only [afnMerge]
    calc ∑ k : Fin K, ∑ i : Fin L, (avlMergeTrunc M (st.trees small k i) (st.trees large k i)).2
        ≤ ∑ _k : Fin K, ∑ _i : Fin L, min (min Sx.card Sy.card) M * (6 * Nat.log 2 (M + 2)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ (hmerged k i).2
      _ = K * L * min (min Sx.card Sy.card) M * (6 * Nat.log 2 (M + 2)) := by
          simp [Finset.sum_const]; ring
  exact ⟨rfl, rfl, rfl, hval', DynamicAFNState.totalNodes_le hval', hvis⟩

/-- **`≤ 1 / n³` failure probability of `afnQuery`** (`thm:afn`, `main.tex` line 801):
for any fixed nonempty cluster `S ⊆ Fin n`, query `q ∈ ℝ^d`, `n ≥ 2`, `α > 1`, and any
valid state construction `stateOf dirs` depending on the random Gaussian directions
`dirs : Fin K → Fin L → ℝ^d` (such as `afnInit` followed by any deterministic sequence of merges
producing `S`), `afnQuery` fails to return an `α`-AFN of `q` in `S` with probability at most
`1 / n³`. -/
theorem afnQuery_fail_le {d n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (hS : S.Nonempty) (defaultPt : Fin n) (hdef : defaultPt ∈ S)
    (q : EuclideanSpace ℝ (Fin d))
    (stateOf : (Fin (afnNumCopies n) → Fin (afnNumDirs n α) → EuclideanSpace ℝ (Fin d)) →
      DynamicAFNState d n (afnNumCopies n) (afnNumDirs n α) (afnTopM n α))
    (hpts : ∀ dirs, (stateOf dirs).pts = pts)
    (hdirs : ∀ dirs, (stateOf dirs).dirs = dirs)
    (hvalid : ∀ dirs, (stateOf dirs).Valid)
    (hS_comp : ∀ dirs, S ∈ (stateOf dirs).part.components)
    (hcopy_indep : ∀ (k : Fin (afnNumCopies n)),
      ∃ f : (Fin (afnNumDirs n α) → EuclideanSpace ℝ (Fin d)) →
        Fin (afnNumDirs n α) → AVLTree (ScoredPoint n),
        (∀ a i, IsTopM (afnTopM n α) (S.image fun j ↦ toLex (⟪a i, pts j⟫, j)) (f a i)) ∧
        ∀ dirs i, (stateOf dirs).trees S k i = f (dirs k) i) :
    let K := afnNumCopies n
    let L := afnNumDirs n α
    let μ : Measure (Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    μ.real {dirs | ¬ IsApproxFarthestNeighbor α (S.image pts) q
        (pts (afnQuery (stateOf dirs) S defaultPt q).1)} ≤
      ((n : ℝ) ^ 3)⁻¹ := by
  classical
  intro K L μ
  choose f hf_top hf_eq using hcopy_indep
  let M := afnTopM n α
  let μcopy : Measure (Fin L → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let BadCopy : Fin K → Set (Fin L → EuclideanSpace ℝ (Fin d)) := fun k ↦
    {a | ¬ IsApproxFarthestNeighbor α (S.image pts) q
      (pts (afnQueryCopy pts a M (f k a) q defaultPt).1)}
  have hsub : {dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d) |
      ¬ IsApproxFarthestNeighbor α (S.image pts) q
        (pts (afnQuery (stateOf dirs) S defaultPt q).1)} ⊆
      Set.pi Set.univ BadCopy := by
    intro dirs hfail k _ hk_good
    apply hfail
    have hq := afnQuery_spec (hvalid dirs) (hS_comp dirs) defaultPt hdef q
    have hcopy_eq : afnQueryCopy (stateOf dirs).pts ((stateOf dirs).dirs k) M
        (fun i ↦ (stateOf dirs).trees S k i) q defaultPt =
        afnQueryCopy pts (dirs k) M (f k (dirs k)) q defaultPt := by
      simp only [hpts dirs, hdirs dirs, hf_eq]
    have hdist_le :
        Dist.dist q (pts (afnQueryCopy pts (dirs k) M (f k (dirs k)) q defaultPt).1) ≤
        Dist.dist q (pts (afnQuery (stateOf dirs) S defaultPt q).1) := by
      have h1 := hq.2.1 k
      rw [hcopy_eq, hpts dirs] at h1
      exact h1
    rw [isApproxFarthestNeighbor_iff]
    refine ⟨Finset.mem_image_of_mem pts hq.1, fun x hx ↦ ?_⟩
    exact ((isApproxFarthestNeighbor_iff.mp hk_good).2 x hx).trans
      (mul_le_mul_of_nonneg_left hdist_le (by linarith))
  have hsingle : ∀ k : Fin K, μcopy (BadCopy k) ≤ ENNReal.ofReal (1 / 2) := fun k ↦ by
    have h1 := afnQueryCopy_fail_le_half hn hα pts S hS defaultPt hdef q (f k) (hf_top k)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μcopy (BadCopy k))]
    exact ENNReal.ofReal_le_ofReal h1
  have hpow : (1 / 2 : ℝ) ^ K ≤ ((n : ℝ) ^ 3)⁻¹ := by
    have hK_ge : 3 * Real.log n / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hKlog : 3 * Real.log n ≤ (K : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hK_ge; linarith
    have heq1 : (1 / 2 : ℝ) ^ K = Real.exp (-((K : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two]
    have heq2 : ((n : ℝ) ^ 3)⁻¹ = Real.exp (-(3 * Real.log n)) := by
      rw [Real.exp_neg, show 3 * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [heq1, heq2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmeas_le : μ {dirs | ¬ IsApproxFarthestNeighbor α (S.image pts) q
      (pts (afnQuery (stateOf dirs) S defaultPt q).1)} ≤ ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := by
    calc μ _ ≤ μ (Set.pi Set.univ BadCopy) := measure_mono hsub
      _ = ∏ k : Fin K, μcopy (BadCopy k) := Measure.pi_pi _ _
      _ ≤ ∏ _k : Fin K, ENNReal.ofReal (1 / 2) :=
          Finset.prod_le_prod fun k _ ↦ hsingle k
      _ = (ENNReal.ofReal (1 / 2)) ^ K := by simp
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := (ENNReal.ofReal_pow (by norm_num) K).symm
      _ ≤ ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := ENNReal.ofReal_le_ofReal hpow
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Theorem 14 (`thm:afn`, `main.tex` lines 792–802)**: unconditional dynamic partition
`α`-Approximate Farthest Neighbor data structure on `n ≥ 2` points in `ℝ^d` (`α > 1`), with:
1. Parameters `L = afnNumDirs n α ≤ log 4 * √(2π) * (√(2 log n) + α) * n^{1/α²} + 1`,
   `M = 4 * L + 1`, and `K = ⌈3 log n / log 2⌉₊ = O(log n)`;
2. **`Initialize`** (`afnInit`): valid singleton partition, space `≤ K * L * n = Õ(n^{1+1/α²})`;
3. **`Query`** (`afnQuery`): visits `≤ K * (L + M) * (6 log₂(L + 1) + 4 log₂(M + 1)) = Õ(n^{1/α²})`
   AVL nodes and fails with probability `≤ 1 / n³` for every fixed cluster `S` and query `q`;
4. **`Merge`** (`afnMerge`): preserves validity and `≤ K * L * n` space, using at most
   `K * L * min(|S_x|, |S_y|, M) * (6 log₂(M + 2)) = Õ(n^{1/α²} * min(|S_x|, |S_y|, n^{1/α²}))`
   AVL node visits. -/
theorem thm_afn {d n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    let K := afnNumCopies n
    let L := afnNumDirs n α
    let M := afnTopM n α
    let μ : Measure (Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    ((L : ℝ) ≤ Real.log 4 * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.log n) + α) *
      (n : ℝ) ^ (1 / α ^ 2) + 1) ∧
    (M = 4 * L + 1) ∧
    ((K : ℝ) ≤ 3 * Real.log n / Real.log 2 + 1) ∧
    -- Initialize & space
    (∀ dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d),
      (afnInit (M := M) pts dirs).Valid ∧
      (afnInit (M := M) pts dirs).totalNodes ≤ K * L * n) ∧
    -- Merge validity, space & time
    (∀ (st : DynamicAFNState d n K L M), st.Valid → ∀ x y : Fin n, st.part.rel x y = false →
      (afnMerge st x y).1.Valid ∧
      (afnMerge st x y).1.totalNodes ≤ K * L * n ∧
      (afnMerge st x y).2 ≤
        K * L * min (min (st.part.classOf x).card (st.part.classOf y).card) M *
          (6 * Nat.log 2 (M + 2))) ∧
    -- Query time
    (∀ (st : DynamicAFNState d n K L M), st.Valid →
      ∀ S ∈ st.part.components, ∀ defaultPt ∈ S, ∀ q : EuclideanSpace ℝ (Fin d),
        (afnQuery st S defaultPt q).1 ∈ S ∧
        (afnQuery st S defaultPt q).2 ≤
          K * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)))) ∧
    -- Query `≤ 1 / n³` failure probability for any fixed cluster `S` and query `q`
    (∀ (S : Finset (Fin n)), S.Nonempty → ∀ (defaultPt : Fin n), defaultPt ∈ S →
      ∀ (q : EuclideanSpace ℝ (Fin d))
        (stateOf : (Fin K → Fin L → EuclideanSpace ℝ (Fin d)) → DynamicAFNState d n K L M),
      (∀ dirs, (stateOf dirs).pts = pts) →
      (∀ dirs, (stateOf dirs).dirs = dirs) →
      (∀ dirs, (stateOf dirs).Valid) →
      (∀ dirs, S ∈ (stateOf dirs).part.components) →
      (∀ k : Fin K, ∃ f : (Fin L → EuclideanSpace ℝ (Fin d)) → Fin L → AVLTree (ScoredPoint n),
        (∀ a i, IsTopM M (S.image fun j ↦ toLex (⟪a i, pts j⟫, j)) (f a i)) ∧
        ∀ dirs i, (stateOf dirs).trees S k i = f (dirs k) i) →
      μ.real {dirs | ¬ IsApproxFarthestNeighbor α (S.image pts) q
          (pts (afnQuery (stateOf dirs) S defaultPt q).1)} ≤ ((n : ℝ) ^ 3)⁻¹) := by
  intro K L M μ
  have hM1 : 1 ≤ M := one_le_afnTopM n α
  refine ⟨afnNumDirs_le hn hα, afnTopM_eq n α, afnNumCopies_le (by omega),
    fun dirs ↦ afnInit_valid hM1 pts dirs,
    fun st hv x y hrel ↦ by
      have hm := afnMerge_spec hM1 hv hrel
      exact ⟨hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩,
    fun st hv S hS defaultPt hdef q ↦ by
      have hq := afnQuery_spec hv hS defaultPt hdef q
      exact ⟨hq.1, hq.2.2⟩,
    fun S hS defaultPt hdef q stateOf hpts hdirs hval hSc hdep ↦
      afnQuery_fail_le hn hα pts S hS defaultPt hdef q stateOf hpts hdirs hval hSc hdep⟩

end DynamicState

end Papers.arxiv_2503_13409
