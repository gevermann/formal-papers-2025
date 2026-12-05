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

public import Papers.arxiv_2503_13409.BallCarvingGeom
public import Papers.arxiv_2503_13409.Defs
public import Papers.arxiv_2503_13409.HighLevelApprox
public import CslibFrontier.DataStructure.NearNeighbor.LSH
public import CslibFrontier.Probability.LocalitySensitiveHash.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Probability.LocalitySensitiveHash.PStable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Locality-Sensitive Hashing and Unconditional Andoni–Indyk Ball Carving

This module formalizes:

1. The $(\rho, c, R)$-LSH definition (`IsRhoLSH`, `main.tex` lines 574–583) on top of
   `Cslib.Probability.IsLocalitySensitive` and `Cslib.Probability.measureCollisionProb`.
2. A formal refutation (`not_exists_exact_lsh_fin3`) of the literal finite-$n$
   $(1/c^2, c, R)$-LSH existence claim (`main.tex` lines 585–588) on the 3-point Euclidean set
   `{0, 1, 2} ⊆ ℝ` (`n = 3, c = 2, R = 1, ρ = 1/4`) via Charikar's collision triangle inequality.
3. A complete, unconditional formalization of the Andoni–Indyk (FOCS 2006) ball-carving Euclidean
   LSH (`andoniIndykHash`, `andoniIndykMeasure`) under standard Lean axioms, achieving exponent
   $\rho \le 1/c^2 + \varepsilon$ for every $c > 1$, $R > 0$, and $\varepsilon > 0$, with
   $O_{c,\varepsilon}(d \log n)$ evaluation cost per point under AND-amplification.

## Main definitions

* `Papers.arxiv_2503_13409.IsRhoLSH`: $(\rho, c, R)$-LSH family for an $n$-point metric space.
* `Papers.arxiv_2503_13409.ballCarvingHash`, `ballCarvingMeasure`: $U$-layer shifted $4w$-grid
  ball-carving hash in $\mathbb{R}^t$.
* `Papers.arxiv_2503_13409.gaussProj`, `andoniIndykHash`, `andoniIndykMeasure`: combined
  Euclidean LSH in $\mathbb{R}^d$.

## Main results

* `Papers.arxiv_2503_13409.not_exists_exact_lsh_fin3`: no $(1/4, 2, 1)$-LSH exists on
  `{0, 1, 2} ⊆ ℝ`.
* `Papers.arxiv_2503_13409.exists_ballCarvingLSH`: single-draw $(R, cR, p_1, p_2)$-sensitivity
  with $\rho(p_1, p_2) \le 1/c^2 + \varepsilon$.
* `Papers.arxiv_2503_13409.exists_andHash_ballCarvingLSH`: AND-amplified collision bounds and
  $O_{c,\varepsilon}(d \log n)$ evaluation cost for all $n \ge 1$.
* `Papers.arxiv_2503_13409.exists_isRhoLSH_eventually`: literal `IsRhoLSH` with exponent
  $1/c^2 + \varepsilon$ for all sufficiently large $n$.
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.Probability Cslib.DataStructure.NearNeighbor MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

/-! ### Definition of $(\rho, c, R)$-LSH and Small-$n$ Refutation -/

/-- **$(\rho, c, R)$-LSH family** (`main.tex` lines 574–583): a keyed hash family `hash` with
probability seed measure `seed` over a metric space `X` of size parameter `n` such that points at
distance `≤ R` collide with probability at least `n ^ (-ρ)` and points at distance `≥ c * R`
collide with probability at most `n⁻¹`. -/
def IsRhoLSH {ι X Y : Type*} [MeasurableSpace ι] [PseudoMetricSpace X]
    (seed : Measure ι) (hash : ι → X → Y) (n : ℕ) (ρ c R : ℝ) : Prop :=
  IsLocalitySensitive (measureCollisionProb seed hash)
    (fun x y ↦ dist x y ≤ R) (fun x y ↦ c * R ≤ dist x y)
    ((n : ℝ) ^ (-ρ)) ((n : ℝ)⁻¹)

/-- Near-pair collision lower bound of a `(\rho, c, R)`-LSH family. -/
theorem IsRhoLSH.near_le {ι X Y : Type*} [MeasurableSpace ι] [PseudoMetricSpace X]
    {seed : Measure ι} {hash : ι → X → Y} {n : ℕ} {ρ c R : ℝ}
    (h : IsRhoLSH seed hash n ρ c R) {x y : X} (hxy : dist x y ≤ R) :
    (n : ℝ) ^ (-ρ) ≤ measureCollisionProb seed hash x y :=
  IsLocalitySensitive.le_of_near h x y hxy

/-- Far-pair collision upper bound of a `(\rho, c, R)`-LSH family. -/
theorem IsRhoLSH.far_le {ι X Y : Type*} [MeasurableSpace ι] [PseudoMetricSpace X]
    {seed : Measure ι} {hash : ι → X → Y} {n : ℕ} {ρ c R : ℝ}
    (h : IsRhoLSH seed hash n ρ c R) {x y : X} (hxy : c * R ≤ dist x y) :
    measureCollisionProb seed hash x y ≤ (n : ℝ)⁻¹ :=
  IsLocalitySensitive.le_of_far h x y hxy

/-- **Small-$n$ refutation of literal `main.tex` lines 585–588**: on the 3-point Euclidean space
`Pts012` (`{0, 1, 2} ⊆ ℝ`, `n = 3`) with `c = 2`, `R = 1`, and `ρ = 1/c² = 1/4`, no probability
measure `seed` and hash family `hash` with measurable collision events can form a
`(1/4, 2, 1)`-LSH. Indeed, Charikar's triangle inequality forces `1 - 1/3 ≤ 2 * (1 - 3^(-1/4))`,
i.e. `3^(-1/4) ≤ 2/3`, contradicting `16 < 27`. -/
theorem not_exists_exact_lsh_fin3 {ι Y : Type*} [MeasurableSpace ι]
    (seed : Measure ι) [IsProbabilityMeasure seed] (hash : ι → Pts012 → Y)
    (hmeas : ∀ x y : Pts012, MeasurableSet {i | hash i x = hash i y}) :
    ¬ IsRhoLSH seed hash 3 (1 / 4 : ℝ) 2 1 := by
  intro hLSH
  let p0 : Pts012 := ⟨0, ⟨0, rfl⟩⟩
  let p1 : Pts012 := ⟨1, ⟨1, rfl⟩⟩
  let p2 : Pts012 := ⟨2, ⟨2, rfl⟩⟩
  have hd01 : dist p0 p1 ≤ (1 : ℝ) := by change |((0 : ℝ) - 1)| ≤ 1; norm_num
  have hd12 : dist p1 p2 ≤ (1 : ℝ) := by change |((1 : ℝ) - 2)| ≤ 1; norm_num
  have hd02 : (2 : ℝ) * 1 ≤ dist p0 p2 := by change 2 * 1 ≤ |((0 : ℝ) - 2)|; norm_num
  have h01 : ((3 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ measureCollisionProb seed hash p0 p1 :=
    hLSH.near_le hd01
  have h12 : ((3 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ measureCollisionProb seed hash p1 p2 :=
    hLSH.near_le hd12
  have h02 : measureCollisionProb seed hash p0 p2 ≤ ((3 : ℕ) : ℝ)⁻¹ :=
    hLSH.far_le hd02
  have htri := measureCollisionProb_triangle seed hash (hmeas p0 p1) (hmeas p1 p2) (hmeas p0 p2)
  have hpow_le : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 / 3 : ℝ) := by
    norm_num at h01 h12 h02
    linarith
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have h4 : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) :=
    pow_le_pow_left₀ hpos hpow_le 4
  have hlhs : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = (3 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hlhs] at h4
  norm_num at h4

/-! ### $U$-Layer Shifted $4w$-Lattice Ball-Carving Hash in $\mathbb{R}^t$ -/

/-- **$U$-layer ball-carving hash** in `ℝ^t`: returns the first layer `j : Fin U` and grid cell
`k : Fin t → ℤ` whose open ball `B(4w * k + ss j, w)` contains `x`, or `none` if none of the `U`
layers captures `x`. -/
noncomputable def ballCarvingHash {t : ℕ} (w : ℝ) (U : ℕ)
    (ss : Fin U → (Fin t → ℝ)) (x : EuclideanSpace ℝ (Fin t)) :
    Option (Fin U × (Fin t → ℤ)) :=
  (List.finRange U).findSome? fun j ↦
    (cellIndex w (ss j) x).map fun k ↦ (j, k)

/-- Product probability measure over `U` independent random shifts in `[0, 4w)^t`. -/
noncomputable def ballCarvingMeasure (t U : ℕ) (w : ℝ) : Measure (Fin U → (Fin t → ℝ)) :=
  Measure.pi fun _ : Fin U ↦ layerMeasure t w

private theorem isProbabilityMeasure_ballCarvingMeasure (t U : ℕ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (ballCarvingMeasure t U w) := by
  have := isProbabilityMeasure_layerMeasure t hw
  unfold ballCarvingMeasure
  infer_instance

/-- Helper characterizing `List.findSome?` on `List.finRange U`. -/
private theorem findSome_finRange_eq_some_iff {α : Type*} {U : ℕ} (f : Fin U → Option α)
    (a : α) :
    (List.finRange U).findSome? f = some a ↔
      ∃ j : Fin U, (∀ i : Fin U, i < j → f i = none) ∧ f j = some a := by
  induction U with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.findSome?_cons]
    cases h0 : f 0 with
    | some b =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), h0⟩
      · rintro ⟨j, hprev, hj⟩
        cases j using Fin.cases with
        | zero => exact Option.some.inj (h0.symm.trans hj)
        | succ k =>
          have h0n : f 0 = none := hprev 0 (Fin.succ_pos k)
          rw [h0] at h0n; cases h0n
    | none =>
      dsimp only
      rw [List.findSome?_map, ih (f ∘ Fin.succ)]
      constructor
      · rintro ⟨k, hprev, hk⟩
        refine ⟨k.succ, fun i hi ↦ ?_, hk⟩
        cases i using Fin.cases with
        | zero => exact h0
        | succ i' => exact hprev i' (Fin.succ_lt_succ_iff.mp hi)
      · rintro ⟨j, hprev, hj⟩
        cases j using Fin.cases with
        | zero => rw [h0] at hj; cases hj
        | succ k => exact ⟨k, fun i hi ↦ hprev i.succ (Fin.succ_lt_succ_iff.mpr hi), hj⟩

/-- Characterization of the collision event of `ballCarvingHash w U` as a disjoint union of `U + 1`
product boxes. -/
private theorem ballCarvingHash_eq_iff {t : ℕ} (w : ℝ) (U : ℕ)
    (ss : Fin U → (Fin t → ℝ)) (x y : EuclideanSpace ℝ (Fin t)) :
    ballCarvingHash w U ss x = ballCarvingHash w U ss y ↔
      (∀ j : Fin U, cellIndex w (ss j) x = none ∧ cellIndex w (ss j) y = none) ∨
      ∃ j : Fin U,
        (∀ i : Fin U, i < j → cellIndex w (ss i) x = none ∧ cellIndex w (ss i) y = none) ∧
        (∃ k, cellIndex w (ss j) x = some k ∧ cellIndex w (ss j) y = some k) := by
  have hfind_none : ∀ (p : EuclideanSpace ℝ (Fin t)),
      ballCarvingHash w U ss p = none ↔ ∀ j : Fin U, cellIndex w (ss j) p = none := fun p ↦ by
    simp only [ballCarvingHash, List.findSome?_eq_none_iff, List.mem_finRange, true_implies,
      Option.map_eq_none_iff]
  have hfind_some : ∀ (p : EuclideanSpace ℝ (Fin t)) (j : Fin U) (k : Fin t → ℤ),
      ballCarvingHash w U ss p = some (j, k) ↔
        (∀ i : Fin U, i < j → cellIndex w (ss i) p = none) ∧
          cellIndex w (ss j) p = some k := fun p j k ↦ by
    unfold ballCarvingHash
    rw [findSome_finRange_eq_some_iff]
    constructor
    · rintro ⟨j', hprev, hj'⟩
      cases hcj : cellIndex w (ss j') p with
      | none => rw [hcj] at hj'; simp at hj'
      | some k' =>
        rw [hcj] at hj'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj'
        obtain ⟨rfl, rfl⟩ := hj'
        exact ⟨fun i hi ↦ Option.map_eq_none_iff.mp (hprev i hi), hcj⟩
    · rintro ⟨hprev, hcj⟩
      exact ⟨j, fun i hi ↦ by simp [hprev i hi], by simp [hcj]⟩
  constructor
  · intro heq
    cases hx : ballCarvingHash w U ss x with
    | none =>
      left
      have hy : ballCarvingHash w U ss y = none := heq.symm.trans hx
      exact fun j ↦ ⟨(hfind_none x).mp hx j, (hfind_none y).mp hy j⟩
    | some jk =>
      right
      obtain ⟨j, k⟩ := jk
      have hy : ballCarvingHash w U ss y = some (j, k) := heq.symm.trans hx
      obtain ⟨hpx, hcx⟩ := (hfind_some x j k).mp hx
      obtain ⟨hpy, hcy⟩ := (hfind_some y j k).mp hy
      exact ⟨j, fun i hi ↦ ⟨hpx i hi, hpy i hi⟩, ⟨k, hcx, hcy⟩⟩
  · rintro (hnone | ⟨j, hprev, k, hcx, hcy⟩)
    · rw [(hfind_none x).mpr (fun j ↦ (hnone j).1), (hfind_none y).mpr (fun j ↦ (hnone j).2)]
    · rw [(hfind_some x j k).mpr ⟨fun i hi ↦ (hprev i hi).1, hcx⟩,
        (hfind_some y j k).mpr ⟨fun i hi ↦ (hprev i hi).2, hcy⟩]

/-- Exact collision bounds for `ballCarvingHash w U` on `x, y ∈ ℝ^t`. -/
private theorem measureCollisionProb_ballCarvingHash_bounds {t : ℕ} {w : ℝ} (hw : 0 < w) (U : ℕ)
    (x y : EuclideanSpace ℝ (Fin t)) :
    let q : ℝ := ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1)
    let p : ℝ := ((4 * w) ^ t)⁻¹ *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩ Metric.ball (x - y) w)
    (1 - (1 - q) ^ U) / (2 * q) * p ≤
      measureCollisionProb (ballCarvingMeasure t U w) (ballCarvingHash w U) x y ∧
    measureCollisionProb (ballCarvingMeasure t U w) (ballCarvingHash w U) x y ≤
      p / q + (1 - q) ^ U := by
  intro q p
  have := isProbabilityMeasure_layerMeasure t hw
  have := isProbabilityMeasure_ballCarvingMeasure t U hw
  set ν := layerMeasure t w
  set N : Set (Fin t → ℝ) := {s | cellIndex w s x = none ∧ cellIndex w s y = none}
  set C : Set (Fin t → ℝ) := {s | ∃ k, cellIndex w s x = some k ∧ cellIndex w s y = some k}
  have hmN : MeasurableSet N := by
    have h1 : {s : Fin t → ℝ | cellIndex w s x = none} =
        {s : Fin t → ℝ | (cellIndex w s x).isSome}ᶜ := by ext s; simp [Option.isSome_eq_false_iff]
    have h2 : {s : Fin t → ℝ | cellIndex w s y = none} =
        {s : Fin t → ℝ | (cellIndex w s y).isSome}ᶜ := by ext s; simp [Option.isSome_eq_false_iff]
    change MeasurableSet ({s | cellIndex w s x = none} ∩ {s | cellIndex w s y = none})
    rw [h1, h2]
    exact (measurableSet_cellIndex_isSome w x).compl.inter
      (measurableSet_cellIndex_isSome w y).compl
  have hmC : MeasurableSet C := measurableSet_cellIndex_same_ball hw x y
  let A_none : Set (Fin U → (Fin t → ℝ)) := Set.pi Set.univ fun _ ↦ N
  let A_j : Fin U → Set (Fin U → (Fin t → ℝ)) := fun j ↦
    Set.pi Set.univ fun i ↦ if i < j then N else if i = j then C else Set.univ
  have hcoll_eq : {ss : Fin U → (Fin t → ℝ) |
      ballCarvingHash w U ss x = ballCarvingHash w U ss y} =
      A_none ∪ ⋃ j : Fin U, A_j j := by
    ext ss
    simp only [Set.mem_ofPred_eq, ballCarvingHash_eq_iff, Set.mem_union, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_iUnion, A_none, A_j, N, C]
    refine or_congr Iff.rfl (exists_congr fun j ↦ ?_)
    constructor
    · rintro ⟨hprev, hcur⟩ i
      split_ifs with h1 h2
      · exact hprev i h1
      · subst h2; exact hcur
      · trivial
    · intro h
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · simpa [hi] using h i
      · simpa [lt_irrefl] using h j
  have hdisj_NC : Disjoint N C := Set.disjoint_left.mpr fun s hsN ⟨k, hkx, _⟩ ↦ by
    rw [hsN.1] at hkx; cases hkx
  have hdisj_none : Disjoint A_none (⋃ j : Fin U, A_j j) := by
    rw [Set.disjoint_iUnion_right]
    intro j
    rw [Set.disjoint_left]
    intro ss h1 h2
    have hN : ss j ∈ N := h1 j (Set.mem_univ j)
    have hC : ss j ∈ C := by simpa [A_j, lt_irrefl] using h2 j (Set.mem_univ j)
    exact Set.disjoint_left.mp hdisj_NC hN hC
  have hpair_disj : Pairwise fun j₁ j₂ ↦ Disjoint (A_j j₁) (A_j j₂) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]
    intro ss h1 h2
    have hC : ss j₁ ∈ C := by simpa [A_j, lt_irrefl] using h1 j₁ (Set.mem_univ j₁)
    have hN : ss j₁ ∈ N := by simpa [A_j, hlt] using h2 j₁ (Set.mem_univ j₁)
    exact Set.disjoint_left.mp hdisj_NC hN hC
  have hmAj : ∀ j : Fin U, MeasurableSet (A_j j) := fun j ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> [exact hmN; exact hmC; exact MeasurableSet.univ]
  have hμ_coll : measureCollisionProb (ballCarvingMeasure t U w) (ballCarvingHash w U) x y =
      (ν.real N) ^ U + ∑ j : Fin U, (ν.real N) ^ j.1 * ν.real C := by
    rw [measureCollisionProb, hcoll_eq, measureReal_union hdisj_none (MeasurableSet.iUnion hmAj),
      measureReal_iUnion_fintype hpair_disj hmAj]
    congr 1
    · rw [ballCarvingMeasure, Measure.real_def, Measure.pi_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ← Measure.real_def]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ballCarvingMeasure, Measure.real_def, Measure.pi_pi]
      have hprod : ∏ i : Fin U, ν (if i < j then N else if i = j then C else Set.univ) =
          ν N ^ j.1 * ν C := by
        have hsplit : (Finset.univ : Finset (Fin U)) =
            (Finset.univ.filter fun i : Fin U ↦ i < j) ∪
              ({j} ∪ (Finset.univ.filter fun i : Fin U ↦ j < i)) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          exact lt_trichotomy i j
        have hd1 : Disjoint (Finset.univ.filter fun i : Fin U ↦ i < j)
            ({j} ∪ (Finset.univ.filter fun i : Fin U ↦ j < i)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton] at hi1 hi2
          rcases hi2 with rfl | hgt
          · exact lt_irrefl _ hi1
          · exact lt_asymm hi1 hgt
        have hd2 : Disjoint ({j} : Finset (Fin U)) (Finset.univ.filter fun i : Fin U ↦ j < i) := by
          simp
        rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
        have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin U ↦ i < j),
            ν (if i < j then N else if i = j then C else Set.univ) = ν N ^ j.1 := by
          have hcard : (Finset.univ.filter fun i : Fin U ↦ i < j).card = j.1 := by
            have heq_f : (Finset.univ.filter fun i : Fin U ↦ i < j) =
                (Finset.range j.1).attach.map
                  ⟨fun k ↦ ⟨k.1, lt_trans (Finset.mem_range.mp k.2) j.2⟩,
                    fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i.1, hi, rfl⟩
              · rintro ⟨k, hk, rfl⟩; exact hk
            rw [heq_f, Finset.card_map, Finset.card_attach, Finset.card_range]
          calc ∏ i ∈ Finset.univ.filter (fun i : Fin U ↦ i < j),
                ν (if i < j then N else if i = j then C else Set.univ)
              = ∏ _i ∈ Finset.univ.filter (fun i : Fin U ↦ i < j), ν N :=
                Finset.prod_congr rfl fun i hi ↦ by
                  have hlt : i < j := (Finset.mem_filter.mp hi).2
                  simp [hlt]
            _ = ν N ^ j.1 := by rw [Finset.prod_const, hcard]
        have hp2 : ν (if j < j then N else if j = j then C else Set.univ) = ν C := by
          simp
        have hp3 : ∏ i ∈ Finset.univ.filter (fun i : Fin U ↦ j < i),
            ν (if i < j then N else if i = j then C else Set.univ) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          have hgt : j < i := (Finset.mem_filter.mp hi).2
          have hn1 : ¬ i < j := not_lt.mpr hgt.le
          have hn2 : i ≠ j := ne_of_gt hgt
          simp [hn1, hn2]
        rw [hp1, hp2, hp3, mul_one]
      rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_pow, ← Measure.real_def, ← Measure.real_def]
  set r : ℝ := 1 - ν.real N
  have hNC_p : ν.real C = p := layerMeasure_real_same_ball hw x y
  have hSx : ν.real {s | (cellIndex w s x).isSome} = q := layerMeasure_real_isSome hw x
  have hSy : ν.real {s | (cellIndex w s y).isSome} = q := layerMeasure_real_isSome hw y
  have hN_compl : Nᶜ = {s | (cellIndex w s x).isSome} ∪ {s | (cellIndex w s y).isSome} := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or,
      Option.isSome_iff_ne_none, N]
  have hr_eq : r = ν.real ({s | (cellIndex w s x).isSome} ∪ {s | (cellIndex w s y).isSome}) := by
    dsimp only [r]
    rw [← hN_compl, probReal_compl_eq_one_sub hmN]
  have hq_pos : 0 < q := by
    have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (by positivity) hvol_pos
  have hq_le_r : q ≤ r := by rw [hr_eq, ← hSx]; exact measureReal_mono Set.subset_union_left
  have hr_le_2q : r ≤ 2 * q := by
    rw [hr_eq]
    have h := measureReal_union_le (μ := ν) {s | (cellIndex w s x).isSome}
      {s | (cellIndex w s y).isSome}
    linarith [hSx, hSy]
  have hr_pos : 0 < r := hq_pos.trans_le hq_le_r
  have hr_le_one : r ≤ 1 := by dsimp only [r]; linarith [measureReal_nonneg (μ := ν) (s := N)]
  have hgeom : ∑ j : Fin U, (1 - r) ^ j.1 = (1 - (1 - r) ^ U) / r := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 - r) ^ k) U, geom_sum_eq (by linarith)]
    field_simp [hr_pos.ne']; ring
  have hcoll_exact : measureCollisionProb (ballCarvingMeasure t U w) (ballCarvingHash w U) x y =
      (1 - r) ^ U + (1 - (1 - r) ^ U) / r * p := by
    rw [hμ_coll, hNC_p, show ν.real N = 1 - r by dsimp only [r]; ring, ← Finset.sum_mul, hgeom]
  have hp_nonneg : 0 ≤ p := by rw [← hNC_p]; exact measureReal_nonneg
  have h1mr_le : (1 - r) ^ U ≤ (1 - q) ^ U :=
    pow_le_pow_left₀ (by linarith) (by linarith) U
  rw [hcoll_exact]
  constructor
  · have h1 : (1 - (1 - q) ^ U) / (2 * q) ≤ (1 - (1 - r) ^ U) / r := by
      have hnum : 1 - (1 - q) ^ U ≤ 1 - (1 - r) ^ U := by linarith
      have hnum_nn : 0 ≤ 1 - (1 - q) ^ U := by
        have : (1 - q) ^ U ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      calc (1 - (1 - q) ^ U) / (2 * q)
          ≤ (1 - (1 - r) ^ U) / (2 * q) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (1 - (1 - r) ^ U) / r :=
            div_le_div_of_nonneg_left (by linarith) hr_pos hr_le_2q
    have h0 : 0 ≤ (1 - r) ^ U := pow_nonneg (by linarith) U
    nlinarith
  · have h1 : (1 - (1 - r) ^ U) / r ≤ 1 / q := by
      have hnum : 1 - (1 - r) ^ U ≤ 1 := by linarith [pow_nonneg (by linarith : 0 ≤ 1 - r) U]
      calc (1 - (1 - r) ^ U) / r
          ≤ 1 / r := div_le_div_of_nonneg_right hnum hr_pos.le
        _ ≤ 1 / q := one_div_le_one_div_of_le hq_pos hq_le_r
    have h2 : (1 - (1 - r) ^ U) / r * p ≤ p / q := by
      calc (1 - (1 - r) ^ U) / r * p
          ≤ 1 / q * p := mul_le_mul_of_nonneg_right h1 hp_nonneg
        _ = p / q := by ring
    linarith

/-! ### Combined Andoni–Indyk Gaussian-Projected Ball-Carving LSH -/

/-- Normalized $t$-dimensional Gaussian projection `x ↦ t^(-1/2) (⟪G_0, x⟫, ..., ⟪G_{t-1}, x⟫)`. -/
noncomputable def gaussProj {d t : ℕ}
    (G : Fin t → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin t) :=
  WithLp.toLp 2 fun j ↦ (Real.sqrt (t : ℝ))⁻¹ * ⟪G j, x⟫

/-- **Andoni–Indyk (FOCS 2006) Euclidean LSH**: project `x ∈ ℝ^d` into `ℝ^t` via `gaussProj G`,
then apply the $U$-layer shifted $4w$-lattice ball-carving hash. -/
noncomputable def andoniIndykHash (d t U : ℕ) (w : ℝ)
    (seed : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))
    (x : EuclideanSpace ℝ (Fin d)) : Option (Fin U × (Fin t → ℤ)) :=
  ballCarvingHash w U seed.2 (gaussProj seed.1 x)

/-- Seed probability measure for `andoniIndykHash`: `t` i.i.d. standard Gaussian projection vectors
paired independently with `U` random shifts in `[0, 4w)^t`. -/
noncomputable def andoniIndykMeasure (d t U : ℕ) (w : ℝ) :
    Measure ((Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))) :=
  (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    (ballCarvingMeasure t U w)

/-- Operation count for evaluating one `andoniIndykHash d t U w` hash on a point in `ℝ^d`:
`t * d` inner-product operations for the Gaussian projection plus `U * t` rounding/distance
operations across the `U` carving layers. -/
@[expose] def andoniIndykEvalOps (d t U : ℕ) : ℕ :=
  t * d + U * t

/-- `andoniIndykMeasure d t U w` is a probability measure whenever `w > 0`. -/
theorem isProbabilityMeasure_andoniIndykMeasure (d t U : ℕ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (andoniIndykMeasure d t U w) := by
  have := isProbabilityMeasure_ballCarvingMeasure t U hw
  unfold andoniIndykMeasure
  infer_instance

/-- Measurability of the collision event of `andoniIndykHash`. -/
theorem measurableSet_andoniIndykHash_eq (d t U : ℕ) {w : ℝ} (hw : 0 < w)
    (x y : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {p | andoniIndykHash d t U w p x = andoniIndykHash d t U w p y} := by
  have hproj_m : ∀ z : EuclideanSpace ℝ (Fin d),
      Measurable (fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ gaussProj G z) := fun z ↦
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun j ↦
        measurable_const.mul
          (by fun_prop : Continuous fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ ⟪G j, z⟫).measurable)
  have hcell_none : ∀ (z : EuclideanSpace ℝ (Fin d)) (j : Fin U),
      MeasurableSet {p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) |
        cellIndex w (p.2 j) (gaussProj p.1 z) = none} := fun z j ↦ by
    have heq : {p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) |
        cellIndex w (p.2 j) (gaussProj p.1 z) = none} =
        {p | WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) ((gaussProj p.1 z) i - p.2 j i)) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
      have hsame := cellIndex_same_ball_iff hw (p.2 j) (gaussProj p.1 z) (gaussProj p.1 z)
      simp only [and_self, sub_self, Set.inter_self] at hsame
      exact not_congr hsame
    rw [heq]
    refine (Metric.isOpen_ball.measurableSet.preimage ?_).compl
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hm1 : Measurable (fun p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) ↦
        (gaussProj p.1 z) i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp ((hproj_m z).comp measurable_fst)
    have hm2 : Measurable (fun p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) ↦
        p.2 j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_torusWrap (4 * w)).comp (hm1.sub hm2)
  have hsame : ∀ j : Fin U,
      MeasurableSet {p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) |
        ∃ k, cellIndex w (p.2 j) (gaussProj p.1 x) = some k ∧
          cellIndex w (p.2 j) (gaussProj p.1 y) = some k} := fun j ↦ by
    have heq : {p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) |
        ∃ k, cellIndex w (p.2 j) (gaussProj p.1 x) = some k ∧
          cellIndex w (p.2 j) (gaussProj p.1 y) = some k} =
        {p | ‖WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) ((gaussProj p.1 x) i - p.2 j i))‖ < w ∧
          ‖WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) ((gaussProj p.1 x) i - p.2 j i)) -
            (gaussProj p.1 x - gaussProj p.1 y)‖ < w} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [cellIndex_same_ball_iff hw]
      simp [Metric.mem_ball, dist_eq_norm]
    rw [heq]
    have hwrap_m : Measurable (fun p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) ↦
        WithLp.toLp 2 (fun i ↦ torusWrap (4 * w) ((gaussProj p.1 x) i - p.2 j i))) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
        (measurable_torusWrap (4 * w)).comp
          (((PiLp.continuous_apply 2 _ i).measurable.comp ((hproj_m x).comp measurable_fst)).sub
            ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd))))
    have hdiff_m : Measurable (fun p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) ↦
        gaussProj p.1 x - gaussProj p.1 y) :=
      ((hproj_m x).sub (hproj_m y)).comp measurable_fst
    exact (measurableSet_lt hwrap_m.norm measurable_const).inter
      (measurableSet_lt (hwrap_m.sub hdiff_m).norm measurable_const)
  have hdecomp : {p : (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) |
      andoniIndykHash d t U w p x = andoniIndykHash d t U w p y} =
      (⋂ j : Fin U, {p | cellIndex w (p.2 j) (gaussProj p.1 x) = none ∧
        cellIndex w (p.2 j) (gaussProj p.1 y) = none}) ∪
      ⋃ j : Fin U,
        (⋂ i : Fin U, if i < j then {p | cellIndex w (p.2 i) (gaussProj p.1 x) = none ∧
            cellIndex w (p.2 i) (gaussProj p.1 y) = none} else Set.univ) ∩
        {p | ∃ k, cellIndex w (p.2 j) (gaussProj p.1 x) = some k ∧
          cellIndex w (p.2 j) (gaussProj p.1 y) = some k} := by
    ext p
    simp only [andoniIndykHash, Set.mem_ofPred_eq, ballCarvingHash_eq_iff, Set.mem_union,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    refine or_congr Iff.rfl (exists_congr fun j ↦ and_congr ?_ Iff.rfl)
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi; simpa [hi] using h i
  rw [hdecomp]
  refine (MeasurableSet.iInter fun j ↦ (hcell_none x j).inter (hcell_none y j)).union
    (MeasurableSet.iUnion fun j ↦ (MeasurableSet.iInter fun i ↦ ?_).inter (hsame j))
  split_ifs
  · exact (hcell_none x i).inter (hcell_none y i)
  · exact MeasurableSet.univ

/-- Helper: `‖gaussProj G x - gaussProj G y‖ ^ 2 = ‖v‖ ^ 2 * (∑ j, ⟪u, G j⟫ ^ 2) / t` for
`v = x - y ≠ 0` and `u = ‖v‖⁻¹ • v`. -/
private theorem gaussProj_norm_sq_eq {d t : ℕ} (G : Fin t → EuclideanSpace ℝ (Fin d))
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    let v := x - y
    let u := ‖v‖⁻¹ • v
    ‖gaussProj G x - gaussProj G y‖ ^ 2 =
      ‖v‖ ^ 2 * ((∑ j : Fin t, (⟪u, G j⟫) ^ 2) / (t : ℝ)) := by
  intro v u
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdiff : gaussProj G x - gaussProj G y = gaussProj G v := by
    ext j; simp [gaussProj, v, inner_sub_right, mul_sub]
  rw [hdiff, EuclideanSpace.norm_sq_eq]
  simp only [gaussProj, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ j : Fin t, ((Real.sqrt (t : ℝ))⁻¹ * ⟪G j, v⟫) ^ 2 =
      ‖v‖ ^ 2 * ((⟪u, G j⟫) ^ 2 / (t : ℝ)) := fun j ↦ by
    have hv_eq : v = ‖v‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
    have hinner : ⟪G j, v⟫ = ‖v‖ * ⟪u, G j⟫ := by
      conv_lhs => rw [real_inner_comm, hv_eq, real_inner_smul_left]
    rw [hinner, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    ring
  simp_rw [hcoord, ← Finset.mul_sum, Finset.sum_div]

/-- Lower-tail bound on `‖gaussProj G x - gaussProj G y‖`. -/
private theorem gaussProj_norm_sq_tail_le {d t : ℕ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {G | ‖gaussProj G x - gaussProj G y‖ ≤ Real.sqrt β * dist x y} ≤
      (Real.sqrt (β * Real.exp (1 - β))) ^ t := by
  set v := x - y
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
  have hmp : MeasurePreserving
      (fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ fun j : Fin t ↦ ⟪u, G j⟫)
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin t ↦ gaussianReal 0 1) := by
    refine measurePreserving_pi _ _ fun _ ↦ ⟨(innerSL ℝ u).continuous.measurable, ?_⟩
    rw [stdGaussian_map_inner u]
    have hnn : ‖u‖₊ ^ 2 = 1 := by ext; simp [hu]
    rw [hnn]
  have hset_eq : {G : Fin t → EuclideanSpace ℝ (Fin d) |
      ‖gaussProj G x - gaussProj G y‖ ≤ Real.sqrt β * dist x y} =
      (fun G j ↦ ⟪u, G j⟫) ⁻¹' {z : Fin t → ℝ | (∑ j : Fin t, (z j) ^ 2) / (t : ℝ) ≤ β} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, dist_eq_norm]
    have hsq_eq := gaussProj_norm_sq_eq G hxy
    dsimp only at hsq_eq
    constructor
    · intro hle
      have hsq : ‖gaussProj G x - gaussProj G y‖ ^ 2 ≤ (Real.sqrt β * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [hsq_eq, mul_pow, Real.sq_sqrt hβ0.le] at hsq
      have : ‖v‖ ^ 2 * ((∑ j : Fin t, ⟪u, G j⟫ ^ 2) / ↑t) ≤ ‖v‖ ^ 2 * β := by linarith
      exact le_of_mul_le_mul_left this (sq_pos_of_pos hv0)
    · intro hle
      have hsq : ‖gaussProj G x - gaussProj G y‖ ^ 2 ≤ (Real.sqrt β * ‖v‖) ^ 2 := by
        rw [hsq_eq, mul_pow, Real.sq_sqrt hβ0.le]
        have := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg β) hv0.le) hsq
  have hmeas_z : MeasurableSet {z : Fin t → ℝ | (∑ j : Fin t, (z j) ^ 2) / (t : ℝ) ≤ β} :=
    measurableSet_le
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).pow_const 2).div_const _)
      measurable_const
  rw [hset_eq, hmp.measureReal_preimage hmeas_z.nullMeasurableSet]
  exact chiSq_lower_tail ht hβ0 hβ1

/-- Upper-tail bound on `‖gaussProj G x - gaussProj G y‖`. -/
private theorem gaussProj_norm_sq_tail_ge {d t : ℕ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) {α : ℝ} (hα : 1 < α) :
    (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {G | Real.sqrt α * dist x y ≤ ‖gaussProj G x - gaussProj G y‖} ≤
      (Real.sqrt (α * Real.exp (1 - α))) ^ t := by
  set v := x - y
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hα0 : 0 < α := by linarith
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
  have hmp : MeasurePreserving
      (fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ fun j : Fin t ↦ ⟪u, G j⟫)
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin t ↦ gaussianReal 0 1) := by
    refine measurePreserving_pi _ _ fun _ ↦ ⟨(innerSL ℝ u).continuous.measurable, ?_⟩
    rw [stdGaussian_map_inner u]
    have hnn : ‖u‖₊ ^ 2 = 1 := by ext; simp [hu]
    rw [hnn]
  have hset_eq : {G : Fin t → EuclideanSpace ℝ (Fin d) |
      Real.sqrt α * dist x y ≤ ‖gaussProj G x - gaussProj G y‖} =
      (fun G j ↦ ⟪u, G j⟫) ⁻¹' {z : Fin t → ℝ | α ≤ (∑ j : Fin t, (z j) ^ 2) / (t : ℝ)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, dist_eq_norm]
    have hsq_eq := gaussProj_norm_sq_eq G hxy
    dsimp only at hsq_eq
    constructor
    · intro hle
      have hsq : (Real.sqrt α * ‖v‖) ^ 2 ≤ ‖gaussProj G x - gaussProj G y‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg α) hv0.le) hle 2
      rw [hsq_eq, mul_pow, Real.sq_sqrt hα0.le] at hsq
      have : ‖v‖ ^ 2 * α ≤ ‖v‖ ^ 2 * ((∑ j : Fin t, ⟪u, G j⟫ ^ 2) / ↑t) := by linarith
      exact le_of_mul_le_mul_left this (sq_pos_of_pos hv0)
    · intro hle
      have hsq : (Real.sqrt α * ‖v‖) ^ 2 ≤ ‖gaussProj G x - gaussProj G y‖ ^ 2 := by
        rw [hsq_eq, mul_pow, Real.sq_sqrt hα0.le]
        have := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hmeas_z : MeasurableSet {z : Fin t → ℝ | α ≤ (∑ j : Fin t, (z j) ^ 2) / (t : ℝ)} :=
    measurableSet_le measurable_const
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).pow_const 2).div_const _)
  rw [hset_eq, hmp.measureReal_preimage hmeas_z.nullMeasurableSet]
  exact chiSq_upper_tail ht hα

/-- Algebraic helper choosing `(δ, η)` for `exists_ballCarvingLSH`. -/
private theorem exists_ballCarving_params {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ (δ η ε' : ℝ),
      0 < δ ∧ δ < 1 / 4 ∧ 0 < η ∧ 0 < ε' ∧ ε' ≤ ε ∧ 1 / c ^ 2 + ε' < 1 ∧
      let u₁ := Real.sqrt (1 + δ) * η
      let u₂ := c * Real.sqrt (1 - δ) * η
      0 < u₁ ∧ u₁ < 1 ∧ 0 < u₂ ∧ u₂ < 1 ∧ u₂ ^ 2 ≤ δ ^ 2 / 4 ∧ u₂ ^ 2 ≤ 1 / 2 ∧
      Real.log (1 / (1 - u₁ ^ 2)) ≤ (1 / c ^ 2 + ε' / 2) * Real.log (1 / (1 - u₂ ^ 2)) := by
  have hc_pos : 0 < c := by linarith
  have hc2_gt : 1 < c ^ 2 := by nlinarith
  set ε' : ℝ := min ε ((1 - 1 / c ^ 2) / 2)
  have h1c2_lt : 1 / c ^ 2 < 1 := (div_lt_one (by positivity)).mpr hc2_gt
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_lt1 : 1 / c ^ 2 + ε' < 1 := by
    have : ε' ≤ (1 - 1 / c ^ 2) / 2 := min_le_right _ _
    linarith
  set τ : ℝ := min (1 / 8) (c ^ 2 * ε' / 16)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le1 : τ ≤ 1 / 8 := min_le_left _ _
  have hτ_le2 : τ ≤ c ^ 2 * ε' / 16 := min_le_right _ _
  set η : ℝ := min (τ / (2 * c)) (Real.sqrt (τ / (1 + τ)))
  have hη_pos : 0 < η := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set u₁ : ℝ := Real.sqrt (1 + τ) * η
  set u₂ : ℝ := c * Real.sqrt (1 - τ) * η
  have hu₁_pos : 0 < u₁ := mul_pos (Real.sqrt_pos.mpr (by linarith)) hη_pos
  have hu₂_pos : 0 < u₂ := mul_pos (mul_pos hc_pos (Real.sqrt_pos.mpr (by linarith))) hη_pos
  have hu₁_sq : u₁ ^ 2 = (1 + τ) * η ^ 2 := by
    dsimp only [u₁]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hu₂_sq : u₂ ^ 2 = c ^ 2 * (1 - τ) * η ^ 2 := by
    dsimp only [u₂]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have hu₁_sq_le : u₁ ^ 2 ≤ τ := by
    rw [hu₁_sq]
    have h1 : η ^ 2 ≤ τ / (1 + τ) := by
      have := pow_le_pow_left₀ hη_pos.le (min_le_right _ _) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc (1 + τ) * η ^ 2 ≤ (1 + τ) * (τ / (1 + τ)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = τ := by field_simp [(by linarith : (1 + τ) ≠ 0)]
  have hu₂_sq_le : u₂ ^ 2 ≤ τ ^ 2 / 4 := by
    rw [hu₂_sq]
    have hcη : c * η ≤ τ / 2 := by
      calc c * η ≤ c * (τ / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le
        _ = τ / 2 := by field_simp [hc_pos.ne']
    have h1 : (c * η) ^ 2 ≤ (τ / 2) ^ 2 := pow_le_pow_left₀ (mul_pos hc_pos hη_pos).le hcη 2
    have h2 : c ^ 2 * η ^ 2 ≤ τ ^ 2 / 4 := by
      have heq1 : (c * η) ^ 2 = c ^ 2 * η ^ 2 := by ring
      have heq2 : (τ / 2) ^ 2 = τ ^ 2 / 4 := by ring
      linarith
    have h3 : (1 - τ) ≤ 1 := by linarith
    calc c ^ 2 * (1 - τ) * η ^ 2 = (1 - τ) * (c ^ 2 * η ^ 2) := by ring
      _ ≤ 1 * (τ ^ 2 / 4) := mul_le_mul h3 h2 (by positivity) zero_le_one
      _ = τ ^ 2 / 4 := one_mul _
  have hu₂_sq_half : u₂ ^ 2 ≤ 1 / 2 := by
    have : τ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hτ_pos.le hτ_le1 2
    linarith
  have hu₁_lt1 : u₁ < 1 := by
    have : u₁ ^ 2 < 1 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have hu₂_lt1 : u₂ < 1 := by
    have : u₂ ^ 2 < 1 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have h1u₁ : 0 < 1 - u₁ ^ 2 := by linarith
  have h1u₂ : 0 < 1 - u₂ ^ 2 := by linarith
  have ha₁_le : Real.log (1 / (1 - u₁ ^ 2)) ≤ u₁ ^ 2 / (1 - u₁ ^ 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1u₁)
    have heq : 1 / (1 - u₁ ^ 2) - 1 = u₁ ^ 2 / (1 - u₁ ^ 2) := by
      field_simp [h1u₁.ne']; ring
    rwa [heq] at h
  have hu₂_le_a₂ : u₂ ^ 2 ≤ Real.log (1 / (1 - u₂ ^ 2)) := by
    have h := Real.log_le_sub_one_of_pos h1u₂
    rw [one_div, Real.log_inv]
    linarith
  have hratio : Real.log (1 / (1 - u₁ ^ 2)) ≤
      (1 / c ^ 2 + ε' / 2) * Real.log (1 / (1 - u₂ ^ 2)) := by
    have hquad : 1 + τ ≤ (1 + 6 * τ) * ((1 - τ) * (1 - τ)) := by
      have hsq : (1 - τ) * (1 - τ) ≥ 1 - 2 * τ := by nlinarith
      have hmul : (1 + 6 * τ) * (1 - 2 * τ) ≥ 1 + τ := by nlinarith
      nlinarith
    have hprod_le : (1 - τ) * (1 - τ) ≤ (1 - τ) * (1 - u₁ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hstep1 : 1 + τ ≤ (1 + c ^ 2 * ε' / 2) * ((1 - τ) * (1 - u₁ ^ 2)) := by
      have h6 : 1 + 6 * τ ≤ 1 + c ^ 2 * ε' / 2 := by linarith
      calc 1 + τ ≤ (1 + 6 * τ) * ((1 - τ) * (1 - τ)) := hquad
        _ ≤ (1 + c ^ 2 * ε' / 2) * ((1 - τ) * (1 - u₁ ^ 2)) :=
            mul_le_mul h6 hprod_le (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hstep2 : (1 + τ) / (1 - u₁ ^ 2) ≤ (1 / c ^ 2 + ε' / 2) * (c ^ 2 * (1 - τ)) := by
      rw [div_le_iff₀ h1u₁]
      have heq : (1 / c ^ 2 + ε' / 2) * (c ^ 2 * (1 - τ)) * (1 - u₁ ^ 2) =
          (1 + c ^ 2 * ε' / 2) * ((1 - τ) * (1 - u₁ ^ 2)) := by
        field_simp [hc_pos.ne']
      linarith
    have hstep3 : u₁ ^ 2 / (1 - u₁ ^ 2) ≤ (1 / c ^ 2 + ε' / 2) * u₂ ^ 2 := by
      calc u₁ ^ 2 / (1 - u₁ ^ 2)
          = ((1 + τ) / (1 - u₁ ^ 2)) * η ^ 2 := by rw [hu₁_sq]; ring
        _ ≤ ((1 / c ^ 2 + ε' / 2) * (c ^ 2 * (1 - τ))) * η ^ 2 :=
            mul_le_mul_of_nonneg_right hstep2 (sq_nonneg η)
        _ = (1 / c ^ 2 + ε' / 2) * u₂ ^ 2 := by rw [hu₂_sq]; ring
    exact ha₁_le.trans (hstep3.trans (mul_le_mul_of_nonneg_left hu₂_le_a₂ (by positivity)))
  exact ⟨τ, η, ε', hτ_pos, by linarith, hη_pos, hε'_pos, hε'_le, hε'_lt1,
    hu₁_pos, hu₁_lt1, hu₂_pos, hu₂_lt1, hu₂_sq_le, hu₂_sq_half, hratio⟩

/-- Near-pair Fubini collision lower bound for `andoniIndykHash`. -/
private theorem andoniIndyk_near_le {d t U : ℕ} (ht2 : 2 ≤ t)
    {R w δ u₁ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hu₁0 : 0 < u₁) (hu₁1 : u₁ < 1)
    (hw_eq : 2 * u₁ * w = Real.sqrt (1 + δ) * R)
    (hγ_pow : (Real.sqrt ((1 + δ) * Real.exp (-δ))) ^ t ≤ 1 / 2)
    (hU_half :
      (1 - ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1)) ^ U ≤
        1 / 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hnear : dist x y ≤ R) :
    ((1 - u₁ ^ 2) / (96 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1) ≤
      measureCollisionProb (andoniIndykMeasure d t U w) (andoniIndykHash d t U w) x y := by
  have := isProbabilityMeasure_ballCarvingMeasure t U hw
  have := isProbabilityMeasure_andoniIndykMeasure d t U hw
  have ht_pos : 0 < t := by omega
  have h1u₁ : 0 < 1 - u₁ ^ 2 := by nlinarith
  set q : ℝ := ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1)
  have hq_pos : 0 < q := by
    have hvol1 : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (by positivity) hvol1
  set p₁ : ℝ := ((1 - u₁ ^ 2) / (96 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1)
  have hp₁_pos : 0 < p₁ := mul_pos (div_pos h1u₁ (by positivity))
    (pow_pos (Real.sqrt_pos.mpr h1u₁) _)
  set μG := Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  set μS := ballCarvingMeasure t U w
  have hvolw : ((4 * w) ^ t)⁻¹ *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w) = q := by
    rw [volume_real_ball_scale t hw, mul_pow, mul_inv]
    dsimp only [q]
    field_simp [pow_ne_zero t hw.ne']
  have hprod := Measure.prod_apply (μ := μG) (ν := μS)
    (measurableSet_andoniIndykHash_eq d t U hw x y)
  set Good : Set (Fin t → EuclideanSpace ℝ (Fin d)) :=
    {G | ‖gaussProj G x - gaussProj G y‖ ≤ 2 * u₁ * w}
  have hGood_meas : MeasurableSet Good := by
    have h1 : ∀ z, Measurable (fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ gaussProj G z) :=
      fun z ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        measurable_const.mul
          (by fun_prop : Continuous fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ ⟪G j, z⟫).measurable)
    exact measurableSet_le ((h1 x).sub (h1 y)).norm measurable_const
  have hGood_prob : (1 / 2 : ℝ) ≤ μG.real Good := by
    by_cases hxy : x = y
    · subst hxy
      have huniv : Good = Set.univ := by
        ext G; simp only [Good, Set.mem_ofPred_eq, sub_self, norm_zero, Set.mem_univ, iff_true]
        positivity
      rw [huniv, probReal_univ]; norm_num
    · have hcompl_sub : Goodᶜ ⊆
          {G | Real.sqrt (1 + δ) * dist x y ≤ ‖gaussProj G x - gaussProj G y‖} := by
        intro G hG
        simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
        have hle : Real.sqrt (1 + δ) * dist x y ≤ Real.sqrt (1 + δ) * R :=
          mul_le_mul_of_nonneg_left hnear (Real.sqrt_nonneg _)
        change Real.sqrt (1 + δ) * dist x y ≤ ‖gaussProj G x - gaussProj G y‖
        linarith [hG, hw_eq, hle]
      have hbad : μG.real Goodᶜ ≤ 1 / 2 := by
        have h1 : μG.real Goodᶜ ≤ μG.real
            {G | Real.sqrt (1 + δ) * dist x y ≤ ‖gaussProj G x - gaussProj G y‖} :=
          measureReal_mono hcompl_sub
        have h2 := gaussProj_norm_sq_tail_ge (d := d) ht_pos hxy (by linarith : 1 < 1 + δ)
        have h3 : (1 + δ) * Real.exp (1 - (1 + δ)) = (1 + δ) * Real.exp (-δ) := by
          congr 2; ring
        rw [h3] at h2
        exact h1.trans (h2.trans hγ_pow)
      rw [probReal_compl_eq_one_sub hGood_meas] at hbad
      linarith
  have hslice_ge : ∀ G ∈ Good,
      ENNReal.ofReal (2 * p₁) ≤
        μS {ss | ballCarvingHash w U ss (gaussProj G x) =
          ballCarvingHash w U ss (gaussProj G y)} := by
    intro G hG
    have hbd := (measureCollisionProb_ballCarvingHash_bounds hw U
      (gaussProj G x) (gaussProj G y)).1
    have hge := volume_real_ball_inter_ball_ge ht2 hw hu₁0 hu₁1 hG
    have h1 : (1 / 4 : ℝ) / q ≤ (1 - (1 - q) ^ U) / (2 * q) := by
      rw [show (1 / 4 : ℝ) / q = (1 / 2) / (2 * q) by ring,
        div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have h2 : ((1 - u₁ ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1) * q ≤
        ((4 * w) ^ t)⁻¹ * volume.real (Metric.ball 0 w ∩
          Metric.ball (gaussProj G x - gaussProj G y) w) := by
      rw [← hvolw]
      have := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ ((4 * w) ^ t)⁻¹)
      linarith
    have h3 : (1 / 4 : ℝ) / q *
        (((1 - u₁ ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1) * q) =
        2 * p₁ := by dsimp only [p₁]; field_simp [hq_pos.ne']; ring
    have hval : 2 * p₁ ≤
        (1 - (1 - q) ^ U) / (2 * q) *
          (((4 * w) ^ t)⁻¹ * volume.real (Metric.ball 0 w ∩
            Metric.ball (gaussProj G x - gaussProj G y) w)) := by
      calc 2 * p₁
          = (1 / 4 : ℝ) / q *
              (((1 - u₁ ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1) * q) :=
            h3.symm
        _ ≤ (1 - (1 - q) ^ U) / (2 * q) *
              (((1 - u₁ ^ 2) / (12 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1) * q) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (1 - (1 - q) ^ U) / (2 * q) *
              (((4 * w) ^ t)⁻¹ * volume.real (Metric.ball 0 w ∩
                Metric.ball (gaussProj G x - gaussProj G y) w)) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) (by positivity))
    have hreal : 2 * p₁ ≤ μS.real {ss | ballCarvingHash w U ss (gaussProj G x) =
        ballCarvingHash w U ss (gaussProj G y)} := hval.trans hbd
    rw [← ENNReal.ofReal_toReal (measure_ne_top μS _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hlint_ge : ENNReal.ofReal p₁ ≤
      andoniIndykMeasure d t U w
        {p | andoniIndykHash d t U w p x = andoniIndykHash d t U w p y} := by
    rw [andoniIndykMeasure, hprod]
    have hstep1 : ∫⁻ G, Good.indicator (fun _ ↦ ENNReal.ofReal (2 * p₁)) G ∂μG ≤
        ∫⁻ G, μS (Prod.mk G ⁻¹'
          {p | andoniIndykHash d t U w p x = andoniIndykHash d t U w p y}) ∂μG := by
      refine lintegral_mono fun G ↦ ?_
      by_cases hG : G ∈ Good
      · rw [Set.indicator_of_mem hG]; exact hslice_ge G hG
      · rw [Set.indicator_of_notMem hG]; exact zero_le
    rw [lintegral_indicator hGood_meas, setLIntegral_const] at hstep1
    have hG_ge : ENNReal.ofReal (1 / 2) ≤ μG Good := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μG Good)]
      exact ENNReal.ofReal_le_ofReal hGood_prob
    have hmul : ENNReal.ofReal p₁ ≤ ENNReal.ofReal (2 * p₁) * μG Good := by
      calc ENNReal.ofReal p₁
          = ENNReal.ofReal (2 * p₁) * ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (2 * p₁) * μG Good := mul_le_mul_of_nonneg_left hG_ge zero_le
    exact hmul.trans hstep1
  rw [measureCollisionProb, Measure.real_def]
  exact (ENNReal.toReal_ofReal hp₁_pos.le).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hlint_ge)

/-- Far-pair Fubini collision upper bound for `andoniIndykHash`. -/
private theorem andoniIndyk_far_le {d t U : ℕ} (ht_pos : 0 < t)
    {c R w δ u₂ : ℝ} (hc : 0 < c) (hR : 0 < R) (hw : 0 < w)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu₂0 : 0 < u₂) (hu₂_sq : u₂ ^ 2 ≤ δ ^ 2 / 4)
    (hu₂_half : u₂ ^ 2 ≤ 1 / 2) (hw_eq : 2 * u₂ * w = Real.sqrt (1 - δ) * (c * R))
    (hU_u2 : (1 - ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1)) ^ U
      ≤ (Real.sqrt (1 - u₂ ^ 2)) ^ t)
    {x y : EuclideanSpace ℝ (Fin d)} (hfar : c * R ≤ dist x y) :
    measureCollisionProb (andoniIndykMeasure d t U w) (andoniIndykHash d t U w) x y ≤
      3 * (Real.sqrt (1 - u₂ ^ 2)) ^ t := by
  have := isProbabilityMeasure_ballCarvingMeasure t U hw
  have := isProbabilityMeasure_andoniIndykMeasure d t U hw
  have h1u₂ : 0 < 1 - u₂ ^ 2 := by linarith
  set q : ℝ := ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1)
  have hq_pos : 0 < q := by
    have hvol1 : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (by positivity) hvol1
  set p₂ : ℝ := 3 * (Real.sqrt (1 - u₂ ^ 2)) ^ t
  have hp₂_pos : 0 < p₂ := mul_pos (by norm_num) (pow_pos (Real.sqrt_pos.mpr h1u₂) _)
  set μG := Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  set μS := ballCarvingMeasure t U w
  have hvolw : ((4 * w) ^ t)⁻¹ *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w) = q := by
    rw [volume_real_ball_scale t hw, mul_pow, mul_inv]
    dsimp only [q]
    field_simp [pow_ne_zero t hw.ne']
  have hxy : x ≠ y := by
    intro h; subst h; rw [dist_self] at hfar; nlinarith [mul_pos hc hR]
  have hprod := Measure.prod_apply (μ := μG) (ν := μS)
    (measurableSet_andoniIndykHash_eq d t U hw x y)
  set Bad : Set (Fin t → EuclideanSpace ℝ (Fin d)) :=
    {G | ‖gaussProj G x - gaussProj G y‖ ≤ 2 * u₂ * w}
  have hBad_meas : MeasurableSet Bad := by
    have h1 : ∀ z, Measurable (fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ gaussProj G z) :=
      fun z ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        measurable_const.mul
          (by fun_prop : Continuous fun G : Fin t → EuclideanSpace ℝ (Fin d) ↦ ⟪G j, z⟫).measurable)
    exact measurableSet_le ((h1 x).sub (h1 y)).norm measurable_const
  have hBad_prob : μG.real Bad ≤ (Real.sqrt (1 - u₂ ^ 2)) ^ t := by
    have hsub : Bad ⊆
        {G | ‖gaussProj G x - gaussProj G y‖ ≤ Real.sqrt (1 - δ) * dist x y} := by
      intro G hG
      simp only [Bad, Set.mem_ofPred_eq] at hG ⊢
      have hle : Real.sqrt (1 - δ) * (c * R) ≤ Real.sqrt (1 - δ) * dist x y :=
        mul_le_mul_of_nonneg_left hfar (Real.sqrt_nonneg _)
      linarith [hG, hw_eq, hle]
    have h1 : μG.real Bad ≤ μG.real
        {G | ‖gaussProj G x - gaussProj G y‖ ≤ Real.sqrt (1 - δ) * dist x y} :=
      measureReal_mono hsub
    have h2 := gaussProj_norm_sq_tail_le (d := d) ht_pos hxy (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0)
    have h3 : (1 - δ) * Real.exp (1 - (1 - δ)) ≤ 1 - u₂ ^ 2 := by
      rw [show 1 - (1 - δ) = δ by ring]
      calc (1 - δ) * Real.exp δ
          ≤ Real.exp (-(δ ^ 2 / 2)) := one_sub_mul_exp_le hδ0.le (by linarith)
        _ ≤ Real.exp (-2 * u₂ ^ 2) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 - u₂ ^ 2 := exp_neg_two_mul_le_one_sub (sq_nonneg u₂) hu₂_half
    have h4 : (Real.sqrt ((1 - δ) * Real.exp (1 - (1 - δ)))) ^ t ≤
        (Real.sqrt (1 - u₂ ^ 2)) ^ t :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h3) t
    exact h1.trans (h2.trans h4)
  have hslice_le : ∀ G,
      μS (Prod.mk G ⁻¹' {p | andoniIndykHash d t U w p x = andoniIndykHash d t U w p y}) ≤
        Bad.indicator 1 G +
          ENNReal.ofReal (2 * (Real.sqrt (1 - u₂ ^ 2)) ^ t) := by
    intro G
    by_cases hG : G ∈ Bad
    · rw [Set.indicator_of_mem hG]; exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hG, zero_add]
      simp only [Bad, Set.mem_ofPred_eq, not_le] at hG
      have hbd := (measureCollisionProb_ballCarvingHash_bounds hw U
        (gaussProj G x) (gaussProj G y)).2
      have hratio_le :
          (((4 * w) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩
            Metric.ball (gaussProj G x - gaussProj G y) w)) / q ≤
          (Real.sqrt (1 - u₂ ^ 2)) ^ t := by
        by_cases hlt2w : ‖gaussProj G x - gaussProj G y‖ < 2 * w
        · have hle_vol := volume_real_ball_inter_ball_le hw hlt2w
          have hu_gt : u₂ < ‖gaussProj G x - gaussProj G y‖ / (2 * w) :=
            (lt_div_iff₀ (by positivity)).mpr (by linarith)
          have h1_le : 1 - (‖gaussProj G x - gaussProj G y‖ / (2 * w)) ^ 2 ≤ 1 - u₂ ^ 2 := by
            have := pow_le_pow_left₀ hu₂0.le hu_gt.le 2
            linarith
          have hpow_le : (Real.sqrt (1 - (‖gaussProj G x - gaussProj G y‖ / (2 * w)) ^ 2)) ^ t ≤
              (Real.sqrt (1 - u₂ ^ 2)) ^ t :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1_le) t
          have hmul_le : ((4 * w) ^ t)⁻¹ * volume.real (Metric.ball 0 w ∩
              Metric.ball (gaussProj G x - gaussProj G y) w) ≤
              (Real.sqrt (1 - u₂ ^ 2)) ^ t * q := by
            rw [← hvolw]
            have hstep1 := mul_le_mul_of_nonneg_left hle_vol (by positivity : 0 ≤ ((4 * w) ^ t)⁻¹)
            have hstep2 : (Real.sqrt (1 - (‖gaussProj G x - gaussProj G y‖ / (2 * w)) ^ 2)) ^ t *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w) ≤
                (Real.sqrt (1 - u₂ ^ 2)) ^ t *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w) :=
              mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg
            have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ ((4 * w) ^ t)⁻¹)
            linarith
          exact (div_le_iff₀ hq_pos).mpr hmul_le
        · have hemp : Metric.ball (0 : EuclideanSpace ℝ (Fin t)) w ∩
              Metric.ball (gaussProj G x - gaussProj G y) w = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
              Set.mem_empty_iff_false, iff_false, not_and_or, not_lt]
            by_contra h
            push Not at h
            have htri : ‖gaussProj G x - gaussProj G y‖ ≤
                ‖z‖ + ‖z - (gaussProj G x - gaussProj G y)‖ := by
              calc ‖gaussProj G x - gaussProj G y‖
                  = ‖z - (z - (gaussProj G x - gaussProj G y))‖ := by congr 1; abel
                _ ≤ ‖z‖ + ‖z - (gaussProj G x - gaussProj G y)‖ := norm_sub_le _ _
            linarith
          rw [hemp, measureReal_empty, mul_zero, zero_div]
          exact pow_nonneg (Real.sqrt_nonneg _) t
      have hreal : μS.real {ss | ballCarvingHash w U ss (gaussProj G x) =
          ballCarvingHash w U ss (gaussProj G y)} ≤ 2 * (Real.sqrt (1 - u₂ ^ 2)) ^ t := by
        change measureCollisionProb μS (ballCarvingHash w U) (gaussProj G x) (gaussProj G y) ≤ _
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μS _)]
      exact ENNReal.ofReal_le_ofReal hreal
  have hlint_le : andoniIndykMeasure d t U w
      {p | andoniIndykHash d t U w p x = andoniIndykHash d t U w p y} ≤ ENNReal.ofReal p₂ := by
    rw [andoniIndykMeasure, hprod]
    calc ∫⁻ G, μS (Prod.mk G ⁻¹'
            {p | andoniIndykHash d t U w p x = andoniIndykHash d t U w p y}) ∂μG
        ≤ ∫⁻ G, (Bad.indicator 1 G +
            ENNReal.ofReal (2 * (Real.sqrt (1 - u₂ ^ 2)) ^ t)) ∂μG :=
          lintegral_mono hslice_le
      _ = (∫⁻ G, Bad.indicator 1 G ∂μG) +
            (∫⁻ _G, ENNReal.ofReal (2 * (Real.sqrt (1 - u₂ ^ 2)) ^ t) ∂μG) :=
          lintegral_add_right _ measurable_const
      _ = μG Bad + ENNReal.ofReal (2 * (Real.sqrt (1 - u₂ ^ 2)) ^ t) := by
          rw [lintegral_indicator_one hBad_meas, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((Real.sqrt (1 - u₂ ^ 2)) ^ t) +
            ENNReal.ofReal (2 * (Real.sqrt (1 - u₂ ^ 2)) ^ t) := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top μG Bad)]
          exact ENNReal.ofReal_le_ofReal hBad_prob
      _ = ENNReal.ofReal p₂ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [p₂]; ring
  rw [measureCollisionProb, Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal hp₂_pos.le)

/-- **Main single-draw Andoni–Indyk LSH theorem**: for every `c > 1`, `R > 0`, and `ε > 0`, there
exist constants `t ≥ 2`, `U ≥ 1`, `w > 0`, and probabilities `0 < p₂ < p₁ ≤ 1` with
`rho p₁ p₂ ≤ 1 / c ^ 2 + ε` (independent of dimension `d`) such that for EVERY `d : ℕ`,
`andoniIndykHash d t U w` under `andoniIndykMeasure d t U w` is `(dist ≤ R, c * R ≤ dist, p₁, p₂)`-
locality-sensitive. -/
theorem exists_ballCarvingLSH {c R ε : ℝ} (hc : 1 < c) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (t U : ℕ) (w p₁ p₂ : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 0 < w ∧ 0 < p₂ ∧ p₂ < p₁ ∧ p₁ ≤ 1 ∧
      rho p₁ p₂ ≤ 1 / c ^ 2 + ε ∧
      ∀ d : ℕ,
        IsLocalitySensitive
          (measureCollisionProb (andoniIndykMeasure d t U w) (andoniIndykHash d t U w))
          (fun x y ↦ dist x y ≤ R) (fun x y ↦ c * R ≤ dist x y) p₁ p₂ := by
  have hc_pos : 0 < c := by linarith
  obtain ⟨δ, η, ε', hδ_pos, hδ_lt, hη_pos, hε'_pos, hε'_le, hε'_lt1,
    hu₁_pos, hu₁_lt1, hu₂_pos, hu₂_lt1, hu₂_sq_le, hu₂_sq_half, ha_ratio⟩ :=
    exists_ballCarving_params hc hε
  set u₁ : ℝ := Real.sqrt (1 + δ) * η
  set u₂ : ℝ := c * Real.sqrt (1 - δ) * η
  have h1u₁ : 0 < 1 - u₁ ^ 2 := by nlinarith
  have h1u₂ : 0 < 1 - u₂ ^ 2 := by nlinarith
  set a₁ : ℝ := Real.log (1 / (1 - u₁ ^ 2))
  set a₂ : ℝ := Real.log (1 / (1 - u₂ ^ 2))
  have ha₁_pos : 0 < a₁ := Real.log_pos ((one_lt_div h1u₁).mpr (by nlinarith))
  have ha₂_pos : 0 < a₂ := Real.log_pos ((one_lt_div h1u₂).mpr (by nlinarith))
  -- Choose projection dimension `t ≥ 2`.
  set γ_up : ℝ := Real.sqrt ((1 + δ) * Real.exp (-δ))
  have hγ_up_pos : 0 < γ_up := Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.exp_pos _))
  have hγ_up_lt1 : γ_up < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    have hexp : 1 + δ < Real.exp δ := by simpa [add_comm] using Real.add_one_lt_exp hδ_pos.ne'
    have hmul : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-δ)]
  obtain ⟨t₁, ht₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hγ_up_lt1
  set lam : ℝ := (a₂ * ε' / 8) / 96
  have hlam_pos : 0 < lam := by positivity
  set C₀ : ℝ := max 0 (-Real.log lam)
  have hlog96 : ∀ m : ℕ, 1 ≤ m → Real.log (96 * (m : ℝ)) ≤ (a₂ * ε' / 8) * (m : ℝ) + C₀ := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 := Real.log_le_sub_one_of_pos
      (mul_pos hlam_pos (mul_pos (by norm_num : (0 : ℝ) < 96) hm_pos))
    rw [Real.log_mul hlam_pos.ne' (by positivity)] at h1
    have h2 : lam * (96 * (m : ℝ)) = (a₂ * ε' / 8) * (m : ℝ) := by dsimp only [lam]; ring
    have h3 : -Real.log lam ≤ C₀ := le_max_right _ _
    linarith
  set B_t : ℝ := (a₁ / 2 + C₀ + (1 / c ^ 2 + ε') * max 0 (Real.log 3) + Real.log 3 + 1) /
    (ε' * a₂ / 8)
  set t : ℕ := max (max t₁ 2) (⌈B_t⌉₊ + ⌈2 * Real.log 3 / a₂⌉₊ + 2)
  have ht2 : 2 ≤ t := le_trans (le_max_right t₁ 2) (le_max_left _ _)
  have ht_pos : 0 < t := by omega
  have ht_ge_t₁ : t₁ ≤ t := le_trans (le_max_left t₁ 2) (le_max_left _ _)
  have hγ_pow : γ_up ^ t ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hγ_up_pos.le hγ_up_lt1.le ht_ge_t₁).trans ht₁.le
  set p₁ : ℝ := ((1 - u₁ ^ 2) / (96 * (t : ℝ))) * (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1)
  set p₂ : ℝ := 3 * (Real.sqrt (1 - u₂ ^ 2)) ^ t
  set w : ℝ := R / (2 * η)
  have hw_pos : 0 < w := div_pos hR (by positivity)
  have hp₁_pos : 0 < p₁ := mul_pos (div_pos h1u₁ (by positivity))
    (pow_pos (Real.sqrt_pos.mpr h1u₁) _)
  have hp₂_pos : 0 < p₂ := mul_pos (by norm_num) (pow_pos (Real.sqrt_pos.mpr h1u₂) _)
  have hp₁_le1 : p₁ ≤ 1 := by
    have h1 : (1 - u₁ ^ 2) / (96 * (t : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith [sq_nonneg u₁]
    have h2 : (Real.sqrt (1 - u₁ ^ 2)) ^ (t - 1) ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith [sq_nonneg u₁]))
    calc p₁ ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg (Real.sqrt_nonneg _) _) zero_le_one
      _ = 1 := one_mul 1
  have hlog_p₁ : Real.log (1 / p₁) = ((t : ℝ) + 1) / 2 * a₁ + Real.log (96 * (t : ℝ)) := by
    have hp1_eq : 1 / p₁ =
        (96 * (t : ℝ)) * ((1 / (1 - u₁ ^ 2)) * ((Real.sqrt (1 - u₁ ^ 2))⁻¹) ^ (t - 1)) := by
      dsimp only [p₁]
      rw [one_div, mul_inv, inv_div, inv_pow]
      ring
    rw [hp1_eq,
      Real.log_mul (x := 96 * (t : ℝ)) (by positivity) (by positivity),
      Real.log_mul (x := 1 / (1 - u₁ ^ 2)) (by positivity) (by positivity),
      Real.log_pow, Real.log_inv, Real.log_sqrt h1u₁.le]
    have ha1_eq : Real.log (1 - u₁ ^ 2) = -a₁ := by
      dsimp only [a₁]; rw [one_div, Real.log_inv, neg_neg]
    rw [ha1_eq, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    dsimp only [a₁]
    ring
  have hlog_p₂ : Real.log (1 / p₂) = (t : ℝ) / 2 * a₂ - Real.log 3 := by
    have hp2_eq : 1 / p₂ = 3⁻¹ * ((Real.sqrt (1 - u₂ ^ 2))⁻¹) ^ t := by
      dsimp only [p₂]
      rw [one_div, mul_inv, inv_pow]
    rw [hp2_eq, Real.log_mul (x := (3 : ℝ)⁻¹) (by positivity) (by positivity), Real.log_inv,
      Real.log_pow, Real.log_inv, Real.log_sqrt h1u₂.le]
    have ha2_eq : Real.log (1 - u₂ ^ 2) = -a₂ := by
      dsimp only [a₂]; rw [one_div, Real.log_inv, neg_neg]
    rw [ha2_eq]
    ring
  have hlog_p₂_pos : 0 < Real.log (1 / p₂) := by
    rw [hlog_p₂]
    have ht_big : (2 * Real.log 3 / a₂) < (t : ℝ) := by
      have h1 : (⌈2 * Real.log 3 / a₂⌉₊ : ℝ) + 2 ≤ (t : ℝ) := by
        exact_mod_cast le_trans (by omega : ⌈2 * Real.log 3 / a₂⌉₊ + 2 ≤
          ⌈B_t⌉₊ + ⌈2 * Real.log 3 / a₂⌉₊ + 2) (le_max_right _ _)
      linarith [Nat.le_ceil (2 * Real.log 3 / a₂)]
    have hmul : 2 * Real.log 3 < (t : ℝ) * a₂ := (div_lt_iff₀ ha₂_pos).mp ht_big
    linarith
  have hrho_le' : rho p₁ p₂ ≤ 1 / c ^ 2 + ε' := by
    rw [rho, div_le_iff₀ hlog_p₂_pos, hlog_p₁, hlog_p₂]
    have h96 := hlog96 t (by omega)
    have ht_big : B_t ≤ (t : ℝ) := by
      have h1 : (⌈B_t⌉₊ : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast le_trans (by omega : ⌈B_t⌉₊ ≤ ⌈B_t⌉₊ + ⌈2 * Real.log 3 / a₂⌉₊ + 2)
          (le_max_right _ _)
      exact (Nat.le_ceil B_t).trans h1
    have hmul : a₁ / 2 + C₀ + (1 / c ^ 2 + ε') * max 0 (Real.log 3) + Real.log 3 + 1 ≤
        (t : ℝ) * (ε' * a₂ / 8) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε' * a₂ / 8)).mp ht_big
      linarith
    have hlog3_le : (1 / c ^ 2 + ε') * Real.log 3 ≤ (1 / c ^ 2 + ε') * max 0 (Real.log 3) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hta1 : (t : ℝ) / 2 * a₁ ≤ (t : ℝ) / 2 * ((1 / c ^ 2 + ε' / 2) * a₂) :=
      mul_le_mul_of_nonneg_left ha_ratio (by positivity)
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlhs_expand : ((t : ℝ) + 1) / 2 * a₁ + Real.log (96 * (t : ℝ)) =
        (t : ℝ) / 2 * a₁ + a₁ / 2 + Real.log (96 * (t : ℝ)) := by ring
    have hrhs_expand : (1 / c ^ 2 + ε') * ((t : ℝ) / 2 * a₂ - Real.log 3) =
        (t : ℝ) / 2 * ((1 / c ^ 2 + ε' / 2) * a₂) + (a₂ * ε' / 8) * (t : ℝ) +
          (t : ℝ) * (ε' * a₂ / 8) - (1 / c ^ 2 + ε') * Real.log 3 := by ring
    linarith
  have hrho_le : rho p₁ p₂ ≤ 1 / c ^ 2 + ε := hrho_le'.trans (by linarith)
  have hp₂_lt_p₁ : p₂ < p₁ := by
    have hlog_lt : Real.log (1 / p₁) < Real.log (1 / p₂) := by
      have h1 : rho p₁ p₂ < 1 := hrho_le'.trans_lt hε'_lt1
      rwa [rho, div_lt_one hlog_p₂_pos] at h1
    have hdiv_lt : 1 / p₁ < 1 / p₂ :=
      (Real.log_lt_log_iff (one_div_pos.mpr hp₁_pos) (one_div_pos.mpr hp₂_pos)).mp hlog_lt
    rwa [one_div_lt_one_div hp₁_pos hp₂_pos] at hdiv_lt
  -- Choose number of carving layers `U ≥ 1`.
  set q : ℝ := ((4 : ℝ) ^ t)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1)
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hq_pos : 0 < q := mul_pos (by positivity) hvol1_pos
  have hq_lt1 : q < 1 := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1 ⊆
        WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin t ↦ Set.Ioo (-1 : ℝ) 1) := by
      intro x hx i _
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hxi : |x i| < 1 := by
        have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        exact h1.trans_lt hx
      exact abs_lt.mp hxi
    have hbox_meas : MeasurableSet (Set.pi Set.univ fun _ : Fin t ↦ Set.Ioo (-1 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hbox_vol : volume.real ((WithLp.ofLp : EuclideanSpace ℝ (Fin t) → Fin t → ℝ) ⁻¹'
        (Set.pi Set.univ fun _ : Fin t ↦ Set.Ioo (-1 : ℝ) 1)) = (2 : ℝ) ^ t := by
      rw [(PiLp.volume_preserving_ofLp (Fin t)).measureReal_preimage hbox_meas.nullMeasurableSet,
        Measure.real_def, MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Real.volume_Ioo, show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal zero_le_two]
    have hbox_fin : volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin t) → Fin t → ℝ) ⁻¹'
        (Set.pi Set.univ fun _ : Fin t ↦ Set.Ioo (-1 : ℝ) 1)) ≠ ⊤ := by
      rw [(PiLp.volume_preserving_ofLp (Fin t)).measure_preimage hbox_meas.nullMeasurableSet,
        MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_ne_top fun _ _ ↦ by simp [Real.volume_Ioo]
    have hvol_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin t)) 1) ≤ (2 : ℝ) ^ t := by
      rw [← hbox_vol]; exact measureReal_mono hsub hbox_fin
    have hq_le : q ≤ (2 : ℝ) ^ t / (4 : ℝ) ^ t := by
      dsimp only [q]; rw [div_eq_inv_mul]; gcongr
    have h24 : (2 : ℝ) ^ t < (4 : ℝ) ^ t := pow_lt_pow_left₀ (by norm_num) zero_le_two (by omega)
    exact hq_le.trans_lt ((div_lt_one (by positivity)).mpr h24)
  obtain ⟨U₀, hU₀⟩ := exists_pow_lt_of_lt_one
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (pow_pos (Real.sqrt_pos.mpr h1u₂) t))
    (by linarith : 1 - q < 1)
  set U : ℕ := max U₀ 1
  have hU_pow : (1 - q) ^ U ≤ min (1 / 2) ((Real.sqrt (1 - u₂ ^ 2)) ^ t) :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) (le_max_left U₀ 1)).trans hU₀.le
  refine ⟨t, U, w, p₁, p₂, ht2, le_max_right _ _, hw_pos, hp₂_pos, hp₂_lt_p₁, hp₁_le1, hrho_le,
    fun d ↦ ⟨fun x y hnear ↦ ?_, fun x y hfar ↦ ?_⟩⟩
  · exact andoniIndyk_near_le ht2 hw_pos hδ_pos hu₁_pos hu₁_lt1
      (by dsimp only [u₁, w]; field_simp [hη_pos.ne'])
      hγ_pow (hU_pow.trans (min_le_left _ _)) hnear
  · exact andoniIndyk_far_le ht_pos hc_pos hR hw_pos hδ_pos (by linarith) hu₂_pos hu₂_sq_le
      hu₂_sq_half (by dsimp only [u₂, w]; field_simp [hη_pos.ne'])
      (hU_pow.trans (min_le_right _ _)) hfar

/-- **AND-amplified Andoni–Indyk LSH for all `n ≥ 1`**: for every `c > 1`, `R > 0`, and `ε > 0`,
there exist constants `t, U, w, p₁, p₂, C` (independent of `d` and `n`) such that for every
`d : ℕ` and `n ≥ 1`, taking `k = numHashes n p₂` independent copies via `andHash` gives far
collision probability `≤ 1 / n`, near collision probability `≥ p₁ * n ^ (-(1 / c ^ 2 + ε))`, and
evaluation cost `≤ C * (d + 1) * (Real.log n + 1)` per point. -/
theorem exists_andHash_ballCarvingLSH {c R ε : ℝ} (hc : 1 < c) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (t U : ℕ) (w p₁ p₂ C : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 0 < w ∧ 0 < p₂ ∧ p₂ < p₁ ∧ p₁ ≤ 1 ∧ 0 < C ∧
      rho p₁ p₂ ≤ 1 / c ^ 2 + ε ∧
      ∀ (d n : ℕ), 1 ≤ n →
        let k := numHashes n p₂
        let seed := Measure.pi fun _ : Fin k ↦ andoniIndykMeasure d t U w
        let hash := andHash (andoniIndykHash d t U w) k
        IsLocalitySensitive (measureCollisionProb seed hash)
          (fun x y ↦ dist x y ≤ R) (fun x y ↦ c * R ≤ dist x y)
          (p₁ * (n : ℝ) ^ (-(1 / c ^ 2 + ε))) ((n : ℝ)⁻¹) ∧
        ((k * andoniIndykEvalOps d t U : ℕ) : ℝ) ≤ C * ((d : ℝ) + 1) * (Real.log n + 1) := by
  obtain ⟨t, U, w, p₁, p₂, ht2, hU1, hw, hp₂, hp₂₁, hp₁, hrho, hLSH⟩ :=
    exists_ballCarvingLSH hc hR hε
  have hp₁_pos : 0 < p₁ := hp₂.trans hp₂₁
  have hp₂_lt1 : p₂ < 1 := hp₂₁.trans_le hp₁
  have hlog2_pos : 0 < Real.log (1 / p₂) := Real.log_pos (one_lt_one_div hp₂ hp₂_lt1)
  set C : ℝ := (1 / Real.log (1 / p₂) + 1) * ((t : ℝ) + (U : ℝ) * (t : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨t, U, w, p₁, p₂, C, ht2, hU1, hw, hp₂, hp₂₁, hp₁, hC_pos, hrho, fun d n hn ↦ ?_⟩
  intro k seed hash
  have := isProbabilityMeasure_andoniIndykMeasure d t U hw
  have hand := (hLSH d).measureAnd hp₁_pos.le k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfar : p₂ ^ k ≤ (n : ℝ)⁻¹ := by
    have hmul := mul_pow_numHashes_le hn hp₂ hp₂_lt1
    rwa [← le_inv_mul_iff₀ hn_pos, mul_one] at hmul
  have hnear : p₁ * (n : ℝ) ^ (-(1 / c ^ 2 + ε)) ≤ p₁ ^ k := by
    have hk_lt : (k : ℝ) < Real.log n / Real.log (1 / p₂) + 1 := numHashes_lt n hp₂ hp₂_lt1
    have hlog1_nn : 0 ≤ Real.log (1 / p₁) := Real.log_nonneg (one_le_one_div hp₁_pos hp₁)
    have hkb : ((k : ℝ) - 1) * Real.log (1 / p₁) ≤ rho p₁ p₂ * Real.log n := by
      calc ((k : ℝ) - 1) * Real.log (1 / p₁)
          ≤ Real.log n / Real.log (1 / p₂) * Real.log (1 / p₁) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog1_nn
        _ = rho p₁ p₂ * Real.log n := by rw [rho]; ring
    have hkb' : ((k : ℝ) - 1) * Real.log (1 / p₁) ≤ (1 / c ^ 2 + ε) * Real.log n :=
      hkb.trans (mul_le_mul_of_nonneg_right hrho (Real.log_natCast_nonneg n))
    have hlhs_pos : 0 < p₁ * (n : ℝ) ^ (-(1 / c ^ 2 + ε)) :=
      mul_pos hp₁_pos (Real.rpow_pos_of_pos hn_pos _)
    have hrhs_pos : 0 < p₁ ^ k := pow_pos hp₁_pos k
    rw [← Real.log_le_log_iff hlhs_pos hrhs_pos,
      Real.log_mul hp₁_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos, Real.log_pow]
    rw [one_div, Real.log_inv] at hkb'
    linarith
  refine ⟨⟨fun x y hxy ↦ hnear.trans (hand.le_of_near x y hxy),
    fun x y hxy ↦ (hand.le_of_far x y hxy).trans hfar⟩, ?_⟩
  have hk_le : (k : ℝ) ≤ (1 / Real.log (1 / p₂) + 1) * (Real.log n + 1) := by
    have h1 := (numHashes_lt n hp₂ hp₂_lt1).le
    have hlogn_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hinv_pos : 0 < 1 / Real.log (1 / p₂) := one_div_pos.mpr hlog2_pos
    have hprod : (1 / Real.log (1 / p₂) + 1) * (Real.log n + 1) =
        Real.log n / Real.log (1 / p₂) + 1 + Real.log n + 1 / Real.log (1 / p₂) := by ring
    linarith
  have hops_le : (andoniIndykEvalOps d t U : ℝ) ≤
      ((t : ℝ) + (U : ℝ) * (t : ℝ)) * ((d : ℝ) + 1) := by
    simp only [andoniIndykEvalOps, Nat.cast_add, Nat.cast_mul]
    have hprod : ((t : ℝ) + (U : ℝ) * (t : ℝ)) * ((d : ℝ) + 1) =
        (t : ℝ) * (d : ℝ) + (U : ℝ) * (t : ℝ) + (t : ℝ) + (U : ℝ) * (t : ℝ) * (d : ℝ) := by ring
    have hnn1 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hnn2 : (0 : ℝ) ≤ (U : ℝ) * (t : ℝ) * (d : ℝ) := by positivity
    linarith
  rw [Nat.cast_mul]
  calc (k : ℝ) * (andoniIndykEvalOps d t U : ℝ)
      ≤ ((1 / Real.log (1 / p₂) + 1) * (Real.log n + 1)) *
          (((t : ℝ) + (U : ℝ) * (t : ℝ)) * ((d : ℝ) + 1)) :=
        mul_le_mul hk_le hops_le (Nat.cast_nonneg _) (by positivity)
    _ = C * ((d : ℝ) + 1) * (Real.log n + 1) := by dsimp only [C]; ring

/-- **Asymptotic literal `IsRhoLSH` existence**: for every `c > 1`, `R > 0`, and `ε > 0`, there
exist `t, U, w, p₂, N₀` such that for every dimension `d : ℕ` and every `n ≥ N₀`, the AND-amplified
Andoni–Indyk ball-carving family satisfies the literal `IsRhoLSH` specification with exponent
`1 / c ^ 2 + ε` (constant factor `1` on `n ^ (-(1 / c ^ 2 + ε))`). -/
theorem exists_isRhoLSH_eventually {c R ε : ℝ} (hc : 1 < c) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (t U N₀ : ℕ) (w p₂ : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 1 ≤ N₀ ∧ 0 < w ∧ 0 < p₂ ∧ p₂ < 1 ∧
      ∀ (d n : ℕ), N₀ ≤ n →
        IsRhoLSH
          (Measure.pi fun _ : Fin (numHashes n p₂) ↦ andoniIndykMeasure d t U w)
          (andHash (andoniIndykHash d t U w) (numHashes n p₂))
          n (1 / c ^ 2 + ε) c R := by
  obtain ⟨t, U, w, p₁, p₂, C, ht2, hU1, hw, hp₂, hp₂₁, hp₁, _, _, hfam⟩ :=
    exists_andHash_ballCarvingLSH hc hR (half_pos hε)
  have hp₁_pos : 0 < p₁ := hp₂.trans hp₂₁
  set N₀ : ℕ := max 1 ⌈Real.exp (Real.log (1 / p₁) / (ε / 2))⌉₊
  have hN₀1 : 1 ≤ N₀ := le_max_left _ _
  refine ⟨t, U, N₀, w, p₂, ht2, hU1, hN₀1, hw, hp₂, hp₂₁.trans_le hp₁, fun d n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀1.trans hn
  have hLSH := (hfam d n hn1).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfactor : (n : ℝ) ^ (-(1 / c ^ 2 + ε)) ≤ p₁ * (n : ℝ) ^ (-(1 / c ^ 2 + ε / 2)) := by
    have hlog_ge : Real.log (1 / p₁) / (ε / 2) ≤ Real.log n := by
      have hexp_le : Real.exp (Real.log (1 / p₁) / (ε / 2)) ≤ (n : ℝ) := by
        have h1 : (⌈Real.exp (Real.log (1 / p₁) / (ε / 2))⌉₊ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right 1 _).trans hn
        exact (Nat.le_ceil _).trans h1
      have := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at this
    have hmul : Real.log (1 / p₁) ≤ (ε / 2) * Real.log n := by
      have := (div_le_iff₀ (half_pos hε)).mp hlog_ge
      linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn_pos _)
      (mul_pos hp₁_pos (Real.rpow_pos_of_pos hn_pos _)),
      Real.log_mul hp₁_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos, Real.log_rpow hn_pos]
    rw [one_div, Real.log_inv] at hmul
    linarith
  exact ⟨fun x y hxy ↦ hfactor.trans (hLSH.le_of_near x y hxy),
    fun x y hxy ↦ hLSH.le_of_far x y hxy⟩

end Papers.arxiv_2503_13409
