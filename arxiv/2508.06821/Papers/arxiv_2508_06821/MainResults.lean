module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Banerjee, Hiranmoy Garai, Pratikshan
   Mondal, Lakshmi Kanta Dey, "On a novel approach to nonexpansive mappings", arXiv:2508.06821,
   https://arxiv.org/abs/2508.06821v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.PerimetricNonexpansive
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Section 3 Main Results for Perimetric Nonexpansive Mappings

Formalization under standard Lean axioms of Section 3 (`\label{T31}`–`\label{T35}`) of
Banerjee, Garai, Mondal, and Dey, *On a novel approach to nonexpansive mappings*
(`arXiv:2508.06821v1`).

## Main declarations

- `theorem_3_1`, `theorem_3_1_on`: continuity of perimetric nonexpansive mappings on normed
  linear spaces (global and subset forms).
- `theorem_3_2`, `theorem_3_2_on`: closedness of the fixed-point set of a perimetric nonexpansive
  mapping on a normed linear space.
- `theorem_3_3`, `theorem_3_3_rclike`: fixed-point existence on a compact convex subset containing
  `0` in a Banach (or normed) space without periodic points of prime period `2`.
- `theorem_3_3_intended_witness`: joint non-vacuity witness for `theorem_3_3` and
  `theorem_3_4_repaired_of_isClosed` on the closed unit disk in `ℂ`.
- `theorem_3_4_counterexample`, `theorem_3_4_disproof`: concrete counterexample and disproof in `ℂ`
  showing that the literal conclusion of `\label{T34}` (that any orbit subsequence limit `ξ` is
  fixed) does not hold under the stated hypotheses.
- `theorem_3_4_repaired_of_isClosed`, `isClosed_sub_image_of_isCompact`, `theorem_3_4_repaired`,
  `theorem_3_4_repaired_rclike`: repaired existence theorem (`∃ ξ ∈ K, IsFixedPt T ξ`) matching
  the paper's proof, together with the automatic closedness of `(I - T) K` and the sharp form.
- `theorem_3_5`, `theorem_3_5_rclike`: fixed-point existence on a nonempty closed bounded convex
  subset of a Hilbert space (assuming the standard tacit convention `K.Nonempty`).
- `theorem_3_5_intended_witness`: joint non-vacuity witness for `theorem_3_5` on the
  infinite-dimensional real Hilbert space `ℓ²(ℕ)`.
- `theorem_3_5_weak_norm_drop_counterexample`: witness in `ℓ²(ℕ)` illustrating why the proof step
  in `\label{T35}` dropping norm-difference terms along a weakly convergent sequence fails in
  infinite-dimensional Hilbert spaces.

## Source correspondence

- Source file: `Paper.tex`, Section 3 (`Main Results`, lines
  230–355).
- `\label{T31}`: `theorem_3_1`, `theorem_3_1_on`.
- `\label{T32}`: `theorem_3_2`, `theorem_3_2_on`.
- `\label{T33}`: `theorem_3_3`, `theorem_3_3_rclike`, `theorem_3_3_intended_witness`.
- `\label{T34}`: `theorem_3_4_counterexample`, `theorem_3_4_disproof`,
  `theorem_3_4_repaired_of_isClosed`, `isClosed_sub_image_of_isCompact`, `theorem_3_4_repaired`,
  `theorem_3_4_repaired_rclike`.
- `\label{T35}`: `theorem_3_5`, `theorem_3_5_rclike`, `theorem_3_5_intended_witness`,
  `theorem_3_5_weak_norm_drop_counterexample`.

## Formalization notes

- `\label{T34}` (`Paper.tex`, lines 288–308): The literal statement asserts that if some Picard
  orbit `(T^[n] x)` has a subsequence converging to `ξ`, then `ξ` itself is a fixed point of `T`.
  On the closed unit disk `K = Metric.closedBall (0 : ℂ) 1` with the `π/2`-rotation `T z = I * z`,
  every hypothesis holds (even with `x ∈ K` and `ξ ∈ K`), yet `T^[4k] 1 = 1 → 1` and `T 1 = I ≠ 1`
  (`theorem_3_4_counterexample`, `theorem_3_4_disproof`). The proof in the paper instead
  establishes fixed-point existence `∃ ξ ∈ K, IsFixedPt T ξ` (`theorem_3_4_repaired_of_isClosed`
  and `theorem_3_4_repaired`).
- `\label{T35}` proof step (`Paper.tex`, lines 344–346): The theorem statement itself holds under
  the tacit nonemptiness convention `K.Nonempty` (`theorem_3_5`), and is proved via convexity
  collapse to nonexpansiveness together with Browder--Göhde--Kirk. However, lines 344–346 of the
  paper's proof pass from `‖u_{n_k} - Tp‖ ≤ ‖u_{n_k} - Tu_{n_k}‖ + ‖u_{n_k} - p‖ +
  ‖p - u_{n_{k+1}}‖ + ‖u_{n_{k+1}} - u_{n_k}‖` to
  `lim ‖u_{n_k} - Tp‖ ≤ lim ‖u_{n_k} - Tu_{n_k}‖ = 0` using only weak convergence `u_{n_k} ⇀ p`,
  which does not hold in infinite-dimensional Hilbert spaces
  (`theorem_3_5_weak_norm_drop_counterexample`).
-/

public section

namespace Papers.arxiv_2508_06821

open Set Filter Function PaperLib.Topology.FixedPoint
open scoped Topology ComplexOrder ENNReal RealInnerProductSpace

section ContinuityAndFixedPoints

/-- Every perimetric nonexpansive mapping on a normed linear space (real or complex) is
continuous. -/
theorem theorem_3_1 {X : Type*} [NormedAddCommGroup X] {T : X → X}
    (hT : IsPerimetricNonexpansive T) : Continuous T :=
  hT.continuous

/-- Every perimetric nonexpansive mapping on a subset $K$ of a normed linear space is continuous
on $K$. -/
theorem theorem_3_1_on {X : Type*} [NormedAddCommGroup X] {K : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn K T) : ContinuousOn T K :=
  hT.continuousOn

/-- The fixed-point set of a perimetric nonexpansive mapping on a normed linear space (real or
complex) is closed. -/
theorem theorem_3_2 {X : Type*} [NormedAddCommGroup X] {T : X → X}
    (hT : IsPerimetricNonexpansive T) : IsClosed (Function.fixedPoints T) :=
  hT.isClosed_fixedPoints

/-- For a perimetric nonexpansive mapping $T$ on a closed subset $K$ of a normed linear space, the
fixed-point locus $K \cap \mathrm{Fix}(T)$ is closed. -/
theorem theorem_3_2_on {X : Type*} [NormedAddCommGroup X] {K : Set X} (hK : IsClosed K)
    {T : X → X} (hT : IsPerimetricNonexpansiveOn K T) : IsClosed (fixedPointsOn K T) :=
  hT.isClosed_fixedPointsOn hK

end ContinuityAndFixedPoints

section BanachCompactConvex

/-- If $K$ is a compact convex subset containing $0$ in a Banach space (or more generally any real
normed linear space) and $T : K \to K$ is perimetric nonexpansive without periodic points of prime
period $2$, then $T$ has a fixed point in $K$. -/
theorem theorem_3_3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (h0 : (0 : X) ∈ K) {T : X → X}
    (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hper : ∀ x ∈ K, minimalPeriod T x ≠ 2) : ∃ ξ ∈ K, IsFixedPt T ξ :=
  hT.exists_isFixedPt_of_isCompact_of_convex ⟨0, h0⟩ hKcpt hKconv hMaps fun x hx ↦
    Function.minimalPeriod_ne_two_iff.mp (hper x hx)

/-- `RCLike` formulation of the compact convex fixed-point theorem for perimetric nonexpansive
mappings without periodic points of prime period $2$. -/
theorem theorem_3_3_rclike {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {K : Set X} (hKcpt : IsCompact K) (hKconv : Convex 𝕜 K) (h0 : (0 : X) ∈ K)
    {T : X → X} (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hper : ∀ x ∈ K, minimalPeriod T x ≠ 2) : ∃ ξ ∈ K, IsFixedPt T ξ :=
  hT.exists_isFixedPt_of_isCompact_of_convex_of_rclike ⟨0, h0⟩ hKcpt hKconv hMaps fun x hx ↦
    Function.minimalPeriod_ne_two_iff.mp (hper x hx)

/-- Joint non-vacuity witness on the closed unit disk in $\mathbb{C}$: the compact convex set
$K = \overline{B}(0, 1) \ni 0$ and the affine map $T(z) = \frac{1}{4} - \frac{1}{2} z$ satisfy
every hypothesis of `theorem_3_3` and `theorem_3_4_repaired_of_isClosed`, with nonzero fixed
point $\frac{1}{6} \in K$. -/
theorem theorem_3_3_intended_witness :
    let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
    let T : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) - (1 / 2 : ℂ) * z
    IsCompact K ∧ Convex ℝ K ∧ (0 : ℂ) ∈ K ∧
      MapsTo T K K ∧ IsPerimetricNonexpansiveOn K T ∧
      IsClosed ((fun z ↦ z - T z) '' K) ∧
      (∀ w ∈ K, minimalPeriod T w ≠ 2) ∧
      ∃ ξ ∈ K, ξ ≠ 0 ∧ IsFixedPt T ξ := by
  intro K T
  have hKcpt : IsCompact K := isCompact_closedBall 0 1
  have hKconv : Convex ℝ K := convex_closedBall 0 1
  have h0 : (0 : ℂ) ∈ K := Metric.mem_closedBall_self zero_le_one
  have hMaps : MapsTo T K K := by
    intro z hz
    simp only [K, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    calc ‖T z‖ = ‖(1 / 4 : ℂ) - (1 / 2 : ℂ) * z‖ := rfl
      _ ≤ ‖(1 / 4 : ℂ)‖ + ‖(1 / 2 : ℂ) * z‖ := norm_sub_le _ _
      _ = 1 / 4 + (1 / 2 : ℝ) * ‖z‖ := by
          rw [norm_mul]
          norm_num
      _ ≤ 1 / 4 + (1 / 2 : ℝ) * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have hT : IsPerimetricNonexpansiveOn K T := by
    refine (IsPerimetricNonexpansive.of_dist_le fun u v ↦ ?_).isPerimetricNonexpansiveOn K
    rw [dist_eq_norm, dist_eq_norm,
      show T u - T v = (-1 / 2 : ℂ) * (u - v) by dsimp [T]; ring,
      norm_mul]
    have hhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith [norm_nonneg (u - v)]
  have hClosed : IsClosed ((fun z ↦ z - T z) '' K) := by
    have hcont : Continuous (fun z : ℂ ↦ z - T z) :=
      continuous_id.sub (continuous_const.sub (continuous_const.mul continuous_id))
    exact (hKcpt.image hcont).isClosed
  have hper : ∀ w ∈ K, minimalPeriod T w ≠ 2 := by
    intro w _
    rw [Function.minimalPeriod_ne_two_iff]
    intro h2
    have hw : w = (1 / 6 : ℂ) := by
      have hsub : (3 / 4 : ℂ) * (w - (1 / 6 : ℂ)) = 0 := by
        calc (3 / 4 : ℂ) * (w - (1 / 6 : ℂ))
            = w - ((1 / 4 : ℂ) - (1 / 2 : ℂ) * ((1 / 4 : ℂ) - (1 / 2 : ℂ) * w)) := by ring
          _ = w - T (T w) := rfl
          _ = w - w := by rw [h2]
          _ = 0 := sub_self w
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num))
    rw [hw]
    dsimp [T]
    norm_num
  refine ⟨hKcpt, hKconv, h0, hMaps, hT, hClosed, hper, (1 / 6 : ℂ), ?_, ?_, ?_⟩
  · simp [K, Metric.mem_closedBall]
    norm_num
  · norm_num
  · dsimp [IsFixedPt, T]
    norm_num

end BanachCompactConvex

section NormedCompactConvex

/-- Counterexample to the literal conclusion of the orbit-subsequence statement on compact convex
subsets of a normed linear space: on the closed unit disk $K \subseteq \mathbb{C}$, the rotation
$T(z) = i z$ satisfies every hypothesis (including $x, \xi \in K$ and closedness of $(I - T)K$),
and $T^{4k}(1) = 1 \to 1$, yet $1$ is not a fixed point of $T$. -/
theorem theorem_3_4_counterexample :
    ∃ (K : Set ℂ) (T : ℂ → ℂ) (x ξ : ℂ) (φ : ℕ → ℕ),
      IsCompact K ∧ Convex ℝ K ∧ (0 : ℂ) ∈ K ∧
      MapsTo T K K ∧ IsPerimetricNonexpansiveOn K T ∧
      IsClosed ((fun z ↦ z - T z) '' K) ∧
      (∀ w : ℂ, minimalPeriod T w ≠ 2) ∧
      x ∈ K ∧ ξ ∈ K ∧ StrictMono φ ∧
      Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ) ∧
      ¬ IsFixedPt T ξ := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  let T : ℂ → ℂ := fun z ↦ Complex.I * z
  let φ : ℕ → ℕ := fun k ↦ 4 * k
  refine ⟨K, T, 1, 1, φ, isCompact_closedBall 0 1, convex_closedBall 0 1,
    Metric.mem_closedBall_self zero_le_one, ?_, ?_, ?_, ?_,
    by simp [K, Metric.mem_closedBall], by simp [K, Metric.mem_closedBall], ?_, ?_, ?_⟩
  · intro z hz
    simp only [K, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    simpa [T, Complex.norm_I] using hz
  · refine (IsPerimetricNonexpansive.of_dist_le fun u v ↦ ?_).isPerimetricNonexpansiveOn K
    rw [dist_eq_norm, dist_eq_norm, show T u - T v = Complex.I * (u - v) by dsimp [T]; ring,
      norm_mul, Complex.norm_I, one_mul]
  · have hcont : Continuous (fun z : ℂ ↦ z - T z) :=
      continuous_id.sub (continuous_const.mul continuous_id)
    exact ((isCompact_closedBall (0 : ℂ) 1).image hcont).isClosed
  · intro w
    rw [Function.minimalPeriod_ne_two_iff]
    intro h2
    have hneg : -w = w := by
      calc -w = Complex.I * (Complex.I * w) := by
            rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
        _ = T (T w) := rfl
        _ = w := h2
    have hw0 : w = 0 := by
      have : (2 : ℂ) * w = 0 := by
        calc (2 : ℂ) * w = w - (-w) := by ring
          _ = w - w := by rw [hneg]
          _ = 0 := sub_self w
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [T, hw0]
  · intro a b hab
    dsimp [φ]
    omega
  · have h4 : ∀ k : ℕ, T^[4 * k] (1 : ℂ) = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 4 * (k + 1) = 4 + 4 * k by omega, Function.iterate_add_apply, ih]
        simp only [T, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        calc Complex.I * (Complex.I * (Complex.I * (Complex.I * 1)))
            = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
          _ = (-1) * (-1) := by rw [Complex.I_mul_I]
          _ = 1 := by norm_num
    simp [φ, h4]
  · intro h
    have hI : Complex.I = 1 := by simpa [IsFixedPt, T] using h
    have him := congrArg Complex.im hI
    simp at him

/-- Disproof of the literal statement of `\label{T34}` (`Paper.tex`, lines 288–290): it is false
that for every real normed linear space $X$, compact convex $K \ni 0$, perimetric nonexpansive
self-map $T : K \to K$ with $(I - T)K$ closed and no prime-period-$2$ points, any subsequential
limit $\xi$ of a Picard orbit $(T^n x)$ is a fixed point of $T$. -/
theorem theorem_3_4_disproof :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X),
      IsCompact K → Convex ℝ K → (0 : X) ∈ K →
      ∀ (T : X → X), MapsTo T K K → IsPerimetricNonexpansiveOn K T →
      IsClosed ((fun z ↦ z - T z) '' K) →
      (∀ w ∈ K, minimalPeriod T w ≠ 2) →
      ∀ (x ξ : X) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ) → IsFixedPt T ξ) := by
  intro h
  obtain ⟨K, T, x, ξ, φ, hKcpt, hKconv, h0, hMaps, hT, hCl, hper, _, _, hφ, hlim, hnfix⟩ :=
    theorem_3_4_counterexample
  exact hnfix (h ℂ K hKcpt hKconv h0 T hMaps hT hCl (fun w _ ↦ hper w) x ξ φ hφ hlim)

private lemma exists_strictMono_subseq_nat_local {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P (φ k) := by
  let φ0 : {n : ℕ // P n} := ⟨(h 0).choose, (h 0).choose_spec.2⟩
  let step : {n : ℕ // P n} → {n : ℕ // P n} := fun prev ↦
    ⟨(h (prev.1 + 1)).choose, (h (prev.1 + 1)).choose_spec.2⟩
  let seq : ℕ → {n : ℕ // P n} := Nat.rec φ0 (fun _ prev ↦ step prev)
  refine ⟨fun k ↦ (seq k).1, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ (seq k).2⟩
  exact (h ((seq k).1 + 1)).choose_spec.1

/-- Repaired existence theorem matching the proof on compact convex subsets of a real normed
linear space: if $(I - T)(K)$ is closed and $T$ has no periodic points of prime period $2$ in $K$,
then $T$ admits a fixed point in $K$. -/
theorem theorem_3_4_repaired_of_isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (h0 : (0 : X) ∈ K) {T : X → X}
    (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hClosed : IsClosed ((fun z ↦ z - T z) '' K))
    (hper : ∀ w ∈ K, minimalPeriod T w ≠ 2) : ∃ ξ ∈ K, IsFixedPt T ξ := by
  have hcomplete : CompleteSpace K := hKcpt.isComplete.completeSpace_coe
  have hneK : Nonempty K := ⟨⟨0, h0⟩⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hKcpt.isBounded
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by
    dsimp [t]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    linarith
  have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have ht_one_sub : ∀ n : ℕ, 1 - t n = 1 / ((n : ℝ) + 2) := fun n ↦ by dsimp [t]; ring
  let S : ℕ → X → X := fun n x ↦ t n • T x
  have hMaps_S : ∀ n : ℕ, MapsTo (S n) K K := fun n x hx ↦ by
    have hconv := hKconv h0 (hMaps hx) (sub_nonneg.mpr (ht_lt n).le) (ht_pos n).le
      (sub_add_cancel 1 (t n))
    simpa [S] using hconv
  let S_sub : ℕ → K → K := fun n ↦ (hMaps_S n).restrict (S n) K K
  have hSn : ∀ n : ℕ, IsTrianglePerimeterContractionWith (t n) (S_sub n) := by
    intro n
    refine ⟨(ht_pos n).le, ht_lt n, fun x y z hxy hyz hxz ↦ ?_⟩
    have hdist : ∀ u v : K, dist (S_sub n u) (S_sub n v) = t n * dist (T u.1) (T v.1) := by
      intro u v
      rw [Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply, dist_eq_norm,
        dist_eq_norm, show S n u.1 - S n v.1 = t n • (T u.1 - T v.1) by dsimp [S]; module,
        norm_smul_of_nonneg (ht_pos n).le]
    have hperim :
        trianglePerimeter (S_sub n x) (S_sub n y) (S_sub n z) =
          t n * trianglePerimeter (T x.1) (T y.1) (T z.1) := by
      rw [trianglePerimeter_def, trianglePerimeter_def, hdist x y, hdist y z, hdist x z]
      ring
    rw [hperim, trianglePerimeter_def, trianglePerimeter_def, Subtype.dist_eq, Subtype.dist_eq,
      Subtype.dist_eq]
    exact mul_le_mul_of_nonneg_left
      (hT.le x.2 y.2 z.2 (Subtype.coe_ne_coe.mpr hxy) (Subtype.coe_ne_coe.mpr hyz)
        (Subtype.coe_ne_coe.mpr hxz))
      (ht_pos n).le
  have hST_dist : ∀ n : ℕ, ∀ x ∈ K, dist (S n x) (T x) ≤ (1 - t n) * R := by
    intro n x hx
    rw [dist_eq_norm, show S n x - T x = (1 - t n) • ((0 : X) - T x) by dsimp [S]; module,
      norm_smul_of_nonneg (sub_nonneg.mpr (ht_lt n).le), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hR h0 (hMaps hx)) (sub_nonneg.mpr (ht_lt n).le)
  have h1sub_tend : ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
      Tendsto (fun k ↦ (1 - t (ψ k)) * R) atTop (𝓝 0) := by
    intro ψ hψ
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
          (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 1 := by
        ext n
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun k ↦ 1 - t (ψ k)) atTop (𝓝 0) := by
      have heq : (fun k ↦ 1 - t (ψ k)) = (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) ∘ ψ := by
        ext k
        exact ht_one_sub (ψ k)
      rw [heq]
      exact hinv.comp hψ.tendsto_atTop
    simpa using hsub.mul_const R
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, ∃ x : K, IsFixedPt (S_sub n) x
  · obtain ⟨φ, hφ, hφ_fix⟩ := exists_strictMono_subseq_nat_local hinf
    choose x hx_fix using hφ_fix
    have hnorm_tend : Tendsto (fun k ↦ ‖(x k).1 - T (x k).1‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1sub_tend hφ)
        (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      have hfixk : S (φ k) (x k).1 = (x k).1 := congrArg Subtype.val (hx_fix k)
      nth_rw 1 [← hfixk]
      rw [← dist_eq_norm]
      exact hST_dist (φ k) (x k).1 (x k).2
    have hsub_tend : Tendsto (fun k ↦ (x k).1 - T (x k).1) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
    have h0_mem : (0 : X) ∈ (fun z ↦ z - T z) '' K :=
      hClosed.mem_of_tendsto hsub_tend (Eventually.of_forall fun k ↦ ⟨(x k).1, (x k).2, rfl⟩)
    obtain ⟨ξ, hξK, hξeq⟩ := h0_mem
    exact ⟨ξ, hξK, (sub_eq_zero.mp hξeq).symm⟩
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have hp_ex : ∀ k : ℕ, ∃ p : K, minimalPeriod (S_sub (N + k)) p = 2 := by
      intro k
      have hno : ¬ ∃ p : K, IsFixedPt (S_sub (N + k)) p := by
        rintro ⟨p, hp⟩
        exact hN (N + k) (Nat.le_add_right N k) p hp
      by_contra hno2
      push Not at hno2
      exact hno ((hSn (N + k)).exists_isFixedPt hno2)
    choose p hp using hp_ex
    obtain ⟨ξ, hξK, ψ, hψ, hlim⟩ := hKcpt.tendsto_subseq (fun k ↦ (p k).2)
    have hNE : IsNonexpansiveOn K T := hT.isNonexpansiveOn hKconv
    let u : ℕ → X := fun k ↦ (p (ψ k)).1
    let m : ℕ → ℕ := fun k ↦ N + ψ k
    have hm_mono : StrictMono m := fun _ _ h ↦ Nat.add_lt_add_left (hψ h) N
    have hu_mem : ∀ k : ℕ, u k ∈ K := fun k ↦ (p (ψ k)).2
    have hu2 : ∀ k : ℕ, S (m k) (S (m k) (u k)) = u k := fun k ↦
      congrArg Subtype.val (Function.minimalPeriod_eq_two_iff.mp (hp (ψ k))).1
    have hT2_cont : ContinuousOn (fun y : X ↦ T (T y)) K :=
      hT.continuousOn.comp hT.continuousOn hMaps
    have hT2_lim : Tendsto (fun k ↦ T (T (u k))) atTop (𝓝 (T (T ξ))) :=
      (hT2_cont ξ hξK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hu_mem))
    have hdist_tend : Tendsto (fun k ↦ dist (u k) (T (T (u k)))) atTop (𝓝 (dist ξ (T (T ξ)))) :=
      hlim.dist hT2_lim
    have hdist_le : ∀ k : ℕ, dist (u k) (T (T (u k))) ≤ 2 * ((1 - t (m k)) * R) := by
      intro k
      have h1 : dist (u k) (T (S (m k) (u k))) ≤ (1 - t (m k)) * R := by
        nth_rw 1 [← hu2 k]
        exact hST_dist (m k) (S (m k) (u k)) (hMaps_S (m k) (hu_mem k))
      have h2 : dist (T (S (m k) (u k))) (T (T (u k))) ≤ (1 - t (m k)) * R := by
        have hne := hNE (hMaps_S (m k) (hu_mem k)) (hMaps (hu_mem k))
        rw [← dist_eq_norm, ← dist_eq_norm] at hne
        exact hne.trans (hST_dist (m k) (u k) (hu_mem k))
      calc dist (u k) (T (T (u k)))
          ≤ dist (u k) (T (S (m k) (u k))) + dist (T (S (m k) (u k))) (T (T (u k))) :=
            dist_triangle _ _ _
        _ ≤ 2 * ((1 - t (m k)) * R) := by linarith
    have h2tend : Tendsto (fun k ↦ 2 * ((1 - t (m k)) * R)) atTop (𝓝 0) := by
      simpa using (h1sub_tend hm_mono).const_mul 2
    have hdist_zero : dist ξ (T (T ξ)) ≤ 0 :=
      le_of_tendsto_of_tendsto hdist_tend h2tend (Eventually.of_forall hdist_le)
    have hT2ξ : T (T ξ) = ξ := (dist_le_zero.mp hdist_zero).symm
    exact ⟨ξ, hξK, Function.minimalPeriod_ne_two_iff.mp (hper ξ hξK) hT2ξ⟩

/-- On any compact subset $K$ of a real normed linear space, if $T$ is perimetric nonexpansive on
$K$, then $(I - T)(K)$ is automatically closed. -/
theorem isClosed_sub_image_of_isCompact {X : Type*} [NormedAddCommGroup X] {K : Set X}
    (hKcpt : IsCompact K) {T : X → X} (hT : IsPerimetricNonexpansiveOn K T) :
    IsClosed ((fun z ↦ z - T z) '' K) :=
  (hKcpt.image_of_continuousOn (continuousOn_id.sub hT.continuousOn)).isClosed

/-- Sharp repaired existence theorem on compact convex subsets of a real normed linear space:
without completeness or a separate closedness assumption on $(I - T)(K)$, any perimetric
nonexpansive self-map of a compact convex set containing $0$ with no prime-period-$2$ points in $K$
admits a fixed point in $K$. -/
theorem theorem_3_4_repaired {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (h0 : (0 : X) ∈ K) {T : X → X}
    (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hper : ∀ w ∈ K, minimalPeriod T w ≠ 2) : ∃ ξ ∈ K, IsFixedPt T ξ :=
  theorem_3_4_repaired_of_isClosed hKcpt hKconv h0 hMaps hT
    (isClosed_sub_image_of_isCompact hKcpt hT) hper

/-- `RCLike` form of the sharp repaired compact convex existence theorem in a normed linear
space. -/
theorem theorem_3_4_repaired_rclike {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {K : Set X} (hKcpt : IsCompact K) (hKconv : Convex 𝕜 K) (h0 : (0 : X) ∈ K)
    {T : X → X} (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hper : ∀ w ∈ K, minimalPeriod T w ≠ 2) : ∃ ξ ∈ K, IsFixedPt T ξ :=
  hT.exists_isFixedPt_of_isCompact_of_convex_of_rclike ⟨0, h0⟩ hKcpt hKconv hMaps fun x hx ↦
    Function.minimalPeriod_ne_two_iff.mp (hper x hx)

end NormedCompactConvex

section HilbertSpaceTheorem

/-- Every perimetric nonexpansive self-map on a nonempty closed bounded convex subset $K$ of a
real Hilbert space has a fixed point in $K$. -/
theorem theorem_3_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKbdd : Bornology.IsBounded K)
    (hKconv : Convex ℝ K) {T : H → H} (hMaps : MapsTo T K K)
    (hT : IsPerimetricNonexpansiveOn K T) : ∃ p ∈ K, IsFixedPt T p :=
  hT.nonempty_fixedPointsOn_of_innerProductSpace hKne hKbdd hKcl hKconv hMaps

/-- `RCLike` convexity form of the Hilbert-space fixed-point theorem for perimetric nonexpansive
mappings. -/
theorem theorem_3_5_rclike {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKbdd : Bornology.IsBounded K) (hKconv : Convex 𝕜 K) {T : H → H} (hMaps : MapsTo T K K)
    (hT : IsPerimetricNonexpansiveOn K T) : ∃ p ∈ K, IsFixedPt T p :=
  hT.nonempty_fixedPointsOn_of_innerProductSpace_of_rclike hKne hKbdd hKcl hKconv hMaps

/-- Joint non-vacuity witness on the infinite-dimensional real Hilbert space `ℓ²(ℕ)`: the closed
unit ball $K$ and the affine map $T(x) = \frac{1}{4} e_0 - \frac{1}{2} x$ satisfy every
hypothesis of the Hilbert-space fixed-point theorem and admit a nonzero fixed point in $K$. -/
theorem theorem_3_5_intended_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let K : Set H := Metric.closedBall (0 : H) 1
    let T : H → H := fun x ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 4 : ℝ) - (1 / 2 : ℝ) • x
    K.Nonempty ∧ IsClosed K ∧ Bornology.IsBounded K ∧ Convex ℝ K ∧
      MapsTo T K K ∧ IsPerimetricNonexpansiveOn K T ∧
      ∃ p ∈ K, p ≠ 0 ∧ IsFixedPt T p := by
  intro H K T
  have hKne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hKcl : IsClosed K := Metric.isClosed_closedBall
  have hKbdd : Bornology.IsBounded K := Metric.isBounded_closedBall
  have hKconv : Convex ℝ K := convex_closedBall 0 1
  have hnorm_e0 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 4 : ℝ)‖ = 1 / 4 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hMaps : MapsTo T K K := by
    intro x hx
    simp only [K, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖T x‖ ≤ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 4 : ℝ)‖ + ‖(1 / 2 : ℝ) • x‖ :=
          norm_sub_le _ _
      _ = 1 / 4 + (1 / 2 : ℝ) * ‖x‖ := by
          rw [hnorm_e0, norm_smul_of_nonneg (by norm_num)]
      _ ≤ 1 / 4 + (1 / 2 : ℝ) * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have hT : IsPerimetricNonexpansiveOn K T := by
    refine (IsPerimetricNonexpansive.of_dist_le fun x y ↦ ?_).isPerimetricNonexpansiveOn K
    rw [dist_eq_norm, dist_eq_norm,
      show T x - T y = (-1 / 2 : ℝ) • (x - y) by dsimp [T]; module,
      norm_smul, Real.norm_eq_abs]
    have : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [this]
    linarith [norm_nonneg (x - y)]
  refine ⟨hKne, hKcl, hKbdd, hKconv, hMaps, hT,
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 6 : ℝ), ?_, ?_, ?_⟩
  · simp only [K, Metric.mem_closedBall, dist_zero_right]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  · intro heq
    have h0 := congrArg (fun f : H ↦ f 0) heq
    simp [H] at h0
  · change lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 4 : ℝ) -
        (1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 6 : ℝ) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 / 6 : ℝ)
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      lp.single_apply]
    by_cases hn : n = 0 <;> simp [hn]
    norm_num

/-- Infinite-dimensional Hilbert-space counterexample to the norm-drop step in the paper's proof:
in `ℓ²(ℕ)`, the standard orthonormal basis sequence $u_n = e_n$ lies in the closed unit ball $K$,
converges weakly to $0 \in K$, yet satisfies $\|u_n - 0\| = 1$ and $\|u_{n + 1} - u_n\| = \sqrt{2}$
for every $n$, so weak convergence $u_n \rightharpoonup p$ does not imply $\|u_n - p\| \to 0$ or
$\|u_{n + 1} - u_n\| \to 0$. -/
theorem theorem_3_5_weak_norm_drop_counterexample :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let K : Set H := Metric.closedBall (0 : H) 1
    let u : ℕ → H := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)
    let p : H := 0
    (∀ n, u n ∈ K) ∧ p ∈ K ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H p)) ∧
      (∀ n, ‖u n - p‖ = 1) ∧
      (∀ n, ‖u (n + 1) - u n‖ = Real.sqrt 2) ∧
      ¬ Tendsto (fun n ↦ ‖u n - p‖) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ ‖u (n + 1) - u n‖) atTop (𝓝 0) := by
  intro H K u p
  have hmem : ∀ n, u n ∈ K := fun n ↦ by
    simp only [K, u, Metric.mem_closedBall, dist_zero_right]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hp : p ∈ K := Metric.mem_closedBall_self zero_le_one
  have hB_inj : Function.Injective ((topDualPairing ℝ H).flip) := by
    intro x y hxy
    have heval : ∀ ℓ : StrongDual ℝ H, ℓ x = ℓ y := fun ℓ ↦
      congrArg (fun f : StrongDual ℝ H →ₗ[ℝ] ℝ ↦ f ℓ) hxy
    have hinner : inner ℝ (x - y) (x - y) = 0 := by
      have h1 := heval (InnerProductSpace.toDualMap ℝ H (x - y))
      simp only [InnerProductSpace.toDualMap_apply_apply] at h1
      rw [inner_sub_right, h1, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto
      (B := (topDualPairing ℝ H).flip) hB_inj).mpr fun ℓ ↦ ?_
    let y : H := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hval : ∀ n, (topDualPairing ℝ H).flip (toWeakSpace ℝ H (u n)) ℓ = y n := fun n ↦ by
      change ℓ (u n) = y n
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      change inner ℝ y (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) = y n
      rw [lp.inner_single_right]
      simp
    have h0 : (topDualPairing ℝ H).flip (toWeakSpace ℝ H p) ℓ = 0 := by
      change ℓ 0 = 0
      exact map_zero ℓ
    simp_rw [hval, h0]
    have hsum : Summable (fun n ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp y).summable (by norm_num)
    have hsq_tend : Tendsto (fun n ↦ |y n| ^ 2) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt_of_sq_lt_sq' hlt hε.le).2
  have hnorm_p : ∀ n, ‖u n - p‖ = 1 := fun n ↦ by
    simp only [p, u, sub_zero]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hnorm_step : ∀ n, ‖u (n + 1) - u n‖ = Real.sqrt 2 := fun n ↦ by
    have hsq : ‖u (n + 1) - u n‖ ^ 2 = 2 := by
      have hn1 : ‖u (n + 1)‖ = 1 := by
        dsimp [u]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
      have hn0 : ‖u n‖ = 1 := by
        dsimp [u]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
      have horth : inner ℝ (u (n + 1)) (u n) = 0 := by
        dsimp [u]
        rw [lp.inner_single_right]
        simp [lp.single_apply]
      rw [norm_sub_sq_real (u (n + 1)) (u n), hn1, hn0, horth]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (u (n + 1) - u n)), hsq]
  have hnot1 : ¬ Tendsto (fun n ↦ ‖u n - p‖) atTop (𝓝 0) := by
    simp_rw [hnorm_p]
    intro h
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h10
  have hnot2 : ¬ Tendsto (fun n ↦ ‖u (n + 1) - u n‖) atTop (𝓝 0) := by
    simp_rw [hnorm_step]
    intro h
    have h10 : Real.sqrt 2 = 0 := tendsto_nhds_unique tendsto_const_nhds h
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hmem, hp, hweak, hnorm_p, hnorm_step, hnot1, hnot2⟩

end HilbertSpaceTheorem

end Papers.arxiv_2508_06821
