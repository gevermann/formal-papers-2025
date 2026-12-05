module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Schechtman–Zinn Probabilistic Representation and Cone Measure Disintegration

Volume and probability measure properties of unit $l_p^n$-balls $B_p^n$, unit $l_p^n$-spheres
$\partial B_p^n$, and cone probability measures $\mu_p^n$; polar/cone disintegration of Lebesgue
measure on $\mathbb{R}^n$; and the Schechtman–Zinn probabilistic representation of uniform
random vectors on $\partial B_p^n$ and $B_p^n$ via i.i.d. $p$-generalized Gaussian coordinates
($1 \le p < \infty$, $n \ge 1$).

## Main declarations

- `Papers.arxiv_2512_24367.volume_lpBall_pos`,
  `Papers.arxiv_2512_24367.volume_lpBall_ne_top`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_lpBallUniformMeasure`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_coneMeasure`,
  `Papers.arxiv_2512_24367.volume_lpSphere_eq_zero`,
  `Papers.arxiv_2512_24367.coneMeasure_eq_volume_coneSector_div`.
- `Papers.arxiv_2512_24367.volume_cone_sector_rpow`,
  `Papers.arxiv_2512_24367.lintegral_polar_lp`.
- `Papers.arxiv_2512_24367.genGaussianVecMeasure`,
  `Papers.arxiv_2512_24367.genGaussianVecMeasure_def`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_genGaussianVecMeasure`,
  `Papers.arxiv_2512_24367.schechtman_zinn_indep`,
  `Papers.arxiv_2512_24367.schechtman_zinn_sphere`,
  `Papers.arxiv_2512_24367.schechtman_zinn_ball`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 2.2 (lines 354–396): `volume_lpBall_pos`, `volume_lpBall_ne_top`,
    `isProbabilityMeasure_lpBallUniformMeasure`, `isProbabilityMeasure_coneMeasure`,
    `volume_lpSphere_eq_zero`, `coneMeasure_eq_volume_coneSector_div`,
    `volume_cone_sector_rpow`, `lintegral_polar_lp`.
  - Section 2.2, Lemma `Lem:SchAndZinn` (lines 380–396): `genGaussianVecMeasure`,
    `isProbabilityMeasure_genGaussianVecMeasure`, `schechtman_zinn_indep`,
    `schechtman_zinn_sphere`, `schechtman_zinn_ball`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal Pointwise ProbabilityTheory

namespace Papers.arxiv_2512_24367

/-! ### 1. Algebraic Helpers and Volume Properties of $B_p^n$ and $\partial B_p^n$ -/

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma withDensity_restrict_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (f : α → ℝ≥0∞) :
    ((μ.restrict s).withDensity f) sᶜ = 0 := by
  have h0 : (μ.restrict s) sᶜ = 0 := by
    rw [Measure.restrict_apply hs.compl, Set.compl_inter_self, measure_empty]
  rw [withDensity_apply _ hs.compl]
  exact setLIntegral_measure_zero _ _ h0

private lemma lpNorm_radialProj {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : lpNorm p (radialProj p x) = 1 := by
  have hpos : 0 < lpNorm p x := by
    rw [lpNorm_eq_convex]
    exact (Convex.lpNorm_pos_iff (ENNReal.ofReal p) x).mpr hx
  rw [radialProj_def, lpNorm_smul hp, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma radialProj_smul {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) : radialProj p (r • x) = radialProj p x := by
  rw [radialProj_def, radialProj_def, lpNorm_smul hp, abs_of_pos hr, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

private lemma radialProj_eq_self {p : ℝ} {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ lpSphere p n) : radialProj p u = u := by
  rw [radialProj_def, mem_lpSphere_iff.mp hu, inv_one, one_smul]

/-- The unit $l_p^n$-ball $B_p^n$ has strictly positive Lebesgue measure for $1 \le p$ and
$n \ge 1$. -/
theorem volume_lpBall_pos {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    0 < volume (lpBall p n) := by
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : ℝ := (n : ℝ) ^ (-(1 / p))
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-c) c
  have hsub : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Q ⊆ lpBall p n := by
    intro x hx
    rw [mem_lpBall_iff_sum]
    have hcoord : ∀ i : Fin n, |x i| ^ p ≤ (n : ℝ)⁻¹ := fun i ↦ by
      have hi : x i ∈ Set.Icc (-c) c := hx i (Set.mem_univ i)
      have habs : |x i| ≤ c := abs_le.mpr hi
      calc |x i| ^ p ≤ c ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
        _ = (n : ℝ) ^ (-(1 / p) * p) := by dsimp only [c]; rw [← Real.rpow_mul hn0.le]
        _ = (n : ℝ) ^ (-(1 : ℝ)) := by congr 1; field_simp [hp0.ne']
        _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
    calc ∑ i : Fin n, |x i| ^ p ≤ ∑ _ : Fin n, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hn0.ne'
  have hvolQ : volume Q = (ENNReal.ofReal (2 * c)) ^ n := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hpre : volume ((@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Q) = volume Q :=
    (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [hpre, hvolQ]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) n

/-- The unit $l_p^n$-ball $B_p^n$ has finite Lebesgue measure for $1 \le p$ and $n \ge 1$. -/
theorem volume_lpBall_ne_top {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (_hn : 1 ≤ n) :
    volume (lpBall p n) ≠ ∞ := by
  rw [lpBall_eq_unitLpBall]
  exact (MeasureTheory.volume_unitLpBall_lt_top n (by linarith)).ne

/-- The uniform measure `lpBallUniformMeasure p n` on $B_p^n$ is a probability measure for
$1 \le p$ and $n \ge 1$. -/
theorem isProbabilityMeasure_lpBallUniformMeasure {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (lpBallUniformMeasure p n) := by
  rw [lpBallUniformMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (volume_lpBall_pos hp hn).ne' (volume_lpBall_ne_top hp hn)

/-- The cone measure `coneMeasure p n` on $\partial B_p^n$ is a probability measure for
$1 \le p$ and $n \ge 1$. -/
theorem isProbabilityMeasure_coneMeasure {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (coneMeasure p n) := by
  have : IsProbabilityMeasure (lpBallUniformMeasure p n) :=
    isProbabilityMeasure_lpBallUniformMeasure hp hn
  rw [coneMeasure_def]
  exact isProbabilityMeasure_map_of_measurable (lpBallUniformMeasure p n)
    (measurable_radialProj p n)

/-- The unit $l_p^n$-sphere $\partial B_p^n$ has $n$-dimensional Lebesgue measure zero for
$1 \le p$ and $n \ge 1$. -/
theorem volume_lpSphere_eq_zero {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    volume (lpSphere p n) = 0 := by
  have hp0 : 0 < p := by linarith
  by_contra hne
  have hpos : 0 < volume (lpSphere p n) := pos_iff_ne_zero.mpr hne
  have hfin : volume (lpSphere p n) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_lpBall_ne_top hp hn)
      (measure_mono fun x hx ↦ by rw [mem_lpBall_iff hp0, mem_lpSphere_iff.mp hx])
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (lpSphere p n)
  have hc_pos : 0 < c :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos.ne'
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * c ≤ volume (lpBall p n) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · let r : ℕ → ℝ := fun k ↦ 1 / 2 + (k : ℝ) / (2 * N)
      have hr_mem : ∀ k ∈ Finset.range N, r k ∈ Set.Ioc (0 : ℝ) 1 := fun k hk ↦ by
        have hkN : (k : ℝ) < N := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
        refine ⟨by dsimp only [r]; positivity, ?_⟩
        dsimp only [r]
        have hlt : (k : ℝ) / (2 * N) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          linarith
        linarith
      have hr_inj : Set.InjOn r (Finset.range N) := fun k₁ _ k₂ _ h ↦ by
        dsimp only [r] at h
        have h' : (k₁ : ℝ) / (2 * N) = (k₂ : ℝ) / (2 * N) := add_left_cancel h
        have h'' : (k₁ : ℝ) = (k₂ : ℝ) := (div_left_inj₀ (by positivity)).mp h'
        exact Nat.cast_injective h''
      have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k ↦ r k • lpSphere p n) := by
        intro k₁ hk₁ k₂ hk₂ hne12
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, h_eq⟩
        have hnorm : lpNorm p (r k₁ • x₁) = lpNorm p (r k₂ • x₂) := congrArg (lpNorm p) h_eq.symm
        rw [lpNorm_smul hp, lpNorm_smul hp, mem_lpSphere_iff.mp hx₁, mem_lpSphere_iff.mp hx₂,
          mul_one, mul_one, abs_of_pos (hr_mem k₁ hk₁).1, abs_of_pos (hr_mem k₂ hk₂).1] at hnorm
        exact hne12 (hr_inj hk₁ hk₂ hnorm)
      have hmeas : ∀ k ∈ Finset.range N, MeasurableSet (r k • lpSphere p n) := fun k hk ↦ by
        have hne_rk : r k ≠ 0 := (hr_mem k hk).1.ne'
        exact (Homeomorph.smulOfNeZero (r k) hne_rk).isClosedEmbedding.measurableEmbedding
          |>.measurableSet_image.mpr (measurableSet_lpSphere p n)
      have hsub_ball : (⋃ k ∈ Finset.range N, r k • lpSphere p n) ⊆ lpBall p n := by
        rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨hk, rfl⟩, x, hx, rfl⟩
        rw [mem_lpBall_iff hp0, lpNorm_smul hp, mem_lpSphere_iff.mp hx, mul_one,
          abs_of_pos (hr_mem k hk).1]
        exact (hr_mem k hk).2
      have hsum_le : ∑ k ∈ Finset.range N, volume (r k • lpSphere p n) ≤ volume (lpBall p n) := by
        rw [← measure_biUnion_finset hdisj hmeas]
        exact measure_mono hsub_ball
      have hterm_ge : ∀ k ∈ Finset.range N, c ≤ volume (r k • lpSphere p n) := fun k hk ↦ by
        rw [Measure.addHaar_smul_of_nonneg volume (hr_mem k hk).1.le, finrank_euclideanSpace_fin]
        dsimp only [c]
        gcongr
        have hhalf : (1 / 2 : ℝ) ≤ r k := by
          dsimp only [r]
          linarith [show (0 : ℝ) ≤ (k : ℝ) / (2 * N) by positivity]
        exact hhalf
      calc (N : ℝ≥0∞) * c = ∑ _ ∈ Finset.range N, c := by simp
        _ ≤ ∑ k ∈ Finset.range N, volume (r k • lpSphere p n) := Finset.sum_le_sum hterm_ge
        _ ≤ volume (lpBall p n) := hsum_le
  rcases ENNReal.exists_nat_gt (ENNReal.div_ne_top (volume_lpBall_ne_top hp hn) hc_pos.ne') with
    ⟨N, hN⟩
  have hlt : volume (lpBall p n) < (N : ℝ≥0∞) * c :=
    (ENNReal.div_lt_iff (Or.inl hc_pos.ne')
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin))).mp hN
  exact not_lt_of_ge (hbound N) hlt

/-- For every measurable set $A \subseteq \mathbb{R}^n$, the cone measure $\mu_p^n(A)$ equals the
normalized volume $\mathrm{Vol}(\{t a : a \in A \cap \partial B_p^n,\, 0 < t \le 1\}) /
\mathrm{Vol}(B_p^n)$ ($1 \le p$, $n \ge 1$). -/
theorem coneMeasure_eq_volume_coneSector_div {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    coneMeasure p n A = volume (coneSector p n A) / volume (lpBall p n) := by
  have hp0 : 0 < p := by linarith
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [coneMeasure_def, Measure.map_apply (measurable_radialProj p n) hA,
    lpBallUniformMeasure_def, ProbabilityTheory.cond_apply (measurableSet_lpBall p n)]
  have hvol_eq : volume (lpBall p n ∩ (radialProj p) ⁻¹' A) = volume (coneSector p n A) := by
    have hsub1 : coneSector p n A ⊆ lpBall p n ∩ (radialProj p) ⁻¹' A := by
      rw [coneSector_def]
      rintro _ ⟨a, ⟨haA, haS⟩, t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_lpBall_iff hp0, lpNorm_smul hp, mem_lpSphere_iff.mp haS, mul_one, abs_of_pos ht0]
        exact ht1
      · rw [Set.mem_preimage, radialProj_smul hp ht0, radialProj_eq_self haS]
        exact haA
    have hsub2 : lpBall p n ∩ (radialProj p) ⁻¹' A ⊆ coneSector p n A ∪ {0} := by
      rw [coneSector_def]
      intro y ⟨hyB, hyA⟩
      by_cases hy0 : y = 0
      · exact Or.inr hy0
      · have hpos : 0 < lpNorm p y := by
          rw [lpNorm_eq_convex]
          exact (Convex.lpNorm_pos_iff (ENNReal.ofReal p) y).mpr hy0
        refine Or.inl ⟨radialProj p y, ⟨hyA, mem_lpSphere_iff.mpr (lpNorm_radialProj hp hy0)⟩,
          lpNorm p y, ⟨hpos, (mem_lpBall_iff hp0).mp hyB⟩, ?_⟩
        rw [radialProj_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    refine le_antisymm ?_ (measure_mono hsub1)
    calc volume (lpBall p n ∩ (radialProj p) ⁻¹' A)
        ≤ volume (coneSector p n A ∪ {0}) := measure_mono hsub2
      _ ≤ volume (coneSector p n A) + volume ({0} : Set (EuclideanSpace ℝ (Fin n))) :=
          measure_union_le _ _
      _ = volume (coneSector p n A) := by simp
  rw [hvol_eq, div_eq_mul_inv, mul_comm]

/-! ### 2. Polar / Cone Disintegration of Lebesgue Measure on $\mathbb{R}^n$ -/

/-- For every measurable set $A \subseteq \mathbb{R}^n$ and $r > 0$, the Lebesgue measure of the
truncated radial cone $\{y \in \mathbb{R}^n : \|y\|_p^{-1} y \in A \cap \partial B_p^n,\,
0 < \|y\|_p \le r\}$ equals $r^n \mathrm{Vol}(B_p^n) \mu_p^n(A)$ ($1 \le p$, $n \ge 1$). -/
theorem volume_cone_sector_rpow {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) {r : ℝ} (hr : 0 < r) :
    volume {y | radialProj p y ∈ A ∩ lpSphere p n ∧ 0 < lpNorm p y ∧ lpNorm p y ≤ r} =
      ENNReal.ofReal (r ^ n) * volume (lpBall p n) * coneMeasure p n A := by
  have hset :
      {y | radialProj p y ∈ A ∩ lpSphere p n ∧ 0 < lpNorm p y ∧ lpNorm p y ≤ r} =
        r • coneSector p n A := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, coneSector_def]
    constructor
    · rintro ⟨hu, hpos, hle⟩
      refine ⟨(lpNorm p y / r) • radialProj p y,
        ⟨radialProj p y, hu, lpNorm p y / r, ⟨div_pos hpos hr, (div_le_one hr).mpr hle⟩, rfl⟩, ?_⟩
      rw [smul_smul, mul_div_cancel₀ _ hr.ne', radialProj_def, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]
    · rintro ⟨_, ⟨a, ⟨haA, haS⟩, t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
      have hrt : 0 < r * t := mul_pos hr ht0
      rw [smul_smul, radialProj_smul hp hrt, radialProj_eq_self haS, lpNorm_smul hp,
        mem_lpSphere_iff.mp haS, mul_one, abs_of_pos hrt]
      exact ⟨⟨haA, haS⟩, hrt, mul_le_of_le_one_right hr.le ht1⟩
  rw [hset, Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin,
    coneMeasure_eq_volume_coneSector_div hp hn hA, mul_assoc, div_eq_mul_inv,
    mul_left_comm (volume (lpBall p n)),
    ENNReal.mul_inv_cancel (volume_lpBall_pos hp hn).ne' (volume_lpBall_ne_top hp hn), mul_one]

private def polarRadialMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (r ^ (n - 1)))

private def polarScale (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  q.1 • q.2

private def polarDecomp (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (lpNorm p x, radialProj p x)

private lemma polarRadialMeasure_Ioc {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    polarRadialMeasure n (Set.Ioc (0 : ℝ) R) = ENNReal.ofReal (R ^ n / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne0 : n ≠ 0 := by omega
  have hinter : Set.Ioc (0 : ℝ) R ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 R :=
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
  rw [polarRadialMeasure, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, hinter]
  have hint : ∫ r in (0 : ℝ)..R, r ^ (n - 1) = R ^ n / n := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ ↦ t ^ n / n) (x ^ (n - 1)) x :=
      fun x _ ↦ by
        have h1 := (hasDerivAt_pow n x).div_const (n : ℝ)
        simpa only [mul_div_cancel_left₀ _ hn0.ne'] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_pow (n - 1)).intervalIntegrable 0 R)]
    simp [zero_pow hne0]
  rw [intervalIntegral.integral_of_le hR] at hint
  rw [← hint, ofReal_integral_eq_lintegral_ofReal (continuous_pow (n - 1)).integrableOn_Ioc]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ pow_nonneg hr.1.le _

private lemma sigmaFinite_polarRadialMeasure {n : ℕ} (hn : 1 ≤ n) :
    SigmaFinite (polarRadialMeasure n) := by
  refine ⟨⟨⟨fun k : ℕ ↦ if k = 0 then (Set.Ioi (0 : ℝ))ᶜ else Set.Ioc (0 : ℝ) k,
    fun _ ↦ Set.mem_univ _, ?_, ?_⟩⟩⟩
  · intro k
    rcases k with _ | k
    · simp only [↓reduceIte, polarRadialMeasure,
        withDensity_restrict_compl_eq_zero volume measurableSet_Ioi, ENNReal.zero_lt_top]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [polarRadialMeasure_Ioc hn (by positivity)]
      exact ENNReal.ofReal_lt_top
  · ext r
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt r 0 with hr | hr
    · exact ⟨0, by simp [hr]⟩
    · rcases exists_nat_ge r with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Set.mem_Ioc, hr, true_and]
      push_cast
      linarith

private lemma ae_mem_lpSphere_coneMeasure {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ u ∂coneMeasure p n, u ∈ lpSphere p n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [coneMeasure_def]
  change ∀ᵐ u ∂((lpBallUniformMeasure p n).map (radialProj p)), u ∈ lpSphere p n
  simp_rw [mem_lpSphere_iff]
  rw [ae_map_iff (measurable_radialProj p n).aemeasurable
    (measurableSet_eq_fun (measurable_lpNorm p n) measurable_const)]
  have h0 : lpBallUniformMeasure p n {0} = 0 := by
    rw [lpBallUniformMeasure_def, ProbabilityTheory.cond_apply (measurableSet_lpBall p n),
      measure_mono_null Set.inter_subset_right (measure_singleton (0 : EuclideanSpace ℝ (Fin n))),
      mul_zero]
  refine measure_mono_null (fun x hx ↦ ?_) h0
  by_contra hx0
  exact hx (lpNorm_radialProj hp hx0)

private lemma volume_map_polarDecomp {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    volume.map (polarDecomp p) =
      (ENNReal.ofReal n * volume (lpBall p n)) •
        ((polarRadialMeasure n).prod (coneMeasure p n)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : SigmaFinite (polarRadialMeasure n) := sigmaFinite_polarRadialMeasure hn
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  have hdecomp_meas : Measurable (polarDecomp p (n := n)) :=
    (measurable_lpNorm p n).prodMk (measurable_radialProj p n)
  have hsmul_prod :
      (ENNReal.ofReal n * volume (lpBall p n)) • ((polarRadialMeasure n).prod (coneMeasure p n)) =
        ((ENNReal.ofReal n * volume (lpBall p n)) • polarRadialMeasure n).prod
          (coneMeasure p n) := by
    ext W hW
    rw [smul_apply, Measure.prod_apply hW, Measure.prod_apply hW, lintegral_smul_measure]
  have hsf_smul :
      SigmaFinite ((ENNReal.ofReal n * volume (lpBall p n)) • polarRadialMeasure n) := by
    refine ⟨⟨⟨fun k : ℕ ↦ if k = 0 then (Set.Ioi (0 : ℝ))ᶜ else Set.Ioc (0 : ℝ) k,
      fun _ ↦ Set.mem_univ _, ?_, ?_⟩⟩⟩
    · intro k
      rcases k with _ | k
      · simp only [↓reduceIte, smul_apply, smul_eq_mul, polarRadialMeasure,
          withDensity_restrict_compl_eq_zero volume measurableSet_Ioi, mul_zero,
          ENNReal.zero_lt_top]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_apply, smul_eq_mul]
        rw [polarRadialMeasure_Ioc hn (by positivity)]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_lpBall_ne_top hp hn).lt_top)
          ENNReal.ofReal_lt_top
    · ext r
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases le_or_gt r 0 with hr | hr
      · exact ⟨0, by simp [hr]⟩
      · rcases exists_nat_ge r with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Set.mem_Ioc, hr,
          true_and]
        push_cast
        linarith
  rw [hsmul_prod]
  refine (Measure.prod_eq
    (μ := (ENNReal.ofReal n * volume (lpBall p n)) • polarRadialMeasure n)
    (ν := coneMeasure p n) fun s t hs ht ↦ ?_).symm
  rw [smul_apply, Measure.map_apply hdecomp_meas (hs.prod ht)]
  have hpre_eq : polarDecomp p ⁻¹' (s ×ˢ t) = (lpNorm p) ⁻¹' s ∩ (radialProj p) ⁻¹' t := rfl
  rw [hpre_eq, smul_eq_mul]
  let C : ℝ≥0∞ := ENNReal.ofReal n * volume (lpBall p n) * coneMeasure p n t
  have hC_lt : C < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_lpBall_ne_top hp hn).lt_top)
      (measure_lt_top _ _)
  let μ₁ : Measure ℝ := (volume.restrict ((radialProj p) ⁻¹' t)).map (lpNorm p)
  let μ₂ : Measure ℝ := C • polarRadialMeasure n
  have hμ₁_apply : ∀ u : Set ℝ, MeasurableSet u →
      μ₁ u = volume ((lpNorm p) ⁻¹' u ∩ (radialProj p) ⁻¹' t) := fun u hu ↦ by
    rw [Measure.map_apply (measurable_lpNorm p n) hu,
      Measure.restrict_apply ((measurable_lpNorm p n) hu), Set.inter_comm]
  have hμ₂_apply : ∀ u : Set ℝ, μ₂ u = C * polarRadialMeasure n u := fun u ↦ rfl
  have hμ₁_compl : μ₁ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [hμ₁_apply _ measurableSet_Ioi.compl]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))
    have hle : lpNorm p x ≤ 0 := by simpa using hx.1
    have heq0 : lpNorm p x = 0 := le_antisymm hle (lpNorm_nonneg p x)
    rw [lpNorm_eq_convex] at heq0
    exact (Convex.lpNorm_eq_zero_iff (ENNReal.ofReal p) x).mp heq0
  have hμ₂_compl : μ₂ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [hμ₂_apply, polarRadialMeasure,
      withDensity_restrict_compl_eq_zero volume measurableSet_Ioi, mul_zero]
  have hIoc_eq : ∀ R : ℝ, 0 < R → μ₁ (Set.Ioc (0 : ℝ) R) = μ₂ (Set.Ioc (0 : ℝ) R) := by
    intro R hR
    rw [hμ₁_apply _ measurableSet_Ioc, hμ₂_apply, polarRadialMeasure_Ioc hn hR.le]
    have hset_eq : (lpNorm p) ⁻¹' Set.Ioc (0 : ℝ) R ∩ (radialProj p) ⁻¹' t =
        {y | radialProj p y ∈ t ∩ lpSphere p n ∧ 0 < lpNorm p y ∧ lpNorm p y ≤ R} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨hpos, hle⟩, ht_mem⟩ ↦ ?_, fun ⟨⟨ht_mem, _⟩, hpos, hle⟩ ↦ ⟨⟨hpos, hle⟩, ht_mem⟩⟩
      have hy0 : y ≠ 0 := by
        rw [lpNorm_eq_convex] at hpos
        exact (Convex.lpNorm_pos_iff (ENNReal.ofReal p) y).mp hpos
      exact ⟨⟨ht_mem, mem_lpSphere_iff.mpr (lpNorm_radialProj hp hy0)⟩, hpos, hle⟩
    rw [hset_eq, volume_cone_sector_rpow hp hn ht hR]
    dsimp only [C]
    rw [mul_assoc (ENNReal.ofReal n), mul_comm (ENNReal.ofReal n),
      mul_assoc (volume (lpBall p n) * coneMeasure p n t),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hn0.ne', mul_comm, ← mul_assoc]
    ring
  have hrest_Ioc : ∀ R : ℝ, 0 < R →
      μ₁.restrict (Set.Ioc (0 : ℝ) R) = μ₂.restrict (Set.Ioc (0 : ℝ) R) := by
    intro R hR
    have hfin1 : IsFiniteMeasure (μ₁.restrict (Set.Ioc (0 : ℝ) R)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, hIoc_eq R hR, hμ₂_apply, polarRadialMeasure_Ioc hn hR.le]
      exact ENNReal.mul_lt_top hC_lt ENNReal.ofReal_lt_top
    refine MeasureTheory.ext_of_generate_finite
      {S | ∃ l u, id l < id u ∧ Set.Ioc (id l) (id u) = S}
      (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc (f := id) (g := id)) ?_ ?_
    · rintro _ ⟨a, b, _, rfl⟩
      dsimp only [id_eq]
      rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Set.Ioc_inter_Ioc]
      rcases le_or_gt (b ⊓ R) (a ⊔ 0) with hab | hab
      · simp [Set.Ioc_eq_empty_of_le hab]
      · have ha0 : 0 ≤ a ⊔ 0 := le_sup_right
        rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
        · rw [← ha_eq]
          exact hIoc_eq (b ⊓ R) (ha_eq ▸ hab)
        · have hdiff : Set.Ioc (a ⊔ 0) (b ⊓ R) = Set.Ioc 0 (b ⊓ R) \ Set.Ioc 0 (a ⊔ 0) := by
            ext x
            simp only [Set.mem_Ioc, Set.mem_sdiff, not_and, not_le]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨⟨ha_pos.trans h1, h2⟩, fun _ ↦ h1⟩
            · rintro ⟨⟨hx0, h2⟩, h3⟩
              exact ⟨h3 hx0, h2⟩
          have hsub_ioc : Set.Ioc (0 : ℝ) (a ⊔ 0) ⊆ Set.Ioc (0 : ℝ) (b ⊓ R) :=
            Set.Ioc_subset_Ioc_right hab.le
          have hfin_a : μ₁ (Set.Ioc (0 : ℝ) (a ⊔ 0)) ≠ ∞ := by
            rw [hIoc_eq (a ⊔ 0) ha_pos, hμ₂_apply, polarRadialMeasure_Ioc hn ha0]
            exact (ENNReal.mul_lt_top hC_lt ENNReal.ofReal_lt_top).ne
          rw [hdiff, measure_sdiff hsub_ioc measurableSet_Ioc.nullMeasurableSet hfin_a,
            hIoc_eq (b ⊓ R) (ha_pos.trans hab), hIoc_eq (a ⊔ 0) ha_pos,
            measure_sdiff hsub_ioc measurableSet_Ioc.nullMeasurableSet (by
              rw [hμ₂_apply, polarRadialMeasure_Ioc hn ha0]
              exact (ENNReal.mul_lt_top hC_lt ENNReal.ofReal_lt_top).ne)]
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact hIoc_eq R hR
  have hmain : μ₁ s = μ₂ s := by
    have hsplit1 : μ₁ s = μ₁ (s ∩ Set.Ioi 0) + μ₁ (s ∩ (Set.Ioi 0)ᶜ) :=
      (measure_inter_add_sdiff s measurableSet_Ioi).symm
    have hsplit2 : μ₂ s = μ₂ (s ∩ Set.Ioi 0) + μ₂ (s ∩ (Set.Ioi 0)ᶜ) :=
      (measure_inter_add_sdiff s measurableSet_Ioi).symm
    have hc1 : μ₁ (s ∩ (Set.Ioi 0)ᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right hμ₁_compl
    have hc2 : μ₂ (s ∩ (Set.Ioi 0)ᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right hμ₂_compl
    rw [hsplit1, hsplit2, hc1, hc2, add_zero, add_zero]
    have hiUnion : s ∩ Set.Ioi (0 : ℝ) = ⋃ k : ℕ, s ∩ Set.Ioc (0 : ℝ) (k + 1 : ℝ) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · rintro ⟨hrs, hr0⟩
        rcases exists_nat_ge r with ⟨k, hk⟩
        exact ⟨k, hrs, hr0, by linarith⟩
      · rintro ⟨k, hrs, hr0, _⟩
        exact ⟨hrs, hr0⟩
    have hmono : Monotone (fun k : ℕ ↦ s ∩ Set.Ioc (0 : ℝ) (k + 1 : ℝ)) := fun a b hab ↦
      Set.inter_subset_inter_right s (Set.Ioc_subset_Ioc_right (by gcongr))
    have hsup1 := tendsto_nhds_unique (tendsto_measure_iUnion_atTop (μ := μ₁) hmono)
      (tendsto_atTop_iSup fun a b hab ↦ measure_mono (hmono hab))
    have hsup2 := tendsto_nhds_unique (tendsto_measure_iUnion_atTop (μ := μ₂) hmono)
      (tendsto_atTop_iSup fun a b hab ↦ measure_mono (hmono hab))
    rw [hiUnion, hsup1, hsup2]
    refine iSup_congr fun k ↦ ?_
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have h_eq := DFunLike.congr_fun (hrest_Ioc (k + 1 : ℝ) hk_pos) s
    simpa only [Function.comp_apply, Measure.restrict_apply hs] using h_eq
  have hmain' := hmain
  rw [hμ₁_apply s hs, hμ₂_apply s] at hmain'
  dsimp only [C] at hmain'
  rw [hmain']
  ring

private lemma volume_eq_polarDisintegration {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      (ENNReal.ofReal n * volume (lpBall p n)) •
        (((polarRadialMeasure n).prod (coneMeasure p n)).map (polarScale n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hdecomp_meas : Measurable (polarDecomp p (n := n)) :=
    (measurable_lpNorm p n).prodMk (measurable_radialProj p n)
  have hscale_meas : Measurable (polarScale n) := continuous_smul.measurable
  have hae : polarScale n ∘ polarDecomp p =ᵐ[volume] id := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))
    by_contra hx0
    apply hx
    dsimp only [Function.comp_apply, polarScale, polarDecomp, id_eq]
    have hpos : 0 < lpNorm p x := by
      rw [lpNorm_eq_convex]
      exact (Convex.lpNorm_pos_iff (ENNReal.ofReal p) x).mpr hx0
    rw [radialProj_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hmap := congrArg (Measure.map (polarScale n)) (volume_map_polarDecomp hp hn)
  rw [Measure.map_map hscale_meas hdecomp_meas, Measure.map_congr hae, Measure.map_id] at hmap
  ext E hE
  rw [DFunLike.congr_fun hmap E, Measure.map_apply hscale_meas hE, smul_apply,
    smul_apply, Measure.map_apply hscale_meas hE]

/-- Polar/cone disintegration of Lebesgue integration on $\mathbb{R}^n$ with respect to the
$l_p^n$-norm and cone probability measure $\mu_p^n$ ($1 \le p$, $n \ge 1$). -/
theorem lintegral_polar_lp {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x =
      ENNReal.ofReal n * volume (lpBall p n) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
          ∫⁻ u, f (r • u) ∂(coneMeasure p n) := by
  have : SigmaFinite (polarRadialMeasure n) := sigmaFinite_polarRadialMeasure hn
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  have hscale_meas : Measurable (polarScale n) := continuous_smul.measurable
  have huncurry_meas : Measurable (Function.uncurry fun (r : ℝ) (u : EuclideanSpace ℝ (Fin n)) ↦
      f (r • u)) := hf.comp continuous_smul.measurable
  conv_lhs => rw [volume_eq_polarDisintegration hp hn]
  rw [lintegral_smul_measure, lintegral_map hf hscale_meas,
    MeasureTheory.lintegral_prod (fun z ↦ f (polarScale n z)) (hf.comp hscale_meas).aemeasurable,
    smul_eq_mul, polarRadialMeasure]
  dsimp only [polarScale]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (Measurable.lintegral_prod_right huncurry_meas)]
  simp only [Pi.mul_apply]

/-! ### 3. Schechtman–Zinn Probabilistic Representation (`Lem:SchAndZinn`) -/

/-- The joint distribution on `EuclideanSpace ℝ (Fin n)` of a random vector with i.i.d.
$p$-generalized Gaussian coordinates ($1 \le p < \infty$). -/
def genGaussianVecMeasure (p : ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ genGaussianMeasure p)).map (WithLp.equiv 2 (Fin n → ℝ)).symm

/-- Definitional expansion of `genGaussianVecMeasure`. -/
theorem genGaussianVecMeasure_def (p : ℝ) (n : ℕ) :
    genGaussianVecMeasure p n =
      (Measure.pi (fun _ : Fin n ↦ genGaussianMeasure p)).map
        (WithLp.equiv 2 (Fin n → ℝ)).symm := by rfl

/-- The i.i.d. $p$-generalized Gaussian vector law `genGaussianVecMeasure p n` is a probability
measure for $1 \le p$. -/
theorem isProbabilityMeasure_genGaussianVecMeasure {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    IsProbabilityMeasure (genGaussianVecMeasure p n) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (genGaussianMeasure p) :=
    fun _ ↦ isProbabilityMeasure_genGaussianMeasure hp
  rw [genGaussianVecMeasure_def]
  exact isProbabilityMeasure_map_of_measurable _
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable

private def genGaussianVecPDF (p : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (genGaussianConst p)⁻¹ ^ n * Real.exp (- (lpNorm p x) ^ p / p)

private lemma genGaussianVecPDF_eq_prod {p : ℝ} (hp : 1 ≤ p) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (genGaussianVecPDF p n x) =
      ∏ i : Fin n, ENNReal.ofReal (genGaussianPDF p (x i)) := by
  have hp0 : 0 < p := by linarith
  have hconst_nn : 0 ≤ (genGaussianConst p)⁻¹ := inv_nonneg.mpr (genGaussianConst_pos hp).le
  have hterm_nn : ∀ i : Fin n, 0 ≤ genGaussianPDF p (x i) := fun i ↦ by
    rw [genGaussianPDF_def]
    exact mul_nonneg hconst_nn (Real.exp_pos _).le
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hterm_nn i]
  congr 1
  simp only [genGaussianVecPDF, genGaussianPDF_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, lpNorm_eq_convex,
    Convex.lpNorm_ofReal_rpow_eq_sum hp0]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma genGaussianVecMeasure_eq_withDensity {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    genGaussianVecMeasure p n =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (genGaussianVecPDF p n x)) := by
  have hpdf_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (genGaussianPDF p t)) := by
    have heq : genGaussianPDF p =
        fun t : ℝ ↦ (genGaussianConst p)⁻¹ * Real.exp (- |t| ^ p / p) :=
      funext (genGaussianPDF_def p)
    rw [heq]
    fun_prop
  have hpi_eq : Measure.pi (fun _ : Fin n ↦ genGaussianMeasure p) =
      volume.withDensity (fun x : Fin n → ℝ ↦
        ∏ i : Fin n, ENNReal.ofReal (genGaussianPDF p (x i))) := by
    have : ∀ _ : Fin n, IsProbabilityMeasure (genGaussianMeasure p) :=
      fun _ ↦ isProbabilityMeasure_genGaussianMeasure hp
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hprod_ind :
        (Set.pi Set.univ s).indicator
          (fun x : Fin n → ℝ ↦ ∏ i : Fin n, ENNReal.ofReal (genGaussianPDF p (x i))) =
        fun x : Fin n → ℝ ↦ ∏ i : Fin n, (s i).indicator
          (fun t : ℝ ↦ ENNReal.ofReal (genGaussianPDF p t)) (x i) := by
      ext x
      by_cases hx : x ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
        rcases hx with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hprod_ind]
    change ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, (s i).indicator
        (fun t : ℝ ↦ ENNReal.ofReal (genGaussianPDF p t)) (x i)
        ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) =
      ∏ i : Fin n, genGaussianMeasure p (s i)
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ (volume : Measure ℝ))
      fun i ↦ hpdf_meas.indicator (hs i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), ← genGaussianMeasure_def]
  ext E hE
  rw [genGaussianVecMeasure_def]
  change (Measure.map (@WithLp.toLp 2 (Fin n → ℝ))
      (Measure.pi fun _ : Fin n ↦ genGaussianMeasure p)) E = _
  rw [Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable hE, hpi_eq,
    withDensity_apply _ ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable hE),
    withDensity_apply _ hE]
  have hcomp :
      (fun x : Fin n → ℝ ↦ ∏ i : Fin n, ENNReal.ofReal (genGaussianPDF p (x i))) =
        fun x : Fin n → ℝ ↦
          ENNReal.ofReal (genGaussianVecPDF p n (@WithLp.toLp 2 (Fin n → ℝ) x)) := by
    ext x
    simp only [genGaussianVecPDF_eq_prod hp]
  rw [hcomp]
  have hmeas_g : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (genGaussianVecPDF p n y)) := by
    simp_rw [genGaussianVecPDF_eq_prod hp]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      hpdf_meas.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable
  rw [← setLIntegral_map hE hmeas_g (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable,
    (PiLp.volume_preserving_toLp (ι := Fin n)).map_eq]

private def genGaussianNormMeasure (p : ℝ) (n : ℕ) : Measure ℝ :=
  (polarRadialMeasure n).withDensity fun r ↦
    ENNReal.ofReal n * volume (lpBall p n) *
      ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n * Real.exp (- r ^ p / p))

private lemma sigmaFinite_genGaussianNormMeasure {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    SigmaFinite (genGaussianNormMeasure p n) := by
  have : SigmaFinite (polarRadialMeasure n) := sigmaFinite_polarRadialMeasure hn
  refine ⟨⟨⟨fun k : ℕ ↦ if k = 0 then (Set.Ioi (0 : ℝ))ᶜ else Set.Ioc (0 : ℝ) k,
    fun _ ↦ Set.mem_univ _, ?_, ?_⟩⟩⟩
  · intro k
    rcases k with _ | k
    · simp only [↓reduceIte, genGaussianNormMeasure, withDensity_apply _ measurableSet_Ioi.compl]
      rw [polarRadialMeasure,
        setLIntegral_measure_zero _ _
          (withDensity_restrict_compl_eq_zero volume measurableSet_Ioi _)]
      exact ENNReal.zero_lt_top
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [genGaussianNormMeasure, withDensity_apply _ measurableSet_Ioc]
      push_cast
      have hbd : ∀ r ∈ Set.Ioc (0 : ℝ) (k + 1 : ℝ),
          ENNReal.ofReal n * volume (lpBall p n) *
            ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n * Real.exp (- r ^ p / p)) ≤
          ENNReal.ofReal n * volume (lpBall p n) * ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n) :=
        fun r hr ↦ by
          gcongr
          have hexp_le : Real.exp (- r ^ p / p) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hp0 : 0 < p := by linarith
            have hrp : 0 ≤ r ^ p := Real.rpow_nonneg hr.1.le p
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrp) hp0.le
          exact mul_le_of_le_one_right
            (pow_nonneg (inv_nonneg.mpr (genGaussianConst_pos hp).le) n) hexp_le
      calc ∫⁻ r in Set.Ioc (0 : ℝ) (k + 1 : ℝ),
              ENNReal.ofReal n * volume (lpBall p n) *
                ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n * Real.exp (- r ^ p / p))
            ∂polarRadialMeasure n
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (k + 1 : ℝ),
              ENNReal.ofReal n * volume (lpBall p n) * ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n)
            ∂polarRadialMeasure n :=
            setLIntegral_mono' measurableSet_Ioc hbd
        _ = (ENNReal.ofReal n * volume (lpBall p n) * ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n)) *
              polarRadialMeasure n (Set.Ioc (0 : ℝ) (k + 1 : ℝ)) :=
            setLIntegral_const (μ := polarRadialMeasure n) (Set.Ioc (0 : ℝ) (k + 1 : ℝ)) _
        _ < ∞ := by
            rw [polarRadialMeasure_Ioc hn (by positivity)]
            exact ENNReal.mul_lt_top
              (ENNReal.mul_lt_top
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_lpBall_ne_top hp hn).lt_top)
                ENNReal.ofReal_lt_top)
              ENNReal.ofReal_lt_top
  · ext r
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt r 0 with hr | hr
    · exact ⟨0, by simp [hr]⟩
    · rcases exists_nat_ge r with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Set.mem_Ioc, hr, true_and]
      push_cast
      linarith

private lemma genGaussianVecMeasure_map_polarDecomp {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (genGaussianVecMeasure p n).map (polarDecomp p) =
      (genGaussianNormMeasure p n).prod (coneMeasure p n) := by
  have : SigmaFinite (genGaussianNormMeasure p n) := sigmaFinite_genGaussianNormMeasure hp hn
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  have hdecomp_meas : Measurable (polarDecomp p (n := n)) :=
    (measurable_lpNorm p n).prodMk (measurable_radialProj p n)
  have hvec_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (genGaussianVecPDF p n y)) := by
    unfold genGaussianVecPDF
    fun_prop
  refine (Measure.prod_eq (μ := genGaussianNormMeasure p n) (ν := coneMeasure p n)
    fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hdecomp_meas (hs.prod ht),
    genGaussianVecMeasure_eq_withDensity hp n, withDensity_apply _ (hdecomp_meas (hs.prod ht)),
    ← lintegral_indicator (hdecomp_meas (hs.prod ht)),
    lintegral_polar_lp hp hn (hvec_meas.indicator (hdecomp_meas (hs.prod ht)))]
  have hinner : ∀ r : ℝ, 0 < r →
      (∫⁻ u, (polarDecomp p ⁻¹' (s ×ˢ t)).indicator
          (fun y ↦ ENNReal.ofReal (genGaussianVecPDF p n y)) (r • u) ∂coneMeasure p n) =
        s.indicator (fun r' ↦ ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n *
          Real.exp (- r' ^ p / p))) r * coneMeasure p n t := by
    intro r hr
    have hcongr : (fun u ↦ (polarDecomp p ⁻¹' (s ×ˢ t)).indicator
          (fun y ↦ ENNReal.ofReal (genGaussianVecPDF p n y)) (r • u)) =ᵐ[coneMeasure p n]
        fun u ↦ s.indicator (fun r' ↦ ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n *
          Real.exp (- r' ^ p / p))) r * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
      filter_upwards [ae_mem_lpSphere_coneMeasure hp hn] with u hu
      have hnorm_ru : lpNorm p (r • u) = r := by
        rw [lpNorm_smul hp, mem_lpSphere_iff.mp hu, mul_one, abs_of_pos hr]
      have hproj_ru : radialProj p (r • u) = u := by
        rw [radialProj_smul hp hr, radialProj_eq_self hu]
      by_cases hrs : r ∈ s <;> by_cases hut : u ∈ t <;>
        simp [polarDecomp, hnorm_ru, hproj_ru, genGaussianVecPDF, hrs, hut]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (measurable_const.indicator ht),
      lintegral_indicator ht, setLIntegral_const, one_mul]
  have houter :
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ u, (polarDecomp p ⁻¹' (s ×ˢ t)).indicator
          (fun y ↦ ENNReal.ofReal (genGaussianVecPDF p n y)) (r • u) ∂coneMeasure p n) =
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        s.indicator (fun r' ↦ ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n *
          Real.exp (- r' ^ p / p))) r) * coneMeasure p n t := by
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hinner r hr, mul_assoc]
  rw [houter, ← mul_assoc]
  congr 1
  have hmeas_ind : Measurable ((Set.Ioi (0 : ℝ)).indicator fun r : ℝ ↦
      ENNReal.ofReal (r ^ (n - 1)) *
        s.indicator (fun r' ↦ ENNReal.ofReal ((genGaussianConst p)⁻¹ ^ n *
          Real.exp (- r' ^ p / p))) r) :=
    ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hs)).indicator measurableSet_Ioi
  rw [genGaussianNormMeasure, withDensity_apply _ hs, polarRadialMeasure,
    setLIntegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop) hs,
    ← lintegral_indicator hs, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul _ hmeas_ind]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr0 : r ∈ Set.Ioi (0 : ℝ) <;> by_cases hrs : r ∈ s <;>
    simp [hr0, hrs, mul_assoc, mul_left_comm]

private lemma isProbabilityMeasure_genGaussianNormMeasure {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) : IsProbabilityMeasure (genGaussianNormMeasure p n) := by
  have : IsProbabilityMeasure (genGaussianVecMeasure p n) :=
    isProbabilityMeasure_genGaussianVecMeasure hp n
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  have hdecomp_meas : Measurable (polarDecomp p (n := n)) :=
    (measurable_lpNorm p n).prodMk (measurable_radialProj p n)
  have hprob : IsProbabilityMeasure ((genGaussianNormMeasure p n).prod (coneMeasure p n)) := by
    rw [← genGaussianVecMeasure_map_polarDecomp hp hn]
    exact isProbabilityMeasure_map_of_measurable (genGaussianVecMeasure p n) hdecomp_meas
  refine ⟨?_⟩
  have h1 := hprob.measure_univ
  rw [← Set.univ_prod_univ, Measure.prod_prod] at h1
  simpa using h1

/-- Schechtman–Zinn lemma (part 2): for $Y = (Y_1, \dots, Y_n)$ with i.i.d. $p$-generalized
Gaussian coordinates ($1 \le p < \infty$, $n \ge 1$), the normalized vector $Y / \|Y\|_p$ has the
cone probability measure $\mu_p^n$. -/
theorem schechtman_zinn_sphere {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (genGaussianVecMeasure p n).map (radialProj p) = coneMeasure p n := by
  have : IsProbabilityMeasure (genGaussianNormMeasure p n) :=
    isProbabilityMeasure_genGaussianNormMeasure hp hn
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  have hdecomp_meas : Measurable (polarDecomp p (n := n)) :=
    (measurable_lpNorm p n).prodMk (measurable_radialProj p n)
  have hsnd : radialProj p (n := n) = Prod.snd ∘ polarDecomp p := rfl
  rw [hsnd, ← Measure.map_map measurable_snd hdecomp_meas,
    genGaussianVecMeasure_map_polarDecomp hp hn]
  ext E hE
  rw [Measure.map_apply measurable_snd hE, ← Set.univ_prod, Measure.prod_prod, measure_univ,
    one_mul]

/-- Schechtman–Zinn lemma (part 1): for $Y = (Y_1, \dots, Y_n)$ with i.i.d. $p$-generalized
Gaussian coordinates ($1 \le p < \infty$, $n \ge 1$), the normalized direction $Y / \|Y\|_p$ and
the $l_p^n$-norm $\|Y\|_p$ are independent. -/
theorem schechtman_zinn_indep {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.IndepFun (radialProj p) (lpNorm p) (genGaussianVecMeasure p n) := by
  have : IsProbabilityMeasure (genGaussianVecMeasure p n) :=
    isProbabilityMeasure_genGaussianVecMeasure hp n
  have : IsProbabilityMeasure (genGaussianNormMeasure p n) :=
    isProbabilityMeasure_genGaussianNormMeasure hp hn
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_radialProj p n).aemeasurable (measurable_lpNorm p n).aemeasurable]
  have hdecomp_meas : Measurable (polarDecomp p (n := n)) :=
    (measurable_lpNorm p n).prodMk (measurable_radialProj p n)
  have hswap : (fun y : EuclideanSpace ℝ (Fin n) ↦ (radialProj p y, lpNorm p y)) =
      Prod.swap ∘ polarDecomp p := rfl
  have hfst : lpNorm p (n := n) = Prod.fst ∘ polarDecomp p := rfl
  have hmap_fst : (genGaussianVecMeasure p n).map (lpNorm p) = genGaussianNormMeasure p n := by
    rw [hfst, ← Measure.map_map measurable_fst hdecomp_meas,
      genGaussianVecMeasure_map_polarDecomp hp hn]
    ext E hE
    rw [Measure.map_apply measurable_fst hE, ← Set.prod_univ, Measure.prod_prod, measure_univ,
      mul_one]
  rw [hswap, ← Measure.map_map measurable_swap hdecomp_meas,
    genGaussianVecMeasure_map_polarDecomp hp hn, schechtman_zinn_sphere hp hn, hmap_fst]
  refine (Measure.prod_eq (μ := coneMeasure p n) (ν := genGaussianNormMeasure p n)
    fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod, Measure.prod_prod,
    mul_comm]

private def ballRadialMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (n * r ^ (n - 1))

private lemma ballRadialMeasure_Ioc {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ballRadialMeasure n (Set.Ioc (0 : ℝ) R) = ENNReal.ofReal (R ^ n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinter : Set.Ioc (0 : ℝ) R ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 R :=
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
  rw [ballRadialMeasure, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc, max_self, inf_of_le_left hR1]
  have heq : (∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (n * r ^ (n - 1))) =
      ENNReal.ofReal n * polarRadialMeasure n (Set.Ioc (0 : ℝ) R) := by
    rw [polarRadialMeasure, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, hinter,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r _hr ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  rw [heq, polarRadialMeasure_Ioc hn hR0, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    mul_div_cancel₀ _ hn0.ne']

private lemma ballRadialMeasure_compl_Ioc (n : ℕ) :
    ballRadialMeasure n (Set.Ioc (0 : ℝ) 1)ᶜ = 0 :=
  withDensity_restrict_compl_eq_zero volume measurableSet_Ioc _

private lemma uniformMeasure_map_rpow_inv_eq {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) =
      ballRadialMeasure n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_meas : Measurable (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) :=
    measurable_id.pow_const _
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hprob_map : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map
      (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹))) :=
    isProbabilityMeasure_map_of_measurable _ hpow_meas
  have hfin1 : IsFiniteMeasure ((TauCeti.Probability.uniformMeasure 0 1).map
      (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹))) := inferInstance
  have hIoc : ∀ R : ℝ, 0 < R → R ≤ 1 →
      ((TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)))
        (Set.Ioc (0 : ℝ) R) = ballRadialMeasure n (Set.Ioc (0 : ℝ) R) := by
    intro R hR0 hR1
    rw [Measure.map_apply hpow_meas measurableSet_Ioc, TauCeti.Probability.uniformMeasure_apply,
      sub_zero, ENNReal.ofReal_one, inv_one, one_mul, ballRadialMeasure_Ioc hn hR0.le hR1]
    have hpre : ((fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) ⁻¹' Set.Ioc (0 : ℝ) R) ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) (R ^ n) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hle⟩, hu0, _⟩
        refine ⟨hu0, ?_⟩
        calc u = (u ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := by
              rw [← Real.rpow_mul hu0.le, inv_mul_cancel₀ hn0.ne', Real.rpow_one]
          _ ≤ R ^ (n : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) hle hn0.le
          _ = R ^ n := Real.rpow_natCast R n
      · rintro ⟨hu0, hle⟩
        have hRn1 : R ^ n ≤ 1 := pow_le_one₀ hR0.le hR1
        refine ⟨⟨Real.rpow_pos_of_pos hu0 _, ?_⟩, hu0, hle.trans hRn1⟩
        calc u ^ ((n : ℝ)⁻¹) ≤ (R ^ n) ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow hu0.le hle (inv_nonneg.mpr hn0.le)
          _ = (R ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by rw [Real.rpow_natCast]
          _ = R := by rw [← Real.rpow_mul hR0.le, mul_inv_cancel₀ hn0.ne', Real.rpow_one]
    rw [hpre, Real.volume_Ioc, sub_zero]
  refine MeasureTheory.ext_of_generate_finite
    {S | ∃ l u, id l < id u ∧ Set.Ioc (id l) (id u) = S}
    (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc (f := id) (g := id)) ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    dsimp only [id_eq]
    have hrestrict : ∀ μ : Measure ℝ, μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0 →
        μ (Set.Ioc a b) = μ (Set.Ioc a b ∩ Set.Ioc (0 : ℝ) 1) := fun μ hcompl ↦ by
      have hsplit := measure_inter_add_sdiff (Set.Ioc a b) (t := Set.Ioc (0 : ℝ) 1)
        measurableSet_Ioc (μ := μ)
      have hdiff0 : μ (Set.Ioc a b \ Set.Ioc (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun x (hx : x ∈ Set.Ioc a b \ Set.Ioc (0 : ℝ) 1) ↦ hx.2) hcompl
      rw [← hsplit, hdiff0, add_zero]
    have hc1 : ((TauCeti.Probability.uniformMeasure 0 1).map
        (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹))) (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply hpow_meas measurableSet_Ioc.compl,
        TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
      refine measure_mono_null (fun u ⟨hu_not, hu0, hu1⟩ ↦ hu_not ?_) measure_empty
      exact ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_le_one hu0.le hu1 (inv_nonneg.mpr hn0.le)⟩
    rw [hrestrict _ hc1, hrestrict _ (ballRadialMeasure_compl_Ioc n), Set.Ioc_inter_Ioc]
    rcases le_or_gt (b ⊓ 1) (a ⊔ 0) with hab | hab
    · simp [Set.Ioc_eq_empty_of_le hab]
    · have ha0 : 0 ≤ a ⊔ 0 := le_sup_right
      have hb1 : b ⊓ 1 ≤ 1 := inf_le_right
      rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
      · rw [← ha_eq]
        exact hIoc (b ⊓ 1) (ha_eq ▸ hab) hb1
      · have hdiff : Set.Ioc (a ⊔ 0) (b ⊓ 1) = Set.Ioc 0 (b ⊓ 1) \ Set.Ioc 0 (a ⊔ 0) := by
          ext x
          simp only [Set.mem_Ioc, Set.mem_sdiff, not_and, not_le]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨ha_pos.trans h1, h2⟩, fun _ ↦ h1⟩
          · rintro ⟨⟨hx0, h2⟩, h3⟩
            exact ⟨h3 hx0, h2⟩
        have hsub_ioc : Set.Ioc (0 : ℝ) (a ⊔ 0) ⊆ Set.Ioc (0 : ℝ) (b ⊓ 1) :=
          Set.Ioc_subset_Ioc_right hab.le
        have hfin_a : ((TauCeti.Probability.uniformMeasure 0 1).map
            (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹))) (Set.Ioc (0 : ℝ) (a ⊔ 0)) ≠ ∞ :=
          measure_ne_top _ _
        have hfin_b : ballRadialMeasure n (Set.Ioc (0 : ℝ) (a ⊔ 0)) ≠ ∞ := by
          rw [ballRadialMeasure_Ioc hn ha0 (hab.le.trans hb1)]
          exact ENNReal.ofReal_ne_top
        rw [hdiff, measure_sdiff hsub_ioc measurableSet_Ioc.nullMeasurableSet hfin_a,
          measure_sdiff hsub_ioc measurableSet_Ioc.nullMeasurableSet hfin_b,
          hIoc (b ⊓ 1) (ha_pos.trans hab) hb1,
          hIoc (a ⊔ 0) ha_pos (hab.le.trans hb1)]
  · rw [@measure_univ _ _ _ hprob_map]
    have hsplit := measure_inter_add_sdiff (Set.univ : Set ℝ) (t := Set.Ioc (0 : ℝ) 1)
      measurableSet_Ioc (μ := ballRadialMeasure n)
    simp only [Set.univ_inter, ← Set.compl_eq_univ_sdiff] at hsplit
    rw [← hsplit, ballRadialMeasure_compl_Ioc n, add_zero,
      ballRadialMeasure_Ioc hn zero_le_one le_rfl, one_pow, ENNReal.ofReal_one]

/-- Schechtman–Zinn lemma (part 3): for $Y = (Y_1, \dots, Y_n)$ with i.i.d. $p$-generalized
Gaussian coordinates ($1 \le p < \infty$, $n \ge 1$) and an independent uniform random variable
$U \sim \mathrm{Unif}([0, 1])$, the random vector $U^{1/n} Y / \|Y\|_p$ is uniformly distributed
on the unit $l_p^n$-ball $B_p^n$. -/
theorem schechtman_zinn_ball {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p n)).map
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.1 ^ ((n : ℝ)⁻¹)) • radialProj p q.2) =
      lpBallUniformMeasure p n := by
  have hp0 : 0 < p := by linarith
  have : SigmaFinite (polarRadialMeasure n) := sigmaFinite_polarRadialMeasure hn
  have : IsProbabilityMeasure (coneMeasure p n) := isProbabilityMeasure_coneMeasure hp hn
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (genGaussianVecMeasure p n) :=
    isProbabilityMeasure_genGaussianVecMeasure hp n
  have hpow_meas : Measurable (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) := measurable_id.pow_const _
  have hscale_meas : Measurable (polarScale n) := continuous_smul.measurable
  have hprod_map :
      ((TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p n)).map
        (Prod.map (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) (radialProj p)) =
      (ballRadialMeasure n).prod (coneMeasure p n) := by
    rw [← uniformMeasure_map_rpow_inv_eq hn, ← schechtman_zinn_sphere hp hn]
    have : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map
        (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹))) :=
      isProbabilityMeasure_map_of_measurable _ hpow_meas
    refine (Measure.prod_eq
      (μ := (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)))
      (ν := (genGaussianVecMeasure p n).map (radialProj p)) fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (hpow_meas.prodMap (measurable_radialProj p n)) (hs.prod ht),
      Set.preimage_prod_map_prod, Measure.prod_prod,
      Measure.map_apply hpow_meas hs, Measure.map_apply (measurable_radialProj p n) ht]
  have hfactor :
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.1 ^ ((n : ℝ)⁻¹)) • radialProj p q.2) =
        polarScale n ∘ Prod.map (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) (radialProj p) := rfl
  rw [hfactor, ← Measure.map_map hscale_meas (hpow_meas.prodMap (measurable_radialProj p n)),
    hprod_map]
  ext E hE
  rw [Measure.map_apply hscale_meas hE, lpBallUniformMeasure_def,
    ProbabilityTheory.cond_apply (measurableSet_lpBall p n)]
  conv_lhs => rw [Measure.prod_apply (hscale_meas hE)]
  conv_rhs =>
    arg 2
    rw [volume_eq_polarDisintegration hp hn, smul_apply, smul_eq_mul,
      Measure.map_apply hscale_meas ((measurableSet_lpBall p n).inter hE),
      Measure.prod_apply (hscale_meas ((measurableSet_lpBall p n).inter hE))]
  have huncurry_E : Measurable (Function.uncurry fun (r : ℝ) (u : EuclideanSpace ℝ (Fin n)) ↦
      (polarScale n ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, u)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator (hscale_meas hE)
  have huncurry_inter : Measurable (Function.uncurry fun (r : ℝ) (u : EuclideanSpace ℝ (Fin n)) ↦
      (polarScale n ⁻¹' (lpBall p n ∩ E)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, u)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator
      (hscale_meas ((measurableSet_lpBall p n).inter hE))
  have hgE :
      (fun r : ℝ ↦ coneMeasure p n (Prod.mk r ⁻¹' (polarScale n ⁻¹' E))) =
        fun r : ℝ ↦ ∫⁻ u, (polarScale n ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, u)
          ∂coneMeasure p n := by
    ext r
    rw [← one_mul (coneMeasure p n _), ← setLIntegral_const,
      ← lintegral_indicator (measurable_prodMk_left (hscale_meas hE))]
    rfl
  have hg_inter :
      (fun r : ℝ ↦ coneMeasure p n (Prod.mk r ⁻¹' (polarScale n ⁻¹' (lpBall p n ∩ E)))) =
        fun r : ℝ ↦ ∫⁻ u, (polarScale n ⁻¹' (lpBall p n ∩ E)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (r, u) ∂coneMeasure p n := by
    ext r
    have hm := measurable_prodMk_left (x := r) (hscale_meas ((measurableSet_lpBall p n).inter hE))
    rw [← one_mul (coneMeasure p n _), ← setLIntegral_const, ← lintegral_indicator hm]
    rfl
  have hrad_eq :
      (ENNReal.ofReal n * volume (lpBall p n)) *
        ∫⁻ r, coneMeasure p n (Prod.mk r ⁻¹' (polarScale n ⁻¹' (lpBall p n ∩ E)))
          ∂polarRadialMeasure n =
      volume (lpBall p n) *
        ∫⁻ r, coneMeasure p n (Prod.mk r ⁻¹' (polarScale n ⁻¹' E)) ∂ballRadialMeasure n := by
    have hslice : ∀ r : ℝ, 0 < r →
        coneMeasure p n (Prod.mk r ⁻¹' (polarScale n ⁻¹' (lpBall p n ∩ E))) =
          (Set.Ioc (0 : ℝ) 1).indicator
            (fun r' ↦ coneMeasure p n (Prod.mk r' ⁻¹' (polarScale n ⁻¹' E))) r := by
      intro r hr
      by_cases hr1 : r ≤ 1
      · rw [Set.indicator_of_mem (And.intro hr hr1)]
        refine measure_congr ?_
        filter_upwards [ae_mem_lpSphere_coneMeasure hp hn] with u hu
        simp only [Set.mem_preimage, polarScale, Set.mem_inter_iff, mem_lpBall_iff hp0,
          lpNorm_smul hp, mem_lpSphere_iff.mp hu, mul_one, abs_of_pos hr, hr1, true_and]
      · rw [Set.indicator_of_notMem (fun h ↦ hr1 (Set.mem_Ioc.mp h).2)]
        refine measure_mono_null ?_ (ae_iff.mp (ae_mem_lpSphere_coneMeasure hp hn))
        intro u hu hu_sph
        simp only [Set.mem_preimage, polarScale, Set.mem_inter_iff, mem_lpBall_iff hp0,
          lpNorm_smul hp, mem_lpSphere_iff.mp hu_sph, mul_one, abs_of_pos hr] at hu
        exact hr1 hu.1
    have hmeas_int_inter : Measurable (fun r : ℝ ↦
        ∫⁻ u, (polarScale n ⁻¹' (lpBall p n ∩ E)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (r, u) ∂coneMeasure p n) :=
      Measurable.lintegral_prod_right huncurry_inter
    have hmeas_int_E : Measurable (fun r : ℝ ↦
        ∫⁻ u, (polarScale n ⁻¹' E).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (r, u) ∂coneMeasure p n) :=
      Measurable.lintegral_prod_right huncurry_E
    have hmeas_lhs : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (r ^ (n - 1)) *
          ∫⁻ u, (polarScale n ⁻¹' (lpBall p n ∩ E)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (r, u) ∂coneMeasure p n) :=
      (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (n - 1))).mul hmeas_int_inter
    have hmeas_rhs : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (n * r ^ (n - 1)) *
          ∫⁻ u, (polarScale n ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, u) ∂coneMeasure p n) :=
      (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (n * r ^ (n - 1))).mul hmeas_int_E
    rw [hg_inter, hgE, ballRadialMeasure, polarRadialMeasure,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas_int_E,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas_int_inter]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul (ENNReal.ofReal n * volume (lpBall p n)) hmeas_lhs,
      ← lintegral_const_mul (volume (lpBall p n)) hmeas_rhs,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem hr]
      have hslice' := hslice r hr
      rw [congr_fun hg_inter r, hgE] at hslice'
      rw [hslice']
      by_cases hr1 : r ≤ 1
      · have hmem : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr, hr1⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        ring
      · have hnot : r ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hr1 h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, mul_zero, mul_zero]
    · have hnot : r ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hr h.1
      rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hnot]
  rw [hrad_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel (volume_lpBall_pos hp hn).ne' (volume_lpBall_ne_top hp hn), one_mul]

end Papers.arxiv_2512_24367
