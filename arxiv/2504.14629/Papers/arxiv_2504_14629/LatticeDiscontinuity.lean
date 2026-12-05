module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "New geodesic lines in
   the Gromov-Hausdorff class lying in the cloud of the real line", arXiv:2504.14629,
   https://arxiv.org/abs/2504.14629. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14629.Preliminaries
public import Papers.arxiv_2504_14629.LatticeBallAsymptotics

/-!
# Gromov–Hausdorff Separation of $\mathbb{Z}^n$ and $\lambda \mathbb{Z}^n$

This module formalizes the second half of Section 3 (`Main results`) of Ivan N. Mikhailov,
*New geodesic lines in the Gromov-Hausdorff class lying in the cloud of the real line*
(`arXiv:2504.14629`):

- **Theorem 5 (`main.tex`, lines 455–470)**: For every $n \ge 1$ and $\lambda > 1$,
  $$d_{\mathrm{GH}}(\mathbb{Z}^n, \lambda \mathbb{Z}^n) \ge \frac{1}{2},$$
  proved by translating any finite-distortion correspondence $R \in \mathcal{R}(\mathbb{Z}^n,
  \lambda \mathbb{Z}^n)$ so that $(0, 0) \in R$, deducing bijectivity of $R$ whenever
  $\mathrm{dis}(R) < 1$ from the discrete separation $\ge 1$ in $\mathbb{Z}^n$ and $\ge \lambda >
  1$ in $\lambda \mathbb{Z}^n$, comparing the ball cardinalities $N(\lambda t) \le N(t +
  c/\lambda)$, and contradicting $\lim_{t \to \infty} N(\lambda t) / N(t + c/\lambda) = \lambda^n
  > 1$ via Theorem 3 (`latticeBallCard_div_pow_tendsto`).
- **Corollary 4 (`main.tex`, lines 472–474)**: $\mathbb{Z}^n$ lies in the Gromov–Hausdorff cloud
  $[\mathbb{R}^n]$, positive rescaling $(A, \lambda) \mapsto \lambda A$ acts on $[\mathbb{R}^n]$
  for all $\lambda \in \mathbb{R}_{>0}$, and $\lambda \mapsto \lambda [\mathbb{Z}^n]$ is
  discontinuous at every $\lambda_0 > 0$ (witnessed by $\lambda_k = \lambda_0 (1 + \frac{1}{k+1})
  \to \lambda_0$).
- **Corollary 5 (`main.tex`, lines 476–478)**: The curve $\lambda \mapsto \lambda [\mathbb{Z}^n]$
  ($\lambda \in (0, \infty)$) is not continuous in the Gromov–Hausdorff cloud $[\mathbb{R}^n]$,
  and in particular is not a geodesic.

## Main declarations

- `floorLattice`, `correspondenceEGHDist_intLattice_euclidSpace_le_sqrt`,
  `correspondenceEGHDist_scaledMetric_intLattice_euclidSpace_lt_top`: embedding of $\mathbb{Z}^n$
  and $\lambda \mathbb{Z}^n$ ($\lambda > 0$) into the cloud $[\mathbb{R}^n]$.
- `realizationEGHDist_intLattice_scaledMetric_ge_half`,
  `ghDistReal_intLattice_scaledMetric_ge_half`: Theorem 5.
- `intLatticeCloud`, `cloudHomothetyRn`, `not_continuousAt_cloudHomothetyRn_one`,
  `not_continuousAt_cloudHomothetyRn`, `not_continuous_cloudHomothetyRn_uncurried`: Corollary 4.
- `intLatticeRay`, `not_continuousWithinAt_intLatticeRay`, `not_continuousOn_intLatticeRay`,
  `not_isGeodesicSegment_intLatticeRay`: Corollary 5.

## Source correspondence

- `main.tex`, Section 3 (`\section{Main results}`):
  - Theorem 5 (lines 455–470): `realizationEGHDist_intLattice_scaledMetric_ge_half`,
    `ghDistReal_intLattice_scaledMetric_ge_half`.
  - Corollary 4 (lines 472–474) and Introduction (line 142):
    `correspondenceEGHDist_intLattice_euclidSpace_le_sqrt`, `intLatticeCloud`,
    `cloudHomothetyRn`, `not_continuousAt_cloudHomothetyRn_one`,
    `not_continuousAt_cloudHomothetyRn`, `not_continuous_cloudHomothetyRn_uncurried`.
  - Corollary 5 (lines 476–478): `intLatticeRay`, `not_continuousWithinAt_intLatticeRay`,
    `not_continuousOn_intLatticeRay`, `not_isGeodesicSegment_intLatticeRay`.

## Formalization Notes

None for Theorem 5, Corollary 4, or Corollary 5. Note that in Russian mathematical notation
$\mathbb{N} = \{1, 2, \dots\}$ (`[NeZero n]`); for $n = 0$, $\mathbb{Z}^0$ is a one-point space
so $d_{\mathrm{GH}}(\mathbb{Z}^0, \lambda \mathbb{Z}^0) = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_14629

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section LatticeCloudMembership

/-- Coordinatewise floor rounding from $\mathbb{R}^n$ (`EuclidSpace n`) to $\mathbb{Z}^n$
(`IntLattice n`). -/
def floorLattice (n : ℕ) (x : EuclidSpace n) : IntLattice n :=
  IntLattice.ofPi n (fun i ↦ ⌊x.ofLp i⌋)

/-- Every point $x \in \mathbb{R}^n$ lies at Euclidean distance at most $\sqrt{n}$ from
`floorLattice n x`. -/
theorem dist_floorLattice_le (n : ℕ) (x : EuclidSpace n) :
    dist x (floorLattice n x).1 ≤ Real.sqrt n := by
  have hsq : dist x (floorLattice n x).1 ^ 2 ≤ (n : ℝ) := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin n, ‖(x - (floorLattice n x).1).ofLp i‖ ^ 2 ≤ 1 := by
      intro i
      dsimp only [floorLattice]
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, IntLattice.val_ofPi_ofLp]
      have h0 : 0 ≤ x.ofLp i - (⌊x.ofLp i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (x.ofLp i))
      have h1 : x.ofLp i - (⌊x.ofLp i⌋ : ℝ) ≤ 1 := by
        linarith [Int.lt_floor_add_one (x.ofLp i)]
      nlinarith
    calc
      ∑ i : Fin n, ‖(x - (floorLattice n x).1).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) := by simp
  exact Real.le_sqrt_of_sq_le hsq

/-- The integer lattice $\mathbb{Z}^n$ lies at extended Gromov–Hausdorff distance at most
$\sqrt{n}$ from $\mathbb{R}^n$, and hence belongs to the cloud $[\mathbb{R}^n]$. -/
theorem correspondenceEGHDist_intLattice_euclidSpace_le_sqrt (n : ℕ) :
    Metric.correspondenceEGHDist (IntLattice n) (EuclidSpace n) ≤ ENNReal.ofReal (Real.sqrt n) := by
  let R : Set (IntLattice n × EuclidSpace n) := {p | dist p.1.1 p.2 ≤ Real.sqrt n}
  have hRc : Metric.IsCorrespondence R := by
    refine ⟨fun z ↦ ⟨z.1, ?_⟩, fun x ↦ ⟨floorLattice n x, ?_⟩⟩
    · change dist z.1 z.1 ≤ Real.sqrt n
      rw [dist_self]
      exact Real.sqrt_nonneg n
    · change dist (floorLattice n x).1 x ≤ Real.sqrt n
      rw [dist_comm]
      exact dist_floorLattice_le n x
  have hRed : Metric.edistortion R ≤ ENNReal.ofReal (2 * Real.sqrt n) := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨z₁, x₁⟩ h1 ⟨z₂, x₂⟩ h2
    change dist z₁.1 x₁ ≤ Real.sqrt n at h1
    change dist z₂.1 x₂ ≤ Real.sqrt n at h2
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz_x : dist z₁ z₂ ≤ dist x₁ x₂ + 2 * Real.sqrt n := by
      change dist z₁.1 z₂.1 ≤ dist x₁ x₂ + 2 * Real.sqrt n
      have htri : dist z₁.1 z₂.1 ≤ dist z₁.1 x₁ + dist x₁ x₂ + dist x₂ z₂.1 :=
        dist_triangle4 z₁.1 x₁ x₂ z₂.1
      rw [dist_comm x₂ z₂.1] at htri
      linarith
    have hx_z : dist x₁ x₂ ≤ dist z₁ z₂ + 2 * Real.sqrt n := by
      change dist x₁ x₂ ≤ dist z₁.1 z₂.1 + 2 * Real.sqrt n
      have htri : dist x₁ x₂ ≤ dist x₁ z₁.1 + dist z₁.1 z₂.1 + dist z₂.1 x₂ :=
        dist_triangle4 x₁ z₁.1 z₂.1 x₂
      rw [dist_comm x₁ z₁.1] at htri
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hhalf : ENNReal.ofReal (2 * Real.sqrt n) / 2 = ENNReal.ofReal (Real.sqrt n) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [Metric.correspondenceEGHDist_def, ← hhalf]
  exact ENNReal.div_le_div_right (iInf₂_le_of_le R hRc hRed) 2

/-- For every $\lambda > 0$, scalar multiplication by $\lambda$ is an isometric equivalence
$\lambda \mathbb{R}^n \simeq_i \mathbb{R}^n$. -/
def euclidScaledIsometryEquiv (n : ℕ) (lam : ℝ≥0) (hlam : lam ≠ 0) :
    Metric.ScaledMetric lam (EuclidSpace n) ≃ᵢ EuclidSpace n where
  toFun p := (lam : ℝ) • p.val
  invFun x := ⟨(lam : ℝ)⁻¹ • x⟩
  left_inv p := by
    have hl : (lam : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam
    ext
    dsimp only
    rw [inv_smul_smul₀ hl]
  right_inv x := by
    have hl : (lam : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam
    dsimp only
    rw [smul_inv_smul₀ hl]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [Metric.ScaledMetric.dist_eq, dist_smul₀, Real.norm_of_nonneg lam.coe_nonneg]

/-- For every $\lambda > 0$, the rescaled lattice $\lambda \mathbb{Z}^n$ lies in
$[\mathbb{R}^n]$. -/
theorem correspondenceEGHDist_scaledMetric_intLattice_euclidSpace_lt_top (n : ℕ) (lam : ℝ≥0)
    (hlam : lam ≠ 0) :
    Metric.correspondenceEGHDist (Metric.ScaledMetric lam (IntLattice n)) (EuclidSpace n) < ⊤ := by
  have h1 :
      Metric.correspondenceEGHDist (Metric.ScaledMetric lam (IntLattice n))
        (Metric.ScaledMetric lam (EuclidSpace n)) < ⊤ := by
    rw [Metric.correspondenceEGHDist_scaledMetric]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((correspondenceEGHDist_intLattice_euclidSpace_le_sqrt n).trans_lt ENNReal.ofReal_lt_top)
  have h2 :
      Metric.correspondenceEGHDist (Metric.ScaledMetric lam (EuclidSpace n)) (EuclidSpace n) = 0 :=
    Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv (euclidScaledIsometryEquiv n lam hlam)
  refine (Metric.correspondenceEGHDist_triangle _
    (Metric.ScaledMetric lam (EuclidSpace n)) (EuclidSpace n)).trans_lt ?_
  rw [h2, add_zero]
  exact h1

end LatticeCloudMembership

section Theorem5LatticeGap

private lemma one_le_dist_intLattice_of_ne {n : ℕ} {x y : IntLattice n} (hxy : x ≠ y) :
    (1 : ℝ) ≤ dist x y := by
  have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hex : ∃ i : Fin n, x.1.ofLp i ≠ y.1.ofLp i := by
    by_contra hall
    push Not at hall
    exact hval (PiLp.ext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨kx, hkx⟩ := x.2 i
  obtain ⟨ky, hky⟩ := y.2 i
  have hk_ne : kx ≠ ky := fun h ↦ hi (by rw [hkx, hky, h])
  have habs_int : (1 : ℤ) ≤ |kx - ky| := Int.one_le_abs (sub_ne_zero.mpr hk_ne)
  have hcoord : (1 : ℝ) ≤ dist (x.1.ofLp i) (y.1.ofLp i) := by
    rw [Real.dist_eq, hkx, hky, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast habs_int
  have hnorm : dist (x.1.ofLp i) (y.1.ofLp i) ≤ dist x.1 y.1 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (x.1 - y.1) i
  exact hcoord.trans hnorm

private lemma abs_ofPi_le_dist_zero {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    |(z i : ℝ)| ≤ dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) := by
  rw [dist_zero_right]
  have h := PiLp.norm_apply_le (IntLattice.ofPi n z).1 i
  simpa [IntLattice.val_ofPi_ofLp, Real.norm_eq_abs] using h

private lemma finite_latticeBallSub (n : ℕ) (r : ℝ) :
    Finite {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ r} := by
  let B : ℤ := ⌈max r 0⌉
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B) B
  refine Finite.of_injective
    (fun z : {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ r} ↦
      (⟨z.1, ?_⟩ : S))
    (fun z₁ z₂ h ↦ Subtype.ext (congrArg (Subtype.val : S → Fin n → ℤ) h))
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have habs : |(z.1 i : ℝ)| ≤ max r 0 :=
    (abs_ofPi_le_dist_zero z.1 i).trans (z.2.trans (le_max_left r 0))
  have hB : max r 0 ≤ (B : ℝ) := Int.le_ceil (max r 0)
  have hbounds : (-(B : ℝ)) ≤ (z.1 i : ℝ) ∧ (z.1 i : ℝ) ≤ (B : ℝ) :=
    abs_le.mp (habs.trans hB)
  exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

private lemma tendsto_latticeBallCard_dilate_div_pow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ ↦ (latticeBallCard n (a * t) : ℝ) / t ^ n) Filter.atTop
      (nhds (a ^ n * MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1))) := by
  set V : ℝ := MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1)
  have hmul_tendsto : Filter.Tendsto (fun t : ℝ ↦ a * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
  have hcomp : Filter.Tendsto (fun t : ℝ ↦ (latticeBallCard n (a * t) : ℝ) / (a * t) ^ n)
      Filter.atTop (nhds V) :=
    (latticeBallCard_div_pow_tendsto n).comp hmul_tendsto
  have hscale : Filter.Tendsto
      (fun t : ℝ ↦ a ^ n * ((latticeBallCard n (a * t) : ℝ) / (a * t) ^ n))
      Filter.atTop (nhds (a ^ n * V)) :=
    hcomp.const_mul (a ^ n)
  refine hscale.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ha_ne : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  rw [mul_pow]
  field_simp [ha_ne]

private lemma tendsto_latticeBallCard_shift_div_pow (n : ℕ) (δ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (latticeBallCard n (t + δ) : ℝ) / t ^ n) Filter.atTop
      (nhds (MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1))) := by
  set V : ℝ := MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1)
  have hshift_tendsto : Filter.Tendsto (fun t : ℝ ↦ t + δ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop δ Filter.tendsto_id
  have hcomp : Filter.Tendsto (fun t : ℝ ↦ (latticeBallCard n (t + δ) : ℝ) / (t + δ) ^ n)
      Filter.atTop (nhds V) :=
    (latticeBallCard_div_pow_tendsto n).comp hshift_tendsto
  have hratio : Filter.Tendsto (fun t : ℝ ↦ (1 + δ / t) ^ n) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 + δ / t) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    rw [add_zero] at h1
    simpa using h1.pow n
  have hprod := hcomp.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-δ))] with t ht
  have ht0 : 0 < t := (le_max_left 0 (-δ)).trans_lt ht
  have htd : 0 < t + δ := by
    have hneg : -δ < t := (le_max_right 0 (-δ)).trans_lt ht
    linarith
  have h1 : 1 + δ / t = (t + δ) / t := by
    field_simp [ht0.ne']
  rw [h1, div_pow]
  field_simp [ht0.ne', htd.ne']

private lemma shift_correspondence_left {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (τ : X ≃ᵢ X) (R : Set (X × Y)) (hR : Metric.IsCorrespondence R) :
    ∃ R' : Set (X × Y),
      Metric.IsCorrespondence R' ∧
      Metric.edistortion R' ≤ Metric.edistortion R ∧
      ∀ x y, (x, y) ∈ R → (τ x, y) ∈ R' := by
  refine ⟨{p | ∃ x : X, (x, p.2) ∈ R ∧ p.1 = τ x}, ?_, ?_, fun x y hxy ↦ ⟨x, hxy, rfl⟩⟩
  · refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hR.1 (τ.symm x)
      exact ⟨y, τ.symm x, hy, (τ.apply_symm_apply x).symm⟩
    · obtain ⟨x, hx⟩ := hR.2 y
      exact ⟨τ x, x, hx, rfl⟩
  · rw [Metric.edistortion_le_iff]
    rintro ⟨x₁, y₁⟩ ⟨x₁', hx₁', rfl⟩ ⟨x₂, y₂⟩ ⟨x₂', hx₂', rfl⟩
    rw [τ.dist_eq]
    exact Metric.edist_dist_le_edistortion hx₁' hx₂'

/-- Theorem 5 (`main.tex`, lines 455–470): for every $n \ge 1$ (`[NeZero n]`) and $\lambda > 1$,
$$d_{\mathrm{GH}}(\mathbb{Z}^n, \lambda \mathbb{Z}^n) \ge \frac{1}{2}.$$ -/
theorem realizationEGHDist_intLattice_scaledMetric_ge_half (n : ℕ) [NeZero n] (lam : ℝ≥0)
    [NeZero lam] (hlam : 1 < (lam : ℝ)) :
    ENNReal.ofReal (1 / 2) ≤
      Metric.realizationEGHDist (IntLattice n) (Metric.ScaledMetric lam (IntLattice n)) := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def,
    ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  by_cases hRfin : Metric.edistortion R = ⊤
  · rw [hRfin]; exact le_top
  rw [← Metric.ofReal_distortion hRfin, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  let y₀ : Metric.ScaledMetric lam (IntLattice n) := ⟨0⟩
  obtain ⟨u₀, hu₀⟩ := hR.2 y₀
  let τ : IntLattice n ≃ᵢ IntLattice n := IntLattice.translateIsometryEquiv n (-u₀)
  obtain ⟨R', hR'c, hR'ed, hR'mem⟩ := shift_correspondence_left τ R hR
  have hR'fin : Metric.edistortion R' ≠ ⊤ :=
    ne_top_of_lt (hR'ed.trans_lt (lt_top_iff_ne_top.mpr hRfin))
  set c : ℝ := Metric.distortion R'
  have hc_lt : c < 1 := by
    have hle : c ≤ Metric.distortion R := by
      dsimp only [c]
      rw [Metric.distortion_def, Metric.distortion_def]
      exact ENNReal.toReal_mono hRfin hR'ed
    linarith
  have h00 : ((0 : IntLattice n), y₀) ∈ R' := by
    have hτ0 : τ u₀ = 0 := by
      dsimp only [τ]
      rw [IntLattice.translateIsometryEquiv_apply, add_neg_cancel]
    exact hτ0 ▸ hR'mem u₀ y₀ hu₀
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := zero_lt_one.trans hlam
  have hy_uniq : ∀ {x : IntLattice n} {y₁ y₂ : Metric.ScaledMetric lam (IntLattice n)},
      (x, y₁) ∈ R' → (x, y₂) ∈ R' → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    by_contra hne
    have hval_ne : y₁.val ≠ y₂.val := fun h ↦ hne (Metric.ScaledMetric.ext h)
    have hdist_y : (lam : ℝ) ≤ dist y₁ y₂ := by
      rw [Metric.ScaledMetric.dist_eq]
      nlinarith [one_le_dist_intLattice_of_ne hval_ne]
    have habs := Metric.abs_dist_sub_le_distortion hR'fin h1 h2
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
    linarith
  have hx_uniq : ∀ {x₁ x₂ : IntLattice n} {y : Metric.ScaledMetric lam (IntLattice n)},
      (x₁, y) ∈ R' → (x₂, y) ∈ R' → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    by_contra hne
    have hdist_x : (1 : ℝ) ≤ dist x₁ x₂ := one_le_dist_intLattice_of_ne hne
    have habs := Metric.abs_dist_sub_le_distortion hR'fin h1 h2
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at habs
    linarith
  let f : IntLattice n → IntLattice n := fun x ↦ (hR'c.1 x).choose.val
  have hfR : ∀ x : IntLattice n, (x, (⟨f x⟩ : Metric.ScaledMetric lam (IntLattice n))) ∈ R' :=
    fun x ↦ (hR'c.1 x).choose_spec
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    have hy_eq : (⟨f x₁⟩ : Metric.ScaledMetric lam (IntLattice n)) = ⟨f x₂⟩ :=
      Metric.ScaledMetric.ext h
    exact hx_uniq (hfR x₁) (hy_eq ▸ hfR x₂)
  have hcard_le : ∀ t : ℝ, 0 < t →
      latticeBallCard n ((lam : ℝ) * t) ≤ latticeBallCard n (t + c / (lam : ℝ)) := by
    intro t _
    rw [latticeBallCard_def, latticeBallCard_def]
    let φ : {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ (lam : ℝ) * t} →
        {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t + c / (lam : ℝ)} :=
      fun z ↦ ⟨(IntLattice.equivPiInt n).symm (f (IntLattice.ofPi n z.1)), by
        have happly : IntLattice.ofPi n
            ((IntLattice.equivPiInt n).symm (f (IntLattice.ofPi n z.1))) =
            f (IntLattice.ofPi n z.1) :=
          (IntLattice.equivPiInt n).apply_symm_apply _
        rw [happly]
        have habs_raw := Metric.abs_dist_sub_le_distortion hR'fin
          (hfR (IntLattice.ofPi n z.1)) h00
        dsimp only at habs_raw
        have hc_eq : Metric.distortion R' = c := rfl
        rw [hc_eq] at habs_raw
        have habs := abs_le.mp habs_raw
        have hdy : dist (⟨f (IntLattice.ofPi n z.1)⟩ : Metric.ScaledMetric lam (IntLattice n)) y₀ =
            (lam : ℝ) * dist (f (IntLattice.ofPi n z.1)).1 (0 : EuclidSpace n) := by
          rw [Metric.ScaledMetric.dist_eq]
          exact congrArg ((lam : ℝ) * ·) (Subtype.dist_eq _ _)
        have hdx : dist (IntLattice.ofPi n z.1) (0 : IntLattice n) =
            dist (IntLattice.ofPi n z.1).1 (0 : EuclidSpace n) :=
          Subtype.dist_eq _ _
        have hz2 : dist (IntLattice.ofPi n z.1).1 (0 : EuclidSpace n) ≤ (lam : ℝ) * t := z.2
        have hmul_le : dist (f (IntLattice.ofPi n z.1)).1 (0 : EuclidSpace n) * (lam : ℝ) ≤
            (lam : ℝ) * t + c := by
          calc dist (f (IntLattice.ofPi n z.1)).1 (0 : EuclidSpace n) * (lam : ℝ)
              = dist (⟨f (IntLattice.ofPi n z.1)⟩ : Metric.ScaledMetric lam (IntLattice n)) y₀ := by
                  rw [hdy, mul_comm]
            _ ≤ dist (IntLattice.ofPi n z.1) (0 : IntLattice n) + c := by
                  have h1 := neg_le.mp habs.1
                  rw [neg_sub] at h1
                  exact sub_le_iff_le_add'.mp h1
            _ = dist (IntLattice.ofPi n z.1).1 (0 : EuclidSpace n) + c := by rw [hdx]
            _ ≤ (lam : ℝ) * t + c := add_le_add_left hz2 c
        have hrew : ((lam : ℝ) * t + c) / (lam : ℝ) = t + c / (lam : ℝ) := by
          field_simp [hlam_pos.ne']
        exact hrew ▸ (le_div_iff₀ hlam_pos).mpr hmul_le⟩
    have hφ_inj : Function.Injective φ := by
      intro z₁ z₂ h
      have h1 := congrArg (IntLattice.equivPiInt n) (congrArg Subtype.val h)
      rw [(IntLattice.equivPiInt n).apply_symm_apply,
        (IntLattice.equivPiInt n).apply_symm_apply] at h1
      exact Subtype.ext ((IntLattice.equivPiInt n).injective (hf_inj h1))
    have : Finite {z : Fin n → ℤ //
        dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t + c / (lam : ℝ)} :=
      finite_latticeBallSub n (t + c / (lam : ℝ))
    exact Nat.card_le_card_of_injective φ hφ_inj
  set V : ℝ := MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1)
  have hV : 0 < V := volumeReal_unitClosedBall_pos n
  have hlim_le : (lam : ℝ) ^ n * V ≤ V := by
    refine le_of_tendsto_of_tendsto (tendsto_latticeBallCard_dilate_div_pow n hlam_pos)
      (tendsto_latticeBallCard_shift_div_pow n (c / (lam : ℝ))) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le t ht) (pow_nonneg ht.le n)
  have hpow_le : (lam : ℝ) ^ n ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : (lam : ℝ) ^ n * V ≤ 1 * V) hV
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpow_gt : 1 < (lam : ℝ) ^ n := one_lt_pow₀ hlam hn_pos.ne'
  linarith

/-- Theorem 5 (`main.tex`, lines 455–470, real-valued form): for every $n \ge 1$ and $\lambda > 1$,
$d_{\mathrm{GH}}(\mathbb{Z}^n, \lambda \mathbb{Z}^n) \ge 1 / 2$. -/
theorem ghDistReal_intLattice_scaledMetric_ge_half (n : ℕ) [NeZero n] (lam : ℝ≥0) [NeZero lam]
    (hlam : 1 < (lam : ℝ)) :
    (1 / 2 : ℝ) ≤ ghDistReal (IntLattice n) (Metric.ScaledMetric lam (IntLattice n)) := by
  have hfin :
      Metric.realizationEGHDist (IntLattice n) (Metric.ScaledMetric lam (IntLattice n)) ≠ ⊤ := by
    rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
    refine ((Metric.correspondenceEGHDist_triangle _ (EuclidSpace n) _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)).ne
    · exact (correspondenceEGHDist_intLattice_euclidSpace_le_sqrt n).trans_lt
        ENNReal.ofReal_lt_top
    · rw [Metric.correspondenceEGHDist_comm]
      exact correspondenceEGHDist_scaledMetric_intLattice_euclidSpace_lt_top n lam
        (NeZero.ne lam)
  rw [ghDistReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (realizationEGHDist_intLattice_scaledMetric_ge_half n lam hlam)

end Theorem5LatticeGap

section Corollaries4And5CloudDiscontinuity

/-- The Gromov–Hausdorff class $[\mathbb{Z}^n]$ inside the cloud $[\mathbb{R}^n]$
(`Metric.GHCloud (EuclidSpace n)`). -/
def intLatticeCloud (n : ℕ) : Metric.GHCloud (EuclidSpace n) :=
  Metric.GHCloud.mkOfFinite (IntLattice n)
    ((correspondenceEGHDist_intLattice_euclidSpace_le_sqrt n).trans_lt ENNReal.ofReal_lt_top)

/-- Rescaling any space $X \in [\mathbb{R}^n]$ by $\lambda \in \mathbb{R}_{>0}^\times$ keeps it
inside $[\mathbb{R}^n]$. -/
theorem correspondenceEGHDist_scaledMetric_euclidSpace_lt_top (n : ℕ)
    (X : Metric.NonemptyMetricSpace.{0})
    (hX : Metric.correspondenceEGHDist X.Carrier (EuclidSpace n) < ⊤) (lam : ℝ≥0ˣ) :
    Metric.correspondenceEGHDist (Metric.ScaledMetric (lam : ℝ≥0) X.Carrier)
      (EuclidSpace n) < ⊤ := by
  have h1 :
      Metric.correspondenceEGHDist (Metric.ScaledMetric (lam : ℝ≥0) X.Carrier)
        (Metric.ScaledMetric (lam : ℝ≥0) (EuclidSpace n)) < ⊤ := by
    rw [Metric.correspondenceEGHDist_scaledMetric]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hX
  have h2 :
      Metric.correspondenceEGHDist (Metric.ScaledMetric (lam : ℝ≥0) (EuclidSpace n))
        (EuclidSpace n) = 0 :=
    Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
      (euclidScaledIsometryEquiv n (lam : ℝ≥0) lam.ne_zero)
  refine (Metric.correspondenceEGHDist_triangle _
    (Metric.ScaledMetric (lam : ℝ≥0) (EuclidSpace n)) (EuclidSpace n)).trans_lt ?_
  rw [h2, add_zero]
  exact h1

/-- Positive homothety action $(A, \lambda) \mapsto \lambda A$ on the Gromov–Hausdorff cloud
$[\mathbb{R}^n]$ (`Metric.GHCloud (EuclidSpace n)`). -/
def cloudHomothetyRn (n : ℕ) (A : Metric.GHCloud (EuclidSpace n)) (lam : ℝ≥0ˣ) :
    Metric.GHCloud (EuclidSpace n) :=
  Quotient.lift
    (fun p : {X : Metric.NonemptyMetricSpace.{0} //
        Metric.correspondenceEGHDist X.Carrier (EuclidSpace n) < ⊤} ↦
      Metric.GHCloud.mkOfFinite (Metric.ScaledMetric (lam : ℝ≥0) p.1.Carrier)
        (correspondenceEGHDist_scaledMetric_euclidSpace_lt_top n p.1 p.2 lam))
    (fun p₁ p₂ h ↦ by
      rw [Metric.GHCloud.mkOfFinite_eq_iff, Metric.correspondenceEGHDist_scaledMetric, h,
        mul_zero])
    A

/-- For any $\lambda \in \mathbb{R}_{>0}^\times$, `cloudHomothetyRn n (intLatticeCloud n) lam`
equals $[\lambda \mathbb{Z}^n]$. -/
theorem cloudHomothetyRn_intLatticeCloud (n : ℕ) (lam : ℝ≥0ˣ) :
    cloudHomothetyRn n (intLatticeCloud n) lam =
      Metric.GHCloud.mkOfFinite (Metric.ScaledMetric (lam : ℝ≥0) (IntLattice n))
        (correspondenceEGHDist_scaledMetric_intLattice_euclidSpace_lt_top n
          (lam : ℝ≥0) lam.ne_zero) :=
  rfl

/-- At $\lambda = 1$, `cloudHomothetyRn n (intLatticeCloud n) 1 = intLatticeCloud n`. -/
@[simp]
theorem cloudHomothetyRn_intLatticeCloud_one (n : ℕ) :
    cloudHomothetyRn n (intLatticeCloud n) 1 = intLatticeCloud n := by
  rw [cloudHomothetyRn_intLatticeCloud, intLatticeCloud, Metric.GHCloud.mkOfFinite_eq_iff,
    Metric.correspondenceEGHDist_comm]
  exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
    ⟨⟨fun x ↦ ⟨x⟩, fun y ↦ y.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Isometry.of_dist_eq fun x y ↦ by
        rw [Metric.ScaledMetric.dist_eq, Units.val_one, NNReal.coe_one, one_mul]⟩

/-- For $\lambda_1, \lambda_2 \in \mathbb{R}_{>0}^\times$ with $\lambda_1 < \lambda_2$ and
$n \ge 1$, $\mathrm{dist}(\lambda_1 [\mathbb{Z}^n], \lambda_2 [\mathbb{Z}^n]) \ge \lambda_1 / 2$. -/
theorem half_mul_le_dist_cloudHomothetyRn_intLatticeCloud (n : ℕ) [NeZero n]
    {lam₁ lam₂ : ℝ≥0ˣ} (hlam : lam₁ < lam₂) :
    ((lam₁ : ℝ≥0) : ℝ) / 2 ≤
      dist (cloudHomothetyRn n (intLatticeCloud n) lam₁)
        (cloudHomothetyRn n (intLatticeCloud n) lam₂) := by
  let q : ℝ≥0 := (lam₁ : ℝ≥0)⁻¹ * (lam₂ : ℝ≥0)
  have hq : 1 < (q : ℝ) := by
    dsimp only [q]
    rw [NNReal.coe_mul, NNReal.coe_inv]
    exact (one_lt_inv_mul₀ (NNReal.coe_pos.mpr (Units.zero_lt lam₁))).mpr
      (NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr hlam))
  have e₂ :
      Metric.ScaledMetric (lam₂ : ℝ≥0) (IntLattice n) ≃ᵢ
        Metric.ScaledMetric (lam₁ : ℝ≥0) (Metric.ScaledMetric q (IntLattice n)) :=
    ⟨⟨fun p ↦ ⟨⟨p.val⟩⟩, fun p ↦ ⟨p.val.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Isometry.of_dist_eq fun x y ↦ by
        rw [Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.dist_eq]
        dsimp only [q]
        rw [NNReal.coe_mul, NNReal.coe_inv, ← mul_assoc,
          mul_inv_cancel_left₀ (NNReal.coe_ne_zero.mpr lam₁.ne_zero)]⟩
  have e₁ :
      Metric.ScaledMetric (lam₁ : ℝ≥0) (IntLattice n) ≃ᵢ
        Metric.ScaledMetric (lam₁ : ℝ≥0) (IntLattice n) :=
    IsometryEquiv.refl _
  have : NeZero q := ⟨fun h0 ↦ by rw [h0, NNReal.coe_zero] at hq; linarith⟩
  rw [cloudHomothetyRn_intLatticeCloud, cloudHomothetyRn_intLatticeCloud,
    Metric.GHCloud.dist_mkOfFinite, Metric.correspondenceEGHDist_isometryEquiv_left e₁,
    Metric.correspondenceEGHDist_isometryEquiv_right e₂,
    Metric.correspondenceEGHDist_scaledMetric, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← Metric.realizationEGHDist_eq_correspondenceEGHDist, ← ghDistReal_def]
  have hge := ghDistReal_intLattice_scaledMetric_ge_half n q hq
  have hnn : 0 ≤ ((lam₁ : ℝ≥0) : ℝ) := (lam₁ : ℝ≥0).coe_nonneg
  nlinarith

private lemma tendsto_units_nnreal_of_coe {u : ℕ → ℝ≥0ˣ} {lam₀ : ℝ≥0ˣ}
    (h : Filter.Tendsto (fun k : ℕ ↦ ((u k : ℝ≥0) : ℝ)) Filter.atTop
      (nhds ((lam₀ : ℝ≥0) : ℝ))) :
    Filter.Tendsto u Filter.atTop (nhds lam₀) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff, Prod.tendsto_iff]
  have h2 : Filter.Tendsto (fun k : ℕ ↦ ((u k)⁻¹ : ℝ≥0)) Filter.atTop
      (nhds (lam₀⁻¹ : ℝ≥0)) := by
    refine NNReal.tendsto_coe.mp ?_
    simpa [Units.val_inv_eq_inv_val, NNReal.coe_inv] using
      h.inv₀ (NNReal.coe_ne_zero.mpr lam₀.ne_zero)
  simp only [← Units.val_inv_eq_inv_val] at h2
  exact ⟨NNReal.tendsto_coe.mp h, MulOpposite.continuous_op.continuousAt.tendsto.comp h2⟩

/-- Corollary 4 (`main.tex`, lines 472–474, discontinuity at $\lambda = 1$): for $n \ge 1$, the
homothety curve $\lambda \mapsto \lambda [\mathbb{Z}^n]$ is not continuous at $\lambda = 1$. -/
theorem not_continuousAt_cloudHomothetyRn_one (n : ℕ) [NeZero n] :
    ¬ ContinuousAt (fun lam : ℝ≥0ˣ ↦ cloudHomothetyRn n (intLatticeCloud n) lam) 1 := by
  intro hcont
  let u : ℕ → ℝ≥0ˣ := fun k ↦ Units.mk0 (1 + ⟨1 / ((k : ℝ) + 1), by positivity⟩) (by positivity)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 1) := by
    refine tendsto_units_nnreal_of_coe ?_
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Filter.Tendsto (fun k : ℕ ↦ ((u k : ℝ≥0) : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    simpa using hreal
  have hdist_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ dist (cloudHomothetyRn n (intLatticeCloud n) (u k))
          (cloudHomothetyRn n (intLatticeCloud n) 1))
        Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hu_tendsto)
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) ≤
      dist (cloudHomothetyRn n (intLatticeCloud n) (u k))
        (cloudHomothetyRn n (intLatticeCloud n) 1) := by
    intro k
    have h1lt : (1 : ℝ≥0ˣ) < u k := by
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [← Units.val_lt_val]
      change (1 : ℝ≥0) < 1 + ⟨1 / ((k : ℝ) + 1), hpos_k.le⟩
      exact lt_add_of_pos_right 1 hpos_k
    rw [dist_comm]
    simpa using half_mul_le_dist_cloudHomothetyRn_intLatticeCloud n h1lt
  have hlim_ge : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist_tendsto (Filter.Eventually.of_forall hge)
  linarith

/-- Corollary 4 (`main.tex`, lines 472–474, discontinuity at every $\lambda_0 \in
\mathbb{R}_{>0}^\times$): for $n \ge 1$, the map $\lambda \mapsto \lambda [\mathbb{Z}^n]$ is
discontinuous at every $\lambda_0 > 0$. -/
theorem not_continuousAt_cloudHomothetyRn (n : ℕ) [NeZero n] (lam₀ : ℝ≥0ˣ) :
    ¬ ContinuousAt (fun lam : ℝ≥0ˣ ↦ cloudHomothetyRn n (intLatticeCloud n) lam) lam₀ := by
  intro hcont
  let u : ℕ → ℝ≥0ˣ := fun k ↦
    lam₀ * Units.mk0 (1 + ⟨1 / ((k : ℝ) + 1), by positivity⟩) (by positivity)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds lam₀) := by
    refine tendsto_units_nnreal_of_coe ?_
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal :
        Filter.Tendsto (fun k : ℕ ↦ ((u k : ℝ≥0) : ℝ)) Filter.atTop
          (nhds (((lam₀ : ℝ≥0) : ℝ) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
    rwa [add_zero, mul_one] at hreal
  have hdist_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ dist (cloudHomothetyRn n (intLatticeCloud n) (u k))
          (cloudHomothetyRn n (intLatticeCloud n) lam₀))
        Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hu_tendsto)
  have hge : ∀ k : ℕ, ((lam₀ : ℝ≥0) : ℝ) / 2 ≤
      dist (cloudHomothetyRn n (intLatticeCloud n) (u k))
        (cloudHomothetyRn n (intLatticeCloud n) lam₀) := by
    intro k
    have hlam0_lt : lam₀ < u k := by
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [← Units.val_lt_val]
      change (lam₀ : ℝ≥0) < (lam₀ : ℝ≥0) * (1 + ⟨1 / ((k : ℝ) + 1), hpos_k.le⟩)
      exact lt_mul_of_one_lt_right (Units.zero_lt lam₀) (lt_add_of_pos_right 1 hpos_k)
    rw [dist_comm]
    exact half_mul_le_dist_cloudHomothetyRn_intLatticeCloud n hlam0_lt
  have hlim_ge : ((lam₀ : ℝ≥0) : ℝ) / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist_tendsto (Filter.Eventually.of_forall hge)
  have hpos : (0 : ℝ) < ((lam₀ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt lam₀)
  linarith

/-- Corollary 4 (`main.tex`, lines 472–474, uncurried form): for $n \ge 1$, the scaling action
$[\mathbb{R}^n] \times (0, +\infty) \to [\mathbb{R}^n]$, $(A, \lambda) \mapsto \lambda A$ is not
continuous. -/
theorem not_continuous_cloudHomothetyRn_uncurried (n : ℕ) [NeZero n] :
    ¬ Continuous (fun p : Metric.GHCloud (EuclidSpace n) × ℝ≥0ˣ ↦ cloudHomothetyRn n p.1 p.2) := by
  intro hcont
  have hsec : Continuous (fun lam : ℝ≥0ˣ ↦ cloudHomothetyRn n (intLatticeCloud n) lam) :=
    hcont.comp ((continuous_const (y := intLatticeCloud n)).prodMk continuous_id)
  exact not_continuousAt_cloudHomothetyRn_one n hsec.continuousAt

/-- The homothety curve $\lambda \mapsto \lambda [\mathbb{Z}^n]$ ($\lambda \in (0, \infty)$) in
the Gromov–Hausdorff cloud $[\mathbb{R}^n]$ (`Metric.GHCloud (EuclidSpace n)`). -/
def intLatticeRay (n : ℕ) (lam : ℝ) : Metric.GHCloud (EuclidSpace n) :=
  if hlam : 0 < lam then
    cloudHomothetyRn n (intLatticeCloud n)
      (Units.mk0 lam.toNNReal (fun h ↦ hlam.not_ge (Real.toNNReal_eq_zero.mp h)))
  else
    intLatticeCloud n

/-- For $\lambda > 0$, `intLatticeRay n lam` evaluates via `cloudHomothetyRn`. -/
theorem intLatticeRay_of_pos (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    intLatticeRay n lam =
      cloudHomothetyRn n (intLatticeCloud n)
        (Units.mk0 lam.toNNReal (fun h ↦ hlam.not_ge (Real.toNNReal_eq_zero.mp h))) := by
  dsimp only [intLatticeRay]
  simp [hlam]

/-- Corollary 5 (`main.tex`, lines 476–478, pointwise discontinuity on $(0, \infty)$): for $n \ge 1$
and every $\lambda_0 > 0$, the curve $\lambda \mapsto \lambda [\mathbb{Z}^n]$ is not continuous on
$(0, \infty)$ at $\lambda_0$. -/
theorem not_continuousWithinAt_intLatticeRay (n : ℕ) [NeZero n] {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ¬ ContinuousWithinAt (intLatticeRay n) (Set.Ioi (0 : ℝ)) lam₀ := by
  intro hcont
  let u : ℕ → ℝ := fun k ↦ lam₀ * (1 + 1 / ((k : ℝ) + 1))
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Ioi (0 : ℝ) := fun k ↦ by
    rw [Set.mem_Ioi]
    dsimp only [u]
    positivity
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds lam₀) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal :
        Filter.Tendsto (fun k : ℕ ↦ lam₀ * (1 + 1 / ((k : ℝ) + 1))) Filter.atTop
          (nhds (lam₀ * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
    rwa [add_zero, mul_one] at hreal
  have hdist_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ dist (intLatticeRay n (u k)) (intLatticeRay n lam₀))
        Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_tendsto (Filter.Eventually.of_forall hu_mem)))
  have hge : ∀ k : ℕ, lam₀ / 2 ≤ dist (intLatticeRay n (u k)) (intLatticeRay n lam₀) := by
    intro k
    have huk_pos : 0 < u k := hu_mem k
    rw [intLatticeRay_of_pos n huk_pos, intLatticeRay_of_pos n hlam₀, dist_comm]
    let l₀ : ℝ≥0ˣ :=
      Units.mk0 lam₀.toNNReal (fun h ↦ hlam₀.not_ge (Real.toNNReal_eq_zero.mp h))
    let lk : ℝ≥0ˣ :=
      Units.mk0 (u k).toNNReal (fun h ↦ huk_pos.not_ge (Real.toNNReal_eq_zero.mp h))
    have hlt : l₀ < lk := by
      rw [← Units.val_lt_val]
      change lam₀.toNNReal < (u k).toNNReal
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hlam₀.le, Real.coe_toNNReal _ huk_pos.le]
      dsimp only [u]
      nlinarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hstep := half_mul_le_dist_cloudHomothetyRn_intLatticeCloud n hlt
    have hl₀_coe : ((l₀ : ℝ≥0) : ℝ) = lam₀ := Real.coe_toNNReal lam₀ hlam₀.le
    rwa [hl₀_coe] at hstep
  have hlim_ge : lam₀ / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist_tendsto (Filter.Eventually.of_forall hge)
  linarith

/-- Corollary 5 (`main.tex`, lines 476–478): for $n \ge 1$, the curve $\lambda \mapsto
\lambda [\mathbb{Z}^n]$ is not continuous on $(0, \infty)$ in the Gromov–Hausdorff cloud
$[\mathbb{R}^n]$. -/
theorem not_continuousOn_intLatticeRay (n : ℕ) [NeZero n] :
    ¬ ContinuousOn (intLatticeRay n) (Set.Ioi (0 : ℝ)) := by
  intro hcont
  exact not_continuousWithinAt_intLatticeRay n zero_lt_one (hcont 1 zero_lt_one)

/-- Corollary 5 (`main.tex`, lines 476–478, non-geodesic conclusion): for $n \ge 1$ and any
$0 < a < b$, the affine parametrization $s \mapsto ((1 - s) a + s b) [\mathbb{Z}^n]$ is not a
geodesic segment in $[\mathbb{R}^n]$. -/
theorem not_isGeodesicSegment_intLatticeRay (n : ℕ) [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ¬ TauCeti.IsGeodesicSegment (fun s : ℝ ↦ intLatticeRay n ((1 - s) * a + s * b))
      (intLatticeRay n a) (intLatticeRay n b) := by
  intro hgeo
  let γ : ℝ → Metric.GHCloud (EuclidSpace n) := fun s ↦ intLatticeRay n ((1 - s) * a + s * b)
  let D : ℝ := dist (intLatticeRay n a) (intLatticeRay n b)
  have hD_nn : 0 ≤ D := dist_nonneg
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    refine ⟨ε / (D + 1), by positivity, fun s hs hdist ↦ ?_⟩
    rw [hgeo.dist_eq s hs s₀ hs₀]
    have hmul_lt : |s - s₀| * D < (ε / (D + 1)) * (D + 1) := by
      rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
      · rw [← hD0, mul_zero]
        positivity
      · exact mul_lt_mul'' hdist (by linarith) (abs_nonneg _) hD_pos.le
    rwa [div_mul_cancel₀ _ (by linarith)] at hmul_lt
  let invAff : ℝ → ℝ := fun lam ↦ (lam - a) / (b - a)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hcomp : ContinuousOn (fun lam : ℝ ↦ γ (invAff lam)) (Set.Icc a b) :=
    hγ_cont.comp (by fun_prop) fun lam hlam ↦ by
      rw [Set.mem_Icc] at hlam ⊢
      dsimp only [invAff]
      exact ⟨div_nonneg (sub_nonneg.mpr hlam.1) hba_pos.le,
        (div_le_one hba_pos).mpr (by linarith)⟩
  have hmid : (a + b) / 2 ∈ Set.Icc a b :=
    ⟨by linarith, by linarith⟩
  have hnhds : Set.Icc a b ∈ nhds ((a + b) / 2) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hcont_mid : ContinuousAt (fun lam : ℝ ↦ γ (invAff lam)) ((a + b) / 2) :=
    (hcomp ((a + b) / 2) hmid).continuousAt hnhds
  have hcongr : (fun lam : ℝ ↦ γ (invAff lam)) = intLatticeRay n := by
    ext lam
    dsimp only [γ, invAff]
    congr 1
    field_simp [hba_pos.ne']
    ring
  rw [hcongr] at hcont_mid
  exact not_continuousWithinAt_intLatticeRay n (by linarith) hcont_mid.continuousWithinAt

end Corollaries4And5CloudDiscontinuity

end Papers.arxiv_2504_14629
