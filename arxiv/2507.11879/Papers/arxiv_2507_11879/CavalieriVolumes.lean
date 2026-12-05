module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11879.Defs
public import Papers.arxiv_2507_11879.ShadowVolumeBound
public import Papers.arxiv_2507_11879.SphericalSegmentAsymptotics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cavalieri Slice Volume Identities for Spherical Segments and Semi-Balls

This module bridges the geometric sets in $\mathbb{R}^d$ from Jie Ding, Xiang Wei, and Shuai Ma,
*Asymptotic Critical Radii in Random Geometric Graphs over Higher-dimensional Regions*
(`arXiv:2507.11879v1`) with their one-dimensional Cavalieri slice integrals, under standard Lean
axioms:

- `majorSphericalSegment` and `volume_real_majorSphericalSegment_eq`: proves that the Lebesgue
  volume of $\{x \in \mathbb{R}^d : \|x\| \le r,\, x_1 \le t\}$ equals
  `sphericalSegmentVolume d r t` for $d \ge 2$, $r > 0$, and $-r \le t \le r$
  (`RGGHD.tex`, Eq. (12), lines 298–306).
- `semiBall` and `volume_real_semiBall_diff_closedBall_eq`: proves that the Lebesgue volume of
  $B_{\mathrm{semi}}(x, r) \setminus B(y, r)$ equals `semiSphereShadowVolume d r L` for $d \ge 2$,
  $0 < L < r$, and $\mathrm{dist}(x, y) = L$ (`RGGHD.tex`, Lemma 3, lines 701–710).
- `lem_shadow_low_bound_geometric`: restates Lemma 3 directly on the geometric volume of
  $B_{\mathrm{semi}}(x, r) \setminus B(y, r)$.
- `lem_shadow_low_bound_exact_small_ratio`: shows that for all $d \ge 3$ and sufficiently small
  $L / r$, the exact leading lower bound `semiSphereLeadingTerm d L ≤ semiSphereShadowVolume d r L`
  holds.
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real intervalIntegral
open scoped ENNReal NNReal Nat Topology

/-- The major spherical segment
$\{x \in \mathbb{R}^d : \|x\| \le r,\, x_1 \le t\}$ from Eq. (12) (`RGGHD.tex`, line 298). -/
def majorSphericalSegment (d : ℕ) (hd : 0 < d) (r t : ℝ) : Set (EuclideanSpaceDim d) :=
  {x | ‖x‖ ≤ r ∧ x ⟨0, hd⟩ ≤ t}

theorem majorSphericalSegment_def (d : ℕ) (hd : 0 < d) (r t : ℝ) :
    majorSphericalSegment d hd r t = {x | ‖x‖ ≤ r ∧ x ⟨0, hd⟩ ≤ t} := by
  rfl

@[simp]
theorem mem_majorSphericalSegment {d : ℕ} (hd : 0 < d) {r t : ℝ} {x : EuclideanSpaceDim d} :
    x ∈ majorSphericalSegment d hd r t ↔ ‖x‖ ≤ r ∧ x ⟨0, hd⟩ ≤ t :=
  Iff.rfl

/-- The semi-hypersphere $B_{\mathrm{semi}}(x, r)$ of the closed ball $\overline{B}(x, r)$
bounded by the hyperplane through $x$ perpendicular to $y - x$ and containing $y$
(`RGGHD.tex`, Lemma 3, line 703). -/
def semiBall (d : ℕ) (x y : EuclideanSpaceDim d) (r : ℝ) : Set (EuclideanSpaceDim d) :=
  {z ∈ Metric.closedBall x r | 0 ≤ inner ℝ (z - x) (y - x)}

theorem semiBall_def (d : ℕ) (x y : EuclideanSpaceDim d) (r : ℝ) :
    semiBall d x y r = {z ∈ Metric.closedBall x r | 0 ≤ inner ℝ (z - x) (y - x)} := by
  rfl

@[simp]
theorem mem_semiBall {d : ℕ} {x y z : EuclideanSpaceDim d} {r : ℝ} :
    z ∈ semiBall d x y r ↔ z ∈ Metric.closedBall x r ∧ 0 ≤ inner ℝ (z - x) (y - x) :=
  Iff.rfl

/-! ### Coordinate-Splitting Cavalieri Machinery -/

private noncomputable def coordSplitEquiv (m : ℕ) :
    EuclideanSpaceDim (m + 1) ≃ᵐ ℝ × EuclideanSpaceDim m :=
  ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))

private theorem volume_preserving_coordSplitEquiv (m : ℕ) :
    MeasurePreserving (coordSplitEquiv m) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have h2 :
      MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
        volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have h3 :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))
        volume volume := by
    have hto :
        MeasurePreserving (WithLp.toLp 2 (V := Fin m → ℝ))
          (volume : Measure (Fin m → ℝ)) (volume : Measure (EuclideanSpaceDim m)) :=
      PiLp.volume_preserving_toLp (Fin m)
    have hprod :
        MeasurePreserving (Prod.map id (WithLp.toLp 2 (V := Fin m → ℝ)))
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
          ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpaceDim m))) :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod hto
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hprod
  exact (h3.comp h2).comp h1

private theorem coordSplitEquiv_symm_zero (m : ℕ) (t : ℝ) (z : EuclideanSpaceDim m) :
    (coordSplitEquiv m).symm (t, z) 0 = t := by
  simp [coordSplitEquiv, MeasurableEquiv.piFinSuccAbove]
  rfl

private theorem coordSplitEquiv_symm_succ (m : ℕ) (t : ℝ) (z : EuclideanSpaceDim m)
    (i : Fin m) :
    (coordSplitEquiv m).symm (t, z) i.succ = z i := by
  simp [coordSplitEquiv, MeasurableEquiv.piFinSuccAbove]
  rfl

private theorem coordSplitEquiv_symm_norm_sq (m : ℕ) (t : ℝ) (z : EuclideanSpaceDim m) :
    ‖(coordSplitEquiv m).symm (t, z)‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [coordSplitEquiv_symm_zero, coordSplitEquiv_symm_succ, Real.norm_eq_abs, sq_abs]

private theorem volume_eq_lintegral_slice (m : ℕ) {S : Set (EuclideanSpaceDim (m + 1))}
    (hS : MeasurableSet S) :
    (volume : Measure (EuclideanSpaceDim (m + 1))) S =
      ∫⁻ t : ℝ, (volume : Measure (EuclideanSpaceDim m))
        {z | (coordSplitEquiv m).symm (t, z) ∈ S} := by
  have hmp : MeasurePreserving (coordSplitEquiv m).symm volume volume :=
    (volume_preserving_coordSplitEquiv m).symm
  have hpre :
      (volume : Measure (ℝ × EuclideanSpaceDim m)) ((coordSplitEquiv m).symm ⁻¹' S) =
        (volume : Measure (EuclideanSpaceDim (m + 1))) S :=
    hmp.measure_preimage_equiv S
  rw [← hpre, Measure.volume_eq_prod, Measure.prod_apply ((coordSplitEquiv m).symm.measurable hS)]
  rfl

private theorem volume_closedBall_sqrt {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure (EuclideanSpaceDim m)) (Metric.closedBall 0 √a) =
      ENNReal.ofReal (unitBallVolume m * a ^ ((m : ℝ) / 2)) := by
  have hreal := volume_real_closedBall_eq_ballVolume hm (0 : EuclideanSpaceDim m)
    (Real.sqrt_nonneg a)
  rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume) (x := 0) (r := √a)).ne]
  change ENNReal.ofReal ((volume : Measure (EuclideanSpaceDim m)).real (Metric.closedBall 0 √a)) = _
  rw [hreal, ballVolume_eq_unitBallVolume_mul_pow]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  ring_nf

private theorem volume_real_eq_intervalIntegral_of_slices {m : ℕ}
    {S : Set (EuclideanSpaceDim (m + 1))} (hS : MeasurableSet S)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hslice_in : ∀ t ∈ Set.Icc a b,
      (volume : Measure (EuclideanSpaceDim m)) {z | (coordSplitEquiv m).symm (t, z) ∈ S} =
        ENNReal.ofReal (f t))
    (hslice_out : ∀ t ∉ Set.Icc a b,
      {z : EuclideanSpaceDim m | (coordSplitEquiv m).symm (t, z) ∈ S} = ∅) :
    (volume : Measure (EuclideanSpaceDim (m + 1))).real S = ∫ t in a..b, f t := by
  have hvol :
      (volume : Measure (EuclideanSpaceDim (m + 1))) S =
        ENNReal.ofReal (∫ t in a..b, f t) := by
    rw [volume_eq_lintegral_slice m hS]
    have hEq :
        (fun t : ℝ ↦ (volume : Measure (EuclideanSpaceDim m))
            {z | (coordSplitEquiv m).symm (t, z) ∈ S}) =
          (Set.Icc a b).indicator (fun t ↦ ENNReal.ofReal (f t)) := by
      funext t
      by_cases ht : t ∈ Set.Icc a b
      · rw [Set.indicator_of_mem ht, hslice_in t ht]
      · rw [Set.indicator_of_notMem ht, hslice_out t ht, measure_empty]
    rw [hEq, lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn f (Set.Icc a b) volume := hf_cont.integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] f :=
      ae_restrict_of_forall_mem measurableSet_Icc hf_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  have hint_nn : 0 ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_nonneg hab hf_nonneg
  rw [Measure.real, hvol, ENNReal.toReal_ofReal hint_nn]

/-! ### Major Spherical Segment Volume (Eq. (12)) -/

/-- The Lebesgue volume of the major spherical segment
$\{x \in \mathbb{R}^d : \|x\| \le r,\, x_1 \le t\}$ equals the Cavalieri integral
`sphericalSegmentVolume d r t` for $d \ge 2$, $r > 0$, and $-r \le t \le r$
(`RGGHD.tex`, Eq. (12) and line 305). -/
theorem volume_real_majorSphericalSegment_eq {d : ℕ} (hd : 2 ≤ d) {r t : ℝ}
    (hr : 0 < r) (ht1 : -r ≤ t) (ht2 : t ≤ r) :
    (volume : Measure (EuclideanSpaceDim d)).real (majorSphericalSegment d (by omega) r t) =
      sphericalSegmentVolume d r t := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < m := by omega
  let S : Set (EuclideanSpaceDim (m + 1)) := majorSphericalSegment (m + 1) (by omega) r t
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {x : EuclideanSpaceDim (m + 1) | ‖x‖ ≤ r} :=
      isClosed_le continuous_norm continuous_const |>.measurableSet
    have h2 : MeasurableSet {x : EuclideanSpaceDim (m + 1) | x 0 ≤ t} :=
      isClosed_le (EuclideanSpace.proj (0 : Fin (m + 1))).continuous continuous_const
        |>.measurableSet
    have hSeq : S = {x : EuclideanSpaceDim (m + 1) | ‖x‖ ≤ r} ∩
        {x : EuclideanSpaceDim (m + 1) | x 0 ≤ t} := by
      ext x
      simp only [S, mem_majorSphericalSegment, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rfl
    rw [hSeq]
    exact h1.inter h2
  let f : ℝ → ℝ := fun u ↦ unitBallVolume m * (r ^ 2 - u ^ 2) ^ ((m : ℝ) / 2)
  have hf_cont : ContinuousOn f (Set.Icc (-r) t) := by
    refine (Continuous.mul continuous_const ?_).continuousOn
    exact Continuous.rpow_const (continuous_const.sub (continuous_id.pow 2))
      (fun _ ↦ Or.inr (by positivity))
  have hf_nonneg : ∀ u ∈ Set.Icc (-r) t, 0 ≤ f u := by
    intro u hu
    refine mul_nonneg (unitBallVolume_pos m).le (Real.rpow_nonneg ?_ _)
    nlinarith [hu.1, hu.2]
  have hslice_in : ∀ u ∈ Set.Icc (-r) t,
      (volume : Measure (EuclideanSpaceDim m)) {z | (coordSplitEquiv m).symm (u, z) ∈ S} =
        ENNReal.ofReal (f u) := by
    intro u hu
    have hru : 0 ≤ r ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hset :
        {z : EuclideanSpaceDim m | (coordSplitEquiv m).symm (u, z) ∈ S} =
          Metric.closedBall 0 √(r ^ 2 - u ^ 2) := by
      ext z
      simp only [Set.mem_ofPred_eq, S, mem_majorSphericalSegment, Metric.mem_closedBall,
        dist_zero_right]
      have h0 : (coordSplitEquiv m).symm (u, z) ⟨0, by omega⟩ = u :=
        coordSplitEquiv_symm_zero m u z
      rw [h0]
      constructor
      · intro ⟨hnorm, _⟩
        have hsq : u ^ 2 + ‖z‖ ^ 2 ≤ r ^ 2 := by
          rw [← coordSplitEquiv_symm_norm_sq m u z]
          nlinarith [norm_nonneg ((coordSplitEquiv m).symm (u, z))]
        exact Real.le_sqrt_of_sq_le (by linarith)
      · intro hz
        refine ⟨?_, hu.2⟩
        have hsqz : ‖z‖ ^ 2 ≤ r ^ 2 - u ^ 2 := by
          have := mul_self_le_mul_self (norm_nonneg z) hz
          rwa [← sq, Real.mul_self_sqrt hru] at this
        have hsqw : ‖(coordSplitEquiv m).symm (u, z)‖ ^ 2 ≤ r ^ 2 := by
          rw [coordSplitEquiv_symm_norm_sq m u z]
          linarith
        nlinarith [norm_nonneg ((coordSplitEquiv m).symm (u, z))]
    rw [hset, volume_closedBall_sqrt hm hru]
  have hslice_out : ∀ u ∉ Set.Icc (-r) t,
      {z : EuclideanSpaceDim m | (coordSplitEquiv m).symm (u, z) ∈ S} = ∅ := by
    intro u hu
    ext z
    simp only [Set.mem_ofPred_eq, S, mem_majorSphericalSegment, Set.mem_empty_iff_false,
      iff_false, not_and_or, not_le]
    have h0 : (coordSplitEquiv m).symm (u, z) ⟨0, by omega⟩ = u :=
      coordSplitEquiv_symm_zero m u z
    rw [h0]
    by_cases hle : u ≤ t
    · left
      have hlt : u < -r := by
        by_contra hge
        exact hu ⟨not_lt.mp hge, hle⟩
      have hsq : r ^ 2 < ‖(coordSplitEquiv m).symm (u, z)‖ ^ 2 := by
        rw [coordSplitEquiv_symm_norm_sq m u z]
        nlinarith [sq_nonneg ‖z‖]
      nlinarith [norm_nonneg ((coordSplitEquiv m).symm (u, z))]
    · right
      exact not_le.mp hle
  have hstep := volume_real_eq_intervalIntegral_of_slices hS_meas ht1 hf_cont hf_nonneg
    hslice_in hslice_out
  rw [hstep, sphericalSegmentVolume_def]
  have hr_ne : r ≠ 0 := hr.ne'
  have hsub :
      (∫ u in (-r)..t, f u) =
        r * ∫ v in (-1 : ℝ)..(t / r), f (r * v) := by
    have h1 := intervalIntegral.mul_integral_comp_mul_left (f := f) (a := (-1 : ℝ)) (b := t / r)
      (c := r)
    rw [mul_neg_one, mul_div_cancel₀ t hr_ne] at h1
    exact h1.symm
  rw [hsub]
  have hexp : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
    push_cast
    ring
  have hcongr :
      (∫ v in (-1 : ℝ)..(t / r), f (r * v)) =
        ∫ v in (-1 : ℝ)..(t / r),
          (unitBallVolume m * r ^ m) * sphericalSegmentKernel (m + 1) v := by
    refine intervalIntegral.integral_congr (fun v hv ↦ ?_)
    have hv1 : -1 ≤ v ∧ v ≤ 1 := by
      have htr : t / r ≤ 1 := (div_le_one hr).mpr ht2
      have htr' : -1 ≤ t / r := by
        rw [le_div_iff₀ hr]
        linarith
      rw [Set.uIcc_of_le htr'] at hv
      exact ⟨hv.1, hv.2.trans htr⟩
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [hv1.1, hv1.2]
    dsimp [f]
    rw [sphericalSegmentKernel_def, hexp]
    have hfac : r ^ 2 - (r * v) ^ 2 = r ^ 2 * (1 - v ^ 2) := by ring
    have hrpow : (r ^ 2) ^ ((m : ℝ) / 2) = r ^ m := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      have h2m : ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by
        push_cast
        ring
      rw [h2m, Real.rpow_natCast]
    rw [hfac, Real.mul_rpow (sq_nonneg r) h1v, hrpow]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hpred : m + 1 - 1 = m := by omega
  rw [hpred, pow_succ]
  ring

/-! ### Semi-Hypersphere Shadow Volume (Lemma 3) -/

private theorem exists_isometry_map_unit_to_single_zero (m : ℕ) {u : EuclideanSpaceDim (m + 1)}
    (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpaceDim (m + 1) ≃ₗᵢ[ℝ] EuclideanSpaceDim (m + 1),
      U u = EuclideanSpace.single 0 1 := by
  let s : Set (Fin (m + 1)) := {0}
  let v : Fin (m + 1) → EuclideanSpaceDim (m + 1) := fun _ ↦ u
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa [v] using hu
    · exfalso
      apply hij
      ext
      have hi : i.1 = 0 := i.2
      have hj : j.1 = 0 := j.2
      rw [hi, hj]
  have hcard : Module.finrank ℝ (EuclideanSpaceDim (m + 1)) = Fintype.card (Fin (m + 1)) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr, ?_⟩
  have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
  rw [← hb0, b.repr_self]

/-- The Lebesgue volume of the semi-hypersphere shadow $B_{\mathrm{semi}}(x, r) \setminus B(y, r)$
equals the Cavalieri slice integral `semiSphereShadowVolume d r L` for $d \ge 2$, $0 < L < r$, and
$\mathrm{dist}(x, y) = L$ (`RGGHD.tex`, Lemma 3, lines 703–710). -/
theorem volume_real_semiBall_diff_closedBall_eq {d : ℕ} (hd : 2 ≤ d)
    (x y : EuclideanSpaceDim d) {r L : ℝ} (hL0 : 0 < L) (hLr : L < r) (hdist : dist x y = L) :
    (volume : Measure (EuclideanSpaceDim d)).real (semiBall d x y r \ Metric.closedBall y r) =
      semiSphereShadowVolume d r L := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < m := by omega
  have hr : 0 < r := hL0.trans hLr
  let v : EuclideanSpaceDim (m + 1) := y - x
  have hv_norm : ‖v‖ = L := by
    simpa [v, dist_eq_norm, norm_sub_rev] using hdist
  let u : EuclideanSpaceDim (m + 1) := L⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL0.le), hv_norm, inv_mul_cancel₀ hL0.ne']
  obtain ⟨U, hUu⟩ := exists_isometry_map_unit_to_single_zero m hu_norm
  let e₀ : EuclideanSpaceDim (m + 1) := EuclideanSpace.single 0 1
  have hUv : U v = L • e₀ := by
    have hv_eq : v = L • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hL0.ne']
    rw [hv_eq, map_smul, hUu]
  let S₁ : Set (EuclideanSpaceDim (m + 1)) :=
    {w | ‖w‖ ≤ r ∧ 0 ≤ w 0 ∧ r < dist w (L • e₀)}
  have htrans :
      (volume : Measure (EuclideanSpaceDim (m + 1)))
          (semiBall (m + 1) x y r \ Metric.closedBall y r) =
        (volume : Measure (EuclideanSpaceDim (m + 1))) S₁ := by
    let S₀ : Set (EuclideanSpaceDim (m + 1)) :=
      semiBall (m + 1) 0 v r \ Metric.closedBall v r
    have hpre_add :
        (fun z : EuclideanSpaceDim (m + 1) ↦ z + x) ⁻¹'
            (semiBall (m + 1) x y r \ Metric.closedBall y r) = S₀ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_sdiff, mem_semiBall, Metric.mem_closedBall,
        dist_eq_norm, add_sub_cancel_right, sub_zero, S₀, v]
      have hsub : z + x - y = z - (y - x) := by abel
      rw [hsub]
    have hvol_add :
        (volume : Measure (EuclideanSpaceDim (m + 1)))
            (semiBall (m + 1) x y r \ Metric.closedBall y r) =
          (volume : Measure (EuclideanSpaceDim (m + 1))) S₀ := by
      rw [← hpre_add]
      exact ((measurePreserving_add_right volume x).measure_preimage_equiv
        (f := MeasurableEquiv.addRight x) _).symm
    have hpre_U : U ⁻¹' S₁ = S₀ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, mem_semiBall,
        Metric.mem_closedBall, S₁, S₀, not_le]
      have hnorm : ‖U z‖ = ‖z‖ := U.norm_map z
      have hdistU : dist (U z) (L • e₀) = dist z v := by
        rw [← hUv]
        exact U.dist_map z v
      have hinner : inner ℝ z v = L * (U z) 0 := by
        rw [← U.inner_map_map z v, hUv, inner_smul_right,
          EuclideanSpace.inner_single_right]
        simp
      simp only [dist_zero_right, sub_zero, hnorm, hdistU, hinner]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, mul_nonneg hL0.le h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, nonneg_of_mul_nonneg_right h2 hL0, h3⟩
    have hvol_U :
        (volume : Measure (EuclideanSpaceDim (m + 1))) S₀ =
          (volume : Measure (EuclideanSpaceDim (m + 1))) S₁ := by
      rw [← hpre_U]
      exact U.measurePreserving.measure_preimage_equiv (f := U.toHomeomorph.toMeasurableEquiv) S₁
    exact hvol_add.trans hvol_U
  rw [Measure.real, htrans]
  change (volume : Measure (EuclideanSpaceDim (m + 1))).real S₁ = _
  have hS₁_meas : MeasurableSet S₁ := by
    have h1 : MeasurableSet {w : EuclideanSpaceDim (m + 1) | ‖w‖ ≤ r} :=
      isClosed_le continuous_norm continuous_const |>.measurableSet
    have h2 : MeasurableSet {w : EuclideanSpaceDim (m + 1) | 0 ≤ w 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
        |>.measurableSet
    have h3 : MeasurableSet {w : EuclideanSpaceDim (m + 1) | r < dist w (L • e₀)} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.measurableSet
    exact h1.inter (h2.inter h3)
  have hcont : ContinuousOn (semiSphereShadowSlice (m + 1) r L) (Set.Icc 0 (L / 2)) := by
    refine Continuous.continuousOn ?_
    have hexp_eq : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
      push_cast
      ring
    have hexp : 0 ≤ (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
      rw [hexp_eq]
      positivity
    have h1 : Continuous fun t : ℝ ↦ (r ^ 2 - t ^ 2) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) :=
      Continuous.rpow_const (continuous_const.sub (continuous_id.pow 2)) (fun _ ↦ Or.inr hexp)
    have h2 : Continuous fun t : ℝ ↦ (r ^ 2 - (L - t) ^ 2) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) :=
      Continuous.rpow_const
        (continuous_const.sub ((continuous_const.sub continuous_id).pow 2)) (fun _ ↦ Or.inr hexp)
    have hfn :
        semiSphereShadowSlice (m + 1) r L =
          fun t ↦ unitBallVolume (m + 1 - 1) *
            ((r ^ 2 - t ^ 2) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) -
              (r ^ 2 - (L - t) ^ 2) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2)) := by
      funext t
      exact semiSphereShadowSlice_def (m + 1) r L t
    rw [hfn]
    exact continuous_const.mul (h1.sub h2)
  have hnn : ∀ t ∈ Set.Icc 0 (L / 2), 0 ≤ semiSphereShadowSlice (m + 1) r L t :=
    fun t ht ↦ semiSphereShadowSlice_nonneg (by omega) hLr.le ht.1 ht.2
  have hdist_split :
      ∀ (t : ℝ) (z : EuclideanSpaceDim m),
        dist ((coordSplitEquiv m).symm (t, z)) (L • e₀) ^ 2 = (L - t) ^ 2 + ‖z‖ ^ 2 := by
    intro t z
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    have h0 : ((coordSplitEquiv m).symm (t, z) - L • e₀) 0 = t - L := by
      simp [e₀, coordSplitEquiv_symm_zero]
    have hsucc : ∀ i : Fin m, ((coordSplitEquiv m).symm (t, z) - L • e₀) i.succ = z i := by
      intro i
      simp [e₀, EuclideanSpace.single, coordSplitEquiv_symm_succ, Fin.succ_ne_zero]
    simp only [h0, hsucc, Real.norm_eq_abs, sq_abs]
    ring
  have hslice_in : ∀ t ∈ Set.Icc 0 (L / 2),
      (volume : Measure (EuclideanSpaceDim m)) {z | (coordSplitEquiv m).symm (t, z) ∈ S₁} =
        ENNReal.ofReal (semiSphereShadowSlice (m + 1) r L t) := by
    intro t ht
    have ha1 : 0 ≤ r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ha2 : 0 ≤ r ^ 2 - (L - t) ^ 2 := by nlinarith [ht.1, ht.2]
    have hle : √(r ^ 2 - (L - t) ^ 2) ≤ √(r ^ 2 - t ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
    have hset :
        {z : EuclideanSpaceDim m | (coordSplitEquiv m).symm (t, z) ∈ S₁} =
          Metric.closedBall 0 √(r ^ 2 - t ^ 2) \ Metric.closedBall 0 √(r ^ 2 - (L - t) ^ 2) := by
      ext z
      simp only [Set.mem_ofPred_eq, S₁, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right,
        not_le, coordSplitEquiv_symm_zero]
      constructor
      · rintro ⟨hnorm, _, hgt⟩
        refine ⟨?_, ?_⟩
        · have hsq : t ^ 2 + ‖z‖ ^ 2 ≤ r ^ 2 := by
            rw [← coordSplitEquiv_symm_norm_sq m t z]
            nlinarith [norm_nonneg ((coordSplitEquiv m).symm (t, z))]
          exact Real.le_sqrt_of_sq_le (by linarith)
        · have hsq : r ^ 2 < (L - t) ^ 2 + ‖z‖ ^ 2 := by
            rw [← hdist_split t z]
            nlinarith [dist_nonneg (x := (coordSplitEquiv m).symm (t, z)) (y := L • e₀)]
          have hz_pos : 0 < ‖z‖ := by nlinarith [norm_nonneg z]
          exact Real.sqrt_lt' hz_pos |>.mpr (by linarith)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ht.1, ?_⟩
        · have hsqz : ‖z‖ ^ 2 ≤ r ^ 2 - t ^ 2 := by
            have := mul_self_le_mul_self (norm_nonneg z) h1
            rwa [← sq, Real.mul_self_sqrt ha1] at this
          have hsqw : ‖(coordSplitEquiv m).symm (t, z)‖ ^ 2 ≤ r ^ 2 := by
            rw [coordSplitEquiv_symm_norm_sq m t z]
            linarith
          nlinarith [norm_nonneg ((coordSplitEquiv m).symm (t, z))]
        · have hsqz : r ^ 2 - (L - t) ^ 2 < ‖z‖ ^ 2 := by
            have := mul_self_lt_mul_self (Real.sqrt_nonneg _) h2
            rwa [Real.mul_self_sqrt ha2, ← sq] at this
          have hsqd : r ^ 2 < dist ((coordSplitEquiv m).symm (t, z)) (L • e₀) ^ 2 := by
            rw [hdist_split t z]
            linarith
          nlinarith [dist_nonneg (x := (coordSplitEquiv m).symm (t, z)) (y := L • e₀)]
    have hsub :
        Metric.closedBall (0 : EuclideanSpaceDim m) √(r ^ 2 - (L - t) ^ 2) ⊆
          Metric.closedBall (0 : EuclideanSpaceDim m) √(r ^ 2 - t ^ 2) :=
      Metric.closedBall_subset_closedBall hle
    rw [hset, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne, volume_closedBall_sqrt hm ha1, volume_closedBall_sqrt hm ha2]
    have hnonneg2 : 0 ≤ unitBallVolume m * (r ^ 2 - (L - t) ^ 2) ^ ((m : ℝ) / 2) :=
      mul_nonneg (unitBallVolume_pos m).le (Real.rpow_nonneg ha2 _)
    rw [← ENNReal.ofReal_sub _ hnonneg2, semiSphereShadowSlice_def]
    have hpred : m + 1 - 1 = m := by omega
    have hexp : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
      push_cast
      ring
    rw [hpred, hexp]
    congr 1
    ring
  have hslice_out : ∀ t ∉ Set.Icc 0 (L / 2),
      {z : EuclideanSpaceDim m | (coordSplitEquiv m).symm (t, z) ∈ S₁} = ∅ := by
    intro t ht
    ext z
    simp only [Set.mem_ofPred_eq, S₁, Set.mem_empty_iff_false, iff_false,
      coordSplitEquiv_symm_zero]
    rintro ⟨hnorm, ht0, hgt⟩
    have hgtL : L / 2 < t := by
      by_contra hle
      exact ht ⟨ht0, not_lt.mp hle⟩
    have hsq1 : t ^ 2 + ‖z‖ ^ 2 ≤ r ^ 2 := by
      rw [← coordSplitEquiv_symm_norm_sq m t z]
      nlinarith [norm_nonneg ((coordSplitEquiv m).symm (t, z))]
    have hsq2 : r ^ 2 < (L - t) ^ 2 + ‖z‖ ^ 2 := by
      rw [← hdist_split t z]
      nlinarith [dist_nonneg (x := (coordSplitEquiv m).symm (t, z)) (y := L • e₀)]
    nlinarith
  rw [volume_real_eq_intervalIntegral_of_slices hS₁_meas (by linarith) hcont hnn hslice_in
    hslice_out, semiSphereShadowVolume_def]

/-- **Lemma 3 (Geometric Form)** (`\label{lem:shadow-low-bound}`, `RGGHD.tex`, lines 701–725):
For $d \ge 3$, $x, y \in \mathbb{R}^d$ at distance $L = \mathrm{dist}(x, y)$ with $0 < L < r$, the
Lebesgue volume of $B_{\mathrm{semi}}(x, r) \setminus B(y, r)$ satisfies
$$|B_{\mathrm{semi}}(x, r) \setminus B(y, r)| \ge
  \frac{(d - 1)\pi^{(d-1)/2} L^d}{16\Gamma((d+1)/2)}
  \left(1 + \eta\left(\frac{L}{r}\right)\right),$$
where $\eta(\tau) \to 0$ as $\tau \to 0$. -/
theorem lem_shadow_low_bound_geometric {d : ℕ} (hd : 3 ≤ d)
    (x y : EuclideanSpaceDim d) {r L : ℝ} (hL0 : 0 < L) (hLr : L < r) (hdist : dist x y = L) :
    semiSphereLeadingTerm d L * (1 + semiSphereRelativeError d (L / r)) ≤
      (volume : Measure (EuclideanSpaceDim d)).real
        (semiBall d x y r \ Metric.closedBall y r) := by
  rw [volume_real_semiBall_diff_closedBall_eq (by omega) x y hL0 hLr hdist]
  exact lem_shadow_low_bound hd hL0 hLr

/-- **Exact Small-Ratio Lower Bound in Lemma 3** (`RGGHD.tex`, lines 704, 720–724):
For every $d \ge 3$, there exists $\delta > 0$ such that for all $0 < L < r$ with $L / r < \delta$,
$$V^*(L) \ge \frac{(d - 1)\pi^{(d-1)/2} L^d}{16\Gamma((d+1)/2)},$$
showing that the $1 + o((L / r)^2)$ factor in Lemma 3 can be bounded below by $1$ for all
sufficiently small ratios $L / r$. -/
theorem lem_shadow_low_bound_exact_small_ratio {d : ℕ} (hd : 3 ≤ d) :
    ∃ δ > 0, ∀ ⦃r L : ℝ⦄, 0 < L → L < r → L / r < δ →
      semiSphereLeadingTerm d L ≤ semiSphereShadowVolume d r L := by
  by_cases hd3 : d = 3
  · subst hd3
    refine ⟨1, one_pos, fun r L hL0 hLr _ ↦ ?_⟩
    have hr : 0 < r := hL0.trans hLr
    have hquarter := semiSphereQuarterBound_le_semiSphereShadowVolume (d := 3) (by omega) hr
      hL0.le hLr.le
    refine le_trans ?_ hquarter
    rw [semiSphereLeadingTerm_eq_unitBallVolume (by omega), semiSphereQuarterBound_def]
    have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one, Real.rpow_one]
    have hr_ne : r ≠ 0 := hr.ne'
    have h3 : (3 - 1 : ℕ) = 2 := rfl
    rw [h3]
    have halg :
        (((3 : ℕ) : ℝ) - 1) / 16 * unitBallVolume 2 * L ^ 3 =
          L * r ^ 2 / 4 * unitBallVolume 2 *
            (1 - 1 / 16 * (L / r) ^ 2 - (1 - 9 / 16 * (L / r) ^ 2)) := by
      field_simp [hr_ne]
      norm_num
      ring
    exact halg.le
  · have hd4 : 4 ≤ d := by omega
    refine ⟨(1 / 2 : ℝ) ^ d, pow_pos (by norm_num) d, fun r L hL0 hLr hratio ↦ ?_⟩
    have hr : 0 < r := hL0.trans hLr
    have hquarter := semiSphereQuarterBound_le_semiSphereShadowVolume (d := d) (by omega) hr
      hL0.le hLr.le
    refine le_trans ?_ hquarter
    let τ : ℝ := L / r
    have hτ_pos : 0 < τ := div_pos hL0 hr
    have hδ_le : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simpa using h1
    have hτ_half : τ < 1 / 2 := hratio.trans_le hδ_le
    let lo : ℝ := 1 - 9 / 16 * τ ^ 2
    let hi : ℝ := 1 - 1 / 16 * τ ^ 2
    have hlo_ge : (1 / 2 : ℝ) ≤ lo := by
      dsimp [lo]
      nlinarith
    have hlo_lt_hi : lo < hi := by
      dsimp [lo, hi]
      nlinarith
    let p : ℝ := ((d : ℝ) - 1) / 2
    have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hp_sub_nonneg : 0 ≤ p - 1 := by
      dsimp [p]
      linarith
    have hp_sub_le : p - 1 ≤ (d : ℝ) := by
      dsimp [p]
      linarith
    have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc lo hi) :=
      ContinuousOn.rpow_const continuousOn_id (fun x hx ↦ Or.inl (by linarith [hx.1]))
    have hderiv_pow : ∀ x ∈ Set.Ioo lo hi,
        HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl hx_pos.ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ p * x ^ (p - 1)) hlo_lt_hi hcont_pow hderiv_pow
    have hdiff_eq : hi ^ p - lo ^ p = p * c ^ (p - 1) * (hi - lo) := by
      have hne : hi - lo ≠ 0 := sub_ne_zero.mpr hlo_lt_hi.ne'
      rw [hc_eq]
      field_simp [hne]
    have hsub_eq : hi - lo = τ ^ 2 / 2 := by
      dsimp [lo, hi]
      ring
    have hc_ge : (1 / 2 : ℝ) ^ d ≤ c ^ (p - 1) := by
      have h1 : (1 / 2 : ℝ) ^ (d : ℝ) ≤ (1 / 2 : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_sub_le
      have h2 : (1 / 2 : ℝ) ^ (p - 1) ≤ c ^ (p - 1) :=
        Real.rpow_le_rpow (by norm_num) (by linarith [hc_mem.1]) hp_sub_nonneg
      rw [Real.rpow_natCast] at h1
      exact h1.trans h2
    have hinv_ge : (2 : ℝ) ^ d ≤ r / L := by
      have hτ_inv : (2 : ℝ) ^ d < τ⁻¹ := by
        have hpos_pow : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) d
        have hlt := (inv_lt_inv₀ hpos_pow hτ_pos).mpr hratio
        have hinv_eq : ((1 / 2 : ℝ) ^ d)⁻¹ = (2 : ℝ) ^ d := by
          rw [one_div, inv_pow, inv_inv]
        rwa [hinv_eq] at hlt
      have hτ_inv_eq : τ⁻¹ = r / L := by
        dsimp [τ]
        rw [inv_div]
      linarith
    have hpow_ge : (2 : ℝ) ^ d ≤ (r / L) ^ (d - 3) := by
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h1 : ((2 : ℝ) ^ d) ^ 1 ≤ ((2 : ℝ) ^ d) ^ (d - 3) :=
        pow_le_pow_right₀ h2_ge (by omega)
      have h2 : ((2 : ℝ) ^ d) ^ (d - 3) ≤ (r / L) ^ (d - 3) :=
        pow_le_pow_left₀ (by positivity) hinv_ge (d - 3)
      linarith [pow_one ((2 : ℝ) ^ d)]
    have hprod_ge : (1 : ℝ) ≤ (r / L) ^ (d - 3) * c ^ (p - 1) := by
      have hmul : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
        rw [← mul_pow]
        norm_num
      have hle := mul_le_mul hpow_ge hc_ge (by positivity) (by positivity)
      linarith
    have hquarter_eq :
        semiSphereQuarterBound d r L =
          semiSphereLeadingTerm d L * ((r / L) ^ (d - 3) * c ^ (p - 1)) := by
      rw [semiSphereQuarterBound_def, semiSphereLeadingTerm_eq_unitBallVolume (by omega)]
      change L * r ^ (d - 1) / 4 * unitBallVolume (d - 1) * (hi ^ p - lo ^ p) = _
      rw [hdiff_eq, hsub_eq]
      dsimp [p, τ]
      have hpow_r : r ^ (d - 1) = r ^ (d - 3) * r ^ 2 := by
        have hsplit : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [hsplit, pow_add]
      have hpow_L : L ^ d = L ^ (d - 3) * L ^ 3 := by
        have hsplit : d = (d - 3) + 3 := by omega
        conv_lhs => rw [hsplit, pow_add]
      rw [hpow_r, hpow_L, div_pow, div_pow]
      have hr_ne : r ≠ 0 := hr.ne'
      have hL_ne : L ≠ 0 := hL0.ne'
      have hLpow_ne : L ^ (d - 3) ≠ 0 := pow_ne_zero _ hL_ne
      field_simp [hr_ne, hL_ne, hLpow_ne]
      ring
    rw [hquarter_eq]
    have hlead_nn : 0 ≤ semiSphereLeadingTerm d L := by
      rw [semiSphereLeadingTerm_eq_unitBallVolume (by omega)]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num))
        (unitBallVolume_pos (d - 1)).le) (pow_nonneg hL0.le d)
    calc
      semiSphereLeadingTerm d L = semiSphereLeadingTerm d L * 1 := (mul_one _).symm
      _ ≤ semiSphereLeadingTerm d L * ((r / L) ^ (d - 3) * c ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hprod_ge hlead_nn

end Papers.arxiv_2507_11879
