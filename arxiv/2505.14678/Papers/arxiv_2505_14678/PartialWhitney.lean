module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14678.UniformPliability

import PaperLib.Geometry.SubRiemannian.HorizontalODE
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Lattice.Nat

/-!
# Directional $C^1_H$ Whitney Extension on Sets of Pliable Horizontal Directions

This module formalizes the directional $C^1_H$ Whitney extension theorem of Gareth Speight and
Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in
Carnot Groups* (`arXiv:2505.14678v1`), under standard Lean axioms:

- If `G` is a Carnot group and every horizontal vector in `𝔙 ⊆ 𝔤_1` is pliable, then `G` has the
  $C^1_H$ Whitney extension property on `𝔙` (`hasC1HWhitneyExtensionOn_of_isPliableVector`).

Given a compact set `K ⊆ ℝ` and continuous Whitney data `(γ, X)` on `K` with `X(K) ⊆ 𝔙` and
vanishing Carnot Whitney remainder, the proof decomposes `[min K, max K] \ K` into disjoint maximal
complementary open intervals `(a, b)`, selects dyadic uniform-pliability scales `(η_n, α_n)` on the
compact image `X(K)` via `uniform_pliable_on_compact`, bridges small gaps by rescaled pliable
curves and finitely many large gaps by `exists_c1Horizontal_from_to`, and verifies global Euclidean
$C^1$ regularity and Pansu differentiability across `K` via
`exists_modulus_euclidean_whitney_abs`.

## Main declarations

- `Papers.«arxiv-2505.14678».hasC1HWhitneyExtensionOn_of_isPliableVector`: directional $C^1_H$
  Whitney extension property on any set of pliable horizontal directions.

## Source correspondence

- `main.tex`, Section 1 (lines 203--206) and Section 3
  (lines 885--1013):
  - `\label{t-partialwhitney}`: `hasC1HWhitneyExtensionOn_of_isPliableVector`.
-/

public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_14678

section Helpers

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Constant-velocity horizontal ray through `p` at parameter `t₀`. -/
private noncomputable def rayExt (p : G) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : ℝ) : G :=
  p * CarnotGroup.horizontalEmbed ((t - t₀) • v)

private theorem hasCurvePansuDerivWithinAt_rayExt (p : G) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : ℝ) :
    HasCurvePansuDerivWithinAt (rayExt p t₀ v) v Set.univ t := by
  rw [hasCurvePansuDerivWithinAt_def]
  have hzero : (fun s : ℝ ↦
      dist ((rayExt p t₀ v t)⁻¹ * rayExt p t₀ v s)
        (CarnotGroup.horizontalEmbed ((s - t) • v)) / |s - t|) = fun _ ↦ 0 := by
    ext s
    have hmul : (rayExt p t₀ v t)⁻¹ * rayExt p t₀ v s =
        CarnotGroup.horizontalEmbed ((s - t) • v) := by
      dsimp [rayExt]
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← CarnotGroup.horizontalEmbed_neg,
        ← neg_smul, ← CarnotGroup.horizontalEmbed_add_smul]
      congr 2; ring
    rw [hmul, dist_self, zero_div]
  rw [hzero]
  exact tendsto_const_nhds

/-- Affine parameter `t ↦ (t - a) / (b - a)` from `Icc a b` to `Icc 0 1` for `a < b`. -/
private noncomputable def unitParam {a b : ℝ} (hab : a < b) (t : Icc a b) : Icc (0 : ℝ) 1 :=
  ⟨(t.1 - a) / (b - a),
    ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩⟩

/-- Left-translated and dilated copy of a unit-interval $C^1_H$ curve `β` on `[a, b]`. -/
private noncomputable def bridgeOnGap {a b : ℝ} (hab : a < b)
    (β : C1HorizontalCurve G 0 1) (p : G) : C1HorizontalCurve G a b :=
  have hφ_cont : Continuous (unitParam hab) :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const _) _
  { toContinuousMap :=
      ⟨fun t ↦ p * HomogeneousGroup.dilation (b - a) (β.toContinuousMap (unitParam hab t)),
        continuous_const.mul ((HomogeneousGroup.continuous_dilation (b - a)).comp
          (β.toContinuousMap.continuous.comp hφ_cont))⟩
    deriv := ⟨fun t ↦ β.deriv (unitParam hab t), β.deriv.continuous.comp hφ_cont⟩
    hasPansuDeriv' _ t := by
      have hlen : 0 < b - a := sub_pos.mpr hab
      have hpd := β.hasPansuDeriv' zero_lt_one (unitParam hab t)
      rw [hasCurvePansuDerivWithinAt_def] at hpd ⊢
      let φ : ℝ → ℝ := fun s ↦ (s - a) / (b - a)
      have hφ_maps : MapsTo φ (Icc a b \ {t.1}) (Icc (0 : ℝ) 1 \ {(unitParam hab t).1}) := by
        rintro s ⟨hs, hne⟩
        refine ⟨⟨div_nonneg (sub_nonneg.mpr hs.1) hlen.le,
          (div_le_one hlen).mpr (sub_le_sub_right hs.2 a)⟩, fun heq ↦ hne ?_⟩
        rw [mem_singleton_iff] at heq ⊢
        have := (div_left_inj₀ hlen.ne').mp heq
        linarith
      have hφ_tend : Tendsto φ (𝓝[Icc a b \ {t.1}] t.1)
          (𝓝[Icc (0 : ℝ) 1 \ {(unitParam hab t).1}] (unitParam hab t).1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within φ
          (((continuous_id.sub continuous_const).div_const _).continuousWithinAt.mono sdiff_subset)
          (by filter_upwards [self_mem_nhdsWithin] with s hs using hφ_maps hs)
      refine (hpd.comp hφ_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hcl_s : (⟨max a (min b s),
          ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩⟩ : Icc a b) = ⟨s, hs.1⟩ := by
        ext; dsimp; rw [min_eq_right hs.1.2, max_eq_right hs.1.1]
      have hcl_t : (⟨max a (min b t.1),
          ⟨le_max_left a _, max_le hab.le (min_le_left b t.1)⟩⟩ : Icc a b) = t := by
        ext; dsimp; rw [min_eq_right t.2.2, max_eq_right t.2.1]
      have hφs := (hφ_maps hs).1
      have hcl_φs : (⟨max 0 (min 1 (φ s)),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (φ s))⟩⟩ : Icc (0 : ℝ) 1) =
          unitParam hab ⟨s, hs.1⟩ := by
        ext; dsimp [φ, unitParam]; rw [min_eq_right hφs.2, max_eq_right hφs.1]
      have hcl_φt : (⟨max 0 (min 1 (unitParam hab t).1),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (unitParam hab t).1)⟩⟩ :
            Icc (0 : ℝ) 1) = unitParam hab t := by
        ext; dsimp; rw [min_eq_right (unitParam hab t).2.2, max_eq_right (unitParam hab t).2.1]
      dsimp only [Function.comp_apply, ContinuousMap.coe_mk]
      rw [hcl_s, hcl_t, hcl_φs, hcl_φt]
      have hmul_inv : (p * HomogeneousGroup.dilation (b - a)
            (β.toContinuousMap (unitParam hab t)))⁻¹ *
          (p * HomogeneousGroup.dilation (b - a) (β.toContinuousMap (unitParam hab ⟨s, hs.1⟩))) =
          HomogeneousGroup.dilation (b - a)
            ((β.toContinuousMap (unitParam hab t))⁻¹ *
              β.toContinuousMap (unitParam hab ⟨s, hs.1⟩)) := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← HomogeneousGroup.dilation_inv hlen,
          ← HomogeneousGroup.dilation_mul hlen]
      have hdiff_φ : φ s - (unitParam hab t).1 = (s - t.1) / (b - a) := by
        dsimp [φ, unitParam]; ring
      have hsmul : (b - a) • (((s - t.1) / (b - a)) • β.deriv (unitParam hab t)) =
          (s - t.1) • β.deriv (unitParam hab t) := by
        rw [smul_smul, mul_div_cancel₀ _ hlen.ne']
      rw [hmul_inv, hdiff_φ, abs_div, abs_of_pos hlen]
      conv_rhs => rw [← hsmul, CarnotGroup.horizontalEmbed_smul hlen.le,
        CarnotGroup.dist_dilation hlen.le]
      field_simp [hlen.ne'] }

/-- Uniform homogeneous-norm bound on unit-interval $C^1_H$ curves starting at `1` with bounded
horizontal velocity, proved by induction on coordinate stratum weight. -/
private theorem exists_homNorm_bound_of_deriv_le (R_V : ℝ) :
    ∃ D > 0, ∀ β : C1HorizontalCurve G 0 1,
      β.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 →
      (∀ θ : Icc (0 : ℝ) 1, ‖β.deriv θ‖ ≤ R_V) →
      ∀ θ : Icc (0 : ℝ) 1, CarnotGroup.homNorm (β.toContinuousMap θ) ≤ D := by
  let R' : ℝ := max R_V 0
  have hR'_nn : 0 ≤ R' := le_max_right R_V 0
  have hstage : ∀ m : ℕ, ∃ B ≥ 0, ∀ β : C1HorizontalCurve G 0 1,
      β.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 →
      (∀ θ : Icc (0 : ℝ) 1, ‖β.deriv θ‖ ≤ R') →
      ∀ (i : Fin (HomogeneousGroup.dim G)), CarnotGroup.natWeight (G := G) i ≤ m →
      ∀ θ : Icc (0 : ℝ) 1, |HomogeneousGroup.coords (β.toContinuousMap θ) i| ≤ B := by
    intro m
    induction m with
    | zero =>
        refine ⟨0, le_rfl, fun _ _ _ i hi _ ↦ ?_⟩
        have := CarnotGroup.one_le_natWeight (G := G) i
        omega
    | succ m ih =>
        obtain ⟨B_m, hBm_nn, hBm⟩ := ih
        obtain ⟨C₀, hC₀⟩ := ((isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_m).image
          (CarnotGroup.contDiff_leftTransDiff (G := G)).continuous.norm).isBounded.subset_closedBall
          (0 : ℝ)
        let C_m : ℝ := max C₀ 0
        have hCm_nn : 0 ≤ C_m := le_max_right C₀ 0
        refine ⟨max B_m (C_m * R'), le_max_of_le_left hBm_nn, fun β hβ0 hβd i hi θ ↦ ?_⟩
        rcases Nat.of_le_succ hi with hle | heq
        · exact (hBm β hβ0 hβd i hle θ).trans (le_max_left _ _)
        · let cl : ℝ → Icc (0 : ℝ) 1 := fun s ↦
            ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩⟩
          let u : ℝ → Fin (HomogeneousGroup.dim G) → ℝ :=
            fun s ↦ HomogeneousGroup.coords (β.toContinuousMap (cl s))
          have hcl_eq : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), cl s = ⟨s, hs⟩ := fun {s} hs ↦ by
            ext; dsimp [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
          have hu_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt (fun τ ↦ u τ i)
                (CarnotGroup.leftTransDiff (G := G) (u s) (β.deriv (cl s)) i) (Icc 0 1) s := by
            intro s hs
            have hd := (β.hasPansuDeriv' zero_lt_one ⟨s, hs⟩).hasDerivWithinAt_coords
            rw [hcl_eq hs]
            exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hd
          have hd_bd : ∀ s ∈ Icc (0 : ℝ) 1,
              ‖CarnotGroup.leftTransDiff (G := G) (u s) (β.deriv (cl s)) i‖ ≤ C_m * R' := by
            intro s hs
            let w := CarnotGroup.truncLt (G := G) (m + 1) (u s)
            have hcongr : CarnotGroup.leftTransDiff (G := G) (u s) (β.deriv (cl s)) i =
                CarnotGroup.leftTransDiff (G := G) w (β.deriv (cl s)) i :=
              CarnotGroup.leftTransDiff_congr_of_lt_natWeight (β.deriv (cl s)) i fun j hj ↦ by
                rw [heq] at hj
                simp [w, CarnotGroup.truncLt_apply, hj]
            have hw_mem : w ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_m := by
              rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hBm_nn]
              intro j
              rw [Real.norm_eq_abs]
              dsimp [w]
              split_ifs with hlt
              · have hc : u s j = HomogeneousGroup.coords (β.toContinuousMap ⟨s, hs⟩) j := by
                  dsimp [u]; rw [hcl_eq hs]
                rw [hc]
                exact hBm β hβ0 hβd j (Nat.le_of_lt_succ hlt) ⟨s, hs⟩
              · simpa using hBm_nn
            have hnorm_L : ‖CarnotGroup.leftTransDiff (G := G) w‖ ≤ C_m := by
              have hm := hC₀ ⟨w, hw_mem, rfl⟩
              rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
              exact hm.trans (le_max_left C₀ 0)
            rw [hcongr]
            calc ‖CarnotGroup.leftTransDiff (G := G) w (β.deriv (cl s)) i‖
              _ ≤ ‖CarnotGroup.leftTransDiff (G := G) w (β.deriv (cl s))‖ := norm_le_pi_norm _ i
              _ ≤ ‖CarnotGroup.leftTransDiff (G := G) w‖ * ‖β.deriv (cl s)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ C_m * R' := mul_le_mul hnorm_L (hβd (cl s)) (norm_nonneg _) hCm_nn
          have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            hu_deriv hd_bd (left_mem_Icc.mpr zero_le_one) θ.2
          have hu0 : u 0 i = 0 := by
            dsimp [u]
            rw [hcl_eq ⟨le_rfl, zero_le_one⟩, hβ0, HomogeneousGroup.coords_one]; rfl
          have huθ : u θ.1 i = HomogeneousGroup.coords (β.toContinuousMap θ) i := by
            dsimp [u]; rw [hcl_eq θ.2]
          rw [hu0, huθ, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
            abs_of_nonneg θ.2.1] at hmvt
          exact (hmvt.trans (mul_le_of_le_one_right (mul_nonneg hCm_nn hR'_nn) θ.2.2)).trans
            (le_max_right _ _)
  obtain ⟨B_top, hB_nn, hB_top⟩ := hstage (CarnotGroup.step G)
  have hcont_hn : Continuous
      (fun w : Fin (HomogeneousGroup.dim G) → ℝ ↦
        CarnotGroup.homNorm (HomogeneousGroup.coords.symm w)) := by
    have heq : (fun w ↦ CarnotGroup.homNorm (HomogeneousGroup.coords.symm w)) =
        fun w ↦ dist (HomogeneousGroup.coords.symm w) (1 : G) := by
      ext w; exact (CarnotGroup.dist_one_right _).symm
    rw [heq]
    exact HomogeneousGroup.coords.symm.continuous.dist continuous_const
  obtain ⟨D₀, hD₀⟩ := ((isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_top).image
    hcont_hn).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max D₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1), fun β hβ0 hβd θ ↦ ?_⟩
  have hβd' : ∀ τ : Icc (0 : ℝ) 1, ‖β.deriv τ‖ ≤ R' :=
    fun τ ↦ (hβd τ).trans (le_max_left R_V 0)
  have hc_mem : HomogeneousGroup.coords (β.toContinuousMap θ) ∈
      closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_top := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro i
    rw [Real.norm_eq_abs]
    exact hB_top β hβ0 hβd' i (CarnotGroup.natWeight_le_step (G := G) i) θ
  have hm := hD₀ ⟨HomogeneousGroup.coords (β.toContinuousMap θ), hc_mem, rfl⟩
  simp only [Homeomorph.symm_apply_apply, mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (CarnotGroup.homNorm_nonneg _)] at hm
  exact hm.trans (le_max_left D₀ 1)

/-! ### Complementary Open Intervals of a Compact Subset of `ℝ` -/

private noncomputable def leftEnd (K : Set ℝ) (t : ℝ) : ℝ := sSup (K ∩ Iic t)

private noncomputable def rightEnd (K : Set ℝ) (t : ℝ) : ℝ := sInf (K ∩ Ici t)

private abbrev gapSet (K : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 < p.2 ∧ Disjoint (Ioo p.1 p.2) K}

private theorem leftEnd_rightEnd_mem_gapSet {K : Set ℝ} (hK : IsCompact K)
    {t : ℝ} (ht_range : t ∈ Icc (sInf K) (sSup K)) (ht_not : t ∉ K)
    (hKne : K.Nonempty) :
    (leftEnd K t, rightEnd K t) ∈ gapSet K ∧ t ∈ Ioo (leftEnd K t) (rightEnd K t) := by
  have ha₀_mem : sInf K ∈ K := hK.isClosed.csInf_mem hKne hK.bddBelow
  have hb₀_mem : sSup K ∈ K := hK.isClosed.csSup_mem hKne hK.bddAbove
  have hL_ne : (K ∩ Iic t).Nonempty := ⟨sInf K, ha₀_mem, ht_range.1⟩
  have hR_ne : (K ∩ Ici t).Nonempty := ⟨sSup K, hb₀_mem, ht_range.2⟩
  have hL_mem : leftEnd K t ∈ K ∩ Iic t :=
    (hK.isClosed.inter isClosed_Iic).csSup_mem hL_ne ⟨t, fun _ hx ↦ hx.2⟩
  have hR_mem : rightEnd K t ∈ K ∩ Ici t :=
    (hK.isClosed.inter isClosed_Ici).csInf_mem hR_ne ⟨t, fun _ hx ↦ hx.2⟩
  have hL_lt : leftEnd K t < t := lt_of_le_of_ne hL_mem.2 fun heq ↦ ht_not (heq ▸ hL_mem.1)
  have hR_gt : t < rightEnd K t := lt_of_le_of_ne hR_mem.2 fun heq ↦ ht_not (heq ▸ hR_mem.1)
  refine ⟨⟨hL_mem.1, hR_mem.1, hL_lt.trans hR_gt, Set.disjoint_left.mpr fun z hz hzK ↦ ?_⟩,
    ⟨hL_lt, hR_gt⟩⟩
  rcases le_total z t with hzt | htz
  · exact hz.1.not_ge (le_csSup ⟨t, fun _ hx ↦ hx.2⟩ ⟨hzK, hzt⟩)
  · exact hz.2.not_ge (csInf_le ⟨t, fun _ hx ↦ hx.2⟩ ⟨hzK, htz⟩)

private theorem leftEnd_rightEnd_eq_of_mem_gapSet {K : Set ℝ} {p : ℝ × ℝ}
    (hp : p ∈ gapSet K) {s : ℝ} (hs : s ∈ Ioo p.1 p.2) :
    leftEnd K s = p.1 ∧ rightEnd K s = p.2 := by
  rcases hp with ⟨hp1, hp2, _, hdisj⟩
  constructor
  · refine le_antisymm (csSup_le ⟨p.1, hp1, hs.1.le⟩ fun z hz ↦ ?_)
      (le_csSup ⟨s, fun _ hx ↦ hx.2⟩ ⟨hp1, hs.1.le⟩)
    by_contra hgt
    exact Set.disjoint_left.mp hdisj ⟨lt_of_not_ge hgt, hz.2.trans_lt hs.2⟩ hz.1
  · refine le_antisymm (csInf_le ⟨s, fun _ hx ↦ hx.2⟩ ⟨hp2, hs.2.le⟩)
      (le_csInf ⟨p.2, hp2, hs.2.le⟩ fun z hz ↦ ?_)
    by_contra hlt
    exact Set.disjoint_left.mp hdisj ⟨hs.1.trans_le hz.2, lt_of_not_ge hlt⟩ hz.1

private theorem gapSet_eq_of_inter_nonempty {K : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ gapSet K) (hq : q ∈ gapSet K) {s : ℝ}
    (hsp : s ∈ Ioo p.1 p.2) (hsq : s ∈ Ioo q.1 q.2) : p = q := by
  have hp' := leftEnd_rightEnd_eq_of_mem_gapSet hp hsp
  have hq' := leftEnd_rightEnd_eq_of_mem_gapSet hq hsq
  exact Prod.ext (hp'.1.symm.trans hq'.1) (hp'.2.symm.trans hq'.2)

private theorem gapSet_eq_of_fst_eq {K : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ gapSet K) (hq : q ∈ gapSet K) (hfst : p.1 = q.1) : p = q := by
  have hlt : p.1 < min p.2 q.2 := lt_min hp.2.2.1 (hfst ▸ hq.2.2.1)
  exact gapSet_eq_of_inter_nonempty hp hq (s := (p.1 + min p.2 q.2) / 2)
    ⟨by linarith, by linarith [min_le_left p.2 q.2]⟩
    ⟨by linarith, by linarith [min_le_right p.2 q.2]⟩

private theorem gapSet_eq_of_snd_eq {K : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ gapSet K) (hq : q ∈ gapSet K) (hsnd : p.2 = q.2) : p = q := by
  have hlt : max p.1 q.1 < p.2 := max_lt hp.2.2.1 (hsnd.symm ▸ hq.2.2.1)
  exact gapSet_eq_of_inter_nonempty hp hq (s := (max p.1 q.1 + p.2) / 2)
    ⟨by linarith [le_max_left p.1 q.1], by linarith⟩
    ⟨by linarith [le_max_right p.1 q.1], by linarith⟩

private theorem finite_long_gaps {K : Set ℝ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    {p ∈ gapSet K | r ≤ p.2 - p.1}.Finite := by
  let a₀ := sInf K
  let b₀ := sSup K
  let idx : ℝ × ℝ → ℕ := fun p ↦ ⌊(p.1 - a₀) / r⌋₊
  have hmaps : MapsTo idx {p ∈ gapSet K | r ≤ p.2 - p.1} (Iic ⌊(b₀ - a₀) / r⌋₊) := by
    rintro p ⟨hp, _⟩
    have hp1 : a₀ ≤ p.1 := csInf_le hK.bddBelow hp.1
    have hp2 : p.2 ≤ b₀ := le_csSup hK.bddAbove hp.2.1
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hp.2.2.1]) hr.le)
  have hinj : InjOn idx {p ∈ gapSet K | r ≤ p.2 - p.1} := by
    rintro p ⟨hp, hpr⟩ q ⟨hq, hqr⟩ heq
    by_contra hne
    have hsep : ∀ {u v : ℝ × ℝ}, u ∈ gapSet K → v ∈ gapSet K → u ≠ v → u.1 ≤ v.1 →
        r ≤ u.2 - u.1 → idx u ≠ idx v := by
      intro u v hu hv huv huv1 hur hidx
      have hu2_le : u.2 ≤ v.1 := by
        by_contra hgt
        push Not at hgt
        have hlt : v.1 < min u.2 v.2 := lt_min hgt hv.2.2.1
        exact huv (gapSet_eq_of_inter_nonempty hu hv (s := (v.1 + min u.2 v.2) / 2)
          ⟨by linarith, by linarith [min_le_left u.2 v.2]⟩
          ⟨by linarith, by linarith [min_le_right u.2 v.2]⟩)
      have hu_nn : 0 ≤ (u.1 - a₀) / r :=
        div_nonneg (sub_nonneg.mpr (csInf_le hK.bddBelow hu.1)) hr.le
      have hfl_u : (idx u : ℝ) ≤ (u.1 - a₀) / r := Nat.floor_le hu_nn
      have hfl_v : (v.1 - a₀) / r < (idx v : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hidx] at hfl_v
      have hlt_div : (v.1 - a₀) / r < (u.1 - a₀ + r) / r := by
        rw [add_div, div_self hr.ne']; linarith
      have hlt_sub : v.1 - a₀ < u.1 - a₀ + r := (div_lt_div_iff_of_pos_right hr).mp hlt_div
      linarith
    rcases le_total p.1 q.1 with hpq | hqp
    · exact hsep hp hq hne hpq hpr heq
    · exact hsep hq hp (Ne.symm hne) hqp hqr heq.symm
  exact (Set.finite_Iic _).of_injOn hmaps hinj

/-- Three-term difference-quotient estimate pivoting through a nearby endpoint `p ∈ K`. -/
private theorem pivot_quotient_lt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Ft Fp Fx Xp Xx : E} {t p x ε : ℝ}
    (htx_pos : 0 < |t - x|) (htp_le : |t - p| ≤ |t - x|) (hpx_le : |p - x| ≤ |t - x|)
    (h1 : ‖Ft - Fp - (t - p) • Xp‖ ≤ (ε / 3) * |t - p|)
    (h2 : ‖Fp - Fx - (p - x) • Xx‖ < (ε / 3) * |p - x|)
    (h3 : ‖Xp - Xx‖ < ε / 3) :
    ‖Ft - Fx - (t - x) • Xx‖ / |t - x| < ε := by
  have hsplit : Ft - Fx - (t - x) • Xx =
      (Ft - Fp - (t - p) • Xp) + (Fp - Fx - (p - x) • Xx) + (t - p) • (Xp - Xx) := by
    rw [smul_sub, sub_smul, sub_smul, sub_smul, sub_smul]; abel
  have hε_pos : 0 < ε := by
    have : 0 ≤ ‖Xp - Xx‖ := norm_nonneg _; linarith
  have hterm1 : ‖Ft - Fp - (t - p) • Xp‖ ≤ (ε / 3) * |t - x| :=
    h1.trans (mul_le_mul_of_nonneg_left htp_le (by positivity))
  have hterm2 : ‖Fp - Fx - (p - x) • Xx‖ < (ε / 3) * |t - x| :=
    h2.trans_le (mul_le_mul_of_nonneg_left hpx_le (by positivity))
  have hterm3 : ‖(t - p) • (Xp - Xx)‖ ≤ (ε / 3) * |t - x| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |t - p| * ‖Xp - Xx‖ ≤ |t - p| * (ε / 3) :=
          mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
      _ ≤ |t - x| * (ε / 3) := mul_le_mul_of_nonneg_right htp_le (by positivity)
      _ = (ε / 3) * |t - x| := mul_comm _ _
  have hsum : ‖Ft - Fx - (t - x) • Xx‖ < ε * |t - x| := by
    let u₁ := Ft - Fp - (t - p) • Xp
    let u₂ := Fp - Fx - (p - x) • Xx
    let u₃ := (t - p) • (Xp - Xx)
    rw [hsplit]
    linarith [norm_add_le (u₁ + u₂) u₃, norm_add_le u₁ u₂]
  exact (div_lt_iff₀ htx_pos).mpr hsum

private theorem exists_delta_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} {f' : E} {S : Set ℝ} {x : ℝ}
    (hd : HasDerivWithinAt F f' S x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ S, 0 < |t - x| → |t - x| < δ →
      ‖F t - F x - (t - x) • f'‖ / |t - x| < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto.mp hd) ε hε
  refine ⟨δ, hδ_pos, fun t htS _ hlt ↦ ?_⟩
  have h1 := hδ htS (by rwa [Real.dist_eq])
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)),
    ← div_eq_inv_mul] at h1
  exact h1

end Helpers

/-! ### Main Theorem: Directional $C^1_H$ Whitney Extension -/

/-- **Directional $C^1_H$ Whitney extension theorem**: if `G` is a Carnot group and every vector in
`𝔙 ⊆ 𝔤_1` is pliable, then `G` has the $C^1_H$ Whitney extension property on `𝔙`. -/
theorem hasC1HWhitneyExtensionOn_of_isPliableVector
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {𝔙 : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))}
    (h𝔙 : ∀ V ∈ 𝔙, IsPliableVector (G := G) V) :
    HasC1HWhitneyExtensionOn G 𝔙 := by
  classical
  rw [hasC1HWhitneyExtensionOn_def]
  intro K hK γ hγ X hX hmaps hrem
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨rayExt 1 0 0, fun _ ↦ 0, continuous_const,
      fun t ↦ hasCurvePansuDerivWithinAt_rayExt 1 0 0 t,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  let a₀ : ℝ := sInf K
  let b₀ : ℝ := sSup K
  have ha₀_mem : a₀ ∈ K := hK.isClosed.csInf_mem hKne hK.bddBelow
  have hb₀_mem : b₀ ∈ K := hK.isClosed.csSup_mem hKne hK.bddAbove
  have ha₀_le_b₀ : a₀ ≤ b₀ := csInf_le hK.bddBelow hb₀_mem
  rcases ha₀_le_b₀.eq_or_lt with hab_eq | ha₀_lt_b₀
  · refine ⟨rayExt (γ a₀) a₀ (X a₀), fun _ ↦ X a₀, continuous_const,
      fun t ↦ hasCurvePansuDerivWithinAt_rayExt (γ a₀) a₀ (X a₀) t,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxa : x = a₀ :=
        le_antisymm ((le_csSup hK.bddAbove hx).trans hab_eq.symm.le) (csInf_le hK.bddBelow hx)
      subst hxa; simp [rayExt]
    · have hxa : x = a₀ :=
        le_antisymm ((le_csSup hK.bddAbove hx).trans hab_eq.symm.le) (csInf_le hK.bddBelow hx)
      subst hxa; rfl
  -- Nontrivial compact set `K` with `a₀ = sInf K < sSup K = b₀`
  let ω : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) := X '' K
  have hω_compact : IsCompact ω := hK.image_of_continuousOn hX
  have hω_pliable : ∀ W ∈ ω, IsPliableVector (G := G) W := by
    rintro W ⟨x, hx, rfl⟩; exact h𝔙 (X x) (hmaps hx)
  -- Step 1: Uniform pliability radii `η n` and dyadic Whitney scales `α n`
  have hη_choice : ∀ n : ℕ, ∃ η_n > 0, η_n ≤ 1 / ((n : ℝ) + 2) ∧
      ∀ W ∈ ω, ∀ (z : G) (Z : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
        ‖Z - W‖ < η_n → dist z (CarnotGroup.horizontalEmbed W) < η_n →
        ∃ β : C1HorizontalCurve G 0 1,
          IsCurveFromTo zero_le_one β (1 : G) W z Z ∧
          ∀ θ : Icc (0 : ℝ) 1, ‖β.deriv θ - W‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
      uniform_pliable_on_compact (G := G) hω_compact hω_pliable
        (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨min η₀ (1 / ((n : ℝ) + 2)), lt_min hη₀_pos (by positivity), min_le_right _ _,
      fun W hW z Z hZ hz ↦ hη₀ W hW z Z (hZ.trans_le (min_le_left _ _))
        (hz.trans_le (min_le_left _ _))⟩
  choose η hη_pos hη_le hη_spec using hη_choice
  have hX_uc : UniformContinuousOn X K := hK.uniformContinuousOn_of_continuous hX
  have hr_choice : ∀ n : ℕ, ∃ r_n > 0, r_n ≤ 1 / ((n : ℝ) + 2) ∧
      (∀ x ∈ K, ∀ y ∈ K, |x - y| < r_n → ‖X y - X x‖ < η n) ∧
      ∀ δ ∈ Ioo (0 : ℝ) r_n, whitneyRemainder K γ X δ < ENNReal.ofReal (η n) := by
    intro n
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hX_uc (η n) (hη_pos n)
    have hmem : whitneyRemainder K γ X ⁻¹' Iio (ENNReal.ofReal (η n)) ∈ 𝓝[>] (0 : ℝ) :=
      hrem (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (hη_pos n)))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    let r_n := min δ₁ (min δ₂ (1 / ((n : ℝ) + 2)))
    refine ⟨r_n, lt_min hδ₁_pos (lt_min hδ₂_pos (by positivity)),
      (min_le_right _ _).trans (min_le_right _ _),
      fun x hx y hy hxy ↦ ?_, fun δ hδ ↦ ?_⟩
    · have hd := hδ₁ x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_le (min_le_left _ _))
      rwa [dist_comm, dist_eq_norm] at hd
    · have hlt₂ : δ < δ₂ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact hδ₂ ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hlt₂, hδ.1⟩
  choose r_raw hr_pos hr_le hr_X hr_rem using hr_choice
  let α : ℕ → ℝ := fun n ↦ Nat.rec (r_raw 0 / 2) (fun k prev ↦ min (prev / 2) (r_raw (k + 1) / 2)) n
  have hα_pos : ∀ n, 0 < α n := by
    intro n; induction n with
    | zero => exact half_pos (hr_pos 0)
    | succ k ih => exact lt_min (half_pos ih) (half_pos (hr_pos (k + 1)))
  have hα_lt_r : ∀ n, α n < r_raw n := by
    intro n; cases n with
    | zero => exact half_lt_self (hr_pos 0)
    | succ k => exact (min_le_right _ _).trans_lt (half_lt_self (hr_pos (k + 1)))
  have hα_le_inv : ∀ n : ℕ, α n ≤ 1 / ((n : ℝ) + 2) :=
    fun n ↦ (hα_lt_r n).le.trans (hr_le n)
  have hα_le_zero : ∀ m : ℕ, α m ≤ α 0 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ k ih => exact ((min_le_left _ _).trans (half_le_self (hα_pos k).le)).trans ih
  have hrem_lt : ∀ {n : ℕ} {x y : ℝ}, x ∈ K → y ∈ K → 0 < |x - y| → |x - y| < α n →
      dist (γ y) (γ x * CarnotGroup.horizontalEmbed ((y - x) • X x)) / |x - y| < η n := by
    intro n x y hx hy hpos hlt
    have hw : whitneyRemainder K γ X (α n) < ENNReal.ofReal (η n) :=
      hr_rem n (α n) ⟨hα_pos n, hα_lt_r n⟩
    rw [whitneyRemainder_def] at hw
    have hterm : ENNReal.ofReal
        (dist (γ y) (γ x * CarnotGroup.horizontalEmbed ((y - x) • X x)) / |x - y|) ≤
        ⨆ (τ : ℝ) (_ : τ ∈ K) (t : ℝ) (_ : t ∈ K) (_ : 0 < |τ - t| ∧ |τ - t| < α n),
          ENNReal.ofReal
            (dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t|) := by
      refine le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le ⟨hpos, hlt⟩ le_rfl))
    exact (ENNReal.ofReal_lt_ofReal_iff (hη_pos n)).mp (hterm.trans_lt hw)
  -- Step 2: Construct unit-interval bridge `gapBridge a b` for each pair `(a, b)`
  have hbridge_exists : ∀ a b : ℝ, ∃ β : C1HorizontalCurve G 0 1,
      (a < b → IsCurveFromTo zero_le_one β (1 : G) (X a)
        (HomogeneousGroup.dilation (b - a)⁻¹ ((γ a)⁻¹ * γ b)) (X b)) ∧
      ((a, b) ∈ gapSet K → ∀ m : ℕ, b - a < α m →
        ∀ θ : Icc (0 : ℝ) 1, ‖β.deriv θ - X a‖ < 1 / ((m : ℝ) + 1)) := by
    intro a b
    rcases Classical.em ((a, b) ∈ gapSet K ∧ b - a < α 0) with ⟨hgap, hlt0⟩ | hsmall
    · have hab : a < b := hgap.2.2.1
      have hlen_pos : 0 < b - a := sub_pos.mpr hab
      let S : Set ℕ := {n : ℕ | b - a < α n}
      have hS_ne : S.Nonempty := ⟨0, hlt0⟩
      have hS_bdd : BddAbove S := by
        refine ⟨⌊1 / (b - a)⌋₊, fun n hn ↦ Nat.le_floor ?_⟩
        have h1 : b - a < 1 / ((n : ℝ) + 2) := hn.trans_le (hα_le_inv n)
        have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h2 : ((n : ℝ) + 2) * (b - a) < 1 := by
          have := (lt_div_iff₀ hpos_n).mp h1; linarith
        have h3 : (n : ℝ) + 2 < 1 / (b - a) := (lt_div_iff₀ hlen_pos).mpr h2
        linarith
      let n₀ : ℕ := sSup S
      have hn₀_mem : b - a < α n₀ := Nat.sSup_mem hS_ne hS_bdd
      let z : G := HomogeneousGroup.dilation (b - a)⁻¹ ((γ a)⁻¹ * γ b)
      have habs_ab : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos hlen_pos]
      have hX_ab : ‖X b - X a‖ < η n₀ :=
        hr_X n₀ a hgap.1 b hgap.2.1 (by rw [habs_ab]; exact hn₀_mem.trans (hα_lt_r n₀))
      have hz_ab : dist z (CarnotGroup.horizontalEmbed (X a)) < η n₀ := by
        have h1 : CarnotGroup.horizontalEmbed (X a) =
            HomogeneousGroup.dilation (b - a)⁻¹
              (CarnotGroup.horizontalEmbed ((b - a) • X a)) := by
          rw [← CarnotGroup.horizontalEmbed_smul (inv_pos.mpr hlen_pos).le, smul_smul,
            inv_mul_cancel₀ hlen_pos.ne', one_smul]
        rw [h1, CarnotGroup.dist_dilation (inv_pos.mpr hlen_pos).le, ← div_eq_inv_mul]
        have hd_mul : dist ((γ a)⁻¹ * γ b) (CarnotGroup.horizontalEmbed ((b - a) • X a)) =
            dist (γ b) (γ a * CarnotGroup.horizontalEmbed ((b - a) • X a)) := by
          rw [← CarnotGroup.dist_mul_left (γ a), mul_inv_cancel_left]
        have hrem_ab := hrem_lt hgap.1 hgap.2.1 (by rw [habs_ab]; exact hlen_pos)
          (by rwa [habs_ab])
        rw [habs_ab] at hrem_ab
        rwa [hd_mul]
      obtain ⟨β, hβ_ft, hβ_d⟩ := hη_spec n₀ (X a) ⟨a, hgap.1, rfl⟩ z (X b) hX_ab hz_ab
      refine ⟨β, fun _ ↦ hβ_ft, fun _ m hm θ ↦ (hβ_d θ).trans_le ?_⟩
      have hm_le : (m : ℝ) ≤ n₀ := by exact_mod_cast le_csSup hS_bdd hm
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rcases Classical.em (a < b) with hab | hab
      · obtain ⟨β, hβ_ft⟩ := exists_c1Horizontal_from_to (G := G) zero_lt_one
          (1 : G) (X a) (HomogeneousGroup.dilation (b - a)⁻¹ ((γ a)⁻¹ * γ b)) (X b)
        exact ⟨β, fun _ ↦ hβ_ft,
          fun hgap m hm _ ↦ (hsmall ⟨hgap, hm.trans_le (hα_le_zero m)⟩).elim⟩
      · exact ⟨C1HorizontalCurve.horizontalLineCurve 0 1 0, fun h ↦ (hab h).elim,
          fun hgap _ _ _ ↦ (hab hgap.2.2.1).elim⟩
  choose gapBridge hbridge_ft hbridge_deriv using hbridge_exists
  -- Step 3: Global extension `(Γ, V)` on `ℝ`
  let Γ : ℝ → G := fun t ↦
    if ht_a₀ : t < a₀ then rayExt (γ a₀) a₀ (X a₀) t
    else if ht_b₀ : b₀ < t then rayExt (γ b₀) b₀ (X b₀) t
    else if htK : t ∈ K then γ t
    else
      have hgap := leftEnd_rightEnd_mem_gapSet hK
        ⟨not_lt.mp ht_a₀, not_lt.mp ht_b₀⟩ htK hKne
      (bridgeOnGap hgap.1.2.2.1 (gapBridge (leftEnd K t) (rightEnd K t))
        (γ (leftEnd K t))).toContinuousMap ⟨t, Ioo_subset_Icc_self hgap.2⟩
  let V : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := fun t ↦
    if ht_a₀ : t < a₀ then X a₀
    else if ht_b₀ : b₀ < t then X b₀
    else if htK : t ∈ K then X t
    else
      have hgap := leftEnd_rightEnd_mem_gapSet hK
        ⟨not_lt.mp ht_a₀, not_lt.mp ht_b₀⟩ htK hKne
      (bridgeOnGap hgap.1.2.2.1 (gapBridge (leftEnd K t) (rightEnd K t))
        (γ (leftEnd K t))).deriv ⟨t, Ioo_subset_Icc_self hgap.2⟩
  have hΓ_on_K : EqOn Γ γ K := fun x hx ↦ by
    have h1 : ¬ x < a₀ := not_lt.mpr (csInf_le hK.bddBelow hx)
    have h2 : ¬ b₀ < x := not_lt.mpr (le_csSup hK.bddAbove hx)
    simp [Γ, h1, h2, hx]
  have hV_on_K : EqOn V X K := fun x hx ↦ by
    have h1 : ¬ x < a₀ := not_lt.mpr (csInf_le hK.bddBelow hx)
    have h2 : ¬ b₀ < x := not_lt.mpr (le_csSup hK.bddAbove hx)
    simp [V, h1, h2, hx]
  have hΓ_left : EqOn Γ (rayExt (γ a₀) a₀ (X a₀)) (Iic a₀) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [hΓ_on_K ha₀_mem]; simp [rayExt]
    · simp [Γ, hlt]
  have hV_left : EqOn V (fun _ ↦ X a₀) (Iic a₀) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · exact hV_on_K ha₀_mem
    · simp [V, hlt]
  have hΓ_right : EqOn Γ (rayExt (γ b₀) b₀ (X b₀)) (Ici b₀) := fun t (ht : b₀ ≤ t) ↦ by
    rcases ht.eq_or_lt with rfl | hgt
    · rw [hΓ_on_K hb₀_mem]; simp [rayExt]
    · have h1 : ¬ t < a₀ := not_lt.mpr (ha₀_lt_b₀.le.trans hgt.le)
      simp [Γ, h1, hgt]
  have hV_right : EqOn V (fun _ ↦ X b₀) (Ici b₀) := fun t (ht : b₀ ≤ t) ↦ by
    rcases ht.eq_or_lt with rfl | hgt
    · exact hV_on_K hb₀_mem
    · have h1 : ¬ t < a₀ := not_lt.mpr (ha₀_lt_b₀.le.trans hgt.le)
      simp [V, h1, hgt]
  have hgap_agree : ∀ {a b : ℝ} (hp : (a, b) ∈ gapSet K) (t : Icc a b),
      Γ t.1 = (bridgeOnGap hp.2.2.1 (gapBridge a b) (γ a)).toContinuousMap t ∧
      V t.1 = (bridgeOnGap hp.2.2.1 (gapBridge a b) (γ a)).deriv t := by
    intro a b hp t
    have hab : a < b := hp.2.2.1
    have hlen : 0 < b - a := sub_pos.mpr hab
    have hft := hbridge_ft a b hab
    have hβ0 : (gapBridge a b).toContinuousMap ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 :=
      congrArg Prod.fst hft.1
    have hβd0 : (gapBridge a b).deriv ⟨0, left_mem_Icc.mpr zero_le_one⟩ = X a :=
      congrArg Prod.snd hft.1
    have hβ1 : (gapBridge a b).toContinuousMap ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
        HomogeneousGroup.dilation (b - a)⁻¹ ((γ a)⁻¹ * γ b) :=
      congrArg Prod.fst hft.2
    have hβd1 : (gapBridge a b).deriv ⟨1, right_mem_Icc.mpr zero_le_one⟩ = X b :=
      congrArg Prod.snd hft.2
    rcases t.2.1.eq_or_lt with heq_a | hgt_a
    · have ht_eq : t = ⟨a, left_mem_Icc.mpr hab.le⟩ := Subtype.ext heq_a.symm
      have hup0 : unitParam hab ⟨a, left_mem_Icc.mpr hab.le⟩ =
          ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        ext; simp [unitParam]
      rw [← heq_a, ht_eq, hΓ_on_K hp.1, hV_on_K hp.1]
      dsimp [bridgeOnGap]
      rw [hup0, hβ0, hβd0, HomogeneousGroup.dilation_apply_one, mul_one]
      exact ⟨rfl, rfl⟩
    · rcases t.2.2.eq_or_lt with heq_b | hlt_b
      · have ht_eq : t = ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext heq_b
        have hup1 : unitParam hab ⟨b, right_mem_Icc.mpr hab.le⟩ =
            ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
          ext; dsimp [unitParam]; exact div_self hlen.ne'
        rw [heq_b, ht_eq, hΓ_on_K hp.2.1, hV_on_K hp.2.1]
        dsimp [bridgeOnGap]
        rw [hup1, hβ1, hβd1, HomogeneousGroup.dilation_dilation hlen (inv_pos.mpr hlen),
          mul_inv_cancel₀ hlen.ne', HomogeneousGroup.dilation_one, mul_inv_cancel_left]
        exact ⟨rfl, rfl⟩
      · have htIoo : t.1 ∈ Ioo a b := ⟨hgt_a, hlt_b⟩
        have hnotK : t.1 ∉ K := fun hm ↦ Set.disjoint_left.mp hp.2.2.2 htIoo hm
        have hnot_lt_a₀ : ¬ t.1 < a₀ :=
          not_lt.mpr ((csInf_le hK.bddBelow hp.1).trans hgt_a.le)
        have hnot_gt_b₀ : ¬ b₀ < t.1 :=
          not_lt.mpr (hlt_b.le.trans (le_csSup hK.bddAbove hp.2.1))
        have hLR := leftEnd_rightEnd_eq_of_mem_gapSet hp htIoo
        have hcast : ∀ (L R : ℝ), L = a → R = b → ∀ (hLR_lt : L < R) (ht' : t.1 ∈ Icc L R),
            (bridgeOnGap hLR_lt (gapBridge L R) (γ L)).toContinuousMap ⟨t.1, ht'⟩ =
              (bridgeOnGap hab (gapBridge a b) (γ a)).toContinuousMap t ∧
            (bridgeOnGap hLR_lt (gapBridge L R) (γ L)).deriv ⟨t.1, ht'⟩ =
              (bridgeOnGap hab (gapBridge a b) (γ a)).deriv t := by
          rintro L R hLa hRb _ ht'
          subst L; subst R
          have hsub : (⟨t.1, ht'⟩ : Icc a b) = t := Subtype.ext rfl
          rw [hsub]
          exact ⟨rfl, rfl⟩
        simp only [Γ, V, hnot_lt_a₀, hnot_gt_b₀, hnotK, ↓reduceDIte]
        exact hcast (leftEnd K t.1) (rightEnd K t.1) hLR.1 hLR.2 _ _
  have hgap_pansu : ∀ {a b : ℝ} (hp : (a, b) ∈ gapSet K) (t : ℝ), t ∈ Icc a b →
      HasCurvePansuDerivWithinAt Γ (V t) (Icc a b) t := by
    intro a b hp t ht
    let C := bridgeOnGap hp.2.2.1 (gapBridge a b) (γ a)
    have hpd := C.hasPansuDeriv' hp.2.2.1 ⟨t, ht⟩
    rw [hasCurvePansuDerivWithinAt_def] at hpd ⊢
    rw [(hgap_agree hp ⟨t, ht⟩).2]
    refine hpd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hcl_s : (⟨max a (min b s),
        ⟨le_max_left a _, max_le hp.2.2.1.le (min_le_left b s)⟩⟩ : Icc a b) = ⟨s, hs.1⟩ := by
      ext; dsimp; rw [min_eq_right hs.1.2, max_eq_right hs.1.1]
    have hcl_t : (⟨max a (min b t),
        ⟨le_max_left a _, max_le hp.2.2.1.le (min_le_left b t)⟩⟩ : Icc a b) = ⟨t, ht⟩ := by
      ext; dsimp; rw [min_eq_right ht.2, max_eq_right ht.1]
    rw [hcl_s, hcl_t, ← (hgap_agree hp ⟨s, hs.1⟩).1, ← (hgap_agree hp ⟨t, ht⟩).1]
  -- Step 4: Uniform oscillation of `V` and `Xeuc` on small gaps
  let F : ℝ → EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) := eucCoords ∘ Γ
  let Xeuc : ℝ → EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) :=
    fun t ↦ eucLeftTransDiff (G := G) (F t) (V t)
  have hosc : ∀ {ε : ℝ}, 0 < ε → ∃ r_osc ∈ Ioo (0 : ℝ) (α 0),
      ∀ {a b : ℝ}, (a, b) ∈ gapSet K → b - a < r_osc → ∀ s ∈ Icc a b,
        ‖V s - X a‖ < ε ∧ ‖Xeuc s - Xeuc a‖ < ε ∧ ‖Xeuc s - Xeuc b‖ < ε := by
    intro ε hε
    let e_euc : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) :=
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm.toContinuousLinearMap
    obtain ⟨R₁, hR₁⟩ := (hK.image_of_continuousOn hγ).isBounded.subset_closedBall (1 : G)
    obtain ⟨R₂, hR₂⟩ := (hK.image_of_continuousOn hX.norm).isBounded.subset_closedBall (0 : ℝ)
    let M_γ : ℝ := max R₁ 0
    let M_X : ℝ := max R₂ 0
    obtain ⟨D_br, hD_pos, hD_br⟩ := exists_homNorm_bound_of_deriv_le (G := G) (M_X + 1)
    let R_all : ℝ := M_γ + D_br + 1
    obtain ⟨K_c, _, hLip_c⟩ := CarnotGroup.exists_lipschitzOnWith_coords_closedBall (G := G) R_all
    obtain ⟨M_e₀, hM_e₀⟩ := ((isCompact_closedBall (1 : G) R_all).image
      (continuous_eucCoords (G := G))).isBounded.subset_closedBall 0
    let M_e : ℝ := max M_e₀ 1
    obtain ⟨K_D, hLip_D⟩ := (contDiff_eucLeftTransDiff (G := G)).contDiffOn.exists_lipschitzOnWith
      (by simp) (convex_closedBall 0 M_e) (isCompact_closedBall 0 M_e)
    obtain ⟨C_op₀, hC_op₀⟩ := ((isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G))) M_e).image
      (contDiff_eucLeftTransDiff (G := G)).continuous.norm).isBounded.subset_closedBall (0 : ℝ)
    let C_op : ℝ := max C_op₀ 1
    have hCop_pos : 0 < C_op := lt_of_lt_of_le zero_lt_one (le_max_right C_op₀ 1)
    let m : ℕ := ⌈max (2 / ε) (4 * C_op / ε)⌉₊
    have hm_inv_lt : 1 / ((m : ℝ) + 1) < min (ε / 2) (ε / (4 * C_op)) := by
      have hm1 : max (2 / ε) (4 * C_op / ε) < (m : ℝ) + 1 := by
        linarith [Nat.le_ceil (max (2 / ε) (4 * C_op / ε))]
      refine lt_min ?_ ?_
      · have hlt : 2 / ε < (m : ℝ) + 1 := (le_max_left _ _).trans_lt hm1
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hlt
        linarith
      · have hlt : 4 * C_op / ε < (m : ℝ) + 1 := (le_max_right _ _).trans_lt hm1
        have hmul := (div_lt_iff₀ hε).mp hlt
        exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    let L_tot : ℝ := (K_D : ℝ) * (‖e_euc‖ * (K_c : ℝ) * D_br) * M_X + 1
    have hL_pos : 0 < L_tot := by dsimp [L_tot]; positivity
    let r_osc : ℝ := min (α m / 2) (ε / (4 * L_tot))
    have hr_osc_pos : 0 < r_osc := lt_min (half_pos (hα_pos m)) (by positivity)
    have hr_osc_lt_α0 : r_osc < α 0 :=
      (min_le_left _ _).trans_lt ((half_lt_self (hα_pos m)).trans_le (hα_le_zero m))
    refine ⟨r_osc, ⟨hr_osc_pos, hr_osc_lt_α0⟩, fun {a b} hp hba s hs ↦ ?_⟩
    have hab : a < b := hp.2.2.1
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba_m : b - a < α m := hba.trans_le ((min_le_left _ _).trans (half_le_self (hα_pos m).le))
    have hba_1 : b - a < 1 := (hba.trans hr_osc_lt_α0).trans_le
      ((hα_le_inv 0).trans (by norm_num))
    have hXa_le : ‖X a‖ ≤ M_X := by
      have hm_x := hR₂ ⟨a, hp.1, rfl⟩
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm_x
      exact hm_x.trans (le_max_left R₂ 0)
    have hγa_le : CarnotGroup.homNorm (γ a) ≤ M_γ := by
      have hm_g := hR₁ ⟨a, hp.1, rfl⟩
      rw [mem_closedBall, CarnotGroup.dist_one_right] at hm_g
      exact hm_g.trans (le_max_left R₁ 0)
    have hβ_hn : ∀ θ : Icc (0 : ℝ) 1,
        CarnotGroup.homNorm ((gapBridge a b).toContinuousMap θ) ≤ D_br := by
      refine hD_br (gapBridge a b) (congrArg Prod.fst (hbridge_ft a b hab).1) fun θ ↦ ?_
      have hd0 := hbridge_deriv a b hp 0 (hba.trans hr_osc_lt_α0) θ
      have hle : ‖(gapBridge a b).deriv θ‖ ≤ ‖X a‖ + ‖(gapBridge a b).deriv θ - X a‖ := by
        simpa using norm_add_le (X a) ((gapBridge a b).deriv θ - X a)
      linarith
    have hXeuc_near_a : ∀ u ∈ Icc a b, ‖V u - X a‖ < min (ε / 2) (ε / (4 * C_op)) ∧
        ‖Xeuc u - Xeuc a‖ < ε / 2 := by
      intro u hu
      obtain ⟨hΓu, hVu⟩ := hgap_agree hp ⟨u, hu⟩
      have hVu_bd : ‖V u - X a‖ < min (ε / 2) (ε / (4 * C_op)) := by
        rw [hVu]
        exact (hbridge_deriv a b hp m hba_m (unitParam hab ⟨u, hu⟩)).trans hm_inv_lt
      have hdist_Γu : dist (Γ u) (γ a) ≤ D_br * (b - a) := by
        rw [hΓu]
        dsimp [bridgeOnGap]
        rw [← mul_one (γ a), mul_assoc, one_mul, CarnotGroup.dist_mul_left,
          CarnotGroup.dist_one_right, CarnotGroup.homNorm_dilation hba_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hβ_hn _) hba_pos.le
      have hΓa_eq : Γ a = γ a := hΓ_on_K hp.1
      have hVa_eq : V a = X a := hV_on_K hp.1
      have hΓu_ball : Γ u ∈ closedBall (1 : G) R_all := by
        rw [mem_closedBall, CarnotGroup.dist_one_right]
        have htri : dist (Γ u) 1 ≤ dist (Γ u) (γ a) + dist (γ a) 1 := dist_triangle _ _ _
        rw [CarnotGroup.dist_one_right, CarnotGroup.dist_one_right] at htri
        have hdb1 : D_br * (b - a) ≤ D_br := mul_le_of_le_one_right hD_pos.le hba_1.le
        dsimp [R_all]; linarith
      have hγa_ball : γ a ∈ closedBall (1 : G) R_all := by
        rw [mem_closedBall, CarnotGroup.dist_one_right]
        dsimp [R_all]; linarith
      have hFu_Me : F u ∈ closedBall 0 M_e :=
        closedBall_subset_closedBall (le_max_left M_e₀ 1) (hM_e₀ ⟨Γ u, hΓu_ball, rfl⟩)
      have hFa_Me : F a ∈ closedBall 0 M_e :=
        closedBall_subset_closedBall (le_max_left M_e₀ 1)
          (hM_e₀ ⟨Γ a, hΓa_eq ▸ hγa_ball, rfl⟩)
      have hFu_Fa : ‖F u - F a‖ ≤ ‖e_euc‖ * (K_c : ℝ) * D_br * (b - a) := by
        have h1 : F u - F a = e_euc (HomogeneousGroup.coords (Γ u) -
            HomogeneousGroup.coords (γ a)) := by
          ext i; simp [F, hΓa_eq, e_euc, eucCoords_apply]
        have hlip := hLip_c.dist_le_mul (Γ u) hΓu_ball (γ a) hγa_ball
        rw [dist_eq_norm] at hlip
        rw [h1]
        calc ‖e_euc (HomogeneousGroup.coords (Γ u) - HomogeneousGroup.coords (γ a))‖
          _ ≤ ‖e_euc‖ * ‖HomogeneousGroup.coords (Γ u) - HomogeneousGroup.coords (γ a)‖ :=
              e_euc.le_opNorm _
          _ ≤ ‖e_euc‖ * ((K_c : ℝ) * (D_br * (b - a))) :=
              mul_le_mul_of_nonneg_left
                (hlip.trans (mul_le_mul_of_nonneg_left hdist_Γu K_c.coe_nonneg)) (norm_nonneg _)
          _ = ‖e_euc‖ * (K_c : ℝ) * D_br * (b - a) := by ring
      have hCop_u : ‖eucLeftTransDiff (G := G) (F u)‖ ≤ C_op := by
        have hm_op := hC_op₀ ⟨F u, hFu_Me, rfl⟩
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm_op
        exact hm_op.trans (le_max_left C_op₀ 1)
      have hsplit : Xeuc u - Xeuc a =
          eucLeftTransDiff (G := G) (F u) (V u - X a) +
            (eucLeftTransDiff (G := G) (F u) - eucLeftTransDiff (G := G) (F a)) (X a) := by
        dsimp [Xeuc]; rw [hVa_eq, map_sub, sub_apply]; abel
      have ht1 : ‖eucLeftTransDiff (G := G) (F u) (V u - X a)‖ < ε / 4 := by
        calc ‖eucLeftTransDiff (G := G) (F u) (V u - X a)‖
          _ ≤ ‖eucLeftTransDiff (G := G) (F u)‖ * ‖V u - X a‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C_op * ‖V u - X a‖ := mul_le_mul_of_nonneg_right hCop_u (norm_nonneg _)
          _ < C_op * (ε / (4 * C_op)) :=
              mul_lt_mul_of_pos_left (hVu_bd.trans_le (min_le_right _ _)) hCop_pos
          _ = ε / 4 := by field_simp [hCop_pos.ne']
      have ht2 : ‖(eucLeftTransDiff (G := G) (F u) - eucLeftTransDiff (G := G) (F a)) (X a)‖ <
          ε / 4 := by
        have hd := hLip_D.dist_le_mul (F u) hFu_Me (F a) hFa_Me
        rw [dist_eq_norm, dist_eq_norm] at hd
        have hba_lt : b - a < ε / (4 * L_tot) := hba.trans_le (min_le_right _ _)
        calc ‖(eucLeftTransDiff (G := G) (F u) - eucLeftTransDiff (G := G) (F a)) (X a)‖
          _ ≤ ‖eucLeftTransDiff (G := G) (F u) - eucLeftTransDiff (G := G) (F a)‖ * ‖X a‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((K_D : ℝ) * (‖e_euc‖ * (K_c : ℝ) * D_br * (b - a))) * M_X :=
              mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hFu_Fa K_D.coe_nonneg)) hXa_le
                (norm_nonneg _) (by positivity)
          _ ≤ L_tot * (b - a) := by dsimp [L_tot]; linarith
          _ < L_tot * (ε / (4 * L_tot)) := mul_lt_mul_of_pos_left hba_lt hL_pos
          _ = ε / 4 := by field_simp [hL_pos.ne']
      refine ⟨hVu_bd, ?_⟩
      rw [hsplit]
      linarith [norm_add_le (eucLeftTransDiff (G := G) (F u) (V u - X a))
        ((eucLeftTransDiff (G := G) (F u) - eucLeftTransDiff (G := G) (F a)) (X a))]
    obtain ⟨hVs_lt, hXeucs_lt⟩ := hXeuc_near_a s hs
    have hXeucb_lt := (hXeuc_near_a b ⟨hab.le, le_rfl⟩).2
    refine ⟨(hVs_lt.trans_le (min_le_left _ _)).trans (half_lt_self hε),
      hXeucs_lt.trans (half_lt_self hε), ?_⟩
    have htri : ‖Xeuc s - Xeuc b‖ ≤ ‖Xeuc s - Xeuc a‖ + ‖Xeuc b - Xeuc a‖ := by
      have : Xeuc s - Xeuc b = (Xeuc s - Xeuc a) - (Xeuc b - Xeuc a) := by abel
      rw [this]; exact norm_sub_le _ _
    linarith
  -- Helper excluding finitely many gaps of length `≥ r` not containing `x`
  have hbad_nhds : ∀ (x : ℝ) {r : ℝ}, 0 < r → ∃ δ_bad > 0,
      ∀ {t a b : ℝ}, |t - x| < δ_bad → (a, b) ∈ gapSet K → t ∈ Ioo a b →
        x ∉ Icc a b → b - a < r := by
    intro x r hr
    let Bad := {p ∈ gapSet K | r ≤ p.2 - p.1 ∧ x ∉ Icc p.1 p.2}
    have hBad_fin : Set.Finite Bad :=
      (finite_long_gaps hK hr).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
    have hmem : (⋂ p ∈ Bad, (Icc p.1 p.2)ᶜ) ∈ 𝓝 x :=
      (Filter.biInter_mem hBad_fin).mpr fun p hp ↦ isClosed_Icc.isOpen_compl.mem_nhds hp.2.2
    obtain ⟨δ_bad, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ_bad, hδ_pos, fun {t a b} ht hp htIoo hx_not ↦ ?_⟩
    by_contra hge
    have hp_bad : (a, b) ∈ Bad := ⟨hp, not_lt.mp hge, hx_not⟩
    have ht_in := mem_iInter₂.mp (hδ (by rwa [mem_ball, Real.dist_eq])) (a, b) hp_bad
    exact ht_in (Ioo_subset_Icc_self htIoo)
  -- Step 5: Global continuity of `V`
  have hV_cont : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt_a₀ : x < a₀
    · exact (continuousAt_const (y := X a₀)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Iio a₀, Iio_mem_nhds hlt_a₀, fun t ht ↦ hV_left (le_of_lt ht)⟩)
    by_cases hgt_b₀ : b₀ < x
    · exact (continuousAt_const (y := X b₀)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi b₀, Ioi_mem_nhds hgt_b₀, fun t (ht : b₀ < t) ↦ hV_right ht.le⟩)
    by_cases hxK : x ∈ K
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r_osc, ⟨hr_osc_pos, _⟩, hosc_bd⟩ := hosc (half_pos hε)
      obtain ⟨δ_X, hδX_pos, hδX⟩ :=
        Metric.continuousWithinAt_iff.mp (hX.continuousWithinAt hxK) (ε / 2) (half_pos hε)
      let r := min r_osc (δ_X / 2)
      obtain ⟨δ_bad, hδbad_pos, hbad⟩ := hbad_nhds x (lt_min hr_osc_pos (half_pos hδX_pos))
      have hR_gap : ∃ δ_R > 0, ∀ {t b : ℝ}, (x, b) ∈ gapSet K → t ∈ Icc x b →
          |t - x| < δ_R → ‖V t - V x‖ < ε := by
        rcases Classical.em (∃ b, (x, b) ∈ gapSet K) with ⟨b₁, hb₁⟩ | hex
        · let C := bridgeOnGap hb₁.2.2.1 (gapBridge x b₁) (γ x)
          have hcw' : ContinuousWithinAt (fun t ↦ C.deriv ⟨max x (min b₁ t),
              ⟨le_max_left x _, max_le hb₁.2.2.1.le (min_le_left b₁ t)⟩⟩) (Icc x b₁) x :=
            (C.deriv.continuous.comp
              (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
                _)).continuousWithinAt
          obtain ⟨δ_R, hδR_pos, hδR⟩ := Metric.continuousWithinAt_iff.mp hcw' ε hε
          refine ⟨δ_R, hδR_pos, fun {t b} hxb ht hdist ↦ ?_⟩
          have hbeq : b = b₁ := congrArg Prod.snd (gapSet_eq_of_fst_eq hxb hb₁ rfl)
          subst hbeq
          have hd := hδR ht (by rwa [Real.dist_eq])
          have hcl_t : (⟨max x (min b t),
              ⟨le_max_left x _, max_le hb₁.2.2.1.le (min_le_left b t)⟩⟩ : Icc x b) = ⟨t, ht⟩ := by
            ext; dsimp; rw [min_eq_right ht.2, max_eq_right ht.1]
          have hcl_x : (⟨max x (min b x),
              ⟨le_max_left x _, max_le hb₁.2.2.1.le (min_le_left b x)⟩⟩ : Icc x b) =
              ⟨x, left_mem_Icc.mpr hb₁.2.2.1.le⟩ := by
            ext; dsimp; rw [min_eq_right hb₁.2.2.1.le, max_self]
          rw [hcl_t, hcl_x, ← (hgap_agree hb₁ ⟨t, ht⟩).2,
            ← (hgap_agree hb₁ ⟨x, left_mem_Icc.mpr hb₁.2.2.1.le⟩).2, dist_eq_norm] at hd
          exact hd
        · exact ⟨1, zero_lt_one, fun {t b} hxb _ _ ↦ (hex ⟨b, hxb⟩).elim⟩
      have hL_gap : ∃ δ_L > 0, ∀ {t a : ℝ}, (a, x) ∈ gapSet K → t ∈ Icc a x →
          |t - x| < δ_L → ‖V t - V x‖ < ε := by
        rcases Classical.em (∃ a, (a, x) ∈ gapSet K) with ⟨a₁, ha₁⟩ | hex
        · let C := bridgeOnGap ha₁.2.2.1 (gapBridge a₁ x) (γ a₁)
          have hcw' : ContinuousWithinAt (fun t ↦ C.deriv ⟨max a₁ (min x t),
              ⟨le_max_left a₁ _, max_le ha₁.2.2.1.le (min_le_left x t)⟩⟩) (Icc a₁ x) x :=
            (C.deriv.continuous.comp
              (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
                _)).continuousWithinAt
          obtain ⟨δ_L, hδL_pos, hδL⟩ := Metric.continuousWithinAt_iff.mp hcw' ε hε
          refine ⟨δ_L, hδL_pos, fun {t a} hax ht hdist ↦ ?_⟩
          have haeq : a = a₁ := congrArg Prod.fst (gapSet_eq_of_snd_eq hax ha₁ rfl)
          subst haeq
          have hd := hδL ht (by rwa [Real.dist_eq])
          have hcl_t : (⟨max a (min x t),
              ⟨le_max_left a _, max_le ha₁.2.2.1.le (min_le_left x t)⟩⟩ : Icc a x) = ⟨t, ht⟩ := by
            ext; dsimp; rw [min_eq_right ht.2, max_eq_right ht.1]
          have hcl_x : (⟨max a (min x x),
              ⟨le_max_left a _, max_le ha₁.2.2.1.le (min_le_left x x)⟩⟩ : Icc a x) =
              ⟨x, right_mem_Icc.mpr ha₁.2.2.1.le⟩ := by
            ext; dsimp; rw [min_self, max_eq_right ha₁.2.2.1.le]
          rw [hcl_t, hcl_x, ← (hgap_agree ha₁ ⟨t, ht⟩).2,
            ← (hgap_agree ha₁ ⟨x, right_mem_Icc.mpr ha₁.2.2.1.le⟩).2, dist_eq_norm] at hd
          exact hd
        · exact ⟨1, zero_lt_one, fun {t a} hax _ _ ↦ (hex ⟨a, hax⟩).elim⟩
      obtain ⟨δ_R, hδR_pos, hδR⟩ := hR_gap
      obtain ⟨δ_L, hδL_pos, hδL⟩ := hL_gap
      let δ_a : ℝ := if a₀ < x then x - a₀ else 1
      let δ_b : ℝ := if x < b₀ then b₀ - x else 1
      have hδa_pos : 0 < δ_a := by dsimp [δ_a]; split_ifs with h <;> linarith
      have hδb_pos : 0 < δ_b := by dsimp [δ_b]; split_ifs with h <;> linarith
      let δ := min (δ_X / 2) (min δ_bad (min δ_R (min δ_L (min δ_a δ_b))))
      have hδ_pos : 0 < δ := lt_min (half_pos hδX_pos)
        (lt_min hδbad_pos (lt_min hδR_pos (lt_min hδL_pos (lt_min hδa_pos hδb_pos))))
      refine ⟨δ, hδ_pos, fun {t} hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist
      rw [dist_eq_norm]
      by_cases ht_lt_a₀ : t < a₀
      · have hxa₀ : x = a₀ := by
          by_contra hne
          have hgt : a₀ < x := lt_of_le_of_ne (not_lt.mp hlt_a₀) (Ne.symm hne)
          have hlt_δa : |t - x| < x - a₀ := by
            have h1 : |t - x| < δ_a := hdist.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
            simp only [δ_a, hgt, ↓reduceIte] at h1
            exact h1
          linarith [(abs_lt.mp hlt_δa).1]
        rw [hxa₀, hV_left ht_lt_a₀.le, hV_on_K ha₀_mem, sub_self, norm_zero]
        exact hε
      by_cases ht_gt_b₀ : b₀ < t
      · have hxb₀ : x = b₀ := by
          by_contra hne
          have hlt : x < b₀ := lt_of_le_of_ne (not_lt.mp hgt_b₀) hne
          have hlt_δb : |t - x| < b₀ - x := by
            have h1 : |t - x| < δ_b := hdist.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
            simp only [δ_b, hlt, ↓reduceIte] at h1
            exact h1
          linarith [(abs_lt.mp hlt_δb).2]
        rw [hxb₀, hV_right ht_gt_b₀.le, hV_on_K hb₀_mem, sub_self, norm_zero]
        exact hε
      by_cases htK : t ∈ K
      · rw [hV_on_K htK, hV_on_K hxK]
        have hd := hδX htK (by
          rw [Real.dist_eq]
          exact hdist.trans_le ((min_le_left _ _).trans (half_le_self hδX_pos.le)))
        rw [dist_eq_norm] at hd
        exact hd.trans (half_lt_self hε)
      · obtain ⟨hp, htIoo⟩ := leftEnd_rightEnd_mem_gapSet hK
          ⟨not_lt.mp ht_lt_a₀, not_lt.mp ht_gt_b₀⟩ htK hKne
        let a := leftEnd K t
        let b := rightEnd K t
        by_cases hx_in : x ∈ Icc a b
        · rcases hx_in.1.eq_or_lt with rfl | hxa
          · exact hδR hp (Ioo_subset_Icc_self htIoo) (hdist.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          · rcases hx_in.2.eq_or_lt with rfl | hxb
            · exact hδL hp (Ioo_subset_Icc_self htIoo) (hdist.trans_le
                ((min_le_right _ _).trans ((min_le_right _ _).trans
                  ((min_le_right _ _).trans (min_le_left _ _)))))
            · exact (Set.disjoint_left.mp hp.2.2.2 ⟨hxa, hxb⟩ hxK).elim
        · have hba_r : b - a < r := hbad (hdist.trans_le
            ((min_le_right _ _).trans (min_le_left _ _))) hp htIoo hx_in
          have hVt_Xa : ‖V t - X a‖ < ε / 2 :=
            (hosc_bd hp (hba_r.trans_le (min_le_left _ _)) t (Ioo_subset_Icc_self htIoo)).1
          have hax_lt : |a - x| < δ_X := by
            have hat : |a - t| < b - a := by
              rw [abs_of_neg (sub_neg.mpr htIoo.1)]; linarith [htIoo.2]
            have htx : |t - x| < δ_X / 2 := hdist.trans_le (min_le_left _ _)
            have hba_2 : b - a < δ_X / 2 := hba_r.trans_le (min_le_right _ _)
            calc |a - x| ≤ |a - t| + |t - x| := abs_sub_le a t x
              _ < δ_X := by linarith
          have hXa_Xx : ‖X a - X x‖ < ε / 2 := by
            have hd := hδX hp.1 (by rwa [Real.dist_eq])
            rwa [dist_eq_norm] at hd
          rw [hV_on_K hxK]
          have htri : ‖V t - X x‖ ≤ ‖V t - X a‖ + ‖X a - X x‖ := by
            rw [← sub_add_sub_cancel (V t) (X a) (X x)]
            exact norm_add_le _ _
          linarith
    · -- `x ∈ Icc a₀ b₀ \ K`
      obtain ⟨hp, hxIoo⟩ := leftEnd_rightEnd_mem_gapSet hK
        ⟨not_lt.mp hlt_a₀, not_lt.mp hgt_b₀⟩ hxK hKne
      let C := bridgeOnGap hp.2.2.1 (gapBridge (leftEnd K x) (rightEnd K x)) (γ (leftEnd K x))
      let cl : ℝ → Icc (leftEnd K x) (rightEnd K x) := fun s ↦
        ⟨max (leftEnd K x) (min (rightEnd K x) s),
          ⟨le_max_left _ _, max_le hp.2.2.1.le (min_le_left _ s)⟩⟩
      have hcont_cl : Continuous (fun s ↦ C.deriv (cl s)) :=
        C.deriv.continuous.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
      refine (hcont_cl.continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hxIoo.1 hxIoo.2] with s hs
      have hcl_s : cl s = ⟨s, hs⟩ := by
        ext; dsimp [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
      change V s = C.deriv (cl s)
      rw [hcl_s]
      exact (hgap_agree hp ⟨s, hs⟩).2
  -- Step 6: Global Euclidean derivative `HasDerivAt F (Xeuc x) x`
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (Xeuc x) x := by
    intro x
    by_cases hlt_a₀ : x < a₀
    · have hray_d : HasDerivAt (eucCoords ∘ rayExt (γ a₀) a₀ (X a₀))
          (eucLeftTransDiff (G := G) (eucCoords (rayExt (γ a₀) a₀ (X a₀) x)) (X a₀)) x :=
        hasDerivWithinAt_univ.mp
          (hasDerivWithinAt_eucCoords (hasCurvePansuDerivWithinAt_rayExt (γ a₀) a₀ (X a₀) x))
      have heq_X : eucLeftTransDiff (G := G) (eucCoords (rayExt (γ a₀) a₀ (X a₀) x)) (X a₀) =
          Xeuc x := by
        dsimp [Xeuc, F]; rw [hΓ_left hlt_a₀.le, hV_left hlt_a₀.le]
      rw [← heq_X]
      refine hray_d.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt_a₀] with t ht
      exact congrArg eucCoords (hΓ_left (le_of_lt ht))
    by_cases hgt_b₀ : b₀ < x
    · have hray_d : HasDerivAt (eucCoords ∘ rayExt (γ b₀) b₀ (X b₀))
          (eucLeftTransDiff (G := G) (eucCoords (rayExt (γ b₀) b₀ (X b₀) x)) (X b₀)) x :=
        hasDerivWithinAt_univ.mp
          (hasDerivWithinAt_eucCoords (hasCurvePansuDerivWithinAt_rayExt (γ b₀) b₀ (X b₀) x))
      have heq_X : eucLeftTransDiff (G := G) (eucCoords (rayExt (γ b₀) b₀ (X b₀) x)) (X b₀) =
          Xeuc x := by
        dsimp [Xeuc, F]; rw [hΓ_right hgt_b₀.le, hV_right hgt_b₀.le]
      rw [← heq_X]
      refine hray_d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt_b₀] with t (ht : b₀ < t)
      exact congrArg eucCoords (hΓ_right ht.le)
    by_cases hxK : x ∈ K
    · rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
      intro ε hε
      -- 6a. Euclidean Whitney modulus on `K`
      obtain ⟨α_mod, hα_mod, hwhit⟩ := exists_modulus_euclidean_whitney_abs hK hγ hX
      rw [isModulusOfContinuity_def] at hα_mod
      obtain ⟨δ_m, hδm_pos, hδm⟩ :=
        Metric.continuousWithinAt_iff.mp hα_mod.2.2.1 (ε / 3) (by positivity)
      let ε_w : ℝ := min (1 / 2) (δ_m / 2)
      have hεw_pos : 0 < ε_w := lt_min (by positivity) (half_pos hδm_pos)
      have hα_εw : α_mod ε_w < ε / 3 := by
        have hd := hδm (mem_Ici.mpr hεw_pos.le) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hεw_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδm_pos))
        rw [hα_mod.2.2.2, Real.dist_eq, sub_zero, abs_of_nonneg (hα_mod.1 _ hεw_pos.le)] at hd
        exact hd
      have hmem_w : whitneyRemainder K γ X ⁻¹' Iio (ENNReal.ofReal ε_w) ∈ 𝓝[>] (0 : ℝ) :=
        hrem (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hεw_pos))
      obtain ⟨δ_rem, hδrem_pos, hδrem⟩ := Metric.mem_nhdsWithin_iff.mp hmem_w
      let δ_w : ℝ := min (ε_w / 2) (δ_rem / 2)
      have hδw_pos : 0 < δ_w := lt_min (half_pos hεw_pos) (half_pos hδrem_pos)
      have hK_quot : ∀ {y : ℝ}, y ∈ K → 0 < |y - x| → |y - x| < δ_w →
          ‖F y - F x - (y - x) • Xeuc x‖ < (ε / 3) * |y - x| := by
        intro y hy hpos hlt_w
        have hw_lt : whitneyRemainder K γ X δ_w < ENNReal.ofReal ε_w :=
          hδrem ⟨by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδw_pos]
            exact (min_le_right _ _).trans_lt (half_lt_self hδrem_pos), hδw_pos⟩
        rw [whitneyRemainder_def] at hw_lt
        have hxy_pos : 0 < |x - y| := by rwa [abs_sub_comm]
        have hxy_lt : |x - y| < δ_w := by rwa [abs_sub_comm]
        have hterm : ENNReal.ofReal
            (dist (γ y) (γ x * CarnotGroup.horizontalEmbed ((y - x) • X x)) / |x - y|) ≤
            ⨆ (τ : ℝ) (_ : τ ∈ K) (t : ℝ) (_ : t ∈ K) (_ : 0 < |τ - t| ∧ |τ - t| < δ_w),
              ENNReal.ofReal
                (dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t|) :=
          le_iSup₂_of_le x hxK (le_iSup₂_of_le y hy (le_iSup_of_le ⟨hxy_pos, hxy_lt⟩ le_rfl))
        have hdist_γ : dist (γ y) (γ x * CarnotGroup.horizontalEmbed ((y - x) • X x)) / |y - x| <
            ε_w := by
          rw [abs_sub_comm]
          exact (ENNReal.ofReal_lt_ofReal_iff hεw_pos).mp (hterm.trans_lt hw_lt)
        have hlt_εw : |y - x| < ε_w :=
          hlt_w.trans_le ((min_le_left _ _).trans (half_le_self hεw_pos.le))
        have hq := (hwhit ⟨hεw_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
          hxK hy hpos hlt_εw hdist_γ).trans hα_εw
        dsimp [F, Xeuc]
        rw [hΓ_on_K hy, hΓ_on_K hxK, hV_on_K hxK]
        exact (div_lt_iff₀ hpos).mp hq
      -- 6b. Continuity of `Xeuc` along `K` at `x`
      have hXeucK_cont : ContinuousOn
          (fun y ↦ eucLeftTransDiff (G := G) (eucCoords (γ y)) (X y)) K :=
        (((contDiff_eucLeftTransDiff (G := G)).continuous.comp
          (continuous_eucCoords (G := G))).continuousOn.comp hγ (mapsTo_univ _ _)).clm_apply hX
      obtain ⟨δ_Xeuc, hδXeuc_pos, hδXeuc⟩ :=
        Metric.continuousWithinAt_iff.mp (hXeucK_cont.continuousWithinAt hxK)
          (ε / 3) (by positivity)
      have hXeuc_on_K_close : ∀ {y : ℝ}, y ∈ K → |y - x| < δ_Xeuc →
          ‖Xeuc y - Xeuc x‖ < ε / 3 := by
        intro y hy hlt
        have hd := hδXeuc hy (by rwa [Real.dist_eq])
        dsimp [Xeuc, F]
        rw [hΓ_on_K hy, hV_on_K hy, hΓ_on_K hxK, hV_on_K hxK, ← dist_eq_norm]
        exact hd
      -- 6c. Small-gap oscillation + MVT on `[a, b]`
      obtain ⟨r_osc, ⟨hr_osc_pos, _⟩, hosc_bd⟩ := hosc (ε := ε / 3) (by positivity)
      obtain ⟨δ_bad, hδbad_pos, hbad⟩ := hbad_nhds x hr_osc_pos
      have hmvt_gap : ∀ {a b t : ℝ}, (a, b) ∈ gapSet K → b - a < r_osc → t ∈ Ioo a b →
          ‖F t - F a - (t - a) • Xeuc a‖ ≤ (ε / 3) * |t - a| ∧
          ‖F t - F b - (t - b) • Xeuc b‖ ≤ (ε / 3) * |t - b| := by
        intro a b t hp hba ht
        have hf_d : ∀ (p : ℝ), ∀ s ∈ Icc a b,
            HasDerivWithinAt (fun τ ↦ F τ - τ • Xeuc p) (Xeuc s - Xeuc p) (Icc a b) s := by
          intro p s hs
          have hdF : HasDerivWithinAt F (Xeuc s) (Icc a b) s :=
            hasDerivWithinAt_eucCoords (hgap_pansu hp s hs)
          have hdL : HasDerivWithinAt (fun τ : ℝ ↦ τ • Xeuc p) (Xeuc p) (Icc a b) s := by
            simpa [one_smul] using (hasDerivWithinAt_id s (Icc a b)).smul_const (Xeuc p)
          exact hdF.sub hdL
        constructor
        · have hm := (convex_Icc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s (hs : s ∈ Icc a t) ↦ (hf_d a s ⟨hs.1, hs.2.trans ht.2.le⟩).mono
              (Icc_subset_Icc_right ht.2.le))
            (fun s (hs : s ∈ Icc a t) ↦ (hosc_bd hp hba s ⟨hs.1, hs.2.trans ht.2.le⟩).2.1.le)
            (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le)
          have heq : (F t - t • Xeuc a) - (F a - a • Xeuc a) = F t - F a - (t - a) • Xeuc a := by
            rw [sub_smul]; abel
          rwa [heq, Real.norm_eq_abs] at hm
        · have hm := (convex_Icc t b).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s (hs : s ∈ Icc t b) ↦ (hf_d b s ⟨ht.1.le.trans hs.1, hs.2⟩).mono
              (Icc_subset_Icc_left ht.1.le))
            (fun s (hs : s ∈ Icc t b) ↦ (hosc_bd hp hba s ⟨ht.1.le.trans hs.1, hs.2⟩).2.2.le)
            (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le)
          have heq : (F b - b • Xeuc b) - (F t - t • Xeuc b) = -(F t - F b - (t - b) • Xeuc b) := by
            rw [sub_smul]; abel
          rwa [heq, norm_neg, Real.norm_eq_abs, abs_sub_comm] at hm
      -- 6d. Boundary/adjacent-gap scales `δ_R, δ_L, δ_a, δ_b`
      have hR_d : ∃ δ_R > 0, ∀ {t b : ℝ}, (x, b) ∈ gapSet K → t ∈ Ioo x b →
          |t - x| < δ_R → ‖F t - F x - (t - x) • Xeuc x‖ / |t - x| < ε := by
        rcases Classical.em (∃ b, (x, b) ∈ gapSet K) with ⟨b₁, hb₁⟩ | hex
        · have hd : HasDerivWithinAt F (Xeuc x) (Icc x b₁) x :=
            hasDerivWithinAt_eucCoords (hgap_pansu hb₁ x ⟨le_rfl, hb₁.2.2.1.le⟩)
          obtain ⟨δ_R, hδR_pos, hδR⟩ := exists_delta_of_hasDerivWithinAt hd hε
          refine ⟨δ_R, hδR_pos, fun {t b} hxb ht hlt ↦ ?_⟩
          have hbeq : b = b₁ := congrArg Prod.snd (gapSet_eq_of_fst_eq hxb hb₁ rfl)
          subst hbeq
          exact hδR t (Ioo_subset_Icc_self ht) (abs_pos.mpr (sub_ne_zero.mpr ht.1.ne')) hlt
        · exact ⟨1, zero_lt_one, fun {t b} hxb _ _ ↦ (hex ⟨b, hxb⟩).elim⟩
      have hL_d : ∃ δ_L > 0, ∀ {t a : ℝ}, (a, x) ∈ gapSet K → t ∈ Ioo a x →
          |t - x| < δ_L → ‖F t - F x - (t - x) • Xeuc x‖ / |t - x| < ε := by
        rcases Classical.em (∃ a, (a, x) ∈ gapSet K) with ⟨a₁, ha₁⟩ | hex
        · have hd : HasDerivWithinAt F (Xeuc x) (Icc a₁ x) x :=
            hasDerivWithinAt_eucCoords (hgap_pansu ha₁ x ⟨ha₁.2.2.1.le, le_rfl⟩)
          obtain ⟨δ_L, hδL_pos, hδL⟩ := exists_delta_of_hasDerivWithinAt hd hε
          refine ⟨δ_L, hδL_pos, fun {t a} hax ht hlt ↦ ?_⟩
          have haeq : a = a₁ := congrArg Prod.fst (gapSet_eq_of_snd_eq hax ha₁ rfl)
          subst haeq
          exact hδL t (Ioo_subset_Icc_self ht) (abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)) hlt
        · exact ⟨1, zero_lt_one, fun {t a} hax _ _ ↦ (hex ⟨a, hax⟩).elim⟩
      have ha₀_d : ∃ δ_a > 0, ∀ {t : ℝ}, t < a₀ → |t - x| < δ_a →
          ‖F t - F x - (t - x) • Xeuc x‖ / |t - x| < ε := by
        rcases (not_lt.mp hlt_a₀).eq_or_lt with hxa₀ | hgt
        · subst hxa₀
          have hd_ray : HasDerivWithinAt (eucCoords ∘ rayExt (γ a₀) a₀ (X a₀))
              (eucLeftTransDiff (G := G) (eucCoords (rayExt (γ a₀) a₀ (X a₀) a₀)) (X a₀))
              (Iic a₀) a₀ :=
            (hasDerivWithinAt_eucCoords
              (hasCurvePansuDerivWithinAt_rayExt (γ a₀) a₀ (X a₀) a₀)).mono (subset_univ _)
          have hdF : HasDerivWithinAt F (Xeuc a₀) (Iic a₀) a₀ := by
            have heq_X : eucLeftTransDiff (G := G) (eucCoords (rayExt (γ a₀) a₀ (X a₀) a₀))
                (X a₀) = Xeuc a₀ := by
              dsimp [Xeuc, F]; rw [hΓ_left le_rfl, hV_left le_rfl]
            rw [← heq_X]
            exact hd_ray.congr (fun s hs ↦ congrArg eucCoords (hΓ_left hs))
              (congrArg eucCoords (hΓ_left le_rfl))
          obtain ⟨δ_a, hδa_pos, hδa⟩ := exists_delta_of_hasDerivWithinAt hdF hε
          exact ⟨δ_a, hδa_pos, fun {t} ht hlt ↦
            hδa t ht.le (abs_pos.mpr (sub_ne_zero.mpr ht.ne)) hlt⟩
        · refine ⟨x - a₀, sub_pos.mpr hgt, fun {t} ht hlt ↦ ?_⟩
          exfalso; linarith [(abs_lt.mp hlt).1]
      have hb₀_d : ∃ δ_b > 0, ∀ {t : ℝ}, b₀ < t → |t - x| < δ_b →
          ‖F t - F x - (t - x) • Xeuc x‖ / |t - x| < ε := by
        rcases (not_lt.mp hgt_b₀).eq_or_lt with hxb₀ | hlt
        · subst hxb₀
          have hd_ray : HasDerivWithinAt (eucCoords ∘ rayExt (γ b₀) b₀ (X b₀))
              (eucLeftTransDiff (G := G) (eucCoords (rayExt (γ b₀) b₀ (X b₀) b₀)) (X b₀))
              (Ici b₀) b₀ :=
            (hasDerivWithinAt_eucCoords
              (hasCurvePansuDerivWithinAt_rayExt (γ b₀) b₀ (X b₀) b₀)).mono (subset_univ _)
          have hdF : HasDerivWithinAt F (Xeuc b₀) (Ici b₀) b₀ := by
            have heq_X : eucLeftTransDiff (G := G) (eucCoords (rayExt (γ b₀) b₀ (X b₀) b₀))
                (X b₀) = Xeuc b₀ := by
              dsimp [Xeuc, F]; rw [hΓ_right le_rfl, hV_right le_rfl]
            rw [← heq_X]
            exact hd_ray.congr (fun s hs ↦ congrArg eucCoords (hΓ_right hs))
              (congrArg eucCoords (hΓ_right le_rfl))
          obtain ⟨δ_b, hδb_pos, hδb⟩ := exists_delta_of_hasDerivWithinAt hdF hε
          exact ⟨δ_b, hδb_pos, fun {t} (ht : b₀ < t) hlt ↦
            hδb t ht.le (abs_pos.mpr (sub_ne_zero.mpr ht.ne')) hlt⟩
        · refine ⟨b₀ - x, sub_pos.mpr hlt, fun {t} ht hlt_d ↦ ?_⟩
          exfalso; linarith [(abs_lt.mp hlt_d).2]
      obtain ⟨δ_R, hδR_pos, hδR⟩ := hR_d
      obtain ⟨δ_L, hδL_pos, hδL⟩ := hL_d
      obtain ⟨δ_a, hδa_pos, hδa⟩ := ha₀_d
      obtain ⟨δ_b, hδb_pos, hδb⟩ := hb₀_d
      let δ := min δ_w (min δ_Xeuc (min δ_bad (min δ_R (min δ_L (min δ_a δ_b)))))
      have hδ_pos : 0 < δ := lt_min hδw_pos (lt_min hδXeuc_pos
        (lt_min hδbad_pos (lt_min hδR_pos (lt_min hδL_pos (lt_min hδa_pos hδb_pos)))))
      refine ⟨δ, hδ_pos, fun {t} hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist
      rw [Real.dist_eq, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)),
        ← div_eq_inv_mul]
      rcases eq_or_ne t x with rfl | hne
      · simp [hε]
      have htx_pos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
      by_cases ht_lt_a₀ : t < a₀
      · exact hδa ht_lt_a₀ (hdist.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
      by_cases ht_gt_b₀ : b₀ < t
      · exact hδb ht_gt_b₀ (hdist.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
      by_cases htK : t ∈ K
      · exact (div_lt_iff₀ htx_pos).mpr
          ((hK_quot htK htx_pos (hdist.trans_le (min_le_left _ _))).trans
            (mul_lt_mul_of_pos_right (by linarith [hε]) htx_pos))
      · obtain ⟨hp, htIoo⟩ := leftEnd_rightEnd_mem_gapSet hK
          ⟨not_lt.mp ht_lt_a₀, not_lt.mp ht_gt_b₀⟩ htK hKne
        let a := leftEnd K t
        let b := rightEnd K t
        by_cases hx_in : x ∈ Icc a b
        · rcases hx_in.1.eq_or_lt with rfl | hxa
          · exact hδR hp htIoo (hdist.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans (min_le_left _ _)))))
          · rcases hx_in.2.eq_or_lt with rfl | hxb
            · exact hδL hp htIoo (hdist.trans_le
                ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                  ((min_le_right _ _).trans (min_le_left _ _))))))
            · exact (Set.disjoint_left.mp hp.2.2.2 ⟨hxa, hxb⟩ hxK).elim
        · have hba_osc : b - a < r_osc := hbad (hdist.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            hp htIoo hx_in
          obtain ⟨hmvt_a, hmvt_b⟩ := hmvt_gap hp hba_osc htIoo
          rcases lt_or_gt_of_ne (fun h : x = a ↦ hx_in ⟨h.symm.le, h.le.trans hp.2.2.1.le⟩)
            with hxa | hax
          · -- `x < a < t < b`: pivot at `a`
            have hta_le : |t - a| ≤ |t - x| := by
              rw [abs_of_pos (sub_pos.mpr htIoo.1), abs_of_pos (sub_pos.mpr (hxa.trans htIoo.1))]
              linarith
            have hax_pos : 0 < |a - x| := abs_pos.mpr (sub_ne_zero.mpr hxa.ne')
            have hax_le : |a - x| ≤ |t - x| := by
              rw [abs_of_pos (sub_pos.mpr hxa), abs_of_pos (sub_pos.mpr (hxa.trans htIoo.1))]
              linarith [htIoo.1]
            exact pivot_quotient_lt htx_pos hta_le hax_le hmvt_a
              (hK_quot hp.1 hax_pos (hax_le.trans_lt (hdist.trans_le (min_le_left _ _))))
              (hXeuc_on_K_close hp.1 (hax_le.trans_lt
                (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
          · -- `a < x`, and since `x ∉ Icc a b`, `b < x`, so `a < t < b < x`: pivot at `b`
            have hbx : b < x := lt_of_not_ge fun hle ↦ hx_in ⟨hax.le, hle⟩
            have htb_le : |t - b| ≤ |t - x| := by
              rw [abs_of_neg (sub_neg.mpr htIoo.2), abs_of_neg (sub_neg.mpr (htIoo.2.trans hbx))]
              linarith
            have hbx_pos : 0 < |b - x| := abs_pos.mpr (sub_ne_zero.mpr hbx.ne)
            have hbx_le : |b - x| ≤ |t - x| := by
              rw [abs_of_neg (sub_neg.mpr hbx), abs_of_neg (sub_neg.mpr (htIoo.2.trans hbx))]
              linarith [htIoo.2]
            exact pivot_quotient_lt htx_pos htb_le hbx_le hmvt_b
              (hK_quot hp.2.1 hbx_pos (hbx_le.trans_lt (hdist.trans_le (min_le_left _ _))))
              (hXeuc_on_K_close hp.2.1 (hbx_le.trans_lt
                (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
    · -- `x ∈ Icc a₀ b₀ \ K`
      obtain ⟨hp, hxIoo⟩ := leftEnd_rightEnd_mem_gapSet hK
        ⟨not_lt.mp hlt_a₀, not_lt.mp hgt_b₀⟩ hxK hKne
      exact (hasDerivWithinAt_eucCoords
        (hgap_pansu hp x (Ioo_subset_Icc_self hxIoo))).hasDerivAt
          (Icc_mem_nhds hxIoo.1 hxIoo.2)
  -- Step 7: Deduce `IsC1Horizontal Set.univ Γ` and global Pansu differentiability
  have hcoords_deriv : ∀ t : ℝ, HasDerivAt (HomogeneousGroup.coords ∘ Γ)
      (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (Γ t)) (V t)) t :=
    fun t ↦ hasDerivAt_coords_iff_eucCoords.mpr (hF_deriv t)
  have hdiff : Differentiable ℝ (HomogeneousGroup.coords ∘ Γ) :=
    fun t ↦ (hcoords_deriv t).differentiableAt
  have hderiv_eq : deriv (HomogeneousGroup.coords ∘ Γ) =
      fun t ↦ CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (Γ t)) (V t) :=
    funext fun t ↦ (hcoords_deriv t).deriv
  have hcd : ContDiff ℝ 1 (HomogeneousGroup.coords ∘ Γ) :=
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸
      (((CarnotGroup.contDiff_leftTransDiff (G := G)).continuous.comp hdiff.continuous).clm_apply
        hV_cont)⟩
  have hc1h : IsC1Horizontal Set.univ Γ :=
    (isC1Horizontal_def Set.univ Γ).mpr
      ⟨hcd.contDiffOn, fun t _ ↦ ⟨V t, (hcoords_deriv t).hasDerivWithinAt⟩⟩
  obtain ⟨W, _, hW_pansu⟩ :=
    (isC1Horizontal_iff_exists_continuous_pansuDeriv convex_univ ⟨0, by simp⟩ Γ).mp hc1h
  refine ⟨Γ, V, hV_cont, fun t ↦ ?_, hΓ_on_K, hV_on_K⟩
  have hW_d : HasDerivAt (HomogeneousGroup.coords ∘ Γ)
      (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (Γ t)) (W t)) t :=
    hasDerivWithinAt_univ.mp (hW_pansu t trivial).hasDerivWithinAt_coords
  have hWV : W t = V t :=
    injective_leftTransDiff (HomogeneousGroup.coords (Γ t)) (hW_d.unique (hcoords_deriv t))
  exact hWV ▸ hW_pansu t trivial

end Papers.arxiv_2505_14678
