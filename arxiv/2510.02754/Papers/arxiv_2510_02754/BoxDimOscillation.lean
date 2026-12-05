module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.Oscillation
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.DyadicBoxDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Graph Box Dimension via Oscillation Sums

Formalizes the covering/packing oscillation characterizations (`lem:box-dim-new-x1`) and
exponential oscillation-sum growth bounds (`lem:osci-box-dim`) for continuous functions on
closed intervals.

## Main declarations

- `Papers.arxiv_2510_02754.isCompact_graph_Icc`, `Papers.arxiv_2510_02754.isBounded_graph_Icc`
- `Papers.arxiv_2510_02754.lowerBoxDim_Icc`, `Papers.arxiv_2510_02754.upperBoxDim_Icc`
- `Papers.arxiv_2510_02754.one_le_lowerBoxDim_graph`
- `Papers.arxiv_2510_02754.lowerBoxDim_graph_eq`, `Papers.arxiv_2510_02754.upperBoxDim_graph_eq`
- `Papers.arxiv_2510_02754.upperBoxDim_graph_le_two`
- `Papers.arxiv_2510_02754.exists_oscSum_bounds_of_boxDim`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 4.1 (`L934-L1030`): `lem:box-dim-new-x1`, `lem:osci-box-dim`
-/

public section

namespace Papers.arxiv_2510_02754

open Bornology Filter Metric Set
open scoped ENNReal NNReal Topology

section GraphBoxDimension

/-- Graph of a continuous function on `[a, b]` is compact. -/
theorem isCompact_graph_Icc {h : ℝ → ℝ} {a b : ℝ} (hh : ContinuousOn h (Icc a b)) :
    IsCompact (graph h (Icc a b)) := by
  rw [graph_eq_image]
  exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hh)

/-- Graph of a continuous function on `[a, b]` is bounded (`IsBounded`). -/
theorem isBounded_graph_Icc {h : ℝ → ℝ} {a b : ℝ} (hh : ContinuousOn h (Icc a b)) :
    Bornology.IsBounded (graph h (Icc a b)) :=
  (isCompact_graph_Icc hh).isBounded

private lemma affine_Icc_biLipschitz {a b : ℝ} (hab : a < b) :
    ∃ K : ℝ≥0, (fun t ↦ a + (b - a) * t) '' Icc 0 1 = Icc a b ∧
      BiLipschitzOnWith K⁻¹ K (fun t ↦ a + (b - a) * t) (Icc 0 1) := by
  let K : ℝ≥0 := Real.toNNReal (b - a)
  have hK_pos : 0 < K := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  refine ⟨K, ?_, ?_⟩
  · ext x; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hax, hxb⟩ ↦ ?_⟩
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith)⟩, ?_⟩
    field_simp [(sub_pos.mpr hab).ne']; ring
  · rw [biLipschitzOnWith_iff_dist]; intro x _ y _
    have hK_real : (K : ℝ) = b - a := Real.coe_toNNReal _ (sub_pos.mpr hab).le
    have hdist : dist (a + (b - a) * x) (a + (b - a) * y) = (K : ℝ) * dist x y := by
      rw [Real.dist_eq, Real.dist_eq, show a + (b - a) * x - (a + (b - a) * y) =
        (b - a) * (x - y) by ring, abs_mul, abs_of_pos (sub_pos.mpr hab), hK_real]
    rw [NNReal.coe_inv, hdist, inv_mul_cancel_left₀ (NNReal.coe_pos.mpr hK_pos).ne']
    exact ⟨le_rfl, le_rfl⟩

/-- Every nontrivial closed interval `[a, b]` ($a < b$) has lower box dimension $1$. -/
theorem lowerBoxDim_Icc {a b : ℝ} (hab : a < b) :
    Metric.lowerBoxDim (Icc a b) = 1 := by
  obtain ⟨K, him, hbilip⟩ := affine_Icc_biLipschitz hab
  rw [← him, hbilip.lowerBoxDim_image, lowerBoxDim_Icc_zero_one]

/-- Every nontrivial closed interval `[a, b]` ($a < b$) has upper box dimension $1$. -/
theorem upperBoxDim_Icc {a b : ℝ} (hab : a < b) :
    Metric.upperBoxDim (Icc a b) = 1 := by
  obtain ⟨K, him, hbilip⟩ := affine_Icc_biLipschitz hab
  rw [← him, hbilip.upperBoxDim_image, upperBoxDim_Icc_zero_one]

/-- Lower box dimension of the graph of any function on `[a, b]` ($a < b$) is $\ge 1$. -/
theorem one_le_lowerBoxDim_graph (h : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    1 ≤ Metric.lowerBoxDim (graph h (Icc a b)) := by
  have him_fst : Prod.fst '' graph h (Icc a b) = Icc a b := by
    ext x
    simp only [mem_image, mem_graph_iff, Prod.exists]
    exact ⟨fun ⟨_, y, ⟨hx, _⟩, rfl⟩ ↦ hx, fun hx ↦ ⟨x, h x, ⟨hx, rfl⟩, rfl⟩⟩
  have hlip : LipschitzOnWith 1 Prod.fst (graph h (Icc a b)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p _ q _
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_left _ _
  have hle : Metric.lowerBoxDim (Icc a b) ≤ Metric.lowerBoxDim (graph h (Icc a b)) := by
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := C) ?_
    refine ⟨isBounded_Icc a b, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 hδ
    refine ⟨ε, hε0, hεδ, ?_⟩
    have hcov_fst := Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε) hlip
    rw [one_mul, him_fst] at hcov_fst
    exact (ENat.toENNReal_mono hcov_fst).trans hcov
  rw [lowerBoxDim_Icc hab] at hle
  exact hle

private lemma coveringNumber_ne_top_of_isCompact {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) {ε : ℝ≥0} (hε : 0 < ε) : Metric.coveringNumber ε K ≠ ⊤ := by
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (ε : ℝ) := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hε⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    hK.elim_finite_subcover_image (fun x _ ↦ Metric.isOpen_ball) hcov
  have h_isCov : Metric.IsCover ε K t := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.ball_subset_closedBall hxy⟩
  exact ne_top_of_le_ne_top ht_fin.encard_lt_top.ne (h_isCov.coveringNumber_le_encard ht_sub)

private lemma liminf_le_liminf_of_eventually_add_tendsto_zero {a b e : ℕ → ℝ≥0∞}
    (hle : ∀ᶠ p in atTop, a p ≤ b p + e p) (he : Tendsto e atTop (𝓝 0)) :
    liminf a atTop ≤ liminf b atTop := by
  by_cases htop : liminf b atTop = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
  have ht2 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr ht).ne'
  have hfreq_b :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right htop ht2.ne')
  have hev_t := (tendsto_order.1 he).2 ((t : ℝ≥0∞) / 2) ht2
  refine liminf_le_of_frequently_le'
    ((hfreq_b.and_eventually (hle.and hev_t)).mono fun p ⟨hb, ha, he_t⟩ ↦ ?_)
  have h1 : a p ≤ (liminf b atTop + (t : ℝ≥0∞) / 2) + (t : ℝ≥0∞) / 2 :=
    ha.trans (add_le_add hb.le he_t.le)
  rwa [add_assoc, ENNReal.add_halves] at h1

private lemma limsup_le_limsup_of_eventually_add_tendsto_zero {a b e : ℕ → ℝ≥0∞}
    (hle : ∀ᶠ p in atTop, a p ≤ b p + e p) (he : Tendsto e atTop (𝓝 0)) :
    limsup a atTop ≤ limsup b atTop := by
  by_cases htop : limsup b atTop = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
  have ht2 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr ht).ne'
  have hev_b := eventually_lt_of_limsup_lt (ENNReal.lt_add_right htop ht2.ne') (by isBoundedDefault)
  have hev_t := (tendsto_order.1 he).2 ((t : ℝ≥0∞) / 2) ht2
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hle, hev_b, hev_t] with p ha hb he_t
  have h1 : a p ≤ (limsup b atTop + (t : ℝ≥0∞) / 2) + (t : ℝ≥0∞) / 2 :=
    ha.trans (add_le_add hb.le he_t.le)
  rwa [add_assoc, ENNReal.add_halves] at h1

private lemma one_add_liminf_eq (f : ℕ → ℝ≥0∞) :
    1 + liminf f atTop = liminf (fun p ↦ 1 + f p) atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    rcases le_or_gt a 1 with ha1 | h1a
    · exact ha1.trans
        (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_self_add))
    · have ha_sub : a - 1 < liminf f atTop := by
        by_contra! hge
        have h1 : 1 + liminf f atTop ≤ 1 + (a - 1) := add_le_add le_rfl hge
        rw [add_tsub_cancel_of_le h1a.le] at h1
        exact absurd ha (not_lt_of_ge h1)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_lt_liminf ha_sub (by isBoundedDefault)] with p hp
      exact (add_tsub_cancel_of_le h1a.le).symm.trans_le (add_le_add le_rfl hp.le)
  · by_cases htop : liminf f atTop = ⊤
    · simp [htop]
    refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr ht).ne')
    refine liminf_le_of_frequently_le' (hfreq.mono fun p hp ↦ ?_)
    exact (add_le_add le_rfl hp.le).trans_eq (add_assoc _ _ _).symm

private lemma one_add_limsup_eq (f : ℕ → ℝ≥0∞) :
    1 + limsup f atTop = limsup (fun p ↦ 1 + f p) atTop := by
  refine le_antisymm ?_ ?_
  · by_cases htop : limsup (fun p ↦ 1 + f p) atTop = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
    have hev := eventually_lt_of_limsup_lt
      (ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr ht).ne') (by isBoundedDefault)
    have h1_le : 1 ≤ limsup (fun p ↦ 1 + f p) atTop + t :=
      le_trans (le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ le_self_add)
        (by isBoundedDefault)) le_self_add
    have hev_sub : ∀ᶠ p in atTop, f p ≤ (limsup (fun p ↦ 1 + f p) atTop + t) - 1 := by
      filter_upwards [hev] with p hp
      exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (hp.le.trans_eq (add_tsub_cancel_of_le h1_le).symm)
    have hadd := add_le_add (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      (limsup_le_of_le (by isBoundedDefault) hev_sub)
    rwa [add_tsub_cancel_of_le h1_le] at hadd
  · by_cases htop : limsup f atTop = ⊤
    · simp [htop]
    refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
    have hev := eventually_lt_of_limsup_lt
      (ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr ht).ne') (by isBoundedDefault)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with p hp
    exact (add_le_add le_rfl hp.le).trans_eq (add_assoc _ _ _).symm

private lemma exists_mem_subinterval_fin {M : ℕ} (hM : 0 < M) {u δ : ℝ} (hδ : 0 < δ)
    (hu0 : 0 ≤ u) (huM : u ≤ (M : ℝ) * δ) :
    ∃ k : Fin M, (k.1 : ℝ) * δ ≤ u ∧ u ≤ ((k.1 : ℝ) + 1) * δ := by
  let k := min ⌊u / δ⌋₊ (M - 1)
  have hk_lt : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  dsimp only
  have hu_nonneg : 0 ≤ u / δ := div_nonneg hu0 hδ.le
  rcases le_or_gt (M - 1) ⌊u / δ⌋₊ with hge | hlt
  · have hk_eq : k = M - 1 := min_eq_right hge
    have hk_r : (k : ℝ) = (M : ℝ) - 1 := by rw [hk_eq, Nat.cast_sub hM, Nat.cast_one]
    have hfl : ((M - 1 : ℕ) : ℝ) ≤ u / δ :=
      le_trans (by exact_mod_cast hge) (Nat.floor_le hu_nonneg)
    have hlo := (le_div_iff₀ hδ).mp hfl
    rw [Nat.cast_sub hM, Nat.cast_one] at hlo
    rw [hk_r]; exact ⟨hlo, by rw [sub_add_cancel]; exact huM⟩
  · have hk_eq : k = ⌊u / δ⌋₊ := min_eq_left hlt.le
    rw [hk_eq]
    exact ⟨(le_div_iff₀ hδ).mp (Nat.floor_le hu_nonneg),
      ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (u / δ))).le⟩

private noncomputable def graphCoveringEps (T : ℕ) (a b : ℝ) (p : ℕ) : ℝ≥0 :=
  Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p)

private lemma graphCoveringEps_spec {T : ℕ} (hT : 0 < T) {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) (p : ℕ) :
    let εp := (b - a) / (T : ℝ) ^ p
    let δ := εp / 4
    let ε := graphCoveringEps T a b p
    0 < εp ∧ 0 < δ ∧ 0 < ε ∧ (ε : ℝ) = δ ∧ ((2 * ε : ℝ≥0) : ℝ) = εp / 2 ∧
      ((Metric.coveringNumber ε (graph h (Icc a b))).toNat : ℕ∞) =
        Metric.coveringNumber ε (graph h (Icc a b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hTp_pos : (0 : ℝ) < (T : ℝ) ^ p := by positivity
  have hεp_pos : 0 < (b - a) / (T : ℝ) ^ p := div_pos hba hTp_pos
  have hδ_pos : 0 < ((b - a) / (T : ℝ) ^ p) / 4 := by positivity
  have hscale : (b - a) / 4 * (T : ℝ)⁻¹ ^ p = ((b - a) / (T : ℝ) ^ p) / 4 := by
    rw [inv_pow]; ring
  have hε_pos : 0 < graphCoveringEps T a b p :=
    Real.toNNReal_pos.mpr (hscale ▸ hδ_pos)
  have hε_coe : (graphCoveringEps T a b p : ℝ) = ((b - a) / (T : ℝ) ^ p) / 4 := by
    rw [graphCoveringEps, hscale, Real.coe_toNNReal _ hδ_pos.le]
  have h2ε : ((2 * graphCoveringEps T a b p : ℝ≥0) : ℝ) = ((b - a) / (T : ℝ) ^ p) / 2 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hε_coe]; ring
  have hne := coveringNumber_ne_top_of_isCompact (isCompact_graph_Icc hh) hε_pos
  exact ⟨hεp_pos, hδ_pos, hε_pos, hε_coe, h2ε, ENat.natCast_toNat hne⟩

private lemma graph_coveringNumber_upper {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) (p : ℕ) :
    ((Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p))
        (graph h (Icc a b))).toNat : ℝ) ≤
      (16 / (b - a) + 4) * (T : ℝ) ^ p * (oscSum T p h a b + 1) := by
  classical
  have hTpos : 0 < T := by omega
  have hba : 0 < b - a := sub_pos.mpr hab
  let A := graph h (Icc a b)
  let εp : ℝ := (b - a) / (T : ℝ) ^ p
  have hTp_pos : (0 : ℝ) < (T : ℝ) ^ p := by positivity
  let δ : ℝ := εp / 4
  let ε : ℝ≥0 := graphCoveringEps T a b p
  obtain ⟨hεp_pos, hδ_pos, _, hε_coe, _, hNp_enat⟩ :=
    graphCoveringEps_spec hTpos hab hh p
  let Np := (Metric.coveringNumber ε A).toNat
  change (Np : ℝ) ≤ (16 / (b - a) + 4) * (T : ℝ) ^ p * (oscSum T p h a b + 1)
  let u : Fin (T ^ p) → ℝ := fun ℓ ↦ a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a)
  let v : Fin (T ^ p) → ℝ := fun ℓ ↦ a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)
  have huv_sub : ∀ ℓ : Fin (T ^ p), v ℓ - u ℓ = εp := fun ℓ ↦ by
    dsimp [u, v, εp]; ring
  have hJ_sub : ∀ ℓ : Fin (T ^ p), Icc (u ℓ) (v ℓ) ⊆ Icc a b :=
    fun ℓ ↦ grid_Icc_subset_Icc hTpos hab.le ℓ
  have hex : ∀ ℓ : Fin (T ^ p), ∃ x_min ∈ Icc (u ℓ) (v ℓ), ∃ x_max ∈ Icc (u ℓ) (v ℓ),
      IsMinOn h (Icc (u ℓ) (v ℓ)) x_min ∧ IsMaxOn h (Icc (u ℓ) (v ℓ)) x_max ∧
        oscillation h (Icc (u ℓ) (v ℓ)) = h x_max - h x_min := fun ℓ ↦ by
    have hεp_nn : 0 ≤ εp := by dsimp [εp]; positivity
    exact oscillation_Icc_eq_sub_min_max (by linarith [huv_sub ℓ, hεp_nn]) (hh.mono (hJ_sub ℓ))
  choose x_min _ _ _ hmin hmax hosc_eq using hex
  let K : Fin (T ^ p) → ℕ := fun ℓ ↦ ⌊oscillation h (Icc (u ℓ) (v ℓ)) / δ⌋₊ + 1
  let Idx := Σ ℓ : Fin (T ^ p), Fin 4 × Fin (K ℓ)
  let box : Idx → Set (ℝ × ℝ) := fun idx ↦
    {q ∈ A | (idx.2.1.1 : ℝ) * δ ≤ q.1 - u idx.1 ∧
      q.1 - u idx.1 ≤ ((idx.2.1.1 : ℝ) + 1) * δ ∧
      (idx.2.2.1 : ℝ) * δ ≤ h q.1 - h (x_min idx.1) ∧
      h q.1 - h (x_min idx.1) ≤ ((idx.2.2.1 : ℝ) + 1) * δ}
  let F : Finset Idx := Finset.univ.filter fun idx ↦ (box idx).Nonempty
  let pt : Idx → ℝ × ℝ := fun idx ↦ if hne : (box idx).Nonempty then hne.some else (a, h a)
  let D : Set (ℝ × ℝ) := pt '' (F : Set Idx)
  have hD_sub : D ⊆ A := by
    rintro _ ⟨idx, hidx, rfl⟩
    have hne : (box idx).Nonempty := (Finset.mem_filter.mp (Finset.mem_coe.mp hidx)).2
    simp only [pt, hne, ↓reduceDIte]
    exact hne.some_mem.1
  have hD_cov : Metric.IsCover ε A D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro q hqA
    obtain ⟨hx_mem, hy_eq⟩ := (mem_graph_iff).mp hqA
    obtain ⟨ℓ, hqℓ⟩ := exists_mem_grid_Icc hTpos p hab hx_mem
    have hqℓ' : q.1 ∈ Icc (u ℓ) (v ℓ) := hqℓ
    have h4 : q.1 - u ℓ ≤ (4 : ℕ) * δ := by
      have := huv_sub ℓ; dsimp [δ] at *; linarith only [this, hqℓ'.2]
    obtain ⟨s, hs1, hs2⟩ :=
      exists_mem_subinterval_fin (by omega : 0 < 4) hδ_pos (sub_nonneg.mpr hqℓ'.1) h4
    let t_nat : ℕ := ⌊(h q.1 - h (x_min ℓ)) / δ⌋₊
    have ht_nonneg : 0 ≤ (h q.1 - h (x_min ℓ)) / δ :=
      div_nonneg (sub_nonneg.mpr (hmin ℓ hqℓ')) hδ_pos.le
    have ht_le : t_nat ≤ ⌊oscillation h (Icc (u ℓ) (v ℓ)) / δ⌋₊ := by
      refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hδ_pos.le)
      rw [hosc_eq ℓ]; exact sub_le_sub_right (hmax ℓ hqℓ') _
    let t : Fin (K ℓ) := ⟨t_nat, Nat.lt_succ_of_le ht_le⟩
    have ht1 : (t.1 : ℝ) * δ ≤ h q.1 - h (x_min ℓ) :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le ht_nonneg)
    have ht2 : h q.1 - h (x_min ℓ) ≤ ((t.1 : ℝ) + 1) * δ :=
      ((div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)).le
    let idx : Idx := ⟨ℓ, s, t⟩
    have hq_box : q ∈ box idx := ⟨hqA, hs1, hs2, ht1, ht2⟩
    have hne : (box idx).Nonempty := ⟨q, hq_box⟩
    refine mem_iUnion₂.mpr ⟨pt idx, mem_image_of_mem pt (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hne⟩), ?_⟩
    have hpt_box : pt idx ∈ box idx := by simp only [pt, hne, ↓reduceDIte]; exact hne.some_mem
    have hpt_y : (pt idx).2 = h (pt idx).1 := hpt_box.1.2
    have hδ_eq : δ = (b - a) / (T : ℝ) ^ p / 4 := rfl
    have hx_lo : -δ ≤ q.1 - (pt idx).1 := by
      have h1 := hq_box.2.1; have h2 := hpt_box.2.2.1
      rw [add_mul, one_mul] at h2; linarith only [h1, h2]
    have hx_hi : q.1 - (pt idx).1 ≤ δ := by
      have h1 := hq_box.2.2.1; have h2 := hpt_box.2.1
      rw [add_mul, one_mul] at h1; linarith only [h1, h2]
    have hy_lo : -δ ≤ h q.1 - h (pt idx).1 := by
      have h1 := hq_box.2.2.2.1; have h2 := hpt_box.2.2.2.2
      rw [add_mul, one_mul] at h2; linarith only [h1, h2]
    have hy_hi : h q.1 - h (pt idx).1 ≤ δ := by
      have h1 := hq_box.2.2.2.2; have h2 := hpt_box.2.2.2.1
      rw [add_mul, one_mul] at h1; linarith only [h1, h2]
    rw [Metric.mem_closedBall, Prod.dist_eq, hε_coe, ← hδ_eq, max_le_iff]
    exact ⟨by rw [Real.dist_eq, abs_le]; exact ⟨hx_lo, hx_hi⟩,
      by rw [hy_eq, hpt_y, Real.dist_eq, abs_le]; exact ⟨hy_lo, hy_hi⟩⟩
  have hNp_le_card : Np ≤ Fintype.card Idx := by
    rw [← Nat.cast_le (α := ℕ∞), hNp_enat]
    refine (hD_cov.coveringNumber_le_encard hD_sub).trans ?_
    refine (encard_image_le pt _).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Finset.card_le_univ F)
  have hcard_eq : (Fintype.card Idx : ℝ) =
      ∑ ℓ : Fin (T ^ p), 4 * ((⌊oscillation h (Icc (u ℓ) (v ℓ)) / δ⌋₊ : ℝ) + 1) := by
    dsimp [Idx]
    rw [Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast [K]; ring
  have hle_sum : (Fintype.card Idx : ℝ) ≤
      ∑ ℓ : Fin (T ^ p), (4 * (oscillation h (Icc (u ℓ) (v ℓ)) / δ) + 4) := by
    rw [hcard_eq]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hfl : (⌊oscillation h (Icc (u ℓ) (v ℓ)) / δ⌋₊ : ℝ) ≤
        oscillation h (Icc (u ℓ) (v ℓ)) / δ :=
      Nat.floor_le (div_nonneg (oscillation_nonneg _ _) hδ_pos.le)
    linarith only [hfl]
  have hsum_eq :
      ∑ ℓ : Fin (T ^ p), (4 * (oscillation h (Icc (u ℓ) (v ℓ)) / δ) + 4) =
        16 / (b - a) * (T : ℝ) ^ p * oscSum T p h a b + 4 * (T : ℝ) ^ p := by
    have h4δ : 4 / δ = 16 / (b - a) * (T : ℝ) ^ p := by
      dsimp [δ, εp]; field_simp [hba.ne', hTp_pos.ne']; ring
    have hosc_eq' : ∑ ℓ : Fin (T ^ p), oscillation h (Icc (u ℓ) (v ℓ)) / δ =
        (1 / δ) * oscSum T p h a b := by
      rw [oscSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow,
      ← Finset.mul_sum, hosc_eq']
    have hmul : 4 * (1 / δ * oscSum T p h a b) = (4 / δ) * oscSum T p h a b := by ring
    rw [hmul, h4δ]; ring
  have hNp_real : (Np : ℝ) ≤ 16 / (b - a) * (T : ℝ) ^ p * oscSum T p h a b + 4 * (T : ℝ) ^ p :=
    (Nat.cast_le.mpr hNp_le_card).trans (hle_sum.trans_eq hsum_eq)
  have hosc_nn := oscSum_nonneg T p h a b
  have hsplit : 16 / (b - a) * (T : ℝ) ^ p * oscSum T p h a b + 4 * (T : ℝ) ^ p ≤
      (16 / (b - a) + 4) * (T : ℝ) ^ p * (oscSum T p h a b + 1) := by
    have : 0 ≤ 4 * (T : ℝ) ^ p * oscSum T p h a b + 16 / (b - a) * (T : ℝ) ^ p := by positivity
    linarith only [this]
  exact hNp_real.trans hsplit

private lemma graph_coveringNumber_lower_horiz {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) (p : ℕ) :
    (T : ℝ) ^ p / 2 ≤
      ((Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p))
        (graph h (Icc a b))).toNat : ℝ) := by
  have hTpos : 0 < T := by omega
  let A := graph h (Icc a b)
  let εp : ℝ := (b - a) / (T : ℝ) ^ p
  have hTp_pos : (0 : ℝ) < (T : ℝ) ^ p := by positivity
  let ε : ℝ≥0 := graphCoveringEps T a b p
  obtain ⟨hεp_pos, _, _, _, h2ε_coe, hNp_enat⟩ := graphCoveringEps_spec hTpos hab hh p
  let Np := (Metric.coveringNumber ε A).toNat
  change (T : ℝ) ^ p / 2 ≤ (Np : ℝ)
  let Kh := (T ^ p + 1) / 2
  let φ₁ : Fin Kh → ℝ × ℝ := fun k ↦ (a + (2 * (k.1 : ℝ)) * εp, h (a + (2 * (k.1 : ℝ)) * εp))
  have hφ₁_mem : ∀ k : Fin Kh, a + (2 * (k.1 : ℝ)) * εp ∈ Icc a b := fun k ↦ by
    have hk_lt : 2 * k.1 < T ^ p := by dsimp [Kh] at k; omega
    have hle : 2 * (k.1 : ℝ) ≤ (T : ℝ) ^ p := by exact_mod_cast hk_lt.le
    have h1 : (2 * (k.1 : ℝ)) * εp ≤ b - a := by
      have hm := mul_le_mul_of_nonneg_right hle hεp_pos.le
      have hTε : (T : ℝ) ^ p * εp = b - a := by dsimp [εp]; exact mul_div_cancel₀ _ hTp_pos.ne'
      exact hm.trans_eq hTε
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hεp_pos.le), by linarith only [h1]⟩
  have hφ₁_sep : ∀ k₁ k₂ : Fin Kh, k₁ ≠ k₂ → εp / 2 < dist (φ₁ k₁) (φ₁ k₂) := fun k₁ k₂ hne ↦ by
    have hk_ne : k₁.1 ≠ k₂.1 := fun heq ↦ hne (Fin.ext heq)
    have hdiff1 : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
        have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
        linarith only [this]
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
        have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
        linarith only [this]
    have hdx : εp ≤ |(φ₁ k₁).1 - (φ₁ k₂).1| := by
      have : (φ₁ k₁).1 - (φ₁ k₂).1 = 2 * ((k₁.1 : ℝ) - (k₂.1 : ℝ)) * εp := by
        dsimp [φ₁]; ring
      rw [this, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hεp_pos]
      have h1 : εp ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| * εp := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff1 hεp_pos.le
      nlinarith only [h1, hεp_pos]
    rw [Prod.dist_eq, Real.dist_eq]
    exact lt_of_lt_of_le (half_lt_self hεp_pos) (hdx.trans (le_max_left _ _))
  have hφ₁_inj : Function.Injective φ₁ := fun k₁ k₂ heq ↦ by
    by_contra hne
    have := hφ₁_sep k₁ k₂ hne; rw [heq, dist_self] at this; linarith only [this, hεp_pos]
  have hS_sep : Metric.IsSeparated (2 * ε : ℝ≥0) (range φ₁) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun heq ↦ hne (congrArg φ₁ heq)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2ε_coe]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) (hφ₁_sep k₁ k₂ hk))).mpr
      (hφ₁_sep k₁ k₂ hk)
  have hS_sub : range φ₁ ⊆ A := by rintro _ ⟨k, rfl⟩; exact ⟨hφ₁_mem k, rfl⟩
  have hKh_le : Kh ≤ Np := by
    rw [← Nat.cast_le (α := ℕ∞), hNp_enat]
    calc (Kh : ℕ∞) = (univ : Set (Fin Kh)).encard := by simp
      _ = (range φ₁).encard := by rw [← image_univ, hφ₁_inj.injOn.encard_image]
      _ ≤ Metric.packingNumber (2 * ε) A := hS_sep.encard_le_packingNumber hS_sub
      _ ≤ Metric.externalCoveringNumber ε A :=
          Metric.packingNumber_two_mul_le_externalCoveringNumber ε A
      _ ≤ Metric.coveringNumber ε A := Metric.externalCoveringNumber_le_coveringNumber ε A
  have hTp_le : (T : ℝ) ^ p ≤ 2 * (Kh : ℝ) := by
    exact_mod_cast (by dsimp [Kh]; omega : T ^ p ≤ 2 * Kh)
  linarith only [hTp_le, Nat.cast_le (α := ℝ).mpr hKh_le]

private lemma graph_coveringNumber_lower_vert {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) (p : ℕ) :
    (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a)) ≤
      ((Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p))
        (graph h (Icc a b))).toNat : ℝ) := by
  classical
  have hTpos : 0 < T := by omega
  have hba : 0 < b - a := sub_pos.mpr hab
  let A := graph h (Icc a b)
  let εp : ℝ := (b - a) / (T : ℝ) ^ p
  have hTp_pos : (0 : ℝ) < (T : ℝ) ^ p := by positivity
  let ε : ℝ≥0 := graphCoveringEps T a b p
  obtain ⟨hεp_pos, _, _, _, h2ε_coe, hNp_enat⟩ := graphCoveringEps_spec hTpos hab hh p
  let Np := (Metric.coveringNumber ε A).toNat
  change (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a)) ≤ (Np : ℝ)
  let u : Fin (T ^ p) → ℝ := fun ℓ ↦ a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a)
  let v : Fin (T ^ p) → ℝ := fun ℓ ↦ a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)
  have huv_sub : ∀ ℓ : Fin (T ^ p), v ℓ - u ℓ = εp := fun ℓ ↦ by
    dsimp [u, v, εp]; ring
  have hJ_sub : ∀ ℓ : Fin (T ^ p), Icc (u ℓ) (v ℓ) ⊆ Icc a b :=
    fun ℓ ↦ grid_Icc_subset_Icc hTpos hab.le ℓ
  have hex : ∀ ℓ : Fin (T ^ p), ∃ x_min ∈ Icc (u ℓ) (v ℓ), ∃ x_max ∈ Icc (u ℓ) (v ℓ),
      IsMinOn h (Icc (u ℓ) (v ℓ)) x_min ∧ IsMaxOn h (Icc (u ℓ) (v ℓ)) x_max ∧
        oscillation h (Icc (u ℓ) (v ℓ)) = h x_max - h x_min := fun ℓ ↦ by
    have hεp_nn : 0 ≤ εp := by dsimp [εp]; positivity
    exact oscillation_Icc_eq_sub_min_max (by linarith [huv_sub ℓ, hεp_nn]) (hh.mono (hJ_sub ℓ))
  choose x_min hx_min_mem x_max hx_max_mem _ _ hosc_eq using hex
  let F0 : Finset (Fin (T ^ p)) := Finset.univ.filter fun ℓ ↦ ℓ.1 % 2 = 0
  let F1 : Finset (Fin (T ^ p)) := Finset.univ.filter fun ℓ ↦ ℓ.1 % 2 = 1
  have hF1_eq : F1 = Finset.univ.filter fun ℓ : Fin (T ^ p) ↦ ¬ (ℓ.1 % 2 = 0) := by
    ext ℓ; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsplit_sum : oscSum T p h a b =
      (∑ ℓ ∈ F0, oscillation h (Icc (u ℓ) (v ℓ))) +
        (∑ ℓ ∈ F1, oscillation h (Icc (u ℓ) (v ℓ))) := by
    rw [oscSum_def, hF1_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin (T ^ p) ↦ ℓ.1 % 2 = 0)
      (fun ℓ ↦ oscillation h (Icc (u ℓ) (v ℓ)))).symm
  let par : ℕ := if ∑ ℓ ∈ F1, oscillation h (Icc (u ℓ) (v ℓ)) ≤
      ∑ ℓ ∈ F0, oscillation h (Icc (u ℓ) (v ℓ)) then 0 else 1
  let Fp : Finset (Fin (T ^ p)) := Finset.univ.filter fun ℓ ↦ ℓ.1 % 2 = par
  have hhalf_sum : oscSum T p h a b / 2 ≤ ∑ ℓ ∈ Fp, oscillation h (Icc (u ℓ) (v ℓ)) := by
    dsimp [Fp, par]; split_ifs with hle <;> linarith only [hsplit_sum, hle]
  let Kv : Fin (T ^ p) → ℕ := fun ℓ ↦ ⌊oscillation h (Icc (u ℓ) (v ℓ)) / εp⌋₊ + 1
  have hex_z : ∀ (ℓ : Fin (T ^ p)) (j : Fin (Kv ℓ)),
      ∃ z ∈ Icc (u ℓ) (v ℓ), h z = h (x_min ℓ) + (j.1 : ℝ) * εp := fun ℓ j ↦ by
    have hj_le : j.1 ≤ ⌊oscillation h (Icc (u ℓ) (v ℓ)) / εp⌋₊ := Nat.lt_succ_iff.mp j.isLt
    have hj_real : (j.1 : ℝ) ≤ oscillation h (Icc (u ℓ) (v ℓ)) / εp :=
      (Nat.cast_le.mpr hj_le).trans
        (Nat.floor_le (div_nonneg (oscillation_nonneg _ _) hεp_pos.le))
    have hy_lo : h (x_min ℓ) ≤ h (x_min ℓ) + (j.1 : ℝ) * εp :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hεp_pos.le)
    have hy_hi : h (x_min ℓ) + (j.1 : ℝ) * εp ≤ h (x_max ℓ) := by
      have hmul := (le_div_iff₀ hεp_pos).mp hj_real
      linarith only [hmul, hosc_eq ℓ]
    rcases le_total (x_min ℓ) (x_max ℓ) with hxm | hxm
    · obtain ⟨z, hz1, hz2⟩ := intermediate_value_Icc hxm
        (hh.mono ((Icc_subset_Icc (hx_min_mem ℓ).1 (hx_max_mem ℓ).2).trans (hJ_sub ℓ)))
        ⟨hy_lo, hy_hi⟩
      exact ⟨z, Icc_subset_Icc (hx_min_mem ℓ).1 (hx_max_mem ℓ).2 hz1, hz2⟩
    · obtain ⟨z, hz1, hz2⟩ := intermediate_value_Icc' hxm
        (hh.mono ((Icc_subset_Icc (hx_max_mem ℓ).1 (hx_min_mem ℓ).2).trans (hJ_sub ℓ)))
        ⟨hy_lo, hy_hi⟩
      exact ⟨z, Icc_subset_Icc (hx_max_mem ℓ).1 (hx_min_mem ℓ).2 hz1, hz2⟩
  let IdxV := Σ ℓ : Fp, Fin (Kv ℓ.1)
  let zf : IdxV → ℝ := fun idx ↦ (hex_z idx.1.1 idx.2).choose
  have hzf_mem : ∀ idx : IdxV, zf idx ∈ Icc (u idx.1.1) (v idx.1.1) :=
    fun idx ↦ (hex_z idx.1.1 idx.2).choose_spec.1
  have hzf_eq : ∀ idx : IdxV, h (zf idx) = h (x_min idx.1.1) + (idx.2.1 : ℝ) * εp :=
    fun idx ↦ (hex_z idx.1.1 idx.2).choose_spec.2
  have hgap_gen : ∀ ℓ₁ ℓ₂ : Fin (T ^ p), ℓ₁.1 + 2 ≤ ℓ₂.1 → v ℓ₁ + εp ≤ u ℓ₂ := by
    intro ℓ₁ ℓ₂ h12
    have h12_r : (ℓ₁.1 : ℝ) + 2 ≤ (ℓ₂.1 : ℝ) := by exact_mod_cast h12
    have hdiv : ((ℓ₁.1 : ℝ) + 2) / (T : ℝ) ^ p * (b - a) ≤
        (ℓ₂.1 : ℝ) / (T : ℝ) ^ p * (b - a) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h12_r hTp_pos.le) hba.le
    dsimp [u, v, εp]
    linarith only [hdiv,
      show ((ℓ₁.1 : ℝ) + 1) / (T : ℝ) ^ p * (b - a) + (b - a) / (T : ℝ) ^ p =
        ((ℓ₁.1 : ℝ) + 2) / (T : ℝ) ^ p * (b - a) by ring]
  let φ₂ : IdxV → ℝ × ℝ := fun idx ↦ (zf idx, h (zf idx))
  have hφ₂_sep : ∀ p₁ p₂ : IdxV, p₁ ≠ p₂ → εp / 2 < dist (φ₂ p₁) (φ₂ p₂) := by
    intro p₁ p₂ hne
    by_cases hℓ : p₁.1 = p₂.1
    · rcases p₁ with ⟨ℓ₁, j₁⟩; rcases p₂ with ⟨ℓ₂, j₂⟩
      dsimp only at hℓ; subst hℓ
      have hj_ne : j₁.1 ≠ j₂.1 := fun heq ↦ hne (by congr 1; exact Fin.ext heq)
      have hdiff1 : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hj_ne with hlt | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
          have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
          linarith only [this]
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
          have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
          linarith only [this]
      have hdy : εp ≤ |(φ₂ ⟨ℓ₁, j₁⟩).2 - (φ₂ ⟨ℓ₁, j₂⟩).2| := by
        change εp ≤ |h (zf ⟨ℓ₁, j₁⟩) - h (zf ⟨ℓ₁, j₂⟩)|
        rw [hzf_eq, hzf_eq, show h (x_min ℓ₁.1) + (j₁.1 : ℝ) * εp -
          (h (x_min ℓ₁.1) + (j₂.1 : ℝ) * εp) = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * εp by ring,
          abs_mul, abs_of_pos hεp_pos]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff1 hεp_pos.le
      rw [Prod.dist_eq, Real.dist_eq]
      exact lt_of_lt_of_le (half_lt_self hεp_pos) (hdy.trans (le_max_right _ _))
    · have hℓ_ne : p₁.1.1.1 ≠ p₂.1.1.1 := fun heq ↦ hℓ (Subtype.ext (Fin.ext heq))
      have hp1_par : p₁.1.1.1 % 2 = par := (Finset.mem_filter.mp p₁.1.2).2
      have hp2_par : p₂.1.1.1 % 2 = par := (Finset.mem_filter.mp p₂.1.2).2
      have hm1 := hzf_mem p₁
      have hm2 := hzf_mem p₂
      have hdx : εp ≤ |(φ₂ p₁).1 - (φ₂ p₂).1| := by
        change εp ≤ |zf p₁ - zf p₂|
        rcases lt_or_gt_of_ne hℓ_ne with hlt | hgt
        · have hgap := hgap_gen p₁.1.1 p₂.1.1 (by omega)
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [hm1.2, hm2.1, hgap, hεp_pos])]
          linarith only [hm1.2, hm2.1, hgap]
        · have hgap := hgap_gen p₂.1.1 p₁.1.1 (by omega)
          rw [abs_of_nonneg (by linarith only [hm2.2, hm1.1, hgap, hεp_pos])]
          linarith only [hm2.2, hm1.1, hgap]
      rw [Prod.dist_eq, Real.dist_eq]
      exact lt_of_lt_of_le (half_lt_self hεp_pos) (hdx.trans (le_max_left _ _))
  have hφ₂_inj : Function.Injective φ₂ := fun p₁ p₂ heq ↦ by
    by_contra hne
    have := hφ₂_sep p₁ p₂ hne; rw [heq, dist_self] at this; linarith only [this, hεp_pos]
  have hS_sep : Metric.IsSeparated (2 * ε : ℝ≥0) (range φ₂) := by
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
    have hp : p₁ ≠ p₂ := fun heq ↦ hne (congrArg φ₂ heq)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2ε_coe]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) (hφ₂_sep p₁ p₂ hp))).mpr
      (hφ₂_sep p₁ p₂ hp)
  have hS_sub : range φ₂ ⊆ A := by rintro _ ⟨idx, rfl⟩; exact ⟨hJ_sub idx.1.1 (hzf_mem idx), rfl⟩
  have hcard_le_Np : Fintype.card IdxV ≤ Np := by
    rw [← Nat.cast_le (α := ℕ∞), hNp_enat]
    calc (Fintype.card IdxV : ℕ∞) = (univ : Set IdxV).encard := by simp
      _ = (range φ₂).encard := by rw [← image_univ, hφ₂_inj.injOn.encard_image]
      _ ≤ Metric.packingNumber (2 * ε) A := hS_sep.encard_le_packingNumber hS_sub
      _ ≤ Metric.externalCoveringNumber ε A :=
          Metric.packingNumber_two_mul_le_externalCoveringNumber ε A
      _ ≤ Metric.coveringNumber ε A := Metric.externalCoveringNumber_le_coveringNumber ε A
  have hcard_ge : (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a)) ≤ (Fintype.card IdxV : ℝ) := by
    have hcard_eq : (Fintype.card IdxV : ℝ) = ∑ ℓ ∈ Fp, ((Kv ℓ : ℕ) : ℝ) := by
      dsimp [IdxV]; rw [Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      push_cast
      exact Finset.sum_attach Fp (fun ℓ ↦ (Kv ℓ : ℝ))
    rw [hcard_eq]
    calc (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a))
        = (oscSum T p h a b / 2) / εp := by
          dsimp [εp]; field_simp [hba.ne', hTp_pos.ne']
      _ ≤ (∑ ℓ ∈ Fp, oscillation h (Icc (u ℓ) (v ℓ))) / εp :=
          div_le_div_of_nonneg_right hhalf_sum hεp_pos.le
      _ = ∑ ℓ ∈ Fp, (oscillation h (Icc (u ℓ) (v ℓ)) / εp) := Finset.sum_div _ _ _
      _ ≤ ∑ ℓ ∈ Fp, ((Kv ℓ : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          dsimp [Kv]; push_cast
          exact (Nat.lt_floor_add_one (oscillation h (Icc (u ℓ) (v ℓ)) / εp)).le
  exact hcard_ge.trans (Nat.cast_le.mpr hcard_le_Np)

private lemma graph_coveringNumber_sandwich {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) (p : ℕ) :
    let Np :=
      (Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p))
        (graph h (Icc a b))).toNat
    min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p * (oscSum T p h a b + 1) ≤ (Np : ℝ) ∧
      (Np : ℝ) ≤ (16 / (b - a) + 4) * (T : ℝ) ^ p * (oscSum T p h a b + 1) := by
  intro Np
  have hba : 0 < b - a := sub_pos.mpr hab
  have hTp_pos : (0 : ℝ) < (T : ℝ) ^ p := by positivity
  have h_hi : (Np : ℝ) ≤ (16 / (b - a) + 4) * (T : ℝ) ^ p * (oscSum T p h a b + 1) :=
    graph_coveringNumber_upper hT hab hh p
  have h_horiz : (T : ℝ) ^ p / 2 ≤ (Np : ℝ) :=
    graph_coveringNumber_lower_horiz hT hab hh p
  have h_vert : (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a)) ≤ (Np : ℝ) :=
    graph_coveringNumber_lower_vert hT hab hh p
  have hmin_le : min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p * (oscSum T p h a b + 1) ≤
      (Np : ℝ) := by
    have havg :
        ((T : ℝ) ^ p / 2 + (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a))) / 2 ≤ (Np : ℝ) := by
      linarith only [h_horiz, h_vert]
    have h1 : min (1 / 4) (1 / (4 * (b - a))) ≤ 1 / 4 := min_le_left _ _
    have h2 : min (1 / 4) (1 / (4 * (b - a))) ≤ 1 / (4 * (b - a)) := min_le_right _ _
    have hosc_nn := oscSum_nonneg T p h a b
    have hsplit : min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p * (oscSum T p h a b + 1) ≤
        ((T : ℝ) ^ p / 2 + (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a))) / 2 := by
      have ha : min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p ≤ (T : ℝ) ^ p / 4 := by
        nlinarith only [h1, hTp_pos]
      have hb : min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p * oscSum T p h a b ≤
          1 / (4 * (b - a)) * (T : ℝ) ^ p * oscSum T p h a b := by
        gcongr
      calc min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p * (oscSum T p h a b + 1)
          = min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p * oscSum T p h a b +
              min (1 / 4) (1 / (4 * (b - a))) * (T : ℝ) ^ p := by ring
        _ ≤ 1 / (4 * (b - a)) * (T : ℝ) ^ p * oscSum T p h a b + (T : ℝ) ^ p / 4 := by
          linarith only [ha, hb]
        _ = ((T : ℝ) ^ p / 2 + (T : ℝ) ^ p * oscSum T p h a b / (2 * (b - a))) / 2 := by
            field_simp [hba.ne']; ring
    exact hsplit.trans havg
  exact ⟨hmin_le, h_hi⟩

private lemma tendsto_ofReal_const_div_mul_log {T : ℕ} (hT : 2 ≤ T) (C : ℝ) :
    Tendsto (fun p : ℕ ↦ ENNReal.ofReal (C / ((p : ℝ) * Real.log T))) atTop (𝓝 0) := by
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hreal : Tendsto (fun p : ℕ ↦ C / ((p : ℝ) * Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const hlogT tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal

private lemma graph_covering_log_asymptotic {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) :
    let Np : ℕ → ℕ := fun p ↦
      (Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p))
        (graph h (Icc a b))).toNat
    (∀ᶠ p in atTop,
      ENNReal.ofReal (Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T)) ≤
        (1 + ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))) +
          ENNReal.ofReal (|Real.log (16 / (b - a) + 4)| / ((p : ℝ) * Real.log T))) ∧
    (∀ᶠ p in atTop,
      1 + ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T)) ≤
        ENNReal.ofReal (Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T)) +
          ENNReal.ofReal (|Real.log (min (1 / 4) (1 / (4 * (b - a))))| /
            ((p : ℝ) * Real.log T))) := by
  intro Np
  let C_lo : ℝ := min (1 / 4) (1 / (4 * (b - a)))
  let C_hi : ℝ := 16 / (b - a) + 4
  have hba : 0 < b - a := sub_pos.mpr hab
  have hC_lo : 0 < C_lo := lt_min (by positivity) (by positivity)
  have hC_hi : 0 < C_hi := by positivity
  have hsnd := graph_coveringNumber_sandwich hT hab hh
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hdenom : 0 < (p : ℝ) * Real.log T := mul_pos hp_pos hlogT
    have hosc_pos : 0 < oscSum T p h a b + 1 := by linarith [oscSum_nonneg T p h a b]
    have hosc_ge1 : 1 ≤ oscSum T p h a b + 1 := by linarith [oscSum_nonneg T p h a b]
    have hlog_osc : 0 ≤ Real.log (oscSum T p h a b + 1) := Real.log_nonneg hosc_ge1
    have hup := (hsnd p).2
    rcases Nat.eq_zero_or_pos (Np p) with hN0 | hNpos
    · simp only [hN0, Nat.cast_zero, Real.log_zero, zero_div, ENNReal.ofReal_zero]
      exact zero_le
    · have hlog_le : Real.log (Np p : ℝ) ≤
          Real.log C_hi + (p : ℝ) * Real.log T + Real.log (oscSum T p h a b + 1) := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hNpos) hup
        rw [Real.log_mul (mul_pos hC_hi (pow_pos hTpos p)).ne' hosc_pos.ne',
          Real.log_mul hC_hi.ne' (pow_pos hTpos p).ne', Real.log_pow] at h1
        exact h1
      have hdiv : Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T) ≤
          (1 + Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T)) +
            |Real.log C_hi| / ((p : ℝ) * Real.log T) := by
        have hC_abs : Real.log C_hi ≤ |Real.log C_hi| := le_abs_self _
        have hsplit : (Real.log C_hi + (p : ℝ) * Real.log T + Real.log (oscSum T p h a b + 1)) /
            ((p : ℝ) * Real.log T) =
            1 + Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T) +
              Real.log C_hi / ((p : ℝ) * Real.log T) := by
          field_simp [hp_pos.ne', hlogT.ne']; ring
        calc Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T)
            ≤ (Real.log C_hi + (p : ℝ) * Real.log T + Real.log (oscSum T p h a b + 1)) /
                ((p : ℝ) * Real.log T) := div_le_div_of_nonneg_right hlog_le hdenom.le
          _ ≤ _ := by rw [hsplit]; gcongr
      calc ENNReal.ofReal (Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T))
          ≤ ENNReal.ofReal ((1 + Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T)) +
              |Real.log C_hi| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_le_ofReal hdiv
        _ ≤ ENNReal.ofReal (1 + Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T)) +
              ENNReal.ofReal (|Real.log C_hi| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_add_le
        _ = (1 + ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))) +
              ENNReal.ofReal (|Real.log C_hi| / ((p : ℝ) * Real.log T)) := by
            rw [ENNReal.ofReal_add zero_le_one (div_nonneg hlog_osc hdenom.le), ENNReal.ofReal_one]
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hdenom : 0 < (p : ℝ) * Real.log T := mul_pos hp_pos hlogT
    have hosc_pos : 0 < oscSum T p h a b + 1 := by linarith [oscSum_nonneg T p h a b]
    have hosc_ge1 : 1 ≤ oscSum T p h a b + 1 := by linarith [oscSum_nonneg T p h a b]
    have hlog_osc : 0 ≤ Real.log (oscSum T p h a b + 1) := Real.log_nonneg hosc_ge1
    have hlo := (hsnd p).1
    have hNp_pos : (0 : ℝ) < (Np p : ℝ) := lt_of_lt_of_le (by positivity) hlo
    have hlog_le : Real.log C_lo + (p : ℝ) * Real.log T + Real.log (oscSum T p h a b + 1) ≤
        Real.log (Np p : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hlo
      rw [Real.log_mul (mul_pos hC_lo (pow_pos hTpos p)).ne' hosc_pos.ne',
        Real.log_mul hC_lo.ne' (pow_pos hTpos p).ne', Real.log_pow] at h1
      exact h1
    have hdiv : 1 + Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T) ≤
        Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T) +
          |Real.log C_lo| / ((p : ℝ) * Real.log T) := by
      have hneg : -Real.log C_lo ≤ |Real.log C_lo| := neg_le_abs _
      have h1 : (p : ℝ) * Real.log T + Real.log (oscSum T p h a b + 1) ≤
          Real.log (Np p : ℝ) + |Real.log C_lo| := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hdenom.le
      rw [add_div, add_div, div_self hdenom.ne'] at h2
      linarith
    calc 1 + ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))
        = ENNReal.ofReal (1 + Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T)) := by
          rw [ENNReal.ofReal_add zero_le_one (div_nonneg hlog_osc hdenom.le), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T) +
            |Real.log C_lo| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_le_ofReal hdiv
      _ ≤ ENNReal.ofReal (Real.log (Np p : ℝ) / ((p : ℝ) * Real.log T)) +
            ENNReal.ofReal (|Real.log C_lo| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_add_le

private lemma graph_boxDim_log_reduction {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hh : ContinuousOn h (Icc a b)) :
    let N : ℝ → ℕ := fun ρ ↦
      (Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * ρ)) (graph h (Icc a b))).toNat
    let r : ℝ := (T : ℝ)⁻¹
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * ρ)) (graph h (Icc a b)) ≤ N ρ) ∧
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      ((N ρ : ℕ) : ℕ∞) ≤
        Metric.packingNumber (Real.toNNReal ((b - a) / 4 * ρ)) (graph h (Icc a b))) ∧
    (0 < r ∧ r < 1) ∧
    (∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁) := by
  intro N r
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc_pos : 0 < (b - a) / 4 := by positivity
  have hcov_ne : ∀ {ρ : ℝ}, 0 < ρ →
      Metric.coveringNumber (Real.toNNReal ((b - a) / 4 * ρ)) (graph h (Icc a b)) ≠ ⊤ :=
    fun hρ ↦ coveringNumber_ne_top_of_isCompact (isCompact_graph_Icc hh)
      (Real.toNNReal_pos.mpr (mul_pos hc_pos hρ))
  refine ⟨fun ρ hρ ↦ le_of_eq (ENat.natCast_toNat (hcov_ne hρ.1)).symm,
    fun ρ hρ ↦ ?_,
    ⟨inv_pos.mpr (by exact_mod_cast (by omega : 0 < T)),
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < T))⟩,
    fun ρ₁ ρ₂ hρ₁ h₁₂ _ ↦ ?_⟩
  · rw [ENat.natCast_toNat (hcov_ne hρ.1)]
    exact Metric.coveringNumber_le_packingNumber _ _
  · rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (hcov_ne (lt_of_lt_of_le hρ₁ h₁₂)),
      ENat.natCast_toNat (hcov_ne hρ₁)]
    exact Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal (by gcongr))

/-- **Lemma `lem:box-dim-new-x1`, equation `eq:box-dim-cal-tmp-3`** (`L969`):
exact lower box dimension of the graph of a continuous function on `[a, b]` via oscillation sums. -/
theorem lowerBoxDim_graph_eq {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) :
    Metric.lowerBoxDim (graph h (Icc a b)) =
      1 + liminf (fun p : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))) atTop := by
  have hc_pos : 0 < (b - a) / 4 := by linarith
  obtain ⟨hlo, hhi, ⟨hr0, hr1⟩, hanti⟩ := graph_boxDim_log_reduction hT hab hh
  rw [Metric.lowerBoxDim_eq_liminf_log_div_neg_log (isBounded_graph_Icc hh)
      hc_pos hc_pos zero_lt_one hlo hhi,
    Metric.liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hanti]
  simp only [Real.log_inv, neg_neg]
  obtain ⟨hle1, hle2⟩ := graph_covering_log_asymptotic hT hab hh
  refine le_antisymm ?_ ?_
  · refine (liminf_le_liminf_of_eventually_add_tendsto_zero hle1
      (tendsto_ofReal_const_div_mul_log hT _)).trans_eq (one_add_liminf_eq _).symm
  · rw [one_add_liminf_eq]
    exact liminf_le_liminf_of_eventually_add_tendsto_zero hle2
      (tendsto_ofReal_const_div_mul_log hT _)

/-- **Lemma `lem:box-dim-new-x1`, equation `eq:box-dim-cal-tmp-4`** (`L970`):
exact upper box dimension of the graph of a continuous function on `[a, b]` via oscillation sums. -/
theorem upperBoxDim_graph_eq {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) :
    Metric.upperBoxDim (graph h (Icc a b)) =
      1 + limsup (fun p : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))) atTop := by
  have hc_pos : 0 < (b - a) / 4 := by linarith
  obtain ⟨hlo, hhi, ⟨hr0, hr1⟩, hanti⟩ := graph_boxDim_log_reduction hT hab hh
  rw [Metric.upperBoxDim_eq_limsup_log_div_neg_log (isBounded_graph_Icc hh)
      hc_pos hc_pos zero_lt_one hlo hhi,
    Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hanti]
  simp only [Real.log_inv, neg_neg]
  obtain ⟨hle1, hle2⟩ := graph_covering_log_asymptotic hT hab hh
  refine le_antisymm ?_ ?_
  · refine (limsup_le_limsup_of_eventually_add_tendsto_zero hle1
      (tendsto_ofReal_const_div_mul_log hT _)).trans_eq (one_add_limsup_eq _).symm
  · rw [one_add_limsup_eq]
    exact limsup_le_limsup_of_eventually_add_tendsto_zero hle2
      (tendsto_ofReal_const_div_mul_log hT _)

/-- Upper box dimension of the graph of any continuous function on `[a, b]` ($a < b$) is $\le 2$. -/
theorem upperBoxDim_graph_le_two {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) :
    Metric.upperBoxDim (graph h (Icc a b)) ≤ 2 := by
  rw [upperBoxDim_graph_eq (T := 2) le_rfl hab hh]
  have hev : ∀ᶠ p : ℕ in atTop,
      ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2)) ≤
        1 + ENNReal.ofReal (Real.log (oscillation h (Icc a b) + 1) / ((p : ℝ) * Real.log 2)) := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hdenom : 0 < (p : ℝ) * Real.log 2 := mul_pos hp_pos hlog2
    have hosc_le : oscSum 2 p h a b ≤ (2 : ℝ) ^ p * oscillation h (Icc a b) := by
      rw [oscSum_def]
      calc ∑ ℓ : Fin (2 ^ p), oscillation h
            (Icc (a + (ℓ.1 : ℝ) / (2 ^ p : ℝ) * (b - a))
                 (a + ((ℓ.1 : ℝ) + 1) / (2 ^ p : ℝ) * (b - a)))
          ≤ ∑ _ℓ : Fin (2 ^ p), oscillation h (Icc a b) :=
            Finset.sum_le_sum fun ℓ _ ↦
              oscillation_mono isCompact_Icc hh (grid_Icc_subset_Icc zero_lt_two hab.le ℓ)
        _ = (2 : ℝ) ^ p * oscillation h (Icc a b) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]; norm_num
    have h1 : oscSum 2 p h a b + 1 ≤ (2 : ℝ) ^ p * (oscillation h (Icc a b) + 1) := by
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ one_le_two
      linarith
    have hosc_pos : 0 < oscSum 2 p h a b + 1 := by linarith [oscSum_nonneg 2 p h a b]
    have hM_pos : 0 < oscillation h (Icc a b) + 1 := by linarith [oscillation_nonneg h (Icc a b)]
    have hlog_le := Real.log_le_log hosc_pos h1
    rw [Real.log_mul (pow_pos two_pos p).ne' hM_pos.ne', Real.log_pow] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hdenom.le
    rw [add_div, div_self hdenom.ne'] at hdiv
    have hM_nn : 0 ≤ Real.log (oscillation h (Icc a b) + 1) / ((p : ℝ) * Real.log 2) :=
      div_nonneg (Real.log_nonneg (by linarith [oscillation_nonneg h (Icc a b)])) hdenom.le
    calc ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2))
        ≤ ENNReal.ofReal (1 + Real.log (oscillation h (Icc a b) + 1) / ((p : ℝ) * Real.log 2)) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = 1 + ENNReal.ofReal (Real.log (oscillation h (Icc a b) + 1) / ((p : ℝ) * Real.log 2)) := by
          rw [ENNReal.ofReal_add zero_le_one hM_nn, ENNReal.ofReal_one]
  have hsup1 : limsup (fun p : ℕ ↦
      ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2))) atTop ≤ 1 := by
    have htend : Tendsto (fun p : ℕ ↦
        (1 : ℝ≥0∞) + ENNReal.ofReal (Real.log (oscillation h (Icc a b) + 1) /
          ((p : ℝ) * Real.log 2))) atTop (𝓝 1) := by
      simpa only [add_zero, Nat.cast_ofNat] using
        tendsto_const_nhds.add (tendsto_ofReal_const_div_mul_log le_rfl _)
    exact (limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans_eq
      htend.limsup_eq
  calc (1 : ℝ≥0∞) + limsup (fun p : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2))) atTop
      ≤ 1 + 1 := add_le_add le_rfl hsup1
    _ = 2 := one_add_one_eq_two

/-- **Lemma `lem:osci-box-dim`, equation `eq:boxx1`** (`L1005-L1030`):
two-sided exponential growth bounds for $O_{T, p}(h, [a, b]) + 1$ in terms of the lower and
upper box dimensions of $\Gamma h|_{[a, b]}$. -/
theorem exists_oscSum_bounds_of_boxDim {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ p : ℕ, 1 ≤ p →
      c⁻¹ * (T : ℝ) ^ ((p : ℝ) * ((Metric.lowerBoxDim (graph h (Icc a b))).toReal - 1 - ε)) ≤
        oscSum T p h a b + 1 ∧
      oscSum T p h a b + 1 ≤
        c * (T : ℝ) ^ ((p : ℝ) * ((Metric.upperBoxDim (graph h (Icc a b))).toReal - 1 + ε)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h1_lo : 1 ≤ Metric.lowerBoxDim (graph h (Icc a b)) := one_le_lowerBoxDim_graph h hab
  have h_le : Metric.lowerBoxDim (graph h (Icc a b)) ≤ Metric.upperBoxDim (graph h (Icc a b)) :=
    Metric.lowerBoxDim_le_upperBoxDim _
  have h_hi2 : Metric.upperBoxDim (graph h (Icc a b)) ≤ 2 := upperBoxDim_graph_le_two hab hh
  have hne_lo : Metric.lowerBoxDim (graph h (Icc a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (h_le.trans h_hi2)
  have hne_hi : Metric.upperBoxDim (graph h (Icc a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) h_hi2
  set d_lo := (Metric.lowerBoxDim (graph h (Icc a b))).toReal
  set d_hi := (Metric.upperBoxDim (graph h (Icc a b))).toReal
  have hd_lo1 : 1 ≤ d_lo := by
    simpa [d_lo] using ENNReal.toReal_mono hne_lo h1_lo
  have hd_hi1 : 1 ≤ d_hi := by
    simpa [d_hi] using ENNReal.toReal_mono hne_hi (h1_lo.trans h_le)
  let L := liminf (fun p : ℕ ↦
    ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))) atTop
  let U := limsup (fun p : ℕ ↦
    ENNReal.ofReal (Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T))) atTop
  have hL_eq : L = ENNReal.ofReal (d_lo - 1) := by
    have h1L : 1 + L = ENNReal.ofReal d_lo :=
      (lowerBoxDim_graph_eq hT hab hh).symm.trans (ENNReal.ofReal_toReal hne_lo).symm
    have h1_eq : (1 : ℝ≥0∞) + ENNReal.ofReal (d_lo - 1) = ENNReal.ofReal d_lo := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hd_lo1),
        add_sub_cancel]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h1L.trans h1_eq.symm)
  have hU_eq : U = ENNReal.ofReal (d_hi - 1) := by
    have h1U : 1 + U = ENNReal.ofReal d_hi :=
      (upperBoxDim_graph_eq hT hab hh).symm.trans (ENNReal.ofReal_toReal hne_hi).symm
    have h1_eq : (1 : ℝ≥0∞) + ENNReal.ofReal (d_hi - 1) = ENNReal.ofReal d_hi := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hd_hi1),
        add_sub_cancel]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h1U.trans h1_eq.symm)
  have hlo_ev : ∃ P₁ : ℕ, ∀ p ≥ P₁, 1 ≤ p →
      (T : ℝ) ^ ((p : ℝ) * (d_lo - 1 - ε)) ≤ oscSum T p h a b + 1 := by
    by_cases hnonpos : d_lo - 1 - ε ≤ 0
    · refine ⟨1, fun p _ _ ↦ ?_⟩
      exact (Real.rpow_le_one_of_one_le_of_nonpos hT1
        (mul_nonpos_of_nonneg_of_nonpos p.cast_nonneg hnonpos)).trans
        (by linarith [oscSum_nonneg T p h a b])
    · push Not at hnonpos
      have hlt : ENNReal.ofReal (d_lo - 1 - ε) < L := by
        rw [hL_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlt (by isBoundedDefault))
      refine ⟨P₁, fun p hp hp1 ↦ ?_⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) * Real.log T := mul_pos (Nat.cast_pos.mpr hp1) hlogT
      have hlt_p := hP₁ p hp
      have hdiv_lt : d_lo - 1 - ε < Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T) := by
        by_contra! hle
        exact hlt_p.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hlog_lt : Real.log ((T : ℝ) ^ ((p : ℝ) * (d_lo - 1 - ε))) <
          Real.log (oscSum T p h a b + 1) := by
        rw [Real.log_rpow hTpos]; linarith [(lt_div_iff₀ hp_pos).mp hdiv_lt]
      exact ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hTpos _)
        (by linarith [oscSum_nonneg T p h a b])).mp hlog_lt).le
  have hhi_ev : ∃ P₂ : ℕ, ∀ p ≥ P₂, 1 ≤ p →
      oscSum T p h a b + 1 ≤ (T : ℝ) ^ ((p : ℝ) * (d_hi - 1 + ε)) := by
    have hlt : U < ENNReal.ofReal (d_hi - 1 + ε) := by
      rw [hU_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨P₂, hP₂⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt (by isBoundedDefault))
    refine ⟨P₂, fun p hp hp1 ↦ ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) * Real.log T := mul_pos (Nat.cast_pos.mpr hp1) hlogT
    have hlt_p := hP₂ p hp
    have hdiv_lt : Real.log (oscSum T p h a b + 1) / ((p : ℝ) * Real.log T) < d_hi - 1 + ε := by
      by_contra! hge
      exact hlt_p.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hlog_lt : Real.log (oscSum T p h a b + 1) <
        Real.log ((T : ℝ) ^ ((p : ℝ) * (d_hi - 1 + ε))) := by
      rw [Real.log_rpow hTpos]; linarith [(div_lt_iff₀ hp_pos).mp hdiv_lt]
    exact ((Real.log_lt_log_iff (by linarith [oscSum_nonneg T p h a b])
      (Real.rpow_pos_of_pos hTpos _)).mp hlog_lt).le
  obtain ⟨P₁, hP₁⟩ := hlo_ev
  obtain ⟨P₂, hP₂⟩ := hhi_ev
  let P := max P₁ P₂
  let ratio : ℕ → ℝ := fun p ↦
    max ((T : ℝ) ^ ((p : ℝ) * (d_lo - 1 - ε)) / (oscSum T p h a b + 1))
        ((oscSum T p h a b + 1) / (T : ℝ) ^ ((p : ℝ) * (d_hi - 1 + ε)))
  let c : ℝ := max 1 (∑ p ∈ Finset.range P, ratio p)
  have hratio_nn : ∀ p : ℕ, 0 ≤ ratio p := fun p ↦ by
    dsimp [ratio]; exact le_max_of_le_left (by positivity [oscSum_nonneg T p h a b])
  have hc_ge1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge1
  refine ⟨c, hc_pos, fun p hp1 ↦ ?_⟩
  have hosc_pos : 0 < oscSum T p h a b + 1 := by linarith [oscSum_nonneg T p h a b]
  by_cases hpP : p < P
  · have hratio_le : ratio p ≤ c :=
      (Finset.single_le_sum (fun q _ ↦ hratio_nn q) (Finset.mem_range.mpr hpP)).trans
        (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · have h1 := (div_le_iff₀ hosc_pos).mp ((le_max_left _ _).trans hratio_le)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h2
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hTpos _)).mp ((le_max_right _ _).trans hratio_le)
  · have hp_ge : P ≤ p := not_lt.mp hpP
    have hc_inv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc_ge1
    refine ⟨?_, ?_⟩
    · calc c⁻¹ * (T : ℝ) ^ ((p : ℝ) * (d_lo - 1 - ε))
          ≤ 1 * (T : ℝ) ^ ((p : ℝ) * (d_lo - 1 - ε)) :=
            mul_le_mul_of_nonneg_right hc_inv (Real.rpow_pos_of_pos hTpos _).le
        _ ≤ oscSum T p h a b + 1 := by
            rw [one_mul]; exact hP₁ p ((le_max_left P₁ P₂).trans hp_ge) hp1
    · calc oscSum T p h a b + 1
          ≤ 1 * (T : ℝ) ^ ((p : ℝ) * (d_hi - 1 + ε)) := by
            rw [one_mul]; exact hP₂ p ((le_max_right P₁ P₂).trans hp_ge) hp1
        _ ≤ c * (T : ℝ) ^ ((p : ℝ) * (d_hi - 1 + ε)) :=
            mul_le_mul_of_nonneg_right hc_ge1 (Real.rpow_pos_of_pos hTpos _).le

end GraphBoxDimension

end Papers.arxiv_2510_02754
