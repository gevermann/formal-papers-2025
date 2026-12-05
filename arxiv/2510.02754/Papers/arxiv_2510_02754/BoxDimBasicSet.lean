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

public import Papers.arxiv_2510_02754.BoxDimUpperVec

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Box Dimension on Basic Sets via Oscillation Vectors

Formalizes Lemma `lem:box-def-3` (`RFIF-JLLR-1002.tex`, `L1351-L1388`): exact lower and upper
box-counting dimension formulas for $\Gamma f|_{B_{r, k}}$ ($k = m + 1$) in terms of the $\ell^1$
norm $\|V(f, r, k, p)\|_1$ of the restricted oscillation vector.

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.lowerBoxDim_graph_basicSet_eq` (`eq:vec-dim-pass-1`)
- `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_basicSet_eq` (`eq:vec-dim-pass-2`)

## Source correspondence

- `RFIF-JLLR-1002.tex`: Section 5.2 (`L1351-L1388`), `lem:box-def-3`.
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace GenAffineRFIF

section BasicSetBoxDim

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

private lemma encard_biUnion_le {X α : Type*} (S : Finset α) (G : α → Set X) :
    (⋃ i ∈ S, G i).encard ≤ ∑ i ∈ S, (G i).encard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (encard_union_le _ _).trans (add_le_add le_rfl ih)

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

private lemma coveringNumber_graph_Icc_le {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ}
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
  have hεp_pos : 0 < εp := div_pos hba hTp_pos
  let δ : ℝ := εp / 4
  have hδ_pos : 0 < δ := by positivity
  have hscale : (b - a) / 4 * (T : ℝ)⁻¹ ^ p = δ := by dsimp [δ, εp]; rw [inv_pow]; ring
  let ε : ℝ≥0 := Real.toNNReal ((b - a) / 4 * (T : ℝ)⁻¹ ^ p)
  have hε_pos : 0 < ε := Real.toNNReal_pos.mpr (hscale ▸ hδ_pos)
  have hε_coe : (ε : ℝ) = δ := by rw [← hscale, Real.coe_toNNReal _ (hscale ▸ hδ_pos.le)]
  have hNp_enat : ((Metric.coveringNumber ε A).toNat : ℕ∞) = Metric.coveringNumber ε A :=
    ENat.natCast_toNat (coveringNumber_ne_top_of_isCompact (isCompact_graph_Icc hh) hε_pos)
  let Np := (Metric.coveringNumber ε A).toNat
  change (Np : ℝ) ≤ (16 / (b - a) + 4) * (T : ℝ) ^ p * (oscSum T p h a b + 1)
  let u : Fin (T ^ p) → ℝ := fun ℓ ↦ a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a)
  let v : Fin (T ^ p) → ℝ := fun ℓ ↦ a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)
  have huv_sub : ∀ ℓ : Fin (T ^ p), v ℓ - u ℓ = εp := fun ℓ ↦ by dsimp [u, v, εp]; ring
  have hJ_sub : ∀ ℓ : Fin (T ^ p), Icc (u ℓ) (v ℓ) ⊆ Icc a b :=
    fun ℓ ↦ grid_Icc_subset_Icc hTpos hab.le ℓ
  have hex : ∀ ℓ : Fin (T ^ p), ∃ x_min ∈ Icc (u ℓ) (v ℓ), ∃ x_max ∈ Icc (u ℓ) (v ℓ),
      IsMinOn h (Icc (u ℓ) (v ℓ)) x_min ∧ IsMaxOn h (Icc (u ℓ) (v ℓ)) x_max ∧
        oscillation h (Icc (u ℓ) (v ℓ)) = h x_max - h x_min := fun ℓ ↦
    oscillation_Icc_eq_sub_min_max (by linarith [huv_sub ℓ, hεp_pos]) (hh.mono (hJ_sub ℓ))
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
    simp only [pt, hne, ↓reduceDIte]; exact hne.some_mem.1
  have hD_cov : Metric.IsCover ε A D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro q hqA
    obtain ⟨hx_mem, hy_eq⟩ := (mem_graph_iff).mp hqA
    obtain ⟨ℓ, hqℓ⟩ := exists_mem_grid_Icc hTpos p hab hx_mem
    have h4 : q.1 - u ℓ ≤ (4 : ℕ) * δ := by
      have := huv_sub ℓ; dsimp [δ] at *; linarith only [this, hqℓ.2]
    obtain ⟨s, hs1, hs2⟩ :=
      exists_mem_subinterval_fin (by omega : 0 < 4) hδ_pos (sub_nonneg.mpr hqℓ.1) h4
    let t_nat : ℕ := ⌊(h q.1 - h (x_min ℓ)) / δ⌋₊
    have ht_nonneg : 0 ≤ (h q.1 - h (x_min ℓ)) / δ :=
      div_nonneg (sub_nonneg.mpr (hmin ℓ hqℓ)) hδ_pos.le
    have ht_le : t_nat ≤ ⌊oscillation h (Icc (u ℓ) (v ℓ)) / δ⌋₊ := by
      refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hδ_pos.le)
      rw [hosc_eq ℓ]; exact sub_le_sub_right (hmax ℓ hqℓ) _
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
    have hx_lo : -δ ≤ q.1 - (pt idx).1 := by
      have h1 := hq_box.2.1; have h2 := hpt_box.2.2.1; rw [add_mul, one_mul] at h2; linarith
    have hx_hi : q.1 - (pt idx).1 ≤ δ := by
      have h1 := hq_box.2.2.1; have h2 := hpt_box.2.1; rw [add_mul, one_mul] at h1; linarith
    have hy_lo : -δ ≤ h q.1 - h (pt idx).1 := by
      have h1 := hq_box.2.2.2.1; have h2 := hpt_box.2.2.2.2; rw [add_mul, one_mul] at h2; linarith
    have hy_hi : h q.1 - h (pt idx).1 ≤ δ := by
      have h1 := hq_box.2.2.2.2; have h2 := hpt_box.2.2.2.1; rw [add_mul, one_mul] at h1; linarith
    rw [Metric.mem_closedBall, Prod.dist_eq, hε_coe, max_le_iff]
    exact ⟨by rw [Real.dist_eq, abs_le]; exact ⟨hx_lo, hx_hi⟩,
      by rw [hy_eq, hpt_y, Real.dist_eq, abs_le]; exact ⟨hy_lo, hy_hi⟩⟩
  have hNp_le_card : Np ≤ Fintype.card Idx := by
    rw [← Nat.cast_le (α := ℕ∞), hNp_enat]
    refine (hD_cov.coveringNumber_le_encard hD_sub).trans ((encard_image_le pt _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr (Finset.card_le_univ F)
  have hcard_eq : (Fintype.card Idx : ℝ) =
      ∑ ℓ : Fin (T ^ p), 4 * ((⌊oscillation h (Icc (u ℓ) (v ℓ)) / δ⌋₊ : ℝ) + 1) := by
    dsimp [Idx]; rw [Fintype.card_sigma]; push_cast
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast [K]; ring
  have hle_sum : (Fintype.card Idx : ℝ) ≤
      ∑ ℓ : Fin (T ^ p), (4 * (oscillation h (Icc (u ℓ) (v ℓ)) / δ) + 4) := by
    rw [hcard_eq]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    linarith [Nat.floor_le (div_nonneg (oscillation_nonneg h (Icc (u ℓ) (v ℓ))) hδ_pos.le)]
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
    linarith
  exact hNp_real.trans hsplit

private lemma isCompact_graph_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    IsCompact (graph g.toRFIFData.rfifFun (g.basicSet r k)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x, g.toRFIFData.rfifFun x)) (g.basicSet r k) :=
    continuousOn_id.prodMk (g.toRFIFData.continuousOn_rfifFun.mono (g.basicSet_subset_total r k))
  rw [graph_eq_image]
  exact (g.isCompact_basicSet r k).image_of_continuousOn hcont

private noncomputable def basicSetCovCount (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m p : ℕ) : ℕ :=
  (Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * (g.period r : ℝ)⁻¹ ^ p))
    (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)))).toNat

private noncomputable def gridOscVecSum (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m p : ℕ) : ℝ :=
  ∑ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))), g.gridOscVec r m p i

private lemma basicSetCovCount_natCast (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ) :
    ((basicSetCovCount g r m p : ℕ) : ℕ∞) =
      Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * (g.period r : ℝ)⁻¹ ^ p))
        (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) := by
  have hL₀ : 0 < g.gridLen r m := g.gridLen_pos r m
  have hTpos : (0 : ℝ) < (g.period r : ℝ) := by positivity [g.period_pos r]
  have hε : 0 < Real.toNNReal (g.gridLen r m / 4 * (g.period r : ℝ)⁻¹ ^ p) :=
    Real.toNNReal_pos.mpr (by positivity)
  exact ENat.natCast_toNat (coveringNumber_ne_top_of_isCompact (isCompact_graph_basicSet g r _) hε)

private lemma basicSet_covering_upper_at_p (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (Fcard : ℕ)
    (hF_encard : (g.basicSet r (m + 1) \ ⋃₀ g.basicIntervalSet r (m + 1)).encard ≤ Fcard) :
    (basicSetCovCount g r m p : ℝ) ≤
      ((16 / g.gridLen r m + 4) * (((g.thetaSet r m).card : ℝ) + 1) + (Fcard : ℝ)) *
        (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) := by
  classical
  let Fset := g.basicSet r (m + 1) \ ⋃₀ g.basicIntervalSet r (m + 1)
  let C_hi : ℝ := (16 / g.gridLen r m + 4) * (((g.thetaSet r m).card : ℝ) + 1) + (Fcard : ℝ)
  change (basicSetCovCount g r m p : ℝ) ≤
    C_hi * (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1)
  have hL₀ : 0 < g.gridLen r m := g.gridLen_pos r m
  have hT2 : 2 ≤ g.period r := g.two_le_period r
  have hTp_pos : (0 : ℝ) < (g.period r : ℝ) ^ p := by positivity [g.period_pos r]
  let ε : ℝ≥0 := Real.toNNReal (g.gridLen r m / 4 * (g.period r : ℝ)⁻¹ ^ p)
  have hε_pos : 0 < ε := Real.toNNReal_pos.mpr (by positivity)
  have hNp_enat : ((basicSetCovCount g r m p : ℕ) : ℕ∞) =
      Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) :=
    basicSetCovCount_natCast g r m p
  have hS_nn : 0 ≤ gridOscVecSum g r m p :=
    Finset.sum_nonneg fun i _ ↦ g.gridOscVec_nonneg r m p i
  have hS_eq : gridOscVecSum g r m p = ∑ i ∈ g.thetaSet r m, g.gridOscSum r m p i := by
    dsimp only [gridOscVecSum]
    exact Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ g.gridOscVec_apply r m p i
  have hB_cov : graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)) ⊆
      (⋃ i ∈ g.thetaSet r m, graph g.toRFIFData.rfifFun (g.gridInterval r m i)) ∪
        graph g.toRFIFData.rfifFun Fset := by
    rintro ⟨x, y⟩ ⟨hxB, hy⟩
    change x ∈ g.basicSet r (m + 1) at hxB
    change y = g.toRFIFData.rfifFun x at hy
    subst hy
    by_cases hxU : x ∈ ⋃₀ g.basicIntervalSet r (m + 1)
    · left
      rw [g.sUnion_basicIntervalSet_succ r m] at hxU
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
      exact mem_iUnion₂.mpr ⟨i, hi, hxi, rfl⟩
    · right; exact ⟨⟨hxB, hxU⟩, rfl⟩
  have hF_encard' : (graph g.toRFIFData.rfifFun Fset).encard ≤ (Fcard : ℕ∞) := by
    calc (graph g.toRFIFData.rfifFun Fset).encard
        = ((fun x ↦ (x, g.toRFIFData.rfifFun x)) '' Fset).encard := by rw [graph_eq_image]
      _ ≤ Fset.encard := encard_image_le _ _
      _ ≤ (Fcard : ℕ∞) := hF_encard
  have hi_ne : ∀ i ∈ g.thetaSet r m,
      Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i)) ≠ ⊤ :=
    fun i _ ↦ by
      have hsub_tot : g.gridInterval r m i ⊆ g.totalInterval :=
        (g.gridInterval_subset_subinterval r m i).trans (g.subinterval_subset_total _)
      have hc : ContinuousOn g.toRFIFData.rfifFun (Icc (g.gridLeft r m i) (g.gridRight r m i)) :=
        g.toRFIFData.continuousOn_rfifFun.mono (g.gridInterval_eq_Icc r m i ▸ hsub_tot)
      rw [g.gridInterval_eq_Icc]
      exact coveringNumber_ne_top_of_isCompact (isCompact_graph_Icc hc) hε_pos
  have hcov_sum : Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
      (∑ i ∈ g.thetaSet r m,
          Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))) +
        (Fcard : ℕ∞) := by
    let Ccov : Set (ℝ × ℝ) :=
      (⋃ i ∈ g.thetaSet r m,
          Metric.minimalCover ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))) ∪
        graph g.toRFIFData.rfifFun Fset
    have hC_sub : Ccov ⊆ graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)) := by
      rintro q (hq | hq)
      · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp hq
        have hq_i := Metric.minimalCover_subset hqi
        exact ⟨(g.mem_thetaSet_iff_subset_basicSet r m i).mp hi hq_i.1, hq_i.2⟩
      · exact ⟨hq.1.1, hq.2⟩
    have hC_cov :
        Metric.IsCover ε (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) Ccov := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro q hq
      rcases hB_cov hq with hU | hF
      · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp hU
        have hmc := Metric.isCover_minimalCover (hi_ne i hi)
        rw [Metric.isCover_iff_subset_iUnion_closedBall] at hmc
        obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.mp (hmc hqi)
        exact mem_iUnion₂.mpr ⟨y, Or.inl (mem_iUnion₂.mpr ⟨i, hi, hy⟩), hqy⟩
      · exact mem_iUnion₂.mpr ⟨q, Or.inr hF, Metric.mem_closedBall_self (NNReal.coe_nonneg ε)⟩
    have hC_encard : Ccov.encard ≤
        (∑ i ∈ g.thetaSet r m,
            Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))) +
          (Fcard : ℕ∞) := by
      have hU_le :
          (⋃ i ∈ g.thetaSet r m,
              Metric.minimalCover ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).encard ≤
            ∑ i ∈ g.thetaSet r m,
              Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i)) := by
        refine (encard_biUnion_le (g.thetaSet r m) _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        exact (Metric.encard_minimalCover (hi_ne i hi)).le
      exact (encard_union_le _ _).trans (add_le_add hU_le hF_encard')
    exact (hC_cov.coveringNumber_le_encard hC_sub).trans hC_encard
  have hcov_eq :
      (((∑ i ∈ g.thetaSet r m,
            (Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat) +
          Fcard : ℕ) : ℕ∞) =
        (∑ i ∈ g.thetaSet r m,
            Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))) +
          (Fcard : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_sum]
    have hs : ∑ i ∈ g.thetaSet r m,
          ((Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat :
            ℕ∞) =
        ∑ i ∈ g.thetaSet r m,
          Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i)) :=
      Finset.sum_congr rfl fun i hi ↦ ENat.natCast_toNat (hi_ne i hi)
    rw [hs]
  have hcov_nat : basicSetCovCount g r m p ≤
      (∑ i ∈ g.thetaSet r m,
        (Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat) +
        Fcard := by
    rw [← Nat.cast_le (α := ℕ∞), hNp_enat, hcov_eq]
    exact hcov_sum
  have hcov_real : (basicSetCovCount g r m p : ℝ) ≤
      (∑ i ∈ g.thetaSet r m,
        ((Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat : ℝ)) +
        (Fcard : ℝ) := by exact_mod_cast hcov_nat
  have hi_bd : ∀ i ∈ g.thetaSet r m,
      ((Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat : ℝ) ≤
        (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p * (g.gridOscSum r m p i + 1) :=
    fun i _ ↦ by
      have hsub_tot : g.gridInterval r m i ⊆ g.totalInterval :=
        (g.gridInterval_subset_subinterval r m i).trans (g.subinterval_subset_total _)
      have hc : ContinuousOn g.toRFIFData.rfifFun (Icc (g.gridLeft r m i) (g.gridRight r m i)) :=
        g.toRFIFData.continuousOn_rfifFun.mono (g.gridInterval_eq_Icc r m i ▸ hsub_tot)
      have hbd := coveringNumber_graph_Icc_le hT2 (g.gridLeft_lt_gridRight r m i) hc p
      rw [g.gridRight_sub_gridLeft] at hbd
      rw [g.gridInterval_eq_Icc, g.gridOscSum_def]
      exact hbd
  have hsum_bd : ∑ i ∈ g.thetaSet r m,
        ((Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat : ℝ) ≤
      (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
        (gridOscVecSum g r m p + ((g.thetaSet r m).card : ℝ)) := by
    calc ∑ i ∈ g.thetaSet r m,
          ((Metric.coveringNumber ε (graph g.toRFIFData.rfifFun (g.gridInterval r m i))).toNat : ℝ)
        ≤ ∑ i ∈ g.thetaSet r m,
            (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p * (g.gridOscSum r m p i + 1) :=
          Finset.sum_le_sum hi_bd
      _ = (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
            (∑ i ∈ g.thetaSet r m, (g.gridOscSum r m p i + 1)) := by
          rw [← Finset.mul_sum]
      _ = (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
            (gridOscVecSum g r m p + ((g.thetaSet r m).card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS_eq]
  have hS_plus : gridOscVecSum g r m p + ((g.thetaSet r m).card : ℝ) ≤
      (((g.thetaSet r m).card : ℝ) + 1) * (gridOscVecSum g r m p + 1) := by
    have : 0 ≤ ((g.thetaSet r m).card : ℝ) * gridOscVecSum g r m p :=
      mul_nonneg (Nat.cast_nonneg _) hS_nn
    linarith
  have hTp_ge1 : (1 : ℝ) ≤ (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) := by
    have h1 : (1 : ℝ) ≤ (g.period r : ℝ) ^ p :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ g.period r))
    nlinarith
  have hF_bd : (Fcard : ℝ) ≤ (Fcard : ℝ) * (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hTp_ge1 (Nat.cast_nonneg (α := ℝ) Fcard)
    rwa [mul_one, ← mul_assoc] at h1
  have hterm1 : (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
        (gridOscVecSum g r m p + ((g.thetaSet r m).card : ℝ)) ≤
      (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
        ((((g.thetaSet r m).card : ℝ) + 1) * (gridOscVecSum g r m p + 1)) :=
    mul_le_mul_of_nonneg_left hS_plus (by positivity)
  calc (basicSetCovCount g r m p : ℝ)
      ≤ (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
          (gridOscVecSum g r m p + ((g.thetaSet r m).card : ℝ)) +
          (Fcard : ℝ) := hcov_real.trans (add_le_add hsum_bd le_rfl)
    _ ≤ (16 / g.gridLen r m + 4) * (g.period r : ℝ) ^ p *
          ((((g.thetaSet r m).card : ℝ) + 1) * (gridOscVecSum g r m p + 1)) +
          (Fcard : ℝ) * (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) :=
        add_le_add hterm1 hF_bd
    _ = C_hi * (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) := by dsimp only [C_hi]; ring

private lemma basicSet_covering_upper (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ p : ℕ,
      (basicSetCovCount g r m p : ℝ) ≤
        C_hi * (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) := by
  have hL₀ : 0 < g.gridLen r m := g.gridLen_pos r m
  have hF_fin := g.finite_basicSet_diff_sUnion_basicIntervalSet r (m + 1)
  refine ⟨(16 / g.gridLen r m + 4) * (((g.thetaSet r m).card : ℝ) + 1) +
      (hF_fin.toFinset.card : ℝ), ?_,
      fun p ↦ basicSet_covering_upper_at_p g r m p hF_fin.toFinset.card
        hF_fin.encard_eq_coe_toFinset_card.le⟩
  have h1 : 0 < (16 / g.gridLen r m + 4) * (((g.thetaSet r m).card : ℝ) + 1) := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) hF_fin.toFinset.card]

private lemma basicSet_covering_lower (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ p : ℕ,
      C_lo * (g.period r : ℝ) ^ p * (gridOscVecSum g r m p + 1) ≤
        (basicSetCovCount g r m p : ℝ) := by
  classical
  let T := g.period r
  let L₀ := g.gridLen r m
  let A := graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))
  let f := g.toRFIFData.rfifFun
  let Θ := g.thetaSet r m
  have hΘ_ne : Θ.Nonempty := g.thetaSet_nonempty r m
  let C_lo : ℝ := min (1 / 4) (1 / (4 * L₀))
  have hC_lo : 0 < C_lo := lt_min (by positivity) (by positivity [g.gridLen_pos r m])
  refine ⟨C_lo, hC_lo, fun p ↦ ?_⟩
  have hL₀ : 0 < L₀ := g.gridLen_pos r m
  have hTpos : 0 < T := g.period_pos r
  have hTp_pos : (0 : ℝ) < (T : ℝ) ^ p := by positivity
  let εp : ℝ := L₀ / (T : ℝ) ^ p
  have hεp_pos : 0 < εp := div_pos hL₀ hTp_pos
  let δ : ℝ := εp / 4
  have hδ_pos : 0 < δ := by positivity
  have hscale : L₀ / 4 * (T : ℝ)⁻¹ ^ p = δ := by dsimp [δ, εp]; rw [inv_pow]; ring
  let ε : ℝ≥0 := Real.toNNReal (L₀ / 4 * (T : ℝ)⁻¹ ^ p)
  have hε_pos : 0 < ε := Real.toNNReal_pos.mpr (hscale ▸ hδ_pos)
  have hε_coe : (ε : ℝ) = δ := by rw [← hscale, Real.coe_toNNReal _ (hscale ▸ hδ_pos.le)]
  have h2ε_coe : ((2 * ε : ℝ≥0) : ℝ) = εp / 2 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hε_coe]; dsimp [δ]; ring
  have hNp_enat : ((basicSetCovCount g r m p : ℕ) : ℕ∞) = Metric.coveringNumber ε A :=
    basicSetCovCount_natCast g r m p
  have hS_nn : 0 ≤ gridOscVecSum g r m p :=
    Finset.sum_nonneg fun i _ ↦ g.gridOscVec_nonneg r m p i
  have h_horiz : (T : ℝ) ^ p / 2 ≤ (basicSetCovCount g r m p : ℝ) := by
    obtain ⟨i₀, hi₀⟩ := hΘ_ne
    let a := g.gridLeft r m i₀
    let Kh := (T ^ p + 1) / 2
    let φ₁ : Fin Kh → ℝ × ℝ := fun k ↦ (a + (2 * (k.1 : ℝ)) * εp, f (a + (2 * (k.1 : ℝ)) * εp))
    have hφ₁_mem : ∀ k : Fin Kh, a + (2 * (k.1 : ℝ)) * εp ∈ g.basicSet r (m + 1) := fun k ↦ by
      have hk_lt : 2 * k.1 < T ^ p := by dsimp [Kh] at k; omega
      have hle : 2 * (k.1 : ℝ) ≤ (T : ℝ) ^ p := by exact_mod_cast hk_lt.le
      have h1 : (2 * (k.1 : ℝ)) * εp ≤ L₀ := by
        have hm := mul_le_mul_of_nonneg_right hle hεp_pos.le
        have hTε : (T : ℝ) ^ p * εp = L₀ := by dsimp [εp]; exact mul_div_cancel₀ _ hTp_pos.ne'
        exact hm.trans_eq hTε
      have hI : a + (2 * (k.1 : ℝ)) * εp ∈ g.gridInterval r m i₀ := by
        rw [g.gridInterval_eq_Icc]
        have hlen : g.gridRight r m i₀ - g.gridLeft r m i₀ = L₀ := g.gridRight_sub_gridLeft r m i₀
        refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          hεp_pos.le), ?_⟩
        change a + (2 * (k.1 : ℝ)) * εp ≤ g.gridRight r m i₀; linarith
      exact (g.mem_thetaSet_iff_subset_basicSet r m i₀).mp hi₀ hI
    have hφ₁_sep : ∀ k₁ k₂ : Fin Kh, k₁ ≠ k₂ → εp / 2 < dist (φ₁ k₁) (φ₁ k₂) := fun k₁ k₂ hne ↦ by
      have hk_ne : k₁.1 ≠ k₂.1 := fun heq ↦ hne (Fin.ext heq)
      have hdiff1 : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
          have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
          have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
          linarith
      have hdx : εp ≤ |(φ₁ k₁).1 - (φ₁ k₂).1| := by
        have : (φ₁ k₁).1 - (φ₁ k₂).1 = 2 * ((k₁.1 : ℝ) - (k₂.1 : ℝ)) * εp := by
          dsimp [φ₁]; ring
        rw [this, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hεp_pos]
        nlinarith [mul_le_mul_of_nonneg_right hdiff1 hεp_pos.le]
      rw [Prod.dist_eq, Real.dist_eq]
      exact lt_of_lt_of_le (half_lt_self hεp_pos) (hdx.trans (le_max_left _ _))
    have hφ₁_inj : Function.Injective φ₁ := fun k₁ k₂ heq ↦ by
      by_contra hne
      have := hφ₁_sep k₁ k₂ hne; rw [heq, dist_self] at this; linarith
    have hS_sep : Metric.IsSeparated (2 * ε : ℝ≥0) (range φ₁) := by
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      have hk : k₁ ≠ k₂ := fun heq ↦ hne (congrArg φ₁ heq)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2ε_coe]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) (hφ₁_sep k₁ k₂ hk))).mpr
        (hφ₁_sep k₁ k₂ hk)
    have hKh_le : Kh ≤ basicSetCovCount g r m p := by
      rw [← Nat.cast_le (α := ℕ∞), hNp_enat]
      calc (Kh : ℕ∞) = (univ : Set (Fin Kh)).encard := by simp
        _ = (range φ₁).encard := by rw [← image_univ, hφ₁_inj.injOn.encard_image]
        _ ≤ Metric.packingNumber (2 * ε) A :=
            hS_sep.encard_le_packingNumber (by rintro _ ⟨k, rfl⟩; exact ⟨hφ₁_mem k, rfl⟩)
        _ ≤ Metric.externalCoveringNumber ε A :=
            Metric.packingNumber_two_mul_le_externalCoveringNumber ε A
        _ ≤ Metric.coveringNumber ε A := Metric.externalCoveringNumber_le_coveringNumber ε A
    have hTp_le : (T : ℝ) ^ p ≤ 2 * (Kh : ℝ) := by
      exact_mod_cast (by dsimp [Kh]; omega : T ^ p ≤ 2 * Kh)
    linarith [Nat.cast_le (α := ℝ).mpr hKh_le]
  have h_vert : (T : ℝ) ^ p * gridOscVecSum g r m p / (2 * L₀) ≤
      (basicSetCovCount g r m p : ℝ) := by
    let Cell := ↥(Θ : Set (Fin (g.gridCount r m))) × Fin (T ^ p)
    let gpos : Cell → ℕ := fun c ↦ g.gridGlobalPos r m c.1.1 * T ^ p + c.2.1
    have hgpos_inj : Function.Injective gpos := fun c₁ c₂ heq ↦ by
      dsimp only [gpos] at heq
      have hq : g.gridGlobalPos r m c₁.1.1 = g.gridGlobalPos r m c₂.1.1 := by
        have q := congrArg (· / T ^ p) heq
        rwa [Nat.mul_comm _ (T ^ p), Nat.mul_comm _ (T ^ p), Nat.mul_add_div (pow_pos hTpos p),
          Nat.mul_add_div (pow_pos hTpos p), Nat.div_eq_of_lt c₁.2.isLt,
          Nat.div_eq_of_lt c₂.2.isLt, add_zero, add_zero] at q
      have hr : c₁.2.1 = c₂.2.1 := by
        have m_eq := congrArg (· % T ^ p) heq
        rwa [Nat.mul_comm _ (T ^ p), Nat.mul_comm _ (T ^ p), Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt c₁.2.isLt, Nat.mod_eq_of_lt c₂.2.isLt] at m_eq
      exact Prod.ext (Subtype.ext (g.gridGlobalPos_injective r m hq)) (Fin.ext hr)
    let u : Cell → ℝ := fun c ↦ g.x 0 + (gpos c : ℝ) * εp
    let v : Cell → ℝ := fun c ↦ g.x 0 + ((gpos c : ℝ) + 1) * εp
    have hcell_eq : ∀ (i : ↥(Θ : Set (Fin (g.gridCount r m)))) (ℓ : Fin (T ^ p)),
        u (i, ℓ) = g.gridLeft r m i.1 + (ℓ.1 : ℝ) / (T ^ p : ℝ) *
            (g.gridRight r m i.1 - g.gridLeft r m i.1) ∧
          v (i, ℓ) = g.gridLeft r m i.1 + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) *
            (g.gridRight r m i.1 - g.gridLeft r m i.1) := fun i ℓ ↦ by
      have hleft : g.gridLeft r m i.1 = g.x 0 + (g.gridGlobalPos r m i.1 : ℝ) * L₀ := by
        have h1 := g.gridInterval_eq_global r m i.1
        rw [g.gridInterval_eq_Icc] at h1
        exact (Icc_eq_Icc_iff (g.gridLeft_lt_gridRight r m i.1).le).mp h1 |>.1
      have hlen : L₀ = (T : ℝ) ^ p * εp := by
        dsimp [εp]; exact (mul_div_cancel₀ _ hTp_pos.ne').symm
      rw [g.gridRight_sub_gridLeft, hleft]; dsimp only [u, v, gpos]; push_cast
      constructor
      · rw [hlen]; dsimp [εp]; field_simp [hTp_pos.ne']; ring
      · rw [hlen]; dsimp [εp]; field_simp [hTp_pos.ne']; ring
    have hcell_sub : ∀ c : Cell, Icc (u c) (v c) ⊆ g.basicSet r (m + 1) := fun c ↦ by
      rcases c with ⟨i, ℓ⟩
      obtain ⟨hu_eq, hv_eq⟩ := hcell_eq i ℓ
      have hsub_i : Icc (u (i, ℓ)) (v (i, ℓ)) ⊆ g.gridInterval r m i.1 := by
        rw [hu_eq, hv_eq, g.gridInterval_eq_Icc]
        exact grid_Icc_subset_Icc hTpos (g.gridLeft_lt_gridRight r m i.1).le ℓ
      exact hsub_i.trans ((g.mem_thetaSet_iff_subset_basicSet r m i.1).mp i.2)
    have hS_cell : gridOscVecSum g r m p = ∑ c : Cell, oscillation f (Icc (u c) (v c)) := by
      dsimp only [gridOscVecSum]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gridOscVec_apply, gridOscSum_def, oscSum_def]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      obtain ⟨hu_eq, hv_eq⟩ := hcell_eq i ℓ; rw [hu_eq, hv_eq]
    have hex : ∀ c : Cell, ∃ x_min ∈ Icc (u c) (v c), ∃ x_max ∈ Icc (u c) (v c),
        IsMinOn f (Icc (u c) (v c)) x_min ∧ IsMaxOn f (Icc (u c) (v c)) x_max ∧
          oscillation f (Icc (u c) (v c)) = f x_max - f x_min := fun c ↦ by
      have hc : ContinuousOn f (Icc (u c) (v c)) :=
        g.toRFIFData.continuousOn_rfifFun.mono ((hcell_sub c).trans (g.basicSet_subset_total r _))
      exact oscillation_Icc_eq_sub_min_max (by dsimp [u, v]; linarith) hc
    choose x_min hx_min x_max hx_max _ _ hosc_eq using hex
    let F0 : Finset Cell := Finset.univ.filter fun c ↦ gpos c % 2 = 0
    let F1 : Finset Cell := Finset.univ.filter fun c ↦ gpos c % 2 = 1
    have hF1_eq : F1 = Finset.univ.filter fun c : Cell ↦ ¬ (gpos c % 2 = 0) := by
      ext c; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsplit_sum : gridOscVecSum g r m p =
        (∑ c ∈ F0, oscillation f (Icc (u c) (v c))) +
          (∑ c ∈ F1, oscillation f (Icc (u c) (v c))) := by
      rw [hS_cell, hF1_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Cell ↦ gpos c % 2 = 0)
        (fun c ↦ oscillation f (Icc (u c) (v c)))).symm
    let par : ℕ := if ∑ c ∈ F1, oscillation f (Icc (u c) (v c)) ≤
        ∑ c ∈ F0, oscillation f (Icc (u c) (v c)) then 0 else 1
    let Fp : Finset Cell := Finset.univ.filter fun c ↦ gpos c % 2 = par
    have hhalf_sum : gridOscVecSum g r m p / 2 ≤ ∑ c ∈ Fp, oscillation f (Icc (u c) (v c)) := by
      dsimp [Fp, par]; split_ifs with hle <;> linarith [hsplit_sum]
    let Kv : Cell → ℕ := fun c ↦ ⌊oscillation f (Icc (u c) (v c)) / εp⌋₊ + 1
    have hex_z : ∀ (c : Cell) (j : Fin (Kv c)),
        ∃ z ∈ Icc (u c) (v c), f z = f (x_min c) + (j.1 : ℝ) * εp := fun c j ↦ by
      have hj_le : j.1 ≤ ⌊oscillation f (Icc (u c) (v c)) / εp⌋₊ := Nat.lt_succ_iff.mp j.isLt
      have hj_real : (j.1 : ℝ) ≤ oscillation f (Icc (u c) (v c)) / εp :=
        (Nat.cast_le.mpr hj_le).trans
          (Nat.floor_le (div_nonneg (oscillation_nonneg _ _) hεp_pos.le))
      have hy_lo : f (x_min c) ≤ f (x_min c) + (j.1 : ℝ) * εp :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hεp_pos.le)
      have hy_hi : f (x_min c) + (j.1 : ℝ) * εp ≤ f (x_max c) := by
        linarith [(le_div_iff₀ hεp_pos).mp hj_real, hosc_eq c]
      have hfc := g.toRFIFData.continuousOn_rfifFun.mono
        ((hcell_sub c).trans (g.basicSet_subset_total r _))
      rcases le_total (x_min c) (x_max c) with hxm | hxm
      · obtain ⟨z, hz1, hz2⟩ := intermediate_value_Icc hxm
          (hfc.mono (Icc_subset_Icc (hx_min c).1 (hx_max c).2)) ⟨hy_lo, hy_hi⟩
        exact ⟨z, Icc_subset_Icc (hx_min c).1 (hx_max c).2 hz1, hz2⟩
      · obtain ⟨z, hz1, hz2⟩ := intermediate_value_Icc' hxm
          (hfc.mono (Icc_subset_Icc (hx_max c).1 (hx_min c).2)) ⟨hy_lo, hy_hi⟩
        exact ⟨z, Icc_subset_Icc (hx_max c).1 (hx_min c).2 hz1, hz2⟩
    let IdxV := Σ c : Fp, Fin (Kv c.1)
    let zf : IdxV → ℝ := fun idx ↦ (hex_z idx.1.1 idx.2).choose
    have hzf_mem : ∀ idx : IdxV, zf idx ∈ Icc (u idx.1.1) (v idx.1.1) :=
      fun idx ↦ (hex_z idx.1.1 idx.2).choose_spec.1
    have hzf_eq : ∀ idx : IdxV, f (zf idx) = f (x_min idx.1.1) + (idx.2.1 : ℝ) * εp :=
      fun idx ↦ (hex_z idx.1.1 idx.2).choose_spec.2
    let φ₂ : IdxV → ℝ × ℝ := fun idx ↦ (zf idx, f (zf idx))
    have hφ₂_sep : ∀ p₁ p₂ : IdxV, p₁ ≠ p₂ → εp / 2 < dist (φ₂ p₁) (φ₂ p₂) := by
      intro p₁ p₂ hne
      by_cases hc : p₁.1 = p₂.1
      · rcases p₁ with ⟨c₁, j₁⟩; rcases p₂ with ⟨c₂, j₂⟩
        dsimp only at hc; subst hc
        have hj_ne : j₁.1 ≠ j₂.1 := fun heq ↦ hne (by congr 1; exact Fin.ext heq)
        have hdiff1 : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
            have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
            linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
            have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
            linarith
        have hdy : εp ≤ |(φ₂ ⟨c₁, j₁⟩).2 - (φ₂ ⟨c₁, j₂⟩).2| := by
          change εp ≤ |f (zf ⟨c₁, j₁⟩) - f (zf ⟨c₁, j₂⟩)|
          rw [hzf_eq, hzf_eq, show f (x_min c₁.1) + (j₁.1 : ℝ) * εp -
            (f (x_min c₁.1) + (j₂.1 : ℝ) * εp) = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * εp by ring,
            abs_mul, abs_of_pos hεp_pos]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff1 hεp_pos.le
        rw [Prod.dist_eq, Real.dist_eq]
        exact lt_of_lt_of_le (half_lt_self hεp_pos) (hdy.trans (le_max_right _ _))
      · have hc_ne : p₁.1.1 ≠ p₂.1.1 := fun heq ↦ hc (Subtype.ext heq)
        have hgp_ne : gpos p₁.1.1 ≠ gpos p₂.1.1 := fun heq ↦ hc_ne (hgpos_inj heq)
        have hp1_par : gpos p₁.1.1 % 2 = par := (Finset.mem_filter.mp p₁.1.2).2
        have hp2_par : gpos p₂.1.1 % 2 = par := (Finset.mem_filter.mp p₂.1.2).2
        have hm1 := hzf_mem p₁; have hm2 := hzf_mem p₂
        have hdx : εp ≤ |(φ₂ p₁).1 - (φ₂ p₂).1| := by
          change εp ≤ |zf p₁ - zf p₂|
          rcases lt_or_gt_of_ne hgp_ne with hlt | hgt
          · have h2 : (gpos p₁.1.1 : ℝ) + 2 ≤ (gpos p₂.1.1 : ℝ) := by
              exact_mod_cast (by omega : gpos p₁.1.1 + 2 ≤ gpos p₂.1.1)
            have hgap : v p₁.1.1 + εp ≤ u p₂.1.1 := by dsimp [u, v]; nlinarith
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hm1.2, hm2.1, hgap, hεp_pos])]
            linarith [hm1.2, hm2.1, hgap]
          · have h2 : (gpos p₂.1.1 : ℝ) + 2 ≤ (gpos p₁.1.1 : ℝ) := by
              exact_mod_cast (by omega : gpos p₂.1.1 + 2 ≤ gpos p₁.1.1)
            have hgap : v p₂.1.1 + εp ≤ u p₁.1.1 := by dsimp [u, v]; nlinarith
            rw [abs_of_nonneg (by linarith [hm2.2, hm1.1, hgap, hεp_pos])]
            linarith [hm2.2, hm1.1, hgap]
        rw [Prod.dist_eq, Real.dist_eq]
        exact lt_of_lt_of_le (half_lt_self hεp_pos) (hdx.trans (le_max_left _ _))
    have hφ₂_inj : Function.Injective φ₂ := fun p₁ p₂ heq ↦ by
      by_contra hne
      have := hφ₂_sep p₁ p₂ hne; rw [heq, dist_self] at this; linarith
    have hS_sep : Metric.IsSeparated (2 * ε : ℝ≥0) (range φ₂) := by
      rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
      have hp : p₁ ≠ p₂ := fun heq ↦ hne (congrArg φ₂ heq)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2ε_coe]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) (hφ₂_sep p₁ p₂ hp))).mpr
        (hφ₂_sep p₁ p₂ hp)
    have hcard_le_Np : Fintype.card IdxV ≤ basicSetCovCount g r m p := by
      rw [← Nat.cast_le (α := ℕ∞), hNp_enat]
      calc (Fintype.card IdxV : ℕ∞) = (univ : Set IdxV).encard := by simp
        _ = (range φ₂).encard := by rw [← image_univ, hφ₂_inj.injOn.encard_image]
        _ ≤ Metric.packingNumber (2 * ε) A :=
            hS_sep.encard_le_packingNumber
              (by rintro _ ⟨idx, rfl⟩; exact ⟨hcell_sub idx.1.1 (hzf_mem idx), rfl⟩)
        _ ≤ Metric.externalCoveringNumber ε A :=
            Metric.packingNumber_two_mul_le_externalCoveringNumber ε A
        _ ≤ Metric.coveringNumber ε A := Metric.externalCoveringNumber_le_coveringNumber ε A
    have hcard_ge : (T : ℝ) ^ p * gridOscVecSum g r m p / (2 * L₀) ≤ (Fintype.card IdxV : ℝ) := by
      have hcard_eq : (Fintype.card IdxV : ℝ) = ∑ c ∈ Fp, ((Kv c : ℕ) : ℝ) := by
        dsimp [IdxV]; rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; push_cast
        exact Finset.sum_attach Fp (fun c ↦ (Kv c : ℝ))
      rw [hcard_eq]
      calc (T : ℝ) ^ p * gridOscVecSum g r m p / (2 * L₀) = (gridOscVecSum g r m p / 2) / εp := by
            dsimp [εp]; field_simp [hL₀.ne', hTp_pos.ne']
        _ ≤ (∑ c ∈ Fp, oscillation f (Icc (u c) (v c))) / εp :=
            div_le_div_of_nonneg_right hhalf_sum hεp_pos.le
        _ = ∑ c ∈ Fp, (oscillation f (Icc (u c) (v c)) / εp) := Finset.sum_div _ _ _
        _ ≤ ∑ c ∈ Fp, ((Kv c : ℕ) : ℝ) := Finset.sum_le_sum fun c _ ↦ by
            dsimp [Kv]; push_cast; exact (Nat.lt_floor_add_one _).le
    exact hcard_ge.trans (Nat.cast_le.mpr hcard_le_Np)
  have havg : ((T : ℝ) ^ p / 2 + (T : ℝ) ^ p * gridOscVecSum g r m p / (2 * L₀)) / 2 ≤
      (basicSetCovCount g r m p : ℝ) := by linarith
  have h1 : C_lo ≤ 1 / 4 := min_le_left _ _
  have h2 : C_lo ≤ 1 / (4 * L₀) := min_le_right _ _
  have ha : C_lo * (T : ℝ) ^ p ≤ (T : ℝ) ^ p / 4 := by nlinarith
  have hb : C_lo * (T : ℝ) ^ p * gridOscVecSum g r m p ≤
      1 / (4 * L₀) * (T : ℝ) ^ p * gridOscVecSum g r m p := by gcongr
  have hsplit : C_lo * (T : ℝ) ^ p * (gridOscVecSum g r m p + 1) ≤
      ((T : ℝ) ^ p / 2 + (T : ℝ) ^ p * gridOscVecSum g r m p / (2 * L₀)) / 2 := by
    calc C_lo * (T : ℝ) ^ p * (gridOscVecSum g r m p + 1)
        = C_lo * (T : ℝ) ^ p * gridOscVecSum g r m p + C_lo * (T : ℝ) ^ p := by ring
      _ ≤ 1 / (4 * L₀) * (T : ℝ) ^ p * gridOscVecSum g r m p + (T : ℝ) ^ p / 4 := by linarith
      _ = ((T : ℝ) ^ p / 2 + (T : ℝ) ^ p * gridOscVecSum g r m p / (2 * L₀)) / 2 := by
          field_simp [hL₀.ne']; ring
  exact hsplit.trans havg

private lemma tendsto_ofReal_const_div_mul_log {T : ℕ} (hT : 2 ≤ T) (C : ℝ) :
    Tendsto (fun p : ℕ ↦ ENNReal.ofReal (C / ((p : ℝ) * Real.log T))) atTop (𝓝 0) := by
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hreal : Tendsto (fun p : ℕ ↦ C / ((p : ℝ) * Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const hlogT tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal

private lemma liminf_le_of_add_tendsto_zero {a b e : ℕ → ℝ≥0∞}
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

private lemma limsup_le_of_add_tendsto_zero {a b e : ℕ → ℝ≥0∞}
    (hle : ∀ᶠ p in atTop, a p ≤ b p + e p) (he : Tendsto e atTop (𝓝 0)) :
    limsup a atTop ≤ limsup b atTop := by
  by_cases htop : limsup b atTop = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
  have ht2 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr ht).ne'
  have hev_b :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right htop ht2.ne') (by isBoundedDefault)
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

private lemma basicSet_covering_log_asymptotic (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * ρ))
          (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
        (Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * ρ))
          (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)))).toNat) ∧
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      (((Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * ρ))
          (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)))).toNat : ℕ) : ℕ∞) ≤
        Metric.packingNumber (Real.toNNReal (g.gridLen r m / 4 * ρ))
          (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)))) ∧
    (0 < (g.period r : ℝ)⁻¹ ∧ (g.period r : ℝ)⁻¹ < 1) ∧
    (∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 →
      (Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * ρ₂))
          (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)))).toNat ≤
        (Metric.coveringNumber (Real.toNNReal (g.gridLen r m / 4 * ρ₁))
          (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1)))).toNat) ∧
    Bornology.IsBounded (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ∧
    ∃ C1 C2 : ℝ,
      (∀ᶠ p in atTop,
        ENNReal.ofReal
            (Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log (g.period r))) ≤
          (1 + ENNReal.ofReal
            (Real.log (gridOscVecSum g r m p + 1) / ((p : ℝ) * Real.log (g.period r)))) +
            ENNReal.ofReal (C1 / ((p : ℝ) * Real.log (g.period r)))) ∧
      (∀ᶠ p in atTop,
        1 + ENNReal.ofReal
            (Real.log (gridOscVecSum g r m p + 1) / ((p : ℝ) * Real.log (g.period r))) ≤
          ENNReal.ofReal
            (Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log (g.period r))) +
            ENNReal.ofReal (C2 / ((p : ℝ) * Real.log (g.period r)))) := by
  let T := g.period r
  let L₀ := g.gridLen r m
  let A := graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))
  have hT2 : 2 ≤ T := g.two_le_period r
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity [g.period_pos r]
  have hL₀ : 0 < L₀ := g.gridLen_pos r m
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hA_comp : IsCompact A := isCompact_graph_basicSet g r (m + 1)
  have hcov_ne : ∀ {ρ : ℝ}, 0 < ρ →
      Metric.coveringNumber (Real.toNNReal (L₀ / 4 * ρ)) A ≠ ⊤ := fun hρ ↦
    coveringNumber_ne_top_of_isCompact hA_comp (Real.toNNReal_pos.mpr (by positivity))
  refine ⟨fun ρ hρ ↦ le_of_eq (ENat.natCast_toNat (hcov_ne hρ.1)).symm,
    fun ρ hρ ↦ ?_,
    ⟨inv_pos.mpr hTpos, inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < T))⟩,
    fun ρ₁ ρ₂ hρ₁ h₁₂ _ ↦ ?_,
    hA_comp.isBounded, ?_⟩
  · rw [ENat.natCast_toNat (hcov_ne hρ.1)]; exact Metric.coveringNumber_le_packingNumber _ _
  · rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (hcov_ne (lt_of_lt_of_le hρ₁ h₁₂)),
      ENat.natCast_toNat (hcov_ne hρ₁)]
    exact Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal (by gcongr))
  · obtain ⟨C_hi, hC_hi, h_hi⟩ := basicSet_covering_upper g r m
    obtain ⟨C_lo, hC_lo, h_lo⟩ := basicSet_covering_lower g r m
    refine ⟨|Real.log C_hi|, |Real.log C_lo|, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hdenom : 0 < (p : ℝ) * Real.log T := mul_pos hp_pos hlogT
      have hS_nn : 0 ≤ gridOscVecSum g r m p :=
        Finset.sum_nonneg fun i _ ↦ g.gridOscVec_nonneg r m p i
      have hS_pos : 0 < gridOscVecSum g r m p + 1 := by linarith
      have hlog_S : 0 ≤ Real.log (gridOscVecSum g r m p + 1) := Real.log_nonneg (by linarith)
      rcases Nat.eq_zero_or_pos (basicSetCovCount g r m p) with hN0 | hNpos
      · simp only [hN0, Nat.cast_zero, Real.log_zero, zero_div, ENNReal.ofReal_zero]
        exact zero_le
      · have hlog_le : Real.log (basicSetCovCount g r m p : ℝ) ≤
            Real.log C_hi + (p : ℝ) * Real.log T + Real.log (gridOscVecSum g r m p + 1) := by
          have h1 := Real.log_le_log (Nat.cast_pos.mpr hNpos) (h_hi p)
          rw [Real.log_mul (mul_pos hC_hi (pow_pos hTpos p)).ne' hS_pos.ne',
            Real.log_mul hC_hi.ne' (pow_pos hTpos p).ne', Real.log_pow] at h1
          exact h1
        have hdiv : Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log T) ≤
            (1 + Real.log (gridOscVecSum g r m p + 1) / ((p : ℝ) * Real.log T)) +
              |Real.log C_hi| / ((p : ℝ) * Real.log T) := by
          have hC_abs : Real.log C_hi ≤ |Real.log C_hi| := le_abs_self _
          have hsplit : (Real.log C_hi + (p : ℝ) * Real.log T +
                Real.log (gridOscVecSum g r m p + 1)) / ((p : ℝ) * Real.log T) =
              1 + Real.log (gridOscVecSum g r m p + 1) / ((p : ℝ) * Real.log T) +
                Real.log C_hi / ((p : ℝ) * Real.log T) := by
            field_simp [hp_pos.ne', hlogT.ne']; ring
          calc Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log T)
              ≤ (Real.log C_hi + (p : ℝ) * Real.log T +
                    Real.log (gridOscVecSum g r m p + 1)) / ((p : ℝ) * Real.log T) :=
                  div_le_div_of_nonneg_right hlog_le hdenom.le
            _ ≤ _ := by rw [hsplit]; gcongr
        calc ENNReal.ofReal (Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log T))
            ≤ ENNReal.ofReal ((1 + Real.log (gridOscVecSum g r m p + 1) /
                  ((p : ℝ) * Real.log T)) + |Real.log C_hi| / ((p : ℝ) * Real.log T)) :=
                ENNReal.ofReal_le_ofReal hdiv
          _ ≤ ENNReal.ofReal (1 + Real.log (gridOscVecSum g r m p + 1) /
                  ((p : ℝ) * Real.log T)) +
                ENNReal.ofReal (|Real.log C_hi| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_add_le
          _ = (1 + ENNReal.ofReal (Real.log (gridOscVecSum g r m p + 1) /
                  ((p : ℝ) * Real.log T))) +
                ENNReal.ofReal (|Real.log C_hi| / ((p : ℝ) * Real.log T)) := by
              rw [ENNReal.ofReal_add zero_le_one (div_nonneg hlog_S hdenom.le), ENNReal.ofReal_one]
    · filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hdenom : 0 < (p : ℝ) * Real.log T := mul_pos hp_pos hlogT
      have hS_nn : 0 ≤ gridOscVecSum g r m p :=
        Finset.sum_nonneg fun i _ ↦ g.gridOscVec_nonneg r m p i
      have hS_pos : 0 < gridOscVecSum g r m p + 1 := by linarith
      have hlog_S : 0 ≤ Real.log (gridOscVecSum g r m p + 1) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log C_lo + (p : ℝ) * Real.log T + Real.log (gridOscVecSum g r m p + 1) ≤
          Real.log (basicSetCovCount g r m p : ℝ) := by
        have h1 := Real.log_le_log (by positivity) (h_lo p)
        rw [Real.log_mul (mul_pos hC_lo (pow_pos hTpos p)).ne' hS_pos.ne',
          Real.log_mul hC_lo.ne' (pow_pos hTpos p).ne', Real.log_pow] at h1
        exact h1
      have hdiv : 1 + Real.log (gridOscVecSum g r m p + 1) / ((p : ℝ) * Real.log T) ≤
          Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log T) +
            |Real.log C_lo| / ((p : ℝ) * Real.log T) := by
        have hneg : -Real.log C_lo ≤ |Real.log C_lo| := neg_le_abs _
        have h1 : (p : ℝ) * Real.log T + Real.log (gridOscVecSum g r m p + 1) ≤
            Real.log (basicSetCovCount g r m p : ℝ) + |Real.log C_lo| := by linarith
        have h2 := div_le_div_of_nonneg_right h1 hdenom.le
        rw [add_div, add_div, div_self hdenom.ne'] at h2
        linarith
      calc 1 + ENNReal.ofReal (Real.log (gridOscVecSum g r m p + 1) / ((p : ℝ) * Real.log T))
          = ENNReal.ofReal (1 + Real.log (gridOscVecSum g r m p + 1) /
              ((p : ℝ) * Real.log T)) := by
            rw [ENNReal.ofReal_add zero_le_one (div_nonneg hlog_S hdenom.le), ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log T) +
              |Real.log C_lo| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_le_ofReal hdiv
        _ ≤ ENNReal.ofReal (Real.log (basicSetCovCount g r m p : ℝ) / ((p : ℝ) * Real.log T)) +
              ENNReal.ofReal (|Real.log C_lo| / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_add_le

/-- **Lemma `lem:box-def-3`(1), `eq:vec-dim-pass-1`** (`L1359`):
$\underline{\dim}_B(\Gamma f|_{B_{r, m+1}}) = 1 + \liminf_{p \to \infty}
\frac{\log(\|V(f, r, m+1, p)\|_1 + 1)}{p \log T_r}$. -/
theorem lowerBoxDim_graph_basicSet_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Metric.lowerBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) =
      1 + liminf (fun p : ℕ ↦ ENNReal.ofReal
        (Real.log ((∑ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))),
            g.gridOscVec r m p i) + 1) /
          ((p : ℝ) * Real.log (g.period r)))) atTop := by
  have hc_pos : 0 < g.gridLen r m / 4 := div_pos (g.gridLen_pos r m) (by norm_num)
  obtain ⟨hlo, hhi, ⟨hr0, hr1⟩, hanti, hbdd, _, _, hle1, hle2⟩ :=
    basicSet_covering_log_asymptotic g r m
  dsimp only [gridOscVecSum] at hle1 hle2
  rw [Metric.lowerBoxDim_eq_liminf_log_div_neg_log hbdd hc_pos hc_pos zero_lt_one hlo hhi,
    Metric.liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hanti]
  simp only [Real.log_inv, neg_neg]
  refine le_antisymm ?_ ?_
  · exact (liminf_le_of_add_tendsto_zero hle1
      (tendsto_ofReal_const_div_mul_log (g.two_le_period r) _)).trans_eq
        (one_add_liminf_eq _).symm
  · rw [one_add_liminf_eq]
    exact liminf_le_of_add_tendsto_zero hle2
      (tendsto_ofReal_const_div_mul_log (g.two_le_period r) _)

/-- **Lemma `lem:box-def-3`(2), `eq:vec-dim-pass-2`** (`L1361`):
$\overline{\dim}_B(\Gamma f|_{B_{r, m+1}}) = 1 + \limsup_{p \to \infty}
\frac{\log(\|V(f, r, m+1, p)\|_1 + 1)}{p \log T_r}$. -/
theorem upperBoxDim_graph_basicSet_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) =
      1 + limsup (fun p : ℕ ↦ ENNReal.ofReal
        (Real.log ((∑ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))),
            g.gridOscVec r m p i) + 1) /
          ((p : ℝ) * Real.log (g.period r)))) atTop := by
  have hc_pos : 0 < g.gridLen r m / 4 := div_pos (g.gridLen_pos r m) (by norm_num)
  obtain ⟨hlo, hhi, ⟨hr0, hr1⟩, hanti, hbdd, _, _, hle1, hle2⟩ :=
    basicSet_covering_log_asymptotic g r m
  dsimp only [gridOscVecSum] at hle1 hle2
  rw [Metric.upperBoxDim_eq_limsup_log_div_neg_log hbdd hc_pos hc_pos zero_lt_one hlo hhi,
    Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hanti]
  simp only [Real.log_inv, neg_neg]
  refine le_antisymm ?_ ?_
  · exact (limsup_le_of_add_tendsto_zero hle1
      (tendsto_ofReal_const_div_mul_log (g.two_le_period r) _)).trans_eq
        (one_add_limsup_eq _).symm
  · rw [one_add_limsup_eq]
    exact limsup_le_of_add_tendsto_zero hle2
      (tendsto_ofReal_const_div_mul_log (g.two_le_period r) _)

end BasicSetBoxDim

end GenAffineRFIF

end Papers.arxiv_2510_02754
