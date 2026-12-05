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

public import Papers.arxiv_2507_11879.CounterexampleGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Edge Tubes, Disjoint Box Packings, and Non-Vacuity Witnesses

This module builds on `Papers.«arxiv-2507.11879».CounterexampleGeometry` to construct:

- Edge tubes (`prismEdgeTube`, `cubeEdgeTube`) along the $(d-2)$-dimensional sharp edges of
  `prismRegion d` and `unitCubeRegion d`, with exact Lebesgue volumes and uniform local ball-volume
  upper bounds.
- Disjoint box packings (`prismPackBox`/`prismPackNbhd`, `cubePackBox`/`cubePackNbhd`) indexed by
  `Fin (d - 2) → Fin m` along the $(d-2)$-dimensional edge, with exact box volumes, pairwise
  disjoint neighborhoods, neighborhood volume bounds, diameter bounds, and translation invariance.
- Public non-vacuity witnesses (`exists_theorem3_hypotheses_inhabited` and
  `exists_theorem3_hypotheses_inhabited_unitCube`) jointly inhabiting all hypotheses of Theorem 3.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real
open scoped ENNReal NNReal Topology

private lemma fin0_ne_fin1' {d : ℕ} (hd : 2 ≤ d) :
    (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ :=
  Fin.ne_of_val_ne (by norm_num)

private lemma erase_fin01_eq_filter' {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩ =
      Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨h1, h0⟩
    have hv0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hv1 : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    omega
  · intro hi
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩

private lemma card_filter_ge_two' {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1)).card = d - 2 := by
  rw [← erase_fin01_eq_filter' hd,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(fin0_ne_fin1' hd).symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

private lemma sum_split01' {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), f i := by
  have h1mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨(fin0_ne_fin1' hd).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
    ← Finset.add_sum_erase _ _ h1mem, erase_fin01_eq_filter' hd, add_assoc]

private lemma prod_split01' {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∏ i : Fin d, f i =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), f i := by
  have h1mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨(fin0_ne_fin1' hd).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
    ← Finset.mul_prod_erase _ _ h1mem, erase_fin01_eq_filter' hd, mul_assoc]

private lemma ballRegionVolume_le_of_edge_proj {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} {ε r K : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {x : EuclideanSpaceDim d}
    (hx0 : 0 ≤ x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ ≤ ε * r)
    (hx1 : 0 ≤ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≤ ε * r)
    (hedge : ∀ x' : EuclideanSpaceDim d, x' ⟨0, by omega⟩ = 0 → x' ⟨1, by omega⟩ = 0 →
      (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' ((1 + 2 * ε) * r) ∩ Ω) ≤
        ballVolume d ((1 + 2 * ε) * r) / K) :
    ballRegionVolume d Ω x r ≤ (1 + 2 * ε) ^ d * ballVolume d r / K := by
  let x' : EuclideanSpaceDim d := WithLp.toLp 2 fun i : Fin d ↦ if 2 ≤ i.1 then x i else 0
  have hdist : dist x x' ≤ 2 * ε * r := by
    rw [dist_eq_norm]
    have hsq : ‖x - x'‖ ^ 2 ≤ (2 * ε * r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_split01' hd]
      have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), ‖(x - x') i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
          simp [x', h2]
      rw [hrest, add_zero, show (x - x') ⟨0, by omega⟩ = x ⟨0, by omega⟩ by simp [x'],
        show (x - x') ⟨1, by omega⟩ = x ⟨1, by omega⟩ by simp [x']]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    exact le_of_sq_le_sq hsq (by positivity)
  have hball_sub : Metric.ball x r ⊆ Metric.ball x' ((1 + 2 * ε) * r) := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle y x x'
      _ < r + 2 * ε * r := add_lt_add_of_lt_of_le hy hdist
      _ = (1 + 2 * ε) * r := by ring
  rw [ballRegionVolume_def]
  have hfin : (volume : Measure (EuclideanSpaceDim d))
      (Metric.ball x' ((1 + 2 * ε) * r) ∩ Ω) < ∞ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top
  calc (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x r ∩ Ω)
    ≤ (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' ((1 + 2 * ε) * r) ∩ Ω) :=
      measureReal_mono (Set.inter_subset_inter_left _ hball_sub) hfin.ne
    _ ≤ ballVolume d ((1 + 2 * ε) * r) / K := hedge x' (by simp [x']) (by simp [x'])
    _ = (1 + 2 * ε) ^ d * ballVolume d r / K := by
      rw [ballVolume_eq_unitBallVolume_mul_pow, ballVolume_eq_unitBallVolume_mul_pow, mul_pow]; ring

/-! ### Edge Tubes along the $(d-2)$-Dimensional Edges -/

/-- The $(d-2)$-dimensional edge tube inside `prismRegion d` of width $\varepsilon r$ in
$(x_0, x_1)$ and margin $2 r$ from the remaining faces. -/
def prismEdgeTube (d : ℕ) (ε r : ℝ) : Set (EuclideanSpaceDim d) :=
  {x | (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
       (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
         x ⟨1, h1⟩ ≤ x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 8) ∧
       (∀ i : Fin d, 2 ≤ i.1 → 2 * r ≤ x i ∧ x i ≤ 1 - 2 * r)}

theorem mem_prismEdgeTube_iff (d : ℕ) (ε r : ℝ) (x : EuclideanSpaceDim d) :
    x ∈ prismEdgeTube d ε r ↔
      (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
      (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
        x ⟨1, h1⟩ ≤ x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 8) ∧
      (∀ i : Fin d, 2 ≤ i.1 → 2 * r ≤ x i ∧ x i ≤ 1 - 2 * r) := by rfl

private lemma prismEdgeTube_eq_triangleBox (d : ℕ) (ε r : ℝ) :
    prismEdgeTube d ε r = triangleBox d (ε * r) (1 / 8) (fun _ ↦ 2 * r) (fun _ ↦ 1 - 2 * r) := by
  ext x; rw [mem_prismEdgeTube_iff, mem_triangleBox_iff]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;>
    exact ⟨h0, fun h ↦ ⟨(h1 h).1, by linarith [(h1 h).2]⟩, h2⟩

theorem prismEdgeTube_subset {d : ℕ} {ε r : ℝ} (hεr : ε * r ≤ 4) (hr : 0 ≤ r) :
    prismEdgeTube d ε r ⊆ prismRegion d := fun x hx ↦ by
  rw [mem_prismEdgeTube_iff] at hx; rw [mem_prismRegion_iff]
  exact ⟨fun h0 ↦ ⟨(hx.1 h0).1, (hx.1 h0).2.trans hεr⟩, hx.2.1,
    fun i hi ↦ ⟨by linarith [(hx.2.2 i hi).1], by linarith [(hx.2.2 i hi).2]⟩⟩

theorem measurableSet_prismEdgeTube (d : ℕ) (ε r : ℝ) : MeasurableSet (prismEdgeTube d ε r) :=
  (prismEdgeTube_eq_triangleBox d ε r ▸ isClosed_triangleBox d _ _ _ _).measurableSet

theorem volume_real_prismEdgeTube {d : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (h4r : 4 * r ≤ 1) :
    (volume : Measure (EuclideanSpaceDim d)).real (prismEdgeTube d ε r) =
      (ε * r) ^ 2 / 16 * (1 - 4 * r) ^ (d - 2) := by
  rw [prismEdgeTube_eq_triangleBox, volume_real_triangleBox (by omega) (mul_pos hε hr).le
    (by norm_num) _ _ (fun _ _ ↦ by linarith), Finset.prod_const, card_filter_ge_two' (by omega)]
  ring

theorem ballRegionVolume_prismRegion_le_on_edgeTube {d : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) {x : EuclideanSpaceDim d} (hx : x ∈ prismEdgeTube d ε r) :
    ballRegionVolume d (prismRegion d) x r ≤ (1 + 2 * ε) ^ d * ballVolume d r / 12 := by
  rw [mem_prismEdgeTube_iff] at hx
  have hεr : 0 < ε * r := mul_pos hε hr
  have ⟨hx0l, hx0u⟩ := hx.1 (by omega)
  have ⟨hx1l, hx1u⟩ := hx.2.1 (by omega)
  exact ballRegionVolume_le_of_edge_proj (by omega) hε hr ⟨hx0l, hx0u⟩ ⟨hx1l, by linarith⟩
    fun x' h0 h1 ↦ volume_real_ball_inter_prismRegion_le hd (by positivity) x' h0 h1

/-- The $(d-2)$-dimensional edge tube inside `unitCubeRegion d` of width $\varepsilon r$ in
$(x_0, x_1)$ and margin $2 r$ from the remaining faces. -/
def cubeEdgeTube (d : ℕ) (ε r : ℝ) : Set (EuclideanSpaceDim d) :=
  {x | (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
       (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧ x ⟨1, h1⟩ ≤ ε * r) ∧
       (∀ i : Fin d, 2 ≤ i.1 → 2 * r ≤ x i ∧ x i ≤ 1 - 2 * r)}

theorem mem_cubeEdgeTube_iff (d : ℕ) (ε r : ℝ) (x : EuclideanSpaceDim d) :
    x ∈ cubeEdgeTube d ε r ↔
      (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
      (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧ x ⟨1, h1⟩ ≤ ε * r) ∧
      (∀ i : Fin d, 2 ≤ i.1 → 2 * r ≤ x i ∧ x i ≤ 1 - 2 * r) := by rfl

private lemma cubeEdgeTube_eq_closedBox (d : ℕ) (ε r : ℝ) :
    cubeEdgeTube d ε r =
      closedBox (fun i : Fin d ↦ if 2 ≤ i.1 then 2 * r else 0)
        (fun i : Fin d ↦ if 2 ≤ i.1 then 1 - 2 * r else ε * r) := by
  ext x; rw [mem_cubeEdgeTube_iff, mem_closedBox_iff]
  constructor
  · rintro ⟨h0, h1, hrest⟩ i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simpa using h0 (by omega)
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; simpa using h1 (by omega)
      · have h2 : 2 ≤ i.1 := by omega
        simpa [h2] using hrest i h2
  · intro hx
    exact ⟨fun h0 ↦ by simpa using hx ⟨0, h0⟩, fun h1 ↦ by simpa using hx ⟨1, h1⟩,
      fun i hi ↦ by simpa [hi] using hx i⟩

theorem cubeEdgeTube_subset {d : ℕ} {ε r : ℝ} (hεr : ε * r ≤ 1) (hr : 0 ≤ r) :
    cubeEdgeTube d ε r ⊆ unitCubeRegion d := fun x hx ↦ by
  rw [mem_cubeEdgeTube_iff] at hx
  rw [mem_unitCubeRegion_iff]
  intro i
  by_cases hi0 : i.1 = 0
  · have h0 : 0 < d := by omega
    rw [show i = ⟨0, h0⟩ from Fin.ext hi0]
    exact ⟨(hx.1 h0).1, (hx.1 h0).2.trans hεr⟩
  · by_cases hi1 : i.1 = 1
    · have h1 : 1 < d := by omega
      rw [show i = ⟨1, h1⟩ from Fin.ext hi1]
      exact ⟨(hx.2.1 h1).1, (hx.2.1 h1).2.trans hεr⟩
    · have ⟨hl, hu⟩ := hx.2.2 i (by omega); exact ⟨by linarith, by linarith⟩

theorem measurableSet_cubeEdgeTube (d : ℕ) (ε r : ℝ) : MeasurableSet (cubeEdgeTube d ε r) :=
  (cubeEdgeTube_eq_closedBox d ε r ▸ isClosed_closedBox _ _).measurableSet

theorem volume_real_cubeEdgeTube {d : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (h4r : 4 * r ≤ 1) :
    (volume : Measure (EuclideanSpaceDim d)).real (cubeEdgeTube d ε r) =
      (ε * r) ^ 2 * (1 - 4 * r) ^ (d - 2) := by
  rw [cubeEdgeTube_eq_closedBox, volume_real_closedBox fun i ↦ by
    split_ifs
    · linarith
    · exact (mul_pos hε hr).le]
  rw [prod_split01' (by omega)]
  have hrest :
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1),
          ((if 2 ≤ i.1 then 1 - 2 * r else ε * r) - if 2 ≤ i.1 then 2 * r else 0) =
        (1 - 4 * r) ^ (d - 2) := by
    calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), (1 - 4 * r) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have h2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2; simp [h2]; ring
      _ = (1 - 4 * r) ^ (d - 2) := by rw [Finset.prod_const, card_filter_ge_two' (by omega)]
  rw [hrest]; simp [sq]

theorem ballRegionVolume_unitCubeRegion_le_on_edgeTube {d : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) {x : EuclideanSpaceDim d} (hx : x ∈ cubeEdgeTube d ε r) :
    ballRegionVolume d (unitCubeRegion d) x r ≤ (1 + 2 * ε) ^ d * ballVolume d r / 4 := by
  rw [mem_cubeEdgeTube_iff] at hx
  exact ballRegionVolume_le_of_edge_proj (by omega) hε hr (hx.1 (by omega)) (hx.2.1 (by omega))
    fun x' h0 h1 ↦ volume_real_ball_inter_unitCubeRegion_le hd (by positivity) x' h0 h1

/-! ### Disjoint Box Packing along the $(d-2)$-Dimensional Edge -/

/-- Center on the $(d-2)$-dimensional edge $\{x_0 = x_1 = 0\}$ for the $j$-th packing box. -/
noncomputable def packCenter (d : ℕ) {m : ℕ} (r : ℝ)
    (j : Fin (d - 2) → Fin m) : EuclideanSpaceDim d :=
  WithLp.toLp 2 fun i : Fin d ↦
    if h : 2 ≤ i.1 then 2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) else 0

theorem packCenter_apply (d : ℕ) {m : ℕ} (r : ℝ) (j : Fin (d - 2) → Fin m) (i : Fin d) :
    packCenter d r j i =
      if h : 2 ≤ i.1 then 2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) else 0 := by rfl

theorem packCenter_zero {d m : ℕ} (hd : 0 < d) (r : ℝ) (j : Fin (d - 2) → Fin m) :
    packCenter d r j ⟨0, hd⟩ = 0 := by simp [packCenter_apply]

theorem packCenter_one {d m : ℕ} (hd : 1 < d) (r : ℝ) (j : Fin (d - 2) → Fin m) :
    packCenter d r j ⟨1, hd⟩ = 0 := by simp [packCenter_apply]

/-- The $j$-th small packing box along the $(d-2)$-dimensional sharp edge of `prismRegion d`. -/
def prismPackBox (d : ℕ) {m : ℕ} (ε r : ℝ)
    (j : Fin (d - 2) → Fin m) : Set (EuclideanSpaceDim d) :=
  {x | (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
       (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
         x ⟨1, h1⟩ ≤ x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 8) ∧
       (∀ i : Fin d, ∀ h2 : 2 ≤ i.1,
         2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) ≤ x i ∧
         x i ≤ 2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) + ε * r)}

theorem mem_prismPackBox_iff (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m)
    (x : EuclideanSpaceDim d) :
    x ∈ prismPackBox d ε r j ↔
      (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
      (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
        x ⟨1, h1⟩ ≤ x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 8) ∧
      (∀ i : Fin d, ∀ h2 : 2 ≤ i.1,
        2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) ≤ x i ∧
        x i ≤ 2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) + ε * r) := by rfl

/-- The $j$-th closed interaction neighborhood around `packCenter d r j` in `prismRegion d`. -/
noncomputable def prismPackNbhd (d : ℕ) {m : ℕ} (ε r : ℝ)
    (j : Fin (d - 2) → Fin m) : Set (EuclideanSpaceDim d) :=
  Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ prismRegion d

theorem prismPackNbhd_def (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    prismPackNbhd d ε r j =
      Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ prismRegion d := by rfl

theorem mem_prismPackNbhd_iff (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m)
    (x : EuclideanSpaceDim d) :
    x ∈ prismPackNbhd d ε r j ↔
      x ∈ Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∧
      x ∈ prismRegion d := by rfl

/-- The $j$-th small packing box along the $(d-2)$-dimensional edge of `unitCubeRegion d`. -/
def cubePackBox (d : ℕ) {m : ℕ} (ε r : ℝ)
    (j : Fin (d - 2) → Fin m) : Set (EuclideanSpaceDim d) :=
  {x | (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
       (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧ x ⟨1, h1⟩ ≤ ε * r) ∧
       (∀ i : Fin d, ∀ h2 : 2 ≤ i.1,
         2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) ≤ x i ∧
         x i ≤ 2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) + ε * r)}

theorem mem_cubePackBox_iff (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m)
    (x : EuclideanSpaceDim d) :
    x ∈ cubePackBox d ε r j ↔
      (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ ε * r) ∧
      (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧ x ⟨1, h1⟩ ≤ ε * r) ∧
      (∀ i : Fin d, ∀ h2 : 2 ≤ i.1,
        2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) ≤ x i ∧
        x i ≤ 2 * r + 3 * r * ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) + ε * r) := by rfl

/-- The $j$-th closed interaction neighborhood around `packCenter d r j` in `unitCubeRegion d`. -/
noncomputable def cubePackNbhd (d : ℕ) {m : ℕ} (ε r : ℝ)
    (j : Fin (d - 2) → Fin m) : Set (EuclideanSpaceDim d) :=
  Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ unitCubeRegion d

theorem cubePackNbhd_def (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    cubePackNbhd d ε r j =
      Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ unitCubeRegion d := by rfl

theorem mem_cubePackNbhd_iff (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m)
    (x : EuclideanSpaceDim d) :
    x ∈ cubePackNbhd d ε r j ↔
      x ∈ Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∧
      x ∈ unitCubeRegion d := by rfl

private lemma prismPackBox_eq_triangleBox (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    prismPackBox d ε r j =
      triangleBox d (ε * r) (1 / 8) (fun i ↦ packCenter d r j i)
        (fun i ↦ packCenter d r j i + ε * r) := by
  ext x; rw [mem_prismPackBox_iff, mem_triangleBox_iff]
  constructor <;> rintro ⟨h0, h1, hrest⟩ <;>
    exact ⟨h0, fun h1' ↦ ⟨(h1 h1').1, by linarith [(h1 h1').2]⟩,
      fun i h2 ↦ by simpa [packCenter_apply, h2] using hrest i h2⟩

private lemma cubePackBox_eq_closedBox (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    cubePackBox d ε r j =
      closedBox (fun i ↦ packCenter d r j i) (fun i ↦ packCenter d r j i + ε * r) := by
  ext x; rw [mem_cubePackBox_iff, mem_closedBox_iff]
  constructor
  · rintro ⟨h0, h1, hrest⟩ i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simpa [packCenter_zero] using h0 (by omega)
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; simpa [packCenter_one] using h1 (by omega)
      · have h2 : 2 ≤ i.1 := by omega
        simpa [packCenter_apply, h2] using hrest i h2
  · intro hx
    exact ⟨fun h0 ↦ by simpa [packCenter_zero] using hx ⟨0, h0⟩,
      fun h1 ↦ by simpa [packCenter_one] using hx ⟨1, h1⟩,
      fun i h2 ↦ by simpa [packCenter_apply, h2] using hx i⟩

private lemma sqrt_mul_le_quarter {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) : √(d : ℝ) * ε ≤ 1 / 4 := by
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  calc √(d : ℝ) * ε ≤ √(d : ℝ) * (1 / (4 * √(d : ℝ))) := mul_le_mul_of_nonneg_left hε_ub hsd.le
    _ = 1 / 4 := by field_simp [hsd.ne']

private lemma eps_le_quarter {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) : ε ≤ 1 / 4 := by
  have hsd1 : 1 ≤ √(d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast (by omega : 1 ≤ d)
  have h := sqrt_mul_le_quarter hd hε_ub
  by_cases hε0 : 0 ≤ ε <;> nlinarith

private lemma packCenter_dist_ge {d m : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {j j' : Fin (d - 2) → Fin m} (hne : j ≠ j') :
    3 * r ≤ dist (packCenter d r j) (packCenter d r j') := by
  have hex : ∃ t : Fin (d - 2), j t ≠ j' t := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨t, ht⟩
  let i : Fin d := ⟨t.1 + 2, by omega⟩
  have hcoord : |packCenter d r j i - packCenter d r j' i| ≤
      dist (packCenter d r j) (packCenter d r j') := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (packCenter d r j - packCenter d r j') i
  have hval : packCenter d r j i - packCenter d r j' i =
      3 * r * (((j t).1 : ℝ) - ((j' t).1 : ℝ)) := by
    have h2 : 2 ≤ i.1 := by simp [i]
    simp only [packCenter_apply, h2, ↓reduceDIte]
    rw [show (⟨i.1 - 2, by omega⟩ : Fin (d - 2)) = t from Fin.ext (by simp [i])]; ring
  have hdiff : 1 ≤ |((j t).1 : ℝ) - ((j' t).1 : ℝ)| := by
    have hnat : (j t).1 ≠ (j' t).1 := fun h ↦ ht (Fin.ext h)
    rcases lt_or_gt_of_ne hnat with hlt | hgt
    · have : ((j t).1 : ℝ) + 1 ≤ ((j' t).1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((j' t).1 : ℝ) + 1 ≤ ((j t).1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  calc 3 * r = 3 * r * 1 := (mul_one _).symm
    _ ≤ 3 * r * |((j t).1 : ℝ) - ((j' t).1 : ℝ)| := mul_le_mul_of_nonneg_left hdiff (by linarith)
    _ = |3 * r * (((j t).1 : ℝ) - ((j' t).1 : ℝ))| := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3 * r)]
    _ = |packCenter d r j i - packCenter d r j' i| := by rw [hval]
    _ ≤ dist (packCenter d r j) (packCenter d r j') := hcoord

private lemma pairwise_disjoint_packBall {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) :
    Pairwise (fun j j' : Fin (d - 2) → Fin m ↦
      Disjoint (Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r))
        (Metric.closedBall (packCenter d r j') ((1 + √(d : ℝ) * ε) * r))) := by
  intro j j' hne; rw [Set.disjoint_left]; intro y hy hy'
  have h1 : dist y (packCenter d r j) ≤ (1 + √(d : ℝ) * ε) * r := hy
  have h2 : dist y (packCenter d r j') ≤ (1 + √(d : ℝ) * ε) * r := hy'
  have hge := packCenter_dist_ge hd hr hne
  have htri := dist_triangle (packCenter d r j) y (packCenter d r j')
  rw [dist_comm (packCenter d r j) y] at htri
  have hq := sqrt_mul_le_quarter hd hε_ub
  nlinarith

private lemma dist_packBox_packCenter_le {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (j : Fin (d - 2) → Fin m) {x : EuclideanSpaceDim d}
    (hx : ∀ i : Fin d, 0 ≤ x i - packCenter d r j i ∧ x i - packCenter d r j i ≤ ε * r) :
    dist x (packCenter d r j) ≤ √(d : ℝ) * ε * r := by
  rw [dist_eq_norm]
  have h := norm_le_of_coord_le (v := x - packCenter d r j) (mul_pos hε hr).le fun i ↦ by
    rw [PiLp.sub_apply, abs_of_nonneg (hx i).1]; exact (hx i).2
  linarith

private lemma coord_sub_packCenter_of_mem_prismPackBox {d m : ℕ} {ε r : ℝ}
    {j : Fin (d - 2) → Fin m} {x : EuclideanSpaceDim d} (hx : x ∈ prismPackBox d ε r j)
    (i : Fin d) :
    0 ≤ x i - packCenter d r j i ∧ x i - packCenter d r j i ≤ ε * r := by
  rw [mem_prismPackBox_iff] at hx
  by_cases hi0 : i.1 = 0
  · have h0 : 0 < d := by omega
    rw [show i = ⟨0, h0⟩ from Fin.ext hi0, packCenter_zero h0 r j, sub_zero]; exact hx.1 h0
  · by_cases hi1 : i.1 = 1
    · have h1 : 1 < d := by omega
      rw [show i = ⟨1, h1⟩ from Fin.ext hi1, packCenter_one h1 r j, sub_zero]
      have ⟨hl, hu⟩ := hx.2.1 h1; have ⟨_, hu0⟩ := hx.1 (by omega); exact ⟨hl, by linarith⟩
    · have h2 : 2 ≤ i.1 := by omega
      have ⟨hl, hu⟩ := hx.2.2 i h2; rw [packCenter_apply]; simp only [h2, ↓reduceDIte]
      exact ⟨by linarith, by linarith⟩

private lemma coord_sub_packCenter_of_mem_cubePackBox {d m : ℕ} {ε r : ℝ}
    {j : Fin (d - 2) → Fin m} {x : EuclideanSpaceDim d} (hx : x ∈ cubePackBox d ε r j)
    (i : Fin d) :
    0 ≤ x i - packCenter d r j i ∧ x i - packCenter d r j i ≤ ε * r := by
  rw [cubePackBox_eq_closedBox, mem_closedBox_iff] at hx
  have ⟨hl, hu⟩ := hx i; exact ⟨by linarith, by linarith⟩

private lemma diam_of_coord_sub_le {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (j : Fin (d - 2) → Fin m) {x y : EuclideanSpaceDim d}
    (hx : ∀ i : Fin d, 0 ≤ x i - packCenter d r j i ∧ x i - packCenter d r j i ≤ ε * r)
    (hy : ∀ i : Fin d, 0 ≤ y i - packCenter d r j i ∧ y i - packCenter d r j i ≤ ε * r) :
    dist x y ≤ √(d : ℝ) * ε * r := by
  rw [dist_eq_norm]
  have h := norm_le_of_coord_le (v := x - y) (mul_pos hε hr).le fun i ↦ by
    rw [PiLp.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
  linarith

private lemma closedBall_packCenter_coord_in_unit {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) (hm : 4 * r + 3 * (m : ℝ) * r ≤ 1)
    (j : Fin (d - 2) → Fin m) {y : EuclideanSpaceDim d}
    (hy : y ∈ Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r))
    (i : Fin d) (hi : 2 ≤ i.1) : 0 ≤ y i ∧ y i ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have ⟨hl, hu⟩ := abs_le.mp
    ((show |y i - packCenter d r j i| ≤ ‖y - packCenter d r j‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - packCenter d r j) i).trans hy)
  have hq := sqrt_mul_le_quarter hd hε_ub
  rw [packCenter_apply] at hl hu; simp only [hi, ↓reduceDIte] at hl hu
  have hj_lt : ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (j ⟨i.1 - 2, by omega⟩).2
  have hj_nn : 0 ≤ ((j ⟨i.1 - 2, by omega⟩).1 : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- Shared translation-invariance lemma showing that all packing neighborhoods of a region `Ω`
whose `(i ≥ 2)` constraints are `[0, 1]` have equal volume. -/
private lemma volume_real_packNbhd_eq_of_edge_shift {d m : ℕ} (hd : 3 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} (hΩ_meas : MeasurableSet Ω) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) (hm : 4 * r + 3 * (m : ℝ) * r ≤ 1)
    (hshift : ∀ (x y : EuclideanSpaceDim d),
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ → x ⟨1, by omega⟩ = y ⟨1, by omega⟩ →
      (∀ i : Fin d, 2 ≤ i.1 → 0 ≤ y i ∧ y i ≤ 1) → x ∈ Ω → y ∈ Ω)
    (j j' : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real
        (Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ Ω) =
      (volume : Measure (EuclideanSpaceDim d)).real
        (Metric.closedBall (packCenter d r j') ((1 + √(d : ℝ) * ε) * r) ∩ Ω) := by
  let v : EuclideanSpaceDim d := packCenter d r j' - packCenter d r j
  have hv0 : v ⟨0, by omega⟩ = 0 := by simp [v, packCenter_zero]
  have hv1 : v ⟨1, by omega⟩ = 0 := by simp [v, packCenter_one]
  have hpre : (fun x ↦ v + x) ⁻¹'
      (Metric.closedBall (packCenter d r j') ((1 + √(d : ℝ) * ε) * r) ∩ Ω) =
      Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ Ω := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
    have hsub : v + x - packCenter d r j' = x - packCenter d r j := by simp [v]; abel
    rw [hsub]
    have h0eq : (v + x) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
      change v ⟨0, by omega⟩ + x ⟨0, by omega⟩ = _; simp [hv0]
    have h1eq : (v + x) ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
      change v ⟨1, by omega⟩ + x ⟨1, by omega⟩ = _; simp [hv1]
    constructor
    · rintro ⟨hball, hΩ⟩
      exact ⟨hball, hshift (v + x) x h0eq h1eq
        (closedBall_packCenter_coord_in_unit hd hε_ub hr hm j hball) hΩ⟩
    · rintro ⟨hball, hΩ⟩
      have hball' : v + x ∈ Metric.closedBall (packCenter d r j') ((1 + √(d : ℝ) * ε) * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hsub]; exact hball
      exact ⟨hball, hshift x (v + x) h0eq.symm h1eq.symm
        (closedBall_packCenter_coord_in_unit hd hε_ub hr hm j' hball') hΩ⟩
  rw [Measure.real, Measure.real, ← hpre,
    (measurePreserving_add_left volume v).measure_preimage
      (measurableSet_closedBall.inter hΩ_meas).nullMeasurableSet]

theorem prismPackNbhd_subset_prismRegion (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    prismPackNbhd d ε r j ⊆ prismRegion d := Set.inter_subset_right

theorem prismPackBox_subset_prismPackNbhd {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) (hm : 4 * r + 3 * (m : ℝ) * r ≤ 1)
    (j : Fin (d - 2) → Fin m) :
    prismPackBox d ε r j ⊆ prismPackNbhd d ε r j := fun x hx ↦ by
  have hdist := dist_packBox_packCenter_le hε hr j (coord_sub_packCenter_of_mem_prismPackBox hx)
  have hball : x ∈ Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) := by
    rw [Metric.mem_closedBall]; linarith
  rw [mem_prismPackNbhd_iff]; refine ⟨hball, ?_⟩
  rw [mem_prismPackBox_iff] at hx; rw [mem_prismRegion_iff]
  have hεq := eps_le_quarter hd hε_ub
  have hεr_le : ε * r ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨fun h0 ↦ ⟨(hx.1 h0).1, by linarith [(hx.1 h0).2]⟩, hx.2.1,
    fun i hi ↦ closedBall_packCenter_coord_in_unit hd hε_ub hr hm j hball i hi⟩

theorem measurableSet_prismPackBox (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    MeasurableSet (prismPackBox d ε r j) :=
  (prismPackBox_eq_triangleBox d ε r j ▸ isClosed_triangleBox d _ _ _ _).measurableSet

theorem measurableSet_prismPackNbhd (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    MeasurableSet (prismPackNbhd d ε r j) :=
  (isClosed_closedBall.inter (isClosed_prismRegion d)).measurableSet

theorem pairwise_disjoint_prismPackNbhd {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) :
    Pairwise (fun j j' : Fin (d - 2) → Fin m ↦
      Disjoint (prismPackNbhd d ε r j) (prismPackNbhd d ε r j')) := fun _ _ hne ↦
  (pairwise_disjoint_packBall hd hε_ub hr hne).mono Set.inter_subset_left Set.inter_subset_left

theorem volume_real_prismPackBox {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (j : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real (prismPackBox d ε r j) = (ε * r) ^ d / 16 := by
  rw [prismPackBox_eq_triangleBox, volume_real_triangleBox (by omega) (mul_pos hε hr).le
    (by norm_num) _ _ (fun _ _ ↦ by linarith [mul_pos hε hr])]
  have hprod :
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1),
          ((packCenter d r j i + ε * r) - packCenter d r j i) = (ε * r) ^ (d - 2) := by
    calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), (ε * r) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = (ε * r) ^ (d - 2) := by rw [Finset.prod_const, card_filter_ge_two' (by omega)]
  rw [hprod]
  have hpow : (ε * r) ^ 2 * (ε * r) ^ (d - 2) = (ε * r) ^ d := by
    rw [← pow_add, show 2 + (d - 2) = d by omega]
  linarith

theorem volume_real_prismPackNbhd_eq {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) (hm : 4 * r + 3 * (m : ℝ) * r ≤ 1)
    (j j' : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real (prismPackNbhd d ε r j) =
      (volume : Measure (EuclideanSpaceDim d)).real (prismPackNbhd d ε r j') := by
  rw [prismPackNbhd_def, prismPackNbhd_def]
  exact volume_real_packNbhd_eq_of_edge_shift hd (isClosed_prismRegion d).measurableSet
    hε_ub hr hm (fun x y h0 h1 hrest hx ↦ by
      rw [mem_prismRegion_iff] at hx ⊢
      exact ⟨fun _ ↦ h0 ▸ hx.1 (by omega), fun _ ↦ h0 ▸ h1 ▸ hx.2.1 (by omega), hrest⟩) j j'

theorem volume_real_prismPackNbhd_le {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (j : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real (prismPackNbhd d ε r j) ≤
      (1 + √(d : ℝ) * ε) ^ d * ballVolume d r / 12 := by
  rw [prismPackNbhd_def, volume_real_closedBall_inter_eq_ball_inter (by omega) _ _ (by positivity)]
  calc (volume : Measure (EuclideanSpaceDim d)).real
        (Metric.ball (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ prismRegion d)
    ≤ ballVolume d ((1 + √(d : ℝ) * ε) * r) / 12 :=
      volume_real_ball_inter_prismRegion_le hd (by positivity) (packCenter d r j)
        (packCenter_zero (by omega) r j) (packCenter_one (by omega) r j)
    _ = (1 + √(d : ℝ) * ε) ^ d * ballVolume d r / 12 := by
      rw [ballVolume_eq_unitBallVolume_mul_pow, ballVolume_eq_unitBallVolume_mul_pow, mul_pow]; ring

theorem dist_le_imp_mem_prismPackNbhd {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {j : Fin (d - 2) → Fin m} {x y : EuclideanSpaceDim d}
    (hx : x ∈ prismPackBox d ε r j) (hy : y ∈ prismRegion d) (hdxy : dist x y ≤ r) :
    y ∈ prismPackNbhd d ε r j := by
  rw [mem_prismPackNbhd_iff]; refine ⟨?_, hy⟩; rw [Metric.mem_closedBall]
  have hxc := dist_packBox_packCenter_le hε hr j (coord_sub_packCenter_of_mem_prismPackBox hx)
  calc dist y (packCenter d r j) ≤ dist y x + dist x (packCenter d r j) := dist_triangle _ _ _
    _ = dist x y + dist x (packCenter d r j) := by rw [dist_comm]
    _ ≤ r + √(d : ℝ) * ε * r := add_le_add hdxy hxc
    _ = (1 + √(d : ℝ) * ε) * r := by ring

theorem diam_prismPackBox_le {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {j : Fin (d - 2) → Fin m} {x y : EuclideanSpaceDim d}
    (hx : x ∈ prismPackBox d ε r j) (hy : y ∈ prismPackBox d ε r j) :
    dist x y ≤ √(d : ℝ) * ε * r :=
  diam_of_coord_sub_le hε hr j (coord_sub_packCenter_of_mem_prismPackBox hx)
    (coord_sub_packCenter_of_mem_prismPackBox hy)

/-! ### Analogous Disjoint Box Packing for `unitCubeRegion d` -/

theorem cubePackNbhd_subset_unitCubeRegion (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    cubePackNbhd d ε r j ⊆ unitCubeRegion d := Set.inter_subset_right

theorem cubePackBox_subset_cubePackNbhd {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) (hm : 4 * r + 3 * (m : ℝ) * r ≤ 1)
    (j : Fin (d - 2) → Fin m) :
    cubePackBox d ε r j ⊆ cubePackNbhd d ε r j := fun x hx ↦ by
  have hdist := dist_packBox_packCenter_le hε hr j (coord_sub_packCenter_of_mem_cubePackBox hx)
  have hball : x ∈ Metric.closedBall (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) := by
    rw [Metric.mem_closedBall]; linarith
  rw [mem_cubePackNbhd_iff]; refine ⟨hball, ?_⟩
  rw [mem_cubePackBox_iff] at hx
  rw [mem_unitCubeRegion_iff]
  intro i
  have hεq := eps_le_quarter hd hε_ub
  have hεr_le : ε * r ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
    exact ⟨(hx.1 (by omega)).1, (hx.1 (by omega)).2.trans hεr_le⟩
  · by_cases hi1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]
      exact ⟨(hx.2.1 (by omega)).1, (hx.2.1 (by omega)).2.trans hεr_le⟩
    · exact closedBall_packCenter_coord_in_unit hd hε_ub hr hm j hball i (by omega)

theorem measurableSet_cubePackBox (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    MeasurableSet (cubePackBox d ε r j) :=
  (cubePackBox_eq_closedBox d ε r j ▸ isClosed_closedBox _ _).measurableSet

theorem measurableSet_cubePackNbhd (d : ℕ) {m : ℕ} (ε r : ℝ) (j : Fin (d - 2) → Fin m) :
    MeasurableSet (cubePackNbhd d ε r j) :=
  (isClosed_closedBall.inter (isClosed_unitCubeRegion d)).measurableSet

theorem pairwise_disjoint_cubePackNbhd {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) :
    Pairwise (fun j j' : Fin (d - 2) → Fin m ↦
      Disjoint (cubePackNbhd d ε r j) (cubePackNbhd d ε r j')) := fun _ _ hne ↦
  (pairwise_disjoint_packBall hd hε_ub hr hne).mono Set.inter_subset_left Set.inter_subset_left

theorem volume_real_cubePackBox {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (j : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real (cubePackBox d ε r j) = (ε * r) ^ d := by
  rw [cubePackBox_eq_closedBox, volume_real_closedBox fun _ ↦ by linarith [mul_pos hε hr]]
  calc ∏ i : Fin d, ((packCenter d r j i + ε * r) - packCenter d r j i)
    = ∏ _i : Fin d, (ε * r) := Finset.prod_congr rfl fun _ _ ↦ by ring
    _ = (ε * r) ^ d := by simp

theorem volume_real_cubePackNbhd_eq {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ}
    (hε_ub : ε ≤ 1 / (4 * √(d : ℝ))) (hr : 0 < r) (hm : 4 * r + 3 * (m : ℝ) * r ≤ 1)
    (j j' : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real (cubePackNbhd d ε r j) =
      (volume : Measure (EuclideanSpaceDim d)).real (cubePackNbhd d ε r j') := by
  rw [cubePackNbhd_def, cubePackNbhd_def]
  exact volume_real_packNbhd_eq_of_edge_shift hd
    (isClosed_unitCubeRegion d).measurableSet hε_ub hr hm
    (fun x y h0 h1 hrest hx ↦ by
      rw [mem_unitCubeRegion_iff] at hx ⊢
      intro i
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ← h0]; exact hx ⟨0, by omega⟩
      · by_cases hi1 : i.1 = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, ← h1]; exact hx ⟨1, by omega⟩
        · exact hrest i (by omega)) j j'

theorem volume_real_cubePackNbhd_le {d m : ℕ} (hd : 3 ≤ d) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (j : Fin (d - 2) → Fin m) :
    (volume : Measure (EuclideanSpaceDim d)).real (cubePackNbhd d ε r j) ≤
      (1 + √(d : ℝ) * ε) ^ d * ballVolume d r / 4 := by
  rw [cubePackNbhd_def, volume_real_closedBall_inter_eq_ball_inter (by omega) _ _ (by positivity)]
  calc (volume : Measure (EuclideanSpaceDim d)).real
        (Metric.ball (packCenter d r j) ((1 + √(d : ℝ) * ε) * r) ∩ unitCubeRegion d)
    ≤ ballVolume d ((1 + √(d : ℝ) * ε) * r) / 4 :=
      volume_real_ball_inter_unitCubeRegion_le hd (by positivity) (packCenter d r j)
        (packCenter_zero (by omega) r j) (packCenter_one (by omega) r j)
    _ = (1 + √(d : ℝ) * ε) ^ d * ballVolume d r / 4 := by
      rw [ballVolume_eq_unitBallVolume_mul_pow, ballVolume_eq_unitBallVolume_mul_pow, mul_pow]; ring

theorem dist_le_imp_mem_cubePackNbhd {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {j : Fin (d - 2) → Fin m} {x y : EuclideanSpaceDim d}
    (hx : x ∈ cubePackBox d ε r j) (hy : y ∈ unitCubeRegion d) (hdxy : dist x y ≤ r) :
    y ∈ cubePackNbhd d ε r j := by
  rw [mem_cubePackNbhd_iff]; refine ⟨?_, hy⟩; rw [Metric.mem_closedBall]
  have hxc := dist_packBox_packCenter_le hε hr j (coord_sub_packCenter_of_mem_cubePackBox hx)
  calc dist y (packCenter d r j) ≤ dist y x + dist x (packCenter d r j) := dist_triangle _ _ _
    _ = dist x y + dist x (packCenter d r j) := by rw [dist_comm]
    _ ≤ r + √(d : ℝ) * ε * r := add_le_add hdxy hxc
    _ = (1 + √(d : ℝ) * ε) * r := by ring

theorem diam_cubePackBox_le {d m : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {j : Fin (d - 2) → Fin m} {x y : EuclideanSpaceDim d}
    (hx : x ∈ cubePackBox d ε r j) (hy : y ∈ cubePackBox d ε r j) :
    dist x y ≤ √(d : ℝ) * ε * r :=
  diam_of_coord_sub_le hε hr j (coord_sub_packCenter_of_mem_cubePackBox hx)
    (coord_sub_packCenter_of_mem_cubePackBox hy)

/-! ### Public Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the hypotheses of Theorem 3 (`thm:Main3D`): for every dimension
$d \ge 3$, $k \in \mathbb{N}$, and $c \in \mathbb{R}$, `prismRegion d` and `scalingParam` jointly
inhabit `IsUnitVolumeCompactRegion`, `Convex`, `IsSimplyConnected`, `SatisfiesAssumptionI`, and
`IsScalingSolution`. -/
theorem exists_theorem3_hypotheses_inhabited {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ∃ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
      IsUnitVolumeCompactRegion d Ω ∧
      Convex ℝ Ω ∧
      IsSimplyConnected Ω ∧
      SatisfiesAssumptionI d Ω ∧
      IsScalingSolution d (boundaryArea d Ω) k c ξ :=
  ⟨prismRegion d, scalingParam d (boundaryArea d (prismRegion d)) k c,
    isUnitVolumeCompactRegion_prismRegion hd,
    convex_prismRegion d,
    isSimplyConnected_prismRegion d,
    satisfiesAssumptionI_prismRegion hd,
    isScalingSolution_scalingParam (by omega) (boundaryArea_prismRegion_pos hd) k c⟩

/-- Second non-vacuity witness for the hypotheses of Theorem 3 (`thm:Main3D`), witnessed by the
canonical unit hypercube `unitCubeRegion d`. -/
theorem exists_theorem3_hypotheses_inhabited_unitCube {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ∃ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
      IsUnitVolumeCompactRegion d Ω ∧
      Convex ℝ Ω ∧
      IsSimplyConnected Ω ∧
      SatisfiesAssumptionI d Ω ∧
      IsScalingSolution d (boundaryArea d Ω) k c ξ :=
  ⟨unitCubeRegion d, scalingParam d (boundaryArea d (unitCubeRegion d)) k c,
    isUnitVolumeCompactRegion_unitCubeRegion hd,
    convex_unitCubeRegion d,
    isSimplyConnected_unitCubeRegion d,
    satisfiesAssumptionI_unitCubeRegion hd,
    isScalingSolution_scalingParam (by omega) (boundaryArea_unitCubeRegion_pos hd) k c⟩

end Papers.arxiv_2507_11879
