module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_00892.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Planar `m`-Petal Family of Geometrically Regular Partitions

Explicit planar construction of the compact connected $m$-petal union `petalSet m` ($m \ge 2$) and
its $m$-tile partition `petalTiling m` in $\mathbb{R}^2$, formalized under standard Lean axioms.
For every $m \ge 2$, `petalSet m` is Hausdorff Ahlfors $2$-regular with uniform constants
independent of $m$, while `petalTiling m` is a geometrically regular partition with two-point
separation set $\{(0, 0), (2, 0)\}$ (separation dimension $0$, constants $C_1 = 1$, $C_2 = 2$,
$r_{\min} = 1 / (8m)$, $r_{\max} = 2$, $c = 1$) whose partition graph is the complete graph $K_m$
of chromatic number $m$.

## Main declarations

- **Definitions and API**: `Papers.arxiv_2501_00892.petalTile`,
  `Papers.arxiv_2501_00892.petalTile_def`, `Papers.arxiv_2501_00892.mem_petalTile_iff`,
  `Papers.arxiv_2501_00892.petalTile_injective`, `Papers.arxiv_2501_00892.petalSet`,
  `Papers.arxiv_2501_00892.petalSet_def`, `Papers.arxiv_2501_00892.mem_petalSet_iff`,
  `Papers.arxiv_2501_00892.petalTiling`, `Papers.arxiv_2501_00892.petalTiling_def`,
  `Papers.arxiv_2501_00892.mem_petalTiling_iff`.
- **Topology, partition, and separation set**: `Papers.arxiv_2501_00892.petalTile_compact`,
  `Papers.arxiv_2501_00892.petalTile_connected`, `Papers.arxiv_2501_00892.isCompact_petalSet`,
  `Papers.arxiv_2501_00892.isConnected_petalSet`,
  `Papers.arxiv_2501_00892.isTilePartition_petalTiling`,
  `Papers.arxiv_2501_00892.card_petalTiling`,
  `Papers.arxiv_2501_00892.separationSet_petalTiling_eq`,
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegularWith_separationSet_petalTiling`,
  `Papers.arxiv_2501_00892.separationDim_petalTiling_eq_zero`.
- **Uniform Ahlfors regularity, GRP, and chromatic number**:
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegularWith_petalSet`,
  `Papers.arxiv_2501_00892.isGeomRegularPartitionWith_petalTiling`,
  `Papers.arxiv_2501_00892.partitionGraph_petalTiling_eq_top`,
  `Papers.arxiv_2501_00892.partitionChromaticNumber_petalTiling`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`: planar $m$-petal family
  supporting the counterexamples to `\label{thm:main_theorem}`, and
  `\label{sec:proof}` in `Papers/arxiv_2501_00892/Errata.lean`.

## Formalization Notes

Provides the counterexample family documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00892

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Euclidean Coordinate Helpers -/

section EucHelpers

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp] private lemma vec2_apply_zero (x y : ℝ) : (vec2 x y) 0 = x := rfl
@[simp] private lemma vec2_apply_one (x y : ℝ) : (vec2 x y) 1 = y := rfl

private lemma euc2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma continuous_vec2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ vec2 (f a) (g a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

private lemma coord_abs_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q ∧ |p 1 - q 1| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]
  exact ⟨(Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 1 - q 1)]),
    (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 0 - q 0)])⟩

private lemma dist_le_of_coord_abs_le {p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |p 0 - q 0| ≤ r / 2) (h1 : |p 1 - q 1| ≤ r / 2) : dist p q ≤ r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]
  have hsq0 : (p 0 - q 0) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [abs_le.mp h0]
  have hsq1 : (p 1 - q 1) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [abs_le.mp h1]
  exact Real.sqrt_le_iff.mpr ⟨hr, by nlinarith⟩

end EucHelpers

/-! ### Planar `m`-Petal Family: Definitions, Topology, and Separation Set -/

section PetalDefinitions

/-- The $k$-th diamond-shaped petal in $\mathbb{R}^2$ of the $m$-petal family, spanning
$x \in [0, 2]$ between slopes $\frac{2k}{2m}$ and $\frac{2k + 1}{2m}$ from the left tip $(0, 0)$
and symmetrically from the right tip $(2, 0)$. -/
def petalTile (m : ℕ) (k : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (0 ≤ p 0 ∧ p 0 ≤ 1 ∧
      ((2 * (k : ℝ)) / (2 * (m : ℝ))) * p 0 ≤ p 1 ∧
      p 1 ≤ ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * p 0) ∨
    (1 ≤ p 0 ∧ p 0 ≤ 2 ∧
      ((2 * (k : ℝ)) / (2 * (m : ℝ))) * (2 - p 0) ≤ p 1 ∧
      p 1 ≤ ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * (2 - p 0))}

/-- Definitional unfolding of `petalTile`. -/
theorem petalTile_def (m : ℕ) (k : Fin m) :
    petalTile m k =
      {p | (0 ≤ p 0 ∧ p 0 ≤ 1 ∧
          ((2 * (k : ℝ)) / (2 * (m : ℝ))) * p 0 ≤ p 1 ∧
          p 1 ≤ ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * p 0) ∨
        (1 ≤ p 0 ∧ p 0 ≤ 2 ∧
          ((2 * (k : ℝ)) / (2 * (m : ℝ))) * (2 - p 0) ≤ p 1 ∧
          p 1 ≤ ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * (2 - p 0))} := by rfl

/-- Membership characterization for `petalTile`. -/
@[simp, grind =]
theorem mem_petalTile_iff {m : ℕ} {k : Fin m} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ petalTile m k ↔
      (0 ≤ p 0 ∧ p 0 ≤ 1 ∧
        ((2 * (k : ℝ)) / (2 * (m : ℝ))) * p 0 ≤ p 1 ∧
        p 1 ≤ ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * p 0) ∨
      (1 ≤ p 0 ∧ p 0 ≤ 2 ∧
        ((2 * (k : ℝ)) / (2 * (m : ℝ))) * (2 - p 0) ≤ p 1 ∧
        p 1 ≤ ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * (2 - p 0)) := by rfl

/-- The union $\bigcup_{k < m} \mathrm{petalTile}(m, k) \subseteq \mathbb{R}^2$ of all $m$
petals. -/
def petalSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k : Fin m, petalTile m k

/-- Definitional unfolding of `petalSet`. -/
theorem petalSet_def (m : ℕ) : petalSet m = ⋃ k : Fin m, petalTile m k := by rfl

/-- Membership characterization for `petalSet`. -/
@[simp, grind =]
theorem mem_petalSet_iff {m : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ petalSet m ↔ ∃ k : Fin m, p ∈ petalTile m k := by exact mem_iUnion

/-- The $m$-petal tile collection $\{\mathrm{petalTile}(m, k) \mid k \in \mathrm{Fin}\ m\}$. -/
def petalTiling (m : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) := Set.range (petalTile m)

/-- Definitional unfolding of `petalTiling`. -/
theorem petalTiling_def (m : ℕ) : petalTiling m = Set.range (petalTile m) := by rfl

/-- Membership characterization for `petalTiling`. -/
@[simp, grind =]
theorem mem_petalTiling_iff {m : ℕ} {t : Set (EuclideanSpace ℝ (Fin 2))} :
    t ∈ petalTiling m ↔ ∃ k : Fin m, petalTile m k = t := by rfl

private noncomputable def aSlope (m : ℕ) (k : Fin m) : ℝ := (2 * (k : ℝ)) / (2 * (m : ℝ))
private noncomputable def bSlope (m : ℕ) (k : Fin m) : ℝ := (2 * (k : ℝ) + 1) / (2 * (m : ℝ))
private noncomputable def tent (x : ℝ) : ℝ := min x (2 - x)

private lemma m_pos_of_fin {m : ℕ} (k : Fin m) : 0 < (m : ℝ) := by
  exact_mod_cast Nat.zero_lt_of_lt k.2

private lemma slopes_bounds {m : ℕ} (k : Fin m) :
    0 ≤ aSlope m k ∧ aSlope m k < bSlope m k ∧ bSlope m k ≤ 1 ∧
      bSlope m k - aSlope m k = 1 / (2 * (m : ℝ)) := by
  have hm : 0 < (m : ℝ) := m_pos_of_fin k
  have hk_lt : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
  dsimp [aSlope, bSlope]
  exact ⟨by positivity, div_lt_div_of_pos_right (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith), by field_simp [hm.ne']; ring⟩

private lemma bSlope_lt_aSlope_of_lt {m : ℕ} {k₁ k₂ : Fin m} (hlt : k₁ < k₂) :
    bSlope m k₁ < aSlope m k₂ := by
  have hm : 0 < (m : ℝ) := m_pos_of_fin k₁
  have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  dsimp [aSlope, bSlope]; exact div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma mem_petalTile_iff_tent {m : ℕ} {k : Fin m} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ petalTile m k ↔
      0 ≤ p 0 ∧ p 0 ≤ 2 ∧ aSlope m k * tent (p 0) ≤ p 1 ∧ p 1 ≤ bSlope m k * tent (p 0) := by
  rw [mem_petalTile_iff]; dsimp [aSlope, bSlope, tent]
  refine ⟨?_, fun ⟨h0, h2, ha, hb⟩ ↦ ?_⟩
  · rintro (⟨h0, h1, ha, hb⟩ | ⟨h1, h2, ha, hb⟩)
    · rw [min_eq_left (by linarith)]; exact ⟨h0, by linarith, ha, hb⟩
    · rw [min_eq_right (by linarith)]; exact ⟨by linarith, h2, ha, hb⟩
  · rcases le_total (p 0) 1 with hle | hge
    · rw [min_eq_left (by linarith)] at ha hb; exact .inl ⟨h0, hle, ha, hb⟩
    · rw [min_eq_right (by linarith)] at ha hb; exact .inr ⟨hge, h2, ha, hb⟩

private lemma tent_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : 0 ≤ tent x ∧ tent x ≤ 1 := by
  dsimp [tent]; refine ⟨le_min hx0 (by linarith), ?_⟩
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma tent_of_le_one {x : ℝ} (hx : x ≤ 1) : tent x = x := min_eq_left (by linarith)

private lemma tent_eq_zero_iff {x : ℝ} : tent x = 0 ↔ x = 0 ∨ x = 2 := by
  dsimp [tent]; rcases le_total x 1 with h | h
  · rw [min_eq_left (by linarith)]
    exact ⟨fun hx ↦ .inl hx, fun hx ↦ hx.elim id fun _ ↦ by linarith⟩
  · rw [min_eq_right (by linarith)]
    exact ⟨fun hx ↦ .inr (by linarith),
      fun hx ↦ hx.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

private lemma mem_petalTile_coord_bounds {m : ℕ} {k : Fin m} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ petalTile m k) : (0 ≤ p 0 ∧ p 0 ≤ 2) ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  have hp_t := mem_petalTile_iff_tent.mp hp
  have ht := tent_bounds hp_t.1 hp_t.2.1
  have hs := slopes_bounds k
  exact ⟨⟨hp_t.1, hp_t.2.1⟩, (mul_nonneg hs.1 ht.1).trans hp_t.2.2.1,
    hp_t.2.2.2.trans ((mul_le_of_le_one_left ht.1 hs.2.2.1).trans ht.2)⟩

private lemma leftTip_mem_petalTile (m : ℕ) (k : Fin m) : vec2 0 0 ∈ petalTile m k := by
  rw [mem_petalTile_iff_tent]; simp [tent]

private lemma rightTip_mem_petalTile (m : ℕ) (k : Fin m) : vec2 2 0 ∈ petalTile m k := by
  rw [mem_petalTile_iff_tent]; simp [tent]

private noncomputable def reflX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 - p 0) (p 1)

private lemma reflX_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (reflX p) (reflX q) = dist p q := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [reflX, vec2_apply_zero, vec2_apply_one, Real.dist_eq]
  congr 2; rw [show 2 - p 0 - (2 - q 0) = -(p 0 - q 0) by ring, abs_neg]

private lemma reflX_mem_petalTile_iff {m : ℕ} {k : Fin m} {p : EuclideanSpace ℝ (Fin 2)} :
    reflX p ∈ petalTile m k ↔ p ∈ petalTile m k := by
  have htent (x : ℝ) : tent (2 - x) = tent x := by
    dsimp [tent]; rw [show 2 - (2 - x) = x by ring, min_comm]
  simp only [mem_petalTile_iff_tent, reflX, vec2_apply_zero, vec2_apply_one, htent]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, h3, h4⟩⟩

private lemma reflX_mem_petalSet_iff {m : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    reflX p ∈ petalSet m ↔ p ∈ petalSet m := by
  simp only [mem_petalSet_iff, reflX_mem_petalTile_iff]

private noncomputable def petalParam (m : ℕ) (k : Fin m) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 q.1 (((1 - q.2) * aSlope m k + q.2 * bSlope m k) * tent q.1)

private lemma continuous_petalParam (m : ℕ) (k : Fin m) : Continuous (petalParam m k) :=
  continuous_vec2 continuous_fst
    ((((continuous_const.sub continuous_snd).mul continuous_const).add
      (continuous_snd.mul continuous_const)).mul
      (continuous_fst.min (continuous_const.sub continuous_fst)))

private lemma petalTile_eq_image_box (m : ℕ) (k : Fin m) :
    petalTile m k = petalParam m k '' (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) := by
  have hs := slopes_bounds k
  ext p; rw [mem_petalTile_iff_tent, mem_image]
  constructor
  · rintro ⟨hp0, hp2, ha, hb⟩
    rcases (tent_bounds hp0 hp2).1.eq_or_lt with ht0 | ht_pos
    · have hp1 : p 1 = 0 := by
        rw [← ht0, mul_zero] at ha; rw [← ht0, mul_zero] at hb; linarith
      exact ⟨(p 0, 0), ⟨⟨hp0, hp2⟩, ⟨le_rfl, zero_le_one⟩⟩,
        euc2_ext (by simp [petalParam]) (by simp [petalParam, ← ht0, hp1])⟩
    · let t : ℝ := (p 1 / tent (p 0) - aSlope m k) / (bSlope m k - aSlope m k)
      have hba_pos : 0 < bSlope m k - aSlope m k := sub_pos.mpr hs.2.1
      have hdiv_lo : aSlope m k ≤ p 1 / tent (p 0) := (le_div_iff₀ ht_pos).mpr ha
      have hdiv_hi : p 1 / tent (p 0) ≤ bSlope m k := (div_le_iff₀ ht_pos).mpr hb
      refine ⟨(p 0, t), ⟨⟨hp0, hp2⟩,
          ⟨div_nonneg (sub_nonneg.mpr hdiv_lo) hba_pos.le,
           (div_le_one hba_pos).mpr (by linarith)⟩⟩,
        euc2_ext (by simp [petalParam]) ?_⟩
      dsimp [petalParam]
      have halg : (1 - t) * aSlope m k + t * bSlope m k = p 1 / tent (p 0) := by
        dsimp [t]; field_simp [hba_pos.ne']; ring
      rw [halg, div_mul_cancel₀ _ ht_pos.ne']
  · rintro ⟨⟨u, t⟩, ⟨⟨hu0, hu2⟩, ⟨ht0, ht1⟩⟩, rfl⟩
    dsimp at hu0 hu2 ht0 ht1
    have htent_nn := (tent_bounds hu0 hu2).1
    dsimp [petalParam]
    exact ⟨hu0, hu2, mul_le_mul_of_nonneg_right (by nlinarith [hs.2.1]) htent_nn,
      mul_le_mul_of_nonneg_right (by nlinarith [hs.2.1]) htent_nn⟩

/-- Every petal `petalTile m k` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem petalTile_compact (m : ℕ) (k : Fin m) : IsCompact (petalTile m k) := by
  rw [petalTile_eq_image_box]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_petalParam m k)

/-- Every petal `petalTile m k` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem petalTile_connected (m : ℕ) (k : Fin m) : IsConnected (petalTile m k) := by
  rw [petalTile_eq_image_box]
  exact ((isConnected_Icc (by norm_num : (0 : ℝ) ≤ 2)).prod
    (isConnected_Icc zero_le_one)).image _ (continuous_petalParam m k).continuousOn

/-- The $m$-petal union `petalSet m` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_petalSet (m : ℕ) : IsCompact (petalSet m) :=
  isCompact_iUnion fun k ↦ petalTile_compact m k

/-- For $m \ge 1$, `petalSet m` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_petalSet {m : ℕ} (hm : 1 ≤ m) : IsConnected (petalSet m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [petalSet_def]
  exact IsConnected.iUnion_of_reflTransGen (fun k ↦ petalTile_connected m k)
    fun i j ↦ Relation.ReflTransGen.single
      ⟨vec2 0 0, leftTip_mem_petalTile m i, leftTip_mem_petalTile m j⟩

private lemma petalTile_inter_eq_tips {m : ℕ} {k₁ k₂ : Fin m} (hne : k₁ ≠ k₂) :
    petalTile m k₁ ∩ petalTile m k₂ = {vec2 0 0, vec2 2 0} := by
  refine Subset.antisymm (fun p ⟨hp1, hp2⟩ ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_petalTile_iff_tent] at hp1 hp2
    have htent_zero : tent (p 0) = 0 := by
      have htnn := (tent_bounds hp1.1 hp1.2.1).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith [bSlope_lt_aSlope_of_lt hlt, hp2.2.2.1.trans hp1.2.2.2]
      · nlinarith [bSlope_lt_aSlope_of_lt hgt, hp1.2.2.1.trans hp2.2.2.2]
    have hp1_eq : p 1 = 0 := by
      have ha := hp1.2.2.1; have hb := hp1.2.2.2
      rw [htent_zero, mul_zero] at ha; rw [htent_zero, mul_zero] at hb; linarith
    rcases tent_eq_zero_iff.mp htent_zero with hx0 | hx2
    · exact .inl (euc2_ext (by simp [hx0]) (by simp [hp1_eq]))
    · exact .inr (euc2_ext (by simp [hx2]) (by simp [hp1_eq]))
  · rcases hp with rfl | rfl
    · exact ⟨leftTip_mem_petalTile m k₁, leftTip_mem_petalTile m k₂⟩
    · exact ⟨rightTip_mem_petalTile m k₁, rightTip_mem_petalTile m k₂⟩

/-- Distinct indices in `Fin m` define distinct petals in `petalTile m`. -/
theorem petalTile_injective (m : ℕ) : Function.Injective (petalTile m) := by
  intro k₁ k₂ heq; by_contra hne
  have hs := slopes_bounds k₁
  let p : EuclideanSpace ℝ (Fin 2) := vec2 1 (aSlope m k₁)
  have hp1 : p ∈ petalTile m k₁ := by
    rw [mem_petalTile_iff_tent, vec2_apply_zero, vec2_apply_one, tent_of_le_one le_rfl, mul_one,
      mul_one]
    exact ⟨zero_le_one, by norm_num, le_rfl, hs.2.1.le⟩
  have hp_inter : p ∈ petalTile m k₁ ∩ petalTile m k₂ := ⟨hp1, heq ▸ hp1⟩
  rw [petalTile_inter_eq_tips hne] at hp_inter
  rcases hp_inter with h0 | h2 <;>
    (have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ‹_›; simp [p] at this)

private lemma leftTip_notMem_relInterior_petalTile {m : ℕ} {k j : Fin m} (hne : j ≠ k) :
    vec2 0 0 ∉ relInterior (petalSet m) (petalTile m k) := by
  have hs := slopes_bounds j
  have ha_le1 : aSlope m j ≤ 1 := hs.2.1.le.trans hs.2.2.1
  intro hrel
  obtain ⟨_, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hrel
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  let q : EuclideanSpace ℝ (Fin 2) := vec2 (δ / 2) (aSlope m j * (δ / 2))
  have hq_j : q ∈ petalTile m j := by
    rw [mem_petalTile_iff_tent, vec2_apply_zero, vec2_apply_one, tent_of_le_one (by linarith)]
    exact ⟨by positivity, by linarith, le_rfl,
      mul_le_mul_of_nonneg_right hs.2.1.le (by positivity)⟩
  have hq_ball : q ∈ ball (vec2 0 0) r := by
    rw [mem_ball]
    refine (dist_le_of_coord_abs_le (half_pos hr).le ?_ ?_).trans_lt (half_lt_self hr)
    · simp only [q, vec2_apply_zero, sub_zero, abs_of_pos (half_pos hδ_pos)]
      linarith [min_le_left (r / 2) 1]
    · simp only [q, vec2_apply_one, sub_zero]
      rw [abs_of_nonneg (mul_nonneg hs.1 (by positivity))]
      nlinarith [min_le_left (r / 2) 1]
  have hq_inter : q ∈ petalTile m j ∩ petalTile m k :=
    ⟨hq_j, hsub ⟨mem_petalSet_iff.mpr ⟨j, hq_j⟩, hq_ball⟩⟩
  rw [petalTile_inter_eq_tips hne] at hq_inter
  rcases hq_inter with h0 | h2 <;>
    (have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ‹_›;
     simp only [q, vec2_apply_zero] at this; linarith)

private lemma tips_notMem_relInterior_petalTile {m : ℕ} {k j : Fin m} (hne : j ≠ k) :
    vec2 0 0 ∉ relInterior (petalSet m) (petalTile m k) ∧
      vec2 2 0 ∉ relInterior (petalSet m) (petalTile m k) := by
  refine ⟨leftTip_notMem_relInterior_petalTile hne, fun hrel ↦ ?_⟩
  obtain ⟨_, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hrel
  refine leftTip_notMem_relInterior_petalTile hne (mem_relInterior_iff_ball.mpr
    ⟨mem_petalSet_iff.mpr ⟨k, leftTip_mem_petalTile m k⟩, r, hr, fun y ⟨hy_set, hy_ball⟩ ↦ ?_⟩)
  refine reflX_mem_petalTile_iff.mp (hsub ⟨reflX_mem_petalSet_iff.mpr hy_set, ?_⟩)
  rw [mem_ball] at hy_ball ⊢
  have htip : vec2 2 0 = reflX (vec2 0 0) := euc2_ext (by simp [reflX]) (by simp [reflX])
  rwa [htip, reflX_dist]

private lemma relInterior_petalTile_eq {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    relInterior (petalSet m) (petalTile m k) = petalTile m k \ {vec2 0 0, vec2 2 0} := by
  let j : Fin m := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj_ne : j ≠ k := by
    dsimp [j]; split_ifs with hk0
    · intro h; have hval : 1 = k.1 := congrArg Fin.val h; omega
    · intro h; exact hk0 (congrArg Fin.val h).symm
  have hnot := tips_notMem_relInterior_petalTile hj_ne
  refine Subset.antisymm (fun p hp ↦ ⟨relInterior_subset _ _ hp, ?_⟩) (fun p ⟨hp_k, hp_not⟩ ↦ ?_)
  · rintro (rfl | rfl)
    · exact hnot.1 hp
    · exact hnot.2 hp
  · let others : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i ∈ ({k}ᶜ : Set (Fin m)), petalTile m i
    have hclosed : IsClosed others :=
      (Set.toFinite _).isClosed_biUnion fun i _ ↦ (petalTile_compact m i).isClosed
    have hp_not_others : p ∉ others := by
      simp only [others, mem_iUnion, mem_compl_iff, mem_singleton_iff, not_exists]
      exact fun i hi hpi ↦ hp_not ((petalTile_inter_eq_tips hi).subset ⟨hpi, hp_k⟩)
    rw [mem_relInterior_iff]
    refine ⟨mem_petalSet_iff.mpr ⟨k, hp_k⟩, othersᶜ, hclosed.isOpen_compl, hp_not_others, ?_⟩
    rintro q ⟨hq_set, hq_compl⟩
    obtain ⟨i, hqi⟩ := mem_petalSet_iff.mp hq_set
    by_cases hik : i = k
    · exact hik ▸ hqi
    · exact absurd (mem_iUnion₂.mpr ⟨i, hik, hqi⟩) hq_compl

/-- For every $m : \mathbb{N}$, `petalTiling m` is a genuine tile partition of `petalSet m`. -/
theorem isTilePartition_petalTiling (m : ℕ) : IsTilePartition (petalSet m) (petalTiling m) := by
  rw [isTilePartition_iff]
  refine ⟨(Set.finite_range (petalTile m)).countable,
    fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨petalTile_compact m k, petalTile_connected m k⟩,
    by rw [petalTiling_def, petalSet_def, sUnion_range], ?_⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  have hkne : k₁ ≠ k₂ := fun h ↦ hne (congrArg (petalTile m) h)
  rw [Function.onFun, Set.disjoint_left]; intro p hp1 hp2
  have hnot := tips_notMem_relInterior_petalTile hkne.symm
  rcases (petalTile_inter_eq_tips hkne).subset
    ⟨relInterior_subset _ _ hp1, relInterior_subset _ _ hp2⟩ with rfl | rfl
  · exact hnot.1 hp1
  · exact hnot.2 hp1

/-- The $m$-petal partition `petalTiling m` consists of exactly $m$ distinct tiles. -/
theorem card_petalTiling (m : ℕ) : (petalTiling m).ncard = m := by
  rw [petalTiling_def, ← image_univ, Set.ncard_image_of_injective _ (petalTile_injective m),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For $m \ge 2$, the separation set of `petalTiling m` is the two-point set
$\{(0, 0), (2, 0)\}$. -/
theorem separationSet_petalTiling_eq {m : ℕ} (hm : 2 ≤ m) :
    separationSet (petalSet m) (petalTiling m) = {!₂[0, 0], !₂[2, 0]} := by
  change separationSet (petalSet m) (petalTiling m) = {vec2 0 0, vec2 2 0}
  ext p; rw [mem_separationSet_iff]
  constructor
  · rintro ⟨hp_set, hnot⟩
    obtain ⟨k, hpk⟩ := mem_petalSet_iff.mp hp_set
    have hnot_k := hnot (petalTile m k) ⟨k, rfl⟩
    rw [relInterior_petalTile_eq hm k, Set.mem_sdiff, not_and] at hnot_k
    exact not_not.mp (hnot_k hpk)
  · intro hp_tips
    have hk0 : Fin m := ⟨0, by omega⟩
    have hp_set : p ∈ petalSet m := by
      rcases hp_tips with rfl | rfl
      · exact mem_petalSet_iff.mpr ⟨hk0, leftTip_mem_petalTile m hk0⟩
      · exact mem_petalSet_iff.mpr ⟨hk0, rightTip_mem_petalTile m hk0⟩
    refine ⟨hp_set, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [relInterior_petalTile_eq hm k, Set.mem_sdiff]
    exact fun h ↦ h.2 hp_tips

/-- For $m \ge 2$, the separation set of `petalTiling m` is Hausdorff Ahlfors
$(0, 1, 2)$-regular, with dimension $0$ and regularity constants $C_1 = 1, C_2 = 2$ independent of
$m$. -/
theorem isHausdorffAhlforsRegularWith_separationSet_petalTiling {m : ℕ} (hm : 2 ≤ m) :
    IsHausdorffAhlforsRegularWith 0 1 2 (separationSet (petalSet m) (petalTiling m)) := by
  rw [separationSet_petalTiling_eq hm]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {vec2 0 0, vec2 2 0}
  change IsHausdorffAhlforsRegularWith 0 1 2 S
  have hfin : S.Finite := (finite_singleton _).insert _
  have hne : vec2 0 0 ≠ vec2 2 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num at this
  have hcard : (S.ncard : ℝ) = 2 := by dsimp [S]; rw [Set.ncard_pair hne]; norm_num
  have hreg := isHausdorffAhlforsRegularWith_zero_of_finite hfin
  rwa [hcard, show max (2 : ℝ) 1 = 2 by norm_num] at hreg

/-- For $m \ge 2$, the separation dimension of `petalTiling m` equals $0$. -/
theorem separationDim_petalTiling_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    separationDim (petalSet m) (petalTiling m) = 0 :=
  separationDim_eq_of_dimH le_rfl
    (isHausdorffAhlforsRegularWith_separationSet_petalTiling hm).dimH_eq

end PetalDefinitions

/-! ### Uniform Ahlfors `2`-Regularity of `petalSet m` -/

section UniformAhlforsRegularity

private noncomputable def toEuc2 (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 q.1 q.2

private lemma measurePreserving_toEuc2 :
    MeasurePreserving toEuc2 (volume : Measure (ℝ × ℝ)) volume := by
  have heq : toEuc2 = (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘ (@MeasurableEquiv.finTwoArrow ℝ _).symm := by
    ext ⟨u, v⟩ i; fin_cases i <;> rfl
  rw [heq]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma le_volume_of_vertical_slices {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) {u₁ u₂ H : ℝ} (hu : u₁ ≤ u₂)
    (hslice : ∀ u ∈ Icc u₁ u₂, ENNReal.ofReal H ≤ volume {v : ℝ | vec2 u v ∈ S}) :
    ENNReal.ofReal ((u₂ - u₁) * H) ≤ volume S := by
  have hmeas_pre : MeasurableSet (toEuc2 ⁻¹' S) :=
    hS.preimage (continuous_vec2 continuous_fst continuous_snd).measurable
  rw [← measurePreserving_toEuc2.measure_preimage hS.nullMeasurableSet]
  change ENNReal.ofReal ((u₂ - u₁) * H) ≤ (volume.prod volume) (toEuc2 ⁻¹' S)
  rw [Measure.prod_apply hmeas_pre]
  calc ENNReal.ofReal ((u₂ - u₁) * H)
      = volume (Icc u₁ u₂) * ENNReal.ofReal H := by
        rw [ENNReal.ofReal_mul (sub_nonneg.mpr hu), Real.volume_Icc]
    _ = ∫⁻ _u in Icc u₁ u₂, ENNReal.ofReal H := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ u in Icc u₁ u₂, volume (Prod.mk u ⁻¹' (toEuc2 ⁻¹' S)) :=
        setLIntegral_mono' measurableSet_Icc fun u hu_mem ↦ hslice u hu_mem
    _ ≤ ∫⁻ u, volume (Prod.mk u ⁻¹' (toEuc2 ⁻¹' S)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl

private lemma pairwiseDisjoint_petalIntervals {m : ℕ} {u : ℝ} (hu : 0 < u) :
    (Set.univ : Set (Fin m)).PairwiseDisjoint
      (fun j : Fin m ↦ Icc (aSlope m j * u) (bSlope m j * u)) := by
  intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro v hv1 hv2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hv1.2, hv2.1, mul_lt_mul_of_pos_right (bSlope_lt_aSlope_of_lt hlt) hu]
  · linarith [hv2.2, hv1.1, mul_lt_mul_of_pos_right (bSlope_lt_aSlope_of_lt hgt) hu]

private lemma slice_measure_ge_of_finset {m : ℕ} {V : Set ℝ} {u : ℝ} (hu : 0 < u)
    (J : Finset (Fin m))
    (hsub : ∀ j ∈ J, Icc (aSlope m j * u) (bSlope m j * u) ⊆ V) :
    ENNReal.ofReal ((J.card : ℝ) * (u / (2 * (m : ℝ)))) ≤ volume V := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · simp
  have hdisj : (J : Set (Fin m)).PairwiseDisjoint
      (fun j : Fin m ↦ Icc (aSlope m j * u) (bSlope m j * u)) :=
    (pairwiseDisjoint_petalIntervals hu).subset (subset_univ _)
  have hlen (j : Fin m) :
      volume (Icc (aSlope m j * u) (bSlope m j * u)) = ENNReal.ofReal (u / (2 * (m : ℝ))) := by
    rw [Real.volume_Icc]; congr 1
    calc bSlope m j * u - aSlope m j * u = (bSlope m j - aSlope m j) * u := by ring
      _ = u / (2 * (m : ℝ)) := by rw [(slopes_bounds j).2.2.2]; ring
  calc ENNReal.ofReal ((J.card : ℝ) * (u / (2 * (m : ℝ))))
      = ∑ j ∈ J, volume (Icc (aSlope m j * u) (bSlope m j * u)) := by
        simp_rw [hlen, Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = volume (⋃ j ∈ J, Icc (aSlope m j * u) (bSlope m j * u)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Icc).symm
    _ ≤ volume V := measure_mono (iUnion₂_subset hsub)

private lemma single_petal_small_r_slices {m : ℕ} (k : Fin m) {x : EuclideanSpace ℝ (Fin 2)}
    (hxk : x ∈ petalTile m k) (hx0_pos : 0 < x 0) (hx0_le1 : x 0 ≤ 1) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ x 0 / (8 * (m : ℝ))) :
    ∀ u ∈ Icc (x 0 - ρ / 4) (x 0),
      ENNReal.ofReal (ρ / 4) ≤ volume {v : ℝ | vec2 u v ∈ petalSet m ∩ closedBall x ρ} := by
  have hm : 0 < (m : ℝ) := m_pos_of_fin k
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.zero_lt_of_lt k.2
  have hs := slopes_bounds k
  have hxk_tent := mem_petalTile_iff_tent.mp hxk
  rw [tent_of_le_one hx0_le1] at hxk_tent
  have hρ_le_x8 : ρ ≤ x 0 / 8 := by
    calc ρ ≤ x 0 / (8 * (m : ℝ)) := hρ_le
      _ ≤ x 0 / (8 * 1) := div_le_div_of_nonneg_left hx0_pos.le (by positivity) (by linarith)
      _ = x 0 / 8 := by ring
  have hwidth : 4 * ρ ≤ (bSlope m k - aSlope m k) * x 0 := by
    rw [hs.2.2.2, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 8 * m)).mp hρ_le]
  let v₁ : ℝ := if x 1 ≤ (aSlope m k + bSlope m k) / 2 * x 0 then x 1 else x 1 - ρ / 2
  let v₂ : ℝ := if x 1 ≤ (aSlope m k + bSlope m k) / 2 * x 0 then x 1 + ρ / 4 else x 1 - ρ / 4
  have hv_diff : v₂ - v₁ = ρ / 4 := by dsimp [v₁, v₂]; split_ifs <;> ring
  intro u ⟨hu1, hu2⟩
  have hu_pos : 0 ≤ u := by linarith
  have hu_le1 : u ≤ 1 := hu2.trans hx0_le1
  calc ENNReal.ofReal (ρ / 4) = volume (Icc v₁ v₂) := by rw [Real.volume_Icc, hv_diff]
    _ ≤ volume {v : ℝ | vec2 u v ∈ petalSet m ∩ closedBall x ρ} := by
        refine measure_mono fun v ⟨hv1, hv2⟩ ↦ ⟨mem_petalSet_iff.mpr ⟨k, ?_⟩, ?_⟩
        · rw [mem_petalTile_iff_tent, vec2_apply_zero, vec2_apply_one, tent_of_le_one hu_le1]
          refine ⟨hu_pos, by linarith, ?_, ?_⟩
          · dsimp [v₁] at hv1; split_ifs at hv1 with hmid
            · exact (mul_le_mul_of_nonneg_left hu2 hs.1).trans (hxk_tent.2.2.1.trans hv1)
            · push Not at hmid
              exact (mul_le_mul_of_nonneg_left hu2 hs.1).trans (by linarith)
          · dsimp [v₂] at hv2
            have hb_step : bSlope m k * (ρ / 4) ≤ ρ / 4 := by nlinarith [hs.2.2.1]
            split_ifs at hv2 with hmid
            · exact hv2.trans ((by linarith : x 1 + ρ / 4 ≤ bSlope m k * (x 0 - ρ / 4)).trans
                (mul_le_mul_of_nonneg_left hu1 (hs.1.trans hs.2.1.le)))
            · exact hv2.trans ((by linarith [hxk_tent.2.2.2] :
                x 1 - ρ / 4 ≤ bSlope m k * (x 0 - ρ / 4)).trans
                (mul_le_mul_of_nonneg_left hu1 (hs.1.trans hs.2.1.le)))
        · rw [mem_closedBall]; refine dist_le_of_coord_abs_le hρ_pos.le ?_ ?_
          · rw [vec2_apply_zero, abs_le]; exact ⟨by linarith, by linarith⟩
          · rw [vec2_apply_one]; dsimp [v₁, v₂] at hv1 hv2
            split_ifs at hv1 hv2 <;> (rw [abs_le]; exact ⟨by linarith, by linarith⟩)

private lemma many_petal_large_r_slices {m : ℕ} (hm_pos : 0 < (m : ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx0_le1 : x 0 ≤ 1) (hx1_nn : 0 ≤ x 1) (hx1_le_x0 : x 1 ≤ x 0)
    {r : ℝ} (hr : 0 < r) (hx_tip : r / 2 < x 0) (hr_mid : 32 * x 0 / (m : ℝ) ≤ r) :
    ∀ u ∈ Icc (x 0 - r / 8) (x 0),
      ENNReal.ofReal (r / 32) ≤ volume {v : ℝ | vec2 u v ∈ petalSet m ∩ closedBall x r} := by
  let v₁ : ℝ := if r / 4 ≤ x 1 then x 1 - r / 4 else x 1
  let v₂ : ℝ := if r / 4 ≤ x 1 then x 1 - r / 8 else x 1 + r / 8
  have hv_diff : v₂ - v₁ = r / 8 := by dsimp [v₁, v₂]; split_ifs <;> ring
  have hv1_nn : 0 ≤ v₁ := by dsimp [v₁]; split_ifs <;> linarith
  have hv2_le_u1 : v₂ ≤ x 0 - r / 8 := by dsimp [v₂]; split_ifs <;> linarith
  intro u ⟨hu1, hu2⟩
  have hu_pos : 0 < u := by linarith
  have hu_le1 : u ≤ 1 := hu2.trans hx0_le1
  let P : ℝ := u / (m : ℝ)
  have hP_pos : 0 < P := by positivity
  have hP_le : P ≤ r / 32 := by
    dsimp [P]; rw [div_le_iff₀ hm_pos]; linarith [(div_le_iff₀ hm_pos).mp hr_mid]
  let lo : ℕ := ⌊v₁ / P⌋₊ + 1
  let hi : ℕ := ⌊v₂ / P⌋₊
  have hhi_bound : ∀ n < hi, n < m := fun n hn ↦ by
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
    have hfl : (hi : ℝ) ≤ v₂ / P := Nat.floor_le (div_nonneg (by linarith) hP_pos.le)
    have hmul : ((n + 1 : ℕ) : ℝ) * P ≤ (m : ℝ) * P := by
      calc ((n + 1 : ℕ) : ℝ) * P ≤ (v₂ / P) * P :=
            mul_le_mul_of_nonneg_right (hn1.trans hfl) hP_pos.le
        _ = v₂ := div_mul_cancel₀ v₂ hP_pos.ne'
        _ ≤ u := hv2_le_u1.trans hu1
        _ = (m : ℝ) * P := by dsimp [P]; field_simp [hm_pos.ne']
    have hle_m : n + 1 ≤ m := by exact_mod_cast le_of_mul_le_mul_right hmul hP_pos
    omega
  let J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < hi)
  have hJ_card : J.card = hi - lo := by
    rw [← Nat.card_Ico lo hi]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    intro n hn; obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
    exact ⟨⟨n, hhi_bound n hn_hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_lo, hn_hi⟩, rfl⟩
  have hfl_lo : (⌊v₁ / P⌋₊ : ℝ) ≤ v₁ / P := Nat.floor_le (div_nonneg hv1_nn hP_pos.le)
  have hfl_hi : v₂ / P - 1 < (hi : ℝ) := by dsimp [hi]; linarith [Nat.lt_floor_add_one (v₂ / P)]
  have hquot : 4 ≤ (v₂ - v₁) / P := by rw [hv_diff, le_div_iff₀ hP_pos]; linarith
  have hquot_half : r / (16 * P) ≤ (v₂ - v₁) / P - 2 := by
    have heq : r / (16 * P) = ((v₂ - v₁) / P) / 2 := by
      rw [hv_diff]; field_simp [hP_pos.ne']; ring
    linarith
  have hdiff_real : r / (16 * P) ≤ (hi : ℝ) - (lo : ℝ) := by
    have hlo_cast : (lo : ℝ) = (⌊v₁ / P⌋₊ : ℝ) + 1 := by dsimp [lo]; push_cast; rfl
    linarith [(sub_div v₂ v₁ P).symm]
  have hlo_le_hi : lo ≤ hi := by
    have hlt : (lo : ℝ) < (hi : ℝ) := by
      have : 0 < r / (16 * P) := by positivity
      linarith
    exact_mod_cast hlt.le
  have hcard_mul : r / 32 ≤ (J.card : ℝ) * (u / (2 * (m : ℝ))) := by
    rw [hJ_card, Nat.cast_sub hlo_le_hi, show u / (2 * (m : ℝ)) = P / 2 by dsimp [P]; ring]
    calc r / 32 = (r / (16 * P)) * (P / 2) := by field_simp [hP_pos.ne']; ring
      _ ≤ ((hi : ℝ) - (lo : ℝ)) * (P / 2) := mul_le_mul_of_nonneg_right hdiff_real (by positivity)
  refine (ENNReal.ofReal_le_ofReal hcard_mul).trans
    (slice_measure_ge_of_finset hu_pos J fun j hj v ⟨hv_lo, hv_hi⟩ ↦ ?_)
  obtain ⟨_, hn_lo, hn_hi⟩ := Finset.mem_filter.mp hj
  have hv_ge_v1 : v₁ ≤ v := by
    have h1 : v₁ / P < (j.1 : ℝ) := by
      have hn_ge : ((⌊v₁ / P⌋₊ + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hn_lo
      push_cast at hn_ge; linarith [Nat.lt_floor_add_one (v₁ / P)]
    have ha_eq : aSlope m j * u = (j.1 : ℝ) * P := by dsimp [aSlope, P]; field_simp [hm_pos.ne']
    linarith [((div_lt_iff₀ hP_pos).mp h1).le]
  have hv_le_v2 : v ≤ v₂ := by
    have hn1 : ((j.1 : ℝ) + 1) ≤ (hi : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn_hi
    have h2 : ((j.1 : ℝ) + 1) * P ≤ v₂ :=
      (le_div_iff₀ hP_pos).mp (hn1.trans (Nat.floor_le (div_nonneg (by linarith) hP_pos.le)))
    have hb_le : bSlope m j * u ≤ ((j.1 : ℝ) + 1) * P := by
      dsimp [bSlope, P]
      calc ((2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ))) * u
          ≤ ((2 * (j.1 : ℝ) + 2) / (2 * (m : ℝ))) * u :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) hu_pos.le
        _ = ((j.1 : ℝ) + 1) * (u / (m : ℝ)) := by field_simp [hm_pos.ne']
    linarith
  refine ⟨mem_petalSet_iff.mpr ⟨j, ?_⟩, ?_⟩
  · rw [mem_petalTile_iff_tent, vec2_apply_zero, vec2_apply_one, tent_of_le_one hu_le1]
    exact ⟨hu_pos.le, by linarith, hv_lo, hv_hi⟩
  · rw [mem_closedBall]; refine dist_le_of_coord_abs_le hr.le ?_ ?_
    · rw [vec2_apply_zero, abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [vec2_apply_one]; dsimp [v₁, v₂] at hv_ge_v1 hv_le_v2
      split_ifs at hv_ge_v1 hv_le_v2 <;> (rw [abs_le]; exact ⟨by linarith, by linarith⟩)

private lemma petalSet_slice_witness {m : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ petalSet m) (hx0_le1 : x 0 ≤ 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ u₁ u₂ H : ℝ, u₁ ≤ u₂ ∧ (1 / 1048576 : ℝ) * r ^ 2 ≤ (u₂ - u₁) * H ∧
      ∀ u ∈ Icc u₁ u₂,
        ENNReal.ofReal H ≤ volume {v : ℝ | vec2 u v ∈ petalSet m ∩ closedBall x r} := by
  obtain ⟨k, hxk⟩ := mem_petalSet_iff.mp hx
  have hm_pos : 0 < (m : ℝ) := m_pos_of_fin k
  have hs := slopes_bounds k
  have hxk_tent := mem_petalTile_iff_tent.mp hxk
  rw [tent_of_le_one hx0_le1] at hxk_tent
  have hx1_nn : 0 ≤ x 1 := (mul_nonneg hs.1 hxk_tent.1).trans hxk_tent.2.2.1
  have hx1_le_x0 : x 1 ≤ x 0 := hxk_tent.2.2.2.trans (mul_le_of_le_one_left hxk_tent.1 hs.2.2.1)
  by_cases hx_tip : x 0 ≤ r / 2
  · refine ⟨r / 8, r / 4, r / 16, by linarith, by nlinarith, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
    have hu_pos : 0 < u := by linarith
    have hcard_eq : ((Finset.univ : Finset (Fin m)).card : ℝ) * (u / (2 * (m : ℝ))) = u / 2 := by
      rw [Finset.card_univ, Fintype.card_fin]; field_simp [hm_pos.ne']
    refine (ENNReal.ofReal_le_ofReal (by linarith : r / 16 ≤ u / 2)).trans ?_
    rw [← hcard_eq]
    refine slice_measure_ge_of_finset hu_pos Finset.univ fun j _ v ⟨hv1, hv2⟩ ↦ ?_
    have hsj := slopes_bounds j
    have hv_nn : 0 ≤ v := (mul_nonneg hsj.1 hu_pos.le).trans hv1
    have hv_le_u : v ≤ u := hv2.trans (mul_le_of_le_one_left hu_pos.le hsj.2.2.1)
    refine ⟨mem_petalSet_iff.mpr ⟨j, ?_⟩, ?_⟩
    · rw [mem_petalTile_iff_tent, vec2_apply_zero, vec2_apply_one, tent_of_le_one (by linarith)]
      exact ⟨hu_pos.le, by linarith, hv1, hv2⟩
    · rw [mem_closedBall]; refine dist_le_of_coord_abs_le hr.le ?_ ?_ <;>
        (simp only [vec2_apply_zero, vec2_apply_one]; rw [abs_le]
         exact ⟨by linarith, by linarith⟩)
  · push Not at hx_tip
    have hx0_pos : 0 < x 0 := by linarith
    by_cases hr_small : r ≤ x 0 / (8 * (m : ℝ))
    · exact ⟨x 0 - r / 4, x 0, r / 4, by linarith, by nlinarith,
        single_petal_small_r_slices k hxk hx0_pos hx0_le1 hr hr_small⟩
    · push Not at hr_small
      by_cases hr_mid : r < 32 * x 0 / (m : ℝ)
      · let ρ : ℝ := x 0 / (8 * (m : ℝ))
        have hρ_pos : 0 < ρ := by positivity
        have hρ_ge : r / 256 ≤ ρ := by
          dsimp [ρ]; rw [le_div_iff₀ (by positivity)]; linarith [(lt_div_iff₀ hm_pos).mp hr_mid]
        have hcoef : (1 / 1048576 : ℝ) * r ^ 2 ≤ (x 0 - (x 0 - ρ / 4)) * (ρ / 4) := by
          calc (1 / 1048576 : ℝ) * r ^ 2 = (1 / 16 : ℝ) * (r / 256) ^ 2 := by ring
            _ ≤ (1 / 16 : ℝ) * ρ ^ 2 := by gcongr
            _ = (x 0 - (x 0 - ρ / 4)) * (ρ / 4) := by ring
        exact ⟨x 0 - ρ / 4, x 0, ρ / 4, by linarith, hcoef, fun u hu ↦
          (single_petal_small_r_slices k hxk hx0_pos hx0_le1 hρ_pos le_rfl u hu).trans
            (measure_mono fun _ hv ↦ ⟨hv.1, closedBall_subset_closedBall hr_small.le hv.2⟩)⟩
      · push Not at hr_mid
        exact ⟨x 0 - r / 8, x 0, r / 32, by linarith, by nlinarith,
          many_petal_large_r_slices hm_pos hx0_le1 hx1_nn hx1_le_x0 hr hx_tip hr_mid⟩

private lemma isAhlforsRegularUpTo_petalSet (m : ℕ) :
    MeasureTheory.IsAhlforsRegularUpTo volume 2 (1 / 1048576) 4 1 (petalSet m) := by
  rw [MeasureTheory.isAhlforsRegularUpTo_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, zero_lt_one, fun x hx r hr hr1 ↦ ?_⟩
  have hr_lt1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one ▸ hr1)
  have hmeas : MeasurableSet (petalSet m ∩ closedBall x r) :=
    (isCompact_petalSet m).isClosed.measurableSet.inter measurableSet_closedBall
  rw [Real.rpow_two]; refine ⟨?_, ?_⟩
  · rcases le_total (x 0) 1 with hx_left | _
    · obtain ⟨u₁, u₂, H, hu, harea, hslice⟩ := petalSet_slice_witness hx hx_left hr hr_lt1
      exact (ENNReal.ofReal_le_ofReal harea).trans (le_volume_of_vertical_slices hmeas hu hslice)
    · have hx' : reflX x ∈ petalSet m := reflX_mem_petalSet_iff.mpr hx
      have hx'_left : (reflX x) 0 ≤ 1 := by
        obtain ⟨_, hxk⟩ := mem_petalSet_iff.mp hx
        have hx2 := (mem_petalTile_coord_bounds hxk).1.2
        simp only [reflX, vec2_apply_zero]; linarith
      obtain ⟨u₁, u₂, H, hu, harea, hslice⟩ := petalSet_slice_witness hx' hx'_left hr hr_lt1
      have harea' : (1 / 1048576 : ℝ) * r ^ 2 ≤ ((2 - u₁) - (2 - u₂)) * H := by linarith
      refine (ENNReal.ofReal_le_ofReal harea').trans
        (le_volume_of_vertical_slices hmeas (by linarith) fun w ⟨hw1, hw2⟩ ↦ ?_)
      have hset_eq : {v : ℝ | vec2 w v ∈ petalSet m ∩ closedBall x r} =
          {v : ℝ | vec2 (2 - w) v ∈ petalSet m ∩ closedBall (reflX x) r} := by
        ext v
        change vec2 w v ∈ petalSet m ∩ closedBall x r ↔
          reflX (vec2 w v) ∈ petalSet m ∩ closedBall (reflX x) r
        rw [mem_inter_iff, mem_inter_iff, reflX_mem_petalSet_iff,
          mem_closedBall, mem_closedBall, reflX_dist]
      rw [hset_eq]; exact hslice (2 - w) ⟨by linarith, by linarith⟩
  · have hsub_pre : toEuc2 ⁻¹' closedBall x r ⊆
        Icc (x 0 - r) (x 0 + r) ×ˢ Icc (x 1 - r) (x 1 + r) := by
      rintro ⟨u, v⟩ huv
      rw [mem_preimage, mem_closedBall] at huv
      dsimp [toEuc2] at huv
      obtain ⟨h0, h1⟩ := coord_abs_le_dist (vec2 u v) x
      simp only [vec2_apply_zero, vec2_apply_one, abs_le] at h0 h1
      simp only [mem_prod, mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    calc volume (petalSet m ∩ closedBall x r)
        ≤ volume (closedBall x r) := measure_mono inter_subset_right
      _ = (volume.prod volume) (toEuc2 ⁻¹' closedBall x r) := by
          rw [← measurePreserving_toEuc2.measure_preimage
            measurableSet_closedBall.nullMeasurableSet]; rfl
      _ ≤ (volume.prod volume) (Icc (x 0 - r) (x 0 + r) ×ˢ Icc (x 1 - r) (x 1 + r)) :=
          measure_mono hsub_pre
      _ = ENNReal.ofReal (4 * r ^ 2) := by
          rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
            show x 0 + r - (x 0 - r) = 2 * r by ring, show x 1 + r - (x 1 - r) = 2 * r by ring,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma diam_petalSet_le_three (m : ℕ) : diam (petalSet m) ≤ 3 := by
  refine diam_le_of_forall_dist_le (by norm_num) fun p hp q hq ↦ ?_
  obtain ⟨_, hpk⟩ := mem_petalSet_iff.mp hp
  obtain ⟨_, hqk⟩ := mem_petalSet_iff.mp hq
  have hp_bd := mem_petalTile_coord_bounds hpk
  have hq_bd := mem_petalTile_coord_bounds hqk
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]
  have hsq0 : (p 0 - q 0) ^ 2 ≤ 4 := by nlinarith [hp_bd.1.1, hp_bd.1.2, hq_bd.1.1, hq_bd.1.2]
  have hsq1 : (p 1 - q 1) ^ 2 ≤ 1 := by nlinarith [hp_bd.2.1, hp_bd.2.2, hq_bd.2.1, hq_bd.2.2]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

private lemma volume_petalSet_le_two (m : ℕ) : volume (petalSet m) ≤ 2 := by
  have hsub_pre : toEuc2 ⁻¹' petalSet m ⊆ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ huv
    obtain ⟨_, hpk⟩ := mem_petalSet_iff.mp huv
    have hbd := mem_petalTile_coord_bounds hpk
    simp only [toEuc2, vec2_apply_zero, vec2_apply_one] at hbd
    simp only [mem_prod, mem_Icc]; exact hbd
  calc volume (petalSet m)
      = (volume.prod volume) (toEuc2 ⁻¹' petalSet m) := by
        rw [← measurePreserving_toEuc2.measure_preimage
          (isCompact_petalSet m).isClosed.measurableSet.nullMeasurableSet]; rfl
    _ ≤ (volume.prod volume) (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) := measure_mono hsub_pre
    _ = 2 := by rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num

private lemma isHausdorffAhlforsRegularWith_mono_consts {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d C₁ C₂ C₁' C₂' : ℝ} {F : Set X}
    (h : IsHausdorffAhlforsRegularWith d C₁ C₂ F) (hC₁'_pos : 0 < C₁') (hC₁' : C₁' ≤ C₁)
    (hC₂' : C₂ ≤ C₂') : IsHausdorffAhlforsRegularWith d C₁' C₂' F := by
  rw [isHausdorffAhlforsRegularWith_iff] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, hC₁'_pos, h.2.2.2.2.1.trans_le hC₂', fun x hx r hr hrd ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2.2.2.2.2 x hx r hr hrd
  have hrpow : 0 ≤ r ^ d := Real.rpow_nonneg hr.le d
  exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁' hrpow)).trans hlo,
    hhi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₂' hrpow))⟩

/-- There exist positive constants $C_{1, F}, C_{2, F} > 0$ **independent of $m$** such that for
every $m \ge 2$, `petalSet m` is Hausdorff Ahlfors $(2, C_{1, F}, C_{2, F})$-regular. -/
theorem isHausdorffAhlforsRegularWith_petalSet :
    ∃ C₁F C₂F : ℝ, 0 < C₁F ∧ 0 < C₂F ∧
      ∀ m : ℕ, 2 ≤ m → IsHausdorffAhlforsRegularWith 2 C₁F C₂F (petalSet m) := by
  let c₁ : ℝ := 1 / 1048576; let c₂ : ℝ := 4
  let C₁F : ℝ := c₁ / c₂ * (1 / 6) ^ (2 : ℝ)
  let C₂F : ℝ := max (10 ^ (2 : ℝ) * c₂ / c₁) (4 ^ (2 : ℝ) / c₁ * 2 / (1 / 2) ^ (2 : ℝ))
  refine ⟨C₁F, C₂F, by positivity, by positivity, fun m hm ↦ ?_⟩
  have hne : (petalSet m).Nonempty := (isConnected_petalSet (by omega)).nonempty
  have hraw := isHausdorffAhlforsRegularWith_of_isAhlforsRegularUpTo
    (isCompact_petalSet m) hne (isAhlforsRegularUpTo_petalSet m)
  have hmin1 : (min (1 : ℝ≥0∞) 1).toReal = 1 := by simp
  refine isHausdorffAhlforsRegularWith_mono_consts hraw (by positivity) ?_ ?_
  · rw [hmin1]
    have hdiam_max : max (diam (petalSet m)) 1 ≤ 3 :=
      max_le (diam_petalSet_le_three m) (by norm_num)
    have hmax_pos : 0 < max (diam (petalSet m)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmin_ge : (1 / 6 : ℝ) ≤ min (1 / 2) ((1 / 2) / max (diam (petalSet m)) 1) :=
      le_min (by norm_num) ((le_div_iff₀ hmax_pos).mpr (by linarith))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hmin_ge (by norm_num)) (by positivity)
  · rw [hmin1]; refine max_le_max le_rfl ?_
    have hvol_le : (volume (petalSet m)).toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (volume_petalSet_le_two m)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol_le (by positivity)) (by positivity)

end UniformAhlforsRegularity

/-! ### GRP Verification, Partition Graph, and Chromatic Number -/

section PetalGRP

/-- For every $m \ge 2$, `petalTiling m` is a geometrically regular partition of `petalSet m` with
parameters $r_{\min} = 1 / (8m)$, $r_{\max} = 2$, $c = 1$, and $d_{\mathrm{sep}} = 0$. -/
theorem isGeomRegularPartitionWith_petalTiling {m : ℕ} (hm : 2 ≤ m) :
    IsGeomRegularPartitionWith (petalSet m) (petalTiling m) (1 / (8 * (m : ℝ))) 2 1 0 := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by positivity
  rw [isGeomRegularPartitionWith_iff]
  refine ⟨isTilePartition_petalTiling m, by positivity,
    (div_le_one_of_le₀ (by linarith) (by positivity)).trans (by norm_num), ?_,
    (isHausdorffAhlforsRegularWith_separationSet_petalTiling hm).isHausdorffAhlforsRegular,
    zero_lt_one, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have hs := slopes_bounds k
    let yk : ℝ := (aSlope m k + bSlope m k) / 2
    let xk : EuclideanSpace ℝ (Fin 2) := vec2 1 yk
    have hxk_mem : xk ∈ petalTile m k := by
      rw [mem_petalTile_iff_tent, vec2_apply_zero, vec2_apply_one, tent_of_le_one le_rfl, mul_one,
        mul_one]
      exact ⟨zero_le_one, by norm_num, by dsimp [yk]; linarith [hs.2.1],
        by dsimp [yk]; linarith [hs.2.1]⟩
    refine ⟨xk, hxk_mem, ?_, ?_⟩
    · rintro p ⟨hp_set, hp_ball⟩
      obtain ⟨j, hpj⟩ := mem_petalSet_iff.mp hp_set
      by_cases hjk : j = k
      · exact hjk ▸ hpj
      exfalso; rw [mem_ball] at hp_ball
      have hcoord := coord_abs_le_dist p xk
      have hp0_lt : |p 0 - 1| < 1 / (8 * (m : ℝ)) :=
        hcoord.1.trans_lt (by simpa only [xk, vec2_apply_zero] using hp_ball)
      have hp1_lt : |p 1 - yk| < 1 / (8 * (m : ℝ)) :=
        hcoord.2.trans_lt (by simpa only [xk, vec2_apply_one] using hp_ball)
      have hpj_t := mem_petalTile_iff_tent.mp hpj
      have htent_bd := tent_bounds hpj_t.1 hpj_t.2.1
      have htent_gt : 1 - 1 / (8 * (m : ℝ)) < tent (p 0) := by
        dsimp [tent]; rw [abs_lt] at hp0_lt; exact lt_min (by linarith) (by linarith)
      have h28 : 1 / (2 * (m : ℝ)) = 4 * (1 / (8 * (m : ℝ))) := by field_simp [hm_pos.ne']; ring
      have hyk_a : yk = aSlope m k + 2 * (1 / (8 * (m : ℝ))) := by dsimp [yk]; linarith [hs.2.2.2]
      have hyk_b : yk = bSlope m k - 2 * (1 / (8 * (m : ℝ))) := by dsimp [yk]; linarith [hs.2.2.2]
      have hr_pos : 0 < 1 / (8 * (m : ℝ)) := by positivity
      rw [abs_lt] at hp1_lt
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hbj_le : bSlope m j ≤ aSlope m k - 1 / (2 * (m : ℝ)) := by
          dsimp [bSlope, aSlope]
          have hj : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          field_simp [hm_pos.ne']; linarith
        have hp1_le : p 1 ≤ aSlope m k - 1 / (2 * (m : ℝ)) :=
          hpj_t.2.2.2.trans ((mul_le_of_le_one_right
            ((slopes_bounds j).1.trans (slopes_bounds j).2.1.le) htent_bd.2).trans hbj_le)
        linarith
      · have haj_ge : bSlope m k + 1 / (2 * (m : ℝ)) ≤ aSlope m j := by
          dsimp [bSlope, aSlope]
          have hj : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          field_simp [hm_pos.ne']; linarith
        have hsj := slopes_bounds j
        have h1 : aSlope m j * (1 - 1 / (8 * (m : ℝ))) ≤ p 1 :=
          (mul_le_mul_of_nonneg_left htent_gt.le hsj.1).trans hpj_t.2.2.1
        have h2 : aSlope m j * (1 / (8 * (m : ℝ))) ≤ 1 / (8 * (m : ℝ)) :=
          mul_le_of_le_one_left hr_pos.le (hsj.2.1.le.trans hsj.2.2.1)
        linarith
    · intro p hp
      refine ⟨mem_petalSet_iff.mpr ⟨k, hp⟩, mem_ball.mpr ?_⟩
      have hp_bd := mem_petalTile_coord_bounds hp
      have hyk_bd : 0 ≤ yk ∧ yk ≤ 1 := ⟨by dsimp [yk]; linarith [hs.1, hs.2.1],
        by dsimp [yk]; linarith [hs.2.1, hs.2.2.1]⟩
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [xk, vec2_apply_zero, vec2_apply_one, Real.dist_eq, sq_abs]
      have hsq0 : (p 0 - 1) ^ 2 ≤ 1 := by nlinarith [hp_bd.1.1, hp_bd.1.2]
      have hsq1 : (p 1 - yk) ^ 2 ≤ 1 := by nlinarith [hp_bd.2.1, hp_bd.2.2, hyk_bd.1, hyk_bd.2]
      exact (Real.sqrt_lt' (by positivity)).mpr (by linarith)
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _ _
    refine ⟨vec2 0 0, ?_, ?_⟩
    · rw [separationSet_petalTiling_eq hm]; exact .inl rfl
    · rw [separationSet_petalTiling_eq hm]
      change {vec2 0 0, vec2 2 0} ∩ ball (vec2 0 0) (1 * (1 / (8 * (m : ℝ)))) ⊆ _
      rintro q ⟨hq_tips, hq_ball⟩
      rcases hq_tips with rfl | rfl
      · exact ⟨subset_closure (leftTip_mem_petalTile m k₁),
          subset_closure (leftTip_mem_petalTile m k₂)⟩
      · exfalso; rw [mem_ball] at hq_ball
        have hdist := (coord_abs_le_dist (vec2 2 0) (vec2 0 0)).1.trans_lt hq_ball
        simp only [vec2_apply_zero, sub_zero, one_mul] at hdist
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdist
        linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 8 * m) (by positivity)]

/-- For every $m : \mathbb{N}$, the partition graph of `petalTiling m` at $r_{\min} = 1 / (8m)$
and $c = 1$ is the complete graph on `petalTiling m`. -/
theorem partitionGraph_petalTiling_eq_top (m : ℕ) :
    partitionGraph (petalSet m) (petalTiling m) (1 / (8 * (m : ℝ))) 1 = ⊤ := by
  ext u v; simp only [SimpleGraph.top_adj]
  rcases lt_or_ge m 2 with hm_lt | hm
  · have hsub : Subsingleton (petalTiling m) :=
      ⟨fun ⟨_, ⟨k₁, rfl⟩⟩ ⟨_, ⟨k₂, rfl⟩⟩ ↦ Subtype.ext (congrArg (petalTile m) (by omega))⟩
    exact ⟨fun h ↦ False.elim (((partitionGraph _ _ _ _).ne_of_adj h) (Subsingleton.elim u v)),
      fun h ↦ False.elim (h (Subsingleton.elim u v))⟩
  · rw [partitionGraph_adj_iff_inter_nonempty (isGeomRegularPartitionWith_petalTiling hm)]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    obtain ⟨k₁, hk₁⟩ := u.2; obtain ⟨k₂, hk₂⟩ := v.2
    exact ⟨vec2 0 0, hk₁ ▸ leftTip_mem_petalTile m k₁, hk₂ ▸ leftTip_mem_petalTile m k₂⟩

/-- For every $m : \mathbb{N}$, the partition graph of `petalTiling m` at $r_{\min} = 1 / (8m)$
and $c = 1$ is the complete graph $K_m$, with chromatic number $m$. -/
theorem partitionChromaticNumber_petalTiling (m : ℕ) :
    partitionChromaticNumber (petalSet m) (petalTiling m) (1 / (8 * (m : ℝ))) 1 = m := by
  rw [partitionChromaticNumber_def, partitionGraph_petalTiling_eq_top,
    SimpleGraph.chromaticNumber_top_eq_enat_card]
  let e : Fin m ≃ petalTiling m := Equiv.ofInjective (petalTile m) (petalTile_injective m)
  rw [← ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

end PetalGRP

end Papers.arxiv_2501_00892
