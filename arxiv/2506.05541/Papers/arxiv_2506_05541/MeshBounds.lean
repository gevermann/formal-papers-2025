module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danilo Antonio Caprio, "The coordinate functions of the Heighway dragon curve", arXiv:2506.05541
(2025-06-24), https://arxiv.org/abs/2506.05541. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.MeshCovering
public import Papers.arxiv_2506_05541.CoordinateFunctions

/-!
# Dyadic Mesh-Covering Upper and Lower Bounds for Dragon Curve Graphs

This module formalizes the dyadic $2^{-k}$-mesh covering upper bound (Lemma `\label{cover}`) and
non-covering lower bounds (Lemma `\label{noncover}` for rational angles as well as the uniform
bound valid for every non-degenerate angle $\theta \in (\pi / 3, 5\pi / 3) \setminus \{\pi\}$)
for the planar graphs $X_\theta$ and $Y_\theta$ in `EuclideanSpace ℝ (Fin 2)` from Section 3 of
Danilo Antonio Caprio, *The coordinate functions of the Heighway dragon curve* (`arXiv:2506.05541`).

## Main declarations

- **Cover & non-cover count formulas**: `Papers.arxiv_2506_05541.dragonCoverCount`,
  `Papers.arxiv_2506_05541.dragonCoverCount_def`, `Papers.arxiv_2506_05541.dragonNonCoverCount`,
  `Papers.arxiv_2506_05541.dragonNonCoverCount_def`.
- **Upper covering bound (Lemma `\label{cover}`)**:
  `Papers.arxiv_2506_05541.hasMeshCover_dragonGraphX`,
  `Papers.arxiv_2506_05541.hasMeshCover_dragonGraphY`.
- **Lower non-covering bounds (Lemma `\label{noncover}`)**:
  `Papers.arxiv_2506_05541.not_hasMeshCover_dragonGraphX`,
  `Papers.arxiv_2506_05541.not_hasMeshCover_dragonGraphY`,
  `Papers.arxiv_2506_05541.not_hasMeshCover_dragonGraphX_of_rat`,
  `Papers.arxiv_2506_05541.not_hasMeshCover_dragonGraphY_of_rat`.
- **Intersecting mesh-cube count (Remark 1)**:
  `Papers.arxiv_2506_05541.meshIntersectingCount`,
  `Papers.arxiv_2506_05541.meshIntersectingCount_def`,
  `Papers.arxiv_2506_05541.meshCoveringNumber_le_meshIntersectingCount`,
  `Papers.arxiv_2506_05541.meshIntersectingCount_le_nine_mul_meshCoveringNumber`,
  `Papers.arxiv_2506_05541.meshIntersectingCount_ne_top_of_isBounded`.

## Source correspondence

- Section 2, Remark 1 (line 366, `dragoncurve.tex`): `meshIntersectingCount` and its two-sided
  comparison `meshCoveringNumber ≤ meshIntersectingCount ≤ 9 * meshCoveringNumber`.
- Section 3, Lemma `\label{cover}` (lines 444–467, `dragoncurve.tex`):
  `dragonCoverCount`, `hasMeshCover_dragonGraphX`, `hasMeshCover_dragonGraphY`.
- Section 3, Lemma `\label{noncover}` (lines 550–622): `dragonNonCoverCount`,
  `not_hasMeshCover_dragonGraphX_of_rat`, `not_hasMeshCover_dragonGraphY_of_rat`, and their uniform
  extensions `not_hasMeshCover_dragonGraphX`, `not_hasMeshCover_dragonGraphY` to all
  $\theta \in (\pi / 3, 5\pi / 3) \setminus \{\pi\}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05541

open Filter Set
open scoped Topology unitInterval

/-! ### Covering and Non-Covering Count Formulas -/

section Definitions

/-- Upper $2^{-k}$-mesh cover count bound from Lemma `\label{cover}`:
$$2^k \left\lfloor \frac{2^{k+1}}{|2\cos\alpha|^{k-1}(|2\cos\alpha| - 1)} \right\rfloor + 2^k.$$ -/
noncomputable def dragonCoverCount (θ : ℝ) (k : ℕ) : ℕ :=
  2 ^ k *
      Nat.floor
        ((2 : ℝ) ^ (k + 1) /
          (|2 * Real.cos (dragonAlpha θ)| ^ (k - 1) *
            (|2 * Real.cos (dragonAlpha θ)| - 1))) +
    2 ^ k

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonCoverCount`. -/
theorem dragonCoverCount_def (θ : ℝ) (k : ℕ) :
    dragonCoverCount θ k =
      2 ^ k *
          Nat.floor
            ((2 : ℝ) ^ (k + 1) /
              (|2 * Real.cos (dragonAlpha θ)| ^ (k - 1) *
                (|2 * Real.cos (dragonAlpha θ)| - 1))) +
        2 ^ k :=
  rfl

/-- Lower $2^{-k}$-mesh non-cover count bound with trigonometric threshold parameter $c$:
$$2^{k-1} \left\lfloor \frac{c}{2 (\cos \alpha)^k} \right\rfloor.$$ -/
noncomputable def dragonNonCoverCount (θ c : ℝ) (k : ℕ) : ℕ :=
  2 ^ (k - 1) * Nat.floor (c / (2 * Real.cos (dragonAlpha θ) ^ k))

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonNonCoverCount`. -/
theorem dragonNonCoverCount_def (θ c : ℝ) (k : ℕ) :
    dragonNonCoverCount θ c k = 2 ^ (k - 1) * Nat.floor (c / (2 * Real.cos (dragonAlpha θ) ^ k)) :=
  rfl

end Definitions

/-! ### Dyadic Mesh Covering Upper Bound (Lemma `\label{cover}`) -/

section UpperMeshCover

private lemma two_mul_sin_lt_quadratic {α : ℝ}
    (h2c_gt : 1 < 2 * Real.cos α) :
    2 * |Real.sin α| < 1 + 2 * (2 * Real.cos α) - (2 * Real.cos α) ^ 2 := by
  let r : ℝ := 2 * Real.cos α
  let x : ℝ := r - 1
  have hr_le : r ≤ 2 := by dsimp [r]; linarith [Real.cos_le_one α]
  have hx_pos : 0 < x := by dsimp [x, r]; linarith
  have hx_le : x ≤ 1 := by dsimp [x, r]; linarith
  have hpoly_pos : 0 < 1 + 2 * r - r ^ 2 := by
    have heq : 1 + 2 * r - r ^ 2 = 2 - x ^ 2 := by dsimp [x]; ring
    rw [heq]
    nlinarith
  have hsq_lt : (2 * |Real.sin α|) ^ 2 < (1 + 2 * r - r ^ 2) ^ 2 := by
    have hsin2 : (2 * |Real.sin α|) ^ 2 = 4 - r ^ 2 := by
      rw [mul_pow, sq_abs]
      have hsc : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := Real.sin_sq α
      dsimp [r]
      rw [hsc]
      ring
    have hdiff : (1 + 2 * r - r ^ 2) ^ 2 - (4 - r ^ 2) = x ^ 4 + (1 - x) * (1 + 3 * x) := by
      have hr_eq : r = x + 1 := by dsimp [x]; ring
      rw [hr_eq]
      ring
    have hx4 : 0 < x ^ 4 := pow_pos hx_pos 4
    have hrem : 0 ≤ (1 - x) * (1 + 3 * x) := mul_nonneg (by linarith) (by linarith)
    linarith [hsin2, hdiff, hx4, hrem]
  have habs : |(2 * |Real.sin α|)| < |1 + 2 * r - r ^ 2| := sq_lt_sq.mp hsq_lt
  rwa [abs_of_nonneg (by positivity), abs_of_pos hpoly_pos] at habs

private lemma sharp_oscillation_bound_lt_paper_ratio {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) {k : ℕ} (hk : 1 ≤ k) :
    ((2 * Real.cos (dragonAlpha θ) - 1 + 2 * |Real.sin (dragonAlpha θ)|) /
        ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1))) *
        (2 : ℝ) ^ k + 2 <
      (2 : ℝ) ^ (k + 1) /
        (|2 * Real.cos (dragonAlpha θ)| ^ (k - 1) * (|2 * Real.cos (dragonAlpha θ)| - 1)) := by
  let α : ℝ := dragonAlpha θ
  let r : ℝ := 2 * Real.cos α
  let s : ℝ := |Real.sin α|
  have hr_gt : 1 < r := one_lt_two_mul_cos_dragonAlpha hθ
  have hr_le : r ≤ 2 := by dsimp [r]; linarith [Real.cos_le_one α]
  have hr_pos : 0 < r := by linarith
  have hrm1_pos : 0 < r - 1 := by linarith
  have h2s : 2 * s < 1 + 2 * r - r ^ 2 := two_mul_sin_lt_quadratic hr_gt
  have hbase : 2 * r * (r - 1) < 2 * (r + 1 - 2 * s) := by nlinarith
  have hpow2r : (1 : ℝ) ≤ (2 / r) ^ (k - 1) := one_le_pow₀ ((one_le_div hr_pos).mpr hr_le)
  have hr_sub_pos : 0 < r + 1 - 2 * s := by nlinarith
  have hstep1 : 2 < (2 / r) ^ k * ((r + 1 - 2 * s) / (r - 1)) := by
    have hpow_split : (2 / r) ^ k = (2 / r) * (2 / r) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hdiv1 : 2 < (2 / r) * ((r + 1 - 2 * s) / (r - 1)) := by
      rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hr_pos hrm1_pos)]
      calc
        2 * (r * (r - 1)) = 2 * r * (r - 1) := by ring
        _ < 2 * (r + 1 - 2 * s) := hbase
    have hnonneg : 0 ≤ (2 / r) * ((r + 1 - 2 * s) / (r - 1)) := by positivity
    calc
      (2 : ℝ) < (2 / r) * ((r + 1 - 2 * s) / (r - 1)) := hdiv1
      _ = ((2 / r) * ((r + 1 - 2 * s) / (r - 1))) * 1 := (mul_one _).symm
      _ ≤ ((2 / r) * ((r + 1 - 2 * s) / (r - 1))) * (2 / r) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow2r hnonneg
      _ = (2 / r) ^ k * ((r + 1 - 2 * s) / (r - 1)) := by rw [hpow_split]; ring
  rw [abs_of_pos hr_pos]
  have hrk : r ^ k = r * r ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hrk_ne : r ^ k ≠ 0 := (pow_pos hr_pos k).ne'
  have hrkm1_ne : r ^ (k - 1) ≠ 0 := (pow_pos hr_pos (k - 1)).ne'
  have hrm1_ne : r - 1 ≠ 0 := hrm1_pos.ne'
  have hdiff_eq :
      (2 : ℝ) ^ (k + 1) / (r ^ (k - 1) * (r - 1)) -
        (((r - 1 + 2 * s) / (r ^ k * (r - 1))) * (2 : ℝ) ^ k + 2) =
      (2 / r) ^ k * ((r + 1 - 2 * s) / (r - 1)) - 2 := by
    rw [pow_succ', div_pow, hrk]
    field_simp [hr_pos.ne', hrkm1_ne, hrm1_ne]
    ring
  linarith [hstep1, hdiff_eq]

private lemma exists_fin_dyadic_mem_Icc (k : ℕ) (t : I) :
    ∃ j : Fin (2 ^ k),
      (t : ℝ) ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := by
  let δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hδ : 0 < δ := by positivity
  have hpowδ : (2 : ℝ) ^ k * δ = 1 := by
    dsimp [δ]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · refine ⟨⟨2 ^ k - 1, Nat.sub_lt (pow_pos two_pos k) one_pos⟩, ?_⟩
    have hle : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.sub_le (2 ^ k) 1
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow k 2 two_pos)
    refine ⟨?_, ?_⟩
    · calc
        ((2 ^ k - 1 : ℕ) : ℝ) * δ ≤ (2 : ℝ) ^ k * δ := mul_le_mul_of_nonneg_right hle hδ.le
        _ = 1 := hpowδ
        _ = (t : ℝ) := ht1.symm
    · dsimp only; rw [hcast, hpowδ, ht1]
  · let j : ℕ := ⌊(t : ℝ) / δ⌋₊
    have hj_lt : j < 2 ^ k := by
      refine (Nat.floor_lt (div_nonneg t.2.1 hδ.le)).mpr ?_
      push_cast; rw [div_lt_iff₀ hδ, hpowδ]; exact ht1
    exact ⟨⟨j, hj_lt⟩, (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg t.2.1 hδ.le)),
      ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)).le⟩

private lemma hasMeshCover_graph_dyadic {f : C(I, ℝ)} {k : ℕ}
    {a b : Fin (2 ^ k) → ℝ} {H : ℝ} {R : ℝ}
    (hbounds : ∀ j : Fin (2 ^ k), a j ≤ b j ∧ b j - a j ≤ H ∧
      ∀ t : I,
        (t : ℝ) ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) →
          f t ∈ Set.Icc (a j) (b j))
    (hosc : H * (2 : ℝ) ^ k + 2 < R) :
    Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k)
      ((fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), f t]) '' Set.univ)
      (2 ^ k * Nat.floor R + 2 ^ k) := by
  let δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hδ : 0 < δ := by positivity
  have hinvδ : δ⁻¹ = (2 : ℝ) ^ k := by dsimp [δ]; rw [inv_pow, inv_inv]
  let mMin : Fin (2 ^ k) → ℤ := fun j ↦ ⌊a j / δ⌋
  let mMax : Fin (2 ^ k) → ℤ := fun j ↦ ⌊b j / δ⌋
  let cube (j : Fin (2 ^ k)) (m₁ : ℤ) : Fin 2 → ℤ := ![(j.1 : ℤ), m₁]
  let M : Finset (Fin 2 → ℤ) :=
    Finset.univ.biUnion fun j : Fin (2 ^ k) ↦ (Finset.Icc (mMin j) (mMax j)).image (cube j)
  have hM_card : M.card ≤ 2 ^ k * Nat.floor R + 2 ^ k := by
    have hslice : ∀ j : Fin (2 ^ k), (Finset.Icc (mMin j) (mMax j)).card ≤ Nat.floor R := by
      intro j
      rcases hbounds j with ⟨haj_le, hba_le, _⟩
      have hm_le : mMin j ≤ mMax j := Int.floor_mono (div_le_div_of_nonneg_right haj_le hδ.le)
      have hcard_eq : (Finset.Icc (mMin j) (mMax j)).card = (mMax j + 1 - mMin j).toNat := by
        rw [Int.card_Icc]
      have hreal_lt : ((mMax j + 1 - mMin j : ℤ) : ℝ) < R := by
        push_cast
        have h1 : (mMax j : ℝ) ≤ b j / δ := Int.floor_le _
        have h2 : a j / δ - 1 < (mMin j : ℝ) := by linarith [Int.lt_floor_add_one (a j / δ)]
        have h3 : (b j - a j) / δ ≤ H / δ := div_le_div_of_nonneg_right hba_le hδ.le
        have hH : H / δ = H * (2 : ℝ) ^ k := by rw [div_eq_mul_inv, hinvδ]
        linarith [show (b j - a j) / δ = b j / δ - a j / δ from sub_div _ _ _]
      have hle_fl : (mMax j + 1 - mMin j).toNat ≤ Nat.floor R := by
        have hnonneg : 0 ≤ mMax j + 1 - mMin j := by omega
        have hnat_lt : ((mMax j + 1 - mMin j).toNat : ℝ) < R := by
          rwa [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
        exact Nat.le_floor hnat_lt.le
      rw [hcard_eq]
      exact hle_fl
    calc
      M.card ≤ ∑ j : Fin (2 ^ k), ((Finset.Icc (mMin j) (mMax j)).image (cube j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin (2 ^ k), (Finset.Icc (mMin j) (mMax j)).card :=
          Finset.sum_le_sum fun j _ ↦ Finset.card_image_le
      _ ≤ ∑ _j : Fin (2 ^ k), Nat.floor R := Finset.sum_le_sum fun j _ ↦ hslice j
      _ = 2 ^ k * Nat.floor R := by simp
      _ ≤ 2 ^ k * Nat.floor R + 2 ^ k := Nat.le_add_right _ _
  refine Metric.hasMeshCover_iff.mpr ⟨M, hM_card, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  obtain ⟨j, ht⟩ := exists_fin_dyadic_mem_Icc k t
  have hft := (hbounds j).2.2 t ht
  let my : ℤ := ⌊f t / δ⌋
  have hmy_mem : my ∈ Finset.Icc (mMin j) (mMax j) := Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right hft.1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hft.2 hδ.le)⟩
  refine mem_iUnion₂.mpr ⟨cube j my,
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hmy_mem⟩,
    Metric.mem_meshCube_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · simpa [cube] using ht
  · simp only [cube]
    exact ⟨(le_div_iff₀ hδ).mp (Int.floor_le _), ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le⟩

private lemma hasMeshCover_dragonGraph_aux {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) {k : ℕ} (hk : 1 ≤ k)
    (fapprox : C(I, ℝ)) (flim : C(I, ℝ))
    (hf_approx : ∀ j : Fin (2 ^ k), ∃ v : ℝ, |v| ≤ 1 / (2 * Real.cos (dragonAlpha θ)) ^ k ∧
      ∀ t : I, (t : ℝ) ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) →
        fapprox t = (2 : ℝ) ^ k * v * ((t : ℝ) - (j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) +
          fapprox ⟨(j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k, by
            have hδ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
            have hle : ((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
              have hj : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt j.2
              calc
                ((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k :=
                  mul_le_mul_of_nonneg_right hj hδ
                _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
            exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ,
              (mul_le_mul_of_nonneg_right (by linarith : (j.1 : ℝ) ≤ (j.1 : ℝ) + 1) hδ).trans hle⟩⟩)
    (htail : ∀ t : I, |flim t - fapprox t| ≤
      |Real.sin (dragonAlpha θ)| /
        ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1))) :
    Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k)
      ((fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), flim t]) '' Set.univ)
      (dragonCoverCount θ k) := by
  let r : ℝ := 2 * Real.cos (dragonAlpha θ)
  let s : ℝ := |Real.sin (dragonAlpha θ)|
  let err : ℝ := s / (r ^ k * (r - 1))
  have hr_gt : 1 < r := one_lt_two_mul_cos_dragonAlpha hθ
  have herr_nonneg : 0 ≤ err := by dsimp [err]; positivity
  let t₀ : Fin (2 ^ k) → I := fun j ↦
    ⟨(j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k, by
      have hδ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
      have hj : (j.1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast j.2.le
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ,
        (mul_le_mul_of_nonneg_right hj hδ).trans_eq
          (by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow])⟩⟩
  choose v hv_bound hv_eq using hf_approx
  let a : Fin (2 ^ k) → ℝ := fun j ↦ min (fapprox (t₀ j)) (fapprox (t₀ j) + v j) - err
  let b : Fin (2 ^ k) → ℝ := fun j ↦ max (fapprox (t₀ j)) (fapprox (t₀ j) + v j) + err
  let H : ℝ := (r - 1 + 2 * s) / (r ^ k * (r - 1))
  let R : ℝ := (2 : ℝ) ^ (k + 1) / (|r| ^ (k - 1) * (|r| - 1))
  have hbounds : ∀ j : Fin (2 ^ k), a j ≤ b j ∧ b j - a j ≤ H ∧
      ∀ t : I,
        (t : ℝ) ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) →
          flim t ∈ Set.Icc (a j) (b j) := by
    intro j
    have hmin_le : min (fapprox (t₀ j)) (fapprox (t₀ j) + v j) ≤
        max (fapprox (t₀ j)) (fapprox (t₀ j) + v j) := min_le_max
    have hdiff_eq : max (fapprox (t₀ j)) (fapprox (t₀ j) + v j) -
        min (fapprox (t₀ j)) (fapprox (t₀ j) + v j) = |v j| := by
      rcases le_total 0 (v j) with hv0 | hv0
      · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg hv0]; ring
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos hv0]; ring
    have hba_le : b j - a j ≤ H := by
      dsimp [a, b, H, err]
      have h1 : b j - a j =
          (max (fapprox (t₀ j)) (fapprox (t₀ j) + v j) -
            min (fapprox (t₀ j)) (fapprox (t₀ j) + v j)) + 2 * err := by
        dsimp [a, b]; ring
      have h2 : |v j| + 2 * err ≤ 1 / r ^ k + 2 * err := by
        dsimp [r]; linarith [hv_bound j]
      have h3 : 1 / r ^ k + 2 * err = (r - 1 + 2 * s) / (r ^ k * (r - 1)) := by
        dsimp [err]
        have hrk : r ^ k ≠ 0 := pow_ne_zero k (by linarith)
        have hrm1 : r - 1 ≠ 0 := by linarith
        field_simp [hrk, hrm1]
      linarith [h1, h2, h3]
    refine ⟨by dsimp [a, b]; linarith, hba_le, fun t ht ↦ ?_⟩
    have hft_approx : fapprox t =
        (2 : ℝ) ^ k * v j * ((t : ℝ) - (j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) + fapprox (t₀ j) := hv_eq j t ht
    let u : ℝ := (2 : ℝ) ^ k * ((t : ℝ) - (j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
      have hpow : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      dsimp [u]
      refine ⟨mul_nonneg (by positivity) (by linarith [ht.1]), ?_⟩
      calc
        (2 : ℝ) ^ k * ((t : ℝ) - (j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k)
            ≤ (2 : ℝ) ^ k * (((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k - (j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k) :=
              mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
        _ = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by ring
        _ = 1 := hpow
    have hfapprox_mem : fapprox t ∈
        Set.Icc (min (fapprox (t₀ j)) (fapprox (t₀ j) + v j))
          (max (fapprox (t₀ j)) (fapprox (t₀ j) + v j)) := by
      have hrewrite : fapprox t = fapprox (t₀ j) + u * v j := by
        rw [hft_approx]; dsimp [u]; ring
      rw [hrewrite]
      rcases le_total 0 (v j) with hv0 | hv0
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨by nlinarith [hu_mem.1], by nlinarith [hu_mem.2]⟩
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨by nlinarith [hu_mem.2], by nlinarith [hu_mem.1]⟩
    have htail_t := abs_le.mp (htail t)
    exact ⟨by dsimp [a, err]; linarith [hfapprox_mem.1, htail_t.1],
      by dsimp [b, err]; linarith [hfapprox_mem.2, htail_t.2]⟩
  rw [dragonCoverCount_def]
  exact hasMeshCover_graph_dyadic hbounds (sharp_oscillation_bound_lt_paper_ratio hθ hk)

/-- Lemma `\label{cover}` for $X_\theta$: for every $\theta \in (\pi / 3, 5\pi / 3)$ and every
$k \ge 1$, the graph $X_\theta$ admits a $2^{-k}$-mesh cover of cardinality at most
`dragonCoverCount θ k`. -/
theorem hasMeshCover_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) {k : ℕ} (hk : 1 ≤ k) :
    Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ) (dragonCoverCount θ k) := by
  rw [dragonGraphX_def]
  refine hasMeshCover_dragonGraph_aux hθ hk (dragonApproxX θ k) (dragonX θ) ?_
    (abs_dragonX_sub_dragonApproxX_le hθ k)
  intro j
  refine ⟨dragonFx θ k j, abs_dragonFx_le hθ k j, fun t ht ↦ ?_⟩
  have ht' : (t : ℝ) ∈ Set.Icc ((j.1 : ℝ) / 2 ^ k) (((j.1 : ℝ) + 1) / 2 ^ k) := by
    simpa only [div_eq_mul_inv, inv_pow] using ht
  have heval := dragonApproxXFun_eq_on_Icc θ j ht'
  have hnodal : dragonApproxXFun θ k ((j.1 : ℝ) / 2 ^ k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), dragonFx θ k i := by
    rw [dragonApproxXFun_def, dyadicPiecewise_dyadic _ j.1]
  simp only [dragonApproxX_apply]
  rw [heval, ← hnodal]
  simp only [div_eq_mul_inv, inv_pow]

/-- Lemma `\label{cover}` for $Y_\theta$: for every $\theta \in (\pi / 3, 5\pi / 3)$ and every
$k \ge 1$, the graph $Y_\theta$ admits a $2^{-k}$-mesh cover of cardinality at most
`dragonCoverCount θ k`. -/
theorem hasMeshCover_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) {k : ℕ} (hk : 1 ≤ k) :
    Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphY θ) (dragonCoverCount θ k) := by
  rw [dragonGraphY_def]
  refine hasMeshCover_dragonGraph_aux hθ hk (dragonApproxY θ k) (dragonY θ) ?_
    (abs_dragonY_sub_dragonApproxY_le hθ k)
  intro j
  refine ⟨dragonGy θ k j, abs_dragonGy_le hθ k j, fun t ht ↦ ?_⟩
  have ht' : (t : ℝ) ∈ Set.Icc ((j.1 : ℝ) / 2 ^ k) (((j.1 : ℝ) + 1) / 2 ^ k) := by
    simpa only [div_eq_mul_inv, inv_pow] using ht
  have heval := dragonApproxYFun_eq_on_Icc θ j ht'
  have hnodal : dragonApproxYFun θ k ((j.1 : ℝ) / 2 ^ k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), dragonGy θ k i := by
    rw [dragonApproxYFun_def, dyadicPiecewise_dyadic _ j.1]
  simp only [dragonApproxY_apply]
  rw [heval, ← hnodal]
  simp only [div_eq_mul_inv, inv_pow]

end UpperMeshCover

/-! ### Dyadic Mesh Non-Covering Lower Bounds (Lemma `\label{noncover}`) -/

section LowerMeshCover

private lemma card_mul_ge_sub_of_Ioo_subset_iUnion_Icc {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) (S : Finset ℤ), S.card = n →
      ∀ (a b : ℝ), a < b →
        Set.Ioo a b ⊆ ⋃ m ∈ S, Set.Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) →
          b - a ≤ (n : ℝ) * δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn a b hab hsub
    let S' : Finset ℤ := S.filter fun m : ℤ ↦ a < ((m : ℝ) + 1) * δ
    have hS'_ne : S'.Nonempty := by
      have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      rcases mem_iUnion₂.mp (hsub hmid) with ⟨m, hmS, hm_lo, hm_hi⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨hmS, lt_of_lt_of_le (by linarith) hm_hi⟩⟩
    obtain ⟨m₀, hm₀S', hm₀_min⟩ := S'.exists_min_image (fun m : ℤ ↦ m) hS'_ne
    have hm₀S : m₀ ∈ S := (Finset.mem_filter.mp hm₀S').1
    have hm₀_hi : a < ((m₀ : ℝ) + 1) * δ := (Finset.mem_filter.mp hm₀S').2
    have hm₀_lo : (m₀ : ℝ) * δ ≤ a := by
      by_contra! hlt
      let u : ℝ := min b ((m₀ : ℝ) * δ)
      have hau : a < u := lt_min hab hlt
      have hy : (a + u) / 2 ∈ Set.Ioo a b :=
        ⟨by linarith, (by linarith : (a + u) / 2 < u).trans_le (min_le_left _ _)⟩
      rcases mem_iUnion₂.mp (hsub hy) with ⟨m, hmS, hm_lo, hm_hi⟩
      have hmS' : m ∈ S' := Finset.mem_filter.mpr ⟨hmS, lt_of_lt_of_le hy.1 hm_hi⟩
      have hm_le : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀_min m hmS'
      have h1 : (m₀ : ℝ) * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hm_le hδ.le
      have h2 : (a + u) / 2 < u := by linarith
      have h3 : u ≤ (m₀ : ℝ) * δ := min_le_right _ _
      linarith
    have hnpos : 1 ≤ n := by
      rw [← hSn]
      exact Finset.card_pos.mpr ⟨m₀, hm₀S⟩
    rcases le_or_gt b (((m₀ : ℝ) + 1) * δ) with hle | hgt
    · have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      calc
        b - a ≤ ((m₀ : ℝ) + 1) * δ - (m₀ : ℝ) * δ := by linarith
        _ = 1 * δ := by ring
        _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right h1n hδ.le
    · let a' : ℝ := ((m₀ : ℝ) + 1) * δ
      have hsub' : Set.Ioo a' b ⊆ ⋃ m ∈ S.erase m₀, Set.Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
        intro y hy
        have hy_ab : y ∈ Set.Ioo a b := ⟨hm₀_hi.trans hy.1, hy.2⟩
        rcases mem_iUnion₂.mp (hsub hy_ab) with ⟨m, hmS, hm_lo, hm_hi⟩
        have hne : m ≠ m₀ := by
          intro heq
          subst heq
          dsimp [a'] at hy
          linarith [hy.1]
        exact mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hne, hmS⟩, hm_lo, hm_hi⟩
      have hcard_lt : (S.erase m₀).card < n := by
        rw [Finset.card_erase_of_mem hm₀S, hSn]
        omega
      have ih_bound := ih (S.erase m₀).card hcard_lt (S.erase m₀) rfl a' b hgt hsub'
      have hcard_eq : ((S.erase m₀).card : ℝ) + 1 = (n : ℝ) := by
        rw [Finset.card_erase_of_mem hm₀S, hSn]
        exact_mod_cast Nat.sub_add_cancel hnpos
      calc
        b - a = (b - a') + (a' - a) := by ring
        _ ≤ ((S.erase m₀).card : ℝ) * δ + (((m₀ : ℝ) + 1) * δ - (m₀ : ℝ) * δ) := by
            linarith [ih_bound, hm₀_lo]
        _ = (((S.erase m₀).card : ℝ) + 1) * δ := by ring
        _ = (n : ℝ) * δ := by rw [hcard_eq]

private noncomputable def dyadicLeft {k : ℕ} (j : Fin (2 ^ k)) : I :=
  ⟨(j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k, Set.mem_Icc.mpr ⟨by positivity, by
    have hδ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    have hj : (j.1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast j.2.le
    calc
      (j.1 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right hj hδ
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]⟩⟩

private noncomputable def dyadicRight {k : ℕ} (j : Fin (2 ^ k)) : I :=
  ⟨((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k, Set.mem_Icc.mpr ⟨by positivity, by
    have hδ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    have hj : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt j.2
    calc
      ((j.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right hj hδ
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]⟩⟩

private lemma not_hasMeshCover_graph_dyadic {f : C(I, ℝ)} {θ c : ℝ} {k : ℕ}
    (hc_pos : 0 < c)
    (hcos_pos : 0 < Real.cos (dragonAlpha θ))
    (S : Finset (Fin (2 ^ k))) (hS_card : 2 ^ (k - 1) ≤ S.card)
    (hsep : ∀ j ∈ S, c / (2 * Real.cos (dragonAlpha θ)) ^ k ≤
      |f (dyadicRight j) - f (dyadicLeft j)|) :
    ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k)
        ((fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), f t]) '' Set.univ)
        (dragonNonCoverCount θ c k) := by
  rw [dragonNonCoverCount_def, Metric.hasMeshCover_iff]
  rintro ⟨M, hM_card, hM_cov⟩
  let K : ℕ := Nat.floor (c / (2 * Real.cos (dragonAlpha θ) ^ k))
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have hM0 : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by
      simpa [K, hK0] using hM_card))
    have hpt := hM_cov ⟨0, Set.mem_univ _, rfl⟩
    simp [hM0] at hpt
  · let δ : ℝ := (2 : ℝ)⁻¹ ^ k
    have hδ : 0 < δ := by positivity
    let slice : Fin (2 ^ k) → Finset (Fin 2 → ℤ) :=
      fun j ↦ M.filter fun m : Fin 2 → ℤ ↦ m 0 = (j.1 : ℤ)
    have hslice_disj : (S : Set (Fin (2 ^ k))).PairwiseDisjoint slice := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm₁ hm₂
      have heq1 := (Finset.mem_filter.mp hm₁).2
      have heq2 := (Finset.mem_filter.mp hm₂).2
      exact hne (Fin.ext (Int.ofNat.inj (heq1.symm.trans heq2)))
    have hslice_sub : S.biUnion slice ⊆ M := by
      intro m hm
      rcases Finset.mem_biUnion.mp hm with ⟨j, _, hmj⟩
      exact (Finset.mem_filter.mp hmj).1
    have hslice_ge : ∀ j ∈ S, K + 1 ≤ (slice j).card := by
      intro j hj
      let t₀ : I := dyadicLeft j
      let t₁ : I := dyadicRight j
      have hj0_nonneg : 0 ≤ (t₀ : ℝ) := t₀.2.1
      have hj1_le : (t₁ : ℝ) ≤ 1 := t₁.2.2
      let a : ℝ := min (f t₀) (f t₁)
      let b : ℝ := max (f t₀) (f t₁)
      have hba_ge : c / (2 * Real.cos (dragonAlpha θ)) ^ k ≤ b - a := by
        have hab_eq : b - a = |f t₁ - f t₀| := by
          dsimp [a, b]
          rcases le_total (f t₀) (f t₁) with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
          · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        rw [hab_eq]
        exact hsep j hj
      have hba_pos : 0 < b - a :=
        lt_of_lt_of_le (div_pos hc_pos (pow_pos (by linarith) k)) hba_ge
      let g : ℝ → ℝ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
      have hg_cont : Continuous g := f.continuous.comp continuous_projIcc
      let T : Finset ℤ := (slice j).image fun m ↦ m 1
      have hT_cov : Set.Ioo a b ⊆ ⋃ m₁ ∈ T, Set.Icc ((m₁ : ℝ) * δ) (((m₁ : ℝ) + 1) * δ) := by
        intro y hy
        have ht_ex : ∃ t ∈ Set.Ioo (t₀ : ℝ) (t₁ : ℝ), g t = y := by
          have ht01 : (t₀ : ℝ) ≤ (t₁ : ℝ) := by
            dsimp [t₀, t₁, dyadicLeft, dyadicRight]
            have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
            linarith
          have hg0 : g (t₀ : ℝ) = f t₀ := by
            dsimp [g]; rw [Set.projIcc_of_mem zero_le_one t₀.2]
          have hg1 : g (t₁ : ℝ) = f t₁ := by
            dsimp [g]; rw [Set.projIcc_of_mem zero_le_one t₁.2]
          rcases le_total (f t₀) (f t₁) with h01 | h10
          · have ha : a = g (t₀ : ℝ) := by dsimp [a]; rw [hg0, min_eq_left h01]
            have hb : b = g (t₁ : ℝ) := by dsimp [b]; rw [hg1, max_eq_right h01]
            exact intermediate_value_Ioo ht01 hg_cont.continuousOn (ha ▸ hb ▸ hy)
          · have ha : a = g (t₁ : ℝ) := by dsimp [a]; rw [hg1, min_eq_right h10]
            have hb : b = g (t₀ : ℝ) := by dsimp [b]; rw [hg0, max_eq_left h10]
            exact intermediate_value_Ioo' ht01 hg_cont.continuousOn (ha ▸ hb ▸ hy)
        rcases ht_ex with ⟨t, ⟨ht_lo, ht_hi⟩, hfy⟩
        let tI : I := ⟨t, hj0_nonneg.trans ht_lo.le, ht_hi.le.trans hj1_le⟩
        have hftI : f tI = y := by
          have hcl : Set.projIcc 0 1 zero_le_one t = tI :=
            Set.projIcc_of_mem zero_le_one tI.2
          dsimp [g] at hfy
          rwa [hcl] at hfy
        have hmem : WithLp.toLp 2 ![(tI : ℝ), f tI] ∈
            ⋃ m ∈ M, Metric.meshCube δ m := hM_cov ⟨tI, Set.mem_univ _, rfl⟩
        rcases mem_iUnion₂.mp hmem with ⟨m, hmM, hm_cube⟩
        have hc0 := Metric.mem_meshCube_iff.mp hm_cube 0
        have hc1 := Metric.mem_meshCube_iff.mp hm_cube 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
        have hm0_eq : m 0 = (j.1 : ℤ) := by
          have ht_lo' : (j.1 : ℝ) * δ < t := ht_lo
          have ht_hi' : t < ((j.1 : ℝ) + 1) * δ := ht_hi
          have h1 : (j.1 : ℝ) < (m 0 : ℝ) + 1 :=
            (mul_lt_mul_iff_left₀ hδ).mp (ht_lo'.trans_le hc0.2)
          have h2 : (m 0 : ℝ) < (j.1 : ℝ) + 1 :=
            (mul_lt_mul_iff_left₀ hδ).mp (hc0.1.trans_lt ht_hi')
          have h1z : (j.1 : ℤ) < m 0 + 1 := by exact_mod_cast h1
          have h2z : m 0 < (j.1 : ℤ) + 1 := by exact_mod_cast h2
          omega
        have hm_slice : m ∈ slice j := Finset.mem_filter.mpr ⟨hmM, hm0_eq⟩
        rw [hftI] at hc1
        exact mem_iUnion₂.mpr ⟨m 1, Finset.mem_image_of_mem _ hm_slice, hc1⟩
      have hT_len := card_mul_ge_sub_of_Ioo_subset_iUnion_Icc hδ T.card T rfl a b
        (by linarith) hT_cov
      have hcard_le : T.card ≤ (slice j).card := Finset.card_image_le
      have hK_real : (2 : ℝ) * (K : ℝ) ≤ (T.card : ℝ) := by
        have hK_le : (K : ℝ) ≤ c / (2 * Real.cos (dragonAlpha θ) ^ k) :=
          Nat.floor_le (div_nonneg hc_pos.le (by positivity))
        have h2K : (2 : ℝ) * (K : ℝ) ≤ c / (Real.cos (dragonAlpha θ) ^ k) := by
          calc
            (2 : ℝ) * (K : ℝ) ≤ 2 * (c / (2 * Real.cos (dragonAlpha θ) ^ k)) := by linarith
            _ = c / (Real.cos (dragonAlpha θ) ^ k) := by ring
        have hc_div : c / (Real.cos (dragonAlpha θ) ^ k) =
            (c / (2 * Real.cos (dragonAlpha θ)) ^ k) / δ := by
          dsimp [δ]
          rw [mul_pow, inv_pow, div_div]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hck : Real.cos (dragonAlpha θ) ^ k ≠ 0 := pow_ne_zero k hcos_pos.ne'
          field_simp [h2k, hck]
        have hba_div : (c / (2 * Real.cos (dragonAlpha θ)) ^ k) / δ ≤ (b - a) / δ :=
          div_le_div_of_nonneg_right hba_ge hδ.le
        have hT_div : (b - a) / δ ≤ (T.card : ℝ) := (div_le_iff₀ hδ).mpr hT_len
        linarith [h2K, hc_div, hba_div, hT_div]
      have h2K_nat : 2 * K ≤ (slice j).card := by
        have : (2 : ℝ) * (K : ℝ) ≤ ((slice j).card : ℝ) :=
          hK_real.trans (by exact_mod_cast hcard_le)
        exact_mod_cast this
      omega
    have htotal : 2 ^ (k - 1) * (K + 1) ≤ M.card := by
      calc
        2 ^ (k - 1) * (K + 1) ≤ S.card * (K + 1) := Nat.mul_le_mul_right (K + 1) hS_card
        _ = ∑ _j ∈ S, (K + 1) := by simp
        _ ≤ ∑ j ∈ S, (slice j).card := Finset.sum_le_sum hslice_ge
        _ = (S.biUnion slice).card := (Finset.card_biUnion hslice_disj).symm
        _ ≤ M.card := Finset.card_le_card hslice_sub
    have hM_le_K : M.card ≤ 2 ^ (k - 1) * K := hM_card
    have hpow_pos : 0 < 2 ^ (k - 1) := pow_pos two_pos (k - 1)
    have hK_lt : 2 ^ (k - 1) * K < 2 ^ (k - 1) * (K + 1) := by nlinarith
    omega

private lemma sum_filter_lt_succ_sub {k : ℕ} (j : Fin (2 ^ k)) (v : Fin (2 ^ k) → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1 + 1), v i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), v i) = v j := by
  have hsplit : Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hj_not : j ∉ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1) := by simp
  rw [hsplit, Finset.sum_insert hj_not]
  ring

private lemma dragonX_dyadic_sub_eq_dragonFx {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) {k : ℕ} (j : Fin (2 ^ k)) :
    dragonX θ (dyadicRight j) - dragonX θ (dyadicLeft j) = dragonFx θ k j := by
  have hdiv0 : (dyadicLeft j : ℝ) = (j.1 : ℝ) / 2 ^ k := by
    dsimp [dyadicLeft]; rw [div_eq_mul_inv, inv_pow]
  have hdiv1 : (dyadicRight j : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / 2 ^ k := by
    dsimp [dyadicRight]; push_cast; rw [div_eq_mul_inv, inv_pow]
  have hx0 : dragonX θ (dyadicLeft j) = dragonApproxXFun θ k ((j.1 : ℝ) / 2 ^ k) := by
    convert dragonX_dyadic hθ k j.1 j.2.le using 2
    exact Subtype.ext hdiv0
  have hx1 : dragonX θ (dyadicRight j) = dragonApproxXFun θ k (((j.1 + 1 : ℕ) : ℝ) / 2 ^ k) := by
    convert dragonX_dyadic hθ k (j.1 + 1) (Nat.succ_le_of_lt j.2) using 2
    exact Subtype.ext hdiv1
  rw [hx1, hx0, dragonApproxXFun_def, dragonApproxXFun_def,
    dyadicPiecewise_dyadic _ (j.1 + 1), dyadicPiecewise_dyadic _ j.1]
  exact sum_filter_lt_succ_sub j (dragonFx θ k)

private lemma dragonY_dyadic_sub_eq_dragonGy {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) {k : ℕ} (j : Fin (2 ^ k)) :
    dragonY θ (dyadicRight j) - dragonY θ (dyadicLeft j) = dragonGy θ k j := by
  have hdiv0 : (dyadicLeft j : ℝ) = (j.1 : ℝ) / 2 ^ k := by
    dsimp [dyadicLeft]; rw [div_eq_mul_inv, inv_pow]
  have hdiv1 : (dyadicRight j : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / 2 ^ k := by
    dsimp [dyadicRight]; push_cast; rw [div_eq_mul_inv, inv_pow]
  have hy0 : dragonY θ (dyadicLeft j) = dragonApproxYFun θ k ((j.1 : ℝ) / 2 ^ k) := by
    convert dragonY_dyadic hθ k j.1 j.2.le using 2
    exact Subtype.ext hdiv0
  have hy1 : dragonY θ (dyadicRight j) = dragonApproxYFun θ k (((j.1 + 1 : ℕ) : ℝ) / 2 ^ k) := by
    convert dragonY_dyadic hθ k (j.1 + 1) (Nat.succ_le_of_lt j.2) using 2
    exact Subtype.ext hdiv1
  rw [hy1, hy0, dragonApproxYFun_def, dragonApproxYFun_def,
    dyadicPiecewise_dyadic _ (j.1 + 1), dyadicPiecewise_dyadic _ j.1]
  exact sum_filter_lt_succ_sub j (dragonGy θ k)

/-- General dyadic non-covering bound for $X_\theta$ valid for every
$\theta \in (\pi / 3, 5\pi / 3) \setminus \{\pi\}$ and every $k \ge 1$. -/
theorem not_hasMeshCover_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) {k : ℕ}
    (hk : 1 ≤ k) :
    ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ)
        (dragonNonCoverCount θ (|Real.sin (2 * dragonAlpha θ)| / 2) k) := by
  rw [dragonGraphX_def]
  have hsin : Real.sin (2 * dragonAlpha θ) ≠ 0 := sin_two_mul_dragonAlpha_ne_zero hθ hne
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun j : Fin (2 ^ k) ↦
    |Real.sin (2 * dragonAlpha θ)| / 2 ≤ |Real.cos (dragonAngle (dragonAlpha θ) k j)|
  refine not_hasMeshCover_graph_dyadic (half_pos (abs_pos.mpr hsin))
    (cos_dragonAlpha_pos hθ) S (card_filter_abs_cos_dragonAngle_ge (dragonAlpha θ) hk)
    fun j hj ↦ ?_
  have hjS := (Finset.mem_filter.mp hj).2
  have hden : 0 < (2 * Real.cos (dragonAlpha θ)) ^ k :=
    pow_pos (by linarith [cos_dragonAlpha_pos hθ]) k
  rw [dragonX_dyadic_sub_eq_dragonFx hθ j, dragonFx_def, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hjS hden.le

/-- General dyadic non-covering bound for $Y_\theta$ valid for every
$\theta \in (\pi / 3, 5\pi / 3) \setminus \{\pi\}$ and every $k \ge 1$. -/
theorem not_hasMeshCover_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) {k : ℕ}
    (hk : 1 ≤ k) :
    ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphY θ)
        (dragonNonCoverCount θ (|Real.sin (2 * dragonAlpha θ)| / 2) k) := by
  rw [dragonGraphY_def]
  have hsin : Real.sin (2 * dragonAlpha θ) ≠ 0 := sin_two_mul_dragonAlpha_ne_zero hθ hne
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun j : Fin (2 ^ k) ↦
    |Real.sin (2 * dragonAlpha θ)| / 2 ≤ |Real.sin (dragonAngle (dragonAlpha θ) k j)|
  refine not_hasMeshCover_graph_dyadic (half_pos (abs_pos.mpr hsin))
    (cos_dragonAlpha_pos hθ) S (card_filter_abs_sin_dragonAngle_ge (dragonAlpha θ) hk)
    fun j hj ↦ ?_
  have hjS := (Finset.mem_filter.mp hj).2
  have hden : 0 < (2 * Real.cos (dragonAlpha θ)) ^ k :=
    pow_pos (by linarith [cos_dragonAlpha_pos hθ]) k
  rw [dragonY_dyadic_sub_eq_dragonGy hθ j, dragonGy_def, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hjS hden.le

private lemma mem_Ioo_of_rat {α : ℝ} {p q : ℕ} (hp : 0 < p) (hpq : 6 * p < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) :
    Real.pi - 2 * α ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ∧ Real.pi - 2 * α ≠ Real.pi := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hlt : (6 : ℝ) * p < q := by exact_mod_cast hpq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hα_lt : α < Real.pi / 3 := by
    rw [hα]
    have hmul : (p : ℝ) / q * (2 * Real.pi) = (6 * p : ℝ) / q * (Real.pi / 3) := by ring
    rw [hmul]
    have hdiv : (6 * p : ℝ) / q < 1 := (div_lt_one hq).mpr hlt
    nlinarith
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Lemma `\label{noncover}` for $X_\theta$ (rational angle $\alpha = \frac{p}{q} 2\pi$ with
$0 < \frac{p}{q} < \frac{1}{6}$): for every $k \ge 1$, $X_\theta$ cannot be covered by
$2^{k-1} \lfloor \lambda_1 / (2 (\cos\alpha)^k) \rfloor$ $2^{-k}$-mesh cubes. -/
theorem not_hasMeshCover_dragonGraphX_of_rat {α : ℝ} {p q : ℕ} (hp : 0 < p) (hpq : 6 * p < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) {k : ℕ} (hk : 1 ≤ k) :
    ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX (Real.pi - 2 * α))
        (2 ^ (k - 1) * Nat.floor (rationalCosMin α q / (2 * Real.cos α ^ k))) := by
  have ⟨hθ, _⟩ := mem_Ioo_of_rat hp hpq hα
  have hq : 0 < q := by omega
  have hlam : 0 < rationalCosMin α q := rationalCosMin_pos hq
  have hsin : Real.sin (2 * α) ≠ 0 := sin_two_mul_ne_zero_of_rat hp hpq hα
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun j : Fin (2 ^ k) ↦
    Real.cos (dragonAngle α k j) ≠ 0
  have hS_card : 2 ^ (k - 1) ≤ S.card := card_filter_cos_dragonAngle_ne_zero hsin hk
  rw [dragonGraphX_def]
  have hcov := not_hasMeshCover_graph_dyadic (f := dragonX (Real.pi - 2 * α)) (θ := Real.pi - 2 * α)
    hlam (by simpa [dragonAlpha_pi_sub] using cos_dragonAlpha_pos hθ) S hS_card fun j hj ↦ ?_
  · simpa [dragonNonCoverCount_def, dragonAlpha_pi_sub] using hcov
  · have hjS : Real.cos (dragonAngle α k j) ≠ 0 := (Finset.mem_filter.mp hj).2
    have hcos_pos : 0 < Real.cos α := by simpa [dragonAlpha_pi_sub] using cos_dragonAlpha_pos hθ
    have hden : 0 < (2 * Real.cos α) ^ k := pow_pos (by linarith) k
    rw [dragonX_dyadic_sub_eq_dragonFx hθ j, dragonFx_def, dragonAlpha_pi_sub, abs_div,
      abs_of_pos hden]
    exact div_le_div_of_nonneg_right (rationalCosMin_le_abs_cos_dragonAngle hq hα hjS) hden.le

/-- Lemma `\label{noncover}` for $Y_\theta$ (rational angle $\alpha = \frac{p}{q} 2\pi$ with
$0 < \frac{p}{q} < \frac{1}{6}$): for every $k \ge 1$, $Y_\theta$ cannot be covered by
$2^{k-1} \lfloor \lambda_2 / (2 (\cos\alpha)^k) \rfloor$ $2^{-k}$-mesh cubes. -/
theorem not_hasMeshCover_dragonGraphY_of_rat {α : ℝ} {p q : ℕ} (hp : 0 < p) (hpq : 6 * p < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) {k : ℕ} (hk : 1 ≤ k) :
    ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphY (Real.pi - 2 * α))
        (2 ^ (k - 1) * Nat.floor (rationalSinMin α q / (2 * Real.cos α ^ k))) := by
  have ⟨hθ, _⟩ := mem_Ioo_of_rat hp hpq hα
  have hq : 0 < q := by omega
  have hlam : 0 < rationalSinMin α q := rationalSinMin_pos hp hpq hα
  have hsin : Real.sin (2 * α) ≠ 0 := sin_two_mul_ne_zero_of_rat hp hpq hα
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun j : Fin (2 ^ k) ↦
    Real.sin (dragonAngle α k j) ≠ 0
  have hS_card : 2 ^ (k - 1) ≤ S.card := card_filter_sin_dragonAngle_ne_zero hsin hk
  rw [dragonGraphY_def]
  have hcov := not_hasMeshCover_graph_dyadic (f := dragonY (Real.pi - 2 * α)) (θ := Real.pi - 2 * α)
    hlam (by simpa [dragonAlpha_pi_sub] using cos_dragonAlpha_pos hθ) S hS_card fun j hj ↦ ?_
  · simpa [dragonNonCoverCount_def, dragonAlpha_pi_sub] using hcov
  · have hjS : Real.sin (dragonAngle α k j) ≠ 0 := (Finset.mem_filter.mp hj).2
    have hcos_pos : 0 < Real.cos α := by simpa [dragonAlpha_pi_sub] using cos_dragonAlpha_pos hθ
    have hden : 0 < (2 * Real.cos α) ^ k := pow_pos (by linarith) k
    rw [dragonY_dyadic_sub_eq_dragonGy hθ j, dragonGy_def, dragonAlpha_pi_sub, abs_div,
      abs_of_pos hden]
    exact div_le_div_of_nonneg_right (rationalSinMin_le_abs_sin_dragonAngle hq hα hjS) hden.le

end LowerMeshCover

/-! ### Closed Mesh Cubes Intersecting a Planar Set (Remark 1) -/

section IntersectingMeshCubes

/-- The extended-natural count of closed $\delta$-mesh cubes intersecting a subset
$A \subseteq \mathbb{R}^2$, corresponding to the literal Remark 1 mesh count in Section 2. -/
noncomputable def meshIntersectingCount (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) : ℕ∞ :=
  Set.encard {m : Fin 2 → ℤ | (Metric.meshCube δ m ∩ A).Nonempty}

/-- Definitional unfolding of `Papers.arxiv_2506_05541.meshIntersectingCount`. -/
theorem meshIntersectingCount_def (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    meshIntersectingCount δ A =
      Set.encard {m : Fin 2 → ℤ | (Metric.meshCube δ m ∩ A).Nonempty} :=
  rfl

private def cubeNeighbors (m : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (m 0 - 1) (m 0 + 1) ×ˢ Finset.Icc (m 1 - 1) (m 1 + 1)).map
    ⟨fun p ↦ ![p.1, p.2], fun p q hpq ↦ Prod.ext
      (by simpa using congrArg (fun f ↦ f 0) hpq) (by simpa using congrArg (fun f ↦ f 1) hpq)⟩

private lemma cubeNeighbors_card (m : Fin 2 → ℤ) : (cubeNeighbors m).card = 9 := by
  have h1 : (Finset.Icc (m 0 - 1) (m 0 + 1)).card = 3 := by
    rw [Int.card_Icc]; omega
  have h2 : (Finset.Icc (m 1 - 1) (m 1 + 1)).card = 3 := by
    rw [Int.card_Icc]; omega
  rw [cubeNeighbors, Finset.card_map, Finset.card_product, h1, h2]

private lemma mem_cubeNeighbors_of_nonempty_inter {δ : ℝ} (hδ : 0 < δ) {m m₀ : Fin 2 → ℤ}
    (hne : (Metric.meshCube δ m ∩ Metric.meshCube δ m₀).Nonempty) :
    m ∈ cubeNeighbors m₀ := by
  rcases hne with ⟨x, hm, hm₀⟩
  have hcoord : ∀ i : Fin 2, m₀ i - 1 ≤ m i ∧ m i ≤ m₀ i + 1 := fun i ↦ by
    have h1 := Metric.mem_meshCube_iff.mp hm i
    have h2 := Metric.mem_meshCube_iff.mp hm₀ i
    have hlt1 : m₀ i - 1 < m i + 1 := Int.cast_lt.mp (by
      have hmul : ((m₀ i - 1 : ℤ) : ℝ) * δ < ((m i + 1 : ℤ) : ℝ) * δ := by
        push_cast; linarith
      exact (mul_lt_mul_iff_left₀ hδ).mp hmul)
    have hlt2 : m i - 1 < m₀ i + 1 := Int.cast_lt.mp (by
      have hmul : ((m i - 1 : ℤ) : ℝ) * δ < ((m₀ i + 1 : ℤ) : ℝ) * δ := by
        push_cast; linarith
      exact (mul_lt_mul_iff_left₀ hδ).mp hmul)
    exact ⟨by omega, by omega⟩
  rw [cubeNeighbors, Finset.mem_map]
  refine ⟨(m 0, m 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (hcoord 0), Finset.mem_Icc.mpr (hcoord 1)⟩, ?_⟩
  ext i; fin_cases i <;> rfl

/-- At most $9$ closed $\delta$-mesh cubes can intersect any given closed $\delta$-mesh cube in
$\mathbb{R}^2$ when $\delta > 0$,
  yielding $N^{\mathrm{int}}_\delta(A) \le 9 N^{\mathrm{mesh}}_\delta(A)$. -/
theorem meshIntersectingCount_le_nine_mul_meshCoveringNumber {δ : ℝ} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    meshIntersectingCount δ A ≤ 9 * Metric.meshCoveringNumber δ A := by
  by_cases htop : Metric.meshCoveringNumber δ A = ⊤
  · simp [htop]
  · obtain ⟨M, hM_card, hMA⟩ :=
      Metric.hasMeshCover_iff_meshCoveringNumber_le.mpr (ENat.natCast_toNat htop).ge
    have hsub : {m : Fin 2 → ℤ | (Metric.meshCube δ m ∩ A).Nonempty} ⊆
        (M.biUnion cubeNeighbors : Finset (Fin 2 → ℤ)) := by
      intro m ⟨x, hxm, hxA⟩
      rcases mem_iUnion₂.mp (hMA hxA) with ⟨m₀, hm₀M, hxm₀⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨m₀, hm₀M, mem_cubeNeighbors_of_nonempty_inter hδ ⟨x, hxm, hxm₀⟩⟩)
    have hcard : (M.biUnion cubeNeighbors).card ≤ 9 * M.card :=
      (Finset.card_biUnion_le).trans (by simp [cubeNeighbors_card, mul_comm])
    calc
      meshIntersectingCount δ A
          ≤ ((M.biUnion cubeNeighbors : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)).encard :=
            Set.encard_mono hsub
      _ = ((M.biUnion cubeNeighbors).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (9 * M.card : ℕ∞) := by exact_mod_cast hcard
      _ ≤ 9 * ((Metric.meshCoveringNumber δ A).toNat : ℕ∞) := by
            exact_mod_cast Nat.mul_le_mul_left 9 hM_card
      _ = 9 * Metric.meshCoveringNumber δ A := by rw [ENat.natCast_toNat htop]

/-- For every $\delta > 0$ and every bounded subset $A \subseteq \mathbb{R}^2$, the number of closed
$\delta$-mesh cubes intersecting $A$ is finite (`≠ ⊤`). -/
theorem meshIntersectingCount_ne_top_of_isBounded {δ : ℝ} (hδ : 0 < δ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Bornology.IsBounded A) :
    meshIntersectingCount δ A ≠ ⊤ :=
  ne_top_of_le_ne_top
    (WithTop.mul_ne_top (ENat.natCast_ne_top 9)
      (Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ))
    (meshIntersectingCount_le_nine_mul_meshCoveringNumber hδ A)

/-- Every bounded planar subset $A \subseteq \mathbb{R}^2$ is covered by the finite collection of
closed $\delta$-mesh cubes intersecting $A$ when $\delta > 0$. -/
theorem meshCoveringNumber_le_meshIntersectingCount {δ : ℝ} (hδ : 0 < δ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Bornology.IsBounded A) :
    Metric.meshCoveringNumber δ A ≤ meshIntersectingCount δ A := by
  have htop : meshIntersectingCount δ A ≠ ⊤ := meshIntersectingCount_ne_top_of_isBounded hδ hA
  obtain ⟨M, hM⟩ := Set.Finite.exists_finset_coe
    (Set.encard_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop))
  have hM_card : (M.card : ℕ∞) = meshIntersectingCount δ A := by
    rw [meshIntersectingCount_def, ← Set.encard_coe_eq_coe_finsetCard, hM]
  rw [← hM_card]
  refine Metric.meshCoveringNumber_le_of_subset fun x hx ↦ ?_
  rcases mem_iUnion.mp ((Metric.iUnion_meshCube_eq_univ hδ).symm ▸ mem_univ x) with ⟨m, hm⟩
  refine mem_iUnion₂.mpr ⟨m, ?_, hm⟩
  rw [← Finset.mem_coe, hM]
  exact ⟨x, hm, hx⟩

end IntersectingMeshCubes

end Papers.arxiv_2506_05541
