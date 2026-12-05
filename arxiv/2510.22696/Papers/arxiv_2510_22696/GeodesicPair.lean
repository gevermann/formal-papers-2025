module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "Lipschitz distance
   between clouds", arXiv:2510.22696v1, https://arxiv.org/abs/2510.22696. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic

/-!
# Geodesic Curve Through $\mathbb{R}$ Built from $\mathbb{Z}_t$ and $\mathbb{R}_d$

This module formalizes the geometric construction at the end of Section 2 of Ivan N. Mikhailov,
*Lipschitz distance between clouds* (`arXiv:2510.22696v1`), establishing:

1. The general cross-distance formula
   $d_{\mathrm{GH}}(\mathbb{Z}_t, \mathbb{R} \times_{\ell^1} (d X)) = (1 / 2 - t) + d / 2$
   for any nonempty bounded metric space $X$ of diameter $1$, $t \in [0, 1 / 2]$, and
   $d \in [0, 1]$ (`correspondenceEGHDist_intIntervalUnion_realL1Scaled`).
2. Theorem 4 (`geodesicThroughRealCurve`,
   `geodesic_through_real`): for any nonempty bounded metric space $X$ of diameter $1$ and any
   $\delta \in (0, 1 / 2)$, gluing and reparametrizing $\mathbb{Z}_t$ for
   $t \in [1 / 2 - \delta, 1 / 2]$ and $\mathbb{R} \times_{\ell^1} (d X)$ for $d \in [0, \delta]$
   yields a non-degenerate shortest curve (`TauCeti.IsGeodesicSegment`) in
   `Metric.GHCloud.{u} (ULift.{u} ℝ)` passing through `Metric.GHCloud.basepoint` at interior
   parameter $s = 2 / 3 \in (0, 1)$, together with a path-connected witness
   $X = \mathrm{ULift}([0, 1])$ (`geodesic_through_real_Icc_witness`).
3. The specialization $d_{\mathrm{GH}}(\mathbb{Z}, \mathbb{R} \times_{\ell^1} [0, 1]) = 1$
   (`correspondenceEGHDist_intIntervalUnion_realL1Scaled_zero`) and the symmetric geodesic pair
   (`exists_symmetric_realCloud_geodesic_pair`).

## Main declarations

* `Papers.arxiv_2510_22696.correspondenceEGHDist_intIntervalUnion_realL1Scaled`: general
  extended Gromov–Hausdorff distance between $\mathbb{Z}_t$ and
  $\mathbb{R} \times_{\ell^1} (d X)$.
* `Papers.arxiv_2510_22696.correspondenceEGHDist_intIntervalUnion_realL1Scaled_zero`: exact
  extended Gromov–Hausdorff distance
  $d_{\mathrm{GH}}(\mathbb{Z}, \mathbb{R} \times_{\ell^1} [0, 1]) = 1$.
* `Papers.arxiv_2510_22696.geodesicThroughRealCurve`: glued and reparametrized curve in
  `Metric.GHCloud.{u} (ULift.{u} ℝ)` joining $[\mathbb{Z}_{1 / 2 - \delta}]$ to
  $[\mathbb{R} \times_{\ell^1} (\delta X)]$.
* `Papers.arxiv_2510_22696.geodesic_through_real`: Theorem 4
  establishing that `geodesicThroughRealCurve` is a non-degenerate geodesic segment with
  `Metric.GHCloud.basepoint` as an interior point at $s = 2 / 3$.
* `Papers.arxiv_2510_22696.geodesic_through_real_Icc_witness`: non-vacuity witness for
  Theorem 4 on $X = \mathrm{ULift}([0, 1])$ and $\delta = 1 / 4$.
* `Papers.arxiv_2510_22696.exists_symmetric_realCloud_geodesic_pair`: existence of classes
  `X, Y : Metric.GHCloud.{u} (ULift.{u} ℝ)` at distance $1 / 2$ from
  `Metric.GHCloud.basepoint` with `dist X Y = 1`.

## Source correspondence

* Theorem 4 —
  `Papers.arxiv_2510_22696.correspondenceEGHDist_intIntervalUnion_realL1Scaled`,
  `Papers.arxiv_2510_22696.correspondenceEGHDist_intIntervalUnion_realL1Scaled_zero`,
  `Papers.arxiv_2510_22696.geodesicThroughRealCurve`,
  `Papers.arxiv_2510_22696.geodesic_through_real`,
  `Papers.arxiv_2510_22696.geodesic_through_real_Icc_witness`,
  `Papers.arxiv_2510_22696.exists_symmetric_realCloud_geodesic_pair`.
-/

universe u

public section

namespace Papers.arxiv_2510_22696

open scoped ENNReal NNReal
open Set

private lemma correspondenceEGHDist_real_realL1Scaled
    (X : Type u) [PseudoMetricSpace X] [Nonempty X] [BoundedSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1) {d : ℝ} (hd0 : 0 ≤ d) :
    Metric.correspondenceEGHDist ℝ (Metric.RealL1Scaled X d.toNNReal) =
      ENNReal.ofReal (d / 2) := by
  have hzero : Metric.correspondenceEGHDist (Metric.RealL1Scaled X 0) ℝ = 0 :=
    Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
      (Metric.realL1ScaledZeroIsometryEquiv X)
  rw [← Metric.correspondenceEGHDist_eq_of_zero_left hzero,
    Metric.correspondenceEGHDist_realL1Scaled, Real.coe_toNNReal d hd0, NNReal.coe_zero,
    zero_sub, abs_neg, abs_of_nonneg hd0, hX, mul_one]

private lemma correspondenceEGHDist_intIntervalUnion_realL1Scaled_le
    (X : Type u) [PseudoMetricSpace X] [Nonempty X] [BoundedSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1)
    {t d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hd0 : 0 ≤ d) :
    Metric.correspondenceEGHDist (Metric.intIntervalUnion t)
        (Metric.RealL1Scaled X d.toNNReal) ≤
      ENNReal.ofReal ((1 / 2 - t) + d / 2) := by
  calc Metric.correspondenceEGHDist (Metric.intIntervalUnion t)
        (Metric.RealL1Scaled X d.toNNReal)
    _ ≤ Metric.correspondenceEGHDist (Metric.intIntervalUnion t) ℝ +
        Metric.correspondenceEGHDist ℝ (Metric.RealL1Scaled X d.toNNReal) :=
      Metric.correspondenceEGHDist_triangle _ _ _
    _ = ENNReal.ofReal (1 / 2 - t) + ENNReal.ofReal (d / 2) := by
      rw [Metric.correspondenceEGHDist_intIntervalUnion_real ht0 ht1,
        correspondenceEGHDist_real_realL1Scaled X hX hd0]
    _ = ENNReal.ofReal ((1 / 2 - t) + d / 2) :=
      (ENNReal.ofReal_add (sub_nonneg.mpr ht1) (by positivity)).symm

private lemma exists_dist_gt_of_diam_eq_one
    (X : Type u) [PseudoMetricSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ z₁ : X, 1 - ε < dist z₀ z₁ := by
  by_contra! hle
  have hdiam : Metric.diam (Set.univ : Set X) ≤ max 0 (1 - ε) :=
    Metric.diam_le_of_forall_dist_le (le_max_left 0 _) fun z₀ _ z₁ _ ↦
      (hle z₀ z₁).trans (le_max_right 0 _)
  rw [hX] at hdiam
  rcases le_max_iff.mp hdiam with h0 | h1 <;> linarith

private lemma pigeonhole_window_contradiction {L M τ η Bcard kcard gcard : ℝ}
    (hL_pos : 0 < L) (hL_gap : 32 < L * (2 - τ)) (hτ_lt : τ < 2)
    (hη_pos : 0 < η) (hη_lt1 : η < 1) (hη_lt_gap : η < (2 - τ) / 8)
    (hMη : M * η = L) (hB : Bcard ≤ L + 4)
    (hk_nn : 0 ≤ kcard) (hg_nn : 0 ≤ gcard)
    (hbig : 2 * (M + 1) ≤ Bcard * (kcard + gcard))
    (hcross : (kcard + gcard) * η ≤ τ + 2 * η) : False := by
  have hsum_nn : 0 ≤ (kcard + gcard) * η := mul_nonneg (add_nonneg hk_nn hg_nn) hη_pos.le
  have hL4_nn : 0 ≤ L + 4 := by linarith
  have hbig_η : 2 * (M + 1) * η ≤ (L + 4) * (τ + 2 * η) := by
    calc 2 * (M + 1) * η ≤ (Bcard * (kcard + gcard)) * η :=
          mul_le_mul_of_nonneg_right hbig hη_pos.le
      _ = Bcard * ((kcard + gcard) * η) := by ring
      _ ≤ (L + 4) * (τ + 2 * η) := mul_le_mul hB hcross hsum_nn hL4_nn
  have hbig_exp : 2 * (M * η) + 2 * η ≤ L * τ + 2 * (L * η) + 4 * τ + 8 * η := by
    calc 2 * (M * η) + 2 * η = 2 * (M + 1) * η := by ring
      _ ≤ (L + 4) * (τ + 2 * η) := hbig_η
      _ = L * τ + 2 * (L * η) + 4 * τ + 8 * η := by ring
  have h1 : 8 * (L * η) ≤ L * (2 - τ) := by
    have := mul_le_mul_of_nonneg_left hη_lt_gap.le hL_pos.le
    linarith
  have h2 : L * τ = 2 * L - L * (2 - τ) := by ring
  have h4τ : 4 * τ < 8 := (mul_lt_mul_of_pos_left hτ_lt (by norm_num)).trans_eq (by norm_num)
  have h6η : 6 * η < 6 := (mul_lt_mul_of_pos_left hη_lt1 (by norm_num)).trans_eq (mul_one 6)
  linarith only [hbig_exp, hMη, h1, h2, hL_gap, h4τ, h6η]

private lemma finset_card_real_le {S : Finset ℕ} (hne : S.Nonempty) :
    (S.card : ℝ) ≤ (S.max' hne : ℝ) - (S.min' hne : ℝ) + 1 := by
  have hle : S.min' hne ≤ S.max' hne := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun u hu ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ u hu, Finset.le_max' _ u hu⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcast : (S.card : ℝ) ≤ ((S.max' hne + 1 - S.min' hne : ℕ) : ℝ) := Nat.cast_le.mpr hc
  push_cast [Nat.le_add_right_of_le hle] at hcast
  linarith

private lemma fiber_card_mul_le {S : Finset ℕ} {x : ℕ → ℝ} {h : ℝ → ℝ} {a : ℤ} {t σ η : ℝ}
    (ht0 : 0 ≤ t) (hσ0 : 0 ≤ σ) (hη_pos : 0 < η)
    (hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → x j - x i = ((j : ℝ) - (i : ℝ)) * η)
    (ha : ∀ i ∈ S, |h (x i) - (a : ℝ)| ≤ t)
    (hh : ∀ s₁ s₂ : ℝ, |s₁ - s₂| - σ ≤ |h s₁ - h s₂|) :
    (S.card : ℝ) * η ≤ 2 * t + σ + η := by
  by_cases hne : S.Nonempty
  · let u₁ := S.min' hne
    let u₂ := S.max' hne
    have hu₁ : u₁ ∈ S := Finset.min'_mem _ _
    have hu₂ : u₂ ∈ S := Finset.max'_mem _ _
    have hu₁₂ : u₁ ≤ u₂ := Finset.min'_le _ u₂ hu₂
    have ha1 := abs_le.mp (ha u₁ hu₁)
    have ha2 := abs_le.mp (ha u₂ hu₂)
    have hdist_h : |h (x u₂) - h (x u₁)| ≤ 2 * t := by
      rw [abs_le]; constructor <;> linarith
    have h2 := hh (x u₂) (x u₁)
    have hdiff : ((u₂ : ℝ) - (u₁ : ℝ)) * η ≤ 2 * t + σ := by
      have hle : x u₂ - x u₁ ≤ |x u₂ - x u₁| := le_abs_self _
      rw [hx_mono hu₁₂] at hle h2
      linarith
    have hcast : (S.card : ℝ) ≤ (u₂ : ℝ) - (u₁ : ℝ) + 1 := finset_card_real_le hne
    calc (S.card : ℝ) * η ≤ (((u₂ : ℝ) - (u₁ : ℝ)) + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = ((u₂ : ℝ) - (u₁ : ℝ)) * η + η := by ring
      _ ≤ 2 * t + σ + η := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]; linarith

private lemma no_approx_int_maps {t d' σ : ℝ} (ht0 : 0 ≤ t) (hd'1 : d' ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ_lt : σ < 1 - 2 * t + d')
    {f g : ℝ → ℝ} {kf kg : ℝ → ℤ}
    (hkf : ∀ s : ℝ, |f s - (kf s : ℝ)| ≤ t)
    (hkg : ∀ s : ℝ, |g s - (kg s : ℝ)| ≤ t)
    (hff : ∀ s₁ s₂ : ℝ, |f s₁ - f s₂| ≤ |s₁ - s₂| + σ ∧ |s₁ - s₂| - σ ≤ |f s₁ - f s₂|)
    (hgg : ∀ s₁ s₂ : ℝ, |g s₁ - g s₂| ≤ |s₁ - s₂| + σ ∧ |s₁ - s₂| - σ ≤ |g s₁ - g s₂|)
    (hfg : ∀ s₁ s₂ : ℝ,
      |f s₁ - g s₂| ≤ |s₁ - s₂| + d' + σ ∧ |s₁ - s₂| + d' - σ ≤ |f s₁ - g s₂|) :
    False := by
  set τ : ℝ := max (2 * t + σ) (4 * t + 2 * σ - 2 * d')
  have hτ_lt : τ < 2 := max_lt (by linarith) (by linarith)
  set γ : ℝ := 2 - τ
  have hγ_pos : 0 < γ := sub_pos.mpr hτ_lt
  obtain ⟨L, hL⟩ := exists_nat_gt (32 / γ)
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    subst hL0; simp only [Nat.cast_zero] at hL
    exact hL.not_ge (div_nonneg (by positivity) hγ_pos.le)
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hL_gap : 32 < (L : ℝ) * (2 - τ) := (div_lt_iff₀ hγ_pos).mp hL
  have hε_pos : 0 < min (γ / 8) 1 := lt_min (by linarith) zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt ((L : ℝ) / min (γ / 8) 1)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    subst hM0; simp only [Nat.cast_zero] at hM
    exact hM.not_ge (div_nonneg hL_real.le hε_pos.le)
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  set η : ℝ := (L : ℝ) / (M : ℝ)
  have hη_pos : 0 < η := div_pos hL_real hM_real
  have hη_lt : η < min (γ / 8) 1 := by
    rw [div_lt_iff₀ hM_real, mul_comm]
    exact (div_lt_iff₀ hε_pos).mp hM
  have hη_lt1 : η < 1 := hη_lt.trans_le (min_le_right _ _)
  have hη_lt_gap : η < (2 - τ) / 8 := hη_lt.trans_le (min_le_left _ _)
  let x : ℕ → ℝ := fun i ↦ (i : ℝ) * η
  have hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → x j - x i = ((j : ℝ) - (i : ℝ)) * η :=
    fun i j _ ↦ by dsimp only [x]; ring
  have hx_Icc : ∀ i : ℕ, i ≤ M → 0 ≤ x i ∧ x i ≤ (L : ℝ) := fun i hi ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg i) hη_pos.le, ?_⟩
    dsimp only [x, η]
    calc (i : ℝ) * ((L : ℝ) / (M : ℝ)) ≤ (M : ℝ) * ((L : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hη_pos.le
      _ = (L : ℝ) := mul_div_cancel₀ _ hM_real.ne'
  have h2t : 2 * t + σ ≤ τ := le_max_left _ _
  have hpair : ∀ {φ ψ : ℝ → ℝ} {kφ kψ : ℝ → ℤ} {c : ℝ}, c ≤ 1 →
      (∀ s : ℝ, |φ s - (kφ s : ℝ)| ≤ t) → (∀ s : ℝ, |ψ s - (kψ s : ℝ)| ≤ t) →
      (∀ s₁ s₂ : ℝ, |φ s₁ - ψ s₂| ≤ |s₁ - s₂| + c + σ) →
      ∀ i j : ℕ, i ≤ M → j ≤ M → |kφ (x i) - kψ (x j)| ≤ (L : ℤ) + 2 := by
    intro φ ψ kφ kψ c hc hk1 hk2 h12 i j hi hj
    have hdist_le : |x i - x j| ≤ (L : ℝ) := by
      rw [abs_le]; constructor <;> linarith [(hx_Icc i hi).1, (hx_Icc i hi).2,
        (hx_Icc j hj).1, (hx_Icc j hj).2]
    have h1 : |((kφ (x i) - kψ (x j) : ℤ) : ℝ)| < (((L : ℤ) + 3 : ℤ) : ℝ) := by
      have h1' := abs_le.mp (hk1 (x i))
      have h2' := abs_le.mp (hk2 (x j))
      have htri : |(kφ (x i) : ℝ) - (kψ (x j) : ℝ)| ≤ |φ (x i) - ψ (x j)| + 2 * t := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (φ (x i) - ψ (x j)), le_abs_self (φ (x i) - ψ (x j))]
      have hle := h12 (x i) (x j)
      push_cast
      linarith
    rw [← Int.cast_abs] at h1
    have hlt_int : |kφ (x i) - kψ (x j)| < (L : ℤ) + 3 := Int.cast_lt.mp h1
    omega
  have hff_pair := hpair zero_le_one hkf hkf fun s₁ s₂ ↦ by simpa using (hff s₁ s₂).1
  have hgg_pair := hpair zero_le_one hkg hkg fun s₁ s₂ ↦ by simpa using (hgg s₁ s₂).1
  have hfg_pair := hpair hd'1 hkf hkg fun s₁ s₂ ↦ (hfg s₁ s₂).1
  let G : Finset ℕ := Finset.range (M + 1)
  let V : Finset ℤ := (G.image (fun i ↦ kf (x i))) ∪ (G.image (fun i ↦ kg (x i)))
  have hV_ne : V.Nonempty := ⟨kf (x 0),
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos M)))⟩
  let m_min : ℤ := V.min' hV_ne
  let m_max : ℤ := V.max' hV_ne
  let B : Finset ℤ := Finset.Icc m_min m_max
  have hm_min_mem : m_min ∈ V := Finset.min'_mem _ _
  have hm_max_mem : m_max ∈ V := Finset.max'_mem _ _
  have hm_span : m_max - m_min ≤ (L : ℤ) + 2 := by
    have hV_diff : ∀ u ∈ V, ∀ v ∈ V, u - v ≤ (L : ℤ) + 2 := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv <;>
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩ <;>
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩ <;>
        rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
      · have := (abs_le.mp (hff_pair i j hi hj)).2; omega
      · have := (abs_le.mp (hfg_pair i j hi hj)).2; omega
      · have := (abs_le.mp (hfg_pair j i hj hi)).1; omega
      · have := (abs_le.mp (hgg_pair i j hi hj)).2; omega
    exact hV_diff m_max hm_max_mem m_min hm_min_mem
  have hB_card_le : B.card ≤ L + 4 := by
    dsimp only [B]; rw [Int.card_Icc]; omega
  let Ik : ℤ → Finset ℕ := fun a ↦ G.filter (fun i ↦ kf (x i) = a)
  let Ig : ℤ → Finset ℕ := fun a ↦ G.filter (fun i ↦ kg (x i) = a)
  have hsum_fiber : ∀ φ : ℝ → ℤ, (∀ i ∈ G, φ (x i) ∈ B) →
      ∑ a ∈ B, (G.filter (fun i ↦ φ (x i) = a)).card = M + 1 := fun φ hmaps ↦ by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun i ↦ φ (x i)) (t := B) hmaps
    rw [Finset.card_range] at hpart
    exact hpart.symm
  have hsum_k : ∑ a ∈ B, (Ik a).card = M + 1 :=
    hsum_fiber kf fun i hi ↦ by
      have hv : kf (x i) ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hv, Finset.le_max' _ _ hv⟩
  have hsum_g : ∑ a ∈ B, (Ig a).card = M + 1 :=
    hsum_fiber kg fun i hi ↦ by
      have hv : kg (x i) ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hv, Finset.le_max' _ _ hv⟩
  have hex_a : ∃ a ∈ B, 2 * (M + 1) ≤ B.card * ((Ik a).card + (Ig a).card) := by
    by_contra! hlt_all
    have hB_ne : B.Nonempty := ⟨m_min, Finset.mem_Icc.mpr ⟨le_rfl, Finset.min'_le _ _ hm_max_mem⟩⟩
    have h1 : ∑ a ∈ B, B.card * ((Ik a).card + (Ig a).card) < ∑ _a ∈ B, 2 * (M + 1) :=
      Finset.sum_lt_sum_of_nonempty hB_ne fun a ha ↦ hlt_all a ha
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_k, hsum_g, Finset.sum_const,
      smul_eq_mul] at h1
    nlinarith
  obtain ⟨a, _, ha_big⟩ := hex_a
  have hIk_ub : ((Ik a).card : ℝ) * η ≤ 2 * t + σ + η :=
    fiber_card_mul_le (a := a) ht0 hσ0 hη_pos hx_mono
      (fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2]; exact hkf (x i))
      (fun s₁ s₂ ↦ (hff s₁ s₂).2)
  have hIg_ub : ((Ig a).card : ℝ) * η ≤ 2 * t + σ + η :=
    fiber_card_mul_le (a := a) ht0 hσ0 hη_pos hx_mono
      (fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2]; exact hkg (x i))
      (fun s₁ s₂ ↦ (hgg s₁ s₂).2)
  have hcross_η : (((Ik a).card : ℝ) + ((Ig a).card : ℝ)) * η ≤ τ + 2 * η := by
    by_cases hIk_ne : (Ik a).Nonempty <;> by_cases hIg_ne : (Ig a).Nonempty
    · let i₁ := (Ik a).min' hIk_ne
      let i₂ := (Ik a).max' hIk_ne
      let j₁ := (Ig a).min' hIg_ne
      let j₂ := (Ig a).max' hIg_ne
      have hi₁_mem : i₁ ∈ Ik a := Finset.min'_mem _ _
      have hi₂_mem : i₂ ∈ Ik a := Finset.max'_mem _ _
      have hj₁_mem : j₁ ∈ Ig a := Finset.min'_mem _ _
      have hj₂_mem : j₂ ∈ Ig a := Finset.max'_mem _ _
      have hcross : ∀ i ∈ Ik a, ∀ j ∈ Ig a, |x i - x j| ≤ 2 * t + σ - d' := fun i hi j hj ↦ by
        have hki : kf (x i) = a := (Finset.mem_filter.mp hi).2
        have hgj : kg (x j) = a := (Finset.mem_filter.mp hj).2
        have ha1 := abs_le.mp (hkf (x i))
        have ha2 := abs_le.mp (hkg (x j))
        have ha_eq : (kf (x i) : ℝ) = (kg (x j) : ℝ) := by exact_mod_cast hki.trans hgj.symm
        have hfg_dist : |f (x i) - g (x j)| ≤ 2 * t := by
          rw [abs_le]; constructor <;> linarith
        have h2 := (hfg (x i) (x j)).2
        linarith
      have hc1 := hcross i₁ hi₁_mem j₂ hj₂_mem
      have hc2 := hcross i₂ hi₂_mem j₁ hj₁_mem
      have hdiff1 : ((i₂ : ℝ) - (j₁ : ℝ)) * η ≤ 2 * t + σ - d' := by
        have h : (i₂ : ℝ) * η - (j₁ : ℝ) * η ≤ |x i₂ - x j₁| := le_abs_self _
        dsimp only [x] at h; linarith
      have hdiff2 : ((j₂ : ℝ) - (i₁ : ℝ)) * η ≤ 2 * t + σ - d' := by
        have h : (j₂ : ℝ) * η - (i₁ : ℝ) * η ≤ |x i₁ - x j₂| := by
          rw [abs_sub_comm]; exact le_abs_self _
        dsimp only [x] at h; linarith
      have hi_real : ((Ik a).card : ℝ) ≤ (i₂ : ℝ) - (i₁ : ℝ) + 1 := finset_card_real_le hIk_ne
      have hj_real : ((Ig a).card : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) + 1 := finset_card_real_le hIg_ne
      have hsum_int : ((Ik a).card : ℝ) + ((Ig a).card : ℝ) ≤
          (((i₂ : ℝ) - (j₁ : ℝ)) + ((j₂ : ℝ) - (i₁ : ℝ))) + 2 := by linarith
      have h4t_le : 4 * t + 2 * σ - 2 * d' ≤ τ := le_max_right _ _
      calc (((Ik a).card : ℝ) + ((Ig a).card : ℝ)) * η
        _ ≤ ((((i₂ : ℝ) - (j₁ : ℝ)) + ((j₂ : ℝ) - (i₁ : ℝ))) + 2) * η :=
              mul_le_mul_of_nonneg_right hsum_int hη_pos.le
        _ = ((i₂ : ℝ) - (j₁ : ℝ)) * η + ((j₂ : ℝ) - (i₁ : ℝ)) * η + 2 * η := by ring
        _ ≤ (2 * t + σ - d') + (2 * t + σ - d') + 2 * η := by linarith
        _ ≤ τ + 2 * η := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hIg_ne
      simp only [hIg_ne, Finset.card_empty, CharP.cast_eq_zero, add_zero]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hIk_ne
      simp only [hIk_ne, Finset.card_empty, CharP.cast_eq_zero, zero_add]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hIk_ne hIg_ne
      simp only [hIk_ne, hIg_ne, Finset.card_empty, CharP.cast_eq_zero, add_zero, zero_mul]
      linarith
  have hB_real : (B.card : ℝ) ≤ (L : ℝ) + 4 := by exact_mod_cast hB_card_le
  have hMη : (M : ℝ) * η = (L : ℝ) := mul_div_cancel₀ _ hM_real.ne'
  have hbig_real : (2 * ((M : ℝ) + 1)) ≤ (B.card : ℝ) * ((Ik a).card + (Ig a).card : ℝ) := by
    exact_mod_cast ha_big
  exact pigeonhole_window_contradiction hL_real hL_gap hτ_lt hη_pos hη_lt1 hη_lt_gap hMη hB_real
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hbig_real hcross_η

/-- Exact extended Gromov–Hausdorff distance between $\mathbb{Z}_t$ and
$\mathbb{R} \times_{\ell^1} (d X)$ for any nonempty bounded metric space `X` of diameter $1$,
$t \in [0, 1 / 2]$, and $d \in [0, 1]$:
$d_{\mathrm{GH}}(\mathbb{Z}_t, \mathbb{R} \times_{\ell^1} (d X)) = (1 / 2 - t) + d / 2$. -/
theorem correspondenceEGHDist_intIntervalUnion_realL1Scaled
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1)
    {t d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Metric.correspondenceEGHDist (Metric.intIntervalUnion t)
        (Metric.RealL1Scaled X d.toNNReal) =
      ENNReal.ofReal ((1 / 2 - t) + d / 2) := by
  refine le_antisymm (correspondenceEGHDist_intIntervalUnion_realL1Scaled_le X hX ht0 ht1 hd0) ?_
  rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
  · rw [← hd_zero, Real.toNNReal_zero, zero_div, add_zero,
      Metric.correspondenceEGHDist_congr_right (Metric.realL1ScaledZeroIsometryEquiv X),
      Metric.correspondenceEGHDist_intIntervalUnion_real ht0 ht1]
  · have hd_ne : d.toNNReal ≠ 0 := by
      intro h
      have h1 : (d.toNNReal : ℝ) = 0 := congrArg NNReal.toReal h
      rw [Real.coe_toNNReal d hd_pos.le] at h1
      exact hd_pos.ne' h1
    have : NeZero d.toNNReal := ⟨hd_ne⟩
    rw [Metric.correspondenceEGHDist_congr_right (Metric.realL1ScaledIsometryEquiv X d.toNNReal),
      Metric.correspondenceEGHDist_def,
      show (1 / 2 - t) + d / 2 = (1 - 2 * t + d) / 2 by ring,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    gcongr
    refine le_iInf₂ fun R hR ↦ ?_
    by_contra! hlt
    have hfin : Metric.edistortion R ≠ ⊤ := hlt.ne_top
    set σ : ℝ := Metric.distortion R
    have hσ0 : 0 ≤ σ := Metric.distortion_nonneg R
    have hσ_lt : σ < 1 - 2 * t + d := by
      have h1 : ENNReal.ofReal σ < ENNReal.ofReal (1 - 2 * t + d) := by
        simpa [← Metric.ofReal_distortion hfin] using hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1
    set gap : ℝ := (1 - 2 * t + d) - σ
    have hgap_pos : 0 < gap := sub_pos.mpr hσ_lt
    obtain ⟨z₀, z₁, hz_gt⟩ :=
      exists_dist_gt_of_diam_eq_one X hX (div_pos hgap_pos (by positivity : 0 < 2 * d))
    have hz_le : dist z₀ z₁ ≤ 1 := by
      simpa [hX] using Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
        (Set.mem_univ z₀) (Set.mem_univ z₁)
    set d' : ℝ := d * dist z₀ z₁
    have hd'1 : d' ≤ 1 := (mul_le_of_le_one_right hd_pos.le hz_le).trans hd1
    have hd'_gt : d - gap / 2 < d' := by
      have hmul := mul_lt_mul_of_pos_left hz_gt hd_pos
      have heq : d * (1 - gap / (2 * d)) = d - gap / 2 := by
        have hd_real_ne : d ≠ 0 := hd_pos.ne'
        field_simp
      linarith
    have hσ_lt_d' : σ < 1 - 2 * t + d' := by linarith
    let f₀ : ℝ → Metric.intIntervalUnion t := fun s ↦ (hR.exists_left ⟨s, ⟨z₀⟩⟩).choose
    have hf₀ : ∀ s : ℝ, (f₀ s, ⟨s, ⟨z₀⟩⟩) ∈ R :=
      fun s ↦ (hR.exists_left ⟨s, ⟨z₀⟩⟩).choose_spec
    let g₀ : ℝ → Metric.intIntervalUnion t := fun s ↦ (hR.exists_left ⟨s, ⟨z₁⟩⟩).choose
    have hg₀ : ∀ s : ℝ, (g₀ s, ⟨s, ⟨z₁⟩⟩) ∈ R :=
      fun s ↦ (hR.exists_left ⟨s, ⟨z₁⟩⟩).choose_spec
    let f : ℝ → ℝ := fun s ↦ (f₀ s : ℝ)
    let g : ℝ → ℝ := fun s ↦ (g₀ s : ℝ)
    have hex_int : ∀ y : Metric.intIntervalUnion t, ∃ n : ℤ, |(y : ℝ) - (n : ℝ)| ≤ t := fun y ↦ by
      obtain ⟨n, hn1, hn2⟩ := Metric.mem_intIntervalUnion_iff.mp y.2
      exact ⟨n, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
    let kf : ℝ → ℤ := fun s ↦ (hex_int (f₀ s)).choose
    have hkf : ∀ s : ℝ, |f s - (kf s : ℝ)| ≤ t := fun s ↦ (hex_int (f₀ s)).choose_spec
    let kg : ℝ → ℤ := fun s ↦ (hex_int (g₀ s)).choose
    have hkg : ∀ s : ℝ, |g s - (kg s : ℝ)| ≤ t := fun s ↦ (hex_int (g₀ s)).choose_spec
    have hsame : ∀ (z : X) (φ : ℝ → Metric.intIntervalUnion t),
        (∀ s : ℝ, (φ s, ⟨s, ⟨z⟩⟩) ∈ R) →
        ∀ s₁ s₂ : ℝ, |((φ s₁ : ℝ) - (φ s₂ : ℝ))| ≤ |s₁ - s₂| + σ ∧
          |s₁ - s₂| - σ ≤ |((φ s₁ : ℝ) - (φ s₂ : ℝ))| := fun z φ hφ s₁ s₂ ↦ by
      have habs := abs_le.mp (Metric.abs_dist_sub_le_distortion hfin (hφ s₁) (hφ s₂))
      have hd1' : dist (φ s₁) (φ s₂) = |((φ s₁ : ℝ) - (φ s₂ : ℝ))| := by
        rw [Subtype.dist_eq, Real.dist_eq]
      have hd2' : dist (⟨s₁, ⟨z⟩⟩ : Metric.ProdL1 ℝ (Metric.ScaledMetric d.toNNReal X))
          ⟨s₂, ⟨z⟩⟩ = |s₁ - s₂| := by
        simp [Metric.ProdL1.dist_eq, Real.dist_eq]
      rw [hd1', hd2'] at habs
      exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
    have hfg : ∀ s₁ s₂ : ℝ,
        |f s₁ - g s₂| ≤ |s₁ - s₂| + d' + σ ∧ |s₁ - s₂| + d' - σ ≤ |f s₁ - g s₂| :=
      fun s₁ s₂ ↦ by
        have habs := abs_le.mp (Metric.abs_dist_sub_le_distortion hfin (hf₀ s₁) (hg₀ s₂))
        have hd1' : dist (f₀ s₁) (g₀ s₂) = |f s₁ - g s₂| := by
          rw [Subtype.dist_eq, Real.dist_eq]
        have hz : dist (⟨z₀⟩ : Metric.ScaledMetric d.toNNReal X) ⟨z₁⟩ = d' := by
          rw [Metric.ScaledMetric.dist_mk, Real.coe_toNNReal d hd_pos.le]
        have hd2' : dist (⟨s₁, ⟨z₀⟩⟩ : Metric.ProdL1 ℝ (Metric.ScaledMetric d.toNNReal X))
            ⟨s₂, ⟨z₁⟩⟩ = |s₁ - s₂| + d' := by
          rw [Metric.ProdL1.dist_eq, Real.dist_eq, hz]
        rw [hd1', hd2'] at habs
        exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
    exact no_approx_int_maps ht0 hd'1 hσ0 hσ_lt_d' hkf hkg (hsame z₀ f₀ hf₀) (hsame z₁ g₀ hg₀) hfg

private lemma diam_univ_Icc_zero_one :
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  · have hle := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (Set.mem_univ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (Set.mem_univ (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
    rw [Subtype.dist_eq, Real.dist_eq] at hle
    norm_num at hle
    exact hle

/-- Exact extended Gromov–Hausdorff distance between $\mathbb{Z} = \mathbb{Z}_0$ and
$\tilde{\mathbb{R}} = \mathbb{R} \times_{\ell^1} [0, 1]$:
$d_{\mathrm{GH}}(\mathbb{Z}, \tilde{\mathbb{R}}) = 1$. -/
theorem correspondenceEGHDist_intIntervalUnion_realL1Scaled_zero :
    Metric.correspondenceEGHDist (Metric.intIntervalUnion 0)
      (Metric.RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) = 1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have h := correspondenceEGHDist_intIntervalUnion_realL1Scaled (Set.Icc (0 : ℝ) 1)
    diam_univ_Icc_zero_one le_rfl (by norm_num) zero_le_one le_rfl
  have h1 : (1 : ℝ).toNNReal = 1 := Real.toNNReal_one
  have h2 : (1 / 2 - (0 : ℝ)) + 1 / 2 = 1 := by norm_num
  rwa [h1, h2, ENNReal.ofReal_one] at h

private lemma nonempty_ulift_intIntervalUnion {t : ℝ} (ht0 : 0 ≤ t) :
    Nonempty (ULift.{u} (Metric.intIntervalUnion t)) :=
  ⟨ULift.up ⟨0, Metric.mem_intIntervalUnion_iff.mpr ⟨0, by simp [ht0], by simp [ht0]⟩⟩⟩

private noncomputable def leftCloud (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Metric.GHCloud.{u} (ULift.{u} ℝ) :=
  have : Nonempty (ULift.{u} (Metric.intIntervalUnion t)) := nonempty_ulift_intIntervalUnion ht0
  Metric.GHCloud.mkOfFinite (ULift.{u} (Metric.intIntervalUnion t))
    (by
      rw [Metric.correspondenceEGHDist_ulift_right, Metric.correspondenceEGHDist_comm,
        Metric.correspondenceEGHDist_ulift_right, Metric.correspondenceEGHDist_comm,
        Metric.correspondenceEGHDist_intIntervalUnion_real ht0 ht1]
      exact ENNReal.ofReal_lt_top)

private noncomputable def rightCloud
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] (d : ℝ) :
    Metric.GHCloud.{u} (ULift.{u} ℝ) :=
  Metric.GHCloud.mkOfFinite (Metric.RealL1Scaled X d.toNNReal)
    (by
      rw [Metric.correspondenceEGHDist_ulift_right]
      calc Metric.correspondenceEGHDist (Metric.RealL1Scaled X d.toNNReal) ℝ
        _ ≤ Metric.correspondenceEGHDist (Metric.RealL1Scaled X d.toNNReal)
              (Metric.RealL1Scaled X 0) +
            Metric.correspondenceEGHDist (Metric.RealL1Scaled X 0) ℝ :=
          Metric.correspondenceEGHDist_triangle _ _ _
        _ < ⊤ := by
          rw [Metric.correspondenceEGHDist_realL1Scaled,
            Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
              (Metric.realL1ScaledZeroIsometryEquiv X), add_zero]
          exact ENNReal.ofReal_lt_top)

private lemma leftCloud_congr {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1 / 2)
    (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1 / 2) (h : t₁ = t₂) :
    leftCloud.{u} t₁ ht₁0 ht₁1 = leftCloud.{u} t₂ ht₂0 ht₂1 := by
  subst h; rfl

private lemma leftCloud_half :
    leftCloud.{u} (1 / 2) (by norm_num) le_rfl = Metric.GHCloud.basepoint := by
  have : Nonempty (ULift.{u} (Metric.intIntervalUnion (1 / 2))) :=
    nonempty_ulift_intIntervalUnion (by norm_num)
  dsimp only [leftCloud]
  rw [Metric.GHCloud.basepoint_def, Metric.GHCloud.mkOfFinite_eq_iff,
    Metric.correspondenceEGHDist_ulift_right, Metric.correspondenceEGHDist_comm,
    Metric.correspondenceEGHDist_ulift_right, Metric.correspondenceEGHDist_comm,
    Metric.correspondenceEGHDist_intIntervalUnion_real (by norm_num) le_rfl]
  norm_num

private lemma rightCloud_zero (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] :
    rightCloud X 0 = Metric.GHCloud.basepoint := by
  dsimp only [rightCloud]
  rw [Metric.GHCloud.basepoint_def, Metric.GHCloud.mkOfFinite_eq_iff,
    Metric.correspondenceEGHDist_ulift_right]
  have h0 : (0 : ℝ).toNNReal = 0 := Real.toNNReal_zero
  rw [h0]
  exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
    (Metric.realL1ScaledZeroIsometryEquiv X)

private lemma dist_leftCloud {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1 / 2)
    (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1 / 2) :
    dist (leftCloud.{u} t₁ ht₁0 ht₁1) (leftCloud.{u} t₂ ht₂0 ht₂1) = |t₁ - t₂| := by
  have : Nonempty (ULift.{u} (Metric.intIntervalUnion t₁)) := nonempty_ulift_intIntervalUnion ht₁0
  have : Nonempty (ULift.{u} (Metric.intIntervalUnion t₂)) := nonempty_ulift_intIntervalUnion ht₂0
  dsimp only [leftCloud]
  rw [Metric.GHCloud.dist_mkOfFinite, Metric.correspondenceEGHDist_ulift_right,
    Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_ulift_right,
    Metric.correspondenceEGHDist_comm,
    Metric.correspondenceEGHDist_intIntervalUnion ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma dist_rightCloud (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    dist (rightCloud X d₁) (rightCloud X d₂) = |d₁ - d₂| / 2 := by
  dsimp only [rightCloud]
  rw [Metric.GHCloud.dist_mkOfFinite, Metric.correspondenceEGHDist_realL1Scaled,
    Real.coe_toNNReal d₁ hd₁, Real.coe_toNNReal d₂ hd₂, hX, mul_one,
    ENNReal.toReal_ofReal (by positivity)]

private lemma dist_leftCloud_rightCloud
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1)
    {t d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    dist (leftCloud.{u} t ht0 ht1) (rightCloud X d) = (1 / 2 - t) + d / 2 := by
  have : Nonempty (ULift.{u} (Metric.intIntervalUnion t)) := nonempty_ulift_intIntervalUnion ht0
  dsimp only [leftCloud, rightCloud]
  rw [Metric.GHCloud.dist_mkOfFinite, Metric.correspondenceEGHDist_comm,
    Metric.correspondenceEGHDist_ulift_right, Metric.correspondenceEGHDist_comm,
    correspondenceEGHDist_intIntervalUnion_realL1Scaled X hX ht0 ht1 hd0 hd1,
    ENNReal.toReal_ofReal (by linarith)]

/-- Glued and reparametrized curve in `Metric.GHCloud.{u} (ULift.{u} ℝ)` joining
$[\mathbb{Z}_{1 / 2 - \delta}]$ (at $s = 0$) through $[\mathbb{R}]$ (at $s = 2 / 3$) to
$[\mathbb{R} \times_{\ell^1} (\delta X)]$ (at $s = 1$). -/
noncomputable def geodesicThroughRealCurve
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (s : ℝ) :
    Metric.GHCloud.{u} (ULift.{u} ℝ) :=
  if s ≤ 2 / 3 then
    let t : ℝ := max (1 / 2 - δ) (min (1 / 2) ((1 / 2 - δ) + (3 * δ / 2) * s))
    leftCloud t (le_trans (sub_nonneg.mpr hδ1.le) (le_max_left _ _))
      (max_le (by linarith) (min_le_left _ _))
  else
    let d : ℝ := max 0 (min δ (3 * δ * (s - 2 / 3)))
    rightCloud X d

private lemma geodesicThroughRealCurve_of_mem_left
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    geodesicThroughRealCurve X δ hδ0 hδ1 s =
      leftCloud ((1 / 2 - δ) + (3 * δ / 2) * s)
        (by nlinarith [hs.1, hδ0, hδ1]) (by nlinarith [hs.2, hδ0]) := by
  dsimp only [geodesicThroughRealCurve]
  split_ifs with h
  · refine leftCloud_congr _ _ _ _ ?_
    have hlo : 1 / 2 - δ ≤ (1 / 2 - δ) + (3 * δ / 2) * s := by nlinarith [hs.1, hδ0]
    have hhi : (1 / 2 - δ) + (3 * δ / 2) * s ≤ 1 / 2 := by nlinarith [hs.2, hδ0]
    rw [min_eq_right hhi, max_eq_right hlo]
  · exact (h hs.2).elim

private lemma geodesicThroughRealCurve_of_mem_right
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {s : ℝ} (hs : s ∈ Set.Icc (2 / 3 : ℝ) 1) :
    geodesicThroughRealCurve X δ hδ0 hδ1 s = rightCloud X (3 * δ * (s - 2 / 3)) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
  · rw [geodesicThroughRealCurve_of_mem_left X δ hδ0 hδ1 ⟨by norm_num, le_rfl⟩]
    have hhalf : (1 / 2 - δ) + (3 * δ / 2) * (2 / 3 : ℝ) = 1 / 2 := by ring
    have hzero : 3 * δ * ((2 / 3 : ℝ) - 2 / 3) = 0 := by ring
    rw [leftCloud_congr _ _ (by norm_num) le_rfl hhalf, leftCloud_half, hzero, rightCloud_zero]
  · dsimp only [geodesicThroughRealCurve]
    split_ifs with h
    · exact ((not_le.mpr hs_gt) h).elim
    · have hlo : 0 ≤ 3 * δ * (s - 2 / 3) := by nlinarith [hs_gt, hδ0]
      have hhi : 3 * δ * (s - 2 / 3) ≤ δ := by nlinarith [hs.2, hδ0]
      rw [min_eq_right hhi, max_eq_right hlo]

/-- **Theorem 4**: for any nonempty bounded metric space `X` of
diameter $1$ and any $\delta \in (0, 1 / 2)$, the glued and reparametrized curve
`γ = geodesicThroughRealCurve X δ hδ0 hδ1` is a non-degenerate geodesic segment in
`Metric.GHCloud.{u} (ULift.{u} ℝ)` for which `Metric.GHCloud.basepoint` is an interior point
attained at $s = 2 / 3 \in (0, 1)$. -/
theorem geodesic_through_real
    (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hX : Metric.diam (Set.univ : Set X) = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let γ := geodesicThroughRealCurve X δ hδ0 hδ1
    TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧
      γ 0 ≠ γ 1 ∧
      γ (2 / 3) = Metric.GHCloud.basepoint ∧
      (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro γ
  have hdist_sub : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, s₁ ≤ s₂ →
      dist (γ s₁) (γ s₂) = (s₂ - s₁) * (3 * δ / 2) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    rcases le_total s₂ (2 / 3) with hs₂_le | hs₂_ge
    · dsimp only [γ]
      rw [geodesicThroughRealCurve_of_mem_left X δ hδ0 hδ1 ⟨hs₁.1, h12.trans hs₂_le⟩,
        geodesicThroughRealCurve_of_mem_left X δ hδ0 hδ1 ⟨hs₂.1, hs₂_le⟩, dist_leftCloud]
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [h12, hδ0])]
      ring
    · rcases le_total s₁ (2 / 3) with hs₁_le | hs₁_ge
      · have hd0 : 0 ≤ 3 * δ * (s₂ - 2 / 3) := by nlinarith [hs₂_ge, hδ0]
        have hd1 : 3 * δ * (s₂ - 2 / 3) ≤ 1 := by nlinarith [hs₂.2, hδ0, hδ1]
        dsimp only [γ]
        rw [geodesicThroughRealCurve_of_mem_left X δ hδ0 hδ1 ⟨hs₁.1, hs₁_le⟩,
          geodesicThroughRealCurve_of_mem_right X δ hδ0 hδ1 ⟨hs₂_ge, hs₂.2⟩,
          dist_leftCloud_rightCloud X hX _ _ hd0 hd1]
        ring
      · have hd₁ : 0 ≤ 3 * δ * (s₁ - 2 / 3) := by nlinarith [hs₁_ge, hδ0]
        have hd₂ : 0 ≤ 3 * δ * (s₂ - 2 / 3) := by nlinarith [hs₂_ge, hδ0]
        dsimp only [γ]
        rw [geodesicThroughRealCurve_of_mem_right X δ hδ0 hδ1 ⟨hs₁_ge, hs₁.2⟩,
          geodesicThroughRealCurve_of_mem_right X δ hδ0 hδ1 ⟨hs₂_ge, hs₂.2⟩,
          dist_rightCloud X hX hd₁ hd₂, abs_sub_comm, abs_of_nonneg (by nlinarith [h12, hδ0])]
        ring
  have hdist01 : dist (γ 0) (γ 1) = 3 * δ / 2 := by
    have h := hdist_sub 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    linarith
  have hseg : TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) :=
    TauCeti.isGeodesicSegment_of_dist_le rfl rfl fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      rw [hdist_sub s₁ hs₁ s₂ hs₂ h12, hdist01]
  have hne : γ 0 ≠ γ 1 := dist_pos.mp (by rw [hdist01]; positivity)
  have hbp : γ (2 / 3) = Metric.GHCloud.basepoint := by
    dsimp only [γ]
    rw [geodesicThroughRealCurve_of_mem_left X δ hδ0 hδ1 ⟨by norm_num, le_rfl⟩]
    have hhalf : (1 / 2 - δ) + (3 * δ / 2) * (2 / 3 : ℝ) = 1 / 2 := by ring
    rw [leftCloud_congr _ _ (by norm_num) le_rfl hhalf, leftCloud_half]
  exact ⟨hseg, hne, hbp, by norm_num⟩

private lemma diam_univ_ulift_Icc_zero_one :
    Metric.diam (Set.univ : Set (ULift.{u} (Set.Icc (0 : ℝ) 1))) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [ULift.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.down.2.1, x.down.2.2, y.down.2.1, y.down.2.2]
  · have hle := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (Set.mem_univ (ULift.up (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))
      (Set.mem_univ (ULift.up (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))
    rw [ULift.dist_eq, Subtype.dist_eq, Real.dist_eq] at hle
    norm_num at hle
    exact hle

/-- Non-vacuity witness for Theorem 4: taking
$X = \mathrm{ULift}([0, 1])$ (a bounded path-connected metric space of diameter $1$) and
$\delta = 1 / 4$, `geodesicThroughRealCurve` yields a non-degenerate geodesic segment in
`Metric.GHCloud.{u} (ULift.{u} ℝ)` passing through `Metric.GHCloud.basepoint` at $s = 2 / 3$. -/
theorem geodesic_through_real_Icc_witness :
    let X := ULift.{u} (Set.Icc (0 : ℝ) 1)
    let γ := geodesicThroughRealCurve X (1 / 4) (by norm_num) (by norm_num)
    PathConnectedSpace X ∧
      Metric.diam (Set.univ : Set X) = 1 ∧
      TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧
      γ 0 ≠ γ 1 ∧
      γ (2 / 3) = Metric.GHCloud.basepoint ∧
      (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpc : PathConnectedSpace (ULift.{u} (Set.Icc (0 : ℝ) 1)) := by
    have hsub : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
    exact Homeomorph.ulift.symm.pathConnectedSpace
  obtain ⟨hseg, hne, hbp, hoo⟩ :=
    geodesic_through_real (ULift.{u} (Set.Icc (0 : ℝ) 1)) diam_univ_ulift_Icc_zero_one
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨hpc, diam_univ_ulift_Icc_zero_one, hseg, hne, hbp, hoo⟩

/-- Symmetric geodesic pair through $[\mathbb{R}]$ (Theorem 4
specialization): in `Metric.GHCloud.{u} (ULift.{u} ℝ)`, the classes $X = [\mathbb{Z}]$ and
$Y = [\mathbb{R} \times_{\ell^1} [0, 1]]$ satisfy
$d_{\mathrm{GH}}(X, [\mathbb{R}]) = d_{\mathrm{GH}}(Y, [\mathbb{R}]) = 1 / 2 > 0$ and
$d_{\mathrm{GH}}(X, Y) = 1 = 2 \cdot (1 / 2)$. -/
theorem exists_symmetric_realCloud_geodesic_pair :
    ∃ X Y : Metric.GHCloud.{u} (ULift.{u} ℝ),
      dist X Metric.GHCloud.basepoint = 1 / 2 ∧
      dist Y Metric.GHCloud.basepoint = 1 / 2 ∧
      dist X Y = 1 := by
  refine ⟨leftCloud.{u} 0 le_rfl (by norm_num),
    rightCloud (ULift.{u} (Set.Icc (0 : ℝ) 1)) 1, ?_, ?_, ?_⟩
  · rw [← leftCloud_half, dist_leftCloud]
    norm_num
  · rw [← rightCloud_zero (ULift.{u} (Set.Icc (0 : ℝ) 1)),
      dist_rightCloud (ULift.{u} (Set.Icc (0 : ℝ) 1)) diam_univ_ulift_Icc_zero_one
        zero_le_one le_rfl]
    norm_num
  · rw [dist_leftCloud_rightCloud (ULift.{u} (Set.Icc (0 : ℝ) 1)) diam_univ_ulift_Icc_zero_one
      le_rfl (by norm_num) zero_le_one le_rfl]
    norm_num

end Papers.arxiv_2510_22696
