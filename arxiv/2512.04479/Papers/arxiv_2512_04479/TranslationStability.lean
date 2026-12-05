module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.TranslationConvergence
public import Papers.arxiv_2512_04479.MultiTranslationCrackLimit

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Sufficient Local Stability Orthogonal to Translational Zero Modes (Theorem 4.4)

Proof of Theorem 4.4 and its component-wise corollary: an equilibrium
`h ∈ admissibleSet hlam` with nondegenerate cracks (`HasNondegenerateCracks hlam h`) is locally
stable under irreversibility (`IsLocallyStable`) provided the second variation
`secondVariation ε W_star hlam h η` is strictly positive for all nonzero variations
`η ∈ reducedVariations hlam h` that are `L²(0, lam)`-orthogonal to the translational zero modes
`unbrokenTranslationMode` on every interior unbroken component `(r i, s i)` bounded by crack faces
`r i, s i ∈ crackFaces hlam h`.

## Main declarations

* `Papers.arxiv_2512_04479.isLocallyStable_of_perp_translationMode_pos_secondVariation`:
  Theorem 4.4, sufficient local stability orthogonal to all interior
  translational zero modes `ξ_i`.
* `Papers.arxiv_2512_04479.isLocallyStable_of_component_perp_pos_secondVariation`:
  component-wise formulation of Theorem 4.4 combined with Corollary 4.1.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.3, Theorem 4.4 (`\label{suffth}`, lines 773–805):
    `isLocallyStable_of_perp_translationMode_pos_secondVariation`,
    `isLocallyStable_of_component_perp_pos_secondVariation`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2512_04479

section TranslationStability

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooTransStab : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma tendsto_zero_of_isMinOn_box (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hqt_eq : ∀ i, q i = r i - δ ∧ t i = s i + δ)
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i)
    (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hG_sub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {g : ℕ → BarH2 lam} (hg_lim : Tendsto g atTop (𝓝 h))
    {θ : ℕ → Fin N → ℝ} (hθ_in : ∀ k, ∀ i, θ k i ∈ Icc (-δ / 2) (δ / 2))
    (hθ_min : ∀ k, IsMinOn (fun τ ↦ ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g k) y -
      invDefVal hlam (multiTranslationFamily hlam h hh q r s t
        hq0 hqr hrs hst htl hB1 hB2 hdisj τ) y) ^ 2)
      (Set.univ.pi fun _ ↦ Icc (-δ / 2) (δ / 2)) (θ k)) :
    Tendsto θ atTop (𝓝 0) := by
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
  let B : Set (Fin N → ℝ) := Set.univ.pi fun _ ↦ Icc (-δ / 2) (δ / 2)
  let W_open : Set (Fin N → ℝ) := {τ | ∀ i, τ i ∈ Ioo (q i - r i) (t i - s i)}
  have hB_sub_W : B ⊆ W_open := fun τ hτ i ↦ by
    have hi := hτ i (mem_univ i)
    exact ⟨by linarith [hi.1, (hqt_eq i).1, hδ], by linarith [hi.2, (hqt_eq i).2, hδ]⟩
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_B : (0 : Fin N → ℝ) ∈ B := fun _ _ ↦ by
    change -δ / 2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ / 2; constructor <;> linarith
  have hT_cont : ContinuousOn T B :=
    (continuousOn_multiTranslationFamily hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj).mono hB_sub_W
  let M_val : ℝ :=
    ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  have hMval_nn : 0 ≤ M_val := norm_nonneg _
  have hl2_tend : ∀ {u v : BarH2 lam} {u_k v_k : ℕ → BarH2 lam},
      Tendsto u_k atTop (𝓝 u) → Tendsto v_k atTop (𝓝 v) →
      Tendsto (fun n ↦ ∫ y in (0 : ℝ)..lam, (invDefVal hlam (u_k n) y -
        invDefVal hlam (v_k n) y) ^ 2)
        atTop (𝓝 (∫ y in (0 : ℝ)..lam, (invDefVal hlam u y - invDefVal hlam v y) ^ 2)) := by
    intro u v u_k v_k hu_lim hv_lim
    rw [Metric.tendsto_atTop]; intro η hη
    let C : ℝ := 2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * lam + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hu_lim (min 1 (η / (2 * C)))
      (lt_min zero_lt_one (div_pos hη (by positivity)))
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hv_lim (min 1 (η / (2 * C)))
      (lt_min zero_lt_one (div_pos hη (by positivity)))
    refine ⟨max K₁ K₂, fun n hn ↦ ?_⟩
    have hu_n := hK₁ n ((le_max_left K₁ K₂).trans hn)
    have hv_n := hK₂ n ((le_max_right K₁ K₂).trans hn)
    rw [dist_eq_norm] at hu_n hv_n
    have hu1 : ‖u_k n - u‖ < 1 := hu_n.trans_le (min_le_left _ _)
    have hv1 : ‖v_k n - v‖ < 1 := hv_n.trans_le (min_le_left _ _)
    have hu_norm : ‖u_k n‖ ≤ ‖u‖ + 1 := by linarith [norm_sub_norm_le (u_k n) u]
    have hv_norm : ‖v_k n‖ ≤ ‖v‖ + 1 := by linarith [norm_sub_norm_le (v_k n) v]
    have hi1 : IntervalIntegrable (fun y ↦ (invDefVal hlam (u_k n) y -
        invDefVal hlam (v_k n) y) ^ 2) volume 0 lam :=
      (((continuous_invDefVal hlam (u_k n)).sub
        (continuous_invDefVal hlam (v_k n))).pow 2).intervalIntegrable 0 lam
    have hi2 : IntervalIntegrable (fun y ↦ (invDefVal hlam u y - invDefVal hlam v y) ^ 2)
        volume 0 lam :=
      (((continuous_invDefVal hlam u).sub (continuous_invDefVal hlam v)).pow 2).intervalIntegrable
        0 lam
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    let d_n : ℝ := ‖u_k n - u‖ + ‖v_k n - v‖
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := lam)
      (C := 2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * d_n)
      (f := fun y ↦ (invDefVal hlam (u_k n) y - invDefVal hlam (v_k n) y) ^ 2 -
        (invDefVal hlam u y - invDefVal hlam v y) ^ 2) fun y _ ↦ by
      have ha1 : |invDefVal hlam (u_k n) y| ≤ M_val * (‖u‖ + 1) :=
        (Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (u_k n) y).trans
          (mul_le_mul_of_nonneg_left hu_norm hMval_nn)
      have hb1 : |invDefVal hlam (v_k n) y| ≤ M_val * (‖v‖ + 1) :=
        (Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (v_k n) y).trans
          (mul_le_mul_of_nonneg_left hv_norm hMval_nn)
      have ha2 : |invDefVal hlam u y| ≤ M_val * ‖u‖ :=
        Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam u y
      have hb2 : |invDefVal hlam v y| ≤ M_val * ‖v‖ :=
        Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam v y
      have hda : |invDefVal hlam (u_k n) y - invDefVal hlam u y| ≤ M_val * ‖u_k n - u‖ := by
        rw [← invDefVal_sub]; exact Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (u_k n - u) y
      have hdb : |invDefVal hlam (v_k n) y - invDefVal hlam v y| ≤ M_val * ‖v_k n - v‖ := by
        rw [← invDefVal_sub]; exact Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (v_k n - v) y
      have hid : (invDefVal hlam (u_k n) y - invDefVal hlam (v_k n) y) ^ 2 -
          (invDefVal hlam u y - invDefVal hlam v y) ^ 2 =
          ((invDefVal hlam (u_k n) y - invDefVal hlam (v_k n) y) +
            (invDefVal hlam u y - invDefVal hlam v y)) *
          ((invDefVal hlam (u_k n) y - invDefVal hlam u y) -
            (invDefVal hlam (v_k n) y - invDefVal hlam v y)) := by ring
      rw [Real.norm_eq_abs, hid, abs_mul]
      have hsum : |(invDefVal hlam (u_k n) y - invDefVal hlam (v_k n) y) +
          (invDefVal hlam u y - invDefVal hlam v y)| ≤ 2 * M_val * (‖u‖ + ‖v‖ + 2) := by
        calc _ ≤ |invDefVal hlam (u_k n) y - invDefVal hlam (v_k n) y| +
                |invDefVal hlam u y - invDefVal hlam v y| := abs_add_le _ _
          _ ≤ (|invDefVal hlam (u_k n) y| + |invDefVal hlam (v_k n) y|) +
                (|invDefVal hlam u y| + |invDefVal hlam v y|) :=
              add_le_add (abs_sub _ _) (abs_sub _ _)
          _ ≤ 2 * M_val * (‖u‖ + ‖v‖ + 2) := by linarith
      have hdiff : |(invDefVal hlam (u_k n) y - invDefVal hlam u y) -
          (invDefVal hlam (v_k n) y - invDefVal hlam v y)| ≤ M_val * d_n := by
        calc _ ≤ |invDefVal hlam (u_k n) y - invDefVal hlam u y| +
                |invDefVal hlam (v_k n) y - invDefVal hlam v y| := abs_sub _ _
          _ ≤ M_val * ‖u_k n - u‖ + M_val * ‖v_k n - v‖ := add_le_add hda hdb
          _ = M_val * d_n := by dsimp [d_n]; ring
      calc _ ≤ (2 * M_val * (‖u‖ + ‖v‖ + 2)) * (M_val * d_n) :=
            mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
        _ = 2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * d_n := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
    have hdn_lt : d_n < 2 * (η / (2 * C)) := by
      have h1 := hu_n.trans_le (min_le_right _ _)
      have h2 := hv_n.trans_le (min_le_right _ _)
      dsimp [d_n]; linarith
    have hlt_η : 2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * d_n * lam < η := by
      have h1 : 2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * d_n * lam ≤ C * d_n := by
        have hid : 2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * d_n * lam =
            (2 * M_val * (‖u‖ + ‖v‖ + 2) * M_val * lam) * d_n := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by dsimp [d_n]; positivity)
      have h2 : C * d_n < C * (2 * (η / (2 * C))) := mul_lt_mul_of_pos_left hdn_lt hC_pos
      have h3 : C * (2 * (η / (2 * C))) = η := by field_simp [hC_pos.ne']
      linarith
    exact hnorm.trans_lt hlt_η
  by_contra hnot
  rw [tendsto_iff_seq_tendsto] at hnot
  push Not at hnot
  obtain ⟨u, hu_tend, hnot_u⟩ := hnot
  rw [tendsto_iff_eventually] at hnot_u
  push Not at hnot_u
  obtain ⟨s_nhd, hs_nhd, hfreq⟩ := hnot_u
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.1 hs_nhd
  obtain ⟨ψ, hψ_mono, hψ_out⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hθ_B : ∀ n, θ (u (ψ n)) ∈ B := fun n i _ ↦ hθ_in (u (ψ n)) i
  obtain ⟨θ_star, hθ_star_B, φ, hφ_mono, hθ_sub⟩ := hB_comp.isSeqCompact hθ_B
  let idx : ℕ → ℕ := fun n ↦ u (ψ (φ n))
  have hidx_tend : Tendsto idx atTop atTop :=
    hu_tend.comp (hψ_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
  have hg_sub : Tendsto (fun n ↦ g (idx n)) atTop (𝓝 h) := hg_lim.comp hidx_tend
  have hT_sub : Tendsto (fun n ↦ T (θ (idx n))) atTop (𝓝 (T θ_star)) :=
    (hT_cont θ_star hθ_star_B).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hθ_sub (Eventually.of_forall fun n ↦ hθ_B (φ n)))
  have hobj_lim : Tendsto (fun n ↦ ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g (idx n)) y -
      invDefVal hlam (T (θ (idx n))) y) ^ 2)
      atTop (𝓝 (∫ y in (0 : ℝ)..lam, (invDefVal hlam h y - invDefVal hlam (T θ_star) y) ^ 2)) :=
    hl2_tend hg_sub hT_sub
  have h0_lim : Tendsto (fun n ↦ ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g (idx n)) y -
      invDefVal hlam (T 0) y) ^ 2) atTop (𝓝 0) := by
    have h1 := hl2_tend hg_sub (tendsto_const_nhds (x := h))
    have hT0 : T 0 = h := multiTranslationFamily_zero hlam hh q r s t hq0 hqr hrs hst htl hB1 hB2
      hdisj
    simpa [hT0] using h1
  have hobj_le : ∀ n, ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g (idx n)) y -
      invDefVal hlam (T (θ (idx n))) y) ^ 2 ≤
      ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g (idx n)) y - invDefVal hlam (T 0) y) ^ 2 :=
    fun n ↦ hθ_min (idx n) h0_B
  have hsq_le : ∫ y in (0 : ℝ)..lam, (invDefVal hlam h y - invDefVal hlam (T θ_star) y) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto hobj_lim h0_lim (Eventually.of_forall hobj_le)
  have hsq_nn : 0 ≤ ∫ y in (0 : ℝ)..lam, (invDefVal hlam h y - invDefVal hlam (T θ_star) y) ^ 2 :=
    intervalIntegral.integral_nonneg hlam.le fun _ _ ↦ sq_nonneg _
  have hsq_eq : ∫ y in (0 : ℝ)..lam, (invDefVal hlam h y - invDefVal hlam (T θ_star) y) ^ 2 = 0 :=
    le_antisymm hsq_le hsq_nn
  have hval_eq : ∀ y ∈ Icc 0 lam, invDefVal hlam h y = invDefVal hlam (T θ_star) y := fun y hy ↦ by
    by_contra hne
    have hcont : ContinuousOn (fun t ↦ (invDefVal hlam h t - invDefVal hlam (T θ_star) t) ^ 2)
        (Icc 0 lam) :=
      (((continuous_invDefVal hlam h).sub
        (continuous_invDefVal hlam (T θ_star))).pow 2).continuousOn
    have hpos : 0 < ∫ t in (0 : ℝ)..lam, (invDefVal hlam h t - invDefVal hlam (T θ_star) t) ^ 2 :=
      intervalIntegral.integral_pos hlam hcont (fun _ _ ↦ sq_nonneg _)
        ⟨y, hy, sq_pos_iff.2 (sub_ne_zero.2 hne)⟩
    linarith
  have hT_eq : T θ_star = T 0 := by
    dsimp [T]
    rw [multiTranslationFamily_zero hlam hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj]
    exact (invDefVal_injective hlam hval_eq).symm
  have hθ_eq0 : θ_star = 0 := multiTranslationFamily_injective hlam hh hq0 hqr hrs hst htl hB1 hB2
    hG_sub hdisj (hB_sub_W hθ_star_B) (hB_sub_W h0_B) hT_eq
  have hball_mem : ∀ᶠ n in atTop, θ (idx n) ∈ Metric.ball (0 : Fin N → ℝ) ρ :=
    (hθ_eq0 ▸ hθ_sub).eventually (Metric.ball_mem_nhds 0 hρ_pos)
  obtain ⟨n, hn⟩ := hball_mem.exists
  exact hψ_out (φ n) (hρ_ball hn)

/-- **Theorem 4.4 (`\label{suffth}`, sufficient local stability orthogonal to translational zero
modes)**: let `h ∈ admissibleSet hlam` be an equilibrium (`IsEquilibrium`) with nondegenerate cracks
(`HasNondegenerateCracks`), and let `(r i, s i)` (`i : Fin N`) be finitely many pairwise disjoint
unbroken intervals in `goodSet hlam h` with both endpoints in `crackFaces hlam h`. If
`secondVariation ε W_star hlam h η > 0` for every nonzero `η ∈ reducedVariations hlam h`
orthogonal in `L²(0, lam)` to the translational zero mode `unbrokenTranslationMode` on each
`(r i, s i)`, then `h` is locally stable under irreversibility (`IsLocallyStable`). -/
theorem isLocallyStable_of_perp_translationMode_pos_secondVariation {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    {N : ℕ} (r s : Fin N → ℝ) (hrs : ∀ i, r i < s i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j)))
    (hsub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hcr : ∀ i, r i ∈ crackFaces hlam h ∧ s i ∈ crackFaces hlam h)
    (hpos : ∀ η ∈ reducedVariations hlam h,
      (∀ i : Fin N, ∫ y in (0 : ℝ)..lam, invDefVal hlam η y *
        invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq (hrs i) (hsub i)
          (hcr i).1 (hcr i).2) y = 0) →
      η ≠ 0 → 0 < secondVariation ε W_star hlam h η) :
    IsLocallyStable ε W_star hlam h := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact isLocallyStable_of_pos_secondVariation_reduced hε hWs hlam heq hnd fun η hη hη_ne ↦
      hpos η hη (fun i ↦ Fin.elim0 i) hη_ne
  obtain ⟨hh, _⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  obtain ⟨δ, hδ, q, t, hqt_eq, horder, hB_sub, hB_half, hdisj_qt⟩ :=
    exists_strictly_disjoint_translation_windows hlam hnd r s hrs hdisj hsub hcr
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (horder i).1.le
  have hqr : ∀ i, q i < r i := fun i ↦ (horder i).2.1
  have hst : ∀ i, s i < t i := fun i ↦ (horder i).2.2.2.1
  have htl : ∀ i, t i ≤ lam := fun i ↦ (horder i).2.2.2.2.le
  have hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h := fun i ↦ (hB_sub i).1
  have hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h := fun i ↦ (hB_sub i).2
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj_qt
  let B : Set (Fin N → ℝ) := Set.univ.pi fun _ ↦ Icc (-δ / 2) (δ / 2)
  let W_open : Set (Fin N → ℝ) := {τ | ∀ i, τ i ∈ Ioo (q i - r i) (t i - s i)}
  have hB_sub_W : B ⊆ W_open := fun τ hτ i ↦ by
    have hi := hτ i (mem_univ i)
    exact ⟨by linarith [hi.1, (hqt_eq i).1, hδ], by linarith [hi.2, (hqt_eq i).2, hδ]⟩
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_ne : B.Nonempty := ⟨0, fun _ _ ↦ by
    change -δ / 2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ / 2; constructor <;> linarith⟩
  have hT_cont : ContinuousOn T W_open :=
    continuousOn_multiTranslationFamily hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj_qt
  by_contra hnot
  rw [isLocallyStable_def] at hnot; push Not at hnot
  have hfail : ∀ k : ℕ, ∃ g ∈ Metric.ball h (1 / (k + 1 : ℝ)) ∩ admissibleSet hlam,
      crackSet hlam h ⊆ crackSet hlam g ∧ invEnergy ε W_star hlam g < invEnergy ε W_star hlam h :=
    fun k ↦ hnot hh (Metric.ball h (1 / (k + 1 : ℝ))) Metric.isOpen_ball (convex_ball h _)
      (Metric.mem_ball_self (by positivity))
  choose g hg_mem hg_cr hg_lt using hfail
  have hg_lim : Tendsto g atTop (𝓝 h) := by
    rw [Metric.tendsto_atTop]; intro ρ hρ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hρ
    refine ⟨K, fun k hk ↦ ?_⟩
    have hball : g k ∈ Metric.ball h (1 / (k + 1 : ℝ)) := (hg_mem k).1
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    exact (Metric.mem_ball.1 hball).trans (hle.trans_lt hK)
  have hmin_ex : ∀ k : ℕ, ∃ θ₀ ∈ B, IsMinOn (fun τ ↦ ∫ y in (0 : ℝ)..lam,
      (invDefVal hlam (g k) y - invDefVal hlam (T τ) y) ^ 2) B θ₀ := fun k ↦
    hB_comp.exists_isMinOn hB_ne (continuousOn_l2DistSq hlam (hT_cont.mono hB_sub_W) (g k))
  choose θ hθ_B hθ_min using hmin_ex
  have hθ_lim_raw : Tendsto θ atTop (𝓝 0) :=
    tendsto_zero_of_isMinOn_box hlam hh hδ hqt_eq hq0 hqr hrs hst htl hB1 hB2 hsub hdisj_qt
      hg_lim (fun k i ↦ hθ_B k i (mem_univ i)) hθ_min
  have hW_half_nhds : {τ : Fin N → ℝ | ∀ i, τ i ∈ Ioo (-δ / 2) (δ / 2)} ∈ 𝓝 (0 : Fin N → ℝ) :=
    Metric.mem_nhds_iff.2 ⟨δ / 2, half_pos hδ, fun τ hτ i ↦ by
      have hi : dist (τ i) (0 : ℝ) < δ / 2 := (dist_pi_lt_iff (half_pos hδ)).1 hτ i
      rw [Real.dist_eq, sub_zero, abs_lt] at hi; exact ⟨by linarith [hi.1], hi.2⟩⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hθ_lim_raw.eventually hW_half_nhds)
  let θ' : ℕ → Fin N → ℝ := fun k ↦ θ (k + K₀)
  let g' : ℕ → BarH2 lam := fun k ↦ g (k + K₀)
  let h_k : ℕ → BarH2 lam := fun k ↦ T (θ' k)
  have hθ'_in : ∀ k i, θ' k i ∈ Ioo (-δ / 2) (δ / 2) :=
    fun k i ↦ hK₀ (k + K₀) (Nat.le_add_left _ _) i
  have hθ'_win : ∀ k i, θ' k i ∈ Ioo (q i - r i) (t i - s i) := fun k i ↦
    hB_sub_W (hθ_B (k + K₀)) i
  have hθ'_lim : Tendsto θ' atTop (𝓝 0) :=
    hθ_lim_raw.comp (tendsto_add_atTop_nat K₀)
  have hg'_lim : Tendsto g' atTop (𝓝 h) := hg_lim.comp (tendsto_add_atTop_nat K₀)
  have hW_open_isOpen : IsOpen W_open := by
    have h1 : W_open = ⋂ i : Fin N, (fun τ : Fin N → ℝ ↦ τ i) ⁻¹' Ioo (q i - r i) (t i - s i) := by
      ext τ; simp [W_open]
    rw [h1]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hhk_lim : Tendsto h_k atTop (𝓝 h) := by
    have hT0_cont : ContinuousAt T 0 :=
      (hT_cont 0 (fun i ↦ ⟨sub_neg.2 (hqr i), sub_pos.2 (hst i)⟩)).continuousAt
        (hW_open_isOpen.mem_nhds fun i ↦ ⟨sub_neg.2 (hqr i), sub_pos.2 (hst i)⟩)
    have hT0 : T 0 = h := multiTranslationFamily_zero hlam hh q r s t hq0 hqr hrs hst htl hB1 hB2
      hdisj_qt
    exact (hT0 ▸ hT0_cont.tendsto).comp hθ'_lim
  have hhk_adm : ∀ k, h_k k ∈ admissibleSet hlam := fun k ↦
    multiTranslationFamily_mem_admissibleSet hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj_qt
      (hθ'_win k)
  have hhk_eq : ∀ k, IsEquilibrium ε W_star hlam (h_k k) := fun k ↦
    isEquilibrium_multiTranslationFamily hWs hlam heq hq0 hqr hrs hst htl hB1 hB2 hdisj_qt
      (hθ'_win k)
  have hhk_en : ∀ k, invEnergy ε W_star hlam (h_k k) = invEnergy ε W_star hlam h := fun k ↦
    invEnergy_multiTranslationFamily_eq ε hWs.continuous hlam hh hq0 hqr hrs hst htl hB1 hB2
      hdisj_qt (hθ'_win k)
  let r_seq : ℕ → ℝ := fun k ↦ ‖g' k - h_k k‖
  have hr_pos : ∀ k, 0 < r_seq k := fun k ↦ norm_pos_iff.2 fun h0 ↦ by
    have hgh : g' k = h_k k := sub_eq_zero.1 h0
    have hlt := hg_lt (k + K₀)
    rw [show g (k + K₀) = g' k from rfl, hgh, hhk_en k] at hlt
    exact hlt.false
  have hr_lim : Tendsto r_seq atTop (𝓝 0) := by
    simpa only [r_seq, sub_self, norm_zero] using (hg'_lim.sub hhk_lim).norm
  let w_k : ℕ → BarH2 lam := fun k ↦ (r_seq k)⁻¹ • (g' k - h_k k)
  have hw_norm : ∀ k, ‖w_k k‖ = 1 := fun k ↦ by
    dsimp [w_k, r_seq]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr_pos k), inv_mul_cancel₀ (hr_pos k).ne']
  have hw_test : ∀ k, w_k k ∈ testSubmodule hlam := fun k ↦
    Submodule.smul_mem _ _ (sub_mem_testSubmodule_of_mem_admissibleSet hlam (hg_mem (k + K₀)).2
      (hhk_adm k))
  have hg'_eq : ∀ k, g' k = h_k k + r_seq k • w_k k := fun k ↦ by
    dsimp [w_k]; rw [smul_inv_smul₀ (hr_pos k).ne', add_sub_cancel]
  have hw_orth : ∀ k (i : Fin N),
      ∫ z in (r i)..(s i), invDefVal hlam (w_k k) (z + θ' k i) * invDefStrain hlam h z = 0 := by
    intro k i
    have hloc : IsLocalMin (fun τ : ℝ ↦ ∫ y in (0 : ℝ)..lam,
        (invDefVal hlam (g' k) y - invDefVal hlam (T (Function.update (θ' k) i τ)) y) ^ 2)
        (θ' k i) := by
      refine eventually_of_mem (Ioo_mem_nhds (hθ'_in k i).1 (hθ'_in k i).2) fun τ hτ ↦ ?_
      have hupd_B : Function.update (θ' k) i τ ∈ B := fun j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa using Ioo_subset_Icc_self hτ
        · simpa [hj] using Ioo_subset_Icc_self (hθ'_in k j)
      have hm : ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g (k + K₀)) y -
            invDefVal hlam (T (θ (k + K₀))) y) ^ 2 ≤
          ∫ y in (0 : ℝ)..lam, (invDefVal hlam (g (k + K₀)) y -
            invDefVal hlam (T (Function.update (θ (k + K₀)) i τ)) y) ^ 2 :=
        hθ_min (k + K₀) hupd_B
      dsimp only [g', θ']
      rwa [Function.update_eq_self]
    have hderiv := hasDerivAt_l2DistSq_multiTranslationFamily hlam hh hq0 hqr hrs hst htl hB1 hB2
      hdisj_qt (g' k) i (hθ'_win k)
    have hder0 := hloc.hasDerivAt_eq_zero hderiv
    have hdiff_val : ∀ z ∈ uIcc (r i) (s i),
        invDefVal hlam (g' k) (z + θ' k i) - invDefVal hlam h z =
          r_seq k * invDefVal hlam (w_k k) (z + θ' k i) := fun z hz ↦ by
      rw [uIcc_of_le (hrs i).le] at hz
      have hz_qt : z + θ' k i ∈ Icc (q i) (t i) :=
        ⟨by linarith [hz.1, (hθ'_win k i).1], by linarith [hz.2, (hθ'_win k i).2]⟩
      have hhk_val : invDefVal hlam (h_k k) (z + θ' k i) = invDefVal hlam h z := by
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj_qt
          (hθ'_win k) i hz_qt, translationFun_def,
          ite_eq_right (by linarith [hz.1, (hθ'_win k i).1])]
        rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · rw [ite_eq_left le_rfl]
        · rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hz.2]), add_sub_cancel_right]
      rw [hg'_eq k, invDefVal_add, invDefVal_smul, hhk_val, add_sub_cancel_left]
    have hmul0 : 2 * r_seq k *
        (∫ z in (r i)..(s i), invDefVal hlam (w_k k) (z + θ' k i) * invDefStrain hlam h z) = 0 := by
      rw [← hder0, mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [hdiff_val z hz]; ring
    exact (mul_eq_zero.1 hmul0).resolve_left (mul_ne_zero two_ne_zero (hr_pos k).ne')
  obtain ⟨w, φ, hφ, hcurv_weak, hval_unif, hstr_unif⟩ :=
    tendsto_subseq_barH2_compactness hlam w_k (M := 1) fun k ↦ (hw_norm k).le
  have hw_test_lim : w ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff]
    refine ⟨tendsto_nhds_unique (hval_unif.tendsto_at (left_mem_Icc.2 hlam.le))
        (tendsto_const_nhds.congr fun k ↦
          ((mem_testSubmodule_iff hlam _).1 (hw_test (φ k))).1.symm),
      tendsto_nhds_unique (hval_unif.tendsto_at (right_mem_Icc.2 hlam.le))
        (tendsto_const_nhds.congr fun k ↦
          ((mem_testSubmodule_iff hlam _).1 (hw_test (φ k))).2.symm)⟩
  have hw_nonneg_B_lim : ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam w y := by
    have hw_int : ∀ y ∈ interior (brokenSet hlam h), 0 ≤ invDefStrain hlam w y := fun y hy ↦ by
      have hyB := interior_subset hy
      have hev_str : ∀ᶠ k in atTop, invDefStrain hlam (h_k (φ k)) y = 0 := by
        by_cases hex : ∃ i, y ∈ Ioo (q i) (t i)
        · obtain ⟨i, hi⟩ := hex
          have hnot_rs : y ∉ Icc (r i) (s i) := fun hmem ↦ by
            rcases eq_or_lt_of_le hmem.1 with hr_eq | hgt
            · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
              have hm_lt : y < min (s i) (y + ρ / 2) :=
                lt_min (hr_eq ▸ hrs i) (by linarith)
              have hmid : (y + min (s i) (y + ρ / 2)) / 2 ∈ brokenSet hlam h :=
                interior_subset (hball (by
                  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                  exact ⟨by linarith, by linarith [min_le_right (s i) (y + ρ / 2)]⟩))
              have hmidG : (y + min (s i) (y + ρ / 2)) / 2 ∈ goodSet hlam h :=
                hsub i ⟨by linarith, by linarith [min_le_left (s i) (y + ρ / 2)]⟩
              exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h) hmid hmidG
            · rcases eq_or_lt_of_le hmem.2 with hs_eq | hlt
              · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
                have hm_lt : max (r i) (y - ρ / 2) < y :=
                  max_lt (hs_eq ▸ hrs i) (by linarith)
                have hmid : (max (r i) (y - ρ / 2) + y) / 2 ∈ brokenSet hlam h :=
                  interior_subset (hball (by
                    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                    exact ⟨by linarith [le_max_right (r i) (y - ρ / 2)], by linarith⟩))
                have hmidG : (max (r i) (y - ρ / 2) + y) / 2 ∈ goodSet hlam h :=
                  hsub i ⟨by linarith [le_max_left (r i) (y - ρ / 2)], by linarith⟩
                exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h) hmid hmidG
              · exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h) hyB (hsub i ⟨hgt, hlt⟩)
          have hθi_lim : Tendsto (fun k ↦ θ' (φ k) i) atTop (𝓝 0) :=
            (continuous_apply i).tendsto 0 |>.comp (hθ'_lim.comp hφ.tendsto_atTop)
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot_rs
          have hev : ∀ᶠ k in atTop, y ≤ r i + θ' (φ k) i ∨ s i + θ' (φ k) i ≤ y := by
            rcases hnot_rs with hlt | hgt
            · filter_upwards [hθi_lim.eventually (Ioi_mem_nhds (sub_neg.2 hlt))] with k hk
              exact Or.inl (by linarith)
            · filter_upwards [hθi_lim.eventually (Iio_mem_nhds (sub_pos.2 hgt))] with k hk
              exact Or.inr (by linarith)
          filter_upwards [hev] with k hk
          have hyB_k := (brokenSet_multiTranslationFamily_eq_of_mem_Icc hlam hh hq0 hqr hrs hst htl
            hB1 hB2 hsub hdisj_qt (hθ'_win (φ k)) i (Ioo_subset_Icc_self hi)).2 hk
          exact ((mem_brokenSet_iff hlam _ y).1 hyB_k).2
        · push Not at hex
          filter_upwards with k
          rw [invDefStrain_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2
            hdisj_qt (hθ'_win (φ k)) (brokenSet_subset_Icc hlam h hyB) hex]
          exact ((mem_brokenSet_iff hlam h y).1 hyB).2
      have hev_nn : ∀ᶠ k in atTop, 0 ≤ invDefStrain hlam (w_k (φ k)) y := by
        filter_upwards [hev_str] with k hk
        have hgk_str := ((mem_admissibleSet_iff hlam (g' (φ k))).1
          (hg_mem (φ k + K₀)).2).2.2 y (brokenSet_subset_Icc hlam h hyB)
        dsimp [w_k]
        rw [invDefStrain_smul, invDefStrain_sub, hk, sub_zero]
        exact mul_nonneg (inv_nonneg.2 (hr_pos (φ k)).le) hgk_str
      exact ge_of_tendsto (hstr_unif.tendsto_at (brokenSet_subset_Icc hlam h hyB)) hev_nn
    intro y hy
    have hcl : closure (interior (brokenSet hlam h)) ⊆ {z | 0 ≤ invDefStrain hlam w z} :=
      closure_minimal (fun z hz ↦ hw_int z hz)
        (isClosed_le continuous_const (continuous_invDefStrain hlam w))
    exact hcl (brokenSet_subset_closure_interior hlam hnd hy)
  have hw_fv_nonneg : ∀ k, 0 ≤ firstVariation ε W_star hlam (h_k k) (w_k k) := fun k ↦ by
    have h0 := ((isEquilibrium_def ε W_star hlam (h_k k)).1 (hhk_eq k)).2
      (g' k) (hg_mem (k + K₀)).2
    have hsub_eq : g' k - h_k k = r_seq k • w_k k := by
      dsimp [w_k]; rw [smul_inv_smul₀ (hr_pos k).ne']
    rw [hsub_eq, firstVariation_smul_right] at h0
    exact nonneg_of_mul_nonneg_right h0 (hr_pos k)
  let M_H : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * ‖h‖
  have htay_ineq : ∀ δ' > (0 : ℝ), ∀ᶠ k in atTop,
      r_seq k * firstVariation ε W_star hlam (h_k k) (w_k k) +
        (1 / 2) * r_seq k ^ 2 * secondVariation ε W_star hlam (h_k k) (w_k k) ≤
        δ' * r_seq k ^ 2 := fun δ' hδ' ↦ by
    obtain ⟨r_t, hrt_pos, htay⟩ := invEnergy_second_order_taylor_uniform ε hWs hlam
      (by positivity : 0 ≤ M_H) hδ'
    have hev_r : ∀ᶠ k in atTop, r_seq k ≤ r_t := by
      filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hr_lim r_t hrt_pos)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at hk; exact hk.le
    filter_upwards [hev_r] with k hk
    have h1 := (abs_le.1 (htay (h_k k) (r_seq k • w_k k)
      (fun y hy ↦ abs_invDefStrain_multiTranslationFamily_le hlam hh hq0 hqr hrs hst htl hB1 hB2
        hdisj_qt (θ' k) hy)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos k), hw_norm k, mul_one]; exact hk))).1
    have hadd_eq : h_k k + r_seq k • w_k k = g' k := (hg'_eq k).symm
    rw [hadd_eq, firstVariation_smul_right, secondVariation_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hr_pos k), hw_norm k, mul_one, hhk_en k] at h1
    linarith [hg_lt (k + K₀)]
  have hsv_diff : Tendsto (fun k ↦ secondVariation ε W_star hlam h (w_k (φ k)) -
      secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k))) atTop (𝓝 0) :=
    tendsto_secondVariation_seq_sub_zero ε hWs hlam (hhk_lim.comp hφ.tendsto_atTop)
      fun k ↦ hw_norm (φ k)
  have hw_sv_le : ∀ δ' > (0 : ℝ), ∀ᶠ k in atTop,
      secondVariation ε W_star hlam h (w_k (φ k)) ≤ δ' := fun δ' hδ' ↦ by
    have hev_k : ∀ᶠ k in atTop,
        secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) ≤ δ' / 2 := by
      filter_upwards [hφ.tendsto_atTop.eventually (htay_ineq (δ' / 4) (by positivity))] with k hk
      have hfv : 0 ≤ r_seq (φ k) * firstVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) :=
        mul_nonneg (hr_pos (φ k)).le (hw_fv_nonneg (φ k))
      have hpos_r2 : 0 < (1 / 2 : ℝ) * r_seq (φ k) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_pos (hr_pos _))
      exact le_of_mul_le_mul_left (by linarith : (1 / 2 * r_seq (φ k) ^ 2) *
        secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) ≤
        (1 / 2 * r_seq (φ k) ^ 2) * (δ' / 2)) hpos_r2
    have hev_d : ∀ᶠ k in atTop, secondVariation ε W_star hlam h (w_k (φ k)) -
        secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) ≤ δ' / 2 := by
      filter_upwards [hsv_diff.eventually (Iio_mem_nhds (half_pos hδ'))] with k hk; exact hk.le
    filter_upwards [hev_k, hev_d] with k hk hd; linarith
  have hw_fv_lim : Tendsto (fun k ↦ firstVariation ε W_star hlam h (w_k (φ k))) atTop (𝓝 0) := by
    obtain ⟨K_sv, _, hbilin_le⟩ := exists_secondVariationBilin_bound hWs hlam h
    have hev_bd : ∀ᶠ k in atTop,
        firstVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) ≤
          (1 + (K_sv + 1) / 2) * r_seq (φ k) := by
      have hev_d : ∀ᶠ k in atTop, secondVariation ε W_star hlam h (w_k (φ k)) -
          secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) ≤ 1 := by
        filter_upwards [hsv_diff.eventually (Iio_mem_nhds zero_lt_one)] with k hk; exact hk.le
      filter_upwards [hφ.tendsto_atTop.eventually (htay_ineq 1 zero_lt_one), hev_d] with k hk hd
      have hsv_h_ge : -K_sv ≤ secondVariation ε W_star hlam h (w_k (φ k)) := by
        have h1 := hbilin_le (w_k (φ k)) (w_k (φ k))
        rw [secondVariationBilin_self, hw_norm (φ k), mul_one, mul_one] at h1
        exact (abs_le.1 h1).1
      have hsv_ge : -(K_sv + 1) ≤ secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) := by
        linarith
      have hmul : (1 / 2) * r_seq (φ k) ^ 2 * (-(K_sv + 1)) ≤
          (1 / 2) * r_seq (φ k) ^ 2 * secondVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) :=
        mul_le_mul_of_nonneg_left hsv_ge (by positivity)
      exact le_of_mul_le_mul_left (by linarith : r_seq (φ k) *
        firstVariation ε W_star hlam (h_k (φ k)) (w_k (φ k)) ≤
        r_seq (φ k) * ((1 + (K_sv + 1) / 2) * r_seq (φ k))) (hr_pos (φ k))
    have hzero_hk : Tendsto (fun k ↦ (1 + (K_sv + 1) / 2) * r_seq (φ k)) atTop (𝓝 0) := by
      simpa using (hr_lim.comp hφ.tendsto_atTop).const_mul (1 + (K_sv + 1) / 2)
    have hfv_hk_lim :
        Tendsto (fun k ↦ firstVariation ε W_star hlam (h_k (φ k)) (w_k (φ k))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_hk
        (Eventually.of_forall fun k ↦ hw_fv_nonneg (φ k)) hev_bd
    have hfv_diff := tendsto_firstVariation_seq_sub_zero ε hWs hlam (hhk_lim.comp hφ.tendsto_atTop)
      fun k ↦ hw_norm (φ k)
    simpa using hfv_hk_lim.sub hfv_diff
  have hw_ne_zero : w ≠ 0 := by
    intro hw0
    let C_P : ℝ := 2 * lam + 2 * lam ^ 2 + 1
    have hCP_pos : 0 < C_P := by dsimp [C_P]; positivity
    let c_curv : ℝ := ε ^ 2 / C_P ^ 2
    have hc_pos : 0 < c_curv := by dsimp [c_curv]; positivity
    have hcurv_lo : ∀ k, c_curv ≤
        ε ^ 2 * ∫ y in (0 : ℝ)..lam, invDefCurv (w_k (φ k)) y ^ 2 := fun k ↦ by
      have hp := poincare_barH2_test hlam (hw_test (φ k)); rw [hw_norm (φ k)] at hp
      change 1 ≤ C_P * Real.sqrt (∫ y in Ioo 0 lam, invDefCurv (w_k (φ k)) y ^ 2) at hp
      have hnn : 0 ≤ ∫ y in Ioo 0 lam, invDefCurv (w_k (φ k)) y ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hsq := pow_le_pow_left₀ zero_le_one hp 2
      rw [mul_pow, Real.sq_sqrt hnn, one_pow] at hsq
      have hdiv : 1 / C_P ^ 2 ≤ ∫ y in Ioo 0 lam, invDefCurv (w_k (φ k)) y ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hCP_pos)]; linarith
      rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
      calc c_curv = ε ^ 2 * (1 / C_P ^ 2) := by dsimp [c_curv]; ring
        _ ≤ ε ^ 2 * ∫ y in Ioo 0 lam, invDefCurv (w_k (φ k)) y ^ 2 :=
            mul_le_mul_of_nonneg_left hdiv (sq_nonneg ε)
    obtain ⟨M_mod, hM_mod⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
      ((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).continuousOn
    let δ₀ : ℝ := c_curv / 4
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    let η_sq : ℝ := δ₀ / (lam * (|M_mod| + 1))
    have hη_pos : 0 < Real.sqrt η_sq := Real.sqrt_pos.2 (div_pos hδ₀_pos (by positivity))
    rw [Metric.tendstoUniformlyOn_iff] at hstr_unif
    have hzero_str : ∀ y, invDefStrain hlam w y = 0 := fun y ↦ by
      rw [hw0, invDefStrain_def, map_zero]; rfl
    have hev_str : ∀ᶠ k in atTop, ∀ y ∈ Icc 0 lam,
        |invDefStrain hlam (w_k (φ k)) y| ≤ Real.sqrt η_sq := by
      filter_upwards [hstr_unif (Real.sqrt η_sq) hη_pos] with k hk y hy
      have hd := hk y hy; rw [hzero_str y, Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
    obtain ⟨k, hk1, hk2⟩ := (hev_str.and (hw_sv_le δ₀ hδ₀_pos)).exists
    have hmod_bd : |∫ y in (0 : ℝ)..lam, invModulus W_star (invDefStrain hlam h y) *
        invDefStrain hlam (w_k (φ k)) y ^ 2| ≤ δ₀ := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := lam)
        (f := fun y ↦ invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam (w_k (φ k)) y ^ 2) (C := |M_mod| * η_sq) fun y hy ↦ by
        rw [uIoc_of_le hlam.le] at hy
        have hyIcc : y ∈ Icc 0 lam := Ioc_subset_Icc_self hy
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hsq : |invDefStrain hlam (w_k (φ k)) y| ^ 2 ≤ η_sq :=
          (pow_le_pow_left₀ (abs_nonneg _) (hk1 y hyIcc) 2).trans_eq
            (Real.sq_sqrt (div_pos hδ₀_pos (by positivity)).le)
        exact mul_le_mul ((hM_mod y hyIcc).trans (le_abs_self M_mod)) hsq
          (sq_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
      have hle_δ : (|M_mod| * η_sq) * lam ≤ δ₀ := by
        have hM_ne : |M_mod| + 1 ≠ 0 := by positivity
        dsimp [η_sq]
        have hsimp : (|M_mod| * (δ₀ / (lam * (|M_mod| + 1)))) * lam =
            δ₀ * (|M_mod| / (|M_mod| + 1)) := by
          field_simp
        rw [hsimp]
        exact mul_le_of_le_one_right hδ₀_pos.le ((div_le_one (by positivity)).2 (by linarith))
      exact hnorm.trans hle_δ
    have hsv_split : secondVariation ε W_star hlam h (w_k (φ k)) =
        ε ^ 2 * (∫ y in (0 : ℝ)..lam, invDefCurv (w_k (φ k)) y ^ 2) +
          ∫ y in (0 : ℝ)..lam, invModulus W_star (invDefStrain hlam h y) *
            invDefStrain hlam (w_k (φ k)) y ^ 2 := by
      rw [secondVariation_def, intervalIntegral.integral_add
        ((intervalIntegrable_invDefCurv_sq hlam _).const_mul _)
        (Continuous.intervalIntegrable (u := fun y ↦ invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam (w_k (φ k)) y ^ 2)
          (((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
            ((continuous_invDefStrain hlam (w_k (φ k))).pow 2)) 0 lam),
        intervalIntegral.integral_const_mul]
    have hlow := hcurv_lo k; have hmod_neg := (abs_le.1 hmod_bd).1
    dsimp [δ₀] at hmod_neg hk2; linarith
  have hw_A : ∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0 :=
    brokenSet_strain_limit_zero_of_fv hε hWs hlam hh heq hnd (fun k ↦ hw_test (φ k)) hw_fv_lim
      hstr_unif hw_nonneg_B_lim
  have hw_B : ∀ y_c ∈ crackFaces hlam h, invDefVal hlam w y_c = 0 :=
    crackFace_limit_zero_multi hε hWs hlam hh heq hnd hδ hqt_eq horder hB_sub hB_half hsub hcr
      hdisj_qt (hθ'_lim.comp hφ.tendsto_atTop) (fun k i ↦ hθ'_in (φ k) i)
      (fun k ↦ hr_pos (φ k)) (hr_lim.comp hφ.tendsto_atTop) (fun k ↦ hw_norm (φ k))
      (fun k ↦ hg'_eq (φ k)) (fun k ↦ hg_cr (φ k + K₀)) hval_unif hstr_unif hw_A
  have hw_adm : w ∈ admissibleVariations hlam h := by
    rw [mem_admissibleVariations_iff]; exact ⟨hw_test_lim, hw_nonneg_B_lim, hw_B⟩
  have hw_orth_all : ∀ i : Fin N, ∫ y in (0 : ℝ)..lam, invDefVal hlam w y *
      invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq (hrs i) (hsub i)
        (hcr i).1 (hcr i).2) y = 0 := fun i ↦ by
    rw [integral_mul_unbrokenTranslationMode_eq]
    exact tendsto_integral_shift_val_mul_strain hlam (hq0 i) (hqr i) (hrs i) (hst i) (htl i)
      (fun k ↦ hθ'_win (φ k) i) ((continuous_apply i).tendsto 0 |>.comp (hθ'_lim.comp
        hφ.tendsto_atTop)) hval_unif fun k ↦ hw_orth (φ k) i
  have hpos_w := hpos w (mem_reducedVariations_of_strain_zero hlam h hw_adm hw_A) hw_orth_all
    hw_ne_zero
  have hle_w := secondVariation_le_of_tendsto_compact_le hWs hlam h hcurv_weak hstr_unif hw_sv_le
  linarith

/-- **Component-wise sufficient stability orthogonal to translational modes** (`\label{suffth}`
combined with `\label{cor1}`): when `(0, lam) ∩ goodSet hlam h` is a finite disjoint union of
open intervals `(r i, s i)` (`i : Fin N`) with endpoints in `{0, lam} ∪ crackFaces hlam h`, local
stability follows if `secondVariation` is strictly positive on every nonzero reduced variation
supported on `(r i, s i)` and (whenever both endpoints lie in `crackFaces hlam h`) orthogonal in
`L²(0, lam)` to `unbrokenTranslationMode` on `(r i, s i)`. -/
theorem isLocallyStable_of_component_perp_pos_secondVariation {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    {N : ℕ} (r s : Fin N → ℝ) (hrs : ∀ i, r i < s i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j)))
    (hsub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hend : ∀ i, (r i = 0 ∨ r i ∈ crackFaces hlam h) ∧
      (s i = lam ∨ s i ∈ crackFaces hlam h))
    (hunion : (⋃ i, Ioo (r i) (s i)) = Ioo 0 lam ∩ goodSet hlam h)
    (hpos : ∀ i, ∀ ηi ∈ reducedVariations hlam h,
      (∀ y ∈ Icc 0 lam, y ∉ Ioo (r i) (s i) → invDefVal hlam ηi y = 0) →
      (∀ (hr : r i ∈ crackFaces hlam h) (hs : s i ∈ crackFaces hlam h),
        ∫ y in (0 : ℝ)..lam, invDefVal hlam ηi y *
          invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq (hrs i) (hsub i) hr hs) y = 0) →
      ηi ≠ 0 → 0 < secondVariation ε W_star hlam h ηi) :
    IsLocallyStable ε W_star hlam h := by
  classical
  let InteriorIdx := {i : Fin N // r i ∈ crackFaces hlam h ∧ s i ∈ crackFaces hlam h}
  let M : ℕ := Fintype.card InteriorIdx
  let e : InteriorIdx ≃ Fin M := Fintype.equivFin InteriorIdx
  refine isLocallyStable_of_perp_translationMode_pos_secondVariation hε hWs hlam heq hnd
    (fun j ↦ r (e.symm j).1) (fun j ↦ s (e.symm j).1) (fun j ↦ hrs (e.symm j).1)
    (fun j₁ j₂ hj ↦ hdisj fun heq' ↦ hj (e.symm.injective (Subtype.ext heq')))
    (fun j ↦ hsub (e.symm j).1) (fun j ↦ (e.symm j).2) ?_
  intro η hη hη_orth hη_ne
  obtain ⟨hη_adm, hη_strB, hη_valB⟩ := (mem_reducedVariations_iff hlam h η).1 hη
  obtain ⟨hη0, hηl⟩ := (mem_testSubmodule_iff hlam η).1
    ((mem_admissibleVariations_iff hlam h η).1 hη_adm).1
  have hsub_Ioo : ∀ i, Ioo (r i) (s i) ⊆ Ioo 0 lam := fun i y hy ↦ (hunion ▸ mem_iUnion.2 ⟨i, hy⟩).1
  have hex_restr : ∀ i : Fin N, ∃ ηi : BarH2 lam,
      (∀ y ∈ Icc (r i) (s i), invDefVal hlam ηi y = invDefVal hlam η y ∧
        invDefStrain hlam ηi y = invDefStrain hlam η y) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Ioo (r i) (s i) → invDefVal hlam ηi y = 0) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Icc (r i) (s i) → invDefStrain hlam ηi y = 0) ∧
      invDefCurv ηi =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ if y ∈ Ioo (r i) (s i) then invDefCurv η y else 0 := fun i ↦
    exists_barH2_restrict_open_interval hlam (hrs i) (hsub_Ioo i) η
      ((hend i).1.elim (· ▸ hη0) fun hrC ↦ hη_valB (r i) (crackFaces_subset_brokenSet hlam h hrC))
      ((hend i).2.elim (· ▸ hηl) fun hsC ↦ hη_valB (s i) (crackFaces_subset_brokenSet hlam h hsC))
      ((hend i).1.elim Or.inl fun hrC ↦
        Or.inr (hη_strB (r i) (crackFaces_subset_brokenSet hlam h hrC)))
      ((hend i).2.elim Or.inl fun hsC ↦
        Or.inr (hη_strB (s i) (crackFaces_subset_brokenSet hlam h hsC)))
  choose ηi hηi_in hηi_out_val hηi_out_str hηi_curv using hex_restr
  have hηi_red : ∀ i, ηi i ∈ reducedVariations hlam h := fun i ↦ by
    have htest : ηi i ∈ testSubmodule hlam := (mem_testSubmodule_iff hlam _).2
      ⟨hηi_out_val i 0 (left_mem_Icc.2 hlam.le) fun h0 ↦ lt_irrefl 0 (hsub_Ioo i h0).1,
       hηi_out_val i lam (right_mem_Icc.2 hlam.le) fun hl ↦ lt_irrefl lam (hsub_Ioo i hl).2⟩
    have hstrB : ∀ y ∈ brokenSet hlam h, invDefStrain hlam (ηi i) y = 0 := fun y hy ↦ by
      by_cases hy_rs : y ∈ Icc (r i) (s i)
      · rw [(hηi_in i y hy_rs).2, hη_strB y hy]
      · exact hηi_out_str i y ((mem_brokenSet_iff hlam h y).1 hy).1 hy_rs
    have hvalB : ∀ y ∈ brokenSet hlam h, invDefVal hlam (ηi i) y = 0 := fun y hy ↦
      hηi_out_val i y ((mem_brokenSet_iff hlam h y).1 hy).1 fun hyIoo ↦
        disjoint_left.mp (disjoint_brokenSet_goodSet hlam h) hy (hsub i hyIoo)
    rw [mem_reducedVariations_iff, mem_admissibleVariations_iff]
    exact ⟨⟨htest, fun y hy ↦ (hstrB y hy).ge,
      fun y_c hy_c ↦ hvalB y_c (crackFaces_subset_brokenSet hlam h hy_c)⟩, hstrB, hvalB⟩
  have hηi_orth : ∀ i (hr : r i ∈ crackFaces hlam h) (hs : s i ∈ crackFaces hlam h),
      ∫ y in (0 : ℝ)..lam, invDefVal hlam (ηi i) y *
        invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq (hrs i) (hsub i) hr hs) y = 0 :=
    fun i hr hs ↦ by
      let idx_j : Fin M := e ⟨i, hr, hs⟩
      have he_symm : e.symm idx_j = ⟨i, hr, hs⟩ := e.symm_apply_apply ⟨i, hr, hs⟩
      have h0 := hη_orth idx_j
      have hj_eq : (e.symm idx_j).1 = i := congrArg Subtype.val he_symm
      rw [integral_mul_unbrokenTranslationMode_eq] at h0 ⊢
      have hc : ∫ y in (r i)..(s i), invDefVal hlam (ηi i) y * invDefStrain hlam h y =
          ∫ y in (r i)..(s i), invDefVal hlam η y * invDefStrain hlam h y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (hrs i).le] at hy; rw [(hηi_in i y hy).1]
      rw [hc]
      simpa only [hj_eq] using h0
  have hηi_sv_nn : ∀ i, 0 ≤ secondVariation ε W_star hlam h (ηi i) := fun i ↦ by
    by_cases hi0 : ηi i = 0
    · rw [hi0, show (0 : BarH2 lam) = (0 : ℝ) • 0 by simp, secondVariation_smul_right]; norm_num
    · exact (hpos i (ηi i) (hηi_red i) (hηi_out_val i) (hηi_orth i) hi0).le
  have hex_nz : ∃ i₀ : Fin N, ηi i₀ ≠ 0 := by
    by_contra hno; push Not at hno
    refine hη_ne (invDefVal_injective hlam fun y hy ↦ ?_)
    have h0_val : invDefVal hlam (0 : BarH2 lam) y = 0 := by
      rw [show (0 : BarH2 lam) = (0 : ℝ) • 0 by simp, invDefVal_smul, zero_mul]
    rw [h0_val]
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · exact hη0
    · rcases eq_or_lt_of_le hy.2 with hy_lam | hy_lt
      · exact hy_lam ▸ hηl
      · by_cases hyB : y ∈ brokenSet hlam h
        · exact hη_valB y hyB
        · have hyG : y ∈ Ioo 0 lam ∩ goodSet hlam h :=
            ⟨⟨hy_gt, hy_lt⟩, (mem_goodSet_iff hlam h y).2
              ⟨hy, fun h0 ↦ hyB ((mem_brokenSet_iff hlam h y).2 ⟨hy, h0⟩)⟩⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hunion ▸ hyG)
          rw [← (hηi_in i y (Ioo_subset_Icc_self hi)).1, hno i]; exact h0_val
  obtain ⟨i₀, hi₀_ne⟩ := hex_nz
  have hsum_pos : 0 < ∑ i : Fin N, secondVariation ε W_star hlam h (ηi i) := by
    have h1 := hpos i₀ (ηi i₀) (hηi_red i₀) (hηi_out_val i₀) (hηi_orth i₀) hi₀_ne
    have h2 := Finset.single_le_sum (fun j _ ↦ hηi_sv_nn j) (Finset.mem_univ i₀)
    linarith
  let F_η : ℝ → ℝ := fun y ↦ ε ^ 2 * invDefCurv η y ^ 2 +
    invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam η y ^ 2
  have hint_F : Integrable F_η (volume.restrict (Ioo 0 lam)) :=
    ((memLp_invDefCurv η).integrable_sq.const_mul (ε ^ 2)).add
      ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam η).pow 2)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
  have hsv_i : ∀ i : Fin N, secondVariation ε W_star hlam h (ηi i) =
      ∫ y in Ioo 0 lam, (Ioo (r i) (s i)).indicator F_η y := fun i ↦ by
    rw [secondVariation_def, intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hηi_curv i, ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne volume (r i)),
      ae_restrict_of_ae (Measure.ae_ne volume (s i))] with y hyc hyIoo hner hnes
    by_cases hyG : y ∈ Ioo (r i) (s i)
    · dsimp [F_η]
      rw [hyc, ite_eq_left_iff.mpr fun hc ↦ absurd hyG hc,
        (hηi_in i y (Ioo_subset_Icc_self hyG)).2, indicator_of_mem hyG]
    · have hnot_Icc : y ∉ Icc (r i) (s i) := fun hc ↦
        hyG ⟨lt_of_le_of_ne hc.1 hner.symm, lt_of_le_of_ne hc.2 hnes⟩
      dsimp [F_η]
      rw [hyc, ite_eq_right_iff.mpr fun hc ↦ absurd hc hyG,
        hηi_out_str i y (Ioo_subset_Icc_self hyIoo) hnot_Icc, indicator_of_notMem hyG]
      ring
  have hsum_eq : ∑ i : Fin N, secondVariation ε W_star hlam h (ηi i) =
      ∫ y in Ioo 0 lam, ∑ i : Fin N, (Ioo (r i) (s i)).indicator F_η y := by
    simp_rw [hsv_i]
    exact (MeasureTheory.integral_finsetSum Finset.univ
      fun i _ ↦ hint_F.indicator measurableSet_Ioo).symm
  have hpt_le : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      (∑ i : Fin N, (Ioo (r i) (s i)).indicator F_η y) ≤ F_η y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyIoo
    by_cases hex : ∃ i₀ : Fin N, y ∈ Ioo (r i₀) (s i₀)
    · obtain ⟨i₁, hi₁⟩ := hex
      rw [Finset.sum_eq_single i₁ (fun j _ hj ↦
          indicator_of_notMem (disjoint_right.1 (hdisj hj) hi₁) F_η)
          (fun hm ↦ False.elim (hm (Finset.mem_univ i₁))), indicator_of_mem hi₁]
    · push Not at hex
      have hnot_G : y ∉ goodSet hlam h := fun hyG ↦
        let ⟨i, hi⟩ := mem_iUnion.1 (hunion ▸ ⟨hyIoo, hyG⟩); hex i hi
      have hyB : y ∈ brokenSet hlam h := by
        by_contra hnotB
        exact hnot_G ((mem_goodSet_iff hlam h y).2 ⟨Ioo_subset_Icc_self hyIoo,
          fun h0 ↦ hnotB ((mem_brokenSet_iff hlam h y).2 ⟨Ioo_subset_Icc_self hyIoo, h0⟩)⟩)
      rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hex i) F_η]
      dsimp [F_η]; rw [hη_strB y hyB, zero_pow (by norm_num), mul_zero, add_zero]; positivity
  have hsum_le : ∑ i : Fin N, secondVariation ε W_star hlam h (ηi i) ≤
      secondVariation ε W_star hlam h η := by
    rw [hsum_eq, secondVariation_def, intervalIntegral.integral_of_le hlam.le,
      integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_mono_ae
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_F.indicator measurableSet_Ioo)
      hint_F hpt_le
  linarith

end TranslationStability

end Papers.arxiv_2512_04479

end
