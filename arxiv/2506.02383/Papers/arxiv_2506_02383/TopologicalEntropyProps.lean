module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02383.FlowDisplacementAndCovers

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equivalent Definitions, Finiteness, and Positivity of Rescaled Topological Entropy

Establishes the fundamental structural properties of rescaled topological entropy for $C^1$ vector
fields on closed Riemannian manifolds: the quasi-symmetry of rescaled Bowen balls, localization to
compact subsets of the regular locus, finiteness of `e^*(X)`, the separating-set variational
characterization, and the characterization of positive rescaled topological entropy.

## Main declarations

- `Papers.arxiv_2506_02383.exists_radius_rescaledBowenBall_quarter_subset`: Lemma `symmetry`.
- `Papers.arxiv_2506_02383.rescaledTopEntropyEReal_eq_iSup_compact`: Lemma `fria` in `EReal`.
- `Papers.arxiv_2506_02383.rescaledTopEntropyEReal_lt_top`,
  `Papers.arxiv_2506_02383.rescaledTopEntropy_eq_iSup_compact`: Lemma `perseguido` (`e^*(X) < ∞`)
  and the `ℝ`-valued form of Lemma `fria`.
- `Papers.arxiv_2506_02383.rescaledTopEntropyEReal_eq_iSup_sep`,
  `Papers.arxiv_2506_02383.rescaledTopEntropy_eq_iSup_sep`: Lemma `rasca`.
- `Papers.arxiv_2506_02383.rescaledTopEntropy_pos_iff`: Proposition `naro`.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 2.3 (Lemmas `\label{symmetry}`) and Section 2.4 (Proposition
`\label{naro}`).

## Formalization Notes

- Line 670 (proof of Lemma `rasca`): writes the unrescaled ball `B(x, t, ε)` instead of the
  rescaled ball `B^*(x, t, ε)` when applying Lemma `symmetry` (`B^*(y, t, ε/4) ⊆ B^*(x, t, ε)`).
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section RescaledTopologicalEntropyProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [CompactSpace M]

/-- **Lemma `symmetry`**: for every $C^1$ vector field `X` on a closed Riemannian manifold `M`,
there exists `r₀ > 0` such that whenever `t ≥ 0`, `0 < ε < r₀`, `x ∈ regSet X`, and
`y ∈ rescaledBowenBall X φ t x (ε / 4)`, one has `y ∈ regSet X` and
`rescaledBowenBall X φ t x (ε / 4) ⊆ rescaledBowenBall X φ t y ε`. -/
theorem exists_radius_rescaledBowenBall_quarter_subset (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ r₀ > 0, ∀ {t ε : ℝ}, 0 ≤ t → 0 < ε → ε < r₀ →
      ∀ {x y : M}, x ∈ regSet X →
        y ∈ rescaledBowenBall X (flowOfVecField X hv) t x (ε / 4) →
        y ∈ regSet X ∧
          rescaledBowenBall X (flowOfVecField X hv) t x (ε / 4) ⊆
            rescaledBowenBall X (flowOfVecField X hv) t y ε := by
  obtain ⟨r₀, hr₀, hwendy⟩ := exists_radius_norm_vecField_between X hv
  let φ := flowOfVecField X hv
  refine ⟨r₀, hr₀, fun {t ε} ht hε0 hεr {x y} hx hy ↦ ?_⟩
  have hy_all : ∀ s ∈ Icc (0 : ℝ) (max t 0),
      dist (φ s x) (φ s y) < (ε / 4) * ‖X (φ s x)‖ :=
    (mem_rescaledBowenBall_iff_forall hv hx).mp hy
  have hnorm_xy : ∀ s ∈ Icc (0 : ℝ) (max t 0),
      (1 / 2 : ℝ) * ‖X (φ s x)‖ ≤ ‖X (φ s y)‖ ∧ ‖X (φ s y)‖ ≤ 2 * ‖X (φ s x)‖ := by
    intro s hs
    apply hwendy
    have hxs_pos : 0 < ‖X (φ s x)‖ := norm_flowOfVecField_pos X hv hx s
    calc dist (φ s x) (φ s y) ≤ (ε / 4) * ‖X (φ s x)‖ := (hy_all s hs).le
      _ ≤ r₀ * ‖X (φ s x)‖ := by
          gcongr; linarith
  have hy_reg : y ∈ regSet X := by
    rw [mem_regSet_iff]
    intro hy0
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (max t 0) := ⟨le_rfl, le_max_right t 0⟩
    have hlow := (hnorm_xy 0 h0mem).1
    have hφ0x : φ 0 x = x := Flow.map_zero_apply φ x
    have hφ0y : φ 0 y = y := Flow.map_zero_apply φ y
    rw [hφ0x, hφ0y, hy0, norm_zero] at hlow
    have hx_pos : 0 < ‖X x‖ := norm_pos_iff.mpr ((mem_regSet_iff (X := X)).mp hx)
    linarith
  refine ⟨hy_reg, fun w hw ↦ ?_⟩
  have hw_all : ∀ s ∈ Icc (0 : ℝ) (max t 0),
      dist (φ s x) (φ s w) < (ε / 4) * ‖X (φ s x)‖ :=
    (mem_rescaledBowenBall_iff_forall hv hx).mp hw
  rw [mem_rescaledBowenBall_iff_forall hv hy_reg]
  intro s hs
  have hlow_s : ‖X (φ s x)‖ ≤ 2 * ‖X (φ s y)‖ := by linarith [(hnorm_xy s hs).1]
  have hd1 : dist (φ s y) (φ s x) < (ε / 2) * ‖X (φ s y)‖ := by
    rw [dist_comm]
    calc dist (φ s x) (φ s y) < (ε / 4) * ‖X (φ s x)‖ := hy_all s hs
      _ ≤ (ε / 4) * (2 * ‖X (φ s y)‖) := by gcongr
      _ = (ε / 2) * ‖X (φ s y)‖ := by ring
  have hd2 : dist (φ s x) (φ s w) < (ε / 2) * ‖X (φ s y)‖ := by
    calc dist (φ s x) (φ s w) < (ε / 4) * ‖X (φ s x)‖ := hw_all s hs
      _ ≤ (ε / 4) * (2 * ‖X (φ s y)‖) := by gcongr
      _ = (ε / 2) * ‖X (φ s y)‖ := by ring
  calc dist (φ s y) (φ s w) ≤ dist (φ s y) (φ s x) + dist (φ s x) (φ s w) := dist_triangle _ _ _
    _ < (ε / 2) * ‖X (φ s y)‖ + (ε / 2) * ‖X (φ s y)‖ := add_lt_add hd1 hd2
    _ = ε * ‖X (φ s y)‖ := by ring

omit [CompleteSpace E] [BoundarylessManifold I M] [IsRiemannianManifold I M] [CompactSpace M] in
/-- Positive lower bound for `‖X‖` on any compact subset `K ⊆ regSet X` (used in Lemmas `fria`
and `rasca` to embed `K ⊆ levelSet X ε` for small `ε > 0`). -/
lemma exists_pos_forall_lt_levelSet_of_isCompact {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    ∃ ε_K > 0, ∀ ε : ℝ, ε ≤ ε_K → K ⊆ levelSet X ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ ↦ empty_subset _⟩
  obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
    (continuous_norm_vecField hv.continuous).continuousOn
  refine ⟨‖X z₀‖, norm_pos_iff.mpr ((mem_regSet_iff (X := X)).mp (hKreg hz₀K)),
    fun ε hε x hxK ↦ mem_levelSet_iff.mpr (hε.trans (hz₀min hxK))⟩

omit [IsRiemannianManifold I M] in
/-- **Lemma `fria` (extended `EReal` form)**: for every $C^1$ vector field `X` on a closed
Riemannian manifold `M`, `e^*(X) = sup_{K ⊆ M^* compact} e^*(X, K)`. -/
theorem rescaledTopEntropyEReal_eq_iSup_compact (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    rescaledTopEntropyEReal X (flowOfVecField X hv) =
      ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X),
        rescaledTopEntropyOnEReal X (flowOfVecField X hv) K := by
  let φ := flowOfVecField X hv
  apply le_antisymm
  · rw [rescaledTopEntropyEReal_def]
    refine iSup₂_le fun ε hε ↦ ?_
    have hKε : IsCompact (levelSet X ε) ∧ levelSet X ε ⊆ regSet X :=
      ⟨isCompact_levelSet hv.continuous ε, levelSet_subset_regSet hε⟩
    refine le_iSup₂_of_le (levelSet X ε) hKε ?_
    rw [rescaledTopEntropyOnEReal_def]
    refine le_iSup₂_of_le ε hε ?_
    rw [rescaledTopEntropyScale_def, rescaledTopEntropyOnScale_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine enatLogRate_mono_left ht ?_
    rw [rescaledSpanMincardOn_def]
    exact le_iInf₂ fun F hF ↦
      rescaledSpanMincard_le_card (isRescaledSpanning_iff.mpr (isRescaledSpanningOn_iff.mp hF))
  · refine iSup₂_le fun K ⟨hK, hKreg⟩ ↦ ?_
    obtain ⟨ε_K, hε_K, hKsub⟩ := exists_pos_forall_lt_levelSet_of_isCompact hv hK hKreg
    rw [rescaledTopEntropyOnEReal_def]
    refine iSup₂_le fun ε hε ↦ ?_
    set γ := min ε ε_K
    have hγ_pos : 0 < γ := lt_min hε hε_K
    have hγ_le_ε : γ ≤ ε := min_le_left _ _
    have hK_γ : K ⊆ levelSet X γ := hKsub γ (min_le_right _ _)
    calc rescaledTopEntropyOnScale X φ ε K
        ≤ rescaledTopEntropyOnScale X φ γ K :=
          rescaledTopEntropyOnScale_antitone X φ K hγ_le_ε
      _ ≤ rescaledTopEntropyScale X φ γ := by
          rw [rescaledTopEntropyOnScale_def, rescaledTopEntropyScale_def]
          refine Filter.limsup_le_limsup ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          refine enatLogRate_mono_left ht ?_
          rw [rescaledSpanMincard_def]
          refine le_iInf₂ fun F hF ↦ rescaledSpanMincardOn_le_card ?_
          rw [isRescaledSpanning_iff] at hF
          exact isRescaledSpanningOn_iff.mpr ⟨hF.1, hK_γ.trans hF.2⟩
      _ ≤ rescaledTopEntropyEReal X φ := by
          rw [rescaledTopEntropyEReal_def]
          exact le_iSup₂ (f := fun δ (_ : δ ∈ Ioi (0 : ℝ)) ↦ rescaledTopEntropyScale X φ δ)
            γ hγ_pos

/-- Finite integer-grid net in a `d`-dimensional normed space `E` (lines 530–535 of Lemma
`perseguido`): there exists a constant `B ≥ 1` such that for every `0 < δ ≤ 1`, there is a finite
grid `G : Finset E` contained in `Metric.ball 0 2` of cardinality at most `Nat.ceil (5 / δ) ^ d`
that `B * δ`-approximates every point of `Metric.ball 0 1`. -/
private lemma exists_euclidean_grid_net (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ G : Finset V,
        (↑G : Set V) ⊆ Metric.ball (0 : V) 2 ∧
        (G.card : ℝ) ≤ (5 / δ) ^ (Module.finrank ℝ V) ∧
        ∀ v ∈ Metric.ball (0 : V) 1, ∃ u ∈ G, ‖u - v‖ ≤ B * δ := by
  classical
  let d := Module.finrank ℝ V
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd0
    refine ⟨1, le_rfl, fun δ hδ _ ↦ ⟨{0}, ?_, ?_, ?_⟩⟩
    · intro x hx
      rw [Finset.coe_singleton, mem_singleton_iff] at hx
      subst hx
      exact Metric.mem_ball_self zero_lt_two
    · simp [d, hd0]
    · intro v _
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      rw [Subsingleton.elim (0 : V) v, sub_self, norm_zero]
      positivity
  · let b := Module.finBasis ℝ V
    let eL : V ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
    set C₁ := max 1 ‖(eL : V →L[ℝ] (Fin d → ℝ))‖
    set C₂ := max 1 ‖(eL.symm : (Fin d → ℝ) →L[ℝ] V)‖
    have hC₁ : 1 ≤ C₁ := le_max_left _ _
    have hC₂ : 1 ≤ C₂ := le_max_left _ _
    have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
    have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le hC₂
    refine ⟨2 * C₁ * C₂, by nlinarith, fun δ hδ0 hδ1 ↦ ?_⟩
    set M_int : ℕ := Nat.floor (1 / δ)
    have hM_le : (M_int : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hM_gt : 1 / δ - 1 < (M_int : ℝ) := Nat.sub_one_lt_floor (1 / δ)
    have hM_pos : 0 < M_int := by
      have h1 : 1 ≤ 1 / δ := one_le_div hδ0 |>.mpr hδ1
      exact Nat.floor_pos.mpr h1
    let I_box : Finset ℤ := Finset.Icc (-(M_int : ℤ)) (M_int : ℤ)
    have hI_card_real : (I_box.card : ℝ) ≤ 5 / δ := by
      have hcard_eq : I_box.card = 2 * M_int + 1 := by
        dsimp only [I_box]
        rw [Int.card_Icc]
        omega
      rw [hcard_eq]
      push_cast
      have h1_le : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
      calc 2 * (M_int : ℝ) + 1 ≤ 2 * (1 / δ) + (1 / δ) := by gcongr
        _ = 3 / δ := by ring
        _ ≤ 5 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
    let P_box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ I_box
    let toV : (Fin d → ℤ) → V := fun l ↦ eL.symm (fun j ↦ (C₁ * δ) * (l j : ℝ))
    let G_raw : Finset V := P_box.image toV
    let G : Finset V := G_raw.filter fun u ↦ u ∈ Metric.ball (0 : V) 2
    refine ⟨G, ?_, ?_, ?_⟩
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · have hcard1 : G.card ≤ P_box.card :=
        (Finset.card_filter_le _ _).trans Finset.card_image_le
      have hcard_P : P_box.card = I_box.card ^ d := by
        simp [P_box]
      calc (G.card : ℝ) ≤ (P_box.card : ℝ) := by exact_mod_cast hcard1
        _ = (I_box.card : ℝ) ^ d := by rw [hcard_P]; push_cast; rfl
        _ ≤ (5 / δ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card_real d
    · intro v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hcoord_le : ∀ j : Fin d, |eL v j| < C₁ := by
        intro j
        calc |eL v j| ≤ ‖eL v‖ := norm_le_pi_norm (eL v) j
          _ ≤ ‖(eL : V →L[ℝ] (Fin d → ℝ))‖ * ‖v‖ := (eL : V →L[ℝ] (Fin d → ℝ)).le_opNorm v
          _ ≤ C₁ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
          _ < C₁ * 1 := mul_lt_mul_of_pos_left hv hC₁_pos
          _ = C₁ := mul_one C₁
      let l : Fin d → ℤ := fun j ↦
        max (-(M_int : ℤ)) (min (M_int : ℤ) (Int.floor (eL v j / (C₁ * δ))))
      have hl_mem : l ∈ P_box := by
        rw [Fintype.mem_piFinset]
        intro j
        dsimp only [I_box, l]
        rw [Finset.mem_Icc]
        refine ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
      have hl_err : ∀ j : Fin d, |(C₁ * δ) * (l j : ℝ) - eL v j| ≤ C₁ * δ := by
        intro j
        set q := eL v j / (C₁ * δ)
        have hC₁δ_pos : 0 < C₁ * δ := mul_pos hC₁_pos hδ0
        have hq_abs : |q| < 1 / δ := by
          dsimp only [q]
          rw [abs_div, abs_of_pos hC₁δ_pos, div_lt_iff₀ hC₁δ_pos]
          calc |eL v j| < C₁ := hcoord_le j
            _ = (1 / δ) * (C₁ * δ) := by field_simp
        have hq_bounds := abs_lt.mp hq_abs
        set k_fl := Int.floor q
        have hk_le_q : (k_fl : ℝ) ≤ q := Int.floor_le q
        have hq_lt_k1 : q < (k_fl : ℝ) + 1 := Int.lt_floor_add_one q
        have hk_upper : k_fl ≤ (M_int : ℤ) := by
          have hk_lt : (k_fl : ℝ) < (M_int : ℝ) + 1 := by linarith
          exact Int.le_of_lt_add_one (by exact_mod_cast hk_lt)
        have hk_lower : -(M_int : ℤ) - 1 ≤ k_fl := by
          have hk_gt : -((M_int : ℝ) + 1) - 1 < (k_fl : ℝ) := by linarith
          have hk_int : (-(M_int : ℤ) - 2 : ℤ) < k_fl := by
            have : ((-(M_int : ℤ) - 2 : ℤ) : ℝ) < (k_fl : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        have hlj_dist : |(l j : ℝ) - q| ≤ 1 := by
          dsimp only [l]
          rw [min_eq_right hk_upper]
          by_cases hlow : -(M_int : ℤ) ≤ k_fl
          · rw [max_eq_right hlow, abs_le]
            exact ⟨by linarith, by linarith⟩
          · push Not at hlow
            have hk_eq : k_fl = -(M_int : ℤ) - 1 := by omega
            rw [max_eq_left hlow.le, abs_le]
            have hq_gt : -(1 / δ) < q := by linarith [hq_bounds.1]
            have h1 : ((-(M_int : ℤ) : ℤ) : ℝ) - q ≤ 1 := by
              push_cast
              linarith
            have h2 : -1 ≤ ((-(M_int : ℤ) : ℤ) : ℝ) - q := by
              have hq_lt' : q < ((-(M_int : ℤ) - 1 : ℤ) : ℝ) + 1 := by
                simpa [hk_eq] using hq_lt_k1
              push_cast at hq_lt' ⊢
              linarith
            exact ⟨h2, h1⟩
        have heq_j : eL v j = (C₁ * δ) * q := by
          dsimp only [q]; field_simp
        rw [heq_j, ← mul_sub, abs_mul, abs_of_pos hC₁δ_pos]
        exact mul_le_of_le_one_right hC₁δ_pos.le hlj_dist
      have hu_v_norm : ‖toV l - v‖ ≤ C₁ * C₂ * δ := by
        have hv_eq : v = eL.symm (eL v) := (eL.symm_apply_apply v).symm
        dsimp only [toV]
        conv_lhs => rw [hv_eq, ← map_sub]
        have hC₁δ_pos : 0 < C₁ * δ := mul_pos hC₁_pos hδ0
        have hsup : ‖(fun j : Fin d ↦ C₁ * δ * (l j : ℝ)) - eL v‖ ≤ C₁ * δ := by
          refine (pi_norm_le_iff_of_nonneg hC₁δ_pos.le).mpr fun j ↦ ?_
          simpa [Real.norm_eq_abs] using hl_err j
        calc ‖eL.symm ((fun j ↦ C₁ * δ * (l j : ℝ)) - eL v)‖
            ≤ ‖(eL.symm : (Fin d → ℝ) →L[ℝ] V)‖ *
                ‖(fun j ↦ C₁ * δ * (l j : ℝ)) - eL v‖ :=
              (eL.symm : (Fin d → ℝ) →L[ℝ] V).le_opNorm _
          _ ≤ C₂ * (C₁ * δ) :=
              mul_le_mul (le_max_right _ _) hsup (norm_nonneg _) hC₂_pos.le
          _ = C₁ * C₂ * δ := by ring
      by_cases hu_ball : toV l ∈ Metric.ball (0 : V) 2
      · refine ⟨toV l, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hl_mem, hu_ball⟩, ?_⟩
        have hpos_prod : 0 ≤ C₁ * C₂ * δ := mul_nonneg (mul_nonneg hC₁_pos.le hC₂_pos.le) hδ0.le
        linarith
      · have h0_in_P : (0 : Fin d → ℤ) ∈ P_box := by
          rw [Fintype.mem_piFinset]
          intro j
          dsimp only [I_box]
          rw [Finset.mem_Icc]
          change -(M_int : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (M_int : ℤ)
          omega
        have htoV0 : toV 0 = 0 := by
          dsimp only [toV]
          have hfn0 : (fun j : Fin d ↦ C₁ * δ * (((0 : Fin d → ℤ) j : ℤ) : ℝ)) = 0 := by
            ext j; simp
          rw [hfn0, map_zero]
        have h0_in_G : (0 : V) ∈ G := by
          refine Finset.mem_filter.mpr ⟨?_, Metric.mem_ball_self zero_lt_two⟩
          rw [← htoV0]
          exact Finset.mem_image_of_mem _ h0_in_P
        have hbig : 1 ≤ C₁ * C₂ * δ := by
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hu_ball
          have htri : ‖toV l‖ ≤ ‖v‖ + ‖toV l - v‖ := norm_le_insert' (toV l) v
          linarith
        refine ⟨0, h0_in_G, ?_⟩
        rw [zero_sub, norm_neg]
        linarith

/-- **Lemma `perseguido` (extended `EReal` finiteness)**: for every $C^1$ vector field `X` on a
closed Riemannian manifold `M`, `rescaledTopEntropyEReal X (flowOfVecField X hv) < ⊤`. -/
theorem rescaledTopEntropyEReal_lt_top (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    rescaledTopEntropyEReal X (flowOfVecField X hv) < ⊤ := by
  classical
  let φ := flowOfVecField X hv
  rcases isEmpty_or_nonempty M with hM | _
  · rw [rescaledTopEntropyEReal_eq_iSup_compact X hv]
    have hzero : ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X),
        rescaledTopEntropyOnEReal X φ K ≤ (0 : EReal) := by
      refine iSup₂_le fun K _ ↦ ?_
      have hKempty : K = ∅ := Set.eq_empty_of_isEmpty K
      subst hKempty
      rw [rescaledTopEntropyOnEReal_def]
      refine iSup₂_le fun ε _ ↦ ?_
      rw [rescaledTopEntropyOnScale_def]
      refine Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      have h0span : IsRescaledSpanningOn X φ t ε ∅ (∅ : Finset M) := by simp
      have hmin0 : rescaledSpanMincardOn X φ t ε ∅ = 0 :=
        le_zero_iff.mp (by simpa using rescaledSpanMincardOn_le_card h0span)
      simp [hmin0]
    exact lt_of_le_of_lt hzero EReal.zero_lt_top
  · have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
    let d := Module.finrank ℝ E
    obtain ⟨C_norm, L_norm, hC_norm, hL_norm, hcope⟩ := exists_exp_norm_flowOfVecField_bounds X hv
    obtain ⟨C_dist, L_dist, hC_dist, hL_dist, hdist_exp⟩ :=
      exists_exp_dist_flowOfVecField_bound X hv
    obtain ⟨B_grid, hB_grid, hgrid⟩ := exists_euclidean_grid_net E
    set L := max (L_norm + L_dist) 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    suffices hbound : rescaledTopEntropyEReal X φ ≤ (((d : ℝ) * L : ℝ) : EReal) from
      lt_of_le_of_lt hbound (EReal.coe_lt_top _)
    rw [rescaledTopEntropyEReal_eq_iSup_compact X hv]
    refine iSup₂_le fun K ⟨hK, hKreg⟩ ↦ ?_
    obtain ⟨n_cov, f_cov, A_cov, ρ_cov, hA_pos, hρ_pos, hK_cov1, hcov2_reg, hLip_f, hρ_low⟩ :=
      exists_finite_model_ball_cover X hv hK hKreg
    rw [rescaledTopEntropyOnEReal_def]
    refine iSup₂_le fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε
    set C_tot := C_norm * C_dist
    have hC_tot : 1 ≤ C_tot := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ C_norm * C_dist := mul_le_mul hC_norm hC_dist zero_le_one (zero_le_one.trans hC_norm)
    set Q := 2 * C_tot * A_cov * B_grid / ρ_cov
    have hQ_pos : 0 < Q := by positivity
    have hev_delta : ∀ᶠ t : ℝ in atTop, ε / (Real.exp (L * t) * Q) ≤ 1 := by
      have htend : Tendsto (fun t : ℝ ↦ ε / (Real.exp (L * t) * Q)) atTop (𝓝 0) := by
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (L * t) * Q) atTop atTop :=
          ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' hL_pos)).atTop_mul_const
            hQ_pos)
        exact tendsto_const_nhds.div_atTop hexp
      exact (htend.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    set M_const : ℝ := (n_cov : ℝ) * (5 * Q / ε) ^ d + 1
    have hM_const_pos : 1 ≤ M_const := by
      dsimp only [M_const]
      have : 0 ≤ (n_cov : ℝ) * (5 * Q / ε) ^ d := by positivity
      linarith
    have hev_card : ∀ᶠ t : ℝ in atTop,
        (rescaledSpanMincardOn X φ t ε K : ℝ≥0∞) ≤
          ENNReal.ofReal (M_const * Real.exp (((d : ℝ) * L) * t)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev_delta] with t ht0 hδ_le1
      set δ_t := ε / (Real.exp (L * t) * Q)
      have hδ_pos : 0 < δ_t := by positivity
      obtain ⟨G, hG_ball2, hG_card, hG_approx⟩ := hgrid δ_t hδ_pos hδ_le1
      let F : Finset M := Finset.biUnion Finset.univ fun i : Fin n_cov ↦ G.image (f_cov i)
      have hF_span : IsRescaledSpanningOn X φ t ε K F := by
        rw [isRescaledSpanningOn_iff]
        refine ⟨?_, ?_⟩
        · intro x hxF
          rw [Finset.coe_biUnion, mem_iUnion] at hxF
          obtain ⟨i, hx_i⟩ := hxF
          have hx_im : x ∈ f_cov i '' (G : Set E) := by
            simpa [Finset.coe_image] using hx_i
          exact hcov2_reg (mem_iUnion.mpr ⟨i, image_mono hG_ball2 hx_im⟩)
        · intro y hyK
          obtain ⟨i, ⟨v, hv1, rfl⟩⟩ := mem_iUnion.mp (hK_cov1 hyK)
          obtain ⟨u, huG, huv⟩ := hG_approx v hv1
          have hxF : f_cov i u ∈ F :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ huG⟩
          have hu2 : u ∈ Metric.ball (0 : E) 2 := hG_ball2 huG
          have hv2 : v ∈ Metric.ball (0 : E) 2 := Metric.ball_subset_ball (by norm_num) hv1
          have hX_low_x : ρ_cov ≤ ‖X (f_cov i u)‖ :=
            hρ_low _ (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hu2⟩)
          have hd_xy : dist (f_cov i u) (f_cov i v) ≤
              (ε / (2 * C_tot * Real.exp (L * t))) * ‖X (f_cov i u)‖ := by
            calc dist (f_cov i u) (f_cov i v)
                ≤ A_cov * ‖u - v‖ := hLip_f i u v hu2 hv2
              _ ≤ A_cov * (B_grid * δ_t) := by gcongr
              _ = (ε / (2 * C_tot * Real.exp (L * t))) * ρ_cov := by
                  dsimp only [δ_t, Q]
                  field_simp
              _ ≤ (ε / (2 * C_tot * Real.exp (L * t))) * ‖X (f_cov i u)‖ :=
                  mul_le_mul_of_nonneg_left hX_low_x (by positivity)
          have hx_reg : f_cov i u ∈ regSet X :=
            hcov2_reg (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hu2⟩)
          refine mem_biUnion hxF ((mem_rescaledBowenBall_iff_forall hv hx_reg).mpr ?_)
          intro s hs
          have hs_max : max t 0 = t := max_eq_left ht0.le
          have hs_le_t : s ≤ t := hs.2.trans_eq hs_max
          have hs_abs : |s| = s := abs_of_nonneg hs.1
          have hLs : (L_norm + L_dist) * s ≤ L * t := by
            calc (L_norm + L_dist) * s ≤ L * s :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1
              _ ≤ L * t := mul_le_mul_of_nonneg_left hs_le_t hL_pos.le
          have hX_s_low : C_norm⁻¹ * Real.exp (-L_norm * s) * ‖X (f_cov i u)‖ ≤
              ‖X (φ s (f_cov i u))‖ := by
            simpa [hs_abs] using (hcope (f_cov i u) s).1
          have hd_s : dist (φ s (f_cov i u)) (φ s (f_cov i v)) ≤
              C_dist * Real.exp (L_dist * s) * dist (f_cov i u) (f_cov i v) := by
            simpa [hs_abs] using hdist_exp (f_cov i u) (f_cov i v) s
          have hX_pos_s : 0 < ‖X (φ s (f_cov i u))‖ :=
            norm_flowOfVecField_pos X hv hx_reg s
          have hC_norm_pos : 0 < C_norm := zero_lt_one.trans_le hC_norm
          have hX_u_le : ‖X (f_cov i u)‖ ≤
              C_norm * Real.exp (L_norm * s) * ‖X (φ s (f_cov i u))‖ := by
            have h1 := mul_le_mul_of_nonneg_left hX_s_low
              (mul_nonneg hC_norm_pos.le (Real.exp_pos (L_norm * s)).le)
            have h2 : (C_norm * Real.exp (L_norm * s)) *
                (C_norm⁻¹ * Real.exp (-L_norm * s) * ‖X (f_cov i u)‖) =
                ‖X (f_cov i u)‖ := by
              calc (C_norm * Real.exp (L_norm * s)) *
                    (C_norm⁻¹ * Real.exp (-L_norm * s) * ‖X (f_cov i u)‖)
                  = (C_norm * C_norm⁻¹) *
                      (Real.exp (L_norm * s) * Real.exp (-L_norm * s)) * ‖X (f_cov i u)‖ := by ring
                _ = 1 * Real.exp (L_norm * s + (-L_norm * s)) * ‖X (f_cov i u)‖ := by
                    rw [mul_inv_cancel₀ hC_norm_pos.ne', ← Real.exp_add]
                _ = ‖X (f_cov i u)‖ := by simp
            linarith
          calc dist (φ s (f_cov i u)) (φ s (f_cov i v))
              ≤ C_dist * Real.exp (L_dist * s) *
                  ((ε / (2 * C_tot * Real.exp (L * t))) * ‖X (f_cov i u)‖) :=
                hd_s.trans (mul_le_mul_of_nonneg_left hd_xy (by positivity))
            _ ≤ C_dist * Real.exp (L_dist * s) *
                  ((ε / (2 * C_tot * Real.exp (L * t))) *
                    (C_norm * Real.exp (L_norm * s) * ‖X (φ s (f_cov i u))‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hX_u_le (by positivity)) (by positivity)
            _ = (ε / 2) * (Real.exp ((L_norm + L_dist) * s) / Real.exp (L * t)) *
                  ‖X (φ s (f_cov i u))‖ := by
                have hexp_add : Real.exp (L_dist * s) * Real.exp (L_norm * s) =
                    Real.exp ((L_norm + L_dist) * s) := by
                  rw [← Real.exp_add]; ring_nf
                dsimp only [C_tot]
                calc C_dist * Real.exp (L_dist * s) *
                      (ε / (2 * (C_norm * C_dist) * Real.exp (L * t)) *
                        (C_norm * Real.exp (L_norm * s) * ‖X (φ s (f_cov i u))‖))
                    = (C_norm * C_dist) * (Real.exp (L_dist * s) * Real.exp (L_norm * s)) *
                        (ε / (2 * (C_norm * C_dist) * Real.exp (L * t))) *
                        ‖X (φ s (f_cov i u))‖ := by ring
                  _ = (C_norm * C_dist) * Real.exp ((L_norm + L_dist) * s) *
                        (ε / (2 * (C_norm * C_dist) * Real.exp (L * t))) *
                        ‖X (φ s (f_cov i u))‖ := by rw [hexp_add]
                  _ = (ε / 2) * (Real.exp ((L_norm + L_dist) * s) / Real.exp (L * t)) *
                        ‖X (φ s (f_cov i u))‖ := by
                      field_simp
            _ ≤ (ε / 2) * 1 * ‖X (φ s (f_cov i u))‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    ((div_le_one (Real.exp_pos _)).mpr (Real.exp_le_exp.mpr hLs))
                    (by positivity))
                  hX_pos_s.le
            _ < ε * ‖X (φ s (f_cov i u))‖ := by nlinarith
      have hF_card_nat : F.card ≤ n_cov * G.card := by
        calc F.card ≤ ∑ _i : Fin n_cov, G.card :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ Finset.card_image_le)
          _ = n_cov * G.card := by simp
      have hF_card_real : (F.card : ℝ) ≤ M_const * Real.exp (((d : ℝ) * L) * t) := by
        have h5 : 5 / δ_t = (5 * Q / ε) * Real.exp (L * t) := by
          dsimp only [δ_t]; field_simp
        have hexp_pow : (Real.exp (L * t)) ^ d = Real.exp (((d : ℝ) * L) * t) := by
          rw [← Real.exp_nat_mul]; ring_nf
        calc (F.card : ℝ) ≤ (n_cov : ℝ) * (G.card : ℝ) := by exact_mod_cast hF_card_nat
          _ ≤ (n_cov : ℝ) * (5 / δ_t) ^ d := by gcongr
          _ = (n_cov : ℝ) * ((5 * Q / ε) ^ d * (Real.exp (L * t)) ^ d) := by
              rw [h5, mul_pow]
          _ = ((n_cov : ℝ) * (5 * Q / ε) ^ d) * Real.exp (((d : ℝ) * L) * t) := by
              rw [hexp_pow]; ring
          _ ≤ M_const * Real.exp (((d : ℝ) * L) * t) := by
              dsimp only [M_const]
              nlinarith [Real.exp_pos (((d : ℝ) * L) * t)]
      have hmin_le : rescaledSpanMincardOn X φ t ε K ≤ F.card :=
        rescaledSpanMincardOn_le_card hF_span
      calc (rescaledSpanMincardOn X φ t ε K : ℝ≥0∞)
          ≤ (F.card : ℝ≥0∞) := by exact_mod_cast hmin_le
        _ = ENNReal.ofReal (F.card : ℝ) := (ENNReal.ofReal_natCast F.card).symm
        _ ≤ ENNReal.ofReal (M_const * Real.exp (((d : ℝ) * L) * t)) :=
            ENNReal.ofReal_le_ofReal hF_card_real
    rw [rescaledTopEntropyOnScale_def, ← EReal.le_of_forall_lt_iff_le]
    intro z hz
    have hz_real : (d : ℝ) * L < z := EReal.coe_lt_coe_iff.mp hz
    set η : ℝ := z - (d : ℝ) * L
    have hη : 0 < η := sub_pos.mpr hz_real
    have hev_M : ∀ᶠ t : ℝ in atTop,
        M_const ≤ Real.exp (η * t) := by
      have htend : Tendsto (fun t : ℝ ↦ Real.exp (η * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' hη)
      exact htend.eventually_ge_atTop M_const
    have hlimsup : Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSpanMincardOn X φ t ε K) t)
        atTop ≤ ((((d : ℝ) * L + η : ℝ)) : EReal) := by
      refine Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev_card, hev_M] with t ht0 hcard hM_exp
      refine enatLogRate_le_coe_of_nonneg ht0 (by positivity) ?_
      refine hcard.trans (ENNReal.ofReal_le_ofReal ?_)
      calc M_const * Real.exp (((d : ℝ) * L) * t)
          ≤ Real.exp (η * t) * Real.exp (((d : ℝ) * L) * t) := by gcongr
        _ = Real.exp (((d : ℝ) * L + η) * t) := by rw [← Real.exp_add]; ring_nf
    have hz_eq : (d : ℝ) * L + η = z := by dsimp only [η]; ring
    rwa [hz_eq] at hlimsup

/-- Non-extended localized finiteness: `rescaledTopEntropyOnEReal X φ K < ⊤` for compact
`K ⊆ regSet X`. -/
theorem rescaledTopEntropyOnEReal_lt_top (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    rescaledTopEntropyOnEReal X (flowOfVecField X hv) K < ⊤ := by
  have hle : rescaledTopEntropyOnEReal X (flowOfVecField X hv) K ≤
      rescaledTopEntropyEReal X (flowOfVecField X hv) := by
    rw [rescaledTopEntropyEReal_eq_iSup_compact X hv]
    exact le_iSup₂ (f := fun S (_ : IsCompact S ∧ S ⊆ regSet X) ↦
      rescaledTopEntropyOnEReal X (flowOfVecField X hv) S) K ⟨hK, hKreg⟩
  exact lt_of_le_of_lt hle (rescaledTopEntropyEReal_lt_top X hv)

/-- Coercion of `rescaledTopEntropy` back to `EReal` equals `rescaledTopEntropyEReal`. -/
theorem coe_rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    (rescaledTopEntropy X hv : EReal) = rescaledTopEntropyEReal X (flowOfVecField X hv) := by
  rw [rescaledTopEntropy_def]
  exact EReal.coe_toReal (rescaledTopEntropyEReal_lt_top X hv).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (rescaledTopEntropyEReal_nonneg X _)).ne'

/-- **Lemma `fria` (`ℝ`-valued form)**: `e^*(X) = sup_{K ⊆ M^* compact} e^*(X, K)`. -/
theorem rescaledTopEntropy_eq_iSup_compact (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    rescaledTopEntropy X hv =
      ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X), rescaledTopEntropyOn X hv K := by
  let φ := flowOfVecField X hv
  have htop := rescaledTopEntropyEReal_lt_top X hv
  have hK_le_top : ∀ S : Set M, IsCompact S ∧ S ⊆ regSet X →
      rescaledTopEntropyOn X hv S ≤ rescaledTopEntropy X hv := by
    intro S hS
    rw [rescaledTopEntropyOn_def, rescaledTopEntropy_def]
    refine EReal.toReal_le_toReal ?_
      (lt_of_lt_of_le EReal.bot_lt_zero (rescaledTopEntropyOnEReal_nonneg X φ S)).ne' htop.ne
    rw [rescaledTopEntropyEReal_eq_iSup_compact X hv]
    exact le_iSup₂ (f := fun A (_ : IsCompact A ∧ A ⊆ regSet X) ↦
      rescaledTopEntropyOnEReal X φ A) S hS
  apply le_antisymm
  · rw [← EReal.coe_le_coe_iff, coe_rescaledTopEntropy X hv,
      rescaledTopEntropyEReal_eq_iSup_compact X hv]
    refine iSup₂_le fun K hK_pair ↦ ?_
    rcases hK_pair with ⟨hK, hKreg⟩
    have hK_coe : (rescaledTopEntropyOn X hv K : EReal) = rescaledTopEntropyOnEReal X φ K := by
      rw [rescaledTopEntropyOn_def]
      exact EReal.coe_toReal (rescaledTopEntropyOnEReal_lt_top X hv hK hKreg).ne
        (lt_of_lt_of_le EReal.bot_lt_zero (rescaledTopEntropyOnEReal_nonneg X φ K)).ne'
    rw [← hK_coe, EReal.coe_le_coe_iff]
    have hbdd_outer : BddAbove (range fun S : Set M ↦
        ⨆ (_ : IsCompact S ∧ S ⊆ regSet X), rescaledTopEntropyOn X hv S) := by
      refine ⟨rescaledTopEntropy X hv, ?_⟩
      rintro _ ⟨S, rfl⟩
      by_cases hS : IsCompact S ∧ S ⊆ regSet X
      · simp only [ciSup_pos hS]
        exact hK_le_top S hS
      · simp only [ciSup_neg hS, Real.sSup_empty]
        exact rescaledTopEntropy_nonneg X hv
    have hle := le_ciSup hbdd_outer K
    have hpos_eq : (⨆ (_ : IsCompact K ∧ K ⊆ regSet X), rescaledTopEntropyOn X hv K) =
        rescaledTopEntropyOn X hv K :=
      ciSup_pos ⟨hK, hKreg⟩
    rwa [hpos_eq] at hle
  · refine ciSup_le fun K ↦ ?_
    by_cases hK : IsCompact K ∧ K ⊆ regSet X
    · simp only [ciSup_pos hK]
      exact hK_le_top K hK
    · simp only [ciSup_neg hK, Real.sSup_empty]
      exact rescaledTopEntropy_nonneg X hv

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Scale-`ε` separating-set growth rate `limsup_{t → ∞} t⁻¹ log S^*(t, ε, K)` in `EReal`. -/
def rescaledSepEntropyOnScale (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (ε : ℝ) (K : Set M) : EReal :=
  Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSepMaxcardOn X φ t ε K) t) atTop

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Extended separating-set localized entropy `lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log S^*(t, ε, K)`. -/
def rescaledSepEntropyOnEReal (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) : EReal :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), rescaledSepEntropyOnScale X φ ε K

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Definitional unfolding of `rescaledSepEntropyOnScale`. -/
lemma rescaledSepEntropyOnScale_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (ε : ℝ) (K : Set M) :
    rescaledSepEntropyOnScale X φ ε K =
      Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSepMaxcardOn X φ t ε K) t) atTop := by
  unfold rescaledSepEntropyOnScale; rfl

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Definitional unfolding of `rescaledSepEntropyOnEReal`. -/
lemma rescaledSepEntropyOnEReal_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) :
    rescaledSepEntropyOnEReal X φ K =
      ⨆ ε ∈ Set.Ioi (0 : ℝ), rescaledSepEntropyOnScale X φ ε K := by
  unfold rescaledSepEntropyOnEReal; rfl

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Antitonicity of `rescaledSepEntropyOnScale` on `(0, ∞)`. -/
lemma rescaledSepEntropyOnScale_antitoneOn (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) : AntitoneOn (fun ε : ℝ ↦ rescaledSepEntropyOnScale X φ ε K) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hε
  dsimp only
  rw [rescaledSepEntropyOnScale_def, rescaledSepEntropyOnScale_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact enatLogRate_mono_left ht (rescaledSepMaxcardOn_antitone_radius X φ t K hε₁ hε₂ hε)

/-- Packing-to-spanning inequality and finiteness of `S^*(t, ε, K)` (inequality `veneno`, lines
604–631 of Lemma `rasca`). -/
theorem rescaledSepMaxcardOn_le_rescaledSpanMincardOn_quarter (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ r₀ > 0, ∀ {t ε : ℝ}, 0 ≤ t → 0 < ε → ε < r₀ →
      ∀ {K : Set M}, K ⊆ regSet X →
        rescaledSepMaxcardOn X (flowOfVecField X hv) t ε K ≤
          rescaledSpanMincardOn X (flowOfVecField X hv) t (ε / 4) K := by
  classical
  obtain ⟨r₀, hr₀, hsym⟩ := exists_radius_rescaledBowenBall_quarter_subset X hv
  let φ := flowOfVecField X hv
  refine ⟨r₀, hr₀, fun {t ε} ht hε0 hεr {K} _ ↦ ?_⟩
  rw [rescaledSepMaxcardOn_def, rescaledSpanMincardOn_def]
  refine iSup₂_le fun E_sep hE_sep ↦ le_iInf₂ fun F_span hF_span ↦ ?_
  rw [isRescaledSepOn_iff] at hE_sep
  rw [isRescaledSpanningOn_iff] at hF_span
  have hcov_E : ∀ x : E_sep, ∃ z : F_span,
      (x : M) ∈ rescaledBowenBall X φ t (z : M) (ε / 4) := by
    intro ⟨x, hxE⟩
    have hx_cov := hF_span.2 (hE_sep.1 hxE)
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp hx_cov
    exact ⟨⟨z, hzF⟩, hxz⟩
  choose g hg using hcov_E
  have hg_inj : Function.Injective g := by
    intro ⟨x, hxE⟩ ⟨x', hx'E⟩ hgeq
    apply Subtype.ext
    have hzx := hg ⟨x, hxE⟩
    have hzx' := hg ⟨x', hx'E⟩
    rw [hgeq] at hzx
    set z : M := (g ⟨x', hx'E⟩ : M)
    have hz_reg : z ∈ regSet X := hF_span.1 (g ⟨x', hx'E⟩).2
    have hsub := (hsym ht hε0 hεr hz_reg hzx).2
    have hx'_in : x' ∈ rescaledBowenBall X φ t x ε ∩ (E_sep : Set M) :=
      ⟨hsub hzx', hx'E⟩
    rw [hE_sep.2 x hxE] at hx'_in
    exact (mem_singleton_iff.mp hx'_in).symm
  have hcard : E_sep.card ≤ F_span.card := by
    simpa using Fintype.card_le_of_injective g hg_inj
  exact_mod_cast hcard

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Attainment of `S^*(t, ε, K)` by a maximal finite separating set whenever `S^*(t, ε, K) < ⊤`. -/
lemma exists_finset_isRescaledSepOn_card_eq (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K : Set M)
    (hlt_top : rescaledSepMaxcardOn X φ t ε K < ⊤) :
    ∃ E_max : Finset M, IsRescaledSepOn X φ t ε K E_max ∧
      (E_max.card : ℕ∞) = rescaledSepMaxcardOn X φ t ε K := by
  set S_val := rescaledSepMaxcardOn X φ t ε K
  cases hS : S_val with
  | top =>
    rw [hS] at hlt_top
    exact absurd rfl hlt_top.ne
  | coe m =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨∅, isRescaledSepOn_iff.mpr ⟨by simp, fun x hx ↦ False.elim (by simp at hx)⟩, by simp⟩
    · by_contra hno
      push Not at hno
      have hle_pred : S_val ≤ ((m - 1 : ℕ) : ℕ∞) := by
        dsimp only [S_val]
        rw [rescaledSepMaxcardOn_def]
        refine iSup₂_le fun E_sep hE ↦ ?_
        have hle_m : (E_sep.card : ℕ∞) ≤ (m : ℕ∞) := by
          rw [← hS]; exact card_le_rescaledSepMaxcardOn hE
        have hne_m : (E_sep.card : ℕ∞) ≠ (m : ℕ∞) := hno E_sep hE
        have hlt_m : E_sep.card < m :=
          lt_of_le_of_ne (by exact_mod_cast hle_m) (fun hc ↦ hne_m (by exact_mod_cast hc))
        exact_mod_cast Nat.le_sub_one_of_lt hlt_m
      rw [hS] at hle_pred
      have hm_le : m ≤ m - 1 := by exact_mod_cast hle_pred
      omega

/-- Spanning-to-packing inequality `R^*(t, ε) ≤ S^*(t, ε / 4, M_ε)` (`\eqref{metro}`, lines
641–673 of Lemma `rasca`). -/
theorem rescaledSpanMincard_le_rescaledSepMaxcardOn_quarter (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ r₀ > 0, ∀ {t ε : ℝ}, 0 ≤ t → 0 < ε → ε < r₀ →
      rescaledSpanMincard X (flowOfVecField X hv) t ε ≤
        rescaledSepMaxcardOn X (flowOfVecField X hv) t (ε / 4) (levelSet X ε) := by
  classical
  obtain ⟨r₁, hr₁, hsym⟩ := exists_radius_rescaledBowenBall_quarter_subset X hv
  obtain ⟨r₂, hr₂, hpack_le⟩ := rescaledSepMaxcardOn_le_rescaledSpanMincardOn_quarter X hv
  let φ := flowOfVecField X hv
  set r₀ := min r₁ (4 * r₂)
  have hr₀ : 0 < r₀ := lt_min hr₁ (by positivity)
  refine ⟨r₀, hr₀, fun {t ε} ht hε0 hεr ↦ ?_⟩
  have hε_r₁ : ε < r₁ := hεr.trans_le (min_le_left _ _)
  have hε4_r₂ : ε / 4 < r₂ := by
    have : ε < 4 * r₂ := hεr.trans_le (min_le_right _ _)
    linarith
  have hε4_pos : 0 < ε / 4 := by positivity
  have hKε_comp : IsCompact (levelSet X ε) := isCompact_levelSet hv.continuous ε
  have hKε_reg : levelSet X ε ⊆ regSet X := levelSet_subset_regSet hε0
  have hS_lt_top : rescaledSepMaxcardOn X φ t (ε / 4) (levelSet X ε) < ⊤ :=
    (hpack_le ht hε4_pos hε4_r₂ hKε_reg).trans_lt
      (rescaledSpanMincardOn_lt_top hv t (by positivity) hKε_comp hKε_reg)
  obtain ⟨E_max, hE_sep, hE_card⟩ :=
    exists_finset_isRescaledSepOn_card_eq X φ t (ε / 4) (levelSet X ε) hS_lt_top
  have hE_sub : (E_max : Set M) ⊆ levelSet X ε := (isRescaledSepOn_iff.mp hE_sep).1
  rw [← hE_card]
  refine rescaledSpanMincard_le_card ?_
  rw [isRescaledSpanning_iff]
  refine ⟨hE_sub.trans hKε_reg, fun y hyK ↦ ?_⟩
  by_cases hyE : y ∈ E_max
  · exact mem_biUnion hyE (self_mem_rescaledBowenBall X φ t y hε0)
  · have hnot_sep : ¬ IsRescaledSepOn X φ t (ε / 4) (levelSet X ε)
        (insert y E_max : Finset M) := by
      intro hins_sep
      have hcard_le := card_le_rescaledSepMaxcardOn hins_sep
      rw [← hE_card, Finset.card_insert_of_notMem hyE] at hcard_le
      have hnat : E_max.card + 1 ≤ E_max.card := by exact_mod_cast hcard_le
      omega
    rw [isRescaledSepOn_iff_pairwise hε4_pos] at hnot_sep
    have hins_sub : ((insert y E_max : Finset M) : Set M) ⊆ levelSet X ε := by
      rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hyK, hE_sub⟩
    have hnot_pw : ¬ ((insert y E_max : Finset M) : Set M).Pairwise
        (fun a b ↦ ε / 4 ≤ rescaledBowenDist X φ t a b) :=
      fun hpw ↦ hnot_sep ⟨hins_sub, hpw⟩
    rw [Set.Pairwise] at hnot_pw
    push Not at hnot_pw
    obtain ⟨a, ha_ins, b, hb_ins, hab_ne, hdist_lt⟩ := hnot_pw
    have hE_pw := ((isRescaledSepOn_iff_pairwise hε4_pos).mp hE_sep).2
    rw [Finset.coe_insert, mem_insert_iff] at ha_ins hb_ins
    rcases ha_ins with hya | haE
    · subst hya
      rcases hb_ins with hyb | hbE
      · exact absurd hyb.symm hab_ne
      · have ha_reg : a ∈ regSet X := hKε_reg hyK
        have hb_ball_a : b ∈ rescaledBowenBall X φ t a (ε / 4) :=
          mem_rescaledBowenBall_iff.mpr hdist_lt
        have hsub := (hsym ht hε0 hε_r₁ ha_reg hb_ball_a).2
        have ha_in_b : a ∈ rescaledBowenBall X φ t b ε :=
          hsub (self_mem_rescaledBowenBall X φ t a hε4_pos)
        exact mem_biUnion hbE ha_in_b
    · rcases hb_ins with hyb | hbE
      · subst hyb
        exact mem_biUnion haE
          (rescaledBowenBall_mono_radius (by linarith) (mem_rescaledBowenBall_iff.mpr hdist_lt))
      · exact absurd hdist_lt (not_lt_of_ge (hE_pw haE hbE hab_ne))

/-- **Lemma `rasca` (extended `EReal` form)**:
`e^*(X) = sup_{K ⊆ M^* compact} lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log S^*(t, ε, K)`. -/
theorem rescaledTopEntropyEReal_eq_iSup_sep (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    rescaledTopEntropyEReal X (flowOfVecField X hv) =
      ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X),
        rescaledSepEntropyOnEReal X (flowOfVecField X hv) K := by
  let φ := flowOfVecField X hv
  obtain ⟨r₁, hr₁, hpack_le⟩ := rescaledSepMaxcardOn_le_rescaledSpanMincardOn_quarter X hv
  obtain ⟨r₂, hr₂, hspan_le⟩ := rescaledSpanMincard_le_rescaledSepMaxcardOn_quarter X hv
  apply le_antisymm
  · rw [rescaledTopEntropyEReal_def]
    refine iSup₂_le fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε
    set γ := min ε (r₂ / 2)
    have hγ_pos : 0 < γ := lt_min hε_pos (by positivity)
    have hγ_lt : γ < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂)
    have hKγ : IsCompact (levelSet X γ) ∧ levelSet X γ ⊆ regSet X :=
      ⟨isCompact_levelSet hv.continuous γ, levelSet_subset_regSet hγ_pos⟩
    have hγ4_mem : γ / 4 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by positivity)
    calc rescaledTopEntropyScale X φ ε
        ≤ rescaledTopEntropyScale X φ γ :=
          rescaledTopEntropyScale_antitone X φ (min_le_left _ _)
      _ ≤ rescaledSepEntropyOnScale X φ (γ / 4) (levelSet X γ) := by
          rw [rescaledTopEntropyScale_def, rescaledSepEntropyOnScale_def]
          refine Filter.limsup_le_limsup ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact enatLogRate_mono_left ht (hspan_le ht.le hγ_pos hγ_lt)
      _ ≤ rescaledSepEntropyOnEReal X φ (levelSet X γ) := by
          rw [rescaledSepEntropyOnEReal_def]
          exact le_iSup₂ (f := fun δ (_ : δ ∈ Ioi (0 : ℝ)) ↦
            rescaledSepEntropyOnScale X φ δ (levelSet X γ)) (γ / 4) hγ4_mem
      _ ≤ ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X), rescaledSepEntropyOnEReal X φ K :=
          le_iSup₂ (f := fun K (_ : IsCompact K ∧ K ⊆ regSet X) ↦
            rescaledSepEntropyOnEReal X φ K) (levelSet X γ) hKγ
  · rw [rescaledTopEntropyEReal_eq_iSup_compact X hv]
    refine iSup₂_le fun K ⟨hK, hKreg⟩ ↦ ?_
    rw [rescaledSepEntropyOnEReal_def]
    refine iSup₂_le fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε
    set γ := min ε (r₁ / 2)
    have hγ_pos : 0 < γ := lt_min hε_pos (by positivity)
    have hγ_lt : γ < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
    have hγ4_mem : γ / 4 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by positivity)
    calc rescaledSepEntropyOnScale X φ ε K
        ≤ rescaledSepEntropyOnScale X φ γ K :=
          rescaledSepEntropyOnScale_antitoneOn X φ K hγ_pos hε_pos (min_le_left _ _)
      _ ≤ rescaledTopEntropyOnScale X φ (γ / 4) K := by
          rw [rescaledSepEntropyOnScale_def, rescaledTopEntropyOnScale_def]
          refine Filter.limsup_le_limsup ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact enatLogRate_mono_left ht (hpack_le ht.le hγ_pos hγ_lt hKreg)
      _ ≤ rescaledTopEntropyOnEReal X φ K := by
          rw [rescaledTopEntropyOnEReal_def]
          exact le_iSup₂ (f := fun δ (_ : δ ∈ Ioi (0 : ℝ)) ↦
            rescaledTopEntropyOnScale X φ δ K) (γ / 4) hγ4_mem
      _ ≤ ⨆ (S : Set M) (_ : IsCompact S ∧ S ⊆ regSet X), rescaledTopEntropyOnEReal X φ S :=
          le_iSup₂ (f := fun S (_ : IsCompact S ∧ S ⊆ regSet X) ↦
            rescaledTopEntropyOnEReal X φ S) K ⟨hK, hKreg⟩

/-- **Lemma `rasca` (`ℝ`-valued form)**:
`e^*(X) = sup_{K ⊆ M^* compact} (lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log S^*(t, ε, K)).toReal`. -/
theorem rescaledTopEntropy_eq_iSup_sep (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    rescaledTopEntropy X hv =
      ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X),
        (rescaledSepEntropyOnEReal X (flowOfVecField X hv) K).toReal := by
  let φ := flowOfVecField X hv
  have htop := rescaledTopEntropyEReal_lt_top X hv
  have hK_le : ∀ K : Set M, IsCompact K ∧ K ⊆ regSet X →
      rescaledSepEntropyOnEReal X φ K ≤ rescaledTopEntropyEReal X φ := by
    intro K hK
    rw [rescaledTopEntropyEReal_eq_iSup_sep X hv]
    exact le_iSup₂ (f := fun S (_ : IsCompact S ∧ S ⊆ regSet X) ↦
      rescaledSepEntropyOnEReal X φ S) K hK
  have hK_nonneg : ∀ K : Set M, 0 ≤ rescaledSepEntropyOnEReal X φ K := by
    intro K
    rw [rescaledSepEntropyOnEReal_def]
    refine le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one) ?_
    rw [rescaledSepEntropyOnScale_def]
    exact le_limsup_of_frequently_le
      ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun t ht ↦ enatLogRate_nonneg ht)
  have hK_toReal_le : ∀ S : Set M, IsCompact S ∧ S ⊆ regSet X →
      (rescaledSepEntropyOnEReal X φ S).toReal ≤ rescaledTopEntropy X hv := by
    intro S hS
    rw [rescaledTopEntropy_def]
    exact EReal.toReal_le_toReal (hK_le S hS)
      (lt_of_lt_of_le EReal.bot_lt_zero (hK_nonneg S)).ne' htop.ne
  apply le_antisymm
  · rw [← EReal.coe_le_coe_iff, coe_rescaledTopEntropy X hv,
      rescaledTopEntropyEReal_eq_iSup_sep X hv]
    refine iSup₂_le fun K hK ↦ ?_
    have hK_lt_top : rescaledSepEntropyOnEReal X φ K < ⊤ := lt_of_le_of_lt (hK_le K hK) htop
    have hK_coe : ((rescaledSepEntropyOnEReal X φ K).toReal : EReal) =
        rescaledSepEntropyOnEReal X φ K :=
      EReal.coe_toReal hK_lt_top.ne (lt_of_lt_of_le EReal.bot_lt_zero (hK_nonneg K)).ne'
    rw [← hK_coe, EReal.coe_le_coe_iff]
    have hbdd_outer : BddAbove (range fun S : Set M ↦
        ⨆ (_ : IsCompact S ∧ S ⊆ regSet X), (rescaledSepEntropyOnEReal X φ S).toReal) := by
      refine ⟨rescaledTopEntropy X hv, ?_⟩
      rintro _ ⟨S, rfl⟩
      by_cases hS : IsCompact S ∧ S ⊆ regSet X
      · simp only [ciSup_pos hS]
        exact hK_toReal_le S hS
      · simp only [ciSup_neg hS, Real.sSup_empty]
        exact rescaledTopEntropy_nonneg X hv
    have hle := le_ciSup hbdd_outer K
    have hpos_eq : (⨆ (_ : IsCompact K ∧ K ⊆ regSet X),
        (rescaledSepEntropyOnEReal X φ K).toReal) =
        (rescaledSepEntropyOnEReal X φ K).toReal :=
      ciSup_pos hK
    rwa [hpos_eq] at hle
  · refine ciSup_le fun K ↦ ?_
    by_cases hK : IsCompact K ∧ K ⊆ regSet X
    · simp only [ciSup_pos hK]
      exact hK_toReal_le K hK
    · simp only [ciSup_neg hK, Real.sSup_empty]
      exact rescaledTopEntropy_nonneg X hv

/-- **Proposition `naro` (`\eqref{sambada}`)**: for a $C^1$ vector field `X` on a closed Riemannian
manifold `M`, `0 < e^*(X)` if and only if there exist a compact subset `K ⊆ regSet X`, a sequence
`t : ℕ → ℝ` with `t_n → ∞`, and finite subsets `E_n ⊆ K` with uniformly positive rescaled pairwise
separation and positive upper exponential cardinality growth rate. -/
theorem rescaledTopEntropy_pos_iff (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    0 < rescaledTopEntropy X hv ↔
      ∃ (K : Set M), IsCompact K ∧ K ⊆ regSet X ∧
        ∃ (t : ℕ → ℝ) (E_seq : ℕ → Finset M),
          Tendsto t atTop atTop ∧
          (∀ n : ℕ, (E_seq n : Set M) ⊆ K) ∧
          (0 < Filter.limsup (fun n : ℕ ↦ enatLogRate (E_seq n).card (t n)) atTop) ∧
          ∃ ε > 0, ∀ (n : ℕ), ∀ p ∈ E_seq n, ∀ q ∈ E_seq n, p ≠ q →
            ε ≤ rescaledBowenDist X (flowOfVecField X hv) (t n) p q := by
  let φ := flowOfVecField X hv
  obtain ⟨r₁, hr₁, hpack_le⟩ := rescaledSepMaxcardOn_le_rescaledSpanMincardOn_quarter X hv
  constructor
  · intro hpos
    have hpos_ereal : (0 : EReal) < rescaledTopEntropyEReal X φ := by
      rw [← coe_rescaledTopEntropy X hv]
      exact_mod_cast hpos
    rw [rescaledTopEntropyEReal_eq_iSup_sep X hv, lt_iSup_iff] at hpos_ereal
    obtain ⟨K, hpos_K⟩ := hpos_ereal
    rw [lt_iSup_iff] at hpos_K
    obtain ⟨⟨hK, hKreg⟩, hpos_K⟩ := hpos_K
    rw [rescaledSepEntropyOnEReal_def, lt_iSup_iff] at hpos_K
    obtain ⟨ε₀, hpos_ε₀⟩ := hpos_K
    rw [lt_iSup_iff] at hpos_ε₀
    obtain ⟨hε₀, hpos_scale⟩ := hpos_ε₀
    have hε₀_pos : 0 < ε₀ := hε₀
    set ε := min ε₀ (r₁ / 2)
    have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
    have hε_lt_r₁ : ε < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
    have hpos_ε : (0 : EReal) < rescaledSepEntropyOnScale X φ ε K :=
      lt_of_lt_of_le hpos_scale
        (rescaledSepEntropyOnScale_antitoneOn X φ K hε_pos hε₀_pos (min_le_left _ _))
    obtain ⟨c, hc0, hc_lt⟩ := EReal.exists_between_coe_real hpos_ε
    have hc_real : (0 : ℝ) < c := by exact_mod_cast hc0
    set c_half : ℝ := c / 2
    have hc_half_pos : 0 < c_half := half_pos hc_real
    have hc_half_lt : (c_half : EReal) < rescaledSepEntropyOnScale X φ ε K :=
      lt_trans (by exact_mod_cast half_lt_self hc_real) hc_lt
    rw [rescaledSepEntropyOnScale_def] at hc_half_lt
    have hcobdd_t : IsCoboundedUnder (· ≤ ·) atTop
        (fun t : ℝ ↦ enatLogRate (rescaledSepMaxcardOn X φ t ε K) t) :=
      Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le
    have hfreq := Filter.frequently_lt_of_lt_limsup hcobdd_t hc_half_lt
    have hex_seq : ∀ n : ℕ, ∃ t_n : ℝ, (n : ℝ) + 1 ≤ t_n ∧
        (c_half : EReal) < enatLogRate (rescaledSepMaxcardOn X φ t_n ε K) t_n := by
      intro n
      rcases (hfreq.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists with
        ⟨t_n, hlt_n, hge_n⟩
      exact ⟨t_n, hge_n, hlt_n⟩
    choose t ht_ge ht_rate using hex_seq
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by linarith [ht_ge n]
    have ht_tendsto : Tendsto t atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (ht_ge n))
        tendsto_natCast_atTop_atTop
    have hex_E : ∀ n : ℕ, ∃ E_n : Finset M, IsRescaledSepOn X φ (t n) ε K E_n ∧
        (E_n.card : ℕ∞) = rescaledSepMaxcardOn X φ (t n) ε K := by
      intro n
      have hfin_n : rescaledSepMaxcardOn X φ (t n) ε K < ⊤ :=
        (hpack_le (ht_pos n).le hε_pos hε_lt_r₁ hKreg).trans_lt
          (rescaledSpanMincardOn_lt_top hv (t n) (by positivity) hK hKreg)
      exact exists_finset_isRescaledSepOn_card_eq X φ (t n) ε K hfin_n
    choose E_seq hE_sep hE_card using hex_E
    refine ⟨K, hK, hKreg, t, E_seq, ht_tendsto,
      fun n ↦ (isRescaledSepOn_iff.mp (hE_sep n)).1, ?_, ε, hε_pos, ?_⟩
    · have hle_limsup : (c_half : EReal) ≤
          Filter.limsup (fun n : ℕ ↦ enatLogRate (E_seq n).card (t n)) atTop := by
        refine le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ ?_)
        rw [hE_card n]
        exact (ht_rate n).le
      exact lt_of_lt_of_le (by exact_mod_cast hc_half_pos) hle_limsup
    · intro n p hp q hq hpq
      exact (((isRescaledSepOn_iff_pairwise hε_pos).mp (hE_sep n)).2 hp hq hpq)
  · rintro ⟨K, hK, hKreg, t, E_seq, ht_tendsto, hE_sub, hlimsup_pos, ε, hε_pos, hsep⟩
    have hE_isSep : ∀ n : ℕ, IsRescaledSepOn X φ (t n) ε K (E_seq n) := fun n ↦
      (isRescaledSepOn_iff_pairwise hε_pos).mpr ⟨hE_sub n, fun p hp q hq hpq ↦ hsep n p hp q hq hpq⟩
    have hcard_le_S : ∀ n : ℕ, ((E_seq n).card : ℕ∞) ≤ rescaledSepMaxcardOn X φ (t n) ε K :=
      fun n ↦ card_le_rescaledSepMaxcardOn (hE_isSep n)
    have hpos_scale : 0 < rescaledSepEntropyOnScale X φ ε K := by
      obtain ⟨c, hc0, hc_lt⟩ := EReal.exists_between_coe_real hlimsup_pos
      have hcobdd_n : IsCoboundedUnder (· ≤ ·) atTop
          (fun n : ℕ ↦ enatLogRate (E_seq n).card (t n)) :=
        Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le
      have hfreq_n := Filter.frequently_lt_of_lt_limsup hcobdd_n hc_lt
      have hfreq_pos := hfreq_n.and_eventually (ht_tendsto.eventually_gt_atTop 0)
      have hfreq_t : ∃ᶠ s : ℝ in atTop,
          (c : EReal) ≤ enatLogRate (rescaledSepMaxcardOn X φ s ε K) s := by
        rw [Filter.frequently_atTop] at hfreq_pos ⊢
        intro R
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht_tendsto.eventually_ge_atTop R)
        obtain ⟨n, hn_ge, hrate_n, htn_pos⟩ := hfreq_pos N
        refine ⟨t n, hN n hn_ge, hrate_n.le.trans ?_⟩
        exact enatLogRate_mono_left htn_pos (hcard_le_S n)
      rw [rescaledSepEntropyOnScale_def]
      exact lt_of_lt_of_le hc0 (le_limsup_of_frequently_le hfreq_t)
    have hpos_ereal : (0 : EReal) < rescaledTopEntropyEReal X φ := by
      calc (0 : EReal) < rescaledSepEntropyOnScale X φ ε K := hpos_scale
        _ ≤ rescaledSepEntropyOnEReal X φ K := by
            rw [rescaledSepEntropyOnEReal_def]
            exact le_iSup₂ (f := fun δ (_ : δ ∈ Ioi (0 : ℝ)) ↦
              rescaledSepEntropyOnScale X φ δ K) ε (mem_Ioi.mpr hε_pos)
        _ ≤ rescaledTopEntropyEReal X φ := by
            rw [rescaledTopEntropyEReal_eq_iSup_sep X hv]
            exact le_iSup₂ (f := fun S (_ : IsCompact S ∧ S ⊆ regSet X) ↦
              rescaledSepEntropyOnEReal X φ S) K ⟨hK, hKreg⟩
    rw [← EReal.coe_lt_coe_iff, EReal.coe_zero, coe_rescaledTopEntropy X hv]
    exact hpos_ereal

end RescaledTopologicalEntropyProps

end

end Papers.arxiv_2506_02383
