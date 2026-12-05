module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Maronikolakis, "Simultaneous
   Approximation by Finite Blaschke Products and Bounded Universal Functions", arXiv:2511.06543,
   https://arxiv.org/abs/2511.06543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06543.DiscSimultaneousApprox

import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.Lemmas

/-!
# Universal Radial Approximation by Functions in $\mathcal{B}$ and Infinite Blaschke Products

This module establishes the topological genericity and constructive Blaschke existence results for
universal radial approximation on arclength-zero compact subsets $K \subseteq S^1$ from Section 3
of Konstantinos Maronikolakis, *Simultaneous Approximation by Finite Blaschke Products and Bounded
Universal Functions* (`Blaschke.tex`).

Specifically, for every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff (arclength)
measure $0$ and every sequence $\rho : \mathbb{N} \to (0, 1)$ converging to $1$:
1. Both the prescribed-sequence universal class $\mathcal{U}_K(\rho)$
   (`universalRadialSeqClass K ρ`) and the unrestricted universal class $\mathcal{U}_K$
   (`universalRadialClass K`) form dense $G_\delta$ subsets of $\mathcal{B}$
   (`unitBallHInfty`) equipped with the locally uniform topology.
2. There exists an infinite Blaschke product (`IsInfiniteBlaschkeProduct`) belonging to
   $\mathcal{U}_K(\rho)$, and consequently one belonging to $\mathcal{U}_K$, obtained via an
   inductive product of finite Blaschke products constructed from simultaneous radial-dilate and
   compact-disc approximation (`exists_finiteBlaschke_simul_approx_disc`).
3. As a concrete singleton instance, there exists an infinite Blaschke product belonging to
   $\mathcal{U}_{\{1\}}$.

## Main declarations

- `Papers.arxiv_2511_06543.isGDelta_dense_universalRadialSeqClass`: $\mathcal{U}_K(\rho)$ is a
  dense $G_\delta$ subset of $\mathcal{B}$ for compact $K \subseteq S^1$ with $\mu_H^1(K) = 0$ and
  $\rho_n \in (0, 1)$, $\rho_n \to 1$.
- `Papers.arxiv_2511_06543.isGDelta_dense_universalRadialClass`: $\mathcal{U}_K$ is a dense
  $G_\delta$ subset of $\mathcal{B}$ for compact $K \subseteq S^1$ with $\mu_H^1(K) = 0$.
- `Papers.arxiv_2511_06543.exists_infiniteBlaschkeProduct_mem_universalRadialSeqClass`: existence
  of an infinite Blaschke product in $\mathcal{U}_K(\rho)$ for compact $K \subseteq S^1$ with
  $\mu_H^1(K) = 0$ and $\rho_n \in (0, 1)$, $\rho_n \to 1$.
- `Papers.arxiv_2511_06543.exists_infiniteBlaschkeProduct_mem_universalRadialClass`: existence of
  an infinite Blaschke product in $\mathcal{U}_K$ for compact $K \subseteq S^1$ with
  $\mu_H^1(K) = 0$.
- `Papers.arxiv_2511_06543.exists_infiniteBlaschkeProduct_mem_universalRadialClass_singleton_one`:
  existence of an infinite Blaschke product in $\mathcal{U}_{\{1\}}$.

## Source correspondence

- `Blaschke.tex`:
  - Section 3, singleton universal Blaschke product (`lines 386–391`):
    `exists_infiniteBlaschkeProduct_mem_universalRadialClass_singleton_one`.
  - `\label{univ_main}` part (a) and $\mathcal{U}_K(\rho)$ strengthening (`lines 397–416`,
    `468–474`): `isGDelta_dense_universalRadialSeqClass`,
    `isGDelta_dense_universalRadialClass`.
  - `\label{univ_main}` part (b) and $\mathcal{U}_K(\rho)$ strengthening (`lines 397–405`,
    `417–462`, `468–474`):
    `exists_infiniteBlaschkeProduct_mem_universalRadialSeqClass`,
    `exists_infiniteBlaschkeProduct_mem_universalRadialClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Generic universal radial approximation in $\mathcal{B}$ -/

section BaireUniversalRadial

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma one_sub_inv_add_two_mem_Ioo (n : ℕ) :
    (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two
  refine ⟨?_, sub_lt_self 1 (div_pos zero_lt_one hden)⟩
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private lemma closedBall_one_sub_inv_add_two_subset_ball (n : ℕ) :
    closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff]
  exact hz.trans_lt (one_sub_inv_add_two_mem_Ioo n).2

private lemma mul_mem_ball_of_mem_sphere {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
    mem_sphere_zero_iff_norm.mp hz, mul_one]
  exact hr.2

private noncomputable def radialDilateContinuousMap {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : C(C(ball (0 : ℂ) 1, ℂ), C(K, ℂ)) :=
  ContinuousMap.compRightContinuousMap ℂ
    ⟨fun z : K ↦ ⟨(r : ℂ) * z.1, mul_mem_ball_of_mem_sphere hr (hK_sub z.2)⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

private lemma radialDilateContinuousMap_apply {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (f : C(ball (0 : ℂ) 1, ℂ)) (z : K) :
    radialDilateContinuousMap hK_sub hr f z = discExtendZero f ((r : ℂ) * z.1) := by
  change f ⟨(r : ℂ) * z.1, mul_mem_ball_of_mem_sphere hr (hK_sub z.2)⟩ = _
  exact (discExtendZero_of_mem f (mul_mem_ball_of_mem_sphere hr (hK_sub z.2))).symm

private lemma isOpen_radialApproxSet {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (φ : C(K, ℂ)) {ε r : ℝ} (hε : 0 < ε) (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsOpen {f : ↥unitBallHInfty | ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - φ z‖ < ε} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let evalMap : ↥unitBallHInfty → C(K, ℂ) :=
    fun f ↦ radialDilateContinuousMap hK_sub hr f.1
  have hcont : Continuous evalMap :=
    (radialDilateContinuousMap hK_sub hr).continuous.comp continuous_subtype_val
  have heq : {f : ↥unitBallHInfty | ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - φ z‖ < ε} =
      evalMap ⁻¹' Metric.ball φ ε := by
    ext f
    rw [Set.mem_ofPred_eq, mem_preimage, Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
    exact forall_congr' fun z ↦ by
      rw [dist_eq_norm, radialDilateContinuousMap_apply]
  exact heq ▸ Metric.isOpen_ball.preimage hcont

private lemma tendsto_unitBallHInfty_of_closedBall_approx {g : ↥unitBallHInfty}
    {F : ℕ → ↥unitBallHInfty}
    (happrox : ∀ p : ℕ, ∀ z : closedBall (0 : ℂ) (1 - 1 / ((p : ℝ) + 2)),
      ‖(F p).1 ⟨z.1, closedBall_one_sub_inv_add_two_subset_ball p z.2⟩ -
        g.1 ⟨z.1, closedBall_one_sub_inv_add_two_subset_ball p z.2⟩‖ < 1 / ((p : ℝ) + 1)) :
    Tendsto F atTop (𝓝 g) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro L hL_comp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR_lt1, hL_sub⟩ : ∃ R < (1 : ℝ), ∀ w ∈ L, ‖w.1‖ ≤ R := by
    rcases L.eq_empty_or_nonempty with rfl | hL_ne
    · exact ⟨0, zero_lt_one, fun w hw ↦ False.elim hw⟩
    · obtain ⟨w₀, hw₀, hmax⟩ :=
        hL_comp.exists_isMaxOn hL_ne (continuous_norm.comp continuous_subtype_val).continuousOn
      exact ⟨‖w₀.1‖, mem_ball_zero_iff.mp w₀.2, fun w hw ↦ hmax hw⟩
  have h1 : Tendsto (fun p : ℕ ↦ 1 / ((p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_one_sub_inv_add_two.eventually (lt_mem_nhds hR_lt1),
    h1.eventually (gt_mem_nhds hε)] with p hpR hpε w hwL
  have hw_cb : w.1 ∈ closedBall (0 : ℂ) (1 - 1 / ((p : ℝ) + 2)) :=
    mem_closedBall_zero_iff.mpr ((hL_sub w hwL).trans hpR.le)
  have hlt := happrox p ⟨w.1, hw_cb⟩
  have hw_eq : (⟨w.1, closedBall_one_sub_inv_add_two_subset_ball p hw_cb⟩ : ball (0 : ℂ) 1) = w :=
    Subtype.ext rfl
  rw [hw_eq] at hlt
  rw [dist_comm, dist_eq_norm]
  exact hlt.trans hpε

private lemma dense_radialApproxSet_of_forall_gt {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) {φ : C(K, ℂ)}
    (hφ : φ ∈ unitBallContinuousOn K) {ε : ℝ} (hε : 0 < ε) {S : Set ℝ}
    (hS_sub : S ⊆ Ioo (0 : ℝ) 1) (hS_gt : ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∃ r ∈ S, r₀ < r) :
    Dense (⋃ r ∈ S,
      {f : ↥unitBallHInfty | ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - φ z‖ < ε}) := by
  intro g
  rw [mem_closure_iff_seq_limit]
  have hex : ∀ p : ℕ, ∃ fp : ↥unitBallHInfty,
      fp ∈ (⋃ r ∈ S, {f : ↥unitBallHInfty |
        ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - φ z‖ < ε}) ∧
      ∀ z : closedBall (0 : ℂ) (1 - 1 / ((p : ℝ) + 2)),
        ‖fp.1 ⟨z.1, closedBall_one_sub_inv_add_two_subset_ball p z.2⟩ -
          g.1 ⟨z.1, closedBall_one_sub_inv_add_two_subset_ball p z.2⟩‖ < 1 / ((p : ℝ) + 1) := by
    intro p
    have hp_pos : (0 : ℝ) < 1 / ((p : ℝ) + 1) :=
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) zero_lt_one)
    obtain ⟨r₀, hr₀_mem, hsim⟩ := exists_finiteBlaschke_simul_approx_disc hK_sub hK_comp hK_null
      (closedBall_one_sub_inv_add_two_subset_ball p) (isCompact_closedBall _ _) hφ g.2
      (lt_min hε hp_pos)
    obtain ⟨r, hrS, hr₀_lt⟩ := hS_gt r₀ hr₀_mem
    have hr_Ioo : r ∈ Ioo r₀ 1 := ⟨hr₀_lt, (hS_sub hrS).2⟩
    obtain ⟨B, hB, hBK, hBL⟩ := hsim r hr_Ioo
    let fp : ↥unitBallHInfty :=
      ⟨finiteBlaschkeToContinuousMap B hB, finiteBlaschkeToContinuousMap_mem_unitBallHInfty B hB⟩
    refine ⟨fp, mem_iUnion₂.mpr ⟨r, hrS, fun z ↦ ?_⟩, fun z ↦ (hBL z).trans_le (min_le_right _ _)⟩
    rw [discExtendZero_of_mem fp.1 (mul_mem_ball_of_mem_sphere (hS_sub hrS) (hK_sub z.2)),
      finiteBlaschkeToContinuousMap_apply]
    exact (hBK z).trans_le (min_le_left _ _)
  choose F hF_mem hF_approx using hex
  exact ⟨F, hF_mem, tendsto_unitBallHInfty_of_closedBall_approx hF_approx⟩

/-- **Genericity of prescribed-sequence universal radial approximation**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$ and every sequence
$\rho : \mathbb{N} \to (0, 1)$ converging to $1$, the class $\mathcal{U}_K(\rho)$
(`Complex.universalRadialSeqClass K ρ`) is a dense $G_\delta$ subset of $\mathcal{B}$
(`Complex.unitBallHInfty`) with respect to the locally uniform topology. -/
theorem isGDelta_dense_universalRadialSeqClass {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1)) :
    IsGδ {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} ∧
      Dense {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have huniv : {f : ↥unitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass ∅ ρ} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true, mem_universalRadialSeqClass_iff]
      refine ⟨f.2, fun φ _ ↦ ⟨id, strictMono_id, ?_⟩⟩
      rw [Metric.tendstoUniformly_iff]
      exact fun ε _ ↦ Eventually.of_forall fun _ z ↦ False.elim z.2
    rw [huniv]
    exact ⟨IsGδ.univ, dense_univ⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : SeparableSpace ↥(unitBallContinuousOn K) := separableSpace_unitBallContinuousOn hK_comp
  have : Nonempty ↥(unitBallContinuousOn K) := ⟨⟨0, fun _ ↦ by simp⟩⟩
  obtain ⟨φ_seq, hφ_dense⟩ := TopologicalSpace.exists_dense_seq ↥(unitBallContinuousOn K)
  let U : ℕ → ℕ → ℝ → Set ↥unitBallHInfty := fun m n r ↦
    {f | ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - (φ_seq m).1 z‖ < 1 / ((n : ℝ) + 1)}
  let V : ℕ × ℕ × ℕ → Set ↥unitBallHInfty := fun ⟨k, m, n⟩ ↦ ⋃ j ∈ Ici k, U m n (ρ j)
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hV_open : ∀ p : ℕ × ℕ × ℕ, IsOpen (V p) := fun ⟨k, m, n⟩ ↦
    isOpen_biUnion fun j _ ↦
      isOpen_radialApproxSet hK_sub hK_comp (φ_seq m).1 (hε_pos n) (hρ_mem j)
  have hV_dense : ∀ p : ℕ × ℕ × ℕ, Dense (V p) := fun ⟨k, m, n⟩ ↦ by
    have hV_eq : V ⟨k, m, n⟩ = ⋃ r ∈ (ρ '' Ici k), U m n r := by
      ext f; simp [V, mem_iUnion]
    rw [hV_eq]
    refine dense_radialApproxSet_of_forall_gt hK_sub hK_comp hK_null (φ_seq m).2 (hε_pos n) ?_ ?_
    · rintro _ ⟨j, _, rfl⟩; exact hρ_mem j
    · intro r₀ hr₀
      obtain ⟨N, hN⟩ := (hρ_lim.eventually (lt_mem_nhds hr₀.2)).exists_forall_of_atTop
      exact ⟨ρ (max k N), ⟨max k N, le_max_left k N, rfl⟩, hN (max k N) (le_max_right k N)⟩
  have heq : {f : ↥unitBallHInfty |
      (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} = ⋂ p : ℕ × ℕ × ℕ, V p := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_universalRadialSeqClass_iff_forall_eps, f.2, true_and,
      mem_iInter, Prod.forall, V, mem_iUnion, mem_Ici, exists_prop, U]
    constructor
    · intro hf k m n
      obtain ⟨lam, hlam, hlim⟩ := hf (φ_seq m).1 (φ_seq m).2
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim _ (hε_pos n))
      exact ⟨lam (max k N), (le_max_left k N).trans (hlam.id_le _), hN (max k N) (le_max_right k N)⟩
    · intro hf φ hφ
      have hex_m : ∀ q : ℕ, ∃ m : ℕ,
          ∀ z : K, ‖(φ_seq m).1 z - φ z‖ < 1 / (2 * ((q : ℝ) + 1)) := fun q ↦ by
        have hq_pos : (0 : ℝ) < 1 / (2 * ((q : ℝ) + 1)) := by positivity
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hφ_dense.closure_range ▸ mem_univ
          (⟨φ, hφ⟩ : ↥(unitBallContinuousOn K))) _ hq_pos
        rw [dist_comm, Subtype.dist_eq, ContinuousMap.dist_lt_iff hq_pos] at hm
        exact ⟨m, fun z ↦ by simpa only [dist_eq_norm] using hm z⟩
      choose m_of hm_approx using hex_m
      have hex_j : ∀ (q k : ℕ), ∃ j ≥ k, ∀ z : K,
          ‖discExtendZero f.1 ((ρ j : ℂ) * z.1) - φ z‖ < 1 / ((q : ℝ) + 1) := fun q k ↦ by
        obtain ⟨j, hjk, hj⟩ := hf k (m_of q) (2 * q + 1)
        refine ⟨j, hjk, fun z ↦ ?_⟩
        have h1 : ‖discExtendZero f.1 ((ρ j : ℂ) * z.1) - (φ_seq (m_of q)).1 z‖ <
            1 / (2 * ((q : ℝ) + 1)) := by
          convert hj z using 2; push_cast; ring
        calc ‖discExtendZero f.1 ((ρ j : ℂ) * z.1) - φ z‖
            ≤ ‖discExtendZero f.1 ((ρ j : ℂ) * z.1) - (φ_seq (m_of q)).1 z‖ +
                ‖(φ_seq (m_of q)).1 z - φ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 1 / (2 * ((q : ℝ) + 1)) + 1 / (2 * ((q : ℝ) + 1)) :=
                add_lt_add h1 (hm_approx q z)
          _ = 1 / ((q : ℝ) + 1) := by field_simp; ring
      choose j_next hj_ge hj_approx using hex_j
      let lam : ℕ → ℕ := fun q ↦ Nat.rec (j_next 0 0) (fun q prev ↦ j_next (q + 1) (prev + 1)) q
      have hlam_mono : StrictMono lam := strictMono_nat_of_lt_succ fun q ↦
        Nat.lt_of_succ_le (hj_ge (q + 1) (lam q + 1))
      have hlam_approx : ∀ q : ℕ, ∀ z : K,
          ‖discExtendZero f.1 ((ρ (lam q) : ℂ) * z.1) - φ z‖ < 1 / ((q : ℝ) + 1) := by
        intro q
        cases q with
        | zero => exact hj_approx 0 0
        | succ q => exact hj_approx (q + 1) (lam q + 1)
      refine ⟨lam, hlam_mono, fun ε hε ↦ ?_⟩
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
        with q hq z
      exact (hlam_approx q z).trans hq
  rw [heq]
  exact ⟨IsGδ.iInter_of_isOpen hV_open, dense_iInter_of_isOpen hV_open hV_dense⟩

/-- **Genericity of universal radial approximation in $\mathcal{B}$**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$, the universal radial class
$\mathcal{U}_K$ (`Complex.universalRadialClass K`) is a dense $G_\delta$ subset of $\mathcal{B}$
(`Complex.unitBallHInfty`) with respect to the locally uniform topology. -/
theorem isGDelta_dense_universalRadialClass {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) :
    IsGδ {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} ∧
      Dense {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have huniv : {f : ↥unitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass ∅} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true, mem_universalRadialClass_iff]
      refine ⟨f.2, fun φ _ ↦ ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), one_sub_inv_add_two_mem_Ioo,
        tendsto_one_sub_inv_add_two, ?_⟩⟩
      rw [Metric.tendstoUniformly_iff]
      exact fun ε _ ↦ Eventually.of_forall fun _ z ↦ False.elim z.2
    rw [huniv]
    exact ⟨IsGδ.univ, dense_univ⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : SeparableSpace ↥(unitBallContinuousOn K) := separableSpace_unitBallContinuousOn hK_comp
  have : Nonempty ↥(unitBallContinuousOn K) := ⟨⟨0, fun _ ↦ by simp⟩⟩
  obtain ⟨φ_seq, hφ_dense⟩ := TopologicalSpace.exists_dense_seq ↥(unitBallContinuousOn K)
  let U : ℕ → ℕ → ℝ → Set ↥unitBallHInfty := fun m n r ↦
    {f | ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - (φ_seq m).1 z‖ < 1 / ((n : ℝ) + 1)}
  let V : ℕ × ℕ × ℕ → Set ↥unitBallHInfty := fun ⟨k, m, n⟩ ↦
    ⋃ r ∈ Ioo (1 - 1 / ((k : ℝ) + 2)) 1, U m n r
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hIoo_sub : ∀ k : ℕ, Ioo (1 - 1 / ((k : ℝ) + 2)) 1 ⊆ Ioo (0 : ℝ) 1 := fun k r hr ↦
    ⟨(one_sub_inv_add_two_mem_Ioo k).1.trans hr.1, hr.2⟩
  have hV_open : ∀ p : ℕ × ℕ × ℕ, IsOpen (V p) := fun ⟨k, m, n⟩ ↦
    isOpen_biUnion fun r hr ↦
      isOpen_radialApproxSet hK_sub hK_comp (φ_seq m).1 (hε_pos n) (hIoo_sub k hr)
  have hV_dense : ∀ p : ℕ × ℕ × ℕ, Dense (V p) := fun ⟨k, m, n⟩ ↦
    dense_radialApproxSet_of_forall_gt hK_sub hK_comp hK_null (φ_seq m).2 (hε_pos n) (hIoo_sub k)
      fun r₀ hr₀ ↦ by
        let t : ℝ := max r₀ (1 - 1 / ((k : ℝ) + 2))
        have ht_lt1 : t < 1 := max_lt hr₀.2 (one_sub_inv_add_two_mem_Ioo k).2
        refine ⟨(t + 1) / 2, ⟨?_, by linarith⟩, ?_⟩
        · have : 1 - 1 / ((k : ℝ) + 2) ≤ t := le_max_right _ _
          linarith
        · have : r₀ ≤ t := le_max_left _ _
          linarith
  have heq : {f : ↥unitBallHInfty |
      (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} = ⋂ p : ℕ × ℕ × ℕ, V p := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_universalRadialClass_iff_forall_eps, f.2, true_and,
      mem_iInter, Prod.forall, V, mem_iUnion, exists_prop, U]
    constructor
    · intro hf k m n
      obtain ⟨r, hr_mem, hr_lim, hlim⟩ := hf (φ_seq m).1 (φ_seq m).2
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((hr_lim.eventually (lt_mem_nhds (one_sub_inv_add_two_mem_Ioo k).2)).and
          (hlim _ (hε_pos n)))
      exact ⟨r N, ⟨(hN N le_rfl).1, (hr_mem N).2⟩, (hN N le_rfl).2⟩
    · intro hf φ hφ
      have hex_m : ∀ q : ℕ, ∃ m : ℕ,
          ∀ z : K, ‖(φ_seq m).1 z - φ z‖ < 1 / (2 * ((q : ℝ) + 1)) := fun q ↦ by
        have hq_pos : (0 : ℝ) < 1 / (2 * ((q : ℝ) + 1)) := by positivity
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hφ_dense.closure_range ▸ mem_univ
          (⟨φ, hφ⟩ : ↥(unitBallContinuousOn K))) _ hq_pos
        rw [dist_comm, Subtype.dist_eq, ContinuousMap.dist_lt_iff hq_pos] at hm
        exact ⟨m, fun z ↦ by simpa only [dist_eq_norm] using hm z⟩
      choose m_of hm_approx using hex_m
      have hex_r : ∀ q : ℕ, ∃ r ∈ Ioo (1 - 1 / ((q : ℝ) + 2)) 1, ∀ z : K,
          ‖discExtendZero f.1 ((r : ℂ) * z.1) - φ z‖ < 1 / ((q : ℝ) + 1) := fun q ↦ by
        obtain ⟨r, hr, hr_approx⟩ := hf q (m_of q) (2 * q + 1)
        refine ⟨r, hr, fun z ↦ ?_⟩
        have h1 : ‖discExtendZero f.1 ((r : ℂ) * z.1) - (φ_seq (m_of q)).1 z‖ <
            1 / (2 * ((q : ℝ) + 1)) := by
          convert hr_approx z using 2; push_cast; ring
        calc ‖discExtendZero f.1 ((r : ℂ) * z.1) - φ z‖
            ≤ ‖discExtendZero f.1 ((r : ℂ) * z.1) - (φ_seq (m_of q)).1 z‖ +
                ‖(φ_seq (m_of q)).1 z - φ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 1 / (2 * ((q : ℝ) + 1)) + 1 / (2 * ((q : ℝ) + 1)) :=
                add_lt_add h1 (hm_approx q z)
          _ = 1 / ((q : ℝ) + 1) := by field_simp; ring
      choose r hr_mem hr_approx using hex_r
      have hr_lim : Tendsto r atTop (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_one_sub_inv_add_two tendsto_const_nhds
          (fun q ↦ (hr_mem q).1.le) (fun q ↦ (hr_mem q).2.le)
      refine ⟨r, fun q ↦ hIoo_sub q (hr_mem q), hr_lim, fun ε hε ↦ ?_⟩
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
        with q hq z
      exact (hr_approx q z).trans hq
  rw [heq]
  exact ⟨IsGδ.iInter_of_isOpen hV_open, dense_iInter_of_isOpen hV_open hV_dense⟩

end BaireUniversalRadial

/-! ### 2. Infinite Blaschke products from convergent products of finite Blaschke products -/

section InfiniteBlaschkeFromFiniteProd

private lemma norm_prod_Ico_sub_one_le {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) {m N : ℕ} (h : m ≤ N) :
    ‖(∏ k ∈ Finset.Ico m N, a k) - 1‖ ≤ ∑ k ∈ Finset.Ico m N, ‖a k - 1‖ := by
  induction N with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ N ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hmN : m ≤ N := Nat.lt_succ_iff.mp hlt
      rw [Finset.prod_Ico_succ_top hmN, Finset.sum_Ico_succ_top hmN]
      let P : ℂ := ∏ k ∈ Finset.Ico m N, a k
      have hsplit : P * a N - 1 = (P - 1) * a N + (a N - 1) := by ring
      have h1 : ‖P - 1‖ * ‖a N‖ ≤ ‖P - 1‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (ha N)
      have h2 : ‖P - 1‖ ≤ ∑ k ∈ Finset.Ico m N, ‖a k - 1‖ := ih hmN
      calc ‖P * a N - 1‖
          = ‖(P - 1) * a N + (a N - 1)‖ := by rw [hsplit]
        _ ≤ ‖(P - 1) * a N‖ + ‖a N - 1‖ := norm_add_le _ _
        _ = ‖P - 1‖ * ‖a N‖ + ‖a N - 1‖ := by rw [norm_mul]
        _ ≤ (∑ k ∈ Finset.Ico m N, ‖a k - 1‖) + ‖a N - 1‖ := by linarith

private lemma sum_one_sub_norm_le_two_mul_of_blaschkeProduct_apply_zero {u : Circle}
    {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A)
    (hlt : ‖blaschkeProduct u A 0 - 1‖ < 1 / 2) :
    (A.map (fun a ↦ 1 - ‖a‖)).sum ≤ 2 * ‖blaschkeProduct u A 0 - 1‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) (blaschkeProduct u A 0)
  rw [norm_one, norm_sub_rev] at htri
  have hnorm_gt : 1 / 2 < ‖blaschkeProduct u A 0‖ := by linarith
  have ha_pos : ∀ a ∈ A, 0 < ‖a‖ := by
    intro a ha
    by_contra hle
    have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg a))
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [ha0, blaschkeProduct_cons, blaschkeFactor_apply_zero, neg_zero, zero_mul, norm_zero]
      at hnorm_gt
    linarith
  have hnorm_pos_of_pos : ∀ s : Multiset ℂ, (∀ a ∈ s, 0 < ‖a‖) →
      0 < ‖blaschkeProduct u s 0‖ := by
    intro s hs_pos
    induction s using Multiset.induction_on with
    | empty => simp [blaschkeProduct_zero, Circle.norm_coe]
    | cons b r ihr =>
      rw [blaschkeProduct_cons, norm_mul, blaschkeFactor_apply_zero, norm_neg]
      exact mul_pos (hs_pos b (Multiset.mem_cons_self b r))
        (ihr fun c hc ↦ hs_pos c (Multiset.mem_cons_of_mem hc))
  have hlog_sum : (A.map (fun a ↦ 1 - ‖a‖)).sum ≤ -Real.log ‖blaschkeProduct u A 0‖ := by
    have hrec : ∀ s : Multiset ℂ, (∀ a ∈ s, 0 < ‖a‖) →
        (s.map (fun a ↦ 1 - ‖a‖)).sum ≤ -Real.log ‖blaschkeProduct u s 0‖ := by
      intro s hs_pos
      induction s using Multiset.induction_on with
      | empty => simp [blaschkeProduct_zero, Circle.norm_coe]
      | cons a t ih =>
        have ha_p : 0 < ‖a‖ := hs_pos a (Multiset.mem_cons_self a t)
        have ht_p : ∀ b ∈ t, 0 < ‖b‖ := fun b hb ↦ hs_pos b (Multiset.mem_cons_of_mem hb)
        have ht_norm_pos : 0 < ‖blaschkeProduct u t 0‖ := hnorm_pos_of_pos t ht_p
        rw [Multiset.map_cons, Multiset.sum_cons, blaschkeProduct_cons, norm_mul,
          blaschkeFactor_apply_zero, norm_neg, Real.log_mul ha_p.ne' ht_norm_pos.ne']
        have h1 : 1 - ‖a‖ ≤ -Real.log ‖a‖ := by
          linarith [Real.log_le_sub_one_of_pos ha_p]
        linarith [ih ht_p]
    exact hrec A ha_pos
  have hinv_pos : 0 < ‖blaschkeProduct u A 0‖⁻¹ := inv_pos.mpr (by linarith)
  have hlog_inv : -Real.log ‖blaschkeProduct u A 0‖ ≤ ‖blaschkeProduct u A 0‖⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos hinv_pos
  have hinv_sub : ‖blaschkeProduct u A 0‖⁻¹ - 1 ≤ 2 * (1 - ‖blaschkeProduct u A 0‖) := by
    have hb_pos : 0 < ‖blaschkeProduct u A 0‖ := by linarith
    have hb_le1 : ‖blaschkeProduct u A 0‖ ≤ 1 :=
      norm_blaschkeProduct_le_one u hA (mem_ball_self zero_lt_one)
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hb_pos]
    nlinarith
  linarith

private noncomputable def invFactorPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(a / (‖a‖ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (by
      have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      rw [norm_neg, norm_div, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩

private lemma blaschkeFactor_eq_invFactorPhase_mul_normalized (a w : ℂ) :
    blaschkeFactor a w = (invFactorPhase a : ℂ) * normalizedBlaschkeFactor a w := by
  by_cases ha0 : a = 0
  · simp [blaschkeFactor_def, normalizedBlaschkeFactor_def, invFactorPhase, ha0]
  · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hapos.ne'
    simp only [blaschkeFactor_def, normalizedBlaschkeFactor_def, invFactorPhase, ha0,
      ↓reduceDIte, ↓reduceIte]
    have hmul : (-(a / (‖a‖ : ℂ))) * (starRingEnd ℂ a / (‖a‖ : ℂ)) = -1 := by
      rw [neg_mul, div_mul_div_comm, mul_comm a, Complex.conj_mul', sq,
        div_self (mul_ne_zero hnorm_ne hnorm_ne)]
    calc (w - a) / (1 - starRingEnd ℂ a * w)
        = (-1) * ((a - w) / (1 - starRingEnd ℂ a * w)) := by ring
      _ = (-(a / (‖a‖ : ℂ)) * (starRingEnd ℂ a / (‖a‖ : ℂ))) *
            ((a - w) / (1 - starRingEnd ℂ a * w)) := by rw [← hmul]
      _ = -(a / (‖a‖ : ℂ)) *
            (starRingEnd ℂ a / (‖a‖ : ℂ) * ((a - w) / (1 - starRingEnd ℂ a * w))) := by ring

private lemma normalizedBlaschkeFactor_apply_zero_of_ne_zero {a : ℂ} (ha0 : a ≠ 0) :
    normalizedBlaschkeFactor a 0 = (‖a‖ : ℂ) := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hapos.ne'
  rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
    sub_zero, mul_zero, sub_zero, div_one, div_mul_eq_mul_div, Complex.conj_mul', sq,
    mul_div_cancel_right₀ _ hnorm_ne]

private lemma list_sum_fin_getElem {α : Type*} [AddCommMonoid α] (L : List α) :
    ∑ i : Fin L.length, L[i.1]'i.2 = L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    refine (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) ↦ (x :: xs)[i.1]'i.2)).trans ?_
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

private lemma list_prod_fin_getElem {α : Type*} [CommMonoid α] (L : List α) :
    ∏ i : Fin L.length, L[i.1]'i.2 = L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    refine (Fin.prod_univ_succ (fun i : Fin (xs.length + 1) ↦ (x :: xs)[i.1]'i.2)).trans ?_
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

private lemma blockIndex_spec {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) :
    StrictMono (fun k ↦ ∑ i ∈ Finset.range k, d i) ∧
      ∀ n : ℕ, ∃ k : ℕ,
        (∑ i ∈ Finset.range k, d i) ≤ n ∧ n < ∑ i ∈ Finset.range (k + 1), d i := by
  set N : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, d i
  have hmono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by
    change ∑ i ∈ Finset.range k, d i < ∑ i ∈ Finset.range (k + 1), d i
    rw [Finset.sum_range_succ]
    exact Nat.lt_add_of_pos_right (hd k)
  refine ⟨hmono, fun n ↦ ?_⟩
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    change 0 < ∑ i ∈ Finset.range 1, d i
    simpa using hd 0
  | succ n ih =>
    obtain ⟨k, hle, hlt⟩ := ih
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
    · refine ⟨k + 1, heq.symm.le, ?_⟩
      have heq' : n + 1 = N (k + 1) := heq
      change n + 1 < N (k + 1 + 1)
      rw [heq']
      exact hmono (Nat.lt_succ_self (k + 1))
    · exact ⟨k, Nat.le_succ_of_le hle, hlt'⟩

private lemma multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq {z : ℕ → ℂ}
    (hz : IsBlaschkeSeq z) (w : ball (0 : ℂ) 1) :
    Multipliable (fun j : ℕ ↦ normalizedBlaschkeFactor (z j) w.1) := by
  have hsum : Summable (fun j : ℕ ↦ ‖normalizedBlaschkeFactor (z j) w.1 - 1‖) := by
    have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    refine (hz.2.mul_left ((1 + ‖w.1‖) / (1 - ‖w.1‖))).of_norm_bounded_eventually ?_
    filter_upwards [hz.2.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    have hj0 : z j ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hj; linarith
    have hj_lt : ‖z j‖ < 1 := mem_ball_zero_iff.mp (hz.1 j)
    have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw_lt.le hj_lt
    have hden_ge : 1 - ‖w.1‖ ≤ ‖1 - starRingEnd ℂ (z j) * w.1‖ := by
      have htri := norm_sub_le (1 - starRingEnd ℂ (z j) * w.1) (-(starRingEnd ℂ (z j) * w.1))
      rw [show (1 - starRingEnd ℂ (z j) * w.1) - (-(starRingEnd ℂ (z j) * w.1)) = 1 by ring,
        norm_one, norm_neg, norm_mul, norm_conj] at htri
      linarith [mul_le_mul hj_lt.le le_rfl (norm_nonneg w.1) zero_le_one]
    have hj_pos : 0 < ‖z j‖ := norm_pos_iff.mpr hj0
    have hunit : ‖starRingEnd ℂ (z j) / (‖z j‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hj_pos.le, div_self hj_pos.ne']
    have hnum_le : ‖1 + (starRingEnd ℂ (z j) / (‖z j‖ : ℂ)) * w.1‖ ≤ 1 + ‖w.1‖ :=
      (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul])
    have hj_nn : 0 ≤ 1 - ‖z j‖ := sub_nonneg.mpr hj_lt.le
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev,
      one_sub_normalizedBlaschkeFactor hj0 (norm_ne_zero_iff.mp hden_pos.ne'),
      norm_div, norm_mul, Complex.norm_of_nonneg hj_nn, div_le_iff₀ hden_pos]
    calc (1 - ‖z j‖) * ‖1 + (starRingEnd ℂ (z j) / (‖z j‖ : ℂ)) * w.1‖
        ≤ (1 - ‖z j‖) * (1 + ‖w.1‖) := mul_le_mul_of_nonneg_left hnum_le hj_nn
      _ = (((1 + ‖w.1‖) / (1 - ‖w.1‖)) * (1 - ‖z j‖)) * (1 - ‖w.1‖) := by
          field_simp [(sub_pos.mpr hw_lt).ne']
      _ ≤ (((1 + ‖w.1‖) / (1 - ‖w.1‖)) * (1 - ‖z j‖)) * ‖1 - starRingEnd ℂ (z j) * w.1‖ :=
          mul_le_mul_of_nonneg_left hden_ge
            (mul_nonneg (div_nonneg (by linarith [norm_nonneg w.1]) (sub_nonneg.mpr hw_lt.le))
              hj_nn)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

private lemma exists_circle_tprod_of_bound {v : ℕ → Circle}
    (hv_bound : ∀ k, ‖(v (k + 1) : ℂ) - 1‖ ≤ 2 / (2 : ℝ) ^ (k + 1)) :
    ∃ v_lim : Circle, Tendsto (fun M ↦ ∏ k ∈ Finset.range M, (v k : ℂ)) atTop (𝓝 (v_lim : ℂ)) := by
  have hv_sum : Summable (fun k : ℕ ↦ ‖(v k : ℂ) - 1‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hv_bound ?_
    exact (((summable_nat_add_iff 1).mpr summable_geometric_two).mul_left 2).congr fun k ↦ by
      rw [one_div_pow]; ring
  have hv_mult : Multipliable (fun k : ℕ ↦ (v k : ℂ)) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hv_sum
  let v_lim_c : ℂ := ∏' k : ℕ, (v k : ℂ)
  have hv_lim_norm : ‖v_lim_c‖ = 1 := by
    have htend := continuous_norm.continuousAt.tendsto.comp hv_mult.hasProd.tendsto_prod_nat
    have hconst : (fun M : ℕ ↦ ‖∏ k ∈ Finset.range M, (v k : ℂ)‖) = fun _ ↦ (1 : ℝ) := by
      ext M; simp [norm_prod, Circle.norm_coe]
    rw [Function.comp_def, hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  exact ⟨⟨v_lim_c, mem_sphere_zero_iff_norm.mpr hv_lim_norm⟩, hv_mult.hasProd.tendsto_prod_nat⟩

private lemma exists_concat_blaschkeSeq_of_multisets {A : ℕ → Multiset ℂ}
    (hA : ∀ k, IsUnitDiscBlaschkeZeros (A k)) (hA_ne : ∀ k, A k ≠ 0)
    (hsum_A_bound : ∀ k, ((A (k + 1)).map (fun a ↦ 1 - ‖a‖)).sum ≤ (1 / 2 : ℝ) ^ k) :
    ∃ (N : ℕ → ℕ) (z : ℕ → ℂ), N 0 = 0 ∧ StrictMono N ∧ IsBlaschkeSeq z ∧
      (∀ k, N (k + 1) = N k + (A k).toList.length) ∧
      ∀ (k i : ℕ) (hi : i < (A k).toList.length), z (N k + i) = ((A k).toList)[i]'hi := by
  let L : ℕ → List ℂ := fun k ↦ (A k).toList
  let d : ℕ → ℕ := fun k ↦ (L k).length
  have hd_pos : ∀ k, 0 < d k := fun k ↦
    List.length_pos_iff.mpr (Multiset.toList_eq_nil.not.mpr (hA_ne k))
  set N : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, d i
  obtain ⟨hN_mono, hblock_ex⟩ := blockIndex_spec hd_pos
  have hN_zero : N 0 = 0 := rfl
  have hN_succ : ∀ k, N (k + 1) = N k + d k := fun k ↦ Finset.sum_range_succ d k
  choose blk hblk_le_raw hblk_lt_raw using hblock_ex
  have hblk_le : ∀ n, N (blk n) ≤ n := hblk_le_raw
  have hblk_lt : ∀ n, n < N (blk n + 1) := hblk_lt_raw
  have hblk_uniq : ∀ {n k : ℕ}, N k ≤ n → n < N (k + 1) → blk n = k := by
    intro n k hle hlt
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact lt_irrefl n ((hblk_lt n).trans_le
        ((hN_mono.monotone (Nat.succ_le_of_lt h1)).trans hle))
    · exact lt_irrefl n (hlt.trans_le
        ((hN_mono.monotone (Nat.succ_le_of_lt h2)).trans (hblk_le n)))
  have hz_idx_lt : ∀ n : ℕ, n - N (blk n) < (L (blk n)).length := fun n ↦ by
    have hlt := hblk_lt n; rw [hN_succ] at hlt
    have hle := hblk_le n; change n - N (blk n) < d (blk n); omega
  let z : ℕ → ℂ := fun n ↦ (L (blk n))[n - N (blk n)]'(hz_idx_lt n)
  have hz_on_block : ∀ (k i : ℕ) (hi : i < d k), z (N k + i) = (L k)[i]'hi := by
    intro k i hi
    have hbk : blk (N k + i) = k :=
      hblk_uniq (Nat.le_add_right _ _) (by rw [hN_succ]; omega)
    let m := N k + i
    change (L (blk m))[m - N (blk m)]'(hz_idx_lt m) = (L k)[i]'hi
    have hm_sub : m - N k = i := Nat.add_sub_cancel_left (N k) i
    revert hz_idx_lt; intro hz_idx
    have hget : ∀ (k' : ℕ) (hk' : k' = k) (j : ℕ) (hj : j = i) (hbound : j < (L k').length),
        (L k')[j]'hbound = (L k)[i]'hi := by rintro _ rfl _ rfl _; rfl
    exact hget (blk m) hbk (m - N (blk m)) (by rw [hbk]; exact hm_sub) (hz_idx m)
  have hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    have hmem_L : z n ∈ L (blk n) := List.getElem_mem _
    have hmem_A : z n ∈ A (blk n) := (Multiset.mem_toList (a := z n) (s := A (blk n))).mp hmem_L
    exact mem_ball_zero_iff.mpr (hA (blk n) (z n) hmem_A)
  have hblock_sum : ∀ k, ∑ j ∈ Finset.Ico (N k) (N (k + 1)), (1 - ‖z j‖) =
      ((A k).map (fun a ↦ 1 - ‖a‖)).sum := fun k ↦ by
    rw [hN_succ, Finset.sum_Ico_eq_sum_range]
    have h1 : ∑ i ∈ Finset.range (N k + d k - N k), (1 - ‖z (N k + i)‖) =
        ∑ i : Fin (d k), (1 - ‖(L k)[i.1]'i.2‖) := by
      rw [Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_on_block k i.1 i.2]
    rw [h1]
    let Lm : List ℝ := (L k).map (fun a ↦ 1 - ‖a‖)
    have hlen : Lm.length = d k := List.length_map _
    have h2 : ∑ i : Fin (d k), (1 - ‖(L k)[i.1]'i.2‖) = Lm.sum := by
      rw [← list_sum_fin_getElem Lm]
      exact Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i ↦ by simp [Lm]
    rw [h2, (Multiset.coe_toList (A k)).symm, Multiset.map_coe, Multiset.sum_coe]
  have hz_blaschke : IsBlaschkeSeq z := by
    refine ⟨hz_ball, ?_⟩
    have hnn : ∀ n, 0 ≤ 1 - ‖z n‖ := fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz_ball n)).le
    refine summable_of_sum_range_le hnn (c := ((A 0).map (fun a ↦ 1 - ‖a‖)).sum + 2) fun m ↦ ?_
    have hm_lt : m < N (m + 1) := lt_of_lt_of_le (Nat.lt_succ_self m) (hN_mono.id_le (m + 1))
    have hle_N : ∑ j ∈ Finset.range m, (1 - ‖z j‖) ≤ ∑ j ∈ Finset.range (N (m + 1)), (1 - ‖z j‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_lt.le) fun j _ _ ↦ hnn j
    have hsplit_blocks : ∀ M : ℕ, ∑ j ∈ Finset.range (N M), (1 - ‖z j‖) =
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.Ico (N k) (N (k + 1)), (1 - ‖z j‖) := by
      intro M
      induction M with
      | zero => simp [hN_zero]
      | succ M ih =>
        rw [Finset.sum_range_succ, ← ih, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hN_mono.monotone (Nat.le_succ M))]
    rw [hsplit_blocks (m + 1)] at hle_N
    simp_rw [hblock_sum] at hle_N
    rw [Finset.sum_range_succ'] at hle_N
    have hgeom : ∑ k ∈ Finset.range m, ((A (k + 1)).map (fun a ↦ 1 - ‖a‖)).sum ≤ 2 :=
      (Finset.sum_le_sum fun k _ ↦ hsum_A_bound k).trans (sum_geometric_two_le m)
    linarith
  exact ⟨N, z, hN_zero, hN_mono, hz_blaschke, hN_succ, hz_on_block⟩

/-- Any pointwise limit on $B(0, 1)$ of partial products $\prod_{k < M} B_k$ of finite Blaschke
products $B_k$ satisfying $\|B_{k+1}(0) - 1\| < 2^{-(k+1)}$ is an infinite Blaschke product
(`Complex.IsInfiniteBlaschkeProduct`). -/
private theorem isInfiniteBlaschkeProduct_of_finiteBlaschke_prod {B : ℕ → ℂ → ℂ}
    {F : C(ball (0 : ℂ) 1, ℂ)} (hB : ∀ k, IsFiniteBlaschkeProduct (B k))
    (hB0 : ∀ k, ‖B (k + 1) 0 - 1‖ < 1 / (2 : ℝ) ^ (k + 1))
    (hlim : ∀ w : ball (0 : ℂ) 1,
      Tendsto (fun M ↦ ∏ k ∈ Finset.range M, B k w.1) atTop (𝓝 (F w))) :
    IsInfiniteBlaschkeProduct F := by
  have hB_save := hB
  choose u A hA hA_ne hB_eq using hB
  have hsum_A_bound : ∀ k, ((A (k + 1)).map (fun a ↦ 1 - ‖a‖)).sum ≤
      (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hlt_half : ‖blaschkeProduct (u (k + 1)) (A (k + 1)) 0 - 1‖ < 1 / 2 := by
      rw [← hB_eq (k + 1)]
      exact (hB0 k).trans_le <| one_div_le_one_div_of_le zero_lt_two <| by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two (Nat.succ_pos k)
        linarith
    have hle := sum_one_sub_norm_le_two_mul_of_blaschkeProduct_apply_zero (hA (k + 1)) hlt_half
    rw [← hB_eq (k + 1)] at hle
    calc ((A (k + 1)).map (fun a ↦ 1 - ‖a‖)).sum
        ≤ 2 * ‖B (k + 1) 0 - 1‖ := hle
      _ ≤ 2 * (1 / (2 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left (hB0 k).le zero_le_two
      _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ, one_div_pow]; ring
  obtain ⟨N, z, hN_zero, hN_mono, hz_blaschke, hN_succ, hz_on_block⟩ :=
    exists_concat_blaschkeSeq_of_multisets hA hA_ne hsum_A_bound
  let L : ℕ → List ℂ := fun k ↦ (A k).toList
  let d : ℕ → ℕ := fun k ↦ (L k).length
  let v : ℕ → Circle := fun k ↦ u k * ∏ i : Fin (d k), invFactorPhase ((L k)[i.1]'i.2)
  have hBk_eq : ∀ (k : ℕ) (w : ℂ), B k w =
      (v k : ℂ) * ∏ j ∈ Finset.Ico (N k) (N (k + 1)), normalizedBlaschkeFactor (z j) w := by
    intro k w
    rw [hB_eq k, blaschkeProduct_def]
    let Lp : List ℂ := (L k).map (fun a ↦ blaschkeFactor a w)
    have hlen_p : Lp.length = d k := List.length_map _
    have hprod_L : ((A k).map (fun a ↦ blaschkeFactor a w)).prod =
        ∏ i : Fin (d k), blaschkeFactor ((L k)[i.1]'i.2) w := by
      rw [(Multiset.coe_toList (A k)).symm, Multiset.map_coe, Multiset.prod_coe]
      change Lp.prod = _
      rw [← list_prod_fin_getElem Lp]
      exact Fintype.prod_equiv (finCongr hlen_p) _ _ fun i ↦ by simp [Lp]
    have hprod_Ico : ∏ j ∈ Finset.Ico (N k) (N (k + 1)), normalizedBlaschkeFactor (z j) w =
        ∏ i : Fin (d k), normalizedBlaschkeFactor ((L k)[i.1]'i.2) w := by
      rw [hN_succ, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
        ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hz_on_block k i.1 i.2]
    rw [hprod_L, hprod_Ico]
    have hfac : ∏ i : Fin (d k), blaschkeFactor ((L k)[i.1]'i.2) w =
        (∏ i : Fin (d k), (invFactorPhase ((L k)[i.1]'i.2) : ℂ)) *
          ∏ i : Fin (d k), normalizedBlaschkeFactor ((L k)[i.1]'i.2) w := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦
        blaschkeFactor_eq_invFactorPhase_mul_normalized _ _
    have hcoe_prod : ((∏ i : Fin (d k), invFactorPhase ((L k)[i.1]'i.2) : Circle) : ℂ) =
        ∏ i : Fin (d k), (invFactorPhase ((L k)[i.1]'i.2) : ℂ) :=
      map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ
    have hcoe_v : (v k : ℂ) = (u k : ℂ) * ∏ i : Fin (d k), (invFactorPhase ((L k)[i.1]'i.2) : ℂ) :=
      by rw [show (v k : ℂ) = (u k : ℂ) * ↑(∏ i : Fin (d k), invFactorPhase ((L k)[i.1]'i.2))
        from Circle.coe_mul _ _, hcoe_prod]
    rw [hfac, hcoe_v, mul_assoc]
  have hv_bound : ∀ k, ‖(v (k + 1) : ℂ) - 1‖ ≤ 2 / (2 : ℝ) ^ (k + 1) := by
    intro k
    have hB0_lt : ‖B (k + 1) 0 - 1‖ < 1 / 2 := (hB0 k).trans_le <|
      one_div_le_one_div_of_le zero_lt_two <| by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two (Nat.succ_pos k)
        linarith
    have hB0_norm_pos : 0 < ‖B (k + 1) 0‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (B (k + 1) 0)
      rw [norm_one, norm_sub_rev] at htri; linarith
    have ha_ne0 : ∀ j ∈ Finset.Ico (N (k + 1)) (N (k + 2)), z j ≠ 0 := fun j hj h0 ↦ by
      have hBk0 := hBk_eq (k + 1) 0
      rw [Finset.prod_eq_zero hj (by simp [h0]), mul_zero] at hBk0
      exact hB0_norm_pos.ne' (by simp [hBk0])
    let r_prod : ℝ := ∏ j ∈ Finset.Ico (N (k + 1)) (N (k + 2)), ‖z j‖
    have hBk0 : B (k + 1) 0 = (v (k + 1) : ℂ) * (r_prod : ℂ) := by
      rw [hBk_eq (k + 1) 0]; congr 1
      dsimp only [r_prod]; rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun j hj ↦
        normalizedBlaschkeFactor_apply_zero_of_ne_zero (ha_ne0 j hj)
    have hnorm_prod : ‖B (k + 1) 0‖ = r_prod := by
      rw [hBk0, norm_mul, Circle.norm_coe, one_mul, Complex.norm_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ norm_nonneg (z j))]
    have hBk0_norm : B (k + 1) 0 = (v (k + 1) : ℂ) * (‖B (k + 1) 0‖ : ℂ) :=
      hBk0.trans (congrArg ((v (k + 1) : ℂ) * ·) (congrArg Complex.ofReal hnorm_prod.symm))
    have hv_diff : (v (k + 1) : ℂ) - 1 =
        (v (k + 1) : ℂ) * (((1 - ‖B (k + 1) 0‖ : ℝ) : ℂ)) + (B (k + 1) 0 - 1) := by
      calc (v (k + 1) : ℂ) - 1
          = (v (k + 1) : ℂ) * (1 - (‖B (k + 1) 0‖ : ℂ)) +
              ((v (k + 1) : ℂ) * (‖B (k + 1) 0‖ : ℂ) - 1) := by ring
        _ = (v (k + 1) : ℂ) * (((1 - ‖B (k + 1) 0‖ : ℝ) : ℂ)) + (B (k + 1) 0 - 1) := by
              rw [← hBk0_norm]; push_cast; rfl
    have h1_sub : |1 - ‖B (k + 1) 0‖| ≤ ‖B (k + 1) 0 - 1‖ := by
      have hle1 : ‖B (k + 1) 0‖ ≤ 1 :=
        ((hB_save (k + 1)).norm_lt_one_of_mem_ball (mem_ball_self zero_lt_one)).le
      rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
      have htri := norm_sub_norm_le (1 : ℂ) (B (k + 1) 0)
      rwa [norm_one, norm_sub_rev] at htri
    calc ‖(v (k + 1) : ℂ) - 1‖
        ≤ ‖(v (k + 1) : ℂ) * (((1 - ‖B (k + 1) 0‖ : ℝ) : ℂ))‖ + ‖B (k + 1) 0 - 1‖ := by
          rw [hv_diff]; exact norm_add_le _ _
      _ = |1 - ‖B (k + 1) 0‖| + ‖B (k + 1) 0 - 1‖ := by
          rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖B (k + 1) 0 - 1‖ := by linarith
      _ ≤ 2 * (1 / (2 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left (hB0 k).le zero_le_two
      _ = 2 / (2 : ℝ) ^ (k + 1) := by ring
  obtain ⟨v_lim, hv_tend⟩ := exists_circle_tprod_of_bound hv_bound
  refine ⟨v_lim, z, hz_blaschke, fun w ↦ ?_⟩
  have hz_mult := multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq hz_blaschke w
  have hprod_split : ∀ M : ℕ, ∏ k ∈ Finset.range M, B k w.1 =
      (∏ k ∈ Finset.range M, (v k : ℂ)) *
        ∏ j ∈ Finset.range (N M), normalizedBlaschkeFactor (z j) w.1 := by
    intro M
    induction M with
    | zero => simp [hN_zero]
    | succ M ih =>
      have hconsec : (∏ j ∈ Finset.range (N M), normalizedBlaschkeFactor (z j) w.1) *
          (∏ j ∈ Finset.Ico (N M) (N (M + 1)), normalizedBlaschkeFactor (z j) w.1) =
          ∏ j ∈ Finset.range (N (M + 1)), normalizedBlaschkeFactor (z j) w.1 := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact Finset.prod_Ico_consecutive _ (Nat.zero_le _) (hN_mono.monotone (Nat.le_succ M))
      rw [Finset.prod_range_succ, ih, hBk_eq M w.1, Finset.prod_range_succ]
      calc ((∏ k ∈ Finset.range M, (v k : ℂ)) *
              ∏ j ∈ Finset.range (N M), normalizedBlaschkeFactor (z j) w.1) *
            ((v M : ℂ) *
              ∏ j ∈ Finset.Ico (N M) (N (M + 1)), normalizedBlaschkeFactor (z j) w.1)
          = ((∏ k ∈ Finset.range M, (v k : ℂ)) * (v M : ℂ)) *
              ((∏ j ∈ Finset.range (N M), normalizedBlaschkeFactor (z j) w.1) *
                ∏ j ∈ Finset.Ico (N M) (N (M + 1)),
                  normalizedBlaschkeFactor (z j) w.1) := by ring
        _ = ((∏ k ∈ Finset.range M, (v k : ℂ)) * (v M : ℂ)) *
              ∏ j ∈ Finset.range (N (M + 1)), normalizedBlaschkeFactor (z j) w.1 := by
                rw [hconsec]
  have htend_rhs : Tendsto (fun M ↦ ∏ k ∈ Finset.range M, B k w.1) atTop
      (𝓝 (blaschkeSeqMap v_lim z w.1)) := by
    simp_rw [hprod_split, blaschkeSeqMap_def]
    exact hv_tend.mul (hz_mult.hasProd.tendsto_prod_nat.comp hN_mono.tendsto_atTop)
  exact tendsto_nhds_unique (hlim w) htend_rhs

end InfiniteBlaschkeFromFiniteProd

/-! ### 3. Constructive existence of universal infinite Blaschke products -/

section UniversalInfiniteBlaschke

private lemma exists_infiniteBlaschkeProduct_empty (ρ : ℕ → ℝ) :
    ∃ B : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct B ∧
      B ∈ universalRadialSeqClass ∅ ρ := by
  let z : ℕ → ℂ := fun n ↦ ((1 - 1 / (2 : ℝ) ^ (n + 1) : ℝ) : ℂ)
  have hz_mem : ∀ n : ℕ, 1 - 1 / (2 : ℝ) ^ (n + 1) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos zero_lt_two _
    have hle : 1 / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.succ_pos n)
        linarith)
    exact ⟨by linarith, sub_lt_self 1 (div_pos zero_lt_one hp)⟩
  have hz_norm : ∀ n : ℕ, ‖z n‖ = 1 - 1 / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    dsimp only [z]
    exact Complex.norm_of_nonneg (hz_mem n).1.le
  have hz_seq : IsBlaschkeSeq z := by
    refine ⟨fun n ↦ mem_ball_zero_iff.mpr (by rw [hz_norm n]; exact (hz_mem n).2), ?_⟩
    have hsum : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1))) :=
      (summable_nat_add_iff 1).mpr summable_geometric_two
    refine hsum.congr fun n ↦ ?_
    rw [hz_norm n, one_div_pow]; ring
  let B_hinfty := blaschkeSeqHInfty 1 hz_seq
  let B : C(ball (0 : ℂ) 1, ℂ) := B_hinfty.1.toContinuousMap
  have hB_inf : IsInfiniteBlaschkeProduct B :=
    ⟨1, z, hz_seq, fun w ↦ coe_blaschkeSeqHInfty_apply 1 hz_seq w⟩
  refine ⟨B, hB_inf, hB_inf.mem_unitBallHInfty, fun φ _ ↦ ⟨id, strictMono_id, ?_⟩⟩
  rw [Metric.tendstoUniformly_iff]
  exact fun ε _ ↦ Eventually.of_forall fun _ x ↦ False.elim x.2

private lemma exists_radius_inv_approx_of_isFiniteBlaschkeProduct {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) {P : ℂ → ℂ} (hP : IsFiniteBlaschkeProduct P)
    {η : ℝ} (hη : 0 < η) :
    ∃ R₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo R₀ 1, ∀ z : K,
      ‖(P ((r : ℂ) * z.1))⁻¹ - (P z.1)⁻¹‖ < η := by
  rcases hP with ⟨u, A, hA, hne, rfl⟩
  let S : Finset ℂ := A.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  obtain ⟨a₀, ha₀_S, ha₀_max⟩ := S.exists_max_image (fun a : ℂ ↦ ‖a‖) hS_ne
  have ha₀_lt1 : ‖a₀‖ < 1 := hA a₀ (Multiset.mem_toFinset.mp ha₀_S)
  let Rz : ℝ := (‖a₀‖ + 1) / 2
  have hRz_pos : 0 < Rz := by dsimp only [Rz]; linarith [norm_nonneg a₀]
  have hRz_lt1 : Rz < 1 := by dsimp only [Rz]; linarith
  have ha_lt_Rz : ∀ a ∈ A, ‖a‖ < Rz := fun a ha ↦ by
    have hle : ‖a‖ ≤ ‖a₀‖ := ha₀_max a (Multiset.mem_toFinset.mpr ha)
    dsimp only [Rz]; linarith
  let Ann : Set ℂ := closedBall (0 : ℂ) 1 \ ball (0 : ℂ) Rz
  have hAnn_comp : IsCompact Ann := (isCompact_closedBall 0 1).diff isOpen_ball
  have hAnn_ne0 : ∀ w ∈ Ann, blaschkeProduct u A w ≠ 0 := by
    intro w ⟨hw_cb, hw_nb⟩ h0
    have hw_ge : Rz ≤ ‖w‖ := not_lt.mp (mem_ball_zero_iff.not.mp hw_nb)
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw_cb) with hw_lt1 | hw_eq1
    · have hwA : w ∈ A :=
        (blaschkeProduct_eq_zero_iff u hA (mem_ball_zero_iff.mpr hw_lt1)).mp h0
      linarith [ha_lt_Rz w hwA]
    · have h1 := norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr hw_eq1)
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  have hcont_inv : ContinuousOn (fun w : ℂ ↦ (blaschkeProduct u A w)⁻¹) Ann :=
    ((differentiableOn_blaschkeProduct_closedBall u hA).continuousOn.mono sdiff_subset).inv₀
      hAnn_ne0
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hAnn_comp.uniformContinuousOn_of_continuous hcont_inv) η hη
  let R₀ : ℝ := max Rz (1 - δ / 2)
  have hR₀_mem : R₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hRz_pos.trans_le (le_max_left _ _), max_lt hRz_lt1 (by linarith)⟩
  refine ⟨R₀, hR₀_mem, fun r hr z ↦ ?_⟩
  have hr_gt_Rz : Rz < r := (le_max_left _ _).trans_lt hr.1
  have h1r_lt : 1 - r < δ := by
    have : 1 - δ / 2 < r := (le_max_right Rz (1 - δ / 2)).trans_lt hr.1
    linarith
  have hz_norm : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sub z.2)
  have hrz_Ann : (r : ℂ) * z.1 ∈ Ann := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, fun hb ↦ ?_⟩
    · rw [norm_mul, Complex.norm_of_nonneg (hRz_pos.trans hr_gt_Rz).le, hz_norm, mul_one]
      exact hr.2.le
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hRz_pos.trans hr_gt_Rz).le,
        hz_norm, mul_one] at hb
      linarith
  have hz_Ann : z.1 ∈ Ann :=
    ⟨sphere_subset_closedBall (hK_sub z.2), fun hb ↦ by
      rw [mem_ball_zero_iff, hz_norm] at hb; linarith⟩
  have hdist : dist ((r : ℂ) * z.1) z.1 < δ := by
    rw [dist_eq_norm, show (r : ℂ) * z.1 - z.1 = (((r - 1 : ℝ) : ℂ)) * z.1 by push_cast; ring,
      norm_mul, hz_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr.2)]
    linarith
  simpa only [dist_eq_norm] using hδ ((r : ℂ) * z.1) hrz_Ann z.1 hz_Ann hdist

private lemma sum_Ico_half_pow_le (m N : ℕ) :
    ∑ i ∈ Finset.Ico m N, ((1 / 2 : ℝ) ^ i) ≤ 2 / (2 : ℝ) ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ j ∈ Finset.range (N - m), ((1 / 2 : ℝ) ^ (m + j))
      = ((1 / 2 : ℝ) ^ m) * ∑ j ∈ Finset.range (N - m), ((1 / 2 : ℝ) ^ j) := by
          simp_rw [pow_add]; rw [← Finset.mul_sum]
    _ ≤ ((1 / 2 : ℝ) ^ m) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le (N - m)) (by positivity)
    _ = 2 / (2 : ℝ) ^ m := by rw [one_div_pow]; ring

private lemma exists_inductive_blaschke_step {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1))
    (φ : C(K, ℂ)) (hφ : φ ∈ unitBallContinuousOn K) (k j_prev : ℕ) {P : ℂ → ℂ}
    (hP : IsFiniteBlaschkeProduct P) :
    ∃ (j_next : ℕ) (B_next : ℂ → ℂ),
      j_prev < j_next ∧ ρ j_prev < ρ j_next ∧ IsFiniteBlaschkeProduct B_next ∧
      (∀ z : K, ‖(P ((ρ j_next : ℂ) * z.1))⁻¹ - (P z.1)⁻¹‖ < 1 / (2 * ((k : ℝ) + 2))) ∧
      (∀ z : K, ‖B_next ((ρ j_next : ℂ) * z.1) - φ z / P z.1‖ < 1 / (2 * ((k : ℝ) + 2))) ∧
      ∀ w ∈ closedBall (0 : ℂ) (ρ j_prev), ‖B_next w - 1‖ < 1 / (2 : ℝ) ^ (k + 1) := by
  have hconst_one : (1 : C(ball (0 : ℂ) 1, ℂ)) ∈ unitBallHInfty :=
    ⟨(differentiableOn_const (1 : ℂ)).congr fun z hz ↦ by rw [discExtendZero_of_mem _ hz]; rfl,
      fun _ ↦ by simp⟩
  have hη_pos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 2)) := by positivity
  have hε_conv : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨R₀, hR₀_mem, hR₀_inv⟩ :=
    exists_radius_inv_approx_of_isFiniteBlaschkeProduct hK_sub hP hη_pos
  have hP_ne0 : ∀ z : K, P z.1 ≠ 0 := fun z ↦
    norm_ne_zero_iff.mp ((hP.norm_eq_one_of_mem_sphere (hK_sub z.2)).symm ▸ one_ne_zero)
  have hP_cont_K : Continuous (fun z : K ↦ P z.1) :=
    hP.continuousOn_closedBall.comp_continuous continuous_subtype_val
      fun z ↦ sphere_subset_closedBall (hK_sub z.2)
  let target : C(K, ℂ) := ⟨fun z ↦ φ z / P z.1, φ.continuous.div hP_cont_K hP_ne0⟩
  have htarget_mem : target ∈ unitBallContinuousOn K := fun z ↦ by
    change ‖φ z / P z.1‖ ≤ 1
    rw [norm_div, hP.norm_eq_one_of_mem_sphere (hK_sub z.2), div_one]
    exact hφ z
  have hL_sub : closedBall (0 : ℂ) (ρ j_prev) ⊆ ball (0 : ℂ) 1 :=
    fun w hw ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (hρ_mem j_prev).2)
  obtain ⟨r_th, hr_th_mem, hsim⟩ := exists_finiteBlaschke_simul_approx_disc hK_sub hK_comp
    hK_null hL_sub (isCompact_closedBall _ _) htarget_mem hconst_one (lt_min hη_pos hε_conv)
  let R_bar : ℝ := max (max R₀ r_th) (ρ j_prev)
  have hR_bar_lt1 : R_bar < 1 :=
    max_lt (max_lt hR₀_mem.2 hr_th_mem.2) (hρ_mem j_prev).2
  obtain ⟨N_lim, hN_lim⟩ :=
    (hρ_lim.eventually (lt_mem_nhds hR_bar_lt1)).exists_forall_of_atTop
  let j_next : ℕ := max (j_prev + 1) N_lim
  have hj_gt : j_prev < j_next := Nat.lt_of_succ_le (le_max_left _ _)
  have hρ_gt : R_bar < ρ j_next := hN_lim j_next (le_max_right _ _)
  have hρ_gt_prev : ρ j_prev < ρ j_next := (le_max_right _ _).trans_lt hρ_gt
  have hρ_gt_R₀ : R₀ < ρ j_next :=
    ((le_max_left R₀ r_th).trans (le_max_left _ _)).trans_lt hρ_gt
  have hρ_gt_rth : r_th < ρ j_next :=
    ((le_max_right R₀ r_th).trans (le_max_left _ _)).trans_lt hρ_gt
  obtain ⟨B_next, hB_next, hBK, hBL⟩ := hsim (ρ j_next) ⟨hρ_gt_rth, (hρ_mem j_next).2⟩
  refine ⟨j_next, B_next, hj_gt, hρ_gt_prev, hB_next,
    hR₀_inv (ρ j_next) ⟨hρ_gt_R₀, (hρ_mem j_next).2⟩,
    fun z ↦ (hBK z).trans_le (min_le_left _ _), fun w hw ↦ ?_⟩
  exact (hBL ⟨w, hw⟩).trans_le (min_le_right _ _)

private lemma exists_infiniteBlaschke_limit_of_closedBall_bounds {B_seq : ℕ → ℂ → ℂ}
    {r_seq : ℕ → ℝ} (hB_fin : ∀ k, IsFiniteBlaschkeProduct (B_seq k))
    (hr_nonneg : ∀ k, 0 ≤ r_seq k) (hr_lim : Tendsto r_seq atTop (𝓝 1))
    (hconv : ∀ k, ∀ w ∈ closedBall (0 : ℂ) (r_seq k),
      ‖B_seq (k + 1) w - 1‖ < 1 / (2 : ℝ) ^ (k + 1)) :
    ∃ F : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct F ∧
      ∀ w : ball (0 : ℂ) 1,
        Tendsto (fun M ↦ ∏ k ∈ Finset.range M, B_seq k w.1) atTop (𝓝 (F w)) := by
  have hloc_prod : HasProdLocallyUniformlyOn (fun k w ↦ 1 + (B_seq k w - 1))
      (fun w ↦ ∏' k, (1 + (B_seq k w - 1))) (ball (0 : ℂ) 1) := by
    have : LocallyCompactSpace ℂ := inferInstance
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball fun L hL_sub hL_comp ↦ ?_
    obtain ⟨R, hR_lt1, hL_R⟩ : ∃ R < (1 : ℝ), ∀ w ∈ L, ‖w‖ ≤ R := by
      rcases L.eq_empty_or_nonempty with rfl | hL_ne
      · exact ⟨0, zero_lt_one, fun _ hw ↦ False.elim hw⟩
      · obtain ⟨w₀, hw₀, hmax⟩ := hL_comp.exists_isMaxOn hL_ne continuous_norm.continuousOn
        exact ⟨‖w₀‖, mem_ball_zero_iff.mp (hL_sub hw₀), fun w hw ↦ hmax hw⟩
    obtain ⟨K₀, hK₀⟩ := (hr_lim.eventually (lt_mem_nhds hR_lt1)).exists_forall_of_atTop
    refine Summable.hasProdUniformlyOn_nat_one_add hL_comp summable_geometric_two ?_
      fun k ↦ ((hB_fin k).differentiableOn_ball.continuousOn.mono hL_sub).sub continuousOn_const
    filter_upwards [Filter.eventually_ge_atTop (K₀ + 1)] with k hk w hwL
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_ge : K₀ ≤ m := by omega
    have hw_cb : w ∈ closedBall (0 : ℂ) (r_seq m) :=
      mem_closedBall_zero_iff.mpr ((hL_R w hwL).trans (hK₀ m hm_ge).le)
    exact (hconv m w hw_cb).le.trans_eq (by rw [one_div_pow])
  simp only [add_sub_cancel] at hloc_prod
  have hcont_prod : ContinuousOn (fun w ↦ ∏' k, B_seq k w) (ball (0 : ℂ) 1) := by
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc_prod
    exact hloc_prod.continuousOn <| (Eventually.of_forall fun s : Finset ℕ ↦
      continuousOn_finsetProd s fun k _ ↦
        (hB_fin k).differentiableOn_ball.continuousOn).frequently
  let F : C(ball (0 : ℂ) 1, ℂ) := ⟨(ball (0 : ℂ) 1).domRestrict (fun w ↦ ∏' k, B_seq k w),
    hcont_prod.domRestrict⟩
  have hF_lim : ∀ w : ball (0 : ℂ) 1,
      Tendsto (fun M ↦ ∏ k ∈ Finset.range M, B_seq k w.1) atTop (𝓝 (F w)) := fun w ↦ by
    have hp : HasProd (fun k ↦ B_seq k w.1) (F w) := by
      rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc_prod
      exact hloc_prod.tendsto_at w.2
    exact hp.tendsto_prod_nat
  have hB0_bound : ∀ k : ℕ, ‖B_seq (k + 1) 0 - 1‖ < 1 / (2 : ℝ) ^ (k + 1) := fun k ↦
    hconv k 0 (mem_closedBall_self (hr_nonneg k))
  exact ⟨F, isInfiniteBlaschkeProduct_of_finiteBlaschke_prod hB_fin hB0_bound hF_lim, hF_lim⟩

private lemma radial_dilate_prod_approx_le {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    {B_seq : ℕ → ℂ → ℂ} (hB_fin : ∀ i, IsFiniteBlaschkeProduct (B_seq i))
    {F : C(ball (0 : ℂ) 1, ℂ)}
    (hF_lim : ∀ w : ball (0 : ℂ) 1,
      Tendsto (fun M ↦ ∏ i ∈ Finset.range M, B_seq i w.1) atTop (𝓝 (F w)))
    {r_seq : ℕ → ℝ} (hr_mem : ∀ k, r_seq k ∈ Ioo (0 : ℝ) 1) (hr_mono : StrictMono r_seq)
    (k : ℕ) {P : ℂ → ℂ} (hP : IsFiniteBlaschkeProduct P)
    (hP_eq : ∀ w, P w = ∏ i ∈ Finset.range (k + 1), B_seq i w)
    {φ : C(K, ℂ)} (hφ : φ ∈ unitBallContinuousOn K)
    (hinv : ∀ z : K, ‖(P ((r_seq (k + 1) : ℂ) * z.1))⁻¹ - (P z.1)⁻¹‖ < 1 / (2 * ((k : ℝ) + 2)))
    (hbdry : ∀ z : K, ‖B_seq (k + 1) ((r_seq (k + 1) : ℂ) * z.1) - φ z / P z.1‖ <
      1 / (2 * ((k : ℝ) + 2)))
    (htail : ∀ q ≥ k + 1, ∀ w ∈ closedBall (0 : ℂ) (r_seq q),
      ‖B_seq (q + 1) w - 1‖ < 1 / (2 : ℝ) ^ (q + 1)) (z : K) :
    ‖discExtendZero F ((r_seq (k + 1) : ℂ) * z.1) - φ z‖ ≤
      1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 : ℝ) ^ (k + 1) := by
  let rz : ℂ := (r_seq (k + 1) : ℂ) * z.1
  have hrz_ball : rz ∈ ball (0 : ℂ) 1 :=
    mul_mem_ball_of_mem_sphere (hr_mem (k + 1)) (hK_sub z.2)
  have hhead_lt : ‖(∏ i ∈ Finset.range (k + 2), B_seq i rz) - φ z‖ <
      1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    have hPk_norm_le : ‖P rz‖ ≤ 1 := by
      rw [hP_eq]
      exact (Finset.norm_prod_le _ _).trans <|
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          ((hB_fin i).norm_lt_one_of_mem_ball hrz_ball).le).trans_eq Finset.prod_const_one
    have hPk_rz_ne0 : P rz ≠ 0 := by
      intro h0
      have hi := hinv z
      rw [h0, inv_zero, zero_sub, norm_neg, norm_inv,
        hP.norm_eq_one_of_mem_sphere (hK_sub z.2), inv_one] at hi
      have hle : (1 : ℝ) / (2 * ((k : ℝ) + 2)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hprod_eq : (∏ i ∈ Finset.range (k + 2), B_seq i rz) - φ z =
        P rz * (B_seq (k + 1) rz - φ z * (P rz)⁻¹) := by
      rw [Finset.prod_range_succ, ← hP_eq rz, mul_sub, ← mul_assoc,
        mul_comm (P rz) (φ z), mul_assoc, mul_inv_cancel₀ hPk_rz_ne0, mul_one]
    have hinv_diff : ‖φ z / P z.1 - φ z * (P rz)⁻¹‖ ≤ ‖(P rz)⁻¹ - (P z.1)⁻¹‖ := by
      rw [div_eq_mul_inv, ← mul_sub, norm_mul, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ z)
    calc ‖(∏ i ∈ Finset.range (k + 2), B_seq i rz) - φ z‖
        = ‖P rz‖ * ‖B_seq (k + 1) rz - φ z * (P rz)⁻¹‖ := by rw [hprod_eq, norm_mul]
      _ ≤ ‖B_seq (k + 1) rz - φ z * (P rz)⁻¹‖ := mul_le_of_le_one_left (norm_nonneg _) hPk_norm_le
      _ ≤ ‖B_seq (k + 1) rz - φ z / P z.1‖ + ‖φ z / P z.1 - φ z * (P rz)⁻¹‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 / (2 * ((k : ℝ) + 2)) + 1 / (2 * ((k : ℝ) + 2)) :=
            add_lt_add (hbdry z) (hinv_diff.trans_lt (hinv z))
      _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring
  have htail_step : ∀ i ≥ k + 2, ‖B_seq i rz - 1‖ ≤ (1 / 2 : ℝ) ^ i := by
    intro i hi
    obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
    have hkq : k + 1 ≤ q := by omega
    have hrz_cb : rz ∈ closedBall (0 : ℂ) (r_seq q) := by
      rw [mem_closedBall_zero_iff]; dsimp only [rz]
      rw [norm_mul, Complex.norm_of_nonneg (hr_mem (k + 1)).1.le,
        mem_sphere_zero_iff_norm.mp (hK_sub z.2), mul_one]
      exact hr_mono.monotone hkq
    exact (htail q hkq rz hrz_cb).le.trans_eq (by rw [one_div_pow])
  have hpartial_le : ∀ M ≥ k + 2,
      ‖(∏ i ∈ Finset.range M, B_seq i rz) - φ z‖ ≤
        1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 : ℝ) ^ (k + 1) := by
    intro M hM
    let head : ℂ := ∏ i ∈ Finset.range (k + 2), B_seq i rz
    let tail : ℂ := ∏ i ∈ Finset.Ico (k + 2) M, B_seq i rz
    have hM_prod : ∏ i ∈ Finset.range M, B_seq i rz = head * tail := by
      dsimp only [head, tail]
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.prod_Ico_consecutive _ (Nat.zero_le _) hM).symm
    have hhead_norm : ‖head‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans <|
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          ((hB_fin i).norm_lt_one_of_mem_ball hrz_ball).le).trans_eq Finset.prod_const_one
    have htail_bound : ‖tail - 1‖ ≤ 1 / (2 : ℝ) ^ (k + 1) := by
      calc ‖tail - 1‖
          ≤ ∑ i ∈ Finset.Ico (k + 2) M, ‖B_seq i rz - 1‖ :=
            norm_prod_Ico_sub_one_le
              (fun i ↦ ((hB_fin i).norm_lt_one_of_mem_ball hrz_ball).le) hM
        _ ≤ ∑ i ∈ Finset.Ico (k + 2) M, ((1 / 2 : ℝ) ^ i) :=
            Finset.sum_le_sum fun i hi ↦ htail_step i (Finset.mem_Ico.mp hi).1
        _ ≤ 2 / (2 : ℝ) ^ (k + 2) := sum_Ico_half_pow_le (k + 2) M
        _ = 1 / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [hM_prod, show head * tail - φ z = head * (tail - 1) + (head - φ z) by ring]
    calc ‖head * (tail - 1) + (head - φ z)‖
        ≤ ‖head * (tail - 1)‖ + ‖head - φ z‖ := norm_add_le _ _
      _ = ‖head‖ * ‖tail - 1‖ + ‖head - φ z‖ := by rw [norm_mul]
      _ ≤ 1 * (1 / (2 : ℝ) ^ (k + 1)) + 1 / (((k + 1 : ℕ) : ℝ) + 1) :=
            add_le_add (mul_le_mul hhead_norm htail_bound (norm_nonneg _) zero_le_one) hhead_lt.le
      _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 : ℝ) ^ (k + 1) := by ring
  rw [discExtendZero_of_mem F hrz_ball]
  have htend_norm : Tendsto (fun M ↦ ‖(∏ i ∈ Finset.range M, B_seq i rz) - φ z‖) atTop
      (𝓝 ‖F ⟨rz, hrz_ball⟩ - φ z‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
      (hF_lim ⟨rz, hrz_ball⟩)
  exact le_of_tendsto htend_norm
    (Filter.eventually_atTop.mpr ⟨k + 2, fun M hM ↦ hpartial_le M hM⟩)

/-- **Existence of an infinite Blaschke product in $\mathcal{U}_K(\rho)$**: for every compact
subset $K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$ and every sequence
$\rho : \mathbb{N} \to (0, 1)$ converging to $1$, there exists an infinite Blaschke product
`B : C(ball (0 : ℂ) 1, ℂ)` (`Complex.IsInfiniteBlaschkeProduct B`) belonging to the prescribed
universal radial class $\mathcal{U}_K(\rho)$ (`Complex.universalRadialSeqClass K ρ`). -/
theorem exists_infiniteBlaschkeProduct_mem_universalRadialSeqClass {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1)) :
    ∃ B : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct B ∧
      B ∈ universalRadialSeqClass K ρ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact exists_infiniteBlaschkeProduct_empty ρ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : SeparableSpace ↥(unitBallContinuousOn K) := separableSpace_unitBallContinuousOn hK_comp
  have : Nonempty ↥(unitBallContinuousOn K) := ⟨⟨0, fun _ ↦ by simp⟩⟩
  obtain ⟨ψ_seq, hψ_dense⟩ := TopologicalSpace.exists_dense_seq ↥(unitBallContinuousOn K)
  let φ_seq : ℕ → ↥(unitBallContinuousOn K) := fun m ↦ ψ_seq (Nat.unpair m).1
  have hconst_one : (1 : C(ball (0 : ℂ) 1, ℂ)) ∈ unitBallHInfty :=
    ⟨(differentiableOn_const (1 : ℂ)).congr fun z hz ↦ by rw [discExtendZero_of_mem _ hz]; rfl,
      fun _ ↦ by simp⟩
  have hstep0 : ∃ (j₀ : ℕ) (B₀ : ℂ → ℂ), IsFiniteBlaschkeProduct B₀ ∧
      ∀ z : K, ‖B₀ ((ρ j₀ : ℂ) * z.1) - (φ_seq 0).1 z‖ < 1 := by
    obtain ⟨r₀, hr₀_mem, hsim⟩ := exists_finiteBlaschke_simul_approx_disc hK_sub hK_comp hK_null
      (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)) isCompact_singleton (φ_seq 0).2
      hconst_one zero_lt_one
    obtain ⟨j₀, hj₀⟩ := (hρ_lim.eventually (lt_mem_nhds hr₀_mem.2)).exists
    obtain ⟨B₀, hB₀, hBK, _⟩ := hsim (ρ j₀) ⟨hj₀, (hρ_mem j₀).2⟩
    exact ⟨j₀, B₀, hB₀, hBK⟩
  choose j₀ B₀ hB₀ _ using hstep0
  have hstep_succ := fun (k j_prev : ℕ) (P : ℂ → ℂ) (hP : IsFiniteBlaschkeProduct P) ↦
    exists_inductive_blaschke_step hK_sub hK_comp hK_null hρ_mem hρ_lim
      (φ_seq (k + 1)).1 (φ_seq (k + 1)).2 k j_prev hP
  let stepRec : ∀ _ : ℕ, { s : ℕ × (ℂ → ℂ) × (ℂ → ℂ) // IsFiniteBlaschkeProduct s.2.2 } :=
    Nat.rec ⟨(j₀, B₀, B₀), hB₀⟩ fun k prev ↦
      let h := hstep_succ k prev.1.1 prev.1.2.2 prev.2
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h),
          prev.1.2.2 * Classical.choose (Classical.choose_spec h)),
        prev.2.mul (Classical.choose_spec (Classical.choose_spec h)).2.2.1⟩
  let j_seq : ℕ → ℕ := fun k ↦ (stepRec k).1.1
  let B_seq : ℕ → ℂ → ℂ := fun k ↦ (stepRec k).1.2.1
  let P_seq : ℕ → ℂ → ℂ := fun k ↦ (stepRec k).1.2.2
  have hstep_props : ∀ k : ℕ,
      j_seq k < j_seq (k + 1) ∧
      ρ (j_seq k) < ρ (j_seq (k + 1)) ∧
      IsFiniteBlaschkeProduct (B_seq (k + 1)) ∧
      (∀ z : K, ‖(P_seq k ((ρ (j_seq (k + 1)) : ℂ) * z.1))⁻¹ - (P_seq k z.1)⁻¹‖ <
        1 / (2 * ((k : ℝ) + 2))) ∧
      (∀ z : K, ‖B_seq (k + 1) ((ρ (j_seq (k + 1)) : ℂ) * z.1) -
        (φ_seq (k + 1)).1 z / P_seq k z.1‖ < 1 / (2 * ((k : ℝ) + 2))) ∧
      ∀ w ∈ closedBall (0 : ℂ) (ρ (j_seq k)),
        ‖B_seq (k + 1) w - 1‖ < 1 / (2 : ℝ) ^ (k + 1) := fun k ↦
    Classical.choose_spec (Classical.choose_spec
      (hstep_succ k (stepRec k).1.1 (stepRec k).1.2.2 (stepRec k).2))
  have hj_mono : StrictMono j_seq := strictMono_nat_of_lt_succ fun k ↦ (hstep_props k).1
  have hρj_mono : StrictMono (fun k ↦ ρ (j_seq k)) :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep_props k).2.1
  have hB_fin : ∀ k : ℕ, IsFiniteBlaschkeProduct (B_seq k) := fun k ↦ by
    cases k with
    | zero => exact hB₀
    | succ k => exact (hstep_props k).2.2.1
  have hP_eq_prod : ∀ k w, P_seq k w = ∏ i ∈ Finset.range (k + 1), B_seq i w := fun k w ↦ by
    induction k with
    | zero => simp [P_seq, B_seq, stepRec]
    | succ k ih => rw [Finset.prod_range_succ, ← ih]; rfl
  obtain ⟨F, hF_inf, hF_lim⟩ := exists_infiniteBlaschke_limit_of_closedBall_bounds hB_fin
    (fun k ↦ (hρ_mem (j_seq k)).1.le) (hρ_lim.comp hj_mono.tendsto_atTop)
    (fun k ↦ (hstep_props k).2.2.2.2.2)
  refine ⟨F, hF_inf, ?_⟩
  rw [mem_universalRadialSeqClass_iff_forall_eps]
  refine ⟨hF_inf.mem_unitBallHInfty, fun φ hφ ↦ ?_⟩
  have hm_approx : ∀ m : ℕ, 1 ≤ m → ∀ z : K,
      ‖discExtendZero F ((ρ (j_seq m) : ℂ) * z.1) - (φ_seq m).1 z‖ ≤
        1 / ((m : ℝ) + 1) + 1 / (2 : ℝ) ^ m := by
    intro m hm1 z
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact radial_dilate_prod_approx_le hK_sub hB_fin hF_lim (fun i ↦ hρ_mem (j_seq i)) hρj_mono k
      (stepRec k).2 (hP_eq_prod k) (φ_seq (k + 1)).2 (hstep_props k).2.2.2.1
      (hstep_props k).2.2.2.2.1 (fun q _ ↦ (hstep_props q).2.2.2.2.2) z
  have hex_a : ∀ q : ℕ, ∃ a : ℕ,
      ∀ z : K, ‖(ψ_seq a).1 z - φ z‖ < 1 / ((q : ℝ) + 1) := fun q ↦ by
    have hq_pos : (0 : ℝ) < 1 / ((q : ℝ) + 1) :=
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) zero_lt_one)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hψ_dense.closure_range ▸ mem_univ
      (⟨φ, hφ⟩ : ↥(unitBallContinuousOn K))) _ hq_pos
    rw [dist_comm, Subtype.dist_eq, ContinuousMap.dist_lt_iff hq_pos] at ha
    exact ⟨a, fun z ↦ by simpa only [dist_eq_norm] using ha z⟩
  choose a_of ha_approx using hex_a
  let m_seq : ℕ → ℕ := fun q ↦
    Nat.rec (Nat.pair (a_of 0) 1) (fun q prev ↦ Nat.pair (a_of (q + 1)) (prev + 1)) q
  have hm_ge1 : ∀ q : ℕ, 1 ≤ m_seq q := by
    intro q; cases q with
    | zero => exact Nat.right_le_pair (a_of 0) 1
    | succ q => exact (Nat.le_add_left 1 (m_seq q)).trans (Nat.right_le_pair _ _)
  have hm_mono : StrictMono m_seq := strictMono_nat_of_lt_succ fun q ↦
    Nat.lt_of_succ_le (Nat.right_le_pair (a_of (q + 1)) (m_seq q + 1))
  have hφ_m_eq : ∀ q : ℕ, φ_seq (m_seq q) = ψ_seq (a_of q) := by
    intro q; cases q <;> simp [φ_seq, m_seq]
  let lam : ℕ → ℕ := fun q ↦ j_seq (m_seq q)
  have hlam_mono : StrictMono lam := hj_mono.comp hm_mono
  refine ⟨lam, hlam_mono, fun ε hε ↦ ?_⟩
  let err_m : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) + 1 / (2 : ℝ) ^ m
  have hlim_zero : Tendsto (fun q : ℕ ↦ err_m (m_seq q) + 1 / ((q : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun m : ℕ ↦ 1 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have herr : Tendsto err_m atTop (𝓝 0) := by simpa [err_m] using h1.add h2
    simpa using (herr.comp hm_mono.tendsto_atTop).add h1
  filter_upwards [hlim_zero.eventually (gt_mem_nhds hε)] with q hq z
  have h_le1 : ‖discExtendZero F ((ρ (j_seq (m_seq q)) : ℂ) * z.1) - (φ_seq (m_seq q)).1 z‖ ≤
      err_m (m_seq q) := hm_approx (m_seq q) (hm_ge1 q) z
  have h_lt2 : ‖(φ_seq (m_seq q)).1 z - φ z‖ < 1 / ((q : ℝ) + 1) := by
    rw [hφ_m_eq q]; exact ha_approx q z
  have h_tri := norm_sub_le_norm_sub_add_norm_sub
    (discExtendZero F ((ρ (lam q) : ℂ) * z.1)) ((φ_seq (m_seq q)).1 z) (φ z)
  exact h_tri.trans_lt ((add_lt_add_of_le_of_lt h_le1 h_lt2).trans hq)

/-- **Existence of an infinite Blaschke product in $\mathcal{U}_K$**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$, there exists an infinite
Blaschke product `B : C(ball (0 : ℂ) 1, ℂ)` (`Complex.IsInfiniteBlaschkeProduct B`) belonging to
the universal radial class $\mathcal{U}_K$ (`Complex.universalRadialClass K`). -/
theorem exists_infiniteBlaschkeProduct_mem_universalRadialClass {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) :
    ∃ B : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct B ∧ B ∈ universalRadialClass K := by
  obtain ⟨B, hB_inf, hB_seq⟩ := exists_infiniteBlaschkeProduct_mem_universalRadialSeqClass
    hK_sub hK_comp hK_null one_sub_inv_add_two_mem_Ioo tendsto_one_sub_inv_add_two
  exact ⟨B, hB_inf, universalRadialSeqClass_subset_universalRadialClass
    one_sub_inv_add_two_mem_Ioo tendsto_one_sub_inv_add_two hB_seq⟩

/-- **Existence of an infinite Blaschke product in $\mathcal{U}_{\{1\}}$**: there exists an
infinite Blaschke product `B : C(ball (0 : ℂ) 1, ℂ)` (`Complex.IsInfiniteBlaschkeProduct B`)
belonging to the singleton universal radial class $\mathcal{U}_{\{1\}}$
(`Complex.universalRadialClass {1}`). -/
theorem exists_infiniteBlaschkeProduct_mem_universalRadialClass_singleton_one :
    ∃ B : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct B ∧
      B ∈ universalRadialClass {(1 : ℂ)} := by
  have : NullSingletonClass (μH[1] : Measure ℂ) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  exact exists_infiniteBlaschkeProduct_mem_universalRadialClass
    (singleton_subset_iff.mpr (by simp)) isCompact_singleton (measure_singleton (1 : ℂ))

end UniversalInfiniteBlaschke

end Papers.arxiv_2511_06543
end
