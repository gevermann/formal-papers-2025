module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Hicham Zoubeir,
   "Probability measure annihilating all finite-dimensional subspaces", arXiv:2512.21664v4,
   https://arxiv.org/abs/2512.21664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2512_21664.BiorthogonalEmbedding
public import Papers.arxiv_2512_21664.PrimeFamilies
public import TauCeti.Topology.ClusterSet

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Boundary Limits and Borel Measurability of the Embedding Range

Formalizes Appendix A of `arXiv:2512.21664v4`: one-sided limits of `x_t` at `0^+`, `1^-`,
`(t^*)^-`, and `(t^*)^+`, characterization of the cluster sets `X_0`, `X_1`, `X_{t^*}`, `X_{t^*}^-`,
and `X_{t^*}^+` (both unconstrained and restricted to `(0, 1)`), countability of
`closure (Range x) \ Range x`, and Borel measurability of `Range x = banachEmbedding x '' (0, 1)` in
any Banach space `E`.

## Main declarations

- `norm_banachEmbedding_le`: norm bound `‖x_t‖ ≤ 2^{-(f_1(t) - 1)}`.
- `tendsto_banachEmbedding_nhdsGT_zero`: `x_t → 0` as `t → 0^+`.
- `banachEmbeddingOneLeft`: left limit `∑_{u ≥ 1} 2^{-2^u} x_{2^u}` at `t = 1`.
- `tendsto_banachEmbedding_nhdsLT_one`: `x_t → banachEmbeddingOneLeft x` as `t → 1^-`.
- `tendsto_banachEmbedding_nhdsLE`: left-continuity `x_s → x_t` as `s → t^-` on `(0, 1)`.
- `banachEmbeddingRightLimit`: right limit `x_{(t^*)^+}` for `t* ∈ (0, 1)`.
- `tendsto_banachEmbedding_nhdsGT`: `x_s → banachEmbeddingRightLimit x ht` as `s → (t^*)^+`.
- `banachEmbeddingRightLimit_half_eq`: right-continuity `x_{(1/2)^+} = x_{1/2}` at `t* = 1 / 2`.
- `clusterSetWithin`: cluster set operator delegating to `TauCeti.clusterSetOn`, with sequential
  characterization `mem_clusterSetWithin_iff` and singleton evaluations on full/one-sided and
  `(0, 1)`-restricted domains.
- `countable_closure_image_banachEmbedding_sdiff`: countability of `closure (Range x) \ Range x`.
- `exists_isClosed_countable_sdiff_eq_image_banachEmbedding`: topological representation
  `Range(x) = F \ C` with `F` closed and `C` countable.
- `measurableSet_image_banachEmbedding`: Borel measurability of `banachEmbedding x '' (0, 1)`.

## Source correspondence

- `article.tex:198-236` (`arXiv:2512.21664v4`, Appendix A: one-sided limits, cluster sets,
  countability of the closure remainder, and Borel measurability of `Range(x)`).

## Formalization notes

- In `arXiv:2512.21664v4`, `article.tex:225`, `X_{t^*} = {x_{t^*}}` is a typographical slip for
  `X_{t^*}^- = {x_{t^*}}`, and at `article.tex:235`, `X_{(t^*)^-} = {x_{t^*}} ⊆ Range(x)` does not
  contribute to `closure (Range x) \ Range x`.
- In `arXiv:2512.21664v4`, `article.tex:229`, the strict inequality `f_u(t*)^- < f_u(t*)` fails at
  `t* = 1 / 2 ∈ S`, where `banachEmbeddingRightLimit_half_eq` shows `x_{(1/2)^+} = x_{1/2}`.
-/

namespace Papers.arxiv_2512_21664

open Filter MeasureTheory Set Topology

public section

section Limits

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma primeProdSeq_one_add_le (u : ℕ) (t : ℝ) :
    primeProdSeq 1 t + u ≤ primeProdSeq (u + 1) t := by
  induction u with
  | zero => simp
  | succ u ih =>
    change primeProdSeq 1 t + (u + 1) ≤ primeProdSeq (u + 2) t
    have hlt : primeProdSeq (u + 1) t < primeProdSeq (u + 2) t :=
      (primeProdSeq_strictMono t) (Nat.lt_succ_self (u + 1))
    omega

/-- Norm bound `‖x_t‖ ≤ (1/2)^(f_1(t) - 1)` when `‖x n‖ = 1`. -/
theorem norm_banachEmbedding_le {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) (t : ℝ) :
    ‖banachEmbedding (𝕜 := 𝕜) x t‖ ≤ ((2 : ℝ)⁻¹) ^ (primeProdSeq 1 t - 1) := by
  have hterm : ∀ u : ℕ,
      ‖((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t)‖ ≤
        ((2 : ℝ)⁻¹) ^ primeProdSeq 1 t * ((2 : ℝ)⁻¹) ^ u := by
    intro u
    rw [norm_smul, hx, mul_one, norm_inv, norm_pow, RCLike.norm_ofNat, ← inv_pow, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (primeProdSeq_one_add_le u t)
  have hgeom : Summable (fun u : ℕ ↦ ((2 : ℝ)⁻¹) ^ primeProdSeq 1 t * ((2 : ℝ)⁻¹) ^ u) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_norm : Summable (fun u : ℕ ↦
      ‖((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  have hle : ‖banachEmbedding (𝕜 := 𝕜) x t‖ ≤
      ∑' u : ℕ, ((2 : ℝ)⁻¹) ^ primeProdSeq 1 t * ((2 : ℝ)⁻¹) ^ u := by
    rw [banachEmbedding_def]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans (Summable.tsum_le_tsum hterm hsum_norm hgeom)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  have hpos : 1 ≤ primeProdSeq 1 t :=
    le_trans (by decide : 1 ≤ 2 ^ 1) (two_pow_le_primeProdSeq 1 t)
  have hpow : ((2 : ℝ)⁻¹) ^ primeProdSeq 1 t * (1 - (2 : ℝ)⁻¹)⁻¹ =
      ((2 : ℝ)⁻¹) ^ (primeProdSeq 1 t - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, primeProdSeq 1 t = k + 1 := ⟨primeProdSeq 1 t - 1,
      (Nat.sub_add_cancel hpos).symm⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  rwa [hpow] at hle

/-- As `t → 0⁺`, `x_t → 0`. -/
theorem tendsto_banachEmbedding_nhdsGT_zero {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    Tendsto (banachEmbedding (𝕜 := 𝕜) x) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hsub1 : Tendsto (fun t : ℝ ↦ primeProdSeq 1 t - 1) (nhdsWithin 0 (Ioi 0)) atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [tendsto_atTop.mp tendsto_primeProdSeq_one_nhdsGT_zero (N + 1)] with t ht
    omega
  have hbound : Tendsto (fun t : ℝ ↦ ((2 : ℝ)⁻¹) ^ (primeProdSeq 1 t - 1))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsub1
  exact squeeze_zero_norm (fun t ↦ norm_banachEmbedding_le (𝕜 := 𝕜) hx t) hbound

private lemma tendsto_banachEmbedding_of_eventuallyEq [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) (𝓕 : Filter ℝ) (c : ℕ → ℕ)
    (hc : ∀ u : ℕ, ∀ᶠ s in 𝓕, primeProdSeq (u + 1) s = c u) :
    Tendsto (banachEmbedding (𝕜 := 𝕜) x) 𝓕
      (𝓝 (∑' u : ℕ, ((2 : 𝕜) ^ c u)⁻¹ • x (c u))) := by
  have hgeom : Summable (fun u : ℕ ↦ ((2 : ℝ)⁻¹) ^ (u + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  have heq : banachEmbedding (𝕜 := 𝕜) x = fun s : ℝ ↦
      ∑' u : ℕ, ((2 : 𝕜) ^ primeProdSeq (u + 1) s)⁻¹ • x (primeProdSeq (u + 1) s) := by
    ext s
    exact banachEmbedding_def (𝕜 := 𝕜) x s
  rw [heq]
  refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓕)
    (bound := fun u : ℕ ↦ ((2 : ℝ)⁻¹) ^ (u + 1)) hgeom ?_ ?_
  · intro u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc u] with s hs
    simp [hs]
  · exact Eventually.of_forall fun s u ↦ norm_banachEmbedding_term_le (𝕜 := 𝕜) hx s u

/-- The left limit `x_{1^-} = ∑_{u=0}^∞ 2^{-2^{u+1}} x_{2^{u+1}}` at `t = 1`. -/
noncomputable def banachEmbeddingOneLeft (x : ℕ → E) : E :=
  ∑' u : ℕ, ((2 : 𝕜) ^ (2 ^ (u + 1)))⁻¹ • x (2 ^ (u + 1))

/-- As `t → 1⁻`, `x_t → banachEmbeddingOneLeft x`. -/
theorem tendsto_banachEmbedding_nhdsLT_one [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    Tendsto (banachEmbedding (𝕜 := 𝕜) x) (nhdsWithin 1 (Iio 1))
      (𝓝 (banachEmbeddingOneLeft (𝕜 := 𝕜) x)) :=
  tendsto_banachEmbedding_of_eventuallyEq (𝕜 := 𝕜) hx (nhdsWithin 1 (Iio 1))
    (fun u ↦ 2 ^ (u + 1))
    (fun u ↦ eventuallyEq_primeProdSeq_nhdsLT_one (Nat.succ_le_succ (Nat.zero_le u)))

/-- For every `t* ∈ (0, 1)`, `t ↦ x_t` is left-continuous at `t*`. -/
theorem tendsto_banachEmbedding_nhdsLE [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (banachEmbedding (𝕜 := 𝕜) x) (nhdsWithin t (Iic t))
      (𝓝 (banachEmbedding (𝕜 := 𝕜) x t)) := by
  rw [banachEmbedding_def (𝕜 := 𝕜) x t]
  exact tendsto_banachEmbedding_of_eventuallyEq (𝕜 := 𝕜) hx (nhdsWithin t (Iic t))
    (fun u ↦ primeProdSeq (u + 1) t) (fun u ↦ eventuallyEq_primeProdSeq_nhdsLE ht (u + 1))

private noncomputable def rightLimitProdSeq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℕ) : ℕ :=
  Classical.choose (exists_rightLimit_primeProdSeq ht (u + 1))

private lemma eventuallyEq_rightLimitProdSeq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℕ) :
    ∀ᶠ s in nhdsWithin t (Ioi t), primeProdSeq (u + 1) s = rightLimitProdSeq ht u :=
  (Classical.choose_spec (exists_rightLimit_primeProdSeq ht (u + 1))).2

/-- The right limit `x_{(t^*)^+}` at `t* ∈ (0, 1)`. -/
noncomputable def banachEmbeddingRightLimit (x : ℕ → E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : E :=
  ∑' u : ℕ, ((2 : 𝕜) ^ rightLimitProdSeq ht u)⁻¹ • x (rightLimitProdSeq ht u)

/-- For every `t* ∈ (0, 1)`, `x_s → banachEmbeddingRightLimit x ht` as `s → (t^*)^+`. -/
theorem tendsto_banachEmbedding_nhdsGT [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (banachEmbedding (𝕜 := 𝕜) x) (nhdsWithin t (Ioi t))
      (𝓝 (banachEmbeddingRightLimit (𝕜 := 𝕜) x ht)) :=
  tendsto_banachEmbedding_of_eventuallyEq (𝕜 := 𝕜) hx (nhdsWithin t (Ioi t))
    (rightLimitProdSeq ht) (eventuallyEq_rightLimitProdSeq ht)

/-- At `t* = 1 / 2 ∈ S`, the right limit `x_{(1/2)^+}` coincides with `x_{1/2}`. -/
theorem banachEmbeddingRightLimit_half_eq [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1)
    (hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩) :
    banachEmbeddingRightLimit (𝕜 := 𝕜) x hmem = banachEmbedding (𝕜 := 𝕜) x (1 / 2) := by
  have htend : Tendsto (banachEmbedding (𝕜 := 𝕜) x)
      (nhdsWithin (1 / 2 : ℝ) (Ioi (1 / 2 : ℝ)))
      (𝓝 (banachEmbedding (𝕜 := 𝕜) x (1 / 2))) := by
    rw [banachEmbedding_def (𝕜 := 𝕜) x (1 / 2)]
    exact tendsto_banachEmbedding_of_eventuallyEq (𝕜 := 𝕜) hx
      (nhdsWithin (1 / 2 : ℝ) (Ioi (1 / 2 : ℝ)))
      (fun u ↦ primeProdSeq (u + 1) (1 / 2))
      (fun u ↦ (eventuallyEq_primeProdSeq_at_half (u + 1)).filter_mono nhdsWithin_le_nhds)
  exact tendsto_nhds_unique (tendsto_banachEmbedding_nhdsGT (𝕜 := 𝕜) hx hmem) htend

end Limits

section ClusterSets

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The cluster set of `f : ℝ → E` at `t₀` along `s ⊆ ℝ`, defined via the canonical
`TauCeti.clusterSetOn` operator. -/
public abbrev clusterSetWithin (f : ℝ → E) (t₀ : ℝ) (s : Set ℝ) : Set E :=
  TauCeti.clusterSetOn f s t₀

/-- Sequential characterization of `clusterSetWithin f t₀ s` matching Appendix A of
`arXiv:2512.21664v4`: `l ∈ clusterSetWithin f t₀ s` iff for every `m ≥ 1` and `η > 0`, there exists
`t ∈ (t₀ - η, t₀ + η) ∩ s` with `‖f t - l‖ ≤ 1 / m`. -/
theorem mem_clusterSetWithin_iff {f : ℝ → E} {t₀ : ℝ} {s : Set ℝ} {l : E} :
    l ∈ clusterSetWithin f t₀ s ↔
      ∀ m : ℕ, 1 ≤ m → ∀ η : ℝ, 0 < η →
        ∃ t ∈ Ioo (t₀ - η) (t₀ + η) ∩ s, ‖f t - l‖ ≤ (m : ℝ)⁻¹ := by
  rw [TauCeti.mem_clusterSetOn_iff_forall_exists]
  constructor
  · intro h m hm η hη
    have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm))
    obtain ⟨t, hts, ht_dist, hft_dist⟩ := h (m : ℝ)⁻¹ hm_pos η hη
    rw [Real.dist_eq, abs_lt] at ht_dist
    rw [dist_eq_norm] at hft_dist
    exact ⟨t, ⟨⟨by linarith [ht_dist.1], by linarith [ht_dist.2]⟩, hts⟩, hft_dist.le⟩
  · intro h ε hε δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ⟨ht_ioo, hts⟩, hft_le⟩ := h (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) δ hδ
    refine ⟨t, hts, ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩
    · rw [dist_eq_norm]
      have hk' : ((k + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hk
      exact hft_le.trans_lt hk'

/-- Whenever `f` tends to `y` along a nontrivial filter `nhdsWithin t₀ s`, its cluster set
equals `{y}`. -/
theorem clusterSetWithin_eq_singleton_of_tendsto {f : ℝ → E} {t₀ : ℝ} {s : Set ℝ} {y : E}
    [hne : (nhdsWithin t₀ s).NeBot] (htend : Tendsto f (nhdsWithin t₀ s) (𝓝 y)) :
    clusterSetWithin f t₀ s = {y} :=
  TauCeti.clusterSetOn_eq_singleton_of_tendsto (mem_closure_iff_nhdsWithin_neBot.mpr hne) htend

/-- At `t* ∈ (0, 1) \ S`, the cluster set `X_{t^*}` equals `{x_{t^*}}`. -/
theorem clusterSetWithin_eq_singleton_of_notMem_discontinuitySet [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t univ = {banachEmbedding (𝕜 := 𝕜) x t} := by
  have htend : Tendsto (banachEmbedding (𝕜 := 𝕜) x) (nhdsWithin t univ)
      (𝓝 (banachEmbedding (𝕜 := 𝕜) x t)) := by
    rw [nhdsWithin_univ]
    exact (continuousAt_banachEmbedding (𝕜 := 𝕜) hx ht).tendsto
  have hne : (nhdsWithin t univ).NeBot := by
    rw [nhdsWithin_univ]
    infer_instance
  exact @clusterSetWithin_eq_singleton_of_tendsto _ _ _ _ _ _ hne htend

/-- At `0`, the right cluster set `X_0` equals `{0}`. -/
theorem clusterSetWithin_zero_eq_singleton {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 0 (Ioi 0) = {0} :=
  clusterSetWithin_eq_singleton_of_tendsto (tendsto_banachEmbedding_nhdsGT_zero (𝕜 := 𝕜) hx)

/-- At `1`, the left cluster set `X_1` equals `{x_{1^-}}`. -/
theorem clusterSetWithin_one_eq_singleton [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 1 (Iio 1) = {banachEmbeddingOneLeft (𝕜 := 𝕜) x} :=
  clusterSetWithin_eq_singleton_of_tendsto (tendsto_banachEmbedding_nhdsLT_one (𝕜 := 𝕜) hx)

/-- At `t* ∈ (0, 1)`, the left cluster set `X_{t^*}^-` equals `{x_{t^*}}`. -/
theorem clusterSetWithin_left_eq_singleton [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Iio t) = {banachEmbedding (𝕜 := 𝕜) x t} :=
  clusterSetWithin_eq_singleton_of_tendsto
    ((tendsto_banachEmbedding_nhdsLE (𝕜 := 𝕜) hx ht).mono_left
      (nhdsWithin_mono t Iio_subset_Iic_self))

/-- At `t* ∈ (0, 1)`, the right cluster set `X_{t^*}^+` equals `{x_{(t^*)^+}}`. -/
theorem clusterSetWithin_right_eq_singleton [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioi t) =
      {banachEmbeddingRightLimit (𝕜 := 𝕜) x ht} :=
  clusterSetWithin_eq_singleton_of_tendsto (tendsto_banachEmbedding_nhdsGT (𝕜 := 𝕜) hx ht)

/-- At `t* ∈ (0, 1) \ S`, the domain-restricted cluster set along `(0, 1)` equals `{x_{t^*}}`. -/
theorem clusterSetWithin_Ioo_eq_singleton_of_notMem_discontinuitySet [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo (0 : ℝ) 1) =
      {banachEmbedding (𝕜 := 𝕜) x t} := by
  dsimp only [clusterSetWithin]
  rw [← univ_inter (Ioo (0 : ℝ) 1),
    TauCeti.clusterSetOn_inter_of_mem_nhds (isOpen_Ioo.mem_nhds ht.1)]
  exact clusterSetWithin_eq_singleton_of_notMem_discontinuitySet (𝕜 := 𝕜) hx ht

/-- At `0`, the domain-restricted cluster set along `(0, 1)` equals `{0}`. -/
theorem clusterSetWithin_Ioo_zero_eq_singleton {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 0 (Ioo (0 : ℝ) 1) = {0} := by
  have hne : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    infer_instance
  refine clusterSetWithin_eq_singleton_of_tendsto ?_
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  exact tendsto_banachEmbedding_nhdsGT_zero (𝕜 := 𝕜) hx

/-- At `1`, the domain-restricted cluster set along `(0, 1)` equals `{x_{1^-}}`. -/
theorem clusterSetWithin_Ioo_one_eq_singleton [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 1 (Ioo (0 : ℝ) 1) =
      {banachEmbeddingOneLeft (𝕜 := 𝕜) x} := by
  have hne : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    infer_instance
  refine clusterSetWithin_eq_singleton_of_tendsto ?_
  rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
  exact tendsto_banachEmbedding_nhdsLT_one (𝕜 := 𝕜) hx

/-- At `t* ∈ (0, 1)`, the domain-restricted left cluster set along `(0, t*)` equals
`{x_{t^*}}`. -/
theorem clusterSetWithin_Ioo_left_eq_singleton [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo (0 : ℝ) 1 ∩ Iio t) =
      {banachEmbedding (𝕜 := 𝕜) x t} := by
  dsimp only [clusterSetWithin]
  rw [inter_comm, TauCeti.clusterSetOn_inter_of_mem_nhds (isOpen_Ioo.mem_nhds ht)]
  exact clusterSetWithin_left_eq_singleton (𝕜 := 𝕜) hx ht

/-- At `t* ∈ (0, 1)`, the domain-restricted right cluster set along `(t*, 1)` equals
`{x_{(t^*)^+}}`. -/
theorem clusterSetWithin_Ioo_right_eq_singleton [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo (0 : ℝ) 1 ∩ Ioi t) =
      {banachEmbeddingRightLimit (𝕜 := 𝕜) x ht} := by
  dsimp only [clusterSetWithin]
  rw [inter_comm, TauCeti.clusterSetOn_inter_of_mem_nhds (isOpen_Ioo.mem_nhds ht)]
  exact clusterSetWithin_right_eq_singleton (𝕜 := 𝕜) hx ht

end ClusterSets

section Measurability

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every point of `closure (Range x) \ Range x` lies in
`{0, x_{1^-}} ∪ {x_{(t^*)^+} | t* ∈ S}`. -/
theorem closure_image_banachEmbedding_sdiff_subset [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) :
    closure (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) \
        (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) ⊆
      {0, banachEmbeddingOneLeft (𝕜 := 𝕜) x} ∪
        ⋃ (t : ℝ) (ht : t ∈ discontinuitySet),
          {banachEmbeddingRightLimit (𝕜 := 𝕜) x (discontinuitySet_subset_Ioo ht)} := by
  rintro l ⟨hl_cl, hl_notMem⟩
  rw [mem_closure_iff_seq_limit] at hl_cl
  obtain ⟨u, hu_mem, hu_tendsto⟩ := hl_cl
  choose t ht_ioo ht_eq using hu_mem
  have ht_icc : ∀ n, t n ∈ Icc (0 : ℝ) 1 := fun n ↦ Ioo_subset_Icc_self (ht_ioo n)
  obtain ⟨tStar, htStar_icc, φ, hφ_mono, hφ_tendsto⟩ := isCompact_Icc.tendsto_subseq ht_icc
  have huφ_tendsto : Tendsto (fun n ↦ banachEmbedding (𝕜 := 𝕜) x (t (φ n))) atTop (𝓝 l) := by
    have hfun : (fun n ↦ banachEmbedding (𝕜 := 𝕜) x (t (φ n))) = u ∘ φ := by
      ext n
      exact ht_eq (φ n)
    rw [hfun]
    exact hu_tendsto.comp hφ_mono.tendsto_atTop
  rcases eq_or_lt_of_le htStar_icc.1 with rfl | htStar_pos
  · left
    left
    have hgt : Tendsto (t ∘ φ) atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tendsto
        (Eventually.of_forall fun n ↦ (ht_ioo (φ n)).1)
    exact tendsto_nhds_unique huφ_tendsto
      ((tendsto_banachEmbedding_nhdsGT_zero (𝕜 := 𝕜) hx).comp hgt)
  · rcases eq_or_lt_of_le htStar_icc.2 with rfl | htStar_lt1
    · left
      right
      have hlt : Tendsto (t ∘ φ) atTop (nhdsWithin 1 (Iio 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tendsto
          (Eventually.of_forall fun n ↦ (ht_ioo (φ n)).2)
      exact tendsto_nhds_unique huφ_tendsto
        ((tendsto_banachEmbedding_nhdsLT_one (𝕜 := 𝕜) hx).comp hlt)
    · have htStar_ioo : tStar ∈ Ioo (0 : ℝ) 1 := ⟨htStar_pos, htStar_lt1⟩
      by_cases htStar_S : tStar ∈ discontinuitySet
      · right
        have huniv : ({n : ℕ | t (φ n) = tStar} ∪ {n : ℕ | t (φ n) < tStar} ∪
            {n : ℕ | tStar < t (φ n)}).Infinite := by
          have heq : {n : ℕ | t (φ n) = tStar} ∪ {n : ℕ | t (φ n) < tStar} ∪
              {n : ℕ | tStar < t (φ n)} = univ := by
            ext n
            simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
            rcases lt_trichotomy (t (φ n)) tStar with hlt | heq | hgt
            · exact Or.inl (Or.inr hlt)
            · exact Or.inl (Or.inl heq)
            · exact Or.inr hgt
          rw [heq]
          exact infinite_univ
        rw [infinite_union, infinite_union] at huniv
        rcases huniv with (heq_inf | hlt_inf) | hgt_inf
        · have hψ_mono : StrictMono (Nat.nth (· ∈ {n : ℕ | t (φ n) = tStar})) :=
            Nat.nth_strictMono heq_inf
          have hψ_mem : ∀ n, t (φ (Nat.nth (· ∈ {n : ℕ | t (φ n) = tStar}) n)) = tStar :=
            fun n ↦ Nat.nth_mem_of_infinite heq_inf n
          have hl_eq : l = banachEmbedding (𝕜 := 𝕜) x tStar := by
            have hconst :
                (fun n ↦ banachEmbedding (𝕜 := 𝕜) x
                  (t (φ (Nat.nth (· ∈ {n : ℕ | t (φ n) = tStar}) n)))) =
                fun _ ↦ banachEmbedding (𝕜 := 𝕜) x tStar := by
              ext n
              rw [hψ_mem n]
            have h1 := huφ_tendsto.comp hψ_mono.tendsto_atTop
            rw [Function.comp_def, hconst] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
          exact (hl_notMem ⟨tStar, htStar_ioo, hl_eq.symm⟩).elim
        · have hψ_mono : StrictMono (Nat.nth (· ∈ {n : ℕ | t (φ n) < tStar})) :=
            Nat.nth_strictMono hlt_inf
          have hψ_mem : ∀ n, t (φ (Nat.nth (· ∈ {n : ℕ | t (φ n) < tStar}) n)) < tStar :=
            fun n ↦ Nat.nth_mem_of_infinite hlt_inf n
          let ψ := Nat.nth (· ∈ {n : ℕ | t (φ n) < tStar})
          have hle : Tendsto (t ∘ φ ∘ ψ) atTop (nhdsWithin tStar (Iic tStar)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hφ_tendsto.comp hψ_mono.tendsto_atTop)
              (Eventually.of_forall fun n ↦ (hψ_mem n).le)
          have hl_eq : l = banachEmbedding (𝕜 := 𝕜) x tStar :=
            tendsto_nhds_unique (huφ_tendsto.comp hψ_mono.tendsto_atTop)
              ((tendsto_banachEmbedding_nhdsLE (𝕜 := 𝕜) hx htStar_ioo).comp hle)
          exact (hl_notMem ⟨tStar, htStar_ioo, hl_eq.symm⟩).elim
        · have hψ_mono : StrictMono (Nat.nth (· ∈ {n : ℕ | tStar < t (φ n)})) :=
            Nat.nth_strictMono hgt_inf
          have hψ_mem : ∀ n, tStar < t (φ (Nat.nth (· ∈ {n : ℕ | tStar < t (φ n)}) n)) :=
            fun n ↦ Nat.nth_mem_of_infinite hgt_inf n
          let ψ := Nat.nth (· ∈ {n : ℕ | tStar < t (φ n)})
          have hgt : Tendsto (t ∘ φ ∘ ψ) atTop (nhdsWithin tStar (Ioi tStar)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hφ_tendsto.comp hψ_mono.tendsto_atTop)
              (Eventually.of_forall fun n ↦ hψ_mem n)
          have hl_eq : l = banachEmbeddingRightLimit (𝕜 := 𝕜) x
              (discontinuitySet_subset_Ioo htStar_S) :=
            tendsto_nhds_unique (huφ_tendsto.comp hψ_mono.tendsto_atTop)
              ((tendsto_banachEmbedding_nhdsGT (𝕜 := 𝕜) hx
                (discontinuitySet_subset_Ioo htStar_S)).comp hgt)
          exact mem_iUnion₂.mpr ⟨tStar, htStar_S, hl_eq⟩
      · have hl_eq : l = banachEmbedding (𝕜 := 𝕜) x tStar :=
          tendsto_nhds_unique huφ_tendsto
            ((continuousAt_banachEmbedding (𝕜 := 𝕜) hx ⟨htStar_ioo, htStar_S⟩).tendsto.comp
              hφ_tendsto)
        exact (hl_notMem ⟨tStar, htStar_ioo, hl_eq.symm⟩).elim

/-- `closure (Range x) \ Range x` is countable. -/
theorem countable_closure_image_banachEmbedding_sdiff [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) :
    (closure (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) \
      (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1)).Countable := by
  have hpair : ({0, banachEmbeddingOneLeft (𝕜 := 𝕜) x} : Set E).Finite :=
    Set.toFinite _
  exact (hpair.countable.union
    (countable_discontinuitySet.biUnion fun _ ht ↦
      Set.countable_singleton (banachEmbeddingRightLimit (𝕜 := 𝕜) x
        (discontinuitySet_subset_Ioo ht)))).mono
    (closure_image_banachEmbedding_sdiff_subset (𝕜 := 𝕜) hx)

/-- Strong topological representation (`arXiv:2512.21664v4`, Appendix A, `article.tex:200`):
`Range(x) = F \ C` for a closed set `F` and a countable set `C`. -/
theorem exists_isClosed_countable_sdiff_eq_image_banachEmbedding [CompleteSpace E]
    {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    ∃ F C : Set E, IsClosed F ∧ C.Countable ∧ C ⊆ F ∧
      banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1 = F \ C :=
  ⟨closure (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1),
    closure (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) \
      (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1),
    isClosed_closure, countable_closure_image_banachEmbedding_sdiff (𝕜 := 𝕜) hx,
    sdiff_subset, (sdiff_sdiff_eq_self subset_closure).symm⟩

/-- The image `Range x = banachEmbedding x '' (0, 1)` is a Borel measurable subset of `E`. -/
theorem measurableSet_image_banachEmbedding [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    MeasurableSet (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) := by
  obtain ⟨F, C, hF, hC, -, heq⟩ :=
    exists_isClosed_countable_sdiff_eq_image_banachEmbedding (𝕜 := 𝕜) hx
  rw [heq]
  exact hF.measurableSet.diff hC.measurableSet

end Measurability

end

end Papers.arxiv_2512_21664
