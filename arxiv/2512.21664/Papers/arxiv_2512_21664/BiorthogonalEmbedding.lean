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

public import PaperLib.Analysis.LocallyConvex.BiorthogonalSequence
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Papers.arxiv_2512_21664.PrimeFamilies

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Biorthogonal Sequences and Continuum Linearly Independent Embedding

Recalls the Hahn-Banach / Gram-Schmidt construction of a normalized biorthogonal sequence
`(x_j, x_j^*)_{j ∈ ℕ}` in an infinite-dimensional Banach space `E` over `𝕜` (`ℝ` or `ℂ`) from
`PaperLib.Analysis.LocallyConvex.BiorthogonalSequence`, together with the embedding
`x_t = ∑_{u ≥ 1} x_{f_u(t)} / 2^{f_u(t)} = ∑_{j ∈ N_t} x_j / 2^j`, its linear independence,
injectivity, continuum cardinality, continuity on `(0, 1) \ S` and at `1 / 2`, and Borel
measurability from Section 2 (Second part) of `arXiv:2512.21664v4`.

## Main declarations

- `exists_norm_one_biorthogonal_seq`: existence of `(x_n, x_n^*)` with `‖x_n‖ = 1`,
  `x_m^*(x_n) = 0` for `m ≠ n`, and `x_n^*(x_n) ≠ 0` in any infinite-dimensional normed space
  (recalled from `PaperLib.Analysis.LocallyConvex.BiorthogonalSequence`).
- `banachEmbedding`: the map `t ↦ ∑' u : ℕ, 2^(-f_{u+1}(t)) • x (f_{u+1}(t))` from `ℝ` to `E`.
- `banachEmbedding_eq_tsum_primeProdSet`: equivalence with `∑' j : primeProdSet t, 2^(-j) • x j`.
- `linearIndependent_banachEmbedding`: linear independence of `(x_t)_{t ∈ (0, 1)}` over `𝕜`.
- `injective_banachEmbedding`: injectivity of `t ↦ x_t` on `(0, 1)`.
- `card_image_banachEmbedding`: the image `x '' (0, 1)` has cardinality of the continuum `𝔠`.
- `continuousAt_banachEmbedding`: continuity at every `t* ∈ (0, 1) \ S`.
- `continuousAt_banachEmbedding_half`: continuity at `t* = 1 / 2 ∈ S`.
- `measurable_banachEmbedding`: Borel measurability of `banachEmbedding x : ℝ → E`.

## Source correspondence

- `article.tex:177-187` (Section 2, Second part: biorthogonal sequence, `x_t`, linear independence,
  continuum cardinality, continuity off `S` and at `1 / 2`, and Borel measurability).

## Formalization notes

- None in this module.
-/

namespace Papers.arxiv_2512_21664

open Cardinal Filter MeasureTheory Set Topology

public section

section Biorthogonal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every infinite-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) admits a sequence
`(x_n, x_n^*)_{n ∈ ℕ}` of unit vectors and continuous linear functionals satisfying
`x_m^*(x_n) = 0` for `m ≠ n` and `x_n^*(x_n) ≠ 0`. -/
theorem exists_norm_one_biorthogonal_seq (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (xStar : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖x n‖ = 1) ∧ (∀ m n, m ≠ n → xStar m (x n) = 0) ∧ (∀ n, xStar n (x n) ≠ 0) :=
  NormedSpace.exists_norm_one_biorthogonal_seq hinf

end Biorthogonal

section Embedding

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The series map `x_t = ∑_{u=0}^∞ 2^{-f_{u+1}(t)} x_{f_{u+1}(t)} : ℝ → E`. -/
noncomputable def banachEmbedding (x : ℕ → E) (t : ℝ) : E :=
  ∑' u : ℕ, ((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t)

theorem banachEmbedding_def (x : ℕ → E) (t : ℝ) :
    banachEmbedding (𝕜 := 𝕜) x t =
      ∑' u : ℕ, ((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t) := by
  unfold banachEmbedding
  rfl

/-- Norm bound `‖2^{-f_{u+1}(t)} x_{f_{u+1}(t)}‖ ≤ (1/2)^{u+1}` when `‖x n‖ = 1`. -/
theorem norm_banachEmbedding_term_le {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) (t : ℝ) (u : ℕ) :
    ‖((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t)‖ ≤
      ((2 : ℝ)⁻¹) ^ (u + 1) := by
  rw [norm_smul, hx, mul_one, norm_inv, norm_pow, RCLike.norm_ofNat, ← inv_pow]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  exact (Nat.lt_two_pow_self.le).trans (two_pow_le_primeProdSeq (u + 1) t)

/-- The defining series of `banachEmbedding x t` is summable in a Banach space. -/
theorem summable_banachEmbedding [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) (t : ℝ) :
    Summable (fun u : ℕ ↦ ((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t)) := by
  have hgeom : Summable (fun u : ℕ ↦ ((2 : ℝ)⁻¹) ^ (u + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  exact Summable.of_norm_bounded hgeom (norm_banachEmbedding_term_le (𝕜 := 𝕜) hx t)

private noncomputable def primeProdEquiv (t : ℝ) : ℕ ≃ primeProdSet t where
  toFun u := ⟨primeProdSeq (u + 1) t,
    primeProdSeq_mem_primeProdSet (Nat.succ_le_succ (Nat.zero_le u)) t⟩
  invFun m := Classical.choose (mem_primeProdSet_iff.mp m.2) - 1
  left_inv u := by
    have hm := primeProdSeq_mem_primeProdSet (Nat.succ_le_succ (Nat.zero_le u)) t
    have hspec := Classical.choose_spec (mem_primeProdSet_iff.mp hm)
    have heq : Classical.choose (mem_primeProdSet_iff.mp hm) = u + 1 :=
      (primeProdSeq_strictMono t).injective hspec.2
    dsimp only
    rw [heq]
    omega
  right_inv m := by
    have hspec := Classical.choose_spec (mem_primeProdSet_iff.mp m.2)
    ext
    dsimp only
    rw [Nat.sub_add_cancel hspec.1]
    exact hspec.2

/-- Alternative representation `x_t = ∑_{j ∈ N_t} x_j / 2^j`. -/
theorem banachEmbedding_eq_tsum_primeProdSet (x : ℕ → E) (t : ℝ) :
    banachEmbedding (𝕜 := 𝕜) x t =
      ∑' m : primeProdSet t, ((2 : 𝕜) ^ (m : ℕ))⁻¹ • x m := by
  rw [banachEmbedding_def]
  exact (primeProdEquiv t).tsum_eq (fun m : primeProdSet t ↦ ((2 : 𝕜) ^ (m : ℕ))⁻¹ • x m)

/-- Summability over `ℕ` of the indicator series `(N_t).indicator (fun j ↦ 2^{-j} • x_j)`. -/
theorem summable_indicator_primeProdSet [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    (t : ℝ) :
    Summable ((primeProdSet t).indicator (fun j : ℕ ↦ ((2 : 𝕜) ^ j)⁻¹ • x j)) := by
  rw [← summable_subtype_iff_indicator]
  exact (primeProdEquiv t).summable_iff.mp (summable_banachEmbedding (𝕜 := 𝕜) hx t)

/-- Applying `x_j^*` to `x_t` extracts `2^{-j} x_j^*(x_j)` when `j ∈ N_t`. -/
theorem apply_dual_banachEmbedding_of_mem [CompleteSpace E] {x : ℕ → E}
    {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) {j : ℕ} {t : ℝ}
    (hj : j ∈ primeProdSet t) :
    xStar j (banachEmbedding (𝕜 := 𝕜) x t) = ((2 : 𝕜) ^ j)⁻¹ * xStar j (x j) := by
  rw [banachEmbedding_eq_tsum_primeProdSet (𝕜 := 𝕜),
    tsum_subtype (primeProdSet t) (fun m : ℕ ↦ ((2 : 𝕜) ^ m)⁻¹ • x m),
    ContinuousLinearMap.map_tsum (xStar j) (summable_indicator_primeProdSet (𝕜 := 𝕜) hx t),
    tsum_eq_single j]
  · simp [hj, map_smul, smul_eq_mul]
  · intro m hmj
    by_cases hm : m ∈ primeProdSet t
    · simp [hm, map_smul, smul_eq_mul, hxStar_ne j m hmj.symm]
    · simp [hm]

/-- Applying `x_j^*` to `x_t` yields `0` when `j ∉ N_t`. -/
theorem apply_dual_banachEmbedding_of_notMem [CompleteSpace E] {x : ℕ → E}
    {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) {j : ℕ} {t : ℝ}
    (hj : j ∉ primeProdSet t) :
    xStar j (banachEmbedding (𝕜 := 𝕜) x t) = 0 := by
  rw [banachEmbedding_eq_tsum_primeProdSet (𝕜 := 𝕜),
    tsum_subtype (primeProdSet t) (fun m : ℕ ↦ ((2 : 𝕜) ^ m)⁻¹ • x m),
    ContinuousLinearMap.map_tsum (xStar j) (summable_indicator_primeProdSet (𝕜 := 𝕜) hx t),
    tsum_eq_single j]
  · simp [hj]
  · intro m hmj
    by_cases hm : m ∈ primeProdSet t
    · simp [hm, map_smul, smul_eq_mul, hxStar_ne j m hmj.symm]
    · simp [hm]

/-- The continuum-indexed family `(x_t)_{t ∈ (0, 1)}` is linearly independent over `𝕜`. -/
theorem linearIndependent_banachEmbedding [CompleteSpace E] {x : ℕ → E}
    {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) (hxStar_diag : ∀ n, xStar n (x n) ≠ 0) :
    LinearIndependent 𝕜 (fun t : Ioo (0 : ℝ) 1 ↦ banachEmbedding (𝕜 := 𝕜) x t) := by
  rw [linearIndependent_iff']
  intro s g hsum t₀ ht₀
  have hfin_union : (⋃ t ∈ s.erase t₀, (primeProdSet t₀.1 ∩ primeProdSet t.1)).Finite :=
    (s.erase t₀).finite_toSet.biUnion fun t ht ↦
      primeProdSet_inter_finite t₀.2 t.2 (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase ht).symm)
  have hdiff_inf :
      (primeProdSet t₀.1 \ ⋃ t ∈ s.erase t₀, (primeProdSet t₀.1 ∩ primeProdSet t.1)).Infinite :=
    (primeProdSet_infinite t₀.1).sdiff hfin_union
  obtain ⟨j₀, hj₀_mem, hj₀_not⟩ := hdiff_inf.nonempty
  have hj₀_other : ∀ t ∈ s.erase t₀, j₀ ∉ primeProdSet t.1 := by
    intro t ht hmem
    exact hj₀_not (Set.mem_iUnion₂.mpr ⟨t, ht, hj₀_mem, hmem⟩)
  have happly := congr_arg (xStar j₀) hsum
  rw [map_sum, map_zero] at happly
  have hsingle :
      ∑ t ∈ s, xStar j₀ (g t • banachEmbedding (𝕜 := 𝕜) x t.1) =
        g t₀ * (((2 : 𝕜) ^ j₀)⁻¹ * xStar j₀ (x j₀)) := by
    rw [Finset.sum_eq_single t₀]
    · rw [map_smul, smul_eq_mul,
        apply_dual_banachEmbedding_of_mem (𝕜 := 𝕜) hx hxStar_ne hj₀_mem]
    · intro t ht hne
      rw [map_smul, smul_eq_mul,
        apply_dual_banachEmbedding_of_notMem (𝕜 := 𝕜) hx hxStar_ne
          (hj₀_other t (Finset.mem_erase.mpr ⟨hne, ht⟩)), mul_zero]
    · intro hnot
      exact (hnot ht₀).elim
  rw [hsingle, mul_eq_zero, mul_eq_zero, inv_eq_zero] at happly
  rcases happly with hg0 | hpow0 | hdiag0
  · exact hg0
  · exact (pow_ne_zero j₀ (by norm_num) hpow0).elim
  · exact (hxStar_diag j₀ hdiag0).elim

/-- The map `t ↦ x_t` is injective on `(0, 1)`. -/
theorem injective_banachEmbedding [CompleteSpace E] {x : ℕ → E} {xStar : ℕ → StrongDual 𝕜 E}
    (hx : ∀ n, ‖x n‖ = 1) (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0)
    (hxStar_diag : ∀ n, xStar n (x n) ≠ 0) :
    Set.InjOn (banachEmbedding (𝕜 := 𝕜) x) (Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hlin := linearIndependent_banachEmbedding (𝕜 := 𝕜) hx hxStar_ne hxStar_diag
  exact Subtype.mk.inj (hlin.injective (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) heq)

/-- The image `{ x_t | t ∈ (0, 1) }` has cardinality of the continuum `𝔠`. -/
theorem card_image_banachEmbedding [CompleteSpace E] {x : ℕ → E} {xStar : ℕ → StrongDual 𝕜 E}
    (hx : ∀ n, ‖x n‖ = 1) (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0)
    (hxStar_diag : ∀ n, xStar n (x n) ≠ 0) :
    #(banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) = Cardinal.continuum := by
  let e : Ioo (0 : ℝ) 1 ≃ (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) :=
    Equiv.Set.imageOfInjOn (banachEmbedding (𝕜 := 𝕜) x) (Ioo (0 : ℝ) 1)
      (injective_banachEmbedding (𝕜 := 𝕜) hx hxStar_ne hxStar_diag)
  have hmk : Cardinal.lift.{0} #(banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) =
      Cardinal.lift.{_} #(Ioo (0 : ℝ) 1) :=
    Cardinal.lift_mk_eq.mpr ⟨e.symm⟩
  simpa [Cardinal.mk_Ioo_real zero_lt_one] using hmk

/-- `t ↦ x_t` is continuous at every `t* ∈ (0, 1) \ S`. -/
theorem continuousAt_banachEmbedding [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) :
    ContinuousAt (banachEmbedding (𝕜 := 𝕜) x) t := by
  have hgeom : Summable (fun u : ℕ ↦ ((2 : ℝ)⁻¹) ^ (u + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 t) hgeom ?_ ?_
  · intro u
    have hev := eventuallyEq_primeProdSeq_of_notMem_discontinuitySet ht (u + 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with s hs
    simp [hs]
  · exact Eventually.of_forall fun s u ↦ norm_banachEmbedding_term_le (𝕜 := 𝕜) hx s u

/-- `t ↦ x_t` is continuous at `t* = 1 / 2 ∈ S` because `f_u` stabilizes in a full
neighborhood of `1 / 2`. -/
theorem continuousAt_banachEmbedding_half [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) :
    ContinuousAt (banachEmbedding (𝕜 := 𝕜) x) (1 / 2 : ℝ) := by
  have hgeom : Summable (fun u : ℕ ↦ ((2 : ℝ)⁻¹) ^ (u + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (1 / 2 : ℝ)) hgeom ?_ ?_
  · intro u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventuallyEq_primeProdSeq_at_half (u + 1)] with s hs
    simp [hs]
  · exact Eventually.of_forall fun s u ↦ norm_banachEmbedding_term_le (𝕜 := 𝕜) hx s u

/-- `t ↦ x_t` is Borel measurable from `ℝ` to `E`. -/
theorem measurable_banachEmbedding [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    Measurable (banachEmbedding (𝕜 := 𝕜) x) := by
  let partSum : ℕ → ℝ → E := fun N t ↦
    ∑ u ∈ Finset.range N, ((2 : 𝕜) ^ primeProdSeq (u + 1) t)⁻¹ • x (primeProdSeq (u + 1) t)
  have hpart : ∀ N, Measurable (partSum N) := by
    intro N
    let proj : ℝ → (Finset.range N → ℕ) := fun t u ↦ primeProdSeq (u.1 + 1) t
    let eval : (Finset.range N → ℕ) → E := fun f ↦
      ∑ u : Finset.range N, ((2 : 𝕜) ^ f u)⁻¹ • x (f u)
    have heq : partSum N = eval ∘ proj := by
      ext t
      dsimp only [partSum, Function.comp_apply, eval, proj]
      rw [← Finset.sum_attach (Finset.range N)]
      rfl
    rw [heq]
    exact (measurable_of_countable eval).comp
      (Measurable.of_eval fun u : Finset.range N ↦ measurable_primeProdSeq (u.1 + 1))
  refine measurable_of_tendsto_metrizable hpart ?_
  rw [tendsto_pi_nhds]
  intro t
  exact (summable_banachEmbedding (𝕜 := 𝕜) hx t).hasSum.tendsto_sum_nat

end Embedding

end

end Papers.arxiv_2512_21664
