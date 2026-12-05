module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jarosław Swaczyna, "The
   $\pi$-property of a Banach space along a filter", arXiv:2508.21242,
   https://arxiv.org/abs/2508.21242v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21242.Defs

import PaperLib.Analysis.BanachLocalTheory.Auerbach

/-!
# Subsequence Extraction and Johnson–Rosenthal–Zippin Finite-Rank Perturbation

This module formalizes Proposition 2.3, Lemma 2.4, Corollary 2.5, and Corollary 2.6 of Tomasz
Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"*,
`arXiv:2508.21242v1`:

1. **Subsequence extraction (`exists_strictMono_isPiBasis_of_norm_le`,
   `exists_strictMono_isPiBasis_of_bdd`)**: on a separable normed space, any uniformly bounded
   $\mathcal{F}$-$\pi$-basis along a free filter $\mathcal{F}$ admits a strictly increasing
   subsequence that is a classical $\pi$-basis.
2. **Johnson–Rosenthal–Zippin perturbation (`finrank_le_of_norm_comp_subtypeL_sub_lt`, `dualMap`,
   `exists_perturbation_clm`, `exists_perturbation_clm_strict`)**: given a bounded linear
   operator $T \colon X \to X$ onto a finite-dimensional subspace $E$ and a subspace $F \subseteq X$
   with $\|T|_F - I_F\| < \varepsilon < 1$ and $\varepsilon \dim F / (1 - \varepsilon) < 1$, we
   construct a perturbed operator $S$ of the same rank as $E$ fixing $F$ pointwise, preserving
   dual range, and inheriting idempotence whenever $T$ is a projection.
3. **Dense-span range alignment (`IsFiniteRankProjection.exists_approx_range_le_span`,
   `IsFilterPiBasis.exists_range_le_span`,
   `HasFilterPiProperty.exists_isFilterPiBasis_range_le_span`)**: approximating any finite-rank
   projection (or $\mathcal{F}$-$\pi$-basis) by one whose range is contained in a finite initial
   span of a fixed dense sequence.

## Main declarations

- `Papers.arxiv_2508_21242.IsFilterPiBasis.exists_strictMono_isPiBasis_of_norm_le`,
  `Papers.arxiv_2508_21242.IsFilterPiBasis.exists_strictMono_isPiBasis_of_bdd`: subsequence
  extraction for uniformly bounded $\mathcal{F}$-$\pi$-bases.
- `Papers.arxiv_2508_21242.finrank_le_of_norm_comp_subtypeL_sub_lt`,
  `Papers.arxiv_2508_21242.dualMap`,
  `Papers.arxiv_2508_21242.exists_perturbation_clm`,
  `Papers.arxiv_2508_21242.exists_perturbation_clm_strict`: Johnson–Rosenthal–Zippin finite-rank
  operator perturbation theorem.
- `Papers.arxiv_2508_21242.IsFiniteRankProjection.exists_approx_range_le_span`,
  `Papers.arxiv_2508_21242.IsFilterPiBasis.exists_range_le_span`,
  `Papers.arxiv_2508_21242.HasFilterPiProperty.exists_isFilterPiBasis_range_le_span`:
  dense-sequence range-alignment corollaries.

## Source correspondence

- `Filter_pi_bases.tex`, Proposition 2.3 (lines 229–274):
  `IsFilterPiBasis.exists_strictMono_isPiBasis_of_norm_le`,
  `IsFilterPiBasis.exists_strictMono_isPiBasis_of_bdd`.
- `Filter_pi_bases.tex`, Lemma 2.4 (`\label{L:pert}`, lines 279–285):
  `finrank_le_of_norm_comp_subtypeL_sub_lt`, `dualMap`, `exists_perturbation_clm`,
  `exists_perturbation_clm_strict`.
- `Filter_pi_bases.tex`, Corollary 2.5 (`\label{C:O poprawie operatorow}`, lines 287–302):
  `IsFiniteRankProjection.exists_approx_range_le_span`.
- `Filter_pi_bases.tex`, Corollary 2.6 (`\label{C:corrbase}`, lines 304–330):
  `IsFilterPiBasis.exists_range_le_span`,
  `HasFilterPiProperty.exists_isFilterPiBasis_range_le_span`.

## Formalization Notes

In `arXiv:2508.21242v1`, Lemma 2.4 and Corollary 2.5 state strict upper bounds with factor
$k = \dim F$ (respectively $k = \dim \mathrm{im}\, P$); for the degenerate zero subspace $F = \{0\}$
($k = 0$) or zero projection $P = 0$, the right-hand side vanishes and non-strict inequality `≤`
holds (`exists_perturbation_clm`, `IsFiniteRankProjection.exists_approx_range_le_span`), while
strict inequality `<` holds whenever `Nontrivial F` (`exists_perturbation_clm_strict`) respectively
`P ≠ 0`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2508_21242

/-! ### Uniformly bounded filter $\pi$-bases admit $\pi$-basis subsequences -/

section Subsequence

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [TopologicalSpace.SeparableSpace X]

/-- Every uniformly bounded `F`-$\pi$-basis along a free filter `F` on a separable normed space
admits a strictly increasing subsequence that is a classical $\pi$-basis. -/
theorem IsFilterPiBasis.exists_strictMono_isPiBasis_of_norm_le
    {F : Filter ℕ} (hF : F.IsFree) {P : ℕ → X →L[𝕜] X} (hP : IsFilterPiBasis F P)
    {M : ℝ} (hM : ∀ n : ℕ, ‖P n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsPiBasis (P ∘ φ) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let B : ℕ → Set ℕ := fun m ↦
    ⋂ k ∈ Finset.range (m + 1), {n : ℕ | ‖P n (d k) - d k‖ < 1 / ((m : ℝ) + 1)}
  have hB_mem : ∀ m : ℕ, B m ∈ F := fun m ↦
    (Filter.biInter_finset_mem (Finset.range (m + 1))).mpr fun k _ ↦
      (hP.tendsto_norm_sub (d k)).eventually (gt_mem_nhds (by positivity))
  have hB_inf : ∀ m : ℕ, (B m).Infinite := fun m hfin ↦ hF.notMem_of_finite hfin (hB_mem m)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hB_inf 0).nonempty)
    (fun m prev ↦ Classical.choose ((hB_inf (m + 1)).exists_gt prev))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec ((hB_inf (m + 1)).exists_gt (φ m))).2
  have hφ_mem : ∀ m : ℕ, φ m ∈ B m := fun m ↦ by
    cases m with
    | zero => exact Classical.choose_spec (hB_inf 0).nonempty
    | succ m => exact (Classical.choose_spec ((hB_inf (m + 1)).exists_gt (φ m))).1
  have hd_tendsto : ∀ k : ℕ,
      Filter.Tendsto (fun m : ℕ ↦ ‖P (φ m) (d k) - d k‖) Filter.atTop (𝓝 0) := fun k ↦ by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩
    have hmem := hφ_mem m
    simp only [B, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hmem
    exact (hmem k (Nat.lt_succ_of_le hm)).le
  refine ⟨φ, hφ_strict, isPiBasis_iff_atTop.mpr ⟨fun m ↦ hP.1 (φ m), fun x ↦ ?_⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_nonneg : 0 ≤ M := (norm_nonneg (P 0)).trans (hM 0)
  have hM1_pos : 0 < 3 * (M + 1) := by linarith
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ x)
    (ε / (3 * (M + 1))) (div_pos hε hM1_pos)
  rw [dist_eq_norm] at hk
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hd_tendsto k)) (ε / 3) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hm_dk : ‖P (φ m) (d k) - d k‖ < ε / 3 := by
    have h := hN m hm; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hsplit : P (φ m) x - x = P (φ m) (x - d k) + (P (φ m) (d k) - d k) + (d k - x) := by
    rw [map_sub]; abel
  calc ‖P (φ m) x - x‖
      ≤ ‖P (φ m) (x - d k)‖ + ‖P (φ m) (d k) - d k‖ + ‖d k - x‖ := hsplit ▸ norm_add₃_le
    _ ≤ ‖P (φ m)‖ * ‖x - d k‖ + ‖P (φ m) (d k) - d k‖ + ‖x - d k‖ := by
        rw [norm_sub_rev (d k) x]; gcongr; exact (P (φ m)).le_opNorm (x - d k)
    _ ≤ (M + 1) * ‖x - d k‖ + ‖P (φ m) (d k) - d k‖ := by
        have := hM (φ m); nlinarith [norm_nonneg (x - d k)]
    _ < (M + 1) * (ε / (3 * (M + 1))) + ε / 3 := by gcongr
    _ = 2 * ε / 3 := by field_simp; ring
    _ < ε := by linarith

/-- Subsequence extraction for an `F`-$\pi$-basis bounded by `∃ M > 0, ∀ n, ‖P n‖ ≤ M` along a
free filter `F` on a separable normed space. -/
theorem IsFilterPiBasis.exists_strictMono_isPiBasis_of_bdd
    {F : Filter ℕ} (hF : F.IsFree) {P : ℕ → X →L[𝕜] X} (hP : IsFilterPiBasis F P)
    (hbdd : ∃ M > 0, ∀ n : ℕ, ‖P n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsPiBasis (P ∘ φ) := by
  rcases hbdd with ⟨M, _, hM⟩
  exact hP.exists_strictMono_isPiBasis_of_norm_le hF hM

end Subsequence

/-! ### Johnson–Rosenthal–Zippin finite-rank perturbation and dense-span alignment -/

section JRZPerturbation

/-- Continuous dual (transpose) operator `T^* : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X` defined by
precomposition `φ ↦ φ.comp T`. -/
def dualMap {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
  T.precomp 𝕜

lemma dualMap_def {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : dualMap T = T.precomp 𝕜 := rfl

@[simp, grind =]
lemma dualMap_apply {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (φ : StrongDual 𝕜 Y) : dualMap T φ = φ.comp T := rfl

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma injective_restrict_of_norm_sub_lt_one {F : Submodule 𝕜 X} {T : X →L[𝕜] X}
    {ε : ℝ} (hTF : ‖T.comp F.subtypeL - F.subtypeL‖ < ε) (hε1 : ε < 1) :
    Function.Injective (fun y : F ↦ T y) := by
  intro y₁ y₂ hy
  have hsub : T ((y₁ - y₂ : F) : X) = 0 := by simp only [Submodule.coe_sub, map_sub, hy, sub_self]
  set z : F := y₁ - y₂
  have hnorm_eq : ‖(T.comp F.subtypeL - F.subtypeL) z‖ = ‖z‖ := by
    change ‖T (z : X) - (z : X)‖ = ‖z‖
    rw [hsub, zero_sub, norm_neg, Submodule.norm_coe]
  have hle : ‖z‖ ≤ ε * ‖z‖ := by
    calc ‖z‖ = ‖(T.comp F.subtypeL - F.subtypeL) z‖ := hnorm_eq.symm
      _ ≤ ‖T.comp F.subtypeL - F.subtypeL‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ ≤ ε * ‖z‖ := by gcongr
  have hz0 : ‖z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg z]) (norm_nonneg z)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz0)

/-- If `T : X →L[𝕜] X` has finite-dimensional range `E` and satisfies
`‖T.comp F.subtypeL - F.subtypeL‖ < ε` with `ε < 1`, then `F` embeds linearly into `E`, so `F` is
finite-dimensional and `Module.finrank 𝕜 F ≤ Module.finrank 𝕜 E`. -/
theorem finrank_le_of_norm_comp_subtypeL_sub_lt {E F : Submodule 𝕜 X} [FiniteDimensional 𝕜 E]
    {T : X →L[𝕜] X} (hrange : LinearMap.range (T : X →ₗ[𝕜] X) = E) {ε : ℝ}
    (hTF : ‖T.comp F.subtypeL - F.subtypeL‖ < ε) (hε1 : ε < 1) :
    FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F ≤ Module.finrank 𝕜 E := by
  let f : F →ₗ[𝕜] E :=
    LinearMap.codRestrict E ((T : X →ₗ[𝕜] X).comp F.subtype) fun y ↦ hrange ▸ ⟨y, rfl⟩
  have hinj : Function.Injective f := fun y₁ y₂ h ↦
    injective_restrict_of_norm_sub_lt_one hTF hε1 (congrArg Subtype.val h)
  exact ⟨Module.Finite.of_injective f hinj, LinearMap.finrank_le_finrank_of_injective hinj⟩

section Complete

variable [CompleteSpace X]

/-- **Johnson–Rosenthal–Zippin finite-rank perturbation theorem**: given a continuous linear
operator `T : X →L[𝕜] X` on a Banach space `X` onto a finite-dimensional subspace `E` and a
finite-dimensional subspace `F ≤ X` with `‖T|_F - I_F‖ < ε < 1` and `ε * dim F / (1 - ε) < 1`,
there exists `S : X →L[𝕜] X` of the same rank as `E` fixing `F` pointwise, sharing the dual range
of `T`, satisfying `‖S - T‖ ≤ ε * dim F * ‖T‖ / (1 - ε)` (strict `<` when `Nontrivial F`), and
inheriting idempotence together with `‖S|_E - I_E‖ ≤ ε * dim F / (1 - ε)` (strict `<` when
`Nontrivial F`) whenever `T` is idempotent. -/
theorem exists_perturbation_clm {E F : Submodule 𝕜 X} [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] {T : X →L[𝕜] X} (hrange : LinearMap.range (T : X →ₗ[𝕜] X) = E)
    {ε : ℝ} (hTF : ‖T.comp F.subtypeL - F.subtypeL‖ < ε) (hε1 : ε < 1)
    (hεk : ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) < 1) :
    ∃ S : X →L[𝕜] X,
      FiniteDimensional 𝕜 (LinearMap.range (S : X →ₗ[𝕜] X)) ∧
      Module.finrank 𝕜 (LinearMap.range (S : X →ₗ[𝕜] X)) = Module.finrank 𝕜 E ∧
      S.comp F.subtypeL = F.subtypeL ∧
      ‖S - T‖ ≤ ε * (Module.finrank 𝕜 F : ℝ) * ‖T‖ / (1 - ε) ∧
      (Nontrivial F → ‖S - T‖ < ε * (Module.finrank 𝕜 F : ℝ) * ‖T‖ / (1 - ε)) ∧
      LinearMap.range (dualMap S : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X) =
        LinearMap.range (dualMap T : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X) ∧
      (IsIdempotentElem T →
        IsIdempotentElem S ∧
        ‖S.comp E.subtypeL - E.subtypeL‖ ≤ ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) ∧
        (Nontrivial F →
          ‖S.comp E.subtypeL - E.subtypeL‖ < ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε))) := by
  let δ : ℝ := ‖T.comp F.subtypeL - F.subtypeL‖
  have hδ_nonneg : 0 ≤ δ := norm_nonneg _
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hfrac_lt : δ / (1 - δ) < ε / (1 - ε) := by
    rw [div_lt_div_iff₀ h1δ_pos h1ε_pos]; nlinarith
  let E₁ : Submodule 𝕜 X := F.map (T : X →ₗ[𝕜] X)
  have hE₁_fin : FiniteDimensional 𝕜 E₁ := Module.Finite.map F (T : X →ₗ[𝕜] X)
  have hE₁_le_E : E₁ ≤ E := by rintro _ ⟨y, _, rfl⟩; exact hrange ▸ ⟨y, rfl⟩
  let T₀ : F →ₗ[𝕜] E₁ :=
    LinearMap.codRestrict E₁ ((T : X →ₗ[𝕜] X).comp F.subtype) fun y ↦ ⟨y, y.2, rfl⟩
  have hT₀_inj : Function.Injective T₀ := fun y₁ y₂ h ↦
    injective_restrict_of_norm_sub_lt_one hTF hε1 (congrArg Subtype.val h)
  have hT₀_surj : Function.Surjective T₀ := by rintro ⟨_, ⟨y, hy, rfl⟩⟩; exact ⟨⟨y, hy⟩, rfl⟩
  let e₀ : F ≃ₗ[𝕜] E₁ := LinearEquiv.ofBijective T₀ ⟨hT₀_inj, hT₀_surj⟩
  let L : E₁ →L[𝕜] X := F.subtypeL.comp e₀.symm.toLinearMap.toContinuousLinearMap
  have hL_apply : ∀ y : F, L (e₀ y) = (y : X) := fun y ↦ by
    change ((e₀.symm (e₀ y) : F) : X) = (y : X); rw [e₀.symm_apply_apply]
  have hL_sub_norm : ‖L - E₁.subtypeL‖ ≤ δ / (1 - δ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hδ_nonneg h1δ_pos.le) fun z ↦ ?_
    let y : F := e₀.symm z
    have hz : (z : X) = T y := (congrArg Subtype.val (e₀.apply_symm_apply z)).symm
    have hLy : L z = (y : X) := by
      have hyz : z = e₀ y := (e₀.apply_symm_apply z).symm; rw [hyz, hL_apply]
    have hdiff_y : ‖T y - (y : X)‖ ≤ δ * ‖y‖ := (T.comp F.subtypeL - F.subtypeL).le_opNorm y
    have hy_le : (1 - δ) * ‖y‖ ≤ ‖z‖ := by
      have htri : ‖(y : X)‖ - ‖T y‖ ≤ ‖T y - (y : X)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le (y : X) (T y)
      have hzeq : ‖z‖ = ‖T y‖ := by rw [← Submodule.norm_coe, hz]
      linarith [Submodule.norm_coe y]
    have hy_div : ‖y‖ ≤ ‖z‖ / (1 - δ) := (le_div_iff₀ h1δ_pos).mpr (by linarith)
    calc ‖(L - E₁.subtypeL) z‖
        = ‖T y - (y : X)‖ := by
          change ‖L z - (z : X)‖ = ‖T y - (y : X)‖; rw [hLy, hz, norm_sub_rev]
      _ ≤ δ * ‖y‖ := hdiff_y
      _ ≤ δ * (‖z‖ / (1 - δ)) := by gcongr
      _ = δ / (1 - δ) * ‖z‖ := by ring
  obtain ⟨Q, hQ_id, hQ_norm⟩ := E₁.exists_projection_norm_le_finrank
  rw [e₀.symm.finrank_eq] at hQ_norm
  let W : X →L[𝕜] X := (L - E₁.subtypeL).comp Q
  have hW_le : ‖W‖ ≤ (δ / (1 - δ)) * (Module.finrank 𝕜 F : ℝ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hL_sub_norm hQ_norm (norm_nonneg Q) (div_nonneg hδ_nonneg h1δ_pos.le))
  have hW_le_ε : ‖W‖ ≤ ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) := by
    calc ‖W‖ ≤ (δ / (1 - δ)) * (Module.finrank 𝕜 F : ℝ) := hW_le
      _ ≤ (ε / (1 - ε)) * (Module.finrank 𝕜 F : ℝ) := by gcongr
      _ = ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) := by ring
  have hW_lt_ε_of_nontriv :
      Nontrivial F → ‖W‖ < ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) := fun hnt ↦ by
    have _ := hnt
    have hk_pos : (0 : ℝ) < (Module.finrank 𝕜 F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    calc ‖W‖ ≤ (δ / (1 - δ)) * (Module.finrank 𝕜 F : ℝ) := hW_le
      _ < (ε / (1 - ε)) * (Module.finrank 𝕜 F : ℝ) := by gcongr
      _ = ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) := by ring
  have hW_lt_one : ‖-W‖ < 1 := (norm_neg W).trans_lt (hW_le_ε.trans_lt hεk)
  let uU : (X →L[𝕜] X)ˣ := Units.oneSub (-W) hW_lt_one
  let U : X →L[𝕜] X := 1 + W
  have hU_eq : (uU : X →L[𝕜] X) = U := sub_neg_eq_add 1 W
  let Uinv : X →L[𝕜] X := ↑uU⁻¹
  have hU_inv : U.comp Uinv = 1 := hU_eq ▸ uU.mul_inv
  have hinv_U : Uinv.comp U = 1 := hU_eq ▸ uU.inv_mul
  let eU : X ≃L[𝕜] X := ContinuousLinearEquiv.equivOfInverse U Uinv
    (fun x ↦ DFunLike.congr_fun hinv_U x) (fun x ↦ DFunLike.congr_fun hU_inv x)
  let S : X →L[𝕜] X := U.comp T
  have hrange_S : LinearMap.range (S : X →ₗ[𝕜] X) = E.map (eU : X →ₗ[𝕜] X) := by
    rw [← hrange]; ext z
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨T x, ⟨x, rfl⟩, by change eU (T x) = z; exact hx⟩,
      fun ⟨w, ⟨x, hx⟩, hw⟩ ↦ ⟨x, by change eU (T x) = z; rw [hx]; exact hw⟩⟩
  have hequiv_E : E ≃ₗ[𝕜] LinearMap.range (S : X →ₗ[𝕜] X) :=
    (eU.toLinearEquiv.submoduleMap E).trans (LinearEquiv.ofEq _ _ hrange_S.symm)
  have hST_eq : S - T = W.comp T := by
    ext x; change T x + W (T x) - T x = W (T x); exact add_sub_cancel_left (T x) (W (T x))
  refine ⟨S, Module.Finite.equiv hequiv_E, hequiv_E.symm.finrank_eq, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    change T y + (L (Q (e₀ y)) - (Q (e₀ y) : X)) = (y : X)
    rw [hQ_id (e₀ y), hL_apply y]
    exact add_sub_cancel (T y) (y : X)
  · rw [hST_eq]
    calc ‖W.comp T‖ ≤ ‖W‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε)) * ‖T‖ := by gcongr
      _ = ε * (Module.finrank 𝕜 F : ℝ) * ‖T‖ / (1 - ε) := by ring
  · intro hnt
    obtain ⟨y, hy0⟩ := exists_ne (0 : F)
    have hTy0 : T y ≠ 0 := fun h0 ↦
      hy0 (injective_restrict_of_norm_sub_lt_one hTF hε1 (by simpa using h0))
    have hT_pos : 0 < ‖T‖ := by
      have hpos : 0 < ‖T y‖ := norm_pos_iff.mpr hTy0
      have hle := T.le_opNorm (y : X)
      rcases eq_or_lt_of_le (norm_nonneg T) with hT0 | hT_gt
      · exfalso; rw [← hT0, zero_mul] at hle; linarith
      · exact hT_gt
    rw [hST_eq]
    calc ‖W.comp T‖ ≤ ‖W‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ < (ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε)) * ‖T‖ := by
          gcongr; exact hW_lt_ε_of_nontriv hnt
      _ = ε * (Module.finrank 𝕜 F : ℝ) * ‖T‖ / (1 - ε) := by ring
  · refine le_antisymm (fun _ ⟨φ, hφ⟩ ↦ hφ ▸ ⟨dualMap U φ, by ext x; rfl⟩) ?_
    rintro _ ⟨φ, rfl⟩
    refine ⟨dualMap Uinv φ, ?_⟩
    ext x
    change φ (Uinv (U (T x))) = φ (T x)
    have hinv_apply : Uinv (U (T x)) = T x := DFunLike.congr_fun hinv_U (T x)
    rw [hinv_apply]
  · intro hT_idem
    have hT_on_E : ∀ w ∈ E, T w = w := by
      rw [← hrange]; rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hT_idem x
    have hTW : ∀ x : X, T (W x) = 0 := fun x ↦ by
      change T (L (Q x) - (Q x : X)) = 0; rw [map_sub]
      let z : E₁ := Q x
      have hz_eq : z = e₀ (e₀.symm z) := (e₀.apply_symm_apply z).symm
      have hTLz : T (L z) = (z : X) := by rw [hz_eq, hL_apply]; rfl
      rw [hTLz, hT_on_E (z : X) (hE₁_le_E z.2), sub_self]
    have hTU : ∀ x : X, T (U x) = T x := fun x ↦ by
      change T (x + W x) = T x; rw [map_add, hTW x, add_zero]
    have hS_idem : IsIdempotentElem S := by
      ext x; change U (T (U (T x))) = U (T x)
      rw [hTU (T x)]; exact congrArg U (DFunLike.congr_fun hT_idem x)
    have hSE_eq : S.comp E.subtypeL - E.subtypeL = W.comp E.subtypeL := by
      ext w; change U (T w) - (w : X) = W w
      rw [hT_on_E (w : X) w.2]
      exact add_sub_cancel_left (w : X) (W w)
    have hnorm_SE : ‖S.comp E.subtypeL - E.subtypeL‖ ≤ ‖W‖ := by
      rw [hSE_eq]
      calc ‖W.comp E.subtypeL‖ ≤ ‖W‖ * ‖E.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖W‖ * 1 := by gcongr; exact E.subtypeₗᵢ.norm_toContinuousLinearMap_le
        _ = ‖W‖ := mul_one ‖W‖
    exact ⟨hS_idem, hnorm_SE.trans hW_le_ε, fun hnt ↦ hnorm_SE.trans_lt (hW_lt_ε_of_nontriv hnt)⟩

/-- Strict-inequality companion to `exists_perturbation_clm` when `F` is nontrivial (`dim F ≥ 1`).
-/
theorem exists_perturbation_clm_strict {E F : Submodule 𝕜 X} [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] [Nontrivial F] {T : X →L[𝕜] X}
    (hrange : LinearMap.range (T : X →ₗ[𝕜] X) = E) {ε : ℝ}
    (hTF : ‖T.comp F.subtypeL - F.subtypeL‖ < ε) (hε1 : ε < 1)
    (hεk : ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε) < 1) :
    ∃ S : X →L[𝕜] X,
      FiniteDimensional 𝕜 (LinearMap.range (S : X →ₗ[𝕜] X)) ∧
      Module.finrank 𝕜 (LinearMap.range (S : X →ₗ[𝕜] X)) = Module.finrank 𝕜 E ∧
      S.comp F.subtypeL = F.subtypeL ∧
      ‖S - T‖ < ε * (Module.finrank 𝕜 F : ℝ) * ‖T‖ / (1 - ε) ∧
      LinearMap.range (dualMap S : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X) =
        LinearMap.range (dualMap T : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X) ∧
      (IsIdempotentElem T →
        IsIdempotentElem S ∧
        ‖S.comp E.subtypeL - E.subtypeL‖ < ε * (Module.finrank 𝕜 F : ℝ) / (1 - ε)) := by
  obtain ⟨S, hS_fin, hS_dim, hS_F, _, hS_lt, hS_dual, hS_idem⟩ :=
    exists_perturbation_clm hrange hTF hε1 hεk
  exact ⟨S, hS_fin, hS_dim, hS_F, hS_lt inferInstance, hS_dual,
    fun hT ↦ ⟨(hS_idem hT).1, (hS_idem hT).2.2 inferInstance⟩⟩

/-- Every finite-rank projection `P` on a Banach space with dense sequence `x : ℕ → X` can be
approximated for any `ε ∈ (0, 1)` by a finite-rank projection `P'` whose range lies in a finite
initial linear span `Submodule.span 𝕜 (x '' Finset.range m)`, with quantitative operator-norm and
range-restriction bounds (strict when `P ≠ 0`). -/
theorem IsFiniteRankProjection.exists_approx_range_le_span
    {P : X →L[𝕜] X} (hP : IsFiniteRankProjection P) {x : ℕ → X} (hx : DenseRange x)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (P' : X →L[𝕜] X) (m : ℕ),
      IsFiniteRankProjection P' ∧
      ‖P - P'‖ ≤
        ε * (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) : ℝ) * ‖P‖ * (1 - ε)⁻¹ ∧
      LinearMap.range (P' : X →ₗ[𝕜] X) ≤ Submodule.span 𝕜 (x '' (Finset.range m : Set ℕ)) ∧
      ‖P'.comp (LinearMap.range (P : X →ₗ[𝕜] X)).subtypeL -
          (LinearMap.range (P : X →ₗ[𝕜] X)).subtypeL‖ ≤
        ε * (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) : ℝ) / (1 - ε) ∧
      (P ≠ 0 →
        ‖P'.comp (LinearMap.range (P : X →ₗ[𝕜] X)).subtypeL -
            (LinearMap.range (P : X →ₗ[𝕜] X)).subtypeL‖ <
          ε * (Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) : ℝ) / (1 - ε)) := by
  rcases eq_or_ne P 0 with rfl | hP_ne
  · refine ⟨0, 0, IsFiniteRankProjection.zero, by simp, ?_, ?_, fun h ↦ (h rfl).elim⟩
    · rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]; exact bot_le
    · rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero,
        mul_zero, zero_div]
      have hsub : (0 : X →L[𝕜] X).comp (⊥ : Submodule 𝕜 X).subtypeL -
          (⊥ : Submodule 𝕜 X).subtypeL = 0 := by
        ext ⟨w, hw⟩; change (0 : X) - w = 0
        rw [(Submodule.mem_bot 𝕜).mp hw, sub_self]
      rw [hsub, norm_zero]
  · let E : Submodule 𝕜 X := LinearMap.range (P : X →ₗ[𝕜] X)
    have hE_fin : FiniteDimensional 𝕜 E := hP.2
    obtain ⟨z₀, hz₀⟩ : ∃ z : X, P z ≠ 0 := by
      by_contra! h; exact hP_ne (ContinuousLinearMap.ext h)
    have hE_nontriv : Nontrivial E :=
      ⟨⟨0, ⟨P z₀, ⟨z₀, rfl⟩⟩, fun h ↦ hz₀ (congrArg Subtype.val h.symm)⟩⟩
    let k : ℕ := Module.finrank 𝕜 E
    have hk_pos : 0 < k := Module.finrank_pos
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rcases hε with ⟨hε0, hε1⟩
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    let ε' : ℝ := min (ε / 2) (1 / (2 * ((k : ℝ) + 1)))
    have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
    have hε'_le_half_ε : ε' ≤ ε / 2 := min_le_left _ _
    have hε'_le_bound : ε' ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
    have hε'_le_half : ε' ≤ 1 / 2 :=
      hε'_le_bound.trans (one_div_le_one_div_of_le two_pos (by linarith))
    have hε'_lt_one : ε' < 1 := by linarith
    have h1ε'_pos : 0 < 1 - ε' := sub_pos.mpr hε'_lt_one
    have hε'k_lt_one : ε' * (k : ℝ) / (1 - ε') < 1 := by
      rw [div_lt_one h1ε'_pos]
      have hmul : ε' * (2 * ((k : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε'_le_bound
      nlinarith
    have hratio_le : ε' / (1 - ε') ≤ ε / (1 - ε) := by
      rw [div_le_div_iff₀ h1ε'_pos h1ε_pos]; nlinarith
    obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := 𝕜) (E := E)
    let η : ℝ := ε' / (4 * (k : ℝ) * (‖P‖ + 1))
    have hη_pos : 0 < η := div_pos hε'_pos (by positivity)
    have hkη_le : (k : ℝ) * η ≤ 1 / 2 := by
      have h1 : (k : ℝ) * η = ε' / (4 * (‖P‖ + 1)) := by dsimp only [η]; field_simp
      rw [h1, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg P]
    have hex_idx : ∀ j : Fin k, ∃ i : ℕ, ‖x i - ((b j : E) : X)‖ < η := fun j ↦ by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
        Metric.mem_closure_iff.mp (hx.closure_eq ▸ Set.mem_univ ((b j : E) : X)) η hη_pos
      exact ⟨i, by rwa [dist_eq_norm, norm_sub_rev] at hi⟩
    choose idx hidx using hex_idx
    let v : Fin k → X := fun j ↦ x (idx j)
    let m : ℕ := Finset.univ.sup idx + 1
    let F : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range v)
    have hF_le_Xm : F ≤ Submodule.span 𝕜 (x '' (Finset.range m : Set ℕ)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨idx j, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))), rfl⟩
    have hv_diff : ∀ c : Fin k → 𝕜,
        ‖∑ j : Fin k, c j • v j - ∑ j : Fin k, c j • ((b j : E) : X)‖ ≤
          ((k : ℝ) * η) * ‖∑ j : Fin k, c j • b j‖ := by
      intro c
      let u : E := ∑ j : Fin k, c j • b j
      have hrepr : ∀ j : Fin k, b.repr u j = c j := fun j ↦ by simp [u, Finsupp.single_apply]
      have hsub_sum : (∑ j : Fin k, c j • v j - ∑ j : Fin k, c j • ((b j : E) : X)) =
          ∑ j : Fin k, c j • (v j - ((b j : E) : X)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (c j) _ _).symm
      rw [hsub_sum]
      calc ‖∑ j : Fin k, c j • (v j - ((b j : E) : X))‖
          ≤ ∑ j : Fin k, ‖c j • (v j - ((b j : E) : X))‖ := norm_sum_le _ _
        _ = ∑ j : Fin k, ‖c j‖ * ‖v j - ((b j : E) : X)‖ :=
            Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
        _ ≤ ∑ _j : Fin k, ‖u‖ * η := Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hrepr j ▸ hb.norm_repr_le u j) (hidx j).le (norm_nonneg _) (norm_nonneg u)
        _ = ((k : ℝ) * η) * ‖u‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hv_lower : ∀ c : Fin k → 𝕜,
        (1 / 2) * ‖∑ j : Fin k, c j • b j‖ ≤ ‖∑ j : Fin k, c j • v j‖ := by
      intro c
      let u : E := ∑ j : Fin k, c j • b j
      have hu_coe : ((u : E) : X) = ∑ j : Fin k, c j • ((b j : E) : X) := by
        simp only [u, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      have h1 : ‖u‖ - ‖∑ j : Fin k, c j • v j‖ ≤
          ‖∑ j : Fin k, c j • v j - ∑ j : Fin k, c j • ((b j : E) : X)‖ := by
        rw [← Submodule.norm_coe u, hu_coe, norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith [hv_diff c, mul_le_mul_of_nonneg_right hkη_le (norm_nonneg u)]
    have hv_linIndep : LinearIndependent 𝕜 v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hle := hv_lower c
      rw [hc, norm_zero] at hle
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c
        (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    let bF : Module.Basis (Fin k) 𝕜 F := Module.Basis.span hv_linIndep
    have hF_fin : FiniteDimensional 𝕜 F := Module.Finite.of_basis bF
    have hF_dim : Module.finrank 𝕜 F = k := by
      rw [Module.finrank_eq_card_basis bF, Fintype.card_fin]
    have hF_nontriv : Nontrivial F := Module.nontrivial_of_finrank_pos (hF_dim.symm ▸ hk_pos)
    have hPF_lt : ‖P.comp F.subtypeL - F.subtypeL‖ < ε' := by
      have hbound : ‖P.comp F.subtypeL - F.subtypeL‖ ≤ ε' / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        let c : Fin k → 𝕜 := fun j ↦ bF.repr y j
        have hy_eq : (y : X) = ∑ j : Fin k, c j • v j := by
          have hval := (congrArg Subtype.val (bF.sum_repr y)).symm
          rw [Submodule.coe_sum] at hval
          refine hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Submodule.coe_smul_of_tower]
          exact congrArg (c j • ·) (congrArg Subtype.val (Module.Basis.span_apply hv_linIndep j))
        let u : E := ∑ j : Fin k, c j • b j
        have hu_coe : ((u : E) : X) = ∑ j : Fin k, c j • ((b j : E) : X) := by
          simp only [u, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        have hPy_sub : P y - y = P ((y : X) - (u : X)) - ((y : X) - (u : X)) := by
          rw [map_sub, hP.apply_of_mem_range u.2]; abel
        have hu_le : ‖u‖ ≤ 2 * ‖y‖ := by
          have h := hv_lower c; rw [← hy_eq, Submodule.norm_coe] at h; linarith
        have hdiff_le : ‖(y : X) - (u : X)‖ ≤ 2 * ((k : ℝ) * η) * ‖y‖ := by
          rw [hy_eq, hu_coe]
          calc ‖∑ j : Fin k, c j • v j - ∑ j : Fin k, c j • ((b j : E) : X)‖
              ≤ ((k : ℝ) * η) * ‖u‖ := hv_diff c
            _ ≤ ((k : ℝ) * η) * (2 * ‖y‖) :=
                mul_le_mul_of_nonneg_left hu_le (mul_nonneg (Nat.cast_nonneg k) hη_pos.le)
            _ = 2 * ((k : ℝ) * η) * ‖y‖ := by ring
        calc ‖(P.comp F.subtypeL - F.subtypeL) y‖
            = ‖P ((y : X) - (u : X)) - ((y : X) - (u : X))‖ := by
              change ‖P y - y‖ = _; rw [hPy_sub]
          _ ≤ ‖P ((y : X) - (u : X))‖ + ‖(y : X) - (u : X)‖ := norm_sub_le _ _
          _ ≤ (‖P‖ + 1) * ‖(y : X) - (u : X)‖ := by linarith [P.le_opNorm ((y : X) - (u : X))]
          _ ≤ (‖P‖ + 1) * (2 * ((k : ℝ) * η) * ‖y‖) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ = (ε' / 2) * ‖y‖ := by dsimp only [η]; field_simp; ring
      linarith
    obtain ⟨P', hP'_fin, hP'_dim, hP'_F, hP'_norm, _, _, hP'_idem⟩ :=
      exists_perturbation_clm (E := E) (F := F) rfl hPF_lt hε'_lt_one (hF_dim.symm ▸ hε'k_lt_one)
    obtain ⟨hP'_id, _, hP'_E_lt⟩ := hP'_idem hP.1
    have hF_le_range : F ≤ LinearMap.range (P' : X →ₗ[𝕜] X) :=
      fun w hw ↦ ⟨w, DFunLike.congr_fun hP'_F ⟨w, hw⟩⟩
    have hrangeP'_eq_F : LinearMap.range (P' : X →ₗ[𝕜] X) = F :=
      (Submodule.eq_of_le_of_finrank_eq hF_le_range (by rw [hF_dim, hP'_dim])).symm
    have hE_strict : ‖P'.comp E.subtypeL - E.subtypeL‖ < ε * (k : ℝ) / (1 - ε) := by
      calc ‖P'.comp E.subtypeL - E.subtypeL‖
          < ε' * (Module.finrank 𝕜 F : ℝ) / (1 - ε') := hP'_E_lt hF_nontriv
        _ = (ε' / (1 - ε')) * (k : ℝ) := by rw [hF_dim]; ring
        _ ≤ (ε / (1 - ε)) * (k : ℝ) := mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg k)
        _ = ε * (k : ℝ) / (1 - ε) := by ring
    refine ⟨P', m, ⟨hP'_id, hP'_fin⟩, ?_, hrangeP'_eq_F ▸ hF_le_Xm, hE_strict.le,
      fun _ ↦ hE_strict⟩
    rw [norm_sub_rev P P']
    calc ‖P' - P‖ ≤ ε' * (Module.finrank 𝕜 F : ℝ) * ‖P‖ / (1 - ε') := hP'_norm
      _ = (ε' / (1 - ε')) * ((k : ℝ) * ‖P‖) := by rw [hF_dim]; ring
      _ ≤ (ε / (1 - ε)) * ((k : ℝ) * ‖P‖) :=
          mul_le_mul_of_nonneg_right hratio_le (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg P))
      _ = ε * (k : ℝ) * ‖P‖ * (1 - ε)⁻¹ := by ring

/-- Given an `F`-$\pi$-basis `P` along a filter `F ≤ Filter.cofinite` on a Banach space `X` with a
dense sequence `x : ℕ → X`, there exists an `F`-$\pi$-basis `P'` such that the range of each `P' n`
is contained in `Submodule.span 𝕜 (x '' Finset.range m)` for some `m : ℕ`. -/
theorem IsFilterPiBasis.exists_range_le_span
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite) {P : ℕ → X →L[𝕜] X} (hP : IsFilterPiBasis F P)
    {x : ℕ → X} (hx : DenseRange x) :
    ∃ P' : ℕ → X →L[𝕜] X,
      IsFilterPiBasis F P' ∧
      ∀ n : ℕ, ∃ m : ℕ,
        LinearMap.range (P' n : X →ₗ[𝕜] X) ≤ Submodule.span 𝕜 (x '' (Finset.range m : Set ℕ)) := by
  let k : ℕ → ℕ := fun n ↦ Module.finrank 𝕜 (LinearMap.range (P n : X →ₗ[𝕜] X))
  let ε : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1) * ((k n : ℝ) * ‖P n‖ + 1))
  have hkp_nonneg : ∀ n : ℕ, 0 ≤ (k n : ℝ) * ‖P n‖ :=
    fun n ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hden_ge : ∀ n : ℕ, 2 ≤ 2 * ((n : ℝ) + 1) * ((k n : ℝ) * ‖P n‖ + 1) := fun n ↦ by
    have : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 1 ≤ (k n : ℝ) * ‖P n‖ + 1 := by linarith [hkp_nonneg n]
    nlinarith
  have hε_mem : ∀ n : ℕ, ε n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨div_pos one_pos (by linarith [hden_ge n]),
      (one_div_le_one_div_of_le two_pos (hden_ge n)).trans_lt (by norm_num)⟩
  choose P' m hP'_proj hP'_norm hP'_range _ using
    fun n : ℕ ↦ (hP.1 n).exists_approx_range_le_span hx (hε_mem n)
  have hnorm_inv : ∀ n : ℕ, ‖P n - P' n‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hε_pos : 0 ≤ ε n := (hε_mem n).1.le
    have hε_le_half : ε n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (hden_ge n)
    have hinv_le : (1 - ε n)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
    calc ‖P n - P' n‖ ≤ ε n * (k n : ℝ) * ‖P n‖ * (1 - ε n)⁻¹ := hP'_norm n
      _ ≤ (ε n * (k n : ℝ) * ‖P n‖) * 2 :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (mul_nonneg hε_pos (Nat.cast_nonneg _))
            (norm_nonneg _))
      _ = ((k n : ℝ) * ‖P n‖) / (((n : ℝ) + 1) * ((k n : ℝ) * ‖P n‖ + 1)) := by
          dsimp only [ε]; field_simp
      _ ≤ ((k n : ℝ) * ‖P n‖ + 1) / (((n : ℝ) + 1) * ((k n : ℝ) * ‖P n‖ + 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith [hden_ge n])
      _ = 1 / ((n : ℝ) + 1) := by
          have : 0 < (k n : ℝ) * ‖P n‖ + 1 := by linarith [hkp_nonneg n]
          field_simp
  refine ⟨P', isFilterPiBasis_iff.mpr ⟨hP'_proj, fun y ↦ ?_⟩, fun n ↦ ⟨m n, hP'_range n⟩⟩
  have hbound : ∀ n : ℕ, ‖P' n y - y‖ ≤ (1 / ((n : ℝ) + 1)) * ‖y‖ + ‖P n y - y‖ := fun n ↦ by
    have hsplit : P' n y - y = (P' n - P n) y + (P n y - y) := by
      change P' n y - y = (P' n y - P n y) + (P n y - y); abel
    have h1 := norm_add_le ((P' n - P n) y) (P n y - y)
    have h2 := (P' n - P n).le_opNorm y
    have h3 : ‖P' n - P n‖ * ‖y‖ ≤ (1 / ((n : ℝ) + 1)) * ‖y‖ := by
      rw [norm_sub_rev (P' n) (P n)]
      exact mul_le_mul_of_nonneg_right (hnorm_inv n) (norm_nonneg y)
    rw [hsplit]; linarith
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖y‖) F (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖y‖).mono_left
        (hF.trans Nat.cofinite_eq_atTop.le)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa only [add_zero] using ht1.add (hP.tendsto_norm_sub y))

/-- If a Banach space `X` has the `F`-$\pi$-property for a filter `F ≤ Filter.cofinite` and `x` is
a dense sequence in `X`, then `X` admits a witnessing `F`-$\pi$-basis whose ranges lie in finite
initial linear spans of `x`. -/
theorem HasFilterPiProperty.exists_isFilterPiBasis_range_le_span
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite) (hX : HasFilterPiProperty 𝕜 F X)
    {x : ℕ → X} (hx : DenseRange x) :
    ∃ P' : ℕ → X →L[𝕜] X,
      IsFilterPiBasis F P' ∧
      ∀ n : ℕ, ∃ m : ℕ,
        LinearMap.range (P' n : X →ₗ[𝕜] X) ≤ Submodule.span 𝕜 (x '' (Finset.range m : Set ℕ)) :=
  let ⟨_, hP⟩ := hX; hP.exists_range_le_span hF hx

end Complete

end JRZPerturbation

end Papers.arxiv_2508_21242
