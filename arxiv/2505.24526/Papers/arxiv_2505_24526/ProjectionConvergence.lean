module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.ProjectionBound

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite-Dimensional Polyhedral Approximation, Convergence, and Attainment in `ℓ_∞`

This module proves that the maximal relative projection constants $\lambda_{\mathbb{K}}(n, N)$
converge to the maximal absolute projection constant $\lambda_{\mathbb{K}}(n)$ as $N \to \infty$,
deduces the unconditional König–Tomczak-Jaegermann bound $\lambda_{\mathbb{K}}(n) \le
\delta_{\mathbb{K}}(n)$, and proves via Auerbach bases and pointwise norm compactness that
$\lambda_{\mathbb{K}}(n)$ is attained by an `n`-dimensional subspace of `lp (fun _ : ℕ ↦ 𝕜) ∞`,
for Tomasz Kobos, *Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.exists_mem_nhds_and_eventually_of_clusterPt_pi`: extracting indices
  from a product-topology cluster point satisfying an eventually holding predicate and finite-coord
  neighborhoods.
- `Papers.arxiv_2505_24526.exists_finite_sphere_net`,
  `Papers.arxiv_2505_24526.piDualEvalCLM`,
  `Papers.arxiv_2505_24526.projectionConstant_toReal_le_of_bounds`,
  `Papers.arxiv_2505_24526.exists_piLp_top_near_isometry_dual`: finite `δ`-net near-isometric
  embedding of finite-dimensional normed spaces into `PiLp ∞ (Fin M)` via unit dual functionals.
- `Papers.arxiv_2505_24526.tendsto_maxRelProjectionConstant`: convergence
  $\lambda_{\mathbb{K}}(n, N) \to \lambda_{\mathbb{K}}(n)$ as $N \to \infty$.
- `Papers.arxiv_2505_24526.maxProjectionConstant_le_konigTomczakBound`: unconditional upper
  bound $\lambda_{\mathbb{K}}(n) \le \delta_{\mathbb{K}}(n)$ for all `n : ℕ`.
- `Papers.arxiv_2505_24526.exists_submodule_lp_top_eq_maxProjectionConstant`: realization of
  $\lambda_{\mathbb{K}}(n)$ by an `n`-dimensional subspace of `lp (fun _ : ℕ ↦ 𝕜) ∞`.

## Source correspondence

Corresponds to Section 1 (line 69) and Remark 2.1 (`\label{remprojconst}`, lines 295–309) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

universe u v

/-! ### 1. Convergence $\lambda_{\mathbb{K}}(n, N) \to \lambda_{\mathbb{K}}(n)$ and Upper Bound -/

section ConvergenceAndUpperBound

private lemma norm_inv_smul_eq_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {x : E} (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1 := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma finrank_piLp_top_fin (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) = N := by
  rw [(WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).finrank_eq, Module.finrank_fin_fun]

/-- Extracting an index `m` meeting a product-topology neighborhood on finitely many coordinates
together with an eventually true predicate from a `ClusterPt`. -/
theorem exists_mem_nhds_and_eventually_of_clusterPt_pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {p_seq : ℕ → ∀ i, X i} {p : ∀ i, X i}
    (hp : ClusterPt p (Filter.map p_seq Filter.atTop))
    {s : Finset ι} {U : ∀ i, Set (X i)} (hU : ∀ i ∈ s, U i ∈ nhds (p i))
    {P : ℕ → Prop} (hP : ∀ᶠ m in Filter.atTop, P m) :
    ∃ m : ℕ, P m ∧ ∀ i ∈ s, p_seq m i ∈ U i := by
  have hfreq : ∃ᶠ m in Filter.atTop, p_seq m ∈ Set.pi (s : Set ι) U :=
    Filter.frequently_map.mp ((clusterPt_iff_frequently.mp hp) (Set.pi (s : Set ι) U)
      (set_pi_mem_nhds s.finite_toSet hU))
  obtain ⟨m, hmU, hmP⟩ := (hfreq.and_eventually hP).exists
  exact ⟨m, hmP, fun i hi ↦ hmU i hi⟩

/-- Existence of a finite `τ`-net on the unit sphere of any nontrivial finite-dimensional normed
space over `𝕜`. -/
theorem exists_finite_sphere_net {𝕜 : Type*} [RCLike 𝕜] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [Nontrivial X]
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (M : ℕ) (_ : Nonempty (Fin M)) (c : Fin M → X),
      (∀ a, ‖c a‖ = 1) ∧ ∀ z : X, ‖z‖ = 1 → ∃ a : Fin M, ‖z - c a‖ < τ := by
  classical
  have _ : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  obtain ⟨t, htS, ht_fin, ht_cov⟩ := (isCompact_sphere (0 : X) 1).finite_cover_balls hτ
  let F : Finset X := ht_fin.toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨c, hcF, _⟩ := Set.mem_iUnion₂.mp (ht_cov (by
      rw [Metric.mem_sphere, dist_zero_right]; exact norm_inv_smul_eq_one (𝕜 := 𝕜) hx₀))
    exact ⟨c, ht_fin.mem_toFinset.mpr hcF⟩
  let eF : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, ⟨eF.symm ⟨hF_ne.choose, hF_ne.choose_spec⟩⟩, fun a ↦ (eF a).1,
    fun a ↦ ?_, fun z hz ↦ ?_⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using htS (ht_fin.mem_toFinset.mp (eF a).2)
  · obtain ⟨c, hc_mem, hzc⟩ := Set.mem_iUnion₂.mp
      (ht_cov (by rwa [Metric.mem_sphere, dist_zero_right]))
    let a : Fin F.card := eF.symm ⟨c, ht_fin.mem_toFinset.mpr hc_mem⟩
    refine ⟨a, ?_⟩
    have ha : (eF a).1 = c := congrArg Subtype.val (eF.apply_symm_apply _)
    dsimp only; rw [ha, ← dist_eq_norm]; exact Metric.mem_ball.mp hzc

/-- Continuous evaluation map `X →L[𝕜] PiLp ∞ (fun _ : Fin M ↦ 𝕜)` induced by a family of
continuous linear functionals `φ : Fin M → StrongDual 𝕜 X`. -/
noncomputable def piDualEvalCLM {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {M : ℕ} (φ : Fin M → StrongDual 𝕜 X) :
    X →L[𝕜] PiLp ∞ (fun _ : Fin M ↦ 𝕜) where
  toFun y := WithLp.toLp ∞ fun k ↦ φ k y
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  cont :=
    (PiLp.continuous_toLp ∞ (fun _ : Fin M ↦ 𝕜)).comp (continuous_pi fun k ↦ (φ k).continuous)

/-- Multiplicative stability of the absolute projection constant under two-sided linear norm
bounds. -/
theorem projectionConstant_toReal_le_of_bounds {𝕜 : Type*} [RCLike 𝕜] {E F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗ[𝕜] F) {C_to C_inv : ℝ} (hC_to : 0 ≤ C_to) (hC_inv : 0 ≤ C_inv)
    (h_to : ∀ x, ‖e x‖ ≤ C_to * ‖x‖) (h_inv : ∀ y, ‖e.symm y‖ ≤ C_inv * ‖y‖) :
    (NormedSpace.projectionConstant 𝕜 F).toReal ≤
      C_to * C_inv * (NormedSpace.projectionConstant 𝕜 E).toReal := by
  let T : E ≃L[𝕜] F := e.toContinuousLinearEquivOfBounds C_to C_inv h_to h_inv
  have hfinE : NormedSpace.projectionConstant 𝕜 E ≠ ⊤ :=
    (NormedSpace.projectionConstant_lt_top_of_finiteDimensional (𝕜 := 𝕜) E).ne
  have hprod : ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ *
      NormedSpace.projectionConstant 𝕜 E ≤
      ENNReal.ofReal (C_to * C_inv) * NormedSpace.projectionConstant 𝕜 E := by
    rw [ENNReal.ofReal_mul hC_to]
    have h1 : ‖(T : E →L[𝕜] F)‖ₑ ≤ ENNReal.ofReal C_to := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ hC_to h_to)
    have h2 : ‖(T.symm : F →L[𝕜] E)‖ₑ ≤ ENNReal.ofReal C_inv := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ hC_inv h_inv)
    gcongr
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinE)
    (T.projectionConstant_le.trans hprod)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC_to hC_inv)] at hto

/-- Near-isometric `(1 - δ)`-embedding of a nontrivial finite-dimensional normed space `X` into
`PiLp ∞ (Fin M)` induced by unit dual functionals `φ : Fin M → StrongDual 𝕜 X`. -/
theorem exists_piLp_top_near_isometry_dual {𝕜 : Type*} [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [Nontrivial X]
    {δ : ℝ} (hδ_pos : 0 < δ) (h1δ_pos : 0 < 1 - δ) :
    ∃ (M : ℕ) (_ : Nonempty (Fin M)) (φ : Fin M → StrongDual 𝕜 X)
      (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin M ↦ 𝕜))) (e : X ≃ₗ[𝕜] Y),
      (∀ k, ‖φ k‖ = 1) ∧
      (∀ x : X, (e x : PiLp ∞ (fun _ : Fin M ↦ 𝕜)) = piDualEvalCLM φ x) ∧
      (∀ x : X, ‖(e x : PiLp ∞ (fun _ : Fin M ↦ 𝕜))‖ ≤ ‖x‖) ∧
      (∀ x : X, (1 - δ) * ‖x‖ ≤ ‖(e x : PiLp ∞ (fun _ : Fin M ↦ 𝕜))‖) := by
  classical
  obtain ⟨M, hM, c, hc_unit, hc_net⟩ := exists_finite_sphere_net (𝕜 := 𝕜) X hδ_pos
  have hck : ∀ k : Fin M, ‖c k‖ ≠ 0 := fun k ↦ by rw [hc_unit k]; exact one_ne_zero
  choose φ hφ_norm hφ_val using fun k : Fin M ↦ exists_dual_vector 𝕜 (c k) (hck k)
  let J₀ : X →L[𝕜] PiLp ∞ (fun _ : Fin M ↦ 𝕜) := piDualEvalCLM φ
  have hJ₀_le (y : X) : ‖J₀ y‖ ≤ ‖y‖ := by
    rw [PiLp.norm_eq_ciSup]
    exact ciSup_le fun k ↦
      ((φ k).le_opNorm y).trans_eq (by rw [hφ_norm k, one_mul])
  have hJ₀_low (y : X) : (1 - δ) * ‖y‖ ≤ ‖J₀ y‖ := by
    by_cases hy : y = 0
    · subst hy; simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let z : X := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
      obtain ⟨k, hkz⟩ := hc_net z (norm_inv_smul_eq_one (𝕜 := 𝕜) hy)
      have h1 : ‖φ k (c k)‖ = 1 := by rw [hφ_val k, hc_unit k, RCLike.ofReal_one, norm_one]
      have h2 : ‖φ k (c k - z)‖ ≤ δ :=
        ((φ k).le_opNorm _).trans (by rw [hφ_norm k, one_mul, norm_sub_rev]; exact hkz.le)
      have hsub := norm_sub_norm_le (φ k (c k)) (φ k (c k - z))
      rw [← (φ k).map_sub, sub_sub_cancel, h1] at hsub
      have hJk : ‖(J₀ z).ofLp k‖ = ‖φ k z‖ := rfl
      have hnz : 1 - δ ≤ ‖J₀ z‖ :=
        (by linarith [hJk] : 1 - δ ≤ ‖(J₀ z).ofLp k‖).trans (PiLp.norm_apply_le (J₀ z) k)
      have hJ₀z : ‖J₀ z‖ = ‖y‖⁻¹ * ‖J₀ y‖ := by
        dsimp [z]; rw [J₀.map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr hy_pos.le)]
      rw [hJ₀z, le_inv_mul_iff₀ hy_pos, mul_comm] at hnz; exact hnz
  have hJ₀_inj : Function.Injective J₀.toLinearMap := fun x₁ x₂ h ↦ by
    have h0 : (1 - δ) * ‖x₁ - x₂‖ ≤ 0 := (hJ₀_low (x₁ - x₂)).trans (by
      change ‖J₀.toLinearMap (x₁ - x₂)‖ ≤ 0
      rw [J₀.toLinearMap.map_sub, h, sub_self, norm_zero])
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))
  exact ⟨M, hM, φ, LinearMap.range J₀.toLinearMap, LinearEquiv.ofInjective J₀.toLinearMap hJ₀_inj,
    hφ_norm, fun _ ↦ rfl, hJ₀_le, hJ₀_low⟩

private lemma exists_piLp_top_near_isometry {𝕜 : Type*} [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [Nontrivial X]
    {δ : ℝ} (hδ_pos : 0 < δ) (h1δ_pos : 0 < 1 - δ) :
    ∃ (M : ℕ) (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin M ↦ 𝕜))) (e : X ≃ₗ[𝕜] Y),
      (∀ x : X, ‖(e x : PiLp ∞ (fun _ : Fin M ↦ 𝕜))‖ ≤ ‖x‖) ∧
      (∀ x : X, (1 - δ) * ‖x‖ ≤ ‖(e x : PiLp ∞ (fun _ : Fin M ↦ 𝕜))‖) := by
  obtain ⟨M, _, _, Y, e, _, _, hle, hlow⟩ :=
    exists_piLp_top_near_isometry_dual (𝕜 := 𝕜) X hδ_pos h1δ_pos
  exact ⟨M, Y, e, hle, hlow⟩

/-- Convergence $\lambda_{\mathbb{K}}(n, N) \to \lambda_{\mathbb{K}}(n)$ as $N \to \infty$
(Remark 2.1, line 297). -/
theorem tendsto_maxRelProjectionConstant (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Filter.Tendsto (fun N ↦ maxRelProjectionConstant 𝕜 n N) Filter.atTop
      (nhds (maxProjectionConstant 𝕜 n)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxProjectionConstant_zero, maxRelProjectionConstant_zero]
  · rw [Metric.tendsto_atTop]; intro ε hε
    let ε' : ℝ := min ε 1
    have hε' : 0 < ε' := lt_min hε zero_lt_one
    let μ : ℝ := maxProjectionConstant 𝕜 n
    have hμ_ge : 1 ≤ μ := one_le_maxProjectionConstant 𝕜 hn
    have hne : {r : ℝ | ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
        FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
        r = (NormedSpace.projectionConstant 𝕜 Y).toReal}.Nonempty := by
      let j := NormedSpace.toLpNatTopLinearIsometry 𝕜 (EuclideanSpace 𝕜 (Fin n))
      exact ⟨_, LinearMap.range j.toLinearMap, Module.Finite.equiv j.equivRange.toLinearEquiv,
        j.equivRange.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin, rfl⟩
    obtain ⟨_, ⟨X, hfd, hdim, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup hne (by rw [← maxProjectionConstant_def]; linarith :
        μ - ε' / 2 < sSup _)
    have _ : FiniteDimensional 𝕜 X := hfd
    have _ : Nontrivial X := (Module.finrank_pos_iff (R := 𝕜) (M := X)).mp (by omega)
    let δ : ℝ := min (1 / 2) (ε' / (2 * μ))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have h1δ_pos : 0 < 1 - δ := by linarith [min_le_left (1 / 2) (ε' / (2 * μ))]
    obtain ⟨M, Y_J, eJY, hJ₀_le, hJ₀_low⟩ :=
      exists_piLp_top_near_isometry (𝕜 := 𝕜) X hδ_pos h1δ_pos
    have hY_dim : Module.finrank 𝕜 Y_J = n := eJY.finrank_eq.symm.trans hdim
    have hn_le_M : n ≤ M :=
      hY_dim.symm.trans_le ((Submodule.finrank_le Y_J).trans_eq (finrank_piLp_top_fin 𝕜 M))
    have _ : FiniteDimensional 𝕜 Y_J := Module.Finite.equiv eJY
    have hT_le : (NormedSpace.projectionConstant 𝕜 X).toReal ≤
        (1 - δ)⁻¹ * Y_J.relativeProjectionConstant.toReal := by
      have hpcY : NormedSpace.projectionConstant 𝕜 Y_J = Y_J.relativeProjectionConstant := by
        simpa [Submodule.range_subtype] using
          NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top Y_J.subtypeₗᵢ
      have hcle := projectionConstant_toReal_le_of_bounds eJY.symm
        (C_to := (1 - δ)⁻¹) (C_inv := 1) (by positivity) zero_le_one
        (fun y ↦ by
          have h := hJ₀_low (eJY.symm y)
          rw [congrArg Subtype.val (eJY.apply_symm_apply y)] at h
          change ‖eJY.symm y‖ ≤ (1 - δ)⁻¹ * ‖y.1‖
          rwa [inv_mul_eq_div, le_div_iff₀' h1δ_pos])
        (fun x ↦ by
          change ‖(eJY x : PiLp ∞ (fun _ : Fin M ↦ 𝕜))‖ ≤ 1 * ‖x‖
          rw [one_mul]; exact hJ₀_le x)
      rwa [hpcY, mul_one] at hcle
    have hM_le : (1 - δ) * (NormedSpace.projectionConstant 𝕜 X).toReal ≤
        maxRelProjectionConstant 𝕜 n M := by
      have h1 : (1 - δ) * (NormedSpace.projectionConstant 𝕜 X).toReal ≤
          Y_J.relativeProjectionConstant.toReal := by
        calc (1 - δ) * (NormedSpace.projectionConstant 𝕜 X).toReal
            ≤ (1 - δ) * ((1 - δ)⁻¹ * Y_J.relativeProjectionConstant.toReal) := by gcongr
          _ = Y_J.relativeProjectionConstant.toReal := by field_simp [h1δ_pos.ne']
      exact h1.trans (le_maxRelProjectionConstant Y_J hY_dim)
    refine ⟨M, fun N hMN ↦ ?_⟩
    have hN_le : maxRelProjectionConstant 𝕜 n N ≤ μ :=
      maxRelProjectionConstant_le_maxProjectionConstant 𝕜 (hn_le_M.trans hMN)
    have hN_ge : μ - ε < maxRelProjectionConstant 𝕜 n N := by
      have hmono := hM_le.trans (maxRelProjectionConstant_mono 𝕜 hn_le_M hMN)
      have hδμ : δ * μ ≤ ε' / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by
          field_simp [(by positivity : 0 < μ).ne'])
      have hmul : (1 - δ) * (μ - ε' / 2) ≤ (1 - δ) * (NormedSpace.projectionConstant 𝕜 X).toReal :=
        mul_le_mul_of_nonneg_left hr.le h1δ_pos.le
      have hε'le : ε' ≤ ε := min_le_left _ _
      nlinarith
    change |maxRelProjectionConstant 𝕜 n N - μ| < ε
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hN_le)]; linarith

/-- Absolute König–Tomczak-Jaegermann bound $\lambda_{\mathbb{K}}(n) \le \delta_{\mathbb{K}}(n)$
for all `n : ℕ`. -/
theorem maxProjectionConstant_le_konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    maxProjectionConstant 𝕜 n ≤ konigTomczakBound 𝕜 n :=
  le_of_tendsto (tendsto_maxRelProjectionConstant 𝕜 n)
    (Filter.Eventually.of_forall (maxRelProjectionConstant_le_konigTomczakBound 𝕜 n))

end ConvergenceAndUpperBound

/-! ### 2. Attainment of $\lambda_{\mathbb{K}}(n)$ in $\ell_\infty$ (`Remark 2.1`) -/

section Attainment

private structure LimVec (E : Type u) (p : E → ℝ) : Type u where
  val : E

private lemma limVec_ext {E : Type u} {p : E → ℝ} {a b : LimVec E p} (h : a.val = b.val) :
    a = b := by cases a; cases b; cases h; rfl

private local instance instLimVecAddCommGroup {E : Type u} {p : E → ℝ} [AddCommGroup E] :
    AddCommGroup (LimVec E p) where
  zero := ⟨0⟩; add a b := ⟨a.val + b.val⟩; neg a := ⟨-a.val⟩; sub a b := ⟨a.val - b.val⟩
  nsmul k a := ⟨k • a.val⟩; zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := limVec_ext (add_assoc a.val b.val c.val)
  zero_add a := limVec_ext (zero_add a.val); add_zero a := limVec_ext (add_zero a.val)
  nsmul_zero a := limVec_ext (zero_smul ℕ a.val)
  nsmul_succ k a := limVec_ext (succ_nsmul a.val k)
  sub_eq_add_neg a b := limVec_ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := limVec_ext (zero_smul ℤ a.val)
  zsmul_succ' k a := limVec_ext (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := limVec_ext (SubNegMonoid.zsmul_neg' k a.val)
  neg_add_cancel a := limVec_ext (neg_add_cancel a.val)
  add_comm a b := limVec_ext (add_comm a.val b.val)

private local instance instLimVecModule {𝕜 : Type u} {E : Type u} {p : E → ℝ} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] : Module 𝕜 (LimVec E p) where
  smul r a := ⟨r • a.val⟩; one_smul a := limVec_ext (one_smul 𝕜 a.val)
  mul_smul r s a := limVec_ext (mul_smul r s a.val); smul_zero r := limVec_ext (smul_zero r)
  smul_add r a b := limVec_ext (smul_add r a.val b.val)
  add_smul r s a := limVec_ext (add_smul r s a.val)
  zero_smul a := limVec_ext (zero_smul 𝕜 a.val)

private local instance instLimVecNorm {E : Type u} {p : E → ℝ} : Norm (LimVec E p) where
  norm a := p a.val

private def limVecEquiv (𝕜 : Type u) (E : Type u) (p : E → ℝ) [Semiring 𝕜] [AddCommGroup E]
    [Module 𝕜 E] : LimVec E p ≃ₗ[𝕜] E where
  toFun := LimVec.val; invFun x := ⟨x⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma abs_sub_le_mul_of_subadditive {E : Type*} [SeminormedAddCommGroup E] (p : E → ℝ)
    {C : ℝ} (hp_tri : ∀ x y : E, p (x + y) ≤ p x + p y) (hp_ub : ∀ x : E, p x ≤ C * ‖x‖)
    (x y : E) : |p x - p y| ≤ C * ‖x - y‖ := by
  have hle (a b : E) : p a - p b ≤ C * ‖a - b‖ := by
    have h := hp_tri b (a - b); rw [add_sub_cancel] at h; linarith [hp_ub (a - b)]
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa only [norm_sub_rev] using hle y x⟩

private lemma hom_le_of_sphere_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f g : E → ℝ} {C : ℝ}
    (hf_hom : ∀ (c : 𝕜) (x : E), f (c • x) = ‖c‖ * f x)
    (hg_hom : ∀ (c : 𝕜) (x : E), g (c • x) = ‖c‖ * g x)
    (hsph : ∀ z : E, ‖z‖ = 1 → f z ≤ C * g z) (x : E) : f x ≤ C * g x := by
  by_cases hx : x = 0
  · subst hx; simp [show f 0 = 0 by simpa using hf_hom 0 0, show g 0 = 0 by simpa using hg_hom 0 0]
  · let z : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hz : ‖z‖ = 1 := norm_inv_smul_eq_one (𝕜 := 𝕜) hx
    have hxz : ((‖x‖ : ℝ) : 𝕜) • z = x := by
      dsimp [z]; rw [smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), RCLike.ofReal_one, one_smul]
    have hfx : f x = ‖x‖ * f z := by
      conv_lhs => rw [← hxz, hf_hom, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
    have hgx : g x = ‖x‖ * g z := by
      conv_lhs => rw [← hxz, hg_hom, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
    rw [hfx, hgx]; nlinarith [hsph z hz, norm_nonneg x]

private lemma clusterPt_norm_axioms {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : ℕ} (p_seq : ℕ → E → ℝ) {p₀ : E → ℝ}
    (hp_hom : ∀ m (c : 𝕜) (x : E), p_seq m (c • x) = ‖c‖ * p_seq m x)
    (hp_tri : ∀ m (x y : E), p_seq m (x + y) ≤ p_seq m x + p_seq m y)
    (hp₀_mem : ∀ x : E, ‖x‖ ≤ p₀ x ∧ p₀ x ≤ (n : ℝ) * ‖x‖)
    (hp₀_cl : ClusterPt p₀ (Filter.map p_seq Filter.atTop)) :
    (∀ (c : 𝕜) (x : E), p₀ (c • x) = ‖c‖ * p₀ x) ∧
    (∀ x y : E, p₀ (x + y) ≤ p₀ x + p₀ y) ∧ (∀ x : E, p₀ x = 0 ↔ x = 0) := by
  classical
  have hnh (z : E) {δ : ℝ} (hδ : 0 < δ) : {r : ℝ | |r - p₀ z| < δ} ∈ nhds (p₀ z) :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hδ)
  refine ⟨fun c x ↦ ?_, fun x y ↦ ?_, fun x ↦ ⟨fun hx0 ↦ ?_, ?_⟩⟩
  · by_contra hne
    let δ : ℝ := |p₀ (c • x) - ‖c‖ * p₀ x| / (2 * (‖c‖ + 1))
    have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
    obtain ⟨m, _, hm⟩ := exists_mem_nhds_and_eventually_of_clusterPt_pi hp₀_cl (s := {c • x, x})
      (fun z _ ↦ hnh z hδ) (Filter.Eventually.of_forall fun _ ↦ trivial)
    have h1 : |p_seq m (c • x) - p₀ (c • x)| < δ := by simpa using hm (c • x) (by simp)
    have h2 : |p_seq m x - p₀ x| < δ := by simpa using hm x (by simp)
    have htri : |p₀ (c • x) - ‖c‖ * p₀ x| ≤
        |p₀ (c • x) - p_seq m (c • x)| + ‖c‖ * |p_seq m x - p₀ x| := by
      have hid : p₀ (c • x) - ‖c‖ * p₀ x =
          (p₀ (c • x) - p_seq m (c • x)) + ‖c‖ * (p_seq m x - p₀ x) := by
        rw [hp_hom m c x]; ring
      rw [hid]; refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (norm_nonneg c)]
    rw [abs_sub_comm] at h1
    have heq : (1 + ‖c‖) * δ = |p₀ (c • x) - ‖c‖ * p₀ x| / 2 := by
      dsimp [δ]; field_simp [(by positivity : 0 < ‖c‖ + 1).ne']; ring
    nlinarith [norm_nonneg c, abs_pos.mpr (sub_ne_zero.mpr hne)]
  · by_contra hlt; rw [not_le] at hlt
    let δ : ℝ := (p₀ (x + y) - (p₀ x + p₀ y)) / 4
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨m, _, hm⟩ := exists_mem_nhds_and_eventually_of_clusterPt_pi hp₀_cl
      (s := {x + y, x, y}) (fun z _ ↦ hnh z hδ)
      (Filter.Eventually.of_forall fun _ ↦ trivial)
    have h1 := (abs_lt.mp (by simpa using hm (x + y) (by simp))).1
    have h2 := (abs_lt.mp (by simpa using hm x (by simp))).2
    have h3 := (abs_lt.mp (by simpa using hm y (by simp))).2
    dsimp [δ] at h1 h2 h3; linarith [hp_tri m x y]
  · exact norm_eq_zero.mp (le_antisymm (hx0 ▸ (hp₀_mem x).1) (norm_nonneg x))
  · rintro rfl; exact le_antisymm (by simpa using (hp₀_mem 0).2) (le_trans (norm_nonneg 0)
      (hp₀_mem 0).1)

private lemma exists_equiv_bounds_of_clusterPt {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E] {n : ℕ}
    (p_seq : ℕ → E → ℝ) {p₀ : E → ℝ}
    (hp_hom : ∀ m (c : 𝕜) (x : E), p_seq m (c • x) = ‖c‖ * p_seq m x)
    (hp_tri : ∀ m (x y : E), p_seq m (x + y) ≤ p_seq m x + p_seq m y)
    (hp_bounds : ∀ m (x : E), ‖x‖ ≤ p_seq m x ∧ p_seq m x ≤ (n : ℝ) * ‖x‖)
    (hp₀_hom : ∀ (c : 𝕜) (x : E), p₀ (c • x) = ‖c‖ * p₀ x)
    (hp₀_tri : ∀ x y : E, p₀ (x + y) ≤ p₀ x + p₀ y)
    (hp₀_bounds : ∀ x : E, ‖x‖ ≤ p₀ x ∧ p₀ x ≤ (n : ℝ) * ‖x‖)
    (hp₀_cl : ClusterPt p₀ (Filter.map p_seq Filter.atTop)) {τ : ℝ} (hτ : 0 < τ) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ (∀ x : E, p_seq m x ≤ (1 + (2 * (n : ℝ) + 1) * τ) * p₀ x) ∧
      (∀ x : E, p₀ x ≤ (1 + (2 * (n : ℝ) + 1) * τ) * p_seq m x) := by
  classical
  obtain ⟨M, _, c, _, hc_net⟩ := exists_finite_sphere_net (𝕜 := 𝕜) E hτ
  have hU : ∀ z ∈ Finset.univ.image c, {r : ℝ | |r - p₀ z| < τ} ∈ nhds (p₀ z) := fun z _ ↦
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hτ)
  obtain ⟨m, hm_ge, hm_net⟩ := exists_mem_nhds_and_eventually_of_clusterPt_pi hp₀_cl hU
    (Filter.eventually_ge_atTop m₀)
  have hunit_le (z : E) (hz : ‖z‖ = 1) :
      p_seq m z ≤ (1 + (2 * (n : ℝ) + 1) * τ) * p₀ z ∧
      p₀ z ≤ (1 + (2 * (n : ℝ) + 1) * τ) * p_seq m z := by
    obtain ⟨a, ha⟩ := hc_net z hz
    have h1 := (abs_sub_le_mul_of_subadditive (p_seq m) (hp_tri m)
      (fun w ↦ (hp_bounds m w).2) z (c a)).trans
      (mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg n))
    have h2 : |p_seq m (c a) - p₀ (c a)| < τ := by
      simpa using hm_net (c a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    have h3 := (abs_sub_le_mul_of_subadditive p₀ hp₀_tri
      (fun w ↦ (hp₀_bounds w).2) (c a) z).trans
      (show (n : ℝ) * ‖c a - z‖ ≤ (n : ℝ) * τ by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg n))
    have hdiff : |p_seq m z - p₀ z| ≤ (2 * (n : ℝ) + 1) * τ := by
      have hid : p_seq m z - p₀ z =
          (p_seq m z - p_seq m (c a)) + (p_seq m (c a) - p₀ (c a)) + (p₀ (c a) - p₀ z) := by
        ring
      have htri1 := abs_add_le (p_seq m z - p_seq m (c a) + (p_seq m (c a) - p₀ (c a)))
        (p₀ (c a) - p₀ z)
      have htri2 := abs_add_le (p_seq m z - p_seq m (c a)) (p_seq m (c a) - p₀ (c a))
      rw [hid]; linarith
    have := abs_sub_le_iff.mp hdiff
    have hlo0 : 1 ≤ p₀ z := by linarith [(hp₀_bounds z).1]
    have hlom : 1 ≤ p_seq m z := by linarith [(hp_bounds m z).1]
    constructor <;> nlinarith [show 0 ≤ (2 * (n : ℝ) + 1) * τ by positivity]
  refine ⟨m, hm_ge, hom_le_of_sphere_le (hp_hom m) hp₀_hom (fun z hz ↦ (hunit_le z hz).1),
    hom_le_of_sphere_le hp₀_hom (hp_hom m) (fun z hz ↦ (hunit_le z hz).2)⟩

private lemma exists_auerbach_bounds {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n) :
    ∃ T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ≃ₗ[𝕜] X,
      ∀ x : PiLp ∞ (fun _ : Fin n ↦ 𝕜), ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (n : ℝ) * ‖x‖ := by
  obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := 𝕜) (E := X)
  let e_fin : Fin (Module.finrank 𝕜 X) ≃ Fin n := finCongr hdim
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nonempty (Fin (Module.finrank 𝕜 X)) := ⟨e_fin.symm ⟨0, hn⟩⟩
  let e_pi : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 X) → 𝕜) :=
    { toFun := fun x j ↦ x.ofLp (e_fin j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl,
      invFun := fun f ↦ WithLp.toLp ∞ fun i ↦ f (e_fin.symm i),
      left_inv := fun x ↦ by ext i; simp, right_inv := fun f ↦ by ext j; simp }
  let T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ≃ₗ[𝕜] X := e_pi.trans b.equivFun.symm
  have hrepr (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) (j : Fin (Module.finrank 𝕜 X)) :
      b.repr (T x) j = x.ofLp (e_fin j) := by
    rw [← b.equivFun_apply (T x)]; exact congrFun (b.equivFun.apply_symm_apply (e_pi x)) j
  refine ⟨T, fun x ↦ ⟨?_, ?_⟩⟩
  · have hnorm_eq : ‖WithLp.toLp ∞ (fun j ↦ b.repr (T x) j)‖ = ‖x‖ := by
      simp_rw [hrepr, PiLp.norm_eq_ciSup]
      refine le_antisymm
        (ciSup_le fun j ↦ le_ciSup (Finite.bddAbove_range fun i ↦ ‖x.ofLp i‖) (e_fin j))
        (ciSup_le fun i ↦ ?_)
      rw [← e_fin.apply_symm_apply i]
      exact le_ciSup (Finite.bddAbove_range fun j ↦ ‖x.ofLp (e_fin j)‖) (e_fin.symm i)
    exact hnorm_eq ▸ hb.norm_toLp_top_repr_le (T x)
  · calc ‖T x‖ ≤ ∑ j : Fin (Module.finrank 𝕜 X), ‖b.repr (T x) j‖ := hb.norm_le_sum_norm_repr _
      _ = ∑ j : Fin (Module.finrank 𝕜 X), ‖x.ofLp (e_fin j)‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hrepr]
      _ ≤ ∑ _j : Fin (Module.finrank 𝕜 X), ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦ PiLp.norm_apply_le x (e_fin j)
      _ = (n : ℝ) * ‖x‖ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hdim]

private lemma projectionConstant_ge_of_approx {𝕜 : Type u} [RCLike 𝕜] {E₀ : Type u}
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [FiniteDimensional 𝕜 E₀] [Nontrivial E₀]
    {n : ℕ} {μ : ℝ} (X_seq : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (hfd_seq : ∀ m, FiniteDimensional 𝕜 (X_seq m))
    (hpc_seq : ∀ m : ℕ, μ - 1 / ((m : ℝ) + 1) <
      (NormedSpace.projectionConstant 𝕜 (X_seq m)).toReal)
    (T_seq : ∀ m, E₀ ≃ₗ[𝕜] X_seq m)
    (hT_bounds : ∀ m (x : E₀), ‖x‖ ≤ ‖T_seq m x‖ ∧ ‖T_seq m x‖ ≤ (n : ℝ) * ‖x‖)
    {p₀ : E₀ → ℝ} (hp₀_b : ∀ x : E₀, ‖x‖ ≤ p₀ x ∧ p₀ x ≤ (n : ℝ) * ‖x‖)
    (hp₀_hom : ∀ (c : 𝕜) (x : E₀), p₀ (c • x) = ‖c‖ * p₀ x)
    (hp₀_tri : ∀ x y : E₀, p₀ (x + y) ≤ p₀ x + p₀ y)
    (hp₀_cl : ClusterPt p₀ (Filter.map (fun m x ↦ ‖T_seq m x‖) Filter.atTop))
    (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] [FiniteDimensional 𝕜 L]
    (hL_dim : Module.finrank 𝕜 L = n) (eLE₀ : L ≃ₗ[𝕜] E₀)
    (hL_norm : ∀ z : L, ‖z‖ = p₀ (eLE₀ z)) :
    μ ≤ (NormedSpace.projectionConstant 𝕜 L).toReal := by
  let p_seq : ℕ → E₀ → ℝ := fun m x ↦ ‖T_seq m x‖
  have hp_hom (m : ℕ) (c : 𝕜) (x : E₀) : p_seq m (c • x) = ‖c‖ * p_seq m x := by
    dsimp [p_seq]; rw [(T_seq m).map_smul]; exact norm_smul c (T_seq m x)
  have hp_tri (m : ℕ) (x y : E₀) : p_seq m (x + y) ≤ p_seq m x + p_seq m y := by
    dsimp [p_seq]; rw [(T_seq m).map_add]; exact norm_add_le _ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / ε)
  let δ : ℝ := min 1 (ε / (6 * (√(n : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let τ : ℝ := δ / (2 * (n : ℝ) + 1)
  obtain ⟨m, hm_ge, hm_ub, hm_lb⟩ := exists_equiv_bounds_of_clusterPt p_seq hp_hom hp_tri
    hT_bounds hp₀_hom hp₀_tri hp₀_b hp₀_cl (τ := τ) (div_pos hδ_pos (by positivity)) m₀
  have hC_eq : 1 + (2 * (n : ℝ) + 1) * τ = 1 + δ := by
    dsimp [τ]; field_simp [(by positivity : 0 < 2 * (n : ℝ) + 1).ne']
  rw [hC_eq] at hm_ub hm_lb
  have _ : FiniteDimensional 𝕜 (X_seq m) := hfd_seq m
  let e_m : L ≃ₗ[𝕜] X_seq m := eLE₀.trans (T_seq m)
  have hpc_le := projectionConstant_toReal_le_of_bounds e_m (C_to := 1 + δ) (C_inv := 1 + δ)
    (by positivity) (by positivity)
    (fun v ↦ by simpa [e_m, p_seq, hL_norm] using hm_ub (eLE₀ v))
    (fun y ↦ by
      have hy := hm_lb ((T_seq m).symm y)
      change ‖e_m.symm y‖ ≤ (1 + δ) * ‖y‖
      rw [hL_norm, show eLE₀ (e_m.symm y) = (T_seq m).symm y by simp [e_m]]
      simpa [p_seq] using hy)
  have hpcL_sqrt : (NormedSpace.projectionConstant 𝕜 L).toReal ≤ √(n : ℝ) := by
    have h1 := NormedSpace.projectionConstant_le_sqrt_finrank (𝕜 := 𝕜) L
    rw [hL_dim] at h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg n))
  have hm_eps : 1 / ((m : ℝ) + 1) < ε / 2 := by
    have h1 : 2 / ε < (m : ℝ) + 1 := hm₀.trans (by exact_mod_cast Nat.lt_succ_of_le hm_ge)
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_iff₀ (by positivity)]; linarith
  have hsq_err : (1 + δ) * (1 + δ) * (NormedSpace.projectionConstant 𝕜 L).toReal ≤
      (NormedSpace.projectionConstant 𝕜 L).toReal + ε / 2 := by
    have h2 : 3 * δ * (NormedSpace.projectionConstant 𝕜 L).toReal ≤ ε / 2 := by
      have h3 : 3 * δ * (NormedSpace.projectionConstant 𝕜 L).toReal ≤
          3 * (ε / (6 * (√(n : ℝ) + 1))) * √(n : ℝ) := by
        gcongr; exact min_le_right _ _
      have h4 : 3 * (ε / (6 * (√(n : ℝ) + 1))) * √(n : ℝ) ≤ ε / 2 := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.sqrt_nonneg n]
      exact h3.trans h4
    have h1 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith
    have h0 : 0 ≤ (NormedSpace.projectionConstant 𝕜 L).toReal := ENNReal.toReal_nonneg
    nlinarith
  linarith [hpc_seq m]

private lemma exists_lp_subspace_iso {𝕜 : Type u} [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {n : ℕ}
    (hdim : Module.finrank 𝕜 X = n) :
    ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
      (NormedSpace.projectionConstant 𝕜 Y).toReal =
        (NormedSpace.projectionConstant 𝕜 X).toReal := by
  let j := NormedSpace.toLpNatTopLinearIsometry 𝕜 X
  refine ⟨LinearMap.range j.toLinearMap, Module.Finite.equiv j.equivRange.toLinearEquiv,
    j.equivRange.toLinearEquiv.finrank_eq.symm.trans hdim,
    congrArg ENNReal.toReal j.equivRange.projectionConstant_eq.symm⟩

/-- Attainment of the absolute maximal projection constant $\lambda_{\mathbb{K}}(n)$ (Remark 2.1,
line 297): for every `n : ℕ`, there exists an `n`-dimensional subspace `Y` of
`lp (fun _ : ℕ ↦ 𝕜) ∞` whose absolute projection constant equals `maxProjectionConstant 𝕜 n`. -/
theorem exists_submodule_lp_top_eq_maxProjectionConstant (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) :
    ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
      (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, inferInstance, finrank_bot 𝕜 _, by simp [maxProjectionConstant_zero]⟩
  · let E₀ : Type u := PiLp ∞ (fun _ : Fin n ↦ 𝕜)
    have hE₀_dim : Module.finrank 𝕜 E₀ = n := finrank_piLp_top_fin 𝕜 n
    have _ : Nontrivial E₀ := (Module.finrank_pos_iff (R := 𝕜) (M := E₀)).mp (by omega)
    let μ : ℝ := maxProjectionConstant 𝕜 n
    have hstep (m : ℕ) : ∃ (X : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (_ : FiniteDimensional 𝕜 X),
        Module.finrank 𝕜 X = n ∧
        μ - 1 / ((m : ℝ) + 1) < (NormedSpace.projectionConstant 𝕜 X).toReal := by
      have hlt : μ - 1 / ((m : ℝ) + 1) < maxProjectionConstant 𝕜 n := by
        dsimp [μ]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      rw [maxProjectionConstant_def] at hlt
      obtain ⟨_, ⟨X, hfd, hdim, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
        (by
          let j := NormedSpace.toLpNatTopLinearIsometry 𝕜 E₀
          exact ⟨_, LinearMap.range j.toLinearMap, Module.Finite.equiv j.equivRange.toLinearEquiv,
            j.equivRange.toLinearEquiv.finrank_eq.symm.trans hE₀_dim, rfl⟩)
        hlt
      exact ⟨X, hfd, hdim, hr⟩
    choose X_seq hfd_seq hdim_seq hpc_seq using hstep
    choose T_seq hT_bounds using fun m ↦
      exists_auerbach_bounds (𝕜 := 𝕜) hn (X_seq m) (hdim_seq m)
    let p_seq : ℕ → E₀ → ℝ := fun m x ↦ ‖T_seq m x‖
    have hp_hom (m : ℕ) (c : 𝕜) (x : E₀) : p_seq m (c • x) = ‖c‖ * p_seq m x := by
      dsimp [p_seq]; rw [(T_seq m).map_smul]; exact norm_smul c (T_seq m x)
    have hp_tri (m : ℕ) (x y : E₀) : p_seq m (x + y) ≤ p_seq m x + p_seq m y := by
      dsimp [p_seq]; rw [(T_seq m).map_add]; exact norm_add_le _ _
    let K_norm : Set (E₀ → ℝ) := Set.pi Set.univ fun x : E₀ ↦ Set.Icc ‖x‖ ((n : ℝ) * ‖x‖)
    obtain ⟨p₀, hp₀_mem, hp₀_cl⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact K_norm).exists_clusterPt
        (f := Filter.map p_seq Filter.atTop)
        (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
          (Filter.Eventually.of_forall fun m x _ ↦ hT_bounds m x)))
    have hp₀_b (x : E₀) : ‖x‖ ≤ p₀ x ∧ p₀ x ≤ (n : ℝ) * ‖x‖ := hp₀_mem x trivial
    obtain ⟨hp₀_hom, hp₀_tri, hp₀_zero⟩ :=
      clusterPt_norm_axioms p_seq hp_hom hp_tri hp₀_b hp₀_cl
    let L := LimVec E₀ p₀
    have hcore : NormedSpace.Core 𝕜 L :=
      { norm_nonneg := fun x ↦ (norm_nonneg x.val).trans (hp₀_b x.val).1
        norm_smul := fun c x ↦ hp₀_hom c x.val
        norm_triangle := fun x y ↦ hp₀_tri x.val y.val
        norm_eq_zero_iff := fun x ↦ by
          change p₀ x.val = 0 ↔ x = 0; rw [hp₀_zero x.val]
          exact ⟨fun h ↦ limVec_ext h, fun h ↦ congrArg LimVec.val h⟩ }
    let _ : NormedAddCommGroup L := NormedAddCommGroup.ofCore hcore
    let _ : NormedSpace 𝕜 L := NormedSpace.ofCore hcore
    let eLE₀ : L ≃ₗ[𝕜] E₀ := limVecEquiv 𝕜 E₀ p₀
    have _ : FiniteDimensional 𝕜 L := Module.Finite.equiv eLE₀.symm
    have hL_dim : Module.finrank 𝕜 L = n := eLE₀.finrank_eq.trans hE₀_dim
    have hL_ub : (NormedSpace.projectionConstant 𝕜 L).toReal ≤ μ :=
      le_maxProjectionConstant_of_finrank_eq L hL_dim
    have hL_lb : μ ≤ (NormedSpace.projectionConstant 𝕜 L).toReal :=
      projectionConstant_ge_of_approx X_seq hfd_seq hpc_seq T_seq hT_bounds hp₀_b hp₀_hom
        hp₀_tri hp₀_cl L hL_dim eLE₀ (fun _ ↦ rfl)
    obtain ⟨Y, hfdY, hdimY, hpcY⟩ := exists_lp_subspace_iso L hL_dim
    exact ⟨Y, hfdY, hdimY, hpcY.trans (le_antisymm hL_ub hL_lb)⟩

end Attainment

end Papers.arxiv_2505_24526
