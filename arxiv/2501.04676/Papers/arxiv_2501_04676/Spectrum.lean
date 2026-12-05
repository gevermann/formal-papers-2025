module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2501_04676.Manifolds

/-!
# Weighted Systems, $\mu$-Dichotomy Spectra, Openness, Bounded Growth, and Manifold Filtrations

Formalizes the foundational spectral theory of Section 3 of `arXiv:2501.04676v1`:

- $(\mu, \gamma)$-weighted difference systems $x(k + 1) = (\mu(k + 1)/\mu(k))^{-\gamma} A(k) x(k)$,
  exact scaling identities for forward, two-sided, and complementary backward evolution operators,
  invariance of projector families across weights, and exact parameter-shift equivalence for
  `HasDichotomyBounds`.
- Uniform ($\Sigma_{\mu\mathrm{D}}, \rho_{\mu\mathrm{D}}$), nonuniform
  ($\Sigma_{\mathrm{N}\mu\mathrm{D}}, \rho_{\mathrm{N}\mu\mathrm{D}}$), slow nonuniform
  ($\Sigma_{\mathrm{sN}\mu\mathrm{D}}, \rho_{\mathrm{sN}\mu\mathrm{D}}$), and unique-projector slow
  nonuniform ($\Sigma_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}},
  \rho_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}}$) dichotomy spectra and resolvent sets, together
  with the four-level inclusion hierarchy.
- Openness of $\rho_{\mu\mathrm{D}}(A)$, $\rho_{\mathrm{N}\mu\mathrm{D}}(A)$, and
  $\rho_{\mathrm{sN}\mu\mathrm{D}}(A)$, closedness of their spectra, and local persistence of
  invariant projectors on neighborhoods in each resolvent set.
- Nonuniform $(\mathrm{N}\mu, \varepsilon)$-bounded growth and uniform $\mu$-bounded growth,
  equivalence with Chu et al.'s nonuniform exponential bound when $\mu = \exp$, and boundedness
  and nonemptiness of dichotomy spectra under bounded growth.
- Monotonicity and spectral-gap constancy of weighted stable and unstable manifolds
  $\mathcal{S}_\gamma$ and $\mathcal{U}_\gamma$, and the four-way manifold/spectrum/rank
  equivalence lemma.

## Main declarations

- **Weighted systems and spectra**:
  - `Papers.arxiv_2501_04676.weightedSystem`,
    `Papers.arxiv_2501_04676.hasDichotomyBounds_weightedSystem_shift`.
  - `Papers.arxiv_2501_04676.muResolvent`, `Papers.arxiv_2501_04676.muSpectrum`,
    `Papers.arxiv_2501_04676.nmuResolvent`, `Papers.arxiv_2501_04676.nmuSpectrum`,
    `Papers.arxiv_2501_04676.sNmuResolvent`, `Papers.arxiv_2501_04676.sNmuSpectrum`,
    `Papers.arxiv_2501_04676.uppSNmuResolvent`, `Papers.arxiv_2501_04676.uppSNmuSpectrum`.
- **Openness, bounded growth, and manifold equivalences**:
  - `Papers.arxiv_2501_04676.isOpen_muResolvent`,
    `Papers.arxiv_2501_04676.isOpen_nmuResolvent`,
    `Papers.arxiv_2501_04676.isOpen_sNmuResolvent`.
  - `Papers.arxiv_2501_04676.HasBoundedGrowthWith`,
    `Papers.arxiv_2501_04676.HasNMuBoundedGrowth`,
    `Papers.arxiv_2501_04676.HasMuBoundedGrowth`,
    `Papers.arxiv_2501_04676.isBounded_nmuSpectrum_of_hasNMuBoundedGrowth`,
    `Papers.arxiv_2501_04676.isBounded_muSpectrum_of_hasMuBoundedGrowth`.
  - `Papers.arxiv_2501_04676.manifolds_eq_of_interval_subset_nmuResolvent`,
    `Papers.arxiv_2501_04676.nmu_manifold_inter_spectrum_rank_tfae`,
    `Papers.arxiv_2501_04676.mu_manifold_inter_spectrum_rank_tfae`.

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Section 3 (`\label{701}`,
and `\label{767}`).
-/

public section

namespace Papers.arxiv_2501_04676

open scoped Matrix.Norms.L2Operator

private lemma toEuclideanLin_mul_apply_spec {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp]

/-! ### Weighted difference systems and evolution scaling -/

/-- The `(μ, γ)`-weighted matrix family `A_{μ, γ}(k) = (μ(k + 1) / μ(k)) ^ (-γ) • A(k)` associated
to `x(k + 1) = A(k) x(k)`. -/
noncomputable def weightedSystem {d : ℕ} (μ : DiscreteGrowthRate) (γ : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : ℤ → Matrix (Fin d) (Fin d) ℝ :=
  fun k ↦ ((μ (k + 1) / μ k) ^ (-γ)) • A k

@[simp]
lemma weightedSystem_apply {d : ℕ} (μ : DiscreteGrowthRate) (γ : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) :
    weightedSystem μ γ A k = ((μ (k + 1) / μ k) ^ (-γ)) • A k := by rfl

@[simp]
lemma weightedSystem_zero {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    weightedSystem μ 0 A = A := by
  funext k
  simp [weightedSystem]

/-- Iterated weighting adds weights: `(A_γ)_δ = A_{γ + δ}`. -/
lemma weightedSystem_weightedSystem {d : ℕ} (μ : DiscreteGrowthRate) (γ δ : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    weightedSystem μ δ (weightedSystem μ γ A) = weightedSystem μ (γ + δ) A := by
  funext k
  simp only [weightedSystem_apply, smul_smul]
  rw [← Real.rpow_add (μ.div_pos (k + 1) k)]
  congr 2
  ring

/-- Re-expressing `weightedSystem μ γ A` as a weight shift of `weightedSystem μ ζ A`. -/
lemma weightedSystem_eq_shift {d : ℕ} (μ : DiscreteGrowthRate) (γ ζ : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    weightedSystem μ ζ A = weightedSystem μ (ζ - γ) (weightedSystem μ γ A) := by
  rw [weightedSystem_weightedSystem]
  congr 1
  ring

/-- Nonsingularity is preserved under `(μ, γ)`-weighting. -/
lemma isUnit_weightedSystem_iff {d : ℕ} {μ : DiscreteGrowthRate} {γ : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {k : ℤ} :
    IsUnit (weightedSystem μ γ A k) ↔ IsUnit (A k) := by
  have hc_pos : 0 < (μ (k + 1) / μ k) ^ (-γ) := Real.rpow_pos_of_pos (μ.div_pos (k + 1) k) _
  have hpow : ((μ (k + 1) / μ k) ^ (-γ)) ^ d ≠ 0 := pow_ne_zero d hc_pos.ne'
  simp [weightedSystem_apply, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hpow]

/-- Forward evolution operator of the `(μ, γ)`-weighted system (`n ≤ k`). -/
theorem fwdEvol_weightedSystem {d : ℕ} (μ : DiscreteGrowthRate) (γ : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k n : ℤ} (hnk : n ≤ k) :
    fwdEvol (weightedSystem μ γ A) k n = ((μ k / μ n) ^ (-γ)) • fwdEvol A k n := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hnk
  induction m with
  | zero => simp
  | succ m ih =>
      have hle : n ≤ n + (m : ℤ) := by omega
      have hstep : n + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) + 1 := by omega
      rw [hstep, fwdEvol_add_one_left _ hle, fwdEvol_add_one_left _ hle, ih hle,
        weightedSystem_apply, smul_mul_smul_comm, ← Real.mul_rpow (μ.div_nonneg _ _)
          (μ.div_nonneg _ _)]
      have hdiv : (μ (n + ↑m + 1) / μ (n + ↑m)) * (μ (n + ↑m) / μ n) =
          μ (n + ↑m + 1) / μ n := by
        have hne : μ (n + ↑m) ≠ 0 := (μ.pos _).ne'
        field_simp
      rw [hdiv]

/-- Relative forward evolution identity between `ζ`-weighted and `γ`-weighted systems. -/
lemma fwdEvol_weightedSystem_shift {d : ℕ} (μ : DiscreteGrowthRate) (γ ζ : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k n : ℤ} (hnk : n ≤ k) :
    fwdEvol (weightedSystem μ ζ A) k n =
      ((μ k / μ n) ^ (γ - ζ)) • fwdEvol (weightedSystem μ γ A) k n := by
  rw [weightedSystem_eq_shift μ γ ζ A, fwdEvol_weightedSystem _ _ _ hnk]
  congr 2
  ring

/-- Two-sided evolution operator of the `(μ, γ)`-weighted system for nonsingular
`A`. -/
theorem evolOp_weightedSystem {d : ℕ} (μ : DiscreteGrowthRate) (γ : ℝ)
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i : ℤ, IsUnit (A i)) (k n : ℤ) :
    evolOp (weightedSystem μ γ A) k n = ((μ k / μ n) ^ (-γ)) • evolOp A k n := by
  rcases le_total n k with hnk | hkn
  · rw [evolOp_of_le _ hnk, evolOp_of_le _ hnk, fwdEvol_weightedSystem μ γ A hnk]
  · rw [evolOp_of_ge _ hkn, evolOp_of_ge _ hkn, fwdEvol_weightedSystem μ γ A hkn]
    have hc_pos : 0 < (μ n / μ k) ^ (-γ) := Real.rpow_pos_of_pos (μ.div_pos n k) _
    have hF_unit : IsUnit (fwdEvol A n k) := isUnit_fwdEvol hA n k
    have hcF_det : IsUnit ((((μ n / μ k) ^ (-γ)) • fwdEvol A n k).det) := by
      rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
      exact mul_ne_zero (pow_ne_zero d hc_pos.ne')
        (((Matrix.isUnit_iff_isUnit_det _).mp hF_unit).ne_zero)
    have hF_det : IsUnit (fwdEvol A n k).det := (Matrix.isUnit_iff_isUnit_det _).mp hF_unit
    have hmul : (((μ n / μ k) ^ (-γ)) • fwdEvol A n k) *
        (((μ k / μ n) ^ (-γ)) • (fwdEvol A n k)⁻¹) = 1 := by
      rw [smul_mul_smul_comm, Matrix.mul_nonsing_inv _ hF_det,
        ← Real.mul_rpow (μ.div_nonneg n k) (μ.div_nonneg k n)]
      have hdiv : (μ n / μ k) * (μ k / μ n) = 1 := by
        have hn_ne : μ n ≠ 0 := (μ.pos n).ne'
        have hk_ne : μ k ≠ 0 := (μ.pos k).ne'
        field_simp
      rw [hdiv, Real.one_rpow, one_smul]
    calc (((μ n / μ k) ^ (-γ)) • fwdEvol A n k)⁻¹
        = (((μ n / μ k) ^ (-γ)) • fwdEvol A n k)⁻¹ *
            ((((μ n / μ k) ^ (-γ)) • fwdEvol A n k) *
              (((μ k / μ n) ^ (-γ)) • (fwdEvol A n k)⁻¹)) := by rw [hmul, mul_one]
      _ = ((μ k / μ n) ^ (-γ)) • (fwdEvol A n k)⁻¹ := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hcF_det, one_mul]

/-- Invariant projectors of `weightedSystem μ γ A` coincide with invariant projectors of `A`
(without requiring `A` nonsingular). -/
@[simp]
theorem isInvariantProjector_weightedSystem_iff {d : ℕ} {μ : DiscreteGrowthRate} {γ : ℝ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    IsInvariantProjector (weightedSystem μ γ A) P ↔ IsInvariantProjector A P := by
  constructor
  · intro hP
    refine ⟨hP.idem, fun n ↦ ?_, fun n ↦ ?_⟩
    · have hc_ne : (μ (n + 1) / μ n) ^ (-γ) ≠ 0 :=
        (Real.rpow_pos_of_pos (μ.div_pos (n + 1) n) _).ne'
      have hcomm := hP.comm n
      simp only [weightedSystem_apply, smul_mul_assoc, mul_smul_comm] at hcomm
      exact smul_right_injective _ hc_ne hcomm
    · have hc_ne : (μ (n + 1) / μ n) ^ (-γ) ≠ 0 :=
        (Real.rpow_pos_of_pos (μ.div_pos (n + 1) n) _).ne'
      have hbij := hP.bij_ker n
      refine ⟨fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_, fun w hw ↦ ?_⟩
      · have hmem : Matrix.toEuclideanLin (weightedSystem μ γ A n) v ∈
            LinearMap.ker (Matrix.toEuclideanLin (P (n + 1))) := hbij.mapsTo hv
        rw [weightedSystem_apply, map_smul, LinearMap.smul_apply] at hmem
        exact SetLike.mem_coe.mpr (by
          simpa only [inv_smul_smul₀ hc_ne] using
            (LinearMap.ker (Matrix.toEuclideanLin (P (n + 1)))).smul_mem
              (((μ (n + 1) / μ n) ^ (-γ))⁻¹) hmem)
      · refine hbij.injOn hu hv ?_
        simp only [weightedSystem_apply, map_smul, LinearMap.smul_apply, huv]
      · have hw' : ((μ (n + 1) / μ n) ^ (-γ)) • w ∈
            LinearMap.ker (Matrix.toEuclideanLin (P (n + 1))) :=
          (LinearMap.ker (Matrix.toEuclideanLin (P (n + 1)))).smul_mem _ hw
        obtain ⟨u, hu, huw⟩ := hbij.surjOn hw'
        refine ⟨u, hu, ?_⟩
        rw [weightedSystem_apply, map_smul, LinearMap.smul_apply] at huw
        exact smul_right_injective _ hc_ne huw
  · intro hP
    refine ⟨hP.idem, fun n ↦ ?_, fun n ↦ ?_⟩
    · simp only [weightedSystem_apply, smul_mul_assoc, mul_smul_comm, hP.comm n]
    · have hc_ne : (μ (n + 1) / μ n) ^ (-γ) ≠ 0 :=
        (Real.rpow_pos_of_pos (μ.div_pos (n + 1) n) _).ne'
      have hbij := hP.bij_ker n
      refine ⟨fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_, fun w hw ↦ ?_⟩
      · rw [weightedSystem_apply, map_smul, LinearMap.smul_apply]
        exact (LinearMap.ker (Matrix.toEuclideanLin (P (n + 1)))).smul_mem _ (hbij.mapsTo hv)
      · rw [weightedSystem_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at huv
        exact hbij.injOn hu hv (smul_right_injective _ hc_ne huv)
      · have hw' : (((μ (n + 1) / μ n) ^ (-γ))⁻¹) • w ∈
            LinearMap.ker (Matrix.toEuclideanLin (P (n + 1))) :=
          (LinearMap.ker (Matrix.toEuclideanLin (P (n + 1)))).smul_mem _ hw
        obtain ⟨u, hu, huw⟩ := hbij.surjOn hw'
        refine ⟨u, hu, ?_⟩
        rw [weightedSystem_apply, map_smul, LinearMap.smul_apply, huw, smul_inv_smul₀ hc_ne]

/-- Complementary backward evolution operator of `weightedSystem μ γ A` scales by
`(μ k / μ n) ^ (-γ)` for all `k ≤ n` (without assuming `A` nonsingular). -/
theorem bwdComplEvol_weightedSystem {d : ℕ} {μ : DiscreteGrowthRate} (γ : ℝ)
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P)
    {k n : ℤ} (hkn : k ≤ n) :
    bwdComplEvol (weightedSystem μ γ A) P k n =
      ((μ k / μ n) ^ (-γ)) • bwdComplEvol A P k n := by
  have hPγ : IsInvariantProjector (weightedSystem μ γ A) P :=
    isInvariantProjector_weightedSystem_iff.mpr hP
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  have hker_lhs : Matrix.toEuclideanLin (bwdComplEvol (weightedSystem μ γ A) P k n) v ∈
      LinearMap.ker (Matrix.toEuclideanLin (P k)) := by
    rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply_spec, hPγ.mul_bwdComplEvol hkn,
      map_zero, LinearMap.zero_apply]
  have hker_rhs : Matrix.toEuclideanLin (((μ k / μ n) ^ (-γ)) • bwdComplEvol A P k n) v ∈
      LinearMap.ker (Matrix.toEuclideanLin (P k)) := by
    rw [LinearMap.mem_ker, map_smul, LinearMap.smul_apply, ← map_smul,
      ← toEuclideanLin_mul_apply_spec, hP.mul_bwdComplEvol hkn, map_zero, LinearMap.zero_apply]
  refine (hPγ.bijOn_fwdEvol_ker hkn).injOn hker_lhs hker_rhs ?_
  rw [← toEuclideanLin_mul_apply_spec, ← toEuclideanLin_mul_apply_spec,
    hPγ.fwdEvol_mul_bwdComplEvol hkn, fwdEvol_weightedSystem μ γ A hkn,
    smul_mul_smul_comm, hP.fwdEvol_mul_bwdComplEvol hkn,
    ← Real.mul_rpow (μ.div_nonneg n k) (μ.div_nonneg k n)]
  have hdiv : (μ n / μ k) * (μ k / μ n) = 1 := by
    have hn_ne : μ n ≠ 0 := (μ.pos n).ne'
    have hk_ne : μ k ≠ 0 := (μ.pos k).ne'
    field_simp
  rw [hdiv, Real.one_rpow, one_smul]

/-- Relative complementary backward evolution identity between `ζ`-weighted and `γ`-weighted
systems. -/
lemma bwdComplEvol_weightedSystem_shift {d : ℕ} (μ : DiscreteGrowthRate) (γ ζ : ℝ)
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P)
    {k n : ℤ} (hkn : k ≤ n) :
    bwdComplEvol (weightedSystem μ ζ A) P k n =
      ((μ k / μ n) ^ (γ - ζ)) • bwdComplEvol (weightedSystem μ γ A) P k n := by
  have hPγ : IsInvariantProjector (weightedSystem μ γ A) P :=
    isInvariantProjector_weightedSystem_iff.mpr hP
  rw [weightedSystem_eq_shift μ γ ζ A, bwdComplEvol_weightedSystem (ζ - γ) hPγ hkn]
  congr 2
  ring

/-- Exact dichotomy-bounds shift equivalence: `weightedSystem μ γ A` satisfies dichotomy bounds
with `(P; K, α, β, θ, ν)` if and only if `weightedSystem μ ζ A` satisfies dichotomy bounds with
`(P; K, α + (γ - ζ), β + (γ - ζ), θ, ν)`. -/
theorem hasDichotomyBounds_weightedSystem_shift {d : ℕ} (μ : DiscreteGrowthRate) (γ ζ : ℝ)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (K α β θ ν : ℝ) :
    HasDichotomyBounds μ (weightedSystem μ γ A) P K α β θ ν ↔
      HasDichotomyBounds μ (weightedSystem μ ζ A) P K (α + (γ - ζ)) (β + (γ - ζ)) θ ν := by
  have himp : ∀ (u v a b : ℝ),
      HasDichotomyBounds μ (weightedSystem μ u A) P K a b θ ν →
        HasDichotomyBounds μ (weightedSystem μ v A) P K (a + (u - v)) (b + (u - v)) θ ν := by
    intro u v a b hB
    rw [hasDichotomyBounds_iff] at hB ⊢
    rcases hB with ⟨hPu, hK, hfwd, hbwd⟩
    have hP : IsInvariantProjector A P := isInvariantProjector_weightedSystem_iff.mp hPu
    refine ⟨isInvariantProjector_weightedSystem_iff.mpr hP, hK, fun k n hnk ↦ ?_,
      fun k n hkn ↦ ?_⟩
    · rw [fwdEvol_weightedSystem_shift μ u v A hnk, smul_mul_assoc, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _),
        Real.rpow_add (μ.div_pos k n)]
      calc (μ k / μ n) ^ (u - v) * ‖fwdEvol (weightedSystem μ u A) k n * P n‖
          ≤ (μ k / μ n) ^ (u - v) *
              (K * (μ k / μ n) ^ a * (μ n) ^ (intSign n * θ)) :=
            mul_le_mul_of_nonneg_left (hfwd k n hnk)
              (Real.rpow_nonneg (μ.div_nonneg k n) _)
        _ = K * ((μ k / μ n) ^ a * (μ k / μ n) ^ (u - v)) * (μ n) ^ (intSign n * θ) := by ring
    · rw [bwdComplEvol_weightedSystem_shift μ u v hP hkn, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _),
        Real.rpow_add (μ.div_pos k n)]
      calc (μ k / μ n) ^ (u - v) * ‖bwdComplEvol (weightedSystem μ u A) P k n‖
          ≤ (μ k / μ n) ^ (u - v) *
              (K * (μ k / μ n) ^ b * (μ n) ^ (intSign n * ν)) :=
            mul_le_mul_of_nonneg_left (hbwd k n hkn)
              (Real.rpow_nonneg (μ.div_nonneg k n) _)
        _ = K * ((μ k / μ n) ^ b * (μ k / μ n) ^ (u - v)) * (μ n) ^ (intSign n * ν) := by ring
  constructor
  · exact himp γ ζ α β
  · intro hζ
    have hback := himp ζ γ (α + (γ - ζ)) (β + (γ - ζ)) hζ
    have ha : α + (γ - ζ) + (ζ - γ) = α := by ring
    have hb : β + (γ - ζ) + (ζ - γ) = β := by ring
    rwa [ha, hb] at hback

/-! ### Four dichotomy resolvent sets and spectra -/

/-- Uniform `μ`-resolvent set `ρ_μD(A) = {γ ∈ ℝ : A_{μ, γ} admits μD}`. -/
def muResolvent {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | AdmitsMuD μ (weightedSystem μ γ A)}

/-- Uniform `μ`-dichotomy spectrum `Σ_μD(A) = ℝ \ ρ_μD(A)`. -/
def muSpectrum {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | ¬ AdmitsMuD μ (weightedSystem μ γ A)}

/-- Nonuniform `μ`-resolvent set `ρ_NμD(A) = {γ ∈ ℝ : A_{μ, γ} admits NμD}`. -/
def nmuResolvent {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | AdmitsNMuD μ (weightedSystem μ γ A)}

/-- Nonuniform `μ`-dichotomy spectrum `Σ_NμD(A) = ℝ \ ρ_NμD(A)`. -/
def nmuSpectrum {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | ¬ AdmitsNMuD μ (weightedSystem μ γ A)}

/-- Slow nonuniform `μ`-resolvent set `ρ_sNμD(A) = {γ ∈ ℝ : A_{μ, γ} admits sNμD}`. -/
def sNmuResolvent {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | AdmitsSNMuD μ (weightedSystem μ γ A)}

/-- Slow nonuniform `μ`-dichotomy spectrum `Σ_sNμD(A) = ℝ \ ρ_sNμD(A)`. -/
def sNmuSpectrum {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | ¬ AdmitsSNMuD μ (weightedSystem μ γ A)}

/-- Unique-projector slow nonuniform `μ`-resolvent set `ρ_sNμD^UPP(A)`. -/
def uppSNmuResolvent {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | AdmitsSNMuD μ (weightedSystem μ γ A) ∧ HasUPP μ (weightedSystem μ γ A)}

/-- Unique-projector slow nonuniform `μ`-dichotomy spectrum `Σ_sNμD^UPP(A) = ℝ \ ρ_sNμD^UPP(A)`. -/
def uppSNmuSpectrum {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  (uppSNmuResolvent μ A)ᶜ

@[grind =]
lemma mem_muResolvent_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ muResolvent μ A ↔ AdmitsMuD μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_muSpectrum_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ muSpectrum μ A ↔ ¬ AdmitsMuD μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_nmuResolvent_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ nmuResolvent μ A ↔ AdmitsNMuD μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_nmuSpectrum_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ nmuSpectrum μ A ↔ ¬ AdmitsNMuD μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_sNmuResolvent_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ sNmuResolvent μ A ↔ AdmitsSNMuD μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_sNmuSpectrum_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ sNmuSpectrum μ A ↔ ¬ AdmitsSNMuD μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_uppSNmuResolvent_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ uppSNmuResolvent μ A ↔
      AdmitsSNMuD μ (weightedSystem μ γ A) ∧ HasUPP μ (weightedSystem μ γ A) := by rfl

@[grind =]
lemma mem_uppSNmuSpectrum_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ uppSNmuSpectrum μ A ↔
      ¬ (AdmitsSNMuD μ (weightedSystem μ γ A) ∧ HasUPP μ (weightedSystem μ γ A)) := by rfl

@[simp]
lemma muSpectrum_eq_compl {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    muSpectrum μ A = (muResolvent μ A)ᶜ := by rfl

@[simp]
lemma nmuSpectrum_eq_compl {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    nmuSpectrum μ A = (nmuResolvent μ A)ᶜ := by rfl

@[simp]
lemma sNmuSpectrum_eq_compl {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    sNmuSpectrum μ A = (sNmuResolvent μ A)ᶜ := by rfl

/-- Four-level resolvent inclusion chain `ρ_μD ⊆ ρ_NμD ⊆ ρ_sNμD^UPP ⊆ ρ_sNμD`. -/
theorem resolvent_inclusions {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    muResolvent μ A ⊆ nmuResolvent μ A ∧
      nmuResolvent μ A ⊆ uppSNmuResolvent μ A ∧
      uppSNmuResolvent μ A ⊆ sNmuResolvent μ A := by
  refine ⟨fun γ hγ ↦ hγ.to_admitsNMuD, fun γ hγ ↦ ?_, fun γ hγ ↦ hγ.1⟩
  rw [mem_nmuResolvent_iff, admitsNMuD_iff] at hγ
  rcases hγ with ⟨P, hP⟩
  exact ⟨admitsSNMuD_iff.mpr ⟨P, hP.to_admitsSNMuDProj⟩,
    (splitting_and_usp_upp_of_nmuD hP).2.2.2.2.2⟩

/-- Four-level spectrum inclusion chain `Σ_sNμD ⊆ Σ_sNμD^UPP ⊆ Σ_NμD ⊆ Σ_μD`. -/
theorem spectrum_inclusions {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    sNmuSpectrum μ A ⊆ uppSNmuSpectrum μ A ∧
      uppSNmuSpectrum μ A ⊆ nmuSpectrum μ A ∧
      nmuSpectrum μ A ⊆ muSpectrum μ A := by
  obtain ⟨h1, h2, h3⟩ := resolvent_inclusions μ A
  exact ⟨Set.compl_subset_compl.mpr h3, Set.compl_subset_compl.mpr h2,
    Set.compl_subset_compl.mpr h1⟩

/-! ### Openness of resolvent sets and local persistence of projectors -/

/-- Local persistence of `μD` with the same projector `P` on an open interval around `γ`. -/
theorem exists_nhds_admitsMuDProj_weightedSystem {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (h : AdmitsMuDProj μ (weightedSystem μ γ A) P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ ∈ Set.Ioo (γ - ε) (γ + ε),
      AdmitsMuDProj μ (weightedSystem μ ζ A) P := by
  rw [admitsMuDProj_iff] at h
  rcases h with ⟨α, β, hD⟩
  rw [admitsMuDWith_iff] at hD
  rcases hD with ⟨hα, hβ, K, hB⟩
  refine ⟨min (-α) β / 2, half_pos (lt_min (neg_pos.mpr hα) hβ), fun ζ hζ ↦ ?_⟩
  rcases hζ with ⟨hζ_lo, hζ_hi⟩
  have h1 : min (-α) β ≤ -α := min_le_left _ _
  have h2 : min (-α) β ≤ β := min_le_right _ _
  rw [admitsMuDProj_iff]
  refine ⟨α + (γ - ζ), β + (γ - ζ), ?_⟩
  rw [admitsMuDWith_iff]
  exact ⟨by linarith, by linarith, K,
    (hasDichotomyBounds_weightedSystem_shift μ γ ζ A P K α β 0 0).mp hB⟩

/-- Local persistence of `NμD` with the same projector `P` on an open interval around `γ`. -/
theorem exists_nhds_admitsNMuDProj_weightedSystem {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (h : AdmitsNMuDProj μ (weightedSystem μ γ A) P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ ∈ Set.Ioo (γ - ε) (γ + ε),
      AdmitsNMuDProj μ (weightedSystem μ ζ A) P := by
  rw [admitsNMuDProj_iff] at h
  rcases h with ⟨α, β, θ, ν, hD⟩
  rw [admitsNMuDWith_iff] at hD
  rcases hD with ⟨hα, hβ, hθ, hν, hαθ, hβν, K, hB⟩
  let ε : ℝ := min (-(α + θ)) (β - ν) / 2
  have hε : 0 < ε := half_pos (lt_min (neg_pos.mpr hαθ) hβν)
  refine ⟨ε, hε, fun ζ hζ ↦ ?_⟩
  rcases hζ with ⟨hζ_lo, hζ_hi⟩
  have hm1 : min (-(α + θ)) (β - ν) ≤ -(α + θ) := min_le_left _ _
  have hm2 : min (-(α + θ)) (β - ν) ≤ β - ν := min_le_right _ _
  rw [admitsNMuDProj_iff]
  refine ⟨α + (γ - ζ), β + (γ - ζ), θ, ν, ?_⟩
  rw [admitsNMuDWith_iff]
  refine ⟨by dsimp only [ε] at hζ_lo; linarith, by dsimp only [ε] at hζ_hi; linarith,
    hθ, hν, by dsimp only [ε] at hζ_lo; linarith, by dsimp only [ε] at hζ_hi; linarith, K,
    (hasDichotomyBounds_weightedSystem_shift μ γ ζ A P K α β θ ν).mp hB⟩

/-- Local persistence of `sNμD` with the same projector `P` on an open interval around `γ`. -/
theorem exists_nhds_admitsSNMuDProj_weightedSystem {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (h : AdmitsSNMuDProj μ (weightedSystem μ γ A) P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ ∈ Set.Ioo (γ - ε) (γ + ε),
      AdmitsSNMuDProj μ (weightedSystem μ ζ A) P := by
  rw [admitsSNMuDProj_iff] at h
  rcases h with ⟨α, β, θ, ν, hD⟩
  rw [admitsSNMuDWith_iff] at hD
  rcases hD with ⟨hα, hβ, hθ, hν, K, hB⟩
  refine ⟨min (-α) β / 2, half_pos (lt_min (neg_pos.mpr hα) hβ), fun ζ hζ ↦ ?_⟩
  rcases hζ with ⟨hζ_lo, hζ_hi⟩
  have hm1 : min (-α) β ≤ -α := min_le_left _ _
  have hm2 : min (-α) β ≤ β := min_le_right _ _
  rw [admitsSNMuDProj_iff]
  refine ⟨α + (γ - ζ), β + (γ - ζ), θ, ν, ?_⟩
  rw [admitsSNMuDWith_iff]
  exact ⟨by linarith, by linarith, hθ, hν, K,
    (hasDichotomyBounds_weightedSystem_shift μ γ ζ A P K α β θ ν).mp hB⟩

/-- Openness of the uniform `μ`-resolvent set `ρ_μD(A)`. -/
theorem isOpen_muResolvent {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsOpen (muResolvent μ A) := by
  rw [isOpen_iff_forall_mem_open]
  intro γ hγ
  rw [mem_muResolvent_iff, admitsMuD_iff] at hγ
  rcases hγ with ⟨P, hP⟩
  obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsMuDProj_weightedSystem hP
  exact ⟨Set.Ioo (γ - ε) (γ + ε), fun ζ hζ ↦ admitsMuD_iff.mpr ⟨P, hnhd ζ hζ⟩,
    isOpen_Ioo, ⟨by linarith, by linarith⟩⟩

/-- Openness of the nonuniform `μ`-resolvent set `ρ_NμD(A)`. -/
theorem isOpen_nmuResolvent {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsOpen (nmuResolvent μ A) := by
  rw [isOpen_iff_forall_mem_open]
  intro γ hγ
  rw [mem_nmuResolvent_iff, admitsNMuD_iff] at hγ
  rcases hγ with ⟨P, hP⟩
  obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsNMuDProj_weightedSystem hP
  exact ⟨Set.Ioo (γ - ε) (γ + ε), fun ζ hζ ↦ admitsNMuD_iff.mpr ⟨P, hnhd ζ hζ⟩,
    isOpen_Ioo, ⟨by linarith, by linarith⟩⟩

/-- Openness of the slow nonuniform `μ`-resolvent set `ρ_sNμD(A)`. -/
theorem isOpen_sNmuResolvent {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsOpen (sNmuResolvent μ A) := by
  rw [isOpen_iff_forall_mem_open]
  intro γ hγ
  rw [mem_sNmuResolvent_iff, admitsSNMuD_iff] at hγ
  rcases hγ with ⟨P, hP⟩
  obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsSNMuDProj_weightedSystem hP
  exact ⟨Set.Ioo (γ - ε) (γ + ε), fun ζ hζ ↦ admitsSNMuD_iff.mpr ⟨P, hnhd ζ hζ⟩,
    isOpen_Ioo, ⟨by linarith, by linarith⟩⟩

/-- Closedness of `Σ_μD(A)`, `Σ_NμD(A)`, and `Σ_sNμD(A)`. -/
theorem isClosed_spectra {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsClosed (muSpectrum μ A) ∧ IsClosed (nmuSpectrum μ A) ∧
      IsClosed (sNmuSpectrum μ A) :=
  ⟨(isOpen_muResolvent μ A).isClosed_compl,
   (isOpen_nmuResolvent μ A).isClosed_compl,
   (isOpen_sNmuResolvent μ A).isClosed_compl⟩

/-! ### Bounded growth and boundedness of dichotomy spectra -/

/-- Explicit two-sided `(Nμ, ε)`-bounded growth estimate with constants `K ≥ 1` and `a ≥ 0`:
nonsingular `A` satisfies
`‖Φ(k, n)‖ ≤ K * (μ(k) / μ(n)) ^ (sgn(k - n) * a) * μ(n) ^ (sgn(n) * ε)` for all `k, n ∈ ℤ`. -/
def HasBoundedGrowthWith {d : ℕ} (μ : DiscreteGrowthRate) (ε K a : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i : ℤ, IsUnit (A i)) ∧ 0 ≤ ε ∧ 1 ≤ K ∧ 0 ≤ a ∧
    ∀ k n : ℤ, ‖evolOp A k n‖ ≤
      K * (μ k / μ n) ^ (intSign (k - n) * a) * (μ n) ^ (intSign n * ε)

@[grind =]
lemma hasBoundedGrowthWith_iff {d : ℕ} {μ : DiscreteGrowthRate} {ε K a : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasBoundedGrowthWith μ ε K a A ↔
      (∀ i : ℤ, IsUnit (A i)) ∧ 0 ≤ ε ∧ 1 ≤ K ∧ 0 ≤ a ∧
        ∀ k n : ℤ, ‖evolOp A k n‖ ≤
          K * (μ k / μ n) ^ (intSign (k - n) * a) * (μ n) ^ (intSign n * ε) := by rfl

/-- System `x(k + 1) = A(k) x(k)` has nonuniform `μ`-bounded growth (`(Nμ, ε)`-growth) for `ε >
0`. -/
def HasNMuBoundedGrowth {d : ℕ} (μ : DiscreteGrowthRate) (ε : ℝ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < ε ∧ ∃ K a : ℝ, HasBoundedGrowthWith μ ε K a A

@[grind =]
lemma hasNMuBoundedGrowth_iff {d : ℕ} {μ : DiscreteGrowthRate} {ε : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasNMuBoundedGrowth μ ε A ↔ 0 < ε ∧ ∃ K a : ℝ, HasBoundedGrowthWith μ ε K a A := by rfl

/-- System `x(k + 1) = A(k) x(k)` has uniform `μ`-bounded growth (`μ`-growth, `ε = 0` in
`\label{NmuGrowth}`). -/
def HasMuBoundedGrowth {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ K a : ℝ, HasBoundedGrowthWith μ 0 K a A

@[grind =]
lemma hasMuBoundedGrowth_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasMuBoundedGrowth μ A ↔ ∃ K a : ℝ, HasBoundedGrowthWith μ 0 K a A := by rfl

/-- Equivalence between `HasBoundedGrowthWith expGrowthRate` and Chu et al.'s multiplicative
nonuniform exponential bound `‖Φ(k, n)‖ ≤ K * a_tilde ^ |k - n| * vareps ^ |n|` via
`a_tilde = exp a` and `vareps = exp ε`. -/
theorem expGrowthRate_boundedGrowth_iff_multiplicative {d : ℕ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i : ℤ, IsUnit (A i))
    {ε K a : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (ha : 0 ≤ a) :
    HasBoundedGrowthWith expGrowthRate ε K a A ↔
      ∀ k n : ℤ, ‖evolOp A k n‖ ≤
        K * (Real.exp a) ^ |(k : ℝ) - (n : ℝ)| * (Real.exp ε) ^ |(n : ℝ)| := by
  rw [hasBoundedGrowthWith_iff]
  simp only [hA, hε, hK, ha, implies_true, true_and]
  refine forall₂_congr fun k n ↦ ?_
  rw [expGrowthRate_div_rpow, expGrowthRate_rpow_intSign,
    Real.rpow_def_of_pos (Real.exp_pos a), Real.rpow_def_of_pos (Real.exp_pos ε),
    Real.log_exp, Real.log_exp]
  have habs : intSign (k - n) * a * ((k : ℝ) - (n : ℝ)) = a * |(k : ℝ) - (n : ℝ)| := by
    rcases lt_trichotomy (k - n) 0 with hlt | heq | hgt
    · have hsub : (k : ℝ) - (n : ℝ) < 0 := by exact_mod_cast hlt
      rw [intSign_of_neg hlt, abs_of_neg hsub]
      ring
    · have hsub : (k : ℝ) - (n : ℝ) = 0 := by exact_mod_cast heq
      rw [heq, intSign_zero, hsub, abs_zero]
      ring
    · have hsub : 0 < (k : ℝ) - (n : ℝ) := by exact_mod_cast hgt
      rw [intSign_of_pos hgt, abs_of_pos hsub]
      ring
  rw [habs]

/-- Under `HasBoundedGrowthWith μ ε K a A`, for every `γ > a + ε`, `weightedSystem μ γ A` admits
`NμD` with identity projector and parameters `(1; a - γ, 1, ε, 0)`. -/
lemma admitsNMuDWith_one_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate} {ε K a γ : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hG : HasBoundedGrowthWith μ ε K a A)
    (hγ : a + ε < γ) :
    AdmitsNMuDWith μ (weightedSystem μ γ A) (fun _ ↦ 1) (a - γ) 1 ε 0 := by
  rcases hG with ⟨hA, hε, hK, ha, hbound⟩
  rw [admitsNMuDWith_iff]
  refine ⟨by linarith, one_pos, hε, le_rfl, by linarith, by norm_num, K, ?_⟩
  refine hasDichotomyBounds_one_of_fwd hK (fun k n hnk ↦ ?_) 1 0
  rw [fwdEvol_weightedSystem μ γ A hnk, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _), ← evolOp_of_le A hnk]
  have hrpow : (μ k / μ n) ^ (intSign (k - n) * a) ≤ (μ k / μ n) ^ a := by
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · simp
    · rw [intSign_of_pos (sub_pos.mpr hlt), one_mul]
  have h1 := mul_le_mul_of_nonneg_left (hbound k n) (Real.rpow_nonneg (μ.div_nonneg k n) (-γ))
  have h2 : K * (μ k / μ n) ^ (intSign (k - n) * a) * (μ n) ^ (intSign n * ε) ≤
      K * (μ k / μ n) ^ a * (μ n) ^ (intSign n * ε) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow (by linarith)) (Real.rpow_nonneg (μ.nonneg n) _)
  calc (μ k / μ n) ^ (-γ) * ‖evolOp A k n‖
      ≤ (μ k / μ n) ^ (-γ) * (K * (μ k / μ n) ^ a * (μ n) ^ (intSign n * ε)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (μ.div_nonneg k n) (-γ)))
    _ = K * ((μ k / μ n) ^ a * (μ k / μ n) ^ (-γ)) * (μ n) ^ (intSign n * ε) := by ring
    _ = K * (μ k / μ n) ^ (a - γ) * (μ n) ^ (intSign n * ε) := by
        rw [← Real.rpow_add (μ.div_pos k n), sub_eq_add_neg]

/-- Under `HasBoundedGrowthWith μ ε K a A`, for every `γ < -(a + ε)`, `weightedSystem μ γ A`
admits `NμD` with zero projector and parameters `(0; -1, -γ - a, 0, ε)`. -/
lemma admitsNMuDWith_zero_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate} {ε K a γ : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hG : HasBoundedGrowthWith μ ε K a A)
    (hγ : γ < -(a + ε)) :
    AdmitsNMuDWith μ (weightedSystem μ γ A) (fun _ ↦ 0) (-1) (-γ - a) 0 ε := by
  rcases hG with ⟨hA, hε, hK, ha, hbound⟩
  have hAγ : ∀ i : ℤ, IsUnit (weightedSystem μ γ A i) := fun i ↦
    isUnit_weightedSystem_iff.mpr (hA i)
  rw [admitsNMuDWith_iff]
  refine ⟨by norm_num, by linarith, le_rfl, hε, by norm_num, by linarith, K, ?_⟩
  refine hasDichotomyBounds_zero_of_bwd hAγ hK (fun k n hkn ↦ ?_) (-1) 0
  rw [evolOp_weightedSystem μ γ hA k n, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
  have hrpow : (μ k / μ n) ^ (intSign (k - n) * a) ≤ (μ k / μ n) ^ (-a) := by
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · rw [intSign_of_neg (sub_neg.mpr hlt), neg_one_mul]
  have h1 := mul_le_mul_of_nonneg_left (hbound k n) (Real.rpow_nonneg (μ.div_nonneg k n) (-γ))
  have h2 : K * (μ k / μ n) ^ (intSign (k - n) * a) * (μ n) ^ (intSign n * ε) ≤
      K * (μ k / μ n) ^ (-a) * (μ n) ^ (intSign n * ε) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow (by linarith)) (Real.rpow_nonneg (μ.nonneg n) _)
  calc (μ k / μ n) ^ (-γ) * ‖evolOp A k n‖
      ≤ (μ k / μ n) ^ (-γ) * (K * (μ k / μ n) ^ (-a) * (μ n) ^ (intSign n * ε)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (μ.div_nonneg k n) (-γ)))
    _ = K * ((μ k / μ n) ^ (-γ) * (μ k / μ n) ^ (-a)) * (μ n) ^ (intSign n * ε) := by ring
    _ = K * (μ k / μ n) ^ (-γ - a) * (μ n) ^ (intSign n * ε) := by
        rw [← Real.rpow_add (μ.div_pos k n), sub_eq_add_neg]

/-- Uniform specialization (`ε = 0`): for `γ > a`, `weightedSystem μ γ A` admits `μD` with `1`,
and for `γ < -a`, `weightedSystem μ γ A` admits `μD` with `0`. -/
lemma admitsMuDWith_one_and_zero_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate} {K a : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hG : HasBoundedGrowthWith μ 0 K a A) :
    (∀ γ : ℝ, a < γ → AdmitsMuDWith μ (weightedSystem μ γ A) (fun _ ↦ 1) (a - γ) 1) ∧
      (∀ γ : ℝ, γ < -a → AdmitsMuDWith μ (weightedSystem μ γ A) (fun _ ↦ 0) (-1) (-γ - a)) := by
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · have h := admitsNMuDWith_one_of_boundedGrowth (γ := γ) hG (by linarith)
    rw [admitsNMuDWith_iff] at h
    rw [admitsMuDWith_iff]
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩
  · have h := admitsNMuDWith_zero_of_boundedGrowth (γ := γ) hG (by linarith)
    rw [admitsNMuDWith_iff] at h
    rw [admitsMuDWith_iff]
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩

/-- Explicit interval bound `Σ_NμD(A) ⊆ [-a - ε, a + ε]` under `HasBoundedGrowthWith μ ε K a A`
(proof of Lemma 3.7 `\label{714}`). -/
theorem nmuSpectrum_subset_Icc_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate} {ε K a : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hG : HasBoundedGrowthWith μ ε K a A) :
    nmuSpectrum μ A ⊆ Set.Icc (-(a + ε)) (a + ε) := by
  intro γ hγ
  rw [Set.mem_Icc]
  by_contra! h_out
  rw [mem_nmuSpectrum_iff] at hγ
  by_cases hlo : -(a + ε) ≤ γ
  · have hgt : a + ε < γ := h_out hlo
    exact hγ (admitsNMuD_iff.mpr ⟨fun _ ↦ 1,
      admitsNMuDProj_iff.mpr ⟨a - γ, 1, ε, 0, admitsNMuDWith_one_of_boundedGrowth hG hgt⟩⟩)
  · have hlt : γ < -(a + ε) := not_le.mp hlo
    exact hγ (admitsNMuD_iff.mpr ⟨fun _ ↦ 0,
      admitsNMuDProj_iff.mpr ⟨-1, -γ - a, 0, ε, admitsNMuDWith_zero_of_boundedGrowth hG hlt⟩⟩)

/-- Explicit interval bound `Σ_μD(A) ⊆ [-a, a]` under `HasBoundedGrowthWith μ 0 K a A`
(proof of Lemma 3.7 `\label{714}`). -/
theorem muSpectrum_subset_Icc_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate} {K a : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hG : HasBoundedGrowthWith μ 0 K a A) :
    muSpectrum μ A ⊆ Set.Icc (-a) a := by
  obtain ⟨hone, hzero⟩ := admitsMuDWith_one_and_zero_of_boundedGrowth hG
  intro γ hγ
  rw [Set.mem_Icc]
  by_contra! h_out
  rw [mem_muSpectrum_iff] at hγ
  by_cases hlo : -a ≤ γ
  · exact hγ (admitsMuD_iff.mpr ⟨fun _ ↦ 1,
      admitsMuDProj_iff.mpr ⟨a - γ, 1, hone γ (h_out hlo)⟩⟩)
  · exact hγ (admitsMuD_iff.mpr ⟨fun _ ↦ 0,
      admitsMuDProj_iff.mpr ⟨-1, -γ - a, hzero γ (not_le.mp hlo)⟩⟩)

/-- Under `(Nμ, ε)`-bounded growth, `Σ_NμD(A)`, `Σ_sNμD^UPP(A)`, and `Σ_sNμD(A)` are all bounded
sets. -/
theorem isBounded_nmuSpectrum_of_hasNMuBoundedGrowth {d : ℕ} {μ : DiscreteGrowthRate} {ε : ℝ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : HasNMuBoundedGrowth μ ε A) :
    Bornology.IsBounded (nmuSpectrum μ A) ∧
      Bornology.IsBounded (uppSNmuSpectrum μ A) ∧
      Bornology.IsBounded (sNmuSpectrum μ A) := by
  rcases h with ⟨_, K, a, hG⟩
  have hbdd_nmu : Bornology.IsBounded (nmuSpectrum μ A) :=
    Bornology.IsBounded.subset (Metric.isBounded_Icc (-(a + ε)) (a + ε))
      (nmuSpectrum_subset_Icc_of_boundedGrowth hG)
  obtain ⟨h1, h2, _⟩ := spectrum_inclusions μ A
  exact ⟨hbdd_nmu, hbdd_nmu.subset h2, (hbdd_nmu.subset h2).subset h1⟩

/-- Under uniform `μ`-bounded growth, `Σ_μD(A)` is a bounded set. -/
theorem isBounded_muSpectrum_of_hasMuBoundedGrowth {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : HasMuBoundedGrowth μ A) :
    Bornology.IsBounded (muSpectrum μ A) := by
  rcases h with ⟨K, a, hG⟩
  exact Bornology.IsBounded.subset (Metric.isBounded_Icc (-a) a)
    (muSpectrum_subset_Icc_of_boundedGrowth hG)

/-! ### Weighted invariant manifolds, spectral gaps, and Lemma 3.9 -/

/-- Monotonicity of weighted stable manifolds: `γ ≤ ζ` implies `S_γ ⊆ S_ζ` (without requiring
`A` nonsingular). -/
theorem stableManifold_weightedSystem_mono {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ ζ : ℝ} (hγζ : γ ≤ ζ) :
    stableManifold (weightedSystem μ γ A) ⊆ stableManifold (weightedSystem μ ζ A) := by
  rintro ⟨n, ξ⟩ hξ
  rw [mem_stableManifold_iff_fwdEvol_bdd] at hξ ⊢
  obtain ⟨C, hC⟩ := hξ
  refine ⟨max C 0, fun k hk ↦ ?_⟩
  have hnk : n ≤ k := le_trans (le_max_right 0 n) hk
  rw [fwdEvol_weightedSystem_shift μ γ ζ A hnk, map_smul, LinearMap.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
  have hrpow : (μ k / μ n) ^ (γ - ζ) ≤ 1 := by
    have hexp_le : γ - ζ ≤ 0 := by linarith
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hexp_le
  calc (μ k / μ n) ^ (γ - ζ) * ‖Matrix.toEuclideanLin (fwdEvol (weightedSystem μ γ A) k n) ξ‖
      ≤ 1 * max C 0 := mul_le_mul hrpow (le_trans (hC k hk) (le_max_left C 0))
          (norm_nonneg _) zero_le_one
    _ = max C 0 := one_mul _

/-- Antitonicity of weighted unstable manifolds: `γ ≤ ζ` implies `U_ζ ⊆ U_γ` (without requiring
`A` nonsingular). -/
theorem unstableManifold_weightedSystem_anti {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ ζ : ℝ} (hγζ : γ ≤ ζ) :
    unstableManifold (weightedSystem μ ζ A) ⊆ unstableManifold (weightedSystem μ γ A) := by
  rintro ⟨n, ξ⟩ hξ
  rw [mem_unstableManifold_iff] at hξ ⊢
  rcases hξ with ⟨xζ, hxζ, rfl, hbdd⟩
  let xγ : ℤ → EuclideanSpace ℝ (Fin d) := fun k ↦ ((μ k / μ n) ^ (ζ - γ)) • xζ k
  have hxγ_sol : IsSolution (weightedSystem μ γ A) xγ := by
    rw [isSolution_iff] at hxζ ⊢
    intro k
    dsimp only [xγ]
    rw [weightedSystem_eq_shift μ ζ γ A, weightedSystem_apply, map_smul, map_smul,
      LinearMap.smul_apply, ← hxζ k, smul_smul, mul_comm ((μ k / μ n) ^ (ζ - γ))]
    have hdiv : (μ (k + 1) / μ k) * (μ k / μ n) = μ (k + 1) / μ n := by
      have hk_ne : μ k ≠ 0 := (μ.pos k).ne'
      field_simp
    have hsc : (μ (k + 1) / μ k) ^ (-(γ - ζ)) * (μ k / μ n) ^ (ζ - γ) =
        (μ (k + 1) / μ n) ^ (ζ - γ) := by
      have hexp_eq : -(γ - ζ) = ζ - γ := by ring
      rw [hexp_eq, ← Real.mul_rpow (μ.div_nonneg (k + 1) k) (μ.div_nonneg k n), hdiv]
    rw [hsc]
  have hxγ_n : xγ n = xζ n := by
    dsimp only [xγ]
    rw [div_self (μ.pos n).ne', Real.one_rpow, one_smul]
  refine ⟨xγ, hxγ_sol, hxγ_n, ?_⟩
  rw [Metric.isBounded_range_iff] at hbdd ⊢
  obtain ⟨B, hB⟩ := hbdd
  let Sfin : Finset ℤ := Finset.Icc (min 0 n) 0
  have hne : Sfin.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨min_le_left 0 n, le_rfl⟩⟩
  let Mfin : ℝ := Sfin.sup' hne fun j ↦ ‖xγ j‖
  let M : ℝ := max (B + ‖xζ 0‖) Mfin
  have hbd : ∀ k : {k : ℤ // k ≤ 0}, ‖xγ k.1‖ ≤ M := by
    rintro ⟨k, hk0⟩
    by_cases hkn : k < min 0 n
    · have hk_le_n : k ≤ n := (lt_of_lt_of_le hkn (min_le_right 0 n)).le
      dsimp only [xγ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
      have hrpow : (μ k / μ n) ^ (ζ - γ) ≤ 1 := by
        have hexp_ge : 0 ≤ ζ - γ := by linarith
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n)
            (μ.div_le_one_of_ge hk_le_n) hexp_ge
      have hd := hB ⟨k, hk0⟩ ⟨0, le_rfl⟩
      rw [dist_eq_norm] at hd
      have hnorm_k : ‖xζ k‖ ≤ B + ‖xζ 0‖ := by linarith [norm_sub_norm_le (xζ k) (xζ 0)]
      have hle : (μ k / μ n) ^ (ζ - γ) * ‖xζ k‖ ≤ B + ‖xζ 0‖ := by
        calc (μ k / μ n) ^ (ζ - γ) * ‖xζ k‖ ≤ 1 * (B + ‖xζ 0‖) :=
              mul_le_mul hrpow hnorm_k (norm_nonneg _) zero_le_one
          _ = B + ‖xζ 0‖ := one_mul _
      exact le_trans hle (le_max_left _ _)
    · have hmem : k ∈ Sfin := Finset.mem_Icc.mpr ⟨not_lt.mp hkn, hk0⟩
      exact le_trans (Finset.le_sup' (fun j ↦ ‖xγ j‖) hmem) (le_max_right _ _)
  refine ⟨2 * M, fun i j ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖xγ i.1 - xγ j.1‖ ≤ ‖xγ i.1‖ + ‖xγ j.1‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hbd i) (hbd j)
    _ = 2 * M := by ring

/-- Order-theoretic characterization of connected components ("spectral gaps") in a subset
`F ⊆ ℝ`: for `x, y ∈ F`, `connectedComponentIn F x = connectedComponentIn F y` if and only if
`[min x y, max x y] ⊆ F`. -/
theorem connectedComponentIn_eq_iff_Icc_subset {F : Set ℝ} {x y : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) :
    connectedComponentIn F x = connectedComponentIn F y ↔
      Set.Icc (min x y) (max x y) ⊆ F := by
  constructor
  · intro heq
    have hx_c : x ∈ connectedComponentIn F x := mem_connectedComponentIn hx
    have hy_c : y ∈ connectedComponentIn F x := heq ▸ mem_connectedComponentIn hy
    have hmin : min x y ∈ connectedComponentIn F x := by
      rcases min_choice x y with h | h <;> rwa [h]
    have hmax : max x y ∈ connectedComponentIn F x := by
      rcases max_choice x y with h | h <;> rwa [h]
    exact Set.Subset.trans
      (isPreconnected_connectedComponentIn.ordConnected.out hmin hmax)
      (connectedComponentIn_subset F x)
  · intro hsub
    have hx_mem : x ∈ Set.Icc (min x y) (max x y) := ⟨min_le_left x y, le_max_left x y⟩
    have hy_mem : y ∈ Set.Icc (min x y) (max x y) := ⟨min_le_right x y, le_max_right x y⟩
    exact connectedComponentIn_eq
      (isPreconnected_Icc.subset_connectedComponentIn hx_mem hsub hy_mem)

/-- Convex interpolation of dichotomy bounds with a shared projector `P`: if `γ ≤ η ≤ ζ`,
`weightedSystem μ γ A` satisfies forward bounds `(K₁, α, θ)` with `P`, and `weightedSystem μ ζ A`
satisfies backward bounds `(K₂, β, ν)` with `P`, then `weightedSystem μ η A` satisfies
`HasDichotomyBounds μ (weightedSystem μ η A) P (max K₁ K₂) α β θ ν`. -/
lemma hasDichotomyBounds_weightedSystem_interp {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ η ζ α βγ αζ β θ νγ θζ ν K₁ K₂ : ℝ}
    (hγη : γ ≤ η) (hηζ : η ≤ ζ)
    (hBγ : HasDichotomyBounds μ (weightedSystem μ γ A) P K₁ α βγ θ νγ)
    (hBζ : HasDichotomyBounds μ (weightedSystem μ ζ A) P K₂ αζ β θζ ν) :
    HasDichotomyBounds μ (weightedSystem μ η A) P (max K₁ K₂) α β θ ν := by
  rw [hasDichotomyBounds_iff] at hBγ hBζ ⊢
  rcases hBγ with ⟨hPγ, hK₁, hfwdγ, _⟩
  rcases hBζ with ⟨_, _, _, hbwdζ⟩
  have hP : IsInvariantProjector A P := isInvariantProjector_weightedSystem_iff.mp hPγ
  refine ⟨isInvariantProjector_weightedSystem_iff.mpr hP, le_trans hK₁ (le_max_left K₁ K₂),
    fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
  · rw [fwdEvol_weightedSystem_shift μ γ η A hnk, smul_mul_assoc, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
    have hrpow : (μ k / μ n) ^ (γ - η) ≤ 1 := by
      have hexp_le : γ - η ≤ 0 := by linarith
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hexp_le
    calc (μ k / μ n) ^ (γ - η) * ‖fwdEvol (weightedSystem μ γ A) k n * P n‖
        ≤ 1 * (K₁ * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) :=
          mul_le_mul hrpow (hfwdγ k n hnk) (norm_nonneg _) zero_le_one
      _ ≤ max K₁ K₂ * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂)
              (Real.rpow_nonneg (μ.div_nonneg k n) _))
            (Real.rpow_nonneg (μ.nonneg n) _)
  · rw [bwdComplEvol_weightedSystem_shift μ ζ η hP hkn, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
    have hrpow : (μ k / μ n) ^ (ζ - η) ≤ 1 := by
      have hexp_ge : 0 ≤ ζ - η := by linarith
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n) (μ.div_le_one_of_ge hkn) hexp_ge
    calc (μ k / μ n) ^ (ζ - η) * ‖bwdComplEvol (weightedSystem μ ζ A) P k n‖
        ≤ 1 * (K₂ * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) :=
          mul_le_mul hrpow (hbwdζ k n hkn) (norm_nonneg _) zero_le_one
      _ ≤ max K₁ K₂ * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂)
              (Real.rpow_nonneg (μ.div_nonneg k n) _))
            (Real.rpow_nonneg (μ.nonneg n) _)

/-- If `γ ≤ η ≤ ζ` and both `γ` and `ζ` admit `sNμD` (resp. `NμD`, `μD`) with the same projector
`P`, then `η` admits `sNμD` (resp. `NμD`, `μD`) with `P`. -/
theorem admitsProj_weightedSystem_of_Icc {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ η ζ : ℝ} (hγη : γ ≤ η) (hηζ : η ≤ ζ) :
    (AdmitsSNMuDProj μ (weightedSystem μ γ A) P → AdmitsSNMuDProj μ (weightedSystem μ ζ A) P →
      AdmitsSNMuDProj μ (weightedSystem μ η A) P) ∧
    (AdmitsNMuDProj μ (weightedSystem μ γ A) P → AdmitsNMuDProj μ (weightedSystem μ ζ A) P →
      AdmitsNMuDProj μ (weightedSystem μ η A) P) ∧
    (AdmitsMuDProj μ (weightedSystem μ γ A) P → AdmitsMuDProj μ (weightedSystem μ ζ A) P →
      AdmitsMuDProj μ (weightedSystem μ η A) P) := by
  refine ⟨fun hγ hζ ↦ ?_, fun hγ hζ ↦ ?_, fun hγ hζ ↦ ?_⟩
  · rw [admitsSNMuDProj_iff] at hγ hζ ⊢
    rcases hγ with ⟨α, βγ, θ, νγ, hDγ⟩
    rcases hζ with ⟨αζ, β, θζ, ν, hDζ⟩
    rw [admitsSNMuDWith_iff] at hDγ hDζ
    rcases hDγ with ⟨hα, _, hθ, _, K₁, hB₁⟩
    rcases hDζ with ⟨_, hβ, _, hν, K₂, hB₂⟩
    exact ⟨α, β, θ, ν, admitsSNMuDWith_iff.mpr
      ⟨hα, hβ, hθ, hν, max K₁ K₂, hasDichotomyBounds_weightedSystem_interp hγη hηζ hB₁ hB₂⟩⟩
  · rw [admitsNMuDProj_iff] at hγ hζ ⊢
    rcases hγ with ⟨α, βγ, θ, νγ, hDγ⟩
    rcases hζ with ⟨αζ, β, θζ, ν, hDζ⟩
    rw [admitsNMuDWith_iff] at hDγ hDζ
    rcases hDγ with ⟨hα, _, hθ, _, hαθ, _, K₁, hB₁⟩
    rcases hDζ with ⟨_, hβ, _, hν, _, hβν, K₂, hB₂⟩
    exact ⟨α, β, θ, ν, admitsNMuDWith_iff.mpr
      ⟨hα, hβ, hθ, hν, hαθ, hβν, max K₁ K₂,
        hasDichotomyBounds_weightedSystem_interp hγη hηζ hB₁ hB₂⟩⟩
  · rw [admitsMuDProj_iff] at hγ hζ ⊢
    rcases hγ with ⟨α, βγ, hDγ⟩
    rcases hζ with ⟨αζ, β, hDζ⟩
    rw [admitsMuDWith_iff] at hDγ hDζ
    rcases hDγ with ⟨hα, _, K₁, hB₁⟩
    rcases hDζ with ⟨_, hβ, K₂, hB₂⟩
    exact ⟨α, β, admitsMuDWith_iff.mpr
      ⟨hα, hβ, max K₁ K₂, hasDichotomyBounds_weightedSystem_interp hγη hηζ hB₁ hB₂⟩⟩

/-- Unique projector extraction on `nmuResolvent μ A`: if `J ⊆ nmuResolvent μ A` is an interval
(`Set.OrdConnected J` — in particular any interval containing `γ` and `ζ`), then the `NμD`
projectors and weighted stable/unstable manifolds at `γ` and `ζ` coincide. -/
theorem manifolds_eq_of_interval_subset_nmuResolvent {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {J : Set ℝ} (hJ_ord : J.OrdConnected)
    (hJ_sub : J ⊆ nmuResolvent μ A) {γ ζ : ℝ} (hγ : γ ∈ J) (hζ : ζ ∈ J) :
    stableManifold (weightedSystem μ γ A) = stableManifold (weightedSystem μ ζ A) ∧
      unstableManifold (weightedSystem μ ζ A) = unstableManifold (weightedSystem μ γ A) ∧
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsNMuDProj μ (weightedSystem μ γ A) P →
        AdmitsNMuDProj μ (weightedSystem μ ζ A) Q → P = Q := by
  classical
  have hIcc_J : Set.Icc (min γ ζ) (max γ ζ) ⊆ J := by
    have hmin : min γ ζ ∈ J := by rcases min_choice γ ζ with h | h <;> rwa [h]
    have hmax : max γ ζ ∈ J := by rcases max_choice γ ζ with h | h <;> rwa [h]
    exact hJ_ord.out hmin hmax
  have hIcc : Set.Icc (min γ ζ) (max γ ζ) ⊆ nmuResolvent μ A := Set.Subset.trans hIcc_J hJ_sub
  let projMap : nmuResolvent μ A → (ℤ → Matrix (Fin d) (Fin d) ℝ) :=
    fun x ↦ Classical.choose (admitsNMuD_iff.mp x.2)
  have hproj_spec : ∀ x : nmuResolvent μ A,
      AdmitsNMuDProj μ (weightedSystem μ x.1 A) (projMap x) :=
    fun x ↦ Classical.choose_spec (admitsNMuD_iff.mp x.2)
  have hproj_uniq : ∀ (x : nmuResolvent μ A) (R : ℤ → Matrix (Fin d) (Fin d) ℝ),
      AdmitsNMuDProj μ (weightedSystem μ x.1 A) R → R = projMap x := by
    intro x R hR
    have hUPP := (splitting_and_usp_upp_of_nmuD (hproj_spec x)).2.2.2.2.2
    exact hasUPP_iff.mp hUPP R (projMap x) hR.to_admitsSNMuDProj
      (hproj_spec x).to_admitsSNMuDProj
  have hloc : IsLocallyConstant projMap := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsNMuDProj_weightedSystem (hproj_spec x)
    refine ⟨Subtype.val ⁻¹' Set.Ioo (x.1 - ε) (x.1 + ε),
      isOpen_Ioo.preimage continuous_subtype_val, ⟨by linarith, by linarith⟩, fun y hy ↦ ?_⟩
    exact (hproj_uniq y (projMap x) (hnhd y.1 hy)).symm
  let incl : Set.Icc (min γ ζ) (max γ ζ) → nmuResolvent μ A :=
    fun t ↦ ⟨t.1, hIcc t.2⟩
  have hincl_cont : Continuous incl :=
    Continuous.subtype_mk continuous_subtype_val (fun t ↦ hIcc t.2)
  have hloc_Icc : IsLocallyConstant (projMap ∘ incl) :=
    hloc.comp_continuous hincl_cont
  have : PreconnectedSpace (Set.Icc (min γ ζ) (max γ ζ)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hγ_res : γ ∈ nmuResolvent μ A := hJ_sub hγ
  have hζ_res : ζ ∈ nmuResolvent μ A := hJ_sub hζ
  have heq_map : projMap ⟨γ, hγ_res⟩ = projMap ⟨ζ, hζ_res⟩ :=
    hloc_Icc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (⟨γ, min_le_left γ ζ, le_max_left γ ζ⟩ : Set.Icc (min γ ζ) (max γ ζ)))
      (Set.mem_univ (⟨ζ, min_le_right γ ζ, le_max_right γ ζ⟩ : Set.Icc (min γ ζ) (max γ ζ)))
  have hSγ := (splitting_and_usp_upp_of_nmuD (hproj_spec ⟨γ, hγ_res⟩))
  have hSζ := (splitting_and_usp_upp_of_nmuD (hproj_spec ⟨ζ, hζ_res⟩))
  refine ⟨hSγ.1.symm.trans (heq_map ▸ hSζ.1),
    hSζ.2.1.symm.trans (heq_map.symm ▸ hSγ.2.1), fun P Q hP hQ ↦ ?_⟩
  rw [hproj_uniq ⟨γ, hγ_res⟩ P hP, hproj_uniq ⟨ζ, hζ_res⟩ Q hQ, heq_map]

/-- Uniform `μD` counterpart of `manifolds_eq_of_interval_subset_nmuResolvent`. -/
theorem manifolds_eq_of_interval_subset_muResolvent {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {J : Set ℝ} (hJ_ord : J.OrdConnected)
    (hJ_sub : J ⊆ muResolvent μ A) {γ ζ : ℝ} (hγ : γ ∈ J) (hζ : ζ ∈ J) :
    stableManifold (weightedSystem μ γ A) = stableManifold (weightedSystem μ ζ A) ∧
      unstableManifold (weightedSystem μ ζ A) = unstableManifold (weightedSystem μ γ A) ∧
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsMuDProj μ (weightedSystem μ γ A) P →
        AdmitsMuDProj μ (weightedSystem μ ζ A) Q → P = Q := by
  have hJ_nmu : J ⊆ nmuResolvent μ A := Set.Subset.trans hJ_sub (resolvent_inclusions μ A).1
  obtain ⟨hS, hU, hPQ⟩ := manifolds_eq_of_interval_subset_nmuResolvent hJ_ord hJ_nmu hγ hζ
  exact ⟨hS, hU, fun P Q hP hQ ↦ hPQ P Q hP.to_admitsNMuDProj hQ.to_admitsNMuDProj⟩

/-- Four-way equivalence for `NμD` (Lemma 3.9 `\label{754}`, together with projector inequality
and spectral-gap separation): for `γ, ζ ∈ ρ_NμD(A)` with `γ < ζ` and their respective `NμD`
projectors `P_γ, P_ζ`, the following conditions are equivalent:
1. `S_ζ ∩ U_γ ≠ ℤ × {0}`;
2. `[γ, ζ] ∩ Σ_NμD(A) ≠ ∅`;
3. `finrank (S_γ(0)) < finrank (S_ζ(0))`;
4. `finrank (U_ζ(0)) < finrank (U_γ(0))`;
5. `P_γ ≠ P_ζ`. -/
theorem nmu_manifold_inter_spectrum_rank_tfae {d : ℕ} {μ : DiscreteGrowthRate}
    {A Pγ Pζ : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ ζ : ℝ} (hlt : γ < ζ)
    (hPγ : AdmitsNMuDProj μ (weightedSystem μ γ A) Pγ)
    (hPζ : AdmitsNMuDProj μ (weightedSystem μ ζ A) Pζ) :
    List.TFAE
      [stableManifold (weightedSystem μ ζ A) ∩ unstableManifold (weightedSystem μ γ A) ≠
          Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin d))},
       (Set.Icc γ ζ ∩ nmuSpectrum μ A).Nonempty,
       Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) 0) <
         Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) 0),
       Module.finrank ℝ (unstableSubmodule (weightedSystem μ ζ A) 0) <
         Module.finrank ℝ (unstableSubmodule (weightedSystem μ γ A) 0),
       Pγ ≠ Pζ] := by
  have hsp_γ := splitting_and_usp_upp_of_nmuD hPγ
  have hsp_ζ := splitting_and_usp_upp_of_nmuD hPζ
  have hS_eq : ∀ (x : ℝ) (P : ℤ → Matrix (Fin d) (Fin d) ℝ),
      projectorImageManifold P = stableManifold (weightedSystem μ x A) →
      ∀ n : ℤ, stableSubmodule (weightedSystem μ x A) n =
        LinearMap.range (Matrix.toEuclideanLin (P n)) := by
    intro x P hIm n
    ext v
    rw [mem_stableSubmodule_iff, ← hIm, mem_projectorImageManifold_iff]
  have hU_eq : ∀ (x : ℝ) (P : ℤ → Matrix (Fin d) (Fin d) ℝ),
      projectorKerManifold P = unstableManifold (weightedSystem μ x A) →
      ∀ n : ℤ, unstableSubmodule (weightedSystem μ x A) n =
        LinearMap.ker (Matrix.toEuclideanLin (P n)) := by
    intro x P hKer n
    ext v
    rw [mem_unstableSubmodule_iff, ← hKer, mem_projectorKerManifold_iff]
  have hS_le : ∀ n : ℤ, stableSubmodule (weightedSystem μ γ A) n ≤
      stableSubmodule (weightedSystem μ ζ A) n := by
    intro n v hv
    rw [mem_stableSubmodule_iff] at hv ⊢
    exact stableManifold_weightedSystem_mono hlt.le hv
  have hU_le : ∀ n : ℤ, unstableSubmodule (weightedSystem μ ζ A) n ≤
      unstableSubmodule (weightedSystem μ γ A) n := by
    intro n v hv
    rw [mem_unstableSubmodule_iff] at hv ⊢
    exact unstableManifold_weightedSystem_anti hlt.le hv
  have hrk_Sγ : ∀ n : ℤ,
      Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) n) = (Pγ 0).rank := by
    intro n
    rw [hS_eq γ Pγ hsp_γ.1 n, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
      hPγ.to_admitsSNMuDProj.isInvariantProjector.rank_eq n 0]
  have hrk_Sζ : ∀ n : ℤ,
      Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) n) = (Pζ 0).rank := by
    intro n
    rw [hS_eq ζ Pζ hsp_ζ.1 n, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
      hPζ.to_admitsSNMuDProj.isInvariantProjector.rank_eq n 0]
  have hrk_Uγ : ∀ n : ℤ,
      Module.finrank ℝ (unstableSubmodule (weightedSystem μ γ A) n) + (Pγ 0).rank = d := by
    intro n
    rw [hU_eq γ Pγ hsp_γ.2.1 n, ← hrk_Sγ n, hS_eq γ Pγ hsp_γ.1 n, add_comm]
    simpa [finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (Pγ n))
  have hrk_Uζ : ∀ n : ℤ,
      Module.finrank ℝ (unstableSubmodule (weightedSystem μ ζ A) n) + (Pζ 0).rank = d := by
    intro n
    rw [hU_eq ζ Pζ hsp_ζ.2.1 n, ← hrk_Sζ n, hS_eq ζ Pζ hsp_ζ.1 n, add_comm]
    simpa [finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (Pζ n))
  have hrk_le : (Pγ 0).rank ≤ (Pζ 0).rank := by
    rw [← hrk_Sγ 0, ← hrk_Sζ 0]
    exact Submodule.finrank_mono (hS_le 0)
  tfae_have 1 → 5 := by
    intro hinter hPQ
    subst hPQ
    apply hinter
    rw [← hsp_ζ.1, ← hsp_γ.2.1]
    ext ⟨n, v⟩
    simp only [Set.mem_inter_iff, mem_projectorImageManifold_iff, mem_projectorKerManifold_iff,
      LinearMap.mem_ker, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hv0⟩
      rw [← toEuclideanLin_mul_apply_spec,
        hPγ.to_admitsSNMuDProj.isInvariantProjector.idem n] at hv0
      exact hv0
    · rintro rfl
      exact ⟨⟨0, map_zero _⟩, map_zero _⟩
  tfae_have 5 → 2 := by
    intro hne
    by_contra! hempty
    have hsub : Set.Icc γ ζ ⊆ nmuResolvent μ A := by
      intro x hx
      by_contra hx_not
      exact Set.not_nonempty_iff_eq_empty.mpr hempty ⟨x, hx, hx_not⟩
    have hPQ := (manifolds_eq_of_interval_subset_nmuResolvent Set.ordConnected_Icc hsub
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩).2.2 Pγ Pζ hPγ hPζ
    exact hne hPQ
  tfae_have 2 → 3 := by
    intro hspec
    rw [hrk_Sγ 0, hrk_Sζ 0]
    refine lt_of_le_of_ne hrk_le fun hrk_eq ↦ ?_
    have hPQ : Pγ = Pζ := by
      ext n : 1
      refine eq_of_idem_of_range_eq_of_ker_eq
        (hPγ.to_admitsSNMuDProj.isInvariantProjector.idem n)
        (hPζ.to_admitsSNMuDProj.isInvariantProjector.idem n) ?_ ?_
      · rw [← hS_eq γ Pγ hsp_γ.1 n, ← hS_eq ζ Pζ hsp_ζ.1 n]
        exact Submodule.eq_of_le_of_finrank_eq (hS_le n) (by rw [hrk_Sγ n, hrk_Sζ n, hrk_eq])
      · rw [← hU_eq γ Pγ hsp_γ.2.1 n, ← hU_eq ζ Pζ hsp_ζ.2.1 n]
        exact (Submodule.eq_of_le_of_finrank_eq (hU_le n)
          (by have := hrk_Uγ n; have := hrk_Uζ n; omega)).symm
    subst hPQ
    rcases hspec with ⟨η, ⟨hγη, hηζ⟩, hη_spec⟩
    have hη_proj := (admitsProj_weightedSystem_of_Icc hγη hηζ).2.1 hPγ hPζ
    exact hη_spec (admitsNMuD_iff.mpr ⟨Pγ, hη_proj⟩)
  tfae_have 3 ↔ 4 := by
    have h1 := hrk_Uγ 0
    have h2 := hrk_Uζ 0
    rw [hrk_Sγ 0, hrk_Sζ 0]
    omega
  tfae_have 3 → 1 := by
    intro hlt_rk heq_triv
    rw [hrk_Sγ 0, hrk_Sζ 0] at hlt_rk
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (stableSubmodule (weightedSystem μ ζ A) 0) (unstableSubmodule (weightedSystem μ γ A) 0)
    have hsup_le : Module.finrank ℝ
        ↥(stableSubmodule (weightedSystem μ ζ A) 0 ⊔
          unstableSubmodule (weightedSystem μ γ A) 0) ≤ d := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le
        (stableSubmodule (weightedSystem μ ζ A) 0 ⊔ unstableSubmodule (weightedSystem μ γ A) 0)
    have h1 := hrk_Sζ 0
    have h2 := hrk_Uγ 0
    have hinf_pos : 0 < Module.finrank ℝ
        ↥(stableSubmodule (weightedSystem μ ζ A) 0 ⊓
          unstableSubmodule (weightedSystem μ γ A) 0) := by omega
    obtain ⟨⟨v, hv⟩, hv_ne⟩ := @exists_ne
      ↥(stableSubmodule (weightedSystem μ ζ A) 0 ⊓ unstableSubmodule (weightedSystem μ γ A) 0)
      (Module.nontrivial_of_finrank_pos hinf_pos) 0
    have hmem : ((0 : ℤ), v) ∈
        stableManifold (weightedSystem μ ζ A) ∩ unstableManifold (weightedSystem μ γ A) :=
      ⟨mem_stableSubmodule_iff.mp hv.1, mem_unstableSubmodule_iff.mp hv.2⟩
    rw [heq_triv] at hmem
    exact hv_ne (Subtype.ext (Set.mem_singleton_iff.mp hmem.2))
  tfae_finish

/-- Uniform `μD` counterpart of Lemma 3.9. -/
theorem mu_manifold_inter_spectrum_rank_tfae {d : ℕ} {μ : DiscreteGrowthRate}
    {A Pγ Pζ : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ ζ : ℝ} (hlt : γ < ζ)
    (hPγ : AdmitsMuDProj μ (weightedSystem μ γ A) Pγ)
    (hPζ : AdmitsMuDProj μ (weightedSystem μ ζ A) Pζ) :
    List.TFAE
      [stableManifold (weightedSystem μ ζ A) ∩ unstableManifold (weightedSystem μ γ A) ≠
          Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin d))},
       (Set.Icc γ ζ ∩ muSpectrum μ A).Nonempty,
       Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) 0) <
         Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) 0),
       Module.finrank ℝ (unstableSubmodule (weightedSystem μ ζ A) 0) <
         Module.finrank ℝ (unstableSubmodule (weightedSystem μ γ A) 0),
       Pγ ≠ Pζ] := by
  have htfae := nmu_manifold_inter_spectrum_rank_tfae hlt hPγ.to_admitsNMuDProj
    hPζ.to_admitsNMuDProj
  tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_have 3 ↔ 4 := htfae.out 3 4
  tfae_have 3 ↔ 5 := htfae.out 3 5
  tfae_have 5 → 2 := by
    intro hne
    by_contra! hempty
    have hsub : Set.Icc γ ζ ⊆ muResolvent μ A := by
      intro x hx
      by_contra hx_not
      exact Set.not_nonempty_iff_eq_empty.mpr hempty ⟨x, hx, hx_not⟩
    have hPQ := (manifolds_eq_of_interval_subset_muResolvent Set.ordConnected_Icc hsub
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩).2.2 Pγ Pζ hPγ hPζ
    exact hne hPQ
  tfae_have 2 → 5 := by
    rintro ⟨η, ⟨hγη, hηζ⟩, hη_spec⟩ rfl
    exact hη_spec (admitsMuD_iff.mpr ⟨Pγ, (admitsProj_weightedSystem_of_Icc hγη hηζ).2.2 hPγ hPζ⟩)
  tfae_finish

/-- Nonemptiness of `Σ_NμD(A)` under `(Nμ, ε)`-bounded growth for `d ≥ 1` (Remark after
Lemma 3.9). -/
theorem nmuSpectrum_nonempty_of_hasNMuBoundedGrowth {d : ℕ} [NeZero d] {μ : DiscreteGrowthRate}
    {ε : ℝ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : HasNMuBoundedGrowth μ ε A) :
    (nmuSpectrum μ A).Nonempty := by
  rcases h with ⟨hε, K, a, hG⟩
  have ha : 0 ≤ a := hG.2.2.2.1
  let γ : ℝ := -(a + ε) - 1
  let ζ : ℝ := a + ε + 1
  have hPγ : AdmitsNMuDProj μ (weightedSystem μ γ A) (fun _ ↦ 0) :=
    admitsNMuDProj_iff.mpr ⟨-1, -γ - a, 0, ε,
      admitsNMuDWith_zero_of_boundedGrowth hG (by dsimp only [γ]; linarith)⟩
  have hPζ : AdmitsNMuDProj μ (weightedSystem μ ζ A) (fun _ ↦ 1) :=
    admitsNMuDProj_iff.mpr ⟨a - ζ, 1, ε, 0,
      admitsNMuDWith_one_of_boundedGrowth hG (by dsimp only [ζ]; linarith)⟩
  have hne : (fun _ : ℤ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) ≠ (fun _ ↦ 1) := by
    intro heq
    have i0 : Fin d := ⟨0, NeZero.pos d⟩
    have h01 := congrFun (congrFun (congrFun heq 0) i0) i0
    simp at h01
  have hlt : γ < ζ := by dsimp only [γ, ζ]; linarith
  have hspec := ((nmu_manifold_inter_spectrum_rank_tfae hlt hPγ hPζ).out 5 2).mp hne
  rcases hspec with ⟨η, _, hη⟩
  exact ⟨η, hη⟩

/-- Nonemptiness of `Σ_μD(A)` under uniform `μ`-bounded growth for `d ≥ 1`. -/
theorem muSpectrum_nonempty_of_hasMuBoundedGrowth {d : ℕ} [NeZero d] {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : HasMuBoundedGrowth μ A) :
    (muSpectrum μ A).Nonempty := by
  rcases h with ⟨K, a, hG⟩
  have ha : 0 ≤ a := hG.2.2.2.1
  obtain ⟨hone, hzero⟩ := admitsMuDWith_one_and_zero_of_boundedGrowth hG
  let γ : ℝ := -a - 1
  let ζ : ℝ := a + 1
  have hPγ : AdmitsMuDProj μ (weightedSystem μ γ A) (fun _ ↦ 0) :=
    admitsMuDProj_iff.mpr ⟨-1, -γ - a, hzero γ (by dsimp only [γ]; linarith)⟩
  have hPζ : AdmitsMuDProj μ (weightedSystem μ ζ A) (fun _ ↦ 1) :=
    admitsMuDProj_iff.mpr ⟨a - ζ, 1, hone ζ (by dsimp only [ζ]; linarith)⟩
  have hne : (fun _ : ℤ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) ≠ (fun _ ↦ 1) := by
    intro heq
    have i0 : Fin d := ⟨0, NeZero.pos d⟩
    have h01 := congrFun (congrFun (congrFun heq 0) i0) i0
    simp at h01
  have hlt : γ < ζ := by dsimp only [γ, ζ]; linarith
  have hspec := ((mu_manifold_inter_spectrum_rank_tfae hlt hPγ hPζ).out 5 2).mp hne
  rcases hspec with ⟨η, _, hη⟩
  exact ⟨η, hη⟩

end Papers.arxiv_2501_04676
