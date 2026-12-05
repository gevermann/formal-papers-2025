module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.MainTheorem
public import Papers.arxiv_2507_10144.TwoBlockEquivalence
public import Papers.arxiv_2507_10144.LowRankKrylov

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Cluster Robustness Conjecture, Intrinsic Sylvester Challenge, and Applications

This module formalizes Section 3.2 of Nian Shao, *A structural bound for cluster robustness of
randomized small-block Lanczos* (`arXiv:2507.10144v2`,
`arXiv_new.tex`, lines 900--1154), together with the single-block
(`d = 1`) unconditional Chebyshev convergence corollary and an explicit `Fin 3` rational
non-vacuity witness for low-rank Krylov approximation, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Intrinsic Sylvester operator factorization (`\eqref{eq:intrinsic}`)**:
  `intrinsic_sylvester_factorization`, `intrinsic_sylvester_scalar_cancel`.
- **Conjecture 1 and unconditional `b = 1` theorem**:
  `ClusterRobustnessChiConjectureAt`, `clusterRobustnessChiConjectureAt_def`,
  `ClusterRobustnessChiConjecture`, `clusterRobustnessChiConjecture_def`,
  `clusterRobustnessChiConjectureAt_one`.
- **Corollary of Conjecture 1 and Remark 1**:
  `conj_sb_of_chiConjecture`.
- **Applications (`\label{cor:eig}` and `\label{cor:lr}`)**:
  `cor_eig_of_chiConjecture`, `cor_eig_d_eq_one_unconditional`,
  `cor_lr_of_chiConjecture`, `meyer_lowRank_and_ritz_finThree_witness`.

## Source correspondence

- `arXiv_new.tex`:
  - Section 3.2 (`\label{conj:chi}`, lines 908--911): `ClusterRobustnessChiConjectureAt`,
    `ClusterRobustnessChiConjecture`, `clusterRobustnessChiConjectureAt_one`.
  - Section 3.2 (`\label{conj:sb}`, lines 916--928):
    `conj_sb_of_chiConjecture`.
  - Section 3.2.2 (`\eqref{eq:intrinsic}`, lines 1108--1115):
    `intrinsic_sylvester_factorization`, `intrinsic_sylvester_scalar_cancel`.
  - Section 3.2.3 (`\label{cor:eig}`, lines 1120--1132):
    `cor_eig_of_chiConjecture`, `cor_eig_d_eq_one_unconditional`.
  - Section 3.2.3 (`\label{cor:lr}`, lines 1134--1154):
    `cor_lr_of_chiConjecture`, `meyer_lowRank_and_ritz_finThree_witness`.
-/

public section

namespace Papers.arxiv_2507_10144

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Intrinsic Sylvester Operator Factorization (`\eqref{eq:intrinsic}`) -/

section IntrinsicOperator

/-- **Intrinsic Sylvester factorization (`\eqref{eq:intrinsic}`, `arXiv_new.tex:1108--1111`)**:
for any invertible `b × b` matrix `Ω_i`, the Sylvester-type operator
`diag(lam_i) * Ω_i - Ω_i * (Ω_tilde_j⁻¹ * diag(lam_j) * Ω_tilde_j)` factors as
`Ω_i * (Ω_i⁻¹ * diag(lam_i) * Ω_i - Ω_tilde_j⁻¹ * diag(lam_j) * Ω_tilde_j)`. -/
theorem intrinsic_sylvester_factorization {b : ℕ}
    (lam_i lam_j : Fin b → ℝ) {Ω_i : Matrix (Fin b) (Fin b) ℝ}
    (Ω_tilde_j : Matrix (Fin b) (Fin b) ℝ) (hΩ_i : IsUnit Ω_i) :
    Matrix.diagonal lam_i * Ω_i -
        Ω_i * (Ω_tilde_j⁻¹ * Matrix.diagonal lam_j * Ω_tilde_j) =
      Ω_i * (Ω_i⁻¹ * Matrix.diagonal lam_i * Ω_i -
        Ω_tilde_j⁻¹ * Matrix.diagonal lam_j * Ω_tilde_j) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Ω_i).mp hΩ_i
  conv_rhs =>
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc Ω_i Ω_i⁻¹,
      Matrix.mul_nonsing_inv Ω_i hdet, Matrix.one_mul]

/-- **Single-vector (`b = 1`) cancellation in `\eqref{eq:intrinsic}` (`arXiv_new.tex:1113`)**:
when `b = 1` and `Ω_tilde_j` is invertible, scalar commutativity cancels `Ω_tilde_j⁻¹` and
`Ω_tilde_j`, reducing `\eqref{eq:intrinsic}` to `(lam_i 0 - lam_j 0) • Ω_i`. -/
theorem intrinsic_sylvester_scalar_cancel (lam_i lam_j : Fin 1 → ℝ)
    (Ω_i : Matrix (Fin 1) (Fin 1) ℝ) {Ω_tilde_j : Matrix (Fin 1) (Fin 1) ℝ}
    (hΩ_j : IsUnit Ω_tilde_j) :
    Matrix.diagonal lam_i * Ω_i -
        Ω_i * (Ω_tilde_j⁻¹ * Matrix.diagonal lam_j * Ω_tilde_j) =
      (lam_i 0 - lam_j 0) • Ω_i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Ω_tilde_j).mp hΩ_j
  have hconj : Ω_tilde_j⁻¹ * Matrix.diagonal lam_j * Ω_tilde_j =
      lam_j 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hd : Matrix.diagonal lam_j = lam_j 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext r c; fin_cases r; fin_cases c; simp
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.nonsing_inv_mul Ω_tilde_j hdet]
  rw [hconj]
  ext r c; fin_cases r; fin_cases c
  simp [Matrix.mul_apply, sub_mul]

end IntrinsicOperator

/-! ### 2. Conjecture 1 on Cluster Robustness and `b = 1` Theorem -/

section ClusterRobustnessConjecture

/-- **Conjecture 1 (`\label{conj:chi}`, `arXiv_new.tex:908--911`) at block size `b` and cluster
count `d` (`arXiv:2507.10144v2` open conjecture)**: there exists a tail-bound schedule `C : ℝ → ℝ`
depending only on `(b, d)` (with `1 ≤ C δ` for `0 < δ`) such that for every cluster interval
`[lmin_cl, lmax_cl]` and every family `lam : Fin d → Fin b → ℝ` of pairwise spectrum-disjoint
diagonal blocks in `[lmin_cl, lmax_cl]`, the product `chiMono * chiCoef` under `d` independent
`b × b` standard Gaussian matrices exceeds `C δ` with probability at most `δ`. -/
def ClusterRobustnessChiConjectureAt (b d : ℕ) : Prop :=
  ∃ C : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 1 ≤ C δ) ∧
    ∀ (lmin_cl lmax_cl : ℝ) (lam : Fin d → Fin b → ℝ),
      (∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl) →
      (∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) →
      ∀ {δ : ℝ}, 0 < δ →
        (Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b).real
          {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
            C δ < chiMono lmin_cl lmax_cl
              (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam *
              chiCoef (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam} ≤ δ

/-- Definitional expansion of `ClusterRobustnessChiConjectureAt`. -/
theorem clusterRobustnessChiConjectureAt_def (b d : ℕ) :
    ClusterRobustnessChiConjectureAt b d ↔
      ∃ C : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 1 ≤ C δ) ∧
        ∀ (lmin_cl lmax_cl : ℝ) (lam : Fin d → Fin b → ℝ),
          (∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl) →
          (∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) →
          ∀ {δ : ℝ}, 0 < δ →
            (Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b).real
              {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
                C δ < chiMono lmin_cl lmax_cl
                  (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam *
                  chiCoef (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam} ≤ δ :=
  Iff.rfl

/-- **Global Conjecture 1 (`\label{conj:chi}`, open conjecture in `arXiv:2507.10144`)**:
`ClusterRobustnessChiConjectureAt b d` holds for all block sizes `1 ≤ b` and cluster counts
`2 ≤ d`. -/
def ClusterRobustnessChiConjecture : Prop :=
  ∀ b d : ℕ, 1 ≤ b → 2 ≤ d → ClusterRobustnessChiConjectureAt b d

/-- Definitional expansion of `ClusterRobustnessChiConjecture`. -/
theorem clusterRobustnessChiConjecture_def :
    ClusterRobustnessChiConjecture ↔
      ∀ b d : ℕ, 1 ≤ b → 2 ≤ d → ClusterRobustnessChiConjectureAt b d :=
  Iff.rfl

/-- **Unconditional single-vector (`b = 1`) case of Conjecture 1 (`arXiv_new.tex:683, 914`)**:
when `b = 1` and `2 ≤ d`, `chiMono = 1` and `chiCoef ≤ 1` hold almost surely under
`Measure.pi (fun _ : Fin d ↦ stdGaussianMatrix 1 1)`, so `ClusterRobustnessChiConjectureAt 1 d`
holds unconditionally with the constant schedule `C δ = 1`. -/
theorem clusterRobustnessChiConjectureAt_one (d : ℕ) (hd : 2 ≤ d) :
    ClusterRobustnessChiConjectureAt 1 d := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, fun lmin_cl lmax_cl lam _ hlam_disj {δ} hδ ↦ ?_⟩
  let μ := Measure.pi fun _ : Fin d ↦ stdGaussianMatrix 1 1
  have hae :=
    ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix hlam_disj
  let Bad : Set (Fin d → Matrix (Fin 1) (Fin 1) ℝ) :=
    {Ω | ¬ (IsAllCycleChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam ∧
      IsUnit (blockVandermonde (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)))}
  have hsub : {Ω : Fin d → Matrix (Fin 1) (Fin 1) ℝ |
        1 < chiMono lmin_cl lmax_cl
          (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam *
          chiCoef (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam} ⊆ Bad := by
    intro Ω hΩ hnot
    have hm1 := chiMono_eq_one_of_b_eq_one rfl lmin_cl lmax_cl hnot.1
    have hc1 := chiCoef_le_one_of_b_eq_one rfl hd (fun _ ↦ rfl) hnot.1 hlam_disj
    have hle : chiMono lmin_cl lmax_cl
        (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam *
        chiCoef (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam ≤ 1 := by
      rw [hm1, one_mul]; exact hc1
    exact not_lt_of_ge hle hΩ
  have hBad0 : μ.real Bad = 0 := by
    rw [Measure.real, ae_iff.mp hae, ENNReal.toReal_zero]
  calc μ.real _ ≤ μ.real Bad := measureReal_mono hsub
    _ = 0 := hBad0
    _ ≤ δ := hδ.le

end ClusterRobustnessConjecture

/-! ### 3. Corollary of Conjecture 1 and Remark 1 -/

section CorollaryConjSB

private lemma measureReal_preimage_le_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsFiniteMeasure μ₁]
    {f : α → β} (hf : MeasurePreserving f μ₁ μ₂) (S : Set β) :
    μ₁.real (f ⁻¹' S) ≤ μ₂.real S := by
  let E := toMeasurable μ₂ S
  have hsub : f ⁻¹' S ⊆ f ⁻¹' E := Set.preimage_mono (subset_toMeasurable μ₂ S)
  have hmeas : NullMeasurableSet E μ₂ := (measurableSet_toMeasurable μ₂ S).nullMeasurableSet
  calc μ₁.real (f ⁻¹' S)
      ≤ μ₁.real (f ⁻¹' E) := measureReal_mono hsub
    _ = μ₂.real S := by
      rw [Measure.real, Measure.real, hf.measure_preimage hmeas, measure_toMeasurable]

private lemma crossBlockGap_pos_and_disjoint_of_relgap_pos {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    {lmin lmax lmin_cl lmax_cl : ℝ} {lam : Fin d → Fin b → ℝ}
    (hIcc_cl : ∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl)
    (hspec_out : lmin ≤ lmin_cl ∧ lmax_cl ≤ lmax)
    (hgap_pos : 0 < crossBlockGap lam / (lmax - lmin)) :
    0 < lmax - lmin ∧ 0 < crossBlockGap lam ∧
      ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s := by
  have hl_cl : lmin_cl ≤ lmax_cl :=
    (hIcc_cl ⟨0, by omega⟩ ⟨0, hb⟩).1.trans (hIcc_cl ⟨0, by omega⟩ ⟨0, hb⟩).2
  have hspan_nn : 0 ≤ lmax - lmin := by linarith [hspec_out.1, hspec_out.2, hl_cl]
  have hspan_pos : 0 < lmax - lmin :=
    lt_of_le_of_ne hspan_nn fun h0 ↦ by rw [← h0, div_zero] at hgap_pos; exact lt_irrefl 0 hgap_pos
  have hcgap_pos : 0 < crossBlockGap lam := by
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonpos_of_nonneg hle hspan_pos.le]
  refine ⟨hspan_pos, hcgap_pos, fun i j hij r s heq ↦ ?_⟩
  have hle : crossBlockGap lam ≤ |lam i r - lam j s| := by
    rw [crossBlockGap_def, dite_eq_left ⟨hd, hb⟩]
    exact Finset.inf'_le
      (fun p : Fin d × Fin d × Fin b × Fin b ↦ |lam p.1 p.2.2.1 - lam p.2.1 p.2.2.2|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, r, s), hij⟩)
  rw [heq, sub_self, abs_zero] at hle
  linarith

private lemma directedProjectionGap_lt_one_and_principalAngles_zero_eq {n r s : ℕ}
    (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {M : Matrix (Fin n) (Fin r) ℝ} (hQM : IsUnit (Qᵀ * M)) :
    (LinearMap.range Q.toEuclideanLin).directedProjectionGap
        (LinearMap.range M.toEuclideanLin) < 1 ∧
      (LinearMap.range Q.toEuclideanLin).principalAngles
        (LinearMap.range M.toEuclideanLin) 0 =
        (LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
          (LinearMap.range M.toEuclideanLin) := by
  let U := LinearMap.range Q.toEuclideanLin
  let W := LinearMap.range M.toEuclideanLin
  have hfromCols := tan_maxPrincipalAngle_range_fromCols_inv hrs Q Q_perp hQ hQp hQQp M hQM
  have hfinU : Module.finrank ℝ U = r := by
    simpa [U, finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_orth hQ)
  have hpa_eq : U.maxPrincipalAngle W = U.principalAngles W 0 :=
    Submodule.maxPrincipalAngle_eq_principalAngles_zero U W (hfinU.trans hfromCols.1.symm)
  have hdet := (Matrix.isUnit_iff_isUnit_det (Qᵀ * M)).mp hQM
  have hsum1 : Q * Qᵀ + Q_perp * Q_perpᵀ = 1 := by
    have h := fromCols_mul_transpose_eq_one hrs hQ hQp hQQp
    rwa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] at h
  have hsub1 : 1 - Q * Qᵀ = Q_perp * Q_perpᵀ := by rw [← hsum1]; abel
  let K : ℝ := Matrix.l2OpNorm ((Q_perpᵀ * M) * (Qᵀ * M)⁻¹)
  have hK0 : 0 ≤ K := Matrix.l2OpNorm_nonneg _
  have hgap_le := (tan_principalAngles_zero_le_of_exists_lift U W hK0 fun u hu ↦ by
    obtain ⟨c, rfl⟩ := hu
    let w := M.toEuclideanLin ((Qᵀ * M)⁻¹.toEuclideanLin c)
    refine ⟨w, ⟨_, rfl⟩, ?_, ?_⟩
    · rw [starProjection_range_eq_mul_transpose hQ]
      dsimp only [w]
      rw [← toEuclideanLin_mul_apply (Q * Qᵀ) M,
        ← toEuclideanLin_mul_apply ((Q * Qᵀ) * M) (Qᵀ * M)⁻¹,
        show (Q * Qᵀ) * M * (Qᵀ * M)⁻¹ = Q * ((Qᵀ * M) * (Qᵀ * M)⁻¹) by
          simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    · have hw_sub : w - (Q * Qᵀ).toEuclideanLin w = (Q_perp * Q_perpᵀ).toEuclideanLin w := by
        rw [← hsub1, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
      rw [Submodule.starProjection_orthogonal_val, starProjection_range_eq_mul_transpose hQ,
        hw_sub]
      dsimp only [w]
      rw [← toEuclideanLin_mul_apply (Q_perp * Q_perpᵀ) M,
        ← toEuclideanLin_mul_apply ((Q_perp * Q_perpᵀ) * M) (Qᵀ * M)⁻¹,
        show (Q_perp * Q_perpᵀ) * M * (Qᵀ * M)⁻¹ =
          Q_perp * ((Q_perpᵀ * M) * (Qᵀ * M)⁻¹) by simp only [Matrix.mul_assoc],
        toEuclideanLin_mul_apply Q_perp, isometry_toEuclideanLin hQp,
        isometry_toEuclideanLin hQ]
      exact norm_toEuclideanLin_le_l2OpNorm _ c).1
  have hden_pos : 0 < 1 + K ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hlt1 : K / Real.sqrt (1 + K ^ 2) < 1 := by
    rw [div_lt_one hsqrt_pos]
    have hsq : K ^ 2 < (Real.sqrt (1 + K ^ 2)) ^ 2 := by rw [Real.sq_sqrt hden_pos.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le hsq
  exact ⟨hgap_le.trans_lt hlt1, hpa_eq.symm⟩

private lemma directedProjectionGap_and_principalAngles_congr {n : ℕ}
    (U W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : W₁ = W₂) :
    U.directedProjectionGap W₁ = U.directedProjectionGap W₂ ∧
      U.principalAngles W₁ 0 = U.principalAngles W₂ 0 ∧
      U.maxPrincipalAngle W₁ = U.maxPrincipalAngle W₂ := by
  subst hW; exact ⟨rfl, rfl, rfl⟩

/-- **Corollary of Conjecture 1 (`\label{conj:sb}`, `arXiv_new.tex:916--928`, incl. Remark 1
`\label{rmk:sb}`)**: assuming `ClusterRobustnessChiConjectureAt b d` (`1 ≤ b`, `2 ≤ d < m`,
`m * b = n`), there exists a schedule `c_bdn : ℝ → ℝ` depending *only* on `(b, d, m, n)` and the
conjecture schedule `C` — completely independent of `A`, `[Q, Q_perp]`, whether the cluster
`[lmin_cl, lmax_cl]` is interior or exterior, and the separation between `lam` and `lam_perp` —
such that whenever `gap = crossBlockGap lam / (lmax - lmin) > 0`, for every `0 < δ`, with
`stdGaussianMatrix n b`-probability at least `1 - δ`:
`tan ∠(\mathrm{range}(Q), \mathcal{K}_d(A, \Omega)) ≤ (c_bdn δ / gap) ^ (d - 1)`. -/
theorem conj_sb_of_chiConjecture {m b n d : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hd : 2 ≤ d) (hdm : d < m) (hconj : ClusterRobustnessChiConjectureAt b d) :
    ∃ c_bdn : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 1 ≤ c_bdn δ) ∧
      ∀ {Q : Matrix (Fin n) (Fin (d * b)) ℝ}
        {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
        (_hQ : Qᵀ * Q = 1) (_hQp : Q_perpᵀ * Q_perp = 1) (_hQQp : Qᵀ * Q_perp = 0)
        {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
        {A : Matrix (Fin n) (Fin n) ℝ}
        (_hA : A = Matrix.fromCols Q Q_perp *
          Matrix.fromBlocks
            (Matrix.diagonal fun p ↦
              lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
            (Matrix.diagonal fun p ↦
              lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
          (Matrix.fromCols Q Q_perp)ᵀ)
        {lmin lmax lmin_cl lmax_cl : ℝ}
        (_hIcc_cl : ∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl)
        (_hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
          lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)
        (_hspec_out : lmin ≤ lmin_cl ∧ lmax_cl ≤ lmax)
        (_hgap_pos : 0 < crossBlockGap lam / (lmax - lmin))
        {δ : ℝ} (_hδ : 0 < δ),
        1 - δ ≤ (stdGaussianMatrix n b).real
          {Ω : Matrix (Fin n) (Fin b) ℝ |
            (LinearMap.range Q.toEuclideanLin).directedProjectionGap
              (blockKrylovSubspace A Ω d) < 1 ∧
            Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
              (blockKrylovSubspace A Ω d)) ≤
              (c_bdn δ / (crossBlockGap lam / (lmax - lmin))) ^ (d - 1) ∧
            Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
              (blockKrylovSubspace A Ω d) 0) ≤
              (c_bdn δ / (crossBlockGap lam / (lmax - lmin))) ^ (d - 1)} := by
  obtain ⟨C, hC1, hC_tail⟩ := hconj
  let bound_c : ℝ → ℝ := fun δ ↦
    ((d : ℝ) * n - b * d ^ 2) ^ 3 / (δ / 4) ^ 4 *
      (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / (δ / 4)))) ^ 4
  let c_bdn : ℝ → ℝ := fun δ ↦ max 1 (Real.sqrt (bound_c δ)) * C (δ / 4)
  refine ⟨c_bdn, fun δ hδ ↦ one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (hC1 (δ / 4) (by positivity)), ?_⟩
  intro Q Q_perp hQ hQp hQQp lam lam_perp A hA lmin lmax lmin_cl lmax_cl
    hIcc_cl hIcc_perp hspec_out hgap_pos δ hδ
  obtain ⟨hspan_pos, hcgap_pos, hlam_disj⟩ :=
    crossBlockGap_pos_and_disjoint_of_relgap_pos hd hb hIcc_cl hspec_out hgap_pos
  let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
  have hU : Uᵀ * U = 1 := transpose_mul_eigenBasisOfBlockPartition hmb hdm.le hQ hQp hQQp
  let f_head : Matrix (Fin n) (Fin b) ℝ → Fin d → Matrix (Fin b) (Fin b) ℝ :=
    fun Ω i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
  have hmp_head : MeasurePreserving f_head (stdGaussianMatrix n b)
      (Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b) :=
    (TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin m ↦ stdGaussianMatrix b b) (Fin.castLEEmb hdm.le)).comp
      (measurePreserving_blockSlice_stdGaussianMatrix hmb hU)
  have hae_wp : ∀ᵐ Ω ∂(stdGaussianMatrix n b),
      IsAllCycleChainWellPosed
        (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam :=
    hmp_head.quasiMeasurePreserving.ae <|
      (ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix hlam_disj).mono
        fun _ h ↦ h.1
  let δ₁ := δ / 4
  have hδ₁ : 0 < δ₁ := by positivity
  let Bad₁ : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | ¬ IsAllCycleChainWellPosed
      (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam}
  let Bad₂ : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
      bound_c δ < blockConditionFactor U hmb d Ω ^ 2}
  let S_chi : Set (Fin d → Matrix (Fin b) (Fin b) ℝ) :=
    {Ω_h | C δ₁ < chiMono lmin_cl lmax_cl
      (fun i ↦ (Ω_h i)⁻¹ * Matrix.diagonal (lam i) * Ω_h i) Ω_h lam *
      chiCoef (fun i ↦ (Ω_h i)⁻¹ * Matrix.diagonal (lam i) * Ω_h i) Ω_h lam}
  let Bad₃ : Set (Matrix (Fin n) (Fin b) ℝ) := f_head ⁻¹' S_chi
  have hBad₁_le : (stdGaussianMatrix n b).real Bad₁ = 0 := by
    rw [Measure.real, ae_iff.mp hae_wp, ENNReal.toReal_zero]
  have hBad₂_le : (stdGaussianMatrix n b).real Bad₂ ≤ 3 * δ₁ :=
    measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le hb (by omega) hdm hmb hU hδ₁
  have hBad₃_le : (stdGaussianMatrix n b).real Bad₃ ≤ δ₁ :=
    (measureReal_preimage_le_of_measurePreserving hmp_head S_chi).trans
      (hC_tail lmin_cl lmax_cl lam hIcc_cl hlam_disj hδ₁)
  let gap := crossBlockGap lam / (lmax - lmin)
  let Good : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | (LinearMap.range Q.toEuclideanLin).directedProjectionGap
        (blockKrylovSubspace A Ω d) < 1 ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ≤ (c_bdn δ / gap) ^ (d - 1) ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω d) 0) ≤ (c_bdn δ / gap) ^ (d - 1)}
  have hcompl_sub : Goodᶜ ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    intro Ω hΩ
    by_contra hnot
    simp only [Set.mem_union, Bad₁, Bad₂, Bad₃, Set.mem_preimage, S_chi, Set.mem_ofPred_eq,
      not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨⟨hwp, hunit, hc_sq⟩, hchi⟩
    apply hΩ
    have htan_det := thm_sb_structural_deterministic hmb hb (by omega) hdm hQ hQp hQQp hA
      hIcc_perp hunit hwp
    have hG_le := clusterPolyGrowth_le_chi_div_relgap hd hb (lmin := lmin) (lmax := lmax)
      (fun _ ↦ rfl) hlam_disj hIcc_cl hspec_out hwp
    have hG_nn := clusterPolyGrowth_nonneg
      (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) lmin lmax lmin_cl lmax_cl
    have hc_le_sqrt : blockConditionFactor U hmb d Ω ≤ max 1 (Real.sqrt (bound_c δ)) := by
      refine le_trans ?_ (le_max_right 1 _)
      by_cases hc0 : 0 ≤ blockConditionFactor U hmb d Ω
      · exact (Real.le_sqrt hc0 (hc_sq.trans' (sq_nonneg _))).mpr hc_sq
      · exact (le_of_not_ge hc0).trans (Real.sqrt_nonneg _)
    have hc_le_pow : blockConditionFactor U hmb d Ω ≤
        (max 1 (Real.sqrt (bound_c δ))) ^ (d - 1) :=
      hc_le_sqrt.trans (le_self_pow₀ (le_max_left 1 _) (by omega))
    have hchi_div : (lmax - lmin) / crossBlockGap lam *
        chiMono lmin_cl lmax_cl
          (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam *
        chiCoef (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam ≤
        C δ₁ / gap := by
      have hmul : (lmax - lmin) / crossBlockGap lam *
          (chiMono lmin_cl lmax_cl
            (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam *
            chiCoef (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i)
              (f_head Ω) lam) ≤
          (lmax - lmin) / crossBlockGap lam * C δ₁ :=
        mul_le_mul_of_nonneg_left hchi (div_nonneg hspan_pos.le hcgap_pos.le)
      have heq : (lmax - lmin) / crossBlockGap lam * C δ₁ = C δ₁ / gap := by
        dsimp only [gap]
        have h1 := hspan_pos.ne'; have h2 := hcgap_pos.ne'
        field_simp
      linarith [show (lmax - lmin) / crossBlockGap lam *
          chiMono lmin_cl lmax_cl
            (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam *
          chiCoef (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam =
        (lmax - lmin) / crossBlockGap lam *
          (chiMono lmin_cl lmax_cl
            (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam *
            chiCoef (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i)
              (f_head Ω) lam) by ring]
    have hbase_nn : 0 ≤ (lmax - lmin) / crossBlockGap lam *
        chiMono lmin_cl lmax_cl
          (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam *
        chiCoef (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i) (f_head Ω) lam :=
      mul_nonneg (mul_nonneg (div_nonneg hspan_pos.le hcgap_pos.le)
        (zero_le_one.trans (one_le_chiMono _ _ _ _ _))) (chiCoef_nonneg _ _ _)
    have hG_le' : clusterPolyGrowth
        (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i)
        lmin lmax lmin_cl lmax_cl ≤ (C δ₁ / gap) ^ (d - 1) :=
      hG_le.trans (pow_le_pow_left₀ hbase_nn hchi_div (d - 1))
    have htan_le : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ≤ (c_bdn δ / gap) ^ (d - 1) := by
      refine htan_det.trans ((mul_le_mul hc_le_pow hG_le' hG_nn (by positivity)).trans_eq ?_)
      rw [← mul_pow]; congr 1
      dsimp only [c_bdn, δ₁]; ring
    let M : Matrix (Fin n) (Fin (d * b)) ℝ :=
      (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm
    have hD : IsUnit (blockDiagProd (f_head Ω)) :=
      (isUnit_blockDiagProd_iff _).mpr fun i ↦ hunit (Fin.castLE hdm.le i)
    have hV : IsUnit (blockVandermonde
        (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i)) :=
      isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) hwp
    have hQM : Qᵀ * M = (blockDiagProd (f_head Ω) *
        blockVandermonde (fun i ↦ (f_head Ω i)⁻¹ * Matrix.diagonal (lam i) * f_head Ω i)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm :=
      transpose_mul_blockKrylovMatrix_submatrix hmb hdm.le hQ hQp hQQp hA Ω
        (fun i ↦ hunit (Fin.castLE hdm.le i))
    have hQM_unit : IsUnit (Qᵀ * M) := by
      rw [hQM, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (hD.mul hV)
    have hrs : d * b + (m - d) * b = n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hdm.le, hmb]
    obtain ⟨hgap_M, hpa_M⟩ :=
      directedProjectionGap_lt_one_and_principalAngles_zero_eq hrs hQ hQp hQQp hQM_unit
    have hcongr := directedProjectionGap_and_principalAngles_congr
      (LinearMap.range Q.toEuclideanLin) _ _
      (range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace (d := d) A Ω)
    rw [hcongr.1] at hgap_M; rw [hcongr.2.1, hcongr.2.2] at hpa_M
    exact ⟨hgap_M, htan_le, hpa_M ▸ htan_le⟩
  have hcompl_le : (stdGaussianMatrix n b).real Goodᶜ ≤ δ := by
    calc (stdGaussianMatrix n b).real Goodᶜ
        ≤ (stdGaussianMatrix n b).real (Bad₁ ∪ Bad₂ ∪ Bad₃) := measureReal_mono hcompl_sub
      _ ≤ (stdGaussianMatrix n b).real (Bad₁ ∪ Bad₂) + (stdGaussianMatrix n b).real Bad₃ :=
          measureReal_union_le _ _
      _ ≤ (stdGaussianMatrix n b).real Bad₁ + (stdGaussianMatrix n b).real Bad₂ +
            (stdGaussianMatrix n b).real Bad₃ := by
          linarith [measureReal_union_le (μ := stdGaussianMatrix n b) Bad₁ Bad₂]
      _ ≤ 0 + 3 * δ₁ + δ₁ := by linarith
      _ = δ := by dsimp only [δ₁]; ring
  have huniv : (1 : ℝ) ≤ (stdGaussianMatrix n b).real Good +
      (stdGaussianMatrix n b).real Goodᶜ := by
    have h1 : (stdGaussianMatrix n b).real Set.univ = 1 := by simp [Measure.real]
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  change 1 - δ ≤ (stdGaussianMatrix n b).real Good
  linarith only [hcompl_le, huniv]

end CorollaryConjSB

/-! ### 4. Applications (`\label{cor:eig}` and `\label{cor:lr}`) -/

section Applications

private lemma directedProjectionGap_mono_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U V₁ V₂ : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hV : V₁ ≤ V₂) :
    U.directedProjectionGap V₂ ≤ U.directedProjectionGap V₁ := by
  rw [Submodule.directedProjectionGap_le_iff U V₂ (U.directedProjectionGap_nonneg V₁)]
  intro u hu
  have h1 := (Submodule.directedProjectionGap_le_iff U V₁
    (U.directedProjectionGap_nonneg V₁)).1 le_rfl u hu
  have h2 : ‖V₂ᗮ.starProjection u‖ ≤ ‖V₁ᗮ.starProjection u‖ := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_minimal, Submodule.starProjection_minimal]
    exact le_ciInf fun x ↦
      ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨(x : E), hV x.2⟩ : V₂)
  exact h2.trans h1

/-- **Eigenvalue computation application (`\label{cor:eig}`, `arXiv_new.tex:1120--1130`)**:
assuming `ClusterRobustnessChiConjectureAt b d` (`1 ≤ b`, `2 ≤ d < m`, `d ≤ ℓ`, `m * b = n`),
there exists `c_bdn : ℝ → ℝ` depending only on `(b, d, m, n)` and the conjecture schedule such
that when `Q` spans the top `d * b` eigenvectors (`lam i r ∈ [lam_bd, lmax]`,
`lam_perp j r ∈ [lmin, lam_bd1]`, `lam_bd1 < lam_bd`) and
`gap = crossBlockGap lam / (lmax - lmin) > 0`, for every `0 < δ`, with
`stdGaussianMatrix n b`-probability at least `1 - δ`,
`(LinearMap.range Q.toEuclideanLin).directedProjectionGap (blockKrylovSubspace A Ω ℓ) < 1` and
`tan ∠_0(\mathrm{range}(Q), \mathcal{K}_ℓ(A, \Omega)) ≤
  ((c_bdn δ / gap) ^ (d - 1)) / chebReal (ℓ - d) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin))`. -/
theorem cor_eig_of_chiConjecture {m b n d ℓ : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hd : 2 ≤ d) (hdm : d < m) (hdℓ : d ≤ ℓ) (hconj : ClusterRobustnessChiConjectureAt b d) :
    ∃ c_bdn : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 1 ≤ c_bdn δ) ∧
      ∀ {Q : Matrix (Fin n) (Fin (d * b)) ℝ}
        {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
        (_hQ : Qᵀ * Q = 1) (_hQp : Q_perpᵀ * Q_perp = 1) (_hQQp : Qᵀ * Q_perp = 0)
        {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
        {A : Matrix (Fin n) (Fin n) ℝ}
        (_hA : A = Matrix.fromCols Q Q_perp *
          Matrix.fromBlocks
            (Matrix.diagonal fun p ↦
              lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
            (Matrix.diagonal fun p ↦
              lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
          (Matrix.fromCols Q Q_perp)ᵀ)
        {lmin lam_bd1 lam_bd lmax : ℝ}
        (_hIcc_top : ∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lam_bd lmax)
        (_hIcc_bot : ∀ (j : Fin (m - d)) (r : Fin b), lam_perp j r ∈ Set.Icc lmin lam_bd1)
        (_hsep : lam_bd1 < lam_bd)
        (_hgap_pos : 0 < crossBlockGap lam / (lmax - lmin))
        {δ : ℝ} (_hδ : 0 < δ),
        1 - δ ≤ (stdGaussianMatrix n b).real
          {Ω : Matrix (Fin n) (Fin b) ℝ |
            (LinearMap.range Q.toEuclideanLin).directedProjectionGap
              (blockKrylovSubspace A Ω ℓ) < 1 ∧
            Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
              (blockKrylovSubspace A Ω ℓ) 0) ≤
              ((c_bdn δ / (crossBlockGap lam / (lmax - lmin))) ^ (d - 1)) /
                chebReal (ℓ - d) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin))} := by
  obtain ⟨c_bdn, hc1, hcsb⟩ := conj_sb_of_chiConjecture hmb hb hd hdm hconj
  refine ⟨c_bdn, hc1, ?_⟩
  intro Q Q_perp hQ hQp hQQp lam lam_perp A hA lmin lam_bd1 lam_bd lmax
    hIcc_top hIcc_bot hsep hgap_pos δ hδ
  have hlmin_le_bd : lmin ≤ lam_bd := by
    have hj := hIcc_bot ⟨0, by omega⟩ ⟨0, hb⟩
    linarith [hj.1, hj.2, hsep]
  have hbd_le_lmax : lam_bd ≤ lmax :=
    (hIcc_top ⟨0, by omega⟩ ⟨0, hb⟩).1.trans (hIcc_top ⟨0, by omega⟩ ⟨0, hb⟩).2
  have hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
      lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lam_bd lmax := fun j r ↦
    ⟨⟨(hIcc_bot j r).1, ((hIcc_bot j r).2.trans hsep.le).trans hbd_le_lmax⟩,
      fun hmem ↦ by linarith [(hIcc_bot j r).2, hmem.1, hsep]⟩
  have hprob := hcsb hQ hQp hQQp hA hIcc_top hIcc_perp ⟨hlmin_le_bd, le_rfl⟩ hgap_pos hδ
  have hrs : d * b + (m - d) * b = n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hdm.le, hmb]
  have hspan_pos : 0 < lmax - lmin := by linarith [hlmin_le_bd, hbd_le_lmax, hsep,
    (hIcc_bot ⟨0, by omega⟩ ⟨0, hb⟩).1, (hIcc_bot ⟨0, by omega⟩ ⟨0, hb⟩).2]
  have hx_ge : 1 ≤ 1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin) := by
    have : 0 ≤ 2 * (lam_bd - lam_bd1) / (lmax - lmin) := div_nonneg (by linarith) hspan_pos.le
    linarith
  have hcheb_pos : 0 < chebReal (ℓ - d) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin)) :=
    zero_lt_one.trans_le (one_le_chebReal (ℓ - d) hx_ge)
  refine hprob.trans (measureReal_mono fun Ω hΩ ↦ ⟨?_, ?_⟩)
  · exact (directedProjectionGap_mono_right _ _ _ (blockKrylovSubspace_mono A Ω hdℓ)).trans_lt hΩ.1
  · have hdecay := tan_principalAngles_zero_blockKrylovSubspace_le_cheb hrs hQ hQp hQQp hA
      (by omega : 1 ≤ d) hdℓ
      (fun p ↦ hIcc_top (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ hIcc_bot (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      hsep hΩ.1
    exact hdecay.trans (div_le_div_of_nonneg_right hΩ.2.2 hcheb_pos.le)

/-- **Unconditional single-cluster (`d = 1`) Chebyshev convergence (`arXiv_new.tex:1132`)**:
when `d = 1` (`1 < m`, `1 ≤ ℓ`, `m * b = n`), no conjecture is needed (`G_1 ≤ 1` identically by
`clusterPolyGrowth_le_of_finOne`), so with `stdGaussianMatrix n b`-probability at least `1 - 4 * δ`,
`(LinearMap.range Q.toEuclideanLin).directedProjectionGap (blockKrylovSubspace A Ω ℓ) < 1` and
`tan ∠_0(\mathrm{range}(Q), \mathcal{K}_ℓ(A, \Omega)) ≤
  √bound / chebReal (ℓ - 1) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin))`. -/
theorem cor_eig_d_eq_one_unconditional {m b n ℓ : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hm : 1 < m) (hℓ : 1 ≤ ℓ)
    {Q : Matrix (Fin n) (Fin (1 * b)) ℝ}
    {Q_perp : Matrix (Fin n) (Fin ((m - 1) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin 1 → Fin b → ℝ} {lam_perp : Fin (m - 1) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦
          lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    {lmin lam_bd1 lam_bd lmax : ℝ}
    (hIcc_top : ∀ (i : Fin 1) (r : Fin b), lam i r ∈ Set.Icc lam_bd lmax)
    (hIcc_bot : ∀ (j : Fin (m - 1)) (r : Fin b), lam_perp j r ∈ Set.Icc lmin lam_bd1)
    (hsep : lam_bd1 < lam_bd)
    {δ : ℝ} (hδ : 0 < δ) :
    let bound : ℝ := ((1 : ℝ) * n - b * 1 ^ 2) ^ 3 / δ ^ 4 *
      (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - 1) / δ))) ^ 4
    1 - 4 * δ ≤ (stdGaussianMatrix n b).real
      {Ω : Matrix (Fin n) (Fin b) ℝ |
        (LinearMap.range Q.toEuclideanLin).directedProjectionGap
          (blockKrylovSubspace A Ω ℓ) < 1 ∧
        Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
          (blockKrylovSubspace A Ω ℓ) 0) ≤
          Real.sqrt bound /
            chebReal (ℓ - 1) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin))} := by
  let U := eigenBasisOfBlockPartition hmb hm.le Q Q_perp
  have hU : Uᵀ * U = 1 := transpose_mul_eigenBasisOfBlockPartition hmb hm.le hQ hQp hQQp
  have hbd_le_lmax : lam_bd ≤ lmax := (hIcc_top 0 ⟨0, hb⟩).1.trans (hIcc_top 0 ⟨0, hb⟩).2
  have hlmin_le_bd : lmin ≤ lam_bd := by
    have hj := hIcc_bot ⟨0, by omega⟩ ⟨0, hb⟩; linarith [hj.1, hj.2, hsep]
  have hIcc_perp : ∀ (j : Fin (m - 1)) (r : Fin b),
      lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lam_bd lmax := fun j r ↦
    ⟨⟨(hIcc_bot j r).1, ((hIcc_bot j r).2.trans hsep.le).trans hbd_le_lmax⟩,
      fun hmem ↦ by linarith [(hIcc_bot j r).2, hmem.1, hsep]⟩
  let bound : ℝ := ((1 : ℝ) * n - b * 1 ^ 2) ^ 3 / δ ^ 4 *
    (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - 1) / δ))) ^ 4
  have htail :=
    measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le hb le_rfl hm hmb hU hδ
  simp only [Nat.cast_one] at htail
  have hrs : 1 * b + (m - 1) * b = n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hm.le, hmb]
  have hspan_pos : 0 < lmax - lmin := by
    have hj := hIcc_bot ⟨0, by omega⟩ ⟨0, hb⟩
    linarith [hj.1, hj.2, hsep, hbd_le_lmax]
  have hx_ge : 1 ≤ 1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin) := by
    have : 0 ≤ 2 * (lam_bd - lam_bd1) / (lmax - lmin) := div_nonneg (by linarith) hspan_pos.le
    linarith
  have hcheb_pos : 0 < chebReal (ℓ - 1) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin)) :=
    zero_lt_one.trans_le (one_le_chebReal (ℓ - 1) hx_ge)
  let Good : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | (LinearMap.range Q.toEuclideanLin).directedProjectionGap
        (blockKrylovSubspace A Ω ℓ) < 1 ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω ℓ) 0) ≤
      Real.sqrt bound / chebReal (ℓ - 1) (1 + 2 * (lam_bd - lam_bd1) / (lmax - lmin))}
  have hcompl_sub : Goodᶜ ⊆ {Ω | ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
      bound < blockConditionFactor U hmb 1 Ω ^ 2} := by
    intro Ω hΩ
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨hunit, hc_sq⟩
    apply hΩ
    have hwp : IsAllCycleChainWellPosed
        (fun i : Fin 1 ↦ (blockSlice U hmb Ω (Fin.castLE hm.le i))⁻¹ * Matrix.diagonal (lam i) *
          blockSlice U hmb Ω (Fin.castLE hm.le i))
        (fun i : Fin 1 ↦ blockSlice U hmb Ω (Fin.castLE hm.le i)) lam := by
      rw [isAllCycleChainWellPosed_iff]; intro k; rw [isChainWellPosed_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [Function.comp_apply, Subsingleton.elim (cycleToFront k i) 0]
        exact hunit (Fin.castLE hm.le 0)
      · rw [Subsingleton.elim i ⟨1 - 1, by decide⟩, chainSolventFactor_last (le_refl 1)]
        exact isUnit_one
    have hdet := thm_sb_structural_deterministic hmb hb le_rfl hm hQ hQp hQQp hA hIcc_perp
      hunit hwp
    have hG1 := clusterPolyGrowth_le_of_finOne rfl
      (fun i : Fin 1 ↦ (blockSlice U hmb Ω (Fin.castLE hm.le i))⁻¹ * Matrix.diagonal (lam i) *
        blockSlice U hmb Ω (Fin.castLE hm.le i)) lmin lmax lam_bd lmax
    have hc_le : blockConditionFactor U hmb 1 Ω ≤ Real.sqrt bound := by
      by_cases hc0 : 0 ≤ blockConditionFactor U hmb 1 Ω
      · exact (Real.le_sqrt hc0 (hc_sq.trans' (sq_nonneg _))).mpr hc_sq
      · exact (le_of_not_ge hc0).trans (Real.sqrt_nonneg _)
    have hG_nn := clusterPolyGrowth_nonneg
      (fun i : Fin 1 ↦ (blockSlice U hmb Ω (Fin.castLE hm.le i))⁻¹ * Matrix.diagonal (lam i) *
        blockSlice U hmb Ω (Fin.castLE hm.le i)) lmin lmax lam_bd lmax
    have htan1 : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω 1)) ≤ Real.sqrt bound :=
      hdet.trans ((mul_le_mul hc_le hG1 hG_nn (Real.sqrt_nonneg _)).trans_eq (mul_one _))
    let M : Matrix (Fin n) (Fin (1 * b)) ℝ :=
      (blockKrylovMatrix A Ω 1).submatrix id finProdFinEquiv.symm
    have hD : IsUnit (blockDiagProd fun i : Fin 1 ↦ blockSlice U hmb Ω (Fin.castLE hm.le i)) :=
      (isUnit_blockDiagProd_iff _).mpr fun i ↦ hunit (Fin.castLE hm.le i)
    have hV : IsUnit (blockVandermonde fun i : Fin 1 ↦
        (blockSlice U hmb Ω (Fin.castLE hm.le i))⁻¹ * Matrix.diagonal (lam i) *
          blockSlice U hmb Ω (Fin.castLE hm.le i)) :=
      isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) hwp
    have hQM := transpose_mul_blockKrylovMatrix_submatrix hmb hm.le hQ hQp hQQp hA Ω
      (fun i ↦ hunit (Fin.castLE hm.le i))
    have hQM_unit : IsUnit (Qᵀ * M) := by
      rw [hQM, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (hD.mul hV)
    obtain ⟨hgap_M, hpa_M⟩ :=
      directedProjectionGap_lt_one_and_principalAngles_zero_eq hrs hQ hQp hQQp hQM_unit
    have hcongr := directedProjectionGap_and_principalAngles_congr
      (LinearMap.range Q.toEuclideanLin) _ _
      (range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace (d := 1) A Ω)
    rw [hcongr.1] at hgap_M; rw [hcongr.2.1, hcongr.2.2] at hpa_M
    have hgap_ℓ : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
        (blockKrylovSubspace A Ω ℓ) < 1 :=
      (directedProjectionGap_mono_right _ _ _ (blockKrylovSubspace_mono A Ω hℓ)).trans_lt hgap_M
    have hdecay := tan_principalAngles_zero_blockKrylovSubspace_le_cheb hrs hQ hQp hQQp hA
      le_rfl hℓ
      (fun p ↦ hIcc_top (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ hIcc_bot (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      hsep hgap_M
    exact ⟨hgap_ℓ, hdecay.trans (div_le_div_of_nonneg_right (hpa_M ▸ htan1) hcheb_pos.le)⟩
  have hcompl_le : (stdGaussianMatrix n b).real Goodᶜ ≤ 4 * δ :=
    (measureReal_mono hcompl_sub).trans (htail.trans (by linarith only [hδ]))
  have huniv : (1 : ℝ) ≤ (stdGaussianMatrix n b).real Good +
      (stdGaussianMatrix n b).real Goodᶜ := by
    have h1 : (stdGaussianMatrix n b).real Set.univ = 1 := by simp [Measure.real]
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  change 1 - 4 * δ ≤ (stdGaussianMatrix n b).real Good
  linarith only [hcompl_le, huniv]

/-- **Low-rank approximation and Ritz value accuracy application (`\label{cor:lr}`,
`arXiv_new.tex:1134--1152`)**: assuming `ClusterRobustnessChiConjectureAt b d` (`1 ≤ b`,
`2 ≤ d < m`, `d + 1 ≤ ℓ`, `m * b = n`), there exists `c_bdn : ℝ → ℝ` depending only on
`(b, d, m, n)` and the conjecture schedule such that for any `A_hat : Matrix (Fin N) (Fin n) ℝ`
whose Gram matrix `A = A_hatᵀ * A_hat` splits into top-`(d * b)` singular vectors `Q` and
complement `Q_perp` with positive relative cluster gap
`gap = crossBlockGap lam / (lmax - lmin) > 0`, whenever `0 < ε ≤ 1`, `0 < δ`, and
`ℓ - d - 1 ≥ (30 / √ε) * (log (1 / ε) + log (1 + (c_bdn δ / gap) ^ (d - 1)) + 1)`,
with `stdGaussianMatrix n b`-probability at least `1 - δ`, the top `d * b` Ritz vectors `V`
extracted from `K_ℓ(A_hatᵀ * A_hat, Ω)` simultaneously achieve `(1 + ε)` spectral-norm low-rank
approximation, `(1 + ε)` Frobenius-norm low-rank approximation, and `ε * σ_{d*b}^2` Ritz-value
accuracy. -/
theorem cor_lr_of_chiConjecture {N m b n d ℓ : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hd : 2 ≤ d) (hdm : d < m) (hdℓ : d + 1 ≤ ℓ) (hconj : ClusterRobustnessChiConjectureAt b d) :
    ∃ c_bdn : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 1 ≤ c_bdn δ) ∧
      ∀ (A_hat : Matrix (Fin N) (Fin n) ℝ)
        {Q : Matrix (Fin n) (Fin (d * b)) ℝ}
        {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
        (_hQ : Qᵀ * Q = 1) (_hQp : Q_perpᵀ * Q_perp = 1) (_hQQp : Qᵀ * Q_perp = 0)
        (_hAQ : (A_hatᵀ * A_hat) * Q =
          Q * Matrix.diagonal
            (fun i : Fin (d * b) ↦ (A_hat.toEuclideanLin.singularValues i.1) ^ 2))
        {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
        (_hA : A_hatᵀ * A_hat = Matrix.fromCols Q Q_perp *
          Matrix.fromBlocks
            (Matrix.diagonal fun p ↦
              lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
            (Matrix.diagonal fun p ↦
              lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
          (Matrix.fromCols Q Q_perp)ᵀ)
        {lmin lmax lmin_cl lmax_cl : ℝ}
        (_hIcc_cl : ∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl)
        (_hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
          lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)
        (_hspec_out : lmin ≤ lmin_cl ∧ lmax_cl ≤ lmax)
        (_hgap_pos : 0 < crossBlockGap lam / (lmax - lmin))
        {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (_hδ : 0 < δ)
        (_hℓ : 30 / Real.sqrt ε * (Real.log (1 / ε) +
          Real.log (1 + (c_bdn δ / (crossBlockGap lam / (lmax - lmin))) ^ (d - 1)) + 1) ≤
          ((ℓ - d - 1 : ℕ) : ℝ)),
        1 - δ ≤ (stdGaussianMatrix n b).real
          {Ω : Matrix (Fin n) (Fin b) ℝ |
            ∃ (hkp : d * b ≤
                Module.finrank ℝ (blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ))
              (Z : Matrix (Fin n)
                (Fin (Module.finrank ℝ (blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ))) ℝ),
              Zᵀ * Z = 1 ∧
              LinearMap.range Z.toEuclideanLin = blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ ∧
              let V := topRitzVectors (A_hatᵀ * A_hat)
                (isHermitian_transpose_mul_self A_hat) Z hkp
              Matrix.l2OpNorm (A_hat - A_hat * V * Vᵀ) ≤
                (1 + ε) * Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD (d * b)) ∧
              ‖A_hat - A_hat * V * Vᵀ‖ ≤
                (1 + ε) * ‖A_hat - A_hat.truncatedSVD (d * b)‖ ∧
              (∀ i : Fin (d * b),
                |‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 -
                  (A_hat.toEuclideanLin.singularValues i.1) ^ 2| ≤
                  ε * (A_hat.toEuclideanLin.singularValues (d * b)) ^ 2)} := by
  obtain ⟨c_bdn, hc1, hcsb⟩ := conj_sb_of_chiConjecture hmb hb hd hdm hconj
  refine ⟨c_bdn, hc1, ?_⟩
  intro A_hat Q Q_perp hQ hQp hQQp hAQ lam lam_perp hA lmin lmax lmin_cl lmax_cl
    hIcc_cl hIcc_perp hspec_out hgap_pos ε δ hε0 hε1 hδ hℓ
  have hprob := hcsb hQ hQp hQQp hA hIcc_cl hIcc_perp hspec_out hgap_pos hδ
  have hkn : d * b ≤ n := by rw [← hmb]; exact Nat.mul_le_mul_right b hdm.le
  have hγ : 0 ≤ (c_bdn δ / (crossBlockGap lam / (lmax - lmin))) ^ (d - 1) :=
    pow_nonneg (div_nonneg (zero_le_one.trans (hc1 δ hδ)) hgap_pos.le) _
  refine hprob.trans (measureReal_mono fun Ω hΩ ↦ ?_)
  have hkp : d * b ≤ Module.finrank ℝ (blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ) :=
    le_finrank_blockKrylovSubspace_of_directedProjectionGap_lt_one hQ (by omega) hΩ.1
  obtain ⟨Z, hZ, hZ_range⟩ := exists_orthonormalBasis_blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ
  refine ⟨hkp, Z, hZ, hZ_range, ?_⟩
  exact meyer_lowRank_and_ritz_of_tan_le (by omega) hdℓ hkn hkp A_hat Ω Q hQ hAQ Z hZ hZ_range
    hΩ.1 hγ hΩ.2.2 hε0 hε1 hℓ

end Applications

/-! ### 5. Explicit Non-Diagonal `Fin 3` Non-Vacuity Witness for Low-Rank Krylov Approximation -/

section NonVacuityWitness

private noncomputable def witnessU3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3 / 5, 4 / 5, 0], ![4 / 5, -3 / 5, 0], ![0, 0, 1]]

private noncomputable def witnessAhat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  witnessU3 * Matrix.diagonal ![3, 1, 0] * witnessU3ᵀ

/-- Explicit non-diagonal `3 × 3` rational witness instantiating `meyer_lowRank_and_ritz_of_tan_le`
at `N = 3, n = 3, k = 1, b = 1, d = 1, ℓ = 32, p = 1, γ = 0, ε = 1`, with strictly positive best
rank-1 truncation error `Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD 1) = 1`. -/
theorem meyer_lowRank_and_ritz_finThree_witness :
    ∃ (A_hat : Matrix (Fin 3) (Fin 3) ℝ) (Ω Q Z : Matrix (Fin 3) (Fin 1) ℝ),
      A_hat ≠ Matrix.diagonal (Matrix.diag A_hat) ∧
      Qᵀ * Q = 1 ∧ Zᵀ * Z = 1 ∧
      (A_hatᵀ * A_hat) * Q =
        Q * Matrix.diagonal (fun i : Fin 1 ↦ (A_hat.toEuclideanLin.singularValues i.1) ^ 2) ∧
      LinearMap.range Z.toEuclideanLin = blockKrylovSubspace (A_hatᵀ * A_hat) Ω 32 ∧
      (LinearMap.range Q.toEuclideanLin).directedProjectionGap
        (blockKrylovSubspace (A_hatᵀ * A_hat) Ω 1) < 1 ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace (A_hatᵀ * A_hat) Ω 1) 0) ≤ 0 ∧
      0 < Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD 1) ∧
      let V := topRitzVectors (A_hatᵀ * A_hat) (isHermitian_transpose_mul_self A_hat) Z (le_refl 1)
      Matrix.l2OpNorm (A_hat - A_hat * V * Vᵀ) ≤
        2 * Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD 1) ∧
      ‖A_hat - A_hat * V * Vᵀ‖ ≤ 2 * ‖A_hat - A_hat.truncatedSVD 1‖ ∧
      (∀ i : Fin 1,
        |‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 -
          (A_hat.toEuclideanLin.singularValues i.1) ^ 2| ≤
          (A_hat.toEuclideanLin.singularValues 1) ^ 2) := by
  let U := witnessU3
  let A_hat := witnessAhat3
  let Q : Matrix (Fin 3) (Fin 1) ℝ := subCols U (segEmb 0 1 (by decide))
  have hUtU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, witnessU3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hUsym : Uᵀ = U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, witnessU3]
  have hUUt : U * Uᵀ = 1 := by simpa only [hUsym] using hUtU
  have hQ : Qᵀ * Q = 1 := subCols_transpose_mul_self hUtU _
  have hAhat_symm : A_hatᵀ = A_hat := by
    simp [A_hat, witnessAhat3, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hGram : A_hatᵀ * A_hat = U * Matrix.diagonal ![9, 1, 0] * Uᵀ := by
    rw [hAhat_symm]
    calc A_hat * A_hat
        = U * (Matrix.diagonal ![3, 1, 0] * (Uᵀ * U) * Matrix.diagonal ![3, 1, 0]) * Uᵀ := by
          dsimp only [A_hat, witnessAhat3, U]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ![9, 1, 0] * Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          exact congrArg (fun d ↦ U * Matrix.diagonal d * Uᵀ)
            (by funext i; fin_cases i <;> norm_num)
  have hUtAU : Uᵀ * (A_hatᵀ * A_hat) * U = Matrix.diagonal ![9, 1, 0] := by
    rw [hGram]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
      Matrix.mul_one]
  have heig : (Matrix.isHermitian_conjTranspose_mul_self A_hat).eigenvalues₀ = ![9, 1, 0] := by
    let hM := Matrix.isHermitian_conjTranspose_mul_self A_hat
    let bU : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).map
        { toLinearEquiv := LinearEquiv.ofLinearMap U.toEuclideanLin Uᵀ.toEuclideanLin
            (by ext x i; rw [LinearMap.comp_apply, ← toEuclideanLin_mul_apply U Uᵀ, hUUt,
                  toEuclideanLin_one_apply]; rfl)
            (by ext x i; rw [LinearMap.comp_apply, ← toEuclideanLin_mul_apply Uᵀ U, hUtU,
                  toEuclideanLin_one_apply]; rfl)
          norm_map' := isometry_toEuclideanLin hUtU }
    have hbU_apply (i : Fin 3) :
        (A_hatᵀ * A_hat).toEuclideanLin (bU i) = (![9, 1, 0] i : ℝ) • bU i := by
      have hb : bU i = U.toEuclideanLin (EuclideanSpace.single i 1) := by
        rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]; rfl
      rw [hb, ← toEuclideanLin_mul_apply, hGram,
        Matrix.mul_assoc (U * Matrix.diagonal ![9, 1, 0]) Uᵀ U, hUtU, Matrix.mul_one,
        toEuclideanLin_mul_apply, ← map_smul]
      congr 1; ext j
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single, mul_comm]
    let e3 := finCongr (Fintype.card_fin 3).symm
    have h0 := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace
      (bU.reindex e3)
      (fun i j hij ↦ (show ∀ a b : Fin 3, a ≤ b → (![9, 1, 0] b : ℝ) ≤ ![9, 1, 0] a by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        (e3.symm i) (e3.symm j) (Fin.le_def.mpr hij))
      (fun i ↦ by
        simpa [OrthonormalBasis.reindex_apply, Matrix.conjTranspose_eq_transpose_of_trivial]
          using hbU_apply (e3.symm i))
    funext i
    change ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace) i = _
    rw [h0]; exact congrArg (![9, 1, 0]) (Fin.ext rfl)
  have hsv0 : (A_hat.toEuclideanLin.singularValues 0) ^ 2 = 9 :=
    (singularValues_sq_eq_eigenvalues₀ A_hat 0).trans (by rw [heig]; rfl)
  have hsv1 : (A_hat.toEuclideanLin.singularValues 1) ^ 2 = 1 :=
    (singularValues_sq_eq_eigenvalues₀ A_hat 1).trans (by rw [heig]; rfl)
  have hAQ : (A_hatᵀ * A_hat) * Q =
      Q * Matrix.diagonal (fun i : Fin 1 ↦ (A_hat.toEuclideanLin.singularValues i.1) ^ 2) := by
    have h := mul_subCols_of_diagonal hUUt hUtAU (segEmb 0 1 (by decide))
    refine h.trans (congrArg (Q * Matrix.diagonal ·) (funext fun i ↦ ?_))
    fin_cases i; dsimp
    rw [show segEmb 0 1 (by decide) 0 = (0 : Fin 3) from Fin.ext (by simp [segEmb_apply])]
    exact hsv0.symm
  have hAQ9 : (A_hatᵀ * A_hat) * Q = (9 : ℝ) • Q := by
    rw [hAQ]; ext s j; fin_cases j; simp [Matrix.mul_apply, hsv0, mul_comm]
  have hpow (t : ℕ) : (A_hatᵀ * A_hat) ^ t * Q = (9 ^ t : ℝ) • Q := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hAQ9, smul_smul, ← pow_succ]
  have hK_eq (m : ℕ) (hm : 1 ≤ m) :
      blockKrylovSubspace (A_hatᵀ * A_hat) Q m = LinearMap.range Q.toEuclideanLin := by
    rw [blockKrylovSubspace_eq_iSup_range]
    refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le ⟨0, hm⟩ (by simp))
    rintro _ ⟨x, rfl⟩
    refine ⟨(9 ^ j.1 : ℝ) • x, ?_⟩
    ext s
    simp [hpow, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hnot_diag : A_hat ≠ Matrix.diagonal (Matrix.diag A_hat) := fun hdiag ↦ by
    have h01 := congr_fun (congr_fun hdiag 0) 1
    simp only [A_hat, witnessAhat3, witnessU3, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  have hgap0 : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace (A_hatᵀ * A_hat) Q 1) = 0 := by
    rw [hK_eq 1 le_rfl]; exact (Submodule.directedProjectionGap_eq_zero_iff _ _).mpr le_rfl
  have hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace (A_hatᵀ * A_hat) Q 1) < 1 := hgap0.trans_lt zero_lt_one
  have htan : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace (A_hatᵀ * A_hat) Q 1) 0) ≤ 0 := by
    rw [Submodule.principalAngles_apply, Submodule.principalSines_zero, hgap0, Real.arcsin_zero,
      Real.tan_zero]
  have htrunc_pos : 0 < Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD 1) := by
    rw [Matrix.l2OpNorm_def]; open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_sub_truncatedSVD]
    nlinarith only [hsv1, A_hat.toEuclideanLin.singularValues_nonneg 1]
  have hmeyer := meyer_lowRank_and_ritz_of_tan_le (by decide : 1 ≤ 1) (by decide : 1 + 1 ≤ 32)
    (by decide : 1 ≤ 3) (le_refl 1) A_hat Q Q hQ hAQ Q hQ (hK_eq 32 (by decide)).symm hgap le_rfl
    htan zero_lt_one le_rfl (by simp)
  refine ⟨A_hat, Q, Q, Q, hnot_diag, hQ, hQ, hAQ, (hK_eq 32 (by decide)).symm, hgap, htan,
    htrunc_pos, ?_⟩
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num, one_mul] using hmeyer

end NonVacuityWitness

end Papers.arxiv_2507_10144
