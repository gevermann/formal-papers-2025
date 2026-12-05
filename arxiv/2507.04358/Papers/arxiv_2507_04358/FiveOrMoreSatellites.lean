module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2507_04358.MultiSatelliteReduction

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Satellite GPS Localization (`n ≥ 5, r = 3`): Spectral KKT and Secular Analysis

This module formalizes the three-dimensional spectral KKT and secular equation analysis in
Section 4 (lines 659–726) of A. Y. Alfakih, *"A Note on Global Positioning System (GPS) and
Euclidean Distance Matrices"* (`arXiv:2507.04358v1`), under standard Lean axioms.

Specializing the multi-satellite Gale-reduced QCQP
(`Papers.«arxiv-2507.04358».MultiSatelliteReduction`) to three-dimensional localization `r = 3`, we
construct an ordered orthogonal spectral basis `(S', ν)` of `Pᵀ P`, establish eigenvalue reciprocity
with `B†`, characterize second-order positive definiteness `(Pᵀ P - λ I).PosDef ↔ λ < ν_3`, and
prove first-order KKT stationarity together with a completion-of-squares global optimality identity.
Substituting the KKT primal solution into the quadratic constraint yields the rational secular
function `f(λ)`, for which we prove strict monotonicity on `(-∞, ν_3)`, existence and uniqueness of
the root under `w_3 ≠ 0`, the sharp sign trichotomy governed by `κ_n(d^m)`, unique global optimality
of `y*` for the EDM-constrained GPS problem, an explicit five-satellite counterexample clarifying
the `κ_n(d^m) = 0` case, and a joint non-vacuity witness inhabiting both non-zero branches.

## Main declarations

- `Papers.«arxiv-2507.04358».exists_isGramSpectralBasis3`,
  `Papers.«arxiv-2507.04358».pinv_gramMatrix_mulVec_eigenvector`,
  `Papers.«arxiv-2507.04358».dotProduct_pinv_eigenvector`,
  `Papers.«arxiv-2507.04358».dotProduct_pinv_gramMatrix_le`,
  `Papers.«arxiv-2507.04358».posDef_transpose_mul_sub_smul_iff`,
  `Papers.«arxiv-2507.04358».kkt_stationarity_iff`,
  `Papers.«arxiv-2507.04358».qcqpObjective5_sub_kkt_eq`: ordered spectral basis of `Pᵀ P`,
  eigenvalue reciprocity with `B†`, KKT stationarity, and completion-of-squares identity.
- `Papers.«arxiv-2507.04358».constraint_kkt_eq_secularFMatrix`,
  `Papers.«arxiv-2507.04358».secularFMatrix_eq_secularF`,
  `Papers.«arxiv-2507.04358».sum_secularW_div_sq_eq_pinv_quad`,
  `Papers.«arxiv-2507.04358».secularF_zero`,
  `Papers.«arxiv-2507.04358».strictMonoOn_secularF`,
  `Papers.«arxiv-2507.04358».existsUnique_root_secularF`,
  `Papers.«arxiv-2507.04358».optimalY5_zero_eq_self_iff_gale`,
  `Papers.«arxiv-2507.04358».secularF_root_trichotomy_zero`,
  `Papers.«arxiv-2507.04358».secularF_root_trichotomy_pos`,
  `Papers.«arxiv-2507.04358».secularF_root_trichotomy_neg`,
  `Papers.«arxiv-2507.04358».isOptimalGPS_optimalY5_of_secularF_eq_zero`: secular function theory,
  sharp root trichotomy, and unique global GPS optimality.
- `Papers.«arxiv-2507.04358».exists_counterexample_kappa_zero_not_selfConsistent`,
  `Papers.«arxiv-2507.04358».exists_nondegenerate_five_satellite_config`: explicit five-satellite
  counterexample for `κ_5(d^m) = 0` without Gale orthogonality (with strictly positive pseudoranges
  and `w_3 ≠ 0`) and joint intended-domain non-vacuity witness for the positive and negative `κ_5`
  branches.

## Source correspondence

Corresponds to Section 4 (lines 659–726) of `gps.tex`
(`arXiv:2507.04358v1`):
- Lines 659–686 (`\label{newx}`, `\label{news}`, KKT conditions and eigenvalue reciprocity):
  `exists_isGramSpectralBasis3`, `pinv_gramMatrix_mulVec_eigenvector`,
  `dotProduct_pinv_eigenvector`, `dotProduct_pinv_gramMatrix_le`,
  `posDef_transpose_mul_sub_smul_iff`, `kkt_stationarity_iff`, `qcqpObjective5_sub_kkt_eq`.
- Lines 687–726 (secular function `f(λ)`, root trichotomy, and unique optimal `y*`):
  `constraint_kkt_eq_secularFMatrix`, `secularFMatrix_eq_secularF`,
  `sum_secularW_div_sq_eq_pinv_quad`, `secularF_zero`, `strictMonoOn_secularF`,
  `existsUnique_root_secularF`, `optimalY5_zero_eq_self_iff_gale`,
  `secularF_root_trichotomy_zero`, `secularF_root_trichotomy_pos`,
  `secularF_root_trichotomy_neg`, `isOptimalGPS_optimalY5_of_secularF_eq_zero`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

private lemma conjTranspose_real5 {α β : Type*} (A : Matrix α β ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp

private lemma norm_sq_eq_dotProduct5 {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

private lemma nonsing_inv_mul_of_isUnit5 {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℝ} (hG : IsUnit G) : G⁻¹ * G = 1 :=
  Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG)

private lemma mul_nonsing_inv_of_isUnit5 {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℝ} (hG : IsUnit G) : G * G⁻¹ = 1 :=
  Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG)

/-! ### Section 4.3: Spectral decomposition of `Pᵀ P`, KKT conditions, and global optimality -/

/-- Any origin-centered affinely spanning three-dimensional configuration
`p : Fin n → EuclideanSpace ℝ (Fin 3)` admits an ordered orthogonal spectral decomposition
`(S', ν)` of `(configMatrix p)ᵀ * configMatrix p` satisfying `IsGramSpectralBasis3`. -/
theorem exists_isGramSpectralBasis3 {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) :
    ∃ (S' : Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → ℝ),
      IsGramSpectralBasis3 (configMatrix p) S' ν := by
  let P := configMatrix p
  let A := Pᵀ * P
  have hPD : A.PosDef := posDef_transpose_mul_configMatrix hp
  obtain ⟨O, ν, hOTO, hOOT, hA_eq, hanti⟩ := exists_ordered_spectral_decomp hPD.isHermitian
  have hν_pos : ∀ i : Fin 3, 0 < ν i := by
    intro i
    let u : Fin 3 → ℝ := O *ᵥ Pi.single i 1
    have hu0 : u ≠ 0 := by
      intro h
      have h1 := congr_arg (fun v ↦ Oᵀ *ᵥ v) h
      rw [Matrix.mulVec_mulVec, hOTO, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have h2 := congr_fun h1 i
      simp at h2
    have hdot : dotProduct u (A *ᵥ u) = ν i := by
      have hOTu : Oᵀ *ᵥ u = Pi.single i 1 := by
        dsimp [u]; rw [Matrix.mulVec_mulVec, hOTO, Matrix.one_mulVec]
      have hAu : A *ᵥ u = O *ᵥ (Matrix.diagonal ν *ᵥ (Oᵀ *ᵥ u)) := by
        rw [hA_eq]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hAu, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hOTu]
      simp only [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply, mul_ite, mul_zero,
        ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    simpa [hdot] using hPD.dotProduct_mulVec_pos hu0
  refine ⟨O, ν, ?_⟩
  rw [isGramSpectralBasis3_iff]
  exact ⟨hOTO, hOOT, hA_eq, hanti (by decide), hanti (by decide), hν_pos 2⟩

/-- Positive eigenvalues of `IsGramSpectralBasis3` are strictly positive at every coordinate. -/
theorem IsGramSpectralBasis3.pos {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) (i : Fin 3) : 0 < ν i := by
  rw [isGramSpectralBasis3_iff] at hSpec
  have h01 := hSpec.2.2.2.1
  have h12 := hSpec.2.2.2.2.1
  have h2 := hSpec.2.2.2.2.2
  fin_cases i
  · exact lt_of_lt_of_le h2 (h12.trans h01)
  · exact lt_of_lt_of_le h2 h12
  · exact h2

private lemma gramSpectral_le_of_index {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) (i : Fin 3) : ν 2 ≤ ν i := by
  have h01 := (isGramSpectralBasis3_iff.mp hSpec).2.2.2.1
  have h12 := (isGramSpectralBasis3_iff.mp hSpec).2.2.2.2.1
  fin_cases i
  · exact h12.trans h01
  · exact h12
  · exact le_rfl

private lemma gramSpectral_sub_ne_zero {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) (i : Fin 3) :
    ν i - lam ≠ 0 :=
  ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hlam (gramSpectral_le_of_index hSpec i)))

private lemma inv_transpose_mul_eq_spectral {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) :
    (Pᵀ * P)⁻¹ = S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ := by
  have hν_pos : ∀ j : Fin 3, 0 < ν j := fun j ↦ hSpec.pos j
  rw [isGramSpectralBasis3_iff] at hSpec
  rcases hSpec with ⟨hST, hSS, hPTP, _⟩
  refine Matrix.inv_eq_right_inv ?_
  calc (Pᵀ * P) * (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ)
      = S' * (Matrix.diagonal ν * (S'ᵀ * S') * Matrix.diagonal (fun j ↦ (ν j)⁻¹)) * S'ᵀ := by
          rw [hPTP]; simp only [Matrix.mul_assoc]
    _ = S' * (Matrix.diagonal ν * Matrix.diagonal (fun j ↦ (ν j)⁻¹)) * S'ᵀ := by
          rw [hST, Matrix.mul_one]
    _ = S' * 1 * S'ᵀ := by
          have hdiag : Matrix.diagonal ν * Matrix.diagonal (fun j ↦ (ν j)⁻¹) = 1 := by
            ext a b
            by_cases hab : a = b
            · subst hab; simp [(hν_pos a).ne']
            · simp [hab]
          rw [hdiag]
    _ = 1 := by rwa [Matrix.mul_one]

/-- **Eigenvalue reciprocity between `Pᵀ P` and `B†`.** Every eigenvector `s'ᵢ` of `Pᵀ P` with
eigenvalue `νᵢ > 0` maps under `P` to an eigenvector `P s'ᵢ` of `(gramMatrix p).pinv` with
reciprocal eigenvalue `1 / νᵢ`. -/
theorem pinv_gramMatrix_mulVec_eigenvector {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (i : Fin 3) :
    (gramMatrix p).pinv *ᵥ ((configMatrix p * S')ᵀ i) =
      (ν i)⁻¹ • ((configMatrix p * S')ᵀ i) := by
  let P := configMatrix p
  have hνi : ν i ≠ 0 := (hSpec.pos i).ne'
  have hPTP_inv := inv_transpose_mul_eq_spectral hSpec
  rw [isGramSpectralBasis3_iff] at hSpec
  rcases hSpec with ⟨hST, _, hPTP, _⟩
  have hmul : P *ᵥ (S'ᵀ i) = (P * S')ᵀ i := by
    ext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hST_e : S'ᵀ *ᵥ (S'ᵀ i) = Pi.single i 1 := by
    ext j
    have hij := congr_fun (congr_fun hST j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hij
  have hS_e : S' *ᵥ ((ν i)⁻¹ • Pi.single i 1) = (ν i)⁻¹ • S'ᵀ i := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [pinv_gramMatrix_eq_configMatrix hp, sq, ← hmul]
  change (P * ((Pᵀ * P)⁻¹ * (Pᵀ * P)⁻¹) * Pᵀ) *ᵥ (P *ᵥ S'ᵀ i) = (ν i)⁻¹ • (P *ᵥ S'ᵀ i)
  have hinv_e : (Pᵀ * P)⁻¹ *ᵥ (S'ᵀ i) = (ν i)⁻¹ • S'ᵀ i := by
    rw [hPTP_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hST_e]
    have hdiag_e : Matrix.diagonal (fun j ↦ (ν j)⁻¹) *ᵥ Pi.single i (1 : ℝ) =
        (ν i)⁻¹ • Pi.single i 1 := by
      ext k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hik : k = i
      · subst hik; simp
      · simp [hik]
    rw [hdiag_e]
    exact hS_e
  have hstep : (P * ((Pᵀ * P)⁻¹ * (Pᵀ * P)⁻¹) * Pᵀ) *ᵥ (P *ᵥ S'ᵀ i) =
      P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P) *ᵥ S'ᵀ i))) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hPTP_e : (Pᵀ * P) *ᵥ (S'ᵀ i) = ν i • (S'ᵀ i) := by
    rw [hPTP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hST_e]
    have hdiag_e : Matrix.diagonal ν *ᵥ Pi.single i (1 : ℝ) = ν i • Pi.single i 1 := by
      ext k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hik : k = i
      · subst hik; simp
      · simp [hik]
    rw [hdiag_e]
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  calc (P * ((Pᵀ * P)⁻¹ * (Pᵀ * P)⁻¹) * Pᵀ) *ᵥ (P *ᵥ S'ᵀ i)
      = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P) *ᵥ S'ᵀ i))) := hstep
    _ = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (ν i • S'ᵀ i))) := by rw [hPTP_e]
    _ = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (ν i • ((ν i)⁻¹ • S'ᵀ i))) := by rw [Matrix.mulVec_smul, hinv_e]
    _ = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ S'ᵀ i) := by rw [smul_smul, mul_inv_cancel₀ hνi, one_smul]
    _ = P *ᵥ ((ν i)⁻¹ • S'ᵀ i) := by rw [hinv_e]
    _ = (ν i)⁻¹ • (P *ᵥ S'ᵀ i) := by rw [Matrix.mulVec_smul]

/-- Every column `s'ᵢ` of `S'` satisfies `s'ᵢᵀ * (Pᵀ P) * s'ᵢ = νᵢ` and `(P s'ᵢ)ᵀ * B† * (P s'ᵢ) =
1`, and for `i ≠ j` the images `P s'ᵢ` and `P s'ⱼ` are orthogonal. -/
theorem dotProduct_pinv_eigenvector {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (i : Fin 3) :
    dotProduct ((configMatrix p * S')ᵀ i) ((configMatrix p * S')ᵀ i) = ν i ∧
      dotProduct ((configMatrix p * S')ᵀ i) ((gramMatrix p).pinv *ᵥ ((configMatrix p * S')ᵀ i)) =
        1 := by
  let P := configMatrix p
  have hνi : ν i ≠ 0 := (hSpec.pos i).ne'
  have hSpec' := hSpec
  rw [isGramSpectralBasis3_iff] at hSpec'
  rcases hSpec' with ⟨hST, _, hPTP, _⟩
  have hmul : P *ᵥ (S'ᵀ i) = (P * S')ᵀ i := by
    ext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hST_e : S'ᵀ *ᵥ (S'ᵀ i) = Pi.single i 1 := by
    ext j
    have hij := congr_fun (congr_fun hST j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hij
  have hdot : dotProduct ((P * S')ᵀ i) ((P * S')ᵀ i) = ν i := by
    rw [← hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hPTP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hST_e]
    have hdiag_e : Matrix.diagonal ν *ᵥ Pi.single i (1 : ℝ) = ν i • Pi.single i 1 := by
      ext k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hik : k = i
      · subst hik; simp
      · simp [hik]
    rw [hdiag_e]
    have hS_e : S' *ᵥ (ν i • Pi.single i (1 : ℝ)) = ν i • S'ᵀ i := by
      ext j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [hS_e, smul_dotProduct, smul_eq_mul]
    have hSTii : dotProduct (S'ᵀ i) (S'ᵀ i) = 1 := by
      simpa [dotProduct, Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hST i) i
    rw [hSTii, mul_one]
  refine ⟨hdot, ?_⟩
  rw [pinv_gramMatrix_mulVec_eigenvector hp hSpec i, dotProduct_smul, hdot, smul_eq_mul,
    inv_mul_cancel₀ hνi]

/-- Rayleigh quotient bound: for every `v : Fin n → ℝ`,
`dotProduct v ((gramMatrix p).pinv *ᵥ v) ≤ (ν 2)⁻¹ * dotProduct v v`, where `ν 2` is the
smallest positive eigenvalue of `(configMatrix p)ᵀ * configMatrix p`. -/
theorem dotProduct_pinv_gramMatrix_le {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (v : Fin n → ℝ) :
    dotProduct v ((gramMatrix p).pinv *ᵥ v) ≤ (ν 2)⁻¹ * dotProduct v v := by
  let P := configMatrix p
  have hν_pos : ∀ j : Fin 3, 0 < ν j := fun j ↦ hSpec.pos j
  have hPTP_inv := inv_transpose_mul_eq_spectral hSpec
  have hν_inv_le : ∀ j : Fin 3, (ν j)⁻¹ ≤ (ν 2)⁻¹ := fun j ↦
    inv_anti₀ (hSpec.pos 2) (gramSpectral_le_of_index hSpec j)
  rw [isGramSpectralBasis3_iff] at hSpec
  rcases hSpec with ⟨hST, _, _, _, _, h2⟩
  let u : Fin 3 → ℝ := S'ᵀ *ᵥ (Pᵀ *ᵥ v)
  have hpinv_quad : dotProduct v ((gramMatrix p).pinv *ᵥ v) =
      ∑ j : Fin 3, (ν j)⁻¹ ^ 2 * (u j) ^ 2 := by
    rw [pinv_gramMatrix_eq_configMatrix hp, sq, hPTP_inv]
    have hmul : (P * ((S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ) *
        (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ)) * Pᵀ) *ᵥ v =
        (P * S') *ᵥ (Matrix.diagonal (fun j ↦ (ν j)⁻¹ ^ 2) *ᵥ u) := by
      have hsq_diag :
          (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ) *
              (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ) =
            S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹ ^ 2) * S'ᵀ := by
        calc (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ) *
              (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ)
            = S' * (Matrix.diagonal (fun j ↦ (ν j)⁻¹) * (S'ᵀ * S') *
                Matrix.diagonal (fun j ↦ (ν j)⁻¹)) * S'ᵀ := by simp only [Matrix.mul_assoc]
          _ = S' * (Matrix.diagonal (fun j ↦ (ν j)⁻¹) * Matrix.diagonal (fun j ↦ (ν j)⁻¹)) *
                S'ᵀ := by rw [hST, Matrix.mul_one]
          _ = S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹ ^ 2) * S'ᵀ := by
                congr 2; ext a b; by_cases hab : a = b
                · subst hab; simp [sq]
                · simp [hab]
      rw [hsq_diag]
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec]
    change dotProduct u (Matrix.diagonal (fun j ↦ (ν j)⁻¹ ^ 2) *ᵥ u) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_le_PTv : dotProduct v ((gramMatrix p).pinv *ᵥ v) ≤
      (ν 2)⁻¹ * dotProduct u ((Matrix.diagonal (fun j ↦ (ν j)⁻¹)) *ᵥ u) := by
    rw [hpinv_quad]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnonneg : 0 ≤ (ν j)⁻¹ * (u j) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (hν_pos j).le) (sq_nonneg _)
    calc (ν j)⁻¹ ^ 2 * (u j) ^ 2
        = (ν j)⁻¹ * ((ν j)⁻¹ * (u j) ^ 2) := by ring
      _ ≤ (ν 2)⁻¹ * ((ν j)⁻¹ * (u j) ^ 2) := mul_le_mul_of_nonneg_right (hν_inv_le j) hnonneg
      _ = (ν 2)⁻¹ * (u j * ((ν j)⁻¹ * u j)) := by ring
  have hquad_PTv : dotProduct u ((Matrix.diagonal (fun j ↦ (ν j)⁻¹)) *ᵥ u) =
      dotProduct (Pᵀ *ᵥ v) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) := by
    have hmul : (S' * Matrix.diagonal (fun j ↦ (ν j)⁻¹) * S'ᵀ) *ᵥ (Pᵀ *ᵥ v) =
        S' *ᵥ (Matrix.diagonal (fun j ↦ (ν j)⁻¹) *ᵥ u) := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    conv_rhs => rw [hPTP_inv, hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hbound2 : dotProduct (Pᵀ *ᵥ v) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) ≤ dotProduct v v := by
    let Q := P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v))
    have hG : IsUnit (Pᵀ * P) := isUnit_transpose_mul_configMatrix hp
    have hmul_inv : (Pᵀ * P) * (Pᵀ * P)⁻¹ = 1 := mul_nonsing_inv_of_isUnit5 hG
    have hQQ : dotProduct Q Q = dotProduct (Pᵀ *ᵥ v) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) := by
      dsimp [Q]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, dotProduct_comm]
    have hvQ : dotProduct v Q = dotProduct (Pᵀ *ᵥ v) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) := by
      dsimp [Q]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hsub : 0 ≤ dotProduct (v - Q) (v - Q) := by
      simp only [dotProduct, Pi.sub_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hexpand : dotProduct (v - Q) (v - Q) =
        dotProduct v v - dotProduct v Q - dotProduct Q v + dotProduct Q Q := by
      simp only [sub_dotProduct, dotProduct_sub]; ring
    rw [hexpand, dotProduct_comm Q v, hvQ, hQQ] at hsub
    linarith
  calc dotProduct v ((gramMatrix p).pinv *ᵥ v)
      ≤ (ν 2)⁻¹ * dotProduct u ((Matrix.diagonal (fun j ↦ (ν j)⁻¹)) *ᵥ u) := hquad_le_PTv
    _ = (ν 2)⁻¹ * dotProduct (Pᵀ *ᵥ v) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) := by rw [hquad_PTv]
    _ ≤ (ν 2)⁻¹ * dotProduct v v := mul_le_mul_of_nonneg_left hbound2 (inv_nonneg.mpr h2.le)

/-- Second-order positive-definiteness criterion: `(Pᵀ P - λ I).PosDef ↔ λ < ν 2` for an
ordered orthogonal spectral decomposition `(S', ν)` of `Pᵀ P`. -/
theorem posDef_transpose_mul_sub_smul_iff {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) (lam : ℝ) :
    (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef ↔ lam < ν 2 := by
  have hle : ∀ i : Fin 3, ν 2 ≤ ν i := gramSpectral_le_of_index hSpec
  rw [isGramSpectralBasis3_iff] at hSpec
  rcases hSpec with ⟨hST, hSS, hPTP, _⟩
  have hconj : S'ᵀ * (Pᵀ * P - lam • 1) * S' = Matrix.diagonal (fun i ↦ ν i - lam) := by
    calc S'ᵀ * (Pᵀ * P - lam • 1) * S'
        = S'ᵀ * (S' * Matrix.diagonal ν * S'ᵀ - lam • (S' * S'ᵀ)) * S' := by rw [hPTP, hSS]
      _ = (S'ᵀ * S') * Matrix.diagonal ν * (S'ᵀ * S') - lam • ((S'ᵀ * S') * (S'ᵀ * S')) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
      _ = Matrix.diagonal ν - lam • 1 := by rw [hST]; simp
      _ = Matrix.diagonal (fun i ↦ ν i - lam) := by
            ext a b; by_cases hab : a = b <;> simp [hab]
  have hunit : IsUnit S' := ⟨⟨S', S'ᵀ, hSS, hST⟩, rfl⟩
  have hconj_iff : (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef ↔
      (Matrix.diagonal (fun i ↦ ν i - lam)).PosDef := by
    rw [← hconj, ← conjTranspose_real5 S', ← Matrix.star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).symm
  rw [hconj_iff, Matrix.posDef_diagonal_iff]
  exact ⟨fun h ↦ by linarith [h 2], fun h i ↦ sub_pos.mpr (lt_of_lt_of_le h (hle i))⟩

/-- Nonsingularity of `Pᵀ P - λ I` whenever `λ < ν 2`. -/
theorem isUnit_transpose_mul_sub_smul {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    IsUnit (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  ((posDef_transpose_mul_sub_smul_iff hSpec lam).mpr hlam).isUnit

/-- Inverse spectral diagonalization `(Pᵀ P - λ I)⁻¹ = S' * diag((νᵢ - λ)⁻¹) * S'ᵀ` whenever
`λ < ν 2`. -/
theorem inv_transpose_mul_sub_smul_eq {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ =
      S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ := by
  have hν_ne : ∀ i : Fin 3, ν i - lam ≠ 0 := gramSpectral_sub_ne_zero hSpec hlam
  rw [isGramSpectralBasis3_iff] at hSpec
  rcases hSpec with ⟨hST, hSS, hPTP, _⟩
  refine Matrix.inv_eq_right_inv ?_
  calc (Pᵀ * P - lam • 1) * (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ)
      = S' * ((Matrix.diagonal ν - lam • 1) * (S'ᵀ * S') *
          Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹)) * S'ᵀ := by
          rw [hPTP]
          have h1 : lam • (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ) =
              S' * (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * S'ᵀ *
                (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ) := by
            calc lam • (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ)
                = (lam • (S' * S'ᵀ)) *
                    (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ) := by
                    rw [hSS, Matrix.smul_mul, Matrix.one_mul]
              _ = (S' * (lam • 1) * S'ᵀ) *
                    (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ) := by
                    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h1, ← Matrix.sub_mul]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = S' * ((Matrix.diagonal ν - lam • 1) * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹)) * S'ᵀ := by
          rw [hST, Matrix.mul_one]
    _ = S' * 1 * S'ᵀ := by
          have hdiag : (Matrix.diagonal ν - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
              Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) = 1 := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            by_cases hab : a = b
            · subst hab; simp [mul_inv_cancel₀ (hν_ne a)]
            · simp [hab]
          rw [hdiag]
    _ = 1 := by rwa [Matrix.mul_one]

/-- **First-order KKT stationarity equivalence** for `qcqpObjective5`: for `λ < ν 2` and `n ≥ 1`,
`(x, s) = (kktX P B dm λ, kktS B dm λ)` is the unique solution to the first-order KKT gradient
equations `(Pᵀ P - λ I) x - Pᵀ (dm - b) = 0` and `n s - eᵀ (dm - b) + 2 λ = 0`. -/
theorem kkt_stationarity_iff {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin 3) ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2)
    (x : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    ((Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x.ofLp -
        Pᵀ *ᵥ (dm.ofLp - Matrix.diag B) = 0 ∧
      (n : ℝ) * s - dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) + 2 * lam = 0) ↔
      x = kktX P B dm lam ∧ s = kktS B dm lam := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hunit : IsUnit (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    isUnit_transpose_mul_sub_smul hSpec hlam
  have hmul_inv : (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = 1 :=
    mul_nonsing_inv_of_isUnit5 hunit
  have hinv_mul : (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *
      (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 :=
    nonsing_inv_mul_of_isUnit5 hunit
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hs⟩
    refine ⟨?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      rw [ofLp_kktX]
      have hx' : (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x.ofLp =
          Pᵀ *ᵥ (dm.ofLp - Matrix.diag B) := sub_eq_zero.mp hx
      calc x.ofLp = 1 *ᵥ x.ofLp := (Matrix.one_mulVec x.ofLp).symm
        _ = ((Pᵀ * P - lam • 1)⁻¹ * (Pᵀ * P - lam • 1)) *ᵥ x.ofLp := by rw [hinv_mul]
        _ = (Pᵀ * P - lam • 1)⁻¹ *ᵥ ((Pᵀ * P - lam • 1) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = (Pᵀ * P - lam • 1)⁻¹ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) := by rw [hx']
    · rw [kktS_def]
      have hs' : (n : ℝ) * s = dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) - 2 * lam := by
        linarith
      calc s = (1 / (n : ℝ)) * ((n : ℝ) * s) := by field_simp [hn0]
        _ = (1 / (n : ℝ)) * (dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) - 2 * lam) := by
            rw [hs']
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [ofLp_kktX, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, sub_self]
    · rw [kktS_def]
      field_simp [hn0]
      ring

/-- **Completion-of-squares global optimality identity** for the multi-satellite QCQP: whenever
`x* = kktX P B dm λ*`, `s* = kktS B dm λ*`, and `(x, s)` is any feasible point with
`‖x‖² = 4 s` (matching `‖x*‖² = 4 s*`),
`qcqpObjective5 P B dm x s - qcqpObjective5 P B dm x* s* =`
`(x - x*)ᵀ (Pᵀ P - λ* I) (x - x*) + n (s - s*)² ≥ 0`. -/
theorem qcqpObjective5_sub_kkt_eq {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin 3) ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2)
    (hxStar : ‖kktX P B dm lam‖ ^ 2 - 4 * kktS B dm lam = 0)
    {x : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hx : ‖x‖ ^ 2 - 4 * s = 0) :
    qcqpObjective5 P B dm x s - qcqpObjective5 P B dm (kktX P B dm lam) (kktS B dm lam) =
      dotProduct (x.ofLp - (kktX P B dm lam).ofLp)
          ((Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            (x.ofLp - (kktX P B dm lam).ofLp)) +
        (n : ℝ) * (s - kktS B dm lam) ^ 2 := by
  let xStar := kktX P B dm lam
  let sStar := kktS B dm lam
  let A := Pᵀ * P
  let M := A - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let g := Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)
  let α := dotProduct (onesVec n) (dm.ofLp - Matrix.diag B)
  have hkkt := (kkt_stationarity_iff hn B dm hSpec hlam xStar sStar).mpr ⟨rfl, rfl⟩
  have hMx : M *ᵥ xStar.ofLp = g := sub_eq_zero.mp hkkt.1
  have hns : (n : ℝ) * sStar = α - 2 * lam := by linarith [hkkt.2]
  have hAsymm : Aᵀ = A := by simp [A, Matrix.transpose_mul]
  have hx_dot : dotProduct x.ofLp x.ofLp = 4 * s := by
    rw [← norm_sq_eq_dotProduct5]; linarith
  have hxStar_dot : dotProduct xStar.ofLp xStar.ofLp = 4 * sStar := by
    rw [← norm_sq_eq_dotProduct5]; linarith
  have hgx : dotProduct x.ofLp g = dotProduct x.ofLp (M *ᵥ xStar.ofLp) := by rw [hMx]
  have hgxStar : dotProduct xStar.ofLp g = dotProduct xStar.ofLp (M *ᵥ xStar.ofLp) := by rw [hMx]
  have hMx_expand (u v : Fin 3 → ℝ) :
      dotProduct u (M *ᵥ v) = dotProduct u (A *ᵥ v) - lam * dotProduct u v := by
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hA_symm (u v : Fin 3 → ℝ) : dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm, dotProduct_comm]
  have hM_expand :
      dotProduct (x.ofLp - xStar.ofLp) (M *ᵥ (x.ofLp - xStar.ofLp)) =
        dotProduct x.ofLp (A *ᵥ x.ofLp) - 2 * dotProduct x.ofLp (A *ᵥ xStar.ofLp) +
          dotProduct xStar.ofLp (A *ᵥ xStar.ofLp) -
          lam * (4 * s - 2 * dotProduct x.ofLp xStar.ofLp + 4 * sStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hMx_expand x.ofLp x.ofLp, hMx_expand x.ofLp xStar.ofLp,
      hMx_expand xStar.ofLp x.ofLp, hMx_expand xStar.ofLp xStar.ofLp,
      hA_symm xStar.ofLp x.ofLp, dotProduct_comm xStar.ofLp x.ofLp, hx_dot, hxStar_dot]
    ring
  rw [qcqpObjective5_def, qcqpObjective5_def]
  change (dotProduct x.ofLp (A *ᵥ x.ofLp) - 2 * dotProduct x.ofLp g + (n : ℝ) * s ^ 2 - 2 * s * α) -
      (dotProduct xStar.ofLp (A *ᵥ xStar.ofLp) - 2 * dotProduct xStar.ofLp g +
        (n : ℝ) * sStar ^ 2 - 2 * sStar * α) =
    dotProduct (x.ofLp - xStar.ofLp) (M *ᵥ (x.ofLp - xStar.ofLp)) + (n : ℝ) * (s - sStar) ^ 2
  rw [hgx, hgxStar, hMx_expand x.ofLp xStar.ofLp, hMx_expand xStar.ofLp xStar.ofLp,
    hxStar_dot, hM_expand]
  have hα : α = (n : ℝ) * sStar + 2 * lam := by linarith
  rw [hα]
  ring

/-! ### Section 4.4: Secular function `f(λ)`, trichotomy, and unique global optimality -/

private lemma inv_diagonal_sub_smul_one {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    (Matrix.diagonal ν - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ =
      Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp [mul_inv_cancel₀ (gramSpectral_sub_ne_zero hSpec hlam a)]
  · simp [hab]

private lemma inv_diagonal_sub_smul_one_sq {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    ((Matrix.diagonal ν - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) ^ 2 =
      Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹) := by
  rw [inv_diagonal_sub_smul_one hSpec hlam, sq]
  ext a b
  by_cases hab : a = b
  · subst hab; simp [sq]
  · simp [hab]

private lemma inv_sub_smul_one_sq {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    ((Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) ^ 2 =
      S' * Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹) * S'ᵀ := by
  rw [inv_transpose_mul_sub_smul_eq hSpec hlam]
  have hST : S'ᵀ * S' = 1 := (isGramSpectralBasis3_iff.mp hSpec).1
  rw [sq]
  calc (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ) *
        (S' * Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * S'ᵀ)
      = S' * (Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) * (S'ᵀ * S') *
          Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹)) * S'ᵀ := by simp only [Matrix.mul_assoc]
    _ = S' * (Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹) *
          Matrix.diagonal (fun i ↦ (ν i - lam)⁻¹)) * S'ᵀ := by rw [hST, Matrix.mul_one]
    _ = S' * Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹) * S'ᵀ := by
          congr 2; ext a b; by_cases hab : a = b
          · subst hab; simp [sq]
          · simp [hab]

/-- Substituting `(kktX P B dm λ, kktS B dm λ)` into the QCQP constraint `‖x‖² - 4 s` produces
`secularFMatrix P B S' ν dm λ` whenever `λ < ν 2`. -/
theorem constraint_kkt_eq_secularFMatrix {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin 3) ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    ‖kktX P B dm lam‖ ^ 2 - 4 * kktS B dm lam = secularFMatrix P B S' ν dm lam := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M_inv := (Pᵀ * P - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹
  have hM_symm : M_invᵀ = M_inv := by
    dsimp [M_inv]
    rw [inv_transpose_mul_sub_smul_eq hSpec hlam]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hdiag_sq := inv_diagonal_sub_smul_one_sq hSpec hlam
  have hnorm : ‖kktX P B dm lam‖ ^ 2 =
      dotProduct (dm.ofLp - Matrix.diag B)
        ((P * S' * ((Matrix.diagonal ν - lam • 1)⁻¹) ^ 2 * S'ᵀ * Pᵀ) *ᵥ
          (dm.ofLp - Matrix.diag B)) := by
    rw [norm_sq_eq_dotProduct5, ofLp_kktX, hdiag_sq]
    change dotProduct (M_inv *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)))
        (M_inv *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B))) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, Matrix.mulVec_mulVec, ← sq,
      inv_sub_smul_one_sq hSpec hlam]
    let D := Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹)
    change dotProduct ((S' * D * S'ᵀ) *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)))
        (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) =
      dotProduct (dm.ofLp - Matrix.diag B)
        ((P * S' * D * S'ᵀ * Pᵀ) *ᵥ (dm.ofLp - Matrix.diag B))
    have htr : (S' * D * S'ᵀ)ᵀ = S' * D * S'ᵀ := by
      simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  rw [hnorm, kktS_def, secularFMatrix_def]
  field_simp [hn0]
  ring

/-- Scalar rational equivalence
`secularFMatrix P B S' ν dm λ = secularF B ν (secularW P B S' dm) dm λ` whenever `λ < ν 2`. -/
theorem secularFMatrix_eq_secularF {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 P S' ν) {lam : ℝ} (hlam : lam < ν 2) :
    secularFMatrix P B S' ν dm lam = secularF B ν (secularW P B S' dm) dm lam := by
  let w := secularW P B S' dm
  have hquad :
      dotProduct (dm.ofLp - Matrix.diag B)
          ((P * S' * ((Matrix.diagonal ν - lam • 1)⁻¹) ^ 2 * S'ᵀ * Pᵀ) *ᵥ
            (dm.ofLp - Matrix.diag B)) =
        ∑ i : Fin 3, (w i) ^ 2 / (ν i - lam) ^ 2 := by
    rw [inv_diagonal_sub_smul_one_sq hSpec hlam]
    have hmul : (P * S' * Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹) * S'ᵀ * Pᵀ) *ᵥ
        (dm.ofLp - Matrix.diag B) =
        (P * S') *ᵥ (Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹) *ᵥ w) := by
      simp only [w, secularW_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec]
    change dotProduct (S'ᵀ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)))
        (Matrix.diagonal (fun i ↦ ((ν i - lam) ^ 2)⁻¹) *ᵥ w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv, w, secularW_def,
      Matrix.mulVec_mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [secularFMatrix_def, secularF_def, secularHPrime_def, hquad]
  ring

/-- Spectral quadratic identity `∑ i, (wᵢ / νᵢ)² = (dm - b)ᵀ B† (dm - b)` for any
origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin 3)`. -/
theorem sum_secularW_div_sq_eq_pinv_quad {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν)
    (dm : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin 3, (secularW (configMatrix p) (gramMatrix p) S' dm i / ν i) ^ 2 =
      dotProduct (dm.ofLp - Matrix.diag (gramMatrix p))
        ((gramMatrix p).pinv *ᵥ (dm.ofLp - Matrix.diag (gramMatrix p))) := by
  have h0 : (0 : ℝ) < ν 2 := hSpec.pos 2
  have h1 := secularFMatrix_eq_secularF (gramMatrix p) dm hSpec h0
  rw [secularFMatrix_def, secularF_def, secularHPrime_def] at h1
  simp only [zero_smul, sub_zero, mul_zero, add_zero] at h1
  have hinv_sq :
      (((configMatrix p)ᵀ * configMatrix p)⁻¹) ^ 2 =
        S' * Matrix.diagonal (fun i ↦ ((ν i) ^ 2)⁻¹) * S'ᵀ := by
    simpa only [zero_smul, sub_zero] using inv_sub_smul_one_sq hSpec h0
  have hdiag_sq : ((Matrix.diagonal ν)⁻¹) ^ 2 = Matrix.diagonal (fun i ↦ ((ν i) ^ 2)⁻¹) := by
    simpa only [zero_smul, sub_zero] using inv_diagonal_sub_smul_one_sq hSpec h0
  have hquad :
      dotProduct (dm.ofLp - Matrix.diag (gramMatrix p))
          ((gramMatrix p).pinv *ᵥ (dm.ofLp - Matrix.diag (gramMatrix p))) =
        dotProduct (dm.ofLp - Matrix.diag (gramMatrix p))
          ((configMatrix p * S' * ((Matrix.diagonal ν)⁻¹) ^ 2 * S'ᵀ *
              (configMatrix p)ᵀ) *ᵥ
            (dm.ofLp - Matrix.diag (gramMatrix p))) := by
    rw [pinv_gramMatrix_eq_configMatrix hp, hinv_sq, hdiag_sq]
    simp only [Matrix.mul_assoc]
  rw [hquad]
  have hsum_eq : ∑ i : Fin 3, (secularW (configMatrix p) (gramMatrix p) S' dm i / ν i) ^ 2 =
      ∑ i : Fin 3, (secularW (configMatrix p) (gramMatrix p) S' dm i) ^ 2 / (ν i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ div_pow _ _ 2
  rw [hsum_eq]
  have hlin_eq :
      (4 / (n : ℝ)) * dotProduct (onesVec n) (dm.ofLp - Matrix.diag (gramMatrix p)) =
        4 * dotProduct (onesVec n) (dm.ofLp - Matrix.diag (gramMatrix p)) / (n : ℝ) := by
    ring
  rw [hlin_eq] at h1
  exact (sub_left_inj.mp h1).symm

/-- Evaluation at zero: `secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm)
dm 0 = - kappa n (gramMatrix p) dm`. -/
theorem secularF_zero {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (dm : EuclideanSpace ℝ (Fin n)) :
    secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm 0 =
      - kappa n (gramMatrix p) dm := by
  rw [secularF_def, secularHPrime_def, kappa_def]
  have h0 : ∑ i : Fin 3, (secularW (configMatrix p) (gramMatrix p) S' dm i) ^ 2 / (ν i - 0) ^ 2 =
      ∑ i : Fin 3, (secularW (configMatrix p) (gramMatrix p) S' dm i / ν i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h0, sum_secularW_div_sq_eq_pinv_quad hp hSpec dm]
  ring

/-- **Strict monotonicity of the multi-satellite secular function.** When `n ≥ 1` and
`ν 0 ≥ ν 1 ≥ ν 2`, `secularF B ν w dm` is strictly increasing on `Set.Iio (ν 2)`. -/
theorem strictMonoOn_secularF {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    {ν w : Fin 3 → ℝ} (h01 : ν 0 ≥ ν 1) (h12 : ν 1 ≥ ν 2)
    (dm : EuclideanSpace ℝ (Fin n)) :
    StrictMonoOn (secularF B ν w dm) (Set.Iio (ν 2)) := by
  intro a ha b hb hab
  rw [Set.mem_Iio] at ha hb
  rw [secularF_def, secularF_def]
  have hn_pos : (0 : ℝ) < (8 : ℝ) / (n : ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  have hlin : (8 / (n : ℝ)) * a < (8 / (n : ℝ)) * b := mul_lt_mul_of_pos_left hab hn_pos
  have hterm : ∀ i : Fin 3,
      (w i) ^ 2 / (ν i - a) ^ 2 ≤ (w i) ^ 2 / (ν i - b) ^ 2 := by
    intro i
    have hνi : ν 2 ≤ ν i := by
      fin_cases i
      · exact h12.trans h01
      · exact h12
      · exact le_rfl
    have hpos_a : 0 < ν i - a := by linarith
    have hpos_b : 0 < ν i - b := by linarith
    have hlt_denom : ν i - b < ν i - a := by linarith
    have hsq_le : (ν i - b) ^ 2 ≤ (ν i - a) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos_b) hsq_le
  have hsum : ∑ i : Fin 3, (w i) ^ 2 / (ν i - a) ^ 2 ≤
      ∑ i : Fin 3, (w i) ^ 2 / (ν i - b) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  linarith

/-- Continuity of `secularF B ν w dm` on `Set.Iio (ν 2)` when `ν 0 ≥ ν 1 ≥ ν 2`. -/
theorem continuousOn_secularF {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {ν w : Fin 3 → ℝ} (h01 : ν 0 ≥ ν 1) (h12 : ν 1 ≥ ν 2) (dm : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (secularF B ν w dm) (Set.Iio (ν 2)) := by
  have hterm (i : Fin 3) :
      ContinuousOn (fun lam : ℝ ↦ (w i) ^ 2 / (ν i - lam) ^ 2) (Set.Iio (ν 2)) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun lam hlam ↦ ?_
    rw [Set.mem_Iio] at hlam
    have hνi : ν 2 ≤ ν i := by
      fin_cases i
      · exact h12.trans h01
      · exact h12
      · exact le_rfl
    exact pow_ne_zero 2 (by linarith)
  have hfun : secularF B ν w dm =
      fun lam : ℝ ↦
        ((w 0) ^ 2 / (ν 0 - lam) ^ 2 + (w 1) ^ 2 / (ν 1 - lam) ^ 2 +
            (w 2) ^ 2 / (ν 2 - lam) ^ 2) +
          (8 / (n : ℝ)) * lam - secularHPrime B dm := by
    ext lam; rw [secularF_def, Fin.sum_univ_three]
  rw [hfun]
  exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add
    (continuousOn_const.mul continuousOn_id)).sub continuousOn_const

/-- **Existence and uniqueness of the secular root on `(-∞, ν 2)`.** Whenever `n ≥ 1`,
`ν 0 ≥ ν 1 ≥ ν 2 > 0`, and `w 2 ≠ 0`, `secularF B ν w dm` has a unique root in
`Set.Iio (ν 2)`. -/
theorem existsUnique_root_secularF {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    {ν w : Fin 3 → ℝ} (h01 : ν 0 ≥ ν 1) (h12 : ν 1 ≥ ν 2) (h2 : 0 < ν 2) (hw2 : w 2 ≠ 0)
    (dm : EuclideanSpace ℝ (Fin n)) :
    ∃! lam : ℝ, lam < ν 2 ∧ secularF B ν w dm lam = 0 := by
  let f := secularF B ν w dm
  let h' := secularHPrime B dm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h8n_pos : (0 : ℝ) < (8 : ℝ) / (n : ℝ) := div_pos (by norm_num) hn_pos
  let δ_hi : ℝ := min (ν 2 / 2) (|w 2| / √(max 1 (|h'| + 1)))
  have hδ_hi_pos : 0 < δ_hi := by
    refine lt_min (half_pos h2) (div_pos (abs_pos.mpr hw2) ?_)
    exact Real.sqrt_pos.mpr (by positivity)
  let lam_hi : ℝ := ν 2 - δ_hi
  have hlam_hi_lt : lam_hi < ν 2 := sub_lt_self _ hδ_hi_pos
  have hlam_hi_pos_val : 0 < f lam_hi := by
    have hδ_le1 : δ_hi ≤ ν 2 / 2 := min_le_left _ _
    have hδ_le2 : δ_hi ≤ |w 2| / √(max 1 (|h'| + 1)) := min_le_right _ _
    have hlam_hi_pos : 0 < lam_hi := by dsimp [lam_hi]; linarith
    have hdenom : ν 2 - lam_hi = δ_hi := by dsimp [lam_hi]; ring
    have hsq_denom : δ_hi ^ 2 ≤ (w 2) ^ 2 / max 1 (|h'| + 1) := by
      have h1 : 0 ≤ δ_hi := hδ_hi_pos.le
      calc δ_hi ^ 2 ≤ (|w 2| / √(max 1 (|h'| + 1))) ^ 2 := by nlinarith
        _ = (w 2) ^ 2 / (√(max 1 (|h'| + 1))) ^ 2 := by rw [div_pow, sq_abs]
        _ = (w 2) ^ 2 / max 1 (|h'| + 1) := by rw [Real.sq_sqrt (by positivity)]
    have hterm2 : max 1 (|h'| + 1) ≤ (w 2) ^ 2 / (ν 2 - lam_hi) ^ 2 := by
      rw [hdenom, le_div_iff₀ (sq_pos_of_pos hδ_hi_pos)]
      have hmax_pos : (0 : ℝ) < max 1 (|h'| + 1) := by positivity
      calc max 1 (|h'| + 1) * δ_hi ^ 2
          ≤ max 1 (|h'| + 1) * ((w 2) ^ 2 / max 1 (|h'| + 1)) :=
            mul_le_mul_of_nonneg_left hsq_denom hmax_pos.le
        _ = (w 2) ^ 2 := mul_div_cancel₀ _ hmax_pos.ne'
    have hterm_ge : (w 2) ^ 2 / (ν 2 - lam_hi) ^ 2 ≤
        ∑ i : Fin 3, (w i) ^ 2 / (ν i - lam_hi) ^ 2 := by
      rw [Fin.sum_univ_three]
      have h0 : 0 ≤ (w 0) ^ 2 / (ν 0 - lam_hi) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      have h1 : 0 ≤ (w 1) ^ 2 / (ν 1 - lam_hi) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hlin_pos : 0 < (8 / (n : ℝ)) * lam_hi := mul_pos h8n_pos hlam_hi_pos
    have hh_le : h' ≤ |h'| := le_abs_self h'
    have hmax_ge : |h'| + 1 ≤ max 1 (|h'| + 1) := le_max_right _ _
    dsimp [f]; rw [secularF_def]
    change _ < _
    linarith
  let lam_lo : ℝ := min (-1) (((n : ℝ) / 8) * (h' - 1 - ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2))
  have hlam_lo_neg : lam_lo < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_lo_lt_hi : lam_lo < lam_hi := by
    have hδ_le1 : δ_hi ≤ ν 2 / 2 := min_le_left _ _
    have hlam_hi_pos : 0 < lam_hi := by dsimp [lam_hi]; linarith
    linarith
  have hlam_lo_neg_val : f lam_lo < 0 := by
    have hterm_le : ∀ i : Fin 3,
        (w i) ^ 2 / (ν i - lam_lo) ^ 2 ≤ (w i) ^ 2 / (ν i) ^ 2 := by
      intro i
      have hνi : 0 < ν i := by
        fin_cases i
        · exact lt_of_lt_of_le h2 (h12.trans h01)
        · exact lt_of_lt_of_le h2 h12
        · exact h2
      have hdenom : ν i ≤ ν i - lam_lo := by linarith
      have hsq_le : (ν i) ^ 2 ≤ (ν i - lam_lo) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hνi) hsq_le
    have hsum_le : ∑ i : Fin 3, (w i) ^ 2 / (ν i - lam_lo) ^ 2 ≤
        ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hterm_le i
    have hlo_le : lam_lo ≤ ((n : ℝ) / 8) * (h' - 1 - ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2) :=
      min_le_right _ _
    have h8n_le : (8 / (n : ℝ)) * lam_lo ≤ h' - 1 - ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2 := by
      calc (8 / (n : ℝ)) * lam_lo
          ≤ (8 / (n : ℝ)) * (((n : ℝ) / 8) * (h' - 1 - ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hlo_le h8n_pos.le
        _ = h' - 1 - ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2 := by field_simp [hn_pos.ne']
    dsimp [f]; rw [secularF_def]
    linarith
  have hcont : ContinuousOn f (Set.Icc lam_lo lam_hi) :=
    (continuousOn_secularF B h01 h12 dm).mono fun x hx ↦
      Set.mem_Iio.mpr (lt_of_le_of_lt hx.2 hlam_hi_lt)
  have hmem : (0 : ℝ) ∈ Set.Icc (f lam_lo) (f lam_hi) := ⟨hlam_lo_neg_val.le, hlam_hi_pos_val.le⟩
  obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ :=
    intermediate_value_Icc hlam_lo_lt_hi.le hcont hmem
  have hmono := strictMonoOn_secularF (w := w) hn B h01 h12 dm
  refine ⟨lamStar, ⟨lt_of_le_of_lt hlamStar_mem.2 hlam_hi_lt, hlamStar_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_lt, hlam'_eq⟩
  rcases lt_trichotomy lam' lamStar with hlt | rfl | hgt
  · exfalso
    have := hmono hlam'_lt (lt_of_le_of_lt hlamStar_mem.2 hlam_hi_lt) hlt
    linarith
  · rfl
  · exfalso
    have := hmono (lt_of_le_of_lt hlamStar_mem.2 hlam_hi_lt) hlam'_lt hgt
    linarith

/-- Characterization of when `optimalY5 (configMatrix p) (gramMatrix p) dm 0` equals `dm`:
precisely when `dm - diag(B)` lies in `(galeSpace P)ᗮ`, i.e., `Zᵀ *ᵥ (dm - diag(B)) = 0` for a
Gale matrix `Z`. -/
theorem optimalY5_zero_eq_self_iff_gale {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {Z : Matrix (Fin n) (Fin (n - 1 - 3)) ℝ} (hZ : IsGaleMatrix (configMatrix p) Z)
    (dm : EuclideanSpace ℝ (Fin n)) :
    optimalY5 (configMatrix p) (gramMatrix p) dm 0 = dm ↔
      Zᵀ *ᵥ (dm.ofLp - Matrix.diag (gramMatrix p)) = 0 := by
  have hn : 1 ≤ n := card_pos_of_isCenteredSpanningConfig hp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P := configMatrix p
  let B := gramMatrix p
  let v := dm.ofLp - Matrix.diag B
  have hG : IsUnit (Pᵀ * P) := isUnit_transpose_mul_configMatrix hp
  have hproj : (optimalY5 P B dm 0).ofLp - Matrix.diag B =
      P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) + ((dotProduct (onesVec n) v / (n : ℝ)) • onesVec n) := by
    simp only [optimalY5_def, kktX_def, kktS_def, zero_smul, sub_zero, mul_zero]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      P, B, v]
    ring_nf
  have heq_iff : optimalY5 P B dm 0 = dm ↔ (optimalY5 P B dm 0).ofLp - Matrix.diag B = v := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    ext i
    have hi := congr_fun h i
    simp only [Pi.sub_apply, v] at hi
    linarith
  rw [heq_iff, hZ.transpose_mulVec_eq_zero_iff]
  refine ⟨fun h ↦
    ⟨(Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v), dotProduct (onesVec n) v / (n : ℝ), h.symm.trans hproj⟩,
    fun ⟨x, s, hx⟩ ↦ ?_⟩
  rw [hproj]
  have hv_eq : v = P *ᵥ x + s • onesVec n := hx
  change P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ v)) + ((dotProduct (onesVec n) v / (n : ℝ)) • onesVec n) = v
  rw [hv_eq]
  have hPx : (Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ (P *ᵥ x + s • onesVec n)) = x := by
    have hcent : Pᵀ *ᵥ onesVec n = 0 := (isCenteredSpanningConfig_iff.mp hp).2
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hcent, smul_zero, add_zero, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul_of_isUnit5 hG, Matrix.one_mulVec]
  have hs : dotProduct (onesVec n) (P *ᵥ x + s • onesVec n) / (n : ℝ) = s := by
    rw [dotProduct_add, dotProduct_onesVec_configMatrix_mulVec hp, zero_add, dotProduct_smul,
      dotProduct_onesVec_self, smul_eq_mul]
    field_simp [hn0]
  rw [hPx, hs]

/-- **Secular root trichotomy, zero case.** If `kappa n (gramMatrix p) dm = 0`, then `lam = 0` is
the unique root of `secularF` on `(-∞, ν 2)`. Note that `optimalY5 P B dm 0 = dm` (and `dm` is
self-consistent) iff the Gale condition `Zᵀ (dm - diag B) = 0` also holds. -/
theorem secularF_root_trichotomy_zero {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (dm : EuclideanSpace ℝ (Fin n))
    (hk : kappa n (gramMatrix p) dm = 0) :
    (0 : ℝ) < ν 2 ∧
      secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm 0 = 0 := by
  refine ⟨hSpec.pos 2, ?_⟩
  rw [secularF_zero hp hSpec dm, hk, neg_zero]

/-- **Secular root trichotomy, positive case.** If `kappa n (gramMatrix p) dm > 0`, `w 2 ≠ 0`, and
`ν 0 ≥ ν 1 ≥ ν 2 > 0`, then `secularF` has a unique root in the open interval `(0, ν 2)`. -/
theorem secularF_root_trichotomy_pos {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (dm : EuclideanSpace ℝ (Fin n))
    (hw2 : secularW (configMatrix p) (gramMatrix p) S' dm 2 ≠ 0)
    (hk : 0 < kappa n (gramMatrix p) dm) :
    ∃! lam : ℝ, lam ∈ Set.Ioo 0 (ν 2) ∧
      secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm lam = 0 := by
  have hn : 1 ≤ n := card_pos_of_isCenteredSpanningConfig hp
  have hSpec' := hSpec
  rw [isGramSpectralBasis3_iff] at hSpec'
  obtain ⟨lamStar, ⟨hlam_lt, hlam_eq⟩, huniq⟩ := existsUnique_root_secularF hn (gramMatrix p)
    hSpec'.2.2.2.1 hSpec'.2.2.2.2.1 hSpec'.2.2.2.2.2 hw2 dm
  have hf0 :
      secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm 0 < 0 := by
    rw [secularF_zero hp hSpec dm]; linarith
  have hmono := strictMonoOn_secularF (w := secularW (configMatrix p) (gramMatrix p) S' dm)
    hn (gramMatrix p) hSpec'.2.2.2.1 hSpec'.2.2.2.2.1 dm
  have hlam_pos : 0 < lamStar := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have := hmono hlam_lt (hSpec.pos 2) hlt
      linarith
    · linarith
  exact ⟨lamStar, ⟨⟨hlam_pos, hlam_lt⟩, hlam_eq⟩, fun lam ⟨hmem, heq⟩ ↦ huniq lam ⟨hmem.2, heq⟩⟩

/-- **Secular root trichotomy, negative case.** If `kappa n (gramMatrix p) dm < 0`, `w 2 ≠ 0`, then
`secularF` evaluated at `(n / 8) * kappa n (gramMatrix p) dm` is negative and `secularF` has a
unique root in the open interval `((n / 8) * kappa n (gramMatrix p) dm, 0)`. -/
theorem secularF_root_trichotomy_neg {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (dm : EuclideanSpace ℝ (Fin n))
    (hw2 : secularW (configMatrix p) (gramMatrix p) S' dm 2 ≠ 0)
    (hk : kappa n (gramMatrix p) dm < 0) :
    secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm
        (((n : ℝ) / 8) * kappa n (gramMatrix p) dm) < 0 ∧
      ∃! lam : ℝ, lam ∈ Set.Ioo (((n : ℝ) / 8) * kappa n (gramMatrix p) dm) 0 ∧
        secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm lam = 0 := by
  have hn : 1 ≤ n := card_pos_of_isCenteredSpanningConfig hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSpec' := hSpec
  rw [isGramSpectralBasis3_iff] at hSpec'
  let lam_lo := ((n : ℝ) / 8) * kappa n (gramMatrix p) dm
  have hlam_lo_neg : lam_lo < 0 := mul_neg_of_pos_of_neg (div_pos hn_pos (by norm_num)) hk
  let w := secularW (configMatrix p) (gramMatrix p) S' dm
  have hf_lo : secularF (gramMatrix p) ν w dm lam_lo < 0 := by
    have hterm_lt : ∑ i : Fin 3, (w i) ^ 2 / (ν i - lam_lo) ^ 2 <
        ∑ i : Fin 3, (w i) ^ 2 / (ν i) ^ 2 := by
      have hterm_le : ∀ i : Fin 3,
          (w i) ^ 2 / (ν i - lam_lo) ^ 2 ≤ (w i) ^ 2 / (ν i) ^ 2 := by
        intro i
        have hνi := hSpec.pos i
        have hdenom : ν i ≤ ν i - lam_lo := by linarith
        have hsq_le : (ν i) ^ 2 ≤ (ν i - lam_lo) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hνi) hsq_le
      have h2_lt : (w 2) ^ 2 / (ν 2 - lam_lo) ^ 2 < (w 2) ^ 2 / (ν 2) ^ 2 := by
        have hν2 := hSpec.pos 2
        have hdenom : ν 2 < ν 2 - lam_lo := by linarith
        have hsq_lt : (ν 2) ^ 2 < (ν 2 - lam_lo) ^ 2 := by nlinarith
        exact div_lt_div_of_pos_left (sq_pos_iff.mpr hw2) (sq_pos_of_pos hν2) hsq_lt
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      linarith [hterm_le 0, hterm_le 1]
    have h8_lam : (8 / (n : ℝ)) * lam_lo = kappa n (gramMatrix p) dm := by
      dsimp [lam_lo]; field_simp [hn_pos.ne']
    have hf0 := secularF_zero hp hSpec dm
    rw [secularF_def] at hf0 ⊢
    simp only [sub_zero, mul_zero, add_zero] at hf0
    linarith
  refine ⟨hf_lo, ?_⟩
  obtain ⟨lamStar, ⟨hlam_lt, hlam_eq⟩, huniq⟩ := existsUnique_root_secularF hn (gramMatrix p)
    hSpec'.2.2.2.1 hSpec'.2.2.2.2.1 hSpec'.2.2.2.2.2 hw2 dm
  have hmono := strictMonoOn_secularF (w := w) hn (gramMatrix p)
    hSpec'.2.2.2.1 hSpec'.2.2.2.2.1 dm
  have hf0 : 0 < secularF (gramMatrix p) ν w dm 0 := by
    rw [secularF_zero hp hSpec dm]; linarith
  have hlam_lo_lt : lam_lo < lamStar := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have := hmono hlam_lt (lt_trans hlam_lo_neg (hSpec.pos 2)) hlt
      linarith
    · linarith
  have hlam_neg : lamStar < 0 := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have := hmono (hSpec.pos 2) hlam_lt hlt
      linarith
    · linarith
  exact ⟨lamStar, ⟨⟨hlam_lo_lt, hlam_neg⟩, hlam_eq⟩,
    fun lam ⟨hmem, heq⟩ ↦ huniq lam ⟨lt_trans hmem.2 (hSpec.pos 2), heq⟩⟩

/-- **Global optimality and uniqueness of the multi-satellite secular solution.** Let
`p : Fin n → EuclideanSpace ℝ (Fin 3)` be origin-centered and affinely spanning, with spectral
basis `(S', ν)` of `Pᵀ P`. Whenever `λ* < ν 2` is a root of `secularF`, `optimalY5 P B dm λ*`
is the unique global optimal solution to `IsOptimalGPS (distMatrix p) 3 dm`. -/
theorem isOptimalGPS_optimalY5_of_secularF_eq_zero {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν) (dm : EuclideanSpace ℝ (Fin n))
    {lamStar : ℝ} (hlam : lamStar < ν 2)
    (hroot : secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm
      lamStar = 0) :
    IsOptimalGPS (distMatrix p) 3 dm (optimalY5 (configMatrix p) (gramMatrix p) dm lamStar) ∧
      ∀ y : EuclideanSpace ℝ (Fin n), IsOptimalGPS (distMatrix p) 3 dm y →
        y = optimalY5 (configMatrix p) (gramMatrix p) dm lamStar := by
  have hn : 1 ≤ n := card_pos_of_isCenteredSpanningConfig hp
  let P := configMatrix p
  let B := gramMatrix p
  let xStar := kktX P B dm lamStar
  let sStar := kktS B dm lamStar
  have hfeas : ‖xStar‖ ^ 2 - 4 * sStar = 0 := by
    dsimp [xStar, sStar]
    rw [constraint_kkt_eq_secularFMatrix hn B dm hSpec hlam,
      secularFMatrix_eq_secularF B dm hSpec hlam, hroot]
  have hPD : (Pᵀ * P - lamStar • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    (posDef_transpose_mul_sub_smul_iff hSpec lamStar).mpr hlam
  have hQCQP : IsOptimalQCQP5 P B dm xStar sStar := by
    rw [isOptimalQCQP5_iff]
    refine ⟨hfeas, fun x s hxs ↦ ?_⟩
    have hdiff := qcqpObjective5_sub_kkt_eq hn B dm hSpec hlam hfeas hxs
    have hq1 :
        0 ≤ dotProduct (x.ofLp - xStar.ofLp) ((Pᵀ * P - lamStar • 1) *ᵥ (x.ofLp - xStar.ofLp)) :=
      hPD.posSemidef.dotProduct_mulVec_nonneg (x.ofLp - xStar.ofLp)
    have hq2 : 0 ≤ (n : ℝ) * (s - sStar) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    linarith
  have hGPS : IsOptimalGPS (distMatrix p) 3 dm (optimalY5 P B dm lamStar) := by
    have h := (isOptimalQCQP5_iff_isOptimalGPS hp dm xStar sStar).mp hQCQP
    simpa only [optimalY5_def] using h.2
  refine ⟨hGPS, fun y hy ↦ ?_⟩
  have hy_sc : IsSelfConsistent (distMatrix p) 3 y := (isOptimalGPS_iff.mp hy).1
  obtain ⟨Z, hZ⟩ := exists_isGaleMatrix hp
  obtain ⟨hZy, hky⟩ := (isSelfConsistent_iff_gale_and_kappa hp hZ y).mp hy_sc
  obtain ⟨x₀, s, hxs⟩ := (hZ.transpose_mulVec_eq_zero_iff _).mp hZy
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x₀
  have hxs' : y.ofLp - Matrix.diag B = P *ᵥ x.ofLp + s • onesVec n := hxs
  have hx_feas : ‖x‖ ^ 2 - 4 * s = 0 := by
    have hk := kappa_eq_of_sub_diag_eq_configMatrix_add_smul hp hxs'
    linarith
  have hobj_eq : gpsObjective dm y = gpsObjective dm (optimalY5 P B dm lamStar) :=
    le_antisymm ((isOptimalGPS_iff.mp hy).2 _ (isOptimalGPS_iff.mp hGPS).1)
      ((isOptimalGPS_iff.mp hGPS).2 _ hy_sc)
  have hy_exp := norm_sub_sq_eq_qcqpObjective5_add hp dm hxs'
  have hyStar_feas : (optimalY5 P B dm lamStar).ofLp - Matrix.diag B =
      P *ᵥ xStar.ofLp + sStar • onesVec n := by
    ext i; simp [optimalY5_def, xStar, sStar]
  have hyStar_exp := norm_sub_sq_eq_qcqpObjective5_add hp dm hyStar_feas
  rw [gpsObjective_def, gpsObjective_def] at hobj_eq
  have hqcqp_eq : qcqpObjective5 P B dm x s = qcqpObjective5 P B dm xStar sStar := by linarith
  have hdiff := qcqpObjective5_sub_kkt_eq hn B dm hSpec hlam hfeas hx_feas
  have hq1 :
      0 ≤ dotProduct (x.ofLp - xStar.ofLp) ((Pᵀ * P - lamStar • 1) *ᵥ (x.ofLp - xStar.ofLp)) :=
    hPD.posSemidef.dotProduct_mulVec_nonneg (x.ofLp - xStar.ofLp)
  have hq2 : 0 ≤ (n : ℝ) * (s - sStar) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hq1_0 :
      dotProduct (x.ofLp - xStar.ofLp) ((Pᵀ * P - lamStar • 1) *ᵥ (x.ofLp - xStar.ofLp)) = 0 := by
    linarith
  have hx_eq : x.ofLp = xStar.ofLp := by
    by_contra hne
    have hlt := hPD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial] at hlt
    linarith
  have hs_eq : s = sStar := by
    have hx_norm : ‖x‖ ^ 2 = ‖xStar‖ ^ 2 := by
      rw [norm_sq_eq_dotProduct5, norm_sq_eq_dotProduct5, hx_eq]
    linarith
  ext i
  have hi1 := congr_fun hxs' i
  have hi2 := congr_fun hyStar_feas i
  simp only [Pi.sub_apply] at hi1 hi2
  rw [hx_eq, hs_eq] at hi1
  linarith

/-! ### Five-satellite counterexample (`κ_5(d^m) = 0`) and joint non-vacuity witness -/

private noncomputable def witnessSatellites5 : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![2, 0, 0],
    WithLp.toLp 2 ![-2, 0, 0],
    WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1],
    WithLp.toLp 2 ![0, -1, -1]]

private noncomputable def witnessDm5 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![5 / 4, 37 / 4, 3 / 2, 7 / 2, 13 / 2]

private lemma configMatrix_transpose_onesVec_witnessSatellites5 :
    (configMatrix witnessSatellites5)ᵀ *ᵥ onesVec 5 = 0 := by
  ext k
  fin_cases k <;>
    simp [witnessSatellites5, configMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma transpose_mul_witnessSatellites5 :
    (configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5 =
      Matrix.of ![![8, 0, 0], ![0, 2, 1], ![0, 1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessSatellites5, configMatrix_apply, Matrix.mul_apply, Fin.sum_univ_five] <;>
    norm_num

private lemma isCenteredSpanningConfig_witnessSatellites5 :
    IsCenteredSpanningConfig witnessSatellites5 := by
  have hp_span : affineSpan ℝ (Set.range witnessSatellites5) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty witnessSatellites5),
      vectorSpan_range_eq_span_range_vsub_right ℝ witnessSatellites5 0, eq_top_iff]
    intro u _
    have hu : u =
        ((-u.ofLp 0 - 2 * u.ofLp 1 - 2 * u.ofLp 2) / 4) •
            (witnessSatellites5 1 -ᵥ witnessSatellites5 0) +
          (u.ofLp 1) • (witnessSatellites5 2 -ᵥ witnessSatellites5 0) +
          (u.ofLp 2) • (witnessSatellites5 3 -ᵥ witnessSatellites5 0) := by
      ext k
      fin_cases k <;> simp [witnessSatellites5]; ring
    rw [hu]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact isCenteredSpanningConfig_iff.mpr
    ⟨hp_span, configMatrix_transpose_onesVec_witnessSatellites5⟩

private lemma col_two_of_isGramSpectralBasis3_witnessSatellites5
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix witnessSatellites5) S' ν) :
    S' 0 2 = 0 ∧ S' 2 2 = - S' 1 2 ∧ S' 1 2 ≠ 0 := by
  rw [isGramSpectralBasis3_iff] at hSpec
  rcases hSpec with ⟨hST, hSS, hPTP, h01, h12, _⟩
  have hν2_le : ν 2 ≤ 1 := by
    let u₂ : Fin 3 → ℝ := ![0, 1, -1]
    let c : Fin 3 → ℝ := S'ᵀ *ᵥ u₂
    have hu₂_quad :
        dotProduct u₂
          (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5) *ᵥ u₂) = 2 := by
      rw [transpose_mul_witnessSatellites5]
      simp [u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    have hu₂_spec :
        dotProduct u₂
          (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5) *ᵥ u₂) =
        ν 0 * (c 0) ^ 2 + ν 1 * (c 1) ^ 2 + ν 2 * (c 2) ^ 2 := by
      have hmul : (S' * Matrix.diagonal ν * S'ᵀ) *ᵥ u₂ = S' *ᵥ (Matrix.diagonal ν *ᵥ c) := by
        simp only [c, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hPTP, hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change dotProduct c (Matrix.diagonal ν *ᵥ c) = _
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      ring
    have hc_norm : (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 = 2 := by
      have hcc : dotProduct c c = dotProduct u₂ u₂ := by
        dsimp [c]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
      have hu₂_norm : dotProduct u₂ u₂ = 2 := by
        simp [u₂, dotProduct, Fin.sum_univ_three]
        norm_num
      have hcc_exp : dotProduct c c = (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three]; ring
      linarith
    have hge :
        ν 2 * ((c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2) ≤
          ν 0 * (c 0) ^ 2 + ν 1 * (c 1) ^ 2 + ν 2 * (c 2) ^ 2 := by
      nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    rw [hc_norm] at hge
    linarith
  have hST_e : S'ᵀ *ᵥ (S'ᵀ 2) = Pi.single 2 1 := by
    ext j
    have hj := congr_fun (congr_fun hST j) 2
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  have heig :
      ((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5) *ᵥ (S'ᵀ 2) =
        ν 2 • (S'ᵀ 2) := by
    rw [hPTP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hST_e]
    have hdiag2 : Matrix.diagonal ν *ᵥ Pi.single 2 (1 : ℝ) = ν 2 • Pi.single 2 1 := by
      ext k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = 2
      · subst hk; simp
      · simp [hk]
    rw [hdiag2]
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [transpose_mul_witnessSatellites5] at heig
  have heig0 : 8 * S' 0 2 = ν 2 * S' 0 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 0
  have heig1 : 2 * S' 1 2 + S' 2 2 = ν 2 * S' 1 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 1
  have heig2 : S' 1 2 + 2 * S' 2 2 = ν 2 * S' 2 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 2
  have hs0 : S' 0 2 = 0 := by nlinarith
  have hs2 : S' 2 2 = - S' 1 2 := by nlinarith
  have hnorm2 : S' 0 2 * S' 0 2 + S' 1 2 * S' 1 2 + S' 2 2 * S' 2 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hST 2) 2
  have hs1_ne : S' 1 2 ≠ 0 := by
    intro h10
    rw [hs0, hs2, h10] at hnorm2
    norm_num at hnorm2
  exact ⟨hs0, hs2, hs1_ne⟩

private lemma secularW_two_ne_zero_of_mulVec_eq
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix witnessSatellites5) S' ν)
    {dm : EuclideanSpace ℝ (Fin 5)}
    (hPTv : (configMatrix witnessSatellites5)ᵀ *ᵥ
        (dm.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) = ![-16, -4, -2]) :
    secularW (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) S' dm 2 ≠ 0 := by
  obtain ⟨hs0, hs2, hs1_ne⟩ := col_two_of_isGramSpectralBasis3_witnessSatellites5 hSpec
  rw [secularW_apply, hPTv]
  have hval : (S'ᵀ *ᵥ ![-16, -4, -2]) 2 = -2 * S' 1 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hs0, hs2]
    ring
  rw [hval]
  exact mul_ne_zero (by norm_num) hs1_ne

private lemma witnessDm5_stats :
    (configMatrix witnessSatellites5)ᵀ *ᵥ
        (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) = ![-16, -4, -2] ∧
      ((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *ᵥ
          ((configMatrix witnessSatellites5)ᵀ *ᵥ
            (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))) = ![-2, -2, 0] ∧
      dotProduct (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))
          ((gramMatrix witnessSatellites5).pinv *ᵥ
            (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))) = 8 ∧
      dotProduct (onesVec 5) (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) =
        10 := by
  have hp := isCenteredSpanningConfig_witnessSatellites5
  have hP_inv :
      ((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ =
        Matrix.of ![![1 / 8, 0, 0], ![0, 2 / 3, -1 / 3], ![0, -1 / 3, 2 / 3]] := by
    rw [transpose_mul_witnessSatellites5]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hdiag : Matrix.diag (gramMatrix witnessSatellites5) = ![4, 4, 1, 1, 2] := by
    ext i
    fin_cases i <;>
      simp [witnessSatellites5, norm_sq_eq_dotProduct5, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hv :
      witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5) =
        ![-11 / 4, 21 / 4, 1 / 2, 5 / 2, 9 / 2] := by
    rw [hdiag]
    ext i
    fin_cases i <;> simp [witnessDm5] <;> norm_num
  have hPTv :
      (configMatrix witnessSatellites5)ᵀ *ᵥ
          (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) = ![-16, -4, -2] := by
    rw [hv]
    ext i
    fin_cases i <;>
      simp [witnessSatellites5, configMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] <;> norm_num
  have hinv_PTv :
      ((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *ᵥ
          ((configMatrix witnessSatellites5)ᵀ *ᵥ
            (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))) = ![-2, -2, 0] := by
    rw [hP_inv, hPTv]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hpinv_quad :
      dotProduct (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))
          ((gramMatrix witnessSatellites5).pinv *ᵥ
            (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))) = 8 := by
    have hmul :
        (gramMatrix witnessSatellites5).pinv *ᵥ
            (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) =
          configMatrix witnessSatellites5 *ᵥ
            (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *ᵥ
              ![-2, -2, 0]) := by
      rw [pinv_gramMatrix_eq_configMatrix hp, sq]
      calc (configMatrix witnessSatellites5 *
              (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *
                ((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹) *
              (configMatrix witnessSatellites5)ᵀ) *ᵥ
            (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))
          = configMatrix witnessSatellites5 *ᵥ
              (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *ᵥ
                (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *ᵥ
                  ((configMatrix witnessSatellites5)ᵀ *ᵥ
                    (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5))))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = configMatrix witnessSatellites5 *ᵥ
              (((configMatrix witnessSatellites5)ᵀ * configMatrix witnessSatellites5)⁻¹ *ᵥ
                ![-2, -2, 0]) := by rw [hinv_PTv]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPTv, hP_inv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hev :
      dotProduct (onesVec 5) (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) =
        10 := by
    rw [hv]
    simp [dotProduct, Fin.sum_univ_five]
    norm_num
  exact ⟨hPTv, hinv_PTv, hpinv_quad, hev⟩

/-- Explicit five-satellite counterexample demonstrating that for `n = 5, r = 3`, even under
strictly positive squared pseudorange measurements `dm > 0` and the non-pathological spectral
condition `w 2 ≠ 0` for every ordered eigenbasis of `Pᵀ P`, the condition
`kappa 5 (gramMatrix p) dm = 0` alone does not imply self-consistency of `dm` or `y* = dm`
(the Gale orthogonality condition `Zᵀ (dm - diag B) = 0` is additionally required). -/
theorem exists_counterexample_kappa_zero_not_selfConsistent :
    ∃ (p : Fin 5 → EuclideanSpace ℝ (Fin 3)) (dm : EuclideanSpace ℝ (Fin 5)),
      IsCenteredSpanningConfig p ∧
        (∀ i, 0 < dm.ofLp i) ∧
        kappa 5 (gramMatrix p) dm = 0 ∧
        (∀ S' ν, IsGramSpectralBasis3 (configMatrix p) S' ν →
          secularW (configMatrix p) (gramMatrix p) S' dm 2 ≠ 0) ∧
        ¬ IsSelfConsistent (distMatrix p) 3 dm ∧
        optimalY5 (configMatrix p) (gramMatrix p) dm 0 ≠ dm := by
  have hp := isCenteredSpanningConfig_witnessSatellites5
  obtain ⟨hPTv, hinv_PTv, hpinv_quad, hev⟩ := witnessDm5_stats
  have hpos : ∀ i : Fin 5, 0 < witnessDm5.ofLp i := by
    intro i; fin_cases i <;> simp [witnessDm5]
  have hkappa : kappa 5 (gramMatrix witnessSatellites5) witnessDm5 = 0 := by
    rw [kappa_def, hev, hpinv_quad]
    norm_num
  have hw2 : ∀ S' ν, IsGramSpectralBasis3 (configMatrix witnessSatellites5) S' ν →
      secularW (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) S' witnessDm5 2 ≠
        0 :=
    fun _ _ hSpec ↦ secularW_two_ne_zero_of_mulVec_eq hSpec hPTv
  have hopt_ne :
      optimalY5 (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) witnessDm5 0 ≠
        witnessDm5 := by
    intro heq
    have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 5) ↦ y.ofLp 2) heq
    have hkktX :
        kktX (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) witnessDm5 0 =
          WithLp.toLp 2 ![-2, -2, 0] := by
      apply WithLp.ofLp_injective 2
      rw [ofLp_kktX]
      simpa only [zero_smul, sub_zero] using hinv_PTv
    have hkktS : kktS (gramMatrix witnessSatellites5) witnessDm5 0 = 2 := by
      rw [kktS_def, hev]
      norm_num
    rw [ofLp_optimalY5, hkktX, hkktS] at h2
    simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      diag_gramMatrix_apply] at h2
    have hP2 : (configMatrix witnessSatellites5 *ᵥ ![-2, -2, 0]) 2 = -2 := by
      simp [witnessSatellites5, configMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hdm2 : witnessDm5.ofLp 2 = 3 / 2 := by simp [witnessDm5]
    have hnorm2 : ‖witnessSatellites5 2‖ ^ 2 = 1 := by
      simp [witnessSatellites5, norm_sq_eq_dotProduct5, dotProduct, Fin.sum_univ_three]
    rw [hP2, hdm2, hnorm2] at h2
    norm_num at h2
  have hnot_sc : ¬ IsSelfConsistent (distMatrix witnessSatellites5) 3 witnessDm5 := by
    intro hsc
    obtain ⟨Z, hZ⟩ := exists_isGaleMatrix hp
    have hZ0 := (isSelfConsistent_iff_gale_and_kappa hp hZ witnessDm5).mp hsc |>.1
    exact hopt_ne ((optimalY5_zero_eq_self_iff_gale hp hZ witnessDm5).mpr hZ0)
  exact ⟨witnessSatellites5, witnessDm5, hp, hpos, hkappa, hw2, hnot_sc, hopt_ne⟩

/-- **Joint intended-domain non-vacuity witness (`n = 5, r = 3`).** Explicitly constructs an
origin-centered affinely spanning five-satellite configuration `p`, an ordered spectral basis
`(S', ν)` of `(configMatrix p)ᵀ * configMatrix p`, and measurement vectors `dm_pos`, `dm_neg`
jointly satisfying `w 2 ≠ 0` together with `kappa 5 B dm_pos > 0` and `kappa 5 B dm_neg < 0`. -/
theorem exists_nondegenerate_five_satellite_config :
    ∃ (p : Fin 5 → EuclideanSpace ℝ (Fin 3)) (S' : Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → ℝ)
      (dm_pos dm_neg : EuclideanSpace ℝ (Fin 5)),
      IsCenteredSpanningConfig p ∧
        IsGramSpectralBasis3 (configMatrix p) S' ν ∧
        secularW (configMatrix p) (gramMatrix p) S' dm_pos 2 ≠ 0 ∧
        0 < kappa 5 (gramMatrix p) dm_pos ∧
        secularW (configMatrix p) (gramMatrix p) S' dm_neg 2 ≠ 0 ∧
        kappa 5 (gramMatrix p) dm_neg < 0 := by
  have hp := isCenteredSpanningConfig_witnessSatellites5
  obtain ⟨S', ν, hSpec⟩ := exists_isGramSpectralBasis3 hp
  obtain ⟨hPTv, _, hpinv_quad, hev⟩ := witnessDm5_stats
  let dm_pos : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (witnessDm5.ofLp + onesVec 5)
  let dm_neg : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (witnessDm5.ofLp - onesVec 5)
  have hsub_pos :
      dm_pos.ofLp - Matrix.diag (gramMatrix witnessSatellites5) =
        (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) + onesVec 5 := by
    ext i; simp [dm_pos]; ring
  have hsub_neg :
      dm_neg.ofLp - Matrix.diag (gramMatrix witnessSatellites5) =
        (witnessDm5.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) - onesVec 5 := by
    ext i; simp [dm_neg]; ring
  have hPTv_pos :
      (configMatrix witnessSatellites5)ᵀ *ᵥ
          (dm_pos.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) = ![-16, -4, -2] := by
    rw [hsub_pos, Matrix.mulVec_add, hPTv, configMatrix_transpose_onesVec_witnessSatellites5,
      add_zero]
  have hPTv_neg :
      (configMatrix witnessSatellites5)ᵀ *ᵥ
          (dm_neg.ofLp - Matrix.diag (gramMatrix witnessSatellites5)) = ![-16, -4, -2] := by
    rw [hsub_neg, Matrix.mulVec_sub, hPTv, configMatrix_transpose_onesVec_witnessSatellites5,
      sub_zero]
  have hw_eq_pos :
      secularW (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) S' dm_pos =
        secularW (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) S'
          witnessDm5 := by
    rw [secularW_def, secularW_def, hPTv_pos, hPTv]
  have hw_eq_neg :
      secularW (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) S' dm_neg =
        secularW (configMatrix witnessSatellites5) (gramMatrix witnessSatellites5) S'
          witnessDm5 := by
    rw [secularW_def, secularW_def, hPTv_neg, hPTv]
  have hquad_pos :
      dotProduct (dm_pos.ofLp - Matrix.diag (gramMatrix witnessSatellites5))
          ((gramMatrix witnessSatellites5).pinv *ᵥ
            (dm_pos.ofLp - Matrix.diag (gramMatrix witnessSatellites5))) = 8 := by
    rw [← sum_secularW_div_sq_eq_pinv_quad hp hSpec dm_pos, hw_eq_pos,
      sum_secularW_div_sq_eq_pinv_quad hp hSpec witnessDm5, hpinv_quad]
  have hquad_neg :
      dotProduct (dm_neg.ofLp - Matrix.diag (gramMatrix witnessSatellites5))
          ((gramMatrix witnessSatellites5).pinv *ᵥ
            (dm_neg.ofLp - Matrix.diag (gramMatrix witnessSatellites5))) = 8 := by
    rw [← sum_secularW_div_sq_eq_pinv_quad hp hSpec dm_neg, hw_eq_neg,
      sum_secularW_div_sq_eq_pinv_quad hp hSpec witnessDm5, hpinv_quad]
  have hkappa_pos : 0 < kappa 5 (gramMatrix witnessSatellites5) dm_pos := by
    rw [kappa_def, hquad_pos, hsub_pos, dotProduct_add, hev, dotProduct_onesVec_self]
    norm_num
  have hkappa_neg : kappa 5 (gramMatrix witnessSatellites5) dm_neg < 0 := by
    rw [kappa_def, hquad_neg, hsub_neg, dotProduct_sub, hev, dotProduct_onesVec_self]
    norm_num
  exact ⟨witnessSatellites5, S', ν, dm_pos, dm_neg, hp, hSpec,
    secularW_two_ne_zero_of_mulVec_eq hSpec hPTv_pos, hkappa_pos,
    secularW_two_ne_zero_of_mulVec_eq hSpec hPTv_neg, hkappa_neg⟩

end Papers.arxiv_2507_04358
