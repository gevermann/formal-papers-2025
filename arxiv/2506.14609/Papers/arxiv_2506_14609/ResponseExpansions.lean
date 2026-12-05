module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, "Predicting the response of
   structurally altered and asymmetrical networks", arXiv:2506.14609 (v1),
   https://arxiv.org/abs/2506.14609, DOI: https://doi.org/10.1103/3s3d-qr4l. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2506_14609.Defs
public import Papers.arxiv_2506_14609.ExponentialTaylor

import Mathlib.Analysis.Matrix.Normed

/-!
# Short-Time BCH and Taylor Expansions of Local and Global Network Responses

This module proves the short-time approximation theorems of Melvyn Tyloo,
*Predicting the response of structurally altered and asymmetrical networks*
(`arXiv:2506.14609v1`, Eqs. (4), (8)–(11), and Footnote [26]):

- Third-order Baker–Campbell–Hausdorff (BCH) accuracy `O(t⁴)` for the local nodal squared
  response (`exists_abs_localSquaredResponse_sub_bchLocalApprox_le`) and `O(t⁵)` for the global
  trace response (`exists_abs_globalSquaredResponse_sub_bchGlobalApprox_le`).
- Explicit third-order local Taylor expansion (`localShortTimeApprox`, Eq. (11)) with `O(t⁴)`
  remainder, leading-order `O(t²)` invariance under same-symmetric-part perturbations, and
  vanishing linear term `O(t²)` for skew-symmetric perturbations.
- Explicit fourth-order global Taylor expansion (`globalShortTimeApprox`, Eq. (10)) with `O(t⁵)`
  remainder, invariance through `O(t³)` under same-symmetric-part perturbations, `O(t⁴)`
  asymmetry/non-normality onset for skew-symmetric perturbations, and short-time negativity of the
  global response difference whenever `[A, Δ] ≠ 0`.
-/

open Filter
open scoped Matrix Topology

public section

noncomputable section

namespace Papers.arxiv_2506_14609

section Helpers

private lemma isBigO_nhds_zero_of_abs_le_one {f : ℝ → ℝ} {n : ℕ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ K * |t| ^ n) :
    f =O[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ n) := by
  rcases h with ⟨K, _, hbound⟩
  refine Asymptotics.IsBigO.of_bound K ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, one_pos, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  simpa only [Real.norm_eq_abs, norm_pow] using hbound t ht.le

private lemma isBigO_pow_raise {f : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ K * |t| ^ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ K * |t| ^ m := by
  rcases h with ⟨K, hK, hbound⟩
  refine ⟨K, hK, fun t ht => ?_⟩
  have hp : |t| ^ n ≤ |t| ^ m := pow_le_pow_of_le_one (abs_nonneg t) ht hmn
  exact (hbound t ht).trans (mul_le_mul_of_nonneg_left hp hK)

private lemma abs_pow_le_of_le_one {t : ℝ} (ht : |t| ≤ 1) {m n : ℕ} (hmn : n ≤ m) :
    |t| ^ m ≤ |t| ^ n :=
  pow_le_pow_of_le_one (abs_nonneg t) ht hmn

end Helpers

section BCHApproximationBounds

/-- Third-order BCH error bound for the local squared response at node `j`:
`|x_j²(t) - [exp(M₁ t + M₂ t²/2 + M₃ t³/12)]_{jj}| ≤ K * |t| ^ 4` for `|t| ≤ 1`
(Eqs. (4) and (8) of `arXiv:2506.14609v1`). -/
theorem exists_abs_localSquaredResponse_sub_bchLocalApprox_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |localSquaredResponse (A + Δ) j t - bchLocalApprox A Δ j t| ≤ K * |t| ^ 4 := by
  open scoped Matrix.Norms.Operator in
  rcases exists_norm_exp_mul_exp_sub_bch_le (A + Δ) (Aᵀ + Δᵀ) with ⟨K, hK, hbound⟩
  refine ⟨K, hK, fun t ht => ?_⟩
  have h1 : localSquaredResponse (A + Δ) j t =
      (NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ))) j j := by
    rw [localSquaredResponse_eq_exp_mul_transpose, Matrix.transpose_add]
  have h2 : bchLocalApprox A Δ j t =
      (NormedSpace.exp (t • ((A + Δ) + (Aᵀ + Δᵀ)) +
        (t ^ 2 / 2) • commutator (A + Δ) (Aᵀ + Δᵀ) +
        (t ^ 3 / 12) • commutator ((A + Δ) - (Aᵀ + Δᵀ))
          (commutator (A + Δ) (Aᵀ + Δᵀ)))) j j := by
    rw [bchLocalApprox_def, bchApproxMatrix_def, bchExponent_def,
      bchMat₁_eq_add_transpose hA, bchMat₃_eq_nested_commutator hA,
      commutator_add_transpose_eq hA]
  rw [h1, h2, ← Matrix.sub_apply, ← Real.norm_eq_abs]
  exact (Matrix.norm_apply_le_linfty_opNorm _ j j).trans (hbound t ht)

/-- Asymptotic `O(t⁴)` BCH local error bound (Eqs. (4) and (8) of `arXiv:2506.14609v1`). -/
theorem localSquaredResponse_sub_bchLocalApprox_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) :
    (fun t : ℝ => localSquaredResponse (A + Δ) j t - bchLocalApprox A Δ j t) =O[𝓝 0]
      (fun t : ℝ => t ^ 4) :=
  isBigO_nhds_zero_of_abs_le_one
    (exists_abs_localSquaredResponse_sub_bchLocalApprox_le hA Δ j)

/-- Fourth-order BCH trace error bound for the global squared response:
`|∑_j x_j²(t) - Tr[exp(M₁ t + M₂ t²/2 + M₃ t³/12)]| ≤ K * |t| ^ 5` for `|t| ≤ 1`
(Eq. (9) and Footnote [26] of `arXiv:2506.14609v1`). -/
theorem exists_abs_globalSquaredResponse_sub_bchGlobalApprox_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |globalSquaredResponse (A + Δ) t - bchGlobalApprox A Δ t| ≤ K * |t| ^ 5 := by
  rcases exists_abs_trace_exp_mul_exp_sub_bch_le (A + Δ) (Aᵀ + Δᵀ) with ⟨K, hK, hbound⟩
  refine ⟨K, hK, fun t ht => ?_⟩
  have h1 : globalSquaredResponse (A + Δ) t =
      Matrix.trace (NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ))) := by
    rw [globalSquaredResponse_eq_trace, Matrix.transpose_add]
  have h2 : bchGlobalApprox A Δ t =
      Matrix.trace (NormedSpace.exp (t • ((A + Δ) + (Aᵀ + Δᵀ)) +
        (t ^ 2 / 2) • commutator (A + Δ) (Aᵀ + Δᵀ) +
        (t ^ 3 / 12) • commutator ((A + Δ) - (Aᵀ + Δᵀ))
          (commutator (A + Δ) (Aᵀ + Δᵀ)))) := by
    rw [bchGlobalApprox_def, bchApproxMatrix_def, bchExponent_def,
      bchMat₁_eq_add_transpose hA, bchMat₃_eq_nested_commutator hA,
      commutator_add_transpose_eq hA]
  rw [h1, h2]
  exact hbound t ht

/-- Asymptotic `O(t⁵)` BCH global trace error bound
(Eq. (9) and Footnote [26] of `arXiv:2506.14609v1`). -/
theorem globalSquaredResponse_sub_bchGlobalApprox_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    (fun t : ℝ => globalSquaredResponse (A + Δ) t - bchGlobalApprox A Δ t) =O[𝓝 0]
      (fun t : ℝ => t ^ 5) :=
  isBigO_nhds_zero_of_abs_le_one
    (exists_abs_globalSquaredResponse_sub_bchGlobalApprox_le hA Δ)

end BCHApproximationBounds

section LocalShortTimeExpansion

/-- Third-order short-time Taylor polynomial of the nodal squared response `x_j²(t)`
(Eq. (11) of `arXiv:2506.14609v1`):
`1 + [M₁]_{jj} t + ([M₁²]_{jj} + [M₂]_{jj}) t² / 2`
`+ ([M₁³]_{jj} + 3[M₁ M₂]_{jj} + [M₃]_{jj}/2) t³ / 6`. -/
def localShortTimeApprox {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (j : V) (t : ℝ) : ℝ :=
  1 + bchMat₁ A Δ j j * t +
    ((bchMat₁ A Δ ^ 2) j j + bchMat₂ A Δ j j) * (t ^ 2 / 2) +
    ((bchMat₁ A Δ ^ 3) j j + 3 * (bchMat₁ A Δ * bchMat₂ A Δ) j j +
      (1 / 2 : ℝ) * bchMat₃ A Δ j j) * (t ^ 3 / 6)

theorem localShortTimeApprox_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (j : V) (t : ℝ) :
    localShortTimeApprox A Δ j t =
      1 + bchMat₁ A Δ j j * t +
        ((bchMat₁ A Δ ^ 2) j j + bchMat₂ A Δ j j) * (t ^ 2 / 2) +
        ((bchMat₁ A Δ ^ 3) j j + 3 * (bchMat₁ A Δ * bchMat₂ A Δ) j j +
          (1 / 2 : ℝ) * bchMat₃ A Δ j j) * (t ^ 3 / 6) := by
  unfold localShortTimeApprox; rfl

/-- When `A` is symmetric, `M₁` and `M₂` are symmetric, so `[M₂ M₁]_{jj} = [M₁ M₂]_{jj}`. -/
theorem bchMat₂_mul_bchMat₁_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) :
    (bchMat₂ A Δ * bchMat₁ A Δ) j j = (bchMat₁ A Δ * bchMat₂ A Δ) j j := by
  have h1 : (bchMat₁ A Δ)ᵀ = bchMat₁ A Δ := (bchMat₁_isSymm hA Δ).eq
  have h2 : (bchMat₂ A Δ)ᵀ = bchMat₂ A Δ := (bchMat₂_isSymm hA Δ).eq
  calc (bchMat₂ A Δ * bchMat₁ A Δ) j j
      = (bchMat₂ A Δ * bchMat₁ A Δ)ᵀ j j := (Matrix.transpose_apply _ j j).symm
    _ = (bchMat₁ A Δ * bchMat₂ A Δ) j j := by rw [Matrix.transpose_mul, h1, h2]

private lemma prodTaylor₄_diag_eq_localShortTimeApprox {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) (t : ℝ) :
    (prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j =
      localShortTimeApprox A Δ j t + (t ^ 4 / 24) * (prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ)) j j := by
  have hc1 : prodCoeff₁ (A + Δ) (Aᵀ + Δᵀ) = bchMat₁ A Δ := by
    rw [prodCoeff₁_def, bchMat₁_eq_add_transpose hA]
  have hc2 : prodCoeff₂ (A + Δ) (Aᵀ + Δᵀ) = bchMat₁ A Δ ^ 2 + bchMat₂ A Δ := by
    rw [← bch_coeff₂_eq, bchMat₁_eq_add_transpose hA, commutator_add_transpose_eq hA]
  have hc3 : prodCoeff₃ (A + Δ) (Aᵀ + Δᵀ) =
      bchMat₁ A Δ ^ 3 +
        (3 / 2 : ℝ) • (bchMat₁ A Δ * bchMat₂ A Δ + bchMat₂ A Δ * bchMat₁ A Δ) +
        (1 / 2 : ℝ) • bchMat₃ A Δ := by
    rw [← bch_coeff₃_eq, bchMat₁_eq_add_transpose hA, bchMat₃_eq_nested_commutator hA,
      commutator_add_transpose_eq hA]
  rw [prodTaylor₄_def, hc1, hc2, hc3, localShortTimeApprox_def]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
  rw [bchMat₂_mul_bchMat₁_diag_eq hA Δ j]
  ring

/-- Local short-time expansion (Eq. (11) of `arXiv:2506.14609v1`):
for symmetric `A`, `|x_j²(t) - localShortTimeApprox A Δ j t| ≤ K * |t| ^ 4` for `|t| ≤ 1`. -/
theorem exists_abs_localSquaredResponse_sub_localShortTimeApprox_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t| ≤ K * |t| ^ 4 := by
  open scoped Matrix.Norms.Operator in
  rcases exists_norm_exp_mul_exp_sub_prodTaylor₄_le (A + Δ) (Aᵀ + Δᵀ) with ⟨K₁, hK₁, hP⟩
  let C₄ : ℝ := |prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ) j j| / 24
  refine ⟨K₁ + C₄, by positivity, fun t ht => ?_⟩
  have h1 : localSquaredResponse (A + Δ) j t =
      (NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ))) j j := by
    rw [localSquaredResponse_eq_exp_mul_transpose, Matrix.transpose_add]
  have h2 := prodTaylor₄_diag_eq_localShortTimeApprox hA Δ j t
  have hdiff : localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t =
      ((NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
        prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j) +
      (t ^ 4 / 24) * prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ) j j := by
    rw [h1, Matrix.sub_apply, h2]
    ring
  have hp : |((NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
      prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j)| ≤ K₁ * |t| ^ 4 := by
    rw [← Real.norm_eq_abs]
    calc ‖(NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
            prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j‖
        ≤ ‖NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
            prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t‖ :=
          Matrix.norm_apply_le_linfty_opNorm _ j j
      _ ≤ K₁ * |t| ^ 5 := hP t ht
      _ ≤ K₁ * |t| ^ 4 :=
          mul_le_mul_of_nonneg_left (abs_pow_le_of_le_one ht (by omega : 4 ≤ 5)) hK₁
  have h4 : |(t ^ 4 / 24) * prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ) j j| = C₄ * |t| ^ 4 := by
    rw [abs_mul, abs_div, abs_pow, show |(24 : ℝ)| = 24 by norm_num]
    dsimp [C₄]
    ring
  rw [hdiff]
  calc |((NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
          prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j) +
        (t ^ 4 / 24) * prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ) j j|
      ≤ |((NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
          prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j)| +
        |(t ^ 4 / 24) * prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ) j j| := abs_add_le _ _
    _ ≤ (K₁ + C₄) * |t| ^ 4 := by linarith

/-- Asymptotic `O(t⁴)` local short-time expansion (Eq. (11) of `arXiv:2506.14609v1`). -/
theorem localSquaredResponse_sub_localShortTimeApprox_isBigO {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) :
    (fun t : ℝ => localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t) =O[𝓝 0]
      (fun t : ℝ => t ^ 4) :=
  isBigO_nhds_zero_of_abs_le_one
    (exists_abs_localSquaredResponse_sub_localShortTimeApprox_le hA Δ j)

/-- The third-order BCH approximation `bchLocalApprox` itself matches `localShortTimeApprox`
to `O(t⁴)` (connecting Eq. (8) directly to Eq. (11) of `arXiv:2506.14609v1`). -/
theorem exists_abs_bchLocalApprox_sub_localShortTimeApprox_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (j : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |bchLocalApprox A Δ j t - localShortTimeApprox A Δ j t| ≤ K * |t| ^ 4 := by
  rcases exists_abs_localSquaredResponse_sub_bchLocalApprox_le hA Δ j with ⟨K₁, hK₁, h1⟩
  rcases exists_abs_localSquaredResponse_sub_localShortTimeApprox_le hA Δ j with ⟨K₂, hK₂, h2⟩
  refine ⟨K₁ + K₂, by positivity, fun t ht => ?_⟩
  have hsplit : bchLocalApprox A Δ j t - localShortTimeApprox A Δ j t =
      (localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t) -
        (localSquaredResponse (A + Δ) j t - bchLocalApprox A Δ j t) := by
    ring
  rw [hsplit]
  calc |(localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t) -
        (localSquaredResponse (A + Δ) j t - bchLocalApprox A Δ j t)|
      ≤ |localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t| +
        |localSquaredResponse (A + Δ) j t - bchLocalApprox A Δ j t| := abs_sub _ _
    _ ≤ (K₁ + K₂) * |t| ^ 4 := by linarith [h1 t ht, h2 t ht]

/-- Perturbations `Δ₁, Δ₂` sharing the same symmetric part `Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ` agree at
zeroth and first order in `t` locally (`O(t²)` difference; Fig. S2 of `arXiv:2506.14609v1`). -/
theorem exists_abs_localSquaredResponse_sub_of_add_transpose_eq_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ₁ Δ₂ : Matrix V V ℝ}
    (hΔ : Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ) (j : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |localSquaredResponse (A + Δ₁) j t - localSquaredResponse (A + Δ₂) j t| ≤ K * |t| ^ 2 := by
  rcases isBigO_pow_raise (m := 2) (n := 4) (by omega)
    (exists_abs_localSquaredResponse_sub_localShortTimeApprox_le hA Δ₁ j) with ⟨K₁, hK₁, h1⟩
  rcases isBigO_pow_raise (m := 2) (n := 4) (by omega)
    (exists_abs_localSquaredResponse_sub_localShortTimeApprox_le hA Δ₂ j) with ⟨K₂, hK₂, h2⟩
  let c₂ : ℝ :=
    (((bchMat₁ A Δ₁ ^ 2) j j + bchMat₂ A Δ₁ j j) -
      ((bchMat₁ A Δ₂ ^ 2) j j + bchMat₂ A Δ₂ j j)) / 2
  let c₃ : ℝ :=
    (((bchMat₁ A Δ₁ ^ 3) j j + 3 * (bchMat₁ A Δ₁ * bchMat₂ A Δ₁) j j +
        (1 / 2 : ℝ) * bchMat₃ A Δ₁ j j) -
      ((bchMat₁ A Δ₂ ^ 3) j j + 3 * (bchMat₁ A Δ₂ * bchMat₂ A Δ₂) j j +
        (1 / 2 : ℝ) * bchMat₃ A Δ₂ j j)) / 6
  refine ⟨K₁ + K₂ + |c₂| + |c₃|, by positivity, fun t ht => ?_⟩
  have hm1 : bchMat₁ A Δ₁ = bchMat₁ A Δ₂ := bchMat₁_eq_of_add_transpose_eq A hΔ
  have hpoly : localShortTimeApprox A Δ₁ j t - localShortTimeApprox A Δ₂ j t =
      c₂ * t ^ 2 + c₃ * t ^ 3 := by
    simp only [localShortTimeApprox_def, hm1, c₂, c₃]
    ring
  have hsplit : localSquaredResponse (A + Δ₁) j t - localSquaredResponse (A + Δ₂) j t =
      (localSquaredResponse (A + Δ₁) j t - localShortTimeApprox A Δ₁ j t) -
        (localSquaredResponse (A + Δ₂) j t - localShortTimeApprox A Δ₂ j t) +
        (localShortTimeApprox A Δ₁ j t - localShortTimeApprox A Δ₂ j t) := by
    ring
  rw [hsplit, hpoly]
  have hc2 : |c₂ * t ^ 2| = |c₂| * |t| ^ 2 := by rw [abs_mul, abs_pow]
  have hc3 : |c₃ * t ^ 3| ≤ |c₃| * |t| ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (abs_pow_le_of_le_one ht (by omega : 2 ≤ 3)) (abs_nonneg c₃)
  have htri1 :
      |(localSquaredResponse (A + Δ₁) j t - localShortTimeApprox A Δ₁ j t) -
          (localSquaredResponse (A + Δ₂) j t - localShortTimeApprox A Δ₂ j t) +
        (c₂ * t ^ 2 + c₃ * t ^ 3)| ≤
      |localSquaredResponse (A + Δ₁) j t - localShortTimeApprox A Δ₁ j t| +
        |localSquaredResponse (A + Δ₂) j t - localShortTimeApprox A Δ₂ j t| +
        (|c₂ * t ^ 2| + |c₃ * t ^ 3|) := by
    calc _ ≤ |(localSquaredResponse (A + Δ₁) j t - localShortTimeApprox A Δ₁ j t) -
            (localSquaredResponse (A + Δ₂) j t - localShortTimeApprox A Δ₂ j t)| +
          |c₂ * t ^ 2 + c₃ * t ^ 3| := abs_add_le _ _
      _ ≤ (|localSquaredResponse (A + Δ₁) j t - localShortTimeApprox A Δ₁ j t| +
            |localSquaredResponse (A + Δ₂) j t - localShortTimeApprox A Δ₂ j t|) +
          (|c₂ * t ^ 2| + |c₃ * t ^ 3|) := add_le_add (abs_sub _ _) (abs_add_le _ _)
  linarith [h1 t ht, h2 t ht]

/-- Asymptotic `O(t²)` local invariance for perturbations with the same symmetric part. -/
theorem localSquaredResponse_sub_of_add_transpose_eq_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ₁ Δ₂ : Matrix V V ℝ} (hΔ : Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ)
    (j : V) :
    (fun t : ℝ => localSquaredResponse (A + Δ₁) j t - localSquaredResponse (A + Δ₂) j t) =O[𝓝 0]
      (fun t : ℝ => t ^ 2) :=
  isBigO_nhds_zero_of_abs_le_one
    (exists_abs_localSquaredResponse_sub_of_add_transpose_eq_le hA hΔ j)

/-- For a skew-symmetric perturbation `Δᵀ = -Δ`, the local response difference `d_j(t)` has no
linear term in `t` and matches `[M₂]_{jj} t²/2 + (3[M₁ M₂]_{jj} + [M₃]_{jj}/2) t³/6`
up to `O(t⁴)` (lines 145, 228, and Fig. 3(d) of `arXiv:2506.14609v1`). -/
theorem exists_abs_localResponseDiff_skewSymm_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) (j : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |localResponseDiff A Δ j t -
        (bchMat₂ A Δ j j * (t ^ 2 / 2) +
          (3 * (bchMat₁ A Δ * bchMat₂ A Δ) j j + (1 / 2 : ℝ) * bchMat₃ A Δ j j) *
            (t ^ 3 / 6))| ≤ K * |t| ^ 4 := by
  rcases exists_abs_localSquaredResponse_sub_localShortTimeApprox_le hA Δ j with ⟨K₁, hK₁, h1⟩
  rcases exists_abs_localSquaredResponse_sub_localShortTimeApprox_le hA (0 : Matrix V V ℝ) j with
    ⟨K₂, hK₂, h2⟩
  refine ⟨K₁ + K₂, by positivity, fun t ht => ?_⟩
  have hm1 : bchMat₁ A Δ = bchMat₁ A 0 := by
    rw [bchMat₁_skewSymm A hΔ, bchMat₁_def, Matrix.transpose_zero, add_zero, add_zero]
  have hm20 : bchMat₂ A 0 = 0 := by
    simp [bchMat₂_def, commutator_apply]
  have hm30 : bchMat₃ A 0 = 0 := by
    simp [bchMat₃_def, commutator_apply]
  have hpoly : localShortTimeApprox A Δ j t - localShortTimeApprox A 0 j t =
      bchMat₂ A Δ j j * (t ^ 2 / 2) +
        (3 * (bchMat₁ A Δ * bchMat₂ A Δ) j j + (1 / 2 : ℝ) * bchMat₃ A Δ j j) * (t ^ 3 / 6) := by
    simp only [localShortTimeApprox_def, hm1, hm20, hm30]
    simp only [Matrix.zero_apply, mul_zero, add_zero]
    ring
  have hdiff : localResponseDiff A Δ j t -
      (bchMat₂ A Δ j j * (t ^ 2 / 2) +
        (3 * (bchMat₁ A Δ * bchMat₂ A Δ) j j + (1 / 2 : ℝ) * bchMat₃ A Δ j j) * (t ^ 3 / 6)) =
      (localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t) -
        (localSquaredResponse (A + 0) j t - localShortTimeApprox A 0 j t) := by
    rw [localResponseDiff_def, ← hpoly, add_zero]
    ring
  rw [hdiff]
  calc |(localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t) -
        (localSquaredResponse (A + 0) j t - localShortTimeApprox A 0 j t)|
      ≤ |localSquaredResponse (A + Δ) j t - localShortTimeApprox A Δ j t| +
        |localSquaredResponse (A + 0) j t - localShortTimeApprox A 0 j t| := abs_sub _ _
    _ ≤ (K₁ + K₂) * |t| ^ 4 := by linarith [h1 t ht, h2 t ht]

/-- Asymptotic `O(t²)` bound for `localResponseDiff A Δ j t` when `Δ` is skew-symmetric. -/
theorem localResponseDiff_skewSymm_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) (j : V) :
    (fun t : ℝ => localResponseDiff A Δ j t) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  have hzero : Δ + Δᵀ = (0 : Matrix V V ℝ) + (0 : Matrix V V ℝ)ᵀ := by
    simp [hΔ]
  simpa [localResponseDiff_def] using
    localSquaredResponse_sub_of_add_transpose_eq_isBigO hA hzero j

end LocalShortTimeExpansion

section GlobalShortTimeExpansion

/-- Fourth-order short-time Taylor polynomial of the global squared response `∑_j x_j²(t)`
(Eq. (10) of `arXiv:2506.14609v1`):
`N + Tr[M₁] t + Tr[M₁²] t²/2 + Tr[M₁³] t³/6 + (Tr[M₁⁴] + 2 Tr[M₁ M₃] + 3 Tr[M₂²]) t⁴/24`. -/
def globalShortTimeApprox {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) : ℝ :=
  (Fintype.card V : ℝ) +
    Matrix.trace (bchMat₁ A Δ) * t +
    Matrix.trace (bchMat₁ A Δ ^ 2) * (t ^ 2 / 2) +
    Matrix.trace (bchMat₁ A Δ ^ 3) * (t ^ 3 / 6) +
    (Matrix.trace (bchMat₁ A Δ ^ 4) + 2 * Matrix.trace (bchMat₁ A Δ * bchMat₃ A Δ) +
      3 * Matrix.trace (bchMat₂ A Δ ^ 2)) * (t ^ 4 / 24)

theorem globalShortTimeApprox_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) :
    globalShortTimeApprox A Δ t =
      (Fintype.card V : ℝ) +
        Matrix.trace (bchMat₁ A Δ) * t +
        Matrix.trace (bchMat₁ A Δ ^ 2) * (t ^ 2 / 2) +
        Matrix.trace (bchMat₁ A Δ ^ 3) * (t ^ 3 / 6) +
        (Matrix.trace (bchMat₁ A Δ ^ 4) + 2 * Matrix.trace (bchMat₁ A Δ * bchMat₃ A Δ) +
          3 * Matrix.trace (bchMat₂ A Δ ^ 2)) * (t ^ 4 / 24) := by
  unfold globalShortTimeApprox; rfl

private lemma trace_prodTaylor₄_eq_globalShortTimeApprox {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) (t : ℝ) :
    Matrix.trace (prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) = globalShortTimeApprox A Δ t := by
  have hc1 : prodCoeff₁ (A + Δ) (Aᵀ + Δᵀ) = bchMat₁ A Δ := by
    rw [prodCoeff₁_def, bchMat₁_eq_add_transpose hA]
  have hc2 : prodCoeff₂ (A + Δ) (Aᵀ + Δᵀ) = bchMat₁ A Δ ^ 2 + bchMat₂ A Δ := by
    rw [← bch_coeff₂_eq, bchMat₁_eq_add_transpose hA, commutator_add_transpose_eq hA]
  have hc3 : prodCoeff₃ (A + Δ) (Aᵀ + Δᵀ) =
      bchMat₁ A Δ ^ 3 +
        (3 / 2 : ℝ) • (bchMat₁ A Δ * bchMat₂ A Δ + bchMat₂ A Δ * bchMat₁ A Δ) +
        (1 / 2 : ℝ) • bchMat₃ A Δ := by
    rw [← bch_coeff₃_eq, bchMat₁_eq_add_transpose hA, bchMat₃_eq_nested_commutator hA,
      commutator_add_transpose_eq hA]
  have htr4 : Matrix.trace (prodCoeff₄ (A + Δ) (Aᵀ + Δᵀ)) =
      Matrix.trace (bchMat₁ A Δ ^ 4) + 2 * Matrix.trace (bchMat₁ A Δ * bchMat₃ A Δ) +
        3 * Matrix.trace (bchMat₂ A Δ ^ 2) := by
    rw [← trace_bch_coeff₄_eq, bchMat₁_eq_add_transpose hA, bchMat₃_eq_nested_commutator hA,
      commutator_add_transpose_eq hA]
  have htr_m2m1 : Matrix.trace (bchMat₂ A Δ * bchMat₁ A Δ) = 0 := by
    rw [Matrix.trace_mul_comm, trace_bchMat₁_mul_bchMat₂ hA]
  rw [prodTaylor₄_def, hc1, hc2, hc3, globalShortTimeApprox_def]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card, smul_eq_mul]
  rw [trace_bchMat₂, trace_bchMat₃, trace_bchMat₁_mul_bchMat₂ hA, htr_m2m1, htr4]
  simp only [Finset.card_univ]
  ring

/-- Global short-time expansion (Eq. (10) of `arXiv:2506.14609v1`):
for symmetric `A`, `|∑_j x_j²(t) - globalShortTimeApprox A Δ t| ≤ K * |t| ^ 5` for `|t| ≤ 1`. -/
theorem exists_abs_globalSquaredResponse_sub_globalShortTimeApprox_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |globalSquaredResponse (A + Δ) t - globalShortTimeApprox A Δ t| ≤ K * |t| ^ 5 := by
  open scoped Matrix.Norms.Operator in
  rcases exists_norm_exp_mul_exp_sub_prodTaylor₄_le (A + Δ) (Aᵀ + Δᵀ) with ⟨K₁, hK₁, hP⟩
  refine ⟨(Fintype.card V : ℝ) * K₁, by positivity, fun t ht => ?_⟩
  have h1 : globalSquaredResponse (A + Δ) t =
      Matrix.trace (NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ))) := by
    rw [globalSquaredResponse_eq_trace, Matrix.transpose_add]
  have h2 := trace_prodTaylor₄_eq_globalShortTimeApprox hA Δ t
  rw [h1, ← h2, ← Matrix.trace_sub, Matrix.trace]
  calc |∑ j : V, (NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
          prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j|
      ≤ ∑ j : V, |(NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) -
          prodTaylor₄ (A + Δ) (Aᵀ + Δᵀ) t) j j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : V, K₁ * |t| ^ 5 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Real.norm_eq_abs]
        exact (Matrix.norm_apply_le_linfty_opNorm _ j j).trans (hP t ht)
    _ = (Fintype.card V : ℝ) * K₁ * |t| ^ 5 := by simp [mul_assoc]

/-- Asymptotic `O(t⁵)` global short-time expansion (Eq. (10) of `arXiv:2506.14609v1`). -/
theorem globalSquaredResponse_sub_globalShortTimeApprox_isBigO {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    (fun t : ℝ => globalSquaredResponse (A + Δ) t - globalShortTimeApprox A Δ t) =O[𝓝 0]
      (fun t : ℝ => t ^ 5) :=
  isBigO_nhds_zero_of_abs_le_one
    (exists_abs_globalSquaredResponse_sub_globalShortTimeApprox_le hA Δ)

/-- The third-order BCH trace approximation `bchGlobalApprox` agrees with `globalShortTimeApprox`
to `O(t⁵)` (connecting Eq. (9) directly to Eq. (10) of `arXiv:2506.14609v1`). -/
theorem exists_abs_bchGlobalApprox_sub_globalShortTimeApprox_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |bchGlobalApprox A Δ t - globalShortTimeApprox A Δ t| ≤ K * |t| ^ 5 := by
  rcases exists_abs_globalSquaredResponse_sub_bchGlobalApprox_le hA Δ with ⟨K₁, hK₁, h1⟩
  rcases exists_abs_globalSquaredResponse_sub_globalShortTimeApprox_le hA Δ with ⟨K₂, hK₂, h2⟩
  refine ⟨K₁ + K₂, by positivity, fun t ht => ?_⟩
  have hsplit : bchGlobalApprox A Δ t - globalShortTimeApprox A Δ t =
      (globalSquaredResponse (A + Δ) t - globalShortTimeApprox A Δ t) -
        (globalSquaredResponse (A + Δ) t - bchGlobalApprox A Δ t) := by
    ring
  rw [hsplit]
  calc |(globalSquaredResponse (A + Δ) t - globalShortTimeApprox A Δ t) -
        (globalSquaredResponse (A + Δ) t - bchGlobalApprox A Δ t)|
      ≤ |globalSquaredResponse (A + Δ) t - globalShortTimeApprox A Δ t| +
        |globalSquaredResponse (A + Δ) t - bchGlobalApprox A Δ t| := abs_sub _ _
    _ ≤ (K₁ + K₂) * |t| ^ 5 := by linarith [h1 t ht, h2 t ht]

/-- Perturbations `Δ₁, Δ₂` with the same symmetric part `Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ` share identical
global Taylor coefficients through order `t³`, differing only at order `t⁴` via
`(2 Tr[M₁ M₃] + 3 Tr[M₂²]) t⁴ / 24` up to `O(t⁵)` (lines 190–209 of `arXiv:2506.14609v1`). -/
theorem exists_abs_globalSquaredResponse_sub_of_add_transpose_eq_le {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ₁ Δ₂ : Matrix V V ℝ}
    (hΔ : Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t -
        ((2 * Matrix.trace (bchMat₁ A Δ₁ * bchMat₃ A Δ₁) + 3 * Matrix.trace (bchMat₂ A Δ₁ ^ 2)) -
          (2 * Matrix.trace (bchMat₁ A Δ₂ * bchMat₃ A Δ₂) +
            3 * Matrix.trace (bchMat₂ A Δ₂ ^ 2))) * (t ^ 4 / 24)| ≤ K * |t| ^ 5 := by
  rcases exists_abs_globalSquaredResponse_sub_globalShortTimeApprox_le hA Δ₁ with ⟨K₁, hK₁, h1⟩
  rcases exists_abs_globalSquaredResponse_sub_globalShortTimeApprox_le hA Δ₂ with ⟨K₂, hK₂, h2⟩
  refine ⟨K₁ + K₂, by positivity, fun t ht => ?_⟩
  have hm1 : bchMat₁ A Δ₁ = bchMat₁ A Δ₂ := bchMat₁_eq_of_add_transpose_eq A hΔ
  have hpoly : globalShortTimeApprox A Δ₁ t - globalShortTimeApprox A Δ₂ t =
      ((2 * Matrix.trace (bchMat₁ A Δ₁ * bchMat₃ A Δ₁) + 3 * Matrix.trace (bchMat₂ A Δ₁ ^ 2)) -
        (2 * Matrix.trace (bchMat₁ A Δ₂ * bchMat₃ A Δ₂) +
          3 * Matrix.trace (bchMat₂ A Δ₂ ^ 2))) * (t ^ 4 / 24) := by
    simp only [globalShortTimeApprox_def, hm1]
    ring
  have hsplit : globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t -
      ((2 * Matrix.trace (bchMat₁ A Δ₁ * bchMat₃ A Δ₁) + 3 * Matrix.trace (bchMat₂ A Δ₁ ^ 2)) -
        (2 * Matrix.trace (bchMat₁ A Δ₂ * bchMat₃ A Δ₂) +
          3 * Matrix.trace (bchMat₂ A Δ₂ ^ 2))) * (t ^ 4 / 24) =
      (globalSquaredResponse (A + Δ₁) t - globalShortTimeApprox A Δ₁ t) -
        (globalSquaredResponse (A + Δ₂) t - globalShortTimeApprox A Δ₂ t) := by
    rw [← hpoly]
    ring
  rw [hsplit]
  calc |(globalSquaredResponse (A + Δ₁) t - globalShortTimeApprox A Δ₁ t) -
        (globalSquaredResponse (A + Δ₂) t - globalShortTimeApprox A Δ₂ t)|
      ≤ |globalSquaredResponse (A + Δ₁) t - globalShortTimeApprox A Δ₁ t| +
        |globalSquaredResponse (A + Δ₂) t - globalShortTimeApprox A Δ₂ t| := abs_sub _ _
    _ ≤ (K₁ + K₂) * |t| ^ 5 := by linarith [h1 t ht, h2 t ht]

/-- Asymptotic `O(t⁴)` global invariance for perturbations with the same symmetric part. -/
theorem globalSquaredResponse_sub_of_add_transpose_eq_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ₁ Δ₂ : Matrix V V ℝ} (hΔ : Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ) :
    (fun t : ℝ => globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t) =O[𝓝 0]
      (fun t : ℝ => t ^ 4) := by
  rcases exists_abs_globalSquaredResponse_sub_of_add_transpose_eq_le hA hΔ with ⟨K, hK, hbound⟩
  let C₄ : ℝ :=
    |((2 * Matrix.trace (bchMat₁ A Δ₁ * bchMat₃ A Δ₁) + 3 * Matrix.trace (bchMat₂ A Δ₁ ^ 2)) -
      (2 * Matrix.trace (bchMat₁ A Δ₂ * bchMat₃ A Δ₂) +
        3 * Matrix.trace (bchMat₂ A Δ₂ ^ 2)))| / 24
  refine isBigO_nhds_zero_of_abs_le_one ⟨K + C₄, by positivity, fun t ht => ?_⟩
  let d₄ : ℝ :=
    (2 * Matrix.trace (bchMat₁ A Δ₁ * bchMat₃ A Δ₁) + 3 * Matrix.trace (bchMat₂ A Δ₁ ^ 2)) -
      (2 * Matrix.trace (bchMat₁ A Δ₂ * bchMat₃ A Δ₂) + 3 * Matrix.trace (bchMat₂ A Δ₂ ^ 2))
  have hsplit : globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t =
      (globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t -
        d₄ * (t ^ 4 / 24)) + d₄ * (t ^ 4 / 24) := by
    ring
  have hb4 : |globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t -
      d₄ * (t ^ 4 / 24)| ≤ K * |t| ^ 4 :=
    (hbound t ht).trans (mul_le_mul_of_nonneg_left (abs_pow_le_of_le_one ht (by omega)) hK)
  have hd4 : |d₄ * (t ^ 4 / 24)| = C₄ * |t| ^ 4 := by
    rw [abs_mul, abs_div, abs_pow, show |(24 : ℝ)| = 24 by norm_num]
    dsimp [C₄, d₄]
    ring
  rw [hsplit]
  calc |(globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t -
          d₄ * (t ^ 4 / 24)) + d₄ * (t ^ 4 / 24)|
      ≤ |globalSquaredResponse (A + Δ₁) t - globalSquaredResponse (A + Δ₂) t -
          d₄ * (t ^ 4 / 24)| + |d₄ * (t ^ 4 / 24)| := abs_add_le _ _
    _ ≤ (K + C₄) * |t| ^ 4 := by linarith

/-- When `Δ` is skew-symmetric (`Δᵀ = -Δ`), `Tr[M₁ M₃] = -2 Tr[M₂²]`. -/
theorem trace_bchMat₁_mul_bchMat₃_skewSymm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    Matrix.trace (bchMat₁ A Δ * bchMat₃ A Δ) = -2 * Matrix.trace (bchMat₂ A Δ ^ 2) := by
  have hM₁ : bchMat₁ A Δ = (2 : ℝ) • A := bchMat₁_skewSymm A hΔ
  have hM₂ : bchMat₂ A Δ = (-2 : ℝ) • commutator A Δ := bchMat₂_skewSymm A hΔ
  have hM₃ : bchMat₃ A Δ = (2 : ℝ) • (Δ * bchMat₂ A Δ - bchMat₂ A Δ * Δ) := by
    rw [bchMat₃_def, hΔ, commutator_apply]
    simp only [sub_neg_eq_add, ← two_smul ℝ, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [hM₁, hM₃, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul, smul_eq_mul]
  have hcyc : Matrix.trace (A * (bchMat₂ A Δ * Δ)) = Matrix.trace ((Δ * A) * bchMat₂ A Δ) := by
    calc Matrix.trace (A * (bchMat₂ A Δ * Δ))
        = Matrix.trace ((A * bchMat₂ A Δ) * Δ) := by simp only [mul_assoc]
      _ = Matrix.trace ((Δ * A) * bchMat₂ A Δ) := Matrix.trace_mul_cycle A (bchMat₂ A Δ) Δ
  rw [← mul_assoc A Δ (bchMat₂ A Δ), hcyc, ← Matrix.trace_sub, ← Matrix.sub_mul,
    ← commutator_apply]
  have hcomm : commutator A Δ = (-1 / 2 : ℝ) • bchMat₂ A Δ := by
    rw [hM₂, smul_smul]
    norm_num
  rw [hcomm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sq]
  ring

/-- When `Δ` is skew-symmetric (`Δᵀ = -Δ`), the fourth-order global trace coefficient satisfies
`2 Tr[M₁ M₃] + 3 Tr[M₂²] = -Tr[M₂²]`. -/
theorem four_order_trace_coeff_skewSymm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    2 * Matrix.trace (bchMat₁ A Δ * bchMat₃ A Δ) + 3 * Matrix.trace (bchMat₂ A Δ ^ 2) =
      -Matrix.trace (bchMat₂ A Δ ^ 2) := by
  rw [trace_bchMat₁_mul_bchMat₃_skewSymm A hΔ]
  ring

/-- For a skew-symmetric perturbation `Δᵀ = -Δ`, the global response difference `∑_j d_j(t)`
equals `(2 Tr[M₁ M₃] + 3 Tr[M₂²]) t⁴ / 24 = -Tr[M₂²] t⁴ / 24` up to `O(t⁵)`
(line 209, line 232, and Fig. 3(b) of `arXiv:2506.14609v1`). -/
theorem exists_abs_globalResponseDiff_skewSymm_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |globalResponseDiff A Δ t -
        (2 * Matrix.trace (bchMat₁ A Δ * bchMat₃ A Δ) + 3 * Matrix.trace (bchMat₂ A Δ ^ 2)) *
          (t ^ 4 / 24)| ≤ K * |t| ^ 5 := by
  have h0 : Δ + Δᵀ = (0 : Matrix V V ℝ) + (0 : Matrix V V ℝ)ᵀ := by simp [hΔ]
  rcases exists_abs_globalSquaredResponse_sub_of_add_transpose_eq_le hA h0 with ⟨K, hK, hbound⟩
  refine ⟨K, hK, fun t ht => ?_⟩
  have hm20 : bchMat₂ A 0 = 0 := by simp [bchMat₂_def, commutator_apply]
  have hm30 : bchMat₃ A 0 = 0 := by simp [bchMat₃_def, commutator_apply]
  have hb := hbound t ht
  simp only [hm20, hm30, Matrix.trace_zero, mul_zero, zero_pow (by omega : 2 ≠ 0),
    add_zero, sub_zero] at hb
  simpa only [globalResponseDiff_def, add_zero] using hb

/-- Asymptotic `O(t⁴)` bound for the global response difference `∑_j d_j(t)` under a
skew-symmetric perturbation `Δᵀ = -Δ`. -/
theorem globalResponseDiff_skewSymm_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    (fun t : ℝ => globalResponseDiff A Δ t) =O[𝓝 0] (fun t : ℝ => t ^ 4) := by
  have h0 : Δ + Δᵀ = (0 : Matrix V V ℝ) + (0 : Matrix V V ℝ)ᵀ := by simp [hΔ]
  simpa only [globalResponseDiff_def, add_zero] using
    globalSquaredResponse_sub_of_add_transpose_eq_isBigO hA h0

/-- For a symmetric matrix `A` and non-commuting skew-symmetric perturbation `Δᵀ = -Δ`
(`[A, Δ] ≠ 0`), we have `0 < Tr[M₂²]`, and consequently the global squared response strictly
decreases relative to the unperturbed network (`globalResponseDiff A Δ t < 0`) for all
sufficiently small nonzero `t`. -/
theorem globalResponseDiff_skewSymm_neg_near_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ)
    (hcomm : commutator A Δ ≠ 0) :
    0 < Matrix.trace (bchMat₂ A Δ ^ 2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → globalResponseDiff A Δ t < 0 := by
  have hM₂_symm : (bchMat₂ A Δ)ᵀ = bchMat₂ A Δ := (bchMat₂_isSymm hA Δ).eq
  have hM₂_ne : bchMat₂ A Δ ≠ 0 := by
    rw [bchMat₂_skewSymm A hΔ]
    intro hz
    apply hcomm
    have h1 := congr_arg ((-1 / 2 : ℝ) • ·) hz
    rw [smul_smul, show (-1 / 2 : ℝ) * -2 = 1 by norm_num, one_smul] at h1
    simpa using h1
  have htr_eq : Matrix.trace (bchMat₂ A Δ ^ 2) =
      ∑ i : V, ∑ k : V, (bchMat₂ A Δ i k) ^ 2 := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have hk : bchMat₂ A Δ k i = bchMat₂ A Δ i k := by
      have := congr_fun (congr_fun hM₂_symm k) i
      simpa [Matrix.transpose_apply] using this.symm
    rw [hk, sq]
  have hex_ne : ∃ p : V × V, bchMat₂ A Δ p.1 p.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hM₂_ne
    ext i k
    exact h (i, k)
  rcases hex_ne with ⟨⟨i₀, k₀⟩, hik⟩
  have htr_pos : 0 < Matrix.trace (bchMat₂ A Δ ^ 2) := by
    rw [htr_eq]
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hik) ?_
    calc (bchMat₂ A Δ i₀ k₀) ^ 2
        ≤ ∑ k : V, (bchMat₂ A Δ i₀ k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ k₀)
      _ ≤ ∑ i : V, ∑ k : V, (bchMat₂ A Δ i k) ^ 2 :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
            (Finset.mem_univ i₀)
  refine ⟨htr_pos, ?_⟩
  rcases exists_abs_globalResponseDiff_skewSymm_le hA hΔ with ⟨K, hK, hbound⟩
  rw [four_order_trace_coeff_skewSymm A hΔ] at hbound
  let c : ℝ := Matrix.trace (bchMat₂ A Δ ^ 2) / 24
  have hc : 0 < c := by dsimp [c]; positivity
  by_cases hK0 : K = 0
  · refine ⟨1, one_pos, fun t ht0 ht1 => ?_⟩
    have hb := hbound t ht1.le
    rw [hK0, zero_mul, abs_nonpos_iff, sub_eq_zero] at hb
    have ht4 : 0 < t ^ 4 := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      calc 0 < t ^ 2 * t ^ 2 := mul_pos ht2 ht2
        _ = t ^ 4 := by ring
    have heq : globalResponseDiff A Δ t = -(c * t ^ 4) := by
      rw [hb]
      dsimp [c]
      ring
    rw [heq]
    linarith [mul_pos hc ht4]
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    let δ : ℝ := min 1 (c / (2 * K))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    refine ⟨δ, hδ_pos, fun t ht0 htδ => ?_⟩
    have ht1 : |t| ≤ 1 := htδ.le.trans (min_le_left _ _)
    have ht_lt : |t| < c / (2 * K) := lt_of_lt_of_le htδ (min_le_right _ _)
    have hb := hbound t ht1
    have hupper : globalResponseDiff A Δ t ≤ -(c * t ^ 4) + K * |t| ^ 5 := by
      have h1 := (abs_le.mp hb).2
      have hc_eq : -Matrix.trace (bchMat₂ A Δ ^ 2) * (t ^ 4 / 24) = -(c * t ^ 4) := by
        dsimp [c]; ring
      linarith
    have hKt : K * |t| < c / 2 := by
      have := mul_lt_mul_of_pos_left ht_lt hK_pos
      calc K * |t| < K * (c / (2 * K)) := this
        _ = c / 2 := by field_simp
    have ht4_pos : 0 < t ^ 4 := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      calc 0 < t ^ 2 * t ^ 2 := mul_pos ht2 ht2
        _ = t ^ 4 := by ring
    have ht4_abs : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring
    have hrem : K * |t| ^ 5 ≤ (c / 2) * t ^ 4 := by
      calc K * |t| ^ 5 = (K * |t|) * |t| ^ 4 := by ring
        _ = (K * |t|) * t ^ 4 := by rw [ht4_abs]
        _ ≤ (c / 2) * t ^ 4 := mul_le_mul_of_nonneg_right hKt.le ht4_pos.le
    linarith [mul_pos (half_pos hc) ht4_pos]

end GlobalShortTimeExpansion

end Papers.arxiv_2506_14609

end
