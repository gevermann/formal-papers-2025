module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2510_18486.SoutheastPerturbation

import PaperLib.Analysis.Matrix.SubmatrixSingularValues
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Conceivable Applications: Spectral Clustering

This module formalizes the spectral clustering and graph Laplacian perturbation application
discussed in Section 5 (`arXiv:2510.18486v1`,
lines 908–934), generalizing Section 5's `d`-regular graph remark to arbitrary finite simple
graphs `G : SimpleGraph V`:

- Hermiticity and positive semidefiniteness of `G.lapMatrix ℝ`, and equality between connected
  components and zero-eigenvalue multiplicity (`card_connectedComponent_eq_card_eigenvalues_zero`,
  `card_connectedComponent_eq_card_eigenvalues₀_zero`).
- Ky Fan / Rayleigh trace minimization `min_{Uᵀ U = I_k} Tr(Uᵀ L U) = ∑_{i=0}^{k-1} λ_{n-1-i}`
  (`sum_smallest_eigenvalues₀_le_trace_transpose_mul_lapMatrix_mul`,
  `isLeast_trace_transpose_mul_lapMatrix_mul`), and vanishing criterion
  `sum_smallest_eigenvalues₀_lapMatrix_eq_zero_iff`.
- Algebraic connectivity / spectral gap `laplacianSpectralGap G`, connectivity equivalence
  `0 < laplacianSpectralGap G hV ↔ G.Connected`, and Weyl's `2 * ‖L' - L‖` stability bound
  (`abs_laplacianSpectralGap_sub_le_two_mul_l2_opNorm`).
- Minimum spectral-norm perturbation distance to geometric nullity `≥ k` over **all** (not
  necessarily Hermitian) matrices `L'` (`isLeast_l2_opNorm_sub_of_finrank_ker_ge`,
  `isLeast_l2_opNorm_sub_lapMatrix_of_finrank_ker_ge`), contrasted with algebraic zero multiplicity
  `X ^ k ∣ L'.charpoly` (`singularValues_shiftedPencil_lam_zero_le_l2_opNorm_sub` and the `K₄`
  non-Hermitian strict gap `exists_lapMatrix_algebraic_zero_norm_lt_eigenvalues₀`).
- Direct southeast-perturbation tie-ins (`optimalSoutheastPerturb_lapMatrix_algebraic_zero` and
  `optimalSoutheastPerturb_lapMatrix_two_target`) for prescribing zero multiplicity `k` or a target
  eigenvalue gap `{0, δ}` on a partitioned Laplacian matrix (lines 929–931).

## Main declarations

- `Papers.arxiv_2510_18486.isHermitian_lapMatrix`,
  `Papers.arxiv_2510_18486.posSemidef_lapMatrix`,
  `Papers.arxiv_2510_18486.card_connectedComponent_eq_card_eigenvalues_zero`,
  `Papers.arxiv_2510_18486.card_connectedComponent_eq_card_eigenvalues₀_zero`,
  `Papers.arxiv_2510_18486.isLeast_trace_transpose_mul_lapMatrix_mul`,
  `Papers.arxiv_2510_18486.laplacianSpectralGap_pos_iff_connected`,
  `Papers.arxiv_2510_18486.abs_laplacianSpectralGap_sub_le_two_mul_l2_opNorm`,
  `Papers.arxiv_2510_18486.isLeast_l2_opNorm_sub_of_finrank_ker_ge`,
  `Papers.arxiv_2510_18486.isLeast_l2_opNorm_sub_lapMatrix_of_finrank_ker_ge`,
  `Papers.arxiv_2510_18486.singularValues_shiftedPencil_lam_zero_le_l2_opNorm_sub`,
  `Papers.arxiv_2510_18486.exists_lapMatrix_algebraic_zero_norm_lt_eigenvalues₀`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_lapMatrix_algebraic_zero`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_lapMatrix_two_target`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Section 5 (`\label{spectra}`, lines 908–934).

## Formalization Notes

None.
-/

public section

open Matrix Polynomial Module WithLp SimpleGraph
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2510_18486

section SpectralClustering

private lemma bessel_sum_sq_repr_le_one {V : Type*} [Fintype V] {n k : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V))
    (u : Fin k → EuclideanSpace ℝ V)
    (hu : Orthonormal ℝ u) (j : Fin n) :
    ∑ r : Fin k, (b.repr (u r) j) ^ 2 ≤ 1 := by
  classical
  let c : Fin k → ℝ := fun r ↦ b.repr (u r) j
  let w : EuclideanSpace ℝ V := ∑ r : Fin k, c r • u r
  have hc_inner (r : Fin k) : ⟪b j, u r⟫_ℝ = c r :=
    (b.repr_apply_apply (u r) j).symm
  have hbw : ⟪b j, w⟫_ℝ = ∑ r : Fin k, (c r) ^ 2 := by
    simp only [w, inner_sum, inner_smul_right, hc_inner, sq]
  have hww : ⟪w, w⟫_ℝ = ∑ r : Fin k, (c r) ^ 2 := by
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · rw [real_inner_self_eq_norm_sq, hu.1 r, one_pow, mul_one, sq]
    · intro r' _ hr'
      rw [hu.2 hr', mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  have hnonneg : 0 ≤ ⟪b j - w, b j - w⟫_ℝ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (b j) w,
    real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, hbw, hww] at hnonneg
  linarith

private lemma kyFan_bottom_sum_le_of_weights {n k : ℕ} (hk : k ≤ n)
    {lam : Fin n → ℝ} (hlam : Antitone lam)
    {s : Fin n → ℝ} (hs_nonneg : ∀ j, 0 ≤ s j) (hs_le_one : ∀ j, s j ≤ 1)
    (hs_sum : ∑ j : Fin n, s j = (k : ℝ)) :
    ∑ i : Fin k, lam ⟨n - 1 - i.1, by omega⟩ ≤ ∑ j : Fin n, lam j * s j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero] at hs_sum ⊢
    have hs_zero : ∀ j ∈ (Finset.univ : Finset (Fin n)), s j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hs_nonneg j)).mp hs_sum
    have hprod_zero : ∑ j : Fin n, lam j * s j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hs_zero j hj, mul_zero]
    linarith
  · let m : Fin n := ⟨n - k, by omega⟩
    let τ : ℝ := lam m
    let S_top : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < n - k
    let S_bot : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1
    have hdisj : Disjoint S_top S_bot := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [S_top, S_bot, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
    have hunion : S_top ∪ S_bot = Finset.univ := by
      ext j
      simp only [S_top, S_bot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have hsplit_diff : ∑ j : Fin n, (lam j - τ) * s j =
        (∑ j ∈ S_top, (lam j - τ) * s j) + (∑ j ∈ S_bot, (lam j - τ) * s j) := by
      rw [← Finset.sum_union hdisj, hunion]
    have htop_nonneg : 0 ≤ ∑ j ∈ S_top, (lam j - τ) * s j := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : j ≤ m := Fin.mk_le_mk.mpr (show j.1 ≤ n - k by omega)
      have hlam_ge : τ ≤ lam j := hlam hle
      exact mul_nonneg (sub_nonneg.mpr hlam_ge) (hs_nonneg j)
    have hbot_ge : ∑ j ∈ S_bot, (lam j - τ) ≤ ∑ j ∈ S_bot, (lam j - τ) * s j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hge : m ≤ j := Fin.mk_le_mk.mpr (show n - k ≤ j.1 by omega)
      have hlam_le : lam j ≤ τ := hlam hge
      have hdiff_nonpos : lam j - τ ≤ 0 := sub_nonpos.mpr hlam_le
      nlinarith [hs_le_one j]
    have hcard_bot : S_bot.card = k := by
      let f : Fin k → Fin n := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
        have hv : n - 1 - i₁.1 = n - 1 - i₂.1 := congrArg Fin.val h
        ext; omega
      have hS_eq : S_bot = Finset.univ.image f := by
        ext j
        simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hj
          refine ⟨⟨n - 1 - j.1, by omega⟩, ?_⟩
          ext; dsimp; omega
        · rintro ⟨i, rfl⟩
          dsimp; omega
      rw [hS_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hsum_bot_eq : ∑ j ∈ S_bot, lam j = ∑ i : Fin k, lam ⟨n - 1 - i.1, by omega⟩ := by
      let f : Fin k → Fin n := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
        have hv : n - 1 - i₁.1 = n - 1 - i₂.1 := congrArg Fin.val h
        ext; omega
      have hS_eq : S_bot = Finset.univ.image f := by
        ext j
        simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hj
          refine ⟨⟨n - 1 - j.1, by omega⟩, ?_⟩
          ext; dsimp; omega
        · rintro ⟨i, rfl⟩
          dsimp; omega
      rw [hS_eq, Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
    have htau_cancel : ∑ j : Fin n, τ * s j = ∑ j ∈ S_bot, τ := by
      rw [← Finset.mul_sum, hs_sum, Finset.sum_const, hcard_bot, nsmul_eq_mul, mul_comm]
    have hdiff_total : ∑ j ∈ S_bot, (lam j - τ) ≤ ∑ j : Fin n, (lam j - τ) * s j := by
      linarith
    rw [Finset.sum_sub_distrib, hsum_bot_eq] at hdiff_total
    have hexpand : ∑ j : Fin n, (lam j - τ) * s j =
        (∑ j : Fin n, lam j * s j) - ∑ j : Fin n, τ * s j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real combinatorial Laplacian `L = D - A` of a finite simple graph `G` is Hermitian. -/
theorem isHermitian_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian :=
  SimpleGraph.isHermitian_lapMatrix ℝ G

/-- The real combinatorial Laplacian `L = D - A` of a finite simple graph `G` is positive
semidefinite (`xᵀ L x = ∑_{u ~ v} (x u - x v)^2 ≥ 0`). -/
theorem posSemidef_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).PosSemidef :=
  SimpleGraph.posSemidef_lapMatrix ℝ G

/-- Every eigenvalue of `G.lapMatrix ℝ` (indexed by `V`) is nonnegative. -/
theorem eigenvalues_lapMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 ≤ (isHermitian_lapMatrix G).eigenvalues v :=
  (posSemidef_lapMatrix G).eigenvalues_nonneg v

/-- Every ordered eigenvalue of `G.lapMatrix ℝ` (indexed antitonely by `Fin (Fintype.card V)`)
is nonnegative. -/
theorem eigenvalues₀_lapMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    0 ≤ (isHermitian_lapMatrix G).eigenvalues₀ i := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have h := eigenvalues_lapMatrix_nonneg G (e i)
  simpa [Matrix.IsHermitian.eigenvalues, e] using h

/-- **Connected components = zero-eigenvalue multiplicity (`[spectra, Proposition 1.3.7]`,
vertex-indexed form).**
The number of connected components of `G` equals the multiplicity of `0` as an eigenvalue of
`G.lapMatrix ℝ`. -/
theorem card_connectedComponent_eq_card_eigenvalues_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card G.ConnectedComponent =
      Fintype.card { v : V // (isHermitian_lapMatrix G).eigenvalues v = 0 } := by
  classical
  let p : V → Prop := fun v ↦ (isHermitian_lapMatrix G).eigenvalues v = 0
  have hcc := G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
  have hrn := (G.lapMatrix ℝ).toLin'.finrank_range_add_finrank_ker
  change (G.lapMatrix ℝ).rank + Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') = _ at hrn
  rw [(isHermitian_lapMatrix G).rank_eq_card_non_zero_eigs,
    Module.finrank_fintype_fun_eq_card, ← hcc] at hrn
  have hcompl : Fintype.card { v : V // ¬ p v } =
      Fintype.card V - Fintype.card { v : V // p v } :=
    Fintype.card_subtype_compl p
  have hle : Fintype.card { v : V // p v } ≤ Fintype.card V := Fintype.card_subtype_le p
  change Fintype.card { v : V // ¬ p v } + Fintype.card G.ConnectedComponent = Fintype.card V at hrn
  change Fintype.card G.ConnectedComponent = Fintype.card { v : V // p v }
  omega

/-- **Connected components = zero-eigenvalue multiplicity (`[spectra, Proposition 1.3.7]`,
ordered-index form).** -/
theorem card_connectedComponent_eq_card_eigenvalues₀_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card G.ConnectedComponent =
      Fintype.card
        { i : Fin (Fintype.card V) // (isHermitian_lapMatrix G).eigenvalues₀ i = 0 } := by
  rw [card_connectedComponent_eq_card_eigenvalues_zero G]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine Fintype.card_congr ?_
  refine
    { toFun := fun v ↦ ⟨e.symm v.1, by simpa [Matrix.IsHermitian.eigenvalues, e] using v.2⟩
      invFun := fun i ↦ ⟨e i.1, by simpa [Matrix.IsHermitian.eigenvalues, e] using i.2⟩
      left_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
      right_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.1) }

/-- **Rayleigh trace lower bound for graph Laplacian (`min_{Uᵀ U = I_k} Tr(Uᵀ L U)`).**
For any `k ≤ Fintype.card V` and any `U : Matrix V (Fin k) ℝ` with orthonormal columns
(`Uᵀ * U = 1`), the trace `Tr(Uᵀ * G.lapMatrix ℝ * U)` is at least the sum of the `k` smallest
eigenvalues of `G.lapMatrix ℝ`. -/
theorem sum_smallest_eigenvalues₀_le_trace_transpose_mul_lapMatrix_mul
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V)
    (U : Matrix V (Fin k) ℝ) (hU : Uᵀ * U = 1) :
    ∑ i : Fin k, (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1 - i.1, by omega⟩ ≤
      Matrix.trace (Uᵀ * G.lapMatrix ℝ * U) := by
  let hG := isHermitian_lapMatrix G
  let n := Fintype.card V
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    hG.eigenvectorBasis.reindex e.symm
  let L_lin : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := (G.lapMatrix ℝ).toEuclideanLin
  have hb_eig (j : Fin n) : L_lin (b j) = (hG.eigenvalues₀ j : ℝ) • b j := by
    ext v
    have hmv := hG.mulVec_eigenvectorBasis (e j)
    have heig : hG.eigenvalues (e j) = hG.eigenvalues₀ j := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hb_eq : (b j : EuclideanSpace ℝ V) = hG.eigenvectorBasis (e j) := by
      simp [b, e]
    change ((G.lapMatrix ℝ) *ᵥ ⇑(b j)) v = hG.eigenvalues₀ j * (b j v)
    rw [hb_eq, hmv, heig]
    rfl
  let u : Fin k → EuclideanSpace ℝ V := fun r ↦ toLp 2 fun v ↦ U v r
  have hu_ortho : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro r₁ r₂
    have hentry : (Uᵀ * U) r₁ r₂ = (1 : Matrix (Fin k) (Fin k) ℝ) r₁ r₂ :=
      congr_fun (congr_fun hU r₁) r₂
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hentry
  have hdiag_eq (r : Fin k) :
      (Uᵀ * G.lapMatrix ℝ * U) r r = ∑ j : Fin n, hG.eigenvalues₀ j * (b.repr (u r) j) ^ 2 := by
    have hinner_quad : (Uᵀ * G.lapMatrix ℝ * U) r r = RCLike.re ⟪L_lin (u r), u r⟫_ℝ := by
      simp only [RCLike.re_to_real, u, L_lin, toEuclideanLin, toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mul_apply,
        Matrix.transpose_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hinner_quad,
      LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis L_lin b (μ := hG.eigenvalues₀)
        hb_eig (u r)]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have htrace_eq : Matrix.trace (Uᵀ * G.lapMatrix ℝ * U) =
      ∑ j : Fin n, hG.eigenvalues₀ j * (∑ r : Fin k, (b.repr (u r) j) ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, hdiag_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
  let s : Fin n → ℝ := fun j ↦ ∑ r : Fin k, (b.repr (u r) j) ^ 2
  have hs_nonneg (j : Fin n) : 0 ≤ s j := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hs_le_one (j : Fin n) : s j ≤ 1 := bessel_sum_sq_repr_le_one b u hu_ortho j
  have hs_sum : ∑ j : Fin n, s j = (k : ℝ) := by
    simp only [s]
    rw [Finset.sum_comm]
    have hparseval (r : Fin k) : ∑ j : Fin n, (b.repr (u r) j) ^ 2 = 1 := by
      have hp : ∑ j : Fin n, (b.repr (u r) j) ^ 2 = ‖b.repr (u r)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hp, b.repr.norm_map, hu_ortho.1 r, one_pow]
    simp [hparseval]
  rw [htrace_eq]
  exact kyFan_bottom_sum_le_of_weights hk hG.eigenvalues₀_antitone hs_nonneg hs_le_one hs_sum

/-- **Exact Rayleigh trace minimum (`IsLeast`) for graph Laplacian.**
For `k ≤ Fintype.card V`, the minimum of `Tr(Uᵀ * G.lapMatrix ℝ * U)` over `{ U | Uᵀ * U = 1 }` is
attained by the bottom `k` orthonormal eigenvectors of `G.lapMatrix ℝ` and equals
`∑ i : Fin k, (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1 - i.1, _⟩`. -/
theorem isLeast_trace_transpose_mul_lapMatrix_mul
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsLeast
      { t : ℝ | ∃ U : Matrix V (Fin k) ℝ,
          Uᵀ * U = 1 ∧ Matrix.trace (Uᵀ * G.lapMatrix ℝ * U) = t }
      (∑ i : Fin k,
        (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1 - i.1, by omega⟩) := by
  let hG := isHermitian_lapMatrix G
  let n := Fintype.card V
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    hG.eigenvectorBasis.reindex e.symm
  let idx : Fin k → Fin n := fun i ↦ ⟨n - 1 - i.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ by
    have hv : n - 1 - i₁.1 = n - 1 - i₂.1 := congrArg Fin.val h
    ext; omega
  let U_opt : Matrix V (Fin k) ℝ := Matrix.of fun v i ↦ b (idx i) v
  have hU_opt_ortho : U_optᵀ * U_opt = 1 := by
    ext i₁ i₂
    have hinner : (U_optᵀ * U_opt) i₁ i₂ = ⟪b (idx i₁), b (idx i₂)⟫_ℝ := by
      simp [U_opt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rfl
    rw [hinner, Matrix.one_apply]
    by_cases h : i₁ = i₂
    · subst h
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
      exact (ite_eq_left_iff.mpr fun h' ↦ absurd rfl h').symm
    · rw [b.orthonormal.2 (fun h' ↦ h (hidx_inj h'))]
      exact (ite_eq_right_iff.mpr fun h' ↦ absurd h' h).symm
  have hU_opt_trace : Matrix.trace (U_optᵀ * G.lapMatrix ℝ * U_opt) =
      ∑ i : Fin k, hG.eigenvalues₀ (idx i) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmv := hG.mulVec_eigenvectorBasis (e (idx i))
    have heig : hG.eigenvalues (e (idx i)) = hG.eigenvalues₀ (idx i) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hb_eq : (b (idx i) : EuclideanSpace ℝ V) = hG.eigenvectorBasis (e (idx i)) := by
      simp [b, e]
    have hcol (v : V) :
        (G.lapMatrix ℝ * U_opt) v i = hG.eigenvalues₀ (idx i) * b (idx i) v := by
      change ((G.lapMatrix ℝ) *ᵥ ⇑(b (idx i))) v = _
      rw [hb_eq, hmv, heig]
      rfl
    calc (U_optᵀ * G.lapMatrix ℝ * U_opt) i i
        = (U_optᵀ * (G.lapMatrix ℝ * U_opt)) i i := by rw [Matrix.mul_assoc]
      _ = ∑ v : V, b (idx i) v * (hG.eigenvalues₀ (idx i) * b (idx i) v) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, U_opt, Matrix.of_apply, hcol]
      _ = hG.eigenvalues₀ (idx i) * ⟪b (idx i), b (idx i)⟫_ℝ := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = hG.eigenvalues₀ (idx i) := by
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
  refine ⟨⟨U_opt, hU_opt_ortho, hU_opt_trace⟩, ?_⟩
  rintro t ⟨U, hU, rfl⟩
  exact sum_smallest_eigenvalues₀_le_trace_transpose_mul_lapMatrix_mul G hk U hU

/-- The minimum Rayleigh trace over `k`-dimensional orthonormal frames vanishes if and only if
`G` has at least `k` connected components. -/
theorem sum_smallest_eigenvalues₀_lapMatrix_eq_zero_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1 - i.1, by omega⟩ = 0 ↔
      k ≤ Fintype.card G.ConnectedComponent := by
  let hG := isHermitian_lapMatrix G
  let n := Fintype.card V
  rw [card_connectedComponent_eq_card_eigenvalues₀_zero G]
  change (∑ i : Fin k, hG.eigenvalues₀ ⟨n - 1 - i.1, by omega⟩ = 0) ↔
    k ≤ Fintype.card { j : Fin n // hG.eigenvalues₀ j = 0 }
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ eigenvalues₀_lapMatrix_nonneg G _)]
  constructor
  · intro hall
    let f : Fin k → { j : Fin n // hG.eigenvalues₀ j = 0 } :=
      fun i ↦ ⟨⟨n - 1 - i.1, by omega⟩, hall i (Finset.mem_univ i)⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : n - 1 - i₁.1 = n - 1 - i₂.1 := congrArg (fun x ↦ x.1.1) h
      ext; omega
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  · intro hcard i _
    have hi_lt : i.1 < k := i.2
    by_contra hne
    have hpos : 0 < hG.eigenvalues₀ ⟨n - 1 - i.1, by omega⟩ :=
      lt_of_le_of_ne (eigenvalues₀_lapMatrix_nonneg G _) (Ne.symm hne)
    let g : { j : Fin n // hG.eigenvalues₀ j = 0 } → Fin i.1 :=
      fun j ↦ ⟨n - 1 - j.1.1, by
        have hnot_le : ¬ (j.1 ≤ ⟨n - 1 - i.1, by omega⟩) := by
          intro hle
          have hge := hG.eigenvalues₀_antitone hle
          rw [j.2] at hge
          linarith
        have hgt : n - 1 - i.1 < j.1.1 := Fin.not_le.mp hnot_le
        omega⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
      have hv : n - 1 - j₁.1.1 = n - 1 - j₂.1.1 := congrArg Fin.val h
      ext; omega
    have hle_i := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_fin] at hle_i
    omega

/-- The Laplacian spectral gap (algebraic connectivity `λ_{n-1} - λ_n` in 1-based indexing,
`eigenvalues₀ (n - 2) - eigenvalues₀ (n - 1)` in 0-based antitone indexing) for a graph on
`2 ≤ Fintype.card V` vertices. -/
@[expose] noncomputable def laplacianSpectralGap (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : ℝ :=
  (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
    (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩

/-- Definitional formula for `laplacianSpectralGap`. -/
theorem laplacianSpectralGap_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    laplacianSpectralGap G hV =
      (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
        (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ := rfl

/-- The Laplacian spectral gap is always nonnegative. -/
theorem laplacianSpectralGap_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    0 ≤ laplacianSpectralGap G hV := by
  have hle : (⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V)) ≤
      ⟨Fintype.card V - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have hanti := (isHermitian_lapMatrix G).eigenvalues₀_antitone hle
  rw [laplacianSpectralGap_def]
  linarith

/-- Since `0` is always the smallest eigenvalue of `G.lapMatrix ℝ` on a nonempty graph,
`laplacianSpectralGap G hV` equals the second-smallest Laplacian eigenvalue `λ_{n-2}`. -/
theorem laplacianSpectralGap_eq_eigenvalues₀ (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    laplacianSpectralGap G hV =
      (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc_pos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  have hsum1 := (sum_smallest_eigenvalues₀_lapMatrix_eq_zero_iff G (k := 1) (by omega)).mpr hcc_pos
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Nat.sub_zero,
    Finset.sum_singleton] at hsum1
  rw [laplacianSpectralGap_def, hsum1, sub_zero]

/-- **Algebraic connectivity criterion.**
For a finite simple graph `G` with `2 ≤ Fintype.card V`, the Laplacian spectral gap is strictly
positive if and only if `G` is connected. -/
theorem laplacianSpectralGap_pos_iff_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    0 < laplacianSpectralGap G hV ↔ G.Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [laplacianSpectralGap_eq_eigenvalues₀ G hV, ← SimpleGraph.card_connectedComponent_eq_one_iff,
    Nat.card_eq_fintype_card]
  have hcc_ge1 : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  have hsum2 := sum_smallest_eigenvalues₀_lapMatrix_eq_zero_iff G (k := 2) hV
  have hsum2_eval :
      (∑ i : Fin 2, (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1 - i.1, by omega⟩) =
        (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ +
          (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
    rw [Fin.sum_univ_two]
    congr 2
  have hsum1 := (sum_smallest_eigenvalues₀_lapMatrix_eq_zero_iff G (k := 1) (by omega)).mpr hcc_ge1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Nat.sub_zero,
    Finset.sum_singleton] at hsum1
  rw [hsum2_eval, hsum1, zero_add] at hsum2
  constructor
  · intro hpos
    have hnot_ge2 : ¬ (2 ≤ Fintype.card G.ConnectedComponent) := by
      intro hge2
      have hzero := hsum2.mpr hge2
      linarith
    omega
  · intro hcard1
    have hnot_zero : (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ≠ 0 := by
      intro hzero
      have hge2 := hsum2.mp hzero
      omega
    exact lt_of_le_of_ne (eigenvalues₀_lapMatrix_nonneg G _) (Ne.symm hnot_zero)

open scoped Matrix.Norms.L2Operator in
/-- **Weyl spectral-gap perturbation stability.**
For any Hermitian matrix `L' : Matrix V V ℝ`, the spectral gap of `G.lapMatrix ℝ` and the
corresponding gap `λ_{n-2}(L') - λ_{n-1}(L')` differ by at most `2 * ‖L' - G.lapMatrix ℝ‖` in
Euclidean spectral operator norm. -/
theorem abs_laplacianSpectralGap_sub_le_two_mul_l2_opNorm
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    {L' : Matrix V V ℝ} (hL' : L'.IsHermitian) :
    |laplacianSpectralGap G hV -
      (hL'.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
        hL'.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩)| ≤
      2 * ‖L' - G.lapMatrix ℝ‖ := by
  let hG := isHermitian_lapMatrix G
  have hweyl (k : Fin (Fintype.card V)) :
      |hG.eigenvalues₀ k - hL'.eigenvalues₀ k| ≤ ‖L' - G.lapMatrix ℝ‖ := by
    have hw := LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm
      (isSymmetric_toEuclideanLin_iff.mpr hG)
      (isSymmetric_toEuclideanLin_iff.mpr hL')
      finrank_euclideanSpace k
    have hop : ‖LinearMap.toContinuousLinearMap
        ((G.lapMatrix ℝ).toEuclideanLin - L'.toEuclideanLin)‖ = ‖L' - G.lapMatrix ℝ‖ := by
      rw [← map_sub]
      exact ((Matrix.l2_opNorm_def (G.lapMatrix ℝ - L')).symm).trans
        (norm_sub_rev (G.lapMatrix ℝ) L')
    change |hG.eigenvalues₀ k - hL'.eigenvalues₀ k| ≤
      ‖LinearMap.toContinuousLinearMap ((G.lapMatrix ℝ).toEuclideanLin - L'.toEuclideanLin)‖ at hw
    rw [hop] at hw
    exact hw
  have h1 := hweyl ⟨Fintype.card V - 2, by omega⟩
  have h2 := hweyl ⟨Fintype.card V - 1, by omega⟩
  have htri : |laplacianSpectralGap G hV -
      (hL'.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
        hL'.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩)| ≤
      |hG.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
        hL'.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩| +
      |hG.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ -
        hL'.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩| := by
    rw [laplacianSpectralGap_def]
    have heq : (hG.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
          hG.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) -
        (hL'.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
          hL'.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) =
        (hG.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ -
          hL'.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩) -
        (hG.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ -
          hL'.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

open scoped Matrix.Norms.L2Operator in
private lemma exists_hermitian_finrank_ker_ge_attaining {d k : ℕ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.PosSemidef) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∃ L'_opt : Matrix (Fin d) (Fin d) ℝ,
      L'_opt.IsHermitian ∧
      k ≤ Module.finrank ℝ (LinearMap.ker L'_opt.toLin') ∧
      ‖L'_opt - L‖ = hL.1.eigenvalues₀ ⟨d - k, by rw [Fintype.card_fin]; omega⟩ := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let i₀ : Fin (Fintype.card (Fin d)) := ⟨d - k, by rw [Fintype.card_fin]; omega⟩
  have h_eig_nonneg (i : Fin (Fintype.card (Fin d))) : 0 ≤ hL.1.eigenvalues₀ i := by
    have h := hL.eigenvalues_nonneg (e i)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h
  let μ : Fin d → ℝ := fun v ↦
    if d - k ≤ (e.symm v).1 then 0 else hL.1.eigenvalues v
  let U : Matrix (Fin d) (Fin d) ℝ := hL.1.eigenvectorUnitary
  let L'_opt : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal μ * star U
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hL.1.eigenvectorUnitary
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hL.1.eigenvectorUnitary
  have htr_star (M : Matrix (Fin d) (Fin d) ℝ) : star M = Mᵀ :=
    (Matrix.star_eq_conjTranspose M).trans (Matrix.conjTranspose_eq_transpose_of_trivial M)
  have hL'_herm : L'_opt.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← htr_star]
    simp only [L'_opt, star_mul, star_star, Matrix.mul_assoc]
    have hdiag_star : star (Matrix.diagonal μ) = Matrix.diagonal μ := by
      rw [htr_star, Matrix.diagonal_transpose]
    rw [hdiag_star]
  have hL'_rank_le : L'_opt.rank ≤ d - k := by
    have hrank_diag : L'_opt.rank = (Matrix.diagonal μ).rank := by
      have h1 : U.det ≠ 0 := by
        have hu : IsUnit U := ⟨⟨U, star U, hU_mul_star, hU_star_mul⟩, rfl⟩
        exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      have h2 : (star U).det ≠ 0 := by
        have hu : IsUnit (star U) := ⟨⟨star U, U, hU_star_mul, hU_mul_star⟩, rfl⟩
        exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr h2),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr h1)]
    rw [hrank_diag, Matrix.rank_diagonal]
    have hsub : { v : Fin d // μ v ≠ 0 } ↪ Fin (d - k) :=
      { toFun := fun v ↦ ⟨(e.symm v.1).1, by
          by_contra hge
          have hzero : μ v.1 = 0 := by
            dsimp only [μ]
            exact ite_eq_left_iff.mpr fun hlt ↦ absurd (Nat.not_lt.mp hge) hlt
          exact v.2 hzero⟩
        inj' := fun v₁ v₂ h ↦ by
          have hv : (e.symm v₁.1).1 = (e.symm v₂.1).1 := congrArg (fun x : Fin (d - k) ↦ x.1) h
          exact Subtype.ext (e.symm.injective (Fin.ext hv)) }
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective hsub hsub.injective
  have hL'_ker : k ≤ Module.finrank ℝ (LinearMap.ker L'_opt.toLin') := by
    have hrn := L'_opt.toLin'.finrank_range_add_finrank_ker
    change L'_opt.rank + Module.finrank ℝ (LinearMap.ker L'_opt.toLin') = _ at hrn
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  have hone_norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
      ext i
      simp [toEuclideanLin]
    change ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [h1, one_mul]
  have hU_norm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← htr_star U, hU_star_mul]
      exact hone_norm
    nlinarith [norm_nonneg U]
  have hU_star_norm : ‖star U‖ ≤ 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hU_norm
  have hL'_norm : ‖L'_opt - L‖ = hL.1.eigenvalues₀ i₀ := by
    have hspec : L = U * Matrix.diagonal (RCLike.ofReal ∘ hL.1.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hL.1.spectral_theorem
    let δ : Fin d → ℝ := fun v ↦ μ v - hL.1.eigenvalues v
    have hdiff : L'_opt - L = U * Matrix.diagonal δ * star U := by
      rw [hspec]
      have hdiag_diff : Matrix.diagonal μ - Matrix.diagonal (RCLike.ofReal ∘ hL.1.eigenvalues) =
          Matrix.diagonal δ := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply,
          RCLike.ofReal_real_eq_id, id_eq, δ]
        split_ifs <;> ring
      calc U * Matrix.diagonal μ * star U -
            U * Matrix.diagonal (RCLike.ofReal ∘ hL.1.eigenvalues) * star U
          = U * (Matrix.diagonal μ - Matrix.diagonal (RCLike.ofReal ∘ hL.1.eigenvalues)) *
              star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal δ * star U := by rw [hdiag_diff]
    have hconj_norm (D : Matrix (Fin d) (Fin d) ℝ) : ‖U * D * star U‖ = ‖D‖ := by
      refine le_antisymm ?_ ?_
      · calc ‖U * D * star U‖
            ≤ ‖U * D‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖U‖ * ‖D‖) * ‖star U‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (1 * ‖D‖) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)) hU_star_norm
                (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
          _ = ‖D‖ := by ring
      · have hback : D = star U * (U * D * star U) * U := by
          calc D = (star U * U) * D * (star U * U) := by
                rw [hU_star_mul, Matrix.one_mul, Matrix.mul_one]
            _ = star U * (U * D * star U) * U := by
                simp only [Matrix.mul_assoc]
        conv_lhs => rw [hback]
        calc ‖star U * (U * D * star U) * U‖
            ≤ ‖star U * (U * D * star U)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖star U‖ * ‖U * D * star U‖) * ‖U‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (1 * ‖U * D * star U‖) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hU_star_norm (norm_nonneg _)) hU_norm
                (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
          _ = ‖U * D * star U‖ := by ring
    rw [hdiff, hconj_norm, Matrix.l2_opNorm_diagonal]
    have hd_pos : 0 < d := by omega
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    rw [Pi.norm_def]
    have hsup_eq : (Finset.univ.sup fun v : Fin d ↦ ‖δ v‖₊) =
        ⟨hL.1.eigenvalues₀ i₀, h_eig_nonneg i₀⟩ := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun v _ ↦ ?_
        change ‖δ v‖ ≤ hL.1.eigenvalues₀ i₀
        dsimp only [δ, μ]
        split_ifs with hge
        · rw [zero_sub, norm_neg, Real.norm_of_nonneg (hL.eigenvalues_nonneg v)]
          have hanti := hL.1.eigenvalues₀_antitone (show i₀ ≤ e.symm v from Fin.mk_le_mk.mpr hge)
          simpa [Matrix.IsHermitian.eigenvalues, e] using hanti
        · simp [h_eig_nonneg i₀]
      · have hle_sup := Finset.le_sup (f := fun v : Fin d ↦ ‖δ v‖₊) (Finset.mem_univ (e i₀))
        have hval : ‖δ (e i₀)‖₊ = ⟨hL.1.eigenvalues₀ i₀, h_eig_nonneg i₀⟩ := by
          ext
          change ‖δ (e i₀)‖ = hL.1.eigenvalues₀ i₀
          have hge : d - k ≤ (e.symm (e i₀)).1 := by simp [i₀]
          have heig : hL.1.eigenvalues (e i₀) = hL.1.eigenvalues₀ i₀ := by
            simp [Matrix.IsHermitian.eigenvalues, e]
          dsimp only [δ, μ]
          rw [ite_eq_left_iff.mpr (fun hlt ↦ absurd hge hlt), heig, zero_sub, norm_neg,
            Real.norm_of_nonneg (h_eig_nonneg i₀)]
        rwa [hval] at hle_sup
    exact congrArg NNReal.toReal hsup_eq
  exact ⟨L'_opt, hL'_herm, hL'_ker, hL'_norm⟩

open scoped Matrix.Norms.L2Operator in
/-- **Minimum spectral-norm perturbation distance to geometric nullity `≥ k`.**
For any positive-semidefinite Hermitian matrix `L : Matrix (Fin d) (Fin d) ℝ` and `1 ≤ k ≤ d`,
the minimum Euclidean spectral-norm distance `‖L' - L‖` over **all** (possibly non-Hermitian)
matrices `L'` having `k ≤ finrank ℝ (ker L'.toLin')` is attained by a Hermitian matrix `L'_opt`
and equals `hL.1.eigenvalues₀ ⟨d - k, by omega⟩`. -/
theorem isLeast_l2_opNorm_sub_of_finrank_ker_ge {d k : ℕ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.PosSemidef) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    IsLeast { t : ℝ |
        ∃ L' : Matrix (Fin d) (Fin d) ℝ,
          k ≤ Module.finrank ℝ (LinearMap.ker L'.toLin') ∧ ‖L' - L‖ = t }
      (hL.1.eigenvalues₀ ⟨d - k, by rw [Fintype.card_fin]; omega⟩) := by
  let i₀ : Fin (Fintype.card (Fin d)) := ⟨d - k, by rw [Fintype.card_fin]; omega⟩
  obtain ⟨L'_opt, _, hL'_ker, hL'_norm⟩ := exists_hermitian_finrank_ker_ge_attaining hL hk1 hkd
  refine ⟨⟨L'_opt, hL'_ker, hL'_norm⟩, ?_⟩
  rintro t ⟨L', hk_ker, rfl⟩
  have hL'_rank : L'.rank ≤ d - k := by
    have hrn := L'.toLin'.finrank_range_add_finrank_ker
    change L'.rank + Module.finrank ℝ (LinearMap.ker L'.toLin') = _ at hrn
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  have hL'_sv : (toEuclideanLin L').singularValues (d - k) = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hL'_rank
  have hL_sv : (toEuclideanLin L).singularValues (d - k) = hL.1.eigenvalues₀ i₀ := by
    simpa [i₀] using Matrix.PosSemidef.singularValues_eq_eigenvalues₀ hL i₀
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    L.toEuclideanLin L'.toEuclideanLin (d - k)
  have hop : ‖LinearMap.toContinuousLinearMap (L.toEuclideanLin - L'.toEuclideanLin)‖ =
      ‖L' - L‖ := by
    rw [← map_sub]
    exact ((Matrix.l2_opNorm_def (L - L')).symm).trans (norm_sub_rev L L')
  have h_eig_nonneg : 0 ≤ hL.1.eigenvalues₀ i₀ := by
    let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    simpa [Matrix.IsHermitian.eigenvalues, e] using hL.eigenvalues_nonneg (e i₀)
  rw [hL_sv, hL'_sv, sub_zero, abs_of_nonneg h_eig_nonneg, hop] at hweyl
  exact hweyl

open scoped Matrix.Norms.L2Operator in
/-- **Hermitian specialization of `isLeast_l2_opNorm_sub_of_finrank_ker_ge`.**
When `L'` is additionally restricted to be Hermitian, the minimum spectral-norm distance
to `k ≤ finrank ℝ (ker L'.toLin')` is still `hL.1.eigenvalues₀ ⟨d - k, by omega⟩`. -/
theorem isLeast_isHermitian_l2_opNorm_sub_of_finrank_ker_ge {d k : ℕ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.PosSemidef) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    IsLeast { t : ℝ |
        ∃ L' : Matrix (Fin d) (Fin d) ℝ,
          L'.IsHermitian ∧ k ≤ Module.finrank ℝ (LinearMap.ker L'.toLin') ∧ ‖L' - L‖ = t }
      (hL.1.eigenvalues₀ ⟨d - k, by rw [Fintype.card_fin]; omega⟩) := by
  obtain ⟨L'_opt, hL'_herm, hL'_ker, hL'_norm⟩ :=
    exists_hermitian_finrank_ker_ge_attaining hL hk1 hkd
  have hbase := isLeast_l2_opNorm_sub_of_finrank_ker_ge hL hk1 hkd
  refine ⟨⟨L'_opt, hL'_herm, hL'_ker, hL'_norm⟩, ?_⟩
  rintro t ⟨L', _, hk_ker, rfl⟩
  exact hbase.2 ⟨L', hk_ker, rfl⟩

open scoped Matrix.Norms.L2Operator in
/-- **Spectral clustering minimum perturbation distance for a graph Laplacian (geometric
multiplicity).**
For a simple graph `G` on `Fin d` and `1 ≤ k ≤ d`, the minimum spectral-norm distance
`‖L' - G.lapMatrix ℝ‖` over **all** (possibly non-Hermitian) matrices `L'` having geometric
zero-eigenvalue multiplicity at least `k` equals
`(isHermitian_lapMatrix G).eigenvalues₀ ⟨d - k, by omega⟩`. -/
theorem isLeast_l2_opNorm_sub_lapMatrix_of_finrank_ker_ge {d k : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    IsLeast { t : ℝ |
        ∃ L' : Matrix (Fin d) (Fin d) ℝ,
          k ≤ Module.finrank ℝ (LinearMap.ker L'.toLin') ∧ ‖L' - G.lapMatrix ℝ‖ = t }
      ((isHermitian_lapMatrix G).eigenvalues₀ ⟨d - k, by rw [Fintype.card_fin]; omega⟩) :=
  isLeast_l2_opNorm_sub_of_finrank_ker_ge (posSemidef_lapMatrix G) hk1 hkd

open scoped Matrix.Norms.L2Operator in
/-- **Algebraic zero-eigenvalue multiplicity lower bound:**
if a complex matrix `L' : Matrix (Fin d) (Fin d) ℂ` has `0` as an eigenvalue of **algebraic**
multiplicity at least `k` (`Polynomial.X ^ k ∣ L'.charpoly`, with `1 ≤ k`), then for every
upper-triangular parameter matrix `γ : Fin k → Fin k → ℂ`,
`(toEuclideanLin (shiftedPencil L 0 γ)).singularValues (k * d - k) ≤ ‖L' - L‖`. -/
theorem singularValues_shiftedPencil_lam_zero_le_l2_opNorm_sub {d k : ℕ} (hk : 1 ≤ k)
    (L L' : Matrix (Fin d) (Fin d) ℂ) (γ : Fin k → Fin k → ℂ)
    (hdvd : Polynomial.X ^ k ∣ L'.charpoly) :
    (toEuclideanLin (shiftedPencil L (0 : Fin k → ℂ) γ)).singularValues (k * d - k) ≤
      ‖L' - L‖ := by
  have hdvd' :
      (∏ i : Fin k, (Polynomial.X - Polynomial.C ((0 : Fin k → ℂ) i))) ∣ L'.charpoly := by
    simpa using hdvd
  have hzero :
      (toEuclideanLin (shiftedPencil L' (0 : Fin k → ℂ) γ)).singularValues (k * d - k) = 0 := by
    simpa [Fintype.card_fin] using
      singularValues_shiftedPencil_eq_zero_of_prod_dvd_charpoly L' (0 : Fin k → ℂ) γ hdvd'
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (shiftedPencil L (0 : Fin k → ℂ) γ))
    (toEuclideanLin (shiftedPencil L' (0 : Fin k → ℂ) γ)) (k * d - k)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdiff :
      ‖LinearMap.toContinuousLinearMap
        (toEuclideanLin (shiftedPencil L (0 : Fin k → ℂ) γ) -
          toEuclideanLin (shiftedPencil L' (0 : Fin k → ℂ) γ))‖ = ‖L' - L‖ := by
    rw [← map_sub]
    calc ‖LinearMap.toContinuousLinearMap
          (toEuclideanLin (shiftedPencil L (0 : Fin k → ℂ) γ -
            shiftedPencil L' (0 : Fin k → ℂ) γ))‖
        = ‖shiftedPencil L (0 : Fin k → ℂ) γ - shiftedPencil L' (0 : Fin k → ℂ) γ‖ :=
            (Matrix.l2_opNorm_def _).symm
      _ = ‖shiftedPencil L' (0 : Fin k → ℂ) γ - shiftedPencil L (0 : Fin k → ℂ) γ‖ :=
            norm_sub_rev _ _
      _ = ‖(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (L' - L)‖ := by
            rw [shiftedPencil_sub_shiftedPencil_left]
      _ = ‖L' - L‖ := l2_opNorm_one_kronecker (L' - L)
  rw [hzero, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _), hdiff] at hweyl
  exact hweyl

open scoped Matrix.Norms.L2Operator in
/-- **Strict gap between algebraic and geometric multiplicity perturbations on `K₄`:**
for the `3`-regular connected graph `G = (⊤ : SimpleGraph (Fin 4))` (`k = 2`),
`(isHermitian_lapMatrix G).eigenvalues₀ ⟨2, _⟩ = 4`, whereas the non-symmetric real matrix
`L' = !![2, -2, -2, -2; 0, 2, 0, -2; -2, -2, 2, -2; 0, -2, 0, 2]` satisfies
`Polynomial.X ^ 2 ∣ L'.charpoly` (a defective Jordan block of size `2` at `0`) and
`‖L' - G.lapMatrix ℝ‖ ≤ 2 * Real.sqrt 2 < 4`. -/
theorem exists_lapMatrix_algebraic_zero_norm_lt_eigenvalues₀ :
    let G : SimpleGraph (Fin 4) := ⊤
    ∃ L' : Matrix (Fin 4) (Fin 4) ℝ,
      Polynomial.X ^ 2 ∣ L'.charpoly ∧
      (isHermitian_lapMatrix G).eigenvalues₀ ⟨4 - 2, by simp⟩ = 4 ∧
      ‖L' - G.lapMatrix ℝ‖ ≤ 2 * Real.sqrt 2 ∧
      ‖L' - G.lapMatrix ℝ‖ < (isHermitian_lapMatrix G).eigenvalues₀ ⟨4 - 2, by simp⟩ := by
  intro G
  let L : Matrix (Fin 4) (Fin 4) ℝ := G.lapMatrix ℝ
  let L' : Matrix (Fin 4) (Fin 4) ℝ :=
    !![2, -2, -2, -2; 0, 2, 0, -2; -2, -2, 2, -2; 0, -2, 0, 2]
  have hL_entries : L = !![3, -1, -1, -1; -1, 3, -1, -1; -1, -1, 3, -1; -1, -1, -1, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, G, Matrix.ofNat_apply] <;> norm_num
  -- 1. Prove `Polynomial.X ^ 2 ∣ L'.charpoly` via the 2-dim `L'`-invariant Jordan subspace
  let v₀ : Fin 4 → ℝ := ![1, 0, 1, 0]
  let v₁ : Fin 4 → ℝ := ![0, 1, 0, 1]
  have hLv₀ : L'.toLin' v₀ = 0 := by
    ext i; fin_cases i <;>
      simp [L', v₀, Matrix.toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]
  have hLv₁ : L'.toLin' v₁ = (-4 : ℝ) • v₀ := by
    ext i; fin_cases i <;>
      simp [L', v₀, v₁, Matrix.toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  let W : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({v₀, v₁} : Set (Fin 4 → ℝ))
  have hv₀_mem : v₀ ∈ W := Submodule.subset_span (by simp)
  have hv₁_mem : v₁ ∈ W := Submodule.subset_span (by simp)
  have hW_inv : W ≤ W.comap L'.toLin' := by
    intro x hx
    rw [Submodule.mem_comap]
    refine Submodule.span_induction (p := fun y _ ↦ L'.toLin' y ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · rw [hLv₀]; exact W.zero_mem
      · rw [hLv₁]; exact W.smul_mem (-4) hv₀_mem
    · simp [W.zero_mem]
    · intro a b _ _ ha hb; rw [map_add]; exact W.add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact W.smul_mem c ha
  have hv_lin : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, smul_eq_mul, v₀, v₁] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hW_lin : LinearIndependent ℝ (![⟨v₀, hv₀_mem⟩, ⟨v₁, hv₁_mem⟩] : Fin 2 → W) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply hv_lin |> Fintype.linearIndependent_iff.mp
    ext j
    have hj := congrArg (fun z : W ↦ z.1 j) hc
    simpa [Fin.sum_univ_two] using hj
  have hW_span :
      Submodule.span ℝ (Set.range (![⟨v₀, hv₀_mem⟩, ⟨v₁, hv₁_mem⟩] : Fin 2 → W)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_sub : x ∈ Submodule.span ℝ (Set.range ![v₀, v₁]) := by
      have hset : ({v₀, v₁} : Set (Fin 4 → ℝ)) = Set.range ![v₀, v₁] := by
        ext y; simp; tauto
      rwa [← hset]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_sub ⊢
    obtain ⟨c, rfl⟩ := hx_sub
    exact ⟨c, Subtype.ext (by simp [Fin.sum_univ_two])⟩
  let bW : Module.Basis (Fin 2) ℝ W := Module.Basis.mk hW_lin hW_span.ge
  have hbW0 : (bW 0 : W) = ⟨v₀, hv₀_mem⟩ := by simp [bW]
  have hbW1 : (bW 1 : W) = ⟨v₁, hv₁_mem⟩ := by simp [bW]
  let fW : W →ₗ[ℝ] W := L'.toLin'.restrict hW_inv
  have hres_mat : LinearMap.toMatrix bW bW fW = !![0, -4; 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j <;> dsimp
    · have hz : fW (bW 0) = 0 := by
        refine Subtype.ext ?_
        change L'.toLin' (bW 0 : W).1 = 0
        rw [hbW0, hLv₀]
      rw [hz, map_zero, Finsupp.zero_apply]
      fin_cases i <;> simp
    · have h1 : fW (bW 1) = (-4 : ℝ) • bW 0 := by
        refine Subtype.ext ?_
        change L'.toLin' (bW 1 : W).1 = (-4 : ℝ) • (bW 0 : W).1
        rw [hbW1, hbW0, hLv₁]
      rw [h1, map_smul, bW.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      fin_cases i <;> simp
  have hchar_res : fW.charpoly = Polynomial.X ^ 2 := by
    rw [← LinearMap.charpoly_toMatrix fW bW, hres_mat]
    have htri : (!![(0 : ℝ), -4; 0, 0]).IsUpperTriangular := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two]
    simp; ring
  have hdvd : Polynomial.X ^ 2 ∣ L'.charpoly := by
    rw [← Matrix.charpoly_toLin']
    change Polynomial.X ^ 2 ∣ L'.toLin'.charpoly
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W L'.toLin' hW_inv]
    change Polynomial.X ^ 2 ∣ fW.charpoly * (W.mapQ W L'.toLin' hW_inv).charpoly
    rw [hchar_res]
    exact dvd_mul_right _ _
  -- 2. Prove `(isHermitian_lapMatrix G).eigenvalues₀ ⟨2, _⟩ = 4` via orthonormal eigenbasis
  let e0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  let e1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
  let e2 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, -1 / 2, -1 / 2, 1 / 2]
  let e3 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let ev : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e0, e1, e2, e3]
  have hev_ortho : Orthonormal ℝ ev := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;>
        · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four]
          simp [ev, e0, e1, e2, e3]; norm_num
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [ev, e0, e1, e2, e3, PiLp.inner_apply, Fin.sum_univ_four]; norm_num)
  let bL := (basisOfLinearIndependentOfCardEqFinrank hev_ortho.linearIndependent
    (by simp)).toOrthonormalBasis (by
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hev_ortho)
  have hbL_eq (j : Fin 4) : (bL j : EuclideanSpace ℝ (Fin 4)) = ev j := by
    simp [bL, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  let μ : Fin 4 → ℝ := ![16, 16, 16, 0]
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [μ]
  have hadj : LinearMap.adjoint L.toEuclideanLin ∘ₗ L.toEuclideanLin = (Lᴴ * L).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change toLpLin 2 2 Lᴴ ∘ₗ toLpLin 2 2 L = toLpLin 2 2 (Lᴴ * L)
    exact (Matrix.toLpLin_mul_same 2 Lᴴ L).symm
  have hLeig (j : Fin 4) :
      (LinearMap.adjoint L.toEuclideanLin ∘ₗ L.toEuclideanLin) (bL j) = (μ j : ℝ) • bL j := by
    have hL_herm : Lᴴ = L := isHermitian_lapMatrix G
    rw [hbL_eq, hadj, hL_herm, hL_entries]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases j <;> fin_cases i <;>
      simp [ev, e0, e1, e2, e3, μ, toLpLin_apply] <;>
      norm_num
  have hsq2 := L.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    bL hμ_anti hLeig ⟨2, by decide⟩
  have hL_sv2 : L.toEuclideanLin.singularValues 2 = 4 := by
    have hnonneg := L.toEuclideanLin.singularValues_nonneg 2
    change L.toEuclideanLin.singularValues 2 ^ 2 = 16 at hsq2
    nlinarith
  have heig2 : (isHermitian_lapMatrix G).eigenvalues₀ ⟨4 - 2, by simp⟩ = 4 := by
    have hcoinc := Matrix.PosSemidef.singularValues_eq_eigenvalues₀ (posSemidef_lapMatrix G)
      ⟨2, by simp⟩
    change (toEuclideanLin L).singularValues 2 =
      (isHermitian_lapMatrix G).eigenvalues₀ ⟨4 - 2, by simp⟩ at hcoinc
    linarith
  -- 3. Prove `‖L' - L‖ ≤ 2 * Real.sqrt 2` and `< 4`
  have hnorm_le : ‖L' - L‖ ≤ 2 * Real.sqrt 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hdiff_eq : L' - L = !![-1, -1, -1, -1; 1, -1, 1, -1; -1, -1, -1, -1; 1, -1, 1, -1] := by
      rw [hL_entries]; ext i j; fin_cases i <;> fin_cases j <;> simp [L'] <;> norm_num
    change ‖(L' - L).toEuclideanLin x‖ ^ 2 ≤ (2 * Real.sqrt 2 * ‖x‖) ^ 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, hdiff_eq]
    have hnorm_sq : (2 * Real.sqrt 2 * ‖x‖) ^ 2 =
        8 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four]
      ring
    rw [hnorm_sq]
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four,
      WithLp.ofLp_toLp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3)]
  have hlt4 : ‖L' - G.lapMatrix ℝ‖ < (isHermitian_lapMatrix G).eigenvalues₀ ⟨4 - 2, by simp⟩ := by
    have hsqrt_lt : 2 * Real.sqrt 2 < 4 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    exact lt_of_le_of_lt hnorm_le (by rw [heig2]; exact hsqrt_lt)
  exact ⟨L', hdvd, heig2, hnorm_le, hlt4⟩

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_reindex_self_lap {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  let U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂ :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e.symm fun i ↦ ‖x.ofLp i‖ ^ 2 }
  have hconj : toEuclideanLin (Matrix.reindex e e M) =
      (U : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₂) ∘ₗ toEuclideanLin M ∘ₗ
        (U.symm : EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ ι₁) := by
    refine LinearMap.ext fun y ↦ ?_; ext j
    simp only [LinearMap.coe_comp, Function.comp_apply, toEuclideanLin, toLpLin_apply,
      Matrix.reindex_apply]
    change (∑ x : ι₂, M (e.symm j) (e.symm x) * y.ofLp x) =
      (M *ᵥ (fun i ↦ y.ofLp (e i))) (e.symm j)
    simp only [mulVec, dotProduct]
    simpa [Equiv.apply_symm_apply] using
      (Equiv.sum_comp e.symm fun i ↦ M (e.symm j) i * y.ofLp (e i))
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖(toEuclideanLin (Matrix.reindex e e M)) y‖ ≤ _
    rw [LinearMap.congr_fun hconj y]
    change ‖U (toEuclideanLin M (U.symm y))‖ ≤ _
    rw [U.norm_map]
    have h1 := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm (U.symm y)
    rwa [U.symm.norm_map] at h1
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Matrix.reindex e e M)).le_opNorm (U x)
    change ‖toEuclideanLin (Matrix.reindex e e M) (U x)‖ ≤ _ at hx
    rw [LinearMap.congr_fun hconj (U x)] at hx
    change ‖U (toEuclideanLin M (U.symm (U x)))‖ ≤ _ at hx
    simpa [U.norm_map, U.symm_apply_apply] using hx

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_fromBlocks_zero_se_lap {n₁ n₂ : ℕ} (Δ : Matrix (Fin n₂) (Fin n₂) ℂ) :
    ‖Matrix.fromBlocks (0 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0 Δ‖ = ‖Δ‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let Z : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ := Matrix.fromBlocks 0 0 0 Δ
  have hZ_inl (x : EuclideanSpace ℂ (Fin n₁ ⊕ Fin n₂)) (i : Fin n₁) :
      (Z *ᵥ x.ofLp) (Sum.inl i) = 0 := by
    simp [Z, mulVec, dotProduct, Fintype.sum_sum_type]
  have hZ_inr (x : EuclideanSpace ℂ (Fin n₁ ⊕ Fin n₂)) (j : Fin n₂) :
      (Z *ᵥ x.ofLp) (Sum.inr j) = (Δ *ᵥ fun r ↦ x.ofLp (Sum.inr r)) j := by
    simp [Z, mulVec, dotProduct, Fintype.sum_sum_type]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x₂ : EuclideanSpace ℂ (Fin n₂) := WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inr j))
    have hnorm_apply : ‖toEuclideanLin Z x‖ = ‖toEuclideanLin Δ x₂‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hZ_inl, hZ_inr, x₂]
    have hx₂_le : ‖x₂‖ ≤ ‖x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₂]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change ‖toEuclideanLin Z x‖ ≤ _
    rw [hnorm_apply]
    calc
      ‖toEuclideanLin Δ x₂‖ ≤
          ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Δ‖ * ‖x₂‖ :=
        ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Δ).le_opNorm x₂
      _ ≤ ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Δ‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left hx₂_le (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let x : EuclideanSpace ℂ (Fin n₁ ⊕ Fin n₂) :=
      WithLp.toLp 2 (Sum.elim (0 : Fin n₁ → ℂ) y.ofLp)
    have hx_norm : ‖x‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x]
    have hnorm_apply : ‖toEuclideanLin Z x‖ = ‖toEuclideanLin Δ y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hZ_inl, hZ_inr, x]
    change ‖toEuclideanLin Δ y‖ ≤ _
    rw [← hnorm_apply, ← hx_norm]
    exact ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Z).le_opNorm x

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_reindex_seBlockPerturb_sub_lap {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D X : Matrix (Fin n₂) (Fin n₂) ℂ) :
    ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
        Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D)‖ =
      ‖X - D‖ := by
  have hsub_raw : seBlockPerturb A B C X - seBlockPerturb A B C D =
      Matrix.fromBlocks (0 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0 (X - D) := by
    ext (i | i) (j | j) <;> simp [seBlockPerturb_def]
  have hsub : Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
      Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0 (X - D)) := by
    rw [← hsub_raw]; ext r c; simp [Matrix.reindex_apply]
  rw [hsub, l2_opNorm_reindex_self_lap, l2_opNorm_fromBlocks_zero_se_lap]

private lemma mem_spectrum_of_prod_X_sub_C_dvd_charpoly_lap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (M : Matrix ι ι ℂ) (lam : Fin k → ℂ)
    (hdvd : (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣ M.charpoly) (i : Fin k) :
    lam i ∈ spectrum ℂ M := by
  have hroot : M.charpoly.IsRoot (lam i) :=
    Polynomial.dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd)
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  change ¬ IsUnit (algebraMap ℂ (Matrix ι ι ℂ) (lam i) - M)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap : algebraMap ℂ (Matrix ι ι ℂ) (lam i) - M = Matrix.scalar ι (lam i) - M := by
    ext a b; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmap]; exact hroot

open scoped Matrix.Norms.L2Operator in
/-- **Optimal southeast perturbation of a graph Laplacian for algebraic zero multiplicity
(`\label{spectra}`, line 929):**
given a finite simple graph `G` whose complexified Laplacian `(G.lapMatrix ℝ).map Complex.ofReal`
partitions as `seBlockPerturb A B C D`, at a simple local extremum `γ_*` with invertible `A` and
full-rank singular pair `(u, v)`, `X_* = D + optimalBlockDelta α_* (blockCols u) (blockCols v)`
attains the minimum spectral-norm perturbation distance `α_*` among all southeast perturbations
yielding algebraic zero-eigenvalue multiplicity at least `k`. -/
theorem optimalSoutheastPerturb_lapMatrix_algebraic_zero {n₁ n₂ k : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ n₂)
    (G : SimpleGraph (Fin (n₁ + n₂))) [DecidableRel G.Adj]
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D : Matrix (Fin n₂) (Fin n₂) ℂ)
    (γ_star : Fin k → Fin k → ℂ)
    (hblk : Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
      (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C D) =
      (G.lapMatrix ℝ).map Complex.ofReal)
    (hA_unit : IsUnit A)
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D 0 γ)).singularValues (k * (n₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D 0 γ_star) (k * (n₂ - 1)))
    {u v : Fin k × Fin n₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D 0 γ_star)
      ((toEuclideanLin (reducedPencil A B C D 0 γ_star)).singularValues (k * (n₂ - 1))) u v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let L_ℂ := (G.lapMatrix ℝ).map Complex.ofReal
    let α_star := (toEuclideanLin (reducedPencil A B C D 0 γ_star)).singularValues (k * (n₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    let L_star := Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
      (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X_star)
    IsLeast { t : ℝ |
        ∃ X : Matrix (Fin n₂) (Fin n₂) ℂ,
          Polynomial.X ^ k ∣
            (Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
              (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X)).charpoly ∧
          ‖Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
            (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X) - L_ℂ‖ = t }
        α_star ∧
      ‖L_star - L_ℂ‖ = α_star ∧
      Polynomial.X ^ k ∣ L_star.charpoly := by
  intro L_ℂ α_star X_star L_star
  have hA : ∀ i : Fin k, IsUnit (A - (0 : Fin k → ℂ) i • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) :=
    fun _ ↦ by simpa using hA_unit
  obtain ⟨_, hnorm, _, hdvd⟩ := optimalSoutheastPerturb_of_isLocalExtr_simple hk
    (by simpa [Fintype.card_fin] using hm) A B C D 0 γ_star hA
    (by simpa [Fintype.card_fin] using hextr) (by simpa [Fintype.card_fin] using hsimple)
    (by simpa [Fintype.card_fin] using huv) hV
  have hdvd_full : Polynomial.X ^ k ∣ L_star.charpoly := by
    change Polynomial.X ^ k ∣
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)).charpoly
    rw [Matrix.charpoly_reindex]
    simpa [X_star, α_star, Fintype.card_fin] using hdvd
  have hnorm_full : ‖L_star - L_ℂ‖ = α_star := by
    change ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star) -
      L_ℂ‖ = α_star
    rw [show L_ℂ = Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) from
        hblk.symm,
      l2_opNorm_reindex_seBlockPerturb_sub_lap]
    simpa [X_star, α_star, Fintype.card_fin] using hnorm
  refine ⟨⟨⟨X_star, hdvd_full, hnorm_full⟩, ?_⟩, hnorm_full, hdvd_full⟩
  rintro t ⟨X, hXdvd, rfl⟩
  rw [show L_ℂ = Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) from
      hblk.symm,
    l2_opNorm_reindex_seBlockPerturb_sub_lap]
  rw [Matrix.charpoly_reindex] at hXdvd
  have hdvd_prod :
      (∏ i : Fin k, (Polynomial.X - Polynomial.C ((0 : Fin k → ℂ) i))) ∣
        (seBlockPerturb A B C X).charpoly := by
    simpa using hXdvd
  simpa [Fintype.card_fin] using singularValues_reducedPencil_le_l2_opNorm_sub hk
    (by simpa [Fintype.card_fin] using hm) A B C D X 0 γ_star hA hdvd_prod

open scoped Matrix.Norms.L2Operator in
/-- **Unconditional `k = 2` optimal southeast perturbation of a graph Laplacian toward target
spectral-gap pair `{0, δ}` (`\label{stability}`, line 931):**
given a partitioned graph Laplacian `L_ℂ = (G.lapMatrix ℝ).map Complex.ofReal` and target gap `δ`,
under `IsUnit A`, `IsUnit (A - δ • 1)`, `IsUnit (schurBlockCoupling ... 0 1)`, and simple
local extremality at `γ_*` with `γ_* 0 1 ≠ 0`, `X_*` attains the minimal spectral-norm southeast
perturbation placing `0` and `(δ : ℂ)` into the spectrum of `L_*` without an explicit `hV`
assumption. -/
theorem optimalSoutheastPerturb_lapMatrix_two_target {n₁ n₂ : ℕ} (hm : 1 ≤ n₂)
    (G : SimpleGraph (Fin (n₁ + n₂))) [DecidableRel G.Adj]
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D : Matrix (Fin n₂) (Fin n₂) ℂ)
    (δ : ℝ) (γ_star : Fin 2 → Fin 2 → ℂ)
    (hblk : Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
      (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C D) =
      (G.lapMatrix ℝ).map Complex.ofReal)
    (hA0 : IsUnit A) (hAδ : IsUnit (A - (δ : ℂ) • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)))
    (hN : IsUnit (schurBlockCoupling A B C ![(0 : ℂ), (δ : ℂ)] 0 1))
    (hγ : γ_star 0 1 ≠ 0)
    (hextr : IsLocalExtr
      (fun γ : Fin 2 → Fin 2 → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D ![(0 : ℂ), (δ : ℂ)] γ)).singularValues
          (2 * (n₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue
      (reducedPencil A B C D ![(0 : ℂ), (δ : ℂ)] γ_star) (2 * (n₂ - 1)))
    {u v : Fin 2 × Fin n₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D ![(0 : ℂ), (δ : ℂ)] γ_star)
      ((toEuclideanLin (reducedPencil A B C D ![(0 : ℂ), (δ : ℂ)] γ_star)).singularValues
        (2 * (n₂ - 1))) u v) :
    let L_ℂ := (G.lapMatrix ℝ).map Complex.ofReal
    let lam : Fin 2 → ℂ := ![(0 : ℂ), (δ : ℂ)]
    let α_star := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues
      (2 * (n₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    let L_star := Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
      (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X_star)
    IsLeast { t : ℝ |
        ∃ X : Matrix (Fin n₂) (Fin n₂) ℂ,
          (Polynomial.X * (Polynomial.X - Polynomial.C (δ : ℂ))) ∣
            (Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
              (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X)).charpoly ∧
          ‖Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
            (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X) - L_ℂ‖ = t }
        α_star ∧
      ‖L_star - L_ℂ‖ = α_star ∧
      (0 : ℂ) ∈ spectrum ℂ L_star ∧
      (δ : ℂ) ∈ spectrum ℂ L_star ∧
      (Polynomial.X * (Polynomial.X - Polynomial.C (δ : ℂ))) ∣ L_star.charpoly := by
  intro L_ℂ lam α_star X_star L_star
  have hA : ∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) := by
    intro i; fin_cases i
    · simpa [lam] using hA0
    · simpa [lam] using hAδ
  obtain ⟨_, hnorm, _, hdvd⟩ := optimalSoutheastPerturb_two_of_isLocalExtr_simple
    (by simpa [Fintype.card_fin] using hm) A B C D lam γ_star hA hN hγ
    (by simpa [Fintype.card_fin] using hextr) (by simpa [Fintype.card_fin] using hsimple)
    (by simpa [Fintype.card_fin] using huv)
  have hprod :
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) =
        Polynomial.X * (Polynomial.X - Polynomial.C (δ : ℂ)) := by
    simp [lam, Fin.prod_univ_two]
  have hdvd_prod :
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣ L_star.charpoly := by
    change _ ∣ (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)).charpoly
    rw [Matrix.charpoly_reindex]
    simpa [X_star, α_star, Fintype.card_fin] using hdvd
  have hdvd_full :
      (Polynomial.X * (Polynomial.X - Polynomial.C (δ : ℂ))) ∣ L_star.charpoly :=
    hprod ▸ hdvd_prod
  have hnorm_full : ‖L_star - L_ℂ‖ = α_star := by
    change ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star) -
      L_ℂ‖ = α_star
    rw [show L_ℂ = Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) from
        hblk.symm,
      l2_opNorm_reindex_seBlockPerturb_sub_lap]
    simpa [X_star, α_star, Fintype.card_fin] using hnorm
  have hspec0 : (0 : ℂ) ∈ spectrum ℂ L_star := by
    simpa [lam] using mem_spectrum_of_prod_X_sub_C_dvd_charpoly_lap L_star lam hdvd_prod 0
  have hspecδ : (δ : ℂ) ∈ spectrum ℂ L_star := by
    simpa [lam] using mem_spectrum_of_prod_X_sub_C_dvd_charpoly_lap L_star lam hdvd_prod 1
  refine ⟨⟨⟨X_star, hdvd_full, hnorm_full⟩, ?_⟩, hnorm_full, hspec0, hspecδ, hdvd_full⟩
  rintro t ⟨X, hXdvd, rfl⟩
  rw [show L_ℂ = Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) from
      hblk.symm,
    l2_opNorm_reindex_seBlockPerturb_sub_lap]
  rw [Matrix.charpoly_reindex] at hXdvd
  rw [← hprod] at hXdvd
  simpa [Fintype.card_fin] using singularValues_reducedPencil_le_l2_opNorm_sub (by decide : 1 ≤ 2)
    (by simpa [Fintype.card_fin] using hm) A B C D X lam γ_star hA hXdvd

end SpectralClustering

end Papers.arxiv_2510_18486
