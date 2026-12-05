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

public import Papers.arxiv_2505_24526.ProjectionConvergence

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Infinite-Sequence ($N = \infty$) Variational Tight-Frame Formula

This module establishes the $N = \infty$ (`ι = ℕ`) variational tight-frame characterization of the
maximal absolute projection constant $\lambda_{\mathbb{K}}(n)$ for Tomasz Kobos, *Spaces with the
maximal projection constant revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.natFrameCoherenceSet`: the set of pairwise weighted coherence sums
  $\sum_{i, j = 1}^{\infty} t_i t_j |\langle u_i, u_j \rangle|$ over all countable `1`-tight frames
  `u : ℕ → EuclideanSpace 𝕜 (Fin n)` and nonnegative `ℓ₂`-unit weights `t : ℕ → ℝ`.
- `Papers.arxiv_2505_24526.nonempty_natFrameCoherenceSet`,
  `Papers.arxiv_2505_24526.bddAbove_natFrameCoherenceSet`: nonemptiness and upper bound `n` for
  `1 ≤ n`.
- `Papers.arxiv_2505_24526.maxProjectionConstant_eq_sSup_natFrameCoherenceSet`: the $N = \infty$
  variational identity
  $\lambda_{\mathbb{K}}(n) = \sup \sum_{i, j = 1}^{\infty} t_i t_j |\langle u_i, u_j \rangle|$
  for all `1 ≤ n`.
- `Papers.arxiv_2505_24526.projectionConstant_le_sSup_natFrameCoherenceSet`: upper bound
  $\lambda(X) \le \sup \sum_{i, j = 1}^{\infty} t_i t_j |\langle u_i, u_j \rangle|$ for every
  `n`-dimensional normed space `X` over `𝕜` (`1 ≤ n`).
- `exists_submodule_lp_top_projectionConstant_eq_sSup_natFrameCoherenceSet`:
  attainment of the $N = \infty$ tight-frame coherence supremum by an `n`-dimensional subspace of
  `lp (fun _ : ℕ ↦ 𝕜) ∞` (`1 ≤ n`).

## Source correspondence

Corresponds to Section 1, equation `\label{formula}` (lines 95–108), of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

universe u

/-! ### 1. Finite-Support Extension and Spectral Truncation Helpers -/

section Helpers

private lemma hasSum_of_support_subset_range {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℕ → M} {N : ℕ} (hsupp : ∀ i : ℕ, N ≤ i → f i = 0) :
    HasSum f (∑ i ∈ Finset.range N, f i) :=
  hasSum_sum_of_ne_finset_zero fun i hi ↦
    hsupp i (Nat.not_lt.mp (by simpa [Finset.mem_range] using hi))

private lemma sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range N, f i) = ∑ i : Fin N, f i.1 :=
  (Fin.sum_univ_eq_sum_range f N).symm

private lemma fin_ext_hasTightFrameConstant {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    HasTightFrameConstant 𝕜 1 (fun i : ℕ ↦ if hi : i < N then u ⟨i, hi⟩ else 0) := by
  rw [hasTightFrameConstant_iff]
  intro x
  have hsupp : ∀ i : ℕ, N ≤ i →
      (1 : 𝕜) • ⟪(if hi : i < N then u ⟨i, hi⟩ else 0), x⟫_𝕜 •
        (if hi : i < N then u ⟨i, hi⟩ else 0) = 0 :=
    fun i hi ↦ by simp [Nat.not_lt.mpr hi]
  have hsum_eq :
      (∑ i ∈ Finset.range N,
        (1 : 𝕜) • ⟪(if hi : i < N then u ⟨i, hi⟩ else 0), x⟫_𝕜 •
          (if hi : i < N then u ⟨i, hi⟩ else 0)) = x := by
    rw [sum_range_eq_sum_fin]
    have hcongr :
        (∑ i : Fin N,
          (1 : 𝕜) • ⟪(if hi : i.1 < N then u ⟨i.1, hi⟩ else 0), x⟫_𝕜 •
            (if hi : i.1 < N then u ⟨i.1, hi⟩ else 0)) =
          ∑ i : Fin N, (1 : 𝕜) • ⟪u i, x⟫_𝕜 • u i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    exact hcongr.trans (hasTightFrameConstant_fintype_iff.mp hu x)
  have h := hasSum_of_support_subset_range hsupp
  rwa [hsum_eq] at h

private lemma fin_ext_hasSum_sq {N : ℕ} {t : Fin N → ℝ} (htn : ∑ i : Fin N, (t i) ^ 2 = 1) :
    HasSum (fun i : ℕ ↦ (if hi : i < N then t ⟨i, hi⟩ else 0) ^ 2) 1 := by
  have hsupp : ∀ i : ℕ, N ≤ i → (if hi : i < N then t ⟨i, hi⟩ else 0) ^ 2 = 0 :=
    fun i hi ↦ by simp [Nat.not_lt.mpr hi]
  convert hasSum_of_support_subset_range hsupp using 1
  rw [sum_range_eq_sum_fin, ← htn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

private lemma fin_ext_tsum_coherence {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ) :
    (∑' p : ℕ × ℕ,
      (if hi : p.1 < N then t ⟨p.1, hi⟩ else 0) *
        (if hj : p.2 < N then t ⟨p.2, hj⟩ else 0) *
        ‖⟪(if hj : p.2 < N then u ⟨p.2, hj⟩ else 0),
          (if hi : p.1 < N then u ⟨p.1, hi⟩ else 0)⟫_𝕜‖) =
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
  rw [tsum_eq_sum (s := (Finset.range N) ×ˢ (Finset.range N))]
  · rw [Finset.sum_product, sum_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [i.2, j.2]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hp
    rcases hp with h1 | h2
    · simp [h1]
    · simp [h2]

private noncomputable def partialFrameOp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : ℕ → EuclideanSpace 𝕜 (Fin n)) (M : ℕ) :
    EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) where
  toFun x := ∑ i ∈ Finset.range M, ⟪u i, x⟫_𝕜 • u i
  map_add' x y := by simp [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_right, mul_smul, Finset.smul_sum]

private lemma partialFrameOp_isSymmetric {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : ℕ → EuclideanSpace 𝕜 (Fin n)) (M : ℕ) :
    (partialFrameOp u M).IsSymmetric := by
  intro x y
  dsimp [partialFrameOp]
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, ← inner_conj_symm (u i) x,
    ← RCLike.star_def, star_star, mul_comm]

private lemma euclideanSpace_eq_sum_single {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x : EuclideanSpace 𝕜 (Fin n)) :
    x = ∑ k : Fin n, x k • EuclideanSpace.single k (1 : 𝕜) := by
  ext r
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  rw [Finset.sum_eq_single r
    (fun k _ hkr ↦ by simp [hkr.symm])
    (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
  simp

private lemma norm_sub_partialFrameOp_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : ℕ → EuclideanSpace 𝕜 (Fin n)) (M : ℕ) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖x - partialFrameOp u M x‖ ≤
      (∑ k : Fin n,
        ‖EuclideanSpace.single k (1 : 𝕜) -
          partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜))‖) * ‖x‖ := by
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) := fun k ↦ EuclideanSpace.single k (1 : 𝕜)
  have hdecomp : x - partialFrameOp u M x =
    ∑ k : Fin n, x k • (e k - partialFrameOp u M (e k)) := by
    conv_lhs => rw [euclideanSpace_eq_sum_single x, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_sub]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin n, ‖x k • (e k - partialFrameOp u M (e k))‖
      = ∑ k : Fin n, ‖x k‖ * ‖e k - partialFrameOp u M (e k)‖ :=
        Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
    _ ≤ ∑ k : Fin n, ‖x‖ * ‖e k - partialFrameOp u M (e k)‖ :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x k) (norm_nonneg _)
    _ = (∑ k : Fin n, ‖e k - partialFrameOp u M (e k)‖) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]

private lemma tendsto_partialFrameOp_basis_err {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {u : ℕ → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    Filter.Tendsto
      (fun M ↦ ∑ k : Fin n,
        ‖EuclideanSpace.single k (1 : 𝕜) -
          partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜))‖)
      Filter.atTop (nhds 0) := by
  classical
  have hterm (k : Fin n) :
      Filter.Tendsto
        (fun M ↦ ‖EuclideanSpace.single k (1 : 𝕜) -
          partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜))‖)
        Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun M ↦ partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜)))
        Filter.atTop (nhds (EuclideanSpace.single k (1 : 𝕜))) := by
      simpa [partialFrameOp] using
        (hasTightFrameConstant_iff.mp hu (EuclideanSpace.single k (1 : 𝕜))).tendsto_sum_nat
    have hsub :
        Filter.Tendsto
          (fun M ↦ EuclideanSpace.single k (1 : 𝕜) -
            partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜)))
          Filter.atTop
          (nhds (EuclideanSpace.single k (1 : 𝕜) - EuclideanSpace.single k (1 : 𝕜))) :=
      Filter.Tendsto.sub tendsto_const_nhds hsum
    rw [sub_self] at hsub
    simpa using hsub.norm
  have hfin (s : Finset (Fin n)) :
      Filter.Tendsto
        (fun M ↦ ∑ k ∈ s,
          ‖EuclideanSpace.single k (1 : 𝕜) -
            partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜))‖)
        Filter.atTop (nhds 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simpa [Finset.sum_insert ha] using (hterm a).add ih
  exact hfin Finset.univ

private lemma inv_sqrt_sub_one_abs_le {μ η : ℝ} (hμ : 1 / 2 ≤ μ) (hdiff : |1 - μ| ≤ η) :
    |(√μ)⁻¹ - 1| ≤ 2 * η := by
  have hμ_pos : 0 < μ := by linarith
  have hs_pos : 0 < √μ := Real.sqrt_pos.mpr hμ_pos
  have hs_ge : 1 / 2 ≤ √μ := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ μ := by linarith
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt hsq
  have hden_ge : 1 / 2 ≤ √μ * (1 + √μ) := by nlinarith
  have hid : (√μ)⁻¹ - 1 = (1 - μ) / (√μ * (1 + √μ)) := by
    have h1s : 1 + √μ ≠ 0 := by linarith
    have hs_sq : √μ * √μ = μ := Real.mul_self_sqrt hμ_pos.le
    field_simp [hs_pos.ne', h1s]
    nlinarith
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < √μ * (1 + √μ))]
  rw [div_le_iff₀ (by positivity : 0 < √μ * (1 + √μ))]
  have hη : 0 ≤ η := (abs_nonneg _).trans hdiff
  nlinarith

private lemma exists_invSqrt_of_close_id {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {S : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hS : S.IsSymmetric) {η : ℝ} (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hclose : ∀ x : EuclideanSpace 𝕜 (Fin n), ‖x - S x‖ ≤ η * ‖x‖) :
    ∃ A : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n),
      A.IsSymmetric ∧
      (∀ x, A (S (A x)) = x) ∧
      (∀ x, ‖A x‖ ≤ 2 * ‖x‖) ∧
      (∀ x, ‖A x - x‖ ≤ 2 * η * ‖x‖) := by
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) := hS.eigenvectorBasis hdim
  let μ : Fin n → ℝ := hS.eigenvalues hdim
  have hμ_close (r : Fin n) : |1 - μ r| ≤ η := by
    have hbr_norm : ‖b r‖ = 1 := b.orthonormal.1 r
    have hSbr : S (b r) = (μ r : 𝕜) • b r := hS.apply_eigenvectorBasis hdim r
    have hsub : b r - S (b r) = ((1 - μ r : ℝ) : 𝕜) • b r := by
      rw [hSbr, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    have hnorm : ‖b r - S (b r)‖ = |1 - μ r| := by
      rw [hsub, norm_smul, RCLike.norm_ofReal, hbr_norm, mul_one]
    rw [← hnorm]
    exact (hclose (b r)).trans_eq (by rw [hbr_norm, mul_one])
  have hμ_ge (r : Fin n) : 1 / 2 ≤ μ r := by
    linarith [(abs_le.mp (hμ_close r)).2, hη_half]
  let c : Fin n → ℝ := fun r ↦ (√(μ r))⁻¹
  have hc_pos (r : Fin n) : 0 < c r :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hμ_ge r]))
  have hc_le (r : Fin n) : c r ≤ 2 := by
    have h1 := inv_sqrt_sub_one_abs_le (hμ_ge r) (hμ_close r)
    linarith [(abs_le.mp h1).2, hη_half]
  have hc_sub (r : Fin n) : |c r - 1| ≤ 2 * η :=
    inv_sqrt_sub_one_abs_le (hμ_ge r) (hμ_close r)
  let A : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    b.toBasis.constr 𝕜 (fun r : Fin n ↦ (c r : 𝕜) • b r)
  have hA_basis (r : Fin n) : A (b r) = (c r : 𝕜) • b r := by
    simp [A, b]
  have hA_basis_symm (r s : Fin n) : ⟪A (b r), b s⟫_𝕜 = ⟪b r, A (b s)⟫_𝕜 := by
    rw [hA_basis r, hA_basis s, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    by_cases hrs : r = s
    · subst hrs; ring
    · simp [orthonormal_iff_ite.mp b.orthonormal, hrs]
  have hA_symm : A.IsSymmetric := by
    intro x y
    have hx : x = ∑ r : Fin n, b.toBasis.repr x r • b r := (b.toBasis.sum_repr x).symm
    have hy : y = ∑ s : Fin n, b.toBasis.repr y s • b s := (b.toBasis.sum_repr y).symm
    conv_lhs => rw [hx, map_sum, sum_inner]
    conv_rhs => rw [hx, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_left]
    congr 1
    conv_lhs => rw [hy, inner_sum]
    conv_rhs => rw [hy, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, inner_smul_right, inner_smul_right, hA_basis_symm r s]
  have hASA : ∀ x, A (S (A x)) = x := by
    have hlin : (A.comp (S.comp A)) = LinearMap.id := by
      refine b.toBasis.ext fun r ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      change A (S (A (b r))) = b r
      rw [hA_basis r, map_smul, hS.apply_eigenvectorBasis hdim r, map_smul, map_smul, hA_basis r]
      rw [smul_smul, smul_smul]
      change ((c r : 𝕜) * (μ r : 𝕜) * (c r : 𝕜)) • b r = b r
      have hprod : (c r : 𝕜) * ((μ r : 𝕜) * (c r : 𝕜)) = 1 := by
        have hμr : 0 < μ r := by linarith [hμ_ge r]
        have hreal : c r * (μ r * c r) = 1 := by
          dsimp [c]
          have hsq : √(μ r) * √(μ r) = μ r := Real.mul_self_sqrt hμr.le
          have hs_ne : √(μ r) ≠ 0 := (Real.sqrt_pos.mpr hμr).ne'
          field_simp [hs_ne]
          nlinarith
        exact_mod_cast hreal
      rw [← mul_assoc] at hprod
      rw [hprod, one_smul]
    intro x
    exact LinearMap.congr_fun hlin x
  have hA_repr (x : EuclideanSpace 𝕜 (Fin n)) (r : Fin n) :
      b.repr (A x) r = (c r : 𝕜) * b.repr x r := by
    have hx : x = ∑ s : Fin n, b.repr x s • b s := (b.sum_repr x).symm
    conv_lhs => rw [hx, map_sum, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, hA_basis, smul_smul,
      OrthonormalBasis.repr_self, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r
      (fun s _ hsr ↦ by simp [hsr.symm])
      (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
    simp [mul_comm]
  have hA_norm (x : EuclideanSpace 𝕜 (Fin n)) : ‖A x‖ ≤ 2 * ‖x‖ := by
    have hsq : ‖A x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      rw [← b.repr.norm_map (A x), ← b.repr.norm_map x, mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [hA_repr x r, norm_mul, RCLike.norm_ofReal, abs_of_pos (hc_pos r), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hc_pos r).le (hc_le r) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  have hA_sub_norm (x : EuclideanSpace 𝕜 (Fin n)) : ‖A x - x‖ ≤ 2 * η * ‖x‖ := by
    have hsq : ‖A x - x‖ ^ 2 ≤ (2 * η * ‖x‖) ^ 2 := by
      rw [← b.repr.norm_map (A x - x), ← b.repr.norm_map x, mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hr : b.repr (A x - x) r = ((c r - 1 : ℝ) : 𝕜) * b.repr x r := by
        rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, hA_repr x r, RCLike.ofReal_sub,
          RCLike.ofReal_one]
        ring
      rw [hr, norm_mul, RCLike.norm_ofReal, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hc_sub r) 2) (sq_nonneg _)
    have hnonneg : 0 ≤ 2 * η * ‖x‖ := by positivity
    nlinarith [norm_nonneg (A x - x), hnonneg]
  exact ⟨A, hA_symm, hASA, hA_norm, hA_sub_norm⟩

private lemma inner_sub_invSqrt_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)} {η : ℝ}
    (hA_norm : ∀ x, ‖A x‖ ≤ 2 * ‖x‖) (hA_sub : ∀ x, ‖A x - x‖ ≤ 2 * η * ‖x‖)
    (x y : EuclideanSpace 𝕜 (Fin n)) :
    ‖⟪y, x⟫_𝕜‖ ≤ ‖⟪A y, A x⟫_𝕜‖ + 6 * η * ‖x‖ * ‖y‖ := by
  have hid : ⟪y, x⟫_𝕜 - ⟪A y, A x⟫_𝕜 = ⟪y - A y, x⟫_𝕜 + ⟪A y, x - A x⟫_𝕜 := by
    rw [inner_sub_left, inner_sub_right]
    ring
  have h1 : ‖⟪y, x⟫_𝕜‖ ≤ ‖⟪A y, A x⟫_𝕜‖ + ‖⟪y, x⟫_𝕜 - ⟪A y, A x⟫_𝕜‖ := by
    have := norm_sub_norm_le ⟪y, x⟫_𝕜 ⟪A y, A x⟫_𝕜
    linarith
  have h2 : ‖⟪y, x⟫_𝕜 - ⟪A y, A x⟫_𝕜‖ ≤ ‖y - A y‖ * ‖x‖ + ‖A y‖ * ‖x - A x‖ := by
    rw [hid]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  have h3 : ‖y - A y‖ * ‖x‖ ≤ 2 * η * ‖y‖ * ‖x‖ := by
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hA_sub y) (norm_nonneg x)
  have h4 : ‖A y‖ * ‖x - A x‖ ≤ (2 * ‖y‖) * (2 * η * ‖x‖) := by
    rw [norm_sub_rev]
    exact mul_le_mul (hA_norm y) (hA_sub x) (norm_nonneg _) (by positivity)
  linarith [show 2 * η * ‖y‖ * ‖x‖ + (2 * ‖y‖) * (2 * η * ‖x‖) = 6 * η * ‖x‖ * ‖y‖ by ring]

private lemma tendsto_range_prod_sum {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f (i, j))
      Filter.atTop (nhds (∑' p : ℕ × ℕ, f p)) := by
  have hcof : Filter.Tendsto (fun M : ℕ ↦ (Finset.range M) ×ˢ (Finset.range M))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro s
    rw [Filter.eventually_atTop]
    refine ⟨s.sup (fun p ↦ max p.1 p.2) + 1, fun M hM p hp ↦ ?_⟩
    have hsup : max p.1 p.2 ≤ s.sup (fun q ↦ max q.1 q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hcomp := hf.hasSum.comp hcof
  refine hcomp.congr fun M ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.sum_product]

private lemma nat_coherence_le_maxProjectionConstant {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {u : ℕ → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ℕ → ℝ} (ht0 : ∀ i : ℕ, 0 ≤ t i) (htsum : HasSum (fun i : ℕ ↦ (t i) ^ 2) 1) :
    (∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) ≤ maxProjectionConstant 𝕜 n := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (1 / 2) (ε / (12 * (n : ℝ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : 6 * η * (n : ℝ) ≤ ε / 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc 6 * η * (n : ℝ)
        ≤ 6 * (ε / (12 * (n : ℝ))) * (n : ℝ) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp [hn_pos.ne']; ring
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) :=
    summable_frame_coherence_prod hu ht0 htsum.summable
  have hlim_r := tendsto_range_prod_sum hprod_sum
  have hlim_err := tendsto_partialFrameOp_basis_err hu
  have hlim_w : Filter.Tendsto (fun M ↦ ∑ i ∈ Finset.range M, (t i) ^ 2)
      Filter.atTop (nhds 1) := htsum.tendsto_sum_nat
  have hev_r : ∀ᶠ M in Filter.atTop,
      (∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) - ε / 2 ≤
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim_r (ε / 2) (by positivity))] with M hM
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hM)).1]
  have hev_err : ∀ᶠ M in Filter.atTop,
      (∑ k : Fin n,
        ‖EuclideanSpace.single k (1 : 𝕜) -
          partialFrameOp u M (EuclideanSpace.single k (1 : 𝕜))‖) ≤ η := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim_err η hη_pos)] with M hM
    have h0 := (abs_lt.mp (by simpa [Real.dist_eq] using hM)).2
    linarith
  have hev_w : ∀ᶠ M in Filter.atTop,
      0 < ∑ i ∈ Finset.range M, (t i) ^ 2 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim_w (1 / 2) (by positivity))] with M hM
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hM)).1]
  obtain ⟨M, hMn, hMr, hMerr, hMw⟩ :=
    ((Filter.eventually_ge_atTop n).and (hev_r.and (hev_err.and hev_w))).exists
  let S : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := partialFrameOp u M
  have hclose : ∀ x : EuclideanSpace 𝕜 (Fin n), ‖x - S x‖ ≤ η * ‖x‖ := fun x ↦
    (norm_sub_partialFrameOp_le u M x).trans
      (mul_le_mul_of_nonneg_right hMerr (norm_nonneg x))
  obtain ⟨A, hA_symm, hASA, hA_norm, hA_sub⟩ :=
    exists_invSqrt_of_close_id (partialFrameOp_isSymmetric u M) hη_pos hη_half hclose
  let uM : Fin M → EuclideanSpace 𝕜 (Fin n) := fun i ↦ A (u i.1)
  have huM_tight : HasTightFrameConstant 𝕜 1 uM := by
    rw [hasTightFrameConstant_fintype_iff]
    intro x
    simp only [one_smul, uM]
    simp_rw [hA_symm (u _) x]
    have hrew : (∑ i : Fin M, ⟪u i.1, A x⟫_𝕜 • A (u i.1)) =
        A (∑ i ∈ Finset.range M, ⟪u i, A x⟫_𝕜 • u i) := by
      rw [sum_range_eq_sum_fin, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    rw [hrew]
    exact hASA x
  let W : ℝ := ∑ i ∈ Finset.range M, (t i) ^ 2
  have hW_pos : 0 < W := hMw
  have hW_le_one : W ≤ 1 := by
    simpa [W, htsum.tsum_eq] using
      htsum.summable.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _
  let tM : Fin M → ℝ := fun i ↦ t i.1 / √W
  have htM0 : ∀ i : Fin M, 0 ≤ tM i := fun i ↦ div_nonneg (ht0 i.1) (Real.sqrt_nonneg W)
  have htMn : ∑ i : Fin M, (tM i) ^ 2 = 1 := by
    simp only [tM, div_pow, Real.sq_sqrt hW_pos.le, ← Finset.sum_div]
    rw [← sum_range_eq_sum_fin (f := fun i ↦ (t i) ^ 2)]
    exact div_self hW_pos.ne'
  have hM_le_max :
      (∑ i : Fin M, ∑ j : Fin M, tM i * tM j * ‖⟪uM j, uM i⟫_𝕜‖) ≤ maxProjectionConstant 𝕜 n := by
    have hrel := maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 hn hMn
    have hmem :
        (∑ i : Fin M, ∑ j : Fin M, tM i * tM j * ‖⟪uM j, uM i⟫_𝕜‖) ≤
          maxRelProjectionConstant 𝕜 n M := by
      rw [hrel]
      exact le_csSup (bddAbove_frame_coherence 𝕜 n M) ⟨uM, tM, huM_tight, htM0, htMn, rfl⟩
    exact hmem.trans (maxRelProjectionConstant_le_maxProjectionConstant 𝕜 hMn)
  have hW_scaled :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, t i * t j * ‖⟪A (u j), A (u i)⟫_𝕜‖) =
        W * ∑ i : Fin M, ∑ j : Fin M, tM i * tM j * ‖⟪uM j, uM i⟫_𝕜‖ := by
    rw [sum_range_eq_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_range_eq_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [tM, uM]
    field_simp [hW_pos.ne']
    rw [Real.sq_sqrt hW_pos.le]
  have htu_sq : (∑ i ∈ Finset.range M, t i * ‖u i‖) ^ 2 ≤ (n : ℝ) := by
    have hsum_tu := summable_mul_norm_of_hasTightFrameConstant hu ht0 htsum.summable
    have hle1 : ∑ i ∈ Finset.range M, t i * ‖u i‖ ≤ ∑' i : ℕ, t i * ‖u i‖ :=
      hsum_tu.sum_le_tsum (Finset.range M) fun i _ ↦ mul_nonneg (ht0 i) (norm_nonneg _)
    have hsq1 : (∑ i ∈ Finset.range M, t i * ‖u i‖) ^ 2 ≤ (∑' i : ℕ, t i * ‖u i‖) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht0 i) (norm_nonneg _)) hle1 2
    have hsq2 := sq_tsum_mul_norm_le_of_hasTightFrameConstant hu ht0 htsum.summable
    rw [htsum.tsum_eq, one_mul] at hsq2
    exact hsq1.trans hsq2
  have htrunc_le :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, t i * t j * ‖⟪u j, u i⟫_𝕜‖) ≤
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, t i * t j * ‖⟪A (u j), A (u i)⟫_𝕜‖) +
          6 * η * (∑ i ∈ Finset.range M, t i * ‖u i‖) ^ 2 := by
    have hsq_exp :
        6 * η * (∑ i ∈ Finset.range M, t i * ‖u i‖) ^ 2 =
          ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
            t i * t j * (6 * η * ‖u i‖ * ‖u j‖) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq_exp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (inner_sub_invSqrt_le hA_norm hA_sub (u i) (u j))
      (mul_nonneg (ht0 i) (ht0 j))
  have hmax_nonneg : 0 ≤ maxProjectionConstant 𝕜 n :=
    zero_le_one.trans (one_le_maxProjectionConstant 𝕜 hn)
  have hW_bound :
      W * (∑ i : Fin M, ∑ j : Fin M, tM i * tM j * ‖⟪uM j, uM i⟫_𝕜‖) ≤
        maxProjectionConstant 𝕜 n := by
    calc W * (∑ i : Fin M, ∑ j : Fin M, tM i * tM j * ‖⟪uM j, uM i⟫_𝕜‖)
        ≤ W * maxProjectionConstant 𝕜 n :=
          mul_le_mul_of_nonneg_left hM_le_max hW_pos.le
      _ ≤ 1 * maxProjectionConstant 𝕜 n :=
          mul_le_mul_of_nonneg_right hW_le_one hmax_nonneg
      _ = maxProjectionConstant 𝕜 n := one_mul _
  have herr_bound : 6 * η * (∑ i ∈ Finset.range M, t i * ‖u i‖) ^ 2 ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left htu_sq (by positivity)).trans hη_eps
  linarith [hMr, htrunc_le, hW_scaled, hW_bound, herr_bound]

end Helpers

/-! ### 2. $N = \infty$ Variational Tight-Frame Formula -/

section InfiniteVariationalFormula

/-- The set of pairwise weighted coherence sums
$\sum_{i, j = 1}^{\infty} t_i t_j |\langle u_i, u_j \rangle|$ over all countable `1`-tight frames
`u : ℕ → EuclideanSpace 𝕜 (Fin n)` and nonnegative `ℓ₂`-unit weights `t : ℕ → ℝ`. -/
noncomputable def natFrameCoherenceSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (u : ℕ → EuclideanSpace 𝕜 (Fin n)) (t : ℕ → ℝ),
    HasTightFrameConstant 𝕜 1 u ∧ (∀ i : ℕ, 0 ≤ t i) ∧ HasSum (fun i : ℕ ↦ (t i) ^ 2) 1 ∧
    r = ∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖}

/-- Defining formula for `natFrameCoherenceSet`. -/
theorem natFrameCoherenceSet_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    natFrameCoherenceSet 𝕜 n =
      {r : ℝ | ∃ (u : ℕ → EuclideanSpace 𝕜 (Fin n)) (t : ℕ → ℝ),
        HasTightFrameConstant 𝕜 1 u ∧ (∀ i : ℕ, 0 ≤ t i) ∧ HasSum (fun i : ℕ ↦ (t i) ^ 2) 1 ∧
        r = ∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖} := by rfl

/-- For `1 ≤ n`, `natFrameCoherenceSet 𝕜 n` is nonempty (witnessed by zero-padding the standard
orthonormal basis of `EuclideanSpace 𝕜 (Fin n)` with `t = Pi.single 0 1`). -/
theorem nonempty_natFrameCoherenceSet (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    (natFrameCoherenceSet 𝕜 n).Nonempty := by
  obtain ⟨_, u₀, hu₀, _⟩ := nonempty_quasimaxRelProjectionConstant_set 𝕜 (le_rfl : n ≤ n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let t₀ : Fin n → ℝ := Pi.single i₀ 1
  have ht₀0 : ∀ i : Fin n, 0 ≤ t₀ i := fun i ↦ by
    dsimp [t₀]
    by_cases hi : i = i₀ <;> simp [hi]
  have ht₀n : ∑ i : Fin n, (t₀ i) ^ 2 = 1 := by
    dsimp [t₀]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp
  exact ⟨_, _, _, fin_ext_hasTightFrameConstant hu₀,
    fun i ↦ by by_cases hi : i < n <;> simp [hi, ht₀0],
    fin_ext_hasSum_sq ht₀n, rfl⟩

/-- For `1 ≤ n`, `natFrameCoherenceSet 𝕜 n` is bounded above by `(n : ℝ)`. -/
theorem bddAbove_natFrameCoherenceSet (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (_hn : 1 ≤ n) :
    BddAbove (natFrameCoherenceSet 𝕜 n) := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨u, t, hu, ht0, htsum, rfl⟩
  have htu := summable_mul_norm_of_hasTightFrameConstant hu ht0 htsum.summable
  have hprod := summable_frame_coherence_prod hu ht0 htsum.summable
  have hmul_sum : Summable (fun p : ℕ × ℕ ↦ (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖)) :=
    htu.mul_of_nonneg htu
      (fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _))
      (fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _))
  have hle_prod :
      (∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) ≤
        ∑' p : ℕ × ℕ, (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖) := by
    refine hprod.tsum_le_tsum (fun p ↦ ?_) hmul_sum
    have hcs : ‖⟪u p.2, u p.1⟫_𝕜‖ ≤ ‖u p.1‖ * ‖u p.2‖ := by
      rw [norm_inner_symm]
      exact norm_inner_le_norm (u p.1) (u p.2)
    calc t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖
        ≤ t p.1 * t p.2 * (‖u p.1‖ * ‖u p.2‖) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (ht0 p.1) (ht0 p.2))
      _ = (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖) := by ring
  have htsum_sq :
      (∑' p : ℕ × ℕ, (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖)) =
        (∑' i : ℕ, t i * ‖u i‖) ^ 2 := by
    rw [← htu.tsum_mul_tsum htu, sq]
    exact hmul_sum
  have hcs := sq_tsum_mul_norm_le_of_hasTightFrameConstant hu ht0 htsum.summable
  rw [htsum.tsum_eq, one_mul] at hcs
  exact hle_prod.trans (htsum_sq ▸ hcs)

/-- **$N = \infty$ variational tight-frame formula for $\lambda_{\mathbb{K}}(n)$**: for every
`1 ≤ n`, the maximal absolute projection constant `maxProjectionConstant 𝕜 n` equals the supremum
of `∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖` over all `1`-tight frames
`u : ℕ → EuclideanSpace 𝕜 (Fin n)` and nonnegative `ℓ₂`-unit weights `t : ℕ → ℝ`. -/
theorem maxProjectionConstant_eq_sSup_natFrameCoherenceSet (𝕜 : Type u) [RCLike 𝕜] {n : ℕ}
    (hn : 1 ≤ n) :
    maxProjectionConstant 𝕜 n = sSup (natFrameCoherenceSet 𝕜 n) := by
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto (tendsto_maxRelProjectionConstant 𝕜 n) ?_
    rw [Filter.eventually_atTop]
    refine ⟨n, fun N hN ↦ ?_⟩
    rw [maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 hn hN]
    obtain ⟨u₀, t₀, hu₀, ht₀0, ht₀n, _⟩ := exists_isMax_frame_coherence 𝕜 hn hN
    refine csSup_le ⟨_, u₀, t₀, hu₀, ht₀0, ht₀n, rfl⟩ ?_
    rintro _ ⟨u, t, hu, ht0, htn, rfl⟩
    rw [← fin_ext_tsum_coherence u t]
    exact le_csSup (bddAbove_natFrameCoherenceSet 𝕜 hn)
      ⟨_, _, fin_ext_hasTightFrameConstant hu,
        fun i ↦ by by_cases hi : i < N <;> simp [hi, ht0],
        fin_ext_hasSum_sq htn, rfl⟩
  · refine csSup_le (nonempty_natFrameCoherenceSet 𝕜 hn) ?_
    rintro _ ⟨u, t, hu, ht0, htsum, rfl⟩
    exact nat_coherence_le_maxProjectionConstant hn hu ht0 htsum

/-- Variational tight-frame upper bound on the absolute projection constant of every
`n`-dimensional normed space `X` over `𝕜` (`1 ≤ n`). -/
theorem projectionConstant_le_sSup_natFrameCoherenceSet {𝕜 : Type u} [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕜 X = n) :
    (NormedSpace.projectionConstant 𝕜 X).toReal ≤ sSup (natFrameCoherenceSet 𝕜 n) :=
  (le_maxProjectionConstant_of_finrank_eq X hdim).trans
    (maxProjectionConstant_eq_sSup_natFrameCoherenceSet 𝕜 hn).le

/-- Attainment of the $N = \infty$ tight-frame coherence supremum by an `n`-dimensional subspace of
`lp (fun _ : ℕ ↦ 𝕜) ∞` (`1 ≤ n`). -/
theorem exists_submodule_lp_top_projectionConstant_eq_sSup_natFrameCoherenceSet (𝕜 : Type u)
    [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
      (NormedSpace.projectionConstant 𝕜 Y).toReal = sSup (natFrameCoherenceSet 𝕜 n) := by
  obtain ⟨Y, hfd, hdim, hpc⟩ := exists_submodule_lp_top_eq_maxProjectionConstant 𝕜 n
  exact ⟨Y, hfd, hdim, hpc.trans (maxProjectionConstant_eq_sSup_natFrameCoherenceSet 𝕜 hn)⟩

end InfiniteVariationalFormula

end Papers.arxiv_2505_24526
