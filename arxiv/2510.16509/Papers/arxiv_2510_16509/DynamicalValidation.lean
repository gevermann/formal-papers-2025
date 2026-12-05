/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, Chang Hyunwoong, Preskella
   Mrad, "A Bayesian Framework for Symmetry Inference in Chaotic Attractors", arXiv:2510.16509
   (v1), https://arxiv.org/abs/2510.16509. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import «Papers».arxiv_2510_16509.BayesianCost
public import «Papers».arxiv_2510_16509.DihedralGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Dynamical Validation, Synthetic Point Clouds, and Hilbert Phase Embeddings

Formalizes Section 4 ("Numerical Validation", `main.tex:187-317`) and supplies non-degenerate
joint-hypothesis witnesses for Propositions 1–3 (`main.tex:90-171`) of Ghanem, Hyunwoong, and Mrad
(`arXiv:2510.16509v1`):

## Main declarations

* `Papers.«arxiv-2510.16509».chossatGolubitskyMap`,
  `Papers.«arxiv-2510.16509».chossatGolubitsky_isEquivariantMap`, and
  `Papers.«arxiv-2510.16509».chossatGolubitsky_benchmark_d3_equivariant`: the Chossat-Golubitsky
  planar map (`\eqref{eq:cg_map}`, `main.tex:195`) and its $D_n$-equivariance (`main.tex:197`).
* `Papers.«arxiv-2510.16509».orbitReplicatedCloud`,
  `Papers.«arxiv-2510.16509».card_orbitReplicatedCloud_d12`,
  `Papers.«arxiv-2510.16509».orbitCost_orbitReplicatedCloud_eq_zero`,
  `Papers.«arxiv-2510.16509».orbitCost_orbitReplicatedCloud_d12_subgroups`, and
  `Papers.«arxiv-2510.16509».gibbsPosterior_orbitReplicatedCloud_eq`: orbit-replicated
  $G$-invariant point clouds (`main.tex:231-240`) with zero cost on $D_d \le D_{12}$
  ($d \mid 12$).
* `Papers.«arxiv-2510.16509».compoundProposal`, `Papers.«arxiv-2510.16509».compoundProposalMatrix`,
  `Papers.«arxiv-2510.16509».compoundProposalMatrix_mem_rowStochastic`, and
  `Papers.«arxiv-2510.16509».compoundProposalMatrix_mh_stationary`: compound local-plus-jump MCMC
  proposal kernel (`main.tex:252`) bridged to `mhTransitionMatrix`.
* `Papers.«arxiv-2510.16509».hilbertQuadrature`, `Papers.«arxiv-2510.16509».analyticSignal`,
  `Papers.«arxiv-2510.16509».instantaneousPhase`,
  `Papers.«arxiv-2510.16509».unitCircleEmbedding`, and
  `Papers.«arxiv-2510.16509».exists_analyticSignal_quadrature_ne_zero`: principal-value Hilbert
  analytic signal (`Complex.hilbertTransformPV`), unit-circle phase embedding, and non-triviality
  witness (`main.tex:270-273`).
* `Papers.«arxiv-2510.16509».parallelTemperingSwapProb` and
  `Papers.«arxiv-2510.16509».parallelTemperingSwap_detailed_balance`: MC$^3$ / parallel tempering
  swap acceptance probability and product-posterior detailed balance (`main.tex:284`).
* `Papers.«arxiv-2510.16509».conjugation_order_matters_for_nonnormal_subgroup`,
  `Papers.«arxiv-2510.16509».occams_razor_witness`, and
  `Papers.«arxiv-2510.16509».stability_to_perturbations_witness`: non-degenerate `Fin 2 → ℂ`
  witnesses for Propositions 1–3 and the `main.tex:119` vs. `main.tex:125` conjugation order.

## Source correspondence

* Section 4.1 (`main.tex:191-197`, `\eqref{eq:cg_map}`): `chossatGolubitskyMap*`.
* Section 4.2 (`main.tex:230-262`): `orbitReplicatedCloud*`, `card_orbitReplicatedCloud_d12`,
  `orbitCost_orbitReplicatedCloud*`, `gibbsPosterior_orbitReplicatedCloud_eq`,
  `compoundProposal*`, `compoundProposalMatrix*`.
* Section 4.3 (`main.tex:269-286`): `hilbertQuadrature*`, `analyticSignal*`,
  `instantaneousPhase*`, `unitCircleEmbedding*`, `exists_analyticSignal_quadrature_ne_zero`,
  `parallelTemperingSwap*`.
-/

public section

namespace Papers.arxiv_2510_16509

open scoped BigOperators Matrix ContDiff

attribute [local instance] instMulActionDihedralComplex

/-! ### Section 4.1: The Chossat-Golubitsky $D_n$-Equivariant Map -/

section ChossatGolubitsky

/-- The Chossat-Golubitsky family of planar maps (`\eqref{eq:cg_map}`, `main.tex:195`):
`f(z) = (α |z|^2 + β (z^n + \bar{z}^n)/2 + λ) z + γ \bar{z}^{n-1}`. -/
noncomputable def chossatGolubitskyMap (α β γ lam : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (((α * ‖z‖ ^ 2 : ℝ) : ℂ) + (β : ℂ) * (z ^ n + star z ^ n) / 2 + (lam : ℂ)) * z +
    (γ : ℂ) * star z ^ (n - 1)

theorem chossatGolubitskyMap_def (α β γ lam : ℝ) (n : ℕ) (z : ℂ) :
    chossatGolubitskyMap α β γ lam n z =
      (((α * ‖z‖ ^ 2 : ℝ) : ℂ) + (β : ℂ) * (z ^ n + star z ^ n) / 2 + (lam : ℂ)) * z +
        (γ : ℂ) * star z ^ (n - 1) := by
  unfold chossatGolubitskyMap
  rfl

private lemma dihedralRoot_pow_val_pow_nat (n : ℕ) [NeZero n] (k : ZMod n) :
    (dihedralRoot n ^ k.val) ^ n = 1 := by
  rw [← pow_mul, mul_comm k.val n, pow_mul, dihedralRoot_pow_nat, one_pow]

private lemma dihedralRoot_pow_mul_star_self (n : ℕ) (k : ZMod n) :
    dihedralRoot n ^ k.val * star (dihedralRoot n ^ k.val) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
    norm_dihedralRoot, one_pow, one_pow, Complex.ofReal_one]

private lemma star_dihedralRoot_pow_pred {n : ℕ} (hn : 1 ≤ n) (k : ZMod n) :
    star (dihedralRoot n ^ k.val) ^ (n - 1) = dihedralRoot n ^ k.val := by
  have : NeZero n := ⟨by omega⟩
  have hpow_n : (dihedralRoot n ^ k.val) ^ n = (dihedralRoot n ^ k.val) ^ (n - 1 + 1) :=
    congrArg ((dihedralRoot n ^ k.val) ^ ·) (Nat.sub_add_cancel hn).symm
  have h1 : (dihedralRoot n ^ k.val) ^ n * star (dihedralRoot n ^ k.val) ^ (n - 1) =
      star (dihedralRoot n ^ k.val) ^ (n - 1) := by
    rw [dihedralRoot_pow_val_pow_nat, one_mul]
  have h2 : (dihedralRoot n ^ k.val) ^ n * star (dihedralRoot n ^ k.val) ^ (n - 1) =
      dihedralRoot n ^ k.val := by
    calc (dihedralRoot n ^ k.val) ^ n * star (dihedralRoot n ^ k.val) ^ (n - 1)
        = (dihedralRoot n ^ k.val) ^ (n - 1 + 1) * star (dihedralRoot n ^ k.val) ^ (n - 1) := by
          rw [hpow_n]
      _ = dihedralRoot n ^ k.val *
            ((dihedralRoot n ^ k.val) ^ (n - 1) * star (dihedralRoot n ^ k.val) ^ (n - 1)) := by
          rw [pow_succ']
          ring
      _ = dihedralRoot n ^ k.val := by
          rw [← mul_pow, dihedralRoot_pow_mul_star_self, one_pow, mul_one]
  exact h1.symm.trans h2

/-- **$D_n$-equivariance of the Chossat-Golubitsky map (`main.tex:193-196`)**: for all real
parameters `α, β, γ, λ` and every `n ≥ 1`, `chossatGolubitskyMap α β γ lam n` is
`DihedralGroup n`-equivariant. -/
theorem chossatGolubitsky_isEquivariantMap (α β γ lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    isEquivariantMap (G := DihedralGroup n) (chossatGolubitskyMap α β γ lam n) := by
  have : NeZero n := ⟨by omega⟩
  rw [dihedralComplex_isEquivariantMap_iff]
  refine ⟨fun k z ↦ ?_, fun k z ↦ ?_⟩
  · set ζ : ℂ := dihedralRoot n ^ k.val
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, norm_dihedralRoot]
    have hζ_pow : ζ ^ n = 1 := dihedralRoot_pow_val_pow_nat n k
    have hζ_star_pow : star ζ ^ n = 1 := by rw [← star_pow, hζ_pow, star_one]
    have hζ_pred : star ζ ^ (n - 1) = ζ := star_dihedralRoot_pow_pred hn k
    simp only [chossatGolubitskyMap, norm_mul, hζ_norm, one_mul, mul_pow, star_mul',
      hζ_pow, hζ_star_pow, hζ_pred]
    ring
  · set ζ : ℂ := dihedralRoot n ^ k.val
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, norm_dihedralRoot]
    have hζ_pow : ζ ^ n = 1 := dihedralRoot_pow_val_pow_nat n k
    have hζ_star_pow : star ζ ^ n = 1 := by rw [← star_pow, hζ_pow, star_one]
    have hζ_pred : star ζ ^ (n - 1) = ζ := star_dihedralRoot_pow_pred hn k
    simp only [chossatGolubitskyMap, norm_mul, norm_star, hζ_norm, one_mul, mul_pow, star_mul',
      star_pow, star_star, hζ_pow, hζ_star_pow, hζ_pred, star_add, star_div₀]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofNat]
    ring

/-- The benchmark Chossat-Golubitsky system (`α = 1, β = 0, γ = 0.5, λ = -1.804, n = 3`,
`main.tex:197`) is `DihedralGroup 3`-equivariant. -/
theorem chossatGolubitsky_benchmark_d3_equivariant :
    isEquivariantMap (G := DihedralGroup 3)
      (chossatGolubitskyMap 1 0 (1 / 2) (-1804 / 1000) 3) :=
  chossatGolubitsky_isEquivariantMap 1 0 (1 / 2) (-1804 / 1000) (by decide)

end ChossatGolubitsky

/-! ### Section 4.2: Orbit-Replicated Point Clouds & Compound MCMC Proposal -/

section SyntheticPointCloudsAndMCMC

/-- Replicate a finite motif `M : Fin m → E` across all elements of a finite group `G`, producing
a point cloud of `m * Fintype.card G` points (`main.tex:231`). -/
noncomputable def orbitReplicatedCloud {G E : Type*} [Group G] [Fintype G] [MulAction G E]
    {m : ℕ} (M : Fin m → E) : Fin (m * Fintype.card G) → E :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    (Fintype.equivFin G).symm p.2 • M p.1

theorem orbitReplicatedCloud_def {G E : Type*} [Group G] [Fintype G] [MulAction G E]
    {m : ℕ} (M : Fin m → E) (idx : Fin (m * Fintype.card G)) :
    orbitReplicatedCloud (G := G) M idx =
      let p := finProdFinEquiv.symm idx
      (Fintype.equivFin G).symm p.2 • M p.1 := by
  unfold orbitReplicatedCloud
  rfl

/-- Replicating an `8`-point motif across all `24` elements of `D_{12}` produces a point cloud of
`192` points (`main.tex:231`). -/
theorem card_orbitReplicatedCloud_d12 :
    8 * Fintype.card (DihedralGroup 12) = 192 := by
  rw [DihedralGroup.card]

private noncomputable def leftMulIndexPerm {G : Type*} [Group G] [Fintype G]
    (m : ℕ) (h : G) : Equiv.Perm (Fin (m * Fintype.card G)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.refl (Fin m)).prodCongr
      ((Fintype.equivFin G).symm.trans ((Equiv.mulLeft h).trans (Fintype.equivFin G))) |>.trans
      finProdFinEquiv)

private lemma smul_orbitReplicatedCloud_eq_comp_perm {G E : Type*} [Group G] [Fintype G]
    [MulAction G E] {m : ℕ} (M : Fin m → E) (h : G) :
    h • orbitReplicatedCloud (G := G) M =
      orbitReplicatedCloud (G := G) M ∘ leftMulIndexPerm m h := by
  ext idx
  simp only [Pi.smul_apply, orbitReplicatedCloud, leftMulIndexPerm, Function.comp_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, Equiv.coe_mulLeft, mul_smul]

private lemma symmWassersteinDist_eq_zero_of_sq_le_zero {E : Type*} [PseudoMetricSpace E]
    {N : ℕ} {X Y : Fin N → E} (hsq : symmWassersteinDist X Y ^ 2 ≤ 0) :
    symmWassersteinDist X Y = 0 :=
  sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- Every element `h : G` has zero symmetrized Wasserstein distance between `X` and `h • X`
when `X = orbitReplicatedCloud M`. -/
theorem symmWassersteinDist_orbitReplicatedCloud_eq_zero {G E : Type*} [Group G] [Fintype G]
    [MulAction G E] [PseudoMetricSpace E] {m : ℕ} (M : Fin m → E) (h : G) :
    symmWassersteinDist (orbitReplicatedCloud (G := G) M)
      (h • orbitReplicatedCloud (G := G) M) = 0 := by
  refine symmWassersteinDist_eq_zero_of_sq_le_zero ?_
  rw [symmWassersteinDist_sq_eq_iInf_perm]
  have hsum :
      ∑ i : Fin (m * Fintype.card G),
        dist (orbitReplicatedCloud (G := G) M i)
          ((h • orbitReplicatedCloud (G := G) M) ((leftMulIndexPerm m h)⁻¹ i)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_orbitReplicatedCloud_eq_comp_perm, Function.comp_apply]
    change dist (orbitReplicatedCloud (G := G) M i)
      (orbitReplicatedCloud (G := G) M
        ((leftMulIndexPerm m h) ((leftMulIndexPerm m h).symm i))) ^ 2 = 0
    rw [Equiv.apply_symm_apply, dist_self]
    norm_num
  calc ((m * Fintype.card G : ℕ) : ℝ)⁻¹ *
        ⨅ σ : Equiv.Perm (Fin (m * Fintype.card G)),
          ∑ i : Fin (m * Fintype.card G),
            dist (orbitReplicatedCloud (G := G) M i)
              ((h • orbitReplicatedCloud (G := G) M) (σ i)) ^ 2
      ≤ ((m * Fintype.card G : ℕ) : ℝ)⁻¹ * 0 := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_left
          (ciInf_le (Finite.bddBelow_range _) (leftMulIndexPerm m h)⁻¹)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 0 := mul_zero _

/-- **Zero cost on all subgroups (`main.tex:239`)**: an orbit-replicated `G`-invariant point
cloud has zero orbit cost `𝒞(H, orbitReplicatedCloud M) = 0` for every subgroup `H ≤ G`. -/
theorem orbitCost_orbitReplicatedCloud_eq_zero {G E : Type*} [Group G] [Fintype G]
    [MulAction G E] [PseudoMetricSpace E] {m : ℕ} (M : Fin m → E) (H : Subgroup G)
    [Fintype H] :
    orbitCost H (orbitReplicatedCloud (G := G) M) = 0 := by
  rw [orbitCost_def]
  have hsum :
      ∑ σ : H,
        symmWassersteinDist (orbitReplicatedCloud (G := G) M)
          ((σ : G) • orbitReplicatedCloud (G := G) M) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [symmWassersteinDist_orbitReplicatedCloud_eq_zero M (σ : G)]
    norm_num
  rw [hsum, mul_zero]

/-- A `D_{12}`-orbit-replicated `8`-point motif has zero orbit cost on every nested dihedral
subgroup `D_d ≤ D_{12}` (`d ∣ 12`, including `D_2, D_3, D_4, D_6, D_{12}`, `main.tex:239`). -/
theorem orbitCost_orbitReplicatedCloud_d12_subgroups (M : Fin 8 → ℂ) {d : ℕ} [NeZero d]
    (hd : d ∣ 12) [Fintype (dihedralSubgroupOfDvd hd)] :
    orbitCost (dihedralSubgroupOfDvd hd)
      (orbitReplicatedCloud (G := DihedralGroup 12) M) = 0 :=
  orbitCost_orbitReplicatedCloud_eq_zero M (dihedralSubgroupOfDvd hd)

/-- For an orbit-replicated `G`-invariant point cloud, every candidate subgroup `cand i ≤ G`
receives equal Gibbs posterior probability (`main.tex:239`). -/
theorem gibbsPosterior_orbitReplicatedCloud_eq {G E ι : Type*} [Group G] [Fintype G]
    [MulAction G E] [PseudoMetricSpace E] [Fintype ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {m : ℕ} (M : Fin m → E) (i j : ι) :
    gibbsPosterior cand lam (orbitReplicatedCloud (G := G) M) i =
      gibbsPosterior cand lam (orbitReplicatedCloud (G := G) M) j := by
  rw [gibbsPosterior_def, gibbsPosterior_def, gibbsWeight_def, gibbsWeight_def,
    orbitCost_orbitReplicatedCloud_eq_zero M (cand i),
    orbitCost_orbitReplicatedCloud_eq_zero M (cand j)]

/-- Compound MCMC proposal kernel (`main.tex:252`): combines a symmetric local proposal `qLocal`
with weight `wLocal` (e.g. `0.95`) and a uniform global jump across all states with weight
`1 - wLocal` (e.g. `0.05`). -/
noncomputable def compoundProposal {ι : Type*} [Fintype ι] (wLocal : ℝ) (qLocal : ι → ι → ℝ)
    (i j : ι) : ℝ :=
  wLocal * qLocal i j + (1 - wLocal) * (1 / (Fintype.card ι : ℝ))

theorem compoundProposal_def {ι : Type*} [Fintype ι] (wLocal : ℝ) (qLocal : ι → ι → ℝ)
    (i j : ι) :
    compoundProposal wLocal qLocal i j =
      wLocal * qLocal i j + (1 - wLocal) * (1 / (Fintype.card ι : ℝ)) := by
  unfold compoundProposal
  rfl

/-- If the local kernel `qLocal` is symmetric, then `compoundProposal wLocal qLocal` is
symmetric. -/
theorem compoundProposal_symm {ι : Type*} [Fintype ι] (wLocal : ℝ) {qLocal : ι → ι → ℝ}
    (hq : ∀ i j, qLocal i j = qLocal j i) (i j : ι) :
    compoundProposal wLocal qLocal i j = compoundProposal wLocal qLocal j i := by
  unfold compoundProposal
  rw [hq i j]

/-- For `0 ≤ wLocal < 1` and a nonnegative local kernel on a nonempty finite state space,
every transition under `compoundProposal` has strictly positive probability. -/
theorem compoundProposal_pos {ι : Type*} [Fintype ι] [Nonempty ι] {wLocal : ℝ}
    (hw0 : 0 ≤ wLocal) (hw1 : wLocal < 1) {qLocal : ι → ι → ℝ}
    (hq : ∀ i j, 0 ≤ qLocal i j) (i j : ι) :
    0 < compoundProposal wLocal qLocal i j := by
  unfold compoundProposal
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 0 ≤ wLocal * qLocal i j := mul_nonneg hw0 (hq i j)
  have h2 : 0 < (1 - wLocal) * (1 / (Fintype.card ι : ℝ)) :=
    mul_pos (sub_pos.mpr hw1) (one_div_pos.mpr hcard)
  linarith

/-- If every row of `qLocal` sums to `1`, then every row of `compoundProposal wLocal qLocal`
sums to `1` on any nonempty finite state space. -/
theorem compoundProposal_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] (wLocal : ℝ)
    {qLocal : ι → ι → ℝ} (hq : ∀ i, ∑ j : ι, qLocal i j = 1) (i : ι) :
    ∑ j : ι, compoundProposal wLocal qLocal i j = 1 := by
  unfold compoundProposal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq i, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]
  ring

/-- Metropolis-Hastings detailed balance for the compound local-plus-jump proposal kernel
(`main.tex:252`). -/
theorem compoundProposal_detailed_balance {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) (wLocal : ℝ)
    {qLocal : ι → ι → ℝ} (hq : ∀ i j, qLocal i j = qLocal j i) (i j : ι) :
    gibbsPosterior cand lam X i * compoundProposal wLocal qLocal i j *
        mhAcceptanceProb cand lam X i j =
      gibbsPosterior cand lam X j * compoundProposal wLocal qLocal j i *
        mhAcceptanceProb cand lam X j i :=
  mh_detailed_balance cand lam X (compoundProposal_symm wLocal hq) i j

/-- Matrix representation of the compound local-plus-jump MCMC proposal kernel (`main.tex:252`). -/
noncomputable def compoundProposalMatrix {ι : Type*} [Fintype ι] (wLocal : ℝ)
    (qLocal : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (compoundProposal wLocal qLocal)

theorem compoundProposalMatrix_def {ι : Type*} [Fintype ι] (wLocal : ℝ)
    (qLocal : ι → ι → ℝ) :
    compoundProposalMatrix wLocal qLocal = Matrix.of (compoundProposal wLocal qLocal) := by
  unfold compoundProposalMatrix
  rfl

/-- When `0 ≤ wLocal ≤ 1` and `qLocal` is a row-stochastic transition kernel on a nonempty finite
state space, `compoundProposalMatrix wLocal qLocal` belongs to `Matrix.rowStochastic ℝ ι`. -/
theorem compoundProposalMatrix_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {wLocal : ℝ} (hw0 : 0 ≤ wLocal) (hw1 : wLocal ≤ 1)
    {qLocal : ι → ι → ℝ} (hq0 : ∀ i j, 0 ≤ qLocal i j)
    (hq1 : ∀ i, ∑ j : ι, qLocal i j = 1) :
    compoundProposalMatrix wLocal qLocal ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [compoundProposalMatrix, Matrix.of_apply, compoundProposal]
    have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    exact add_nonneg (mul_nonneg hw0 (hq0 i j))
      (mul_nonneg (sub_nonneg.mpr hw1) (one_div_nonneg.mpr hcard))
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, compoundProposalMatrix,
      Matrix.of_apply]
    exact compoundProposal_sum_eq_one wLocal hq1 i

/-- The Gibbs posterior `gibbsPosterior` is a stationary distribution of the Metropolis-Hastings
Markov chain driven by `compoundProposalMatrix`. -/
theorem compoundProposalMatrix_mh_stationary {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E)
    (wLocal : ℝ) (qLocal : ι → ι → ℝ) :
    gibbsPosterior cand lam X ᵥ*
        mhTransitionMatrix cand lam X (compoundProposalMatrix wLocal qLocal) =
      gibbsPosterior cand lam X :=
  mhTransitionMatrix_stationary cand lam X (compoundProposalMatrix wLocal qLocal)

end SyntheticPointCloudsAndMCMC

/-! ### Section 4.3: Analytic Signal, Instantaneous Phase, Unit-Circle Embedding & MC³ -/

section HilbertPhaseEmbedding

/-- The Hilbert-transform quadrature component `H(A)(t)` of a real signal `A : ℝ → ℝ`,
defined via the canonical principal-value Hilbert transform `Complex.hilbertTransformPV`
(`main.tex:271`). -/
noncomputable def hilbertQuadrature (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Complex.hilbertTransformPV (fun s ↦ (A s : ℂ)) t).re

theorem hilbertQuadrature_def (A : ℝ → ℝ) (t : ℝ) :
    hilbertQuadrature A t = (Complex.hilbertTransformPV (fun s ↦ (A s : ℂ)) t).re := by
  unfold hilbertQuadrature
  rfl

/-- The analytic signal `Z(t) := A(t) + i H(A(t))` formed from a real signal `A` and its
Hilbert-transform quadrature component `hilbertQuadrature A` (`main.tex:271`). -/
noncomputable def analyticSignal (A : ℝ → ℝ) (t : ℝ) : ℂ :=
  (A t : ℂ) + (hilbertQuadrature A t : ℂ) * Complex.I

theorem analyticSignal_def (A : ℝ → ℝ) (t : ℝ) :
    analyticSignal A t = (A t : ℂ) + (hilbertQuadrature A t : ℂ) * Complex.I := by
  unfold analyticSignal
  rfl

/-- For a compactly supported `C^1` real signal `A`, the principal-value Hilbert transform of
`s ↦ (A s : ℂ)` is purely real, so `Z(t) = A(t) + Complex.hilbertTransformPV (A ·) t * I`. -/
theorem analyticSignal_eq_add_I_mul_hilbertTransformPV {A : ℝ → ℝ}
    (hsu : HasCompactSupport A) (hA : ContDiff ℝ 1 A) (t : ℝ) :
    analyticSignal A t =
      (A t : ℂ) + Complex.hilbertTransformPV (fun s ↦ (A s : ℂ)) t * Complex.I := by
  rw [analyticSignal_def, hilbertQuadrature_def]
  congr 2
  apply Complex.ext
  · simp
  · simp [Complex.hilbertTransformPV_real_im_eq_zero hsu hA t]

/-- The instantaneous phase `φ(t) := arg(Z(t))` (`main.tex:273`). -/
noncomputable def instantaneousPhase (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  Complex.arg (analyticSignal A t)

theorem instantaneousPhase_def (A : ℝ → ℝ) (t : ℝ) :
    instantaneousPhase A t = Complex.arg (analyticSignal A t) := by
  unfold instantaneousPhase
  rfl

/-- The unit-circle phase embedding `t ↦ e^{i φ(t)}` (`main.tex:273`). -/
noncomputable def unitCircleEmbedding (A : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp ((instantaneousPhase A t : ℂ) * Complex.I)

theorem unitCircleEmbedding_def (A : ℝ → ℝ) (t : ℝ) :
    unitCircleEmbedding A t = Complex.exp ((instantaneousPhase A t : ℂ) * Complex.I) := by
  unfold unitCircleEmbedding
  rfl

/-- Every point on the phase embedding lies on the unit circle `|e^{i φ(t)}| = 1`
(`main.tex:273`). -/
@[simp]
theorem norm_unitCircleEmbedding (A : ℝ → ℝ) (t : ℝ) :
    ‖unitCircleEmbedding A t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (instantaneousPhase A t)

/-- Polar decomposition relating the analytic signal to its unit-circle embedding:
`Z(t) = ‖Z(t)‖ * e^{i φ(t)}`. -/
theorem analyticSignal_eq_norm_mul_unitCircleEmbedding (A : ℝ → ℝ) (t : ℝ) :
    analyticSignal A t = (‖analyticSignal A t‖ : ℂ) * unitCircleEmbedding A t :=
  (Complex.norm_mul_exp_arg_mul_I (analyticSignal A t)).symm

/-- Whenever `Z(t) ≠ 0`, the unit-circle embedding equals the radial projection `Z(t) / ‖Z(t)‖`. -/
theorem unitCircleEmbedding_eq_div_norm (A : ℝ → ℝ) {t : ℝ} (hz : analyticSignal A t ≠ 0) :
    unitCircleEmbedding A t = analyticSignal A t / (‖analyticSignal A t‖ : ℂ) := by
  have hnorm : (‖analyticSignal A t‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  conv_rhs =>
    arg 1
    rw [analyticSignal_eq_norm_mul_unitCircleEmbedding A t]
  rw [mul_div_cancel_left₀ _ hnorm]

/-- Non-triviality of the Hilbert-transform phase embedding: there exists a smooth compactly
supported real signal `A` whose quadrature component `hilbertQuadrature A 1` and analytic
signal `analyticSignal A 1` are both nonzero. -/
theorem exists_analyticSignal_quadrature_ne_zero :
    ∃ (A : ℝ → ℝ), HasCompactSupport A ∧ ContDiff ℝ ∞ A ∧
      hilbertQuadrature A 1 ≠ 0 ∧ analyticSignal A 1 ≠ 0 := by
  obtain ⟨u, hsu, hu, hne⟩ := Complex.exists_hilbertTransformPV_ne_zero
  let u_re : ℝ → ℝ := fun x ↦ (u x).re
  let u_im : ℝ → ℝ := fun x ↦ (u x).im
  have hsu_re : HasCompactSupport u_re := hsu.comp_left Complex.zero_re
  have hsu_im : HasCompactSupport u_im := hsu.comp_left Complex.zero_im
  have hu_re : ContDiff ℝ ∞ u_re := Complex.reCLM.contDiff.comp hu
  have hu_im : ContDiff ℝ ∞ u_im := Complex.imCLM.contDiff.comp hu
  have hu1_re : ContDiff ℝ 1 u_re := hu_re.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu1_im : ContDiff ℝ 1 u_im := hu_im.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsc_re : HasCompactSupport (fun x ↦ (u_re x : ℂ)) := hsu_re.comp_left Complex.ofReal_zero
  have hsc_im : HasCompactSupport (fun x ↦ (u_im x : ℂ)) := hsu_im.comp_left Complex.ofReal_zero
  have hc1_re : ContDiff ℝ 1 (fun x ↦ (u_re x : ℂ)) := Complex.ofRealCLM.contDiff.comp hu1_re
  have hc1_im : ContDiff ℝ 1 (fun x ↦ (u_im x : ℂ)) := Complex.ofRealCLM.contDiff.comp hu1_im
  have hdecomp :
      Complex.hilbertTransformPV u 1 =
        Complex.hilbertTransformPV (fun x ↦ (u_re x : ℂ)) 1 +
          Complex.I * Complex.hilbertTransformPV (fun x ↦ (u_im x : ℂ)) 1 := by
    have hu_eq : u = fun x ↦ (u_re x : ℂ) + Complex.I * (u_im x : ℂ) := by
      ext x
      dsimp [u_re, u_im]
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im (u x)).symm
    have hsc_I_im : HasCompactSupport (fun x ↦ Complex.I * (u_im x : ℂ)) :=
      hsc_im.comp_left (mul_zero Complex.I)
    rw [hu_eq,
      Complex.hilbertTransformPV_add hsc_re hc1_re hsc_I_im (contDiff_const.mul hc1_im) 1,
      Complex.hilbertTransformPV_const_mul hsc_im hc1_im Complex.I 1]
  have h_real_nonzero :
      ∃ (A : ℝ → ℝ), HasCompactSupport A ∧ ContDiff ℝ ∞ A ∧
        Complex.hilbertTransformPV (fun x ↦ (A x : ℂ)) 1 ≠ 0 := by
    by_cases hre0 : Complex.hilbertTransformPV (fun x ↦ (u_re x : ℂ)) 1 = 0
    · refine ⟨u_im, hsu_im, hu_im, fun him0 ↦ hne ?_⟩
      rw [hdecomp, hre0, him0, mul_zero, add_zero]
    · exact ⟨u_re, hsu_re, hu_re, hre0⟩
  obtain ⟨A, hsA, hA_inf, hHA_ne⟩ := h_real_nonzero
  have hA1 : ContDiff ℝ 1 A := hA_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  have him0 : (Complex.hilbertTransformPV (fun x ↦ (A x : ℂ)) 1).im = 0 :=
    Complex.hilbertTransformPV_real_im_eq_zero hsA hA1 1
  have hquad_ne : hilbertQuadrature A 1 ≠ 0 := by
    intro hre0
    apply hHA_ne
    exact Complex.ext (by simpa [hilbertQuadrature_def] using hre0) (by simpa using him0)
  have hZ_ne : analyticSignal A 1 ≠ 0 := by
    intro hZ0
    have hZim := congrArg Complex.im hZ0
    simp only [analyticSignal_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at hZim
    exact hquad_ne hZim
  exact ⟨A, hsA, hA_inf, hquad_ne, hZ_ne⟩

/-- Parallel tempering / MC$^3$ swap acceptance probability between two chains at inverse
temperatures `lam₁` and `lam₂` (`main.tex:284`). -/
noncomputable def parallelTemperingSwapProb {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)]
    (lam₁ lam₂ : ℝ) {N : ℕ} (X : Fin N → E) (i₁ i₂ : ι) : ℝ :=
  min 1
    ((gibbsWeight lam₁ (cand i₂) X * gibbsWeight lam₂ (cand i₁) X) /
      (gibbsWeight lam₁ (cand i₁) X * gibbsWeight lam₂ (cand i₂) X))

/-- Exponential form of the MC$^3$ parallel-tempering swap acceptance probability:
`min(1, exp((lam₁ - lam₂) * (𝒞(H_{i₁}, X) - 𝒞(H_{i₂}, X))))`. -/
theorem parallelTemperingSwapProb_eq_min_exp {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)]
    (lam₁ lam₂ : ℝ) {N : ℕ} (X : Fin N → E) (i₁ i₂ : ι) :
    parallelTemperingSwapProb cand lam₁ lam₂ X i₁ i₂ =
      min 1
        (Real.exp ((lam₁ - lam₂) * (orbitCost (cand i₁) X - orbitCost (cand i₂) X))) := by
  simp only [parallelTemperingSwapProb, gibbsWeight_def]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 2
  ring

/-- **Parallel tempering (MC$^3$) swap detailed balance (`main.tex:284`)**: swapping states
`(i₁, i₂)` between chains at inverse temperatures `lam₁` and `lam₂` satisfies detailed balance
with respect to the product Gibbs posterior `P_{lam₁}(H_{i₁} | X) P_{lam₂}(H_{i₂} | X)`. -/
theorem parallelTemperingSwap_detailed_balance {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)]
    (lam₁ lam₂ : ℝ) {N : ℕ} (X : Fin N → E) (i₁ i₂ : ι) :
    (gibbsPosterior cand lam₁ X i₁ * gibbsPosterior cand lam₂ X i₂) *
        parallelTemperingSwapProb cand lam₁ lam₂ X i₁ i₂ =
      (gibbsPosterior cand lam₁ X i₂ * gibbsPosterior cand lam₂ X i₁) *
        parallelTemperingSwapProb cand lam₁ lam₂ X i₂ i₁ := by
  let Z₁ := ∑ k : ι, gibbsWeight lam₁ (cand k) X
  let Z₂ := ∑ k : ι, gibbsWeight lam₂ (cand k) X
  let w : ι → ι → ℝ := fun a b ↦ gibbsWeight lam₁ (cand a) X * gibbsWeight lam₂ (cand b) X
  have hterm : ∀ a b : ι,
      (gibbsPosterior cand lam₁ X a * gibbsPosterior cand lam₂ X b) *
          parallelTemperingSwapProb cand lam₁ lam₂ X a b =
        (1 / (Z₁ * Z₂)) * min (w a b) (w b a) := by
    intro a b
    have hw : 0 < w a b :=
      mul_pos (gibbsWeight_pos lam₁ (cand a) X) (gibbsWeight_pos lam₂ (cand b) X)
    have hmin : w a b * min 1 (w b a / w a b) = min (w a b) (w b a) := by
      rw [mul_min_of_nonneg _ _ hw.le, mul_one, mul_div_cancel₀ _ hw.ne']
    rw [gibbsPosterior_def, gibbsPosterior_def, parallelTemperingSwapProb]
    calc ((gibbsWeight lam₁ (cand a) X / Z₁) * (gibbsWeight lam₂ (cand b) X / Z₂)) *
          min 1 (w b a / w a b)
        = (1 / (Z₁ * Z₂)) * (w a b * min 1 (w b a / w a b)) := by dsimp [w]; ring
      _ = (1 / (Z₁ * Z₂)) * min (w a b) (w b a) := by rw [hmin]
  rw [hterm i₁ i₂, hterm i₂ i₁, min_comm]

end HilbertPhaseEmbedding

/-! ### Non-Degenerate Joint-Hypothesis Witnesses for Propositions 1, 2, and 3 -/

section NonDegenerateWitnesses

private lemma symmWassersteinDist_fin2_pos {X Y : Fin 2 → ℂ}
    (h00 : X 0 ≠ Y 0) (h01 : X 0 ≠ Y 1) :
    0 < symmWassersteinDist X Y := by
  let c := min (dist (X 0) (Y 0) ^ 2) (dist (X 0) (Y 1) ^ 2)
  have hc : 0 < c := lt_min (sq_pos_of_pos (dist_pos.mpr h00)) (sq_pos_of_pos (dist_pos.mpr h01))
  have hsq : 0 < symmWassersteinDist X Y ^ 2 := by
    rw [symmWassersteinDist_sq_eq_iInf_perm]
    refine mul_pos (by norm_num) (lt_of_lt_of_le hc (le_ciInf fun σ ↦ ?_))
    obtain ⟨x, hx⟩ : ∃ x : Fin 2, σ 0 = x := ⟨σ 0, rfl⟩
    have hterm : c ≤ dist (X 0) (Y (σ 0)) ^ 2 := by
      rw [hx]; fin_cases x
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact hterm.trans
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (dist (X i) (Y (σ i)))) (Finset.mem_univ 0))
  by_contra hle; push Not at hle
  have h0 : symmWassersteinDist X Y = 0 := le_antisymm hle (symmWassersteinDist_nonneg X Y)
  rw [h0] at hsq; norm_num at hsq

private lemma dihedralRoot3_ne_one : dihedralRoot 3 ≠ 1 := by
  intro h1
  have hpow : dihedralRoot 3 ^ (1 : ZMod 3).val = 1 := by rw [h1, one_pow]
  exact absurd (dihedralRoot_pow_eq_one_iff.mp hpow) (by decide)

private lemma fin2_zero_ne_smul_one (g : DihedralGroup 3) :
    (![(1 : ℂ), 2] : Fin 2 → ℂ) 0 ≠ (g • (![(1 : ℂ), 2] : Fin 2 → ℂ)) 1 := by
  intro h01
  have hnorm := congrArg norm h01
  simp at hnorm

private lemma orbitCost_pos_of_mem {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) {g : G} (hg : g ∈ H)
    (hd : 0 < symmWassersteinDist X (g • X)) :
    0 < orbitCost H X := by
  rw [orbitCost_def]
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  refine mul_pos (inv_pos.mpr hcard) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ?_)
  exact ⟨⟨g, hg⟩, Finset.mem_univ _, sq_pos_of_pos hd⟩

private lemma sr0_d3_smul_fin2_eq_self :
    (DihedralGroup.sr (0 : ZMod 3) : DihedralGroup 3) • (![(1 : ℂ), 2] : Fin 2 → ℂ) =
      ![(1 : ℂ), 2] := by
  ext i
  fin_cases i <;> simp [dihedralComplex_sr_smul]

/-- Non-degenerate `D_3` witness on `Fin 2 → ℂ` for Proposition 2 (`conjugation_equivariance`,
`main.tex:125`) and the prose conjugation-order slip (`main.tex:119`): for `H = ⟨sr 1⟩`,
`g = r 1`, and `X = ![1, 2]`, `𝒞(H, g X) = 𝒞(g⁻¹ H g, X) = 0` whereas `𝒞(g H g⁻¹, X) > 0`. -/
theorem conjugation_order_matters_for_nonnormal_subgroup :
    let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 3))
    let g : DihedralGroup 3 := DihedralGroup.r (1 : ZMod 3)
    let X : Fin 2 → ℂ := ![(1 : ℂ), 2]
    let _ : Fintype H := @Subtype.fintype _ _ (Classical.decPred _) _
    let _ : Fintype (Subgroup.comap (MulAut.conj g).toMonoidHom H) :=
      @Subtype.fintype _ _ (Classical.decPred _) _
    let _ : Fintype (Subgroup.comap (MulAut.conj g⁻¹).toMonoidHom H) :=
      @Subtype.fintype _ _ (Classical.decPred _) _
    orbitCost H (g • X) = 0 ∧
      orbitCost (Subgroup.comap (MulAut.conj g).toMonoidHom H) X = 0 ∧
      0 < orbitCost (Subgroup.comap (MulAut.conj g⁻¹).toMonoidHom H) X := by
  intro H g X instH instHg instHginv
  have hv1 : ((1 : ZMod 3)).val = 1 := ZMod.val_one 3
  have hv2 : ((2 : ZMod 3)).val = 2 := ZMod.val_natCast_of_lt (by decide : 2 < 3)
  have hinv_sq : (dihedralRoot 3)⁻¹ ^ 2 = dihedralRoot 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (dihedralRoot_ne_zero 3))
    calc dihedralRoot 3 ^ 2 * (dihedralRoot 3)⁻¹ ^ 2
        = (dihedralRoot 3 * (dihedralRoot 3)⁻¹) ^ 2 := (mul_pow _ _ 2).symm
      _ = 1 := by rw [mul_inv_cancel₀ (dihedralRoot_ne_zero 3), one_pow]
      _ = dihedralRoot 3 ^ 3 := (dihedralRoot_pow_nat 3).symm
      _ = dihedralRoot 3 ^ 2 * dihedralRoot 3 := by ring
  have hfix0 :
      (DihedralGroup.sr (1 : ZMod 3) : DihedralGroup 3) • (g • (1 : ℂ)) = g • (1 : ℂ) := by
    simp only [g, dihedralComplex_r_smul, dihedralComplex_sr_smul, hv1, pow_one, mul_one,
      star_dihedralRoot, ← sq, hinv_sq]
  have hfix1 :
      (DihedralGroup.sr (1 : ZMod 3) : DihedralGroup 3) • (g • (2 : ℂ)) = g • (2 : ℂ) := by
    simp only [g, dihedralComplex_r_smul, dihedralComplex_sr_smul, hv1, pow_one, star_mul',
      star_dihedralRoot, Complex.star_def, Complex.conj_ofNat, ← mul_assoc, ← sq, hinv_sq]
  have hfix_gX : (DihedralGroup.sr (1 : ZMod 3) : DihedralGroup 3) • (g • X) = g • X := by
    ext i; fin_cases i <;> simp [X, hfix0, hfix1]
  have hH_zero : orbitCost H (g • X) = 0 := by
    refine orbitCost_eq_zero_of_smul_eq H fun σ hσ ↦ ?_
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hσ with h1 | hsr
    · rw [h1, one_smul]
    · rw [hsr, hfix_gX]
  have hconj_inv : orbitCost (Subgroup.comap (MulAut.conj g).toMonoidHom H) X = 0 := by
    rw [← conjugation_equivariance (dihedralComplex_dist_smul 3) H g X, hH_zero]
  have hmem_conj :
      DihedralGroup.sr (2 : ZMod 3) ∈ Subgroup.comap (MulAut.conj g⁻¹).toMonoidHom H := by
    have hconj_eq :
        (MulAut.conj g⁻¹).toMonoidHom (DihedralGroup.sr (2 : ZMod 3)) =
          DihedralGroup.sr (1 : ZMod 3) := by
      change g⁻¹ * DihedralGroup.sr (2 : ZMod 3) * (g⁻¹)⁻¹ = DihedralGroup.sr (1 : ZMod 3)
      dsimp [g]; decide
    rw [Subgroup.mem_comap, hconj_eq]
    exact Subgroup.mem_zpowers _
  have hdist_pos :
      0 < symmWassersteinDist X ((DihedralGroup.sr (2 : ZMod 3) : DihedralGroup 3) • X) :=
    symmWassersteinDist_fin2_pos
      (by simp [X, dihedralComplex_sr_smul, hv2, hinv_sq, dihedralRoot3_ne_one.symm])
      (fin2_zero_ne_smul_one _)
  exact ⟨hH_zero, hconj_inv, orbitCost_pos_of_mem _ X hmem_conj hdist_pos⟩

/-- Non-degenerate `D_3` witness on `Fin 2 → ℂ` for Proposition 1 (`occams_razor`) and
`occams_razor_posterior`: for `H_S = ⟨sr 0⟩ < D_3 = H_L` and `X = ![1, 2]`,
`𝒞(H_S, X) = 0 < 𝒞(H_L, X)` and the Gibbs posterior strictly prefers `H_S` over `H_L` for every
`λ > 0`. -/
theorem occams_razor_witness :
    let H_S : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 3))
    let H_L : Subgroup (DihedralGroup 3) := ⊤
    let X : Fin 2 → ℂ := ![(1 : ℂ), 2]
    let _ : Fintype H_S := @Subtype.fintype _ _ (Classical.decPred _) _
    let _ : Fintype H_L := @Subtype.fintype _ _ (Classical.decPred _) _
    let _ : ∀ i, Fintype (![H_S, H_L] i) := fun _ ↦ @Subtype.fintype _ _ (Classical.decPred _) _
    H_S < H_L ∧
      orbitCost H_S X = 0 ∧
      0 < orbitCost H_L X ∧
      orbitCost H_S X < orbitCost H_L X ∧
      (∀ lam : ℝ, 0 < lam →
        gibbsPosterior ![H_S, H_L] lam X 1 < gibbsPosterior ![H_S, H_L] lam X 0) := by
  intro H_S H_L X instS instL instCand
  have hSub : H_S < H_L :=
    lt_top_iff_ne_top.mpr
      (TauCeti.zpowers_dihedralSr_ne_top (by decide : (3 : ℕ) ≠ 1) (0 : ZMod 3))
  have hS_zero : orbitCost H_S X = 0 := by
    refine orbitCost_eq_zero_of_smul_eq H_S fun σ hσ ↦ ?_
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hσ with h1 | hsr
    · rw [h1, one_smul]
    · rw [hsr]; exact sr0_d3_smul_fin2_eq_self
  have hv1 : ((1 : ZMod 3)).val = 1 := ZMod.val_one 3
  have hdist_r1 :
      0 < symmWassersteinDist X ((DihedralGroup.r (1 : ZMod 3) : DihedralGroup 3) • X) :=
    symmWassersteinDist_fin2_pos
      (by simp [X, dihedralComplex_r_smul, hv1, dihedralRoot3_ne_one.symm])
      (fin2_zero_ne_smul_one _)
  have hL_pos : 0 < orbitCost H_L X := orbitCost_pos_of_mem H_L X (Subgroup.mem_top _) hdist_r1
  have hlt : orbitCost H_S X < orbitCost H_L X := by linarith
  refine ⟨hSub, hS_zero, hL_pos, hlt, fun lam hlam ↦ ?_⟩
  rw [gibbsPosterior_lt_iff ![H_S, H_L] hlam X 0 1,
    orbitCost_congr (rfl : (![H_S, H_L] : Fin 2 → Subgroup _) 0 = H_S) X,
    orbitCost_congr (rfl : (![H_S, H_L] : Fin 2 → Subgroup _) 1 = H_L) X]
  exact hlt

/-- Non-degenerate `D_3` witness on `Fin 2 → ℂ` for Proposition 3 (`stability_to_perturbations`):
with `H = ⟨sr 0⟩`, `X = ![1, 2]`, `Y = ![1 + i, 2 + i]`, and `M = 1`, we have `d(X, Y) > 0`,
`d(X, σ X) ≤ 1` for all `σ ∈ H`, and `|𝒞(H, X) - 𝒞(H, Y)| ≤ 4 M d(X, Y) + 4 d(X, Y)^2`. -/
theorem stability_to_perturbations_witness :
    let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 3))
    let X : Fin 2 → ℂ := ![(1 : ℂ), 2]
    let Y : Fin 2 → ℂ := ![(1 : ℂ) + Complex.I, (2 : ℂ) + Complex.I]
    let _ : Fintype H := @Subtype.fintype _ _ (Classical.decPred _) _
    0 < symmWassersteinDist X Y ∧
      (∀ σ : H, symmWassersteinDist X ((σ : DihedralGroup 3) • X) ≤ 1) ∧
      |orbitCost H X - orbitCost H Y| ≤
        4 * 1 * symmWassersteinDist X Y + 4 * symmWassersteinDist X Y ^ 2 := by
  intro H X Y instH
  have hd_pos : 0 < symmWassersteinDist X Y := by
    refine symmWassersteinDist_fin2_pos ?_ ?_
    · intro h00; have him := congrArg Complex.im h00; simp [X, Y] at him
    · intro h01; have him := congrArg Complex.im h01; simp [X, Y] at him
  have hM : ∀ σ : H, symmWassersteinDist X ((σ : DihedralGroup 3) • X) ≤ 1 := by
    intro σ
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp σ.2 with h1 | hsr
    · rw [h1, one_smul, symmWassersteinDist_self]; norm_num
    · rw [hsr, sr0_d3_smul_fin2_eq_self, symmWassersteinDist_self]; norm_num
  exact ⟨hd_pos, hM, stability_to_perturbations (dihedralComplex_dist_smul 3) H X Y hM⟩

end NonDegenerateWitnesses

end Papers.arxiv_2510_16509
