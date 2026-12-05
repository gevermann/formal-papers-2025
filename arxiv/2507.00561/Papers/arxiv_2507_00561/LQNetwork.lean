module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Defs_LQ

import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear-Quadratic Finite-Network Game and Optimal Targeted Interventions

This module formalizes Section 4.1 (`subsec: The Network Game` of `sec:LQ`) and its Section 7
proof (`sec:LQ-proofs`) from Neuman and Tuschmann, *Stochastic Graphon Games with Interventions*
(`arXiv:2507.00561`), entirely under standard Lean axioms without `sorry`:

1. **Explicit Nash equilibrium (`eq-LQ:foc`, `eq:Nash-condition-LQ`, `eq:Nash-equilibrium-LQ`,
   `eq:Nash-in-PC-LQ`)**: `lqNetworkEquilibrium`, `networkPCProj_lqNetworkEquilibrium`,
   `lqNetworkEquilibrium_eq_add_smul_aggregate`, `isNetworkNashEquilibrium_lqUtility_iff`,
   `isNetworkNashEquilibrium_lqNetworkEquilibrium`, `existsUnique_isNetworkNashEquilibrium_lq`,
   and `networkNormSq_lqNetworkEquilibrium`.
2. **Equilibrium welfare proportionality (`rem:property`)**: `networkWelfare_lq_eq_mul_normSq`.
3. **Lagrange multiplier existence and uniqueness**: `lqNetworkBudgetFn`,
   `existsUnique_lqNetworkMultiplier`, and `lqNetworkMultiplier_pos`.
4. **Optimal targeted network intervention (`thm:LQ`)**: `lqNetworkOptimalIntervention`,
   `lqNetworkLagrangian_sub_eq`, `isOptimalNetworkIntervention_lqNetworkOptimalIntervention`,
   `eq_lqNetworkOptimalIntervention_of_isOptimal`, and `thm_lq_network`.
5. **Counterexample and non-vacuity witness**:
   `counterexample_literal_assum_spectral_radius_network` (showing that the literal bound
   $\beta \lambda_1(G^N) < N$ is insufficient for $\beta < 0$) and `witness_thm_lq_network`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### Private spectral-basis helper lemmas -/

private theorem sum_mul_networkEigenvector {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (k m : Fin N) :
    ∑ i : Fin N, networkEigenvector hG k i * networkEigenvector hG m i =
      if k = m then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_networkEigenvector hG) k m
  rw [PiLp.inner_apply] at horth
  convert horth using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem sum_mul_networkEigenvector_coords {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (i j : Fin N) :
    ∑ k : Fin N, networkEigenvector hG k i * networkEigenvector hG k j =
      if i = j then 1 else 0 := by
  let hH := isHermitian_of_isSymm hG
  let U := hH.eigenvectorUnitary
  let e : Fin N ≃ Fin N := (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  have hU : (U : Matrix (Fin N) (Fin N) ℝ) * (star U : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hstar : (star U : Matrix (Fin N) (Fin N) ℝ) =
      (U : Matrix (Fin N) (Fin N) ℝ).transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hentry := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hU
  rw [hstar, Matrix.mul_apply, Matrix.one_apply] at hentry
  have hreidx : ∑ k : Fin N, networkEigenvector hG k i * networkEigenvector hG k j =
      ∑ m : Fin N, (hH.eigenvectorBasis m) i * (hH.eigenvectorBasis m) j := by
    simpa only [networkEigenvector_def, e, Equiv.trans_apply,
      RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply] using
      Equiv.sum_comp e (fun m : Fin N ↦ (hH.eigenvectorBasis m) i * (hH.eigenvectorBasis m) j)
  rw [hreidx]
  simpa only [U, Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using hentry

private theorem networkPCProj_reconstruct {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (d : Fin N → H) (i : Fin N) :
    ∑ k : Fin N, networkEigenvector hG k i • networkPCProj hG d k = d i := by
  calc
    ∑ k : Fin N, networkEigenvector hG k i • networkPCProj hG d k
      = ∑ k : Fin N, ∑ j : Fin N,
          (networkEigenvector hG k i * networkEigenvector hG k j) • d j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [networkPCProj_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
    _ = ∑ j : Fin N,
          (∑ k : Fin N, networkEigenvector hG k i * networkEigenvector hG k j) • d j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]
    _ = ∑ j : Fin N, (if i = j then (1 : ℝ) else 0) • d j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_mul_networkEigenvector_coords hG i j]
    _ = d i := by
        simp

private theorem networkPCProj_injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {c d : Fin N → H} (h : ∀ k, networkPCProj hG c k = networkPCProj hG d k) :
    c = d := by
  ext i
  rw [← networkPCProj_reconstruct hG c i, ← networkPCProj_reconstruct hG d i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k]

private theorem networkPCProj_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (c d : Fin N → H) (k : Fin N) :
    networkPCProj hG (c - d) k = networkPCProj hG c k - networkPCProj hG d k := by
  simp only [networkPCProj_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private theorem networkPCProj_spectral_lincomb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (c : Fin N → ℝ) (v : Fin N → H) (k : Fin N) :
    networkPCProj hG
      (fun i ↦ ∑ m : Fin N, (c m * networkEigenvector hG m i) • v m) k = c k • v k := by
  classical
  calc
    networkPCProj hG (fun i ↦ ∑ m : Fin N, (c m * networkEigenvector hG m i) • v m) k
      = ∑ i : Fin N, ∑ m : Fin N,
          (c m * (networkEigenvector hG k i * networkEigenvector hG m i)) • v m := by
        rw [networkPCProj_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul]
        congr 1
        ring
    _ = ∑ m : Fin N,
          (c m * ∑ i : Fin N, networkEigenvector hG k i * networkEigenvector hG m i) • v m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_smul]
    _ = ∑ m : Fin N, (c m * (if k = m then (1 : ℝ) else 0)) • v m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_mul_networkEigenvector hG k m]
    _ = c k • v k := by
        simp

private theorem networkPCProj_aggregate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (a : Fin N → H) (k : Fin N) :
    networkPCProj hG (networkAggregate G a) k =
      (networkEigenvalue hG k / (N : ℝ)) • networkPCProj hG a k := by
  have hmul := mulVec_networkEigenvector hG k
  calc
    networkPCProj hG (networkAggregate G a) k
      = ∑ i : Fin N, ∑ j : Fin N,
          ((N : ℝ)⁻¹ * (G j i * networkEigenvector hG k i)) • a j := by
        rw [networkPCProj_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [networkAggregate_apply, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
        have hsymm : G i j = G j i := by
          have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M j i) hG
          simpa [Matrix.transpose_apply] using this
        rw [hsymm]
        congr 1
        ring
    _ = ∑ j : Fin N,
          ((N : ℝ)⁻¹ * ∑ i : Fin N, G j i * networkEigenvector hG k i) • a j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_smul]
    _ = ∑ j : Fin N,
          ((N : ℝ)⁻¹ * (networkEigenvalue hG k * networkEigenvector hG k j)) • a j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congrFun hmul j
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
        change ((N : ℝ)⁻¹ * ∑ i : Fin N, G j i * (networkEigenvector hG k).ofLp i) • a j = _
        rw [hj]
    _ = (networkEigenvalue hG k / (N : ℝ)) • networkPCProj hG a k := by
        rw [networkPCProj_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
        congr 1
        ring

private theorem spectral_factor_pos {N : ℕ} [NeZero N] {β : ℝ} {G : Matrix (Fin N) (Fin N) ℝ}
    {hG : G.IsSymm} (hSpec : AssumptionSpectralRadiusNetwork β G hG) (k : Fin N) :
    0 < 1 - β * networkEigenvalue hG k / (N : ℝ) := by
  let e1 : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let idx : Fin N := e1 (Fin.cast (Fintype.card_fin N).symm k)
  have heig : (isHermitian_of_isSymm hG).eigenvalues idx = networkEigenvalue hG k := by
    rw [networkEigenvalue_def, Matrix.IsHermitian.eigenvalues,
      show idx = e1 (Fin.cast (Fintype.card_fin N).symm k) from rfl, e1.symm_apply_apply]
  have hlt : β * networkEigenvalue hG k < (N : ℝ) := by
    rw [← heig]
    exact (assumptionSpectralRadiusNetwork_iff β G hG).mp hSpec idx
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiv : β * networkEigenvalue hG k / (N : ℝ) < 1 := (div_lt_one hN).mpr hlt
  linarith

private theorem networkAmplification_pos {N : ℕ} [NeZero N] {β : ℝ}
    {G : Matrix (Fin N) (Fin N) ℝ} {hG : G.IsSymm}
    (hSpec : AssumptionSpectralRadiusNetwork β G hG) (k : Fin N) :
    0 < networkAmplification β N (networkEigenvalue hG k) := by
  rw [networkAmplification_def]
  exact sq_pos_of_pos (inv_pos.mpr (spectral_factor_pos hSpec k))

/-! ### 1. Explicit LQ network Nash equilibrium -/

/-- Explicit Nash equilibrium of the finite-network linear-quadratic game constructed in the
orthonormal eigenbasis of the symmetric adjacency matrix `G`. -/
def lqNetworkEquilibrium {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (θ : Fin N → H) : Fin N → H :=
  fun i ↦ ∑ k : Fin N,
    ((1 - β * networkEigenvalue hG k / (N : ℝ))⁻¹ * networkEigenvector hG k i) •
      networkPCProj hG θ k

/-- Unapplied definitional formula for `lqNetworkEquilibrium`. -/
theorem lqNetworkEquilibrium_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (θ : Fin N → H) :
    lqNetworkEquilibrium β hG θ =
      fun i ↦ ∑ k : Fin N,
        ((1 - β * networkEigenvalue hG k / (N : ℝ))⁻¹ * networkEigenvector hG k i) •
          networkPCProj hG θ k := by
  rfl

/-- Coordinate evaluation formula for `lqNetworkEquilibrium`. -/
@[simp]
theorem lqNetworkEquilibrium_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (θ : Fin N → H) (i : Fin N) :
    lqNetworkEquilibrium β hG θ i =
      ∑ k : Fin N,
        ((1 - β * networkEigenvalue hG k / (N : ℝ))⁻¹ * networkEigenvector hG k i) •
          networkPCProj hG θ k := by
  rfl

/-- Principal-component projection of `lqNetworkEquilibrium β hG θ`. -/
theorem networkPCProj_lqNetworkEquilibrium {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (k : Fin N) :
    networkPCProj hG (lqNetworkEquilibrium β hG θ) k =
      (1 - β * networkEigenvalue hG k / (N : ℝ))⁻¹ • networkPCProj hG θ k := by
  rw [lqNetworkEquilibrium_def]
  exact networkPCProj_spectral_lincomb hG
    (fun m ↦ (1 - β * networkEigenvalue hG m / (N : ℝ))⁻¹) (networkPCProj hG θ) k

/-- Under the spectral-radius condition, `lqNetworkEquilibrium β hG θ` satisfies the linear
fixed-point best-response equation `a i = θ i + β • networkAggregate G a i`. -/
theorem lqNetworkEquilibrium_eq_add_smul_aggregate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hSpec : AssumptionSpectralRadiusNetwork β G hG) (θ : Fin N → H) :
    ∀ i : Fin N,
      lqNetworkEquilibrium β hG θ i =
        θ i + β • networkAggregate G (lqNetworkEquilibrium β hG θ) i := by
  have heq : lqNetworkEquilibrium β hG θ =
      θ + β • networkAggregate G (lqNetworkEquilibrium β hG θ) := by
    apply networkPCProj_injective hG
    intro k
    rw [networkPCProj_add, networkPCProj_smul, networkPCProj_aggregate hG,
      networkPCProj_lqNetworkEquilibrium, smul_smul, smul_smul]
    set s : ℝ := 1 - β * networkEigenvalue hG k / (N : ℝ)
    have hs : s ≠ 0 := (spectral_factor_pos hSpec k).ne'
    have hcoeff : s⁻¹ = 1 + β * (networkEigenvalue hG k / (N : ℝ)) * s⁻¹ := by
      have h1 : β * (networkEigenvalue hG k / (N : ℝ)) = 1 - s := by
        simp only [s]
        ring
      rw [h1]
      field_simp [hs]
      ring
    calc
      s⁻¹ • networkPCProj hG θ k
        = (1 + β * (networkEigenvalue hG k / (N : ℝ)) * s⁻¹) • networkPCProj hG θ k := by
          rw [← hcoeff]
      _ = networkPCProj hG θ k +
            (β * (networkEigenvalue hG k / (N : ℝ)) * s⁻¹) • networkPCProj hG θ k := by
          rw [add_smul, one_smul]
      _ = networkPCProj hG θ k +
            (β * (networkEigenvalue hG k / (N : ℝ)) * s⁻¹) • networkPCProj hG θ k := rfl
  intro i
  exact congrFun heq i

/-- Characterization of Nash equilibria of the unconstrained linear-quadratic network game via
the linear best-response fixed-point equation. -/
theorem isNetworkNashEquilibrium_lqUtility_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β : ℝ) (P : H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) :
    IsNetworkNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ G a ↔
      ∀ i : Fin N, a i = θ i + β • networkAggregate G a i := by
  rw [isNetworkNashEquilibrium_iff]
  constructor
  · rintro ⟨_, hmax⟩ i
    set z := networkAggregate G a i
    set y := θ i + β • z
    have hle : lqUtility β P y z (θ i) ≤ lqUtility β P (a i) z (θ i) :=
      hmax i (Set.mem_univ y)
    have hsq : lqUtility β P y z (θ i) - lqUtility β P (a i) z (θ i) =
        (1 / 2 : ℝ) * ‖a i - y‖ ^ 2 := by
      rw [lqUtility_apply, lqUtility_apply, norm_sub_sq_real, real_inner_self_eq_norm_sq]
      ring
    have hnorm0 : ‖a i - y‖ ^ 2 ≤ 0 := by linarith
    have hnorm_eq : ‖a i - y‖ = 0 := by
      nlinarith [norm_nonneg (a i - y), sq_nonneg ‖a i - y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)
  · intro hfix
    refine ⟨fun _ ↦ Set.mem_univ _, fun i b _ ↦ ?_⟩
    set z := networkAggregate G a i
    set y := θ i + β • z
    have hai : a i = y := hfix i
    have hsq : lqUtility β P y z (θ i) - lqUtility β P b z (θ i) =
        (1 / 2 : ℝ) * ‖b - y‖ ^ 2 := by
      rw [lqUtility_apply, lqUtility_apply, norm_sub_sq_real, real_inner_self_eq_norm_sq]
      ring
    change lqUtility β P b z (θ i) ≤ lqUtility β P (a i) z (θ i)
    rw [hai]
    nlinarith [sq_nonneg ‖b - y‖]

/-- Under the spectral-radius condition, `lqNetworkEquilibrium β hG θ` is a Nash equilibrium of
the unconstrained linear-quadratic network game. -/
theorem isNetworkNashEquilibrium_lqNetworkEquilibrium {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (β : ℝ) (P : H → H → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG) (θ : Fin N → H) :
    IsNetworkNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ G
      (lqNetworkEquilibrium β hG θ) :=
  (isNetworkNashEquilibrium_lqUtility_iff β P θ G _).mpr
    (lqNetworkEquilibrium_eq_add_smul_aggregate β hG hSpec θ)

/-- Under the spectral-radius condition, any Nash equilibrium of the unconstrained linear-quadratic
network game equals `lqNetworkEquilibrium β hG θ`. -/
theorem eq_lqNetworkEquilibrium_of_isNetworkNashEquilibrium {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (β : ℝ) (P : H → H → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG) (θ a : Fin N → H)
    (ha : IsNetworkNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ G a) :
    a = lqNetworkEquilibrium β hG θ := by
  have hfix : a = θ + β • networkAggregate G a := funext
    ((isNetworkNashEquilibrium_lqUtility_iff β P θ G a).mp ha)
  apply networkPCProj_injective hG
  intro k
  have hk := congrArg (fun x ↦ networkPCProj hG x k) hfix
  rw [networkPCProj_add, networkPCProj_smul, networkPCProj_aggregate hG, smul_smul] at hk
  set s : ℝ := 1 - β * networkEigenvalue hG k / (N : ℝ)
  have hs : s ≠ 0 := (spectral_factor_pos hSpec k).ne'
  have hmul : s • networkPCProj hG a k = networkPCProj hG θ k := by
    have hcoeff : β * (networkEigenvalue hG k / (N : ℝ)) = 1 - s := by
      simp only [s]
      ring
    rw [hcoeff, sub_smul, one_smul] at hk
    have hsub := congrArg (· - (networkPCProj hG a k - s • networkPCProj hG a k)) hk
    simpa only [add_sub_cancel_right, sub_sub_cancel] using hsub
  rw [networkPCProj_lqNetworkEquilibrium, ← hmul, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Under the spectral-radius condition, the unconstrained linear-quadratic network game admits a
unique Nash equilibrium, given explicitly by `lqNetworkEquilibrium β hG θ`. -/
theorem existsUnique_isNetworkNashEquilibrium_lq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (β : ℝ) (P : H → H → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG) (θ : Fin N → H) :
    ∃! a : Fin N → H, IsNetworkNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ G a :=
  ⟨lqNetworkEquilibrium β hG θ,
    isNetworkNashEquilibrium_lqNetworkEquilibrium β P hG hSpec θ,
    fun a ha ↦ eq_lqNetworkEquilibrium_of_isNetworkNashEquilibrium β P hG hSpec θ a ha⟩

/-- Spectral Parseval formula for the squared product norm of `lqNetworkEquilibrium β hG θ`. -/
theorem networkNormSq_lqNetworkEquilibrium {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) :
    networkNormSq (lqNetworkEquilibrium β hG θ) =
      ∑ k : Fin N,
        networkAmplification β N (networkEigenvalue hG k) * ‖networkPCProj hG θ k‖ ^ 2 := by
  rw [← sum_norm_sq_networkPCProj hG]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [networkPCProj_lqNetworkEquilibrium, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    networkAmplification_def]

/-! ### 2. Equilibrium welfare proportionality -/

/-- Under the externality proportionality condition, the average network welfare at the linear
best-response equilibrium equals `(w_tilde + (2 * N)⁻¹) * networkNormSq a`. -/
theorem networkWelfare_lq_eq_mul_normSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (β : ℝ) (P : H → H → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG) (θ : Fin N → H) (w_tilde : ℝ)
    (hExt : ∀ θ' a : Fin N → H,
      (∀ i, a i = θ' i + β • networkAggregate G a i) →
      (N : ℝ)⁻¹ * ∑ i : Fin N, P (networkAggregate G a i) (θ' i) =
        w_tilde * networkNormSq a)
    (θHat : Fin N → H) :
    let w := w_tilde + (2 * (N : ℝ))⁻¹
    networkWelfare (lqUtility β P) G (θ + θHat) (lqNetworkEquilibrium β hG (θ + θHat)) =
      w * networkNormSq (lqNetworkEquilibrium β hG (θ + θHat)) := by
  intro w
  set a := lqNetworkEquilibrium β hG (θ + θHat)
  have hfix : ∀ i, a i = (θ + θHat) i + β • networkAggregate G a i :=
    lqNetworkEquilibrium_eq_add_smul_aggregate β hG hSpec (θ + θHat)
  have hP := hExt (θ + θHat) a hfix
  rw [networkWelfare_def]
  have hsum : ∑ i : Fin N, lqUtility β P (a i) (networkAggregate G a i) ((θ + θHat) i) =
      (1 / 2 : ℝ) * networkNormSq a +
        ∑ i : Fin N, P (networkAggregate G a i) ((θ + θHat) i) := by
    have hterm : ∀ i : Fin N,
        lqUtility β P (a i) (networkAggregate G a i) ((θ + θHat) i) =
          (1 / 2 : ℝ) * ‖a i‖ ^ 2 + P (networkAggregate G a i) ((θ + θHat) i) := by
      intro i
      rw [lqUtility_apply, ← hfix i, real_inner_self_eq_norm_sq]
      ring
    calc
      ∑ i : Fin N, lqUtility β P (a i) (networkAggregate G a i) ((θ + θHat) i)
        = ∑ i : Fin N,
            ((1 / 2 : ℝ) * ‖a i‖ ^ 2 + P (networkAggregate G a i) ((θ + θHat) i)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin N, (1 / 2 : ℝ) * ‖a i‖ ^ 2) +
            ∑ i : Fin N, P (networkAggregate G a i) ((θ + θHat) i) :=
          Finset.sum_add_distrib
      _ = (1 / 2 : ℝ) * networkNormSq a +
            ∑ i : Fin N, P (networkAggregate G a i) ((θ + θHat) i) := by
          rw [← Finset.mul_sum, networkNormSq_def]
  rw [hsum, mul_add, hP]
  have hinv : (N : ℝ)⁻¹ * (1 / 2 : ℝ) = (2 * (N : ℝ))⁻¹ := by
    rw [one_div, mul_comm, mul_inv]
  calc
    (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * networkNormSq a) + w_tilde * networkNormSq a
      = ((N : ℝ)⁻¹ * (1 / 2 : ℝ)) * networkNormSq a + w_tilde * networkNormSq a := by ring
    _ = (2 * (N : ℝ))⁻¹ * networkNormSq a + w_tilde * networkNormSq a := by rw [hinv]
    _ = w * networkNormSq a := by
        simp only [w]
        ring

/-! ### 3. Lagrange multiplier existence and uniqueness -/

/-- Spectral budget function mapping a candidate Lagrange multiplier `μ` to the average squared
norm of the corresponding candidate intervention. -/
def lqNetworkBudgetFn (β w : ℝ) {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (θ : Fin N → H) (μ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N,
    (w * networkAmplification β N (networkEigenvalue hG k) /
      (μ - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
      ‖networkPCProj hG θ k‖ ^ 2

/-- Unapplied definitional formula for `lqNetworkBudgetFn`. -/
theorem lqNetworkBudgetFn_def (β w : ℝ) {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (θ : Fin N → H) :
    lqNetworkBudgetFn β w hG θ = fun μ ↦
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (w * networkAmplification β N (networkEigenvalue hG k) /
          (μ - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
          ‖networkPCProj hG θ k‖ ^ 2 := by
  rfl

/-- Evaluation formula for `lqNetworkBudgetFn`. -/
@[simp]
theorem lqNetworkBudgetFn_apply (β w : ℝ) {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (θ : Fin N → H) (μ : ℝ) :
    lqNetworkBudgetFn β w hG θ μ =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (w * networkAmplification β N (networkEigenvalue hG k) /
          (μ - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
          ‖networkPCProj hG θ k‖ ^ 2 := by
  rfl

private theorem lqNetworkBudgetFn_strictAnti {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] {β w : ℝ} {G : Matrix (Fin N) (Fin N) ℝ}
    {hG : G.IsSymm} (hSpec : AssumptionSpectralRadiusNetwork β G hG) (hw : w ≠ 0)
    {θ : Fin N → H} (hθ : ∀ k, networkPCProj hG θ k ≠ 0)
    {μ₁ μ₂ : ℝ}
    (hμ₁ : ∀ k, w * networkAmplification β N (networkEigenvalue hG k) < μ₁)
    (hlt : μ₁ < μ₂) :
    lqNetworkBudgetFn β w hG θ μ₂ < lqNetworkBudgetFn β w hG θ μ₁ := by
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [lqNetworkBudgetFn_apply, lqNetworkBudgetFn_apply]
  refine mul_lt_mul_of_pos_left ?_ hNpos
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  set c := w * networkAmplification β N (networkEigenvalue hG k)
  have hc_ne : c ≠ 0 := mul_ne_zero hw (networkAmplification_pos hSpec k).ne'
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have hθ_pos : 0 < ‖networkPCProj hG θ k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hθ k))
  have hd1 : 0 < μ₁ - c := sub_pos.mpr (hμ₁ k)
  have hd2 : μ₁ - c < μ₂ - c := by linarith
  have hsq_lt : (μ₁ - c) ^ 2 < (μ₂ - c) ^ 2 := by nlinarith
  have hdiv_lt : c ^ 2 / (μ₂ - c) ^ 2 < c ^ 2 / (μ₁ - c) ^ 2 :=
    div_lt_div_of_pos_left hc_sq_pos (sq_pos_of_pos hd1) hsq_lt
  rw [div_pow, div_pow]
  exact mul_lt_mul_of_pos_right hdiv_lt hθ_pos

private theorem lqNetworkBudgetFn_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] {β w : ℝ} {G : Matrix (Fin N) (Fin N) ℝ}
    {hG : G.IsSymm} (hSpec : AssumptionSpectralRadiusNetwork β G hG) (hw : w ≠ 0)
    (θ : Fin N → H) :
    lqNetworkBudgetFn β w hG θ 0 = (N : ℝ)⁻¹ * networkNormSq θ := by
  rw [lqNetworkBudgetFn_apply, ← sum_norm_sq_networkPCProj hG θ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : w * networkAmplification β N (networkEigenvalue hG k) ≠ 0 :=
    mul_ne_zero hw (networkAmplification_pos hSpec k).ne'
  have hdiv : w * networkAmplification β N (networkEigenvalue hG k) /
      (0 - w * networkAmplification β N (networkEigenvalue hG k)) = -1 := by
    rw [zero_sub, div_neg, div_self hc]
  rw [hdiv]
  ring

private theorem continuousOn_lqNetworkBudgetFn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {β w : ℝ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) {a b : ℝ}
    (ha : ∀ k, w * networkAmplification β N (networkEigenvalue hG k) < a) :
    ContinuousOn (lqNetworkBudgetFn β w hG θ) (Set.Icc a b) := by
  rw [lqNetworkBudgetFn_def]
  refine continuousOn_const.mul ?_
  suffices ∀ s : Finset (Fin N), ContinuousOn
      (fun x ↦ ∑ k ∈ s, (w * networkAmplification β N (networkEigenvalue hG k) /
        (x - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
        ‖networkPCProj hG θ k‖ ^ 2) (Set.Icc a b) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    refine (((continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx ↦ ?_).pow
      2).mul continuousOn_const).add ih
    exact (sub_pos.mpr (lt_of_lt_of_le (ha k) hx.1)).ne'

/-- Any Lagrange multiplier solving the spectral budget equation above all `w * α_k` is strictly
positive under `AssumptionExternalityNetwork`. -/
theorem lqNetworkMultiplier_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (β : ℝ) (P : H → H → ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (C_B w_tilde μ : ℝ)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG)
    (hExt : AssumptionExternalityNetwork β P G θ C_B w_tilde)
    (hθ : ∀ k, networkPCProj hG θ k ≠ 0)
    (hμ_gt : ∀ k : Fin N,
      (w_tilde + (2 * (N : ℝ))⁻¹) * networkAmplification β N (networkEigenvalue hG k) < μ)
    (hμ_eq : lqNetworkBudgetFn β (w_tilde + (2 * (N : ℝ))⁻¹) hG θ μ = C_B) :
    0 < μ := by
  set w := w_tilde + (2 * (N : ℝ))⁻¹
  rcases ((assumptionExternalityNetwork_iff β P G θ C_B w_tilde).mp hExt).2 with
    ⟨hw_lt, hnorm_gt⟩ | hw_gt
  · have hw_neg : w < 0 := by
      simp only [w]
      linarith
    have h0_gt : ∀ k : Fin N, w * networkAmplification β N (networkEigenvalue hG k) < 0 :=
      fun k ↦ mul_neg_of_neg_of_pos hw_neg (networkAmplification_pos hSpec k)
    by_contra hle
    have hμ_le : μ ≤ 0 := not_lt.mp hle
    have hf0 : lqNetworkBudgetFn β w hG θ 0 = (N : ℝ)⁻¹ * networkNormSq θ :=
      lqNetworkBudgetFn_zero hSpec hw_neg.ne θ
    rcases eq_or_lt_of_le hμ_le with rfl | hμ_lt
    · linarith
    · have hanti := lqNetworkBudgetFn_strictAnti hSpec hw_neg.ne hθ hμ_gt hμ_lt
      linarith
  · have hw_pos : 0 < w := by
      simp only [w]
      linarith
    let k0 : Fin N := ⟨0, NeZero.pos N⟩
    exact lt_trans (mul_pos hw_pos (networkAmplification_pos hSpec k0)) (hμ_gt k0)

/-- Existence and uniqueness of the Lagrange multiplier `μ` solving the spectral budget equation
strictly above all `w * α_k`. -/
theorem existsUnique_lqNetworkMultiplier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (β : ℝ) (P : H → H → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (θ : Fin N → H) (C_B w_tilde : ℝ)
    (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG)
    (hExt : AssumptionExternalityNetwork β P G θ C_B w_tilde)
    (hθ : ∀ k, networkPCProj hG θ k ≠ 0) :
    let w := w_tilde + (2 * (N : ℝ))⁻¹
    ∃! μ : ℝ,
      (∀ k : Fin N, w * networkAmplification β N (networkEigenvalue hG k) < μ) ∧
        lqNetworkBudgetFn β w hG θ μ = C_B := by
  intro w
  have hExt2 := ((assumptionExternalityNetwork_iff β P G θ C_B w_tilde).mp hExt).2
  have hw_ne : w ≠ 0 := by
    rcases hExt2 with ⟨hw_lt, _⟩ | hw_gt
    · exact ne_of_lt (by simp only [w]; linarith)
    · exact ne_of_gt (by simp only [w]; linarith)
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin N ↦ w * networkAmplification β N (networkEigenvalue hG k)) Finset.univ_nonempty
  set μ_min := w * networkAmplification β N (networkEigenvalue hG kmax)
  have hle_min : ∀ k : Fin N,
      w * networkAmplification β N (networkEigenvalue hG k) ≤ μ_min :=
    fun k ↦ hkmax k (Finset.mem_univ k)
  -- Construct a lower endpoint `μ_lo > μ_min` with `f μ_lo > C_B`.
  have hex_lo : ∃ μ_lo : ℝ, μ_min < μ_lo ∧ C_B < lqNetworkBudgetFn β w hG θ μ_lo := by
    rcases hExt2 with ⟨hw_lt, hnorm_gt⟩ | hw_gt
    · have hw_neg : w < 0 := by simp only [w]; linarith
      refine ⟨0, mul_neg_of_neg_of_pos hw_neg (networkAmplification_pos hSpec kmax), ?_⟩
      rw [lqNetworkBudgetFn_zero hSpec hw_neg.ne θ]
      exact hnorm_gt
    · have hw_pos : 0 < w := by simp only [w]; linarith
      have hc_pos : 0 < μ_min := mul_pos hw_pos (networkAmplification_pos hSpec kmax)
      have hθ_pos : 0 < ‖networkPCProj hG θ kmax‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hθ kmax))
      set A := (N : ℝ)⁻¹ * (μ_min ^ 2 * ‖networkPCProj hG θ kmax‖ ^ 2)
      have hA_pos : 0 < A := mul_pos hNpos (mul_pos (sq_pos_of_pos hc_pos) hθ_pos)
      set δ := min (1 : ℝ) (A / (C_B + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hA_pos (by linarith))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_leA : δ ≤ A / (C_B + 1) := min_le_right _ _
      refine ⟨μ_min + δ, by linarith, ?_⟩
      have hsingle : (μ_min / δ) ^ 2 * ‖networkPCProj hG θ kmax‖ ^ 2 ≤
          ∑ k : Fin N,
            (w * networkAmplification β N (networkEigenvalue hG k) /
              (μ_min + δ - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
              ‖networkPCProj hG θ k‖ ^ 2 := by
        have hterm := Finset.single_le_sum
          (f := fun k : Fin N ↦
            (w * networkAmplification β N (networkEigenvalue hG k) /
              (μ_min + δ - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
              ‖networkPCProj hG θ k‖ ^ 2)
          (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ kmax)
        simpa only [μ_min, add_sub_cancel_left] using hterm
      have hval : C_B + 1 ≤ (N : ℝ)⁻¹ * ((μ_min / δ) ^ 2 * ‖networkPCProj hG θ kmax‖ ^ 2) := by
        have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
        have h1 : A / δ ≤ A / δ ^ 2 :=
          div_le_div_of_nonneg_left hA_pos.le (sq_pos_of_pos hδ_pos) hδ_sq_le
        have h2 : C_B + 1 ≤ A / δ := by
          rw [le_div_iff₀ hδ_pos]
          have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < C_B + 1)).mp hδ_leA
          linarith
        have h3 : (N : ℝ)⁻¹ * ((μ_min / δ) ^ 2 * ‖networkPCProj hG θ kmax‖ ^ 2) = A / δ ^ 2 := by
          simp only [A]
          rw [div_pow]
          ring
        linarith
      rw [lqNetworkBudgetFn_apply]
      have hmul := mul_le_mul_of_nonneg_left hsingle hNpos.le
      linarith
  obtain ⟨μ_lo, hμ_lo_gt, hf_lo⟩ := hex_lo
  -- Construct an upper endpoint `μ_hi ≥ μ_lo` with `f μ_hi < C_B`.
  set S := (N : ℝ)⁻¹ * ∑ k : Fin N,
    (w * networkAmplification β N (networkEigenvalue hG k)) ^ 2 * ‖networkPCProj hG θ k‖ ^ 2
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg hNpos.le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  set R := max (μ_lo - μ_min + 1) (max (1 : ℝ) (S / C_B + 1))
  have hR_ge1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_gt : S / C_B < R :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hμ_le : μ_lo ≤ μ_min + R := by
    have := le_max_left (μ_lo - μ_min + 1) (max (1 : ℝ) (S / C_B + 1))
    linarith
  have hf_hi : lqNetworkBudgetFn β w hG θ (μ_min + R) < C_B := by
    have hbound : lqNetworkBudgetFn β w hG θ (μ_min + R) ≤ S / R ^ 2 := by
      rw [lqNetworkBudgetFn_apply]
      have hsum_le : ∑ k : Fin N,
          (w * networkAmplification β N (networkEigenvalue hG k) /
            (μ_min + R - w * networkAmplification β N (networkEigenvalue hG k))) ^ 2 *
            ‖networkPCProj hG θ k‖ ^ 2 ≤
          ∑ k : Fin N,
            ((w * networkAmplification β N (networkEigenvalue hG k)) ^ 2 / R ^ 2) *
              ‖networkPCProj hG θ k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [div_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hden : R ≤ μ_min + R - w * networkAmplification β N (networkEigenvalue hG k) := by
          linarith [hle_min k]
        have hden_sq : R ^ 2 ≤
            (μ_min + R - w * networkAmplification β N (networkEigenvalue hG k)) ^ 2 := by
          nlinarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hR_pos) hden_sq
      have hmul := mul_le_mul_of_nonneg_left hsum_le hNpos.le
      have hS_eq : (N : ℝ)⁻¹ * ∑ k : Fin N,
          ((w * networkAmplification β N (networkEigenvalue hG k)) ^ 2 / R ^ 2) *
            ‖networkPCProj hG θ k‖ ^ 2 = S / R ^ 2 := by
        simp only [S]
        have hterm : ∀ k : Fin N,
            ((w * networkAmplification β N (networkEigenvalue hG k)) ^ 2 / R ^ 2) *
              ‖networkPCProj hG θ k‖ ^ 2 =
            ((w * networkAmplification β N (networkEigenvalue hG k)) ^ 2 *
              ‖networkPCProj hG θ k‖ ^ 2) / R ^ 2 := fun k ↦ by ring
        simp_rw [hterm, ← Finset.sum_div]
        ring
      linarith
    have hRsq : R ≤ R ^ 2 := by nlinarith
    have hdiv_lt : S / R ^ 2 < C_B := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      have hSC : S < R * C_B := (div_lt_iff₀ hCB).mp hR_gt
      nlinarith
    linarith
  -- Apply IVT on `[μ_lo, μ_min + R]`.
  have hcont : ContinuousOn (lqNetworkBudgetFn β w hG θ) (Set.Icc μ_lo (μ_min + R)) :=
    continuousOn_lqNetworkBudgetFn hG θ fun k ↦ lt_of_le_of_lt (hle_min k) hμ_lo_gt
  have hmem : C_B ∈ Set.Icc (lqNetworkBudgetFn β w hG θ (μ_min + R))
      (lqNetworkBudgetFn β w hG θ μ_lo) :=
    ⟨hf_hi.le, hf_lo.le⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc' hμ_le hcont hmem
  have hμ_gt : ∀ k : Fin N, w * networkAmplification β N (networkEigenvalue hG k) < μ :=
    fun k ↦ lt_of_le_of_lt (hle_min k) (lt_of_lt_of_le hμ_lo_gt hμ_mem.1)
  refine ⟨μ, ⟨hμ_gt, hμ_eq⟩, ?_⟩
  rintro μ' ⟨hμ'_gt, hμ'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := lqNetworkBudgetFn_strictAnti hSpec hw_ne hθ hμ'_gt hlt
    linarith
  · have := lqNetworkBudgetFn_strictAnti hSpec hw_ne hθ hμ_gt hgt
    linarith

/-! ### 4. Optimal targeted network intervention (`thm:LQ`) -/

/-- Explicit optimal targeted intervention in the finite-network linear-quadratic game for a given
Lagrange multiplier `μ`. -/
def lqNetworkOptimalIntervention {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (β w : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (θ : Fin N → H) (μ : ℝ) :
    Fin N → H :=
  fun i ↦ ∑ k : Fin N,
    ((w * networkAmplification β N (networkEigenvalue hG k) /
        (μ - w * networkAmplification β N (networkEigenvalue hG k))) *
      networkEigenvector hG k i) • networkPCProj hG θ k

/-- Unapplied definitional formula for `lqNetworkOptimalIntervention`. -/
theorem lqNetworkOptimalIntervention_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β w : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (μ : ℝ) :
    lqNetworkOptimalIntervention β w hG θ μ =
      fun i ↦ ∑ k : Fin N,
        ((w * networkAmplification β N (networkEigenvalue hG k) /
            (μ - w * networkAmplification β N (networkEigenvalue hG k))) *
          networkEigenvector hG k i) • networkPCProj hG θ k := by
  rfl

/-- Coordinate evaluation formula for `lqNetworkOptimalIntervention`. -/
@[simp]
theorem lqNetworkOptimalIntervention_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β w : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (μ : ℝ) (i : Fin N) :
    lqNetworkOptimalIntervention β w hG θ μ i =
      ∑ k : Fin N,
        ((w * networkAmplification β N (networkEigenvalue hG k) /
            (μ - w * networkAmplification β N (networkEigenvalue hG k))) *
          networkEigenvector hG k i) • networkPCProj hG θ k := by
  rfl

/-- Principal-component projection of `lqNetworkOptimalIntervention`. -/
theorem networkPCProj_lqNetworkOptimalIntervention {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β w : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (μ : ℝ) (k : Fin N) :
    networkPCProj hG (lqNetworkOptimalIntervention β w hG θ μ) k =
      (w * networkAmplification β N (networkEigenvalue hG k) /
        (μ - w * networkAmplification β N (networkEigenvalue hG k))) •
        networkPCProj hG θ k := by
  rw [lqNetworkOptimalIntervention_def]
  exact networkPCProj_spectral_lincomb hG
    (fun m ↦ w * networkAmplification β N (networkEigenvalue hG m) /
      (μ - w * networkAmplification β N (networkEigenvalue hG m)))
    (networkPCProj hG θ) k

/-- Average squared norm of `lqNetworkOptimalIntervention` equals `lqNetworkBudgetFn`. -/
theorem inv_mul_networkNormSq_lqNetworkOptimalIntervention {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β w : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (μ : ℝ) :
    (N : ℝ)⁻¹ * networkNormSq (lqNetworkOptimalIntervention β w hG θ μ) =
      lqNetworkBudgetFn β w hG θ μ := by
  rw [← sum_norm_sq_networkPCProj hG, lqNetworkBudgetFn_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [networkPCProj_lqNetworkOptimalIntervention, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Exact completing-the-square Lagrangian identity comparing any intervention `θHat` against
`lqNetworkOptimalIntervention β w hG θ μ`. -/
theorem lqNetworkLagrangian_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (β w : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ θHat : Fin N → H) (C_B μ : ℝ)
    (hμ_gt : ∀ k : Fin N, w * networkAmplification β N (networkEigenvalue hG k) < μ)
    (hμ_eq : lqNetworkBudgetFn β w hG θ μ = C_B) :
    let θBar := lqNetworkOptimalIntervention β w hG θ μ
    w * networkNormSq (lqNetworkEquilibrium β hG (θ + θBar)) -
        w * networkNormSq (lqNetworkEquilibrium β hG (θ + θHat)) =
      ∑ k : Fin N,
        (μ - w * networkAmplification β N (networkEigenvalue hG k)) *
          ‖networkPCProj hG (θHat - θBar) k‖ ^ 2 +
        μ * ((N : ℝ) * C_B - networkNormSq θHat) := by
  intro θBar
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hbar_sq : networkNormSq θBar = (N : ℝ) * C_B := by
    have h1 := inv_mul_networkNormSq_lqNetworkOptimalIntervention β w hG θ μ
    rw [hμ_eq] at h1
    calc
      networkNormSq θBar = (N : ℝ) * ((N : ℝ)⁻¹ * networkNormSq θBar) := by
        rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
      _ = (N : ℝ) * C_B := by rw [h1]
  rw [networkNormSq_lqNetworkEquilibrium, networkNormSq_lqNetworkEquilibrium,
    ← hbar_sq, ← sum_norm_sq_networkPCProj hG θBar, ← sum_norm_sq_networkPCProj hG θHat,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set c := w * networkAmplification β N (networkEigenvalue hG k)
  set θk := networkPCProj hG θ k
  set bk := networkPCProj hG θBar k
  set hk := networkPCProj hG θHat k
  set δk := networkPCProj hG (θHat - θBar) k
  have hden : μ - c ≠ 0 := (sub_pos.mpr (hμ_gt k)).ne'
  have hbk : bk = (c / (μ - c)) • θk := networkPCProj_lqNetworkOptimalIntervention β w hG θ μ k
  have hδk : δk = hk - bk := networkPCProj_sub hG θHat θBar k
  have hhk : hk = bk + δk := by rw [hδk]; abel
  have hθbk : networkPCProj hG (θ + θBar) k = θk + bk := networkPCProj_add hG θ θBar k
  have hθhk : networkPCProj hG (θ + θHat) k = (θk + bk) + δk := by
    rw [networkPCProj_add hG θ θHat k]
    change θk + hk = (θk + bk) + δk
    rw [hhk]
    abel
  have hlin : μ • bk - c • (θk + bk) = 0 := by
    rw [hbk, smul_add, smul_smul, smul_smul]
    have hcoeff : μ * (c / (μ - c)) - (c + c * (c / (μ - c))) = 0 := by
      field_simp [hden]
      ring
    calc
      (μ * (c / (μ - c))) • θk - (c • θk + (c * (c / (μ - c))) • θk)
        = (μ * (c / (μ - c)) - (c + c * (c / (μ - c)))) • θk := by
          rw [← add_smul, ← sub_smul]
      _ = 0 := by rw [hcoeff, zero_smul]
  have hinner0 : μ * ⟪bk, δk⟫_ℝ - c * ⟪θk + bk, δk⟫_ℝ = 0 := by
    have h0 : ⟪μ • bk - c • (θk + bk), δk⟫_ℝ = 0 := by rw [hlin, inner_zero_left]
    simpa only [inner_sub_left, real_inner_smul_left] using h0
  rw [hθbk, hθhk, hhk, norm_add_sq_real (θk + bk) δk, norm_add_sq_real bk δk]
  have hc_eq : w * (networkAmplification β N (networkEigenvalue hG k) * ‖θk + bk‖ ^ 2) -
      w * (networkAmplification β N (networkEigenvalue hG k) *
        (‖θk + bk‖ ^ 2 + 2 * ⟪θk + bk, δk⟫_ℝ + ‖δk‖ ^ 2)) =
      c * (-(2 * ⟪θk + bk, δk⟫_ℝ) - ‖δk‖ ^ 2) := by
    simp only [c]
    ring
  rw [hc_eq]
  linarith

/-- Global optimality of `lqNetworkOptimalIntervention` for the finite-network linear-quadratic
intervention problem. -/
theorem isOptimalNetworkIntervention_lqNetworkOptimalIntervention {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} [NeZero N]
    (β : ℝ) (P : H → H → ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : Fin N → H) (C_B w_tilde μ : ℝ)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG)
    (hExt : AssumptionExternalityNetwork β P G θ C_B w_tilde)
    (hθ : ∀ k, networkPCProj hG θ k ≠ 0)
    (hμ_gt : ∀ k : Fin N,
      (w_tilde + (2 * (N : ℝ))⁻¹) * networkAmplification β N (networkEigenvalue hG k) < μ)
    (hμ_eq : lqNetworkBudgetFn β (w_tilde + (2 * (N : ℝ))⁻¹) hG θ μ = C_B) :
    IsOptimalNetworkIntervention (fun _ ↦ Set.univ) (lqUtility β P) θ G C_B
      (lqNetworkOptimalIntervention β (w_tilde + (2 * (N : ℝ))⁻¹) hG θ μ) := by
  set w := w_tilde + (2 * (N : ℝ))⁻¹
  set θBar := lqNetworkOptimalIntervention β w hG θ μ
  have hExt1 := ((assumptionExternalityNetwork_iff β P G θ C_B w_tilde).mp hExt).1
  have hμ_pos : 0 < μ := lqNetworkMultiplier_pos β P hG θ C_B w_tilde μ hSpec hExt hθ hμ_gt hμ_eq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [isOptimalNetworkIntervention_iff]
  refine ⟨?_, lqNetworkEquilibrium β hG (θ + θBar),
    isNetworkNashEquilibrium_lqNetworkEquilibrium β P hG hSpec (θ + θBar), ?_⟩
  · have hbud := inv_mul_networkNormSq_lqNetworkOptimalIntervention β w hG θ μ
    rw [networkNormSq_def] at hbud
    linarith
  · intro θHat hHat_bud aHat haHat
    have haHat_eq : aHat = lqNetworkEquilibrium β hG (θ + θHat) :=
      eq_lqNetworkEquilibrium_of_isNetworkNashEquilibrium β P hG hSpec (θ + θHat) aHat haHat
    rw [haHat_eq,
      networkWelfare_lq_eq_mul_normSq β P hG hSpec θ w_tilde hExt1 θHat,
      networkWelfare_lq_eq_mul_normSq β P hG hSpec θ w_tilde hExt1 θBar]
    have hlag := lqNetworkLagrangian_sub_eq β w hG θ θHat C_B μ hμ_gt hμ_eq
    have hsum_nonneg : 0 ≤ ∑ k : Fin N,
        (μ - w * networkAmplification β N (networkEigenvalue hG k)) *
          ‖networkPCProj hG (θHat - θBar) k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_pos.mpr (hμ_gt k)).le (sq_nonneg _)
    have hbud_nonneg : 0 ≤ (N : ℝ) * C_B - networkNormSq θHat := by
      have h1 : networkNormSq θHat ≤ (N : ℝ) * C_B := by
        rw [networkNormSq_def]
        have := mul_le_mul_of_nonneg_left hHat_bud hNpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
      linarith
    have hμbud : 0 ≤ μ * ((N : ℝ) * C_B - networkNormSq θHat) :=
      mul_nonneg hμ_pos.le hbud_nonneg
    linarith

/-- Uniqueness of the optimal targeted intervention for the finite-network linear-quadratic game. -/
theorem eq_lqNetworkOptimalIntervention_of_isOptimal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} [NeZero N]
    (β : ℝ) (P : H → H → ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ θHat : Fin N → H) (C_B w_tilde μ : ℝ)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG)
    (hExt : AssumptionExternalityNetwork β P G θ C_B w_tilde)
    (hθ : ∀ k, networkPCProj hG θ k ≠ 0)
    (hμ_gt : ∀ k : Fin N,
      (w_tilde + (2 * (N : ℝ))⁻¹) * networkAmplification β N (networkEigenvalue hG k) < μ)
    (hμ_eq : lqNetworkBudgetFn β (w_tilde + (2 * (N : ℝ))⁻¹) hG θ μ = C_B)
    (hopt : IsOptimalNetworkIntervention (fun _ ↦ Set.univ) (lqUtility β P) θ G C_B θHat) :
    θHat = lqNetworkOptimalIntervention β (w_tilde + (2 * (N : ℝ))⁻¹) hG θ μ := by
  set w := w_tilde + (2 * (N : ℝ))⁻¹
  set θBar := lqNetworkOptimalIntervention β w hG θ μ
  have hExt1 := ((assumptionExternalityNetwork_iff β P G θ C_B w_tilde).mp hExt).1
  have hμ_pos : 0 < μ := lqNetworkMultiplier_pos β P hG θ C_B w_tilde μ hSpec hExt hθ hμ_gt hμ_eq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [isOptimalNetworkIntervention_iff] at hopt
  rcases hopt with ⟨hHat_bud, aHat, haHat, hdom⟩
  have haHat_eq : aHat = lqNetworkEquilibrium β hG (θ + θHat) :=
    eq_lqNetworkEquilibrium_of_isNetworkNashEquilibrium β P hG hSpec (θ + θHat) aHat haHat
  have hbar_bud : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θBar i‖ ^ 2 ≤ C_B := by
    have h1 := inv_mul_networkNormSq_lqNetworkOptimalIntervention β w hG θ μ
    rw [networkNormSq_def] at h1
    linarith
  have hge := hdom θBar hbar_bud (lqNetworkEquilibrium β hG (θ + θBar))
    (isNetworkNashEquilibrium_lqNetworkEquilibrium β P hG hSpec (θ + θBar))
  rw [haHat_eq,
    networkWelfare_lq_eq_mul_normSq β P hG hSpec θ w_tilde hExt1 θBar,
    networkWelfare_lq_eq_mul_normSq β P hG hSpec θ w_tilde hExt1 θHat] at hge
  have hlag := lqNetworkLagrangian_sub_eq β w hG θ θHat C_B μ hμ_gt hμ_eq
  have hbud_nonneg : 0 ≤ (N : ℝ) * C_B - networkNormSq θHat := by
    have h1 : networkNormSq θHat ≤ (N : ℝ) * C_B := by
      rw [networkNormSq_def]
      have := mul_le_mul_of_nonneg_left hHat_bud hNpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
    linarith
  have hμbud : 0 ≤ μ * ((N : ℝ) * C_B - networkNormSq θHat) :=
    mul_nonneg hμ_pos.le hbud_nonneg
  have hsum_nonneg : 0 ≤ ∑ k : Fin N,
      (μ - w * networkAmplification β N (networkEigenvalue hG k)) *
        ‖networkPCProj hG (θHat - θBar) k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_pos.mpr (hμ_gt k)).le (sq_nonneg _)
  have hsum_zero : ∑ k : Fin N,
      (μ - w * networkAmplification β N (networkEigenvalue hG k)) *
        ‖networkPCProj hG (θHat - θBar) k‖ ^ 2 = 0 := by
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sub_pos.mpr (hμ_gt k)).le (sq_nonneg _)).mp hsum_zero
  apply networkPCProj_injective hG
  intro k
  have hk := hterm_zero k (Finset.mem_univ k)
  have hcoeff_pos : 0 < μ - w * networkAmplification β N (networkEigenvalue hG k) :=
    sub_pos.mpr (hμ_gt k)
  have hnorm0 : ‖networkPCProj hG (θHat - θBar) k‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hk).resolve_left hcoeff_pos.ne'
  have hsub0 : networkPCProj hG (θHat - θBar) k = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  rw [networkPCProj_sub] at hsub0
  exact sub_eq_zero.mp hsub0

/-- Characterization of the unique optimal targeted intervention in the finite-network
linear-quadratic game: spectral projection scaling and pointwise cosine similarity with the
eigenvectors of the adjacency matrix. -/
theorem thm_lq_network {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    {N : ℕ} [NeZero N] (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : NetworkActionSpace ℱ P T N) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusNetwork β G hG)
    (hExt : AssumptionExternalityNetwork β Pext G θ C_B w_tilde)
    (hNonzero : AssumptionNetworkNonzeroProj ℱ P T hG θ) :
    let w := w_tilde + (2 * (N : ℝ))⁻¹
    ∃ (θBar : NetworkActionSpace ℱ P T N) (μ : ℝ),
      IsOptimalNetworkIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ G C_B θBar ∧
      (∀ θ', IsOptimalNetworkIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ G C_B θ' →
        θ' = θBar) ∧
      (∀ k : Fin N, w * networkAmplification β N (networkEigenvalue hG k) < μ) ∧
      lqNetworkBudgetFn β w hG θ μ = C_B ∧
      (∀ μ' : ℝ,
        (∀ k : Fin N, w * networkAmplification β N (networkEigenvalue hG k) < μ') →
        lqNetworkBudgetFn β w hG θ μ' = C_B → μ' = μ) ∧
      (∀ k : Fin N,
        networkPCProj hG θBar k =
          (w * networkAmplification β N (networkEigenvalue hG k) /
            (μ - w * networkAmplification β N (networkEigenvalue hG k))) •
            networkPCProj hG θ k) ∧
      (∀ k : Fin N, ∀ᵐ p ∂progDomainMeasure ℱ P T,
        cosineSimilarity (evalNetworkAction θBar p) (networkEigenvector hG k) =
          (‖evalNetworkAction θ p‖ / ‖evalNetworkAction θBar p‖) *
            cosineSimilarity (evalNetworkAction θ p) (networkEigenvector hG k) *
            (w * networkAmplification β N (networkEigenvalue hG k) /
              (μ - w * networkAmplification β N (networkEigenvalue hG k)))) := by
  intro w
  have hθ_ne : ∀ k : Fin N, networkPCProj hG θ k ≠ 0 := by
    intro k hk0
    have hzero : ∀ᵐ p ∂progDomainMeasure ℱ P T,
        (networkPCProj hG θ k : ActionSpace ℱ P T) p = 0 := by
      rw [hk0]
      exact Lp.coeFn_zero ℝ 2 (progDomainMeasure ℱ P T)
    have hfalse : ∀ᵐ p ∂progDomainMeasure ℱ P T, False := by
      filter_upwards [hzero, (assumptionNetworkNonzeroProj_iff ℱ P T hG θ).mp hNonzero k]
        with p hp0 hpne
      exact hpne hp0
    have huniv0 : progDomainMeasure ℱ P T Set.univ = 0 := by
      simpa [ae_iff] using hfalse
    exact hpos.ne' huniv0
  obtain ⟨μ, ⟨hμ_gt, hμ_eq⟩, hμ_uniq⟩ :=
    existsUnique_lqNetworkMultiplier β Pext hG θ C_B w_tilde hCB hSpec hExt hθ_ne
  set θBar := lqNetworkOptimalIntervention β w hG θ μ
  have hw_ne : w ≠ 0 := by
    rcases ((assumptionExternalityNetwork_iff β Pext G θ C_B w_tilde).mp hExt).2 with
      ⟨hw_lt, _⟩ | hw_gt
    · exact ne_of_lt (by simp only [w]; linarith)
    · exact ne_of_gt (by simp only [w]; linarith)
  refine ⟨θBar, μ,
    isOptimalNetworkIntervention_lqNetworkOptimalIntervention β Pext hG θ C_B w_tilde μ
      hSpec hExt hθ_ne hμ_gt hμ_eq,
    fun θ' hθ' ↦ eq_lqNetworkOptimalIntervention_of_isOptimal β Pext hG θ θ' C_B w_tilde μ
      hSpec hExt hθ_ne hμ_gt hμ_eq hθ',
    hμ_gt, hμ_eq, fun μ' h1 h2 ↦ hμ_uniq μ' ⟨h1, h2⟩,
    fun k ↦ networkPCProj_lqNetworkOptimalIntervention β w hG θ μ k,
    fun k ↦ ?_⟩
  set c := w * networkAmplification β N (networkEigenvalue hG k) /
    (μ - w * networkAmplification β N (networkEigenvalue hG k))
  have hc_ne : c ≠ 0 :=
    div_ne_zero (mul_ne_zero hw_ne (networkAmplification_pos hSpec k).ne')
      (sub_pos.mpr (hμ_gt k)).ne'
  have hpc : networkPCProj hG θBar k = c • networkPCProj hG θ k :=
    networkPCProj_lqNetworkOptimalIntervention β w hG θ μ k
  have hsmul_ae : (⇑(networkPCProj hG θBar k) : ProgDomain Ω ℱ T → ℝ) =ᵐ[progDomainMeasure ℱ P T]
      fun p ↦ c * (networkPCProj hG θ k : ActionSpace ℱ P T) p := by
    rw [hpc]
    filter_upwards [Lp.coeFn_smul c (networkPCProj hG θ k)] with p hp
    simpa [smul_eq_mul] using hp
  filter_upwards [ae_eval_networkPCProj_eq_inner ℱ P T hG θ k,
    ae_eval_networkPCProj_eq_inner ℱ P T hG θBar k,
    hsmul_ae, (assumptionNetworkNonzeroProj_iff ℱ P T hG θ).mp hNonzero k]
    with p hpθ hpθBar hpsmul hpne
  have hinner_θ_ne : ⟪evalNetworkAction θ p, networkEigenvector hG k⟫_ℝ ≠ 0 :=
    hpθ ▸ hpne
  have hinner_eq : ⟪evalNetworkAction θBar p, networkEigenvector hG k⟫_ℝ =
      c * ⟪evalNetworkAction θ p, networkEigenvector hG k⟫_ℝ := by
    rw [← hpθBar, ← hpθ, hpsmul]
  have hθ_p_ne : evalNetworkAction θ p ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hinner_θ_ne
    exact hinner_θ_ne rfl
  have hθBar_p_ne : evalNetworkAction θBar p ≠ 0 := by
    intro h0
    have h1 : ⟪evalNetworkAction θBar p, networkEigenvector hG k⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [h1] at hinner_eq
    exact mul_ne_zero hc_ne hinner_θ_ne hinner_eq.symm
  exact InnerProductSpace.cosineSimilarity_ratio_of_inner_eq_mul
    (norm_networkEigenvector hG k) hθ_p_ne hθBar_p_ne hinner_eq

/-! ### 5. Counterexample to literal spectral bound and non-vacuity witness -/

private theorem twoNode_eigenvalues_eq :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    networkEigenvalue hG ⟨0, by omega⟩ = 1 ∧
      networkEigenvalue hG ⟨1, by omega⟩ = -1 := by
  intro G hG
  have heig_pm : ∀ k : Fin 2, networkEigenvalue hG k = 1 ∨ networkEigenvalue hG k = -1 := by
    intro k
    set v := networkEigenvector hG k
    set lam := networkEigenvalue hG k
    have hv_norm : ‖v‖ = 1 := norm_networkEigenvector hG k
    have hmul := mulVec_networkEigenvector hG k
    have h0 : v 1 = lam * v 0 := by
      simpa [v, lam, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul] using congrFun hmul 0
    have h1 : v 0 = lam * v 1 := by
      simpa [v, lam, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul] using congrFun hmul 1
    have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have hs := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow, Fin.sum_univ_two] at hs
      simpa [Real.norm_eq_abs, sq_abs] using hs.symm
    have hsq_lam : lam ^ 2 = 1 := by
      have : lam ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = v 0 ^ 2 + v 1 ^ 2 := by
        calc
          lam ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = (lam * v 0) ^ 2 + (lam * v 1) ^ 2 := by ring
          _ = v 1 ^ 2 + v 0 ^ 2 := by rw [← h0, ← h1]
          _ = v 0 ^ 2 + v 1 ^ 2 := by ring
      rwa [hsq, mul_one] at this
    exact sq_eq_one_iff.mp hsq_lam
  have hne : networkEigenvalue hG ⟨0, by omega⟩ ≠ networkEigenvalue hG ⟨1, by omega⟩ := by
    intro heq
    set v0 := networkEigenvector hG ⟨0, by omega⟩
    set v1 := networkEigenvector hG ⟨1, by omega⟩
    set lam := networkEigenvalue hG ⟨0, by omega⟩
    have hv0_1 : v0 1 = lam * v0 0 := by
      simpa [v0, lam, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul] using congrFun (mulVec_networkEigenvector hG ⟨0, by omega⟩) 0
    have hv1_1 : v1 1 = lam * v1 0 := by
      have := congrFun (mulVec_networkEigenvector hG ⟨1, by omega⟩) 0
      rw [← heq] at this
      simpa [v1, lam, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul] using this
    have horth : v0 0 * v1 0 + v0 1 * v1 1 = 0 := by
      have h := sum_mul_networkEigenvector hG ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [Fin.sum_univ_two] at h
      simpa only [Fin.mk.injEq, zero_ne_one, ↓reduceIte] using h
    have hlam_sq : lam ^ 2 = 1 := by
      rcases heig_pm ⟨0, by omega⟩ with h | h <;> simp [lam, h]
    have hprod0 : v0 0 * v1 0 = 0 := by
      rw [hv0_1, hv1_1] at horth
      have : (1 + lam ^ 2) * (v0 0 * v1 0) = 0 := by linarith
      rw [hlam_sq] at this
      linarith
    have hsq0 : v0 0 ^ 2 + v0 1 ^ 2 = 1 := by
      have hs := EuclideanSpace.norm_sq_eq v0
      rw [norm_networkEigenvector hG ⟨0, by omega⟩, one_pow, Fin.sum_univ_two] at hs
      simpa [Real.norm_eq_abs, sq_abs] using hs.symm
    have hsq1 : v1 0 ^ 2 + v1 1 ^ 2 = 1 := by
      have hs := EuclideanSpace.norm_sq_eq v1
      rw [norm_networkEigenvector hG ⟨1, by omega⟩, one_pow, Fin.sum_univ_two] at hs
      simpa [Real.norm_eq_abs, sq_abs] using hs.symm
    rcases mul_eq_zero.mp hprod0 with h0 | h1
    · rw [h0, mul_zero] at hv0_1
      rw [h0, hv0_1] at hsq0
      norm_num at hsq0
    · rw [h1, mul_zero] at hv1_1
      rw [h1, hv1_1] at hsq1
      norm_num at hsq1
  have hanti : networkEigenvalue hG ⟨1, by omega⟩ ≤ networkEigenvalue hG ⟨0, by omega⟩ :=
    antitone_networkEigenvalue hG (by decide : (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩)
  rcases heig_pm ⟨0, by omega⟩ with h0 | h0 <;> rcases heig_pm ⟨1, by omega⟩ with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · exact ⟨h0, h1⟩
  · linarith
  · exact (hne (h0.trans h1.symm)).elim

/-- Counterexample showing that the literal upper-eigenvalue condition $\beta \lambda_1(G) < N$
fails to guarantee invertibility of $I - (\beta / N) G$ when $\beta < 0$: for $N = 2$,
$G = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and $\beta = -2$, we have
$\beta \lambda_1(G) = -2 < 2$, yet $I - (\beta / 2) G$ annihilates $(1, -1)^\top$, is
non-invertible, and violates `AssumptionSpectralRadiusNetwork`. -/
theorem counterexample_literal_assum_spectral_radius_network :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    (-2 : ℝ) * networkEigenvalue hG ⟨0, by omega⟩ < (2 : ℝ) ∧
    ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - ((-2 : ℝ) / (2 : ℝ)) • G) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - ((-2 : ℝ) / (2 : ℝ)) • G).mulVec ![(1 : ℝ), -1] = 0 ∧
    ¬ AssumptionSpectralRadiusNetwork (-2) G hG := by
  intro G hG
  obtain ⟨hlam0, hlam1⟩ := twoNode_eigenvalues_eq
  have hmul0 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - ((-2 : ℝ) / (2 : ℝ)) • G).mulVec
      ![(1 : ℝ), -1] = 0 := by
    ext i
    fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [hlam0]; norm_num, ?_, hmul0, ?_⟩
  · rintro ⟨U, hU⟩
    have hv : (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(1 : ℝ), -1] = ![(1 : ℝ), -1] :=
      Matrix.one_mulVec _
    have hzero : ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        ((U : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(1 : ℝ), -1]) = 0 := by
      rw [hU, hmul0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, hv] at hzero
    have h0 := congrFun hzero 0
    norm_num at h0
  · intro hSpec
    have hpos := spectral_factor_pos hSpec ⟨1, by omega⟩
    rw [hlam1] at hpos
    norm_num at hpos

/-- Concrete non-vacuity witness instantiating every hypothesis of `thm_lq_network` on the
two-node symmetric graph `!![0, 1; 1, 0]` over the nontrivial progressive space on `Bool`. -/
theorem witness_thm_lq_network :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let c : ActionSpace ℱ P T := Lp.const 2 (progDomainMeasure ℱ P T) (1 : ℝ)
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let θ : NetworkActionSpace ℱ P T 2 := ![c, (2 : ℝ) • c]
    0 < progDomainMeasure ℱ P T Set.univ ∧
    (0 : ℝ) < 1 ∧
    AssumptionSpectralRadiusNetwork 1 G hG ∧
    AssumptionExternalityNetwork 1 (fun (_ _ : ActionSpace ℱ P T) ↦ (0 : ℝ)) G θ 1 0 ∧
    AssumptionNetworkNonzeroProj ℱ P T hG θ := by
  intro ℱ P T c G hG θ
  refine ⟨progDomainMeasure_bool_univ_pos, zero_lt_one, ?_, ?_,
    (witness_simpleGraphonIntervention_and_nonzeroProj).1⟩
  · rw [assumptionSpectralRadiusNetwork_iff]
    intro i
    have hH := isHermitian_of_isSymm hG
    let e1 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let k : Fin 2 := Fin.cast (Fintype.card_fin 2) (e1.symm i)
    have heig : hH.eigenvalues i = networkEigenvalue hG k := by
      rw [networkEigenvalue_def, Matrix.IsHermitian.eigenvalues]
      congr 1
    obtain ⟨hlam0, hlam1⟩ := twoNode_eigenvalues_eq
    rw [heig]
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with h0 | h1
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hk0]
      change (1 : ℝ) * networkEigenvalue hG ⟨0, by omega⟩ < (2 : ℝ)
      rw [hlam0]
      norm_num
    · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk1]
      change (1 : ℝ) * networkEigenvalue hG ⟨1, by omega⟩ < (2 : ℝ)
      rw [hlam1]
      norm_num
  · rw [assumptionExternalityNetwork_iff]
    refine ⟨fun _ _ _ ↦ by simp, Or.inr (by norm_num)⟩

end Papers.arxiv_2507_00561

end
