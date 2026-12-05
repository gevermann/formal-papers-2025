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

public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import «Papers».arxiv_2510_16509.WassersteinSymmetry

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Set.Finite.Basic

/-!
# Group-Orbit Cost, Theoretical Guarantees, and Gibbs Posterior Inference

Formalizes Section 3 (`sec:bayesian_framework`) of Ghanem, Hyunwoong, and Mrad
(`arXiv:2510.16509v1`): the group-orbit cost function $\mathcal{C}(\Sigma, X)$, its three
fundamental properties (Bayesian Occam's razor, conjugation equivariance, and stability to
perturbations), the uniform-prior Gibbs posterior $P(\Sigma \mid X)$, and the Metropolis-Hastings
Markov chain bridged to `Matrix.metropolisHastings` with detailed balance and stationarity of the
Gibbs posterior.

## Main declarations

* `Papers.«arxiv-2510.16509».orbitCost`: the average squared Wasserstein distance
  $\mathcal{C}(\Sigma, X) = \frac{1}{|\Sigma|}\sum_{\sigma \in \Sigma} d(X, \sigma X)^2$.
* `Papers.«arxiv-2510.16509».occams_razor`: Proposition 1 (`prop:occams_razor`), characterizing
  $\mathcal{C}(\Sigma_S, X) < \mathcal{C}(\Sigma_L, X)$ for $\Sigma_S < \Sigma_L$ via comparison
  of average costs on $\Sigma_S$ and $\Sigma_L \setminus \Sigma_S$.
* `Papers.«arxiv-2510.16509».conjugation_equivariance`: Proposition 2
  (`prop:conjugation_invariance`), proving
  $\mathcal{C}(\Sigma, g X) = \mathcal{C}(g^{-1}\Sigma g, X)$ for isometric actions.
* `Papers.«arxiv-2510.16509».stability_to_perturbations`: Proposition 3 (`prop:stability`),
  establishing $|\mathcal{C}(\Sigma, X) - \mathcal{C}(\Sigma, Y)| \le 4 M d(X, Y) + 4 d(X, Y)^2$.
* `Papers.«arxiv-2510.16509».gibbsWeight` and `Papers.«arxiv-2510.16509».gibbsPosterior`: the
  Gibbs posterior distribution over candidate subgroups and its MAP/Occam monotonicity.
* `Papers.«arxiv-2510.16509».mhAcceptanceProb` and `Papers.«arxiv-2510.16509».mh_detailed_balance`:
  Metropolis-Hastings acceptance probability and detailed balance for symmetric proposals.
* `Papers.«arxiv-2510.16509».mhTransitionMatrix`,
  `Papers.«arxiv-2510.16509».mhTransitionMatrix_apply_of_ne`,
  `Papers.«arxiv-2510.16509».mhTransitionMatrix_mem_rowStochastic`,
  `Papers.«arxiv-2510.16509».mhTransitionMatrix_detailed_balance`, and
  `Papers.«arxiv-2510.16509».mhTransitionMatrix_stationary`: full Metropolis-Hastings transition
  matrix bridged to `Matrix.metropolisHastings`, proving row-stochasticity, detailed balance, and
  stationarity of `gibbsPosterior`.

## Source correspondence

* Section 3.1 (`main.tex:90-171`, `\eqref{eq:cost}`, Propositions `prop:occams_razor`,
  `prop:conjugation_invariance`, `prop:stability`): `orbitCost`, `occams_razor`,
  `conjugation_equivariance`, `stability_to_perturbations`.
* Section 3.2 (`main.tex:172-177`, `\eqref{eq:gibbs_posterior}`): `gibbsWeight`,
  `gibbsPosterior`, `gibbsPosterior_lt_iff`, `occams_razor_posterior`.
* Section 3.3 (`main.tex:178-186`, `\eqref{eq:acceptance}`): `mhAcceptanceProb`,
  `mhAcceptanceProb_eq_min_exp`, `mh_detailed_balance`, `mhTransitionMatrix`,
  `mhTransitionMatrix_apply_of_ne`, `mhTransitionMatrix_mem_rowStochastic`,
  `mhTransitionMatrix_detailed_balance`, `mhTransitionMatrix_stationary`.
-/

public section

namespace Papers.arxiv_2510_16509

open scoped BigOperators Matrix

/-! ### Section 3.1: The Cost Function and Its Properties -/

section OrbitCost

/-- The group-orbit cost function
`𝒞(H, X) = (1 / |H|) ∑_{σ ∈ H} d(X, σ • X)^2` for a finite subgroup `H ≤ G`. -/
noncomputable def orbitCost {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) : ℝ :=
  (Fintype.card H : ℝ)⁻¹ * ∑ σ : H, symmWassersteinDist X ((σ : G) • X) ^ 2

theorem orbitCost_def {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) :
    orbitCost H X = (Fintype.card H : ℝ)⁻¹ * ∑ σ : H, symmWassersteinDist X ((σ : G) • X) ^ 2 := by
  unfold orbitCost
  rfl

/-- `orbitCost` is invariant under changing the `Fintype` instance on an equal subgroup. -/
theorem orbitCost_congr {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    {H K : Subgroup G} [instH : Fintype H] [instK : Fintype K] (hHK : H = K) {N : ℕ}
    (X : Fin N → E) :
    orbitCost H X = orbitCost K X := by
  subst hHK
  rw [Subsingleton.elim instH instK]

/-- `𝒞(H, X)` is always nonnegative. -/
theorem orbitCost_nonneg {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) :
    0 ≤ orbitCost H X := by
  unfold orbitCost
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- If a point cloud `X` is pointwise invariant under every `σ ∈ H`, then `𝒞(H, X) = 0`. -/
theorem orbitCost_eq_zero_of_smul_eq {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (H : Subgroup G) [Fintype H] {N : ℕ} {X : Fin N → E}
    (hInv : ∀ σ ∈ H, σ • X = X) :
    orbitCost H X = 0 := by
  unfold orbitCost
  have hsum : ∑ σ : H, symmWassersteinDist X ((σ : G) • X) ^ 2 = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by rw [hInv σ σ.2, symmWassersteinDist_self, sq, zero_mul]
  rw [hsum, mul_zero]

/-- If `d(X, σ • X) ≤ M` for all `σ ∈ H`, then `𝒞(H, X) ≤ M^2`. -/
theorem orbitCost_le_of_forall_dist_le {G E : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E)
    {M : ℝ} (hM : ∀ σ : H, symmWassersteinDist X ((σ : G) • X) ≤ M) :
    orbitCost H X ≤ M ^ 2 := by
  unfold orbitCost
  have hcard_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ σ : H, symmWassersteinDist X ((σ : G) • X) ^ 2 ≤ (Fintype.card H : ℝ) * M ^ 2 := by
    calc ∑ σ : H, symmWassersteinDist X ((σ : G) • X) ^ 2
        ≤ ∑ _ : H, M ^ 2 := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have h0 := symmWassersteinDist_nonneg X ((σ : G) • X)
          have hσ := hM σ
          nlinarith
      _ = (Fintype.card H : ℝ) * M ^ 2 := by simp
  calc (Fintype.card H : ℝ)⁻¹ * ∑ σ : H, symmWassersteinDist X ((σ : G) • X) ^ 2
      ≤ (Fintype.card H : ℝ)⁻¹ * ((Fintype.card H : ℝ) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = M ^ 2 := inv_mul_cancel_left₀ hcard_pos.ne' _

/-- **Proposition 1 (Occam's Razor, `prop:occams_razor`)**: for finite candidate subgroups
`H_S < H_L`, we have `𝒞(H_S, X) < 𝒞(H_L, X)` if and only if the average squared distance over `H_S`
is strictly less than the average squared distance over `H_L \ H_S`. -/
theorem occams_razor {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    {H_S H_L : Subgroup G} [Fintype H_S] [Fintype H_L] [DecidablePred (· ∈ H_S)]
    (hSub : H_S < H_L) {N : ℕ} (X : Fin N → E) :
    orbitCost H_S X < orbitCost H_L X ↔
      (∑ σ : H_S, symmWassersteinDist X ((σ : G) • X) ^ 2) / (Fintype.card H_S : ℝ) <
        (∑ σ ∈ (Finset.univ : Finset H_L).filter (fun σ : H_L ↦ (σ : G) ∉ H_S),
          symmWassersteinDist X ((σ : G) • X) ^ 2) /
          ((Fintype.card H_L : ℝ) - (Fintype.card H_S : ℝ)) := by
  let f : G → ℝ := fun g ↦ symmWassersteinDist X (g • X) ^ 2
  let cS : ℝ := ∑ σ : H_S, f (σ : G)
  let cDiff : ℝ :=
    ∑ σ ∈ (Finset.univ : Finset H_L).filter (fun (σ : H_L) ↦ (σ : G) ∉ H_S), f (σ : G)
  let nS : ℝ := Fintype.card H_S
  let nL : ℝ := Fintype.card H_L
  have hS_in :
      ∑ σ ∈ (Finset.univ : Finset H_L).filter (fun (σ : H_L) ↦ (σ : G) ∈ H_S), f (σ : G) = cS := by
    refine Finset.sum_bij (fun (σ : H_L) hi ↦ (⟨(σ : G), (Finset.mem_filter.mp hi).2⟩ : H_S))
      ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Subtype.ext (Subtype.mk.inj hab)
    · intro τ _
      exact ⟨⟨(τ : G), hSub.le τ.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.2⟩, Subtype.ext rfl⟩
    · intro _ _
      rfl
  have hL_split : ∑ σ : H_L, f (σ : G) = cS + cDiff := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H_L)
      (fun (σ : H_L) ↦ (σ : G) ∈ H_S), hS_in]
  have hnS_pos : 0 < nS := Nat.cast_pos.mpr Fintype.card_pos
  have hnL_pos : 0 < nL := Nat.cast_pos.mpr Fintype.card_pos
  have hssub : (H_S : Set G) ⊂ (H_L : Set G) :=
    ⟨hSub.le, fun h ↦ hSub.ne (SetLike.coe_injective (Set.Subset.antisymm hSub.le h))⟩
  have hcard_lt : Fintype.card H_S < Fintype.card H_L := Set.card_lt_card hssub
  have hdiff_pos : 0 < nL - nS := sub_pos.mpr (Nat.cast_lt.mpr hcard_lt)
  have hLHS : orbitCost H_S X = cS / nS := by
    unfold orbitCost
    rw [div_eq_inv_mul]
  have hRHS : orbitCost H_L X = (cS + cDiff) / nL := by
    unfold orbitCost
    rw [hL_split, div_eq_inv_mul]
  rw [hLHS, hRHS]
  change cS / nS < (cS + cDiff) / nL ↔ cS / nS < cDiff / (nL - nS)
  rw [div_lt_div_iff₀ hnS_pos hnL_pos, div_lt_div_iff₀ hnS_pos hdiff_pos]
  constructor <;> intro h <;> linarith

/-- **Proposition 2 (Conjugation Equivariance of Cost, `prop:conjugation_invariance`)**:
for any group `G` acting isometrically on `E`, finite subgroup `H ≤ G`, `g ∈ G`, and dataset
`X : Fin N → E`, `𝒞(H, g • X) = 𝒞(g⁻¹ H g, X)`. -/
theorem conjugation_equivariance {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (hIso : ∀ (g : G) (x y : E), dist (g • x) (g • y) = dist x y)
    (H : Subgroup G) [Fintype H] (g : G)
    [Fintype (Subgroup.comap (MulAut.conj g).toMonoidHom H)]
    {N : ℕ} (X : Fin N → E) :
    orbitCost H (g • X) = orbitCost (Subgroup.comap (MulAut.conj g).toMonoidHom H) X := by
  let H' := Subgroup.comap (MulAut.conj g).toMonoidHom H
  let e : H ≃ H' :=
    { toFun := fun σ ↦ ⟨g⁻¹ * (σ : G) * g, by
        change g * (g⁻¹ * (σ : G) * g) * g⁻¹ ∈ H
        simp [mul_assoc, σ.2]⟩
      invFun := fun τ ↦ ⟨g * (τ : G) * g⁻¹, τ.2⟩
      left_inv := fun σ ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun τ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hcard : Fintype.card H = Fintype.card H' := Fintype.card_congr e
  have hdist : ∀ σ : H,
      symmWassersteinDist (g • X) ((σ : G) • (g • X)) =
        symmWassersteinDist X ((e σ : G) • X) := by
    intro σ
    have hsmul : (σ : G) • (g • X) = g • ((e σ : G) • X) := by
      ext i
      simp [e, mul_smul]
    rw [hsmul]
    exact symmWassersteinDist_smul_smul g (hIso g) X ((e σ : G) • X)
  unfold orbitCost
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
  rw [hdist σ]

/-- When `H` is a normal subgroup of `G`, the orbit cost is strictly invariant under the action
of `G`: `𝒞(H, g • X) = 𝒞(H, X)`. -/
theorem orbitCost_smul_eq_of_normal {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (hIso : ∀ (g : G) (x y : E), dist (g • x) (g • y) = dist x y)
    (H : Subgroup G) [Fintype H] [hNorm : H.Normal] (g : G) {N : ℕ} (X : Fin N → E) :
    orbitCost H (g • X) = orbitCost H X := by
  have hcomap : Subgroup.comap (MulAut.conj g).toMonoidHom H = H := by
    ext x
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun hx ↦ by simpa [mul_assoc] using hNorm.conj_mem _ hx g⁻¹,
      fun hx ↦ hNorm.conj_mem x hx g⟩
  let _ : Fintype (Subgroup.comap (MulAut.conj g).toMonoidHom H) := by
    rw [hcomap]
    infer_instance
  exact (conjugation_equivariance hIso H g X).trans (orbitCost_congr hcomap X)

/-- **Proposition 3 (Stability to Perturbations, `prop:stability`)**: if `X, Y : Fin N → E`
satisfy `d(X, σ • X) ≤ M` for all `σ ∈ H`, then
`|𝒞(H, X) - 𝒞(H, Y)| ≤ 4 M d(X, Y) + 4 d(X, Y)^2`. -/
theorem stability_to_perturbations {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (hIso : ∀ (g : G) (x y : E), dist (g • x) (g • y) = dist x y)
    (H : Subgroup G) [Fintype H] {N : ℕ} [NeZero N] (X Y : Fin N → E)
    {M : ℝ} (hM : ∀ σ : H, symmWassersteinDist X ((σ : G) • X) ≤ M) :
    |orbitCost H X - orbitCost H Y| ≤
      4 * M * symmWassersteinDist X Y + 4 * symmWassersteinDist X Y ^ 2 := by
  let d := symmWassersteinDist X Y
  have hd0 : 0 ≤ d := symmWassersteinDist_nonneg X Y
  have hcard_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ σ : H,
      |symmWassersteinDist X ((σ : G) • X) ^ 2 - symmWassersteinDist Y ((σ : G) • Y) ^ 2| ≤
        4 * M * d + 4 * d ^ 2 := by
    intro σ
    let a := symmWassersteinDist X ((σ : G) • X)
    let b := symmWassersteinDist Y ((σ : G) • Y)
    have ha0 : 0 ≤ a := symmWassersteinDist_nonneg X _
    have hb0 : 0 ≤ b := symmWassersteinDist_nonneg Y _
    have hσ_iso : symmWassersteinDist ((σ : G) • Y) ((σ : G) • X) = d := by
      rw [symmWassersteinDist_smul_smul (σ : G) (hIso (σ : G)) Y X, symmWassersteinDist_comm]
    have hab1 : a ≤ b + 2 * d := by
      calc a ≤ symmWassersteinDist X Y + symmWassersteinDist Y ((σ : G) • X) :=
            symmWassersteinDist_triangle X Y ((σ : G) • X)
        _ ≤ d + (symmWassersteinDist Y ((σ : G) • Y) +
              symmWassersteinDist ((σ : G) • Y) ((σ : G) • X)) := by
            gcongr
            exact symmWassersteinDist_triangle Y ((σ : G) • Y) ((σ : G) • X)
        _ = b + 2 * d := by rw [hσ_iso]; ring
    have hba1 : b ≤ a + 2 * d := by
      have hσ_iso2 : symmWassersteinDist ((σ : G) • X) ((σ : G) • Y) = d :=
        symmWassersteinDist_smul_smul (σ : G) (hIso (σ : G)) X Y
      calc b ≤ symmWassersteinDist Y X + symmWassersteinDist X ((σ : G) • Y) :=
            symmWassersteinDist_triangle Y X ((σ : G) • Y)
        _ ≤ d + (symmWassersteinDist X ((σ : G) • X) +
              symmWassersteinDist ((σ : G) • X) ((σ : G) • Y)) := by
            rw [symmWassersteinDist_comm Y X]
            gcongr
            exact symmWassersteinDist_triangle X ((σ : G) • X) ((σ : G) • Y)
        _ = a + 2 * d := by rw [hσ_iso2]; ring
    have habs_ab : |a - b| ≤ 2 * d := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have haM : a ≤ M := hM σ
    have hbM : b ≤ M + 2 * d := by linarith
    have hab_sum : a + b ≤ 2 * M + 2 * d := by linarith
    have hsq_diff : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
      have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
    calc |a ^ 2 - b ^ 2|
        = |a - b| * (a + b) := hsq_diff
      _ ≤ (2 * d) * (2 * M + 2 * d) :=
          mul_le_mul habs_ab hab_sum (add_nonneg ha0 hb0) (by linarith)
      _ = 4 * M * d + 4 * d ^ 2 := by ring
  unfold orbitCost
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos), ← Finset.sum_sub_distrib]
  calc (Fintype.card H : ℝ)⁻¹ *
        |∑ σ : H, (symmWassersteinDist X ((σ : G) • X) ^ 2 -
          symmWassersteinDist Y ((σ : G) • Y) ^ 2)|
      ≤ (Fintype.card H : ℝ)⁻¹ *
          ∑ σ : H, |symmWassersteinDist X ((σ : G) • X) ^ 2 -
            symmWassersteinDist Y ((σ : G) • Y) ^ 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (Fintype.card H : ℝ)⁻¹ * ∑ _ : H, (4 * M * d + 4 * d ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ)
          (inv_nonneg.mpr hcard_pos.le)
    _ = 4 * M * d + 4 * d ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ hcard_pos.ne' _

end OrbitCost

/-! ### Sections 3.2 & 3.3: Gibbs Posterior Distribution and Metropolis-Hastings Sampling -/

section GibbsPosterior

/-- The unnormalized Gibbs weight `exp(-λ 𝒞(H, X))` at inverse temperature `λ`. -/
noncomputable def gibbsWeight {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (lam : ℝ) (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) : ℝ :=
  Real.exp (-lam * orbitCost H X)

theorem gibbsWeight_def {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (lam : ℝ) (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) :
    gibbsWeight lam H X = Real.exp (-lam * orbitCost H X) := by
  unfold gibbsWeight
  rfl

theorem gibbsWeight_pos {G E : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (lam : ℝ) (H : Subgroup G) [Fintype H] {N : ℕ} (X : Fin N → E) :
    0 < gibbsWeight lam H X :=
  Real.exp_pos _

/-- The normalized uniform-prior Gibbs posterior `P(H_i | X)` over a finite indexed family of
candidate symmetry subgroups `cand : ι → Subgroup G`. -/
noncomputable def gibbsPosterior {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    [Fintype ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ}
    (X : Fin N → E) (i : ι) : ℝ :=
  gibbsWeight lam (cand i) X / ∑ j : ι, gibbsWeight lam (cand j) X

theorem gibbsPosterior_def {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    [Fintype ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ}
    (X : Fin N → E) (i : ι) :
    gibbsPosterior cand lam X i =
      gibbsWeight lam (cand i) X / ∑ j : ι, gibbsWeight lam (cand j) X := by
  unfold gibbsPosterior
  rfl

private theorem sum_gibbsWeight_pos {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [Nonempty ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) :
    0 < ∑ j : ι, gibbsWeight lam (cand j) X :=
  Finset.sum_pos (fun j _ ↦ gibbsWeight_pos lam (cand j) X) Finset.univ_nonempty

/-- Every candidate symmetry hypothesis receives strictly positive Gibbs posterior probability. -/
theorem gibbsPosterior_pos {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    [Fintype ι] [Nonempty ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ)
    {N : ℕ} (X : Fin N → E) (i : ι) :
    0 < gibbsPosterior cand lam X i :=
  div_pos (gibbsWeight_pos lam (cand i) X) (sum_gibbsWeight_pos cand lam X)

/-- The Gibbs posterior probabilities over a nonempty finite candidate family sum to `1`. -/
theorem sum_gibbsPosterior_eq_one {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [Nonempty ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) :
    ∑ i : ι, gibbsPosterior cand lam X i = 1 := by
  unfold gibbsPosterior
  rw [← Finset.sum_div]
  exact div_self (sum_gibbsWeight_pos cand lam X).ne'

/-- For positive inverse temperature `λ > 0`, the Gibbs posterior strictly ranks hypotheses in
reverse order of their group-orbit cost: `P(H_j | X) < P(H_i | X) ↔ 𝒞(H_i, X) < 𝒞(H_j, X)`. -/
theorem gibbsPosterior_lt_iff {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    [Fintype ι] [Nonempty ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] {lam : ℝ}
    (hlam : 0 < lam) {N : ℕ} (X : Fin N → E) (i j : ι) :
    gibbsPosterior cand lam X j < gibbsPosterior cand lam X i ↔
      orbitCost (cand i) X < orbitCost (cand j) X := by
  unfold gibbsPosterior
  rw [div_lt_div_iff_of_pos_right (sum_gibbsWeight_pos cand lam X)]
  unfold gibbsWeight
  rw [Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

/-- Bayesian Occam's razor for the Gibbs posterior: when `cand i < cand j` and the average cost
on `cand i` is strictly below the average cost on `cand j \ cand i`, the simpler hypothesis `cand i`
has strictly higher posterior probability than `cand j`. -/
theorem occams_razor_posterior {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    [Fintype ι] [Nonempty ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] {lam : ℝ}
    (hlam : 0 < lam) {N : ℕ} (X : Fin N → E) {i j : ι} [DecidablePred (· ∈ cand i)]
    (hSub : cand i < cand j)
    (hAvg : (∑ σ : cand i, symmWassersteinDist X ((σ : G) • X) ^ 2) /
        (Fintype.card (cand i) : ℝ) <
      (∑ σ ∈ (Finset.univ : Finset (cand j)).filter (fun σ : cand j ↦ (σ : G) ∉ cand i),
        symmWassersteinDist X ((σ : G) • X) ^ 2) /
        ((Fintype.card (cand j) : ℝ) - (Fintype.card (cand i) : ℝ))) :
    gibbsPosterior cand lam X j < gibbsPosterior cand lam X i :=
  (gibbsPosterior_lt_iff cand hlam X i j).mpr ((occams_razor hSub X).mpr hAvg)

/-- The Metropolis-Hastings acceptance probability `α(H_j | H_i) = min(1, w(H_j) / w(H_i))`
under a uniform prior on candidate subgroups (`\eqref{eq:acceptance}`). -/
noncomputable def mhAcceptanceProb {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ)
    {N : ℕ} (X : Fin N → E) (i j : ι) : ℝ :=
  min 1 (gibbsWeight lam (cand j) X / gibbsWeight lam (cand i) X)

theorem mhAcceptanceProb_eq_min_exp {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ)
    {N : ℕ} (X : Fin N → E) (i j : ι) :
    mhAcceptanceProb cand lam X i j =
      min 1 (Real.exp (-lam * (orbitCost (cand j) X - orbitCost (cand i) X))) := by
  unfold mhAcceptanceProb gibbsWeight
  rw [← Real.exp_sub]
  congr 2
  ring

theorem mhAcceptanceProb_pos {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E)
    (i j : ι) :
    0 < mhAcceptanceProb cand lam X i j :=
  lt_min zero_lt_one (div_pos (gibbsWeight_pos lam (cand j) X) (gibbsWeight_pos lam (cand i) X))

theorem mhAcceptanceProb_le_one {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E)
    (i j : ι) :
    mhAcceptanceProb cand lam X i j ≤ 1 :=
  min_le_left 1 _

/-- **Detailed balance**: for any symmetric proposal kernel `q i j = q j i`, the Metropolis-Hastings
transition kernel with acceptance ratio `mhAcceptanceProb` is reversible with respect to the
Gibbs posterior `gibbsPosterior`. -/
theorem mh_detailed_balance {G E ι : Type*} [Group G] [MulAction G E] [PseudoMetricSpace E]
    [Fintype ι] (cand : ι → Subgroup G) [∀ i, Fintype (cand i)] (lam : ℝ)
    {N : ℕ} (X : Fin N → E) {q : ι → ι → ℝ} (hq : ∀ i j, q i j = q j i) (i j : ι) :
    gibbsPosterior cand lam X i * q i j * mhAcceptanceProb cand lam X i j =
      gibbsPosterior cand lam X j * q j i * mhAcceptanceProb cand lam X j i := by
  let Z := ∑ k : ι, gibbsWeight lam (cand k) X
  let wi := gibbsWeight lam (cand i) X
  let wj := gibbsWeight lam (cand j) X
  have hwi : 0 < wi := gibbsWeight_pos lam (cand i) X
  have hwj : 0 < wj := gibbsWeight_pos lam (cand j) X
  have hL : gibbsPosterior cand lam X i * q i j * mhAcceptanceProb cand lam X i j =
      (q i j / Z) * min wi wj := by
    unfold gibbsPosterior mhAcceptanceProb
    change (wi / Z) * q i j * min 1 (wj / wi) = (q i j / Z) * min wi wj
    have hmin : wi * min 1 (wj / wi) = min wi wj := by
      rw [mul_min_of_nonneg _ _ hwi.le, mul_one, mul_div_cancel₀ _ hwi.ne']
    calc (wi / Z) * q i j * min 1 (wj / wi)
        = (q i j / Z) * (wi * min 1 (wj / wi)) := by ring
      _ = (q i j / Z) * min wi wj := by rw [hmin]
  have hR : gibbsPosterior cand lam X j * q j i * mhAcceptanceProb cand lam X j i =
      (q j i / Z) * min wj wi := by
    unfold gibbsPosterior mhAcceptanceProb
    change (wj / Z) * q j i * min 1 (wi / wj) = (q j i / Z) * min wj wi
    have hmin : wj * min 1 (wi / wj) = min wj wi := by
      rw [mul_min_of_nonneg _ _ hwj.le, mul_one, mul_div_cancel₀ _ hwj.ne']
    calc (wj / Z) * q j i * min 1 (wi / wj)
        = (q j i / Z) * (wj * min 1 (wi / wj)) := by ring
      _ = (q j i / Z) * min wj wi := by rw [hmin]
  rw [hL, hR, hq i j, min_comm]

/-- The Metropolis-Hastings Markov chain transition matrix on candidate symmetry subgroups,
instantiated via `Matrix.metropolisHastings` with proposal matrix `q` and target distribution
`gibbsPosterior`. -/
noncomputable def mhTransitionMatrix {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E)
    (q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.metropolisHastings q (gibbsPosterior cand lam X)

theorem mhTransitionMatrix_def {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E)
    (q : Matrix ι ι ℝ) :
    mhTransitionMatrix cand lam X q =
      Matrix.metropolisHastings q (gibbsPosterior cand lam X) := by
  unfold mhTransitionMatrix
  rfl

/-- For a symmetric nonnegative proposal matrix `q`, every off-diagonal transition probability of
`mhTransitionMatrix` equals `q i j * mhAcceptanceProb cand lam X i j`. -/
theorem mhTransitionMatrix_apply_of_ne {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) {q : Matrix ι ι ℝ}
    (hq_symm : q.IsSymm) (hq_nonneg : ∀ i j, 0 ≤ q i j) {i j : ι} (hij : i ≠ j) :
    mhTransitionMatrix cand lam X q i j = q i j * mhAcceptanceProb cand lam X i j := by
  have hZ : (∑ k : ι, gibbsWeight lam (cand k) X) ≠ 0 :=
    (sum_gibbsWeight_pos cand lam X).ne'
  have hratio : gibbsPosterior cand lam X j / gibbsPosterior cand lam X i =
      gibbsWeight lam (cand j) X / gibbsWeight lam (cand i) X := by
    rw [gibbsPosterior_def, gibbsPosterior_def, div_div_div_cancel_right₀ hZ]
  rw [mhTransitionMatrix_def, Matrix.metropolisHastings_apply_of_ne q _ hij,
    hq_symm.apply i j, hratio]
  unfold mhAcceptanceProb
  rw [mul_min_of_nonneg _ _ (hq_nonneg i j), mul_one, mul_comm (q i j)]

/-- Whenever the proposal matrix `q` is row-stochastic, the Metropolis-Hastings transition matrix
`mhTransitionMatrix` is row-stochastic. -/
theorem mhTransitionMatrix_mem_rowStochastic {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) {q : Matrix ι ι ℝ}
    (hq : q ∈ Matrix.rowStochastic ℝ ι) :
    mhTransitionMatrix cand lam X q ∈ Matrix.rowStochastic ℝ ι := by
  rw [mhTransitionMatrix_def]
  exact Matrix.metropolisHastings_mem_rowStochastic hq (gibbsPosterior_pos cand lam X)

/-- The Metropolis-Hastings transition matrix `mhTransitionMatrix` satisfies detailed balance with
respect to the Gibbs posterior `gibbsPosterior`. -/
theorem mhTransitionMatrix_detailed_balance {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) (q : Matrix ι ι ℝ)
    (i j : ι) :
    gibbsPosterior cand lam X i * mhTransitionMatrix cand lam X q i j =
      gibbsPosterior cand lam X j * mhTransitionMatrix cand lam X q j i := by
  rw [mhTransitionMatrix_def]
  exact Matrix.mul_metropolisHastings_comm q (gibbsPosterior_pos cand lam X) i j

/-- The Gibbs posterior `gibbsPosterior` is a stationary distribution of the Metropolis-Hastings
transition matrix `mhTransitionMatrix`. -/
theorem mhTransitionMatrix_stationary {G E ι : Type*} [Group G] [MulAction G E]
    [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι] (cand : ι → Subgroup G)
    [∀ i, Fintype (cand i)] (lam : ℝ) {N : ℕ} (X : Fin N → E) (q : Matrix ι ι ℝ) :
    gibbsPosterior cand lam X ᵥ* mhTransitionMatrix cand lam X q =
      gibbsPosterior cand lam X := by
  rw [mhTransitionMatrix_def]
  exact Matrix.vecMul_metropolisHastings_self q (gibbsPosterior_pos cand lam X)

end GibbsPosterior

end Papers.arxiv_2510_16509
