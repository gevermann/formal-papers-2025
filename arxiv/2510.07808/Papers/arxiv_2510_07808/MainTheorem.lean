module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2510_07808.ClassicalLowerBoundTools
public import Papers.arxiv_2510_07808.Defs
public import Papers.arxiv_2510_07808.GraphElimination
public import Papers.arxiv_2510_07808.HostToHardReduction
public import Papers.arxiv_2510_07808.ProbabilityTools
public import Papers.arxiv_2510_07808.QuantumHostCircuit
public import Papers.arxiv_2510_07808.QuantumUpperBound
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Product Theorem and Main Quantum Sampling Advantage Theorems

This module formalizes Section 5.4 (`thm:direct_product`) and the main separation theorems
(`thm:main_quantitative`, `thm:main`) of `arXiv:2510.07808` unconditionally under standard Lean
axioms, together with concrete intended-domain non-vacuity witnesses.

## Main results

* `thm_direct_product`, `thm_direct_product_flat` (`thm:direct_product`): direct product theorem
  for sampling in `NC⁰`, boosting constant `δ` hardness to `1 - 4 exp(-(δ² / (16 d ℓ))^{4 d ℓ} k)`.
* `thm_main_quantitative` (`thm:main_quantitative`): for every integer `d ≥ 1`, there exists
  `c_d ≥ 1` and a family of depth-`7`, 2D-grid-local, `FH_2` quantum circuits `{C_n}` over
  `{H, CS, CNOT, Tof}` on `|0^{2n}⟩` whose first-`n`-qubit marginal distribution `𝒟_n` has total
  variation distance at least `1 - exp(-n / c_d)` from every `d`-local distribution for all
  `n ≥ c_d`.
* `thm_main` (`thm:main`): circuit-family corollary against any `NC0Family` of depth at most `D`.
* `combTree_two_nonvacuity`, `nc0Family_nonvacuity`: unconditional non-degenerate intended-domain
  witnesses for the quantum comb-tree circuits and `NC0Family` definitions.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 5.4: Direct Product Theorem (`thm:direct_product`) -/

/-- Restricting a `d`-local function to a single block yields a `d`-local distribution. -/
private theorem isLocalDist_restrict_block {d ℓ k m : ℕ}
    (g : (Fin m → Bool) → (Fin k × Fin ℓ) → Bool) (hg : IsLocal d g)
    (p : Fin m → PMF Bool) (S : Finset (Fin m)) (ρ : S → Bool) (c : Fin k) :
    IsLocalDist d
      (((pi fun j : {j : Fin m // j ∉ S} ↦ p j.1).map (restrictFun g S ρ)).map
        fun y (j : Fin ℓ) ↦ y (c, j)) := by
  classical
  let e : {j : Fin m // j ∉ S} ≃ Fin (Fintype.card {j : Fin m // j ∉ S}) :=
    Fintype.equivFin {j : Fin m // j ∉ S}
  let p' : Fin (Fintype.card {j : Fin m // j ∉ S}) → PMF Bool := fun i ↦ p (e.symm i).1
  let f' : (Fin (Fintype.card {j : Fin m // j ∉ S}) → Bool) → Fin ℓ → Bool :=
    fun z j ↦ restrictFun g S ρ (z ∘ e) (c, j)
  have hf'_local : IsLocal d f' := by
    rw [isLocal_iff]
    intro j
    let T := depInputs (restrictFun g S ρ) (c, j)
    have hT_le : T.card ≤ d := by
      have hsub := depInputs_restrictFun_subset g S ρ (c, j)
      have h1 : T.card = (T.image Subtype.val).card :=
        (Finset.card_image_of_injective T Subtype.val_injective).symm
      rw [h1]
      exact ((Finset.card_le_card hsub).trans (Finset.card_le_card Finset.sdiff_subset)).trans
        (isLocal_iff_card_depInputs.mp hg (c, j))
    refine ⟨T.image e, (Finset.card_image_le).trans hT_le,
      dependsOnCoord_iff.mpr fun z₁ z₂ hagree ↦ ?_⟩
    exact dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun g S ρ) (c, j))
      (z₁ ∘ e) (z₂ ∘ e) fun u hu ↦ hagree (e u) (Finset.mem_image_of_mem e hu)
  rw [isLocalDist_iff]
  refine ⟨Fintype.card {j : Fin m // j ∉ S}, f', p', hf'_local, ?_⟩
  rw [PMF.map_comp]
  have hpi : (pi p').map (fun z ↦ z ∘ e) = pi fun j : {j : Fin m // j ∉ S} ↦ p j.1 := by
    let eF : (Fin (Fintype.card {j : Fin m // j ∉ S}) → Bool) ≃
        ({j : Fin m // j ∉ S} → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
    change (pi p').map eF = _
    ext z
    rw [map_equiv_apply, pi_apply, pi_apply]
    exact Fintype.prod_equiv e.symm _ _ fun i ↦ by simp [p', eF]
  rw [← hpi, PMF.map_comp]; rfl

/-- **Theorem 2.7 / Section 5.4 (`thm:direct_product`)**: Direct Product Theorem for sampling in
`NC⁰`. If every `d`-local distribution on `Fin ℓ → Bool` is `δ`-far from `𝒟`, then every
`d`-local distribution on `k` copies of `Fin ℓ → Bool` is at distance at least
`1 - 4 exp(-(δ² / (16 d ℓ))^{4 d ℓ} * k)` from `𝒟^k`. -/
theorem thm_direct_product {d ℓ k : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (𝒟 : PMF (Fin ℓ → Bool)) {δ : ℝ} (hδ : 0 < δ)
    (hhard : ∀ {μ : PMF (Fin ℓ → Bool)}, IsLocalDist d μ → δ ≤ dist μ 𝒟)
    {ν : PMF (Fin k → Fin ℓ → Bool)}
    (hν : IsLocalDist d (ν.map (fun f (p : Fin k × Fin ℓ) ↦ f p.1 p.2))) :
    1 - 4 * Real.exp (-((δ ^ 2 / (16 * (d : ℝ) * (ℓ : ℝ))) ^ (4 * d * ℓ)) * (k : ℝ)) ≤
      dist ν (pi fun _ : Fin k ↦ 𝒟) := by
  classical
  -- First observe `δ ≤ 1` using the constant `false` distribution (`0`-local ≤ `d`-local).
  have hδ_le_one : δ ≤ 1 := by
    let μ0 : PMF (Fin ℓ → Bool) :=
      (pi fun _ : Fin 0 ↦ uniformOfFintype Bool).map (fun _ _ ↦ false)
    have hμ0 : IsLocalDist d μ0 := by
      rw [isLocalDist_iff]
      refine ⟨0, fun _ _ ↦ false, fun _ ↦ uniformOfFintype Bool, ?_, rfl⟩
      rw [isLocal_iff]; intro j; exact ⟨∅, Nat.zero_le d, dependsOnCoord_iff.mpr fun _ _ _ ↦ rfl⟩
    exact (hhard hμ0).trans (dist_le_one μ0 𝒟)
  obtain ⟨m, g, p, hg, hν_eq⟩ := isLocalDist_iff.mp hν
  -- Build the bipartite block-dependency graph `G` with left side `Fin k` and right side `Fin m`.
  let G : BipartiteDepGraph (Fin k) (Fin m) :=
    ⟨fun c ↦ Finset.univ.biUnion fun j : Fin ℓ ↦ depInputs g (c, j)⟩
  have hG_bdd : G.IsLeftBounded (d * ℓ) := by
    rw [BipartiteDepGraph.isLeftBounded_iff]
    intro c
    calc (G.adj c).card
        ≤ ∑ j : Fin ℓ, (depInputs g (c, j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin ℓ, d := Finset.sum_le_sum fun j _ ↦ isLocal_iff_card_depInputs.mp hg (c, j)
      _ = d * ℓ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  let β : ℝ := 4 / δ ^ 2
  let lam : ℝ := (4 * ((d * ℓ : ℕ) : ℝ) * β) ^ (2 * (d * ℓ) + 1)
  have hβ_ge4 : (4 : ℝ) ≤ β := by
    dsimp only [β]
    rw [le_div_iff₀ (by positivity)]
    have : δ ^ 2 ≤ 1 := by nlinarith
    linarith
  have hβ_ge1 : (1 : ℝ) ≤ β := by linarith
  have hdℓ_pos : 1 ≤ d * ℓ := Nat.mul_pos hd hℓ
  have hdℓ_real : (1 : ℝ) ≤ ((d * ℓ : ℕ) : ℝ) := Nat.one_le_cast.mpr hdℓ_pos
  have hlam_cond :
      2 * ((d * ℓ : ℕ) : ℝ) * (2 * ((d * ℓ : ℕ) : ℝ) * β + 1) ^ (2 * (d * ℓ)) ≤ lam := by
    have h1 : 2 * ((d * ℓ : ℕ) : ℝ) ≤ 4 * ((d * ℓ : ℕ) : ℝ) * β := by nlinarith
    have h2 : 2 * ((d * ℓ : ℕ) : ℝ) * β + 1 ≤ 4 * ((d * ℓ : ℕ) : ℝ) * β := by nlinarith
    calc 2 * ((d * ℓ : ℕ) : ℝ) * (2 * ((d * ℓ : ℕ) : ℝ) * β + 1) ^ (2 * (d * ℓ))
        ≤ (4 * ((d * ℓ : ℕ) : ℝ) * β) * (4 * ((d * ℓ : ℕ) : ℝ) * β) ^ (2 * (d * ℓ)) :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
      _ = lam := by dsimp only [lam]; rw [pow_succ']
  obtain ⟨S, I, hI_nc, hS_le, hI_ge⟩ :=
    exists_nonConnected_vertices G hdℓ_pos hG_bdd hβ_ge1 hlam_cond
  rw [Fintype.card_fin] at hI_ge
  -- Uncurry equivalence `((Fin k → Fin ℓ → Bool) ≃ ((Fin k × Fin ℓ) → Bool))`.
  let eCur : (Fin k → Fin ℓ → Bool) ≃ ((Fin k × Fin ℓ) → Bool) :=
    { toFun := fun f p ↦ f p.1 p.2
      invFun := fun h c j ↦ h (c, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdist_eq : dist ν (pi fun _ : Fin k ↦ 𝒟) =
      dist ((pi p).map g) ((pi fun _ : Fin k ↦ 𝒟).map eCur) := by
    rw [← hν_eq]
    have h1 : dist (ν.map eCur) ((pi fun _ : Fin k ↦ 𝒟).map eCur) ≤
        dist ν (pi fun _ : Fin k ↦ 𝒟) := dist_map_le _ _ _
    have h2 : dist ν (pi fun _ : Fin k ↦ 𝒟) ≤
        dist (ν.map eCur) ((pi fun _ : Fin k ↦ 𝒟).map eCur) := by
      have hl : (ν.map eCur).map eCur.symm = ν := by
        rw [PMF.map_comp, show eCur.symm ∘ eCur = id from funext eCur.left_inv, PMF.map_id]
      have hr : ((pi fun _ : Fin k ↦ 𝒟).map eCur).map eCur.symm = pi fun _ : Fin k ↦ 𝒟 := by
        rw [PMF.map_comp, show eCur.symm ∘ eCur = id from funext eCur.left_inv, PMF.map_id]
      calc dist ν (pi fun _ : Fin k ↦ 𝒟)
          = dist ((ν.map eCur).map eCur.symm)
              (((pi fun _ : Fin k ↦ 𝒟).map eCur).map eCur.symm) := by rw [hl, hr]
        _ ≤ dist (ν.map eCur) ((pi fun _ : Fin k ↦ 𝒟).map eCur) := dist_map_le _ _ _
    exact le_antisymm h2 h1
  rw [hdist_eq, pi_map_eq_bind_restrictFun p g S]
  let pS : {j : Fin m // j ∈ S} → PMF Bool := fun j ↦ p j.1
  let pRest : {j : Fin m // j ∉ S} → PMF Bool := fun j ↦ p j.1
  let μρ : ({j : Fin m // j ∈ S} → Bool) → PMF ((Fin k × Fin ℓ) → Bool) := fun ρ ↦
    (pi pRest).map (restrictFun g S ρ)
  let Q : PMF ((Fin k × Fin ℓ) → Bool) := (pi fun _ : Fin k ↦ 𝒟).map eCur
  let η₁ : ℝ := 2 * Real.exp (-(δ ^ 2 * (I.card : ℝ) / 2))
  -- For every fixing `ρ : S → Bool`, `μρ ρ` has `|I|` independent `δ`-far blocks.
  have hrho (ρ : {j : Fin m // j ∈ S} → Bool) : 1 - η₁ ≤ dist (μρ ρ) Q := by
    let A : I → Finset {j : Fin m // j ∉ S} := fun c ↦
      Finset.univ.filter fun j ↦ j.1 ∈ (G.deleteRight S).adj c.1
    have hA_disj : ∀ c₁ c₂ : I, c₁ ≠ c₂ → Disjoint (A c₁) (A c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hI_nc c₁.1 c₁.2 c₂.1 c₂.2 (fun h ↦ hne (Subtype.ext h))
        (BipartiteDepGraph.leftConnected_iff.mpr
          ⟨j.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩⟩)
    have hdep : ∀ (c : I) (z₁ z₂ : {j : Fin m // j ∉ S} → Bool),
        (∀ j ∈ A c, z₁ j = z₂ j) →
        (fun j : Fin ℓ ↦ restrictFun g S ρ z₁ (c.1, j)) =
        (fun j : Fin ℓ ↦ restrictFun g S ρ z₂ (c.1, j)) := by
      intro c z₁ z₂ hagree
      funext j
      refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun g S ρ) (c.1, j))
        z₁ z₂ fun u hu ↦ ?_
      refine hagree u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hmem := depInputs_restrictFun_subset g S ρ (c.1, j) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      rw [Finset.mem_sdiff] at hmem
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff]
      exact ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem.1⟩, hmem.2⟩
    have hP_prod : ((μρ ρ).map eCur.symm).map (fun x (c : I) ↦ x c.1) =
        pi (fun c : I ↦ (μρ ρ).map fun y (j : Fin ℓ) ↦ y (c.1, j)) := by
      dsimp only [μρ]
      rw [PMF.map_comp, PMF.map_comp]
      have hblock := pi_map_disjoint_blocks pRest A hA_disj
        (fun c z (j : Fin ℓ) ↦ restrictFun g S ρ z (c.1, j)) hdep
      have hfn : ((fun x (c : I) ↦ x c.1) ∘ eCur.symm) ∘ restrictFun g S ρ =
          fun z (c : I) (j : Fin ℓ) ↦ restrictFun g S ρ z (c.1, j) := rfl
      rw [hfn, hblock]
      refine congrArg pi (funext fun c ↦ ?_)
      change (pi pRest).map (fun z (j : Fin ℓ) ↦ restrictFun g S ρ z (c.1, j)) =
        ((pi pRest).map (restrictFun g S ρ)).map fun y (j : Fin ℓ) ↦ y (c.1, j)
      rw [PMF.map_comp]; rfl
    have hQ_prod : (Q.map eCur.symm).map (fun x (c : I) ↦ x c.1) = pi (fun _ : I ↦ 𝒟) := by
      dsimp only [Q]
      rw [PMF.map_comp, PMF.map_comp]
      have hfn : ((fun x (c : I) ↦ x c.1) ∘ eCur.symm) ∘ eCur = fun x (c : I) ↦ x c.1 := rfl
      rw [hfn]
      exact pi_map_comp_injective (fun _ : Fin k ↦ 𝒟) Subtype.val_injective
    have htv := tvDist_product_lower_bound ((μρ ρ).map eCur.symm) (Q.map eCur.symm) I
      (fun c ↦ (μρ ρ).map fun y (j : Fin ℓ) ↦ y (c.1, j)) (fun _ ↦ 𝒟)
      hP_prod hQ_prod hδ.le
      (fun c ↦ hhard (isLocalDist_restrict_block g hg p S ρ c.1))
    exact htv.trans (dist_map_le (μρ ρ) Q eCur.symm)
  -- Combine across `ρ` via `tvDist_mixture_of_tv_or_expect` (pure TV case, `η₂ = 2`).
  have hmix := tvDist_mixture_of_tv_or_expect μρ (pi pS) Q (fun _ ↦ (0 : ℝ))
    (a := -1) (b := 1) (by norm_num) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (by positivity) (η₂ := 2) (by norm_num) (fun ρ ↦ Or.inl (hrho ρ))
  have hcard_S : (Fintype.card ({j : Fin m // j ∈ S} → Bool) : ℝ) = (2 : ℝ) ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; push_cast; rfl
  rw [hcard_S, show (2 : ℝ) / ((1 : ℝ) - (-1 : ℝ)) = 1 by norm_num] at hmix
  -- Bound `((2 ^ |S| + 1) * η₁) ≤ 4 exp (-(δ² / (16 d ℓ))^{4 d ℓ} * k)`.
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2S_le : (2 : ℝ) ^ S.card + 1 ≤ 2 * Real.exp (S.card : ℝ) := by
    have h1 : (2 : ℝ) ^ S.card ≤ Real.exp (S.card : ℝ) := by
      calc (2 : ℝ) ^ S.card ≤ (Real.exp 1) ^ S.card := pow_le_pow_left₀ (by norm_num) h2_le_e _
        _ = Real.exp (S.card : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hge1 : (1 : ℝ) ≤ Real.exp (S.card : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    linarith
  have hS_bound : (S.card : ℝ) ≤ δ ^ 2 * (I.card : ℝ) / 4 := by
    have hrew : (I.card : ℝ) / β = δ ^ 2 * (I.card : ℝ) / 4 := by
      dsimp only [β]; field_simp
    rwa [← hrew]
  have hexp_comb : ((2 : ℝ) ^ S.card + 1) * η₁ ≤
      4 * Real.exp (-(δ ^ 2 * (I.card : ℝ) / 4)) := by
    dsimp only [η₁]
    calc ((2 : ℝ) ^ S.card + 1) * (2 * Real.exp (-(δ ^ 2 * (I.card : ℝ) / 2)))
        ≤ (2 * Real.exp (S.card : ℝ)) * (2 * Real.exp (-(δ ^ 2 * (I.card : ℝ) / 2))) := by gcongr
      _ = 4 * Real.exp ((S.card : ℝ) + -(δ ^ 2 * (I.card : ℝ) / 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ 4 * Real.exp (-(δ ^ 2 * (I.card : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith
  have hexp_final : (δ ^ 2 / (16 * (d : ℝ) * (ℓ : ℝ))) ^ (4 * d * ℓ) * (k : ℝ) ≤
      δ ^ 2 * (I.card : ℝ) / 4 := by
    set u : ℝ := δ ^ 2 / (16 * (d : ℝ) * (ℓ : ℝ))
    have hu_pos : 0 < u := by positivity
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_one (by positivity)]
      have : δ ^ 2 ≤ 1 := by nlinarith
      have : (1 : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := by exact_mod_cast hdℓ_pos
      nlinarith
    have hlam_inv : lam⁻¹ = u ^ (2 * (d * ℓ) + 1) := by
      dsimp only [lam, β, u]
      rw [← inv_pow]
      congr 1
      push_cast
      field_simp
      ring
    have hu_le_q : u ≤ δ ^ 2 / 4 := by
      dsimp only [u]
      have : (1 : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := by exact_mod_cast hdℓ_pos
      have : 4 ≤ 16 * (d : ℝ) * (ℓ : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) this
    have hpow_le : u ^ (4 * d * ℓ) ≤ u ^ (2 * (d * ℓ) + 2) :=
      pow_le_pow_of_le_one hu_pos.le hu_le1 (by rw [Nat.mul_assoc]; omega)
    have hI_mul : (k : ℝ) * u ^ (2 * (d * ℓ) + 1) ≤ (I.card : ℝ) := by
      have : (k : ℝ) / lam = (k : ℝ) * u ^ (2 * (d * ℓ) + 1) := by
        rw [div_eq_mul_inv, hlam_inv]
      linarith
    calc u ^ (4 * d * ℓ) * (k : ℝ)
        ≤ u ^ (2 * (d * ℓ) + 2) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg k)
      _ = u * ((k : ℝ) * u ^ (2 * (d * ℓ) + 1)) := by rw [pow_succ']; ring
      _ ≤ (δ ^ 2 / 4) * (I.card : ℝ) :=
          mul_le_mul hu_le_q hI_mul (by positivity) (by positivity)
      _ = δ ^ 2 * (I.card : ℝ) / 4 := by ring
  have h4exp : 4 * Real.exp (-(δ ^ 2 * (I.card : ℝ) / 4)) ≤
      4 * Real.exp (-((δ ^ 2 / (16 * (d : ℝ) * (ℓ : ℝ))) ^ (4 * d * ℓ)) * (k : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  linarith

/-- Flat-bitstring corollary of `thm_direct_product` on `Fin (k * ℓ) → Bool`. -/
theorem thm_direct_product_flat {d ℓ k : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (𝒟 : PMF (Fin ℓ → Bool)) {δ : ℝ} (hδ : 0 < δ)
    (hhard : ∀ {μ : PMF (Fin ℓ → Bool)}, IsLocalDist d μ → δ ≤ dist μ 𝒟)
    {ν : PMF (Fin (k * ℓ) → Bool)} (hν : IsLocalDist d ν) :
    let pack (copies : Fin k → Fin ℓ → Bool) : Fin (k * ℓ) → Bool := fun i ↦
      copies ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr i.2⟩ ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩
    1 - 4 * Real.exp (-((δ ^ 2 / (16 * (d : ℝ) * (ℓ : ℝ))) ^ (4 * d * ℓ)) * (k : ℝ)) ≤
      dist ν ((pi fun _ : Fin k ↦ 𝒟).map pack) := by
  classical
  intro pack
  let unpack (s : Fin (k * ℓ) → Bool) (c : Fin k) (j : Fin ℓ) : Bool :=
    s ⟨c.1 * ℓ + j.1, by
      have hc : c.1 + 1 ≤ k := c.2
      have hmul : (c.1 + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hmul; have := j.2; omega⟩
  have hpack_inv : ∀ copies, unpack (pack copies) = copies := by
    intro copies; funext c j
    dsimp only [unpack, pack]
    have hdiv : (c.1 * ℓ + j.1) / ℓ = c.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (c.1 * ℓ + j.1) % ℓ = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  have hν_loc : IsLocalDist d
      ((ν.map unpack).map (fun f (p : Fin k × Fin ℓ) ↦ f p.1 p.2)) := by
    obtain ⟨m, f, p, hf, rfl⟩ := isLocalDist_iff.mp hν
    rw [PMF.map_comp, PMF.map_comp, isLocalDist_iff]
    refine ⟨m, (fun f (q : Fin k × Fin ℓ) ↦ f q.1 q.2) ∘ unpack ∘ f, p, ?_, rfl⟩
    rw [isLocal_iff] at hf ⊢
    intro ⟨c, j⟩
    obtain ⟨S, hS, hdep⟩ := hf ⟨c.1 * ℓ + j.1, by
      have hc : c.1 + 1 ≤ k := c.2
      have hmul : (c.1 + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hmul; have := j.2; omega⟩
    exact ⟨S, hS, dependsOnCoord_iff.mpr fun x y h ↦ dependsOnCoord_iff.mp hdep x y h⟩
  have hdp := thm_direct_product hd hℓ hk 𝒟 hδ hhard hν_loc
  have hmap_pack : ((pi fun _ : Fin k ↦ 𝒟).map pack).map unpack = pi fun _ : Fin k ↦ 𝒟 := by
    rw [PMF.map_comp, show unpack ∘ pack = id from funext hpack_inv, PMF.map_id]
  rw [← hmap_pack] at hdp
  exact hdp.trans (dist_map_le ν ((pi fun _ : Fin k ↦ 𝒟).map pack) unpack)

/-! ### Main Theorems (`thm:main_quantitative` and `thm:main`) -/

/-- Helper: transport a `LayeredQuantumCircuit n₁` along an equality `n₁ = n₂`. -/
private def castCircuit {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : LayeredQuantumCircuit n₁) :
    LayeredQuantumCircuit n₂ :=
  h ▸ C

/-- Transport all 5 circuit properties and exact first-`n` marginal across `n₁ = n₂`. -/
private theorem castCircuit_spec {n₁ n₂ k ℓ : ℕ} (h : n₁ = n₂)
    (C : LayeredQuantumCircuit (2 * n₁)) (hℓ : 1 ≤ ℓ) (𝒟₀ : PMF (Fin ℓ → Bool))
    (hspec : C.depth = 7 ∧ C.IsOver paperGateSet ∧ C.ArityAtMost 3 ∧
      C.IsFourierHierarchy2 ∧ C.IsGridLocal2D ∧
      (C.sampleZero.map fun s (i : Fin n₁) ↦ s ⟨i.1, by have := i.2; omega⟩) =
        (pi fun _ : Fin k ↦ 𝒟₀).map fun copies (i : Fin n₁) ↦
          if hlt : i.1 < k * ℓ then
            copies ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr hlt⟩ ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩
          else false) :
    let C' := castCircuit (congrArg (2 * ·) h) C
    C'.depth = 7 ∧ C'.IsOver paperGateSet ∧ C'.ArityAtMost 3 ∧
    C'.IsFourierHierarchy2 ∧ C'.IsGridLocal2D ∧
    (C'.sampleZero.map fun s (i : Fin n₂) ↦ s ⟨i.1, by have := i.2; omega⟩) =
      (pi fun _ : Fin k ↦ 𝒟₀).map fun copies (i : Fin n₂) ↦
        if hlt : i.1 < k * ℓ then
          copies ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr hlt⟩ ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩
        else false := by
  subst h
  exact hspec

/-- **Theorem 2.1 (`thm:main_quantitative`)**: for every integer `d ≥ 1`, there exists `c_d ≥ 1`
and a uniform family of depth-`7`, 2D-grid-local, `FH_2` quantum circuits `{C_n}` over
`{H, CS, CNOT, Tof}` on `|0^{2n}⟩` such that for all `n ≥ c_d`, the marginal distribution `𝒟_n`
on the first `n` qubits has total variation distance at least `1 - exp(-n / c_d)` from every
`d`-local distribution. -/
theorem thm_main_quantitative {d : ℕ} (hd : 1 ≤ d) :
    ∃ (c_d : ℕ), 1 ≤ c_d ∧
      ∃ (C : ∀ n : ℕ, LayeredQuantumCircuit (2 * n)),
        ∀ n : ℕ, c_d ≤ n →
          let firstN (s : Fin (2 * n) → Bool) : Fin n → Bool :=
            fun i ↦ s ⟨i.1, by have := i.2; omega⟩
          let 𝒟 : PMF (Fin n → Bool) := (C n).sampleZero.map firstN
          (C n).depth = 7 ∧
          (C n).IsOver paperGateSet ∧
          (C n).ArityAtMost 3 ∧
          (C n).IsFourierHierarchy2 ∧
          (C n).IsGridLocal2D ∧
          (∀ {μ : PMF (Fin n → Bool)}, IsLocalDist d μ →
            1 - Real.exp (-(n : ℝ) / (c_d : ℝ)) ≤ dist μ 𝒟) := by
  classical
  let B : ℕ := tow (30 * (d + 5))
  let L : ℕ := max 2 (4 * B)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL1 : 1 ≤ L := by omega
  have : Nonempty (CombVert L) := ⟨combRoot L hL1⟩
  let hT := combTree_isTree L hL1
  set vCard : ℕ := Fintype.card (CombVert L)
  have hvCard_eq : vCard = L * (L + 2) := card_combVert L
  have hvCard_ge1 : 1 ≤ vCard := Fintype.card_pos
  set ℓ : ℕ := 3 * vCard - 1
  have hℓ_pos : 1 ≤ ℓ := by omega
  -- Verify `combTree L` meets the `cor_nc_iterated` thresholds.
  have hB_le_vCard : B ≤ vCard := by
    have h4B : 4 * B ≤ L := le_max_right _ _
    rw [hvCard_eq]
    nlinarith
  have hK_bound :
      (vCard + ∑ v : CombVert L, (combTree L).dist (combRoot L hL1) v : ℝ) ≤
        (vCard : ℝ) ^ 2 / (B : ℝ) := by
    have hmul := combTree_sum_dist_le_mul L hL1
    have h4B : 4 * B ≤ L := le_max_right _ _
    have hnat :
        B * (vCard + ∑ v : CombVert L, (combTree L).dist (combRoot L hL1) v) ≤ vCard ^ 2 := by
      have h1 : B * (1 + 3 * L) ≤ vCard := by
        rw [hvCard_eq]
        nlinarith
      calc B * (vCard + ∑ v : CombVert L, (combTree L).dist (combRoot L hL1) v)
          ≤ B * (vCard * (1 + 3 * L)) := Nat.mul_le_mul_left B hmul
        _ = vCard * (B * (1 + 3 * L)) := by ring
        _ ≤ vCard * vCard := Nat.mul_le_mul_left vCard h1
        _ = vCard ^ 2 := (sq _).symm
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast tow_pos (30 * (d + 5))
    rw [le_div_iff₀ hB_pos]
    have hreal : (B : ℝ) * (vCard + ∑ v : CombVert L, (combTree L).dist (combRoot L hL1) v : ℝ) ≤
        (vCard : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  let 𝒟₀ : PMF (Fin ℓ → Bool) :=
    (dHost (combTree L)).map (hostOutputEquiv (combTree L) hT).symm
  have hbase_hard : ∀ {μ : PMF (Fin ℓ → Bool)}, IsLocalDist d μ → (24 / 100 : ℝ) ≤ dist μ 𝒟₀ :=
    fun hμ ↦ cor_nc_iterated (combTree L) hT (combRoot L hL1) hd hB_le_vCard hK_bound hμ
  -- Choose `c_d` depending only on `d`.
  let α : ℝ := ((24 / 100 : ℝ) ^ 2 / (16 * (d : ℝ) * (ℓ : ℝ))) ^ (4 * d * ℓ)
  have hα_pos : 0 < α := by positivity
  let M : ℕ := max 2 (Nat.ceil (4 * (ℓ : ℝ) / α))
  let c_d : ℕ := max (2 * ℓ) (2 * M)
  have hc_pos : 1 ≤ c_d := by
    have : 2 ≤ M := le_max_left _ _
    have : 2 * M ≤ c_d := le_max_right _ _
    omega
  let hnr_fn (n : ℕ) : (n / ℓ) * ℓ + n % ℓ = n := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod n ℓ
  let C (n : ℕ) : LayeredQuantumCircuit (2 * n) :=
    castCircuit (congrArg (2 * ·) (hnr_fn n))
      (parallelPadCircuit L (n / ℓ) (n % ℓ) hL1)
  refine ⟨c_d, hc_pos, C, fun n hn ↦ ?_⟩
  set k : ℕ := n / ℓ
  set r : ℕ := n % ℓ
  have hnr : k * ℓ + r = n := hnr_fn n
  have hspec := parallelPadCircuit_spec L k r hL1
  -- Transport all 5 circuit properties and exact output distribution across `hnr : k * ℓ + r = n`.
  obtain ⟨hdepth, hisOver, harity, hfh2, hgrid, hmarg⟩ :=
    castCircuit_spec (hnr_fn n) (parallelPadCircuit L k r hL1) hℓ_pos 𝒟₀ hspec
  refine ⟨hdepth, hisOver, harity, hfh2, hgrid, fun {μ} hμ ↦ ?_⟩
  -- Project `Fin n → Bool` onto the first `k` blocks `Fin k → Fin ℓ → Bool`.
  let proj : (Fin n → Bool) → (Fin k → Fin ℓ → Bool) := fun s c j ↦
    s ⟨c.1 * ℓ + j.1, by
      have hc : c.1 + 1 ≤ k := c.2
      have hmul : (c.1 + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hmul; have := j.2; omega⟩
  have hk_pos : 1 ≤ k := by
    have h2l : 2 * ℓ ≤ n := le_trans (le_max_left _ _) hn
    exact Nat.div_pos (by omega) hℓ_pos
  have hproj_loc : IsLocalDist d ((μ.map proj).map (fun f (q : Fin k × Fin ℓ) ↦ f q.1 q.2)) := by
    obtain ⟨mIn, f, p, hf, rfl⟩ := isLocalDist_iff.mp hμ
    rw [PMF.map_comp, PMF.map_comp, isLocalDist_iff]
    refine ⟨mIn, (fun f (q : Fin k × Fin ℓ) ↦ f q.1 q.2) ∘ proj ∘ f, p, ?_, rfl⟩
    rw [isLocal_iff] at hf ⊢
    intro ⟨c, j⟩
    obtain ⟨S, hS, hdep⟩ := hf ⟨c.1 * ℓ + j.1, by
      have hc : c.1 + 1 ≤ k := c.2
      have hmul : (c.1 + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hmul; have := j.2; omega⟩
    exact ⟨S, hS, dependsOnCoord_iff.mpr fun x y h ↦ dependsOnCoord_iff.mp hdep x y h⟩
  have hdp := thm_direct_product hd hℓ_pos hk_pos 𝒟₀ (δ := 24 / 100) (by norm_num)
    hbase_hard hproj_loc
  have htarget_proj :
      (((C n).sampleZero.map fun s (i : Fin n) ↦ s ⟨i.1, by have := i.2; omega⟩).map proj) =
        pi fun _ : Fin k ↦ 𝒟₀ := by
    rw [hmarg, PMF.map_comp]
    have hid : (proj ∘ fun (copies : Fin k → Fin ℓ → Bool) (i : Fin n) ↦
        if h : i.1 < k * ℓ then
          copies ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h⟩ ⟨i.1 % ℓ, Nat.mod_lt _ hℓ_pos⟩
        else false) = id := by
      funext copies c j
      dsimp only [Function.comp_apply, id_eq, proj]
      have hlt : c.1 * ℓ + j.1 < k * ℓ := by
        have hc : c.1 + 1 ≤ k := c.2
        have hmul : (c.1 + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hc
        rw [Nat.add_mul, one_mul] at hmul; have := j.2; omega
      rw [dite_eq_left hlt]
      have hdiv : (c.1 * ℓ + j.1) / ℓ = c.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hℓ_pos, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (c.1 * ℓ + j.1) % ℓ = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      exact congrArg₂ copies (Fin.ext hdiv) (Fin.ext hmod)
    rw [hid, PMF.map_id]
  have hdist_ge : 1 - 4 * Real.exp (-α * (k : ℝ)) ≤
      dist μ ((C n).sampleZero.map fun s (i : Fin n) ↦ s ⟨i.1, by have := i.2; omega⟩) := by
    rw [← htarget_proj] at hdp
    exact hdp.trans (dist_map_le _ _ proj)
  -- Show `4 * exp (-α * k) ≤ exp (-n / c_d)` for `n ≥ c_d`.
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2l_le_n : 2 * ℓ ≤ n := le_trans (le_max_left _ _) hn
  have h2M_le_n : 2 * M ≤ n := le_trans (le_max_right _ _) hn
  have h2M_le_c : 2 * M ≤ c_d := le_max_right _ _
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hk_ge_half : (n : ℝ) / (2 * (ℓ : ℝ)) ≤ (k : ℝ) := by
    have hr_lt : r < ℓ := Nat.mod_lt n hℓ_pos
    have hnat : n ≤ 2 * (k * ℓ) := by omega
    have hreal : (n : ℝ) ≤ 2 * (ℓ : ℝ) * (k : ℝ) := by
      have : (n : ℝ) ≤ (2 * (k * ℓ) : ℕ) := by exact_mod_cast hnat
      push_cast at this; linarith
    rw [div_le_iff₀ (by positivity)]; linarith
  have hM_ge_ceil : 4 * (ℓ : ℝ) / α ≤ (M : ℝ) := by
    have h1 : Nat.ceil (4 * (ℓ : ℝ) / α) ≤ M := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hα_ge : (2 : ℝ) / (M : ℝ) ≤ α / (2 * (ℓ : ℝ)) := by
    rw [div_le_div_iff₀ hM_pos (by positivity)]
    have hmul := (div_le_iff₀ hα_pos).mp hM_ge_ceil
    linarith
  have hexp_arg : 2 + (n : ℝ) / (c_d : ℝ) ≤ α * (k : ℝ) := by
    have h1 : (2 : ℝ) / (M : ℝ) * (n : ℝ) ≤ α * (k : ℝ) := by
      calc (2 : ℝ) / (M : ℝ) * (n : ℝ)
          ≤ (α / (2 * (ℓ : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_right hα_ge (Nat.cast_nonneg n)
        _ = α * ((n : ℝ) / (2 * (ℓ : ℝ))) := by ring
        _ ≤ α * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge_half hα_pos.le
    have h2 : (2 : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have : (2 * M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2M_le_n
      linarith
    have h3 : (n : ℝ) / (c_d : ℝ) ≤ (n : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hM_pos
        (by exact_mod_cast (show M ≤ c_d by omega))
    have hsum : (2 : ℝ) / (M : ℝ) * (n : ℝ) = (n : ℝ) / (M : ℝ) + (n : ℝ) / (M : ℝ) := by ring
    linarith
  have h4exp_le : 4 * Real.exp (-α * (k : ℝ)) ≤ Real.exp (-(n : ℝ) / (c_d : ℝ)) := by
    calc 4 * Real.exp (-α * (k : ℝ))
        ≤ Real.exp 2 * Real.exp (-α * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h4_le_exp2 (Real.exp_pos _).le
      _ = Real.exp (2 + -α * (k : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(n : ℝ) / (c_d : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]; linarith
  linarith

/-- **Theorem 1.1 (`thm:main`)**: for any `NC⁰` circuit depth bound `D`, there exists a constant
`c ≥ 1` and a uniform family of depth-`7`, 2D-grid-local, `FH_2` quantum circuits `{C_n}` over
`{H, CS, CNOT, Tof}` on `|0^{2n}⟩` such that for every `NC0Family F` with `F.depthBound ≤ D`,
every `n ≥ c`, and every binary product input distribution `p`, measuring the first `n` qubits
of `C_n |0^{2n}⟩` has total variation distance at least `1 - exp(-n / c)` from
`(pi p).map (F.circuit n)`. -/
theorem thm_main (D : ℕ) :
    ∃ (c : ℕ), 1 ≤ c ∧
      ∃ (C : ∀ n : ℕ, LayeredQuantumCircuit (2 * n)),
        ∀ n : ℕ, c ≤ n →
          let firstN (s : Fin (2 * n) → Bool) : Fin n → Bool :=
            fun i ↦ s ⟨i.1, by have := i.2; omega⟩
          let 𝒟 : PMF (Fin n → Bool) := (C n).sampleZero.map firstN
          (C n).depth = 7 ∧
          (C n).IsOver paperGateSet ∧
          (C n).ArityAtMost 3 ∧
          (C n).IsFourierHierarchy2 ∧
          (C n).IsGridLocal2D ∧
          (∀ (F : NC0Family), F.depthBound ≤ D → (hOut : F.outputLen n = n) →
            ∀ (p : Fin (F.inputLen n) → PMF Bool),
              1 - Real.exp (-(n : ℝ) / (c : ℝ)) ≤
                dist ((pi p).map fun x (i : Fin n) ↦
                  (F.circuit n).eval Cslib.Circuits.Boolean.interpretation x
                    (i.cast hOut.symm)) 𝒟) := by
  have hd : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  obtain ⟨c, hc, C, hC⟩ := thm_main_quantitative (d := 2 ^ D) hd
  refine ⟨c, hc, C, fun n hn ↦ ?_⟩
  obtain ⟨hdepth, hisOver, harity, hfh2, hgrid, hhard⟩ := hC n hn
  refine ⟨hdepth, hisOver, harity, hfh2, hgrid, fun F hFD hOut p ↦ ?_⟩
  have hloc0 : IsLocal (2 ^ D) ((F.circuit n).eval Cslib.Circuits.Boolean.interpretation) :=
    (nc0Family_eval_isLocal F n).mono (Nat.pow_le_pow_right (by norm_num) hFD)
  have hloc : IsLocal (2 ^ D) (fun x (i : Fin n) ↦
      (F.circuit n).eval Cslib.Circuits.Boolean.interpretation x (i.cast hOut.symm)) := by
    rw [isLocal_iff] at hloc0 ⊢
    intro i
    obtain ⟨S, hS, hdep⟩ := hloc0 (i.cast hOut.symm)
    exact ⟨S, hS, dependsOnCoord_iff.mpr fun x y h ↦ dependsOnCoord_iff.mp hdep x y h⟩
  exact hhard (isLocalDist_iff.mpr
    ⟨F.inputLen n, fun x i ↦
      (F.circuit n).eval Cslib.Circuits.Boolean.interpretation x (i.cast hOut.symm), p, hloc, rfl⟩)

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness for `combTree`, `prop_qnc0`, and `combTree_hostCircuit`:
`combTree 2` has `8` vertices, is a tree of maximum degree `≤ 3`, and its depth-`7` 2D-grid-local
`FH_2` quantum host circuit over `{H, CS, CNOT, Tof}` samples `dHost (combTree 2)` exactly. -/
theorem combTree_two_nonvacuity :
    have : Nonempty (CombVert 2) := ⟨combRoot 2 (by decide)⟩
    let T := combTree 2
    let hT := combTree_isTree 2 (by decide)
    let C := hostCircuit T hT 3 (by decide) (combTree_degree_le_three 2)
    Fintype.card (CombVert 2) = 8 ∧
    C.depth = 7 ∧
    C.IsOver paperGateSet ∧
    C.ArityAtMost 3 ∧
    C.IsFourierHierarchy2 ∧
    C.IsGridLocal2D ∧
    (C.sampleZero.map (hostOutputEquiv T hT ∘ firstHostCoords (Fintype.card (CombVert 2)))) =
      dHost T := by
  have : Nonempty (CombVert 2) := ⟨combRoot 2 (by decide)⟩
  let hT := combTree_isTree 2 (by decide)
  have hprop := prop_qnc0 (combTree 2) hT 3 (by decide) (combTree_degree_le_three 2)
  exact ⟨by rw [card_combVert 2], hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1,
    combTree_hostCircuit_isGridLocal2D 2 (by decide), hprop.2.2.2.2⟩

/-- Pairwise AND straight-line Boolean program of `k ≤ n` gates on `2 n` inputs. -/
private def pairwiseAndProg (n : ℕ) :
    ∀ (k : ℕ), k ≤ n → Cslib.Circuits.Program Cslib.Circuits.Boolean.signature (2 * n) k
  | 0, _ => .empty
  | k + 1, hk =>
    .gate (pairwiseAndProg n k (by omega))
      ⟨Cslib.Circuits.Boolean.Op.and, fun j : Fin 2 ↦
        if j.1 = 0 then .input ⟨2 * k, by omega⟩ else .input ⟨2 * k + 1, by omega⟩⟩

/-- Non-degenerate intended-domain witness for `NC0Family`: the depth-`1`, fan-in-`2` family
computing pairwise AND of `2 n` inputs inhabits `NC0Family` with `depthBound = 1`. -/
theorem nc0Family_nonvacuity :
    ∃ F : NC0Family,
      F.depthBound = 1 ∧ (∀ n : ℕ, F.inputLen n = 2 * n) ∧ (∀ n : ℕ, F.outputLen n = n) := by
  have hprog_depth : ∀ (n k : ℕ) (hk : k ≤ n) (g : Fin k),
      (pairwiseAndProg n k hk).depths g = 1 := by
    intro n k
    induction k with
    | zero => intro _ g; exact Fin.elim0 g
    | succ k ih =>
      intro hk g
      refine Fin.lastCases ?_ (fun g' ↦ ?_) g
      · simp [pairwiseAndProg, Cslib.Circuits.Program.depths, Cslib.Circuits.Line.depth,
          Fin.foldl_succ]
      · simpa [pairwiseAndProg, Cslib.Circuits.Program.depths] using ih (by omega) g'
  let mkCirc (n : ℕ) : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * n) n :=
    ⟨pairwiseAndProg n n le_rfl, fun i ↦ .gate i⟩
  have hdepth (n : ℕ) : (mkCirc n).depth ≤ 1 := by
    have hfold : ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i ≤ 1) →
        ∀ a ≤ 1, Fin.foldl m (fun acc k ↦ max acc (f k)) a ≤ 1 := by
      intro m
      induction m with
      | zero => intro _ _ a ha; exact ha
      | succ m ih =>
        intro f hf a ha
        rw [Fin.foldl_succ]
        exact ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (max a (f 0)) (max_le ha (hf 0))
    exact hfold n (mkCirc n).outputDepths
      (fun i ↦ le_of_eq (hprog_depth n n le_rfl i)) 0 (Nat.zero_le 1)
  exact ⟨⟨fun n ↦ 2 * n, fun n ↦ n, 1, mkCirc, hdepth⟩, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Papers.arxiv_2510_07808
