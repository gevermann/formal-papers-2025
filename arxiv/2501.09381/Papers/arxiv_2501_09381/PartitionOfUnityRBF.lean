module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_09381.HolderRBFBound

/-!
# Partition of Unity Method (PUM) for Radial Basis Function Interpolation

This module formalizes Section 3 (`\label{pum}`, lines 252–286) of José M. Ramón, Juan
Ruiz-Álvarez, and Dionisio F. Yáñez, "Non-linear Partition of Unity method" (`arXiv:2501.09381v1`):
regular patch coverings for $(\Omega, X)$, $k$-stable partitions of unity, Shepard partition of
unity weights (`\eqref{wjs}`), the global PUM interpolator (`\eqref{puinterpolator}`), and the
$O(h^{k + \nu/2})$ native-space error estimate (Theorem 3.1, `\label{thpum}`).

## Main declarations

* `Papers.«arxiv-2501.09381».RegularCovering`: regular covering $\{\Omega_j\}_{j \in \iota}$ of
  $(\Omega, X)$ satisfying domain coverage, uniform overlap bound $K$, nonempty local patch nodes,
  interior cone conditions on every patch $\Omega_j \cap \Omega$ with radius $C_r h_{X,\Omega}$
  and angle $\theta$, and local fill-distance bound $h_{X \cap \Omega_j, \Omega_j \cap \Omega} \le
  C_h h_{X,\Omega}$.
* `Papers.«arxiv-2501.09381».regularCovering_unitInterval_witness`: non-vacuity witness showing
  that `RegularCovering` is inhabited on $(0, 1) \subset \mathbb{R}^1$ with a two-patch cover.
* `Papers.«arxiv-2501.09381».fillDistance_union_eq_zero`: verification that $X_j = \Omega_j \cup X$
  in line 259 yields $h_{X_j, \Omega_j} = 0$ identically, confirming the intended local node set
  $X_j = \Omega_j \cap X$.
* `Papers.«arxiv-2501.09381».IsPartitionOfUnityOn`, `IsKStablePartitionOfUnity`,
  `shepardPUWeight`, `shepardPUWeight_nonneg`, `sum_shepardPUWeight_eq_one`,
  `isPartitionOfUnityOn_shepardPUWeight`, `contDiff_shepardPUWeight`: partitions of unity,
  $k$-stability, and Shepard weights (`\eqref{wjs}`).
* `Papers.«arxiv-2501.09381».pumInterpolant`, `exists_pumInterpolant_error_le_holderC2k`,
  `exists_pumInterpolant_error_of_memHolderC2k`: global PUM interpolator (`\eqref{puinterpolator}`)
  and Theorem 3.1 (`\label{thpum}`).

## Source correspondence

* `yanezetal.tex` (`arXiv:2501.09381v1`), Section 3
  (`\label{pum}`), lines 252–286:
  - Lines 254–260: `RegularCovering`.
  - Lines 261–273: `IsPartitionOfUnityOn`, `IsKStablePartitionOfUnity`.
  - Lines 264–267 (`\eqref{puinterpolator}`): `pumInterpolant`.
  - Lines 274–280 (`\label{thpum}`, Theorem 3.1): `exists_pumInterpolant_error_le_holderC2k`,
    `exists_pumInterpolant_error_of_memHolderC2k`.
  - Lines 281–285 (`\eqref{wjs}`): `shepardPUWeight`, `shepardPUWeight_nonneg`,
    `sum_shepardPUWeight_eq_one`, `isPartitionOfUnityOn_shepardPUWeight`,
    `contDiff_shepardPUWeight`.

## Formalization notes

Line 259 writes $X_j = \Omega_j \cup X$ instead of $X_j = \Omega_j \cap X$;
`fillDistance_union_eq_zero` records that $\Omega_j \subseteq \Omega_j \cup X$ forces
$h_{\Omega_j \cup X, \Omega_j} = 0$.
-/

@[expose] public section

open Set Function Filter
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2501_09381

/-! ### 1. Regular Coverings for $(\Omega, X)$ (Lines 254–260) -/

/-- **Regular Covering for $(\Omega, X)$**: a finite family of patches
`Ω_patch : ι → Set (EuclideanSpace ℝ (Fin n))` covering `Ω` with uniform overlap bound `K`,
nonempty local node sets on nonempty patches, uniform patch interior cone radius
`C_r * h_{X, Ω}` and half-aperture angle `θ ∈ (0, π / 2)`, and uniform local fill-distance bound
`h_{X ∩ Ω_j, Ω_j ∩ Ω} ≤ C_h * h_{X, Ω}`. -/
structure RegularCovering {n : ℕ} {ι : Type*} [Fintype ι]
    (Ω X : Set (EuclideanSpace ℝ (Fin n)))
    (Ω_patch : ι → Set (EuclideanSpace ℝ (Fin n)))
    (K : ℕ) (C_r θ C_h : ℝ) : Prop where
  /-- The domain `Ω` is covered by the union of the patches `Ω_patch j`. -/
  cover : Ω ⊆ ⋃ j : ι, Ω_patch j
  /-- At every `x ∈ Ω`, the number of patches containing `x` is at most `K`. -/
  overlap_le : ∀ x ∈ Ω, (Set.toFinite {j : ι | x ∈ Ω_patch j}).toFinset.card ≤ K
  /-- Positivity of the interior-cone radius constant `C_r`. -/
  Cr_pos : 0 < C_r
  /-- Positivity of the local fill-distance scaling constant `C_h`. -/
  Ch_pos : 0 < C_h
  /-- Half-aperture angle `θ ∈ (0, π / 2)`. -/
  θ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- Every restricted patch `Ω_patch j ∩ Ω` is bounded. -/
  patch_bounded : ∀ j : ι, Bornology.IsBounded (Ω_patch j ∩ Ω)
  /-- Every nonempty restricted patch `Ω_patch j ∩ Ω` contains at least one sample node in `X`. -/
  patch_nodes_nonempty : ∀ j : ι, (Ω_patch j ∩ Ω).Nonempty → (X ∩ Ω_patch j).Nonempty
  /-- Every nonempty restricted patch `Ω_patch j ∩ Ω` satisfies the interior cone condition with
  radius `C_r * Metric.fillDistance X Ω` and angle `θ`. -/
  patch_cone : ∀ j : ι, (Ω_patch j ∩ Ω).Nonempty →
    Metric.HasInteriorConeCondition (C_r * Metric.fillDistance X Ω) θ (Ω_patch j ∩ Ω)
  /-- Local fill-distance bound `h_{X ∩ Ω_j, Ω_j ∩ Ω} ≤ C_h * h_{X, Ω}` on nonempty patches. -/
  patch_fillDistance_le : ∀ j : ι, (Ω_patch j ∩ Ω).Nonempty →
    Metric.fillDistance (X ∩ Ω_patch j) (Ω_patch j ∩ Ω) ≤ C_h * Metric.fillDistance X Ω

/-- Non-vacuity witness: `Ω = (0, 1) ⊂ ℝ¹` with `X = {1/4, 3/4}` and overlapping patches
`Ω_0 = (0, 3/5)` and `Ω_1 = (2/5, 1)` forms a `RegularCovering` with `K = 2`. -/
theorem regularCovering_unitInterval_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let X : Set (EuclideanSpace ℝ (Fin 1)) :=
      {WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![3 / 4]}
    let Ω_patch : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun j ↦
      if j = 0 then {x | x 0 ∈ Set.Ioo (0 : ℝ) (3 / 5)}
      else {x | x 0 ∈ Set.Ioo (2 / 5 : ℝ) 1}
    ∃ (C_r θ C_h : ℝ), RegularCovering Ω X Ω_patch 2 C_r θ C_h := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  set p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  set p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 4]
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {p₀, p₁}
  let Ω_patch : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun j ↦
    if j = 0 then {x | x 0 ∈ Set.Ioo (0 : ℝ) (3 / 5)}
    else {x | x 0 ∈ Set.Ioo (2 / 5 : ℝ) 1}
  have hΩ_ne : Ω.Nonempty := ⟨p₀, by change (1 / 4 : ℝ) ∈ Set.Ioo 0 1; constructor <;> norm_num⟩
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isCompact_Icc_pi 1).isBounded.subset fun _ hx i ↦ by
      fin_cases i; exact Set.Ioo_subset_Icc_self hx
  have hcone_Ω : ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Metric.HasInteriorConeCondition R θ Ω := by
    have hconv : Convex ℝ Ω :=
      fun _ hx _ hy _ _ ha hb hab ↦ convex_Ioo (0 : ℝ) 1 hx hy ha hb hab
    have hopen : IsOpen Ω :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact hconv.exists_hasInteriorConeCondition hΩ_bdd (by rwa [hopen.interior_eq])
  obtain ⟨_, _, _, _, hcone_Ω⟩ := hcone_Ω
  have hh_pos : 0 < Metric.fillDistance X Ω := by
    have hrange : Set.range (fun i : Fin 2 ↦ if i = 0 then p₀ else p₁) = X := by
      ext z; simp [X, Fin.exists_fin_two, eq_comm]
    rw [← hrange]
    exact Metric.fillDistance_pos_of_hasInteriorConeCondition hcone_Ω hΩ_bdd hΩ_ne _
  let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(3 / 10 : ℝ)]
  let c₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(7 / 10 : ℝ)]
  have hpatch0 : Ω_patch 0 ∩ Ω = Metric.ball c₀ (3 / 10) := by
    ext x
    dsimp only [Ω_patch, Ω, c₀]
    simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
      Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have hnorm : √(‖(x - WithLp.toLp 2 ![(3 / 10 : ℝ)]) 0‖ ^ 2) = |x 0 - 3 / 10| := by
      rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
    rw [hnorm, abs_lt]; constructor
    · rintro ⟨⟨h1, h2⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpatch1 : Ω_patch 1 ∩ Ω = Metric.ball c₁ (3 / 10) := by
    ext x
    dsimp only [Ω_patch, Ω, c₁]
    simp only [one_ne_zero, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_Ioo, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have hnorm : √(‖(x - WithLp.toLp 2 ![(7 / 10 : ℝ)]) 0‖ ^ 2) = |x 0 - 7 / 10| := by
      rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
    rw [hnorm, abs_lt]; constructor
    · rintro ⟨⟨h1, h2⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set h := Metric.fillDistance X Ω
  have hCr_pos : 0 < (3 / 20 : ℝ) / h := div_pos (by norm_num) hh_pos
  have hCh_pos : 0 < (7 / 20 : ℝ) / h := div_pos (by norm_num) hh_pos
  have hp0_mem : p₀ ∈ X ∩ Ω_patch 0 := ⟨Set.mem_insert p₀ _, by
    dsimp only [Ω_patch]; simp only [↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ioo, p₀]
    constructor <;> norm_num⟩
  have hp1_mem : p₁ ∈ X ∩ Ω_patch 1 := ⟨Set.mem_insert_of_mem p₀ (Set.mem_singleton p₁), by
    dsimp only [Ω_patch]; simp only [one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ioo, p₁]
    constructor <;> norm_num⟩
  have hbdd_j : ∀ j : Fin 2, Bornology.IsBounded (Ω_patch j ∩ Ω) := by
    intro j; fin_cases j
    · change Bornology.IsBounded (Ω_patch 0 ∩ Ω); rw [hpatch0]; exact Metric.isBounded_ball
    · change Bornology.IsBounded (Ω_patch 1 ∩ Ω); rw [hpatch1]; exact Metric.isBounded_ball
  have hcone_j : ∀ j : Fin 2,
      Metric.HasInteriorConeCondition (((3 / 20 : ℝ) / h) * h) (Real.pi / 3) (Ω_patch j ∩ Ω) := by
    intro j
    rw [div_mul_cancel₀ _ hh_pos.ne']
    fin_cases j
    · change Metric.HasInteriorConeCondition (3 / 20) (Real.pi / 3) (Ω_patch 0 ∩ Ω)
      rw [hpatch0]
      exact exists_hasInteriorConeCondition_ball c₀ (by norm_num)
        (by norm_num : (3 / 20 : ℝ) < 3 / 10)
    · change Metric.HasInteriorConeCondition (3 / 20) (Real.pi / 3) (Ω_patch 1 ∩ Ω)
      rw [hpatch1]
      exact exists_hasInteriorConeCondition_ball c₁ (by norm_num)
        (by norm_num : (3 / 20 : ℝ) < 3 / 10)
  have hfill_j : ∀ j : Fin 2,
      Metric.fillDistance (X ∩ Ω_patch j) (Ω_patch j ∩ Ω) ≤ ((7 / 20 : ℝ) / h) * h := by
    intro j
    rw [div_mul_cancel₀ _ hh_pos.ne']
    fin_cases j
    · change Metric.fillDistance (X ∩ Ω_patch 0) (Ω_patch 0 ∩ Ω) ≤ 7 / 20
      rw [hpatch0, Metric.fillDistance_le_iff
        ⟨c₀, Metric.mem_ball_self (by norm_num)⟩ Metric.isBounded_ball]
      intro z hz
      dsimp only [c₀] at hz
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one] at hz
      have hnorm : √(‖(z - WithLp.toLp 2 ![(3 / 10 : ℝ)]) 0‖ ^ 2) = |z 0 - 3 / 10| := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
      rw [hnorm, abs_lt] at hz
      have hdist : dist z p₀ ≤ 7 / 20 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        have hn : √(‖(z - p₀) 0‖ ^ 2) = |z 0 - 1 / 4| := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
        rw [hn, abs_le]; constructor <;> linarith
      exact (Metric.infDist_le_dist_of_mem hp0_mem).trans hdist
    · change Metric.fillDistance (X ∩ Ω_patch 1) (Ω_patch 1 ∩ Ω) ≤ 7 / 20
      rw [hpatch1, Metric.fillDistance_le_iff
        ⟨c₁, Metric.mem_ball_self (by norm_num)⟩ Metric.isBounded_ball]
      intro z hz
      dsimp only [c₁] at hz
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one] at hz
      have hnorm : √(‖(z - WithLp.toLp 2 ![(7 / 10 : ℝ)]) 0‖ ^ 2) = |z 0 - 7 / 10| := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
      rw [hnorm, abs_lt] at hz
      have hdist : dist z p₁ ≤ 7 / 20 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        have hn : √(‖(z - p₁) 0‖ ^ 2) = |z 0 - 3 / 4| := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
        rw [hn, abs_le]; constructor <;> linarith
      exact (Metric.infDist_le_dist_of_mem hp1_mem).trans hdist
  refine ⟨(3 / 20 : ℝ) / h, Real.pi / 3, (7 / 20 : ℝ) / h, ?_⟩
  refine
    { cover := fun x hx ↦ ?_
      overlap_le := fun _ _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      Cr_pos := hCr_pos
      Ch_pos := hCh_pos
      θ_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
      patch_bounded := hbdd_j
      patch_nodes_nonempty := fun j _ ↦ by
        fin_cases j
        · exact ⟨p₀, hp0_mem⟩
        · exact ⟨p₁, hp1_mem⟩
      patch_cone := fun j _ ↦ hcone_j j
      patch_fillDistance_le := fun j _ ↦ hfill_j j }
  rw [Set.mem_iUnion]; have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := hx
  by_cases hlt : x 0 < 3 / 5
  · exact ⟨0, by simp [hx0.1, hlt]⟩
  · exact ⟨1, by
      simp only [one_ne_zero, ↓reduceIte]
      exact ⟨by linarith, hx0.2⟩⟩

/-- **Source Erratum Verification (Section 3, line 259)**: if $X_j$ is set to $\Omega_j \cup X$
rather than $\Omega_j \cap X$, then $\Omega_j \subseteq X_j$ and `Metric.fillDistance (Ω_j ∪ X) Ω_j`
vanishes identically on every nonempty bounded patch $\Omega_j$. -/
theorem fillDistance_union_eq_zero {E : Type*} [PseudoMetricSpace E] {Ω_j X : Set E}
    (hne : Ω_j.Nonempty) (hbdd : Bornology.IsBounded Ω_j) :
    Metric.fillDistance (Ω_j ∪ X) Ω_j = 0 := by
  refine le_antisymm ?_ (Metric.fillDistance_nonneg _ _)
  rw [Metric.fillDistance_le_iff hne hbdd]
  intro x hx
  exact (Metric.infDist_le_dist_of_mem (Set.mem_union_left X hx)).trans (by simp)

/-! ### 2. Partitions of Unity, $k$-Stability, and Shepard Weights (`\eqref{wjs}`) -/

/-- **Partition of Unity Subordinate to a Patch Covering**: nonnegative functions
`w j : EuclideanSpace ℝ (Fin n) → ℝ` with `Function.support (w j) ⊆ Ω_patch j` and
`∑ j, w j x = 1` for every `x ∈ Ω`. -/
structure IsPartitionOfUnityOn {n : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Ω_patch : ι → Set (EuclideanSpace ℝ (Fin n)))
    (w : ι → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Nonnegativity of every partition-of-unity weight function. -/
  nonneg : ∀ j : ι, ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ w j x
  /-- Support containment `supp(w_j) ⊆ Ω_j`. -/
  supp_subset : ∀ j : ι, Function.support (w j) ⊆ Ω_patch j
  /-- Partition-of-unity sum `∑ j, w_j(x) = 1` for all `x ∈ Ω`. -/
  sum_eq_one : ∀ x ∈ Ω, ∑ j : ι, w j x = 1

/-- **$k$-Stable Partition of Unity**: a partition of unity whose weight functions are globally
$C^k$ and satisfy the scale-uniform derivative bound `‖D^m w_j(x)‖ * diam(Ω_j)^m ≤ C_stab` for all
`m ≤ k` and `x ∈ Ω_j`. -/
structure IsKStablePartitionOfUnity {n : ℕ} {ι : Type*} [Fintype ι]
    (k : ℕ) (C_stab : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Ω_patch : ι → Set (EuclideanSpace ℝ (Fin n)))
    (w : ι → EuclideanSpace ℝ (Fin n) → ℝ) : Prop
    extends IsPartitionOfUnityOn Ω Ω_patch w where
  /-- Positivity of the stability constant `C_stab`. -/
  C_stab_pos : 0 < C_stab
  /-- Each weight function `w_j` is globally $C^k$. -/
  contDiff : ∀ j : ι, ContDiff ℝ (k : ℕ) (w j)
  /-- Scale-uniform derivative bound on `Ω_j` up to order `k`. -/
  deriv_bound : ∀ j : ι, ∀ m ≤ k, ∀ x ∈ Ω_patch j,
    ‖iteratedFDeriv ℝ m (w j) x‖ * (Metric.diam (Ω_patch j)) ^ m ≤ C_stab

/-- **Shepard Partition-of-Unity Weight**:
$w_j(\mathbf{x}) = \varphi_j(\mathbf{x}) / \sum_{k=1}^M \varphi_k(\mathbf{x})$. -/
noncomputable def shepardPUWeight {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (j : ι) (x : α) : ℝ :=
  φ j x / ∑ k : ι, φ k x

/-- Definitional unfolding of `shepardPUWeight`. -/
theorem shepardPUWeight_def {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (j : ι) (x : α) :
    shepardPUWeight φ j x = φ j x / ∑ k : ι, φ k x := rfl

/-- Nonnegativity of `shepardPUWeight` whenever all generating functions `φ k x` are nonnegative.
-/
theorem shepardPUWeight_nonneg {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {x : α} (hφ : ∀ k : ι, 0 ≤ φ k x) (j : ι) :
    0 ≤ shepardPUWeight φ j x :=
  div_nonneg (hφ j) (Finset.sum_nonneg fun k _ ↦ hφ k)

/-- Support preservation: if `φ j x = 0`, then `shepardPUWeight φ j x = 0`. -/
theorem shepardPUWeight_eq_zero_of_eq_zero {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {j : ι} {x : α} (h0 : φ j x = 0) :
    shepardPUWeight φ j x = 0 := by
  simp [shepardPUWeight_def, h0]

/-- Partition-of-unity sum `∑ j, shepardPUWeight φ j x = 1` wherever `0 < ∑ k, φ k x`. -/
theorem sum_shepardPUWeight_eq_one {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {x : α} (hsum : 0 < ∑ k : ι, φ k x) :
    ∑ j : ι, shepardPUWeight φ j x = 1 := by
  simp_rw [shepardPUWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum.ne'

/-- Shepard weights generated by nonnegative compactly supported functions `φ_j` with
`supp(φ_j) ⊆ Ω_j` and `∑_k φ_k(x) > 0` on `Ω` form an `IsPartitionOfUnityOn`. -/
theorem isPartitionOfUnityOn_shepardPUWeight {n : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_patch : ι → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x)
    (hφ_supp : ∀ j, Function.support (φ j) ⊆ Ω_patch j)
    (hφ_pos : ∀ x ∈ Ω, 0 < ∑ k : ι, φ k x) :
    IsPartitionOfUnityOn Ω Ω_patch (shepardPUWeight φ) where
  nonneg j x := shepardPUWeight_nonneg (fun k ↦ hφ_nonneg k x) j
  supp_subset j _x hx := hφ_supp j fun h0 ↦ hx (shepardPUWeight_eq_zero_of_eq_zero h0)
  sum_eq_one x hx := sum_shepardPUWeight_eq_one (hφ_pos x hx)

/-- Global $C^k$ smoothness of `shepardPUWeight φ j` when every `φ i` is $C^k$ and the denominator
`∑ i, φ i x` is everywhere nonzero. -/
theorem contDiff_shepardPUWeight {n k : ℕ} {ι : Type*} [Fintype ι]
    {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ∀ i : ι, ContDiff ℝ (k : ℕ) (φ i))
    (hsum_ne : ∀ x : EuclideanSpace ℝ (Fin n), ∑ i : ι, φ i x ≠ 0) (j : ι) :
    ContDiff ℝ (k : ℕ) (shepardPUWeight φ j) :=
  (hφ_cd j).div (ContDiff.sum fun i _ ↦ hφ_cd i) hsum_ne

/-! ### 3. Global PUM Interpolator (`\eqref{puinterpolator}`) and Error Estimate (Theorem 3.1) -/

/-- **Global Partition of Unity Interpolator**: given partition weights `w_j` and local
interpolants `I_j`, defines
$\mathcal{I}_{\mathrm{PUM}}(f)(\mathbf{x}) = \sum_{j=1}^M w_j(\mathbf{x})
\mathcal{I}_j(f)(\mathbf{x})$. -/
noncomputable def pumInterpolant {α : Type*} {ι : Type*} [Fintype ι]
    (w : ι → α → ℝ) (I_loc : ι → α → ℝ) (x : α) : ℝ :=
  ∑ j : ι, w j x * I_loc j x

/-- Definitional unfolding of `pumInterpolant`. -/
theorem pumInterpolant_def {α : Type*} {ι : Type*} [Fintype ι]
    (w : ι → α → ℝ) (I_loc : ι → α → ℝ) (x : α) :
    pumInterpolant w I_loc x = ∑ j : ι, w j x * I_loc j x := rfl

/-- Pointwise PUM error identity: whenever `∑ j, w j x = 1`,
`f x - pumInterpolant w I_loc x = ∑ j, w j x * (f x - I_loc j x)`. -/
theorem sub_pumInterpolant_eq_sum {α : Type*} {ι : Type*} [Fintype ι]
    {w : ι → α → ℝ} {x : α} (hsum : ∑ j : ι, w j x = 1)
    (f : α → ℝ) (I_loc : ι → α → ℝ) :
    f x - pumInterpolant w I_loc x = ∑ j : ι, w j x * (f x - I_loc j x) := by
  simp_rw [pumInterpolant_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]

universe u_ι in
/-- **Local Patch Native-Space RBF Error Lemma**: on any nonempty bounded patch `U ⊆ Ω`
satisfying the interior cone condition with radius `C_r * h` and angle `θ`, if
`C₀ * h_loc ≤ C_r * h` and `2 * C₂ * h_loc ≤ ρ₀`, then the Kolmogorov native-space RBF
interpolant `I_loc` of `f : hk.KolmogorovSpace` on any finite nonempty injective node set
`xj : ι_j → U` with fill distance `h_loc ≤ C_h * h` satisfies
`|f z - I_loc z.1| ≤ (C_loc * C_h ^ (k + ν / 2)) * √M * h ^ (k + ν / 2) * ‖f‖`. -/
theorem abs_sub_patch_kolmogorov_rbfInterp_le {n : ℕ} [NeZero n] (k : ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU_sub : U ⊆ Ω) (hU_bdd : Bornology.IsBounded U)
    {C_r θ C_h h : ℝ} (hCh : 0 < C_h) (hh : 0 ≤ h)
    (hU_cone : Metric.HasInteriorConeCondition (C_r * h) θ U)
    {M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)))
    (hΦ_hold : IsHolderC2k k ν M ρ₀ Φ)
    {ι_j : Type u_ι} [Fintype ι_j] [Nonempty ι_j] [DecidableEq ι_j]
    (xj : ι_j → U) (hxj_inj : Function.Injective xj)
    (hfill_le : Metric.fillDistance (Set.range fun i ↦ (xj i).1) U ≤ C_h * h)
    (hcone_scale : (exists_conePowerFunction_le_holderC2k.{0, u_ι} n k hν hU_cone.2.1).choose *
      Metric.fillDistance (Set.range fun i ↦ (xj i).1) U ≤ C_r * h)
    (hrho_scale : 2 *
      (exists_conePowerFunction_le_holderC2k.{0, u_ι} n k hν hU_cone.2.1).choose_spec.2.choose *
        Metric.fillDistance (Set.range fun i ↦ (xj i).1) U ≤ ρ₀) :
    let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
      hΦ.posSemidef.submatrix Subtype.val
    let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    let hkj : Matrix.PosSemidef (fun a b : U ↦ Φ (a.1 - b.1)) :=
      hΦ.posSemidef.submatrix Subtype.val
    let _ : RKHS ℝ hkj.KolmogorovSpace U ℝ := hkj.rkhs
    let C_loc : ℝ :=
      (exists_conePowerFunction_le_holderC2k.{0, u_ι}
        n k hν hU_cone.2.1).choose_spec.2.choose_spec.2.choose
    ∀ (f : hk.KolmogorovSpace) (z : U),
      |f ⟨z.1, hU_sub z.2⟩ -
        RKHS.kernelInterpolant hkj.KolmogorovSpace xj
          (fun i ↦ f ⟨(xj i).1, hU_sub (xj i).2⟩) z| ≤
        (C_loc * C_h ^ ((k : ℝ) + ν / 2)) * Real.sqrt M * h ^ ((k : ℝ) + ν / 2) * ‖f‖ := by
  intro hk _ hkj _ C_loc f z
  have hspec := (exists_conePowerFunction_le_holderC2k.{0, u_ι} n k hν hU_cone.2.1).choose_spec
  have hC_loc_pos : 0 < C_loc := hspec.2.choose_spec.2.choose_spec.1
  have hpow := hspec.2.choose_spec.2.choose_spec.2
    hU_cone hU_bdd (fun a b ↦ hkj.rkhs_kernel_one a b) hΦ_hold xj hcone_scale hrho_scale z
  let ι_sub : U → Ω := fun u ↦ ⟨u.1, hU_sub u.2⟩
  let V_sub : Submodule ℝ hk.KolmogorovSpace :=
    (Submodule.span ℝ (Set.range fun u : U ↦ hk.kolmogorovFeature (ι_sub u))).topologicalClosure
  let φ : U → V_sub := fun u ↦
    ⟨hk.kolmogorovFeature (ι_sub u), subset_closure (Submodule.subset_span ⟨u, rfl⟩)⟩
  have hinner : ∀ a b : U, ⟪φ a, φ b⟫_ℝ = Φ (a.1 - b.1) := fun a b ↦ by
    change ⟪hk.kolmogorovFeature (ι_sub a), hk.kolmogorovFeature (ι_sub b)⟫_ℝ = _
    rw [hk.inner_kolmogorovFeature]
  have hdense : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have horth_span : ∀ g ∈ Submodule.span ℝ (Set.range fun u : U ↦ hk.kolmogorovFeature (ι_sub u)),
        ⟪g, (w : hk.KolmogorovSpace)⟫_ℝ = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨u, rfl⟩
        have h0 : ⟪φ u, w⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range.mpr ⟨u, rfl⟩)) hw
        exact h0
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [real_inner_smul_left, ih, mul_zero]
    have hclosed_orth : IsClosed {g : hk.KolmogorovSpace | ⟪g, (w : hk.KolmogorovSpace)⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hw_self : ⟪(w : hk.KolmogorovSpace), (w : hk.KolmogorovSpace)⟫_ℝ = 0 :=
      hclosed_orth.closure_subset_iff.mpr horth_span w.2
    exact Subtype.ext (inner_self_eq_zero.mp hw_self)
  let E_sub := hkj.kolmogorovEquiv φ hinner hdense
  let P_sub : V_sub := ⟨V_sub.starProjection f, Submodule.starProjection_apply_mem V_sub f⟩
  let fj : hkj.KolmogorovSpace := E_sub.symm P_sub
  have hfj_apply : ∀ u : U, fj u = f (ι_sub u) := fun u ↦ by
    rw [hkj.rkhs_apply, ← E_sub.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      hkj.kolmogorovEquiv_apply φ hinner hdense u, real_inner_comm]
    change ⟪V_sub.starProjection f, hk.kolmogorovFeature (ι_sub u)⟫_ℝ = f (ι_sub u)
    have horth : ⟪f - V_sub.starProjection f, hk.kolmogorovFeature (ι_sub u)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (subset_closure (Submodule.subset_span (Set.mem_range.mpr ⟨u, rfl⟩)))
        (V_sub.sub_starProjection_mem_orthogonal f)
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [← horth, real_inner_comm, hk.rkhs_apply]
  have hfj_norm : ‖fj‖ ≤ ‖f‖ :=
    (LinearIsometryEquiv.norm_map E_sub.symm P_sub).trans_le
      (Submodule.norm_starProjection_apply_le V_sub f)
  have hK_spd :
      Matrix.IsStrictlyPosDefKernel (fun a b : U ↦ RKHS.kernel hkj.KolmogorovSpace a b 1) := by
    rw [show (fun a b : U ↦ RKHS.kernel hkj.KolmogorovSpace a b 1) =
        fun a b : U ↦ Φ (a.1 - b.1) from
      funext fun a ↦ funext fun b ↦ hkj.rkhs_kernel_one a b]
    exact hΦ.comp_injective Subtype.val_injective
  have hposDef : (RKHS.collocationMatrix hkj.KolmogorovSpace xj).PosDef :=
    RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel hkj.KolmogorovSpace hK_spd hxj_inj
  have herr_fj := (RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace hkj.KolmogorovSpace xj (fun i ↦ fj (xj i)))
    (fun i ↦ RKHS.kernelInterpolant_apply_node hposDef (fun i ↦ fj (xj i)) i) z).trans
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg fj))
  have hval_nodes : (fun i ↦ fj (xj i)) = fun i ↦ f ⟨(xj i).1, hU_sub (xj i).2⟩ :=
    funext fun i ↦ hfj_apply (xj i)
  rw [hfj_apply z, hval_nodes] at herr_fj
  dsimp only [ι_sub] at herr_fj
  set hj := Metric.fillDistance (Set.range fun i ↦ (xj i).1) U
  have hrpow_le : hj ^ ((k : ℝ) + ν / 2) ≤ C_h ^ ((k : ℝ) + ν / 2) * h ^ ((k : ℝ) + ν / 2) := by
    calc hj ^ ((k : ℝ) + ν / 2)
        ≤ (C_h * h) ^ ((k : ℝ) + ν / 2) :=
          Real.rpow_le_rpow (Metric.fillDistance_nonneg _ _) hfill_le (by positivity)
      _ = C_h ^ ((k : ℝ) + ν / 2) * h ^ ((k : ℝ) + ν / 2) :=
          Real.mul_rpow hCh.le hh
  have hM_nonneg : 0 ≤ M := hΦ_hold.2.1
  calc |f ⟨z.1, hU_sub z.2⟩ -
          RKHS.kernelInterpolant hkj.KolmogorovSpace xj
            (fun i ↦ f ⟨(xj i).1, hU_sub (xj i).2⟩) z|
      ≤ C_loc * Real.sqrt M * hj ^ ((k : ℝ) + ν / 2) * ‖fj‖ := by
        dsimp only [C_loc]; exact herr_fj
    _ ≤ C_loc * Real.sqrt M * (C_h ^ ((k : ℝ) + ν / 2) * h ^ ((k : ℝ) + ν / 2)) * ‖f‖ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hC_loc_pos.le (Real.sqrt_nonneg M)))
          hfj_norm (norm_nonneg fj)
          (mul_nonneg (mul_nonneg hC_loc_pos.le (Real.sqrt_nonneg M))
            (mul_nonneg (Real.rpow_nonneg hCh.le _) (Real.rpow_nonneg hh _)))
    _ = (C_loc * C_h ^ ((k : ℝ) + ν / 2)) * Real.sqrt M * h ^ ((k : ℝ) + ν / 2) * ‖f‖ := by
        ring

/-- **Native-Space PUM Interpolation Error Bound**: on any bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), for a regular covering `{Ω_j}_{j : ι_P}` with constants
`(K, C_r, θ, C_h)` satisfying `C₀ * C_h ≤ C_r`, a partition of unity `w` subordinate to `{Ω_j}`,
and local Kolmogorov native-space RBF interpolants `I_loc j` built from `X ∩ Ω_j` on each nonempty
patch `Ω_j ∩ Ω`, there exist `C > 0` (depending only on `(n, k, ν, θ, C_h)`) and `h₀ > 0` such
that for `h ≤ h₀`, every `f` in the global Kolmogorov native space on `Ω`, and every `y ∈ Ω`:
`|f y - pumInterpolant w I_loc y| ≤ C * √M * h ^ (k + ν / 2) * ‖f‖`. -/
theorem exists_pumInterpolant_error_le_holderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν : ℝ}
    (hν : 0 ≤ ν) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι_X : Type*} [Finite ι_X] (x : ι_X → Ω)
    {ι_P : Type*} [Fintype ι_P]
    {Ω_patch : ι_P → Set (EuclideanSpace ℝ (Fin n))}
    {K : ℕ} {C_r θ C_h : ℝ}
    (hcov : RegularCovering Ω (Set.range fun i ↦ (x i).1) Ω_patch K C_r θ C_h)
    (hCr_ge :
      (exists_conePowerFunction_le_holderC2k.{0, 0} n k hν hcov.θ_mem).choose * C_h ≤ C_r)
    {w : ι_P → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsPartitionOfUnityOn Ω Ω_patch w) :
    ∃ C > 0,
      ∀ {M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
        (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v))),
        IsHolderC2k k ν M ρ₀ Φ →
        let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
          hΦ.posSemidef.submatrix Subtype.val
        let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
        ∃ h₀ > 0,
          Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω ≤ h₀ →
          ∀ (f : hk.KolmogorovSpace)
            (I_loc : ι_P → EuclideanSpace ℝ (Fin n) → ℝ),
            (∀ j : ι_P, ∀ _hj : (Ω_patch j ∩ Ω).Nonempty,
              ∀ {ι_j : Type} [Fintype ι_j] [Nonempty ι_j] [DecidableEq ι_j]
                (xj : ι_j → ↥(Ω_patch j ∩ Ω)),
                Set.range (fun i ↦ (xj i).1) =
                  (Set.range fun i ↦ (x i).1) ∩ Ω_patch j →
                Function.Injective xj →
                let hkj : Matrix.PosSemidef
                    (fun a b : ↥(Ω_patch j ∩ Ω) ↦ Φ (a.1 - b.1)) :=
                  hΦ.posSemidef.submatrix Subtype.val
                let _ : RKHS ℝ hkj.KolmogorovSpace ↥(Ω_patch j ∩ Ω) ℝ := hkj.rkhs
                ∀ z : ↥(Ω_patch j ∩ Ω),
                  I_loc j z.1 =
                    RKHS.kernelInterpolant hkj.KolmogorovSpace xj
                      (fun i ↦ f ⟨(xj i).1, (xj i).2.2⟩) z) →
            ∀ y : Ω,
              |f y - pumInterpolant w I_loc y.1| ≤
                C * Real.sqrt M *
                  (Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω) ^ ((k : ℝ) + ν / 2) *
                  ‖f‖ := by
  classical
  have hspec := (exists_conePowerFunction_le_holderC2k.{0, 0} n k hν hcov.θ_mem).choose_spec
  set C₀ := (exists_conePowerFunction_le_holderC2k.{0, 0} n k hν hcov.θ_mem).choose
  set C₂ := hspec.2.choose
  set C_loc := hspec.2.choose_spec.2.choose
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hspec.1
  have hC₂_pos : 0 < C₂ := hspec.2.choose_spec.1
  have hC_loc_pos : 0 < C_loc := hspec.2.choose_spec.2.choose_spec.1
  have hCh_pos : 0 < C_h := hcov.Ch_pos
  let C : ℝ := C_loc * C_h ^ ((k : ℝ) + ν / 2)
  have hC_eq : C = C_loc * C_h ^ ((k : ℝ) + ν / 2) := rfl
  have hC_pos : 0 < C := mul_pos hC_loc_pos (Real.rpow_pos_of_pos hCh_pos _)
  refine ⟨C, hC_pos, ?_⟩
  intro M ρ₀ Φ hΦ hΦ_hold hk _
  let h₀ : ℝ := ρ₀ / (2 * C₂ * C_h)
  have hh₀_pos : 0 < h₀ := div_pos hΦ_hold.2.2.1 (by positivity)
  refine ⟨h₀, hh₀_pos, fun hh_le f I_loc hI_loc y ↦ ?_⟩
  set X : Set (EuclideanSpace ℝ (Fin n)) := Set.range fun i ↦ (x i).1
  set h : ℝ := Metric.fillDistance X Ω
  have hh_nonneg : 0 ≤ h := Metric.fillDistance_nonneg X Ω
  have hpatch_err : ∀ j : ι_P, w j y.1 ≠ 0 →
      |f y - I_loc j y.1| ≤ C * Real.sqrt M * h ^ ((k : ℝ) + ν / 2) * ‖f‖ := by
    intro j hwj_ne
    have hy_patch : y.1 ∈ Ω_patch j := hw.supp_subset j hwj_ne
    have hne_j : (Ω_patch j ∩ Ω).Nonempty := ⟨y.1, hy_patch, y.2⟩
    let Xj_set : Set (EuclideanSpace ℝ (Fin n)) := X ∩ Ω_patch j
    have hXj_ne : Xj_set.Nonempty := hcov.patch_nodes_nonempty j hne_j
    have hXj_fin : Xj_set.Finite := (Set.finite_range fun i ↦ (x i).1).inter_of_left _
    have _ : Finite ↥Xj_set := hXj_fin.to_subtype
    have _ : Nonempty ↥Xj_set := hXj_ne.to_subtype
    let e := hXj_fin.equivFin
    have _ : Nonempty (Fin (Nat.card ↥Xj_set)) := Fin.pos_iff_nonempty.mp Nat.card_pos
    have hsub_patch : ∀ a : Fin (Nat.card ↥Xj_set), (e.symm a).1 ∈ Ω_patch j ∩ Ω := fun a ↦ by
      have ha_mem : (e.symm a).1 ∈ X ∩ Ω_patch j := (e.symm a).2
      obtain ⟨i, hi⟩ := ha_mem.1
      exact ⟨ha_mem.2, hi ▸ (x i).2⟩
    let xj : Fin (Nat.card ↥Xj_set) → ↥(Ω_patch j ∩ Ω) :=
      fun a ↦ ⟨(e.symm a).1, hsub_patch a⟩
    have hxj_range : Set.range (fun a ↦ (xj a).1) = Xj_set := by
      ext z; simp only [Set.mem_range]; constructor
      · rintro ⟨a, rfl⟩; exact (e.symm a).2
      · intro hz
        exact ⟨e ⟨z, hz⟩, congrArg Subtype.val (Equiv.symm_apply_apply e ⟨z, hz⟩)⟩
    have hxj_inj : Function.Injective xj := fun a b hab ↦
      e.symm.injective (Subtype.ext (congrArg (fun u : ↥(Ω_patch j ∩ Ω) ↦ u.1) hab))
    have hfill_j_le :
        Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω) ≤ C_h * h := by
      rw [hxj_range]; exact hcov.patch_fillDistance_le j hne_j
    have hcone_scale : C₀ * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω) ≤
        C_r * h := by
      calc C₀ * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω)
          ≤ C₀ * (C_h * h) := mul_le_mul_of_nonneg_left hfill_j_le hC₀_pos.le
        _ = (C₀ * C_h) * h := by ring
        _ ≤ C_r * h := mul_le_mul_of_nonneg_right hCr_ge hh_nonneg
    have hrho_scale : 2 * C₂ * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω) ≤
        ρ₀ := by
      have h1 : 2 * C₂ * C_h * h ≤ ρ₀ := by
        have hmul := mul_le_mul_of_nonneg_left hh_le (by positivity : (0 : ℝ) ≤ 2 * C₂ * C_h)
        rwa [mul_div_cancel₀ _ (by positivity : (2 * C₂ * C_h : ℝ) ≠ 0)] at hmul
      calc 2 * C₂ * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω)
          ≤ 2 * C₂ * (C_h * h) := mul_le_mul_of_nonneg_left hfill_j_le (by positivity)
        _ = 2 * C₂ * C_h * h := by ring
        _ ≤ ρ₀ := h1
    have hloc_bound := abs_sub_patch_kolmogorov_rbfInterp_le k hν Set.inter_subset_right
      (hcov.patch_bounded j) hCh_pos hh_nonneg (hcov.patch_cone j hne_j) hΦ hΦ_hold
      xj hxj_inj hfill_j_le hcone_scale hrho_scale f ⟨y.1, hy_patch, y.2⟩
    have hI_eq := hI_loc j hne_j xj hxj_range hxj_inj ⟨y.1, hy_patch, y.2⟩
    rw [← hI_eq, ← hC_eq] at hloc_bound
    exact hloc_bound
  set B : ℝ := C * Real.sqrt M * h ^ ((k : ℝ) + ν / 2) * ‖f‖
  have hB_nonneg : 0 ≤ B := by
    have hM_nn : 0 ≤ M := hΦ_hold.2.1
    positivity
  have hsum_w : ∑ j : ι_P, w j y.1 = 1 := hw.sum_eq_one y.1 y.2
  have hdiff_id : f y - pumInterpolant w I_loc y.1 =
      ∑ j : ι_P, w j y.1 * (f y - I_loc j y.1) := by
    simp_rw [pumInterpolant_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w, one_mul]
  rw [hdiff_id]
  calc |∑ j : ι_P, w j y.1 * (f y - I_loc j y.1)|
      ≤ ∑ j : ι_P, |w j y.1 * (f y - I_loc j y.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι_P, w j y.1 * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw.nonneg j y.1)]
        by_cases hwj : w j y.1 = 0
        · simp [hwj]
        · exact mul_le_mul_of_nonneg_left (hpatch_err j hwj) (hw.nonneg j y.1)
    _ = (∑ j : ι_P, w j y.1) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [hsum_w, one_mul]

/-- **Qualitative $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$ PUM Error Bound**: specialization of
`exists_pumInterpolant_error_le_holderC2k` to `MemHolderC2k k ν Φ`. -/
theorem exists_pumInterpolant_error_of_memHolderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι_X : Type*} [Finite ι_X] (x : ι_X → Ω)
    {ι_P : Type*} [Fintype ι_P]
    {Ω_patch : ι_P → Set (EuclideanSpace ℝ (Fin n))}
    {K : ℕ} {C_r θ C_h : ℝ}
    (hcov : RegularCovering Ω (Set.range fun i ↦ (x i).1) Ω_patch K C_r θ C_h)
    {w : ι_P → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsPartitionOfUnityOn Ω Ω_patch w)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)))
    (hΦ_mem : MemHolderC2k k ν Φ)
    (hCr_ge : (exists_conePowerFunction_le_holderC2k.{0, 0} n k hΦ_mem.choose_spec.choose_spec.1
      hcov.θ_mem).choose * C_h ≤ C_r) :
    let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
      hΦ.posSemidef.submatrix Subtype.val
    let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    ∃ h₀ > 0, ∃ C_Φ > 0,
      Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω ≤ h₀ →
      ∀ (f : hk.KolmogorovSpace)
        (I_loc : ι_P → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j : ι_P, ∀ _hj : (Ω_patch j ∩ Ω).Nonempty,
          ∀ {ι_j : Type} [Fintype ι_j] [Nonempty ι_j] [DecidableEq ι_j]
            (xj : ι_j → ↥(Ω_patch j ∩ Ω)),
            Set.range (fun i ↦ (xj i).1) =
              (Set.range fun i ↦ (x i).1) ∩ Ω_patch j →
            Function.Injective xj →
            let hkj : Matrix.PosSemidef
                (fun a b : ↥(Ω_patch j ∩ Ω) ↦ Φ (a.1 - b.1)) :=
              hΦ.posSemidef.submatrix Subtype.val
            let _ : RKHS ℝ hkj.KolmogorovSpace ↥(Ω_patch j ∩ Ω) ℝ := hkj.rkhs
            ∀ z : ↥(Ω_patch j ∩ Ω),
              I_loc j z.1 =
                RKHS.kernelInterpolant hkj.KolmogorovSpace xj
                  (fun i ↦ f ⟨(xj i).1, (xj i).2.2⟩) z) →
        ∀ y : Ω,
          |f y - pumInterpolant w I_loc y.1| ≤
            C_Φ * (Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω) ^ ((k : ℝ) + ν / 2) *
              ‖f‖ := by
  intro hk _
  obtain ⟨M, ρ₀, hΦ_hold⟩ := hΦ_mem
  obtain ⟨C, hC, hmain⟩ := exists_pumInterpolant_error_le_holderC2k k hΦ_hold.1 x hcov hCr_ge hw
  obtain ⟨h₀, hh₀, herr⟩ := hmain hΦ hΦ_hold
  refine ⟨h₀, hh₀, C * Real.sqrt M + 1, by positivity, fun hh f I_loc hI_loc y ↦ ?_⟩
  refine (herr hh f I_loc hI_loc y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) _)
  linarith

end Papers.arxiv_2501_09381
