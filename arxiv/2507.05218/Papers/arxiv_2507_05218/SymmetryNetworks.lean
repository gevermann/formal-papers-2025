module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2507_05218.MeshArchitecture
public import Papers.arxiv_2507_05218.StencilSymmetries

/-!
# Symmetry-Enforcing Operators and Neural Networks for 3D VOF-ML

This module formalizes the symmetry-enforcing flux operators, geometric flux preservation theorems,
and equal-depth neural network architectures from Section 3.1.1 of Moreno Pintore and Bruno Després,
*A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction*
(`arXiv:2507.05218v1`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Symmetry operators**: `symmetrizeFlux`, `symmetrizeFlux_smul`,
  `symmetrizeFlux_eq_self_of_invariant`, `symmetrizeFlux_symmetrizeFlux`,
  `symmetrizeFlux_mem_Icc`, `fluidSwitch`, `fluidSwitch_fluidSwitch`, `fluidSwitch_involutive`,
  `smul_fluidSwitch`, `fluidSwitch_mem_Icc`, `stencilEquivVec_one_sub_eq_fluidSwitch`,
  `stencilEquivVec_geometricStencil_compl`, `additiveFlux`, `additiveFlux_add_fluidSwitch`,
  `additiveFlux_eq_self_of_additive`, `additiveFlux_additiveFlux`, `additiveFlux_mem_Icc`,
  `combinedSymmFlux`, `combinedSymmFlux_comm`, `combinedSymmFlux_smul`,
  `combinedSymmFlux_add_fluidSwitch`, `combinedSymmFlux_eq_self_of_invariant_additive`,
  `combinedSymmFlux_combinedSymmFlux`, `combinedSymmFlux_mem_Icc`.
- **Geometric stencil symmetry & exact flux bridges**: `symmetrizeFlux_geometricStencil_smul`,
  `combinedSymmFlux_geometricStencil_smul`, `combinedSymmFlux_geometricStencil_add_compl`,
  `exactGeometricFluxX_geometricStencil_symmetrize`,
  `exactGeometricFluxX_geometricStencil_combinedSymm`,
  `exists_exactGeometricFluxX_geometricStencil_combinedSymm_witness`.
- **Equal-depth `NeuralNetwork.ANN` realizations**: `stencilLiftPerm`, `stencilLiftMatrix`,
  `mulVec_stencilLiftMatrix`, `permuteBranchANN`, `realizeAt_permuteBranchANN`,
  `fluxPreservingEquivFin8`, `symmetrizedANN`, `realizeAt_symmetrizedANN`, `switchInputWeight`,
  `switchInputBias`, `realize_switchInputANN`, `negBiasOneANN`, `switchedComplementANN`,
  `realizeAt_switchedComplementANN`, `additiveANN`, `realizeAt_additiveANN`, `combinedSymmANN`,
  `inDim_combinedSymmANN`, `outDim_combinedSymmANN`, `length_combinedSymmANN`,
  `hasPosDims_combinedSymmANN`, `realizeAt_combinedSymmANN`, `realizeAt_combinedSymmANN_smul`,
  `realizeAt_combinedSymmANN_add_fluidSwitch`, `realizeAt_combinedSymmANN_mem_Icc`,
  `realizeAt_combinedSymmANN_relu`.
- **Concrete 5-layer VOF-ML instantiation**: `sampleCombinedVofmlANN`,
  `sampleCombinedVofmlANN_spec`, `realizeAt_sampleCombinedVofmlANN_relu`,
  `sampleCombinedVofmlANN_symm_and_additive`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`, Section 3.1.1):

- `\label{sec:constraints}`, `\label{eq:net_perm}`, `\label{lem:lem1}`: `symmetrizeFlux`,
  `symmetrizeFlux_smul`, `symmetrizeFlux_eq_self_of_invariant`, `symmetrizeFlux_symmetrizeFlux`,
  `exactGeometricFluxX_geometricStencil_symmetrize`, `symmetrizedANN`, `realizeAt_symmetrizedANN`.
- `\label{eq:net_switch}`, `\label{lem:lem2}`, equation (3.4): `fluidSwitch`, `smul_fluidSwitch`,
  `additiveFlux`, `additiveFlux_add_fluidSwitch`, `combinedSymmFlux`, `combinedSymmFlux_comm`,
  `combinedSymmFlux_smul`, `combinedSymmFlux_add_fluidSwitch`,
  `exactGeometricFluxX_geometricStencil_combinedSymm`, `additiveANN`, `realizeAt_additiveANN`,
  `combinedSymmANN`, `realizeAt_combinedSymmANN`, `realizeAt_combinedSymmANN_relu`,
  `sampleCombinedVofmlANN`, `sampleCombinedVofmlANN_spec`,
  `sampleCombinedVofmlANN_symm_and_additive`.

## Formalization notes

- In the proof of Lemma 3.2 (`main.tex`, line 754), `M(M\mathbf{x}, \beta)` is written for
  `(M(M\mathbf{x}), \beta)`.
- In equation (3.4) (`main.tex`, line 766), `\label{eq:net_switch}` duplicates the earlier label
  on equation (3.3) (line 737).
- In Section 2.2 (`main.tex`, line 377), `\alpha : \mathbb{R}^{m^3+1} \times \mathbb{R} \to
  \mathbb{R}` is written for the flux function taking `(\mathbf{x}, \beta) \in \mathbb{R}^{m^3}
  \times \mathbb{R}`.
-/

public section

namespace Papers.arxiv_2507_05218

open EuclideanGeometry
open scoped Pointwise

/-! ### 1. Symmetry-Enforcing Operators `α̂`, `M`, `ᾱ`, and `α̃` -/

section SymmetryOperators

/-- Symmetry-averaged flux predictor `α̂(x, β) = (1/8) ∑_{σ ∈ S_=} α(σ • x, β)`. -/
noncomputable def symmetrizeFlux {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑ σ : fluxPreservingSubgroup, f ((σ : CubeSymmetry) • x) β

lemma symmetrizeFlux_def {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    symmetrizeFlux f x β =
      (1 / 8 : ℝ) * ∑ σ : fluxPreservingSubgroup, f ((σ : CubeSymmetry) • x) β := by rfl

/-- Averaging over `fluxPreservingSubgroup` (`S_=`) enforces exact invariance under every
`σ ∈ fluxPreservingSubgroup`. -/
@[simp, grind =]
theorem symmetrizeFlux_smul {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    {σ : CubeSymmetry} (hσ : σ ∈ fluxPreservingSubgroup) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    symmetrizeFlux f (σ • x) β = symmetrizeFlux f x β := by
  let σ₀ : fluxPreservingSubgroup := ⟨σ, hσ⟩
  rw [symmetrizeFlux_def, symmetrizeFlux_def]; congr 1
  have hterm : ∀ τ : fluxPreservingSubgroup,
      f ((τ : CubeSymmetry) • (σ • x)) β =
        f (((τ * σ₀ : fluxPreservingSubgroup) : CubeSymmetry) • x) β :=
    fun τ ↦ by rw [← mul_smul]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight σ₀)
    fun τ : fluxPreservingSubgroup ↦ f ((τ : CubeSymmetry) • x) β

/-- If `f` is already `fluxPreservingSubgroup`-invariant, `symmetrizeFlux f = f`. -/
theorem symmetrizeFlux_eq_self_of_invariant {n : ℕ} {f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ}
    (hinv : ∀ σ ∈ fluxPreservingSubgroup, ∀ y γ, f (σ • y) γ = f y γ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    symmetrizeFlux f x β = f x β := by
  rw [symmetrizeFlux_def]
  have hsum : ∑ σ : fluxPreservingSubgroup, f ((σ : CubeSymmetry) • x) β =
      ∑ _ : fluxPreservingSubgroup, f x β := Finset.sum_congr rfl fun σ _ ↦ hinv σ.1 σ.2 x β
  rw [hsum, Finset.sum_const, Finset.card_univ, card_fluxPreservingSubgroup, nsmul_eq_mul]; ring

/-- `symmetrizeFlux` is idempotent. -/
@[simp, grind =]
theorem symmetrizeFlux_symmetrizeFlux {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) :
    symmetrizeFlux (symmetrizeFlux f) = symmetrizeFlux f := by
  funext x β
  exact symmetrizeFlux_eq_self_of_invariant (fun _ hσ y γ ↦ symmetrizeFlux_smul f hσ y γ) x β

/-- `symmetrizeFlux` preserves the `[0, 1]` interval. -/
theorem symmetrizeFlux_mem_Icc {n : ℕ} {f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ}
    {x : Fin (n ^ 3) → ℝ} {β : ℝ}
    (hmem : ∀ σ ∈ fluxPreservingSubgroup, f (σ • x) β ∈ Set.Icc 0 1) :
    symmetrizeFlux f x β ∈ Set.Icc 0 1 := by
  rw [symmetrizeFlux_def, Set.mem_Icc]
  have h0 : 0 ≤ ∑ σ : fluxPreservingSubgroup, f ((σ : CubeSymmetry) • x) β :=
    Finset.sum_nonneg fun σ _ ↦ (hmem σ.1 σ.2).1
  have h1 : ∑ σ : fluxPreservingSubgroup, f ((σ : CubeSymmetry) • x) β ≤ 8 :=
    (Finset.sum_le_sum fun σ _ ↦ (hmem σ.1 σ.2).2).trans
      (by simp [card_fluxPreservingSubgroup])
  exact ⟨by positivity, by linarith⟩

/-- Fluid-switching operator `M(x) = (1 - x_i)_i` complementing volume fractions of fluid A and
fluid B. -/
noncomputable def fluidSwitch {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ := fun i ↦ 1 - x i

lemma fluidSwitch_def {k : ℕ} (x : Fin k → ℝ) : fluidSwitch x = fun i ↦ 1 - x i := by rfl

@[simp, grind =] lemma fluidSwitch_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    fluidSwitch x i = 1 - x i := by rfl

/-- `fluidSwitch` is an involution: `M(M(x)) = x`. -/
@[simp, grind =] theorem fluidSwitch_fluidSwitch {k : ℕ} (x : Fin k → ℝ) :
    fluidSwitch (fluidSwitch x) = x := by funext i; simp

theorem fluidSwitch_involutive (k : ℕ) : Function.Involutive (fluidSwitch (k := k)) :=
  fluidSwitch_fluidSwitch

/-- `fluidSwitch` commutes with every cubic symmetry `g : CubeSymmetry` on `Fin (n ^ 3) → ℝ`. -/
@[simp, grind =] theorem smul_fluidSwitch {n : ℕ} (g : CubeSymmetry) (x : Fin (n ^ 3) → ℝ) :
    g • fluidSwitch x = fluidSwitch (g • x) := by
  funext idx
  rw [smul_stencilVec_apply, fluidSwitch_apply, fluidSwitch_apply, smul_stencilVec_apply]

/-- `fluidSwitch` preserves `[0, 1]`-valued volume fractions. -/
theorem fluidSwitch_mem_Icc {k : ℕ} {x : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∀ i, fluidSwitch x i ∈ Set.Icc 0 1 := fun i ↦ by
  have hi := hx i; rw [Set.mem_Icc, fluidSwitch_apply]
  exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

/-- Flattening a pointwise complementary stencil `1 - S` equals `fluidSwitch (stencilEquivVec n S)`.
-/
theorem stencilEquivVec_one_sub_eq_fluidSwitch (n : ℕ) (S : Stencil3D n) :
    stencilEquivVec n (fun i j k ↦ 1 - S i j k) = fluidSwitch (stencilEquivVec n S) := by
  funext idx; rw [stencilEquivVec_one_sub, fluidSwitch_apply]

/-- Complementing a measurable fluid region `A` applies `fluidSwitch` to its flattened geometric
stencil vector. -/
theorem stencilEquivVec_geometricStencil_compl {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    stencilEquivVec n (geometricStencil n R Aᶜ) =
      fluidSwitch (stencilEquivVec n (geometricStencil n R A)) := by
  funext idx
  rw [fluidSwitch_apply, stencilEquivVec_def, stencilEquivVec_def]
  have hadd := geometricStencil_add_compl hn hR hA ((stencilFin3Equiv n).symm idx).1
    ((stencilFin3Equiv n).symm idx).2.1 ((stencilFin3Equiv n).symm idx).2.2
  linarith

/-- Fluid-switch additive symmetrization `ᾱ(x, β) = (1/2) α(x, β) + (1/2) (1 - α(M(x), β))`. -/
noncomputable def additiveFlux {k : ℕ} (f : (Fin k → ℝ) → ℝ → ℝ) (x : Fin k → ℝ) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f x β + (1 / 2 : ℝ) * (1 - f (fluidSwitch x) β)

lemma additiveFlux_def {k : ℕ} (f : (Fin k → ℝ) → ℝ → ℝ) (x : Fin k → ℝ) (β : ℝ) :
    additiveFlux f x β = (1 / 2 : ℝ) * f x β + (1 / 2 : ℝ) * (1 - f (fluidSwitch x) β) := by rfl

/-- Additivity of `additiveFlux` under fluid switching: `ᾱ(x, β) + ᾱ(M(x), β) = 1`. -/
@[simp, grind =] theorem additiveFlux_add_fluidSwitch {k : ℕ} (f : (Fin k → ℝ) → ℝ → ℝ)
    (x : Fin k → ℝ) (β : ℝ) :
    additiveFlux f x β + additiveFlux f (fluidSwitch x) β = 1 := by
  rw [additiveFlux_def, additiveFlux_def, fluidSwitch_fluidSwitch]; ring

/-- If `f` is already fluid-switch additive, `additiveFlux f = f`. -/
theorem additiveFlux_eq_self_of_additive {k : ℕ} {f : (Fin k → ℝ) → ℝ → ℝ}
    {x : Fin k → ℝ} {β : ℝ} (hadd : f x β + f (fluidSwitch x) β = 1) :
    additiveFlux f x β = f x β := by rw [additiveFlux_def]; linarith

/-- `additiveFlux` is idempotent. -/
@[simp, grind =] theorem additiveFlux_additiveFlux {k : ℕ} (f : (Fin k → ℝ) → ℝ → ℝ) :
    additiveFlux (additiveFlux f) = additiveFlux f := by
  funext x β; exact additiveFlux_eq_self_of_additive (additiveFlux_add_fluidSwitch f x β)

/-- `additiveFlux` preserves the `[0, 1]` interval. -/
theorem additiveFlux_mem_Icc {k : ℕ} {f : (Fin k → ℝ) → ℝ → ℝ}
    {x : Fin k → ℝ} {β : ℝ} (h1 : f x β ∈ Set.Icc 0 1) (h2 : f (fluidSwitch x) β ∈ Set.Icc 0 1) :
    additiveFlux f x β ∈ Set.Icc 0 1 := by
  rw [additiveFlux_def, Set.mem_Icc]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Combined symmetry- and additivity-enforcing flux predictor
`α̃(x, β) = additiveFlux (symmetrizeFlux f) x β`. -/
noncomputable def combinedSymmFlux {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) : ℝ :=
  additiveFlux (symmetrizeFlux f) x β

lemma combinedSymmFlux_def {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    combinedSymmFlux f x β = additiveFlux (symmetrizeFlux f) x β := by rfl

/-- `additiveFlux` and `symmetrizeFlux` commute:
`additiveFlux (symmetrizeFlux f) = symmetrizeFlux (additiveFlux f)`. -/
theorem combinedSymmFlux_comm {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) :
    additiveFlux (symmetrizeFlux f) = symmetrizeFlux (additiveFlux f) := by
  funext x β
  rw [additiveFlux_def, symmetrizeFlux_def, symmetrizeFlux_def, symmetrizeFlux_def]
  have hsw : ∀ σ : fluxPreservingSubgroup,
      f ((σ : CubeSymmetry) • fluidSwitch x) β = f (fluidSwitch ((σ : CubeSymmetry) • x)) β :=
    fun σ ↦ by rw [smul_fluidSwitch]
  simp_rw [hsw, additiveFlux_def, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, card_fluxPreservingSubgroup, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- `combinedSymmFlux` is invariant under every symmetry in `fluxPreservingSubgroup` (`S_=`). -/
@[simp, grind =] theorem combinedSymmFlux_smul {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    {σ : CubeSymmetry} (hσ : σ ∈ fluxPreservingSubgroup) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    combinedSymmFlux f (σ • x) β = combinedSymmFlux f x β := by
  rw [combinedSymmFlux_def, combinedSymmFlux_def, additiveFlux_def, additiveFlux_def,
    symmetrizeFlux_smul f hσ, ← smul_fluidSwitch, symmetrizeFlux_smul f hσ]

/-- `combinedSymmFlux` satisfies fluid-switch additivity: `α̃(x, β) + α̃(M(x), β) = 1`. -/
@[simp, grind =] theorem combinedSymmFlux_add_fluidSwitch {n : ℕ} (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    combinedSymmFlux f x β + combinedSymmFlux f (fluidSwitch x) β = 1 :=
  additiveFlux_add_fluidSwitch (symmetrizeFlux f) x β

/-- If `f` is both `fluxPreservingSubgroup`-invariant and fluid-switch additive,
`combinedSymmFlux f = f`. -/
theorem combinedSymmFlux_eq_self_of_invariant_additive {n : ℕ} {f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ}
    (hinv : ∀ σ ∈ fluxPreservingSubgroup, ∀ y γ, f (σ • y) γ = f y γ)
    (hadd : ∀ y γ, f y γ + f (fluidSwitch y) γ = 1)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    combinedSymmFlux f x β = f x β := by
  rw [combinedSymmFlux_def, additiveFlux_def, symmetrizeFlux_eq_self_of_invariant hinv,
    symmetrizeFlux_eq_self_of_invariant hinv]
  linarith [hadd x β]

/-- `combinedSymmFlux` is idempotent. -/
@[simp, grind =] theorem combinedSymmFlux_combinedSymmFlux {n : ℕ}
    (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) :
    combinedSymmFlux (combinedSymmFlux f) = combinedSymmFlux f := by
  funext x β
  exact combinedSymmFlux_eq_self_of_invariant_additive
    (fun _ hσ y γ ↦ combinedSymmFlux_smul f hσ y γ)
    (fun y γ ↦ combinedSymmFlux_add_fluidSwitch f y γ) x β

/-- `combinedSymmFlux` preserves the `[0, 1]` interval. -/
theorem combinedSymmFlux_mem_Icc {n : ℕ} {f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ}
    {x : Fin (n ^ 3) → ℝ} {β : ℝ}
    (h1 : ∀ σ ∈ fluxPreservingSubgroup, f (σ • x) β ∈ Set.Icc 0 1)
    (h2 : ∀ σ ∈ fluxPreservingSubgroup, f (σ • fluidSwitch x) β ∈ Set.Icc 0 1) :
    combinedSymmFlux f x β ∈ Set.Icc 0 1 :=
  additiveFlux_mem_Icc (symmetrizeFlux_mem_Icc h1) (symmetrizeFlux_mem_Icc h2)

end SymmetryOperators

/-! ### 2. Geometric Stencil Symmetry and Exact Flux Preservation -/

section GeometricFluxSymmetry

/-- For every predictor `f`, `symmetrizeFlux f` is invariant on flattened geometric stencils under
all symmetries in `fluxPreservingSubgroup`. -/
theorem symmetrizeFlux_geometricStencil_smul {n : ℕ} (hn : 0 < n) (R : ℝ)
    (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) {σ : CubeSymmetry} (hσ : σ ∈ fluxPreservingSubgroup)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) (β : ℝ) :
    symmetrizeFlux f (stencilEquivVec n (geometricStencil n R (σ • A))) β =
      symmetrizeFlux f (stencilEquivVec n (geometricStencil n R A)) β := by
  rw [stencilEquivVec_geometricStencil_smul hn σ hA, symmetrizeFlux_smul f hσ]

/-- For every predictor `f`, `combinedSymmFlux f` is invariant on flattened geometric stencils under
all symmetries in `fluxPreservingSubgroup`. -/
theorem combinedSymmFlux_geometricStencil_smul {n : ℕ} (hn : 0 < n) (R : ℝ)
    (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) {σ : CubeSymmetry} (hσ : σ ∈ fluxPreservingSubgroup)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) (β : ℝ) :
    combinedSymmFlux f (stencilEquivVec n (geometricStencil n R (σ • A))) β =
      combinedSymmFlux f (stencilEquivVec n (geometricStencil n R A)) β := by
  rw [stencilEquivVec_geometricStencil_smul hn σ hA, combinedSymmFlux_smul f hσ]

/-- For every predictor `f`, `combinedSymmFlux f` satisfies fluid-complement additivity on
flattened geometric stencils of measurable fluid regions. -/
theorem combinedSymmFlux_geometricStencil_add_compl {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) (f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) {A : Set (Fin 3 → ℝ)}
    (hA : MeasurableSet A) (β : ℝ) :
    combinedSymmFlux f (stencilEquivVec n (geometricStencil n R A)) β +
      combinedSymmFlux f (stencilEquivVec n (geometricStencil n R Aᶜ)) β = 1 := by
  rw [stencilEquivVec_geometricStencil_compl hn hR hA, combinedSymmFlux_add_fluidSwitch]

/-- If `f` agrees with `exactGeometricFluxX` on the `fluxPreservingSubgroup`-orbit of a measurable
region `A`, then `symmetrizeFlux f` reproduces `exactGeometricFluxX A β`. -/
theorem exactGeometricFluxX_geometricStencil_symmetrize {n : ℕ} (hn : 0 < n) (R : ℝ)
    {f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ} {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) {β : ℝ}
    (hf : ∀ σ ∈ fluxPreservingSubgroup,
      f (stencilEquivVec n (geometricStencil n R (σ • A))) β = exactGeometricFluxX (σ • A) β) :
    symmetrizeFlux f (stencilEquivVec n (geometricStencil n R A)) β =
      exactGeometricFluxX A β := by
  rw [symmetrizeFlux_def]
  have hsum : ∑ σ : fluxPreservingSubgroup,
      f ((σ : CubeSymmetry) • stencilEquivVec n (geometricStencil n R A)) β =
      ∑ _ : fluxPreservingSubgroup, exactGeometricFluxX A β := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← stencilEquivVec_geometricStencil_smul hn σ.1 hA, hf σ.1 σ.2,
      exactGeometricFluxX_smul σ.2 A β]
  rw [hsum, Finset.sum_const, Finset.card_univ, card_fluxPreservingSubgroup, nsmul_eq_mul]; ring

/-- If `f` agrees with `exactGeometricFluxX` on the `fluxPreservingSubgroup`-orbits of a measurable
region `A` and its complement `Aᶜ` for `β > 0`, then `combinedSymmFlux f` reproduces
`exactGeometricFluxX A β`. -/
theorem exactGeometricFluxX_geometricStencil_combinedSymm {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) {f : (Fin (n ^ 3) → ℝ) → ℝ → ℝ} {A : Set (Fin 3 → ℝ)}
    (hA : MeasurableSet A) {β : ℝ} (hβ : 0 < β)
    (hf : ∀ σ ∈ fluxPreservingSubgroup,
      f (stencilEquivVec n (geometricStencil n R (σ • A))) β = exactGeometricFluxX (σ • A) β)
    (hf_compl : ∀ σ ∈ fluxPreservingSubgroup,
      f (stencilEquivVec n (geometricStencil n R (σ • Aᶜ))) β =
        exactGeometricFluxX (σ • Aᶜ) β) :
    combinedSymmFlux f (stencilEquivVec n (geometricStencil n R A)) β =
      exactGeometricFluxX A β := by
  have hA' := exactGeometricFluxX_geometricStencil_symmetrize hn R hA hf
  have hAc := exactGeometricFluxX_geometricStencil_symmetrize hn R hA.compl hf_compl
  have hadd := exactGeometricFluxX_add_compl hA hβ
  rw [combinedSymmFlux_def, additiveFlux_def, hA',
    ← stencilEquivVec_geometricStencil_compl hn hR hA, hAc]
  linarith

/-- Non-vacuity witness: on the half-space interface `A = {p : Fin 3 → ℝ | 0 < p 0}` with
`n = 3`, `R = 1/2`, and `β = 1/4`, there exists an affine predictor `f` matching
`exactGeometricFluxX` on the `fluxPreservingSubgroup`-orbits of `A` and `Aᶜ` and satisfying
`combinedSymmFlux f (stencilEquivVec 3 (geometricStencil 3 (1 / 2) A)) (1 / 4) = 1`. -/
theorem exists_exactGeometricFluxX_geometricStencil_combinedSymm_witness :
    let A : Set (Fin 3 → ℝ) := {p : Fin 3 → ℝ | 0 < p 0}
    ∃ f : (Fin (3 ^ 3) → ℝ) → ℝ → ℝ,
      MeasurableSet A ∧
      (∀ σ ∈ fluxPreservingSubgroup,
        f (stencilEquivVec 3 (geometricStencil 3 (1 / 2) (σ • A))) (1 / 4) =
          exactGeometricFluxX (σ • A) (1 / 4)) ∧
      (∀ σ ∈ fluxPreservingSubgroup,
        f (stencilEquivVec 3 (geometricStencil 3 (1 / 2) (σ • Aᶜ))) (1 / 4) =
          exactGeometricFluxX (σ • Aᶜ) (1 / 4)) ∧
      combinedSymmFlux f (stencilEquivVec 3 (geometricStencil 3 (1 / 2) A)) (1 / 4) = 1 := by
  let A : Set (Fin 3 → ℝ) := {p : Fin 3 → ℝ | 0 < p 0}
  let f : (Fin (3 ^ 3) → ℝ) → ℝ → ℝ := fun x _ ↦ 1 - x (stencilFin3Equiv 3 (0, 0, 0))
  have hA : MeasurableSet A := measurableSet_Ioi.preimage (continuous_apply 0).measurable
  have hσ_mem : ∀ {σ : CubeSymmetry} (hσ : σ ∈ fluxPreservingSubgroup) (p : Fin 3 → ℝ),
      (σ⁻¹ • p) 0 = p 0 := fun {σ} hσ p ↦ by
    have hinv := (mem_fluxPreservingSubgroup_iff σ⁻¹).mp (fluxPreservingSubgroup.inv_mem hσ)
    have hp0 : (σ⁻¹).perm⁻¹ 0 = 0 := by
      rw [SignedPerm.inv_perm, inv_inv]; exact ((mem_fluxPreservingSubgroup_iff σ).mp hσ).1
    rw [smul_R3_apply, hinv.2, hp0]; simp
  have hsmul_A : ∀ {σ : CubeSymmetry}, σ ∈ fluxPreservingSubgroup → σ • A = A := fun hσ ↦ by
    ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [Set.mem_ofPred_eq, hσ_mem hσ p, A]
  have hsmul_Ac : ∀ {σ : CubeSymmetry}, σ ∈ fluxPreservingSubgroup → σ • Aᶜ = Aᶜ := fun hσ ↦ by
    ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hσ_mem hσ p, A]
  have hcell_disj : stencilCell 3 (1 / 2) ![0, 0, 0] ∩ A = ∅ := by
    ext p; simp only [Set.mem_inter_iff, mem_stencilCell_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and, A]
    intro hp h0; have hp0 := (hp 0).2; norm_num at hp0; linarith
  have hcell_sub : stencilCell 3 (1 / 2) ![0, 0, 0] ∩ Aᶜ = stencilCell 3 (1 / 2) ![0, 0, 0] := by
    ext p; simp only [Set.mem_inter_iff, mem_stencilCell_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      and_iff_left_iff_imp, A]
    intro hp; have hp0 := (hp 0).2; norm_num at hp0; linarith
  have hpos_step : 0 < MeasureTheory.volume (stencilCell 3 (1 / 2) ![0, 0, 0]) := by
    rw [volume_stencilCell (by decide) (by norm_num)]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have htop_step : MeasureTheory.volume (stencilCell 3 (1 / 2) ![0, 0, 0]) ≠ ⊤ := by
    rw [volume_stencilCell (by decide) (by norm_num)]; exact ENNReal.ofReal_ne_top
  have hG0 : geometricStencil 3 (1 / 2) A 0 0 0 = 0 := by
    rw [geometricStencil_apply, cellVolumeFraction_indicator_eq hA, hcell_disj]
    simp [MeasureTheory.Measure.real_def]
  have hGc0 : geometricStencil 3 (1 / 2) Aᶜ 0 0 0 = 1 := by
    rw [geometricStencil_apply, cellVolumeFraction_indicator_eq hA.compl, hcell_sub]
    have hvol := ENNReal.toReal_pos hpos_step.ne' htop_step
    rw [MeasureTheory.Measure.real_def]; exact inv_mul_cancel₀ hvol.ne'
  have hslab_sub : A ∩ outgoingSlabX (1 / 4) = outgoingSlabX (1 / 4) := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_outgoingSlabX_iff, A]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩
  have hfluxA : exactGeometricFluxX A (1 / 4) = 1 := by
    rw [exactGeometricFluxX_of_pos _ (by norm_num), hslab_sub, volume_outgoingSlabX,
      ENNReal.toReal_ofReal (by norm_num), div_self (by norm_num)]
  have hfluxAc : exactGeometricFluxX Aᶜ (1 / 4) = 0 := by
    have hadd := exactGeometricFluxX_add_compl hA (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hf : ∀ σ ∈ fluxPreservingSubgroup,
      f (stencilEquivVec 3 (geometricStencil 3 (1 / 2) (σ • A))) (1 / 4) =
        exactGeometricFluxX (σ • A) (1 / 4) := fun σ hσ ↦ by
    rw [hsmul_A hσ, hfluxA]; dsimp only [f]; rw [stencilEquivVec_apply, hG0, sub_zero]
  have hfc : ∀ σ ∈ fluxPreservingSubgroup,
      f (stencilEquivVec 3 (geometricStencil 3 (1 / 2) (σ • Aᶜ))) (1 / 4) =
        exactGeometricFluxX (σ • Aᶜ) (1 / 4) := fun σ hσ ↦ by
    rw [hsmul_Ac hσ, hfluxAc]; dsimp only [f]; rw [stencilEquivVec_apply, hGc0, sub_self]
  refine ⟨f, hA, hf, hfc, ?_⟩
  rw [exactGeometricFluxX_geometricStencil_combinedSymm (by decide) (by norm_num) hA
    (by norm_num) hf hfc, hfluxA]

end GeometricFluxSymmetry

/-! ### 3. Exact `NeuralNetwork.ANN` Architectural Realizations -/

section ArchitecturalRealizations

/-- Permutation of `Fin (n ^ 3 + 1)` applying `stencilVecPerm n g` to the `n ^ 3` stencil
coordinates and fixing the trailing Courant-number coordinate `Fin.last (n ^ 3)`. -/
noncomputable def stencilLiftPerm (n : ℕ) (g : CubeSymmetry) : Equiv.Perm (Fin (n ^ 3 + 1)) where
  toFun := Fin.lastCases (Fin.last (n ^ 3)) (fun i ↦ Fin.castSucc (stencilVecPerm n g i))
  invFun := Fin.lastCases (Fin.last (n ^ 3)) (fun i ↦ Fin.castSucc ((stencilVecPerm n g)⁻¹ i))
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

lemma stencilLiftPerm_last (n : ℕ) (g : CubeSymmetry) :
    stencilLiftPerm n g (Fin.last (n ^ 3)) = Fin.last (n ^ 3) := by
  simp [stencilLiftPerm]

lemma stencilLiftPerm_castSucc (n : ℕ) (g : CubeSymmetry) (i : Fin (n ^ 3)) :
    stencilLiftPerm n g i.castSucc = Fin.castSucc (stencilVecPerm n g i) := by
  simp [stencilLiftPerm]

lemma stencilLiftPerm_inv_last (n : ℕ) (g : CubeSymmetry) :
    (stencilLiftPerm n g)⁻¹ (Fin.last (n ^ 3)) = Fin.last (n ^ 3) := by
  rw [Equiv.Perm.inv_def]; simp [stencilLiftPerm]

lemma stencilLiftPerm_inv_castSucc (n : ℕ) (g : CubeSymmetry) (i : Fin (n ^ 3)) :
    (stencilLiftPerm n g)⁻¹ i.castSucc = Fin.castSucc ((stencilVecPerm n g)⁻¹ i) := by
  rw [Equiv.Perm.inv_def]; simp [stencilLiftPerm]

/-- Linear `(n ^ 3 + 1) × (n ^ 3 + 1)` permutation matrix lifting `g • ·` on `Fin (n ^ 3) → ℝ`
to `(x, β) ↦ (g • x, β)` on `Fin.snoc x β`. -/
noncomputable def stencilLiftMatrix (n : ℕ) (g : CubeSymmetry) :
    Matrix (Fin (n ^ 3 + 1)) (Fin (n ^ 3 + 1)) ℝ :=
  Matrix.of fun i j ↦ if (stencilLiftPerm n g)⁻¹ i = j then 1 else 0

lemma stencilLiftMatrix_def (n : ℕ) (g : CubeSymmetry) :
    stencilLiftMatrix n g =
      Matrix.of fun i j ↦ if (stencilLiftPerm n g)⁻¹ i = j then 1 else 0 := by rfl

@[simp, grind =] lemma stencilLiftMatrix_apply (n : ℕ) (g : CubeSymmetry)
    (i j : Fin (n ^ 3 + 1)) :
    stencilLiftMatrix n g i j = if (stencilLiftPerm n g)⁻¹ i = j then 1 else 0 := by rfl

@[simp, grind =]
theorem mulVec_stencilLiftMatrix (n : ℕ) (g : CubeSymmetry) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (stencilLiftMatrix n g).mulVec (Fin.snoc x β) = Fin.snoc (g • x) β := by
  funext i; rw [Matrix.mulVec, dotProduct]
  have hsingle : (∑ j : Fin (n ^ 3 + 1),
      (if (stencilLiftPerm n g)⁻¹ i = j then (1 : ℝ) else 0) *
        (Fin.snoc (α := fun _ ↦ ℝ) x β j)) =
      (Fin.snoc (α := fun _ ↦ ℝ) x β ((stencilLiftPerm n g)⁻¹ i)) := by
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  change (∑ j : Fin (n ^ 3 + 1),
    stencilLiftMatrix n g i j * (Fin.snoc (α := fun _ ↦ ℝ) x β j)) = _
  simp_rw [stencilLiftMatrix_apply]; rw [hsingle]
  induction i using Fin.lastCases with
  | last => rw [stencilLiftPerm_inv_last, Fin.snoc_last, Fin.snoc_last]
  | cast k => rw [stencilLiftPerm_inv_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      smul_stencilVec_apply]

private lemma realizeAt_eq_of_eq {Φ Ψ : NeuralNetwork.ANN} (h : Φ = Ψ) (ρ : ℝ → ℝ)
    {m k : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = k) (x : Fin m → ℝ) :
    Φ.realizeAt ρ hin hout x = Ψ.realizeAt ρ (h ▸ hin) (h ▸ hout) x := by
  subst h; rfl

private lemma realizeAt_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (a : ℝ → ℝ)
    (hin : (NeuralNetwork.ANN.matrixANN W).inDim = n)
    (hout : (NeuralNetwork.ANN.matrixANN W).outDim = m) (x : Fin n → ℝ) :
    (NeuralNetwork.ANN.matrixANN W).realizeAt a hin hout x = W.mulVec x :=
  (NeuralNetwork.ANN.realizeAt_rfl (NeuralNetwork.ANN.matrixANN W) a x).trans
    (NeuralNetwork.ANN.realize_matrixANN W a x)

private lemma realizeAt_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (a : ℝ → ℝ) (hin : (NeuralNetwork.ANN.affineANN W B).inDim = n)
    (hout : (NeuralNetwork.ANN.affineANN W B).outDim = m) (x : Fin n → ℝ) :
    (NeuralNetwork.ANN.affineANN W B).realizeAt a hin hout x = W.mulVec x + B :=
  (NeuralNetwork.ANN.realizeAt_rfl (NeuralNetwork.ANN.affineANN W B) a x).trans
    (NeuralNetwork.ANN.realize_affineANN W B a x)

private lemma realizeAt_linearCombSameLength {n : ℕ} (L dOut dIn : ℕ)
    (Φ : Fin n → NeuralNetwork.ANN) (hL : ∀ i, (Φ i).length = L)
    (hin : ∀ i, (Φ i).inDim = dIn) (hout : ∀ i, (Φ i).outDim = dOut) (c : Fin n → ℝ)
    (a : ℝ → ℝ)
    (hinS : (NeuralNetwork.ANN.linearCombSameLength L dOut dIn Φ hL hin hout c).inDim = dIn)
    (houtS : (NeuralNetwork.ANN.linearCombSameLength L dOut dIn Φ hL hin hout c).outDim = dOut)
    (x : Fin dIn → ℝ) :
    (NeuralNetwork.ANN.linearCombSameLength L dOut dIn Φ hL hin hout c).realizeAt a hinS houtS x =
      ∑ i, c i • (Φ i).realizeAt a (hin i) (hout i) x :=
  (NeuralNetwork.ANN.realizeAt_rfl
    (NeuralNetwork.ANN.linearCombSameLength L dOut dIn Φ hL hin hout c) a x).trans
    (NeuralNetwork.ANN.realize_linearCombSameLength L dOut dIn Φ hL hin hout c a x)

/-- Precomposition of `Φ` (`Φ.inDim = n ^ 3 + 1`) with the linear permutation layer
`stencilLiftMatrix n g`, preserving `inDim`, `outDim`, and exact depth `Φ.length`. -/
noncomputable def permuteBranchANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (g : CubeSymmetry) : NeuralNetwork.ANN :=
  Φ.comp (NeuralNetwork.ANN.matrixANN (stencilLiftMatrix n g))
    (by rw [NeuralNetwork.ANN.outDim_matrixANN, hin])

lemma permuteBranchANN_def {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (g : CubeSymmetry) :
    permuteBranchANN Φ hin g =
      Φ.comp (NeuralNetwork.ANN.matrixANN (stencilLiftMatrix n g))
        (by rw [NeuralNetwork.ANN.outDim_matrixANN, hin]) := by rfl

@[simp, grind =] lemma inDim_permuteBranchANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (g : CubeSymmetry) :
    (permuteBranchANN Φ hin g).inDim = n ^ 3 + 1 := by
  rw [permuteBranchANN_def, NeuralNetwork.ANN.inDim_comp, NeuralNetwork.ANN.inDim_matrixANN]
@[simp, grind =] lemma outDim_permuteBranchANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (g : CubeSymmetry) :
    (permuteBranchANN Φ hin g).outDim = Φ.outDim := by
  rw [permuteBranchANN_def, NeuralNetwork.ANN.outDim_comp]
@[simp, grind =] lemma length_permuteBranchANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (g : CubeSymmetry) :
    (permuteBranchANN Φ hin g).length = Φ.length := by
  have h1 := Φ.one_le_length
  rw [permuteBranchANN_def, NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]
  omega

theorem hasPosDims_permuteBranchANN {n : ℕ} {Φ : NeuralNetwork.ANN}
    (hin : Φ.inDim = n ^ 3 + 1) (g : CubeSymmetry) (hpos : Φ.HasPosDims) :
    (permuteBranchANN Φ hin g).HasPosDims :=
  NeuralNetwork.ANN.hasPosDims_comp _ hpos
    ((NeuralNetwork.ANN.hasPosDims_matrixANN _).mpr ⟨Nat.succ_pos _, Nat.succ_pos _⟩)

@[simp, grind =]
theorem realizeAt_permuteBranchANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) {m : ℕ} (hout : Φ.outDim = m) (g : CubeSymmetry)
    (ρ : ℝ → ℝ) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (permuteBranchANN Φ hin g).realizeAt ρ (inDim_permuteBranchANN Φ hin g)
        ((outDim_permuteBranchANN Φ hin g).trans hout) (Fin.snoc x β) =
      Φ.realizeAt ρ hin hout (Fin.snoc (g • x) β) := by
  rw [realizeAt_eq_of_eq (permuteBranchANN_def Φ hin g),
    NeuralNetwork.ANN.realizeAt_comp _ _ _ ρ
      (NeuralNetwork.ANN.inDim_matrixANN _) (NeuralNetwork.ANN.outDim_matrixANN _) hin hout,
    realizeAt_matrixANN, mulVec_stencilLiftMatrix]

/-- Explicit 8-element indexing equivalence `fluxPreservingSubgroup ≃ Fin 8` via
`DihedralGroup 4`. -/
noncomputable def fluxPreservingEquivFin8 : fluxPreservingSubgroup ≃ Fin 8 :=
  fluxPreservingSubgroupMulEquivDihedral.toEquiv.trans
    (DihedralGroup.equivSum.trans
      ((Equiv.sumCongr (ZMod.finEquiv 4).symm.toEquiv (ZMod.finEquiv 4).symm.toEquiv).trans
        (finSumFinEquiv.trans (finCongr (by decide : 4 + 4 = 8)))))

/-- Equal-depth `NeuralNetwork.ANN` realizing the `fluxPreservingSubgroup`-averaged predictor
`symmetrizeFlux` via `ANN.linearCombSameLength`. -/
noncomputable def symmetrizedANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.linearCombSameLength Φ.length 1 (n ^ 3 + 1)
    (fun j : Fin 8 ↦ permuteBranchANN Φ hin (fluxPreservingEquivFin8.symm j : CubeSymmetry))
    (fun _ ↦ length_permuteBranchANN Φ hin _)
    (fun _ ↦ inDim_permuteBranchANN Φ hin _)
    (fun _ ↦ (outDim_permuteBranchANN Φ hin _).trans hout)
    (fun _ ↦ (1 / 8 : ℝ))

lemma symmetrizedANN_def {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    symmetrizedANN Φ hin hout =
      NeuralNetwork.ANN.linearCombSameLength Φ.length 1 (n ^ 3 + 1)
        (fun j : Fin 8 ↦ permuteBranchANN Φ hin (fluxPreservingEquivFin8.symm j : CubeSymmetry))
        (fun _ ↦ length_permuteBranchANN Φ hin _)
        (fun _ ↦ inDim_permuteBranchANN Φ hin _)
        (fun _ ↦ (outDim_permuteBranchANN Φ hin _).trans hout)
        (fun _ ↦ (1 / 8 : ℝ)) := by rfl

@[simp, grind =] lemma inDim_symmetrizedANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    (symmetrizedANN Φ hin hout).inDim = n ^ 3 + 1 := by
  rw [symmetrizedANN_def]; rfl
@[simp, grind =] lemma outDim_symmetrizedANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    (symmetrizedANN Φ hin hout).outDim = 1 := by
  rw [symmetrizedANN_def]; rfl

@[simp, grind =] theorem length_symmetrizedANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    (symmetrizedANN Φ hin hout).length = Φ.length := by
  rw [symmetrizedANN_def,
    NeuralNetwork.ANN.length_linearCombSameLength _ _ _ _ _ _ _ Φ.one_le_length]

theorem hasPosDims_symmetrizedANN {n : ℕ} {Φ : NeuralNetwork.ANN}
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) (hpos : Φ.HasPosDims) :
    (symmetrizedANN Φ hin hout).HasPosDims := by
  rw [symmetrizedANN_def]
  exact NeuralNetwork.ANN.hasPosDims_sumSameLength _ _ _ _ _ _ _ (by decide)
    fun _ ↦ (NeuralNetwork.ANN.hasPosDims_scalarMul _ _).mpr
      (hasPosDims_permuteBranchANN hin _ hpos)

/-- Under every activation `ρ : ℝ → ℝ`, `symmetrizedANN Φ hin hout` realizes `symmetrizeFlux` on
`Φ`'s scalar realization. -/
theorem realizeAt_symmetrizedANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (symmetrizedANN Φ hin hout).realizeAt ρ (inDim_symmetrizedANN Φ hin hout)
        (outDim_symmetrizedANN Φ hin hout) (Fin.snoc x β) 0 =
      symmetrizeFlux (fun y γ ↦ Φ.realizeAt ρ hin hout (Fin.snoc y γ) 0) x β := by
  rw [realizeAt_eq_of_eq (symmetrizedANN_def Φ hin hout), realizeAt_linearCombSameLength]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symmetrizeFlux_def, Finset.mul_sum]
  have hterm : ∀ j : Fin 8,
      (permuteBranchANN Φ hin ↑(fluxPreservingEquivFin8.symm j)).realizeAt ρ
        (inDim_permuteBranchANN Φ hin _) ((outDim_permuteBranchANN Φ hin _).trans hout)
        (Fin.snoc x β) 0 =
      Φ.realizeAt ρ hin hout (Fin.snoc ((fluxPreservingEquivFin8.symm j : CubeSymmetry) • x) β) 0 :=
    fun j ↦ congrFun (realizeAt_permuteBranchANN Φ hin hout _ ρ x β) 0
  simp_rw [hterm]
  exact Equiv.sum_comp fluxPreservingEquivFin8.symm
    (fun σ : fluxPreservingSubgroup ↦ (1 / 8 : ℝ) *
      Φ.realizeAt ρ hin hout (Fin.snoc ((σ : CubeSymmetry) • x) β) 0)

/-- Weight matrix `diag(-1, ..., -1, 1)` implementing `(x, β) ↦ (-x, β)`. -/
noncomputable def switchInputWeight (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin k ↦ (-1 : ℝ)) (1 : ℝ))

lemma switchInputWeight_def (k : ℕ) :
    switchInputWeight k = Matrix.diagonal (Fin.snoc (fun _ : Fin k ↦ (-1 : ℝ)) (1 : ℝ)) := by rfl

/-- Bias vector `(1, ..., 1, 0)` implementing the translation part of `(x, β) ↦ (1 - x, β)`. -/
noncomputable def switchInputBias (k : ℕ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun _ : Fin k ↦ (1 : ℝ)) (0 : ℝ)

lemma switchInputBias_def (k : ℕ) :
    switchInputBias k = Fin.snoc (fun _ : Fin k ↦ (1 : ℝ)) (0 : ℝ) := by rfl

@[simp, grind =]
theorem realize_switchInputANN (k : ℕ) (ρ : ℝ → ℝ) (x : Fin k → ℝ) (β : ℝ) :
    (NeuralNetwork.ANN.affineANN (switchInputWeight k) (switchInputBias k)).realizeAt ρ
        (NeuralNetwork.ANN.inDim_affineANN _ _) (NeuralNetwork.ANN.outDim_affineANN _ _)
        (Fin.snoc x β) =
      Fin.snoc (fluidSwitch x) β := by
  rw [realizeAt_affineANN, switchInputWeight_def, switchInputBias_def]
  funext i; simp only [Pi.add_apply, Matrix.mulVec_diagonal]
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp [sub_eq_neg_add]

/-- Single-layer affine network `y ↦ 1 - y` on `Fin 1 → ℝ`. -/
noncomputable def negBiasOneANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.affineANN (-1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)

lemma negBiasOneANN_def :
    negBiasOneANN = NeuralNetwork.ANN.affineANN (-1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) :=
  by rfl

@[simp, grind =] lemma inDim_negBiasOneANN : negBiasOneANN.inDim = 1 := by
  rw [negBiasOneANN_def, NeuralNetwork.ANN.inDim_affineANN]
@[simp, grind =] lemma outDim_negBiasOneANN : negBiasOneANN.outDim = 1 := by
  rw [negBiasOneANN_def, NeuralNetwork.ANN.outDim_affineANN]
@[simp, grind =] lemma length_negBiasOneANN : negBiasOneANN.length = 1 := by
  rw [negBiasOneANN_def, NeuralNetwork.ANN.length_affineANN]

lemma hasPosDims_negBiasOneANN : negBiasOneANN.HasPosDims := by
  rw [negBiasOneANN_def, NeuralNetwork.ANN.hasPosDims_affineANN]; decide

lemma realizeAt_negBiasOneANN (ρ : ℝ → ℝ) (y : Fin 1 → ℝ) :
    negBiasOneANN.realizeAt ρ inDim_negBiasOneANN outDim_negBiasOneANN y 0 = 1 - y 0 := by
  rw [realizeAt_eq_of_eq negBiasOneANN_def, realizeAt_affineANN]
  simp [sub_eq_neg_add, Matrix.neg_mulVec]

/-- Complementary branch network `(x, β) ↦ 1 - Φ(M(x), β)` of the exact same depth `Φ.length`. -/
noncomputable def switchedComplementANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.comp₃ negBiasOneANN Φ
    (NeuralNetwork.ANN.affineANN (switchInputWeight k) (switchInputBias k))
    (by rw [inDim_negBiasOneANN, hout])
    (by rw [hin, NeuralNetwork.ANN.outDim_affineANN])

lemma switchedComplementANN_def {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    switchedComplementANN Φ hin hout =
      NeuralNetwork.ANN.comp₃ negBiasOneANN Φ
        (NeuralNetwork.ANN.affineANN (switchInputWeight k) (switchInputBias k))
        (by rw [inDim_negBiasOneANN, hout])
        (by rw [hin, NeuralNetwork.ANN.outDim_affineANN]) := by rfl

@[simp, grind =] lemma inDim_switchedComplementANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    (switchedComplementANN Φ hin hout).inDim = k + 1 := by
  rw [switchedComplementANN_def, NeuralNetwork.ANN.inDim_comp₃, NeuralNetwork.ANN.inDim_affineANN]
@[simp, grind =] lemma outDim_switchedComplementANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    (switchedComplementANN Φ hin hout).outDim = 1 := by
  rw [switchedComplementANN_def, NeuralNetwork.ANN.outDim_comp₃, outDim_negBiasOneANN]

@[simp, grind =] lemma length_switchedComplementANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    (switchedComplementANN Φ hin hout).length = Φ.length := by
  have h1 := Φ.one_le_length
  rw [switchedComplementANN_def, NeuralNetwork.ANN.length_comp₃, length_negBiasOneANN,
    NeuralNetwork.ANN.length_affineANN]
  omega

lemma hasPosDims_switchedComplementANN {k : ℕ} {Φ : NeuralNetwork.ANN}
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) (hpos : Φ.HasPosDims) :
    (switchedComplementANN Φ hin hout).HasPosDims := by
  rw [switchedComplementANN_def, NeuralNetwork.ANN.comp₃_def]
  exact NeuralNetwork.ANN.hasPosDims_comp _
    (NeuralNetwork.ANN.hasPosDims_comp _ hasPosDims_negBiasOneANN hpos)
    ((NeuralNetwork.ANN.hasPosDims_affineANN _ _).mpr ⟨Nat.succ_pos _, Nat.succ_pos _⟩)

theorem realizeAt_switchedComplementANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) (x : Fin k → ℝ) (β : ℝ) :
    (switchedComplementANN Φ hin hout).realizeAt ρ (inDim_switchedComplementANN Φ hin hout)
        (outDim_switchedComplementANN Φ hin hout) (Fin.snoc x β) 0 =
      1 - Φ.realizeAt ρ hin hout (Fin.snoc (fluidSwitch x) β) 0 := by
  rw [realizeAt_eq_of_eq (switchedComplementANN_def Φ hin hout),
    NeuralNetwork.ANN.realizeAt_comp₃ _ _ _ _ _ ρ
      (NeuralNetwork.ANN.inDim_affineANN _ _) (NeuralNetwork.ANN.outDim_affineANN _ _)
      hin hout inDim_negBiasOneANN outDim_negBiasOneANN,
    realize_switchInputANN, realizeAt_negBiasOneANN]

/-- Equal-depth `NeuralNetwork.ANN` realizing the fluid-switch additive predictor `additiveFlux`
via `ANN.linearCombSameLength`. -/
noncomputable def additiveANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.linearCombSameLength Φ.length 1 (k + 1)
    ![Φ, switchedComplementANN Φ hin hout]
    (fun j ↦ by fin_cases j <;> simp)
    (fun j ↦ by fin_cases j <;> simp [hin])
    (fun j ↦ by fin_cases j <;> simp [hout])
    (fun _ ↦ (1 / 2 : ℝ))

lemma additiveANN_def {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    additiveANN Φ hin hout =
      NeuralNetwork.ANN.linearCombSameLength Φ.length 1 (k + 1)
        ![Φ, switchedComplementANN Φ hin hout]
        (fun j ↦ by fin_cases j <;> simp)
        (fun j ↦ by fin_cases j <;> simp [hin])
        (fun j ↦ by fin_cases j <;> simp [hout])
        (fun _ ↦ (1 / 2 : ℝ)) := by rfl

@[simp, grind =] lemma inDim_additiveANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    (additiveANN Φ hin hout).inDim = k + 1 := by
  rw [additiveANN_def]; rfl
@[simp, grind =] lemma outDim_additiveANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    (additiveANN Φ hin hout).outDim = 1 := by
  rw [additiveANN_def]; rfl

@[simp, grind =] theorem length_additiveANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) :
    (additiveANN Φ hin hout).length = Φ.length := by
  rw [additiveANN_def,
    NeuralNetwork.ANN.length_linearCombSameLength _ _ _ _ _ _ _ Φ.one_le_length]

theorem hasPosDims_additiveANN {k : ℕ} {Φ : NeuralNetwork.ANN}
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1) (hpos : Φ.HasPosDims) :
    (additiveANN Φ hin hout).HasPosDims := by
  rw [additiveANN_def]
  refine NeuralNetwork.ANN.hasPosDims_sumSameLength _ _ _ _ _ _ _ (by decide) fun j ↦ ?_
  rw [NeuralNetwork.ANN.hasPosDims_scalarMul]
  fin_cases j
  · exact hpos
  · exact hasPosDims_switchedComplementANN hin hout hpos

/-- Under every activation `ρ : ℝ → ℝ`, `additiveANN Φ hin hout` realizes `additiveFlux` on `Φ`'s
scalar realization. -/
theorem realizeAt_additiveANN {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = k + 1) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) (x : Fin k → ℝ) (β : ℝ) :
    (additiveANN Φ hin hout).realizeAt ρ (inDim_additiveANN Φ hin hout)
        (outDim_additiveANN Φ hin hout) (Fin.snoc x β) 0 =
      additiveFlux (fun y γ ↦ Φ.realizeAt ρ hin hout (Fin.snoc y γ) 0) x β := by
  rw [realizeAt_eq_of_eq (additiveANN_def Φ hin hout), realizeAt_linearCombSameLength]
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    realizeAt_switchedComplementANN, additiveFlux_def]

/-- Combined equal-depth `NeuralNetwork.ANN` realizing `combinedSymmFlux` (`α̃`) by composing
`symmetrizedANN` and `additiveANN`. -/
noncomputable def combinedSymmANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) : NeuralNetwork.ANN :=
  additiveANN (symmetrizedANN Φ hin hout)
    (inDim_symmetrizedANN Φ hin hout) (outDim_symmetrizedANN Φ hin hout)

lemma combinedSymmANN_def {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    combinedSymmANN Φ hin hout =
      additiveANN (symmetrizedANN Φ hin hout)
        (inDim_symmetrizedANN Φ hin hout) (outDim_symmetrizedANN Φ hin hout) := by rfl

@[simp, grind =] lemma inDim_combinedSymmANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    (combinedSymmANN Φ hin hout).inDim = n ^ 3 + 1 := by
  rw [combinedSymmANN_def, inDim_additiveANN]
@[simp, grind =] lemma outDim_combinedSymmANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    (combinedSymmANN Φ hin hout).outDim = 1 := by
  rw [combinedSymmANN_def, outDim_additiveANN]

@[simp, grind =] theorem length_combinedSymmANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) :
    (combinedSymmANN Φ hin hout).length = Φ.length := by
  rw [combinedSymmANN_def, length_additiveANN, length_symmetrizedANN]

theorem hasPosDims_combinedSymmANN {n : ℕ} {Φ : NeuralNetwork.ANN}
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) (hpos : Φ.HasPosDims) :
    (combinedSymmANN Φ hin hout).HasPosDims :=
  hasPosDims_additiveANN _ _ (hasPosDims_symmetrizedANN hin hout hpos)

/-- Under every activation `ρ : ℝ → ℝ`, `combinedSymmANN Φ hin hout` realizes `combinedSymmFlux` on
`Φ`'s scalar realization. -/
theorem realizeAt_combinedSymmANN {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (combinedSymmANN Φ hin hout).realizeAt ρ (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc x β) 0 =
      combinedSymmFlux (fun y γ ↦ Φ.realizeAt ρ hin hout (Fin.snoc y γ) 0) x β := by
  rw [realizeAt_eq_of_eq (combinedSymmANN_def Φ hin hout), realizeAt_additiveANN,
    combinedSymmFlux_def]
  simp_rw [realizeAt_symmetrizedANN]

/-- `combinedSymmANN` is invariant under every symmetry in `fluxPreservingSubgroup` (`S_=`) for
every activation `ρ : ℝ → ℝ`. -/
theorem realizeAt_combinedSymmANN_smul {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) (ρ : ℝ → ℝ)
    {σ : CubeSymmetry} (hσ : σ ∈ fluxPreservingSubgroup) (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (combinedSymmANN Φ hin hout).realizeAt ρ (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc (σ • x) β) 0 =
      (combinedSymmANN Φ hin hout).realizeAt ρ (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc x β) 0 := by
  rw [realizeAt_combinedSymmANN, realizeAt_combinedSymmANN]
  exact combinedSymmFlux_smul _ hσ x β

/-- `combinedSymmANN` satisfies fluid-switch additivity for every activation `ρ : ℝ → ℝ`. -/
theorem realizeAt_combinedSymmANN_add_fluidSwitch {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) (ρ : ℝ → ℝ)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (combinedSymmANN Φ hin hout).realizeAt ρ (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc x β) 0 +
      (combinedSymmANN Φ hin hout).realizeAt ρ (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc (fluidSwitch x) β) 0 = 1 := by
  rw [realizeAt_combinedSymmANN, realizeAt_combinedSymmANN]
  exact combinedSymmFlux_add_fluidSwitch _ x β

/-- `combinedSymmANN` preserves `[0, 1]` bounds whenever `Φ`'s realization takes values in `[0, 1]`
across the `fluxPreservingSubgroup`-orbits of `x` and `fluidSwitch x`. -/
theorem realizeAt_combinedSymmANN_mem_Icc {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1) (ρ : ℝ → ℝ)
    {x : Fin (n ^ 3) → ℝ} {β : ℝ}
    (h1 : ∀ σ ∈ fluxPreservingSubgroup,
      Φ.realizeAt ρ hin hout (Fin.snoc (σ • x) β) 0 ∈ Set.Icc 0 1)
    (h2 : ∀ σ ∈ fluxPreservingSubgroup,
      Φ.realizeAt ρ hin hout (Fin.snoc (σ • fluidSwitch x) β) 0 ∈ Set.Icc 0 1) :
    (combinedSymmANN Φ hin hout).realizeAt ρ (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc x β) 0 ∈ Set.Icc 0 1 := by
  rw [realizeAt_combinedSymmANN]
  exact combinedSymmFlux_mem_Icc h1 h2

/-- Specialization of `realizeAt_combinedSymmANN` to the ReLU activation `NeuralNetwork.relu`. -/
theorem realizeAt_combinedSymmANN_relu {n : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = n ^ 3 + 1) (hout : Φ.outDim = 1)
    (x : Fin (n ^ 3) → ℝ) (β : ℝ) :
    (combinedSymmANN Φ hin hout).realizeAt NeuralNetwork.relu (inDim_combinedSymmANN Φ hin hout)
        (outDim_combinedSymmANN Φ hin hout) (Fin.snoc x β) 0 =
      combinedSymmFlux (fun y γ ↦ Φ.realizeAt NeuralNetwork.relu hin hout (Fin.snoc y γ) 0) x β :=
  realizeAt_combinedSymmANN Φ hin hout NeuralNetwork.relu x β

end ArchitecturalRealizations

/-! ### 4. Concrete Five-Layer VOF-ML Symmetrized Instantiation -/

section ConcreteInstantiation

/-- Concrete symmetry- and additivity-enforcing 5-layer VOF-ML network built on `sampleVofmlANN`
for `3 × 3 × 3` stencils (`3 ^ 3 + 1 = 28` inputs, `1` scalar flux output). -/
noncomputable def sampleCombinedVofmlANN : NeuralNetwork.ANN :=
  combinedSymmANN (n := 3) sampleVofmlANN inDim_sampleVofmlANN outDim_sampleVofmlANN

lemma sampleCombinedVofmlANN_def :
    sampleCombinedVofmlANN =
      combinedSymmANN (n := 3) sampleVofmlANN inDim_sampleVofmlANN outDim_sampleVofmlANN := by rfl

@[simp, grind =] lemma inDim_sampleCombinedVofmlANN : sampleCombinedVofmlANN.inDim = 28 := by
  rw [sampleCombinedVofmlANN_def, inDim_combinedSymmANN]; norm_num
@[simp, grind =] lemma outDim_sampleCombinedVofmlANN : sampleCombinedVofmlANN.outDim = 1 := by
  rw [sampleCombinedVofmlANN_def, outDim_combinedSymmANN]

@[simp, grind =] theorem length_sampleCombinedVofmlANN : sampleCombinedVofmlANN.length = 5 := by
  rw [sampleCombinedVofmlANN_def, length_combinedSymmANN, length_sampleVofmlANN]

theorem hasPosDims_sampleCombinedVofmlANN : sampleCombinedVofmlANN.HasPosDims := by
  rw [sampleCombinedVofmlANN_def]
  exact hasPosDims_combinedSymmANN _ _ hasPosDims_sampleVofmlANN

/-- Structural specification of `sampleCombinedVofmlANN`: input dimension `28`, output dimension
`1`, exact depth `5`, and strictly positive layer dimensions. -/
theorem sampleCombinedVofmlANN_spec :
    sampleCombinedVofmlANN.inDim = 28 ∧ sampleCombinedVofmlANN.outDim = 1 ∧
      sampleCombinedVofmlANN.length = 5 ∧ sampleCombinedVofmlANN.HasPosDims :=
  ⟨inDim_sampleCombinedVofmlANN, outDim_sampleCombinedVofmlANN,
    length_sampleCombinedVofmlANN, hasPosDims_sampleCombinedVofmlANN⟩

/-- Realization of `sampleCombinedVofmlANN` under `NeuralNetwork.relu` matches `combinedSymmFlux`
applied to `sampleVofmlANN`. -/
theorem realizeAt_sampleCombinedVofmlANN_relu (x : Fin (3 ^ 3) → ℝ) (β : ℝ) :
    sampleCombinedVofmlANN.realizeAt NeuralNetwork.relu inDim_sampleCombinedVofmlANN
        outDim_sampleCombinedVofmlANN (Fin.snoc x β) 0 =
      combinedSymmFlux
        (fun y γ ↦ sampleVofmlANN.realizeAt NeuralNetwork.relu inDim_sampleVofmlANN
          outDim_sampleVofmlANN (Fin.snoc y γ) 0) x β := by
  rw [realizeAt_eq_of_eq sampleCombinedVofmlANN_def]
  exact realizeAt_combinedSymmANN_relu sampleVofmlANN inDim_sampleVofmlANN
    outDim_sampleVofmlANN x β

/-- Joint symmetry-preservation and fluid-switch additivity for `sampleCombinedVofmlANN` under
`NeuralNetwork.relu`. -/
theorem sampleCombinedVofmlANN_symm_and_additive (x : Fin (3 ^ 3) → ℝ) (β : ℝ) :
    (∀ σ ∈ fluxPreservingSubgroup,
      sampleCombinedVofmlANN.realizeAt NeuralNetwork.relu inDim_sampleCombinedVofmlANN
          outDim_sampleCombinedVofmlANN (Fin.snoc (σ • x) β) 0 =
        sampleCombinedVofmlANN.realizeAt NeuralNetwork.relu inDim_sampleCombinedVofmlANN
          outDim_sampleCombinedVofmlANN (Fin.snoc x β) 0) ∧
      sampleCombinedVofmlANN.realizeAt NeuralNetwork.relu inDim_sampleCombinedVofmlANN
          outDim_sampleCombinedVofmlANN (Fin.snoc x β) 0 +
        sampleCombinedVofmlANN.realizeAt NeuralNetwork.relu inDim_sampleCombinedVofmlANN
          outDim_sampleCombinedVofmlANN (Fin.snoc (fluidSwitch x) β) 0 = 1 := by
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · rw [realizeAt_sampleCombinedVofmlANN_relu, realizeAt_sampleCombinedVofmlANN_relu,
      combinedSymmFlux_smul _ hσ]
  · rw [realizeAt_sampleCombinedVofmlANN_relu, realizeAt_sampleCombinedVofmlANN_relu,
      combinedSymmFlux_add_fluidSwitch]

end ConcreteInstantiation

end Papers.arxiv_2507_05218
