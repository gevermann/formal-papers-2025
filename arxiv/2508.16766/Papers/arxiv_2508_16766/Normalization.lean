module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman Operator Framework for Nonlinear Epidemic Dynamics: Application
   to an SIRSD Model", arXiv:2508.16766 (v1), https://arxiv.org/abs/2508.16766, DOI:
   https://doi.org/10.1016/j.nls.2025.100095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16766.SIRSDModel

import Mathlib.Analysis.Calculus.Monotone

/-!
# Reduced and Normalized SIRSD Models, Koopman-Ready Form, and Global Simplex Well-Posedness

Formalization of the reduced three-compartment SIRSD system, dimensionless population-proportion
normalization, Koopman-ready autonomous ODE formulation, and global forward well-posedness on the
full epidemic simplex $\mathcal{S} = \{(s, i, r, d) \in \mathbb{R}_+^4 \mid s + i + r + d = 1,\
d < 1\}$ (including boundary states with $s_0 = 0$ or $i_0 = 0$):

1. **Reduced 3-compartment system**: `reducedVectorField`, `projectLiving`,
   `liftLiving`, and forward ODE equivalences connecting `vectorField` and
   `reducedVectorField`.
2. **Normalization and Koopman-ready ODE**: `normalizeState`, `normalizedDomain`
   ($\{x \mid x_3 < 1\}$), `normalizedField` (with zero sum and $C^\infty$ regularity on
   `normalizedDomain`), degree-one homogeneity `vectorField_smul`, coordinate
   equivalence with $d(t) = 1 - s(t) - i(t) - r(t)$, and scaling equivalence with
   `vectorField`.
3. **Epidemic simplex and global well-posedness on $\mathcal{S}$**: `epidemicSimplex`,
   finite-horizon nonnegativity, mass conservation, and $(1 - d_0) e^{-\mu t} \le 1 - d(t)$ on
   `[0, T)`, global well-posedness on `[0, ∞)` (`existsUnique_global_normalized_sol`), and
   COVID-19 (`(9/10, 1/10, 0, 0)`) and disease-free (`(1, 0, 0, 0)`) witnesses.

## Main declarations

- `reducedVectorField`, `projectLiving`, `liftLiving`,
  `sol_Ico_iff_reduced_sol_Ico`, `sol_Ici_iff_reduced_sol_Ici`,
  `sol_Ici_hasDerivAt_iff_reduced`: reduced 3-compartment model and equivalences.
- `normalizeState`, `normalizedDomain`, `normalizedField`,
  `contDiffOn_normalizedField`, `hasDerivWithinAt_normalizedField_iff_reduced_coords`,
  `normalized_sol_Ico_iff_vectorField_sol_Ico`,
  `normalized_sol_Ici_iff_vectorField_sol_Ici`: normalization and Koopman-ready ODE.
- `epidemicSimplex`, `mem_epidemicSimplex_of_normalized_sol`,
  `existsUnique_global_normalized_sol`, `exists_covid19_normalized_global_sol`,
  `exists_diseaseFree_normalized_sol`: simplex invariants, global well-posedness, and
  non-vacuity witnesses.

## Source correspondence

- Source file: paper.tex (arXiv:2508.16766v1).
- Section 2.3 (`\label{S2.3}`, lines 315–361): reduced 3-compartment system (lines 316–326) and
  dimensionless normalization `\eqref{E2.3}`–`\eqref{E2.4}`, `\eqref{E:d}` (lines 328–355).
- Section 4.1 (`\label{S4.1}`, lines 497–524, Remark 1): Koopman-ready vector field
  `\eqref{E4.1}` and global well-posedness on $\mathcal{S}$.
- Section 6 (`\label{Tab1}`, lines 660–694): COVID-19 and disease-free witnesses.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16766

open Filter Metric Real Set
open scoped Topology

/-! ## Reduced Three-Compartment System -/

section ReducedSystem

private lemma euclid3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2

private lemma euclid4_ext {x y : EuclideanSpace ℝ (Fin 4)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3

/-- Reduced three-compartment SIRSD vector field on `EuclideanSpace ℝ (Fin 3)` (`(S, I, R)`)
with denominator `u 0 + u 1 + u 2`. -/
noncomputable def reducedVectorField (β γ μ ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ match j with
    | 0 => -β * (u 0 * u 1 / (u 0 + u 1 + u 2)) + ω * u 2
    | 1 => β * (u 0 * u 1 / (u 0 + u 1 + u 2)) - (γ + μ) * u 1
    | 2 => γ * u 1 - ω * u 2

/-- Defining equality for `reducedVectorField`. -/
lemma reducedVectorField_def (β γ μ ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    reducedVectorField β γ μ ω u = WithLp.toLp 2 fun j : Fin 3 ↦ match j with
      | 0 => -β * (u 0 * u 1 / (u 0 + u 1 + u 2)) + ω * u 2
      | 1 => β * (u 0 * u 1 / (u 0 + u 1 + u 2)) - (γ + μ) * u 1
      | 2 => γ * u 1 - ω * u 2 := rfl

/-- Susceptible coordinate `0` of `reducedVectorField`. -/
@[simp, grind =]
lemma reducedVectorField_apply_zero (β γ μ ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    reducedVectorField β γ μ ω u 0 = -β * (u 0 * u 1 / (u 0 + u 1 + u 2)) + ω * u 2 := rfl

/-- Infected coordinate `1` of `reducedVectorField`. -/
@[simp, grind =]
lemma reducedVectorField_apply_one (β γ μ ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    reducedVectorField β γ μ ω u 1 = β * (u 0 * u 1 / (u 0 + u 1 + u 2)) - (γ + μ) * u 1 := rfl

/-- Recovered coordinate `2` of `reducedVectorField`. -/
@[simp, grind =]
lemma reducedVectorField_apply_two (β γ μ ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    reducedVectorField β γ μ ω u 2 = γ * u 1 - ω * u 2 := rfl

/-- Coordinate sum of `reducedVectorField`, equal to `-μ * u 1`. -/
lemma sum_reducedVectorField (β γ μ ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, reducedVectorField β γ μ ω u j = -μ * u 1 := by
  rw [Fin.sum_univ_three]
  simp only [reducedVectorField_apply_zero, reducedVectorField_apply_one,
    reducedVectorField_apply_two]
  ring

/-- Projection from `EuclideanSpace ℝ (Fin 4)` to living compartments `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def projectLiving (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ x j.castSucc

/-- Defining equality for `projectLiving`. -/
lemma projectLiving_def (x : EuclideanSpace ℝ (Fin 4)) :
    projectLiving x = WithLp.toLp 2 fun j : Fin 3 ↦ x j.castSucc := rfl

/-- Coordinate `0` (`S`) of `projectLiving`. -/
@[simp, grind =]
lemma projectLiving_apply_zero (x : EuclideanSpace ℝ (Fin 4)) : projectLiving x 0 = x 0 := rfl

/-- Coordinate `1` (`I`) of `projectLiving`. -/
@[simp, grind =]
lemma projectLiving_apply_one (x : EuclideanSpace ℝ (Fin 4)) : projectLiving x 1 = x 1 := rfl

/-- Coordinate `2` (`R`) of `projectLiving`. -/
@[simp, grind =]
lemma projectLiving_apply_two (x : EuclideanSpace ℝ (Fin 4)) : projectLiving x 2 = x 2 := rfl

/-- General coordinate evaluation for `projectLiving`. -/
lemma projectLiving_apply (x : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    projectLiving x j = x j.castSucc := rfl

/-- Sum of the coordinates of `projectLiving x` equals `livingPop x`. -/
@[simp, grind =]
lemma sum_projectLiving (x : EuclideanSpace ℝ (Fin 4)) :
    projectLiving x 0 + projectLiving x 1 + projectLiving x 2 = livingPop x := by
  rw [projectLiving_apply_zero, projectLiving_apply_one, projectLiving_apply_two, livingPop_eq]

/-- Projecting `vectorField` recovers `reducedVectorField` of the projection. -/
lemma projectLiving_vectorField (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    projectLiving (vectorField β γ μ ω x) = reducedVectorField β γ μ ω (projectLiving x) := by
  refine euclid3_ext ?_ ?_ ?_
  · simp only [projectLiving_apply_zero, projectLiving_apply_one, projectLiving_apply_two,
      vectorField_apply_zero, reducedVectorField_apply_zero, livingPop_eq]
  · simp only [projectLiving_apply_zero, projectLiving_apply_one, projectLiving_apply_two,
      vectorField_apply_one, reducedVectorField_apply_one, livingPop_eq]
  · simp only [projectLiving_apply_one, projectLiving_apply_two, vectorField_apply_two,
      reducedVectorField_apply_two]

/-- Lifting from living compartments `u = (S, I, R)` to `EuclideanSpace ℝ (Fin 4)` with fixed
total population `N₀`, setting `D = N₀ - (S + I + R)`. -/
noncomputable def liftLiving (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => u 0
    | 1 => u 1
    | 2 => u 2
    | 3 => N₀ - (u 0 + u 1 + u 2)

/-- Defining equality for `liftLiving`. -/
lemma liftLiving_def (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u = WithLp.toLp 2 fun j : Fin 4 ↦
      match j with
      | 0 => u 0
      | 1 => u 1
      | 2 => u 2
      | 3 => N₀ - (u 0 + u 1 + u 2) := rfl

/-- Coordinate `0` (`S`) of `liftLiving`. -/
@[simp, grind =]
lemma liftLiving_apply_zero (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u 0 = u 0 := rfl

/-- Coordinate `1` (`I`) of `liftLiving`. -/
@[simp, grind =]
lemma liftLiving_apply_one (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u 1 = u 1 := rfl

/-- Coordinate `2` (`R`) of `liftLiving`. -/
@[simp, grind =]
lemma liftLiving_apply_two (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u 2 = u 2 := rfl

/-- Coordinate `3` (`D`) of `liftLiving`. -/
@[simp, grind =]
lemma liftLiving_apply_three (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u 3 = N₀ - (u 0 + u 1 + u 2) := rfl

/-- Living population of `liftLiving N₀ u` equals `u 0 + u 1 + u 2`. -/
@[simp, grind =]
lemma livingPop_liftLiving (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    livingPop (liftLiving N₀ u) = u 0 + u 1 + u 2 := by
  rw [livingPop_eq, liftLiving_apply_zero, liftLiving_apply_one, liftLiving_apply_two]

/-- Total population of `liftLiving N₀ u` equals `N₀`. -/
@[simp, grind =]
lemma totalPop_liftLiving (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    totalPop (liftLiving N₀ u) = N₀ := by
  rw [totalPop_eq, liftLiving_apply_zero, liftLiving_apply_one, liftLiving_apply_two,
    liftLiving_apply_three]
  ring

/-- Projecting `liftLiving N₀ u` recovers `u`. -/
@[simp]
lemma projectLiving_liftLiving (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    projectLiving (liftLiving N₀ u) = u :=
  euclid3_ext rfl rfl rfl

/-- Lifting `projectLiving x` with total population `totalPop x` recovers `x`. -/
@[simp]
lemma liftLiving_projectLiving (x : EuclideanSpace ℝ (Fin 4)) :
    liftLiving (totalPop x) (projectLiving x) = x := by
  refine euclid4_ext rfl rfl rfl ?_
  simp only [liftLiving_apply_three, projectLiving_apply_zero, projectLiving_apply_one,
    projectLiving_apply_two, totalPop_eq]
  ring

/-- Lifting `projectLiving x` with any `N₀ = totalPop x` recovers `x`. -/
lemma liftLiving_projectLiving_of_totalPop {x : EuclideanSpace ℝ (Fin 4)} {N₀ : ℝ}
    (hN : totalPop x = N₀) : liftLiving N₀ (projectLiving x) = x := by
  rw [← hN, liftLiving_projectLiving]

/-- Membership of `liftLiving N₀ u` in `livingDomain` is equivalent to
`0 < u 0 + u 1 + u 2`. -/
lemma liftLiving_mem_livingDomain_iff (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u ∈ livingDomain ↔ 0 < u 0 + u 1 + u 2 := by
  rw [mem_livingDomain_iff, livingPop_liftLiving]

/-- `vectorField` evaluated at a lifted state `liftLiving N₀ u` equals the
zero-sum lift `liftLiving 0` of `reducedVectorField`. -/
lemma vectorField_liftLiving (β γ μ ω N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    vectorField β γ μ ω (liftLiving N₀ u) = liftLiving 0 (reducedVectorField β γ μ ω u) := by
  refine euclid4_ext ?_ ?_ ?_ ?_
  · simp only [vectorField_apply_zero, liftLiving_apply_zero, liftLiving_apply_one,
      liftLiving_apply_two, livingPop_liftLiving, reducedVectorField_apply_zero]
  · simp only [vectorField_apply_one, liftLiving_apply_zero, liftLiving_apply_one,
      livingPop_liftLiving, reducedVectorField_apply_one]
  · simp only [vectorField_apply_two, liftLiving_apply_one, liftLiving_apply_two,
      reducedVectorField_apply_two]
  · simp only [vectorField_apply_three, liftLiving_apply_one, liftLiving_apply_three,
      reducedVectorField_apply_zero, reducedVectorField_apply_one, reducedVectorField_apply_two]
    ring

private noncomputable def projectLivingCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun j : Fin 3 ↦ EuclideanSpace.proj j.castSucc)

private lemma projectLivingCLM_apply (x : EuclideanSpace ℝ (Fin 4)) :
    projectLivingCLM x = projectLiving x := by
  ext j
  rfl

private noncomputable def liftLivingCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun j : Fin 4 ↦
      match j with
      | 0 => p0
      | 1 => p1
      | 2 => p2
      | 3 => -((p0 + p1) + p2))

private lemma liftLivingCLM_apply (u : EuclideanSpace ℝ (Fin 3)) :
    liftLivingCLM u = liftLiving 0 u := by
  refine euclid4_ext rfl rfl rfl ?_
  change -(u 0 + u 1 + u 2) = 0 - (u 0 + u 1 + u 2)
  exact (zero_sub _).symm

private lemma liftLiving_eq_const_add_CLM (N₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    liftLiving N₀ u = liftLiving N₀ 0 + liftLivingCLM u := by
  rw [liftLivingCLM_apply]
  refine euclid4_ext ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, liftLiving_apply_zero, liftLiving_apply_one, liftLiving_apply_two,
      liftLiving_apply_three, PiLp.zero_apply, add_zero, zero_add, sub_zero]
  ring

private lemma hasDerivWithinAt_projectLiving {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x' : EuclideanSpace ℝ (Fin 4)} {S : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' S t) :
    HasDerivWithinAt (fun s ↦ projectLiving (x s)) (projectLiving x') S t := by
  simpa only [Function.comp_def, projectLivingCLM_apply] using
    projectLivingCLM.hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma hasDerivAt_projectLiving {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x' : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ projectLiving (x s)) (projectLiving x') t := by
  simpa only [Function.comp_def, projectLivingCLM_apply] using
    projectLivingCLM.hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivWithinAt_liftLiving {N₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u' : EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' S t) :
    HasDerivWithinAt (fun s ↦ liftLiving N₀ (u s)) (liftLiving 0 u') S t := by
  have hfun : (fun s ↦ liftLiving N₀ (u s)) = (fun s ↦ liftLiving N₀ 0 + liftLivingCLM (u s)) :=
    funext fun s ↦ liftLiving_eq_const_add_CLM N₀ (u s)
  rw [hfun, ← liftLivingCLM_apply u']
  exact (liftLivingCLM.hasFDerivAt.comp_hasDerivWithinAt t hu).const_add (liftLiving N₀ 0)

private lemma hasDerivAt_liftLiving {N₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ liftLiving N₀ (u s)) (liftLiving 0 u') t := by
  have hfun : (fun s ↦ liftLiving N₀ (u s)) = (fun s ↦ liftLiving N₀ 0 + liftLivingCLM (u s)) :=
    funext fun s ↦ liftLiving_eq_const_add_CLM N₀ (u s)
  rw [hfun, ← liftLivingCLM_apply u']
  exact (liftLivingCLM.hasFDerivAt.comp_hasDerivAt t hu).const_add (liftLiving N₀ 0)

private lemma totalPop_eq_const_of_field_Ico {T : ℝ}
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hsum : ∀ z, ∑ j : Fin 4, v z j = 0) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t)) (Ici 0) t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalPop (x t) = totalPop (x 0) := by
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt x (v (x s)) s := fun s hs ↦
    (hx s ⟨hs.1.le, hs.2.trans ht.2⟩).hasDerivAt (Ici_mem_nhds hs.1)
  simpa only [totalPop_def] using
    ODE.sum_eq_const_of_sum_deriv_eq_zero hcont hderiv (fun s _ ↦ hsum (x s)) t ⟨ht.1, le_rfl⟩

private lemma totalPop_eq_const_of_vectorField_Ico {β γ μ ω T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) : totalPop (x t) = totalPop (x 0) :=
  totalPop_eq_const_of_field_Ico (vectorField β γ μ ω) (sum_vectorField β γ μ ω) hx ht

/-- A lifted curve `s ↦ liftLiving N₀ (u s)` satisfies `HasDerivWithinAt` for `vectorField`
on `S` at `t` iff `u` satisfies `HasDerivWithinAt` for `reducedVectorField`. -/
theorem hasDerivWithinAt_liftLiving_vectorField_iff {β γ μ ω N₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ liftLiving N₀ (u s))
        (vectorField β γ μ ω (liftLiving N₀ (u t))) S t ↔
      HasDerivWithinAt u (reducedVectorField β γ μ ω (u t)) S t := by
  constructor
  · intro h
    simpa only [Function.comp_def, projectLiving_liftLiving, projectLiving_vectorField] using
      hasDerivWithinAt_projectLiving h
  · intro h; rw [vectorField_liftLiving]; exact hasDerivWithinAt_liftLiving h

/-- A lifted curve `s ↦ liftLiving N₀ (u s)` satisfies `HasDerivAt` for `vectorField` at
`t` iff `u` satisfies `HasDerivAt` for `reducedVectorField` at `t`. -/
theorem hasDerivAt_liftLiving_vectorField_iff {β γ μ ω N₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt (fun s ↦ liftLiving N₀ (u s)) (vectorField β γ μ ω (liftLiving N₀ (u t))) t ↔
      HasDerivAt u (reducedVectorField β γ μ ω (u t)) t := by
  constructor
  · intro h
    simpa only [Function.comp_def, projectLiving_liftLiving, projectLiving_vectorField] using
      hasDerivAt_projectLiving h
  · intro h; rw [vectorField_liftLiving]; exact hasDerivAt_liftLiving h

private lemma vectorField_Ico_of_reduced {β γ μ ω T N₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hred : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ projectLiving (x s))
        (reducedVectorField β γ μ ω (projectLiving (x t))) (Ici 0) t ∧
      x t 3 = N₀ - (x t 0 + x t 1 + x t 2)) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t := by
  intro t ht
  have heq : ∀ s ∈ Ico 0 T, liftLiving N₀ (projectLiving (x s)) = x s := fun s hs ↦
    liftLiving_projectLiving_of_totalPop (by rw [totalPop_eq, (hred s hs).2]; ring)
  have hdt := hasDerivWithinAt_liftLiving_vectorField_iff (N₀ := N₀).mpr (hred t ht).1
  rw [heq t ht] at hdt
  have heq_nhds : x =ᶠ[𝓝[Ici 0] t] fun s ↦ liftLiving N₀ (projectLiving (x s)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs0 hsT
    exact (heq s ⟨hs0, hsT⟩).symm
  exact hdt.congr_of_eventuallyEq heq_nhds (heq t ht).symm

/-- **Reduced-system equivalence on `[0, T)`**: when `totalPop (x 0) = N₀`, `x` solves
`vectorField` on `Ico 0 T` iff `projectLiving ∘ x` solves `reducedVectorField` on
`Ico 0 T` and `x t 3 = N₀ - (x t 0 + x t 1 + x t 2)`. -/
theorem sol_Ico_iff_reduced_sol_Ico {β γ μ ω T N₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hN : totalPop (x 0) = N₀) :
    (∀ t ∈ Ico 0 T, HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t) ↔
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt (fun s ↦ projectLiving (x s))
          (reducedVectorField β γ μ ω (projectLiving (x t))) (Ici 0) t ∧
        x t 3 = N₀ - (x t 0 + x t 1 + x t 2)) := by
  refine ⟨fun hx t ht ↦ ⟨?_, ?_⟩, vectorField_Ico_of_reduced⟩
  · simpa only [projectLiving_vectorField] using hasDerivWithinAt_projectLiving (hx t ht)
  · have hconst := (totalPop_eq_const_of_vectorField_Ico hx ht).trans hN
    rw [totalPop_eq] at hconst; linarith

/-- **Reduced-system equivalence on `[0, ∞)`**: when `totalPop (x 0) = N₀`, `x` solves
`vectorField` on `Ici 0` iff `projectLiving ∘ x` solves `reducedVectorField` on
`Ici 0` and `x t 3 = N₀ - (x t 0 + x t 1 + x t 2)`. -/
theorem sol_Ici_iff_reduced_sol_Ici {β γ μ ω N₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hN : totalPop (x 0) = N₀) :
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t) ↔
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ projectLiving (x s))
          (reducedVectorField β γ μ ω (projectLiving (x t))) (Ici 0) t ∧
        x t 3 = N₀ - (x t 0 + x t 1 + x t 2)) := by
  constructor
  · intro hx t ht
    exact (sol_Ico_iff_reduced_sol_Ico (T := t + 1) hN).mp (fun s hs ↦ hx s hs.1) t
      ⟨ht, lt_add_one t⟩
  · intro hred t ht
    exact vectorField_Ico_of_reduced (T := t + 1) (fun s hs ↦ hred s hs.1) t ⟨ht, lt_add_one t⟩

/-- **Lifted-solution equivalence on `[0, T)` (with `livingDomain`)**: `s ↦ liftLiving N₀ (u s)`
stays in `livingDomain` and solves `vectorField` on `Ico 0 T` iff
`0 < u t 0 + u t 1 + u t 2` and `u` solves `reducedVectorField` on `Ico 0 T`. -/
theorem liftLiving_sol_Ico_iff {β γ μ ω T N₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    (∀ t ∈ Ico 0 T,
      liftLiving N₀ (u t) ∈ livingDomain ∧
      HasDerivWithinAt (fun s ↦ liftLiving N₀ (u s))
        (vectorField β γ μ ω (liftLiving N₀ (u t))) (Ici 0) t) ↔
      (∀ t ∈ Ico 0 T,
        0 < u t 0 + u t 1 + u t 2 ∧
        HasDerivWithinAt u (reducedVectorField β γ μ ω (u t)) (Ici 0) t) := by
  simp only [liftLiving_mem_livingDomain_iff, hasDerivWithinAt_liftLiving_vectorField_iff]

/-- **Reduced-system consequence of a `HasDerivAt` solution on `[0, ∞)`**: when
`totalPop (x 0) = N₀`, a `HasDerivAt` solution of `vectorField` on `Ici 0` projects to a
`HasDerivAt` solution of `reducedVectorField` with `x t 3 = N₀ - (x t 0 + x t 1 + x t 2)`. -/
theorem reduced_of_hasDerivAt_Ici {β γ μ ω N₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hN : totalPop (x 0) = N₀)
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (vectorField β γ μ ω (x t)) t) :
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ projectLiving (x s))
        (reducedVectorField β γ μ ω (projectLiving (x t))) t ∧
      x t 3 = N₀ - (x t 0 + x t 1 + x t 2) := fun t ht ↦
  ⟨by simpa only [projectLiving_vectorField] using hasDerivAt_projectLiving (hx t ht),
    ((sol_Ici_iff_reduced_sol_Ici hN).mp (fun s hs ↦ (hx s hs).hasDerivWithinAt) t ht).2⟩

/-- **`HasDerivAt` equivalence on `[0, ∞)` for lifted solutions**: `s ↦ liftLiving N₀ (u s)`
solves `HasDerivAt` for `vectorField` on `Ici 0` iff `u` solves `HasDerivAt` for
`reducedVectorField` on `Ici 0`. -/
theorem sol_Ici_hasDerivAt_iff_reduced {β γ μ ω N₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ liftLiving N₀ (u s)) (vectorField β γ μ ω (liftLiving N₀ (u t))) t) ↔
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt u (reducedVectorField β γ μ ω (u t)) t) := by
  simp only [hasDerivAt_liftLiving_vectorField_iff]

end ReducedSystem

/-! ## State Normalization and Koopman-Ready ODE -/

section NormalizationAndKoopman

/-- Normalization of a state `x = (S, I, R, D)` to total-population proportions
`(S/N, I/N, R/N, D/N)` where `N = totalPop x`. -/
noncomputable def normalizeState (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (totalPop x)⁻¹ • x

/-- Defining equality for `normalizeState`. -/
lemma normalizeState_def (x : EuclideanSpace ℝ (Fin 4)) :
    normalizeState x = (totalPop x)⁻¹ • x := rfl

/-- Coordinate evaluation for `normalizeState`. -/
@[simp, grind =]
lemma normalizeState_apply (x : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    normalizeState x j = x j / totalPop x := by
  rw [normalizeState_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Total population of `normalizeState x` equals `1` whenever `totalPop x ≠ 0`. -/
lemma totalPop_normalizeState {x : EuclideanSpace ℝ (Fin 4)} (hx : totalPop x ≠ 0) :
    totalPop (normalizeState x) = 1 := by
  rw [totalPop_def]
  simp only [normalizeState_apply, div_eq_inv_mul, ← Finset.mul_sum, ← totalPop_def]
  exact inv_mul_cancel₀ hx

/-- Living population of `normalizeState x` equals `livingPop x / totalPop x`. -/
lemma livingPop_normalizeState (x : EuclideanSpace ℝ (Fin 4)) :
    livingPop (normalizeState x) = livingPop x / totalPop x := by
  rw [livingPop_eq, livingPop_eq]
  simp only [normalizeState_apply]
  ring

/-- Living fraction `1 - d` of `normalizeState x` equals `livingPop x / totalPop x`
whenever `totalPop x ≠ 0`. -/
lemma one_sub_deceased_normalizeState {x : EuclideanSpace ℝ (Fin 4)} (hx : totalPop x ≠ 0) :
    1 - normalizeState x 3 = livingPop x / totalPop x := by
  have hsum : livingPop x + x 3 ≠ 0 := by rwa [← totalPop_eq_livingPop_add]
  rw [normalizeState_apply, totalPop_eq_livingPop_add]
  field_simp [hsum]
  ring

/-- The open normalized domain `{x : EuclideanSpace ℝ (Fin 4) | x 3 < 1}` on which `(1 - d)⁻¹`
is smooth and well-defined. -/
def normalizedDomain : Set (EuclideanSpace ℝ (Fin 4)) := {x | x 3 < 1}

/-- Defining equality for `normalizedDomain`. -/
lemma normalizedDomain_def :
    normalizedDomain = {x : EuclideanSpace ℝ (Fin 4) | x 3 < 1} := rfl

/-- Membership characterization for `normalizedDomain`. -/
@[simp, grind =]
lemma mem_normalizedDomain_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ normalizedDomain ↔ x 3 < 1 := Iff.rfl

/-- `normalizedDomain` is open in `EuclideanSpace ℝ (Fin 4)`. -/
lemma isOpen_normalizedDomain : IsOpen normalizedDomain :=
  isOpen_lt (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const

/-- On the hyperplane `totalPop x = 1`, `livingDomain` and `normalizedDomain`
coincide. -/
lemma mem_livingDomain_iff_mem_normalizedDomain_of_totalPop_eq_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : totalPop x = 1) :
    x ∈ livingDomain ↔ x ∈ normalizedDomain := by
  rw [mem_livingDomain_iff, mem_normalizedDomain_iff]
  have hsum := totalPop_eq_livingPop_add x
  rw [hx] at hsum
  constructor <;> intro h <;> linarith

/-- When `0 < totalPop x`, `normalizeState x ∈ normalizedDomain` if and only if
`x ∈ livingDomain`. -/
lemma normalizeState_mem_normalizedDomain_iff {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < totalPop x) :
    normalizeState x ∈ normalizedDomain ↔ x ∈ livingDomain := by
  rw [mem_normalizedDomain_iff, normalizeState_apply, mem_livingDomain_iff, div_lt_one hx,
    totalPop_eq_livingPop_add]
  constructor <;> intro h <;> linarith

/-- The Koopman-ready normalized SIRSD vector field on `EuclideanSpace ℝ (Fin 4)` with
incidence denominator `1 - x 3`. -/
noncomputable def normalizedField (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => -β * (x 0 * x 1 / (1 - x 3)) + ω * x 2
    | 1 => β * (x 0 * x 1 / (1 - x 3)) - (γ + μ) * x 1
    | 2 => γ * x 1 - ω * x 2
    | 3 => μ * x 1

/-- Defining equality for `normalizedField`. -/
lemma normalizedField_def (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    normalizedField β γ μ ω x = WithLp.toLp 2 fun j : Fin 4 ↦
      match j with
      | 0 => -β * (x 0 * x 1 / (1 - x 3)) + ω * x 2
      | 1 => β * (x 0 * x 1 / (1 - x 3)) - (γ + μ) * x 1
      | 2 => γ * x 1 - ω * x 2
      | 3 => μ * x 1 := rfl

/-- Susceptible proportion coordinate `0` of `normalizedField`. -/
@[simp, grind =]
lemma normalizedField_apply_zero (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    normalizedField β γ μ ω x 0 = -β * (x 0 * x 1 / (1 - x 3)) + ω * x 2 := rfl

/-- Infected proportion coordinate `1` of `normalizedField`. -/
@[simp, grind =]
lemma normalizedField_apply_one (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    normalizedField β γ μ ω x 1 = β * (x 0 * x 1 / (1 - x 3)) - (γ + μ) * x 1 := rfl

/-- Recovered proportion coordinate `2` of `normalizedField`. -/
@[simp, grind =]
lemma normalizedField_apply_two (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    normalizedField β γ μ ω x 2 = γ * x 1 - ω * x 2 := rfl

/-- Deceased proportion coordinate `3` of `normalizedField`. -/
@[simp, grind =]
lemma normalizedField_apply_three (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    normalizedField β γ μ ω x 3 = μ * x 1 := rfl

/-- The normalized SIRSD vector field has zero coordinate sum everywhere, conserving total
proportion `1`. -/
lemma sum_normalizedField (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ j : Fin 4, normalizedField β γ μ ω x j = 0 := by
  rw [Fin.sum_univ_four]
  simp only [normalizedField_apply_zero, normalizedField_apply_one, normalizedField_apply_two,
    normalizedField_apply_three]
  ring

/-- Whenever `totalPop x = 1`, `normalizedField` coincides with `vectorField`. -/
lemma normalizedField_eq_vectorField_of_totalPop_eq_one {β γ μ ω : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : totalPop x = 1) :
    normalizedField β γ μ ω x = vectorField β γ μ ω x := by
  have hden : 1 - x 3 = livingPop x := by
    have hsum := totalPop_eq_livingPop_add x
    rw [hx] at hsum
    linarith
  refine euclid4_ext ?_ ?_ ?_ ?_
  · simp only [normalizedField_apply_zero, vectorField_apply_zero, hden]
  · simp only [normalizedField_apply_one, vectorField_apply_one, hden]
  · simp only [normalizedField_apply_two, vectorField_apply_two]
  · simp only [normalizedField_apply_three, vectorField_apply_three]

/-- `vectorField` is homogeneous of degree `1` under scalar multiplication. -/
lemma vectorField_smul (β γ μ ω c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    vectorField β γ μ ω (c • x) = c • vectorField β γ μ ω x := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine euclid4_ext ?_ ?_ ?_ ?_ <;>
      simp only [zero_smul, PiLp.zero_apply, vectorField_apply_zero, vectorField_apply_one,
        vectorField_apply_two, vectorField_apply_three, livingPop_eq, mul_zero, add_zero, div_zero,
        sub_self]
  · have hNL : livingPop (c • x) = c * livingPop x := by
      simp only [livingPop_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    have hinc : (c * x 0) * (c * x 1) / livingPop (c • x) = c * (x 0 * x 1 / livingPop x) := by
      rw [hNL]
      calc (c * x 0) * (c * x 1) / (c * livingPop x)
        _ = (c * (c * (x 0 * x 1))) / (c * livingPop x) := by ring
        _ = (c * (x 0 * x 1)) / livingPop x := mul_div_mul_left (c * (x 0 * x 1)) (livingPop x) hc
        _ = c * (x 0 * x 1 / livingPop x) := mul_div_assoc c (x 0 * x 1) (livingPop x)
    refine euclid4_ext ?_ ?_ ?_ ?_
    · simp only [vectorField_apply_zero, PiLp.smul_apply, smul_eq_mul, hinc]; ring
    · simp only [vectorField_apply_one, PiLp.smul_apply, smul_eq_mul, hinc]; ring
    · simp only [vectorField_apply_two, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [vectorField_apply_three, PiLp.smul_apply, smul_eq_mul]; ring

/-- When `totalPop x ≠ 0`, `normalizedField` at `normalizeState x` equals
`(totalPop x)⁻¹ • vectorField β γ μ ω x`. -/
lemma normalizedField_normalizeState {β γ μ ω : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : totalPop x ≠ 0) :
    normalizedField β γ μ ω (normalizeState x) = (totalPop x)⁻¹ • vectorField β γ μ ω x := by
  rw [normalizedField_eq_vectorField_of_totalPop_eq_one (totalPop_normalizeState hx),
    normalizeState_def, vectorField_smul]

/-- The Koopman-ready normalized SIRSD vector field `normalizedField β γ μ ω` is `C^∞` on
`normalizedDomain`. -/
theorem contDiffOn_normalizedField (β γ μ ω : ℝ) :
    ContDiffOn ℝ ⊤ (normalizedField β γ μ ω) normalizedDomain := by
  let e : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  let f : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ := fun x j ↦
    match j with
    | 0 => -β * (x 0 * x 1 / (1 - x 3)) + ω * x 2
    | 1 => β * (x 0 * x 1 / (1 - x 3)) - (γ + μ) * x 1
    | 2 => γ * x 1 - ω * x 2
    | 3 => μ * x 1
  have hcoord (j : Fin 4) :
      ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) normalizedDomain :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).contDiffOn
  have hden : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 - x 3) normalizedDomain :=
    contDiffOn_const.sub (hcoord 3)
  have hinc : ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 * x 1 / (1 - x 3)) normalizedDomain :=
    ((hcoord 0).mul (hcoord 1)).div hden fun x hx ↦
      sub_ne_zero.mpr (mem_normalizedDomain_iff.mp hx).ne'
  have hf : ContDiffOn ℝ ⊤ f normalizedDomain := by
    rw [contDiffOn_pi]
    intro j
    fin_cases j
    · exact (contDiffOn_const.mul hinc).add (contDiffOn_const.mul (hcoord 2))
    · exact (contDiffOn_const.mul hinc).sub (contDiffOn_const.mul (hcoord 1))
    · exact (contDiffOn_const.mul (hcoord 1)).sub (contDiffOn_const.mul (hcoord 2))
    · exact contDiffOn_const.mul (hcoord 1)
  change ContDiffOn ℝ ⊤ (e ∘ f) normalizedDomain
  exact e.contDiff.comp_contDiffOn hf

private noncomputable def basis4 (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ if j = k then 1 else 0

private lemma toLp_eq_sum_basis4 (v : Fin 4 → ℝ) :
    WithLp.toLp 2 v = v 0 • basis4 0 + v 1 • basis4 1 + v 2 • basis4 2 + v 3 • basis4 3 := by
  refine euclid4_ext ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basis4] <;>
    norm_num

private lemma hasDerivWithinAt_euclid4_iff {f : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ}
    {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ WithLp.toLp 2 (f τ)) (WithLp.toLp 2 v) S t ↔
      ∀ j : Fin 4, HasDerivWithinAt (fun τ ↦ f τ j) (v j) S t := by
  constructor
  · intro h j
    change HasDerivWithinAt (EuclideanSpace.proj j ∘ fun τ ↦ WithLp.toLp 2 (f τ))
      (EuclideanSpace.proj j (WithLp.toLp 2 v)) S t
    exact (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hfun : (fun τ ↦ WithLp.toLp 2 (f τ)) =
        (fun τ ↦ f τ 0 • basis4 0 + f τ 1 • basis4 1 + f τ 2 • basis4 2 + f τ 3 • basis4 3) :=
      funext fun τ ↦ toLp_eq_sum_basis4 (f τ)
    rw [hfun, toLp_eq_sum_basis4 v]
    exact ((((h 0).smul_const (basis4 0)).add ((h 1).smul_const (basis4 1))).add
      ((h 2).smul_const (basis4 2))).add ((h 3).smul_const (basis4 3))

/-- **Equivalence between the normalized 3-compartment system with `d(t) = 1 - s(t) - i(t) - r(t)`
and the Koopman-ready 4-compartment system**: for any functions `s, i, r, d : ℝ → ℝ` satisfying
`d τ = 1 - s τ - i τ - r τ` on `S` and any `t ∈ S`, the assembled trajectory
`x τ = (s τ, i τ, r τ, d τ)` satisfies `totalPop (x τ) = 1` on `S` and solves
`HasDerivWithinAt x (normalizedField β γ μ ω (x t)) S t` if and only if `(s, i, r)` solve the
normalized 3-compartment ODE with `1 - d t` in the incidence denominator. -/
theorem hasDerivWithinAt_normalizedField_iff_reduced_coords {β γ μ ω : ℝ}
    {s i r d : ℝ → ℝ} {S : Set ℝ} {t : ℝ} (ht : t ∈ S)
    (hd : ∀ τ ∈ S, d τ = 1 - s τ - i τ - r τ) :
    let x : ℝ → EuclideanSpace ℝ (Fin 4) := fun τ ↦
      WithLp.toLp 2 fun j : Fin 4 ↦
        match j with
        | 0 => s τ
        | 1 => i τ
        | 2 => r τ
        | 3 => d τ
    totalPop (x t) = 1 ∧
      (HasDerivWithinAt x (normalizedField β γ μ ω (x t)) S t ↔
        HasDerivWithinAt s (-β * (s t * i t / (1 - d t)) + ω * r t) S t ∧
        HasDerivWithinAt i (β * (s t * i t / (1 - d t)) - (γ + μ) * i t) S t ∧
        HasDerivWithinAt r (γ * i t - ω * r t) S t) := by
  intro x
  have htot : totalPop (x t) = 1 := by
    rw [totalPop_eq]
    change s t + i t + r t + d t = 1
    rw [hd t ht]
    ring
  refine ⟨htot, ?_⟩
  let f : ℝ → Fin 4 → ℝ := fun τ j ↦
    match j with
    | 0 => s τ
    | 1 => i τ
    | 2 => r τ
    | 3 => d τ
  let v : Fin 4 → ℝ := fun j ↦
    match j with
    | 0 => -β * (s t * i t / (1 - d t)) + ω * r t
    | 1 => β * (s t * i t / (1 - d t)) - (γ + μ) * i t
    | 2 => γ * i t - ω * r t
    | 3 => μ * i t
  have hvf : normalizedField β γ μ ω (x t) = WithLp.toLp 2 v := by
    refine euclid4_ext ?_ ?_ ?_ ?_
    · exact normalizedField_apply_zero β γ μ ω (x t)
    · exact normalizedField_apply_one β γ μ ω (x t)
    · exact normalizedField_apply_two β γ μ ω (x t)
    · exact normalizedField_apply_three β γ μ ω (x t)
  rw [hvf]
  change HasDerivWithinAt (fun τ ↦ WithLp.toLp 2 (f τ)) (WithLp.toLp 2 v) S t ↔ _
  rw [hasDerivWithinAt_euclid4_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨hs, hi, hr⟩ j
    fin_cases j
    · exact hs
    · exact hi
    · exact hr
    · have hsum : HasDerivWithinAt (fun τ ↦ 1 - s τ - i τ - r τ) (μ * i t) S t := by
        have h1 := (((hasDerivWithinAt_const t S (1 : ℝ)).sub hs).sub hi).sub hr
        exact h1.congr_deriv (by ring)
      exact hsum.congr hd (hd t ht)

/-- **Lifted Koopman-ready equivalence**: `τ ↦ liftLiving 1 (u τ)` solves `normalizedField`
at `t` if and only if `u` solves `reducedVectorField` at `t`. -/
theorem hasDerivAt_liftLiving_one_normalizedField_iff {β γ μ ω : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt (fun τ ↦ liftLiving 1 (u τ))
        (normalizedField β γ μ ω (liftLiving 1 (u t))) t ↔
      HasDerivAt u (reducedVectorField β γ μ ω (u t)) t := by
  rw [normalizedField_eq_vectorField_of_totalPop_eq_one (totalPop_liftLiving 1 (u t)),
    hasDerivAt_liftLiving_vectorField_iff]

/-- **Global `[0, ∞)` coordinate equivalence**: when `d t = 1 - s t - i t - r t` for all
`t ∈ Ici 0`, `x t = (s t, i t, r t, d t)` satisfies `totalPop (x t) = 1` and solves
`normalizedField` on `Ici 0` if and only if `(s, i, r)` solves the normalized
three-compartment SIRSD equations on `Ici 0`. -/
theorem sol_Ici_normalizedField_iff_reduced_coords {β γ μ ω : ℝ} {s i r d : ℝ → ℝ}
    (hd : ∀ t ∈ Ici (0 : ℝ), d t = 1 - s t - i t - r t) :
    let x : ℝ → EuclideanSpace ℝ (Fin 4) := fun τ ↦
      WithLp.toLp 2 fun j : Fin 4 ↦
        match j with | 0 => s τ | 1 => i τ | 2 => r τ | 3 => d τ
    (∀ t ∈ Ici (0 : ℝ),
      totalPop (x t) = 1 ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t) ↔
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-β * (s t * i t / (1 - d t)) + ω * r t) (Ici 0) t ∧
        HasDerivWithinAt i (β * (s t * i t / (1 - d t)) - (γ + μ) * i t) (Ici 0) t ∧
        HasDerivWithinAt r (γ * i t - ω * r t) (Ici 0) t) := by
  intro x
  constructor
  · intro h t ht
    exact (hasDerivWithinAt_normalizedField_iff_reduced_coords ht hd).2.mp (h t ht).2
  · intro h t ht
    have hpt := hasDerivWithinAt_normalizedField_iff_reduced_coords (β := β) (γ := γ) (μ := μ)
      (ω := ω) ht hd
    exact ⟨hpt.1, hpt.2.mpr (h t ht)⟩

private lemma totalPop_eq_one_of_normalizedField_Ico {β γ μ ω T : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 4)} (hy0 : totalPop (y 0) = 1)
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) : totalPop (y t) = 1 :=
  (totalPop_eq_const_of_field_Ico
    (normalizedField β γ μ ω) (sum_normalizedField β γ μ ω) hy ht).trans hy0

private lemma scaled_derivWithin_step {β γ μ ω : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hx₀ : 0 < totalPop x₀) {x : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hxtot : totalPop (x t) = totalPop x₀) :
    let y : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ (totalPop x₀)⁻¹ • x s
    totalPop (y t) = 1 ∧
      (y t ∈ normalizedDomain ↔ x t ∈ livingDomain) ∧
      normalizedField β γ μ ω (y t) = (totalPop x₀)⁻¹ • vectorField β γ μ ω (x t) := by
  intro y
  have hne : totalPop x₀ ≠ 0 := hx₀.ne'
  have hytot : totalPop (y t) = 1 := by
    rw [totalPop_def]
    simp only [y, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← totalPop_def, hxtot]
    exact inv_mul_cancel₀ hne
  have hdom : y t ∈ normalizedDomain ↔ x t ∈ livingDomain := by
    rw [mem_normalizedDomain_iff, mem_livingDomain_iff]
    simp only [y, PiLp.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, div_lt_one hx₀, ← hxtot, totalPop_eq_livingPop_add]
    constructor <;> intro h <;> linarith
  have hvf : normalizedField β γ μ ω (y t) = (totalPop x₀)⁻¹ • vectorField β γ μ ω (x t) := by
    rw [normalizedField_eq_vectorField_of_totalPop_eq_one hytot]
    exact vectorField_smul β γ μ ω (totalPop x₀)⁻¹ (x t)
  exact ⟨hytot, hdom, hvf⟩

/-- **Finite-horizon scaling equivalence (`Ico 0 T`)**: for `0 < totalPop x₀`, the scaled curve
`y t = (totalPop x₀)⁻¹ • x t` stays in `normalizedDomain` and solves `normalizedField`
on `[0, T)` with `y 0 = normalizeState x₀` if and only if `x` stays in `livingDomain` and
solves `vectorField` on `[0, T)` with `x 0 = x₀`. -/
theorem normalized_sol_Ico_iff_vectorField_sol_Ico {β γ μ ω T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : 0 < totalPop x₀)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} :
    let y : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (totalPop x₀)⁻¹ • x t
    (y 0 = normalizeState x₀ ∧
      ∀ t ∈ Ico 0 T,
        y t ∈ normalizedDomain ∧ HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) ↔
      (x 0 = x₀ ∧
        ∀ t ∈ Ico 0 T,
          x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t) := by
  intro y
  have hne : totalPop x₀ ≠ 0 := hx₀.ne'
  have hinit : y 0 = normalizeState x₀ ↔ x 0 = x₀ := by
    rw [normalizeState_def]
    exact ⟨fun h ↦ smul_right_injective (EuclideanSpace ℝ (Fin 4)) (inv_ne_zero hne) h,
      fun h ↦ congrArg ((totalPop x₀)⁻¹ • ·) h⟩
  constructor
  · rintro ⟨hy0, hy⟩
    have hx0 : x 0 = x₀ := hinit.mp hy0
    refine ⟨hx0, fun t ht ↦ ?_⟩
    have hy0_tot : totalPop (y 0) = 1 := by
      rw [hy0]
      exact totalPop_normalizeState hne
    have hytot : totalPop (y t) = 1 :=
      totalPop_eq_one_of_normalizedField_Ico hy0_tot (fun s hs ↦ (hy s hs).2) ht
    have hxtot : totalPop (x t) = totalPop x₀ := by
      rw [totalPop_def] at hytot ⊢
      simp only [y, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hytot
      have hmul := congrArg (totalPop x₀ * ·) hytot
      rwa [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at hmul
    obtain ⟨-, hdom, hvf⟩ := scaled_derivWithin_step hx₀ hxtot
    refine ⟨hdom.mp (hy t ht).1, ?_⟩
    have hsc := (hy t ht).2.const_smul (totalPop x₀)
    have hfun : totalPop x₀ • y = x := funext fun s ↦ by
      simp only [Pi.smul_apply, y, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [hfun, hvf, smul_smul, mul_inv_cancel₀ hne, one_smul] at hsc
    exact hsc
  · rintro ⟨hx0, hx⟩
    have hy0 : y 0 = normalizeState x₀ := hinit.mpr hx0
    refine ⟨hy0, fun t ht ↦ ?_⟩
    have hxtot : totalPop (x t) = totalPop x₀ := by
      have h := totalPop_eq_const_of_vectorField_Ico (fun s hs ↦ (hx s hs).2) ht
      rwa [hx0] at h
    obtain ⟨-, hdom, hvf⟩ := scaled_derivWithin_step hx₀ hxtot
    refine ⟨hdom.mpr (hx t ht).1, ?_⟩
    rw [hvf]
    exact (hx t ht).2.const_smul (totalPop x₀)⁻¹

/-- **Global scaling equivalence (`Ici 0`, `HasDerivWithinAt`)**: for `0 < totalPop x₀`,
`y t = (totalPop x₀)⁻¹ • x t` stays in `normalizedDomain` and solves `normalizedField`
on `[0, ∞)` with `y 0 = normalizeState x₀` if and only if `x` stays in `livingDomain` and
solves `vectorField` on `[0, ∞)` with `x 0 = x₀`. -/
theorem normalized_sol_Ici_iff_vectorField_sol_Ici {β γ μ ω : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : 0 < totalPop x₀)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} :
    let y : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (totalPop x₀)⁻¹ • x t
    (y 0 = normalizeState x₀ ∧
      ∀ t ∈ Ici (0 : ℝ),
        y t ∈ normalizedDomain ∧ HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) ↔
      (x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t) := by
  intro y
  constructor
  · rintro ⟨hy0, hy⟩
    exact ⟨((normalized_sol_Ico_iff_vectorField_sol_Ico (T := 1) hx₀).mp
        ⟨hy0, fun t ht ↦ hy t ht.1⟩).1,
      fun t ht ↦ ((normalized_sol_Ico_iff_vectorField_sol_Ico (T := t + 1) hx₀).mp
        ⟨hy0, fun s hs ↦ hy s hs.1⟩).2 t ⟨ht, lt_add_one t⟩⟩
  · rintro ⟨hx0, hx⟩
    exact ⟨((normalized_sol_Ico_iff_vectorField_sol_Ico (T := 1) hx₀).mpr
        ⟨hx0, fun t ht ↦ hx t ht.1⟩).1,
      fun t ht ↦ ((normalized_sol_Ico_iff_vectorField_sol_Ico (T := t + 1) hx₀).mpr
        ⟨hx0, fun s hs ↦ hx s hs.1⟩).2 t ⟨ht, lt_add_one t⟩⟩

/-- **Global scaling equivalence (`Ici 0`, `HasDerivAt`)**: for `0 < totalPop x₀`,
`y t = (totalPop x₀)⁻¹ • x t` stays in `normalizedDomain` and solves `HasDerivAt` for
`normalizedField` on `[0, ∞)` with `y 0 = normalizeState x₀` if and only if `x` stays in
`livingDomain` and solves `HasDerivAt` for `vectorField` on `[0, ∞)` with
`x 0 = x₀`. -/
theorem normalized_hasDerivAt_Ici_iff_vectorField_hasDerivAt_Ici {β γ μ ω : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : 0 < totalPop x₀)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} :
    let y : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (totalPop x₀)⁻¹ • x t
    (y 0 = normalizeState x₀ ∧
      ∀ t ∈ Ici (0 : ℝ),
        y t ∈ normalizedDomain ∧ HasDerivAt y (normalizedField β γ μ ω (y t)) t) ↔
      (x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          x t ∈ livingDomain ∧ HasDerivAt x (vectorField β γ μ ω (x t)) t) := by
  intro y
  have hne : totalPop x₀ ≠ 0 := hx₀.ne'
  constructor
  · rintro ⟨hy0, hy⟩
    have hw := (normalized_sol_Ici_iff_vectorField_sol_Ici hx₀).mp
      ⟨hy0, fun t ht ↦ ⟨(hy t ht).1, (hy t ht).2.hasDerivWithinAt⟩⟩
    refine ⟨hw.1, fun t ht ↦ ⟨(hw.2 t ht).1, ?_⟩⟩
    have hxtot : totalPop (x t) = totalPop x₀ := hw.1 ▸
      totalPop_eq_const_of_vectorField_Ico (T := t + 1)
        (fun s hs ↦ (hw.2 s hs.1).2) ⟨ht, lt_add_one t⟩
    obtain ⟨-, -, hvf⟩ := scaled_derivWithin_step hx₀ hxtot
    have hsc := (hy t ht).2.const_smul (totalPop x₀)
    have hfun : totalPop x₀ • y = x := funext fun s ↦ by
      simp only [Pi.smul_apply, y, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rwa [hfun, hvf, smul_smul, mul_inv_cancel₀ hne, one_smul] at hsc
  · rintro ⟨hx0, hx⟩
    have hw := (normalized_sol_Ici_iff_vectorField_sol_Ici hx₀).mpr
      ⟨hx0, fun t ht ↦ ⟨(hx t ht).1, (hx t ht).2.hasDerivWithinAt⟩⟩
    refine ⟨hw.1, fun t ht ↦ ⟨(hw.2 t ht).1, ?_⟩⟩
    have hxtot : totalPop (x t) = totalPop x₀ := hx0 ▸
      totalPop_eq_const_of_vectorField_Ico (T := t + 1)
        (fun s hs ↦ (hx s hs.1).2.hasDerivWithinAt) ⟨ht, lt_add_one t⟩
    obtain ⟨-, -, hvf⟩ := scaled_derivWithin_step hx₀ hxtot
    rw [hvf]
    exact (hx t ht).2.const_smul (totalPop x₀)⁻¹

end NormalizationAndKoopman

/-! ## Epidemic Simplex and Global Well-Posedness on All of `S` -/

section EpidemicSimplexAndGlobal

/-- The epidemic simplex `S = {x ∈ EuclideanSpace ℝ (Fin 4) | (∀ j, 0 ≤ x j) ∧ totalPop x = 1 ∧
x 3 < 1}` of normalized states with nonnegative compartments and strictly positive living
fraction `1 - x 3 > 0`. -/
def epidemicSimplex : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | (∀ j : Fin 4, 0 ≤ x j) ∧ totalPop x = 1 ∧ x 3 < 1}

/-- Defining equality for `epidemicSimplex`. -/
lemma epidemicSimplex_def :
    epidemicSimplex =
      {x : EuclideanSpace ℝ (Fin 4) | (∀ j : Fin 4, 0 ≤ x j) ∧ totalPop x = 1 ∧ x 3 < 1} :=
  rfl

/-- Membership characterization for `epidemicSimplex`. -/
@[simp, grind =]
lemma mem_epidemicSimplex_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ epidemicSimplex ↔ (∀ j : Fin 4, 0 ≤ x j) ∧ totalPop x = 1 ∧ x 3 < 1 := Iff.rfl

/-- Every point of `epidemicSimplex` belongs to `normalizedDomain`. -/
lemma epidemicSimplex_subset_normalizedDomain : epidemicSimplex ⊆ normalizedDomain :=
  fun _ hx ↦ hx.2.2

/-- Every point of `epidemicSimplex` belongs to `livingDomain`. -/
lemma epidemicSimplex_subset_livingDomain : epidemicSimplex ⊆ livingDomain := fun _ hx ↦
  (mem_livingDomain_iff_mem_normalizedDomain_of_totalPop_eq_one hx.2.1).mpr hx.2.2

/-- Every point of `epidemicSimplex` belongs to `ODE.massSimplex (Fin 4) 1`. -/
lemma epidemicSimplex_subset_massSimplex : epidemicSimplex ⊆ ODE.massSimplex (Fin 4) 1 :=
  fun _ hx ↦ ⟨hx.1, (totalPop_def _).symm.trans hx.2.1⟩

/-- Every nonnegative state `x ∈ livingDomain` normalizes into `epidemicSimplex`. -/
lemma normalizeState_mem_epidemicSimplex {x : EuclideanSpace ℝ (Fin 4)}
    (hx_nonneg : ∀ j : Fin 4, 0 ≤ x j) (hx_dom : x ∈ livingDomain) :
    normalizeState x ∈ epidemicSimplex := by
  have htot : 0 < totalPop x := by
    rw [totalPop_eq_livingPop_add]
    linarith [mem_livingDomain_iff.mp hx_dom, hx_nonneg 3]
  refine ⟨fun j ↦ ?_, totalPop_normalizeState htot.ne', ?_⟩
  · rw [normalizeState_apply]
    exact div_nonneg (hx_nonneg j) htot.le
  · exact (normalizeState_mem_normalizedDomain_iff htot).mpr hx_dom

/-- Every admissible initial state `x₀` (`IsAdmissibleInit x₀`) normalizes into
`epidemicSimplex`. -/
lemma IsAdmissibleInit.normalizeState_mem_epidemicSimplex {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hx₀ : IsAdmissibleInit x₀) : normalizeState x₀ ∈ epidemicSimplex := by
  refine Papers.arxiv_2508_16766.normalizeState_mem_epidemicSimplex
    (fun j ↦ ?_) hx₀.mem_livingDomain
  fin_cases j
  · exact hx₀.1.le
  · exact hx₀.2.1.le
  · exact hx₀.2.2.1
  · exact hx₀.2.2.2

private lemma continuousOn_norm_sol_Icc {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {b : ℝ} (hb : b ∈ Ico 0 T) :
    ContinuousOn x (Icc 0 b) := fun s hs ↦
  ((hx s ⟨hs.1, hs.2.trans_lt hb.2⟩).2.continuousWithinAt).mono Icc_subset_Ici_self

private lemma continuousOn_norm_coord_Icc {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    (j : Fin 4) {b : ℝ} (hb : b ∈ Ico 0 T) :
    ContinuousOn (fun s ↦ x s j) (Icc 0 b) :=
  (EuclideanSpace.proj j).continuous.comp_continuousOn (continuousOn_norm_sol_Icc hx hb)

private lemma hasDerivAt_norm_coord_Ioo {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    (j : Fin 4) {b : ℝ} (hb : b ∈ Ico 0 T) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    HasDerivAt (fun r ↦ x r j) (normalizedField β γ μ ω (x s) j) s := by
  have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans hb.2⟩
  have hx_at : HasDerivAt x (normalizedField β γ μ ω (x s)) s :=
    (hx s hs_Ico).2.hasDerivAt (Ici_mem_nhds hs.1)
  change HasDerivAt (EuclideanSpace.proj j ∘ x)
    (EuclideanSpace.proj j (normalizedField β γ μ ω (x s))) s
  exact (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt s hx_at

private lemma exists_last_nonneg_of_continuousOn {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf0 : 0 ≤ f 0) (hft : f t < 0) :
    ∃ tstar ∈ Ico 0 t, f tstar = 0 ∧ ∀ s ∈ Ioc tstar t, f s < 0 := by
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ f s}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hf0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hneg : ∀ s ∈ Ioc tstar t, f s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hle : f tstar ≤ 0 := by
    have hcont : ContinuousWithinAt f (Ioc tstar t) tstar :=
      (hf tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc tstar t] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]
      infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hle hmem.2, hneg⟩

private lemma hasDerivAt_exp_mul_norm {f : ℝ → ℝ} {f' C s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ Real.exp (C * r) * f r) (Real.exp (C * s) * (f' + C * f s)) s := by
  have hexp : HasDerivAt (fun r ↦ Real.exp (C * r)) (C * Real.exp (C * s)) s := by
    simpa only [mul_one, mul_comm (Real.exp (C * s)) C] using
      ((hasDerivAt_id' s).const_mul C).exp
  exact (hexp.mul hf).congr_deriv (by ring)

private lemma exp_mul_monotone_of_deriv {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hnonneg : ∀ s ∈ Ioo a b, 0 ≤ f' s + C * f s) :
    Real.exp (C * a) * f a ≤ Real.exp (C * b) * f b := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (C * s) * f s
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp (C * s) * (f' s + C * f s)
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul hf_cont
  have hΦ_deriv : ∀ s ∈ interior (Icc a b), HasDerivWithinAt Φ (Φ' s) (interior (Icc a b)) s :=
    fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hasDerivAt_exp_mul_norm (hf_deriv s hs)).hasDerivWithinAt
  have hΦ_nonneg : ∀ s ∈ interior (Icc a b), 0 ≤ Φ' s := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact mul_nonneg (Real.exp_pos _).le (hnonneg s hs)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hΦ_cont hΦ_deriv hΦ_nonneg
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Conservation of total normalized population on `[0, T)`**: along any solution of
`normalizedField` starting at `x₀ ∈ epidemicSimplex` (or any `totalPop x₀ = 1`),
`totalPop (x t) = 1` for all `t ∈ Set.Ico 0 T`. -/
theorem totalPop_eq_one_of_normalized_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalPop (x t) = 1 :=
  totalPop_eq_one_of_normalizedField_Ico (hx0 ▸ hx₀.2.1) (fun s hs ↦ (hx s hs).2) ht

/-- **Nonnegativity of infected proportion on `[0, T)`**: along any solution starting at
`x₀ ∈ epidemicSimplex` (including `x₀ 1 = 0`), `0 ≤ x t 1` for all `t ∈ Set.Ico 0 T`. -/
theorem normalized_infected_nonneg_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ x t 1 := by
  by_contra hnot
  obtain ⟨tstar, htstar, htstar_zero, hneg_after⟩ := exists_last_nonneg_of_continuousOn ht.1
    (continuousOn_norm_coord_Icc hx 1 ht) (by simpa only [hx0] using hx₀.1 1) (not_le.mp hnot)
  let g : ℝ → ℝ := fun s ↦ β * (x s 0 / (1 - x s 3)) - (γ + μ)
  have hg_cont : ContinuousOn g (Icc tstar t) := by
    have hsub : Icc tstar t ⊆ Icc 0 t := Icc_subset_Icc_left htstar.1
    have hden_cont : ContinuousOn (fun s ↦ 1 - x s 3) (Icc tstar t) :=
      continuousOn_const.sub ((continuousOn_norm_coord_Icc hx 3 ht).mono hsub)
    have hden_ne : ∀ s ∈ Icc tstar t, 1 - x s 3 ≠ 0 := fun s hs ↦
      sub_ne_zero.mpr (mem_normalizedDomain_iff.mp
        (hx s ⟨htstar.1.trans hs.1, hs.2.trans_lt ht.2⟩).1).ne'
    exact (continuousOn_const.mul
      (((continuousOn_norm_coord_Icc hx 0 ht).mono hsub).div hden_cont hden_ne)).sub
      continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hmono := exp_mul_monotone_of_deriv (C := -C) htstar.2.le
    ((continuousOn_norm_coord_Icc hx 1 ht).mono (Icc_subset_Icc_left htstar.1))
    (fun s hs ↦ hasDerivAt_norm_coord_Ioo hx 1 ht ⟨htstar.1.trans_lt hs.1, hs.2⟩)
    (fun s hs ↦ by
      have hxs1_neg : x s 1 < 0 := hneg_after s ⟨hs.1, hs.2.le⟩
      have hCg : g s ≤ C := by
        have hab := hC s (Ioo_subset_Icc_self hs)
        rw [Real.norm_eq_abs] at hab
        exact (abs_le.mp hab).2
      have hvf : normalizedField β γ μ ω (x s) 1 = g s * x s 1 := by
        simp only [normalizedField_apply_one, g]
        ring
      rw [hvf]
      have hdiff : g s * x s 1 + -C * x s 1 = (g s - C) * x s 1 := by ring
      rw [hdiff]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hCg) hxs1_neg.le)
  rw [htstar_zero, mul_zero] at hmono
  have hneg_rhs : Real.exp (-C * t) * x t 1 < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (not_le.mp hnot)
  linarith

/-- **Nonnegativity of recovered proportion on `[0, T)`**: when `0 ≤ γ`, along any solution
starting at `x₀ ∈ epidemicSimplex`, `0 ≤ x t 2` for all `t ∈ Set.Ico 0 T`. -/
theorem normalized_recovered_nonneg_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ x t 2 := by
  have hmono := exp_mul_monotone_of_deriv (C := ω) ht.1
    (continuousOn_norm_coord_Icc hx 2 ht)
    (fun s hs ↦ hasDerivAt_norm_coord_Ioo hx 2 ht hs)
    (fun s hs ↦ by
      have hI : 0 ≤ x s 1 := normalized_infected_nonneg_of_sol hx₀ hx0 hx ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [normalizedField_apply_two]
      have hid : γ * x s 1 - ω * x s 2 + ω * x s 2 = γ * x s 1 := by ring
      rw [hid]
      exact mul_nonneg hγ hI)
  have h0 : 0 ≤ Real.exp (ω * 0) * x 0 2 := by
    rw [mul_zero, Real.exp_zero, one_mul, hx0]
    exact hx₀.1 2
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (h0.trans hmono)

/-- **Nonnegativity of susceptible proportion on `[0, T)`**: when `0 ≤ β`, `0 ≤ γ`, and `0 ≤ ω`,
along any solution starting at `x₀ ∈ epidemicSimplex` (including `x₀ 0 = 0`), `0 ≤ x t 0`
for all `t ∈ Set.Ico 0 T`. -/
theorem normalized_susceptible_nonneg_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hω : 0 ≤ ω)
    (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ x t 0 := by
  by_contra hnot
  obtain ⟨tstar, htstar, htstar_zero, hneg_after⟩ := exists_last_nonneg_of_continuousOn ht.1
    (continuousOn_norm_coord_Icc hx 0 ht) (by simpa only [hx0] using hx₀.1 0) (not_le.mp hnot)
  have hmono := exp_mul_monotone_of_deriv (C := 0) htstar.2.le
    ((continuousOn_norm_coord_Icc hx 0 ht).mono (Icc_subset_Icc_left htstar.1))
    (fun s hs ↦ hasDerivAt_norm_coord_Ioo hx 0 ht ⟨htstar.1.trans_lt hs.1, hs.2⟩)
    (fun s hs ↦ by
      have hs_Ico : s ∈ Ico 0 T := ⟨htstar.1.trans hs.1.le, hs.2.trans ht.2⟩
      have hS : x s 0 < 0 := hneg_after s ⟨hs.1, hs.2.le⟩
      have hI : 0 ≤ x s 1 := normalized_infected_nonneg_of_sol hx₀ hx0 hx hs_Ico
      have hR : 0 ≤ x s 2 := normalized_recovered_nonneg_of_sol hγ hx₀ hx0 hx hs_Ico
      have hden_pos : 0 < 1 - x s 3 := sub_pos.mpr (mem_normalizedDomain_iff.mp (hx s hs_Ico).1)
      have hterm1 : 0 ≤ -β * (x s 0 * x s 1 / (1 - x s 3)) := by
        have hfrac : x s 0 * x s 1 / (1 - x s 3) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hS.le hI) hden_pos.le
        nlinarith
      simp only [normalizedField_apply_zero, zero_mul, add_zero]
      exact add_nonneg hterm1 (mul_nonneg hω hR))
  simp only [zero_mul, Real.exp_zero, one_mul, htstar_zero] at hmono
  linarith [not_le.mp hnot]

/-- **Monotonicity of deceased proportion on `[0, T)`**: when `0 ≤ μ`, along any solution
starting at `x₀ ∈ epidemicSimplex`, `x₀ 3 ≤ x t 3` for all `t ∈ Set.Ico 0 T`. -/
theorem normalized_deceased_ge_init_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hμ : 0 ≤ μ) (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    x₀ 3 ≤ x t 3 := by
  have hmono := exp_mul_monotone_of_deriv (C := 0) ht.1
    (continuousOn_norm_coord_Icc hx 3 ht)
    (fun s hs ↦ hasDerivAt_norm_coord_Ioo hx 3 ht hs)
    (fun s hs ↦ by
      have hI : 0 ≤ x s 1 := normalized_infected_nonneg_of_sol hx₀ hx0 hx ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [normalizedField_apply_three, zero_mul, add_zero]
      exact mul_nonneg hμ hI)
  simpa only [zero_mul, Real.exp_zero, one_mul, hx0] using hmono

/-- **Nonnegativity of deceased proportion on `[0, T)`**: when `0 ≤ μ`, along any solution
starting at `x₀ ∈ epidemicSimplex`, `0 ≤ x t 3` for all `t ∈ Set.Ico 0 T`. -/
theorem normalized_deceased_nonneg_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hμ : 0 ≤ μ) (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ x t 3 :=
  (hx₀.1 3).trans (normalized_deceased_ge_init_of_sol hμ hx₀ hx0 hx ht)

/-- **Exponential lower bound on living proportion `1 - d(t)` on `[0, T)`**: when `0 ≤ β, γ, μ, ω`,
along any solution starting at `x₀ ∈ epidemicSimplex`,
`(1 - x₀ 3) * Real.exp (-μ * t) ≤ 1 - x t 3` for all `t ∈ Set.Ico 0 T`. -/
theorem one_sub_deceased_ge_exp_of_normalized_sol {β γ μ ω T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω)
    (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (1 - x₀ 3) * Real.exp (-μ * t) ≤ 1 - x t 3 := by
  have hmono := exp_mul_monotone_of_deriv (f := fun s ↦ 1 - x s 3) (f' := fun s ↦ -μ * x s 1)
    (C := μ) ht.1 (continuousOn_const.sub (continuousOn_norm_coord_Icc hx 3 ht))
    (fun s hs ↦ by
      have hd3 := hasDerivAt_norm_coord_Ioo hx 3 ht hs
      simp only [normalizedField_apply_three] at hd3
      exact ((hasDerivAt_const s (1 : ℝ)).sub hd3).congr_deriv (by ring))
    (fun s hs ↦ by
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hS := normalized_susceptible_nonneg_of_sol hβ hγ hω hx₀ hx0 hx hs_Ico
      have hR := normalized_recovered_nonneg_of_sol hγ hx₀ hx0 hx hs_Ico
      have htot := totalPop_eq_one_of_normalized_sol hx₀ hx0 hx hs_Ico
      rw [totalPop_eq] at htot
      have hI_le : x s 1 ≤ 1 - x s 3 := by linarith
      nlinarith)
  rw [mul_zero, Real.exp_zero, one_mul, hx0] at hmono
  calc (1 - x₀ 3) * Real.exp (-μ * t)
    _ ≤ (Real.exp (μ * t) * (1 - x t 3)) * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
    _ = (1 - x t 3) * (Real.exp (μ * t) * Real.exp (-μ * t)) := by ring
    _ = 1 - x t 3 := by
        rw [← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero, mul_one]

/-- **Forward invariance of the epidemic simplex on `[0, T)`**: when `0 ≤ β, γ, μ, ω`, any
solution starting at `x₀ ∈ epidemicSimplex` stays in `epidemicSimplex` on
`Set.Ico 0 T`. -/
theorem mem_epidemicSimplex_of_normalized_sol {β γ μ ω T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω)
    (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t ∈ epidemicSimplex := by
  refine ⟨fun j ↦ ?_, totalPop_eq_one_of_normalized_sol hx₀ hx0 hx ht,
    mem_normalizedDomain_iff.mp (hx t ht).1⟩
  fin_cases j
  · exact normalized_susceptible_nonneg_of_sol hβ hγ hω hx₀ hx0 hx ht
  · exact normalized_infected_nonneg_of_sol hx₀ hx0 hx ht
  · exact normalized_recovered_nonneg_of_sol hγ hx₀ hx0 hx ht
  · exact normalized_deceased_nonneg_of_sol hμ hx₀ hx0 hx ht

/-- **Unit-interval bounds on `[0, T)`**: along any solution starting in `epidemicSimplex`,
every coordinate satisfies `0 ≤ x t j ≤ 1` on `Set.Ico 0 T`. -/
theorem coord_le_one_of_normalized_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω)
    (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) (j : Fin 4) :
    x t j ≤ 1 :=
  ODE.coord_le_of_mem_massSimplex
    (epidemicSimplex_subset_massSimplex
      (mem_epidemicSimplex_of_normalized_sol hβ hγ hμ hω hx₀ hx0 hx ht)) j

private lemma strict_positivity_of_normalized_sol {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex)
    (hpos0 : 0 < x₀ 0 ∧ 0 < x₀ 1) {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx0 : x 0 = x₀)
    (hx_sim : ∀ t ∈ Ici (0 : ℝ), x t ∈ epidemicSimplex)
    (hx_der : ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (normalizedField β γ μ ω (x t)) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3) := by
  have hadm : IsAdmissibleInit x₀ := (isAdmissibleInit_iff).mpr
    ⟨hpos0.1, hpos0.2, hx₀.1 2, hx₀.1 3⟩
  have hT_mem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
  have hx_vf : ∀ s ∈ Ico 0 (t + 1),
      x s ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x s)) (Ici 0) s := by
    intro s hs
    have hsim := hx_sim s hs.1
    refine ⟨epidemicSimplex_subset_livingDomain hsim, ?_⟩
    rw [← normalizedField_eq_vectorField_of_totalPop_eq_one hsim.2.1]
    exact (hx_der s hs.1).hasDerivWithinAt
  exact ⟨susceptible_pos_of_sol hβ hγ hω hadm hx0 hx_vf hT_mem,
    infected_pos_of_sol hadm hx0 hx_vf hT_mem,
    fun ht_pos ↦ ⟨recovered_pos_of_sol hγ hadm hx0 hx_vf hT_mem ht_pos,
      deceased_pos_of_sol hμ hadm hx0 hx_vf hT_mem ht_pos⟩⟩

/-- **Global well-posedness on the entire epidemic simplex**: for any `β > 0`, `γ > 0`, `μ > 0`,
`ω ≥ 0`, and any initial state `x₀ ∈ epidemicSimplex` (including boundary states with
`x₀ 0 = 0` or `x₀ 1 = 0`), there exists a unique global forward solution
`x : ℝ → EuclideanSpace ℝ (Fin 4)` on `[0, ∞)` staying in `epidemicSimplex`, solving
`HasDerivAt x (normalizedField β γ μ ω (x t)) t`, satisfying `(1 - x₀ 3) * exp (-μ * t) ≤
1 - x t 3` and `0 ≤ x t j ≤ 1` for all `j : Fin 4`, and remaining strictly positive when
`0 < x₀ 0 ∧ 0 < x₀ 1`. -/
theorem existsUnique_global_normalized_sol {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField β γ μ ω (x t)) t ∧
        (1 - x₀ 3) * Real.exp (-μ * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        (0 < x₀ 0 ∧ 0 < x₀ 1 →
          0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3))) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  have hv_c1 : ContDiffOn ℝ 1 (normalizedField β γ μ ω) normalizedDomain :=
    (contDiffOn_normalizedField β γ μ ω).of_le le_top
  obtain ⟨J, x, hJ_open, hJ_ord, h0J, hx0, hx_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_normalizedDomain hv_c1
      (epidemicSimplex_subset_normalizedDomain hx₀)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      let T : ℝ := sSup J
      have hlub : IsLUB J T := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      have hT_pos : 0 < T := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
      have hIco_sub : Ico 0 T ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hx_Ico : ∀ t ∈ Ico 0 T,
          x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t :=
        fun t ht ↦ ⟨(hx_sol t (hIco_sub ht)).1, (hx_sol t (hIco_sub ht)).2.hasDerivWithinAt⟩
      let K_T : Set (EuclideanSpace ℝ (Fin 4)) :=
        ODE.massSimplex (Fin 4) 1 ∩ {y | (1 - x₀ 3) * Real.exp (-μ * T) ≤ 1 - y 3}
      have hKT_compact : IsCompact K_T := by
        have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 - y 3) :=
          continuous_const.sub (EuclideanSpace.proj (3 : Fin 4)).continuous
        exact (ODE.isCompact_massSimplex (Fin 4) 1).inter_right (isClosed_Ici.preimage hcont)
      have hKT_sub : K_T ⊆ normalizedDomain := fun y hy ↦ by
        rw [mem_normalizedDomain_iff]
        have hpos : 0 < (1 - x₀ 3) * Real.exp (-μ * T) :=
          mul_pos (sub_pos.mpr hx₀.2.2) (Real.exp_pos _)
        have hy2 : (1 - x₀ 3) * Real.exp (-μ * T) ≤ 1 - y 3 := hy.2
        linarith [hy2, hpos]
      have hx_trap : ∀ t ∈ Ico 0 T, x t ∈ K_T := fun t ht ↦ by
        refine ⟨epidemicSimplex_subset_massSimplex
          (mem_epidemicSimplex_of_normalized_sol hβ.le hγ.le hμ.le hω hx₀ hx0 hx_Ico ht), ?_⟩
        have hge := one_sub_deceased_ge_exp_of_normalized_sol
          hβ.le hγ.le hμ.le hω hx₀ hx0 hx_Ico ht
        have hexp : Real.exp (-μ * T) ≤ Real.exp (-μ * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.mpr hμ.le))
        exact (mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hx₀.2.2.le)).trans hge
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
          (hescape hbdd K_T hKT_compact hKT_sub)).exists
      exact ht_notK (hx_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hx_Ici : ∀ t ∈ Ici (0 : ℝ),
      x t ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x t)) (Ici 0) t :=
    fun t ht ↦ ⟨(hx_sol t (hIci_sub ht)).1, (hx_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩
  have hx_sim : ∀ t ∈ Ici (0 : ℝ), x t ∈ epidemicSimplex := fun t ht ↦
    mem_epidemicSimplex_of_normalized_sol hβ.le hγ.le hμ.le hω hx₀ hx0
      (fun s hs ↦ hx_Ici s hs.1) ⟨ht, lt_add_one t⟩
  refine ⟨x, hx0, fun t ht ↦ ?_, fun y hy0 hy ↦ ?_⟩
  · have hT_mem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
    have hx_Ico : ∀ s ∈ Ico 0 (t + 1),
        x s ∈ normalizedDomain ∧ HasDerivWithinAt x (normalizedField β γ μ ω (x s)) (Ici 0) s :=
      fun s hs ↦ hx_Ici s hs.1
    exact ⟨hx_sim t ht, (hx_sol t (hIci_sub ht)).2,
      one_sub_deceased_ge_exp_of_normalized_sol hβ.le hγ.le hμ.le hω hx₀ hx0 hx_Ico hT_mem,
      fun j ↦ ⟨(hx_sim t ht).1 j,
        coord_le_one_of_normalized_sol hβ.le hγ.le hμ.le hω hx₀ hx0 hx_Ico hT_mem j⟩,
      fun hpos0 ↦ strict_positivity_of_normalized_sol hβ hγ hμ hω hx₀ hpos0 hx0
        hx_sim (fun s hs ↦ (hx_sol s (hIci_sub hs)).2) ht⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_normalizedDomain hv_c1 hy hx_Ici
      (hy0.trans hx0.symm)

/-! ## Non-Vacuity Witnesses (COVID-19 Initialization and Disease-Free Boundary) -/

/-- Standard normalized epidemic initialization `(9/10, 1/10, 0, 0)` lies in
`epidemicSimplex`. -/
lemma covid19NormalizedInit_mem_epidemicSimplex :
    (WithLp.toLp 2 fun j : Fin 4 ↦
      match j with | 0 => (9 / 10 : ℝ) | 1 => 1 / 10 | _ => 0) ∈ epidemicSimplex := by
  rw [mem_epidemicSimplex_iff, totalPop_eq]
  refine ⟨fun j ↦ ?_, by norm_num, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Interior non-vacuity witness (COVID-19 normalized regime)**: instantiating
`existsUnique_global_normalized_sol` at `β = 1/2`, `γ = 2/25`, `μ = 1/100`, `ω = 1/200`,
and `(9/10, 1/10, 0, 0)` yields a unique global strictly positive normalized solution on
`[0, ∞)`. -/
theorem exists_covid19_normalized_global_sol :
    let x₀ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => 9 / 10 | 1 => 1 / 10 | _ => 0
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField (1 / 2) (2 / 25) (1 / 100) (1 / 200) (x t)) t ∧
        Real.exp (-(1 / 100) * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y
            (normalizedField (1 / 2) (2 / 25) (1 / 100) (1 / 200) (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  intro x₀
  obtain ⟨x, hx0, hsol, huniq⟩ :=
    existsUnique_global_normalized_sol (β := 1 / 2) (γ := 2 / 25) (μ := 1 / 100) (ω := 1 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      covid19NormalizedInit_mem_epidemicSimplex
  have hpos0 : 0 < x₀ 0 ∧ 0 < x₀ 1 := by constructor <;> norm_num [x₀]
  refine ⟨x, hx0, fun t ht ↦ ?_, huniq⟩
  rcases hsol t ht with ⟨hsim, hd, hexp, hbd, hpos⟩
  have hx0_3 : x₀ 3 = 0 := by norm_num [x₀]
  rw [hx0_3, sub_zero, one_mul] at hexp
  exact ⟨hsim, hd, hexp, hbd, hpos hpos0⟩

/-- Disease-free boundary state `(1, 0, 0, 0)` lies in `epidemicSimplex`. -/
lemma diseaseFreeInit_mem_epidemicSimplex :
    (WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => (1 : ℝ) | _ => 0) ∈ epidemicSimplex := by
  rw [mem_epidemicSimplex_iff, totalPop_eq]
  refine ⟨fun j ↦ ?_, by norm_num, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Boundary non-vacuity witness (disease-free equilibrium `(1, 0, 0, 0)`)**: for any
`β > 0`, `γ > 0`, `μ > 0`, `ω ≥ 0`, the unique global normalized solution starting at
`(1, 0, 0, 0) ∈ epidemicSimplex` exists and equals the constant trajectory `(1, 0, 0, 0)` on
`[0, ∞)`. -/
theorem exists_diseaseFree_normalized_sol {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    let x₀ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => 1 | _ => 0
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), x t = x₀ ∧ x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField β γ μ ω (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  intro x₀
  obtain ⟨x, hx0, hsol, huniq⟩ :=
    existsUnique_global_normalized_sol hβ hγ hμ hω diseaseFreeInit_mem_epidemicSimplex
  have hvf0 : normalizedField β γ μ ω x₀ = 0 := by
    refine euclid4_ext ?_ ?_ ?_ ?_
    · rw [normalizedField_apply_zero]
      change -β * (1 * 0 / (1 - 0)) + ω * 0 = 0
      ring
    · rw [normalizedField_apply_one]
      change β * (1 * 0 / (1 - 0)) - (γ + μ) * 0 = 0
      ring
    · rw [normalizedField_apply_two]
      change γ * 0 - ω * 0 = 0
      ring
    · rw [normalizedField_apply_three]
      change μ * 0 = 0
      ring
  have hconst : ∀ t ∈ Ici (0 : ℝ), x t = x₀ := fun t ht ↦ by
    have heq := huniq (fun _ ↦ x₀) rfl fun s _ ↦
      ⟨epidemicSimplex_subset_normalizedDomain diseaseFreeInit_mem_epidemicSimplex,
        (hvf0 ▸ hasDerivAt_const s x₀).hasDerivWithinAt⟩
    exact (heq ht).symm
  exact ⟨x, hx0, fun t ht ↦ ⟨hconst t ht, (hsol t ht).1, (hsol t ht).2.1⟩, huniq⟩

end EpidemicSimplexAndGlobal

end Papers.arxiv_2508_16766
