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

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.Compartmental

import Mathlib.Analysis.Calculus.Monotone

/-!
# SIRSD Epidemic Model: Formulation, Positivity, and Global Well-Posedness

Formalization of the deterministic SIRSD compartmental epidemic model with waning immunity and
disease-induced mortality on the canonical four-compartment state space
`EuclideanSpace ℝ (Fin 4)` (`(S, I, R, D)`):

1. **Compartmental populations, open domain, and vector field**:
   `livingPop` ($N_L = S + I + R$), `totalPop` ($N = S + I + R + D$),
   `livingDomain` ($\{x \mid N_L(x) > 0\}$), `IsAdmissibleInit`
   ($S_0 > 0, I_0 > 0, R_0 \ge 0, D_0 \ge 0$), and the frequency-dependent vector field
   `vectorField` with zero total-mass divergence `sum_vectorField`.
2. **Smoothness**: `contDiffOn_vectorField` establishes $C^\infty$ regularity of
   `vectorField` on `livingDomain`.
3. **Invariants, positivity, and living-population lower bound on `[0, T)`**:
   For any forward solution starting from an admissible initial state on `[0, T)`, total
   population is constant (`totalPop_eq_const_of_sol`), $I$ and $S$ stay strictly positive
   (`infected_pos_of_sol`, `susceptible_pos_of_sol`), $R$ and $D$ stay nonnegative
   and become strictly positive for $t > 0$ (`recovered_nonneg_of_sol`,
   `recovered_pos_of_sol`, `deceased_ge_init_of_sol`,
   `deceased_nonneg_of_sol`, `deceased_pos_of_sol`), every coordinate is bounded by
   $N_0$ (`coord_le_totalPop_of_sol`), and the living population satisfies
   $N_L(0) e^{-\mu t} \le N_L(t) \le N_L(0)$ (`livingPop_ge_exp_of_sol`,
   `livingPop_le_init_of_sol`).
4. **Global existence, uniqueness, positivity, and boundedness**:
   Combining `ODE.exists_maximalSolutionOn_open` on `livingDomain` with the compact
   trapping slice `ODE.massSimplex (Fin 4) (totalPop x₀) ∩ {y | livingPop x₀ * exp (-μ * T) ≤
   livingPop y}` rules out finite-time escape and establishes global forward well-posedness for
   $\omega \ge 0$ (`existsUnique_global_sol_of_nonneg_omega`) and $\omega > 0$
   (`corollary_one`), instantiated on the COVID-19 benchmark parameters
   (`exists_covid19_global_sol`).

## Main declarations

- `livingPop`, `totalPop`, `livingDomain`, `IsAdmissibleInit`,
  `vectorField`, `sum_vectorField`: SIRSD compartmental definitions and APIs.
- `contDiffOn_vectorField`: $C^\infty$ regularity on `livingDomain`.
- `totalPop_eq_const_of_sol`, `infected_pos_of_sol`,
  `recovered_nonneg_of_sol`, `recovered_pos_of_sol`, `susceptible_pos_of_sol`,
  `deceased_ge_init_of_sol`, `deceased_nonneg_of_sol`, `deceased_pos_of_sol`,
  `coord_le_totalPop_of_sol`, `livingPop_ge_exp_of_sol`,
  `livingPop_le_init_of_sol`: finite-horizon invariants, positivity, and bounds.
- `existsUnique_global_sol_of_nonneg_omega`, `corollary_one`,
  `exists_covid19_global_sol`: global existence, uniqueness, positivity, boundedness, and
  benchmark non-vacuity witness.

## Source correspondence

- Source file: `paper.tex` (`arXiv:2508.16766v1`).
- Section 2.1, lines 236–265:
  - Living population $N_L(t)$ (line 239): `livingPop`.
  - ODE system `\eqref{E2.1}` (lines 243–250): `vectorField`.
  - Initial conditions `\eqref{E2.2}` (lines 252–255): `IsAdmissibleInit`.
- Section 2.2, lines 269–310:
  - Total population $N(t)$ and mass conservation (lines 271–276): `totalPop`,
    `totalPop_eq_const_of_sol`.
  - Living population monotonicity and exponential lower bound (lines 277–282):
    `livingPop_le_init_of_sol`, `livingPop_ge_exp_of_sol`.
  - Positivity and boundedness on `[0, T)` (lines 284–300): `infected_pos_of_sol`,
    `recovered_nonneg_of_sol`, `recovered_pos_of_sol`, `susceptible_pos_of_sol`,
    `deceased_ge_init_of_sol`, `deceased_nonneg_of_sol`, `deceased_pos_of_sol`,
    `coord_le_totalPop_of_sol`.
  - Smoothness on the positive living-population domain (line 302): `contDiffOn_vectorField`.
  - Global well-posedness and Corollary 1 (`\label{C1}`, lines 301–309):
    `existsUnique_global_sol_of_nonneg_omega`, `corollary_one`.
- Section 6 (`\label{Tab1}`, lines 660–694): `exists_covid19_global_sol` instantiates the
  COVID-19 parameter regime (`β = 0.5`, `γ = 0.08`, `μ = 0.01`, `ω = 0.005`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16766

open Filter Metric Real Set
open scoped Topology

/-! ## Compartmental Populations, Domain, Initial Data, and Vector Field -/

section Definitions

/-- The total living population `N_L(x) = x 0 + x 1 + x 2` (`S + I + R`) of a state
`x : EuclideanSpace ℝ (Fin 4)`. -/
def livingPop (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 + x 1 + x 2

/-- Defining equality for `livingPop`. -/
lemma livingPop_def (x : EuclideanSpace ℝ (Fin 4)) : livingPop x = x 0 + x 1 + x 2 := rfl

/-- Evaluation formula for `livingPop`. -/
@[simp, grind =]
lemma livingPop_eq (x : EuclideanSpace ℝ (Fin 4)) : livingPop x = x 0 + x 1 + x 2 := rfl

private lemma continuous_livingPop : Continuous livingPop := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 4)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 4)).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 4)).continuous
  exact (h0.add h1).add h2

/-- The total population `N(x) = ∑ j : Fin 4, x j` (`S + I + R + D`) of a state
`x : EuclideanSpace ℝ (Fin 4)`. -/
def totalPop (x : EuclideanSpace ℝ (Fin 4)) : ℝ := ∑ j : Fin 4, x j

/-- Defining equality for `totalPop`. -/
lemma totalPop_def (x : EuclideanSpace ℝ (Fin 4)) : totalPop x = ∑ j : Fin 4, x j := rfl

/-- Coordinate expansion `totalPop x = x 0 + x 1 + x 2 + x 3`. -/
lemma totalPop_eq (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 := by
  rw [totalPop_def, Fin.sum_univ_four]

/-- Decomposition `totalPop x = livingPop x + x 3`. -/
lemma totalPop_eq_livingPop_add (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop x = livingPop x + x 3 := by
  rw [totalPop_eq, livingPop_eq]

/-- The open living-population domain `{x : EuclideanSpace ℝ (Fin 4) | 0 < livingPop x}` on which
the frequency-dependent incidence term `S * I / N_L` avoids division by zero. -/
def livingDomain : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < livingPop x}

/-- Defining equality for `livingDomain`. -/
lemma livingDomain_def :
    livingDomain = {x : EuclideanSpace ℝ (Fin 4) | 0 < livingPop x} := rfl

/-- Membership characterization for `livingDomain`. -/
@[simp, grind =]
lemma mem_livingDomain_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ livingDomain ↔ 0 < livingPop x := Iff.rfl

/-- `livingDomain` is open in `EuclideanSpace ℝ (Fin 4)`. -/
lemma isOpen_livingDomain : IsOpen livingDomain :=
  isOpen_lt continuous_const continuous_livingPop

/-- Admissibility predicate for an initial state `x₀ = (S₀, I₀, R₀, D₀)` requiring
`S₀ > 0`, `I₀ > 0`, `R₀ ≥ 0`, and `D₀ ≥ 0`. -/
def IsAdmissibleInit (x₀ : EuclideanSpace ℝ (Fin 4)) : Prop :=
  0 < x₀ 0 ∧ 0 < x₀ 1 ∧ 0 ≤ x₀ 2 ∧ 0 ≤ x₀ 3

/-- Defining equality for `IsAdmissibleInit`. -/
lemma isAdmissibleInit_def (x₀ : EuclideanSpace ℝ (Fin 4)) :
    IsAdmissibleInit x₀ = (0 < x₀ 0 ∧ 0 < x₀ 1 ∧ 0 ≤ x₀ 2 ∧ 0 ≤ x₀ 3) := rfl

/-- Coordinatewise characterization of `IsAdmissibleInit`. -/
@[simp, grind =]
lemma isAdmissibleInit_iff {x₀ : EuclideanSpace ℝ (Fin 4)} :
    IsAdmissibleInit x₀ ↔ 0 < x₀ 0 ∧ 0 < x₀ 1 ∧ 0 ≤ x₀ 2 ∧ 0 ≤ x₀ 3 := Iff.rfl

/-- Every admissible initial state has strictly positive living population. -/
lemma IsAdmissibleInit.livingPop_pos {x₀ : EuclideanSpace ℝ (Fin 4)} (h : IsAdmissibleInit x₀) :
    0 < livingPop x₀ := by
  rw [livingPop_eq]
  linarith [h.1, h.2.1, h.2.2.1]

/-- Every admissible initial state has strictly positive total population. -/
lemma IsAdmissibleInit.totalPop_pos {x₀ : EuclideanSpace ℝ (Fin 4)} (h : IsAdmissibleInit x₀) :
    0 < totalPop x₀ := by
  rw [totalPop_eq_livingPop_add]
  linarith [h.livingPop_pos, h.2.2.2]

/-- Every admissible initial state belongs to `livingDomain`. -/
lemma IsAdmissibleInit.mem_livingDomain {x₀ : EuclideanSpace ℝ (Fin 4)} (h : IsAdmissibleInit x₀) :
    x₀ ∈ livingDomain :=
  h.livingPop_pos

/-- The frequency-dependent SIRSD vector field on `EuclideanSpace ℝ (Fin 4)` with transmission rate
`β`, recovery rate `γ`, disease-induced mortality rate `μ`, and immunity-loss rate `ω`. -/
noncomputable def vectorField (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => -β * (x 0 * x 1 / livingPop x) + ω * x 2
    | 1 => β * (x 0 * x 1 / livingPop x) - (γ + μ) * x 1
    | 2 => γ * x 1 - ω * x 2
    | 3 => μ * x 1

/-- Defining equality for `vectorField`. -/
lemma vectorField_def (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    vectorField β γ μ ω x = WithLp.toLp 2 fun j : Fin 4 ↦
      match j with
      | 0 => -β * (x 0 * x 1 / livingPop x) + ω * x 2
      | 1 => β * (x 0 * x 1 / livingPop x) - (γ + μ) * x 1
      | 2 => γ * x 1 - ω * x 2
      | 3 => μ * x 1 := rfl

/-- Susceptible coordinate `0` of `vectorField`. -/
@[simp, grind =]
lemma vectorField_apply_zero (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    vectorField β γ μ ω x 0 = -β * (x 0 * x 1 / livingPop x) + ω * x 2 := rfl

/-- Infected coordinate `1` of `vectorField`. -/
@[simp, grind =]
lemma vectorField_apply_one (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    vectorField β γ μ ω x 1 = β * (x 0 * x 1 / livingPop x) - (γ + μ) * x 1 := rfl

/-- Recovered coordinate `2` of `vectorField`. -/
@[simp, grind =]
lemma vectorField_apply_two (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    vectorField β γ μ ω x 2 = γ * x 1 - ω * x 2 := rfl

/-- Deceased coordinate `3` of `vectorField`. -/
@[simp, grind =]
lemma vectorField_apply_three (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    vectorField β γ μ ω x 3 = μ * x 1 := rfl

/-- The SIRSD vector field has zero coordinate sum everywhere, conserving total population. -/
lemma sum_vectorField (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ j : Fin 4, vectorField β γ μ ω x j = 0 := by
  rw [Fin.sum_univ_four]
  simp only [vectorField_apply_zero, vectorField_apply_one, vectorField_apply_two,
    vectorField_apply_three]
  ring

end Definitions

/-! ## Smoothness on the Living-Population Domain -/

section Regularity

/-- The SIRSD vector field `vectorField β γ μ ω` is `C^∞` on `livingDomain`. -/
theorem contDiffOn_vectorField (β γ μ ω : ℝ) :
    ContDiffOn ℝ ⊤ (vectorField β γ μ ω) livingDomain := by
  let e : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  let f : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ := fun x j ↦
    match j with
    | 0 => -β * (x 0 * x 1 / livingPop x) + ω * x 2
    | 1 => β * (x 0 * x 1 / livingPop x) - (γ + μ) * x 1
    | 2 => γ * x 1 - ω * x 2
    | 3 => μ * x 1
  have hcoord (j : Fin 4) : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) livingDomain :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).contDiffOn
  have hNL : ContDiffOn ℝ ⊤ livingPop livingDomain :=
    ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have hinc : ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 * x 1 / livingPop x) livingDomain :=
    ((hcoord 0).mul (hcoord 1)).div hNL fun _ hx ↦ (mem_livingDomain_iff.mp hx).ne'
  have hf : ContDiffOn ℝ ⊤ f livingDomain := by
    rw [contDiffOn_pi]
    intro j
    fin_cases j
    · exact ((contDiffOn_const.mul hinc).add (contDiffOn_const.mul (hcoord 2)))
    · exact (contDiffOn_const.mul hinc).sub (contDiffOn_const.mul (hcoord 1))
    · exact (contDiffOn_const.mul (hcoord 1)).sub (contDiffOn_const.mul (hcoord 2))
    · exact contDiffOn_const.mul (hcoord 1)
  change ContDiffOn ℝ ⊤ (e ∘ f) livingDomain
  exact e.contDiff.comp_contDiffOn hf

end Regularity

/-! ## Finite-Horizon Invariants, Positivity, and Bounds on `[0, T)` -/

section FiniteHorizonInvariants

private lemma continuousOn_sol_Icc {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {b : ℝ} (hb : b ∈ Ico 0 T) :
    ContinuousOn x (Icc 0 b) := fun s hs ↦
  ((hx s ⟨hs.1, hs.2.trans_lt hb.2⟩).2.continuousWithinAt).mono Icc_subset_Ici_self

private lemma continuousOn_coord_Icc {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    (j : Fin 4) {b : ℝ} (hb : b ∈ Ico 0 T) :
    ContinuousOn (fun s ↦ x s j) (Icc 0 b) :=
  (EuclideanSpace.proj j).continuous.comp_continuousOn (continuousOn_sol_Icc hx hb)

private lemma hasDerivAt_coord_Ioo {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    (j : Fin 4) {b : ℝ} (hb : b ∈ Ico 0 T) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    HasDerivAt (fun r ↦ x r j) (vectorField β γ μ ω (x s) j) s := by
  have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans hb.2⟩
  have hx_at : HasDerivAt x (vectorField β γ μ ω (x s)) s :=
    (hx s hs_Ico).2.hasDerivAt (Ici_mem_nhds hs.1)
  change HasDerivAt (EuclideanSpace.proj j ∘ x)
    (EuclideanSpace.proj j (vectorField β γ μ ω (x s))) s
  exact (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt s hx_at

private lemma hasDerivAt_livingPop_Ioo {β γ μ ω T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {b : ℝ} (hb : b ∈ Ico 0 T) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    HasDerivAt (fun r ↦ livingPop (x r)) (-μ * x s 1) s := by
  have hd0 := hasDerivAt_coord_Ioo hx 0 hb hs
  have hd1 := hasDerivAt_coord_Ioo hx 1 hb hs
  have hd2 := hasDerivAt_coord_Ioo hx 2 hb hs
  have hsum : HasDerivAt (fun r ↦ x r 0 + x r 1 + x r 2)
      (vectorField β γ μ ω (x s) 0 + vectorField β γ μ ω (x s) 1 +
        vectorField β γ μ ω (x s) 2) s := (hd0.add hd1).add hd2
  refine hsum.congr_deriv ?_
  simp only [vectorField_apply_zero, vectorField_apply_one, vectorField_apply_two]
  ring

private lemma exists_first_nonpos_of_continuousOn {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf0 : 0 < f 0) (hft : f t ≤ 0) :
    ∃ tstar ∈ Ioc 0 t, f tstar ≤ 0 ∧ ∀ s ∈ Ico 0 tstar, 0 < f s := by
  let S : Set ℝ := {s ∈ Icc 0 t | f s ≤ 0}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hft⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by
    have h0 := hmem.2
    rw [← h] at h0
    linarith
  refine ⟨tstar, ⟨hlt0, hmem.1.2⟩, hmem.2, fun s hs ↦ ?_⟩
  by_contra hnot
  exact (not_le_of_gt hs.2)
    (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)

private lemma hasDerivAt_exp_mul {f : ℝ → ℝ} {f' C s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ Real.exp (C * r) * f r) (Real.exp (C * s) * (f' + C * f s)) s := by
  have hexp : HasDerivAt (fun r ↦ Real.exp (C * r)) (C * Real.exp (C * s)) s := by
    simpa only [mul_one, mul_comm (Real.exp (C * s)) C] using
      ((hasDerivAt_id' s).const_mul C).exp
  exact (hexp.mul hf).congr_deriv (by ring)

private lemma le_mul_exp_of_hasDerivAt_ge_neg_mul {f f' : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b)
    (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt f (f' s) s)
    (hge : ∀ s ∈ Ioo 0 b, -C * f s ≤ f' s) :
    f 0 ≤ Real.exp (C * b) * f b := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (C * s) * f s
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp (C * s) * (f' s + C * f s)
  have hΦ_cont : ContinuousOn Φ (Icc 0 b) :=
    (Continuous.continuousOn (by fun_prop)).mul hf_cont
  have hΦ_deriv : ∀ s ∈ interior (Icc 0 b), HasDerivWithinAt Φ (Φ' s) (interior (Icc 0 b)) s := by
    intro s hs
    rw [interior_Icc] at hs
    exact (hasDerivAt_exp_mul (hf_deriv s hs)).hasDerivWithinAt
  have hΦ_nonneg : ∀ s ∈ interior (Icc 0 b), 0 ≤ Φ' s := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hge s hs])
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hΦ_cont hΦ_deriv hΦ_nonneg
  simpa only [Φ, mul_zero, Real.exp_zero, one_mul] using hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

private lemma lt_mul_exp_of_hasDerivAt_gt_neg_mul {f f' : ℝ → ℝ} {b C : ℝ} (hb : 0 < b)
    (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt f (f' s) s)
    (hgt : ∀ s ∈ Ioo 0 b, -C * f s < f' s) :
    f 0 < Real.exp (C * b) * f b := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (C * s) * f s
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp (C * s) * (f' s + C * f s)
  have hΦ_cont : ContinuousOn Φ (Icc 0 b) :=
    (Continuous.continuousOn (by fun_prop)).mul hf_cont
  have hΦ_deriv : ∀ s ∈ interior (Icc 0 b), HasDerivWithinAt Φ (Φ' s) (interior (Icc 0 b)) s := by
    intro s hs
    rw [interior_Icc] at hs
    exact (hasDerivAt_exp_mul (hf_deriv s hs)).hasDerivWithinAt
  have hΦ_pos : ∀ s ∈ interior (Icc 0 b), 0 < Φ' s := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact mul_pos (Real.exp_pos _) (by linarith [hgt s hs])
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 b) hΦ_cont hΦ_deriv hΦ_pos
  simpa only [Φ, mul_zero, Real.exp_zero, one_mul] using hmono ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb

/-- **Conservation of total population on `[0, T)`**: along any solution starting at `x₀` in
`livingDomain`, `totalPop (x t) = totalPop x₀` for all `t ∈ Set.Ico 0 T`. -/
theorem totalPop_eq_const_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalPop (x t) = totalPop x₀ := by
  have hconst := ODE.sum_eq_const_of_sum_deriv_eq_zero (a := 0) (b := t)
    (f := fun s ↦ vectorField β γ μ ω (x s))
    (continuousOn_sol_Icc hx ht)
    (fun s hs ↦ (hx s ⟨hs.1.le, hs.2.trans ht.2⟩).2.hasDerivAt (Ici_mem_nhds hs.1))
    (fun s _ ↦ sum_vectorField β γ μ ω (x s))
    t ⟨ht.1, le_rfl⟩
  simpa only [totalPop_def, hx0] using hconst

/-- **Positivity of infected population on `[0, T)`**: along any solution starting from an
admissible initial state `x₀`, `0 < x t 1` for all `t ∈ Set.Ico 0 T`. -/
theorem infected_pos_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx₀ : IsAdmissibleInit x₀) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < x t 1 := by
  by_contra hnot
  obtain ⟨tstar, htstar, htstar_le, hpos_before⟩ := exists_first_nonpos_of_continuousOn ht.1
    (continuousOn_coord_Icc hx 1 ht) (by simpa only [hx0] using hx₀.2.1) (not_lt.mp hnot)
  have htstar_Ico : tstar ∈ Ico 0 T := ⟨htstar.1.le, htstar.2.trans_lt ht.2⟩
  let g : ℝ → ℝ := fun s ↦ β * (x s 0 / livingPop (x s)) - (γ + μ)
  have hg_cont : ContinuousOn g (Icc 0 tstar) := by
    have hNL_cont : ContinuousOn (fun s ↦ livingPop (x s)) (Icc 0 tstar) :=
      continuous_livingPop.comp_continuousOn (continuousOn_sol_Icc hx htstar_Ico)
    have hNL_ne : ∀ s ∈ Icc 0 tstar, livingPop (x s) ≠ 0 := fun s hs ↦
      (mem_livingDomain_iff.mp (hx s ⟨hs.1, hs.2.trans_lt htstar_Ico.2⟩).1).ne'
    exact (continuousOn_const.mul ((continuousOn_coord_Icc hx 0 htstar_Ico).div hNL_cont
      hNL_ne)).sub continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hle := le_mul_exp_of_hasDerivAt_ge_neg_mul htstar.1.le
    (continuousOn_coord_Icc hx 1 htstar_Ico)
    (fun s hs ↦ hasDerivAt_coord_Ioo hx 1 htstar_Ico hs)
    (fun s hs ↦ by
      have hxs1_pos : 0 < x s 1 := hpos_before s ⟨hs.1.le, hs.2⟩
      have hCg : -C ≤ g s := by
        have hab := hC s (Ioo_subset_Icc_self hs)
        rw [Real.norm_eq_abs] at hab
        linarith [(abs_le.mp hab).1]
      have hmul : -C * x s 1 ≤ g s * x s 1 := mul_le_mul_of_nonneg_right hCg hxs1_pos.le
      have hvf : vectorField β γ μ ω (x s) 1 = g s * x s 1 := by
        simp only [vectorField_apply_one, g]; ring
      rwa [hvf])
  have hrhs_nonpos : Real.exp (C * tstar) * x tstar 1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le htstar_le
  linarith [hx₀.2.1, hx0 ▸ hle]

/-- **Strict positivity of recovered population on `(0, T)`**: when `0 < γ`, along any solution
starting from an admissible initial state `x₀`, `0 < x t 2` for all `t ∈ Set.Ico 0 T` with
`0 < t`. -/
theorem recovered_pos_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : 0 < γ) (hx₀ : IsAdmissibleInit x₀)
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) (ht_pos : 0 < t) :
    0 < x t 2 := by
  have hlt := lt_mul_exp_of_hasDerivAt_gt_neg_mul (C := ω) ht_pos
    (continuousOn_coord_Icc hx 2 ht)
    (fun s hs ↦ hasDerivAt_coord_Ioo hx 2 ht hs)
    (fun s hs ↦ by
      have hI : 0 < x s 1 := infected_pos_of_sol hx₀ hx0 hx ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [vectorField_apply_two]
      linarith [mul_pos hγ hI])
  have hpos : 0 < Real.exp (ω * t) * x t 2 := by linarith [hx₀.2.2.1, hx0 ▸ hlt]
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos

/-- **Nonnegativity of recovered population on `[0, T)`**: when `0 < γ`, along any solution
starting from an admissible initial state `x₀`, `0 ≤ x t 2` for all `t ∈ Set.Ico 0 T`. -/
theorem recovered_nonneg_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : 0 < γ) (hx₀ : IsAdmissibleInit x₀)
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ x t 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa only [hx0] using hx₀.2.2.1
  · exact (recovered_pos_of_sol hγ hx₀ hx0 hx ht ht_pos).le

/-- **Positivity of susceptible population on `[0, T)`**: when `0 < β`, `0 < γ`, and `0 ≤ ω`,
along any solution starting from an admissible initial state `x₀`, `0 < x t 0` for all
`t ∈ Set.Ico 0 T`. -/
theorem susceptible_pos_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hβ : 0 < β) (hγ : 0 < γ) (hω : 0 ≤ ω)
    (hx₀ : IsAdmissibleInit x₀) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < x t 0 := by
  by_contra hnot
  obtain ⟨tstar, htstar, htstar_le, hpos_before⟩ := exists_first_nonpos_of_continuousOn ht.1
    (continuousOn_coord_Icc hx 0 ht) (by simpa only [hx0] using hx₀.1) (not_lt.mp hnot)
  have htstar_Ico : tstar ∈ Ico 0 T := ⟨htstar.1.le, htstar.2.trans_lt ht.2⟩
  have hle := le_mul_exp_of_hasDerivAt_ge_neg_mul (C := β) htstar.1.le
    (continuousOn_coord_Icc hx 0 htstar_Ico)
    (fun s hs ↦ hasDerivAt_coord_Ioo hx 0 htstar_Ico hs)
    (fun s hs ↦ by
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans htstar_Ico.2⟩
      have hS : 0 < x s 0 := hpos_before s ⟨hs.1.le, hs.2⟩
      have hI : 0 < x s 1 := infected_pos_of_sol hx₀ hx0 hx hs_Ico
      have hR : 0 ≤ x s 2 := recovered_nonneg_of_sol hγ hx₀ hx0 hx hs_Ico
      have hNL_pos : 0 < livingPop (x s) := mem_livingDomain_iff.mp (hx s hs_Ico).1
      have hI_le_NL : x s 1 ≤ livingPop (x s) := by rw [livingPop_eq]; linarith
      have hfrac_le : x s 1 / livingPop (x s) ≤ 1 := (div_le_one hNL_pos).mpr hI_le_NL
      have hmul_le : β * (x s 0 * x s 1 / livingPop (x s)) ≤ β * x s 0 := by
        calc β * (x s 0 * x s 1 / livingPop (x s))
          _ = β * x s 0 * (x s 1 / livingPop (x s)) := by ring
          _ ≤ β * x s 0 * 1 := mul_le_mul_of_nonneg_left hfrac_le
              (mul_nonneg hβ.le hS.le)
          _ = β * x s 0 := mul_one _
      have hωR : 0 ≤ ω * x s 2 := mul_nonneg hω hR
      simp only [vectorField_apply_zero]
      linarith)
  have hrhs_nonpos : Real.exp (β * tstar) * x tstar 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le htstar_le
  linarith [hx₀.1, hx0 ▸ hle]

/-- **Monotonicity of deceased population on `[0, T)`**: when `0 < μ`, along any solution starting
from an admissible initial state `x₀`, `x₀ 3 ≤ x t 3` for all `t ∈ Set.Ico 0 T`. -/
theorem deceased_ge_init_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hμ : 0 < μ) (hx₀ : IsAdmissibleInit x₀)
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    x₀ 3 ≤ x t 3 := by
  have hle := le_mul_exp_of_hasDerivAt_ge_neg_mul (C := 0) ht.1
    (continuousOn_coord_Icc hx 3 ht)
    (fun s hs ↦ hasDerivAt_coord_Ioo hx 3 ht hs)
    (fun s hs ↦ by
      have hI : 0 < x s 1 := infected_pos_of_sol hx₀ hx0 hx ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [neg_zero, zero_mul, vectorField_apply_three]
      exact (mul_pos hμ hI).le)
  simpa only [zero_mul, Real.exp_zero, one_mul, hx0] using hle

/-- **Nonnegativity of deceased population on `[0, T)`**: when `0 < μ`, along any solution
starting from an admissible initial state `x₀`, `0 ≤ x t 3` for all `t ∈ Set.Ico 0 T`. -/
theorem deceased_nonneg_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hμ : 0 < μ) (hx₀ : IsAdmissibleInit x₀)
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ x t 3 :=
  hx₀.2.2.2.trans (deceased_ge_init_of_sol hμ hx₀ hx0 hx ht)

/-- **Strict positivity of deceased population on `(0, T)`**: when `0 < μ`, along any solution
starting from an admissible initial state `x₀`, `0 < x t 3` for all `t ∈ Set.Ico 0 T` with
`0 < t`. -/
theorem deceased_pos_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hμ : 0 < μ) (hx₀ : IsAdmissibleInit x₀)
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) (ht_pos : 0 < t) :
    0 < x t 3 := by
  have hlt := lt_mul_exp_of_hasDerivAt_gt_neg_mul (C := 0) ht_pos
    (continuousOn_coord_Icc hx 3 ht)
    (fun s hs ↦ hasDerivAt_coord_Ioo hx 3 ht hs)
    (fun s hs ↦ by
      have hI : 0 < x s 1 := infected_pos_of_sol hx₀ hx0 hx ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [neg_zero, zero_mul, vectorField_apply_three]
      exact mul_pos hμ hI)
  simp only [zero_mul, Real.exp_zero, one_mul, hx0] at hlt
  exact hx₀.2.2.2.trans_lt hlt

/-- **Coordinatewise upper bound by total initial population on `[0, T)`**: every compartment
`x t j` satisfies `x t j ≤ totalPop x₀` for all `t ∈ Set.Ico 0 T`. -/
theorem coord_le_totalPop_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hx₀ : IsAdmissibleInit x₀) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) (j : Fin 4) :
    x t j ≤ totalPop x₀ := by
  have hmem : x t ∈ ODE.massSimplex (Fin 4) (totalPop x₀) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact (susceptible_pos_of_sol hβ hγ hω hx₀ hx0 hx ht).le
      · exact (infected_pos_of_sol hx₀ hx0 hx ht).le
      · exact recovered_nonneg_of_sol hγ hx₀ hx0 hx ht
      · exact deceased_nonneg_of_sol hμ hx₀ hx0 hx ht
    · exact (totalPop_def (x t)).symm.trans (totalPop_eq_const_of_sol hx0 hx ht)
  exact ODE.coord_le_of_mem_massSimplex hmem j

/-- **Exponential lower bound on living population on `[0, T)`**:
`livingPop x₀ * Real.exp (-μ * t) ≤ livingPop (x t)` for all `t ∈ Set.Ico 0 T`. -/
theorem livingPop_ge_exp_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hx₀ : IsAdmissibleInit x₀) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    livingPop x₀ * Real.exp (-μ * t) ≤ livingPop (x t) := by
  have hle := le_mul_exp_of_hasDerivAt_ge_neg_mul (C := μ) ht.1
    (continuous_livingPop.comp_continuousOn (continuousOn_sol_Icc hx ht))
    (fun s hs ↦ hasDerivAt_livingPop_Ioo hx ht hs)
    (fun s hs ↦ by
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hS : 0 < x s 0 := susceptible_pos_of_sol hβ hγ hω hx₀ hx0 hx hs_Ico
      have hR : 0 ≤ x s 2 := recovered_nonneg_of_sol hγ hx₀ hx0 hx hs_Ico
      have hI_le : x s 1 ≤ livingPop (x s) := by rw [livingPop_eq]; linarith
      exact mul_le_mul_of_nonpos_left hI_le (neg_nonpos.mpr hμ.le))
  dsimp only [Function.comp_def] at hle
  rw [hx0] at hle
  calc livingPop x₀ * Real.exp (-μ * t)
    _ ≤ (Real.exp (μ * t) * livingPop (x t)) * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = livingPop (x t) * (Real.exp (μ * t) * Real.exp (-μ * t)) := by ring
    _ = livingPop (x t) := by
        rw [← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero, mul_one]

/-- **Monotone upper bound on living population on `[0, T)`**:
`livingPop (x t) ≤ livingPop x₀` for all `t ∈ Set.Ico 0 T`. -/
theorem livingPop_le_init_of_sol {β γ μ ω T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hμ : 0 < μ) (hx₀ : IsAdmissibleInit x₀)
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    livingPop (x t) ≤ livingPop x₀ := by
  have hanti : AntitoneOn (fun s ↦ livingPop (x s)) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (continuous_livingPop.comp_continuousOn (continuousOn_sol_Icc hx ht))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hasDerivAt_livingPop_Ioo hx ht hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hI : 0 < x s 1 := infected_pos_of_sol hx₀ hx0 hx ⟨hs.1.le, hs.2.trans ht.2⟩
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hI.le)
  simpa only [hx0] using hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

end FiniteHorizonInvariants

/-! ## Global Existence, Uniqueness, Positivity, and Boundedness -/

section GlobalWellPosedness

/-- **Global well-posedness of the SIRSD system for `ω ≥ 0`**: for any `β > 0`, `γ > 0`, `μ > 0`,
`ω ≥ 0`, and admissible initial data `x₀` (`S₀ > 0`, `I₀ > 0`, `R₀ ≥ 0`, `D₀ ≥ 0`), there exists a
unique global forward solution `x : ℝ → EuclideanSpace ℝ (Fin 4)` on `[0, ∞)` staying in
`livingDomain`, conserving total population `totalPop (x t) = totalPop x₀`, keeping `S` and
`I` strictly positive and `R` and `D` nonnegative (and strictly positive for `t > 0`), satisfying
`livingPop x₀ * Real.exp (-μ * t) ≤ livingPop (x t)` and `x t j ≤ totalPop x₀`. -/
theorem existsUnique_global_sol_of_nonneg_omega {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : IsAdmissibleInit x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ livingDomain ∧
        HasDerivAt x (vectorField β γ μ ω (x t)) t ∧
        totalPop (x t) = totalPop x₀ ∧
        0 < x t 0 ∧
        0 < x t 1 ∧
        0 ≤ x t 2 ∧
        0 ≤ x t 3 ∧
        (0 < t → 0 < x t 2 ∧ 0 < x t 3) ∧
        livingPop x₀ * Real.exp (-μ * t) ≤ livingPop (x t) ∧
        ∀ j : Fin 4, x t j ≤ totalPop x₀) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ livingDomain ∧ HasDerivWithinAt y (vectorField β γ μ ω (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  have hv_c1 : ContDiffOn ℝ 1 (vectorField β γ μ ω) livingDomain :=
    (contDiffOn_vectorField β γ μ ω).of_le le_top
  obtain ⟨J, x, hJ_open, hJ_ord, h0J, hx0, hx_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_livingDomain hv_c1 hx₀.mem_livingDomain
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
          x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t :=
        fun t ht ↦ ⟨(hx_sol t (hIco_sub ht)).1, (hx_sol t (hIco_sub ht)).2.hasDerivWithinAt⟩
      let K_T : Set (EuclideanSpace ℝ (Fin 4)) :=
        ODE.massSimplex (Fin 4) (totalPop x₀) ∩
          {y | livingPop x₀ * Real.exp (-μ * T) ≤ livingPop y}
      have hKT_compact : IsCompact K_T :=
        (ODE.isCompact_massSimplex (Fin 4) (totalPop x₀)).inter_right
          (isClosed_Ici.preimage continuous_livingPop)
      have hKT_sub : K_T ⊆ livingDomain := fun y hy ↦ by
        rw [mem_livingDomain_iff]
        have hpos : 0 < livingPop x₀ * Real.exp (-μ * T) :=
          mul_pos hx₀.livingPop_pos (Real.exp_pos _)
        exact hpos.trans_le hy.2
      have hx_trap : ∀ t ∈ Ico 0 T, x t ∈ K_T := fun t ht ↦ by
        refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · fin_cases i
          · exact (susceptible_pos_of_sol hβ hγ hω hx₀ hx0 hx_Ico ht).le
          · exact (infected_pos_of_sol hx₀ hx0 hx_Ico ht).le
          · exact recovered_nonneg_of_sol hγ hx₀ hx0 hx_Ico ht
          · exact deceased_nonneg_of_sol hμ hx₀ hx0 hx_Ico ht
        · exact (totalPop_def (x t)).symm.trans (totalPop_eq_const_of_sol hx0 hx_Ico ht)
        · have hge := livingPop_ge_exp_of_sol hβ hγ hμ hω hx₀ hx0 hx_Ico ht
          have hexp : Real.exp (-μ * T) ≤ Real.exp (-μ * t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.mpr hμ.le))
          exact (mul_le_mul_of_nonneg_left hexp hx₀.livingPop_pos.le).trans hge
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
          (hescape hbdd K_T hKT_compact hKT_sub)).exists
      exact ht_notK (hx_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hx_Ici : ∀ t ∈ Ici (0 : ℝ),
      x t ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x t)) (Ici 0) t :=
    fun t ht ↦ ⟨(hx_sol t (hIci_sub ht)).1, (hx_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩
  refine ⟨x, hx0, fun t ht ↦ ?_, fun y hy0 hy ↦ ?_⟩
  · have hT_mem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
    have hx_Ico : ∀ s ∈ Ico 0 (t + 1),
        x s ∈ livingDomain ∧ HasDerivWithinAt x (vectorField β γ μ ω (x s)) (Ici 0) s :=
      fun s hs ↦ hx_Ici s hs.1
    exact ⟨(hx_Ici t ht).1, (hx_sol t (hIci_sub ht)).2,
      totalPop_eq_const_of_sol hx0 hx_Ico hT_mem,
      susceptible_pos_of_sol hβ hγ hω hx₀ hx0 hx_Ico hT_mem,
      infected_pos_of_sol hx₀ hx0 hx_Ico hT_mem,
      recovered_nonneg_of_sol hγ hx₀ hx0 hx_Ico hT_mem,
      deceased_nonneg_of_sol hμ hx₀ hx0 hx_Ico hT_mem,
      fun ht_pos ↦ ⟨recovered_pos_of_sol hγ hx₀ hx0 hx_Ico hT_mem ht_pos,
        deceased_pos_of_sol hμ hx₀ hx0 hx_Ico hT_mem ht_pos⟩,
      livingPop_ge_exp_of_sol hβ hγ hμ hω hx₀ hx0 hx_Ico hT_mem,
      coord_le_totalPop_of_sol hβ hγ hμ hω hx₀ hx0 hx_Ico hT_mem⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_livingDomain hv_c1 hy hx_Ici
      (hy0.trans hx0.symm)

/-- **Global existence, uniqueness, positivity, and boundedness for `ω > 0`**: for any strictly
positive parameters `β, γ, μ, ω > 0` and admissible initial data `x₀`
(`S₀ > 0`, `I₀ > 0`, `R₀ ≥ 0`, `D₀ ≥ 0`), there exists a unique global forward solution
`x : ℝ → EuclideanSpace ℝ (Fin 4)` on `[0, ∞)` staying in `livingDomain`, conserving
`totalPop`, preserving positivity and nonnegativity of all compartments, and bounded by
`totalPop x₀`. -/
theorem corollary_one {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 < ω)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : IsAdmissibleInit x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ livingDomain ∧
        HasDerivAt x (vectorField β γ μ ω (x t)) t ∧
        totalPop (x t) = totalPop x₀ ∧
        0 < x t 0 ∧
        0 < x t 1 ∧
        0 ≤ x t 2 ∧
        0 ≤ x t 3 ∧
        (0 < t → 0 < x t 2 ∧ 0 < x t 3) ∧
        livingPop x₀ * Real.exp (-μ * t) ≤ livingPop (x t) ∧
        ∀ j : Fin 4, x t j ≤ totalPop x₀) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ livingDomain ∧ HasDerivWithinAt y (vectorField β γ μ ω (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) :=
  existsUnique_global_sol_of_nonneg_omega hβ hγ hμ hω.le hx₀

/-- **Non-vacuity sanity check (COVID-19 parameter regime)**: instantiating
`corollary_one` at `β = 1/2`, `γ = 2/25`, `μ = 1/100`, `ω = 1/200`, and initial state
`(900, 100, 0, 0)` yields a unique global positive bounded solution on `[0, ∞)`. -/
theorem exists_covid19_global_sol :
    let x₀ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => 900 | 1 => 100 | _ => 0
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ livingDomain ∧
        HasDerivAt x (vectorField (1 / 2) (2 / 25) (1 / 100) (1 / 200) (x t)) t ∧
        totalPop (x t) = 1000 ∧
        0 < x t 0 ∧
        0 < x t 1 ∧
        0 ≤ x t 2 ∧
        0 ≤ x t 3 ∧
        (0 < t → 0 < x t 2 ∧ 0 < x t 3) ∧
        1000 * Real.exp (-(1 / 100) * t) ≤ livingPop (x t) ∧
        ∀ j : Fin 4, x t j ≤ 1000) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ livingDomain ∧
          HasDerivWithinAt y (vectorField (1 / 2) (2 / 25) (1 / 100) (1 / 200) (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  intro x₀
  have hx₀ : IsAdmissibleInit x₀ := by
    rw [isAdmissibleInit_iff]
    norm_num [x₀]
  have htot : totalPop x₀ = 1000 := by
    rw [totalPop_eq]
    norm_num [x₀]
  have hNL : livingPop x₀ = 1000 := by
    rw [livingPop_eq]
    norm_num [x₀]
  obtain ⟨x, hx0, hsol, huniq⟩ :=
    corollary_one (β := 1 / 2) (γ := 2 / 25) (μ := 1 / 100) (ω := 1 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀
  refine ⟨x, hx0, fun t ht ↦ ?_, huniq⟩
  rcases hsol t ht with ⟨hdom, hd, hmass, hS, hI, hR, hD, hpos, hNL_ge, hle⟩
  refine ⟨hdom, hd, hmass.trans htot, hS, hI, hR, hD, hpos, ?_, fun j ↦ (hle j).trans_eq htot⟩
  simpa only [hNL, neg_div, one_div] using hNL_ge

end GlobalWellPosedness

end Papers.arxiv_2508_16766
