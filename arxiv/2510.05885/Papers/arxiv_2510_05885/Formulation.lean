module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexis Montoison, François Pacaud, Michael Saunders, Sungho Shin, and Dominique Orban,
"MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs",
arXiv:2510.05885, https://arxiv.org/abs/2510.05885.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.NonlinearProgramming.MFCQ

/-!
# MadNCL Subproblem Formulations, Gradient Scaling, and MPCC Degeneracy

Formalization of the nonlinear program formulations, constraint qualification guarantees, automatic
gradient scaling, and complementarity degeneracy properties from Alexis Montoison, François Pacaud,
Michael Saunders, Sungho Shin, and Dominique Orban, *MadNCL: A GPU Implementation of Algorithm NCL
for Large-Scale, Degenerate Nonlinear Programs* (`arXiv:2510.05885`,
<https://arxiv.org/abs/2510.05885>):

1. **NLP, bound-constrained ($\mathrm{BC}_k$), and nonlinearly constrained ($\mathrm{NC}_k$)
   subproblem equivalences & full row rank**:
   - Feasible sets `nlpFeasibleSet`, `nclFeasibleSet`, and subproblem objectives `bclObjective`,
     `nclObjective`, together with exact global (`isMinOn_bcl_iff_ncl`) and local
     (`isLocalMinOn_bcl_iff_ncl`) minimizer equivalences and connection to
     `AugmentedLagrangian.augLagObjective`.
   - Canonical `Optimization.NonlinearProgram` encodings `nlpProgram` and `nclProgram`,
     unconditional full row rank `hasFullRowRank_fromCols_one` of $\begin{bmatrix} J & I
     \end{bmatrix}$, unconditional linear independence `linearIndependent_fderiv_nclProgram_eqCon`
     of equality constraint derivatives, unconditional LICQ and MFCQ (`hasLICQ_nclProgram`,
     `hasMFCQ_nclProgram`) under `∀ i, ℓ i < u i`, sharpness `not_hasMFCQ_nclProgram_of_eq_bounds`
     when `ℓ i₀ = u i₀`, and a non-vacuity `Fin 2` witness `exists_nclProgram_witness_fin2`.
2. **Automatic gradient scaling**:
   - Guarded scaling factor `scalingFactor` implementing
     $\max\{10^{-8}, \min(1, \tau / \|g\|_\infty)\}$ (returning $1$ at $\|g\|_\infty \le 0$),
     coordinate-space specializations `objScalingFactor` and `conScalingFactor`, and scaled
     nonlinear program `scaledProgram`.
   - Exact invariance of feasibility (`isFeasible_scaledProgram_iff`), global and local minimizers
     (`isMinOn_scaledProgram_iff`, `isLocalMinOn_scaledProgram_iff`), KKT points with explicit
     multiplier rescaling (`isKKTPoint_scaledProgram_iff`), MFCQ (`hasMFCQ_scaledProgram_iff`),
     and LICQ (`hasLICQ_scaledProgram_iff`), plus `isKKTPoint_autoScaledProgram_iff`.
3. **Universal constraint-qualification failure for MPCCs**:
   - Equality and inequality MPCC encodings `mpccEqProgram` and `mpccIneqProgram` over any
     real normed space, proving that both MFCQ and LICQ fail at every feasible point
     (`not_hasMFCQ_mpccEqProgram`, `not_hasLICQ_mpccEqProgram`, `not_hasMFCQ_mpccIneqProgram`,
     `not_hasLICQ_mpccIneqProgram`), illustrated by a non-degenerate `EuclideanSpace ℝ (Fin 2)`
     global-minimum witness (`exists_mpcc_witness_fin2`).

## Main declarations

- Subproblem formulations & CQs: `Papers.«arxiv-2510.05885».nlpFeasibleSet`,
  `Papers.«arxiv-2510.05885».bclObjective`, `Papers.«arxiv-2510.05885».bclObjective_eq_of_eq`,
  `Papers.«arxiv-2510.05885».nclObjective`,
  `Papers.«arxiv-2510.05885».nclObjective_eq_bclObjective`,
  `Papers.«arxiv-2510.05885».nclObjective_eq_augLagObjective`,
  `Papers.«arxiv-2510.05885».nclFeasibleSet`, `Papers.«arxiv-2510.05885».image_fst_nclFeasibleSet`,
  `Papers.«arxiv-2510.05885».isMinOn_bcl_iff_ncl`,
  `Papers.«arxiv-2510.05885».isLocalMinOn_bcl_iff_ncl`, `Papers.«arxiv-2510.05885».nlpProgram`,
  `Papers.«arxiv-2510.05885».isFeasible_nlpProgram_iff`, `Papers.«arxiv-2510.05885».nclProgram`,
  `Papers.«arxiv-2510.05885».isFeasible_nclProgram_iff`,
  `Papers.«arxiv-2510.05885».hasFullRowRank_fromCols_one`,
  `Papers.«arxiv-2510.05885».linearIndependent_fderiv_nclProgram_eqCon`,
  `Papers.«arxiv-2510.05885».hasLICQ_nclProgram`, `Papers.«arxiv-2510.05885».hasMFCQ_nclProgram`,
  `Papers.«arxiv-2510.05885».not_hasMFCQ_nclProgram_of_eq_bounds`,
  `Papers.«arxiv-2510.05885».exists_nclProgram_witness_fin2`.
- Automatic gradient scaling: `Papers.«arxiv-2510.05885».scalingFactor`,
  `Papers.«arxiv-2510.05885».scalingFactor_eq_of_pos`,
  `Papers.«arxiv-2510.05885».scalingFactor_zero`,
  `Papers.«arxiv-2510.05885».scalingFactor_mem_Icc`, `Papers.«arxiv-2510.05885».scalingFactor_pos`,
  `Papers.«arxiv-2510.05885».objScalingFactor`, `Papers.«arxiv-2510.05885».conScalingFactor`,
  `Papers.«arxiv-2510.05885».scaledProgram`,
  `Papers.«arxiv-2510.05885».isFeasible_scaledProgram_iff`,
  `Papers.«arxiv-2510.05885».isMinOn_scaledProgram_iff`,
  `Papers.«arxiv-2510.05885».isLocalMinOn_scaledProgram_iff`,
  `Papers.«arxiv-2510.05885».isKKTPoint_scaledProgram_iff`,
  `Papers.«arxiv-2510.05885».hasMFCQ_scaledProgram_iff`,
  `Papers.«arxiv-2510.05885».hasLICQ_scaledProgram_iff`,
  `Papers.«arxiv-2510.05885».isKKTPoint_autoScaledProgram_iff`.
- MPCC degeneracy: `Papers.«arxiv-2510.05885».mpccEqProgram`,
  `Papers.«arxiv-2510.05885».isFeasible_mpccEqProgram_iff`,
  `Papers.«arxiv-2510.05885».mpccIneqProgram`,
  `Papers.«arxiv-2510.05885».isFeasible_mpccIneqProgram_iff`,
  `Papers.«arxiv-2510.05885».not_hasMFCQ_mpccEqProgram`,
  `Papers.«arxiv-2510.05885».not_hasLICQ_mpccEqProgram`,
  `Papers.«arxiv-2510.05885».not_hasMFCQ_mpccIneqProgram`,
  `Papers.«arxiv-2510.05885».not_hasLICQ_mpccIneqProgram`,
  `Papers.«arxiv-2510.05885».exists_mpcc_witness_fin2`.

## Source correspondence

Anchored to `arxiv.tex`:
- `\label{eqn:nlp}` and Section 1 (`\BCk`, `\NCk`, lines 156–207), Section 2.2
  (`\label{sec:ncl:inner}`, lines 320–332), and Section 3.1 (lines 461–545): `nlpFeasibleSet`,
  `bclObjective`, `nclObjective`, `nclFeasibleSet`, `isMinOn_bcl_iff_ncl`,
  `isLocalMinOn_bcl_iff_ncl`, `nlpProgram`, `nclProgram`, `hasFullRowRank_fromCols_one`,
  `linearIndependent_fderiv_nclProgram_eqCon`, `hasLICQ_nclProgram`, `hasMFCQ_nclProgram`,
  `not_hasMFCQ_nclProgram_of_eq_bounds`.
- Section 4.2 (`\label{sec:num:implementation}`, lines 845–857): `scalingFactor`,
  `objScalingFactor`, `conScalingFactor`, `scaledProgram`, and the scaling invariance theorems.
- Section 5.3 (`\label{sec:num:degenerate}`, lines 1084–1105): `mpccEqProgram`, `mpccIneqProgram`,
  `not_hasMFCQ_mpccEqProgram`, `not_hasLICQ_mpccEqProgram`, `not_hasMFCQ_mpccIneqProgram`,
  `not_hasLICQ_mpccIneqProgram`, `exists_mpcc_witness_fin2`.

## Formalization notes

See `README.md#formalization-notes` for the missing $(\Sigma_s + \hat{\rho}_k I)^{-1}$ factor
in the right-hand side of Proposition 3.1 (`\eqref{eq:K1s}`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2510_05885

/-! ### 1. NLP, $\mathrm{BC}_k$, and $\mathrm{NC}_k$ Subproblem Equivalences and Full Row Rank -/

section SubproblemFormulations

section FeasibleAndObjectives
variable {ι κ : Type*}

/-- Feasible set `{x | x ∈ Set.Icc ℓ u ∧ c x = 0}` for the equality- and box-constrained NLP. -/
def nlpFeasibleSet (c : (ι → ℝ) → (κ → ℝ)) (ℓ u : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ Set.Icc ℓ u ∧ c x = 0}

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».nlpFeasibleSet`. -/
lemma nlpFeasibleSet_def (c : (ι → ℝ) → (κ → ℝ)) (ℓ u : ι → ℝ) :
    nlpFeasibleSet c ℓ u = {x | x ∈ Set.Icc ℓ u ∧ c x = 0} := rfl

@[simp, grind =] lemma mem_nlpFeasibleSet_iff {c : (ι → ℝ) → (κ → ℝ)} {ℓ u x : ι → ℝ} :
    x ∈ nlpFeasibleSet c ℓ u ↔ x ∈ Set.Icc ℓ u ∧ c x = 0 := Iff.rfl

/-- Bound-constrained Augmented Lagrangian ($\mathrm{BC}_k$) subproblem objective
`φ x - yk ⬝ᵥ c x + (ρk / 2) * (c x ⬝ᵥ c x)`. -/
def bclObjective [Fintype κ] (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (x : ι → ℝ) : ℝ :=
  φ x - yk ⬝ᵥ c x + (ρk / 2) * (c x ⬝ᵥ c x)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».bclObjective`. -/
lemma bclObjective_def [Fintype κ] (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) :
    bclObjective φ c yk ρk = fun x ↦ φ x - yk ⬝ᵥ c x + (ρk / 2) * (c x ⬝ᵥ c x) := rfl

@[simp, grind =] lemma bclObjective_apply [Fintype κ] (φ : (ι → ℝ) → ℝ)
    (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ) (x : ι → ℝ) :
    bclObjective φ c yk ρk x = φ x - yk ⬝ᵥ c x + (ρk / 2) * (c x ⬝ᵥ c x) := rfl

/-- At any equality-feasible point `c x = 0`, `bclObjective` collapses to `φ x`. -/
theorem bclObjective_eq_of_eq [Fintype κ] (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) {x : ι → ℝ} (hcx : c x = 0) :
    bclObjective φ c yk ρk x = φ x := by
  simp [bclObjective_apply, hcx]

/-- Nonlinearly constrained Augmented Lagrangian ($\mathrm{NC}_k$) subproblem objective
`φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r)` over primal variables `x` and regularized residuals `r`. -/
def nclObjective [Fintype κ] (φ : (ι → ℝ) → ℝ) (yk : κ → ℝ) (ρk : ℝ)
    (x : ι → ℝ) (r : κ → ℝ) : ℝ :=
  φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».nclObjective`. -/
lemma nclObjective_def [Fintype κ] (φ : (ι → ℝ) → ℝ) (yk : κ → ℝ) (ρk : ℝ) :
    nclObjective φ yk ρk = fun x r ↦ φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r) := rfl

@[simp, grind =] lemma nclObjective_apply [Fintype κ] (φ : (ι → ℝ) → ℝ)
    (yk : κ → ℝ) (ρk : ℝ) (x : ι → ℝ) (r : κ → ℝ) :
    nclObjective φ yk ρk x r = φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r) := rfl

/-- On the constraint manifold `r = -c x`, `nclObjective` equals `bclObjective`. -/
theorem nclObjective_eq_bclObjective [Fintype κ] (φ : (ι → ℝ) → ℝ)
    (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ) (x : ι → ℝ) :
    nclObjective φ yk ρk x (-c x) = bclObjective φ c yk ρk x := by
  simp only [nclObjective_apply, bclObjective_apply, dotProduct_neg, neg_dotProduct, neg_neg]
  ring

/-- `nclObjective` coincides with `AugmentedLagrangian.augLagObjective` at shifted slack `c x + r`
and negated multiplier estimate `-yk`. -/
theorem nclObjective_eq_augLagObjective [Fintype κ] (φ : (ι → ℝ) → ℝ)
    (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ) (x : ι → ℝ) (r : κ → ℝ) :
    nclObjective φ yk ρk x r = AugmentedLagrangian.augLagObjective φ c (-yk) ρk x (c x + r) := by
  rw [nclObjective_apply, AugmentedLagrangian.augLagObjective_def]
  have hsub : c x - (c x + r) = -r := by ext j; simp
  rw [hsub, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Feasible set `{p | p.1 ∈ Set.Icc ℓ u ∧ c p.1 + p.2 = 0}` for the $\mathrm{NC}_k$ subproblem. -/
def nclFeasibleSet (c : (ι → ℝ) → (κ → ℝ)) (ℓ u : ι → ℝ) : Set ((ι → ℝ) × (κ → ℝ)) :=
  {p | p.1 ∈ Set.Icc ℓ u ∧ c p.1 + p.2 = 0}

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».nclFeasibleSet`. -/
lemma nclFeasibleSet_def (c : (ι → ℝ) → (κ → ℝ)) (ℓ u : ι → ℝ) :
    nclFeasibleSet c ℓ u = {p | p.1 ∈ Set.Icc ℓ u ∧ c p.1 + p.2 = 0} := rfl

@[simp, grind =] lemma mem_nclFeasibleSet_iff {c : (ι → ℝ) → (κ → ℝ)} {ℓ u : ι → ℝ}
    {p : (ι → ℝ) × (κ → ℝ)} :
    p ∈ nclFeasibleSet c ℓ u ↔ p.1 ∈ Set.Icc ℓ u ∧ c p.1 + p.2 = 0 := Iff.rfl

/-- Because the residual `r` is unconstrained in `nclFeasibleSet`, the first-coordinate projection
of `nclFeasibleSet` equals the $\mathrm{BC}_k$ box `Set.Icc ℓ u`. -/
@[simp] theorem image_fst_nclFeasibleSet (c : (ι → ℝ) → (κ → ℝ)) (ℓ u : ι → ℝ) :
    Prod.fst '' nclFeasibleSet c ℓ u = Set.Icc ℓ u := by
  ext x
  exact ⟨fun ⟨⟨_, _⟩, hx', rfl⟩ ↦ hx'.1, fun hx ↦ ⟨(x, -c x), ⟨hx, add_neg_cancel (c x)⟩, rfl⟩⟩

/-- A point `x` belongs to `nlpFeasibleSet c ℓ u` if and only if `(x, 0) ∈ nclFeasibleSet c ℓ u`. -/
theorem prod_zero_mem_nclFeasibleSet_iff {c : (ι → ℝ) → (κ → ℝ)} {ℓ u x : ι → ℝ} :
    (x, (0 : κ → ℝ)) ∈ nclFeasibleSet c ℓ u ↔ x ∈ nlpFeasibleSet c ℓ u := by
  simp [add_zero]

/-- Global optimality equivalence between $\mathrm{BC}_k$ and $\mathrm{NC}_k$: `x` minimizes
`bclObjective φ c yk ρk` over `Set.Icc ℓ u` if and only if `(x, -c x)` minimizes
`(x, r) ↦ nclObjective φ yk ρk x r` over `nclFeasibleSet c ℓ u`. -/
theorem isMinOn_bcl_iff_ncl [Fintype κ] (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ) {x : ι → ℝ} :
    IsMinOn (bclObjective φ c yk ρk) (Set.Icc ℓ u) x ↔
      IsMinOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ nclObjective φ yk ρk p.1 p.2)
        (nclFeasibleSet c ℓ u) (x, -c x) := by
  constructor
  · intro hmin ⟨v, r⟩ ⟨hv, hcr⟩
    have hr : r = -c v := eq_neg_of_add_eq_zero_right hcr
    change nclObjective φ yk ρk x (-c x) ≤ nclObjective φ yk ρk v r
    rw [hr, nclObjective_eq_bclObjective, nclObjective_eq_bclObjective]
    exact hmin hv
  · intro hmin v hv
    have hmem : (v, -c v) ∈ nclFeasibleSet c ℓ u := ⟨hv, add_neg_cancel (c v)⟩
    have hle := hmin hmem
    change nclObjective φ yk ρk x (-c x) ≤ nclObjective φ yk ρk v (-c v) at hle
    rwa [nclObjective_eq_bclObjective, nclObjective_eq_bclObjective] at hle

/-- Local optimality equivalence between $\mathrm{BC}_k$ and $\mathrm{NC}_k$ when `c` is
continuous at `x`. -/
theorem isLocalMinOn_bcl_iff_ncl [Fintype κ] (φ : (ι → ℝ) → ℝ) {c : (ι → ℝ) → (κ → ℝ)}
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ) {x : ι → ℝ} (hc : ContinuousAt c x) :
    IsLocalMinOn (bclObjective φ c yk ρk) (Set.Icc ℓ u) x ↔
      IsLocalMinOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ nclObjective φ yk ρk p.1 p.2)
        (nclFeasibleSet c ℓ u) (x, -c x) := by
  constructor
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    rcases Filter.eventually_iff_exists_mem.mp hloc with ⟨U, hU, hle⟩
    refine Filter.eventually_iff_exists_mem.mpr
      ⟨U ×ˢ Set.univ, prod_mem_nhds hU Filter.univ_mem, ?_⟩
    rintro ⟨v, r⟩ ⟨hvU, _⟩ ⟨hv, hcr⟩
    have hr : r = -c v := eq_neg_of_add_eq_zero_right hcr
    change nclObjective φ yk ρk x (-c x) ≤ nclObjective φ yk ρk v r
    rw [hr, nclObjective_eq_bclObjective, nclObjective_eq_bclObjective]
    exact hle v hvU hv
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hpull := (continuousAt_id.prodMk hc.neg).tendsto.eventually hloc
    filter_upwards [hpull] with v hv hv_box
    have hle := hv ⟨hv_box, add_neg_cancel (c v)⟩
    change nclObjective φ yk ρk x (-c x) ≤ nclObjective φ yk ρk v (-c v) at hle
    rwa [nclObjective_eq_bclObjective, nclObjective_eq_bclObjective] at hle

end FeasibleAndObjectives

section Programs
variable {ι κ : Type*} (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ)) (ℓ u : ι → ℝ)

/-- Canonical `Optimization.NonlinearProgram` encoding of the box- and equality-constrained NLP:
`eqCon j x = c x j`, lower-bound inequalities `x i - ℓ i ≥ 0`, and upper-bound inequalities
`u i - x i ≥ 0`. -/
def nlpProgram : Optimization.NonlinearProgram (ι → ℝ) κ (ι ⊕ ι) where
  obj := φ
  eqCon j x := c x j
  ineqCon := Sum.elim (fun i x ↦ x i - ℓ i) (fun i x ↦ u i - x i)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».nlpProgram`. -/
lemma nlpProgram_def :
    nlpProgram φ c ℓ u =
      ⟨φ, fun j x ↦ c x j, Sum.elim (fun i x ↦ x i - ℓ i) (fun i x ↦ u i - x i)⟩ := rfl

@[simp, grind =] lemma nlpProgram_obj : (nlpProgram φ c ℓ u).obj = φ := rfl
@[simp, grind =] lemma nlpProgram_eqCon (j : κ) (x : ι → ℝ) :
    (nlpProgram φ c ℓ u).eqCon j x = c x j := rfl
@[simp, grind =] lemma nlpProgram_ineqCon_inl (i : ι) (x : ι → ℝ) :
    (nlpProgram φ c ℓ u).ineqCon (Sum.inl i) x = x i - ℓ i := rfl
@[simp, grind =] lemma nlpProgram_ineqCon_inr (i : ι) (x : ι → ℝ) :
    (nlpProgram φ c ℓ u).ineqCon (Sum.inr i) x = u i - x i := rfl

/-- Feasibility for `nlpProgram` matches membership in `nlpFeasibleSet`. -/
theorem isFeasible_nlpProgram_iff (x : ι → ℝ) :
    (nlpProgram φ c ℓ u).IsFeasible x ↔ x ∈ nlpFeasibleSet c ℓ u := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, mem_nlpFeasibleSet_iff]
  refine ⟨fun ⟨hc, hi⟩ ↦ ⟨⟨fun i ↦ sub_nonneg.mp (hi (.inl i)),
      fun i ↦ sub_nonneg.mp (hi (.inr i))⟩, funext hc⟩,
    fun ⟨⟨hl, hu⟩, hc⟩ ↦ ⟨fun j ↦ congr_fun hc j, fun s ↦ ?_⟩⟩
  rcases s with i | i <;> [exact sub_nonneg.mpr (hl i); exact sub_nonneg.mpr (hu i)]

/-- The feasible set of `nlpProgram` equals `nlpFeasibleSet`. -/
@[simp] theorem feasibleSet_nlpProgram :
    (nlpProgram φ c ℓ u).feasibleSet = nlpFeasibleSet c ℓ u := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_nlpProgram_iff]

end Programs

section NCLProgram
variable {ι κ : Type*} [Fintype κ] (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
  (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)

/-- Canonical `Optimization.NonlinearProgram` encoding of the $\mathrm{NC}_k$ subproblem over
`((ι → ℝ) × (κ → ℝ))`: objective `nclObjective φ yk ρk`, equalities `c x j + r j = 0`, and
box inequalities `x i - ℓ i ≥ 0`, `u i - x i ≥ 0`. -/
def nclProgram : Optimization.NonlinearProgram ((ι → ℝ) × (κ → ℝ)) κ (ι ⊕ ι) where
  obj p := nclObjective φ yk ρk p.1 p.2
  eqCon j p := c p.1 j + p.2 j
  ineqCon := Sum.elim (fun i p ↦ p.1 i - ℓ i) (fun i p ↦ u i - p.1 i)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».nclProgram`. -/
lemma nclProgram_def :
    nclProgram φ c yk ρk ℓ u =
      ⟨fun p ↦ nclObjective φ yk ρk p.1 p.2, fun j p ↦ c p.1 j + p.2 j,
        Sum.elim (fun i p ↦ p.1 i - ℓ i) (fun i p ↦ u i - p.1 i)⟩ := rfl

@[simp, grind =] lemma nclProgram_obj (p : (ι → ℝ) × (κ → ℝ)) :
    (nclProgram φ c yk ρk ℓ u).obj p = nclObjective φ yk ρk p.1 p.2 := rfl
@[simp, grind =] lemma nclProgram_eqCon (j : κ) (p : (ι → ℝ) × (κ → ℝ)) :
    (nclProgram φ c yk ρk ℓ u).eqCon j p = c p.1 j + p.2 j := rfl
@[simp, grind =] lemma nclProgram_ineqCon_inl (i : ι) (p : (ι → ℝ) × (κ → ℝ)) :
    (nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inl i) p = p.1 i - ℓ i := rfl
@[simp, grind =] lemma nclProgram_ineqCon_inr (i : ι) (p : (ι → ℝ) × (κ → ℝ)) :
    (nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inr i) p = u i - p.1 i := rfl

/-- Feasibility for `nclProgram` matches membership in `nclFeasibleSet`. -/
theorem isFeasible_nclProgram_iff (p : (ι → ℝ) × (κ → ℝ)) :
    (nclProgram φ c yk ρk ℓ u).IsFeasible p ↔ p ∈ nclFeasibleSet c ℓ u := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, mem_nclFeasibleSet_iff]
  refine ⟨fun ⟨hc, hi⟩ ↦ ⟨⟨fun i ↦ sub_nonneg.mp (hi (.inl i)),
      fun i ↦ sub_nonneg.mp (hi (.inr i))⟩, funext hc⟩,
    fun ⟨⟨hl, hu⟩, hc⟩ ↦ ⟨fun j ↦ congr_fun hc j, fun s ↦ ?_⟩⟩
  rcases s with i | i <;> [exact sub_nonneg.mpr (hl i); exact sub_nonneg.mpr (hu i)]

/-- The feasible set of `nclProgram` equals `nclFeasibleSet`. -/
@[simp] theorem feasibleSet_nclProgram :
    (nclProgram φ c yk ρk ℓ u).feasibleSet = nclFeasibleSet c ℓ u := by
  ext p
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_nclProgram_iff]

end NCLProgram

/-- The augmented equality Jacobian $\begin{bmatrix} J & I \end{bmatrix}$ has full row rank
unconditionally for every matrix `J : Matrix κ ι ℝ`. -/
theorem hasFullRowRank_fromCols_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix κ ι ℝ) : (Matrix.fromCols J (1 : Matrix κ κ ℝ)).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  intro y
  refine ⟨Sum.elim 0 y, ?_⟩
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add, Matrix.one_mulVec]

private lemma fderiv_nclProgram_eqCon {ι κ : Type*} [Finite ι] [Fintype κ]
    (φ : (ι → ℝ) → ℝ) {c : (ι → ℝ) → (κ → ℝ)} (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    {x : ι → ℝ} (r : κ → ℝ) {j : κ} (hc : DifferentiableAt ℝ (fun v ↦ c v j) x) :
    fderiv ℝ ((nclProgram φ c yk ρk ℓ u).eqCon j) (x, r) =
      (fderiv ℝ (fun v ↦ c v j) x).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfst_p : HasFDerivAt (Prod.fst : (ι → ℝ) × (κ → ℝ) → (ι → ℝ))
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) (x, r) :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).hasFDerivAt
  have hfst := hc.hasFDerivAt.comp (x, r) hfst_p
  have hsnd : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) (x, r) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt
  exact (hfst.add hsnd).fderiv

private lemma fderiv_nclProgram_ineqCon_inl {ι κ : Type*} [Finite ι] [Fintype κ]
    (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (i : ι) :
    fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inl i)) (x, r) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hp0 : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))) (x, r) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt
  exact (hp0.sub_const (ℓ i)).fderiv

private lemma fderiv_nclProgram_ineqCon_inr {ι κ : Type*} [Finite ι] [Fintype κ]
    (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (i : ι) :
    fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inr i)) (x, r) =
      -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hp0 : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))) (x, r) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt
  exact (hp0.const_sub (u i)).fderiv

/-- The equality constraint Fréchet derivatives of `nclProgram` at `(x, r)` are unconditionally
linearly independent whenever every component `v ↦ c v j` is differentiable at `x`. -/
theorem linearIndependent_fderiv_nclProgram_eqCon {ι κ : Type*} [Finite ι] [Fintype κ]
    (φ : (ι → ℝ) → ℝ) {c : (ι → ℝ) → (κ → ℝ)} (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    {x : ι → ℝ} (r : κ → ℝ) (hc : ∀ j, DifferentiableAt ℝ (fun v ↦ c v j) x) :
    LinearIndependent ℝ (fun j : κ ↦ fderiv ℝ ((nclProgram φ c yk ρk ℓ u).eqCon j) (x, r)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro μ hsum k
  have hval := congr_arg (fun L : StrongDual ℝ ((ι → ℝ) × (κ → ℝ)) ↦
    L ((0 : ι → ℝ), Pi.single k (1 : ℝ))) hsum
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    zero_apply] at hval
  have hterm : ∀ j : κ, fderiv ℝ ((nclProgram φ c yk ρk ℓ u).eqCon j) (x, r)
      ((0 : ι → ℝ), Pi.single k (1 : ℝ)) = if j = k then 1 else 0 := fun j ↦ by
    rw [fderiv_nclProgram_eqCon φ yk ρk ℓ u r (hc j)]
    simp [Pi.single_apply, eq_comm]
  simp_rw [hterm] at hval
  simpa using hval

/-- Unconditional LICQ for `nclProgram`: whenever `∀ i, ℓ i < u i` and every constraint component
`v ↦ c v j` is differentiable at `x`, `nclProgram` satisfies LICQ at `(x, r)` (and in particular at
every feasible `(x, r)`) without any rank or regularity assumptions on `c`. -/
theorem hasLICQ_nclProgram {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : (ι → ℝ) → ℝ)
    {c : (ι → ℝ) → (κ → ℝ)} (yk : κ → ℝ) (ρk : ℝ) {ℓ u : ι → ℝ} (hlu : ∀ i, ℓ i < u i)
    {x : ι → ℝ} (r : κ → ℝ) (hc : ∀ j, DifferentiableAt ℝ (fun v ↦ c v j) x) :
    (nclProgram φ c yk ρk ℓ u).HasLICQ (x, r) := by
  classical
  let P := nclProgram φ c yk ρk ℓ u
  rw [P.hasLICQ_iff_forall_sum_eq_zero (x, r)]
  intro μ lam hzero hsum
  have hμ : μ = 0 := by
    ext k
    have hval := congr_arg (fun L : StrongDual ℝ ((ι → ℝ) × (κ → ℝ)) ↦
      L ((0 : ι → ℝ), Pi.single k (1 : ℝ))) hsum
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, zero_apply] at hval
    have heq_t : ∀ j : κ, fderiv ℝ (P.eqCon j) (x, r) ((0 : ι → ℝ), Pi.single k (1 : ℝ)) =
        if j = k then 1 else 0 := fun j ↦ by
      change fderiv ℝ ((nclProgram φ c yk ρk ℓ u).eqCon j) (x, r) _ = _
      rw [fderiv_nclProgram_eqCon φ yk ρk ℓ u r (hc j)]
      simp [Pi.single_apply, eq_comm]
    have hineq_t : ∀ s : ι ⊕ ι,
        fderiv ℝ (P.ineqCon s) (x, r) ((0 : ι → ℝ), Pi.single k (1 : ℝ)) = 0 := fun s ↦ by
      rcases s with i | i
      · change fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inl i)) (x, r) _ = 0
        rw [fderiv_nclProgram_ineqCon_inl]; simp
      · change fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inr i)) (x, r) _ = 0
        rw [fderiv_nclProgram_ineqCon_inr]; simp
    simp_rw [heq_t, hineq_t, mul_zero, Finset.sum_const_zero, add_zero] at hval
    simpa using hval
  have hsum_ineq : ∑ s : ι ⊕ ι, lam s • fderiv ℝ (P.ineqCon s) (x, r) = 0 := by
    simpa [hμ] using hsum
  have hlam_eq : ∀ i : ι, lam (Sum.inl i) = lam (Sum.inr i) := fun i ↦ by
    have hval := congr_arg (fun L : StrongDual ℝ ((ι → ℝ) × (κ → ℝ)) ↦
      L (Pi.single i (1 : ℝ), (0 : κ → ℝ))) hsum_ineq
    simp only [Fintype.sum_sum_type, zero_apply] at hval
    have hinl_t : ∀ i' : ι, fderiv ℝ (P.ineqCon (Sum.inl i')) (x, r)
        (Pi.single i (1 : ℝ), (0 : κ → ℝ)) = if i' = i then 1 else 0 := fun i' ↦ by
      change fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inl i')) (x, r) _ = _
      rw [fderiv_nclProgram_ineqCon_inl]; simp [Pi.single_apply, eq_comm]
    have hinr_t : ∀ i' : ι, fderiv ℝ (P.ineqCon (Sum.inr i')) (x, r)
        (Pi.single i (1 : ℝ), (0 : κ → ℝ)) = -(if i' = i then 1 else 0) := fun i' ↦ by
      change fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inr i')) (x, r) _ = _
      rw [fderiv_nclProgram_ineqCon_inr]
      change -(((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i').comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))) (Pi.single i (1 : ℝ), (0 : κ → ℝ))) = _
      simp [Pi.single_apply, eq_comm]
    simp_rw [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hinl_t, hinr_t] at hval
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_neg, Finset.sum_neg_distrib] at hval
    linarith
  refine ⟨hμ, funext fun s ↦ ?_⟩
  rcases s with i | i
  · by_cases hi : Sum.inl i ∈ P.activeSet (x, r)
    · have hact_eq : x i - ℓ i = 0 := by
        simpa [P, Optimization.NonlinearProgram.mem_activeSet_iff] using hi
      have hnot : Sum.inr i ∉ P.activeSet (x, r) := by
        rw [Optimization.NonlinearProgram.mem_activeSet_iff]
        change u i - x i ≠ 0; linarith [hlu i]
      rw [hlam_eq i, hzero (Sum.inr i) hnot]; rfl
    · exact hzero (Sum.inl i) hi
  · by_cases hi : Sum.inr i ∈ P.activeSet (x, r)
    · have hact_eq : u i - x i = 0 := by
        simpa [P, Optimization.NonlinearProgram.mem_activeSet_iff] using hi
      have hnot : Sum.inl i ∉ P.activeSet (x, r) := by
        rw [Optimization.NonlinearProgram.mem_activeSet_iff]
        change x i - ℓ i ≠ 0; linarith [hlu i]
      rw [← hlam_eq i, hzero (Sum.inl i) hnot]; rfl
    · exact hzero (Sum.inr i) hi

/-- Unconditional MFCQ for `nclProgram`: whenever `∀ i, ℓ i < u i` and every constraint component
`v ↦ c v j` is differentiable at `x`, `nclProgram` satisfies MFCQ at `(x, r)`. -/
theorem hasMFCQ_nclProgram {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : (ι → ℝ) → ℝ)
    {c : (ι → ℝ) → (κ → ℝ)} (yk : κ → ℝ) (ρk : ℝ) {ℓ u : ι → ℝ} (hlu : ∀ i, ℓ i < u i)
    {x : ι → ℝ} (r : κ → ℝ) (hc : ∀ j, DifferentiableAt ℝ (fun v ↦ c v j) x) :
    (nclProgram φ c yk ρk ℓ u).HasMFCQ (x, r) :=
  (hasLICQ_nclProgram φ yk ρk hlu r hc).hasMFCQ

/-- Sharpness of the strict box assumption `∀ i, ℓ i < u i`: if `ℓ i₀ = u i₀` and `x i₀ = ℓ i₀`,
both the lower and upper bound constraints at `i₀` are active with opposite derivatives, so MFCQ
(and hence LICQ) fails for `nclProgram` at `(x, r)`. -/
theorem not_hasMFCQ_nclProgram_of_eq_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ)
    {ℓ u : ι → ℝ} {i₀ : ι} (hlu : ℓ i₀ = u i₀) {x : ι → ℝ} (hx : x i₀ = ℓ i₀) (r : κ → ℝ) :
    ¬ (nclProgram φ c yk ρk ℓ u).HasMFCQ (x, r) := by
  let P := nclProgram φ c yk ρk ℓ u
  rw [P.hasMFCQ_iff (x, r)]
  rintro ⟨-, d, -, hdIneq⟩
  have hactL : Sum.inl i₀ ∈ P.activeSet (x, r) := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff]; change x i₀ - ℓ i₀ = 0; linarith
  have hactR : Sum.inr i₀ ∈ P.activeSet (x, r) := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff]; change u i₀ - x i₀ = 0; linarith
  have hposL := hdIneq (Sum.inl i₀) hactL
  have hposR := hdIneq (Sum.inr i₀) hactR
  change 0 < fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inl i₀)) (x, r) d at hposL
  change 0 < fderiv ℝ ((nclProgram φ c yk ρk ℓ u).ineqCon (Sum.inr i₀)) (x, r) d at hposR
  rw [fderiv_nclProgram_ineqCon_inl] at hposL
  rw [fderiv_nclProgram_ineqCon_inr] at hposR
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.proj_apply] at hposL hposR
  linarith

/-- Non-vacuity witness on `Fin 2`: a rank-deficient equality constraint `(x 0 + x 1, x 0 + x 1)`
with two-sided bounds `[-1, 1]` whose `nclProgram` is feasible at `((0, 0), (0, 0))`, satisfies
both LICQ and MFCQ, and realizes the global minimum equivalence between $\mathrm{BC}_k$ and
$\mathrm{NC}_k$. -/
theorem exists_nclProgram_witness_fin2 :
    ∃ (φ : (Fin 2 → ℝ) → ℝ) (c : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (yk : Fin 2 → ℝ)
      (ρk : ℝ) (ℓ u x : Fin 2 → ℝ) (r : Fin 2 → ℝ),
      (nclProgram φ c yk ρk ℓ u).IsFeasible (x, r) ∧
      (nclProgram φ c yk ρk ℓ u).HasLICQ (x, r) ∧
      (nclProgram φ c yk ρk ℓ u).HasMFCQ (x, r) ∧
      IsMinOn (bclObjective φ c yk ρk) (Set.Icc ℓ u) x ∧
      IsMinOn (nclProgram φ c yk ρk ℓ u).obj (nclProgram φ c yk ρk ℓ u).feasibleSet (x, r) := by
  let φ : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2
  let c : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v _ ↦ v 0 + v 1
  let yk : Fin 2 → ℝ := 0
  let ρk : ℝ := 1
  let ℓ : Fin 2 → ℝ := fun _ ↦ -1
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := 0
  let r : Fin 2 → ℝ := 0
  have hlu : ∀ i : Fin 2, ℓ i < u i := fun _ ↦ by norm_num [ℓ, u]
  have hc : ∀ j : Fin 2, DifferentiableAt ℝ (fun v : Fin 2 → ℝ ↦ c v j) x := fun _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt)
  have hfeas : (nclProgram φ c yk ρk ℓ u).IsFeasible (x, r) := by
    rw [isFeasible_nclProgram_iff, mem_nclFeasibleSet_iff]
    refine ⟨⟨fun _ ↦ by norm_num [x, ℓ], fun _ ↦ by norm_num [x, u]⟩, by ext j; simp [c, x, r]⟩
  have hmin_bcl : IsMinOn (bclObjective φ c yk ρk) (Set.Icc ℓ u) x := by
    intro v _
    have hc_nn : 0 ≤ c v ⬝ᵥ c v := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (c v j)
    change φ x - yk ⬝ᵥ c x + (ρk / 2) * (c x ⬝ᵥ c x) ≤
      φ v - yk ⬝ᵥ c v + (ρk / 2) * (c v ⬝ᵥ c v)
    simp only [φ, yk, ρk, x, Pi.zero_apply, zero_dotProduct, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hcx : c 0 = 0 := by ext j; simp [c]
    rw [hcx, dotProduct_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hmin_ncl : IsMinOn (nclProgram φ c yk ρk ℓ u).obj
      (nclProgram φ c yk ρk ℓ u).feasibleSet (x, r) := by
    have hr_eq : r = -c x := by ext j; simp [r, c, x]
    rw [feasibleSet_nclProgram, hr_eq]
    exact (isMinOn_bcl_iff_ncl φ c yk ρk ℓ u).mp hmin_bcl
  exact ⟨φ, c, yk, ρk, ℓ, u, x, r, hfeas, hasLICQ_nclProgram φ yk ρk hlu r hc,
    hasMFCQ_nclProgram φ yk ρk hlu r hc, hmin_bcl, hmin_ncl⟩

end SubproblemFormulations

/-! ### 2. Automatic Gradient Scaling (Section 4.2) -/

section AutomaticScaling

/-- Automatic Ipopt/MadNCL gradient scaling factor
`max (10^-8) (min 1 (τ / gNorm))`, guarded to `1` when `gNorm ≤ 0`. -/
def scalingFactor (τ gNorm : ℝ) : ℝ :=
  if gNorm ≤ 0 then 1 else max ((10 : ℝ) ^ (-8 : ℤ)) (min 1 (τ / gNorm))

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».scalingFactor`. -/
lemma scalingFactor_def (τ gNorm : ℝ) :
    scalingFactor τ gNorm =
      if gNorm ≤ 0 then 1 else max ((10 : ℝ) ^ (-8 : ℤ)) (min 1 (τ / gNorm)) := rfl

/-- For strictly positive norm `0 < gNorm`, `scalingFactor` evaluates to the clamped ratio
`max (10^-8) (min 1 (τ / gNorm))`. -/
@[simp] theorem scalingFactor_eq_of_pos (τ : ℝ) {gNorm : ℝ} (hg : 0 < gNorm) :
    scalingFactor τ gNorm = max ((10 : ℝ) ^ (-8 : ℤ)) (min 1 (τ / gNorm)) := by
  rw [scalingFactor_def]; simp [not_le.mpr hg]

/-- At zero gradient norm, `scalingFactor` defaults to `1`. -/
@[simp] theorem scalingFactor_zero (τ : ℝ) : scalingFactor τ 0 = 1 := by
  rw [scalingFactor_def]; simp

/-- For any nonpositive `gNorm ≤ 0`, `scalingFactor` defaults to `1`. -/
theorem scalingFactor_eq_one_of_nonpos (τ : ℝ) {gNorm : ℝ} (hg : gNorm ≤ 0) :
    scalingFactor τ gNorm = 1 := by
  rw [scalingFactor_def]; simp [hg]

/-- `scalingFactor τ gNorm` always lies in `[10^-8, 1]`. -/
theorem scalingFactor_mem_Icc (τ gNorm : ℝ) :
    scalingFactor τ gNorm ∈ Set.Icc ((10 : ℝ) ^ (-8 : ℤ)) 1 := by
  rw [scalingFactor_def]
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `scalingFactor τ gNorm` is strictly positive for all `τ gNorm : ℝ`. -/
theorem scalingFactor_pos (τ gNorm : ℝ) : 0 < scalingFactor τ gNorm :=
  lt_of_lt_of_le (by norm_num) (scalingFactor_mem_Icc τ gNorm).1

/-- When `gNorm ≤ τ`, `scalingFactor τ gNorm` equals `1`. -/
theorem scalingFactor_eq_one_of_le {τ gNorm : ℝ} (hle : gNorm ≤ τ) :
    scalingFactor τ gNorm = 1 := by
  by_cases hg : gNorm ≤ 0
  · exact scalingFactor_eq_one_of_nonpos τ hg
  · have hg_pos : 0 < gNorm := lt_of_not_ge hg
    rw [scalingFactor_eq_of_pos τ hg_pos, min_eq_left ((one_le_div hg_pos).mpr hle),
      max_eq_right (by norm_num)]

/-- When `0 < gNorm` and `τ ≤ gNorm`, `scalingFactor τ gNorm` equals `max (10^-8) (τ / gNorm)`. -/
theorem scalingFactor_eq_max_of_le {τ gNorm : ℝ} (hg : 0 < gNorm) (hle : τ ≤ gNorm) :
    scalingFactor τ gNorm = max ((10 : ℝ) ^ (-8 : ℤ)) (τ / gNorm) := by
  rw [scalingFactor_eq_of_pos τ hg, min_eq_right ((div_le_one hg).mpr hle)]

/-- Automatic objective gradient scaling factor `σ_f = scalingFactor τ ‖g₀‖` using the
supremum (`ℓ_∞`) norm on `ι → ℝ`. -/
def objScalingFactor {ι : Type*} [Fintype ι] (τ : ℝ) (g₀ : ι → ℝ) : ℝ :=
  scalingFactor τ ‖g₀‖

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».objScalingFactor`. -/
lemma objScalingFactor_def {ι : Type*} [Fintype ι] (τ : ℝ) (g₀ : ι → ℝ) :
    objScalingFactor τ g₀ = scalingFactor τ ‖g₀‖ := rfl

/-- `objScalingFactor τ g₀` always belongs to `[10^-8, 1]`. -/
theorem objScalingFactor_mem_Icc {ι : Type*} [Fintype ι] (τ : ℝ) (g₀ : ι → ℝ) :
    objScalingFactor τ g₀ ∈ Set.Icc ((10 : ℝ) ^ (-8 : ℤ)) 1 :=
  scalingFactor_mem_Icc τ ‖g₀‖

/-- `objScalingFactor τ g₀` is strictly positive. -/
theorem objScalingFactor_pos {ι : Type*} [Fintype ι] (τ : ℝ) (g₀ : ι → ℝ) :
    0 < objScalingFactor τ g₀ :=
  scalingFactor_pos τ ‖g₀‖

@[simp] theorem objScalingFactor_zero {ι : Type*} [Fintype ι] (τ : ℝ) :
    objScalingFactor τ (0 : ι → ℝ) = 1 := by
  rw [objScalingFactor_def, norm_zero, scalingFactor_zero]

/-- Automatic constraint Jacobian scaling factor `(σ_c)_i = scalingFactor τ ‖g i‖` using the
supremum (`ℓ_∞`) norm on `ι → ℝ`. -/
def conScalingFactor {ι κ : Type*} [Fintype ι] (τ : ℝ) (g : κ → ι → ℝ) (i : κ) : ℝ :=
  scalingFactor τ ‖g i‖

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».conScalingFactor`. -/
lemma conScalingFactor_def {ι κ : Type*} [Fintype ι] (τ : ℝ) (g : κ → ι → ℝ) (i : κ) :
    conScalingFactor τ g i = scalingFactor τ ‖g i‖ := rfl

/-- `conScalingFactor τ g i` always belongs to `[10^-8, 1]`. -/
theorem conScalingFactor_mem_Icc {ι κ : Type*} [Fintype ι] (τ : ℝ) (g : κ → ι → ℝ) (i : κ) :
    conScalingFactor τ g i ∈ Set.Icc ((10 : ℝ) ^ (-8 : ℤ)) 1 :=
  scalingFactor_mem_Icc τ ‖g i‖

/-- `conScalingFactor τ g i` is strictly positive. -/
theorem conScalingFactor_pos {ι κ : Type*} [Fintype ι] (τ : ℝ) (g : κ → ι → ℝ) (i : κ) :
    0 < conScalingFactor τ g i :=
  scalingFactor_pos τ ‖g i‖

@[simp] theorem conScalingFactor_zero {ι κ : Type*} [Fintype ι] (τ : ℝ) (i : κ) :
    conScalingFactor τ (0 : κ → ι → ℝ) i = 1 := by
  rw [conScalingFactor_def, Pi.zero_apply, norm_zero, scalingFactor_zero]

section ScaledProgram
variable {E ιEq ιIneq : Type*} (P : Optimization.NonlinearProgram E ιEq ιIneq)
  (σf : ℝ) (σc : ιEq → ℝ)

/-- Objective- and equality-scaled nonlinear program: scales `P.obj` by `σf` and each `P.eqCon i`
by `σc i`, leaving `P.ineqCon` unchanged. -/
def scaledProgram : Optimization.NonlinearProgram E ιEq ιIneq where
  obj x := σf * P.obj x
  eqCon i x := σc i * P.eqCon i x
  ineqCon := P.ineqCon

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».scaledProgram`. -/
lemma scaledProgram_def :
    scaledProgram P σf σc = ⟨fun x ↦ σf * P.obj x, fun i x ↦ σc i * P.eqCon i x, P.ineqCon⟩ := rfl

@[simp, grind =] lemma scaledProgram_obj (x : E) :
    (scaledProgram P σf σc).obj x = σf * P.obj x := rfl
@[simp, grind =] lemma scaledProgram_eqCon (i : ιEq) (x : E) :
    (scaledProgram P σf σc).eqCon i x = σc i * P.eqCon i x := rfl
@[simp, grind =] lemma scaledProgram_ineqCon : (scaledProgram P σf σc).ineqCon = P.ineqCon := rfl

/-- `scaledProgram` has the exact same active inequality index set as `P` at every point. -/
@[simp] theorem activeSet_scaledProgram (x : E) :
    (scaledProgram P σf σc).activeSet x = P.activeSet x := by
  ext j; simp only [Optimization.NonlinearProgram.mem_activeSet_iff, scaledProgram_ineqCon]

end ScaledProgram

private lemma fderiv_const_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x :=
  congr_fun (fderiv_const_smul_field c (f := g)) x

/-- Feasibility is invariant under scaling `eqCon i` by nonzero factors `σc i ≠ 0`. -/
theorem isFeasible_scaledProgram_iff {E ιEq ιIneq : Type*}
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (σf : ℝ) {σc : ιEq → ℝ}
    (hσc : ∀ i, σc i ≠ 0) (x : E) :
    (scaledProgram P σf σc).IsFeasible x ↔ P.IsFeasible x := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, Optimization.NonlinearProgram.isFeasible_iff]
  simp [hσc]

/-- The feasible set of `scaledProgram` equals `P.feasibleSet` when `∀ i, σc i ≠ 0`. -/
@[simp] theorem feasibleSet_scaledProgram {E ιEq ιIneq : Type*}
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (σf : ℝ) {σc : ιEq → ℝ}
    (hσc : ∀ i, σc i ≠ 0) :
    (scaledProgram P σf σc).feasibleSet = P.feasibleSet := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_scaledProgram_iff P σf hσc]

/-- Global minimizers are invariant under positive objective scaling `0 < σf` and nonzero equality
constraint scaling `∀ i, σc i ≠ 0`. -/
theorem isMinOn_scaledProgram_iff {E ιEq ιIneq : Type*}
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {σf : ℝ} (hσf : 0 < σf)
    {σc : ιEq → ℝ} (hσc : ∀ i, σc i ≠ 0) (x : E) :
    IsMinOn (scaledProgram P σf σc).obj (scaledProgram P σf σc).feasibleSet x ↔
      IsMinOn P.obj P.feasibleSet x := by
  rw [feasibleSet_scaledProgram P σf hσc]
  exact ⟨fun h y hy ↦ (mul_le_mul_iff_right₀ hσf).mp (h hy),
    fun h y hy ↦ mul_le_mul_of_nonneg_left (h hy) hσf.le⟩

/-- Local minimizers are invariant under positive objective scaling `0 < σf` and nonzero equality
constraint scaling `∀ i, σc i ≠ 0`. -/
theorem isLocalMinOn_scaledProgram_iff {E ιEq ιIneq : Type*} [TopologicalSpace E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {σf : ℝ} (hσf : 0 < σf)
    {σc : ιEq → ℝ} (hσc : ∀ i, σc i ≠ 0) (x : E) :
    IsLocalMinOn (scaledProgram P σf σc).obj (scaledProgram P σf σc).feasibleSet x ↔
      IsLocalMinOn P.obj P.feasibleSet x := by
  rw [feasibleSet_scaledProgram P σf hσc, IsLocalMinOn, IsLocalMinOn, IsMinFilter, IsMinFilter]
  exact ⟨fun h ↦ h.mono fun y hy ↦ (mul_le_mul_iff_right₀ hσf).mp hy,
    fun h ↦ h.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy hσf.le⟩

/-- Exact KKT point correspondence under scaling with `0 < σf` and `∀ i, σc i ≠ 0`: `(x, μ', lam')`
is KKT for `scaledProgram P σf σc` if and only if `(x, fun i ↦ (σc i / σf) * μ' i,
fun j ↦ σf⁻¹ * lam' j)` is KKT for `P`. -/
theorem isKKTPoint_scaledProgram_iff {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {σf : ℝ} (hσf : 0 < σf)
    {σc : ιEq → ℝ} (hσc : ∀ i, σc i ≠ 0) (x : E) (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ) :
    (scaledProgram P σf σc).IsKKTPoint x μ' lam' ↔
      P.IsKKTPoint x (fun i ↦ (σc i / σf) * μ' i) (fun j ↦ σf⁻¹ * lam' j) := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff,
    Optimization.NonlinearProgram.isKKTPoint_iff, isFeasible_scaledProgram_iff P σf hσc]
  refine and_congr_right fun _ ↦ ?_
  have hnonneg : (∀ j, 0 ≤ lam' j) ↔ (∀ j, 0 ≤ σf⁻¹ * lam' j) :=
    forall_congr' fun j ↦ ⟨fun h ↦ mul_nonneg (inv_pos.mpr hσf).le h,
      fun h ↦ nonneg_of_mul_nonneg_right h (inv_pos.mpr hσf)⟩
  have hcompl : (∀ j, lam' j * (scaledProgram P σf σc).ineqCon j x = 0) ↔
      (∀ j, (σf⁻¹ * lam' j) * P.ineqCon j x = 0) :=
    forall_congr' fun j ↦ by
      rw [scaledProgram_ineqCon, mul_assoc, mul_eq_zero]; simp [inv_ne_zero hσf.ne']
  refine and_congr hnonneg (and_congr hcompl ?_)
  have hobj_fd : fderiv ℝ (scaledProgram P σf σc).obj x = σf • fderiv ℝ P.obj x :=
    fderiv_const_mul_eq P.obj σf x
  have heq_fd : ∀ i : ιEq,
      fderiv ℝ ((scaledProgram P σf σc).eqCon i) x = σc i • fderiv ℝ (P.eqCon i) x :=
    fun i ↦ fderiv_const_mul_eq (P.eqCon i) (σc i) x
  have hstat_eq :
      σf⁻¹ • (fderiv ℝ (scaledProgram P σf σc).obj x -
        (∑ i, μ' i • fderiv ℝ ((scaledProgram P σf σc).eqCon i) x) -
        (∑ j, lam' j • fderiv ℝ ((scaledProgram P σf σc).ineqCon j) x)) =
      fderiv ℝ P.obj x - (∑ i, ((σc i / σf) * μ' i) • fderiv ℝ (P.eqCon i) x) -
        (∑ j, (σf⁻¹ * lam' j) • fderiv ℝ (P.ineqCon j) x) := by
    rw [hobj_fd]
    simp_rw [heq_fd, scaledProgram_ineqCon, smul_sub, Finset.smul_sum, smul_smul]
    congr 1; congr 1
    · simp [hσf.ne']
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; field_simp [hσf.ne']
  have hiff : ∀ v : StrongDual ℝ E, v = 0 ↔ σf⁻¹ • v = 0 := fun v ↦
    ⟨fun h ↦ by simp [h], fun h ↦ (smul_eq_zero.mp h).resolve_left (inv_ne_zero hσf.ne')⟩
  rw [hiff, hstat_eq]

/-- MFCQ is invariant under `scaledProgram` whenever `∀ i, σc i ≠ 0`. -/
theorem hasMFCQ_scaledProgram_iff {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Optimization.NonlinearProgram E ιEq ιIneq) (σf : ℝ)
    {σc : ιEq → ℝ} (hσc : ∀ i, σc i ≠ 0) (x : E) :
    (scaledProgram P σf σc).HasMFCQ x ↔ P.HasMFCQ x := by
  rw [Optimization.NonlinearProgram.hasMFCQ_iff, Optimization.NonlinearProgram.hasMFCQ_iff]
  have heq_fd : (fun i : ιEq ↦ fderiv ℝ ((scaledProgram P σf σc).eqCon i) x) =
      (fun i : ιEq ↦ Units.mk0 (σc i) (hσc i)) • (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) := by
    ext i v
    change fderiv ℝ (fun y ↦ σc i * P.eqCon i y) x v =
      (Units.mk0 (σc i) (hσc i) • fderiv ℝ (P.eqCon i) x) v
    rw [fderiv_const_mul_eq (P.eqCon i) (σc i) x]; rfl
  refine and_congr ?_ (exists_congr fun d ↦ and_congr ?_ ?_)
  · rw [heq_fd, LinearIndependent.units_smul_iff]
  · refine forall_congr' fun i ↦ ?_
    change fderiv ℝ (fun y ↦ σc i * P.eqCon i y) x d = 0 ↔ fderiv ℝ (P.eqCon i) x d = 0
    rw [fderiv_const_mul_eq (P.eqCon i) (σc i) x, smul_apply, smul_eq_mul, mul_eq_zero]
    simp [hσc i]
  · simp [activeSet_scaledProgram]

/-- LICQ is invariant under `scaledProgram` whenever `∀ i, σc i ≠ 0`. -/
theorem hasLICQ_scaledProgram_iff {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Optimization.NonlinearProgram E ιEq ιIneq) (σf : ℝ)
    {σc : ιEq → ℝ} (hσc : ∀ i, σc i ≠ 0) (x : E) :
    (scaledProgram P σf σc).HasLICQ x ↔ P.HasLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff, Optimization.NonlinearProgram.hasLICQ_iff]
  simp only [scaledProgram_ineqCon]
  let w : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ℝˣ :=
    Sum.elim (fun i ↦ Units.mk0 (σc i) (hσc i)) (fun _ ↦ 1)
  have hfam : Sum.elim (fun i : ιEq ↦ fderiv ℝ ((scaledProgram P σf σc).eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x) =
      w • Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
        (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x) := by
    funext k
    rcases k with i | ⟨j, hj⟩
    · change fderiv ℝ (fun y ↦ σc i * P.eqCon i y) x =
        Units.mk0 (σc i) (hσc i) • fderiv ℝ (P.eqCon i) x
      rw [fderiv_const_mul_eq (P.eqCon i) (σc i) x]; rfl
    · simp [w]
  rw [hfam, LinearIndependent.units_smul_iff]

/-- Applying the automatic gradient scaling factors `objScalingFactor τ g₀` and
`conScalingFactor τ g` preserves KKT points with explicit multiplier rescaling. -/
theorem isKKTPoint_autoScaledProgram_iff {E ι ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (τ : ℝ) (g₀ : ι → ℝ) (g : ιEq → ι → ℝ)
    (x : E) (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ) :
    (scaledProgram P (objScalingFactor τ g₀) (conScalingFactor τ g)).IsKKTPoint x μ' lam' ↔
      P.IsKKTPoint x (fun i ↦ (conScalingFactor τ g i / objScalingFactor τ g₀) * μ' i)
        (fun j ↦ (objScalingFactor τ g₀)⁻¹ * lam' j) :=
  isKKTPoint_scaledProgram_iff P (objScalingFactor_pos τ g₀)
    (fun i ↦ (conScalingFactor_pos τ g i).ne') x μ' lam'

end AutomaticScaling

/-! ### 3. Universal Constraint Qualification Failure for MPCCs (Section 5.3) -/

section MPCCDegeneracy

section MPCCPrograms
variable {E ιComp ιEq ιIneq : Type*} (φ : E → ℝ) (G H : ιComp → E → ℝ)
  (eqCon : ιEq → E → ℝ) (ineqCon : ιIneq → E → ℝ)

/-- Equality-formulation MPCC nonlinear program over `E`: minimizes `φ` subject to complementarity
constraints `G k x * H k x = 0`, `G k x ≥ 0`, `H k x ≥ 0` (`k : ιComp`), together with extra
equalities `eqCon i x = 0` (`i : ιEq`) and inequalities `ineqCon j x ≥ 0` (`j : ιIneq`). -/
def mpccEqProgram :
    Optimization.NonlinearProgram E (ιComp ⊕ ιEq) ((ιComp ⊕ ιComp) ⊕ ιIneq) where
  obj := φ
  eqCon := Sum.elim (fun k x ↦ G k x * H k x) eqCon
  ineqCon := Sum.elim (Sum.elim G H) ineqCon

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».mpccEqProgram`. -/
lemma mpccEqProgram_def :
    mpccEqProgram φ G H eqCon ineqCon =
      ⟨φ, Sum.elim (fun k x ↦ G k x * H k x) eqCon, Sum.elim (Sum.elim G H) ineqCon⟩ := rfl

@[simp, grind =] lemma mpccEqProgram_obj : (mpccEqProgram φ G H eqCon ineqCon).obj = φ := rfl
@[simp, grind =] lemma mpccEqProgram_eqCon_inl (k : ιComp) (x : E) :
    (mpccEqProgram φ G H eqCon ineqCon).eqCon (Sum.inl k) x = G k x * H k x := rfl
@[simp, grind =] lemma mpccEqProgram_eqCon_inr (i : ιEq) :
    (mpccEqProgram φ G H eqCon ineqCon).eqCon (Sum.inr i) = eqCon i := rfl
@[simp, grind =] lemma mpccEqProgram_ineqCon_inl_inl (k : ιComp) :
    (mpccEqProgram φ G H eqCon ineqCon).ineqCon (Sum.inl (Sum.inl k)) = G k := rfl
@[simp, grind =] lemma mpccEqProgram_ineqCon_inl_inr (k : ιComp) :
    (mpccEqProgram φ G H eqCon ineqCon).ineqCon (Sum.inl (Sum.inr k)) = H k := rfl
@[simp, grind =] lemma mpccEqProgram_ineqCon_inr (j : ιIneq) :
    (mpccEqProgram φ G H eqCon ineqCon).ineqCon (Sum.inr j) = ineqCon j := rfl

/-- Feasibility characterization for `mpccEqProgram`. -/
theorem isFeasible_mpccEqProgram_iff (x : E) :
    (mpccEqProgram φ G H eqCon ineqCon).IsFeasible x ↔
      (∀ k, 0 ≤ G k x ∧ 0 ≤ H k x ∧ G k x * H k x = 0) ∧
      (∀ i, eqCon i x = 0) ∧ (∀ j, 0 ≤ ineqCon j x) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨fun k ↦ ⟨hineq (.inl (.inl k)), hineq (.inl (.inr k)),
      heq (.inl k)⟩, fun i ↦ heq (.inr i), fun j ↦ hineq (.inr j)⟩,
    fun ⟨hc, heq, hineq⟩ ↦ ⟨fun s ↦ ?_, fun s ↦ ?_⟩⟩
  · rcases s with k | i <;> [exact (hc k).2.2; exact heq i]
  · rcases s with (k | k) | j <;> [exact (hc k).1; exact (hc k).2.1; exact hineq j]

/-- Inequality-formulation MPCC nonlinear program over `E`: minimizes `φ` subject to
`-(G k x * H k x) ≥ 0`, `G k x ≥ 0`, `H k x ≥ 0` (`k : ιComp`), together with extra equalities
`eqCon i x = 0` (`i : ιEq`) and inequalities `ineqCon j x ≥ 0` (`j : ιIneq`). -/
def mpccIneqProgram :
    Optimization.NonlinearProgram E ιEq ((ιComp ⊕ (ιComp ⊕ ιComp)) ⊕ ιIneq) where
  obj := φ
  eqCon := eqCon
  ineqCon := Sum.elim (Sum.elim (fun k x ↦ -(G k x * H k x)) (Sum.elim G H)) ineqCon

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».mpccIneqProgram`. -/
lemma mpccIneqProgram_def :
    mpccIneqProgram φ G H eqCon ineqCon =
      ⟨φ, eqCon, Sum.elim (Sum.elim (fun k x ↦ -(G k x * H k x)) (Sum.elim G H)) ineqCon⟩ := rfl

@[simp, grind =] lemma mpccIneqProgram_obj : (mpccIneqProgram φ G H eqCon ineqCon).obj = φ := rfl
@[simp, grind =] lemma mpccIneqProgram_eqCon :
    (mpccIneqProgram φ G H eqCon ineqCon).eqCon = eqCon := rfl
@[simp, grind =] lemma mpccIneqProgram_ineqCon_inl_inl (k : ιComp) (x : E) :
    (mpccIneqProgram φ G H eqCon ineqCon).ineqCon (Sum.inl (Sum.inl k)) x =
      -(G k x * H k x) := rfl
@[simp, grind =] lemma mpccIneqProgram_ineqCon_inl_inr_inl (k : ιComp) :
    (mpccIneqProgram φ G H eqCon ineqCon).ineqCon (Sum.inl (Sum.inr (Sum.inl k))) = G k := rfl
@[simp, grind =] lemma mpccIneqProgram_ineqCon_inl_inr_inr (k : ιComp) :
    (mpccIneqProgram φ G H eqCon ineqCon).ineqCon (Sum.inl (Sum.inr (Sum.inr k))) = H k := rfl
@[simp, grind =] lemma mpccIneqProgram_ineqCon_inr (j : ιIneq) :
    (mpccIneqProgram φ G H eqCon ineqCon).ineqCon (Sum.inr j) = ineqCon j := rfl

/-- Feasibility characterization for `mpccIneqProgram`: coincides identically with
`mpccEqProgram` feasibility. -/
theorem isFeasible_mpccIneqProgram_iff (x : E) :
    (mpccIneqProgram φ G H eqCon ineqCon).IsFeasible x ↔
      (∀ k, 0 ≤ G k x ∧ 0 ≤ H k x ∧ G k x * H k x = 0) ∧
      (∀ i, eqCon i x = 0) ∧ (∀ j, 0 ≤ ineqCon j x) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun k ↦ ?_, heq, fun j ↦ hineq (.inr j)⟩
    have hG := hineq (.inl (.inr (.inl k)))
    have hH := hineq (.inl (.inr (.inr k)))
    have hneg := hineq (.inl (.inl k))
    change 0 ≤ -(G k x * H k x) at hneg
    exact ⟨hG, hH, le_antisymm (neg_nonneg.mp hneg) (mul_nonneg hG hH)⟩
  · rintro ⟨hc, heq, hineq⟩
    refine ⟨heq, fun s ↦ ?_⟩
    rcases s with (k | (k | k)) | j
    · change 0 ≤ -(G k x * H k x); rw [(hc k).2.2, neg_zero]
    · exact (hc k).1
    · exact (hc k).2.1
    · exact hineq j

/-- `mpccIneqProgram` and `mpccEqProgram` share the exact same feasible set. -/
@[simp] theorem feasibleSet_mpccIneqProgram_eq_mpccEqProgram :
    (mpccIneqProgram φ G H eqCon ineqCon).feasibleSet =
      (mpccEqProgram φ G H eqCon ineqCon).feasibleSet := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_mpccIneqProgram_iff,
    isFeasible_mpccEqProgram_iff]

end MPCCPrograms

private lemma not_linearIndependent_of_pair {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    {f : ι → M} (hlin : LinearIndependent ℝ f) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    {a₂ : ℝ} (hdep : f i₁ + a₂ • f i₂ = 0) : False := by
  classical
  let g : ι → ℝ := fun i ↦ if i = i₁ then 1 else if i = i₂ then a₂ else 0
  have hsum : ∑ i ∈ ({i₁, i₂} : Finset ι), g i • f i = 0 := by
    rw [Finset.sum_pair hne]; simp only [g, ↓reduceIte, one_smul, hne.symm]; exact hdep
  have hg1 := (linearIndependent_iff'.mp hlin) {i₁, i₂} g hsum i₁ (by simp)
  simp [g] at hg1

/-- Universal failure of MFCQ for `mpccEqProgram`: at every feasible point `x` where the
complementarity constraints are differentiable, MFCQ fails. -/
theorem not_hasMFCQ_mpccEqProgram {E ιComp ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty ιComp]
    {φ : E → ℝ} {G H : ιComp → E → ℝ} {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ} {x : E}
    (hx : (mpccEqProgram φ G H eqCon ineqCon).IsFeasible x)
    (hG : ∀ k, DifferentiableAt ℝ (G k) x) (hH : ∀ k, DifferentiableAt ℝ (H k) x) :
    ¬ (mpccEqProgram φ G H eqCon ineqCon).HasMFCQ x := by
  obtain ⟨k₀⟩ := ‹Nonempty ιComp›
  let P := mpccEqProgram φ G H eqCon ineqCon
  have hx' := ((isFeasible_mpccEqProgram_iff φ G H eqCon ineqCon x).mp hx).1 k₀
  have hfd : fderiv ℝ (P.eqCon (Sum.inl k₀)) x =
      G k₀ x • fderiv ℝ (H k₀) x + H k₀ x • fderiv ℝ (G k₀) x :=
    fderiv_fun_mul (hG k₀) (hH k₀)
  rw [P.hasMFCQ_iff x]
  rintro ⟨hEqIndep, d, hdEq, hdIneq⟩
  rcases mul_eq_zero.mp hx'.2.2 with hG0 | hH0
  · by_cases hH0 : H k₀ x = 0
    · exact hEqIndep.ne_zero (Sum.inl k₀)
        (by rw [hfd, hG0, hH0, zero_smul, zero_smul, add_zero])
    · have hd_eq := hdEq (Sum.inl k₀)
      rw [hfd, hG0, zero_smul, zero_add, smul_apply, smul_eq_mul, mul_eq_zero] at hd_eq
      have hpos : 0 < fderiv ℝ (G k₀) x d := hdIneq (Sum.inl (Sum.inl k₀))
        (by rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hG0)
      linarith [hd_eq.resolve_left hH0]
  · by_cases hG0 : G k₀ x = 0
    · exact hEqIndep.ne_zero (Sum.inl k₀)
        (by rw [hfd, hG0, hH0, zero_smul, zero_smul, add_zero])
    · have hd_eq := hdEq (Sum.inl k₀)
      rw [hfd, hH0, zero_smul, add_zero, smul_apply, smul_eq_mul, mul_eq_zero] at hd_eq
      have hpos : 0 < fderiv ℝ (H k₀) x d := hdIneq (Sum.inl (Sum.inr k₀))
        (by rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hH0)
      linarith [hd_eq.resolve_left hG0]

/-- Universal failure of LICQ for `mpccEqProgram`: at every feasible point `x` where the
complementarity constraints are differentiable, LICQ fails (without finiteness assumptions). -/
theorem not_hasLICQ_mpccEqProgram {E ιComp ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty ιComp]
    {φ : E → ℝ} {G H : ιComp → E → ℝ} {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ} {x : E}
    (hx : (mpccEqProgram φ G H eqCon ineqCon).IsFeasible x)
    (hG : ∀ k, DifferentiableAt ℝ (G k) x) (hH : ∀ k, DifferentiableAt ℝ (H k) x) :
    ¬ (mpccEqProgram φ G H eqCon ineqCon).HasLICQ x := by
  obtain ⟨k₀⟩ := ‹Nonempty ιComp›
  let P := mpccEqProgram φ G H eqCon ineqCon
  have hx' := ((isFeasible_mpccEqProgram_iff φ G H eqCon ineqCon x).mp hx).1 k₀
  have hfd : fderiv ℝ (P.eqCon (Sum.inl k₀)) x =
      G k₀ x • fderiv ℝ (H k₀) x + H k₀ x • fderiv ℝ (G k₀) x :=
    fderiv_fun_mul (hG k₀) (hH k₀)
  rw [P.hasLICQ_iff x]
  intro hlicq
  rcases mul_eq_zero.mp hx'.2.2 with hG0 | hH0
  · by_cases hH0 : H k₀ x = 0
    · have hzero :
          (Sum.elim (fun i : ιComp ⊕ ιEq ↦ fderiv ℝ (P.eqCon i) x)
            (fun j : {j // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x))
            (Sum.inl (Sum.inl k₀)) = 0 := by
        change fderiv ℝ (P.eqCon (Sum.inl k₀)) x = 0
        rw [hfd, hG0, hH0, zero_smul, zero_smul, add_zero]
      exact hlicq.ne_zero (Sum.inl (Sum.inl k₀)) hzero
    · have hdep : fderiv ℝ (P.eqCon (Sum.inl k₀)) x + (-H k₀ x) • fderiv ℝ (G k₀) x = 0 := by
        rw [hfd, hG0, zero_smul, zero_add, neg_smul, add_neg_cancel]
      exact not_linearIndependent_of_pair hlicq
        (i₁ := Sum.inl (Sum.inl k₀)) (i₂ := Sum.inr ⟨Sum.inl (Sum.inl k₀), hG0⟩) (by simp) hdep
  · by_cases hG0 : G k₀ x = 0
    · have hzero :
          (Sum.elim (fun i : ιComp ⊕ ιEq ↦ fderiv ℝ (P.eqCon i) x)
            (fun j : {j // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x))
            (Sum.inl (Sum.inl k₀)) = 0 := by
        change fderiv ℝ (P.eqCon (Sum.inl k₀)) x = 0
        rw [hfd, hG0, hH0, zero_smul, zero_smul, add_zero]
      exact hlicq.ne_zero (Sum.inl (Sum.inl k₀)) hzero
    · have hdep : fderiv ℝ (P.eqCon (Sum.inl k₀)) x + (-G k₀ x) • fderiv ℝ (H k₀) x = 0 := by
        rw [hfd, hH0, zero_smul, add_zero, neg_smul, add_neg_cancel]
      exact not_linearIndependent_of_pair hlicq
        (i₁ := Sum.inl (Sum.inl k₀)) (i₂ := Sum.inr ⟨Sum.inl (Sum.inr k₀), hH0⟩) (by simp) hdep

/-- Universal failure of MFCQ for `mpccIneqProgram`: at every feasible point `x` where the
complementarity constraints are differentiable, MFCQ fails. -/
theorem not_hasMFCQ_mpccIneqProgram {E ιComp ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty ιComp]
    {φ : E → ℝ} {G H : ιComp → E → ℝ} {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ} {x : E}
    (hx : (mpccIneqProgram φ G H eqCon ineqCon).IsFeasible x)
    (hG : ∀ k, DifferentiableAt ℝ (G k) x) (hH : ∀ k, DifferentiableAt ℝ (H k) x) :
    ¬ (mpccIneqProgram φ G H eqCon ineqCon).HasMFCQ x := by
  obtain ⟨k₀⟩ := ‹Nonempty ιComp›
  let P := mpccIneqProgram φ G H eqCon ineqCon
  have hx' := ((isFeasible_mpccIneqProgram_iff φ G H eqCon ineqCon x).mp hx).1 k₀
  have hact0 : Sum.inl (Sum.inl k₀) ∈ P.activeSet x := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff]; change -(G k₀ x * H k₀ x) = 0
    rw [hx'.2.2, neg_zero]
  have hfd : fderiv ℝ (P.ineqCon (Sum.inl (Sum.inl k₀))) x =
      -(G k₀ x • fderiv ℝ (H k₀) x + H k₀ x • fderiv ℝ (G k₀) x) := by
    change fderiv ℝ (fun y ↦ -(G k₀ y * H k₀ y)) x = _
    rw [fderiv_fun_neg, fderiv_fun_mul (hG k₀) (hH k₀)]
  rw [P.hasMFCQ_iff x]
  rintro ⟨-, d, -, hdIneq⟩
  have hpos0 := hdIneq (Sum.inl (Sum.inl k₀)) hact0
  rw [hfd] at hpos0
  rcases mul_eq_zero.mp hx'.2.2 with hG0 | hH0
  · by_cases hH0 : H k₀ x = 0
    · rw [hG0, hH0, zero_smul, zero_smul, add_zero, neg_zero, zero_apply] at hpos0
      exact lt_irrefl 0 hpos0
    · have hHpos : 0 < H k₀ x := lt_of_le_of_ne hx'.2.1 (Ne.symm hH0)
      have hposG : 0 < fderiv ℝ (G k₀) x d := hdIneq (Sum.inl (Sum.inr (Sum.inl k₀)))
        (by rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hG0)
      rw [hG0, zero_smul, zero_add] at hpos0
      simp only [neg_apply, smul_apply, smul_eq_mul] at hpos0
      nlinarith
  · by_cases hG0 : G k₀ x = 0
    · rw [hG0, hH0, zero_smul, zero_smul, add_zero, neg_zero, zero_apply] at hpos0
      exact lt_irrefl 0 hpos0
    · have hGpos : 0 < G k₀ x := lt_of_le_of_ne hx'.1 (Ne.symm hG0)
      have hposH : 0 < fderiv ℝ (H k₀) x d := hdIneq (Sum.inl (Sum.inr (Sum.inr k₀)))
        (by rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hH0)
      rw [hH0, zero_smul, add_zero] at hpos0
      simp only [neg_apply, smul_apply, smul_eq_mul] at hpos0
      nlinarith

/-- Universal failure of LICQ for `mpccIneqProgram`: at every feasible point `x` where the
complementarity constraints are differentiable, LICQ fails (without finiteness assumptions). -/
theorem not_hasLICQ_mpccIneqProgram {E ιComp ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty ιComp]
    {φ : E → ℝ} {G H : ιComp → E → ℝ} {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ} {x : E}
    (hx : (mpccIneqProgram φ G H eqCon ineqCon).IsFeasible x)
    (hG : ∀ k, DifferentiableAt ℝ (G k) x) (hH : ∀ k, DifferentiableAt ℝ (H k) x) :
    ¬ (mpccIneqProgram φ G H eqCon ineqCon).HasLICQ x := by
  obtain ⟨k₀⟩ := ‹Nonempty ιComp›
  let P := mpccIneqProgram φ G H eqCon ineqCon
  have hx' := ((isFeasible_mpccIneqProgram_iff φ G H eqCon ineqCon x).mp hx).1 k₀
  have hact0 : P.ineqCon (Sum.inl (Sum.inl k₀)) x = 0 := by
    change -(G k₀ x * H k₀ x) = 0; rw [hx'.2.2, neg_zero]
  have hfd : fderiv ℝ (P.ineqCon (Sum.inl (Sum.inl k₀))) x =
      -(G k₀ x • fderiv ℝ (H k₀) x + H k₀ x • fderiv ℝ (G k₀) x) := by
    change fderiv ℝ (fun y ↦ -(G k₀ y * H k₀ y)) x = _
    rw [fderiv_fun_neg, fderiv_fun_mul (hG k₀) (hH k₀)]
  rw [P.hasLICQ_iff x]
  intro hlicq
  rcases mul_eq_zero.mp hx'.2.2 with hG0 | hH0
  · by_cases hH0 : H k₀ x = 0
    · have hzero :
          (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
            (fun j : {j // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x))
            (Sum.inr ⟨Sum.inl (Sum.inl k₀), hact0⟩) = 0 := by
        change fderiv ℝ (P.ineqCon (Sum.inl (Sum.inl k₀))) x = 0
        rw [hfd, hG0, hH0, zero_smul, zero_smul, add_zero, neg_zero]
      exact hlicq.ne_zero (Sum.inr ⟨Sum.inl (Sum.inl k₀), hact0⟩) hzero
    · have hdep : fderiv ℝ (P.ineqCon (Sum.inl (Sum.inl k₀))) x +
          H k₀ x • fderiv ℝ (G k₀) x = 0 := by
        rw [hfd, hG0, zero_smul, zero_add, neg_add_cancel]
      exact not_linearIndependent_of_pair hlicq
        (i₁ := Sum.inr ⟨Sum.inl (Sum.inl k₀), hact0⟩)
        (i₂ := Sum.inr ⟨Sum.inl (Sum.inr (Sum.inl k₀)), hG0⟩) (fun h ↦ by cases h) hdep
  · by_cases hG0 : G k₀ x = 0
    · have hzero :
          (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
            (fun j : {j // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x))
            (Sum.inr ⟨Sum.inl (Sum.inl k₀), hact0⟩) = 0 := by
        change fderiv ℝ (P.ineqCon (Sum.inl (Sum.inl k₀))) x = 0
        rw [hfd, hG0, hH0, zero_smul, zero_smul, add_zero, neg_zero]
      exact hlicq.ne_zero (Sum.inr ⟨Sum.inl (Sum.inl k₀), hact0⟩) hzero
    · have hdep : fderiv ℝ (P.ineqCon (Sum.inl (Sum.inl k₀))) x +
          G k₀ x • fderiv ℝ (H k₀) x = 0 := by
        rw [hfd, hH0, zero_smul, add_zero, neg_add_cancel]
      exact not_linearIndependent_of_pair hlicq
        (i₁ := Sum.inr ⟨Sum.inl (Sum.inl k₀), hact0⟩)
        (i₂ := Sum.inr ⟨Sum.inl (Sum.inr (Sum.inr k₀)), hH0⟩) (fun h ↦ by cases h) hdep

/-- Non-degenerate `EuclideanSpace ℝ (Fin 2)` MPCC witness:
$\min \{ y_0 + 2 y_1 \mid 0 \le y_0 \perp y_1 \ge 0,\; y_0 + y_1 \ge 1 \}$
attains its global minimum at the strictly complementary point $x^* = (1, 0)$ (where
$G_0(x^*) = 1 > 0$ and $H_0(x^*) = 0$), admits distinct feasible points, and violates both MFCQ
and LICQ in both the equality and inequality MPCC encodings. -/
theorem exists_mpcc_witness_fin2 :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G H : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (eqCon : Empty → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ineqCon : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      let Peq := mpccEqProgram φ G H eqCon ineqCon
      let Pineq := mpccIneqProgram φ G H eqCon ineqCon
      Peq.IsFeasible x ∧ Pineq.IsFeasible x ∧ 0 < G 0 x ∧
      (∃ y, Peq.IsFeasible y ∧ y ≠ x) ∧
      IsMinOn Peq.obj Peq.feasibleSet x ∧ IsMinOn Pineq.obj Pineq.feasibleSet x ∧
      ¬ Peq.HasMFCQ x ∧ ¬ Peq.HasLICQ x ∧
      ¬ Pineq.HasMFCQ x ∧ ¬ Pineq.HasLICQ x := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 + 2 * y 1
  let G : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0
  let H : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 1
  let eqCon : Empty → EuclideanSpace ℝ (Fin 2) → ℝ := isEmptyElim
  let ineqCon : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 + y 1 - 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let yAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hy0 : yAlt 0 = 0 := rfl
  have hy1 : yAlt 1 = 1 := rfl
  have hfeasEq_x : (mpccEqProgram φ G H eqCon ineqCon).IsFeasible x := by
    rw [isFeasible_mpccEqProgram_iff]
    refine ⟨fun _ ↦ ⟨by simp [G, hx0], by simp [H, hx1], by simp [G, H, hx0, hx1]⟩,
      isEmptyElim, fun _ ↦ by simp [ineqCon, hx0, hx1]⟩
  have hfeasIneq_x : (mpccIneqProgram φ G H eqCon ineqCon).IsFeasible x := by
    rw [isFeasible_mpccIneqProgram_iff]
    exact (isFeasible_mpccEqProgram_iff φ G H eqCon ineqCon x).mp hfeasEq_x
  have hfeasEq_y : (mpccEqProgram φ G H eqCon ineqCon).IsFeasible yAlt := by
    rw [isFeasible_mpccEqProgram_iff]
    refine ⟨fun _ ↦ ⟨by simp [G, hy0], by simp [H, hy1], by simp [G, H, hy0, hy1]⟩,
      isEmptyElim, fun _ ↦ by simp [ineqCon, hy0, hy1]⟩
  have hy_ne : yAlt ≠ x := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [hy0, hx0] at h0
  have hminEq : IsMinOn (mpccEqProgram φ G H eqCon ineqCon).obj
      (mpccEqProgram φ G H eqCon ineqCon).feasibleSet x := by
    intro y hy
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_mpccEqProgram_iff] at hy
    have hG_nn : 0 ≤ y 0 := (hy.1 0).1
    have hH_nn : 0 ≤ y 1 := (hy.1 0).2.1
    have hsum_ge : 0 ≤ y 0 + y 1 - 1 := hy.2.2 0
    change x 0 + 2 * x 1 ≤ y 0 + 2 * y 1
    rw [hx0, hx1]; linarith
  have hminIneq : IsMinOn (mpccIneqProgram φ G H eqCon ineqCon).obj
      (mpccIneqProgram φ G H eqCon ineqCon).feasibleSet x := by
    rwa [feasibleSet_mpccIneqProgram_eq_mpccEqProgram]
  have hG_diff : ∀ k : Fin 1, DifferentiableAt ℝ (G k) x := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hH_diff : ∀ k : Fin 1, DifferentiableAt ℝ (H k) x := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  exact ⟨φ, G, H, eqCon, ineqCon, x, hfeasEq_x, hfeasIneq_x, by norm_num [G, hx0],
    ⟨yAlt, hfeasEq_y, hy_ne⟩, hminEq, hminIneq,
    not_hasMFCQ_mpccEqProgram hfeasEq_x hG_diff hH_diff,
    not_hasLICQ_mpccEqProgram hfeasEq_x hG_diff hH_diff,
    not_hasMFCQ_mpccIneqProgram hfeasIneq_x hG_diff hH_diff,
    not_hasLICQ_mpccIneqProgram hfeasIneq_x hG_diff hH_diff⟩

end MPCCDegeneracy

end Papers.arxiv_2510_05885
