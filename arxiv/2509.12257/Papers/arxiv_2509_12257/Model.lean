module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.KermackMcKendrick

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Behavioral-Feedback SIR Model: State Spaces, Dynamics, and Reproduction Number

Foundational state-space, ODE dynamics, effective reproduction number, and feedback gain
formalization for Sections 2.1 and 2.2 of Martina Alutto, Leonardo Cianfanelli, Giacomo Como,
Fabio Fagnani, and Francesca Parise, *Behavioral-feedback SIR epidemic model: analysis and
control* (`arXiv:2509.12257v1`).

## Main declarations

* **State spaces**: `simplexΔ` (`simplexΔ_def`, `mem_simplexΔ_iff`, `mem_simplexΔ_coord_iff`,
  `isCompact_simplexΔ`) built directly from `ODE.massSimplex (Fin 3) 1`, planar reduced state
  sets `stateSetS` and `stateSetSPos` (`isCompact_stateSetS`), and canonical maps/equivalence
  `stateToSimplex`, `simplexToState`, `stateEquivSimplex`.
* **BF-SIR dynamics**: 3D vector field `bfSirField3D` on `EuclideanSpace ℝ (Fin 3)` (recovering
  `ODE.sirVectorField` when `b` is constant and `a = 0`, with `bfSirField3D_eq_reproNum`), reduced
  2D vector field `bfSirField`, and global forward solution predicates `IsBFSIRSol3D` and
  `IsBFSIRSol` with coordinatewise differential characterizations and exact 3D–2D trajectory
  correspondence `isBFSIRSol3D_stateToSimplex_iff`.
* **Reproduction number & feedback gain**: `reproNum`, `continuousOn_reproNum`,
  `bfSirField_eq_reproNum`, partial derivatives `reproNum_hasDerivWithinAt_fst`,
  `reproNum_hasDerivAt_fst`, `reproNum_hasDerivAt_snd`, strict/weak monotonicity
  `reproNum_strictMonoOn_fst`, `reproNum_antitoneOn_snd`, `reproNum_strictAntiOn_snd`, and
  feedback control gain `rho`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Sections 2.1 and 2.2 (`\eqref{eq:bf-sir-model}`–`\eqref{eq:bf-sir-model-r}`, `\eqref{R}`,
  `\eqref{partialR_x}`, `\eqref{partialR_y}`, `\eqref{rho}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

private lemma hasDerivWithinAt_prod_iff' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {d : E × F} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f d s t ↔
      HasDerivWithinAt (fun u ↦ (f u).1) d.1 s t ∧
        HasDerivWithinAt (fun u ↦ (f u).2) d.2 s t :=
  ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h,
      (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

private lemma hasDerivWithinAt_euclideanFin3_iff {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f d s t ↔
      HasDerivWithinAt (fun u ↦ f u 0) (d 0) s t ∧
        HasDerivWithinAt (fun u ↦ f u 1) (d 1) s t ∧
        HasDerivWithinAt (fun u ↦ f u 2) (d 2) s t := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hpi := hasDerivWithinAt_pi.mp (e.hasFDerivAt.comp_hasDerivWithinAt t h)
    exact ⟨hpi 0, hpi 1, hpi 2⟩
  · rintro ⟨h0, h1, h2⟩
    have hpi : HasDerivWithinAt (fun u ↦ (f u).ofLp) d.ofLp s t := by
      rw [hasDerivWithinAt_pi]
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact e.symm.hasFDerivAt.comp_hasDerivWithinAt t hpi

/-! ### 1. State Spaces and Simplex Equivalence -/

section StateSpaces

/-- The 3-compartment probability simplex `Δ = ODE.massSimplex (Fin 3) 1` in
`EuclideanSpace ℝ (Fin 3)`. -/
abbrev simplexΔ : Set (EuclideanSpace ℝ (Fin 3)) := ODE.massSimplex (Fin 3) 1

/-- Defining equality for `simplexΔ`. -/
theorem simplexΔ_def : simplexΔ = ODE.massSimplex (Fin 3) 1 := rfl

/-- Coordinatewise sum-and-nonnegativity membership characterization for `simplexΔ`. -/
@[simp, grind =]
theorem mem_simplexΔ_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ simplexΔ ↔ (∀ i : Fin 3, 0 ≤ q i) ∧ ∑ i : Fin 3, q i = 1 := Iff.rfl

/-- Explicit three-coordinate membership characterization for `simplexΔ`. -/
theorem mem_simplexΔ_coord_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ simplexΔ ↔ 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ q 0 + q 1 + q 2 = 1 := by
  rw [mem_simplexΔ_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one,
    Fin.sum_univ_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_assoc]

/-- The probability simplex `simplexΔ` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_simplexΔ : IsCompact simplexΔ := ODE.isCompact_massSimplex (Fin 3) 1

/-- The reduced epidemic state triangle `S = {(x, y) ∈ ℝ² | 0 ≤ x, 0 ≤ y, x + y ≤ 1}`. -/
def stateSetS : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Defining equality for `stateSetS`. -/
theorem stateSetS_def : stateSetS = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := rfl

/-- Membership characterization for `stateSetS`. -/
@[simp, grind =]
theorem mem_stateSetS_iff {p : ℝ × ℝ} :
    p ∈ stateSetS ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := Iff.rfl

/-- The positive reduced epidemic state set `S₊ = {(x, y) ∈ ℝ² | 0 < x, 0 < y, x + y ≤ 1}`. -/
def stateSetSPos : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1}

/-- Defining equality for `stateSetSPos`. -/
theorem stateSetSPos_def : stateSetSPos = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1} := rfl

/-- Membership characterization for `stateSetSPos`. -/
@[simp, grind =]
theorem mem_stateSetSPos_iff {p : ℝ × ℝ} :
    p ∈ stateSetSPos ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1 := Iff.rfl

/-- Every point of `stateSetSPos` lies in `stateSetS`. -/
theorem stateSetSPos_subset_stateSetS : stateSetSPos ⊆ stateSetS :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2⟩

/-- Coordinate bounds `p.1 ∈ [0, 1]` and `p.2 ∈ [0, 1]` for `p ∈ stateSetS`. -/
theorem mem_Icc_of_mem_stateSetS {p : ℝ × ℝ} (hp : p ∈ stateSetS) :
    p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 :=
  ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩

/-- For `(x, y) ∈ stateSetSPos`, both `x < 1` and `y < 1`. -/
theorem fst_lt_one_of_mem_stateSetSPos {p : ℝ × ℝ} (hp : p ∈ stateSetSPos) :
    p.1 < 1 ∧ p.2 < 1 :=
  ⟨by linarith [hp.2.1, hp.2.2], by linarith [hp.1, hp.2.2]⟩

/-- The reduced state set `stateSetS` is compact in `ℝ × ℝ`. -/
theorem isCompact_stateSetS : IsCompact stateSetS := by
  have hsub : stateSetS ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hp ↦ mem_Icc_of_mem_stateSetS hp
  have hclosed : IsClosed stateSetS := by
    have heq : stateSetS = (Prod.fst ⁻¹' Ici (0 : ℝ)) ∩ (Prod.snd ⁻¹' Ici (0 : ℝ)) ∩
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic (1 : ℝ)) := by
      ext p; simp [mem_stateSetS_iff, and_assoc]
    rw [heq]
    exact ((isClosed_Ici.preimage continuous_fst).inter
      (isClosed_Ici.preimage continuous_snd)).inter
      (isClosed_Iic.preimage (continuous_fst.add continuous_snd))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Canonical embedding `s(x, y) = (x, y, 1 - x - y)` from `ℝ × ℝ` into
`EuclideanSpace ℝ (Fin 3)`. -/
def stateToSimplex (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2, 1 - p.1 - p.2]

/-- Defining equality for `stateToSimplex`. -/
theorem stateToSimplex_def :
    stateToSimplex = fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2, 1 - p.1 - p.2] := rfl

/-- Susceptible coordinate of `stateToSimplex p`. -/
@[simp, grind =]
theorem stateToSimplex_apply_zero (p : ℝ × ℝ) : stateToSimplex p 0 = p.1 := rfl

/-- Infected coordinate of `stateToSimplex p`. -/
@[simp, grind =]
theorem stateToSimplex_apply_one (p : ℝ × ℝ) : stateToSimplex p 1 = p.2 := rfl

/-- Recovered coordinate of `stateToSimplex p`. -/
@[simp, grind =]
theorem stateToSimplex_apply_two (p : ℝ × ℝ) : stateToSimplex p 2 = 1 - p.1 - p.2 := rfl

/-- Canonical projection `(x, y, z) ↦ (x, y)` from `EuclideanSpace ℝ (Fin 3)` to `ℝ × ℝ`. -/
def simplexToState (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (q 0, q 1)

/-- Defining equality for `simplexToState`. -/
theorem simplexToState_def :
    simplexToState = fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 0, q 1) := rfl

/-- Evaluation of `simplexToState`. -/
@[simp, grind =]
theorem simplexToState_apply (q : EuclideanSpace ℝ (Fin 3)) : simplexToState q = (q 0, q 1) := rfl

/-- `stateToSimplex p ∈ simplexΔ` if and only if `p ∈ stateSetS`. -/
@[grind =]
theorem stateToSimplex_mem_simplexΔ_iff {p : ℝ × ℝ} :
    stateToSimplex p ∈ simplexΔ ↔ p ∈ stateSetS := by
  rw [mem_simplexΔ_coord_iff, mem_stateSetS_iff, stateToSimplex_apply_zero,
    stateToSimplex_apply_one, stateToSimplex_apply_two]
  refine ⟨fun ⟨hx, hy, hz, _⟩ ↦ ⟨hx, hy, by linarith⟩,
    fun ⟨hx, hy, hxy⟩ ↦ ⟨hx, hy, by linarith, by ring⟩⟩

/-- For `q ∈ simplexΔ`, `simplexToState q ∈ stateSetS`. -/
theorem simplexToState_mem_stateSetS {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ simplexΔ) :
    simplexToState q ∈ stateSetS := by
  have hc := mem_simplexΔ_coord_iff.mp hq
  rw [mem_stateSetS_iff, simplexToState_apply]
  exact ⟨hc.1, hc.2.1, by linarith [hc.2.2.1, hc.2.2.2]⟩

/-- Canonical bijection between `stateSetS` and `simplexΔ`. -/
def stateEquivSimplex : stateSetS ≃ simplexΔ where
  toFun p := ⟨stateToSimplex p.1, stateToSimplex_mem_simplexΔ_iff.mpr p.2⟩
  invFun q := ⟨simplexToState q.1, simplexToState_mem_stateSetS q.2⟩
  left_inv p := by ext <;> simp
  right_inv q := by
    ext i
    have hq := mem_simplexΔ_coord_iff.mp q.2
    fin_cases i
    · rfl
    · rfl
    · change stateToSimplex (simplexToState q.1) 2 = q.1 2
      simp only [stateToSimplex_apply_two, simplexToState_apply]
      linarith [hq.2.2.2]

/-- Evaluation of `stateEquivSimplex` in coordinates. -/
@[simp]
theorem stateEquivSimplex_apply (p : stateSetS) :
    (stateEquivSimplex p : EuclideanSpace ℝ (Fin 3)) = stateToSimplex p.1 := rfl

/-- Evaluation of `stateEquivSimplex.symm` in coordinates. -/
@[simp]
theorem stateEquivSimplex_symm_apply (q : simplexΔ) :
    (stateEquivSimplex.symm q : ℝ × ℝ) = simplexToState q.1 := rfl

end StateSpaces

/-! ### 2. The Behavioral-Feedback SIR ODE -/

section BFSIRSystem

/-- The 3D BF-SIR vector field on `EuclideanSpace ℝ (Fin 3)` acting on `(x, y, z)` by
`(-b x / (1 + a y) * x * y, b x / (1 + a y) * x * y - γ y, γ y)`. -/
def bfSirField3D (b : ℝ → ℝ) (a γ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-b (q 0) / (1 + a * q 1) * q 0 * q 1,
      b (q 0) / (1 + a * q 1) * q 0 * q 1 - γ * q 1,
      γ * q 1]

/-- Defining equality for `bfSirField3D`. -/
theorem bfSirField3D_def (b : ℝ → ℝ) (a γ : ℝ) :
    bfSirField3D b a γ = fun q : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2
        ![-b (q 0) / (1 + a * q 1) * q 0 * q 1,
          b (q 0) / (1 + a * q 1) * q 0 * q 1 - γ * q 1,
          γ * q 1] := rfl

/-- Susceptible coordinate of `bfSirField3D b a γ q`. -/
@[simp, grind =]
theorem bfSirField3D_apply_zero (b : ℝ → ℝ) (a γ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    bfSirField3D b a γ q 0 = -b (q 0) / (1 + a * q 1) * q 0 * q 1 := rfl

/-- Infected coordinate of `bfSirField3D b a γ q`. -/
@[simp, grind =]
theorem bfSirField3D_apply_one (b : ℝ → ℝ) (a γ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    bfSirField3D b a γ q 1 = b (q 0) / (1 + a * q 1) * q 0 * q 1 - γ * q 1 := rfl

/-- Recovered coordinate of `bfSirField3D b a γ q`. -/
@[simp, grind =]
theorem bfSirField3D_apply_two (b : ℝ → ℝ) (a γ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    bfSirField3D b a γ q 2 = γ * q 1 := rfl

/-- For constant transmission rate `b ≡ β` and zero feedback `a = 0`, `bfSirField3D` coincides
with the standard Kermack–McKendrick vector field `ODE.sirVectorField β γ`. -/
theorem bfSirField3D_const_zero_eq_sirVectorField (β γ : ℝ) :
    bfSirField3D (fun _ ↦ β) 0 γ = ODE.sirVectorField β γ := by
  ext q i
  fin_cases i <;>
    simp [bfSirField3D_apply_zero, bfSirField3D_apply_one, bfSirField3D_apply_two,
      ODE.sirVectorField_apply_zero, ODE.sirVectorField_apply_one, ODE.sirVectorField_apply_two]

/-- The reduced 2D BF-SIR vector field `(x, y) ↦ (-b x / (1 + a y) * x * y, ... - γ * y)`. -/
def bfSirField (b : ℝ → ℝ) (a γ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p ↦ (-b p.1 / (1 + a * p.2) * p.1 * p.2,
    b p.1 / (1 + a * p.2) * p.1 * p.2 - γ * p.2)

/-- Defining equality for `bfSirField`. -/
theorem bfSirField_def (b : ℝ → ℝ) (a γ : ℝ) :
    bfSirField b a γ = fun p : ℝ × ℝ ↦
      (-b p.1 / (1 + a * p.2) * p.1 * p.2,
        b p.1 / (1 + a * p.2) * p.1 * p.2 - γ * p.2) := rfl

/-- Componentwise evaluation of `bfSirField`. -/
@[simp, grind =]
theorem bfSirField_apply (b : ℝ → ℝ) (a γ x y : ℝ) :
    bfSirField b a γ (x, y) =
      (-b x / (1 + a * y) * x * y, b x / (1 + a * y) * x * y - γ * y) := rfl

/-- Global forward solution predicate for the 3D BF-SIR system on `simplexΔ`. -/
def IsBFSIRSol3D (b : ℝ → ℝ) (a γ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 3))
    (sol : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ODE.IsGlobalForwardODESol (bfSirField3D b a γ) simplexΔ p₀ sol

/-- Defining equality for `IsBFSIRSol3D`. -/
theorem isBFSIRSol3D_def (b : ℝ → ℝ) (a γ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 3))
    (sol : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsBFSIRSol3D b a γ p₀ sol =
      ODE.IsGlobalForwardODESol (bfSirField3D b a γ) simplexΔ p₀ sol := rfl

/-- Componentwise differential characterization of `IsBFSIRSol3D`. -/
theorem isBFSIRSol3D_iff {b : ℝ → ℝ} {a γ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)}
    {sol : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsBFSIRSol3D b a γ p₀ sol ↔
      sol 0 = p₀ ∧ (∀ t ∈ Ici 0, sol t ∈ simplexΔ) ∧
        ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun s ↦ sol s 0)
            (-b (sol t 0) / (1 + a * sol t 1) * sol t 0 * sol t 1) (Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ sol s 1)
            (b (sol t 0) / (1 + a * sol t 1) * sol t 0 * sol t 1 - γ * sol t 1) (Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ sol s 2) (γ * sol t 1) (Ici 0) t := by
  rw [isBFSIRSol3D_def, ODE.isGlobalForwardODESol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_euclideanFin3_iff]
  rfl

/-- Global forward solution predicate for the reduced 2D BF-SIR system on `stateSetS`. -/
def IsBFSIRSol (b : ℝ → ℝ) (a γ : ℝ) (p₀ : ℝ × ℝ) (sol : ℝ → ℝ × ℝ) : Prop :=
  ODE.IsGlobalForwardODESol (bfSirField b a γ) stateSetS p₀ sol

/-- Defining equality for `IsBFSIRSol`. -/
theorem isBFSIRSol_def (b : ℝ → ℝ) (a γ : ℝ) (p₀ : ℝ × ℝ) (sol : ℝ → ℝ × ℝ) :
    IsBFSIRSol b a γ p₀ sol =
      ODE.IsGlobalForwardODESol (bfSirField b a γ) stateSetS p₀ sol :=
  rfl

/-- Componentwise differential characterization of `IsBFSIRSol`. -/
theorem isBFSIRSol_iff {b : ℝ → ℝ} {a γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} :
    IsBFSIRSol b a γ p₀ sol ↔
      sol 0 = p₀ ∧ (∀ t ∈ Ici 0, sol t ∈ stateSetS) ∧
        ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun s ↦ (sol s).1)
            (-b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2) (Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ (sol s).2)
            (b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2 - γ * (sol t).2)
            (Ici 0) t := by
  rw [isBFSIRSol_def, ODE.isGlobalForwardODESol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_prod_iff']
  rfl

/-- Exact equivalence between 3D simplex solutions and reduced 2D BF-SIR solutions. -/
theorem isBFSIRSol3D_stateToSimplex_iff {b : ℝ → ℝ} {a γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} :
    IsBFSIRSol3D b a γ (stateToSimplex p₀) (fun t ↦ stateToSimplex (sol t)) ↔
      IsBFSIRSol b a γ p₀ sol := by
  rw [isBFSIRSol3D_iff, isBFSIRSol_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, hmem, hderiv⟩
    refine ⟨?_, fun t ht ↦ stateToSimplex_mem_simplexΔ_iff.mp (hmem t ht),
      fun t ht ↦ ⟨(hderiv t ht).1, (hderiv t ht).2.1⟩⟩
    ext
    · exact congrFun (congrArg WithLp.ofLp h0) 0
    · exact congrFun (congrArg WithLp.ofLp h0) 1
  · rintro ⟨h0, hmem, hderiv⟩
    refine ⟨congrArg stateToSimplex h0,
      fun t ht ↦ stateToSimplex_mem_simplexΔ_iff.mpr (hmem t ht),
      fun t ht ↦ ?_⟩
    obtain ⟨hx, hy⟩ := hderiv t ht
    refine ⟨hx, hy, ?_⟩
    have hz : HasDerivWithinAt (fun s ↦ 1 - (sol s).1 - (sol s).2)
        (0 - (-b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2) -
          (b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2 - γ * (sol t).2))
        (Ici 0) t :=
      ((hasDerivWithinAt_const t (Ici 0) 1).sub hx).sub hy
    refine hz.congr_deriv ?_
    simp only [stateToSimplex_apply_one]
    ring

/-- Projecting a 3D simplex BF-SIR solution via `simplexToState` yields a 2D BF-SIR solution. -/
theorem isBFSIRSol_simplexToState_of_isBFSIRSol3D {b : ℝ → ℝ} {a γ : ℝ}
    {q₀ : EuclideanSpace ℝ (Fin 3)} {sol : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsBFSIRSol3D b a γ q₀ sol) :
    IsBFSIRSol b a γ (simplexToState q₀) (fun t ↦ simplexToState (sol t)) := by
  rw [isBFSIRSol3D_iff] at hsol
  rw [isBFSIRSol_iff]
  exact ⟨congrArg simplexToState hsol.1,
    fun t ht ↦ simplexToState_mem_stateSetS (hsol.2.1 t ht),
    fun t ht ↦ ⟨(hsol.2.2 t ht).1, (hsol.2.2 t ht).2.1⟩⟩

end BFSIRSystem

/-! ### 3. Effective Reproduction Number and Feedback Control Gain -/

section ReproductionAndGain

/-- The behavioral-feedback effective reproduction number
`R(x, y) = x * b(x) / (γ * (1 + a * y))`. -/
def reproNum (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * b p.1 / (γ * (1 + a * p.2))

/-- Defining equality for `reproNum`. -/
theorem reproNum_def (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) :
    reproNum b a γ p = p.1 * b p.1 / (γ * (1 + a * p.2)) := rfl

/-- Componentwise evaluation of `reproNum`. -/
@[simp, grind =]
theorem reproNum_apply (b : ℝ → ℝ) (a γ x y : ℝ) :
    reproNum b a γ (x, y) = x * b x / (γ * (1 + a * y)) := rfl

/-- `reproNum` vanishes when the susceptible fraction `x` is zero. -/
theorem reproNum_zero_fst (b : ℝ → ℝ) (a γ y : ℝ) : reproNum b a γ (0, y) = 0 := by
  simp [reproNum]

/-- `reproNum b a γ p` is nonnegative on `stateSetS` when `0 ≤ a`, `0 < γ`, and `b > 0`. -/
theorem reproNum_nonneg {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p : ℝ × ℝ} (hp : p ∈ stateSetS) :
    0 ≤ reproNum b a γ p := by
  have hm := mem_Icc_of_mem_stateSetS hp
  have hden : 0 < γ * (1 + a * p.2) := mul_pos hγ (by linarith [mul_nonneg ha hm.2.1])
  exact div_nonneg (mul_nonneg hm.1.1 (hb_pos _ hm.1).le) hden.le

/-- `reproNum b a γ p` is strictly positive on `stateSetSPos` when `0 ≤ a`, `0 < γ`, and `b > 0`. -/
theorem reproNum_pos {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p : ℝ × ℝ} (hp : p ∈ stateSetSPos) :
    0 < reproNum b a γ p := by
  have hm := mem_Icc_of_mem_stateSetS (stateSetSPos_subset_stateSetS hp)
  have hden : 0 < γ * (1 + a * p.2) := mul_pos hγ (by linarith [mul_nonneg ha hm.2.1])
  exact div_pos (mul_pos hp.1 (hb_pos _ hm.1)) hden

/-- Continuity of `reproNum b a γ` on `stateSetS`. -/
theorem continuousOn_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) : ContinuousOn (reproNum b a γ) stateSetS := by
  have hb_comp : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) stateSetS :=
    hb_cont.comp continuous_fst.continuousOn fun _ hp ↦ (mem_Icc_of_mem_stateSetS hp).1
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ γ * (1 + a * p.2)) stateSetS :=
    continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul continuous_snd.continuousOn))
  exact (continuous_fst.continuousOn.mul hb_comp).div hden
    fun _ hp ↦ (mul_pos hγ (by linarith [mul_nonneg ha hp.2.1])).ne'

/-- First coordinate of `bfSirField` expressed in terms of `reproNum`. -/
theorem bfSirField_fst_eq_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hy : 0 ≤ p.2) :
    (bfSirField b a γ p).1 = -reproNum b a γ p * γ * p.2 := by
  have h1 : 1 + a * p.2 ≠ 0 := by linarith [mul_nonneg ha hy]
  simp only [bfSirField, reproNum]; field_simp [hγ.ne', h1]

/-- Second coordinate of `bfSirField` expressed in terms of `reproNum`. -/
theorem bfSirField_snd_eq_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hy : 0 ≤ p.2) :
    (bfSirField b a γ p).2 = (reproNum b a γ p - 1) * γ * p.2 := by
  have h1 : 1 + a * p.2 ≠ 0 := by linarith [mul_nonneg ha hy]
  simp only [bfSirField, reproNum]; field_simp [hγ.ne', h1]

/-- Full vector-field identity expressing `bfSirField` in terms of `reproNum`. -/
theorem bfSirField_eq_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hy : 0 ≤ p.2) :
    bfSirField b a γ p = (-reproNum b a γ p * γ * p.2, (reproNum b a γ p - 1) * γ * p.2) :=
  Prod.ext (bfSirField_fst_eq_reproNum ha hγ hy) (bfSirField_snd_eq_reproNum ha hγ hy)

/-- Full 3D vector-field identity expressing `bfSirField3D` in terms of `reproNum`
(`\eqref{eq:bf-sir-model-r}`). -/
theorem bfSirField3D_eq_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    {q : EuclideanSpace ℝ (Fin 3)} (hy : 0 ≤ q 1) :
    bfSirField3D b a γ q =
      WithLp.toLp 2
        ![-reproNum b a γ (q 0, q 1) * γ * q 1,
          (reproNum b a γ (q 0, q 1) - 1) * γ * q 1,
          γ * q 1] := by
  have h1 : 1 + a * q 1 ≠ 0 := by linarith [mul_nonneg ha hy]
  ext i
  fin_cases i
  · change -b (q 0) / (1 + a * q 1) * q 0 * q 1 = -reproNum b a γ (q 0, q 1) * γ * q 1
    simp only [reproNum_apply]
    field_simp [hγ.ne', h1]
  · change b (q 0) / (1 + a * q 1) * q 0 * q 1 - γ * q 1 =
      (reproNum b a γ (q 0, q 1) - 1) * γ * q 1
    simp only [reproNum_apply]
    field_simp [hγ.ne', h1]
  · rfl

/-- Partial derivative of `reproNum` with respect to `x` on `Icc 0 1` and its strict positivity. -/
theorem reproNum_hasDerivWithinAt_fst {b : ℝ → ℝ} {a γ x y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hx : x ∈ Icc 0 1) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun s ↦ reproNum b a γ (s, y))
        ((b x + x * derivWithin b (Icc 0 1) x) / (γ * (1 + a * y))) (Icc 0 1) x ∧
      0 < (b x + x * derivWithin b (Icc 0 1) x) / (γ * (1 + a * y)) := by
  have hb_x : HasDerivWithinAt b (derivWithin b (Icc 0 1) x) (Icc 0 1) x :=
    (hb_diff x hx).hasDerivWithinAt
  have hquot := ((hasDerivAt_id' x).hasDerivWithinAt.fun_mul hb_x).div_const (γ * (1 + a * y))
  have hderiv : HasDerivWithinAt (fun s ↦ reproNum b a γ (s, y))
      ((b x + x * derivWithin b (Icc 0 1) x) / (γ * (1 + a * y))) (Icc 0 1) x := by
    simpa only [reproNum_apply, one_mul] using hquot
  have hnum_pos : 0 < b x + x * derivWithin b (Icc 0 1) x := by
    linarith [hb_pos x hx, mul_nonneg hx.1 (hb_mono.derivWithin_nonneg (x := x))]
  exact ⟨hderiv, div_pos hnum_pos (mul_pos hγ (by linarith [mul_nonneg ha hy]))⟩

/-- Interior partial derivative of `reproNum` with respect to `x` on `Ioo 0 1` and its strict
positivity. -/
theorem reproNum_hasDerivAt_fst {b : ℝ → ℝ} {a γ x y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hx : x ∈ Ioo 0 1) (hy : 0 ≤ y) :
    HasDerivAt (fun s ↦ reproNum b a γ (s, y))
        ((b x + x * deriv b x) / (γ * (1 + a * y))) x ∧
      0 < (b x + x * deriv b x) / (γ * (1 + a * y)) := by
  have h := reproNum_hasDerivWithinAt_fst ha hγ hb_pos hb_mono hb_diff (Ioo_subset_Icc_self hx) hy
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  rw [derivWithin_of_mem_nhds hnhds] at h
  exact ⟨h.1.hasDerivAt hnhds, h.2⟩

/-- Partial derivative of `reproNum` with respect to `y` and its nonpositivity. -/
theorem reproNum_hasDerivAt_snd {b : ℝ → ℝ} {a γ x y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hx : x ∈ Icc 0 1) (hy : 0 ≤ y) :
    HasDerivAt (fun t ↦ reproNum b a γ (x, t)) (-a * x * b x / (γ * (1 + a * y) ^ 2)) y ∧
      -a * x * b x / (γ * (1 + a * y) ^ 2) ≤ 0 := by
  have hden_pos : 0 < γ * (1 + a * y) := mul_pos hγ (by linarith [mul_nonneg ha hy])
  have hden : HasDerivAt (fun t ↦ γ * (1 + a * t)) (γ * a) y :=
    (((hasDerivAt_id' y).const_mul a).const_add 1 |>.const_mul γ).congr_deriv (by ring)
  have hderiv : HasDerivAt (fun t ↦ reproNum b a γ (x, t))
      (-a * x * b x / (γ * (1 + a * y) ^ 2)) y := by
    refine ((hasDerivAt_const y (x * b x)).div hden hden_pos.ne').congr_deriv ?_
    have h1 : 1 + a * y ≠ 0 := by linarith [mul_nonneg ha hy]
    field_simp [hγ.ne', h1]; ring
  have hle : -a * x * b x / (γ * (1 + a * y) ^ 2) ≤ 0 := by
    rw [neg_mul, neg_mul, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg ha hx.1) (hb_pos x hx).le)
      (mul_nonneg hγ.le (sq_nonneg _))
  exact ⟨hderiv, hle⟩

/-- For fixed `y ≥ 0`, `x ↦ reproNum b a γ (x, y)` is strictly increasing on `[0, 1]`. -/
theorem reproNum_strictMonoOn_fst {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1)) (hy : 0 ≤ y) :
    StrictMonoOn (fun x ↦ reproNum b a γ (x, y)) (Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hden : 0 < γ * (1 + a * y) := mul_pos hγ (by linarith [mul_nonneg ha hy])
  have hnum : x₁ * b x₁ < x₂ * b x₂ :=
    (mul_lt_mul_of_pos_right hlt (hb_pos x₁ hx₁)).trans_le
      (mul_le_mul_of_nonneg_left (hb_mono hx₁ hx₂ hlt.le) hx₂.1)
  exact div_lt_div_of_pos_right hnum hden

/-- For fixed `x ∈ [0, 1]`, `y ↦ reproNum b a γ (x, y)` is antitone on `[0, ∞)`. -/
theorem reproNum_antitoneOn_snd {b : ℝ → ℝ} {a γ x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hx : x ∈ Icc 0 1) :
    AntitoneOn (fun y ↦ reproNum b a γ (x, y)) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hle
  have hnum_nn : 0 ≤ x * b x := mul_nonneg hx.1 (hb_pos x hx).le
  have hden₁ : 0 < γ * (1 + a * y₁) := mul_pos hγ (by linarith [mul_nonneg ha hy₁])
  exact div_le_div_of_nonneg_left hnum_nn hden₁
    (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hle ha]) hγ.le)

/-- For `a > 0` and fixed `x ∈ (0, 1]`, `y ↦ reproNum b a γ (x, y)` is strictly decreasing on
`[0, ∞)`. -/
theorem reproNum_strictAntiOn_snd {b : ℝ → ℝ} {a γ x : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hx_pos : 0 < x) (hx_le : x ≤ 1) :
    StrictAntiOn (fun y ↦ reproNum b a γ (x, y)) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hnum_pos : 0 < x * b x := mul_pos hx_pos (hb_pos x ⟨hx_pos.le, hx_le⟩)
  have hden₁ : 0 < γ * (1 + a * y₁) := mul_pos hγ (by linarith [mul_nonneg ha.le hy₁])
  exact div_lt_div_of_pos_left hnum_pos hden₁
    (mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hlt ha]) hγ)

/-- The feedback control gain `ρ(x, y) = 1 - 1 / R(x, y)`. -/
def rho (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) : ℝ := 1 - 1 / reproNum b a γ p

/-- Defining equality for `rho`. -/
theorem rho_def (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) :
    rho b a γ p = 1 - 1 / reproNum b a γ p := rfl

/-- Componentwise evaluation of `rho`. -/
@[simp, grind =]
theorem rho_apply (b : ℝ → ℝ) (a γ x y : ℝ) :
    rho b a γ (x, y) = 1 - 1 / reproNum b a γ (x, y) := rfl

/-- Explicit rational formula `ρ(x, y) = 1 - γ (1 + a y) / (x b(x))`. -/
theorem rho_eq (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) :
    rho b a γ p = 1 - γ * (1 + a * p.2) / (p.1 * b p.1) := by
  simp only [rho, reproNum, one_div, inv_div]

/-- When `reproNum b a γ p > 0`, `0 ≤ rho b a γ p ↔ 1 ≤ reproNum b a γ p`. -/
theorem rho_nonneg_iff {b : ℝ → ℝ} {a γ : ℝ} {p : ℝ × ℝ} (hR : 0 < reproNum b a γ p) :
    0 ≤ rho b a γ p ↔ 1 ≤ reproNum b a γ p := by
  simp only [rho, sub_nonneg, one_div]
  exact inv_le_one_iff₀.trans (or_iff_right (not_le.mpr hR))

/-- When `reproNum b a γ p > 0`, `0 < rho b a γ p ↔ 1 < reproNum b a γ p`. -/
theorem rho_pos_iff {b : ℝ → ℝ} {a γ : ℝ} {p : ℝ × ℝ} (hR : 0 < reproNum b a γ p) :
    0 < rho b a γ p ↔ 1 < reproNum b a γ p := by
  simp only [rho, sub_pos, one_div]
  exact inv_lt_one_iff₀.trans (or_iff_right (not_le.mpr hR))

/-- When `reproNum b a γ p > 0`, `rho b a γ p < 1`. -/
theorem rho_lt_one {b : ℝ → ℝ} {a γ : ℝ} {p : ℝ × ℝ} (hR : 0 < reproNum b a γ p) :
    rho b a γ p < 1 := by
  simp only [rho, sub_lt_self_iff, one_div, inv_pos]; exact hR

/-- On `stateSetSPos` with `1 ≤ reproNum b a γ p`, `rho b a γ p ∈ [0, 1)`. -/
theorem rho_mem_Ico {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p : ℝ × ℝ} (hp : p ∈ stateSetSPos)
    (hR : 1 ≤ reproNum b a γ p) : rho b a γ p ∈ Ico 0 1 :=
  have hR_pos := reproNum_pos ha hγ hb_pos hp
  ⟨(rho_nonneg_iff hR_pos).mpr hR, rho_lt_one hR_pos⟩

end ReproductionAndGain

end Papers.arxiv_2509_12257
