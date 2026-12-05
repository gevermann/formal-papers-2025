module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Shen, Simon Levin, Denis D.
   Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
   timescale separation", arXiv:2505.01149 (v1), https://arxiv.org/abs/2505.01149v1, DOI:
   https://doi.org/10.1007/s00285-026-02363-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01149.Defs
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonspatial GBA Subsystem: Forward Invariance, Unique Steady State, and Stability

This module formalizes the complete mathematical analysis of the forest-free GBA (`F = 0`)
mean-field ODE subsystem `\eqref{eqn:GB}` from `arXiv:2505.01149v1` (Section 3.1 and
Appendix A `\label{secA1}`) under standard Lean axioms:

1. **Proposition 1 (Forward invariance and global well-posedness on `gbaTriangle`)**:
   - `gbaIn3Field_inward`: the 3-compartment `(G, B, A)` embedding `gbaIn3Field` is inward-pointing
     on the boundary of `ODE.nonnegOrthant (Fin 3)`.
   - `gbaTriangle_mem_of_localODESol`, `isPositivelyInvariant_gbaTriangle`: every forward ODE
     trajectory of `gbaField2` starting in `gbaTriangle` remains in `gbaTriangle` for all
     `t ≥ 0`, proved via `ODE.mem_massSimplex_of_inward_conservative`.
   - `gba_existsUnique_sol_on_Icc`: global existence and uniqueness on `[0, T]` inside
     `gbaTriangle` for any `T ≥ 0` via `ODE.existsUnique_simplex_sol_on_Icc`.
2. **Proposition 2 (Existence, uniqueness, comparative statics, and zero-`g₀` limit)**:
   - `gbaField2_eq_zero_iff`, `hasDerivAt_gbaEquilibriumCurveF`,
     `strictAntiOn_gbaEquilibriumCurveF`: exact algebraic characterization and strict monotonicity
     of `\mathcal{F}(G)` on `(0, min (q / βG) 1]`.
   - `existsUnique_gbaSteadyState`, `gbaSteadyState_mem_Ioo_and_ratio`,
     `existsUnique_gbaSteadyState_sigmoid`: existence and uniqueness of the steady state
     `(\overline{G}, \overline{B}) \in \mathrm{gbaTriangle}` for general continuous nondecreasing
     flammability `\Phi_G` and for `sigmoidFlammability`.
   - `gbaSteadyState_G_le_of_le` and parameter-wise corollaries: monotonicity of `\overline{G}` in
     `\gamma`, `q`, `-\beta_G`, and `-\Phi_G` (Appendix A).
   - `tendsto_gbaSteadyState_const_flammability`: small-flammability asymptotic limit
     `\overline{G}(\varepsilon) \to q/\beta_G`,
     `\overline{B}(\varepsilon) \to \gamma(1-q/\beta_G)/(q+\gamma)`,
     `\overline{A}(\varepsilon) \to q(1-q/\beta_G)/(q+\gamma)` as `\varepsilon \to 0^+` when
     `q < \beta_G` (Eq. `\eqref{eqn:GBA}`).
3. **Theorem 1 (Local asymptotic stability in the `F = 0` subspace)**:
   - `gbaJacobian`, `hasFDerivAt_gbaField2`: explicit `2 × 2` Jacobian and Fréchet derivative.
   - `gbaJacobian_trace_neg`, `gbaJacobian_det_eq`, `gbaJacobian_det_pos`,
     `isHurwitzStable_gbaJacobian`: Routh–Hurwitz criteria (`trace < 0` and `0 < det`).
   - `isLocallyAsymptoticallyStable_gbaSteadyState`,
     `exists_ball_localExpDecay_gbaSteadyState`,
     `isLocallyAsymptoticallyStable_gbaSteadyState_sigmoid`: local asymptotic stability and
     local exponential attraction in `(G, B)` coordinates.

## Source correspondence

* `arxiv_plain_version.tex` (`arXiv:2505.01149v1`):
  - Section 3.1 (Proposition 1) & Appendix A (`\label{secA1}`, lines 659-668):
    `gbaIn3Field_inward`, `gbaTriangle_mem_of_localODESol`, `isPositivelyInvariant_gbaTriangle`,
    `gba_existsUnique_sol_on_Icc`.
  - Section 3.1 (`\label{prop_2}`, lines 385-394) & Appendix A (lines 669-690):
    `gbaField2_eq_zero_iff`, `hasDerivAt_gbaEquilibriumCurveF`, `strictAntiOn_gbaEquilibriumCurveF`,
    `existsUnique_gbaSteadyState`, `gbaSteadyState_mem_Ioo_and_ratio`,
    `existsUnique_gbaSteadyState_sigmoid`, `gbaSteadyState_G_le_of_le`.
  - Section 3.1.1 (Theorem 1, lines 398-414):
    `gbaJacobian`, `hasFDerivAt_gbaField2`, `gbaJacobian_trace_neg`, `gbaJacobian_det_eq`,
    `gbaJacobian_det_pos`, `isHurwitzStable_gbaJacobian`,
    `isLocallyAsymptoticallyStable_gbaSteadyState`, `exists_ball_localExpDecay_gbaSteadyState`.
  - Section 3.1.2 (Eq. `\eqref{eqn:GBA}`, lines 456-461):
    `tendsto_gbaSteadyState_const_flammability`.

## Formalization Notes

* Section 3.1 (Proposition 1, line 382) states that trajectories remain in `gbaTriangle` "for all
  times `t ∈ ℝ`"; backward-in-time trajectories leave `gbaTriangle` in finite time, whereas
  Appendix A (lines 659-668) proves forward invariance for `t ≥ 0`. Here we formalize forward
  invariance (`t ≥ 0`) and global well-posedness on `[0, T]`.
* Section 3.1.1 (Theorem 1 proof, line 410) writes `(γ + q)^2` instead of `γ + q` in the
  denominator of `\mathcal{F}'(\overline{G})` inside `\det \mathbf{J}_{F=0} > 0`;
  `gbaJacobian_det_eq` states and proves the exact identity
  `\det \mathbf{J} = (γ + q) \overline{G} (\Phi_G'(\overline{G}) - \mathcal{F}'(\overline{G}))`.
-/

public section

namespace Papers.arxiv_2505_01149

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### 1. Proposition 1: Forward Invariance and Well-Posedness on `gbaTriangle` -/

/-- Canonical embedding of `(G, B) : Fin 2 → ℝ` into the mass-`1` hyperplane
`A = 1 - G - B` of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def gbaToSimplex (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, 1 - x 0 - x 1]

/-- Canonical projection from `EuclideanSpace ℝ (Fin 3)` onto `(G, B) : Fin 2 → ℝ`. -/
def simplexToGba (y : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  ![y 0, y 1]

@[simp] theorem gbaToSimplex_zero (x : Fin 2 → ℝ) : gbaToSimplex x 0 = x 0 := by
  simp [gbaToSimplex]
@[simp] theorem gbaToSimplex_one (x : Fin 2 → ℝ) : gbaToSimplex x 1 = x 1 := by
  simp [gbaToSimplex]
@[simp] theorem gbaToSimplex_two (x : Fin 2 → ℝ) : gbaToSimplex x 2 = 1 - x 0 - x 1 := by
  simp [gbaToSimplex]

@[simp] theorem simplexToGba_zero (y : EuclideanSpace ℝ (Fin 3)) : simplexToGba y 0 = y 0 := by
  simp [simplexToGba]
@[simp] theorem simplexToGba_one (y : EuclideanSpace ℝ (Fin 3)) : simplexToGba y 1 = y 1 := by
  simp [simplexToGba]

@[simp] theorem simplexToGba_gbaToSimplex (x : Fin 2 → ℝ) :
    simplexToGba (gbaToSimplex x) = x := by
  ext i; fin_cases i <;> simp

theorem gbaToSimplex_simplexToGba {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y 0 + y 1 + y 2 = 1) : gbaToSimplex (simplexToGba y) = y := by
  ext i; fin_cases i <;> simp [gbaToSimplex, simplexToGba]; linarith

theorem gbaToSimplex_mem_massSimplex_iff {x : Fin 2 → ℝ} :
    gbaToSimplex x ∈ ODE.massSimplex (Fin 3) 1 ↔ x ∈ gbaTriangle := by
  rw [ODE.mem_massSimplex_iff, mem_gbaTriangle_iff, Fin.sum_univ_three]
  simp only [gbaToSimplex_zero, gbaToSimplex_one, gbaToSimplex_two, Fin.forall_fin_succ,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, _⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h01⟩; exact ⟨⟨h0, h1, by linarith⟩, by ring⟩

theorem simplexToGba_mem_gbaTriangle {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ ODE.massSimplex (Fin 3) 1) : simplexToGba y ∈ gbaTriangle := by
  rw [← gbaToSimplex_mem_massSimplex_iff, gbaToSimplex_simplexToGba]
  · exact hy
  · simpa [Fin.sum_univ_three] using hy.2

/-- Inward-pointing boundary condition for `gbaIn3Field` on `ODE.nonnegOrthant (Fin 3)`
(Appendix A, Eqs. `L661-667`). -/
theorem gbaIn3Field_inward {γ q βG : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {ΦG : ℝ → ℝ} (hΦG : ∀ g, 0 ≤ ΦG g)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ODE.nonnegOrthant (Fin 3))
    (i : Fin 3) (hyi : y i = 0) :
    0 ≤ gbaIn3Field γ q βG ΦG y i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, gbaIn3Field_zero] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, sub_zero, sub_zero]
    exact mul_nonneg hγ (hy 2)
  · simp only [Fin.mk_one, Fin.isValue, gbaIn3Field_one] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, add_zero, sub_zero]
    exact mul_nonneg (hΦG (y 0)) (hy 0)
  · simp only [Fin.reduceFinMk, Fin.isValue, gbaIn3Field_two] at hyi ⊢
    rw [hyi, mul_zero, sub_zero]
    exact mul_nonneg hq (hy 1)

/-- Inward-pointing boundary condition for `gbaIn3Field` restricted to `ODE.boxCube (Fin 3) 0 1`,
requiring `0 ≤ ΦG g` only on `Icc 0 1`. -/
theorem gbaIn3Field_inward_boxCube {γ q βG : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {ΦG : ℝ → ℝ} (hΦG : ∀ g ∈ Icc 0 1, 0 ≤ ΦG g)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ODE.boxCube (Fin 3) 0 1)
    (i : Fin 3) (hyi : y i = 0) :
    0 ≤ gbaIn3Field γ q βG ΦG y i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, gbaIn3Field_zero] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, sub_zero, sub_zero]
    exact mul_nonneg hγ (hy 2).1
  · simp only [Fin.mk_one, Fin.isValue, gbaIn3Field_one] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, add_zero, sub_zero]
    exact mul_nonneg (hΦG (y 0) (hy 0)) (hy 0).1
  · simp only [Fin.reduceFinMk, Fin.isValue, gbaIn3Field_two] at hyi ⊢
    rw [hyi, mul_zero, sub_zero]
    exact mul_nonneg hq (hy 1).1

private lemma hasDerivWithinAt_gbaToSimplex {γ q βG : ℝ} {ΦG : ℝ → ℝ}
    {x : ℝ → Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (gbaField2 γ q βG ΦG (x t)) s t) :
    HasDerivWithinAt (fun r ↦ gbaToSimplex (x r))
      (gbaIn3Field γ q βG ΦG (gbaToSimplex (x t))) s t := by
  have h0 : HasDerivWithinAt (fun r ↦ x r 0) (gbaField2 γ q βG ΦG (x t) 0) s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have h1 : HasDerivWithinAt (fun r ↦ x r 1) (gbaField2 γ q βG ΦG (x t) 1) s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have h2 : HasDerivWithinAt (fun r ↦ 1 - x r 0 - x r 1)
      (q * x t 1 - γ * (1 - x t 0 - x t 1)) s t := by
    refine ((((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt).sub h0).sub h1).congr_deriv ?_
    simp only [gbaField2_zero, gbaField2_one]; ring
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivWithinAt (fun r ↦ ![x r 0, x r 1, 1 - x r 0 - x r 1])
      ![gbaField2 γ q βG ΦG (x t) 0, gbaField2 γ q βG ΦG (x t) 1,
        q * x t 1 - γ * (1 - x t 0 - x t 1)] s t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have heq : gbaIn3Field γ q βG ΦG (gbaToSimplex (x t)) =
      e ![gbaField2 γ q βG ΦG (x t) 0, gbaField2 γ q βG ΦG (x t) 1,
        q * x t 1 - γ * (1 - x t 0 - x t 1)] := by
    ext i; fin_cases i <;> simp [e, gbaIn3Field_zero, gbaIn3Field_one, gbaIn3Field_two,
      gbaField2_zero, gbaField2_one]
  rw [heq]
  exact e.hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma lipschitzOnWith_gbaIn3Field_boxCube {γ q βG R : ℝ} (hR : 0 ≤ R)
    {ΦG : ℝ → ℝ} {KΦ : ℝ≥0} (hΦ_lip : LipschitzOnWith KΦ ΦG (Icc (-R) R)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (gbaIn3Field γ q βG ΦG) (ODE.boxCube (Fin 3) (-R) R) := by
  let MΦ : ℝ := |ΦG 0| + (KΦ : ℝ) * R
  have hΦ_bound : ∀ g ∈ Icc (-R) R, |ΦG g| ≤ MΦ := fun g hg ↦ by
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
    have hd := hΦ_lip.dist_le_mul g hg 0 h0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have habs : |g| ≤ R := abs_le.mpr hg
    have htri : |ΦG g| ≤ |ΦG 0| + |ΦG g - ΦG 0| := by
      have hsub := abs_sub_le (ΦG g) (ΦG 0) 0
      rw [sub_zero, sub_zero, add_comm] at hsub
      exact hsub
    calc |ΦG g| ≤ |ΦG 0| + |ΦG g - ΦG 0| := htri
      _ ≤ |ΦG 0| + (KΦ : ℝ) * |g| := by linarith
      _ ≤ MΦ := by dsimp [MΦ]; gcongr
  let C : ℝ := |γ| + |q| + 2 * |βG| * R + MΦ + (KΦ : ℝ) * R
  have hC : 0 ≤ C := by dsimp [C, MΦ]; positivity
  let L : ℝ≥0 := ⟨3 * C, by positivity⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hcoord (i : Fin 3) : |y i - z i| ≤ ‖y - z‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
  have hprod (a₁ a₂ b₁ b₂ : ℝ) (ha : |a₁| ≤ R) (hb : |b₂| ≤ R) :
      |a₁ * b₁ - a₂ * b₂| ≤ R * |b₁ - b₂| + R * |a₁ - a₂| := by
    calc |a₁ * b₁ - a₂ * b₂|
      _ = |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂| := by ring_nf
      _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
      _ ≤ R * |b₁ - b₂| + |a₁ - a₂| * R := by gcongr
      _ = R * |b₁ - b₂| + R * |a₁ - a₂| := by ring
  have hΦ_prod : |ΦG (y 0) * y 0 - ΦG (z 0) * z 0| ≤ (MΦ + (KΦ : ℝ) * R) * ‖y - z‖ := by
    have hd : |ΦG (y 0) - ΦG (z 0)| ≤ (KΦ : ℝ) * |y 0 - z 0| := by
      simpa [Real.dist_eq] using hΦ_lip.dist_le_mul (y 0) (hy 0) (z 0) (hz 0)
    calc |ΦG (y 0) * y 0 - ΦG (z 0) * z 0|
      _ = |ΦG (y 0) * (y 0 - z 0) + (ΦG (y 0) - ΦG (z 0)) * z 0| := by ring_nf
      _ ≤ |ΦG (y 0)| * |y 0 - z 0| + |ΦG (y 0) - ΦG (z 0)| * |z 0| := by
          simpa [abs_mul] using abs_add_le (ΦG (y 0) * (y 0 - z 0)) ((ΦG (y 0) - ΦG (z 0)) * z 0)
      _ ≤ MΦ * ‖y - z‖ + ((KΦ : ℝ) * ‖y - z‖) * R := by
          gcongr
          · exact hΦ_bound (y 0) (hy 0)
          · exact hcoord 0
          · exact hd.trans (mul_le_mul_of_nonneg_left (hcoord 0) KΦ.2)
          · exact abs_le.mpr (hz 0)
      _ = (MΦ + (KΦ : ℝ) * R) * ‖y - z‖ := by ring
  have hβ_prod : |βG * y 1 * y 0 - βG * z 1 * z 0| ≤ 2 * |βG| * R * ‖y - z‖ := by
    calc |βG * y 1 * y 0 - βG * z 1 * z 0|
      _ = |βG| * |y 1 * y 0 - z 1 * z 0| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ |βG| * (R * |y 0 - z 0| + R * |y 1 - z 1|) :=
          mul_le_mul_of_nonneg_left
            (hprod (y 1) (z 1) (y 0) (z 0) (abs_le.mpr (hy 1)) (abs_le.mpr (hz 0))) (abs_nonneg _)
      _ ≤ |βG| * (R * ‖y - z‖ + R * ‖y - z‖) := by gcongr <;> exact hcoord _
      _ = 2 * |βG| * R * ‖y - z‖ := by ring
  have hc0 : |gbaIn3Field γ q βG ΦG y 0 - gbaIn3Field γ q βG ΦG z 0| ≤ C * ‖y - z‖ := by
    rw [gbaIn3Field_zero, gbaIn3Field_zero]
    have hsplit : γ * y 2 - ΦG (y 0) * y 0 - βG * y 1 * y 0 -
        (γ * z 2 - ΦG (z 0) * z 0 - βG * z 1 * z 0) =
        γ * (y 2 - z 2) - (ΦG (y 0) * y 0 - ΦG (z 0) * z 0) -
          (βG * y 1 * y 0 - βG * z 1 * z 0) := by ring
    rw [hsplit]
    calc |γ * (y 2 - z 2) - (ΦG (y 0) * y 0 - ΦG (z 0) * z 0) -
            (βG * y 1 * y 0 - βG * z 1 * z 0)|
      _ ≤ |γ * (y 2 - z 2)| + |ΦG (y 0) * y 0 - ΦG (z 0) * z 0| +
            |βG * y 1 * y 0 - βG * z 1 * z 0| := by
          linarith [abs_sub (γ * (y 2 - z 2) - (ΦG (y 0) * y 0 - ΦG (z 0) * z 0))
            (βG * y 1 * y 0 - βG * z 1 * z 0),
            abs_sub (γ * (y 2 - z 2)) (ΦG (y 0) * y 0 - ΦG (z 0) * z 0)]
      _ ≤ |γ| * ‖y - z‖ + (MΦ + (KΦ : ℝ) * R) * ‖y - z‖ + 2 * |βG| * R * ‖y - z‖ := by
          rw [abs_mul]; gcongr; exact hcoord 2
      _ ≤ C * ‖y - z‖ := by dsimp [C]; nlinarith [norm_nonneg (y - z), abs_nonneg q]
  have hc1 : |gbaIn3Field γ q βG ΦG y 1 - gbaIn3Field γ q βG ΦG z 1| ≤ C * ‖y - z‖ := by
    rw [gbaIn3Field_one, gbaIn3Field_one]
    have hsplit : ΦG (y 0) * y 0 + βG * y 0 * y 1 - q * y 1 -
        (ΦG (z 0) * z 0 + βG * z 0 * z 1 - q * z 1) =
        (ΦG (y 0) * y 0 - ΦG (z 0) * z 0) + (βG * y 1 * y 0 - βG * z 1 * z 0) -
          q * (y 1 - z 1) := by ring
    rw [hsplit]
    calc |(ΦG (y 0) * y 0 - ΦG (z 0) * z 0) + (βG * y 1 * y 0 - βG * z 1 * z 0) -
            q * (y 1 - z 1)|
      _ ≤ |ΦG (y 0) * y 0 - ΦG (z 0) * z 0| + |βG * y 1 * y 0 - βG * z 1 * z 0| +
            |q * (y 1 - z 1)| := by
          linarith [abs_sub ((ΦG (y 0) * y 0 - ΦG (z 0) * z 0) +
            (βG * y 1 * y 0 - βG * z 1 * z 0)) (q * (y 1 - z 1)),
            abs_add_le (ΦG (y 0) * y 0 - ΦG (z 0) * z 0) (βG * y 1 * y 0 - βG * z 1 * z 0)]
      _ ≤ (MΦ + (KΦ : ℝ) * R) * ‖y - z‖ + 2 * |βG| * R * ‖y - z‖ + |q| * ‖y - z‖ := by
          rw [abs_mul]; gcongr; exact hcoord 1
      _ ≤ C * ‖y - z‖ := by dsimp [C]; nlinarith [norm_nonneg (y - z), abs_nonneg γ]
  have hc2 : |gbaIn3Field γ q βG ΦG y 2 - gbaIn3Field γ q βG ΦG z 2| ≤ C * ‖y - z‖ := by
    rw [gbaIn3Field_two, gbaIn3Field_two]
    have hsplit : q * y 1 - γ * y 2 - (q * z 1 - γ * z 2) =
        q * (y 1 - z 1) - γ * (y 2 - z 2) := by ring
    rw [hsplit]
    have hextra : 0 ≤ (2 * |βG| * R + MΦ + (KΦ : ℝ) * R) * ‖y - z‖ := by positivity
    calc |q * (y 1 - z 1) - γ * (y 2 - z 2)|
      _ ≤ |q * (y 1 - z 1)| + |γ * (y 2 - z 2)| := abs_sub _ _
      _ ≤ |q| * ‖y - z‖ + |γ| * ‖y - z‖ := by rw [abs_mul, abs_mul]; gcongr <;> exact hcoord _
      _ ≤ C * ‖y - z‖ := by
          have heq : C * ‖y - z‖ =
              (|γ| + |q|) * ‖y - z‖ + (2 * |βG| * R + MΦ + (KΦ : ℝ) * R) * ‖y - z‖ := by
            dsimp [C]; ring
          linarith
  rw [dist_eq_norm, dist_eq_norm]
  change ‖gbaIn3Field γ q βG ΦG y - gbaIn3Field γ q βG ΦG z‖ ≤ (3 * C) * ‖y - z‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsq_abs : ∑ i : Fin 3, (gbaIn3Field γ q βG ΦG y - gbaIn3Field γ q βG ΦG z) i ^ 2 =
      ∑ i : Fin 3, |(gbaIn3Field γ q βG ΦG y - gbaIn3Field γ q βG ΦG z) i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  have hsum_sq : ∑ i : Fin 3, |(gbaIn3Field γ q βG ΦG y - gbaIn3Field γ q βG ΦG z) i| ^ 2 ≤
      (∑ i : Fin 3, |(gbaIn3Field γ q βG ΦG y - gbaIn3Field γ q βG ΦG z) i|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_le : ∑ i : Fin 3, |(gbaIn3Field γ q βG ΦG y - gbaIn3Field γ q βG ΦG z) i| ≤
      (3 * C) * ‖y - z‖ := by
    rw [Fin.sum_univ_three]; simp only [PiLp.sub_apply]; linarith
  rw [hsq_abs]
  exact hsum_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le 2)

/-- **Proposition 1 (forward invariance on `[0, T]`)**: for `0 ≤ γ`, `0 ≤ q`, and locally
Lipschitz `ΦG` with `0 ≤ ΦG`, every local forward ODE solution `x` of `gbaField2 γ q βG ΦG` on
`[0, T]` starting in `gbaTriangle` remains in `gbaTriangle` for all `t ∈ [0, T]`. -/
theorem gbaTriangle_mem_of_localODESol {γ q βG T : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {ΦG : ℝ → ℝ} (hΦ_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K ΦG (Icc (-R) R))
    (hΦ_nonneg : ∀ g, 0 ≤ ΦG g)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ gbaTriangle) {x : ℝ → Fin 2 → ℝ}
    (hx : ODE.IsLocalForwardODESol (gbaField2 γ q βG ΦG) univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ gbaTriangle := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ gbaToSimplex (x t)
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have hx_cont := hx.continuousOn
    have h0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hx_cont
    have h1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hx_cont
    let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    refine e.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · exact ContinuousOn.sub (ContinuousOn.sub continuousOn_const h0) h1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let R : ℝ := max B 1
  have hR : 0 ≤ R := by positivity
  have hnegR : -R ≤ R := by linarith
  obtain ⟨KΦ, hKΦ⟩ := hΦ_lip R hR
  obtain ⟨L, hL⟩ := lipschitzOnWith_gbaIn3Field_boxCube (γ := γ) (q := q) (βG := βG) hR hKΦ
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ z ↦ gbaIn3Field γ q βG ΦG (ODE.clampCube hnegR z)
  have hv_lip : ∀ t ∈ Ioo 0 T, ∀ z₁ z₂, ‖v t z₁ - v t z₂‖ ≤ L * ‖z₁ - z₂‖ := fun _ _ z₁ z₂ ↦ by
    dsimp only [v]
    have hcl : ‖ODE.clampCube hnegR z₁ - ODE.clampCube hnegR z₂‖ ≤ ‖z₁ - z₂‖ := by
      simpa [dist_eq_norm] using (ODE.lipschitzWith_one_clampCube hnegR).dist_le_mul z₁ z₂
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hnegR z₁) _
      (ODE.clampCube_mem_boxCube hnegR z₂)).trans
      (mul_le_mul_of_nonneg_left hcl L.2)
  have hy_box : ∀ t ∈ Icc 0 T, y t ∈ ODE.boxCube (Fin 3) (-R) R := fun t ht i ↦ by
    have hproj : |y t i| ≤ ‖y t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y t) i
    exact abs_le.mp ((hproj.trans (hB t ht)).trans (le_max_left B 1))
  have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (v t (y t)) t := fun t ht ↦ by
    dsimp only [v]
    rw [ODE.clampCube_eq_self hnegR (hy_box t (Ioo_subset_Icc_self ht))]
    exact (hasDerivWithinAt_gbaToSimplex (hx.hasDerivWithinAt (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hy0 : y 0 ∈ ODE.massSimplex (Fin 3) 1 := by
    have h0 : y 0 = gbaToSimplex x₀ := by dsimp [y]; rw [hx.apply_zero]
    rw [h0]
    exact gbaToSimplex_mem_massSimplex_iff.mpr hx₀
  have hclamp_nonneg : ∀ z ∈ ODE.nonnegOrthant (Fin 3),
      ODE.clampCube hnegR z ∈ ODE.nonnegOrthant (Fin 3) := fun z hz j ↦ by
    rw [ODE.clampCube_apply]
    rcases le_total (z j) R with hle | hge
    · rw [Set.projIcc_of_mem hnegR ⟨by linarith [hz j], hle⟩]
      exact hz j
    · rw [Set.projIcc_of_right_le hnegR hge]
      exact hR
  have hy_simplex : ∀ t ∈ Icc 0 T, y t ∈ ODE.massSimplex (Fin 3) 1 :=
    ODE.mem_massSimplex_of_inward_conservative hy_cont hy_deriv hy0 hv_lip
      (fun _ _ _ ↦ gbaIn3Field_sum_eq_zero γ q βG ΦG _)
      (fun _ _ z hz i hzi ↦ gbaIn3Field_inward hγ hq hΦ_nonneg (hclamp_nonneg z hz) i
        (by rw [ODE.clampCube_apply, hzi, Set.projIcc_of_mem hnegR ⟨by linarith, hR⟩]))
  intro t ht
  simpa only [y, simplexToGba_gbaToSimplex] using simplexToGba_mem_gbaTriangle (hy_simplex t ht)

/-- **Proposition 1 (positive invariance on `[0, ∞)`)**: `gbaTriangle` is positively invariant for
`gbaField2 γ q βG ΦG` under `0 ≤ γ`, `0 ≤ q`, locally Lipschitz `ΦG`, and `0 ≤ ΦG`. -/
theorem isPositivelyInvariant_gbaTriangle {γ q βG : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {ΦG : ℝ → ℝ} (hΦ_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K ΦG (Icc (-R) R))
    (hΦ_nonneg : ∀ g, 0 ≤ ΦG g) :
    ODE.IsPositivelyInvariant (gbaField2 γ q βG ΦG) gbaTriangle :=
  fun _ hx hx₀ t ht ↦ gbaTriangle_mem_of_localODESol hγ hq hΦ_lip hΦ_nonneg hx₀
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Proposition 1 (global existence and uniqueness on `[0, T]`)**: for any `T ≥ 0`, `0 ≤ γ`,
`0 ≤ q`, `ΦG` Lipschitz on `Icc 0 1` with `0 ≤ ΦG` on `Icc 0 1`, and initial state
`x₀ ∈ gbaTriangle`, there exists a unique trajectory `x` on `Icc 0 T` starting at `x₀`, staying
in `gbaTriangle`, and solving `x' = gbaField2 γ q βG ΦG (x t)`. -/
theorem gba_existsUnique_sol_on_Icc {γ q βG T : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {ΦG : ℝ → ℝ} {KΦ : ℝ≥0} (hΦ_lip : LipschitzOnWith KΦ ΦG (Icc 0 1))
    (hΦ_nonneg : ∀ g ∈ Icc 0 1, 0 ≤ ΦG g)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ gbaTriangle) :
    ∃ x : ℝ → Fin 2 → ℝ,
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ gbaTriangle) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (gbaField2 γ q βG ΦG (x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (gbaField2 γ q βG ΦG (x t)) t) ∧
      ∀ z : ℝ → Fin 2 → ℝ, ContinuousOn z (Icc 0 T) → z 0 = x₀ →
        (∀ t ∈ Icc 0 T, z t ∈ gbaTriangle) →
        (∀ t ∈ Ioo 0 T, HasDerivAt z (gbaField2 γ q βG ΦG (z t)) t) → EqOn z x (Icc 0 T) := by
  let Φext : ℝ → ℝ := fun g ↦ ΦG (Set.projIcc 0 1 zero_le_one g)
  have hΦext_lip : LipschitzOnWith KΦ Φext (Icc (-1) 1) :=
    LipschitzOnWith.of_dist_le_mul fun g₁ _ g₂ _ ↦ by
      have hproj : dist ((Set.projIcc 0 1 zero_le_one g₁ : ℝ))
          ((Set.projIcc 0 1 zero_le_one g₂ : ℝ)) ≤ dist g₁ g₂ := by
        rw [← Subtype.dist_eq]
        simpa using (LipschitzWith.projIcc zero_le_one).dist_le_mul g₁ g₂
      exact (hΦ_lip.dist_le_mul _ (Set.projIcc 0 1 zero_le_one g₁).2 _
        (Set.projIcc 0 1 zero_le_one g₂).2).trans (mul_le_mul_of_nonneg_left hproj KΦ.2)
  obtain ⟨L, hL⟩ := lipschitzOnWith_gbaIn3Field_boxCube (γ := γ) (q := q) (βG := βG)
    zero_le_one hΦext_lip
  have hext_eq : ∀ y ∈ ODE.boxCube (Fin 3) 0 1,
      gbaIn3Field γ q βG Φext y = gbaIn3Field γ q βG ΦG y := fun y hy ↦ by
    have h0 : Φext (y 0) = ΦG (y 0) := by
      dsimp only [Φext]; rw [Set.projIcc_of_mem zero_le_one (hy 0)]
    ext i; fin_cases i <;> simp [gbaIn3Field_zero, gbaIn3Field_one, gbaIn3Field_two, h0]
  have hL01 : LipschitzOnWith L (gbaIn3Field γ q βG ΦG) (ODE.boxCube (Fin 3) 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      have hy1 : y ∈ ODE.boxCube (Fin 3) (-1) 1 :=
        fun i ↦ ⟨by linarith [(hy i).1], (hy i).2⟩
      have hz1 : z ∈ ODE.boxCube (Fin 3) (-1) 1 :=
        fun i ↦ ⟨by linarith [(hz i).1], (hz i).2⟩
      rw [← hext_eq y hy, ← hext_eq z hz]
      exact hL.dist_le_mul y hy1 z hz1
  obtain ⟨y, hy_cont, hy_0, hy_simp, hy_dIcc, hy_dIoo, hy_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ z ↦ gbaIn3Field γ q βG ΦG z) hT zero_le_one
      (gbaToSimplex_mem_massSimplex_iff.mpr hx₀) (fun _ _ ↦ continuousOn_const)
      (fun _ _ ↦ hL01) (fun _ _ z _ ↦ gbaIn3Field_sum_eq_zero γ q βG ΦG z)
      (fun _ _ z hz i hzi ↦ gbaIn3Field_inward_boxCube hγ hq hΦ_nonneg hz i hzi)
  let x : ℝ → Fin 2 → ℝ := fun t ↦ simplexToGba (y t)
  have hproj (i : Fin 2) : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ simplexToGba z i) := by
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    rw [continuousOn_pi]; intro i; exact (hproj i).comp_continuousOn hy_cont
  have hx_0 : x 0 = x₀ := by simp [x, hy_0]
  have hx_tri : ∀ t ∈ Icc 0 T, x t ∈ gbaTriangle :=
    fun t ht ↦ simplexToGba_mem_gbaTriangle (hy_simp t ht)
  have hfield_eq : ∀ t ∈ Icc 0 T,
      simplexToGba (gbaIn3Field γ q βG ΦG (y t)) = gbaField2 γ q βG ΦG (x t) := fun t ht ↦ by
    have hsum : y t 0 + y t 1 + y t 2 = 1 := by
      simpa [Fin.sum_univ_three] using (hy_simp t ht).2
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, simplexToGba_zero, gbaIn3Field_zero, gbaField2_zero,
        x, simplexToGba_one]
      have hy2 : y t 2 = 1 - y t 0 - y t 1 := by linarith
      rw [hy2]
    · simp [x, gbaIn3Field_one, gbaField2_one]
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then EuclideanSpace.proj (0 : Fin 3) else EuclideanSpace.proj (1 : Fin 3)
  have hP_apply (z : EuclideanSpace ℝ (Fin 3)) : P z = simplexToGba z := by
    ext i; fin_cases i <;> rfl
  have hx_eq_comp : x = ⇑P ∘ y := funext fun s ↦ (hP_apply (y s)).symm
  have hx_dIcc : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (gbaField2 γ q βG ΦG (x t)) (Icc 0 T) t :=
    fun t ht ↦ by
      rw [← hfield_eq t ht, ← hP_apply, hx_eq_comp]
      exact P.hasFDerivAt.comp_hasDerivWithinAt t (hy_dIcc t ht)
  have hx_dIoo : ∀ t ∈ Ioo 0 T, HasDerivAt x (gbaField2 γ q βG ΦG (x t)) t :=
    fun t ht ↦ (hx_dIcc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨x, hx_cont, hx_0, hx_tri, hx_dIcc, hx_dIoo, fun z hz_cont hz_0 hz_tri hz_dIoo t ht ↦ ?_⟩
  let yz : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ gbaToSimplex (z s)
  have hyz_cont : ContinuousOn yz (Icc 0 T) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    refine e.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hz_cont
    · exact (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hz_cont
    · have h0 :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hz_cont
      have h1 :=
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hz_cont
      exact ContinuousOn.sub (ContinuousOn.sub continuousOn_const h0) h1
  have hyz_eq := hy_uniq yz hyz_cont (by simp [yz, hz_0])
    (fun s hs ↦ ODE.massSimplex_subset_boxCube (Fin 3) 1
      (gbaToSimplex_mem_massSimplex_iff.mpr (hz_tri s (Ioo_subset_Icc_self hs))))
    (fun s hs ↦ (hasDerivWithinAt_gbaToSimplex (hz_dIoo s hs).hasDerivWithinAt).hasDerivAt
      (Ioo_mem_nhds hs.1 hs.2)) ht
  have hcomp := congrArg simplexToGba hyz_eq
  simpa [yz, x] using hcomp

/-! ### 2. Proposition 2: Existence, Uniqueness, Comparative Statics, and Zero-`g₀` Limit -/

/-- Exact algebraic characterization of steady states of `gbaField2 γ q βG ΦG` with `0 ≤ G`. -/
theorem gbaField2_eq_zero_iff {γ q βG G B : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hG : 0 ≤ G)
    {ΦG : ℝ → ℝ} :
    gbaField2 γ q βG ΦG ![G, B] = 0 ↔
      0 < G ∧ gbaEquilibriumCurveF γ q βG G = ΦG G ∧ B = γ * (1 - G) / (γ + q) := by
  have hγq : γ + q ≠ 0 := by linarith
  constructor
  · intro h0
    have e0 : γ * (1 - G - B) - ΦG G * G - βG * B * G = 0 := by
      simpa [gbaField2_zero] using congrFun h0 0
    have e1 : ΦG G * G + βG * G * B - q * B = 0 := by
      simpa [gbaField2_one] using congrFun h0 1
    have hB : B = γ * (1 - G) / (γ + q) := by
      rw [eq_div_iff hγq]
      have h01 : (γ * (1 - G - B) - ΦG G * G - βG * B * G) +
          (ΦG G * G + βG * G * B - q * B) = 0 := by rw [e0, e1, add_zero]
      linarith
    have hG_pos : 0 < G := by
      rcases lt_or_eq_of_le hG with hpos | rfl
      · exact hpos
      · exfalso
        have hB0 : B = 0 := by
          have : q * B = 0 := by linear_combination -e1
          exact (mul_eq_zero.mp this).resolve_left hq.ne'
        rw [hB0] at e0
        have : γ = 0 := by linear_combination e0
        exact hγ.ne' this
    refine ⟨hG_pos, ?_, hB⟩
    rw [gbaEquilibriumCurveF_apply]
    have hmul : ΦG G * G = (1 - G) * (γ * q / (γ + q)) * (1 - βG * G / q) := by
      rw [hB] at e1
      have hclear : (γ + q) * (ΦG G * G + βG * G * (γ * (1 - G) / (γ + q)) -
          q * (γ * (1 - G) / (γ + q))) = 0 := by rw [e1, mul_zero]
      field_simp [hγq, hq.ne'] at hclear ⊢
      linarith
    have hdiv := congrArg (fun z ↦ z / G) hmul
    rw [mul_div_cancel_right₀ _ hG_pos.ne'] at hdiv
    rw [hdiv]
    field_simp [hγq, hq.ne', hG_pos.ne']
  · rintro ⟨hG_pos, hF, hB⟩
    rw [gbaEquilibriumCurveF_apply] at hF
    have h0 : γ * (1 - G - B) - ΦG G * G - βG * B * G = 0 := by
      rw [← hF, hB]; field_simp [hγq, hq.ne', hG_pos.ne']; ring
    have h1 : ΦG G * G + βG * G * B - q * B = 0 := by
      rw [← hF, hB]; field_simp [hγq, hq.ne', hG_pos.ne']; ring
    ext i; fin_cases i
    · simpa [gbaField2_zero] using h0
    · simpa [gbaField2_one] using h1

/-- Explicit derivative of `\mathcal{F}(G)` on `G ≠ 0` (Appendix A, Eq. `L676`). -/
theorem hasDerivAt_gbaEquilibriumCurveF (γ q βG : ℝ) {G : ℝ} (hG : G ≠ 0) :
    HasDerivAt (gbaEquilibriumCurveF γ q βG)
      ((γ * q / (γ + q)) * (βG / q - 1 / G ^ 2)) G := by
  have heq : gbaEquilibriumCurveF γ q βG =
      (fun x : ℝ ↦ (1 - x) * (γ * q / (γ + q))) * (fun x : ℝ ↦ 1 / x - βG / q) :=
    funext fun x ↦ gbaEquilibriumCurveF_apply γ q βG x
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (γ * q / (γ + q)))
      (-(γ * q / (γ + q))) G := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) G := by
      simpa using (hasDerivAt_id' G).const_sub (1 : ℝ)
    simpa using hsub.mul_const (γ * q / (γ + q))
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 / x - βG / q) (-1 / G ^ 2) G := by
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(G ^ 2)⁻¹) G := hasDerivAt_inv hG
    simpa [one_div, neg_div] using hinv.sub_const (βG / q)
  rw [heq]
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hG]
  ring

/-- Strict anti-monotonicity of `\mathcal{F}(G)` on `Ioc 0 (min (q / βG) 1)` (Appendix A,
`L678-680`). -/
theorem strictAntiOn_gbaEquilibriumCurveF {γ q βG : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG) :
    StrictAntiOn (gbaEquilibriumCurveF γ q βG) (Ioc 0 (min (q / βG) 1)) := by
  intro G₁ hG₁ G₂ hG₂ hlt
  have hγq : 0 < γ * q / (γ + q) := by positivity
  have hG₂_le_qβ : G₂ ≤ q / βG := hG₂.2.trans (min_le_left _ _)
  have hG₂_le1 : G₂ ≤ 1 := hG₂.2.trans (min_le_right _ _)
  have hprod_lt : G₁ * G₂ < q / βG := by
    calc G₁ * G₂ < G₂ * G₂ := mul_lt_mul_of_pos_right hlt hG₂.1
      _ ≤ (q / βG) * 1 := mul_le_mul hG₂_le_qβ hG₂_le1 hG₂.1.le (by positivity)
      _ = q / βG := mul_one _
  have hβ_lt : βG / q < 1 / (G₁ * G₂) := by
    rw [lt_div_iff₀ (mul_pos hG₁.1 hG₂.1)]
    have h1 : βG / q * (G₁ * G₂) < βG / q * (q / βG) :=
      mul_lt_mul_of_pos_left hprod_lt (by positivity)
    have h2 : βG / q * (q / βG) = 1 := by field_simp [hq.ne', hβG.ne']
    linarith
  have hdiff : gbaEquilibriumCurveF γ q βG G₁ - gbaEquilibriumCurveF γ q βG G₂ =
      (γ * q / (γ + q)) * (G₂ - G₁) * (1 / (G₁ * G₂) - βG / q) := by
    simp only [gbaEquilibriumCurveF_apply]
    field_simp [hG₁.1.ne', hG₂.1.ne', hq.ne']
    ring
  have hpos : 0 < (γ * q / (γ + q)) * (G₂ - G₁) * (1 / (G₁ * G₂) - βG / q) :=
    mul_pos (mul_pos hγq (sub_pos.mpr hlt)) (sub_pos.mpr hβ_lt)
  linarith

/-- Location and compartment-ratio properties of any GBA steady state in `gbaTriangle`
(Eq. `\eqref{eqn:GBA}`). -/
theorem gbaSteadyState_mem_Ioo_and_ratio {γ q βG G B : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    {ΦG : ℝ → ℝ} (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g)
    (hx_tri : ![G, B] ∈ gbaTriangle) (hx_eq : gbaField2 γ q βG ΦG ![G, B] = 0) :
    G ∈ Ioo 0 (min (q / βG) 1) ∧ 0 < B ∧ G + B < 1 ∧ B / (1 - G - B) = γ / q := by
  have hmem := mem_gbaTriangle_iff.mp hx_tri
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
  obtain ⟨hG_pos, hF, hB⟩ := (gbaField2_eq_zero_iff hγ hq hmem.1).mp hx_eq
  have hG_le1 : G ≤ 1 := by linarith [hmem.2.1, hmem.2.2]
  have hΦG_pos : 0 < ΦG G := hΦ_pos G ⟨hG_pos, hG_le1⟩
  have hF_pos : 0 < (1 - G) * (γ * q / (γ + q)) * (1 / G - βG / q) := by
    rw [← gbaEquilibriumCurveF_apply, hF]; exact hΦG_pos
  have hG_lt1 : G < 1 := by
    rcases lt_or_eq_of_le hG_le1 with hlt | rfl
    · exact hlt
    · simp at hF_pos
  have hγq : 0 < γ * q / (γ + q) := by positivity
  have h1mG : 0 < 1 - G := sub_pos.mpr hG_lt1
  have hinv_pos : 0 < 1 / G - βG / q := by
    by_contra hle; push Not at hle
    have : (1 - G) * (γ * q / (γ + q)) * (1 / G - βG / q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1mG.le hγq.le) hle
    linarith
  have hG_lt_qβ : G < q / βG := by
    rw [lt_div_iff₀ hβG]
    have h1 : βG / q < 1 / G := sub_pos.mp hinv_pos
    rw [div_lt_div_iff₀ hq hG_pos, one_mul] at h1
    linarith
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hA_eq : 1 - G - B = q * (1 - G) / (γ + q) := by
    rw [hB]; field_simp [(by linarith : γ + q ≠ 0)]; ring
  have hA_pos : 0 < 1 - G - B := by rw [hA_eq]; positivity
  refine ⟨⟨hG_pos, lt_min hG_lt_qβ hG_lt1⟩, hB_pos, by linarith, ?_⟩
  rw [hA_eq, hB]
  field_simp [(by linarith : γ + q ≠ 0), hq.ne', h1mG.ne']

/-- **Proposition 2**: for any positive parameters `γ, q, βG` and any
continuous nondecreasing flammability function `ΦG` on `[0, 1]` with `0 ≤ ΦG 0` and
`0 < ΦG g` on `(0, 1]`, there exists a unique GBA steady state in `gbaTriangle`. -/
theorem existsUnique_gbaSteadyState {γ q βG : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    {ΦG : ℝ → ℝ} (hΦ_cont : ContinuousOn ΦG (Icc 0 1)) (hΦ_mono : MonotoneOn ΦG (Icc 0 1))
    (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g) :
    ∃! x ∈ gbaTriangle, gbaField2 γ q βG ΦG x = 0 := by
  let U : ℝ := min (q / βG) 1
  have hU_pos : 0 < U := lt_min (div_pos hq hβG) zero_lt_one
  have hU_le1 : U ≤ 1 := min_le_right _ _
  have hFU_eq : gbaEquilibriumCurveF γ q βG U = 0 := by
    rw [gbaEquilibriumCurveF_apply]
    rcases le_total (q / βG) 1 with hle | hge
    · have hU : U = q / βG := min_eq_left hle
      rw [hU, show 1 / (q / βG) - βG / q = 0 by field_simp [hq.ne', hβG.ne']; ring, mul_zero]
    · have hU : U = 1 := min_eq_right hge
      rw [hU, sub_self, zero_mul, zero_mul]
  let h : ℝ → ℝ := fun g ↦ gbaEquilibriumCurveF γ q βG g - ΦG g
  have hh_anti : StrictAntiOn h (Ioc 0 U) := fun g₁ hg₁ g₂ hg₂ hlt ↦ by
    have h1 := strictAntiOn_gbaEquilibriumCurveF hγ hq hβG hg₁ hg₂ hlt
    have h2 := hΦ_mono ⟨hg₁.1.le, hg₁.2.trans hU_le1⟩ ⟨hg₂.1.le, hg₂.2.trans hU_le1⟩ hlt.le
    dsimp only [h]; linarith
  have hh_U : h U < 0 := by
    dsimp only [h]; rw [hFU_eq, zero_sub, neg_lt_zero]
    exact hΦ_pos U ⟨hU_pos, hU_le1⟩
  let c : ℝ := (1 - U / 2) * (γ * q / (γ + q))
  have h1mU2 : 0 < 1 - U / 2 := by linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let M : ℝ := |ΦG 1| + c * (βG / q) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let a : ℝ := min (U / 2) (c / M)
  have ha_pos : 0 < a := lt_min (half_pos hU_pos) (div_pos hc_pos hM_pos)
  have ha_le_half : a ≤ U / 2 := min_le_left _ _
  have ha_lt_U : a < U := ha_le_half.trans_lt (half_lt_self hU_pos)
  have hh_a : 0 < h a := by
    dsimp only [h]
    have ha_mem : a ∈ Icc 0 1 := ⟨ha_pos.le, ha_lt_U.le.trans hU_le1⟩
    have hΦa_le : ΦG a ≤ |ΦG 1| := (hΦ_mono ha_mem ⟨zero_le_one, le_rfl⟩ ha_mem.2).trans
      (le_abs_self _)
    have h1ma : 1 - U / 2 ≤ 1 - a := by linarith
    have h1ma_pos : 0 < 1 - a := by linarith
    have hinv_ge : M / c ≤ 1 / a := by
      rw [div_le_div_iff₀ hc_pos ha_pos, one_mul]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (mul_div_cancel₀ c hM_pos.ne')
    have hFa_ge : c * (M / c - βG / q) ≤ gbaEquilibriumCurveF γ q βG a := by
      rw [gbaEquilibriumCurveF_apply]
      have hsub_nonneg : 0 ≤ M / c - βG / q := by
        have h1 : βG / q ≤ M / c := by
          rw [div_le_div_iff₀ hq hc_pos]
          dsimp [M]
          have hq_cancel : βG * c = c * (βG / q) * q := by field_simp [hq.ne']
          nlinarith [abs_nonneg (ΦG 1)]
        linarith
      calc c * (M / c - βG / q)
        _ ≤ (1 - a) * (γ * q / (γ + q)) * (M / c - βG / q) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1ma (by positivity)) hsub_nonneg
        _ ≤ (1 - a) * (γ * q / (γ + q)) * (1 / a - βG / q) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hinv_ge _) (by positivity)
    have hMc : c * (M / c - βG / q) = |ΦG 1| + 1 := by
      rw [mul_sub, mul_div_cancel₀ M hc_pos.ne']; dsimp [M]; ring
    linarith
  have hh_cont : ContinuousOn h (Icc a U) := by
    refine ContinuousOn.sub ?_ (hΦ_cont.mono (Icc_subset_Icc ha_pos.le hU_le1))
    rw [funext fun x ↦ gbaEquilibriumCurveF_apply γ q βG x]
    fun_prop (disch := intro x hx; exact (ha_pos.trans_le hx.1).ne')
  obtain ⟨Gbar, hGbar_mem, hGbar_eq⟩ :=
    intermediate_value_Icc' ha_lt_U.le hh_cont
      (by constructor <;> linarith : (0 : ℝ) ∈ Icc (h U) (h a))
  have hGbar_pos : 0 < Gbar := ha_pos.trans_le hGbar_mem.1
  have hGbar_lt_U : Gbar < U := lt_of_le_of_ne hGbar_mem.2 fun hEq ↦ by
    rw [hEq] at hGbar_eq; linarith
  have hF_Gbar : gbaEquilibriumCurveF γ q βG Gbar = ΦG Gbar := sub_eq_zero.mp hGbar_eq
  let Bbar : ℝ := γ * (1 - Gbar) / (γ + q)
  have hxbar_tri : ![Gbar, Bbar] ∈ gbaTriangle := by
    rw [mem_gbaTriangle_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hGbar_lt1 : Gbar < 1 := hGbar_lt_U.trans_le hU_le1
    refine ⟨hGbar_pos.le, by dsimp [Bbar]; positivity, ?_⟩
    have hsum : Gbar + Bbar = 1 - q * (1 - Gbar) / (γ + q) := by
      dsimp [Bbar]; field_simp [(by linarith : γ + q ≠ 0)]; ring
    rw [hsum]; linarith [show 0 < q * (1 - Gbar) / (γ + q) by positivity]
  refine ⟨![Gbar, Bbar], ⟨hxbar_tri, (gbaField2_eq_zero_iff hγ hq hGbar_pos.le).mpr
    ⟨hGbar_pos, hF_Gbar, rfl⟩⟩, fun x ⟨hx_tri, hx_eq⟩ ↦ ?_⟩
  have hx_vec : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [← hx_vec] at hx_tri hx_eq
  obtain ⟨hG_Ioo, -, -, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG hΦ_pos hx_tri hx_eq
  obtain ⟨hG_pos, hFG, hB⟩ :=
    (gbaField2_eq_zero_iff hγ hq (by simpa using (mem_gbaTriangle_iff.mp hx_tri).1)).mp hx_eq
  have hG_eq : x 0 = Gbar :=
    hh_anti.injOn ⟨hG_pos, hG_Ioo.2.le⟩ ⟨hGbar_pos, hGbar_lt_U.le⟩
      (by dsimp only [h]; linarith)
  rw [← hx_vec, hG_eq, hB, hG_eq]

/-- **Proposition 2 (sigmoidal flammability instantiation)**: for `0 < γ`, `0 < q`, `0 < βG`,
`0 ≤ g₀ < g₁`, and `0 < sG`, `gbaField2 γ q βG (sigmoidFlammability g₀ g₁ θG sG)` admits a
unique steady state in `gbaTriangle`. -/
theorem existsUnique_gbaSteadyState_sigmoid {γ q βG g₀ g₁ θG sG : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG) (hg₀ : 0 ≤ g₀) (hg : g₀ < g₁) (hsG : 0 < sG) :
    ∃! x ∈ gbaTriangle, gbaField2 γ q βG (sigmoidFlammability g₀ g₁ θG sG) x = 0 :=
  existsUnique_gbaSteadyState hγ hq hβG
    (contDiff_sigmoidFlammability g₀ g₁ θG).continuous.continuousOn
    ((monotone_sigmoidFlammability hg.le θG hsG).monotoneOn (Icc 0 1))
    fun g _ ↦ sigmoidFlammability_pos_of_lt hg₀ hg θG sG g

/-- **Comparative statics of the GBA steady state (Appendix A, `L688-690`)**: the equilibrium
grass cover `\overline{G}` is monotone nondecreasing in `\gamma`, `q`, `-\beta_G`, and `-\Phi_G`. -/
theorem gbaSteadyState_G_le_of_le {γ₁ q₁ βG₁ γ₂ q₂ βG₂ G₁ B₁ G₂ B₂ : ℝ}
    {ΦG₁ ΦG₂ : ℝ → ℝ}
    (hγ₁ : 0 < γ₁) (hq₁ : 0 < q₁) (hβG₁ : 0 < βG₁)
    (hγ₂ : 0 < γ₂) (hq₂ : 0 < q₂) (hβG₂ : 0 < βG₂)
    (hγ_le : γ₁ ≤ γ₂) (hq_le : q₁ ≤ q₂) (hβ_le : βG₂ ≤ βG₁)
    (hΦ₁_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG₁ g)
    (hΦ₂_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG₂ g)
    (hΦ₂_mono : MonotoneOn ΦG₂ (Icc 0 1))
    (hΦ_le : ∀ g ∈ Ioo 0 1, ΦG₂ g ≤ ΦG₁ g)
    (hx₁_tri : ![G₁, B₁] ∈ gbaTriangle) (hx₁_eq : gbaField2 γ₁ q₁ βG₁ ΦG₁ ![G₁, B₁] = 0)
    (hx₂_tri : ![G₂, B₂] ∈ gbaTriangle) (hx₂_eq : gbaField2 γ₂ q₂ βG₂ ΦG₂ ![G₂, B₂] = 0) :
    G₁ ≤ G₂ := by
  by_contra hlt; push Not at hlt
  obtain ⟨hG₁_Ioo, -, -, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ₁ hq₁ hβG₁ hΦ₁_pos hx₁_tri hx₁_eq
  obtain ⟨hG₂_Ioo, -, -, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ₂ hq₂ hβG₂ hΦ₂_pos hx₂_tri hx₂_eq
  obtain ⟨_, hF₁, _⟩ := (gbaField2_eq_zero_iff hγ₁ hq₁ (mem_gbaTriangle_iff.mp hx₁_tri).1).mp hx₁_eq
  obtain ⟨_, hF₂, _⟩ := (gbaField2_eq_zero_iff hγ₂ hq₂ (mem_gbaTriangle_iff.mp hx₂_tri).1).mp hx₂_eq
  simp only [Matrix.cons_val_zero] at hF₁ hF₂
  have hG₁_lt1 : G₁ < 1 := hG₁_Ioo.2.trans_le (min_le_right _ _)
  have hG₁_lt_qβ₁ : G₁ < q₁ / βG₁ := hG₁_Ioo.2.trans_le (min_le_left _ _)
  have hqβ_le : q₁ / βG₁ ≤ q₂ / βG₂ := div_le_div₀ hq₂.le hq_le hβG₂ hβ_le
  have hG₁_mem₂ : G₁ ∈ Ioc 0 (min (q₂ / βG₂) 1) :=
    ⟨hG₁_Ioo.1, le_min (hG₁_lt_qβ₁.le.trans hqβ_le) hG₁_lt1.le⟩
  have hG₂_mem₂ : G₂ ∈ Ioc 0 (min (q₂ / βG₂) 1) := ⟨hG₂_Ioo.1, hG₂_Ioo.2.le⟩
  have hF₂_lt : gbaEquilibriumCurveF γ₂ q₂ βG₂ G₁ < gbaEquilibriumCurveF γ₂ q₂ βG₂ G₂ :=
    strictAntiOn_gbaEquilibriumCurveF hγ₂ hq₂ hβG₂ hG₂_mem₂ hG₁_mem₂ hlt
  have hγq_le : γ₁ * q₁ / (γ₁ + q₁) ≤ γ₂ * q₂ / (γ₂ + q₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hid : γ₂ * q₂ * (γ₁ + q₁) - γ₁ * q₁ * (γ₂ + q₂) =
        γ₁ * γ₂ * (q₂ - q₁) + q₁ * q₂ * (γ₂ - γ₁) := by ring
    have hnonneg : 0 ≤ γ₁ * γ₂ * (q₂ - q₁) + q₁ * q₂ * (γ₂ - γ₁) := by
      have hq_diff : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq_le
      have hγ_diff : 0 ≤ γ₂ - γ₁ := sub_nonneg.mpr hγ_le
      positivity
    linarith
  have hβq_le : βG₂ / q₂ ≤ βG₁ / q₁ := div_le_div₀ hβG₁.le hβ_le hq₁ hq_le
  have hinv_nonneg : 0 ≤ 1 / G₁ - βG₁ / q₁ := by
    have h1 : βG₁ / q₁ < 1 / G₁ := by
      rw [lt_div_iff₀ hG₁_Ioo.1, ← lt_div_iff₀' (by positivity : 0 < βG₁ / q₁)]
      simpa [one_div, inv_div] using hG₁_lt_qβ₁
    linarith
  have hF_le : gbaEquilibriumCurveF γ₁ q₁ βG₁ G₁ ≤ gbaEquilibriumCurveF γ₂ q₂ βG₂ G₁ := by
    simp only [gbaEquilibriumCurveF_apply]
    gcongr
  have hΦ₂_le : ΦG₂ G₂ ≤ ΦG₂ G₁ :=
    hΦ₂_mono ⟨hG₂_Ioo.1.le, (hG₂_Ioo.2.trans_le (min_le_right _ _)).le⟩
      ⟨hG₁_Ioo.1.le, hG₁_lt1.le⟩ hlt.le
  have hΦ_G₁ : ΦG₂ G₁ ≤ ΦG₁ G₁ := hΦ_le G₁ ⟨hG₁_Ioo.1, hG₁_lt1⟩
  linarith

/-- Equilibrium grass cover `\overline{G}` is monotone nondecreasing in `\gamma`. -/
theorem gbaSteadyState_G_mono_gamma {γ₁ γ₂ q βG G₁ B₁ G₂ B₂ : ℝ} {ΦG : ℝ → ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hq : 0 < q) (hβG : 0 < βG) (hγ_le : γ₁ ≤ γ₂)
    (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g) (hΦ_mono : MonotoneOn ΦG (Icc 0 1))
    (hx₁_tri : ![G₁, B₁] ∈ gbaTriangle) (hx₁_eq : gbaField2 γ₁ q βG ΦG ![G₁, B₁] = 0)
    (hx₂_tri : ![G₂, B₂] ∈ gbaTriangle) (hx₂_eq : gbaField2 γ₂ q βG ΦG ![G₂, B₂] = 0) :
    G₁ ≤ G₂ :=
  gbaSteadyState_G_le_of_le hγ₁ hq hβG hγ₂ hq hβG hγ_le le_rfl le_rfl hΦ_pos hΦ_pos hΦ_mono
    (fun _ _ ↦ le_rfl) hx₁_tri hx₁_eq hx₂_tri hx₂_eq

/-- Equilibrium grass cover `\overline{G}` is monotone nondecreasing in `q`. -/
theorem gbaSteadyState_G_mono_q {γ q₁ q₂ βG G₁ B₁ G₂ B₂ : ℝ} {ΦG : ℝ → ℝ}
    (hγ : 0 < γ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hβG : 0 < βG) (hq_le : q₁ ≤ q₂)
    (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g) (hΦ_mono : MonotoneOn ΦG (Icc 0 1))
    (hx₁_tri : ![G₁, B₁] ∈ gbaTriangle) (hx₁_eq : gbaField2 γ q₁ βG ΦG ![G₁, B₁] = 0)
    (hx₂_tri : ![G₂, B₂] ∈ gbaTriangle) (hx₂_eq : gbaField2 γ q₂ βG ΦG ![G₂, B₂] = 0) :
    G₁ ≤ G₂ :=
  gbaSteadyState_G_le_of_le hγ hq₁ hβG hγ hq₂ hβG le_rfl hq_le le_rfl hΦ_pos hΦ_pos hΦ_mono
    (fun _ _ ↦ le_rfl) hx₁_tri hx₁_eq hx₂_tri hx₂_eq

/-- Equilibrium grass cover `\overline{G}` is antitone in `\beta_G`. -/
theorem gbaSteadyState_G_anti_betaG {γ q βG₁ βG₂ G₁ B₁ G₂ B₂ : ℝ} {ΦG : ℝ → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG₁ : 0 < βG₁) (hβG₂ : 0 < βG₂) (hβ_le : βG₂ ≤ βG₁)
    (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g) (hΦ_mono : MonotoneOn ΦG (Icc 0 1))
    (hx₁_tri : ![G₁, B₁] ∈ gbaTriangle) (hx₁_eq : gbaField2 γ q βG₁ ΦG ![G₁, B₁] = 0)
    (hx₂_tri : ![G₂, B₂] ∈ gbaTriangle) (hx₂_eq : gbaField2 γ q βG₂ ΦG ![G₂, B₂] = 0) :
    G₁ ≤ G₂ :=
  gbaSteadyState_G_le_of_le hγ hq hβG₁ hγ hq hβG₂ le_rfl le_rfl hβ_le hΦ_pos hΦ_pos hΦ_mono
    (fun _ _ ↦ le_rfl) hx₁_tri hx₁_eq hx₂_tri hx₂_eq

/-- Equilibrium grass cover `\overline{G}` is antitone in the flammability function `\Phi_G`. -/
theorem gbaSteadyState_G_anti_flammability {γ q βG G₁ B₁ G₂ B₂ : ℝ} {ΦG₁ ΦG₂ : ℝ → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    (hΦ₁_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG₁ g) (hΦ₂_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG₂ g)
    (hΦ₂_mono : MonotoneOn ΦG₂ (Icc 0 1)) (hΦ_le : ∀ g ∈ Ioo 0 1, ΦG₂ g ≤ ΦG₁ g)
    (hx₁_tri : ![G₁, B₁] ∈ gbaTriangle) (hx₁_eq : gbaField2 γ q βG ΦG₁ ![G₁, B₁] = 0)
    (hx₂_tri : ![G₂, B₂] ∈ gbaTriangle) (hx₂_eq : gbaField2 γ q βG ΦG₂ ![G₂, B₂] = 0) :
    G₁ ≤ G₂ :=
  gbaSteadyState_G_le_of_le hγ hq hβG hγ hq hβG le_rfl le_rfl le_rfl hΦ₁_pos hΦ₂_pos hΦ₂_mono
    hΦ_le hx₁_tri hx₁_eq hx₂_tri hx₂_eq

/-- **Small-flammability / zero-`g₀` limit (`\eqref{eqn:GBA}`, `L458-461`)**: when `q < βG`, as
constant flammability `\varepsilon \to 0^+`, the unique GBA steady state
`(\overline{G}(\varepsilon), \overline{B}(\varepsilon), \overline{A}(\varepsilon))` converges to
`(q / βG, γ * (1 - q / βG) / (q + γ), q * (1 - q / βG) / (q + γ))`. -/
theorem tendsto_gbaSteadyState_const_flammability {γ q βG : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG) (hqβ : q < βG)
    {G B : ℝ → ℝ}
    (h_tri : ∀ ε > 0, ![G ε, B ε] ∈ gbaTriangle)
    (h_eq : ∀ ε > 0, gbaField2 γ q βG (fun _ ↦ ε) ![G ε, B ε] = 0) :
    Tendsto G (𝓝[>] 0) (𝓝 (q / βG)) ∧
      Tendsto B (𝓝[>] 0) (𝓝 (γ * (1 - q / βG) / (q + γ))) ∧
      Tendsto (fun ε ↦ 1 - G ε - B ε) (𝓝[>] 0) (𝓝 (q * (1 - q / βG) / (q + γ))) := by
  let C : ℝ := (γ + q) / (βG * γ * (1 - q / βG))
  have h1mqβ : 0 < 1 - q / βG := sub_pos.mpr ((div_lt_one hβG).mpr hqβ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlow_lim : Tendsto (fun ε : ℝ ↦ q / βG - C * ε) (𝓝[>] 0) (𝓝 (q / βG)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ q / βG - C * ε) (𝓝 (0 : ℝ)) (𝓝 (q / βG - C * 0)) :=
      tendsto_const_nhds.sub (tendsto_id.const_mul C)
    rw [mul_zero, sub_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hG_tendsto : Tendsto G (𝓝[>] 0) (𝓝 (q / βG)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨hG_Ioo, -, -, -⟩ :=
        gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG (fun _ _ ↦ hε) (h_tri ε hε) (h_eq ε hε)
      obtain ⟨hG_pos, hF, _⟩ :=
        (gbaField2_eq_zero_iff hγ hq hG_Ioo.1.le).mp (h_eq ε hε)
      have hG_lt_qβ : G ε < q / βG := hG_Ioo.2.trans_le (min_le_left _ _)
      have h1mG_ge : 1 - q / βG ≤ 1 - G ε := by linarith
      have hG_lt1 : G ε < 1 := hG_lt_qβ.trans ((div_lt_one hβG).mpr hqβ)
      have hrel : (q / βG - G ε) * (βG * γ * (1 - G ε)) = ε * (γ + q) * G ε := by
        rw [gbaEquilibriumCurveF_apply] at hF
        field_simp [(by linarith : γ + q ≠ 0), hq.ne', hβG.ne', hG_pos.ne'] at hF ⊢
        linarith
      have hsub_le : q / βG - G ε ≤ C * ε := by
        have hden_pos : 0 < βG * γ * (1 - G ε) := by positivity
        have h1 : (q / βG - G ε) * (βG * γ * (1 - q / βG)) ≤
            (q / βG - G ε) * (βG * γ * (1 - G ε)) := by gcongr
        have h2 : ε * (γ + q) * G ε ≤ ε * (γ + q) * 1 := by gcongr
        have h3 : (q / βG - G ε) * (βG * γ * (1 - q / βG)) ≤ ε * (γ + q) := by linarith
        have h4 : q / βG - G ε ≤ ε * (γ + q) / (βG * γ * (1 - q / βG)) :=
          (le_div_iff₀ (by positivity : 0 < βG * γ * (1 - q / βG))).mpr h3
        have hCε : ε * (γ + q) / (βG * γ * (1 - q / βG)) = C * ε := by dsimp [C]; ring
        linarith
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨hG_Ioo, -, -, -⟩ :=
        gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG (fun _ _ ↦ hε) (h_tri ε hε) (h_eq ε hε)
      exact (hG_Ioo.2.trans_le (min_le_left _ _)).le
  have hB_ev : B =ᶠ[𝓝[>] 0] fun ε ↦ γ * (1 - G ε) / (γ + q) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((gbaField2_eq_zero_iff hγ hq (mem_gbaTriangle_iff.mp (h_tri ε hε)).1).mp
      (h_eq ε hε)).2.2
  have hB_lim : Tendsto (fun ε ↦ γ * (1 - G ε) / (γ + q)) (𝓝[>] 0)
      (𝓝 (γ * (1 - q / βG) / (q + γ))) := by
    rw [show q + γ = γ + q by ring]
    exact ((tendsto_const_nhds.sub hG_tendsto).const_mul γ).div_const (γ + q)
  have hB_tendsto : Tendsto B (𝓝[>] 0) (𝓝 (γ * (1 - q / βG) / (q + γ))) :=
    hB_lim.congr' hB_ev.symm
  have hA_tendsto : Tendsto (fun ε ↦ 1 - G ε - B ε) (𝓝[>] 0)
      (𝓝 (q * (1 - q / βG) / (q + γ))) := by
    have hlim : Tendsto (fun ε ↦ 1 - G ε - B ε) (𝓝[>] 0)
        (𝓝 (1 - q / βG - γ * (1 - q / βG) / (q + γ))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hG_tendsto).sub hB_tendsto
    have heq : 1 - q / βG - γ * (1 - q / βG) / (q + γ) = q * (1 - q / βG) / (q + γ) := by
      field_simp [(by linarith : q + γ ≠ 0)]; ring
    rwa [heq] at hlim
  exact ⟨hG_tendsto, hB_tendsto, hA_tendsto⟩

/-! ### 3. Theorem 1: Stability of the GBA Steady State in the `F = 0` Subspace -/

/-- `2 × 2` Jacobian matrix `\mathbf{J}(F = 0, G, B)` of `gbaField2` (Theorem 1, Eqs.
`L404-406`). -/
def gbaJacobian (γ q βG ΦG ΦG' G B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-γ - ΦG' * G - ΦG - βG * B, -γ - βG * G],
              ![ΦG' * G + ΦG + βG * B, -q + βG * G]]

theorem gbaJacobian_def (γ q βG ΦG ΦG' G B : ℝ) :
    gbaJacobian γ q βG ΦG ΦG' G B =
      Matrix.of ![![-γ - ΦG' * G - ΦG - βG * B, -γ - βG * G],
                  ![ΦG' * G + ΦG + βG * B, -q + βG * G]] := by
  simp [gbaJacobian]

@[simp] theorem gbaJacobian_zero_zero (γ q βG ΦG ΦG' G B : ℝ) :
    gbaJacobian γ q βG ΦG ΦG' G B 0 0 = -γ - ΦG' * G - ΦG - βG * B := by
  simp [gbaJacobian]

@[simp] theorem gbaJacobian_zero_one (γ q βG ΦG ΦG' G B : ℝ) :
    gbaJacobian γ q βG ΦG ΦG' G B 0 1 = -γ - βG * G := by
  simp [gbaJacobian]

@[simp] theorem gbaJacobian_one_zero (γ q βG ΦG ΦG' G B : ℝ) :
    gbaJacobian γ q βG ΦG ΦG' G B 1 0 = ΦG' * G + ΦG + βG * B := by
  simp [gbaJacobian]

@[simp] theorem gbaJacobian_one_one (γ q βG ΦG ΦG' G B : ℝ) :
    gbaJacobian γ q βG ΦG ΦG' G B 1 1 = -q + βG * G := by
  simp [gbaJacobian]

/-- Fréchet derivative of `gbaField2 γ q βG ΦG` at `![G, B]` when `HasDerivAt ΦG ΦG' G`. -/
theorem hasFDerivAt_gbaField2 (γ q βG G B : ℝ) {ΦG : ℝ → ℝ} {ΦG' : ℝ}
    (hΦ : HasDerivAt ΦG ΦG' G) :
    HasFDerivAt (gbaField2 γ q βG ΦG)
      (LinearMap.toContinuousLinearMap (gbaJacobian γ q βG (ΦG G) ΦG' G B).mulVecLin)
      ![G, B] := by
  let x₀ : Fin 2 → ℝ := ![G, B]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p0 x₀ := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p1 x₀ := p1.hasFDerivAt
  have hΦ_comp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ ΦG (y 0)) (ΦG' • p0) x₀ := by
    simpa [Function.comp_def] using hΦ.comp_hasFDerivAt x₀ hp0
  have hΦy : HasFDerivAt (fun y : Fin 2 → ℝ ↦ ΦG (y 0) * y 0)
      (ΦG G • p0 + G • (ΦG' • p0)) x₀ := by
    have hmul : HasFDerivAt (fun y : Fin 2 → ℝ ↦ ΦG (y 0) * y 0)
        (ΦG (x₀ 0) • p0 + x₀ 0 • (ΦG' • p0)) x₀ := hΦ_comp.mul hp0
    simpa [x₀, add_comm] using hmul
  have hβy : HasFDerivAt (fun y : Fin 2 → ℝ ↦ βG * y 1 * y 0)
      ((βG * B) • p0 + G • (βG • p1)) x₀ := by
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ βG * y 1) (βG • p1) x₀ := hp1.const_mul βG
    have hmul : HasFDerivAt (fun y : Fin 2 → ℝ ↦ βG * y 1 * y 0)
        ((βG * x₀ 1) • p0 + x₀ 0 • (βG • p1)) x₀ := h1.mul hp0
    simpa [x₀, add_comm] using hmul
  have hf0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ gbaField2 γ q βG ΦG y 0)
      ((γ • (-(p0 + p1)) - (ΦG G • p0 + G • (ΦG' • p0))) -
        ((βG * B) • p0 + G • (βG • p1))) x₀ := by
    have hrem : HasFDerivAt (fun y : Fin 2 → ℝ ↦ γ * (1 - y 0 - y 1)) (γ • (-(p0 + p1))) x₀ := by
      have hsub := ((hasFDerivAt_const (1 : ℝ) x₀).sub hp0).sub hp1
      have hmul := hsub.const_mul γ
      exact hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
    have hdiff : HasFDerivAt (fun y : Fin 2 → ℝ ↦ γ * (1 - y 0 - y 1) - ΦG (y 0) * y 0 -
          βG * y 1 * y 0)
        ((γ • (-(p0 + p1)) - (ΦG G • p0 + G • (ΦG' • p0))) -
          ((βG * B) • p0 + G • (βG • p1))) x₀ := (hrem.sub hΦy).sub hβy
    simpa [gbaField2_zero] using hdiff
  have hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ gbaField2 γ q βG ΦG y 1)
      ((ΦG G • p0 + G • (ΦG' • p0)) + ((βG * B) • p0 + G • (βG • p1)) - q • p1) x₀ := by
    have hcomb : HasFDerivAt (fun y : Fin 2 → ℝ ↦ ΦG (y 0) * y 0 + βG * y 1 * y 0 - q * y 1)
        ((ΦG G • p0 + G • (ΦG' • p0)) + ((βG * B) • p0 + G • (βG • p1)) - q • p1) x₀ :=
      (hΦy.add hβy).sub (hp1.const_mul q)
    have hfun : (fun y : Fin 2 → ℝ ↦ ΦG (y 0) * y 0 + βG * y 1 * y 0 - q * y 1) =
        fun y : Fin 2 → ℝ ↦ gbaField2 γ q βG ΦG y 1 := by
      ext y; simp [gbaField2_one]; ring
    rwa [hfun] at hcomb
  let L0 := (γ • (-(p0 + p1)) - (ΦG G • p0 + G • (ΦG' • p0))) -
      ((βG * B) • p0 + G • (βG • p1))
  let L1 := (ΦG G • p0 + G • (ΦG' • p0)) + ((βG * B) • p0 + G • (βG • p1)) - q • p1
  have hpi : HasFDerivAt (fun y i ↦ gbaField2 γ q βG ΦG y i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L0 else L1) ![G, B] := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [L0] using hf0
    · simpa [L1] using hf1
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; fin_cases i
  · simp [L0, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [L1, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Strictly negative trace of `gbaJacobian` for `G < q / βG` (Theorem 1, `L408-409`). -/
theorem gbaJacobian_trace_neg {γ q βG ΦG ΦG' G B : ℝ}
    (hγ : 0 < γ) (hβG : 0 < βG) (hΦG : 0 ≤ ΦG) (hΦG' : 0 ≤ ΦG') (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hGqβ : G < q / βG) :
    (gbaJacobian γ q βG ΦG ΦG' G B).trace < 0 := by
  rw [Matrix.trace_fin_two, gbaJacobian_zero_zero, gbaJacobian_one_one]
  have hβGq : βG * G < q := by linarith [(lt_div_iff₀' hβG).mp hGqβ]
  nlinarith

/-- **Exact determinant identity for `gbaJacobian` at a GBA steady state (Theorem 1, `L410`)**:
`\det \mathbf{J}_{F=0}(\overline{G}, \overline{B}) = (γ + q) \overline{G}
(\Phi_G'(\overline{G}) - \mathcal{F}'(\overline{G}))`. -/
theorem gbaJacobian_det_eq {γ q βG ΦG' G B : ℝ} {ΦG : ℝ → ℝ}
    (hγq : γ + q ≠ 0) (hq : q ≠ 0) (hG : G ≠ 0)
    (hF : gbaEquilibriumCurveF γ q βG G = ΦG G)
    (hB : B = γ * (1 - G) / (γ + q)) :
    (gbaJacobian γ q βG (ΦG G) ΦG' G B).det =
      (γ + q) * G * (ΦG' - (γ * q / (γ + q)) * (βG / q - 1 / G ^ 2)) := by
  rw [Matrix.det_fin_two, gbaJacobian_zero_zero, gbaJacobian_zero_one,
    gbaJacobian_one_zero, gbaJacobian_one_one, ← hF, gbaEquilibriumCurveF_apply, hB]
  field_simp [hγq, hq, hG]
  ring

/-- Strictly positive determinant of `gbaJacobian` at any GBA steady state with `0 ≤ ΦG'`
(Theorem 1, `L410-413`). -/
theorem gbaJacobian_det_pos {γ q βG ΦG' G B : ℝ} {ΦG : ℝ → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG) (hΦG' : 0 ≤ ΦG')
    (hG_Ioo : G ∈ Ioo 0 (min (q / βG) 1))
    (hF : gbaEquilibriumCurveF γ q βG G = ΦG G)
    (hB : B = γ * (1 - G) / (γ + q)) :
    0 < (gbaJacobian γ q βG (ΦG G) ΦG' G B).det := by
  have hγq : 0 < γ + q := by linarith
  rw [gbaJacobian_det_eq hγq.ne' hq.ne' hG_Ioo.1.ne' hF hB]
  have hG_lt_qβ : G < q / βG := hG_Ioo.2.trans_le (min_le_left _ _)
  have hG_lt1 : G < 1 := hG_Ioo.2.trans_le (min_le_right _ _)
  have hsq : G ^ 2 < q / βG := by
    calc G ^ 2 = G * G := sq G
      _ < (q / βG) * 1 := mul_lt_mul hG_lt_qβ hG_lt1.le hG_Ioo.1 (by positivity)
      _ = q / βG := mul_one _
  have hinv_gt : βG / q < 1 / G ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hG_Ioo.1)]
    have h1 : βG / q * G ^ 2 < βG / q * (q / βG) :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    have h2 : βG / q * (q / βG) = 1 := by field_simp [hq.ne', hβG.ne']
    linarith
  have hF'_neg : (γ * q / (γ + q)) * (βG / q - 1 / G ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hinv_gt)
  exact mul_pos (mul_pos hγq hG_Ioo.1) (by linarith)

/-- `gbaJacobian` is Hurwitz stable at any GBA steady state with `0 ≤ ΦG'`. -/
theorem isHurwitzStable_gbaJacobian {γ q βG ΦG' G B : ℝ} {ΦG : ℝ → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG) (hΦG : 0 ≤ ΦG G) (hΦG' : 0 ≤ ΦG')
    (hG_Ioo : G ∈ Ioo 0 (min (q / βG) 1)) (hB_nonneg : 0 ≤ B)
    (hF : gbaEquilibriumCurveF γ q βG G = ΦG G)
    (hB : B = γ * (1 - G) / (γ + q)) :
    (gbaJacobian γ q βG (ΦG G) ΦG' G B).IsHurwitzStable :=
  (Matrix.isHurwitzStable_fin_two_iff _).mpr
    ⟨gbaJacobian_trace_neg hγ hβG hΦG hΦG' hG_Ioo.1.le hB_nonneg
       (hG_Ioo.2.trans_le (min_le_left _ _)),
     gbaJacobian_det_pos hγ hq hβG hΦG' hG_Ioo hF hB⟩

/-- **Theorem 1 (local asymptotic stability in `F = 0`)**: for any positive `γ, q, βG` and any
flammability function `ΦG` positive on `(0, 1]` and differentiable at `\overline{G}` with
`\Phi_G'(\overline{G}) \ge 0`, the unique GBA steady state `(\overline{G}, \overline{B})` in
`gbaTriangle` is locally asymptotically stable for `gbaField2 γ q βG ΦG`. -/
theorem isLocallyAsymptoticallyStable_gbaSteadyState {γ q βG G B : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    {ΦG : ℝ → ℝ} {ΦG' : ℝ}
    (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g)
    (hΦ_deriv : HasDerivAt ΦG ΦG' G) (hΦ'_nonneg : 0 ≤ ΦG')
    (hx_tri : ![G, B] ∈ gbaTriangle) (hx_eq : gbaField2 γ q βG ΦG ![G, B] = 0) :
    ODE.IsLocallyAsymptoticallyStable (gbaField2 γ q βG ΦG) ![G, B] := by
  obtain ⟨hG_Ioo, hB_pos, -, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG hΦ_pos hx_tri hx_eq
  obtain ⟨_, hF, hB⟩ :=
    (gbaField2_eq_zero_iff hγ hq hG_Ioo.1.le).mp hx_eq
  have hΦG_nonneg : 0 ≤ ΦG G :=
    (hΦ_pos G ⟨hG_Ioo.1, (hG_Ioo.2.trans_le (min_le_right _ _)).le⟩).le
  have hJ := isHurwitzStable_gbaJacobian hγ hq hβG hΦG_nonneg hΦ'_nonneg hG_Ioo hB_pos.le hF hB
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff _).mp hJ
  exact ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
    hx_eq (hasFDerivAt_gbaField2 γ q βG G B hΦ_deriv) htr hdet

/-- **Theorem 1 (local exponential attraction in `F = 0`)**: under the hypotheses of
`isLocallyAsymptoticallyStable_gbaSteadyState`, trajectories of `gbaField2 γ q βG ΦG` starting
sufficiently close to `(\overline{G}, \overline{B})` decay exponentially to
`(\overline{G}, \overline{B})`. -/
theorem exists_ball_localExpDecay_gbaSteadyState {γ q βG G B r : ℝ} (hr : 0 < r)
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    {ΦG : ℝ → ℝ} {ΦG' : ℝ}
    (hΦ_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g)
    (hΦ_deriv : HasDerivAt ΦG ΦG' G) (hΦ'_nonneg : 0 ≤ ΦG')
    (hx_tri : ![G, B] ∈ gbaTriangle) (hx_eq : gbaField2 γ q βG ΦG ![G, B] = 0) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (gbaField2 γ q βG ΦG (x t)) (Ici 0) t) →
        ‖x 0 - ![G, B]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![G, B]‖ < r ∧
          ‖x t - ![G, B]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![G, B]‖ := by
  obtain ⟨hG_Ioo, hB_pos, -, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG hΦ_pos hx_tri hx_eq
  obtain ⟨_, hF, hB⟩ :=
    (gbaField2_eq_zero_iff hγ hq hG_Ioo.1.le).mp hx_eq
  have hΦG_nonneg : 0 ≤ ΦG G :=
    (hΦ_pos G ⟨hG_Ioo.1, (hG_Ioo.2.trans_le (min_le_right _ _)).le⟩).le
  have hJ := isHurwitzStable_gbaJacobian hγ hq hβG hΦG_nonneg hΦ'_nonneg hG_Ioo hB_pos.le hF hB
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable
    hr hx_eq (hasFDerivAt_gbaField2 γ q βG G B hΦ_deriv) hJ

/-- **Theorem 1 (sigmoidal flammability instantiation)**: for `0 < γ`, `0 < q`, `0 < βG`,
`0 ≤ g₀ < g₁`, and `0 < sG`, the unique GBA steady state in `gbaTriangle` for
`sigmoidFlammability g₀ g₁ θG sG` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_gbaSteadyState_sigmoid {γ q βG g₀ g₁ θG sG G B : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG) (hg₀ : 0 ≤ g₀) (hg : g₀ < g₁) (hsG : 0 < sG)
    (hx_tri : ![G, B] ∈ gbaTriangle)
    (hx_eq : gbaField2 γ q βG (sigmoidFlammability g₀ g₁ θG sG) ![G, B] = 0) :
    ODE.IsLocallyAsymptoticallyStable (gbaField2 γ q βG (sigmoidFlammability g₀ g₁ θG sG))
      ![G, B] := by
  have hΦ'_nonneg :
      0 ≤ (g₁ - g₀) / sG * Real.exp (-(G - θG) / sG) /
        (1 + Real.exp (-(G - θG) / sG)) ^ 2 := by
    have : 0 ≤ g₁ - g₀ := sub_nonneg.mpr hg.le
    positivity
  exact isLocallyAsymptoticallyStable_gbaSteadyState hγ hq hβG
    (fun g _ ↦ sigmoidFlammability_pos_of_lt hg₀ hg θG sG g)
    (hasDerivAt_sigmoidFlammability g₀ g₁ θG hsG.ne' G) hΦ'_nonneg hx_tri hx_eq

end Papers.arxiv_2505_01149
