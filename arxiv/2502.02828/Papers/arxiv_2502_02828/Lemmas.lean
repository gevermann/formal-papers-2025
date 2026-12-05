module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqing Hou, Qihan Wang, Boyong Long,
   "Several generalized Bohr-type inequalities with two parameters", arXiv:2502.02828,
   https://arxiv.org/abs/2502.02828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.AutomorphismIsometry
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Preliminary Lemmas for Generalized Two-Parameter Bohr-Type Inequalities

This module formalizes under standard Lean axioms the analytic and algebraic lemmas of
Section 2 of Wanqing Hou, Qihan Wang, and Boyong Long, *Several generalized Bohr-type
inequalities with two parameters* (`arXiv:2502.02828`), including the full equality rigidity
in the Schwarz--Pick lemma, Wiener's coefficient bound, a sharpened and corrected treatment
of the auxiliary monotonicity function $\Phi(x) = x^p + A(1 - x^2)$, the Dai--Pan
higher-order Schwarz--Pick inequality, elementary mean-value inequalities for real powers,
and the algebraic comparison of the two quadratic roots $r_{1,t}$ and $r_{2,t}$ across the
unique root $t_* \in (0, 1)$ of $t^4 - 8t^3 + 7t^2 + 4t - 4 = 0$.

## Main declarations

- `Papers.arxiv_2502_02828.IsDiskAutomorphism`,
  `Papers.arxiv_2502_02828.schwarzPick_pseudoHyperbolic_le`,
  `Papers.arxiv_2502_02828.schwarzPick_pseudoHyperbolic_eq_iff`,
  `Papers.arxiv_2502_02828.schwarzPick_deriv_le`,
  `Papers.arxiv_2502_02828.schwarzPick_deriv_eq_iff`,
  `Papers.arxiv_2502_02828.schwarzPick_exists_deriv_eq_iff`.
- `Papers.arxiv_2502_02828.wiener_taylorCoeffZero_le`.
- `Papers.arxiv_2502_02828.phiAux`,
  `Papers.arxiv_2502_02828.not_deriv_phiAux_pos_boundary`,
  `Papers.arxiv_2502_02828.deriv_phiAux_two_one_eq_zero`,
  `Papers.arxiv_2502_02828.deriv_phiAux_zero_eq_zero_of_one_lt`,
  `Papers.arxiv_2502_02828.deriv_phiAux_pos`,
  `Papers.arxiv_2502_02828.strictMonoOn_phiAux`,
  `Papers.arxiv_2502_02828.monotoneOn_phiAux`,
  `Papers.arxiv_2502_02828.monotoneOn_phiAux_of_nonneg`.
- `Papers.arxiv_2502_02828.daiPan_iteratedDeriv_le`,
  `Papers.arxiv_2502_02828.daiPan_iteratedDeriv_div_factorial_le`.
- `Papers.arxiv_2502_02828.rpow_sub_rpow_ge_right`,
  `Papers.arxiv_2502_02828.rpow_sub_rpow_ge_left`.
- `Papers.arxiv_2502_02828.lemma26Poly`,
  `Papers.arxiv_2502_02828.existsUnique_root_lemma26Poly`,
  `Papers.arxiv_2502_02828.tStar`,
  `Papers.arxiv_2502_02828.r₁`,
  `Papers.arxiv_2502_02828.r₂`,
  `Papers.arxiv_2502_02828.r₁_lt_r₂_of_lt_tStar`,
  `Papers.arxiv_2502_02828.r₂_lt_r₁_of_tStar_lt`,
  `Papers.arxiv_2502_02828.r₁_eq_r₂_tStar`.

## Source correspondence

In `main.tex` (Section 2, lines 135--211):

- Lemma 2.1 (Schwarz--Pick lemma, lines 138--144): `IsDiskAutomorphism`,
  `schwarzPick_pseudoHyperbolic_le`, `schwarzPick_norm_sub_div_le`,
  `schwarzPick_pseudoHyperbolic_eq_iff`, `schwarzPick_norm_sub_div_eq_iff`,
  `schwarzPick_deriv_le`, `schwarzPick_deriv_eq_iff`, `schwarzPick_exists_deriv_eq_iff`,
  `schwarzPick_norm_le`.
- Lemma 2.2 (`\label{lemma2.2}`, line 145): `wiener_taylorCoeffZero_le`.
- Lemma 2.3 (`\label{lemma2.3}`, lines 147--153): `phiAux`, `hasDerivAt_phiAux`,
  `deriv_phiAux_pos`, `strictMonoOn_phiAux`, `monotoneOn_phiAux`, and counterexamples
  `not_deriv_phiAux_pos_boundary`, `deriv_phiAux_two_one_eq_zero`,
  `deriv_phiAux_zero_eq_zero_of_one_lt`.
- Lemma 2.4 (`\label{lemma2.4}`, line 156): `daiPan_iteratedDeriv_le`,
  `daiPan_iteratedDeriv_div_factorial_le`.
- Lemma 2.5 (`\label{lemma2.5}`, lines 160--188): `rpow_sub_rpow_ge_right`,
  `rpow_sub_rpow_ge_left`.
- Lemma 2.6 (`\label{lemma2.6}`, lines 191--211): `lemma26Poly`, `lemma26Poly_def`,
  `existsUnique_root_lemma26Poly`, `tStar`, `tStar_mem_Ioo`, `lemma26Poly_tStar`,
  `tStar_unique`, `r₁`, `r₁_def`, `r₂`, `r₂_def`, `r₁_mem_Ioo`, `r₂_mem_Ioo`, `r₁_root`,
  `r₂_root`, `r₁_lt_r₂_of_lt_tStar`, `r₂_lt_r₁_of_tStar_lt`, `r₁_eq_r₂_tStar`.

## Formalization Notes

In `arXiv:2502.02828` (Section 2, Lemma 2.3, lines 147--153), the source states that
$\Phi'(x) > 0$ for $\Phi(x) = x^p + A(1 - x^2)$ for all $p \in (0, 2]$, $A \in (0, p/2]$,
and $x \in [0, 1)$. Strict positivity of the derivative fails at two boundary regimes
satisfying every stated hypothesis:

1. When $(p, A) = (2, 1)$, $\Phi(x) = x^2 + (1 - x^2) = 1$ is constant, so $\Phi'(x) = 0$
   for every $x \in [0, 1)$ (`deriv_phiAux_two_one_eq_zero`).
2. When $p \in (1, 2]$ and $x = 0$, $\Phi$ is differentiable at $0$ with $\Phi'(0) = 0$
   even when $p < 2$ and $A < p/2$ (`deriv_phiAux_zero_eq_zero_of_one_lt`,
   `not_deriv_phiAux_pos_at_zero`).

The sharp repaired statements hold without exception: $\Phi'(x) > 0$ on $x \in (0, 1)$
whenever $p < 2$ or $A < p/2$ (`deriv_phiAux_pos`), and $\Phi$ is monotone nondecreasing on
$[0, 1]$ for all $p \in (0, 2]$ and $A \in [0, p/2]$ (`monotoneOn_phiAux`,
`monotoneOn_phiAux_of_nonneg`), which is all that subsequent main results require.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2502_02828

/-! ### Strict disk self-maps and disk automorphisms -/

section DiskMaps

/-- A function satisfying `‖f z‖ < 1` on `Metric.ball (0 : ℂ) 1` maps `Metric.ball (0 : ℂ) 1`
into itself. -/
theorem mapsTo_ball_of_forall_norm_lt_one {f : ℂ → ℂ}
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1) :
    Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (hlt _ hz)

/-- A self-map of `Metric.ball (0 : ℂ) 1` satisfies `‖f z‖ < 1` for all `z ∈ Metric.ball 0 1`. -/
theorem forall_norm_lt_one_of_mapsTo_ball {f : ℂ → ℂ}
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1 :=
  fun _ hz ↦ mem_ball_zero_iff.mp (hmaps hz)

/-- Every holomorphic function on `Metric.ball (0 : ℂ) 1` with `‖f z‖ < 1` throughout the disk
belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_of_forall_norm_lt_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1) : Complex.IsDiskSchur f :=
  Complex.isDiskSchur_iff.mpr ⟨hf, fun _ hz ↦ (hlt _ hz).le⟩

/-- Every holomorphic self-map of `Metric.ball (0 : ℂ) 1` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_of_mapsTo_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) : Complex.IsDiskSchur f :=
  isDiskSchur_of_forall_norm_lt_one hf (forall_norm_lt_one_of_mapsTo_ball hmaps)

/-- A map `φ : ℂ → ℂ` is a disk automorphism (Möbius self-transformation of the open unit disk)
if its restriction to `Complex.UnitDisc` agrees with a standard automorphism
`ζ ↦ u * (ζ - a) / (1 - conj a * ζ)` for some `u : Circle` and `a : Complex.UnitDisc`. -/
def IsDiskAutomorphism (φ : ℂ → ℂ) : Prop :=
  ∃ (u : Circle) (a : Complex.UnitDisc),
    ∀ ζ : Complex.UnitDisc, φ ζ = (TauCeti.unitDiscStandardAutomorphismEquiv u a ζ : ℂ)

/-- Explicit formula for `IsDiskAutomorphism`. -/
theorem isDiskAutomorphism_def (φ : ℂ → ℂ) :
    IsDiskAutomorphism φ ↔
      ∃ (u : Circle) (a : Complex.UnitDisc),
        ∀ ζ : Complex.UnitDisc, φ ζ = (TauCeti.unitDiscStandardAutomorphismEquiv u a ζ : ℂ) := by
  rfl

/-- Definitional characterization of `IsDiskAutomorphism`. -/
@[simp, grind =] theorem isDiskAutomorphism_iff {φ : ℂ → ℂ} :
    IsDiskAutomorphism φ ↔
      ∃ (u : Circle) (a : Complex.UnitDisc),
        ∀ ζ : Complex.UnitDisc, φ ζ = (TauCeti.unitDiscStandardAutomorphismEquiv u a ζ : ℂ) := by
  rfl

/-- Characterization of `IsDiskAutomorphism` as agreement on `Metric.ball (0 : ℂ) 1` with the
explicit Möbius formula `ζ ↦ u * ((ζ - a) / (1 - conj a * ζ))`. -/
theorem isDiskAutomorphism_iff_exists_eqOn {φ : ℂ → ℂ} :
    IsDiskAutomorphism φ ↔
      ∃ (u : Circle) (a : Complex.UnitDisc),
        Set.EqOn φ (fun ζ : ℂ ↦
          (u : ℂ) * ((ζ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ζ))) (Metric.ball 0 1) := by
  constructor
  · rintro ⟨u, a, hφ⟩
    refine ⟨u, a, fun ζ hζ ↦ ?_⟩
    let ζ' : Complex.UnitDisc := Complex.UnitDisc.mk ζ (mem_ball_zero_iff.mp hζ)
    simpa [ζ', TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hφ ζ'
  · rintro ⟨u, a, hEq⟩
    refine ⟨u, a, fun ζ ↦ ?_⟩
    have hζ : (ζ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ζ.norm_lt_one
    simpa [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hEq hζ

/-- Positive witness: the identity map is a disk automorphism. -/
theorem isDiskAutomorphism_id : IsDiskAutomorphism id := by
  rw [isDiskAutomorphism_iff_exists_eqOn]
  refine ⟨1, 0, fun ζ _ ↦ ?_⟩
  simp

/-- Positive nontrivial witness: for every `a ∈ (-1, 1)`, the real-parameter Möbius map
`Complex.diskMoebiusAdd a` is a disk automorphism. -/
theorem isDiskAutomorphism_diskMoebiusAdd {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    IsDiskAutomorphism (Complex.diskMoebiusAdd a) := by
  have ha_norm : ‖(-(a : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨ha.1, ha.2⟩
  rw [isDiskAutomorphism_iff_exists_eqOn]
  refine ⟨1, Complex.UnitDisc.mk (-(a : ℂ)) ha_norm, fun ζ _ ↦ ?_⟩
  simp [Complex.diskMoebiusAdd_apply, add_comm]

/-- Positive nontrivial witness: for every `a ∈ (-1, 1)`, the real-parameter Möbius map
`Complex.diskMoebiusSub a` is a disk automorphism. -/
theorem isDiskAutomorphism_diskMoebiusSub {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    IsDiskAutomorphism (Complex.diskMoebiusSub a) := by
  have ha_norm : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨ha.1, ha.2⟩
  rw [isDiskAutomorphism_iff_exists_eqOn]
  refine ⟨⟨(-1 : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    Complex.UnitDisc.mk (a : ℂ) ha_norm, fun ζ _ ↦ ?_⟩
  simp only [Complex.diskMoebiusSub_apply, Complex.UnitDisc.coe_mk, Complex.conj_ofReal]
  ring

/-- Negative non-tautology witness: the constant zero map is not a disk automorphism. -/
theorem not_isDiskAutomorphism_const_zero : ¬ IsDiskAutomorphism (fun _ : ℂ ↦ 0) := by
  rintro ⟨u, a, h⟩
  let z₀ : Complex.UnitDisc := 0
  let z₁ : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num)
  have h₀ : TauCeti.unitDiscStandardAutomorphismEquiv u a z₀ = 0 :=
    Subtype.ext (h z₀).symm
  have h₁ : TauCeti.unitDiscStandardAutomorphismEquiv u a z₁ = 0 :=
    Subtype.ext (h z₁).symm
  have ha₀ : z₀ = a := (TauCeti.unitDiscStandardAutomorphismEquiv_eq_zero_iff u a z₀).mp h₀
  have ha₁ : z₁ = a := (TauCeti.unitDiscStandardAutomorphismEquiv_eq_zero_iff u a z₁).mp h₁
  have h01 : (z₀ : ℂ) = (z₁ : ℂ) := congrArg Subtype.val (ha₀.trans ha₁.symm)
  simp [z₀, z₁] at h01

end DiskMaps

/-! ### Schwarz--Pick lemma and equality rigidity -/

section SchwarzPick

private lemma pseudoHyperbolicExpr_eq_norm_sub_div_conj_left (z₁ z₂ : ℂ) :
    TauCeti.pseudoHyperbolicExpr z₁ z₂ =
      ‖z₁ - z₂‖ / ‖1 - starRingEnd ℂ z₁ * z₂‖ := by
  rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    norm_sub_rev]

/-- **Schwarz--Pick contraction (pseudo-hyperbolic form)**: a holomorphic map `φ` on
`Metric.ball (0 : ℂ) 1` with `‖φ z‖ < 1` contracts `TauCeti.pseudoHyperbolicExpr`. -/
theorem schwarzPick_pseudoHyperbolic_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr (φ z₁) (φ z₂) ≤ TauCeti.pseudoHyperbolicExpr z₁ z₂ :=
  TauCeti.pseudoHyperbolicExpr_map_le hφ (mapsTo_ball_of_forall_norm_lt_one hlt) hz₁ hz₂

/-- **Schwarz--Pick contraction (explicit quotient form)**: for `z₁, z₂ ∈ Metric.ball (0 : ℂ) 1`,
`‖φ z₁ - φ z₂‖ / ‖1 - conj (φ z₁) * φ z₂‖ ≤ ‖z₁ - z₂‖ / ‖1 - conj z₁ * z₂‖`. -/
theorem schwarzPick_norm_sub_div_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z₁ - φ z₂‖ / ‖1 - starRingEnd ℂ (φ z₁) * φ z₂‖ ≤
      ‖z₁ - z₂‖ / ‖1 - starRingEnd ℂ z₁ * z₂‖ := by
  rw [← pseudoHyperbolicExpr_eq_norm_sub_div_conj_left,
    ← pseudoHyperbolicExpr_eq_norm_sub_div_conj_left]
  exact schwarzPick_pseudoHyperbolic_le hφ hlt hz₁ hz₂

open TauCeti in
/-- **Schwarz--Pick equality rigidity (pseudo-hyperbolic form)**: for distinct
`z₁, z₂ ∈ Metric.ball (0 : ℂ) 1`, equality holds in the Schwarz--Pick contraction if and only if
`φ` is a disk automorphism. -/
theorem schwarzPick_pseudoHyperbolic_eq_iff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1)
    (hne : z₁ ≠ z₂) :
    TauCeti.pseudoHyperbolicExpr (φ z₁) (φ z₂) = TauCeti.pseudoHyperbolicExpr z₁ z₂ ↔
      IsDiskAutomorphism φ := by
  constructor
  · intro heq
    exact
      exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_pseudoHyperbolicExpr_map_eq
        hφ (mapsTo_ball_of_forall_norm_lt_one hlt) hz₁ hz₂ hne heq
  · rintro ⟨u, a, hfa⟩
    let w₁ : Complex.UnitDisc := Complex.UnitDisc.mk z₁ (mem_ball_zero_iff.mp hz₁)
    let w₂ : Complex.UnitDisc := Complex.UnitDisc.mk z₂ (mem_ball_zero_iff.mp hz₂)
    have h1 : φ z₁ = (TauCeti.unitDiscStandardAutomorphismEquiv u a w₁ : ℂ) := hfa w₁
    have h2 : φ z₂ = (TauCeti.unitDiscStandardAutomorphismEquiv u a w₂ : ℂ) := hfa w₂
    rw [h1, h2]
    exact TauCeti.pseudoHyperbolicExpr_unitDiscStandardAutomorphismEquiv u a w₁ w₂

/-- **Schwarz--Pick equality rigidity (explicit quotient form)**: for distinct
`z₁, z₂ ∈ Metric.ball (0 : ℂ) 1`,
`‖φ z₁ - φ z₂‖ / ‖1 - conj (φ z₁) * φ z₂‖ = ‖z₁ - z₂‖ / ‖1 - conj z₁ * z₂‖` if and only if `φ`
is a disk automorphism. -/
theorem schwarzPick_norm_sub_div_eq_iff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1)
    (hne : z₁ ≠ z₂) :
    ‖φ z₁ - φ z₂‖ / ‖1 - starRingEnd ℂ (φ z₁) * φ z₂‖ =
      ‖z₁ - z₂‖ / ‖1 - starRingEnd ℂ z₁ * z₂‖ ↔ IsDiskAutomorphism φ := by
  rw [← pseudoHyperbolicExpr_eq_norm_sub_div_conj_left,
    ← pseudoHyperbolicExpr_eq_norm_sub_div_conj_left]
  exact schwarzPick_pseudoHyperbolic_eq_iff hφ hlt hz₁ hz₂ hne

/-- **Infinitesimal Schwarz--Pick inequality**: for a holomorphic map `φ` on
`Metric.ball (0 : ℂ) 1` with `‖φ z‖ < 1` throughout the disk,
`‖deriv φ z‖ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2)` at every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem schwarzPick_deriv_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv φ z‖ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
  (isDiskSchur_of_forall_norm_lt_one hφ hlt).norm_deriv_le hz

open TauCeti in
/-- **Infinitesimal Schwarz--Pick equality rigidity**: for a holomorphic map `φ` on
`Metric.ball (0 : ℂ) 1` with `‖φ w‖ < 1` throughout the disk and any `z ∈ Metric.ball (0 : ℂ) 1`,
`‖deriv φ z‖ = (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2)` if and only if `φ` is a disk automorphism. -/
theorem schwarzPick_deriv_eq_iff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖φ w‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv φ z‖ = (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) ↔ IsDiskAutomorphism φ := by
  constructor
  · intro heq
    have hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) :=
      mapsTo_ball_of_forall_norm_lt_one hlt
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hfz1 : ‖φ z‖ < 1 := hlt z hz
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
    have hfz_pos : 0 < 1 - ‖φ z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz1
    let g : ℂ → ℂ := TauCeti.schwarzPickConjugate φ z
    obtain ⟨hg_diff, hg_maps, hg0⟩ :=
      TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hφ hmaps hz1
    have hg_maps_cl : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) := by
      intro ξ hξ
      dsimp only [g]
      rw [hg0]
      exact Metric.ball_subset_closedBall (hg_maps hξ)
    have hp_outer : (1 : ℂ) - starRingEnd ℂ (φ z) * φ z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hfz1.le hfz1
    have hφ_at : HasDerivAt φ (deriv φ z) z :=
      (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg0 : ‖deriv g 0‖ = 1 := by
      have hderiv := (TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer hφ_at).deriv
      change deriv g 0 = _ at hderiv
      rw [hderiv, norm_div, norm_mul,
        TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz1.le,
        TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hfz1.le, heq]
      field_simp [hz_pos.ne', hfz_pos.ne']
    have hdslope_eq : ‖dslope g 0 0‖ = 1 / 1 := by
      rw [dslope_same, div_one, hdg0]
    have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_diff hg_maps_cl
      (Metric.mem_ball_self one_pos) hdslope_eq
    have hex_w : ∃ w ∈ Metric.ball (0 : ℂ) 1, w ≠ z := by
      by_cases hz0 : z = 0
      · refine ⟨(1 / 2 : ℂ), ?_, ?_⟩
        · rw [mem_ball_zero_iff]; norm_num
        · rw [hz0]; norm_num
      · exact ⟨0, Metric.mem_ball_self one_pos, Ne.symm hz0⟩
    rcases hex_w with ⟨w, hw, hne⟩
    let ξ : ℂ := (w - z) / (1 - starRingEnd ℂ z * w)
    have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz1 hw
    have hg_ξ : g ξ = (φ w - φ z) / (1 - starRingEnd ℂ (φ z) * φ w) :=
      TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula hz1 (mem_ball_zero_iff.mp hw)
    have hpeq : TauCeti.pseudoHyperbolicExpr (φ w) (φ z) = TauCeti.pseudoHyperbolicExpr w z := by
      have hval := haff hξ_mem
      dsimp only at hval
      rw [hg0, zero_add, sub_zero, smul_eq_mul, dslope_same] at hval
      rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, ← hg_ξ]
      change ‖TauCeti.schwarzPickConjugate φ z ξ‖ = ‖ξ‖
      rw [hval, norm_mul]
      change ‖ξ‖ * ‖deriv g 0‖ = ‖ξ‖
      rw [hdg0, mul_one]
    exact
      exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_pseudoHyperbolicExpr_map_eq
        hφ hmaps hw hz hne hpeq
  · intro hauto
    rw [isDiskAutomorphism_iff_exists_eqOn] at hauto
    rcases hauto with ⟨u, a, hEq⟩
    let ψ : ℂ → ℂ := fun ζ ↦ (u : ℂ) * ((ζ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ζ))
    have hev : φ =ᶠ[𝓝 z] ψ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun _ hζ ↦ hEq hζ
    rw [hev.deriv_eq, hEq hz]
    exact Complex.norm_deriv_eq_of_moebius (Circle.norm_coe u)
      (mem_ball_zero_iff.mpr a.norm_lt_one) hz

/-- **Infinitesimal Schwarz--Pick equality rigidity (existential form)**: equality holds in the
infinitesimal Schwarz--Pick bound at some `z ∈ Metric.ball (0 : ℂ) 1` if and only if `φ` is a
disk automorphism. -/
theorem schwarzPick_exists_deriv_eq_iff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖φ w‖ < 1) :
    (∃ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv φ z‖ = (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ↔
      IsDiskAutomorphism φ := by
  constructor
  · rintro ⟨z, hz, heq⟩
    exact (schwarzPick_deriv_eq_iff hφ hlt hz).mp heq
  · intro hauto
    exact ⟨0, Metric.mem_ball_self one_pos,
      (schwarzPick_deriv_eq_iff hφ hlt (Metric.mem_ball_self one_pos)).mpr hauto⟩

/-- **Pick's modulus bound**: for a holomorphic map `f` on `Metric.ball (0 : ℂ) 1` with
`‖f z‖ < 1` throughout the disk, `‖f z‖ ≤ (‖z‖ + ‖f 0‖) / (1 + ‖f 0‖ * ‖z‖)` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem schwarzPick_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖z‖ + ‖f 0‖) / (1 + ‖f 0‖ * ‖z‖) := by
  simpa [add_comm] using (isDiskSchur_of_forall_norm_lt_one hf hlt).norm_le_add_div_one_add_mul hz

end SchwarzPick

/-! ### Wiener's coefficient inequality -/

section Wiener

/-- **Wiener's coefficient inequality**: for every disk Schur function `f ∈ Complex.IsDiskSchur`
and every `n ≥ 1`, `‖Complex.taylorCoeffZero f n‖ ≤ 1 - ‖Complex.taylorCoeffZero f 0‖ ^ 2`. -/
theorem wiener_taylorCoeffZero_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ 1 - ‖Complex.taylorCoeffZero f 0‖ ^ 2 :=
  hf.norm_taylorCoeffZero_le hn

end Wiener

/-! ### Auxiliary monotonicity function $\Phi(x) = x^p + A(1 - x^2)$ -/

section PhiAux

/-- The auxiliary function $\Phi(x) = x^p + A(1 - x^2)$ for real parameters `p`, `A`. -/
noncomputable def phiAux (p A x : ℝ) : ℝ := x ^ p + A * (1 - x ^ 2)

/-- Explicit function-level formula for `phiAux`. -/
theorem phiAux_def (p A : ℝ) : phiAux p A = fun x : ℝ ↦ x ^ p + A * (1 - x ^ 2) := by rfl

/-- Pointwise evaluation of `phiAux`. -/
@[simp, grind =] theorem phiAux_apply (p A x : ℝ) :
    phiAux p A x = x ^ p + A * (1 - x ^ 2) := by rfl

/-- At `(p, A) = (2, 1)`, `phiAux 2 1` is identically equal to `1`. -/
theorem phiAux_two_one (x : ℝ) : phiAux 2 1 x = 1 := by
  rw [phiAux_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- Derivative of `phiAux p A` at any positive point `0 < x`. -/
theorem hasDerivAt_phiAux {p A x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiAux p A) (p * x ^ (p - 1) - 2 * A * x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := by
    simpa [mul_one] using Real.hasDerivAt_rpow_const (p := p) (x := x) (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ A * (1 - t ^ 2)) (-(2 * A * x)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
      simpa using hsq.const_sub 1
    simpa [mul_assoc, mul_left_comm, mul_comm] using hsub.const_mul A
  rw [phiAux_def, sub_eq_add_neg]
  exact h1.add h2

/-- At `(p, A) = (2, 1)`, `phiAux 2 1` has derivative `0` at every `x : ℝ`. -/
theorem hasDerivAt_phiAux_two_one (x : ℝ) : HasDerivAt (phiAux 2 1) 0 x := by
  have heq : phiAux 2 1 = fun _ : ℝ ↦ (1 : ℝ) := funext phiAux_two_one
  rw [heq]
  exact hasDerivAt_const x 1

/-- Counterexample witness (constant boundary case): `deriv (phiAux 2 1) x = 0` for all `x : ℝ`. -/
theorem deriv_phiAux_two_one_eq_zero (x : ℝ) : deriv (phiAux 2 1) x = 0 :=
  (hasDerivAt_phiAux_two_one x).deriv

/-- When `1 < p`, `phiAux p A` is differentiable at `0` with derivative `0`. -/
theorem hasDerivAt_phiAux_zero_of_one_lt {p A : ℝ} (hp : 1 < p) :
    HasDerivAt (phiAux p A) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p) 0 0 := by
    have h := Real.hasDerivAt_rpow_const (p := p) (x := (0 : ℝ)) (Or.inr hp.le)
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    simpa [Real.zero_rpow hp1] using h
  have h2 : HasDerivAt (fun t : ℝ ↦ A * (1 - t ^ 2)) 0 0 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using (hsq.const_sub 1).const_mul A
  rw [phiAux_def]
  have h := h1.fun_add h2
  rwa [zero_add] at h

/-- Counterexample witness (origin case): when `1 < p`, `deriv (phiAux p A) 0 = 0` for any `A`. -/
theorem deriv_phiAux_zero_eq_zero_of_one_lt {p A : ℝ} (hp : 1 < p) :
    deriv (phiAux p A) 0 = 0 :=
  (hasDerivAt_phiAux_zero_of_one_lt hp).deriv

/-- Counterexample to strict positivity of `deriv (phiAux p A)` on the boundary `(p, A) = (2, 1)`
with `x = 1 / 2 ∈ [0, 1)`. -/
theorem not_deriv_phiAux_pos_boundary :
    ∃ p ∈ Set.Ioc (0 : ℝ) 2, ∃ A ∈ Set.Ioc (0 : ℝ) (p / 2),
      ∃ x ∈ Set.Ico (0 : ℝ) 1, deriv (phiAux p A) x ≤ 0 := by
  refine ⟨2, by norm_num, 1, by norm_num, 1 / 2, by norm_num, ?_⟩
  rw [deriv_phiAux_two_one_eq_zero]

/-- Counterexample to strict positivity of `deriv (phiAux p A)` at `x = 0` even when both
`p < 2` and `A < p / 2`: at `(p, A, x) = (3 / 2, 1 / 2, 0)`, the genuine derivative is `0`. -/
theorem not_deriv_phiAux_pos_at_zero :
    ∃ p ∈ Set.Ioo (0 : ℝ) 2, ∃ A ∈ Set.Ioo (0 : ℝ) (p / 2),
      HasDerivAt (phiAux p A) 0 0 ∧ deriv (phiAux p A) 0 ≤ 0 := by
  refine ⟨3 / 2, by norm_num, 1 / 2, by norm_num,
    hasDerivAt_phiAux_zero_of_one_lt (by norm_num), ?_⟩
  rw [deriv_phiAux_zero_eq_zero_of_one_lt (by norm_num)]

/-- Nonnegativity of `deriv (phiAux p A)` on `(0, 1)` for all `p ∈ (0, 2]` and `A ∈ [0, p / 2]`. -/
theorem deriv_phiAux_nonneg {p A x : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (hA : A ∈ Set.Icc (0 : ℝ) (p / 2)) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ deriv (phiAux p A) x := by
  rw [(hasDerivAt_phiAux hx.1).deriv]
  have hpow : 1 ≤ x ^ (p - 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith [hp.2])
  have hmul : x ^ (p - 1) = x ^ (p - 2) * x := by
    rw [← Real.rpow_add_one hx.1.ne', show p - 2 + 1 = p - 1 by ring]
  rw [hmul]
  have hcoeff : 2 * A ≤ p * x ^ (p - 2) := by nlinarith [hp.1, hA.2, hpow]
  nlinarith [hx.1]

/-- **Repaired strict derivative positivity**: for `p ∈ (0, 2]`, `A ∈ (0, p / 2]` with
`p < 2 ∨ A < p / 2`, and `x ∈ (0, 1)`, the derivative of `phiAux p A` at `x` is strictly
positive. -/
theorem deriv_phiAux_pos {p A x : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (hA : A ∈ Set.Ioc (0 : ℝ) (p / 2)) (hstrict : p < 2 ∨ A < p / 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (phiAux p A) x := by
  rw [(hasDerivAt_phiAux hx.1).deriv]
  have hmul : x ^ (p - 1) = x ^ (p - 2) * x := by
    rw [← Real.rpow_add_one hx.1.ne', show p - 2 + 1 = p - 1 by ring]
  rw [hmul]
  have hcoeff : 2 * A < p * x ^ (p - 2) := by
    rcases hstrict with hp2 | hAp
    · have hpow : 1 < x ^ (p - 2) := by
        have hlt : x ^ (2 - p) < 1 := Real.rpow_lt_one hx.1.le hx.2 (by linarith)
        have hpos : 0 < x ^ (2 - p) := Real.rpow_pos_of_pos hx.1 (2 - p)
        rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hx.1.le]
        exact (one_lt_inv₀ hpos).mpr hlt
      nlinarith [hp.1, hA.2, hpow]
    · have hpow : 1 ≤ x ^ (p - 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith [hp.2])
      nlinarith [hp.1, hAp, hpow]
  nlinarith [hx.1]

private lemma continuousOn_phiAux {p A : ℝ} (hp : 0 < p) :
    ContinuousOn (phiAux p A) (Set.Icc 0 1) := by
  rw [phiAux_def]
  refine (Real.continuous_rpow_const hp.le).continuousOn.add ?_
  exact (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn

/-- **Repaired strict monotonicity**: for `p ∈ (0, 2]` and `A ∈ (0, p / 2]` with
`p < 2 ∨ A < p / 2`, `phiAux p A` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_phiAux {p A : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (hA : A ∈ Set.Ioc (0 : ℝ) (p / 2)) (hstrict : p < 2 ∨ A < p / 2) :
    StrictMonoOn (phiAux p A) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_phiAux hp.1) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_phiAux_pos hp hA hstrict hx

/-- **Uniform monotonicity on `[0, 1]`**: for all `p ∈ (0, 2]` and `A ∈ [0, p / 2]`,
`phiAux p A` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_phiAux_of_nonneg {p A : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (hA : A ∈ Set.Icc (0 : ℝ) (p / 2)) :
    MonotoneOn (phiAux p A) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuousOn_phiAux hp.1) ?_ fun x hx ↦ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_phiAux hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    exact deriv_phiAux_nonneg hp hA hx

/-- **Monotonicity on `[0, 1]`**: for all `p ∈ (0, 2]` and `A ∈ (0, p / 2]`,
`phiAux p A` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_phiAux {p A : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (hA : A ∈ Set.Ioc (0 : ℝ) (p / 2)) :
    MonotoneOn (phiAux p A) (Set.Icc 0 1) :=
  monotoneOn_phiAux_of_nonneg hp ⟨hA.1.le, hA.2⟩

end PhiAux

/-! ### Dai--Pan higher-order Schwarz--Pick inequality -/

section DaiPan

/-- **Dai--Pan higher-order Schwarz--Pick inequality**: for every disk Schur function `f`,
every `k ≥ 1`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv k f z‖ ≤ (1 - ‖f z‖ ^ 2) * k! / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1)`. -/
theorem daiPan_iteratedDeriv_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (1 - ‖f z‖ ^ 2) * (k.factorial : ℝ) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1m : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1p : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
  have hbase := hf.norm_iteratedDeriv_div_factorial_le (Nat.le_add_left 1 m) hz
  rw [div_le_iff₀ hfac, Nat.add_sub_cancel] at hbase
  refine hbase.trans_eq ?_
  rw [Nat.add_sub_cancel]
  have hpow : (1 - ‖z‖ ^ 2) ^ (m + 1) =
      (1 - ‖z‖) ^ m * (1 + ‖z‖) ^ m * (1 - ‖z‖ ^ 2) := by
    rw [pow_succ]
    have hsq : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    rw [hsq, mul_pow, ← hsq]
  rw [hpow]
  field_simp [h1m.ne', h1p.ne', hz2.ne']

/-- **Normalized Dai--Pan higher-order Schwarz--Pick inequality**: for every disk Schur function
`f`, every `k ≥ 1`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv k f z / k!‖ ≤ (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ k * (1 + ‖z‖))`. -/
theorem daiPan_iteratedDeriv_div_factorial_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {k : ℕ}
    (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z / (k.factorial : ℂ)‖ ≤
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ k * (1 + ‖z‖)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hden : (1 - ‖z‖) ^ m * (1 - ‖z‖ ^ 2) = (1 - ‖z‖) ^ (m + 1) * (1 + ‖z‖) := by
    rw [pow_succ]
    ring
  rw [norm_div, Complex.norm_natCast, ← hden]
  simpa only [Nat.add_sub_cancel] using
    hf.norm_iteratedDeriv_div_factorial_le (Nat.le_add_left 1 m) hz

end DaiPan

/-! ### Mean-value inequalities for real powers -/

section RealPowerMVT

/-- Mean-value lower bound for `x ^ α - y ^ α` when `0 < α ≤ 1` and `0 < y ≤ x`:
`α * x ^ (α - 1) * (x - y) ≤ x ^ α - y ^ α`. -/
theorem rpow_sub_rpow_ge_right {x y α : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α * x ^ (α - 1) * (x - y) ≤ x ^ α - y ^ α := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc y x) :=
      (Real.continuous_rpow_const hα0.le).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := hy.trans ht.1
      simpa [mul_one] using Real.hasDerivAt_rpow_const (p := α) (x := t) (Or.inl ht_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) (fun t : ℝ ↦ α * t ^ (α - 1)) hlt hcont hderiv
    have hξ_pos : 0 < ξ := hy.trans hξ.1
    have hpow : x ^ (α - 1) ≤ ξ ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hxy_pos : 0 < x - y := sub_pos.mpr hlt
    have heq : x ^ α - y ^ α = α * ξ ^ (α - 1) * (x - y) := by
      rw [hslope, div_mul_cancel₀ _ hxy_pos.ne']
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hpow hα0.le]

/-- Mean-value lower bound for `x ^ α - y ^ α` when `1 < α` and `0 < y ≤ x`:
`α * y ^ (α - 1) * (x - y) ≤ x ^ α - y ^ α`. -/
theorem rpow_sub_rpow_ge_left {x y α : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hα : 1 < α) :
    α * y ^ (α - 1) * (x - y) ≤ x ^ α - y ^ α := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hα0 : 0 < α := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc y x) :=
      (Real.continuous_rpow_const hα0.le).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := hy.trans ht.1
      simpa [mul_one] using Real.hasDerivAt_rpow_const (p := α) (x := t) (Or.inl ht_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) (fun t : ℝ ↦ α * t ^ (α - 1)) hlt hcont hderiv
    have hpow : y ^ (α - 1) ≤ ξ ^ (α - 1) :=
      Real.rpow_le_rpow hy.le hξ.1.le (by linarith)
    have hxy_pos : 0 < x - y := sub_pos.mpr hlt
    have heq : x ^ α - y ^ α = α * ξ ^ (α - 1) * (x - y) := by
      rw [hslope, div_mul_cancel₀ _ hxy_pos.ne']
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hpow hα0.le]

end RealPowerMVT

/-! ### Comparison of the quadratic roots $r_{1,t}$ and $r_{2,t}$ across $t_*$ -/

section RadiusComparison

/-- The quartic polynomial $h(t) = t^4 - 8t^3 + 7t^2 + 4t - 4$ governing the crossover between
`r₁ t` and `r₂ t` on `(0, 1)`. -/
noncomputable def lemma26Poly (t : ℝ) : ℝ := t ^ 4 - 8 * t ^ 3 + 7 * t ^ 2 + 4 * t - 4

/-- Explicit function-level formula for `lemma26Poly`. -/
theorem lemma26Poly_def :
    lemma26Poly = fun t : ℝ ↦ t ^ 4 - 8 * t ^ 3 + 7 * t ^ 2 + 4 * t - 4 := by rfl

/-- Pointwise evaluation of `lemma26Poly`. -/
@[simp, grind =] theorem lemma26Poly_apply (t : ℝ) :
    lemma26Poly t = t ^ 4 - 8 * t ^ 3 + 7 * t ^ 2 + 4 * t - 4 := by rfl

/-- Exact factorization `lemma26Poly t = (t - 1) * (t ^ 3 - 7 * t ^ 2 + 4)`. -/
theorem lemma26Poly_factor (t : ℝ) :
    lemma26Poly t = (t - 1) * (t ^ 3 - 7 * t ^ 2 + 4) := by
  rw [lemma26Poly_apply]
  ring

private lemma strictAntiOn_cubic :
    StrictAntiOn (fun t : ℝ ↦ t ^ 3 - 7 * t ^ 2 + 4) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hdiff : (t₁ ^ 3 - 7 * t₁ ^ 2 + 4) - (t₂ ^ 3 - 7 * t₂ ^ 2 + 4) =
      (t₂ - t₁) * (7 * (t₁ + t₂) - (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)) := by ring
  have h1 : t₁ ^ 2 ≤ t₁ := by nlinarith [ht₁.1, ht₁.2]
  have h2 : t₂ ^ 2 ≤ t₂ := by nlinarith [ht₂.1, ht₂.2]
  have h12 : t₁ * t₂ ≤ t₁ := by nlinarith [ht₁.1, ht₂.2]
  have hpos2 : 0 < 7 * (t₁ + t₂) - (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) := by
    nlinarith [ht₁.1, hlt, h1, h2, h12]
  have hpos : 0 < (t₂ - t₁) * (7 * (t₁ + t₂) - (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)) :=
    mul_pos (sub_pos.mpr hlt) hpos2
  linarith

/-- There exists a unique real root of `lemma26Poly t = 0` in the open interval `(0, 1)`. -/
theorem existsUnique_root_lemma26Poly :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ lemma26Poly t = 0 := by
  let q : ℝ → ℝ := fun t ↦ t ^ 3 - 7 * t ^ 2 + 4
  have hcont : ContinuousOn q (Set.Icc 0 1) := by
    have hc : Continuous q := by
      dsimp [q]
      fun_prop
    exact hc.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (q 1) (q 0) := by
    dsimp [q]
    norm_num
  obtain ⟨t, ht_icc, hqt⟩ := intermediate_value_Icc' zero_le_one hcont h0_mem
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht_icc.1 with rfl | hpos
    · norm_num [q] at hqt
    · exact hpos
  have ht1 : t < 1 := by
    rcases eq_or_lt_of_le ht_icc.2 with rfl | hlt
    · norm_num [q] at hqt
    · exact hlt
  refine ⟨t, ⟨⟨ht0, ht1⟩, ?_⟩, ?_⟩
  · rw [lemma26Poly_factor]
    dsimp only [q] at hqt
    rw [hqt, mul_zero]
  · intro s ⟨hs_ioo, hs_zero⟩
    rw [lemma26Poly_factor, mul_eq_zero] at hs_zero
    have hqs : q s = 0 := hs_zero.resolve_left (sub_ne_zero.mpr hs_ioo.2.ne)
    exact strictAntiOn_cubic.injOn ⟨hs_ioo.1.le, hs_ioo.2.le⟩ ht_icc (hqs.trans hqt.symm)

/-- The unique root $t_* \in (0, 1)$ of $t^4 - 8t^3 + 7t^2 + 4t - 4 = 0$. -/
noncomputable def tStar : ℝ := existsUnique_root_lemma26Poly.exists.choose

/-- The crossover parameter `tStar` lies in `(0, 1)`. -/
theorem tStar_mem_Ioo : tStar ∈ Set.Ioo (0 : ℝ) 1 :=
  existsUnique_root_lemma26Poly.exists.choose_spec.1

/-- `tStar` is a root of `lemma26Poly`. -/
theorem lemma26Poly_tStar : lemma26Poly tStar = 0 :=
  existsUnique_root_lemma26Poly.exists.choose_spec.2

/-- Uniqueness characterization of `tStar` among roots of `lemma26Poly` in `(0, 1)`. -/
theorem tStar_unique {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : lemma26Poly t = 0) :
    t = tStar :=
  existsUnique_root_lemma26Poly.unique ⟨ht, h⟩ ⟨tStar_mem_Ioo, lemma26Poly_tStar⟩

private lemma cubic_tStar_eq_zero : tStar ^ 3 - 7 * tStar ^ 2 + 4 = 0 := by
  have h := lemma26Poly_tStar
  rw [lemma26Poly_factor, mul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.mpr tStar_mem_Ioo.2.ne)

/-- For `t ∈ (0, tStar)`, `lemma26Poly t < 0`. -/
theorem lemma26Poly_neg_of_lt_tStar {t : ℝ} (ht0 : 0 < t) (ht : t < tStar) :
    lemma26Poly t < 0 := by
  have ht1 : t < 1 := ht.trans tStar_mem_Ioo.2
  have hq : 0 < t ^ 3 - 7 * t ^ 2 + 4 := by
    have hanti := strictAntiOn_cubic ⟨ht0.le, ht1.le⟩
      ⟨tStar_mem_Ioo.1.le, tStar_mem_Ioo.2.le⟩ ht
    linarith [cubic_tStar_eq_zero]
  rw [lemma26Poly_factor]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ht1) hq

/-- For `t ∈ (tStar, 1)`, `0 < lemma26Poly t`. -/
theorem lemma26Poly_pos_of_tStar_lt {t : ℝ} (ht : tStar < t) (ht1 : t < 1) :
    0 < lemma26Poly t := by
  have ht0 : 0 < t := tStar_mem_Ioo.1.trans ht
  have hq : t ^ 3 - 7 * t ^ 2 + 4 < 0 := by
    have hanti := strictAntiOn_cubic ⟨tStar_mem_Ioo.1.le, tStar_mem_Ioo.2.le⟩
      ⟨ht0.le, ht1.le⟩ ht
    linarith [cubic_tStar_eq_zero]
  rw [lemma26Poly_factor]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr ht1) hq

/-- The first radius function $r_{1,t} = (t - 2 + \sqrt{9t^2 - 4t + 4}) / (4t)$. -/
noncomputable def r₁ (t : ℝ) : ℝ := (t - 2 + Real.sqrt (9 * t ^ 2 - 4 * t + 4)) / (4 * t)

/-- Explicit function-level formula for `r₁`. -/
theorem r₁_def : r₁ = fun t : ℝ ↦ (t - 2 + Real.sqrt (9 * t ^ 2 - 4 * t + 4)) / (4 * t) := by rfl

/-- Pointwise evaluation of `r₁`. -/
@[simp, grind =] theorem r₁_apply (t : ℝ) :
    r₁ t = (t - 2 + Real.sqrt (9 * t ^ 2 - 4 * t + 4)) / (4 * t) := by rfl

/-- The second radius function $r_{2,t} = (4 - t - \sqrt{t^2 - 8t + 8}) / 4$. -/
noncomputable def r₂ (t : ℝ) : ℝ := (4 - t - Real.sqrt (t ^ 2 - 8 * t + 8)) / 4

/-- Explicit function-level formula for `r₂`. -/
theorem r₂_def : r₂ = fun t : ℝ ↦ (4 - t - Real.sqrt (t ^ 2 - 8 * t + 8)) / 4 := by rfl

/-- Pointwise evaluation of `r₂`. -/
@[simp, grind =] theorem r₂_apply (t : ℝ) :
    r₂ t = (4 - t - Real.sqrt (t ^ 2 - 8 * t + 8)) / 4 := by rfl

/-- For every `t ∈ (0, 1)`, `0 < r₁ t`. -/
theorem r₁_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < r₁ t := by
  rw [r₁_apply]
  have hden : 0 < 4 * t := by linarith [ht.1]
  rw [div_pos_iff_of_pos_right hden]
  have hdisc : (2 - t) ^ 2 < 9 * t ^ 2 - 4 * t + 4 := by nlinarith [ht.1]
  have hsqrt : 2 - t < Real.sqrt (9 * t ^ 2 - 4 * t + 4) := by
    rw [← Real.sqrt_sq (by linarith [ht.2] : 0 ≤ 2 - t)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith

/-- For every `t ∈ (0, 1)`, `r₁ t < 1 / 2`. -/
theorem r₁_lt_half {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : r₁ t < 1 / 2 := by
  rw [r₁_apply]
  have hden : 0 < 4 * t := by linarith [ht.1]
  rw [div_lt_iff₀ hden]
  have hdisc : 9 * t ^ 2 - 4 * t + 4 < (t + 2) ^ 2 := by nlinarith [ht.1, ht.2]
  have hnn : 0 ≤ 9 * t ^ 2 - 4 * t + 4 := by nlinarith [sq_nonneg (t - 2)]
  have hsqrt : Real.sqrt (9 * t ^ 2 - 4 * t + 4) < t + 2 := by
    rw [← Real.sqrt_sq (by linarith [ht.1] : 0 ≤ t + 2)]
    exact Real.sqrt_lt_sqrt hnn hdisc
  linarith

/-- For every `t ∈ (0, 1)`, `r₁ t ∈ (0, 1 / 2)`. -/
theorem r₁_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : r₁ t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨r₁_pos ht, r₁_lt_half ht⟩

/-- Quadratic equation satisfied by `r₁ t`: `2 * t * (r₁ t) ^ 2 + (2 - t) * (r₁ t) - t = 0` for
all `t ≠ 0`. -/
theorem r₁_root {t : ℝ} (ht : t ≠ 0) :
    2 * t * (r₁ t) ^ 2 + (2 - t) * r₁ t - t = 0 := by
  have hnn : 0 ≤ 9 * t ^ 2 - 4 * t + 4 := by nlinarith [sq_nonneg (t - 2)]
  set s : ℝ := Real.sqrt (9 * t ^ 2 - 4 * t + 4)
  have hsq : s ^ 2 = 9 * t ^ 2 - 4 * t + 4 := Real.sq_sqrt hnn
  rw [r₁_apply]
  change 2 * t * ((t - 2 + s) / (4 * t)) ^ 2 + (2 - t) * ((t - 2 + s) / (4 * t)) - t = 0
  field_simp [ht]
  linear_combination 2 * hsq

/-- For `t ∈ (0, 1)` and `r ∈ [0, r₁ t]`, the quadratic `2 * t * r ^ 2 + (2 - t) * r - t` is
nonpositive. -/
theorem quadL_nonpos_of_le_r₁ {t r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr : r ≤ r₁ t) :
    2 * t * r ^ 2 + (2 - t) * r - t ≤ 0 := by
  have hroot := r₁_root ht.1.ne'
  have hr1_pos : 0 < r₁ t := r₁_pos ht
  have hdiff : (2 * t * (r₁ t) ^ 2 + (2 - t) * r₁ t - t) -
      (2 * t * r ^ 2 + (2 - t) * r - t) =
      (r₁ t - r) * (2 * t * (r₁ t + r) + (2 - t)) := by ring
  have hfac : 0 ≤ (r₁ t - r) * (2 * t * (r₁ t + r) + (2 - t)) :=
    mul_nonneg (sub_nonneg.mpr hr) (by nlinarith [ht.1, ht.2, hr0, hr1_pos])
  linarith

/-- For every `t ∈ (0, 1)`, `0 < r₂ t`. -/
theorem r₂_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < r₂ t := by
  rw [r₂_apply]
  have hnn : 0 ≤ t ^ 2 - 8 * t + 8 := by nlinarith [ht.1, ht.2]
  have hdisc : t ^ 2 - 8 * t + 8 < (4 - t) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (t ^ 2 - 8 * t + 8) < 4 - t := by
    rw [← Real.sqrt_sq (by linarith [ht.2] : 0 ≤ 4 - t)]
    exact Real.sqrt_lt_sqrt hnn hdisc
  linarith

/-- For every `t ∈ (0, 1)`, `r₂ t < 1 / 2`. -/
theorem r₂_lt_half {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : r₂ t < 1 / 2 := by
  rw [r₂_apply]
  have hdisc : (2 - t) ^ 2 < t ^ 2 - 8 * t + 8 := by nlinarith [ht.2]
  have hsqrt : 2 - t < Real.sqrt (t ^ 2 - 8 * t + 8) := by
    rw [← Real.sqrt_sq (by linarith [ht.2] : 0 ≤ 2 - t)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith

/-- For every `t ∈ (0, 1)`, `r₂ t ∈ (0, 1 / 2)`. -/
theorem r₂_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : r₂ t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨r₂_pos ht, r₂_lt_half ht⟩

/-- Quadratic equation satisfied by `r₂ t`: `2 * (r₂ t) ^ 2 + (t - 4) * (r₂ t) + 1 = 0` for
`t ∈ (0, 1)`. -/
theorem r₂_root {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (r₂ t) ^ 2 + (t - 4) * r₂ t + 1 = 0 := by
  have hnn : 0 ≤ t ^ 2 - 8 * t + 8 := by nlinarith [ht.1, ht.2]
  have hsq : (Real.sqrt (t ^ 2 - 8 * t + 8)) ^ 2 = t ^ 2 - 8 * t + 8 := Real.sq_sqrt hnn
  rw [r₂_apply]
  linear_combination (1 / 8 : ℝ) * hsq

/-- For `t ∈ (0, 1)` and `r ∈ [0, r₂ t]`, the quadratic `2 * r ^ 2 + (t - 4) * r + 1` is
nonnegative. -/
theorem quadNu_nonneg_of_le_r₂ {t r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ≤ r₂ t) :
    0 ≤ 2 * r ^ 2 + (t - 4) * r + 1 := by
  have hroot := r₂_root ht
  have hr2_lt : r₂ t < 1 / 2 := r₂_lt_half ht
  have hdiff : (2 * r ^ 2 + (t - 4) * r + 1) - (2 * (r₂ t) ^ 2 + (t - 4) * r₂ t + 1) =
      (r₂ t - r) * (4 - t - 2 * (r + r₂ t)) := by ring
  have hfac : 0 ≤ (r₂ t - r) * (4 - t - 2 * (r + r₂ t)) :=
    mul_nonneg (sub_nonneg.mpr hr) (by linarith [ht.2, hr, hr2_lt])
  linarith

private lemma quadL_at_r₂_mul_factor {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let s : ℝ := Real.sqrt (t ^ 2 - 8 * t + 8)
    let B : ℝ := t ^ 3 - 7 * t ^ 2 + 2 * t + 8
    let C : ℝ := (2 + 3 * t - t ^ 2) * s
    0 < B + C ∧
      4 * (2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t) = B - C ∧
      (B - C) * (B + C) = -8 * lemma26Poly t := by
  intro s B C
  have hdisc_pos : 0 < t ^ 2 - 8 * t + 8 := by nlinarith [ht.1, ht.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = t ^ 2 - 8 * t + 8 := Real.sq_sqrt hdisc_pos.le
  have hB_pos : 0 < B := by
    dsimp [B]
    nlinarith [ht.1, ht.2]
  have hC_pos : 0 < C := mul_pos (by nlinarith [ht.1, ht.2]) hs_pos
  refine ⟨by linarith, ?_, ?_⟩
  · have hroot := r₂_root ht
    have h4 : 4 * (2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t) =
        4 * ((2 + 3 * t - t ^ 2) * r₂ t - 2 * t) := by
      linear_combination 4 * t * hroot
    rw [h4, r₂_apply]
    dsimp [B, C, s]
    ring
  · dsimp [B, C]
    rw [lemma26Poly_apply]
    linear_combination -((2 + 3 * t - t ^ 2) ^ 2) * hs_sq

private lemma quadL_r₂_sub_r₁_factor {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 2 * t * (r₂ t + r₁ t) + (2 - t) ∧
      2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t =
        (r₂ t - r₁ t) * (2 * t * (r₂ t + r₁ t) + (2 - t)) := by
  have hr1 : 0 < r₁ t := r₁_pos ht
  have hr2 : 0 < r₂ t := r₂_pos ht
  have hroot := r₁_root ht.1.ne'
  refine ⟨by nlinarith [ht.1, ht.2, hr1, hr2], ?_⟩
  linear_combination hroot

/-- Exact sign equivalence: for `t ∈ (0, 1)`, `r₁ t < r₂ t` if and only if `t < tStar`. -/
theorem r₁_lt_r₂_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    r₁ t < r₂ t ↔ t < tStar := by
  obtain ⟨hBC_pos, h4l, hprod⟩ := quadL_at_r₂_mul_factor ht
  obtain ⟨hlin_pos, hlin⟩ := quadL_r₂_sub_r₁_factor ht
  constructor
  · intro hlt
    have hl_pos : 0 < 2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t := by
      rw [hlin]
      exact mul_pos (sub_pos.mpr hlt) hlin_pos
    have hpoly_neg : lemma26Poly t < 0 := by
      have hBC : 0 < (t ^ 3 - 7 * t ^ 2 + 2 * t + 8) -
          (2 + 3 * t - t ^ 2) * Real.sqrt (t ^ 2 - 8 * t + 8) := by linarith
      have hp := mul_pos hBC hBC_pos
      linarith
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith [lemma26Poly_tStar]
    · linarith [lemma26Poly_pos_of_tStar_lt hgt ht.2]
  · intro hlt
    have hpoly_neg : lemma26Poly t < 0 := lemma26Poly_neg_of_lt_tStar ht.1 hlt
    have hBC : 0 < (t ^ 3 - 7 * t ^ 2 + 2 * t + 8) -
        (2 + 3 * t - t ^ 2) * Real.sqrt (t ^ 2 - 8 * t + 8) := by nlinarith
    have hl_pos : 0 < 2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t := by linarith
    rw [hlin] at hl_pos
    nlinarith

/-- For every `t ∈ (0, tStar)`, `r₁ t < r₂ t`. -/
theorem r₁_lt_r₂_of_lt_tStar {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) tStar) : r₁ t < r₂ t :=
  (r₁_lt_r₂_iff ⟨ht.1, ht.2.trans tStar_mem_Ioo.2⟩).mpr ht.2

/-- Exact sign equivalence: for `t ∈ (0, 1)`, `r₂ t < r₁ t` if and only if `tStar < t`. -/
theorem r₂_lt_r₁_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    r₂ t < r₁ t ↔ tStar < t := by
  obtain ⟨hBC_pos, h4l, hprod⟩ := quadL_at_r₂_mul_factor ht
  obtain ⟨hlin_pos, hlin⟩ := quadL_r₂_sub_r₁_factor ht
  constructor
  · intro hlt
    have hl_neg : 2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t < 0 := by
      rw [hlin]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hlin_pos
    have hpoly_pos : 0 < lemma26Poly t := by
      have hBC : (t ^ 3 - 7 * t ^ 2 + 2 * t + 8) -
          (2 + 3 * t - t ^ 2) * Real.sqrt (t ^ 2 - 8 * t + 8) < 0 := by linarith
      have hp := mul_neg_of_neg_of_pos hBC hBC_pos
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · linarith [lemma26Poly_tStar]
    · linarith [lemma26Poly_neg_of_lt_tStar ht.1 hlt']
  · intro hgt
    have hpoly_pos : 0 < lemma26Poly t := lemma26Poly_pos_of_tStar_lt hgt ht.2
    have hBC : (t ^ 3 - 7 * t ^ 2 + 2 * t + 8) -
        (2 + 3 * t - t ^ 2) * Real.sqrt (t ^ 2 - 8 * t + 8) < 0 := by nlinarith
    have hl_neg : 2 * t * (r₂ t) ^ 2 + (2 - t) * r₂ t - t < 0 := by linarith
    rw [hlin] at hl_neg
    nlinarith

/-- For every `t ∈ (tStar, 1)`, `r₂ t < r₁ t`. -/
theorem r₂_lt_r₁_of_tStar_lt {t : ℝ} (ht : t ∈ Set.Ioo tStar 1) : r₂ t < r₁ t :=
  (r₂_lt_r₁_iff ⟨tStar_mem_Ioo.1.trans ht.1, ht.2⟩).mpr ht.1

/-- At the crossover point `tStar`, the two radii coincide: `r₁ tStar = r₂ tStar`. -/
theorem r₁_eq_r₂_tStar : r₁ tStar = r₂ tStar := by
  obtain ⟨hBC_pos, h4l, hprod⟩ := quadL_at_r₂_mul_factor tStar_mem_Ioo
  obtain ⟨hlin_pos, hlin⟩ := quadL_r₂_sub_r₁_factor tStar_mem_Ioo
  rw [lemma26Poly_tStar, mul_zero, mul_eq_zero] at hprod
  have hBC : (tStar ^ 3 - 7 * tStar ^ 2 + 2 * tStar + 8) -
      (2 + 3 * tStar - tStar ^ 2) * Real.sqrt (tStar ^ 2 - 8 * tStar + 8) = 0 :=
    hprod.resolve_right hBC_pos.ne'
  have hl0 : 2 * tStar * (r₂ tStar) ^ 2 + (2 - tStar) * r₂ tStar - tStar = 0 := by linarith
  rw [hlin, mul_eq_zero] at hl0
  exact (sub_eq_zero.mp (hl0.resolve_right hlin_pos.ne')).symm

end RadiusComparison

end Papers.arxiv_2502_02828
