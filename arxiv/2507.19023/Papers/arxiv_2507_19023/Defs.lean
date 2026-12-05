module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Non-local Heat Equations and Moduli of Continuity

Defines the shared nonlocal integral operator, modulus-of-continuity predicate, radially symmetric
nonnegative nonincreasing kernel predicate, odd extension, one-dimensional reduced kernel, and
regional fractional energy used across all sections of Andrews and Chen, *Modulus of continuity for
solutions of non-local heat equations* (`arXiv:2507.19023v5`).

## Main declarations

* `Papers.arxiv_2507_19023.nonlocalOp`: nonlocal integral operator
  `(L_Ω u)(x) = ∫ z in Ω, ρ (z - x) * (u z - u x)` on a measurable normed space, bridged to
  `TauCeti.PDE.nonlocalOperator` via `nonlocalOp_eq_neg_nonlocalOperator`.
* `Papers.arxiv_2507_19023.IsModulusOfContinuity`: modulus-of-continuity predicate on `Ω`
  requiring right-continuity at `0`, `ω 0 = 0`, nonnegativity on `[0, ∞)`, and
  `|f y - f x| ≤ 2 * ω (‖y - x‖ / 2)` for `x, y ∈ Ω`.
* `Papers.arxiv_2507_19023.IsRadialNonnegAntitoneKernel`: nonnegative kernel `ρ : E → ℝ` that
  is nonincreasing in `‖x‖` (hence radially symmetric and invariant under linear isometries).
* `Papers.arxiv_2507_19023.IsRadialNonnegAntitoneSingularKernel`: nonnegative even kernel
  `K : E → ℝ` that is nonincreasing in `‖x‖` away from `0` (covering singular Lévy kernels such
  as `‖r‖ ^ (-(n + 2s))`).
* `Papers.arxiv_2507_19023.truncatedNonlocalOp`: truncated integral operator
  `(L_K^δ u)(x) = ∫ r in (closedBall 0 δ)ᶜ, K r * (u (x + r) - u x)`.
* `Papers.arxiv_2507_19023.HasPVNonlocalOp` / `Papers.arxiv_2507_19023.pvNonlocalOp`:
  principal-value limit `lim_{δ → 0⁺} (L_K^δ u)(x)`.
* `Papers.arxiv_2507_19023.oddExtension`: odd extension `φ̃` of `φ : ℝ → ℝ` about `0`.
* `Papers.arxiv_2507_19023.reducedKernel`: 1D projection `ρ̃(w) = ∫ p, ρ (w, p)` on `ℝⁿ⁺¹`.
* `Papers.arxiv_2507_19023.regionalFracEnergy`: regional fractional Dirichlet energy on `Ω`,
  bridged to `TauCeti.PDE.nonlocalExtEnergy`.

## Source correspondence

* `main.tex`:
  * `\label{def_non_local_integral_operator}` — `nonlocalOp`.
  * `\label{lem:truncated_reflection}`, `\label{eq:LK_definition}` — `truncatedNonlocalOp`,
    `HasPVNonlocalOp`, `pvNonlocalOp`.
  * `\label{eq:odd_extension}`, `\label{eq:nd_odd_extension}` —
    `oddExtension`.
  * `\label{thm_modulus_Rn}`, `\label{thm:pv_modulus_continuity}` — `reducedKernel`.
  * `\label{sec_regional_gen}` — `regionalFracEnergy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter
open scoped ENNReal Topology

section NonlocalOperator

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- Pointwise nonlocal integral operator
$(L_\Omega u)(x) = \int_\Omega \rho(z - x)(u(z) - u(x))\, dz$. -/
@[expose] def nonlocalOp (Ω : Set E) (ρ : E → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ z in Ω, ρ (z - x) * (u z - u x)

/-- Definitional expansion of `nonlocalOp`. -/
theorem nonlocalOp_def (Ω : Set E) (ρ : E → ℝ) (u : E → ℝ) (x : E) :
    nonlocalOp Ω ρ u x = ∫ z in Ω, ρ (z - x) * (u z - u x) := rfl

/-- Bridge between `nonlocalOp` and the canonical `TauCeti.PDE.nonlocalOperator` carrier. -/
theorem nonlocalOp_eq_neg_nonlocalOperator (Ω : Set E) (ρ : E → ℝ) (u : E → ℝ) (x : E) :
    nonlocalOp Ω ρ u x =
      -TauCeti.PDE.nonlocalOperator (volume.restrict Ω) (fun a b ↦ ρ (b - a)) u x := by
  rw [nonlocalOp_def, TauCeti.PDE.nonlocalOperator_apply, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

@[simp]
theorem nonlocalOp_zero (Ω : Set E) (ρ : E → ℝ) (x : E) :
    nonlocalOp Ω ρ 0 x = 0 := by
  simp [nonlocalOp_def]

@[simp]
theorem nonlocalOp_const (Ω : Set E) (ρ : E → ℝ) (c : ℝ) (x : E) :
    nonlocalOp Ω ρ (fun _ ↦ c) x = 0 := by
  simp [nonlocalOp_def]

/-- Truncated nonlocal integral operator
$(L_K^\delta u)(x) = \int_{|r| > \delta} K(r) (u(x + r) - u(x))\, dr$. -/
@[expose] def truncatedNonlocalOp (K : E → ℝ) (u : E → ℝ) (x : E) (δ : ℝ) : ℝ :=
  ∫ r in (Metric.closedBall (0 : E) δ)ᶜ, K r * (u (x + r) - u x)

/-- Definitional expansion of `truncatedNonlocalOp`. -/
theorem truncatedNonlocalOp_def (K : E → ℝ) (u : E → ℝ) (x : E) (δ : ℝ) :
    truncatedNonlocalOp K u x δ =
      ∫ r in (Metric.closedBall (0 : E) δ)ᶜ, K r * (u (x + r) - u x) := rfl

@[simp]
theorem truncatedNonlocalOp_zero (K : E → ℝ) (x : E) (δ : ℝ) :
    truncatedNonlocalOp K 0 x δ = 0 := by
  simp [truncatedNonlocalOp_def]

@[simp]
theorem truncatedNonlocalOp_const (K : E → ℝ) (c : ℝ) (x : E) (δ : ℝ) :
    truncatedNonlocalOp K (fun _ ↦ c) x δ = 0 := by
  simp [truncatedNonlocalOp_def]

/-- Principal-value nonlocal limit predicate:
$\lim_{\delta \downarrow 0} (L_K^\delta u)(x) = v$. -/
@[expose] def HasPVNonlocalOp (K : E → ℝ) (u : E → ℝ) (x : E) (v : ℝ) : Prop :=
  Tendsto (truncatedNonlocalOp K u x) (𝓝[>] 0) (𝓝 v)

/-- Characterization of `HasPVNonlocalOp`. -/
theorem hasPVNonlocalOp_iff (K : E → ℝ) (u : E → ℝ) (x : E) (v : ℝ) :
    HasPVNonlocalOp K u x v ↔ Tendsto (truncatedNonlocalOp K u x) (𝓝[>] 0) (𝓝 v) := Iff.rfl

/-- Principal-value nonlocal operator `L_K u(x) := lim_{δ → 0⁺} L_K^δ u(x)`. -/
@[expose] def pvNonlocalOp (K : E → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (truncatedNonlocalOp K u x)

/-- Definitional expansion of `pvNonlocalOp`. -/
theorem pvNonlocalOp_def (K : E → ℝ) (u : E → ℝ) (x : E) :
    pvNonlocalOp K u x = limUnder (𝓝[>] (0 : ℝ)) (truncatedNonlocalOp K u x) := rfl

/-- Value of `pvNonlocalOp` when the principal-value limit `HasPVNonlocalOp K u x v` holds. -/
theorem HasPVNonlocalOp.pvNonlocalOp_eq {K : E → ℝ} {u : E → ℝ} {x : E} {v : ℝ}
    (h : HasPVNonlocalOp K u x v) : pvNonlocalOp K u x = v :=
  h.limUnder_eq

end NonlocalOperator

section ModulusAndKernel

/-- A function `ω : ℝ → ℝ` is a modulus of continuity for `f : E → ℝ` on `Ω` if `ω` is
nonnegative on `[0, ∞)`, vanishes and is right-continuous at `0`, and satisfies
`|f y - f x| ≤ 2 * ω (‖y - x‖ / 2)` for all `x, y ∈ Ω`. -/
@[expose] def IsModulusOfContinuity {E : Type*} [NormedAddCommGroup E]
    (ω : ℝ → ℝ) (Ω : Set E) (f : E → ℝ) : Prop :=
  ContinuousWithinAt ω (Ici 0) 0 ∧ ω 0 = 0 ∧ (∀ r, 0 ≤ r → 0 ≤ ω r) ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, |f y - f x| ≤ 2 * ω (‖y - x‖ / 2)

/-- Characterization of `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_iff {E : Type*} [NormedAddCommGroup E]
    (ω : ℝ → ℝ) (Ω : Set E) (f : E → ℝ) :
    IsModulusOfContinuity ω Ω f ↔
      ContinuousWithinAt ω (Ici 0) 0 ∧ ω 0 = 0 ∧ (∀ r, 0 ≤ r → 0 ≤ ω r) ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, |f y - f x| ≤ 2 * ω (‖y - x‖ / 2) := Iff.rfl

/-- Symmetry of the modulus-of-continuity bound: `f y - f x ≤ 2 * ω (‖y - x‖ / 2)` follows
directly from `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.sub_le {E : Type*} [NormedAddCommGroup E]
    {ω : ℝ → ℝ} {Ω : Set E} {f : E → ℝ} (h : IsModulusOfContinuity ω Ω f)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f y - f x ≤ 2 * ω (‖y - x‖ / 2) :=
  (abs_le.mp (h.2.2.2 x hx y hy)).2

/-- A nonnegative kernel `ρ : E → ℝ` is radially symmetric and nonincreasing in distance if
`0 ≤ ρ x` everywhere and `‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x`. -/
@[expose] def IsRadialNonnegAntitoneKernel {E : Type*} [NormedAddCommGroup E]
    (ρ : E → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x

/-- Characterization of `IsRadialNonnegAntitoneKernel`. -/
theorem isRadialNonnegAntitoneKernel_iff {E : Type*} [NormedAddCommGroup E] (ρ : E → ℝ) :
    IsRadialNonnegAntitoneKernel ρ ↔
      (∀ x, 0 ≤ ρ x) ∧ ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x := Iff.rfl

theorem IsRadialNonnegAntitoneKernel.nonneg {E : Type*} [NormedAddCommGroup E]
    {ρ : E → ℝ} (hρ : IsRadialNonnegAntitoneKernel ρ) (x : E) : 0 ≤ ρ x :=
  hρ.1 x

theorem IsRadialNonnegAntitoneKernel.antitone_norm {E : Type*} [NormedAddCommGroup E]
    {ρ : E → ℝ} (hρ : IsRadialNonnegAntitoneKernel ρ) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    ρ y ≤ ρ x :=
  hρ.2 x y h

theorem IsRadialNonnegAntitoneKernel.eq_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    {ρ : E → ℝ} (hρ : IsRadialNonnegAntitoneKernel ρ) {x y : E} (h : ‖x‖ = ‖y‖) :
    ρ x = ρ y :=
  le_antisymm (hρ.antitone_norm h.ge) (hρ.antitone_norm h.le)

theorem IsRadialNonnegAntitoneKernel.comp_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : E → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ) (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    ρ (R x) = ρ x :=
  hρ.eq_of_norm_eq (R.norm_map x)

theorem IsRadialNonnegAntitoneKernel.neg {E : Type*} [NormedAddCommGroup E]
    {ρ : E → ℝ} (hρ : IsRadialNonnegAntitoneKernel ρ) (x : E) :
    ρ (-x) = ρ x :=
  hρ.eq_of_norm_eq (norm_neg x)

/-- A singular kernel `K : E → ℝ` is nonnegative, even, and radially nonincreasing away from
the origin (`0 < ‖x‖` and `‖x‖ ≤ ‖y‖` imply `K y ≤ K x`, hence `K` is radial on `E \ {0}`). -/
@[expose] def IsRadialNonnegAntitoneSingularKernel {E : Type*} [NormedAddCommGroup E]
    (K : E → ℝ) : Prop :=
  (∀ x, 0 ≤ K x) ∧ (∀ x, K (-x) = K x) ∧ ∀ x y, x ≠ 0 → ‖x‖ ≤ ‖y‖ → K y ≤ K x

/-- Characterization of `IsRadialNonnegAntitoneSingularKernel`. -/
theorem isRadialNonnegAntitoneSingularKernel_iff {E : Type*} [NormedAddCommGroup E]
    (K : E → ℝ) :
    IsRadialNonnegAntitoneSingularKernel K ↔
      (∀ x, 0 ≤ K x) ∧ (∀ x, K (-x) = K x) ∧ ∀ x y, x ≠ 0 → ‖x‖ ≤ ‖y‖ → K y ≤ K x :=
  Iff.rfl

theorem IsRadialNonnegAntitoneSingularKernel.nonneg {E : Type*} [NormedAddCommGroup E]
    {K : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K) (x : E) : 0 ≤ K x :=
  hK.1 x

theorem IsRadialNonnegAntitoneSingularKernel.neg {E : Type*} [NormedAddCommGroup E]
    {K : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K) (x : E) : K (-x) = K x :=
  hK.2.1 x

theorem IsRadialNonnegAntitoneSingularKernel.antitone_norm {E : Type*} [NormedAddCommGroup E]
    {K : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K) {x y : E}
    (hx : x ≠ 0) (h : ‖x‖ ≤ ‖y‖) : K y ≤ K x :=
  hK.2.2 x y hx h

theorem IsRadialNonnegAntitoneSingularKernel.eq_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    {K : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K) {x y : E} (h : ‖x‖ = ‖y‖) :
    K x = K y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (h.symm.trans (by simp [hx]))
    rw [hx, hy]
  · have hy : y ≠ 0 := fun hy0 ↦ hx (norm_eq_zero.mp (h.trans (by simp [hy0])))
    exact le_antisymm (hK.antitone_norm hy h.ge) (hK.antitone_norm hx h.le)

theorem IsRadialNonnegAntitoneSingularKernel.comp_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : E → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    K (R x) = K x :=
  hK.eq_of_norm_eq (R.norm_map x)

theorem IsRadialNonnegAntitoneKernel.toSingular {E : Type*} [NormedAddCommGroup E]
    {ρ : E → ℝ} (hρ : IsRadialNonnegAntitoneKernel ρ) :
    IsRadialNonnegAntitoneSingularKernel ρ :=
  ⟨hρ.nonneg, hρ.neg, fun _ _ _ h ↦ hρ.antitone_norm h⟩

end ModulusAndKernel

section OddExtension

/-- Odd extension `φ̃` of `φ : ℝ → ℝ`: `φ r` for `r ≥ 0` and `-φ (-r)` for `r < 0`. -/
@[expose] def oddExtension (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then φ r else -φ (-r)

/-- Definitional expansion of `oddExtension`. -/
theorem oddExtension_def (φ : ℝ → ℝ) (r : ℝ) :
    oddExtension φ r = if 0 ≤ r then φ r else -φ (-r) := rfl

@[simp]
theorem oddExtension_of_nonneg (φ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    oddExtension φ r = φ r := by
  rw [oddExtension_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hr).elim

@[simp]
theorem oddExtension_of_neg (φ : ℝ → ℝ) {r : ℝ} (hr : r < 0) :
    oddExtension φ r = -φ (-r) := by
  rw [oddExtension_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hr h).elim

theorem oddExtension_zero (φ : ℝ → ℝ) :
    oddExtension φ 0 = φ 0 :=
  oddExtension_of_nonneg φ le_rfl

theorem oddExtension_neg {φ : ℝ → ℝ} (h0 : φ 0 = 0) (r : ℝ) :
    oddExtension φ (-r) = -oddExtension φ r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [oddExtension_of_neg φ hr, oddExtension_of_nonneg φ (neg_pos.mpr hr).le, neg_neg]
  · simp [h0]
  · rw [oddExtension_of_nonneg φ hr.le, oddExtension_of_neg φ (neg_lt_zero.mpr hr), neg_neg]

theorem continuousAt_oddExtension {φ : ℝ → ℝ}
    (hcont : ContinuousWithinAt φ (Ici 0) 0) (h0 : φ 0 = 0) :
    ContinuousAt (oddExtension φ) 0 := by
  rw [ContinuousAt, oddExtension_zero, h0, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun r hr ↦ ?_⟩
  rcases le_total 0 r with hr0 | hr0
  · rw [oddExtension_of_nonneg φ hr0]
    simpa [h0] using hmap hr0 hr
  · rcases eq_or_lt_of_le hr0 with rfl | hlt
    · simpa [h0] using hε
    · rw [oddExtension_of_neg φ hlt]
      have hneg : (-r) ∈ Ici (0 : ℝ) := neg_nonneg.mpr hr0
      have hdist : dist (-r) 0 < δ := by simpa [Real.dist_eq] using hr
      simpa [Real.dist_eq, h0] using hmap hneg hdist

theorem hasDerivAt_oddExtension {φ : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt φ d (Ici 0) 0) (h0 : φ 0 = 0) :
    HasDerivAt (oddExtension φ) d 0 := by
  have hright : HasDerivWithinAt (oddExtension φ) d (Ici 0) 0 :=
    hd.congr (fun r hr ↦ oddExtension_of_nonneg φ hr) (oddExtension_zero φ)
  have hneg_map : MapsTo (fun r : ℝ ↦ -r) (Iic 0) (Ici 0) :=
    fun r hr ↦ neg_nonneg.mpr hr
  have hneg_deriv : HasDerivWithinAt (fun r : ℝ ↦ -r) (-1) (Iic 0) 0 :=
    (hasDerivAt_neg' (0 : ℝ)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun r : ℝ ↦ -(φ (-r))) (-(d * (-1))) (Iic 0) 0 :=
    (hd.comp_of_eq 0 hneg_deriv hneg_map neg_zero.symm).neg
  have hcomp' : HasDerivWithinAt (fun r : ℝ ↦ -(φ (-r))) d (Iic 0) 0 := by
    simpa using hcomp
  have hleft : HasDerivWithinAt (oddExtension φ) d (Iic 0) 0 := by
    refine hcomp'.congr (fun r hr ↦ ?_) ?_
    · rcases eq_or_lt_of_le hr with rfl | hlt
      · simp [h0]
      · exact oddExtension_of_neg φ hlt
    · simp [h0]
  have hunion := hright.union hleft
  rw [Ici_union_Iic] at hunion
  exact hasDerivWithinAt_univ.mp hunion

end OddExtension

section ReducedKernel

/-- One-dimensional projected kernel `ρ̃(w) = ∫ p, ρ (w, p)` associated with a kernel
`ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ`. -/
@[expose] def reducedKernel {n : ℕ} (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (w : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n),
    ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i))

/-- Definitional expansion of `reducedKernel`. -/
theorem reducedKernel_def {n : ℕ} (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (w : ℝ) :
    reducedKernel ρ w =
      ∫ p : EuclideanSpace ℝ (Fin n),
        ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i)) := rfl

theorem reducedKernel_nonneg {n : ℕ} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (w : ℝ) :
    0 ≤ reducedKernel ρ w := by
  rw [reducedKernel_def]
  exact integral_nonneg fun p ↦ hρ _

theorem reducedKernel_neg {n : ℕ} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ) (w : ℝ) :
    reducedKernel ρ (-w) = reducedKernel ρ w := by
  rw [reducedKernel_def, reducedKernel_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  refine hρ.eq_of_norm_eq ?_
  have hsq :
      ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-w) fun i : Fin n ↦ p i)‖ ^ 2 =
        ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i : Fin n ↦ p i)‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-w) fun i : Fin n ↦ p i)),
    norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i : Fin n ↦ p i))]

end ReducedKernel

section RegionalEnergy

/-- Regional fractional Dirichlet energy
`E_{reg}[u, u] = (c / 2) ∫_Ω ∫_Ω (u(p) - u(q))^2 / ‖p - q‖^{n + 2s} dq dp`. -/
@[expose] def regionalFracEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c s : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  (c / 2) * ∫ p in Ω, ∫ q in Ω,
    (u p - u q) ^ 2 / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

/-- Definitional expansion of `regionalFracEnergy`. -/
theorem regionalFracEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c s : ℝ) (Ω : Set E) (u : E → ℝ) :
    regionalFracEnergy c s Ω u = (c / 2) * ∫ p in Ω, ∫ q in Ω,
      (u p - u q) ^ 2 / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := rfl

/-- Bridge expressing `ENNReal.ofReal (regionalFracEnergy c s Ω u)` via
`TauCeti.PDE.nonlocalExtEnergy` when the integrand is nonnegative and integrable. -/
theorem ofReal_regionalFracEnergy_eq_nonlocalExtEnergy {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c s : ℝ} (hc : 0 ≤ c) (Ω : Set E) (u : E → ℝ)
    (hint : Integrable
      (Function.uncurry fun p q : E ↦
        (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
      ((volume.restrict Ω).prod (volume.restrict Ω))) :
    ENNReal.ofReal (regionalFracEnergy c s Ω u) =
      TauCeti.PDE.nonlocalExtEnergy (volume.restrict Ω)
        (fun p q ↦ c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) u := by
  rw [regionalFracEnergy_def, TauCeti.PDE.nonlocalExtEnergy_apply]
  have hswap :
      (c / 2) * ∫ p in Ω, ∫ q in Ω,
          (u p - u q) ^ 2 / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) =
        (1 / 2 : ℝ) * ∫ p in Ω, ∫ q in Ω,
          (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    have hmul :
        c * ∫ p in Ω, ∫ q in Ω,
            (u p - u q) ^ 2 / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) =
          ∫ p in Ω, ∫ q in Ω,
            (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      ring
    linarith
  rw [hswap, ENNReal.ofReal_mul (by norm_num)]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hhalf]
  congr 1
  have hnonneg :
      ∀ p, 0 ≤ ∫ q in Ω,
        (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    intro p
    refine integral_nonneg fun q ↦ mul_nonneg (sq_nonneg _) ?_
    exact div_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_prod : Integrable (fun p : E ↦ ∫ q in Ω,
      (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
      (volume.restrict Ω) :=
    Integrable.integral_prod_left hint
  have hint_p : ∀ᵐ p ∂volume.restrict Ω, Integrable (fun q ↦
      (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
      (volume.restrict Ω) := hint.prod_right_ae
  rw [ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall hnonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hint_p] with p hp
  have hnonneg_q : ∀ q : E, 0 ≤
      (u p - u q) ^ 2 * (c / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) :=
    fun q ↦ mul_nonneg (sq_nonneg _) (div_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))
  exact ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall hnonneg_q)

end RegionalEnergy

end Papers.arxiv_2507_19023
