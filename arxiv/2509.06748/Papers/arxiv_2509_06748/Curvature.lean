module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Jonsson,
   "Differential Geometry on Pointwise Affine Spaces", arXiv:2509.06748,
   https://arxiv.org/abs/2509.06748. Original paper copyright (c) 2025 Dan Jonsson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_06748.AffineAction

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Discrete and Infinitesimal Curvature on Pointwise Affine Spaces

Formalization of Sections 4 and 5, together with the curvature vector-field substitutions from
Section 6 (lines 986–1005), of Dan Jonsson, *Differential Geometry on Pointwise Affine Spaces*
(`arXiv:2509.06748`).

## Main declarations (in `Papers.arxiv_2509_06748.Affine.Pointwise`)

* `PointwiseAffineSpace.deviation`, `PointwiseAffineSpace.dissociation`,
  `PointwiseAffineSpace.transDeviation`, `PointwiseAffineSpace.transDissociation`,
  `PointwiseAffineSpace.discreteCurvature`, `PointwiseAffineSpace.discreteConnection`:
  discrete vector deviation $\mathrm{G}_u v(p)$, dissociation $\mathrm{D}_u v(p)$,
  $\vec{\mathrm{G}}_u v(p)$, $\vec{\mathrm{D}}_u v(p)$, discrete curvature, and connection.
* `PointwiseAffineSpace.iterDeviation`, `PointwiseAffineSpace.iterDissociation`,
  `PointwiseAffineSpace.displacement`, `PointwiseAffineSpace.iterDisplacement`:
  iterated deviation/dissociation, displacement $\mathrm{M}_u v(p)$, iterated displacement
  $\mathrm{M}_{uv} w(p)$, and parallel transport.
* `PointwiseAffineSpace.HasPseudoDerivAt`, `PointwiseAffineSpace.pseudoDeriv`,
  `PointwiseAffineSpace.IsDifferentiable`, `PointwiseAffineSpace.infinitesimalCurvature`,
  `PointwiseAffineSpace.infinitesimalConnection`,
  `PointwiseAffineSpace.isDifferentiable_of_additive_left`,
  `PointwiseAffineSpace.HasSecondPseudoDerivAt`, `PointwiseAffineSpace.secondPseudoDeriv`,
  `PointwiseAffineSpace.IsTwiceDifferentiable`:
  pseudo-derivative $\Delta_u v(p)$, differentiability, continuity limit, additivity-to-linearity,
  and second-order pseudo-derivatives.
* `PointwiseAffineSpace.discreteTorsion`, `PointwiseAffineSpace.transDiscreteTorsion`,
  `PointwiseAffineSpace.displacementBracket`,
  `PointwiseAffineSpace.transDiscreteTorsion_eq_displacementBracket`,
  `PointwiseAffineSpace.infinitesimalTorsion`:
  discrete/infinitesimal torsion and the displacement-bracket identity.
* `PointwiseAffineSpace.discreteRiemann`, `PointwiseAffineSpace.transDiscreteRiemann`,
  `PointwiseAffineSpace.discreteRiemann_eq_iterDeviation_sub`,
  `PointwiseAffineSpace.iterDisplacementBracket`,
  `PointwiseAffineSpace.transDiscreteRiemann_eq_iterDisplacementBracket_sub`,
  `PointwiseAffineSpace.infinitesimalRiemann`:
  discrete/infinitesimal affine Riemann curvature and its displacement-bracket formula.
* `PointwiseAffineSpace.discreteCumulativeCurvature`,
  `PointwiseAffineSpace.transDiscreteCumulativeCurvature`,
  `PointwiseAffineSpace.transDiscreteCumulativeCurvature_eq_iterDisplacementBracket`,
  `PointwiseAffineSpace.infinitesimalCumulativeCurvature`,
  `PointwiseAffineSpace.infinitesimalCumulativeCurvature_add_right_iff_torsion_eq_zero`:
  cumulative second-order skew-curvature $\mathrm{C}_{uvw}(p)$ and $C_{uvw}(p)$.
* `PointwiseAffineSpace.pseudoDerivVecLeft`, `PointwiseAffineSpace.pseudoDerivVecRight`,
  `PointwiseAffineSpace.pseudoDerivField`, `PointwiseAffineSpace.torsionField`,
  `PointwiseAffineSpace.riemannField`, `PointwiseAffineSpace.cumulativeCurvatureField`:
  pointwise vector-field substitutions into $\Delta$, $T$, $R$, and $C$.

## Source correspondence (`arXiv:2509.06748`)

* Section 4.1 (lines 529–639): `deviation`, `dissociation`, `transDeviation`,
  `transDeviation_eq_frame_step`, `transDissociation`, `transDissociation_eq_sub`;
  `\label{def:42}` (`discreteCurvature`, `discreteConnection`); `\ref{eq:G}`, `\ref{eq:dg}`
  (`iterDeviation`, `iterDeviation_eq_transition`, `iterDissociation`, `iterDissociation_eq`,
  `transIterDeviation`, `transIterDissociation`); `\label{def:43}` and `\ref{eq:m2}`
  (`displacement`, `displacement_eq_vadd_transDeviation`, `iterDisplacement`,
  `iterDisplacement_vsub_displacement`, `frame_symm_displacement_vsub_step`).
* Section 4.2 (`\label{subsec:42}`, lines 640–716): `\label{def:11}` (`HasPseudoDerivAt`,
  `hasPseudoDerivAt_iff_hasDerivAt`, `pseudoDeriv`, `IsDifferentiable`, `pseudoDerivBilinear`);
  `\ref{eq:cont}` (`HasPseudoDerivAt.tendsto_dissociation_zero`,
  `IsDifferentiable.tendsto_dissociation_zero`); `\label{def:45}` (`infinitesimalCurvature`,
  `infinitesimalConnection`); `\label{prop:21}` (`isDifferentiable_of_additive_left`);
  twice differentiable (`HasSecondPseudoDerivAt`, `secondPseudoDeriv`, `IsTwiceDifferentiable`,
  `IsDifferentiable.isTwiceDifferentiable`).
* Section 5 (lines 717–968):
  * 5.1: `\label{d17-1}` (`discreteTorsion`, `transDiscreteTorsion`, `transDiscreteTorsion_eq_sub`);
    `\label{prop:15}` (`displacementBracket`, `transDiscreteTorsion_eq_displacementBracket`);
    `\label{def:53}` (`infinitesimalTorsion`, `infinitesimalTorsionBilinear`).
  * 5.2: `\label{s23-1}` (`discreteRiemann`, `transDiscreteRiemann`); `\label{p24-1}`
    (`discreteRiemann_eq_iterDeviation_sub`); `\label{p25-1}` (`iterDisplacementBracket`,
    `transDiscreteRiemann_eq_iterDisplacementBracket_sub`); infinitesimal Riemann
    (`infinitesimalRiemann`, `infinitesimalRiemannTrilinear`).
  * 5.3: `\label{def:d20}` (`discreteCumulativeCurvature`, `transDiscreteCumulativeCurvature`);
    `\label{prop:Cint}` (`transDiscreteCumulativeCurvature_eq_iterDisplacementBracket`); cycle
    identity (`discreteRiemann_eq_discreteCumulativeCurvature_sub`); infinitesimal cumulative
    curvature (`infinitesimalCumulativeCurvature`).
* Section 6 (`\label{sec:5-1}`, lines 986–1005): `pseudoDerivVecLeft`, `pseudoDerivVecRight`,
  `pseudoDerivField`, `torsionField`, `riemannField`, `cumulativeCurvatureField`, and pointwise
  congruence lemmas.

## Formalization Notes

* Line 928 (`arXiv:2509.06748`) writes $\mathrm{C}_{uv0}(p) = 0$ (and similarly for
  $\vec{\mathrm{C}}$); in fact $\mathrm{C}_{uv0}(p) = \mathrm{T}_{uv}(p)$, which vanishes iff
  $\mathrm{T}_{uv}(p) = 0$ (`discreteCumulativeCurvature_zero_right`,
  `discreteCumulativeCurvature_zero_right_eq_zero_iff`).
* Lines 958–960 (`arXiv:2509.06748`) state that $C_{uvw}(p)$ is linear in $u, v, w$ and hence
  a $(3,1)$-tensor; in fact $C_{uv0}(p) = T_{uv}(p)$ (`infinitesimalCumulativeCurvature_zero_right`)
  and $w \mapsto C_{uvw}(p)$ is additive iff $T_{uv}(p) = 0$
  (`infinitesimalCumulativeCurvature_add_right_iff_torsion_eq_zero`).
* Typographical slips in display formulas on lines 592, 891, and 915 of `arXiv:2509.06748`
  are formalized in their intended meanings ($\mathrm{G}_u(\mathrm{G}_v w)(p)$ with
  $p + \overline{u}$, $R_{uvw}(p) = \Delta_u(\Delta_v w)(p) - \Delta_v(\Delta_u w)(p)$, and
  $\vec{\mathrm{C}}_{uvw}(p) = \vec{\mathrm{T}}_{uv}(p) + \vec{\mathrm{R}}_{uvw}(p)$).
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

namespace PointwiseAffineSpace

/-! ### Section 4.1: Deviation, dissociation, discrete connection, and displacement -/

section Algebraic

variable {K V VecV A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]

/-- The discrete vector deviation $\mathrm{G}_u v(p) = p^{-1} \circ (p + \overline{u})(v)$. -/
def deviation (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : V :=
  S.transition p (S.step p u) v

/-- Definitional unfolding lemma for `PointwiseAffineSpace.deviation`. -/
theorem deviation_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.deviation u v p = S.transition p (S.step p u) v := rfl

/-- The discrete vector deviation `v ↦ S.deviation u v p` as a bundled `K`-linear map. -/
def deviationLinear (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) : V →ₗ[K] V :=
  (S.transition p (S.step p u)).toLinearMap

@[simp, grind =] theorem deviationLinear_apply (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.deviationLinear u p v = S.deviation u v p := rfl
theorem deviation_add_right (S : PointwiseAffineSpace K V VecV A) (u v₁ v₂ : V) (p : A) :
    S.deviation u (v₁ + v₂) p = S.deviation u v₁ p + S.deviation u v₂ p :=
  (S.deviationLinear u p).map_add v₁ v₂
theorem deviation_sub_right (S : PointwiseAffineSpace K V VecV A) (u v₁ v₂ : V) (p : A) :
    S.deviation u (v₁ - v₂) p = S.deviation u v₁ p - S.deviation u v₂ p :=
  (S.deviationLinear u p).map_sub v₁ v₂
theorem deviation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v : V) (p : A) :
    S.deviation u (c • v) p = c • S.deviation u v p :=
  (S.deviationLinear u p).map_smul c v
@[simp] theorem deviation_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V) (p : A) :
    S.deviation 0 v p = v := by simp [deviation_def]
@[simp] theorem deviation_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.deviation u 0 p = 0 := (S.deviationLinear u p).map_zero

/-- The discrete vector dissociation $\mathrm{D}_u v(p) = \mathrm{G}_u v(p) - v$. -/
def dissociation (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : V :=
  S.deviation u v p - v

/-- Definitional unfolding lemma for `PointwiseAffineSpace.dissociation`. -/
theorem dissociation_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.dissociation u v p = S.deviation u v p - v := rfl

/-- Explicit transition formula for discrete dissociation:
`S.dissociation u v p = S.transition p (S.step p u) v - v`. -/
theorem dissociation_eq_transition_sub (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.dissociation u v p = S.transition p (S.step p u) v - v := rfl

/-- The discrete vector dissociation `v ↦ S.dissociation u v p` as a bundled `K`-linear map. -/
def dissociationLinear (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) : V →ₗ[K] V :=
  S.deviationLinear u p - LinearMap.id

@[simp, grind =] theorem dissociationLinear_apply (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.dissociationLinear u p v = S.dissociation u v p := rfl
theorem dissociation_add_right (S : PointwiseAffineSpace K V VecV A) (u v₁ v₂ : V) (p : A) :
    S.dissociation u (v₁ + v₂) p = S.dissociation u v₁ p + S.dissociation u v₂ p :=
  (S.dissociationLinear u p).map_add v₁ v₂
theorem dissociation_sub_right (S : PointwiseAffineSpace K V VecV A) (u v₁ v₂ : V) (p : A) :
    S.dissociation u (v₁ - v₂) p = S.dissociation u v₁ p - S.dissociation u v₂ p :=
  (S.dissociationLinear u p).map_sub v₁ v₂
theorem dissociation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v : V)
    (p : A) : S.dissociation u (c • v) p = c • S.dissociation u v p :=
  (S.dissociationLinear u p).map_smul c v
@[simp] theorem dissociation_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V) (p : A) :
    S.dissociation 0 v p = 0 := by simp [dissociation_def]
@[simp] theorem dissociation_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.dissociation u 0 p = 0 := (S.dissociationLinear u p).map_zero

/-- The translation-space deviation $\vec{\mathrm{G}}_u v(p) = p(\mathrm{G}_u v(p))$. -/
def transDeviation (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : VecV :=
  S.frame p (S.deviation u v p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transDeviation`. -/
theorem transDeviation_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDeviation u v p = S.frame p (S.deviation u v p) := rfl

@[simp, grind =] theorem transDeviation_eq_frame_step (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.transDeviation u v p = S.frame (S.step p u) v := by
  rw [transDeviation_def, deviation_def, S.frame_transition]

/-- The translation-space deviation `v ↦ S.transDeviation u v p` as a bundled `K`-linear map. -/
def transDeviationLinear (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) : V →ₗ[K] VecV :=
  (S.frame p).toLinearMap.comp (S.deviationLinear u p)

@[simp, grind =] theorem transDeviationLinear_apply (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.transDeviationLinear u p v = S.transDeviation u v p := rfl
theorem transDeviation_add_right (S : PointwiseAffineSpace K V VecV A) (u v₁ v₂ : V) (p : A) :
    S.transDeviation u (v₁ + v₂) p = S.transDeviation u v₁ p + S.transDeviation u v₂ p :=
  (S.transDeviationLinear u p).map_add v₁ v₂
theorem transDeviation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v : V)
    (p : A) : S.transDeviation u (c • v) p = c • S.transDeviation u v p :=
  (S.transDeviationLinear u p).map_smul c v
theorem transDeviation_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V) (p : A) :
    S.transDeviation 0 v p = S.frame p v := by simp
theorem transDeviation_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.transDeviation u 0 p = 0 := (S.transDeviationLinear u p).map_zero

/-- The translation-space dissociation $\vec{\mathrm{D}}_u v(p) = p(\mathrm{D}_u v(p))$. -/
def transDissociation (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : VecV :=
  S.frame p (S.dissociation u v p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transDissociation`. -/
theorem transDissociation_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDissociation u v p = S.frame p (S.dissociation u v p) := rfl

/-- Difference formula for translation-space dissociation:
`S.transDissociation u v p = S.frame (S.step p u) v - S.frame p v`. -/
theorem transDissociation_eq_sub (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDissociation u v p = S.frame (S.step p u) v - S.frame p v := by
  rw [transDissociation_def, dissociation_def, map_sub, ← transDeviation_def,
    transDeviation_eq_frame_step]

/-- The translation-space dissociation `v ↦ S.transDissociation u v p` as a bundled `K`-linear
map. -/
def transDissociationLinear (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    V →ₗ[K] VecV :=
  (S.frame p).toLinearMap.comp (S.dissociationLinear u p)

@[simp, grind =] theorem transDissociationLinear_apply (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.transDissociationLinear u p v = S.transDissociation u v p := rfl
theorem transDissociation_add_right (S : PointwiseAffineSpace K V VecV A) (u v₁ v₂ : V) (p : A) :
    S.transDissociation u (v₁ + v₂) p = S.transDissociation u v₁ p + S.transDissociation u v₂ p :=
  (S.transDissociationLinear u p).map_add v₁ v₂
theorem transDissociation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v : V)
    (p : A) : S.transDissociation u (c • v) p = c • S.transDissociation u v p :=
  (S.transDissociationLinear u p).map_smul c v
@[simp] theorem transDissociation_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V)
    (p : A) : S.transDissociation 0 v p = 0 := by simp [transDissociation_def]
@[simp] theorem transDissociation_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V)
    (p : A) : S.transDissociation u 0 p = 0 := (S.transDissociationLinear u p).map_zero

/-- The discrete affine curvature of `S` at `p`, given by `(u, v) ↦ S.dissociation u v p`. -/
def discreteCurvature (S : PointwiseAffineSpace K V VecV A) (p : A) (u v : V) : V :=
  S.dissociation u v p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.discreteCurvature`. -/
theorem discreteCurvature_def (S : PointwiseAffineSpace K V VecV A) (p : A) (u v : V) :
    S.discreteCurvature p u v = S.dissociation u v p := rfl

/-- The discrete affine connection `p ↦ S.discreteCurvature p` on `S`. -/
def discreteConnection (S : PointwiseAffineSpace K V VecV A) : A → V → V → V :=
  S.discreteCurvature

/-- Definitional unfolding lemma for `PointwiseAffineSpace.discreteConnection`. -/
theorem discreteConnection_def (S : PointwiseAffineSpace K V VecV A) :
    S.discreteConnection = S.discreteCurvature := rfl

/-- A pointwise affine space is affine flat if and only if its discrete dissociation vanishes
everywhere. -/
theorem isAffineFlat_iff_dissociation_eq_zero (S : PointwiseAffineSpace K V VecV A) :
    S.IsAffineFlat ↔ ∀ (p : A) (u v : V), S.dissociation u v p = 0 := by
  simpa [dissociation_eq_transition_sub] using S.isAffineFlat_iff_transition_step_sub

/-- A pointwise affine space is affine flat if and only if its translation-space dissociation
vanishes everywhere. -/
theorem isAffineFlat_iff_transDissociation_eq_zero (S : PointwiseAffineSpace K V VecV A) :
    S.IsAffineFlat ↔ ∀ (p : A) (u v : V), S.transDissociation u v p = 0 := by
  simpa [transDissociation_eq_sub] using S.isAffineFlat_iff_frame_step_sub

theorem deviation_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A} (hS : S.IsAffineFlat)
    (u v : V) (p : A) : S.deviation u v p = v :=
  sub_eq_zero.mp ((S.isAffineFlat_iff_dissociation_eq_zero.mp hS) p u v)

theorem dissociation_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A} (hS : S.IsAffineFlat)
    (u v : V) (p : A) : S.dissociation u v p = 0 :=
  (S.isAffineFlat_iff_dissociation_eq_zero.mp hS) p u v

theorem transDissociation_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v : V) (p : A) : S.transDissociation u v p = 0 :=
  (S.isAffineFlat_iff_transDissociation_eq_zero.mp hS) p u v

/-- The once-iterated vector deviation $\mathrm{G}_u(\mathrm{G}_v w)(p)$. -/
def iterDeviation (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : V :=
  S.deviation u (S.deviation v w p) p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.iterDeviation`. -/
theorem iterDeviation_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.iterDeviation u v w p = S.deviation u (S.deviation v w p) p := rfl

/-- Transition formula for iterated deviation. -/
theorem iterDeviation_eq_transition (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.iterDeviation u v w p =
      S.transition p (S.step p u) (S.transition p (S.step p v) w) := rfl

/-- The once-iterated vector dissociation $\mathrm{D}_u(\mathrm{D}_v w)(p)$. -/
def iterDissociation (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : V :=
  S.dissociation u (S.dissociation v w p) p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.iterDissociation`. -/
theorem iterDissociation_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.iterDissociation u v w p = S.dissociation u (S.dissociation v w p) p := rfl

/-- Expansion of iterated dissociation in terms of deviations. -/
theorem iterDissociation_eq (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.iterDissociation u v w p =
      S.iterDeviation u v w p - S.deviation u w p - S.deviation v w p + w := by
  rw [iterDissociation_def, dissociation_def, dissociation_def, deviation_sub_right,
    ← iterDeviation_def]
  abel

/-- The translation-space iterated deviation $\vec{\mathrm{G}}_u(\mathrm{G}_v w)(p)$. -/
def transIterDeviation (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : VecV :=
  S.frame p (S.iterDeviation u v w p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transIterDeviation`. -/
theorem transIterDeviation_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transIterDeviation u v w p = S.frame p (S.iterDeviation u v w p) := rfl

theorem transIterDeviation_eq_frame_step (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) : S.transIterDeviation u v w p = S.frame (S.step p u) (S.deviation v w p) := by
  rw [transIterDeviation_def, iterDeviation_def, ← transDeviation_def, transDeviation_eq_frame_step]

/-- The translation-space iterated dissociation $\vec{\mathrm{D}}_u(\mathrm{D}_v w)(p)$. -/
def transIterDissociation (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : VecV :=
  S.frame p (S.iterDissociation u v w p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transIterDissociation`. -/
theorem transIterDissociation_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transIterDissociation u v w p = S.frame p (S.iterDissociation u v w p) := rfl

theorem transIterDissociation_eq_transDissociation (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.transIterDissociation u v w p = S.transDissociation u (S.dissociation v w p) p := rfl

theorem iterDeviation_add_right (S : PointwiseAffineSpace K V VecV A) (u v w₁ w₂ : V) (p : A) :
    S.iterDeviation u v (w₁ + w₂) p = S.iterDeviation u v w₁ p + S.iterDeviation u v w₂ p := by
  simp only [iterDeviation_def, deviation_add_right]

theorem iterDeviation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v w : V)
    (p : A) : S.iterDeviation u v (c • w) p = c • S.iterDeviation u v w p := by
  simp only [iterDeviation_def, deviation_smul_right]

theorem iterDissociation_add_right (S : PointwiseAffineSpace K V VecV A) (u v w₁ w₂ : V)
    (p : A) :
    S.iterDissociation u v (w₁ + w₂) p =
      S.iterDissociation u v w₁ p + S.iterDissociation u v w₂ p := by
  simp only [iterDissociation_def, dissociation_add_right]

theorem iterDissociation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v w : V)
    (p : A) : S.iterDissociation u v (c • w) p = c • S.iterDissociation u v w p := by
  simp only [iterDissociation_def, dissociation_smul_right]

theorem transIterDeviation_add_right (S : PointwiseAffineSpace K V VecV A) (u v w₁ w₂ : V)
    (p : A) :
    S.transIterDeviation u v (w₁ + w₂) p =
      S.transIterDeviation u v w₁ p + S.transIterDeviation u v w₂ p := by
  simp only [transIterDeviation_def, iterDeviation_add_right, map_add]

theorem transIterDeviation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v w : V)
    (p : A) : S.transIterDeviation u v (c • w) p = c • S.transIterDeviation u v w p := by
  simp only [transIterDeviation_def, iterDeviation_smul_right, map_smul]

theorem transIterDissociation_add_right (S : PointwiseAffineSpace K V VecV A) (u v w₁ w₂ : V)
    (p : A) :
    S.transIterDissociation u v (w₁ + w₂) p =
      S.transIterDissociation u v w₁ p + S.transIterDissociation u v w₂ p := by
  simp only [transIterDissociation_def, iterDissociation_add_right, map_add]

theorem transIterDissociation_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K)
    (u v w : V) (p : A) :
    S.transIterDissociation u v (c • w) p = c • S.transIterDissociation u v w p := by
  simp only [transIterDissociation_def, iterDissociation_smul_right, map_smul]

@[simp] theorem iterDeviation_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V) (p : A) :
    S.iterDeviation 0 v w p = S.deviation v w p := by simp [iterDeviation_def]
@[simp] theorem iterDeviation_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.iterDeviation u 0 w p = S.deviation u w p := by simp [iterDeviation_def]
@[simp] theorem iterDeviation_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.iterDeviation u v 0 p = 0 := by simp [iterDeviation_def]
@[simp] theorem iterDissociation_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V) (p : A) :
    S.iterDissociation 0 v w p = 0 := by simp [iterDissociation_def]
@[simp] theorem iterDissociation_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.iterDissociation u 0 w p = 0 := by simp [iterDissociation_def]
@[simp] theorem iterDissociation_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : S.iterDissociation u v 0 p = 0 := by simp [iterDissociation_def]
@[simp] theorem transIterDissociation_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V)
    (p : A) : S.transIterDissociation 0 v w p = 0 := by simp [transIterDissociation_def]
@[simp] theorem transIterDissociation_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V)
    (p : A) : S.transIterDissociation u 0 w p = 0 := by simp [transIterDissociation_def]
@[simp] theorem transIterDissociation_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : S.transIterDissociation u v 0 p = 0 := by simp [transIterDissociation_def]

/-- The point displacement $\mathrm{M}_u v(p) = (p + \overline{u}) + \overline{v}$. -/
def displacement (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : A :=
  S.step (S.step p u) v

/-- Definitional unfolding lemma for `PointwiseAffineSpace.displacement`. -/
theorem displacement_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.displacement u v p = S.step (S.step p u) v := rfl

/-- Point displacement expressed via translation-space deviation:
`S.displacement u v p = S.transDeviation u v p +ᵥ S.step p u`. -/
theorem displacement_eq_vadd_transDeviation (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : S.displacement u v p = S.transDeviation u v p +ᵥ S.step p u := by
  rw [displacement_def, S.step_def, transDeviation_eq_frame_step]

/-- The once-iterated point displacement $\mathrm{M}_{uv} w(p)$. -/
def iterDisplacement (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : A :=
  S.transDeviation u (S.deviation v w p) p +ᵥ S.displacement u v p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.iterDisplacement`. -/
theorem iterDisplacement_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.iterDisplacement u v w p = S.transDeviation u (S.deviation v w p) p +ᵥ S.displacement u v p :=
  rfl

/-- Difference between an iterated displacement and the underlying displacement equals the
translation-space iterated deviation. -/
theorem iterDisplacement_vsub_displacement (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) :
    S.iterDisplacement u v w p -ᵥ S.displacement u v p = S.transIterDeviation u v w p := by
  rw [iterDisplacement_def, vadd_vsub, transIterDeviation_def, iterDeviation_def,
    ← transDeviation_def]

/-- Parallel-transport identity: recovering the discrete deviation `S.deviation u v p` from the
displacement interval `(S.step p u) ⋯ (S.displacement u v p)`. -/
theorem frame_symm_displacement_vsub_step (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : (S.frame p).symm (S.displacement u v p -ᵥ S.step p u) = S.deviation u v p := by
  rw [displacement_eq_vadd_transDeviation, vadd_vsub, transDeviation_def,
    LinearEquiv.symm_apply_apply]

end Algebraic

section Canonical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[simp] theorem canonical_deviation (u v x : V) :
    (PointwiseAffineSpace.canonical K V).deviation u v x = v := by simp [deviation_def]
@[simp] theorem canonical_dissociation (u v x : V) :
    (PointwiseAffineSpace.canonical K V).dissociation u v x = 0 := by simp [dissociation_def]
theorem canonical_transDeviation (u v x : V) :
    (PointwiseAffineSpace.canonical K V).transDeviation u v x = v := by simp
@[simp] theorem canonical_transDissociation (u v x : V) :
    (PointwiseAffineSpace.canonical K V).transDissociation u v x = 0 := by
  simp [transDissociation_def]

end Canonical

/-! ### Section 4.2: Infinitesimal dissociation and differentiability -/

section Infinitesimal

variable {K V VecV A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]

/-- Predicate asserting that the pointwise affine space `S` has infinitesimal dissociation
(pseudo-derivative) `d` of `v` with respect to `u` at `p`, meaning
`τ⁻¹ • S.dissociation (τ • u) v p → d` along `nhdsWithin 0 {0}ᶜ`. -/
def HasPseudoDerivAt (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) (d : V) :
    Prop :=
  Filter.Tendsto (fun τ : K ↦ τ⁻¹ • S.dissociation (τ • u) v p) (nhdsWithin 0 {0}ᶜ) (nhds d)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.HasPseudoDerivAt`. -/
theorem hasPseudoDerivAt_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) (d : V) :
    S.HasPseudoDerivAt u v p d ↔
      Filter.Tendsto (fun τ : K ↦ τ⁻¹ • S.dissociation (τ • u) v p)
        (nhdsWithin 0 {0}ᶜ) (nhds d) := Iff.rfl

/-- Equivalence between `HasPseudoDerivAt` and Mathlib's `HasDerivAt` at `0` for the curve
`τ ↦ S.dissociation (τ • u) v p`. -/
theorem hasPseudoDerivAt_iff_hasDerivAt (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) (d : V) :
    S.HasPseudoDerivAt u v p d ↔ HasDerivAt (fun τ : K ↦ S.dissociation (τ • u) v p) d 0 := by
  rw [hasPseudoDerivAt_def, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, dissociation_zero_left, sub_zero]

/-- The infinitesimal dissociation (pseudo-derivative) $\Delta_u v(p)$ of `v` with respect to `u`
at `p`, defined as `deriv (fun τ : K ↦ S.dissociation (τ • u) v p) 0`. -/
noncomputable def pseudoDeriv (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : V :=
  deriv (fun τ : K ↦ S.dissociation (τ • u) v p) 0

/-- Definitional unfolding lemma for `PointwiseAffineSpace.pseudoDeriv`. -/
theorem pseudoDeriv_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.pseudoDeriv u v p = deriv (fun τ : K ↦ S.dissociation (τ • u) v p) 0 := rfl

theorem HasPseudoDerivAt.pseudoDeriv_eq {S : PointwiseAffineSpace K V VecV A}
    {u v : V} {p : A} {d : V} (h : S.HasPseudoDerivAt u v p d) : S.pseudoDeriv u v p = d :=
  ((hasPseudoDerivAt_iff_hasDerivAt S u v p d).mp h).deriv

theorem HasPseudoDerivAt.unique {S : PointwiseAffineSpace K V VecV A}
    {u v : V} {p : A} {d₁ d₂ : V}
    (h₁ : S.HasPseudoDerivAt u v p d₁) (h₂ : S.HasPseudoDerivAt u v p d₂) : d₁ = d₂ :=
  h₁.pseudoDeriv_eq.symm.trans h₂.pseudoDeriv_eq

@[simp] theorem hasPseudoDerivAt_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V) (p : A) :
    S.HasPseudoDerivAt 0 v p 0 := by rw [hasPseudoDerivAt_def]; simp

@[simp] theorem hasPseudoDerivAt_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.HasPseudoDerivAt u 0 p 0 := by rw [hasPseudoDerivAt_def]; simp

@[simp] theorem pseudoDeriv_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V) (p : A) :
    S.pseudoDeriv 0 v p = 0 := (S.hasPseudoDerivAt_zero_left v p).pseudoDeriv_eq

@[simp] theorem pseudoDeriv_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.pseudoDeriv u 0 p = 0 := (S.hasPseudoDerivAt_zero_right u p).pseudoDeriv_eq

theorem HasPseudoDerivAt.add_right {S : PointwiseAffineSpace K V VecV A}
    {u v₁ v₂ : V} {p : A} {d₁ d₂ : V}
    (h₁ : S.HasPseudoDerivAt u v₁ p d₁) (h₂ : S.HasPseudoDerivAt u v₂ p d₂) :
    S.HasPseudoDerivAt u (v₁ + v₂) p (d₁ + d₂) := by
  rw [hasPseudoDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢
  have hsum := h₁.add h₂
  have hfun : (fun τ : K ↦ S.dissociation (τ • u) v₁ p) +
      (fun τ : K ↦ S.dissociation (τ • u) v₂ p) =
      fun τ : K ↦ S.dissociation (τ • u) (v₁ + v₂) p := by
    funext τ; exact (S.dissociation_add_right (τ • u) v₁ v₂ p).symm
  rwa [hfun] at hsum

theorem HasPseudoDerivAt.smul_right {S : PointwiseAffineSpace K V VecV A}
    {u v : V} {p : A} {d : V} (h : S.HasPseudoDerivAt u v p d) (c : K) :
    S.HasPseudoDerivAt u (c • v) p (c • d) := by
  rw [hasPseudoDerivAt_def] at h ⊢
  refine (((continuous_const_smul c).tendsto d).comp h).congr fun τ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_comm, ← S.dissociation_smul_right c (τ • u) v p]

theorem HasPseudoDerivAt.smul_left {S : PointwiseAffineSpace K V VecV A}
    {u v : V} {p : A} {d : V} (h : S.HasPseudoDerivAt u v p d) (c : K) :
    S.HasPseudoDerivAt (c • u) v p (c • d) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [hasPseudoDerivAt_def] at h ⊢
    have hmul : Filter.Tendsto (fun τ : K ↦ c * τ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc0 : Filter.Tendsto (fun τ : K ↦ c * τ) (nhds 0) (nhds 0) := by
          simpa using (continuous_const_mul c).tendsto (0 : K)
        exact hc0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ; exact mul_ne_zero hc hτ
    refine (((continuous_const_smul c).tendsto d).comp (h.comp hmul)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _
    dsimp only [Function.comp_apply]
    rw [smul_smul, mul_inv_rev, mul_comm τ⁻¹ c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
      mul_comm c τ, mul_smul]

/-- Scalar homogeneity of `pseudoDeriv` in its left vector argument `u`, unconditionally without
assuming differentiability. -/
theorem pseudoDeriv_smul_left (S : PointwiseAffineSpace K V VecV A) (c : K) (u v : V)
    (p : A) : S.pseudoDeriv (c • u) v p = c • S.pseudoDeriv u v p := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : ∃ d : V, S.HasPseudoDerivAt u v p d
    · obtain ⟨d, hd⟩ := hd
      rw [hd.pseudoDeriv_eq, (hd.smul_left c).pseudoDeriv_eq]
    · have hnot₁ : ¬ DifferentiableAt K (fun τ : K ↦ S.dissociation (τ • u) v p) 0 := by
        rintro ⟨f', hf'⟩
        exact hd ⟨f' 1, (hasPseudoDerivAt_iff_hasDerivAt S u v p (f' 1)).mpr hf'.hasDerivAt⟩
      have hnot₂ : ¬ DifferentiableAt K (fun τ : K ↦ S.dissociation (τ • (c • u)) v p) 0 := by
        rintro ⟨f', hf'⟩
        have h' := ((hasPseudoDerivAt_iff_hasDerivAt S (c • u) v p (f' 1)).mpr
          hf'.hasDerivAt).smul_left c⁻¹
        rw [inv_smul_smul₀ hc] at h'
        exact hd ⟨c⁻¹ • f' 1, h'⟩
      rw [pseudoDeriv_def, pseudoDeriv_def, deriv_zero_of_not_differentiableAt hnot₁,
        deriv_zero_of_not_differentiableAt hnot₂, smul_zero]

theorem hasPseudoDerivAt_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v : V) (p : A) : S.HasPseudoDerivAt u v p 0 := by
  rw [hasPseudoDerivAt_def]; simp [dissociation_of_isAffineFlat hS]

@[simp]
theorem pseudoDeriv_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v : V) (p : A) : S.pseudoDeriv u v p = 0 :=
  (hasPseudoDerivAt_of_isAffineFlat hS u v p).pseudoDeriv_eq

/-- A pointwise affine space `S` is differentiable if the pseudo-derivative
`S.pseudoDeriv u v p` exists everywhere and is `K`-bilinear in `(u, v)`. -/
def IsDifferentiable (S : PointwiseAffineSpace K V VecV A) : Prop :=
  (∀ (p : A) (u v : V), ∃ d : V, S.HasPseudoDerivAt u v p d) ∧
  (∀ (p : A) (u₁ u₂ v : V),
    S.pseudoDeriv (u₁ + u₂) v p = S.pseudoDeriv u₁ v p + S.pseudoDeriv u₂ v p) ∧
  (∀ (p : A) (c : K) (u v : V), S.pseudoDeriv (c • u) v p = c • S.pseudoDeriv u v p) ∧
  (∀ (p : A) (u v₁ v₂ : V),
    S.pseudoDeriv u (v₁ + v₂) p = S.pseudoDeriv u v₁ p + S.pseudoDeriv u v₂ p) ∧
  (∀ (p : A) (c : K) (u v : V), S.pseudoDeriv u (c • v) p = c • S.pseudoDeriv u v p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.IsDifferentiable`. -/
theorem isDifferentiable_def (S : PointwiseAffineSpace K V VecV A) :
    S.IsDifferentiable ↔
      (∀ (p : A) (u v : V), ∃ d : V, S.HasPseudoDerivAt u v p d) ∧
      (∀ (p : A) (u₁ u₂ v : V),
        S.pseudoDeriv (u₁ + u₂) v p = S.pseudoDeriv u₁ v p + S.pseudoDeriv u₂ v p) ∧
      (∀ (p : A) (c : K) (u v : V), S.pseudoDeriv (c • u) v p = c • S.pseudoDeriv u v p) ∧
      (∀ (p : A) (u v₁ v₂ : V),
        S.pseudoDeriv u (v₁ + v₂) p = S.pseudoDeriv u v₁ p + S.pseudoDeriv u v₂ p) ∧
      (∀ (p : A) (c : K) (u v : V), S.pseudoDeriv u (c • v) p = c • S.pseudoDeriv u v p) :=
  Iff.rfl

theorem IsDifferentiable.hasPseudoDerivAt {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) (u v : V) (p : A) :
    S.HasPseudoDerivAt u v p (S.pseudoDeriv u v p) := by
  obtain ⟨d, hd⟩ := hS.1 p u v; rwa [hd.pseudoDeriv_eq]

theorem IsDifferentiable.pseudoDeriv_add_left {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) (u₁ u₂ v : V) (p : A) :
    S.pseudoDeriv (u₁ + u₂) v p = S.pseudoDeriv u₁ v p + S.pseudoDeriv u₂ v p := hS.2.1 p u₁ u₂ v

theorem IsDifferentiable.pseudoDeriv_smul_left {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) (c : K) (u v : V) (p : A) :
    S.pseudoDeriv (c • u) v p = c • S.pseudoDeriv u v p := hS.2.2.1 p c u v

theorem IsDifferentiable.pseudoDeriv_add_right {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) (u v₁ v₂ : V) (p : A) :
    S.pseudoDeriv u (v₁ + v₂) p = S.pseudoDeriv u v₁ p + S.pseudoDeriv u v₂ p :=
  hS.2.2.2.1 p u v₁ v₂

theorem IsDifferentiable.pseudoDeriv_smul_right {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) (c : K) (u v : V) (p : A) :
    S.pseudoDeriv u (c • v) p = c • S.pseudoDeriv u v p := hS.2.2.2.2 p c u v

/-- The pseudo-derivative `(u, v) ↦ S.pseudoDeriv u v p` as a bundled `K`-bilinear map when `S`
is differentiable. -/
noncomputable def pseudoDerivBilinear (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) : V →ₗ[K] V →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦ S.pseudoDeriv u v p
      map_add' := fun v₁ v₂ ↦ hS.pseudoDeriv_add_right u v₁ v₂ p
      map_smul' := fun c v ↦ hS.pseudoDeriv_smul_right c u v p }
  map_add' u₁ u₂ := by ext v; exact hS.pseudoDeriv_add_left u₁ u₂ v p
  map_smul' c u := by ext v; exact hS.pseudoDeriv_smul_left c u v p

@[simp, grind =]
theorem pseudoDerivBilinear_apply (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) (u v : V) :
    S.pseudoDerivBilinear hS p u v = S.pseudoDeriv u v p := rfl

theorem isDifferentiable_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) : S.IsDifferentiable :=
  ⟨fun p u v ↦ ⟨0, hasPseudoDerivAt_of_isAffineFlat hS u v p⟩,
    fun _ _ _ _ ↦ by simp [hS], fun _ _ _ _ ↦ by simp [hS],
    fun _ _ _ _ ↦ by simp [hS], fun _ _ _ _ ↦ by simp [hS]⟩

/-- Continuity consequence: if `S.HasPseudoDerivAt u v p d`, then
`S.dissociation (τ • u) v p → 0` as `τ → 0` along `nhds 0`. -/
theorem HasPseudoDerivAt.tendsto_dissociation_zero
    {S : PointwiseAffineSpace K V VecV A} {u v : V} {p : A} {d : V}
    (h : S.HasPseudoDerivAt u v p d) :
    Filter.Tendsto (fun τ : K ↦ S.dissociation (τ • u) v p) (nhds 0) (nhds 0) := by
  simpa using ((hasPseudoDerivAt_iff_hasDerivAt S u v p d).mp h).continuousAt.tendsto

/-- Continuity consequence along `nhdsWithin 0 {0}ᶜ`: if `S.HasPseudoDerivAt u v p d`, then
`S.dissociation (τ • u) v p → 0` as `τ → 0` along `nhdsWithin 0 {0}ᶜ`. -/
theorem HasPseudoDerivAt.tendsto_dissociation_zero_within
    {S : PointwiseAffineSpace K V VecV A} {u v : V} {p : A} {d : V}
    (h : S.HasPseudoDerivAt u v p d) :
    Filter.Tendsto (fun τ : K ↦ S.dissociation (τ • u) v p) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  h.tendsto_dissociation_zero.mono_left nhdsWithin_le_nhds

/-- Continuity consequence on a differentiable pointwise affine space:
`S.dissociation (τ • u) v p → 0` as `τ → 0` along `nhds 0`. -/
theorem IsDifferentiable.tendsto_dissociation_zero
    {S : PointwiseAffineSpace K V VecV A} (hS : S.IsDifferentiable) (u v : V) (p : A) :
    Filter.Tendsto (fun τ : K ↦ S.dissociation (τ • u) v p) (nhds 0) (nhds 0) :=
  (hS.hasPseudoDerivAt u v p).tendsto_dissociation_zero

/-- The infinitesimal affine curvature of `S` at `p`, given by `(u, v) ↦ S.pseudoDeriv u v p`.
-/
noncomputable def infinitesimalCurvature (S : PointwiseAffineSpace K V VecV A) (p : A)
    (u v : V) : V := S.pseudoDeriv u v p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.infinitesimalCurvature`. -/
theorem infinitesimalCurvature_def (S : PointwiseAffineSpace K V VecV A) (p : A) (u v : V) :
    S.infinitesimalCurvature p u v = S.pseudoDeriv u v p := rfl

/-- The infinitesimal affine connection `p ↦ S.infinitesimalCurvature p` on `S`. -/
noncomputable def infinitesimalConnection (S : PointwiseAffineSpace K V VecV A) :
    A → V → V → V := S.infinitesimalCurvature

/-- Definitional unfolding lemma for `PointwiseAffineSpace.infinitesimalConnection`. -/
theorem infinitesimalConnection_def (S : PointwiseAffineSpace K V VecV A) :
    S.infinitesimalConnection = S.infinitesimalCurvature := rfl

/-- If the pseudo-derivative `S.pseudoDeriv u v p` exists everywhere and is additive in `u`,
then it is `K`-bilinear in `(u, v)` and hence `S` is differentiable. -/
theorem isDifferentiable_of_additive_left {S : PointwiseAffineSpace K V VecV A}
    (hex : ∀ (p : A) (u v : V), ∃ d : V, S.HasPseudoDerivAt u v p d)
    (hadd : ∀ (p : A) (u₁ u₂ v : V),
      S.pseudoDeriv (u₁ + u₂) v p = S.pseudoDeriv u₁ v p + S.pseudoDeriv u₂ v p) :
    S.IsDifferentiable := by
  refine ⟨hex, hadd, fun p c u v ↦ S.pseudoDeriv_smul_left c u v p, ?_, ?_⟩
  · intro p u v₁ v₂
    obtain ⟨d₁, hd₁⟩ := hex p u v₁; obtain ⟨d₂, hd₂⟩ := hex p u v₂
    rw [hd₁.pseudoDeriv_eq, hd₂.pseudoDeriv_eq, (hd₁.add_right hd₂).pseudoDeriv_eq]
  · intro p c u v
    obtain ⟨d, hd⟩ := hex p u v
    rw [hd.pseudoDeriv_eq, (hd.smul_right c).pseudoDeriv_eq]

/-- Predicate asserting that `S` has second-order pseudo-derivative `d` for `(u, v, w)` at `p`,
defined as `S.HasPseudoDerivAt u (S.pseudoDeriv v w p) p d`. -/
noncomputable def HasSecondPseudoDerivAt (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) (d : V) : Prop :=
  S.HasPseudoDerivAt u (S.pseudoDeriv v w p) p d

/-- Definitional unfolding lemma for `PointwiseAffineSpace.HasSecondPseudoDerivAt`. -/
theorem hasSecondPseudoDerivAt_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A)
    (d : V) :
    S.HasSecondPseudoDerivAt u v w p d ↔ S.HasPseudoDerivAt u (S.pseudoDeriv v w p) p d := Iff.rfl

/-- The second-order pseudo-derivative $\Delta_u(\Delta_v w)(p)$. -/
noncomputable def secondPseudoDeriv (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) : V :=
  S.pseudoDeriv u (S.pseudoDeriv v w p) p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.secondPseudoDeriv`. -/
theorem secondPseudoDeriv_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.secondPseudoDeriv u v w p = S.pseudoDeriv u (S.pseudoDeriv v w p) p := rfl

theorem HasSecondPseudoDerivAt.secondPseudoDeriv_eq {S : PointwiseAffineSpace K V VecV A}
    {u v w : V} {p : A} {d : V} (h : S.HasSecondPseudoDerivAt u v w p d) :
    S.secondPseudoDeriv u v w p = d := HasPseudoDerivAt.pseudoDeriv_eq h

theorem HasSecondPseudoDerivAt.unique {S : PointwiseAffineSpace K V VecV A}
    {u v w : V} {p : A} {d₁ d₂ : V} (h₁ : S.HasSecondPseudoDerivAt u v w p d₁)
    (h₂ : S.HasSecondPseudoDerivAt u v w p d₂) : d₁ = d₂ :=
  h₁.secondPseudoDeriv_eq.symm.trans h₂.secondPseudoDeriv_eq

@[simp]
theorem secondPseudoDeriv_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V) (p : A) :
    S.secondPseudoDeriv 0 v w p = 0 := by simp [secondPseudoDeriv_def]

@[simp]
theorem secondPseudoDeriv_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.secondPseudoDeriv u 0 w p = 0 := by simp [secondPseudoDeriv_def]

@[simp]
theorem secondPseudoDeriv_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.secondPseudoDeriv u v 0 p = 0 := by simp [secondPseudoDeriv_def]

@[simp]
theorem secondPseudoDeriv_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v w : V) (p : A) : S.secondPseudoDeriv u v w p = 0 := by
  simp [secondPseudoDeriv_def, hS]

/-- A pointwise affine space `S` is twice differentiable if it is differentiable and its
second-order pseudo-derivative exists everywhere and is `K`-trilinear in `(u, v, w)`. -/
def IsTwiceDifferentiable (S : PointwiseAffineSpace K V VecV A) : Prop :=
  S.IsDifferentiable ∧
  (∀ (p : A) (u v w : V), ∃ d : V, S.HasSecondPseudoDerivAt u v w p d) ∧
  (∀ (p : A) (u₁ u₂ v w : V), S.secondPseudoDeriv (u₁ + u₂) v w p =
    S.secondPseudoDeriv u₁ v w p + S.secondPseudoDeriv u₂ v w p) ∧
  (∀ (p : A) (c : K) (u v w : V),
    S.secondPseudoDeriv (c • u) v w p = c • S.secondPseudoDeriv u v w p) ∧
  (∀ (p : A) (u v₁ v₂ w : V), S.secondPseudoDeriv u (v₁ + v₂) w p =
    S.secondPseudoDeriv u v₁ w p + S.secondPseudoDeriv u v₂ w p) ∧
  (∀ (p : A) (c : K) (u v w : V),
    S.secondPseudoDeriv u (c • v) w p = c • S.secondPseudoDeriv u v w p) ∧
  (∀ (p : A) (u v w₁ w₂ : V), S.secondPseudoDeriv u v (w₁ + w₂) p =
    S.secondPseudoDeriv u v w₁ p + S.secondPseudoDeriv u v w₂ p) ∧
  (∀ (p : A) (c : K) (u v w : V),
    S.secondPseudoDeriv u v (c • w) p = c • S.secondPseudoDeriv u v w p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.IsTwiceDifferentiable`. -/
theorem isTwiceDifferentiable_def (S : PointwiseAffineSpace K V VecV A) :
    S.IsTwiceDifferentiable ↔
      S.IsDifferentiable ∧
      (∀ (p : A) (u v w : V), ∃ d : V, S.HasSecondPseudoDerivAt u v w p d) ∧
      (∀ (p : A) (u₁ u₂ v w : V), S.secondPseudoDeriv (u₁ + u₂) v w p =
        S.secondPseudoDeriv u₁ v w p + S.secondPseudoDeriv u₂ v w p) ∧
      (∀ (p : A) (c : K) (u v w : V),
        S.secondPseudoDeriv (c • u) v w p = c • S.secondPseudoDeriv u v w p) ∧
      (∀ (p : A) (u v₁ v₂ w : V), S.secondPseudoDeriv u (v₁ + v₂) w p =
        S.secondPseudoDeriv u v₁ w p + S.secondPseudoDeriv u v₂ w p) ∧
      (∀ (p : A) (c : K) (u v w : V),
        S.secondPseudoDeriv u (c • v) w p = c • S.secondPseudoDeriv u v w p) ∧
      (∀ (p : A) (u v w₁ w₂ : V), S.secondPseudoDeriv u v (w₁ + w₂) p =
        S.secondPseudoDeriv u v w₁ p + S.secondPseudoDeriv u v w₂ p) ∧
      (∀ (p : A) (c : K) (u v w : V),
        S.secondPseudoDeriv u v (c • w) p = c • S.secondPseudoDeriv u v w p) := Iff.rfl

/-- Every differentiable pointwise affine space is automatically twice differentiable, since
`S.pseudoDeriv v w p` lies in `V` and is bilinear in `(v, w)`. -/
theorem IsDifferentiable.isTwiceDifferentiable {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) : S.IsTwiceDifferentiable := by
  refine ⟨hS, fun p u v w ↦ ⟨S.secondPseudoDeriv u v w p,
    hS.hasPseudoDerivAt u (S.pseudoDeriv v w p) p⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p u₁ u₂ v w ↦ hS.pseudoDeriv_add_left u₁ u₂ (S.pseudoDeriv v w p) p
  · exact fun p c u v w ↦ hS.pseudoDeriv_smul_left c u (S.pseudoDeriv v w p) p
  · intro p u v₁ v₂ w
    simp only [secondPseudoDeriv_def, hS.pseudoDeriv_add_left, hS.pseudoDeriv_add_right]
  · intro p c u v w
    simp only [secondPseudoDeriv_def, hS.pseudoDeriv_smul_left, hS.pseudoDeriv_smul_right]
  · intro p u v w₁ w₂
    simp only [secondPseudoDeriv_def, hS.pseudoDeriv_add_right]
  · intro p c u v w
    simp only [secondPseudoDeriv_def, hS.pseudoDeriv_smul_right]

/-- The second-order pseudo-derivative `(u, v, w) ↦ S.secondPseudoDeriv u v w p` as a bundled
`K`-trilinear map when `S` is differentiable. -/
noncomputable def secondPseudoDerivTrilinear (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) : V →ₗ[K] V →ₗ[K] V →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ S.secondPseudoDeriv u v w p
          map_add' := fun w₁ w₂ ↦ hS.isTwiceDifferentiable.2.2.2.2.2.2.1 p u v w₁ w₂
          map_smul' := fun c w ↦ hS.isTwiceDifferentiable.2.2.2.2.2.2.2 p c u v w }
      map_add' := fun v₁ v₂ ↦ by ext w; exact hS.isTwiceDifferentiable.2.2.2.2.1 p u v₁ v₂ w
      map_smul' := fun c v ↦ by ext w; exact hS.isTwiceDifferentiable.2.2.2.2.2.1 p c u v w }
  map_add' u₁ u₂ := by ext v w; exact hS.isTwiceDifferentiable.2.2.1 p u₁ u₂ v w
  map_smul' c u := by ext v w; exact hS.isTwiceDifferentiable.2.2.2.1 p c u v w

@[simp, grind =]
theorem secondPseudoDerivTrilinear_apply (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) (u v w : V) :
    S.secondPseudoDerivTrilinear hS p u v w = S.secondPseudoDeriv u v w p := rfl

end Infinitesimal

section CanonicalInfinitesimal

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

theorem pseudoDeriv_canonical (u v x : V) :
    (PointwiseAffineSpace.canonical K V).pseudoDeriv u v x = 0 :=
  pseudoDeriv_of_isAffineFlat isAffineFlat_canonical u v x

theorem secondPseudoDeriv_canonical (u v w x : V) :
    (PointwiseAffineSpace.canonical K V).secondPseudoDeriv u v w x = 0 :=
  secondPseudoDeriv_of_isAffineFlat isAffineFlat_canonical u v w x

theorem isDifferentiable_canonical :
    (PointwiseAffineSpace.canonical K V).IsDifferentiable :=
  isDifferentiable_of_isAffineFlat isAffineFlat_canonical

end CanonicalInfinitesimal

/-! ### Section 5: Skew-curvature — torsion, affine Riemann curvature, and cumulative curvature -/

section DiscreteSkewCurvature

variable {K V VecV A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]

/-! #### Section 5.1: Discrete torsion -/

/-- The discrete torsion $\mathrm{T}_{uv}(p) = \mathrm{D}_u v(p) - \mathrm{D}_v u(p)$. -/
def discreteTorsion (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : V :=
  S.dissociation u v p - S.dissociation v u p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.discreteTorsion`. -/
theorem discreteTorsion_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.discreteTorsion u v p = S.dissociation u v p - S.dissociation v u p := rfl

/-- The translation-space discrete torsion $\vec{\mathrm{T}}_{uv}(p) = p(\mathrm{T}_{uv}(p))$. -/
def transDiscreteTorsion (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : VecV :=
  S.frame p (S.discreteTorsion u v p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transDiscreteTorsion`. -/
theorem transDiscreteTorsion_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDiscreteTorsion u v p = S.frame p (S.discreteTorsion u v p) := rfl

theorem transDiscreteTorsion_eq_sub (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDiscreteTorsion u v p = S.transDissociation u v p - S.transDissociation v u p := by
  rw [transDiscreteTorsion_def, discreteTorsion_def, map_sub, transDissociation_def,
    transDissociation_def]

theorem discreteTorsion_swap (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.discreteTorsion v u p = -S.discreteTorsion u v p := by
  rw [discreteTorsion_def, discreteTorsion_def, neg_sub]
theorem discreteTorsion_add_swap (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.discreteTorsion u v p + S.discreteTorsion v u p = 0 := by
  rw [discreteTorsion_swap S u v p, add_neg_cancel]
@[simp] theorem discreteTorsion_self (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.discreteTorsion u u p = 0 := sub_self _
@[simp] theorem discreteTorsion_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V) (p : A) :
    S.discreteTorsion 0 v p = 0 := by simp [discreteTorsion_def]
@[simp] theorem discreteTorsion_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.discreteTorsion u 0 p = 0 := by simp [discreteTorsion_def]

theorem transDiscreteTorsion_swap (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDiscreteTorsion v u p = -S.transDiscreteTorsion u v p := by
  rw [transDiscreteTorsion_def, discreteTorsion_swap, map_neg, ← transDiscreteTorsion_def]
theorem transDiscreteTorsion_add_swap (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.transDiscreteTorsion u v p + S.transDiscreteTorsion v u p = 0 := by
  rw [transDiscreteTorsion_swap S u v p, add_neg_cancel]
@[simp] theorem transDiscreteTorsion_self (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.transDiscreteTorsion u u p = 0 := by simp [transDiscreteTorsion_def]
@[simp] theorem transDiscreteTorsion_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V)
    (p : A) : S.transDiscreteTorsion 0 v p = 0 := by simp [transDiscreteTorsion_def]
@[simp] theorem transDiscreteTorsion_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V)
    (p : A) : S.transDiscreteTorsion u 0 p = 0 := by simp [transDiscreteTorsion_def]

theorem discreteTorsion_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v : V) (p : A) : S.discreteTorsion u v p = 0 := by
  simp [discreteTorsion_def, dissociation_of_isAffineFlat hS]

/-- The displacement bracket $[\mathrm{M}_u v(p)] = \mathrm{M}_u v(p) \leftarrow \mathrm{M}_v u(p)$.
-/
def displacementBracket (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) : VecV :=
  S.displacement u v p -ᵥ S.displacement v u p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.displacementBracket`. -/
theorem displacementBracket_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.displacementBracket u v p = S.displacement u v p -ᵥ S.displacement v u p := rfl

/-- Geometric interpretation of discrete torsion: the translation-space discrete torsion equals
the displacement bracket `S.displacement u v p -ᵥ S.displacement v u p`. -/
theorem transDiscreteTorsion_eq_displacementBracket (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.transDiscreteTorsion u v p = S.displacementBracket u v p := by
  rw [transDiscreteTorsion_eq_sub, transDissociation_eq_sub, transDissociation_eq_sub,
    displacementBracket_def, displacement_def, displacement_def, S.step_def, S.step_def,
    S.step_def, S.step_def, vadd_vadd, vadd_vadd, vadd_vsub_vadd_cancel_right]
  abel

/-! #### Section 5.2: Discrete affine Riemann curvature -/

/-- The discrete affine Riemann curvature
$\mathrm{R}_{uvw}(p) = \mathrm{D}_u(\mathrm{D}_v w)(p) - \mathrm{D}_v(\mathrm{D}_u w)(p)$. -/
def discreteRiemann (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : V :=
  S.iterDissociation u v w p - S.iterDissociation v u w p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.discreteRiemann`. -/
theorem discreteRiemann_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.discreteRiemann u v w p = S.iterDissociation u v w p - S.iterDissociation v u w p := rfl

/-- The translation-space discrete affine Riemann curvature
$\vec{\mathrm{R}}_{uvw}(p) = p(\mathrm{R}_{uvw}(p))$. -/
def transDiscreteRiemann (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) : VecV :=
  S.frame p (S.discreteRiemann u v w p)

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transDiscreteRiemann`. -/
theorem transDiscreteRiemann_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transDiscreteRiemann u v w p = S.frame p (S.discreteRiemann u v w p) := rfl

theorem transDiscreteRiemann_eq_sub (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transDiscreteRiemann u v w p =
      S.transDissociation u (S.dissociation v w p) p -
        S.transDissociation v (S.dissociation u w p) p := by
  rw [transDiscreteRiemann_def, discreteRiemann_def, map_sub, ← transIterDissociation_def,
    ← transIterDissociation_def, transIterDissociation_eq_transDissociation,
    transIterDissociation_eq_transDissociation]

theorem discreteRiemann_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.discreteRiemann v u w p = -S.discreteRiemann u v w p := by
  rw [discreteRiemann_def, discreteRiemann_def, neg_sub]
theorem discreteRiemann_add_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.discreteRiemann u v w p + S.discreteRiemann v u w p = 0 := by
  rw [discreteRiemann_swap S u v w p, add_neg_cancel]
@[simp] theorem discreteRiemann_self (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.discreteRiemann u u w p = 0 := sub_self _
theorem discreteRiemann_add_right (S : PointwiseAffineSpace K V VecV A) (u v w₁ w₂ : V) (p : A) :
    S.discreteRiemann u v (w₁ + w₂) p =
      S.discreteRiemann u v w₁ p + S.discreteRiemann u v w₂ p := by
  simp only [discreteRiemann_def, iterDissociation_add_right]; abel
theorem discreteRiemann_smul_right (S : PointwiseAffineSpace K V VecV A) (c : K) (u v w : V)
    (p : A) : S.discreteRiemann u v (c • w) p = c • S.discreteRiemann u v w p := by
  simp only [discreteRiemann_def, iterDissociation_smul_right, smul_sub]
@[simp] theorem discreteRiemann_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V) (p : A) :
    S.discreteRiemann 0 v w p = 0 := by simp [discreteRiemann_def]
@[simp] theorem discreteRiemann_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.discreteRiemann u 0 w p = 0 := by simp [discreteRiemann_def]
@[simp] theorem discreteRiemann_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.discreteRiemann u v 0 p = 0 := by simp [discreteRiemann_def]

theorem transDiscreteRiemann_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transDiscreteRiemann v u w p = -S.transDiscreteRiemann u v w p := by
  rw [transDiscreteRiemann_def, discreteRiemann_swap, map_neg, ← transDiscreteRiemann_def]
theorem transDiscreteRiemann_add_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transDiscreteRiemann u v w p + S.transDiscreteRiemann v u w p = 0 := by
  rw [transDiscreteRiemann_swap S u v w p, add_neg_cancel]
@[simp] theorem transDiscreteRiemann_self (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.transDiscreteRiemann u u w p = 0 := by simp [transDiscreteRiemann_def]
@[simp] theorem transDiscreteRiemann_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V)
    (p : A) : S.transDiscreteRiemann 0 v w p = 0 := by simp [transDiscreteRiemann_def]
@[simp] theorem transDiscreteRiemann_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V)
    (p : A) : S.transDiscreteRiemann u 0 w p = 0 := by simp [transDiscreteRiemann_def]
@[simp] theorem transDiscreteRiemann_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : S.transDiscreteRiemann u v 0 p = 0 := by simp [transDiscreteRiemann_def]

theorem discreteRiemann_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v w : V) (p : A) : S.discreteRiemann u v w p = 0 := by
  simp [discreteRiemann_def, iterDissociation_def, dissociation_of_isAffineFlat hS]

/-- Discrete affine Riemann curvature expressed directly in terms of iterated deviations:
`S.discreteRiemann u v w p = S.iterDeviation u v w p - S.iterDeviation v u w p`. -/
theorem discreteRiemann_eq_iterDeviation_sub (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.discreteRiemann u v w p = S.iterDeviation u v w p - S.iterDeviation v u w p := by
  rw [discreteRiemann_def, iterDissociation_eq, iterDissociation_eq]; abel

/-- The iterated displacement bracket
$[\mathrm{M}_{uv} w(p)] = \mathrm{M}_{uv} w(p) \leftarrow \mathrm{M}_{vu} w(p)$. -/
def iterDisplacementBracket (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    VecV :=
  S.iterDisplacement u v w p -ᵥ S.iterDisplacement v u w p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.iterDisplacementBracket`. -/
theorem iterDisplacementBracket_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.iterDisplacementBracket u v w p =
      S.iterDisplacement u v w p -ᵥ S.iterDisplacement v u w p := rfl

/-- Geometric interpretation of discrete affine Riemann curvature via the iterated and
first-order displacement brackets. -/
theorem transDiscreteRiemann_eq_iterDisplacementBracket_sub
    (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transDiscreteRiemann u v w p =
      S.iterDisplacementBracket u v w p - S.displacementBracket u v p := by
  rw [iterDisplacementBracket_def, displacementBracket_def,
    vsub_sub_vsub_eq (S.iterDisplacement u v w p) (S.iterDisplacement v u w p)
      (S.displacement v u p) (S.displacement u v p),
    iterDisplacement_vsub_displacement, iterDisplacement_vsub_displacement,
    transIterDeviation_def, transIterDeviation_def, ← map_sub,
    ← discreteRiemann_eq_iterDeviation_sub, transDiscreteRiemann_def]

/-! #### Section 5.3: Discrete cumulative second-order skew-curvature -/

/-- The discrete cumulative second-order curvature
$\mathrm{C}_{uvw}(p) = \mathrm{T}_{uv}(p) + \mathrm{R}_{uvw}(p)$. -/
def discreteCumulativeCurvature (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    V :=
  S.discreteTorsion u v p + S.discreteRiemann u v w p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.discreteCumulativeCurvature`. -/
theorem discreteCumulativeCurvature_def (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) :
    S.discreteCumulativeCurvature u v w p = S.discreteTorsion u v p + S.discreteRiemann u v w p :=
  rfl

/-- The translation-space discrete cumulative curvature
$\vec{\mathrm{C}}_{uvw}(p) = p(\mathrm{C}_{uvw}(p))$. -/
def transDiscreteCumulativeCurvature (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) : VecV :=
  S.frame p (S.discreteCumulativeCurvature u v w p)

/-- Definitional unfolding lemma for
`PointwiseAffineSpace.transDiscreteCumulativeCurvature`. -/
theorem transDiscreteCumulativeCurvature_def (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) :
    S.transDiscreteCumulativeCurvature u v w p =
      S.frame p (S.discreteCumulativeCurvature u v w p) := rfl

theorem transDiscreteCumulativeCurvature_eq_add (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.transDiscreteCumulativeCurvature u v w p =
      S.transDiscreteTorsion u v p + S.transDiscreteRiemann u v w p := by
  rw [transDiscreteCumulativeCurvature_def, discreteCumulativeCurvature_def, map_add,
    transDiscreteTorsion_def, transDiscreteRiemann_def]

/-- Geometric interpretation of discrete cumulative second-order curvature: its translation-space
variant equals the iterated displacement bracket `S.iterDisplacementBracket u v w p`. -/
theorem transDiscreteCumulativeCurvature_eq_iterDisplacementBracket
    (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.transDiscreteCumulativeCurvature u v w p = S.iterDisplacementBracket u v w p := by
  rw [transDiscreteCumulativeCurvature_eq_add, transDiscreteTorsion_eq_displacementBracket,
    transDiscreteRiemann_eq_iterDisplacementBracket_sub, add_sub_cancel]

theorem discreteCumulativeCurvature_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) : S.discreteCumulativeCurvature v u w p = -S.discreteCumulativeCurvature u v w p := by
  rw [discreteCumulativeCurvature_def, discreteCumulativeCurvature_def, discreteTorsion_swap,
    discreteRiemann_swap, neg_add]
theorem discreteCumulativeCurvature_add_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) :
    S.discreteCumulativeCurvature u v w p + S.discreteCumulativeCurvature v u w p = 0 := by
  rw [discreteCumulativeCurvature_swap S u v w p, add_neg_cancel]
@[simp] theorem discreteCumulativeCurvature_self (S : PointwiseAffineSpace K V VecV A) (u w : V)
    (p : A) : S.discreteCumulativeCurvature u u w p = 0 := by simp [discreteCumulativeCurvature_def]
@[simp] theorem discreteCumulativeCurvature_zero_left (S : PointwiseAffineSpace K V VecV A)
    (v w : V) (p : A) : S.discreteCumulativeCurvature 0 v w p = 0 := by
  simp [discreteCumulativeCurvature_def]
@[simp] theorem discreteCumulativeCurvature_zero_mid (S : PointwiseAffineSpace K V VecV A)
    (u w : V) (p : A) : S.discreteCumulativeCurvature u 0 w p = 0 := by
  simp [discreteCumulativeCurvature_def]

/-- Evaluating discrete cumulative curvature at `w = 0` yields the discrete torsion
`S.discreteTorsion u v p`. -/
@[simp] theorem discreteCumulativeCurvature_zero_right (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) : S.discreteCumulativeCurvature u v 0 p = S.discreteTorsion u v p := by
  simp [discreteCumulativeCurvature_def]

/-- Sharp vanishing criterion in the third slot: `S.discreteCumulativeCurvature u v 0 p = 0` if
and only if `S.discreteTorsion u v p = 0`. -/
theorem discreteCumulativeCurvature_zero_right_eq_zero_iff
    (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.discreteCumulativeCurvature u v 0 p = 0 ↔ S.discreteTorsion u v p = 0 := by simp

theorem transDiscreteCumulativeCurvature_swap (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.transDiscreteCumulativeCurvature v u w p = -S.transDiscreteCumulativeCurvature u v w p := by
  rw [transDiscreteCumulativeCurvature_def, discreteCumulativeCurvature_swap, map_neg,
    ← transDiscreteCumulativeCurvature_def]
theorem transDiscreteCumulativeCurvature_add_swap (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.transDiscreteCumulativeCurvature u v w p +
      S.transDiscreteCumulativeCurvature v u w p = 0 := by
  rw [transDiscreteCumulativeCurvature_swap S u v w p, add_neg_cancel]
@[simp] theorem transDiscreteCumulativeCurvature_self (S : PointwiseAffineSpace K V VecV A)
    (u w : V) (p : A) : S.transDiscreteCumulativeCurvature u u w p = 0 := by
  simp [transDiscreteCumulativeCurvature_def]
@[simp] theorem transDiscreteCumulativeCurvature_zero_left (S : PointwiseAffineSpace K V VecV A)
    (v w : V) (p : A) : S.transDiscreteCumulativeCurvature 0 v w p = 0 := by
  simp [transDiscreteCumulativeCurvature_def]
@[simp] theorem transDiscreteCumulativeCurvature_zero_mid (S : PointwiseAffineSpace K V VecV A)
    (u w : V) (p : A) : S.transDiscreteCumulativeCurvature u 0 w p = 0 := by
  simp [transDiscreteCumulativeCurvature_def]
@[simp] theorem transDiscreteCumulativeCurvature_zero_right (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) :
    S.transDiscreteCumulativeCurvature u v 0 p = S.transDiscreteTorsion u v p := by
  simp [transDiscreteCumulativeCurvature_def, transDiscreteTorsion_def]

/-- Cycle identity relating discrete Riemann curvature, cumulative curvature, and torsion:
`S.discreteRiemann u v w p = S.discreteCumulativeCurvature u v w p - S.discreteTorsion u v p`. -/
theorem discreteRiemann_eq_discreteCumulativeCurvature_sub
    (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.discreteRiemann u v w p =
      S.discreteCumulativeCurvature u v w p - S.discreteTorsion u v p := by
  rw [discreteCumulativeCurvature_def, add_sub_cancel_left]

theorem discreteCumulativeCurvature_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v w : V) (p : A) :
    S.discreteCumulativeCurvature u v w p = 0 := by
  rw [discreteCumulativeCurvature_def, discreteTorsion_of_isAffineFlat hS,
    discreteRiemann_of_isAffineFlat hS, add_zero]

end DiscreteSkewCurvature

section CanonicalDiscreteSkew

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[simp] theorem canonical_discreteTorsion (u v x : V) :
    (PointwiseAffineSpace.canonical K V).discreteTorsion u v x = 0 :=
  discreteTorsion_of_isAffineFlat isAffineFlat_canonical u v x
@[simp] theorem canonical_transDiscreteTorsion (u v x : V) :
    (PointwiseAffineSpace.canonical K V).transDiscreteTorsion u v x = 0 := by
  simp [transDiscreteTorsion_def]
@[simp] theorem canonical_discreteRiemann (u v w x : V) :
    (PointwiseAffineSpace.canonical K V).discreteRiemann u v w x = 0 :=
  discreteRiemann_of_isAffineFlat isAffineFlat_canonical u v w x
@[simp] theorem canonical_discreteCumulativeCurvature (u v w x : V) :
    (PointwiseAffineSpace.canonical K V).discreteCumulativeCurvature u v w x = 0 :=
  discreteCumulativeCurvature_of_isAffineFlat isAffineFlat_canonical u v w x

end CanonicalDiscreteSkew

section InfinitesimalSkewCurvature

variable {K V VecV A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]

/-! #### Infinitesimal torsion, Riemann curvature, and cumulative curvature -/

/-- The infinitesimal torsion $T_{uv}(p) = \Delta_u v(p) - \Delta_v u(p)$. -/
noncomputable def infinitesimalTorsion (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : V :=
  S.pseudoDeriv u v p - S.pseudoDeriv v u p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.infinitesimalTorsion`. -/
theorem infinitesimalTorsion_def (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.infinitesimalTorsion u v p = S.pseudoDeriv u v p - S.pseudoDeriv v u p := rfl

theorem infinitesimalTorsion_swap (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.infinitesimalTorsion v u p = -S.infinitesimalTorsion u v p := by
  rw [infinitesimalTorsion_def, infinitesimalTorsion_def, neg_sub]
theorem infinitesimalTorsion_add_swap (S : PointwiseAffineSpace K V VecV A) (u v : V) (p : A) :
    S.infinitesimalTorsion u v p + S.infinitesimalTorsion v u p = 0 := by
  rw [infinitesimalTorsion_swap S u v p, add_neg_cancel]
@[simp] theorem infinitesimalTorsion_self (S : PointwiseAffineSpace K V VecV A) (u : V) (p : A) :
    S.infinitesimalTorsion u u p = 0 := sub_self _
@[simp] theorem infinitesimalTorsion_zero_left (S : PointwiseAffineSpace K V VecV A) (v : V)
    (p : A) : S.infinitesimalTorsion 0 v p = 0 := by simp [infinitesimalTorsion_def]
@[simp] theorem infinitesimalTorsion_zero_right (S : PointwiseAffineSpace K V VecV A) (u : V)
    (p : A) : S.infinitesimalTorsion u 0 p = 0 := by simp [infinitesimalTorsion_def]

theorem infinitesimalTorsion_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v : V) (p : A) : S.infinitesimalTorsion u v p = 0 := by
  simp [infinitesimalTorsion_def, hS]

/-- The infinitesimal torsion `(u, v) ↦ S.infinitesimalTorsion u v p` as a bundled
`(2,1)`-tensor (bilinear map `V →ₗ[K] V →ₗ[K] V`) when `S` is differentiable. -/
noncomputable def infinitesimalTorsionBilinear (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) : V →ₗ[K] V →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦ S.infinitesimalTorsion u v p
      map_add' := fun v₁ v₂ ↦ by
        simp only [infinitesimalTorsion_def, hS.pseudoDeriv_add_right, hS.pseudoDeriv_add_left]
        abel
      map_smul' := fun c v ↦ by
        simp only [infinitesimalTorsion_def, hS.pseudoDeriv_smul_right,
          hS.pseudoDeriv_smul_left, RingHom.id_apply, smul_sub] }
  map_add' u₁ u₂ := by
    ext v
    simp only [infinitesimalTorsion_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      hS.pseudoDeriv_add_left, hS.pseudoDeriv_add_right]
    abel
  map_smul' c u := by
    ext v
    simp only [infinitesimalTorsion_def, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, hS.pseudoDeriv_smul_left, hS.pseudoDeriv_smul_right, smul_sub]

@[simp, grind =]
theorem infinitesimalTorsionBilinear_apply (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) (u v : V) :
    S.infinitesimalTorsionBilinear hS p u v = S.infinitesimalTorsion u v p := rfl

/-- The infinitesimal affine Riemann curvature
$R_{uvw}(p) = \Delta_u(\Delta_v w)(p) - \Delta_v(\Delta_u w)(p)$. -/
noncomputable def infinitesimalRiemann (S : PointwiseAffineSpace K V VecV A) (u v w : V)
    (p : A) : V :=
  S.secondPseudoDeriv u v w p - S.secondPseudoDeriv v u w p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.infinitesimalRiemann`. -/
theorem infinitesimalRiemann_def (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.infinitesimalRiemann u v w p = S.secondPseudoDeriv u v w p - S.secondPseudoDeriv v u w p :=
  rfl

theorem infinitesimalRiemann_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.infinitesimalRiemann v u w p = -S.infinitesimalRiemann u v w p := by
  rw [infinitesimalRiemann_def, infinitesimalRiemann_def, neg_sub]
theorem infinitesimalRiemann_add_swap (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.infinitesimalRiemann u v w p + S.infinitesimalRiemann v u w p = 0 := by
  rw [infinitesimalRiemann_swap S u v w p, add_neg_cancel]
@[simp] theorem infinitesimalRiemann_self (S : PointwiseAffineSpace K V VecV A) (u w : V) (p : A) :
    S.infinitesimalRiemann u u w p = 0 := sub_self _
@[simp] theorem infinitesimalRiemann_zero_left (S : PointwiseAffineSpace K V VecV A) (v w : V)
    (p : A) : S.infinitesimalRiemann 0 v w p = 0 := by simp [infinitesimalRiemann_def]
@[simp] theorem infinitesimalRiemann_zero_mid (S : PointwiseAffineSpace K V VecV A) (u w : V)
    (p : A) : S.infinitesimalRiemann u 0 w p = 0 := by simp [infinitesimalRiemann_def]
@[simp] theorem infinitesimalRiemann_zero_right (S : PointwiseAffineSpace K V VecV A) (u v : V)
    (p : A) : S.infinitesimalRiemann u v 0 p = 0 := by simp [infinitesimalRiemann_def]

theorem infinitesimalRiemann_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v w : V) (p : A) : S.infinitesimalRiemann u v w p = 0 := by
  simp [infinitesimalRiemann_def, hS]

/-- The infinitesimal affine Riemann curvature `(u, v, w) ↦ S.infinitesimalRiemann u v w p` as
a bundled `(3,1)`-tensor (trilinear map `V →ₗ[K] V →ₗ[K] V →ₗ[K] V`) when `S` is
differentiable. -/
noncomputable def infinitesimalRiemannTrilinear (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) : V →ₗ[K] V →ₗ[K] V →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ S.infinitesimalRiemann u v w p
          map_add' := fun w₁ w₂ ↦ by
            simp only [infinitesimalRiemann_def, ← secondPseudoDerivTrilinear_apply S hS p,
              map_add]
            abel
          map_smul' := fun c w ↦ by
            simp only [infinitesimalRiemann_def, ← secondPseudoDerivTrilinear_apply S hS p,
              map_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun v₁ v₂ ↦ by
        ext w
        simp only [infinitesimalRiemann_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ← secondPseudoDerivTrilinear_apply S hS p, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c v ↦ by
        ext w
        simp only [infinitesimalRiemann_def, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          LinearMap.smul_apply, ← secondPseudoDerivTrilinear_apply S hS p, map_smul,
          LinearMap.smul_apply, smul_sub] }
  map_add' u₁ u₂ := by
    ext v w
    simp only [infinitesimalRiemann_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ← secondPseudoDerivTrilinear_apply S hS p, map_add, LinearMap.add_apply]
    abel
  map_smul' c u := by
    ext v w
    simp only [infinitesimalRiemann_def, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, ← secondPseudoDerivTrilinear_apply S hS p, map_smul,
      LinearMap.smul_apply, smul_sub]

@[simp, grind =]
theorem infinitesimalRiemannTrilinear_apply (S : PointwiseAffineSpace K V VecV A)
    (hS : S.IsDifferentiable) (p : A) (u v w : V) :
    S.infinitesimalRiemannTrilinear hS p u v w = S.infinitesimalRiemann u v w p := rfl

/-- The infinitesimal cumulative second-order skew-curvature
$C_{uvw}(p) = T_{uv}(p) + R_{uvw}(p)$. -/
noncomputable def infinitesimalCumulativeCurvature (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) : V :=
  S.infinitesimalTorsion u v p + S.infinitesimalRiemann u v w p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.infinitesimalCumulativeCurvature`. -/
theorem infinitesimalCumulativeCurvature_def (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.infinitesimalCumulativeCurvature u v w p =
      S.infinitesimalTorsion u v p + S.infinitesimalRiemann u v w p := rfl

theorem infinitesimalCumulativeCurvature_swap (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.infinitesimalCumulativeCurvature v u w p = -S.infinitesimalCumulativeCurvature u v w p := by
  rw [infinitesimalCumulativeCurvature_def, infinitesimalCumulativeCurvature_def,
    infinitesimalTorsion_swap, infinitesimalRiemann_swap, neg_add]
theorem infinitesimalCumulativeCurvature_add_swap (S : PointwiseAffineSpace K V VecV A)
    (u v w : V) (p : A) :
    S.infinitesimalCumulativeCurvature u v w p +
      S.infinitesimalCumulativeCurvature v u w p = 0 := by
  rw [infinitesimalCumulativeCurvature_swap S u v w p, add_neg_cancel]
@[simp] theorem infinitesimalCumulativeCurvature_self (S : PointwiseAffineSpace K V VecV A)
    (u w : V) (p : A) : S.infinitesimalCumulativeCurvature u u w p = 0 := by
  simp [infinitesimalCumulativeCurvature_def]
@[simp] theorem infinitesimalCumulativeCurvature_zero_left (S : PointwiseAffineSpace K V VecV A)
    (v w : V) (p : A) : S.infinitesimalCumulativeCurvature 0 v w p = 0 := by
  simp [infinitesimalCumulativeCurvature_def]
@[simp] theorem infinitesimalCumulativeCurvature_zero_mid (S : PointwiseAffineSpace K V VecV A)
    (u w : V) (p : A) : S.infinitesimalCumulativeCurvature u 0 w p = 0 := by
  simp [infinitesimalCumulativeCurvature_def]

/-- Evaluating infinitesimal cumulative curvature at `w = 0` yields the infinitesimal torsion
`S.infinitesimalTorsion u v p`. -/
@[simp] theorem infinitesimalCumulativeCurvature_zero_right (S : PointwiseAffineSpace K V VecV A)
    (u v : V) (p : A) :
    S.infinitesimalCumulativeCurvature u v 0 p = S.infinitesimalTorsion u v p := by
  simp [infinitesimalCumulativeCurvature_def]

/-- Sharp additivity criterion in the third slot: for a differentiable pointwise affine space,
`w ↦ S.infinitesimalCumulativeCurvature u v w p` is additive if and only if
`S.infinitesimalTorsion u v p = 0`. -/
theorem infinitesimalCumulativeCurvature_add_right_iff_torsion_eq_zero
    {S : PointwiseAffineSpace K V VecV A} (hS : S.IsDifferentiable) (u v : V) (p : A) :
    (∀ w₁ w₂ : V,
      S.infinitesimalCumulativeCurvature u v (w₁ + w₂) p =
        S.infinitesimalCumulativeCurvature u v w₁ p +
          S.infinitesimalCumulativeCurvature u v w₂ p) ↔
      S.infinitesimalTorsion u v p = 0 := by
  constructor
  · intro hadd
    have h0 := hadd 0 0
    simp only [add_zero, infinitesimalCumulativeCurvature_zero_right] at h0
    exact add_eq_left.mp h0.symm
  · intro ht w₁ w₂
    simp only [infinitesimalCumulativeCurvature_def, ht, zero_add,
      ← infinitesimalRiemannTrilinear_apply S hS p u v, map_add]

theorem infinitesimalRiemann_eq_infinitesimalCumulativeCurvature_sub
    (S : PointwiseAffineSpace K V VecV A) (u v w : V) (p : A) :
    S.infinitesimalRiemann u v w p =
      S.infinitesimalCumulativeCurvature u v w p - S.infinitesimalTorsion u v p := by
  rw [infinitesimalCumulativeCurvature_def, add_sub_cancel_left]

theorem infinitesimalCumulativeCurvature_of_isAffineFlat {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsAffineFlat) (u v w : V) (p : A) :
    S.infinitesimalCumulativeCurvature u v w p = 0 := by
  rw [infinitesimalCumulativeCurvature_def, infinitesimalTorsion_of_isAffineFlat hS,
    infinitesimalRiemann_of_isAffineFlat hS, add_zero]

end InfinitesimalSkewCurvature

section CanonicalInfinitesimalSkew

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

@[simp] theorem canonical_infinitesimalTorsion (u v x : V) :
    (PointwiseAffineSpace.canonical K V).infinitesimalTorsion u v x = 0 :=
  infinitesimalTorsion_of_isAffineFlat isAffineFlat_canonical u v x
@[simp] theorem canonical_infinitesimalRiemann (u v w x : V) :
    (PointwiseAffineSpace.canonical K V).infinitesimalRiemann u v w x = 0 :=
  infinitesimalRiemann_of_isAffineFlat isAffineFlat_canonical u v w x
@[simp] theorem canonical_infinitesimalCumulativeCurvature (u v w x : V) :
    (PointwiseAffineSpace.canonical K V).infinitesimalCumulativeCurvature u v w x = 0 :=
  infinitesimalCumulativeCurvature_of_isAffineFlat isAffineFlat_canonical u v w x

end CanonicalInfinitesimalSkew

/-! ### Section 6: Curvature-field substitutions -/

section FieldSubstitutions

variable {K V VecV A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]

/-- Pseudo-derivative $\Delta_{\boldsymbol{u}} v(p)$ of a constant vector `v` along a vector
field `uField : A → V` at `p`. -/
noncomputable def pseudoDerivVecLeft (S : PointwiseAffineSpace K V VecV A) (uField : A → V)
    (v : V) (p : A) : V := S.pseudoDeriv (uField p) v p

@[simp, grind =] theorem pseudoDerivVecLeft_def (S : PointwiseAffineSpace K V VecV A)
    (uField : A → V) (v : V) (p : A) :
    S.pseudoDerivVecLeft uField v p = S.pseudoDeriv (uField p) v p := rfl

/-- Pseudo-derivative $\Delta_u \boldsymbol{v}(p)$ of a vector field `vField : A → V` with
respect to a vector `u` at `p`. -/
noncomputable def pseudoDerivVecRight (S : PointwiseAffineSpace K V VecV A) (u : V)
    (vField : A → V) (p : A) : V := S.pseudoDeriv u (vField p) p

@[simp, grind =] theorem pseudoDerivVecRight_def (S : PointwiseAffineSpace K V VecV A) (u : V)
    (vField : A → V) (p : A) : S.pseudoDerivVecRight u vField p = S.pseudoDeriv u (vField p) p :=
  rfl

/-- Pseudo-derivative $\Delta_{\boldsymbol{u}} \boldsymbol{v}(p)$ of a vector field `vField`
along a vector field `uField` at `p`. -/
noncomputable def pseudoDerivField (S : PointwiseAffineSpace K V VecV A)
    (uField vField : A → V) (p : A) : V := S.pseudoDeriv (uField p) (vField p) p

@[simp, grind =] theorem pseudoDerivField_def (S : PointwiseAffineSpace K V VecV A)
    (uField vField : A → V) (p : A) :
    S.pseudoDerivField uField vField p = S.pseudoDeriv (uField p) (vField p) p := rfl

/-- Infinitesimal torsion $T_{\boldsymbol{u}\boldsymbol{v}}(p)$ evaluated on vector fields
`uField` and `vField` at `p`. -/
noncomputable def torsionField (S : PointwiseAffineSpace K V VecV A) (uField vField : A → V)
    (p : A) : V := S.infinitesimalTorsion (uField p) (vField p) p

@[simp, grind =] theorem torsionField_def (S : PointwiseAffineSpace K V VecV A)
    (uField vField : A → V) (p : A) :
    S.torsionField uField vField p = S.infinitesimalTorsion (uField p) (vField p) p := rfl

/-- Infinitesimal affine Riemann curvature $R_{\boldsymbol{u}\boldsymbol{v}\boldsymbol{w}}(p)$
evaluated on vector fields `uField`, `vField`, and `wField` at `p`. -/
noncomputable def riemannField (S : PointwiseAffineSpace K V VecV A)
    (uField vField wField : A → V) (p : A) : V :=
  S.infinitesimalRiemann (uField p) (vField p) (wField p) p

@[simp, grind =] theorem riemannField_def (S : PointwiseAffineSpace K V VecV A)
    (uField vField wField : A → V) (p : A) :
    S.riemannField uField vField wField p =
      S.infinitesimalRiemann (uField p) (vField p) (wField p) p := rfl

/-- Infinitesimal cumulative curvature $C_{\boldsymbol{u}\boldsymbol{v}\boldsymbol{w}}(p)$
evaluated on vector fields `uField`, `vField`, and `wField` at `p`. -/
noncomputable def cumulativeCurvatureField (S : PointwiseAffineSpace K V VecV A)
    (uField vField wField : A → V) (p : A) : V :=
  S.infinitesimalCumulativeCurvature (uField p) (vField p) (wField p) p

@[simp, grind =] theorem cumulativeCurvatureField_def (S : PointwiseAffineSpace K V VecV A)
    (uField vField wField : A → V) (p : A) :
    S.cumulativeCurvatureField uField vField wField p =
      S.infinitesimalCumulativeCurvature (uField p) (vField p) (wField p) p := rfl

/-- Pointwise locality: `S.pseudoDerivVecLeft uField v p` depends only on `uField p`. -/
theorem pseudoDerivVecLeft_congr_eval (S : PointwiseAffineSpace K V VecV A)
    {uField₁ uField₂ : A → V} {v : V} {p : A} (hu : uField₁ p = uField₂ p) :
    S.pseudoDerivVecLeft uField₁ v p = S.pseudoDerivVecLeft uField₂ v p := by simp [hu]

/-- Pointwise locality: `S.pseudoDerivVecRight u vField p` depends only on `vField p`. -/
theorem pseudoDerivVecRight_congr_eval (S : PointwiseAffineSpace K V VecV A)
    {u : V} {vField₁ vField₂ : A → V} {p : A} (hv : vField₁ p = vField₂ p) :
    S.pseudoDerivVecRight u vField₁ p = S.pseudoDerivVecRight u vField₂ p := by simp [hv]

/-- Pointwise locality: `S.pseudoDerivField uField vField p` depends only on `uField p` and
`vField p`. -/
theorem pseudoDerivField_congr_eval (S : PointwiseAffineSpace K V VecV A)
    {uField₁ uField₂ vField₁ vField₂ : A → V} {p : A}
    (hu : uField₁ p = uField₂ p) (hv : vField₁ p = vField₂ p) :
    S.pseudoDerivField uField₁ vField₁ p = S.pseudoDerivField uField₂ vField₂ p := by simp [hu, hv]

/-- Pointwise locality: `S.torsionField uField vField p` depends only on `uField p` and
`vField p`. -/
theorem torsionField_congr_eval (S : PointwiseAffineSpace K V VecV A)
    {uField₁ uField₂ vField₁ vField₂ : A → V} {p : A}
    (hu : uField₁ p = uField₂ p) (hv : vField₁ p = vField₂ p) :
    S.torsionField uField₁ vField₁ p = S.torsionField uField₂ vField₂ p := by simp [hu, hv]

/-- Pointwise locality: `S.riemannField uField vField wField p` depends only on the field values
at `p`. -/
theorem riemannField_congr_eval (S : PointwiseAffineSpace K V VecV A)
    {uField₁ uField₂ vField₁ vField₂ wField₁ wField₂ : A → V} {p : A}
    (hu : uField₁ p = uField₂ p) (hv : vField₁ p = vField₂ p) (hw : wField₁ p = wField₂ p) :
    S.riemannField uField₁ vField₁ wField₁ p = S.riemannField uField₂ vField₂ wField₂ p := by
  simp [hu, hv, hw]

/-- Pointwise locality: `S.cumulativeCurvatureField uField vField wField p` depends only on the
field values at `p`. -/
theorem cumulativeCurvatureField_congr_eval (S : PointwiseAffineSpace K V VecV A)
    {uField₁ uField₂ vField₁ vField₂ wField₁ wField₂ : A → V} {p : A}
    (hu : uField₁ p = uField₂ p) (hv : vField₁ p = vField₂ p) (hw : wField₁ p = wField₂ p) :
    S.cumulativeCurvatureField uField₁ vField₁ wField₁ p =
      S.cumulativeCurvatureField uField₂ vField₂ wField₂ p := by simp [hu, hv, hw]

end FieldSubstitutions

end PointwiseAffineSpace

end Papers.arxiv_2509_06748.Affine.Pointwise
