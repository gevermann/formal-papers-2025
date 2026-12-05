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

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Papers.arxiv_2509_06748.AffineAction

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Fields and Derivatives on Pointwise Affine Spaces

Formalization of Section 6 and Section 7 of Dan Jonsson, *Differential Geometry on Pointwise
Affine Spaces* (`arXiv:2509.06748`).

## Main declarations (in `Papers.arxiv_2509_06748.Affine.Pointwise`)

* `FieldOn`, `FieldOn.submoduleOfClosed`: $S$-fields `A → S`, pointwise operations, and closed
  `K`-submodules.
* `completePointDiff`, `HasCompletePointDerivAt`, `completePointDeriv`, `reducedPointDiff`,
  `HasReducedPointDerivAt`, `reducedPointDeriv`, `reducedSubsetPointDiff`,
  `HasReducedSubsetPointDerivAt`, `reducedSubsetPointDeriv`: complete and reduced point-field
  derivatives.
* `completeVecDiff`, `HasCompleteVecDerivAt`, `completeVecDeriv`, `reducedVecDiff`,
  `HasReducedVecDerivAt`, `reducedVecDeriv`, `reducedSubmoduleVecDiff`,
  `HasReducedSubmoduleVecDerivAt`, `reducedSubmoduleVecDeriv`: complete and reduced vector-field
  derivatives.
* `plainDiff`, `HasPlainDerivAt`, `plainDeriv`: plain difference quotients and derivatives into
  vector spaces.
* `HasCompletePointOnVecDerivAt`, `completePointOnVecDeriv`, `onVecReducedPointDiff`,
  `HasReducedPointOnVecDerivAt`, `reducedPointOnVecDeriv`, `HasCompleteVecOnVecDerivAt`,
  `completeVecOnVecDeriv`, `onVecReducedDiff`, `HasReducedOnVecDerivAt`, `reducedOnVecDeriv`,
  `HasPlainOnVecDerivAt`, `plainOnVecDeriv`: derivatives on vector spaces.
* `reducedVecDerivAlong`, `plainDerivAlong`, `reducedOnVecDerivAlong`, `plainOnVecDerivAlong`:
  vector-field directional derivatives and $K$- / $(A \to K)$-linearity.

## Source correspondence

* Section 6 (`\label{sec:5-1}`, lines 970–985 & 1006–1016): `FieldOn`, `FieldOn.add_apply`,
  `FieldOn.smul_apply`, `FieldOn.submoduleOfClosed`.
* Section 7.1 (`\label{subsec:51}`, `\ref{eq:totder-1}`, `\ref{eq:totde-2}`,
  lines 1032–1103): `completePointDiff`, `HasCompletePointDerivAt`, `completePointDeriv`,
  `reducedPointDiff`, `HasReducedPointDerivAt`, `reducedPointDeriv`, `reducedSubsetPointDiff`,
  `HasReducedSubsetPointDerivAt`, `reducedSubsetPointDeriv`.
* Section 7.2 (`\label{subsec:72}`, `\ref{eq:pdiff1-2}`, `\ref{eq:26-1}`,
  `\ref{eq:vm}`, `\ref{eq:d26-2}`, lines 1104–1154): `completeVecDiff`, `HasCompleteVecDerivAt`,
  `completeVecDeriv`, `reducedVecDiff`, `HasReducedVecDerivAt`, `reducedVecDeriv`,
  `reducedSubmoduleVecDiff`, `HasReducedSubmoduleVecDerivAt`, `reducedSubmoduleVecDeriv`.
* Section 7.3 (`\ref{eq:pfiff2-1}`, `\ref{eq:diffw}`, `\ref{eq:scalder}`, `\ref{eq:covecDer-1}`,
  lines 1155–1195): `plainDiff`, `HasPlainDerivAt`, `plainDeriv`,
  `completeVecDiff_canonical_eq_plainDiff`, `completeVecDeriv_canonical_eq_plainDeriv`.
* Section 7.4 (`\label{subsec:74}`, `\ref{eq:p3-1}`, `\ref{eq:p3-1-1}`, `\ref{eq:p2-1-1}`,
  `\ref{eq:p2-1}`, `\ref{eq:p1}`, `\ref{eq:p1-1}`, `\ref{eq:p1-1-1}`, lines 1196–1274):
  `HasCompletePointOnVecDerivAt`, `completePointOnVecDeriv`, `onVecReducedPointDiff`,
  `HasReducedPointOnVecDerivAt`, `reducedPointOnVecDeriv`, `HasCompleteVecOnVecDerivAt`,
  `completeVecOnVecDeriv`, `onVecReducedDiff`, `HasReducedOnVecDerivAt`, `reducedOnVecDeriv`,
  `HasPlainOnVecDerivAt`, `plainOnVecDeriv`.
* Section 7.5 (`\label{subsec:75}`, `\ref{eq:linder}`, lines 1275–1300): linearity properties
  and `reducedVecDerivAlong`, `plainDerivAlong`, `reducedOnVecDerivAlong`,
  `plainOnVecDerivAlong`.

## Formalization Notes

* Section 7.2 (lines 1151–1153) & Section 7.5 (lines 1279–1281): $\overline{\nabla}_u
  \boldsymbol{v}$ is $K$-linear in $\boldsymbol{v}$ when $\mathscr{B}$ is affine flat
  (`SB.IsAffineFlat`), whereas for non-flat $\mathscr{B}$ the frame transition
  $\boldsymbol{\mathfrak{b}}(\boldsymbol{v}(p))^{-1} \circ \boldsymbol{\mathfrak{b}}(\boldsymbol{v}
  (p + \overline{\tau u}))$ is not linear in $\boldsymbol{v}$.
* Section 7.4 (`\ref{eq:p1-1-1}`, line 1249): displays $\phi(x)$ as a typographical misprint for
  $\varphi(x)$ (and `p` for `x` in the middle expressions of `\ref{eq:p3-1}`–`\ref{eq:p1-1-1}`).
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

open Filter
open scoped Topology

section Fields

/-- An `S`-field on a point space `A`, i.e. a function `A → S`. -/
abbrev FieldOn (A S : Type*) : Type _ := A → S

namespace FieldOn
variable {K A V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Pointwise addition of `V`-valued fields on `A`. -/
theorem add_apply (Φ Ψ : FieldOn A V) (p : A) : (Φ + Ψ) p = Φ p + Ψ p := rfl
/-- Pointwise scalar multiplication of a `V`-valued field on `A` by `c : K`. -/
theorem smul_apply (c : K) (Φ : FieldOn A V) (p : A) : (c • Φ) p = c • Φ p := rfl
theorem smul_field_apply (ϕ : FieldOn A K) (Φ : FieldOn A V) (p : A) :
    (ϕ • Φ) p = ϕ p • Φ p := rfl
/-- Any nonempty set of `V`-valued fields on `A` closed under pointwise addition and `K`-scalar
multiplication forms a `K`-submodule of `FieldOn A V`, hence a `K`-vector space. -/
def submoduleOfClosed (S : Set (FieldOn A V)) (hne : S.Nonempty)
    (hadd : ∀ Φ ∈ S, ∀ Ψ ∈ S, Φ + Ψ ∈ S)
    (hsmul : ∀ (c : K), ∀ Φ ∈ S, c • Φ ∈ S) : Submodule K (FieldOn A V) where
  carrier := S
  zero_mem' := by obtain ⟨Φ₀, hΦ₀⟩ := hne; simpa using hsmul (0 : K) Φ₀ hΦ₀
  add_mem' := fun hΦ hΨ ↦ hadd _ hΦ _ hΨ
  smul_mem' := fun c _ hΦ ↦ hsmul c _ hΦ
@[simp] theorem mem_submoduleOfClosed {S : Set (FieldOn A V)} {hne : S.Nonempty}
    {hadd : ∀ Φ ∈ S, ∀ Ψ ∈ S, Φ + Ψ ∈ S}
    {hsmul : ∀ (c : K), ∀ Φ ∈ S, c • Φ ∈ S} {Φ : FieldOn A V} :
    Φ ∈ submoduleOfClosed S hne hadd hsmul ↔ Φ ∈ S := Iff.rfl
theorem submodule_add_apply (W : Submodule K (FieldOn A V)) (Φ Ψ : W) (p : A) :
    (Φ + Ψ).1 p = Φ.1 p + Ψ.1 p := rfl
theorem submodule_smul_apply (W : Submodule K (FieldOn A V)) (c : K) (Φ : W) (p : A) :
    (c • Φ).1 p = c • Φ.1 p := rfl
end FieldOn

end Fields

section CommonHelpers
private lemma tendsto_inv_smul_iff_hasDerivAt {K U V : Type*} [NontriviallyNormedField K]
    [AddCommGroup U] [Module K U] [NormedAddCommGroup V] [NormedSpace K V]
    (F : U → V) (hF0 : F 0 = 0) (u : U) (d : V) :
    Tendsto (fun τ : K ↦ τ⁻¹ • F (τ • u)) (𝓝[≠] 0) (𝓝 d) ↔
      HasDerivAt (fun τ : K ↦ F (τ • u)) d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact tendsto_congr' (Eventually.of_forall fun τ ↦ by simp [hF0])
private lemma hasDerivAt_smul_left_of_zero {K U V : Type*} [NontriviallyNormedField K]
    [AddCommGroup U] [Module K U] [NormedAddCommGroup V] [NormedSpace K V]
    (F : U → V) {u : U} {d : V} (h : HasDerivAt (fun τ : K ↦ F (τ • u)) d 0) (c : K) :
    HasDerivAt (fun τ : K ↦ F (τ • (c • u))) (c • d) 0 := by
  have hlin : HasDerivAt (fun τ : K ↦ c * τ) c 0 := by
    simpa using (hasDerivAt_id' (0 : K)).const_mul c
  have hcomp := HasDerivAt.scomp_of_eq (0 : K) h hlin (mul_zero c).symm
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  simp only [Function.comp_apply, mul_comm c τ, mul_smul]
private lemma deriv_smul_left_of_zero {K U V : Type*} [NontriviallyNormedField K]
    [AddCommGroup U] [Module K U] [NormedAddCommGroup V] [NormedSpace K V]
    (F : U → V) (hF0 : F 0 = 0) (c : K) (u : U) :
    deriv (fun τ : K ↦ F (τ • (c • u))) 0 = c • deriv (fun τ : K ↦ F (τ • u)) 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hF0]
  by_cases hdiff : DifferentiableAt K (fun τ : K ↦ F (τ • u)) 0
  · exact (hasDerivAt_smul_left_of_zero F hdiff.hasDerivAt c).deriv
  · have hndiff : ¬ DifferentiableAt K (fun τ : K ↦ F (τ • (c • u))) 0 := by
      intro hc_diff
      have hback := hasDerivAt_smul_left_of_zero F hc_diff.hasDerivAt c⁻¹
      have hsame : (fun τ : K ↦ F (τ • (c⁻¹ • (c • u)))) = fun τ : K ↦ F (τ • u) := by
        ext τ; simp [inv_smul_smul₀ hc]
      rw [hsame] at hback; exact hdiff hback.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
      smul_zero]
private lemma tendsto_eval_of_hasDerivAt {K U V : Type*} [NontriviallyNormedField K]
    [AddCommGroup U] [Module K U] [NormedAddCommGroup V] [NormedSpace K V]
    (F : U → V) (hF0 : F 0 = 0) {u : U} {d : V}
    (h : HasDerivAt (fun τ : K ↦ F (τ • u)) d 0) :
    Tendsto (fun τ : K ↦ F (τ • u)) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Tendsto (fun τ : K ↦ F (τ • u)) (𝓝 0) (𝓝 (F ((0 : K) • u))) :=
    h.continuousAt.tendsto
  rw [zero_smul, hF0] at hcont; exact hcont.mono_left nhdsWithin_le_nhds
end CommonHelpers

section PointAndVecDiffs
variable {K U VecU A V VecV B : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [AddCommGroup V] [Module K V] [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV B]
/-- The complete point-field difference $\dot{\overline{\mathsf{D}}}_u \Phi(p) =
\boldsymbol{\mathfrak{b}}(\Phi(p))^{-1}(\Phi(p + \overline{u}) \leftarrow \Phi(p))$. -/
def completePointDiff (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV B) (u : U) (Φ : A → B) (p : A) : V :=
  (SB.frame (Φ p)).symm (Φ (SA.step p u) -ᵥ Φ p)
/-- The reduced point-field difference $\dot{\mathsf{D}}_u \Phi(p) =
\boldsymbol{\mathfrak{a}}(p)^{-1}(\Phi(p + \overline{u}) \leftarrow \Phi(p))$ for `Φ : A → A`. -/
def reducedPointDiff (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (Φ : A → A) (p : A) : U := (SA.frame p).symm (Φ (SA.step p u) -ᵥ Φ p)
/-- The reduced point-field difference for a subset-valued field `Φ : A → s`. -/
def reducedSubsetPointDiff (SA : PointwiseAffineSpace K U VecU A) {s : Set A}
    (u : U) (Φ : A → s) (p : A) : U := reducedPointDiff SA u (Subtype.val ∘ Φ) p
section
variable (SA : PointwiseAffineSpace K U VecU A) (SB : PointwiseAffineSpace K V VecV B)
theorem completePointDiff_def (u : U) (Φ : A → B) (p : A) :
    completePointDiff SA SB u Φ p = (SB.frame (Φ p)).symm (Φ (SA.step p u) -ᵥ Φ p) := rfl
@[simp, grind =] theorem completePointDiff_zero_left (Φ : A → B) (p : A) :
    completePointDiff SA SB 0 Φ p = 0 := by simp [completePointDiff]
@[simp] theorem completePointDiff_ofConstFrame (e : V ≃ₗ[K] VecV) (u : U) (Φ : A → B) (p : A) :
    completePointDiff SA (PointwiseAffineSpace.ofConstFrame B e) u Φ p =
      e.symm (Φ (SA.step p u) -ᵥ Φ p) := by simp [completePointDiff]
/-- When `SB` is affine flat, `completePointDiff` uses the frame at any reference point `q₀`. -/
theorem completePointDiff_of_isAffineFlat {SB : PointwiseAffineSpace K V VecV B}
    (hSB : SB.IsAffineFlat) (q₀ : B) (u : U) (Φ : A → B) (p : A) :
    completePointDiff SA SB u Φ p = (SB.frame q₀).symm (Φ (SA.step p u) -ᵥ Φ p) := by
  rw [completePointDiff_def]; apply (SB.frame q₀).injective
  rw [LinearEquiv.apply_symm_apply, hSB q₀ (Φ p), LinearEquiv.apply_symm_apply]
end
section
variable (SA : PointwiseAffineSpace K U VecU A)
theorem reducedPointDiff_def (u : U) (Φ : A → A) (p : A) :
    reducedPointDiff SA u Φ p = (SA.frame p).symm (Φ (SA.step p u) -ᵥ Φ p) := rfl
@[simp, grind =] theorem reducedPointDiff_zero_left (Φ : A → A) (p : A) :
    reducedPointDiff SA 0 Φ p = 0 := by simp [reducedPointDiff]
@[simp] theorem reducedPointDiff_id (u : U) (p : A) :
    reducedPointDiff SA u id p = u := by simp [reducedPointDiff]
/-- When `Φ p = p`, the self-complete and reduced point-field differences coincide at `p`. -/
theorem completePointDiff_eq_reducedPointDiff_of_apply_eq (u : U) (Φ : A → A) (p : A)
    (hΦ : Φ p = p) : completePointDiff SA SA u Φ p = reducedPointDiff SA u Φ p := by
  simp [completePointDiff, reducedPointDiff, hΦ]
/-- When `SA` is affine flat, `completePointDiff SA SA` coincides with `reducedPointDiff SA`. -/
theorem completePointDiff_eq_reducedPointDiff_of_isAffineFlat
    {SA : PointwiseAffineSpace K U VecU A} (hSA : SA.IsAffineFlat) (u : U) (Φ : A → A) (p : A) :
    completePointDiff SA SA u Φ p = reducedPointDiff SA u Φ p :=
  completePointDiff_of_isAffineFlat SA hSA p u Φ p
theorem reducedSubsetPointDiff_def {s : Set A} (u : U) (Φ : A → s) (p : A) :
    reducedSubsetPointDiff SA u Φ p = reducedPointDiff SA u (Subtype.val ∘ Φ) p := rfl
@[simp, grind =] theorem reducedSubsetPointDiff_zero_left {s : Set A} (Φ : A → s) (p : A) :
    reducedSubsetPointDiff SA 0 Φ p = 0 := by simp [reducedSubsetPointDiff]
end
end PointAndVecDiffs

section VectorAndPlainDiffs
section
variable {K U VecU A V VecV : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [AddCommGroup V] [Module K V] [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV V]
/-- The complete vector-field difference $\overline{\mathsf{D}}_u \boldsymbol{v}(p) =
\boldsymbol{\mathfrak{b}}(\boldsymbol{v}(p))^{-1} \circ
\boldsymbol{\mathfrak{b}}(\boldsymbol{v}(p + \overline{u}))(\boldsymbol{v}(p + \overline{u})) -
\boldsymbol{v}(p)$. -/
def completeVecDiff (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV V) (u : U) (vField : A → V) (p : A) : V :=
  SB.transition (vField p) (vField (SA.step p u)) (vField (SA.step p u)) - vField p
section
variable (SA : PointwiseAffineSpace K U VecU A) (SB : PointwiseAffineSpace K V VecV V)
theorem completeVecDiff_def (u : U) (vField : A → V) (p : A) :
    completeVecDiff SA SB u vField p =
      SB.transition (vField p) (vField (SA.step p u)) (vField (SA.step p u)) - vField p := rfl
theorem completeVecDiff_eq_frame_symm_sub (u : U) (vField : A → V) (p : A) :
    completeVecDiff SA SB u vField p = (SB.frame (vField p)).symm
      (SB.frame (vField (SA.step p u)) (vField (SA.step p u)) -
        SB.frame (vField p) (vField p)) := by
  rw [completeVecDiff_def, map_sub, ← PointwiseAffineSpace.transition_apply,
    LinearEquiv.symm_apply_apply]
@[simp, grind =] theorem completeVecDiff_zero_left (vField : A → V) (p : A) :
    completeVecDiff SA SB 0 vField p = 0 := by simp [completeVecDiff]
end
end

section
variable {K U VecU A : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]

/-- The reduced vector-field difference $\mathsf{D}_u \boldsymbol{v}(p) =
p^{-1} \circ (p + \overline{u})(\boldsymbol{v}(p + \overline{u})) - \boldsymbol{v}(p)$. -/
def reducedVecDiff (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (vField : A → U) (p : A) : U :=
  SA.transition p (SA.step p u) (vField (SA.step p u)) - vField p

/-- The reduced vector-field difference for a `K`-submodule-valued field `vField : A → W`. -/
def reducedSubmoduleVecDiff (SA : PointwiseAffineSpace K U VecU A) {W : Submodule K U}
    (u : U) (vField : A → W) (p : A) : U := reducedVecDiff SA u (Subtype.val ∘ vField) p

section
variable (SA : PointwiseAffineSpace K U VecU A)
theorem reducedVecDiff_def (u : U) (vField : A → U) (p : A) :
    reducedVecDiff SA u vField p =
      SA.transition p (SA.step p u) (vField (SA.step p u)) - vField p := rfl
theorem reducedVecDiff_eq_frame_symm_sub (u : U) (vField : A → U) (p : A) :
    reducedVecDiff SA u vField p =
      (SA.frame p).symm
        (SA.frame (SA.step p u) (vField (SA.step p u)) - SA.frame p (vField p)) := by
  rw [reducedVecDiff_def, map_sub, ← PointwiseAffineSpace.transition_apply,
    LinearEquiv.symm_apply_apply]
@[simp, grind =] theorem reducedVecDiff_zero_left (vField : A → U) (p : A) :
    reducedVecDiff SA 0 vField p = 0 := by simp [reducedVecDiff]
@[simp, grind =] theorem reducedVecDiff_zero_field (u : U) (p : A) :
    reducedVecDiff SA u 0 p = 0 := by simp [reducedVecDiff]
@[simp] theorem reducedVecDiff_add (u : U) (v₁ v₂ : A → U) (p : A) :
    reducedVecDiff SA u (v₁ + v₂) p = reducedVecDiff SA u v₁ p + reducedVecDiff SA u v₂ p := by
  simp only [reducedVecDiff, Pi.add_apply, map_add]; abel
@[simp] theorem reducedVecDiff_sub (u : U) (v₁ v₂ : A → U) (p : A) :
    reducedVecDiff SA u (v₁ - v₂) p = reducedVecDiff SA u v₁ p - reducedVecDiff SA u v₂ p := by
  simp only [reducedVecDiff, Pi.sub_apply, map_sub]; abel
@[simp] theorem reducedVecDiff_neg (u : U) (vField : A → U) (p : A) :
    reducedVecDiff SA u (-vField) p = -reducedVecDiff SA u vField p := by
  simp only [reducedVecDiff, Pi.neg_apply, map_neg]; abel
@[simp] theorem reducedVecDiff_smul (u : U) (c : K) (vField : A → U) (p : A) :
    reducedVecDiff SA u (c • vField) p = c • reducedVecDiff SA u vField p := by
  simp only [reducedVecDiff, Pi.smul_apply, map_smul, smul_sub]
theorem reducedSubmoduleVecDiff_def {W : Submodule K U} (u : U) (vField : A → W) (p : A) :
    reducedSubmoduleVecDiff SA u vField p = reducedVecDiff SA u (Subtype.val ∘ vField) p := rfl
@[simp, grind =] theorem reducedSubmoduleVecDiff_zero_left {W : Submodule K U} (vField : A → W)
    (p : A) : reducedSubmoduleVecDiff SA 0 vField p = 0 := by simp [reducedSubmoduleVecDiff]
@[simp, grind =] theorem reducedSubmoduleVecDiff_zero_field {W : Submodule K U} (u : U) (p : A) :
    reducedSubmoduleVecDiff SA u (0 : A → W) p = 0 := by
  simp [reducedSubmoduleVecDiff, Function.comp_def, ← Pi.zero_def]
@[simp] theorem reducedSubmoduleVecDiff_add {W : Submodule K U} (u : U) (v₁ v₂ : A → W) (p : A) :
    reducedSubmoduleVecDiff SA u (v₁ + v₂) p =
      reducedSubmoduleVecDiff SA u v₁ p + reducedSubmoduleVecDiff SA u v₂ p :=
  reducedVecDiff_add SA u (Subtype.val ∘ v₁) (Subtype.val ∘ v₂) p
@[simp] theorem reducedSubmoduleVecDiff_sub {W : Submodule K U} (u : U) (v₁ v₂ : A → W) (p : A) :
    reducedSubmoduleVecDiff SA u (v₁ - v₂) p =
      reducedSubmoduleVecDiff SA u v₁ p - reducedSubmoduleVecDiff SA u v₂ p :=
  reducedVecDiff_sub SA u (Subtype.val ∘ v₁) (Subtype.val ∘ v₂) p
@[simp] theorem reducedSubmoduleVecDiff_neg {W : Submodule K U} (u : U) (vField : A → W)
    (p : A) :
    reducedSubmoduleVecDiff SA u (-vField) p = -reducedSubmoduleVecDiff SA u vField p :=
  reducedVecDiff_neg SA u (Subtype.val ∘ vField) p
@[simp] theorem reducedSubmoduleVecDiff_smul {W : Submodule K U} (u : U) (c : K)
    (vField : A → W) (p : A) :
    reducedSubmoduleVecDiff SA u (c • vField) p = c • reducedSubmoduleVecDiff SA u vField p :=
  reducedVecDiff_smul SA u c (Subtype.val ∘ vField) p
end
end

section PlainDiffs
section
variable {K U VecU A V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [AddCommGroup V]

/-- The plain difference $\tilde{\mathsf{D}}_u \boldsymbol{v}(p) =
\boldsymbol{v}(p + \overline{u}) - \boldsymbol{v}(p)$ for `vField : A → V`. -/
def plainDiff (SA : PointwiseAffineSpace K U VecU A) (u : U) (vField : A → V) (p : A) : V :=
  vField (SA.step p u) - vField p

section
variable (SA : PointwiseAffineSpace K U VecU A)
theorem plainDiff_def (u : U) (vField : A → V) (p : A) :
    plainDiff SA u vField p = vField (SA.step p u) - vField p := rfl
@[simp, grind =] theorem plainDiff_zero_left (vField : A → V) (p : A) :
    plainDiff SA 0 vField p = 0 := by simp [plainDiff]
@[simp, grind =] theorem plainDiff_zero_field (u : U) (p : A) :
    plainDiff SA u (0 : A → V) p = 0 := by simp [plainDiff]
@[simp] theorem plainDiff_const (u : U) (v : V) (p : A) :
    plainDiff SA u (fun _ ↦ v) p = 0 := by simp [plainDiff]
@[simp] theorem plainDiff_add (u : U) (v₁ v₂ : A → V) (p : A) :
    plainDiff SA u (v₁ + v₂) p = plainDiff SA u v₁ p + plainDiff SA u v₂ p := by
  simp only [plainDiff, Pi.add_apply]; abel
@[simp] theorem plainDiff_sub (u : U) (v₁ v₂ : A → V) (p : A) :
    plainDiff SA u (v₁ - v₂) p = plainDiff SA u v₁ p - plainDiff SA u v₂ p := by
  simp only [plainDiff, Pi.sub_apply]; abel
@[simp] theorem plainDiff_neg (u : U) (vField : A → V) (p : A) :
    plainDiff SA u (-vField) p = -plainDiff SA u vField p := by
  simp only [plainDiff, Pi.neg_apply]; abel
end
end

section
variable {K U VecU A V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [AddCommGroup V] [Module K V]
@[simp] theorem plainDiff_smul (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (c : K) (vField : A → V) (p : A) :
    plainDiff SA u (c • vField) p = c • plainDiff SA u vField p := by
  simp only [plainDiff, Pi.smul_apply, smul_sub]
/-- When `SB` is affine flat, `completeVecDiff SA SB` coincides with `plainDiff SA`. -/
theorem completeVecDiff_of_isAffineFlat {VecV : Type*} [AddCommGroup VecV] [Module K VecV]
    [AddTorsor VecV V] (SA : PointwiseAffineSpace K U VecU A)
    {SB : PointwiseAffineSpace K V VecV V} (hSB : SB.IsAffineFlat)
    (u : U) (vField : A → V) (p : A) :
    completeVecDiff SA SB u vField p = plainDiff SA u vField p := by
  rw [completeVecDiff_def, plainDiff_def, PointwiseAffineSpace.transition_apply,
    hSB (vField (SA.step p u)) (vField p) (vField (SA.step p u)),
    LinearEquiv.symm_apply_apply]
@[simp] theorem completeVecDiff_canonical_eq_plainDiff (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (vField : A → V) (p : A) :
    completeVecDiff SA (PointwiseAffineSpace.canonical K V) u vField p =
      plainDiff SA u vField p :=
  completeVecDiff_of_isAffineFlat SA PointwiseAffineSpace.isAffineFlat_canonical u vField p
end
end PlainDiffs

end VectorAndPlainDiffs

section CompleteDerivs
section
variable {K U VecU A V VecV B : Type*} [NontriviallyNormedField K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [NormedAddCommGroup V] [NormedSpace K V] [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV B]
/-- `Φ : A → B` has complete point-field derivative `d : V` with respect to `u : U` at `p : A`.
-/
def HasCompletePointDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV B) (u : U) (Φ : A → B) (p : A) (d : V) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • completePointDiff SA SB (τ • u) Φ p) (nhdsWithin 0 {0}ᶜ) (nhds d)
/-- The complete point-field derivative $\dot{\overline{\nabla}}_u \Phi(p)$ (totalized to `0`
when non-differentiable). -/
noncomputable def completePointDeriv (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV B) (u : U) (Φ : A → B) (p : A) : V :=
  deriv (fun τ : K ↦ completePointDiff SA SB (τ • u) Φ p) 0
section
variable (SA : PointwiseAffineSpace K U VecU A) (SB : PointwiseAffineSpace K V VecV B)
theorem hasCompletePointDerivAt_iff_hasDerivAt (u : U) (Φ : A → B) (p : A) (d : V) :
    HasCompletePointDerivAt SA SB u Φ p d ↔
      HasDerivAt (fun τ : K ↦ completePointDiff SA SB (τ • u) Φ p) d 0 :=
  tendsto_inv_smul_iff_hasDerivAt (fun w ↦ completePointDiff SA SB w Φ p)
    (completePointDiff_zero_left SA SB Φ p) u d
theorem completePointDeriv_def (u : U) (Φ : A → B) (p : A) :
    completePointDeriv SA SB u Φ p =
      deriv (fun τ : K ↦ completePointDiff SA SB (τ • u) Φ p) 0 := rfl
@[simp] theorem hasCompletePointDerivAt_zero_left (Φ : A → B) (p : A) :
    HasCompletePointDerivAt SA SB 0 Φ p 0 := by
  rw [hasCompletePointDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (0 : V)
theorem completePointDeriv_smul_left (c : K) (u : U) (Φ : A → B) (p : A) :
    completePointDeriv SA SB (c • u) Φ p = c • completePointDeriv SA SB u Φ p :=
  deriv_smul_left_of_zero (fun w ↦ completePointDiff SA SB w Φ p)
    (completePointDiff_zero_left SA SB Φ p) c u
theorem hasCompletePointDerivAt_ofConstFrame_iff (e : V ≃ₗ[K] VecV) (u : U) (Φ : A → B)
    (p : A) (d : V) :
    HasCompletePointDerivAt SA (PointwiseAffineSpace.ofConstFrame B e) u Φ p d ↔
      Tendsto (fun τ : K ↦ τ⁻¹ • e.symm (Φ (SA.step p (τ • u)) -ᵥ Φ p))
        (nhdsWithin 0 {0}ᶜ) (nhds d) := by simp [HasCompletePointDerivAt]
theorem completePointDeriv_ofConstFrame (e : V ≃ₗ[K] VecV) (u : U) (Φ : A → B) (p : A) :
    completePointDeriv SA (PointwiseAffineSpace.ofConstFrame B e) u Φ p =
      deriv (fun τ : K ↦ e.symm (Φ (SA.step p (τ • u)) -ᵥ Φ p)) 0 := by simp [completePointDeriv]
end
section
variable {SA : PointwiseAffineSpace K U VecU A} {SB : PointwiseAffineSpace K V VecV B}
  {u : U} {Φ : A → B} {p : A} {d d₁ d₂ : V}
theorem HasCompletePointDerivAt.completePointDeriv_eq
    (h : HasCompletePointDerivAt SA SB u Φ p d) : completePointDeriv SA SB u Φ p = d :=
  ((hasCompletePointDerivAt_iff_hasDerivAt SA SB u Φ p d).mp h).deriv
theorem HasCompletePointDerivAt.unique (h₁ : HasCompletePointDerivAt SA SB u Φ p d₁)
    (h₂ : HasCompletePointDerivAt SA SB u Φ p d₂) : d₁ = d₂ :=
  ((hasCompletePointDerivAt_iff_hasDerivAt SA SB u Φ p d₁).mp h₁).unique
    ((hasCompletePointDerivAt_iff_hasDerivAt SA SB u Φ p d₂).mp h₂)
theorem HasCompletePointDerivAt.smul_left (h : HasCompletePointDerivAt SA SB u Φ p d) (c : K) :
    HasCompletePointDerivAt SA SB (c • u) Φ p (c • d) := by
  rw [hasCompletePointDerivAt_iff_hasDerivAt] at h ⊢
  exact hasDerivAt_smul_left_of_zero (fun w ↦ completePointDiff SA SB w Φ p) h c
end
@[simp] theorem completePointDeriv_zero_left (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV B) (Φ : A → B) (p : A) :
    completePointDeriv SA SB 0 Φ p = 0 :=
  (hasCompletePointDerivAt_zero_left SA SB Φ p).completePointDeriv_eq
end
section
variable {K U VecU A V VecV : Type*} [NontriviallyNormedField K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [NormedAddCommGroup V] [NormedSpace K V] [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV V]
/-- `vField : A → V` has complete vector-field derivative `d : V` with respect to `u : U` at
`p : A`. -/
def HasCompleteVecDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV V) (u : U) (vField : A → V) (p : A) (d : V) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • completeVecDiff SA SB (τ • u) vField p) (nhdsWithin 0 {0}ᶜ) (nhds d)
/-- The complete vector-field derivative $\overline{\nabla}_u \boldsymbol{v}(p)$ (totalized to
`0` when non-differentiable). -/
noncomputable def completeVecDeriv (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV V) (u : U) (vField : A → V) (p : A) : V :=
  deriv (fun τ : K ↦ completeVecDiff SA SB (τ • u) vField p) 0
section
variable (SA : PointwiseAffineSpace K U VecU A) (SB : PointwiseAffineSpace K V VecV V)
theorem hasCompleteVecDerivAt_iff_hasDerivAt (u : U) (vField : A → V) (p : A) (d : V) :
    HasCompleteVecDerivAt SA SB u vField p d ↔
      HasDerivAt (fun τ : K ↦ completeVecDiff SA SB (τ • u) vField p) d 0 :=
  tendsto_inv_smul_iff_hasDerivAt (fun w ↦ completeVecDiff SA SB w vField p)
    (completeVecDiff_zero_left SA SB vField p) u d
theorem completeVecDeriv_def (u : U) (vField : A → V) (p : A) :
    completeVecDeriv SA SB u vField p =
      deriv (fun τ : K ↦ completeVecDiff SA SB (τ • u) vField p) 0 := rfl
@[simp] theorem hasCompleteVecDerivAt_zero_left (vField : A → V) (p : A) :
    HasCompleteVecDerivAt SA SB 0 vField p 0 := by
  rw [hasCompleteVecDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (0 : V)
theorem completeVecDeriv_smul_left (c : K) (u : U) (vField : A → V) (p : A) :
    completeVecDeriv SA SB (c • u) vField p = c • completeVecDeriv SA SB u vField p :=
  deriv_smul_left_of_zero (fun w ↦ completeVecDiff SA SB w vField p)
    (completeVecDiff_zero_left SA SB vField p) c u
end
section
variable {SA : PointwiseAffineSpace K U VecU A} {SB : PointwiseAffineSpace K V VecV V}
  {u : U} {vField : A → V} {p : A} {d d₁ d₂ : V}
theorem HasCompleteVecDerivAt.completeVecDeriv_eq
    (h : HasCompleteVecDerivAt SA SB u vField p d) : completeVecDeriv SA SB u vField p = d :=
  ((hasCompleteVecDerivAt_iff_hasDerivAt SA SB u vField p d).mp h).deriv
theorem HasCompleteVecDerivAt.unique (h₁ : HasCompleteVecDerivAt SA SB u vField p d₁)
    (h₂ : HasCompleteVecDerivAt SA SB u vField p d₂) : d₁ = d₂ :=
  ((hasCompleteVecDerivAt_iff_hasDerivAt SA SB u vField p d₁).mp h₁).unique
    ((hasCompleteVecDerivAt_iff_hasDerivAt SA SB u vField p d₂).mp h₂)
theorem HasCompleteVecDerivAt.differentiableAt (h : HasCompleteVecDerivAt SA SB u vField p d) :
    DifferentiableAt K (fun τ : K ↦ completeVecDiff SA SB (τ • u) vField p) 0 :=
  ((hasCompleteVecDerivAt_iff_hasDerivAt SA SB u vField p d).mp h).differentiableAt
theorem HasCompleteVecDerivAt.smul_left (h : HasCompleteVecDerivAt SA SB u vField p d) (c : K) :
    HasCompleteVecDerivAt SA SB (c • u) vField p (c • d) := by
  rw [hasCompleteVecDerivAt_iff_hasDerivAt] at h ⊢
  exact hasDerivAt_smul_left_of_zero (fun w ↦ completeVecDiff SA SB w vField p) h c
end
@[simp] theorem completeVecDeriv_zero_left (SA : PointwiseAffineSpace K U VecU A)
    (SB : PointwiseAffineSpace K V VecV V) (vField : A → V) (p : A) :
    completeVecDeriv SA SB 0 vField p = 0 :=
  (hasCompleteVecDerivAt_zero_left SA SB vField p).completeVecDeriv_eq
end
end CompleteDerivs

section ReducedAndPlainPointwiseDerivs
variable {K U VecU A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
/-- `Φ : A → A` has reduced point-field derivative `d : U` with respect to `u : U` at `p : A`. -/
def HasReducedPointDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (Φ : A → A) (p : A) (d : U) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • reducedPointDiff SA (τ • u) Φ p) (nhdsWithin 0 {0}ᶜ) (nhds d)
/-- The reduced point-field derivative $\dot{\nabla}_u \Phi(p)$ (totalized to `0` when
non-differentiable). -/
noncomputable def reducedPointDeriv (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (Φ : A → A) (p : A) : U :=
  deriv (fun τ : K ↦ reducedPointDiff SA (τ • u) Φ p) 0
/-- `Φ : A → s` (for `s : Set A`) has reduced point-field derivative `d : U` along `u` at `p`. -/
def HasReducedSubsetPointDerivAt (SA : PointwiseAffineSpace K U VecU A) {s : Set A}
    (u : U) (Φ : A → s) (p : A) (d : U) : Prop :=
  HasReducedPointDerivAt SA u (Subtype.val ∘ Φ) p d
/-- The reduced point-field derivative $\dot{\nabla}_u \Phi(p)$ for `Φ : A → s`. -/
noncomputable def reducedSubsetPointDeriv (SA : PointwiseAffineSpace K U VecU A) {s : Set A}
    (u : U) (Φ : A → s) (p : A) : U := reducedPointDeriv SA u (Subtype.val ∘ Φ) p
/-- `vField : A → U` has reduced vector-field derivative `d : U` with respect to `u : U` at
`p : A`. -/
def HasReducedVecDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (vField : A → U) (p : A) (d : U) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • reducedVecDiff SA (τ • u) vField p) (nhdsWithin 0 {0}ᶜ) (nhds d)
/-- The reduced vector-field derivative $\nabla_u \boldsymbol{v}(p)$ (totalized to `0` when
non-differentiable). -/
noncomputable def reducedVecDeriv (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (vField : A → U) (p : A) : U :=
  deriv (fun τ : K ↦ reducedVecDiff SA (τ • u) vField p) 0
/-- `vField : A → W` (for `W : Submodule K U`) has reduced vector-field derivative `d : U` along
`u` at `p`. -/
def HasReducedSubmoduleVecDerivAt (SA : PointwiseAffineSpace K U VecU A) {W : Submodule K U}
    (u : U) (vField : A → W) (p : A) (d : U) : Prop :=
  HasReducedVecDerivAt SA u (Subtype.val ∘ vField) p d
/-- The reduced vector-field derivative $\nabla_u \boldsymbol{v}(p)$ for `vField : A → W`. -/
noncomputable def reducedSubmoduleVecDeriv (SA : PointwiseAffineSpace K U VecU A)
    {W : Submodule K U} (u : U) (vField : A → W) (p : A) : U :=
  reducedVecDeriv SA u (Subtype.val ∘ vField) p

section
variable (SA : PointwiseAffineSpace K U VecU A)
theorem hasReducedPointDerivAt_iff_hasDerivAt (u : U) (Φ : A → A) (p : A) (d : U) :
    HasReducedPointDerivAt SA u Φ p d ↔
      HasDerivAt (fun τ : K ↦ reducedPointDiff SA (τ • u) Φ p) d 0 :=
  tendsto_inv_smul_iff_hasDerivAt (fun w ↦ reducedPointDiff SA w Φ p)
    (reducedPointDiff_zero_left SA Φ p) u d
theorem reducedPointDeriv_def (u : U) (Φ : A → A) (p : A) :
    reducedPointDeriv SA u Φ p = deriv (fun τ : K ↦ reducedPointDiff SA (τ • u) Φ p) 0 := rfl
@[simp] theorem hasReducedPointDerivAt_zero_left (Φ : A → A) (p : A) :
    HasReducedPointDerivAt SA 0 Φ p 0 := by
  rw [hasReducedPointDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (0 : U)
@[simp] theorem hasReducedPointDerivAt_id (u : U) (p : A) :
    HasReducedPointDerivAt SA u id p u := by
  rw [hasReducedPointDerivAt_iff_hasDerivAt]
  simpa [reducedPointDiff_id] using (hasDerivAt_id' (0 : K)).smul_const u
theorem reducedPointDeriv_smul_left (c : K) (u : U) (Φ : A → A) (p : A) :
    reducedPointDeriv SA (c • u) Φ p = c • reducedPointDeriv SA u Φ p :=
  deriv_smul_left_of_zero (fun w ↦ reducedPointDiff SA w Φ p)
    (reducedPointDiff_zero_left SA Φ p) c u
/-- When `SA` is affine flat, `HasCompletePointDerivAt SA SA` and `HasReducedPointDerivAt SA`
coincide. -/
theorem hasCompletePointDerivAt_iff_hasReducedPointDerivAt_of_isAffineFlat
    {SA : PointwiseAffineSpace K U VecU A} (hSA : SA.IsAffineFlat)
    (u : U) (Φ : A → A) (p : A) (d : U) :
    HasCompletePointDerivAt SA SA u Φ p d ↔ HasReducedPointDerivAt SA u Φ p d := by
  simp [HasCompletePointDerivAt, HasReducedPointDerivAt,
    completePointDiff_eq_reducedPointDiff_of_isAffineFlat hSA]
/-- When `SA` is affine flat, `completePointDeriv SA SA` and `reducedPointDeriv SA` coincide. -/
theorem completePointDeriv_eq_reducedPointDeriv_of_isAffineFlat
    {SA : PointwiseAffineSpace K U VecU A} (hSA : SA.IsAffineFlat)
    (u : U) (Φ : A → A) (p : A) :
    completePointDeriv SA SA u Φ p = reducedPointDeriv SA u Φ p := by
  simp [completePointDeriv, reducedPointDeriv,
    completePointDiff_eq_reducedPointDiff_of_isAffineFlat hSA]
theorem hasReducedSubsetPointDerivAt_iff_hasDerivAt {s : Set A} (u : U) (Φ : A → s)
    (p : A) (d : U) : HasReducedSubsetPointDerivAt SA u Φ p d ↔
      HasDerivAt (fun τ : K ↦ reducedSubsetPointDiff SA (τ • u) Φ p) d 0 :=
  hasReducedPointDerivAt_iff_hasDerivAt SA u (Subtype.val ∘ Φ) p d
theorem reducedSubsetPointDeriv_def {s : Set A} (u : U) (Φ : A → s) (p : A) :
    reducedSubsetPointDeriv SA u Φ p = reducedPointDeriv SA u (Subtype.val ∘ Φ) p := rfl
theorem hasReducedVecDerivAt_iff_hasDerivAt (u : U) (vField : A → U) (p : A) (d : U) :
    HasReducedVecDerivAt SA u vField p d ↔
      HasDerivAt (fun τ : K ↦ reducedVecDiff SA (τ • u) vField p) d 0 :=
  tendsto_inv_smul_iff_hasDerivAt (fun w ↦ reducedVecDiff SA w vField p)
    (reducedVecDiff_zero_left SA vField p) u d
theorem reducedVecDeriv_def (u : U) (vField : A → U) (p : A) :
    reducedVecDeriv SA u vField p = deriv (fun τ : K ↦ reducedVecDiff SA (τ • u) vField p) 0 := rfl
@[simp] theorem hasReducedVecDerivAt_zero_left (vField : A → U) (p : A) :
    HasReducedVecDerivAt SA 0 vField p 0 := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (0 : U)
@[simp] theorem hasReducedVecDerivAt_zero_field (u : U) (p : A) :
    HasReducedVecDerivAt SA u 0 p 0 := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (0 : U)
theorem reducedVecDeriv_smul_left (c : K) (u : U) (vField : A → U) (p : A) :
    reducedVecDeriv SA (c • u) vField p = c • reducedVecDeriv SA u vField p :=
  deriv_smul_left_of_zero (fun w ↦ reducedVecDiff SA w vField p)
    (reducedVecDiff_zero_left SA vField p) c u
theorem hasReducedSubmoduleVecDerivAt_iff_hasDerivAt {W : Submodule K U} (u : U)
    (vField : A → W) (p : A) (d : U) : HasReducedSubmoduleVecDerivAt SA u vField p d ↔
      HasDerivAt (fun τ : K ↦ reducedSubmoduleVecDiff SA (τ • u) vField p) d 0 :=
  hasReducedVecDerivAt_iff_hasDerivAt SA u (Subtype.val ∘ vField) p d
theorem reducedSubmoduleVecDeriv_def {W : Submodule K U} (u : U) (vField : A → W) (p : A) :
    reducedSubmoduleVecDeriv SA u vField p = reducedVecDeriv SA u (Subtype.val ∘ vField) p := rfl
@[simp] theorem hasReducedSubmoduleVecDerivAt_zero_left {W : Submodule K U} (vField : A → W)
    (p : A) : HasReducedSubmoduleVecDerivAt SA 0 vField p 0 :=
  hasReducedVecDerivAt_zero_left SA (Subtype.val ∘ vField) p
@[simp] theorem hasReducedSubmoduleVecDerivAt_zero_field {W : Submodule K U} (u : U) (p : A) :
    HasReducedSubmoduleVecDerivAt SA u (0 : A → W) p 0 := by
  have hcomp : Subtype.val ∘ (0 : A → W) = (0 : A → U) := rfl
  simp [HasReducedSubmoduleVecDerivAt, hcomp]
end

section
variable {SA : PointwiseAffineSpace K U VecU A} {u : U} {p : A} {d d₁ d₂ : U}
theorem HasReducedPointDerivAt.reducedPointDeriv_eq {Φ : A → A}
    (h : HasReducedPointDerivAt SA u Φ p d) : reducedPointDeriv SA u Φ p = d :=
  ((hasReducedPointDerivAt_iff_hasDerivAt SA u Φ p d).mp h).deriv
theorem HasReducedPointDerivAt.unique {Φ : A → A} (h₁ : HasReducedPointDerivAt SA u Φ p d₁)
    (h₂ : HasReducedPointDerivAt SA u Φ p d₂) : d₁ = d₂ :=
  ((hasReducedPointDerivAt_iff_hasDerivAt SA u Φ p d₁).mp h₁).unique
    ((hasReducedPointDerivAt_iff_hasDerivAt SA u Φ p d₂).mp h₂)
theorem HasReducedPointDerivAt.smul_left {Φ : A → A} (h : HasReducedPointDerivAt SA u Φ p d)
    (c : K) : HasReducedPointDerivAt SA (c • u) Φ p (c • d) := by
  rw [hasReducedPointDerivAt_iff_hasDerivAt] at h ⊢
  exact hasDerivAt_smul_left_of_zero (fun w ↦ reducedPointDiff SA w Φ p) h c
theorem HasReducedVecDerivAt.reducedVecDeriv_eq {vField : A → U}
    (h : HasReducedVecDerivAt SA u vField p d) : reducedVecDeriv SA u vField p = d :=
  ((hasReducedVecDerivAt_iff_hasDerivAt SA u vField p d).mp h).deriv
theorem HasReducedVecDerivAt.unique {vField : A → U} (h₁ : HasReducedVecDerivAt SA u vField p d₁)
    (h₂ : HasReducedVecDerivAt SA u vField p d₂) : d₁ = d₂ :=
  ((hasReducedVecDerivAt_iff_hasDerivAt SA u vField p d₁).mp h₁).unique
    ((hasReducedVecDerivAt_iff_hasDerivAt SA u vField p d₂).mp h₂)
theorem HasReducedVecDerivAt.differentiableAt {vField : A → U}
    (h : HasReducedVecDerivAt SA u vField p d) :
    DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) vField p) 0 :=
  ((hasReducedVecDerivAt_iff_hasDerivAt SA u vField p d).mp h).differentiableAt
theorem HasReducedVecDerivAt.smul_left {vField : A → U}
    (h : HasReducedVecDerivAt SA u vField p d) (c : K) :
    HasReducedVecDerivAt SA (c • u) vField p (c • d) := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at h ⊢
  exact hasDerivAt_smul_left_of_zero (fun w ↦ reducedVecDiff SA w vField p) h c
/-- Existence of `HasReducedVecDerivAt` implies directional continuity of
`τ ↦ p⁻¹ ∘ (p + \overline{τu}) (v(p + \overline{τu}))` towards `v(p)`. -/
theorem HasReducedVecDerivAt.tendsto_transition_eval {vField : A → U}
    (h : HasReducedVecDerivAt SA u vField p d) :
    Tendsto (fun τ : K ↦ SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
      (nhdsWithin 0 {0}ᶜ) (nhds (vField p)) := by
  have hdiff := tendsto_eval_of_hasDerivAt (fun w ↦ reducedVecDiff SA w vField p)
    (reducedVecDiff_zero_left SA vField p)
    ((hasReducedVecDerivAt_iff_hasDerivAt SA u vField p d).mp h)
  simpa only [reducedVecDiff_def, sub_add_cancel, zero_add] using hdiff.add_const (vField p)
theorem HasReducedVecDerivAt.add {v₁ v₂ : A → U} {d₁ d₂ : U}
    (h₁ : HasReducedVecDerivAt SA u v₁ p d₁) (h₂ : HasReducedVecDerivAt SA u v₂ p d₂) :
    HasReducedVecDerivAt SA u (v₁ + v₂) p (d₁ + d₂) := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢
  simpa only [reducedVecDiff_add] using h₁.fun_add h₂
theorem HasReducedVecDerivAt.sub {v₁ v₂ : A → U} {d₁ d₂ : U}
    (h₁ : HasReducedVecDerivAt SA u v₁ p d₁) (h₂ : HasReducedVecDerivAt SA u v₂ p d₂) :
    HasReducedVecDerivAt SA u (v₁ - v₂) p (d₁ - d₂) := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢
  simpa only [reducedVecDiff_sub] using h₁.fun_sub h₂
theorem HasReducedVecDerivAt.neg {vField : A → U} (h : HasReducedVecDerivAt SA u vField p d) :
    HasReducedVecDerivAt SA u (-vField) p (-d) := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at h ⊢
  simpa only [reducedVecDiff_neg] using h.fun_neg
theorem HasReducedVecDerivAt.smul {vField : A → U} (c : K)
    (h : HasReducedVecDerivAt SA u vField p d) :
    HasReducedVecDerivAt SA u (c • vField) p (c • d) := by
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at h ⊢
  simpa only [reducedVecDiff_smul] using h.fun_const_smul c
theorem HasReducedVecDerivAt.linear_right {v₁ v₂ : A → U} {d₁ d₂ : U} (c : K)
    (h₁ : HasReducedVecDerivAt SA u v₁ p d₁) (h₂ : HasReducedVecDerivAt SA u v₂ p d₂) :
    HasReducedVecDerivAt SA u (c • v₁ + v₂) p (c • d₁ + d₂) := (h₁.smul c).add h₂
end

@[simp] theorem reducedPointDeriv_zero_left (SA : PointwiseAffineSpace K U VecU A) (Φ : A → A)
    (p : A) : reducedPointDeriv SA 0 Φ p = 0 :=
  (hasReducedPointDerivAt_zero_left SA Φ p).reducedPointDeriv_eq
@[simp] theorem reducedPointDeriv_id (SA : PointwiseAffineSpace K U VecU A) (u : U) (p : A) :
    reducedPointDeriv SA u id p = u := (hasReducedPointDerivAt_id SA u p).reducedPointDeriv_eq
@[simp] theorem reducedVecDeriv_zero_left (SA : PointwiseAffineSpace K U VecU A)
    (vField : A → U) (p : A) : reducedVecDeriv SA 0 vField p = 0 :=
  (hasReducedVecDerivAt_zero_left SA vField p).reducedVecDeriv_eq
@[simp] theorem reducedVecDeriv_zero_field (SA : PointwiseAffineSpace K U VecU A) (u : U)
    (p : A) : reducedVecDeriv SA u 0 p = 0 :=
  (hasReducedVecDerivAt_zero_field SA u p).reducedVecDeriv_eq

/-- Reduced derivative $\nabla_{\boldsymbol{u}} \boldsymbol{v}(p) :=
\nabla_{\boldsymbol{u}(p)} \boldsymbol{v}(p)$ along a vector field `uField : A → U`. -/
noncomputable def reducedVecDerivAlong (SA : PointwiseAffineSpace K U VecU A)
    (uField vField : A → U) (p : A) : U := reducedVecDeriv SA (uField p) vField p

section
variable (SA : PointwiseAffineSpace K U VecU A)
theorem reducedVecDeriv_add (u : U) (v₁ v₂ : A → U) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) v₁ p) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) v₂ p) 0) :
    reducedVecDeriv SA u (v₁ + v₂) p = reducedVecDeriv SA u v₁ p + reducedVecDeriv SA u v₂ p := by
  simp only [reducedVecDeriv_def, reducedVecDiff_add]; exact deriv_fun_add h₁ h₂
theorem reducedVecDeriv_sub (u : U) (v₁ v₂ : A → U) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) v₁ p) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) v₂ p) 0) :
    reducedVecDeriv SA u (v₁ - v₂) p = reducedVecDeriv SA u v₁ p - reducedVecDeriv SA u v₂ p := by
  simp only [reducedVecDeriv_def, reducedVecDiff_sub]; exact deriv_fun_sub h₁ h₂
theorem reducedVecDeriv_neg (u : U) (vField : A → U) (p : A) :
    reducedVecDeriv SA u (-vField) p = -reducedVecDeriv SA u vField p := by
  simp only [reducedVecDeriv_def, reducedVecDiff_neg]; exact deriv.fun_neg
theorem reducedVecDeriv_smul (u : U) (c : K) (vField : A → U) (p : A) :
    reducedVecDeriv SA u (c • vField) p = c • reducedVecDeriv SA u vField p := by
  simp only [reducedVecDeriv_def, reducedVecDiff_smul]; exact deriv_fun_const_smul_field c _
theorem reducedVecDeriv_linear_right (u : U) (c : K) (v₁ v₂ : A → U) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) v₁ p) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • u) v₂ p) 0) :
    reducedVecDeriv SA u (c • v₁ + v₂) p =
      c • reducedVecDeriv SA u v₁ p + reducedVecDeriv SA u v₂ p := by
  rw [reducedVecDeriv_add SA u (c • v₁) v₂ p
    (by simpa only [reducedVecDiff_smul] using h₁.fun_const_smul c) h₂, reducedVecDeriv_smul]
/-- When `u ↦ reducedVecDeriv SA u vField p` is additive at `p`, it is `K`-linear in `u`. -/
theorem reducedVecDeriv_linear_left (vField : A → U) (p : A)
    (hadd : ∀ u₁ u₂ : U, reducedVecDeriv SA (u₁ + u₂) vField p =
      reducedVecDeriv SA u₁ vField p + reducedVecDeriv SA u₂ vField p) (c : K) (u₁ u₂ : U) :
    reducedVecDeriv SA (c • u₁ + u₂) vField p =
      c • reducedVecDeriv SA u₁ vField p + reducedVecDeriv SA u₂ vField p := by
  rw [hadd, reducedVecDeriv_smul_left]
theorem reducedVecDerivAlong_def (uField vField : A → U) (p : A) :
    reducedVecDerivAlong SA uField vField p = reducedVecDeriv SA (uField p) vField p := rfl
theorem reducedVecDerivAlong_smul_left (ϕ : FieldOn A K) (uField vField : A → U) (p : A) :
    reducedVecDerivAlong SA (ϕ • uField) vField p =
      ϕ p • reducedVecDerivAlong SA uField vField p :=
  reducedVecDeriv_smul_left SA (ϕ p) (uField p) vField p
theorem reducedVecDerivAlong_smul_left_fun (ϕ : FieldOn A K) (uField vField : A → U) :
    reducedVecDerivAlong SA (ϕ • uField) vField = ϕ • reducedVecDerivAlong SA uField vField :=
  funext fun p ↦ reducedVecDerivAlong_smul_left SA ϕ uField vField p
/-- `(A → K)`-linearity of `reducedVecDerivAlong` in `uField` at `p` under additivity. -/
theorem reducedVecDerivAlong_linear_left (vField : A → U) (p : A)
    (hadd : ∀ u₁ u₂ : U, reducedVecDeriv SA (u₁ + u₂) vField p =
      reducedVecDeriv SA u₁ vField p + reducedVecDeriv SA u₂ vField p)
    (ϕ : FieldOn A K) (u₁ u₂ : A → U) :
    reducedVecDerivAlong SA (ϕ • u₁ + u₂) vField p =
      (ϕ • reducedVecDerivAlong SA u₁ vField + reducedVecDerivAlong SA u₂ vField) p :=
  reducedVecDeriv_linear_left SA vField p hadd (ϕ p) (u₁ p) (u₂ p)
/-- `K`-linearity of `reducedVecDerivAlong` in `vField` at `p`. -/
theorem reducedVecDerivAlong_linear_right (uField : A → U) (c : K) (v₁ v₂ : A → U) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • uField p) v₁ p) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ reducedVecDiff SA (τ • uField p) v₂ p) 0) :
    reducedVecDerivAlong SA uField (c • v₁ + v₂) p =
      c • reducedVecDerivAlong SA uField v₁ p + reducedVecDerivAlong SA uField v₂ p :=
  reducedVecDeriv_linear_right SA (uField p) c v₁ v₂ p h₁ h₂
end

theorem HasReducedSubsetPointDerivAt.reducedSubsetPointDeriv_eq
    {SA : PointwiseAffineSpace K U VecU A} {s : Set A} {u : U} {Φ : A → s} {p : A} {d : U}
    (h : HasReducedSubsetPointDerivAt SA u Φ p d) : reducedSubsetPointDeriv SA u Φ p = d :=
  HasReducedPointDerivAt.reducedPointDeriv_eq h
theorem HasReducedSubsetPointDerivAt.smul_left
    {SA : PointwiseAffineSpace K U VecU A} {s : Set A} {u : U} {Φ : A → s} {p : A} {d : U}
    (h : HasReducedSubsetPointDerivAt SA u Φ p d) (c : K) :
    HasReducedSubsetPointDerivAt SA (c • u) Φ p (c • d) := HasReducedPointDerivAt.smul_left h c
theorem HasReducedSubmoduleVecDerivAt.reducedSubmoduleVecDeriv_eq
    {SA : PointwiseAffineSpace K U VecU A} {W : Submodule K U} {u : U} {vField : A → W}
    {p : A} {d : U} (h : HasReducedSubmoduleVecDerivAt SA u vField p d) :
    reducedSubmoduleVecDeriv SA u vField p = d := HasReducedVecDerivAt.reducedVecDeriv_eq h
theorem HasReducedSubmoduleVecDerivAt.smul_left {SA : PointwiseAffineSpace K U VecU A}
    {W : Submodule K U} {u : U} {vField : A → W} {p : A} {d : U}
    (h : HasReducedSubmoduleVecDerivAt SA u vField p d) (c : K) :
    HasReducedSubmoduleVecDerivAt SA (c • u) vField p (c • d) := HasReducedVecDerivAt.smul_left h c
theorem HasReducedSubmoduleVecDerivAt.add {SA : PointwiseAffineSpace K U VecU A}
    {W : Submodule K U} {u : U} {v₁ v₂ : A → W} {p : A} {d₁ d₂ : U}
    (h₁ : HasReducedSubmoduleVecDerivAt SA u v₁ p d₁)
    (h₂ : HasReducedSubmoduleVecDerivAt SA u v₂ p d₂) :
    HasReducedSubmoduleVecDerivAt SA u (v₁ + v₂) p (d₁ + d₂) := by
  have h : Subtype.val ∘ (v₁ + v₂) = Subtype.val ∘ v₁ + Subtype.val ∘ v₂ := rfl
  rw [HasReducedSubmoduleVecDerivAt, h]; exact HasReducedVecDerivAt.add h₁ h₂
theorem HasReducedSubmoduleVecDerivAt.smul {SA : PointwiseAffineSpace K U VecU A}
    {W : Submodule K U} {u : U} {vField : A → W} {p : A} {d : U} (c : K)
    (h : HasReducedSubmoduleVecDerivAt SA u vField p d) :
    HasReducedSubmoduleVecDerivAt SA u (c • vField) p (c • d) := by
  have hcomp : Subtype.val ∘ (c • vField) = c • (Subtype.val ∘ vField) := rfl
  rw [HasReducedSubmoduleVecDerivAt, hcomp]; exact HasReducedVecDerivAt.smul c h
theorem HasReducedSubmoduleVecDerivAt.tendsto_transition_eval
    {SA : PointwiseAffineSpace K U VecU A} {W : Submodule K U} {u : U} {vField : A → W}
    {p : A} {d : U} (h : HasReducedSubmoduleVecDerivAt SA u vField p d) :
    Tendsto (fun τ : K ↦
        SA.transition p (SA.step p (τ • u)) ((vField (SA.step p (τ • u))).1))
      (nhdsWithin 0 {0}ᶜ) (nhds (vField p).1) := by
  have h' : HasReducedVecDerivAt SA u (Subtype.val ∘ vField) p d := h
  simpa [Function.comp_def] using h'.tendsto_transition_eval

end ReducedAndPlainPointwiseDerivs

section PlainDeriv

variable {K U VecU A V : Type*} [NontriviallyNormedField K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [NormedAddCommGroup V] [NormedSpace K V]

/-- `vField : A → V` has plain derivative `d : V` with respect to `u : U` at `p : A`. Applies
directly to vector fields `A → V`, scalar fields `A → K`, and covector fields `A → (W →L[K] K)`.
-/
def HasPlainDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (vField : A → V) (p : A) (d : V) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • (vField (SA.step p (τ • u)) - vField p))
    (nhdsWithin 0 {0}ᶜ) (nhds d)

/-- The plain derivative $\delta_u \boldsymbol{v}(p)$ (totalized to `0` when non-differentiable).
-/
noncomputable def plainDeriv (SA : PointwiseAffineSpace K U VecU A)
    (u : U) (vField : A → V) (p : A) : V :=
  deriv (fun τ : K ↦ vField (SA.step p (τ • u))) 0

/-- Plain derivative $\delta_{\boldsymbol{u}} \boldsymbol{v}(p) :=
\delta_{\boldsymbol{u}(p)} \boldsymbol{v}(p)$ along a vector field `uField : A → U`. -/
noncomputable def plainDerivAlong (SA : PointwiseAffineSpace K U VecU A)
    (uField : A → U) (vField : A → V) (p : A) : V := plainDeriv SA (uField p) vField p

section
variable (SA : PointwiseAffineSpace K U VecU A)
theorem hasPlainDerivAt_iff_hasDerivAt (u : U) (vField : A → V) (p : A) (d : V) :
    HasPlainDerivAt SA u vField p d ↔
      HasDerivAt (fun τ : K ↦ vField (SA.step p (τ • u))) d 0 := by
  change Tendsto (fun τ : K ↦ τ⁻¹ • plainDiff SA (τ • u) vField p) (𝓝[≠] 0) (𝓝 d) ↔ _
  rw [tendsto_inv_smul_iff_hasDerivAt (fun w ↦ plainDiff SA w vField p)
    (plainDiff_zero_left SA vField p) u d]
  exact hasDerivAt_sub_const_iff (vField p)
theorem plainDeriv_def (u : U) (vField : A → V) (p : A) :
    plainDeriv SA u vField p = deriv (fun τ : K ↦ vField (SA.step p (τ • u))) 0 := rfl
theorem plainDeriv_eq_deriv_plainDiff (u : U) (vField : A → V) (p : A) :
    plainDeriv SA u vField p = deriv (fun τ : K ↦ plainDiff SA (τ • u) vField p) 0 := by
  rw [plainDeriv_def]; exact (deriv_sub_const (vField p)).symm
@[simp] theorem hasPlainDerivAt_const (u : U) (c : V) (p : A) :
    HasPlainDerivAt SA u (fun _ ↦ c) p 0 := by
  rw [hasPlainDerivAt_iff_hasDerivAt]; exact hasDerivAt_const (0 : K) c
@[simp] theorem hasPlainDerivAt_zero_field (u : U) (p : A) :
    HasPlainDerivAt SA u (0 : A → V) p 0 := hasPlainDerivAt_const SA u 0 p
@[simp] theorem hasPlainDerivAt_zero_left (vField : A → V) (p : A) :
    HasPlainDerivAt SA 0 vField p 0 := by
  rw [hasPlainDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (vField p)
theorem plainDeriv_smul_left (c : K) (u : U) (vField : A → V) (p : A) :
    plainDeriv SA (c • u) vField p = c • plainDeriv SA u vField p := by
  rw [plainDeriv_eq_deriv_plainDiff, plainDeriv_eq_deriv_plainDiff]
  exact deriv_smul_left_of_zero (fun w ↦ plainDiff SA w vField p)
    (plainDiff_zero_left SA vField p) c u
theorem hasCompleteVecDerivAt_iff_hasPlainDerivAt_of_isAffineFlat {VecV : Type*}
    [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV V] {SB : PointwiseAffineSpace K V VecV V}
    (hSB : SB.IsAffineFlat) (u : U) (vField : A → V) (p : A) (d : V) :
    HasCompleteVecDerivAt SA SB u vField p d ↔ HasPlainDerivAt SA u vField p d := by
  simp only [HasCompleteVecDerivAt, HasPlainDerivAt, completeVecDiff_of_isAffineFlat SA hSB,
    plainDiff_def]
theorem completeVecDeriv_eq_plainDeriv_of_isAffineFlat {VecV : Type*} [AddCommGroup VecV]
    [Module K VecV] [AddTorsor VecV V] {SB : PointwiseAffineSpace K V VecV V}
    (hSB : SB.IsAffineFlat) (u : U) (vField : A → V) (p : A) :
    completeVecDeriv SA SB u vField p = plainDeriv SA u vField p := by
  rw [completeVecDeriv_def, plainDeriv_eq_deriv_plainDiff]
  simp only [completeVecDiff_of_isAffineFlat SA hSB]
@[simp] theorem hasCompleteVecDerivAt_canonical_iff (u : U) (vField : A → V) (p : A) (d : V) :
    HasCompleteVecDerivAt SA (PointwiseAffineSpace.canonical K V) u vField p d ↔
      HasPlainDerivAt SA u vField p d :=
  hasCompleteVecDerivAt_iff_hasPlainDerivAt_of_isAffineFlat SA
    PointwiseAffineSpace.isAffineFlat_canonical u vField p d
@[simp] theorem completeVecDeriv_canonical_eq_plainDeriv (u : U) (vField : A → V) (p : A) :
    completeVecDeriv SA (PointwiseAffineSpace.canonical K V) u vField p =
      plainDeriv SA u vField p :=
  completeVecDeriv_eq_plainDeriv_of_isAffineFlat SA
    PointwiseAffineSpace.isAffineFlat_canonical u vField p
theorem plainDeriv_add (u : U) (v₁ v₂ : A → V) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (SA.step p (τ • u))) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (SA.step p (τ • u))) 0) :
    plainDeriv SA u (v₁ + v₂) p = plainDeriv SA u v₁ p + plainDeriv SA u v₂ p :=
  deriv_fun_add h₁ h₂
theorem plainDeriv_sub (u : U) (v₁ v₂ : A → V) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (SA.step p (τ • u))) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (SA.step p (τ • u))) 0) :
    plainDeriv SA u (v₁ - v₂) p = plainDeriv SA u v₁ p - plainDeriv SA u v₂ p :=
  deriv_fun_sub h₁ h₂
theorem plainDeriv_neg (u : U) (vField : A → V) (p : A) :
    plainDeriv SA u (-vField) p = -plainDeriv SA u vField p := deriv.fun_neg
theorem plainDeriv_smul (u : U) (c : K) (vField : A → V) (p : A) :
    plainDeriv SA u (c • vField) p = c • plainDeriv SA u vField p :=
  deriv_fun_const_smul_field c _
theorem plainDeriv_linear_right (u : U) (c : K) (v₁ v₂ : A → V) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (SA.step p (τ • u))) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (SA.step p (τ • u))) 0) :
    plainDeriv SA u (c • v₁ + v₂) p = c • plainDeriv SA u v₁ p + plainDeriv SA u v₂ p := by
  rw [plainDeriv_add SA u (c • v₁) v₂ p (h₁.fun_const_smul c) h₂, plainDeriv_smul]
/-- When `u ↦ plainDeriv SA u vField p` is additive at `p`, it is `K`-linear in `u`. -/
theorem plainDeriv_linear_left (vField : A → V) (p : A)
    (hadd : ∀ u₁ u₂ : U, plainDeriv SA (u₁ + u₂) vField p =
      plainDeriv SA u₁ vField p + plainDeriv SA u₂ vField p) (c : K) (u₁ u₂ : U) :
    plainDeriv SA (c • u₁ + u₂) vField p =
      c • plainDeriv SA u₁ vField p + plainDeriv SA u₂ vField p := by
  rw [hadd, plainDeriv_smul_left]
/-- When `SB` is affine flat, `completeVecDeriv SA SB` is `K`-linear in `vField`. -/
theorem completeVecDeriv_add_of_isAffineFlat {VecV : Type*} [AddCommGroup VecV] [Module K VecV]
    [AddTorsor VecV V] {SB : PointwiseAffineSpace K V VecV V} (hSB : SB.IsAffineFlat)
    (u : U) (v₁ v₂ : A → V) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (SA.step p (τ • u))) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (SA.step p (τ • u))) 0) :
    completeVecDeriv SA SB u (v₁ + v₂) p =
      completeVecDeriv SA SB u v₁ p + completeVecDeriv SA SB u v₂ p := by
  simp only [completeVecDeriv_eq_plainDeriv_of_isAffineFlat SA hSB]
  exact plainDeriv_add SA u v₁ v₂ p h₁ h₂
theorem plainDerivAlong_def (uField : A → U) (vField : A → V) (p : A) :
    plainDerivAlong SA uField vField p = plainDeriv SA (uField p) vField p := rfl
theorem plainDerivAlong_smul_left (ϕ : FieldOn A K) (uField : A → U) (vField : A → V) (p : A) :
    plainDerivAlong SA (ϕ • uField) vField p = ϕ p • plainDerivAlong SA uField vField p :=
  plainDeriv_smul_left SA (ϕ p) (uField p) vField p
theorem plainDerivAlong_smul_left_fun (ϕ : FieldOn A K) (uField : A → U) (vField : A → V) :
    plainDerivAlong SA (ϕ • uField) vField = ϕ • plainDerivAlong SA uField vField :=
  funext fun p ↦ plainDerivAlong_smul_left SA ϕ uField vField p
/-- `(A → K)`-linearity of `plainDerivAlong` in `uField` at `p` under additivity. -/
theorem plainDerivAlong_linear_left (vField : A → V) (p : A)
    (hadd : ∀ u₁ u₂ : U, plainDeriv SA (u₁ + u₂) vField p =
      plainDeriv SA u₁ vField p + plainDeriv SA u₂ vField p) (ϕ : FieldOn A K) (u₁ u₂ : A → U) :
    plainDerivAlong SA (ϕ • u₁ + u₂) vField p =
      (ϕ • plainDerivAlong SA u₁ vField + plainDerivAlong SA u₂ vField) p :=
  plainDeriv_linear_left SA vField p hadd (ϕ p) (u₁ p) (u₂ p)
/-- `K`-linearity of `plainDerivAlong` in `vField` at `p`. -/
theorem plainDerivAlong_linear_right (uField : A → U) (c : K) (v₁ v₂ : A → V) (p : A)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (SA.step p (τ • uField p))) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (SA.step p (τ • uField p))) 0) :
    plainDerivAlong SA uField (c • v₁ + v₂) p =
      c • plainDerivAlong SA uField v₁ p + plainDerivAlong SA uField v₂ p :=
  plainDeriv_linear_right SA (uField p) c v₁ v₂ p h₁ h₂
end

section
variable {SA : PointwiseAffineSpace K U VecU A} {u : U} {vField : A → V} {p : A} {d d₁ d₂ : V}
theorem HasPlainDerivAt.plainDeriv_eq (h : HasPlainDerivAt SA u vField p d) :
    plainDeriv SA u vField p = d := ((hasPlainDerivAt_iff_hasDerivAt SA u vField p d).mp h).deriv
theorem HasPlainDerivAt.unique (h₁ : HasPlainDerivAt SA u vField p d₁)
    (h₂ : HasPlainDerivAt SA u vField p d₂) : d₁ = d₂ :=
  ((hasPlainDerivAt_iff_hasDerivAt SA u vField p d₁).mp h₁).unique
    ((hasPlainDerivAt_iff_hasDerivAt SA u vField p d₂).mp h₂)
theorem HasPlainDerivAt.differentiableAt (h : HasPlainDerivAt SA u vField p d) :
    DifferentiableAt K (fun τ : K ↦ vField (SA.step p (τ • u))) 0 :=
  ((hasPlainDerivAt_iff_hasDerivAt SA u vField p d).mp h).differentiableAt
theorem HasPlainDerivAt.smul_left (h : HasPlainDerivAt SA u vField p d) (c : K) :
    HasPlainDerivAt SA (c • u) vField p (c • d) := by
  rw [hasPlainDerivAt_iff_hasDerivAt] at h ⊢
  exact hasDerivAt_smul_left_of_zero (fun w ↦ vField (SA.step p w)) h c
/-- Existence of `HasPlainDerivAt` implies directional continuity of `τ ↦ v(p + \overline{τu})`
towards `v(p)`. -/
theorem HasPlainDerivAt.tendsto_eval (h : HasPlainDerivAt SA u vField p d) :
    Tendsto (fun τ : K ↦ vField (SA.step p (τ • u))) (nhdsWithin 0 {0}ᶜ) (nhds (vField p)) := by
  have hcont := ((hasPlainDerivAt_iff_hasDerivAt SA u vField p d).mp h).continuousAt.tendsto
  simpa using hcont.mono_left nhdsWithin_le_nhds
theorem HasPlainDerivAt.add {v₁ v₂ : A → V} {d₁ d₂ : V} (h₁ : HasPlainDerivAt SA u v₁ p d₁)
    (h₂ : HasPlainDerivAt SA u v₂ p d₂) : HasPlainDerivAt SA u (v₁ + v₂) p (d₁ + d₂) := by
  rw [hasPlainDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢; exact h₁.fun_add h₂
theorem HasPlainDerivAt.sub {v₁ v₂ : A → V} {d₁ d₂ : V} (h₁ : HasPlainDerivAt SA u v₁ p d₁)
    (h₂ : HasPlainDerivAt SA u v₂ p d₂) : HasPlainDerivAt SA u (v₁ - v₂) p (d₁ - d₂) := by
  rw [hasPlainDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢; exact h₁.fun_sub h₂
theorem HasPlainDerivAt.neg (h : HasPlainDerivAt SA u vField p d) :
    HasPlainDerivAt SA u (-vField) p (-d) := by
  rw [hasPlainDerivAt_iff_hasDerivAt] at h ⊢; exact h.fun_neg
theorem HasPlainDerivAt.smul (c : K) (h : HasPlainDerivAt SA u vField p d) :
    HasPlainDerivAt SA u (c • vField) p (c • d) := by
  rw [hasPlainDerivAt_iff_hasDerivAt] at h ⊢; exact h.fun_const_smul c
end

@[simp] theorem plainDeriv_const (SA : PointwiseAffineSpace K U VecU A) (u : U) (c : V) (p : A) :
    plainDeriv SA u (fun _ ↦ c) p = 0 := (hasPlainDerivAt_const SA u c p).plainDeriv_eq
@[simp] theorem plainDeriv_zero_field (SA : PointwiseAffineSpace K U VecU A) (u : U) (p : A) :
    plainDeriv SA u (0 : A → V) p = 0 := (hasPlainDerivAt_zero_field SA u p).plainDeriv_eq
@[simp] theorem plainDeriv_zero_left (SA : PointwiseAffineSpace K U VecU A) (vField : A → V)
    (p : A) : plainDeriv SA 0 vField p = 0 := (hasPlainDerivAt_zero_left SA vField p).plainDeriv_eq

end PlainDeriv

section OnVecDerivatives
section CompleteOnVec
variable {K U V VecV B : Type*} [NontriviallyNormedField K] [AddCommGroup U] [Module K U]
  [NormedAddCommGroup V] [NormedSpace K V] [AddCommGroup VecV] [Module K VecV]
/-- `Φ : U → B` has complete point-field derivative `d : V` on `U` along `u` at `x`. -/
def HasCompletePointOnVecDerivAt [AddTorsor VecV B] (SB : PointwiseAffineSpace K V VecV B)
    (u : U) (Φ : U → B) (x : U) (d : V) : Prop :=
  HasCompletePointDerivAt (PointwiseAffineSpace.canonical K U) SB u Φ x d
/-- The complete point-field derivative $\dot{\overline{\triangledown}}_u \Phi(x)$ on `U`. -/
noncomputable def completePointOnVecDeriv [AddTorsor VecV B]
    (SB : PointwiseAffineSpace K V VecV B) (u : U) (Φ : U → B) (x : U) : V :=
  completePointDeriv (PointwiseAffineSpace.canonical K U) SB u Φ x
/-- `vField : U → V` has complete vector-field derivative `d : V` on `U` along `u` at `x`. -/
def HasCompleteVecOnVecDerivAt [AddTorsor VecV V] (SB : PointwiseAffineSpace K V VecV V)
    (u : U) (vField : U → V) (x : U) (d : V) : Prop :=
  HasCompleteVecDerivAt (PointwiseAffineSpace.canonical K U) SB u vField x d
/-- The complete vector-field derivative $\overline{\triangledown}_u \boldsymbol{v}(x)$ on `U`.
-/
noncomputable def completeVecOnVecDeriv [AddTorsor VecV V]
    (SB : PointwiseAffineSpace K V VecV V) (u : U) (vField : U → V) (x : U) : V :=
  completeVecDeriv (PointwiseAffineSpace.canonical K U) SB u vField x
section
variable [AddTorsor VecV B] (SB : PointwiseAffineSpace K V VecV B)
/-- Explicit `x + τ • u` slope characterization of `HasCompletePointOnVecDerivAt`. -/
theorem hasCompletePointOnVecDerivAt_iff_tendsto (u : U) (Φ : U → B) (x : U) (d : V) :
    HasCompletePointOnVecDerivAt SB u Φ x d ↔
      Tendsto (fun τ : K ↦ τ⁻¹ • (SB.frame (Φ x)).symm (Φ (x + τ • u) -ᵥ Φ x))
        (nhdsWithin 0 {0}ᶜ) (nhds d) := by
  simp only [HasCompletePointOnVecDerivAt, HasCompletePointDerivAt, completePointDiff_def,
    PointwiseAffineSpace.canonical_step_eq_add]
theorem hasCompletePointOnVecDerivAt_iff_hasDerivAt (u : U) (Φ : U → B) (x : U) (d : V) :
    HasCompletePointOnVecDerivAt SB u Φ x d ↔
      HasDerivAt (fun τ : K ↦ (SB.frame (Φ x)).symm (Φ (x + τ • u) -ᵥ Φ x)) d 0 := by
  rw [HasCompletePointOnVecDerivAt, hasCompletePointDerivAt_iff_hasDerivAt]
  simp only [completePointDiff_def, PointwiseAffineSpace.canonical_step_eq_add]
theorem completePointOnVecDeriv_def (u : U) (Φ : U → B) (x : U) :
    completePointOnVecDeriv SB u Φ x =
      completePointDeriv (PointwiseAffineSpace.canonical K U) SB u Φ x := rfl
theorem completePointOnVecDeriv_eq_deriv (u : U) (Φ : U → B) (x : U) :
    completePointOnVecDeriv SB u Φ x =
      deriv (fun τ : K ↦ (SB.frame (Φ x)).symm (Φ (x + τ • u) -ᵥ Φ x)) 0 := by
  simp only [completePointOnVecDeriv, completePointDeriv_def, completePointDiff_def,
    PointwiseAffineSpace.canonical_step_eq_add]
end
theorem HasCompletePointOnVecDerivAt.completePointOnVecDeriv_eq [AddTorsor VecV B]
    {SB : PointwiseAffineSpace K V VecV B} {u : U} {Φ : U → B} {x : U} {d : V}
    (h : HasCompletePointOnVecDerivAt SB u Φ x d) : completePointOnVecDeriv SB u Φ x = d :=
  HasCompletePointDerivAt.completePointDeriv_eq h
theorem HasCompletePointOnVecDerivAt.unique [AddTorsor VecV B]
    {SB : PointwiseAffineSpace K V VecV B} {u : U} {Φ : U → B} {x : U} {d₁ d₂ : V}
    (h₁ : HasCompletePointOnVecDerivAt SB u Φ x d₁)
    (h₂ : HasCompletePointOnVecDerivAt SB u Φ x d₂) : d₁ = d₂ :=
  HasCompletePointDerivAt.unique h₁ h₂
section
variable [AddTorsor VecV V] (SB : PointwiseAffineSpace K V VecV V)
/-- Explicit `x + τ • u` slope characterization of `HasCompleteVecOnVecDerivAt`. -/
theorem hasCompleteVecOnVecDerivAt_iff_tendsto (u : U) (vField : U → V) (x : U) (d : V) :
    HasCompleteVecOnVecDerivAt SB u vField x d ↔
      Tendsto (fun τ : K ↦
          τ⁻¹ • (SB.transition (vField x) (vField (x + τ • u)) (vField (x + τ • u)) - vField x))
        (nhdsWithin 0 {0}ᶜ) (nhds d) := by
  simp only [HasCompleteVecOnVecDerivAt, HasCompleteVecDerivAt, completeVecDiff_def,
    PointwiseAffineSpace.canonical_step_eq_add]
theorem hasCompleteVecOnVecDerivAt_iff_hasDerivAt (u : U) (vField : U → V) (x : U) (d : V) :
    HasCompleteVecOnVecDerivAt SB u vField x d ↔
      HasDerivAt (fun τ : K ↦
          SB.transition (vField x) (vField (x + τ • u)) (vField (x + τ • u)) - vField x) d 0 := by
  rw [HasCompleteVecOnVecDerivAt, hasCompleteVecDerivAt_iff_hasDerivAt]
  simp only [completeVecDiff_def, PointwiseAffineSpace.canonical_step_eq_add]
theorem completeVecOnVecDeriv_def (u : U) (vField : U → V) (x : U) :
    completeVecOnVecDeriv SB u vField x =
      completeVecDeriv (PointwiseAffineSpace.canonical K U) SB u vField x := rfl
theorem completeVecOnVecDeriv_eq_deriv (u : U) (vField : U → V) (x : U) :
    completeVecOnVecDeriv SB u vField x =
      deriv (fun τ : K ↦
        SB.transition (vField x) (vField (x + τ • u)) (vField (x + τ • u)) - vField x) 0 := by
  simp only [completeVecOnVecDeriv, completeVecDeriv_def, completeVecDiff_def,
    PointwiseAffineSpace.canonical_step_eq_add]
end
theorem HasCompleteVecOnVecDerivAt.completeVecOnVecDeriv_eq [AddTorsor VecV V]
    {SB : PointwiseAffineSpace K V VecV V} {u : U} {vField : U → V} {x : U} {d : V}
    (h : HasCompleteVecOnVecDerivAt SB u vField x d) : completeVecOnVecDeriv SB u vField x = d :=
  HasCompleteVecDerivAt.completeVecDeriv_eq h
theorem HasCompleteVecOnVecDerivAt.unique [AddTorsor VecV V]
    {SB : PointwiseAffineSpace K V VecV V} {u : U} {vField : U → V} {x : U} {d₁ d₂ : V}
    (h₁ : HasCompleteVecOnVecDerivAt SB u vField x d₁)
    (h₂ : HasCompleteVecOnVecDerivAt SB u vField x d₂) : d₁ = d₂ :=
  HasCompleteVecDerivAt.unique h₁ h₂
end CompleteOnVec

section ReducedPointOnVec
section
variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
section
variable {VecU : Type*} [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU U]
/-- The reduced point-field difference $\dot{\mathcal{D}}_u \Phi(x) =
\boldsymbol{\mathfrak{a}}(x)^{-1}(\Phi(x + u) -ᵥ \Phi(x))$ on `U`. -/
def onVecReducedPointDiff (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (Φ : U → U) (x : U) : U := (SA.frame x).symm (Φ (x + u) -ᵥ Φ x)
theorem onVecReducedPointDiff_def (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (Φ : U → U) (x : U) :
    onVecReducedPointDiff SA u Φ x = (SA.frame x).symm (Φ (x + u) -ᵥ Φ x) := rfl
@[simp, grind =] theorem onVecReducedPointDiff_zero_left (SA : PointwiseAffineSpace K U VecU U)
    (Φ : U → U) (x : U) : onVecReducedPointDiff SA 0 Φ x = 0 := by simp [onVecReducedPointDiff]
end
@[simp] theorem onVecReducedPointDiff_canonical (u : U) (Φ : U → U) (x : U) :
    onVecReducedPointDiff (PointwiseAffineSpace.canonical K U) u Φ x = Φ (x + u) - Φ x := by
  simp [onVecReducedPointDiff]
end
section
variable {K U : Type*} [NontriviallyNormedField K] [NormedAddCommGroup U] [NormedSpace K U]
section
variable {VecU : Type*} [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU U]
/-- `Φ : U → U` has reduced point-field derivative `d : U` on `U` along `u` at `x`. -/
def HasReducedPointOnVecDerivAt (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (Φ : U → U) (x : U) (d : U) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • onVecReducedPointDiff SA (τ • u) Φ x)
    (nhdsWithin 0 {0}ᶜ) (nhds d)
/-- The reduced point-field derivative $\dot{\triangledown}_u \Phi(x)$ on `U`. -/
noncomputable def reducedPointOnVecDeriv (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (Φ : U → U) (x : U) : U :=
  deriv (fun τ : K ↦ onVecReducedPointDiff SA (τ • u) Φ x) 0
section
variable (SA : PointwiseAffineSpace K U VecU U)
theorem hasReducedPointOnVecDerivAt_iff_hasDerivAt (u : U) (Φ : U → U) (x : U) (d : U) :
    HasReducedPointOnVecDerivAt SA u Φ x d ↔
      HasDerivAt (fun τ : K ↦ onVecReducedPointDiff SA (τ • u) Φ x) d 0 :=
  tendsto_inv_smul_iff_hasDerivAt (fun w ↦ onVecReducedPointDiff SA w Φ x)
    (onVecReducedPointDiff_zero_left SA Φ x) u d
theorem reducedPointOnVecDeriv_def (u : U) (Φ : U → U) (x : U) :
    reducedPointOnVecDeriv SA u Φ x =
      deriv (fun τ : K ↦ onVecReducedPointDiff SA (τ • u) Φ x) 0 := rfl
@[simp] theorem hasReducedPointOnVecDerivAt_zero_left (Φ : U → U) (x : U) :
    HasReducedPointOnVecDerivAt SA 0 Φ x 0 := by
  rw [hasReducedPointOnVecDerivAt_iff_hasDerivAt]; simpa using hasDerivAt_const (0 : K) (0 : U)
theorem reducedPointOnVecDeriv_smul_left (c : K) (u : U) (Φ : U → U) (x : U) :
    reducedPointOnVecDeriv SA (c • u) Φ x = c • reducedPointOnVecDeriv SA u Φ x :=
  deriv_smul_left_of_zero (fun w ↦ onVecReducedPointDiff SA w Φ x)
    (onVecReducedPointDiff_zero_left SA Φ x) c u
end
theorem HasReducedPointOnVecDerivAt.reducedPointOnVecDeriv_eq
    {SA : PointwiseAffineSpace K U VecU U} {u : U} {Φ : U → U} {x : U} {d : U}
    (h : HasReducedPointOnVecDerivAt SA u Φ x d) : reducedPointOnVecDeriv SA u Φ x = d :=
  ((hasReducedPointOnVecDerivAt_iff_hasDerivAt SA u Φ x d).mp h).deriv
theorem HasReducedPointOnVecDerivAt.unique
    {SA : PointwiseAffineSpace K U VecU U} {u : U} {Φ : U → U} {x : U} {d₁ d₂ : U}
    (h₁ : HasReducedPointOnVecDerivAt SA u Φ x d₁)
    (h₂ : HasReducedPointOnVecDerivAt SA u Φ x d₂) : d₁ = d₂ :=
  ((hasReducedPointOnVecDerivAt_iff_hasDerivAt SA u Φ x d₁).mp h₁).unique
    ((hasReducedPointOnVecDerivAt_iff_hasDerivAt SA u Φ x d₂).mp h₂)
@[simp] theorem reducedPointOnVecDeriv_zero_left (SA : PointwiseAffineSpace K U VecU U)
    (Φ : U → U) (x : U) : reducedPointOnVecDeriv SA 0 Φ x = 0 :=
  (hasReducedPointOnVecDerivAt_zero_left SA Φ x).reducedPointOnVecDeriv_eq
end
@[simp] theorem hasReducedPointOnVecDerivAt_canonical_iff (u : U) (Φ : U → U) (x : U) (d : U) :
    HasReducedPointOnVecDerivAt (PointwiseAffineSpace.canonical K U) u Φ x d ↔
      HasLineDerivAt K Φ d x u := by
  rw [hasReducedPointOnVecDerivAt_iff_hasDerivAt]
  simp only [onVecReducedPointDiff_canonical, HasLineDerivAt]
  exact hasDerivAt_sub_const_iff (Φ x)
@[simp] theorem reducedPointOnVecDeriv_canonical_eq (u : U) (Φ : U → U) (x : U) :
    reducedPointOnVecDeriv (PointwiseAffineSpace.canonical K U) u Φ x = lineDeriv K Φ x u := by
  simp only [reducedPointOnVecDeriv, onVecReducedPointDiff_canonical, lineDeriv]
  exact deriv_sub_const (Φ x)
end
end ReducedPointOnVec

section ReducedOnVec
section
variable {K U VecU : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU U]

/-- The mixed reduced difference $\mathcal{D}_u \boldsymbol{v}(x) =
x^{-1} \circ (x + \overline{u})(\boldsymbol{v}(x + u)) - \boldsymbol{v}(x)$ for `vField : U → U`
and a pointwise affine structure `SA` on `U`. -/
def onVecReducedDiff (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (vField : U → U) (x : U) : U :=
  SA.transition x (SA.step x u) (vField (x + u)) - vField x

section
variable (SA : PointwiseAffineSpace K U VecU U)
theorem onVecReducedDiff_def (u : U) (vField : U → U) (x : U) :
    onVecReducedDiff SA u vField x =
      SA.transition x (SA.step x u) (vField (x + u)) - vField x := rfl
theorem onVecReducedDiff_eq_frame_symm_sub (u : U) (vField : U → U) (x : U) :
    onVecReducedDiff SA u vField x =
      (SA.frame x).symm (SA.frame (SA.step x u) (vField (x + u)) - SA.frame x (vField x)) := by
  rw [onVecReducedDiff_def, map_sub, ← PointwiseAffineSpace.transition_apply,
    LinearEquiv.symm_apply_apply]
@[simp, grind =] theorem onVecReducedDiff_zero_left (vField : U → U) (x : U) :
    onVecReducedDiff SA 0 vField x = 0 := by
  rw [onVecReducedDiff_def, PointwiseAffineSpace.step_zero, PointwiseAffineSpace.transition_self]
  simp
@[simp, grind =] theorem onVecReducedDiff_zero_field (u x : U) :
    onVecReducedDiff SA u 0 x = 0 := by
  simp only [onVecReducedDiff_def, Pi.zero_apply, map_zero, sub_self]
@[simp] theorem onVecReducedDiff_add (u : U) (v₁ v₂ : U → U) (x : U) :
    onVecReducedDiff SA u (v₁ + v₂) x =
      onVecReducedDiff SA u v₁ x + onVecReducedDiff SA u v₂ x := by
  simp only [onVecReducedDiff_def, Pi.add_apply, map_add]; abel
@[simp] theorem onVecReducedDiff_sub (u : U) (v₁ v₂ : U → U) (x : U) :
    onVecReducedDiff SA u (v₁ - v₂) x =
      onVecReducedDiff SA u v₁ x - onVecReducedDiff SA u v₂ x := by
  simp only [onVecReducedDiff_def, Pi.sub_apply, map_sub]; abel
@[simp] theorem onVecReducedDiff_neg (u : U) (vField : U → U) (x : U) :
    onVecReducedDiff SA u (-vField) x = -onVecReducedDiff SA u vField x := by
  simp only [onVecReducedDiff_def, Pi.neg_apply, map_neg]; abel
@[simp] theorem onVecReducedDiff_smul (u : U) (c : K) (vField : U → U) (x : U) :
    onVecReducedDiff SA u (c • vField) x = c • onVecReducedDiff SA u vField x := by
  simp only [onVecReducedDiff_def, Pi.smul_apply, map_smul, smul_sub]
end
end

variable {K U VecU : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U]
  [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU U]

/-- `vField : U → U` has reduced derivative `d : U` on `U` along `u` at `x` (using
`SA.step x (τ • u)` in the frame transition and `x + τ • u` in the argument of `vField`). -/
def HasReducedOnVecDerivAt (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (vField : U → U) (x : U) (d : U) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • onVecReducedDiff SA (τ • u) vField x)
    (nhdsWithin 0 {0}ᶜ) (nhds d)

/-- The reduced derivative $\triangledown_u \boldsymbol{v}(x)$ on `U` (totalized to `0` when
non-differentiable). -/
noncomputable def reducedOnVecDeriv (SA : PointwiseAffineSpace K U VecU U)
    (u : U) (vField : U → U) (x : U) : U :=
  deriv (fun τ : K ↦ onVecReducedDiff SA (τ • u) vField x) 0

/-- Reduced derivative $\triangledown_{\boldsymbol{u}} \boldsymbol{v}(x) :=
\triangledown_{\boldsymbol{u}(x)} \boldsymbol{v}(x)$ on `U` along `uField : U → U`. -/
noncomputable def reducedOnVecDerivAlong (SA : PointwiseAffineSpace K U VecU U)
    (uField vField : U → U) (x : U) : U := reducedOnVecDeriv SA (uField x) vField x

section
variable (SA : PointwiseAffineSpace K U VecU U)
theorem hasReducedOnVecDerivAt_iff_hasDerivAt (u : U) (vField : U → U) (x : U) (d : U) :
    HasReducedOnVecDerivAt SA u vField x d ↔
      HasDerivAt (fun τ : K ↦ onVecReducedDiff SA (τ • u) vField x) d 0 :=
  tendsto_inv_smul_iff_hasDerivAt (fun w ↦ onVecReducedDiff SA w vField x)
    (onVecReducedDiff_zero_left SA vField x) u d
theorem reducedOnVecDeriv_def (u : U) (vField : U → U) (x : U) :
    reducedOnVecDeriv SA u vField x =
      deriv (fun τ : K ↦ onVecReducedDiff SA (τ • u) vField x) 0 := rfl
@[simp] theorem hasReducedOnVecDerivAt_zero_left (vField : U → U) (x : U) :
    HasReducedOnVecDerivAt SA 0 vField x 0 := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt]
  simpa only [smul_zero, onVecReducedDiff_zero_left] using hasDerivAt_const (0 : K) (0 : U)
@[simp] theorem hasReducedOnVecDerivAt_zero_field (u x : U) :
    HasReducedOnVecDerivAt SA u 0 x 0 := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt]
  simpa only [onVecReducedDiff_zero_field] using hasDerivAt_const (0 : K) (0 : U)
theorem reducedOnVecDeriv_smul_left (c : K) (u : U) (vField : U → U) (x : U) :
    reducedOnVecDeriv SA (c • u) vField x = c • reducedOnVecDeriv SA u vField x :=
  deriv_smul_left_of_zero (fun w ↦ onVecReducedDiff SA w vField x)
    (onVecReducedDiff_zero_left SA vField x) c u
theorem reducedOnVecDeriv_add (u : U) (v₁ v₂ : U → U) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) v₁ x) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) v₂ x) 0) :
    reducedOnVecDeriv SA u (v₁ + v₂) x =
      reducedOnVecDeriv SA u v₁ x + reducedOnVecDeriv SA u v₂ x := by
  simp only [reducedOnVecDeriv_def, onVecReducedDiff_add]; exact deriv_fun_add h₁ h₂
theorem reducedOnVecDeriv_sub (u : U) (v₁ v₂ : U → U) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) v₁ x) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) v₂ x) 0) :
    reducedOnVecDeriv SA u (v₁ - v₂) x =
      reducedOnVecDeriv SA u v₁ x - reducedOnVecDeriv SA u v₂ x := by
  simp only [reducedOnVecDeriv_def, onVecReducedDiff_sub]; exact deriv_fun_sub h₁ h₂
theorem reducedOnVecDeriv_neg (u : U) (vField : U → U) (x : U) :
    reducedOnVecDeriv SA u (-vField) x = -reducedOnVecDeriv SA u vField x := by
  simp only [reducedOnVecDeriv_def, onVecReducedDiff_neg]; exact deriv.fun_neg
theorem reducedOnVecDeriv_smul (u : U) (c : K) (vField : U → U) (x : U) :
    reducedOnVecDeriv SA u (c • vField) x = c • reducedOnVecDeriv SA u vField x := by
  simp only [reducedOnVecDeriv_def, onVecReducedDiff_smul]
  exact deriv_fun_const_smul_field c _
theorem reducedOnVecDeriv_linear_right (u : U) (c : K) (v₁ v₂ : U → U) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) v₁ x) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) v₂ x) 0) :
    reducedOnVecDeriv SA u (c • v₁ + v₂) x =
      c • reducedOnVecDeriv SA u v₁ x + reducedOnVecDeriv SA u v₂ x := by
  rw [reducedOnVecDeriv_add SA u (c • v₁) v₂ x
    (by simpa only [onVecReducedDiff_smul] using h₁.fun_const_smul c) h₂, reducedOnVecDeriv_smul]
/-- When `u ↦ reducedOnVecDeriv SA u vField x` is additive at `x`, it is `K`-linear in `u`. -/
theorem reducedOnVecDeriv_linear_left (vField : U → U) (x : U)
    (hadd : ∀ u₁ u₂ : U, reducedOnVecDeriv SA (u₁ + u₂) vField x =
      reducedOnVecDeriv SA u₁ vField x + reducedOnVecDeriv SA u₂ vField x) (c : K) (u₁ u₂ : U) :
    reducedOnVecDeriv SA (c • u₁ + u₂) vField x =
      c • reducedOnVecDeriv SA u₁ vField x + reducedOnVecDeriv SA u₂ vField x := by
  rw [hadd, reducedOnVecDeriv_smul_left]
theorem reducedOnVecDerivAlong_def (uField vField : U → U) (x : U) :
    reducedOnVecDerivAlong SA uField vField x = reducedOnVecDeriv SA (uField x) vField x := rfl
theorem reducedOnVecDerivAlong_smul_left (ϕ : FieldOn U K) (uField vField : U → U) (x : U) :
    reducedOnVecDerivAlong SA (ϕ • uField) vField x =
      ϕ x • reducedOnVecDerivAlong SA uField vField x :=
  reducedOnVecDeriv_smul_left SA (ϕ x) (uField x) vField x
theorem reducedOnVecDerivAlong_smul_left_fun (ϕ : FieldOn U K) (uField vField : U → U) :
    reducedOnVecDerivAlong SA (ϕ • uField) vField = ϕ • reducedOnVecDerivAlong SA uField vField :=
  funext fun x ↦ reducedOnVecDerivAlong_smul_left SA ϕ uField vField x
/-- `(U → K)`-linearity of `reducedOnVecDerivAlong` in `uField` at `x` under additivity. -/
theorem reducedOnVecDerivAlong_linear_left (vField : U → U) (x : U)
    (hadd : ∀ u₁ u₂ : U, reducedOnVecDeriv SA (u₁ + u₂) vField x =
      reducedOnVecDeriv SA u₁ vField x + reducedOnVecDeriv SA u₂ vField x)
    (ϕ : FieldOn U K) (u₁ u₂ : U → U) :
    reducedOnVecDerivAlong SA (ϕ • u₁ + u₂) vField x =
      (ϕ • reducedOnVecDerivAlong SA u₁ vField + reducedOnVecDerivAlong SA u₂ vField) x :=
  reducedOnVecDeriv_linear_left SA vField x hadd (ϕ x) (u₁ x) (u₂ x)
/-- `K`-linearity of `reducedOnVecDerivAlong` in `vField` at `x`. -/
theorem reducedOnVecDerivAlong_linear_right (uField : U → U) (c : K) (v₁ v₂ : U → U) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • uField x) v₁ x) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • uField x) v₂ x) 0) :
    reducedOnVecDerivAlong SA uField (c • v₁ + v₂) x =
      c • reducedOnVecDerivAlong SA uField v₁ x + reducedOnVecDerivAlong SA uField v₂ x :=
  reducedOnVecDeriv_linear_right SA (uField x) c v₁ v₂ x h₁ h₂
end

section
variable {SA : PointwiseAffineSpace K U VecU U} {u : U} {vField : U → U} {x : U} {d d₁ d₂ : U}
theorem HasReducedOnVecDerivAt.reducedOnVecDeriv_eq
    (h : HasReducedOnVecDerivAt SA u vField x d) : reducedOnVecDeriv SA u vField x = d :=
  ((hasReducedOnVecDerivAt_iff_hasDerivAt SA u vField x d).mp h).deriv
theorem HasReducedOnVecDerivAt.unique (h₁ : HasReducedOnVecDerivAt SA u vField x d₁)
    (h₂ : HasReducedOnVecDerivAt SA u vField x d₂) : d₁ = d₂ :=
  ((hasReducedOnVecDerivAt_iff_hasDerivAt SA u vField x d₁).mp h₁).unique
    ((hasReducedOnVecDerivAt_iff_hasDerivAt SA u vField x d₂).mp h₂)
theorem HasReducedOnVecDerivAt.differentiableAt (h : HasReducedOnVecDerivAt SA u vField x d) :
    DifferentiableAt K (fun τ : K ↦ onVecReducedDiff SA (τ • u) vField x) 0 :=
  ((hasReducedOnVecDerivAt_iff_hasDerivAt SA u vField x d).mp h).differentiableAt
theorem HasReducedOnVecDerivAt.smul_left (h : HasReducedOnVecDerivAt SA u vField x d) (c : K) :
    HasReducedOnVecDerivAt SA (c • u) vField x (c • d) := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt] at h ⊢
  exact hasDerivAt_smul_left_of_zero (fun w ↦ onVecReducedDiff SA w vField x) h c
/-- Existence of `HasReducedOnVecDerivAt` implies directional continuity of
`τ ↦ x⁻¹ ∘ (x + \overline{τu}) (v(x + τu))` towards `v(x)`. -/
theorem HasReducedOnVecDerivAt.tendsto_transition_eval
    (h : HasReducedOnVecDerivAt SA u vField x d) :
    Tendsto (fun τ : K ↦ SA.transition x (SA.step x (τ • u)) (vField (x + τ • u)))
      (nhdsWithin 0 {0}ᶜ) (nhds (vField x)) := by
  have hdiff := tendsto_eval_of_hasDerivAt (fun w ↦ onVecReducedDiff SA w vField x)
    (onVecReducedDiff_zero_left SA vField x)
    ((hasReducedOnVecDerivAt_iff_hasDerivAt SA u vField x d).mp h)
  simpa only [onVecReducedDiff_def, sub_add_cancel, zero_add] using hdiff.add_const (vField x)
theorem HasReducedOnVecDerivAt.add {v₁ v₂ : U → U} {d₁ d₂ : U}
    (h₁ : HasReducedOnVecDerivAt SA u v₁ x d₁) (h₂ : HasReducedOnVecDerivAt SA u v₂ x d₂) :
    HasReducedOnVecDerivAt SA u (v₁ + v₂) x (d₁ + d₂) := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢
  simpa only [onVecReducedDiff_add] using h₁.fun_add h₂
theorem HasReducedOnVecDerivAt.sub {v₁ v₂ : U → U} {d₁ d₂ : U}
    (h₁ : HasReducedOnVecDerivAt SA u v₁ x d₁) (h₂ : HasReducedOnVecDerivAt SA u v₂ x d₂) :
    HasReducedOnVecDerivAt SA u (v₁ - v₂) x (d₁ - d₂) := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢
  simpa only [onVecReducedDiff_sub] using h₁.fun_sub h₂
theorem HasReducedOnVecDerivAt.neg (h : HasReducedOnVecDerivAt SA u vField x d) :
    HasReducedOnVecDerivAt SA u (-vField) x (-d) := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt] at h ⊢
  simpa only [onVecReducedDiff_neg] using h.fun_neg
theorem HasReducedOnVecDerivAt.smul (c : K) (h : HasReducedOnVecDerivAt SA u vField x d) :
    HasReducedOnVecDerivAt SA u (c • vField) x (c • d) := by
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt] at h ⊢
  simpa only [onVecReducedDiff_smul] using h.fun_const_smul c
end

@[simp] theorem reducedOnVecDeriv_zero_left (SA : PointwiseAffineSpace K U VecU U) (vField : U → U)
    (x : U) : reducedOnVecDeriv SA 0 vField x = 0 :=
  (hasReducedOnVecDerivAt_zero_left SA vField x).reducedOnVecDeriv_eq
@[simp] theorem reducedOnVecDeriv_zero_field (SA : PointwiseAffineSpace K U VecU U) (u x : U) :
    reducedOnVecDeriv SA u 0 x = 0 :=
  (hasReducedOnVecDerivAt_zero_field SA u x).reducedOnVecDeriv_eq

end ReducedOnVec

section PlainOnVec

variable (K : Type*) [NontriviallyNormedField K]
variable {U V : Type*} [AddCommGroup U] [Module K U] [NormedAddCommGroup V] [NormedSpace K V]

/-- `vField : U → V` has plain derivative `d : V` on `U` along `u` at `x`. Applies directly to
vector, scalar, and covector fields on `U`. -/
def HasPlainOnVecDerivAt (u : U) (vField : U → V) (x : U) (d : V) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • (vField (x + τ • u) - vField x)) (nhdsWithin 0 {0}ᶜ) (nhds d)

/-- The plain derivative $\partial_u \boldsymbol{v}(x)$ on `U` (totalized to `0` when
non-differentiable). -/
noncomputable def plainOnVecDeriv (u : U) (vField : U → V) (x : U) : V :=
  deriv (fun τ : K ↦ vField (x + τ • u)) 0

/-- Plain derivative $\partial_{\boldsymbol{u}} \boldsymbol{v}(x) :=
\partial_{\boldsymbol{u}(x)} \boldsymbol{v}(x)$ on `U` along `uField : U → U`. -/
noncomputable def plainOnVecDerivAlong (uField : U → U) (vField : U → V) (x : U) : V :=
  plainOnVecDeriv K (uField x) vField x

theorem hasPlainOnVecDerivAt_iff_hasDerivAt (u : U) (vField : U → V) (x : U) (d : V) :
    HasPlainOnVecDerivAt K u vField x d ↔ HasDerivAt (fun τ : K ↦ vField (x + τ • u)) d 0 := by
  rw [HasPlainOnVecDerivAt, ← hasLineDerivAt_iff_tendsto_slope_zero, HasLineDerivAt]
@[grind =] theorem hasPlainOnVecDerivAt_iff_hasLineDerivAt (u : U) (vField : U → V) (x : U)
    (d : V) : HasPlainOnVecDerivAt K u vField x d ↔ HasLineDerivAt K vField d x u := by
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt, HasLineDerivAt]
theorem plainOnVecDeriv_def (u : U) (vField : U → V) (x : U) :
    plainOnVecDeriv K u vField x = deriv (fun τ : K ↦ vField (x + τ • u)) 0 := rfl
@[grind =] theorem plainOnVecDeriv_eq_lineDeriv (u : U) (vField : U → V) (x : U) :
    plainOnVecDeriv K u vField x = lineDeriv K vField x u := rfl
@[simp] theorem hasPlainDerivAt_canonical_iff (u : U) (vField : U → V) (x : U) (d : V) :
    HasPlainDerivAt (PointwiseAffineSpace.canonical K U) u vField x d ↔
      HasPlainOnVecDerivAt K u vField x d := by
  simp only [HasPlainDerivAt, HasPlainOnVecDerivAt, PointwiseAffineSpace.canonical_step_eq_add]
@[simp] theorem plainDeriv_canonical_eq (u : U) (vField : U → V) (x : U) :
    plainDeriv (PointwiseAffineSpace.canonical K U) u vField x = plainOnVecDeriv K u vField x := by
  simp only [plainDeriv, plainOnVecDeriv, PointwiseAffineSpace.canonical_step_eq_add]
theorem plainOnVecDeriv_add (u : U) (v₁ v₂ : U → V) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (x + τ • u)) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (x + τ • u)) 0) :
    plainOnVecDeriv K u (v₁ + v₂) x = plainOnVecDeriv K u v₁ x + plainOnVecDeriv K u v₂ x :=
  deriv_fun_add h₁ h₂
theorem plainOnVecDeriv_sub (u : U) (v₁ v₂ : U → V) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (x + τ • u)) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (x + τ • u)) 0) :
    plainOnVecDeriv K u (v₁ - v₂) x = plainOnVecDeriv K u v₁ x - plainOnVecDeriv K u v₂ x :=
  deriv_fun_sub h₁ h₂
theorem plainOnVecDeriv_neg (u : U) (vField : U → V) (x : U) :
    plainOnVecDeriv K u (-vField) x = -plainOnVecDeriv K u vField x := deriv.fun_neg
theorem plainOnVecDeriv_smul (u : U) (c : K) (vField : U → V) (x : U) :
    plainOnVecDeriv K u (c • vField) x = c • plainOnVecDeriv K u vField x :=
  deriv_fun_const_smul_field c _

section
variable {K}
theorem HasPlainOnVecDerivAt.plainOnVecDeriv_eq {u : U} {vField : U → V} {x : U} {d : V}
    (h : HasPlainOnVecDerivAt K u vField x d) : plainOnVecDeriv K u vField x = d :=
  ((hasPlainOnVecDerivAt_iff_hasLineDerivAt K u vField x d).mp h).lineDeriv
theorem HasPlainOnVecDerivAt.unique {u : U} {vField : U → V} {x : U} {d₁ d₂ : V}
    (h₁ : HasPlainOnVecDerivAt K u vField x d₁) (h₂ : HasPlainOnVecDerivAt K u vField x d₂) :
    d₁ = d₂ := ((hasPlainOnVecDerivAt_iff_hasDerivAt K u vField x d₁).mp h₁).unique
  ((hasPlainOnVecDerivAt_iff_hasDerivAt K u vField x d₂).mp h₂)
theorem HasPlainOnVecDerivAt.differentiableAt {u : U} {vField : U → V} {x : U} {d : V}
    (h : HasPlainOnVecDerivAt K u vField x d) :
    DifferentiableAt K (fun τ : K ↦ vField (x + τ • u)) 0 :=
  ((hasPlainOnVecDerivAt_iff_hasDerivAt K u vField x d).mp h).differentiableAt
@[simp] theorem hasPlainOnVecDerivAt_const (u : U) (c : V) (x : U) :
    HasPlainOnVecDerivAt K u (fun _ ↦ c) x 0 := by
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt]; exact hasDerivAt_const (0 : K) c
@[simp] theorem plainOnVecDeriv_const (u : U) (c : V) (x : U) :
    plainOnVecDeriv K u (fun _ ↦ c) x = 0 := (hasPlainOnVecDerivAt_const u c x).plainOnVecDeriv_eq
@[simp] theorem hasPlainOnVecDerivAt_zero_field (u : U) (x : U) :
    HasPlainOnVecDerivAt K u (0 : U → V) x 0 := hasPlainOnVecDerivAt_const u 0 x
@[simp] theorem plainOnVecDeriv_zero_field (u : U) (x : U) :
    plainOnVecDeriv K u (0 : U → V) x = 0 :=
  (hasPlainOnVecDerivAt_zero_field u x).plainOnVecDeriv_eq
@[simp] theorem hasPlainOnVecDerivAt_zero_left (vField : U → V) (x : U) :
    HasPlainOnVecDerivAt K 0 vField x 0 := by
  rw [hasPlainOnVecDerivAt_iff_hasLineDerivAt]; exact hasLineDerivAt_zero
@[simp] theorem plainOnVecDeriv_zero_left (vField : U → V) (x : U) :
    plainOnVecDeriv K 0 vField x = 0 := (hasPlainOnVecDerivAt_zero_left vField x).plainOnVecDeriv_eq
theorem HasPlainOnVecDerivAt.smul_left {u : U} {vField : U → V} {x : U} {d : V}
    (h : HasPlainOnVecDerivAt K u vField x d) (c : K) :
    HasPlainOnVecDerivAt K (c • u) vField x (c • d) := by
  rw [hasPlainOnVecDerivAt_iff_hasLineDerivAt] at h ⊢; exact h.smul c
theorem plainOnVecDeriv_smul_left (c : K) (u : U) (vField : U → V) (x : U) :
    plainOnVecDeriv K (c • u) vField x = c • plainOnVecDeriv K u vField x := by
  simp only [plainOnVecDeriv_eq_lineDeriv]; exact lineDeriv_smul
/-- Existence of `HasPlainOnVecDerivAt` implies directional continuity of `τ ↦ v(x + τu)`
towards `v(x)`. -/
theorem HasPlainOnVecDerivAt.tendsto_eval {u : U} {vField : U → V} {x : U} {d : V}
    (h : HasPlainOnVecDerivAt K u vField x d) :
    Tendsto (fun τ : K ↦ vField (x + τ • u)) (nhdsWithin 0 {0}ᶜ) (nhds (vField x)) := by
  have hcont := ((hasPlainOnVecDerivAt_iff_hasDerivAt K u vField x d).mp h).continuousAt.tendsto
  simpa using hcont.mono_left nhdsWithin_le_nhds
theorem HasPlainOnVecDerivAt.add {u : U} {v₁ v₂ : U → V} {x : U} {d₁ d₂ : V}
    (h₁ : HasPlainOnVecDerivAt K u v₁ x d₁) (h₂ : HasPlainOnVecDerivAt K u v₂ x d₂) :
    HasPlainOnVecDerivAt K u (v₁ + v₂) x (d₁ + d₂) := by
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢; exact h₁.fun_add h₂
theorem HasPlainOnVecDerivAt.sub {u : U} {v₁ v₂ : U → V} {x : U} {d₁ d₂ : V}
    (h₁ : HasPlainOnVecDerivAt K u v₁ x d₁) (h₂ : HasPlainOnVecDerivAt K u v₂ x d₂) :
    HasPlainOnVecDerivAt K u (v₁ - v₂) x (d₁ - d₂) := by
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢; exact h₁.fun_sub h₂
theorem HasPlainOnVecDerivAt.neg {u : U} {vField : U → V} {x : U} {d : V}
    (h : HasPlainOnVecDerivAt K u vField x d) : HasPlainOnVecDerivAt K u (-vField) x (-d) := by
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt] at h ⊢; exact h.fun_neg
theorem HasPlainOnVecDerivAt.smul {u : U} {vField : U → V} {x : U} {d : V} (c : K)
    (h : HasPlainOnVecDerivAt K u vField x d) :
    HasPlainOnVecDerivAt K u (c • vField) x (c • d) := by
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt] at h ⊢; exact h.fun_const_smul c
end

theorem plainOnVecDeriv_linear_right (u : U) (c : K) (v₁ v₂ : U → V) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (x + τ • u)) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (x + τ • u)) 0) :
    plainOnVecDeriv K u (c • v₁ + v₂) x =
      c • plainOnVecDeriv K u v₁ x + plainOnVecDeriv K u v₂ x := by
  rw [plainOnVecDeriv_add K u (c • v₁) v₂ x (h₁.fun_const_smul c) h₂, plainOnVecDeriv_smul]
/-- When `u ↦ plainOnVecDeriv K u vField x` is additive at `x`, it is `K`-linear in `u`. -/
theorem plainOnVecDeriv_linear_left (vField : U → V) (x : U)
    (hadd : ∀ u₁ u₂ : U, plainOnVecDeriv K (u₁ + u₂) vField x =
      plainOnVecDeriv K u₁ vField x + plainOnVecDeriv K u₂ vField x) (c : K) (u₁ u₂ : U) :
    plainOnVecDeriv K (c • u₁ + u₂) vField x =
      c • plainOnVecDeriv K u₁ vField x + plainOnVecDeriv K u₂ vField x := by
  rw [hadd, plainOnVecDeriv_smul_left]
theorem plainOnVecDerivAlong_def (uField : U → U) (vField : U → V) (x : U) :
    plainOnVecDerivAlong K uField vField x = plainOnVecDeriv K (uField x) vField x := rfl
theorem plainOnVecDerivAlong_smul_left (ϕ : FieldOn U K) (uField : U → U) (vField : U → V)
    (x : U) :
    plainOnVecDerivAlong K (ϕ • uField) vField x = ϕ x • plainOnVecDerivAlong K uField vField x :=
  plainOnVecDeriv_smul_left (ϕ x) (uField x) vField x
theorem plainOnVecDerivAlong_smul_left_fun (ϕ : FieldOn U K) (uField : U → U) (vField : U → V) :
    plainOnVecDerivAlong K (ϕ • uField) vField = ϕ • plainOnVecDerivAlong K uField vField :=
  funext fun x ↦ plainOnVecDerivAlong_smul_left K ϕ uField vField x
/-- `(U → K)`-linearity of `plainOnVecDerivAlong` in `uField` at `x` under additivity. -/
theorem plainOnVecDerivAlong_linear_left (vField : U → V) (x : U)
    (hadd : ∀ u₁ u₂ : U, plainOnVecDeriv K (u₁ + u₂) vField x =
      plainOnVecDeriv K u₁ vField x + plainOnVecDeriv K u₂ vField x)
    (ϕ : FieldOn U K) (u₁ u₂ : U → U) :
    plainOnVecDerivAlong K (ϕ • u₁ + u₂) vField x =
      (ϕ • plainOnVecDerivAlong K u₁ vField + plainOnVecDerivAlong K u₂ vField) x :=
  plainOnVecDeriv_linear_left K vField x hadd (ϕ x) (u₁ x) (u₂ x)
/-- `K`-linearity of `plainOnVecDerivAlong` in `vField` at `x`. -/
theorem plainOnVecDerivAlong_linear_right (uField : U → U) (c : K) (v₁ v₂ : U → V) (x : U)
    (h₁ : DifferentiableAt K (fun τ : K ↦ v₁ (x + τ • uField x)) 0)
    (h₂ : DifferentiableAt K (fun τ : K ↦ v₂ (x + τ • uField x)) 0) :
    plainOnVecDerivAlong K uField (c • v₁ + v₂) x =
      c • plainOnVecDerivAlong K uField v₁ x + plainOnVecDerivAlong K uField v₂ x :=
  plainOnVecDeriv_linear_right K (uField x) c v₁ v₂ x h₁ h₂

end PlainOnVec

end OnVecDerivatives

end Papers.arxiv_2509_06748.Affine.Pointwise

