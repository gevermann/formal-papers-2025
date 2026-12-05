module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orientable Hypersurfaces and Jordan–Brouwer Separation

Formalization of the first part of Section 5.4 (`\label{sec:levelsets}`: orientable
$C^k$-hypersurfaces and the Jordan–Brouwer separation theorem) of Christian Kuehn and Sara-Viola
Kuntz, *The Influence of the Memory Capacity of Neural DDEs on the Universal Approximation
Property*, `arXiv:2505.07244v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_07244.euclideanGrad`, `Papers.arxiv_2505_07244.IsCkHypersurface`,
  `Papers.arxiv_2505_07244.IsNormalToHypersurfaceAt`,
  `Papers.arxiv_2505_07244.IsOrientableCkHypersurface`.
- `Papers.arxiv_2505_07244.jordan_brouwer_orientable_hypersurface`: Jordan–Brouwer separation for
  closed, connected, orientable $C^k$-hypersurfaces ($k \ge 1$) in $\mathbb{R}^m$.

## Source correspondence

- `\label{def:hypersurface}`: `Papers.arxiv_2505_07244.euclideanGrad`,
  `Papers.arxiv_2505_07244.IsCkHypersurface`,
  `Papers.arxiv_2505_07244.IsNormalToHypersurfaceAt`,
  `Papers.arxiv_2505_07244.isNormalToHypersurfaceAt_iff_curve_orthog`,
  `Papers.arxiv_2505_07244.IsOrientableCkHypersurface`.
- `\label{th:JordanBrouwer}`:
  `Papers.arxiv_2505_07244.jordan_brouwer_orientable_hypersurface`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07244

open Set Filter
open scoped ContDiff Topology

/-! ### 1. Euclidean Gradient and Orientable $C^k$-Hypersurfaces -/

section Hypersurface

/-- Coordinate Euclidean gradient $\nabla \varphi(x) \in \mathbb{R}^m$ of $\varphi$ at $x$. -/
noncomputable def euclideanGrad {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ fderiv ℝ φ x (Pi.single j 1)

theorem euclideanGrad_def {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    euclideanGrad φ x = fun j ↦ fderiv ℝ φ x (Pi.single j 1) := by unfold euclideanGrad; rfl

@[simp, grind =]
theorem euclideanGrad_apply {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (j : Fin m) :
    euclideanGrad φ x j = fderiv ℝ φ x (Pi.single j 1) := by unfold euclideanGrad; rfl

/-- Standard dot product of $\nabla \varphi(x)$ with $w$ recovers $D\varphi(x)(w)$. -/
theorem dotProduct_euclideanGrad {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (_hφ : DifferentiableAt ℝ φ x) (w : Fin m → ℝ) :
    dotProduct (euclideanGrad φ x) w = fderiv ℝ φ x w := by
  have hw : (∑ j : Fin m, w j • Pi.single j (1 : ℝ)) = w := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hw]
  simp [map_sum, dotProduct, mul_comm]

/-- Nonvanishing of $\nabla \varphi(x)$ is equivalent to nonvanishing of $D\varphi(x)$. -/
theorem euclideanGrad_ne_zero_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hφ : DifferentiableAt ℝ φ x) : euclideanGrad φ x ≠ 0 ↔ fderiv ℝ φ x ≠ 0 :=
  not_iff_not.mpr ⟨fun h ↦ by ext w; rw [← dotProduct_euclideanGrad hφ w, h]; simp,
    fun h ↦ by ext j; simp [euclideanGrad, h]⟩

/-- A subset $\mathcal{M} \subset \mathbb{R}^m$ is a $C^k$-hypersurface ($k \ge 1$) if locally it
is a regular level set of a $C^k$ scalar function. -/
def IsCkHypersurface {m : ℕ} (k : ℕ) (M : Set (Fin m → ℝ)) : Prop :=
  1 ≤ k ∧ ∀ x ∈ M, ∃ U : Set (Fin m → ℝ), IsOpen U ∧ x ∈ U ∧
    ∃ φ : (Fin m → ℝ) → ℝ, ContDiffOn ℝ k φ U ∧ (∀ y ∈ U, euclideanGrad φ y ≠ 0) ∧
      ∃ z : ℝ, {y ∈ U | φ y = z} = M ∩ U

theorem isCkHypersurface_def {m : ℕ} (k : ℕ) (M : Set (Fin m → ℝ)) :
    IsCkHypersurface k M = (1 ≤ k ∧ ∀ x ∈ M, ∃ U : Set (Fin m → ℝ), IsOpen U ∧ x ∈ U ∧
      ∃ φ : (Fin m → ℝ) → ℝ, ContDiffOn ℝ k φ U ∧ (∀ y ∈ U, euclideanGrad φ y ≠ 0) ∧
        ∃ z : ℝ, {y ∈ U | φ y = z} = M ∩ U) := by unfold IsCkHypersurface; rfl

theorem isCkHypersurface_iff {m : ℕ} {k : ℕ} {M : Set (Fin m → ℝ)} :
    IsCkHypersurface k M ↔ 1 ≤ k ∧ ∀ x ∈ M, ∃ U : Set (Fin m → ℝ), IsOpen U ∧ x ∈ U ∧
      ∃ φ : (Fin m → ℝ) → ℝ, ContDiffOn ℝ k φ U ∧ (∀ y ∈ U, euclideanGrad φ y ≠ 0) ∧
        ∃ z : ℝ, {y ∈ U | φ y = z} = M ∩ U := Iff.rfl

/-- Monotonicity of $C^k$-hypersurfaces in the regularity order $1 \le k_1 \le k_2$. -/
theorem IsCkHypersurface.mono {m : ℕ} {k₁ k₂ : ℕ} {M : Set (Fin m → ℝ)}
    (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) (hM : IsCkHypersurface k₂ M) : IsCkHypersurface k₁ M :=
  ⟨hk₁, fun x hx ↦ let ⟨U, hU, hxU, φ, hφ, hg, z, hz⟩ := hM.2 x hx
    ⟨U, hU, hxU, φ, hφ.of_le (Nat.cast_le.mpr hle), hg, z, hz⟩⟩

/-- A vector $\mathrm{nrm} \in \mathbb{R}^m$ is normal to $\mathcal{M}$ at $x$ if it is orthogonal
to $\ker \nabla \varphi(x)$ for every regular local defining function $\varphi$ at $x$. -/
def IsNormalToHypersurfaceAt {m : ℕ} (M : Set (Fin m → ℝ)) (x nrm : Fin m → ℝ) : Prop :=
  ∀ (U : Set (Fin m → ℝ)) (φ : (Fin m → ℝ) → ℝ) (z : ℝ),
    IsOpen U → x ∈ U → DifferentiableOn ℝ φ U → euclideanGrad φ x ≠ 0 →
      {y ∈ U | φ y = z} = M ∩ U →
      ∀ w : Fin m → ℝ, dotProduct (euclideanGrad φ x) w = 0 → dotProduct nrm w = 0

/-- Scalar multiples preserve `IsNormalToHypersurfaceAt`. -/
theorem IsNormalToHypersurfaceAt.smul {m : ℕ} {M : Set (Fin m → ℝ)} {x nrm : Fin m → ℝ}
    (hn : IsNormalToHypersurfaceAt M x nrm) (c : ℝ) :
    IsNormalToHypersurfaceAt M x (c • nrm) :=
  fun U φ z hU hxU hφ hgr hz w hw ↦ by
    simp [smul_dotProduct, hn U φ z hU hxU hφ hgr hz w hw]

private lemma dotProduct_self_pos {m : ℕ} {g : Fin m → ℝ} (hg : g ≠ 0) : 0 < dotProduct g g :=
  let ⟨i, hi⟩ := Function.ne_iff.mp hg
  Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (g j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma eq_smul_of_ker {m : ℕ} {g nrm : Fin m → ℝ} (hg : g ≠ 0)
    (hker : ∀ w : Fin m → ℝ, dotProduct g w = 0 → dotProduct nrm w = 0) :
    nrm = (dotProduct nrm g / dotProduct g g) • g := by
  have hgg := (dotProduct_self_pos hg).ne'; set c := nrm ⬝ᵥ g / (g ⬝ᵥ g); set w := nrm - c • g
  have hgw : g ⬝ᵥ w = 0 := by simp [w, c, dotProduct_comm g nrm, div_mul_cancel₀ _ hgg]
  have hww : w ⬝ᵥ w = 0 := by
    rw [show w ⬝ᵥ w = w ⬝ᵥ nrm - c * (w ⬝ᵥ g) by simp [w, dotProduct_sub, dotProduct_smul],
      dotProduct_comm w nrm, dotProduct_comm w g, hker w hgw, hgw]; ring
  exact sub_eq_zero.mp (by_contra fun hne ↦ (dotProduct_self_pos hne).ne' hww)

/-- Any vector normal to $\mathcal{M}$ at $x$ is collinear with $\nabla \varphi(x)$ for every
regular local defining function $\varphi$ at $x$. -/
theorem eq_smul_euclideanGrad_of_isNormalToHypersurfaceAt {m : ℕ} {M : Set (Fin m → ℝ)}
    {x nrm : Fin m → ℝ} {U : Set (Fin m → ℝ)} {φ : (Fin m → ℝ) → ℝ} {z : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hφ : DifferentiableOn ℝ φ U) (hgrad : euclideanGrad φ x ≠ 0)
    (hz : {y ∈ U | φ y = z} = M ∩ U) (hnrm : IsNormalToHypersurfaceAt M x nrm) :
    nrm = (dotProduct nrm (euclideanGrad φ x) /
      dotProduct (euclideanGrad φ x) (euclideanGrad φ x)) • euclideanGrad φ x :=
  eq_smul_of_ker hgrad (hnrm U φ z hU hxU hφ hgrad hz)

private lemma grad_dot_deriv_zero {m : ℕ} {M U : Set (Fin m → ℝ)} {φ : (Fin m → ℝ) → ℝ} {z : ℝ}
    {x : Fin m → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hφ : DifferentiableOn ℝ φ U)
    (hz : {y ∈ U | φ y = z} = M ∩ U) {γ : ℝ → Fin m → ℝ} (hγ0 : γ 0 = x)
    (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ M) (hγd : DifferentiableAt ℝ γ 0) :
    dotProduct (euclideanGrad φ x) (deriv γ 0) = 0 := by
  subst hγ0; have hφ_at := hφ.differentiableAt (hU.mem_nhds hxU)
  have hevz : (fun t ↦ φ (γ t)) =ᶠ[𝓝 0] fun _ ↦ z := by
    filter_upwards [hγM, hγd.continuousAt.eventually (hU.mem_nhds hxU)] with t htM htU
    exact (hz.symm.subset ⟨htM, htU⟩).2
  rw [dotProduct_euclideanGrad hφ_at]
  exact (hφ_at.hasFDerivAt.comp_hasDerivAt 0 hγd.hasDerivAt).unique
    ((hasDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hevz)

private lemma exists_curve_with_deriv {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM : IsCkHypersurface k M) {x : Fin m → ℝ} (hx : x ∈ M) :
    ∃ g : Fin m → ℝ, g ≠ 0 ∧ ∀ w : Fin m → ℝ, dotProduct g w = 0 →
      ∃ γ : ℝ → Fin m → ℝ, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ M) ∧
        DifferentiableAt ℝ γ 0 ∧ deriv γ 0 = w := by
  rcases hM.2 x hx with ⟨U, hU, hxU, φ, hφ, hgrad, z, hz⟩
  have hφs := ((hφ.of_le (Nat.one_le_cast.mpr hM.1)).contDiffAt
    (hU.mem_nhds hxU)).hasStrictFDerivAt_fderiv one_ne_zero
  set g := euclideanGrad φ x; have hg := hgrad x hxU
  have hgg := (dotProduct_self_pos hg).ne'; refine ⟨g, hg, fun w hgw ↦ ?_⟩
  let dψ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight g
  let ψ : ℝ × ℝ → Fin m → ℝ := fun p ↦ x + p.1 • w + p.2 • g
  have hψ0 : ψ (0, 0) = x := by simp [ψ]
  have hψ : HasStrictFDerivAt ψ dψ (0, 0) := by
    simpa [ψ, dψ, add_assoc] using (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul_const
      w).add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul_const g)).const_add x
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((g ⬝ᵥ g) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((g ⬝ᵥ g)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun p ↦ Prod.ext rfl (by change (g ⬝ᵥ g)⁻¹ * ((g ⬝ᵥ g) * p.2) = p.2
                              rw [← mul_assoc, inv_mul_cancel₀ hgg, one_mul]))
    (fun p ↦ Prod.ext rfl (by change (g ⬝ᵥ g) * ((g ⬝ᵥ g)⁻¹ * p.2) = p.2
                              rw [← mul_assoc, mul_inv_cancel₀ hgg, one_mul]))
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, φ (ψ p))
  have hF : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have heq : (fderiv ℝ φ x).comp dψ = (g ⬝ᵥ g) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp [dψ, ← dotProduct_euclideanGrad hφs.differentiableAt, g, hgw]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk
      (heq ▸ ((show HasStrictFDerivAt φ (fderiv ℝ φ x) (ψ (0, 0)) by rwa [hψ0]).comp (0, 0) hψ))
  have hF0 : F (0, 0) = (0, z) := by simp [F, hψ0, (hz.symm.subset ⟨hx, hxU⟩).2]
  let H := hF.localInverse F L (0, 0); let path : ℝ → ℝ × ℝ := fun t ↦ (t, z)
  have hH0 : H (0, z) = (0, 0) := by rw [← hF0]; exact hF.localInverse_apply_image
  have hγ_fd : HasFDerivAt (ψ ∘ H ∘ path) (dψ.comp ((L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod 0))) 0 :=
    (show HasFDerivAt ψ dψ (H (path 0)) by simp only [path, hH0]; exact hψ.hasFDerivAt).comp 0
      ((by simpa [H, path, hF0] using hF.to_localInverse :
          HasStrictFDerivAt H _ _).hasFDerivAt.comp 0
        ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const z (0 : ℝ))))
  have hγ0 : (ψ ∘ H ∘ path) 0 = x := by simp [path, hH0, hψ0]
  refine ⟨ψ ∘ H ∘ path, hγ0, ?_, hγ_fd.differentiableAt, ?_⟩
  · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hF0 ▸ hF.eventually_right_inverse), hγ_fd.differentiableAt.continuousAt.eventually
      (hγ0 ▸ hU.mem_nhds hxU)] with t ht1 ht2
    exact (hz.subset ⟨ht2, congr_arg Prod.snd ht1⟩).1
  · rw [hγ_fd.hasDerivAt.deriv]; have hL : L.symm (1, 0) = (1, 0) := by ext <;> simp [L]
    simp [dψ, hL]

/-- On a $C^k$-hypersurface $\mathcal{M}$, $\mathrm{nrm}$ is normal at $x \in \mathcal{M}$ iff it
is orthogonal to $\gamma'(0)$ for every differentiable curve in $\mathcal{M}$ through $x$. -/
theorem isNormalToHypersurfaceAt_iff_curve_orthog {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM : IsCkHypersurface k M) {x : Fin m → ℝ} (hx : x ∈ M) (nrm : Fin m → ℝ) :
    IsNormalToHypersurfaceAt M x nrm ↔
      ∀ γ : ℝ → Fin m → ℝ, γ 0 = x → (∀ᶠ t in 𝓝 0, γ t ∈ M) →
        DifferentiableAt ℝ γ 0 → dotProduct nrm (deriv γ 0) = 0 := by
  refine ⟨fun hnrm γ hγ0 hγM hγd ↦ ?_, fun hcurve U φ z hU hxU hφ hgrad hz w hgw ↦ ?_⟩
  · rcases hM.2 x hx with ⟨U, hU, hxU, φ, hφ, hgrad, z, hz⟩
    have hφd := (hφ.of_le (Nat.one_le_cast.mpr hM.1)).differentiableOn one_ne_zero
    exact hnrm U φ z hU hxU hφd (hgrad x hxU) hz (deriv γ 0)
      (grad_dot_deriv_zero hU hxU hφd hz hγ0 hγM hγd)
  · rcases exists_curve_with_deriv hM hx with ⟨g₀, hg₀, hgen⟩
    have hcol := eq_smul_of_ker hg₀ fun u hu ↦ by
      rcases hgen u hu with ⟨γ, hγ0, hγM, hγd, hγ_eq⟩
      simpa [hγ_eq] using grad_dot_deriv_zero hU hxU hφ hz hγ0 hγM hγd
    have hc_ne : dotProduct (euclideanGrad φ x) g₀ / dotProduct g₀ g₀ ≠ 0 :=
      fun hc0 ↦ hgrad (by rw [hcol, hc0, zero_smul])
    rw [hcol, smul_dotProduct, smul_eq_mul, mul_eq_zero] at hgw
    rcases hgen w (hgw.resolve_left hc_ne) with ⟨γ, hγ0, hγM, hγd, hγ_eq⟩
    simpa [hγ_eq] using hcurve γ hγ0 hγM hγd

/-- Orientable $C^k$-hypersurface ($k \ge 1$): a $C^k$-hypersurface admitting a continuous normal
vector field $v$ with $\|v(x)\|_\infty = 1$ on $\mathcal{M}$. -/
def IsOrientableCkHypersurface {m : ℕ} (k : ℕ) (M : Set (Fin m → ℝ)) : Prop :=
  IsCkHypersurface k M ∧ ∃ v : (Fin m → ℝ) → (Fin m → ℝ),
    ContinuousOn v M ∧ ∀ x ∈ M, ‖v x‖ = 1 ∧ IsNormalToHypersurfaceAt M x (v x)

theorem isOrientableCkHypersurface_def {m : ℕ} (k : ℕ) (M : Set (Fin m → ℝ)) :
    IsOrientableCkHypersurface k M = (IsCkHypersurface k M ∧ ∃ v : (Fin m → ℝ) → (Fin m → ℝ),
      ContinuousOn v M ∧ ∀ x ∈ M, ‖v x‖ = 1 ∧ IsNormalToHypersurfaceAt M x (v x)) := by
  unfold IsOrientableCkHypersurface; rfl

@[simp, grind =]
theorem isOrientableCkHypersurface_iff {m k : ℕ} {M : Set (Fin m → ℝ)} :
    IsOrientableCkHypersurface k M ↔ IsCkHypersurface k M ∧ ∃ v : (Fin m → ℝ) → (Fin m → ℝ),
      ContinuousOn v M ∧ ∀ x ∈ M, ‖v x‖ = 1 ∧ IsNormalToHypersurfaceAt M x (v x) := by
  unfold IsOrientableCkHypersurface; rfl

theorem isNormalToHypersurfaceAt_euclideanGrad {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM : IsCkHypersurface k M) {x : Fin m → ℝ} (hx : x ∈ M) {U : Set (Fin m → ℝ)}
    {φ : (Fin m → ℝ) → ℝ} {z : ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hφ : DifferentiableOn ℝ φ U)
    (hz : {y ∈ U | φ y = z} = M ∩ U) : IsNormalToHypersurfaceAt M x (euclideanGrad φ x) :=
  (isNormalToHypersurfaceAt_iff_curve_orthog hM hx _).mpr fun _ hγ0 hγM hγd ↦
    grad_dot_deriv_zero hU hxU hφ hz hγ0 hγM hγd

end Hypersurface

/-! ### 2. Jordan–Brouwer Separation for Closed Connected Orientable $C^k$-Hypersurfaces -/

section JordanBrouwer

private noncomputable def toEuclid {m : ℕ} : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm

private noncomputable def euclidBall {m : ℕ} (x : Fin m → ℝ) (r : ℝ) : Set (Fin m → ℝ) :=
  toEuclid ⁻¹' Metric.ball (toEuclid x) r

private lemma mem_euclidBall {m : ℕ} {x y : Fin m → ℝ} {r : ℝ} :
    y ∈ euclidBall x r ↔ ‖toEuclid (y - x)‖ < r := by
  simp [euclidBall, Metric.mem_ball, dist_eq_norm, ← map_sub]

private lemma seg_mem_euclidBall {m : ℕ} {x w y : Fin m → ℝ} {r t : ℝ}
    (hw : w ∈ euclidBall x r) (hy : y ∈ euclidBall x r) (ht : t ∈ Icc (0 : ℝ) 1) :
    w + t • (y - w) ∈ euclidBall x r := by
  have hm := (convex_ball (toEuclid x) r) hw hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [show (1 - t) • toEuclid w + t • toEuclid y = toEuclid (w + t • (y - w)) by
    ext i; simp; ring] at hm

private lemma toEuclid_norm_sq {m : ℕ} (u : Fin m → ℝ) : ‖toEuclid u‖ ^ 2 = dotProduct u u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [toEuclid, dotProduct, sq]

private lemma norm_le_toEuclid {m : ℕ} (u : Fin m → ℝ) : ‖u‖ ≤ ‖toEuclid u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), toEuclid_norm_sq]
  exact Real.sqrt_le_sqrt (sq (u i) ▸ Finset.single_le_sum (f := fun j ↦ u j * u j)
    (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i))

private lemma exists_closest_on_closed {m : ℕ} {M : Set (Fin m → ℝ)}
    (hM_cl : IsClosed M) (hM_ne : M.Nonempty) (y : Fin m → ℝ) :
    ∃ w ∈ M, ∀ z ∈ M, ‖toEuclid (y - w)‖ ≤ ‖toEuclid (y - z)‖ := by
  rcases hM_ne with ⟨w₀, hw₀⟩; set R := ‖toEuclid (y - w₀)‖
  have hm₀ : w₀ ∈ M ∩ Metric.closedBall y R :=
    ⟨hw₀, by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact norm_le_toEuclid _⟩
  rcases ((isCompact_closedBall y R).inter_left hM_cl).exists_isMinOn ⟨w₀, hm₀⟩
    ((toEuclid.continuous.comp (continuous_const.sub continuous_id)).norm).continuousOn
    with ⟨w, hwS, hmin⟩
  refine ⟨w, hwS.1, fun z hzM ↦ ?_⟩
  by_cases hzB : z ∈ Metric.closedBall y R
  · exact hmin ⟨hzM, hzB⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hzB
    exact (hmin hm₀).trans (hzB.le.trans (norm_le_toEuclid _))

private lemma closest_normal_collinear {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM : IsCkHypersurface k M) {v : (Fin m → ℝ) → (Fin m → ℝ)}
    (hv : ∀ x ∈ M, ‖v x‖ = 1 ∧ IsNormalToHypersurfaceAt M x (v x)) {y w : Fin m → ℝ}
    (hyM : y ∉ M) (hwM : w ∈ M) (hmin : ∀ z ∈ M, ‖toEuclid (y - w)‖ ≤ ‖toEuclid (y - z)‖) :
    ∃ c : ℝ, c ≠ 0 ∧ y - w = c • v w ∧ ∀ s ∈ Ioc (0 : ℝ) 1, w + s • (y - w) ∉ M := by
  have hvw_ne : v w ≠ 0 := fun h0 ↦ by have h1 := (hv w hwM).1; simp [h0] at h1
  have hyw_n : IsNormalToHypersurfaceAt M w (y - w) := by
    rw [isNormalToHypersurfaceAt_iff_curve_orthog hM hwM]; intro γ hγ0 hγM hγd
    have hm : IsLocalMin (fun t ↦ ∑ i, (y i - γ t i) * (y i - γ t i)) 0 := by
      filter_upwards [hγM] with t htM
      simpa only [Function.comp_apply, hγ0, toEuclid_norm_sq, dotProduct, Pi.sub_apply]
        using pow_le_pow_left₀ (norm_nonneg _) (hmin (γ t) htM) 2
    have hd : HasDerivAt (fun t ↦ ∑ i, (y i - γ t i) * (y i - γ t i))
        (-2 * dotProduct (y - w) (deriv γ 0)) 0 := by
      refine (HasDerivAt.fun_sum fun i _ ↦
        ((hasDerivAt_const 0 (y i)).sub ((hasDerivAt_pi.mp hγd.hasDerivAt) i)).mul
          ((hasDerivAt_const 0 (y i)).sub ((hasDerivAt_pi.mp hγd.hasDerivAt) i))).congr_deriv ?_
      simp only [hγ0, dotProduct, Pi.sub_apply, Finset.mul_sum, neg_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hm.hasDerivAt_eq_zero hd]
  rcases hM.2 w hwM with ⟨U, hU, hwU, φ, hφ, hgrad, z, hz⟩
  have hφd := (hφ.of_le (Nat.one_le_cast.mpr hM.1)).differentiableOn one_ne_zero
  have hvw_c := eq_smul_euclideanGrad_of_isNormalToHypersurfaceAt hU hwU hφd (hgrad w hwU) hz
    (hv w hwM).2
  have hyw_c := eq_smul_euclideanGrad_of_isNormalToHypersurfaceAt hU hwU hφd (hgrad w hwU) hz hyw_n
  set g := euclideanGrad φ w; set cv := v w ⬝ᵥ g / (g ⬝ᵥ g); set cy := (y - w) ⬝ᵥ g / (g ⬝ᵥ g)
  have hcv : cv ≠ 0 := fun h0 ↦ hvw_ne (by rw [hvw_c, h0, zero_smul])
  refine ⟨cy / cv, fun h0 ↦ ?_, by rw [hvw_c, smul_smul, div_mul_cancel₀ _ hcv, ← hyw_c],
    fun s hs hmem ↦ ?_⟩
  · rw [(div_eq_zero_iff.mp h0).resolve_right hcv, zero_smul] at hyw_c
    exact hyM (sub_eq_zero.mp hyw_c ▸ hwM)
  · have hpos : 0 < ‖toEuclid (y - w)‖ := norm_pos_iff.mpr
      (toEuclid.map_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hyM (h ▸ hwM)))
    have hle := hmin (w + s • (y - w)) hmem
    rw [show y - (w + s • (y - w)) = (1 - s) • (y - w) by ext i; simp; ring,
      map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at hle; nlinarith [hs.1]

private lemma exists_local_collar {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM : IsCkHypersurface k M) {v : (Fin m → ℝ) → (Fin m → ℝ)} (hv_cont : ContinuousOn v M)
    (hv : ∀ x ∈ M, ‖v x‖ = 1 ∧ IsNormalToHypersurfaceAt M x (v x)) {x : Fin m → ℝ} (hx : x ∈ M) :
    ∃ (r : ℝ) (φ : (Fin m → ℝ) → ℝ), 0 < r ∧ ContDiffOn ℝ 1 φ (euclidBall x (2 * r)) ∧
      (∀ y ∈ euclidBall x (2 * r), φ y = 0 ↔ y ∈ M) ∧
      (∀ z ∈ euclidBall x (2 * r), ∀ w ∈ euclidBall x (2 * r) ∩ M,
        0 < dotProduct (euclideanGrad φ z) (v w)) := by
  rcases hM.2 x hx with ⟨U, hU, hxU, φ₀, hφ₀, hgrad₀, z₀, hz₀⟩
  have hφ₀1 := hφ₀.of_le (Nat.one_le_cast.mpr hM.1); have hφ₀d := hφ₀1.differentiableOn one_ne_zero
  have hvx_ne : v x ≠ 0 := fun h0 ↦ by have h1 := (hv x hx).1; simp [h0] at h1
  have hvx_c := eq_smul_euclideanGrad_of_isNormalToHypersurfaceAt hU hxU hφ₀d (hgrad₀ x hxU) hz₀
    (hv x hx).2
  have hdot_ne : euclideanGrad φ₀ x ⬝ᵥ v x ≠ 0 := by
    rw [dotProduct_comm]; exact fun h0 ↦ hvx_ne (by rw [hvx_c, h0, zero_div, zero_smul])
  obtain ⟨sgn, hsgn_ne, hdot_pos₀⟩ :
      ∃ sgn : ℝ, sgn ≠ 0 ∧ 0 < sgn * (euclideanGrad φ₀ x ⬝ᵥ v x) :=
    (lt_or_gt_of_ne hdot_ne).elim (fun _ ↦ ⟨-1, by norm_num, by linarith⟩)
      (fun _ ↦ ⟨1, one_ne_zero, by linarith⟩)
  let φ : (Fin m → ℝ) → ℝ := fun y ↦ sgn * (φ₀ y - z₀)
  have hφ1 : ContDiffOn ℝ 1 φ U := contDiffOn_const.mul (hφ₀1.sub contDiffOn_const)
  have hgrad_x : euclideanGrad φ x = sgn • euclideanGrad φ₀ x := by
    have hf : HasFDerivAt φ (sgn • fderiv ℝ φ₀ x) x := by
      simpa [φ] using
        ((hφ₀d.differentiableAt (hU.mem_nhds hxU)).hasFDerivAt.sub_const z₀).const_mul sgn
    ext j; simp [euclideanGrad, hf.fderiv]
  have hgrad_at : ContinuousAt (euclideanGrad φ) x := (continuousOn_pi.mpr fun j ↦
    (hφ1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).continuousAt
    (hU.mem_nhds hxU)
  have hdot_cont : Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ dotProduct p.1 p.2 := by
    change Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∑ i : Fin m, p.1 i * p.2 i; fun_prop
  have hc₀ : 0 < euclideanGrad φ x ⬝ᵥ v x := by
    rw [hgrad_x, smul_dotProduct, smul_eq_mul]; exact hdot_pos₀
  rcases Filter.mem_prod_iff.mp (((hdot_cont.tendsto _).comp ((hgrad_at.tendsto.comp
    tendsto_fst).prodMk_nhds ((hv_cont x hx).tendsto.comp tendsto_snd)))
    (isOpen_Ioi.mem_nhds hc₀)) with ⟨A, hA, B, hB, hAB⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hA (hU.mem_nhds hxU)) with ⟨δ₁, hδ₁, hsub₁⟩
  rcases Metric.mem_nhdsWithin_iff.mp hB with ⟨δ₂, hδ₂, hsub₂⟩; set r := min δ₁ δ₂ / 3
  have hball : ∀ y ∈ euclidBall x (2 * r), y ∈ Metric.ball x (min δ₁ δ₂) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_toEuclid _).trans_lt ((mem_euclidBall.mp hy).trans (by
      dsimp [r]; linarith [lt_min hδ₁ hδ₂]))
  have hBU : euclidBall x (2 * r) ⊆ U := fun y hy ↦
    (hsub₁ (Metric.ball_subset_ball (min_le_left _ _) (hball y hy))).2
  refine ⟨r, φ, by positivity, hφ1.mono hBU, fun y hy ↦ ?_, fun z hz w ⟨hwB, hwM⟩ ↦ ?_⟩
  · rw [show φ y = sgn * (φ₀ y - z₀) from rfl, mul_eq_zero, or_iff_right hsgn_ne, sub_eq_zero]
    exact ⟨fun h0 ↦ (hz₀.subset ⟨hBU hy, h0⟩).1, fun hyM ↦ (hz₀.symm.subset ⟨hyM, hBU hy⟩).2⟩
  · exact hAB (show (z, w) ∈ A ×ˢ B from
      ⟨(hsub₁ (Metric.ball_subset_ball (min_le_left _ _) (hball z hz))).1,
       hsub₂ ⟨Metric.ball_subset_ball (min_le_right _ _) (hball w hwB), hwM⟩⟩)

private lemma collar_sign_eq_coeff {m : ℕ} {M : Set (Fin m → ℝ)}
    {v : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ} {r : ℝ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (euclidBall x (2 * r)))
    (hφ_zero : ∀ y ∈ euclidBall x (2 * r), φ y = 0 ↔ y ∈ M)
    (hφ_pos : ∀ z ∈ euclidBall x (2 * r), ∀ w ∈ euclidBall x (2 * r) ∩ M,
      0 < dotProduct (euclideanGrad φ z) (v w))
    {y w : Fin m → ℝ} {c : ℝ} (hw_in : w ∈ euclidBall x (2 * r) ∩ M)
    (hy_in : y ∈ euclidBall x (2 * r)) (hyw : y - w = c • v w) :
    (0 < φ y ↔ 0 < c) ∧ (φ y < 0 ↔ c < 0) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w + t • (y - w) ∈ euclidBall x (2 * r) :=
    fun t ht ↦ seg_mem_euclidBall hw_in.1 hy_in ht
  have hφd := hφ.differentiableOn one_ne_zero; let g : ℝ → ℝ := fun t ↦ φ (w + t • (y - w))
  have hg_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (c * dotProduct (euclideanGrad φ (w + t • (y - w))) (v w)) t := fun t ht ↦ by
    have hpt := hφd.differentiableAt ((Metric.isOpen_ball.preimage toEuclid.continuous).mem_nhds
      (hseg t ht))
    exact (hpt.hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const (y - w)).const_add w))).congr_deriv
      (by rw [← dotProduct_euclideanGrad hpt, hyw, dotProduct_smul, smul_eq_mul])
  rcases exists_hasDerivAt_eq_slope g _ zero_lt_one
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_d t ⟨ht.1.le, ht.2.le⟩) with ⟨ξ, hξ, hslope⟩
  have hd_pos := hφ_pos _ (hseg ξ ⟨hξ.1.le, hξ.2.le⟩) w hw_in
  rw [show g 1 = φ y by simp [g], show g 0 = 0 by simp [g, (hφ_zero w hw_in.1).mpr hw_in.2],
    sub_zero, sub_zero, div_one] at hslope
  exact ⟨⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩, ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩⟩

private def xorSum : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => bne (f n) (xorSum n f)

private lemma xorSum_congr_step {n : ℕ} {f g h : ℕ → Bool}
    (hstep : ∀ i < n, bne (f i) (g i) = bne (h i) (h (i + 1))) :
    bne (xorSum n f) (xorSum n g) = bne (h 0) (h n) := by
  induction n with
  | zero => simp [xorSum]
  | succ k ih =>
    simp only [xorSum]; have hk := hstep k (Nat.lt_succ_self k)
    have hp := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    generalize f k = fk, g k = gk, xorSum k f = A, xorSum k g = B,
      h 0 = h0, h k = hk0, h (k + 1) = hk1 at hk hp ⊢
    cases fk <;> cases gk <;> cases A <;> cases B <;> cases h0 <;>
      cases hk0 <;> cases hk1 <;> simp_all

private lemma xorSum_telescope {n : ℕ} {f b : ℕ → Bool}
    (hf : ∀ i < n, f i = bne (b i) (b (i + 1))) : xorSum n f = bne (b 0) (b n) := by
  have h0 : ∀ m, xorSum m (fun _ ↦ false) = false := fun m ↦ by
    induction m with | zero => rfl | succ k ih => simp [xorSum, ih]
  simpa [h0 n] using xorSum_congr_step (n := n) (f := f) (g := fun _ ↦ false) (h := b)
    (fun i hi ↦ by simpa using hf i hi)

private lemma not_joinedIn_compl_of_collar {m : ℕ} {M W Wplus Wminus : Set (Fin m → ℝ)}
    (hM_cl : IsClosed M) (hW_o : IsOpen W) (hMW : M ⊆ W) (hWp_o : IsOpen Wplus)
    (hWm_o : IsOpen Wminus) (hdisj : Disjoint Wplus Wminus) (hW_split : W \ M = Wplus ∪ Wminus)
    {pPlus pMinus : Fin m → ℝ} (hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • pPlus + s • pMinus ∈ W)
    (hpP : pPlus ∈ Wplus) (hpM : pMinus ∈ Wminus) : ¬ JoinedIn Mᶜ pPlus pMinus := by
  classical
  intro ⟨γ₁, hγ₁_mem⟩; let cl : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  let H : ℝ × ℝ → Fin m → ℝ := fun q ↦
    (1 - (cl q.1 : ℝ)) • ((1 - (cl q.2 : ℝ)) • pPlus + (cl q.2 : ℝ) • pMinus) +
      (cl q.1 : ℝ) • γ₁ (cl q.2)
  have hcl : Continuous fun r : ℝ ↦ (cl r : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have hH : Continuous H := ((continuous_const.sub (hcl.comp continuous_fst)).smul
    (((continuous_const.sub (hcl.comp continuous_snd)).smul continuous_const).add
      ((hcl.comp continuous_snd).smul continuous_const))).add
    ((hcl.comp continuous_fst).smul (γ₁.continuous.comp (continuous_projIcc.comp continuous_snd)))
  rcases lebesgue_number_lemma_of_metric ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      isCompact_Icc) (c := fun b : Bool ↦ if b then H ⁻¹' W else H ⁻¹' Mᶜ)
    (fun b ↦ by cases b <;> [exact hM_cl.isOpen_compl.preimage hH; exact hW_o.preimage hH])
    (fun q _ ↦ mem_iUnion.mpr (if h : H q ∈ W then ⟨true, h⟩ else ⟨false, fun hm ↦ h (hMW hm)⟩))
    with ⟨δ, hδ, hleb⟩
  rcases exists_nat_one_div_lt hδ with ⟨n, hn⟩
  set N := n + 1; have hN : (0 : ℝ) < N := by positivity
  let cell (i j : ℕ) :=
    Icc (((i : ℝ) - 1) / N) ((i : ℝ) / N) ×ˢ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)
  have hQ_cov : ∀ i : ℕ, 1 ≤ i → i ≤ N → ∀ j < N,
      H '' cell i j ⊆ W ∨ H '' cell i j ⊆ Mᶜ := fun i hi1 hiN j hj ↦ by
    rcases hleb (((i : ℝ) - 1) / N, (j : ℝ) / N) ⟨⟨div_nonneg (by linarith [
        (Nat.one_le_cast.mpr hi1 : (1 : ℝ) ≤ i)]) hN.le,
        (div_le_one hN).mpr (by linarith [(Nat.cast_le.mpr hiN : (i : ℝ) ≤ N)])⟩,
      ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast hj.le)⟩⟩ with ⟨b, hb⟩
    have hsub : cell i j ⊆ Metric.ball (((i : ℝ) - 1) / N, (j : ℝ) / N) δ :=
      fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        have he1 : (i : ℝ) / N - ((i : ℝ) - 1) / N = 1 / ((n : ℝ) + 1) := by simp [N]; ring
        have he2 : (((j + 1 : ℕ) : ℝ) / N) - ((j : ℝ) / N) = 1 / ((n : ℝ) + 1) := by simp [N]; ring
        exact ⟨(abs_of_nonneg (sub_nonneg.mpr ht.1)).trans_lt (by linarith [ht.2, hn]),
          (abs_of_nonneg (sub_nonneg.mpr hs.1)).trans_lt (by linarith [hs.2, hn])⟩
    cases b <;> [exact Or.inr (image_subset_iff.mpr (hsub.trans hb));
      exact Or.inl (image_subset_iff.mpr (hsub.trans hb))]
  let lbl (i j : ℕ) : Bool :=
    if i = 0 then true else if i ≤ N then decide (H '' cell i j ⊆ W) else false
  let negSide (y : Fin m → ℝ) : Bool := decide (y ∈ Wminus)
  have hcell_W : ∀ i ≤ N + 1, ∀ j < N, lbl i j = true → H '' cell i j ⊆ W := fun i _ j _ hl ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rintro _ ⟨⟨t, s⟩, ⟨ht, _⟩, rfl⟩
      simpa [H, show cl t = 0 from projIcc_of_le_left zero_le_one (by simpa using ht.2)]
        using hseg_in (cl s : ℝ) (cl s).2
    · have hiN : i ≤ N := by by_contra h; simp [lbl, hi0, h] at hl
      simpa [lbl, hi0, hiN] using hl
  have hcell_Mc : ∀ i ≤ N + 1, ∀ j < N, lbl i j = false → H '' cell i j ⊆ Mᶜ := fun i _ j hj hl ↦ by
    have hi0 : i ≠ 0 := by rintro rfl; simp [lbl] at hl
    by_cases hiN : i ≤ N
    · simp only [lbl, hi0, ↓reduceIte, hiN, decide_eq_false_iff_not] at hl
      exact (hQ_cov i (Nat.pos_of_ne_zero hi0) hiN j hj).resolve_left hl
    · have hi_eq : i = N + 1 := by omega
      subst hi_eq; rintro _ ⟨⟨t, s⟩, ⟨ht, _⟩, rfl⟩
      have ht1 : cl t = 1 := projIcc_of_right_le zero_le_one
        (by push_cast at ht; rw [add_sub_cancel_right, div_self hN.ne'] at ht; exact ht.1)
      simpa [H, ht1] using hγ₁_mem (cl s)
  have hedge_eq : ∀ {i₁ j₁ i₂ j₂ : ℕ} {E : Set (ℝ × ℝ)} {p q : ℝ × ℝ},
      i₁ ≤ N + 1 → j₁ < N → i₂ ≤ N + 1 → j₂ < N → E ⊆ cell i₁ j₁ → E ⊆ cell i₂ j₂ →
      IsConnected E → p ∈ E → q ∈ E →
      (bne (lbl i₁ j₁) (lbl i₂ j₂) && negSide (H p)) =
        (bne (lbl i₁ j₁) (lbl i₂ j₂) && negSide (H q)) := by
    intro i₁ j₁ i₂ j₂ E p q hi₁ hj₁ hi₂ hj₂ hE₁ hE₂ hEc hp hq
    cases hne : bne (lbl i₁ j₁) (lbl i₂ j₂); · rfl
    simp only [Bool.true_and]
    have hWM : H '' E ⊆ W \ M := by
      cases hl₁ : lbl i₁ j₁ <;> cases hl₂ : lbl i₂ j₂ <;> simp only [hl₁, hl₂] at hne
      · exact (Bool.false_ne_true hne).elim
      · exact fun y hy ↦ ⟨hcell_W _ hi₂ _ hj₂ hl₂ (image_mono hE₂ hy),
          hcell_Mc _ hi₁ _ hj₁ hl₁ (image_mono hE₁ hy)⟩
      · exact fun y hy ↦ ⟨hcell_W _ hi₁ _ hj₁ hl₁ (image_mono hE₁ hy),
          hcell_Mc _ hi₂ _ hj₂ hl₂ (image_mono hE₂ hy)⟩
      · exact (Bool.false_ne_true hne).elim
    rcases isPreconnected_iff_subset_of_disjoint.mp (hEc.image H hH.continuousOn).isPreconnected
      Wplus Wminus hWp_o hWm_o (fun _ hu ↦ hW_split ▸ hWM hu)
      (Set.eq_empty_of_subset_empty fun _ ⟨_, h1, h2⟩ ↦ Set.disjoint_left.mp hdisj h1 h2)
      with h1 | h2
    · simp [negSide, Set.disjoint_left.mp hdisj (h1 ⟨p, hp, rfl⟩),
        Set.disjoint_left.mp hdisj (h1 ⟨q, hq, rfl⟩)]
    · simp [negSide, h2 ⟨p, hp, rfl⟩, h2 ⟨q, hq, rfl⟩]
  have hsl : ∀ a b : ℝ, a ≤ b → a / N ≤ b / N := fun _ _ hab ↦ div_le_div_of_nonneg_right hab hN.le
  let vEdge (i j : ℕ) := bne (lbl i j) (lbl (i + 1) j) && negSide (H ((i : ℝ) / N, (j : ℝ) / N))
  let hEdge (i j : ℕ) :=
    bne (lbl i j) (lbl i (j + 1)) && negSide (H ((i : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N))
  have hvEdge_r : ∀ i ≤ N, ∀ j < N, vEdge i j =
      (bne (lbl i j) (lbl (i + 1) j) &&
        negSide (H ((i : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N))) := fun i _ j hj ↦ by
    have hle : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := hsl _ _ (by push_cast; linarith)
    exact hedge_eq (by omega) hj (by omega) hj
      (E := ({(i : ℝ) / N} : Set ℝ) ×ˢ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N))
      (fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by rw [mem_singleton_iff] at ht; subst ht
                                exact ⟨⟨hsl _ _ (by linarith), le_rfl⟩, hs⟩)
      (fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by rw [mem_singleton_iff] at ht; subst ht
                                exact ⟨⟨by push_cast; rw [add_sub_cancel_right],
                                  hsl _ _ (by push_cast; linarith)⟩, hs⟩)
      (isConnected_singleton.prod (isConnected_Icc hle))
      ⟨mem_singleton _, le_rfl, hle⟩ ⟨mem_singleton _, hle, le_rfl⟩
  have hhEdge_d : ∀ i ≤ N, ∀ j : ℕ, j + 1 < N → hEdge (i + 1) j =
      (bne (lbl (i + 1) j) (lbl (i + 1) (j + 1)) &&
        negSide (H ((i : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N))) := fun i _ j hj ↦ by
    have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := hsl _ _ (by push_cast; linarith)
    exact (hedge_eq (by omega) (by omega) (by omega) hj
      (E := Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ×ˢ ({((j + 1 : ℕ) : ℝ) / N} : Set ℝ))
      (fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by rw [mem_singleton_iff] at hs; subst hs
                                exact ⟨⟨by push_cast; rw [add_sub_cancel_right]; exact ht.1, ht.2⟩,
                                  ⟨hsl _ _ (by push_cast; linarith), le_rfl⟩⟩)
      (fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by rw [mem_singleton_iff] at hs; subst hs
                                exact ⟨⟨by push_cast; rw [add_sub_cancel_right]; exact ht.1, ht.2⟩,
                                  ⟨le_rfl, hsl _ _ (by push_cast; linarith)⟩⟩)
      ((isConnected_Icc hle).prod isConnected_singleton)
      ⟨⟨le_rfl, hle⟩, mem_singleton _⟩ ⟨⟨hle, le_rfl⟩, mem_singleton _⟩).symm
  let colP (j : ℕ) := xorSum (N + 1) (fun i ↦ vEdge i j)
  have hcol_c : ∀ k < N, colP 0 = colP k := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      refine (ih (by omega)).trans ?_
      have hxor := xorSum_congr_step (n := N + 1) (f := fun i ↦ vEdge i m)
        (g := fun i ↦ vEdge i (m + 1)) (h := fun i ↦ hEdge i m) fun i hi ↦ by
          rw [hvEdge_r i (by omega) m (by omega), hhEdge_d i (by omega) m hk]; dsimp [vEdge, hEdge]
          generalize lbl i m = b00, lbl i (m + 1) = b01, lbl (i + 1) m = b10,
            lbl (i + 1) (m + 1) = b11, negSide (H ((i : ℝ) / N, ((m + 1 : ℕ) : ℝ) / N)) = s
          cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> cases s <;> rfl
      have hh0 : hEdge 0 m = false := by simp [hEdge, lbl]
      have hhN : hEdge (N + 1) m = false := by simp [hEdge, lbl]
      rw [hh0, hhN] at hxor; simpa [colP] using hxor
  have hcol0 : colP 0 = false := by
    simpa [colP] using xorSum_telescope (n := N + 1) (f := fun i ↦ vEdge i 0) (b := fun _ ↦ false)
      fun i _ ↦ by
        have hH0 : H ((i : ℝ) / N, ((0 : ℕ) : ℝ) / N) = pPlus := by
          dsimp [H]; rw [Nat.cast_zero, zero_div, show cl 0 = 0 from projIcc_left zero_le_one,
            γ₁.source]; ext; simp; ring
        dsimp [vEdge]; rw [hH0]; simp [negSide, Set.disjoint_left.mp hdisj hpP]
  have hcol_last : colP (N - 1) = true := by
    have htel := xorSum_telescope (n := N + 1) (f := fun i ↦ vEdge i (N - 1))
      (b := fun i ↦ lbl i (N - 1)) fun i hi ↦ by
        rw [hvEdge_r i (by omega) (N - 1) (by omega)]
        have hH1 : H ((i : ℝ) / N, ((N - 1 + 1 : ℕ) : ℝ) / N) = pMinus := by
          rw [show N - 1 + 1 = N by omega]; dsimp [H]
          rw [div_self hN.ne', show cl 1 = 1 from projIcc_right zero_le_one, γ₁.target]
          ext; simp; ring
        rw [hH1, show negSide pMinus = true from decide_eq_true hpM, Bool.and_true]
    dsimp [colP]; rw [htel]; simp [lbl]
  exact Bool.false_ne_true (hcol0.symm.trans ((hcol_c (N - 1) (by omega)).trans hcol_last))

/-- Jordan–Brouwer separation for closed, connected, orientable $C^k$-hypersurfaces ($k \ge 1$) in
$\mathbb{R}^m$: $\mathbb{R}^m \setminus \mathcal{M}$ decomposes into two disjoint nonempty open
connected components $\mathcal{M}_1, \mathcal{M}_2$, each with boundary $\mathcal{M}$. -/
theorem jordan_brouwer_orientable_hypersurface {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM_conn : IsConnected M) (hM_closed : IsClosed M)
    (hM_orient : IsOrientableCkHypersurface k M) :
    ∃ M₁ M₂ : Set (Fin m → ℝ),
      IsOpen M₁ ∧ IsOpen M₂ ∧ IsConnected M₁ ∧ IsConnected M₂ ∧
        Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = Mᶜ ∧ frontier M₁ = M ∧ frontier M₂ = M := by
  classical
  rcases hM_orient with ⟨hM_surf, v, hv_cont, hv⟩; rcases hM_conn.nonempty with ⟨x₀, hx₀⟩
  have hcol_all : ∀ x : Fin m → ℝ, ∃ (r : ℝ) (φ : (Fin m → ℝ) → ℝ),
      x ∈ M → 0 < r ∧ ContDiffOn ℝ 1 φ (euclidBall x (2 * r)) ∧
        (∀ y ∈ euclidBall x (2 * r), φ y = 0 ↔ y ∈ M) ∧
        (∀ z ∈ euclidBall x (2 * r), ∀ w ∈ euclidBall x (2 * r) ∩ M,
          0 < dotProduct (euclideanGrad φ z) (v w)) := fun x ↦
    if hx : x ∈ M then
      let ⟨r, φ, hr, h1, h2, h3⟩ := exists_local_collar hM_surf hv_cont hv hx
      ⟨r, φ, fun _ ↦ ⟨hr, h1, h2, h3⟩⟩
    else ⟨1, fun _ ↦ 0, fun hx' ↦ (hx hx').elim⟩
  choose rad φLoc hcollar using hcol_all
  let W := ⋃ x ∈ M, euclidBall x (rad x)
  let Wplus := ⋃ x ∈ M, {y ∈ euclidBall x (rad x) | 0 < φLoc x y}
  let Wminus := ⋃ x ∈ M, {y ∈ euclidBall x (rad x) | φLoc x y < 0}
  have hB2 : ∀ x ∈ M, euclidBall x (rad x) ⊆ euclidBall x (2 * rad x) := fun x hx _ hy ↦
    mem_euclidBall.mpr ((mem_euclidBall.mp hy).trans (by linarith [(hcollar x hx).1]))
  have hW_o : IsOpen W := isOpen_biUnion fun x _ ↦ Metric.isOpen_ball.preimage toEuclid.continuous
  have hWp_o : IsOpen Wplus := isOpen_biUnion fun x hx ↦
    ((hcollar x hx).2.1.mono (hB2 x hx)).continuousOn.isOpen_inter_preimage
      (Metric.isOpen_ball.preimage toEuclid.continuous) isOpen_Ioi
  have hWm_o : IsOpen Wminus := isOpen_biUnion fun x hx ↦
    ((hcollar x hx).2.1.mono (hB2 x hx)).continuousOn.isOpen_inter_preimage
      (Metric.isOpen_ball.preimage toEuclid.continuous) isOpen_Iio
  have hMW : M ⊆ W := fun x hx ↦ mem_biUnion hx (mem_euclidBall.mpr (by simp [(hcollar x hx).1]))
  have hW_split : W \ M = Wplus ∪ Wminus := by
    ext y; simp only [W, Wplus, Wminus, Set.mem_sdiff, mem_iUnion, Set.mem_ofPred_eq, mem_union]
    exact ⟨fun ⟨⟨x, hx, hyB⟩, hyM⟩ ↦
      (lt_or_gt_of_ne (mt ((hcollar x hx).2.2.1 y (hB2 x hx hyB)).mp hyM)).elim
        (fun h ↦ Or.inr ⟨x, hx, hyB, h⟩) (fun h ↦ Or.inl ⟨x, hx, hyB, h⟩),
      fun h ↦ h.elim (fun ⟨x, hx, hyB, hp⟩ ↦ ⟨⟨x, hx, hyB⟩,
          fun hyM ↦ hp.ne' (((hcollar x hx).2.2.1 y (hB2 x hx hyB)).mpr hyM)⟩)
        (fun ⟨x, hx, hyB, hm⟩ ↦ ⟨⟨x, hx, hyB⟩,
          fun hyM ↦ hm.ne (((hcollar x hx).2.2.1 y (hB2 x hx hyB)).mpr hyM)⟩)⟩
  have hWp_Mc : Wplus ⊆ Mᶜ := fun _ hy ↦ (hW_split.symm.subset (Or.inl hy)).2
  have hWm_Mc : Wminus ⊆ Mᶜ := fun _ hy ↦ (hW_split.symm.subset (Or.inr hy)).2
  have hdisj_W : Disjoint Wplus Wminus := Set.disjoint_left.mpr fun y hyp hym ↦ by
    rcases mem_iUnion₂.mp hyp with ⟨x₁, hx₁, hyB₁, hp₁⟩
    rcases mem_iUnion₂.mp hym with ⟨x₂, hx₂, hyB₂, hn₂⟩
    rcases exists_closest_on_closed hM_closed ⟨x₀, hx₀⟩ y with ⟨w, hwM, hmin⟩
    rcases closest_normal_collinear hM_surf hv (hWp_Mc hyp) hwM hmin with ⟨c, _, hyw, _⟩
    have hwB : ∀ x ∈ M, y ∈ euclidBall x (rad x) → w ∈ euclidBall x (2 * rad x) ∩ M := by
      intro x hx hyB; refine ⟨mem_euclidBall.mpr ?_, hwM⟩
      rw [show toEuclid (w - x) = toEuclid (y - x) - toEuclid (y - w) by
        rw [← map_sub]; congr 1; abel]
      linarith [norm_sub_le (toEuclid (y - x)) (toEuclid (y - w)), mem_euclidBall.mp hyB, hmin x hx]
    linarith [((collar_sign_eq_coeff (hcollar x₁ hx₁).2.1 (hcollar x₁ hx₁).2.2.1
        (hcollar x₁ hx₁).2.2.2 (hwB x₁ hx₁ hyB₁) (hB2 x₁ hx₁ hyB₁) hyw).1).mp hp₁,
      ((collar_sign_eq_coeff (hcollar x₂ hx₂).2.1 (hcollar x₂ hx₂).2.2.1
        (hcollar x₂ hx₂).2.2.2 (hwB x₂ hx₂ hyB₂) (hB2 x₂ hx₂ hyB₂) hyw).2).mp hn₂]
  have hv_pos : ∀ x ∈ M, 0 < ‖toEuclid (v x)‖ := fun x hx ↦ norm_pos_iff.mpr
    (toEuclid.map_ne_zero_iff.mpr fun h0 ↦ by have h1 := (hv x hx).1; simp [h0] at h1)
  have hray_W : ∀ x ∈ M, ∀ c : ℝ, |c| * ‖toEuclid (v x)‖ < rad x →
      (0 < c → x + c • v x ∈ Wplus) ∧ (c < 0 → x + c • v x ∈ Wminus) := fun x hx c hc_lt ↦ by
    have hxB : x ∈ euclidBall x (2 * rad x) ∩ M :=
      ⟨mem_euclidBall.mpr (by simp; linarith [(hcollar x hx).1]), hx⟩
    have hcB : x + c • v x ∈ euclidBall x (rad x) := by
      rw [mem_euclidBall]; simpa [map_smul, norm_smul] using hc_lt
    have hs := collar_sign_eq_coeff (hcollar x hx).2.1 (hcollar x hx).2.2.1
      (hcollar x hx).2.2.2 hxB (hB2 x hx hcB) (c := c) (by abel)
    exact ⟨fun hc ↦ mem_biUnion hx ⟨hcB, hs.1.mpr hc⟩, fun hc ↦ mem_biUnion hx ⟨hcB, hs.2.mpr hc⟩⟩
  let stepLen (x : Fin m → ℝ) := rad x / (2 * ‖toEuclid (v x)‖)
  have hstep : ∀ x ∈ M, 0 < stepLen x ∧ stepLen x * ‖toEuclid (v x)‖ < rad x := fun x hx ↦ by
    have hr := (hcollar x hx).1; have hvn := hv_pos x hx
    exact ⟨by positivity, by
      rw [show stepLen x * ‖toEuclid (v x)‖ = rad x / 2 by
        dsimp [stepLen]; rw [← div_div, div_mul_cancel₀ _ hvn.ne']]; linarith⟩
  set pPlus := x₀ + stepLen x₀ • v x₀; set pMinus := x₀ - stepLen x₀ • v x₀
  have hpP : pPlus ∈ Wplus := (hray_W x₀ hx₀ (stepLen x₀)
    (by rw [abs_of_pos (hstep x₀ hx₀).1]; exact (hstep x₀ hx₀).2)).1 (hstep x₀ hx₀).1
  have hpM : pMinus ∈ Wminus := by
    simpa [pMinus, sub_eq_add_neg] using (hray_W x₀ hx₀ (-stepLen x₀)
      (by rw [abs_neg, abs_of_pos (hstep x₀ hx₀).1]; exact (hstep x₀ hx₀).2)).2
      (neg_lt_zero.mpr (hstep x₀ hx₀).1)
  set M₁ := connectedComponentIn Mᶜ pPlus; set M₂ := connectedComponentIn Mᶜ pMinus
  have hM₁_o : IsOpen M₁ := hM_closed.isOpen_compl.connectedComponentIn
  have hM₂_o : IsOpen M₂ := hM_closed.isOpen_compl.connectedComponentIn
  have hM₁_c : IsConnected M₁ := isConnected_connectedComponentIn_iff.mpr (hWp_Mc hpP)
  have hM₂_c : IsConnected M₂ := isConnected_connectedComponentIn_iff.mpr (hWm_Mc hpM)
  have hM₁₂_d : Disjoint M₁ M₂ := Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
    have heq : M₁ = M₂ := (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm
    have hjoin := ((hM₁_o.isConnected_iff_isPathConnected.mp hM₁_c).joinedIn pPlus
      (mem_connectedComponentIn (hWp_Mc hpP)) pMinus
      (heq ▸ mem_connectedComponentIn (hWm_Mc hpM))).mono (connectedComponentIn_subset _ _)
    have hBp : pPlus ∈ euclidBall x₀ (rad x₀) := by
      rw [mem_euclidBall]; simpa [pPlus, map_smul, norm_smul, abs_of_pos (hstep x₀ hx₀).1]
        using (hstep x₀ hx₀).2
    have hBm : pMinus ∈ euclidBall x₀ (rad x₀) := by
      rw [mem_euclidBall]; simpa [pMinus, map_smul, norm_smul, abs_of_pos (hstep x₀ hx₀).1]
        using (hstep x₀ hx₀).2
    exact not_joinedIn_compl_of_collar hM_closed hW_o hMW hWp_o hWm_o hdisj_W
      hW_split (fun s hs ↦ mem_biUnion hx₀ ((convex_ball (toEuclid x₀) (rad x₀)).linear_preimage
        toEuclid.toLinearMap hBp hBm (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)))
      hpP hpM hjoin
  have hray_global : ∀ sgn : ℝ, |sgn| = 1 → ∀ x ∈ M, ∀ t : ℝ, 0 < t →
      t * ‖toEuclid (v x)‖ < rad x →
      x + (sgn * t) • v x ∈ connectedComponentIn Mᶜ (x₀ + (sgn * stepLen x₀) • v x₀) := by
    intro sgn hsgn
    have hseg_eq : ∀ w ∈ M, ∀ b : ℝ, 0 < b → (∀ s ∈ Ioc (0 : ℝ) b, w + (sgn * s) • v w ∈ Mᶜ) →
        ∀ a ∈ Ioc (0 : ℝ) b, connectedComponentIn Mᶜ (w + (sgn * a) • v w) =
          connectedComponentIn Mᶜ (w + (sgn * b) • v w) := fun w _ b _ hsub a ha ↦
      connectedComponentIn_eq (((isPreconnected_Icc).image (fun s : ℝ ↦ w + (sgn * s) • v w)
        (continuous_const.add ((continuous_const.mul continuous_id).smul
          continuous_const)).continuousOn).subset_connectedComponentIn ⟨a, ⟨le_rfl, ha.2⟩, rfl⟩
          (by rintro _ ⟨s, hs, rfl⟩; exact hsub s ⟨ha.1.trans_le hs.1, hs.2⟩)
          ⟨b, ⟨ha.2, le_rfl⟩, rfl⟩)
    have hsub_t : ∀ w ∈ M, ∀ b : ℝ, 0 < b → b * ‖toEuclid (v w)‖ < rad w →
        ∀ s ∈ Ioc (0 : ℝ) b, w + (sgn * s) • v w ∈ Mᶜ := fun w hwM b _ hb s hs ↦ by
      have hlt : |sgn * s| * ‖toEuclid (v w)‖ < rad w := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt hb
      rcases abs_eq (zero_le_one' ℝ) |>.mp hsgn with rfl | rfl
      · exact hWp_Mc ((hray_W w hwM _ hlt).1 (by linarith [hs.1]))
      · exact hWm_Mc ((hray_W w hwM _ hlt).2 (by linarith [hs.1]))
    let compOf (x : Fin m → ℝ) := connectedComponentIn Mᶜ (x + (sgn * stepLen x) • v x)
    have hloc_eq : ∀ x ∈ M, ∀ᶠ w in 𝓝[M] x, compOf w = compOf x := fun x hx ↦ by
      set tx := stepLen x; have htx := hstep x hx
      have hcont : ContinuousWithinAt (fun w ↦ w + (sgn * tx) • v w) M x :=
        continuousWithinAt_id.add ((hv_cont x hx).const_smul (sgn * tx))
      have hx_in : x + (sgn * tx) • v x ∈ compOf x :=
        mem_connectedComponentIn (hsub_t x hx tx htx.1 htx.2 tx ⟨htx.1, le_rfl⟩)
      have hball_pt : x + (sgn * tx) • v x ∈ euclidBall x (rad x) := by
        rw [mem_euclidBall, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_mul,
          hsgn, one_mul, abs_of_pos htx.1]; exact htx.2
      have hx_ball : x ∈ euclidBall x (rad x) := mem_euclidBall.mpr (by
        rw [sub_self, map_zero, norm_zero]; exact (hcollar x hx).1)
      filter_upwards [hcont.eventually (hM_closed.isOpen_compl.connectedComponentIn.mem_nhds hx_in),
        hcont.eventually ((Metric.isOpen_ball.preimage toEuclid.continuous).mem_nhds hball_pt),
        nhdsWithin_le_nhds ((Metric.isOpen_ball.preimage toEuclid.continuous).mem_nhds hx_ball),
        self_mem_nhdsWithin] with w hwC hwtE hwE hwM
      have hseg_tx : ∀ s ∈ Ioc (0 : ℝ) tx, w + (sgn * s) • v w ∈ Mᶜ := fun s hs ↦ by
        have hwsE : w + (sgn * s) • v w ∈ euclidBall x (rad x) := by
          have hcv := seg_mem_euclidBall hwE hwtE
            ⟨div_nonneg hs.1.le htx.1.le, (div_le_one htx.1).mpr hs.2⟩
          have hpt : w + (s / tx) • ((w + (sgn * tx) • v w) - w) = w + (sgn * s) • v w := by
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have hne : tx ≠ 0 := htx.1.ne'; field_simp; ring
          rwa [hpt] at hcv
        have hsign := collar_sign_eq_coeff (hcollar x hx).2.1 (hcollar x hx).2.2.1
          (hcollar x hx).2.2.2 ⟨hB2 x hx hwE, hwM⟩ (hB2 x hx hwsE) (c := sgn * s) (by abel)
        rcases abs_eq (zero_le_one' ℝ) |>.mp hsgn with rfl | rfl
        · exact hWp_Mc (mem_biUnion hx ⟨hwsE, hsign.1.mpr (by linarith [hs.1])⟩)
        · exact hWm_Mc (mem_biUnion hx ⟨hwsE, hsign.2.mpr (by linarith [hs.1])⟩)
      set s₀ := min (stepLen w) tx; have hs₀ : 0 < s₀ := lt_min (hstep w hwM).1 htx.1
      exact ((hseg_eq w hwM (stepLen w) (hstep w hwM).1
        (hsub_t w hwM (stepLen w) (hstep w hwM).1 (hstep w hwM).2) s₀
        ⟨hs₀, min_le_left _ _⟩).symm.trans
        (hseg_eq w hwM tx htx.1 hseg_tx s₀ ⟨hs₀, min_le_right _ _⟩)).trans
        (connectedComponentIn_eq (show w + (sgn * tx) • v w ∈ compOf x from hwC)).symm
    have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.mp hM_conn.isPreconnected
    have hnhds_M : ∀ p : M, ∀ᶠ q : M in 𝓝 p, compOf q.1 = compOf p.1 := fun p ↦ by
      rcases mem_nhdsWithin.mp (hloc_eq p.1 p.2) with ⟨U, hU, hpU, hsub⟩
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq
      exact hsub ⟨hq, q.2⟩
    have hS_clopen : IsClopen ({p : M | compOf p.1 = compOf x₀}) :=
      ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun p hp ↦ by
          filter_upwards [hnhds_M p] with q hq heq using hp (hq.symm.trans heq)),
       isOpen_iff_mem_nhds.mpr fun p hp ↦ by
          filter_upwards [hnhds_M p] with q hq using hq.trans hp⟩
    have hS_univ := hS_clopen.eq_univ ⟨⟨x₀, hx₀⟩, rfl⟩
    intro x hx t ht_pos ht_lt
    have hx_eq : compOf x = compOf x₀ := by
      have hm : (⟨x, hx⟩ : M) ∈ {p : M | compOf p.1 = compOf x₀} := hS_univ ▸ mem_univ _; exact hm
    set s₀ := min t (stepLen x); have hs₀ : 0 < s₀ := lt_min ht_pos (hstep x hx).1
    have heq : connectedComponentIn Mᶜ (x + (sgn * t) • v x) = compOf x₀ :=
      ((hseg_eq x hx t ht_pos (hsub_t x hx t ht_pos ht_lt) s₀ ⟨hs₀, min_le_left _ _⟩).symm.trans
        (hseg_eq x hx (stepLen x) (hstep x hx).1 (hsub_t x hx (stepLen x) (hstep x hx).1
          (hstep x hx).2) s₀ ⟨hs₀, min_le_right _ _⟩)).trans hx_eq
    have hm := mem_connectedComponentIn (hsub_t x hx t ht_pos ht_lt t ⟨ht_pos, le_rfl⟩)
    rwa [heq] at hm
  have hray_M₁ : ∀ x ∈ M, ∀ t : ℝ, 0 < t → t * ‖toEuclid (v x)‖ < rad x → x + t • v x ∈ M₁ :=
    fun x hx t h1 h2 ↦ by simpa [M₁, pPlus] using hray_global 1 (by norm_num) x hx t h1 h2
  have hray_M₂ : ∀ x ∈ M, ∀ t : ℝ, 0 < t → t * ‖toEuclid (v x)‖ < rad x → x - t • v x ∈ M₂ :=
    fun x hx t h1 h2 ↦ by
      simpa [M₂, pMinus, sub_eq_add_neg] using hray_global (-1) (by norm_num) x hx t h1 h2
  have hunion : M₁ ∪ M₂ = Mᶜ := by
    refine Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _)) fun y hyMc ↦ ?_
    rcases exists_closest_on_closed hM_closed ⟨x₀, hx₀⟩ y with ⟨w, hwM, hmin⟩
    rcases closest_normal_collinear hM_surf hv hyMc hwM hmin with ⟨c, hc_ne, hyw, hseg⟩
    have hc_abs : 0 < |c| := abs_pos.mpr hc_ne; set ε := min 1 (stepLen w / |c|)
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (hstep w hwM).1 hc_abs)
    have hε_lt : (ε * |c|) * ‖toEuclid (v w)‖ < rad w :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hc_abs.le)
        (norm_nonneg _)).trans_lt (by rw [div_mul_cancel₀ _ hc_abs.ne']; exact (hstep w hwM).2)
    have hconn_seg : connectedComponentIn Mᶜ (w + ε • (y - w)) = connectedComponentIn Mᶜ y := by
      let f : ℝ → Fin m → ℝ := fun s ↦ w + s • (y - w)
      have hsub := ((isPreconnected_Icc (a := ε) (b := 1)).image f
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        ).subset_connectedComponentIn (F := Mᶜ) ⟨ε, ⟨le_rfl, min_le_left _ _⟩, rfl⟩
        (fun _ ⟨s, hs, h⟩ ↦ by subst h; exact hseg s ⟨hε_pos.trans_le hs.1, hs.2⟩)
      exact connectedComponentIn_eq (by
        simpa [f] using hsub ⟨1, ⟨min_le_left _ _, le_rfl⟩, rfl⟩)
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hm := hray_M₂ w hwM (ε * (-c)) (mul_pos hε_pos (neg_pos.mpr hc_neg))
        (by simpa [abs_of_neg hc_neg] using hε_lt)
      rw [show w - (ε * (-c)) • v w = w + ε • (y - w) by rw [hyw, smul_smul]; ext i; simp] at hm
      refine Or.inr ?_
      change y ∈ connectedComponentIn Mᶜ pMinus
      rw [(connectedComponentIn_eq hm).trans hconn_seg]
      exact mem_connectedComponentIn hyMc
    · have hp := hray_M₁ w hwM (ε * c) (mul_pos hε_pos hc_pos)
        (by simpa [abs_of_pos hc_pos] using hε_lt)
      rw [show w + (ε * c) • v w = w + ε • (y - w) by rw [hyw, smul_smul]] at hp
      refine Or.inl ?_
      change y ∈ connectedComponentIn Mᶜ pPlus
      rw [(connectedComponentIn_eq hp).trans hconn_seg]
      exact mem_connectedComponentIn hyMc
  have hfront : ∀ (A B : Set (Fin m → ℝ)), IsOpen A → IsOpen B → Disjoint A B → A ∪ B = Mᶜ →
      (∀ x ∈ M, ∀ δ > 0, (Metric.ball x δ ∩ A).Nonempty) → frontier A = M :=
    fun A B hA hB hAB heq hcl ↦ by
      rw [frontier, hA.interior_eq]
      refine Subset.antisymm (fun y ⟨hy_cl, hy_notA⟩ ↦ by_contra fun hy_notM ↦
        (mem_closure_iff.mp hy_cl B hB ((heq.symm.subset hy_notM).resolve_left hy_notA)).ne_empty
          (Set.disjoint_iff_inter_eq_empty.mp hAB.symm)) fun x hxM ↦
        ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦
          let ⟨z, hzB, hzA⟩ := hcl x hxM δ hδ; ⟨z, hzA, by rwa [Metric.mem_ball, dist_comm] at hzB⟩,
         fun hxA ↦ heq.subset (Or.inl hxA) hxM⟩
  refine ⟨M₁, M₂, hM₁_o, hM₂_o, hM₁_c, hM₂_c, hM₁₂_d, hunion,
    hfront M₁ M₂ hM₁_o hM₂_o hM₁₂_d hunion fun x hx δ hδ ↦ ?_,
    hfront M₂ M₁ hM₂_o hM₁_o hM₁₂_d.symm (union_comm M₁ M₂ ▸ hunion) fun x hx δ hδ ↦ ?_⟩
  · set t := min (δ / 2) (stepLen x); have ht : 0 < t := lt_min (half_pos hδ) (hstep x hx).1
    refine ⟨x + t • v x, ?_, hray_M₁ x hx t ht
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt (hstep x hx).2)⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, (hv x hx).1, mul_one,
      Real.norm_of_nonneg ht.le]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · set t := min (δ / 2) (stepLen x); have ht : 0 < t := lt_min (half_pos hδ) (hstep x hx).1
    refine ⟨x - t • v x, ?_, hray_M₂ x hx t ht
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt (hstep x hx).2)⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, (hv x hx).1,
      mul_one, Real.norm_of_nonneg ht.le]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)

end JordanBrouwer


end Papers.arxiv_2505_07244
