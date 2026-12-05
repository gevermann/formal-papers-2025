module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10247.LeviCivitaSurface
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rolling a Circular Cone ("Chinese Hat") Around Its Tip

This module formalizes the circular-cone rolling example of Constant Pinteaux and Gijs M. Tuynman,
*The rolling tangent space, a forgotten vision on parallel transport and geodesics*
(`arXiv:2510.10247v2`), stated on canonical `EuclideanSpace ℝ (Fin 3)`,
`Manifold.IsEmbeddedSubmanifold`, `AffineIsometryEquiv`, and `LinearIsometryEquiv` carriers under
standard Lean axioms.

For slope parameter $h > 0$ and horizontal circle radius $r > 0$, we model the smooth punctured
circular cone $M_h = \{x \in \mathbb{R}^3 \mid x_2 < 0 \wedge x_0^2 + x_1^2 = h^2 x_2^2\}$ and
the horizontal circle $\gamma_{h,r}(t) = (r \cos t, r \sin t, -r / h)$ around its tip $0 \in
\mathbb{R}^3$. We prove:

1. $M_h$ is a $2$-dimensional $C^r$ embedded submanifold of $\mathbb{R}^3$ for every regularity
   order $r \in \mathbb{N}_{\infty,\omega}$ (`isEmbeddedSubmanifold_puncturedCone`), and every
   point $p \in M_h$ lies in its own tangent plane $T_p M_h$
   (`self_mem_tangentSubspace_puncturedCone`).
2. Consequently, the cone tip $0 \in \mathbb{R}^3$ belongs to every affine tangent plane $H_t$
   along $\gamma_{h,r}$, the constant trajectory $x \equiv 0$ is a rolling curve, and the
   orientation-preserving ambient rolling movement $\widetilde{\mathrm{RTS}}(s, t)$ fixes $0$ and
   acts on $\mathbb{R}^3$ as a pure $\mathrm{SO}(3)$ orthogonal rotation around the tip of the cone
   (`ambientRollingEquiv_puncturedCone_zero`, `ambientRollingEquiv_puncturedCone_is_rotation`).
3. The trace curve $(\mathcal{T}_s \gamma_{h,r})(t)$ in the ground plane $H_s$ is an explicit
   circle centered at the cone tip $0 \in H_s$ with angular frequency $h / \sqrt{1 + h^2} > 0$ and
   constant positive slant radius $r \sqrt{1 + h^{-2}} > 0$ (`traceCurve_coneCircle_eq`,
   `norm_traceCurve_coneCircle`, `dist_traceCurve_coneCircle_zero`).

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 511–513 and TikZ figures on lines 517–870 and 881–1385
  (Section 2 circular-cone rolling example): `puncturedCone`, `coneCircle`, `coneRadialUnit`,
  `isEmbeddedSubmanifold_puncturedCone`, `mem_tangentSubspace_puncturedCone_iff`,
  `self_mem_tangentSubspace_puncturedCone`, `zero_mem_affineTangentSpace_coneCircle`,
  `rollingTangentMap_puncturedCone_zero`, `ambientRollingEquiv_puncturedCone_zero`,
  `ambientRollingEquiv_puncturedCone_is_rotation`, `traceCurve_coneCircle_eq`,
  `norm_traceCurve_coneCircle`, `dist_traceCurve_coneCircle_zero`.
-/

public section

open Set Function
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2510_10247

section ConeRollingExample

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def mkConeVec (a b c : ℝ) : Euc3 :=
  WithLp.toLp 2 ![a, b, c]

private theorem mkConeVec_eq_sum (a b c : ℝ) :
    mkConeVec a b c =
      a • mkConeVec 1 0 0 + b • mkConeVec 0 1 0 + c • mkConeVec 0 0 1 := by
  ext i
  fin_cases i <;> simp [mkConeVec]

private theorem contDiff_mkConeVec {r : ℕ∞ω} {f₀ f₁ f₂ : ℝ → ℝ}
    (h0 : ContDiff ℝ r f₀) (h1 : ContDiff ℝ r f₁) (h2 : ContDiff ℝ r f₂) :
    ContDiff ℝ r (fun t ↦ mkConeVec (f₀ t) (f₁ t) (f₂ t)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem hasDerivAt_mkConeVec {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) (h2 : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun τ ↦ mkConeVec (f₀ τ) (f₁ τ) (f₂ τ)) (mkConeVec d₀ d₁ d₂) t := by
  have hsum := ((h0.smul_const (mkConeVec 1 0 0)).add
    (h1.smul_const (mkConeVec 0 1 0))).add (h2.smul_const (mkConeVec 0 0 1))
  rw [← mkConeVec_eq_sum d₀ d₁ d₂] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ mkConeVec_eq_sum (f₀ τ) (f₁ τ) (f₂ τ))

private theorem inner_mkConeVec (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪mkConeVec a₀ a₁ a₂, mkConeVec b₀ b₁ b₂⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [mkConeVec, mkConeVec, PiLp.inner_apply, Fin.sum_univ_three]
  change b₀ * a₀ + b₁ * a₁ + b₂ * a₂ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂
  ring

private theorem inner_e2_eq (x : Euc3) :
    ⟪mkConeVec 0 0 1, x⟫_ℝ = x 2 := by
  rw [mkConeVec, PiLp.inner_apply, Fin.sum_univ_three]
  simp

private theorem norm_sq_euc3 (x : Euc3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  change x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  ring

/-- The smooth downward-opening punctured circular cone
$M_h = \{x \in \mathbb{R}^3 \mid x_2 < 0 \wedge x_0^2 + x_1^2 = h^2 x_2^2\}$ with tip at the
origin $0 \in \mathbb{R}^3$ and slope parameter $h$. -/
def puncturedCone (h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 < 0 ∧ x 0 ^ 2 + x 1 ^ 2 = h ^ 2 * x 2 ^ 2}

/-- Definitional set formula for `puncturedCone`. -/
theorem puncturedCone_def (h : ℝ) :
    puncturedCone h = {x | x 2 < 0 ∧ x 0 ^ 2 + x 1 ^ 2 = h ^ 2 * x 2 ^ 2} := by
  rfl

/-- Pointwise membership characterization for `puncturedCone`. -/
@[simp]
theorem mem_puncturedCone_iff (h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ puncturedCone h ↔ x 2 < 0 ∧ x 0 ^ 2 + x 1 ^ 2 = h ^ 2 * x 2 ^ 2 :=
  Iff.rfl

private noncomputable def coneQuad (h : ℝ) (x : Euc3) : ℝ :=
  ‖x‖ ^ 2 - (1 + h ^ 2) * ⟪mkConeVec 0 0 1, x⟫_ℝ ^ 2

private theorem coneQuad_eq (h : ℝ) (x : Euc3) :
    coneQuad h x = x 0 ^ 2 + x 1 ^ 2 - h ^ 2 * x 2 ^ 2 := by
  rw [coneQuad, norm_sq_euc3, inner_e2_eq]
  ring

private theorem contDiff_coneQuad (h : ℝ) (r : ℕ∞ω) :
    ContDiff ℝ r (coneQuad h) :=
  (contDiff_norm_sq ℝ).sub
    (contDiff_const.mul ((innerSL ℝ (mkConeVec 0 0 1)).contDiff.pow 2))

private theorem hasFDerivAt_coneQuad (h : ℝ) (y : Euc3) :
    HasFDerivAt (coneQuad h)
      (2 • innerSL ℝ y -
        ((1 + h ^ 2) * (2 * ⟪mkConeVec 0 0 1, y⟫_ℝ)) • innerSL ℝ (mkConeVec 0 0 1)) y := by
  have h1 : HasFDerivAt (fun x : Euc3 ↦ ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hlin : HasFDerivAt (fun x : Euc3 ↦ ⟪mkConeVec 0 0 1, x⟫_ℝ)
      (innerSL ℝ (mkConeVec 0 0 1)) y :=
    (innerSL ℝ (mkConeVec 0 0 1)).hasFDerivAt
  have hsq : HasFDerivAt (fun x : Euc3 ↦ ⟪mkConeVec 0 0 1, x⟫_ℝ ^ 2)
      ((2 * ⟪mkConeVec 0 0 1, y⟫_ℝ) • innerSL ℝ (mkConeVec 0 0 1)) y := by
    simpa [pow_one, smul_eq_mul] using hlin.pow 2
  have hmul : HasFDerivAt (fun x : Euc3 ↦ (1 + h ^ 2) * ⟪mkConeVec 0 0 1, x⟫_ℝ ^ 2)
      (((1 + h ^ 2) * (2 * ⟪mkConeVec 0 0 1, y⟫_ℝ)) • innerSL ℝ (mkConeVec 0 0 1)) y := by
    simpa [mul_smul] using hsq.const_mul (1 + h ^ 2)
  exact h1.sub hmul

private theorem mfderiv_coneQuad_apply (h : ℝ) (y v : Euc3) :
    @id ℝ (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (coneQuad h) y v) =
      2 * (y 0 * v 0 + y 1 * v 1 - h ^ 2 * y 2 * v 2) := by
  have hm := DFunLike.congr_fun (hasFDerivAt_coneQuad h y).hasMFDerivAt.mfderiv v
  have hexp :
      (2 • innerSL ℝ y -
          ((1 + h ^ 2) * (2 * ⟪mkConeVec 0 0 1, y⟫_ℝ)) • innerSL ℝ (mkConeVec 0 0 1)) v =
        2 * (y 0 * v 0 + y 1 * v 1 - h ^ 2 * y 2 * v 2) := by
    simp only [sub_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, inner_e2_eq]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    ring
  exact hm.trans hexp

private theorem isOpen_lowerHalfSpace :
    IsOpen {x : Euc3 | x 2 < 0} := by
  have heq : {x : Euc3 | x 2 < 0} = (innerSL ℝ (mkConeVec 0 0 1)) ⁻¹' Set.Iio 0 := by
    ext x
    simp [inner_e2_eq]
  rw [heq]
  exact isOpen_Iio.preimage (innerSL ℝ (mkConeVec 0 0 1)).continuous

private theorem puncturedCone_inter_lowerHalfSpace (h : ℝ) :
    puncturedCone h ∩ {x : Euc3 | x 2 < 0} =
      {z ∈ {x : Euc3 | x 2 < 0} | coneQuad h z = 0} := by
  ext z
  simp only [Set.mem_inter_iff, mem_puncturedCone_iff, Set.mem_ofPred_eq, coneQuad_eq, sub_eq_zero]
  tauto

private theorem surjective_mfderiv_coneQuad {h : ℝ} (hh : 0 < h) {y : Euc3}
    (hy : y ∈ puncturedCone h) :
    Surjective (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (coneQuad h) y) := by
  intro c
  let c₀ : ℝ := @id ℝ c
  have hy2_ne : y 2 ≠ 0 := hy.1.ne
  have hne : h ≠ 0 := hh.ne'
  let v : Euc3 := (c₀ / (-2 * h ^ 2 * y 2)) • mkConeVec 0 0 1
  refine ⟨v, ?_⟩
  change @id ℝ (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (coneQuad h) y v) = c₀
  rw [mfderiv_coneQuad_apply]
  have h0 : v 0 = 0 := by simp [v, mkConeVec]
  have h1 : v 1 = 0 := by simp [v, mkConeVec]
  have h2 : v 2 = c₀ / (-2 * h ^ 2 * y 2) := by simp [v, mkConeVec]
  rw [h0, h1, h2]
  field_simp [hne, hy2_ne]
  ring

/-- For every positive slope $h > 0$ and regularity order $r \in \mathbb{N}_{\infty,\omega}$, the
punctured circular cone `puncturedCone h` is a $2$-dimensional $C^r$ embedded submanifold of
$\mathbb{R}^3$. -/
theorem isEmbeddedSubmanifold_puncturedCone {h : ℝ} (hh : 0 < h) (r : ℕ∞ω) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r 2 (puncturedCone h) := by
  refine Manifold.isEmbeddedSubmanifold_mono_regularity (le_top : r ≤ (⊤ : ℕ∞ω)) ?_
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (r := ⊤)
    (by norm_num : (1 : ℕ∞ω) ≤ ⊤) (by simp) fun y hy ↦ ?_
  let L : ℝ →L[ℝ] (Fin (Module.finrank ℝ Euc3 - 2) → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let g : Euc3 → (Fin (Module.finrank ℝ Euc3 - 2) → ℝ) := L ∘ coneQuad h
  have idx0_lt : 0 < Module.finrank ℝ Euc3 - 2 := by simp
  let i₀ : Fin (Module.finrank ℝ Euc3 - 2) := ⟨0, idx0_lt⟩
  have hi_eq : ∀ i : Fin (Module.finrank ℝ Euc3 - 2), i = i₀ := fun i ↦ by
    ext
    have hi := i.isLt
    simp at hi
    omega
  refine ⟨{x : Euc3 | x 2 < 0}, g, isOpen_lowerHalfSpace, hy.1, ?_, ?_, ?_⟩
  · exact (L.contDiff.comp (contDiff_coneQuad h ⊤)).contMDiff.contMDiffOn
  · ext z
    rw [Set.ext_iff.mp (puncturedCone_inter_lowerHalfSpace h) z]
    simp only [Set.mem_ofPred_eq, g, Function.comp_apply]
    refine ⟨fun hz ↦ ⟨hz.1, funext fun _ ↦ hz.2⟩, fun hz ↦ ⟨hz.1, ?_⟩⟩
    exact congr_fun hz.2 i₀
  · intro c
    let cfun : Fin (Module.finrank ℝ Euc3 - 2) → ℝ := c
    let c₀ : ℝ := cfun i₀
    have hy2_ne : y 2 ≠ 0 := hy.1.ne
    have hne : h ≠ 0 := hh.ne'
    let v : Euc3 := (c₀ / (-2 * h ^ 2 * y 2)) • mkConeVec 0 0 1
    refine ⟨v, ?_⟩
    change @id (Fin (Module.finrank ℝ Euc3 - 2) → ℝ)
      (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Fin (Module.finrank ℝ Euc3 - 2) → ℝ) g y v) = cfun
    have hcomp := L.hasFDerivAt.comp y (hasFDerivAt_coneQuad h y)
    have hmf :
        @id (Fin (Module.finrank ℝ Euc3 - 2) → ℝ)
          (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Fin (Module.finrank ℝ Euc3 - 2) → ℝ) g y v) =
        (L.comp (2 • innerSL ℝ y -
          ((1 + h ^ 2) * (2 * ⟪mkConeVec 0 0 1, y⟫_ℝ)) • innerSL ℝ (mkConeVec 0 0 1))) v :=
      DFunLike.congr_fun hcomp.hasMFDerivAt.mfderiv v
    have hval :
        (L.comp (2 • innerSL ℝ y -
          ((1 + h ^ 2) * (2 * ⟪mkConeVec 0 0 1, y⟫_ℝ)) • innerSL ℝ (mkConeVec 0 0 1))) v =
          cfun := by
      ext i
      rw [hi_eq i]
      have hv0 : v 0 = 0 := by simp [v, mkConeVec]
      have hv1 : v 1 = 0 := by simp [v, mkConeVec]
      have hv2 : v 2 = c₀ / (-2 * h ^ 2 * y 2) := by simp [v, mkConeVec]
      change (2 • innerSL ℝ y -
        ((1 + h ^ 2) * (2 * ⟪mkConeVec 0 0 1, y⟫_ℝ)) • innerSL ℝ (mkConeVec 0 0 1)) v = c₀
      simp only [sub_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul, inner_e2_eq]
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, RCLike.conj_to_real, hv0, hv1, hv2]
      field_simp [hne, hy2_ne]
      ring
    exact hmf.trans hval

/-- Tangent-plane equation for `puncturedCone h` at $p \in M_h$: an ambient vector $v \in
\mathbb{R}^3$ belongs to $T_p M_h$ if and only if $p_0 v_0 + p_1 v_1 - h^2 p_2 v_2 = 0$. -/
theorem mem_tangentSubspace_puncturedCone_iff {h : ℝ} (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ puncturedCone h) (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ tangentSubspace (puncturedCone h) p ↔
      p 0 * v 0 + p 1 * v 1 - h ^ 2 * p 2 * v 2 = 0 := by
  have hsub := Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    (I := 𝓘(ℝ, Euc3)) (G := ℝ) (r := (2 : ℕ∞ω)) (by norm_num : (1 : ℕ∞ω) ≤ 2)
    isOpen_lowerHalfSpace hp.1 hp (contDiff_coneQuad h 2).contMDiff.contMDiffOn
    (puncturedCone_inter_lowerHalfSpace h) (surjective_mfderiv_coneQuad hh hp)
  have hmem :
      v ∈ tangentSubspace (puncturedCone h) p ↔
        @id ℝ (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (coneQuad h) p v) = 0 := by
    rw [tangentSubspace_def, hsub]
    rfl
  rw [hmem, mfderiv_coneQuad_apply, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left two_ne_zero, Or.inr⟩

/-- Euler homogeneity of the cone: every point $p \in M_h$ belongs to its own tangent plane
$T_p M_h$ (the ruling ray from the cone tip $0$ through $p$ is tangent to the cone). -/
theorem self_mem_tangentSubspace_puncturedCone {h : ℝ} (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ puncturedCone h) :
    p ∈ tangentSubspace (puncturedCone h) p := by
  rw [mem_tangentSubspace_puncturedCone_iff hh hp]
  linarith [hp.2]

/-- The horizontal circle $\gamma_{h,r}(t) = (r \cos t, r \sin t, -r / h)$ of radius $r$ around the
tip of the cone `puncturedCone h`. -/
noncomputable def coneCircle (h r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t, -(r / h)]

/-- Definitional coordinate formula for `coneCircle`. -/
theorem coneCircle_def (h r t : ℝ) :
    coneCircle h r t = WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t, -(r / h)] := by
  rfl

/-- For $h > 0$ and $r > 0$, `coneCircle h r` maps $\mathbb{R}$ into `puncturedCone h`. -/
theorem coneCircle_mem_puncturedCone {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (t : ℝ) :
    coneCircle h r t ∈ puncturedCone h := by
  rw [mem_puncturedCone_iff, coneCircle_def]
  refine ⟨by simp [div_pos hr hh], ?_⟩
  change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = h ^ 2 * (-(r / h)) ^ 2
  have hcs := Real.cos_sq_add_sin_sq t
  have hne : h ≠ 0 := hh.ne'
  calc
    (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
      = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = r ^ 2 := by rw [hcs, mul_one]
    _ = h ^ 2 * (-(r / h)) ^ 2 := by field_simp [hne]

/-- The circle `coneCircle h r` is smooth of arbitrary order $k \in \mathbb{N}_{\infty,\omega}$. -/
theorem contDiff_coneCircle (h r : ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (coneCircle h r) :=
  contDiff_mkConeVec (contDiff_const.mul Real.contDiff_cos)
    (contDiff_const.mul Real.contDiff_sin) contDiff_const

private theorem hasDerivAt_coneCircle (h r t : ℝ) :
    HasDerivAt (coneCircle h r) (r • equatorFrameS2 0 t) t := by
  refine (hasDerivAt_mkConeVec ((Real.hasDerivAt_cos t).const_mul r)
    ((Real.hasDerivAt_sin t).const_mul r) (hasDerivAt_const t (-(r / h)))).congr_deriv ?_
  rw [equatorFrameS2_zero]
  ext i
  fin_cases i <;> simp [mkConeVec]

/-- For $r > 0$, `coneCircle h r` is regular at every parameter $t \in \mathbb{R}$. -/
theorem deriv_coneCircle_ne_zero (h : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (coneCircle h r) t ≠ 0 := by
  rw [(hasDerivAt_coneCircle h r t).deriv]
  intro h0
  have hnorm : ‖r • equatorFrameS2 0 t‖ = 0 := by rw [h0, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hnorm
  have he_sq : ‖equatorFrameS2 0 t‖ ^ 2 = 1 := by
    rw [norm_sq_euc3, equatorFrameS2_zero]
    simp
  have he0 : ‖equatorFrameS2 0 t‖ = 0 := (mul_eq_zero.mp hnorm).resolve_left hr.ne'
  rw [he0] at he_sq
  norm_num at he_sq

/-- The cone tip $0 \in \mathbb{R}^3$ belongs to every affine tangent space $H_t$ along
`coneCircle h r` ($h > 0$, $r > 0$). -/
theorem zero_mem_affineTangentSpace_coneCircle {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (t : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ affineTangentSpace (puncturedCone h) (coneCircle h r) t := by
  rw [mem_affineTangentSpace_iff, zero_sub]
  exact Submodule.neg_mem _
    (self_mem_tangentSubspace_puncturedCone hh (coneCircle_mem_puncturedCone hh hr t))

/-- The constant trajectory $t \mapsto 0$ at the cone tip satisfies the rolling-curve conditions
`(RTS1)` and `(RTS2)` along `coneCircle h r`. -/
theorem isRollingCurve_zero_puncturedCone {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    IsRollingCurve (puncturedCone h) Set.univ (coneCircle h r) (fun _ ↦ 0) := by
  rw [isRollingCurve_def]
  refine ⟨differentiableOn_const 0, fun t _ ↦ zero_mem_affineTangentSpace_coneCircle hh hr t,
    fun t _ v _ ↦ ?_⟩
  rw [derivWithin_univ, deriv_const, inner_zero_left]

/-- Every rolling tangent space map $\mathrm{RTS}(s, t)$ along `coneCircle h r` fixes the cone tip
$0 \in \mathbb{R}^3$. -/
theorem rollingTangentMap_puncturedCone_zero {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (s t : ℝ) :
    rollingTangentMap (puncturedCone h) Set.univ (coneCircle h r) s t 0 = 0 := by
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact eqOn_rollingCurve_of_isRollingCurve Set.ordConnected_univ hnt (Set.mem_univ t)
    (isRollingCurve_zero_puncturedCone hh hr) rfl (Set.mem_univ s)

/-- The orientation-preserving ambient rolling movement $\widetilde{\mathrm{RTS}}(s, t)$ of the
cone fixes the cone tip $0 \in \mathbb{R}^3$. -/
theorem ambientRollingEquiv_puncturedCone_zero {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (s t : ℝ) :
    ambientRollingEquiv (puncturedCone h) Set.univ (coneCircle h r) s t 0 = 0 := by
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  rw [ambientRollingEquiv_apply_of_mem (isEmbeddedSubmanifold_puncturedCone hh 2)
    Set.ordConnected_univ hnt (contDiff_coneCircle h r 1).contDiffOn
    (fun τ _ ↦ coneCircle_mem_puncturedCone hh hr τ) (Set.mem_univ s) (Set.mem_univ t)
    (zero_mem_affineTangentSpace_coneCircle hh hr t),
    rollingTangentMap_puncturedCone_zero hh hr s t]

/-- The ambient rolling movement $\widetilde{\mathrm{RTS}}(s, t)$ of `puncturedCone h` along
`coneCircle h r` on the ground $H_s$ is a pure $\mathrm{SO}(3)$ orthogonal rotation around the tip
$0$ of the cone: it has zero translation component and linear determinant $1$. -/
theorem ambientRollingEquiv_puncturedCone_is_rotation {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (s t : ℝ) :
    LinearMap.det
        ((ambientRollingEquiv (puncturedCone h) Set.univ
          (coneCircle h r) s t).linearIsometryEquiv.toLinearMap) = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        ambientRollingEquiv (puncturedCone h) Set.univ (coneCircle h r) s t x =
          (ambientRollingEquiv (puncturedCone h) Set.univ
            (coneCircle h r) s t).linearIsometryEquiv x := by
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  refine ⟨ambientRollingEquiv_det (isEmbeddedSubmanifold_puncturedCone hh 2) Set.ordConnected_univ
    hnt (contDiff_coneCircle h r 1).contDiffOn (fun τ _ ↦ coneCircle_mem_puncturedCone hh hr τ)
    (Set.mem_univ s) (Set.mem_univ t), fun x ↦ ?_⟩
  let Φ := ambientRollingEquiv (puncturedCone h) Set.univ (coneCircle h r) s t
  have hvadd := Φ.map_vadd (0 : Euc3) x
  simpa [Φ, vadd_eq_add, ambientRollingEquiv_puncturedCone_zero hh hr s t] using hvadd

/-- The unit radial tangent vector $u_1(t) = (1 + h^2)^{-1/2}(h \cos t, h \sin t, -1)$ pointing
along the cone ruling from the tip $0$ toward `coneCircle h r t`. -/
noncomputable def coneRadialUnit (h t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + h ^ 2))⁻¹ • WithLp.toLp 2 ![h * Real.cos t, h * Real.sin t, -1]

/-- Definitional coordinate formula for `coneRadialUnit`. -/
theorem coneRadialUnit_def (h t : ℝ) :
    coneRadialUnit h t =
      (Real.sqrt (1 + h ^ 2))⁻¹ • WithLp.toLp 2 ![h * Real.cos t, h * Real.sin t, -1] := by
  rfl

private noncomputable def coneNormalUnit (h t : ℝ) : Euc3 :=
  (Real.sqrt (1 + h ^ 2))⁻¹ • mkConeVec (Real.cos t) (Real.sin t) h

/-- For $h > 0$ and $r > 0$, `(coneRadialUnit h s, equatorFrameS2 0 s)` is an orthonormal pair in
$T_{\gamma_{h,r}(s)} M_h$ (and hence in $H_s$ centered at the tip $0 \in H_s$). -/
theorem orthonormal_coneRadialUnit_equatorFrameS2 {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (s : ℝ) :
    coneRadialUnit h s ∈ tangentSubspace (puncturedCone h) (coneCircle h r s) ∧
      equatorFrameS2 0 s ∈ tangentSubspace (puncturedCone h) (coneCircle h r s) ∧
      ‖coneRadialUnit h s‖ = 1 ∧
      ‖equatorFrameS2 0 s‖ = 1 ∧
      ⟪coneRadialUnit h s, equatorFrameS2 0 s⟫_ℝ = 0 := by
  have h1h : 0 < 1 + h ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.mpr h1h
  have hu1_tan : coneRadialUnit h s ∈ tangentSubspace (puncturedCone h) (coneCircle h r s) := by
    rw [mem_tangentSubspace_puncturedCone_iff hh (coneCircle_mem_puncturedCone hh hr s),
      coneCircle_def, coneRadialUnit_def]
    dsimp
    have hcs := Real.cos_sq_add_sin_sq s
    have hne : h ≠ 0 := hh.ne'
    calc
      r * Real.cos s * ((Real.sqrt (1 + h ^ 2))⁻¹ * (h * Real.cos s)) +
          r * Real.sin s * ((Real.sqrt (1 + h ^ 2))⁻¹ * (h * Real.sin s)) -
          h ^ 2 * -(r / h) * ((Real.sqrt (1 + h ^ 2))⁻¹ * -1)
        = (Real.sqrt (1 + h ^ 2))⁻¹ *
            (r * h * (Real.cos s ^ 2 + Real.sin s ^ 2) - h ^ 2 * (r / h)) := by ring
      _ = (Real.sqrt (1 + h ^ 2))⁻¹ * (r * h * 1 - r * h) := by
            rw [hcs]; congr 2; field_simp [hne]
      _ = 0 := by ring
  have hu2_tan : equatorFrameS2 0 s ∈ tangentSubspace (puncturedCone h) (coneCircle h r s) := by
    rw [mem_tangentSubspace_puncturedCone_iff hh (coneCircle_mem_puncturedCone hh hr s),
      coneCircle_def, equatorFrameS2_zero]
    dsimp
    ring
  have hu1_norm : ‖coneRadialUnit h s‖ = 1 := by
    rw [coneRadialUnit_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt_pos]
    set w : Euc3 := WithLp.toLp 2 ![h * Real.cos s, h * Real.sin s, -1]
    have hw_sq : ‖w‖ ^ 2 = 1 + h ^ 2 := by
      rw [norm_sq_euc3]
      dsimp [w]
      nlinarith [Real.cos_sq_add_sin_sq s]
    have hw_norm : ‖w‖ = Real.sqrt (1 + h ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
    rw [hw_norm, inv_mul_cancel₀ hsqrt_pos.ne']
  have hu2_norm : ‖equatorFrameS2 0 s‖ = 1 := by
    have hsq : ‖equatorFrameS2 0 s‖ ^ 2 = 1 := by
      rw [norm_sq_euc3, equatorFrameS2_zero]
      simp
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (equatorFrameS2 0 s)])
  have horth : ⟪coneRadialUnit h s, equatorFrameS2 0 s⟫_ℝ = 0 := by
    rw [coneRadialUnit_def, inner_smul_left, RCLike.conj_to_real, equatorFrameS2_zero]
    change (Real.sqrt (1 + h ^ 2))⁻¹ *
      ⟪mkConeVec (h * Real.cos s) (h * Real.sin s) (-1),
        mkConeVec (-Real.sin s) (Real.cos s) 0⟫_ℝ = 0
    rw [inner_mkConeVec]
    ring
  exact ⟨hu1_tan, hu2_tan, hu1_norm, hu2_norm, horth⟩

private theorem slantRadius_mul_coneRadialUnit {h r : ℝ} (hh : 0 < h) (t : ℝ) :
    (r * Real.sqrt (1 + h⁻¹ ^ 2)) • coneRadialUnit h t = coneCircle h r t := by
  have h1h : 0 < 1 + h ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1h).ne'
  have hne : h ≠ 0 := hh.ne'
  have hrad : Real.sqrt (1 + h⁻¹ ^ 2) = Real.sqrt (1 + h ^ 2) / h := by
    have heq : 1 + h⁻¹ ^ 2 = (1 + h ^ 2) / h ^ 2 := by field_simp [hne]; ring
    rw [heq, Real.sqrt_div h1h.le, Real.sqrt_sq hh.le]
  rw [coneRadialUnit_def, coneCircle_def, smul_smul, hrad]
  have hcoef : r * (Real.sqrt (1 + h ^ 2) / h) * (Real.sqrt (1 + h ^ 2))⁻¹ = r / h := by
    field_simp [hne, hsqrt_ne]
  rw [hcoef]
  ext i
  fin_cases i
  · dsimp; field_simp [hne]
  · dsimp; field_simp [hne]
  · dsimp; ring

/-- Explicit circular trace formula on the ground plane $H_s$ for `coneCircle h r` ($h > 0$,
$r > 0$): in the orthonormal frame `(coneRadialUnit h s, equatorFrameS2 0 s)` of $H_s$ centered at
the cone tip $0 \in H_s$, the trace curve $(\mathcal{T}_s \gamma_{h,r})(t)$ traces a circle of
positive radius $r \sqrt{1 + h^{-2}}$ with positive angular speed $h / \sqrt{1 + h^2}$. -/
theorem traceCurve_coneCircle_eq {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (s t : ℝ) :
    traceCurve (puncturedCone h) Set.univ (coneCircle h r) s t =
      (r * Real.sqrt (1 + h⁻¹ ^ 2)) •
        (Real.cos (h / Real.sqrt (1 + h ^ 2) * (t - s)) • coneRadialUnit h s +
          Real.sin (h / Real.sqrt (1 + h ^ 2) * (t - s)) • equatorFrameS2 0 s) := by
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  have h1h : 0 < 1 + h ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1h).ne'
  let angFreq : ℝ := h / Real.sqrt (1 + h ^ 2)
  let L : ℝ := r * Real.sqrt (1 + h⁻¹ ^ 2)
  let c_st : Euc3 :=
    L • (Real.cos (angFreq * (t - s)) • coneRadialUnit h s +
      Real.sin (angFreq * (t - s)) • equatorFrameS2 0 s)
  let x : ℝ → Euc3 := fun τ ↦
    L • (Real.cos (angFreq * (τ - t)) • coneRadialUnit h τ -
      Real.sin (angFreq * (τ - t)) • equatorFrameS2 0 τ)
  have hdx : ∀ τ : ℝ,
      HasDerivAt x ((L * Real.sin (angFreq * (τ - t)) * (Real.sqrt (1 + h ^ 2))⁻¹) •
        coneNormalUnit h τ) τ := by
    intro τ
    have hdu1 : HasDerivAt (coneRadialUnit h) (angFreq • equatorFrameS2 0 τ) τ := by
      have hd_raw : HasDerivAt (fun q ↦ mkConeVec (h * Real.cos q) (h * Real.sin q) (-1))
          (mkConeVec (-h * Real.sin τ) (h * Real.cos τ) 0) τ := by
        refine (hasDerivAt_mkConeVec ((Real.hasDerivAt_cos τ).const_mul h)
          ((Real.hasDerivAt_sin τ).const_mul h) (hasDerivAt_const τ (-1 : ℝ))).congr_deriv ?_
        ext i
        fin_cases i <;> simp [mkConeVec]
      refine (hd_raw.const_smul (Real.sqrt (1 + h ^ 2))⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ rfl) |>.congr_deriv ?_
      rw [equatorFrameS2_zero]
      ext i
      fin_cases i
      · simp [mkConeVec, angFreq, div_eq_mul_inv]; ring
      · simp [mkConeVec, angFreq, div_eq_mul_inv]; ring
      · simp [mkConeVec]
    have hdu2 : HasDerivAt (equatorFrameS2 0)
        ((-angFreq) • coneRadialUnit h τ - (Real.sqrt (1 + h ^ 2))⁻¹ • coneNormalUnit h τ) τ := by
      have hd_raw : HasDerivAt (fun q ↦ mkConeVec (-Real.sin q) (Real.cos q) 0)
          (mkConeVec (-Real.cos τ) (-Real.sin τ) 0) τ := by
        refine (hasDerivAt_mkConeVec (Real.hasDerivAt_sin τ).neg (Real.hasDerivAt_cos τ)
          (hasDerivAt_const τ (0 : ℝ))).congr_deriv ?_
        ext i; fin_cases i <;> simp [mkConeVec]
      have hfun : equatorFrameS2 0 = fun q ↦ mkConeVec (-Real.sin q) (Real.cos q) 0 :=
        funext equatorFrameS2_zero
      rw [hfun]
      refine hd_raw.congr_deriv ?_
      rw [coneRadialUnit_def, coneNormalUnit]
      ext i
      fin_cases i
      · dsimp [mkConeVec, angFreq]; field_simp [hsqrt_ne, h1h.ne']; rw [Real.sq_sqrt h1h.le]; ring
      · dsimp [mkConeVec, angFreq]; field_simp [hsqrt_ne, h1h.ne']; rw [Real.sq_sqrt h1h.le]; ring
      · dsimp [mkConeVec, angFreq]; field_simp [hsqrt_ne, h1h.ne']; ring
    have hd_ang : HasDerivAt (fun q ↦ angFreq * (q - t)) angFreq τ := by
      simpa using ((hasDerivAt_id τ).sub_const t).const_mul angFreq
    have hdc := (Real.hasDerivAt_cos (angFreq * (τ - t))).comp τ hd_ang
    have hds := (Real.hasDerivAt_sin (angFreq * (τ - t))).comp τ hd_ang
    refine (((hdc.smul hdu1).sub (hds.smul hdu2)).const_smul L).congr_deriv ?_
    ext i
    dsimp
    ring
  have hroll : IsRollingCurve (puncturedCone h) Set.univ (coneCircle h r) x := by
    rw [isRollingCurve_def]
    refine ⟨fun τ _ ↦ (hdx τ).differentiableAt.differentiableWithinAt, fun τ _ ↦ ?_,
      fun τ _ v hv ↦ ?_⟩
    · obtain ⟨hu1, hu2, -⟩ := orthonormal_coneRadialUnit_equatorFrameS2 hh hr τ
      have hx_mem : x τ ∈ tangentSubspace (puncturedCone h) (coneCircle h r τ) :=
        Submodule.smul_mem _ L (Submodule.sub_mem _
          (Submodule.smul_mem _ _ hu1) (Submodule.smul_mem _ _ hu2))
      rw [mem_affineTangentSpace_iff]
      exact Submodule.sub_mem _ hx_mem
        (self_mem_tangentSubspace_puncturedCone hh (coneCircle_mem_puncturedCone hh hr τ))
    · rw [derivWithin_univ, (hdx τ).deriv, inner_smul_left, RCLike.conj_to_real]
      have hn_orth : ⟪coneNormalUnit h τ, v⟫_ℝ = 0 := by
        have htv := (mem_tangentSubspace_puncturedCone_iff hh
          (coneCircle_mem_puncturedCone hh hr τ) v).mp hv
        rw [coneCircle_def] at htv
        dsimp at htv
        have htv' : r * (Real.cos τ * v 0 + Real.sin τ * v 1 + h * v 2) = 0 := by
          have hne : h ≠ 0 := hh.ne'
          have hcalc : r * Real.cos τ * v 0 + r * Real.sin τ * v 1 - h ^ 2 * -(r / h) * v 2 =
              r * (Real.cos τ * v 0 + Real.sin τ * v 1 + h * v 2) := by
            field_simp [hne]; ring
          rwa [← hcalc]
        have hsum0 : Real.cos τ * v 0 + Real.sin τ * v 1 + h * v 2 = 0 :=
          (mul_eq_zero.mp htv').resolve_left hr.ne'
        rw [coneNormalUnit, inner_smul_left, RCLike.conj_to_real, mkConeVec,
          PiLp.inner_apply, Fin.sum_univ_three]
        dsimp
        simp only [RCLike.conj_to_real]
        calc
          (Real.sqrt (1 + h ^ 2))⁻¹ * (v 0 * Real.cos τ + v 1 * Real.sin τ + v 2 * h)
            = (Real.sqrt (1 + h ^ 2))⁻¹ *
                (Real.cos τ * v 0 + Real.sin τ * v 1 + h * v 2) := by ring
          _ = 0 := by rw [hsum0, mul_zero]
      rw [hn_orth, mul_zero]
  have hxs : x s = c_st := by
    have hst : angFreq * (s - t) = -(angFreq * (t - s)) := by ring
    ext i
    dsimp [x, c_st]
    rw [hst, Real.cos_neg, Real.sin_neg]
    ring
  have hxt : x t = coneCircle h r t := by
    have hx_simp : x t = L • coneRadialUnit h t := by
      dsimp [x]
      rw [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero]
    exact hx_simp.trans (slantRadius_mul_coneRadialUnit hh t)
  have hc_mem : c_st ∈ affineTangentSpace (puncturedCone h) (coneCircle h r) s :=
    hxs ▸ ((isRollingCurve_def _ _ _ x).mp hroll).2.1 s trivial
  have hrtm : rollingTangentMap (puncturedCone h) Set.univ (coneCircle h r) t s c_st =
      coneCircle h r t :=
    (eqOn_rollingCurve_of_isRollingCurve Set.ordConnected_univ hnt (Set.mem_univ s) hroll hxs
      (Set.mem_univ t)).trans hxt
  rw [traceCurve_def, ← hrtm]
  exact rollingTangentMap_symm_apply (isEmbeddedSubmanifold_puncturedCone hh 2)
    Set.ordConnected_univ hnt (contDiff_coneCircle h r 1).contDiffOn
    (fun τ _ ↦ coneCircle_mem_puncturedCone hh hr τ) (Set.mem_univ s) (Set.mem_univ t) hc_mem

/-- Norm formulation: for $h > 0$ and $r > 0$, the trace curve of `coneCircle h r` in $H_s$ lies at
constant positive Euclidean norm $r \sqrt{1 + h^{-2}} > 0$ from the cone tip $0 \in H_s$. -/
theorem norm_traceCurve_coneCircle {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (s t : ℝ) :
    ‖traceCurve (puncturedCone h) Set.univ (coneCircle h r) s t‖ =
        r * Real.sqrt (1 + h⁻¹ ^ 2) ∧
      0 < r * Real.sqrt (1 + h⁻¹ ^ 2) := by
  have hrad_pos : 0 < r * Real.sqrt (1 + h⁻¹ ^ 2) :=
    mul_pos hr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨?_, hrad_pos⟩
  obtain ⟨-, -, hu1_norm, hu2_norm, horth⟩ := orthonormal_coneRadialUnit_equatorFrameS2 hh hr s
  rw [traceCurve_coneCircle_eq hh hr s t, norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos]
  set θ : ℝ := h / Real.sqrt (1 + h ^ 2) * (t - s)
  set v : Euc3 := Real.cos θ • coneRadialUnit h s + Real.sin θ • equatorFrameS2 0 s
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1_norm, hu2_norm, horth]
    rw [real_inner_comm (coneRadialUnit h s) (equatorFrameS2 0 s), horth]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hv_norm : ‖v‖ = 1 :=
    (sq_eq_one_iff.mp hv_sq).resolve_right (by linarith [norm_nonneg v])
  rw [hv_norm, mul_one]

/-- Metric-distance formulation: for $h > 0$ and $r > 0$, the trace curve of `coneCircle h r` in
$H_s$ lies at constant positive Euclidean distance $r \sqrt{1 + h^{-2}} > 0$ from the cone tip
$0 \in H_s$. -/
theorem dist_traceCurve_coneCircle_zero {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (s t : ℝ) :
    dist (traceCurve (puncturedCone h) Set.univ (coneCircle h r) s t) 0 =
        r * Real.sqrt (1 + h⁻¹ ^ 2) ∧
      0 < r * Real.sqrt (1 + h⁻¹ ^ 2) := by
  rw [dist_zero_right]
  exact norm_traceCurve_coneCircle hh hr s t

end ConeRollingExample

end Papers.arxiv_2510_10247
