module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Bilal Tekyoldaş, "Smarandache
   curves and their properties on null curves in lightlike cone space $\mathbb{Q}_{2}^{3}$",
   arXiv:2512.22204 (v2), https://arxiv.org/abs/2512.22204. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.LightlikeConeFrenet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shared Definitions and Canonical Carrier Recalls for `arXiv:2512.22204v2`

Recalls canonical neutral pseudo-Euclidean $E_2^4$ geometry, lightlike cones $\mathbb{Q}_2^3(c)$,
natural null Frenet frames, orthogonal null operators $V_{13}^\perp$ and $V_{14}^\perp$, and cone
coordinate parametrizations from `PaperLib.Geometry.PseudoRiemannian.LightlikeConeFrenet`, and
defines the general Smarandache curve predicate (Section 3, Definition 1) together with the seven
Smarandache curve families $\gamma_{\gamma W}, \gamma_{\xi N}, \gamma_{WN}, \gamma_{\gamma\zeta N},
\gamma_{\xi NW}, \gamma_{\gamma\xi W}, \gamma_{\gamma\xi NW}$ (Definitions 2–8).
-/

public section

namespace Papers.arxiv_2512_22204

/-! ### Canonical $E_2^4$, Lightlike Cone, and Null Frenet Frame Carriers -/

/-- Pseudo-Euclidean inner product of signature $(2,2)$ on $E_2^4 \cong \mathbb{R}^4$
(Eq. (2.1)). -/
abbrev innerE24 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ :=
  PseudoEuclidean.e42Inner

/-- Canonical bilinear form of signature $(2,2)$ on $E_2^4$. -/
abbrev bilinFormE24 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  PseudoEuclidean.e42Bilin

/-- Canonical quadratic form $Q(x) = \langle x, x \rangle_{E_2^4}$ of signature $(2,2)$. -/
abbrev quadraticFormE24 : QuadraticForm ℝ (Fin 4 → ℝ) :=
  PseudoEuclidean.e42QuadraticForm

/-- Null (lightlike) vector predicate in $E_2^4$. -/
abbrev IsNullVec : (Fin 4 → ℝ) → Prop :=
  TauCeti.Manifold.IsNullVec PseudoEuclidean.e42Bilin

/-- Spacelike vector predicate in $E_2^4$. -/
abbrev IsSpacelikeVec : (Fin 4 → ℝ) → Prop :=
  TauCeti.Manifold.IsSpacelikeVec PseudoEuclidean.e42Bilin

/-- Timelike vector predicate in $E_2^4$. -/
abbrev IsTimelikeVec : (Fin 4 → ℝ) → Prop :=
  TauCeti.Manifold.IsTimelikeVec PseudoEuclidean.e42Bilin

/-- Lightlike cone $\mathbb{Q}_2^3(c) \subset E_2^4$ centered at $c$ (Eq. (2.2)). -/
abbrev lightlikeCone : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) :=
  PseudoEuclidean.bilinLightlikeCone PseudoEuclidean.e42Bilin

/-- Standard lightlike cone $\mathbb{Q}_2^3 = \mathbb{Q}_2^3(0) \subset E_2^4$. -/
abbrev standardLightlikeCone : Set (Fin 4 → ℝ) :=
  PseudoEuclidean.standardBilinLightlikeCone PseudoEuclidean.e42Bilin

theorem innerE24_apply (x y : Fin 4 → ℝ) :
    innerE24 x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3 :=
  PseudoEuclidean.e42Inner_apply x y

theorem isNullVec_iff (v : Fin 4 → ℝ) : IsNullVec v ↔ innerE24 v v = 0 := by
  exact (TauCeti.Manifold.isNullVec_iff PseudoEuclidean.e42Bilin v).trans
    (by rw [PseudoEuclidean.e42Bilin_eq_e42Inner])

theorem isSpacelikeVec_iff (v : Fin 4 → ℝ) : IsSpacelikeVec v ↔ 0 < innerE24 v v := by
  exact (TauCeti.Manifold.isSpacelikeVec_iff PseudoEuclidean.e42Bilin v).trans
    (by rw [PseudoEuclidean.e42Bilin_eq_e42Inner])

theorem isTimelikeVec_iff (v : Fin 4 → ℝ) : IsTimelikeVec v ↔ innerE24 v v < 0 := by
  exact (TauCeti.Manifold.isTimelikeVec_iff PseudoEuclidean.e42Bilin v).trans
    (by rw [PseudoEuclidean.e42Bilin_eq_e42Inner])

theorem mem_lightlikeCone_iff (c x : Fin 4 → ℝ) :
    x ∈ lightlikeCone c ↔ innerE24 (x - c) (x - c) = 0 := by
  rw [PseudoEuclidean.mem_bilinLightlikeCone_iff, TauCeti.Manifold.isNullVec_iff,
    PseudoEuclidean.e42Bilin_eq_e42Inner]

theorem mem_standardLightlikeCone_iff (x : Fin 4 → ℝ) :
    x ∈ standardLightlikeCone ↔ innerE24 x x = 0 := by
  rw [PseudoEuclidean.mem_standardBilinLightlikeCone_iff, TauCeti.Manifold.isNullVec_iff,
    PseudoEuclidean.e42Bilin_eq_e42Inner]

/-- Natural Frenet frame $\{\gamma, \xi, N, W\}$ along a null curve in $\mathbb{Q}_2^3$
(Eqs. (2.3a)–(2.5)). -/
abbrev NaturalFrenetFrame : Type :=
  PseudoEuclidean.LightlikeConeNullFrenetFrame

/-- Orthogonal null operator $V_{13}^\perp(v) = (v_2, -v_1, v_4, -v_3)$ (Section 2, Def. 1). -/
abbrev orthoNull13 : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  PseudoEuclidean.orthoNull13

/-- Orthogonal null operator $V_{14}^\perp(v) = (v_2, -v_1, -v_4, v_3)$ (Section 2, Def. 1). -/
abbrev orthoNull14 : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  PseudoEuclidean.orthoNull14

/-- Cone coordinate parametrization $(f + mg, g - mf, f - mg, g + mf)$ (Eq. (3.5)). -/
abbrev coneCurveParam : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Fin 4 → ℝ :=
  PseudoEuclidean.coneCurveParam

/-- Constant-slope cone coordinate parametrization (Eq. (3.5) with $m = \mathrm{const}$). -/
abbrev coneCurveConstM : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Fin 4 → ℝ :=
  PseudoEuclidean.coneCurveConstM

/-- Transversal null field $N$ from $\gamma_{14}^\perp$ (Eq. (3.20)). -/
noncomputable abbrev transversalNOfParam : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Fin 4 → ℝ :=
  PseudoEuclidean.transversalNOfParam

/-- Transversal null field $W$ from $(\gamma_{14}^\perp)'$ (Eq. (3.20)). -/
noncomputable abbrev transversalWOfParam : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Fin 4 → ℝ :=
  PseudoEuclidean.transversalWOfParam

/-- First Witt basis vector of $E_2^4$. -/
noncomputable abbrev wittBasisE1 : Fin 4 → ℝ := PseudoEuclidean.wittBasisE1

/-- Second Witt basis vector of $E_2^4$. -/
noncomputable abbrev wittBasisE2 : Fin 4 → ℝ := PseudoEuclidean.wittBasisE2

/-- Third Witt basis vector of $E_2^4$. -/
noncomputable abbrev wittBasisE3 : Fin 4 → ℝ := PseudoEuclidean.wittBasisE3

/-- Fourth Witt basis vector of $E_2^4$. -/
noncomputable abbrev wittBasisE4 : Fin 4 → ℝ := PseudoEuclidean.wittBasisE4

/-- Vector expansion in the Witt basis of $E_2^4$. -/
noncomputable abbrev wittVec : ℝ → ℝ → ℝ → ℝ → Fin 4 → ℝ := PseudoEuclidean.wittVec

/-- Explicit non-degenerate `NaturalFrenetFrame` witness with $h = 2$, $\kappa_1 = -1$,
$\kappa_2(t) = e^{-2t}$ everywhere nonzero. -/
noncomputable abbrev exampleFrenetFrame : NaturalFrenetFrame :=
  PseudoEuclidean.exampleNullConeFrenetFrame

/-! ### General Smarandache Curve Predicate and Frame-Coordinate Quadratic Form -/

/-- Section 3, Definition 1: a curve $\sigma(t) = \sum_{i=1}^4 \alpha_i(t) E_i(t)$ formed from the
natural Frenet frame vectors $\{\gamma, \xi, N, W\}$ of a null curve in $\mathbb{Q}_2^3$ is a
Smarandache curve in $\mathbb{Q}_2^3$ when $\sigma$ is a differentiable null curve lying on
$\mathbb{Q}_2^3$. -/
def IsSmarandacheCurve (F : NaturalFrenetFrame) (α₁ α₂ α₃ α₄ : ℝ → ℝ) : Prop :=
  let σ : ℝ → Fin 4 → ℝ := fun t => F.frameCombo t (α₁ t) (α₂ t) (α₃ t) (α₄ t)
  (∀ t, σ t ∈ standardLightlikeCone) ∧ Differentiable ℝ σ ∧ (∀ t, IsNullVec (deriv σ t))

@[simp]
theorem isSmarandacheCurve_iff (F : NaturalFrenetFrame) (α₁ α₂ α₃ α₄ : ℝ → ℝ) :
    IsSmarandacheCurve F α₁ α₂ α₃ α₄ ↔
      (∀ t, F.frameCombo t (α₁ t) (α₂ t) (α₃ t) (α₄ t) ∈ standardLightlikeCone) ∧
      Differentiable ℝ (fun t => F.frameCombo t (α₁ t) (α₂ t) (α₃ t) (α₄ t)) ∧
      (∀ t, IsNullVec (deriv (fun s => F.frameCombo s (α₁ s) (α₂ s) (α₃ s) (α₄ s)) t)) :=
  Iff.rfl

/-- Signature-$(2,2)$ coordinate quadratic form $-a_1^2 - a_2^2 + a_3^2 + a_4^2$ applied in
`arXiv:2512.22204v2` to Frenet-frame coordinate tuples $(a_1, a_2, a_3, a_4)$. -/
@[expose] def frameCoordNormSq (a₁ a₂ a₃ a₄ : ℝ) : ℝ :=
  -(a₁ ^ 2) - a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2

@[simp]
theorem frameCoordNormSq_apply (a₁ a₂ a₃ a₄ : ℝ) :
    frameCoordNormSq a₁ a₂ a₃ a₄ = -(a₁ ^ 2) - a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 := rfl

/-! ### The Seven Smarandache Curve Families (Section 3, Definitions 2–8) -/

/-- Definition 2 / Eq. (3.12): $\gamma_{\gamma W}(t) = \sinh\psi_1(t)\,\gamma(t) +
\cosh\psi_1(t)\,W(t)$. -/
noncomputable def smarandacheGW (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  Real.sinh (ψ₁ t) • F.γ t + Real.cosh (ψ₁ t) • F.W t

@[simp]
theorem smarandacheGW_eq_frameCombo (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    smarandacheGW F ψ₁ t = F.frameCombo t (Real.sinh (ψ₁ t)) 0 0 (Real.cosh (ψ₁ t)) := by
  simp [smarandacheGW, PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_def]

/-- Definition 3 / Eq. (3.24): $\gamma_{\xi N}(t) = \sinh\psi_2(t)\,\xi(t) +
\cosh\psi_2(t)\,N(t)$. -/
noncomputable def smarandacheXiN (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  Real.sinh (ψ₂ t) • F.ξ t + Real.cosh (ψ₂ t) • F.N t

@[simp]
theorem smarandacheXiN_eq_frameCombo (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    smarandacheXiN F ψ₂ t = F.frameCombo t 0 (Real.sinh (ψ₂ t)) (Real.cosh (ψ₂ t)) 0 := by
  simp [smarandacheXiN, PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_def]

/-- Definition 4 / Eq. (3.32): $\gamma_{WN}(t) = \sin\psi_3(t)\,N(t) +
\cos\psi_3(t)\,W(t)$. -/
noncomputable def smarandacheWN (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  Real.sin (ψ₃ t) • F.N t + Real.cos (ψ₃ t) • F.W t

@[simp]
theorem smarandacheWN_eq_frameCombo (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    smarandacheWN F ψ₃ t = F.frameCombo t 0 0 (Real.sin (ψ₃ t)) (Real.cos (ψ₃ t)) := by
  simp [smarandacheWN, PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_def]

/-- Definition 5 / Eq. (3.40): $\gamma_{\gamma\zeta N}(t) = \frac{1}{\sinh\Phi_2(t)}
(\sin\Phi_1(t)\,\gamma(t) + \cos\Phi_1(t)\,\xi(t) + \cosh\Phi_2(t)\,N(t))$. -/
noncomputable def smarandacheGZetaN (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  (1 / Real.sinh (Φ₂ t)) •
    (Real.sin (Φ₁ t) • F.γ t + Real.cos (Φ₁ t) • F.ξ t + Real.cosh (Φ₂ t) • F.N t)

@[simp]
theorem smarandacheGZetaN_eq_frameCombo (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    smarandacheGZetaN F Φ₁ Φ₂ t =
      F.frameCombo t (Real.sin (Φ₁ t) / Real.sinh (Φ₂ t))
        (Real.cos (Φ₁ t) / Real.sinh (Φ₂ t)) (Real.cosh (Φ₂ t) / Real.sinh (Φ₂ t)) 0 := by
  ext i
  simp [smarandacheGZetaN]
  ring

/-- Definition 6 / Eq. (3.52): $\gamma_{\xi NW}(t) = \frac{1}{\sqrt{2}}
(\sinh\Phi_3(t)\,\xi(t) + N(t) + \cosh\Phi_3(t)\,W(t))$. -/
noncomputable def smarandacheXiNW (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  (1 / Real.sqrt 2) • (Real.sinh (Φ₃ t) • F.ξ t + F.N t + Real.cosh (Φ₃ t) • F.W t)

@[simp]
theorem smarandacheXiNW_eq_frameCombo (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    smarandacheXiNW F Φ₃ t =
      F.frameCombo t 0 (Real.sinh (Φ₃ t) / Real.sqrt 2) (1 / Real.sqrt 2)
        (Real.cosh (Φ₃ t) / Real.sqrt 2) := by
  ext i
  simp [smarandacheXiNW]
  ring

/-- Definition 7 / Eq. (3.62): $\gamma_{\gamma\xi W}(t) = \sinh\omega_1(t)\sin\omega_2(t)\,
\gamma(t) + \sinh\omega_1(t)\cos\omega_2(t)\,\xi(t) + \cosh\omega_1(t)\,W(t)$. -/
noncomputable def smarandacheGXiW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  (Real.sinh (ω₁ t) * Real.sin (ω₂ t)) • F.γ t +
    (Real.sinh (ω₁ t) * Real.cos (ω₂ t)) • F.ξ t +
    Real.cosh (ω₁ t) • F.W t

@[simp]
theorem smarandacheGXiW_eq_frameCombo (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    smarandacheGXiW F ω₁ ω₂ t =
      F.frameCombo t (Real.sinh (ω₁ t) * Real.sin (ω₂ t))
        (Real.sinh (ω₁ t) * Real.cos (ω₂ t)) 0 (Real.cosh (ω₁ t)) := by
  simp [smarandacheGXiW, PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_def]

/-- Definition 8 / Eq. (3.72): $\gamma_{\gamma\xi NW}(t) = \frac{1}{\sqrt{2}}
(\sinh\omega_1(t)\,\gamma(t) + \sinh\omega_2(t)\,\xi(t) + \cosh\omega_2(t)\,N(t) +
\cosh\omega_1(t)\,W(t))$. -/
noncomputable def smarandacheGXiNW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  (1 / Real.sqrt 2) •
    (Real.sinh (ω₁ t) • F.γ t + Real.sinh (ω₂ t) • F.ξ t +
     Real.cosh (ω₂ t) • F.N t + Real.cosh (ω₁ t) • F.W t)

@[simp]
theorem smarandacheGXiNW_eq_frameCombo (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    smarandacheGXiNW F ω₁ ω₂ t =
      F.frameCombo t
        (Real.sinh (ω₁ t) / Real.sqrt 2) (Real.sinh (ω₂ t) / Real.sqrt 2)
        (Real.cosh (ω₂ t) / Real.sqrt 2) (Real.cosh (ω₁ t) / Real.sqrt 2) := by
  ext i
  simp [smarandacheGXiNW]
  ring

end Papers.arxiv_2512_22204
