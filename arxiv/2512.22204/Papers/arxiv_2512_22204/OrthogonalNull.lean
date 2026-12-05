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

public import Papers.arxiv_2512_22204.Defs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Orthogonal Null Operators, and Cone Parametrization on $\mathbb{Q}_2^3$

Recalls and specializes Section 2 (Preliminaries, Equations (2.1)–(2.5), Definition 1, Lemma 1)
and Section 3 (Equations (3.1)–(3.11) and (3.17)–(3.21)) from Fatma Almaz and Bilal Tekyoldaş,
*Smarandache curves and their properties on null curves in lightlike cone space
$\mathbb{Q}_{2}^{3}$* (`arXiv:2512.22204v2`) on the canonical carriers of
`PaperLib.Geometry.PseudoRiemannian.LightlikeConeFrenet`.

## Formalization Notes (Source Repairs)

- **Lemma 1(i)**: `arXiv:2512.22204v1` wrote $\langle U, W \rangle = \langle U_{1i}^\perp,
  V_{1i}^\perp \rangle$ with $W$ in place of $V$ (fixed in `v2`); proved as
  $\langle U, V \rangle = \langle U_{1i}^\perp, V_{1i}^\perp \rangle$.
- **Equation (3.20)**: the printed $W = \langle \gamma_{14}^\perp, \gamma' \rangle^{-1}
  \gamma_{14}^{\prime\perp}$ omits the minus sign required for $\langle \gamma, W \rangle = +1$;
  the repaired field `transversalWOfParam` satisfies all nullity and duality equations.
- **Equation (3.21)**: the printed $\langle \gamma_{14}^\perp, \gamma' \rangle =
  2(1+m^2)\Omega_1$ has the opposite sign; the exact $E_2^4$ inner product equals
  $-2(1+m^2)(fg' - f'g)$.
-/

public section

namespace Papers.arxiv_2512_22204

/-! ### Section 2: $E_2^4$ Inner Product, Bilinear Form,
  and Natural Frenet Frame (Eqs. (2.1)–(2.5)) -/

theorem innerE24_comm (x y : Fin 4 → ℝ) : innerE24 x y = innerE24 y x :=
  PseudoEuclidean.signedInner_comm PseudoEuclidean.e42Sign x y

theorem innerE24_zero_left (y : Fin 4 → ℝ) : innerE24 0 y = 0 :=
  PseudoEuclidean.signedInner_zero_left PseudoEuclidean.e42Sign y

theorem innerE24_zero_right (x : Fin 4 → ℝ) : innerE24 x 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right PseudoEuclidean.e42Sign x

theorem innerE24_add_left (x y z : Fin 4 → ℝ) :
    innerE24 (x + y) z = innerE24 x z + innerE24 y z :=
  PseudoEuclidean.signedInner_add_left PseudoEuclidean.e42Sign x y z

theorem innerE24_add_right (x y z : Fin 4 → ℝ) :
    innerE24 x (y + z) = innerE24 x y + innerE24 x z :=
  PseudoEuclidean.signedInner_add_right PseudoEuclidean.e42Sign x y z

theorem innerE24_sub_left (x y z : Fin 4 → ℝ) :
    innerE24 (x - y) z = innerE24 x z - innerE24 y z :=
  PseudoEuclidean.signedInner_sub_left PseudoEuclidean.e42Sign x y z

theorem innerE24_sub_right (x y z : Fin 4 → ℝ) :
    innerE24 x (y - z) = innerE24 x y - innerE24 x z :=
  PseudoEuclidean.signedInner_sub_right PseudoEuclidean.e42Sign x y z

theorem innerE24_smul_left (c : ℝ) (x y : Fin 4 → ℝ) :
    innerE24 (c • x) y = c * innerE24 x y :=
  PseudoEuclidean.signedInner_smul_left PseudoEuclidean.e42Sign c x y

theorem innerE24_smul_right (c : ℝ) (x y : Fin 4 → ℝ) :
    innerE24 x (c • y) = c * innerE24 x y :=
  PseudoEuclidean.signedInner_smul_right PseudoEuclidean.e42Sign c x y

theorem innerE24_neg_left (x y : Fin 4 → ℝ) :
    innerE24 (-x) y = -innerE24 x y := by
  simpa using innerE24_smul_left (-1) x y

theorem innerE24_neg_right (x y : Fin 4 → ℝ) :
    innerE24 x (-y) = -innerE24 x y := by
  simpa using innerE24_smul_right (-1) x y

theorem bilinFormE24_apply (x y : Fin 4 → ℝ) : bilinFormE24 x y = innerE24 x y :=
  PseudoEuclidean.e42Bilin_eq_e42Inner x y

theorem quadraticFormE24_apply (x : Fin 4 → ℝ) : quadraticFormE24 x = innerE24 x x := by
  rw [PseudoEuclidean.e42QuadraticForm_apply, innerE24_apply]

theorem deriv_innerE24 {u v : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s => innerE24 (u s) (v s)) t =
      innerE24 (deriv u t) (v t) + innerE24 (u t) (deriv v t) :=
  PseudoEuclidean.deriv_e42Inner hu hv

theorem mem_standardLightlikeCone_of_frame (F : NaturalFrenetFrame) (t : ℝ) :
    F.γ t ∈ standardLightlikeCone :=
  F.mem_standardLightlikeCone t

/-- Equation (2.5a): $h(t) = \langle \gamma''(t), N(t) \rangle$. -/
theorem frenet_h_eq (F : NaturalFrenetFrame) (t : ℝ) :
    F.h t = innerE24 (deriv F.ξ t) (F.N t) :=
  F.h_eq t

/-- Equation (2.5b): $\kappa_1(t) = \langle \gamma''(t), W(t) \rangle$. -/
theorem frenet_kappa1_eq (F : NaturalFrenetFrame) (t : ℝ) :
    F.κ₁ t = innerE24 (deriv F.ξ t) (F.W t) :=
  F.kappa1_eq t

/-- Equation (2.5c): $\kappa_2(t) = \langle N'(t), W(t) \rangle$. -/
theorem frenet_kappa2_eq (F : NaturalFrenetFrame) (t : ℝ) :
    F.κ₂ t = innerE24 (deriv F.N t) (F.W t) :=
  F.kappa2_eq t

/-- Induced bilinear pairing in the natural Frenet frame $\{\gamma, \xi, N, W\}$. -/
theorem innerE24_frameCombo (F : NaturalFrenetFrame) (t a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    innerE24 (F.frameCombo t a₁ a₂ a₃ a₄) (F.frameCombo t b₁ b₂ b₃ b₄) =
      a₁ * b₄ + a₄ * b₁ + a₂ * b₃ + a₃ * b₂ :=
  F.e42Inner_frameCombo t a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄

/-- Induced quadratic norm $2(a_1 a_4 + a_2 a_3)$ in the natural Frenet frame. -/
theorem innerE24_frameCombo_self (F : NaturalFrenetFrame) (t a₁ a₂ a₃ a₄ : ℝ) :
    innerE24 (F.frameCombo t a₁ a₂ a₃ a₄) (F.frameCombo t a₁ a₂ a₃ a₄) =
      2 * (a₁ * a₄ + a₂ * a₃) :=
  F.e42Inner_frameCombo_self t a₁ a₂ a₃ a₄

/-- Linear independence of the natural Frenet frame. -/
theorem frameCombo_eq_zero_iff (F : NaturalFrenetFrame) (t a₁ a₂ a₃ a₄ : ℝ) :
    F.frameCombo t a₁ a₂ a₃ a₄ = 0 ↔ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 :=
  F.frameCombo_eq_zero_iff t a₁ a₂ a₃ a₄

/-- Differentiation of a rescaled Frenet-frame combination. -/
theorem deriv_normalized_frameCombo (F : NaturalFrenetFrame) {r a₁ a₂ a₃ a₄ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hr0 : r t ≠ 0)
    (ha₁ : DifferentiableAt ℝ a₁ t) (ha₂ : DifferentiableAt ℝ a₂ t)
    (ha₃ : DifferentiableAt ℝ a₃ t) (ha₄ : DifferentiableAt ℝ a₄ t) :
    deriv (fun s => (r s)⁻¹ • F.frameCombo s (a₁ s) (a₂ s) (a₃ s) (a₄ s)) t =
      (r t)⁻¹ • F.frameCombo t
        (deriv a₁ t + a₂ t * F.κ₁ t + a₃ t * F.κ₂ t - deriv r t / r t * a₁ t)
        (deriv a₂ t + a₁ t + a₂ t * F.h t - a₄ t * F.κ₂ t - deriv r t / r t * a₂ t)
        (deriv a₃ t - a₃ t * F.h t - a₄ t * F.κ₁ t - deriv r t / r t * a₃ t)
        (deriv a₄ t - a₃ t - deriv r t / r t * a₄ t) :=
  F.deriv_normalized_frameCombo hr hr0 ha₁ ha₂ ha₃ ha₄

theorem exampleFrenetFrame_h (t : ℝ) : exampleFrenetFrame.h t = 2 :=
  PseudoEuclidean.exampleNullConeFrenetFrame_h t

theorem exampleFrenetFrame_kappa1 (t : ℝ) : exampleFrenetFrame.κ₁ t = -1 :=
  PseudoEuclidean.exampleNullConeFrenetFrame_kappa1 t

theorem exampleFrenetFrame_kappa2 (t : ℝ) : exampleFrenetFrame.κ₂ t = Real.exp (-2 * t) :=
  PseudoEuclidean.exampleNullConeFrenetFrame_kappa2 t

theorem exampleFrenetFrame_curvatures_ne_zero (t : ℝ) :
    exampleFrenetFrame.h t ≠ 0 ∧ exampleFrenetFrame.κ₁ t ≠ 0 ∧
      exampleFrenetFrame.κ₂ t ≠ 0 :=
  PseudoEuclidean.exampleNullConeFrenetFrame_curvatures_ne_zero t

/-! ### Section 2: Orthogonal Null Operators (Definition 1, Lemma 1) -/

theorem innerE24_orthoNull13_self (v : Fin 4 → ℝ) :
    innerE24 (orthoNull13 v) (orthoNull13 v) = innerE24 v v :=
  PseudoEuclidean.e42Inner_orthoNull13 v v

theorem innerE24_orthoNull14_self (v : Fin 4 → ℝ) :
    innerE24 (orthoNull14 v) (orthoNull14 v) = innerE24 v v :=
  PseudoEuclidean.e42Inner_orthoNull14 v v

theorem innerE24_self_orthoNull13 (v : Fin 4 → ℝ) :
    innerE24 v (orthoNull13 v) = 0 :=
  PseudoEuclidean.e42Inner_self_orthoNull13 v

theorem innerE24_self_orthoNull14 (v : Fin 4 → ℝ) :
    innerE24 v (orthoNull14 v) = 0 :=
  PseudoEuclidean.e42Inner_self_orthoNull14 v

theorem isNullVec_orthoNull13 {v : Fin 4 → ℝ} (hv : IsNullVec v) :
    IsNullVec (orthoNull13 v) :=
  (PseudoEuclidean.isNullVec_orthoNull13 v).mpr hv

theorem isNullVec_orthoNull14 {v : Fin 4 → ℝ} (hv : IsNullVec v) :
    IsNullVec (orthoNull14 v) :=
  (PseudoEuclidean.isNullVec_orthoNull14 v).mpr hv

/-- Lemma 1(i) for $V_{13}^\perp$ (repaired $W \to V$):
$\langle U_{13}^\perp, V_{13}^\perp \rangle = \langle U, V \rangle$. -/
theorem innerE24_orthoNull13 (u v : Fin 4 → ℝ) :
    innerE24 (orthoNull13 u) (orthoNull13 v) = innerE24 u v :=
  PseudoEuclidean.e42Inner_orthoNull13 u v

/-- Lemma 1(i) for $V_{14}^\perp$ (repaired $W \to V$):
$\langle U_{14}^\perp, V_{14}^\perp \rangle = \langle U, V \rangle$. -/
theorem innerE24_orthoNull14 (u v : Fin 4 → ℝ) :
    innerE24 (orthoNull14 u) (orthoNull14 v) = innerE24 u v :=
  PseudoEuclidean.e42Inner_orthoNull14 u v

/-- Lemma 1(ii) for $V_{13}^\perp$:
$\langle U, V_{13}^\perp \rangle = -\langle U_{13}^\perp, V \rangle$. -/
theorem innerE24_orthoNull13_skew (u v : Fin 4 → ℝ) :
    innerE24 u (orthoNull13 v) = -innerE24 (orthoNull13 u) v := by
  linarith [PseudoEuclidean.e42Inner_orthoNull13_skew u v]

/-- Lemma 1(ii) for $V_{14}^\perp$:
$\langle U, V_{14}^\perp \rangle = -\langle U_{14}^\perp, V \rangle$. -/
theorem innerE24_orthoNull14_skew (u v : Fin 4 → ℝ) :
    innerE24 u (orthoNull14 v) = -innerE24 (orthoNull14 u) v := by
  linarith [PseudoEuclidean.e42Inner_orthoNull14_skew u v]

theorem deriv_orthoNull13 {u : ℝ → Fin 4 → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    deriv (fun s => orthoNull13 (u s)) t = orthoNull13 (deriv u t) :=
  PseudoEuclidean.deriv_orthoNull13 hu

theorem deriv_orthoNull14 {u : ℝ → Fin 4 → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    deriv (fun s => orthoNull14 (u s)) t = orthoNull14 (deriv u t) :=
  PseudoEuclidean.deriv_orthoNull14 hu

/-! ### Section 3: Cone Coordinate Parametrization and Transversal Fields (Eqs. (3.1)–(3.11),
  (3.17)–(3.21)) -/

/-- Equation (3.5): every point of `coneCurveParam f g m t` lies on $\mathbb{Q}_2^3$. -/
theorem isNullVec_coneCurveParam (f g m : ℝ → ℝ) (t : ℝ) :
    IsNullVec (coneCurveParam f g m t) :=
  PseudoEuclidean.isNullVec_coneCurveParam f g m t

/-- Recovery of Equation (3.5) from Equations (3.1)–(3.4) when $x_2 + x_4 \neq 0$. -/
theorem eq_coneCurveParam_of_isNullVec {x : Fin 4 → ℝ} (hx : IsNullVec x)
    (h24 : x 1 + x 3 ≠ 0) :
    let f : ℝ := (x 0 + x 2) / 2
    let g : ℝ := (x 1 + x 3) / 2
    let m : ℝ := (x 0 - x 2) / (x 1 + x 3)
    x = ![f + m * g, g - m * f, f - m * g, g + m * f] := by
  intro f g m
  have hnull : x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 = 0 := by
    rw [isNullVec_iff, innerE24_apply] at hx
    linarith [sq (x 0), sq (x 1), sq (x 2), sq (x 3)]
  have hdiff : x 3 - x 1 = m * (x 0 + x 2) := by
    dsimp [m]
    field_simp [h24]
    linarith [show (x 0 - x 2) * (x 0 + x 2) = (x 3 - x 1) * (x 1 + x 3) by linarith]
  ext i
  fin_cases i
  · dsimp [f, g, m]; field_simp [h24]; ring
  · dsimp [f, g]; linarith
  · dsimp [f, g, m]; field_simp [h24]; ring
  · dsimp [f, g]; linarith

/-- General local recovery of `coneCurveParam` away from $x_1 + x_3 = x_2 + x_4 = 0$. -/
theorem exists_coneCurveParam_of_isNullVec {γ : ℝ → Fin 4 → ℝ}
    (hnull : ∀ t, IsNullVec (γ t))
    (hne : ∀ t, γ t 0 + γ t 2 ≠ 0 ∨ γ t 1 + γ t 3 ≠ 0) :
    ∃ f g m : ℝ → ℝ, ∀ t, γ t = coneCurveParam f g m t :=
  PseudoEuclidean.eq_coneCurveParam_of_isNullVec hnull hne

theorem deriv_coneCurveParam {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t) :
    deriv (coneCurveParam f g m) t =
      ![deriv f t + deriv m t * g t + m t * deriv g t,
        deriv g t - deriv m t * f t - m t * deriv f t,
        deriv f t - deriv m t * g t - m t * deriv g t,
        deriv g t + deriv m t * f t + m t * deriv f t] :=
  PseudoEuclidean.deriv_coneCurveParam hf hg hm

/-- Equations (3.7)–(3.11): squared velocity norm $-4 m' (f g' - f' g)$. -/
theorem innerE24_deriv_coneCurveParam {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t) :
    innerE24 (deriv (coneCurveParam f g m) t) (deriv (coneCurveParam f g m) t) =
      -4 * deriv m t * (f t * deriv g t - deriv f t * g t) :=
  PseudoEuclidean.e42Inner_deriv_coneCurveParam hf hg hm

/-- Equation (3.11): null velocity with $\Omega = f g' - f' g \neq 0$ forces $m'(t) = 0$. -/
theorem deriv_m_eq_zero_of_null_velocity {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t)
    (hnull : IsNullVec (deriv (coneCurveParam f g m) t))
    (hΩ : f t * deriv g t - deriv f t * g t ≠ 0) :
    deriv m t = 0 :=
  PseudoEuclidean.deriv_m_eq_zero_of_null_velocity hf hg hm hnull hΩ

/-- Equation (3.17): $V_{13}^\perp(\gamma)$ for constant $m$. -/
theorem orthoNull13_coneCurveConstM (f g : ℝ → ℝ) (m t : ℝ) :
    orthoNull13 (coneCurveConstM f g m t) = coneCurveConstM g (-f) m t :=
  PseudoEuclidean.orthoNull13_coneCurveConstM f g m t

/-- Equation (3.18): $V_{14}^\perp(\gamma)$ for constant $m$. -/
theorem orthoNull14_coneCurveConstM (f g : ℝ → ℝ) (m t : ℝ) :
    orthoNull14 (coneCurveConstM f g m t) =
      ![g t - m * f t, -f t - m * g t, -g t - m * f t, f t - m * g t] :=
  PseudoEuclidean.orthoNull14_coneCurveConstM f g m t

/-- Equation (3.19): velocity $\gamma'$ for constant $m$. -/
theorem deriv_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (coneCurveConstM f g m) t = coneCurveConstM (deriv f) (deriv g) m t :=
  PseudoEuclidean.deriv_coneCurveConstM m hf hg

/-- Repaired Equation (3.21): $\langle \gamma_{14}^\perp, \gamma' \rangle_{E_2^4} =
-2(1 + m^2)(f g' - f' g)$. -/
theorem innerE24_orthoNull14_deriv_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    innerE24 (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t) =
      -2 * (1 + m ^ 2) * (f t * deriv g t - deriv f t * g t) :=
  PseudoEuclidean.e42Inner_orthoNull14_deriv_coneCurveConstM m hf hg

theorem isNullVec_transversalNOfParam (f g : ℝ → ℝ) (m t : ℝ) :
    IsNullVec (transversalNOfParam f g m t) :=
  PseudoEuclidean.isNullVec_transversalNOfParam f g m t

theorem isNullVec_transversalWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    IsNullVec (transversalWOfParam f g m t) :=
  PseudoEuclidean.isNullVec_transversalWOfParam m hf hg

theorem innerE24_self_transversalNOfParam (f g : ℝ → ℝ) (m t : ℝ) :
    innerE24 (coneCurveConstM f g m t) (transversalNOfParam f g m t) = 0 :=
  PseudoEuclidean.e42Inner_self_transversalNOfParam f g m t

theorem innerE24_deriv_transversalNOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hreg : f t * deriv g t - deriv f t * g t ≠ 0) :
    innerE24 (deriv (coneCurveConstM f g m) t) (transversalNOfParam f g m t) = 1 :=
  PseudoEuclidean.e42Inner_deriv_transversalNOfParam m hf hg hreg

theorem innerE24_self_transversalWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hreg : f t * deriv g t - deriv f t * g t ≠ 0) :
    innerE24 (coneCurveConstM f g m t) (transversalWOfParam f g m t) = 1 :=
  PseudoEuclidean.e42Inner_self_transversalWOfParam m hf hg hreg

theorem innerE24_deriv_transversalWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    innerE24 (deriv (coneCurveConstM f g m) t) (transversalWOfParam f g m t) = 0 :=
  PseudoEuclidean.e42Inner_deriv_transversalWOfParam m hf hg

theorem innerE24_transversalNWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    innerE24 (transversalNOfParam f g m t) (transversalWOfParam f g m t) = 0 :=
  PseudoEuclidean.e42Inner_transversalNWOfParam m hf hg

/-! ### Shared Calculus Helpers -/

theorem deriv_fin4 {u : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s => u s i) (v i) t) : deriv u t = v := by
  refine HasDerivAt.deriv ?_
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt u (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.toSpanSingleton ℝ (v i)) t :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  convert hpi using 1; ext c; simp

theorem deriv_inv_scale_fin4 {c : ℝ} (hc : c ≠ 0) {Ω : ℝ → ℝ} {h : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hΩ : DifferentiableAt ℝ Ω t) (hΩ0 : Ω t ≠ 0)
    (hh : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => h s i) t) :
    deriv (fun s => (1 / (c * Ω s)) • h s) t =
      fun i => (deriv (fun s => h s i) t * Ω t - h t i * deriv Ω t) / (c * Ω t ^ 2) := by
  have hden : c * Ω t ≠ 0 := mul_ne_zero hc hΩ0
  have hsc : HasDerivAt (fun s => 1 / (c * Ω s)) (-(c * deriv Ω t) / (c * Ω t) ^ 2) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).div (hΩ.hasDerivAt.const_mul c) hden
    convert h1 using 1; ring
  refine deriv_fin4 fun i => ?_
  convert hsc.mul (hh i).hasDerivAt using 1
  field_simp [hc, hΩ0]; ring

theorem sinh_add_cosh_ne_zero (x : ℝ) : Real.sinh x + Real.cosh x ≠ 0 := by
  have h : Real.sinh x + Real.cosh x = Real.exp x := by rw [Real.sinh_eq, Real.cosh_eq]; ring
  rw [h]; exact Real.exp_ne_zero x

end Papers.arxiv_2512_22204
