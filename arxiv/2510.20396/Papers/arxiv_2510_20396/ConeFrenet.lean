module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Handan Oztekin, "A review on
   the Vn-slant helices in lightlike cone Qn+1 En+2", arXiv:2510.20396,
   https://arxiv.org/abs/2510.20396. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20396.Defs

/-!
# Cone Frenet Formulas Along Curves in the Lightlike Cone

This module builds on the canonical pseudo-Riemannian carriers in
`PaperLib.Geometry.PseudoRiemannian.ConeFrenet` (re-exported via
`Papers.arxiv_2510_20396.Defs`) to formalize the differential calculus of curves in the lightlike
cone $\mathbb{Q}^{n+1} \subset E_1^{n+2}$ and their asymptotic orthonormal Frenet frame
$\{x(s), V_1(s), \dots, V_n(s), y(s)\}$ from Section 2 of Almaz and Öztekin (`arXiv:2510.20396v1`),
under standard Lean axioms.

## Main declarations

* `hasDerivAt_lorentzInner_right`, `hasDerivAt_lorentzInner_left`,
  `deriv_lorentzInner_right`, `deriv_lorentzInner_left`, `hasDerivAt_lorentzInner`:
  `DifferentiableAt`-based differentiation of Lorentzian inner products along curves in $E_1^{n+2}$.
* `isSpacelike_deriv_of_mem_lightlikeCone`, `coneFrenet_isSpacelike_deriv_x`:
  orthogonality $\langle \varkappa, d\varkappa \rangle = 0$ and spacelikeness of the velocity
  vector of a regular curve on $\mathbb{Q}^{n+1}$ (Section 2, lines 292–294).
* `coneFrenet_x_mem_lightlikeCone`, `coneFrenet_unit_speed`, `coneFrenet_isNull_x`,
  `coneFrenet_isNull_y`, `coneFrenet_isSpacelike_V`: causal and unit-speed properties of a
  `LightlikeConeFrenetCurve`.
* `coneFrenet_deriv_x_inner_V_first`, `coneFrenet_deriv_y_inner_V`: metric compatibility of the
  cone Frenet equations.
* `coneFrenet_deriv_inner_W_x`, `coneFrenet_deriv_inner_W_y`,
  `coneFrenet_deriv_inner_W_V_first`, `coneFrenet_deriv_inner_W_V_mid`,
  `coneFrenet_deriv_inner_W_V_last`, `exists_lightlikeConeFrenetCurve`: ambient constant-vector
  pairings and non-vacuity witness.

## Source correspondence

* Section 2, lines 292–349, eqs. (2.2)–(2.3): regular curves on $\mathbb{Q}^{n+1}$, spacelike
  velocity vector, cone curvature functions $\kappa_1, \dots, \kappa_n, \tau_1, \dots, \tau_{n-1}$,
  and cone Frenet formulas (`arXiv:2510.20396v1`).

## Formalization notes

* In the unnumbered display line for $V_{n-1}'(s)$ immediately following eq. (2.2) (line 329),
  the source contains a typographical slip $\kappa_{i-1}(s)$ for $\kappa_{n-1}(s)$; eq. (2.2)
  itself has the intended index $\kappa_i(s)$, which is formalized directly.
-/

public section

namespace Papers.arxiv_2510_20396

/-! ### 1. Lorentzian Inner-Product Differentiation -/

/-- Differentiating $\langle W, f(t) \rangle$ with respect to $t$ for a constant vector
$W \in E_1^{n+2}$. -/
theorem hasDerivAt_lorentzInner_right {n : ℕ} (W : Fin (n + 2) → ℝ)
    {f : ℝ → (Fin (n + 2) → ℝ)} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    HasDerivAt (fun t ↦ lorentzInner n W (f t)) (lorentzInner n W (deriv f s)) s :=
  PseudoEuclidean.hasDerivAt_lorentzInner_right n W hf.hasDerivAt

/-- Differentiating $\langle f(t), W \rangle$ with respect to $t$ for a constant vector
$W \in E_1^{n+2}$. -/
theorem hasDerivAt_lorentzInner_left {n : ℕ} {f : ℝ → (Fin (n + 2) → ℝ)}
    (W : Fin (n + 2) → ℝ) {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    HasDerivAt (fun t ↦ lorentzInner n (f t) W) (lorentzInner n (deriv f s) W) s :=
  PseudoEuclidean.hasDerivAt_lorentzInner_left n W hf.hasDerivAt

/-- Derivative of $t \mapsto \langle W, f(t) \rangle$ for a constant vector $W \in E_1^{n+2}$. -/
theorem deriv_lorentzInner_right {n : ℕ} (W : Fin (n + 2) → ℝ)
    {f : ℝ → (Fin (n + 2) → ℝ)} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    deriv (fun t ↦ lorentzInner n W (f t)) s = lorentzInner n W (deriv f s) :=
  PseudoEuclidean.deriv_lorentzInner_right n W hf

/-- Derivative of $t \mapsto \langle f(t), W \rangle$ for a constant vector $W \in E_1^{n+2}$. -/
theorem deriv_lorentzInner_left {n : ℕ} {f : ℝ → (Fin (n + 2) → ℝ)}
    (W : Fin (n + 2) → ℝ) {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    deriv (fun t ↦ lorentzInner n (f t) W) s = lorentzInner n (deriv f s) W :=
  PseudoEuclidean.deriv_lorentzInner_left n W hf

/-- Product rule for the Lorentzian inner product $\langle f(t), g(t) \rangle$ of two curves in
$E_1^{n+2}$. -/
theorem hasDerivAt_lorentzInner {n : ℕ} {f g : ℝ → (Fin (n + 2) → ℝ)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    HasDerivAt (fun t ↦ lorentzInner n (f t) (g t))
      (lorentzInner n (deriv f s) (g s) + lorentzInner n (f s) (deriv g s)) s :=
  PseudoEuclidean.hasDerivAt_lorentzInner n hf.hasDerivAt hg.hasDerivAt

/-! ### 2. Regular Curves on $\mathbb{Q}^{n+1}$ Have Spacelike Velocity -/

/-- For a differentiable curve $\gamma$ locally lying on the lightlike cone $\mathbb{Q}^{n+1}$
with $\gamma(s) \ne 0$ and $\gamma'(s)$ not collinear with $\gamma(s)$, differentiating
$\langle \gamma, \gamma \rangle = 0$ gives $\langle \gamma(s), \gamma'(s) \rangle = 0$ and hence
$\gamma'(s)$ is spacelike (Section 2, lines 292–294). -/
theorem isSpacelike_deriv_of_mem_lightlikeCone {n : ℕ} {γ : ℝ → Fin (n + 2) → ℝ} {s : ℝ}
    (hγ_cone : ∀ᶠ t in nhds s, γ t ∈ lightlikeCone n)
    (hγ_diff : DifferentiableAt ℝ γ s)
    (hγ_ne : γ s ≠ 0)
    (hγ_not_smul : ∀ c : ℝ, deriv γ s ≠ c • γ s) :
    lorentzInner n (γ s) (deriv γ s) = 0 ∧ IsSpacelike n (deriv γ s) := by
  have hev : (fun t ↦ lorentzInner n (γ t) (γ t)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hγ_cone] with t ht
    exact PseudoEuclidean.mem_lightlikeCone_iff.mp ht
  have hd0 : deriv (fun t ↦ lorentzInner n (γ t) (γ t)) s = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hd := (PseudoEuclidean.hasDerivAt_lorentzInner n
    hγ_diff.hasDerivAt hγ_diff.hasDerivAt).deriv
  rw [hd0, PseudoEuclidean.lorentzInner_comm n (deriv γ s) (γ s)] at hd
  have horth : lorentzInner n (γ s) (deriv γ s) = 0 := by linarith
  refine ⟨horth, ?_⟩
  rw [isSpacelike_def]
  exact PseudoEuclidean.isSpacelikeVec_of_ortho_null_not_smul
    hγ_cone.self_of_nhds hγ_ne horth hγ_not_smul

/-- The unit-speed velocity vector $x'(s) = V_1(s)$ of any `LightlikeConeFrenetCurve` is
spacelike at every $s \in I$ (Section 2, lines 292–294). -/
theorem coneFrenet_isSpacelike_deriv_x {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) {s : ℝ} (hs : s ∈ I) :
    IsSpacelike n (deriv C.x s) := by
  have hx : deriv C.x s = C.V ⟨0, by have := C.dim_ge_two; omega⟩ s := C.deriv_x s hs
  rw [hx, isSpacelike_def]
  exact C.isSpacelike_V ⟨0, by have := C.dim_ge_two; omega⟩ s

/-! ### 3. Cone Frenet Curve Properties and Ambient Pairings -/

/-- Every point $x(s)$ of a `LightlikeConeFrenetCurve` lies on $\mathbb{Q}^{n+1}$. -/
theorem coneFrenet_x_mem_lightlikeCone {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (s : ℝ) :
    C.x s ∈ lightlikeCone n :=
  C.x_mem_lightlikeCone s

/-- Unit-speed condition $\langle V_1(s), V_1(s) \rangle = 1$ along a `LightlikeConeFrenetCurve`.
-/
theorem coneFrenet_unit_speed {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (s : ℝ) :
    lorentzNormSq n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) = 1 :=
  C.unit_speed s

/-- The curve position vector $x(s)$ of a `LightlikeConeFrenetCurve` is nonzero and null. -/
theorem coneFrenet_isNull_x {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (s : ℝ) :
    IsNull n (C.x s) := by
  rw [isNull_iff]
  refine ⟨fun hx ↦ ?_, (C.frame s).x_null⟩
  have hxy : PseudoEuclidean.lorentzInner n (C.x s) (C.y s) = 1 := (C.frame s).x_inner_y
  rw [hx, PseudoEuclidean.lorentzInner_zero_left] at hxy
  norm_num at hxy

/-- The transversal null vector $y(s)$ of a `LightlikeConeFrenetCurve` is nonzero and null. -/
theorem coneFrenet_isNull_y {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (s : ℝ) :
    IsNull n (C.y s) := by
  rw [isNull_iff]
  refine ⟨fun hy ↦ ?_, (C.frame s).y_null⟩
  have hxy : PseudoEuclidean.lorentzInner n (C.x s) (C.y s) = 1 := (C.frame s).x_inner_y
  rw [hy, PseudoEuclidean.lorentzInner_zero_right] at hxy
  norm_num at hxy

/-- Each frame vector $V_i(s)$ of a `LightlikeConeFrenetCurve` is spacelike. -/
theorem coneFrenet_isSpacelike_V {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (i : Fin n) (s : ℝ) :
    IsSpacelike n (C.V i s) := by
  rw [isSpacelike_def]
  exact C.isSpacelike_V i s

/-- Metric compatibility of eq. (2.2): $\frac{d}{ds}\langle x(s), V_1(s) \rangle = 0$. -/
theorem coneFrenet_deriv_x_inner_V_first {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n (C.x t) (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t)) s = 0 := by
  have hn := C.dim_ge_two
  rw [(hasDerivAt_lorentzInner (C.x_differentiableAt hs)
    (C.V_differentiableAt ⟨0, by omega⟩ hs)).deriv]
  exact C.deriv_x_inner_V_first hs

/-- Metric compatibility of eq. (2.2): $\frac{d}{ds}\langle y(s), V_i(s) \rangle = 0$. -/
theorem coneFrenet_deriv_y_inner_V {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (i : Fin n) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n (C.y t) (C.V i t)) s = 0 := by
  rw [(hasDerivAt_lorentzInner (C.y_differentiableAt hs) (C.V_differentiableAt i hs)).deriv]
  exact C.deriv_y_inner_V i hs

/-- Derivative of $\langle W, x(s) \rangle$ for a constant vector $W \in E_1^{n+2}$. -/
theorem coneFrenet_deriv_inner_W_x {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.x t)) s =
      lorentzInner n W (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) :=
  C.deriv_inner_W_x W hs

/-- Derivative of $\langle W, y(s) \rangle$ for a constant vector $W \in E_1^{n+2}$. -/
theorem coneFrenet_deriv_inner_W_y {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.y t)) s =
      -∑ i : Fin n, C.κ i s * lorentzInner n W (C.V i s) :=
  C.deriv_inner_W_y W hs

/-- Derivative of $\langle W, V_1(s) \rangle$ for a constant vector $W \in E_1^{n+2}$. -/
theorem coneFrenet_deriv_inner_W_V_first {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t)) s =
      C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * lorentzInner n W (C.x s) -
        lorentzInner n W (C.y s) +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s *
          lorentzInner n W (C.V ⟨1, by have := C.dim_ge_two; omega⟩ s) :=
  C.deriv_inner_W_V_first W hs

/-- Derivative of $\langle W, V_{i+1}(s) \rangle$ ($1 \le i < n - 1$) for a constant vector
$W \in E_1^{n+2}$. -/
theorem coneFrenet_deriv_inner_W_V_mid {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (W : Fin (n + 2) → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.V ⟨i, by omega⟩ t)) s =
      C.κ ⟨i, by omega⟩ s * lorentzInner n W (C.x s) -
        C.τ ⟨i - 1, by omega⟩ s * lorentzInner n W (C.V ⟨i - 1, by omega⟩ s) +
        C.τ ⟨i, by omega⟩ s * lorentzInner n W (C.V ⟨i + 1, by omega⟩ s) :=
  C.deriv_inner_W_V_mid W i hi1 hi2 hs

/-- Derivative of $\langle W, V_n(s) \rangle$ for a constant vector $W \in E_1^{n+2}$. -/
theorem coneFrenet_deriv_inner_W_V_last {n : ℕ} {I : Set ℝ}
    (C : LightlikeConeFrenetCurve n I) (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.V ⟨n - 1, by have := C.dim_ge_two; omega⟩ t)) s =
      C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s * lorentzInner n W (C.x s) -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s *
          lorentzInner n W (C.V ⟨n - 2, by have := C.dim_ge_two; omega⟩ s) :=
  C.deriv_inner_W_V_last W hs

/-- Non-vacuity witness: in every dimension $n \ge 2$, there exists a `LightlikeConeFrenetCurve`
on $\mathbb{R}$. -/
theorem exists_lightlikeConeFrenetCurve (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (LightlikeConeFrenetCurve n Set.univ) :=
  PseudoEuclidean.exists_lightlikeConeFrenetCurve n hn

end Papers.arxiv_2510_20396
