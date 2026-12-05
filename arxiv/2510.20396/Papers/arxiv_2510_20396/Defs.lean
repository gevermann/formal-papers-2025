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

public import PaperLib.Geometry.PseudoRiemannian.LightlikeCone
public import PaperLib.Geometry.PseudoRiemannian.ConeFrenet

/-!
# Shared Definitions for `arXiv:2510.20396v1`

This module exports the paper-level aliases to canonical `PaperLib` pseudo-Riemannian carriers
(`PseudoEuclidean.*`, `TauCeti.Manifold.*`) and defines the Section 3 structures and functions for
Almaz and Öztekin (`arXiv:2510.20396v1`): `IsSpacelike`, `IsTimelike`, `IsNull`, `VnSlantHelix`,
`IsVnSlantHelix`, `frameCoeff`, `VnSlantHelix.harmonicCurv`, `VnSlantHelix.harmonicLogDeriv`, and
`VnSlantHelix.normalizedHarmonicCurv`.
-/

public section

namespace Papers.arxiv_2510_20396

/-! ### 1. Canonical Section 2 Carrier Recalls -/

/-- Standard pseudo-Euclidean bilinear form on `Fin m → ℝ` of signature `(m - s, s)`. -/
abbrev pseudoEuclideanBilin := PseudoEuclidean.pseudoEuclideanBilin
/-- Standard pseudo-Euclidean quadratic form on `Fin m → ℝ` of signature `(m - s, s)`. -/
abbrev pseudoEuclideanQuad := PseudoEuclidean.pseudoEuclideanQuad
/-- Pseudo-Riemannian null cone $\mathbb{Q}_q^n(c)$ in $E_q^{n+1}$. -/
abbrev pseudoNullCone (n q : ℕ) (c : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  PseudoEuclidean.pseudoNullCone (n + 1) q c
/-- Lorentzian symmetric bilinear form on $E_1^{n+2}$. -/
abbrev lorentzBilin := PseudoEuclidean.lorentzBilin
/-- Lorentzian inner product $\langle u, v \rangle$ on $E_1^{n+2}$. -/
abbrev lorentzInner := PseudoEuclidean.lorentzInner
/-- Lorentzian squared norm $\langle x, x \rangle$ on $E_1^{n+2}$. -/
abbrev lorentzNormSq (n : ℕ) (x : Fin (n + 2) → ℝ) : ℝ := PseudoEuclidean.lorentzInner n x x
/-- Lightlike cone $\mathbb{Q}^{n+1} \subset E_1^{n+2}$. -/
abbrev lightlikeCone := PseudoEuclidean.lightlikeCone
/-- Asymptotic orthonormal frame $\{x, V_1, \dots, V_n, y\}$ in $E_1^{n+2}$. -/
abbrev AsymptoticOrthoFrame := PseudoEuclidean.AsymptoticOrthoFrame
/-- Pseudo-orthonormal frame $\{E_1, \dots, E_n, E_{n+1}, E_{n+2}\}$ in $E_1^{n+2}$. -/
abbrev PseudoOrthoFrame := PseudoEuclidean.PseudoOrthoFrame
/-- Unit-speed curve on $\mathbb{Q}^{n+1} \subset E_1^{n+2}$ satisfying the cone Frenet equations.
-/
abbrev LightlikeConeFrenetCurve := PseudoEuclidean.LightlikeConeFrenetCurve

/-- Predicate asserting that a subspace $S$ is spacelike for bilinear form $B$. -/
abbrev IsSpacelikeSubspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (S : Submodule ℝ V) : Prop :=
  PseudoEuclidean.IsSpacelikeSubspace B S

/-- Predicate asserting that a subspace $S$ is timelike for bilinear form $B$. -/
abbrev IsTimelikeSubspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (S : Submodule ℝ V) : Prop :=
  PseudoEuclidean.IsTimelikeSubspace B S

/-- Predicate asserting that a subspace $S$ is degenerate for bilinear form $B$. -/
abbrev IsDegenerateSubspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (S : Submodule ℝ V) : Prop :=
  PseudoEuclidean.IsDegenerateSubspace B S

/-! ### 2. Vector Causal Character in $E_1^{n+2}$ -/

/-- A vector $v \in E_1^{n+2}$ is spacelike if $\langle v, v \rangle > 0$ (hence $v \ne 0$). -/
def IsSpacelike (n : ℕ) (v : Fin (n + 2) → ℝ) : Prop :=
  TauCeti.Manifold.IsSpacelikeVec (PseudoEuclidean.lorentzBilin n) v

theorem isSpacelike_def (n : ℕ) (v : Fin (n + 2) → ℝ) :
    IsSpacelike n v = TauCeti.Manifold.IsSpacelikeVec (PseudoEuclidean.lorentzBilin n) v := by
  rfl

@[simp]
theorem isSpacelike_iff (n : ℕ) (v : Fin (n + 2) → ℝ) :
    IsSpacelike n v ↔ 0 < lorentzInner n v v := by
  rw [isSpacelike_def, PseudoEuclidean.isSpacelikeVec_lorentzBilin_iff]

/-- A vector $v \in E_1^{n+2}$ is timelike if $\langle v, v \rangle < 0$ (hence $v \ne 0$). -/
def IsTimelike (n : ℕ) (v : Fin (n + 2) → ℝ) : Prop :=
  TauCeti.Manifold.IsTimelikeVec (PseudoEuclidean.lorentzBilin n) v

theorem isTimelike_def (n : ℕ) (v : Fin (n + 2) → ℝ) :
    IsTimelike n v = TauCeti.Manifold.IsTimelikeVec (PseudoEuclidean.lorentzBilin n) v := by
  rfl

@[simp]
theorem isTimelike_iff (n : ℕ) (v : Fin (n + 2) → ℝ) :
    IsTimelike n v ↔ lorentzInner n v v < 0 := by
  rw [isTimelike_def, PseudoEuclidean.isTimelikeVec_lorentzBilin_iff]

/-- A nonzero vector $v \in E_1^{n+2}$ is null (lightlike) if $\langle v, v \rangle = 0$. -/
def IsNull (n : ℕ) (v : Fin (n + 2) → ℝ) : Prop :=
  v ≠ 0 ∧ TauCeti.Manifold.IsNullVec (PseudoEuclidean.lorentzBilin n) v

theorem isNull_def (n : ℕ) (v : Fin (n + 2) → ℝ) :
    IsNull n v = (v ≠ 0 ∧ TauCeti.Manifold.IsNullVec (PseudoEuclidean.lorentzBilin n) v) := by
  rfl

@[simp]
theorem isNull_iff (n : ℕ) (v : Fin (n + 2) → ℝ) :
    IsNull n v ↔ v ≠ 0 ∧ lorentzInner n v v = 0 := by
  rw [isNull_def, PseudoEuclidean.isNullVec_lorentzBilin_iff]

/-! ### 3. Section 3 Definitions: $V_n$-Slant Helices and Harmonic Curvatures -/

/-- Data witnessing that a unit-speed lightlike-cone curve $C : I \to \mathbb{Q}^{n+1} \subset
E_1^{n+2}$ ($n \ge 2$) on an open set $I \subseteq \mathbb{R}$ is a $V_n$-slant helix
(Definition 1, eq. (3.1)). -/
structure VnSlantHelix {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I) where
  /-- Open parameter domain $I \subseteq \mathbb{R}$. -/
  hI : IsOpen I
  /-- Constant unit axis vector field $W \in E_1^{n+2}$. -/
  W : Fin (n + 2) → ℝ
  /-- Constant nonzero inner product $\eta_{n+1} = \langle V_n(s), W \rangle$. -/
  η_last : ℝ
  /-- Nonvanishing cone curvatures $\kappa_i(s) \ne 0$ on $I$. -/
  κ_ne_zero : ∀ (i : Fin n) {s : ℝ}, s ∈ I → C.κ i s ≠ 0
  /-- Nonvanishing cone torsions $\tau_j(s) \ne 0$ on $I$. -/
  τ_ne_zero : ∀ (j : Fin (n - 1)) {s : ℝ}, s ∈ I → C.τ j s ≠ 0
  /-- Unit Lorentzian norm condition $|\langle W, W \rangle| = 1$. -/
  W_unit : |lorentzNormSq n W| = 1
  /-- Nonzero slant constant $\eta_{n+1} \ne 0$. -/
  η_last_ne_zero : η_last ≠ 0
  /-- Slant condition $\langle V_n(s), W \rangle = \eta_{n+1}$ for all $s \in I$ (eq. (3.1)). -/
  V_last_inner_W : ∀ s ∈ I,
    lorentzInner n (C.V ⟨n - 1, by have hn := C.dim_ge_two; omega⟩ s) W = η_last

/-- A curve is a $V_n$-slant helix if it admits a constant unit axis $W$ with constant nonzero
inner product with $V_n$ (Definition 1). -/
def IsVnSlantHelix {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I) : Prop :=
  Nonempty (VnSlantHelix C)

theorem isVnSlantHelix_def {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I) :
    IsVnSlantHelix C = Nonempty (VnSlantHelix C) := by rfl

@[simp]
theorem isVnSlantHelix_iff {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I) :
    IsVnSlantHelix C ↔ Nonempty (VnSlantHelix C) := by rfl

/-- Frame expansion coefficients $\eta_1, \dots, \eta_{n+2}$ of $W \in E_1^{n+2}$ (eq. (3.3)). -/
noncomputable def frameCoeff {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if k = 1 then lorentzInner n W (C.y s)
  else if k = n + 2 then lorentzInner n W (C.x s)
  else if hk : 2 ≤ k ∧ k - 2 < n then lorentzInner n W (C.V ⟨k - 2, hk.2⟩ s)
  else 0

theorem frameCoeff_def {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (k : ℕ) (s : ℝ) :
    frameCoeff C W k s =
      if k = 1 then lorentzInner n W (C.y s)
      else if k = n + 2 then lorentzInner n W (C.x s)
      else if hk : 2 ≤ k ∧ k - 2 < n then lorentzInner n W (C.V ⟨k - 2, hk.2⟩ s)
      else 0 := by rfl

@[simp]
theorem frameCoeff_one {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (s : ℝ) :
    frameCoeff C W 1 s = lorentzInner n W (C.y s) := by
  simp [frameCoeff_def]

@[simp]
theorem frameCoeff_last {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (s : ℝ) :
    frameCoeff C W (n + 2) s = lorentzInner n W (C.x s) := by
  have h1 : n + 2 ≠ 1 := by omega
  simp [frameCoeff_def, h1]

@[simp]
theorem frameCoeff_V {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (i : Fin n) (s : ℝ) :
    frameCoeff C W (i.1 + 2) s = lorentzInner n W (C.V i s) := by
  have hi1 : i.1 + 2 ≠ 1 := by omega
  have hi2 : i.1 + 2 ≠ n + 2 := by omega
  have hi3 : 2 ≤ i.1 + 2 ∧ i.1 + 2 - 2 < n := ⟨by omega, by omega⟩
  simp only [frameCoeff_def, hi1, ↓reduceIte, hi2]
  split_ifs
  congr 2

namespace VnSlantHelix

variable {n : ℕ} {I : Set ℝ} {C : LightlikeConeFrenetCurve n I} (H : VnSlantHelix C)

/-- Harmonic curvature functions $H_0, H_1, \dots, H_{n+2}$ (Definition 2, eqs. (3.9), (3.23)). -/
noncomputable def harmonicCurv (k : ℕ) (s : ℝ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then
    lorentzInner n (C.x s) H.W /
      lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W
  else if k = n + 2 then
    lorentzInner n (C.y s) H.W /
      lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W
  else if hk : 2 ≤ k ∧ k - 2 < n then
    lorentzInner n (C.V ⟨k - 2, hk.2⟩ s) H.W /
      lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W
  else 0

theorem harmonicCurv_def (k : ℕ) (s : ℝ) :
    H.harmonicCurv k s =
      if k = 0 then 0
      else if k = 1 then
        lorentzInner n (C.x s) H.W /
          lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W
      else if k = n + 2 then
        lorentzInner n (C.y s) H.W /
          lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W
      else if hk : 2 ≤ k ∧ k - 2 < n then
        lorentzInner n (C.V ⟨k - 2, hk.2⟩ s) H.W /
          lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W
      else 0 := by rfl

@[simp]
theorem harmonicCurv_zero (s : ℝ) : H.harmonicCurv 0 s = 0 := by
  simp [harmonicCurv_def]

theorem harmonicCurv_one (s : ℝ) :
    H.harmonicCurv 1 s =
      lorentzInner n (C.x s) H.W /
        lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W := by
  simp [harmonicCurv_def]

theorem harmonicCurv_last (s : ℝ) :
    H.harmonicCurv (n + 2) s =
      lorentzInner n (C.y s) H.W /
        lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W := by
  have hn := C.dim_ge_two
  have h1 : n + 2 ≠ 1 := by omega
  simp [harmonicCurv_def, h1]

theorem harmonicCurv_V (i : Fin n) (s : ℝ) :
    H.harmonicCurv (i.1 + 2) s =
      lorentzInner n (C.V i s) H.W /
        lorentzInner n (C.V ⟨0, by have hn := C.dim_ge_two; omega⟩ s) H.W := by
  have h0 : i.1 + 2 ≠ 0 := by omega
  have h1 : i.1 + 2 ≠ 1 := by omega
  have h2 : i.1 + 2 ≠ n + 2 := by omega
  have h3 : 2 ≤ i.1 + 2 ∧ i.1 + 2 - 2 < n := ⟨by omega, by omega⟩
  simp only [harmonicCurv_def, h0, ↓reduceIte, h1, h2]
  split_ifs
  congr 3

/-- Logarithmic derivative $\mu(s) = \eta_2'(s) / \eta_2(s) = \kappa_1 H_1 - H_{n+2} + \tau_1 H_3$.
-/
noncomputable def harmonicLogDeriv (s : ℝ) : ℝ :=
  C.κ ⟨0, by have hn := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s -
    H.harmonicCurv (n + 2) s +
    C.τ ⟨0, by have hn := C.dim_ge_two; omega⟩ s * H.harmonicCurv 3 s

theorem harmonicLogDeriv_def (s : ℝ) :
    H.harmonicLogDeriv s =
      C.κ ⟨0, by have hn := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s -
        H.harmonicCurv (n + 2) s +
        C.τ ⟨0, by have hn := C.dim_ge_two; omega⟩ s * H.harmonicCurv 3 s := by rfl

/-- Normalized harmonic curvature functions $G_i(s) = H_i(s) / H_2(s)$ (Theorem 3, eq. (3.34)). -/
noncomputable def normalizedHarmonicCurv (k : ℕ) (s : ℝ) : ℝ :=
  H.harmonicCurv k s / H.harmonicCurv 2 s

theorem normalizedHarmonicCurv_def (k : ℕ) (s : ℝ) :
    H.normalizedHarmonicCurv k s = H.harmonicCurv k s / H.harmonicCurv 2 s := by rfl

end VnSlantHelix

end Papers.arxiv_2510_20396
