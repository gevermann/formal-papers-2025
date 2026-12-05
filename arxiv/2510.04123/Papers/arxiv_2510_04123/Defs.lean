module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temple-Class Conservation Laws, Invariant Domains, and Curvilinear Coordinates

Core definitions and API lemmas for Temple-class systems of conservation laws (Section 1.1 and
Section 2 of `arXiv:2510.04123`).

## Main declarations

* `Papers.arxiv_2510_04123.TempleLaw`: parametric Temple-class constitutive law relating
  `(v, φ)` and `y` under Assumption 1 (strict convexity of `φ ↦ y(v, φ)` and positive
  velocity derivative `∂y/∂v > 0`).
* `Papers.arxiv_2510_04123.kRatio`, `Papers.arxiv_2510_04123.flux`: physical variable
  `k = y / φ` and Eulerian flux `F(U) = v(U) U`.
* `Papers.arxiv_2510_04123.globalInvariantDomain`,
  `Papers.arxiv_2510_04123.localInvariantDomain`: global (`\mathcal{I}^{\mathrm{G}}`) and
  local (`\mathcal{I}^{\mathrm{L}}`) invariant domains in `(φ, y)`-space.
* `Papers.arxiv_2510_04123.curvJ`, `Papers.arxiv_2510_04123.curvPhi`,
  `Papers.arxiv_2510_04123.curvY`, `Papers.arxiv_2510_04123.curvK`,
  `Papers.arxiv_2510_04123.curvV`, `Papers.arxiv_2510_04123.curvFlux`: curvilinear
  state projections and flux `G(U, c)` on `(Jφ, Jy, J) ∈ ℝ × ℝ × ℝ`.
* `Papers.arxiv_2510_04123.omega`, `Papers.arxiv_2510_04123.omega1`,
  `Papers.arxiv_2510_04123.omega2`: curvilinear invariant domains `Ω`, `Ω₁`, `Ω₂`.

## Source correspondence

* `paper.tex:275-355` (Section 1.1, Assumption 1, Eqs. (1.1)–(1.3)): `TempleLaw`, `kRatio`,
  `flux`, `globalInvariantDomain`, `localInvariantDomain`.
* `paper.tex:441-478` (Eqs. (2.2)–(2.3)): `curvJ`, `curvPhi`, `curvY`,
  `curvK`, `curvV`, `curvFlux`, `omega`, `omega1`, `omega2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set

/-! ### 1. Temple-Class System and Assumption 1 -/

/-- A Temple-class constitutive parametrization (`paper.tex:284-287`, Assumption 1):
`y` is written as `yFn v φ` with inverse `vFn φ y`, strictly convex in `φ ∈ phiDomain` for
each `v ∈ vDomain`, convex for `v ∈ vBoundDomain`, and having strictly positive `∂y/∂v`. -/
structure TempleLaw where
  /-- Domain of admissible densities `φ` (subset of `(0, ∞)`). -/
  phiDomain : Set ℝ
  /-- Velocity domain on which `φ ↦ yFn v φ` is strictly convex. -/
  vDomain : Set ℝ
  /-- Velocity domain on which `φ ↦ yFn v φ` is convex (`vDomain ⊆ vBoundDomain`). -/
  vBoundDomain : Set ℝ
  /-- `y(v, φ)` expressing the second conservative variable in terms of `v` and `φ`. -/
  yFn : ℝ → ℝ → ℝ
  /-- Velocity `v(φ, y)` recovered from conservative variables `(φ, y)`. -/
  vFn : ℝ → ℝ → ℝ
  /-- Partial derivative `∂y/∂v(v, φ)`. -/
  dyDv : ℝ → ℝ → ℝ
  /-- `phiDomain` is convex. -/
  phiDomain_convex : Convex ℝ phiDomain
  /-- Densities in `phiDomain` are strictly positive. -/
  phiDomain_subset_Ioi : phiDomain ⊆ Ioi 0
  /-- `(0, 1) ⊆ phiDomain` for invariant domains `Ω` and `Ω₁`. -/
  Ioo_subset_phiDomain : Ioo 0 1 ⊆ phiDomain
  /-- `vDomain ⊆ vBoundDomain`. -/
  vDomain_subset_vBound : vDomain ⊆ vBoundDomain
  /-- `vFn φ (yFn v φ) = v` on `phiDomain`. -/
  vFn_yFn : ∀ v : ℝ, ∀ φ ∈ phiDomain, vFn φ (yFn v φ) = v
  /-- `yFn (vFn φ y) φ = y` on `phiDomain`. -/
  yFn_vFn : ∀ φ ∈ phiDomain, ∀ y : ℝ, yFn (vFn φ y) φ = y
  /-- Strict convexity of `φ ↦ yFn v φ` on `phiDomain` for `v ∈ vDomain`. -/
  strictConvex_yFn : ∀ v ∈ vDomain, StrictConvexOn ℝ phiDomain (yFn v)
  /-- Convexity of `φ ↦ yFn v φ` on `phiDomain` for `v ∈ vBoundDomain`. -/
  convex_yFn : ∀ v ∈ vBoundDomain, ConvexOn ℝ phiDomain (yFn v)
  /-- `y(·, φ)` has derivative `dyDv v φ > 0` for every `φ ∈ phiDomain`. -/
  hasDerivAt_yFn : ∀ φ ∈ phiDomain, ∀ v : ℝ, HasDerivAt (fun w ↦ yFn w φ) (dyDv v φ) v
  /-- Positivity of `∂y/∂v` (`paper.tex:286`). -/
  dyDv_pos : ∀ φ ∈ phiDomain, ∀ v : ℝ, 0 < dyDv v φ

section TempleLawAPI

variable (M : TempleLaw)

/-- Any `φ ∈ M.phiDomain` is strictly positive. -/
lemma TempleLaw.phi_pos {φ : ℝ} (hφ : φ ∈ M.phiDomain) : 0 < φ :=
  M.phiDomain_subset_Ioi hφ

/-- For fixed `φ ∈ M.phiDomain`, `v ↦ yFn v φ` is strictly increasing on `ℝ`. -/
lemma TempleLaw.strictMono_yFn {φ : ℝ} (hφ : φ ∈ M.phiDomain) :
    StrictMono (fun v ↦ M.yFn v φ) :=
  strictMono_of_hasDerivAt_pos (M.hasDerivAt_yFn φ hφ) (M.dyDv_pos φ hφ)

/-- For fixed `φ ∈ M.phiDomain`, `y ↦ vFn φ y` is strictly increasing on `ℝ`. -/
lemma TempleLaw.strictMono_vFn {φ : ℝ} (hφ : φ ∈ M.phiDomain) :
    StrictMono (fun y ↦ M.vFn φ y) := by
  intro y₁ y₂ hy
  by_contra hle
  push Not at hle
  have hmono := (M.strictMono_yFn hφ).monotone hle
  rw [M.yFn_vFn φ hφ y₁, M.yFn_vFn φ hφ y₂] at hmono
  linarith

/-- Equivalence `M.vFn φ y ≤ v ↔ y ≤ M.yFn v φ` for `φ ∈ M.phiDomain`. -/
@[simp] lemma TempleLaw.vFn_le_iff {φ y v : ℝ} (hφ : φ ∈ M.phiDomain) :
    M.vFn φ y ≤ v ↔ y ≤ M.yFn v φ := by
  constructor
  · intro h
    calc y = M.yFn (M.vFn φ y) φ := (M.yFn_vFn φ hφ y).symm
      _ ≤ M.yFn v φ := (M.strictMono_yFn hφ).monotone h
  · intro h
    calc M.vFn φ y ≤ M.vFn φ (M.yFn v φ) := (M.strictMono_vFn hφ).monotone h
      _ = v := M.vFn_yFn v φ hφ

/-- Equivalence `v ≤ M.vFn φ y ↔ M.yFn v φ ≤ y` for `φ ∈ M.phiDomain`. -/
@[simp] lemma TempleLaw.le_vFn_iff {φ y v : ℝ} (hφ : φ ∈ M.phiDomain) :
    v ≤ M.vFn φ y ↔ M.yFn v φ ≤ y := by
  constructor
  · intro h
    calc M.yFn v φ ≤ M.yFn (M.vFn φ y) φ := (M.strictMono_yFn hφ).monotone h
      _ = y := M.yFn_vFn φ hφ y
  · intro h
    calc v = M.vFn φ (M.yFn v φ) := (M.vFn_yFn v φ hφ).symm
      _ ≤ M.vFn φ y := (M.strictMono_vFn hφ).monotone h

/-- Strict inequality equivalence `M.vFn φ y < v ↔ y < M.yFn v φ` on `phiDomain`. -/
@[simp] lemma TempleLaw.vFn_lt_iff {φ y v : ℝ} (hφ : φ ∈ M.phiDomain) :
    M.vFn φ y < v ↔ y < M.yFn v φ := by
  rw [← not_le, ← not_le, M.le_vFn_iff hφ]

/-- Strict inequality equivalence `v < M.vFn φ y ↔ M.yFn v φ < y` on `phiDomain`. -/
@[simp] lemma TempleLaw.lt_vFn_iff {φ y v : ℝ} (hφ : φ ∈ M.phiDomain) :
    v < M.vFn φ y ↔ M.yFn v φ < y := by
  rw [← not_le, ← not_le, M.vFn_le_iff hφ]

/-- Equivalence `M.vFn φ y = v ↔ y = M.yFn v φ` on `phiDomain`. -/
lemma TempleLaw.vFn_eq_iff {φ y v : ℝ} (hφ : φ ∈ M.phiDomain) :
    M.vFn φ y = v ↔ y = M.yFn v φ := by
  constructor <;> intro h
  · rw [← h, M.yFn_vFn φ hφ y]
  · rw [h, M.vFn_yFn v φ hφ]

end TempleLawAPI

/-! ### 2. Eulerian Variables, Flux, and Fixed-Mesh Invariant Domains -/

/-- Riemann invariant `k(U) = y / φ` for `U = (φ, y)` (`paper.tex:292, 309`). -/
def kRatio (U : ℝ × ℝ) : ℝ := U.2 / U.1

/-- Definitional expansion of `kRatio`. -/
theorem kRatio_def (U : ℝ × ℝ) : kRatio U = U.2 / U.1 := by rfl

@[simp, grind =] lemma kRatio_apply (φ y : ℝ) : kRatio (φ, y) = y / φ := by rfl

/-- Conservative Eulerian flux `F(U) = v(U) U` (`paper.tex:282`). -/
def flux (M : TempleLaw) (U : ℝ × ℝ) : ℝ × ℝ :=
  (M.vFn U.1 U.2 * U.1, M.vFn U.1 U.2 * U.2)

/-- Definitional expansion of `flux`. -/
theorem flux_def (M : TempleLaw) (U : ℝ × ℝ) :
    flux M U = (M.vFn U.1 U.2 * U.1, M.vFn U.1 U.2 * U.2) := by rfl

@[simp, grind =] lemma flux_fst (M : TempleLaw) (U : ℝ × ℝ) :
    (flux M U).1 = M.vFn U.1 U.2 * U.1 := by rfl

@[simp, grind =] lemma flux_snd (M : TempleLaw) (U : ℝ × ℝ) :
    (flux M U).2 = M.vFn U.1 U.2 * U.2 := by rfl

/-- Global invariant domain `\mathcal{I}^{\mathrm{G}}` (`paper.tex:315-323`, Eq. (1.2)). -/
def globalInvariantDomain (M : TempleLaw) (vMin vMax kMin kMax : ℝ) : Set (ℝ × ℝ) :=
  {U | M.vFn U.1 U.2 ∈ Icc vMin vMax ∧ kRatio U ∈ Icc kMin kMax}

/-- Definitional expansion of `globalInvariantDomain`. -/
theorem globalInvariantDomain_def (M : TempleLaw) (vMin vMax kMin kMax : ℝ) :
    globalInvariantDomain M vMin vMax kMin kMax =
      {U | M.vFn U.1 U.2 ∈ Icc vMin vMax ∧ kRatio U ∈ Icc kMin kMax} := by rfl

@[simp] lemma mem_globalInvariantDomain_iff (M : TempleLaw) (vMin vMax kMin kMax : ℝ)
    (U : ℝ × ℝ) :
    U ∈ globalInvariantDomain M vMin vMax kMin kMax ↔
      M.vFn U.1 U.2 ∈ Icc vMin vMax ∧ kRatio U ∈ Icc kMin kMax := by rfl

/-- Local domain of determination `\mathcal{X} = [x - α(t - t₀), x + α(t - t₀)]`
(`paper.tex:354`). -/
def domainOfDetermination (x t t₀ α : ℝ) : Set ℝ :=
  Icc (x - α * (t - t₀)) (x + α * (t - t₀))

/-- Definitional expansion of `domainOfDetermination`. -/
theorem domainOfDetermination_def (x t t₀ α : ℝ) :
    domainOfDetermination x t t₀ α = Icc (x - α * (t - t₀)) (x + α * (t - t₀)) := by rfl

@[simp] lemma mem_domainOfDetermination_iff (x t t₀ α ξ : ℝ) :
    ξ ∈ domainOfDetermination x t t₀ α ↔
      x - α * (t - t₀) ≤ ξ ∧ ξ ≤ x + α * (t - t₀) := by rfl

/-- Global lower bound of velocity `v` from initial data `U₀` (`paper.tex:327`). -/
def globalVMin (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) : ℝ :=
  sInf ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' univ)

/-- Definitional expansion of `globalVMin`. -/
theorem globalVMin_def (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) :
    globalVMin M U₀ = sInf ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' univ) := by rfl

/-- Global upper bound of velocity `v` from initial data `U₀` (`paper.tex:327`). -/
def globalVMax (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) : ℝ :=
  sSup ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' univ)

/-- Definitional expansion of `globalVMax`. -/
theorem globalVMax_def (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) :
    globalVMax M U₀ = sSup ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' univ) := by rfl

/-- Global lower bound of Riemann invariant `k` from initial data `U₀` (`paper.tex:328`). -/
def globalKMin (U₀ : ℝ → ℝ × ℝ) : ℝ :=
  sInf ((fun ξ ↦ kRatio (U₀ ξ)) '' univ)

/-- Definitional expansion of `globalKMin`. -/
theorem globalKMin_def (U₀ : ℝ → ℝ × ℝ) :
    globalKMin U₀ = sInf ((fun ξ ↦ kRatio (U₀ ξ)) '' univ) := by rfl

/-- Global upper bound of Riemann invariant `k` from initial data `U₀` (`paper.tex:328`). -/
def globalKMax (U₀ : ℝ → ℝ × ℝ) : ℝ :=
  sSup ((fun ξ ↦ kRatio (U₀ ξ)) '' univ)

/-- Definitional expansion of `globalKMax`. -/
theorem globalKMax_def (U₀ : ℝ → ℝ × ℝ) :
    globalKMax U₀ = sSup ((fun ξ ↦ kRatio (U₀ ξ)) '' univ) := by rfl

/-- Local lower bound of velocity `v` over `\mathcal{X}` (`paper.tex:350`). -/
def localVMin (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) : ℝ :=
  sInf ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' domainOfDetermination x t t₀ α)

/-- Definitional expansion of `localVMin`. -/
theorem localVMin_def (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) :
    localVMin M U₀ x t t₀ α =
      sInf ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' domainOfDetermination x t t₀ α) := by rfl

/-- Local upper bound of velocity `v` over `\mathcal{X}` (`paper.tex:350`). -/
def localVMax (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) : ℝ :=
  sSup ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' domainOfDetermination x t t₀ α)

/-- Definitional expansion of `localVMax`. -/
theorem localVMax_def (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) :
    localVMax M U₀ x t t₀ α =
      sSup ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' domainOfDetermination x t t₀ α) := by rfl

/-- Local lower bound of `k` over `\mathcal{X}` (`paper.tex:351`). -/
def localKMin (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) : ℝ :=
  sInf ((fun ξ ↦ kRatio (U₀ ξ)) '' domainOfDetermination x t t₀ α)

/-- Definitional expansion of `localKMin`. -/
theorem localKMin_def (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) :
    localKMin U₀ x t t₀ α =
      sInf ((fun ξ ↦ kRatio (U₀ ξ)) '' domainOfDetermination x t t₀ α) := by rfl

/-- Local upper bound of `k` over `\mathcal{X}` (`paper.tex:351`). -/
def localKMax (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) : ℝ :=
  sSup ((fun ξ ↦ kRatio (U₀ ξ)) '' domainOfDetermination x t t₀ α)

/-- Definitional expansion of `localKMax`. -/
theorem localKMax_def (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) :
    localKMax U₀ x t t₀ α =
      sSup ((fun ξ ↦ kRatio (U₀ ξ)) '' domainOfDetermination x t t₀ α) := by rfl

/-- Local invariant domain `\mathcal{I}^{\mathrm{L}}(x, t, t₀)` (`paper.tex:335-346`,
Eq. (1.3)). -/
def localInvariantDomain (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ)
    (x t t₀ α : ℝ) : Set (ℝ × ℝ) :=
  globalInvariantDomain M (localVMin M U₀ x t t₀ α) (localVMax M U₀ x t t₀ α)
    (localKMin U₀ x t t₀ α) (localKMax U₀ x t t₀ α)

/-- Definitional expansion of `localInvariantDomain`. -/
theorem localInvariantDomain_def (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ) (x t t₀ α : ℝ) :
    localInvariantDomain M U₀ x t t₀ α =
      globalInvariantDomain M (localVMin M U₀ x t t₀ α) (localVMax M U₀ x t t₀ α)
        (localKMin U₀ x t t₀ α) (localKMax U₀ x t t₀ α) := by rfl

/-! ### 3. Curvilinear Moving-Mesh State, Flux, and Invariant Domains -/

/-- Jacobian determinant `J = U.2.2` of curvilinear state `U = (Jφ, Jy, J)`
(`paper.tex:447, 456`). -/
def curvJ (U : ℝ × ℝ × ℝ) : ℝ := U.2.2

/-- Physical density `φ = (Jφ) / J` (`paper.tex:456`). -/
def curvPhi (U : ℝ × ℝ × ℝ) : ℝ := U.1 / U.2.2

/-- Physical second conservative variable `y = (Jy) / J` (`paper.tex:456`). -/
def curvY (U : ℝ × ℝ × ℝ) : ℝ := U.2.1 / U.2.2

/-- Physical Riemann invariant `k = (Jy) / (Jφ)` (`paper.tex:497`). -/
def curvK (U : ℝ × ℝ × ℝ) : ℝ := U.2.1 / U.1

/-- Physical velocity `v(U) = v(φ(U), y(U))` for curvilinear state `U`. -/
def curvV (M : TempleLaw) (U : ℝ × ℝ × ℝ) : ℝ := M.vFn (curvPhi U) (curvY U)

/-- Definitional expansion of `curvJ`. -/
theorem curvJ_def (U : ℝ × ℝ × ℝ) : curvJ U = U.2.2 := by rfl

/-- Definitional expansion of `curvPhi`. -/
theorem curvPhi_def (U : ℝ × ℝ × ℝ) : curvPhi U = U.1 / U.2.2 := by rfl

/-- Definitional expansion of `curvY`. -/
theorem curvY_def (U : ℝ × ℝ × ℝ) : curvY U = U.2.1 / U.2.2 := by rfl

/-- Definitional expansion of `curvK`. -/
theorem curvK_def (U : ℝ × ℝ × ℝ) : curvK U = U.2.1 / U.1 := by rfl

/-- Definitional expansion of `curvV`. -/
theorem curvV_def (M : TempleLaw) (U : ℝ × ℝ × ℝ) :
    curvV M U = M.vFn (curvPhi U) (curvY U) := by rfl

@[simp, grind =] lemma curvJ_mk (u₁ u₂ u₃ : ℝ) : curvJ (u₁, u₂, u₃) = u₃ := by rfl
@[simp, grind =] lemma curvPhi_mk (u₁ u₂ u₃ : ℝ) : curvPhi (u₁, u₂, u₃) = u₁ / u₃ := by rfl
@[simp, grind =] lemma curvY_mk (u₁ u₂ u₃ : ℝ) : curvY (u₁, u₂, u₃) = u₂ / u₃ := by rfl
@[simp, grind =] lemma curvK_mk (u₁ u₂ u₃ : ℝ) : curvK (u₁, u₂, u₃) = u₂ / u₁ := by rfl

/-- Curvilinear state `U = (Jφ, Jy, J)` reconstructed from `(J, φ, y)`. -/
def mkCurvState (J φ y : ℝ) : ℝ × ℝ × ℝ := (J * φ, J * y, J)

/-- Definitional expansion of `mkCurvState`. -/
theorem mkCurvState_def (J φ y : ℝ) : mkCurvState J φ y = (J * φ, J * y, J) := by rfl

@[simp, grind =] lemma curvJ_mkCurvState (J φ y : ℝ) :
    curvJ (mkCurvState J φ y) = J := by rfl

@[simp] lemma curvPhi_mkCurvState {J : ℝ} (hJ : J ≠ 0) (φ y : ℝ) :
    curvPhi (mkCurvState J φ y) = φ := by
  simp [mkCurvState, curvPhi, mul_div_cancel_left₀ _ hJ]

@[simp] lemma curvY_mkCurvState {J : ℝ} (hJ : J ≠ 0) (φ y : ℝ) :
    curvY (mkCurvState J φ y) = y := by
  simp [mkCurvState, curvY, mul_div_cancel_left₀ _ hJ]

@[simp] lemma curvK_mkCurvState {J φ : ℝ} (hJ : J ≠ 0) (hφ : φ ≠ 0) (y : ℝ) :
    curvK (mkCurvState J φ y) = y / φ := by
  simp only [mkCurvState, curvK_mk]
  field_simp [hJ, hφ]

@[simp] lemma curvV_mkCurvState (M : TempleLaw) {J : ℝ} (hJ : J ≠ 0) (φ y : ℝ) :
    curvV M (mkCurvState J φ y) = M.vFn φ y := by
  rw [curvV_def, curvPhi_mkCurvState hJ, curvY_mkCurvState hJ]

/-- Ratio `curvY U / curvPhi U` equals `curvK U` whenever `curvJ U ≠ 0`. -/
lemma curvY_div_curvPhi {U : ℝ × ℝ × ℝ} (hJ : curvJ U ≠ 0) :
    curvY U / curvPhi U = curvK U := by
  rw [curvY_def, curvPhi_def, curvK_def]
  exact div_div_div_cancel_right₀ hJ U.2.1 U.1

/-- Curvilinear flux `\mathbf{G}(U, c) = ((v - c)φ, (v - c)y, -c)^\top`
(`paper.tex:456`, Eq. (2.2)). -/
def curvFlux (M : TempleLaw) (U : ℝ × ℝ × ℝ) (c : ℝ) : ℝ × ℝ × ℝ :=
  ((curvV M U - c) * curvPhi U, (curvV M U - c) * curvY U, -c)

/-- Definitional expansion of `curvFlux`. -/
theorem curvFlux_def (M : TempleLaw) (U : ℝ × ℝ × ℝ) (c : ℝ) :
    curvFlux M U c = ((curvV M U - c) * curvPhi U, (curvV M U - c) * curvY U, -c) := by rfl

@[simp, grind =] lemma curvFlux_one (M : TempleLaw) (U : ℝ × ℝ × ℝ) (c : ℝ) :
    (curvFlux M U c).1 = (curvV M U - c) * curvPhi U := by rfl

@[simp, grind =] lemma curvFlux_two_one (M : TempleLaw) (U : ℝ × ℝ × ℝ) (c : ℝ) :
    (curvFlux M U c).2.1 = (curvV M U - c) * curvY U := by rfl

@[simp, grind =] lemma curvFlux_two_two (M : TempleLaw) (U : ℝ × ℝ × ℝ) (c : ℝ) :
    (curvFlux M U c).2.2 = -c := by rfl

/-- Curvilinear invariant domain `Ω` (`paper.tex:473`, Eq. (2.3)). -/
def omega (M : TempleLaw) (ε kMin kMax vMin vMax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax ∧
    curvV M U ∈ Icc vMin vMax}

/-- Convex invariant domain `Ω₁` (`paper.tex:474`). -/
def omega1 (ε kMin kMax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax}

/-- Convex invariant domain `Ω₂` (`paper.tex:475`). -/
def omega2 (M : TempleLaw) (ε vMin : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {U | ε < curvJ U ∧ curvPhi U ∈ M.phiDomain ∧ vMin ≤ curvV M U}

/-- Definitional expansion of `omega`. -/
theorem omega_def (M : TempleLaw) (ε kMin kMax vMin vMax : ℝ) :
    omega M ε kMin kMax vMin vMax =
      {U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax ∧
        curvV M U ∈ Icc vMin vMax} := by rfl

/-- Definitional expansion of `omega1`. -/
theorem omega1_def (ε kMin kMax : ℝ) :
    omega1 ε kMin kMax =
      {U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax} := by rfl

/-- Definitional expansion of `omega2`. -/
theorem omega2_def (M : TempleLaw) (ε vMin : ℝ) :
    omega2 M ε vMin =
      {U | ε < curvJ U ∧ curvPhi U ∈ M.phiDomain ∧ vMin ≤ curvV M U} := by rfl

@[simp] lemma mem_omega_iff (M : TempleLaw) (ε kMin kMax vMin vMax : ℝ) (U : ℝ × ℝ × ℝ) :
    U ∈ omega M ε kMin kMax vMin vMax ↔
      ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax ∧
        curvV M U ∈ Icc vMin vMax := by rfl

@[simp] lemma mem_omega1_iff (ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ) :
    U ∈ omega1 ε kMin kMax ↔
      ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax := by rfl

@[simp] lemma mem_omega2_iff (M : TempleLaw) (ε vMin : ℝ) (U : ℝ × ℝ × ℝ) :
    U ∈ omega2 M ε vMin ↔
      ε < curvJ U ∧ curvPhi U ∈ M.phiDomain ∧ vMin ≤ curvV M U := by rfl

/-- Inclusion `Ω ⊆ Ω₁`. -/
lemma omega_subset_omega1 (M : TempleLaw) (ε kMin kMax vMin vMax : ℝ) :
    omega M ε kMin kMax vMin vMax ⊆ omega1 ε kMin kMax := fun _ h ↦
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Inclusion `Ω ⊆ Ω₂`. -/
lemma omega_subset_omega2 (M : TempleLaw) (ε kMin kMax vMin vMax : ℝ) :
    omega M ε kMin kMax vMin vMax ⊆ omega2 M ε vMin := fun _ h ↦
  ⟨h.1, M.Ioo_subset_phiDomain h.2.1, h.2.2.2.1⟩

/-- Positivity of `U.1 = Jφ` on `Ω₁` when `0 ≤ ε`. -/
lemma fst_pos_of_mem_omega1 {ε kMin kMax : ℝ} (hε : 0 ≤ ε) {U : ℝ × ℝ × ℝ}
    (hU : U ∈ omega1 ε kMin kMax) : 0 < U.1 := by
  have hJ : 0 < U.2.2 := hε.trans_lt hU.1
  have hφ : 0 < U.1 / U.2.2 := hU.2.1.1
  exact (div_pos_iff_of_pos_right hJ).mp hφ

/-- Positivity of `U.2.2 = J` on `Ω₁` when `0 ≤ ε`. -/
lemma curvJ_pos_of_mem_omega1 {ε kMin kMax : ℝ} (hε : 0 ≤ ε) {U : ℝ × ℝ × ℝ}
    (hU : U ∈ omega1 ε kMin kMax) : 0 < curvJ U :=
  hε.trans_lt hU.1

end Papers.arxiv_2510_04123
