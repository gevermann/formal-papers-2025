module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.RightHolomorphic
public import Papers.arxiv_2510_19523.Spectra
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.Complement

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Instances.Matrix

/-!
# Right Holomorphic Curves, Quaternionic Cowen--Douglas Bundles, and Derivative Bases

This module formalizes Section 3.2 of `arXiv:2510.19523` (fundamental properties of quaternionic
Cowen--Douglas operators) together with a reusable quaternionic unitary extension theorem under
standard Lean axioms:

1. **Right holomorphic frames, curves, sections, and bundles (Definition 3.4)**:
   `RightHolomorphicFrame`, `IsRightHolomorphicCurve`, `IsRightHolomorphicSection`,
   `QuatVectorBundle`, `cowenDouglasCurve`, and `cowenDouglasBundle`.
2. **Right-invertibility criterion and local right holomorphic frames (Lemmas 3.4--3.5)**:
   characterizes continuous right invertibility in Banach spaces via surjectivity and closed
   complemented kernel (`hasRightInverse_iff_surjective_and_closedComplemented_ker`), and constructs
   local right holomorphic frames of `cowenDouglasCurve T` on open balls for every
   $T \in B_n^s(\Omega_{\mathrm{red}})$ (`IsQuatCowenDouglasRed.isRightHolomorphicCurve`).
3. **Connectedness propagation and accumulation-point span (Lemma 3.6, Corollary 3.7)**:
   proves that the closed right span of a right holomorphic curve over any nonempty open subset of a
   connected open domain equals the full closed span, yielding $B_n^s(\Omega_{\mathrm{red}})
   \subseteq B_n^s(\Delta)$ and the accumulation-point span theorem.
4. **Derivative identities, generalized kernels, and upper-bidiagonal representation
   (Lemmas 3.8, 3.10, Remarks 3.9, 3.11)**:
   proves $\gamma(\omega) \in \ker(T - \mathbf{I}\omega)$, the iterated-derivative identities for
   $T$ and $Q_\omega(T)^k$, equivalence of the total-span axiom with generalized-kernel span, the
   basis $\{\gamma_i^{(j)}(\omega_0)\}$ of $\ker Q_{\omega_0}(T)^k$, and the upper-bidiagonal
   matrix entries for $n = 1$.
5. **Unitary extension from inner-product preservation**:
   `existsUnique_quatUnitary_of_quatInner_eq` uniquely extends any inner-product-preserving map
   between families with dense right quaternionic spans to a quaternionic unitary operator.

## Main declarations

- `Papers.arxiv_2510_19523.RightHolomorphicFrame`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicCurve`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicSection`,
  `Papers.arxiv_2510_19523.QuatVectorBundle`,
  `Papers.arxiv_2510_19523.cowenDouglasCurve`,
  `Papers.arxiv_2510_19523.cowenDouglasBundle`.
- `Papers.arxiv_2510_19523.hasRightInverse_iff_surjective_and_closedComplemented_ker`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed.exists_rightHolomorphicFrame_ball`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed.isRightHolomorphicCurve`.
- `Papers.arxiv_2510_19523.IsRightHolomorphicCurve.quatClosedSpan_eq_top_of_subset`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed.mono_subset`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed.quatClosedSpan_ker_seq_eq_top`.
- `Papers.arxiv_2510_19523.IsRightHolomorphicSection.mem_rightEigenspace`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicSection.apply_iteratedRightHolomDeriv_succ`,
  `IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_one`,
  `IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_add_two`,
  `IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero`,
  `IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_self`.
- `Papers.arxiv_2510_19523.IsRightHolomorphicCurve.quatClosedSpan_iteratedDeriv_eq_top`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed.quatClosedSpan_iUnion_ker_pow_eq_top`,
  `Papers.arxiv_2510_19523.isQuatCowenDouglasRed_iff_ker_pow_span`,
  `Papers.arxiv_2510_19523.RightHolomorphicFrame.linearIndependent_iteratedRightHolomDeriv`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed.rank_ker_sQuadraticPencil_pow`,
  `Papers.arxiv_2510_19523.RightHolomorphicFrame.span_iteratedRightHolomDeriv_eq_ker_pow`,
  `Papers.arxiv_2510_19523.sQuadraticPencil_rankOne_basis_repr`.
- `Papers.arxiv_2510_19523.existsUnique_quatUnitary_of_quatInner_eq`.

## Source correspondence

Corresponds to `sn-article.tex` (Section 3.2, lines 657--909):
- Definition 3.4 (lines 681--699): `RightHolomorphicFrame`, `IsRightHolomorphicCurve`,
  `IsRightHolomorphicSection`, `QuatVectorBundle`, `cowenDouglasCurve`, `cowenDouglasBundle`
- Lemma 3.4 (`\label{CO}`, lines 703--705):
  `hasRightInverse_iff_surjective_and_closedComplemented_ker`
- Lemma 3.5 (`\label{RI}`, lines 707--749):
  `IsQuatCowenDouglasRed.exists_rightHolomorphicFrame_ball`,
  `IsQuatCowenDouglasRed.isRightHolomorphicCurve`
- Lemma 3.6 (`\label{CDP}`, lines 751--772):
  `IsRightHolomorphicCurve.quatClosedSpan_eq_top_of_subset`, `IsQuatCowenDouglasRed.mono_subset`
- Corollary 3.7 (lines 775--781): `IsQuatCowenDouglasRed.quatClosedSpan_ker_seq_eq_top`
- Lemma 3.8 (`\label{orthonormal basis P}`, lines 784--826):
  `IsRightHolomorphicSection.mem_rightEigenspace`,
  `IsRightHolomorphicSection.apply_iteratedRightHolomDeriv_succ`,
  `IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_one`,
  `IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_add_two`
- Remark 3.9 (`\label{orthonormal basis PC}`, lines 827--846):
  `IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero`,
  `IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_self`,
  `IsRightHolomorphicCurve.quatClosedSpan_iteratedDeriv_eq_top`,
  `IsQuatCowenDouglasRed.quatClosedSpan_iUnion_ker_pow_eq_top`,
  `isQuatCowenDouglasRed_iff_ker_pow_span`
- Lemma 3.10 (`\label{Basis}`, lines 848--889):
  `RightHolomorphicFrame.linearIndependent_iteratedRightHolomDeriv`,
  `IsQuatCowenDouglasRed.rank_ker_sQuadraticPencil_pow`,
  `RightHolomorphicFrame.span_iteratedRightHolomDeriv_eq_ker_pow`
- Remark 3.11 (lines 891--908): `sQuadraticPencil_rankOne_basis_repr`

## Formalization Notes

- In the proof of Lemma 3.10 (`\label{Basis}`, lines 868 and 877 of `sn-article.tex`), the source
  contains two minor typographical slips: $(\omega - \overline{\omega})^k$ should be
  $(\omega_0 - \overline{\omega}_0)^{k-1}$, and $\dim \ker(T^2 - 2\mathrm{Re}(\omega_0)T +
  |\omega_0|^2) = nk$ is missing the exponent $k$ on the quadratic pencil. Both are stated and
  proved in their mathematically exact form here.
-/

@[expose] public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal Matrix

namespace Papers.arxiv_2510_19523

/-! ### 1. Definition 3.4: Right Holomorphic Frames, Curves, Sections, and Bundles -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]

/-- A right holomorphic frame of rank $n$ for a family of submodules $t : \mathbb{C} \to
\mathrm{Submodule}\ \mathbb{H}^{\mathrm{op}}\ E$ over $\Delta \subseteq \mathbb{C}$ consists of
$n$ right holomorphic maps $\gamma_i : \mathbb{C} \to E$ forming an $\mathbb{H}^{\mathrm{op}}$-basis
of $t(\omega)$ at every $\omega \in \Delta$. -/
def RightHolomorphicFrame (t : ℂ → Submodule ℍᵐᵒᵖ E) (Δ : Set ℂ) (n : ℕ)
    (γ : Fin n → ℂ → E) : Prop :=
  (∀ i, IsRightHolomorphicOn (γ i) Δ) ∧
    ∀ ω ∈ Δ,
      LinearIndependent ℍᵐᵒᵖ (fun i ↦ γ i ω) ∧
        Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω)) = t ω

/-- Definitional unfolding of `RightHolomorphicFrame`. -/
theorem rightHolomorphicFrame_def (t : ℂ → Submodule ℍᵐᵒᵖ E) (Δ : Set ℂ) (n : ℕ)
    (γ : Fin n → ℂ → E) :
    RightHolomorphicFrame t Δ n γ =
      ((∀ i, IsRightHolomorphicOn (γ i) Δ) ∧
        ∀ ω ∈ Δ,
          LinearIndependent ℍᵐᵒᵖ (fun i ↦ γ i ω) ∧
            Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω)) = t ω) :=
  rfl

/-- Logical characterization of `RightHolomorphicFrame`. -/
@[simp, grind =]
theorem rightHolomorphicFrame_iff {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ} {n : ℕ}
    {γ : Fin n → ℂ → E} :
    RightHolomorphicFrame t Δ n γ ↔
      (∀ i, IsRightHolomorphicOn (γ i) Δ) ∧
        ∀ ω ∈ Δ,
          LinearIndependent ℍᵐᵒᵖ (fun i ↦ γ i ω) ∧
            Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω)) = t ω :=
  Iff.rfl

/-- Each coordinate map of a right holomorphic frame is right holomorphic on $\Delta$. -/
theorem RightHolomorphicFrame.isRightHolomorphicOn {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ} {n : ℕ}
    {γ : Fin n → ℂ → E} (hγ : RightHolomorphicFrame t Δ n γ) (i : Fin n) :
    IsRightHolomorphicOn (γ i) Δ :=
  hγ.1 i

/-- A right holomorphic frame evaluates to a linearly independent family at every
$\omega \in \Delta$. -/
theorem RightHolomorphicFrame.linearIndependent {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ} {n : ℕ}
    {γ : Fin n → ℂ → E} (hγ : RightHolomorphicFrame t Δ n γ) {ω : ℂ} (hω : ω ∈ Δ) :
    LinearIndependent ℍᵐᵒᵖ (fun i ↦ γ i ω) :=
  (hγ.2 ω hω).1

/-- A right holomorphic frame spans $t(\omega)$ at every $\omega \in \Delta$. -/
theorem RightHolomorphicFrame.span_eq {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ} {n : ℕ}
    {γ : Fin n → ℂ → E} (hγ : RightHolomorphicFrame t Δ n γ) {ω : ℂ} (hω : ω ∈ Δ) :
    Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω)) = t ω :=
  (hγ.2 ω hω).2

/-- Every coordinate value $\gamma_i(\omega)$ of a right holomorphic frame belongs to
$t(\omega)$. -/
theorem RightHolomorphicFrame.apply_mem {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ} {n : ℕ}
    {γ : Fin n → ℂ → E} (hγ : RightHolomorphicFrame t Δ n γ) (i : Fin n) {ω : ℂ} (hω : ω ∈ Δ) :
    γ i ω ∈ t ω := by
  rw [← hγ.span_eq hω]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Restricting a right holomorphic frame to a subset preserves `RightHolomorphicFrame`. -/
theorem RightHolomorphicFrame.mono {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ₁ Δ₂ : Set ℂ} {n : ℕ}
    {γ : Fin n → ℂ → E} (hγ : RightHolomorphicFrame t Δ₂ n γ) (hsub : Δ₁ ⊆ Δ₂) :
    RightHolomorphicFrame t Δ₁ n γ :=
  ⟨fun i ↦ (hγ.1 i).mono hsub, fun ω hω ↦ hγ.2 ω (hsub hω)⟩

/-- A family of submodules $t : \mathbb{C} \to \mathrm{Submodule}\ \mathbb{H}^{\mathrm{op}}\ E$ is a
right holomorphic curve of rank $n$ over $\Omega \subseteq \mathbb{C}$ if every $\omega_0 \in
\Omega$ admits an open neighborhood $\Delta \subseteq \Omega$ carrying a rank-$n$ right holomorphic
frame for $t$. -/
def IsRightHolomorphicCurve (n : ℕ) (Ω : Set ℂ) (t : ℂ → Submodule ℍᵐᵒᵖ E) : Prop :=
  ∀ ω₀ ∈ Ω, ∃ Δ ⊆ Ω, IsOpen Δ ∧ ω₀ ∈ Δ ∧ ∃ γ : Fin n → ℂ → E, RightHolomorphicFrame t Δ n γ

/-- Definitional unfolding of `IsRightHolomorphicCurve`. -/
theorem isRightHolomorphicCurve_def (n : ℕ) (Ω : Set ℂ) (t : ℂ → Submodule ℍᵐᵒᵖ E) :
    IsRightHolomorphicCurve n Ω t =
      (∀ ω₀ ∈ Ω, ∃ Δ ⊆ Ω, IsOpen Δ ∧ ω₀ ∈ Δ ∧
        ∃ γ : Fin n → ℂ → E, RightHolomorphicFrame t Δ n γ) :=
  rfl

/-- Logical characterization of `IsRightHolomorphicCurve`. -/
@[simp, grind =]
theorem isRightHolomorphicCurve_iff {n : ℕ} {Ω : Set ℂ} {t : ℂ → Submodule ℍᵐᵒᵖ E} :
    IsRightHolomorphicCurve n Ω t ↔
      ∀ ω₀ ∈ Ω, ∃ Δ ⊆ Ω, IsOpen Δ ∧ ω₀ ∈ Δ ∧
        ∃ γ : Fin n → ℂ → E, RightHolomorphicFrame t Δ n γ :=
  Iff.rfl

/-- A right holomorphic cross-section of a family of submodules $t$ over $\Delta \subseteq
\mathbb{C}$ is a right holomorphic map $\gamma : \mathbb{C} \to E$ satisfying
$\gamma(\omega) \in t(\omega)$ for all $\omega \in \Delta$. -/
def IsRightHolomorphicSection (t : ℂ → Submodule ℍᵐᵒᵖ E) (Δ : Set ℂ) (γ : ℂ → E) : Prop :=
  IsRightHolomorphicOn γ Δ ∧ ∀ ω ∈ Δ, γ ω ∈ t ω

/-- Definitional unfolding of `IsRightHolomorphicSection`. -/
theorem isRightHolomorphicSection_def (t : ℂ → Submodule ℍᵐᵒᵖ E) (Δ : Set ℂ) (γ : ℂ → E) :
    IsRightHolomorphicSection t Δ γ = (IsRightHolomorphicOn γ Δ ∧ ∀ ω ∈ Δ, γ ω ∈ t ω) :=
  rfl

/-- Logical characterization of `IsRightHolomorphicSection`. -/
@[simp, grind =]
theorem isRightHolomorphicSection_iff {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ} {γ : ℂ → E} :
    IsRightHolomorphicSection t Δ γ ↔ IsRightHolomorphicOn γ Δ ∧ ∀ ω ∈ Δ, γ ω ∈ t ω :=
  Iff.rfl

/-- Each component of a right holomorphic frame is a right holomorphic cross-section. -/
theorem RightHolomorphicFrame.isRightHolomorphicSection {t : ℂ → Submodule ℍᵐᵒᵖ E} {Δ : Set ℂ}
    {n : ℕ} {γ : Fin n → ℂ → E} (hγ : RightHolomorphicFrame t Δ n γ) (i : Fin n) :
    IsRightHolomorphicSection t Δ (γ i) :=
  ⟨hγ.isRightHolomorphicOn i, fun _ hω ↦ hγ.apply_mem i hω⟩

/-- Total space $E_t = \{(x, \omega) \in E \times \mathbb{C} \mid \omega \in \Omega,\ x \in
t(\omega)\}$ of the quaternionic vector bundle induced by a curve $t$ over $\Omega$. -/
abbrev QuatVectorBundle (t : ℂ → Submodule ℍᵐᵒᵖ E) (Ω : Set ℂ) : Type _ :=
  {p : E × ℂ // p.2 ∈ Ω ∧ p.1 ∈ t p.2}

/-- Canonical bundle projection $\pi(x, \omega) = \omega$ of `QuatVectorBundle t Ω`. -/
def QuatVectorBundle.proj {t : ℂ → Submodule ℍᵐᵒᵖ E} {Ω : Set ℂ}
    (p : QuatVectorBundle t Ω) : ℂ :=
  p.1.2

/-- Definitional unfolding of `QuatVectorBundle.proj`. -/
theorem QuatVectorBundle.proj_def {t : ℂ → Submodule ℍᵐᵒᵖ E} {Ω : Set ℂ}
    (p : QuatVectorBundle t Ω) :
    QuatVectorBundle.proj p = p.1.2 :=
  rfl

/-- Evaluation of `QuatVectorBundle.proj` on an explicit subtype element. -/
@[simp, grind =]
theorem QuatVectorBundle.proj_mk {t : ℂ → Submodule ℍᵐᵒᵖ E} {Ω : Set ℂ}
    (x : E) (ω : ℂ) (h : ω ∈ Ω ∧ x ∈ t ω) :
    QuatVectorBundle.proj (⟨(x, ω), h⟩ : QuatVectorBundle t Ω) = ω :=
  rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Kernel curve $t_T(\omega) = \ker Q_\omega(T) = \ker(T^2 - 2\mathrm{Re}(\omega)T +
|\omega|^2 I)$ induced by a bounded right-linear quaternionic operator $T$. -/
noncomputable def cowenDouglasCurve (T : E →L[ℍᵐᵒᵖ] E) (ω : ℂ) : Submodule ℍᵐᵒᵖ E :=
  LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)

/-- Definitional unfolding of `cowenDouglasCurve`. -/
theorem cowenDouglasCurve_def (T : E →L[ℍᵐᵒᵖ] E) (ω : ℂ) :
    cowenDouglasCurve T ω =
      LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :=
  rfl

/-- Membership characterization for `cowenDouglasCurve T ω`. -/
@[simp, grind =]
theorem mem_cowenDouglasCurve_iff {T : E →L[ℍᵐᵒᵖ] E} {ω : ℂ} {x : E} :
    x ∈ cowenDouglasCurve T ω ↔ Quaternion.sQuadraticPencil (ω : ℍ) T x = 0 :=
  Iff.rfl

/-- Total space $E_T$ of the quaternionic Cowen--Douglas vector bundle associated to $T$ over
$\Omega \subseteq \mathbb{C}$. -/
abbrev cowenDouglasBundle (T : E →L[ℍᵐᵒᵖ] E) (Ω : Set ℂ) : Type _ :=
  QuatVectorBundle (cowenDouglasCurve T) Ω

end Definitions

/-! ### 2. Lemma 3.4: Continuous Right Invertibility in Banach Spaces -/

section Lemma34

/-- Lemma 3.4: A bounded linear operator $A : X \to_L[\mathbb{K}] Y$ between Banach
spaces admits a bounded right inverse if and only if $A$ is surjective and $\ker A$ is topologically
complemented in $X$. -/
theorem hasRightInverse_iff_surjective_and_closedComplemented_ker
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →L[𝕜] Y) :
    A.HasRightInverse ↔ Function.Surjective A ∧ A.ker.ClosedComplemented := by
  constructor
  · intro h
    exact ⟨h.surjective, A.closedComplemented_ker_of_rightInverse h.rightInverse
      h.rightInverse_rightInverse⟩
  · rintro ⟨hsurj, hcomp⟩
    obtain ⟨q, hq⟩ := hcomp.exists_isTopCompl
    have hq_closed : IsClosed (q : Set X) := hq.isClosed'
    have : CompleteSpace q := hq_closed.completeSpace_coe
    let Aq : q →L[𝕜] Y := A.comp q.subtypeL
    have hinj : Aq.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hxmem : (x : X) ∈ A.ker ⊓ q := ⟨hx, x.2⟩
      rw [hq.isCompl.inf_eq_bot, Submodule.mem_bot] at hxmem
      exact Subtype.ext hxmem
    have hrange : Aq.range = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      have hdecomp : x = A.ker.projectionL q hq x + q.projectionL A.ker hq.symm x :=
        (A.ker.projectionL_add_projectionL_eq_self hq x).symm
      refine ⟨q.projectionOntoL A.ker hq.symm x, ?_⟩
      change A (q.projectionL A.ker hq.symm x) = A x
      have hker0 : A (A.ker.projectionL q hq x) = 0 := Submodule.projectionL_apply_mem hq x
      calc A (q.projectionL A.ker hq.symm x)
          = A (A.ker.projectionL q hq x) + A (q.projectionL A.ker hq.symm x) := by
              rw [hker0, zero_add]
        _ = A (A.ker.projectionL q hq x + q.projectionL A.ker hq.symm x) := (map_add A _ _).symm
        _ = A x := by rw [← hdecomp]
    let e : q ≃L[𝕜] Y := ContinuousLinearEquiv.ofBijective Aq hinj hrange
    refine ⟨q.subtypeL.comp e.symm.toContinuousLinearMap, fun y ↦ ?_⟩
    exact e.apply_symm_apply y

end Lemma34

/-! ### 3. Lemma 3.5: Existence of Local Right Holomorphic Frames -/

section Lemma35

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

private theorem complex_linearIndependent_iff_gramDet_ne_zero {n : ℕ}
    (v : Fin n → ComplexRep E) :
    LinearIndependent ℂ v ↔
      (Matrix.of fun i j : Fin n ↦ ⟪v i, v j⟫_ℂ).det ≠ 0 := by
  let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℂ
  have hsum_inner : ∀ c : Fin n → ℂ,
      ⟪∑ i : Fin n, c i • v i, ∑ j : Fin n, c j • v j⟫_ℂ =
        ∑ i : Fin n, star (c i) * (G *ᵥ c) i := by
    intro c
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, G, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Finset.mul_sum, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Fintype.linearIndependent_iff, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro hli ⟨c, hc0, hGc⟩
    have hinner0 : ⟪∑ i : Fin n, c i • v i, ∑ j : Fin n, c j • v j⟫_ℂ = 0 := by
      rw [hsum_inner, hGc]
      simp
    have hvec0 : ∑ i : Fin n, c i • v i = 0 := inner_self_eq_zero.mp hinner0
    exact hc0 (funext fun i ↦ hli c hvec0 i)
  · intro hdet c hc i
    by_contra hci
    apply hdet
    refine ⟨c, fun h ↦ hci (congrFun h i), ?_⟩
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h0 : ⟪v k, ∑ j : Fin n, c j • v j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    simpa only [inner_smul_right, mul_comm] using h0

private theorem continuousOn_gramDet {n : ℕ} {γ : Fin n → ℂ → E} {s : Set ℂ}
    (hγ : ∀ i, ContinuousOn (γ i) s) :
    ContinuousOn
      (fun ω : ℂ ↦ (Matrix.of fun i j : Fin n ↦
        ⟪ComplexRep.ofQuat (γ i ω), ComplexRep.ofQuat (γ j ω)⟫_ℂ).det) s := by
  have hmat : ContinuousOn
      (fun ω : ℂ ↦ (fun i j : Fin n ↦
        ⟪ComplexRep.ofQuat (γ i ω), ComplexRep.ofQuat (γ j ω)⟫_ℂ : Matrix (Fin n) (Fin n) ℂ)) s :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (ComplexRep.isometry_ofQuat.continuous.comp_continuousOn (hγ i)).inner
        (ComplexRep.isometry_ofQuat.continuous.comp_continuousOn (hγ j))
  exact continuous_id.matrix_det.comp_continuousOn hmat

variable [CompleteSpace E]

/-- Construct a local right holomorphic frame of `cowenDouglasCurve T` near `ω₀` using only
surjectivity and rank-`n` kernel of `Q_{ω}(T)` on an open set `Ω_red` (without needing condition
(c) of `IsQuatCowenDouglasRed`). -/
private theorem exists_rightHolomorphicFrame_ball_of_surj_rank
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hΩ : IsOpen Ω_red) (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hsurj : ∀ ω ∈ Ω_red,
      Function.Surjective (Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E))
    (hrank : ∀ ω ∈ Ω_red, Module.rank ℍᵐᵒᵖ (cowenDouglasCurve T ω) = (n : Cardinal))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω_red) :
    ∃ r > 0, Metric.ball ω₀ r ⊆ Ω_red ∧
      ∃ γ : Fin n → ℂ → E, RightHolomorphicFrame (cowenDouglasCurve T) (Metric.ball ω₀ r) n γ := by
  have hω₀_im : ω₀.im ≠ 0 := hIm ω₀ hω₀
  obtain ⟨x, hx_eig, _, _, hx_liC⟩ :=
    exists_complexBasis_rightEigenspace_of_rank_eq T hω₀_im (hrank ω₀ hω₀)
  set A : ComplexRep E →L[ℂ] ComplexRep E := toComplexCLM T - ω₀ • 1
  have hA_surj : Function.Surjective A :=
    (surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil T ω₀).mpr (hsurj ω₀ hω₀)
  have : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  have hA_ri : A.HasRightInverse :=
    (hasRightInverse_iff_surjective_and_closedComplemented_ker A).mpr
      ⟨hA_surj, A.ker.isTopCompl_orthogonal.closedComplemented⟩
  obtain ⟨X, hAX⟩ := hA_ri
  set R : ℝ := ‖X‖ + 1
  have hR_pos : 0 < R := by positivity
  let a : Fin n → ℕ → E := fun i k ↦ ((X ^ k) (ComplexRep.ofQuat (x i))).toQuat
  let γ : Fin n → ℂ → E := fun i ω ↦ ∑' k : ℕ, a i k <• (((ω - ω₀) ^ k : ℂ) : ℍ)
  have hX_pow : ∀ k : ℕ, ‖X ^ k‖ ≤ R ^ k := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc ‖X ^ k * X‖ ≤ ‖X ^ k‖ * ‖X‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ R ^ k * R :=
            mul_le_mul ih (by linarith) (norm_nonneg X) (pow_nonneg hR_pos.le k)
  have ha_bound : ∀ i k, ‖a i k‖ ≤ ‖x i‖ * R ^ k := fun i k ↦ by
    calc ‖a i k‖ = ‖(X ^ k) (ComplexRep.ofQuat (x i))‖ := ComplexRep.norm_toQuat _
      _ ≤ ‖X ^ k‖ * ‖ComplexRep.ofQuat (x i)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ R ^ k * ‖x i‖ := by
          rw [ComplexRep.norm_ofQuat]
          exact mul_le_mul_of_nonneg_right (hX_pow k) (norm_nonneg _)
      _ = ‖x i‖ * R ^ k := mul_comm _ _
  have hseries : ∀ i,
      (∀ ω ∈ Metric.ball ω₀ R⁻¹, HasSum (fun k : ℕ ↦ a i k <• (((ω - ω₀) ^ k : ℂ) : ℍ)) (γ i ω)) ∧
      IsRightHolomorphicOn (γ i) (Metric.ball ω₀ R⁻¹) := fun i ↦
    let h := isRightHolomorphicOn_tsum_powerSeries_of_geom_bound (z₀ := ω₀) hR_pos (ha_bound i)
    ⟨h.1, h.2.1⟩
  have hγ_eig : ∀ i, ∀ ω ∈ Metric.ball ω₀ R⁻¹, γ i ω ∈ rightEigenspace T (ω : ℍ) := by
    intro i ω hω
    have hsumE := (hseries i).1 ω hω
    have hsumC : HasSum (fun k : ℕ ↦ ((ω - ω₀) ^ k) • (X ^ k) (ComplexRep.ofQuat (x i)))
        (ComplexRep.ofQuat (γ i ω)) := by
      have hmap : ComplexRep.ofQuat ∘ (fun k : ℕ ↦ a i k <• (((ω - ω₀) ^ k : ℂ) : ℍ)) =
          fun k : ℕ ↦ ((ω - ω₀) ^ k) • (X ^ k) (ComplexRep.ofQuat (x i)) := by
        ext k
        simp only [Function.comp_apply, ComplexRep.ofQuat_op_smul_coeComplex, a]
      rw [← hmap]
      exact HasSum.map hsumE (AddMonoidHom.mk' ComplexRep.ofQuat ComplexRep.ofQuat_add)
        ComplexRep.isometry_ofQuat.continuous
    have hA_sum := A.hasSum hsumC
    have hterm_zero : A (((ω - ω₀) ^ 0) • (X ^ 0) (ComplexRep.ofQuat (x i))) = 0 := by
      rw [pow_zero, pow_zero, one_smul]
      exact (mem_ker_toComplexCLM_sub_iff T ω₀ (ComplexRep.ofQuat (x i))).mpr (hx_eig i)
    have hshift : HasSum (fun k : ℕ ↦ ((ω - ω₀) ^ (k + 1)) • (X ^ k) (ComplexRep.ofQuat (x i)))
        (A (ComplexRep.ofQuat (γ i ω))) := by
      have h := (hasSum_nat_add_iff' 1).mpr hA_sum
      rw [Finset.sum_range_one, hterm_zero, sub_zero] at h
      refine h.congr_fun fun k ↦ ?_
      rw [map_smul, pow_succ' X k]
      change _ = ((ω - ω₀) ^ (k + 1)) • A (X ((X ^ k) (ComplexRep.ofQuat (x i))))
      rw [hAX]
    have hsmul_sum :
        HasSum (fun k : ℕ ↦ ((ω - ω₀) ^ (k + 1)) • (X ^ k) (ComplexRep.ofQuat (x i)))
          ((ω - ω₀) • ComplexRep.ofQuat (γ i ω)) :=
      (hsumC.const_smul (ω - ω₀)).congr_fun fun k ↦ by rw [smul_smul, pow_succ']
    have hA_eq : A (ComplexRep.ofQuat (γ i ω)) = (ω - ω₀) • ComplexRep.ofQuat (γ i ω) :=
      hshift.unique hsmul_sum
    have hker : ComplexRep.ofQuat (γ i ω) ∈ LinearMap.ker
        ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
          ComplexRep E →ₗ[ℂ] ComplexRep E) := by
      rw [LinearMap.mem_ker]
      change toComplexCLM T (ComplexRep.ofQuat (γ i ω)) - ω • ComplexRep.ofQuat (γ i ω) = 0
      have hsub : toComplexCLM T (ComplexRep.ofQuat (γ i ω)) - ω₀ • ComplexRep.ofQuat (γ i ω) =
          (ω - ω₀) • ComplexRep.ofQuat (γ i ω) := hA_eq
      rw [sub_smul] at hsub
      have heq : toComplexCLM T (ComplexRep.ofQuat (γ i ω)) =
          ω • ComplexRep.ofQuat (γ i ω) := by
        calc toComplexCLM T (ComplexRep.ofQuat (γ i ω))
            = (toComplexCLM T (ComplexRep.ofQuat (γ i ω)) - ω₀ • ComplexRep.ofQuat (γ i ω)) +
                ω₀ • ComplexRep.ofQuat (γ i ω) := (sub_add_cancel _ _).symm
          _ = (ω • ComplexRep.ofQuat (γ i ω) - ω₀ • ComplexRep.ofQuat (γ i ω)) +
                ω₀ • ComplexRep.ofQuat (γ i ω) := by rw [hsub]
          _ = ω • ComplexRep.ofQuat (γ i ω) := sub_add_cancel _ _
      exact sub_eq_zero.mpr heq
    exact (mem_ker_toComplexCLM_sub_iff T ω (ComplexRep.ofQuat (γ i ω))).mp hker
  have hγ_zero : ∀ i, γ i ω₀ = x i := fun i ↦ by
    have hsum := (hseries i).1 ω₀ (Metric.mem_ball_self (inv_pos.mpr hR_pos))
    have h0 : HasSum (fun k : ℕ ↦ a i k <• (((ω₀ - ω₀) ^ k : ℂ) : ℍ)) (x i) := by
      have hfun : (fun k : ℕ ↦ a i k <• (((ω₀ - ω₀) ^ k : ℂ) : ℍ)) =
          fun k : ℕ ↦ if k = 0 then x i else 0 := by
        ext k; cases k <;> simp [a]
      rw [hfun]; exact hasSum_ite_eq 0 (x i)
    exact hsum.unique h0
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ ω₀ hω₀
  set r₂ : ℝ := min r₁ R⁻¹
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos (inv_pos.mpr hR_pos)
  have hball₂_R : Metric.ball ω₀ r₂ ⊆ Metric.ball ω₀ R⁻¹ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hball₂_Ω : Metric.ball ω₀ r₂ ⊆ Ω_red :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  let g : ℂ → ℂ := fun ω ↦
    (Matrix.of fun i j : Fin n ↦
      ⟪ComplexRep.ofQuat (γ i ω), ComplexRep.ofQuat (γ j ω)⟫_ℂ).det
  have hg_cont : ContinuousAt g ω₀ :=
    (continuousOn_gramDet fun i ↦ ((hseries i).2.mono hball₂_R).continuousOn).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))
  have hg₀_ne : g ω₀ ≠ 0 := by
    have hgv : g ω₀ = (Matrix.of fun i j : Fin n ↦
        ⟪ComplexRep.ofQuat (x i), ComplexRep.ofQuat (x j)⟫_ℂ).det := by
      simp [g, hγ_zero]
    rw [hgv]
    exact (complex_linearIndependent_iff_gramDet_ne_zero
      (fun i ↦ ComplexRep.ofQuat (x i))).mp hx_liC
  obtain ⟨r₃, hr₃_pos, hr₃_ne⟩ := Metric.eventually_nhds_iff_ball.mp (hg_cont.eventually_ne hg₀_ne)
  set r : ℝ := min r₂ r₃
  have hr_pos : 0 < r := lt_min hr₂_pos hr₃_pos
  have hball_r₂ : Metric.ball ω₀ r ⊆ Metric.ball ω₀ r₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hball_r₃ : Metric.ball ω₀ r ⊆ Metric.ball ω₀ r₃ := Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨r, hr_pos, hball_r₂.trans hball₂_Ω, γ,
    fun i ↦ (hseries i).2.mono (hball_r₂.trans hball₂_R), fun ω hω ↦ ?_⟩
  have hω_R : ω ∈ Metric.ball ω₀ R⁻¹ := hball₂_R (hball_r₂ hω)
  have hω_Ω : ω ∈ Ω_red := hball₂_Ω (hball_r₂ hω)
  have hliC : LinearIndependent ℂ (fun i ↦ ComplexRep.ofQuat (γ i ω)) :=
    (complex_linearIndependent_iff_gramDet_ne_zero _).mpr (hr₃_ne ω (hball_r₃ hω))
  have hliH : LinearIndependent ℍᵐᵒᵖ (fun i ↦ γ i ω) :=
    (linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace T (hIm ω hω_Ω)
      (fun i ↦ hγ_eig i ω hω_R)).mpr hliC
  refine ⟨hliH, ?_⟩
  have hle : Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω)) ≤ cowenDouglasCurve T ω := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_cowenDouglasCurve_iff, sQuadraticPencil_apply_eq_rightShift_comp_star,
      mem_rightEigenspace_iff.mp (hγ_eig i ω hω_R), sub_self, map_zero, smul_zero, sub_self]
  have : FiniteDimensional ℍᵐᵒᵖ (cowenDouglasCurve T ω) :=
    Module.rank_lt_aleph0_iff.mp ((hrank ω hω_Ω).trans_lt Cardinal.natCast_lt_aleph0)
  have hfin_span : Module.finrank ℍᵐᵒᵖ (Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω))) = n := by
    rw [finrank_span_eq_card hliH, Fintype.card_fin]
  have hfin_ker : Module.finrank ℍᵐᵒᵖ (cowenDouglasCurve T ω) = n := by
    rw [Module.finrank, hrank ω hω_Ω, Cardinal.toNat_natCast]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin_ker.symm)

/-- Lemma 3.5 (ball version): For any $T \in B_n^s(\Omega_{\mathrm{red}})$ on an open subset
$\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$ and any
$\omega_0 \in \Omega_{\mathrm{red}}$, there is an open ball $B(\omega_0, r) \subseteq
\Omega_{\mathrm{red}}$ with $r > 0$ carrying a right holomorphic frame of `cowenDouglasCurve T`. -/
theorem IsQuatCowenDouglasRed.exists_rightHolomorphicFrame_ball
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hΩ : IsOpen Ω_red) (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω_red) :
    ∃ r > 0, Metric.ball ω₀ r ⊆ Ω_red ∧
      ∃ γ : Fin n → ℂ → E, RightHolomorphicFrame (cowenDouglasCurve T) (Metric.ball ω₀ r) n γ :=
  exists_rightHolomorphicFrame_ball_of_surj_rank hΩ hIm
    (fun _ hω ↦ hT.surjective hω) (fun _ hω ↦ hT.rank_ker_eq hω) hω₀

/-- Lemma 3.5: Every quaternionic Cowen--Douglas operator
$T \in B_n^s(\Omega_{\mathrm{red}})$ on an open subset
$\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$ induces a rank-$n$ right
holomorphic curve `cowenDouglasCurve T` over $\Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.isRightHolomorphicCurve
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hΩ : IsOpen Ω_red) (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT : IsQuatCowenDouglasRed n Ω_red T) :
    IsRightHolomorphicCurve n Ω_red (cowenDouglasCurve T) := by
  intro ω₀ hω₀
  obtain ⟨r, hr, hsub, γ, hγ⟩ := hT.exists_rightHolomorphicFrame_ball hΩ hIm hω₀
  exact ⟨Metric.ball ω₀ r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr, γ, hγ⟩

end Lemma35

/-! ### 4. Lemma 3.6 & Corollary 3.7: Connectedness Propagation and Accumulation Points -/

section ConnectednessAndAccumulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Connectedness propagation for general right holomorphic curves: if $t$ is a right holomorphic
curve over a connected open set $\Omega$ whose total closed right span is $E$, then its closed right
span over any nonempty open subset $\Delta \subseteq \Omega$ is already all of $E$. -/
theorem IsRightHolomorphicCurve.quatClosedSpan_eq_top_of_subset
    {n : ℕ} {Ω Δ : Set ℂ} {t : ℂ → Submodule ℍᵐᵒᵖ E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (ht : IsRightHolomorphicCurve n Ω t)
    (hspan : quatClosedSpan (⋃ ω ∈ Ω, (t ω : Set E)) = ⊤)
    (hΔ_sub : Δ ⊆ Ω) (hΔ_open : IsOpen Δ) (hΔ_ne : Δ.Nonempty) :
    quatClosedSpan (⋃ ω ∈ Δ, (t ω : Set E)) = ⊤ := by
  rw [quatClosedSpan_eq_top_iff]
  intro x hx
  let Z : Set ℂ := {ω ∈ Ω | ∀ v ∈ t ω, quatInner v x = 0}
  let V : Set ℂ := interior Z
  have hΔ_V : Δ ⊆ V := interior_maximal
    (fun ω hω ↦ ⟨hΔ_sub hω, fun v hv ↦ hx v (Set.mem_biUnion hω hv)⟩) hΔ_open
  have hV_ne : (Ω ∩ V).Nonempty := hΔ_ne.mono (Set.subset_inter hΔ_sub hΔ_V)
  have hV_closed_in_Ω : ∀ ω₀ ∈ Ω, ω₀ ∈ closure V → ω₀ ∈ V := by
    intro ω₀ hω₀ hcl
    obtain ⟨U, hU_sub, hU_open, hω₀_U, γ, hγ⟩ := ht ω₀ hω₀
    obtain ⟨r, hr_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open ω₀ hω₀_U
    set B : Set ℂ := Metric.ball ω₀ r
    have hB_ne_V : (B ∩ V).Nonempty :=
      mem_closure_iff.mp hcl B Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
    have hB_sub_Z : B ⊆ Z := fun z hz ↦ ⟨hU_sub (hball_U hz), fun v hv ↦ by
      rw [← hγ.span_eq (hball_U hz)] at hv
      refine Submodule.span_induction ?_ (quatInner_zero_left x)
        (fun _ _ _ _ ha hb ↦ by rw [quatInner_add_left, ha, hb, add_zero])
        (fun q a _ ha ↦ by
          change quatInner (a <• unop q) x = 0; rw [quatInner_op_smul_left, ha, zero_mul]) hv
      rintro _ ⟨i, rfl⟩
      have hf := ((hγ.isRightHolomorphicOn i).mono hball_U).quatInner_const x
      exact hf.eqOn_of_eqOn_nonempty_open Metric.isOpen_ball (convex_ball ω₀ r).isPreconnected
        (isRightHolomorphicOn_const 0 B) Set.inter_subset_left
        (Metric.isOpen_ball.inter isOpen_interior) hB_ne_V
        (fun w hw ↦ (interior_subset hw.2).2 (γ i w) (hγ.apply_mem i (hball_U hw.1))) hz⟩
    exact interior_maximal hB_sub_Z Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
  have hΩ_sub_V : Ω ⊆ V := by
    have hU2_open : IsOpen (Ω \ V) := by
      have hEq : Ω \ V = Ω ∩ (closure V)ᶜ := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (hV_closed_in_Ω ω h1 hcl)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun hV ↦ h2 (subset_closure hV)⟩⟩
      rw [hEq]
      exact hΩ_open.inter isClosed_closure.isOpen_compl
    by_contra hnot
    obtain ⟨ω₁, hω₁_Ω, hω₁_notV⟩ := Set.not_subset.mp hnot
    obtain ⟨_, _, h1, _, h2⟩ := hΩ_conn.isPreconnected V (Ω \ V) isOpen_interior hU2_open
      (fun ω hω ↦ (em (ω ∈ V)).elim Or.inl fun h ↦ Or.inr ⟨hω, h⟩) hV_ne
      ⟨ω₁, hω₁_Ω, hω₁_Ω, hω₁_notV⟩
    exact h2 h1
  exact (quatClosedSpan_eq_top_iff _).mp hspan x fun y hy ↦ by
    obtain ⟨ω, hω, hyω⟩ := Set.mem_iUnion₂.mp hy
    exact (interior_subset (hΩ_sub_V hω)).2 y hyω

/-- Lemma 3.6: If $T \in B_n^s(\Omega_{\mathrm{red}})$ on a connected open set
$\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$, then $T \in B_n^s(\Delta)$ for
every nonempty open subset $\Delta \subseteq \Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.mono_subset
    {n : ℕ} {Ω_red Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hΔ_sub : Δ ⊆ Ω_red) (hΔ_open : IsOpen Δ) (hΔ_ne : Δ.Nonempty)
    (hT : IsQuatCowenDouglasRed n Ω_red T) :
    IsQuatCowenDouglasRed n Δ T := by
  have hcurve := hT.isRightHolomorphicCurve hΩ_open hIm
  rw [isQuatCowenDouglasRed_iff] at hT ⊢
  exact ⟨fun ω hω ↦ hT.1 ω (hΔ_sub hω), fun ω hω ↦ hT.2.1 ω (hΔ_sub hω),
    hcurve.quatClosedSpan_eq_top_of_subset hΩ_open hΩ_conn hT.2.2.1 hΔ_sub hΔ_open hΔ_ne,
    fun ω hω ↦ hT.2.2.2 ω (hΔ_sub hω)⟩

/-- Corollary 3.7: For $T \in B_n^s(\Omega_{\mathrm{red}})$ on a connected open set
$\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$, if a sequence
$\{\omega_k\}_{k \in \mathbb{N}}$ has an accumulation point $\omega_0 \in \Omega_{\mathrm{red}}$
(in particular when $\{\omega_k\} \subseteq \Omega_{\mathrm{red}}$), then
$\bigvee_{\mathbb{H}} \{\ker Q_{\omega_k}(T) \mid k \in \mathbb{N}\} = E$. -/
theorem IsQuatCowenDouglasRed.quatClosedSpan_ker_seq_eq_top
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT : IsQuatCowenDouglasRed n Ω_red T)
    {ω : ℕ → ℂ}
    (hacc : ∃ ω₀ ∈ Ω_red, AccPt ω₀ (Filter.principal (Set.range ω))) :
    quatClosedSpan (⋃ k : ℕ, (cowenDouglasCurve T (ω k) : Set E)) = ⊤ := by
  obtain ⟨ω₀, hω₀, hacc₀⟩ := hacc
  obtain ⟨r, hr_pos, hball_sub, γ, hγ⟩ := hT.exists_rightHolomorphicFrame_ball hΩ_open hIm hω₀
  have hTball := hT.mono_subset hΩ_open hΩ_conn hIm hball_sub Metric.isOpen_ball
    ⟨ω₀, Metric.mem_ball_self hr_pos⟩
  rw [quatClosedSpan_eq_top_iff]
  intro x hx
  refine (quatClosedSpan_eq_top_iff _).mp hTball.quatClosedSpan_ker_eq_top x fun y hy ↦ ?_
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hy
  rw [← cowenDouglasCurve_def, ← hγ.span_eq hz] at hyz
  refine Submodule.span_induction ?_ (quatInner_zero_left x)
    (fun _ _ _ _ ha hb ↦ by rw [quatInner_add_left, ha, hb, add_zero])
    (fun q a _ ha ↦ by
      change quatInner (a <• unop q) x = 0; rw [quatInner_op_smul_left, ha, zero_mul]) hyz
  rintro _ ⟨i, rfl⟩
  have hacc_inter : AccPt ω₀ (Filter.principal (Set.range ω ∩ Metric.ball ω₀ r)) := by
    rw [accPt_iff_frequently_nhdsNE] at hacc₀ ⊢
    exact (hacc₀.and_eventually (nhdsWithin_le_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)))).mono fun _ hw ↦ hw
  refine ((hγ.isRightHolomorphicOn i).quatInner_const x).eqOn_zero_of_accPt Metric.isOpen_ball
    (convex_ball ω₀ r).isPreconnected (Metric.mem_ball_self hr_pos) hacc_inter ?_ z hz
  rintro w ⟨⟨k, rfl⟩, hw_ball⟩
  exact hx (γ i (ω k)) (Set.mem_iUnion.mpr ⟨k, hγ.apply_mem i hw_ball⟩)

end ConnectednessAndAccumulation

/-! ### 5. Lemma 3.8, Lemma 3.10, Remark 3.9 & Remark 3.11: Derivative Identities and Bases -/

section DerivativeIdentitiesAndBases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem smul_coe_real_eq {x : E} (r : ℝ) : x <• (r : ℍ) = r • x := by
  rw [show (r : ℍ) = r • (1 : ℍ) from Algebra.algebraMap_eq_smul_one r,
    op_smul, smul_assoc, op_one, one_smul]

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem smul_op_mul_eq (x : E) (p q : ℍ) : (x <• p) <• q = x <• (p * q) := by
  rw [← mul_smul, ← op_mul]

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem clm_map_real_smul (L : E →L[ℍᵐᵒᵖ] E) (r : ℝ) (x : E) :
    L (r • x) = r • L x := by
  rw [← smul_coe_real_eq, L.map_smul, smul_coe_real_eq]

/-- Lemma 3.8, part 1: Every right holomorphic cross-section $\gamma$ of `cowenDouglasCurve T` on an
open set $\Delta \subseteq \mathbb{C}$ takes values in the right eigenspace
$\ker(T - \mathbf{I}\omega)$ for every $\omega \in \Delta$. -/
theorem IsRightHolomorphicSection.mem_rightEigenspace
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicSection (cowenDouglasCurve T) Δ γ)
    {ω : ℂ} (hω : ω ∈ Δ) :
    γ ω ∈ rightEigenspace T (ω : ℍ) := by
  have hev : (fun z : ℂ ↦ Quaternion.sQuadraticPencil (z : ℍ) T (γ z)) =ᶠ[𝓝 ω] (fun _ : ℂ ↦ 0) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Δ, hΔ.mem_nhds hω, fun z hz ↦ hγ.2 z hz⟩
  have hdbar0 : wirtingerDbar (fun z : ℂ ↦ Quaternion.sQuadraticPencil (z : ℍ) T (γ z)) ω = 0 := by
    rw [wirtingerDbar_def, hev.fderiv_eq, fderiv_const_apply]; simp
  rw [wirtingerDbar_sQuadraticPencil_apply T (hγ.1 ω hω)] at hdbar0
  exact sub_eq_zero.mp (neg_eq_zero.mp hdbar0)

variable [CompleteSpace E]

/-- Lemma 3.8, part 2: For a right holomorphic cross-section $\gamma$ of `cowenDouglasCurve T` on
open $\Delta$, $T\gamma^{(k+1)}(\omega) = \gamma^{(k+1)}(\omega)\omega +
(k+1)\gamma^{(k)}(\omega)$ for all $k \in \mathbb{N}$ and $\omega \in \Delta$. -/
theorem IsRightHolomorphicSection.apply_iteratedRightHolomDeriv_succ
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicSection (cowenDouglasCurve T) Δ γ)
    (k : ℕ) {ω : ℂ} (hω : ω ∈ Δ) :
    T (iteratedRightHolomDeriv (k + 1) γ ω) =
      iteratedRightHolomDeriv (k + 1) γ ω <• (ω : ℍ) +
        ((k + 1 : ℕ) : ℝ) • iteratedRightHolomDeriv k γ ω := by
  have heq : (fun z : ℂ ↦ T (γ z)) =ᶠ[𝓝 ω] (fun z : ℂ ↦ γ z <• (z : ℍ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Δ, hΔ.mem_nhds hω, fun z hz ↦ mem_rightEigenspace_iff.mp (hγ.mem_rightEigenspace hΔ hz)⟩
  have hLHS := iteratedRightHolomDeriv_comp_clm hΔ hγ.1 T (k + 1) hω
  have heqC : (fun z : ℂ ↦ ComplexRep.ofQuat (T (γ z))) =ᶠ[𝓝 ω]
      (fun z : ℂ ↦ ComplexRep.ofQuat (γ z <• (z : ℍ))) :=
    heq.fun_comp ComplexRep.ofQuat
  have hcongr : iteratedRightHolomDeriv (k + 1) (fun z : ℂ ↦ T (γ z)) ω =
      iteratedRightHolomDeriv (k + 1) (fun z : ℂ ↦ γ z <• (z : ℍ)) ω :=
    congrArg ComplexRep.toQuat (heqC.iteratedDeriv_eq (k + 1))
  rw [← hLHS, hcongr, iteratedRightHolomDeriv_op_smul_holom hΔ hγ.1 (g := fun z : ℂ ↦ z)
    differentiableOn_id (k + 1) hω, Finset.sum_range_succ, Finset.sum_range_succ]
  have hid2 : ∀ m : ℕ, iteratedDeriv (m + 2) (fun z : ℂ ↦ z) ω = 0 := fun m ↦ by
    rw [iteratedDeriv_succ', show deriv (fun z : ℂ ↦ z) = fun _ ↦ (1 : ℂ) from by ext z; simp,
      iteratedDeriv_const]; simp
  have hrest : ∑ i ∈ Finset.range k,
      ((k + 1).choose i : ℝ) •
        (iteratedRightHolomDeriv i γ ω <• ((iteratedDeriv (k + 1 - i) (fun z : ℂ ↦ z) ω : ℂ) : ℍ)) =
      0 := Finset.sum_eq_zero fun i hi ↦ by
    have hik : i < k := Finset.mem_range.mp hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k + 1 - i by omega)
    rw [hm, hid2 m, Quaternion.coeComplex_zero, op_zero, zero_smul, smul_zero]
  rw [hrest, zero_add, Nat.sub_self, show k + 1 - k = 1 by omega, iteratedDeriv_zero,
    iteratedDeriv_one, deriv_id'', Nat.choose_self, Nat.cast_one, one_smul,
    Nat.choose_succ_self_right, Quaternion.coeComplex_one, op_one, one_smul, add_comm]

/-- Lemma 3.8, part 3 ($k = 1$): $Q_\omega(T)\gamma'(\omega) = \gamma(\omega)(\omega -
\overline{\omega})$. -/
theorem IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_one
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicSection (cowenDouglasCurve T) Δ γ)
    {ω : ℂ} (hω : ω ∈ Δ) :
    Quaternion.sQuadraticPencil (ω : ℍ) T (iteratedRightHolomDeriv 1 γ ω) =
      γ ω <• ((ω : ℍ) - star (ω : ℍ)) := by
  have h1 := hγ.apply_iteratedRightHolomDeriv_succ hΔ 0 hω
  simp only [Nat.reduceAdd, Nat.cast_one, one_smul, iteratedRightHolomDeriv_zero] at h1
  have h0 : T (γ ω) = γ ω <• (ω : ℍ) := hγ.mem_rightEigenspace hΔ hω
  rw [sQuadraticPencil_apply_eq_rightShift_comp_star, h1, add_sub_cancel_left, h0, ← sub_smul,
    ← op_sub]

/-- Lemma 3.8, part 3 ($k + 2$):
$Q_\omega(T)\gamma^{(k+2)}(\omega) = (k+2)(k+1)\gamma^{(k)}(\omega) +
(k+2)\gamma^{(k+1)}(\omega)(\omega - \overline{\omega})$. -/
theorem IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_add_two
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicSection (cowenDouglasCurve T) Δ γ)
    (k : ℕ) {ω : ℂ} (hω : ω ∈ Δ) :
    Quaternion.sQuadraticPencil (ω : ℍ) T (iteratedRightHolomDeriv (k + 2) γ ω) =
      (((k + 2) * (k + 1) : ℕ) : ℝ) • iteratedRightHolomDeriv k γ ω +
        ((k + 2 : ℕ) : ℝ) • (iteratedRightHolomDeriv (k + 1) γ ω <• ((ω : ℍ) - star (ω : ℍ))) := by
  have h2 := hγ.apply_iteratedRightHolomDeriv_succ hΔ (k + 1) hω
  have h1 := hγ.apply_iteratedRightHolomDeriv_succ hΔ k hω
  rw [sQuadraticPencil_apply_eq_rightShift_comp_star, h2, add_sub_cancel_left,
    clm_map_real_smul, h1, smul_add]
  have hcomm : (((k + 2 : ℕ) : ℝ) • iteratedRightHolomDeriv (k + 1) γ ω) <• star (ω : ℍ) =
      ((k + 2 : ℕ) : ℝ) • (iteratedRightHolomDeriv (k + 1) γ ω <• star (ω : ℍ)) :=
    smul_comm (op (star (ω : ℍ))) ((k + 2 : ℕ) : ℝ) _
  rw [hcomm, smul_smul, ← Nat.cast_mul, add_sub_right_comm, ← smul_sub, ← sub_smul, ← op_sub,
    add_comm]

/-- Remark 3.9, part 1: For $j < k$, $Q_\omega(T)^k \gamma^{(j)}(\omega) = 0$. -/
theorem IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicSection (cowenDouglasCurve T) Δ γ)
    {j k : ℕ} (hjk : j < k) {ω : ℂ} (hω : ω ∈ Δ) :
    ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ k) (iteratedRightHolomDeriv j γ ω) = 0 := by
  induction k generalizing j with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    change ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ k)
      (Quaternion.sQuadraticPencil (ω : ℍ) T (iteratedRightHolomDeriv j γ ω)) = 0
    match j with
    | 0 =>
      have h0 : Quaternion.sQuadraticPencil (ω : ℍ) T (γ ω) = 0 := hγ.2 ω hω
      rw [iteratedRightHolomDeriv_zero, h0, map_zero]
    | 1 =>
      rw [hγ.sQuadraticPencil_iteratedRightHolomDeriv_one hΔ hω,
        ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ k).map_smul,
        ← iteratedRightHolomDeriv_zero γ ω, ih (by omega), smul_zero]
    | m + 2 =>
      rw [hγ.sQuadraticPencil_iteratedRightHolomDeriv_add_two hΔ m hω, map_add,
        clm_map_real_smul, clm_map_real_smul,
        ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ k).map_smul,
        ih (by omega), ih (by omega), smul_zero, smul_zero, smul_zero, add_zero]

/-- Remark 3.9, part 2: For every $k \in \mathbb{N}$,
$Q_\omega(T)^k \gamma^{(k)}(\omega) = k!\, \gamma(\omega)(\omega - \overline{\omega})^k$. -/
theorem IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_self
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicSection (cowenDouglasCurve T) Δ γ)
    (k : ℕ) {ω : ℂ} (hω : ω ∈ Δ) :
    ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ k) (iteratedRightHolomDeriv k γ ω) =
      (k.factorial : ℝ) • (γ ω <• ((ω : ℍ) - star (ω : ℍ)) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ k)
      (Quaternion.sQuadraticPencil (ω : ℍ) T (iteratedRightHolomDeriv (k + 1) γ ω)) = _
    cases k with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, Nat.reduceAdd, Nat.factorial_one, Nat.cast_one,
        one_smul, pow_one]
      exact hγ.sQuadraticPencil_iteratedRightHolomDeriv_one hΔ hω
    | succ m =>
      rw [hγ.sQuadraticPencil_iteratedRightHolomDeriv_add_two hΔ m hω, map_add,
        clm_map_real_smul, clm_map_real_smul,
        ((Quaternion.sQuadraticPencil (ω : ℍ) T) ^ (m + 1)).map_smul,
        hγ.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero hΔ (Nat.lt_succ_self m) hω,
        smul_zero, zero_add, ih]
      have hcomm : (((m + 1).factorial : ℝ) • (γ ω <• ((ω : ℍ) - star (ω : ℍ)) ^ (m + 1))) <•
            ((ω : ℍ) - star (ω : ℍ)) =
          ((m + 1).factorial : ℝ) • ((γ ω <• ((ω : ℍ) - star (ω : ℍ)) ^ (m + 1)) <•
            ((ω : ℍ) - star (ω : ℍ))) :=
        smul_comm (op ((ω : ℍ) - star (ω : ℍ))) ((m + 1).factorial : ℝ) _
      rw [hcomm, smul_smul, smul_op_mul_eq, ← pow_succ, Nat.factorial_succ (m + 1), Nat.cast_mul]

/-- Remark 3.9, derivative-span theorem for general right holomorphic curves: if $t$ is a right
holomorphic curve over a connected open set $\Omega$ with total closed span $E$, then for any local
frame $\gamma$ on open $\Delta \subseteq \Omega$ and any $\omega_0 \in \Delta$, the iterated
derivatives $\{\gamma_i^{(m)}(\omega_0)\}$ have dense right quaternionic linear span in $E$. -/
theorem IsRightHolomorphicCurve.quatClosedSpan_iteratedDeriv_eq_top
    {n : ℕ} {Ω Δ : Set ℂ} {t : ℂ → Submodule ℍᵐᵒᵖ E} {γ : Fin n → ℂ → E} {ω₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (ht : IsRightHolomorphicCurve n Ω t)
    (hspan : quatClosedSpan (⋃ ω ∈ Ω, (t ω : Set E)) = ⊤)
    (hΔ_sub : Δ ⊆ Ω) (hΔ_open : IsOpen Δ) (hω₀ : ω₀ ∈ Δ)
    (hγ : RightHolomorphicFrame t Δ n γ) :
    quatClosedSpan
      (Set.range (fun p : ℕ × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀)) = ⊤ := by
  obtain ⟨r, hr_pos, hball_Δ⟩ := Metric.isOpen_iff.mp hΔ_open ω₀ hω₀
  have hball_span := ht.quatClosedSpan_eq_top_of_subset hΩ_open hΩ_conn hspan
    (hball_Δ.trans hΔ_sub) Metric.isOpen_ball ⟨ω₀, Metric.mem_ball_self hr_pos⟩
  rw [quatClosedSpan_eq_top_iff]
  intro x hx
  refine (quatClosedSpan_eq_top_iff _).mp hball_span x fun y hy ↦ ?_
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hy
  rw [← hγ.span_eq (hball_Δ hz)] at hyz
  refine Submodule.span_induction ?_ (quatInner_zero_left x)
    (fun _ _ _ _ ha hb ↦ by rw [quatInner_add_left, ha, hb, add_zero])
    (fun q a _ ha ↦ by
      change quatInner (a <• unop q) x = 0; rw [quatInner_op_smul_left, ha, zero_mul]) hyz
  rintro _ ⟨i, rfl⟩
  have hf : IsRightHolomorphicOn (fun w ↦ quatInner (γ i w) x) (Metric.ball ω₀ r) :=
    ((hγ.isRightHolomorphicOn i).mono hball_Δ).quatInner_const x
  refine hf.eqOn_zero_of_iteratedRightHolomDeriv_eq_zero
    Metric.isOpen_ball (convex_ball ω₀ r).isPreconnected (Metric.mem_ball_self hr_pos) ?_ z hz
  intro m
  rw [iteratedRightHolomDeriv_quatInner_const Metric.isOpen_ball
    ((hγ.isRightHolomorphicOn i).mono hball_Δ) x m (Metric.mem_ball_self hr_pos)]
  exact hx _ ⟨(m, i), rfl⟩

/-- Lemma 3.10, linear independence part: For any right holomorphic frame $\gamma$ of
`cowenDouglasCurve T` over an open set $\Delta$ and any $\omega_0 \in \Delta$ with
$\mathrm{Im}(\omega_0) \neq 0$, the iterated derivatives
$\{\gamma_i^{(j)}(\omega_0) \mid 0 \le j < k,\ 1 \le i \le n\}$ are right
$\mathbb{H}$-linearly independent. -/
theorem RightHolomorphicFrame.linearIndependent_iteratedRightHolomDeriv
    {n : ℕ} {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : Fin n → ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ n γ)
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (k : ℕ) :
    LinearIndependent ℍᵐᵒᵖ (fun p : Fin k × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀) := by
  set Q : E →L[ℍᵐᵒᵖ] E := Quaternion.sQuadraticPencil (ω₀ : ℍ) T
  have hd_ne : (ω₀ : ℍ) - star (ω₀ : ℍ) ≠ 0 := fun h0 ↦
    hω₀_im (by have him := congrArg QuaternionAlgebra.imI h0; simp at him; linarith)
  have hli0 : LinearIndependent ℍᵐᵒᵖ (fun i : Fin n ↦ γ i ω₀) := hγ.linearIndependent hω₀
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero_desc : ∀ m : ℕ, ∀ j : Fin k, k - m ≤ (j : ℕ) → ∀ i : Fin n, c (j, i) = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj i
      by_cases hlt : k - m ≤ (j : ℕ)
      · exact ih j hlt i
      · have hQpow : (Q ^ (j : ℕ)) (∑ p : Fin k × Fin n,
            c p • iteratedRightHolomDeriv p.1 (γ p.2) ω₀) = 0 := by rw [hc, map_zero]
        rw [map_sum] at hQpow
        have hterm : ∀ p : Fin k × Fin n,
            (Q ^ (j : ℕ)) (c p • iteratedRightHolomDeriv p.1 (γ p.2) ω₀) =
              if p.1 = j then
                (((j : ℕ).factorial : ℝ) •
                  (γ p.2 ω₀ <• ((ω₀ : ℍ) - star (ω₀ : ℍ)) ^ (j : ℕ))) <• unop (c p)
              else 0 := by
          intro p
          rw [(Q ^ (j : ℕ)).map_smul]
          by_cases hpj : (p.1 : ℕ) < (j : ℕ)
          · have hne : p.1 ≠ j := fun h ↦ by omega
            have hsec := hγ.isRightHolomorphicSection p.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
              hsec.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero hΔ hpj hω₀, smul_zero]
          · by_cases hpeq : p.1 = j
            · subst hpeq
              have hsec := hγ.isRightHolomorphicSection p.2
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                hsec.sQuadraticPencil_pow_iteratedRightHolomDeriv_self hΔ (p.1 : ℕ) hω₀]
              rfl
            · have hgt : k - m ≤ (p.1 : ℕ) := by
                have : (p.1 : ℕ) ≠ (j : ℕ) := fun h ↦ hpeq (Fin.ext h); omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpeq), ih p.1 hgt p.2, zero_smul]
        simp_rw [hterm] at hQpow
        have hcollapse :
            ∑ p : Fin k × Fin n,
              (if p.1 = j then
                (((j : ℕ).factorial : ℝ) •
                  (γ p.2 ω₀ <• ((ω₀ : ℍ) - star (ω₀ : ℍ)) ^ (j : ℕ))) <• unop (c p)
              else 0) =
            ∑ i' : Fin n,
              (((j : ℕ).factorial : ℝ) •
                (γ i' ω₀ <• ((ω₀ : ℍ) - star (ω₀ : ℍ)) ^ (j : ℕ))) <• unop (c (j, i')) := by
          rw [Fintype.sum_prod_type]
          trans ∑ x : Fin k, if x = j then
              ∑ y : Fin n,
                (((j : ℕ).factorial : ℝ) •
                  (γ y ω₀ <• ((ω₀ : ℍ) - star (ω₀ : ℍ)) ^ (j : ℕ))) <• unop (c (x, y))
            else 0
          · refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
          · simp
        rw [hcollapse] at hQpow
        have hsum_j :
            ∑ i' : Fin n,
              op ((((j : ℕ).factorial : ℝ) : ℍ) *
                (((ω₀ : ℍ) - star (ω₀ : ℍ)) ^ (j : ℕ)) * unop (c (j, i'))) • γ i' ω₀ = 0 := by
          refine Eq.trans ?_ hQpow
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [smul_comm (op (unop (c (j, i')))) ((j : ℕ).factorial : ℝ),
            ← smul_coe_real_eq, smul_op_mul_eq, smul_op_mul_eq]
          congr 1; rw [mul_assoc, Quaternion.coe_commutes, ← mul_assoc]
        have hprod0 : (((j : ℕ).factorial : ℝ) : ℍ) *
            (((ω₀ : ℍ) - star (ω₀ : ℍ)) ^ (j : ℕ)) * unop (c (j, i)) = 0 :=
          congrArg unop (Fintype.linearIndependent_iff.mp hli0 _ hsum_j i)
        have hfac0 : ((((j : ℕ).factorial : ℝ) : ℍ)) ≠ 0 := fun h ↦ by
          have hre := congrArg QuaternionAlgebra.re h; simp [Nat.factorial_ne_zero] at hre
        exact unop_injective
          ((mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hfac0 (pow_ne_zero _ hd_ne)))
  exact fun p ↦ hzero_desc k p.1 (by simp) p.2

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E] in
/-- Helper proving `Module.rank ℍᵐᵒᵖ (ker (Q ^ k)) = k * n` for any surjective operator `Q` whose
kernel has rank `n`. -/
private theorem rank_ker_pow_of_surj_rank {n : ℕ} (Q : E →L[ℍᵐᵒᵖ] E)
    (hQ_surj : Function.Surjective Q)
    (hQ_rank : Module.rank ℍᵐᵒᵖ (LinearMap.ker (Q : E →ₗ[ℍᵐᵒᵖ] E)) = (n : Cardinal)) (k : ℕ) :
    Module.rank ℍᵐᵒᵖ (LinearMap.ker ((Q ^ k : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
      ((k * n : ℕ) : Cardinal) := by
  induction k with
  | zero =>
    rw [show LinearMap.ker ((Q ^ 0 : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = ⊥ by
      rw [pow_zero]; exact LinearMap.ker_id, rank_subsingleton', Nat.zero_mul, Nat.cast_zero]
  | succ k ih =>
    let f : LinearMap.ker ((Q ^ (k + 1) : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) →ₗ[ℍᵐᵒᵖ]
        LinearMap.ker ((Q ^ k : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :=
      { toFun := fun v ↦ ⟨Q v.1, by
          rw [LinearMap.mem_ker]
          have hv : (Q ^ (k + 1)) v.1 = 0 := v.2
          have hstep : (Q ^ k) (Q v.1) = (Q ^ (k + 1)) v.1 := by
            change ((Q ^ k) * Q) v.1 = (Q ^ (k + 1)) v.1; rw [← pow_succ]
          exact hstep.trans hv⟩
        map_add' := fun u v ↦ Subtype.ext (map_add Q u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul Q c u.1) }
    have hf_surj : Function.Surjective f := fun w ↦ by
      obtain ⟨u, hu⟩ := hQ_surj w.1
      refine ⟨⟨u, ?_⟩, Subtype.ext hu⟩
      rw [LinearMap.mem_ker]
      change (Q ^ (k + 1)) u = 0; rw [pow_succ]; change (Q ^ k) (Q u) = 0; rw [hu]; exact w.2
    let eKer : LinearMap.ker f ≃ₗ[ℍᵐᵒᵖ] LinearMap.ker (Q : E →ₗ[ℍᵐᵒᵖ] E) :=
      { toFun := fun v ↦ ⟨v.1.1, congrArg Subtype.val v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, by
            rw [LinearMap.mem_ker]
            change (Q ^ (k + 1)) v.1 = 0; rw [pow_succ]; change (Q ^ k) (Q v.1) = 0
            have hv0 : Q v.1 = 0 := v.2; rw [hv0, map_zero]⟩, Subtype.ext v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrn := LinearMap.rank_range_add_rank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, rank_top, eKer.rank_eq, ih, hQ_rank] at hrn
    rw [← hrn, Nat.add_mul, Nat.one_mul, Nat.cast_add]

omit [CompleteSpace E] in
/-- Lemma 3.10, rank part: For $T \in B_n^s(\Omega_{\mathrm{red}})$, $\omega_0 \in
\Omega_{\mathrm{red}}$, and $k \in \mathbb{N}$,
$\mathrm{rank}_{\mathbb{H}^{\mathrm{op}}} \ker Q_{\omega_0}(T)^k = k n$. -/
theorem IsQuatCowenDouglasRed.rank_ker_sQuadraticPencil_pow
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω_red) (k : ℕ) :
    Module.rank ℍᵐᵒᵖ
      (LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E)) = ((k * n : ℕ) : Cardinal) :=
  rank_ker_pow_of_surj_rank (Quaternion.sQuadraticPencil (ω₀ : ℍ) T)
    (hT.surjective hω₀) (hT.rank_ker_eq hω₀) k

/-- Helper proving that the derivatives of a local frame span `ker Q_{ω₀}(T)^k` given only
surjectivity and rank-`n` kernel at `ω₀`. -/
private theorem span_iteratedRightHolomDeriv_eq_ker_pow_of_surj_rank
    {n : ℕ} {Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ : Fin n → ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ n γ)
    {ω₀ : ℂ} (hω₀_Δ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0)
    (hsurj : Function.Surjective (Quaternion.sQuadraticPencil (ω₀ : ℍ) T : E →L[ℍᵐᵒᵖ] E))
    (hrank : Module.rank ℍᵐᵒᵖ (cowenDouglasCurve T ω₀) = (n : Cardinal)) (k : ℕ) :
    Submodule.span ℍᵐᵒᵖ
        (Set.range (fun p : Fin k × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀)) =
      LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E) := by
  have hle : Submodule.span ℍᵐᵒᵖ
      (Set.range (fun p : Fin k × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀)) ≤
      LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, i⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (hγ.isRightHolomorphicSection i).sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero
      hΔ j.isLt hω₀_Δ
  have hrank_k := rank_ker_pow_of_surj_rank (Quaternion.sQuadraticPencil (ω₀ : ℍ) T) hsurj hrank k
  have : FiniteDimensional ℍᵐᵒᵖ
      (LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E)) :=
    Module.rank_lt_aleph0_iff.mp (hrank_k.trans_lt Cardinal.natCast_lt_aleph0)
  have hli := hγ.linearIndependent_iteratedRightHolomDeriv hΔ hω₀_Δ hω₀_im k
  have hfin_span : Module.finrank ℍᵐᵒᵖ (Submodule.span ℍᵐᵒᵖ
      (Set.range (fun p : Fin k × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀))) = k * n := by
    rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hfin_ker : Module.finrank ℍᵐᵒᵖ
      (LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E)) = k * n := by
    rw [Module.finrank, hrank_k, Cardinal.toNat_natCast]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin_ker.symm)

/-- Lemma 3.10: For $T \in B_n^s(\Omega_{\mathrm{red}})$ and any right
holomorphic frame $\gamma$ of `cowenDouglasCurve T` on open $\Delta \subseteq \Omega_{\mathrm{red}}$
containing $\omega_0$ with $\mathrm{Im}(\omega_0) \neq 0$, the iterated derivatives
$\{\gamma_i^{(j)}(\omega_0) \mid 0 \le j < k,\ 1 \le i \le n\}$ span
$\ker Q_{\omega_0}(T)^k$. -/
theorem RightHolomorphicFrame.span_iteratedRightHolomDeriv_eq_ker_pow
    {n : ℕ} {Ω_red Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ : Fin n → ℂ → E}
    (hT : IsQuatCowenDouglasRed n Ω_red T)
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ n γ)
    {ω₀ : ℂ} (hω₀_Ω : ω₀ ∈ Ω_red) (hω₀_Δ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (k : ℕ) :
    Submodule.span ℍᵐᵒᵖ
        (Set.range (fun p : Fin k × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀)) =
      LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E) :=
  span_iteratedRightHolomDeriv_eq_ker_pow_of_surj_rank hΔ hγ hω₀_Δ hω₀_im
    (hT.surjective hω₀_Ω) (hT.rank_ker_eq hω₀_Ω) k

/-- Remark 3.9, generalized-kernel span: For $T \in B_n^s(\Omega_{\mathrm{red}})$ and any
$\omega_0 \in \Omega_{\mathrm{red}}$,
$\bigvee_{k=1}^{\infty} \ker Q_{\omega_0}(T)^k = E$. -/
theorem IsQuatCowenDouglasRed.quatClosedSpan_iUnion_ker_pow_eq_top
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω_red) :
    quatClosedSpan (⋃ k : ℕ,
      (LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ (k + 1) : E →L[ℍᵐᵒᵖ] E) :
        E →ₗ[ℍᵐᵒᵖ] E) : Set E)) = ⊤ := by
  obtain ⟨r, hr_pos, hball_sub, γ, hγ⟩ := hT.exists_rightHolomorphicFrame_ball hΩ_open hIm hω₀
  have hderiv := (hT.isRightHolomorphicCurve hΩ_open hIm).quatClosedSpan_iteratedDeriv_eq_top
    hΩ_open hΩ_conn hT.quatClosedSpan_ker_eq_top hball_sub Metric.isOpen_ball
    (Metric.mem_ball_self hr_pos) hγ
  have hsub : Set.range (fun p : ℕ × Fin n ↦ iteratedRightHolomDeriv p.1 (γ p.2) ω₀) ⊆
      ⋃ k : ℕ, (LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ (k + 1) :
        E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) : Set E) := by
    rintro _ ⟨⟨k, i⟩, rfl⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (hγ.isRightHolomorphicSection i).sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero
      Metric.isOpen_ball (Nat.lt_succ_self k) (Metric.mem_ball_self hr_pos)
  refine eq_top_iff.mpr ?_
  rw [← hderiv, quatClosedSpan_def, quatClosedSpan_def]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono hsub)

/-- Remark 3.9, equivalence of condition (c) in Definition 1.3: given (a'), (b'), and (d') on a
connected open set $\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$ and a fixed
point $\omega_0 \in \Omega_{\mathrm{red}}$, $T \in B_n^s(\Omega_{\mathrm{red}})$ holds if and only
if $\bigvee_{k=1}^{\infty} \ker Q_{\omega_0}(T)^k = E$. -/
theorem isQuatCowenDouglasRed_iff_ker_pow_span
    {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {ω₀ : ℂ}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0) (hω₀ : ω₀ ∈ Ω_red)
    (ha : ∀ ω ∈ Ω_red, (ω : ℍ) ∈ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T)
    (hb : ∀ ω ∈ Ω_red,
      LinearMap.range ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = ⊤)
    (hd : ∀ ω ∈ Ω_red,
      Module.rank ℍᵐᵒᵖ
        (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
        (n : Cardinal)) :
    IsQuatCowenDouglasRed n Ω_red T ↔
      quatClosedSpan (⋃ k : ℕ,
        (LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ (k + 1) : E →L[ℍᵐᵒᵖ] E) :
          E →ₗ[ℍᵐᵒᵖ] E) : Set E)) = ⊤ := by
  constructor
  · intro hT
    exact hT.quatClosedSpan_iUnion_ker_pow_eq_top hΩ_open hΩ_conn hIm hω₀
  · intro hker_span
    rw [isQuatCowenDouglasRed_iff]
    refine ⟨ha, hb, ?_, hd⟩
    obtain ⟨r, hr_pos, hball_Ω, γ, hγ⟩ :=
      exists_rightHolomorphicFrame_ball_of_surj_rank hΩ_open hIm
        (fun ω hω ↦ LinearMap.range_eq_top.mp (hb ω hω)) hd hω₀
    rw [quatClosedSpan_eq_top_iff]
    intro y hy
    have hy_deriv : ∀ m : ℕ, ∀ i : Fin n,
        quatInner (iteratedRightHolomDeriv m (γ i) ω₀) y = 0 := by
      intro m i
      rw [← iteratedRightHolomDeriv_quatInner_const Metric.isOpen_ball
        (hγ.isRightHolomorphicOn i) y m (Metric.mem_ball_self hr_pos)]
      have hzero_on : (fun w ↦ quatInner (γ i w) y) =ᶠ[𝓝 ω₀] fun _ ↦ 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball ω₀ r,
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos), fun w hw ↦
            hy (γ i w) (Set.mem_biUnion (hball_Ω hw) (hγ.apply_mem i hw))⟩
      have hzeroC : (fun w ↦ ComplexRep.ofQuat (quatInner (γ i w) y)) =ᶠ[𝓝 ω₀]
          fun _ ↦ (0 : ComplexRep ℍ) := hzero_on.fun_comp ComplexRep.ofQuat
      rw [iteratedRightHolomDeriv_def, hzeroC.iteratedDeriv_eq m, iteratedDeriv_const]
      split_ifs <;> simp
    refine (quatClosedSpan_eq_top_iff _).mp hker_span y fun v hv ↦ ?_
    obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp hv
    have hspan_k := span_iteratedRightHolomDeriv_eq_ker_pow_of_surj_rank Metric.isOpen_ball hγ
      (Metric.mem_ball_self hr_pos) (hIm ω₀ hω₀) (LinearMap.range_eq_top.mp (hb ω₀ hω₀))
      (hd ω₀ hω₀) (k + 1)
    rw [SetLike.mem_coe, ← hspan_k] at hvk
    refine Submodule.span_induction ?_ (quatInner_zero_left y)
      (fun a b _ _ ha' hb' ↦ by rw [quatInner_add_left, ha', hb', add_zero])
      (fun q a _ ha' ↦ by
        change quatInner (a <• unop q) y = 0
        rw [quatInner_op_smul_left, ha', zero_mul]) hvk
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact hy_deriv j i

/-- Remark 3.11: In rank $n = 1$, for a right holomorphic frame $\gamma : \mathbb{C} \to E$ of
$T \in B_1^s(\Omega_{\mathrm{red}})$ near $\omega_0 \in \Omega_{\mathrm{red}}$
($\mathrm{Im}(\omega_0) \neq 0$), the basis $b_j = \gamma^{(j)}(\omega_0)$ ($0 \le j < k$) of
$\ker Q_{\omega_0}(T)^k$ gives $Q_{\omega_0}(T)$ the upper-bidiagonal coordinate formula
with superdiagonal entries $j(\omega_0 - \overline{\omega}_0)$ and second-superdiagonal entries
$j(j - 1)$. -/
theorem sQuadraticPencil_rankOne_basis_repr
    {Ω_red Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ : ℂ → E}
    (hT : IsQuatCowenDouglasRed 1 Ω_red T)
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀_Ω : ω₀ ∈ Ω_red) (hω₀_Δ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (k : ℕ) :
    let K := LinearMap.ker (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k : E →L[ℍᵐᵒᵖ] E) :
      E →ₗ[ℍᵐᵒᵖ] E)
    ∃ b : Module.Basis (Fin k) ℍᵐᵒᵖ K,
      (∀ j : Fin k, (b j : E) = iteratedRightHolomDeriv j γ ω₀) ∧
      ∀ (i j : Fin k),
        unop (b.repr ⟨Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b j : E), by
          rw [LinearMap.mem_ker]
          have hmem : ((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k) (b j : E) = 0 := (b j).2
          change ((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k)
            (Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b j : E)) = 0
          have hcomm : ((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k)
              (Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b j : E)) =
              Quaternion.sQuadraticPencil (ω₀ : ℍ) T
                (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k) (b j : E)) := by
            change (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k) *
              Quaternion.sQuadraticPencil (ω₀ : ℍ) T) (b j : E) =
              (Quaternion.sQuadraticPencil (ω₀ : ℍ) T *
                ((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k)) (b j : E)
            rw [pow_mul_comm']
          rw [hcomm, hmem, map_zero]⟩ i) =
        if (j : ℕ) = (i : ℕ) + 1 then
          ((j : ℕ) : ℝ) • ((ω₀ : ℍ) - star (ω₀ : ℍ))
        else if (j : ℕ) = (i : ℕ) + 2 then
          (((j : ℕ) * ((j : ℕ) - 1) : ℕ) : ℍ)
        else 0 := by
  intro K
  have hsec := hγ.isRightHolomorphicSection 0
  have hv_mem : ∀ j : Fin k, iteratedRightHolomDeriv j γ ω₀ ∈ K := fun j ↦ by
    rw [LinearMap.mem_ker]
    exact hsec.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero hΔ j.isLt hω₀_Δ
  let v : Fin k → K := fun j ↦ ⟨iteratedRightHolomDeriv j γ ω₀, hv_mem j⟩
  have hli_prod := hγ.linearIndependent_iteratedRightHolomDeriv hΔ hω₀_Δ hω₀_im k
  have hli_v : LinearIndependent ℍᵐᵒᵖ v :=
    LinearIndependent.of_comp K.subtype
      (hli_prod.comp (fun j : Fin k ↦ (j, 0)) fun _ _ h ↦ congrArg Prod.fst h)
  have hspan_v : ⊤ ≤ Submodule.span ℍᵐᵒᵖ (Set.range v) := by
    intro x _
    have hspan_prod := hγ.span_iteratedRightHolomDeriv_eq_ker_pow hT hΔ hω₀_Ω hω₀_Δ hω₀_im k
    have hx : (x : E) ∈ Submodule.span ℍᵐᵒᵖ
        (Set.range (fun p : Fin k × Fin 1 ↦ iteratedRightHolomDeriv p.1 γ ω₀)) :=
      hspan_prod.symm ▸ x.2
    have hrange_eq : Set.range (fun p : Fin k × Fin 1 ↦ iteratedRightHolomDeriv p.1 γ ω₀) =
        K.subtype '' Set.range v := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Prod.exists, Fin.exists_fin_one]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨v j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
    rw [hrange_eq, ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact K.subtype_injective hyx ▸ hy
  let b : Module.Basis (Fin k) ℍᵐᵒᵖ K := Module.Basis.mk hli_v hspan_v
  have hb_val : ∀ j : Fin k, (b j : E) = iteratedRightHolomDeriv j γ ω₀ := fun j ↦ by
    simp [b, v]
  have hQ_inv : ∀ x : K, Quaternion.sQuadraticPencil (ω₀ : ℍ) T (x : E) ∈ K := fun x ↦ by
    rw [LinearMap.mem_ker]
    have hmem : ((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k) (x : E) = 0 := x.2
    change (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k) *
      Quaternion.sQuadraticPencil (ω₀ : ℍ) T) (x : E) = 0
    rw [pow_mul_comm']
    change Quaternion.sQuadraticPencil (ω₀ : ℍ) T
      (((Quaternion.sQuadraticPencil (ω₀ : ℍ) T) ^ k) (x : E)) = 0
    rw [hmem, map_zero]
  refine ⟨b, hb_val, fun i j ↦ ?_⟩
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 =>
    have hw0 : (⟨Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b ⟨0, hjv⟩ : E),
        hQ_inv (b ⟨0, hjv⟩)⟩ : K) = 0 := Subtype.ext <| by
      change Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b ⟨0, hjv⟩ : E) = 0
      rw [hb_val, iteratedRightHolomDeriv_zero]; exact hsec.2 ω₀ hω₀_Δ
    rw [hw0, map_zero]; simp
  | 1 =>
    let j0 : Fin k := ⟨0, by omega⟩
    have hw1 : (⟨Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b ⟨1, hjv⟩ : E),
        hQ_inv (b ⟨1, hjv⟩)⟩ : K) = op ((ω₀ : ℍ) - star (ω₀ : ℍ)) • b j0 := Subtype.ext <| by
      change Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b ⟨1, hjv⟩ : E) =
        (b j0 : E) <• ((ω₀ : ℍ) - star (ω₀ : ℍ))
      rw [hb_val, hb_val, iteratedRightHolomDeriv_zero]
      exact hsec.sQuadraticPencil_iteratedRightHolomDeriv_one hΔ hω₀_Δ
    rw [hw1, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hi0 : i = j0
    · subst hi0; simp [j0]
    · have hi_ne : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hi0))]; simp [hi_ne]
  | m + 2 =>
    let jm : Fin k := ⟨m, by omega⟩
    let jm1 : Fin k := ⟨m + 1, by omega⟩
    have hw2 : (⟨Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b ⟨m + 2, hjv⟩ : E),
        hQ_inv (b ⟨m + 2, hjv⟩)⟩ : K) =
        op ((((m + 2) * (m + 1) : ℕ) : ℍ)) • b jm +
          op (((m + 2 : ℕ) : ℝ) • ((ω₀ : ℍ) - star (ω₀ : ℍ))) • b jm1 := Subtype.ext <| by
      change Quaternion.sQuadraticPencil (ω₀ : ℍ) T (b ⟨m + 2, hjv⟩ : E) =
        (b jm : E) <• ((((m + 2) * (m + 1) : ℕ) : ℍ)) +
          (b jm1 : E) <• (((m + 2 : ℕ) : ℝ) • ((ω₀ : ℍ) - star (ω₀ : ℍ)))
      rw [hb_val, hb_val, hb_val,
        hsec.sQuadraticPencil_iteratedRightHolomDeriv_add_two hΔ m hω₀_Δ]
      congr 1
      · change (((m + 2) * (m + 1) : ℕ) : ℝ) • iteratedRightHolomDeriv m γ ω₀ =
          iteratedRightHolomDeriv m γ ω₀ <• (((((m + 2) * (m + 1) : ℕ) : ℝ) : ℍ))
        exact (smul_coe_real_eq _).symm
      · rw [op_smul, smul_assoc]
    rw [hw2, map_add, map_smul, map_smul, b.repr_self, b.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : (m + 2 : ℕ) = (i : ℕ) + 1
    · have him1 : jm1 = i := Fin.ext (by dsimp [jm1]; omega)
      have him : jm ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [jm] at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him), ite_eq_left_iff.mpr (fun h ↦ absurd him1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]; simp
    · by_cases h2 : (m + 2 : ℕ) = (i : ℕ) + 2
      · have him : jm = i := Fin.ext (by dsimp [jm]; omega)
        have him1 : jm1 ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [jm1] at this; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd him h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h him1), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]; simp
      · have him : jm ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [jm] at this; omega
        have him1 : jm1 ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [jm1] at this; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him),
          ite_eq_right_iff.mpr (fun h ↦ absurd h him1), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; simp

end DerivativeIdentitiesAndBases

/-! ### 6. Reusable Unitary Extension from Quaternionic Inner-Product Preservation -/

section UnitaryExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

omit [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E] in
private theorem quatInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    quatInner (∑ a ∈ s, f a) y = ∑ a ∈ s, quatInner (f a) y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quatInner_add_left, ih]

omit [CompleteSpace E] in
private theorem quatInner_sum_right {ι : Type*} (x : E) (s : Finset ι) (g : ι → E) :
    quatInner x (∑ b ∈ s, g b) = ∑ b ∈ s, quatInner x (g b) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quatInner_add_right, ih]

/-- Unitary extension from inner-product preservation: if two families $v, w : \iota \to E$ in a
complete quaternionic Hilbert space each have dense right quaternionic linear span and satisfy
$\langle w_a, w_b \rangle_{\mathbb{H}} = \langle v_a, v_b \rangle_{\mathbb{H}}$ for all $a, b$,
then there exists a unique quaternionic unitary operator $U : E \to_L[\mathbb{H}^{\mathrm{op}}] E$
such that $U(v_a) = w_a$ for every $a \in \iota$. -/
theorem existsUnique_quatUnitary_of_quatInner_eq
    {ι : Type*} {v w : ι → E}
    (hv : quatClosedSpan (Set.range v) = ⊤)
    (hw : quatClosedSpan (Set.range w) = ⊤)
    (hinner : ∀ a b : ι, quatInner (w a) (w b) = quatInner (v a) (v b)) :
    ∃! U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧ ∀ a : ι, U (v a) = w a := by
  have : IsBoundedSMul ℍᵐᵒᵖ E := IsBoundedSMul.of_norm_smul_le fun q x ↦ (norm_smul q x).le
  let S : Submodule ℍᵐᵒᵖ E := Submodule.span ℍᵐᵒᵖ (Set.range v)
  let lv : (ι →₀ ℍᵐᵒᵖ) →ₗ[ℍᵐᵒᵖ] E := Finsupp.linearCombination ℍᵐᵒᵖ v
  let lw : (ι →₀ ℍᵐᵒᵖ) →ₗ[ℍᵐᵒᵖ] E := Finsupp.linearCombination ℍᵐᵒᵖ w
  have hinner_lin : ∀ c d : ι →₀ ℍᵐᵒᵖ, quatInner (lw c) (lw d) = quatInner (lv c) (lv d) := by
    intro c d
    simp only [lw, lv, Finsupp.linearCombination_apply, Finsupp.sum, quatInner_sum_left,
      quatInner_sum_right]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    change quatInner (w a <• unop (c a)) (w b <• unop (d b)) =
      quatInner (v a <• unop (c a)) (v b <• unop (d b))
    rw [quatInner_op_smul_left, quatInner_op_smul_right, quatInner_op_smul_left,
      quatInner_op_smul_right, hinner a b]
  have hnorm_lin : ∀ c : ι →₀ ℍᵐᵒᵖ, ‖lw c‖ = ‖lv c‖ := fun c ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← re_quatInner_self, ← re_quatInner_self, hinner_lin c c]
  have hker_le : LinearMap.ker lv ≤ LinearMap.ker lw := fun c hc ↦ by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hnorm_lin c, hc, norm_zero]
  have hmem_S : ∀ x : S, ∃ c : ι →₀ ℍᵐᵒᵖ, lv c = x.1 := fun x ↦ by
    have hx : x.1 ∈ LinearMap.range lv := by
      rw [Finsupp.range_linearCombination (R := ℍᵐᵒᵖ) (v := v)]
      exact x.2
    exact hx
  let U₀Fun : S → E := fun x ↦ lw (Classical.choose (hmem_S x))
  have hU₀_eq : ∀ (x : S) (c : ι →₀ ℍᵐᵒᵖ), lv c = x.1 → U₀Fun x = lw c := fun x c hc ↦ by
    have hdiff : Classical.choose (hmem_S x) - c ∈ LinearMap.ker lv := by
      rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hmem_S x), hc, sub_self]
    exact sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hker_le hdiff)
  have hU₀_inner : ∀ x y : S, quatInner (U₀Fun x) (U₀Fun y) = quatInner x.1 y.1 := fun x y ↦ by
    have hcx := Classical.choose_spec (hmem_S x)
    have hcy := Classical.choose_spec (hmem_S y)
    rw [hU₀_eq x _ hcx, hU₀_eq y _ hcy, hinner_lin, hcx, hcy]
  have hU₀_norm : ∀ x : S, ‖U₀Fun x‖ = ‖x‖ := fun x ↦ by
    have hcx := Classical.choose_spec (hmem_S x)
    rw [hU₀_eq x _ hcx, hnorm_lin, hcx]; rfl
  let U₀Lin : S →ₗ[ℍᵐᵒᵖ] E :=
    { toFun := U₀Fun
      map_add' := fun x y ↦ by
        obtain ⟨cx, hcx⟩ := hmem_S x
        obtain ⟨cy, hcy⟩ := hmem_S y
        rw [hU₀_eq (x + y) (cx + cy) (by rw [map_add, hcx, hcy]; rfl), map_add,
          ← hU₀_eq x cx hcx, ← hU₀_eq y cy hcy]
      map_smul' := fun q x ↦ by
        obtain ⟨cx, hcx⟩ := hmem_S x
        rw [RingHom.id_apply, hU₀_eq (q • x) (q • cx) (by rw [map_smul, hcx]; rfl),
          map_smul, ← hU₀_eq x cx hcx] }
  let U₀ : S →L[ℍᵐᵒᵖ] E :=
    { toLinearMap := U₀Lin
      cont := (AddMonoidHomClass.isometry_of_norm U₀Lin hU₀_norm).continuous }
  have hdense : DenseRange S.subtypeL := by
    rw [DenseRange, show Set.range S.subtypeL = (S : Set E) from Subtype.range_coe]
    intro x
    have hx : x ∈ (quatClosedSpan (Set.range v) : Set E) := by simp [hv]
    rwa [quatClosedSpan_def, Submodule.topologicalClosure_coe] at hx
  have hind : IsUniformInducing S.subtypeL :=
    (Isometry.of_dist_eq (f := S.subtypeL) fun _ _ ↦ rfl).isUniformInducing
  let U : E →L[ℍᵐᵒᵖ] E := U₀.extend S.subtypeL
  have hU_S : ∀ x : S, U x.1 = U₀ x := fun x ↦ U₀.extend_eq hdense hind x
  have hU_v : ∀ a : ι, U (v a) = w a := fun a ↦ by
    let va : S := ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
    have h1 : U (v a) = U₀Fun va := hU_S va
    rw [h1, hU₀_eq va (Finsupp.single a 1) (by simp [lv, va])]
    simp [lw]
  have hU_inner : ∀ x y : E, quatInner (U x) (U y) = quatInner x y := by
    have hclosed : IsClosed {p : E × E | quatInner (U p.1) (U p.2) = quatInner p.1 p.2} :=
      isClosed_eq
        (quatInnerCLM.continuous₂.comp ((U.continuous.comp continuous_fst).prodMk
          (U.continuous.comp continuous_snd)))
        quatInnerCLM.continuous₂
    exact hdense.induction_on₂ (p := fun a b ↦ quatInner (U a) (U b) = quatInner a b)
      hclosed fun a b ↦ by
        simp only [Submodule.coe_subtypeL, Submodule.coe_subtype]
        rw [hU_S a, hU_S b]
        exact hU₀_inner a b
  have hU_iso : Isometry U :=
    AddMonoidHomClass.isometry_of_norm U fun x ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← re_quatInner_self, ← re_quatInner_self, hU_inner x x]
  have hU_surj : Function.Surjective U := by
    have hrange_closed : IsClosed (Set.range U) :=
      hU_iso.isUniformInducing.isComplete_range.isClosed
    have hspan_le : (Submodule.span ℍᵐᵒᵖ (Set.range w) : Set E) ⊆ Set.range U := fun z hz ↦
      Submodule.span_induction (by rintro _ ⟨a, rfl⟩; exact ⟨v a, hU_v a⟩) ⟨0, map_zero U⟩
        (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
        (fun q _ _ ⟨x₁, hx₁⟩ ↦ ⟨q • x₁, by rw [map_smul, hx₁]⟩) hz
    have hcl_sub : (quatClosedSpan (Set.range w) : Set E) ⊆ Set.range U := by
      rw [quatClosedSpan_def, Submodule.topologicalClosure_coe]
      exact closure_minimal hspan_le hrange_closed
    exact fun y ↦ hcl_sub (by simp [hw])
  refine ⟨U, ⟨(isQuatUnitary_iff U).mpr ⟨hU_surj, hU_inner⟩, hU_v⟩, fun U' ⟨_, hU'_v⟩ ↦ ?_⟩
  have hagree : U'.comp S.subtypeL = U₀ := by
    ext x
    obtain ⟨c, hc⟩ := hmem_S x
    change U' x.1 = U₀Fun x
    rw [hU₀_eq x c hc, ← hc]
    simp only [lv, lw, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hU'_v]
  exact (U₀.extend_unique hdense hind U' hagree).symm

end UnitaryExtension

end Papers.arxiv_2510_19523
