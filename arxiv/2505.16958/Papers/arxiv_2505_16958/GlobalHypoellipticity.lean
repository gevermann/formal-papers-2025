module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.FormalTranspose

/-!
# Global Hypoellipticity of Left-Invariant Operators and Systems (Theorem 3.1 & Corollary 3.3)

This module formalizes the definitions of global hypoellipticity for scalar operators,
vector-valued operators, and $m \times n$ systems of left-invariant continuous linear operators on
a compact Lie group $G$ (`main.tex:447–452, 544–573`), proves **Theorem 3.1**
(`\label{theo-vector}`, `\label{ineq_theo}`) and **Lemma 3.2** (`\label{lemmasingvalue}`),
establishes the reduction of systems to vector-valued operators (`\label{system1}`,
`\label{eq_operator_P}`, `\label{m_xi-for-systems}`), and deduces **Corollary 3.3**
(`\label{theo-systems}`).

## Main declarations

* `Papers.«arxiv-2505.16958».IsGloballyHypoelliptic`,
  `Papers.«arxiv-2505.16958».IsScalarLeftInvariant`,
  `Papers.«arxiv-2505.16958».IsScalarFormalTranspose`,
  `Papers.«arxiv-2505.16958».HasScalarFormalTranspose`,
  `Papers.«arxiv-2505.16958».scalarFormalTranspose`,
  `Papers.«arxiv-2505.16958».scalarOpMatrixSymbol`,
  `Papers.«arxiv-2505.16958».scalarDistribExtension`,
  `Papers.«arxiv-2505.16958».IsScalarGloballyHypoelliptic`: scalar and vector global
  hypoellipticity (`main.tex:447–452`).
* `Papers.«arxiv-2505.16958».lemma_singvalue`: Lemma 3.2 (`\label{lemmasingvalue}`).
* `Papers.«arxiv-2505.16958».theo_vector`: Theorem 3.1 (`\label{theo-vector}`,
  `\label{ineq_theo}`).
* `Papers.«arxiv-2505.16958».systemOperator`,
  `Papers.«arxiv-2505.16958».IsSystemGloballyHypoelliptic`,
  `Papers.«arxiv-2505.16958».isSystemGloballyHypoelliptic_iff_isGloballyHypoelliptic`,
  `Papers.«arxiv-2505.16958».minSingularValue_opBlockSymbol_systemOperator_eq_sInf`,
  `Papers.«arxiv-2505.16958».theo_systems`: system reduction (`\label{system1}`,
  `\label{eq_operator_P}`, `\label{m_xi-for-systems}`) and Corollary 3.3 (`\label{theo-systems}`).

## Source correspondence

* `main.tex`, Section 3 (lines 445–618): `\label{theo-vector}`,
  `\label{ineq_theo}`, `\label{lemmasingvalue}`, `\label{system1}`, `\label{eq_operator_P}`,
  `\label{m_xi-for-systems}`, and `\label{theo-systems}`.
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

/-! ### 1. Global Hypoellipticity Definitions and Lemma 3.2 -/

section DefinitionsAndLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Global hypoellipticity of a continuous linear operator
$D : C^\infty(G, \mathbb{C}^n) \to C^\infty(G, \mathbb{C}^m)$ (`main.tex:451–452`):
$D$ admits a formal transpose and whenever $u \in \mathcal{D}'(G, \mathbb{C}^n)$ satisfies
$Du = f \in C^\infty(G, \mathbb{C}^m)$, we have $u \in C^\infty(G, \mathbb{C}^n)$. -/
def IsGloballyHypoelliptic [FiniteDimensional ℝ E] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) : Prop :=
  ∃ hDt : HasFormalTranspose D,
    ∀ (u : StrongDual ℂ (SmoothVec E G n)) (f : SmoothVec E G m),
      distribExtension D hDt u = vecSmoothToDistrib f →
        ∃ g : SmoothVec E G n, vecSmoothToDistrib g = u

theorem isGloballyHypoelliptic_def [FiniteDimensional ℝ E] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) :
    IsGloballyHypoelliptic D ↔
      ∃ hDt : HasFormalTranspose D,
        ∀ (u : StrongDual ℂ (SmoothVec E G n)) (f : SmoothVec E G m),
          distribExtension D hDt u = vecSmoothToDistrib f →
            ∃ g : SmoothVec E G n, vecSmoothToDistrib g = u := by
  exact Iff.rfl

/-- Lift a scalar continuous linear operator $D_0 : C^\infty(G, \mathbb{C}) \to
$C^\infty(G, \mathbb{C})$ to $C^\infty(G, \mathbb{C}^1) \to C^\infty(G, \mathbb{C}^1)$. -/
@[expose] noncomputable def scalarToVecOne
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    SmoothVec E G 1 →L[ℂ] SmoothVec E G 1 :=
  (smoothCoordIncl (0 : Fin 1)).comp (D₀.comp (smoothCoordProj (0 : Fin 1)))

theorem scalarToVecOne_def (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    scalarToVecOne D₀ =
      (smoothCoordIncl (0 : Fin 1)).comp (D₀.comp (smoothCoordProj (0 : Fin 1))) := by
  rfl

/-- Left-invariance of a scalar operator $D_0 : C^\infty(G, \mathbb{C}) \to
$C^\infty(G, \mathbb{C})$ (`main.tex:288`). -/
def IsScalarLeftInvariant (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) : Prop :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  ∀ (y : G) (φ : SmoothFun E G) (x : G),
    D₀ ⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ x = D₀ φ (y * x)

theorem isScalarLeftInvariant_def (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    IsScalarLeftInvariant D₀ ↔
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
      ∀ (y : G) (φ : SmoothFun E G) (x : G),
        D₀ ⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ x =
          D₀ φ (y * x) := by
  exact Iff.rfl

theorem isLeftInvariant_scalarToVecOne {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G}
    (hD₀ : IsScalarLeftInvariant D₀) :
    IsLeftInvariant (scalarToVecOne D₀) := by
  rw [isLeftInvariant_def]
  intro _ y f x
  let fy : SmoothVec E G 1 :=
    ⟨fun z ↦ f (y * z), f.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  change scalarToVecOne D₀ fy x = scalarToVecOne D₀ f (y * x)
  ext j; fin_cases j
  simp only [scalarToVecOne_def, ContinuousLinearMap.comp_apply, smoothCoordIncl_apply,
    WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_apply, Fin.zero_eta,
    ↓reduceIte, smul_eq_mul, mul_one]
  have hcomp : smoothCoordProj (0 : Fin 1) fy =
      ⟨fun z ↦ smoothCoordProj (0 : Fin 1) f (y * z),
        (smoothCoordProj (0 : Fin 1) f).contMDiff.comp
          (contMDiff_const.mul contMDiff_id)⟩ := by
    ext z; rw [smoothCoordProj_apply]; simp [fy]
  rw [hcomp]
  exact hD₀ y (smoothCoordProj 0 f) x

variable [FiniteDimensional ℝ E] [CompactSpace G]

/-- Matrix-valued global symbol $\sigma_{D_0}(x, \xi) = \xi(x)^* D_0 \xi(x)$ of a scalar
operator (`main.tex:283`). -/
@[expose] noncomputable def scalarOpMatrixSymbol
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  opMatrixSymbol (scalarToVecOne D₀) 0 0 x ξ

theorem scalarOpMatrixSymbol_def
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    scalarOpMatrixSymbol D₀ x ξ = opMatrixSymbol (scalarToVecOne D₀) 0 0 x ξ := by
  rfl

@[simp, grind =]
theorem scalarOpMatrixSymbol_apply
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (x : G) (ξ : TauCeti.IrrepClass ℂ G)
    (α β : Fin ξ.model.dim) :
    scalarOpMatrixSymbol D₀ x ξ α β = ∑ γ : Fin ξ.model.dim,
      starRingEnd ℂ (repMatrix ξ.model x γ α) *
        D₀ (repEntrySmooth ξ.model γ β) x := by
  simp [scalarOpMatrixSymbol_def, opMatrixSymbol_apply, scalarToVecOne_def]

variable [MeasurableSpace G] [BorelSpace G]

/-- Formal bilinear transpose relation on $C^\infty(G, \mathbb{C})$:
$\langle D_0 f, \varphi \rangle = \langle f, D_0^t \varphi \rangle$ under `smoothToDistrib`. -/
def IsScalarFormalTranspose (D₀ Dt₀ : SmoothFun E G →L[ℂ] SmoothFun E G) : Prop :=
  ∀ (f φ : SmoothFun E G), smoothToDistrib (D₀ f) φ = smoothToDistrib f (Dt₀ φ)

theorem isScalarFormalTranspose_def (D₀ Dt₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    IsScalarFormalTranspose D₀ Dt₀ ↔
      ∀ (f φ : SmoothFun E G), smoothToDistrib (D₀ f) φ = smoothToDistrib f (Dt₀ φ) := by
  exact Iff.rfl

/-- Uniqueness of the scalar formal transpose when it exists. -/
theorem IsScalarFormalTranspose.eq {D₀ Dt₁ Dt₂ : SmoothFun E G →L[ℂ] SmoothFun E G}
    (h₁ : IsScalarFormalTranspose D₀ Dt₁) (h₂ : IsScalarFormalTranspose D₀ Dt₂) :
    Dt₁ = Dt₂ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine ContinuousLinearMap.ext fun φ ↦ smoothToDistrib_injective ?_
  ext f
  have hcomm : ∀ a b : SmoothFun E G, smoothToDistrib a b = smoothToDistrib b a := fun a b ↦ by
    simp_rw [smoothToDistrib_apply, mul_comm]
  rw [hcomm (Dt₁ φ) f, ← h₁ f φ, h₂ f φ, hcomm f (Dt₂ φ)]

/-- Existence of a continuous $\mathbb{C}$-linear scalar formal transpose
$D_0^t : C^\infty(G, \mathbb{C}) \to C^\infty(G, \mathbb{C})$. -/
def HasScalarFormalTranspose (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) : Prop :=
  ∃ Dt₀ : SmoothFun E G →L[ℂ] SmoothFun E G, IsScalarFormalTranspose D₀ Dt₀

theorem hasScalarFormalTranspose_def (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    HasScalarFormalTranspose D₀ ↔
      ∃ Dt₀ : SmoothFun E G →L[ℂ] SmoothFun E G, IsScalarFormalTranspose D₀ Dt₀ := by
  exact Iff.rfl

/-- Unique scalar formal transpose $D_0^t$ of `D₀` when `HasScalarFormalTranspose D₀` holds. -/
noncomputable def scalarFormalTranspose (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G)
    (hDt₀ : HasScalarFormalTranspose D₀) : SmoothFun E G →L[ℂ] SmoothFun E G :=
  Classical.choose hDt₀

theorem isScalarFormalTranspose_scalarFormalTranspose
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hDt₀ : HasScalarFormalTranspose D₀) :
    IsScalarFormalTranspose D₀ (scalarFormalTranspose D₀ hDt₀) := by
  exact Classical.choose_spec hDt₀

theorem scalarFormalTranspose_eq_of_isScalarFormalTranspose
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hDt₀ : HasScalarFormalTranspose D₀)
    {Dt₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (h : IsScalarFormalTranspose D₀ Dt₀) :
    scalarFormalTranspose D₀ hDt₀ = Dt₀ :=
  (isScalarFormalTranspose_scalarFormalTranspose hDt₀).eq h

theorem isScalarFormalTranspose_zero :
    IsScalarFormalTranspose (0 : SmoothFun E G →L[ℂ] SmoothFun E G)
      (0 : SmoothFun E G →L[ℂ] SmoothFun E G) := fun f φ ↦ by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  simp [smoothToDistrib_apply]

theorem hasScalarFormalTranspose_zero :
    HasScalarFormalTranspose (0 : SmoothFun E G →L[ℂ] SmoothFun E G) :=
  ⟨0, isScalarFormalTranspose_zero⟩

/-- Equivalence between `HasScalarFormalTranspose D₀` and `HasFormalTranspose (scalarToVecOne D₀)`.
-/
theorem hasScalarFormalTranspose_iff_hasFormalTranspose_scalarToVecOne
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    HasScalarFormalTranspose D₀ ↔ HasFormalTranspose (scalarToVecOne D₀) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  constructor
  · rintro ⟨Dt₀, hDt₀⟩
    rw [hasFormalTranspose_def]
    refine ⟨scalarToVecOne Dt₀, (isFormalTranspose_def _ _).mpr fun f φ ↦ ?_⟩
    simp_rw [vecSmoothToDistrib_def, ofDistribCoords_apply, Fin.sum_univ_one]
    have hL : smoothCoordProj 0 (scalarToVecOne D₀ f) = D₀ (smoothCoordProj 0 f) := by
      simp [scalarToVecOne_def]
    have hR : smoothCoordProj 0 (scalarToVecOne Dt₀ φ) = Dt₀ (smoothCoordProj 0 φ) := by
      simp [scalarToVecOne_def]
    rw [hL, hR, hDt₀ (smoothCoordProj 0 f) (smoothCoordProj 0 φ)]
  · rw [hasFormalTranspose_def]
    rintro ⟨Dt, hDt⟩
    rw [isFormalTranspose_def] at hDt
    refine ⟨(smoothCoordProj (0 : Fin 1)).comp (Dt.comp (smoothCoordIncl (0 : Fin 1))),
      fun f φ ↦ ?_⟩
    have h1 := hDt (smoothCoordIncl 0 f) (smoothCoordIncl 0 φ)
    simp_rw [vecSmoothToDistrib_def, ofDistribCoords_apply, Fin.sum_univ_one] at h1
    have hL : smoothCoordProj 0 (scalarToVecOne D₀ (smoothCoordIncl 0 f)) = D₀ f := by
      simp [scalarToVecOne_def]
    have hR : smoothCoordProj 0 (smoothCoordIncl (0 : Fin 1) f) = f := by simp
    have hRφ : smoothCoordProj 0 (smoothCoordIncl (0 : Fin 1) φ) = φ := by simp
    rw [hL, hR, hRφ] at h1
    exact h1

theorem hasScalarFormalTranspose_of_isScalarLeftInvariant
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hD₀ : IsScalarLeftInvariant D₀) :
    HasScalarFormalTranspose D₀ :=
  (hasScalarFormalTranspose_iff_hasFormalTranspose_scalarToVecOne D₀).mpr
    (hasFormalTranspose_of_isLeftInvariant (isLeftInvariant_scalarToVecOne hD₀))

/-- Distributional extension of a scalar operator $D_0 : \mathcal{D}'(G) \to \mathcal{D}'(G)$
defined by $\langle D_0 u, \varphi \rangle = \langle u, D_0^t \varphi \rangle$. -/
noncomputable def scalarDistribExtension
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (hDt₀ : HasScalarFormalTranspose D₀)
    (u : StrongDual ℂ (SmoothFun E G)) : StrongDual ℂ (SmoothFun E G) :=
  u.comp (scalarFormalTranspose D₀ hDt₀)

theorem scalarDistribExtension_def
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (hDt₀ : HasScalarFormalTranspose D₀)
    (u : StrongDual ℂ (SmoothFun E G)) :
    scalarDistribExtension D₀ hDt₀ u = u.comp (scalarFormalTranspose D₀ hDt₀) := by
  rfl

@[simp, grind =]
theorem scalarDistribExtension_apply
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (hDt₀ : HasScalarFormalTranspose D₀)
    (u : StrongDual ℂ (SmoothFun E G)) (φ : SmoothFun E G) :
    scalarDistribExtension D₀ hDt₀ u φ = u (scalarFormalTranspose D₀ hDt₀ φ) := by
  rfl

@[simp]
theorem scalarDistribExtension_smoothToDistrib
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hDt₀ : HasScalarFormalTranspose D₀)
    (f : SmoothFun E G) :
    scalarDistribExtension D₀ hDt₀ (smoothToDistrib f) = smoothToDistrib (D₀ f) := by
  ext φ
  rw [scalarDistribExtension_apply, isScalarFormalTranspose_scalarFormalTranspose hDt₀ f φ]

@[simp]
theorem scalarDistribExtension_zero_op
    (h0 : HasScalarFormalTranspose (0 : SmoothFun E G →L[ℂ] SmoothFun E G))
    (u : StrongDual ℂ (SmoothFun E G)) :
    scalarDistribExtension (0 : SmoothFun E G →L[ℂ] SmoothFun E G) h0 u = 0 := by
  ext φ
  rw [scalarDistribExtension_apply,
    scalarFormalTranspose_eq_of_isScalarFormalTranspose h0 isScalarFormalTranspose_zero,
    zero_apply, map_zero, zero_apply]

theorem distribCoord_distribExtension_scalarToVecOne
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (hDt₀ : HasScalarFormalTranspose D₀)
    (hD1 : HasFormalTranspose (scalarToVecOne D₀)) (u : StrongDual ℂ (SmoothVec E G 1)) :
    distribCoord 0 (distribExtension (scalarToVecOne D₀) hD1 u) =
      scalarDistribExtension D₀ hDt₀ (distribCoord 0 u) := by
  ext φ
  have hft : IsFormalTranspose (scalarToVecOne D₀)
      (scalarToVecOne (scalarFormalTranspose D₀ hDt₀)) :=
    (isFormalTranspose_def _ _).mpr fun f ψ ↦ by
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
      simp_rw [vecSmoothToDistrib_def, ofDistribCoords_apply, Fin.sum_univ_one]
      have hL : smoothCoordProj 0 (scalarToVecOne D₀ f) = D₀ (smoothCoordProj 0 f) := by
        simp [scalarToVecOne_def]
      have hR : smoothCoordProj 0 (scalarToVecOne (scalarFormalTranspose D₀ hDt₀) ψ) =
          scalarFormalTranspose D₀ hDt₀ (smoothCoordProj 0 ψ) := by
        simp [scalarToVecOne_def]
      rw [hL, hR]
      exact isScalarFormalTranspose_scalarFormalTranspose hDt₀
        (smoothCoordProj 0 f) (smoothCoordProj 0 ψ)
  rw [distribCoord_apply, distribExtension_apply,
    formalTranspose_eq_of_isFormalTranspose hD1 hft,
    scalarDistribExtension_apply, distribCoord_apply]
  simp [scalarToVecOne_def]

@[simp]
theorem distribFourierMatrix_scalarDistribExtension
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hD₀ : IsScalarLeftInvariant D₀)
    (hDt₀ : HasScalarFormalTranspose D₀)
    (u : StrongDual ℂ (SmoothFun E G)) (ξ : TauCeti.IrrepClass ℂ G) :
    distribFourierMatrix (scalarDistribExtension D₀ hDt₀ u) ξ =
      scalarOpMatrixSymbol D₀ 1 ξ * distribFourierMatrix u ξ := by
  have hD1 : HasFormalTranspose (scalarToVecOne D₀) :=
    (hasScalarFormalTranspose_iff_hasFormalTranspose_scalarToVecOne D₀).mp hDt₀
  have hcoord : scalarDistribExtension D₀ hDt₀ u =
      distribCoord 0
        (distribExtension (scalarToVecOne D₀) hD1 (ofDistribCoords fun _ ↦ u)) := by
    rw [distribCoord_distribExtension_scalarToVecOne D₀ hDt₀ hD1, distribCoord_ofDistribCoords]
  rw [hcoord, ← vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord,
    vecDistribFourierMatrix_distribExtension_of_isLeftInvariant
      (isLeftInvariant_scalarToVecOne hD₀) hD1,
    Fin.sum_univ_one, scalarOpMatrixSymbol_def,
    vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord, distribCoord_ofDistribCoords]

/-- Global hypoellipticity of a scalar operator $D_0 : C^\infty(G) \to C^\infty(G)$
(`main.tex:447–448`). -/
def IsScalarGloballyHypoelliptic (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) : Prop :=
  ∃ hDt₀ : HasScalarFormalTranspose D₀,
    ∀ (u : StrongDual ℂ (SmoothFun E G)) (f : SmoothFun E G),
      scalarDistribExtension D₀ hDt₀ u = smoothToDistrib f →
        ∃ g : SmoothFun E G, smoothToDistrib g = u

theorem isScalarGloballyHypoelliptic_def (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    IsScalarGloballyHypoelliptic D₀ ↔
      ∃ hDt₀ : HasScalarFormalTranspose D₀,
        ∀ (u : StrongDual ℂ (SmoothFun E G)) (f : SmoothFun E G),
          scalarDistribExtension D₀ hDt₀ u = smoothToDistrib f →
            ∃ g : SmoothFun E G, smoothToDistrib g = u := by
  exact Iff.rfl

theorem isScalarGloballyHypoelliptic_iff_isGloballyHypoelliptic
    (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    IsScalarGloballyHypoelliptic D₀ ↔ IsGloballyHypoelliptic (scalarToVecOne D₀) := by
  refine ⟨fun ⟨hDt₀, h⟩ ↦ ?_, fun ⟨hD1, h⟩ ↦ ?_⟩
  · have hD1 : HasFormalTranspose (scalarToVecOne D₀) :=
      (hasScalarFormalTranspose_iff_hasFormalTranspose_scalarToVecOne D₀).mp hDt₀
    refine ⟨hD1, fun u f hu ↦ ?_⟩
    have hu0 : scalarDistribExtension D₀ hDt₀ (distribCoord 0 u) =
        smoothToDistrib (smoothCoordProj 0 f) := by
      rw [← distribCoord_distribExtension_scalarToVecOne D₀ hDt₀ hD1, hu,
        distribCoord_vecSmoothToDistrib]
    obtain ⟨g₀, hg₀⟩ := h (distribCoord 0 u) (smoothCoordProj 0 f) hu0
    refine ⟨smoothCoordIncl 0 g₀, ?_⟩
    have hc : distribCoord 0 (vecSmoothToDistrib (smoothCoordIncl (0 : Fin 1) g₀)) =
        distribCoord 0 u := by
      rw [distribCoord_vecSmoothToDistrib, smoothCoordProj_smoothCoordIncl]
      simp [hg₀]
    ext φ
    have hsum := sum_distribCoord_smoothCoordProj
      (vecSmoothToDistrib (smoothCoordIncl (0 : Fin 1) g₀)) φ
    have hsumu := sum_distribCoord_smoothCoordProj u φ
    rw [Fin.sum_univ_one] at hsum hsumu
    rw [← hsum, ← hsumu, hc]
  · have hDt₀ : HasScalarFormalTranspose D₀ :=
      (hasScalarFormalTranspose_iff_hasFormalTranspose_scalarToVecOne D₀).mpr hD1
    refine ⟨hDt₀, fun u f hu ↦ ?_⟩
    have hu1 : distribExtension (scalarToVecOne D₀) hD1 (ofDistribCoords fun _ ↦ u) =
        vecSmoothToDistrib (smoothCoordIncl 0 f) := by
      have hc : distribCoord 0
          (distribExtension (scalarToVecOne D₀) hD1 (ofDistribCoords fun _ ↦ u)) =
          distribCoord 0 (vecSmoothToDistrib (smoothCoordIncl (0 : Fin 1) f)) := by
        rw [distribCoord_distribExtension_scalarToVecOne D₀ hDt₀ hD1,
          distribCoord_ofDistribCoords, hu, distribCoord_vecSmoothToDistrib,
          smoothCoordProj_smoothCoordIncl]
        simp
      ext φ
      have hsum := sum_distribCoord_smoothCoordProj
        (distribExtension (scalarToVecOne D₀) hD1 (ofDistribCoords fun _ ↦ u)) φ
      have hsumf := sum_distribCoord_smoothCoordProj
        (vecSmoothToDistrib (smoothCoordIncl (0 : Fin 1) f)) φ
      rw [Fin.sum_univ_one] at hsum hsumf
      rw [← hsum, ← hsumf, hc]
    obtain ⟨g, hg⟩ := h (ofDistribCoords fun _ ↦ u) (smoothCoordIncl 0 f) hu1
    refine ⟨smoothCoordProj 0 g, ?_⟩
    rw [← distribCoord_vecSmoothToDistrib, hg, distribCoord_ofDistribCoords]

/-- **Lemma 3.2** (`\label{lemmasingvalue}`, `main.tex:524–528`):
for complex matrices $A \in \mathbb{C}^{r \times s}$ and $B \in \mathbb{C}^{s \times p}$,
$\|AB\|_{\mathrm{HS}} \ge \lambda_{\min}[A] \|B\|_{\mathrm{HS}}$. -/
theorem lemma_singvalue {r s p : ℕ}
    (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin s) (Fin p) ℂ) :
    Matrix.minSingularValue A * ‖B‖ ≤ ‖A * B‖ :=
  minSingularValue_mul_frobenius_norm_le A B

end DefinitionsAndLemma

/-! ### 2. Theorem 3.1 (`\label{theo-vector}`) -/

section TheoremVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma summable_of_cofinite_eq {α : Type*} {f g : α → ℝ}
    (V : Finset α) (hg : Summable g) (heq : ∀ a, a ∉ V → f a = g a) :
    Summable f := by
  classical
  have hdiff : ∀ a : α, f a = g a + if a ∈ V then f a - g a else 0 := fun a ↦ by
    by_cases ha : a ∈ V
    · simp [ha]
    · simp [ha, heq a ha]
  rw [funext hdiff]
  exact hg.add (summable_of_ne_finset_zero (s := V) fun a ha ↦ ite_eq_right ha)

/-- **Theorem 3.1** (`\label{theo-vector}`, `\label{ineq_theo}`, `main.tex:455–523`):
a left-invariant continuous linear operator $D : C^\infty(G, \mathbb{C}^n) \to
C^\infty(G, \mathbb{C}^m)$ ($n \ge 1$) is globally hypoelliptic if and only if there exist
$k \in \mathbb{R}$, $C > 0$, and a finite set $V \subset \widehat{G}$ such that
$\lambda_{\min}[\sigma_D(\xi)] \ge C \langle\xi\rangle^k$ for all $[\xi] \notin V$. -/
theorem theo_vector {n m : ℕ} (hn : 0 < n)
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D) :
    IsGloballyHypoelliptic D ↔
      ∃ (k : ℝ) (C : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C ∧ ∀ ξ : TauCeti.IrrepClass ℂ G, ξ ∉ V →
          C * japaneseBracket (E := E) ξ ^ k ≤ Matrix.minSingularValue (opBlockSymbol D 1 ξ) := by
  have hDt_ex : HasFormalTranspose D := hasFormalTranspose_of_isLeftInvariant hD
  constructor
  · -- Necessity (`main.tex:495–523`)
    classical
    rintro ⟨hDt, hgh⟩
    by_contra! hfail
    have hinf : ∀ ℓ : ℕ,
        {ξ : TauCeti.IrrepClass ℂ G |
          Matrix.minSingularValue (opBlockSymbol D 1 ξ) <
            japaneseBracket (E := E) ξ ^ (-(ℓ : ℝ))}.Infinite :=
      fun ℓ hfin ↦ by
        obtain ⟨ξ, hξV, hξlt⟩ := hfail (-(ℓ : ℝ)) 1 hfin.toFinset zero_lt_one
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hξV
        linarith
    have hex_seq : ∀ ℓ : ℕ, ∃ ξ : TauCeti.IrrepClass ℂ G,
        Matrix.minSingularValue (opBlockSymbol D 1 ξ) <
          japaneseBracket (E := E) ξ ^ (-(ℓ : ℝ)) :=
      fun ℓ ↦ (hinf ℓ).nonempty
    -- Construct a sequence of pairwise distinct irreps `ξ_ℓ`
    have hseq_exists : ∃ ξSeq : ℕ → TauCeti.IrrepClass ℂ G,
        Function.Injective ξSeq ∧
        ∀ ℓ : ℕ, Matrix.minSingularValue (opBlockSymbol D 1 (ξSeq ℓ)) <
          japaneseBracket (E := E) (ξSeq ℓ) ^ (-(ℓ : ℝ)) := by
      let P : (N : ℕ) → Type _ := fun N ↦
        { f : Fin (N + 1) → TauCeti.IrrepClass ℂ G //
          Function.Injective f ∧
          ∀ i : Fin (N + 1), Matrix.minSingularValue (opBlockSymbol D 1 (f i)) <
            japaneseBracket (E := E) (f i) ^ (-(i.1 : ℝ)) }
      let stepP : (N : ℕ) → P N := Nat.rec
        (⟨fun _ ↦ Classical.choose (hex_seq 0),
          fun a b _ ↦ by
            have ha := a.isLt; have hb := b.isLt
            exact Fin.ext (by change a.1 < 1 at ha; change b.1 < 1 at hb; omega),
          fun i ↦ by fin_cases i; exact Classical.choose_spec (hex_seq 0)⟩)
        (fun k ih ↦ by
          have hdiff := ((hinf (k + 1)).sdiff (Finset.univ.image ih.1).finite_toSet).nonempty
          let ξnew := Classical.choose hdiff
          have hξnew_in : Matrix.minSingularValue (opBlockSymbol D 1 ξnew) <
              japaneseBracket (E := E) ξnew ^ (-((k + 1 : ℕ) : ℝ)) :=
            (Classical.choose_spec hdiff).1
          have hξnew_not : ∀ j : Fin (k + 1), ih.1 j ≠ ξnew := by
            have hnot : ξnew ∉ ((Finset.univ.image ih.1 : Finset (TauCeti.IrrepClass ℂ G)) :
                Set (TauCeti.IrrepClass ℂ G)) :=
              (Classical.choose_spec hdiff).2
            simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              at hnot
            exact hnot
          refine ⟨fun i : Fin (k + 2) ↦ if h : i.1 < k + 1 then ih.1 ⟨i.1, h⟩ else ξnew,
            fun a b hab ↦ ?_, fun i ↦ ?_⟩
          · dsimp only at hab
            by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (ih.2.1 hab))
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact absurd hab (hξnew_not ⟨a.1, ha⟩)
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact absurd hab.symm (hξnew_not ⟨b.1, hb⟩)
            · have ha_eq : a.1 = k + 1 := by omega
              have hb_eq : b.1 = k + 1 := by omega
              exact Fin.ext (ha_eq.trans hb_eq.symm)
          · change (fun ξ ↦ Matrix.minSingularValue (opBlockSymbol D 1 ξ) <
                japaneseBracket (E := E) ξ ^ (-(i.1 : ℝ)))
              (if h : i.1 < k + 1 then ih.1 ⟨i.1, h⟩ else ξnew)
            by_cases hi : i.1 < k + 1
            · rw [dite_eq_left hi]
              exact ih.2.2 ⟨i.1, hi⟩
            · have hi_eq : i.1 = k + 1 := by omega
              rw [dite_eq_right hi, hi_eq]
              exact hξnew_in)
      have hprefix : ∀ (k r : ℕ) (h : r ≤ k),
          (stepP k).1 ⟨r, Nat.lt_succ_of_le h⟩ = (stepP r).1 (Fin.last r) := by
        intro k
        induction k with
        | zero =>
          intro r hr; obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; rfl
        | succ k ih =>
          intro r hr
          rcases Nat.of_le_succ hr with hle | rfl
          · have hlt : r < k + 1 := Nat.lt_succ_of_le hle
            have hstep : (stepP (k + 1)).1 ⟨r, Nat.lt_succ_of_le (Nat.le_succ_of_le hle)⟩ =
                (stepP k).1 ⟨r, hlt⟩ := by
              change (if h : r < k + 1 then (stepP k).1 ⟨r, h⟩ else _) = _
              rw [dite_eq_left hlt]
            rw [hstep, ih r hle]
          · rfl
      refine ⟨fun ℓ ↦ (stepP ℓ).1 (Fin.last ℓ), fun a b hab ↦ ?_, fun ℓ ↦ ?_⟩
      · dsimp only at hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · rw [← hprefix b a hlt.le, ← hprefix b b le_rfl] at hab
          exact congrArg Fin.val ((stepP b).2.1 hab)
        · rfl
        · rw [← hprefix a a le_rfl, ← hprefix a b hgt.le] at hab
          exact congrArg Fin.val ((stepP a).2.1 hab)
      · have h := (stepP ℓ).2.2 (Fin.last ℓ)
        simpa only [Fin.val_last] using h
    obtain ⟨ξSeq, hξSeq_inj, hξSeq_bd⟩ := hseq_exists
    -- Choose unit vectors `vSeq ℓ` witnessing small singular value (`main.tex:497–503`)
    have hv_exists : ∀ ℓ : ℕ, ∃ v : EuclideanSpace ℂ (Fin n × Fin (ξSeq ℓ).model.dim),
        ‖v‖ = 1 ∧
        ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq ℓ)) v‖ <
          japaneseBracket (E := E) (ξSeq ℓ) ^ (-(ℓ : ℝ)) := fun ℓ ↦ by
      have : Nonempty (Fin n × Fin (ξSeq ℓ).model.dim) :=
        ⟨⟨⟨0, hn⟩, ⟨0, (ξSeq ℓ).model.dim_pos⟩⟩⟩
      obtain ⟨v, hv_norm, hv_eq⟩ :=
        exists_unit_norm_eq_minSingularValue (opBlockSymbol D 1 (ξSeq ℓ))
      exact ⟨v, hv_norm, hv_eq.trans_lt (hξSeq_bd ℓ)⟩
    choose vSeq hvSeq_norm hvSeq_lt using hv_exists
    -- Define Fourier matrices `Uhat` supported in column 0 along `ξSeq` (`main.tex:505–514`)
    let Uhat : ∀ ξ : TauCeti.IrrepClass ℂ G, Fin n →
        Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ := fun ξ i α β ↦
      if h : ∃ ℓ : ℕ, ξSeq ℓ = ξ then
        if β.1 = 0 then
          vSeq (Classical.choose h) (i, ⟨α.1, by rw [Classical.choose_spec h]; exact α.2⟩)
        else 0
      else 0
    have hUhat_seq : ∀ (ℓ : ℕ) (i : Fin n) (α β : Fin (ξSeq ℓ).model.dim),
        Uhat (ξSeq ℓ) i α β = if β.1 = 0 then vSeq ℓ (i, α) else 0 := fun ℓ i α β ↦ by
      dsimp only [Uhat]
      split_ifs with hex hβ
      · have hk : ∀ (r : ℕ) (hr : ξSeq r = ξSeq ℓ), r = ℓ →
            vSeq r (i, ⟨α.1, by rw [hr]; exact α.2⟩) = vSeq ℓ (i, α) := by
          rintro r hr rfl; rfl
        exact hk (Classical.choose hex) (Classical.choose_spec hex)
          (hξSeq_inj (Classical.choose_spec hex))
      · rfl
      · exact absurd ⟨ℓ, rfl⟩ hex
      · exact absurd ⟨ℓ, rfl⟩ hex
    have hUhat_not : ∀ (ξ : TauCeti.IrrepClass ℂ G) (h : ¬ ∃ ℓ : ℕ, ξSeq ℓ = ξ) (i : Fin n),
        Uhat ξ i = 0 := fun ξ h i ↦ by
      apply Matrix.ext; intro α β; dsimp [Uhat]; simp only [h, ↓reduceDIte]
    have hUhat_norm : ∀ ℓ : ℕ,
        Real.sqrt (∑ i : Fin n, ‖Uhat (ξSeq ℓ) i‖ ^ 2) = 1 := fun ℓ ↦ by
      have hsum : ∑ i : Fin n, ‖Uhat (ξSeq ℓ) i‖ ^ 2 = ‖vSeq ℓ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [frobenius_norm_sq_eq_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        let β₀ : Fin (ξSeq ℓ).model.dim := ⟨0, (ξSeq ℓ).model.dim_pos⟩
        rw [Finset.sum_eq_single β₀]
        · simp [β₀, hUhat_seq]
        · intro β _ hβ
          have hne0 : β.1 ≠ 0 := fun h0 ↦ hβ (Fin.ext h0)
          simp [hne0, hUhat_seq]
        · intro h; exact absurd (Finset.mem_univ β₀) h
      rw [hsum, hvSeq_norm ℓ, one_pow, Real.sqrt_one]
    -- Construct `u ∈ D'(G, C^n)` via Proposition 2.2
    obtain ⟨u, hu⟩ := (prop_fourier_distrib Uhat).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun ξ ↦ by
      by_cases hex : ∃ ℓ : ℕ, ξSeq ℓ = ξ
      · obtain ⟨ℓ, rfl⟩ := hex
        rw [hUhat_norm ℓ, one_mul, Real.rpow_one]
        exact one_le_japaneseBracket (E := E) (ξSeq ℓ)
      · simp only [hUhat_not ξ hex, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
        rw [one_mul, Real.rpow_one]
        exact (japaneseBracket_pos (E := E) ξ).le⟩
    -- Show `distribExtension D hDt u` has rapid decay (`Du ∈ C^∞`, `main.tex:516–522`)
    have hDu_rapid : ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
        Real.sqrt (∑ j : Fin m,
            ‖vecDistribFourierMatrix (distribExtension D hDt u) ξ j‖ ^ 2) ≤
          C * japaneseBracket (E := E) ξ ^ (-N) := fun N hN ↦ by
      let L₀ : ℕ := Nat.ceil N
      let Cfin : ℝ := 1 + ∑ ℓ ∈ Finset.range L₀,
        ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq ℓ)) (vSeq ℓ)‖ *
          japaneseBracket (E := E) (ξSeq ℓ) ^ N
      have hCfin_ge : 1 ≤ Cfin := by
        have hnn : 0 ≤ ∑ ℓ ∈ Finset.range L₀,
            ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq ℓ)) (vSeq ℓ)‖ *
              japaneseBracket (E := E) (ξSeq ℓ) ^ N :=
          Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (norm_nonneg _)
            (Real.rpow_nonneg (japaneseBracket_pos _).le _)
        dsimp [Cfin]; linarith
      have hCfin_pos : 0 < Cfin := zero_lt_one.trans_le hCfin_ge
      refine ⟨Cfin, hCfin_pos, fun ξ ↦ ?_⟩
      have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
      by_cases hex : ∃ ℓ : ℕ, ξSeq ℓ = ξ
      · obtain ⟨ℓ, rfl⟩ := hex
        have hhs_eq : Real.sqrt (∑ j : Fin m,
            ‖vecDistribFourierMatrix (distribExtension D hDt u) (ξSeq ℓ) j‖ ^ 2) =
            ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq ℓ)) (vSeq ℓ)‖ := by
          rw [← frobenius_norm_blockColMatrix,
            blockColMatrix_vecDistribFourierMatrix_distribExtension_of_isLeftInvariant hD hDt,
            ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_eq]
          congr 1
          rw [frobenius_norm_sq_eq_sum]
          simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          let β₀ : Fin (ξSeq ℓ).model.dim := ⟨0, (ξSeq ℓ).model.dim_pos⟩
          rw [Finset.sum_eq_single β₀]
          · simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockColMatrix_apply,
              opBlockSymbol_apply, hu, hUhat_seq, β₀, ↓reduceIte,
              Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          · intro β _ hβ
            have hne0 : β.1 ≠ 0 := fun h0 ↦ hβ (Fin.ext h0)
            have hsum0 : (opBlockSymbol D 1 (ξSeq ℓ) *
                blockColMatrix (vecDistribFourierMatrix u (ξSeq ℓ))) (j, α) (0, β) = 0 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              rw [blockColMatrix_apply, hu, hUhat_seq, ite_eq_right hne0, mul_zero]
            rw [hsum0, norm_zero, sq, mul_zero]
          · intro h; exact absurd (Finset.mem_univ β₀) h
        rw [hhs_eq]
        by_cases hℓ : ℓ < L₀
        · have hle_sum : ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq ℓ)) (vSeq ℓ)‖ *
              japaneseBracket (E := E) (ξSeq ℓ) ^ N ≤ Cfin :=
            (Finset.single_le_sum (f := fun r ↦
              ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq r)) (vSeq r)‖ *
                japaneseBracket (E := E) (ξSeq r) ^ N)
              (fun r _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _))
              (Finset.mem_range.mpr hℓ)).trans (by dsimp [Cfin]; linarith)
          rw [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _)]
          exact hle_sum
        · have hge : N ≤ (ℓ : ℝ) := (Nat.le_ceil N).trans (Nat.cast_le.mpr (Nat.not_lt.mp hℓ))
          have hpow : japaneseBracket (E := E) (ξSeq ℓ) ^ (-(ℓ : ℝ)) ≤
              japaneseBracket (E := E) (ξSeq ℓ) ^ (-N) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket _) (by linarith)
          calc ‖Matrix.toEuclideanLin (opBlockSymbol D 1 (ξSeq ℓ)) (vSeq ℓ)‖
              ≤ japaneseBracket (E := E) (ξSeq ℓ) ^ (-(ℓ : ℝ)) := (hvSeq_lt ℓ).le
            _ ≤ japaneseBracket (E := E) (ξSeq ℓ) ^ (-N) := hpow
            _ ≤ Cfin * japaneseBracket (E := E) (ξSeq ℓ) ^ (-N) :=
                le_mul_of_one_le_left (Real.rpow_nonneg hj_pos.le _) hCfin_ge
      · have hzero : ∀ j : Fin m,
            vecDistribFourierMatrix (distribExtension D hDt u) ξ j = 0 := fun j ↦ by
          rw [vecDistribFourierMatrix_distribExtension_of_isLeftInvariant hD hDt]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hu ξ i, hUhat_not ξ hex i, Matrix.mul_zero]
        simp [hzero, mul_nonneg hCfin_pos.le (Real.rpow_nonneg hj_pos.le _)]
    obtain ⟨f, hf⟩ :=
      (prop_fourier_smooth (vecDistribFourierMatrix (distribExtension D hDt u))).mpr hDu_rapid
    have hDu_eq : distribExtension D hDt u = vecSmoothToDistrib f :=
      vecDistribFourierMatrix_injective (funext fun ξ ↦ funext fun j ↦ by
        rw [vecDistribFourierMatrix_vecSmoothToDistrib, hf ξ j])
    -- Global hypoellipticity yields `g ∈ C^∞(G, C^n)` with `vecSmoothToDistrib g = u`
    obtain ⟨g, hg⟩ := hgh u f hDu_eq
    obtain ⟨Cg, hCg_pos, hg_bd⟩ := (prop_fourier_smooth (vecSmoothFourierMatrix g)).mp
      ⟨g, fun _ _ ↦ rfl⟩ 1 zero_lt_one
    have hfin_set : {ξ : TauCeti.IrrepClass ℂ G | japaneseBracket (E := E) ξ ≤ Cg}.Finite :=
      finite_japaneseBracket_le (E := E) (G := G) Cg
    have hsub :
        Set.range ξSeq ⊆ {ξ : TauCeti.IrrepClass ℂ G | japaneseBracket (E := E) ξ ≤ Cg} := by
      rintro _ ⟨ℓ, rfl⟩
      rw [Set.mem_ofPred_eq]
      have h1 :
          Real.sqrt (∑ i : Fin n, ‖vecSmoothFourierMatrix g (ξSeq ℓ) i‖ ^ 2) = 1 := by
        have heq : ∀ i : Fin n, vecSmoothFourierMatrix g (ξSeq ℓ) i = Uhat (ξSeq ℓ) i := fun i ↦ by
          rw [← vecDistribFourierMatrix_vecSmoothToDistrib, hg, hu]
        simp_rw [heq]; exact hUhat_norm ℓ
      have hle := hg_bd (ξSeq ℓ)
      rw [h1, Real.rpow_neg_one, ← div_eq_mul_inv,
        one_le_div (japaneseBracket_pos (ξSeq ℓ))] at hle
      exact hle
    exact Set.infinite_range_of_injective hξSeq_inj (hfin_set.subset hsub)
  · -- Sufficiency (`main.tex:464–494`)
    classical
    rintro ⟨k, C, V, hC_pos, hC_bd⟩
    refine ⟨hDt_ex, fun u f hDu ↦ ?_⟩
    rw [← memSobolevSpace_forall_iff_exists_smoothVec]
    intro s
    have hf_sob : MemSobolevSpace (vecSmoothToDistrib f) (s - k) :=
      memSobolevSpace_vecSmoothToDistrib f (s - k)
    rw [memSobolevSpace_def] at hf_sob
    have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
    have hcomp_bound : ∀ ξ : TauCeti.IrrepClass ℂ G, ξ ∉ V →
        (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
          ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 ≤
        C⁻¹ ^ 2 * ((ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * (s - k)) *
          ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2) :=
      fun ξ hξV ↦ by
        have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
        have hsing := hC_bd ξ hξV
        have hsing_sq : (C * japaneseBracket (E := E) ξ ^ k) ^ 2 ≤
            Matrix.minSingularValue (opBlockSymbol D 1 ξ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC_pos.le (Real.rpow_nonneg hj_pos.le _)) hsing 2
        have hmat : Matrix.minSingularValue (opBlockSymbol D 1 ξ) *
            ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ≤
            ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ := by
          rw [← hDu, blockColMatrix_vecDistribFourierMatrix_distribExtension_of_isLeftInvariant
            hD hDt_ex]
          exact minSingularValue_mul_frobenius_norm_le _ _
        have hmat_sq : Matrix.minSingularValue (opBlockSymbol D 1 ξ) ^ 2 *
            ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 ≤
            ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀
            (mul_nonneg (Matrix.minSingularValue_nonneg _) (norm_nonneg _)) hmat 2
        have hpow_split : japaneseBracket (E := E) ξ ^ (2 * s) =
            japaneseBracket (E := E) ξ ^ (2 * (s - k)) * (japaneseBracket (E := E) ξ ^ k) ^ 2 := by
          rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ k) 2, ← Real.rpow_mul hj_pos.le,
            ← Real.rpow_add hj_pos]
          congr 1; push_cast; ring
        have hd_nn : (0 : ℝ) ≤ (ξ.model.dim : ℝ) := Nat.cast_nonneg _
        have hjk_nn : 0 ≤ japaneseBracket (E := E) ξ ^ (2 * (s - k)) :=
          Real.rpow_nonneg hj_pos.le _
        have hu_nn : 0 ≤ ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 := sq_nonneg _
        calc (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
              ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2
            = C⁻¹ ^ 2 * ((ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * (s - k)) *
                ((C * japaneseBracket (E := E) ξ ^ k) ^ 2 *
                  ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2)) := by
              rw [hpow_split, mul_pow, inv_pow]
              field_simp [hC_pos.ne']
          _ ≤ C⁻¹ ^ 2 * ((ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * (s - k)) *
                (Matrix.minSingularValue (opBlockSymbol D 1 ξ) ^ 2 *
                  ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2)) := by
              gcongr
          _ ≤ C⁻¹ ^ 2 * ((ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * (s - k)) *
                ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2) := by
              gcongr
    let gBound : TauCeti.IrrepClass ℂ G → ℝ := fun ξ ↦
      if ξ ∈ V then
        (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
          ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2
      else
        C⁻¹ ^ 2 * ((ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * (s - k)) *
          ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2)
    have hg_summ : Summable gBound :=
      summable_of_cofinite_eq V (hf_sob.mul_left (C⁻¹ ^ 2)) fun ξ hξV ↦ by
        simp [gBound, hξV]
    rw [memSobolevSpace_def]
    refine Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)) (sq_nonneg _))
      (fun ξ ↦ ?_) hg_summ
    by_cases hξV : ξ ∈ V
    · simp [gBound, hξV]
    · simp only [gBound, hξV, ↓reduceIte]
      exact hcomp_bound ξ hξV

end TheoremVector

/-! ### 3. System Reduction and Corollary 3.3 (`\label{theo-systems}`) -/

section Systems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Vector operator $P : C^\infty(G, \mathbb{C}^n) \to C^\infty(G, \mathbb{C}^m)$ associated
to an $m \times n$ system $(P_{ji})$ (`\label{eq_operator_P}`, `main.tex:560–563`):
$(Pu)_j = \sum_{i=1}^n P_{ji} u_i$. -/
@[expose] noncomputable def systemOperator {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    SmoothVec E G n →L[ℂ] SmoothVec E G m :=
  ∑ j : Fin m, ∑ i : Fin n,
    (smoothCoordIncl j).comp ((P j i).comp (smoothCoordProj i))

theorem systemOperator_def {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    systemOperator P = ∑ j : Fin m, ∑ i : Fin n,
      (smoothCoordIncl j).comp ((P j i).comp (smoothCoordProj i)) := by
  rfl

@[simp, grind =]
theorem systemOperator_apply {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (f : SmoothVec E G n) (x : G) (j : Fin m) :
    (systemOperator P f x).ofLp j = ∑ i : Fin n, P j i (smoothCoordProj i f) x := by
  have hfin_m : ∀ (s : Finset (Fin m)) (g : Fin m → SmoothVec E G m),
      ((∑ a ∈ s, g a) x).ofLp j = ∑ a ∈ s, (g a x).ofLp j := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hfin_n : ∀ (s : Finset (Fin n)) (g : Fin n → SmoothVec E G m),
      ((∑ a ∈ s, g a) x).ofLp j = ∑ a ∈ s, (g a x).ofLp j := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [systemOperator_def, sum_apply, hfin_m]
  rw [Finset.sum_eq_single j]
  · simp_rw [sum_apply]
    rw [hfin_n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smoothCoordIncl_apply]
  · intro r _ hrj
    simp_rw [sum_apply]
    rw [hfin_n]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [smoothCoordIncl_apply, Ne.symm hrj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem isLeftInvariant_systemOperator {n m : ℕ}
    {P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ (j : Fin m) (i : Fin n), IsScalarLeftInvariant (P j i)) :
    IsLeftInvariant (systemOperator P) := by
  rw [isLeftInvariant_def]
  intro _ y f x
  let fy : SmoothVec E G n :=
    ⟨fun z ↦ f (y * z), f.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  change systemOperator P fy x = systemOperator P f (y * x)
  ext j
  simp only [systemOperator_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : smoothCoordProj i fy =
      ⟨fun z ↦ smoothCoordProj i f (y * z),
        (smoothCoordProj i f).contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ := by
    ext z; rw [smoothCoordProj_apply]; simp [fy]
  rw [hcomp]
  exact hP j i y (smoothCoordProj i f) x

variable [FiniteDimensional ℝ E] [CompactSpace G]

/-- Block-symbol entry identity $\sigma_P(i, j, x, \xi) = \sigma_{P_{ji}}(x, \xi)$
(`main.tex:576`). -/
@[simp]
theorem opMatrixSymbol_systemOperator {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (i : Fin n) (j : Fin m) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    opMatrixSymbol (systemOperator P) i j x ξ = scalarOpMatrixSymbol (P j i) x ξ := by
  apply Matrix.ext; intro α β
  simp only [opMatrixSymbol_apply, systemOperator_apply, smoothCoordProj_smoothCoordIncl,
    scalarOpMatrixSymbol_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    rw [ite_eq_right hri, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Block symbol $\sigma_P(x, \xi) = (\sigma_{P_{ji}}(x, \xi))_{j,i}$ (`main.tex:580–585`). -/
theorem opBlockSymbol_systemOperator {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    opBlockSymbol (systemOperator P) x ξ =
      blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) x ξ := by
  ext ⟨j, α⟩ ⟨i, β⟩
  simp only [opBlockSymbol_apply, blockMatrix_apply, opMatrixSymbol_systemOperator]

/-- Variational singular-value formula for systems (`\label{m_xi-for-systems}`,
`main.tex:599–602`). -/
theorem minSingularValue_opBlockSymbol_systemOperator_eq_sInf {n m : ℕ} (hn : 0 < n)
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix.minSingularValue (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) =
      sInf ((fun v : EuclideanSpace ℂ (Fin n × Fin ξ.model.dim) ↦
        ‖Matrix.toEuclideanLin
          (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) v‖) '' {v | ‖v‖ = 1}) := by
  have : Nonempty (Fin n × Fin ξ.model.dim) := ⟨⟨⟨0, hn⟩, ⟨0, ξ.model.dim_pos⟩⟩⟩
  exact minSingularValue_eq_sInf _

variable [MeasurableSpace G] [BorelSpace G]

/-- Characterization of formal-transpose existence for `systemOperator P` in terms of its scalar
entries `P j i`. -/
theorem hasFormalTranspose_systemOperator_iff {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    (∀ (j : Fin m) (i : Fin n), HasScalarFormalTranspose (P j i)) ↔
      HasFormalTranspose (systemOperator P) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  constructor
  · intro hPt
    rw [hasFormalTranspose_def]
    refine ⟨systemOperator (fun i j ↦ scalarFormalTranspose (P j i) (hPt j i)),
      (isFormalTranspose_def _ _).mpr fun f φ ↦ ?_⟩
    simp_rw [vecSmoothToDistrib_def, ofDistribCoords_apply, smoothToDistrib_apply]
    have hL : ∀ j : Fin m,
        smoothCoordProj j (systemOperator P f) =
          ∑ i : Fin n, P j i (smoothCoordProj i f) := fun j ↦ by
      ext x; rw [smoothCoordProj_apply, systemOperator_apply, coe_finset_sum_smooth]
    have hR : ∀ i : Fin n,
        smoothCoordProj i
          (systemOperator (fun i j ↦ scalarFormalTranspose (P j i) (hPt j i)) φ) =
          ∑ j : Fin m, scalarFormalTranspose (P j i) (hPt j i) (smoothCoordProj j φ) :=
      fun i ↦ by
        ext x; rw [smoothCoordProj_apply, systemOperator_apply, coe_finset_sum_smooth]
    simp_rw [hL, hR]
    calc ∑ j : Fin m, ∫ x, (∑ i : Fin n, P j i (smoothCoordProj i f)) x *
            smoothCoordProj j φ x ∂TauCeti.haarProb G
        = ∑ j : Fin m, ∑ i : Fin n, ∫ x, P j i (smoothCoordProj i f) x *
            smoothCoordProj j φ x ∂TauCeti.haarProb G := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [coe_finset_sum_smooth, Finset.sum_mul]
          exact integral_finsetSum Finset.univ fun i _ ↦
            TauCeti.integrable_continuousMap G ⟨_,
              (P j i (smoothCoordProj i f)).contMDiff.continuous.mul
                (smoothCoordProj j φ).contMDiff.continuous⟩
      _ = ∑ j : Fin m, ∑ i : Fin n, ∫ x, smoothCoordProj i f x *
            scalarFormalTranspose (P j i) (hPt j i) (smoothCoordProj j φ) x
            ∂TauCeti.haarProb G := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simpa only [smoothToDistrib_apply] using
            isScalarFormalTranspose_scalarFormalTranspose (hPt j i)
              (smoothCoordProj i f) (smoothCoordProj j φ)
      _ = ∑ i : Fin n, ∑ j : Fin m, ∫ x, smoothCoordProj i f x *
            scalarFormalTranspose (P j i) (hPt j i) (smoothCoordProj j φ) x
            ∂TauCeti.haarProb G := Finset.sum_comm
      _ = ∑ i : Fin n, ∫ x, smoothCoordProj i f x *
            (∑ j : Fin m, scalarFormalTranspose (P j i) (hPt j i) (smoothCoordProj j φ)) x
            ∂TauCeti.haarProb G := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [coe_finset_sum_smooth, Finset.mul_sum]
          exact (integral_finsetSum Finset.univ fun j _ ↦
            TauCeti.integrable_continuousMap G ⟨_,
              (smoothCoordProj i f).contMDiff.continuous.mul
                (scalarFormalTranspose (P j i) (hPt j i)
                  (smoothCoordProj j φ)).contMDiff.continuous⟩).symm
  · intro hPt j i
    refine ⟨(smoothCoordProj i).comp
        ((formalTranspose (systemOperator P) hPt).comp (smoothCoordIncl j)), fun f φ ↦ ?_⟩
    have h1 := (isFormalTranspose_def _ _).mp (isFormalTranspose_formalTranspose hPt)
      (smoothCoordIncl i f) (smoothCoordIncl j φ)
    simp_rw [vecSmoothToDistrib_def, ofDistribCoords_apply] at h1
    have hLHS : ∑ r : Fin m,
        smoothToDistrib (smoothCoordProj r (systemOperator P (smoothCoordIncl i f)))
          (smoothCoordProj r (smoothCoordIncl j φ)) = smoothToDistrib (P j i f) φ := by
      rw [Finset.sum_eq_single j]
      · simp only [smoothCoordProj_smoothCoordIncl, ↓reduceIte]
        refine congrFun (congrArg DFunLike.coe (congrArg smoothToDistrib ?_)) φ
        ext x
        rw [smoothCoordProj_apply, systemOperator_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro s _ hsi
          rw [smoothCoordProj_smoothCoordIncl, ite_eq_right hsi, map_zero,
            ContMDiffMap.coe_zero, Pi.zero_apply]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro r _ hrj
        simp [smoothCoordProj_smoothCoordIncl, hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hRHS : ∑ r : Fin n,
        smoothToDistrib (smoothCoordProj r (smoothCoordIncl i f))
          (smoothCoordProj r (formalTranspose (systemOperator P) hPt (smoothCoordIncl j φ))) =
        smoothToDistrib f
          (smoothCoordProj i (formalTranspose (systemOperator P) hPt (smoothCoordIncl j φ))) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        simp [smoothCoordProj_smoothCoordIncl, hri]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hLHS, hRHS] at h1
    exact h1

/-- Coordinate formula for the distributional extension of `systemOperator P`. -/
theorem distribCoord_distribExtension_systemOperator {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (hPt : ∀ (j : Fin m) (i : Fin n), HasScalarFormalTranspose (P j i))
    (hP : HasFormalTranspose (systemOperator P))
    (u : StrongDual ℂ (SmoothVec E G n)) (j : Fin m) :
    distribCoord j (distribExtension (systemOperator P) hP u) =
      ∑ i : Fin n, scalarDistribExtension (P j i) (hPt j i) (distribCoord i u) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hft : IsFormalTranspose (systemOperator P)
      (systemOperator (fun i j ↦ scalarFormalTranspose (P j i) (hPt j i))) :=
    (isFormalTranspose_def _ _).mpr fun f φ ↦ by
      simp_rw [vecSmoothToDistrib_def, ofDistribCoords_apply, smoothToDistrib_apply]
      have hL : ∀ r : Fin m,
          smoothCoordProj r (systemOperator P f) =
            ∑ i : Fin n, P r i (smoothCoordProj i f) := fun r ↦ by
        ext x; rw [smoothCoordProj_apply, systemOperator_apply, coe_finset_sum_smooth]
      have hR : ∀ i : Fin n,
          smoothCoordProj i
            (systemOperator (fun i r ↦ scalarFormalTranspose (P r i) (hPt r i)) φ) =
            ∑ r : Fin m, scalarFormalTranspose (P r i) (hPt r i) (smoothCoordProj r φ) :=
        fun i ↦ by
          ext x; rw [smoothCoordProj_apply, systemOperator_apply, coe_finset_sum_smooth]
      simp_rw [hL, hR]
      calc ∑ r : Fin m, ∫ x, (∑ i : Fin n, P r i (smoothCoordProj i f)) x *
              smoothCoordProj r φ x ∂TauCeti.haarProb G
          = ∑ r : Fin m, ∑ i : Fin n, ∫ x, P r i (smoothCoordProj i f) x *
              smoothCoordProj r φ x ∂TauCeti.haarProb G := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [coe_finset_sum_smooth, Finset.sum_mul]
            exact integral_finsetSum Finset.univ fun i _ ↦
              TauCeti.integrable_continuousMap G ⟨_,
                (P r i (smoothCoordProj i f)).contMDiff.continuous.mul
                  (smoothCoordProj r φ).contMDiff.continuous⟩
        _ = ∑ r : Fin m, ∑ i : Fin n, ∫ x, smoothCoordProj i f x *
              scalarFormalTranspose (P r i) (hPt r i) (smoothCoordProj r φ) x
              ∂TauCeti.haarProb G := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            simpa only [smoothToDistrib_apply] using
              isScalarFormalTranspose_scalarFormalTranspose (hPt r i)
                (smoothCoordProj i f) (smoothCoordProj r φ)
        _ = ∑ i : Fin n, ∑ r : Fin m, ∫ x, smoothCoordProj i f x *
              scalarFormalTranspose (P r i) (hPt r i) (smoothCoordProj r φ) x
              ∂TauCeti.haarProb G := Finset.sum_comm
        _ = ∑ i : Fin n, ∫ x, smoothCoordProj i f x *
              (∑ r : Fin m, scalarFormalTranspose (P r i) (hPt r i) (smoothCoordProj r φ)) x
              ∂TauCeti.haarProb G := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [coe_finset_sum_smooth, Finset.mul_sum]
            exact (integral_finsetSum Finset.univ fun r _ ↦
              TauCeti.integrable_continuousMap G ⟨_,
                (smoothCoordProj i f).contMDiff.continuous.mul
                  (scalarFormalTranspose (P r i) (hPt r i)
                    (smoothCoordProj r φ)).contMDiff.continuous⟩).symm
  ext φ
  rw [distribCoord_apply, distribExtension_apply,
    formalTranspose_eq_of_isFormalTranspose hP hft]
  have heq : systemOperator (fun i r ↦ scalarFormalTranspose (P r i) (hPt r i))
      (smoothCoordIncl j φ) =
      ∑ i : Fin n, smoothCoordIncl i (scalarFormalTranspose (P j i) (hPt j i) φ) := by
    ext x i
    rw [systemOperator_apply]
    have hsum_v : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothVec E G n),
        ((∑ a ∈ s, g a) x).ofLp i = ∑ a ∈ s, (g a x).ofLp i := by
      intro ι s g; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_v]
    rw [Finset.sum_eq_single i]
    · simp only [smoothCoordIncl_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
        Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hki
      simp [smoothCoordIncl_apply, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [heq, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarDistribExtension_apply, distribCoord_apply]

/-- Global hypoellipticity of an $m \times n$ system of operators $(P_{ji})$
(`\label{system1}`, `main.tex:545–555`). -/
def IsSystemGloballyHypoelliptic {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)) : Prop :=
  ∃ hPt : ∀ (j : Fin m) (i : Fin n), HasScalarFormalTranspose (P j i),
    ∀ (u : Fin n → StrongDual ℂ (SmoothFun E G)) (f : Fin m → SmoothFun E G),
      (∀ j : Fin m,
        ∑ i : Fin n, scalarDistribExtension (P j i) (hPt j i) (u i) = smoothToDistrib (f j)) →
        ∀ i : Fin n, ∃ g : SmoothFun E G, smoothToDistrib g = u i

theorem isSystemGloballyHypoelliptic_def {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    IsSystemGloballyHypoelliptic P ↔
      ∃ hPt : ∀ (j : Fin m) (i : Fin n), HasScalarFormalTranspose (P j i),
        ∀ (u : Fin n → StrongDual ℂ (SmoothFun E G)) (f : Fin m → SmoothFun E G),
          (∀ j : Fin m,
            ∑ i : Fin n, scalarDistribExtension (P j i) (hPt j i) (u i) =
              smoothToDistrib (f j)) →
            ∀ i : Fin n, ∃ g : SmoothFun E G, smoothToDistrib g = u i := by
  exact Iff.rfl

/-- Equivalence of global hypoellipticity for a system $(P_{ji})$ and for the associated vector
operator $P : C^\infty(G, \mathbb{C}^n) \to C^\infty(G, \mathbb{C}^m)$ (`main.tex:572`). -/
theorem isSystemGloballyHypoelliptic_iff_isGloballyHypoelliptic {n m : ℕ}
    (P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    IsSystemGloballyHypoelliptic P ↔ IsGloballyHypoelliptic (systemOperator P) := by
  refine ⟨fun ⟨hPt, hsys⟩ ↦ ?_, fun ⟨hP, hvec⟩ ↦ ?_⟩
  · have hP : HasFormalTranspose (systemOperator P) :=
      (hasFormalTranspose_systemOperator_iff P).mp hPt
    refine ⟨hP, fun u f hPu ↦ ?_⟩
    have hcoords : ∀ j : Fin m,
        ∑ i : Fin n, scalarDistribExtension (P j i) (hPt j i) (distribCoord i u) =
          smoothToDistrib (smoothCoordProj j f) := fun j ↦ by
      rw [← distribCoord_distribExtension_systemOperator P hPt hP u j, hPu,
        distribCoord_vecSmoothToDistrib]
    choose g hg using hsys (fun i ↦ distribCoord i u) (fun j ↦ smoothCoordProj j f) hcoords
    refine ⟨∑ i : Fin n, smoothCoordIncl i (g i), ?_⟩
    rw [← ofDistribCoords_distribCoord u, ← ofDistribCoords_distribCoord (vecSmoothToDistrib _)]
    congr 1; ext i
    rw [distribCoord_vecSmoothToDistrib, map_sum]
    simp_rw [smoothCoordProj_smoothCoordIncl]
    rw [Finset.sum_eq_single i (fun r _ hri ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hri))
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, hg i]
  · have hPt : ∀ (j : Fin m) (i : Fin n), HasScalarFormalTranspose (P j i) :=
      (hasFormalTranspose_systemOperator_iff P).mpr hP
    refine ⟨hPt, fun u f hsys ↦ ?_⟩
    have hPu : distribExtension (systemOperator P) hP (ofDistribCoords u) =
        vecSmoothToDistrib (∑ j : Fin m, smoothCoordIncl j (f j)) := by
      rw [← ofDistribCoords_distribCoord
          (distribExtension (systemOperator P) hP (ofDistribCoords u)),
        ← ofDistribCoords_distribCoord (vecSmoothToDistrib _)]
      congr 1; ext j
      rw [distribCoord_distribExtension_systemOperator P hPt hP,
        distribCoord_vecSmoothToDistrib, map_sum]
      simp_rw [smoothCoordProj_smoothCoordIncl]
      rw [Finset.sum_eq_single j (fun r _ hrj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrj))
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [↓reduceIte, distribCoord_ofDistribCoords, hsys j]
    obtain ⟨g, hg⟩ := hvec (ofDistribCoords u) (∑ j : Fin m, smoothCoordIncl j (f j)) hPu
    intro i
    refine ⟨smoothCoordProj i g, ?_⟩
    rw [← distribCoord_vecSmoothToDistrib, hg, distribCoord_ofDistribCoords]

/-- **Corollary 3.3** (`\label{theo-systems}`, `main.tex:604–618`):
an $m \times n$ ($n \ge 1$) system $(P_{ji})$ of left-invariant continuous linear operators is
globally hypoelliptic if and only if there exist $k \in \mathbb{R}$, $C > 0$, and a finite set
$V \subset \widehat{G}$ such that $\lambda_{\min}[\sigma_P(\xi)] \ge C \langle\xi\rangle^k$ for all
$[\xi] \notin V$. -/
theorem theo_systems {n m : ℕ} (hn : 0 < n)
    {P : Fin m → Fin n → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ (j : Fin m) (i : Fin n), IsScalarLeftInvariant (P j i)) :
    IsSystemGloballyHypoelliptic P ↔
      ∃ (k : ℝ) (C : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C ∧ ∀ ξ : TauCeti.IrrepClass ℂ G, ξ ∉ V →
          C * japaneseBracket (E := E) ξ ^ k ≤
            Matrix.minSingularValue (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) := by
  rw [isSystemGloballyHypoelliptic_iff_isGloballyHypoelliptic,
    theo_vector hn (isLeftInvariant_systemOperator hP)]
  simp_rw [opBlockSymbol_systemOperator]

end Systems

end Papers.arxiv_2505_16958
