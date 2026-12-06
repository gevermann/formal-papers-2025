module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Benjamin Unger, "Leveraging
   time and parameters for nonlinear model reduction methods", arXiv:2501.03853,
   https://arxiv.org/abs/2501.03853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2501_03853.Setting

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Time–Parameter Decoder, Linear-Encoder Equivalence, and Smoothness Witnesses

Formalization of the main theoretical results from Sections 2 and 3 of `arXiv:2501.03853v1`
(*Leveraging time and parameters for nonlinear model reduction methods* by Silke Glas and
Benjamin Unger):

1. **Time–parameter decoder and error-free surrogates**: `timeParamDecoder` and `timeParamROM`,
   smoothness `contDiff_timeParamDecoder`, existence of an error-free reduced-order surrogate of
   dimension `1 + p` (`thm_cor3_6_timeParamSurrogate`, `thm_cor3_6_smooth_surrogate`), and the
   nonlinear Petrov–Galerkin realization (`thm_cor3_6_petrovGalerkin`) when a differentiable
   left-inverse encoder exists.
2. **Reconstruction loss and linear-encoder equivalence**: original and extended snapshot
   reconstruction losses (`snapshotReconLoss`, `extSnapshotReconLoss`), the canonical extended
   decoder (`extCanonicalDecoder`), vanishing loss at `extCanonicalMatrix`
   (`extSnapshotReconLoss_extCanonicalMatrix_eq_zero`), least-value characterizations
   (`isLeast_extSnapshotReconLoss`, `isLeast_extSnapshotReconLoss_contDiff`,
   `isLeast_snapshotReconLoss`, `isLeast_snapshotReconLoss_contDiff`), and the minimum-loss
   equivalence theorems (`thm_linEncoder_eq`, `thm_linEncoder_smooth`).
3. **Compiled-source proof erratum and counterexample**: `paperProofDecoder` and
   `paperProofDecoder_counterexample` demonstrating strictly positive reconstruction loss for the
   extended-decoder formula written in the source proof, whereas `extCanonicalDecoder` attains `0`.
4. **Non-vacuity witnesses**: explicit two-dimensional parametric IVPs (`expLinearIVP`,
   `expShiftIVP`) instantiating every main theorem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_03853.timeParamDecoder`, `Papers.arxiv_2501_03853.timeParamROM`,
  `Papers.arxiv_2501_03853.contDiff_timeParamDecoder`,
  `Papers.arxiv_2501_03853.contDiffOn_timeParamDecoder`,
  `Papers.arxiv_2501_03853.thm_cor3_6_timeParamSurrogate`,
  `Papers.arxiv_2501_03853.thm_cor3_6_smooth_surrogate`,
  `Papers.arxiv_2501_03853.thm_cor3_6_smoothOn_surrogate`,
  `Papers.arxiv_2501_03853.thm_cor3_6_petrovGalerkin`,
  `Papers.arxiv_2501_03853.hasPointProjection_timeParamDecoder`.
* `Papers.arxiv_2501_03853.snapshotReconLoss`,
  `Papers.arxiv_2501_03853.extSnapshotReconLoss`,
  `Papers.arxiv_2501_03853.extCanonicalDecoder`,
  `Papers.arxiv_2501_03853.contDiff_extCanonicalDecoder`,
  `Papers.arxiv_2501_03853.contDiffOn_extCanonicalDecoder`,
  `Papers.arxiv_2501_03853.extSnapshotReconLoss_extCanonicalMatrix_eq_zero`,
  `Papers.arxiv_2501_03853.isLeast_extSnapshotReconLoss`,
  `Papers.arxiv_2501_03853.isLeast_extSnapshotReconLoss_contDiff`,
  `Papers.arxiv_2501_03853.isLeast_extSnapshotReconLoss_contDiffOn`,
  `Papers.arxiv_2501_03853.isLeast_snapshotReconLoss`,
  `Papers.arxiv_2501_03853.isLeast_snapshotReconLoss_contDiff`,
  `Papers.arxiv_2501_03853.thm_linEncoder_eq`,
  `Papers.arxiv_2501_03853.thm_linEncoder_smooth`,
  `Papers.arxiv_2501_03853.thm_linEncoder_smoothOn`,
  `Papers.arxiv_2501_03853.thm_linEncoder_smooth_with_encoder`.
* `Papers.arxiv_2501_03853.paperProofDecoder`,
  `Papers.arxiv_2501_03853.extSnapshotReconLoss_paperProofDecoder_ge`,
  `Papers.arxiv_2501_03853.paperProofDecoder_counterexample`,
  `Papers.arxiv_2501_03853.noGlobalInverse_counterexample`.
* `Papers.arxiv_2501_03853.expLinearIVP`, `Papers.arxiv_2501_03853.expLinearSol`,
  `Papers.arxiv_2501_03853.expLinear_cor3_6_witness`,
  `Papers.arxiv_2501_03853.expLinear_linEncoder_witness`,
  `Papers.arxiv_2501_03853.expShiftIVP`, `Papers.arxiv_2501_03853.expShiftSol`,
  `Papers.arxiv_2501_03853.expShiftEncoder`,
  `Papers.arxiv_2501_03853.expShift_petrovGalerkin_witness`.

## Source correspondence

* `GlaU25.tex` (`arXiv:2501.03853v1`):
  * Section 2, Theorem 1 (`GlaU25.tex:135-138`): `timeParamDecoder`, `timeParamROM`,
    `contDiff_timeParamDecoder`, `contDiffOn_timeParamDecoder`, `thm_cor3_6_timeParamSurrogate`,
    `thm_cor3_6_smooth_surrogate`, `thm_cor3_6_smoothOn_surrogate`, `thm_cor3_6_petrovGalerkin`.
  * Section 3, Theorem 2 (`GlaU25.tex:173-202`): `snapshotReconLoss`, `extSnapshotReconLoss`,
    `extCanonicalDecoder`, `contDiffOn_extCanonicalDecoder`,
    `extSnapshotReconLoss_extCanonicalMatrix_eq_zero`, `isLeast_extSnapshotReconLoss`,
    `isLeast_extSnapshotReconLoss_contDiff`, `isLeast_extSnapshotReconLoss_contDiffOn`,
    `isLeast_snapshotReconLoss`, `isLeast_snapshotReconLoss_contDiff`, `thm_linEncoder_eq`,
    `thm_linEncoder_smooth`, `thm_linEncoder_smoothOn`, `thm_linEncoder_smooth_with_encoder`.

## Formalization Notes

* `GlaU25.tex` (`arXiv:2501.03853v1`), proof of Theorem 2 (`GlaU25.tex:197-200`):
  1. Line 199 defines $\varphi_{\mathrm{ext}}([t, \mu]^{\mathsf{T}}) =
     [1, \varphi(t, \mu), 1_{1\times p}]^{\mathsf{T}}$ (`paperProofDecoder`), placing constants
     $1$ and $1_{1\times p}$ in the time and parameter components rather than $t$ and $\mu$
     (`extCanonicalDecoder`). As verified in `paperProofDecoder_counterexample`, for a single
     snapshot at $(t_0, \mu_0) = (2, 0)$ of the smooth solution $x(t; \mu) = 0$, the extended
     reconstruction loss is at least $2 > 0$ for every $\varphi$, whereas `extCanonicalDecoder`
     attains $0$.
  2. Line 197 writes block expressions $W_{\mathrm{t}} = 1$ and
     $W_{\mathrm{p}} = [0_{(1+n)\times r}, \mathrm{Id}_{\mathbb{R}^p}]$ (and lines 186–191 write
     $W_{\mathrm{ext}} = [W_{\mathrm{t}}, W_{\mathrm{x}}, W_{\mathrm{p}}]$ horizontally); the
     dimensionally consistent vertical block matrix is `extCanonicalMatrix`.
  3. Line 197 sets $\rho = \varphi^{-1}$ for the `(time × parameter)`-to-solution map $\varphi$,
     which requires global injectivity of $(t, \mu) \mapsto x(t; \mu)$. As verified in
     `noGlobalInverse_counterexample`, even on a non-constant, globally analytic two-dimensional
     parametric IVP solution $x(t; \mu) = [\exp(\mu_0 + t), \mu_0 + t]^{\mathsf{T}}$, distinct
     pairs $(1, 0)$ and $(0, 1)$ map to the same state, so no left-inverse encoder $\rho$ exists.
     On any finite snapshot set with reduced dimension $r \ge 1$, zero loss is still
     unconditionally attained by a smooth linear encoder and polynomial decoder
     (`isLeast_snapshotReconLoss_contDiff`).
* Smoothness domain convention (`GlaU25.tex:124,135-138,173-194`): `thm_cor3_6_smooth_surrogate`
  and `thm_linEncoder_smooth` assume global `ContDiff ℝ k` on `ℝ × (Fin p → ℝ)` to match the
  paper's total decoder domain $\varphi : \mathbb{R}^r \to \mathbb{R}^n$, while
  `thm_cor3_6_smoothOn_surrogate` and `thm_linEncoder_smoothOn` record the local `ContDiffOn ℝ k`
  versions on `I ×ˢ P`. -/

public section

namespace Papers.arxiv_2501_03853

open scoped Matrix

/-! ### 1. Time–Parameter Decoder and Error-Free Surrogates -/

section TimeParamSurrogate

/-- Decoder induced by the `(time × parameter)`-to-solution map: evaluates `x` at the time and
parameter coordinates unpacked from `y : Fin (1 + p) → ℝ`. -/
def timeParamDecoder {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    (Fin (1 + p) → ℝ) → (Fin n → ℝ) :=
  fun y ↦ x (tpTime y) (tpParam y)

/-- Definitional expansion of `timeParamDecoder`. -/
theorem timeParamDecoder_def {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    timeParamDecoder x = fun y ↦ x (tpTime y) (tpParam y) := by
  rfl

/-- Evaluation of `timeParamDecoder` at `y : Fin (1 + p) → ℝ`. -/
@[simp, grind =]
theorem timeParamDecoder_apply {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (y : Fin (1 + p) → ℝ) :
    timeParamDecoder x y = x (tpTime y) (tpParam y) := by
  rfl

/-- Action of `timeParamDecoder` on packed time–parameter coordinates `packTP t μ`. -/
theorem timeParamDecoder_packTP {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (t : ℝ) (μ : Fin p → ℝ) :
    timeParamDecoder x (packTP t μ) = x t μ := by
  simp

/-- Canonical `(1 + p)`-dimensional reduced-order model tracking time and parameter directly:
`\dot{\hat{x}} = [1, 0]ᵀ`, `\hat{x}(t_0; μ) = [t_0, μ]ᵀ`. -/
def timeParamROM {n p : ℕ} (ivp : ParametricIVP n p) : ParametricIVP (1 + p) p where
  t0 := ivp.t0
  f := fun _ _ _ ↦ packTP 1 0
  x0 := fun μ ↦ packTP ivp.t0 μ

/-- Definitional expansion of `timeParamROM`. -/
theorem timeParamROM_def {n p : ℕ} (ivp : ParametricIVP n p) :
    timeParamROM ivp = ⟨ivp.t0, fun _ _ _ ↦ packTP 1 0, fun μ ↦ packTP ivp.t0 μ⟩ := by
  rfl

@[simp, grind =]
theorem timeParamROM_t0 {n p : ℕ} (ivp : ParametricIVP n p) :
    (timeParamROM ivp).t0 = ivp.t0 := by
  rfl

@[simp, grind =]
theorem timeParamROM_f {n p : ℕ} (ivp : ParametricIVP n p) (t : ℝ) (y : Fin (1 + p) → ℝ)
    (μ : Fin p → ℝ) :
    (timeParamROM ivp).f t y μ = packTP 1 0 := by
  rfl

@[simp, grind =]
theorem timeParamROM_x0 {n p : ℕ} (ivp : ParametricIVP n p) (μ : Fin p → ℝ) :
    (timeParamROM ivp).x0 μ = packTP ivp.t0 μ := by
  rfl

private theorem contDiff_tpTime_any {p : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (tpTime (p := p)) := by
  have h : (tpTime (p := p)) = fun y ↦ y ⟨0, by omega⟩ := funext fun y ↦ tpTime_def y
  rw [h]; exact contDiff_apply ℝ (fun _ ↦ ℝ) _

private theorem contDiff_tpParam_any {p : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (tpParam (p := p)) := by
  have h : (tpParam (p := p)) = fun y j ↦ y ⟨1 + j.1, by omega⟩ :=
    funext fun y ↦ tpParam_def y
  rw [h]; exact contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _

/-- Smoothness of `timeParamDecoder x`: if `(t, μ) ↦ x t μ` is `ContDiff ℝ k`, then so is
`timeParamDecoder x`. -/
theorem contDiff_timeParamDecoder {n p : ℕ} {k : WithTop ℕ∞}
    {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ContDiff ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2)) :
    ContDiff ℝ k (timeParamDecoder x) :=
  hx.comp (contDiff_tpTime_any.prodMk contDiff_tpParam_any)

/-- The curve `(t, μ) ↦ packTP t μ` solves `timeParamROM ivp` on `(P, I)` whenever `ivp.t0 ∈ I`. -/
theorem timeParamROM_isSolutionOn {n p : ℕ} (ivp : ParametricIVP n p)
    {P : Set (Fin p → ℝ)} {I : Set ℝ} (ht0 : ivp.t0 ∈ I) :
    (timeParamROM ivp).IsSolutionOn P I (fun t μ ↦ packTP t μ) := by
  refine ⟨ht0, fun μ _ ↦ ⟨rfl, fun t _ ↦ ?_⟩⟩
  rw [timeParamROM_f, hasDerivWithinAt_pi]
  intro i
  simp only [packTP_def]
  split_ifs
  · exact hasDerivWithinAt_id t I
  · exact hasDerivWithinAt_const t I _

/-- Error-free `(1 + p)`-dimensional surrogate via `timeParamROM ivp` and `timeParamDecoder x`
whenever `x` solves `ivp` on `(P, I)`. -/
theorem thm_cor3_6_timeParamSurrogate {n p : ℕ} {ivp : ParametricIVP n p}
    {P : Set (Fin p → ℝ)} {I : Set ℝ} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ivp.IsSolutionOn P I x) :
    IsErrorFreeSurrogate ivp (timeParamROM ivp) (timeParamDecoder x) P I x :=
  ⟨rfl, fun t μ ↦ packTP t μ, timeParamROM_isSolutionOn ivp hx.1, fun _ _ _ _ ↦ by simp⟩

/-- Smooth error-free `(1 + p)`-dimensional surrogate: if `x` solves `ivp` on `(P, I)` and is
`ContDiff ℝ k` jointly in `(t, μ)`, there exist a reduced-order model of dimension `1 + p` and a
`ContDiff ℝ k` decoder forming an error-free surrogate for `x`. -/
theorem thm_cor3_6_smooth_surrogate {n p : ℕ} {k : WithTop ℕ∞}
    {ivp : ParametricIVP n p} {P : Set (Fin p → ℝ)} {I : Set ℝ}
    {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ivp.IsSolutionOn P I x)
    (hsmooth : ContDiff ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2)) :
    ∃ (rom : ParametricIVP (1 + p) p) (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)),
      IsErrorFreeSurrogate ivp rom φ P I x ∧ ContDiff ℝ k φ :=
  ⟨timeParamROM ivp, timeParamDecoder x, thm_cor3_6_timeParamSurrogate hx,
    contDiff_timeParamDecoder hsmooth⟩

/-- Local smoothness of `timeParamDecoder x` on `{y | tpTime y ∈ I ∧ tpParam y ∈ P}` when
`(t, μ) ↦ x t μ` is `ContDiffOn ℝ k` on `I ×ˢ P`. -/
theorem contDiffOn_timeParamDecoder {n p : ℕ} {k : WithTop ℕ∞}
    {P : Set (Fin p → ℝ)} {I : Set ℝ} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ContDiffOn ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2) (I ×ˢ P)) :
    ContDiffOn ℝ k (timeParamDecoder x)
      {y : Fin (1 + p) → ℝ | tpTime y ∈ I ∧ tpParam y ∈ P} :=
  hx.comp (contDiff_tpTime_any.prodMk contDiff_tpParam_any).contDiffOn fun _ hy ↦ hy

/-- Local-smoothness error-free `(1 + p)`-dimensional surrogate: if `x` solves `ivp` on `(P, I)`
and is `ContDiffOn ℝ k` on `I ×ˢ P`, there exist a `(1 + p)`-dimensional ROM and a decoder `φ`
which is `ContDiffOn ℝ k` on `{y | tpTime y ∈ I ∧ tpParam y ∈ P}` forming an error-free
surrogate. -/
theorem thm_cor3_6_smoothOn_surrogate {n p : ℕ} {k : WithTop ℕ∞}
    {ivp : ParametricIVP n p} {P : Set (Fin p → ℝ)} {I : Set ℝ}
    {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ivp.IsSolutionOn P I x)
    (hsmooth : ContDiffOn ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2) (I ×ˢ P)) :
    ∃ (rom : ParametricIVP (1 + p) p) (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)),
      IsErrorFreeSurrogate ivp rom φ P I x ∧
        ContDiffOn ℝ k φ {y : Fin (1 + p) → ℝ | tpTime y ∈ I ∧ tpParam y ∈ P} :=
  ⟨timeParamROM ivp, timeParamDecoder x, thm_cor3_6_timeParamSurrogate hx,
    contDiffOn_timeParamDecoder hsmooth⟩

/-- Nonlinear Petrov–Galerkin realization: if an encoder `ρ : ℝ^n → ℝ^{1+p}` is differentiable
along `x` and left-inverts `x` on `(P, I)`, then `petrovGalerkinNonlinearROM` paired with
`timeParamDecoder x` yields an error-free surrogate and satisfies the point-projection identities on
the solution image `x '' (I ×ˢ P)` and packed `(I ×ˢ P)` coordinates. -/
theorem thm_cor3_6_petrovGalerkin {n p : ℕ} {ivp : ParametricIVP n p}
    {ρ : (Fin n → ℝ) → (Fin (1 + p) → ℝ)}
    {P : Set (Fin p → ℝ)} {I : Set ℝ} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ivp.IsSolutionOn P I x)
    (hρdiff : ∀ μ ∈ P, ∀ t ∈ I, DifferentiableAt ℝ ρ (x t μ))
    (hinv : ∀ μ ∈ P, ∀ t ∈ I, ρ (x t μ) = packTP t μ) :
    IsErrorFreeSurrogate ivp (petrovGalerkinNonlinearROM ivp ρ (timeParamDecoder x))
        (timeParamDecoder x) P I x ∧
      (∀ u ∈ (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2) '' (I ×ˢ P),
        timeParamDecoder x (ρ u) = u) ∧
      (∀ t ∈ I, ∀ μ ∈ P, ρ (timeParamDecoder x (packTP t μ)) = packTP t μ) := by
  refine ⟨isErrorFreeSurrogate_petrovGalerkinNonlinearROM hx hρdiff ?_, ?_, ?_⟩
  · intro μ hμ t ht
    rw [hinv μ hμ t ht, timeParamDecoder_packTP]
  · rintro u ⟨⟨t, μ⟩, ⟨ht, hμ⟩, rfl⟩
    rw [hinv μ hμ t ht, timeParamDecoder_packTP]
  · intro t ht μ hμ
    rw [timeParamDecoder_packTP, hinv μ hμ t ht]

/-- Global point-projection property `HasPointProjection ρ (timeParamDecoder x)` whenever `ρ`
globally left-inverts `(t, μ) ↦ x t μ` into `packTP t μ`. -/
theorem hasPointProjection_timeParamDecoder {n p : ℕ}
    {ρ : (Fin n → ℝ) → (Fin (1 + p) → ℝ)} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hinv : ∀ t : ℝ, ∀ μ : Fin p → ℝ, ρ (x t μ) = packTP t μ) :
    HasPointProjection ρ (timeParamDecoder x) :=
  fun y ↦ by simp [timeParamDecoder_apply, hinv]

end TimeParamSurrogate

/-! ### 2. Snapshot Reconstruction Losses and Linear-Encoder Equivalence -/

section ReconstructionLoss

/-- Squared `ℓ^2` snapshot reconstruction loss `∑ i, ‖s_i - φ(ρ(s_i))‖_2^2` over `M` snapshots
in `ℝ^n` with encoder `ρ : ℝ^n → ℝ^r` and decoder `φ : ℝ^r → ℝ^n`. -/
def snapshotReconLoss {M n r : ℕ} (s : Fin M → (Fin n → ℝ))
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin M, l2NormSq (s i - φ (ρ (s i)))

/-- Definitional expansion of `snapshotReconLoss`. -/
theorem snapshotReconLoss_def {M n r : ℕ} (s : Fin M → (Fin n → ℝ))
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    snapshotReconLoss s ρ φ = ∑ i : Fin M, l2NormSq (s i - φ (ρ (s i))) := by
  rfl

/-- Nonnegativity of `snapshotReconLoss`. -/
theorem snapshotReconLoss_nonneg {M n r : ℕ} (s : Fin M → (Fin n → ℝ))
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    0 ≤ snapshotReconLoss s ρ φ :=
  Finset.sum_nonneg fun _ _ ↦ l2NormSq_nonneg _

/-- Vanishing criterion for `snapshotReconLoss`: it equals `0` iff `φ (ρ (s i)) = s i` for every
snapshot index `i`. -/
@[grind =]
theorem snapshotReconLoss_eq_zero_iff {M n r : ℕ} (s : Fin M → (Fin n → ℝ))
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    snapshotReconLoss s ρ φ = 0 ↔ ∀ i : Fin M, φ (ρ (s i)) = s i := by
  rw [snapshotReconLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ l2NormSq_nonneg _]
  simp_rw [l2NormSq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h i ↦ (h i (Finset.mem_univ i)).symm, fun h i _ ↦ (h i).symm⟩

/-- Squared `ℓ^2` extended snapshot reconstruction loss `∑ i, ‖z_i - φ_ext(Wᵀ z_i)‖_2^2` with
linear encoder matrix `W : Matrix (Fin (1 + n + p)) (Fin r) ℝ` and decoder
`φ_ext : ℝ^r → ℝ^{1 + n + p}`. -/
def extSnapshotReconLoss {M n r p : ℕ} (z : Fin M → (Fin (1 + n + p) → ℝ))
    (W : Matrix (Fin (1 + n + p)) (Fin r) ℝ)
    (φExt : (Fin r → ℝ) → (Fin (1 + n + p) → ℝ)) : ℝ :=
  ∑ i : Fin M, l2NormSq (z i - φExt (Wᵀ *ᵥ z i))

/-- Definitional expansion of `extSnapshotReconLoss`. -/
theorem extSnapshotReconLoss_def {M n r p : ℕ} (z : Fin M → (Fin (1 + n + p) → ℝ))
    (W : Matrix (Fin (1 + n + p)) (Fin r) ℝ)
    (φExt : (Fin r → ℝ) → (Fin (1 + n + p) → ℝ)) :
    extSnapshotReconLoss z W φExt = ∑ i : Fin M, l2NormSq (z i - φExt (Wᵀ *ᵥ z i)) := by
  rfl

/-- Bridge expressing `extSnapshotReconLoss` as `snapshotReconLoss` with the linear encoder
`u ↦ Wᵀ *ᵥ u`. -/
theorem extSnapshotReconLoss_eq_snapshotReconLoss {M n r p : ℕ}
    (z : Fin M → (Fin (1 + n + p) → ℝ))
    (W : Matrix (Fin (1 + n + p)) (Fin r) ℝ)
    (φExt : (Fin r → ℝ) → (Fin (1 + n + p) → ℝ)) :
    extSnapshotReconLoss z W φExt = snapshotReconLoss z (fun u ↦ Wᵀ *ᵥ u) φExt := by
  rfl

/-- Nonnegativity of `extSnapshotReconLoss`. -/
theorem extSnapshotReconLoss_nonneg {M n r p : ℕ} (z : Fin M → (Fin (1 + n + p) → ℝ))
    (W : Matrix (Fin (1 + n + p)) (Fin r) ℝ)
    (φExt : (Fin r → ℝ) → (Fin (1 + n + p) → ℝ)) :
    0 ≤ extSnapshotReconLoss z W φExt :=
  Finset.sum_nonneg fun _ _ ↦ l2NormSq_nonneg _

/-- Vanishing criterion for `extSnapshotReconLoss`: it equals `0` iff `φExt (Wᵀ *ᵥ z i) = z i`
for every snapshot index `i`. -/
@[grind =]
theorem extSnapshotReconLoss_eq_zero_iff {M n r p : ℕ} (z : Fin M → (Fin (1 + n + p) → ℝ))
    (W : Matrix (Fin (1 + n + p)) (Fin r) ℝ)
    (φExt : (Fin r → ℝ) → (Fin (1 + n + p) → ℝ)) :
    extSnapshotReconLoss z W φExt = 0 ↔ ∀ i : Fin M, φExt (Wᵀ *ᵥ z i) = z i := by
  rw [extSnapshotReconLoss_eq_snapshotReconLoss, snapshotReconLoss_eq_zero_iff]

/-- Canonical extended decoder `[t, μ]ᵀ ↦ [t, x(t; μ), μ]ᵀ` mapping reduced time–parameter
coordinates `y : Fin (1 + p) → ℝ` into `ℝ^{1 + n + p}`. -/
def extCanonicalDecoder {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (y : Fin (1 + p) → ℝ) : Fin (1 + n + p) → ℝ :=
  packExt (tpTime y) (x (tpTime y) (tpParam y)) (tpParam y)

/-- Definitional expansion of `extCanonicalDecoder`. -/
theorem extCanonicalDecoder_def {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    extCanonicalDecoder x = fun y ↦ packExt (tpTime y) (x (tpTime y) (tpParam y)) (tpParam y) := by
  rfl

/-- Evaluation of `extCanonicalDecoder` at `y : Fin (1 + p) → ℝ`. -/
@[simp, grind =]
theorem extCanonicalDecoder_apply {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (y : Fin (1 + p) → ℝ) :
    extCanonicalDecoder x y = packExt (tpTime y) (x (tpTime y) (tpParam y)) (tpParam y) := by
  rfl

/-- Action of `extCanonicalDecoder` on packed time–parameter coordinates `packTP t μ`. -/
theorem extCanonicalDecoder_packTP {n p : ℕ} (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (t : ℝ) (μ : Fin p → ℝ) :
    extCanonicalDecoder x (packTP t μ) = packExt t (x t μ) μ := by
  simp

/-- Smoothness of `extCanonicalDecoder x`: if `(t, μ) ↦ x t μ` is `ContDiff ℝ k`, then so is
`extCanonicalDecoder x`. -/
theorem contDiff_extCanonicalDecoder {n p : ℕ} {k : WithTop ℕ∞}
    {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ContDiff ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2)) :
    ContDiff ℝ k (extCanonicalDecoder x) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  simp only [extCanonicalDecoder_def, packExt_def]
  split_ifs
  · exact contDiff_tpTime_any
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp (contDiff_timeParamDecoder hx)
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_tpParam_any

/-- Local smoothness of `extCanonicalDecoder x` on `{y | tpTime y ∈ I ∧ tpParam y ∈ P}` when
`(t, μ) ↦ x t μ` is `ContDiffOn ℝ k` on `I ×ˢ P`. -/
theorem contDiffOn_extCanonicalDecoder {n p : ℕ} {k : WithTop ℕ∞}
    {P : Set (Fin p → ℝ)} {I : Set ℝ} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ContDiffOn ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2) (I ×ˢ P)) :
    ContDiffOn ℝ k (extCanonicalDecoder x)
      {y : Fin (1 + p) → ℝ | tpTime y ∈ I ∧ tpParam y ∈ P} := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  simp only [extCanonicalDecoder_def, packExt_def]
  split_ifs
  · exact contDiff_tpTime_any.contDiffOn
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp_contDiffOn (contDiffOn_timeParamDecoder hx)
  · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_tpParam_any).contDiffOn

/-- Exact reconstruction on extended snapshots: `extCanonicalMatrix n p` paired with
`extCanonicalDecoder x` achieves zero extended reconstruction loss. -/
theorem extSnapshotReconLoss_extCanonicalMatrix_eq_zero {M n p : ℕ}
    (z : Fin M → (Fin (1 + n + p) → ℝ)) (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i)) :
    extSnapshotReconLoss z (extCanonicalMatrix n p) (extCanonicalDecoder x) = 0 := by
  rw [extSnapshotReconLoss_eq_zero_iff]
  intro i
  rw [hz i, extCanonicalMatrix_transpose_mulVec_packExt, extCanonicalDecoder_packTP]

/-- `0` is the least extended snapshot reconstruction loss over all linear encoders
`W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ` and decoders `φExt`. -/
theorem isLeast_extSnapshotReconLoss {M n p : ℕ}
    (z : Fin M → (Fin (1 + n + p) → ℝ)) (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i)) :
    IsLeast
      {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ)
        (φExt : (Fin (1 + p) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ℓ = extSnapshotReconLoss z W φExt}
      0 := by
  refine ⟨⟨extCanonicalMatrix n p, extCanonicalDecoder x,
    (extSnapshotReconLoss_extCanonicalMatrix_eq_zero z t μ x hz).symm⟩, ?_⟩
  rintro _ ⟨W, φExt, rfl⟩
  exact extSnapshotReconLoss_nonneg z W φExt

/-- Smooth least extended snapshot reconstruction loss: when `(t, μ) ↦ x t μ` is `ContDiff ℝ k`,
`0` is the least loss over all linear encoders `W` and `ContDiff ℝ k` decoders `φExt`. -/
theorem isLeast_extSnapshotReconLoss_contDiff {M n p : ℕ} {k : WithTop ℕ∞}
    (z : Fin M → (Fin (1 + n + p) → ℝ)) (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i))
    (hx : ContDiff ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2)) :
    IsLeast
      {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ)
        (φExt : (Fin (1 + p) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ContDiff ℝ k φExt ∧ ℓ = extSnapshotReconLoss z W φExt}
      0 := by
  refine ⟨⟨extCanonicalMatrix n p, extCanonicalDecoder x, contDiff_extCanonicalDecoder hx,
    (extSnapshotReconLoss_extCanonicalMatrix_eq_zero z t μ x hz).symm⟩, ?_⟩
  rintro _ ⟨W, φExt, _, rfl⟩
  exact extSnapshotReconLoss_nonneg z W φExt

/-- Local-smoothness least extended snapshot reconstruction loss: when `(t, μ) ↦ x t μ` is
`ContDiffOn ℝ k` on `I ×ˢ P`, `0` is the least loss over linear encoders `W` and decoders `φExt`
that are `ContDiffOn ℝ k` on `{y | tpTime y ∈ I ∧ tpParam y ∈ P}`. -/
theorem isLeast_extSnapshotReconLoss_contDiffOn {M n p : ℕ} {k : WithTop ℕ∞}
    (z : Fin M → (Fin (1 + n + p) → ℝ)) (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i))
    (hx : ContDiffOn ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2) (I ×ˢ P)) :
    IsLeast
      {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ)
        (φExt : (Fin (1 + p) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ContDiffOn ℝ k φExt {y : Fin (1 + p) → ℝ | tpTime y ∈ I ∧ tpParam y ∈ P} ∧
          ℓ = extSnapshotReconLoss z W φExt}
      0 := by
  refine ⟨⟨extCanonicalMatrix n p, extCanonicalDecoder x, contDiffOn_extCanonicalDecoder hx,
    (extSnapshotReconLoss_extCanonicalMatrix_eq_zero z t μ x hz).symm⟩, ?_⟩
  rintro _ ⟨W, φExt, _, rfl⟩
  exact extSnapshotReconLoss_nonneg z W φExt

private theorem exists_dotProduct_ne_zero {n : ℕ} (D : Finset (Fin n → ℝ))
    (hD : ∀ d ∈ D, d ≠ 0) :
    ∃ v : Fin n → ℝ, ∀ d ∈ D, dotProduct v d ≠ 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert d D' hd ih =>
    obtain ⟨v', hv'⟩ := ih fun d' hd' ↦ hD d' (Finset.mem_insert_of_mem hd')
    have hd_ne : d ≠ 0 := hD d (Finset.mem_insert_self d D')
    by_cases hv'd : dotProduct v' d ≠ 0
    · refine ⟨v', fun d' hd' ↦ ?_⟩
      rcases Finset.mem_insert.mp hd' with rfl | hd''
      · exact hv'd
      · exact hv' d' hd''
    · have hv'd0 : dotProduct v' d = 0 := not_not.mp hv'd
      obtain ⟨m, hm⟩ : ∃ m : Fin n, d m ≠ 0 := Function.ne_iff.mp hd_ne
      let w : Fin n → ℝ := Pi.single m (1 : ℝ)
      have hwd : dotProduct w d = d m := by
        rw [dotProduct, Finset.sum_eq_single m]
        · simp [w]
        · intro j _ hj
          simp [w, Pi.single_eq_of_ne hj]
        · intro hnot
          exact absurd (Finset.mem_univ m) hnot
      let bad : (Fin n → ℝ) → ℝ := fun d' ↦
        if dotProduct w d' = 0 then 0 else -(dotProduct v' d') / dotProduct w d'
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : ℝ) (D'.image bad))
      have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ Finset.mem_insert_self _ _)
      refine ⟨v' + c • w, fun d' hd' ↦ ?_⟩
      rcases Finset.mem_insert.mp hd' with rfl | hd''
      · rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hv'd0, zero_add, hwd]
        exact mul_ne_zero hc0 hm
      · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        by_cases hwd' : dotProduct w d' = 0
        · rw [hwd', mul_zero, add_zero]
          exact hv' d' hd''
        · intro hzero
          have hce : c = bad d' := by
            dsimp only [bad]
            split_ifs
            exact (eq_div_iff hwd').mpr (by linarith)
          exact hc (Finset.mem_insert_of_mem (hce ▸ Finset.mem_image_of_mem bad hd''))

private theorem exists_contDiff_snapshotReconLoss_eq_zero {M n r : ℕ} (hr : 1 ≤ r)
    (s : Fin M → (Fin n → ℝ)) :
    ∃ (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)),
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) φ ∧
        snapshotReconLoss s ρ φ = 0 := by
  classical
  let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin M)).filter
    fun q ↦ s q.1 ≠ s q.2
  let D : Finset (Fin n → ℝ) := pairs.image fun q ↦ s q.1 - s q.2
  have hD : ∀ d ∈ D, d ≠ 0 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hq).2
  obtain ⟨v, hv⟩ := exists_dotProduct_ne_zero D hD
  have hinj : ∀ i j : Fin M, dotProduct v (s i) = dotProduct v (s j) → s i = s j := by
    intro i j hij
    by_contra hne
    have hmem : s i - s j ∈ D :=
      Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩,
          hne⟩, rfl⟩
    have hzero : dotProduct v (s i - s j) = 0 := by
      rw [dotProduct_sub, hij, sub_self]
    exact hv _ hmem hzero
  let α : Fin M → ℝ := fun i ↦ dotProduct v (s i)
  let A : Finset ℝ := Finset.univ.image α
  let ρ : (Fin n → ℝ) → (Fin r → ℝ) := fun u _ ↦ dotProduct v u
  let val : ℝ → (Fin n → ℝ) := fun a ↦ if h : ∃ i : Fin M, α i = a then s h.choose else 0
  let φ : (Fin r → ℝ) → (Fin n → ℝ) := fun y ↦
    ∑ a ∈ A, (∏ b ∈ A.erase a, ((y ⟨0, hr⟩ - b) / (a - b))) • val a
  have hdot : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u : Fin n → ℝ ↦ dotProduct v u) := by
    simp only [dotProduct]
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) m)
  have hρ : ContDiff ℝ (⊤ : WithTop ℕ∞) ρ := contDiff_pi.mpr fun _ ↦ hdot
  have hφ : ContDiff ℝ (⊤ : WithTop ℕ∞) φ := by
    refine ContDiff.sum fun a _ ↦ ?_
    have hprod : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun y : Fin r → ℝ ↦ ∏ b ∈ A.erase a, ((y ⟨0, hr⟩ - b) / (a - b))) :=
      contDiff_prod fun b _ ↦
        ((contDiff_apply ℝ (fun _ ↦ ℝ) (⟨0, hr⟩ : Fin r)).sub contDiff_const).div_const (a - b)
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℝ) (F := Fin n → ℝ)).comp
      (hprod.prodMk (contDiff_const (c := val a)))
  have hval : ∀ i : Fin M, val (α i) = s i := by
    intro i
    dsimp only [val]
    split
    · next h => exact hinj h.choose i h.choose_spec
    · next h => exact absurd ⟨i, rfl⟩ h
  refine ⟨ρ, φ, hρ, hφ, (snapshotReconLoss_eq_zero_iff s ρ φ).mpr fun i ↦ ?_⟩
  have hmem : α i ∈ A := Finset.mem_image_of_mem α (Finset.mem_univ i)
  dsimp only [φ, ρ]
  rw [Finset.sum_eq_single (α i)]
  · have hprod : (∏ b ∈ A.erase (α i), (α i - b) / (α i - b)) = 1 := by
      refine Finset.prod_eq_one fun b hb ↦ ?_
      exact div_self (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
    change (∏ b ∈ A.erase (α i), (α i - b) / (α i - b)) • val (α i) = s i
    rw [hprod, one_smul, hval i]
  · intro a ha hne
    have hmem_erase : α i ∈ A.erase a := Finset.mem_erase.mpr ⟨hne.symm, hmem⟩
    have hprod : (∏ b ∈ A.erase a, (dotProduct v (s i) - b) / (a - b)) = 0 :=
      Finset.prod_eq_zero hmem_erase (by simp [α])
    rw [hprod, zero_smul]
  · intro hnot
    exact absurd hmem hnot

/-- `0` is the least snapshot reconstruction loss over all pairs `(ρ, φ)` whenever `1 ≤ r` (in
particular for `r = p + 1` or `r = 1 + p`). -/
theorem isLeast_snapshotReconLoss {M n r : ℕ} (hr : 1 ≤ r) (s : Fin M → (Fin n → ℝ)) :
    IsLeast
      {ℓ : ℝ | ∃ (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)),
        ℓ = snapshotReconLoss s ρ φ}
      0 := by
  obtain ⟨ρ, φ, _, _, hzero⟩ := exists_contDiff_snapshotReconLoss_eq_zero hr s
  refine ⟨⟨ρ, φ, hzero.symm⟩, ?_⟩
  rintro _ ⟨ρ', φ', rfl⟩
  exact snapshotReconLoss_nonneg s ρ' φ'

/-- Smooth least snapshot reconstruction loss: for any `k : WithTop ℕ∞`, any `1 ≤ r`, and any
finite snapshot sequence `s`, `0` is the least reconstruction loss over all `ContDiff ℝ k`
pairs `(ρ, φ)`. -/
theorem isLeast_snapshotReconLoss_contDiff {M n r : ℕ} {k : WithTop ℕ∞}
    (hr : 1 ≤ r) (s : Fin M → (Fin n → ℝ)) :
    IsLeast
      {ℓ : ℝ | ∃ (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)),
        ContDiff ℝ k ρ ∧ ContDiff ℝ k φ ∧ ℓ = snapshotReconLoss s ρ φ}
      0 := by
  obtain ⟨ρ, φ, hρ, hφ, hzero⟩ := exists_contDiff_snapshotReconLoss_eq_zero hr s
  refine ⟨⟨ρ, φ, hρ.of_le le_top, hφ.of_le le_top, hzero.symm⟩, ?_⟩
  rintro _ ⟨ρ', φ', _, _, rfl⟩
  exact snapshotReconLoss_nonneg s ρ' φ'

/-- Linear-encoder equivalence theorem: the minimum snapshot reconstruction loss over all
nonlinear encoder–decoder pairs `(ρ, φ)` of latent dimension `1 + p` equals the minimum extended
snapshot reconstruction loss over all linear encoders `W` and nonlinear decoders `φExt` (both
equal `0`). -/
theorem thm_linEncoder_eq {M n p : ℕ} (z : Fin M → (Fin (1 + n + p) → ℝ))
    (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i)) :
    sInf {ℓ : ℝ | ∃ (ρ : (Fin n → ℝ) → (Fin (1 + p) → ℝ))
        (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)),
        ℓ = snapshotReconLoss (fun i ↦ x (t i) (μ i)) ρ φ} =
      sInf {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ)
        (φExt : (Fin (1 + p) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ℓ = extSnapshotReconLoss z W φExt} := by
  rw [(isLeast_snapshotReconLoss (by omega : 1 ≤ 1 + p) _).csInf_eq,
    (isLeast_extSnapshotReconLoss z t μ x hz).csInf_eq]

/-- Linear-encoder equivalence formulated directly with latent dimension `p + 1`. -/
theorem thm_linEncoder_eq_add_one {M n p : ℕ} (z : Fin M → (Fin (1 + n + p) → ℝ))
    (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i)) :
    sInf {ℓ : ℝ | ∃ (ρ : (Fin n → ℝ) → (Fin (p + 1) → ℝ))
        (φ : (Fin (p + 1) → ℝ) → (Fin n → ℝ)),
        ℓ = snapshotReconLoss (fun i ↦ x (t i) (μ i)) ρ φ} =
      sInf {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (p + 1)) ℝ)
        (φExt : (Fin (p + 1) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ℓ = extSnapshotReconLoss z W φExt} := by
  have hlhs := (isLeast_snapshotReconLoss (by omega : 1 ≤ p + 1)
    (fun i ↦ x (t i) (μ i))).csInf_eq
  have hrhs : IsLeast
      {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (p + 1)) ℝ)
        (φExt : (Fin (p + 1) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ℓ = extSnapshotReconLoss z W φExt} 0 := by
    let e1 : Fin (1 + p) ≃ Fin (p + 1) := finCongr (Nat.add_comm 1 p)
    let W' : Matrix (Fin (1 + n + p)) (Fin (p + 1)) ℝ :=
      (extCanonicalMatrix n p).submatrix id e1.symm
    let φ' : (Fin (p + 1) → ℝ) → (Fin (1 + n + p) → ℝ) :=
      fun y ↦ extCanonicalDecoder x (y ∘ e1)
    refine ⟨⟨W', φ', ?_⟩, fun _ ⟨_, _, h⟩ ↦ h ▸ extSnapshotReconLoss_nonneg z _ _⟩
    symm
    rw [extSnapshotReconLoss_eq_zero_iff]
    intro i
    have hmul : (W'ᵀ *ᵥ z i) ∘ e1 = (extCanonicalMatrix n p)ᵀ *ᵥ z i := by
      ext j
      simp [W', Matrix.mulVec, dotProduct, e1]
    change extCanonicalDecoder x ((W'ᵀ *ᵥ z i) ∘ e1) = z i
    rw [hmul, hz i, extCanonicalMatrix_transpose_mulVec_packExt, extCanonicalDecoder_packTP]
  rw [hlhs, hrhs.csInf_eq]

/-- Smooth linear-encoder equivalence theorem: when `(t, μ) ↦ x t μ` is `ContDiff ℝ k`, the
minimum `snapshotReconLoss` over `ContDiff ℝ k` pairs `(ρ, φ)` equals the minimum
`extSnapshotReconLoss` over linear encoders `W` and `ContDiff ℝ k` decoders `φExt` (both equal
`0`), with the extended minimum attained by `(extCanonicalMatrix n p, extCanonicalDecoder x)`. -/
theorem thm_linEncoder_smooth {M n p : ℕ} {k : WithTop ℕ∞}
    (z : Fin M → (Fin (1 + n + p) → ℝ))
    (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i))
    (hx : ContDiff ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2)) :
    sInf {ℓ : ℝ | ∃ (ρ : (Fin n → ℝ) → (Fin (1 + p) → ℝ))
        (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)),
        ContDiff ℝ k ρ ∧ ContDiff ℝ k φ ∧
          ℓ = snapshotReconLoss (fun i ↦ x (t i) (μ i)) ρ φ} =
      sInf {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ)
        (φExt : (Fin (1 + p) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ContDiff ℝ k φExt ∧ ℓ = extSnapshotReconLoss z W φExt} := by
  rw [(isLeast_snapshotReconLoss_contDiff (k := k) (by omega : 1 ≤ 1 + p) _).csInf_eq,
    (isLeast_extSnapshotReconLoss_contDiff z t μ x hz hx).csInf_eq]

/-- Local-smoothness linear-encoder equivalence theorem: when `(t, μ) ↦ x t μ` is
`ContDiffOn ℝ k` on `I ×ˢ P`, the minimum `snapshotReconLoss` over `ContDiff ℝ k` pairs `(ρ, φ)`
equals the minimum `extSnapshotReconLoss` over linear encoders `W` and decoders `φExt` that are
`ContDiffOn ℝ k` on `{y | tpTime y ∈ I ∧ tpParam y ∈ P}` (both equal `0`), with the extended minimum
attained by `(extCanonicalMatrix n p, extCanonicalDecoder x)`. -/
theorem thm_linEncoder_smoothOn {M n p : ℕ} {k : WithTop ℕ∞}
    (z : Fin M → (Fin (1 + n + p) → ℝ))
    (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i))
    (hx : ContDiffOn ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2) (I ×ˢ P)) :
    sInf {ℓ : ℝ | ∃ (ρ : (Fin n → ℝ) → (Fin (1 + p) → ℝ))
        (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)),
        ContDiff ℝ k ρ ∧ ContDiff ℝ k φ ∧
          ℓ = snapshotReconLoss (fun i ↦ x (t i) (μ i)) ρ φ} =
      sInf {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ)
        (φExt : (Fin (1 + p) → ℝ) → (Fin (1 + n + p) → ℝ)),
        ContDiffOn ℝ k φExt {y : Fin (1 + p) → ℝ | tpTime y ∈ I ∧ tpParam y ∈ P} ∧
          ℓ = extSnapshotReconLoss z W φExt} := by
  rw [(isLeast_snapshotReconLoss_contDiff (k := k) (by omega : 1 ≤ 1 + p) _).csInf_eq,
    (isLeast_extSnapshotReconLoss_contDiffOn z t μ x P I hz hx).csInf_eq]

/-- Explicit-encoder smooth realization: when `(t, μ) ↦ x t μ` is `ContDiff ℝ k` and a
`ContDiff ℝ k` encoder `ρ` left-inverts `x` on the snapshots `(t i, μ i)`, the canonical decoders
`timeParamDecoder x` and `extCanonicalDecoder x` are both `ContDiff ℝ k` and realize zero
reconstruction loss on the original and extended snapshot sets. -/
theorem thm_linEncoder_smooth_with_encoder {M n p : ℕ} {k : WithTop ℕ∞}
    (z : Fin M → (Fin (1 + n + p) → ℝ))
    (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (ρ : (Fin n → ℝ) → (Fin (1 + p) → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i))
    (hx : ContDiff ℝ k (fun q : ℝ × (Fin p → ℝ) ↦ x q.1 q.2))
    (hρ : ContDiff ℝ k ρ)
    (hinv : ∀ i : Fin M, ρ (x (t i) (μ i)) = packTP (t i) (μ i)) :
    ContDiff ℝ k ρ ∧ ContDiff ℝ k (timeParamDecoder x) ∧
      ContDiff ℝ k (extCanonicalDecoder x) ∧
      snapshotReconLoss (fun i ↦ x (t i) (μ i)) ρ (timeParamDecoder x) = 0 ∧
      extSnapshotReconLoss z (extCanonicalMatrix n p) (extCanonicalDecoder x) = 0 := by
  refine ⟨hρ, contDiff_timeParamDecoder hx, contDiff_extCanonicalDecoder hx, ?_,
    extSnapshotReconLoss_extCanonicalMatrix_eq_zero z t μ x hz⟩
  rw [snapshotReconLoss_eq_zero_iff]
  intro i
  rw [hinv i, timeParamDecoder_packTP]

end ReconstructionLoss

/-! ### 3. Compiled-Source Proof Erratum and Counterexample -/

section ProofErratumCounterexample

/-- The extended decoder formula written in the compiled proof of the linear-encoder theorem:
`[t, μ]ᵀ ↦ [1, φ(t, μ), 1_{1×p}]ᵀ`, replacing time `t` and parameters `μ` with ones. -/
def paperProofDecoder {n p : ℕ} (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ))
    (y : Fin (1 + p) → ℝ) : Fin (1 + n + p) → ℝ :=
  packExt 1 (φ y) (fun _ ↦ 1)

/-- Definitional expansion of `paperProofDecoder`. -/
theorem paperProofDecoder_def {n p : ℕ} (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)) :
    paperProofDecoder φ = fun y ↦ packExt 1 (φ y) (fun _ ↦ 1) := by
  rfl

/-- Evaluation of `paperProofDecoder` at `y : Fin (1 + p) → ℝ`. -/
@[simp, grind =]
theorem paperProofDecoder_apply {n p : ℕ} (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ))
    (y : Fin (1 + p) → ℝ) :
    paperProofDecoder φ y = packExt 1 (φ y) (fun _ ↦ 1) := by
  rfl

/-- Lower bound on the extended snapshot reconstruction loss of `paperProofDecoder φ` against
`extCanonicalMatrix n p`: every snapshot incurs at least the time-and-parameter discrepancy
`(t i - 1) ^ 2 + ‖μ i - 1‖_2^2`. -/
theorem extSnapshotReconLoss_paperProofDecoder_ge {M n p : ℕ}
    (z : Fin M → (Fin (1 + n + p) → ℝ)) (t : Fin M → ℝ) (μ : Fin M → (Fin p → ℝ))
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (hz : ∀ i : Fin M, z i = packExt (t i) (x (t i) (μ i)) (μ i))
    (φ : (Fin (1 + p) → ℝ) → (Fin n → ℝ)) :
    ∑ i : Fin M, ((t i - 1) ^ 2 + l2NormSq (μ i - fun _ ↦ 1)) ≤
      extSnapshotReconLoss z (extCanonicalMatrix n p) (paperProofDecoder φ) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hz i, extCanonicalMatrix_transpose_mulVec_packExt, paperProofDecoder_apply, ← packExt_sub,
    l2NormSq_packExt]
  linarith [l2NormSq_nonneg (x (t i) (μ i) - φ (packTP (t i) (μ i)))]

/-- Counterexample showing that `paperProofDecoder φ` fails to attain zero reconstruction loss
when `(t₀, μ₀) ≠ (1, 1)`: on `n = 1`, `p = 1`, `M = 1` with the smooth IVP solution
`x₀(t; μ) = 0` at `t₀ = 2`, `μ₀ = 0`, `z₀ = packExt 2 0 0`, EVERY choice of
`φ : (Fin 2 → ℝ) → (Fin 1 → ℝ)` incurs extended reconstruction loss at least `2 > 0`, whereas
`extCanonicalDecoder x₀` attains `0`. -/
theorem paperProofDecoder_counterexample :
    let z₀ : Fin (1 + 1 + 1) → ℝ := packExt 2 (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)
    let x₀ : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let ivp₀ : ParametricIVP 1 1 := ⟨0, fun _ _ _ ↦ 0, fun _ ↦ 0⟩
    ivp₀.IsSolutionOn Set.univ Set.univ x₀ ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ x₀ q.1 q.2) ∧
      z₀ = packExt 2 (x₀ 2 0) 0 ∧
      extSnapshotReconLoss (M := 1) (fun _ ↦ z₀) (extCanonicalMatrix 1 1)
        (extCanonicalDecoder x₀) = 0 ∧
      ∀ φ : (Fin 2 → ℝ) → (Fin 1 → ℝ),
        2 ≤ extSnapshotReconLoss (M := 1) (fun _ ↦ z₀) (extCanonicalMatrix 1 1)
          (paperProofDecoder φ) ∧
        0 < extSnapshotReconLoss (M := 1) (fun _ ↦ z₀) (extCanonicalMatrix 1 1)
          (paperProofDecoder φ) := by
  intro z₀ x₀ ivp₀
  have hsol : ivp₀.IsSolutionOn Set.univ Set.univ x₀ :=
    ⟨Set.mem_univ 0, fun _ _ ↦ ⟨rfl, fun t _ ↦ (hasDerivWithinAt_const t Set.univ 0)⟩⟩
  have hcont : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ x₀ q.1 q.2) :=
    contDiff_const
  have hzero : extSnapshotReconLoss (M := 1) (fun _ ↦ z₀) (extCanonicalMatrix 1 1)
      (extCanonicalDecoder x₀) = 0 :=
    extSnapshotReconLoss_extCanonicalMatrix_eq_zero (fun _ ↦ z₀) (fun _ ↦ 2) (fun _ ↦ 0) x₀
      fun _ ↦ rfl
  refine ⟨hsol, hcont, rfl, hzero, fun φ ↦ ?_⟩
  have hge := extSnapshotReconLoss_paperProofDecoder_ge (M := 1) (fun _ ↦ z₀) (fun _ ↦ 2)
    (fun _ ↦ 0) x₀ (fun _ ↦ rfl) φ
  have hval : (∑ _ : Fin 1, (((2 : ℝ) - 1) ^ 2 + l2NormSq ((0 : Fin 1 → ℝ) - fun _ ↦ 1))) =
      2 := by
    rw [Fin.sum_univ_one, l2NormSq_def, Fin.sum_univ_one]
    norm_num
  rw [hval] at hge
  exact ⟨hge, lt_of_lt_of_le (by norm_num) hge⟩

/-- Counterexample showing that the `(time × parameter)`-to-solution map need not possess a left
inverse `ρ = φ⁻¹` even on a non-constant, globally analytic parametric IVP: for `n = 2`, `p = 1`,
`\dot{x}_0 = x_0`, `\dot{x}_1 = 1`, `x(0; μ) = [exp(μ_0), μ_0]ᵀ`, the global solution
`x(t; μ) = [exp(μ_0 + t), μ_0 + t]ᵀ` satisfies `x 1 ![0] = x 0 ![1]`, so no encoder `ρ` satisfies
`ρ (x t μ) = packTP t μ` (equivalently `¬ HasPointProjection ρ (timeParamDecoder x)`), while the
repaired `timeParamROM` surrogate and smooth extended-snapshot equivalence still hold. -/
theorem noGlobalInverse_counterexample :
    let ivp₁ : ParametricIVP 2 1 := ⟨0, fun _ x _ ↦ ![x 0, 1], fun μ ↦ ![Real.exp (μ 0), μ 0]⟩
    let x₁ : ℝ → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun t μ ↦ ![Real.exp (μ 0 + t), μ 0 + t]
    ivp₁.IsSolutionOn Set.univ Set.univ x₁ ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ x₁ q.1 q.2) ∧
      x₁ 0 (fun _ ↦ 0) ≠ x₁ 1 (fun _ ↦ 0) ∧
      (¬ ∃ ρ : (Fin 2 → ℝ) → (Fin (1 + 1) → ℝ),
        ∀ (t : ℝ) (μ : Fin 1 → ℝ), ρ (x₁ t μ) = packTP t μ) ∧
      (¬ ∃ ρ : (Fin 2 → ℝ) → (Fin (1 + 1) → ℝ),
        HasPointProjection ρ (timeParamDecoder x₁)) := by
  intro ivp₁ x₁
  have hsol : ivp₁.IsSolutionOn Set.univ Set.univ x₁ := by
    refine ⟨Set.mem_univ 0, fun μ _ ↦ ⟨?_, fun t _ ↦ ?_⟩⟩
    · simp [x₁, ivp₁]
    · rw [hasDerivWithinAt_pi]
      intro i
      rcases i with ⟨_ | _ | k, hk⟩
      · have hadd : HasDerivAt (fun s : ℝ ↦ μ 0 + s) 1 t := (hasDerivAt_id t).const_add (μ 0)
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ 0 + s))
            (Real.exp (μ 0 + t) * 1) t :=
          (Real.hasDerivAt_exp (μ 0 + t)).comp t hadd
        have hderiv : HasDerivAt (fun s : ℝ ↦ x₁ s μ 0) (Real.exp (μ 0 + t)) t := by
          simpa [x₁, mul_one] using hexp
        exact hderiv.hasDerivWithinAt
      · have hlin : HasDerivAt (fun s : ℝ ↦ x₁ s μ 1) 1 t := by
          simpa [x₁] using (hasDerivAt_id t).const_add (μ 0)
        exact hlin.hasDerivWithinAt
      · omega
  have hcont : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ x₁ q.1 q.2) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    rcases i with ⟨_ | _ | k, hk⟩
    · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ Real.exp (q.2 0 + q.1))
      exact Real.contDiff_exp.comp
        (((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd).add contDiff_fst)
    · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ q.2 0 + q.1)
      exact ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd).add contDiff_fst
    · omega
  have hnonconst : x₁ 0 (fun _ ↦ 0) ≠ x₁ 1 (fun _ ↦ 0) := by
    intro h
    have h1 := congrFun h 1
    simp [x₁] at h1
  have heq : x₁ 1 ![0] = x₁ 0 ![1] := by
    ext i
    fin_cases i <;> simp [x₁]
  have hnoinv : ¬ ∃ ρ : (Fin 2 → ℝ) → (Fin (1 + 1) → ℝ),
      ∀ (t : ℝ) (μ : Fin 1 → ℝ), ρ (x₁ t μ) = packTP t μ := by
    rintro ⟨ρ, hρ⟩
    have htp := (hρ 1 ![0]).symm.trans (congrArg ρ heq |>.trans (hρ 0 ![1]))
    have h0 : tpTime (packTP (1 : ℝ) (![0] : Fin 1 → ℝ)) =
        tpTime (packTP (0 : ℝ) (![1] : Fin 1 → ℝ)) :=
      congrArg tpTime htp
    simp at h0
  have hnopp : ¬ ∃ ρ : (Fin 2 → ℝ) → (Fin (1 + 1) → ℝ),
      HasPointProjection ρ (timeParamDecoder x₁) := by
    rintro ⟨ρ, hρ⟩
    exact hnoinv ⟨ρ, fun t μ ↦ by
      simpa [timeParamDecoder_packTP] using hρ (packTP t μ)⟩
  exact ⟨hsol, hcont, hnonconst, hnoinv, hnopp⟩

end ProofErratumCounterexample

/-! ### 4. Non-Vacuity Witnesses on Two-Dimensional Parametric IVPs -/

section NonVacuityWitnesses

/-- Concrete two-dimensional parametric IVP (`n = 2`, `p = 1`) with parameter-dependent vector
field and initial condition:
`\dot{x}_0 = μ_0 x_0`, `\dot{x}_1 = 1`, `x(0; μ) = [1, μ_0]ᵀ`. -/
def expLinearIVP : ParametricIVP 2 1 where
  t0 := 0
  f := fun _ x μ ↦ ![μ 0 * x 0, 1]
  x0 := fun μ ↦ ![1, μ 0]

/-- Explicit closed-form solution `x(t; μ) = [exp(μ_0 t), t + μ_0]ᵀ` of `expLinearIVP`. -/
noncomputable def expLinearSol (t : ℝ) (μ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (μ 0 * t), t + μ 0]

/-- `expLinearSol` solves `expLinearIVP` globally on `Set.univ × Set.univ`. -/
theorem expLinearIVP_isSolutionOn :
    expLinearIVP.IsSolutionOn Set.univ Set.univ expLinearSol := by
  refine ⟨Set.mem_univ 0, fun μ _ ↦ ⟨?_, fun t _ ↦ ?_⟩⟩
  · simp [expLinearSol, expLinearIVP]
  · rw [hasDerivWithinAt_pi]
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · have hmul : HasDerivAt (fun s : ℝ ↦ μ 0 * s) (μ 0 * 1) t :=
        (hasDerivAt_id t).const_mul (μ 0)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ 0 * s))
          (Real.exp (μ 0 * t) * (μ 0 * 1)) t :=
        (Real.hasDerivAt_exp (μ 0 * t)).comp t hmul
      have hderiv : HasDerivAt (fun s : ℝ ↦ expLinearSol s μ 0) (μ 0 * Real.exp (μ 0 * t)) t := by
        simpa [expLinearSol, mul_one, mul_comm] using hexp
      exact hderiv.hasDerivWithinAt
    · have hlin : HasDerivAt (fun s : ℝ ↦ expLinearSol s μ 1) 1 t := by
        simpa [expLinearSol] using (hasDerivAt_id t).add_const (μ 0)
      exact hlin.hasDerivWithinAt
    · omega

/-- The `(time × parameter)`-to-solution map `expLinearSol` is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_expLinearSol :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ expLinearSol q.1 q.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  rcases i with ⟨_ | _ | k, hk⟩
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ Real.exp (q.2 0 * q.1))
    exact Real.contDiff_exp.comp
      (((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd).mul contDiff_fst)
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : ℝ × (Fin 1 → ℝ) ↦ q.1 + q.2 0)
    exact contDiff_fst.add ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd)
  · omega

/-- Witness instantiating `thm_cor3_6_timeParamSurrogate` and `thm_cor3_6_smooth_surrogate` on
`expLinearIVP` and `expLinearSol`. -/
theorem expLinear_cor3_6_witness :
    IsErrorFreeSurrogate expLinearIVP (timeParamROM expLinearIVP)
        (timeParamDecoder expLinearSol) Set.univ Set.univ expLinearSol ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) (timeParamDecoder expLinearSol) :=
  ⟨thm_cor3_6_timeParamSurrogate expLinearIVP_isSolutionOn,
    contDiff_timeParamDecoder contDiff_expLinearSol⟩

/-- Concrete two-snapshot witness instantiating `extSnapshotReconLoss_extCanonicalMatrix_eq_zero`,
`isLeast_extSnapshotReconLoss_contDiff`, `thm_linEncoder_eq`, and `thm_linEncoder_smooth` on
`expLinearSol` at `(t₀, μ₀) = (0, 1)` and `(t₁, μ₁) = (1, 2)`. -/
theorem expLinear_linEncoder_witness :
    let t : Fin 2 → ℝ := ![0, 1]
    let μ : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 1, fun _ ↦ 2]
    let z : Fin 2 → (Fin (1 + 2 + 1) → ℝ) := fun i ↦ packExt (t i) (expLinearSol (t i) (μ i)) (μ i)
    extSnapshotReconLoss z (extCanonicalMatrix 2 1) (extCanonicalDecoder expLinearSol) = 0 ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) (extCanonicalDecoder expLinearSol) ∧
      IsLeast
        {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + 2 + 1)) (Fin (1 + 1)) ℝ)
          (φExt : (Fin (1 + 1) → ℝ) → (Fin (1 + 2 + 1) → ℝ)),
          ContDiff ℝ (⊤ : WithTop ℕ∞) φExt ∧ ℓ = extSnapshotReconLoss z W φExt}
        0 ∧
      sInf {ℓ : ℝ | ∃ (ρ : (Fin 2 → ℝ) → (Fin (1 + 1) → ℝ))
          (φ : (Fin (1 + 1) → ℝ) → (Fin 2 → ℝ)),
          ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) φ ∧
            ℓ = snapshotReconLoss (fun i ↦ expLinearSol (t i) (μ i)) ρ φ} =
        sInf {ℓ : ℝ | ∃ (W : Matrix (Fin (1 + 2 + 1)) (Fin (1 + 1)) ℝ)
          (φExt : (Fin (1 + 1) → ℝ) → (Fin (1 + 2 + 1) → ℝ)),
          ContDiff ℝ (⊤ : WithTop ℕ∞) φExt ∧ ℓ = extSnapshotReconLoss z W φExt} := by
  intro t μ z
  exact ⟨extSnapshotReconLoss_extCanonicalMatrix_eq_zero z t μ expLinearSol fun _ ↦ rfl,
    contDiff_extCanonicalDecoder contDiff_expLinearSol,
    isLeast_extSnapshotReconLoss_contDiff z t μ expLinearSol (fun _ ↦ rfl) contDiff_expLinearSol,
    thm_linEncoder_smooth z t μ expLinearSol (fun _ ↦ rfl) contDiff_expLinearSol⟩

/-- Globally invertible two-dimensional parametric IVP (`n = 2`, `p = 1`):
`\dot{x}_0 = x_0`, `\dot{x}_1 = 1`, `x(0; μ) = [exp(μ_0), -μ_0]ᵀ`. -/
noncomputable def expShiftIVP : ParametricIVP 2 1 where
  t0 := 0
  f := fun _ x _ ↦ ![x 0, 1]
  x0 := fun μ ↦ ![Real.exp (μ 0), -μ 0]

/-- Solution `x(t; μ) = [exp(μ_0 + t), t - μ_0]ᵀ` of `expShiftIVP`. -/
noncomputable def expShiftSol (t : ℝ) (μ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (μ 0 + t), t - μ 0]

/-- Smooth global left-inverse encoder `ρ(u) = [(log(u_0) + u_1)/2, (log(u_0) - u_1)/2]ᵀ` for
`expShiftSol`. -/
noncomputable def expShiftEncoder (u : Fin 2 → ℝ) : Fin (1 + 1) → ℝ :=
  packTP ((Real.log (u 0) + u 1) / 2) (fun _ ↦ (Real.log (u 0) - u 1) / 2)

/-- `expShiftSol` solves `expShiftIVP` globally on `Set.univ × Set.univ`. -/
theorem expShiftIVP_isSolutionOn :
    expShiftIVP.IsSolutionOn Set.univ Set.univ expShiftSol := by
  refine ⟨Set.mem_univ 0, fun μ _ ↦ ⟨?_, fun t _ ↦ ?_⟩⟩
  · simp [expShiftSol, expShiftIVP]
  · rw [hasDerivWithinAt_pi]
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · have hadd : HasDerivAt (fun s : ℝ ↦ μ 0 + s) 1 t := (hasDerivAt_id t).const_add (μ 0)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ 0 + s))
          (Real.exp (μ 0 + t) * 1) t :=
        (Real.hasDerivAt_exp (μ 0 + t)).comp t hadd
      have hderiv : HasDerivAt (fun s : ℝ ↦ expShiftSol s μ 0) (Real.exp (μ 0 + t)) t := by
        simpa [expShiftSol, mul_one] using hexp
      exact hderiv.hasDerivWithinAt
    · have hlin : HasDerivAt (fun s : ℝ ↦ expShiftSol s μ 1) 1 t := by
        simpa [expShiftSol] using (hasDerivAt_id t).sub_const (μ 0)
      exact hlin.hasDerivWithinAt
    · omega

/-- Witness instantiating `thm_cor3_6_petrovGalerkin` globally on `expShiftIVP`, `expShiftSol`,
and `expShiftEncoder`. -/
theorem expShift_petrovGalerkin_witness :
    IsErrorFreeSurrogate expShiftIVP
        (petrovGalerkinNonlinearROM expShiftIVP expShiftEncoder (timeParamDecoder expShiftSol))
        (timeParamDecoder expShiftSol) Set.univ Set.univ expShiftSol ∧
      (∀ u ∈ (fun q : ℝ × (Fin 1 → ℝ) ↦ expShiftSol q.1 q.2) '' (Set.univ ×ˢ Set.univ),
        timeParamDecoder expShiftSol (expShiftEncoder u) = u) ∧
      (∀ t : ℝ, ∀ μ : Fin 1 → ℝ,
        expShiftEncoder (timeParamDecoder expShiftSol (packTP t μ)) = packTP t μ) := by
  have hdiff : ∀ μ ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ t ∈ (Set.univ : Set ℝ),
      DifferentiableAt ℝ expShiftEncoder (expShiftSol t μ) := by
    intro μ _ t _
    have hpos : expShiftSol t μ 0 ≠ 0 := (Real.exp_pos (μ 0 + t)).ne'
    have hd0 : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ u 0) (expShiftSol t μ) :=
      ((contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 2) (n := 1)).differentiable one_ne_zero
        (expShiftSol t μ))
    have hd1 : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ u 1) (expShiftSol t μ) :=
      ((contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 2) (n := 1)).differentiable one_ne_zero
        (expShiftSol t μ))
    have hdlog : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ Real.log (u 0)) (expShiftSol t μ) :=
      hd0.log hpos
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [expShiftEncoder, packTP_def]
    simp only [div_eq_mul_inv]
    split_ifs
    · exact (hdlog.fun_add hd1).mul_const (2 : ℝ)⁻¹
    · exact (hdlog.fun_sub hd1).mul_const (2 : ℝ)⁻¹
  have hinv : ∀ μ ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ t ∈ (Set.univ : Set ℝ),
      expShiftEncoder (expShiftSol t μ) = packTP t μ := by
    intro μ _ t _
    ext i
    simp only [expShiftEncoder, expShiftSol, packTP_def]
    split_ifs
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_exp]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_exp]
      have hi0 : (⟨i.1 - 1, by omega⟩ : Fin 1) = 0 := Fin.ext (by omega)
      rw [hi0]
      ring
  have hpg := thm_cor3_6_petrovGalerkin expShiftIVP_isSolutionOn hdiff hinv
  exact ⟨hpg.1, hpg.2.1, fun t μ ↦ hpg.2.2 t (Set.mem_univ t) μ (Set.mem_univ μ)⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_03853
