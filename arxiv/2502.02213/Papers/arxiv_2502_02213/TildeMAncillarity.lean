module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Garcia Rasines, G. Alastair Young,
   "Sampling models for selective inference", arXiv:2502.02213,
   https://arxiv.org/abs/2502.02213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02213.Ancillarity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Section 4 (Part 2): $\tilde{M}$-Ancillarity and Proposition 2

This module formalizes Definition 1 (`\label{DEF: tilde_M}`, `sn-article.tex:320-322`) and
Proposition 2 (`sn-article.tex:325-336`) of Daniel García Rasines and G. Alastair Young,
*Sampling models for selective inference* (`arXiv:2502.02213`).

## Main declarations

- `Papers.arxiv_2502_02213.SmoothOpenBijection`,
  `Papers.arxiv_2502_02213.transformedDensity1D`,
  `Papers.arxiv_2502_02213.IsTildeMAncillary1D`,
  `Papers.arxiv_2502_02213.IsExactTildeMAncillary1D`:
  Definition 1 (`\label{DEF: tilde_M}`, `sn-article.tex:320-322`) in one dimension.
- `Papers.arxiv_2502_02213.proposition2_counterexample_discontinuous_phi`:
  genuine counterexample showing that the literal unregularized statement of Proposition 2
  (`sn-article.tex:325-327`, assuming only $\varphi(\psi; a) > 0$) fails without smoothness of
  $a \mapsto \varphi(\psi; a)$.
- `Papers.arxiv_2502_02213.antiderivSmoothOpenBijection`,
  `Papers.arxiv_2502_02213.isTildeMAncillary1D_selective_iff`,
  `Papers.arxiv_2502_02213.isExactTildeMAncillary1D_selective_iff`:
  explicit FTC construction of the Jacobian-matching smooth bijection (repairing the extra
  $|J h_1^{-1}|$ factor in `sn-article.tex:334`) and the sharp smooth-weight repair of
  Proposition 2 (`sn-article.tex:325-336`) in one dimension.
- `Papers.arxiv_2502_02213.SmoothOpenBijectionRn`,
  `Papers.arxiv_2502_02213.IsTildeMAncillaryRn`,
  `Papers.arxiv_2502_02213.coordZeroSmoothOpenBijection`,
  `Papers.arxiv_2502_02213.isTildeMAncillaryRn_selective_iff`:
  multivariate $\tilde{M}$-ancillarity on open subsets of $\mathbb{R}^d$, explicit coordinate-0
  antiderivative diffeomorphism with prescribed positive smooth Jacobian determinant, and the full
  multivariate smooth-weight repair of Proposition 2 on $\mathbb{R}^d$ for all $d \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2502_02213

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Pointwise

universe u

/-! ### Definition 1 (`\label{DEF: tilde_M}`, `sn-article.tex:320-322`) -/

/-- A $C^\infty$ smooth bijection (diffeomorphism) $h : \mathcal{A} \to h(\mathcal{A})$ between
open subsets of $\mathbb{R}$ (`\label{DEF: tilde_M}`, `sn-article.tex:320-322`). -/
structure SmoothOpenBijection (𝒜 : Set ℝ) where
  /-- Forward smooth map $h : \mathcal{A} \to h(\mathcal{A})$. -/
  toFun : ℝ → ℝ
  /-- Inverse smooth map $h^{-1} : h(\mathcal{A}) \to \mathcal{A}$. -/
  invFun : ℝ → ℝ
  /-- Open image $h(\mathcal{A}) \subseteq \mathbb{R}$. -/
  target : Set ℝ
  /-- Openness of $h(\mathcal{A})$. -/
  isOpen_target : IsOpen target
  /-- Forward mapping property $h(\mathcal{A}) \subseteq \mathrm{target}$. -/
  mapsTo : Set.MapsTo toFun 𝒜 target
  /-- Inverse mapping property $h^{-1}(\mathrm{target}) \subseteq \mathcal{A}$. -/
  invMapsTo : Set.MapsTo invFun target 𝒜
  /-- Left inverse on $\mathcal{A}$: $h^{-1}(h(a)) = a$. -/
  left_inv : Set.LeftInvOn invFun toFun 𝒜
  /-- Right inverse on $\mathrm{target}$: $h(h^{-1}(z)) = z$. -/
  right_inv : Set.RightInvOn invFun toFun target
  /-- Smoothness ($C^\infty$) of $h$ on $\mathcal{A}$. -/
  contDiffOn_toFun : ContDiffOn ℝ (⊤ : ℕ∞) toFun 𝒜
  /-- Smoothness ($C^\infty$) of $h^{-1}$ on $\mathrm{target}$. -/
  contDiffOn_invFun : ContDiffOn ℝ (⊤ : ℕ∞) invFun target
  /-- Nonvanishing derivative of $h^{-1}$ on $\mathrm{target}$. -/
  deriv_invFun_ne_zero : ∀ z ∈ target, deriv invFun z ≠ 0

/-- The identity smooth bijection on an open set $\mathcal{A} \subseteq \mathbb{R}$. -/
def SmoothOpenBijection.refl {𝒜 : Set ℝ} (h𝒜 : IsOpen 𝒜) : SmoothOpenBijection 𝒜 where
  toFun := id
  invFun := id
  target := 𝒜
  isOpen_target := h𝒜
  mapsTo := fun _ ha ↦ ha
  invMapsTo := fun _ ha ↦ ha
  left_inv := fun _ _ ↦ rfl
  right_inv := fun _ _ ↦ rfl
  contDiffOn_toFun := contDiffOn_id
  contDiffOn_invFun := contDiffOn_id
  deriv_invFun_ne_zero := fun _ _ ↦ by simp

@[simp]
lemma SmoothOpenBijection.refl_toFun {𝒜 : Set ℝ} (h𝒜 : IsOpen 𝒜) :
    (SmoothOpenBijection.refl h𝒜).toFun = id := by rfl

@[simp]
lemma SmoothOpenBijection.refl_invFun {𝒜 : Set ℝ} (h𝒜 : IsOpen 𝒜) :
    (SmoothOpenBijection.refl h𝒜).invFun = id := by rfl

@[simp]
lemma SmoothOpenBijection.refl_target {𝒜 : Set ℝ} (h𝒜 : IsOpen 𝒜) :
    (SmoothOpenBijection.refl h𝒜).target = 𝒜 := by rfl

/-- Composition of two smooth bijections $h_1 : \mathcal{A} \to \mathcal{Z}_1$ and
$h_2 : \mathcal{Z}_1 \to \mathcal{Z}_2$ (`sn-article.tex:334`). -/
def SmoothOpenBijection.comp {𝒜 : Set ℝ} (h₁ : SmoothOpenBijection 𝒜)
    (h₂ : SmoothOpenBijection h₁.target) : SmoothOpenBijection 𝒜 where
  toFun := h₂.toFun ∘ h₁.toFun
  invFun := h₁.invFun ∘ h₂.invFun
  target := h₂.target
  isOpen_target := h₂.isOpen_target
  mapsTo := h₂.mapsTo.comp h₁.mapsTo
  invMapsTo := h₁.invMapsTo.comp h₂.invMapsTo
  left_inv := fun a ha ↦ by
    change h₁.invFun (h₂.invFun (h₂.toFun (h₁.toFun a))) = a
    rw [h₂.left_inv (h₁.mapsTo ha), h₁.left_inv ha]
  right_inv := fun z hz ↦ by
    change h₂.toFun (h₁.toFun (h₁.invFun (h₂.invFun z))) = z
    rw [h₁.right_inv (h₂.invMapsTo hz), h₂.right_inv hz]
  contDiffOn_toFun := h₂.contDiffOn_toFun.comp h₁.contDiffOn_toFun h₁.mapsTo
  contDiffOn_invFun := h₁.contDiffOn_invFun.comp h₂.contDiffOn_invFun h₂.invMapsTo
  deriv_invFun_ne_zero := fun z hz ↦ by
    have hd₂ : DifferentiableAt ℝ h₂.invFun z :=
      (h₂.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
        (h₂.isOpen_target.mem_nhds hz)
    have hd₁ : DifferentiableAt ℝ h₁.invFun (h₂.invFun z) :=
      (h₁.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
        (h₁.isOpen_target.mem_nhds (h₂.invMapsTo hz))
    rw [deriv_comp z hd₁ hd₂]
    exact mul_ne_zero (h₁.deriv_invFun_ne_zero _ (h₂.invMapsTo hz)) (h₂.deriv_invFun_ne_zero z hz)

/-- The change-of-variables density $f_{h(A)}(z) = f_A(h^{-1}(z)) \, |(h^{-1})'(z)|$ of $h(A)$
under a smooth bijection $h : \mathcal{A} \to h(\mathcal{A})$ (`sn-article.tex:321`, `334`). -/
noncomputable def transformedDensity1D {𝒜 : Set ℝ} (h : SmoothOpenBijection 𝒜)
    (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  f (h.invFun z) * |deriv h.invFun z|

lemma transformedDensity1D_def {𝒜 : Set ℝ} (h : SmoothOpenBijection 𝒜) (f : ℝ → ℝ) :
    transformedDensity1D h f = fun z ↦ f (h.invFun z) * |deriv h.invFun z| := by rfl

@[simp]
lemma transformedDensity1D_apply {𝒜 : Set ℝ} (h : SmoothOpenBijection 𝒜) (f : ℝ → ℝ) (z : ℝ) :
    transformedDensity1D h f z = f (h.invFun z) * |deriv h.invFun z| := by rfl

/-- **Definition 1** (`\label{DEF: tilde_M}`, `sn-article.tex:320-322`): $A$ with open sample space
$\mathcal{A} \subseteq \mathbb{R}$ is $\tilde{M}$-ancillary for $\psi$ if for every
$\psi \in \Theta_1$ there exists a smooth bijection $h : \mathcal{A} \to h(\mathcal{A})$ such that
$\{f_{h(A)}(\cdot; \psi, \chi) : \chi \in \Theta_2\}$ provides a perfect fit for every $z \in
h(\mathcal{A})$. -/
def IsTildeMAncillary1D {Θ₁ Θ₂ : Type*} (𝒜 : Set ℝ) (fA : Θ₁ → Θ₂ → ℝ → ℝ) : Prop :=
  ∀ ψ : Θ₁, ∃ h : SmoothOpenBijection 𝒜,
    ∀ z ∈ h.target, HasPerfectFit h.target (fun χ ↦ transformedDensity1D h (fA ψ χ)) z

lemma isTildeMAncillary1D_def {Θ₁ Θ₂ : Type*} (𝒜 : Set ℝ) (fA : Θ₁ → Θ₂ → ℝ → ℝ) :
    IsTildeMAncillary1D 𝒜 fA =
      (∀ ψ : Θ₁, ∃ h : SmoothOpenBijection 𝒜,
        ∀ z ∈ h.target, HasPerfectFit h.target (fun χ ↦ transformedDensity1D h (fA ψ χ)) z) := by
  rfl

@[simp]
lemma isTildeMAncillary1D_iff {Θ₁ Θ₂ : Type*} (𝒜 : Set ℝ) (fA : Θ₁ → Θ₂ → ℝ → ℝ) :
    IsTildeMAncillary1D 𝒜 fA ↔
      ∀ ψ : Θ₁, ∃ h : SmoothOpenBijection 𝒜,
        ∀ z ∈ h.target, HasPerfectFit h.target (fun χ ↦ transformedDensity1D h (fA ψ χ)) z := by
  rfl

/-- Exact-mode variant of $\tilde{M}$-ancillarity (`sn-article.tex:320-322`, `334`), where every
$z \in h(\mathcal{A})$ is an exact global mode of $f_{h(A)}(\cdot; \psi, \hat\chi(z))$. -/
def IsExactTildeMAncillary1D {Θ₁ Θ₂ : Type*} (𝒜 : Set ℝ) (fA : Θ₁ → Θ₂ → ℝ → ℝ) : Prop :=
  ∀ ψ : Θ₁, ∃ h : SmoothOpenBijection 𝒜,
    ∀ z ∈ h.target, HasExactMode h.target (fun χ ↦ transformedDensity1D h (fA ψ χ)) z

lemma isExactTildeMAncillary1D_def {Θ₁ Θ₂ : Type*} (𝒜 : Set ℝ) (fA : Θ₁ → Θ₂ → ℝ → ℝ) :
    IsExactTildeMAncillary1D 𝒜 fA =
      (∀ ψ : Θ₁, ∃ h : SmoothOpenBijection 𝒜,
        ∀ z ∈ h.target, HasExactMode h.target (fun χ ↦ transformedDensity1D h (fA ψ χ)) z) := by
  rfl

@[simp]
lemma isExactTildeMAncillary1D_iff {Θ₁ Θ₂ : Type*} (𝒜 : Set ℝ) (fA : Θ₁ → Θ₂ → ℝ → ℝ) :
    IsExactTildeMAncillary1D 𝒜 fA ↔
      ∀ ψ : Θ₁, ∃ h : SmoothOpenBijection 𝒜,
        ∀ z ∈ h.target, HasExactMode h.target (fun χ ↦ transformedDensity1D h (fA ψ χ)) z := by
  rfl

/-- Exact-mode $\tilde{M}$-ancillarity implies approximate-mode $\tilde{M}$-ancillarity. -/
theorem IsExactTildeMAncillary1D.isTildeMAncillary1D {Θ₁ Θ₂ : Type*} {𝒜 : Set ℝ}
    {fA : Θ₁ → Θ₂ → ℝ → ℝ} (h : IsExactTildeMAncillary1D 𝒜 fA) :
    IsTildeMAncillary1D 𝒜 fA := by
  rw [isExactTildeMAncillary1D_iff] at h
  rw [isTildeMAncillary1D_iff]
  intro ψ
  rcases h ψ with ⟨hb, hmode⟩
  exact ⟨hb, fun z hz ↦ (hmode z hz).hasPerfectFit hz⟩

/-! ### Counterexample to Literal Proposition 2 without Smoothness of $\varphi(\psi; \cdot)$ -/

/-- Discontinuous positive step selection function $p(t, a) = 1$ for $a > 0$ and $1/2$ for
$a \le 0$ used to refute the unregularized literal statement of Proposition 2
(`sn-article.tex:325-327`). -/
noncomputable def stepSelectionCounterex (_ : ℝ) (a : ℝ) : ℝ :=
  if 0 < a then 1 else 1 / 2

lemma stepSelectionCounterex_def :
    stepSelectionCounterex = fun _ a ↦ if 0 < a then 1 else 1 / 2 := by rfl

@[simp]
lemma stepSelectionCounterex_apply (t a : ℝ) :
    stepSelectionCounterex t a = if 0 < a then 1 else 1 / 2 := by rfl

/-- Counterexample to the literal unregularized statement of Proposition 2
(`sn-article.tex:325-327`): for independent $T \sim N(\psi, 1)$ and $A \sim N(\chi, 1)$ on
$\mathcal{A} = \mathbb{R}$ with the valid selection function $p(t, a) = \mathbf{1}_{a > 0} +
\frac{1}{2}\mathbf{1}_{a \le 0}$, we have $\varphi(\psi; a) \in \{1/2, 1\} > 0$ everywhere and
$\varphi(\psi, \chi) > 0$ everywhere, and $A$ is $\tilde{M}$-ancillary (with exact modes) in the
non-selective model, yet $A$ is **not** $\tilde{M}$-ancillary in the selective model because every
smooth bijection preserves the factor-$2$ jump at $a = 0$. -/
theorem proposition2_counterexample_discontinuous_phi :
    let fA : ℝ → ℝ → ℝ → ℝ := fun _ χ a ↦ gaussianPDFReal χ 1 a
    let fTA : ℝ → ℝ → ℝ → ℝ := fun ψ _ t ↦ gaussianPDFReal ψ 1 t
    let p : ℝ → ℝ → ℝ := stepSelectionCounterex
    (∀ t a, 0 ≤ p t a ∧ p t a ≤ 1) ∧
    (∀ ψ a, 0 < condSelectionProb volume fTA p ψ a) ∧
    (∀ ψ χ, 0 < jointSelectionProb volume volume (fA ψ χ) fTA p ψ) ∧
    IsTildeMAncillary1D Set.univ fA ∧
    ¬ IsTildeMAncillary1D Set.univ (selectiveMarginalA volume volume fA fTA p) := by
  intro fA fTA p
  have hcond : ∀ ψ a, condSelectionProb volume fTA p ψ a = if 0 < a then 1 else 1 / 2 := by
    intro ψ a
    simp only [condSelectionProb_apply, fTA, p, stepSelectionCounterex_apply]
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one ψ (v := 1) (by norm_num), one_mul]
  have hφa_pos : ∀ ψ a, 0 < condSelectionProb volume fTA p ψ a := by
    intro ψ a; rw [hcond ψ a]; split_ifs <;> norm_num
  have hφa_ge : ∀ ψ a, (1 / 2 : ℝ) ≤ condSelectionProb volume fTA p ψ a := by
    intro ψ a; rw [hcond ψ a]; split_ifs <;> norm_num
  have hφ_pos : ∀ ψ χ, 0 < jointSelectionProb volume volume (fA ψ χ) fTA p ψ := by
    intro ψ χ
    simp only [jointSelectionProb_apply]
    have hlow : (1 / 2 : ℝ) ≤ ∫ a : ℝ, fA ψ χ a * condSelectionProb volume fTA p ψ a := by
      have h1 : (1 / 2 : ℝ) = ∫ a : ℝ, fA ψ χ a * (1 / 2 : ℝ) := by
        rw [integral_mul_const, integral_gaussianPDFReal_eq_one χ (v := 1) (by norm_num), one_mul]
      rw [h1]
      refine integral_mono ?_ ?_ fun a ↦
        mul_le_mul_of_nonneg_left (hφa_ge ψ a) (gaussianPDFReal_nonneg χ 1 a)
      · exact (integrable_gaussianPDFReal χ 1).mul_const (1 / 2)
      · have hmeas : AEStronglyMeasurable (fun a ↦ condSelectionProb volume fTA p ψ a) volume := by
          have : (fun a ↦ condSelectionProb volume fTA p ψ a) =
              fun a ↦ if 0 < a then 1 else 1 / 2 :=
            funext (hcond ψ)
          rw [this]
          exact Measurable.aestronglyMeasurable
            (Measurable.ite (measurableSet_lt measurable_const measurable_id)
              measurable_const measurable_const)
        refine Integrable.mono' (integrable_gaussianPDFReal χ 1)
          ((integrable_gaussianPDFReal χ 1).aestronglyMeasurable.mul hmeas) ?_
        filter_upwards with a
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg χ 1 a),
          abs_of_pos (hφa_pos ψ a)]
        have hle1 : condSelectionProb volume fTA p ψ a ≤ 1 := by
          rw [hcond ψ a]; split_ifs <;> norm_num
        nlinarith [gaussianPDFReal_nonneg χ 1 a]
    linarith
  refine ⟨?_, hφa_pos, hφ_pos, ?_, ?_⟩
  · intro t a; simp [p, stepSelectionCounterex_apply]; split_ifs <;> norm_num
  · apply IsExactTildeMAncillary1D.isTildeMAncillary1D
    rw [isExactTildeMAncillary1D_iff]
    intro ψ
    refine ⟨SmoothOpenBijection.refl isOpen_univ, fun z _ ↦ ?_⟩
    rw [hasExactMode_iff]
    refine ⟨z, ?_, ?_⟩
    · simp only [transformedDensity1D_apply, SmoothOpenBijection.refl, id_eq, fA]
      rw [deriv_id, abs_one, mul_one]
      exact gaussianPDFReal_pos (μ := z) (v := 1) z (by norm_num)
    · intro z' _
      simp only [transformedDensity1D_apply, SmoothOpenBijection.refl, id_eq, fA]
      rw [deriv_id, deriv_id, abs_one, mul_one, mul_one, gaussianPDFReal_def]
      dsimp only
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · rw [isTildeMAncillary1D_iff]
    intro hTilde
    rcases hTilde 0 with ⟨h, hfit⟩
    set z₀ : ℝ := h.toFun 0
    have hz₀ : z₀ ∈ h.target := h.mapsTo (Set.mem_univ 0)
    have h0_inv : h.invFun z₀ = 0 := h.left_inv (Set.mem_univ 0)
    rcases (hasPerfectFit_iff _ _ _).mp (hfit z₀ hz₀) (1 / 4) (by norm_num) with ⟨χ, hbdd, hlt⟩
    set Z : ℝ := jointSelectionProb volume volume (fA 0 χ) fTA p 0
    have hZ : 0 < Z := hφ_pos 0 χ
    set base : ℝ → ℝ := fun z ↦ gaussianPDFReal χ 1 (h.invFun z) * |deriv h.invFun z| / Z
    have hbase_cont : ContinuousAt base z₀ := by
      have hinv_cont : ContinuousAt h.invFun z₀ :=
        h.contDiffOn_invFun.continuousOn.continuousAt (h.isOpen_target.mem_nhds hz₀)
      have hgauss_cont : Continuous (gaussianPDFReal χ 1) := by
        unfold gaussianPDFReal
        fun_prop
      have hderiv_cont : ContinuousAt (deriv h.invFun) z₀ := by
        have hcd := ((contDiffOn_infty_iff_deriv_of_isOpen h.isOpen_target).mp
          h.contDiffOn_invFun).2
        exact hcd.continuousOn.continuousAt (h.isOpen_target.mem_nhds hz₀)
      exact (((hgauss_cont.continuousAt.comp hinv_cont).mul hderiv_cont.abs).div_const Z)
    have hbase_pos : 0 < base z₀ := by
      dsimp [base]
      exact div_pos
        (mul_pos (gaussianPDFReal_pos (μ := χ) (v := 1) (h.invFun z₀) (by norm_num))
          (abs_pos.mpr (h.deriv_invFun_ne_zero z₀ hz₀))) hZ
    have hto_cont : ContinuousAt h.toFun 0 :=
      h.contDiffOn_toFun.continuousOn.continuousAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
    have hcomp_cont : ContinuousAt (fun a ↦ base (h.toFun a)) 0 := hbase_cont.comp hto_cont
    have hmem_nhds : ∀ᶠ a in 𝓝 (0 : ℝ), (3 / 4 : ℝ) * base z₀ < base (h.toFun a) :=
      hcomp_cont.eventually (Ioi_mem_nhds (by linarith))
    rcases Metric.eventually_nhds_iff.mp hmem_nhds with ⟨δ, hδ, hδ_prop⟩
    set a₁ : ℝ := δ / 2
    have ha₁_pos : 0 < a₁ := half_pos hδ
    have ha₁_dist : dist a₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha₁_pos]
      dsimp [a₁]
      linarith
    have hbase_a₁ : (3 / 4 : ℝ) * base z₀ < base (h.toFun a₁) := hδ_prop ha₁_dist
    have hz₁ : h.toFun a₁ ∈ h.target := h.mapsTo (Set.mem_univ a₁)
    have hval_z₀ : transformedDensity1D h (selectiveMarginalA volume volume fA fTA p 0 χ) z₀ =
        (1 / 2 : ℝ) * base z₀ := by
      simp only [transformedDensity1D_apply, selectiveMarginalA_apply, h0_inv, hcond, lt_irrefl,
        ↓reduceIte, base, Z, fA]
      ring
    have hval_z₁ : transformedDensity1D h (selectiveMarginalA volume volume fA fTA p 0 χ)
        (h.toFun a₁) = base (h.toFun a₁) := by
      simp only [transformedDensity1D_apply, selectiveMarginalA_apply,
        h.left_inv (Set.mem_univ a₁), hcond, ha₁_pos, ↓reduceIte, base, Z, fA]
      ring
    have hle_sup : base (h.toFun a₁) ≤
        sSup ((transformedDensity1D h (selectiveMarginalA volume volume fA fTA p 0 χ)) ''
          h.target) := by
      rw [← hval_z₁]
      exact le_csSup hbdd ⟨h.toFun a₁, hz₁, rfl⟩
    rw [hval_z₀] at hlt
    nlinarith

/-! ### FTC Construction of Jacobian-Matching Smooth Bijection on an Open Interval -/

private lemma intervalIntegral_hasDerivAt_of_contDiffOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {w : ℝ → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w I)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt (fun y ↦ ∫ u in x₀..y, w u) (w x) x := by
  have hsub : Set.uIcc x₀ x ⊆ I := hI_conn.convex.ordConnected.uIcc_subset hx₀ hx
  have hint : IntervalIntegrable w volume x₀ x :=
    (hw.continuousOn.mono hsub).intervalIntegrable
  have hcont : ContinuousAt w x := hw.continuousOn.continuousAt (hI_open.mem_nhds hx)
  have hsm : StronglyMeasurableAtFilter w (𝓝 x) volume :=
    hw.continuousOn.stronglyMeasurableAtFilter hI_open x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont

private lemma contDiffOn_intervalIntegral_of_contDiffOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {w : ℝ → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ∫ u in x₀..x, w u) I := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen hI_open]
  refine ⟨fun x hx ↦
    (intervalIntegral_hasDerivAt_of_contDiffOn hI_open hI_conn hw hx₀ hx).differentiableAt
      |>.differentiableWithinAt, ?_⟩
  refine hw.congr fun x hx ↦ ?_
  exact (intervalIntegral_hasDerivAt_of_contDiffOn hI_open hI_conn hw hx₀ hx).deriv

private lemma contDiffOn_inv_of_hasDerivAt {I J : Set ℝ} (hJ_open : IsOpen J)
    {w G : ℝ → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w I) (hw_pos : ∀ x ∈ I, 0 < w x)
    (hG_maps : Set.MapsTo G J I)
    (hG_deriv : ∀ y ∈ J, HasDerivAt G (w (G y))⁻¹ y) :
    ContDiffOn ℝ (⊤ : ℕ∞) G J := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy ↦ (hG_deriv y hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    refine ⟨fun y hy ↦ (hG_deriv y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    have hdw : Set.EqOn (deriv G) (fun y ↦ (w (G y))⁻¹) J :=
      fun y hy ↦ (hG_deriv y hy).deriv
    have hcd_inv : ContDiffOn ℝ n (fun y ↦ (w (G y))⁻¹) J :=
      ((hw.of_le (by simp)).comp ih hG_maps).inv fun y hy ↦ (hw_pos _ (hG_maps hy)).ne'
    exact hcd_inv.congr hdw

/-- Explicit FTC construction of a smooth bijection $h_2 : I \to h_2(I)$ on a nonempty open
interval $I \subseteq \mathbb{R}$ with prescribed smooth positive derivative $h_2'(x) = w(x) > 0$
(so $(h_2^{-1})'(z) = w(h_2^{-1}(z))^{-1} > 0$), repairing the Jacobian-matching step of
Proposition 2 (`sn-article.tex:334`). -/
noncomputable def antiderivSmoothOpenBijection {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w I) (hw_pos : ∀ x ∈ I, 0 < w x) :
    SmoothOpenBijection I := by
  classical
  let x₀ : ℝ := hI_ne.some
  have hx₀ : x₀ ∈ I := hI_ne.some_mem
  let F : ℝ → ℝ := fun x ↦ ∫ u in x₀..x, w u
  have hconv : Convex ℝ I := hI_conn.convex
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F I :=
    contDiffOn_intervalIntegral_of_contDiffOn hI_open hI_conn hw hx₀
  have hF_deriv : ∀ x ∈ I, HasDerivAt F (w x) x :=
    fun x hx ↦ intervalIntegral_hasDerivAt_of_contDiffOn hI_open hI_conn hw hx₀ hx
  have hF_smono : StrictMonoOn F I := by
    refine strictMonoOn_of_deriv_pos hconv hF_cd.continuousOn fun x hx ↦ ?_
    have hx' : x ∈ I := interior_subset hx
    rw [(hF_deriv x hx').deriv]
    exact hw_pos x hx'
  have hJ_open : IsOpen (F '' I) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨x, hx, rfl⟩
    rcases Metric.isOpen_iff.mp hI_open x hx with ⟨δ, hδ, hball⟩
    have ha_mem : x - δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
    have hb_mem : x + δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
    have hab_sub : Set.Icc (x - δ / 2) (x + δ / 2) ⊆ I := hconv.ordConnected.out ha_mem hb_mem
    have hlt_l : F (x - δ / 2) < F x := hF_smono ha_mem hx (by linarith)
    have hlt_r : F x < F (x + δ / 2) := hF_smono hx hb_mem (by linarith)
    refine ⟨min (F x - F (x - δ / 2)) (F (x + δ / 2) - F x),
      lt_min (sub_pos.mpr hlt_l) (sub_pos.mpr hlt_r), ?_⟩
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have hz_mem : z ∈ Set.Icc (F (x - δ / 2)) (F (x + δ / 2)) := by
      constructor
      · linarith [min_le_left (F x - F (x - δ / 2)) (F (x + δ / 2) - F x)]
      · linarith [min_le_right (F x - F (x - δ / 2)) (F (x + δ / 2) - F x)]
    have h_iv := intermediate_value_Icc (by linarith : x - δ / 2 ≤ x + δ / 2)
      (hF_cd.continuousOn.mono hab_sub) hz_mem
    rcases h_iv with ⟨t, ht, rfl⟩
    exact ⟨t, hab_sub ht, rfl⟩
  let G : ℝ → ℝ := Function.invFunOn F I
  have hF_inj : Set.InjOn F I := hF_smono.injOn
  have hG_left : Set.LeftInvOn G F I := hF_inj.leftInvOn_invFunOn
  have hG_right : Set.RightInvOn G F (F '' I) := (Set.surjOn_image F I).rightInvOn_invFunOn
  have hG_maps : Set.MapsTo G (F '' I) I := by
    rintro y ⟨x, hx, rfl⟩
    rw [hG_left hx]
    exact hx
  have hG_cont : ContinuousOn G (F '' I) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases Metric.isOpen_iff.mp hI_open x hx with ⟨δ₀, hδ₀, hball⟩
    set δ : ℝ := min (ε / 2) (δ₀ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hδ₀)
    have ha_mem : x - δ ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ]
      linarith [min_le_right (ε / 2) (δ₀ / 2)])
    have hb_mem : x + δ ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ]
      linarith [min_le_right (ε / 2) (δ₀ / 2)])
    have hlt_l : F (x - δ) < F x := hF_smono ha_mem hx (by linarith)
    have hlt_r : F x < F (x + δ) := hF_smono hx hb_mem (by linarith)
    refine ⟨min (F x - F (x - δ)) (F (x + δ) - F x),
      lt_min (sub_pos.mpr hlt_l) (sub_pos.mpr hlt_r), ?_⟩
    intro z hz hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hGz_mem : G z ∈ I := hG_maps hz
    have hFGz : F (G z) = z := hG_right hz
    have hgt : x - δ < G z := by
      by_contra hle
      push Not at hle
      have : F (G z) ≤ F (x - δ) := hF_smono.monotoneOn hGz_mem ha_mem hle
      linarith [min_le_left (F x - F (x - δ)) (F (x + δ) - F x)]
    have hlt : G z < x + δ := by
      by_contra hge
      push Not at hge
      have : F (x + δ) ≤ F (G z) := hF_smono.monotoneOn hb_mem hGz_mem hge
      linarith [min_le_right (F x - F (x - δ)) (F (x + δ) - F x)]
    rw [hG_left hx, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (δ₀ / 2)]
  have hG_deriv : ∀ y ∈ F '' I, HasDerivAt G (w (G y))⁻¹ y := by
    intro y hy
    have hGy : G y ∈ I := hG_maps hy
    have hF_sderiv : HasStrictDerivAt F (w (G y)) (G y) := by
      have hcd1 : ContDiffAt ℝ 1 F (G y) :=
        (hF_cd.of_le (by simp)).contDiffAt (hI_open.mem_nhds hGy)
      exact hcd1.hasStrictDerivAt (hF_deriv (G y) hGy) one_ne_zero
    have hG_contAt : ContinuousAt G y := hG_cont.continuousAt (hJ_open.mem_nhds hy)
    have hFG_ev : ∀ᶠ z in 𝓝 y, F (G z) = z :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hy) fun z hz ↦ hG_right hz
    exact (hF_sderiv.of_local_left_inverse hG_contAt (hw_pos _ hGy).ne' hFG_ev).hasDerivAt
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (F '' I) :=
    contDiffOn_inv_of_hasDerivAt hJ_open hw hw_pos hG_maps hG_deriv
  exact
    { toFun := F
      invFun := G
      target := F '' I
      isOpen_target := hJ_open
      mapsTo := Set.mapsTo_image F I
      invMapsTo := hG_maps
      left_inv := hG_left
      right_inv := hG_right
      contDiffOn_toFun := hF_cd
      contDiffOn_invFun := hG_cd
      deriv_invFun_ne_zero := fun y hy ↦ by
        rw [(hG_deriv y hy).deriv]
        exact inv_ne_zero (hw_pos _ (hG_maps hy)).ne' }

/-- Exact inverse-derivative identity for `antiderivSmoothOpenBijection`:
$(h_2^{-1})'(z) = w(h_2^{-1}(z))^{-1}$ for every $z \in h_2(I)$. -/
theorem antiderivSmoothOpenBijection_deriv_invFun {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w I) (hw_pos : ∀ x ∈ I, 0 < w x)
    {z : ℝ} (hz : z ∈ (antiderivSmoothOpenBijection hI_open hI_conn hI_ne w hw hw_pos).target) :
    deriv (antiderivSmoothOpenBijection hI_open hI_conn hI_ne w hw hw_pos).invFun z =
      (w ((antiderivSmoothOpenBijection hI_open hI_conn hI_ne w hw hw_pos).invFun z))⁻¹ := by
  set h := antiderivSmoothOpenBijection hI_open hI_conn hI_ne w hw hw_pos
  have hinv_mem : h.invFun z ∈ I := h.invMapsTo hz
  have hF_deriv : HasDerivAt h.toFun (w (h.invFun z)) (h.invFun z) :=
    intervalIntegral_hasDerivAt_of_contDiffOn hI_open hI_conn hw hI_ne.some_mem hinv_mem
  have hG_deriv : HasDerivAt h.invFun (deriv h.invFun z) z :=
    ((h.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h.isOpen_target.mem_nhds hz)).hasDerivAt
  have hcomp : HasDerivAt (h.toFun ∘ h.invFun) (w (h.invFun z) * deriv h.invFun z) z :=
    hF_deriv.comp z hG_deriv
  have hid : HasDerivAt (h.toFun ∘ h.invFun) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.isOpen_target.mem_nhds hz) fun y hy ↦ h.right_inv hy)
  have hmul : w (h.invFun z) * deriv h.invFun z = 1 := hcomp.unique hid
  exact eq_inv_of_mul_eq_one_right hmul

private lemma hasPerfectFit_of_pos_scale_comp {𝒳₁ 𝒳₂ Λ : Type*}
    {S₁ : Set 𝒳₁} {S₂ : Set 𝒳₂} {g₁ : Λ → 𝒳₁ → ℝ} {g₂ : Λ → 𝒳₂ → ℝ}
    {φ : 𝒳₂ → 𝒳₁} (hbij : Set.BijOn φ S₂ S₁)
    {c : Λ → ℝ} (hc : ∀ lam, 0 < c lam)
    (heq : ∀ lam, ∀ z₂ ∈ S₂, g₂ lam z₂ = c lam * g₁ lam (φ z₂))
    {z₂ : 𝒳₂} (hz₂ : z₂ ∈ S₂) (hfit : HasPerfectFit S₁ g₁ (φ z₂)) :
    HasPerfectFit S₂ g₂ z₂ := by
  rw [hasPerfectFit_iff] at hfit ⊢
  intro ε hε
  rcases hfit ε hε with ⟨lam, hbdd₁, hlt₁⟩
  have himg : (g₂ lam) '' S₂ = (fun r ↦ c lam * r) '' ((g₁ lam) '' S₁) := by
    ext y
    constructor
    · rintro ⟨x₂, hx₂, rfl⟩
      exact ⟨g₁ lam (φ x₂), ⟨φ x₂, hbij.mapsTo hx₂, rfl⟩, (heq lam x₂ hx₂).symm⟩
    · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩
      rcases hbij.surjOn hx₁ with ⟨x₂, hx₂, rfl⟩
      exact ⟨x₂, hx₂, heq lam x₂ hx₂⟩
  have hbdd₂ : BddAbove ((g₂ lam) '' S₂) := by
    rw [himg]
    rcases hbdd₁ with ⟨M, hM⟩
    refine ⟨c lam * M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM hr) (hc lam).le
  have hsup : sSup ((g₂ lam) '' S₂) = c lam * sSup ((g₁ lam) '' S₁) := by
    rw [himg]
    have hsmul : (fun r ↦ c lam * r) '' ((g₁ lam) '' S₁) = c lam • ((g₁ lam) '' S₁) := rfl
    rw [hsmul, Real.sSup_smul_of_nonneg (hc lam).le, smul_eq_mul]
  refine ⟨lam, hbdd₂, ?_⟩
  rw [hsup, heq lam z₂ hz₂]
  have hmul := mul_lt_mul_of_pos_left hlt₁ (hc lam)
  linarith

private lemma hasExactMode_of_pos_scale_comp {𝒳₁ 𝒳₂ Λ : Type*}
    {S₁ : Set 𝒳₁} {S₂ : Set 𝒳₂} {g₁ : Λ → 𝒳₁ → ℝ} {g₂ : Λ → 𝒳₂ → ℝ}
    {φ : 𝒳₂ → 𝒳₁} (hmaps : Set.MapsTo φ S₂ S₁)
    {c : Λ → ℝ} (hc : ∀ lam, 0 < c lam)
    (heq : ∀ lam, ∀ z₂ ∈ S₂, g₂ lam z₂ = c lam * g₁ lam (φ z₂))
    {z₂ : 𝒳₂} (hz₂ : z₂ ∈ S₂) (hmode : HasExactMode S₁ g₁ (φ z₂)) :
    HasExactMode S₂ g₂ z₂ := by
  rw [hasExactMode_iff] at hmode ⊢
  rcases hmode with ⟨lam, hpos, hmax⟩
  refine ⟨lam, ?_, ?_⟩
  · rw [heq lam z₂ hz₂]; exact mul_pos (hc lam) hpos
  · intro x₂ hx₂
    rw [heq lam x₂ hx₂, heq lam z₂ hz₂]
    exact mul_le_mul_of_nonneg_left (hmax (φ x₂) (hmaps hx₂)) (hc lam).le

private lemma target_preconnected_and_nonempty {𝒜 : Set ℝ}
    (h𝒜_conn : IsPreconnected 𝒜) (h𝒜_ne : 𝒜.Nonempty) (h₁ : SmoothOpenBijection 𝒜) :
    IsPreconnected h₁.target ∧ h₁.target.Nonempty := by
  have himg : h₁.toFun '' 𝒜 = h₁.target := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩; exact h₁.mapsTo ha
    · intro hz; exact ⟨h₁.invFun z, h₁.invMapsTo hz, h₁.right_inv hz⟩
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact h𝒜_conn.image h₁.toFun h₁.contDiffOn_toFun.continuousOn
  · rcases h𝒜_ne with ⟨a₀, ha₀⟩
    exact ⟨h₁.toFun a₀, h₁.mapsTo ha₀⟩

private lemma transformedDensity1D_comp_apply {𝒜 : Set ℝ}
    (h₁ : SmoothOpenBijection 𝒜) (h₂ : SmoothOpenBijection h₁.target)
    (f : ℝ → ℝ) {z : ℝ} (hz : z ∈ h₂.target) :
    transformedDensity1D (h₁.comp h₂) f z =
      transformedDensity1D h₁ f (h₂.invFun z) * |deriv h₂.invFun z| := by
  simp only [transformedDensity1D_apply, SmoothOpenBijection.comp, Function.comp_apply]
  have hd₂ : DifferentiableAt ℝ h₂.invFun z :=
    (h₂.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h₂.isOpen_target.mem_nhds hz)
  have hd₁ : DifferentiableAt ℝ h₁.invFun (h₂.invFun z) :=
    (h₁.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h₁.isOpen_target.mem_nhds (h₂.invMapsTo hz))
  rw [deriv_comp z hd₁ hd₂, abs_mul, mul_assoc]

private lemma selective_transformedDensity_cancel_fwd {𝒯 : Type u} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) {𝒜 : Set ℝ}
    (h𝒜_conn : IsPreconnected 𝒜) (h𝒜_ne : 𝒜.Nonempty)
    (fA : Θ₁ → Θ₂ → ℝ → ℝ) (fTA : Θ₁ → ℝ → 𝒯 → ℝ) (p : 𝒯 → ℝ → ℝ) (ψ : Θ₁)
    (hφa : ∀ a ∈ 𝒜, 0 < condSelectionProb μT fTA p ψ a)
    (hφa_cd : ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb μT fTA p ψ) 𝒜)
    (h₁ : SmoothOpenBijection 𝒜) :
    ∃ h₂ : SmoothOpenBijection h₁.target,
      ∀ χ, ∀ z ∈ h₂.target,
        transformedDensity1D (h₁.comp h₂) (selectiveMarginalA volume μT fA fTA p ψ χ) z =
          (jointSelectionProb volume μT (fA ψ χ) fTA p ψ)⁻¹ *
            transformedDensity1D h₁ (fA ψ χ) (h₂.invFun z) := by
  rcases target_preconnected_and_nonempty h𝒜_conn h𝒜_ne h₁ with ⟨hZ₁_conn, hZ₁_ne⟩
  set w : ℝ → ℝ := fun z₁ ↦ condSelectionProb μT fTA p ψ (h₁.invFun z₁)
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w h₁.target :=
    hφa_cd.comp h₁.contDiffOn_invFun h₁.invMapsTo
  have hw_pos : ∀ z₁ ∈ h₁.target, 0 < w z₁ := fun z₁ hz₁ ↦ hφa _ (h₁.invMapsTo hz₁)
  let h₂ := antiderivSmoothOpenBijection h₁.isOpen_target hZ₁_conn hZ₁_ne w hw_cd hw_pos
  refine ⟨h₂, fun χ z hz ↦ ?_⟩
  rw [transformedDensity1D_comp_apply h₁ h₂ _ hz,
    antiderivSmoothOpenBijection_deriv_invFun h₁.isOpen_target hZ₁_conn hZ₁_ne w hw_cd hw_pos hz]
  have hwz : 0 < w (h₂.invFun z) := hw_pos _ (h₂.invMapsTo hz)
  rw [abs_of_pos (inv_pos.mpr hwz)]
  simp only [transformedDensity1D_apply, selectiveMarginalA_apply]
  dsimp [w]
  have hne : condSelectionProb μT fTA p ψ (h₁.invFun (h₂.invFun z)) ≠ 0 := hwz.ne'
  field_simp [hne]

private lemma selective_transformedDensity_cancel_bwd {𝒯 : Type u} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) {𝒜 : Set ℝ}
    (h𝒜_conn : IsPreconnected 𝒜) (h𝒜_ne : 𝒜.Nonempty)
    (fA : Θ₁ → Θ₂ → ℝ → ℝ) (fTA : Θ₁ → ℝ → 𝒯 → ℝ) (p : 𝒯 → ℝ → ℝ) (ψ : Θ₁)
    (hφa : ∀ a ∈ 𝒜, 0 < condSelectionProb μT fTA p ψ a)
    (hφa_cd : ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb μT fTA p ψ) 𝒜)
    (hφ : ∀ χ, 0 < jointSelectionProb volume μT (fA ψ χ) fTA p ψ)
    (h₁ : SmoothOpenBijection 𝒜) :
    ∃ h₂ : SmoothOpenBijection h₁.target,
      ∀ χ, ∀ z ∈ h₂.target,
        transformedDensity1D (h₁.comp h₂) (fA ψ χ) z =
          jointSelectionProb volume μT (fA ψ χ) fTA p ψ *
            transformedDensity1D h₁ (selectiveMarginalA volume μT fA fTA p ψ χ)
              (h₂.invFun z) := by
  rcases target_preconnected_and_nonempty h𝒜_conn h𝒜_ne h₁ with ⟨hZ₁_conn, hZ₁_ne⟩
  set w : ℝ → ℝ := fun z₁ ↦ (condSelectionProb μT fTA p ψ (h₁.invFun z₁))⁻¹
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w h₁.target :=
    (hφa_cd.comp h₁.contDiffOn_invFun h₁.invMapsTo).inv
      fun z₁ hz₁ ↦ (hφa _ (h₁.invMapsTo hz₁)).ne'
  have hw_pos : ∀ z₁ ∈ h₁.target, 0 < w z₁ :=
    fun z₁ hz₁ ↦ inv_pos.mpr (hφa _ (h₁.invMapsTo hz₁))
  let h₂ := antiderivSmoothOpenBijection h₁.isOpen_target hZ₁_conn hZ₁_ne w hw_cd hw_pos
  refine ⟨h₂, fun χ z hz ↦ ?_⟩
  rw [transformedDensity1D_comp_apply h₁ h₂ _ hz,
    antiderivSmoothOpenBijection_deriv_invFun h₁.isOpen_target hZ₁_conn hZ₁_ne w hw_cd hw_pos hz]
  have hφpos : 0 < condSelectionProb μT fTA p ψ (h₁.invFun (h₂.invFun z)) :=
    hφa _ (h₁.invMapsTo (h₂.invMapsTo hz))
  dsimp [w]
  rw [inv_inv, abs_of_pos hφpos]
  simp only [transformedDensity1D_apply, selectiveMarginalA_apply]
  have hne : jointSelectionProb volume μT (fA ψ χ) fTA p ψ ≠ 0 := (hφ χ).ne'
  field_simp [hne]

/-- **Proposition 2 (sharp repaired form, 1D)** (`sn-article.tex:325-336`):
on any nonempty open interval $\mathcal{A} \subseteq \mathbb{R}$, if the selection mechanism
satisfies $\varphi(\psi; a) > 0$ and $a \mapsto \varphi(\psi; a)$ is smooth
(`ContDiffOn ℝ (⊤ : ℕ∞)`) on $\mathcal{A}$ (with $\varphi(\psi, \chi) > 0$), then $A$ is
$\tilde{M}$-ancillary in the non-selective model if and only if $A$ is $\tilde{M}$-ancillary in
the selective model. -/
theorem isTildeMAncillary1D_selective_iff {𝒯 : Type u} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (𝒜 : Set ℝ)
    (h𝒜_conn : IsPreconnected 𝒜) (h𝒜_ne : 𝒜.Nonempty)
    (fA : Θ₁ → Θ₂ → ℝ → ℝ) (fTA : Θ₁ → ℝ → 𝒯 → ℝ) (p : 𝒯 → ℝ → ℝ)
    (hφa : ∀ ψ, ∀ a ∈ 𝒜, 0 < condSelectionProb μT fTA p ψ a)
    (hφa_cd : ∀ ψ, ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb μT fTA p ψ) 𝒜)
    (hφ : ∀ ψ χ, 0 < jointSelectionProb volume μT (fA ψ χ) fTA p ψ) :
    IsTildeMAncillary1D 𝒜 fA ↔
      IsTildeMAncillary1D 𝒜 (selectiveMarginalA volume μT fA fTA p) := by
  simp only [isTildeMAncillary1D_iff]
  constructor
  · intro hM ψ
    rcases hM ψ with ⟨h₁, hfit₁⟩
    rcases selective_transformedDensity_cancel_fwd μT h𝒜_conn h𝒜_ne fA fTA p ψ
      (hφa ψ) (hφa_cd ψ) h₁ with ⟨h₂, hcancel⟩
    refine ⟨h₁.comp h₂, fun z₂ hz₂ ↦ ?_⟩
    have hbij : Set.BijOn h₂.invFun h₂.target h₁.target :=
      ⟨h₂.invMapsTo, h₂.right_inv.injOn, fun z₁ hz₁ ↦ ⟨h₂.toFun z₁, h₂.mapsTo hz₁, h₂.left_inv hz₁⟩⟩
    exact hasPerfectFit_of_pos_scale_comp hbij
      (fun χ ↦ inv_pos.mpr (hφ ψ χ)) hcancel hz₂ (hfit₁ (h₂.invFun z₂) (h₂.invMapsTo hz₂))
  · intro hMS ψ
    rcases hMS ψ with ⟨h₁, hfit₁⟩
    rcases selective_transformedDensity_cancel_bwd μT h𝒜_conn h𝒜_ne fA fTA p ψ
      (hφa ψ) (hφa_cd ψ) (hφ ψ) h₁ with ⟨h₂, hcancel⟩
    refine ⟨h₁.comp h₂, fun z₂ hz₂ ↦ ?_⟩
    have hbij : Set.BijOn h₂.invFun h₂.target h₁.target :=
      ⟨h₂.invMapsTo, h₂.right_inv.injOn, fun z₁ hz₁ ↦ ⟨h₂.toFun z₁, h₂.mapsTo hz₁, h₂.left_inv hz₁⟩⟩
    exact hasPerfectFit_of_pos_scale_comp hbij
      (fun χ ↦ hφ ψ χ) hcancel hz₂ (hfit₁ (h₂.invFun z₂) (h₂.invMapsTo hz₂))

/-- **Proposition 2 (exact-mode variant, 1D)** (`sn-article.tex:325-336`): under the same
smoothness and positivity assumptions on $\varphi(\psi; \cdot)$, exact-mode $\tilde{M}$-ancillarity
is preserved in both directions. -/
theorem isExactTildeMAncillary1D_selective_iff {𝒯 : Type u} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (𝒜 : Set ℝ)
    (h𝒜_conn : IsPreconnected 𝒜) (h𝒜_ne : 𝒜.Nonempty)
    (fA : Θ₁ → Θ₂ → ℝ → ℝ) (fTA : Θ₁ → ℝ → 𝒯 → ℝ) (p : 𝒯 → ℝ → ℝ)
    (hφa : ∀ ψ, ∀ a ∈ 𝒜, 0 < condSelectionProb μT fTA p ψ a)
    (hφa_cd : ∀ ψ, ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb μT fTA p ψ) 𝒜)
    (hφ : ∀ ψ χ, 0 < jointSelectionProb volume μT (fA ψ χ) fTA p ψ) :
    IsExactTildeMAncillary1D 𝒜 fA ↔
      IsExactTildeMAncillary1D 𝒜 (selectiveMarginalA volume μT fA fTA p) := by
  simp only [isExactTildeMAncillary1D_iff]
  constructor
  · intro hM ψ
    rcases hM ψ with ⟨h₁, hmode₁⟩
    rcases selective_transformedDensity_cancel_fwd μT h𝒜_conn h𝒜_ne fA fTA p ψ
      (hφa ψ) (hφa_cd ψ) h₁ with ⟨h₂, hcancel⟩
    refine ⟨h₁.comp h₂, fun z₂ hz₂ ↦ ?_⟩
    exact hasExactMode_of_pos_scale_comp h₂.invMapsTo
      (fun χ ↦ inv_pos.mpr (hφ ψ χ)) hcancel hz₂ (hmode₁ (h₂.invFun z₂) (h₂.invMapsTo hz₂))
  · intro hMS ψ
    rcases hMS ψ with ⟨h₁, hmode₁⟩
    rcases selective_transformedDensity_cancel_bwd μT h𝒜_conn h𝒜_ne fA fTA p ψ
      (hφa ψ) (hφa_cd ψ) (hφ ψ) h₁ with ⟨h₂, hcancel⟩
    refine ⟨h₁.comp h₂, fun z₂ hz₂ ↦ ?_⟩
    exact hasExactMode_of_pos_scale_comp h₂.invMapsTo
      (fun χ ↦ hφ ψ χ) hcancel hz₂ (hmode₁ (h₂.invFun z₂) (h₂.invMapsTo hz₂))

/-! ### Multivariate $\tilde{M}$-Ancillarity and Jacobian-Matching Transfer -/

/-- A $C^\infty$ smooth bijection (diffeomorphism) $h : \mathcal{A} \to h(\mathcal{A})$ between
open subsets of $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), formalizing Definition 1
(`\label{DEF: tilde_M}`, `sn-article.tex:320-322`) in arbitrary finite Euclidean dimension $d$. -/
structure SmoothOpenBijectionRn {d : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Forward smooth map $h : \mathcal{A} \to h(\mathcal{A})$. -/
  toFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Inverse smooth map $h^{-1} : h(\mathcal{A}) \to \mathcal{A}$. -/
  invFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Open image $h(\mathcal{A}) \subseteq \mathbb{R}^d$. -/
  target : Set (EuclideanSpace ℝ (Fin d))
  /-- Openness of $h(\mathcal{A})$. -/
  isOpen_target : IsOpen target
  /-- Forward mapping property. -/
  mapsTo : Set.MapsTo toFun 𝒜 target
  /-- Inverse mapping property. -/
  invMapsTo : Set.MapsTo invFun target 𝒜
  /-- Left inverse on $\mathcal{A}$. -/
  left_inv : Set.LeftInvOn invFun toFun 𝒜
  /-- Right inverse on $\mathrm{target}$. -/
  right_inv : Set.RightInvOn invFun toFun target
  /-- Smoothness ($C^\infty$) of $h$ on $\mathcal{A}$. -/
  contDiffOn_toFun : ContDiffOn ℝ (⊤ : ℕ∞) toFun 𝒜
  /-- Smoothness ($C^\infty$) of $h^{-1}$ on $\mathrm{target}$. -/
  contDiffOn_invFun : ContDiffOn ℝ (⊤ : ℕ∞) invFun target
  /-- Nonvanishing Jacobian determinant of $h^{-1}$ on $\mathrm{target}$. -/
  det_fderiv_invFun_ne_zero : ∀ z ∈ target, LinearMap.det (fderiv ℝ invFun z).toLinearMap ≠ 0

/-- The identity smooth bijection on an open subset of $\mathbb{R}^d$. -/
def SmoothOpenBijectionRn.refl {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒜 : IsOpen 𝒜) : SmoothOpenBijectionRn 𝒜 where
  toFun := id
  invFun := id
  target := 𝒜
  isOpen_target := h𝒜
  mapsTo := fun _ ha ↦ ha
  invMapsTo := fun _ ha ↦ ha
  left_inv := fun _ _ ↦ rfl
  right_inv := fun _ _ ↦ rfl
  contDiffOn_toFun := contDiffOn_id
  contDiffOn_invFun := contDiffOn_id
  det_fderiv_invFun_ne_zero := fun _ _ ↦ by
    rw [fderiv_id]
    simp

@[simp]
lemma SmoothOpenBijectionRn.refl_toFun {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒜 : IsOpen 𝒜) :
    (SmoothOpenBijectionRn.refl h𝒜).toFun = id := by rfl

@[simp]
lemma SmoothOpenBijectionRn.refl_invFun {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒜 : IsOpen 𝒜) :
    (SmoothOpenBijectionRn.refl h𝒜).invFun = id := by rfl

@[simp]
lemma SmoothOpenBijectionRn.refl_target {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒜 : IsOpen 𝒜) :
    (SmoothOpenBijectionRn.refl h𝒜).target = 𝒜 := by rfl

private lemma det_fderiv_comp_invFun {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : SmoothOpenBijectionRn 𝒜) (h₂ : SmoothOpenBijectionRn h₁.target)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ h₂.target) :
    LinearMap.det (fderiv ℝ (h₁.invFun ∘ h₂.invFun) z).toLinearMap =
      LinearMap.det (fderiv ℝ h₁.invFun (h₂.invFun z)).toLinearMap *
        LinearMap.det (fderiv ℝ h₂.invFun z).toLinearMap := by
  have hd₂ : DifferentiableAt ℝ h₂.invFun z :=
    (h₂.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h₂.isOpen_target.mem_nhds hz)
  have hd₁ : DifferentiableAt ℝ h₁.invFun (h₂.invFun z) :=
    (h₁.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h₁.isOpen_target.mem_nhds (h₂.invMapsTo hz))
  rw [fderiv_comp z hd₁ hd₂]
  change LinearMap.det
    ((fderiv ℝ h₁.invFun (h₂.invFun z)).toLinearMap.comp (fderiv ℝ h₂.invFun z).toLinearMap) = _
  exact LinearMap.det_comp _ _

/-- Composition of smooth bijections on open subsets of $\mathbb{R}^d$. -/
def SmoothOpenBijectionRn.comp {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : SmoothOpenBijectionRn 𝒜) (h₂ : SmoothOpenBijectionRn h₁.target) :
    SmoothOpenBijectionRn 𝒜 where
  toFun := h₂.toFun ∘ h₁.toFun
  invFun := h₁.invFun ∘ h₂.invFun
  target := h₂.target
  isOpen_target := h₂.isOpen_target
  mapsTo := h₂.mapsTo.comp h₁.mapsTo
  invMapsTo := h₁.invMapsTo.comp h₂.invMapsTo
  left_inv := fun a ha ↦ by
    change h₁.invFun (h₂.invFun (h₂.toFun (h₁.toFun a))) = a
    rw [h₂.left_inv (h₁.mapsTo ha), h₁.left_inv ha]
  right_inv := fun z hz ↦ by
    change h₂.toFun (h₁.toFun (h₁.invFun (h₂.invFun z))) = z
    rw [h₁.right_inv (h₂.invMapsTo hz), h₂.right_inv hz]
  contDiffOn_toFun := h₂.contDiffOn_toFun.comp h₁.contDiffOn_toFun h₁.mapsTo
  contDiffOn_invFun := h₁.contDiffOn_invFun.comp h₂.contDiffOn_invFun h₂.invMapsTo
  det_fderiv_invFun_ne_zero := fun z hz ↦ by
    rw [det_fderiv_comp_invFun h₁ h₂ hz]
    exact mul_ne_zero (h₁.det_fderiv_invFun_ne_zero _ (h₂.invMapsTo hz))
      (h₂.det_fderiv_invFun_ne_zero z hz)

/-- Multivariate change-of-variables density
$f_{h(A)}(z) = f_A(h^{-1}(z)) \, |\det J h^{-1}(z)|$ (`sn-article.tex:321`, `334`). -/
noncomputable def transformedDensityRn {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h : SmoothOpenBijectionRn 𝒜) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (h.invFun z) * |LinearMap.det (fderiv ℝ h.invFun z).toLinearMap|

lemma transformedDensityRn_def {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h : SmoothOpenBijectionRn 𝒜) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    transformedDensityRn h f =
      fun z ↦ f (h.invFun z) * |LinearMap.det (fderiv ℝ h.invFun z).toLinearMap| := by rfl

@[simp]
lemma transformedDensityRn_apply {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h : SmoothOpenBijectionRn 𝒜) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    transformedDensityRn h f z =
      f (h.invFun z) * |LinearMap.det (fderiv ℝ h.invFun z).toLinearMap| := by rfl

/-- **Definition 1** (`\label{DEF: tilde_M}`, `sn-article.tex:320-322`) in arbitrary Euclidean
dimension $d$. -/
def IsTildeMAncillaryRn {d : ℕ} {Θ₁ Θ₂ : Type*} (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (fA : Θ₁ → Θ₂ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ ψ : Θ₁, ∃ h : SmoothOpenBijectionRn 𝒜,
    ∀ z ∈ h.target, HasPerfectFit h.target (fun χ ↦ transformedDensityRn h (fA ψ χ)) z

lemma isTildeMAncillaryRn_def {d : ℕ} {Θ₁ Θ₂ : Type*} (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (fA : Θ₁ → Θ₂ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTildeMAncillaryRn 𝒜 fA =
      (∀ ψ : Θ₁, ∃ h : SmoothOpenBijectionRn 𝒜,
        ∀ z ∈ h.target, HasPerfectFit h.target (fun χ ↦ transformedDensityRn h (fA ψ χ)) z) := by
  rfl

@[simp]
lemma isTildeMAncillaryRn_iff {d : ℕ} {Θ₁ Θ₂ : Type*} (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (fA : Θ₁ → Θ₂ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTildeMAncillaryRn 𝒜 fA ↔
      ∀ ψ : Θ₁, ∃ h : SmoothOpenBijectionRn 𝒜,
        ∀ z ∈ h.target, HasPerfectFit h.target (fun χ ↦ transformedDensityRn h (fA ψ χ)) z := by
  rfl

/-! ### Multivariate Coordinate-0 Diffeomorphism and Proposition 2 on $\mathbb{R}^d$ -/

private noncomputable def coordZeroAntiderivFun {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Function.update a.ofLp 0
    (a 0 * ∫ s in (0 : ℝ)..(1 : ℝ),
      w (WithLp.toLp 2 (Function.update a.ofLp 0 (s * a 0)))))

private lemma coordZeroAntiderivFun_coord0 {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (a : EuclideanSpace ℝ (Fin (k + 1))) :
    (coordZeroAntiderivFun w a) 0 =
      ∫ u in (0 : ℝ)..a 0, w (WithLp.toLp 2 (Function.update a.ofLp 0 u)) := by
  simp only [coordZeroAntiderivFun, Function.update_self]
  by_cases h0 : a 0 = 0
  · simp [h0]
  · have hcomp := intervalIntegral.integral_comp_mul_right
      (fun u ↦ w (WithLp.toLp 2 (Function.update a.ofLp 0 u))) h0 (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    have hmul := congrArg (a 0 * ·) hcomp
    dsimp only at hmul
    rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul] at hmul
    exact hmul

private lemma coordZeroAntiderivFun_coord_ne {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (a : EuclideanSpace ℝ (Fin (k + 1)))
    {i : Fin (k + 1)} (hi : i ≠ 0) :
    (coordZeroAntiderivFun w a) i = a i := by
  simp [coordZeroAntiderivFun, Function.update_of_ne hi]

private lemma contDiff_coordZeroAntiderivFun {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (coordZeroAntiderivFun w) := by
  let e := EuclideanSpace.equiv (Fin (k + 1)) ℝ
  have hcoord : ∀ i : Fin (k + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦ a i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).contDiff
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦
        WithLp.toLp 2 (Function.update p.1.ofLp 0 (p.2 * p.1 0))) := by
    have hpi : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦
          Function.update p.1.ofLp 0 (p.2 * p.1 0)) := by
      rw [contDiff_pi]
      intro i
      by_cases hi : i = 0
      · subst hi
        have heq : (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦
            Function.update p.1.ofLp 0 (p.2 * p.1 0) 0) = fun p ↦ p.2 * p.1 0 := by
          ext p; simp
        rw [heq]
        exact contDiff_snd.mul ((hcoord 0).comp contDiff_fst)
      · have heq : (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦
            Function.update p.1.ofLp 0 (p.2 * p.1 0) i) = fun p ↦ p.1 i := by
          ext p; simp [Function.update_of_ne hi]
        rw [heq]
        exact (hcoord i).comp contDiff_fst
    exact e.symm.contDiff.comp hpi
  have hint : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
        ∫ s in (0 : ℝ)..(1 : ℝ), w (WithLp.toLp 2 (Function.update a.ofLp 0 (s * a 0)))) :=
    (hw_cd.comp harg).parametric_intervalIntegral
  have h0 : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
        a 0 * ∫ s in (0 : ℝ)..(1 : ℝ),
          w (WithLp.toLp 2 (Function.update a.ofLp 0 (s * a 0)))) :=
    (hcoord 0).mul hint
  have hpiF : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
        Function.update a.ofLp 0
          (a 0 * ∫ s in (0 : ℝ)..(1 : ℝ),
            w (WithLp.toLp 2 (Function.update a.ofLp 0 (s * a 0))))) := by
    rw [contDiff_pi]
    intro i
    by_cases hi : i = 0
    · subst hi
      simpa [Function.update_self] using h0
    · have heq : (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
          Function.update a.ofLp 0
            (a 0 * ∫ s in (0 : ℝ)..(1 : ℝ),
              w (WithLp.toLp 2 (Function.update a.ofLp 0 (s * a 0)))) i) = fun a ↦ a i := by
        ext a; simp [Function.update_of_ne hi]
      rw [heq]
      exact hcoord i
  exact e.symm.contDiff.comp hpiF

private lemma injective_coordZeroAntiderivFun {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) (hw_pos : ∀ a, 0 < w a) :
    Function.Injective (coordZeroAntiderivFun w) := by
  intro a b hab
  have hne : ∀ i : Fin (k + 1), i ≠ 0 → a i = b i := by
    intro i hi
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v i) hab
    simpa [coordZeroAntiderivFun_coord_ne w _ hi] using h
  have hupd : ∀ u : ℝ, Function.update a.ofLp 0 u = Function.update b.ofLp 0 u := by
    intro u
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Function.update_of_ne hi, hne i hi]
  let g : ℝ → ℝ := fun u ↦ w (WithLp.toLp 2 (Function.update a.ofLp 0 u))
  have hg_cont : Continuous g := by
    refine hw_cd.continuous.comp ?_
    refine (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self]
      exact continuous_id
    · simp [Function.update_of_ne hi, continuous_const]
  have hG_deriv : ∀ x : ℝ, HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
  have hG_smono : StrictMono (fun t ↦ ∫ u in (0 : ℝ)..t, g u) := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    rw [(hG_deriv x).deriv]
    exact hw_pos _
  have h0_eq : (coordZeroAntiderivFun w a) 0 = (coordZeroAntiderivFun w b) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v 0) hab
  rw [coordZeroAntiderivFun_coord0, coordZeroAntiderivFun_coord0] at h0_eq
  have h0_same : (∫ u in (0 : ℝ)..a 0, g u) = ∫ u in (0 : ℝ)..b 0, g u := by
    simpa [g, hupd] using h0_eq
  have ha0 : a 0 = b 0 := hG_smono.injective h0_same
  ext i
  by_cases hi : i = 0
  · subst hi; exact ha0
  · exact hne i hi

private lemma det_fderiv_coordZeroAntiderivFun {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) (a : EuclideanSpace ℝ (Fin (k + 1))) :
    LinearMap.det (fderiv ℝ (coordZeroAntiderivFun w) a).toLinearMap = w a := by
  let F := coordZeroAntiderivFun w
  let b := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  have hF_diff : DifferentiableAt ℝ F a := (contDiff_coordZeroAntiderivFun w hw_cd).differentiable
    (by simp) a
  have hdir : ∀ (i j : Fin (k + 1)),
      HasDerivAt (fun t : ℝ ↦ (F (a + t • b j)) i) (((fderiv ℝ F a) (b j)) i) 0 := by
    intro i j
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • b j) (b j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add a
    have hF_at : HasFDerivAt F (fderiv ℝ F a) ((fun t : ℝ ↦ a + t • b j) 0) := by
      simpa using hF_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (a + t • b j)) ((fderiv ℝ F a) (b j)) 0 := by
      simpa [Function.comp_def] using hF_at.comp_hasDerivAt (0 : ℝ) hline
    let pi : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact pi.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hmat_entry : ∀ i j : Fin (k + 1),
      (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ F a).toLinearMap) i j =
        ((fderiv ℝ F a) (b j)) i := by
    intro i j
    simp [LinearMap.toMatrix_apply, b]
  have hoff : ∀ (i j : Fin (k + 1)), i ≠ 0 →
      ((fderiv ℝ F a) (b j)) i = if i = j then 1 else 0 := by
    intro i j hi
    have hfun : (fun t : ℝ ↦ (F (a + t • b j)) i) = fun t ↦ a i + t * (if i = j then 1 else 0) := by
      ext t
      rw [coordZeroAntiderivFun_coord_ne w _ hi]
      simp [b, EuclideanSpace.basisFun_apply]
    have hd : HasDerivAt (fun t : ℝ ↦ (F (a + t • b j)) i) (if i = j then 1 else 0) 0 := by
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (a i)
    exact (hdir i j).unique hd
  have h00 : ((fderiv ℝ F a) (b 0)) 0 = w a := by
    let g : ℝ → ℝ := fun u ↦ w (WithLp.toLp 2 (Function.update a.ofLp 0 u))
    have hg_cont : Continuous g := by
      refine hw_cd.continuous.comp ?_
      refine (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp ?_
      rw [continuous_pi_iff]
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [Function.update_self]
        exact continuous_id
      · simp [Function.update_of_ne hi, continuous_const]
    have hfun : (fun t : ℝ ↦ (F (a + t • b 0)) 0) = fun t ↦ ∫ u in (0 : ℝ)..(a 0 + t), g u := by
      ext t
      rw [coordZeroAntiderivFun_coord0]
      have hcoord0 : (a + t • b 0) 0 = a 0 + t := by
        simp [b, EuclideanSpace.basisFun_apply]
      have hupd : ∀ u : ℝ, Function.update (a + t • b 0).ofLp 0 u = Function.update a.ofLp 0 u := by
        intro u
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          simp [b, EuclideanSpace.basisFun_apply, hi]
      simp_rw [hcoord0, hupd]
      rfl
    have hG_deriv : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (g (a 0)) (a 0) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (a 0))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (a 0))) hg_cont.continuousAt
    have hd : HasDerivAt (fun t : ℝ ↦ (F (a + t • b 0)) 0) (w a) 0 := by
      rw [hfun]
      have hga : g (a 0) = w a := by
        dsimp [g]
        congr 1
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      have hshift : HasDerivAt (fun t : ℝ ↦ a 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (a 0)
      have hG_at : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (g (a 0)) (a 0 + (0 : ℝ)) := by
        simpa using hG_deriv
      have hcomp := hG_at.comp 0 hshift
      simpa [Function.comp_def, hga] using hcomp
    exact (hdir 0 0).unique hd
  rw [← LinearMap.det_toMatrix b.toBasis (fderiv ℝ F a).toLinearMap]
  set M := LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ F a).toLinearMap
  have htri : M.BlockTriangular id := by
    intro i j hij
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le j) hij
    have hij_ne : i ≠ j := ne_of_gt hij
    simp [M, hmat_entry i j, hoff i j hi0, hij_ne]
  rw [htri.det_eq_prod_diag Function.injective_id]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M i i) (Finset.mem_univ 0)]
  have hM00 : M 0 0 = w a := by rw [hmat_entry 0 0, h00]
  have hMrest : ∏ i ∈ Finset.univ.erase (0 : Fin (k + 1)), M i i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [M, hmat_entry i i, hoff i i hi0]
  rw [hM00, hMrest, mul_one]

/-- Explicit coordinate-0 antiderivative diffeomorphism on $\mathbb{R}^{k+1}$
(`EuclideanSpace ℝ (Fin (k + 1))`) with prescribed smooth positive Jacobian determinant
$\det J F(a) = w(a) > 0$ (hence $|\det J F^{-1}(z)| = w(F^{-1}(z))^{-1}$). -/
noncomputable def coordZeroSmoothOpenBijection {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) (hw_pos : ∀ a, 0 < w a) :
    SmoothOpenBijectionRn (Set.univ : Set (EuclideanSpace ℝ (Fin (k + 1)))) := by
  classical
  let F := coordZeroAntiderivFun w
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_coordZeroAntiderivFun w hw_cd
  have hF_inj : Function.Injective F := injective_coordZeroAntiderivFun w hw_cd hw_pos
  have hF_det : ∀ a, LinearMap.det (fderiv ℝ F a).toLinearMap = w a :=
    det_fderiv_coordZeroAntiderivFun w hw_cd
  let G := Function.invFun F
  have hG_left : ∀ a, G (F a) = a := Function.leftInverse_invFun hF_inj
  have hG_right : ∀ z ∈ Set.range F, F (G z) = z := fun z hz ↦ Function.invFun_eq hz
  have hlocal : ∀ a : EuclideanSpace ℝ (Fin (k + 1)),
      Set.range F ∈ 𝓝 (F a) ∧ ContDiffAt ℝ (⊤ : ℕ∞) G (F a) := by
    intro a
    have hdet_ne : (fderiv ℝ F a).det ≠ 0 := by
      change LinearMap.det (fderiv ℝ F a).toLinearMap ≠ 0
      rw [hF_det a]
      exact (hw_pos a).ne'
    let e := (fderiv ℝ F a).toContinuousLinearEquivOfDetNeZero hdet_ne
    have he : HasFDerivAt F (e : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] _) a := by
      have heq : (e : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] _) = fderiv ℝ F a :=
        ContinuousLinearMap.ext fun v ↦
          ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ hdet_ne v
      rw [heq]
      exact (hF_cd.differentiable (by simp) a).hasFDerivAt
    let φ := (hF_cd.contDiffAt (x := a)).toOpenPartialHomeomorph F he (by simp)
    have hsub : φ.target ⊆ Set.range F := by
      intro z hz
      refine ⟨φ.symm z, ?_⟩
      have hcoe : (φ : EuclideanSpace ℝ (Fin (k + 1)) → _) = F :=
        ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
      have := φ.right_inv hz
      simpa [hcoe] using this
    have hmem : F a ∈ φ.target := ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
    have hnhds : φ.target ∈ 𝓝 (F a) := φ.open_target.mem_nhds hmem
    have hG_eq : G =ᶠ[𝓝 (F a)] (hF_cd.contDiffAt (x := a)).localInverse he (by simp) := by
      refine Filter.eventually_of_mem hnhds fun z hz ↦ ?_
      have hcoe : (φ : EuclideanSpace ℝ (Fin (k + 1)) → _) = F :=
        ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
      have hFz : F (φ.symm z) = z := by
        have := φ.right_inv hz
        simpa [hcoe] using this
      calc
        G z = G (F (φ.symm z)) := by rw [hFz]
        _ = φ.symm z := hG_left _
        _ = (hF_cd.contDiffAt (x := a)).localInverse he (by simp) z := rfl
    have hcd_loc : ContDiffAt ℝ (⊤ : ℕ∞)
        ((hF_cd.contDiffAt (x := a)).localInverse he (by simp)) (F a) :=
      ContDiffAt.to_localInverse _ _ _
    exact ⟨Filter.mem_of_superset hnhds hsub, hcd_loc.congr_of_eventuallyEq hG_eq⟩
  have hrange_open : IsOpen (Set.range F) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨a, rfl⟩
    exact (hlocal a).1
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.range F) := by
    rintro z ⟨a, rfl⟩
    exact (hlocal a).2.contDiffWithinAt
  have hG_det : ∀ z ∈ Set.range F,
      LinearMap.det (fderiv ℝ G z).toLinearMap = (w (G z))⁻¹ := by
    intro z hz
    have hFz : HasFDerivAt F (fderiv ℝ F (G z)) (G z) :=
      (hF_cd.differentiable (by simp) (G z)).hasFDerivAt
    have hGz : HasFDerivAt G (fderiv ℝ G z) z :=
      ((hG_cd.differentiableOn (by simp)).differentiableAt (hrange_open.mem_nhds hz)).hasFDerivAt
    have hcomp : HasFDerivAt (F ∘ G) ((fderiv ℝ F (G z)).comp (fderiv ℝ G z)) z :=
      hFz.comp z hGz
    have hid : HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ _) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hrange_open.mem_nhds hz) fun y hy ↦ hG_right y hy)
    have heq : (fderiv ℝ F (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ _ :=
      hcomp.unique hid
    have hdet := congrArg (fun L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] _ ↦
      LinearMap.det L.toLinearMap) heq
    have hdet' : LinearMap.det (fderiv ℝ F (G z)).toLinearMap *
        LinearMap.det (fderiv ℝ G z).toLinearMap = 1 := by
      simpa [ContinuousLinearMap.coe_comp, LinearMap.det_comp] using hdet
    rw [hF_det (G z)] at hdet'
    exact eq_inv_of_mul_eq_one_right hdet'
  exact
    { toFun := F
      invFun := G
      target := Set.range F
      isOpen_target := hrange_open
      mapsTo := fun a _ ↦ ⟨a, rfl⟩
      invMapsTo := fun _ _ ↦ Set.mem_univ _
      left_inv := fun a _ ↦ hG_left a
      right_inv := fun z hz ↦ hG_right z hz
      contDiffOn_toFun := hF_cd.contDiffOn
      contDiffOn_invFun := hG_cd
      det_fderiv_invFun_ne_zero := fun z hz ↦ by
        rw [hG_det z hz]
        exact inv_ne_zero (hw_pos (G z)).ne' }

/-- Exact inverse Jacobian determinant identity for `coordZeroSmoothOpenBijection`:
$\det J h^{-1}(z) = w(h^{-1}(z))^{-1}$ for every $z \in h(\mathbb{R}^{k+1})$. -/
theorem coordZeroSmoothOpenBijection_det_fderiv_invFun {k : ℕ}
    (w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) (hw_pos : ∀ a, 0 < w a)
    {z : EuclideanSpace ℝ (Fin (k + 1))}
    (hz : z ∈ (coordZeroSmoothOpenBijection w hw_cd hw_pos).target) :
    LinearMap.det (fderiv ℝ (coordZeroSmoothOpenBijection w hw_cd hw_pos).invFun z).toLinearMap =
      (w ((coordZeroSmoothOpenBijection w hw_cd hw_pos).invFun z))⁻¹ := by
  set h := coordZeroSmoothOpenBijection w hw_cd hw_pos
  have hF_det : LinearMap.det (fderiv ℝ h.toFun (h.invFun z)).toLinearMap = w (h.invFun z) :=
    det_fderiv_coordZeroAntiderivFun w hw_cd (h.invFun z)
  have hFz : HasFDerivAt h.toFun (fderiv ℝ h.toFun (h.invFun z)) (h.invFun z) :=
    ((h.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ _))).hasFDerivAt
  have hGz : HasFDerivAt h.invFun (fderiv ℝ h.invFun z) z :=
    ((h.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h.isOpen_target.mem_nhds hz)).hasFDerivAt
  have hcomp : HasFDerivAt (h.toFun ∘ h.invFun)
      ((fderiv ℝ h.toFun (h.invFun z)).comp (fderiv ℝ h.invFun z)) z :=
    hFz.comp z hGz
  have hid : HasFDerivAt (h.toFun ∘ h.invFun) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.isOpen_target.mem_nhds hz) fun y hy ↦ h.right_inv hy)
  have heq : (fderiv ℝ h.toFun (h.invFun z)).comp (fderiv ℝ h.invFun z) =
      ContinuousLinearMap.id ℝ _ := hcomp.unique hid
  have hdet := congrArg (fun L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] _ ↦
    LinearMap.det L.toLinearMap) heq
  have hdet' : LinearMap.det (fderiv ℝ h.toFun (h.invFun z)).toLinearMap *
      LinearMap.det (fderiv ℝ h.invFun z).toLinearMap = 1 := by
    simpa [ContinuousLinearMap.coe_comp, LinearMap.det_comp] using hdet
  rw [hF_det] at hdet'
  exact eq_inv_of_mul_eq_one_right hdet'

private lemma det_fderiv_toFun_mul_invFun {d : ℕ}
    (h : SmoothOpenBijectionRn (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
    (a : EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (fderiv ℝ h.invFun (h.toFun a)).toLinearMap *
      LinearMap.det (fderiv ℝ h.toFun a).toLinearMap = 1 := by
  have hF : HasFDerivAt h.toFun (fderiv ℝ h.toFun a) a :=
    ((h.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ a))).hasFDerivAt
  have hG : HasFDerivAt h.invFun (fderiv ℝ h.invFun (h.toFun a)) (h.toFun a) :=
    ((h.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (h.isOpen_target.mem_nhds (h.mapsTo (Set.mem_univ a)))).hasFDerivAt
  have hcomp : HasFDerivAt (h.invFun ∘ h.toFun)
      ((fderiv ℝ h.invFun (h.toFun a)).comp (fderiv ℝ h.toFun a)) a := hG.comp a hF
  have hid : HasFDerivAt (h.invFun ∘ h.toFun) (ContinuousLinearMap.id ℝ _) a :=
    (hasFDerivAt_id a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ h.left_inv (Set.mem_univ x))
  have heq : (fderiv ℝ h.invFun (h.toFun a)).comp (fderiv ℝ h.toFun a) =
      ContinuousLinearMap.id ℝ _ := hcomp.unique hid
  have hdet := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] _ ↦
    LinearMap.det L.toLinearMap) heq
  simpa [ContinuousLinearMap.coe_comp, LinearMap.det_comp] using hdet

private lemma contDiff_abs_det_fderiv_toFun {d : ℕ}
    (h : SmoothOpenBijectionRn (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun a : EuclideanSpace ℝ (Fin d) ↦ |LinearMap.det (fderiv ℝ h.toFun a).toLinearMap|) := by
  have hto : ContDiff ℝ (⊤ : ℕ∞) h.toFun := contDiffOn_univ.mp h.contDiffOn_toFun
  have hfderiv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h.toFun) :=
    hto.fderiv_right (by simp)
  have hdet_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : EuclideanSpace ℝ (Fin d) ↦ LinearMap.det (fderiv ℝ h.toFun a).toLinearMap) :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
      (r := (⊤ : ℕ∞))).comp hfderiv
  rw [contDiff_iff_contDiffAt]
  intro a
  have hne : LinearMap.det (fderiv ℝ h.toFun a).toLinearMap ≠ 0 := by
    intro h0
    have h1 := det_fderiv_toFun_mul_invFun h a
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ x in 𝓝 a, LinearMap.det (fderiv ℝ h.toFun x).toLinearMap < 0 :=
      hdet_cd.continuous.continuousAt.eventually (Iio_mem_nhds hneg)
    refine hdet_cd.contDiffAt.neg.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact abs_of_neg hx
  · have hev : ∀ᶠ x in 𝓝 a, 0 < LinearMap.det (fderiv ℝ h.toFun x).toLinearMap :=
      hdet_cd.continuous.continuousAt.eventually (Ioi_mem_nhds hpos)
    refine hdet_cd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact abs_of_pos hx

private lemma isTildeMAncillaryRn_transfer_pos {k : ℕ} {Θ₂ : Type*}
    (f₁ f₂ : Θ₂ → EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (c : Θ₂ → ℝ)
    (hρ_pos : ∀ a, 0 < ρ a) (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc_pos : ∀ χ, 0 < c χ)
    (hrel : ∀ χ a, f₂ χ a = c χ * f₁ χ a * ρ a)
    (h₁ : SmoothOpenBijectionRn (Set.univ : Set (EuclideanSpace ℝ (Fin (k + 1)))))
    (hfit₁ : ∀ z₁ ∈ h₁.target,
      HasPerfectFit h₁.target (fun χ ↦ transformedDensityRn h₁ (f₁ χ)) z₁) :
    ∃ h : SmoothOpenBijectionRn (Set.univ : Set (EuclideanSpace ℝ (Fin (k + 1)))),
      ∀ z ∈ h.target,
        HasPerfectFit h.target (fun χ ↦ transformedDensityRn h (f₂ χ)) z := by
  let w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
    fun a ↦ ρ a * |LinearMap.det (fderiv ℝ h₁.toFun a).toLinearMap|
  have hJ_pos : ∀ a, 0 < |LinearMap.det (fderiv ℝ h₁.toFun a).toLinearMap| := by
    intro a
    refine abs_pos.mpr fun h0 ↦ ?_
    have h1 := det_fderiv_toFun_mul_invFun h₁ a
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := hρ_cd.mul (contDiff_abs_det_fderiv_toFun h₁)
  have hw_pos : ∀ a, 0 < w a := fun a ↦ mul_pos (hρ_pos a) (hJ_pos a)
  let h := coordZeroSmoothOpenBijection w hw_cd hw_pos
  refine ⟨h, fun z hz ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    h₁.toFun ∘ h.invFun
  have hbij : Set.BijOn φ h.target h₁.target := by
    refine ⟨fun x hx ↦ h₁.mapsTo (h.invMapsTo hx), ?_, ?_⟩
    · intro x hx y hy hxy
      have hinv : h.invFun x = h.invFun y := by
        have := congrArg h₁.invFun hxy
        simpa [φ, h₁.left_inv (Set.mem_univ _)] using this
      calc
        x = h.toFun (h.invFun x) := (h.right_inv hx).symm
        _ = h.toFun (h.invFun y) := by rw [hinv]
        _ = y := h.right_inv hy
    · intro z₁ hz₁
      refine ⟨h.toFun (h₁.invFun z₁), h.mapsTo (Set.mem_univ _), ?_⟩
      change h₁.toFun (h.invFun (h.toFun (h₁.invFun z₁))) = z₁
      rw [h.left_inv (Set.mem_univ _), h₁.right_inv hz₁]
  refine hasPerfectFit_of_pos_scale_comp hbij hc_pos ?_ hz
    (hfit₁ (φ z) (hbij.mapsTo hz))
  intro χ x hx
  simp only [transformedDensityRn_apply, φ, Function.comp_apply]
  rw [coordZeroSmoothOpenBijection_det_fderiv_invFun w hw_cd hw_pos hx,
    abs_of_pos (inv_pos.mpr (hw_pos (h.invFun x))), hrel χ (h.invFun x),
    h₁.left_inv (Set.mem_univ _)]
  have hinv_det :
      |LinearMap.det (fderiv ℝ h₁.invFun (h₁.toFun (h.invFun x))).toLinearMap| *
        |LinearMap.det (fderiv ℝ h₁.toFun (h.invFun x)).toLinearMap| = 1 := by
    rw [← abs_mul, det_fderiv_toFun_mul_invFun h₁ (h.invFun x), abs_one]
  have hJ_ne : |LinearMap.det (fderiv ℝ h₁.toFun (h.invFun x)).toLinearMap| ≠ 0 :=
    (hJ_pos (h.invFun x)).ne'
  have hinv_eq :
      |LinearMap.det (fderiv ℝ h₁.invFun (h₁.toFun (h.invFun x))).toLinearMap| =
        (|LinearMap.det (fderiv ℝ h₁.toFun (h.invFun x)).toLinearMap|)⁻¹ :=
    eq_inv_of_mul_eq_one_left hinv_det
  rw [hinv_eq]
  dsimp [w]
  have hρ_ne : ρ (h.invFun x) ≠ 0 := (hρ_pos (h.invFun x)).ne'
  field_simp [hρ_ne, hJ_ne]

/-- **Proposition 2 (sharp repaired form, general dimension $d$)** (`sn-article.tex:325-336`):
on $\mathcal{A} = \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for any $d \in \mathbb{N}$, if the
selection mechanism satisfies $\varphi(\psi; a) > 0$ and $a \mapsto \varphi(\psi; a)$ is smooth
(`ContDiffOn ℝ (⊤ : ℕ∞)`) on $\mathbb{R}^d$ (with $\varphi(\psi, \chi) > 0$), then $A$ is
$\tilde{M}$-ancillary in the non-selective model if and only if $A$ is $\tilde{M}$-ancillary in
the selective model. -/
theorem isTildeMAncillaryRn_selective_iff {d : ℕ} {𝒯 : Type u} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → EuclideanSpace ℝ (Fin d) → ℝ)
    (fTA : Θ₁ → EuclideanSpace ℝ (Fin d) → 𝒯 → ℝ)
    (p : 𝒯 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφa : ∀ ψ a, 0 < condSelectionProb μT fTA p ψ a)
    (hφa_cd : ∀ ψ, ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb μT fTA p ψ) Set.univ)
    (hφ : ∀ ψ χ, 0 < jointSelectionProb volume μT (fA ψ χ) fTA p ψ) :
    IsTildeMAncillaryRn Set.univ fA ↔
      IsTildeMAncillaryRn Set.univ (selectiveMarginalA volume μT fA fTA p) := by
  cases d with
  | zero =>
    simp only [isTildeMAncillaryRn_iff]
    constructor
    · intro hM ψ
      rcases hM ψ with ⟨h₁, hfit₁⟩
      refine ⟨h₁, fun z hz ↦ ?_⟩
      refine hasPerfectFit_of_pos_scale_comp (Set.bijOn_id h₁.target)
        (fun χ ↦ div_pos (hφa ψ 0) (hφ ψ χ)) ?_ hz (hfit₁ z hz)
      intro χ x _
      simp only [transformedDensityRn_apply, selectiveMarginalA_apply, id_eq]
      have hx0 : h₁.invFun x = 0 := Subsingleton.elim _ _
      rw [hx0]
      ring
    · intro hMS ψ
      rcases hMS ψ with ⟨h₁, hfit₁⟩
      refine ⟨h₁, fun z hz ↦ ?_⟩
      refine hasPerfectFit_of_pos_scale_comp (Set.bijOn_id h₁.target)
        (fun χ ↦ div_pos (hφ ψ χ) (hφa ψ 0)) ?_ hz (hfit₁ z hz)
      intro χ x _
      simp only [transformedDensityRn_apply, selectiveMarginalA_apply, id_eq]
      have hx0 : h₁.invFun x = 0 := Subsingleton.elim _ _
      rw [hx0]
      have hφa0 : condSelectionProb μT fTA p ψ 0 ≠ 0 := (hφa ψ 0).ne'
      have hφ0 : jointSelectionProb volume μT (fA ψ χ) fTA p ψ ≠ 0 := (hφ ψ χ).ne'
      field_simp [hφa0, hφ0]
  | succ k =>
    simp only [isTildeMAncillaryRn_iff]
    constructor
    · intro hM ψ
      rcases hM ψ with ⟨h₁, hfit₁⟩
      exact isTildeMAncillaryRn_transfer_pos (fA ψ) (selectiveMarginalA volume μT fA fTA p ψ)
        (condSelectionProb μT fTA p ψ)
        (fun χ ↦ (jointSelectionProb volume μT (fA ψ χ) fTA p ψ)⁻¹)
        (hφa ψ) (contDiffOn_univ.mp (hφa_cd ψ))
        (fun χ ↦ inv_pos.mpr (hφ ψ χ))
        (fun χ a ↦ by simp only [selectiveMarginalA_apply]; ring) h₁ hfit₁
    · intro hMS ψ
      rcases hMS ψ with ⟨h₁, hfit₁⟩
      have hinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun a ↦ (condSelectionProb μT fTA p ψ a)⁻¹) :=
        (contDiffOn_univ.mp (hφa_cd ψ)).inv fun a ↦ (hφa ψ a).ne'
      exact isTildeMAncillaryRn_transfer_pos (selectiveMarginalA volume μT fA fTA p ψ) (fA ψ)
        (fun a ↦ (condSelectionProb μT fTA p ψ a)⁻¹)
        (fun χ ↦ jointSelectionProb volume μT (fA ψ χ) fTA p ψ)
        (fun a ↦ inv_pos.mpr (hφa ψ a)) hinv_cd (hφ ψ)
        (fun χ a ↦ by
          simp only [selectiveMarginalA_apply]
          have h1 : condSelectionProb μT fTA p ψ a ≠ 0 := (hφa ψ a).ne'
          have h2 : jointSelectionProb volume μT (fA ψ χ) fTA p ψ ≠ 0 := (hφ ψ χ).ne'
          field_simp [h1, h2]) h₁ hfit₁

end Papers.arxiv_2502_02213
