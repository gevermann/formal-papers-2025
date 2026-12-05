module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import «Papers».arxiv_2511_01648.«MatricialPick»

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Analytic Kernels on the Polydisc, $\tilde{\mathcal{R}}_1$, $\tilde{\mathcal{S}}_1$, and Upper $E$

This module formalizes Section 3 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648v1`):

1. **Analytic positive semidefinite kernels on $\mathbb{D}^d$**: `IsAnalyticKernel`, rank-$0$ and
   rank-$1$ kernels (`IsRankZeroKernel`, `IsRankOneKernel`), equivalence with rank-one holomorphic
   factorizations $\overline{f(q)} f(p)$, factor uniqueness up to $\mathbb{T}$, and diagonal
   restriction $\mathbb{D}^3 \to \mathbb{D}^2$.
2. **Defect kernel and kernel spaces**: `defectKernel`, `defectKernel2`, `R1Tilde`
   ($\tilde{\mathcal{R}}_1$), `S1Tilde` ($\tilde{\mathcal{S}}_1$), `R11Tilde`
   ($\tilde{\mathcal{R}}_{11}$), and `S11Tilde` ($\tilde{\mathcal{S}}_{11}$).
3. **The Upper $E$ map**: `upperKernel1`, `upperKernel2`, `upperKernel3`,
   `defectKernel_upperKernels_eq`, `upperE3`, `upperE2`, sharp repaired forms of Propositions
   3.1–3.4 on both $\mathbb{D}^3$ and $\mathbb{D}^2$ (using `matricialPick_quadratic_nonneg` from
   `MatricialPick`), and explicit counterexamples to the unguarded rank-$1$ claims in Propositions
   3.1–3.4 when $\tilde{\gamma}_i \equiv 0$ or $SE(F) \equiv 0$.

## Source correspondence

- `Rich_Structure-2.tex`, Section 1 (`\tilde{\mathcal{R}}_1`,
  `\tilde{\mathcal{S}}_1`) and Section 3 (`\label{kernel}`, `\label{kernel1}`, `\label{eq8}`,
  `\label{eq9}`, Propositions `\label{upper}`, `\label{upper11}`, `\label{upper1}`,
  `\label{upper12}`, Definitions 3.5–3.6). See `README.md#formalization-notes` §1 for the
  degenerate-rank counterexamples and repaired characterizations in Propositions 3.1–3.4.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-- Scalar kernel on $\mathbb{C}^d$. -/
abbrev KernelFn (d : ℕ) : Type := (Fin d → ℂ) → (Fin d → ℂ) → ℂ

/-! ### 1. Analytic Positive Semidefinite Kernels and Rank Classification -/

section AnalyticKernels

/-- An *analytic positive semidefinite kernel* on the unit polydisc $\mathbb{D}^d$:
$K : (\mathbb{C}^d \times \mathbb{C}^d) \to \mathbb{C}$ is positive semidefinite on
$\mathbb{D}^d \times \mathbb{D}^d$ and holomorphic in the first variable $p \in \mathbb{D}^d$
for each fixed $q \in \mathbb{D}^d$. -/
def IsAnalyticKernel (d : ℕ) (K : KernelFn d) : Prop :=
  Matrix.PosSemidef (fun p q : unitPolydisc d ↦ K p.1 q.1) ∧
    ∀ q ∈ unitPolydisc d, DifferentiableOn ℂ (fun p ↦ K p q) (unitPolydisc d)

theorem isAnalyticKernel_def (d : ℕ) (K : KernelFn d) :
    IsAnalyticKernel d K =
      (Matrix.PosSemidef (fun p q : unitPolydisc d ↦ K p.1 q.1) ∧
        ∀ q ∈ unitPolydisc d, DifferentiableOn ℂ (fun p ↦ K p q) (unitPolydisc d)) := rfl

@[simp, grind =]
theorem isAnalyticKernel_iff {d : ℕ} {K : KernelFn d} :
    IsAnalyticKernel d K ↔
      Matrix.PosSemidef (fun p q : unitPolydisc d ↦ K p.1 q.1) ∧
        ∀ q ∈ unitPolydisc d, DifferentiableOn ℂ (fun p ↦ K p q) (unitPolydisc d) := Iff.rfl

theorem IsAnalyticKernel.posSemidef {d : ℕ} {K : KernelFn d}
    (hK : IsAnalyticKernel d K) :
    Matrix.PosSemidef (fun p q : unitPolydisc d ↦ K p.1 q.1) := hK.1

theorem IsAnalyticKernel.differentiableOn_left {d : ℕ} {K : KernelFn d}
    (hK : IsAnalyticKernel d K) {q : Fin d → ℂ} (hq : q ∈ unitPolydisc d) :
    DifferentiableOn ℂ (fun p ↦ K p q) (unitPolydisc d) := hK.2 q hq

theorem IsAnalyticKernel.conj_symm {d : ℕ} {K : KernelFn d}
    (hK : IsAnalyticKernel d K) {p q : Fin d → ℂ}
    (hp : p ∈ unitPolydisc d) (hq : q ∈ unitPolydisc d) :
    starRingEnd ℂ (K q p) = K p q := by
  simpa only [starRingEnd_apply] using hK.1.isHermitian.apply ⟨p, hp⟩ ⟨q, hq⟩

theorem IsAnalyticKernel.diag_nonneg {d : ℕ} {K : KernelFn d}
    (hK : IsAnalyticKernel d K) {p : Fin d → ℂ} (hp : p ∈ unitPolydisc d) :
    0 ≤ (K p p).re ∧ (K p p).im = 0 := by
  have h := Complex.nonneg_iff.mp (hK.1.diag_nonneg (i := ⟨p, hp⟩))
  exact ⟨h.1, h.2.symm⟩

theorem IsAnalyticKernel.add {d : ℕ} {K₁ K₂ : KernelFn d}
    (hK₁ : IsAnalyticKernel d K₁) (hK₂ : IsAnalyticKernel d K₂) :
    IsAnalyticKernel d (fun p q ↦ K₁ p q + K₂ p q) :=
  ⟨hK₁.1.add hK₂.1, fun q hq ↦ (hK₁.2 q hq).add (hK₂.2 q hq)⟩

theorem isAnalyticKernel_zero (d : ℕ) :
    IsAnalyticKernel d (fun _ _ ↦ 0) :=
  ⟨Matrix.PosSemidef.zero, fun _ _ ↦ differentiableOn_const 0⟩

theorem isAnalyticKernel_of_star_mul {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) :
    IsAnalyticKernel d (fun p q ↦ starRingEnd ℂ (f q) * f p) := by
  refine ⟨⟨?_, fun x ↦ ?_⟩, fun q _ ↦ (hf.const_mul (starRingEnd ℂ (f q)))⟩
  · ext p q
    dsimp [Matrix.conjTranspose, Matrix.transpose]
    simp [mul_comm]
  · simp only [Finsupp.sum]
    have heq : (∑ i ∈ x.support, ∑ j ∈ x.support,
          star (x i) * (starRingEnd ℂ (f j.1) * f i.1) * x j) =
        star (∑ j ∈ x.support, starRingEnd ℂ (f j.1) * x j) *
          (∑ j ∈ x.support, starRingEnd ℂ (f j.1) * x j) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact star_mul_self_nonneg _

/-- Congruence of analytic kernels on $\mathbb{D}^d \times \mathbb{D}^d$. -/
theorem isAnalyticKernel_congr {d : ℕ} {K₁ K₂ : KernelFn d}
    (h : ∀ p ∈ unitPolydisc d, ∀ q ∈ unitPolydisc d, K₁ p q = K₂ p q) :
    IsAnalyticKernel d K₁ ↔ IsAnalyticKernel d K₂ := by
  have hm : (fun p q : unitPolydisc d ↦ K₁ p.1 q.1) =
      (fun p q : unitPolydisc d ↦ K₂ p.1 q.1) := by
    ext p q; exact h p.1 p.2 q.1 q.2
  constructor <;> rintro ⟨hpsd, hdiff⟩
  · refine ⟨hm ▸ hpsd, fun q hq ↦ (hdiff q hq).congr fun p hp ↦ (h p hp q hq).symm⟩
  · refine ⟨hm.symm ▸ hpsd, fun q hq ↦ (hdiff q hq).congr fun p hp ↦ h p hp q hq⟩

/-- Rank-$0$ analytic kernel on $\mathbb{D}^d$ (vanishes identically on
$\mathbb{D}^d \times \mathbb{D}^d$). -/
def IsRankZeroKernel (d : ℕ) (K : KernelFn d) : Prop :=
  IsAnalyticKernel d K ∧ ∀ p ∈ unitPolydisc d, ∀ q ∈ unitPolydisc d, K p q = 0

theorem isRankZeroKernel_def (d : ℕ) (K : KernelFn d) :
    IsRankZeroKernel d K =
      (IsAnalyticKernel d K ∧ ∀ p ∈ unitPolydisc d, ∀ q ∈ unitPolydisc d, K p q = 0) := rfl

@[simp, grind =]
theorem isRankZeroKernel_iff {d : ℕ} {K : KernelFn d} :
    IsRankZeroKernel d K ↔
      IsAnalyticKernel d K ∧ ∀ p ∈ unitPolydisc d, ∀ q ∈ unitPolydisc d, K p q = 0 := Iff.rfl

/-- An analytic kernel $K$ on $\mathbb{D}^d$ has *rank $1$* if its canonical Kolmogorov
reproducing kernel Hilbert space has complex dimension $1$. -/
def IsRankOneKernel (d : ℕ) (K : KernelFn d) : Prop :=
  ∃ hK : IsAnalyticKernel d K, Module.finrank ℂ hK.posSemidef.KolmogorovSpace = 1

theorem isRankOneKernel_def (d : ℕ) (K : KernelFn d) :
    IsRankOneKernel d K =
      (∃ hK : IsAnalyticKernel d K,
        Module.finrank ℂ hK.posSemidef.KolmogorovSpace = 1) := rfl

theorem IsRankOneKernel.isAnalyticKernel {d : ℕ} {K : KernelFn d}
    (h : IsRankOneKernel d K) : IsAnalyticKernel d K := h.1

theorem IsRankOneKernel.not_isRankZeroKernel {d : ℕ} {K : KernelFn d}
    (h1 : IsRankOneKernel d K) : ¬ IsRankZeroKernel d K := by
  intro h0
  rcases h1 with ⟨hK, hfin⟩
  have hsub : Subsingleton hK.posSemidef.KolmogorovSpace := by
    refine ⟨fun x y ↦ ?_⟩
    have hzero : ∀ a : unitPolydisc d, hK.posSemidef.kolmogorovFeature a = 0 := fun a ↦ by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      have hsq := Matrix.PosSemidef.norm_kolmogorovFeature_sq hK.posSemidef a
      rw [RCLike.re_to_complex, h0.2 a.1 a.2 a.1 a.2, Complex.zero_re] at hsq
      exact hsq
    have hdense := hK.posSemidef.kolmogorovFeature_dense
    have hbot : (Submodule.span ℂ (Set.range hK.posSemidef.kolmogorovFeature)).topologicalClosure =
        ⊥ := by
      have hspan : Submodule.span ℂ (Set.range hK.posSemidef.kolmogorovFeature) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨a, rfl⟩
        exact hzero a
      rw [hspan]
      refine le_antisymm (Submodule.topologicalClosure_minimal (⊥ : Submodule ℂ _) le_rfl ?_)
        bot_le
      convert (isClosed_singleton : IsClosed ({0} : Set hK.posSemidef.KolmogorovSpace))
    rw [hbot] at hdense
    have hx : x ∈ (⊥ : Submodule ℂ _) := hdense.symm ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℂ _) := hdense.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  have h0fin : Module.finrank ℂ hK.posSemidef.KolmogorovSpace = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/-- An analytic kernel $K$ on $\mathbb{D}^d$ has rank $1$ if and only if it factors as
$K(p, q) = \overline{f(q)} f(p)$ on $\mathbb{D}^d$ for a holomorphic function
$f : \mathbb{D}^d \to \mathbb{C}$ that is not identically zero on $\mathbb{D}^d$. -/
theorem isRankOneKernel_iff_exists_holomorphic_factor {d : ℕ} {K : KernelFn d} :
    IsRankOneKernel d K ↔
      ∃ f : (Fin d → ℂ) → ℂ, (∃ p ∈ unitPolydisc d, f p ≠ 0) ∧
        DifferentiableOn ℂ f (unitPolydisc d) ∧
        ∀ p ∈ unitPolydisc d, ∀ q ∈ unitPolydisc d,
          K p q = starRingEnd ℂ (f q) * f p := by
  constructor
  · rintro ⟨hK, hfin⟩
    have hne : ∃ q₀ : unitPolydisc d, hK.posSemidef.kolmogorovFeature q₀ ≠ 0 := by
      by_contra! hall
      have hspan : Submodule.span ℂ (Set.range hK.posSemidef.kolmogorovFeature) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨q, rfl⟩; exact hall q
      have hdense := hK.posSemidef.kolmogorovFeature_dense
      have hbot : (⊥ : Submodule ℂ hK.posSemidef.KolmogorovSpace).topologicalClosure = ⊥ := by
        refine le_antisymm (Submodule.topologicalClosure_minimal (⊥ : Submodule ℂ _) le_rfl ?_)
          bot_le
        convert (isClosed_singleton : IsClosed ({0} : Set hK.posSemidef.KolmogorovSpace))
      rw [hspan, hbot] at hdense
      have : Subsingleton hK.posSemidef.KolmogorovSpace :=
        ⟨fun x y ↦ by
          have hx : x ∈ (⊥ : Submodule ℂ _) := hdense.symm ▸ Submodule.mem_top
          have hy : y ∈ (⊥ : Submodule ℂ _) := hdense.symm ▸ Submodule.mem_top
          rw [Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
      have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := hK.posSemidef.KolmogorovSpace)
      omega
    rcases hne with ⟨q₀, hq₀⟩
    have hdiag_pos : 0 < (K q₀.1 q₀.1).re := by
      have hnorm : 0 < ‖hK.posSemidef.kolmogorovFeature q₀‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr hq₀) 2
      have hsq := Matrix.PosSemidef.norm_kolmogorovFeature_sq hK.posSemidef q₀
      rw [RCLike.re_to_complex] at hsq
      exact hsq ▸ hnorm
    let c : ℝ := Real.sqrt (K q₀.1 q₀.1).re
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hdiag_pos
    let e₀ : hK.posSemidef.KolmogorovSpace :=
      ((c⁻¹ : ℝ) : ℂ) • hK.posSemidef.kolmogorovFeature q₀
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      have hnorm_q₀ : ‖hK.posSemidef.kolmogorovFeature q₀‖ = c := by
        rw [← Real.sqrt_sq (norm_nonneg _),
          Matrix.PosSemidef.norm_kolmogorovFeature_sq hK.posSemidef q₀]
        rfl
      rw [hnorm_q₀, inv_mul_cancel₀ hc_pos.ne']
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
    have : FiniteDimensional ℂ hK.posSemidef.KolmogorovSpace :=
      Module.finite_of_finrank_pos (by omega)
    have hspan_eq : ∀ x : hK.posSemidef.KolmogorovSpace, x = ⟪e₀, x⟫_ℂ • e₀ := fun x ↦ by
      have hle : Submodule.span ℂ ({e₀} : Set _) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [hfin, finrank_span_singleton he₀_ne]
      have hx_mem : x ∈ Submodule.span ℂ ({e₀} : Set _) := hle ▸ Submodule.mem_top
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx_mem
      rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one he₀_norm, mul_one]
    let f : (Fin d → ℂ) → ℂ := fun p ↦ ((c⁻¹ : ℝ) : ℂ) * K p q₀.1
    refine ⟨f, ⟨q₀.1, q₀.2, ?_⟩, (hK.2 q₀.1 q₀.2).const_mul _, fun p hp q hq ↦ ?_⟩
    · dsimp only [f]
      have hq₀_ne : K q₀.1 q₀.1 ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hdiag_pos; exact lt_irrefl 0 hdiag_pos
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne')) hq₀_ne
    · have hinner_e : ∀ x : unitPolydisc d,
          ⟪hK.posSemidef.kolmogorovFeature x, e₀⟫_ℂ = f x.1 := fun x ↦ by
        dsimp only [e₀, f]
        rw [inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature]
      have h1 : hK.posSemidef.kolmogorovFeature ⟨p, hp⟩ =
          starRingEnd ℂ (f p) • e₀ := by
        conv_lhs => rw [hspan_eq (hK.posSemidef.kolmogorovFeature ⟨p, hp⟩)]
        rw [← inner_conj_symm, hinner_e ⟨p, hp⟩]
      have h2 : hK.posSemidef.kolmogorovFeature ⟨q, hq⟩ =
          starRingEnd ℂ (f q) • e₀ := by
        conv_lhs => rw [hspan_eq (hK.posSemidef.kolmogorovFeature ⟨q, hq⟩)]
        rw [← inner_conj_symm, hinner_e ⟨q, hq⟩]
      rw [← Matrix.PosSemidef.inner_kolmogorovFeature hK.posSemidef ⟨p, hp⟩ ⟨q, hq⟩, h1, h2,
        inner_smul_left, inner_smul_right, inner_self_eq_one_of_norm_eq_one he₀_norm, mul_one,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  · rintro ⟨f, ⟨p₀, hp₀, hf0⟩, hf_diff, heq⟩
    have hK : IsAnalyticKernel d K :=
      (isAnalyticKernel_congr heq).mpr (isAnalyticKernel_of_star_mul hf_diff)
    refine ⟨hK, ?_⟩
    let φ : unitPolydisc d → ℂ := fun p ↦ starRingEnd ℂ (f p.1)
    have hφ : ∀ a b : unitPolydisc d, ⟪φ a, φ b⟫_ℂ = K a.1 b.1 := fun a b ↦ by
      rw [heq a.1 a.2 b.1 b.2]
      simp [φ, mul_comm]
    have hφ_dense : (Submodule.span ℂ (Set.range φ)).topologicalClosure = ⊤ := by
      have hsp : Submodule.span ℂ (Set.range φ) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        have hne : φ ⟨p₀, hp₀⟩ ≠ 0 := by simp [φ, hf0]
        rw [show z = (z * (φ ⟨p₀, hp₀⟩)⁻¹) • φ ⟨p₀, hp₀⟩ by
          rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p₀, hp₀⟩, rfl⟩)
      rw [hsp]
      exact top_le_iff.mp (Submodule.le_topologicalClosure ⊤)
    let e := Matrix.PosSemidef.kolmogorovEquiv hK.posSemidef φ hφ hφ_dense
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Uniqueness of rank-one outer-product factors up to a unimodular scalar $\eta \in \mathbb{T}$. -/
theorem exists_unique_circle_smul_eq_of_star_mul_eq {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    (hf0 : ∃ p₀ ∈ unitPolydisc d, f p₀ ≠ 0)
    (heq : ∀ p ∈ unitPolydisc d, ∀ q ∈ unitPolydisc d,
      starRingEnd ℂ (g q) * g p = starRingEnd ℂ (f q) * f p) :
    ∃! η : Circle, ∀ p ∈ unitPolydisc d, g p = (η : ℂ) * f p := by
  rcases hf0 with ⟨p₀, hp₀, hfp₀⟩
  have hnorm_sq : ‖g p₀‖ ^ 2 = ‖f p₀‖ ^ 2 := by
    have h0 := congrArg Complex.re (heq p₀ hp₀ p₀ hp₀)
    rw [mul_comm (starRingEnd ℂ (g p₀)), mul_comm (starRingEnd ℂ (f p₀)),
      Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re] at h0
    exact h0
  have hnorm : ‖g p₀‖ = ‖f p₀‖ := by nlinarith [norm_nonneg (g p₀), norm_nonneg (f p₀)]
  let η : Circle := ⟨g p₀ / f p₀, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, hnorm, div_self (norm_pos_iff.mpr hfp₀).ne'])⟩
  have hgp₀ : g p₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact norm_ne_zero_iff.mpr hfp₀)
  refine ⟨η, fun p hp ↦ ?_, fun η' hη' ↦ ?_⟩
  · have h1 := heq p hp p₀ hp₀
    have h2 : starRingEnd ℂ (g p₀) = (g p₀)⁻¹ * ((‖g p₀‖ ^ 2 : ℝ) : ℂ) := by
      have := Complex.mul_conj' (g p₀)
      rw [← Complex.ofReal_pow] at this
      exact mul_left_cancel₀ hgp₀ (by rw [this]; field_simp [hgp₀])
    have h3 : starRingEnd ℂ (f p₀) = (f p₀)⁻¹ * ((‖f p₀‖ ^ 2 : ℝ) : ℂ) := by
      have := Complex.mul_conj' (f p₀)
      rw [← Complex.ofReal_pow] at this
      exact mul_left_cancel₀ hfp₀ (by rw [this]; field_simp [hfp₀])
    rw [h2, h3, hnorm_sq] at h1
    have hnsq_ne : ((‖f p₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact pow_ne_zero 2 (norm_pos_iff.mpr hfp₀).ne'
    have h4 : (g p₀)⁻¹ * g p = (f p₀)⁻¹ * f p := by
      calc (g p₀)⁻¹ * g p
          = ((g p₀)⁻¹ * ((‖f p₀‖ ^ 2 : ℝ) : ℂ) * g p) / ((‖f p₀‖ ^ 2 : ℝ) : ℂ) := by
            field_simp [hnsq_ne]
        _ = ((f p₀)⁻¹ * ((‖f p₀‖ ^ 2 : ℝ) : ℂ) * f p) / ((‖f p₀‖ ^ 2 : ℝ) : ℂ) := by
            rw [h1]
        _ = (f p₀)⁻¹ * f p := by field_simp [hnsq_ne]
    calc g p = g p₀ * ((g p₀)⁻¹ * g p) := by field_simp [hgp₀]
      _ = g p₀ * ((f p₀)⁻¹ * f p) := by rw [h4]
      _ = (η : ℂ) * f p := by simp [η, div_eq_mul_inv, mul_assoc]
  · apply Subtype.ext
    have h0 := hη' p₀ hp₀
    calc (η' : ℂ) = ((η' : ℂ) * f p₀) / f p₀ := by field_simp [hfp₀]
      _ = g p₀ / f p₀ := by rw [h0]
      _ = (η : ℂ) := rfl

/-- Diagonal embedding $\mathbb{D}^2 \hookrightarrow \mathbb{D}^3$,
$(z, \lambda) \mapsto (z, z, \lambda)$. -/
def diagEmbed32 (p : Fin 2 → ℂ) : Fin 3 → ℂ := ![p 0, p 0, p 1]

@[simp, grind =]
theorem diagEmbed32_apply (z w : ℂ) : diagEmbed32 ![z, w] = ![z, z, w] := rfl

theorem diagEmbed32_mem {p : Fin 2 → ℂ} (hp : p ∈ unitPolydisc 2) :
    diagEmbed32 p ∈ unitPolydisc 3 := by
  intro i
  fin_cases i
  · exact hp 0
  · exact hp 0
  · exact hp 1

/-- Restriction of a $\mathbb{D}^3$ kernel along $(z, \lambda) \mapsto (z, z, \lambda)$. -/
def diagRestrict32 (K : KernelFn 3) (p q : Fin 2 → ℂ) : ℂ :=
  K (diagEmbed32 p) (diagEmbed32 q)

theorem diagRestrict32_def (K : KernelFn 3) (p q : Fin 2 → ℂ) :
    diagRestrict32 K p q = K (diagEmbed32 p) (diagEmbed32 q) := rfl

theorem IsAnalyticKernel.diagRestrict32 {K : KernelFn 3}
    (hK : IsAnalyticKernel 3 K) : IsAnalyticKernel 2 (diagRestrict32 K) := by
  let incl : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi ![
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0,
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0,
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1]
  have hincl : ∀ p : Fin 2 → ℂ, incl p = diagEmbed32 p := fun p ↦ by
    ext k; fin_cases k <;> rfl
  refine ⟨?_, fun q hq ↦ ?_⟩
  · have hpsd :=
      hK.posSemidef.submatrix (fun p : unitPolydisc 2 ↦ ⟨diagEmbed32 p.1, diagEmbed32_mem p.2⟩)
    exact hpsd
  · have hcomp : (fun p : Fin 2 → ℂ ↦ Papers.arxiv_2511_01648.diagRestrict32 K p q) =
        (fun x ↦ K x (diagEmbed32 q)) ∘ incl := by
      ext p; simp [Papers.arxiv_2511_01648.diagRestrict32, hincl]
    rw [hcomp]
    exact (hK.differentiableOn_left (diagEmbed32_mem hq)).comp incl.differentiableOn
      fun p hp ↦ by rw [hincl]; exact diagEmbed32_mem hp

end AnalyticKernels

/-! ### 2. Defect Kernels and the Kernel Spaces $\tilde{\mathcal{R}}_1, \tilde{\mathcal{S}}_1,
$\tilde{\mathcal{R}}_{11}, \tilde{\mathcal{S}}_{11}$ -/

section DefectKernelAndSpaces

/-- The defect kernel $K_{(N^{(1)}, N^{(2)}, N^{(3)})}$ on $\mathbb{D}^3 \times \mathbb{D}^3$:
$$K_{(N^{(1)}, N^{(2)}, N^{(3)})}(p, q) =
1 - (1 - \bar{q}_0 p_0) N^{(1)}(p, q) - (1 - \bar{q}_1 p_1) N^{(2)}(p, q) -
(1 - \bar{q}_2 p_2) N^{(3)}(p, q).$$ -/
def defectKernel (N₁ N₂ N₃ : KernelFn 3) (p q : Fin 3 → ℂ) : ℂ :=
  1 - (1 - starRingEnd ℂ (q 0) * p 0) * N₁ p q -
    (1 - starRingEnd ℂ (q 1) * p 1) * N₂ p q -
    (1 - starRingEnd ℂ (q 2) * p 2) * N₃ p q

theorem defectKernel_def (N₁ N₂ N₃ : KernelFn 3) (p q : Fin 3 → ℂ) :
    defectKernel N₁ N₂ N₃ p q =
      1 - (1 - starRingEnd ℂ (q 0) * p 0) * N₁ p q -
        (1 - starRingEnd ℂ (q 1) * p 1) * N₂ p q -
        (1 - starRingEnd ℂ (q 2) * p 2) * N₃ p q := rfl

/-- The diagonal defect kernel on $\mathbb{D}^2 \times \mathbb{D}^2$:
$$K_{(M, N^{(3)})}(p, q) =
1 - (1 - \bar{q}_0 p_0) M(p, q) - (1 - \bar{q}_1 p_1) N^{(3)}(p, q).$$ -/
def defectKernel2 (M N₃ : KernelFn 2) (p q : Fin 2 → ℂ) : ℂ :=
  1 - (1 - starRingEnd ℂ (q 0) * p 0) * M p q -
    (1 - starRingEnd ℂ (q 1) * p 1) * N₃ p q

theorem defectKernel2_def (M N₃ : KernelFn 2) (p q : Fin 2 → ℂ) :
    defectKernel2 M N₃ p q =
      1 - (1 - starRingEnd ℂ (q 0) * p 0) * M p q -
        (1 - starRingEnd ℂ (q 1) * p 1) * N₃ p q := rfl

theorem diagRestrict32_defectKernel (N₁ N₂ N₃ : KernelFn 3) (p q : Fin 2 → ℂ) :
    diagRestrict32 (defectKernel N₁ N₂ N₃) p q =
      defectKernel2 (fun a b ↦ diagRestrict32 N₁ a b + diagRestrict32 N₂ a b)
        (diagRestrict32 N₃) p q := by
  simp only [diagRestrict32, defectKernel, defectKernel2, diagEmbed32]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The set $\tilde{\mathcal{R}}_1$ of kernel triples $(N^{(1)}, N^{(2)}, N^{(3)})$ on
$\mathbb{D}^3$ such that $N^{(1)}, N^{(2)}, N^{(3)}$, and $K_{(N^{(1)}, N^{(2)}, N^{(3)})}$ are
analytic kernels on $\mathbb{D}^3$ and $K_{(N^{(1)}, N^{(2)}, N^{(3)})}$ has rank $1$. -/
def R1Tilde : Set (KernelFn 3 × KernelFn 3 × KernelFn 3) :=
  {t | IsAnalyticKernel 3 t.1 ∧ IsAnalyticKernel 3 t.2.1 ∧ IsAnalyticKernel 3 t.2.2 ∧
    IsRankOneKernel 3 (defectKernel t.1 t.2.1 t.2.2)}

theorem mem_R1Tilde_iff {t : KernelFn 3 × KernelFn 3 × KernelFn 3} :
    t ∈ R1Tilde ↔
      IsAnalyticKernel 3 t.1 ∧ IsAnalyticKernel 3 t.2.1 ∧ IsAnalyticKernel 3 t.2.2 ∧
        IsRankOneKernel 3 (defectKernel t.1 t.2.1 t.2.2) := Iff.rfl

/-- The set $\tilde{\mathcal{R}}_{11} \subseteq \tilde{\mathcal{R}}_1$ where $N^{(1)}$ and
$N^{(2)}$ also have rank $1$ (Section 4). -/
def R11Tilde : Set (KernelFn 3 × KernelFn 3 × KernelFn 3) :=
  {t | t ∈ R1Tilde ∧ IsRankOneKernel 3 t.1 ∧ IsRankOneKernel 3 t.2.1}

theorem mem_R11Tilde_iff {t : KernelFn 3 × KernelFn 3 × KernelFn 3} :
    t ∈ R11Tilde ↔ t ∈ R1Tilde ∧ IsRankOneKernel 3 t.1 ∧ IsRankOneKernel 3 t.2.1 := Iff.rfl

theorem R11Tilde_subset_R1Tilde : R11Tilde ⊆ R1Tilde := fun _ ht ↦ ht.1

/-- The set $\tilde{\mathcal{S}}_1$ of kernel pairs $(N^{(1)} + N^{(2)}, N^{(3)})$ on
$\mathbb{D}^2$ induced by analytic kernels $N^{(1)}, N^{(2)}, N^{(3)}$ on $\mathbb{D}^2$ whose
defect kernel $K_{(N^{(1)} + N^{(2)}, N^{(3)})}$ has rank $1$. -/
def S1Tilde : Set (KernelFn 2 × KernelFn 2) :=
  {s | ∃ N₁ N₂ N₃ : KernelFn 2,
    IsAnalyticKernel 2 N₁ ∧ IsAnalyticKernel 2 N₂ ∧ IsAnalyticKernel 2 N₃ ∧
    IsRankOneKernel 2 (defectKernel2 (fun p q ↦ N₁ p q + N₂ p q) N₃) ∧
    s = (fun p q ↦ N₁ p q + N₂ p q, N₃)}

theorem mem_S1Tilde_iff {s : KernelFn 2 × KernelFn 2} :
    s ∈ S1Tilde ↔
      ∃ N₁ N₂ N₃ : KernelFn 2,
        IsAnalyticKernel 2 N₁ ∧ IsAnalyticKernel 2 N₂ ∧ IsAnalyticKernel 2 N₃ ∧
        IsRankOneKernel 2 (defectKernel2 (fun p q ↦ N₁ p q + N₂ p q) N₃) ∧
        s = (fun p q ↦ N₁ p q + N₂ p q, N₃) := Iff.rfl

/-- The set $\tilde{\mathcal{S}}_{11} \subseteq \tilde{\mathcal{S}}_1$ where $N^{(1)}$ and
$N^{(2)}$ also have rank $1$ (Section 4). -/
def S11Tilde : Set (KernelFn 2 × KernelFn 2) :=
  {s | ∃ N₁ N₂ N₃ : KernelFn 2,
    IsRankOneKernel 2 N₁ ∧ IsRankOneKernel 2 N₂ ∧ IsAnalyticKernel 2 N₃ ∧
    IsRankOneKernel 2 (defectKernel2 (fun p q ↦ N₁ p q + N₂ p q) N₃) ∧
    s = (fun p q ↦ N₁ p q + N₂ p q, N₃)}

theorem S11Tilde_subset_S1Tilde : S11Tilde ⊆ S1Tilde := by
  rintro s ⟨N₁, N₂, N₃, h1, h2, h3, hK, rfl⟩
  exact ⟨N₁, N₂, N₃, h1.isAnalyticKernel, h2.isAnalyticKernel, h3, hK, rfl⟩

end DefectKernelAndSpaces

/-! ### 3. The Upper $E$ Map and Propositions 3.1–3.4 -/

section UpperEMap

/-- The first auxiliary kernel $N_F^{(1)}(p, q) = \overline{\tilde{\gamma}_1(F(q_2); q_0, q_1)}
\tilde{\gamma}_1(F(p_2); p_0, p_1)$ on $\mathbb{D}^3 \times \mathbb{D}^3$. -/
def upperKernel1 (F : MatricialSchur 3) (p q : Fin 3 → ℂ) : ℂ :=
  starRingEnd ℂ (lftGamma3 (F (q 2)) (q 0) (q 1) 0) *
    lftGamma3 (F (p 2)) (p 0) (p 1) 0

theorem upperKernel1_def (F : MatricialSchur 3) (p q : Fin 3 → ℂ) :
    upperKernel1 F p q =
      starRingEnd ℂ (lftGamma3 (F (q 2)) (q 0) (q 1) 0) *
        lftGamma3 (F (p 2)) (p 0) (p 1) 0 := rfl

/-- The second auxiliary kernel $N_F^{(2)}(p, q) = \overline{\tilde{\gamma}_2(F(q_2); q_0, q_1)}
\tilde{\gamma}_2(F(p_2); p_0, p_1)$ on $\mathbb{D}^3 \times \mathbb{D}^3$. -/
def upperKernel2 (F : MatricialSchur 3) (p q : Fin 3 → ℂ) : ℂ :=
  starRingEnd ℂ (lftGamma3 (F (q 2)) (q 0) (q 1) 1) *
    lftGamma3 (F (p 2)) (p 0) (p 1) 1

theorem upperKernel2_def (F : MatricialSchur 3) (p q : Fin 3 → ℂ) :
    upperKernel2 F p q =
      starRingEnd ℂ (lftGamma3 (F (q 2)) (q 0) (q 1) 1) *
        lftGamma3 (F (p 2)) (p 0) (p 1) 1 := rfl

/-- The third auxiliary kernel:
$$N_F^{(3)}(p, q) = \tilde{\eta}(F(q_2); q_0, q_1)^* \frac{I_3 - F(q_2)^* F(p_2)}{1 - \bar{q}_2 p_2}
\tilde{\eta}(F(p_2); p_0, p_1).$$ -/
def upperKernel3 (F : MatricialSchur 3) (p q : Fin 3 → ℂ) : ℂ :=
  (1 - starRingEnd ℂ (q 2) * p 2)⁻¹ *
    dotProduct (star (lftEta3 (F (q 2)) (q 0) (q 1)))
      ((1 - (F (q 2))ᴴ * F (p 2)) *ᵥ lftEta3 (F (p 2)) (p 0) (p 1))

theorem upperKernel3_def (F : MatricialSchur 3) (p q : Fin 3 → ℂ) :
    upperKernel3 F p q =
      (1 - starRingEnd ℂ (q 2) * p 2)⁻¹ *
        dotProduct (star (lftEta3 (F (q 2)) (q 0) (q 1)))
          ((1 - (F (q 2))ᴴ * F (p 2)) *ᵥ lftEta3 (F (p 2)) (p 0) (p 1)) := rfl

theorem isAnalyticKernel_upperKernel1 (F : MatricialSchur 3) :
    IsAnalyticKernel 3 (upperKernel1 F) :=
  isAnalyticKernel_of_star_mul (differentiableOn_lftGamma3 F 0)

theorem isAnalyticKernel_upperKernel2 (F : MatricialSchur 3) :
    IsAnalyticKernel 3 (upperKernel2 F) :=
  isAnalyticKernel_of_star_mul (differentiableOn_lftGamma3 F 1)

theorem isAnalyticKernel_upperKernel3 (F : MatricialSchur 3) :
    IsAnalyticKernel 3 (upperKernel3 F) := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · have h_herm : Matrix.IsHermitian (fun p q : unitPolydisc 3 ↦ upperKernel3 F p.1 q.1) := by
      ext p q
      change star (upperKernel3 F q.1 p.1) = upperKernel3 F p.1 q.1
      rw [upperKernel3, upperKernel3, star_mul']
      have hden : star (1 - starRingEnd ℂ (p.1 2) * q.1 2)⁻¹ =
          (1 - starRingEnd ℂ (q.1 2) * p.1 2)⁻¹ := by
        simp [RCLike.star_def, mul_comm]
      have hnum : star (dotProduct (star (lftEta3 (F (p.1 2)) (p.1 0) (p.1 1)))
            ((1 - (F (p.1 2))ᴴ * F (q.1 2)) *ᵥ lftEta3 (F (q.1 2)) (q.1 0) (q.1 1))) =
          dotProduct (star (lftEta3 (F (q.1 2)) (q.1 0) (q.1 1)))
            ((1 - (F (q.1 2))ᴴ * F (p.1 2)) *ᵥ lftEta3 (F (p.1 2)) (p.1 0) (p.1 1)) := by
        rw [RCLike.star_def]
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Pi.star_apply, RCLike.star_def, map_sum, map_mul, map_sub,
          apply_ite (starRingEnd ℂ), map_one, map_zero,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : (if j = i then (1 : ℂ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
        rw [hij]
        simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hden, hnum, mul_comm]
    refine ⟨h_herm, fun x ↦ ?_⟩
    rw [Complex.nonneg_iff]
    have hsum_eq : (x.sum fun p xp ↦ x.sum fun q xq ↦
          star xp * upperKernel3 F p.1 q.1 * xq) =
        ∑ q ∈ x.support, ∑ p ∈ x.support,
          (1 - starRingEnd ℂ (q.1 2) * p.1 2)⁻¹ *
            dotProduct (star (star (x q) • lftEta3 (F (q.1 2)) (q.1 0) (q.1 1)))
              ((1 - (F (q.1 2))ᴴ * F (p.1 2)) *ᵥ
                (star (x p) • lftEta3 (F (p.1 2)) (p.1 0) (p.1 1))) := by
      simp only [Finsupp.sum, upperKernel3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 : dotProduct (star (star (x q) • lftEta3 (F (q.1 2)) (q.1 0) (q.1 1)))
          ((1 - (F (q.1 2))ᴴ * F (p.1 2)) *ᵥ
            (star (x p) • lftEta3 (F (p.1 2)) (p.1 0) (p.1 1))) =
          x q * star (x p) * dotProduct (star (lftEta3 (F (q.1 2)) (q.1 0) (q.1 1)))
            ((1 - (F (q.1 2))ᴴ * F (p.1 2)) *ᵥ lftEta3 (F (p.1 2)) (p.1 0) (p.1 1)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
          star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h1]; ring
    have him0 : 0 = (x.sum fun p xp ↦ x.sum fun q xq ↦
          star xp * upperKernel3 F p.1 q.1 * xq).im := by
      have hconj : starRingEnd ℂ (x.sum fun p xp ↦ x.sum fun q xq ↦
            star xp * upperKernel3 F p.1 q.1 * xq) =
          (x.sum fun p xp ↦ x.sum fun q xq ↦
            star xp * upperKernel3 F p.1 q.1 * xq) := by
        simp only [Finsupp.sum, map_sum, map_mul, RCLike.star_def,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have happ := h_herm.apply p q
        simp only [RCLike.star_def] at happ
        rw [happ]; ring
      exact (Complex.conj_eq_iff_im.mp hconj).symm
    refine ⟨?_, him0⟩
    rw [hsum_eq]
    let s : Finset (unitPolydisc 3) := x.support
    let e := s.equivFin
    let lam : Fin s.card → unitDisc := fun a ↦
      ⟨(e.symm a).1.1 2, mem_unitDisc_iff.mpr ((e.symm a).1.2 2)⟩
    let v : Fin s.card → Fin 3 → ℂ := fun a ↦
      star (x (e.symm a).1) • lftEta3 (F ((e.symm a).1.1 2))
        ((e.symm a).1.1 0) ((e.symm a).1.1 1)
    have hnonneg := matricialPick_quadratic_nonneg F lam v
    have hsub : (∑ q ∈ s, ∑ p ∈ s,
          (1 - starRingEnd ℂ (q.1 2) * p.1 2)⁻¹ *
            dotProduct (star (star (x q) • lftEta3 (F (q.1 2)) (q.1 0) (q.1 1)))
              ((1 - (F (q.1 2))ᴴ * F (p.1 2)) *ᵥ
                (star (x p) • lftEta3 (F (p.1 2)) (p.1 0) (p.1 1)))) =
        ∑ a : Fin s.card, ∑ b : Fin s.card,
          (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ *
            dotProduct (star (v a)) ((1 - (F (lam a).1)ᴴ * F (lam b).1) *ᵥ v b) := by
      rw [← Finset.sum_coe_sort s, ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_coe_sort s, ← e.symm.sum_comp]
    rw [hsub]
    exact hnonneg
  · have hden : DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ (1 - starRingEnd ℂ (q 2) * p 2)⁻¹)
        (unitPolydisc 3) := by
      refine DifferentiableOn.inv ((differentiableOn_const 1).sub
        ((differentiableOn_const (starRingEnd ℂ (q 2))).mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).differentiableOn)))
        fun p hp ↦ ?_
      refine sub_ne_zero.mpr fun h1 ↦ ?_
      have hlt : ‖starRingEnd ℂ (q 2) * p 2‖ < 1 := by
        calc ‖starRingEnd ℂ (q 2) * p 2‖ = ‖q 2‖ * ‖p 2‖ := by rw [norm_mul, Complex.norm_conj]
          _ < 1 * 1 := mul_lt_mul'' (hq 2) (hp 2) (norm_nonneg _) (norm_nonneg _)
          _ = 1 := one_mul 1
      rw [← h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have heta : ∀ i : Fin 3, DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦
        lftEta3 (F (p 2)) (p 0) (p 1) i) (unitPolydisc 3) := fun i ↦ by
      fin_cases i
      · simp [lftEta3]
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).differentiableOn).mul
          (differentiableOn_lftGamma3 F 0)
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).differentiableOn).mul
          (differentiableOn_lftGamma3 F 1)
    have hF_ent : ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ F (p 2) i j)
        (unitPolydisc 3) := fun i j ↦
      (F.entry_differentiableOn i j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).differentiableOn
        fun p hp ↦ mem_unitDisc_iff.mpr (hp 2)
    have hdot_diff : DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦
        dotProduct (star (lftEta3 (F (q 2)) (q 0) (q 1)))
          ((1 - (F (q 2))ᴴ * F (p 2)) *ᵥ lftEta3 (F (p 2)) (p 0) (p 1))) (unitPolydisc 3) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply]
      refine DifferentiableOn.fun_sum fun i _ ↦ ?_
      refine (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun j _ ↦ ?_)
      refine ((differentiableOn_const _).sub
        (DifferentiableOn.fun_sum fun r _ ↦ (differentiableOn_const _).mul (hF_ent r j))).mul
          (heta j)
    exact hden.mul hdot_diff

/-- Exact defect identity for `upperKernel1`, `upperKernel2`, `upperKernel3`:
$$K_{(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})}(p, q) = \overline{SE(F)(q)} \, SE(F)(p).$$ -/
theorem defectKernel_upperKernels_eq (F : MatricialSchur 3) {p q : Fin 3 → ℂ}
    (hp : p ∈ unitPolydisc 3) (hq : q ∈ unitPolydisc 3) :
    defectKernel (upperKernel1 F) (upperKernel2 F) (upperKernel3 F) p q =
      starRingEnd ℂ (seMap F q) * seMap F p := by
  have hp_den : lftDenominator3 (F (p 2)) (p 0) (p 1) ≠ 0 :=
    lftDenominator3_ne_zero_of_norm_le_one (F.norm_le_one (mem_unitDisc_iff.mpr (hp 2)))
      (mem_unitDisc_iff.mpr (hp 0)) (mem_unitDisc_iff.mpr (hp 1))
  have hq_den : lftDenominator3 (F (q 2)) (q 0) (q 1) ≠ 0 :=
    lftDenominator3_ne_zero_of_norm_le_one (F.norm_le_one (mem_unitDisc_iff.mpr (hq 2)))
      (mem_unitDisc_iff.mpr (hq 0)) (mem_unitDisc_iff.mpr (hq 1))
  have hid := lftDefectIdentity3 (F (p 2)) (F (q 2)) hp_den hq_den
  have hden2_ne : 1 - starRingEnd ℂ (q 2) * p 2 ≠ 0 := by
    refine sub_ne_zero.mpr fun h1 ↦ ?_
    have hlt : ‖starRingEnd ℂ (q 2) * p 2‖ < 1 := by
      calc ‖starRingEnd ℂ (q 2) * p 2‖ = ‖q 2‖ * ‖p 2‖ := by rw [norm_mul, Complex.norm_conj]
        _ < 1 * 1 := mul_lt_mul'' (hq 2) (hp 2) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    rw [← h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hse : starRingEnd ℂ (seMap F q) * seMap F p =
      starRingEnd ℂ (lftValue3 (F (q 2)) (q 0) (q 1)) * lftValue3 (F (p 2)) (p 0) (p 1) := by
    simp only [seMap_def, map_neg, neg_mul_neg]
  rw [hse, defectKernel_def, upperKernel1_def, upperKernel2_def, upperKernel3_def]
  have h3 : (1 - starRingEnd ℂ (q 2) * p 2) *
      ((1 - starRingEnd ℂ (q 2) * p 2)⁻¹ *
        dotProduct (star (lftEta3 (F (q 2)) (q 0) (q 1)))
          ((1 - (F (q 2))ᴴ * F (p 2)) *ᵥ lftEta3 (F (p 2)) (p 0) (p 1))) =
      dotProduct (star (lftEta3 (F (q 2)) (q 0) (q 1)))
        ((1 - (F (q 2))ᴴ * F (p 2)) *ᵥ lftEta3 (F (p 2)) (p 0) (p 1)) := by
    rw [← mul_assoc, mul_inv_cancel₀ hden2_ne, one_mul]
  rw [h3]
  linear_combination hid

/-- Upper $E$ map on $\mathbb{D}^3$: $F \mapsto (N_F^{(1)}, N_F^{(2)}, N_F^{(3)})$. -/
def upperE3 (F : MatricialSchur 3) : KernelFn 3 × KernelFn 3 × KernelFn 3 :=
  (upperKernel1 F, upperKernel2 F, upperKernel3 F)

theorem upperE3_def (F : MatricialSchur 3) :
    upperE3 F = (upperKernel1 F, upperKernel2 F, upperKernel3 F) := rfl

/-- Upper $E$ map on $\mathbb{D}^2$: $F \mapsto (N_F^{(1)}|_{\mathbb{D}^2} +
N_F^{(2)}|_{\mathbb{D}^2}, N_F^{(3)}|_{\mathbb{D}^2})$. -/
def upperE2 (F : MatricialSchur 3) : KernelFn 2 × KernelFn 2 :=
  (fun p q ↦ diagRestrict32 (upperKernel1 F) p q + diagRestrict32 (upperKernel2 F) p q,
    diagRestrict32 (upperKernel3 F))

theorem upperE2_def (F : MatricialSchur 3) :
    upperE2 F =
      (fun p q ↦ diagRestrict32 (upperKernel1 F) p q + diagRestrict32 (upperKernel2 F) p q,
        diagRestrict32 (upperKernel3 F)) := rfl

/-- For any $F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$,
$N_F^{(1)}, N_F^{(2)}, N_F^{(3)}$ are analytic kernels on $\mathbb{D}^3$;
$N_F^{(i)}$ ($i = 1, 2$) has rank $1$ iff $\tilde{\gamma}_i \not\equiv 0$ on $\mathbb{D}^3$ (and
rank $0$ otherwise); and $(N_F^{(1)}, N_F^{(2)}, N_F^{(3)}) \in \tilde{\mathcal{R}}_1$ iff
$SE(F) \not\equiv 0$ on $\mathbb{D}^3$. -/
theorem upperE3_isAnalyticKernel (F : MatricialSchur 3) :
    IsAnalyticKernel 3 (upperKernel1 F) ∧
      IsAnalyticKernel 3 (upperKernel2 F) ∧
      IsAnalyticKernel 3 (upperKernel3 F) :=
  ⟨isAnalyticKernel_upperKernel1 F, isAnalyticKernel_upperKernel2 F,
    isAnalyticKernel_upperKernel3 F⟩

theorem upperKernel1_isRankOne_iff (F : MatricialSchur 3) :
    IsRankOneKernel 3 (upperKernel1 F) ↔
      ∃ p ∈ unitPolydisc 3, lftGamma3 (F (p 2)) (p 0) (p 1) 0 ≠ 0 := by
  rw [isRankOneKernel_iff_exists_holomorphic_factor]
  constructor
  · rintro ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
    have h0 := congrArg norm (heq p₀ hp₀ p₀ hp₀)
    simp only [upperKernel1, norm_mul, Complex.norm_conj] at h0
    have hlft : ‖lftGamma3 (F (p₀ 2)) (p₀ 0) (p₀ 1) 0‖ *
        ‖lftGamma3 (F (p₀ 2)) (p₀ 0) (p₀ 1) 0‖ ≠ 0 := by
      rw [h0]; exact mul_ne_zero (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hf0)
    exact ⟨p₀, hp₀, fun hzero ↦ hlft (by simp [hzero])⟩
  · rintro ⟨p₀, hp₀, hne⟩
    exact ⟨fun p ↦ lftGamma3 (F (p 2)) (p 0) (p 1) 0, ⟨p₀, hp₀, hne⟩,
      differentiableOn_lftGamma3 F 0, fun _ _ _ _ ↦ rfl⟩

theorem upperKernel2_isRankOne_iff (F : MatricialSchur 3) :
    IsRankOneKernel 3 (upperKernel2 F) ↔
      ∃ p ∈ unitPolydisc 3, lftGamma3 (F (p 2)) (p 0) (p 1) 1 ≠ 0 := by
  rw [isRankOneKernel_iff_exists_holomorphic_factor]
  constructor
  · rintro ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
    have h0 := congrArg norm (heq p₀ hp₀ p₀ hp₀)
    simp only [upperKernel2, norm_mul, Complex.norm_conj] at h0
    have hlft : ‖lftGamma3 (F (p₀ 2)) (p₀ 0) (p₀ 1) 1‖ *
        ‖lftGamma3 (F (p₀ 2)) (p₀ 0) (p₀ 1) 1‖ ≠ 0 := by
      rw [h0]; exact mul_ne_zero (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hf0)
    exact ⟨p₀, hp₀, fun hzero ↦ hlft (by simp [hzero])⟩
  · rintro ⟨p₀, hp₀, hne⟩
    exact ⟨fun p ↦ lftGamma3 (F (p 2)) (p 0) (p 1) 1, ⟨p₀, hp₀, hne⟩,
      differentiableOn_lftGamma3 F 1, fun _ _ _ _ ↦ rfl⟩

theorem upperE3_mem_R1Tilde_iff (F : MatricialSchur 3) :
    upperE3 F ∈ R1Tilde ↔ ∃ p ∈ unitPolydisc 3, seMap F p ≠ 0 := by
  rw [mem_R1Tilde_iff, upperE3_def]
  constructor
  · rintro ⟨_, _, _, hK⟩
    rw [isRankOneKernel_iff_exists_holomorphic_factor] at hK
    rcases hK with ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
    have h0 := heq p₀ hp₀ p₀ hp₀
    rw [defectKernel_upperKernels_eq F hp₀ hp₀] at h0
    refine ⟨p₀, hp₀, fun hse ↦ ?_⟩
    rw [hse, mul_zero] at h0
    exact mul_ne_zero (by simp [hf0]) hf0 h0.symm
  · rintro ⟨p₀, hp₀, hse⟩
    refine ⟨isAnalyticKernel_upperKernel1 F, isAnalyticKernel_upperKernel2 F,
      isAnalyticKernel_upperKernel3 F, ?_⟩
    rw [isRankOneKernel_iff_exists_holomorphic_factor]
    exact ⟨seMap F, ⟨p₀, hp₀, hse⟩, (seMap F).differentiableOn,
      fun p hp q hq ↦ defectKernel_upperKernels_eq F hp hq⟩

theorem upperE3_mem_R11Tilde_iff (F : MatricialSchur 3) :
    upperE3 F ∈ R11Tilde ↔
      (∃ p ∈ unitPolydisc 3, seMap F p ≠ 0) ∧
      (∃ p ∈ unitPolydisc 3, lftGamma3 (F (p 2)) (p 0) (p 1) 0 ≠ 0) ∧
      (∃ p ∈ unitPolydisc 3, lftGamma3 (F (p 2)) (p 0) (p 1) 1 ≠ 0) := by
  rw [mem_R11Tilde_iff, upperE3_mem_R1Tilde_iff, upperE3_def,
    upperKernel1_isRankOne_iff, upperKernel2_isRankOne_iff]

/-- For any $F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$, the $\mathbb{D}^2$ diagonal
restrictions $N_F^{(1)}|_{\mathbb{D}^2}, N_F^{(2)}|_{\mathbb{D}^2}, N_F^{(3)}|_{\mathbb{D}^2}$
are analytic kernels on $\mathbb{D}^2$. -/
theorem upperE2_isAnalyticKernel (F : MatricialSchur 3) :
    IsAnalyticKernel 2 (diagRestrict32 (upperKernel1 F)) ∧
      IsAnalyticKernel 2 (diagRestrict32 (upperKernel2 F)) ∧
      IsAnalyticKernel 2 (diagRestrict32 (upperKernel3 F)) :=
  ⟨(isAnalyticKernel_upperKernel1 F).diagRestrict32,
    (isAnalyticKernel_upperKernel2 F).diagRestrict32,
    (isAnalyticKernel_upperKernel3 F).diagRestrict32⟩

private lemma differentiableOn_diagEmbed32 :
    DifferentiableOn ℂ diagEmbed32 (unitPolydisc 2) := by
  rw [differentiableOn_pi]
  intro k
  fin_cases k
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiableOn
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiableOn
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiableOn

theorem diagRestrict32_upperKernel1_isRankOne_iff (F : MatricialSchur 3) :
    IsRankOneKernel 2 (diagRestrict32 (upperKernel1 F)) ↔
      ∃ p ∈ unitPolydisc 2, lftGamma3 (F (p 1)) (p 0) (p 0) 0 ≠ 0 := by
  rw [isRankOneKernel_iff_exists_holomorphic_factor]
  constructor
  · rintro ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
    have h0 := congrArg norm (heq p₀ hp₀ p₀ hp₀)
    simp only [diagRestrict32, upperKernel1, diagEmbed32, norm_mul, Complex.norm_conj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    have hlft : ‖lftGamma3 (F (p₀ 1)) (p₀ 0) (p₀ 0) 0‖ *
        ‖lftGamma3 (F (p₀ 1)) (p₀ 0) (p₀ 0) 0‖ ≠ 0 := by
      rw [h0]; exact mul_ne_zero (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hf0)
    exact ⟨p₀, hp₀, fun hzero ↦ hlft (by simp [hzero])⟩
  · rintro ⟨p₀, hp₀, hne⟩
    refine ⟨fun p ↦ lftGamma3 (F (p 1)) (p 0) (p 0) 0, ⟨p₀, hp₀, hne⟩, ?_, fun p _ q _ ↦ ?_⟩
    · have hcomp : (fun p : Fin 2 → ℂ ↦ lftGamma3 (F (p 1)) (p 0) (p 0) 0) =
          (fun x : Fin 3 → ℂ ↦ lftGamma3 (F (x 2)) (x 0) (x 1) 0) ∘ diagEmbed32 := by
        ext p; simp [diagEmbed32]
      rw [hcomp]
      exact (differentiableOn_lftGamma3 F 0).comp differentiableOn_diagEmbed32
        fun _ hp ↦ diagEmbed32_mem hp
    · simp [diagRestrict32, upperKernel1, diagEmbed32]

theorem diagRestrict32_upperKernel2_isRankOne_iff (F : MatricialSchur 3) :
    IsRankOneKernel 2 (diagRestrict32 (upperKernel2 F)) ↔
      ∃ p ∈ unitPolydisc 2, lftGamma3 (F (p 1)) (p 0) (p 0) 1 ≠ 0 := by
  rw [isRankOneKernel_iff_exists_holomorphic_factor]
  constructor
  · rintro ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
    have h0 := congrArg norm (heq p₀ hp₀ p₀ hp₀)
    simp only [diagRestrict32, upperKernel2, diagEmbed32, norm_mul, Complex.norm_conj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    have hlft : ‖lftGamma3 (F (p₀ 1)) (p₀ 0) (p₀ 0) 1‖ *
        ‖lftGamma3 (F (p₀ 1)) (p₀ 0) (p₀ 0) 1‖ ≠ 0 := by
      rw [h0]; exact mul_ne_zero (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hf0)
    exact ⟨p₀, hp₀, fun hzero ↦ hlft (by simp [hzero])⟩
  · rintro ⟨p₀, hp₀, hne⟩
    refine ⟨fun p ↦ lftGamma3 (F (p 1)) (p 0) (p 0) 1, ⟨p₀, hp₀, hne⟩, ?_, fun p _ q _ ↦ ?_⟩
    · have hcomp : (fun p : Fin 2 → ℂ ↦ lftGamma3 (F (p 1)) (p 0) (p 0) 1) =
          (fun x : Fin 3 → ℂ ↦ lftGamma3 (F (x 2)) (x 0) (x 1) 1) ∘ diagEmbed32 := by
        ext p; simp [diagEmbed32]
      rw [hcomp]
      exact (differentiableOn_lftGamma3 F 1).comp differentiableOn_diagEmbed32
        fun _ hp ↦ diagEmbed32_mem hp
    · simp [diagRestrict32, upperKernel2, diagEmbed32]

/-- Exact characterization of `upperE2 F ∈ S1Tilde` (sharp repaired form of Proposition 3.2):
`(N_F^{(1)}|_{D^2} + N_F^{(2)}|_{D^2}, N_F^{(3)}|_{D^2}) ∈ S1Tilde` if and only if
`seMapDiag F` is not identically zero on `D^2`. -/
theorem upperE2_mem_S1Tilde_iff (F : MatricialSchur 3) :
    upperE2 F ∈ S1Tilde ↔ ∃ p ∈ unitPolydisc 2, seMapDiag F p ≠ 0 := by
  rw [mem_S1Tilde_iff, upperE2_def]
  constructor
  · rintro ⟨N₁, N₂, N₃, _, _, _, hK, hEq⟩
    have hEq1 : (fun p q ↦ N₁ p q + N₂ p q) =
        fun p q ↦ diagRestrict32 (upperKernel1 F) p q +
          diagRestrict32 (upperKernel2 F) p q := congrArg Prod.fst hEq.symm
    have hEq2 : N₃ = diagRestrict32 (upperKernel3 F) := congrArg Prod.snd hEq.symm
    rw [isRankOneKernel_iff_exists_holomorphic_factor] at hK
    rcases hK with ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
    have h0 := heq p₀ hp₀ p₀ hp₀
    rw [hEq1, hEq2, ← diagRestrict32_defectKernel, diagRestrict32_def,
      defectKernel_upperKernels_eq F (diagEmbed32_mem hp₀) (diagEmbed32_mem hp₀)] at h0
    refine ⟨p₀, hp₀, fun hse ↦ ?_⟩
    have hse' : seMap F (diagEmbed32 p₀) = 0 := hse
    rw [hse', mul_zero] at h0
    exact mul_ne_zero (by simp [hf0]) hf0 h0.symm
  · intro hne
    refine ⟨diagRestrict32 (upperKernel1 F), diagRestrict32 (upperKernel2 F),
      diagRestrict32 (upperKernel3 F),
      (isAnalyticKernel_upperKernel1 F).diagRestrict32,
      (isAnalyticKernel_upperKernel2 F).diagRestrict32,
      (isAnalyticKernel_upperKernel3 F).diagRestrict32, ?_, rfl⟩
    rw [isRankOneKernel_iff_exists_holomorphic_factor]
    refine ⟨seMapDiag F, hne, (seMapDiag F).differentiableOn, fun p hp q hq ↦ ?_⟩
    rw [← diagRestrict32_defectKernel, diagRestrict32_def,
      defectKernel_upperKernels_eq F (diagEmbed32_mem hp) (diagEmbed32_mem hq)]
    rfl

theorem upperE2_mem_S1Tilde_of_seMapDiag_ne_zero (F : MatricialSchur 3)
    (hne : ∃ p ∈ unitPolydisc 2, seMapDiag F p ≠ 0) :
    upperE2 F ∈ S1Tilde :=
  (upperE2_mem_S1Tilde_iff F).mpr hne

/-- Sharp sufficient criterion for the canonical decomposition of `upperE2 F` to witness
`upperE2 F ∈ S11Tilde`: both diagonalized LFT factors $\tilde{\gamma}_1(F(\lambda); z, z)$ and
$\tilde{\gamma}_2(F(\lambda); z, z)$ and `seMapDiag F` are not identically zero on $\mathbb{D}^2$.
If the canonical tuple `(diagRestrict32 (upperKernel1 F), diagRestrict32 (upperKernel2 F),
diagRestrict32 (upperKernel3 F))` itself lies in `S11Tilde` as its witnessing decomposition, then
the converse holds as well. -/
theorem upperE2_canonical_mem_S11Tilde_iff (F : MatricialSchur 3) :
    (IsRankOneKernel 2 (diagRestrict32 (upperKernel1 F)) ∧
      IsRankOneKernel 2 (diagRestrict32 (upperKernel2 F)) ∧
      IsAnalyticKernel 2 (diagRestrict32 (upperKernel3 F)) ∧
      IsRankOneKernel 2 (defectKernel2
        (fun p q ↦ diagRestrict32 (upperKernel1 F) p q + diagRestrict32 (upperKernel2 F) p q)
        (diagRestrict32 (upperKernel3 F)))) ↔
      (∃ p ∈ unitPolydisc 2, seMapDiag F p ≠ 0) ∧
      (∃ p ∈ unitPolydisc 2, lftGamma3 (F (p 1)) (p 0) (p 0) 0 ≠ 0) ∧
      (∃ p ∈ unitPolydisc 2, lftGamma3 (F (p 1)) (p 0) (p 0) 1 ≠ 0) := by
  have hdef_eq : IsRankOneKernel 2 (defectKernel2
        (fun p q ↦ diagRestrict32 (upperKernel1 F) p q + diagRestrict32 (upperKernel2 F) p q)
        (diagRestrict32 (upperKernel3 F))) ↔
      ∃ p ∈ unitPolydisc 2, seMapDiag F p ≠ 0 := by
    rw [isRankOneKernel_iff_exists_holomorphic_factor]
    constructor
    · rintro ⟨f, ⟨p₀, hp₀, hf0⟩, _, heq⟩
      have h0 := heq p₀ hp₀ p₀ hp₀
      rw [← diagRestrict32_defectKernel, diagRestrict32_def,
        defectKernel_upperKernels_eq F (diagEmbed32_mem hp₀) (diagEmbed32_mem hp₀)] at h0
      refine ⟨p₀, hp₀, fun hse ↦ ?_⟩
      have hse' : seMap F (diagEmbed32 p₀) = 0 := hse
      rw [hse', mul_zero] at h0
      exact mul_ne_zero (by simp [hf0]) hf0 h0.symm
    · intro hne
      refine ⟨seMapDiag F, hne, (seMapDiag F).differentiableOn, fun p hp q hq ↦ ?_⟩
      rw [← diagRestrict32_defectKernel, diagRestrict32_def,
        defectKernel_upperKernels_eq F (diagEmbed32_mem hp) (diagEmbed32_mem hq)]
      rfl
  rw [diagRestrict32_upperKernel1_isRankOne_iff, diagRestrict32_upperKernel2_isRankOne_iff,
    hdef_eq]
  exact ⟨fun ⟨h1, h2, _, hd⟩ ↦ ⟨hd, h1, h2⟩,
    fun ⟨hd, h1, h2⟩ ↦ ⟨h1, h2, (isAnalyticKernel_upperKernel3 F).diagRestrict32, hd⟩⟩

theorem upperE2_mem_S11Tilde_of_ne_zero (F : MatricialSchur 3)
    (hse : ∃ p ∈ unitPolydisc 2, seMapDiag F p ≠ 0)
    (hg1 : ∃ p ∈ unitPolydisc 2, lftGamma3 (F (p 1)) (p 0) (p 0) 0 ≠ 0)
    (hg2 : ∃ p ∈ unitPolydisc 2, lftGamma3 (F (p 1)) (p 0) (p 0) 1 ≠ 0) :
    upperE2 F ∈ S11Tilde := by
  have h := (upperE2_canonical_mem_S11Tilde_iff F).mpr ⟨hse, hg1, hg2⟩
  exact ⟨diagRestrict32 (upperKernel1 F), diagRestrict32 (upperKernel2 F),
    diagRestrict32 (upperKernel3 F), h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩

/-- When the $(1,0)$ and $(2,0)$ entries of $F$ vanish,
$N_F^{(1)} = N_F^{(2)} = 0$ (rank $0$), $N_F^{(3)}(p, q) = \frac{1 - \overline{F_{00}(q_2)}
F_{00}(p_2)}{1 - \bar{q}_2 p_2}$, $K_{(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})}(p, q) =
\overline{F_{00}(q_2)} F_{00}(p_2)$, and `upperE3 F ∈ R1Tilde` whenever $F_{00} \not\equiv 0$. -/
theorem upperE3_of_col_zero (F : MatricialSchur 3)
    (h10 : ∀ w ∈ unitDisc, F w 1 0 = 0) (h20 : ∀ w ∈ unitDisc, F w 2 0 = 0) :
    IsRankZeroKernel 3 (upperKernel1 F) ∧
      IsRankZeroKernel 3 (upperKernel2 F) ∧
      IsAnalyticKernel 3 (upperKernel3 F) ∧
      (∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
        upperKernel3 F p q = (1 - starRingEnd ℂ (q 2) * p 2)⁻¹ *
          (1 - starRingEnd ℂ (F (q 2) 0 0) * F (p 2) 0 0)) ∧
      (∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
        defectKernel (upperKernel1 F) (upperKernel2 F) (upperKernel3 F) p q =
          starRingEnd ℂ (F (q 2) 0 0) * F (p 2) 0 0) ∧
      ((∃ w ∈ unitDisc, F w 0 0 ≠ 0) → upperE3 F ∈ R1Tilde) := by
  have hk1 : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3, upperKernel1 F p q = 0 :=
    fun p hp q _ ↦ by
      simp [upperKernel1, lftGamma3, h10 _ (mem_unitDisc_iff.mpr (hp 2)),
        h20 _ (mem_unitDisc_iff.mpr (hp 2))]
  have hk2 : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3, upperKernel2 F p q = 0 :=
    fun p hp q _ ↦ by
      simp [upperKernel2, lftGamma3, h10 _ (mem_unitDisc_iff.mpr (hp 2)),
        h20 _ (mem_unitDisc_iff.mpr (hp 2))]
  have heta : ∀ p ∈ unitPolydisc 3, lftEta3 (F (p 2)) (p 0) (p 1) = ![1, 0, 0] := fun p hp ↦ by
    simp [lftEta3, lftGamma3, h10 _ (mem_unitDisc_iff.mpr (hp 2)),
      h20 _ (mem_unitDisc_iff.mpr (hp 2))]
  have hk3 : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      upperKernel3 F p q = (1 - starRingEnd ℂ (q 2) * p 2)⁻¹ *
        (1 - starRingEnd ℂ (F (q 2) 0 0) * F (p 2) 0 0) := fun p hp q hq ↦ by
    rw [upperKernel3_def, heta p hp, heta q hq]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def,
      h10 _ (mem_unitDisc_iff.mpr (hp 2)), h20 _ (mem_unitDisc_iff.mpr (hp 2))]
  have hdef : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      defectKernel (upperKernel1 F) (upperKernel2 F) (upperKernel3 F) p q =
        starRingEnd ℂ (F (q 2) 0 0) * F (p 2) 0 0 := fun p hp q hq ↦ by
    have hp_eq : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
    have hq_eq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
    rw [defectKernel_upperKernels_eq F hp hq]
    conv_lhs =>
      rw [hq_eq, hp_eq,
        seMap_eq_neg_topLeft_of_col_zero F (h10 _ (mem_unitDisc_iff.mpr (hq 2)))
          (h20 _ (mem_unitDisc_iff.mpr (hq 2))),
        seMap_eq_neg_topLeft_of_col_zero F (h10 _ (mem_unitDisc_iff.mpr (hp 2)))
          (h20 _ (mem_unitDisc_iff.mpr (hp 2)))]
    simp
  refine ⟨⟨isAnalyticKernel_upperKernel1 F, hk1⟩, ⟨isAnalyticKernel_upperKernel2 F, hk2⟩,
    isAnalyticKernel_upperKernel3 F, hk3, hdef, fun ⟨w, hw, hF00⟩ ↦ ?_⟩
  rw [upperE3_mem_R1Tilde_iff]
  refine ⟨![0, 0, w], fun i ↦ by fin_cases i <;> simp [mem_unitDisc_iff.mp hw], ?_⟩
  rw [seMap_eq_neg_topLeft_of_col_zero F (h10 w hw) (h20 w hw)]
  exact neg_ne_zero.mpr hF00

/-- Diagonal restriction of `upperE3_of_col_zero` onto $\mathbb{D}^2$, including analyticity of
$N_F^{(3)}|_{\mathbb{D}^2}$, the explicit `defectKernel2` identity
$K_{(N_F^{(1)} + N_F^{(2)}, N_F^{(3)})}(p, q) = \overline{F_{00}(q_1)} F_{00}(p_1)$, and
`upperE2 F ∈ S1Tilde` whenever $F_{00} \not\equiv 0$. -/
theorem upperE2_of_col_zero (F : MatricialSchur 3)
    (h10 : ∀ w ∈ unitDisc, F w 1 0 = 0) (h20 : ∀ w ∈ unitDisc, F w 2 0 = 0) :
    IsRankZeroKernel 2 (diagRestrict32 (upperKernel1 F)) ∧
      IsRankZeroKernel 2 (diagRestrict32 (upperKernel2 F)) ∧
      IsAnalyticKernel 2 (diagRestrict32 (upperKernel3 F)) ∧
      (∀ p ∈ unitPolydisc 2, ∀ q ∈ unitPolydisc 2,
        diagRestrict32 (upperKernel3 F) p q = (1 - starRingEnd ℂ (q 1) * p 1)⁻¹ *
          (1 - starRingEnd ℂ (F (q 1) 0 0) * F (p 1) 0 0)) ∧
      (∀ p ∈ unitPolydisc 2, ∀ q ∈ unitPolydisc 2,
        defectKernel2 (upperE2 F).1 (upperE2 F).2 p q =
          starRingEnd ℂ (F (q 1) 0 0) * F (p 1) 0 0) ∧
      ((∃ w ∈ unitDisc, F w 0 0 ≠ 0) → upperE2 F ∈ S1Tilde) := by
  have h3 := upperE3_of_col_zero F h10 h20
  refine ⟨⟨(isAnalyticKernel_upperKernel1 F).diagRestrict32, fun p hp q hq ↦
      h3.1.2 _ (diagEmbed32_mem hp) _ (diagEmbed32_mem hq)⟩,
    ⟨(isAnalyticKernel_upperKernel2 F).diagRestrict32, fun p hp q hq ↦
      h3.2.1.2 _ (diagEmbed32_mem hp) _ (diagEmbed32_mem hq)⟩,
    (isAnalyticKernel_upperKernel3 F).diagRestrict32,
    fun p hp q hq ↦ h3.2.2.2.1 _ (diagEmbed32_mem hp) _ (diagEmbed32_mem hq),
    fun p hp q hq ↦ by
      rw [upperE2_def, ← diagRestrict32_defectKernel, diagRestrict32_def]
      exact h3.2.2.2.2.1 _ (diagEmbed32_mem hp) _ (diagEmbed32_mem hq),
    fun ⟨w, hw, hF00⟩ ↦ upperE2_mem_S1Tilde_of_seMapDiag_ne_zero F
      ⟨![0, w], fun i ↦ by fin_cases i <;> simp [mem_unitDisc_iff.mp hw], by
        have heq : ![![0, w] 0, ![0, w] 0, ![0, w] 1] = ![0, 0, w] := by
          ext i; fin_cases i <;> rfl
        rw [seMapDiag_def, heq, seMap_eq_neg_topLeft_of_col_zero F (h10 w hw) (h20 w hw)]
        exact neg_ne_zero.mpr hF00⟩⟩

end UpperEMap

/-! ### 4. Sharp Counterexamples to Unguarded Rank Claims in Section 3 -/

section Section3Counterexamples

/-- Counterexample matrix $\left(\begin{smallmatrix} 0 & 0 & 0 \\ 1/2 & 0 & 0 \\
0 & 0 & 0 \end{smallmatrix}\right)$ used in `counterexample_prop31_rank_zero_entry`. -/
def constHalf21Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; (1 / 2 : ℂ), 0, 0; 0, 0, 0]

theorem norm_constHalf21Matrix_le_one : ‖constHalf21Matrix‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    constHalf21Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, add_zero, norm_zero, norm_mul,
    Complex.norm_div, norm_one, Complex.norm_ofNat]
  have h0 : 0 ≤ ‖v.ofLp 0‖ ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ‖v.ofLp 1‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖v.ofLp 2‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Constant $3 \times 3$ Schur function with value `constHalf21Matrix`. -/
def constHalf21Schur : MatricialSchur 3 where
  toFun := fun _ ↦ constHalf21Matrix
  differentiableOn' := differentiableOn_const _
  norm_le_one' := fun _ _ ↦ norm_constHalf21Matrix_le_one

/-- Counterexample matrix $\left(\begin{smallmatrix} 0 & 0 & 0 \\ 1/2 & 0 & 0 \\
1/2 & 0 & 0 \end{smallmatrix}\right)$ used in `counterexample_prop31_zero_seMap`. -/
def constHalf2131Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; (1 / 2 : ℂ), 0, 0; (1 / 2 : ℂ), 0, 0]

theorem norm_constHalf2131Matrix_le_one : ‖constHalf2131Matrix‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    constHalf2131Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, add_zero, norm_zero, norm_mul,
    Complex.norm_div, norm_one, Complex.norm_ofNat]
  have h0 : 0 ≤ ‖v.ofLp 0‖ ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ‖v.ofLp 1‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖v.ofLp 2‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Constant $3 \times 3$ Schur function with value `constHalf2131Matrix`. -/
def constHalf2131Schur : MatricialSchur 3 where
  toFun := fun _ ↦ constHalf2131Matrix
  differentiableOn' := differentiableOn_const _
  norm_le_one' := fun _ _ ↦ norm_constHalf2131Matrix_le_one

/-- Identically zero $3 \times 3$ Schur function. -/
def zeroMatricialSchur3 : MatricialSchur 3 where
  toFun := fun _ ↦ 0
  differentiableOn' := differentiableOn_const 0
  norm_le_one' := fun _ _ ↦ by simp

private lemma not_mem_S1Tilde_of_seMap_zero (F : MatricialSchur 3)
    (hse : ∀ p ∈ unitPolydisc 3, seMap F p = 0) : upperE2 F ∉ S1Tilde := by
  rw [mem_S1Tilde_iff]
  rintro ⟨N₁, N₂, N₃, _, _, _, hK, hEq⟩
  have hEq1 : (fun p q ↦ N₁ p q + N₂ p q) =
      fun p q ↦ diagRestrict32 (upperKernel1 F) p q +
        diagRestrict32 (upperKernel2 F) p q := congrArg Prod.fst hEq.symm
  have hEq2 : N₃ = diagRestrict32 (upperKernel3 F) := congrArg Prod.snd hEq.symm
  have hK0 : IsRankZeroKernel 2 (defectKernel2 (fun p q ↦ N₁ p q + N₂ p q) N₃) := by
    refine ⟨hK.isAnalyticKernel, fun p hp q hq ↦ ?_⟩
    rw [hEq1, hEq2, ← diagRestrict32_defectKernel, diagRestrict32_def,
      defectKernel_upperKernels_eq F (diagEmbed32_mem hp) (diagEmbed32_mem hq),
      hse _ (diagEmbed32_mem hp), hse _ (diagEmbed32_mem hq), mul_zero]
  exact hK.not_isRankZeroKernel hK0

/-- Counterexample to the unguarded rank claims on the image of `upperE3` and `upperE2`:
for the constant Schur matrix $F(\lambda) \equiv \left(\begin{smallmatrix} 0 & 0 & 0 \\
1/2 & 0 & 0 \\ 0 & 0 & 0 \end{smallmatrix}\right) \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$,
the $(2,1)$-entry is nonzero yet both $N_F^{(2)}$ on $\mathbb{D}^3$ and its diagonal restriction
$N_F^{(2)}|_{\mathbb{D}^2}$ have rank $0$ (not $1$), and $K_{(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})}
\equiv 0$, so `upperE3 F ∉ R1Tilde` and `upperE2 F ∉ S1Tilde`. -/
theorem counterexample_prop31_rank_zero_entry :
    constHalf21Schur 0 1 0 ≠ 0 ∧
      IsRankZeroKernel 3 (upperKernel2 constHalf21Schur) ∧
      ¬ IsRankOneKernel 3 (upperKernel2 constHalf21Schur) ∧
      IsRankZeroKernel 2 (diagRestrict32 (upperKernel2 constHalf21Schur)) ∧
      ¬ IsRankOneKernel 2 (diagRestrict32 (upperKernel2 constHalf21Schur)) ∧
      upperE3 constHalf21Schur ∉ R1Tilde ∧
      upperE2 constHalf21Schur ∉ S1Tilde := by
  have h21 : constHalf21Schur 0 1 0 ≠ 0 := by simp [constHalf21Schur, constHalf21Matrix]
  have hr2 : IsRankZeroKernel 3 (upperKernel2 constHalf21Schur) :=
    ⟨isAnalyticKernel_upperKernel2 _, fun p _ q _ ↦ by
      simp [upperKernel2, lftGamma3, constHalf21Schur, constHalf21Matrix]⟩
  have hr2_d2 : IsRankZeroKernel 2 (diagRestrict32 (upperKernel2 constHalf21Schur)) :=
    ⟨(isAnalyticKernel_upperKernel2 constHalf21Schur).diagRestrict32, fun p hp q hq ↦
      hr2.2 _ (diagEmbed32_mem hp) _ (diagEmbed32_mem hq)⟩
  have hse : ∀ p ∈ unitPolydisc 3, seMap constHalf21Schur p = 0 := fun p _ ↦ by
    simp [seMap, lftValue3, constHalf21Schur, constHalf21Matrix]
  have hnot_R1 : upperE3 constHalf21Schur ∉ R1Tilde := by
    rw [upperE3_mem_R1Tilde_iff]; rintro ⟨p, hp, hne⟩; exact hne (hse p hp)
  exact ⟨h21, hr2, fun h1 ↦ h1.not_isRankZeroKernel hr2, hr2_d2,
    fun h1 ↦ h1.not_isRankZeroKernel hr2_d2, hnot_R1,
    not_mem_S1Tilde_of_seMap_zero constHalf21Schur hse⟩

/-- Second counterexample to the unguarded rank claims on `upperE3` and `upperE2`: even when both
$N_F^{(1)}$ and $N_F^{(2)}$ have rank $1$ (with $F_{21} \equiv 1/2$ and $F_{31} \equiv 1/2$),
vanishing of the first row ($F_{11} = F_{12} = F_{13} = 0$) forces $SE(F) \equiv 0$, hence
`upperE3 F ∉ R1Tilde`, `upperE3 F ∉ R11Tilde`, and `upperE2 F ∉ S1Tilde`. -/
theorem counterexample_prop31_zero_seMap :
    IsRankOneKernel 3 (upperKernel1 constHalf2131Schur) ∧
      IsRankOneKernel 3 (upperKernel2 constHalf2131Schur) ∧
      upperE3 constHalf2131Schur ∉ R1Tilde ∧
      upperE3 constHalf2131Schur ∉ R11Tilde ∧
      upperE2 constHalf2131Schur ∉ S1Tilde := by
  have hr1 : IsRankOneKernel 3 (upperKernel1 constHalf2131Schur) := by
    rw [upperKernel1_isRankOne_iff]
    refine ⟨0, zero_mem_unitPolydisc 3, ?_⟩
    simp [lftGamma3, lftDenominator3_eq, constHalf2131Schur, constHalf2131Matrix]
  have hr2 : IsRankOneKernel 3 (upperKernel2 constHalf2131Schur) := by
    rw [upperKernel2_isRankOne_iff]
    refine ⟨0, zero_mem_unitPolydisc 3, ?_⟩
    simp [lftGamma3, lftDenominator3_eq, constHalf2131Schur, constHalf2131Matrix]
  have hse : ∀ p ∈ unitPolydisc 3, seMap constHalf2131Schur p = 0 := fun p _ ↦ by
    simp [seMap, lftValue3, constHalf2131Schur, constHalf2131Matrix]
  have hnot_R1 : upperE3 constHalf2131Schur ∉ R1Tilde := by
    rw [upperE3_mem_R1Tilde_iff]; rintro ⟨p, hp, hne⟩; exact hne (hse p hp)
  exact ⟨hr1, hr2, hnot_R1, fun h11 ↦ hnot_R1 h11.1,
    not_mem_S1Tilde_of_seMap_zero constHalf2131Schur hse⟩

/-- Counterexample to the unguarded rank-$1$ claim when $(F_{21}, F_{31})^T = \mathbf{0}$:
for $F \equiv 0$, $(F_{21}, F_{31})^T = \mathbf{0}$ yet $K_{(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})}
\equiv 0$ has rank $0$ (not $1$), so `upperE3 0 ∉ R1Tilde` and `upperE2 0 ∉ S1Tilde`. -/
theorem counterexample_prop33_zero_matrix :
    (∀ w ∈ unitDisc, zeroMatricialSchur3 w 1 0 = 0 ∧ zeroMatricialSchur3 w 2 0 = 0) ∧
      upperE3 zeroMatricialSchur3 ∉ R1Tilde ∧
      upperE2 zeroMatricialSchur3 ∉ S1Tilde := by
  have hse : ∀ p ∈ unitPolydisc 3, seMap zeroMatricialSchur3 p = 0 := fun p _ ↦ by
    simp [seMap, lftValue3, lftGamma3, zeroMatricialSchur3]
  refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, ?_, not_mem_S1Tilde_of_seMap_zero zeroMatricialSchur3 hse⟩
  rw [upperE3_mem_R1Tilde_iff]; rintro ⟨p, hp, hne⟩; exact hne (hse p hp)

end Section3Counterexamples

end Papers.arxiv_2511_01648
