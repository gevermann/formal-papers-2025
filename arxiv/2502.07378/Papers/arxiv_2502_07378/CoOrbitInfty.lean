module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolas Hauschka, Peter Balazs, Lukas
   Köhldorfer, "Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$",
   arXiv:2502.07378, https://arxiv.org/abs/2502.07378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07378.Preliminaries
public import Papers.arxiv_2502_07378.Frames

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Distribution Co-orbit Spaces $\mathcal{H}^{\infty}_w$ and Completeness

Formalizes Section 3 (`SAMPTA.tex`, lines 247–510) of Hauschka, Balazs, and Köhldorfer,
*Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$* (`arXiv:2502.07378`):

- **Standing assumptions and test space $\mathcal{H}^{00}$ (`SAMPTA.tex`, lines 249–260)**:
  Given a dual frame pair $(\psi, \tilde{\psi})$ (`IsDualFrame ψ dual`) and a positive weight $w$
  such that the cross Gram matrix $G_{\tilde{\psi}, \psi}$ defines a bounded operator on
  $\ell_w^\infty$ (`HasBoundedCrossGram dual ψ w`), we define the test space
  $\mathcal{H}^{00} = \mathrm{span}_{\mathbb{C}}\{\tilde{\psi}_k : k \in X\}$, prove its
  norm-density in $\mathcal{H}$, establish the dual pair $(\mathcal{H}, \mathcal{H}^{00})$, and
  construct a countable Hamel basis of $\mathcal{H}^{00}$ (yielding metrizability of
  $\sigma(\mathcal{H}, \mathcal{H}^{00})$ and its completion $\overline{\mathcal{H}}$).
- **Distribution co-orbit space $\mathcal{H}_w^\infty$ and coefficient operator (Definition 3.1,
  Proposition 3.2, Corollary 3.3, Proposition 3.4, Theorem 3.5)**: We define
  $\mathcal{H}_w^\infty \subseteq \overline{\mathcal{H}}$, construct the injective linear
  coefficient operator $C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to \ell_w^\infty$, equip
  $\mathcal{H}_w^\infty$ with the induced norm $\|f\|_{\mathcal{H}_w^\infty} =
  \|C_{\tilde{\psi}} f\|_{\ell_w^\infty}$, show every $f \in \mathcal{H}_w^\infty$ is the
  $\sigma(\mathcal{H}_w^\infty, \mathcal{H}^{00})$-limit of a norm-bounded sequence in
  $\mathcal{H}_w^\infty \cap \mathcal{H}$, and prove that norm convergence implies
  $\sigma(\mathcal{H}_w^\infty, \mathcal{H}^{00})$-convergence.
- **Completeness of $\mathcal{H}_w^\infty$ (Lemma 3.7, Lemma 3.8, Theorem 3.9, Lemma 3.10,
  Theorem 3.11, Theorem 3.12)**: We show $\psi_l \in \mathcal{H}_w^\infty$ for every $l \in X$,
  establish $\ell^1$-domination for cross-Gram sums, prove that $G_{\tilde{\psi}, \psi}$ restricts
  to the identity on $\mathrm{ran}(C_{\tilde{\psi}})$ and conversely every fixed point of
  $G_{\tilde{\psi}, \psi}$ lies in $\mathrm{ran}(C_{\tilde{\psi}})$, deduce the linear
  isometric isomorphism $\mathcal{H}_w^\infty \simeq_{\mathrm{li}} \{\alpha \in \ell_w^\infty :
  G_{\tilde{\psi}, \psi} \alpha = \alpha\}$, and conclude that $\mathcal{H}_w^\infty$ is a
  Banach space.

## Main declarations

- `HasBoundedCrossGram`, `H00`, `dense_H00`, `dualPairForm`, `sesqDualPair_dualPairForm`,
  `exists_countable_basis_H00`
- `HBar`, `toHBar`, `CoOrbitInfty`, `coOrbitSesqForm`, `coOrbitSesqForm_nondegenerate_left`
- `coeffOp`, `coeffOp_injective`, `coeffOpIsometry` (Definition 3.1, Proposition 3.2,
  Corollary 3.3)
- `exists_normBounded_weakStar_tendsto` (Proposition 3.4)
- `tendsto_weakStar_of_tendsto_norm` (Theorem 3.5)
- `frameToCoOrbitInfty` (Lemma 3.7), `summable_dominator_inner_prod` (Lemma 3.8),
  `crossGram_comp_coeffOp` (Theorem 3.9), `mem_range_coeffOp_of_crossGram_fixed` (Lemma 3.10),
  `coeffOpEquivFixed` (Theorem 3.11), `isClosed_fixedSubmodule`,
  `completeSpace_coOrbitInfty` (Theorem 3.12)

## Source correspondence

- `SAMPTA.tex` (Section 3, lines 247–510): all declarations above,
  corresponding to labels `\label{normbounded}`, and `\label{isom}`.
-/

@[expose] public section

open Filter Set Topology UniformSpace InnerProductSpace
open scoped ENNReal NNReal InnerProduct ComplexConjugate

noncomputable section

namespace Papers.arxiv_2502_07378

/-! ### Standing assumption (2): Boundedness of the cross Gram operator on $\ell_w^\infty$ -/

section BoundedCrossGram

variable {X ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Standing assumption (2) (`SAMPTA.tex`, line 252): the cross Gram matrix
$(G_{\tilde{\psi}, \psi})_{k, l} = \langle \psi_l, \tilde{\psi}_k \rangle$ defines a bounded
linear operator on $\ell_w^\infty$. -/
structure HasBoundedCrossGram (dual ψ : X → ℋ) (w : X → ℝ) [IsPosWeight w] where
  /-- The bounded linear operator $G_{\tilde{\psi}, \psi} : \ell_w^\infty \to \ell_w^\infty$. -/
  op : WeightedLInfty w →L[ℂ] WeightedLInfty w
  /-- Summability of each row sum $\sum_{l \in X} \langle \psi_l, \tilde{\psi}_k \rangle \alpha_l$
  for every $\alpha \in \ell_w^\infty$ and $k \in X$. -/
  summable_mul : ∀ (α : WeightedLInfty w) (k : X),
    Summable (fun l : X ↦ crossGramEntry dual ψ k l * α.val l)
  /-- Matrix-vector representation $(G_{\tilde{\psi}, \psi} \alpha)_k =
  \sum_{l \in X} \langle \psi_l, \tilde{\psi}_k \rangle \alpha_l$. -/
  op_apply : ∀ (α : WeightedLInfty w) (k : X),
    (op α).val k = ∑' l : X, crossGramEntry dual ψ k l * α.val l

@[ext]
theorem HasBoundedCrossGram.ext {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    {h₁ h₂ : HasBoundedCrossGram dual ψ w} : h₁ = h₂ := by
  cases h₁ with
  | mk op₁ s₁ a₁ =>
    cases h₂ with
    | mk op₂ s₂ a₂ =>
      have hop : op₁ = op₂ := by
        ext α k
        rw [a₁ α k, a₂ α k]
      subst hop
      rfl

private lemma finset_row_inv_bound {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (k : X) (s : Finset X) :
    s.sum (fun l : X ↦ ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹) ≤ ‖hgram.op‖ * (w k)⁻¹ := by
  classical
  let αs : WeightedLInfty w :=
    weightedLInftyOfBound
      (fun l : X ↦
        if l ∈ s then
          ((w l)⁻¹ : ℝ) * (starRingEnd ℂ (crossGramEntry dual ψ k l) /
            (‖crossGramEntry dual ψ k l‖ : ℂ))
        else 0)
      (C := 1)
      (fun l ↦ by
        by_cases hl : l ∈ s
        · simp only [hl, ↓reduceIte]
          have hw := IsPosWeight.pos (w := w) l
          by_cases hg : crossGramEntry dual ψ k l = 0
          · simp only [hg, map_zero, zero_div, mul_zero, norm_zero, zero_mul, zero_le_one]
          · have hunit : ‖starRingEnd ℂ (crossGramEntry dual ψ k l) /
                (‖crossGramEntry dual ψ k l‖ : ℂ)‖ = 1 := by
              rw [norm_div, RCLike.norm_conj, Complex.norm_real,
                Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hg)]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
              hunit, mul_one, inv_mul_cancel₀ hw.ne']
        · simp [hl])
  have hαs_norm : ‖αs‖ ≤ 1 := norm_weightedLInftyOfBound_le _ zero_le_one _
  have hterm : ∀ l : X, crossGramEntry dual ψ k l * αs.val l =
      if l ∈ s then ((‖crossGramEntry dual ψ k l‖ * (w l)⁻¹ : ℝ) : ℂ) else 0 := by
    intro l
    by_cases hl : l ∈ s
    · simp only [αs, weightedLInftyOfBound_apply, hl, ↓reduceIte]
      set z : ℂ := crossGramEntry dual ψ k l
      by_cases hz : z = 0
      · simp [hz]
      · have hznorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        calc
          z * (((w l)⁻¹ : ℝ) * (starRingEnd ℂ z / (‖z‖ : ℂ)))
              = ((w l)⁻¹ : ℝ) * ((z * starRingEnd ℂ z) / (‖z‖ : ℂ)) := by ring
          _ = ((w l)⁻¹ : ℝ) * (((‖z‖ : ℂ) ^ 2) / (‖z‖ : ℂ)) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          _ = ((w l)⁻¹ : ℝ) * (‖z‖ : ℂ) := by
              rw [sq, mul_div_cancel_right₀ _ hznorm]
          _ = ((‖z‖ * (w l)⁻¹ : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, mul_comm]
    · simp [αs, weightedLInftyOfBound_apply, hl]
  have hop_eq : (hgram.op αs).val k =
      ((s.sum (fun l : X ↦ ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹) : ℝ) : ℂ) := by
    rw [hgram.op_apply αs k]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := s) (fun l hl ↦ by simp [hl])]
    push_cast
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp [hl]
  have hnorm_eq : s.sum (fun l : X ↦ ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹) =
      ‖(hgram.op αs).val k‖ := by
    rw [hop_eq, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun l _ ↦
      mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (IsPosWeight.pos l).le)
  calc
    s.sum (fun l : X ↦ ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹)
        = ‖(hgram.op αs).val k‖ := hnorm_eq
    _ ≤ ‖hgram.op αs‖ * (w k)⁻¹ := norm_apply_le_norm_mul_inv (hgram.op αs) k
    _ ≤ (‖hgram.op‖ * ‖αs‖) * (w k)⁻¹ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm hgram.op αs)
          (inv_nonneg.mpr (IsPosWeight.pos k).le)
    _ ≤ (‖hgram.op‖ * 1) * (w k)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hαs_norm (norm_nonneg hgram.op))
          (inv_nonneg.mpr (IsPosWeight.pos k).le)
    _ = ‖hgram.op‖ * (w k)⁻¹ := by ring

/-- Summability of the weighted cross-Gram row `(‖⟨ψ_l, ψ̃_k⟩‖ w(l)⁻¹)_{l ∈ X}`
(`SAMPTA.tex`, lines 416–420). -/
theorem HasBoundedCrossGram.summable_row_inv {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (k : X) :
    Summable (fun l : X ↦ ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹) :=
  summable_of_sum_le
    (fun l ↦ mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (IsPosWeight.pos l).le))
    (finset_row_inv_bound hgram k)

/-- Row-sum operator norm estimate
$\sum_{l \in X} |\langle \psi_l, \tilde{\psi}_k \rangle| w(l)^{-1} \le
\|G_{\tilde{\psi}, \psi}\|_{\mathcal{B}(\ell_w^\infty)} w(k)^{-1}$ (`SAMPTA.tex`, line 419). -/
theorem HasBoundedCrossGram.tsum_row_inv_le {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (k : X) :
    ∑' l : X, ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹ ≤ ‖hgram.op‖ * (w k)⁻¹ :=
  (hgram.summable_row_inv k).tsum_le_of_sum_le (finset_row_inv_bound hgram k)

end BoundedCrossGram

/-! ### Test space $\mathcal{H}^{00}$ and dual pair $(\mathcal{H}, \mathcal{H}^{00})$ -/

section TestSpace

variable {X ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- The test space $\mathcal{H}^{00} := \mathrm{span}_{\mathbb{C}}(\tilde{\psi}_k)_{k \in X}$
(`SAMPTA.tex`, line 258). -/
def H00 (dual : X → ℋ) : Submodule ℂ ℋ :=
  Submodule.span ℂ (Set.range dual)

/-- View the $k$-th dual frame vector $\tilde{\psi}_k$ as an element of $\mathcal{H}^{00}$. -/
def dualBasisVec (dual : X → ℋ) (k : X) : H00 dual :=
  ⟨dual k, Submodule.subset_span ⟨k, rfl⟩⟩

@[simp]
theorem coe_dualBasisVec (dual : X → ℋ) (k : X) :
    (dualBasisVec dual k : ℋ) = dual k := rfl

/-- Characterization of $\mathcal{H}^{00}$ as finite linear combinations of $(\tilde{\psi}_k)$
(`SAMPTA.tex`, line 258: $\mathcal{H}^{00} = D_{\tilde{\psi}}(c_{00})$). -/
theorem mem_H00_iff_exists_finsupp (dual : X → ℋ) (v : ℋ) :
    v ∈ H00 dual ↔ ∃ c : X →₀ ℂ, v = c.sum fun k a ↦ a • dual k := by
  rw [H00, Finsupp.mem_span_range_iff_exists_finsupp]
  exact exists_congr fun c ↦ eq_comm

/-- Norm-density of $\mathcal{H}^{00}$ in $\mathcal{H}$ when $\tilde{\psi}$ is a frame
(`SAMPTA.tex`, line 258). -/
theorem dense_H00 [CompleteSpace ℋ] {dual : X → ℋ} (hdual : IsFrame dual) :
    Dense (H00 dual : Set ℋ) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  rw [Submodule.mem_orthogonal] at hf
  obtain ⟨A, B, hA, _, hbounds⟩ := hdual.exists_bounds
  have hzero : ∀ k : X, ⟪dual k, f⟫_ℂ = 0 := fun k ↦
    hf (dual k) (Submodule.subset_span ⟨k, rfl⟩)
  have hle : A * ‖f‖ ^ 2 ≤ 0 := by
    calc
      A * ‖f‖ ^ 2 ≤ ∑' k : X, ‖⟪dual k, f⟫_ℂ‖ ^ 2 := (hbounds f).1
      _ = 0 := by simp [hzero]
  have hnorm0 : ‖f‖ = 0 := by
    have hsq0 : ‖f‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hA
    have hsq_eq : ‖f‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_eq
  rw [Submodule.mem_bot]
  exact norm_eq_zero.mp hnorm0

/-- The restricted sesquilinear form $\langle \cdot, \cdot \rangle$ on
$\mathcal{H} \times \mathcal{H}^{00}$, linear in the first slot and conjugate-linear in the
second (`SAMPTA.tex`, line 258). -/
def dualPairForm (dual : X → ℋ) : ℋ →ₗ[ℂ] H00 dual →ₗ⋆[ℂ] ℂ where
  toFun f :=
    { toFun := fun v ↦ ⟪(v : ℋ), f⟫_ℂ
      map_add' := fun u v ↦ by simp [inner_add_left]
      map_smul' := fun c v ↦ by simp [inner_smul_left] }
  map_add' f g := by
    ext v
    exact inner_add_right (v : ℋ) f g
  map_smul' c f := by
    ext v
    exact inner_smul_right (v : ℋ) f c

@[simp]
theorem dualPairForm_apply (dual : X → ℋ) (f : ℋ) (v : H00 dual) :
    dualPairForm dual f v = ⟪(v : ℋ), f⟫_ℂ := rfl

/-- $(\mathcal{H}, \mathcal{H}^{00})$ is a dual pair with respect to `dualPairForm dual`
(`SAMPTA.tex`, line 258). -/
theorem sesqDualPair_dualPairForm {dual : X → ℋ} (hdual : IsFrame dual) :
    SesqDualPair (dualPairForm dual) := by
  refine ⟨fun f hf ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨A, _, hA, _, hbounds⟩ := hdual.exists_bounds
    have hzero : ∀ k : X, ⟪dual k, f⟫_ℂ = 0 := fun k ↦ hf (dualBasisVec dual k)
    have hle : A * ‖f‖ ^ 2 ≤ 0 := by
      calc
        A * ‖f‖ ^ 2 ≤ ∑' k : X, ‖⟪dual k, f⟫_ℂ‖ ^ 2 := (hbounds f).1
        _ = 0 := by simp [hzero]
    have hsq0 : ‖f‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hA
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  · have h0 := hv (v : ℋ)
    rw [dualPairForm_apply, inner_self_eq_zero] at h0
    exact Subtype.ext h0

/-- Existence of a countable Hamel basis of $\mathcal{H}^{00}$ when $X$ is countable
(repaired statement for `SAMPTA.tex`, line 258). -/
theorem exists_countable_basis_H00 [Countable X] (dual : X → ℋ) :
    ∃ (s : Set ℋ), Countable s ∧ Nonempty (Module.Basis s ℂ (H00 dual)) := by
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent ℂ (Set.range dual)
  have hs_count : Countable s := (Set.countable_range dual).mono hs_sub
  have hsub_eq : Submodule.span ℂ (Set.range (Subtype.val : s → ℋ)) = H00 dual := by
    rw [Subtype.range_coe]
    exact hs_span
  exact ⟨s, hs_count, ⟨(Module.Basis.span hs_lin).map (LinearEquiv.ofEq _ _ hsub_eq)⟩⟩

end TestSpace

/-! ### Distribution co-orbit space $\mathcal{H}_w^\infty$ and the coefficient operator -/

section CoOrbitSpace

variable {X ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- The completion $\overline{\mathcal{H}}$ of $\mathcal{H}$ with respect to the
$\sigma(\mathcal{H}, \mathcal{H}^{00})$-topology (`SAMPTA.tex`, line 258). -/
abbrev HBar (dual : X → ℋ) :=
  WeakSigmaCompletion (dualPairForm dual)

/-- Canonical linear embedding $\mathcal{H} \to \overline{\mathcal{H}}$. -/
def toHBar (dual : X → ℋ) : ℋ →ₗ[ℂ] HBar dual where
  toFun f := (WeakSigma.equiv (dualPairForm dual) f : HBar dual)
  map_add' f g :=
    @UniformSpace.Completion.coe_add (WeakSigma (dualPairForm dual)) _ _
      (WeakSigma.instIsUniformAddGroup (dualPairForm dual))
      (WeakSigma.equiv (dualPairForm dual) f) (WeakSigma.equiv (dualPairForm dual) g)
  map_smul' c f :=
    @UniformSpace.Completion.coe_smul ℂ (WeakSigma (dualPairForm dual)) _ _
      (WeakSigma.instUniformContinuousConstSMul (dualPairForm dual))
      c (WeakSigma.equiv (dualPairForm dual) f)

theorem extSesqForm_toHBar (dual : X → ℋ) (f : ℋ) (v : H00 dual) :
    extSesqForm (dualPairForm dual) (toHBar dual f) v = ⟪(v : ℋ), f⟫_ℂ :=
  extSesqForm_coe (dualPairForm dual) (WeakSigma.equiv (dualPairForm dual) f) v

/-- The $\mathbb{C}$-linear submodule of $\overline{\mathcal{H}}$ defining
$\mathcal{H}_w^\infty$ (`SAMPTA.tex`, lines 258–260). -/
def coOrbitInftySubmodule (dual : X → ℋ) (w : X → ℝ) : Submodule ℂ (HBar dual) where
  carrier := {f : HBar dual | ∃ (seq : ℕ → ℋ),
    Tendsto (fun n ↦ toHBar dual (seq n)) atTop (𝓝 f) ∧
    ∃ C : ℝ, ∀ (n : ℕ) (k : X), ‖⟪dual k, seq n⟫_ℂ‖ * w k ≤ C}
  zero_mem' := by
    rw [mem_ofPred_eq]
    refine ⟨fun _ ↦ 0, ?_, 0, fun _ _ ↦ by simp⟩
    have h0 : (fun _ : ℕ ↦ toHBar dual 0) = fun _ ↦ (0 : HBar dual) := by
      ext n
      exact map_zero (toHBar dual)
    rw [h0]
    exact tendsto_const_nhds
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq] at hf hg ⊢
    obtain ⟨seqf, hlimf, Cf, hCf⟩ := hf
    obtain ⟨seqg, hlimg, Cg, hCg⟩ := hg
    refine ⟨fun n ↦ seqf n + seqg n, ?_, max 0 Cf + max 0 Cg, fun n k ↦ ?_⟩
    · have hadd : (fun n ↦ toHBar dual (seqf n + seqg n)) =
          (fun n ↦ toHBar dual (seqf n) + toHBar dual (seqg n)) := by
        ext n
        exact map_add (toHBar dual) (seqf n) (seqg n)
      rw [hadd]
      exact hlimf.add hlimg
    · by_cases hw : 0 ≤ w k
      · calc
          ‖⟪dual k, seqf n + seqg n⟫_ℂ‖ * w k
              = ‖⟪dual k, seqf n⟫_ℂ + ⟪dual k, seqg n⟫_ℂ‖ * w k := by rw [inner_add_right]
          _ ≤ (‖⟪dual k, seqf n⟫_ℂ‖ + ‖⟪dual k, seqg n⟫_ℂ‖) * w k :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) hw
          _ = ‖⟪dual k, seqf n⟫_ℂ‖ * w k + ‖⟪dual k, seqg n⟫_ℂ‖ * w k := add_mul _ _ _
          _ ≤ Cf + Cg := add_le_add (hCf n k) (hCg n k)
          _ ≤ max 0 Cf + max 0 Cg := add_le_add (le_max_right _ _) (le_max_right _ _)
      · push Not at hw
        calc
          ‖⟪dual k, seqf n + seqg n⟫_ℂ‖ * w k ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hw.le
          _ ≤ max 0 Cf + max 0 Cg :=
            add_nonneg (le_max_left _ _) (le_max_left _ _)
  smul_mem' c {f} hf := by
    rw [mem_ofPred_eq] at hf ⊢
    obtain ⟨seq, hlim, C, hC⟩ := hf
    refine ⟨fun n ↦ c • seq n, ?_, ‖c‖ * max 0 C, fun n k ↦ ?_⟩
    · have hsmul : (fun n ↦ toHBar dual (c • seq n)) =
          (fun n ↦ c • toHBar dual (seq n)) := by
        ext n
        exact map_smul (toHBar dual) c (seq n)
      rw [hsmul]
      exact hlim.const_smul c
    · by_cases hw : 0 ≤ w k
      · calc
          ‖⟪dual k, c • seq n⟫_ℂ‖ * w k
              = (‖c‖ * ‖⟪dual k, seq n⟫_ℂ‖) * w k := by rw [inner_smul_right, norm_mul]
          _ = ‖c‖ * (‖⟪dual k, seq n⟫_ℂ‖ * w k) := by ring
          _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC n k) (norm_nonneg c)
          _ ≤ ‖c‖ * max 0 C := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg c)
      · push Not at hw
        calc
          ‖⟪dual k, c • seq n⟫_ℂ‖ * w k ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hw.le
          _ ≤ ‖c‖ * max 0 C := mul_nonneg (norm_nonneg _) (le_max_left _ _)

/-- The distribution co-orbit space $\mathcal{H}_w^\infty$ (`SAMPTA.tex`, line 258). -/
@[ext]
structure CoOrbitInfty (dual : X → ℋ) (w : X → ℝ) where
  /-- The underlying distribution in $\overline{\mathcal{H}}$. -/
  val : HBar dual
  /-- Approximability by a sequence in $\mathcal{H}$ with uniformly $w$-bounded dual frame
  coefficients. -/
  mem : val ∈ coOrbitInftySubmodule dual w

instance instZeroCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : Zero (CoOrbitInfty dual w) :=
  ⟨⟨0, (coOrbitInftySubmodule dual w).zero_mem⟩⟩

instance instAddCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : Add (CoOrbitInfty dual w) :=
  ⟨fun f g ↦ ⟨f.val + g.val, (coOrbitInftySubmodule dual w).add_mem f.mem g.mem⟩⟩

instance instNegCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : Neg (CoOrbitInfty dual w) :=
  ⟨fun f ↦ ⟨-f.val, (coOrbitInftySubmodule dual w).neg_mem f.mem⟩⟩

instance instSubCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : Sub (CoOrbitInfty dual w) :=
  ⟨fun f g ↦ ⟨f.val - g.val, (coOrbitInftySubmodule dual w).sub_mem f.mem g.mem⟩⟩

instance instSMulComplexCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : SMul ℂ (CoOrbitInfty dual w) :=
  ⟨fun c f ↦ ⟨c • f.val, (coOrbitInftySubmodule dual w).smul_mem c f.mem⟩⟩

instance instSMulNatCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : SMul ℕ (CoOrbitInfty dual w) :=
  ⟨fun n f ↦ ⟨n • f.val, (coOrbitInftySubmodule dual w).nsmul_mem f.mem n⟩⟩

instance instSMulIntCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) : SMul ℤ (CoOrbitInfty dual w) :=
  ⟨fun z f ↦ ⟨z • f.val, (coOrbitInftySubmodule dual w).toAddSubgroup.zsmul_mem f.mem z⟩⟩

@[simp] theorem CoOrbitInfty.val_zero (dual : X → ℋ) (w : X → ℝ) :
    (0 : CoOrbitInfty dual w).val = 0 := rfl
@[simp] theorem CoOrbitInfty.val_add {dual : X → ℋ} {w : X → ℝ} (f g : CoOrbitInfty dual w) :
    (f + g).val = f.val + g.val := rfl
@[simp] theorem CoOrbitInfty.val_neg {dual : X → ℋ} {w : X → ℝ} (f : CoOrbitInfty dual w) :
    (-f).val = -f.val := rfl
@[simp] theorem CoOrbitInfty.val_sub {dual : X → ℋ} {w : X → ℝ} (f g : CoOrbitInfty dual w) :
    (f - g).val = f.val - g.val := rfl
@[simp] theorem CoOrbitInfty.val_smul {dual : X → ℋ} {w : X → ℝ}
    (c : ℂ) (f : CoOrbitInfty dual w) :
    (c • f).val = c • f.val := rfl

instance instAddCommGroupCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) :
    AddCommGroup (CoOrbitInfty dual w) where
  add_assoc a b c := CoOrbitInfty.ext (add_assoc a.val b.val c.val)
  zero_add a := CoOrbitInfty.ext (zero_add a.val)
  add_zero a := CoOrbitInfty.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := CoOrbitInfty.ext (zero_nsmul a.val)
  nsmul_succ n a := CoOrbitInfty.ext (succ_nsmul a.val n)
  zsmul z a := z • a
  zsmul_zero' a := CoOrbitInfty.ext (zero_zsmul a.val)
  zsmul_succ' n a := CoOrbitInfty.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := CoOrbitInfty.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := CoOrbitInfty.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := CoOrbitInfty.ext (neg_add_cancel a.val)
  add_comm a b := CoOrbitInfty.ext (add_comm a.val b.val)

instance instModuleComplexCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) :
    Module ℂ (CoOrbitInfty dual w) where
  one_smul a := CoOrbitInfty.ext (one_smul ℂ a.val)
  mul_smul c d a := CoOrbitInfty.ext (mul_smul c d a.val)
  smul_zero c := CoOrbitInfty.ext (smul_zero c)
  smul_add c a b := CoOrbitInfty.ext (smul_add c a.val b.val)
  add_smul c d a := CoOrbitInfty.ext (add_smul c d a.val)
  zero_smul a := CoOrbitInfty.ext (zero_smul ℂ a.val)

/-- The restricted sesquilinear form $\langle \cdot, \cdot \rangle_{\mathcal{H}_w^\infty,
\mathcal{H}^{00}}$ on $\mathcal{H}_w^\infty \times \mathcal{H}^{00}$ (`SAMPTA.tex`, line 260). -/
def coOrbitSesqForm (dual : X → ℋ) (w : X → ℝ) :
    CoOrbitInfty dual w →ₗ[ℂ] H00 dual →ₗ⋆[ℂ] ℂ where
  toFun f := extSesqForm (dualPairForm dual) f.val
  map_add' f g := map_add (extSesqForm (dualPairForm dual)) f.val g.val
  map_smul' c f := map_smul (extSesqForm (dualPairForm dual)) c f.val

@[simp]
theorem coOrbitSesqForm_apply (dual : X → ℋ) (w : X → ℝ)
    (f : CoOrbitInfty dual w) (v : H00 dual) :
    coOrbitSesqForm dual w f v = extSesqForm (dualPairForm dual) f.val v := rfl

/-- Non-degeneracy of $\langle \cdot, \cdot \rangle_{\mathcal{H}_w^\infty, \mathcal{H}^{00}}$
in the first slot (`SAMPTA.tex`, line 278). -/
theorem coOrbitSesqForm_nondegenerate_left (dual : X → ℋ) (w : X → ℝ)
    (f : CoOrbitInfty dual w) (hf : ∀ v : H00 dual, coOrbitSesqForm dual w f v = 0) :
    f = 0 :=
  CoOrbitInfty.ext (extSesqForm_nondegenerate_left (dualPairForm dual) f.val hf)

/-- Every $f \in \mathcal{H}_w^\infty$ has coefficient sequence
$(\langle f, \tilde{\psi}_k \rangle_{\mathcal{H}_w^\infty, \mathcal{H}^{00}})_{k \in X}$
in $\ell_w^\infty$ (`SAMPTA.tex`, lines 268–271). -/
theorem coeffOp_mem_weightedLInfty (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w]
    (f : CoOrbitInfty dual w) :
    Memℓp (fun k : X ↦
      coOrbitSesqForm dual w f (dualBasisVec dual k) * (w k : ℂ)) ∞ := by
  obtain ⟨seq, hlim, C, hC⟩ := f.mem
  refine memℓp_infty_iff.mpr ⟨max 0 C, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (IsPosWeight.pos k).le]
  have hp := (WeakSigmaCompletion.tendsto_iff_forall_pairing_tendsto (dualPairForm dual)).mp hlim
    (dualBasisVec dual k)
  simp only [extSesqForm_toHBar, coe_dualBasisVec] at hp
  have hnorm_lim :
      Tendsto (fun n : ℕ ↦ ‖⟪dual k, seq n⟫_ℂ‖ * w k) atTop
        (𝓝 (‖coOrbitSesqForm dual w f (dualBasisVec dual k)‖ * w k)) :=
    hp.norm.mul tendsto_const_nhds
  exact le_of_tendsto' hnorm_lim fun n ↦ le_trans (hC n k) (le_max_right _ _)

/-- **Definition 3.1** (`SAMPTA.tex`, lines 266–269): the coefficient operator
$C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to \ell_w^\infty$,
$f \mapsto (\langle f, \tilde{\psi}_k
\rangle_{\mathcal{H}_w^\infty, \mathcal{H}^{00}})_{k \in X}$. -/
def coeffOp (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w] :
    CoOrbitInfty dual w →ₗ[ℂ] WeightedLInfty w where
  toFun f :=
    ⟨fun k : X ↦ coOrbitSesqForm dual w f (dualBasisVec dual k),
      coeffOp_mem_weightedLInfty dual w f⟩
  map_add' f g := by
    ext k
    simp
  map_smul' c f := by
    ext k
    simp

@[simp]
theorem coeffOp_apply (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w]
    (f : CoOrbitInfty dual w) (k : X) :
    (coeffOp dual w f).val k = coOrbitSesqForm dual w f (dualBasisVec dual k) := rfl

/-- **Proposition 3.2** (`SAMPTA.tex`, lines 273–279): the coefficient operator
$C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to \ell_w^\infty$ is injective. -/
theorem coeffOp_injective (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w] :
    Function.Injective (coeffOp dual w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  refine coOrbitSesqForm_nondegenerate_left dual w f fun v ↦ ?_
  rcases v with ⟨v0, hv0⟩
  induction hv0 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    exact congr_arg (fun α : WeightedLInfty w ↦ α.val k) hf
  | zero =>
    exact map_zero (coOrbitSesqForm dual w f)
  | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
    have hsum : (⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ : H00 dual) =
        ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
    rw [hsum, map_add, ih₁, ih₂, add_zero]
  | smul c u hu ih =>
    have hsmul : (⟨c • u, Submodule.smul_mem _ c hu⟩ : H00 dual) = c • ⟨u, hu⟩ := rfl
    rw [hsmul, map_smulₛₗ, ih, smul_zero]

/-- **Corollary 3.3** (`SAMPTA.tex`, lines 302–306): induced `NormedAddCommGroup` on
$\mathcal{H}_w^\infty$ with
$\|f\|_{\mathcal{H}_w^\infty} = \|C_{\tilde{\psi}} f\|_{\ell_w^\infty}$. -/
instance instNormedAddCommGroupCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w] :
    NormedAddCommGroup (CoOrbitInfty dual w) :=
  NormedAddCommGroup.induced (CoOrbitInfty dual w) (WeightedLInfty w)
    (coeffOp dual w).toAddMonoidHom (coeffOp_injective dual w)

/-- **Corollary 3.3** (`SAMPTA.tex`, lines 302–306): `NormedSpace ℂ` structure on
$\mathcal{H}_w^\infty$. -/
instance instNormedSpaceCoOrbitInfty (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w] :
    NormedSpace ℂ (CoOrbitInfty dual w) where
  norm_smul_le c f := by
    change ‖coeffOp dual w (c • f)‖ ≤ ‖c‖ * ‖coeffOp dual w f‖
    rw [map_smul]
    exact norm_smul_le c _

theorem norm_coOrbitInfty_eq (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w]
    (f : CoOrbitInfty dual w) :
    ‖f‖ = ‖coeffOp dual w f‖ := rfl

/-- **Corollary 3.3** (`SAMPTA.tex`, line 305): $C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to
\ell_w^\infty$ packaged as a linear isometry. -/
def coeffOpIsometry (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w] :
    CoOrbitInfty dual w →ₗᵢ[ℂ] WeightedLInfty w where
  toLinearMap := coeffOp dual w
  norm_map' _ := rfl

/-- Canonical embedding of an element $f \in \mathcal{H}$ with bounded weighted dual frame
coefficients into $\mathcal{H}_w^\infty$ (`SAMPTA.tex`, line 321). -/
def toCoOrbitInfty_of_bound (dual : X → ℋ) (w : X → ℝ) {f : ℋ} {C : ℝ}
    (hC : ∀ k : X, ‖⟪dual k, f⟫_ℂ‖ * w k ≤ C) : CoOrbitInfty dual w :=
  ⟨toHBar dual f, ⟨fun _ ↦ f, tendsto_const_nhds, C, fun _ k ↦ hC k⟩⟩

@[simp]
theorem val_toCoOrbitInfty_of_bound (dual : X → ℋ) (w : X → ℝ) {f : ℋ} {C : ℝ}
    (hC : ∀ k : X, ‖⟪dual k, f⟫_ℂ‖ * w k ≤ C) :
    (toCoOrbitInfty_of_bound dual w hC).val = toHBar dual f := rfl

theorem coeffOp_toCoOrbitInfty_of_bound (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w]
    {f : ℋ} {C : ℝ} (hC : ∀ k : X, ‖⟪dual k, f⟫_ℂ‖ * w k ≤ C) (k : X) :
    (coeffOp dual w (toCoOrbitInfty_of_bound dual w hC)).val k = ⟪dual k, f⟫_ℂ :=
  extSesqForm_toHBar dual f (dualBasisVec dual k)

/-- **Proposition 3.4** (`SAMPTA.tex`, lines 313–324): every
$f \in \mathcal{H}_w^\infty$ is the $\sigma(\mathcal{H}_w^\infty, \mathcal{H}^{00})$-limit of a
$\|\cdot\|_{\mathcal{H}_w^\infty}$-bounded sequence in $\mathcal{H}_w^\infty \cap \mathcal{H}$. -/
theorem exists_normBounded_weakStar_tendsto (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w]
    (f : CoOrbitInfty dual w) :
    ∃ (seq : ℕ → CoOrbitInfty dual w) (hseq : ℕ → ℋ),
      (∀ n : ℕ, (seq n).val = toHBar dual (hseq n)) ∧
      (∃ M : ℝ, ∀ n : ℕ, ‖seq n‖ ≤ M) ∧
      Tendsto (fun n ↦ WeakSigma.equiv (coOrbitSesqForm dual w) (seq n)) atTop
        (𝓝 (WeakSigma.equiv (coOrbitSesqForm dual w) f)) := by
  obtain ⟨hseq, hlim, C, hC⟩ := f.mem
  let seq : ℕ → CoOrbitInfty dual w := fun n ↦ toCoOrbitInfty_of_bound dual w (hC n)
  refine ⟨seq, hseq, fun _ ↦ rfl, ⟨max 0 C, fun n ↦ ?_⟩, ?_⟩
  · rw [norm_coOrbitInfty_eq, norm_weightedLInfty_eq_ciSup]
    by_cases hX : Nonempty X
    · refine ciSup_le fun k ↦ ?_
      rw [coeffOp_toCoOrbitInfty_of_bound]
      exact le_trans (hC n k) (le_max_right _ _)
    · have : IsEmpty X := not_nonempty_iff.mp hX
      rw [Real.iSup_of_isEmpty]
      exact le_max_left _ _
  · rw [WeakSigma.tendsto_iff_forall_pairing_tendsto]
    intro v
    exact (WeakSigmaCompletion.tendsto_iff_forall_pairing_tendsto (dualPairForm dual)).mp hlim v

/-- **Theorem 3.5** (`SAMPTA.tex`, lines 328–339): norm convergence in
$\mathcal{H}_w^\infty$ implies convergence in $\sigma(\mathcal{H}_w^\infty, \mathcal{H}^{00})$. -/
theorem tendsto_weakStar_of_tendsto_norm (dual : X → ℋ) (w : X → ℝ) [IsPosWeight w]
    {seq : ℕ → CoOrbitInfty dual w} {f : CoOrbitInfty dual w}
    (hnorm : Tendsto seq atTop (𝓝 f)) :
    Tendsto (fun n ↦ WeakSigma.equiv (coOrbitSesqForm dual w) (seq n)) atTop
      (𝓝 (WeakSigma.equiv (coOrbitSesqForm dual w) f)) := by
  rw [WeakSigma.tendsto_iff_forall_pairing_tendsto]
  intro v
  rcases v with ⟨v0, hv0⟩
  induction hv0 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    have hk_norm : Tendsto (fun n ↦ ‖seq n - f‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hnorm)
    have hbound : ∀ n : ℕ,
        dist (coOrbitSesqForm dual w (WeakSigma.equiv (coOrbitSesqForm dual w) (seq n))
            (dualBasisVec dual k))
          (coOrbitSesqForm dual w (WeakSigma.equiv (coOrbitSesqForm dual w) f)
            (dualBasisVec dual k)) ≤
          ‖seq n - f‖ * (w k)⁻¹ := fun n ↦ by
      rw [Complex.dist_eq]
      have hsub : coOrbitSesqForm dual w (WeakSigma.equiv (coOrbitSesqForm dual w) (seq n))
            (dualBasisVec dual k) -
          coOrbitSesqForm dual w (WeakSigma.equiv (coOrbitSesqForm dual w) f)
            (dualBasisVec dual k) =
          (coeffOp dual w (seq n - f)).val k := by
        rw [map_sub, WeightedLInfty.val_sub, Pi.sub_apply]
        rfl
      rw [hsub]
      exact norm_apply_le_norm_mul_inv (coeffOp dual w (seq n - f)) k
    have hmul_zero : Tendsto (fun n ↦ ‖seq n - f‖ * (w k)⁻¹) atTop (𝓝 0) := by
      simpa using hk_norm.mul tendsto_const_nhds
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hmul_zero) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (inv_nonneg.mpr (IsPosWeight.pos k).le))] at hn
    exact lt_of_le_of_lt (hbound n) hn
  | zero =>
    have h0 : (⟨0, Submodule.zero_mem _⟩ : H00 dual) = 0 := rfl
    simp_rw [h0, map_zero]
    exact tendsto_const_nhds
  | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
    have hsum : (⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ : H00 dual) =
        ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
    simp_rw [hsum, map_add]
    exact ih₁.add ih₂
  | smul c u hu ih =>
    have hsmul : (⟨c • u, Submodule.smul_mem _ c hu⟩ : H00 dual) = c • ⟨u, hu⟩ := rfl
    simp_rw [hsmul, map_smulₛₗ]
    exact tendsto_const_nhds.mul ih

end CoOrbitSpace

/-! ### Section 3.2: Completeness of $\mathcal{H}_w^\infty$ -/

section Completeness

variable {X ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- **Lemma 3.7** (`SAMPTA.tex`, lines 367–381):
uniform weighted bound $|\langle \psi_l, \tilde{\psi}_k \rangle| w(k) \le
w(l) \|G_{\tilde{\psi}, \psi}\|_{\mathcal{B}(\ell_w^\infty)}$ for each $l \in X$. -/
theorem frame_weighted_bound {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (l k : X) :
    ‖⟪dual k, ψ l⟫_ℂ‖ * w k ≤ w l * ‖hgram.op‖ := by
  classical
  let el : WeightedLInfty w :=
    weightedLInftyOfBound (fun m : X ↦ if m = l then (((w l)⁻¹ : ℝ) : ℂ) else 0) (C := 1)
      (fun m ↦ by
        by_cases hm : m = l
        · subst hm
          have hw := IsPosWeight.pos (w := w) m
          simp [abs_of_pos hw, inv_mul_cancel₀ hw.ne']
        · simp [hm])
  have hel_norm : ‖el‖ ≤ 1 := norm_weightedLInftyOfBound_le _ zero_le_one _
  have hop_k : (hgram.op el).val k = ⟪dual k, ψ l⟫_ℂ * (((w l)⁻¹ : ℝ) : ℂ) := by
    rw [hgram.op_apply el k]
    rw [tsum_eq_single l]
    · simp [el, weightedLInftyOfBound_apply, crossGramEntry_apply]
    · intro m hm
      simp [el, weightedLInftyOfBound_apply, hm]
  have hw_l := IsPosWeight.pos (w := w) l
  have hle : ‖⟪dual k, ψ l⟫_ℂ‖ * (w l)⁻¹ * w k ≤ ‖hgram.op‖ := by
    calc
      ‖⟪dual k, ψ l⟫_ℂ‖ * (w l)⁻¹ * w k
          = ‖⟪dual k, ψ l⟫_ℂ * (((w l)⁻¹ : ℝ) : ℂ)‖ * w k := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_l.le)]
      _ = ‖(hgram.op el).val k‖ * w k := by rw [hop_k]
      _ ≤ ‖hgram.op el‖ := norm_mul_weight_le_norm (hgram.op el) k
      _ ≤ ‖hgram.op‖ * ‖el‖ := ContinuousLinearMap.le_opNorm hgram.op el
      _ ≤ ‖hgram.op‖ * 1 := mul_le_mul_of_nonneg_left hel_norm (norm_nonneg _)
      _ = ‖hgram.op‖ := mul_one _
  calc
    ‖⟪dual k, ψ l⟫_ℂ‖ * w k = (‖⟪dual k, ψ l⟫_ℂ‖ * (w l)⁻¹ * w k) * w l := by
      rw [mul_right_comm, mul_assoc _ (w l)⁻¹ (w l), inv_mul_cancel₀ hw_l.ne', mul_one]
    _ ≤ ‖hgram.op‖ * w l := mul_le_mul_of_nonneg_right hle hw_l.le
    _ = w l * ‖hgram.op‖ := mul_comm _ _

/-- **Lemma 3.7** (`SAMPTA.tex`, lines 367–384):
each frame element $\psi_l$ ($l \in X$) belongs to $\mathcal{H}_w^\infty$, and its
extended pairing with $\tilde{\psi}_k$ equals $\langle \psi_l, \tilde{\psi}_k \rangle$. -/
def frameToCoOrbitInfty {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (l : X) : CoOrbitInfty dual w :=
  toCoOrbitInfty_of_bound dual w (frame_weighted_bound hgram l)

theorem coeffOp_frameToCoOrbitInfty {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (l k : X) :
    (coeffOp dual w (frameToCoOrbitInfty hgram l)).val k = crossGramEntry dual ψ k l :=
  coeffOp_toCoOrbitInfty_of_bound dual w (frame_weighted_bound hgram l) k

/-- **Lemma 3.8** (`SAMPTA.tex`, lines 401–421):
for any $\mathcal{H}_w^\infty$-bounded sequence $(f_n)_{n \in \mathbb{N}} \subseteq
\mathcal{H} \cap \mathcal{H}_w^\infty$ and fixed $k \in X$, the sequence
$(\langle f_n, \tilde{\psi}_l \rangle \langle \psi_l, \tilde{\psi}_k \rangle)_{l \in X}$
is uniformly dominated by a summable $\ell^1(X)$ sequence. -/
theorem summable_dominator_inner_prod {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (seq : ℕ → ℋ) {M : ℝ}
    (hM : ∀ (n : ℕ) (l : X), ‖⟪dual l, seq n⟫_ℂ‖ * w l ≤ M) (k : X) :
    ∃ dom : X → ℝ, Summable dom ∧
      ∀ (n : ℕ) (l : X), ‖⟪dual l, seq n⟫_ℂ * crossGramEntry dual ψ k l‖ ≤ dom l := by
  let M' : ℝ := max 0 M
  refine ⟨fun l : X ↦ M' * (‖crossGramEntry dual ψ k l‖ * (w l)⁻¹),
    (hgram.summable_row_inv k).mul_left M', fun n l ↦ ?_⟩
  have hw := IsPosWeight.pos (w := w) l
  have hfn_l : ‖⟪dual l, seq n⟫_ℂ‖ ≤ M' * (w l)⁻¹ := by
    calc
      ‖⟪dual l, seq n⟫_ℂ‖ = (‖⟪dual l, seq n⟫_ℂ‖ * w l) * (w l)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
      _ ≤ M' * (w l)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_trans (hM n l) (le_max_right _ _)) (inv_nonneg.mpr hw.le)
  calc
    ‖⟪dual l, seq n⟫_ℂ * crossGramEntry dual ψ k l‖
        = ‖⟪dual l, seq n⟫_ℂ‖ * ‖crossGramEntry dual ψ k l‖ := norm_mul _ _
    _ ≤ (M' * (w l)⁻¹) * ‖crossGramEntry dual ψ k l‖ :=
        mul_le_mul_of_nonneg_right hfn_l (norm_nonneg _)
    _ = M' * (‖crossGramEntry dual ψ k l‖ * (w l)⁻¹) := by ring

/-- **Theorem 3.9** (`SAMPTA.tex`, lines 425–454):
the cross Gram operator $G_{\tilde{\psi}, \psi}$ restricts to the identity on the range of
$C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to \ell_w^\infty$. -/
theorem crossGram_comp_coeffOp [CompleteSpace ℋ] {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hdual : IsDualFrame ψ dual) (hgram : HasBoundedCrossGram dual ψ w)
    (f : CoOrbitInfty dual w) :
    hgram.op (coeffOp dual w f) = coeffOp dual w f := by
  ext k
  obtain ⟨seq, hlim, C, hC⟩ := f.mem
  obtain ⟨dom, hdom_sum, hdom_le⟩ := summable_dominator_inner_prod hgram seq hC k
  have hp_all : ∀ l : X,
      Tendsto (fun n : ℕ ↦ ⟪dual l, seq n⟫_ℂ) atTop (𝓝 ((coeffOp dual w f).val l)) := by
    intro l
    have hp := (WeakSigmaCompletion.tendsto_iff_forall_pairing_tendsto (dualPairForm dual)).mp hlim
      (dualBasisVec dual l)
    simp only [extSesqForm_toHBar, coe_dualBasisVec] at hp
    exact hp
  have hterm_lim : ∀ l : X,
      Tendsto (fun n : ℕ ↦ crossGramEntry dual ψ k l * ⟪dual l, seq n⟫_ℂ) atTop
        (𝓝 (crossGramEntry dual ψ k l * (coeffOp dual w f).val l)) := fun l ↦
    tendsto_const_nhds.mul (hp_all l)
  have hdom_le' : ∀ (n : ℕ) (l : X),
      ‖crossGramEntry dual ψ k l * ⟪dual l, seq n⟫_ℂ‖ ≤ dom l := fun n l ↦ by
    rw [mul_comm]
    exact hdom_le n l
  have htsum_lim :
      Tendsto (fun n : ℕ ↦ ∑' l : X, crossGramEntry dual ψ k l * ⟪dual l, seq n⟫_ℂ) atTop
        (𝓝 (∑' l : X, crossGramEntry dual ψ k l * (coeffOp dual w f).val l)) :=
    tendsto_tsum_of_dominated_convergence hdom_sum hterm_lim (Filter.Eventually.of_forall hdom_le')
  have hrecon_eq : ∀ n : ℕ,
      ∑' l : X, crossGramEntry dual ψ k l * ⟪dual l, seq n⟫_ℂ = ⟪dual k, seq n⟫_ℂ := by
    intro n
    have hsum_vec : Summable (fun l : X ↦ ⟪dual l, seq n⟫_ℂ • ψ l) :=
      (synthesisOp_hasSum hdual.1 (analysisOp hdual.2.1 (seq n))).summable
    have hcont : Continuous fun u : ℋ ↦ ⟪dual k, u⟫_ℂ := continuous_const.inner continuous_id
    have hmap := hsum_vec.hasSum.map (innerSL ℂ (dual k)) hcont
    have htsum := hmap.tsum_eq
    simp only [Function.comp_apply, innerSL_apply_apply] at htsum
    have hterm_id : (fun l : X ↦ ⟪dual k, ⟪dual l, seq n⟫_ℂ • ψ l⟫_ℂ) =
        (fun l : X ↦ crossGramEntry dual ψ k l * ⟪dual l, seq n⟫_ℂ) := by
      ext l
      rw [inner_smul_right, mul_comm]
      rfl
    rw [hterm_id] at htsum
    rw [htsum, (hdual.2.2 (seq n)).1]
  have htsum_lim' :
      Tendsto (fun n : ℕ ↦ ⟪dual k, seq n⟫_ℂ) atTop
        (𝓝 (∑' l : X, crossGramEntry dual ψ k l * (coeffOp dual w f).val l)) := by
    simp_rw [hrecon_eq] at htsum_lim
    exact htsum_lim
  rw [hgram.op_apply (coeffOp dual w f) k]
  exact tendsto_nhds_unique htsum_lim' (hp_all k)

private lemma exists_exhausting_finsets [Countable X] :
    ∃ F : ℕ → Finset X, Monotone F ∧ ∀ l : X, ∃ n : ℕ, l ∈ F n := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨g, hg⟩ := exists_surjective_nat X
    refine ⟨fun n ↦ (Finset.range (n + 1)).image g, fun m n hmn ↦ ?_, fun l ↦ ?_⟩
    · exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
    · obtain ⟨k, rfl⟩ := hg l
      exact ⟨k, Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.rfl, fun l ↦ IsEmpty.elim this l⟩

/-- **Lemma 3.10** (`SAMPTA.tex`, lines 458–491): every $\alpha \in \ell_w^\infty$ fixed by
$G_{\tilde{\psi}, \psi}$ belongs to the range of $C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to
\ell_w^\infty$. -/
theorem mem_range_coeffOp_of_crossGram_fixed [Countable X] {dual ψ : X → ℋ} {w : X → ℝ}
    [IsPosWeight w] (hgram : HasBoundedCrossGram dual ψ w)
    (α : WeightedLInfty w) (hα : hgram.op α = α) :
    ∃ f : CoOrbitInfty dual w, coeffOp dual w f = α := by
  classical
  obtain ⟨F, hF_mono, hF_cover⟩ := exists_exhausting_finsets (X := X)
  let seq : ℕ → ℋ := fun n ↦ (F n).sum fun l ↦ α.val l • ψ l
  have hseq_bound : ∀ (n : ℕ) (k : X),
      ‖⟪dual k, seq n⟫_ℂ‖ * w k ≤ ‖α‖ * ‖hgram.op‖ := by
    intro n k
    have hw_k := IsPosWeight.pos (w := w) k
    have hinner : ⟪dual k, seq n⟫_ℂ =
        (F n).sum fun l ↦ α.val l * crossGramEntry dual ψ k l := by
      simp only [seq, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_right]
      rfl
    calc
      ‖⟪dual k, seq n⟫_ℂ‖ * w k
          = ‖(F n).sum fun l ↦ α.val l * crossGramEntry dual ψ k l‖ * w k := by rw [hinner]
      _ ≤ ((F n).sum fun l ↦ ‖α.val l * crossGramEntry dual ψ k l‖) * w k :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw_k.le
      _ ≤ ((F n).sum fun l ↦ (‖α‖ * (w l)⁻¹) * ‖crossGramEntry dual ψ k l‖) * w k := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l _ ↦ ?_) hw_k.le
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_apply_le_norm_mul_inv α l) (norm_nonneg _)
      _ = (‖α‖ * ((F n).sum fun l ↦ ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹)) * w k := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (‖α‖ * (∑' l : X, ‖crossGramEntry dual ψ k l‖ * (w l)⁻¹)) * w k := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((hgram.summable_row_inv k).sum_le_tsum (F n) fun l _ ↦
                mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (IsPosWeight.pos l).le))
              (norm_nonneg α))
            hw_k.le
      _ ≤ (‖α‖ * (‖hgram.op‖ * (w k)⁻¹)) * w k := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hgram.tsum_row_inv_le k) (norm_nonneg α)) hw_k.le
      _ = ‖α‖ * ‖hgram.op‖ := by
          rw [mul_assoc ‖α‖, mul_assoc ‖hgram.op‖, inv_mul_cancel₀ hw_k.ne', mul_one]
  have hinner_tendsto : ∀ k : X,
      Tendsto (fun n : ℕ ↦ ⟪dual k, seq n⟫_ℂ) atTop (𝓝 (α.val k)) := by
    intro k
    have hαk : α.val k = ∑' l : X, crossGramEntry dual ψ k l * α.val l := by
      have hk := congr_arg (fun β : WeightedLInfty w ↦ β.val k) hα.symm
      rw [hgram.op_apply α k] at hk
      exact hk
    have hsum_k : Summable (fun l : X ↦ crossGramEntry dual ψ k l * α.val l) :=
      hgram.summable_mul α k
    have hpart_lim :
        Tendsto (fun n : ℕ ↦ (F n).sum fun l ↦ crossGramEntry dual ψ k l * α.val l) atTop
          (𝓝 (∑' l : X, crossGramEntry dual ψ k l * α.val l)) := by
      have htsum_eq : ∀ n : ℕ,
          (F n).sum (fun l ↦ crossGramEntry dual ψ k l * α.val l) =
            ∑' l : X, if l ∈ F n then crossGramEntry dual ψ k l * α.val l else 0 := by
        intro n
        rw [tsum_eq_sum (s := F n) (fun l hl ↦ by simp [hl])]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp [hl]
      simp_rw [htsum_eq]
      refine tendsto_tsum_of_dominated_convergence hsum_k.norm (fun l ↦ ?_)
        (Filter.Eventually.of_forall fun n l ↦ ?_)
      · obtain ⟨N, hN⟩ := hF_cover l
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        simp [hF_mono hn hN]
      · split_ifs
        · exact le_rfl
        · simp only [norm_zero]
          exact norm_nonneg _
    have hseq_eq : ∀ n : ℕ,
        ⟪dual k, seq n⟫_ℂ = (F n).sum fun l ↦ crossGramEntry dual ψ k l * α.val l := by
      intro n
      simp only [seq, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_right, mul_comm]
      rfl
    simp_rw [hseq_eq, hαk]
    exact hpart_lim
  have hcauchy_HBar : CauchySeq (fun n : ℕ ↦ toHBar dual (seq n)) := by
    have hu_eq :=
      (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf
        (completionSeminormFamily (dualPairForm dual))).mp
        (completion_withSeminorms (dualPairForm dual))
    rw [CauchySeq, Cauchy]
    refine ⟨Filter.map_neBot, ?_⟩
    rw [hu_eq, iInf_uniformity, le_iInf_iff]
    intro v
    have hbound : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        completionSeminormFamily (dualPairForm dual) v
          (toHBar dual (seq m) - toHBar dual (seq n)) < ε := by
      intro ε hε
      rcases v with ⟨v0, hv0⟩
      induction hv0 using Submodule.span_induction generalizing ε with
      | mem u hu =>
        obtain ⟨k, rfl⟩ := hu
        have hc : CauchySeq (fun n : ℕ ↦ ⟪dual k, seq n⟫_ℂ) :=
          (hinner_tendsto k).cauchySeq
        rw [Metric.cauchySeq_iff] at hc
        obtain ⟨N, hN⟩ := hc ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hsub : toHBar dual (seq m) - toHBar dual (seq n) = toHBar dual (seq m - seq n) :=
          (map_sub (toHBar dual) (seq m) (seq n)).symm
        rw [hsub, completionSeminormFamily_apply, extSesqForm_toHBar, inner_sub_right,
          ← Complex.dist_eq]
        exact hN m hm n hn
      | zero =>
        refine ⟨0, fun m _ n _ ↦ ?_⟩
        have h0 : (⟨0, Submodule.zero_mem _⟩ : H00 dual) = 0 := rfl
        rw [h0, completionSeminormFamily_apply, map_zero, norm_zero]
        exact hε
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        obtain ⟨N₁, hN₁⟩ := ih₁ (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := ih₂ (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
        have hsum : (⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ : H00 dual) =
            ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
        rw [hsum, completionSeminormFamily_apply, map_add]
        have h1 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
        have h2 := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
        rw [completionSeminormFamily_apply] at h1 h2
        calc
          ‖extSesqForm (dualPairForm dual) (toHBar dual (seq m) - toHBar dual (seq n)) ⟨u₁, hu₁⟩ +
              extSesqForm (dualPairForm dual) (toHBar dual (seq m) - toHBar dual (seq n))
                ⟨u₂, hu₂⟩‖
              ≤ ‖extSesqForm (dualPairForm dual) (toHBar dual (seq m) - toHBar dual (seq n))
                  ⟨u₁, hu₁⟩‖ +
                ‖extSesqForm (dualPairForm dual) (toHBar dual (seq m) - toHBar dual (seq n))
                  ⟨u₂, hu₂⟩‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add h1 h2
          _ = ε := add_halves ε
      | smul c u hu ih =>
        by_cases hc0 : c = 0
        · subst hc0
          refine ⟨0, fun m _ n _ ↦ ?_⟩
          have h0 : (⟨(0 : ℂ) • u, Submodule.smul_mem _ 0 hu⟩ : H00 dual) = 0 := by
            ext
            simp
          rw [h0, completionSeminormFamily_apply, map_zero, norm_zero]
          exact hε
        · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
          obtain ⟨N, hN⟩ := ih (ε / ‖c‖) (div_pos hε hcnorm)
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          have hsmul : (⟨c • u, Submodule.smul_mem _ c hu⟩ : H00 dual) = c • ⟨u, hu⟩ := rfl
          rw [hsmul, completionSeminormFamily_apply, map_smulₛₗ, smul_eq_mul, norm_mul,
            RCLike.norm_conj]
          have hp := hN m hm n hn
          rw [completionSeminormFamily_apply] at hp
          calc
            ‖c‖ * ‖extSesqForm (dualPairForm dual)
                (toHBar dual (seq m) - toHBar dual (seq n)) ⟨u, hu⟩‖
                < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left hp hcnorm
            _ = ε := mul_div_cancel₀ ε (ne_of_gt hcnorm)
    let s := (completionSeminormFamily (dualPairForm dual) v).toSeminormedAddCommGroup
    have hcv : @CauchySeq (HBar dual) ℕ s.toUniformSpace _ (fun n ↦ toHBar dual (seq n)) :=
      (@Metric.cauchySeq_iff (HBar dual) ℕ s.toPseudoMetricSpace _ _).mpr
        fun ε hε ↦ by
          obtain ⟨N, hN⟩ := hbound ε hε
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [@dist_eq_norm (HBar dual) s]
          exact hN m hm n hn
    exact hcv.2
  obtain ⟨fBar, hfBar⟩ := cauchySeq_tendsto_of_complete hcauchy_HBar
  let f : CoOrbitInfty dual w := ⟨fBar, ⟨seq, hfBar, ‖α‖ * ‖hgram.op‖, hseq_bound⟩⟩
  refine ⟨f, ?_⟩
  ext k
  have hp := (WeakSigmaCompletion.tendsto_iff_forall_pairing_tendsto (dualPairForm dual)).mp hfBar
    (dualBasisVec dual k)
  simp only [extSesqForm_toHBar, coe_dualBasisVec] at hp
  exact tendsto_nhds_unique hp (hinner_tendsto k)

/-- The closed fixed-point subspace
$V := \{\alpha \in \ell_w^\infty : \alpha = G_{\tilde{\psi}, \psi} \alpha\}$
(`SAMPTA.tex`, line 496). -/
def fixedSubmodule {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) : Submodule ℂ (WeightedLInfty w) :=
  LinearMap.eqLocus hgram.op.toLinearMap LinearMap.id

@[simp]
theorem mem_fixedSubmodule_iff {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) (α : WeightedLInfty w) :
    α ∈ fixedSubmodule hgram ↔ hgram.op α = α := Iff.rfl

/-- **Theorem 3.11** (`SAMPTA.tex`, lines 495–497):
$C_{\tilde{\psi}} : \mathcal{H}_w^\infty \to V$ is a linear isometric isomorphism onto
$V = \{\alpha \in \ell_w^\infty : \alpha = G_{\tilde{\psi}, \psi} \alpha\}$. -/
def coeffOpEquivFixed [Countable X] [CompleteSpace ℋ] {dual ψ : X → ℋ} {w : X → ℝ}
    [IsPosWeight w] (hdual : IsDualFrame ψ dual) (hgram : HasBoundedCrossGram dual ψ w) :
    CoOrbitInfty dual w ≃ₗᵢ[ℂ] fixedSubmodule hgram :=
  { LinearEquiv.ofBijective
      (LinearMap.codRestrict (fixedSubmodule hgram) (coeffOp dual w) fun f ↦
        crossGram_comp_coeffOp hdual hgram f)
      ⟨fun f g hfg ↦ coeffOp_injective dual w (congr_arg Subtype.val hfg),
       fun ⟨α, hα⟩ ↦ by
         obtain ⟨f, hf⟩ := mem_range_coeffOp_of_crossGram_fixed hgram α hα
         exact ⟨f, Subtype.ext hf⟩⟩ with
    norm_map' := fun _ ↦ rfl }

/-- **Theorem 3.12 (part 1)** (`SAMPTA.tex`, lines 501–509):
$V = \{\alpha \in \ell_w^\infty : \alpha = G_{\tilde{\psi}, \psi} \alpha\}$ is a closed subspace
of $\ell_w^\infty$. -/
theorem isClosed_fixedSubmodule {dual ψ : X → ℋ} {w : X → ℝ} [IsPosWeight w]
    (hgram : HasBoundedCrossGram dual ψ w) :
    IsClosed (fixedSubmodule hgram : Set (WeightedLInfty w)) :=
  isClosed_eq hgram.op.continuous continuous_id

/-- **Theorem 3.12 (part 2)** (`SAMPTA.tex`, lines 501–509):
$\mathcal{H}_w^\infty$ is a Banach space (`CompleteSpace (CoOrbitInfty dual w)`). -/
theorem completeSpace_coOrbitInfty [Countable X] [CompleteSpace ℋ] {dual ψ : X → ℋ} {w : X → ℝ}
    [IsPosWeight w] (hdual : IsDualFrame ψ dual) (hgram : HasBoundedCrossGram dual ψ w) :
    CompleteSpace (CoOrbitInfty dual w) := by
  have hV_complete : CompleteSpace (fixedSubmodule hgram) :=
    (isClosed_fixedSubmodule hgram).completeSpace_coe
  let e := coeffOpEquivFixed hdual hgram
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcu : CauchySeq (fun n ↦ e (u n)) :=
    e.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨e.symm v, ?_⟩
  have hcont := e.symm.isometry.continuous.tendsto v
  have hlim := hcont.comp hv
  have hcomp : (e.symm ∘ fun n ↦ e (u n)) = u := by
    funext n
    exact e.symm_apply_apply (u n)
  rwa [hcomp] at hlim

end Completeness

end Papers.arxiv_2502_07378

end
