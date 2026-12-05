/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Ege Özkan, "Expected values for SUSY hierarchies of Jaynes-Cummings Hamiltonians",
   arXiv:2512.12647 (v3), https://arxiv.org/abs/2512.12647v3, DOI:
   https://doi.org/10.1088/1402-4896/ae6e2c. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12647.TimeEvolution
public import PaperLib.Analysis.SymmetricFock.SecondQuantization

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Field Ladder Operators, Quadratures, and Coherent Dynamics

Formalization under standard Lean axioms of Section 4 of `arXiv:2512.12647v3`
(`26_JCarxiv_revised2.tex`): free radiation field
coherent benchmark, diagonal ladder and Hermitian quadrature operators on `JCHilbert`, coherent
expectation series, four-mode Bohr frequencies on $V_{n+1}$, and field oscillation/revival
periods.

## Main declarations

* `Papers.arxiv_2512_12647.isSelfAdjoint_numOp`, `Papers.arxiv_2512_12647.freeEvolution`,
  `Papers.arxiv_2512_12647.freeEvolution_coherentState`,
  `Papers.arxiv_2512_12647.inner_freeEvolution_annihil`,
  `Papers.arxiv_2512_12647.inner_freeEvolution_create`: free radiation field unitary evolution
  and coherent-state benchmark expectations.
* `Papers.arxiv_2512_12647.jcAnnihil`, `Papers.arxiv_2512_12647.jcCreate`,
  `Papers.arxiv_2512_12647.quadratureX1`, `Papers.arxiv_2512_12647.quadratureX2`,
  `Papers.arxiv_2512_12647.quadratureX1_isFormalAdjoint`,
  `Papers.arxiv_2512_12647.quadratureX2_isFormalAdjoint`: diagonal ladder operators and
  Hermitian quadrature operators on `JCHilbert`.
* `Papers.arxiv_2512_12647.inner_fockEvolution_jcAnnihil_eq_zero_of_ne`,
  `Papers.arxiv_2512_12647.hasSum_inner_coherentEvolution_jcAnnihil`,
  `Papers.arxiv_2512_12647.inner_coherentEvolution_jcCreate_eq_star`,
  `Papers.arxiv_2512_12647.inner_coherentEvolution_quadratureX1`,
  `Papers.arxiv_2512_12647.inner_coherentEvolution_quadratureX2`: coherent expectation series
  and real/imaginary quadrature reductions.
* `Papers.arxiv_2512_12647.fieldFreqOne`, `Papers.arxiv_2512_12647.fieldFreqTwo`,
  `Papers.arxiv_2512_12647.inner_fockEvolution_jcAnnihil_succ`,
  `Papers.arxiv_2512_12647.fieldClassicalPeriod`,
  `Papers.arxiv_2512_12647.fieldRevivalPeriod`,
  `Papers.arxiv_2512_12647.figs_seven_to_eleven_params_nonempty`: four-mode Bohr frequency
  expansion, field classical/revival periods, positivity bounds, and Figs. 7--11 parameters.

## Source correspondence

Corresponds to `26_JCarxiv_revised2.tex`:
Section 4, Eqs. (4.1)--(4.2), and Figures 7--11 (`\label{fig7}`--`\label{fig11}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_12647

open Complex Filter Set Submodule SymmetricFock PaperLib.SymmetricFock TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

/-! ### 1. Free Radiation Field Evolution and Coherent-State Benchmark -/

/-- Self-adjointness of the single-mode photon number operator `numOp = dΓ(1)` on `SymFock ℂ`. -/
theorem isSelfAdjoint_numOp : IsSelfAdjoint numOp := by
  rw [numOp_def, ← SymmetricFock.dGamma_one_eq_numberOp (H := ℂ)]
  exact SymmetricFock.isSelfAdjoint_dGamma _ _

/-- Free radiation field unitary evolution $e^{-i \omega t N}$ on `SymFock ℂ`. -/
def freeEvolution (ω t : ℝ) : SymFock ℂ →L[ℂ] SymFock ℂ :=
  (numOp.realSpectralPVM isSelfAdjoint_numOp).integral
    (TauCeti.ProjValMeasure.expISymbol (-(ω * t)))
theorem freeEvolution_def (ω t : ℝ) : freeEvolution ω t =
    (numOp.realSpectralPVM isSelfAdjoint_numOp).integral
      (TauCeti.ProjValMeasure.expISymbol (-(ω * t))) := by rfl

private lemma fockBasis_eigenpair (n : ℕ) :
    ∃ h : fockBasis n ∈ numOp.domain, numOp ⟨fockBasis n, h⟩ = ((n : ℝ) : ℂ) • fockBasis n :=
  ⟨coe_fockBasis n ▸ fockState_mem_numOp_domain n, by
    rw [show (⟨fockBasis n, _⟩ : numOp.domain) = ⟨fockState n, fockState_mem_numOp_domain n⟩ from
      Subtype.ext (coe_fockBasis n), numOp_fockState, coe_fockBasis, Complex.ofReal_natCast]⟩

/-- Free evolution of a number state: $e^{-i \omega t N}|n\rangle = e^{-i\omega t n}|n\rangle$. -/
theorem freeEvolution_fockState (ω t : ℝ) (n : ℕ) :
    freeEvolution ω t (fockState n) =
      Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ) * (n : ℂ)) • fockState n := by
  rw [freeEvolution_def, ← coe_fockBasis n, LinearPMap.integral_realSpectralPVM_eigenbasis
      isSelfAdjoint_numOp fockBasis fockBasis_eigenpair _ n,
    TauCeti.ProjValMeasure.expISymbol_apply]
  congr 2; push_cast; ring

/-- Free evolution maps $|\alpha\rangle$ to $|\alpha e^{-i \omega t}\rangle$. -/
theorem freeEvolution_coherentState (ω t : ℝ) (α : ℂ) :
    freeEvolution ω t (coherentState α) =
      coherentState (α * Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ))) := by
  set z : ℂ := -Complex.I * ((ω * t : ℝ) : ℂ)
  have hnorm : ‖α * Complex.exp z‖ = ‖α‖ := by
    rw [norm_mul, Complex.norm_exp, show z.re = 0 by simp [z], Real.exp_zero, mul_one]
  refine ((hasSum_coherentState α).map (freeEvolution ω t).toLinearMap
      (freeEvolution ω t).continuous).unique
    ((hasSum_coherentState (α * Complex.exp z)).congr_fun fun m ↦ ?_)
  dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
  rw [ContinuousLinearMap.map_smul, freeEvolution_fockState, smul_smul]; congr 1
  rw [coherentCoeff_def, coherentCoeff_def, hnorm, mul_pow, ← Complex.exp_nat_mul,
    show z * (m : ℂ) = (m : ℂ) * z by ring]; ring

/-- Free-evolved coherent states lie in `annihil.domain` (= `create.domain`). -/
theorem freeEvolution_coherentState_mem_annihil_domain (ω t : ℝ) (α : ℂ) :
    freeEvolution ω t (coherentState α) ∈ annihil.domain :=
  freeEvolution_coherentState ω t α ▸ coherentState_mem_annihil_domain _

/-- Free-field expectation $\langle \alpha(t) | a^- | \alpha(t) \rangle =
\alpha e^{-i\omega t}$. -/
theorem inner_freeEvolution_annihil (ω t : ℝ) (α : ℂ) :
    ⟪freeEvolution ω t (coherentState α), annihil ⟨freeEvolution ω t (coherentState α),
        freeEvolution_coherentState_mem_annihil_domain ω t α⟩⟫_ℂ =
      α * Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) := by
  set β : ℂ := α * Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ))
  rw [show (⟨freeEvolution ω t (coherentState α), _⟩ : annihil.domain) =
      ⟨coherentState β, coherentState_mem_annihil_domain β⟩ from
    Subtype.ext (freeEvolution_coherentState ω t α), annihil_coherentState,
    freeEvolution_coherentState, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_coherentState]
  simp [β]

/-- Free-field expectation $\langle \alpha(t)|a^+|\alpha(t) \rangle = \alpha^* e^{i\omega t}$. -/
theorem inner_freeEvolution_create (ω t : ℝ) (α : ℂ) :
    ⟪freeEvolution ω t (coherentState α), create ⟨freeEvolution ω t (coherentState α),
        freeEvolution_coherentState_mem_annihil_domain ω t α⟩⟫_ℂ =
      star α * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) := by
  let ψ := freeEvolution ω t (coherentState α)
  have hψ := freeEvolution_coherentState_mem_annihil_domain ω t α
  rw [show ⟪ψ, create ⟨ψ, hψ⟩⟫_ℂ = ⟪annihil ⟨ψ, hψ⟩, ψ⟫_ℂ from
      (inner_annihil_eq_inner_create ⟨ψ, hψ⟩ ⟨ψ, hψ⟩).symm,
    ← inner_conj_symm, inner_freeEvolution_annihil]
  simp [← Complex.exp_conj]

/-! ### 2. Field Ladder Operators and Hermitian Quadratures on `JCHilbert` -/

/-- Diagonal bosonic annihilation operator $I_2 \otimes a^-$ on `JCHilbert`. -/
@[expose] def jcAnnihil : JCHilbert →ₗ.[ℂ] JCHilbert := diagFieldOp annihil
/-- Diagonal bosonic creation operator $I_2 \otimes a^+$ on `JCHilbert`. -/
@[expose] def jcCreate : JCHilbert →ₗ.[ℂ] JCHilbert := diagFieldOp create
theorem jcAnnihil_def : jcAnnihil = diagFieldOp annihil := by rfl
theorem jcCreate_def : jcCreate = diagFieldOp create := by rfl
@[simp] theorem jcAnnihil_domain : jcAnnihil.domain = (diagFieldOp annihil).domain := by rfl
@[simp] theorem jcCreate_domain : jcCreate.domain = (diagFieldOp annihil).domain := by rfl
theorem jcAnnihil_apply {u v : SymFock ℂ} (hu : u ∈ annihil.domain) (hv : v ∈ annihil.domain) :
    jcAnnihil ⟨jcMk u v, ⟨hu, hv⟩⟩ = jcMk (annihil ⟨u, hu⟩) (annihil ⟨v, hv⟩) := by rfl
theorem jcCreate_apply {u v : SymFock ℂ} (hu : u ∈ create.domain) (hv : v ∈ create.domain) :
    jcCreate ⟨jcMk u v, ⟨hu, hv⟩⟩ = jcMk (create ⟨u, hu⟩) (create ⟨v, hv⟩) := by rfl

private lemma diagFieldOp_isFormalAdjoint {T S : SymFock ℂ →ₗ.[ℂ] SymFock ℂ}
    (hTS : T.IsFormalAdjoint S) : (diagFieldOp T).IsFormalAdjoint (diagFieldOp S) := by
  rintro ⟨⟨⟨u₁, v₁⟩⟩, hu₁, hv₁⟩ ⟨⟨⟨u₂, v₂⟩⟩, hu₂, hv₂⟩
  change ⟪jcMk (T ⟨u₁, hu₁⟩) (T ⟨v₁, hv₁⟩), jcMk u₂ v₂⟫_ℂ =
    ⟪jcMk u₁ v₁, jcMk (S ⟨u₂, hu₂⟩) (S ⟨v₂, hv₂⟩)⟫_ℂ
  rw [inner_jcMk, inner_jcMk]
  exact congrArg₂ (· + ·) (hTS ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩) (hTS ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩)

/-- Formal adjointness `⟪jcAnnihil ψ, φ⟫_ℂ = ⟪ψ, jcCreate φ⟫_ℂ`. -/
theorem jcAnnihil_isFormalAdjoint_jcCreate : jcAnnihil.IsFormalAdjoint jcCreate :=
  diagFieldOp_isFormalAdjoint fun u v ↦ inner_annihil_eq_inner_create u ⟨v.1, v.2⟩

/-- Symmetric formal adjointness `⟪jcCreate ψ, φ⟫_ℂ = ⟪ψ, jcAnnihil φ⟫_ℂ`. -/
theorem jcCreate_isFormalAdjoint_jcAnnihil : jcCreate.IsFormalAdjoint jcAnnihil :=
  jcAnnihil_isFormalAdjoint_jcCreate.symm

/-- First field quadrature operator $x_1 = (a^+ + a^-) / 2$ on `JCHilbert`. -/
@[expose] def quadratureX1 : JCHilbert →ₗ.[ℂ] JCHilbert :=
  diagFieldOp (((1 / 2 : ℝ) : ℂ) • SymmetricFock.fieldOp (1 : ℂ))
/-- Second field quadrature operator $x_2 = (a^- - a^+) / (2i) = (i/2)(a^+ - a^-)$ on
`JCHilbert`. -/
@[expose] def quadratureX2 : JCHilbert →ₗ.[ℂ] JCHilbert :=
  diagFieldOp ((Complex.I / 2 : ℂ) • SymmetricFock.antiFieldOp (1 : ℂ))
theorem quadratureX1_def : quadratureX1 =
    diagFieldOp (((1 / 2 : ℝ) : ℂ) • SymmetricFock.fieldOp (1 : ℂ)) := by rfl
theorem quadratureX2_def : quadratureX2 =
    diagFieldOp ((Complex.I / 2 : ℂ) • SymmetricFock.antiFieldOp (1 : ℂ)) := by rfl
@[simp] theorem quadratureX1_domain : quadratureX1.domain = (diagFieldOp annihil).domain := by rfl
@[simp] theorem quadratureX2_domain : quadratureX2.domain = (diagFieldOp annihil).domain := by rfl

/-- Formula $x_1 \psi = \frac{1}{2}(a^+ + a^-)\psi$ on `(diagFieldOp annihil).domain`. -/
theorem quadratureX1_apply (ψ : (diagFieldOp annihil).domain) :
    quadratureX1 ψ = (1 / 2 : ℂ) • (jcCreate ψ + jcAnnihil ψ) := by
  rcases ψ with ⟨⟨⟨u, v⟩⟩, hu, hv⟩
  have hc (w : SymFock ℂ) (hw : w ∈ (((1 / 2 : ℝ) : ℂ) • fieldOp (1 : ℂ)).domain) :
      (((1 / 2 : ℝ) : ℂ) • fieldOp (1 : ℂ)) ⟨w, hw⟩ =
        (1 / 2 : ℂ) • (create ⟨w, hw⟩ + annihil ⟨w, hw⟩) :=
    (LinearPMap.smul_apply _ _ ⟨w, hw⟩).trans
      ((congrArg _ (SymmetricFock.fieldOp_apply (1 : ℂ) ⟨w, hw⟩)).trans (by push_cast; rfl))
  exact jcHilbert_ext (hc u hu) (hc v hv)

/-- Formula $x_2 \psi = \frac{1}{2i}(a^- - a^+)\psi$ on `(diagFieldOp annihil).domain`. -/
theorem quadratureX2_apply (ψ : (diagFieldOp annihil).domain) :
    quadratureX2 ψ = (1 / (2 * Complex.I)) • (jcAnnihil ψ - jcCreate ψ) := by
  rcases ψ with ⟨⟨⟨u, v⟩⟩, hu, hv⟩
  have hc (w : SymFock ℂ) (hw : w ∈ ((Complex.I / 2 : ℂ) • antiFieldOp (1 : ℂ)).domain) :
      ((Complex.I / 2 : ℂ) • antiFieldOp (1 : ℂ)) ⟨w, hw⟩ =
        (1 / (2 * Complex.I)) • (annihil ⟨w, hw⟩ - create ⟨w, hw⟩) :=
    (LinearPMap.smul_apply _ _ ⟨w, hw⟩).trans
      ((congrArg _ (SymmetricFock.antiFieldOp_apply (1 : ℂ) ⟨w, hw⟩)).trans (by
        rw [show (Complex.I / 2 : ℂ) = -(1 / (2 * Complex.I)) by field_simp; simp [Complex.I_sq],
          neg_smul, ← smul_neg, neg_sub]; rfl))
  exact jcHilbert_ext (hc u hu) (hc v hv)

private lemma smul_isFormalAdjoint {T : SymFock ℂ →ₗ.[ℂ] SymFock ℂ} {c : ℂ}
    (h : ∀ u v : T.domain, star c * ⟪T u, (v : SymFock ℂ)⟫_ℂ = c * ⟪(u : SymFock ℂ), T v⟫_ℂ) :
    (c • T).IsFormalAdjoint (c • T) := fun u v ↦ by
  rw [LinearPMap.smul_apply, LinearPMap.smul_apply, inner_smul_left, inner_smul_right]
  exact h ⟨u.1, u.2⟩ ⟨v.1, v.2⟩

/-- Symmetry (Hermiticity) of $x_1$ on `(diagFieldOp annihil).domain`. -/
theorem quadratureX1_isFormalAdjoint : quadratureX1.IsFormalAdjoint quadratureX1 :=
  diagFieldOp_isFormalAdjoint (smul_isFormalAdjoint fun u v ↦ by
    rw [show star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) from Complex.conj_ofReal _,
      show ⟪fieldOp 1 u, (v : SymFock ℂ)⟫_ℂ = ⟪(u : SymFock ℂ), fieldOp 1 v⟫_ℂ from
        SymmetricFock.fieldOp_isSymmetric (1 : ℂ) ⟨u.1, u.2⟩ ⟨v.1, v.2⟩])

/-- Symmetry (Hermiticity) of $x_2$ on `(diagFieldOp annihil).domain`. -/
theorem quadratureX2_isFormalAdjoint : quadratureX2.IsFormalAdjoint quadratureX2 :=
  diagFieldOp_isFormalAdjoint (smul_isFormalAdjoint fun u v ↦ by
    rw [show star (Complex.I / 2 : ℂ) = -(Complex.I / 2) from
        Complex.ext (by simp) (by simp; norm_num),
      show ⟪antiFieldOp 1 u, (v : SymFock ℂ)⟫_ℂ = -⟪(u : SymFock ℂ), antiFieldOp 1 v⟫_ℂ from
        SymmetricFock.inner_antiFieldOp_left (1 : ℂ) ⟨u.1, u.2⟩ ⟨v.1, v.2⟩]; ring)

/-- Reality of expectation values $\langle \psi, x_1 \psi \rangle \in \mathbb{R}$. -/
theorem inner_quadratureX1_im (ψ : (diagFieldOp annihil).domain) :
    (⟪(ψ : JCHilbert), quadratureX1 ψ⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans (quadratureX1_isFormalAdjoint ψ ψ))

/-- Reality of expectation values $\langle \psi, x_2 \psi \rangle \in \mathbb{R}$. -/
theorem inner_quadratureX2_im (ψ : (diagFieldOp annihil).domain) :
    (⟪(ψ : JCHilbert), quadratureX2 ψ⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans (quadratureX2_isFormalAdjoint ψ ψ))

/-! ### 3. Coherent Expectation Decomposition of $a^\pm$ and Quadratures -/

/-- `coherentEvolution` lies in `(diagFieldOp annihil).domain`. -/
theorem coherentEvolution_mem_annihil_domain (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (α : ℂ) (t : ℝ) : coherentEvolution k δ lam hcond α t ∈ (diagFieldOp annihil).domain :=
  jcDomain_le_annihil_domain (coherentEvolution_mem_jcDomain k δ lam hcond α t)

/-- `fockEvolution` lies in `jcDomain`. -/
theorem fockEvolution_mem_jcDomain (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ)
    (t : ℝ) : fockEvolution k δ lam hcond m t ∈ jcDomain :=
  fockEvolution_def k δ lam hcond m t ▸ jcPartnerEvolution_mem_jcDomain k δ lam hcond t
    ⟨fockState_mem_numOp_domain m, numOp.domain.zero_mem⟩

/-- `fockEvolution` lies in `(diagFieldOp annihil).domain`. -/
theorem fockEvolution_mem_annihil_domain (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (m : ℕ) (t : ℝ) : fockEvolution k δ lam hcond m t ∈ (diagFieldOp annihil).domain :=
  jcDomain_le_annihil_domain (fockEvolution_mem_jcDomain k δ lam hcond m t)

private lemma create_smul_fockState (c : ℂ) (n : ℕ) (h : c • fockState n ∈ create.domain) :
    create ⟨c • fockState n, h⟩ = (c * (Real.sqrt (n + 1 : ℝ) : ℂ)) • fockState (n + 1) := by
  rw [show (⟨c • fockState n, h⟩ : create.domain) =
      c • ⟨fockState n, fockState_mem_annihil_domain n⟩ from rfl,
    create.map_smul, create_fockState, smul_smul]

/-- `jcCreate` shifts `fockEvolution` from $V_{m+1}$ into $V_{m+2}$. -/
theorem jcCreate_fockEvolution_mem_vnSubspace (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ) (t : ℝ) :
    jcCreate ⟨fockEvolution k δ lam hcond m t,
      fockEvolution_mem_annihil_domain k δ lam hcond m t⟩ ∈ vnSubspace (m + 2) := by
  rcases (mem_vnSubspace_succ_iff m _).mp (fockEvolution_mem_vnSubspace k δ lam hcond m t) with
    ⟨c₁, c₂, hψ⟩
  have hu := create.domain.smul_mem c₁ (fockState_mem_annihil_domain m)
  have hv := create.domain.smul_mem c₂ (fockState_mem_annihil_domain (m + 1))
  rw [show jcCreate ⟨fockEvolution k δ lam hcond m t,
        fockEvolution_mem_annihil_domain k δ lam hcond m t⟩ =
      jcCreate ⟨jcMk (c₁ • fockState m) (c₂ • fockState (m + 1)), ⟨hu, hv⟩⟩ from
      congrArg jcCreate (Subtype.ext hψ),
    jcCreate_apply hu hv, create_smul_fockState, create_smul_fockState, mem_vnSubspace_succ_iff]
  exact ⟨_, _, rfl⟩

private lemma inner_eq_zero_of_mem_vnSubspace_succ_of_ne {m n : ℕ} (hmn : m ≠ n)
    {ψ φ : JCHilbert} (hψ : ψ ∈ vnSubspace (m + 1)) (hφ : φ ∈ vnSubspace (n + 1)) :
    ⟪ψ, φ⟫_ℂ = 0 := by
  rcases (mem_vnSubspace_succ_iff m ψ).mp hψ with ⟨a₁, b₁, rfl⟩
  rcases (mem_vnSubspace_succ_iff n φ).mp hφ with ⟨a₂, b₂, rfl⟩
  rw [inner_jcMk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_fockState, inner_fockState, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim,
    ite_eq_right_iff.mpr fun h ↦ ((Nat.succ_ne_succ_iff.mpr hmn) h).elim]; ring

/-- Selection rule: $\langle \Psi_m(t), a^- \Psi_n(t) \rangle = 0$ unless $n = m + 1$. -/
theorem inner_fockEvolution_jcAnnihil_eq_zero_of_ne (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) {m n : ℕ} (h : n ≠ m + 1) (t : ℝ) :
    ⟪fockEvolution k δ lam hcond m t, jcAnnihil ⟨fockEvolution k δ lam hcond n t,
        fockEvolution_mem_annihil_domain k δ lam hcond n t⟩⟫_ℂ = 0 := by
  rw [← jcCreate_isFormalAdjoint_jcAnnihil
      ⟨fockEvolution k δ lam hcond m t, fockEvolution_mem_annihil_domain k δ lam hcond m t⟩
      ⟨fockEvolution k δ lam hcond n t, fockEvolution_mem_annihil_domain k δ lam hcond n t⟩]
  exact inner_eq_zero_of_mem_vnSubspace_succ_of_ne (Ne.symm h)
    (jcCreate_fockEvolution_mem_vnSubspace k δ lam hcond m t)
    (fockEvolution_mem_vnSubspace k δ lam hcond n t)

/-- Coherent-state series expansion for $\langle \Psi_\alpha(t), a^- \Psi_\alpha(t) \rangle$. -/
theorem hasSum_inner_coherentEvolution_jcAnnihil (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    HasSum (fun m : ℕ ↦ star (coherentCoeff α m) * coherentCoeff α (m + 1) *
        ⟪fockEvolution k δ lam hcond m t, jcAnnihil ⟨fockEvolution k δ lam hcond (m + 1) t,
          fockEvolution_mem_annihil_domain k δ lam hcond (m + 1) t⟩⟫_ℂ)
      ⟪coherentEvolution k δ lam hcond α t, jcAnnihil ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ := by
  let Ψ := coherentEvolution k δ lam hcond α t
  have hΨ : Ψ ∈ jcAnnihil.domain := coherentEvolution_mem_annihil_domain k δ lam hcond α t
  have hn (n : ℕ) := fockEvolution_mem_annihil_domain k δ lam hcond n t
  have hcol (n : ℕ) : HasSum (fun m : ℕ ↦ star (coherentCoeff α m) *
        ⟪fockEvolution k δ lam hcond m t, jcAnnihil ⟨fockEvolution k δ lam hcond n t, hn n⟩⟫_ℂ)
      ⟪Ψ, jcAnnihil ⟨fockEvolution k δ lam hcond n t, hn n⟩⟫_ℂ := by
    let y := jcAnnihil ⟨fockEvolution k δ lam hcond n t, hn n⟩
    have hs := ((hasSum_coherentEvolution k δ lam hcond α t).map (innerSL ℂ y).toLinearMap
      (innerSL ℂ y).continuous).map Complex.conjCLE.toLinearMap.toAddMonoidHom
      Complex.conjCLE.continuous
    change HasSum (fun m ↦ starRingEnd ℂ
        ⟪y, coherentCoeff α m • fockEvolution k δ lam hcond m t⟫_ℂ) (starRingEnd ℂ ⟪y, Ψ⟫_ℂ) at hs
    rw [inner_conj_symm] at hs
    exact hs.congr_fun fun m ↦ by rw [inner_conj_symm, inner_smul_left]; rfl
  have hzero : ⟪Ψ, jcAnnihil ⟨fockEvolution k δ lam hcond 0 t, hn 0⟩⟫_ℂ = 0 := (hcol 0).unique
    (hasSum_zero.congr_fun fun m ↦ by rw [inner_fockEvolution_jcAnnihil_eq_zero_of_ne k δ lam
      hcond (Nat.zero_ne_add_one m) t, mul_zero])
  have hsucc (m : ℕ) : ⟪Ψ, jcAnnihil ⟨fockEvolution k δ lam hcond (m + 1) t, hn (m + 1)⟩⟫_ℂ =
      star (coherentCoeff α m) * ⟪fockEvolution k δ lam hcond m t,
        jcAnnihil ⟨fockEvolution k δ lam hcond (m + 1) t, hn (m + 1)⟩⟫_ℂ := by
    refine (hcol (m + 1)).unique ((hasSum_ite_eq m _).congr_fun fun j ↦ ?_)
    by_cases hj : j = m
    · subst hj; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, inner_fockEvolution_jcAnnihil_eq_zero_of_ne
        k δ lam hcond (fun h1 ↦ hj (Nat.succ.inj h1).symm) t, mul_zero]
  have hs0 : HasSum (fun n ↦ coherentCoeff α n *
      ⟪Ψ, jcAnnihil ⟨fockEvolution k δ lam hcond n t, hn n⟩⟫_ℂ) ⟪Ψ, jcAnnihil ⟨Ψ, hΨ⟩⟫_ℂ := by
    rw [← jcCreate_isFormalAdjoint_jcAnnihil ⟨Ψ, hΨ⟩ ⟨Ψ, hΨ⟩]
    refine ((hasSum_coherentEvolution k δ lam hcond α t).map
        (innerSL ℂ (jcCreate ⟨Ψ, hΨ⟩)).toLinearMap
        (innerSL ℂ (jcCreate ⟨Ψ, hΨ⟩)).continuous).congr_fun fun n ↦ ?_
    rw [← jcCreate_isFormalAdjoint_jcAnnihil ⟨Ψ, hΨ⟩ ⟨fockEvolution k δ lam hcond n t, hn n⟩]
    exact (inner_smul_right _ _ _).symm
  have hs1 := (hasSum_nat_add_iff' 1).mpr hs0
  rw [Finset.sum_range_one, hzero, mul_zero, sub_zero] at hs1
  exact hs1.congr_fun fun m ↦ by rw [hsucc m]; ring

/-- Conjugate symmetry $\langle \Psi_\alpha(t), a^+ \Psi_\alpha(t) \rangle =
\overline{\langle \Psi_\alpha(t), a^- \Psi_\alpha(t) \rangle}$. -/
theorem inner_coherentEvolution_jcCreate_eq_star (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    ⟪coherentEvolution k δ lam hcond α t, jcCreate ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ =
      star ⟪coherentEvolution k δ lam hcond α t, jcAnnihil ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ :=
  (inner_conj_symm _ _).symm.trans (congrArg star (jcCreate_isFormalAdjoint_jcAnnihil
    ⟨_, coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩
    ⟨_, coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩))

/-- Modulus equality $|\langle \Psi_\alpha(t), a^+ \Psi_\alpha(t) \rangle| =
|\langle \Psi_\alpha(t), a^- \Psi_\alpha(t) \rangle|$ (Fig. 10). -/
theorem norm_inner_coherentEvolution_jcCreate_eq (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    ‖⟪coherentEvolution k δ lam hcond α t, jcCreate ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ‖ =
      ‖⟪coherentEvolution k δ lam hcond α t, jcAnnihil ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ‖ := by
  rw [inner_coherentEvolution_jcCreate_eq_star, norm_star]

/-- First quadrature expectation $\langle \Psi_\alpha(t), x_1 \Psi_\alpha(t) \rangle =
\mathrm{Re}\langle \Psi_\alpha(t), a^- \Psi_\alpha(t) \rangle$. -/
theorem inner_coherentEvolution_quadratureX1 (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    ⟪coherentEvolution k δ lam hcond α t, quadratureX1 ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ =
      ((⟪coherentEvolution k δ lam hcond α t, jcAnnihil ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ).re : ℂ) := by
  let φ := coherentEvolution k δ lam hcond α t
  have hφ := coherentEvolution_mem_annihil_domain k δ lam hcond α t
  have hq : quadratureX1 ⟨φ, hφ⟩ = (1 / 2 : ℂ) • (jcCreate ⟨φ, hφ⟩ + jcAnnihil ⟨φ, hφ⟩) :=
    quadratureX1_apply ⟨φ, hφ⟩
  rw [hq, inner_smul_right, inner_add_right, inner_coherentEvolution_jcCreate_eq_star]
  exact (show ∀ z : ℂ, (1 / 2 : ℂ) * (star z + z) = (z.re : ℂ) from
    fun z ↦ Complex.ext (by simp; ring) (by simp)) _

/-- Second quadrature expectation $\langle \Psi_\alpha(t), x_2 \Psi_\alpha(t) \rangle =
\mathrm{Im}\langle \Psi_\alpha(t), a^- \Psi_\alpha(t) \rangle$. -/
theorem inner_coherentEvolution_quadratureX2 (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    ⟪coherentEvolution k δ lam hcond α t, quadratureX2 ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ =
      ((⟪coherentEvolution k δ lam hcond α t, jcAnnihil ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ).im : ℂ) := by
  let φ := coherentEvolution k δ lam hcond α t
  have hφ := coherentEvolution_mem_annihil_domain k δ lam hcond α t
  have hq : quadratureX2 ⟨φ, hφ⟩ =
      (1 / (2 * Complex.I)) • (jcAnnihil ⟨φ, hφ⟩ - jcCreate ⟨φ, hφ⟩) :=
    quadratureX2_apply ⟨φ, hφ⟩
  rw [hq, inner_smul_right, inner_sub_right, inner_coherentEvolution_jcCreate_eq_star,
    show ∀ z : ℂ, z - star z = 2 * Complex.I * (z.im : ℂ) from fun z ↦
      Complex.ext (by simp) (by simp; ring),
    ← mul_assoc, one_div_mul_cancel (by simp [Complex.I_ne_zero]), one_mul]

/-- Initial annihilation expectation $\langle \Psi_\alpha(0), a^- \Psi_\alpha(0) \rangle =
\alpha$. -/
theorem inner_coherentEvolution_jcAnnihil_zero (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) :
    ⟪coherentEvolution k δ lam hcond α 0, jcAnnihil ⟨coherentEvolution k δ lam hcond α 0,
        coherentEvolution_mem_annihil_domain k δ lam hcond α 0⟩⟫_ℂ = α := by
  have hα : coherentState α ∈ annihil.domain := coherentState_mem_annihil_domain α
  have h0 : (0 : SymFock ℂ) ∈ annihil.domain := annihil.domain.zero_mem
  have heq : (⟨coherentEvolution k δ lam hcond α 0,
      coherentEvolution_mem_annihil_domain k δ lam hcond α 0⟩ : jcAnnihil.domain) =
      ⟨jcMk (coherentState α) 0, ⟨hα, h0⟩⟩ :=
    Subtype.ext ((coherentEvolution_zero k δ lam hcond α).trans (coherentInitial_def α))
  rw [heq, jcAnnihil_apply hα h0, annihil_coherentState,
    show annihil ⟨0, h0⟩ = 0 from annihil.map_zero,
    coherentEvolution_zero, coherentInitial_def, inner_jcMk, inner_zero_left, add_zero,
    inner_smul_right, inner_self_eq_norm_sq_to_K, norm_coherentState]
  simp

/-- Initial creation expectation $\langle \Psi_\alpha(0), a^+ \Psi_\alpha(0) \rangle =
\overline{\alpha}$. -/
theorem inner_coherentEvolution_jcCreate_zero (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) :
    ⟪coherentEvolution k δ lam hcond α 0, jcCreate ⟨coherentEvolution k δ lam hcond α 0,
        coherentEvolution_mem_annihil_domain k δ lam hcond α 0⟩⟫_ℂ = star α := by
  rw [inner_coherentEvolution_jcCreate_eq_star, inner_coherentEvolution_jcAnnihil_zero]

/-- Initial first quadrature expectation $\langle \Psi_\alpha(0), x_1 \Psi_\alpha(0) \rangle =
\mathrm{Re}\,\alpha$. -/
theorem inner_coherentEvolution_quadratureX1_zero (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) :
    ⟪coherentEvolution k δ lam hcond α 0, quadratureX1 ⟨coherentEvolution k δ lam hcond α 0,
        coherentEvolution_mem_annihil_domain k δ lam hcond α 0⟩⟫_ℂ = (α.re : ℂ) := by
  rw [inner_coherentEvolution_quadratureX1, inner_coherentEvolution_jcAnnihil_zero]

/-- Initial second quadrature expectation $\langle \Psi_\alpha(0), x_2 \Psi_\alpha(0) \rangle =
\mathrm{Im}\,\alpha$. -/
theorem inner_coherentEvolution_quadratureX2_zero (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) :
    ⟪coherentEvolution k δ lam hcond α 0, quadratureX2 ⟨coherentEvolution k δ lam hcond α 0,
        coherentEvolution_mem_annihil_domain k δ lam hcond α 0⟩⟫_ℂ = (α.im : ℂ) := by
  rw [inner_coherentEvolution_quadratureX2, inner_coherentEvolution_jcAnnihil_zero]

/-- Coherent-state series expansion for $\langle \Psi_\alpha(t), a^+ \Psi_\alpha(t) \rangle$. -/
theorem hasSum_inner_coherentEvolution_jcCreate (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    HasSum (fun m : ℕ ↦ coherentCoeff α m * star (coherentCoeff α (m + 1)) *
        star ⟪fockEvolution k δ lam hcond m t, jcAnnihil ⟨fockEvolution k δ lam hcond (m + 1) t,
          fockEvolution_mem_annihil_domain k δ lam hcond (m + 1) t⟩⟫_ℂ)
      ⟪coherentEvolution k δ lam hcond α t, jcCreate ⟨coherentEvolution k δ lam hcond α t,
        coherentEvolution_mem_annihil_domain k δ lam hcond α t⟩⟫_ℂ := by
  have hs := (hasSum_inner_coherentEvolution_jcAnnihil k δ lam hcond α t).map
    Complex.conjCLE.toLinearMap.toAddMonoidHom Complex.conjCLE.continuous
  change HasSum (fun m : ℕ ↦ star _) (star _) at hs
  rw [← inner_coherentEvolution_jcCreate_eq_star] at hs
  refine hs.congr_fun fun m ↦ ?_
  simp only [star_mul, star_star]
  ring

/-! ### 4. Four-Mode Bohr Frequencies and Section 4 Eqs. (4.1)--(4.2) -/

/-- First field Bohr frequency $\omega_1(n)$. -/
def fieldFreqOne (k : ℤ) (δ lam n : ℝ) : ℝ :=
  1 + Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) +
    Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2)
/-- Second field Bohr frequency $\omega_2(n)$. -/
def fieldFreqTwo (k : ℤ) (δ lam n : ℝ) : ℝ :=
  1 + Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) -
    Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2)
theorem fieldFreqOne_def (k : ℤ) (δ lam n : ℝ) : fieldFreqOne k δ lam n =
    1 + Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) +
      Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2) := by rfl
theorem fieldFreqTwo_def (k : ℤ) (δ lam n : ℝ) : fieldFreqTwo k δ lam n =
    1 + Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) -
      Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2) := by rfl

private lemma sq_add_nat_add_eq (k : ℤ) (δ lam : ℝ) (m : ℕ) :
    δ ^ 2 + ((m : ℝ) + 1 + (k : ℝ)) * lam ^ 2 = δ ^ 2 + ((k : ℝ) + ((m : ℝ) + 1)) * lam ^ 2 ∧
    δ ^ 2 + ((m : ℝ) + 1 + 1 + (k : ℝ)) * lam ^ 2 =
      δ ^ 2 + ((k : ℝ) + ((m : ℝ) + 1) + 1) * lam ^ 2 := ⟨by ring, by ring⟩

/-- Bohr frequency $\tilde\varepsilon_{m+2}^+ - \tilde\varepsilon_{m+1}^- = \omega_1(m+1)$. -/
theorem partnerEigval_diff_pos_neg {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ) :
    partnerEigval k δ lam (some (m + 1, true)) - partnerEigval k δ lam (some (m, false)) =
      fieldFreqOne k δ lam ((m : ℝ) + 1) := by
  rw [partnerEigval_some_true hcond, partnerEigval_some_false hcond, fieldFreqOne_def]; push_cast
  rw [(sq_add_nat_add_eq k δ lam m).1, (sq_add_nat_add_eq k δ lam m).2]; ring

/-- Bohr frequency $\tilde\varepsilon_{m+2}^- - \tilde\varepsilon_{m+1}^- = \omega_2(m+1)$. -/
theorem partnerEigval_diff_neg_neg {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ) :
    partnerEigval k δ lam (some (m + 1, false)) - partnerEigval k δ lam (some (m, false)) =
      fieldFreqTwo k δ lam ((m : ℝ) + 1) := by
  rw [partnerEigval_some_false hcond, partnerEigval_some_false hcond, fieldFreqTwo_def]; push_cast
  rw [(sq_add_nat_add_eq k δ lam m).1, (sq_add_nat_add_eq k δ lam m).2]; ring

/-- Bohr frequency $\tilde\varepsilon_{m+2}^+ - \tilde\varepsilon_{m+1}^+ = 2-\omega_2(m+1)$. -/
theorem partnerEigval_diff_pos_pos {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ) :
    partnerEigval k δ lam (some (m + 1, true)) - partnerEigval k δ lam (some (m, true)) =
      2 - fieldFreqTwo k δ lam ((m : ℝ) + 1) := by
  rw [partnerEigval_some_true hcond, partnerEigval_some_true hcond, fieldFreqTwo_def]; push_cast
  rw [(sq_add_nat_add_eq k δ lam m).1, (sq_add_nat_add_eq k δ lam m).2]; ring

/-- Bohr frequency $\tilde\varepsilon_{m+2}^- - \tilde\varepsilon_{m+1}^+ = 2-\omega_1(m+1)$. -/
theorem partnerEigval_diff_neg_pos {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ) :
    partnerEigval k δ lam (some (m + 1, false)) - partnerEigval k δ lam (some (m, true)) =
      2 - fieldFreqOne k δ lam ((m : ℝ) + 1) := by
  rw [partnerEigval_some_false hcond, partnerEigval_some_true hcond, fieldFreqOne_def]; push_cast
  rw [(sq_add_nat_add_eq k δ lam m).1, (sq_add_nat_add_eq k δ lam m).2]; ring

/-- Ground-to-first-excited upper Bohr frequency
$\tilde\varepsilon_1^+ - \tilde\varepsilon_0^- = \omega_1(0)$. -/
theorem partnerEigval_diff_one_pos_none {k : ℤ} {δ lam : ℝ}
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    partnerEigval k δ lam (some (0, true)) - partnerEigval k δ lam none =
      fieldFreqOne k δ lam 0 := by
  rw [partnerEigval_some_true hcond, partnerEigval_none, fieldFreqOne_def]
  rw [show δ ^ 2 + (((0 : ℕ) : ℝ) + 1 + (k : ℝ)) * lam ^ 2 =
      δ ^ 2 + ((k : ℝ) + 0 + 1) * lam ^ 2 by push_cast; ring,
    show δ ^ 2 + (k : ℝ) * lam ^ 2 = δ ^ 2 + ((k : ℝ) + 0) * lam ^ 2 by ring]
  push_cast; ring

/-- Ground-to-first-excited lower Bohr frequency
$\tilde\varepsilon_1^- - \tilde\varepsilon_0^- = \omega_2(0)$. -/
theorem partnerEigval_diff_one_neg_none {k : ℤ} {δ lam : ℝ}
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    partnerEigval k δ lam (some (0, false)) - partnerEigval k δ lam none =
      fieldFreqTwo k δ lam 0 := by
  rw [partnerEigval_some_false hcond, partnerEigval_none, fieldFreqTwo_def]
  rw [show δ ^ 2 + (((0 : ℕ) : ℝ) + 1 + (k : ℝ)) * lam ^ 2 =
      δ ^ 2 + ((k : ℝ) + 0 + 1) * lam ^ 2 by push_cast; ring,
    show δ ^ 2 + (k : ℝ) * lam ^ 2 = δ ^ 2 + ((k : ℝ) + 0) * lam ^ 2 by ring]
  push_cast; ring

private lemma annihil_smul_fockState_succ (c : ℂ) (n : ℕ)
    (h : c • fockState (n + 1) ∈ annihil.domain) : annihil ⟨c • fockState (n + 1), h⟩ =
      (c * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) • fockState n := by
  rw [show (⟨c • fockState (n + 1), h⟩ : annihil.domain) =
    c • ⟨fockState (n + 1), fockState_mem_annihil_domain (n + 1)⟩ from rfl,
    annihil.map_smul, annihil_fockState_succ, smul_smul]

private lemma inner_partnerBasis_jcAnnihil_succ (k : ℤ) (δ lam : ℝ) (m : ℕ) (b₁ b₂ : Bool) :
    let Δk := Real.sqrt (δ ^ 2 + k * lam ^ 2)
    let cm := dressedCos Δk lam m; let sm := dressedSin Δk lam m
    let cm1 := dressedCos Δk lam (m + 1); let sm1 := dressedSin Δk lam (m + 1)
    let r1 := Real.sqrt ((m : ℝ) + 1); let r2 := Real.sqrt ((m : ℝ) + 2)
    ⟪partnerBasis k δ lam (some (m, b₁)), jcAnnihil ⟨partnerBasis k δ lam (some (m + 1, b₂)),
      jcDomain_le_annihil_domain (partnerBasis_mem_jcDomain k δ lam (some (m + 1, b₂)))⟩⟫_ℂ =
      match b₁, b₂ with
      | true, true => ((cm * cm1 * r1 + sm * sm1 * r2 : ℝ) : ℂ)
      | true, false => ((cm * sm1 * r1 - sm * cm1 * r2 : ℝ) : ℂ)
      | false, true => ((sm * cm1 * r1 - cm * sm1 * r2 : ℝ) : ℂ)
      | false, false => ((sm * sm1 * r1 + cm * cm1 * r2 : ℝ) : ℂ) := by
  intro Δk cm sm cm1 sm1 r1 r2
  have heq : jcAnnihil ⟨partnerBasis k δ lam (some (m + 1, b₂)),
      jcDomain_le_annihil_domain (partnerBasis_mem_jcDomain k δ lam (some (m + 1, b₂)))⟩ =
      jcAnnihil ⟨dressedVec Δk lam (some (m + 1, b₂)),
        jcDomain_le_annihil_domain (dressedVec_mem_jcDomain Δk lam (some (m + 1, b₂)))⟩ :=
    congrArg jcAnnihil (Subtype.ext (coe_partnerBasis k δ lam (some (m + 1, b₂))))
  rw [coe_partnerBasis k δ lam (some (m, b₁)), heq]
  cases b₁ <;> cases b₂ <;>
    · simp only [dressedVec_some_true, dressedVec_some_false]
      rw [jcAnnihil_apply (annihil.domain.smul_mem _ (fockState_mem_annihil_domain (m + 1)))
          (annihil.domain.smul_mem _ (fockState_mem_annihil_domain (m + 2))),
        annihil_smul_fockState_succ _ m, annihil_smul_fockState_succ _ (m + 1), inner_jcMk,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_fockState, inner_fockState]
      simp only [↓reduceIte, mul_one, map_neg, Complex.conj_ofReal]
      rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]; push_cast; ring

/-- Exact four-frequency oscillatory expansion of
$\langle \Psi_m(t), a^- \Psi_{m+1}(t) \rangle$. -/
theorem inner_fockEvolution_jcAnnihil_succ (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (m : ℕ) (t : ℝ) :
    let Δk := Real.sqrt (δ ^ 2 + k * lam ^ 2)
    let cm := dressedCos Δk lam m; let sm := dressedSin Δk lam m
    let cm1 := dressedCos Δk lam (m + 1); let sm1 := dressedSin Δk lam (m + 1)
    let r1 := Real.sqrt ((m : ℝ) + 1); let r2 := Real.sqrt ((m : ℝ) + 2)
    ⟪fockEvolution k δ lam hcond m t, jcAnnihil ⟨fockEvolution k δ lam hcond (m + 1) t,
        fockEvolution_mem_annihil_domain k δ lam hcond (m + 1) t⟩⟫_ℂ =
      ((cm * cm1 * (cm * cm1 * r1 + sm * sm1 * r2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 - fieldFreqTwo k δ lam ((m : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)) +
      ((cm * sm1 * (cm * sm1 * r1 - sm * cm1 * r2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 - fieldFreqOne k δ lam ((m : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)) +
      ((sm * cm1 * (sm * cm1 * r1 - cm * sm1 * r2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((fieldFreqOne k δ lam ((m : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)) +
      ((sm * sm1 * (sm * sm1 * r1 + cm * cm1 * r2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((fieldFreqTwo k δ lam ((m : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)) := by
  intro Δk cm sm cm1 sm1 r1 r2
  let ep (n : ℕ) (b : Bool) : ℂ :=
    Complex.exp (-Complex.I * (t : ℂ) * (partnerEigval k δ lam (some (n, b)) : ℂ))
  have hm (b : Bool) : partnerBasis k δ lam (some (m + 1, b)) ∈ jcAnnihil.domain :=
    jcDomain_le_annihil_domain (partnerBasis_mem_jcDomain k δ lam (some (m + 1, b)))
  have hrhs := congrArg jcAnnihil
    (Subtype.ext (fockEvolution_eq_dressed k δ lam hcond (m + 1) t) :
      (⟨_, fockEvolution_mem_annihil_domain k δ lam hcond (m + 1) t⟩ : jcAnnihil.domain) =
        ((cm1 : ℂ) * ep (m + 1) true) • ⟨_, hm true⟩ +
        ((sm1 : ℂ) * ep (m + 1) false) • ⟨_, hm false⟩)
  rw [hrhs, jcAnnihil.map_add, jcAnnihil.map_smul, jcAnnihil.map_smul]
  conv_lhs => rw [fockEvolution_eq_dressed k δ lam hcond m t]
  simp_rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have hb := inner_partnerBasis_jcAnnihil_succ k δ lam m; dsimp only at hb
  rw [hb true true, hb true false, hb false true, hb false false]
  have hphase (b₁ b₂ : Bool) : starRingEnd ℂ (ep m b₁) * ep (m + 1) b₂ =
      Complex.exp (-Complex.I * ((partnerEigval k δ lam (some (m + 1, b₂)) -
        partnerEigval k δ lam (some (m, b₁)) : ℝ) : ℂ) * (t : ℂ)) := by
    rw [show starRingEnd ℂ (ep m b₁) = Complex.exp (Complex.I * (t : ℂ) *
      (partnerEigval k δ lam (some (m, b₁)) : ℂ)) by rw [← Complex.exp_conj]; simp,
      ← Complex.exp_add]; congr 1; push_cast; ring
  have hprod (a b : ℝ) (c1 c2 x : ℂ) :
      (a : ℂ) * c1 * ((b : ℂ) * c2 * x) = (a : ℂ) * (b : ℂ) * (c1 * c2) * x := by ring
  simp only [map_mul, Complex.conj_ofReal]
  rw [hprod, hprod, hprod, hprod, hphase true true, hphase true false, hphase false true,
    hphase false false, partnerEigval_diff_pos_pos hcond m, partnerEigval_diff_neg_pos hcond m,
    partnerEigval_diff_pos_neg hcond m, partnerEigval_diff_neg_neg hcond m]
  push_cast; ring

/-- Photon-number derivative $d\omega_1 / dn$ of the first Bohr frequency. -/
def fieldFreqOneDeriv (k : ℤ) (δ lam n : ℝ) : ℝ :=
  lam ^ 2 / (2 * Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2)) +
    lam ^ 2 / (2 * Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2))
theorem fieldFreqOneDeriv_def (k : ℤ) (δ lam n : ℝ) : fieldFreqOneDeriv k δ lam n =
    lam ^ 2 / (2 * Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2)) +
      lam ^ 2 / (2 * Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2)) := by rfl

/-- Classical field oscillation period $T_{\mathrm{cl}} = 2\pi / \omega_2(n)$. -/
def fieldClassicalPeriod (k : ℤ) (δ lam n : ℝ) : ℝ := 2 * Real.pi / fieldFreqTwo k δ lam n
/-- Field revival period $T_{\mathrm{rev}} = 2\pi / (d\omega_1 / dn)$. -/
def fieldRevivalPeriod (k : ℤ) (δ lam n : ℝ) : ℝ := 2 * Real.pi / fieldFreqOneDeriv k δ lam n
theorem fieldClassicalPeriod_def (k : ℤ) (δ lam n : ℝ) :
    fieldClassicalPeriod k δ lam n = 2 * Real.pi / fieldFreqTwo k δ lam n := by rfl
theorem fieldRevivalPeriod_def (k : ℤ) (δ lam n : ℝ) :
    fieldRevivalPeriod k δ lam n = 2 * Real.pi / fieldFreqOneDeriv k δ lam n := by rfl

/-- Exact derivative $d\omega_1 / dn$ when both square-root arguments are strictly positive. -/
theorem hasDerivAt_fieldFreqOne {k : ℤ} {δ lam n : ℝ}
    (h₁ : 0 < δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) (h₂ : 0 < δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2) :
    HasDerivAt (fieldFreqOne k δ lam) (fieldFreqOneDeriv k δ lam n) n := by
  have hd₀ : HasDerivAt (fun x : ℝ ↦ δ ^ 2 + ((k : ℝ) + x) * lam ^ 2) (lam ^ 2) n := by
    simpa using (((hasDerivAt_id n).const_add (k : ℝ)).mul_const (lam ^ 2)).const_add (δ ^ 2)
  have hd₁ : HasDerivAt (fun x : ℝ ↦ δ ^ 2 + ((k : ℝ) + x + 1) * lam ^ 2) (lam ^ 2) n := by
    simpa using
      ((((hasDerivAt_id n).const_add (k : ℝ)).add_const 1).mul_const (lam ^ 2)).const_add (δ ^ 2)
  exact ((hd₀.sqrt h₁.ne').const_add 1).fun_add (hd₁.sqrt h₂.ne')

/-- Positivity of $\omega_2(n)$ when $\lambda^2 < \sqrt{\delta^2+(k+n)\lambda^2} +
\sqrt{\delta^2+(k+n+1)\lambda^2}$. -/
theorem fieldFreqTwo_pos {k : ℤ} {δ lam n : ℝ}
    (h₀ : 0 ≤ δ ^ 2 + ((k : ℝ) + n) * lam ^ 2)
    (hlt : lam ^ 2 < Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) +
      Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2)) : 0 < fieldFreqTwo k δ lam n := by
  set r1 := Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2)
  set r2 := Real.sqrt (δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2)
  rw [fieldFreqTwo_def]
  nlinarith [lt_of_le_of_lt (sq_nonneg lam) hlt, Real.sq_sqrt h₀,
    Real.sq_sqrt (show 0 ≤ δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2 by nlinarith [sq_nonneg lam]),
    show (r2 - r1) * (r1 + r2) = r2 ^ 2 - r1 ^ 2 by ring]

private lemma fieldFreqTwo_pos_of_lt_sq {k : ℤ} {δ lam n : ℝ}
    (hsq : δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2 <
      (Real.sqrt (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) + 1) ^ 2) : 0 < fieldFreqTwo k δ lam n := by
  have hlt := (Real.sqrt_lt' (by positivity)).mpr hsq; rw [fieldFreqTwo_def]; linarith

/-- Positivity of $\omega_2(n)$ when $\lambda^2 \le 1$ and $\delta^2 + (k+n)\lambda^2 > 0$. -/
theorem fieldFreqTwo_pos_of_sq_le_one {k : ℤ} {δ lam n : ℝ}
    (h₀ : 0 < δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) (hle : lam ^ 2 ≤ 1) :
    0 < fieldFreqTwo k δ lam n :=
  fieldFreqTwo_pos_of_lt_sq (by have := Real.sqrt_pos.mpr h₀; nlinarith [Real.sq_sqrt h₀.le])

/-- Positivity of $\omega_2(n)$ when $|\lambda| < 1$ and $\delta^2 + (k+n)\lambda^2 \ge 0$. -/
theorem fieldFreqTwo_pos_of_abs_lt_one {k : ℤ} {δ lam n : ℝ}
    (h₀ : 0 ≤ δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) (hlt : |lam| < 1) :
    0 < fieldFreqTwo k δ lam n :=
  fieldFreqTwo_pos_of_lt_sq (by
    have : lam ^ 2 < 1 := by nlinarith [abs_lt.mp hlt]
    have := Real.sqrt_nonneg (δ ^ 2 + ((k : ℝ) + n) * lam ^ 2); nlinarith [Real.sq_sqrt h₀])

/-- Positivity of $d\omega_1 / dn$ for $\lambda \ne 0$ and strictly positive radicands. -/
theorem fieldFreqOneDeriv_pos {k : ℤ} {δ lam n : ℝ} (hlam : lam ≠ 0)
    (h₁ : 0 < δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) (h₂ : 0 < δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2) :
    0 < fieldFreqOneDeriv k δ lam n :=
  add_pos (div_pos (sq_pos_iff.mpr hlam) (mul_pos two_pos (Real.sqrt_pos.mpr h₁)))
    (div_pos (sq_pos_iff.mpr hlam) (mul_pos two_pos (Real.sqrt_pos.mpr h₂)))

/-- Positivity of the classical period $T_{\mathrm{cl}}$ when $\omega_2(n) > 0$. -/
theorem fieldClassicalPeriod_pos {k : ℤ} {δ lam n : ℝ} (hpos : 0 < fieldFreqTwo k δ lam n) :
    0 < fieldClassicalPeriod k δ lam n := div_pos (mul_pos two_pos Real.pi_pos) hpos

/-- Positivity of $T_{\mathrm{rev}}$ for $\lambda \ne 0$ and strictly positive radicands. -/
theorem fieldRevivalPeriod_pos {k : ℤ} {δ lam n : ℝ} (hlam : lam ≠ 0)
    (h₁ : 0 < δ ^ 2 + ((k : ℝ) + n) * lam ^ 2) (h₂ : 0 < δ ^ 2 + ((k : ℝ) + n + 1) * lam ^ 2) :
    0 < fieldRevivalPeriod k δ lam n :=
  div_pos (mul_pos two_pos Real.pi_pos) (fieldFreqOneDeriv_pos hlam h₁ h₂)

/-- Non-vacuity and parameter admissibility witness ($\delta = 4$, $\lambda = 1$, $\alpha = 9$,
$k \in \{0, 8\}$) for the four-mode field quadrature and revival-period regime. -/
theorem figs_seven_to_eleven_params_nonempty :
    ∀ k : ℤ, k = 0 ∨ k = 8 → 0 ≤ (4 : ℝ) ^ 2 + (k : ℝ) * (1 : ℝ) ^ 2 ∧
        0 < fieldFreqTwo k 4 1 (‖(9 : ℂ)‖ ^ 2) ∧ 0 < fieldClassicalPeriod k 4 1 (‖(9 : ℂ)‖ ^ 2) ∧
        0 < fieldRevivalPeriod k 4 1 (‖(9 : ℂ)‖ ^ 2) := by
  intro k hk
  have hcond : 0 ≤ (4 : ℝ) ^ 2 + (k : ℝ) * (1 : ℝ) ^ 2 := by
    rcases hk with rfl | rfl <;> norm_num
  rw [show ‖(9 : ℂ)‖ ^ 2 = (81 : ℝ) by norm_num]
  have h₁ : 0 < (4 : ℝ) ^ 2 + ((k : ℝ) + 81) * (1 : ℝ) ^ 2 := by linarith
  have hw2 := fieldFreqTwo_pos_of_sq_le_one h₁ (by norm_num)
  exact ⟨hcond, hw2, fieldClassicalPeriod_pos hw2,
    fieldRevivalPeriod_pos one_ne_zero h₁ (by linarith)⟩

/-- Witness that the Figure 9(b) detuning $\Delta = 5.2$ ($\delta = 4$, $\lambda = 1$) does not
arise from any integer $k$-SUSY partner Hamiltonian. -/
theorem fig9b_non_partner_witness : ∀ k : ℤ, (4 : ℝ) ^ 2 + (k : ℝ) * 1 ^ 2 ≠ (5.2 : ℝ) ^ 2 := by
  intro k hk
  have h1 : (11 : ℝ) < (k : ℝ) := by linarith
  have h2 : (k : ℝ) < (12 : ℝ) := by linarith
  have h1z : (11 : ℤ) < k := by exact_mod_cast h1
  have h2z : k < (12 : ℤ) := by exact_mod_cast h2
  omega

end Papers.arxiv_2512_12647

end
