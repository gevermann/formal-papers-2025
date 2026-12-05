module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2502_02432.Defs

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Jacobi Theta Functions, Eisenstein Series, and Partition Traces

This module defines the modular and $q$-series objects studied in
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`):

1. **Jacobi theta functions and Jacobi forms**: the standard Jacobi theta function
   $\theta(z; \tau)$, the product function $\Theta(z; \tau)$, the modified nonholomorphic theta
   function $\widetilde{\Theta}(z; \tau)$, and the holomorphic Jacobi form predicate `IsJacobiForm`.
2. **Eisenstein series, Witten genus series, partition traces, and Ramanujan's $U_{2k}(q)$**:
   $G_{2k}(\tau)$, $E_{2j}(\tau)$, $G_2^\star(\tau)$, $Q_W(z)$, partition Eisenstein products
   $G_\lambda(\tau)$ and $E_\lambda(\tau)$, traces $\mathrm{Tr}_k(\phi; \tau)$ and
   $\mathrm{Tr}_k^{(E)}(\phi; \tau)$, partition weights $\phi_{\widehat{A}}$, $\phi_L$, and
   $\phi_U$, and Ramanujan's $q$-series $U_{2k}(q)$.

## Main declarations

* `Papers.arxiv_2502_02432.jacobiThetaStd`, `Papers.arxiv_2502_02432.thetaProd`,
  `Papers.arxiv_2502_02432.thetaMod`, `Papers.arxiv_2502_02432.IsJacobiForm`: theta
  functions and holomorphic Jacobi forms.
* `Papers.arxiv_2502_02432.eisensteinG`, `Papers.arxiv_2502_02432.eisensteinE`,
  `Papers.arxiv_2502_02432.eisensteinG2Star`, `Papers.arxiv_2502_02432.wittenCharSeries`,
  `Papers.arxiv_2502_02432.partitionEisensteinG`,
  `Papers.arxiv_2502_02432.partitionEisensteinE`, `Papers.arxiv_2502_02432.partitionTrace`,
  `Papers.arxiv_2502_02432.partitionTraceE`, `Papers.arxiv_2502_02432.quasimodularGenus`,
  `Papers.arxiv_2502_02432.aHatQuasimodular`, `Papers.arxiv_2502_02432.lGenusQuasimodular`,
  `Papers.arxiv_2502_02432.phiAHat`, `Papers.arxiv_2502_02432.phiL`,
  `Papers.arxiv_2502_02432.phiU`, `Papers.arxiv_2502_02432.ramanujanU`: Eisenstein series,
  Witten series, partition traces, and Ramanujan's $U_{2k}(q)$ series.

## Source correspondence

Corresponds to Section 1 (equations `(1.4)`, `(1.10)`–`(1.13)`, `(1.15)`, `(1.17)`–`(1.22)`) and
Section 2.1 (equation `(2.1)`) of `GenusJacobi_Revision.tex`.

## Formalization notes

In `GenusJacobi_Revision.tex` (Section 1, equation `(1.20)`, line 468), $E_{2j}(\tau)$ is written
as $\frac{2j}{B_{2j}} G_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty \sigma_{2j-1}(n) q^n$,
whose middle and right-hand expressions differ by a sign under equation `(1.10)`; `eisensteinE`
defines the canonical standard normalized Eisenstein series $1 - \frac{4j}{B_{2j}}
\sum_{n=1}^\infty \sigma_{2j-1}(n) q^n = -\frac{2j}{B_{2j}} G_{2j}(\tau)$ (see
`Papers.arxiv_2502_02432.Errata` for the sign discrepancy and its consequences for Theorem 1.5).
In equation `(1.18)` (line 423), $\phi_L(\lambda)$ is printed with exponent $m_k$ instead of $m_j$;
`phiL` uses the intended exponent $m_j$ (see `Papers.arxiv_2502_02432.errata_phiL_literal_ne`).
In Section 2.1 (line 571), $\theta(z; \tau)$ is restated with $q^{n^2}$ in place of $q^{n^2 / 2}$
from Section 1 (line 267); `jacobiThetaStd` follows the Section 1 definition
$\sum_{n \in \mathbb{Z}} u^n q^{n^2 / 2}$.
-/

@[expose] public section

namespace Papers.arxiv_2502_02432

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Nat PowerSeries Real UpperHalfPlane

/-! ### 1. Jacobi Theta Functions and Holomorphic Jacobi Forms -/

noncomputable section ThetaAndJacobi

/-- Standard Jacobi theta function $\theta(z; \tau) := \sum_{n \in \mathbb{Z}} u^n q^{n^2/2}$
with $u = e^{2\pi i z}$ and $q = e^{2\pi i \tau}$ (Section 1, line 267). -/
def jacobiThetaStd (z : ℂ) (τ : ℍ) : ℂ :=
  jacobiTheta₂ z τ

/-- Definitional formula for `jacobiThetaStd`. -/
theorem jacobiThetaStd_def (z : ℂ) (τ : ℍ) :
    jacobiThetaStd z τ = jacobiTheta₂ z τ := rfl

/-- Series expansion $\theta(z; \tau) = \sum_{n \in \mathbb{Z}} e^{2\pi i n z + \pi i n^2 \tau}$. -/
theorem jacobiThetaStd_eq_tsum (z : ℂ) (τ : ℍ) :
    jacobiThetaStd z τ =
      ∑' n : ℤ, cexp (2 * π * Complex.I * n * z + π * Complex.I * n ^ 2 * τ) := rfl

/-- Infinite-product theta function
$\Theta(z; \tau) := (u^{1/2} - u^{-1/2})
\prod_{n \ge 1} \frac{(1 - u q^n)(1 - u^{-1} q^n)}{(1 - q^n)^2}$
(equation `(2.1)`). -/
def thetaProd (z : ℂ) (τ : ℍ) : ℂ :=
  (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
    ∏' n : ℕ,
      ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)

/-- Definitional formula for `thetaProd`. -/
theorem thetaProd_def (z : ℂ) (τ : ℍ) :
    thetaProd z τ =
      (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
        ∏' n : ℕ,
          ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
              (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2) := rfl

/-- Modified nonholomorphic Jacobi theta function
$\widetilde{\Theta}(z; \tau) := \exp\bigl(\frac{\pi}{2}\frac{z^2}{\mathrm{Im}(\tau)}\bigr)
u^{1/2} q^{1/8} \frac{\theta(z + \tau/2 + 1/2; \tau)}{\eta(\tau)^3}$
(equation `(1.4)`). -/
def thetaMod (z : ℂ) (τ : ℍ) : ℂ :=
  cexp (π / 2 * (z ^ 2 / (τ.im : ℂ))) *
    (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
      jacobiThetaStd (z + (τ : ℂ) / 2 + 1 / 2) τ / ModularForm.eta τ ^ 3)

/-- Definitional formula for `thetaMod`. -/
theorem thetaMod_def (z : ℂ) (τ : ℍ) :
    thetaMod z τ =
      cexp (π / 2 * (z ^ 2 / (τ.im : ℂ))) *
        (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
          jacobiThetaStd (z + (τ : ℂ) / 2 + 1 / 2) τ / ModularForm.eta τ ^ 3) := rfl

/-- Holomorphic Jacobi form for $\mathrm{SL}_2(\mathbb{Z})$ of integer weight $k$ and index $m$
(Section 2.1, conditions (1)–(3)): separate holomorphicity in $\tau \in \mathbb{H}$ and
$z \in \mathbb{C}$ (equivalently, joint holomorphicity on $\mathbb{C} \times \mathbb{H}$ by
Hartogs' theorem, matching `TauCeti.IsWeakJacobiFormZero`), weight-$k$ index-$m$ modular
transformation under $\mathrm{SL}_2(\mathbb{Z})$, elliptic quasi-periodicity under
$\mathbb{Z}\tau + \mathbb{Z}$, and a Fourier expansion
$F(z; \tau) = \sum_{n \ge 0} \sum_{r^2 \le 4mn} b(n, r) q^n u^r$. -/
def IsJacobiForm (k m : ℤ) (F : ℂ → ℍ → ℂ) : Prop :=
  (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ F z (UpperHalfPlane.ofComplex τ)) {τ : ℂ | 0 < τ.im}) ∧
  (∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ F z τ)) ∧
  (∀ (γ : SL(2, ℤ)) (z : ℂ) (τ : ℍ),
    F (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) (γ • τ) =
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k *
        cexp (2 * π * Complex.I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * F z τ) ∧
  (∀ (a b : ℤ) (z : ℂ) (τ : ℍ),
    F (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) τ =
      cexp (-2 * π * Complex.I * (m : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * z)) * F z τ) ∧
  ∃ c : ℕ → ℤ → ℂ,
    (∀ n : ℕ, ∀ r : ℤ, 4 * m * (n : ℤ) < r ^ 2 → c n r = 0) ∧
    TauCeti.IsWeakJacobiExpansion (fun τ z ↦ F z τ) c

/-- Definitional unfolding of `IsJacobiForm`. -/
@[simp, grind =]
theorem isJacobiForm_iff (k m : ℤ) (F : ℂ → ℍ → ℂ) :
    IsJacobiForm k m F ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ F z (UpperHalfPlane.ofComplex τ))
        {τ : ℂ | 0 < τ.im}) ∧
      (∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ F z τ)) ∧
      (∀ (γ : SL(2, ℤ)) (z : ℂ) (τ : ℍ),
        F (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) (γ • τ) =
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k *
            cexp (2 * π * Complex.I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
              ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * F z τ) ∧
      (∀ (a b : ℤ) (z : ℂ) (τ : ℍ),
        F (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) τ =
          cexp (-2 * π * Complex.I * (m : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * z)) * F z τ) ∧
      ∃ c : ℕ → ℤ → ℂ,
        (∀ n : ℕ, ∀ r : ℤ, 4 * m * (n : ℤ) < r ^ 2 → c n r = 0) ∧
        TauCeti.IsWeakJacobiExpansion (fun τ z ↦ F z τ) c := Iff.rfl

/-- Every holomorphic Jacobi form of weight $0$ and index $m \in \mathbb{N}$ is in particular a
weight-$0$ weak Jacobi form in the sense of `TauCeti.IsWeakJacobiFormZero`. -/
theorem IsJacobiForm.to_isWeakJacobiFormZero {m : ℕ} {F : ℂ → ℍ → ℂ}
    (hF : IsJacobiForm 0 (m : ℤ) F) : TauCeti.IsWeakJacobiFormZero m (fun τ z ↦ F z τ) := by
  obtain ⟨hτ, hz, hmod, hell, c, _, hexp⟩ := hF
  exact (TauCeti.isWeakJacobiFormZero_iff m (fun τ z ↦ F z τ)).mpr
    ⟨hτ, hz, fun γ τ z ↦ by simpa using hmod γ z τ,
      fun a b τ z ↦ by simpa using hell a b z τ, c, hexp⟩

/-- Every constant function on $\mathbb{C} \times \mathbb{H}$ is a holomorphic Jacobi form of
weight $0$ and index $0$. -/
theorem isJacobiForm_const (a : ℂ) : IsJacobiForm 0 0 (fun _ _ ↦ a) := by
  refine ⟨fun _ ↦ differentiableOn_const a, fun _ ↦ differentiable_const a,
    fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    fun n r ↦ if n = 0 ∧ r = 0 then a else 0, ?_, TauCeti.isWeakJacobiExpansion_const a⟩
  intro n r hr
  dsimp only
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp at hr
  · rfl

/-- Intended-domain non-vacuity witness for `IsJacobiForm`: the constant function $1$ is a
nonzero holomorphic Jacobi form of weight $0$ and index $0$. -/
theorem exists_nontrivial_isJacobiForm :
    ∃ F : ℂ → ℍ → ℂ, IsJacobiForm 0 0 F ∧ F 0 UpperHalfPlane.I ≠ 0 :=
  ⟨fun _ _ ↦ 1, isJacobiForm_const 1, one_ne_zero⟩

/-- Non-degenerate, non-constant positive-weight witness for `IsJacobiForm`: the weight-$4$
Eisenstein series $E_4(\tau)$ defines a non-constant holomorphic Jacobi form of weight $4$ and
index $0$. -/
theorem exists_nonconstant_isJacobiForm :
    ∃ (k : ℤ) (F : ℂ → ℍ → ℂ), 0 < k ∧ IsJacobiForm k 0 F ∧ ∃ z τ₁ τ₂, F z τ₁ ≠ F z τ₂ := by
  let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).coeff n
  let c : ℕ → ℤ → ℂ := fun n r ↦ if r = 0 then a n else 0
  have hexp : TauCeti.IsWeakJacobiExpansion (fun τ _ ↦ ModularForm.E₄ τ) c := by
    rw [TauCeti.isWeakJacobiExpansion_iff]
    refine ⟨fun n _ ↦ a n, fun n z ↦ ?_, fun τ _ ↦ ?_⟩
    · have hfn : (fun l : ℤ ↦ c n l * cexp (2 * π * Complex.I * (l : ℂ) * z)) =
          fun l : ℤ ↦ if l = 0 then a n else 0 := by
        ext l
        dsimp only [c]
        split_ifs with hl
        · subst hl
          simp
        · simp
      rw [hfn]
      exact hasSum_ite_eq 0 (a n)
    · exact ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos one_mem_strictPeriods_SL τ
  refine ⟨4, fun _ τ ↦ ModularForm.E₄ τ, by norm_num, ?_, ?_⟩
  · refine ⟨fun _ ↦ UpperHalfPlane.mdifferentiable_iff.mp ModularForm.E₄.holo',
      fun _ ↦ differentiable_const _, ?_, fun _ _ _ _ ↦ by simp, c, ?_, hexp⟩
    · intro γ _ τ
      have hmem : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
      have hmod := SlashInvariantForm.slash_action_eqn' ModularForm.E₄ hmem τ
      have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • τ = γ • τ := rfl
      simpa [hsmul] using hmod
    · intro n r hr
      dsimp only [c]
      split_ifs with h0
      · subst h0
        simp at hr
      · rfl
  · by_contra hconst
    push Not at hconst
    have hconst' : (fun τ (_ : ℂ) ↦ ModularForm.E₄ τ) =
        fun _ _ ↦ ModularForm.E₄ UpperHalfPlane.I := by
      ext τ z
      exact hconst z τ UpperHalfPlane.I
    have hexp_const : TauCeti.IsWeakJacobiExpansion (fun τ _ ↦ ModularForm.E₄ τ)
        (fun n r ↦ if n = 0 ∧ r = 0 then ModularForm.E₄ UpperHalfPlane.I else 0) := by
      rw [hconst']
      exact TauCeti.isWeakJacobiExpansion_const (ModularForm.E₄ UpperHalfPlane.I)
    have hceq := hexp.unique hexp_const
    have h1 := congrFun (congrFun hceq 1) 0
    have h240 : a 1 = 240 := ModularForm.E₄_qExpansion_coeff_one
    simp [c, h240] at h1

end ThetaAndJacobi

/-! ### 2. Eisenstein Series, Witten Series, Partition Traces, and Ramanujan's $U_{2k}(q)$ -/

noncomputable section EisensteinAndTraces

/-- Weight-$2k$ Eisenstein series
$G_{2k}(\tau) := -\frac{B_{2k}}{2k} + 2 \sum_{n=1}^\infty \sigma_{2k-1}(n) q^n$ for $k \ge 1$
and $\tau \in \mathbb{H}$ (equation `(1.10)`). -/
def eisensteinG (k : ℕ) (τ : ℍ) : ℂ :=
  -(bernoulli (2 * k) : ℂ) / (2 * (k : ℂ)) +
    2 * ∑' n : ℕ+, (σ (2 * k - 1) n : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n : ℕ)

/-- Definitional formula for `eisensteinG`. -/
theorem eisensteinG_def (k : ℕ) (τ : ℍ) :
    eisensteinG k τ =
      -(bernoulli (2 * k) : ℂ) / (2 * (k : ℂ)) +
        2 * ∑' n : ℕ+, (σ (2 * k - 1) n : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n : ℕ) := rfl

/-- Standard normalized weight-$2j$ Eisenstein series
$E_{2j}(\tau) := 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty \sigma_{2j-1}(n) q^n$ for $j \ge 1$
(right-hand side of equation `(1.20)`, equal to $-\frac{2j}{B_{2j}} G_{2j}(\tau)$). -/
def eisensteinE (j : ℕ) (τ : ℍ) : ℂ :=
  1 - (4 * (j : ℂ) / (bernoulli (2 * j) : ℂ)) *
    ∑' n : ℕ+, (σ (2 * j - 1) n : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n : ℕ)

/-- Definitional formula for `eisensteinE`. -/
theorem eisensteinE_def (j : ℕ) (τ : ℍ) :
    eisensteinE j τ =
      1 - (4 * (j : ℂ) / (bernoulli (2 * j) : ℂ)) *
        ∑' n : ℕ+, (σ (2 * j - 1) n : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n : ℕ) := rfl

/-- Nonholomorphic weight-$2$ Eisenstein series
$G_2^\star(\tau) := \frac{1}{4\pi\,\mathrm{Im}(\tau)} + G_2(\tau)$ (Corollary 1.3). -/
def eisensteinG2Star (τ : ℍ) : ℂ :=
  1 / (4 * π * (τ.im : ℂ)) + eisensteinG 1 τ

/-- Definitional formula for `eisensteinG2Star`. -/
theorem eisensteinG2Star_def (τ : ℍ) :
    eisensteinG2Star τ = 1 / (4 * π * (τ.im : ℂ)) + eisensteinG 1 τ := rfl

/-- Characteristic series of the Witten genus
$Q_W(z) := \exp\bigl(\sum_{k \ge 2} \frac{G_{2k}(\tau)(2\pi i z)^{2k}}{(2k)!}\bigr)$
(equation `(1.11)`). -/
def wittenCharSeries (τ : ℍ) (z : ℂ) : ℂ :=
  cexp (∑' k : ℕ,
    eisensteinG (k + 2) τ * (2 * π * Complex.I * z) ^ (2 * (k + 2)) /
      ((2 * (k + 2)).factorial : ℂ))

/-- Definitional formula for `wittenCharSeries`. -/
theorem wittenCharSeries_def (τ : ℍ) (z : ℂ) :
    wittenCharSeries τ z =
      cexp (∑' k : ℕ,
        eisensteinG (k + 2) τ * (2 * π * Complex.I * z) ^ (2 * (k + 2)) /
          ((2 * (k + 2)).factorial : ℂ)) := rfl

/-- Weight-$2k$ partition Eisenstein series
$G_\lambda(\tau) := G_2(\tau)^{m_1} G_4(\tau)^{m_2} \cdots G_{2k}(\tau)^{m_k}$ for
$\lambda = (1^{m_1}, \dots, k^{m_k}) \vdash k$ (equation `(1.12)`). -/
def partitionEisensteinG {k : ℕ} (μ : k.Partition) (τ : ℍ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 k, eisensteinG j τ ^ TauCeti.partMultiplicity μ j

/-- Definitional formula for `partitionEisensteinG`. -/
theorem partitionEisensteinG_def {k : ℕ} (μ : k.Partition) (τ : ℍ) :
    partitionEisensteinG μ τ =
      ∏ j ∈ Finset.Icc 1 k, eisensteinG j τ ^ TauCeti.partMultiplicity μ j := rfl

/-- Normalized weight-$2k$ partition Eisenstein series
$E_\lambda(\tau) := E_2(\tau)^{m_1} E_4(\tau)^{m_2} \cdots E_{2k}(\tau)^{m_k}$ for
$\lambda = (1^{m_1}, \dots, k^{m_k}) \vdash k$ (Section 1, line 481). -/
def partitionEisensteinE {k : ℕ} (μ : k.Partition) (τ : ℍ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 k, eisensteinE j τ ^ TauCeti.partMultiplicity μ j

/-- Definitional formula for `partitionEisensteinE`. -/
theorem partitionEisensteinE_def {k : ℕ} (μ : k.Partition) (τ : ℍ) :
    partitionEisensteinE μ τ =
      ∏ j ∈ Finset.Icc 1 k, eisensteinE j τ ^ TauCeti.partMultiplicity μ j := rfl

/-- Partition Eisenstein trace
$\mathrm{Tr}_k(\phi; \tau) := \sum_{\lambda \vdash k} \phi(\lambda) G_\lambda(\tau)$
for $k \ge 1$, with $\mathrm{Tr}_0(\phi; \tau) := 1$ (equation `(1.13)` and line 389). -/
def partitionTrace (f : ∀ {k : ℕ}, k.Partition → ℂ) (k : ℕ) (τ : ℍ) : ℂ :=
  if k = 0 then 1 else ∑ μ : k.Partition, f μ * partitionEisensteinG μ τ

/-- Definitional formula for `partitionTrace`. -/
theorem partitionTrace_def (f : ∀ {k : ℕ}, k.Partition → ℂ) (k : ℕ) (τ : ℍ) :
    partitionTrace f k τ =
      if k = 0 then 1 else ∑ μ : k.Partition, f μ * partitionEisensteinG μ τ := rfl

/-- Base case $\mathrm{Tr}_0(\phi; \tau) = 1$. -/
@[simp, grind =]
theorem partitionTrace_zero (f : ∀ {k : ℕ}, k.Partition → ℂ) (τ : ℍ) :
    partitionTrace f 0 τ = 1 := ite_eq_left rfl

/-- Positive-weight evaluation
$\mathrm{Tr}_k(\phi; \tau) := \sum_{\lambda \vdash k} \phi(\lambda) G_\lambda(\tau)$
for $k \ge 1$. -/
theorem partitionTrace_of_pos (f : ∀ {k : ℕ}, k.Partition → ℂ) {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    partitionTrace f k τ = ∑ μ : k.Partition, f μ * partitionEisensteinG μ τ :=
  ite_eq_right (by omega)

/-- $E$-normalized partition Eisenstein trace
$\mathrm{Tr}_k^{(E)}(\phi; \tau) := \sum_{\lambda \vdash k} \phi(\lambda) E_\lambda(\tau)$
for $k \ge 1$, with $\mathrm{Tr}_0^{(E)}(\phi; \tau) := 1$ (equation `(1.21)`). -/
def partitionTraceE (f : ∀ {k : ℕ}, k.Partition → ℂ) (k : ℕ) (τ : ℍ) : ℂ :=
  if k = 0 then 1 else ∑ μ : k.Partition, f μ * partitionEisensteinE μ τ

/-- Definitional formula for `partitionTraceE`. -/
theorem partitionTraceE_def (f : ∀ {k : ℕ}, k.Partition → ℂ) (k : ℕ) (τ : ℍ) :
    partitionTraceE f k τ =
      if k = 0 then 1 else ∑ μ : k.Partition, f μ * partitionEisensteinE μ τ := rfl

/-- Base case $\mathrm{Tr}_0^{(E)}(\phi; \tau) = 1$. -/
@[simp, grind =]
theorem partitionTraceE_zero (f : ∀ {k : ℕ}, k.Partition → ℂ) (τ : ℍ) :
    partitionTraceE f 0 τ = 1 := ite_eq_left rfl

/-- Positive-weight evaluation
$\mathrm{Tr}_k^{(E)}(\phi; \tau) = \sum_{\lambda \vdash k} \phi(\lambda) E_\lambda(\tau)$
for $k \ge 1$. -/
theorem partitionTraceE_of_pos (f : ∀ {k : ℕ}, k.Partition → ℂ) {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    partitionTraceE f k τ = ∑ μ : k.Partition, f μ * partitionEisensteinE μ τ :=
  ite_eq_right (by omega)

/-- Weight-$2k$ quasimodular avatar
$\mathcal{F}_k(\tau) := \sum_{\lambda \vdash k} \beta_F^\star(\lambda) G_\lambda(\tau)$
associated with a formal genus $Q \in \mathbb{Q}\llbracket X \rrbracket$ (equation `(1.15)`). -/
def quasimodularGenus (Q : ℚ⟦X⟧) (k : ℕ) (τ : ℍ) : ℂ :=
  partitionTrace (fun μ ↦ (bernoulliModifiedCoeff Q μ : ℂ)) k τ

/-- Definitional formula for `quasimodularGenus`. -/
theorem quasimodularGenus_def (Q : ℚ⟦X⟧) (k : ℕ) (τ : ℍ) :
    quasimodularGenus Q k τ =
      partitionTrace (fun μ ↦ (bernoulliModifiedCoeff Q μ : ℂ)) k τ := rfl

/-- Quasimodular avatar $\widehat{\mathcal{A}}_k(\tau)$ of the $\widehat{A}$-genus. -/
def aHatQuasimodular (k : ℕ) (τ : ℍ) : ℂ :=
  quasimodularGenus formalAHatSeries k τ

/-- Definitional formula for `aHatQuasimodular`. -/
theorem aHatQuasimodular_def (k : ℕ) (τ : ℍ) :
    aHatQuasimodular k τ = quasimodularGenus formalAHatSeries k τ := rfl

/-- Quasimodular avatar $\mathcal{L}_k(\tau)$ of Hirzebruch's $L$-genus. -/
def lGenusQuasimodular (k : ℕ) (τ : ℍ) : ℂ :=
  quasimodularGenus formalLSeries k τ

/-- Definitional formula for `lGenusQuasimodular`. -/
theorem lGenusQuasimodular_def (k : ℕ) (τ : ℍ) :
    lGenusQuasimodular k τ = quasimodularGenus formalLSeries k τ := rfl

/-- Partition weight
$\phi_{\widehat{A}}(\lambda) := \prod_{j=1}^k \frac{1}{m_j!} \left(\frac{-1}{(2j)!}\right)^{m_j}$
(equation `(1.17)`). -/
def phiAHat {k : ℕ} (μ : k.Partition) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k,
    ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
      ((-1 : ℚ) / ((2 * j).factorial : ℚ)) ^ TauCeti.partMultiplicity μ j

/-- Definitional formula for `phiAHat`. -/
theorem phiAHat_def {k : ℕ} (μ : k.Partition) :
    phiAHat μ =
      ∏ j ∈ Finset.Icc 1 k,
        ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
          ((-1 : ℚ) / ((2 * j).factorial : ℚ)) ^ TauCeti.partMultiplicity μ j := rfl

/-- Partition weight
$\phi_L(\lambda) := \prod_{j=1}^k \frac{1}{m_j!} \left(\frac{4^j(4^j - 2)}{(2j)!}\right)^{m_j}$
(repaired exponent $m_j$ in equation `(1.18)`). -/
def phiL {k : ℕ} (μ : k.Partition) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k,
    ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
      (((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 2)) / ((2 * j).factorial : ℚ)) ^
        TauCeti.partMultiplicity μ j

/-- Definitional formula for `phiL`. -/
theorem phiL_def {k : ℕ} (μ : k.Partition) :
    phiL μ =
      ∏ j ∈ Finset.Icc 1 k,
        ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
          (((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 2)) / ((2 * j).factorial : ℚ)) ^
            TauCeti.partMultiplicity μ j := rfl

/-- Partition weight
$\phi_U(\lambda) := \prod_{j=1}^k \frac{1}{m_j!} \left(\frac{B_{2j}}{(2j)(2j)!}\right)^{m_j}$
for Ramanujan's $U_{2k}(q)$ series (equation `(1.22)`). -/
def phiU {k : ℕ} (μ : k.Partition) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k,
    ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
      (bernoulli (2 * j) / ((2 * (j : ℚ)) * ((2 * j).factorial : ℚ))) ^
        TauCeti.partMultiplicity μ j

/-- Definitional formula for `phiU`. -/
theorem phiU_def {k : ℕ} (μ : k.Partition) :
    phiU μ =
      ∏ j ∈ Finset.Icc 1 k,
        ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
          (bernoulli (2 * j) / ((2 * (j : ℚ)) * ((2 * j).factorial : ℚ))) ^
            TauCeti.partMultiplicity μ j := rfl

/-- Ramanujan's lost-notebook $q$-series
$U_{2k}(q) :=
\frac{\sum_{n \ge 0} (-1)^n (2n+1)^{2k+1} q^{n(n+1)/2}}{\sum_{n \ge 0} (-1)^n (2n+1) q^{n(n+1)/2}}$
(equation `(1.19)`). -/
def ramanujanU (k : ℕ) (q : ℂ) : ℂ :=
  (∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (2 * k + 1) * q ^ (n * (n + 1) / 2)) /
    (∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2))

/-- Definitional formula for `ramanujanU`. -/
theorem ramanujanU_def (k : ℕ) (q : ℂ) :
    ramanujanU k q =
      (∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (2 * k + 1) * q ^ (n * (n + 1) / 2)) /
        (∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)) := rfl

end EisensteinAndTraces

end Papers.arxiv_2502_02432

end
