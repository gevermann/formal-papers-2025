module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2508_05910.AppendixLifting
public import Papers.arxiv_2508_05910.ExtendedIssaLalin
public import Papers.arxiv_2508_05910.MainTheorem

/-!
# Boyd--Lawton Collections $\mathcal{C}_1$--$\mathcal{C}_4$, Multivariable Consequences, and
Intended-Domain Witnesses

This file formalizes Sections 4.1--4.3 (Propositions 4.2, 4.3, and 4.4) and Section 6 (Corollaries
6.1, 6.2, and 6.4) of Aitken, Ayers, and Smith (*General Boyd--Lawton Theorems with Multivariable
Limits*, `arXiv:2508.05910v1`), together with concrete bivariate Laurent witnesses and
variable-dimension matrix sequences verifying joint non-vacuity of all main hypotheses.

## Main declarations

* `continuousTorusCollection`, `isBoydLawtonCollection_continuousTorusCollection`: Proposition
  4.2 for continuous complex-valued functions $\mathcal{C}_1$ on unit tori.
* `laurentLogCollectionReal`, `laurentLogCollection`,
  `isBoydLawtonCollection_laurentLogCollection`: Proposition 4.3 for
  classical Laurent Mahler-measure integrands $\mathcal{C}_2$.
* `laurentGenLogCollectionReal`, `laurentGenLogCollection`, `laurentSupLogCollectionReal`,
  `laurentSupLogCollection`, `laurentProdLogCollectionReal`, `laurentProdLogCollection`,
  `isBoydLawtonCollection_laurentGenLogCollection`,
  `isBoydLawtonCollection_laurentSupLogCollection`,
  `isBoydLawtonCollection_laurentProdLogCollection`: Proposition 4.4 for
  Gon--Oyanagi generalized Mahler-measure integrands $\mathcal{C}_3$ (in both $\log \max_j
  \lvert P_j \rvert$ and $\max_j \log \lvert P_j \rvert$ forms) and Kurokawa--Lalín--Ochiai
  multiple higher Mahler-measure integrands $\mathcal{C}_4$.
* `tendsto_integral_continuous_multiTorusBoydHeightFilter`,
  `tendsto_integral_continuous_multiMatrixBoydHeightFilter`: Corollary 6.1.
* `tendsto_laurentLogMahlerMeasure_multiMatrixBoydHeightFilter`,
  `tendsto_integral_laurentLog_multiTorusBoydHeightFilter`,
  `tendsto_laurentLogMahlerMeasure_matrixBoydHeightFilter`,
  `tendsto_laurentLogMahlerMeasure_seq`: Corollary 6.2 and Equation `\label{newBL}`.
* `tendsto_laurentGenLogMahlerMeasure_multiMatrixBoydHeightFilter`,
  `tendsto_laurentProdLogMahlerMeasure_multiMatrixBoydHeightFilter`,
  `tendsto_integral_laurentSupLog_multiTorusBoydHeightFilter`,
  `tendsto_laurentGenLogMahlerMeasure_matrixBoydHeightFilter`,
  `tendsto_laurentProdLogMahlerMeasure_matrixBoydHeightFilter`,
  `tendsto_laurentGenLogMahlerMeasure_seq`,
  `tendsto_laurentProdLogMahlerMeasure_seq`: Corollary 6.4.
* `exampleBivariateLaurent₁`, `exampleBivariateLaurent₂`, `exampleMatrixSeq`,
  `laurentLogMahlerMeasure_exampleBivariateLaurent₁`,
  `tendsto_exampleBivariateLaurent₁_exampleMatrixSeq`,
  `tendsto_exampleFamily_genLog_and_prodLog`: concrete bivariate Laurent witnesses with negative
  exponents, exact Mahler measure $\log 2 > 0$, and variable-dimension matrix sequence
  $A_i \in M_{2, i+1}(\mathbb{Z})$ with $\mu(A_i) = i + 2 \to \infty$.

## Source correspondence

* Section 1.1, Equation `\label{newBL}` (lines 481--484) & examples (1)--(4) (lines 568--600):
  `continuousTorusCollection`, `laurentLogCollection`, `laurentGenLogCollection`,
  `laurentSupLogCollection`, `laurentProdLogCollection`,
  `tendsto_integral_laurentLog_multiMatrixBoydHeightFilter`.
* Proposition 4.2 (`\label{prop: C_1}`, lines 1015--1031):
  `isBoydLawtonCollection_continuousTorusCollection`.
* Proposition 4.3 (`\label{prop: C_2}`, lines 1046--1073):
  `isBoydLawtonCollection_laurentLogCollection`.
* Proposition 4.4 (`\label{prop: C_3}`, lines 1102--1158):
  `isBoydLawtonCollection_laurentGenLogCollection`,
  `isBoydLawtonCollection_laurentSupLogCollection`,
  `isBoydLawtonCollection_laurentProdLogCollection`.
* Section 6 — Corollary 6.1 (lines 1631--1638), Corollary 6.2 (lines 1640--1647), and
  Corollary 6.4 (`\label{extendedIssa2}`, lines 1656--1668):
  `tendsto_integral_continuous_multiTorusBoydHeightFilter`,
  `tendsto_laurentLogMahlerMeasure_multiMatrixBoydHeightFilter`,
  `tendsto_laurentGenLogMahlerMeasure_multiMatrixBoydHeightFilter`,
  `tendsto_laurentProdLogMahlerMeasure_multiMatrixBoydHeightFilter`.

## Implementation notes

* In Corollary 6.2 (line 1644), the $m$-variable Mahler measure of $P^{(A)} \in
  \mathbb{C}[Z_1^{\pm 1}, \dots, Z_m^{\pm 1}]$ is printed as $m_1(P^{(A)})$ instead of
  $m_m(P^{(A)})$ (compare Equation `\label{newBL}` on line 483, which writes $\int_{\mathbb{T}^m}
  \log \lvert P \rvert \circ q_A \, d\tau_m = m_m(P^{(A)})$). Similarly, in Corollary 6.4
  (`\label{extendedIssa2}`, lines 1659 and 1664), the $m$-variable generalized and multiple higher
  Mahler measures of $P_1^{(A)}, \dots, P_k^{(A)}$ are printed with subscript $n$
  ($m_{n, \max}(P_1^{(A)}, \dots)$ and $m_{n, \mathrm{prod}}(P_1^{(A)}, \dots)$) instead of $m$
  ($m_{m, \max}$ and $m_{m, \mathrm{prod}}$). See `README.md`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 4.1: Continuous Functions $\mathcal{C}_1$ (Proposition 4.2) -/

/-- The family $\mathcal{C}_1(\mathbb{T}^n)$ of continuous complex-valued functions on
`Fin n → Circle`. -/
def continuousTorusCollection (n : ℕ) : Set ((Fin n → Circle) → ℂ) :=
  { g | Continuous g }

/-- Defining formula for `continuousTorusCollection`. -/
theorem continuousTorusCollection_def (n : ℕ) :
    continuousTorusCollection n = { g | Continuous g } := rfl

@[simp, grind =]
theorem mem_continuousTorusCollection_iff {n : ℕ} {g : (Fin n → Circle) → ℂ} :
    g ∈ continuousTorusCollection n ↔ Continuous g := Iff.rfl

/-- The family $\mathcal{C}_1$ (`continuousTorusCollection`) of continuous functions on finite
products of the unit circle is a Boyd--Lawton collection. -/
theorem isBoydLawtonCollection_continuousTorusCollection :
    IsBoydLawtonCollection continuousTorusCollection := by
  refine IsBoydLawtonCollection.of_tendsto ?_ ?_ ?_
  · intro n _ g hg
    let G : C(Fin n → Circle, ℂ) := ⟨g, hg⟩
    exact (integrable_const ‖G‖).mono' hg.aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm z)
  · intro n _ g hg
    have hcont_equiv : Continuous fun θ : UnitAddTorus (Fin n) ↦
        (TauCeti.unitAddTorusEquivPiCircle θ).toMul :=
      continuous_pi fun i ↦ by
        simp only [TauCeti.toMul_unitAddTorusEquivPiCircle_apply]
        exact AddCircle.continuous_toCircle.comp (continuous_apply i)
    let F : C(UnitAddTorus (Fin n), ℂ) :=
      ⟨fun θ ↦ g (TauCeti.unitAddTorusEquivPiCircle θ).toMul, hg.comp hcont_equiv⟩
    have ht := MvPolynomial.tendsto_integral_unitAddCircle_of_continuous F
    have hcircle (r : Fin n → ℤ) :
        (∫ z : Circle, g (torusCochar r z) ∂TauCeti.haarProb Circle) =
          ∫ θ : UnitAddCircle, F (MvPolynomial.unitAddCircleCurve r θ) := by
      rw [integral_haarProb_circle_eq_unitAddCircle]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      dsimp only [F, ContinuousMap.coe_mk]
      rw [torusCochar_toCircle]
    have htorus :
        (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle)) = ∫ θ : UnitAddTorus (Fin n), F θ :=
      integral_haarProb_eq_unitAddTorus g
    simpa only [hcircle, htorus] using ht
  · exact fun _ _ _ hg ↦ ⟨0, fun _ _ φ _ ↦ hg.comp φ.continuous⟩

/-! ### Section 4.2: Classical Mahler-Measure Integrands $\mathcal{C}_2$ (Proposition 4.3) -/

/-- Real-valued family $\mathcal{C}_{2, \mathbb{R}}(\mathbb{T}^n)$ of functions
$z \mapsto \log \lvert P(z) \rvert$ for nonzero Laurent polynomials
$P \in \mathbb{C}[Z_1^{\pm 1}, \dots, Z_n^{\pm 1}]$. -/
def laurentLogCollectionReal (n : ℕ) : Set ((Fin n → Circle) → ℝ) :=
  { f | ∃ P : AddMonoidAlgebra ℂ (Fin n → ℤ),
    P ≠ 0 ∧ f = fun z ↦ Real.log ‖laurentEvalTorus P z‖ }

/-- Defining formula for `laurentLogCollectionReal`. -/
theorem laurentLogCollectionReal_def (n : ℕ) :
    laurentLogCollectionReal n = { f | ∃ P : AddMonoidAlgebra ℂ (Fin n → ℤ),
      P ≠ 0 ∧ f = fun z ↦ Real.log ‖laurentEvalTorus P z‖ } := rfl

/-- Complexified Boyd--Lawton collection $\mathcal{C}_2 = \mathrm{ofRealCollection}\;
\mathcal{C}_{2, \mathbb{R}}$ of classical Laurent Mahler-measure integrands. -/
def laurentLogCollection : ∀ n : ℕ, Set ((Fin n → Circle) → ℂ) :=
  ofRealCollection laurentLogCollectionReal

/-- Defining formula for `laurentLogCollection`. -/
theorem laurentLogCollection_def (n : ℕ) :
    laurentLogCollection n = ofRealCollection laurentLogCollectionReal n := rfl

/-- The family $\mathcal{C}_2$ (`laurentLogCollection`) of classical Laurent Mahler-measure
integrands is a Boyd--Lawton collection. -/
theorem isBoydLawtonCollection_laurentLogCollection :
    IsBoydLawtonCollection laurentLogCollection := by
  refine IsBoydLawtonCollection.of_real ?_ ?_ ?_
  · rintro n _ _ ⟨P, hP, rfl⟩
    exact integrable_log_norm_laurentEvalTorus hP
  · rintro n _ _ ⟨P, hP, rfl⟩
    exact tendsto_laurentLog_boydHeightFilter hP
  · rintro n _ _ ⟨P, hP, rfl⟩
    refine ⟨laurentExpDiameter P + 1, fun m _ φ hφ ↦ ?_⟩
    obtain ⟨A, rfl, -⟩ := existsUnique_torusHom φ
    rw [boydHeight_torusHom] at hφ
    refine ⟨laurentMatrixSubst A P, laurentMatrixSubst_ne_zero_of_boydHeight hφ hP, ?_⟩
    funext z
    simp

/-! ### Section 4.3: Generalized and Multiple Higher Mahler-Measure Collections $\mathcal{C}_3,
\mathcal{C}_4$ (Proposition 4.4) -/

/-- Real-valued family $\mathcal{C}_{3, \mathbb{R}}(\mathbb{T}^n)$ of functions
$g_{\max}(z) = \log \max_{1 \le j \le k} \lvert P_j(z) \rvert$ for $k \ge 1$ and nonzero Laurent
polynomials $P_1, \dots, P_k \in \mathbb{C}[Z_1^{\pm 1}, \dots, Z_n^{\pm 1}]$. -/
def laurentGenLogCollectionReal (n : ℕ) : Set ((Fin n → Circle) → ℝ) :=
  { f | ∃ (k : ℕ) (_ : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
    (∀ j, P j ≠ 0) ∧ f = laurentGenLogIntegrand P }

/-- Defining formula for `laurentGenLogCollectionReal`. -/
theorem laurentGenLogCollectionReal_def (n : ℕ) :
    laurentGenLogCollectionReal n =
      { f | ∃ (k : ℕ) (_ : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
        (∀ j, P j ≠ 0) ∧ f = laurentGenLogIntegrand P } := rfl

/-- Complexified Boyd--Lawton collection $\mathcal{C}_3$ of Gon--Oyanagi generalized Mahler-measure
integrands ($\log \max_j \lvert P_j \rvert$ form). -/
def laurentGenLogCollection : ∀ n : ℕ, Set ((Fin n → Circle) → ℂ) :=
  ofRealCollection laurentGenLogCollectionReal

/-- Defining formula for `laurentGenLogCollection`. -/
theorem laurentGenLogCollection_def (n : ℕ) :
    laurentGenLogCollection n = ofRealCollection laurentGenLogCollectionReal n := rfl

/-- Real-valued family $\mathcal{C}_{3, \mathbb{R}}^{\sup}(\mathbb{T}^n)$ of literal maximum
functions $z \mapsto \max_{1 \le j \le k} \log \lvert P_j(z) \rvert$ (`laurentSupLogIntegrand`) for
$k \ge 1$ and nonzero Laurent polynomials $P_1, \dots, P_k$. -/
def laurentSupLogCollectionReal (n : ℕ) : Set ((Fin n → Circle) → ℝ) :=
  { f | ∃ (k : ℕ) (_ : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
    (∀ j, P j ≠ 0) ∧ f = laurentSupLogIntegrand P }

/-- Defining formula for `laurentSupLogCollectionReal`. -/
theorem laurentSupLogCollectionReal_def (n : ℕ) :
    laurentSupLogCollectionReal n =
      { f | ∃ (k : ℕ) (_ : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
        (∀ j, P j ≠ 0) ∧ f = laurentSupLogIntegrand P } := rfl

/-- Complexified Boyd--Lawton collection $\mathcal{C}_3^{\sup}$ of Gon--Oyanagi generalized
Mahler-measure integrands ($\max_j \log \lvert P_j \rvert$ form). -/
def laurentSupLogCollection : ∀ n : ℕ, Set ((Fin n → Circle) → ℂ) :=
  ofRealCollection laurentSupLogCollectionReal

/-- Defining formula for `laurentSupLogCollection`. -/
theorem laurentSupLogCollection_def (n : ℕ) :
    laurentSupLogCollection n = ofRealCollection laurentSupLogCollectionReal n := rfl

/-- Real-valued family $\mathcal{C}_{4, \mathbb{R}}(\mathbb{T}^n)$ of functions
$g_{\mathrm{prod}}(z) = \prod_{j=1}^k \log \lvert P_j(z) \rvert$ for $k \ge 1$ and nonzero Laurent
polynomials $P_1, \dots, P_k \in \mathbb{C}[Z_1^{\pm 1}, \dots, Z_n^{\pm 1}]$. -/
def laurentProdLogCollectionReal (n : ℕ) : Set ((Fin n → Circle) → ℝ) :=
  { f | ∃ (k : ℕ) (_ : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
    (∀ j, P j ≠ 0) ∧ f = laurentProdLogIntegrand P }

/-- Defining formula for `laurentProdLogCollectionReal`. -/
theorem laurentProdLogCollectionReal_def (n : ℕ) :
    laurentProdLogCollectionReal n =
      { f | ∃ (k : ℕ) (_ : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
        (∀ j, P j ≠ 0) ∧ f = laurentProdLogIntegrand P } := rfl

/-- Complexified Boyd--Lawton collection $\mathcal{C}_4$ of Kurokawa--Lalín--Ochiai multiple
higher Mahler-measure integrands. -/
def laurentProdLogCollection : ∀ n : ℕ, Set ((Fin n → Circle) → ℂ) :=
  ofRealCollection laurentProdLogCollectionReal

/-- Defining formula for `laurentProdLogCollection`. -/
theorem laurentProdLogCollection_def (n : ℕ) :
    laurentProdLogCollection n = ofRealCollection laurentProdLogCollectionReal n := rfl

private lemma laurentMatrixSubst_family_ne_zero {ι : Type*} [Fintype ι] {n m : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : ((Finset.univ.sup fun j : ι ↦ laurentExpDiameter (P j) + 1 : ℕ) : ℕ∞) ≤
      matrixBoydHeight A) (j : ι) :
    laurentMatrixSubst A (P j) ≠ 0 := by
  refine laurentMatrixSubst_ne_zero_of_boydHeight ?_ (hP j)
  exact (Nat.cast_le.mpr
    (Finset.le_sup (f := fun i : ι ↦ laurentExpDiameter (P i) + 1) (Finset.mem_univ j))).trans hA

private lemma laurentFamilyCollectionReal_comp_closed
    (F : ∀ {n k : ℕ} [NeZero k],
      (Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)) → (Fin n → Circle) → ℝ)
    (hF : ∀ {n m k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin m) ℤ)
      (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
      F (fun j ↦ laurentMatrixSubst A (P j)) = F P ∘ torusHom A)
    ⦃n : ℕ⦄ (_ : 1 ≤ n) ⦃f : (Fin n → Circle) → ℝ⦄
    (hf : ∃ (k : ℕ) (hk : NeZero k) (P : Fin k → AddMonoidAlgebra ℂ (Fin n → ℤ)),
      (∀ j, P j ≠ 0) ∧ f = @F n k hk P) :
    ∃ B : ℕ, ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ φ : (Fin m → Circle) →ₜ* (Fin n → Circle),
      (B : ℕ∞) ≤ boydHeight φ →
        ∃ (k : ℕ) (hk : NeZero k) (Q : Fin k → AddMonoidAlgebra ℂ (Fin m → ℤ)),
          (∀ j, Q j ≠ 0) ∧ f ∘ φ = @F m k hk Q := by
  rcases hf with ⟨k, hk, P, hP, rfl⟩
  refine ⟨Finset.univ.sup fun j : Fin k ↦ laurentExpDiameter (P j) + 1, fun m _ φ hφ ↦ ?_⟩
  obtain ⟨A, rfl, -⟩ := existsUnique_torusHom φ
  rw [boydHeight_torusHom] at hφ
  exact ⟨k, hk, fun j ↦ laurentMatrixSubst A (P j),
    laurentMatrixSubst_family_ne_zero hP hφ, (@hF n m k hk A P).symm⟩

/-- The family $\mathcal{C}_3$ (`laurentGenLogCollection`) of Gon--Oyanagi generalized
Mahler-measure integrands is a Boyd--Lawton collection. -/
theorem isBoydLawtonCollection_laurentGenLogCollection :
    IsBoydLawtonCollection laurentGenLogCollection := by
  refine IsBoydLawtonCollection.of_real ?_ ?_ ?_
  · rintro n _ _ ⟨k, hk, P, hP, rfl⟩
    exact integrable_laurentGenLogIntegrand ⟨(0 : Fin k), hP 0⟩
  · rintro n _ _ ⟨k, hk, P, hP, rfl⟩
    exact tendsto_laurentGenLog_boydHeightFilter ⟨(0 : Fin k), hP 0⟩
  · exact laurentFamilyCollectionReal_comp_closed
      (fun P ↦ laurentGenLogIntegrand P)
      (fun A P ↦ laurentGenLogIntegrand_laurentMatrixSubst A P)

/-- The pointwise-supremum family $\mathcal{C}_3^{\sup}$ (`laurentSupLogCollection`) of
Gon--Oyanagi generalized Mahler-measure integrands is a Boyd--Lawton collection. -/
theorem isBoydLawtonCollection_laurentSupLogCollection :
    IsBoydLawtonCollection laurentSupLogCollection := by
  refine IsBoydLawtonCollection.of_real ?_ ?_ ?_
  · rintro n _ _ ⟨k, hk, P, hP, rfl⟩
    exact integrable_laurentSupLogIntegrand hP
  · rintro n _ _ ⟨k, hk, P, hP, rfl⟩
    exact tendsto_laurentSupLog_boydHeightFilter hP
  · exact laurentFamilyCollectionReal_comp_closed
      (fun P ↦ laurentSupLogIntegrand P)
      (fun A P ↦ laurentSupLogIntegrand_laurentMatrixSubst A P)

/-- The family $\mathcal{C}_4$ (`laurentProdLogCollection`) of Kurokawa--Lalín--Ochiai multiple
higher Mahler-measure integrands is a Boyd--Lawton collection. -/
theorem isBoydLawtonCollection_laurentProdLogCollection :
    IsBoydLawtonCollection laurentProdLogCollection := by
  refine IsBoydLawtonCollection.of_real ?_ ?_ ?_
  · rintro n _ _ ⟨k, hk, P, hP, rfl⟩
    exact integrable_laurentProdLogIntegrand hP
  · rintro n _ _ ⟨k, hk, P, hP, rfl⟩
    exact tendsto_laurentProdLog_boydHeightFilter hP
  · exact laurentFamilyCollectionReal_comp_closed
      (fun P ↦ laurentProdLogIntegrand P)
      (fun A P ↦ laurentProdLogIntegrand_laurentMatrixSubst A P)

/-! ### Section 6: Multivariable Consequences for $\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3,
\mathcal{C}_4$ -/

/-- Variable-dimension torus equidistribution for continuous functions: for `1 ≤ n` and continuous
`g : (Fin n → Circle) → ℂ`, $\int_{\mathbb{T}^m} g \circ \varphi \, d\tau_m \to
\int_{\mathbb{T}^n} g \, d\tau_n$ along `multiTorusBoydHeightFilter n`. -/
theorem tendsto_integral_continuous_multiTorusBoydHeightFilter {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → Circle) → ℂ} (hg : Continuous g) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, g (p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiTorusBoydHeightFilter n)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  isBoydLawtonCollection_continuousTorusCollection.tendsto_integral_multiTorusBoydHeightFilter hn hg

/-- Variable-dimension integer-matrix equidistribution for continuous functions: for `1 ≤ n` and
continuous `g : (Fin n → Circle) → ℂ`, $\int_{\mathbb{T}^m} g \circ q_A \, d\tau_m \to
\int_{\mathbb{T}^n} g \, d\tau_n$ along `multiMatrixBoydHeightFilter n`. -/
theorem tendsto_integral_continuous_multiMatrixBoydHeightFilter {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → Circle) → ℂ} (hg : Continuous g) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        ∫ z, g (torusHom p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiMatrixBoydHeightFilter n)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  isBoydLawtonCollection_continuousTorusCollection.tendsto_integral_multiMatrixBoydHeightFilter
    hn hg

/-- Fixed-dimension torus equidistribution along `torusBoydHeightFilter m n` for `1 ≤ n`, `1 ≤ m`,
and continuous `g : (Fin n → Circle) → ℂ`. -/
theorem tendsto_integral_continuous_torusBoydHeightFilter {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {g : (Fin n → Circle) → ℂ} (hg : Continuous g) :
    Filter.Tendsto
      (fun φ : (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle))
      (torusBoydHeightFilter m n)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  isBoydLawtonCollection_continuousTorusCollection.tendsto_integral_torusBoydHeightFilter hn hm hg

/-- Sequential variable-dimension torus equidistribution for continuous `g : (Fin n → Circle) → ℂ`
along any sequence `φ i` with `1 ≤ n`, `1 ≤ m i`, and `boydHeight (φ i) → ⊤`. -/
theorem tendsto_integral_continuous_seq {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ}
    (hg : Continuous g) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {φ : ∀ i, (Fin (m i) → Circle) →ₜ* (Fin n → Circle)}
    (hφ : Filter.Tendsto (fun i ↦ boydHeight (φ i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto (fun i ↦ ∫ z, g (φ i z) ∂TauCeti.haarProb (Fin (m i) → Circle)) Filter.atTop
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  isBoydLawtonCollection_continuousTorusCollection.tendsto_integral_seq_of_tendsto_boydHeight_top
    hn hg hm hφ

/-- Variable-dimension torus-homomorphism integral convergence for classical Laurent Mahler
measures: for `1 ≤ n` and nonzero `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`,
$\int_{\mathbb{T}^m} \log \lvert P(\varphi(z)) \rvert \, d\tau_m \to m_n(P)$ along
`multiTorusBoydHeightFilter n`. -/
theorem tendsto_integral_laurentLog_multiTorusBoydHeightFilter {n : ℕ} (hn : 1 ≤ n)
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, Real.log ‖laurentEvalTorus P (p.2 z)‖ ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiTorusBoydHeightFilter n)
      (𝓝 (laurentLogMahlerMeasure P)) := by
  simpa only [← laurentLogMahlerMeasure_def] using
    IsBoydLawtonCollection.tendsto_integral_multiTorusBoydHeightFilter_of_ofReal_mem
      isBoydLawtonCollection_laurentLogCollection hn (ofReal_mem_ofRealCollection ⟨P, hP, rfl⟩)

/-- Variable-dimension matrix-integral convergence for classical Laurent Mahler measures: for
`1 ≤ n` and nonzero `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`,
$\int_{\mathbb{T}^m} \log \lvert P(q_A(z)) \rvert \, d\tau_m \to \int_{\mathbb{T}^n} \log \lvert P
\rvert \, d\tau_n$ along `multiMatrixBoydHeightFilter n`. -/
theorem tendsto_integral_laurentLog_multiMatrixBoydHeightFilter {n : ℕ} (hn : 1 ≤ n)
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        ∫ z, Real.log ‖laurentEvalTorus P (torusHom p.2 z)‖ ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiMatrixBoydHeightFilter n)
      (𝓝 (∫ w, Real.log ‖laurentEvalTorus P w‖ ∂TauCeti.haarProb (Fin n → Circle))) :=
  IsBoydLawtonCollection.tendsto_integral_multiMatrixBoydHeightFilter_of_ofReal_mem
    isBoydLawtonCollection_laurentLogCollection hn (ofReal_mem_ofRealCollection ⟨P, hP, rfl⟩)

/-- Variable-dimension multivariable Boyd--Lawton convergence for classical Laurent Mahler
measures: for `1 ≤ n` and nonzero `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`,
$\lim_{\mu(A) \to \infty} m_m(P^{(A)}) = m_n(P)$ along `multiMatrixBoydHeightFilter n`. -/
theorem tendsto_laurentLogMahlerMeasure_multiMatrixBoydHeightFilter {n : ℕ} (hn : 1 ≤ n)
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        laurentLogMahlerMeasure (laurentMatrixSubst p.2 P))
      (multiMatrixBoydHeightFilter n)
      (𝓝 (laurentLogMahlerMeasure P)) := by
  simpa only [laurentLogMahlerMeasure_laurentMatrixSubst, ← laurentLogMahlerMeasure_def] using
    tendsto_integral_laurentLog_multiMatrixBoydHeightFilter hn hP

/-- Fixed-dimension multivariable Boyd--Lawton convergence $\lim_{\mu(A) \to \infty} m_m(P^{(A)}) =
m_n(P)$ along `matrixBoydHeightFilter n m` for `1 ≤ n`, `1 ≤ m`, and nonzero `P`. -/
theorem tendsto_laurentLogMahlerMeasure_matrixBoydHeightFilter {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    Filter.Tendsto
      (fun A : Matrix (Fin n) (Fin m) ℤ ↦ laurentLogMahlerMeasure (laurentMatrixSubst A P))
      (matrixBoydHeightFilter n m)
      (𝓝 (laurentLogMahlerMeasure P)) :=
  (tendsto_laurentLogMahlerMeasure_multiMatrixBoydHeightFilter hn hP).comp
    (tendsto_sigmaMk_multiMatrixBoydHeightFilter hm)

/-- Sequential variable-dimension multivariable Boyd--Lawton convergence for classical Laurent
Mahler measures along any sequence `A i : Matrix (Fin n) (Fin (m i)) ℤ` with `1 ≤ n`, `P ≠ 0`,
`1 ≤ m i`, and `matrixBoydHeight (A i) → ⊤`. -/
theorem tendsto_laurentLogMahlerMeasure_seq {n : ℕ} (hn : 1 ≤ n)
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {A : ∀ i, Matrix (Fin n) (Fin (m i)) ℤ}
    (hA : Filter.Tendsto (fun i ↦ matrixBoydHeight (A i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto (fun i ↦ laurentLogMahlerMeasure (laurentMatrixSubst (A i) P)) Filter.atTop
      (𝓝 (laurentLogMahlerMeasure P)) :=
  (tendsto_laurentLogMahlerMeasure_multiMatrixBoydHeightFilter hn hP).comp
    (tendsto_multiMatrixBoydHeightFilter_of_tendsto_boydHeight_top hm hA)

private lemma laurentGenLogIntegrand_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {n : ℕ} (P : β → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentGenLogIntegrand (P ∘ e) = laurentGenLogIntegrand P := by
  funext z
  simp only [laurentGenLogIntegrand_def, Function.comp_apply]
  have hsup : (Finset.univ.sup (fun a : α ↦ ‖laurentEvalTorus (P (e a)) z‖₊) : ℝ≥0) =
      Finset.univ.sup fun b : β ↦ ‖laurentEvalTorus (P b) z‖₊ := by
    refine le_antisymm
      (Finset.sup_le fun a _ ↦
        Finset.le_sup (f := fun b : β ↦ ‖laurentEvalTorus (P b) z‖₊) (Finset.mem_univ (e a)))
      (Finset.sup_le fun b _ ↦ ?_)
    simpa only [e.apply_symm_apply] using
      Finset.le_sup (f := fun a : α ↦ ‖laurentEvalTorus (P (e a)) z‖₊)
        (Finset.mem_univ (e.symm b))
  rw [hsup]

private lemma laurentProdLogIntegrand_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {n : ℕ} (P : β → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentProdLogIntegrand (P ∘ e) = laurentProdLogIntegrand P := by
  funext z
  simp only [laurentProdLogIntegrand_def, Function.comp_apply]
  exact Equiv.prod_comp e fun b ↦ Real.log ‖laurentEvalTorus (P b) z‖

/-- Variable-dimension multivariable Boyd--Lawton convergence for Gon--Oyanagi generalized Laurent
Mahler measures: for `1 ≤ n` and any nonempty finite family of nonzero Laurent polynomials `P`,
$\lim_{\mu(A) \to \infty} m_{m, \max}(P_1^{(A)}, \dots, P_k^{(A)}) = m_{n, \max}(P_1, \dots, P_k)$
along `multiMatrixBoydHeightFilter n`. -/
theorem tendsto_laurentGenLogMahlerMeasure_multiMatrixBoydHeightFilter {ι : Type*} [Fintype ι]
    [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        laurentGenLogMahlerMeasure (fun j ↦ laurentMatrixSubst p.2 (P j)))
      (multiMatrixBoydHeightFilter n)
      (𝓝 (laurentGenLogMahlerMeasure P)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hk : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  have hmem : laurentGenLogIntegrand P ∈ laurentGenLogCollectionReal n :=
    ⟨Fintype.card ι, hk, P ∘ e, fun j ↦ hP (e j), (laurentGenLogIntegrand_comp_equiv e P).symm⟩
  have ht :=
    IsBoydLawtonCollection.tendsto_integral_multiMatrixBoydHeightFilter_of_ofReal_mem
      isBoydLawtonCollection_laurentGenLogCollection hn (ofReal_mem_ofRealCollection hmem)
  simpa only [← laurentGenLogMahlerMeasure_laurentMatrixSubst, ← laurentGenLogMahlerMeasure_def]
    using ht

/-- Variable-dimension multivariable Boyd--Lawton convergence for Kurokawa--Lalín--Ochiai multiple
higher Laurent Mahler measures: for `1 ≤ n` and any finite family of nonzero Laurent polynomials
`P`, $\lim_{\mu(A) \to \infty} m_{m, \mathrm{prod}}(P_1^{(A)}, \dots, P_k^{(A)}) =
m_{n, \mathrm{prod}}(P_1, \dots, P_k)$ along `multiMatrixBoydHeightFilter n`. -/
theorem tendsto_laurentProdLogMahlerMeasure_multiMatrixBoydHeightFilter {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        laurentProdLogMahlerMeasure (fun j ↦ laurentMatrixSubst p.2 (P j)))
      (multiMatrixBoydHeightFilter n)
      (𝓝 (laurentProdLogMahlerMeasure P)) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [laurentProdLogMahlerMeasure_def, laurentProdLogIntegrand_def]
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hk : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
    have hmem : laurentProdLogIntegrand P ∈ laurentProdLogCollectionReal n :=
      ⟨Fintype.card ι, hk, P ∘ e, fun j ↦ hP (e j), (laurentProdLogIntegrand_comp_equiv e P).symm⟩
    have ht :=
      IsBoydLawtonCollection.tendsto_integral_multiMatrixBoydHeightFilter_of_ofReal_mem
        isBoydLawtonCollection_laurentProdLogCollection hn (ofReal_mem_ofRealCollection hmem)
    simpa only [← laurentProdLogMahlerMeasure_laurentMatrixSubst,
      ← laurentProdLogMahlerMeasure_def] using ht

/-- Variable-dimension torus-homomorphism convergence for the pointwise-supremum integrand
`laurentSupLogIntegrand P` to `laurentGenLogMahlerMeasure P` along `multiTorusBoydHeightFilter n`
for `1 ≤ n`, nonempty finite `ι`, and nonzero `P`. -/
theorem tendsto_integral_laurentSupLog_multiTorusBoydHeightFilter {ι : Type*} [Fintype ι]
    [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, laurentSupLogIntegrand P (p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiTorusBoydHeightFilter n)
      (𝓝 (laurentGenLogMahlerMeasure P)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hk : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  have hsup_eq : laurentSupLogIntegrand (P ∘ e) = laurentSupLogIntegrand P := by
    funext z
    simp only [laurentSupLogIntegrand_def, Function.comp_apply]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
        Finset.le_sup' (f := fun b : ι ↦ Real.log ‖laurentEvalTorus (P b) z‖)
          (Finset.mem_univ (e a)))
      (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
    simpa only [e.apply_symm_apply] using
      Finset.le_sup' (f := fun a : Fin (Fintype.card ι) ↦ Real.log ‖laurentEvalTorus (P (e a)) z‖)
        (Finset.mem_univ (e.symm b))
  have hmem : laurentSupLogIntegrand P ∈ laurentSupLogCollectionReal n :=
    ⟨Fintype.card ι, hk, P ∘ e, fun j ↦ hP (e j), hsup_eq.symm⟩
  have ht :=
    IsBoydLawtonCollection.tendsto_integral_multiTorusBoydHeightFilter_of_ofReal_mem
      isBoydLawtonCollection_laurentSupLogCollection hn (ofReal_mem_ofRealCollection hmem)
  rwa [← laurentGenLogMahlerMeasure_eq_integral_sup'_log hP] at ht

/-- Fixed-dimension multivariable Boyd--Lawton convergence for Gon--Oyanagi generalized Laurent
Mahler measures along `matrixBoydHeightFilter n m` for `1 ≤ n`, `1 ≤ m`, and nonzero `P`. -/
theorem tendsto_laurentGenLogMahlerMeasure_matrixBoydHeightFilter {ι : Type*} [Fintype ι]
    [Nonempty ι] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun A : Matrix (Fin n) (Fin m) ℤ ↦
        laurentGenLogMahlerMeasure (fun j ↦ laurentMatrixSubst A (P j)))
      (matrixBoydHeightFilter n m)
      (𝓝 (laurentGenLogMahlerMeasure P)) :=
  (tendsto_laurentGenLogMahlerMeasure_multiMatrixBoydHeightFilter hn hP).comp
    (tendsto_sigmaMk_multiMatrixBoydHeightFilter hm)

/-- Fixed-dimension multivariable Boyd--Lawton convergence for Kurokawa--Lalín--Ochiai multiple
higher Laurent Mahler measures along `matrixBoydHeightFilter n m` for `1 ≤ n`, `1 ≤ m`, and
nonzero `P`. -/
theorem tendsto_laurentProdLogMahlerMeasure_matrixBoydHeightFilter {ι : Type*} [Fintype ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun A : Matrix (Fin n) (Fin m) ℤ ↦
        laurentProdLogMahlerMeasure (fun j ↦ laurentMatrixSubst A (P j)))
      (matrixBoydHeightFilter n m)
      (𝓝 (laurentProdLogMahlerMeasure P)) :=
  (tendsto_laurentProdLogMahlerMeasure_multiMatrixBoydHeightFilter hn hP).comp
    (tendsto_sigmaMk_multiMatrixBoydHeightFilter hm)

/-- Sequential variable-dimension multivariable Boyd--Lawton convergence for Gon--Oyanagi
generalized Laurent Mahler measures along any matrix sequence `A i` with `1 ≤ n`, `1 ≤ m i`, and
`matrixBoydHeight (A i) → ⊤`. -/
theorem tendsto_laurentGenLogMahlerMeasure_seq {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (hn : 1 ≤ n) {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) {m : ℕ → ℕ}
    (hm : ∀ i, 1 ≤ m i) {A : ∀ i, Matrix (Fin n) (Fin (m i)) ℤ}
    (hA : Filter.Tendsto (fun i ↦ matrixBoydHeight (A i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto
      (fun i ↦ laurentGenLogMahlerMeasure (fun j ↦ laurentMatrixSubst (A i) (P j)))
      Filter.atTop (𝓝 (laurentGenLogMahlerMeasure P)) :=
  (tendsto_laurentGenLogMahlerMeasure_multiMatrixBoydHeightFilter hn hP).comp
    (tendsto_multiMatrixBoydHeightFilter_of_tendsto_boydHeight_top hm hA)

/-- Sequential variable-dimension multivariable Boyd--Lawton convergence for
Kurokawa--Lalín--Ochiai multiple higher Laurent Mahler measures along any matrix sequence `A i`
with `1 ≤ n`, `1 ≤ m i`, and `matrixBoydHeight (A i) → ⊤`. -/
theorem tendsto_laurentProdLogMahlerMeasure_seq {ι : Type*} [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {A : ∀ i, Matrix (Fin n) (Fin (m i)) ℤ}
    (hA : Filter.Tendsto (fun i ↦ matrixBoydHeight (A i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto
      (fun i ↦ laurentProdLogMahlerMeasure (fun j ↦ laurentMatrixSubst (A i) (P j)))
      Filter.atTop (𝓝 (laurentProdLogMahlerMeasure P)) :=
  (tendsto_laurentProdLogMahlerMeasure_multiMatrixBoydHeightFilter hn hP).comp
    (tendsto_multiMatrixBoydHeightFilter_of_tendsto_boydHeight_top hm hA)

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete bivariate Laurent polynomial $P_1(Z_1, Z_2) = 2 Z_1 Z_2^{-1} - 1 \in
\mathbb{C}[Z_1^{\pm 1}, Z_2^{\pm 1}]$ with negative exponent in $Z_2$ and exact logarithmic Mahler
measure $\log 2 > 0$. -/
noncomputable def exampleBivariateLaurent₁ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
  AddMonoidAlgebra.single ![1, -1] (2 : ℂ) - AddMonoidAlgebra.single ![0, 0] (1 : ℂ)

/-- Concrete bivariate Laurent polynomial $P_2(Z_1, Z_2) = 2 Z_1^{-1} Z_2 - 1 \in
\mathbb{C}[Z_1^{\pm 1}, Z_2^{\pm 1}]$ with negative exponent in $Z_1$. -/
noncomputable def exampleBivariateLaurent₂ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
  AddMonoidAlgebra.single ![-1, 1] (2 : ℂ) - AddMonoidAlgebra.single ![0, 0] (1 : ℂ)

/-- `exampleBivariateLaurent₁` has nonzero coefficient `2` at the signed multi-index `![1, -1]`. -/
theorem coeff_exampleBivariateLaurent₁_neg :
    exampleBivariateLaurent₁.coeff ![1, -1] = 2 ∧ (![1, -1] : Fin 2 → ℤ) 1 < 0 := by
  constructor
  · change (Finsupp.single (![1, -1] : Fin 2 → ℤ) (2 : ℂ) -
      Finsupp.single (![0, 0] : Fin 2 → ℤ) (1 : ℂ)) ![1, -1] = 2
    simp
  · decide

/-- `exampleBivariateLaurent₁` is nonzero. -/
theorem exampleBivariateLaurent₁_ne_zero : exampleBivariateLaurent₁ ≠ 0 := by
  intro h
  have hc := coeff_exampleBivariateLaurent₁_neg.1
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  exact two_ne_zero hc.symm

/-- `exampleBivariateLaurent₂` is nonzero. -/
theorem exampleBivariateLaurent₂_ne_zero : exampleBivariateLaurent₂ ≠ 0 := by
  intro h
  have hc : exampleBivariateLaurent₂.coeff ![-1, 1] = 2 := by
    change (Finsupp.single (![-1, 1] : Fin 2 → ℤ) (2 : ℂ) -
      Finsupp.single (![0, 0] : Fin 2 → ℤ) (1 : ℂ)) ![-1, 1] = 2
    simp
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  exact two_ne_zero hc.symm

/-- Exact logarithmic Mahler measure $m_2(2 Z_1 Z_2^{-1} - 1) = \log 2 > 0$. -/
theorem laurentLogMahlerMeasure_exampleBivariateLaurent₁ :
    laurentLogMahlerMeasure exampleBivariateLaurent₁ = Real.log 2 := by
  have hnorm (z : Fin 2 → Circle) :
      ‖laurentEvalTorus exampleBivariateLaurent₁ z‖ =
        ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) (2 * MvPolynomial.X 0 - MvPolynomial.X 1)‖ := by
    have hval : laurentEvalTorus exampleBivariateLaurent₁ z * (z 1 : ℂ) =
        2 * (z 0 : ℂ) - (z 1 : ℂ) := by
      simp only [exampleBivariateLaurent₁, map_sub, ContinuousMap.sub_apply,
        laurentEvalTorus_single, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_one, zpow_neg_one, zpow_zero]
      have hz1 : (z 1 : ℂ) ≠ 0 := Circle.coe_ne_zero (z 1)
      calc
        (2 * ((z 0 : ℂ) * (z 1 : ℂ)⁻¹) - 1 * (1 * 1)) * (z 1 : ℂ)
          = 2 * (z 0 : ℂ) * ((z 1 : ℂ)⁻¹ * (z 1 : ℂ)) - (z 1 : ℂ) := by ring
        _ = 2 * (z 0 : ℂ) - (z 1 : ℂ) := by rw [inv_mul_cancel₀ hz1, mul_one]
    have hmv : MvPolynomial.eval (fun i : Fin 2 ↦ (z i : ℂ))
        (2 * MvPolynomial.X 0 - MvPolynomial.X 1) = 2 * (z 0 : ℂ) - (z 1 : ℂ) := by simp
    calc
      ‖laurentEvalTorus exampleBivariateLaurent₁ z‖
        = ‖laurentEvalTorus exampleBivariateLaurent₁ z‖ * ‖(z 1 : ℂ)‖ := by
            rw [Circle.norm_coe, mul_one]
      _ = ‖laurentEvalTorus exampleBivariateLaurent₁ z * (z 1 : ℂ)‖ := (norm_mul _ _).symm
      _ = ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) (2 * MvPolynomial.X 0 - MvPolynomial.X 1)‖ := by
            rw [hval, hmv]
  rw [laurentLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    ← MvPolynomial.logMahlerMeasure_two_mul_X_zero_sub_X_one, MvPolynomial.logMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [hnorm, eval_unitAddTorusToPiCircle]

/-- Concrete variable-dimension integer matrix sequence $A_i = \mathrm{geomBoydMatrix}\; 2\; (i+1)\;
(i+2) \in M_{2, i+1}(\mathbb{Z})$ whose column dimension $i + 1$ and Boyd height $i + 2$ both tend
to $\infty$. -/
def exampleMatrixSeq (i : ℕ) : Matrix (Fin 2) (Fin (i + 1)) ℤ :=
  geomBoydMatrix 2 (i + 1) (i + 2)

/-- Exact finite Boyd height $\mu(A_i) = i + 2$ for every $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem matrixBoydHeight_exampleMatrixSeq (i : ℕ) :
    matrixBoydHeight (exampleMatrixSeq i) = ((i + 2 : ℕ) : ℕ∞) :=
  matrixBoydHeight_geomBoydMatrix_eq (by omega) (by omega) (by omega)

/-- The Boyd heights `matrixBoydHeight (exampleMatrixSeq i)` diverge to `⊤` as `i → ∞`. -/
theorem tendsto_matrixBoydHeight_exampleMatrixSeq :
    Filter.Tendsto (fun i ↦ matrixBoydHeight (exampleMatrixSeq i)) Filter.atTop (𝓝 ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  rw [matrixBoydHeight_exampleMatrixSeq]
  exact_mod_cast (by omega : N < i + 2)

/-- Along the variable-dimension sequence `exampleMatrixSeq i` ($m_i = i + 1 \to \infty$,
$\mu(A_i) = i + 2 \to \infty$), the $(i + 1)$-torus Mahler measures $m_{i+1}(P_1^{(A_i)})$ of
`exampleBivariateLaurent₁` converge to $\log 2 > 0$. -/
theorem tendsto_exampleBivariateLaurent₁_exampleMatrixSeq :
    Filter.Tendsto
      (fun i ↦ laurentLogMahlerMeasure
        (laurentMatrixSubst (exampleMatrixSeq i) exampleBivariateLaurent₁))
      Filter.atTop (𝓝 (Real.log 2)) := by
  rw [← laurentLogMahlerMeasure_exampleBivariateLaurent₁]
  exact tendsto_laurentLogMahlerMeasure_seq (by omega) exampleBivariateLaurent₁_ne_zero
    (fun i ↦ by omega) tendsto_matrixBoydHeight_exampleMatrixSeq

/-- Joint variable-dimension convergence of both `laurentGenLogMahlerMeasure` and
`laurentProdLogMahlerMeasure` for the nonzero bivariate Laurent pair
`![exampleBivariateLaurent₁, exampleBivariateLaurent₂]` along `exampleMatrixSeq`. -/
theorem tendsto_exampleFamily_genLog_and_prodLog :
    (∀ j : Fin 2, (![exampleBivariateLaurent₁, exampleBivariateLaurent₂] :
      Fin 2 → AddMonoidAlgebra ℂ (Fin 2 → ℤ)) j ≠ 0) ∧
    Filter.Tendsto
      (fun i ↦ laurentGenLogMahlerMeasure fun j : Fin 2 ↦
        laurentMatrixSubst (exampleMatrixSeq i)
          (![exampleBivariateLaurent₁, exampleBivariateLaurent₂] j))
      Filter.atTop
      (𝓝 (laurentGenLogMahlerMeasure ![exampleBivariateLaurent₁, exampleBivariateLaurent₂])) ∧
    Filter.Tendsto
      (fun i ↦ laurentProdLogMahlerMeasure fun j : Fin 2 ↦
        laurentMatrixSubst (exampleMatrixSeq i)
          (![exampleBivariateLaurent₁, exampleBivariateLaurent₂] j))
      Filter.atTop
      (𝓝 (laurentProdLogMahlerMeasure ![exampleBivariateLaurent₁, exampleBivariateLaurent₂])) := by
  have hP : ∀ j : Fin 2,
      (![exampleBivariateLaurent₁, exampleBivariateLaurent₂] :
        Fin 2 → AddMonoidAlgebra ℂ (Fin 2 → ℤ)) j ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨exampleBivariateLaurent₁_ne_zero, exampleBivariateLaurent₂_ne_zero⟩
  exact ⟨hP,
    tendsto_laurentGenLogMahlerMeasure_seq (by omega) hP (fun _ ↦ by omega)
      tendsto_matrixBoydHeight_exampleMatrixSeq,
    tendsto_laurentProdLogMahlerMeasure_seq (by omega) hP (fun _ ↦ by omega)
      tendsto_matrixBoydHeight_exampleMatrixSeq⟩

end Papers.arxiv_2508_05910
