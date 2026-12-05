module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2510_05386.Defs
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Sobolev Smoothness Norm Bound (`lem:sobolevBound`)

This module formalizes weak multi-index partial derivatives, the $W^{k,1}(\mathbb{R}^n)$
Sobolev membership predicate and norm, and the Fourier smoothness bound
$\|g\|_{F^k} \le \max\{1, n^{k/2 - 1}\} \|g\|_{W^{k,1}(\mathbb{R}^n)}$ (Lemma 5,
`\label{lem:sobolevBound}`) from Appendix A.1 of Foss and Lamperski (`arXiv:2510.05386v1`).

## Main declarations

- `testMultiDeriv`, `HasWeakPartialDeriv`, `multiPartialDeriv`, `multiIndexLeSet`,
  `MemSobolevW1`, `sobolevW1Norm`: multi-index test-function derivatives, weak partial derivatives
  $D^\alpha g$, Sobolev membership $g \in W^{k,1}(\mathbb{R}^n)$, and the
  $W^{k,1}(\mathbb{R}^n)$ norm.
- `hasWeakLineDerivOn_of_hasWeakPartialDeriv`, `norm_fourier_mul_prod_pow_le`,
  `fourierSmoothnessNorm_le_sobolevW1Norm`: weak Fourier derivative decay and bound
  $\|g\|_{F^k} \le \max\{1, n^{k/2 - 1}\} \|g\|_{W^{k,1}(\mathbb{R}^n)}$ for all
  $g \in W^{k,1}(\mathbb{R}^n)$ (Lemma 5, `\label{lem:sobolevBound}`).
- `memSobolevW1_of_contDiff`, `fourierSmoothnessNorm_le_sobolevW1Norm_of_contDiff`,
  `exists_memSobolevW1_not_contDiff`: $C^k(\mathbb{R}^n)$ specialization and a non-$C^1$ tent
  witness in $W^{1,1}(\mathbb{R})$.

## Source correspondence

- `approximation.tex` (Lemma 5 `\label{lem:sobolevBound}`, `\label{eq:pNormRelations}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform LineDeriv RealInnerProductSpace
  SchwartzMap Topology

public section

/-! ### Weak Multi-Index Partial Derivatives and $W^{k,1}(\mathbb{R}^n)$ Norm -/

private noncomputable def testMultiDerivAux {n : ℕ} :
    ℕ → (Fin n → ℕ) → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) →
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)
  | 0, _, φ => φ
  | k + 1, α, φ =>
    if h : k < n then
      (LineDeriv.lineDerivOp (EuclideanSpace.single (⟨k, h⟩ : Fin n) (1 : ℝ)))^[α ⟨k, h⟩]
        (testMultiDerivAux k α φ)
    else testMultiDerivAux k α φ

/-- Multi-index test-function derivative operator
$D^\alpha \varphi = \partial_1^{\alpha_1}\cdots\partial_n^{\alpha_n}\varphi$ on
$\mathcal{D}(\mathbb{R}^n)$. -/
noncomputable def testMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  testMultiDerivAux n α φ

private lemma testMultiDerivAux_zero {n : ℕ} (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    testMultiDerivAux m 0 φ = φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [testMultiDerivAux]
    split_ifs with h
    · simp [ih]
    · exact ih

lemma testMultiDeriv_zero {n : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    testMultiDeriv (0 : Fin n → ℕ) φ = φ :=
  testMultiDerivAux_zero n φ

private lemma lineDerivOp_iterate_comm {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∂_{v} ((LineDeriv.lineDerivOp w)^[r] φ) = (LineDeriv.lineDerivOp w)^[r] (∂_{v} φ) := by
  induction r generalizing φ with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      TestFunction.lineDerivOp_comm, ih]

private lemma lineDerivOp_testMultiDerivAux_comm {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (v : EuclideanSpace ℝ (Fin n)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∂_{v} (testMultiDerivAux m α φ) = testMultiDerivAux m α (∂_{v} φ) := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    dsimp [testMultiDerivAux]
    split_ifs with h
    · rw [lineDerivOp_iterate_comm, ih]
    · exact ih φ

private lemma testMultiDerivAux_add_single {n : ℕ} (i : Fin n) (m : ℕ) :
    ∀ (α : Fin n → ℕ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
      (i.1 < m →
        testMultiDerivAux m (α + Pi.single i 1) φ =
          ∂_{EuclideanSpace.single i (1 : ℝ)} (testMultiDerivAux m α φ)) ∧
      (m ≤ i.1 →
        testMultiDerivAux m (α + Pi.single i 1) φ = testMultiDerivAux m α φ) := by
  induction m with
  | zero =>
    intro α φ
    exact ⟨fun hi ↦ by omega, fun _ ↦ rfl⟩
  | succ m ih =>
    intro α φ
    refine ⟨fun hi ↦ ?_, fun hm ↦ ?_⟩
    · dsimp [testMultiDerivAux]
      split_ifs with h
      · have hih := ih α φ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | hieq
        · have hne : (⟨m, h⟩ : Fin n) ≠ i := fun heq ↦ by
            have := congrArg Fin.val heq
            dsimp at this; omega
          have hcoord : (Pi.single i (1 : ℕ) : Fin n → ℕ) ⟨m, h⟩ = 0 := by simp [hne]
          rw [hcoord, add_zero, hih.1 him, lineDerivOp_iterate_comm]
        · have heq : (⟨m, h⟩ : Fin n) = i := Fin.ext hieq.symm
          have hcoord : (Pi.single i (1 : ℕ) : Fin n → ℕ) ⟨m, h⟩ = 1 := by simp [heq]
          rw [hcoord, Function.iterate_succ_apply', hih.2 (by omega), heq]
      · exact (ih α φ).1 (by have := i.isLt; omega)
    · dsimp [testMultiDerivAux]
      split_ifs with h
      · have hne : (⟨m, h⟩ : Fin n) ≠ i := fun heq ↦ by
          have := congrArg Fin.val heq
          dsimp at this; omega
        have hcoord : (Pi.single i (1 : ℕ) : Fin n → ℕ) ⟨m, h⟩ = 0 := by simp [hne]
        rw [hcoord, add_zero, (ih α φ).2 (by omega)]
      · exact (ih α φ).2 (by omega)

lemma testMultiDeriv_add_single {n : ℕ} (i : Fin n) (α : Fin n → ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    testMultiDeriv (α + Pi.single i 1) φ =
      ∂_{EuclideanSpace.single i (1 : ℝ)} (testMultiDeriv α φ) :=
  (testMultiDerivAux_add_single i n α φ).1 i.isLt

lemma testMultiDeriv_add_single_comm {n : ℕ} (i : Fin n) (α : Fin n → ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    testMultiDeriv (α + Pi.single i 1) φ =
      testMultiDeriv α (∂_{EuclideanSpace.single i (1 : ℝ)} φ) :=
  (testMultiDeriv_add_single i α φ).trans (lineDerivOp_testMultiDerivAux_comm n α _ φ)

lemma testMultiDeriv_single {n : ℕ} (i : Fin n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    testMultiDeriv (Pi.single i 1) φ = ∂_{EuclideanSpace.single i (1 : ℝ)} φ := by
  simpa [zero_add, testMultiDeriv_zero] using testMultiDeriv_add_single i 0 φ

/-- Weak multi-index partial derivative predicate: $d = D^\alpha g$ in the sense of
distributions on $\mathbb{R}^n$, with both $g$ and $d$ locally integrable. -/
def HasWeakPartialDeriv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (α : Fin n → ℕ) (d : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  LocallyIntegrable g volume ∧ LocallyIntegrable d volume ∧
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ x, (testMultiDeriv α φ : EuclideanSpace ℝ (Fin n) → ℝ) x • g x =
        (-1 : ℝ) ^ (∑ i, α i) • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • d x

lemma HasWeakPartialDeriv.locallyIntegrable {n : ℕ} {g d : EuclideanSpace ℝ (Fin n) → ℂ}
    {α : Fin n → ℕ} (h : HasWeakPartialDeriv g α d) : LocallyIntegrable g volume := h.1

lemma HasWeakPartialDeriv.locallyIntegrable_deriv {n : ℕ}
    {g d : EuclideanSpace ℝ (Fin n) → ℂ} {α : Fin n → ℕ}
    (h : HasWeakPartialDeriv g α d) : LocallyIntegrable d volume := h.2.1

lemma HasWeakPartialDeriv.integral_eq {n : ℕ} {g d : EuclideanSpace ℝ (Fin n) → ℂ}
    {α : Fin n → ℕ} (h : HasWeakPartialDeriv g α d)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x, (testMultiDeriv α φ : EuclideanSpace ℝ (Fin n) → ℝ) x • g x =
      (-1 : ℝ) ^ (∑ i, α i) • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • d x :=
  h.2.2 φ

lemma hasWeakPartialDeriv_zero_iff {n : ℕ} {g d : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakPartialDeriv g 0 d ↔ LocallyIntegrable g volume ∧ LocallyIntegrable d volume ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • g x =
          ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • d x := by
  simp [HasWeakPartialDeriv, testMultiDeriv_zero]

lemma HasWeakPartialDeriv.ae_eq_self {n : ℕ} {g d : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakPartialDeriv g 0 d) : d =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq h.locallyIntegrable_deriv h.locallyIntegrable ?_
  intro ψ hψ hψc
  exact ((hasWeakPartialDeriv_zero_iff.mp h).2.2 ⟨ψ, hψ, hψc, by simp⟩).symm

lemma HasWeakPartialDeriv.ae_eq {n : ℕ} {g d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    {α : Fin n → ℕ} (h₁ : HasWeakPartialDeriv g α d₁)
    (h₂ : HasWeakPartialDeriv g α d₂) : d₁ =ᵐ[volume] d₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq h₁.locallyIntegrable_deriv h₂.locallyIntegrable_deriv ?_
  intro ψ hψ hψc
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := ⟨ψ, hψ, hψc, by simp⟩
  have heq : (-1 : ℝ) ^ (∑ i, α i) • ∫ x, ψ x • d₁ x =
      (-1 : ℝ) ^ (∑ i, α i) • ∫ x, ψ x • d₂ x :=
    (h₁.integral_eq φ).symm.trans (h₂.integral_eq φ)
  have h1 := congrArg (fun z : ℂ ↦ (-1 : ℝ) ^ (∑ i, α i) • z) heq
  simpa [smul_smul, ← mul_pow] using h1

lemma hasWeakPartialDeriv_single_iff {n : ℕ} {g d : EuclideanSpace ℝ (Fin n) → ℂ}
    {i : Fin n} :
    HasWeakPartialDeriv g (Pi.single i 1) d ↔
      TauCeti.HasWeakLineDerivOn volume ⊤ g d (EuclideanSpace.single i (1 : ℝ)) := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction, HasWeakPartialDeriv]
  simp only [Opens.coe_top, locallyIntegrableOn_univ, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte, pow_one, neg_smul, one_smul, testMultiDeriv_single, TestFunction.lineDerivOp_apply]
  exact ⟨fun ⟨hg, hd, h⟩ ↦ ⟨inferInstance, hg, hd, h⟩, fun ⟨_, hg, hd, h⟩ ↦ ⟨hg, hd, h⟩⟩

/-- Adjacent weak multi-index partial derivatives satisfy `TauCeti.HasWeakLineDerivOn`. -/
theorem hasWeakLineDerivOn_of_hasWeakPartialDeriv {n : ℕ}
    {g d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℂ} {α : Fin n → ℕ} (i : Fin n)
    (h₁ : HasWeakPartialDeriv g α d₁)
    (h₂ : HasWeakPartialDeriv g (α + Pi.single i 1) d₂) :
    TauCeti.HasWeakLineDerivOn volume ⊤ d₁ d₂ (EuclideanSpace.single i (1 : ℝ)) := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_univ.mpr h₁.locallyIntegrable_deriv,
    locallyIntegrableOn_univ.mpr h₂.locallyIntegrable_deriv, fun φ ↦ ?_⟩
  let m := ∑ j, α j
  let dφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := ∂_{EuclideanSpace.single i (1 : ℝ)} φ
  have hstep1 :
      (-1 : ℝ) ^ m • ∫ x, (dφ : EuclideanSpace ℝ (Fin n) → ℝ) x • d₁ x =
      ∫ x, (testMultiDeriv α dφ : EuclideanSpace ℝ (Fin n) → ℝ) x • g x := by
    simpa [m, dφ] using (h₁.integral_eq dφ).symm
  have hstep2 :
      ∫ x, (testMultiDeriv (α + Pi.single i 1) φ :
        EuclideanSpace ℝ (Fin n) → ℝ) x • g x =
      (-1 : ℝ) ^ (m + 1) • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • d₂ x := by
    simpa [m, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using h₂.integral_eq φ
  have hcomb :
      (-1 : ℝ) ^ m • ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) • d₁ x =
      (-1 : ℝ) ^ (m + 1) • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • d₂ x := by
    have hrew : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) • d₁ x) =
        fun x ↦ (dφ : EuclideanSpace ℝ (Fin n) → ℝ) x • d₁ x := by
      ext x; simp [dφ, TestFunction.lineDerivOp_apply]
    rw [hrew]
    exact hstep1.trans ((congrArg (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
      ∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x • g x)
      (testMultiDeriv_add_single_comm i α φ).symm).trans hstep2)
  have hpow1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hpow2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, hpow1, one_mul]
  have hfin := congrArg (fun z : ℂ ↦ (-1 : ℝ) ^ m • z) hcomb
  rw [smul_smul, smul_smul, hpow1, hpow2, one_smul, neg_one_smul] at hfin
  exact hfin

/-- Canonical weak multi-index partial derivative $D^\alpha g$, choosing a witness from
`HasWeakPartialDeriv g α` when one exists and defaulting to $0$ otherwise. -/
noncomputable def multiPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  @dite _ (∃ d, HasWeakPartialDeriv g α d) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

lemma hasWeakPartialDeriv_multiPartialDeriv {n : ℕ} {α : Fin n → ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (h : ∃ d, HasWeakPartialDeriv g α d) :
    HasWeakPartialDeriv g α (multiPartialDeriv α g) := by
  dsimp [multiPartialDeriv]
  split_ifs
  exact h.choose_spec

lemma multiPartialDeriv_ae_eq {n : ℕ} {α : Fin n → ℕ}
    {g d : EuclideanSpace ℝ (Fin n) → ℂ} (hd : HasWeakPartialDeriv g α d) :
    multiPartialDeriv α g =ᵐ[volume] d :=
  (hasWeakPartialDeriv_multiPartialDeriv ⟨d, hd⟩).ae_eq hd

/-- Finite index set of multi-indices $\alpha : \mathrm{Fin}\,n \to \mathbb{N}$ of order
$|\alpha| = \sum_{i=1}^n \alpha_i \le k$. -/
def multiIndexLeSet (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter (fun α ↦ ∑ i, α i ≤ k)

lemma mem_multiIndexLeSet_iff {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexLeSet n k ↔ ∑ i, α i ≤ k := by
  simp only [multiIndexLeSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦
    le_trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)) hsum,
    hsum⟩⟩

/-- Sobolev space membership $g \in W^{k,1}(\mathbb{R}^n)$: every multi-index $\alpha$ of order
$|\alpha| \le k$ has an $L^1(\mathbb{R}^n)$ weak partial derivative $D^\alpha g$. -/
def MemSobolevW1 {n : ℕ} (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∃ d, HasWeakPartialDeriv g α d ∧ Integrable d volume

lemma MemSobolevW1.integrable_multiPartialDeriv {n k : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemSobolevW1 k g)
    {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k) :
    Integrable (multiPartialDeriv α g) volume := by
  obtain ⟨d, hd, hdi⟩ := hg α hα
  exact hdi.congr (multiPartialDeriv_ae_eq hd).symm

lemma MemSobolevW1.hasWeakPartialDeriv_multiPartialDeriv {n k : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemSobolevW1 k g)
    {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k) :
    HasWeakPartialDeriv g α (multiPartialDeriv α g) :=
  let ⟨d, hd, _⟩ := hg α hα
  Papers.arxiv_2510_05386.hasWeakPartialDeriv_multiPartialDeriv ⟨d, hd⟩

/-- Sobolev $W^{k,1}(\mathbb{R}^n)$ norm
$\|g\|_{W^{k,1}(\mathbb{R}^n)} =
\sum_{|\alpha| \le k} \int_{\mathbb{R}^n} |D^\alpha g(x)| \, dx$. -/
noncomputable def sobolevW1Norm {n : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeSet n k, ∫ x, ‖multiPartialDeriv α g x‖

lemma sobolevW1Norm_def {n : ℕ} (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    sobolevW1Norm k g = ∑ α ∈ multiIndexLeSet n k, ∫ x, ‖multiPartialDeriv α g x‖ := by
  unfold sobolevW1Norm; rfl

/-! ### Weak Fourier Derivative Identity and Lemma 5 (`\label{lem:sobolevBound}`) -/

private lemma fourier_eq_of_hasWeakLineDerivOn {n : ℕ}
    {u u' : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n)}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ u u' v)
    (hu : Integrable u volume) (hu' : Integrable u' volume)
    (ω : EuclideanSpace ℝ (Fin n)) :
    𝓕 u' ω = (2 * Real.pi * Complex.I * (inner ℝ ω v : ℂ)) * 𝓕 u ω := by
  let E := EuclideanSpace ℝ (Fin n)
  let U : Lp ℂ 1 (volume : Measure E) := (memLp_one_iff_integrable.mpr hu).toLp u
  let U' : Lp ℂ 1 (volume : Measure E) := (memLp_one_iff_integrable.mpr hu').toLp u'
  have hU : (U : E → ℂ) =ᵐ[volume] u := (memLp_one_iff_integrable.mpr hu).coeFn_toLp
  have hU' : (U' : E → ℂ) =ᵐ[volume] u' := (memLp_one_iff_integrable.mpr hu').coeFn_toLp
  have hweakL : TauCeti.HasWeakLineDerivOn volume ⊤ (U : E → ℂ) (U' : E → ℂ) v :=
    (hweak.congr_ae (by simpa using hU.symm)).congr_ae_deriv (by simpa using hU'.symm)
  have hFT : 𝓕 (U' : 𝓢'(E, ℂ)) =
      (2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (inner ℝ x v : ℂ))
          (𝓕 (U : 𝓢'(E, ℂ))) := by
    rw [← hweakL.lineDerivOp_toTemperedDistribution_eq]
    simpa using TemperedDistribution.fourier_lineDerivOp_eq (U : 𝓢'(E, ℂ)) v
  have hcont_lhs : Continuous (𝓕 u') :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu'
  have hcont_rhs : Continuous
      (fun η : E ↦ (2 * Real.pi * Complex.I * (inner ℝ η v : ℂ)) * 𝓕 u η) := by
    have hFu : Continuous (𝓕 u) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hu
    fun_prop
  have hae : 𝓕 u' =ᵐ[volume] fun η ↦ (2 * Real.pi * Complex.I * (inner ℝ η v : ℂ)) * 𝓕 u η := by
    refine ae_eq_of_integral_contDiff_smul_eq hcont_lhs.locallyIntegrable
      hcont_rhs.locallyIntegrable fun ψ hψ hψc ↦ ?_
    have hψ_supp : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
    have hψ_diff : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
    let φ : 𝓢(E, ℂ) := hψ_supp.toSchwartzMap hψ_diff
    have heval := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hFT
    rw [Lp.fourier_toTemperedDistribution_apply U' hu' hU' φ,
      smul_apply, TemperedDistribution.smulLeftCLM_apply_apply] at heval
    have htemp : (fun η : E ↦ (inner ℝ η v : ℂ)).HasTemperateGrowth := by fun_prop
    rw [Lp.fourier_toTemperedDistribution_apply U hu hU
      (SchwartzMap.smulLeftCLM ℂ (fun η : E ↦ (inner ℝ η v : ℂ)) φ)] at heval
    have hleft : ∫ η, ψ η • 𝓕 u' η = ∫ η, φ η • 𝓕 u' η := by
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      change ψ η • 𝓕 u' η = (ψ η : ℂ) • 𝓕 u' η
      rw [Complex.real_smul, smul_eq_mul]
    have hright :
        (2 * Real.pi * Complex.I) •
          ∫ η, (SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (inner ℝ x v : ℂ)) φ) η • 𝓕 u η =
        ∫ η, ψ η • ((2 * Real.pi * Complex.I * (inner ℝ η v : ℂ)) * 𝓕 u η) := by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp]
      change (2 * Real.pi * Complex.I) • (((inner ℝ η v : ℂ) * (ψ η : ℂ)) • 𝓕 u η) =
        ψ η • ((2 * Real.pi * Complex.I * (inner ℝ η v : ℂ)) * 𝓕 u η)
      simp only [Complex.real_smul, smul_eq_mul]
      ring
    exact hleft.trans (heval.trans hright)
  exact congrFun (hcont_lhs.ae_eq_iff_eq volume hcont_rhs |>.mp hae) ω

private lemma fourier_multiPartialDeriv_eq {n k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : MemSobolevW1 k g) :
    ∀ m : ℕ, ∀ α : Fin n → ℕ, ∑ i, α i = m → m ≤ k → ∀ ω : EuclideanSpace ℝ (Fin n),
      𝓕 (multiPartialDeriv α g) ω =
        (2 * Real.pi * Complex.I) ^ m * (∏ i : Fin n, (ω.ofLp i : ℂ) ^ α i) * 𝓕 g ω := by
  intro m
  induction m with
  | zero =>
    intro α hsum _ ω
    have hα0 : α = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    subst hα0
    have hae : multiPartialDeriv 0 g =ᵐ[volume] g :=
      (hg.hasWeakPartialDeriv_multiPartialDeriv (by simp)).ae_eq_self
    simp only [pow_zero, one_mul, Pi.zero_apply, Finset.prod_const_one]
    simp only [Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  | succ m ih =>
    intro α hsum hm ω
    have hne0 : ∑ i, α i ≠ 0 := by omega
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero hi_ne
    let β : Fin n → ℕ := Function.update α i (α i - 1)
    have hα_eq : α = β + Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [β]; omega
      · simp [β, hj]
    have hβ_sum : ∑ j, β j = m := by
      have h1 := congrArg (fun f : Fin n → ℕ ↦ ∑ j, f j) hα_eq
      simp_rw [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] at h1
      simp only [Finset.mem_univ, ↓reduceIte] at h1
      omega
    have hβ_le : ∑ j, β j ≤ k := by omega
    have hα_le : ∑ j, α j ≤ k := by omega
    have hweak := hasWeakLineDerivOn_of_hasWeakPartialDeriv i
      (hg.hasWeakPartialDeriv_multiPartialDeriv hβ_le)
      (hα_eq ▸ hg.hasWeakPartialDeriv_multiPartialDeriv hα_le)
    have hfourier := fourier_eq_of_hasWeakLineDerivOn hweak
      (hg.integrable_multiPartialDeriv hβ_le)
      (hα_eq ▸ hg.integrable_multiPartialDeriv hα_le) ω
    have hinner : inner ℝ ω (EuclideanSpace.single i (1 : ℝ)) = ω.ofLp i := by
      simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq']
    rw [hα_eq, hfourier, hinner, ih β hβ_sum (by omega) ω]
    have hprod :
        ∏ j : Fin n, (ω.ofLp j : ℂ) ^ (β + Pi.single i (1 : ℕ) : Fin n → ℕ) j =
          (ω.ofLp i : ℂ) * ∏ j : Fin n, (ω.ofLp j : ℂ) ^ β j := by
      simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [mul_comm, Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod, pow_succ]
    ring

/-- Fourier-transform derivative decay bound for weak multi-index partial derivatives:
$|\hat{g}(\omega)| (2\pi)^{|\alpha|} |\omega^\alpha| \le \|D^\alpha g\|_{L^1(\mathbb{R}^n)}$
for all $\omega \in \mathbb{R}^n$ and $g \in W^{k,1}(\mathbb{R}^n)$ with $|\alpha| \le k$. -/
theorem norm_fourier_mul_prod_pow_le {n k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : MemSobolevW1 k g) {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k)
    (ω : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 g ω‖ * ((2 * Real.pi) ^ (∑ i, α i) * ∏ i : Fin n, |ω.ofLp i| ^ α i) ≤
      ∫ x, ‖multiPartialDeriv α g x‖ := by
  have heq := fourier_multiPartialDeriv_eq hg (∑ i, α i) α rfl hα ω
  have hnorm_eq : ‖𝓕 (multiPartialDeriv α g) ω‖ =
      ‖𝓕 g ω‖ * ((2 * Real.pi) ^ (∑ i, α i) * ∏ i : Fin n, |ω.ofLp i| ^ α i) := by
    rw [heq, norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one,
      norm_prod]
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [← hnorm_eq]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

private lemma norm_pow_le_rpow_sum_abs_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (ω : EuclideanSpace ℝ (Fin n)) :
    ‖ω‖ ^ k ≤ (n : ℝ) ^ ((k : ℝ) / 2 - 1) * ∑ i : Fin n, |ω.ofLp i| ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_half : (1 : ℝ) ≤ (k : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
  have hconv := (convexOn_rpow hk_half).map_sum_le
    (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := fun i : Fin n ↦ |ω.ofLp i| ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [Finset.sum_const, mul_inv_cancel₀ hn_pos.ne'])
    (fun _ _ ↦ mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  have hsum_sq : ∑ i : Fin n, |ω.ofLp i| ^ 2 = ‖ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hlhs : ((n : ℝ)⁻¹ * ‖ω‖ ^ 2) ^ ((k : ℝ) / 2) =
      ((n : ℝ) ^ ((k : ℝ) / 2))⁻¹ * ‖ω‖ ^ k := by
    rw [Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (sq_nonneg _), Real.inv_rpow hn_pos.le,
      ← Real.rpow_natCast ‖ω‖ 2, ← Real.rpow_mul (norm_nonneg ω), ← Real.rpow_natCast ‖ω‖ k]
    ring_nf
  have hrhs : ∑ i : Fin n, (|ω.ofLp i| ^ 2) ^ ((k : ℝ) / 2) = ∑ i : Fin n, |ω.ofLp i| ^ k :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast |ω.ofLp i| 2, ← Real.rpow_mul (abs_nonneg _),
        ← Real.rpow_natCast |ω.ofLp i| k]; ring_nf
  rw [hsum_sq, hlhs, hrhs] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_pos_of_pos hn_pos ((k : ℝ) / 2)).le
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos ((k : ℝ) / 2)).ne',
    one_mul, ← mul_assoc, show (n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ)⁻¹ = (n : ℝ) ^ ((k : ℝ) / 2 - 1) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, sub_eq_add_neg]] at hmul
  exact hmul

private lemma one_add_two_pi_norm_pow_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ω : EuclideanSpace ℝ (Fin n)) :
    1 + (2 * Real.pi * ‖ω‖) ^ k ≤
      max 1 ((n : ℝ) ^ ((k : ℝ) / 2 - 1)) *
        (1 + (2 * Real.pi) ^ k * ∑ i : Fin n, |ω.ofLp i| ^ k) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hmax : max 1 ((n : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1)) = 1 :=
      max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
    have hnorm1 : ‖ω‖ ≤ ∑ i : Fin n, |ω.ofLp i| := by
      have hsq : ‖ω‖ ^ 2 ≤ (∑ i : Fin n, |ω.ofLp i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
          (s := Finset.univ) (f := fun i : Fin n ↦ |ω.ofLp i|) (fun _ _ ↦ abs_nonneg _)
      nlinarith [norm_nonneg ω, Finset.sum_nonneg (s := Finset.univ)
        (fun (i : Fin n) _ ↦ abs_nonneg (ω.ofLp i))]
    rw [hmax, one_mul]; simp only [pow_one]; nlinarith [Real.pi_pos]
  · have hk_ge2 : 2 ≤ k := Nat.succ_le_of_lt hk2
    have hnrpow : 1 ≤ (n : ℝ) ^ ((k : ℝ) / 2 - 1) :=
      Real.one_le_rpow hn1 (by have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge2; linarith)
    rw [max_eq_right hnrpow, mul_pow]
    have hterm2 : (2 * Real.pi) ^ k * ‖ω‖ ^ k ≤
        (n : ℝ) ^ ((k : ℝ) / 2 - 1) * ((2 * Real.pi) ^ k * ∑ i : Fin n, |ω.ofLp i| ^ k) :=
      (mul_le_mul_of_nonneg_left (norm_pow_le_rpow_sum_abs_pow hn hk_ge2 ω)
        (by positivity)).trans_eq (by ring)
    linarith

/-- Sobolev upper bound on the Fourier smoothness norm (Lemma 5, `\label{lem:sobolevBound}`):
for all $n \ge 1$, $k \ge 1$, and $g \in W^{k,1}(\mathbb{R}^n, \mathbb{C})$,
$\|g\|_{F^k} \le \max\{1, n^{k/2 - 1}\} \|g\|_{W^{k,1}(\mathbb{R}^n)}$. -/
theorem fourierSmoothnessNorm_le_sobolevW1Norm {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemSobolevW1 k g) :
    fourierSmoothnessNorm k g ≤
      ENNReal.ofReal (max 1 ((n : ℝ) ^ ((k : ℝ) / 2 - 1)) * sobolevW1Norm k g) := by
  rw [fourierSmoothnessNorm_def]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
  let s₀ : Finset (Fin n → ℕ) :=
    insert (0 : Fin n → ℕ) (Finset.univ.image (fun i : Fin n ↦ Pi.single i k))
  have hs₀_sub : s₀ ⊆ multiIndexLeSet n k := by
    intro α hα; rw [mem_multiIndexLeSet_iff]
    simp only [s₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hα
    rcases hα with rfl | ⟨i, rfl⟩ <;> simp [Pi.single_apply]
  have hsingle_ne : ∀ i : Fin n, (Pi.single i k : Fin n → ℕ) ≠ 0 := fun i h ↦ by
    have hi := congrFun h i; simp at hi; omega
  have hsingle_inj : Set.InjOn (fun i : Fin n ↦ (Pi.single i k : Fin n → ℕ)) Set.univ := by
    intro i _ j _ hij; by_contra hne
    have hi := congrFun hij i; simp [Ne.symm hne] at hi; omega
  have hs₀_sum : ∑ α ∈ s₀, ∫ x, ‖multiPartialDeriv α g x‖ =
      (∫ x, ‖multiPartialDeriv 0 g x‖) +
        ∑ i : Fin n, ∫ x, ‖multiPartialDeriv (Pi.single i k) g x‖ := by
    simp only [s₀]
    rw [Finset.sum_insert (by simp [hsingle_ne]),
      Finset.sum_image (fun i _ j _ hij ↦ hsingle_inj (Set.mem_univ i) (Set.mem_univ j) hij)]
  have h0_bound : ‖𝓕 g ω‖ ≤ ∫ x, ‖multiPartialDeriv 0 g x‖ := by
    simpa using norm_fourier_mul_prod_pow_le hg (α := 0) (by simp) ω
  have hi_bound : ∀ i : Fin n,
      ‖𝓕 g ω‖ * ((2 * Real.pi) ^ k * |ω.ofLp i| ^ k) ≤
        ∫ x, ‖multiPartialDeriv (Pi.single i k) g x‖ := fun i ↦ by
    have hsum_single : ∑ j : Fin n, (Pi.single i k : Fin n → ℕ) j = k := by simp [Pi.single_apply]
    have hprod_single : ∏ j : Fin n, |ω.ofLp j| ^ (Pi.single i k : Fin n → ℕ) j =
        |ω.ofLp i| ^ k := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h := norm_fourier_mul_prod_pow_le hg (α := Pi.single i k)
      (by simp [hsum_single]) ω
    rwa [hsum_single, hprod_single] at h
  have hlk_le : ‖𝓕 g ω‖ * (1 + (2 * Real.pi) ^ k * ∑ i : Fin n, |ω.ofLp i| ^ k) ≤
      sobolevW1Norm k g := by
    calc
      ‖𝓕 g ω‖ * (1 + (2 * Real.pi) ^ k * ∑ i : Fin n, |ω.ofLp i| ^ k)
        = ‖𝓕 g ω‖ + ∑ i : Fin n, ‖𝓕 g ω‖ * ((2 * Real.pi) ^ k * |ω.ofLp i| ^ k) := by
          rw [mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (∫ x, ‖multiPartialDeriv 0 g x‖) +
            ∑ i : Fin n, ∫ x, ‖multiPartialDeriv (Pi.single i k) g x‖ :=
          add_le_add h0_bound (Finset.sum_le_sum fun i _ ↦ hi_bound i)
      _ = ∑ α ∈ s₀, ∫ x, ‖multiPartialDeriv α g x‖ := hs₀_sum.symm
      _ ≤ sobolevW1Norm k g := by
          rw [sobolevW1Norm_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hs₀_sub
            (fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  calc
    ‖𝓕 g ω‖ * (1 + (2 * Real.pi * ‖ω‖) ^ k)
      ≤ ‖𝓕 g ω‖ * (max 1 ((n : ℝ) ^ ((k : ℝ) / 2 - 1)) *
          (1 + (2 * Real.pi) ^ k * ∑ i : Fin n, |ω.ofLp i| ^ k)) :=
        mul_le_mul_of_nonneg_left (one_add_two_pi_norm_pow_le hn hk ω) (norm_nonneg _)
    _ = max 1 ((n : ℝ) ^ ((k : ℝ) / 2 - 1)) *
          (‖𝓕 g ω‖ * (1 + (2 * Real.pi) ^ k * ∑ i : Fin n, |ω.ofLp i| ^ k)) := by ring
    _ ≤ max 1 ((n : ℝ) ^ ((k : ℝ) / 2 - 1)) * sobolevW1Norm k g :=
        mul_le_mul_of_nonneg_left hlk_le (le_trans zero_le_one (le_max_left _ _))

private lemma hasWeakPartialDeriv_aux_contDiff {n k : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_diff : ContDiff ℝ k g)
    (α : Fin n → ℕ) :
    ∀ m : ℕ, m ≤ n →
      ∀ s : ℕ, s = ∑ j : Fin n, (if j.1 < m then α j else 0) → s ≤ k →
        ∃ (v : Fin s → EuclideanSpace ℝ (Fin n)),
          (∀ j, ‖v j‖ = 1) ∧
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
            ∫ x, (testMultiDerivAux m α φ : EuclideanSpace ℝ (Fin n) → ℝ) x • g x =
              (-1 : ℝ) ^ s • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
                iteratedFDeriv ℝ s g x v) := by
  intro m hm
  induction m with
  | zero =>
    intro s hs _
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun φ ↦ ?_⟩
    simp [testMultiDerivAux]
  | succ m ih =>
    intro s hs hsk
    have hm_lt : m < n := hm
    let im : Fin n := ⟨m, hm_lt⟩
    let s₀ : ℕ := ∑ j : Fin n, (if j.1 < m then α j else 0)
    have hs_eq : s = s₀ + α im := by
      rw [hs, show α im = ∑ j : Fin n, (if j = im then α j else 0) by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjm : j.1 < m
      · have hj1 : j.1 < m + 1 := Nat.lt_succ_of_lt hjm
        have hjne : j ≠ im := fun heq ↦ by have := congrArg Fin.val heq; simp [im] at this; omega
        simp [hjm, hj1, hjne]
      · by_cases hjeq : j = im
        · subst hjeq; simp [im]
        · have hj1 : ¬ (j.1 < m + 1) := fun h ↦
            hjeq (Fin.ext (by dsimp [im]; omega))
          simp [hjm, hj1, hjeq]
    obtain ⟨v₀, hv₀, hφ₀⟩ := ih (Nat.le_of_lt hm_lt) s₀ rfl (by omega)
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single im (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
    have hstep : ∀ r : ℕ, s₀ + r ≤ k →
        ∃ (v : Fin (s₀ + r) → EuclideanSpace ℝ (Fin n)),
          (∀ j, ‖v j‖ = 1) ∧
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
            ∫ x, (testMultiDerivAux m α ((LineDeriv.lineDerivOp e)^[r] φ) :
                EuclideanSpace ℝ (Fin n) → ℝ) x • g x =
              (-1 : ℝ) ^ (s₀ + r) • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
                iteratedFDeriv ℝ (s₀ + r) g x v) := by
      intro r hr
      induction r with
      | zero => exact ⟨v₀, hv₀, hφ₀⟩
      | succ r ihr =>
        obtain ⟨vr, hvr, hφr⟩ := ihr (by omega)
        refine ⟨Fin.cons e vr, Fin.cases he_norm hvr, fun φ ↦ ?_⟩
        let dr : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ iteratedFDeriv ℝ (s₀ + r) g x vr
        let dr1 : EuclideanSpace ℝ (Fin n) → ℂ :=
          fun x ↦ iteratedFDeriv ℝ (s₀ + r + 1) g x (Fin.cons e vr)
        have hcont_dr : Continuous dr :=
          (ContinuousMultilinearMap.apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n)) ℂ
            vr).continuous.comp
            (hg_diff.continuous_iteratedFDeriv (by exact_mod_cast (by omega : s₀ + r ≤ k)))
        have hcont_dr1 : Continuous dr1 :=
          (ContinuousMultilinearMap.apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n)) ℂ
            (Fin.cons e vr)).continuous.comp
            (hg_diff.continuous_iteratedFDeriv (by exact_mod_cast (by omega : s₀ + r + 1 ≤ k)))
        have hdiff : ∀ x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))), HasLineDerivAt ℝ dr (dr1 x) x e := fun x _ ↦ by
          have hiter_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (s₀ + r) g) x :=
            (hg_diff.differentiable_iteratedFDeriv
              (by exact_mod_cast (by omega : s₀ + r < k))) x
          have hcomp : HasFDerivAt dr
              (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ (s₀ + r) g y vr) x) x :=
            ((ContinuousMultilinearMap.apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n)) ℂ
              vr).hasFDerivAt.comp x hiter_diff.hasFDerivAt).differentiableAt.hasFDerivAt
          have hval : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ (s₀ + r) g y vr) x e = dr1 x :=
            (hiter_diff.iteratedFDeriv_succ_apply_left' (m := Fin.cons e vr)).symm
          simpa [dr, dr1, hval] using hcomp.hasLineDerivAt e
        have hweak := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          (hcont_dr.locallyIntegrable.locallyIntegrableOn _)
          ((hcont_dr1.locallyIntegrable (μ := volume)).locallyIntegrableOn _) hdiff
        let deφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := ∂_{e} φ
        have hφ_ibp :
            ∫ x, (deφ : EuclideanSpace ℝ (Fin n) → ℝ) x • dr x =
              -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • dr1 x := by
          have hrew : (fun x ↦ (deφ : EuclideanSpace ℝ (Fin n) → ℝ) x • dr x) =
              fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e • dr x := by
            ext x; simp [deφ, TestFunction.lineDerivOp_apply]
          rw [hrew]
          exact hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ
        rw [Function.iterate_succ_apply, hφr deφ, hφ_ibp]
        change (-1 : ℝ) ^ (s₀ + r) • (-∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • dr1 x) =
          (-1 : ℝ) ^ (s₀ + (r + 1)) • ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • dr1 x
        rw [smul_neg, ← add_assoc, pow_succ, mul_smul, neg_one_smul, smul_neg]
    obtain ⟨v, hv, hφv⟩ := hstep (α im) (by omega)
    subst hs_eq
    refine ⟨v, hv, fun φ ↦ ?_⟩
    dsimp [testMultiDerivAux]
    rw [dite_eq_left hm_lt, ← lineDerivOp_testMultiDerivAux_comm_iter m α e (α im) φ]
    exact hφv φ
where
  lineDerivOp_testMultiDerivAux_comm_iter {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
      (v : EuclideanSpace ℝ (Fin n)) (r : ℕ)
      (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
      testMultiDerivAux m α ((LineDeriv.lineDerivOp v)^[r] φ) =
        (LineDeriv.lineDerivOp v)^[r] (testMultiDerivAux m α φ) := by
    induction r generalizing φ with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← lineDerivOp_testMultiDerivAux_comm, ih]

/-- Every classical $C^k(\mathbb{R}^n)$ function with integrable derivatives up to order $k$
belongs to $W^{k,1}(\mathbb{R}^n)$ (`MemSobolevW1 k g`). -/
theorem memSobolevW1_of_contDiff {n k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg_diff : ContDiff ℝ k g)
    (hg_int : ∀ m ≤ k, Integrable (iteratedFDeriv ℝ m g) volume) :
    MemSobolevW1 k g := by
  intro α hα
  have hsum_eq : ∑ j : Fin n, α j = ∑ j : Fin n, (if j.1 < n then α j else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  obtain ⟨v, hv, hφv⟩ :=
    hasWeakPartialDeriv_aux_contDiff hg_diff α n le_rfl (∑ i, α i) hsum_eq hα
  let d : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ iteratedFDeriv ℝ (∑ i, α i) g x v
  have hd_cont : Continuous d :=
    (ContinuousMultilinearMap.apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n)) ℂ v).continuous.comp
      (hg_diff.continuous_iteratedFDeriv (by exact_mod_cast hα))
  have hd_int : Integrable d volume := by
    refine (hg_int (∑ i, α i) hα).norm.mono' hd_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hbd := (iteratedFDeriv ℝ (∑ i, α i) g x).le_opNorm v
    simpa [d, hv] using hbd
  exact ⟨d, ⟨hg_diff.continuous.locallyIntegrable, hd_cont.locallyIntegrable, hφv⟩, hd_int⟩

/-- $C^k(\mathbb{R}^n)$ corollary of `fourierSmoothnessNorm_le_sobolevW1Norm`
(Lemma 5, `\label{lem:sobolevBound}`). -/
theorem fourierSmoothnessNorm_le_sobolevW1Norm_of_contDiff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_diff : ContDiff ℝ k g)
    (hg_int : ∀ m ≤ k, Integrable (iteratedFDeriv ℝ m g) volume) :
    fourierSmoothnessNorm k g ≤
      ENNReal.ofReal (max 1 ((n : ℝ) ^ ((k : ℝ) / 2 - 1)) * sobolevW1Norm k g) :=
  fourierSmoothnessNorm_le_sobolevW1Norm hn hk (memSobolevW1_of_contDiff hg_diff hg_int)

/-- Non-$C^1$ Sobolev witness: the tent function $g(x) = \max\{0, 1 - |x_0|\}$ belongs to
$W^{1,1}(\mathbb{R})$ (`MemSobolevW1 1 g`) without being $C^1$, so
`fourierSmoothnessNorm_le_sobolevW1Norm` applies to functions outside $C^1(\mathbb{R})$. -/
theorem exists_memSobolevW1_not_contDiff :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℂ,
      MemSobolevW1 1 g ∧ ¬ ContDiff ℝ 1 g ∧
        fourierSmoothnessNorm 1 g ≤ ENNReal.ofReal (sobolevW1Norm 1 g) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.relu (1 - |x.ofLp 0|)
  let g : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (f x : ℂ)
  let f' : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    if |x.ofLp 0| < 1 then (if 0 < x.ofLp 0 then -1 else 1) else 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h1 := Real.lipschitzWith_relu.dist_le_mul (1 - |x.ofLp 0|) (1 - |y.ofLp 0|)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    refine h1.trans ?_
    rw [show (1 - |x.ofLp 0|) - (1 - |y.ofLp 0|) = |y.ofLp 0| - |x.ofLp 0| by ring]
    calc
      |(|y.ofLp 0| - |x.ofLp 0|)| ≤ |y.ofLp 0 - x.ofLp 0| := abs_abs_sub_abs_le _ _
      _ = |(x - y).ofLp 0| := by rw [abs_sub_comm]; rfl
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      _ = dist x y := (dist_eq_norm x y).symm
  have hae_bad : volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ ({-1, 0, 1} : Set ℝ)} = 0 := by
    have hmp : MeasurePreserving
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) volume volume :=
      (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).comp
        (PiLp.volume_preserving_ofLp (ι := Fin 1))
    rw [show {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ ({-1, 0, 1} : Set ℝ)} =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) ⁻¹' ({-1, 0, 1} : Set ℝ) from rfl,
      hmp.measure_preimage (Set.Finite.measurableSet (by simp)).nullMeasurableSet]
    exact Set.Finite.measure_zero (by simp) volume
  have hline : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set _) →
        HasLineDerivAt ℝ f (f' x) x e₀ := by
    filter_upwards [compl_mem_ae_iff.mpr hae_bad] with x hx _
    let u : ℝ := x.ofLp 0
    have hx_ne : u ∉ ({-1, 0, 1} : Set ℝ) := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_ne
    have hval_add : ∀ t : ℝ, (x + t • e₀).ofLp 0 = u + t := fun t ↦ by
      simp [u, e₀, EuclideanSpace.single]
    have hev_eq : (fun t : ℝ ↦ Real.relu (1 - |u + t|)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t ↦ f' x * t + f x) := by
      rcases lt_or_gt_of_ne hx_ne.2.2 with hx1 | hx1
      · rcases lt_or_gt_of_ne hx_ne.1 with hxm1 | hxm1
        · have hnhds : Iio (-1 - u) ∈ 𝓝 (0 : ℝ) :=
            isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith))
          filter_upwards [hnhds] with t ht
          have hlt : u + t < -1 := by linarith [Set.mem_Iio.mp ht]
          have hlt_abs : 1 < |u + t| := by rw [abs_of_neg (by linarith)]; linarith
          have hnot : ¬ (|u| < 1) := by rw [abs_of_neg (by linarith)]; linarith
          simp [f', f, show x.ofLp 0 = u from rfl, hnot,
            Real.relu_of_nonpos (by linarith : 1 - |u + t| ≤ 0),
            Real.relu_of_nonpos (by linarith : 1 - |u| ≤ 0)]
        · rcases lt_or_gt_of_ne hx_ne.2.1 with hx0 | hx0
          · have hnhds : Ioo (-1 - u) (-u) ∈ 𝓝 (0 : ℝ) :=
              isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
            filter_upwards [hnhds] with t ht
            have h1 : -1 < u + t := by linarith [ht.1]
            have h2 : u + t < 0 := by linarith [ht.2]
            have habs_x : |u| < 1 := abs_lt.mpr ⟨hxm1, hx1⟩
            have hnot0 : ¬ (0 < u) := not_lt.mpr hx0.le
            simp only [f', f, show x.ofLp 0 = u from rfl, habs_x, ↓reduceIte, hnot0]
            rw [abs_of_neg h2, abs_of_neg hx0,
              Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith)]
            ring
          · have hnhds : Ioo (-u) (1 - u) ∈ 𝓝 (0 : ℝ) :=
              isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
            filter_upwards [hnhds] with t ht
            have h1 : 0 < u + t := by linarith [ht.1]
            have h2 : u + t < 1 := by linarith [ht.2]
            have habs_x : |u| < 1 := abs_lt.mpr ⟨hxm1, hx1⟩
            simp only [f', f, show x.ofLp 0 = u from rfl, habs_x, ↓reduceIte, hx0]
            rw [abs_of_pos h1, abs_of_pos hx0,
              Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith)]
            ring
      · have hnhds : Ioi (1 - u) ∈ 𝓝 (0 : ℝ) :=
          isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
        filter_upwards [hnhds] with t ht
        have hgt : 1 < u + t := by linarith [Set.mem_Ioi.mp ht]
        have hgt_abs : 1 < |u + t| := by rw [abs_of_pos (by linarith)]; linarith
        have hnot : ¬ (|u| < 1) := by rw [abs_of_pos (by linarith)]; linarith
        simp [f', f, show x.ofLp 0 = u from rfl, hnot,
          Real.relu_of_nonpos (by linarith : 1 - |u + t| ≤ 0),
          Real.relu_of_nonpos (by linarith : 1 - |u| ≤ 0)]
    have hd : HasDerivAt (fun t : ℝ ↦ f' x * t + f x) (f' x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (f' x)).add_const (f x)
    simpa [HasLineDerivAt, f, hval_add] using hd.congr_of_eventuallyEq hev_eq
  have hweak_f : TauCeti.HasWeakLineDerivOn volume ⊤ f f' e₀ :=
    hf_lip.locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn hline
  have hweak_g : TauCeti.HasWeakLineDerivOn volume ⊤ g (fun x ↦ (f' x : ℂ)) e₀ := by
    simpa [g] using hweak_f.clm_comp Complex.ofRealCLM
  have hg_int : Integrable g volume := by
    have hcont : Continuous g := Complex.continuous_ofReal.comp hf_lip.continuous
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    · have hle : f x ≤ 1 := by
        dsimp [f]
        exact (Real.relu_le_abs _).trans (by
          rw [abs_of_nonneg (sub_nonneg.mpr _)]
          · exact sub_le_self 1 (abs_nonneg _)
          · rw [mem_closedBall_zero_iff] at hx
            exact (PiLp.norm_apply_le x 0).trans hx)
      have hnn : 0 ≤ f x := Real.relu_nonneg _
      simp [g, hx, Complex.norm_real, Real.norm_of_nonneg hnn, hle]
    · have hgt : 1 < |x.ofLp 0| := by
        rw [mem_closedBall_zero_iff, not_le] at hx
        simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hx
      simp [g, f, hx, Real.relu_of_nonpos (by linarith : 1 - |x.ofLp 0| ≤ 0)]
  have hg'_int : Integrable (fun x ↦ (f' x : ℂ)) volume := by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (f' x : ℂ)) := by
      refine Complex.continuous_ofReal.measurable.comp ?_
      have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp hx0) measurable_const)
        (Measurable.ite (measurableSet_lt measurable_const hx0) measurable_const measurable_const)
        measurable_const
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    · dsimp [f']
      split_ifs <;> simp [hx]
    · have hgt : 1 < |x.ofLp 0| := by
        rw [mem_closedBall_zero_iff, not_le] at hx
        simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hx
      simp [f', hx, not_lt.mpr hgt.le]
  have hmem : MemSobolevW1 1 g := by
    intro α hα
    have hα_le : α 0 ≤ 1 := by simpa using hα
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα_le with h0 | h1
    · have hα0 : α = 0 := by ext i; fin_cases i; exact h0
      subst hα0
      exact ⟨g, hasWeakPartialDeriv_zero_iff.mpr
        ⟨hg_int.locallyIntegrable, hg_int.locallyIntegrable, fun _ ↦ rfl⟩, hg_int⟩
    · have hα1 : α = Pi.single 0 1 := by ext i; fin_cases i; simp [h1]
      subst hα1
      exact ⟨fun x ↦ (f' x : ℂ), hasWeakPartialDeriv_single_iff.mpr hweak_g, hg'_int⟩
  have hnot : ¬ ContDiff ℝ 1 g := by
    intro hcd
    have hdiff_g : DifferentiableAt ℝ g 0 := hcd.differentiable one_ne_zero 0
    have hdiff_f : DifferentiableAt ℝ f 0 :=
      (Complex.reCLM.differentiableAt.comp 0 hdiff_g : DifferentiableAt ℝ (fun x ↦ f x) 0)
    have hdiff_f0 : DifferentiableAt ℝ f ((0 : ℝ) • e₀) := by simpa [zero_smul] using hdiff_f
    have hline_f : DifferentiableAt ℝ (fun t : ℝ ↦ f (t • e₀)) 0 :=
      DifferentiableAt.comp (x := (0 : ℝ)) (g := f) (f := fun t : ℝ ↦ t • e₀)
        hdiff_f0 (differentiableAt_id.smul_const e₀)
    have hcomp_eq : (fun t : ℝ ↦ f (t • e₀)) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ 1 - |t|) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)] with t ht
      have hnorm_t : (t • e₀).ofLp 0 = t := by simp [e₀, EuclideanSpace.single]
      have habs_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      simp [f, hnorm_t, Real.relu_of_nonneg (sub_nonneg.mpr habs_le)]
    have hdiff_sub : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - |t|) 0 :=
      hline_f.congr_of_eventuallyEq hcomp_eq.symm
    have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      simpa using ((differentiableAt_const (1 : ℝ)).sub hdiff_sub)
    exact not_differentiableAt_abs_zero hdiff_abs
  refine ⟨g, hmem, hnot, ?_⟩
  have hle := fourierSmoothnessNorm_le_sobolevW1Norm (n := 1) (k := 1) le_rfl le_rfl hmem
  simpa using hle

end

end Papers.arxiv_2510_05386
