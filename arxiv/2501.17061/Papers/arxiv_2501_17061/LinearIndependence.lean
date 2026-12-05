module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.NumberTheory.Transcendental.ElementaryValues
public import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Linear Independence of Trigonometric Functions and Uniqueness of Algebraic Quantum States

This module establishes the transcendental linear-independence foundation and phase-recovery
machinery for two-basis pure-state quantum tomography on algebraic states (`arXiv:2501.17061v1`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
using `TauCeti.linearIndependent_exp`.

## Main declarations

- `Papers.arxiv_2501_17061.lindemann_weierstrass_exp`,
  `Papers.arxiv_2501_17061.lindemann_weierstrass_exp_finset`: linear independence over the
  field of algebraic numbers of complex exponentials at pairwise distinct algebraic arguments.
- `Papers.arxiv_2501_17061.linearIndependent_cos_sin_complex`,
  `Papers.arxiv_2501_17061.linearIndependent_cos_sin_real`,
  `Papers.arxiv_2501_17061.grouped_trig_vanishing`,
  `Papers.arxiv_2501_17061.not_linearIndependent_cos_sin_of_zero_angle`: linear independence of
  $\{\cos\theta_j, \sin\theta_j\}$ over algebraic numbers when the nonzero algebraic angles
  $\theta_j$ have pairwise distinct absolute values, proved via Euler's exponential decomposition,
  together with the zero-angle sharpness counterexample.
- `Papers.arxiv_2501_17061.NonDegenerateAnglesOn`,
  `Papers.arxiv_2501_17061.NonDegenerateAngles`,
  `Papers.arxiv_2501_17061.NonDegeneratePairwiseAngles`,
  `Papers.arxiv_2501_17061.nonDegenerateAngles_iff_pairwise`,
  `Papers.arxiv_2501_17061.nonDegenerateAngles_of_three_le`: non-degeneracy predicates
  requiring algebraic angles whose ordered differences $\theta_s - \theta_l$ ($s < l$) are nonzero
  and have pairwise distinct absolute values, together with their unordered-pair equivalence and
  the automatic non-vanishing deduction for $d \ge 3$.
- `Papers.arxiv_2501_17061.geomAngleTwo`,
  `Papers.arxiv_2501_17061.geomAngleTwoShift`,
  `Papers.arxiv_2501_17061.nonDegenerateAngles_geomAngleTwo`,
  `Papers.arxiv_2501_17061.nonDegenerateAngles_geomAngleTwoShift`: verification that geometric
  powers of $2$ ($\theta_k = 2^k z_0$ and $\theta_k = 2^{k-1} z_0$ for $z_0 \ne 0$ algebraic)
  satisfy `NonDegenerateAngles`.
- `Papers.arxiv_2501_17061.geomAngleThree`,
  `Papers.arxiv_2501_17061.ternary_sum_injective_abs`,
  `Papers.arxiv_2501_17061.nonDegenerateAngles_geomAngleThree`: uniqueness up to sign of ternary
  linear combinations $\sum_i v_i 3^i z_0$ ($v_i \in \{-1, 0, 1\}$) and non-degeneracy of
  $\theta_k = 3^k z_0$.
- `Papers.arxiv_2501_17061.primeSqrtAngle`,
  `Papers.arxiv_2501_17061.nonDegenerateAngles_primeSqrt`: non-degeneracy of square roots
  $\theta_i = \sqrt{p_i}$ of distinct prime numbers.
- `Papers.arxiv_2501_17061.diagPhaseLinearMap`,
  `Papers.arxiv_2501_17061.phase_recovery_of_constant_row_unitary`,
  `Papers.arxiv_2501_17061.phase_recovery_of_constant_row_unitary_univ`: diagonal phase
  operators on `EuclideanSpace ℂ ι` and global-phase recovery from computational-basis moduli
  and a single constant-row unitary measurement probability.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Methods, *Linear Independence Theorem*:
    `lindemann_weierstrass_exp`, `linearIndependent_cos_sin_complex`,
    `linearIndependent_cos_sin_real`, `not_linearIndependent_cos_sin_of_zero_angle`.
  - Main text and Supplementary Information:
    `NonDegenerateAnglesOn`, `NonDegenerateAngles`, `NonDegeneratePairwiseAngles`,
    `nonDegenerateAngles_iff_pairwise`, `nonDegenerateAngles_of_three_le`, `geomAngleTwo`,
    `geomAngleTwoShift`, `nonDegenerateAngles_geomAngleTwo`,
    `nonDegenerateAngles_geomAngleTwoShift`, `primeSqrtAngle`, `nonDegenerateAngles_primeSqrt`.
  - Supplementary Information:
    `grouped_trig_vanishing`, `geomAngleThree`, `ternary_sum_injective_abs`,
    `nonDegenerateAngles_geomAngleThree`.
  - Supplementary Information, qudit and multi-qubit uniqueness proofs: `diagPhaseLinearMap`,
    `phase_recovery_of_constant_row_unitary`.

## Formalization Notes

- Lemma 2 (`\label{lemma:linear_indep}`, `arXiv:2501.17061v1`, `main_arxiv_r1.tex:995–1000`) omits
  the nonzero-angle requirement $\theta_i \ne 0$ (counterexample:
  `not_linearIndependent_cos_sin_of_zero_angle`, since $\sin 0 = 0$); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped InnerProductSpace

section LindemannWeierstrass

private lemma isAlgebraic_ofReal {r : ℝ} (hr : IsAlgebraic ℚ r) : IsAlgebraic ℚ (r : ℂ) :=
  hr.algebraMap (A := ℂ)

private lemma isAlgebraic_I : IsAlgebraic ℚ Complex.I :=
  (Complex.isIntegral_I ℚ).isAlgebraic

private lemma isAlgebraic_conj {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (starRingEnd ℂ z) := by
  obtain ⟨P, hP_ne, hP_eval⟩ := hz
  refine ⟨P, hP_ne, ?_⟩
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by ext q; simp
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    hP_eval, map_zero]

/-- **Lindemann–Weierstrass theorem over algebraic numbers**: if `u i` are pairwise distinct
complex numbers algebraic over `ℚ` and `c i` are complex numbers algebraic over `ℚ` such that
$\sum_i c_i e^{u_i} = 0$, then $c_i = 0$ for all $i$. -/
theorem lindemann_weierstrass_exp {ι : Type*} [Fintype ι] {u c : ι → ℂ}
    (hu_alg : ∀ i, IsAlgebraic ℚ (u i)) (hu_inj : Function.Injective u)
    (hc_alg : ∀ i, IsAlgebraic ℚ (c i)) (hsum : ∑ i, c i * Complex.exp (u i) = 0) :
    ∀ i, c i = 0 := by
  let u' : ι → integralClosure ℚ ℂ := fun i ↦ ⟨u i, (hu_alg i).isIntegral⟩
  have hu'_inj : Function.Injective u' := fun i j hij ↦ hu_inj (congr_arg Subtype.val hij)
  have hlin := Fintype.linearIndependent_iff.mp (TauCeti.linearIndependent_exp u' hu'_inj)
  let c' : ι → integralClosure ℚ ℂ := fun i ↦ ⟨c i, (hc_alg i).isIntegral⟩
  have hsum' : ∑ i, c' i • Complex.exp (u' i : ℂ) = 0 := by
    simpa [c', u', Subalgebra.smul_def] using hsum
  exact fun i ↦ congr_arg Subtype.val (hlin c' hsum' i)

/-- Finset-indexed form of `lindemann_weierstrass_exp`: if `u` is injective and algebraic on a
finite set `s` and `c` is algebraic on `s`, then $\sum_{i \in s} c_i e^{u_i} = 0$ forces
$c_i = 0$ for all $i \in s$. -/
theorem lindemann_weierstrass_exp_finset {ι : Type*} (s : Finset ι) {u c : ι → ℂ}
    (hu_alg : ∀ i ∈ s, IsAlgebraic ℚ (u i)) (hu_inj : Set.InjOn u s)
    (hc_alg : ∀ i ∈ s, IsAlgebraic ℚ (c i))
    (hsum : ∑ i ∈ s, c i * Complex.exp (u i) = 0) :
    ∀ i ∈ s, c i = 0 := by
  have h := lindemann_weierstrass_exp (u := fun x : s ↦ u x.1) (c := fun x : s ↦ c x.1)
    (fun x ↦ hu_alg x.1 x.2) (fun x y hxy ↦ Subtype.ext (hu_inj x.2 y.2 hxy))
    (fun x ↦ hc_alg x.1 x.2)
    ((Finset.sum_coe_sort s (fun i ↦ c i * Complex.exp (u i))).trans hsum)
  exact fun i hi ↦ h ⟨i, hi⟩

end LindemannWeierstrass

section TrigLinearIndependence

private def signedIExp {κ : Type*} (Δ : κ → ℝ) : κ ⊕ κ → ℂ
  | Sum.inl k => -(Complex.I * (Δ k : ℂ))
  | Sum.inr k => Complex.I * (Δ k : ℂ)

private lemma signedIExp_injective {κ : Type*} {Δ : κ → ℝ}
    (hΔ_ne : ∀ k, Δ k ≠ 0) (hΔ_abs : ∀ k₁ k₂, k₁ ≠ k₂ → |Δ k₁| ≠ |Δ k₂|) :
    Function.Injective (signedIExp Δ) := by
  have h_eq : ∀ k₁ k₂, Δ k₁ = Δ k₂ → k₁ = k₂ := fun k₁ k₂ heq ↦
    by_contra fun hne ↦ hΔ_abs k₁ k₂ hne (congr_arg abs heq)
  have h_neg : ∀ k₁ k₂, Δ k₁ = -Δ k₂ → False := by
    intro k₁ k₂ heq
    by_cases h : k₁ = k₂
    · subst h; apply hΔ_ne k₁; linarith
    · apply hΔ_abs k₁ k₂ h; rw [heq, abs_neg]
  rintro (k₁ | k₁) (k₂ | k₂) hij
  · simp only [signedIExp, neg_inj, mul_eq_mul_left_iff, Complex.I_ne_zero, or_false,
      Complex.ofReal_inj] at hij
    exact congr_arg Sum.inl (h_eq k₁ k₂ hij)
  · simp only [signedIExp] at hij
    have h0 : Complex.I * ((Δ k₁ : ℂ) + (Δ k₂ : ℂ)) = 0 := by linear_combination -hij
    simp only [mul_eq_zero, Complex.I_ne_zero, false_or, ← Complex.ofReal_add,
      Complex.ofReal_eq_zero] at h0
    exact False.elim (h_neg k₁ k₂ (eq_neg_of_add_eq_zero_left h0))
  · simp only [signedIExp] at hij
    have h0 : Complex.I * ((Δ k₁ : ℂ) + (Δ k₂ : ℂ)) = 0 := by linear_combination hij
    simp only [mul_eq_zero, Complex.I_ne_zero, false_or, ← Complex.ofReal_add,
      Complex.ofReal_eq_zero] at h0
    exact False.elim (h_neg k₁ k₂ (eq_neg_of_add_eq_zero_left h0))
  · simp only [signedIExp, mul_eq_mul_left_iff, Complex.I_ne_zero, or_false,
      Complex.ofReal_inj] at hij
    exact congr_arg Sum.inr (h_eq k₁ k₂ hij)

private lemma euler_comb_eq (a b : ℂ) (θ : ℝ) :
    ((a + Complex.I * b) / 2) * Complex.exp (-(Complex.I * (θ : ℂ))) +
      ((a - Complex.I * b) / 2) * Complex.exp (Complex.I * (θ : ℂ)) =
      a * Complex.cos (θ : ℂ) + b * Complex.sin (θ : ℂ) := by
  have hpos : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hneg : Complex.exp (-(Complex.I * (θ : ℂ))) =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    have heq : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hpos, hneg]
  calc
    (a + Complex.I * b) / 2 * (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) +
        (a - Complex.I * b) / 2 * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)
        = a * Complex.cos (θ : ℂ) - b * Complex.sin (θ : ℂ) * Complex.I ^ 2 := by ring
    _ = a * Complex.cos (θ : ℂ) + b * Complex.sin (θ : ℂ) := by rw [Complex.I_sq]; ring

/-- **Linear independence of cosine and sine over algebraic complex scalars**: if $\theta_i \in
\mathbb{R}$ are nonzero algebraic numbers with pairwise distinct absolute values, then
$\{\cos\theta_i, \sin\theta_i\}$ are linearly independent over complex numbers algebraic over
`ℚ`. -/
theorem linearIndependent_cos_sin_complex {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (hθ_alg : ∀ i, IsAlgebraic ℚ (θ i)) (hθ_ne : ∀ i, θ i ≠ 0)
    (hθ_abs : ∀ i j, i ≠ j → |θ i| ≠ |θ j|) {a b : ι → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hb : ∀ i, IsAlgebraic ℚ (b i))
    (hsum : ∑ i, (a i * Complex.cos (θ i) + b i * Complex.sin (θ i)) = 0) :
    ∀ i, a i = 0 ∧ b i = 0 := by
  let c : ι ⊕ ι → ℂ := fun x ↦ match x with
    | Sum.inl i => (a i + Complex.I * b i) / 2
    | Sum.inr i => (a i - Complex.I * b i) / 2
  have hu_alg : ∀ x, IsAlgebraic ℚ (signedIExp θ x) := by
    rintro (i | i)
    · exact (isAlgebraic_I.mul (isAlgebraic_ofReal (hθ_alg i))).neg
    · exact isAlgebraic_I.mul (isAlgebraic_ofReal (hθ_alg i))
  have hc_alg : ∀ x, IsAlgebraic ℚ (c x) := by
    have htwo : IsAlgebraic ℚ (2 : ℂ) := by
      simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
    rintro (i | i)
    · simpa [c, div_eq_mul_inv] using ((ha i).add (isAlgebraic_I.mul (hb i))).mul htwo.inv
    · simpa [c, div_eq_mul_inv] using ((ha i).sub (isAlgebraic_I.mul (hb i))).mul htwo.inv
  have hsum_exp : ∑ x : ι ⊕ ι, c x * Complex.exp (signedIExp θ x) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [signedIExp, c, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ euler_comb_eq (a i) (b i) (θ i)).trans hsum
  have hzero := lindemann_weierstrass_exp hu_alg (signedIExp_injective hθ_ne hθ_abs)
    hc_alg hsum_exp
  intro i
  have h1 : (a i + Complex.I * b i) / 2 = 0 := hzero (Sum.inl i)
  have h2 : (a i - Complex.I * b i) / 2 = 0 := hzero (Sum.inr i)
  have ha0 : a i = 0 := by linear_combination h1 + h2
  have hbI0 : Complex.I * b i = 0 := by linear_combination h1 - h2
  exact ⟨ha0, (mul_eq_zero.mp hbI0).resolve_left Complex.I_ne_zero⟩

/-- **Linear independence of cosine and sine over algebraic real scalars**: real-valued
specialization of `linearIndependent_cos_sin_complex`. -/
theorem linearIndependent_cos_sin_real {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (hθ_alg : ∀ i, IsAlgebraic ℚ (θ i)) (hθ_ne : ∀ i, θ i ≠ 0)
    (hθ_abs : ∀ i j, i ≠ j → |θ i| ≠ |θ j|) {a b : ι → ℝ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hb : ∀ i, IsAlgebraic ℚ (b i))
    (hsum : ∑ i, (a i * Real.cos (θ i) + b i * Real.sin (θ i)) = 0) :
    ∀ i, a i = 0 ∧ b i = 0 := by
  have hsumC : ∑ i, ((a i : ℂ) * Complex.cos (θ i) + (b i : ℂ) * Complex.sin (θ i)) = 0 := by
    simpa [Complex.ofReal_sum, Complex.ofReal_cos, Complex.ofReal_sin] using
      congr_arg Complex.ofReal hsum
  have h := linearIndependent_cos_sin_complex hθ_alg hθ_ne hθ_abs
    (fun i ↦ isAlgebraic_ofReal (ha i)) (fun i ↦ isAlgebraic_ofReal (hb i)) hsumC
  exact fun i ↦ ⟨Complex.ofReal_eq_zero.mp (h i).1, Complex.ofReal_eq_zero.mp (h i).2⟩

/-- **Grouped-phase trigonometric vanishing**: if `T` is a finite set of nonzero algebraic real
numbers with pairwise distinct absolute values, and a linear combination
$\sum_{\Delta \in T} (f_1(\Delta)\cos\Delta + f_2(\Delta)\sin\Delta) = 0$ has algebraic real
coefficients on `T`, then $f_1(\Delta) = 0$ and $f_2(\Delta) = 0$ for every $\Delta \in T$. -/
theorem grouped_trig_vanishing (T : Finset ℝ)
    (hT_alg : ∀ Δ ∈ T, IsAlgebraic ℚ Δ) (hT_ne : ∀ Δ ∈ T, Δ ≠ 0)
    (hT_abs : ∀ Δ₁ ∈ T, ∀ Δ₂ ∈ T, Δ₁ ≠ Δ₂ → |Δ₁| ≠ |Δ₂|)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ Δ ∈ T, IsAlgebraic ℚ (f₁ Δ))
    (hf₂ : ∀ Δ ∈ T, IsAlgebraic ℚ (f₂ Δ))
    (hsum : ∑ Δ ∈ T, (f₁ Δ * Real.cos Δ + f₂ Δ * Real.sin Δ) = 0) :
    ∀ Δ ∈ T, f₁ Δ = 0 ∧ f₂ Δ = 0 := by
  have h := linearIndependent_cos_sin_real
    (θ := fun x : T ↦ x.1) (a := fun x : T ↦ f₁ x.1) (b := fun x : T ↦ f₂ x.1)
    (fun x ↦ hT_alg x.1 x.2) (fun x ↦ hT_ne x.1 x.2)
    (fun x y hxy ↦ hT_abs x.1 x.2 y.1 y.2 (fun hval ↦ hxy (Subtype.ext hval)))
    (fun x ↦ hf₁ x.1 x.2) (fun x ↦ hf₂ x.1 x.2)
    ((Finset.sum_coe_sort T (fun Δ ↦ f₁ Δ * Real.cos Δ + f₂ Δ * Real.sin Δ)).trans hsum)
  exact fun Δ hΔ ↦ h ⟨Δ, hΔ⟩

/-- Counterexample showing that the nonzero-angle condition $\theta_i \ne 0$ cannot be omitted
from Lemma 2: the algebraic angles $\theta = (0, 1)$ have pairwise
distinct absolute values, yet $\{\cos\theta_i, \sin\theta_i\}$ admits the nontrivial algebraic
linear relation $0 \cdot \cos 0 + 1 \cdot \sin 0 + 0 \cdot \cos 1 + 0 \cdot \sin 1 = 0$. -/
theorem not_linearIndependent_cos_sin_of_zero_angle :
    let θ : Fin 2 → ℝ := ![0, 1]
    (∀ i, IsAlgebraic ℚ (θ i)) ∧
    (∀ i j, i ≠ j → |θ i| ≠ |θ j|) ∧
    ∃ a b : Fin 2 → ℝ,
      (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i, IsAlgebraic ℚ (b i)) ∧
      (∃ i, a i ≠ 0 ∨ b i ≠ 0) ∧
      ∑ i, (a i * Real.cos (θ i) + b i * Real.sin (θ i)) = 0 := by
  refine ⟨?_, ?_, ![0, 0], ![1, 0], ?_, ?_, ⟨0, Or.inr one_ne_zero⟩, ?_⟩
  · intro i; fin_cases i <;> simp [isAlgebraic_zero, isAlgebraic_one]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp [isAlgebraic_zero]
  · intro i; fin_cases i <;> simp [isAlgebraic_zero, isAlgebraic_one]
  · simp [Fin.sum_univ_two]

end TrigLinearIndependence

section AngleConstraints

/-- Non-degeneracy of a phase assignment $\theta : \iota \to \mathbb{R}$ restricted to a finite
support set $V \subseteq \iota$: all angles on $V$ are algebraic over `ℚ`, and all ordered
differences $\theta_s - \theta_l$ for $s, l \in V$ with $s < l$ are nonzero and have pairwise
distinct absolute values. -/
def NonDegenerateAnglesOn {ι : Type*} [LinearOrder ι] (V : Finset ι) (θ : ι → ℝ) : Prop :=
  (∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
  (∀ s ∈ V, ∀ l ∈ V, s < l → θ s - θ l ≠ 0) ∧
  (∀ s ∈ V, ∀ l ∈ V, ∀ s' ∈ V, ∀ l' ∈ V,
    s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|)

/-- Definitional equality for `NonDegenerateAnglesOn`. -/
lemma nonDegenerateAnglesOn_def {ι : Type*} [LinearOrder ι] (V : Finset ι) (θ : ι → ℝ) :
    NonDegenerateAnglesOn V θ =
      ((∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
      (∀ s ∈ V, ∀ l ∈ V, s < l → θ s - θ l ≠ 0) ∧
      (∀ s ∈ V, ∀ l ∈ V, ∀ s' ∈ V, ∀ l' ∈ V,
        s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|)) :=
  rfl

/-- Logical unfolding characterization of `NonDegenerateAnglesOn`. -/
@[simp, grind =]
lemma nonDegenerateAnglesOn_iff {ι : Type*} [LinearOrder ι] (V : Finset ι) (θ : ι → ℝ) :
    NonDegenerateAnglesOn V θ ↔
      (∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
      (∀ s ∈ V, ∀ l ∈ V, s < l → θ s - θ l ≠ 0) ∧
      (∀ s ∈ V, ∀ l ∈ V, ∀ s' ∈ V, ∀ l' ∈ V,
        s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|) :=
  Iff.rfl

/-- Full-domain non-degeneracy of a phase assignment $\theta : \iota \to \mathbb{R}$ on a finite
linearly ordered index set $\iota$. -/
def NonDegenerateAngles {ι : Type*} [Fintype ι] [LinearOrder ι] (θ : ι → ℝ) : Prop :=
  NonDegenerateAnglesOn Finset.univ θ

/-- Definitional equality for `NonDegenerateAngles`. -/
lemma nonDegenerateAngles_def {ι : Type*} [Fintype ι] [LinearOrder ι] (θ : ι → ℝ) :
    NonDegenerateAngles θ = NonDegenerateAnglesOn Finset.univ θ :=
  rfl

/-- Logical characterization of `NonDegenerateAngles` in terms of `NonDegenerateAnglesOn` on
`Finset.univ`. -/
lemma nonDegenerateAngles_iff_on_univ {ι : Type*} [Fintype ι] [LinearOrder ι] (θ : ι → ℝ) :
    NonDegenerateAngles θ ↔ NonDegenerateAnglesOn Finset.univ θ :=
  Iff.rfl

/-- Unfolding characterization of `NonDegenerateAngles`. -/
@[simp, grind =]
lemma nonDegenerateAngles_iff {ι : Type*} [Fintype ι] [LinearOrder ι] (θ : ι → ℝ) :
    NonDegenerateAngles θ ↔
      (∀ i, IsAlgebraic ℚ (θ i)) ∧
      (∀ s l, s < l → θ s - θ l ≠ 0) ∧
      (∀ s l s' l', s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|) := by
  simp [NonDegenerateAngles, NonDegenerateAnglesOn]

/-- Order-independent unordered-pair formulation of angle non-degeneracy: all angles $\theta_i$
are algebraic over `ℚ`, pairwise distinct, and distinct unordered pairs $\{i, j\} \ne \{i', j'\}$
have distinct difference magnitudes $|\theta_i - \theta_j| \ne |\theta_{i'} - \theta_{j'}|$. -/
def NonDegeneratePairwiseAngles {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) : Prop :=
  (∀ i, IsAlgebraic ℚ (θ i)) ∧
  (∀ i j, i ≠ j → θ i ≠ θ j) ∧
  (∀ i j i' j', i ≠ j → i' ≠ j' → ({i, j} : Finset ι) ≠ {i', j'} → |θ i - θ j| ≠ |θ i' - θ j'|)

/-- Definitional equality for `NonDegeneratePairwiseAngles`. -/
lemma nonDegeneratePairwiseAngles_def {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    NonDegeneratePairwiseAngles θ =
      ((∀ i, IsAlgebraic ℚ (θ i)) ∧
      (∀ i j, i ≠ j → θ i ≠ θ j) ∧
      (∀ i j i' j', i ≠ j → i' ≠ j' →
        ({i, j} : Finset ι) ≠ {i', j'} → |θ i - θ j| ≠ |θ i' - θ j'|)) :=
  rfl

/-- Unfolding characterization of `NonDegeneratePairwiseAngles`. -/
@[simp, grind =]
lemma nonDegeneratePairwiseAngles_iff {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    NonDegeneratePairwiseAngles θ ↔
      (∀ i, IsAlgebraic ℚ (θ i)) ∧
      (∀ i j, i ≠ j → θ i ≠ θ j) ∧
      (∀ i j i' j', i ≠ j → i' ≠ j' →
        ({i, j} : Finset ι) ≠ {i', j'} → |θ i - θ j| ≠ |θ i' - θ j'|) :=
  Iff.rfl

private lemma unordered_pair_eq_imp_ordered {ι : Type*} [LinearOrder ι] {s l s' l' : ι}
    (hsl : s < l) (hs'l' : s' < l') (hpair : ({s, l} : Finset ι) = {s', l'}) :
    (s, l) = (s', l') := by
  have hs : s ∈ ({s', l'} : Finset ι) := hpair ▸ by simp
  have hl : l ∈ ({s', l'} : Finset ι) := hpair ▸ by simp
  have hs' : s' ∈ ({s, l} : Finset ι) := hpair.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hl hs'
  rcases hs with rfl | rfl
  · rcases hl with rfl | rfl
    · exact False.elim (lt_irrefl _ hsl)
    · rfl
  · rcases hs' with rfl | rfl
    · exact False.elim (lt_irrefl _ hs'l')
    · exact False.elim (lt_asymm hsl hs'l')

/-- Equivalence between ordered-pair `NonDegenerateAngles` and unordered-pair
`NonDegeneratePairwiseAngles` on any finite linearly ordered index type. -/
theorem nonDegenerateAngles_iff_pairwise {ι : Type*} [Fintype ι] [LinearOrder ι] (θ : ι → ℝ) :
    NonDegenerateAngles θ ↔ NonDegeneratePairwiseAngles θ := by
  rw [nonDegenerateAngles_iff, nonDegeneratePairwiseAngles_iff]
  refine ⟨fun ⟨halg, hne, habs⟩ ↦ ⟨halg, ?_, ?_⟩, fun ⟨halg, hne, habs⟩ ↦ ⟨halg, ?_, ?_⟩⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact sub_ne_zero.mp (hne i j hlt)
    · exact False.elim (hij rfl)
    · exact (sub_ne_zero.mp (hne j i hgt)).symm
  · intro i j i' j' hij hi'j' hpair
    have hord : ∀ a b : ι, a ≠ b →
        min a b < max a b ∧ ({min a b, max a b} : Finset ι) = {a, b} ∧
          |θ (min a b) - θ (max a b)| = |θ a - θ b| := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hlt,
          by simp [min_eq_left hlt.le, max_eq_right hlt.le],
          by simp [min_eq_left hlt.le, max_eq_right hlt.le]⟩
      · exact False.elim (hab rfl)
      · exact ⟨by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hgt,
          by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using Finset.pair_comm b a,
          by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using abs_sub_comm (θ b) (θ a)⟩
    obtain ⟨hlt1, hset1, habs1⟩ := hord i j hij
    obtain ⟨hlt2, hset2, habs2⟩ := hord i' j' hi'j'
    rw [← habs1, ← habs2]
    refine habs (min i j) (max i j) (min i' j') (max i' j') hlt1 hlt2 fun heq ↦ hpair ?_
    rw [← hset1, ← hset2]
    exact congr_arg (fun p : ι × ι ↦ ({p.1, p.2} : Finset ι)) heq
  · exact fun s l hsl ↦ sub_ne_zero.mpr (hne s l hsl.ne)
  · exact fun s l s' l' hsl hs'l' hne_pair ↦
      habs s l s' l' hsl.ne hs'l'.ne fun hpair ↦
        hne_pair (unordered_pair_eq_imp_ordered hsl hs'l' hpair)

/-- For dimension $d \ge 3$, distinctness of ordered difference magnitudes (condition A.2)
automatically implies $\theta_s - \theta_l \ne 0$ for all $s < l$, so conditions A.1 and A.2
alone suffice for `NonDegenerateAngles θ`. -/
theorem nonDegenerateAngles_of_three_le {d : ℕ} (hd : 3 ≤ d) (θ : Fin d → ℝ)
    (hθ_alg : ∀ i, IsAlgebraic ℚ (θ i))
    (hθ_abs : ∀ s l s' l' : Fin d,
      s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|) :
    NonDegenerateAngles θ := by
  rw [nonDegenerateAngles_iff]
  refine ⟨hθ_alg, ?_, hθ_abs⟩
  intro s l hsl hzero
  have hθ_eq : θ s = θ l := sub_eq_zero.mp hzero
  have h3 : ∃ m : Fin d, m ≠ s ∧ m ≠ l := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ ({s, l} : Finset (Fin d)) := by
      intro m _
      by_cases hms : m = s
      · simp [hms]
      · simp [hnone m hms]
    have hcard := Finset.card_le_card hsub
    have hpair : ({s, l} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨m, hms, hml⟩ := h3
  rcases lt_trichotomy m s with hms_lt | rfl | hsm_lt
  · exact hθ_abs m s m l hms_lt (hms_lt.trans hsl)
      (fun h ↦ hsl.ne (congr_arg Prod.snd h)) (by rw [hθ_eq])
  · exact hms rfl
  · rcases lt_trichotomy m l with hml_lt | rfl | hlm_lt
    · exact hθ_abs s m m l hsm_lt hml_lt
        (fun h ↦ hsm_lt.ne (congr_arg Prod.fst h)) (by rw [hθ_eq, abs_sub_comm])
    · exact hml rfl
    · exact hθ_abs s m l m (hsl.trans hlm_lt) hlm_lt
        (fun h ↦ hsl.ne (congr_arg Prod.fst h)) (by rw [hθ_eq])

end AngleConstraints

section AngleFamilies

/-- Geometric power-of-two phase sequence $\theta_k = 2^k z_0$. -/
def geomAngleTwo (z₀ : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * z₀

/-- Definitional equality for `geomAngleTwo`. -/
lemma geomAngleTwo_def (z₀ : ℝ) (k : ℕ) :
    geomAngleTwo z₀ k = (2 : ℝ) ^ k * z₀ :=
  rfl

/-- Evaluation lemma for `geomAngleTwo`. -/
@[simp, grind =]
lemma geomAngleTwo_apply (z₀ : ℝ) (k : ℕ) :
    geomAngleTwo z₀ k = (2 : ℝ) ^ k * z₀ :=
  rfl

/-- Shifted geometric power-of-two phase sequence $\theta_k = 2^{k-1} z_0$ using integer
exponentiation so that $k = 0$ evaluates to $2^{-1} z_0 = z_0 / 2$. -/
noncomputable def geomAngleTwoShift (z₀ : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((k : ℤ) - 1) * z₀

/-- Definitional equality for `geomAngleTwoShift`. -/
lemma geomAngleTwoShift_def (z₀ : ℝ) (k : ℕ) :
    geomAngleTwoShift z₀ k = (2 : ℝ) ^ ((k : ℤ) - 1) * z₀ :=
  rfl

/-- Evaluation lemma for `geomAngleTwoShift`. -/
@[simp, grind =]
lemma geomAngleTwoShift_apply (z₀ : ℝ) (k : ℕ) :
    geomAngleTwoShift z₀ k = (2 : ℝ) ^ ((k : ℤ) - 1) * z₀ :=
  rfl

/-- Rescaling identity relating `geomAngleTwoShift z₀` to `geomAngleTwo (z₀ / 2)`. -/
lemma geomAngleTwoShift_eq_geomAngleTwo (z₀ : ℝ) (k : ℕ) :
    geomAngleTwoShift z₀ k = geomAngleTwo (z₀ / 2) k := by
  rw [geomAngleTwoShift_apply, geomAngleTwo_apply, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast, zpow_one]
  ring

private lemma two_pow_diff_inj_aux {s l s' l' : ℕ} (hsl : s < l) (hs'l' : s' < l')
    (hss' : s ≤ s') (heq : 2 ^ l + 2 ^ s' = 2 ^ l' + 2 ^ s) :
    s = s' ∧ l = l' := by
  have h2l : 2 ^ l = 2 ^ s * (2 * 2 ^ (l - s - 1)) := by
    calc 2 ^ l = 2 ^ (s + (l - s - 1) + 1) := by congr 1; omega
      _ = 2 ^ s * (2 * 2 ^ (l - s - 1)) := by rw [pow_succ, pow_add]; ring
  have h2l' : 2 ^ l' = 2 ^ s * (2 ^ (s' - s) * (2 * 2 ^ (l' - s' - 1))) := by
    calc 2 ^ l' = 2 ^ (s + (s' - s) + (l' - s' - 1) + 1) := by congr 1; omega
      _ = 2 ^ s * (2 ^ (s' - s) * (2 * 2 ^ (l' - s' - 1))) := by
          rw [pow_succ, pow_add, pow_add]; ring
  have h2s' : 2 ^ s' = 2 ^ s * 2 ^ (s' - s) := by rw [← pow_add]; congr 1; omega
  have heq' : 2 ^ s * (2 * 2 ^ (l - s - 1) + 2 ^ (s' - s)) =
      2 ^ s * (2 ^ (s' - s) * (2 * 2 ^ (l' - s' - 1)) + 1) := by
    calc 2 ^ s * (2 * 2 ^ (l - s - 1) + 2 ^ (s' - s))
        = 2 ^ l + 2 ^ s' := by rw [h2l, h2s']; ring
      _ = 2 ^ l' + 2 ^ s := heq
      _ = 2 ^ s * (2 ^ (s' - s) * (2 * 2 ^ (l' - s' - 1)) + 1) := by rw [h2l']; ring
  have hcancel := Nat.mul_left_cancel (Nat.two_pow_pos s) heq'
  have hs_eq : s = s' := by
    by_contra hne
    have h2ss' : 2 ^ (s' - s) = 2 * 2 ^ (s' - s - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2ss', mul_assoc 2 (2 ^ (s' - s - 1))] at hcancel
    omega
  exact ⟨hs_eq, Nat.pow_right_injective (by norm_num : 1 < 2)
    (Nat.add_right_cancel (hs_eq ▸ heq))⟩

private lemma two_pow_diff_inj {s l s' l' : ℕ} (hsl : s < l) (hs'l' : s' < l')
    (heq : 2 ^ l + 2 ^ s' = 2 ^ l' + 2 ^ s) :
    s = s' ∧ l = l' := by
  rcases le_total s s' with hle | hle
  · exact two_pow_diff_inj_aux hsl hs'l' hle heq
  · obtain ⟨h1, h2⟩ := two_pow_diff_inj_aux hs'l' hsl hle heq.symm
    exact ⟨h1.symm, h2.symm⟩

/-- For any dimension $d$ and nonzero algebraic real number $z_0$, the geometric power-of-two
phase sequence $k \mapsto 2^k z_0$ on $\mathrm{Fin}\,d$ satisfies `NonDegenerateAngles`. -/
theorem nonDegenerateAngles_geomAngleTwo (d : ℕ) (z₀ : ℝ)
    (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    NonDegenerateAngles (fun k : Fin d ↦ geomAngleTwo z₀ k) := by
  rw [nonDegenerateAngles_iff]
  refine ⟨fun k ↦ ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).pow k.val).mul hz₀_alg, ?_, ?_⟩
  · intro s l hsl hzero
    simp only [geomAngleTwo_apply, ← sub_mul, mul_eq_zero] at hzero
    rcases hzero with hsub | hz
    · linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hsl]
    · exact hz₀_ne hz
  · intro s l s' l' hsl hs'l' hne habs
    simp only [geomAngleTwo_apply, ← sub_mul, abs_mul] at habs
    have hdiff : |(2 : ℝ) ^ s.val - (2 : ℝ) ^ l.val| =
        |(2 : ℝ) ^ s'.val - (2 : ℝ) ^ l'.val| :=
      mul_right_cancel₀ (abs_ne_zero.mpr hz₀_ne) habs
    rw [abs_of_neg (sub_neg.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hsl)),
      abs_of_neg (sub_neg.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hs'l'))] at hdiff
    have hnatR : ((2 ^ l.val + 2 ^ s'.val : ℕ) : ℝ) = ((2 ^ l'.val + 2 ^ s.val : ℕ) : ℝ) := by
      push_cast; linarith
    obtain ⟨hs_eq, hl_eq⟩ := two_pow_diff_inj hsl hs'l' (Nat.cast_injective hnatR)
    exact hne (Prod.ext (Fin.ext hs_eq) (Fin.ext hl_eq))

/-- For any dimension $d$ and nonzero algebraic real number $z_0$, the shifted geometric
power-of-two phase sequence $k \mapsto 2^{k-1} z_0$ on $\mathrm{Fin}\,d$ satisfies
`NonDegenerateAngles`. -/
theorem nonDegenerateAngles_geomAngleTwoShift (d : ℕ) (z₀ : ℝ)
    (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    NonDegenerateAngles (fun k : Fin d ↦ geomAngleTwoShift z₀ k) := by
  have hfun : (fun k : Fin d ↦ geomAngleTwoShift z₀ k) =
      (fun k : Fin d ↦ geomAngleTwo (z₀ / 2) k) := by
    ext k; exact geomAngleTwoShift_eq_geomAngleTwo z₀ k
  rw [hfun]
  have htwo : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  have hhalf : IsAlgebraic ℚ (z₀ / 2) := by rw [div_eq_mul_inv]; exact hz₀_alg.mul htwo.inv
  exact nonDegenerateAngles_geomAngleTwo d (z₀ / 2) hhalf (div_ne_zero hz₀_ne (by norm_num))

/-- Geometric power-of-three phase sequence $\theta_k = 3^k z_0$. -/
def geomAngleThree (z₀ : ℝ) (k : ℕ) : ℝ :=
  (3 : ℝ) ^ k * z₀

/-- Definitional equality for `geomAngleThree`. -/
lemma geomAngleThree_def (z₀ : ℝ) (k : ℕ) :
    geomAngleThree z₀ k = (3 : ℝ) ^ k * z₀ :=
  rfl

/-- Evaluation lemma for `geomAngleThree`. -/
@[simp, grind =]
lemma geomAngleThree_apply (z₀ : ℝ) (k : ℕ) :
    geomAngleThree z₀ k = (3 : ℝ) ^ k * z₀ :=
  rfl

private lemma ternary_int_sum_injective :
    ∀ {n : ℕ} {v w : Fin n → ℤ},
      (∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) →
      (∀ i, w i ∈ ({-1, 0, 1} : Set ℤ)) →
      ∑ i : Fin n, v i * (3 : ℤ) ^ i.val = ∑ i : Fin n, w i * (3 : ℤ) ^ i.val →
      v = w
  | 0, v, w, _, _, _ => Subsingleton.elim v w
  | n + 1, v, w, hv, hw, heq => by
      have hsplit : ∀ f : Fin (n + 1) → ℤ,
          ∑ i : Fin (n + 1), f i * (3 : ℤ) ^ i.val =
            f 0 + 3 * ∑ j : Fin n, f j.succ * (3 : ℤ) ^ j.val := by
        intro f
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        exact congr_arg (f 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
      rw [hsplit v, hsplit w] at heq
      have hv0 := hv 0
      have hw0 := hw 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv0 hw0
      have h0 : v 0 = w 0 := by omega
      have htail :
          ∑ j : Fin n, v j.succ * (3 : ℤ) ^ j.val =
            ∑ j : Fin n, w j.succ * (3 : ℤ) ^ j.val := by omega
      have hsucc := ternary_int_sum_injective (fun j ↦ hv j.succ) (fun j ↦ hw j.succ) htail
      ext i
      exact Fin.cases h0 (fun j ↦ congr_fun hsucc j) i

private lemma ternary_sum_eq_int_mul (n : ℕ) (z₀ : ℝ) (v : Fin n → ℤ) :
    ∑ i : Fin n, (v i : ℝ) * geomAngleThree z₀ i =
      ((∑ i : Fin n, v i * (3 : ℤ) ^ i.val : ℤ) : ℝ) * z₀ := by
  simp only [geomAngleThree_apply, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Non-vanishing of nontrivial ternary linear combinations of `geomAngleThree z₀` when
$z_0 \ne 0$. -/
theorem ternary_sum_ne_zero {n : ℕ} (z₀ : ℝ) (hz₀ : z₀ ≠ 0) (v : Fin n → ℤ)
    (hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) (hv_ne : ∃ i, v i ≠ 0) :
    ∑ i : Fin n, (v i : ℝ) * geomAngleThree z₀ i ≠ 0 := by
  rw [ternary_sum_eq_int_mul]
  refine mul_ne_zero (Int.cast_ne_zero.mpr fun hsum0 ↦ ?_) hz₀
  have hv0 : v = 0 := ternary_int_sum_injective hv (fun _ ↦ by simp) (by simpa using hsum0)
  obtain ⟨i, hi⟩ := hv_ne
  exact hi (congr_fun hv0 i)

/-- Uniqueness up to sign of ternary linear combinations of `geomAngleThree z₀` with equal
absolute value when $z_0 \ne 0$. -/
theorem ternary_sum_eq_or_neg_of_abs_eq {n : ℕ} (z₀ : ℝ) (hz₀ : z₀ ≠ 0) (v w : Fin n → ℤ)
    (hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) (hw : ∀ i, w i ∈ ({-1, 0, 1} : Set ℤ))
    (habs : |∑ i : Fin n, (v i : ℝ) * geomAngleThree z₀ i| =
      |∑ i : Fin n, (w i : ℝ) * geomAngleThree z₀ i|) :
    v = w ∨ v = -w := by
  rw [ternary_sum_eq_int_mul, ternary_sum_eq_int_mul, abs_mul, abs_mul] at habs
  have hcast : |((∑ i : Fin n, v i * (3 : ℤ) ^ i.val : ℤ) : ℝ)| =
      |((∑ i : Fin n, w i * (3 : ℤ) ^ i.val : ℤ) : ℝ)| :=
    mul_right_cancel₀ (abs_ne_zero.mpr hz₀) habs
  rw [← Int.cast_abs, ← Int.cast_abs] at hcast
  rcases abs_eq_abs.mp (Int.cast_injective hcast) with heq | hneg
  · exact Or.inl (ternary_int_sum_injective hv hw heq)
  · have hneg_w : ∀ i, (-w) i ∈ ({-1, 0, 1} : Set ℤ) := fun i ↦ by
      have hwi := hw i
      simp only [Pi.neg_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hwi ⊢; omega
    exact Or.inr (ternary_int_sum_injective hv hneg_w
      (by simpa [Finset.sum_neg_distrib] using hneg))

/-- Combined non-vanishing and uniqueness up to sign for ternary linear combinations of
`geomAngleThree z₀` when $z_0 \ne 0$. -/
theorem ternary_sum_injective_abs {n : ℕ} (z₀ : ℝ) (hz₀ : z₀ ≠ 0) (v w : Fin n → ℤ)
    (hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) (hw : ∀ i, w i ∈ ({-1, 0, 1} : Set ℤ))
    (hv_ne : ∃ i, v i ≠ 0) :
    (∑ i : Fin n, (v i : ℝ) * geomAngleThree z₀ i ≠ 0) ∧
      (|∑ i : Fin n, (v i : ℝ) * geomAngleThree z₀ i| =
        |∑ i : Fin n, (w i : ℝ) * geomAngleThree z₀ i| → v = w ∨ v = -w) :=
  ⟨ternary_sum_ne_zero z₀ hz₀ v hv hv_ne, ternary_sum_eq_or_neg_of_abs_eq z₀ hz₀ v w hv hw⟩

private def pairTernaryVec {d : ℕ} (s l : Fin d) : Fin d → ℤ :=
  fun i ↦ if i = s then 1 else if i = l then -1 else 0

private lemma pairTernaryVec_mem {d : ℕ} (s l : Fin d) (i : Fin d) :
    pairTernaryVec s l i ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [pairTernaryVec]; split_ifs <;> simp

private lemma pairTernaryVec_sum {d : ℕ} (z₀ : ℝ) {s l : Fin d} (hsl : s ≠ l) :
    ∑ i : Fin d, (pairTernaryVec s l i : ℝ) * geomAngleThree z₀ i =
      geomAngleThree z₀ s - geomAngleThree z₀ l := by
  have hterm : ∀ i : Fin d,
      (pairTernaryVec s l i : ℝ) * geomAngleThree z₀ i =
        (if i = s then geomAngleThree z₀ s else 0) +
          (if i = l then -geomAngleThree z₀ l else 0) := by
    intro i
    simp only [pairTernaryVec]
    split_ifs with h1 h2 h2
    · exact False.elim (hsl (h1.symm.trans h2))
    · rw [h1]; simp
    · rw [h2]; simp
    · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma pairTernaryVec_eq_one_iff {d : ℕ} (s l i : Fin d) :
    pairTernaryVec s l i = 1 ↔ i = s := by
  simp only [pairTernaryVec]; split_ifs with h1 h2 <;> simp [h1]

private lemma pairTernaryVec_eq_neg_one_iff {d : ℕ} {s l : Fin d} (hsl : s ≠ l) (i : Fin d) :
    pairTernaryVec s l i = -1 ↔ i = l := by
  simp only [pairTernaryVec]
  split_ifs with h1 h2
  · subst h1; simp [hsl]
  · simp [h2]
  · simp [h2]

/-- For any dimension $d$ and nonzero algebraic real number $z_0$, the geometric power-of-three
phase sequence $k \mapsto 3^k z_0$ on $\mathrm{Fin}\,d$ satisfies `NonDegenerateAngles`. -/
theorem nonDegenerateAngles_geomAngleThree (d : ℕ) (z₀ : ℝ)
    (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    NonDegenerateAngles (fun k : Fin d ↦ geomAngleThree z₀ k) := by
  rw [nonDegenerateAngles_iff]
  refine ⟨fun k ↦ ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 3).pow k.val).mul hz₀_alg, ?_, ?_⟩
  · intro s l hsl
    rw [← pairTernaryVec_sum z₀ hsl.ne]
    exact ternary_sum_ne_zero z₀ hz₀_ne (pairTernaryVec s l) (pairTernaryVec_mem s l)
      ⟨s, by simp [pairTernaryVec]⟩
  · intro s l s' l' hsl hs'l' hne habs
    rw [← pairTernaryVec_sum z₀ hsl.ne, ← pairTernaryVec_sum z₀ hs'l'.ne] at habs
    rcases ternary_sum_eq_or_neg_of_abs_eq z₀ hz₀_ne (pairTernaryVec s l)
      (pairTernaryVec s' l') (pairTernaryVec_mem s l) (pairTernaryVec_mem s' l') habs with
      heq | hneg
    · exact hne (Prod.ext
        ((pairTernaryVec_eq_one_iff s' l' s).mp
          ((congr_fun heq s).symm.trans ((pairTernaryVec_eq_one_iff s l s).mpr rfl)))
        ((pairTernaryVec_eq_neg_one_iff hs'l'.ne l).mp
          ((congr_fun heq l).symm.trans ((pairTernaryVec_eq_neg_one_iff hsl.ne l).mpr rfl))))
    · have hs_val : pairTernaryVec s' l' s = -1 := by
        have h := congr_fun hneg s
        simp only [Pi.neg_apply, (pairTernaryVec_eq_one_iff s l s).mpr rfl] at h; omega
      have hl_val : pairTernaryVec s' l' l = 1 := by
        have h := congr_fun hneg l
        simp only [Pi.neg_apply, (pairTernaryVec_eq_neg_one_iff hsl.ne l).mpr rfl] at h; omega
      have hsl' : s = l' := (pairTernaryVec_eq_neg_one_iff hs'l'.ne s).mp hs_val
      have hls' : l = s' := (pairTernaryVec_eq_one_iff s' l' l).mp hl_val
      subst hsl' hls'
      exact lt_asymm hsl hs'l'

/-- Prime square-root phase sequence $\theta_i = \sqrt{p_i}$. -/
noncomputable def primeSqrtAngle {ι : Type*} (p : ι → ℕ) (i : ι) : ℝ :=
  Real.sqrt (p i : ℝ)

/-- Definitional equality for `primeSqrtAngle`. -/
lemma primeSqrtAngle_def {ι : Type*} (p : ι → ℕ) (i : ι) :
    primeSqrtAngle p i = Real.sqrt (p i : ℝ) :=
  rfl

/-- Evaluation lemma for `primeSqrtAngle`. -/
@[simp, grind =]
lemma primeSqrtAngle_apply {ι : Type*} (p : ι → ℕ) (i : ι) :
    primeSqrtAngle p i = Real.sqrt (p i : ℝ) :=
  rfl

private lemma isAlgebraic_sqrt_natCast (n : ℕ) : IsAlgebraic ℚ (Real.sqrt (n : ℝ)) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (n : ℚ), fun h0 ↦ ?_,
    by simp [Real.sq_sqrt (Nat.cast_nonneg n)]⟩
  have hc := congr_arg (fun P : Polynomial ℚ ↦ P.coeff 2) h0
  simp at hc

private lemma dvd_of_sq_eq_four_mul {x y : ℕ} (h : x ^ 2 = 4 * y) :
    ∃ z : ℕ, x = 2 * z ∧ z ^ 2 = y := by
  obtain ⟨z, hz⟩ := Nat.prime_two.dvd_of_dvd_pow (⟨2 * y, by linarith⟩ : 2 ∣ x ^ 2)
  refine ⟨z, hz, ?_⟩
  rw [hz] at h; ring_nf at h; omega

private lemma prime_dvd_of_sq_eq_mul {p q r s n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hpq : p ≠ q) (h : n ^ 2 = p * q * r * s) :
    p = r ∨ p = s := by
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow (⟨q * r * s, by linarith⟩ : p ∣ n ^ 2)
  rw [hk] at h
  have hcancel : p * k ^ 2 = q * r * s := Nat.mul_left_cancel hp.pos (by linarith)
  rcases hp.dvd_mul.mp (⟨k ^ 2, hcancel.symm⟩ : p ∣ (q * r) * s) with hqr | hs_dvd
  · rcases hp.dvd_mul.mp hqr with hq_dvd | hr_dvd
    · exact False.elim (hpq ((hq.dvd_iff_eq hp.ne_one).mp hq_dvd).symm)
    · exact Or.inl ((hr.dvd_iff_eq hp.ne_one).mp hr_dvd).symm
  · exact Or.inr ((hs.dvd_iff_eq hp.ne_one).mp hs_dvd).symm

private lemma prime_sqrt_abs_sub_inj {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a ≠ b)
    (habs : |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| = |Real.sqrt (c : ℝ) - Real.sqrt (d : ℝ)|) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hsq1 : (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) ^ 2 =
      (Real.sqrt (c : ℝ) - Real.sqrt (d : ℝ)) ^ 2 := by
    rw [← sq_abs (Real.sqrt a - Real.sqrt b), ← sq_abs (Real.sqrt c - Real.sqrt d), habs]
  have hsq_a : Real.sqrt (a : ℝ) ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsq_b : Real.sqrt (b : ℝ) ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  have hsq_c : Real.sqrt (c : ℝ) ^ 2 = c := Real.sq_sqrt (Nat.cast_nonneg c)
  have hsq_d : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  let k : ℤ := (a : ℤ) + (b : ℤ) - (c : ℤ) - (d : ℤ)
  have hk : (k : ℝ) = 2 * (Real.sqrt a * Real.sqrt b - Real.sqrt c * Real.sqrt d) := by
    have hexp : (a : ℝ) + b - 2 * (Real.sqrt a * Real.sqrt b) =
        (c : ℝ) + d - 2 * (Real.sqrt c * Real.sqrt d) := by
      linear_combination hsq1 - hsq_a - hsq_b + hsq_c + hsq_d
    simp only [k, Int.cast_sub, Int.cast_add, Int.cast_natCast]; linarith
  let m : ℤ := 4 * ((a : ℤ) * (b : ℤ) + (c : ℤ) * (d : ℤ)) - k ^ 2
  have hm : (m : ℝ) = 8 * (Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d) := by
    simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast]
    rw [hk]
    ring_nf
    rw [hsq_a, hsq_b, hsq_c, hsq_d]
    ring
  have hm_sqZ : m ^ 2 = 64 * (a : ℤ) * b * c * d := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hm]
    ring_nf
    rw [hsq_a, hsq_b, hsq_c, hsq_d]
  have hnat_sq : m.natAbs ^ 2 = 64 * a * b * c * d := by
    apply Nat.cast_injective (R := ℤ); push_cast; rw [sq_abs, hm_sqZ]
  obtain ⟨n1, _, hn1⟩ := dvd_of_sq_eq_four_mul (x := m.natAbs) (y := 16 * (a * b * c * d))
    (by linarith)
  obtain ⟨n2, _, hn2⟩ := dvd_of_sq_eq_four_mul (x := n1) (y := 4 * (a * b * c * d)) (by linarith)
  obtain ⟨n3, _, hn3⟩ := dvd_of_sq_eq_four_mul (x := n2) (y := a * b * c * d) (by linarith)
  have hprod : n3 ^ 2 = a * b * c * d := by linarith
  rcases prime_dvd_of_sq_eq_mul ha hb hc hd hab hprod with rfl | rfl <;>
    rcases prime_dvd_of_sq_eq_mul hb ha hc hd hab.symm (by linarith) with h2 | h2
  · exact False.elim (hab h2.symm)
  · exact Or.inl ⟨rfl, h2⟩
  · exact Or.inr ⟨rfl, h2⟩
  · exact False.elim (hab h2.symm)

/-- For any injective family $p : \iota \to \mathbb{N}$ of prime numbers on a finite linearly
ordered index type $\iota$, the prime square-root phase sequence $i \mapsto \sqrt{p_i}$ satisfies
`NonDegenerateAngles`. -/
theorem nonDegenerateAngles_primeSqrt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p) :
    NonDegenerateAngles (primeSqrtAngle p) := by
  rw [nonDegenerateAngles_iff]
  refine ⟨fun i ↦ isAlgebraic_sqrt_natCast (p i), ?_, ?_⟩
  · intro s l hsl hzero
    have hcast : (p s : ℝ) = (p l : ℝ) :=
      (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (sub_eq_zero.mp hzero)
    exact hsl.ne (hp_inj (Nat.cast_injective hcast))
  · intro s l s' l' hsl hs'l' hne habs
    simp only [primeSqrtAngle_apply] at habs
    rcases prime_sqrt_abs_sub_inj (hp s) (hp l) (hp s') (hp l') (hp_inj.ne hsl.ne) habs with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext (hp_inj h1) (hp_inj h2))
    · have hs_eq : s = l' := hp_inj h1
      have hl_eq : l = s' := hp_inj h2
      subst hs_eq hl_eq
      exact lt_asymm hsl hs'l'

end AngleFamilies

section PhaseRecovery

/-- Diagonal phase-shift linear operator $D(\theta)$ on `EuclideanSpace ℂ ι`, acting on the
$k$-th computational-basis coordinate by multiplication with $e^{i\theta_k}$. -/
noncomputable def diagPhaseLinearMap {ι : Type*} (θ : ι → ℝ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) * ψ.ofLp k)
  map_add' ψ φ := by ext k; simp [mul_add]
  map_smul' c ψ := by ext k; simp [mul_left_comm]

/-- Definitional action of `diagPhaseLinearMap θ` on a vector $\psi$. -/
lemma diagPhaseLinearMap_def {ι : Type*} (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    diagPhaseLinearMap θ ψ =
      WithLp.toLp 2 (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) * ψ.ofLp k) :=
  rfl

/-- Coordinate evaluation of `diagPhaseLinearMap θ`. -/
@[simp, grind =]
lemma diagPhaseLinearMap_apply {ι : Type*} (θ : ι → ℝ)
    (ψ : EuclideanSpace ℂ ι) (k : ι) :
    (diagPhaseLinearMap θ ψ).ofLp k = Complex.exp (Complex.I * (θ k : ℂ)) * ψ.ofLp k :=
  rfl

/-- Diagonal phase shifts preserve the Euclidean norm: $\|D(\theta)\psi\| = \|\psi\|$. -/
@[simp]
lemma norm_diagPhaseLinearMap {ι : Type*} [Fintype ι] (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    ‖diagPhaseLinearMap θ ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diagPhaseLinearMap_apply, norm_mul, mul_comm Complex.I (θ k : ℂ),
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The diagonal phase shift with zero angles is the identity operator. -/
@[simp]
lemma diagPhaseLinearMap_zero {ι : Type*} :
    diagPhaseLinearMap (fun _ : ι ↦ (0 : ℝ)) = LinearMap.id := by
  ext ψ k; simp

/-- Composition of two diagonal phase-shift operators adds their phase angles:
$D(\theta_1) \circ D(\theta_2) = D(\theta_1 + \theta_2)$. -/
lemma diagPhaseLinearMap_comp {ι : Type*} (θ₁ θ₂ : ι → ℝ) :
    diagPhaseLinearMap θ₁ ∘ₗ diagPhaseLinearMap θ₂ =
      diagPhaseLinearMap (fun k ↦ θ₁ k + θ₂ k) := by
  ext ψ k; simp [Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

/-- Left-inverse property $D(-\theta) \circ D(\theta) = \mathrm{id}$. -/
@[simp]
lemma diagPhaseLinearMap_neg_comp_self {ι : Type*} (θ : ι → ℝ) :
    diagPhaseLinearMap (fun k ↦ -θ k) ∘ₗ diagPhaseLinearMap θ = LinearMap.id := by
  rw [diagPhaseLinearMap_comp]; simp

/-- Right-inverse property $D(\theta) \circ D(-\theta) = \mathrm{id}$. -/
@[simp]
lemma diagPhaseLinearMap_self_comp_neg {ι : Type*} (θ : ι → ℝ) :
    diagPhaseLinearMap θ ∘ₗ diagPhaseLinearMap (fun k ↦ -θ k) = LinearMap.id := by
  rw [diagPhaseLinearMap_comp]; simp

private lemma eq_zero_of_not_mem {ι : Type*} {V : Finset ι} {ψ : EuclideanSpace ℂ ι}
    (hsupp : ∀ k, ψ.ofLp k ≠ 0 → k ∈ V) {k : ι} (hk : k ∉ V) :
    ψ.ofLp k = 0 :=
  by_contra fun hne ↦ hk (hsupp k hne)

private lemma inner_constant_row_diagPhase {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (j₀ : ι) (c : ℂ)
    (hrow : ∀ k, ⟪EuclideanSpace.basisFun ι ℂ j₀, U (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ = c)
    (V : Finset ι) (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι)
    (hsupp : ∀ k, ψ.ofLp k ≠ 0 → k ∈ V) :
    ⟪EuclideanSpace.basisFun ι ℂ j₀, U (diagPhaseLinearMap (fun k ↦ -θ k) ψ)⟫_ℂ =
      c * ∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ.ofLp k := by
  let φ := diagPhaseLinearMap (fun k ↦ -θ k) ψ
  have hdecomp : φ = ∑ k : ι, φ.ofLp k • EuclideanSpace.basisFun ι ℂ k := by
    simpa [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun ι ℂ).sum_repr φ).symm
  have hU : U φ = ∑ k : ι, φ.ofLp k • U (EuclideanSpace.basisFun ι ℂ k) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ U.map_smul (φ.ofLp k) (EuclideanSpace.basisFun ι ℂ k)
  rw [hU, inner_sum]
  have hterm : ∀ k : ι,
      ⟪EuclideanSpace.basisFun ι ℂ j₀, φ.ofLp k • U (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ =
        c * (Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ.ofLp k) := by
    intro k
    rw [inner_smul_right, hrow k]
    simp only [φ, diagPhaseLinearMap_apply, Complex.ofReal_neg, mul_neg]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  symm
  exact Finset.sum_subset (Finset.subset_univ V) fun k _ hkV ↦ by
    simp [eq_zero_of_not_mem hsupp hkV]

private lemma norm_sq_exp_sum {ι : Type*} [LinearOrder ι] (V : Finset ι) (θ : ι → ℝ)
    (ψ : ι → ℂ) :
    ((‖∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ k‖ ^ 2 : ℝ) : ℂ) =
      ((∑ s ∈ V, ‖ψ s‖ ^ 2 : ℝ) : ℂ) +
        ∑ p ∈ (V ×ˢ V).filter (fun p ↦ p.1 < p.2),
          (ψ p.1 * starRingEnd ℂ (ψ p.2) *
              Complex.exp (-(Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) +
            starRingEnd ℂ (ψ p.1 * starRingEnd ℂ (ψ p.2)) *
              Complex.exp (Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) := by
  let S : ℂ := ∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ k
  have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hconj_term : ∀ l : ι,
      starRingEnd ℂ (Complex.exp (-(Complex.I * (θ l : ℂ))) * ψ l) =
        Complex.exp (Complex.I * (θ l : ℂ)) * starRingEnd ℂ (ψ l) := fun l ↦ by
    rw [map_mul, ← Complex.exp_conj]; simp
  let F : ι × ι → ℂ := fun p ↦
    ψ p.1 * starRingEnd ℂ (ψ p.2) * Complex.exp (-(Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ)))
  have hprod : S * starRingEnd ℂ S = ∑ p ∈ V ×ˢ V, F p := by
    rw [Finset.sum_product]
    simp only [S, map_sum, hconj_term]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp : Complex.exp (-(Complex.I * (θ s : ℂ))) * Complex.exp (Complex.I * (θ l : ℂ)) =
        Complex.exp (-(Complex.I * ((θ s - θ l : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-(Complex.I * (θ s : ℂ))) * ψ s *
          (Complex.exp (Complex.I * (θ l : ℂ)) * starRingEnd ℂ (ψ l))
        = ψ s * starRingEnd ℂ (ψ l) *
            (Complex.exp (-(Complex.I * (θ s : ℂ))) *
              Complex.exp (Complex.I * (θ l : ℂ))) := by ring
      _ = F (s, l) := by rw [hexp]
  let D := (V ×ˢ V).filter (fun p ↦ p.1 = p.2)
  let L := (V ×ˢ V).filter (fun p ↦ p.1 < p.2)
  let U_set := (V ×ˢ V).filter (fun p ↦ p.2 < p.1)
  have hpart : ∑ p ∈ V ×ˢ V, F p = (∑ p ∈ D, F p) + (∑ p ∈ L, F p) + (∑ p ∈ U_set, F p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (V ×ˢ V) (fun p ↦ p.1 = p.2) F).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((V ×ˢ V).filter (fun p ↦ ¬ p.1 = p.2)) (fun p ↦ p.1 < p.2) F).symm
    have hL_eq : ((V ×ˢ V).filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.1 < p.2) = L := by
      ext p; simp only [L, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
    have hU_eq : ((V ×ˢ V).filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ ¬ p.1 < p.2) = U_set := by
      ext p; simp only [U_set, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1.2)⟩,
        fun h ↦ ⟨⟨h.1, h.2.ne'⟩, not_lt.mpr h.2.le⟩⟩
    rw [h1, h2, hL_eq, hU_eq, ← add_assoc]
  have hdiag : ∑ p ∈ D, F p = ((∑ s ∈ V, ‖ψ s‖ ^ 2 : ℝ) : ℂ) := by
    have hbij : ∑ p ∈ D, F p = ∑ s ∈ V, F (s, s) :=
      Finset.sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
          ((Finset.mem_filter.mp hp₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2)))
        (fun s hs ↦ ⟨(s, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs⟩, rfl⟩, rfl⟩)
        (fun p hp ↦ congr_arg F (Prod.ext rfl (Finset.mem_filter.mp hp).2.symm))
    rw [hbij]; push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [F, sub_self, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hupper : ∑ p ∈ U_set, F p =
      ∑ p ∈ L, starRingEnd ℂ (ψ p.1 * starRingEnd ℂ (ψ p.2)) *
        Complex.exp (Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ)) := by
    have hbij : ∑ p ∈ U_set, F p = ∑ p ∈ L, F p.swap :=
      Finset.sum_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ by
          obtain ⟨hpV, hgt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpV
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hgt⟩)
        (fun _ _ _ _ heq ↦ Prod.swap_injective heq)
        (fun p hp ↦ by
          obtain ⟨hpV, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpV
          exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩,
            Prod.swap_swap p⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [F, Prod.fst_swap, Prod.snd_swap, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have hexp : -(Complex.I * ((θ p.2 - θ p.1 : ℝ) : ℂ)) =
        Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, mul_comm (starRingEnd ℂ (ψ p.1)) (ψ p.2)]
  rw [hnormSq, hprod, hpart, hdiag, hupper, add_assoc, ← Finset.sum_add_distrib]

private lemma sum_conj_exp_vanishing {ι : Type*} [LinearOrder ι] (V : Finset ι)
    (θ : ι → ℝ) (hθ : NonDegenerateAnglesOn V θ) (d : ι × ι → ℂ)
    (hd_alg : ∀ s ∈ V, ∀ l ∈ V, s < l → IsAlgebraic ℚ (d (s, l)))
    (hsum : ∑ p ∈ (V ×ˢ V).filter (fun p ↦ p.1 < p.2),
      (d p * Complex.exp (-(Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) +
        starRingEnd ℂ (d p) * Complex.exp (Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) = 0) :
    ∀ s ∈ V, ∀ l ∈ V, s < l → d (s, l) = 0 := by
  let L := (V ×ˢ V).filter (fun p ↦ p.1 < p.2)
  obtain ⟨hθ_alg, hθ_ne, hθ_abs⟩ := (nonDegenerateAnglesOn_iff V θ).mp hθ
  let Δ : L → ℝ := fun p ↦ θ p.1.1 - θ p.1.2
  let c_coeff : L ⊕ L → ℂ := fun x ↦ match x with
    | Sum.inl p => d p.1
    | Sum.inr p => starRingEnd ℂ (d p.1)
  have hmem : ∀ p : L, p.1.1 ∈ V ∧ p.1.2 ∈ V ∧ p.1.1 < p.1.2 := fun p ↦ by
    obtain ⟨hpV, hlt⟩ := Finset.mem_filter.mp p.2
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpV
    exact ⟨hp1, hp2, hlt⟩
  have hu_alg : ∀ x, IsAlgebraic ℚ (signedIExp Δ x) := by
    rintro (p | p)
    · exact (isAlgebraic_I.mul (isAlgebraic_ofReal
        ((hθ_alg p.1.1 (hmem p).1).sub (hθ_alg p.1.2 (hmem p).2.1)))).neg
    · exact isAlgebraic_I.mul (isAlgebraic_ofReal
        ((hθ_alg p.1.1 (hmem p).1).sub (hθ_alg p.1.2 (hmem p).2.1)))
  have hc_alg : ∀ x, IsAlgebraic ℚ (c_coeff x) := by
    rintro (p | p)
    · exact hd_alg p.1.1 (hmem p).1 p.1.2 (hmem p).2.1 (hmem p).2.2
    · exact isAlgebraic_conj (hd_alg p.1.1 (hmem p).1 p.1.2 (hmem p).2.1 (hmem p).2.2)
  have hu_inj : Function.Injective (signedIExp Δ) :=
    signedIExp_injective
      (fun p ↦ hθ_ne p.1.1 (hmem p).1 p.1.2 (hmem p).2.1 (hmem p).2.2)
      (fun p q hpq ↦ hθ_abs p.1.1 (hmem p).1 p.1.2 (hmem p).2.1
        q.1.1 (hmem q).1 q.1.2 (hmem q).2.1 (hmem p).2.2 (hmem q).2.2
        (fun hval ↦ hpq (Subtype.ext hval)))
  have hsum_exp : ∑ x : L ⊕ L, c_coeff x * Complex.exp (signedIExp Δ x) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [signedIExp, Δ, c_coeff, ← Finset.sum_add_distrib]
    exact (Finset.sum_coe_sort L (fun p ↦
      d p * Complex.exp (-(Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) +
        starRingEnd ℂ (d p) * Complex.exp (Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ)))).trans hsum
  have hzero := lindemann_weierstrass_exp hu_alg hu_inj hc_alg hsum_exp
  exact fun s hs l hl hsl ↦
    hzero (Sum.inl ⟨(s, l), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hl⟩, hsl⟩⟩)

private lemma exists_exp_I_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) = u := by
  refine ⟨Complex.arg u, ?_⟩
  have h := Complex.norm_mul_cos_add_sin_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  rw [mul_comm, Complex.exp_mul_I, h]

/-- **Master constant-row unitary phase recovery theorem**: let $U$ be a unitary operator on
$\ell^2(\iota, \mathbb{C})$ whose $j_0$-th row is constantly equal to $c \ne 0$, and let $\theta$
satisfy `NonDegenerateAnglesOn V θ`. If two algebraic pure states $\psi_1, \psi_2$ are supported
on $V$, have identical computational-basis moduli $\|\psi_1(k)\| = \|\psi_2(k)\|$ for all $k$, and
produce identical outcome probabilities at $j_0$ after applying $D(-\theta)$, then $\psi_2 =
e^{i\varphi}\psi_1$ for some real global phase $\varphi \in \mathbb{R}$. -/
theorem phase_recovery_of_constant_row_unitary {ι : Type*} [Fintype ι] [LinearOrder ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (j₀ : ι) (c : ℂ) (hc : c ≠ 0)
    (hrow : ∀ k, ⟪EuclideanSpace.basisFun ι ℂ j₀, U (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ = c)
    (V : Finset ι) (θ : ι → ℝ) (hθ : NonDegenerateAnglesOn V θ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ ι)
    (hψ₁_alg : ∀ k, IsAlgebraic ℚ (ψ₁.ofLp k))
    (hψ₂_alg : ∀ k, IsAlgebraic ℚ (ψ₂.ofLp k))
    (hsupp₁ : ∀ k, ψ₁.ofLp k ≠ 0 → k ∈ V)
    (hnorm : ∀ k, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖)
    (hprob :
      ‖⟪EuclideanSpace.basisFun ι ℂ j₀, U (diagPhaseLinearMap (fun k ↦ -θ k) ψ₁)⟫_ℂ‖ ^ 2 =
        ‖⟪EuclideanSpace.basisFun ι ℂ j₀, U (diagPhaseLinearMap (fun k ↦ -θ k) ψ₂)⟫_ℂ‖ ^ 2) :
    ∃ φ : ℝ, ψ₂ = Complex.exp (Complex.I * (φ : ℂ)) • ψ₁ := by
  have hsupp₂ : ∀ k, ψ₂.ofLp k ≠ 0 → k ∈ V := fun k hk2 ↦
    by_contra fun hkV ↦ hk2 (by
      rw [← norm_eq_zero, ← hnorm k, eq_zero_of_not_mem hsupp₁ hkV, norm_zero])
  rw [inner_constant_row_diagPhase U j₀ c hrow V θ ψ₁ hsupp₁,
    inner_constant_row_diagPhase U j₀ c hrow V θ ψ₂ hsupp₂,
    norm_mul, norm_mul, mul_pow, mul_pow] at hprob
  have hsum_norm :
      ‖∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ₁.ofLp k‖ ^ 2 =
        ‖∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ₂.ofLp k‖ ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)) hprob
  have hsumC :
      ((‖∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ₁.ofLp k‖ ^ 2 : ℝ) : ℂ) =
        ((‖∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ₂.ofLp k‖ ^ 2 : ℝ) : ℂ) :=
    congr_arg Complex.ofReal hsum_norm
  rw [norm_sq_exp_sum V θ ψ₁.ofLp, norm_sq_exp_sum V θ ψ₂.ofLp] at hsumC
  have hdiag_eq : (∑ s ∈ V, ‖ψ₁.ofLp s‖ ^ 2) = ∑ s ∈ V, ‖ψ₂.ofLp s‖ ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by rw [hnorm s]
  rw [hdiag_eq] at hsumC
  let d : ι × ι → ℂ := fun p ↦
    ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) - ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)
  have hL_zero :
      ∑ p ∈ (V ×ˢ V).filter (fun p ↦ p.1 < p.2),
        (d p * Complex.exp (-(Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) +
          starRingEnd ℂ (d p) * Complex.exp (Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ))) = 0 := by
    have hsub := sub_eq_zero.mpr (add_left_cancel hsumC)
    rw [← Finset.sum_sub_distrib] at hsub
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) hsub
    simp only [d, map_sub]; ring
  have hd_zero := sum_conj_exp_vanishing V θ hθ d
    (fun s _ l _ _ ↦ ((hψ₁_alg s).mul (isAlgebraic_conj (hψ₁_alg l))).sub
      ((hψ₂_alg s).mul (isAlgebraic_conj (hψ₂_alg l)))) hL_zero
  have hall_eq : ∀ s l : ι,
      ψ₁.ofLp s * starRingEnd ℂ (ψ₁.ofLp l) = ψ₂.ofLp s * starRingEnd ℂ (ψ₂.ofLp l) := by
    intro s l
    by_cases hsV : s ∈ V
    · by_cases hlV : l ∈ V
      · rcases lt_trichotomy s l with hsl | rfl | hls
        · exact sub_eq_zero.mp (hd_zero s hsV l hlV hsl)
        · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm s]
        · have hrev := congr_arg (starRingEnd ℂ) (sub_eq_zero.mp (hd_zero l hlV s hsV hls))
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hrev
          simpa [mul_comm] using hrev
      · simp [eq_zero_of_not_mem hsupp₁ hlV, eq_zero_of_not_mem hsupp₂ hlV]
    · simp [eq_zero_of_not_mem hsupp₁ hsV, eq_zero_of_not_mem hsupp₂ hsV]
  by_cases hzero_state : ∀ k, ψ₁.ofLp k = 0
  · refine ⟨0, ?_⟩
    ext k
    have hk2 : ψ₂.ofLp k = 0 := by rw [← norm_eq_zero, ← hnorm k, hzero_state k, norm_zero]
    simp [hzero_state k, hk2]
  · push Not at hzero_state
    obtain ⟨g, hg1⟩ := hzero_state
    have hg2 : ψ₂.ofLp g ≠ 0 := by rwa [← norm_ne_zero_iff, ← hnorm g, norm_ne_zero_iff]
    let u_phase : ℂ := ψ₂.ofLp g / ψ₁.ofLp g
    have hu_norm : ‖u_phase‖ = 1 := by
      rw [norm_div, hnorm g, div_self (norm_ne_zero_iff.mpr hg2)]
    obtain ⟨φ, hφ⟩ := exists_exp_I_mul_of_norm_eq_one hu_norm
    refine ⟨φ, ?_⟩
    rw [hφ]
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hconj_g :
        ψ₂.ofLp g * starRingEnd ℂ (ψ₂.ofLp g) = ψ₁.ofLp g * starRingEnd ℂ (ψ₁.ofLp g) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm g]
    have hstar_g2 : starRingEnd ℂ (ψ₂.ofLp g) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hg2
    have hu_alt : u_phase = starRingEnd ℂ (ψ₁.ofLp g) / starRingEnd ℂ (ψ₂.ofLp g) := by
      rw [div_eq_div_iff hg1 hstar_g2]; exact hconj_g.trans (mul_comm _ _)
    calc ψ₂.ofLp k = (ψ₂.ofLp k * starRingEnd ℂ (ψ₂.ofLp g)) / starRingEnd ℂ (ψ₂.ofLp g) := by
          rw [mul_div_cancel_right₀ _ hstar_g2]
      _ = (ψ₁.ofLp k * starRingEnd ℂ (ψ₁.ofLp g)) / starRingEnd ℂ (ψ₂.ofLp g) := by
          rw [hall_eq k g]
      _ = u_phase * ψ₁.ofLp k := by rw [hu_alt]; ring

/-- Full-domain specialization of `phase_recovery_of_constant_row_unitary` when `θ` satisfies
`NonDegenerateAngles θ` on `Finset.univ`. -/
theorem phase_recovery_of_constant_row_unitary_univ {ι : Type*} [Fintype ι] [LinearOrder ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (j₀ : ι) (c : ℂ) (hc : c ≠ 0)
    (hrow : ∀ k, ⟪EuclideanSpace.basisFun ι ℂ j₀, U (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ = c)
    (θ : ι → ℝ) (hθ : NonDegenerateAngles θ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ ι)
    (hψ₁_alg : ∀ k, IsAlgebraic ℚ (ψ₁.ofLp k))
    (hψ₂_alg : ∀ k, IsAlgebraic ℚ (ψ₂.ofLp k))
    (hnorm : ∀ k, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖)
    (hprob :
      ‖⟪EuclideanSpace.basisFun ι ℂ j₀, U (diagPhaseLinearMap (fun k ↦ -θ k) ψ₁)⟫_ℂ‖ ^ 2 =
        ‖⟪EuclideanSpace.basisFun ι ℂ j₀, U (diagPhaseLinearMap (fun k ↦ -θ k) ψ₂)⟫_ℂ‖ ^ 2) :
    ∃ φ : ℝ, ψ₂ = Complex.exp (Complex.I * (φ : ℂ)) • ψ₁ :=
  phase_recovery_of_constant_row_unitary U j₀ c hc hrow Finset.univ θ
    ((nonDegenerateAngles_iff_on_univ θ).mp hθ) ψ₁ ψ₂ hψ₁_alg hψ₂_alg
    (fun k _ ↦ Finset.mem_univ k) hnorm hprob

end PhaseRecovery

end Papers.arxiv_2501_17061
