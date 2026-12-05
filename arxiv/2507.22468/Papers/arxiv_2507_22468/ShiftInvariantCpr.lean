module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.GraphCirculant
public import Papers.arxiv_2507_22468.ShiftInvariantBasic

import Mathlib.Analysis.Complex.Norm

/-!
# Conjugate Phase Retrieval and Sign Retrieval in Shift-Invariant Spaces `V^p(φ)`

This module formalizes Theorems 4.2 and 4.3 and Proposition 4.4 of Section 4
of Cheng, Wu, and Xian (`arXiv:2507.22468v1`) on conjugate phase retrieval in shift-invariant spaces
`V^p(φ)`, directly reducing sample recovery to `conjugatePhaseEquiv_of_twoReferenceGraph` and
`conjugatePhaseEquiv_of_circulant12Int`.

## Main declarations

* `Papers.arxiv_2507_22468.cpr_twoRef_of_isSamplingSet_ae`,
  `Papers.arxiv_2507_22468.cpr_twoRef_of_isSamplingSet`,
  `Papers.arxiv_2507_22468.cpr_twoRef_of_isSamplingSet_of_compactSupport`,
  `Papers.arxiv_2507_22468.cpr_twoRef_of_isUniquenessSet`,
  `Papers.arxiv_2507_22468.exists_nonCollinear_sample_of_not_realUpToPhase`, and
  `Papers.arxiv_2507_22468.exists_nonCollinear_sample_of_isSamplingSet`: two-reference-point
  conjugate phase retrieval and non-collinear sample pair existence.
* `Papers.arxiv_2507_22468.cpr_adj_of_isSamplingSet_ae`,
  `Papers.arxiv_2507_22468.cpr_adj_of_isSamplingSet`,
  `Papers.arxiv_2507_22468.cpr_adj_of_isSamplingSet_of_compactSupport`, and
  `Papers.arxiv_2507_22468.cpr_adj_of_isUniquenessSet`: adjacent-order conjugate phase retrieval.
* `Papers.arxiv_2507_22468.real_pr_adj_of_isSamplingSet_ae`,
  `Papers.arxiv_2507_22468.real_pr_adj_of_isSamplingSet`,
  `Papers.arxiv_2507_22468.real_pr_adj_of_isSamplingSet_of_compactSupport`, and
  `Papers.arxiv_2507_22468.real_pr_adj_of_isUniquenessSet`: real-valued sign retrieval from
  first-order adjacent relative magnitudes.

## Source correspondence

* Section 4: Theorem 4.2, Theorem 4.3, and Proposition 4.4 in `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2507_22468

/-! ### Two-Reference Conjugate Phase Retrieval (Theorem 4.2 `\label{complete.cpr.thm1}`) -/

private lemma twoRef_samples_conjugatePhaseEquiv {u v : ℤ → ℂ} {k l : ℤ}
    (hnc : NonCollinear (u k) (u l))
    (hnorm : ∀ n : ℤ, ‖u n‖ = ‖v n‖)
    (hk : ∀ n : ℤ, ‖u n - u k‖ = ‖v n - v k‖)
    (hl : ∀ n : ℤ, ‖u n - u l‖ = ‖v n - v l‖) :
    ConjugatePhaseEquiv u v := by
  refine conjugatePhaseEquiv_of_twoReferenceGraph hnc.ne_of_apply hnc hnorm ?_
  intro n m hnm
  rw [twoReferenceGraph_adj_iff] at hnm
  rcases hnm.2 with rfl | rfl | rfl | rfl
  · rw [norm_sub_rev (u n), norm_sub_rev (v n)]
    exact hk m
  · rw [norm_sub_rev (u n), norm_sub_rev (v n)]
    exact hl m
  · exact hk n
  · exact hl n

private lemma adj_samples_conjugatePhaseEquiv {u v : ℤ → ℂ}
    (hnc : ∀ n : ℤ, NonCollinear (u (n + 1)) (u n))
    (hnorm : ∀ n : ℤ, ‖u n‖ = ‖v n‖)
    (hd1 : ∀ n : ℤ, ‖u (n + 1) - u n‖ = ‖v (n + 1) - v n‖)
    (hd2 : ∀ n : ℤ, ‖u (n + 2) - u n‖ = ‖v (n + 2) - v n‖) :
    ConjugatePhaseEquiv u v := by
  refine conjugatePhaseEquiv_of_circulant12Int (fun n ↦ (hnc n).symm) hnorm ?_
  intro n m hnm
  rw [circulant12Int_adj_iff] at hnm
  rcases hnm.2 with h | h | h | h
  · have hm : m = n + 1 := by omega
    subst hm
    rw [norm_sub_rev (u n), norm_sub_rev (v n)]
    exact hd1 n
  · have hn : n = m + 1 := by omega
    subst hn
    exact hd1 m
  · have hm : m = n + 2 := by omega
    subst hm
    rw [norm_sub_rev (u n), norm_sub_rev (v n)]
    exact hd2 n
  · have hn : n = m + 2 := by omega
    subst hn
    exact hd2 m

/-- Conjugate phase retrieval (a.e. version) from two non-collinear reference samples on a
sampling set for `V^p(φ)`. -/
theorem cpr_twoRef_of_isSamplingSet_ae {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsSamplingSet φ p x) (hp : p ≠ 0) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    {k l : ℤ} (hnc : NonCollinear (f (x k)) (f (x l)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hk : ∀ n : ℤ, ‖f (x n) - f (x k)‖ = ‖g (x n) - g (x k)‖)
    (hl : ∀ n : ℤ, ‖f (x n) - f (x l)‖ = ‖g (x n) - g (x l)‖) :
    ∃ α : ℝ,
      (f =ᵐ[volume] fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * g t) ∨
      (f =ᵐ[volume] fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g t)) := by
  have hcpe := twoRef_samples_conjugatePhaseEquiv (u := fun n ↦ f (x n)) (v := fun n ↦ g (x n))
    hnc hnorm hk hl
  rw [conjugatePhaseEquiv_iff] at hcpe
  obtain ⟨α, h | h⟩ := hcpe
  · refine ⟨α, Or.inl ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * g t) :=
      hf.sub (hg.smul _)
    have hae := hx.ae_eq_zero_of_samples_eq_zero hp hdiff fun n ↦ by
      simp [h n]
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht
  · refine ⟨α, Or.inr ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g t)) :=
      hf.sub (hg.conj.smul _)
    have hae := hx.ae_eq_zero_of_samples_eq_zero hp hdiff fun n ↦ by
      simp [h n]
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht

/-- Conjugate phase retrieval (pointwise version for continuous signals) from two non-collinear
reference samples on a sampling set for `V^p(φ)`. -/
theorem cpr_twoRef_of_isSamplingSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsSamplingSet φ p x) (hp : p ≠ 0) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    (hfc : Continuous f) (hgc : Continuous g)
    {k l : ℤ} (hnc : NonCollinear (f (x k)) (f (x l)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hk : ∀ n : ℤ, ‖f (x n) - f (x k)‖ = ‖g (x n) - g (x k)‖)
    (hl : ∀ n : ℤ, ‖f (x n) - f (x l)‖ = ‖g (x n) - g (x l)‖) :
    ConjugatePhaseEquiv f g := by
  rw [conjugatePhaseEquiv_iff]
  obtain ⟨α, h | h⟩ := cpr_twoRef_of_isSamplingSet_ae hx hp hf hg hnc hnorm hk hl
  · refine ⟨α, Or.inl ?_⟩
    have hcont : Continuous (fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * g t) :=
      continuous_const.mul hgc
    exact fun t ↦ congrFun ((hfc.ae_eq_iff_eq volume hcont).mp h) t
  · refine ⟨α, Or.inr ?_⟩
    have hcont : Continuous (fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g t)) :=
      continuous_const.mul (Complex.continuous_conj.comp hgc)
    exact fun t ↦ congrFun ((hfc.ae_eq_iff_eq volume hcont).mp h) t

/-- Conjugate phase retrieval (everywhere version without extra continuity hypotheses on `f, g`)
from two non-collinear reference samples on a sampling set when `φ` is continuous and
compactly supported. -/
theorem cpr_twoRef_of_isSamplingSet_of_compactSupport {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ) (hx : IsSamplingSet φ p x) (hp : p ≠ 0)
    {f g : ℝ → ℂ} (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    {k l : ℤ} (hnc : NonCollinear (f (x k)) (f (x l)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hk : ∀ n : ℤ, ‖f (x n) - f (x k)‖ = ‖g (x n) - g (x k)‖)
    (hl : ∀ n : ℤ, ‖f (x n) - f (x l)‖ = ‖g (x n) - g (x l)‖) :
    ConjugatePhaseEquiv f g :=
  cpr_twoRef_of_isSamplingSet hx hp hf hg
    (continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk hf)
    (continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk hg)
    hnc hnorm hk hl

/-- Conjugate phase retrieval from two non-collinear reference samples on a uniqueness set for
`V^p(φ)`. -/
theorem cpr_twoRef_of_isUniquenessSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsUniquenessSet φ p x) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    {k l : ℤ} (hnc : NonCollinear (f (x k)) (f (x l)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hk : ∀ n : ℤ, ‖f (x n) - f (x k)‖ = ‖g (x n) - g (x k)‖)
    (hl : ∀ n : ℤ, ‖f (x n) - f (x l)‖ = ‖g (x n) - g (x l)‖) :
    ConjugatePhaseEquiv f g := by
  have hcpe := twoRef_samples_conjugatePhaseEquiv (u := fun n ↦ f (x n)) (v := fun n ↦ g (x n))
    hnc hnorm hk hl
  rw [conjugatePhaseEquiv_iff] at hcpe ⊢
  obtain ⟨α, h | h⟩ := hcpe
  · refine ⟨α, Or.inl fun t ↦ ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun s ↦ Complex.exp (Complex.I * (α : ℂ)) * g s) :=
      hf.sub (hg.smul _)
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff (fun n ↦ by simp [h n]) t
    exact sub_eq_zero.mp h0
  · refine ⟨α, Or.inr fun t ↦ ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun s ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g s)) :=
      hf.sub (hg.conj.smul _)
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff (fun n ↦ by simp [h n]) t
    exact sub_eq_zero.mp h0

/-- If `x` is a uniqueness set for `V^p(φ)` and `f ∈ V^p(φ)` is not real-valued up to a unimodular
constant, then there exist distinct indices `k ≠ l` whose samples `f (x k)` and `f (x l)` are
non-collinear. -/
theorem exists_nonCollinear_sample_of_not_realUpToPhase {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsUniquenessSet φ p x) {f : ℝ → ℂ} (hf : MemShiftInvariantSpace φ p f)
    (hnot : ¬ IsRealUpToPhase f) :
    ∃ k l : ℤ, k ≠ l ∧ NonCollinear (f (x k)) (f (x l)) := by
  have hnot_samples : ¬ IsRealUpToPhase (fun n : ℤ ↦ f (x n)) := by
    intro hreal
    rw [isRealUpToPhase_iff] at hreal
    obtain ⟨α, r, hr⟩ := hreal
    let hfun : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (-α : ℝ)) * f t
    have hmem : MemShiftInvariantSpace φ p hfun := hf.smul _
    have hdiff_mem : MemShiftInvariantSpace φ p (hfun - fun t ↦ star (hfun t)) :=
      hmem.sub hmem.conj
    have hvanish : ∀ n : ℤ, (hfun - fun t ↦ star (hfun t)) (x n) = 0 := by
      intro n
      have hfn : hfun (x n) = (r n : ℂ) := by
        simp only [hfun, hr n, ← mul_assoc, ← Complex.exp_add]
        have hexp0 : Complex.I * ((-α : ℝ) : ℂ) + Complex.I * (α : ℂ) = 0 := by push_cast; ring
        rw [hexp0, Complex.exp_zero, one_mul]
      simp [Pi.sub_apply, hfn]
    apply hnot
    rw [isRealUpToPhase_iff]
    refine ⟨α, fun t ↦ (hfun t).re, fun t ↦ ?_⟩
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff_mem hvanish t
    have hconj : hfun t = star (hfun t) := sub_eq_zero.mp h0
    have him : (hfun t).im = 0 := by
      have him' := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him'
      linarith
    have hcast : ((hfun t).re : ℂ) = hfun t := Complex.ext rfl (by simp [him])
    rw [hcast]
    simp only [hfun, ← mul_assoc, ← Complex.exp_add]
    have hexp0 : Complex.I * (α : ℂ) + Complex.I * ((-α : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hexp0, Complex.exp_zero, one_mul]
  obtain ⟨k, l, hkl⟩ := (exists_nonCollinear_of_not_realUpToPhase (fun n : ℤ ↦ f (x n))).mp
    hnot_samples
  exact ⟨k, l, NonCollinear.ne_of_apply (f := fun n : ℤ ↦ f (x n)) hkl, hkl⟩

/-- Sampling-set version of `exists_nonCollinear_sample_of_not_realUpToPhase` for continuous
compactly supported generators `φ`. -/
theorem exists_nonCollinear_sample_of_isSamplingSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ) (hx : IsSamplingSet φ p x) (hp : p ≠ 0)
    {f : ℝ → ℂ} (hf : MemShiftInvariantSpace φ p f)
    (hnot : ¬ IsRealUpToPhase f) :
    ∃ k l : ℤ, k ≠ l ∧ NonCollinear (f (x k)) (f (x l)) :=
  exists_nonCollinear_sample_of_not_realUpToPhase
    (hx.isUniquenessSet_of_forall_continuous hp fun _ h ↦
      continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk h)
    hf hnot

/-! ### Adjacent-Order Circulant Retrieval -/

/-- Conjugate phase retrieval (a.e. version) from first- and second-order adjacent relative
magnitudes on a sampling set for `V^p(φ)`. -/
theorem cpr_adj_of_isSamplingSet_ae {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsSamplingSet φ p x) (hp : p ≠ 0) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    (hnc : ∀ n : ℤ, NonCollinear (f (x (n + 1))) (f (x n)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hd1 : ∀ n : ℤ, ‖f (x (n + 1)) - f (x n)‖ = ‖g (x (n + 1)) - g (x n)‖)
    (hd2 : ∀ n : ℤ, ‖f (x (n + 2)) - f (x n)‖ = ‖g (x (n + 2)) - g (x n)‖) :
    ∃ α : ℝ,
      (f =ᵐ[volume] fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * g t) ∨
      (f =ᵐ[volume] fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g t)) := by
  have hcpe := adj_samples_conjugatePhaseEquiv (u := fun n ↦ f (x n)) (v := fun n ↦ g (x n))
    hnc hnorm hd1 hd2
  rw [conjugatePhaseEquiv_iff] at hcpe
  obtain ⟨α, h | h⟩ := hcpe
  · refine ⟨α, Or.inl ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * g t) :=
      hf.sub (hg.smul _)
    have hae := hx.ae_eq_zero_of_samples_eq_zero hp hdiff fun n ↦ by
      simp [h n]
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht
  · refine ⟨α, Or.inr ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g t)) :=
      hf.sub (hg.conj.smul _)
    have hae := hx.ae_eq_zero_of_samples_eq_zero hp hdiff fun n ↦ by
      simp [h n]
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht

/-- Conjugate phase retrieval (pointwise version for continuous signals) from first- and
second-order adjacent relative magnitudes on a sampling set for `V^p(φ)`. -/
theorem cpr_adj_of_isSamplingSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsSamplingSet φ p x) (hp : p ≠ 0) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    (hfc : Continuous f) (hgc : Continuous g)
    (hnc : ∀ n : ℤ, NonCollinear (f (x (n + 1))) (f (x n)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hd1 : ∀ n : ℤ, ‖f (x (n + 1)) - f (x n)‖ = ‖g (x (n + 1)) - g (x n)‖)
    (hd2 : ∀ n : ℤ, ‖f (x (n + 2)) - f (x n)‖ = ‖g (x (n + 2)) - g (x n)‖) :
    ConjugatePhaseEquiv f g := by
  rw [conjugatePhaseEquiv_iff]
  obtain ⟨α, h | h⟩ := cpr_adj_of_isSamplingSet_ae hx hp hf hg hnc hnorm hd1 hd2
  · refine ⟨α, Or.inl ?_⟩
    have hcont : Continuous (fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * g t) :=
      continuous_const.mul hgc
    exact fun t ↦ congrFun ((hfc.ae_eq_iff_eq volume hcont).mp h) t
  · refine ⟨α, Or.inr ?_⟩
    have hcont : Continuous (fun t ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g t)) :=
      continuous_const.mul (Complex.continuous_conj.comp hgc)
    exact fun t ↦ congrFun ((hfc.ae_eq_iff_eq volume hcont).mp h) t

/-- Conjugate phase retrieval (everywhere version without extra continuity hypotheses on `f, g`)
from first- and second-order adjacent relative magnitudes on a sampling set when `φ` is continuous
and compactly supported. -/
theorem cpr_adj_of_isSamplingSet_of_compactSupport {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ) (hx : IsSamplingSet φ p x) (hp : p ≠ 0)
    {f g : ℝ → ℂ} (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    (hnc : ∀ n : ℤ, NonCollinear (f (x (n + 1))) (f (x n)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hd1 : ∀ n : ℤ, ‖f (x (n + 1)) - f (x n)‖ = ‖g (x (n + 1)) - g (x n)‖)
    (hd2 : ∀ n : ℤ, ‖f (x (n + 2)) - f (x n)‖ = ‖g (x (n + 2)) - g (x n)‖) :
    ConjugatePhaseEquiv f g :=
  cpr_adj_of_isSamplingSet hx hp hf hg
    (continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk hf)
    (continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk hg)
    hnc hnorm hd1 hd2

/-- Conjugate phase retrieval from first- and second-order adjacent relative magnitudes on a
uniqueness set for `V^p(φ)`. -/
theorem cpr_adj_of_isUniquenessSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsUniquenessSet φ p x) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hg : MemShiftInvariantSpace φ p g)
    (hnc : ∀ n : ℤ, NonCollinear (f (x (n + 1))) (f (x n)))
    (hnorm : ∀ n : ℤ, ‖f (x n)‖ = ‖g (x n)‖)
    (hd1 : ∀ n : ℤ, ‖f (x (n + 1)) - f (x n)‖ = ‖g (x (n + 1)) - g (x n)‖)
    (hd2 : ∀ n : ℤ, ‖f (x (n + 2)) - f (x n)‖ = ‖g (x (n + 2)) - g (x n)‖) :
    ConjugatePhaseEquiv f g := by
  have hcpe := adj_samples_conjugatePhaseEquiv (u := fun n ↦ f (x n)) (v := fun n ↦ g (x n))
    hnc hnorm hd1 hd2
  rw [conjugatePhaseEquiv_iff] at hcpe ⊢
  obtain ⟨α, h | h⟩ := hcpe
  · refine ⟨α, Or.inl fun t ↦ ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun s ↦ Complex.exp (Complex.I * (α : ℂ)) * g s) :=
      hf.sub (hg.smul _)
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff (fun n ↦ by simp [h n]) t
    exact sub_eq_zero.mp h0
  · refine ⟨α, Or.inr fun t ↦ ?_⟩
    have hdiff : MemShiftInvariantSpace φ p
        (f - fun s ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g s)) :=
      hf.sub (hg.conj.smul _)
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff (fun n ↦ by simp [h n]) t
    exact sub_eq_zero.mp h0

/-! ### Real-Valued Sign Retrieval -/

private lemma real_sequence_sign_of_adj {u v : ℤ → ℝ}
    (hne : ∀ n : ℤ, u n ≠ 0)
    (habs : ∀ n : ℤ, |u n| = |v n|)
    (hd1 : ∀ n : ℤ, |u (n + 1) - u n| = |v (n + 1) - v n|) :
    (∀ n : ℤ, u n = v n) ∨ (∀ n : ℤ, u n = -v n) := by
  have hprod : ∀ n : ℤ, u (n + 1) * u n = v (n + 1) * v n := by
    intro n
    have h1 : u (n + 1) ^ 2 = v (n + 1) ^ 2 := by
      rw [← sq_abs (u (n + 1)), ← sq_abs (v (n + 1)), habs (n + 1)]
    have h2 : u n ^ 2 = v n ^ 2 := by
      rw [← sq_abs (u n), ← sq_abs (v n), habs n]
    have h12 : (u (n + 1) - u n) ^ 2 = (v (n + 1) - v n) ^ 2 := by
      rw [← sq_abs (u (n + 1) - u n), ← sq_abs (v (n + 1) - v n), hd1 n]
    linarith
  have hprop : ∀ (w : ℤ → ℝ), (∀ n, u (n + 1) * u n = w (n + 1) * w n) →
      u 0 = w 0 → ∀ n : ℤ, u n = w n := by
    intro w hp h0
    have hfwd : ∀ k : ℕ, u (k : ℤ) = w (k : ℤ) := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have hk := hp (k : ℤ)
        rw [ih] at hk
        have hwk : w (k : ℤ) ≠ 0 := ih ▸ hne (k : ℤ)
        have : u ((k : ℤ) + 1) = w ((k : ℤ) + 1) := mul_right_cancel₀ hwk hk
        simpa [Nat.cast_succ] using this
    have hbwd : ∀ k : ℕ, u (-(k : ℤ)) = w (-(k : ℤ)) := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have hk := hp (-(k : ℤ) - 1)
        have hstep : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
        rw [hstep, ih] at hk
        have hwk : w (-(k : ℤ)) ≠ 0 := ih ▸ hne (-(k : ℤ))
        have : u (-(k : ℤ) - 1) = w (-(k : ℤ) - 1) := mul_left_cancel₀ hwk hk
        have hcast : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
        rw [hcast]; exact this
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hfwd k
    · exact hbwd k
  rcases abs_eq_abs.mp (habs 0) with h0 | h0
  · exact Or.inl (hprop v hprod h0)
  · exact Or.inr (hprop (fun n ↦ -v n) (fun n ↦ by simpa using hprod n) h0)

/-- Real phase retrieval (a.e. version) up to a global sign from first-order adjacent relative
magnitudes on a sampling set for `V^p(φ)`. -/
theorem real_pr_adj_of_isSamplingSet_ae {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsSamplingSet φ p x) (hp : p ≠ 0) {f g : ℝ → ℝ}
    (hf : MemShiftInvariantSpace φ p (fun t ↦ (f t : ℂ)))
    (hg : MemShiftInvariantSpace φ p (fun t ↦ (g t : ℂ)))
    (hne : ∀ n : ℤ, f (x n) ≠ 0)
    (habs : ∀ n : ℤ, |f (x n)| = |g (x n)|)
    (hd1 : ∀ n : ℤ, |f (x (n + 1)) - f (x n)| = |g (x (n + 1)) - g (x n)|) :
    f =ᵐ[volume] g ∨ f =ᵐ[volume] -g := by
  rcases real_sequence_sign_of_adj hne habs hd1 with h | h
  · left
    have hdiff := hf.sub hg
    have hae := hx.ae_eq_zero_of_samples_eq_zero hp hdiff fun n ↦ by
      simp [h n]
    filter_upwards [hae] with t ht
    exact Complex.ofReal_injective (sub_eq_zero.mp ht)
  · right
    have hsum := hf.add hg
    have hae := hx.ae_eq_zero_of_samples_eq_zero hp hsum fun n ↦ by
      simp [h n]
    filter_upwards [hae] with t ht
    have h0 : (f t : ℂ) + (g t : ℂ) = 0 := ht
    have hr : f t + g t = 0 := Complex.ofReal_injective (by simpa using h0)
    simp only [Pi.neg_apply]
    linarith

/-- Real phase retrieval (pointwise version for continuous signals) up to a global sign from
first-order adjacent relative magnitudes on a sampling set for `V^p(φ)`. -/
theorem real_pr_adj_of_isSamplingSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsSamplingSet φ p x) (hp : p ≠ 0) {f g : ℝ → ℝ}
    (hf : MemShiftInvariantSpace φ p (fun t ↦ (f t : ℂ)))
    (hg : MemShiftInvariantSpace φ p (fun t ↦ (g t : ℂ)))
    (hfc : Continuous f) (hgc : Continuous g)
    (hne : ∀ n : ℤ, f (x n) ≠ 0)
    (habs : ∀ n : ℤ, |f (x n)| = |g (x n)|)
    (hd1 : ∀ n : ℤ, |f (x (n + 1)) - f (x n)| = |g (x (n + 1)) - g (x n)|) :
    f = g ∨ f = -g := by
  rcases real_pr_adj_of_isSamplingSet_ae hx hp hf hg hne habs hd1 with h | h
  · exact Or.inl ((hfc.ae_eq_iff_eq volume hgc).mp h)
  · exact Or.inr ((hfc.ae_eq_iff_eq volume hgc.neg).mp h)

/-- Real phase retrieval (everywhere version without extra continuity hypotheses on `f, g`) up to
a global sign from first-order adjacent relative magnitudes on a sampling set when `φ` is continuous
and compactly supported. -/
theorem real_pr_adj_of_isSamplingSet_of_compactSupport {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ) (hx : IsSamplingSet φ p x) (hp : p ≠ 0)
    {f g : ℝ → ℝ}
    (hf : MemShiftInvariantSpace φ p (fun t ↦ (f t : ℂ)))
    (hg : MemShiftInvariantSpace φ p (fun t ↦ (g t : ℂ)))
    (hne : ∀ n : ℤ, f (x n) ≠ 0)
    (habs : ∀ n : ℤ, |f (x n)| = |g (x n)|)
    (hd1 : ∀ n : ℤ, |f (x (n + 1)) - f (x n)| = |g (x (n + 1)) - g (x n)|) :
    f = g ∨ f = -g := by
  have hfc : Continuous f := by
    have hc := continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk hf
    simpa [Function.comp_def] using Complex.continuous_re.comp hc
  have hgc : Continuous g := by
    have hc := continuous_of_memShiftInvariantSpace_of_compactSupport hφc hφk hg
    simpa [Function.comp_def] using Complex.continuous_re.comp hc
  exact real_pr_adj_of_isSamplingSet hx hp hf hg hfc hgc hne habs hd1

/-- Real phase retrieval up to a global sign from first-order adjacent relative magnitudes on a
uniqueness set for `V^p(φ)`. -/
theorem real_pr_adj_of_isUniquenessSet {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsUniquenessSet φ p x) {f g : ℝ → ℝ}
    (hf : MemShiftInvariantSpace φ p (fun t ↦ (f t : ℂ)))
    (hg : MemShiftInvariantSpace φ p (fun t ↦ (g t : ℂ)))
    (hne : ∀ n : ℤ, f (x n) ≠ 0)
    (habs : ∀ n : ℤ, |f (x n)| = |g (x n)|)
    (hd1 : ∀ n : ℤ, |f (x (n + 1)) - f (x n)| = |g (x (n + 1)) - g (x n)|) :
    f = g ∨ f = -g := by
  rcases real_sequence_sign_of_adj hne habs hd1 with h | h
  · left
    ext t
    have h0 := (isUniquenessSet_iff.mp hx) _ (hf.sub hg) (fun n ↦ by simp [h n]) t
    exact Complex.ofReal_injective (sub_eq_zero.mp h0)
  · right
    ext t
    have h0 := (isUniquenessSet_iff.mp hx) _ (hf.add hg) (fun n ↦ by simp [h n]) t
    have hr : f t + g t = 0 := Complex.ofReal_injective (by simpa using h0)
    simp only [Pi.neg_apply]
    linarith

end Papers.arxiv_2507_22468

end
