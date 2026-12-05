module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Zero-Dimensional Non-Noetherian Local Ring Counterexample

This module formalizes the Atiyah--Macdonald local Krull zero-dimensional non-Noetherian ring
example in Section 2 of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top
Lattices"*, `arXiv:2510.22355v1`, under standard Lean axioms:

- `ZeroDimNonNoethRing F`: the infinite-variable polynomial quotient
  $R = \mathbb{F}[x_1, x_2, \dots] / (x_1, x_2^2, \dots, x_n^n, \dots)$ over a field $\mathbb{F}$
  (indexed from $n = 0$ via `MvPolynomial.X n ^ (n + 1)`).
- Unique maximal and prime ideal `zeroDimMaxIdeal F`, establishing `IsLocalRing`,
  `Ring.KrullDimLE 0`, `ringKrullDim (ZeroDimNonNoethRing F) = 0`, and
  `DiscreteTopology (PrimeSpectrum (ZeroDimNonNoethRing F))`.
- Non-finite generation `¬ (zeroDimMaxIdeal F).FG`, whence `¬ IsNoetherianRing` and
  `¬ IsArtinianRing`, showing that the Noetherian hypothesis cannot be dropped from the Artinian
  equivalence theorem even for local Krull zero-dimensional commutative rings.

## Main declarations

- `Papers.«arxiv-2510.22355».ZeroDimNonNoethIdeal`,
  `Papers.«arxiv-2510.22355».ZeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».zeroDimMaxIdeal`,
  `Papers.«arxiv-2510.22355».zeroDimMaxIdeal_isMaximal`,
  `Papers.«arxiv-2510.22355».eq_zeroDimMaxIdeal_of_isPrime`,
  `Papers.«arxiv-2510.22355».isPrime_iff_eq_zeroDimMaxIdeal`,
  `Papers.«arxiv-2510.22355».unique_primeSpectrum_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».unique_maximalSpectrum_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».isLocalRing_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».krullDimLE_zero_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».ringKrullDim_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».discreteTopology_primeSpectrum_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».not_fg_zeroDimMaxIdeal`,
  `Papers.«arxiv-2510.22355».not_isNoetherianRing_zeroDimNonNoethRing`,
  `Papers.«arxiv-2510.22355».not_isArtinianRing_zeroDimNonNoethRing`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 2,
  lines 1563--1581):
  - Example `\label{AM-not-Art}`: `ZeroDimNonNoethIdeal`, `ZeroDimNonNoethRing`, `zeroDimMaxIdeal`,
    `zeroDimMaxIdeal_isMaximal`, `isPrime_iff_eq_zeroDimMaxIdeal`,
    `unique_primeSpectrum_zeroDimNonNoethRing`, `isLocalRing_zeroDimNonNoethRing`,
    `krullDimLE_zero_zeroDimNonNoethRing`, `ringKrullDim_zeroDimNonNoethRing`,
    `discreteTopology_primeSpectrum_zeroDimNonNoethRing`, `not_fg_zeroDimMaxIdeal`,
    `not_isNoetherianRing_zeroDimNonNoethRing`, `not_isArtinianRing_zeroDimNonNoethRing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

/-- The ideal `(x₀, x₁^2, x₂^3, ...)` in `MvPolynomial ℕ F`. -/
noncomputable def ZeroDimNonNoethIdeal (F : Type*) [Field F] : Ideal (MvPolynomial ℕ F) :=
  Ideal.span {MvPolynomial.X n ^ (n + 1) | n : ℕ}

/-- Explicit unfolding of `ZeroDimNonNoethIdeal`. -/
theorem zeroDimNonNoethIdeal_def (F : Type*) [Field F] :
    ZeroDimNonNoethIdeal F = Ideal.span {MvPolynomial.X n ^ (n + 1) | n : ℕ} := by rfl

/-- The commutative ring `F[x₁, x₂, ...] / (x₁, x₂^2, x₃^3, ...)` over a field `F` (indexed from
`n = 0` via `MvPolynomial.X n ^ (n + 1)`). -/
abbrev ZeroDimNonNoethRing (F : Type*) [Field F] : Type _ :=
  MvPolynomial ℕ F ⧸ ZeroDimNonNoethIdeal F

/-- The maximal ideal `(x̄₀, x̄₁, ...)` of `ZeroDimNonNoethRing F`. -/
noncomputable def zeroDimMaxIdeal (F : Type*) [Field F] : Ideal (ZeroDimNonNoethRing F) :=
  Ideal.span {Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) (MvPolynomial.X n) | n : ℕ}

/-- Explicit unfolding of `zeroDimMaxIdeal`. -/
theorem zeroDimMaxIdeal_def (F : Type*) [Field F] :
    zeroDimMaxIdeal F =
      Ideal.span {Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) (MvPolynomial.X n) | n : ℕ} := by rfl

private lemma zeroDimNonNoethIdeal_le_ker_eval_zero (F : Type*) [Field F] :
    ZeroDimNonNoethIdeal F ≤ RingHom.ker (MvPolynomial.eval (0 : ℕ → F)) := by
  rw [ZeroDimNonNoethIdeal, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  simp

private noncomputable def evalZeroDesc (F : Type*) [Field F] : ZeroDimNonNoethRing F →+* F :=
  Ideal.Quotient.lift (ZeroDimNonNoethIdeal F) (MvPolynomial.eval 0)
    fun _ hx ↦ zeroDimNonNoethIdeal_le_ker_eval_zero F hx

private lemma evalZeroDesc_mk (F : Type*) [Field F] (p : MvPolynomial ℕ F) :
    evalZeroDesc F (Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) p) = MvPolynomial.eval 0 p := by rfl

private lemma evalZeroDesc_surjective (F : Type*) [Field F] :
    Function.Surjective (evalZeroDesc F) :=
  fun c ↦ ⟨Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) (MvPolynomial.C c), by
    rw [evalZeroDesc_mk, MvPolynomial.eval_C]⟩

private lemma mvPolynomial_eval_zero_eq_coeff_zero (F : Type*) [Field F]
    (p : MvPolynomial ℕ F) : MvPolynomial.eval (0 : ℕ → F) p = p.coeff 0 := by
  classical
  rw [MvPolynomial.eval_eq, Finset.sum_eq_single 0]
  · simp
  · intro d _ hd0
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
    refine mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) ?_))
    rw [Pi.zero_apply, zero_pow hi]
  · intro h0; simp [Finsupp.notMem_support_iff.mp h0]

private lemma ker_evalZeroDesc_eq (F : Type*) [Field F] :
    RingHom.ker (evalZeroDesc F) = zeroDimMaxIdeal F := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, evalZeroDesc_mk, mvPolynomial_eval_zero_eq_coeff_zero] at hx
    have hp_vars : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set ℕ) :
        Set (MvPolynomial ℕ F)) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      by_cases hm0 : m = 0
      · exfalso; rw [hm0, MvPolynomial.mem_support_iff] at hm; exact hm hx
      · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
        exact ⟨i, trivial, hi⟩
    have hmap : Ideal.span (MvPolynomial.X '' (Set.univ : Set ℕ) : Set (MvPolynomial ℕ F)) ≤
        (zeroDimMaxIdeal F).comap (Ideal.Quotient.mk (ZeroDimNonNoethIdeal F)) :=
      Ideal.span_le.mpr fun _ ⟨n, _, hn⟩ ↦ hn ▸ Ideal.subset_span ⟨n, rfl⟩
    exact hmap hp_vars
  · rw [zeroDimMaxIdeal, Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, evalZeroDesc_mk, MvPolynomial.eval_X, Pi.zero_apply]

/-- `zeroDimMaxIdeal F` is a maximal ideal of `ZeroDimNonNoethRing F`. -/
theorem zeroDimMaxIdeal_isMaximal (F : Type*) [Field F] :
    (zeroDimMaxIdeal F).IsMaximal := by
  rw [← ker_evalZeroDesc_eq F]
  exact RingHom.ker_isMaximal_of_surjective _ (evalZeroDesc_surjective F)

/-- Every prime ideal of `ZeroDimNonNoethRing F` equals `zeroDimMaxIdeal F`. -/
theorem eq_zeroDimMaxIdeal_of_isPrime (F : Type*) [Field F]
    {P : Ideal (ZeroDimNonNoethRing F)} (hP : P.IsPrime) :
    P = zeroDimMaxIdeal F := by
  have hle : zeroDimMaxIdeal F ≤ P := by
    rw [zeroDimMaxIdeal, Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    apply hP.mem_of_pow_mem (n + 1)
    rw [← map_pow]
    have hmem : Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) (MvPolynomial.X n ^ (n + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)
    exact hmem ▸ P.zero_mem
  exact ((zeroDimMaxIdeal_isMaximal F).eq_of_le hP.ne_top hle).symm

/-- An ideal of `ZeroDimNonNoethRing F` is prime if and only if it equals `zeroDimMaxIdeal F`. -/
theorem isPrime_iff_eq_zeroDimMaxIdeal (F : Type*) [Field F]
    (P : Ideal (ZeroDimNonNoethRing F)) :
    P.IsPrime ↔ P = zeroDimMaxIdeal F :=
  ⟨eq_zeroDimMaxIdeal_of_isPrime F, fun h ↦ h ▸ (zeroDimMaxIdeal_isMaximal F).isPrime⟩

/-- `PrimeSpectrum (ZeroDimNonNoethRing F)` has a unique element. -/
noncomputable instance unique_primeSpectrum_zeroDimNonNoethRing (F : Type*) [Field F] :
    Unique (PrimeSpectrum (ZeroDimNonNoethRing F)) where
  default := ⟨zeroDimMaxIdeal F, (zeroDimMaxIdeal_isMaximal F).isPrime⟩
  uniq p := PrimeSpectrum.ext (eq_zeroDimMaxIdeal_of_isPrime F p.isPrime)

/-- `MaximalSpectrum (ZeroDimNonNoethRing F)` has a unique element. -/
noncomputable instance unique_maximalSpectrum_zeroDimNonNoethRing (F : Type*) [Field F] :
    Unique (MaximalSpectrum (ZeroDimNonNoethRing F)) where
  default := ⟨zeroDimMaxIdeal F, zeroDimMaxIdeal_isMaximal F⟩
  uniq m := MaximalSpectrum.ext (eq_zeroDimMaxIdeal_of_isPrime F m.isMaximal.isPrime)

/-- `ZeroDimNonNoethRing F` is a local ring. -/
theorem isLocalRing_zeroDimNonNoethRing (F : Type*) [Field F] :
    IsLocalRing (ZeroDimNonNoethRing F) :=
  IsLocalRing.of_unique_max_ideal
    ⟨zeroDimMaxIdeal F, zeroDimMaxIdeal_isMaximal F,
      fun _ hM ↦ eq_zeroDimMaxIdeal_of_isPrime F hM.isPrime⟩

/-- `ZeroDimNonNoethRing F` has Krull dimension at most `0`. -/
theorem krullDimLE_zero_zeroDimNonNoethRing (F : Type*) [Field F] :
    Ring.KrullDimLE 0 (ZeroDimNonNoethRing F) :=
  Ring.KrullDimLE.mk₀ fun _ hP ↦
    eq_zeroDimMaxIdeal_of_isPrime F hP ▸ zeroDimMaxIdeal_isMaximal F

/-- `ZeroDimNonNoethRing F` has Krull dimension `0`. -/
theorem ringKrullDim_zeroDimNonNoethRing (F : Type*) [Field F] :
    ringKrullDim (ZeroDimNonNoethRing F) = 0 := by
  have : IsLocalRing (ZeroDimNonNoethRing F) := isLocalRing_zeroDimNonNoethRing F
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (krullDimLE_zero_zeroDimNonNoethRing F)

/-- `PrimeSpectrum (ZeroDimNonNoethRing F)` carries the discrete topology. -/
theorem discreteTopology_primeSpectrum_zeroDimNonNoethRing (F : Type*) [Field F] :
    DiscreteTopology (PrimeSpectrum (ZeroDimNonNoethRing F)) :=
  Subsingleton.discreteTopology

private def zeroLinearTestIdeal (F : Type*) [Field F] (N : ℕ) :
    Ideal (MvPolynomial ℕ F) where
  carrier := {h : MvPolynomial ℕ F | h.coeff 0 = 0 ∧ h.coeff (Finsupp.single N 1) = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by rintro a b ⟨ha0, haN⟩ ⟨hb0, hbN⟩; exact ⟨by simp [ha0, hb0], by simp [haN, hbN]⟩
  smul_mem' := by
    classical
    rintro r h ⟨h0, hN⟩
    change (r * h).coeff 0 = 0 ∧ (r * h).coeff (Finsupp.single N 1) = 0
    constructor
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [(add_eq_zero.mp (Finset.mem_antidiagonal.mp hab)).2, h0, mul_zero]
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      have hother : ∀ j ≠ N, ab.2 j = 0 := fun j hj ↦ by
        have hsumj := congrArg (fun f : ℕ →₀ ℕ ↦ f j) hab
        simp only [Finsupp.add_apply] at hsumj
        rw [Finsupp.single_eq_of_ne hj] at hsumj
        omega
      have hsumN := congrArg (fun f : ℕ →₀ ℕ ↦ f N) hab
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hsumN
      rcases Nat.eq_zero_or_pos (ab.2 N) with h2N | h2N
      · have h20 : ab.2 = 0 := Finsupp.ext fun j ↦
          if hj : j = N then hj ▸ h2N else hother j hj
        rw [h20, h0, mul_zero]
      · have h21 : ab.2 = Finsupp.single N 1 := Finsupp.ext fun j ↦
          if hj : j = N then by subst hj; simp [show ab.2 j = 1 by omega]
          else by simp [hj, hother j hj]
        rw [h21, hN, mul_zero]

/-- The unique maximal ideal `zeroDimMaxIdeal F` is not finitely generated. -/
theorem not_fg_zeroDimMaxIdeal (F : Type*) [Field F] :
    ¬ (zeroDimMaxIdeal F).FG := by
  classical
  rintro ⟨S, hS⟩
  have hlift : ∀ s ∈ S, ∃ p : MvPolynomial ℕ F,
      Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) p = s ∧ p.coeff 0 = 0 := by
    intro s hs
    have hs_mem : s ∈ zeroDimMaxIdeal F := hS ▸ Ideal.subset_span hs
    rw [← ker_evalZeroDesc_eq, RingHom.mem_ker] at hs_mem
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective s
    have hp0 : p.coeff 0 = 0 := by
      have heval : evalZeroDesc F (Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) p) = 0 :=
        hp.symm ▸ hs_mem
      rwa [evalZeroDesc_mk, mvPolynomial_eval_zero_eq_coeff_zero] at heval
    exact ⟨p, hp, hp0⟩
  choose p_lift hp_mk hp_c0 using hlift
  let M_sup : ℕ := S.attach.sup fun s ↦ (p_lift s.1 s.2).vars.sup id
  let N : ℕ := M_sup + 1
  have hN_not_vars : ∀ s (hs : s ∈ S), N ∉ (p_lift s hs).vars := fun s hs hmem ↦ by
    have h1 : N ≤ (p_lift s hs).vars.sup id := Finset.le_sup (f := id) hmem
    have h2 : (p_lift s hs).vars.sup id ≤ M_sup :=
      Finset.le_sup (f := fun x : {x // x ∈ S} ↦ (p_lift x.1 x.2).vars.sup id)
        (Finset.mem_attach S ⟨s, hs⟩)
    omega
  have hI_le : ZeroDimNonNoethIdeal F ≤ zeroLinearTestIdeal F N := by
    rw [ZeroDimNonNoethIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h0
      · have h0k := congrArg (fun f : ℕ →₀ ℕ ↦ f k) h0; simp at h0k
      · rfl
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · have hEqk := congrArg (fun f : ℕ →₀ ℕ ↦ f k) hEq
        by_cases hkn : k = N
        · subst hkn; simp at hEqk
        · simp [hkn] at hEqk
      · rfl
  have hp_mem : ∀ s (hs : s ∈ S), p_lift s hs ∈ zeroLinearTestIdeal F N := fun s hs ↦
    ⟨hp_c0 s hs, by_contra fun hne ↦ hN_not_vars s hs <|
      (MvPolynomial.mem_vars_iff_mem_support N).mpr
        ⟨Finsupp.single N 1, MvPolynomial.mem_support_iff.mpr hne, by simp⟩⟩
  have hXN_mem : Ideal.Quotient.mk (ZeroDimNonNoethIdeal F) (MvPolynomial.X N) ∈
      Ideal.span (S : Set (ZeroDimNonNoethRing F)) := hS ▸ Ideal.subset_span ⟨N, rfl⟩
  have hle_map : Ideal.span (S : Set (ZeroDimNonNoethRing F)) ≤
      Ideal.map (Ideal.Quotient.mk (ZeroDimNonNoethIdeal F)) (zeroLinearTestIdeal F N) :=
    Ideal.span_le.mpr fun s hs ↦ hp_mk s hs ▸ Ideal.mem_map_of_mem _ (hp_mem s hs)
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hle_map hXN_mem)
  have hXN_test : MvPolynomial.X N ∈ zeroLinearTestIdeal F N := by
    have h := (zeroLinearTestIdeal F N).add_mem (hI_le (Ideal.Quotient.eq.mp hq_eq.symm)) hq_mem
    simpa only [sub_add_cancel] using h
  have h1 : (MvPolynomial.X N : MvPolynomial ℕ F).coeff (Finsupp.single N 1) = 0 := hXN_test.2
  rw [MvPolynomial.coeff_X_same] at h1
  exact one_ne_zero h1

/-- `ZeroDimNonNoethRing F` is not a Noetherian ring. -/
theorem not_isNoetherianRing_zeroDimNonNoethRing (F : Type*) [Field F] :
    ¬ IsNoetherianRing (ZeroDimNonNoethRing F) := by
  rw [isNoetherianRing_iff_ideal_fg]
  exact fun h ↦ not_fg_zeroDimMaxIdeal F (h (zeroDimMaxIdeal F))

/-- `ZeroDimNonNoethRing F` is not an Artinian ring. -/
theorem not_isArtinianRing_zeroDimNonNoethRing (F : Type*) [Field F] :
    ¬ IsArtinianRing (ZeroDimNonNoethRing F) := by
  intro hart
  have : IsArtinianRing (ZeroDimNonNoethRing F) := hart
  exact not_isNoetherianRing_zeroDimNonNoethRing F inferInstance

end Papers.arxiv_2510_22355
